/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.MultiSession.Defs
public import CslibFrontier.Crypto.Computational.DiffieHellman.MultiDDH
public import CslibFrontier.Crypto.Protocols.SSP.ParFinLazy
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.FourHop
import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.Corrupted
import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.MultiSession.Corrupted
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Vector
import CslibFrontier.Probability.IID
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.UniformRelabel

/-!
# Concrete tight single-DDH reduction for all-honest multi-session UC DHKE

This module proves the all-honest (`C = ∅`) **tight single-DDH** concrete advantage bound
`advantage_dhMulti_le_of_queryBounded` for the shared-setup lazy multi-session Diffie–Hellman
protocol `dhMultiReal F gen SID` against `fkeGroupMulti F gen SID` and `dhMultiSim F SID`
(#11047, #8377, #6043, #5293).

Using `SSP.parFinLazy` and first-touch slot allocation (`SSP.allocMachine`), any
`Q κ`-query-bounded interaction with the per-session Diffie–Hellman tuple oracle collapses to
`Q κ + 1` pre-sampled independent sessions, whose joint distinguishing advantage reduces directly
via `PrimeOrderGroupFamily.MultiDDH` (`MultiDDH.lean`) to **one** `PrimeOrderGroupFamily.DDH`
call (`multiDDHToDDHDistinguisher`) with **DDH factor `1`** (no `Q κ` session-count loss factor
on the DDH advantage), plus the expected inverse group order
`(∑' d, (gen κ).eval d * (F.order d : ℝ≥0∞)⁻¹).toNNReal` and exponent/shift approximation error
`10 * (Q κ + 1) / 2 ^ κ`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.DhTriple`, `Cslib.Crypto.Protocols.UC.DhSessFlags`,
  `Cslib.Crypto.Protocols.UC.DhMultiTriples`: public per-session tuple, flags, and multi-tuple
  challenge container exported for PPT certification without `import all`.
* `Cslib.Crypto.Protocols.UC.dhMultiChallenge`: executable word-model challenge machine backing the
  Multi-DDH distinguisher.
* `Cslib.Crypto.Protocols.UC.dhMultiMultiDDHDistinguisher`: explicit `MultiDDHDistinguisher` built
  from `(Q, A, Z, aux)`.
* `Cslib.Crypto.Protocols.UC.dhShiftRerandomizeBlock`,
  `Cslib.Crypto.Protocols.UC.dhMultiToDDHDistinguisher`,
  `Cslib.Crypto.Protocols.UC.dhMultiDistinguisherOfQueryBounded`: explicit single-DDH
  random-self-reduction distinguisher.

## Main results

* `Cslib.Crypto.Protocols.UC.eval_exec_dhMultiReal_empty`,
  `Cslib.Crypto.Protocols.UC.eval_exec_dhMultiIdeal_empty`: exact lazy `parFinLazy` tuple-world
  identities for the all-honest real and ideal multi-session executions.
* `Cslib.Crypto.Protocols.UC.advantage_dhMulti_prog_le_of_queryBounded`,
  `Cslib.Crypto.Protocols.UC.advantage_dhMulti_le_of_queryBounded`: tight factor-`1` concrete DDH
  reduction bounds (`DDH + E[1/|G|] + 10 * (Q κ + 1) / 2 ^ κ`).

## References

* R. Canetti, H. Krawczyk, *Universally Composable Notions of Key Exchange and Secure Channels*,
  2002.
* [R. Canetti, *Universally Composable Security*][Canetti2020].
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 10.5 and Section 10.11 (Exercise 10.11, Multi-DDH random self-reducibility).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open scoped ENNReal NNReal

/-! ### Public tuple records and multi-session challenge machines -/

/-- One encoded Diffie–Hellman session tuple `(share0, share1, key)` for a fixed group
description. -/
structure DhTriple (F : DecodablePrimeOrderGroupFamily) : Type where
  /-- Encoded initiator share `g^{x₀}`. -/
  share0 : List Bool
  /-- Encoded responder share `g^{x₁}`. -/
  share1 : List Bool
  /-- Encoded session key word. -/
  key : List Bool

/-- Project share `i` (`0` or `1`) from a `DhTriple`. -/
@[expose] def DhTriple.share {F : DecodablePrimeOrderGroupFamily} (t : DhTriple F)
    (i : Fin 2) : List Bool :=
  if i = 0 then t.share0 else t.share1

/-- Per-session activation and release flags mirroring `fkeGroupMulti` and `fauthDuplex` in the
all-honest world (`C = ∅`). -/
structure DhSessFlags : Type where
  /-- Party `0` has activated `KeGroupInput.key`. -/
  started0 : Bool := false
  /-- Party `1` has activated `KeGroupInput.key`. -/
  started1 : Bool := false
  /-- Adversary has released party `0`'s share on `fauthDuplex`. -/
  released0 : Bool := false
  /-- Adversary has released party `1`'s share on `fauthDuplex`. -/
  released1 : Bool := false
  deriving DecidableEq, Repr

/-- Whether party `i` has activated `KeGroupInput.key` in session flags `s`. -/
@[expose] def DhSessFlags.started (s : DhSessFlags) (i : Fin 2) : Bool :=
  if i = 0 then s.started0 else s.started1

/-- Mark party `i` as started in session flags `s`. -/
@[expose] def DhSessFlags.setStarted (s : DhSessFlags) (i : Fin 2) : DhSessFlags :=
  if i = 0 then { s with started0 := true } else { s with started1 := true }

/-- Whether party `i`'s share has been released in session flags `s`. -/
@[expose] def DhSessFlags.released (s : DhSessFlags) (i : Fin 2) : Bool :=
  if i = 0 then s.released0 else s.released1

/-- Mark party `i`'s share as released in session flags `s`. -/
@[expose] def DhSessFlags.setReleased (s : DhSessFlags) (i : Fin 2) : DhSessFlags :=
  if i = 0 then { s with released0 := true } else { s with released1 := true }

/-- Multi-session challenge table passed from a `MultiDDHDistinguisher` into `dhMultiChallenge`. -/
structure DhMultiTriples (F : DecodablePrimeOrderGroupFamily) : Type where
  /-- Shared public group description `d`. -/
  desc : F.Desc
  /-- Sequence of per-slot session tuples `(share0, share1, key)`. -/
  triples : List (DhTriple F)

/-- Fallback `DhTriple` used when an out-of-range block or slot index is queried. -/
@[expose] def dhDefaultTriple (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) : DhTriple F :=
  let g := F.encode d (F.generator d)
  { share0 := g, share1 := g, key := g }

/-- Convert one Multi-DDH (I) secret block `(u_j, [(v_j, w_j)])` into a `DhTriple F`. -/
@[expose] def dhTripleOfBlock (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (b : F.Carrier d × List (F.Carrier d × F.Carrier d)) : DhTriple F :=
  let p := b.2.headD (F.generator d, F.generator d)
  { share0 := F.encode d b.1
    share1 := F.encode d p.1
    key := F.encode d p.2 }

/-- Constant per-session resource machine returning its initial `α` sample without mutating
state. -/
@[expose, reducible] def dhUnitResource {α : Type} (draw : ProbComp α) :
    Machine OracleSpec.empty (fun _ : Unit => α) where
  State := α
  init := draw
  handle := fun () x => pure (x, x)

/-- Generic dynamic-session oracle mapping a per-session value `α` to a `DhTriple F` via
`proj : α → DhTriple F`, querying `(sid, ())` at most once per activation. -/
@[expose, reducible] noncomputable def dhMultiMappedOracle (F : DecodablePrimeOrderGroupFamily)
    (SID : Type) [DecidableEq SID] {α : Type} (proj : α → DhTriple F) (d : F.Desc) :
    Machine (SSP.dynSessionSpec SID (fun _ : Unit => α))
      (execSpec 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
        (DhMultiRealQ SID) (DhMultiRealR F)) where
  State := List (SID × DhSessFlags)
  init := pure []
  handle
    | .inl (i, req) => fun st =>
        match req.input with
        | .params => pure (some (.inl d), st)
        | .key => do
          let fl := (assocGet st req.ssid).getD {}
          let fl₁ := fl.setStarted i
          let x ← ProbOracleComp.query
            (spec := SSP.dynSessionSpec SID (fun _ : Unit => α)) (req.ssid, ())
          let t := proj x
          pure (if fl₁.released (1 - i) then some (.inr t.key) else none,
            assocSet st req.ssid fl₁)
    | .inr (.inl _) => fun st => pure (.inl none, st)
    | .inr (.inr (.inl ())) => fun st => pure (.inr (.inl (some d)), st)
    | .inr (.inr (.inr a)) => fun st =>
        match a with
        | .inl _ => pure (.inr (.inr (.inl none)), st)
        | .inr ⟨sid, .leak i⟩ =>
          let fl := (assocGet st sid).getD {}
          if fl.started i then do
            let x ← ProbOracleComp.query
              (spec := SSP.dynSessionSpec SID (fun _ : Unit => α)) (sid, ())
            pure (.inr (.inr (.inr (some ((proj x).share i)))), st)
          else pure (.inr (.inr (.inr none)), st)
        | .inr ⟨sid, .release i⟩ =>
          let fl := (assocGet st sid).getD {}
          let st' := if fl.started i then assocSet st sid (fl.setReleased i) else st
          pure (.inr (.inr (.inr none)), st')

/-- Dynamic-session tuple oracle specialized to `DhTriple F`. -/
noncomputable abbrev dhMultiTupleOracle (F : DecodablePrimeOrderGroupFamily) (SID : Type)
    [DecidableEq SID] (d : F.Desc) :
    Machine (SSP.dynSessionSpec SID (fun _ : Unit => DhTriple F))
      (execSpec 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
        (DhMultiRealQ SID) (DhMultiRealR F)) :=
  dhMultiMappedOracle F SID id d

/-- Closed-resource challenge machine backed by a single `netSpec Unit (DhMultiTriples F)` oracle
supplying `(d, triples)` and maintaining first-touch slot allocation plus `DhSessFlags`. -/
@[expose, reducible] def dhMultiChallenge (F : DecodablePrimeOrderGroupFamily) (SID : Type)
    [DecidableEq SID] (Q : ℕ → ℕ) (κ : ℕ) (_ : Finset (Fin 2)) :
    Machine (netSpec Unit (DhMultiTriples F))
      (execSpec 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
        (DhMultiRealQ SID) (DhMultiRealR F)) where
  State := List SID × List (SID × DhSessFlags)
  init := pure ([], [])
  handle
    | .inl (i, req) => fun (seen, st) => do
        let tr ← queryNet (NetR := DhMultiTriples F) ()
        match req.input with
        | .params => pure (some (.inl tr.desc), (seen, st))
        | .key =>
          let (j, seen') := SSP.allocSlot (Q κ) seen req.ssid
          let fl := (assocGet st req.ssid).getD {}
          let fl₁ := fl.setStarted i
          let t := tr.triples.getD j.val (dhDefaultTriple F tr.desc)
          pure (if fl₁.released (1 - i) then some (.inr t.key) else none,
            (seen', assocSet st req.ssid fl₁))
    | .inr (.inl _) => fun s => pure (.inl none, s)
    | .inr (.inr (.inl ())) => fun s => do
        let tr ← queryNet (NetR := DhMultiTriples F) ()
        pure (.inr (.inl (some tr.desc)), s)
    | .inr (.inr (.inr a)) => fun (seen, st) =>
        match a with
        | .inl _ => pure (.inr (.inr (.inl none)), (seen, st))
        | .inr ⟨sid, .leak i⟩ =>
          let fl := (assocGet st sid).getD {}
          if fl.started i then do
            let (j, seen') := SSP.allocSlot (Q κ) seen sid
            let tr ← queryNet (NetR := DhMultiTriples F) ()
            let t := tr.triples.getD j.val (dhDefaultTriple F tr.desc)
            pure (.inr (.inr (.inr (some (t.share i)))), (seen', st))
          else pure (.inr (.inr (.inr none)), (seen, st))
        | .inr ⟨sid, .release i⟩ =>
          let fl := (assocGet st sid).getD {}
          let st' := if fl.started i then assocSet st sid (fl.setReleased i) else st
          pure (.inr (.inr (.inr none)), (seen, st'))

/-- Run a `netSpec Unit (DhMultiTriples F)` oracle program against a fixed table `tr`. -/
@[expose] def answerMultiTriples {F : DecodablePrimeOrderGroupFamily} {α : Type}
    (prog : ProbOracleComp (netSpec Unit (DhMultiTriples F)) α) (tr : DhMultiTriples F) :
    ProbComp α :=
  OracleComp.interpret (OracleComp.sumHandler ProbComp.unifFin fun _ => pure tr) prog

/-! ### General `parFinLazy` bridging helpers -/

private theorem eval_runFrom_eq_parFinLazy_comp_prob_inv {SID ιE α β : Type} [DecidableEq SID]
    {E : ιE → Type} {M₀ : Machine OracleSpec.empty (fun _ : Unit => α)}
    (M₁ : Machine (SSP.dynSessionSpec SID (fun _ : Unit => α)) E)
    (M₂ : Machine OracleSpec.empty E)
    (Inv : (SSP.parFinLazy fun _ : SID => M₀).State → M₁.State → M₂.State → Prop)
    (hstep : ∀ s0 s1 s2, Inv s0 s1 s2 → ∀ q : ιE,
      (∃ (p : ProbComp (E q × M₁.State)) (g : M₁.State → M₂.State),
        (M₁.handle q).run s1 = ProbOracleComp.sample p ∧
        Machine.closeEval ((M₂.handle q).run s2) = p.eval.map (fun y => (y.1, g y.2)) ∧
        ∀ y ∈ p.eval.support, Inv s0 y.2 (g y.2)) ∨
      (∃ (sid : SID) (f1 : α → E q × M₁.State) (f2 : α → M₂.State),
        (M₁.handle q).run s1 =
          ProbOracleComp.query (spec := SSP.dynSessionSpec SID (fun _ : Unit => α)) (sid, ()) >>=
            (fun a => pure (f1 a)) ∧
        Machine.closeEval ((M₂.handle q).run s2) =
          (Machine.closeEval (((SSP.parFinLazy fun _ : SID => M₀).handle (sid, ())).run s0)).map
            (fun y => ((f1 y.1).1, f2 y.1)) ∧
        ∀ y ∈ (Machine.closeEval
            (((SSP.parFinLazy fun _ : SID => M₀).handle (sid, ())).run s0)).support,
          Inv y.2 (f1 y.1).2 (f2 y.1)))
    (cont : ProbOracleComp E β) (s0 : (SSP.parFinLazy fun _ : SID => M₀).State)
    (s1 : M₁.State) (s2 : M₂.State) (hinv : Inv s0 s1 s2) :
    (Machine.closeEval
      ((SSP.parFinLazy fun _ : SID => M₀).runFrom (M₁.runFrom cont s1) s0)).map
        (fun x => x.1.1) =
    (Machine.closeEval (M₂.runFrom cont s2)).map Prod.fst := by
  induction cont using OracleComp.induction generalizing s0 s1 s2 with
  | pure b =>
    erw [Machine.runFrom_pure, Machine.runFrom_pure, Machine.closeEval_pure,
      Machine.closeEval_pure, PMF.pure_map, PMF.pure_map]
  | query_bind q k ih =>
    rcases q with m | q
    · rw [runFrom_coin_eq M₁, runFrom_coin_eq M₂, Machine.runFrom_bind, Machine.runFrom_sample,
        Machine.closeEval_bind, Machine.closeEval_bind, Machine.closeEval_sample, PMF.map_bind,
        PMF.map_bind, Machine.closeEval_map, Machine.closeEval_sample, PMF.bind_map]
      exact Probability.PMF.bind_congr_on_support _ _ _ fun c _ => ih c s0 s1 s2 hinv
    · change (Machine.closeEval ((SSP.parFinLazy fun _ : SID => M₀).runFrom
          (M₁.runFrom (ProbOracleComp.query q >>= k) s1) s0)).map (fun x => x.1.1) =
        (Machine.closeEval (M₂.runFrom (ProbOracleComp.query q >>= k) s2)).map Prod.fst
      rw [runFrom_query_bind M₁, runFrom_query_bind M₂]
      rcases hstep s0 s1 s2 hinv q with ⟨p, g, h1, h2, hinv'⟩ | ⟨sid, f1, f2, h1, h2, hinv'⟩
      · rw [h1]
        erw [Machine.runFrom_bind, Machine.runFrom_sample, Machine.closeEval_bind,
          Machine.closeEval_bind, Machine.closeEval_map, Machine.closeEval_sample, h2, PMF.map_bind,
          PMF.map_bind, PMF.bind_map, PMF.bind_map]
        exact Probability.PMF.bind_congr_on_support _ _ _ fun y hy =>
          ih y.1 s0 y.2 (g y.2) (hinv' y hy)
      · rw [h1, bind_assoc]; simp_rw [pure_bind]
        erw [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind,
          Machine.closeEval_bind, h2, PMF.map_bind, PMF.map_bind, PMF.bind_map]
        exact Probability.PMF.bind_congr_on_support _ _ _ fun y hy =>
          ih (f1 y.1).1 y.2 (f1 y.1).2 (f2 y.1) (hinv' y hy)

private theorem closeEval_parFinLazy_unitResource_some {SID α : Type} [DecidableEq SID]
    (draw : ProbComp α) (sid : SID)
    (s0 : (SSP.parFinLazy fun _ : SID => dhUnitResource draw).State)
    (x : α) (hs : s0 sid = some x) :
    Machine.closeEval
      (((SSP.parFinLazy fun _ : SID => dhUnitResource draw).handle (sid, ())).run s0) =
      PMF.pure (x, Function.update s0 sid (some x)) := by
  dsimp only [SSP.parFinLazy, dhUnitResource, StateT.run]; rw [hs]; simp

private theorem closeEval_parFinLazy_unitResource_none {SID α : Type} [DecidableEq SID]
    (draw : ProbComp α) (sid : SID)
    (s0 : (SSP.parFinLazy fun _ : SID => dhUnitResource draw).State)
    (hs : s0 sid = none) :
    Machine.closeEval
      (((SSP.parFinLazy fun _ : SID => dhUnitResource draw).handle (sid, ())).run s0) =
      draw.eval.map fun x => (x, Function.update s0 sid (some x)) := by
  dsimp only [SSP.parFinLazy, dhUnitResource, StateT.run]; rw [hs]; simp

private theorem eval_runFrom_parFinLazy_map_unitResource_step
    (F : DecodablePrimeOrderGroupFamily) {SID α β : Type} [DecidableEq SID] (draw₁ : ProbComp α)
    (draw₂ : ProbComp (DhTriple F)) (proj : α → DhTriple F)
    (hdraw : draw₂.eval = draw₁.eval.map proj) {γ : Type} (sid : SID)
    (f : DhTriple F → γ)
    (k : γ → ProbOracleComp (SSP.dynSessionSpec SID (fun _ : Unit => α))
      (β × List (SID × DhSessFlags)))
    (k' : γ → ProbOracleComp (SSP.dynSessionSpec SID (fun _ : Unit => DhTriple F))
      (β × List (SID × DhSessFlags)))
    (s0 : (SSP.parFinLazy fun _ : SID => dhUnitResource draw₁).State)
    (s0' : (SSP.parFinLazy fun _ : SID => dhUnitResource draw₂).State)
    (hs0 : ∀ x, s0' x = (s0 x).map proj)
    (ih : ∀ r (t0 : (SSP.parFinLazy fun _ : SID => dhUnitResource draw₁).State)
      (t0' : (SSP.parFinLazy fun _ : SID => dhUnitResource draw₂).State),
      (∀ x, t0' x = (t0 x).map proj) →
      (Machine.closeEval ((SSP.parFinLazy fun _ : SID => dhUnitResource draw₁).runFrom
        (k r) t0)).map (fun x => x.1.1) =
      (Machine.closeEval ((SSP.parFinLazy fun _ : SID => dhUnitResource draw₂).runFrom
        (k' r) t0')).map (fun x => x.1.1)) :
    (Machine.closeEval ((SSP.parFinLazy fun _ : SID => dhUnitResource draw₁).runFrom
      (ProbOracleComp.query (spec := SSP.dynSessionSpec SID (fun _ : Unit => α)) (sid, ()) >>=
        fun a => k (f (proj a))) s0)).map (fun x => x.1.1) =
    (Machine.closeEval ((SSP.parFinLazy fun _ : SID => dhUnitResource draw₂).runFrom
      (ProbOracleComp.query (spec := SSP.dynSessionSpec SID (fun _ : Unit => DhTriple F))
        (sid, ()) >>= fun t => k' (f t)) s0')).map (fun x => x.1.1) := by
  have hupd (a : α) (x : SID) :
      Function.update s0' sid (some (proj a)) x =
        (Function.update s0 sid (some a) x).map proj := by
    by_cases hx : x = sid <;> simp [Function.update, hx, hs0 x]
  erw [Machine.runFrom_bind, Machine.runFrom_bind, Machine.runFrom_query, Machine.runFrom_query,
    Machine.closeEval_bind, Machine.closeEval_bind, PMF.map_bind, PMF.map_bind]
  cases hs : s0 sid with
  | some a =>
    have hs' : s0' sid = some (proj a) := by rw [hs0 sid, hs]; rfl
    erw [closeEval_parFinLazy_unitResource_some draw₁ sid s0 a hs,
      closeEval_parFinLazy_unitResource_some draw₂ sid s0' (proj a) hs',
      PMF.pure_bind, PMF.pure_bind]
    exact ih (f (proj a)) (Function.update s0 sid (some a))
      (Function.update s0' sid (some (proj a))) (hupd a)
  | none =>
    have hs' : s0' sid = none := by rw [hs0 sid, hs]; rfl
    erw [closeEval_parFinLazy_unitResource_none draw₁ sid s0 hs,
      closeEval_parFinLazy_unitResource_none draw₂ sid s0' hs', hdraw, PMF.map_comp,
      PMF.bind_map, PMF.bind_map]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun a _ => ?_
    dsimp only [Function.comp_apply]
    exact ih (f (proj a)) (Function.update s0 sid (some a))
      (Function.update s0' sid (some (proj a))) (hupd a)

private theorem eval_runFrom_parFinLazy_map_unitResource_duplex
    (F : DecodablePrimeOrderGroupFamily) {SID α β : Type} [DecidableEq SID] (d : F.Desc)
    (draw₁ : ProbComp α) (draw₂ : ProbComp (DhTriple F)) (proj : α → DhTriple F)
    (hdraw : draw₂.eval = draw₁.eval.map proj)
    (a : RoutedNetQ 2 (SubSessionInput SID AuthInput) (SubSessionBackdoor SID DuplexBackdoor))
    (k : DhMultiRealR F → ProbOracleComp (execSpec 2 (SubSessionInput SID KeGroupInput)
      (F.Desc ⊕ List Bool) (DhMultiRealQ SID) (DhMultiRealR F)) β)
    (s0 : (SSP.parFinLazy fun _ : SID => dhUnitResource draw₁).State)
    (s0' : (SSP.parFinLazy fun _ : SID => dhUnitResource draw₂).State)
    (hs0 : ∀ x, s0' x = (s0 x).map proj) (st : List (SID × DhSessFlags))
    (ih : ∀ r t0 t0', (∀ x, t0' x = (t0 x).map proj) → ∀ st',
      (Machine.closeEval ((SSP.parFinLazy fun _ : SID => dhUnitResource draw₁).runFrom
        ((dhMultiMappedOracle F SID proj d).runFrom (k r) st') t0)).map (fun x => x.1.1) =
      (Machine.closeEval ((SSP.parFinLazy fun _ : SID => dhUnitResource draw₂).runFrom
        ((dhMultiTupleOracle F SID d).runFrom (k r) st') t0')).map (fun x => x.1.1)) :
    (Machine.closeEval ((SSP.parFinLazy fun _ : SID => dhUnitResource draw₁).runFrom
      (((dhMultiMappedOracle F SID proj d).handle (.inr (.inr (.inr a)))).run st >>=
        fun r => (dhMultiMappedOracle F SID proj d).runFrom (k r.1) r.2) s0)).map
        (fun x => x.1.1) =
    (Machine.closeEval ((SSP.parFinLazy fun _ : SID => dhUnitResource draw₂).runFrom
      (((dhMultiTupleOracle F SID d).handle (.inr (.inr (.inr a)))).run st >>=
        fun r => (dhMultiTupleOracle F SID d).runFrom (k r.1) r.2) s0')).map
        (fun x => x.1.1) := by
  rcases a with ⟨i, req⟩ | ⟨sid, b⟩
  · exact ih (.inr (.inr (.inl none))) s0 s0' hs0 st
  · cases b with
    | leak i =>
      by_cases hst : ((assocGet st sid).getD {}).started i
      · have hL : (((dhMultiMappedOracle F SID proj d).handle
            (.inr (.inr (.inr (.inr ⟨sid, .leak i⟩))))).run st >>=
            fun r => (dhMultiMappedOracle F SID proj d).runFrom (k r.1) r.2) =
            ProbOracleComp.query (spec := SSP.dynSessionSpec SID (fun _ : Unit => α)) (sid, ())
              >>= fun a => (dhMultiMappedOracle F SID proj d).runFrom
                (k (.inr (.inr (.inr (some ((proj a).share i)))))) st := by
          dsimp only [dhMultiMappedOracle, StateT.run]
          simp only [hst, ↓reduceIte, bind_assoc]
          rfl
        have hR : (((dhMultiTupleOracle F SID d).handle
            (.inr (.inr (.inr (.inr ⟨sid, .leak i⟩))))).run st >>=
            fun r => (dhMultiTupleOracle F SID d).runFrom (k r.1) r.2) =
            ProbOracleComp.query (spec := SSP.dynSessionSpec SID (fun _ : Unit => DhTriple F))
              (sid, ()) >>= fun t => (dhMultiTupleOracle F SID d).runFrom
                (k (.inr (.inr (.inr (some (t.share i)))))) st := by
          dsimp only [dhMultiTupleOracle, dhMultiMappedOracle, StateT.run]
          simp only [hst, ↓reduceIte, bind_assoc]
          rfl
        rw [hL, hR]
        exact eval_runFrom_parFinLazy_map_unitResource_step F draw₁ draw₂ proj hdraw
          (γ := DhMultiRealR F) sid
          (fun t => (.inr (.inr (.inr (some (t.share i)))) : DhMultiRealR F))
          (fun r => (dhMultiMappedOracle F SID proj d).runFrom (k r) st)
          (fun r => (dhMultiTupleOracle F SID d).runFrom (k r) st)
          s0 s0' hs0 (fun r t0 t0' ht0 => ih r t0 t0' ht0 st)
      · dsimp only [dhMultiMappedOracle, dhMultiTupleOracle, StateT.run]
        simp only [hst, Bool.false_eq_true, ↓reduceIte, pure_bind]
        exact ih (.inr (.inr (.inr none))) s0 s0' hs0 st
    | release i => exact ih (.inr (.inr (.inr none))) s0 s0' hs0 _

private theorem eval_runFrom_parFinLazy_map_unitResource (F : DecodablePrimeOrderGroupFamily)
    {SID α β : Type} [DecidableEq SID] (d : F.Desc) (draw₁ : ProbComp α)
    (draw₂ : ProbComp (DhTriple F)) (proj : α → DhTriple F)
    (hdraw : draw₂.eval = draw₁.eval.map proj)
    (cont : ProbOracleComp (execSpec 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiRealQ SID) (DhMultiRealR F)) β)
    (s0 : (SSP.parFinLazy fun _ : SID => dhUnitResource draw₁).State)
    (s0' : (SSP.parFinLazy fun _ : SID => dhUnitResource draw₂).State)
    (hs0 : ∀ x, s0' x = (s0 x).map proj)
    (st : List (SID × DhSessFlags)) :
    (Machine.closeEval ((SSP.parFinLazy fun _ : SID => dhUnitResource draw₁).runFrom
      ((dhMultiMappedOracle F SID proj d).runFrom cont st) s0)).map (fun x => x.1.1) =
    (Machine.closeEval ((SSP.parFinLazy fun _ : SID => dhUnitResource draw₂).runFrom
      ((dhMultiTupleOracle F SID d).runFrom cont st) s0')).map (fun x => x.1.1) := by
  induction cont using OracleComp.induction generalizing s0 s0' st with
  | pure b => simp only [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
  | query_bind q k ih =>
    rcases q with m | q
    · rw [runFrom_coin_eq (dhMultiMappedOracle F SID proj d),
        runFrom_coin_eq (dhMultiTupleOracle F SID d)]
      simp only [Machine.runFrom_bind, Machine.runFrom_sample, Machine.closeEval_bind,
        Machine.closeEval_map, Machine.closeEval_sample, PMF.map_bind, PMF.bind_map]
      exact Probability.PMF.bind_congr_on_support _ _ _ fun c _ => ih c s0 s0' hs0 st
    · change (Machine.closeEval ((SSP.parFinLazy fun _ : SID => dhUnitResource draw₁).runFrom
          ((dhMultiMappedOracle F SID proj d).runFrom (ProbOracleComp.query q >>= k) st) s0)).map
            (fun x => x.1.1) =
        (Machine.closeEval ((SSP.parFinLazy fun _ : SID => dhUnitResource draw₂).runFrom
          ((dhMultiTupleOracle F SID d).runFrom (ProbOracleComp.query q >>= k) st) s0')).map
            (fun x => x.1.1)
      erw [runFrom_query_bind (dhMultiMappedOracle F SID proj d),
        runFrom_query_bind (dhMultiTupleOracle F SID d)]
      rcases q with ⟨i, ⟨sid, inp⟩⟩ | ⟨i, req⟩ | ⟨⟨⟩ | a⟩
      · cases inp with
        | params => exact ih (some (.inl d)) s0 s0' hs0 st
        | key =>
          let fl₁ := ((assocGet st sid).getD {}).setStarted i
          have hL :
              (((dhMultiMappedOracle F SID proj d).handle (.inl (i, ⟨sid, .key⟩))).run st >>=
                fun r => (dhMultiMappedOracle F SID proj d).runFrom (k r.1) r.2) =
              ProbOracleComp.query
                  (spec := SSP.dynSessionSpec SID (fun _ : Unit => α)) (sid, ()) >>=
                fun a => (dhMultiMappedOracle F SID proj d).runFrom
                  (k (if fl₁.released (1 - i) then some (.inr (proj a).key) else none))
                  (assocSet st sid fl₁) := by
            dsimp only [dhMultiMappedOracle, StateT.run, fl₁]
            rw [bind_assoc]
            rfl
          have hR :
              (((dhMultiTupleOracle F SID d).handle (.inl (i, ⟨sid, .key⟩))).run st >>=
                fun r => (dhMultiTupleOracle F SID d).runFrom (k r.1) r.2) =
              ProbOracleComp.query
                (spec := SSP.dynSessionSpec SID (fun _ : Unit => DhTriple F)) (sid, ()) >>=
                fun t => (dhMultiTupleOracle F SID d).runFrom
                  (k (if fl₁.released (1 - i) then some (.inr t.key) else none))
                  (assocSet st sid fl₁) := by
            dsimp only [dhMultiTupleOracle, dhMultiMappedOracle, StateT.run, fl₁]
            rw [bind_assoc]
            rfl
          rw [hL, hR]
          exact eval_runFrom_parFinLazy_map_unitResource_step F draw₁ draw₂ proj hdraw
            (γ := Option (F.Desc ⊕ List Bool)) sid
            (fun t => if fl₁.released (1 - i) then some (.inr t.key) else none)
            (fun r => (dhMultiMappedOracle F SID proj d).runFrom (k r) (assocSet st sid fl₁))
            (fun r => (dhMultiTupleOracle F SID d).runFrom (k r) (assocSet st sid fl₁))
            s0 s0' hs0 (fun r t0 t0' ht0 => ih r t0 t0' ht0 (assocSet st sid fl₁))
      · exact ih (.inl none) s0 s0' hs0 st
      · exact ih (.inr (.inl (some d))) s0 s0' hs0 st
      · exact eval_runFrom_parFinLazy_map_unitResource_duplex F d draw₁ draw₂ proj hdraw a k
          s0 s0' hs0 st (fun r t0 t0' ht0 st' => ih r t0 t0' ht0 st')

private theorem eval_parFinLazy_comp_eq_run {SID ιE α β : Type} [DecidableEq SID]
    {E : ιE → Type} (draw : ProbComp α)
    (M : Machine (SSP.dynSessionSpec SID (fun _ : Unit => α)) E) (sInit : M.State)
    (hinit : M.init = pure sInit) (prog : ProbOracleComp E β) :
    ((SSP.parFinLazy fun _ : SID => dhUnitResource draw).run (M.link prog)).eval =
      (Machine.closeEval ((SSP.parFinLazy fun _ : SID => dhUnitResource draw).runFrom
        (M.runFrom prog sInit) (fun _ => none))).map (fun x => x.1.1) := by
  dsimp only [Machine.run, Machine.link]
  have h0 : (SSP.parFinLazy fun _ : SID => dhUnitResource draw).init = pure (fun _ => none) := rfl
  erw [h0, hinit, ProbOracleComp.sample_pure, ProbOracleComp.sample_pure,
    pure_bind, pure_bind, Machine.runFrom_map, Functor.map_map, Machine.closeProgram_map,
    ProbComp.eval_map]
  rfl

/-! ### All-honest real world equals `parFinLazy` over `dhRealTriple` -/

/-- Exact real-world per-session triple distribution for group `d`. -/
@[expose] noncomputable def dhRealTriple (F : DecodablePrimeOrderGroupFamily) (κ : ℕ)
    (d : F.Desc) : ProbComp (DhTriple F) := do
  let x0 ← F.sampleExp κ d
  let x1 ← F.sampleExp κ d
  return {
    share0 := shareWord F d x0
    share1 := shareWord F d x1
    key := F.encode d
      (((x0 : ZMod (F.order d)) * (x1 : ZMod (F.order d))) • F.generator d) }

private def dhTripleOfExps (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (e : DhExps) :
    DhTriple F :=
  { share0 := shareWord F d e.exp0
    share1 := shareWord F d e.exp1
    key := F.encode d
      (((e.exp0 : ZMod (F.order d)) * (e.exp1 : ZMod (F.order d))) • F.generator d) }

private theorem eval_dhRealTriple_eq_exps (F : DecodablePrimeOrderGroupFamily) (κ : ℕ)
    (d : F.Desc) :
    (dhRealTriple F κ d).eval = (dhResolveExps F κ d none).eval.map (dhTripleOfExps F d) := by
  simp only [dhRealTriple, dhResolveExps, dhTripleOfExps, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.map_bind, PMF.pure_map, shareWord_mod, ZMod.natCast_mod]

private structure RealEmptyInv (F : DecodablePrimeOrderGroupFamily) {SID : Type} [DecidableEq SID]
    (κ : ℕ) (d : F.Desc)
    (s0 : (SSP.parFinLazy fun _ : SID => dhUnitResource (dhResolveExps F κ d none)).State)
    (flMap : List (SID × DhSessFlags))
    (s2 : DhMultiState F SID × (SID → Option DuplexState)) : Prop where
  secEq : s2.1.secParam = κ
  descEq : s2.1.desc = d
  flagsEq : ∀ sid,
    let fl := (assocGet flMap sid).getD {}
    let sess := (assocGet s2.1.sessions sid).getD {}
    let au := (s2.2 sid).getD { secParam := κ }
    fl.started0 = sess.started0 ∧ fl.started1 = sess.started1 ∧
    fl.released0 = au.slot0.released ∧ fl.released1 = au.slot1.released
  expsMatch : ∀ sid,
    let sess := (assocGet s2.1.sessions sid).getD {}
    s0 sid = sess.exps ∧
    (s0 sid = none → !sess.started0 && !sess.started1) ∧
    (∀ e, s0 sid = some e → e.exp0 < F.order d ∧ e.exp1 < F.order d)
  slotMsg : ∀ sid (i : Fin 2),
    let sess := (assocGet s2.1.sessions sid).getD {}
    let au := (s2.2 sid).getD { secParam := κ }
    (au.get i).msg =
      if sess.started i then
        match sess.exps with
        | some e => some (shareWord F d (e.get i))
        | none => none
      else none
  relImp : ∀ sid (i : Fin 2),
    let sess := (assocGet s2.1.sessions sid).getD {}
    let au := (s2.2 sid).getD { secParam := κ }
    (au.get i).released = true → sess.started i = true

private theorem realEmptyInv_started_some {F : DecodablePrimeOrderGroupFamily} {SID : Type}
    [DecidableEq SID] {κ : ℕ} {d : F.Desc}
    {s0 : (SSP.parFinLazy fun _ : SID => dhUnitResource (dhResolveExps F κ d none)).State}
    {flMap : List (SID × DhSessFlags)}
    {s2 : DhMultiState F SID × (SID → Option DuplexState)}
    (hinv : RealEmptyInv F κ d s0 flMap s2) (sid : SID) (i : Fin 2)
    (hs : ((assocGet flMap sid).getD {}).started i = true) :
    ∃ e, s0 sid = some e ∧ e.exp0 < F.order d ∧ e.exp1 < F.order d := by
  have hf := hinv.flagsEq sid
  have hm := hinv.expsMatch sid
  have hst : ((assocGet s2.1.sessions sid).getD {}).started i = true := by
    fin_cases i
    · simpa [DhSessFlags.started, DhSessionState.started, hf.1] using hs
    · simpa [DhSessFlags.started, DhSessionState.started, hf.2.1] using hs
  cases h0 : s0 sid with
  | none =>
    have hb := hm.2.1 h0
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hb
    fin_cases i <;> simp [hb.1, hb.2, DhSessionState.started] at hst
  | some e => exact ⟨e, rfl, hm.2.2 e h0⟩

private theorem realEmptyInv_key_slotMsg (F : DecodablePrimeOrderGroupFamily) {SID : Type}
    [DecidableEq SID] {κ : ℕ} {d : F.Desc} (i : Fin 2) (sid : SID)
    {s0 : (SSP.parFinLazy fun _ : SID => dhUnitResource (dhResolveExps F κ d none)).State}
    {flMap : List (SID × DhSessFlags)} {sm : DhMultiState F SID}
    {auths : SID → Option DuplexState} (hinv : RealEmptyInv F κ d s0 flMap (sm, auths))
    {e : DhExps} (hnone : s0 sid = none ∨ s0 sid = some e) :
    let res := dhMultiRealKeyStep F d i e ((assocGet sm.sessions sid).getD {})
      ((auths sid).getD { secParam := κ })
    ∀ x j,
      (((Function.update auths sid (some res.2.2) x).getD { secParam := κ }).get j).msg =
        if res.2.1.started j ∧ x = sid ∨ x ≠ sid ∧ ((assocGet sm.sessions x).getD {}).started j then
          match (Function.update s0 sid (some e) x) with
          | some e' => some (shareWord F d (e'.get j))
          | none => none
        else none := by
  dsimp only
  intro x j
  by_cases hx : x = sid
  · subst hx
    have hmsg := hinv.slotMsg x j
    have hex : ((assocGet sm.sessions x).getD {}).exps = s0 x := (hinv.expsMatch x).1.symm
    dsimp only at hmsg ⊢
    rw [hex] at hmsg
    simp only [Function.update_self, Option.getD_some, dhMultiRealKeyStep]
    have hupd : Function.update s0 x (some e) x = some e := by erw [Function.update_self]
    rw [hupd]
    rcases hnone with h | h
    · have hb := (hinv.expsMatch x).2.1 h
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hb
      fin_cases i <;> fin_cases j <;>
        simp [hb.1, hb.2, DhSessionState.started, DhSessionState.setStarted, DhExps.get,
          DuplexState.get, DuplexState.set, AuthSlot.submit] at hmsg ⊢ <;>
        simp [hmsg]
    · fin_cases i <;> fin_cases j <;>
        cases hs0 : ((assocGet sm.sessions x).getD {}).started0 <;>
        cases hs1 : ((assocGet sm.sessions x).getD {}).started1 <;>
        simp [hs0, hs1, h, DhSessionState.started, DhSessionState.setStarted, DhExps.get,
          DuplexState.get, DuplexState.set, AuthSlot.submit] at hmsg ⊢ <;>
        simp [hmsg]
  · simp only [Function.update_of_ne hx, hx, and_false, false_or, ne_eq, not_false_eq_true,
      true_and]
    have hm := hinv.slotMsg x j
    have hex := (hinv.expsMatch x).1
    have hupd : Function.update s0 sid (some e) x = s0 x := by erw [Function.update_of_ne hx]
    dsimp only at hm hex ⊢
    rw [hupd]
    cases hsx : s0 x
    · rw [← hex] at hm
      erw [hsx] at hm
      exact hm
    · rw [← hex] at hm
      erw [hsx] at hm
      exact hm

private theorem realEmptyInv_key_relImp (F : DecodablePrimeOrderGroupFamily) {SID : Type}
    [DecidableEq SID] {κ : ℕ} {d : F.Desc} (i : Fin 2) (sid : SID)
    {s0 : (SSP.parFinLazy fun _ : SID => dhUnitResource (dhResolveExps F κ d none)).State}
    {flMap : List (SID × DhSessFlags)} {sm : DhMultiState F SID}
    {auths : SID → Option DuplexState} (hinv : RealEmptyInv F κ d s0 flMap (sm, auths))
    {e : DhExps} (x : SID) (j : Fin 2)
    (hr : (((Function.update auths sid (some (dhMultiRealKeyStep F d i e
      ((assocGet sm.sessions sid).getD {}) ((auths sid).getD { secParam := κ })).2.2) x).getD
        { secParam := κ }).get j).released = true) :
    ((assocGet (assocSet sm.sessions sid (dhMultiRealKeyStep F d i e
      ((assocGet sm.sessions sid).getD {}) ((auths sid).getD { secParam := κ })).2.1) x).getD
        {}).started j = true := by
  by_cases hx : x = sid
  · subst hx
    have hrel := hinv.relImp x j
    simp only [assocGet_assocSet_self, Option.getD_some, Function.update_self,
      dhMultiRealKeyStep] at hr ⊢
    have hrel' : (((auths x).getD { secParam := κ }).get j).released = true := by
      cases hm0 : ((auths x).getD { secParam := κ }).slot0.msg <;>
        cases hm1 : ((auths x).getD { secParam := κ }).slot1.msg <;>
        fin_cases i <;> fin_cases j <;>
        cases hs0 : ((assocGet sm.sessions x).getD {}).started0 <;>
        cases hs1 : ((assocGet sm.sessions x).getD {}).started1 <;>
        simp_all [DhSessionState.started, DuplexState.get, DuplexState.set, AuthSlot.submit,
          Fin.zero_eta, Fin.mk_one, Fin.isValue]
    have hst := hrel hrel'
    fin_cases i <;> fin_cases j <;>
      cases hs0 : ((assocGet sm.sessions x).getD {}).started0 <;>
      cases hs1 : ((assocGet sm.sessions x).getD {}).started1 <;>
      simp [hs0, hs1, DhSessionState.started, DhSessionState.setStarted] at hst ⊢
  · simp only [assocGet_assocSet_ne _ hx, Function.update_of_ne hx] at hr ⊢
    exact hinv.relImp x j hr

private theorem realEmptyInv_key_flagsEq (F : DecodablePrimeOrderGroupFamily) {SID : Type}
    [DecidableEq SID] {κ : ℕ} {d : F.Desc} (i : Fin 2) (sid : SID)
    {s0 : (SSP.parFinLazy fun _ : SID => dhUnitResource (dhResolveExps F κ d none)).State}
    {flMap : List (SID × DhSessFlags)} {sm : DhMultiState F SID}
    {auths : SID → Option DuplexState} (hinv : RealEmptyInv F κ d s0 flMap (sm, auths))
    {e : DhExps} (x : SID) :
    let fl₁ := ((assocGet flMap sid).getD {}).setStarted i
    let res := dhMultiRealKeyStep F d i e ((assocGet sm.sessions sid).getD {})
      ((auths sid).getD { secParam := κ })
    ((assocGet (assocSet flMap sid fl₁) x).getD {}).started0 =
      ((assocGet (assocSet sm.sessions sid res.2.1) x).getD {}).started0 ∧
    ((assocGet (assocSet flMap sid fl₁) x).getD {}).started1 =
      ((assocGet (assocSet sm.sessions sid res.2.1) x).getD {}).started1 ∧
    ((assocGet (assocSet flMap sid fl₁) x).getD {}).released0 =
      ((Function.update auths sid (some res.2.2) x).getD { secParam := κ }).slot0.released ∧
    ((assocGet (assocSet flMap sid fl₁) x).getD {}).released1 =
      ((Function.update auths sid (some res.2.2) x).getD { secParam := κ }).slot1.released := by
  by_cases hx : x = sid
  · subst hx
    have hf := hinv.flagsEq x
    dsimp only
    simp only [assocGet_assocSet_self, Option.getD_some, Function.update_self, dhMultiRealKeyStep]
    cases hm0 : ((auths x).getD { secParam := κ }).slot0.msg <;>
      cases hm1 : ((auths x).getD { secParam := κ }).slot1.msg <;>
      fin_cases i <;>
      cases hs0 : ((assocGet sm.sessions x).getD {}).started0 <;>
      cases hs1 : ((assocGet sm.sessions x).getD {}).started1 <;>
      simp [hm0, hm1, hs0, hs1, DhSessFlags.setStarted, DhSessionState.setStarted,
        DhSessionState.started, DuplexState.get, DuplexState.set, AuthSlot.submit,
        hf.1, hf.2.1, hf.2.2.1, hf.2.2.2]
  · dsimp only
    simp only [assocGet_assocSet_ne _ hx, Function.update_of_ne hx]
    exact hinv.flagsEq x

private theorem realEmptyInv_key_preserves (F : DecodablePrimeOrderGroupFamily) {SID : Type}
    [DecidableEq SID] {κ : ℕ} {d : F.Desc} (i : Fin 2) (sid : SID)
    {s0 : (SSP.parFinLazy fun _ : SID => dhUnitResource (dhResolveExps F κ d none)).State}
    {flMap : List (SID × DhSessFlags)} {sm : DhMultiState F SID}
    {auths : SID → Option DuplexState} (hinv : RealEmptyInv F κ d s0 flMap (sm, auths))
    {e : DhExps} (hl0 : e.exp0 < F.order d) (hl1 : e.exp1 < F.order d)
    (hnone : s0 sid = none ∨ s0 sid = some e) :
    let fl₁ := ((assocGet flMap sid).getD {}).setStarted i
    let res := dhMultiRealKeyStep F d i e ((assocGet sm.sessions sid).getD {})
      ((auths sid).getD { secParam := κ })
    RealEmptyInv F κ d (Function.update s0 sid (some e)) (assocSet flMap sid fl₁)
      ({ sm with sessions := assocSet sm.sessions sid res.2.1 },
        Function.update auths sid (some res.2.2)) := by
  refine ⟨hinv.secEq, hinv.descEq, fun x => realEmptyInv_key_flagsEq F i sid hinv x,
    fun x => ?_, fun x j => ?_, fun x j hr => realEmptyInv_key_relImp F i sid hinv x j hr⟩
  · by_cases hx : x = sid
    · subst hx
      dsimp only
      simp only [assocGet_assocSet_self, Option.getD_some, dhMultiRealKeyStep]
      have hupd : Function.update s0 x (some e) x = some e := by erw [Function.update_self]
      refine ⟨?_, fun h => by rw [hupd] at h; simp at h, fun e' he' => by
        rw [hupd] at he'
        obtain rfl := Option.some.inj he'
        exact ⟨hl0, hl1⟩⟩
      rw [hupd]
      cases ((assocGet sm.sessions x).getD {}).exps <;>
        fin_cases i <;>
        cases hs0 : ((assocGet sm.sessions x).getD {}).started0 <;>
        cases hs1 : ((assocGet sm.sessions x).getD {}).started1 <;>
        simp [DhSessionState.started, DhSessionState.setStarted, hs0, hs1]
    · have hm := hinv.expsMatch x
      have hupd : Function.update s0 sid (some e) x = s0 x := by erw [Function.update_of_ne hx]
      dsimp only at hm ⊢
      rw [hupd, assocGet_assocSet_ne _ hx]
      exact hm
  · have hm := realEmptyInv_key_slotMsg F i sid hinv hnone x j
    by_cases hx : x = sid
    · subst hx
      have hupd : Function.update s0 x (some e) x = some e := by erw [Function.update_self]
      rw [hupd] at hm
      fin_cases i
      · by_cases hst : ((assocGet sm.sessions x).getD {}).started 0 <;>
          simpa [assocGet_assocSet_self, dhMultiRealKeyStep, DhSessionState.setStarted,
            hst] using hm
      · by_cases hst : ((assocGet sm.sessions x).getD {}).started 1 <;>
          simpa [assocGet_assocSet_self, dhMultiRealKeyStep, DhSessionState.setStarted,
            hst] using hm
    · have hupd : Function.update s0 sid (some e) x = s0 x := by erw [Function.update_of_ne hx]
      have hex : s0 x = ((assocGet sm.sessions x).getD {}).exps := (hinv.expsMatch x).1
      dsimp only at hex ⊢
      rw [hupd] at hm
      simp only [Function.update_of_ne hx, hx, and_false, false_or, ne_eq, not_false_eq_true,
        true_and] at hm
      rw [assocGet_assocSet_ne _ hx, Function.update_of_ne hx, ← hex]
      cases hsx : s0 x
      · simp only [hsx] at hm ⊢
        exact hm
      · simp only [hsx] at hm ⊢
        exact hm

private theorem realEmptyInv_key_out_eq (F : DecodablePrimeOrderGroupFamily) {SID : Type}
    [DecidableEq SID] {κ : ℕ} {d : F.Desc} (i : Fin 2) (sid : SID)
    {s0 : (SSP.parFinLazy fun _ : SID => dhUnitResource (dhResolveExps F κ d none)).State}
    {flMap : List (SID × DhSessFlags)} {sm : DhMultiState F SID}
    {auths : SID → Option DuplexState} (hinv : RealEmptyInv F κ d s0 flMap (sm, auths))
    {e : DhExps} (hnone : s0 sid = none ∨ s0 sid = some e) :
    (let fl₁ := ((assocGet flMap sid).getD {}).setStarted i
     if fl₁.released (1 - i) then some (Sum.inr (dhTripleOfExps F d e).key) else none) =
    (dhMultiRealKeyStep F d i e ((assocGet sm.sessions sid).getD {})
      ((auths sid).getD { secParam := κ })).1 := by
  have hf := hinv.flagsEq sid; have hm := hinv.expsMatch sid
  have hmsg0 := hinv.slotMsg sid 0; have hmsg1 := hinv.slotMsg sid 1
  have hrel0 := hinv.relImp sid 0; have hrel1 := hinv.relImp sid 1
  have hk01 := deriveKey_shareWord F d e.exp0 e.exp1
  have hk10 : deriveKey F d e.exp1 (shareWord F d e.exp0) =
      some (F.encode d (((e.exp0 : ZMod (F.order d)) * (e.exp1 : ZMod (F.order d))) •
        F.generator d)) := by rw [deriveKey_shareWord, mul_comm]
  dsimp only [dhMultiRealKeyStep, dhTripleOfExps] at hmsg0 hmsg1 hrel0 hrel1 hf ⊢
  rcases hnone with hs | hs
  · have hb := hm.2.1 hs
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hb
    rw [hm.1.symm.trans hs] at hmsg0 hmsg1
    fin_cases i
    · cases h0 : ((auths sid).getD { secParam := κ }).slot1.released <;>
        simp [hb.1, hb.2, DhSessFlags.setStarted, DhSessFlags.released, DhSessionState.started,
          DuplexState.get, DuplexState.set, AuthSlot.submit, AuthSlot.read, hf.2.2.1, hf.2.2.2, h0]
          at hrel1 ⊢
    · cases h0 : ((auths sid).getD { secParam := κ }).slot0.released <;>
        simp [hb.1, hb.2, DhSessFlags.setStarted, DhSessFlags.released, DhSessionState.started,
          DuplexState.get, DuplexState.set, AuthSlot.submit, AuthSlot.read, hf.2.2.1, hf.2.2.2, h0]
          at hrel0 ⊢
  · have hexp : ((assocGet sm.sessions sid).getD {}).exps = some e := hm.1.symm.trans hs
    rw [hexp] at hmsg0 hmsg1
    fin_cases i <;>
      cases hr : ((auths sid).getD { secParam := κ }).slot1.released <;>
      cases hr0 : ((auths sid).getD { secParam := κ }).slot0.released <;>
      cases hs0 : ((assocGet sm.sessions sid).getD {}).started0 <;>
      cases hs1 : ((assocGet sm.sessions sid).getD {}).started1 <;>
      simp only [hr, hr0, hs0, hs1, DhSessFlags.setStarted, DhSessFlags.released,
        DhSessionState.started, DhExps.get, DuplexState.get, DuplexState.set, AuthSlot.submit,
        AuthSlot.read, hf.2.2.1, hf.2.2.2] at hmsg0 hmsg1 hrel0 hrel1 ⊢
    all_goals simp_all

private theorem realEmptyInv_key_step (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) {SID : Type} [DecidableEq SID] (κ : ℕ) (d : F.Desc)
    (i : Fin 2) (sid : SID)
    (s0 : (SSP.parFinLazy fun _ : SID => dhUnitResource (dhResolveExps F κ d none)).State)
    (flMap : List (SID × DhSessFlags)) (sm : DhMultiState F SID)
    (auths : SID → Option DuplexState) (hinv : RealEmptyInv F κ d s0 flMap (sm, auths)) :
    let fl₁ := ((assocGet flMap sid).getD {}).setStarted i
    let f1 : DhExps →
        execSpec 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
          (DhMultiRealQ SID) (DhMultiRealR F) (.inl (i, ⟨sid, .key⟩)) ×
        List (SID × DhSessFlags) :=
      fun e =>
        let t := dhTripleOfExps F d e
        (if fl₁.released (1 - i) then some (.inr t.key) else none, assocSet flMap sid fl₁)
    let f2 : DhExps → DhMultiState F SID × (SID → Option DuplexState) :=
      fun e =>
        let res := dhMultiRealKeyStep F d i e ((assocGet sm.sessions sid).getD {})
          ((auths sid).getD { secParam := κ })
        ({ sm with sessions := assocSet sm.sessions sid res.2.1 },
          Function.update auths sid (some res.2.2))
    Machine.closeEval
      (((dhMultiRealMachine F gen SID κ ∅).handle (.inl (i, ⟨sid, .key⟩))).run (sm, auths)) =
      (Machine.closeEval
        (((SSP.parFinLazy fun _ : SID => dhUnitResource (dhResolveExps F κ d none)).handle
          (sid, ())).run s0)).map (fun y => ((f1 y.1).1, f2 y.1)) ∧
    ∀ y ∈ (Machine.closeEval
        (((SSP.parFinLazy fun _ : SID => dhUnitResource (dhResolveExps F κ d none)).handle
          (sid, ())).run s0)).support,
      RealEmptyInv F κ d y.2 (f1 y.1).2 (f2 y.1) := by
  have hi : i ∉ (∅ : Finset (Fin 2)) := Finset.notMem_empty i
  have hhandle := dhMultiRealMachine_handle_inl_key F gen κ ∅ hi sid sm auths
  rw [hinv.secEq, hinv.descEq] at hhandle
  have hm := hinv.expsMatch sid
  dsimp only
  cases hs0 : s0 sid with
  | none =>
    have hexp : ((assocGet sm.sessions sid).getD {}).exps = none := hm.1.symm.trans hs0
    rw [closeEval_parFinLazy_unitResource_none (dhResolveExps F κ d none) sid s0 hs0,
      hhandle, hexp]
    erw [PMF.map_comp]
    refine ⟨Probability.PMF.map_congr_on_support _ _ _ fun e _ => ?_, fun y hy => ?_⟩
    · dsimp only [Function.comp_apply]
      exact Prod.ext (realEmptyInv_key_out_eq F i sid hinv (.inl hs0)).symm
        (by dsimp only; rw [hinv.secEq, hinv.descEq]; rfl)
    · rcases (PMF.mem_support_map_iff _ _ _).mp hy with ⟨e, he, hyEq⟩
      obtain ⟨hl0, hl1⟩ := mem_support_dhResolveExps he
      subst hyEq
      exact realEmptyInv_key_preserves F i sid hinv hl0 hl1 (.inl hs0)
  | some e0 =>
    have hexp : ((assocGet sm.sessions sid).getD {}).exps = some e0 := hm.1.symm.trans hs0
    obtain ⟨hl0, hl1⟩ := hm.2.2 e0 hs0
    rw [closeEval_parFinLazy_unitResource_some (dhResolveExps F κ d none) sid s0 e0 hs0,
      hhandle, hexp, dhResolveExps_some_eq hl0 hl1, ProbComp.eval_pure]
    erw [PMF.pure_map, PMF.pure_map]
    refine ⟨congrArg PMF.pure (Prod.ext (realEmptyInv_key_out_eq F i sid hinv (.inr hs0)).symm
      (by rw [hinv.secEq, hinv.descEq]; rfl)), fun y hy => ?_⟩
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy
    exact realEmptyInv_key_preserves F i sid hinv hl0 hl1 (.inr hs0)

private theorem realEmptyInv_update_noop_preserves (F : DecodablePrimeOrderGroupFamily) {SID : Type}
    [DecidableEq SID] {κ : ℕ} {d : F.Desc} (sid : SID)
    {s0 : (SSP.parFinLazy fun _ : SID => dhUnitResource (dhResolveExps F κ d none)).State}
    {flMap : List (SID × DhSessFlags)} {sm : DhMultiState F SID}
    {auths : SID → Option DuplexState} (hinv : RealEmptyInv F κ d s0 flMap (sm, auths)) :
    RealEmptyInv F κ d s0 flMap
      (sm, Function.update auths sid (some ((auths sid).getD { secParam := κ }))) := by
  have hget (x : SID) :
      ((Function.update auths sid (some ((auths sid).getD { secParam := κ })) x).getD
        { secParam := κ }) = (auths x).getD { secParam := κ } := by
    by_cases hx : x = sid
    · subst hx; simp
    · simp [Function.update_of_ne hx]
  exact ⟨hinv.secEq, hinv.descEq, fun x => by simp only [hget]; exact hinv.flagsEq x,
    hinv.expsMatch, fun x j => by simp only [hget]; exact hinv.slotMsg x j,
    fun x j hr => by simp only [hget] at hr; exact hinv.relImp x j hr⟩

private theorem realEmptyInv_release_flagsEq (F : DecodablePrimeOrderGroupFamily) {SID : Type}
    [DecidableEq SID] {κ : ℕ} {d : F.Desc} (i : Fin 2) (sid : SID)
    {s0 : (SSP.parFinLazy fun _ : SID => dhUnitResource (dhResolveExps F κ d none)).State}
    {flMap : List (SID × DhSessFlags)} {sm : DhMultiState F SID}
    {auths : SID → Option DuplexState} (hinv : RealEmptyInv F κ d s0 flMap (sm, auths)) (x : SID) :
    let fl := (assocGet flMap sid).getD {}
    let flMap' := if fl.started i then assocSet flMap sid (fl.setReleased i) else flMap
    let au' := ((auths sid).getD { secParam := κ }).set i
      (((auths sid).getD { secParam := κ }).get i).release
    let auths' := Function.update auths sid (some au')
    ((assocGet flMap' x).getD {}).started0 = ((assocGet sm.sessions x).getD {}).started0 ∧
    ((assocGet flMap' x).getD {}).started1 = ((assocGet sm.sessions x).getD {}).started1 ∧
    ((assocGet flMap' x).getD {}).released0 =
      ((auths' x).getD { secParam := κ }).slot0.released ∧
    ((assocGet flMap' x).getD {}).released1 =
      ((auths' x).getD { secParam := κ }).slot1.released := by
  by_cases hx : x = sid
  · subst hx
    have hf := hinv.flagsEq x
    have hmsg := hinv.slotMsg x i
    have hm := hinv.expsMatch x
    dsimp only at hf hmsg hm ⊢
    rw [Function.update_self, Option.getD_some]
    by_cases hs : ((assocGet flMap x).getD {}).started i
    · have hst : ((assocGet sm.sessions x).getD {}).started i = true := by
        fin_cases i
        · simpa [DhSessFlags.started, DhSessionState.started, hf.1] using hs
        · simpa [DhSessFlags.started, DhSessionState.started, hf.2.1] using hs
      have hexp : ∃ e, ((assocGet sm.sessions x).getD {}).exps = some e := by
        cases h0 : s0 x with
        | none =>
          have hb := hm.2.1 h0
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hb
          fin_cases i <;> simp [hb.1, hb.2, DhSessionState.started] at hst
        | some e => exact ⟨e, hm.1.symm.trans h0⟩
      rcases hexp with ⟨e, he⟩
      have hsome : (((auths x).getD { secParam := κ }).get i).msg.isSome = true := by
        simp [hmsg, hst, he]
      simp only [hs, ↓reduceIte, assocGet_assocSet_self, Option.getD_some]
      fin_cases i <;>
        simp_all [DhSessFlags.started, DhSessFlags.setReleased, DuplexState.get, DuplexState.set,
          AuthSlot.release, DhSessionState.started]
    · have hst : ((assocGet sm.sessions x).getD {}).started i = false := by
        fin_cases i
        · simpa [DhSessFlags.started, DhSessionState.started, hf.1] using hs
        · simpa [DhSessFlags.started, DhSessionState.started, hf.2.1] using hs
      have hm0 : (((auths x).getD { secParam := κ }).get i).msg = none := by simp [hmsg, hst]
      simp only [hs, Bool.false_eq_true, ↓reduceIte]
      fin_cases i <;>
        simp_all [DhSessFlags.started, DuplexState.get, DuplexState.set, AuthSlot.release,
          DhSessionState.started]
  · dsimp only
    by_cases hs : ((assocGet flMap sid).getD {}).started i
    · simp only [hs, ↓reduceIte, assocGet_assocSet_ne _ hx, Function.update_of_ne hx]
      exact hinv.flagsEq x
    · simp only [hs, Bool.false_eq_true, ↓reduceIte, Function.update_of_ne hx]
      exact hinv.flagsEq x

private theorem realEmptyInv_release_relImp (F : DecodablePrimeOrderGroupFamily) {SID : Type}
    [DecidableEq SID] {κ : ℕ} {d : F.Desc} (i : Fin 2) (sid : SID)
    {s0 : (SSP.parFinLazy fun _ : SID => dhUnitResource (dhResolveExps F κ d none)).State}
    {flMap : List (SID × DhSessFlags)} {sm : DhMultiState F SID}
    {auths : SID → Option DuplexState} (hinv : RealEmptyInv F κ d s0 flMap (sm, auths))
    (x : SID) (j : Fin 2)
    (hr : ((Function.update auths sid (some (((auths sid).getD { secParam := κ }).set i
      (((auths sid).getD { secParam := κ }).get i).release)) x).getD
        { secParam := κ } |>.get j).released = true) :
    ((assocGet sm.sessions x).getD {}).started j = true := by
  by_cases hx : x = sid
  · subst hx
    rw [Function.update_self, Option.getD_some] at hr
    have hrel := hinv.relImp x j
    have hmsg := hinv.slotMsg x i
    dsimp only at hrel hmsg
    fin_cases i <;> fin_cases j
    · have hr' : (AuthSlot.release ((auths x).getD { secParam := κ }).slot0).released = true :=
        by simpa [DuplexState.get, DuplexState.set] using hr
      cases hs0 : ((assocGet sm.sessions x).getD {}).started 0 with
      | true => exact hs0
      | false =>
        by_cases hm : ((auths x).getD { secParam := κ }).slot0.msg.isSome
        · have hmsg' : ((auths x).getD { secParam := κ }).slot0.msg = none := by
            simpa [DuplexState.get, hs0] using hmsg
          simp [hmsg'] at hm
        · simp only [AuthSlot.release, hm, Bool.false_eq_true, ↓reduceIte] at hr'
          exact hrel hr'
    · exact hrel (by simpa [DuplexState.get, DuplexState.set] using hr)
    · exact hrel (by simpa [DuplexState.get, DuplexState.set] using hr)
    · have hr' : (AuthSlot.release ((auths x).getD { secParam := κ }).slot1).released = true :=
        by simpa [DuplexState.get, DuplexState.set] using hr
      cases hs1 : ((assocGet sm.sessions x).getD {}).started 1 with
      | true => exact hs1
      | false =>
        by_cases hm : ((auths x).getD { secParam := κ }).slot1.msg.isSome
        · have hmsg' : ((auths x).getD { secParam := κ }).slot1.msg = none := by
            simpa [DuplexState.get, hs1] using hmsg
          simp [hmsg'] at hm
        · simp only [AuthSlot.release, hm, Bool.false_eq_true, ↓reduceIte] at hr'
          exact hrel hr'
  · rw [Function.update_of_ne hx] at hr
    exact hinv.relImp x j hr

private theorem realEmptyInv_release_preserves (F : DecodablePrimeOrderGroupFamily) {SID : Type}
    [DecidableEq SID] {κ : ℕ} {d : F.Desc} (i : Fin 2) (sid : SID)
    {s0 : (SSP.parFinLazy fun _ : SID => dhUnitResource (dhResolveExps F κ d none)).State}
    {flMap : List (SID × DhSessFlags)} {sm : DhMultiState F SID}
    {auths : SID → Option DuplexState} (hinv : RealEmptyInv F κ d s0 flMap (sm, auths)) :
    let fl := (assocGet flMap sid).getD {}
    let flMap' := if fl.started i then assocSet flMap sid (fl.setReleased i) else flMap
    let step := DuplexState.routed (fun _ _ => true) ∅ (.inr (DuplexBackdoor.release i))
      ((auths sid).getD { secParam := κ })
    RealEmptyInv F κ d s0 flMap' (sm, Function.update auths sid (some step.2)) := by
  have hrouted : (DuplexState.routed (fun _ _ => true) ∅ (.inr (DuplexBackdoor.release i))
      ((auths sid).getD { secParam := κ })).2 =
      ((auths sid).getD { secParam := κ }).set i
        (((auths sid).getD { secParam := κ }).get i).release := rfl
  refine ⟨hinv.secEq, hinv.descEq, fun x => ?_, hinv.expsMatch, fun x j => ?_, fun x j hr => ?_⟩
  · simpa [hrouted] using realEmptyInv_release_flagsEq F i sid hinv x
  · by_cases hx : x = sid
    · subst hx
      dsimp only
      erw [Function.update_self, Option.getD_some, hrouted]
      have hmsg := hinv.slotMsg x j
      have hrelMsg (s : AuthSlot) : (AuthSlot.release s).msg = s.msg := by
        cases h : s.msg <;> simp [AuthSlot.release, h]
      dsimp only at hmsg
      fin_cases i <;> fin_cases j <;>
        simpa [DuplexState.get, DuplexState.set, hrelMsg] using hmsg
    · dsimp only
      rw [Function.update_of_ne hx]
      exact hinv.slotMsg x j
  · exact realEmptyInv_release_relImp F i sid hinv x j (by simpa [hrouted] using hr)

private theorem realEmptyInv_duplex_leak (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) {SID : Type} [DecidableEq SID] (κ : ℕ) (d : F.Desc)
    (sid : SID) (i : Fin 2)
    (s0 : (SSP.parFinLazy fun _ : SID => dhUnitResource (dhResolveExps F κ d none)).State)
    (flMap : List (SID × DhSessFlags)) (sm : DhMultiState F SID)
    (auths : SID → Option DuplexState) (hinv : RealEmptyInv F κ d s0 flMap (sm, auths)) :
    (∃ (p : ProbComp (execSpec 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
          (DhMultiRealQ SID) (DhMultiRealR F) (.inr (.inr (.inr (.inr ⟨sid, .leak i⟩)))) ×
          List (SID × DhSessFlags)))
        (g : List (SID × DhSessFlags) → DhMultiState F SID × (SID → Option DuplexState)),
      ((dhMultiMappedOracle F SID (dhTripleOfExps F d) d).handle
        (.inr (.inr (.inr (.inr ⟨sid, .leak i⟩))))).run flMap = ProbOracleComp.sample p ∧
      Machine.closeEval (((dhMultiRealMachine F gen SID κ ∅).handle
        (.inr (.inr (.inr (.inr ⟨sid, .leak i⟩))))).run (sm, auths)) =
        p.eval.map (fun y => (y.1, g y.2)) ∧
      ∀ y ∈ p.eval.support, RealEmptyInv F κ d s0 y.2 (g y.2)) ∨
    (∃ (sid' : SID)
        (f1 : DhExps → execSpec 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
          (DhMultiRealQ SID) (DhMultiRealR F) (.inr (.inr (.inr (.inr ⟨sid, .leak i⟩)))) ×
          List (SID × DhSessFlags))
        (f2 : DhExps → DhMultiState F SID × (SID → Option DuplexState)),
      ((dhMultiMappedOracle F SID (dhTripleOfExps F d) d).handle
        (.inr (.inr (.inr (.inr ⟨sid, .leak i⟩))))).run flMap =
        ProbOracleComp.query (spec := SSP.dynSessionSpec SID (fun _ : Unit => DhExps)) (sid', ())
          >>= (fun e => pure (f1 e)) ∧
      Machine.closeEval (((dhMultiRealMachine F gen SID κ ∅).handle
        (.inr (.inr (.inr (.inr ⟨sid, .leak i⟩))))).run (sm, auths)) =
        (Machine.closeEval (((SSP.parFinLazy fun _ : SID =>
          dhUnitResource (dhResolveExps F κ d none)).handle (sid', ())).run s0)).map
            (fun y => ((f1 y.1).1, f2 y.1)) ∧
      ∀ y ∈ (Machine.closeEval (((SSP.parFinLazy fun _ : SID =>
          dhUnitResource (dhResolveExps F κ d none)).handle (sid', ())).run s0)).support,
        RealEmptyInv F κ d y.2 (f1 y.1).2 (f2 y.1)) := by
  have hr := dhMultiRealMachine_handle_inr_inr_inr F gen κ ∅ (.inr ⟨sid, .leak i⟩) sm auths
  let au := (auths sid).getD { secParam := κ }
  let auths' := Function.update auths sid (some au)
  have hleak : DuplexState.routed (fun _ _ => true) ∅ (.inr (DuplexBackdoor.leak i)) au =
      (.inr (au.get i).msg, au) := rfl
  by_cases hs : ((assocGet flMap sid).getD {}).started i
  · obtain ⟨e0, hs0, -, -⟩ := realEmptyInv_started_some hinv sid i hs
    have hmsg := hinv.slotMsg sid i
    have hf := hinv.flagsEq sid
    have hm := hinv.expsMatch sid
    have hst : ((assocGet sm.sessions sid).getD {}).started i = true := by
      fin_cases i <;> simp_all [DhSessFlags.started, DhSessionState.started]
    have hexp : ((assocGet sm.sessions sid).getD {}).exps = some e0 := hm.1.symm.trans hs0
    have hmsgEq : (au.get i).msg = some (shareWord F d (e0.get i)) := by simp [au, hmsg, hst, hexp]
    refine .inr ⟨sid,
      fun e => (.inr (.inr (.inr (some ((dhTripleOfExps F d e).share i)))), flMap),
      fun _ => (sm, auths'), ?_, ?_, ?_⟩
    · dsimp only [dhMultiMappedOracle, StateT.run]
      simp [hs]
    · rw [closeEval_parFinLazy_unitResource_some _ sid s0 e0 hs0, hr]
      dsimp only [au] at hleak hmsgEq ⊢
      erw [hleak, hmsgEq, PMF.pure_map]
      have htri : (dhTripleOfExps F d e0).share i = shareWord F d (e0.get i) := by
        fin_cases i <;> rfl
      erw [htri]
      rfl
    · intro y hy
      rw [closeEval_parFinLazy_unitResource_some _ sid s0 e0 hs0] at hy
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy
      have hupd : Function.update s0 sid (some e0) = s0 := by
        funext x
        by_cases hx : x = sid
        · subst hx
          erw [Function.update_self, hs0]
        · erw [Function.update_of_ne hx]
      dsimp only
      rw [hupd]
      exact realEmptyInv_update_noop_preserves F sid hinv
  · have hmsg := hinv.slotMsg sid i
    have hf := hinv.flagsEq sid
    have hst : ((assocGet sm.sessions sid).getD {}).started i = false := by
      fin_cases i <;> simp_all [DhSessFlags.started, DhSessionState.started]
    have hmsgEq : (au.get i).msg = none := by simp [au, hmsg, hst]
    refine .inl ⟨pure (.inr (.inr (.inr none)), flMap), fun _ => (sm, auths'), ?_, ?_, ?_⟩
    · dsimp only [dhMultiMappedOracle, StateT.run]
      simp [hs]
    · rw [hr, ProbComp.eval_pure]
      dsimp only [au] at hleak hmsgEq ⊢
      erw [hleak, hmsgEq, PMF.pure_map]
      rfl
    · intro y hy
      rw [ProbComp.eval_pure] at hy
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy
      exact realEmptyInv_update_noop_preserves F sid hinv

private theorem realEmptyInv_duplex_step (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) {SID : Type} [DecidableEq SID] (κ : ℕ) (d : F.Desc)
    (a : RoutedNetQ 2 (SubSessionInput SID AuthInput) (SubSessionBackdoor SID DuplexBackdoor))
    (s0 : (SSP.parFinLazy fun _ : SID => dhUnitResource (dhResolveExps F κ d none)).State)
    (flMap : List (SID × DhSessFlags)) (sm : DhMultiState F SID)
    (auths : SID → Option DuplexState) (hinv : RealEmptyInv F κ d s0 flMap (sm, auths)) :
    (∃ (p : ProbComp (execSpec 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
          (DhMultiRealQ SID) (DhMultiRealR F) (.inr (.inr (.inr a))) ×
          List (SID × DhSessFlags)))
        (g : List (SID × DhSessFlags) → DhMultiState F SID × (SID → Option DuplexState)),
      ((dhMultiMappedOracle F SID (dhTripleOfExps F d) d).handle
        (.inr (.inr (.inr a)))).run flMap = ProbOracleComp.sample p ∧
      Machine.closeEval (((dhMultiRealMachine F gen SID κ ∅).handle
        (.inr (.inr (.inr a)))).run (sm, auths)) = p.eval.map (fun y => (y.1, g y.2)) ∧
      ∀ y ∈ p.eval.support, RealEmptyInv F κ d s0 y.2 (g y.2)) ∨
    (∃ (sid : SID)
        (f1 : DhExps → execSpec 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
          (DhMultiRealQ SID) (DhMultiRealR F) (.inr (.inr (.inr a))) ×
          List (SID × DhSessFlags))
        (f2 : DhExps → DhMultiState F SID × (SID → Option DuplexState)),
      ((dhMultiMappedOracle F SID (dhTripleOfExps F d) d).handle (.inr (.inr (.inr a)))).run flMap =
        ProbOracleComp.query (spec := SSP.dynSessionSpec SID (fun _ : Unit => DhExps)) (sid, ()) >>=
          (fun e => pure (f1 e)) ∧
      Machine.closeEval (((dhMultiRealMachine F gen SID κ ∅).handle
        (.inr (.inr (.inr a)))).run (sm, auths)) =
        (Machine.closeEval (((SSP.parFinLazy fun _ : SID =>
          dhUnitResource (dhResolveExps F κ d none)).handle (sid, ())).run s0)).map
            (fun y => ((f1 y.1).1, f2 y.1)) ∧
      ∀ y ∈ (Machine.closeEval (((SSP.parFinLazy fun _ : SID =>
          dhUnitResource (dhResolveExps F κ d none)).handle (sid, ())).run s0)).support,
        RealEmptyInv F κ d y.2 (f1 y.1).2 (f2 y.1)) := by
  have hr := dhMultiRealMachine_handle_inr_inr_inr F gen κ ∅ a sm auths
  rcases a with ⟨i, ⟨sid, x⟩⟩ | ⟨sid, b⟩
  · refine .inl ⟨pure (.inr (.inr (.inl none)), flMap), fun _ => (sm, auths), rfl, ?_, ?_⟩
    · simp only [hr, Finset.notMem_empty, ↓reduceIte, ProbComp.eval_pure, PMF.pure_map]
      rfl
    · intro y hy
      rw [ProbComp.eval_pure] at hy
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy
      exact hinv
  · cases b with
    | leak i => exact realEmptyInv_duplex_leak F gen κ d sid i s0 flMap sm auths hinv
    | release i =>
      let fl := (assocGet flMap sid).getD {}
      let flMap' := if fl.started i then assocSet flMap sid (fl.setReleased i) else flMap
      let step := DuplexState.routed (fun _ _ => true) ∅ (.inr (DuplexBackdoor.release i))
        ((auths sid).getD { secParam := κ })
      refine .inl ⟨pure (.inr (.inr (.inr none)), flMap'),
        fun _ => (sm, Function.update auths sid (some step.2)), rfl, ?_, ?_⟩
      · rw [hr, ProbComp.eval_pure]
        simp only [PMF.pure_map]
        rfl
      · intro y hy
        rw [ProbComp.eval_pure] at hy
        obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy
        exact realEmptyInv_release_preserves F i sid hinv

private theorem eval_runFrom_dhMultiRealMachine_eq_parFinLazy
    (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc)
    {SID : Type} [DecidableEq SID] (κ : ℕ) (d : F.Desc)
    (cont : ProbOracleComp (execSpec 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiRealQ SID) (DhMultiRealR F)) Bool) :
    (Machine.closeEval ((dhMultiRealMachine F gen SID κ ∅).runFrom cont
      ({ secParam := κ, desc := d, sessions := [] }, fun _ => none))).map Prod.fst =
    (Machine.closeEval ((SSP.parFinLazy fun _ : SID =>
      dhUnitResource (dhResolveExps F κ d none)).runFrom
        ((dhMultiMappedOracle F SID (dhTripleOfExps F d) d).runFrom cont [])
        (fun _ => none))).map (fun x => x.1.1) := by
  symm
  refine eval_runFrom_eq_parFinLazy_comp_prob_inv
    (M₀ := dhUnitResource (dhResolveExps F κ d none))
    (dhMultiMappedOracle F SID (dhTripleOfExps F d) d) (dhMultiRealMachine F gen SID κ ∅)
    (RealEmptyInv F κ d)
    (fun s0 flMap s2 hinv q => by
      rcases s2 with ⟨sm, auths⟩
      rcases q with ⟨i, ⟨sid, inp⟩⟩ | ⟨i, req⟩ | ⟨⟨⟩ | a⟩
      · cases inp with
        | params =>
          refine .inl ⟨pure (some (.inl d), flMap), fun _ => (sm, auths), rfl, ?_, ?_⟩
          · erw [dhMultiRealMachine_handle_inl_params _ _ _ _ (Finset.notMem_empty i),
              hinv.descEq, Machine.closeEval_pure, ProbComp.eval_pure, PMF.pure_map]
          · intro y hy
            rw [ProbComp.eval_pure] at hy
            obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy
            exact hinv
        | key =>
          obtain ⟨hkey1, hkey2⟩ := realEmptyInv_key_step F gen κ d i sid s0 flMap sm auths hinv
          refine .inr ⟨sid, _, fun e =>
            let res := dhMultiRealKeyStep F d i e ((assocGet sm.sessions sid).getD {})
              ((auths sid).getD { secParam := κ })
            ({ sm with sessions := assocSet sm.sessions sid res.2.1 },
              Function.update auths sid (some res.2.2)),
            rfl, hkey1, hkey2⟩
      · refine .inl ⟨pure (.inl none, flMap), fun _ => (sm, auths), rfl, ?_, ?_⟩
        · erw [dhMultiRealMachine_handle_inr_inl, Machine.closeEval_pure, ProbComp.eval_pure,
            PMF.pure_map]
          rfl
        · intro y hy
          rw [ProbComp.eval_pure] at hy
          obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy
          exact hinv
      · refine .inl ⟨pure (.inr (.inl (some d)), flMap), fun _ => (sm, auths), rfl, ?_, ?_⟩
        · erw [dhMultiRealMachine_handle_inr_inr_inl, hinv.descEq, Machine.closeEval_pure,
            ProbComp.eval_pure, PMF.pure_map]
        · intro y hy
          rw [ProbComp.eval_pure] at hy
          obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy
          exact hinv
      · exact realEmptyInv_duplex_step F gen κ d a s0 flMap sm auths hinv)
    cont (fun _ => none) [] ({ secParam := κ, desc := d, sessions := [] }, fun _ => none)
    { secEq := rfl, descEq := rfl, flagsEq := fun _ => ⟨rfl, rfl, rfl, rfl⟩,
      expsMatch := fun _ => ⟨rfl, fun _ => rfl, fun _ h => by simp at h⟩,
      slotMsg := fun _ j => by fin_cases j <;> rfl,
      relImp := fun _ j h => by
        fin_cases j <;> simp only [DuplexState.get, Option.getD] at h <;> cases h }

/-- Exact all-honest (`C = ∅`) real-world execution equals the `parFinLazy` `dhRealTriple` tuple
world. -/
theorem eval_exec_dhMultiReal_empty (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) {SID : Type} [DecidableEq SID] {AdvQ AdvR : Type}
    (A : ExecAdversary 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiNetQ SID) (DhNetR F) AdvQ AdvR)
    (Z : Environment 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool) AdvQ AdvR)
    (κ : ℕ) (aux : List Bool) :
    (exec (dhMultiReal F gen SID) A ∅ Z κ aux).eval =
      (gen κ).eval.bind fun d =>
        ((SSP.parFinLazy fun _ : SID => dhUnitResource (dhRealTriple F κ d)).run
          ((dhMultiTupleOracle F SID d).link (absorbAdversary ∅ A Z κ aux))).eval := by
  rw [exec_eq_exec_dummy (dhMultiReal F gen SID) A ∅ Z κ aux, exec_dummyAdversary]
  set Z' := absorbAdversary ∅ A Z κ aux
  dsimp only [Machine.run, Machine.link]
  have hinitR : (dhMultiRealMachine F gen SID κ ∅).init =
      (fun d => (({ secParam := κ, desc := d, sessions := [] } : DhMultiState F SID),
        fun _ => none)) <$> gen κ := by
    dsimp only [dhMultiRealMachine, corruptRouter, dhMultiReal, compose, dhMultiProtocol,
      hybridWrap, IdealFunctionality.multiSessionProtocol, Machine.comp,
      IdealFunctionality.toProtocol]
    simp only [bind_pure_comp, Functor.map_map]
    rfl
  erw [hinitR, ProbOracleComp.sample_map, bind_map_left, Machine.closeProgram_bind,
    Machine.closeProgram_sample, ProbComp.eval_bind]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun d _ => ?_
  rw [Machine.closeProgram_map, ProbComp.eval_map]
  change (Machine.closeEval ((dhMultiRealMachine F gen SID κ ∅).runFrom Z'
      ({ secParam := κ, desc := d, sessions := [] }, fun _ => none))).map Prod.fst = _
  have hstep1 := eval_runFrom_dhMultiRealMachine_eq_parFinLazy F gen κ d Z'
  have hstep2 := eval_runFrom_parFinLazy_map_unitResource F d (dhResolveExps F κ d none)
    (dhRealTriple F κ d) (dhTripleOfExps F d) (eval_dhRealTriple_eq_exps F κ d) Z'
    (fun _ => none) (fun _ => none) (fun _ => rfl) []
  erw [eval_parFinLazy_comp_eq_run (dhRealTriple F κ d) (dhMultiTupleOracle F SID d) [] rfl]
  exact hstep1.trans hstep2

/-! ### All-honest ideal world equals `parFinLazy` over `dhRandomTriple` -/

/-- Exact ideal-world per-session triple distribution for group `d`. -/
@[expose] noncomputable def dhRandomTriple (F : DecodablePrimeOrderGroupFamily) (κ : ℕ)
    (d : F.Desc) : ProbComp (DhTriple F) := do
  let x0 ← F.sampleExp κ d
  let x1 ← F.sampleExp κ d
  let k ← uniformKey F d
  return { share0 := shareWord F d x0, share1 := shareWord F d x1, key := k }

private noncomputable def dhIdealPairDraw (F : DecodablePrimeOrderGroupFamily) (κ : ℕ)
    (d : F.Desc) : ProbComp (DhExps × List Bool) := do
  let e ← dhResolveExps F κ d none
  let k ← uniformKey F d
  return (e, k)

private def dhRandomTripleOfPair (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (p : DhExps × List Bool) : DhTriple F :=
  { share0 := shareWord F d p.1.exp0, share1 := shareWord F d p.1.exp1, key := p.2 }

private theorem eval_dhRandomTriple_eq_pair (F : DecodablePrimeOrderGroupFamily) (κ : ℕ)
    (d : F.Desc) :
    (dhRandomTriple F κ d).eval =
      (dhIdealPairDraw F κ d).eval.map (dhRandomTripleOfPair F d) := by
  simp only [dhRandomTriple, dhIdealPairDraw, dhRandomTripleOfPair, dhResolveExps,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, PMF.bind_bind,
    PMF.pure_bind, shareWord_mod]

private abbrev DhIdealExpsState (SID : Type) : Type :=
  List (SID × DhSimState) × List (SID × KeState)

private def keReq (ke : KeState) (i : Fin 2) : Bool :=
  if i = 0 then ke.req0 else ke.req1

@[reducible] private noncomputable def dhMultiIdealExpsOracle
    (F : DecodablePrimeOrderGroupFamily) (SID : Type) [DecidableEq SID]
    (κ : ℕ) (d : F.Desc) (discardOnKey : Bool) :
    Machine (SSP.dynSessionSpec SID (fun _ : Unit => DhExps))
      (execSpec 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
        (DhMultiRealQ SID) (DhMultiRealR F)) where
  State := DhIdealExpsState SID
  init := pure ([], [])
  handle
    | .inl (i, req) => fun (simMap, keMap) =>
        match req.input with
        | .params => pure (some (.inl d), (simMap, keMap))
        | .key => do
          let ke0 := (assocGet keMap req.ssid).getD
            { secParam := κ, external := false, key := none }
          let ke1 ←
            if ke0.key.isNone then do
              let k ← ProbOracleComp.sample (uniformKey F d)
              pure { ke0 with key := some k }
            else pure ke0
          let (out, ke2) := KeState.input i ke1
          if discardOnKey then
            let _ ← ProbOracleComp.query
              (spec := SSP.dynSessionSpec SID (fun _ : Unit => DhExps)) (req.ssid, ())
            pure (Sum.inr <$> out, (simMap, assocSet keMap req.ssid ke2))
          else
            pure (Sum.inr <$> out, (simMap, assocSet keMap req.ssid ke2))
    | .inr (.inl _) => fun s => pure (.inl none, s)
    | .inr (.inr (.inl ())) => fun s => pure (.inr (.inl (some d)), s)
    | .inr (.inr (.inr a)) => fun (simMap, keMap) =>
        let sid := routedNetSID a
        let sim0 := (assocGet simMap sid).getD { auth := { secParam := κ } }
        let ke0 := (assocGet keMap sid).getD { secParam := κ, external := false, key := none }
        if ke0.req0 || ke0.req1 then do
          let e ← ProbOracleComp.query
            (spec := SSP.dynSessionSpec SID (fun _ : Unit => DhExps)) (sid, ())
          let (r, (sim1, ke1)) := dhMultiIdealDuplexStep F κ ∅ (routedNetToSingle a) e sim0 d ke0
          pure (.inr (.inr r), (assocSet simMap sid sim1, assocSet keMap sid ke1))
        else
          let step := DuplexState.routed (fun _ _ => true) ∅ (routedNetToSingle a)
            { sim0.auth with secParam := κ }
          pure (.inr (.inr step.1), (assocSet simMap sid { sim0 with auth := step.2 }, keMap))

private theorem dhMultiIdealMachine_handle_inl_key_empty (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) {SID : Type} [DecidableEq SID] (κ : ℕ) (i : Fin 2) (sid : SID)
    (sim : List (SID × DhSimState)) (ke : KeGroupMultiState F SID) (hext : ke.external = false) :
    Machine.closeEval
      (((dhMultiIdealMachine F gen SID κ ∅).handle (.inl (i, ⟨sid, .key⟩))).run (sim, ke)) =
    let ke0 := (assocGet ke.sessions sid).getD ke.emptySession
    (if ke0.key.isNone then
      (uniformKey F ke.desc).eval.map fun k => { ke0 with key := some k }
     else PMF.pure ke0).map fun ke1 =>
      let (out, ke2) := KeState.input i ke1
      (Sum.inr <$> out, (sim, { ke with sessions := assocSet ke.sessions sid ke2 })) := by
  erw [execMachine_handle_inl_of_notMem _ _ _ _ (Finset.notMem_empty i), Machine.closeEval_map]
  change (Machine.closeEval (ProbOracleComp.sample (KeGroupMultiState.input i ⟨sid, .key⟩
    ke))).map _ = _
  rw [Machine.closeEval_sample]
  simp only [KeGroupMultiState.input, KeGroupMultiState.resolveKey, hext, Bool.not_false,
    Bool.true_and, ProbComp.eval_bind, ProbComp.eval_pure]
  cases hkey : ((assocGet ke.sessions sid).getD ke.emptySession).key with
  | none =>
    simp [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_apply]; rfl
  | some k =>
    simp [PMF.map, PMF.pure_bind, Function.comp_apply]; rfl

private theorem dhMultiIdealMachine_handle_inr_inr_inr_empty (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) {SID : Type} [DecidableEq SID] (κ : ℕ)
    (a : RoutedNetQ 2 (SubSessionInput SID AuthInput) (SubSessionBackdoor SID DuplexBackdoor))
    (sim : List (SID × DhSimState)) (ke : KeGroupMultiState F SID) (hsec : ke.secParam = κ) :
    Machine.closeEval
      (((dhMultiIdealMachine F gen SID κ ∅).handle (.inr (.inr (.inr a)))).run (sim, ke)) =
    let sid := routedNetSID a
    let sess := (assocGet sim sid).getD { auth := { secParam := κ } }
    let ke0 := (assocGet ke.sessions sid).getD ke.emptySession
    let sessInit := assocSet ke.sessions sid ke0
    if ke0.req0 || ke0.req1 then
      (dhResolveExps F κ ke.desc sess.exps).eval.map fun e =>
        let res := dhMultiIdealDuplexStep F κ ∅ (routedNetToSingle a) e sess ke.desc ke0
        ((Sum.inr (.inr res.1) : DhMultiRealR F),
          (assocSet sim sid res.2.1, { ke with sessions := assocSet ke.sessions sid res.2.2 }))
    else
      let step := DuplexState.routed (fun _ _ => true) ∅ (routedNetToSingle a)
        { sess.auth with secParam := κ }
      PMF.pure ((Sum.inr (.inr step.1) : DhMultiRealR F),
        (assocSet sim sid { sess with auth := step.2 }, { ke with sessions := sessInit })) := by
  erw [execMachine_handle_inr, Machine.closeEval_map, closeEval_runFrom_liftNet]
  dsimp only [liftAdversary, Machine.liftRight, dhMultiSim, StateT.run]
  erw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
  let sessInit := assocSet ke.sessions (routedNetSID a)
    ((assocGet ke.sessions (routedNetSID a)).getD ke.emptySession)
  let ke' : KeGroupMultiState F SID := { ke with sessions := sessInit }
  have hst : Machine.closeEval
      (((corruptRouter ∅ ((fkeGroupMulti F gen SID).toProtocol κ ∅)).handle
        (.inr (.inr (.inr ⟨routedNetSID a, .status⟩)))).run ke) =
      PMF.pure (.inr { desc := ke.desc, req0 := ((assocGet ke.sessions (routedNetSID a)).getD
          ke.emptySession).req0, req1 := ((assocGet ke.sessions (routedNetSID a)).getD
          ke.emptySession).req1 }, ke') := by
    erw [closeEval_corruptRouter_ideal_inr ∅ (fkeGroupMulti F gen SID) κ
      (.inr ⟨routedNetSID a, .status⟩) ke]
    simp [fkeGroupMulti, KeGroupMultiState.backdoor, KeState.backdoor, sessInit, ke',
      StateT.run, ProbComp.eval_pure, PMF.pure_map]
    rfl
  erw [hst, PMF.pure_bind]
  dsimp only
  simp only [ne_eq, not_true_eq_false, false_or, ← Bool.or_eq_true]
  split_ifs with hreq
  · erw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.map_bind, PMF.bind_bind,
      ← PMF.bind_pure_comp]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun e _ => ?_
    dsimp only [dhMultiIdealDuplexStep, Function.comp_apply]
    erw [PMF.pure_bind]
    have hcur : (assocGet ke'.sessions (routedNetSID a)).getD ke'.emptySession =
        (assocGet ke.sessions (routedNetSID a)).getD ke.emptySession := by
      simp [ke', sessInit, KeGroupMultiState.emptySession]
    erw [ProbOracleComp.runWith_bind,
      runWith_dhMultiCallBackdoors F gen κ ∅ (routedNetSID a) _ ke' _ hcur,
      PMF.pure_bind, ProbOracleComp.runWith_pure, PMF.pure_map]
    simp only [ke', sessInit]
    split_ifs with hqs
    · rw [hqs]; simp [KeGroupMultiState.emptySession, hsec]; rfl
    · simp [assocSet_assocSet_self, KeGroupMultiState.emptySession, hsec]; rfl
  · erw [ProbOracleComp.runWith_pure]
    simp only [PMF.pure_map, ke', sessInit, KeGroupMultiState.emptySession, hsec]
    rfl

private structure IdealLazyInv1 (F : DecodablePrimeOrderGroupFamily) {SID : Type} [DecidableEq SID]
    (κ : ℕ) (d : F.Desc)
    (s0 : (SSP.parFinLazy fun _ : SID => dhUnitResource (dhResolveExps F κ d none)).State)
    (s1 : DhIdealExpsState SID)
    (s2 : List (SID × DhSimState) × KeGroupMultiState F SID) : Prop where
  simEq : s1.1 = s2.1
  secEq : s2.2.secParam = κ
  extFalse : s2.2.external = false
  descEq : s2.2.desc = d
  keEq : ∀ sid,
    (assocGet s1.2 sid).getD { secParam := κ, external := false, key := none } =
      (assocGet s2.2.sessions sid).getD s2.2.emptySession
  expsMatch : ∀ sid,
    let sim := (assocGet s1.1 sid).getD { auth := { secParam := κ } }
    s0 sid = sim.exps ∧
    (∀ e, s0 sid = some e → e.exp0 < F.order d ∧ e.exp1 < F.order d)

private theorem idealLazyInv1_key_step (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) {SID : Type} [DecidableEq SID] (κ : ℕ) (d : F.Desc)
    (i : Fin 2) (sid : SID)
    (s0 : (SSP.parFinLazy fun _ : SID => dhUnitResource (dhResolveExps F κ d none)).State)
    (s1 : DhIdealExpsState SID)
    (s2 : List (SID × DhSimState) × KeGroupMultiState F SID)
    (hinv : IdealLazyInv1 F κ d s0 s1 s2) :
    ∃ (p : ProbComp (execSpec 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
          (DhMultiRealQ SID) (DhMultiRealR F) (.inl (i, ⟨sid, .key⟩)) × DhIdealExpsState SID))
        (g : DhIdealExpsState SID → List (SID × DhSimState) × KeGroupMultiState F SID),
      ((dhMultiIdealExpsOracle F SID κ d false).handle (.inl (i, ⟨sid, .key⟩))).run s1 =
        ProbOracleComp.sample p ∧
      Machine.closeEval (((dhMultiIdealMachine F gen SID κ ∅).handle
        (.inl (i, ⟨sid, .key⟩))).run s2) = p.eval.map (fun y => (y.1, g y.2)) ∧
      ∀ y ∈ p.eval.support, IdealLazyInv1 F κ d s0 y.2 (g y.2) := by
  let ke0 := (assocGet s1.2 sid).getD { secParam := κ, external := false, key := none }
  let p : ProbComp (execSpec 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiRealQ SID) (DhMultiRealR F) (.inl (i, ⟨sid, .key⟩)) × DhIdealExpsState SID) := do
    let ke1 ← if ke0.key.isNone then (fun k => { ke0 with key := some k }) <$> uniformKey F d
      else pure ke0
    let (out, ke2) := KeState.input i ke1
    pure (Sum.inr <$> out, (s1.1, assocSet s1.2 sid ke2))
  let g : DhIdealExpsState SID → List (SID × DhSimState) × KeGroupMultiState F SID :=
    fun q =>
      let ks := s2.2
      let keQ := (assocGet q.2 sid).getD { secParam := κ, external := false, key := none }
      (q.1, { ks with sessions := assocSet ks.sessions sid keQ })
  have h1 : ((dhMultiIdealExpsOracle F SID κ d false).handle (.inl (i, ⟨sid, .key⟩))).run s1 =
      ProbOracleComp.sample p := by
    rcases s1 with ⟨sim1, ke1⟩
    dsimp only [dhMultiIdealExpsOracle, StateT.run, p, ke0]
    cases hk : ((assocGet ke1 sid).getD { secParam := κ, external := false, key := none }).key
    · simp only [Option.isNone_none, ↓reduceIte, bind_pure_comp, pure_bind]; rfl
    · simp
  have h2 := dhMultiIdealMachine_handle_inl_key_empty F gen κ i sid s2.1 s2.2 hinv.extFalse
  rw [hinv.descEq, ← hinv.keEq sid, ← hinv.simEq] at h2
  refine ⟨p, g, h1, ?_, fun y hy => ?_⟩
  · rw [show s2 = (s1.1, s2.2) from Prod.ext hinv.simEq.symm rfl]
    refine h2.trans ?_
    dsimp only [p, g, ke0]
    cases hk : ((assocGet s1.2 sid).getD { secParam := κ, external := false, key := none }).key <;>
      · simp [assocGet_assocSet_self, Option.getD_some, hinv.descEq, ProbComp.eval_map,
          ProbComp.eval_pure, PMF.map_comp, Function.comp_def]
        rfl
  · dsimp only [p, ke0] at hy
    cases hk : ((assocGet s1.2 sid).getD { secParam := κ, external := false, key := none }).key
    · simp only [hk, Option.isNone_none, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_map,
        ProbComp.eval_pure] at hy
      rcases (PMF.mem_support_bind_iff _ _ _).mp hy with ⟨ke1', -, hyEq⟩
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp hyEq
      refine ⟨rfl, hinv.secEq, hinv.extFalse, hinv.descEq, fun x => ?_, hinv.expsMatch⟩
      by_cases hx : x = sid
      · subst hx; simp [g, KeGroupMultiState.emptySession, hinv.secEq, hinv.extFalse]
      · simp only [g, assocGet_assocSet_ne _ hx]; exact hinv.keEq x
    · simp only [hk, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at hy
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy
      refine ⟨rfl, hinv.secEq, hinv.extFalse, hinv.descEq, fun x => ?_, hinv.expsMatch⟩
      by_cases hx : x = sid
      · subst hx; simp [g, hinv.keEq x]
      · simp only [g, assocGet_assocSet_ne _ hx]; exact hinv.keEq x

private theorem idealLazyInv1_duplex_step_ready_inv (F : DecodablePrimeOrderGroupFamily)
    {SID : Type} [DecidableEq SID] (κ : ℕ) (d : F.Desc)
    (a : RoutedNetQ 2 (SubSessionInput SID AuthInput) (SubSessionBackdoor SID DuplexBackdoor))
    (s0 : (SSP.parFinLazy fun _ : SID => dhUnitResource (dhResolveExps F κ d none)).State)
    (s1 : DhIdealExpsState SID)
    (s2 : List (SID × DhSimState) × KeGroupMultiState F SID)
    (hinv : IdealLazyInv1 F κ d s0 s1 s2)
    (y : DhExps × (SSP.parFinLazy fun _ : SID => dhUnitResource (dhResolveExps F κ d none)).State)
    (hy : y ∈ (Machine.closeEval (((SSP.parFinLazy fun _ : SID =>
      dhUnitResource (dhResolveExps F κ d none)).handle (routedNetSID a, ())).run s0)).support) :
    let sid := routedNetSID a
    let sim0 := (assocGet s1.1 sid).getD { auth := { secParam := κ } }
    let ke0 := (assocGet s1.2 sid).getD { secParam := κ, external := false, key := none }
    let r := dhMultiIdealDuplexStep F κ ∅ (routedNetToSingle a) y.1 sim0 d ke0
    IdealLazyInv1 F κ d y.2 (assocSet s1.1 sid r.2.1, assocSet s1.2 sid r.2.2)
      (assocSet s1.1 sid r.2.1, { s2.2 with sessions := assocSet s2.2.sessions sid r.2.2 }) := by
  let sid := routedNetSID a
  have hm := hinv.expsMatch sid
  have hsup : y.2 = Function.update s0 sid (some y.1) ∧
      y.1.exp0 < F.order d ∧ y.1.exp1 < F.order d := by
    cases hs0 : s0 sid with
    | none =>
      rw [closeEval_parFinLazy_unitResource_none _ sid s0 hs0] at hy
      rcases (PMF.mem_support_map_iff _ _ _).mp hy with ⟨e, he, hyEq⟩
      obtain ⟨hl0, hl1⟩ := mem_support_dhResolveExps he
      subst hyEq
      exact ⟨rfl, hl0, hl1⟩
    | some e0 =>
      rw [closeEval_parFinLazy_unitResource_some _ sid s0 e0 hs0] at hy
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy
      exact ⟨rfl, hm.2 e0 hs0⟩
  refine ⟨rfl, hinv.secEq, hinv.extFalse, hinv.descEq, fun x => ?_, fun x => ?_⟩
  · by_cases hx : x = sid
    · subst hx
      simp [sid, dhMultiIdealDuplexStep, KeGroupMultiState.emptySession, hinv.secEq, hinv.extFalse]
    · simpa only [sid, KeGroupMultiState.emptySession, assocGet_assocSet_ne _ hx] using hinv.keEq x
  · by_cases hx : x = sid
    · subst hx
      dsimp only [sid] at hsup ⊢
      have hself :
          Function.update s0 (routedNetSID a) (some y.1) (routedNetSID a) = some y.1 := by
        erw [Function.update_self]
      simp only [dhMultiIdealDuplexStep, assocGet_assocSet_self, Option.getD_some, hsup.1]
      refine ⟨hself, fun e' he' => ?_⟩
      rw [hself] at he'
      obtain rfl := Option.some.inj he'
      exact ⟨hsup.2.1, hsup.2.2⟩
    · have hmx := hinv.expsMatch x
      have hupd : Function.update s0 sid (some y.1) x = s0 x := by
        erw [Function.update_of_ne hx]
      dsimp only at hmx
      rw [hsup.1, hupd, assocGet_assocSet_ne _ hx]
      exact hmx

private theorem idealLazyInv1_duplex_step_ready (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) {SID : Type} [DecidableEq SID] (κ : ℕ) (d : F.Desc)
    (a : RoutedNetQ 2 (SubSessionInput SID AuthInput) (SubSessionBackdoor SID DuplexBackdoor))
    (s0 : (SSP.parFinLazy fun _ : SID => dhUnitResource (dhResolveExps F κ d none)).State)
    (s1 : DhIdealExpsState SID)
    (s2 : List (SID × DhSimState) × KeGroupMultiState F SID)
    (hinv : IdealLazyInv1 F κ d s0 s1 s2)
    (hreq : (((assocGet s1.2 (routedNetSID a)).getD
        { secParam := κ, external := false, key := none }).req0 ||
      ((assocGet s1.2 (routedNetSID a)).getD
        { secParam := κ, external := false, key := none }).req1) = true) :
    ∃ (sid : SID)
        (f1 : DhExps → execSpec 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
          (DhMultiRealQ SID) (DhMultiRealR F) (.inr (.inr (.inr a))) × DhIdealExpsState SID)
        (f2 : DhExps → List (SID × DhSimState) × KeGroupMultiState F SID),
      ((dhMultiIdealExpsOracle F SID κ d false).handle (.inr (.inr (.inr a)))).run s1 =
        ProbOracleComp.query (spec := SSP.dynSessionSpec SID (fun _ : Unit => DhExps)) (sid, ()) >>=
          (fun e => pure (f1 e)) ∧
      Machine.closeEval (((dhMultiIdealMachine F gen SID κ ∅).handle
        (.inr (.inr (.inr a)))).run s2) =
        (Machine.closeEval (((SSP.parFinLazy fun _ : SID =>
          dhUnitResource (dhResolveExps F κ d none)).handle (sid, ())).run s0)).map
            (fun y => ((f1 y.1).1, f2 y.1)) ∧
      ∀ y ∈ (Machine.closeEval (((SSP.parFinLazy fun _ : SID =>
          dhUnitResource (dhResolveExps F κ d none)).handle (sid, ())).run s0)).support,
        IdealLazyInv1 F κ d y.2 (f1 y.1).2 (f2 y.1) := by
  let sid := routedNetSID a
  let sim0 := (assocGet s1.1 sid).getD { auth := { secParam := κ } }
  let ke0 := (assocGet s1.2 sid).getD { secParam := κ, external := false, key := none }
  have h2 := dhMultiIdealMachine_handle_inr_inr_inr_empty F gen κ a s2.1 s2.2 hinv.secEq
  dsimp only at h2
  rw [hinv.descEq, ← hinv.simEq, ← hinv.keEq sid] at h2
  refine ⟨sid,
    fun e =>
      let (r, (sim1, ke1)) := dhMultiIdealDuplexStep F κ ∅ (routedNetToSingle a) e sim0 d ke0
      (.inr (.inr r), (assocSet s1.1 sid sim1, assocSet s1.2 sid ke1)),
    fun e =>
      let (r, (sim1, ke1)) := dhMultiIdealDuplexStep F κ ∅ (routedNetToSingle a) e sim0 d ke0
      (assocSet s1.1 sid sim1, { s2.2 with sessions := assocSet s2.2.sessions sid ke1 }),
    ?_, ?_, fun y hy => idealLazyInv1_duplex_step_ready_inv F κ d a s0 s1 s2 hinv y hy⟩
  · dsimp only [dhMultiIdealExpsOracle, StateT.run]
    simp only [hreq, ↓reduceIte]
    rfl
  · dsimp only [sid] at h2
    simp only [hreq, ↓reduceIte] at h2
    have hm := hinv.expsMatch sid
    cases hs0 : s0 sid with
    | none =>
      have hex : sim0.exps = none := hm.1.symm.trans hs0
      rw [show s2 = (s1.1, s2.2) from Prod.ext hinv.simEq.symm rfl]
      erw [closeEval_parFinLazy_unitResource_none _ sid s0 hs0, h2, hex, PMF.map_comp]
      refine congrArg (fun fn => PMF.map fn (dhResolveExps F κ d none).eval) (funext fun e => ?_)
      dsimp only [sim0, ke0, sid]
      rw [hinv.descEq]
      rfl
    | some e0 =>
      have hex : sim0.exps = some e0 := hm.1.symm.trans hs0
      rw [show s2 = (s1.1, s2.2) from Prod.ext hinv.simEq.symm rfl]
      erw [closeEval_parFinLazy_unitResource_some _ sid s0 e0 hs0, h2, hex,
        dhResolveExps_some_eq (hm.2 e0 hs0).1 (hm.2 e0 hs0).2, ProbComp.eval_pure]
      simp only [PMF.pure_map]
      conv_rhs => erw [PMF.pure_map]
      dsimp only [sim0, ke0, sid]
      rw [hinv.descEq]
      rfl

private theorem idealLazyInv1_duplex_step_idle (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) {SID : Type} [DecidableEq SID] (κ : ℕ) (d : F.Desc)
    (a : RoutedNetQ 2 (SubSessionInput SID AuthInput) (SubSessionBackdoor SID DuplexBackdoor))
    (s0 : (SSP.parFinLazy fun _ : SID => dhUnitResource (dhResolveExps F κ d none)).State)
    (s1 : DhIdealExpsState SID)
    (s2 : List (SID × DhSimState) × KeGroupMultiState F SID)
    (hinv : IdealLazyInv1 F κ d s0 s1 s2)
    (hreq : (((assocGet s1.2 (routedNetSID a)).getD
        { secParam := κ, external := false, key := none }).req0 ||
      ((assocGet s1.2 (routedNetSID a)).getD
        { secParam := κ, external := false, key := none }).req1) ≠ true) :
    ∃ (p : ProbComp (execSpec 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
          (DhMultiRealQ SID) (DhMultiRealR F) (.inr (.inr (.inr a))) × DhIdealExpsState SID))
        (g : DhIdealExpsState SID → List (SID × DhSimState) × KeGroupMultiState F SID),
      ((dhMultiIdealExpsOracle F SID κ d false).handle (.inr (.inr (.inr a)))).run s1 =
        ProbOracleComp.sample p ∧
      Machine.closeEval (((dhMultiIdealMachine F gen SID κ ∅).handle
        (.inr (.inr (.inr a)))).run s2) = p.eval.map (fun y => (y.1, g y.2)) ∧
      ∀ y ∈ p.eval.support, IdealLazyInv1 F κ d s0 y.2 (g y.2) := by
  let sid := routedNetSID a
  let sim0 := (assocGet s1.1 sid).getD { auth := { secParam := κ } }
  let ke0 := (assocGet s1.2 sid).getD { secParam := κ, external := false, key := none }
  let step := DuplexState.routed (fun _ _ => true) ∅ (routedNetToSingle a)
    { sim0.auth with secParam := κ }
  let sessInit := assocSet s2.2.sessions sid ke0
  have h2 := dhMultiIdealMachine_handle_inr_inr_inr_empty F gen κ a s2.1 s2.2 hinv.secEq
  dsimp only at h2
  rw [hinv.descEq, ← hinv.simEq, ← hinv.keEq sid] at h2
  have hreqF : (((assocGet s1.2 (routedNetSID a)).getD
      { secParam := κ, external := false, key := none }).req0 ||
    ((assocGet s1.2 (routedNetSID a)).getD
      { secParam := κ, external := false, key := none }).req1) = false :=
    Bool.eq_false_iff.mpr hreq
  refine ⟨pure (.inr (.inr step.1), (assocSet s1.1 sid { sim0 with auth := step.2 }, s1.2)),
    fun p => (p.1, { s2.2 with sessions := sessInit }), ?_, ?_, ?_⟩
  · dsimp only [dhMultiIdealExpsOracle, StateT.run]
    simp only [hreqF, Bool.false_eq_true, ↓reduceIte]
    rfl
  · dsimp only [sid] at h2
    simp only [hreqF, Bool.false_eq_true, ↓reduceIte] at h2
    have hds : s2.2.desc = d := hinv.descEq
    erw [show s2 = (s1.1, s2.2) from Prod.ext hinv.simEq.symm rfl, h2, ProbComp.eval_pure]
    simp only [hds, PMF.pure_map]
    rfl
  · intro y hy
    rw [ProbComp.eval_pure] at hy
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy
    refine ⟨rfl, hinv.secEq, hinv.extFalse, hinv.descEq, fun x => ?_, fun x => ?_⟩
    · by_cases hx : x = sid
      · subst hx
        simp [sessInit, ke0, KeGroupMultiState.emptySession, hinv.secEq, hinv.extFalse]
      · simpa only [sessInit, KeGroupMultiState.emptySession, assocGet_assocSet_ne _ hx] using
          hinv.keEq x
    · by_cases hx : x = sid
      · subst hx
        have hmx := hinv.expsMatch sid
        dsimp only at hmx
        simpa [assocGet_assocSet_self] using hmx
      · have hmx := hinv.expsMatch x
        dsimp only at hmx
        simpa only [assocGet_assocSet_ne _ hx] using hmx

private theorem idealLazyInv1_duplex_step (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) {SID : Type} [DecidableEq SID] (κ : ℕ) (d : F.Desc)
    (a : RoutedNetQ 2 (SubSessionInput SID AuthInput) (SubSessionBackdoor SID DuplexBackdoor))
    (s0 : (SSP.parFinLazy fun _ : SID => dhUnitResource (dhResolveExps F κ d none)).State)
    (s1 : DhIdealExpsState SID)
    (s2 : List (SID × DhSimState) × KeGroupMultiState F SID)
    (hinv : IdealLazyInv1 F κ d s0 s1 s2) :
    (∃ (p : ProbComp (execSpec 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
          (DhMultiRealQ SID) (DhMultiRealR F) (.inr (.inr (.inr a))) × DhIdealExpsState SID))
        (g : DhIdealExpsState SID → List (SID × DhSimState) × KeGroupMultiState F SID),
      ((dhMultiIdealExpsOracle F SID κ d false).handle (.inr (.inr (.inr a)))).run s1 =
        ProbOracleComp.sample p ∧
      Machine.closeEval (((dhMultiIdealMachine F gen SID κ ∅).handle
        (.inr (.inr (.inr a)))).run s2) = p.eval.map (fun y => (y.1, g y.2)) ∧
      ∀ y ∈ p.eval.support, IdealLazyInv1 F κ d s0 y.2 (g y.2)) ∨
    (∃ (sid : SID)
        (f1 : DhExps → execSpec 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
          (DhMultiRealQ SID) (DhMultiRealR F) (.inr (.inr (.inr a))) × DhIdealExpsState SID)
        (f2 : DhExps → List (SID × DhSimState) × KeGroupMultiState F SID),
      ((dhMultiIdealExpsOracle F SID κ d false).handle (.inr (.inr (.inr a)))).run s1 =
        ProbOracleComp.query (spec := SSP.dynSessionSpec SID (fun _ : Unit => DhExps)) (sid, ()) >>=
          (fun e => pure (f1 e)) ∧
      Machine.closeEval (((dhMultiIdealMachine F gen SID κ ∅).handle
        (.inr (.inr (.inr a)))).run s2) =
        (Machine.closeEval (((SSP.parFinLazy fun _ : SID =>
          dhUnitResource (dhResolveExps F κ d none)).handle (sid, ())).run s0)).map
            (fun y => ((f1 y.1).1, f2 y.1)) ∧
      ∀ y ∈ (Machine.closeEval (((SSP.parFinLazy fun _ : SID =>
          dhUnitResource (dhResolveExps F κ d none)).handle (sid, ())).run s0)).support,
        IdealLazyInv1 F κ d y.2 (f1 y.1).2 (f2 y.1)) := by
  by_cases hreq :
      ((assocGet s1.2 (routedNetSID a)).getD
          { secParam := κ, external := false, key := none }).req0 ||
        ((assocGet s1.2 (routedNetSID a)).getD
          { secParam := κ, external := false, key := none }).req1
  · exact .inr (idealLazyInv1_duplex_step_ready F gen κ d a s0 s1 s2 hinv hreq)
  · exact .inl (idealLazyInv1_duplex_step_idle F gen κ d a s0 s1 s2 hinv hreq)

private theorem eval_runFrom_dhMultiIdeal_empty_step2_key (F : DecodablePrimeOrderGroupFamily)
    {SID : Type} [DecidableEq SID] (κ : ℕ) (d : F.Desc) {β : Type} (i : Fin 2) (sid : SID)
    (k : Option (F.Desc ⊕ List Bool) →
      ProbOracleComp (execSpec 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
        (DhMultiRealQ SID) (DhMultiRealR F)) β)
    (s0 : (SSP.parFinLazy fun _ : SID => dhUnitResource (dhResolveExps F κ d none)).State)
    (s1 : DhIdealExpsState SID)
    (ih : ∀ r s0' s1',
      (Machine.closeEval ((SSP.parFinLazy fun _ : SID =>
        dhUnitResource (dhResolveExps F κ d none)).runFrom
          ((dhMultiIdealExpsOracle F SID κ d true).runFrom (k r) s1') s0')).map Prod.fst =
      (Machine.closeEval ((SSP.parFinLazy fun _ : SID =>
        dhUnitResource (dhResolveExps F κ d none)).runFrom
          ((dhMultiIdealExpsOracle F SID κ d false).runFrom (k r) s1') s0')).map Prod.fst) :
    (Machine.closeEval ((SSP.parFinLazy fun _ : SID =>
      dhUnitResource (dhResolveExps F κ d none)).runFrom
        (((dhMultiIdealExpsOracle F SID κ d true).handle
          (.inl ⟨i, ⟨sid, .key⟩⟩)).run s1 >>= fun r =>
          (dhMultiIdealExpsOracle F SID κ d true).runFrom (k r.1) r.2) s0)).map Prod.fst =
    (Machine.closeEval ((SSP.parFinLazy fun _ : SID =>
      dhUnitResource (dhResolveExps F κ d none)).runFrom
        (((dhMultiIdealExpsOracle F SID κ d false).handle
          (.inl ⟨i, ⟨sid, .key⟩⟩)).run s1 >>= fun r =>
          (dhMultiIdealExpsOracle F SID κ d false).runFrom (k r.1) r.2) s0)).map Prod.fst := by
  have hsample {γ : Type} (p : ProbComp γ)
      (f : γ → ProbOracleComp (SSP.dynSessionSpec SID (fun _ : Unit => DhExps))
        (β × DhIdealExpsState SID)) :
      (Machine.closeEval ((SSP.parFinLazy fun _ : SID =>
        dhUnitResource (dhResolveExps F κ d none)).runFrom
          (ProbOracleComp.sample p >>= f) s0)).map Prod.fst =
      p.eval.bind fun x => (Machine.closeEval ((SSP.parFinLazy fun _ : SID =>
        dhUnitResource (dhResolveExps F κ d none)).runFrom (f x) s0)).map Prod.fst := by
    rw [Machine.runFrom_bind, Machine.runFrom_sample, Machine.closeEval_bind,
      Machine.closeEval_map, Machine.closeEval_sample, PMF.map_bind, PMF.bind_map]
    rfl
  cases hk : ((assocGet s1.2 sid).getD
      { secParam := κ, external := false, key := none }).key.isNone
  · dsimp only [dhMultiIdealExpsOracle, StateT.run]
    simp only [hk, Bool.false_eq_true, ↓reduceIte, pure_bind]
    erw [eval_runFrom_parFinLazy_discard_query id (fun _ => rfl) sid _ s0]
    exact ih _ s0 _
  · dsimp only [dhMultiIdealExpsOracle, StateT.run]
    simp only [hk, ↓reduceIte, bind_assoc, pure_bind]
    erw [hsample (γ := List Bool), hsample (γ := List Bool)]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun c _ => ?_
    erw [eval_runFrom_parFinLazy_discard_query id (fun _ => rfl) sid _ s0]
    exact ih _ s0 _

private theorem eval_runFrom_dhMultiIdeal_empty_step2 (F : DecodablePrimeOrderGroupFamily)
    {SID : Type} [DecidableEq SID] (κ : ℕ) (d : F.Desc) {β : Type}
    (cont : ProbOracleComp (execSpec 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiRealQ SID) (DhMultiRealR F)) β)
    (s0 : (SSP.parFinLazy fun _ : SID => dhUnitResource (dhResolveExps F κ d none)).State)
    (s1 : DhIdealExpsState SID) :
    (Machine.closeEval ((SSP.parFinLazy fun _ : SID =>
      dhUnitResource (dhResolveExps F κ d none)).runFrom
        ((dhMultiIdealExpsOracle F SID κ d true).runFrom cont s1) s0)).map Prod.fst =
    (Machine.closeEval ((SSP.parFinLazy fun _ : SID =>
      dhUnitResource (dhResolveExps F κ d none)).runFrom
        ((dhMultiIdealExpsOracle F SID κ d false).runFrom cont s1) s0)).map Prod.fst := by
  induction cont using OracleComp.induction generalizing s0 s1 with
  | pure b => simp only [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
  | query_bind q k ih =>
    rcases q with m | q
    · rw [runFrom_coin_eq (dhMultiIdealExpsOracle F SID κ d true),
        runFrom_coin_eq (dhMultiIdealExpsOracle F SID κ d false)]
      simp only [Machine.runFrom_bind, Machine.runFrom_sample, Machine.closeEval_bind,
        Machine.closeEval_map, Machine.closeEval_sample, PMF.map_bind, PMF.bind_map]
      exact Probability.PMF.bind_congr_on_support _ _ _ fun c _ => ih c s0 s1
    · change (Machine.closeEval ((SSP.parFinLazy fun _ : SID =>
          dhUnitResource (dhResolveExps F κ d none)).runFrom
            ((dhMultiIdealExpsOracle F SID κ d true).runFrom (ProbOracleComp.query q >>= k) s1)
            s0)).map Prod.fst =
        (Machine.closeEval ((SSP.parFinLazy fun _ : SID =>
          dhUnitResource (dhResolveExps F κ d none)).runFrom
            ((dhMultiIdealExpsOracle F SID κ d false).runFrom (ProbOracleComp.query q >>= k) s1)
            s0)).map Prod.fst
      erw [runFrom_query_bind (dhMultiIdealExpsOracle F SID κ d true),
        runFrom_query_bind (dhMultiIdealExpsOracle F SID κ d false)]
      rcases q with ⟨i, ⟨sid, inp⟩⟩ | ⟨i, req⟩ | ⟨⟨⟩ | a⟩
      · cases inp with
        | params => exact ih (some (.inl d)) s0 s1
        | key => exact eval_runFrom_dhMultiIdeal_empty_step2_key F κ d i sid k s0 s1 ih
      · exact ih (.inl none) s0 s1
      · exact ih (.inr (.inl (some d))) s0 s1
      · dsimp only [dhMultiIdealExpsOracle, StateT.run]
        by_cases hreq :
            ((assocGet s1.2 (routedNetSID a)).getD
                { secParam := κ, external := false, key := none }).req0 ||
              ((assocGet s1.2 (routedNetSID a)).getD
                { secParam := κ, external := false, key := none }).req1
        · simp only [hreq, ↓reduceIte, bind_assoc, pure_bind]
          simp_rw [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind,
            PMF.map_bind]
          refine Probability.PMF.bind_congr_on_support _ _ _ fun y _ => ?_
          exact ih _ y.2 _
        · simp only [hreq, Bool.false_eq_true, ↓reduceIte, pure_bind]
          exact ih _ s0 _

private structure IdealLazyInv3 (F : DecodablePrimeOrderGroupFamily) {SID : Type} [DecidableEq SID]
    (κ : ℕ) (d : F.Desc)
    (s0E : (SSP.parFinLazy fun _ : SID => dhUnitResource (dhResolveExps F κ d none)).State)
    (s1 : DhIdealExpsState SID)
    (s0P : (SSP.parFinLazy fun _ : SID => dhUnitResource (dhIdealPairDraw F κ d)).State)
    (flMap : List (SID × DhSessFlags)) : Prop where
  sessSpec : ∀ sid,
    let sim := (assocGet s1.1 sid).getD { auth := { secParam := κ } }
    let ke := (assocGet s1.2 sid).getD { secParam := κ, external := false, key := none }
    let fl := (assocGet flMap sid).getD {}
    ke.external = false ∧ ke.secParam = κ ∧
    fl.started0 = ke.req0 ∧ fl.started1 = ke.req1 ∧
    fl.released0 = sim.auth.slot0.released ∧ fl.released1 = sim.auth.slot1.released ∧
    ke.out0 = sim.auth.slot1.released ∧ ke.out1 = sim.auth.slot0.released ∧
    ((!ke.req0 && !ke.req1) = true →
      ke.key = none ∧ s0E sid = none ∧ s0P sid = none ∧ sim.exps = none ∧
      sim.auth.slot0 = {} ∧ sim.auth.slot1 = {}) ∧
    ((ke.req0 || ke.req1) = true →
      ∃ e k, s0E sid = some e ∧ ke.key = some k ∧ s0P sid = some (e, k) ∧
        e.exp0 < F.order d ∧ e.exp1 < F.order d ∧ (sim.exps = none ∨ sim.exps = some e)) ∧
    (sim.exps = none → sim.auth.slot0 = {} ∧ sim.auth.slot1 = {}) ∧
    (∀ i : Fin 2, (sim.auth.get i).released = true → (sim.auth.get i).msg.isSome = true) ∧
    (∀ i : Fin 2, (sim.auth.get i).msg.isSome = true →
      keReq ke i = true ∧ ∀ e, sim.exps = some e →
        (sim.auth.get i).msg = some (shareWord F d (e.get i)))

private theorem idealLazyInv3_key_first_step (F : DecodablePrimeOrderGroupFamily) {SID : Type}
    [DecidableEq SID] {κ : ℕ} {d : F.Desc} (i : Fin 2) (sid : SID)
    {s0E : (SSP.parFinLazy fun _ : SID => dhUnitResource (dhResolveExps F κ d none)).State}
    {s1 : DhIdealExpsState SID}
    {s0P : (SSP.parFinLazy fun _ : SID => dhUnitResource (dhIdealPairDraw F κ d)).State}
    {flMap : List (SID × DhSessFlags)}
    (hinv : IdealLazyInv3 F κ d s0E s1 s0P flMap)
    (hnot : (!((assocGet s1.2 sid).getD { secParam := κ, external := false, key := none }).req0 &&
      !((assocGet s1.2 sid).getD { secParam := κ, external := false, key := none }).req1) = true)
    {e : DhExps} (he : e ∈ (dhResolveExps F κ d none).eval.support) (k : List Bool) :
    let ke0 := (assocGet s1.2 sid).getD { secParam := κ, external := false, key := none }
    let ke2 := (KeState.input i { ke0 with key := some k }).2
    let fl₁ := ((assocGet flMap sid).getD {}).setStarted i
    IdealLazyInv3 F κ d (Function.update s0E sid (some e)) (s1.1, assocSet s1.2 sid ke2)
      (Function.update s0P sid (some (e, k))) (assocSet flMap sid fl₁) := by
  have ⟨hl0, hl1⟩ := mem_support_dhResolveExps he
  refine ⟨fun x => ?_⟩
  by_cases hx : x = sid
  · subst hx; have hs := hinv.sessSpec x
    have hpre := hs.2.2.2.2.2.2.2.2.1 hnot
    rcases hs with ⟨hext, hsec, hst0, hst1, hrel0, hrel1, hout0, hout1, _, _, hexn, _, _⟩
    rcases hpre with ⟨hkn, hsEn, hsPn, he0, ha0, ha1⟩
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnot
    simp only [assocGet_assocSet_self, Option.getD_some]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      fun h => by fin_cases i <;> simp [KeState.input, KeState.setReq] at h,
      fun _ => ⟨e, k, by erw [Function.update_self],
        by fin_cases i <;> simp [KeState.input, KeState.setReq],
        by erw [Function.update_self], hl0, hl1, .inl he0⟩,
      fun _ => ⟨ha0, ha1⟩,
      fun j h => by fin_cases j <;> simp [DuplexState.get, ha0, ha1] at h,
      fun j h => by fin_cases j <;> simp [DuplexState.get, ha0, ha1] at h⟩
    all_goals fin_cases i <;>
      simp [KeState.input, KeState.setReq, KeState.out, DhSessFlags.setStarted, hext, hsec,
        hst0, hst1, hnot.1, hnot.2, hout0, hout1, hrel0, hrel1]
  · have hs := hinv.sessSpec x; dsimp only at hs
    have hE : Function.update s0E sid (some e) x = s0E x := by erw [Function.update_of_ne hx]
    have hP : Function.update s0P sid (some (e, k)) x = s0P x := by erw [Function.update_of_ne hx]
    rw [assocGet_assocSet_ne _ hx, assocGet_assocSet_ne _ hx, hE, hP]; exact hs

private theorem idealLazyInv3_key_later_step (F : DecodablePrimeOrderGroupFamily) {SID : Type}
    [DecidableEq SID] {κ : ℕ} {d : F.Desc} (i : Fin 2) (sid : SID)
    {s0E : (SSP.parFinLazy fun _ : SID => dhUnitResource (dhResolveExps F κ d none)).State}
    {s1 : DhIdealExpsState SID}
    {s0P : (SSP.parFinLazy fun _ : SID => dhUnitResource (dhIdealPairDraw F κ d)).State}
    {flMap : List (SID × DhSessFlags)}
    (hinv : IdealLazyInv3 F κ d s0E s1 s0P flMap)
    (hreq : (((assocGet s1.2 sid).getD { secParam := κ, external := false, key := none }).req0 ||
      ((assocGet s1.2 sid).getD { secParam := κ, external := false, key := none }).req1) = true) :
    let ke0 := (assocGet s1.2 sid).getD { secParam := κ, external := false, key := none }
    let ke2 := (KeState.input i ke0).2
    let fl₁ := ((assocGet flMap sid).getD {}).setStarted i
    IdealLazyInv3 F κ d s0E (s1.1, assocSet s1.2 sid ke2) s0P (assocSet flMap sid fl₁) := by
  refine ⟨fun x => ?_⟩
  by_cases hx : x = sid
  · subst hx; have hs := hinv.sessSpec x
    obtain ⟨e, k, hsE, hke, hsP, hl0, hl1, hex⟩ := hs.2.2.2.2.2.2.2.2.2.1 hreq
    rcases hs with ⟨hext, hsec, hst0, hst1, hrel0, hrel1, hout0, hout1, _, _, hexn, hri, hmi⟩
    simp only [assocGet_assocSet_self, Option.getD_some]
    fin_cases i <;>
      simp_all [KeState.input, KeState.setReq, KeState.out, keReq, DhSessFlags.setStarted]
  · simp only [assocGet_assocSet_ne _ hx]; exact hinv.sessSpec x

private theorem idealLazyInv3_syncSlot {F : DecodablePrimeOrderGroupFamily} {SID : Type}
    [DecidableEq SID] {κ : ℕ} {d : F.Desc} {sid : SID}
    {s0E : (SSP.parFinLazy fun _ : SID => dhUnitResource (dhResolveExps F κ d none)).State}
    {s1 : DhIdealExpsState SID}
    {s0P : (SSP.parFinLazy fun _ : SID => dhUnitResource (dhIdealPairDraw F κ d)).State}
    {flMap : List (SID × DhSessFlags)} (hinv : IdealLazyInv3 F κ d s0E s1 s0P flMap)
    (hreq : (((assocGet s1.2 sid).getD { secParam := κ, external := false, key := none }).req0 ||
      ((assocGet s1.2 sid).getD { secParam := κ, external := false, key := none }).req1) = true)
    (e : DhExps) (hsE : s0E sid = some e) (j : Fin 2) :
    let sim0 := (assocGet s1.1 sid).getD { auth := { secParam := κ } }
    let ke0 := (assocGet s1.2 sid).getD { secParam := κ, external := false, key := none }
    (dhSyncAuth F ∅ { desc := d, req0 := ke0.req0, req1 := ke0.req1 } e
      { sim0.auth with secParam := κ }).get j =
      { msg := if keReq ke0 j then some (shareWord F d (e.get j)) else none
        released := (sim0.auth.get j).released } := by
  have hs := hinv.sessSpec sid
  obtain ⟨e', k, hsE', -, -, -, -, hex⟩ := hs.2.2.2.2.2.2.2.2.2.1 hreq
  rw [hsE'] at hsE; obtain rfl := Option.some.inj hsE
  let sim0 := (assocGet s1.1 sid).getD { auth := { secParam := κ } }
  let ke0 := (assocGet s1.2 sid).getD { secParam := κ, external := false, key := none }
  dsimp only
  rw [dhSyncAuth_get]
  have hget : ({ sim0.auth with secParam := κ } : DuplexState).get j = sim0.auth.get j := by
    fin_cases j <;> rfl
  have hreqE : ({ desc := d, req0 := ke0.req0, req1 := ke0.req1 } : KeGroupStatus F).req j =
      keReq ke0 j := by fin_cases j <;> rfl
  dsimp only [sim0, ke0] at hget hreqE ⊢
  rw [hget, hreqE]
  by_cases hkj :
      keReq ((assocGet s1.2 sid).getD { secParam := κ, external := false, key := none }) j
  · simp only [Finset.notMem_empty, not_false_eq_true, true_and, hkj, ↓reduceIte]
    rcases hsi : ((assocGet s1.1 sid).getD { auth := { secParam := κ } }).auth.get j with ⟨m, r⟩
    cases m with
    | none => simp [AuthSlot.submit]
    | some w =>
      have hmsg : (sim0.auth.get j).msg.isSome = true := by dsimp only [sim0]; rw [hsi]; rfl
      obtain ⟨_, hval⟩ := hs.2.2.2.2.2.2.2.2.2.2.2.2 j hmsg
      rcases hex with hexn | hexs
      · obtain ⟨ha0, ha1⟩ := hs.2.2.2.2.2.2.2.2.2.2.1 hexn
        exfalso; fin_cases j <;> simp_all [DuplexState.get]
      · have hw : w = shareWord F d (e'.get j) := by
          simpa [hsi] using hval e' hexs
        subst hw; simp [AuthSlot.submit]
  · simp only [Finset.notMem_empty, not_false_eq_true, true_and, hkj, Bool.false_eq_true,
      ↓reduceIte]
    rcases hsi : ((assocGet s1.1 sid).getD { auth := { secParam := κ } }).auth.get j with ⟨m, r⟩
    cases m with
    | none => simp
    | some w =>
      exfalso
      have hmsg : (sim0.auth.get j).msg.isSome = true := by dsimp only [sim0]; rw [hsi]; rfl
      exact hkj (hs.2.2.2.2.2.2.2.2.2.2.2.2 j hmsg).1

private theorem idealEmpty_flush_props_local {F : DecodablePrimeOrderGroupFamily} {d : F.Desc}
    {ke : KeState} {e : DhExps} {auth₂ : DuplexState} (hks : ke.key.isSome = true) :
    let ke' := (dhFlushBackdoor F ∅ d e auth₂).foldl
      (fun kst b => (KeState.backdoor (fun _ w => F.isElem (d, w)) b kst).2) ke
    ke'.external = ke.external ∧ ke'.secParam = ke.secParam ∧ ke'.key = ke.key ∧
      ke'.req0 = ke.req0 ∧ ke'.req1 = ke.req1 ∧
      ke'.out0 = (ke.out0 || auth₂.slot1.released) ∧
      ke'.out1 = (ke.out1 || auth₂.slot0.released) := by
  have h10 : (1 : Fin 2) - 0 = 1 := rfl
  have h11 : (1 : Fin 2) - 1 = 0 := rfl
  rcases Option.isSome_iff_exists.mp hks with ⟨k, hk⟩
  dsimp only [dhFlushBackdoor]
  simp only [h10, h11, Finset.notMem_empty, not_false_eq_true, true_and, ↓reduceIte,
    DuplexState.get, Fin.reduceEq]
  cases auth₂.slot1.released <;> cases auth₂.slot0.released <;>
    simp [KeState.backdoor, KeState.setOut, hk]

private theorem idealLazyInv3_duplex_preserves_rel {F : DecodablePrimeOrderGroupFamily} {SID : Type}
    [DecidableEq SID] {κ : ℕ} {d : F.Desc} (sid : SID)
    (a : RoutedNetQ 2 AuthInput DuplexBackdoor)
    {s0E : (SSP.parFinLazy fun _ : SID => dhUnitResource (dhResolveExps F κ d none)).State}
    {s1 : DhIdealExpsState SID}
    {s0P : (SSP.parFinLazy fun _ : SID => dhUnitResource (dhIdealPairDraw F κ d)).State}
    {flMap : List (SID × DhSessFlags)} (hinv : IdealLazyInv3 F κ d s0E s1 s0P flMap)
    (hreq : (((assocGet s1.2 sid).getD { secParam := κ, external := false, key := none }).req0 ||
      ((assocGet s1.2 sid).getD { secParam := κ, external := false, key := none }).req1) = true)
    (e : DhExps) (hsE : s0E sid = some e) :
    let sim0 := (assocGet s1.1 sid).getD { auth := { secParam := κ } }
    let ke0 := (assocGet s1.2 sid).getD { secParam := κ, external := false, key := none }
    let auth₁ := dhSyncAuth F ∅ { desc := d, req0 := ke0.req0, req1 := ke0.req1 } e
      { sim0.auth with secParam := κ }
    let auth₂ := (DuplexState.routed (fun _ _ => true) ∅ a auth₁).2
    let fl := (assocGet flMap sid).getD {}
    let fl' := match a with
      | .inr (.release i) => if fl.started i then fl.setReleased i else fl
      | _ => fl
    fl'.released0 = auth₂.slot0.released ∧ fl'.released1 = auth₂.slot1.released := by
  have hs := hinv.sessSpec sid
  have hs0 := idealLazyInv3_syncSlot hinv hreq e hsE 0
  have hs1 := idealLazyInv3_syncSlot hinv hreq e hsE 1
  dsimp only at hs hs0 hs1 ⊢
  let sim0 := (assocGet s1.1 sid).getD { auth := { secParam := κ } }
  let ke0 := (assocGet s1.2 sid).getD { secParam := κ, external := false, key := none }
  let auth₁ := dhSyncAuth F ∅ { desc := d, req0 := ke0.req0, req1 := ke0.req1 } e
    { sim0.auth with secParam := κ }
  rcases a with ⟨i, y⟩ | ⟨i | i⟩
  · have hro : (DuplexState.routed (fun _ _ => true) ∅ (.inl (i, y)) auth₁).2 = auth₁ := by
      simp [DuplexState.routed, routedPure, routeNet, Finset.notMem_empty]
    change _ = (DuplexState.routed (fun _ _ => true) ∅ (.inl (i, y)) auth₁).2.slot0.released ∧
      _ = (DuplexState.routed (fun _ _ => true) ∅ (.inl (i, y)) auth₁).2.slot1.released
    rw [hro]; dsimp only
    exact ⟨hs.2.2.2.2.1.trans
        (by simpa [DuplexState.get] using congrArg AuthSlot.released hs0.symm),
      hs.2.2.2.2.2.1.trans (by simpa [DuplexState.get] using congrArg AuthSlot.released hs1.symm)⟩
  · change _ = (DuplexState.routed (fun _ _ => true) ∅ (.inr (.leak i)) auth₁).2.slot0.released ∧
      _ = (DuplexState.routed (fun _ _ => true) ∅ (.inr (.leak i)) auth₁).2.slot1.released
    have hro : (DuplexState.routed (fun _ _ => true) ∅ (.inr (.leak i)) auth₁).2 = auth₁ := rfl
    rw [hro]; dsimp only
    exact ⟨hs.2.2.2.2.1.trans
        (by simpa [DuplexState.get] using congrArg AuthSlot.released hs0.symm),
      hs.2.2.2.2.2.1.trans (by simpa [DuplexState.get] using congrArg AuthSlot.released hs1.symm)⟩
  · have ha : ∀ auth₁, (DuplexState.routed (fun _ _ => true) ∅ (.inr (.release i)) auth₁).2 =
        auth₁.set i (auth₁.get i).release := fun _ => rfl
    fin_cases i
    · by_cases hst : ((assocGet flMap sid).getD {}).started 0 <;>
        simp_all [DhSessFlags.started, DhSessFlags.setReleased, keReq, DuplexState.get,
          DuplexState.set, AuthSlot.release]
    · by_cases hst : ((assocGet flMap sid).getD {}).started 1 <;>
        simp_all [DhSessFlags.started, DhSessFlags.setReleased, keReq, DuplexState.get,
          DuplexState.set, AuthSlot.release]

private theorem idealLazyInv3_duplex_preserves_self_flSt {F : DecodablePrimeOrderGroupFamily}
    {SID : Type} [DecidableEq SID] {κ : ℕ} {d : F.Desc} (sid : SID)
    (a : RoutedNetQ 2 AuthInput DuplexBackdoor)
    {s0E : (SSP.parFinLazy fun _ : SID => dhUnitResource (dhResolveExps F κ d none)).State}
    {s1 : DhIdealExpsState SID}
    {s0P : (SSP.parFinLazy fun _ : SID => dhUnitResource (dhIdealPairDraw F κ d)).State}
    {flMap : List (SID × DhSessFlags)} (hinv : IdealLazyInv3 F κ d s0E s1 s0P flMap) :
    let fl := (assocGet flMap sid).getD {}
    let fl' := match a with
      | .inr (.release i) => if fl.started i then fl.setReleased i else fl
      | _ => fl
    let ke0 := (assocGet s1.2 sid).getD { secParam := κ, external := false, key := none }
    fl'.started0 = ke0.req0 ∧ fl'.started1 = ke0.req1 := by
  have hs := hinv.sessSpec sid
  have hst0 := hs.2.2.1
  have hst1 := hs.2.2.2.1
  rcases a with ⟨i, y⟩ | ⟨i | i⟩
  · exact ⟨hst0, hst1⟩
  · exact ⟨hst0, hst1⟩
  · dsimp only
    fin_cases i
    · dsimp only
      split_ifs <;> simp [hst0, hst1, DhSessFlags.setReleased]
    · dsimp only
      split_ifs <;> simp [hst0, hst1, DhSessFlags.setReleased]

private theorem idealLazyInv3_duplex_preserves_self_msg {F : DecodablePrimeOrderGroupFamily}
    {SID : Type} [DecidableEq SID] {κ : ℕ} {d : F.Desc} (sid : SID)
    (a : RoutedNetQ 2 AuthInput DuplexBackdoor)
    {s0E : (SSP.parFinLazy fun _ : SID => dhUnitResource (dhResolveExps F κ d none)).State}
    {s1 : DhIdealExpsState SID}
    {s0P : (SSP.parFinLazy fun _ : SID => dhUnitResource (dhIdealPairDraw F κ d)).State}
    {flMap : List (SID × DhSessFlags)} (hinv : IdealLazyInv3 F κ d s0E s1 s0P flMap)
    (hreq : (((assocGet s1.2 sid).getD { secParam := κ, external := false, key := none }).req0 ||
      ((assocGet s1.2 sid).getD { secParam := κ, external := false, key := none }).req1) = true)
    (e' : DhExps) (hsE' : s0E sid = some e') :
    let sim0 := (assocGet s1.1 sid).getD { auth := { secParam := κ } }
    let ke0 := (assocGet s1.2 sid).getD { secParam := κ, external := false, key := none }
    let step := dhMultiIdealDuplexStep F κ ∅ a e' sim0 d ke0
    ∀ i : Fin 2, (step.2.1.auth.get i).msg.isSome = true →
      keReq step.2.2 i = true ∧ ∀ e'', step.2.1.exps = some e'' →
        (step.2.1.auth.get i).msg = some (shareWord F d (e''.get i)) := by
  have hs := hinv.sessSpec sid
  obtain ⟨e0, k0, hsE0, hke, -, -, -, -⟩ := hs.2.2.2.2.2.2.2.2.2.1 hreq
  rw [hsE0] at hsE'
  obtain rfl := Option.some.inj hsE'
  let sim0 := (assocGet s1.1 sid).getD { auth := { secParam := κ } }
  let ke0 := (assocGet s1.2 sid).getD { secParam := κ, external := false, key := none }
  let auth₁ := dhSyncAuth F ∅ { desc := d, req0 := ke0.req0, req1 := ke0.req1 } e0
    { sim0.auth with secParam := κ }
  let auth₂ := (DuplexState.routed (fun _ _ => true) ∅ a auth₁).2
  have hrel1 : ∀ j : Fin 2, (auth₁.get j).released = true →
      (auth₁.get j).msg.isSome = true := fun j hr => by
    rw [idealLazyInv3_syncSlot hinv hreq e0 hsE0 j] at hr ⊢
    simp [(hs.2.2.2.2.2.2.2.2.2.2.2.2 j (hs.2.2.2.2.2.2.2.2.2.2.2.1 j hr)).1]
  obtain ⟨-, hmsg2, -, -, -⟩ := duplexRouted_props ∅ a auth₁ hrel1
  obtain ⟨-, -, -, hr0, hr1, -, -⟩ :=
    idealEmpty_flush_props_local (d := d) (e := e0) (ke := ke0) (auth₂ := auth₂)
      (by dsimp only [ke0]; rw [hke]; rfl)
  intro sim0' ke0' step j hm
  dsimp only [sim0', ke0', step] at hm ⊢
  unfold dhMultiIdealDuplexStep at hm ⊢
  dsimp only at hm ⊢
  dsimp only [ke0, sim0, auth₁, auth₂] at hr0 hr1
  have hmi := hmsg2 j (Finset.notMem_empty j)
  rw [idealLazyInv3_syncSlot hinv hreq e0 hsE0 j] at hmi
  erw [hmi] at hm
  have hreqj : keReq ke0 j = true := by
    by_cases hkj : keReq ke0 j
    · exact hkj
    · dsimp only [ke0] at hm hkj
      simp only [hkj, Bool.false_eq_true, ↓reduceIte, Option.isSome_none] at hm
  refine ⟨by fin_cases j <;> simpa [keReq, hr0, hr1] using hreqj, fun e1 he1 => ?_⟩
  obtain rfl := Option.some.inj he1
  erw [hmi, hreqj]
  rfl

private theorem idealLazyInv3_duplex_preserves_self {F : DecodablePrimeOrderGroupFamily}
    {SID : Type} [DecidableEq SID] {κ : ℕ} {d : F.Desc} (sid : SID)
    (a : RoutedNetQ 2 AuthInput DuplexBackdoor)
    {s0E : (SSP.parFinLazy fun _ : SID => dhUnitResource (dhResolveExps F κ d none)).State}
    {s1 : DhIdealExpsState SID}
    {s0P : (SSP.parFinLazy fun _ : SID => dhUnitResource (dhIdealPairDraw F κ d)).State}
    {flMap : List (SID × DhSessFlags)} (hinv : IdealLazyInv3 F κ d s0E s1 s0P flMap)
    (hreq : (((assocGet s1.2 sid).getD { secParam := κ, external := false, key := none }).req0 ||
      ((assocGet s1.2 sid).getD { secParam := κ, external := false, key := none }).req1) = true)
    (e : DhExps) (hsE : s0E sid = some e) :
    let sim0 := (assocGet s1.1 sid).getD { auth := { secParam := κ } }
    let ke0 := (assocGet s1.2 sid).getD { secParam := κ, external := false, key := none }
    let step := dhMultiIdealDuplexStep F κ ∅ a e sim0 d ke0
    let fl := (assocGet flMap sid).getD {}
    let fl' := match a with
      | .inr (.release i) => if fl.started i then fl.setReleased i else fl
      | _ => fl
    let sim := step.2.1; let ke := step.2.2
    ke.external = false ∧ ke.secParam = κ ∧ fl'.started0 = ke.req0 ∧ fl'.started1 = ke.req1 ∧
    fl'.released0 = sim.auth.slot0.released ∧ fl'.released1 = sim.auth.slot1.released ∧
    ke.out0 = sim.auth.slot1.released ∧ ke.out1 = sim.auth.slot0.released ∧
    ((!ke.req0 && !ke.req1) = true → False) ∧
    (∃ e' k, s0E sid = some e' ∧ ke.key = some k ∧ s0P sid = some (e', k) ∧
      e'.exp0 < F.order d ∧ e'.exp1 < F.order d ∧ (sim.exps = none ∨ sim.exps = some e')) ∧
    (∀ i : Fin 2, (sim.auth.get i).released = true → (sim.auth.get i).msg.isSome = true) ∧
    (∀ i : Fin 2, (sim.auth.get i).msg.isSome = true →
      keReq ke i = true ∧ ∀ e', sim.exps = some e' →
        (sim.auth.get i).msg = some (shareWord F d (e'.get i))) := by
  have hs := hinv.sessSpec sid
  obtain ⟨e', k, hsE', hke, hsP, hl0, hl1, -⟩ := hs.2.2.2.2.2.2.2.2.2.1 hreq
  rw [hsE'] at hsE
  obtain rfl := Option.some.inj hsE
  let sim0 := (assocGet s1.1 sid).getD { auth := { secParam := κ } }
  let ke0 := (assocGet s1.2 sid).getD { secParam := κ, external := false, key := none }
  let auth₁ := dhSyncAuth F ∅ { desc := d, req0 := ke0.req0, req1 := ke0.req1 } e'
    { sim0.auth with secParam := κ }
  let auth₂ := (DuplexState.routed (fun _ _ => true) ∅ a auth₁).2
  have hrel1 : ∀ j : Fin 2, (auth₁.get j).released = true →
      (auth₁.get j).msg.isSome = true := fun j hr => by
    rw [idealLazyInv3_syncSlot hinv hreq e' hsE' j] at hr ⊢
    simp [(hs.2.2.2.2.2.2.2.2.2.2.2.2 j (hs.2.2.2.2.2.2.2.2.2.2.2.1 j hr)).1]
  obtain ⟨hrel2, -, -, hmonoR, -⟩ := duplexRouted_props ∅ a auth₁ hrel1
  obtain ⟨hextF, hsecF, hkF, hr0, hr1, ho0, ho1⟩ :=
    idealEmpty_flush_props_local (d := d) (e := e') (ke := ke0) (auth₂ := auth₂)
      (by dsimp only [ke0]; rw [hke]; rfl)
  have hflRel := idealLazyInv3_duplex_preserves_rel sid a hinv hreq e' hsE'
  have hflSt := idealLazyInv3_duplex_preserves_self_flSt sid a hinv
  dsimp only [ke0, sim0, auth₁, auth₂] at hextF hsecF hkF hr0 hr1 hflSt
  dsimp only
  unfold dhMultiIdealDuplexStep
  dsimp only
  refine ⟨hextF.trans hs.1, hsecF.trans hs.2.1, by simpa [hr0] using hflSt.1,
    by simpa [hr1] using hflSt.2, hflRel.1, hflRel.2, ?_, ?_, ?_, ?_, hrel2,
    idealLazyInv3_duplex_preserves_self_msg sid a hinv hreq e' hsE'⟩
  · erw [ho0, hs.2.2.2.2.2.2.1]
    cases h : sim0.auth.slot1.released
    · simp only [Bool.false_or]
      rfl
    · have h1 := hmonoR 1 (by rw [idealLazyInv3_syncSlot hinv hreq e' hsE' 1]; exact h)
      dsimp only [auth₂, auth₁, sim0, ke0] at h1 ⊢
      simpa [DuplexState.get] using h1
  · erw [ho1, hs.2.2.2.2.2.2.2.1]
    cases h : sim0.auth.slot0.released
    · simp only [Bool.false_or]
      rfl
    · have h0 := hmonoR 0 (by rw [idealLazyInv3_syncSlot hinv hreq e' hsE' 0]; exact h)
      dsimp only [auth₂, auth₁, sim0, ke0] at h0 ⊢
      simpa [DuplexState.get] using h0
  · intro hneg
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hneg
    erw [hr0, hr1] at hneg
    simp_all
  · exact ⟨e', k, hsE', by erw [hkF]; exact hke, hsP, hl0, hl1, .inr rfl⟩

private theorem idealLazyInv3_duplex_preserves (F : DecodablePrimeOrderGroupFamily) {SID : Type}
    [DecidableEq SID] {κ : ℕ} {d : F.Desc} (sid : SID)
    (a : RoutedNetQ 2 AuthInput DuplexBackdoor)
    {s0E : (SSP.parFinLazy fun _ : SID => dhUnitResource (dhResolveExps F κ d none)).State}
    {s1 : DhIdealExpsState SID}
    {s0P : (SSP.parFinLazy fun _ : SID => dhUnitResource (dhIdealPairDraw F κ d)).State}
    {flMap : List (SID × DhSessFlags)}
    (hinv : IdealLazyInv3 F κ d s0E s1 s0P flMap)
    (hreq : (((assocGet s1.2 sid).getD { secParam := κ, external := false, key := none }).req0 ||
      ((assocGet s1.2 sid).getD { secParam := κ, external := false, key := none }).req1) = true)
    (e : DhExps) (hsE : s0E sid = some e) :
    let sim0 := (assocGet s1.1 sid).getD { auth := { secParam := κ } }
    let ke0 := (assocGet s1.2 sid).getD { secParam := κ, external := false, key := none }
    let step := dhMultiIdealDuplexStep F κ ∅ a e sim0 d ke0
    let fl := (assocGet flMap sid).getD {}
    let flMap' := match a with
      | .inr (.release i) => if fl.started i then assocSet flMap sid (fl.setReleased i) else flMap
      | _ => flMap
    IdealLazyInv3 F κ d s0E (assocSet s1.1 sid step.2.1, assocSet s1.2 sid step.2.2) s0P flMap' :=
  by
  refine ⟨fun x => ?_⟩
  by_cases hx : x = sid
  · subst hx
    have hself := idealLazyInv3_duplex_preserves_self x a hinv hreq e hsE
    rcases a with ⟨i, y⟩ | ⟨i | i⟩
    · dsimp only
      simp only [assocGet_assocSet_self, Option.getD_some]
      exact ⟨hself.1, hself.2.1, hself.2.2.1, hself.2.2.2.1, hself.2.2.2.2.1, hself.2.2.2.2.2.1,
        hself.2.2.2.2.2.2.1, hself.2.2.2.2.2.2.2.1, fun h => absurd h hself.2.2.2.2.2.2.2.2.1,
        fun _ => hself.2.2.2.2.2.2.2.2.2.1, fun h => by simp [dhMultiIdealDuplexStep] at h,
        hself.2.2.2.2.2.2.2.2.2.2.1, hself.2.2.2.2.2.2.2.2.2.2.2⟩
    · dsimp only
      simp only [assocGet_assocSet_self, Option.getD_some]
      exact ⟨hself.1, hself.2.1, hself.2.2.1, hself.2.2.2.1, hself.2.2.2.2.1, hself.2.2.2.2.2.1,
        hself.2.2.2.2.2.2.1, hself.2.2.2.2.2.2.2.1, fun h => absurd h hself.2.2.2.2.2.2.2.2.1,
        fun _ => hself.2.2.2.2.2.2.2.2.2.1, fun h => by simp [dhMultiIdealDuplexStep] at h,
        hself.2.2.2.2.2.2.2.2.2.2.1, hself.2.2.2.2.2.2.2.2.2.2.2⟩
    · dsimp only at hself ⊢
      by_cases hst : ((assocGet flMap x).getD {}).started i <;>
        simp only [hst, ↓reduceIte, Bool.false_eq_true, assocGet_assocSet_self,
          Option.getD_some] at hself ⊢ <;>
        exact ⟨hself.1, hself.2.1, hself.2.2.1, hself.2.2.2.1, hself.2.2.2.2.1, hself.2.2.2.2.2.1,
          hself.2.2.2.2.2.2.1, hself.2.2.2.2.2.2.2.1, fun h => absurd h hself.2.2.2.2.2.2.2.2.1,
          fun _ => hself.2.2.2.2.2.2.2.2.2.1, fun h => by simp [dhMultiIdealDuplexStep] at h,
          hself.2.2.2.2.2.2.2.2.2.2.1, hself.2.2.2.2.2.2.2.2.2.2.2⟩
  · have hneq : assocGet (match a with
        | .inr (.release i) => if ((assocGet flMap sid).getD {}).started i then
            assocSet flMap sid (((assocGet flMap sid).getD {}).setReleased i) else flMap
        | _ => flMap) x = assocGet flMap x := by
      rcases a with ⟨i, y⟩ | ⟨i | i⟩ <;> try rfl
      dsimp only; split_ifs <;> simp [assocGet_assocSet_ne _ hx]
    simp only [assocGet_assocSet_ne _ hx, hneq]
    exact hinv.sessSpec x

private theorem eval_runFrom_dhMultiIdeal_empty_step3_key_later (F : DecodablePrimeOrderGroupFamily)
    {SID : Type} [DecidableEq SID] (κ : ℕ) (d : F.Desc) {β : Type}
    (i : Fin 2) (sid : SID)
    (k : Option (F.Desc ⊕ List Bool) → ProbOracleComp (execSpec 2 (SubSessionInput SID KeGroupInput)
      (F.Desc ⊕ List Bool) (DhMultiRealQ SID) (DhMultiRealR F)) β)
    (s0E : (SSP.parFinLazy fun _ : SID => dhUnitResource (dhResolveExps F κ d none)).State)
    (s1 : DhIdealExpsState SID)
    (s0P : (SSP.parFinLazy fun _ : SID => dhUnitResource (dhIdealPairDraw F κ d)).State)
    (flMap : List (SID × DhSessFlags)) (hinv : IdealLazyInv3 F κ d s0E s1 s0P flMap)
    (hreq : (((assocGet s1.2 sid).getD { secParam := κ, external := false, key := none }).req0 ||
      ((assocGet s1.2 sid).getD { secParam := κ, external := false, key := none }).req1) = true)
    (ih : ∀ r s0E' s1' s0P' flMap', IdealLazyInv3 F κ d s0E' s1' s0P' flMap' →
      (Machine.closeEval ((SSP.parFinLazy fun _ : SID =>
        dhUnitResource (dhResolveExps F κ d none)).runFrom
          ((dhMultiIdealExpsOracle F SID κ d true).runFrom (k r) s1') s0E')).map (fun x => x.1.1) =
      (Machine.closeEval ((SSP.parFinLazy fun _ : SID =>
        dhUnitResource (dhIdealPairDraw F κ d)).runFrom
          ((dhMultiMappedOracle F SID (dhRandomTripleOfPair F d) d).runFrom (k r) flMap')
          s0P')).map (fun x => x.1.1)) :
    (Machine.closeEval ((SSP.parFinLazy fun _ : SID =>
      dhUnitResource (dhResolveExps F κ d none)).runFrom
        (((dhMultiIdealExpsOracle F SID κ d true).handle (.inl (i, ⟨sid, .key⟩))).run s1 >>=
          fun r => (dhMultiIdealExpsOracle F SID κ d true).runFrom (k r.1) r.2) s0E)).map
        (fun x => x.1.1) =
    (Machine.closeEval ((SSP.parFinLazy fun _ : SID =>
      dhUnitResource (dhIdealPairDraw F κ d)).runFrom
        (((dhMultiMappedOracle F SID (dhRandomTripleOfPair F d) d).handle
          (.inl (i, ⟨sid, .key⟩))).run flMap >>=
          fun r => (dhMultiMappedOracle F SID (dhRandomTripleOfPair F d) d).runFrom (k r.1) r.2)
          s0P)).map (fun x => x.1.1) := by
  have hs := hinv.sessSpec sid
  let ke0 := (assocGet s1.2 sid).getD { secParam := κ, external := false, key := none }
  obtain ⟨e0, k0, hsE0, hke0, hsP0, _, _, _⟩ := hs.2.2.2.2.2.2.2.2.2.1 hreq
  dsimp only [dhMultiIdealExpsOracle, dhMultiMappedOracle, StateT.run]
  simp only [hke0, Option.isNone_some, Bool.false_eq_true, ↓reduceIte, pure_bind, bind_assoc]
  erw [Machine.runFrom_bind, Machine.runFrom_bind, Machine.runFrom_query, Machine.runFrom_query,
    Machine.closeEval_bind, Machine.closeEval_bind, PMF.map_bind, PMF.map_bind,
    closeEval_parFinLazy_unitResource_some _ sid s0E e0 hsE0,
    closeEval_parFinLazy_unitResource_some _ sid s0P (e0, k0) hsP0, PMF.pure_bind, PMF.pure_bind]
  dsimp only
  have hupdE : Function.update s0E sid (some e0) = s0E := by
    funext x
    by_cases hx : x = sid
    · subst hx
      erw [Function.update_self, hsE0]
    · erw [Function.update_of_ne hx]
  have hupdP : Function.update s0P sid (some (e0, k0)) = s0P := by
    funext x
    by_cases hx : x = sid
    · subst hx
      erw [Function.update_self, hsP0]
    · erw [Function.update_of_ne hx]
  rw [hupdE, hupdP]
  have houtEq : (Sum.inr <$> (KeState.input i ke0).1 : Option (F.Desc ⊕ List Bool)) =
      if (((assocGet flMap sid).getD {}).setStarted i).released (1 - i) then
        some (Sum.inr (dhRandomTripleOfPair F d (e0, k0)).key) else none := by
    have hout0 := hs.2.2.2.2.2.2.1
    have hout1 := hs.2.2.2.2.2.2.2.1
    have hfl0 := hs.2.2.2.2.1
    have hfl1 := hs.2.2.2.2.2.1
    dsimp only [ke0, KeState.input, KeState.out]
    fin_cases i <;>
      simp [KeState.setReq, DhSessFlags.setStarted, DhSessFlags.released, dhRandomTripleOfPair,
        hke0, hfl0, hfl1, ← hout0, ← hout1]
  rw [houtEq]
  exact ih _ _ _ _ _ (idealLazyInv3_key_later_step F i sid hinv hreq)

private theorem eval_runFrom_dhMultiIdeal_empty_step3_key_first_out
    {F : DecodablePrimeOrderGroupFamily} {SID : Type} [DecidableEq SID] {κ : ℕ} {d : F.Desc}
    (i : Fin 2) (sid : SID)
    {s0E : (SSP.parFinLazy fun _ : SID => dhUnitResource (dhResolveExps F κ d none)).State}
    {s1 : DhIdealExpsState SID}
    {s0P : (SSP.parFinLazy fun _ : SID => dhUnitResource (dhIdealPairDraw F κ d)).State}
    {flMap : List (SID × DhSessFlags)} (hinv : IdealLazyInv3 F κ d s0E s1 s0P flMap)
    (hnot : ((!((assocGet s1.2 sid).getD { secParam := κ, external := false, key := none }).req0 &&
      !((assocGet s1.2 sid).getD { secParam := κ, external := false, key := none }).req1)) = true)
    (eVal : DhExps) (kVal : List Bool) :
    let ke0 := (assocGet s1.2 sid).getD { secParam := κ, external := false, key := none }
    (Sum.inr <$> (KeState.input i { ke0 with key := some kVal }).1 : Option (F.Desc ⊕ List Bool)) =
      if (((assocGet flMap sid).getD {}).setStarted i).released (1 - i) then
        some (Sum.inr (dhRandomTripleOfPair F d (eVal, kVal)).key) else none := by
  have hs := hinv.sessSpec sid
  obtain ⟨-, -, -, -, ha0, ha1⟩ := hs.2.2.2.2.2.2.2.2.1 hnot
  let ke0 := (assocGet s1.2 sid).getD { secParam := κ, external := false, key := none }
  have hout0 := hs.2.2.2.2.2.2.1
  have hout1 := hs.2.2.2.2.2.2.2.1
  have hfl0 := hs.2.2.2.2.1
  have hfl1 := hs.2.2.2.2.2.1
  have hreq01 := hnot
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hreq01
  have h0 : ke0.out0 = false := by rw [hout0, ha1]
  have h1 : ke0.out1 = false := by rw [hout1, ha0]
  have hf0 : ((assocGet flMap sid).getD {}).released0 = false := by rw [hfl0, ha0]
  have hf1 : ((assocGet flMap sid).getD {}).released1 = false := by rw [hfl1, ha1]
  fin_cases i <;>
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, KeState.input, KeState.out,
        KeState.setReq, DhSessFlags.setStarted, DhSessFlags.released, dhRandomTripleOfPair]
      simp_all

private theorem eval_runFrom_dhMultiIdeal_empty_step3_key_first (F : DecodablePrimeOrderGroupFamily)
    {SID : Type} [DecidableEq SID] (κ : ℕ) (d : F.Desc) {β : Type}
    (i : Fin 2) (sid : SID)
    (k : Option (F.Desc ⊕ List Bool) → ProbOracleComp (execSpec 2 (SubSessionInput SID KeGroupInput)
      (F.Desc ⊕ List Bool) (DhMultiRealQ SID) (DhMultiRealR F)) β)
    (s0E : (SSP.parFinLazy fun _ : SID => dhUnitResource (dhResolveExps F κ d none)).State)
    (s1 : DhIdealExpsState SID)
    (s0P : (SSP.parFinLazy fun _ : SID => dhUnitResource (dhIdealPairDraw F κ d)).State)
    (flMap : List (SID × DhSessFlags)) (hinv : IdealLazyInv3 F κ d s0E s1 s0P flMap)
    (hnot : ((!((assocGet s1.2 sid).getD { secParam := κ, external := false, key := none }).req0 &&
      !((assocGet s1.2 sid).getD { secParam := κ, external := false, key := none }).req1)) = true)
    (ih : ∀ r s0E' s1' s0P' flMap', IdealLazyInv3 F κ d s0E' s1' s0P' flMap' →
      (Machine.closeEval ((SSP.parFinLazy fun _ : SID =>
        dhUnitResource (dhResolveExps F κ d none)).runFrom
          ((dhMultiIdealExpsOracle F SID κ d true).runFrom (k r) s1') s0E')).map (fun x => x.1.1) =
      (Machine.closeEval ((SSP.parFinLazy fun _ : SID =>
        dhUnitResource (dhIdealPairDraw F κ d)).runFrom
          ((dhMultiMappedOracle F SID (dhRandomTripleOfPair F d) d).runFrom (k r) flMap')
          s0P')).map (fun x => x.1.1)) :
    (Machine.closeEval ((SSP.parFinLazy fun _ : SID =>
      dhUnitResource (dhResolveExps F κ d none)).runFrom
        (((dhMultiIdealExpsOracle F SID κ d true).handle (.inl (i, ⟨sid, .key⟩))).run s1 >>=
          fun r => (dhMultiIdealExpsOracle F SID κ d true).runFrom (k r.1) r.2) s0E)).map
        (fun x => x.1.1) =
    (Machine.closeEval ((SSP.parFinLazy fun _ : SID =>
      dhUnitResource (dhIdealPairDraw F κ d)).runFrom
        (((dhMultiMappedOracle F SID (dhRandomTripleOfPair F d) d).handle
          (.inl (i, ⟨sid, .key⟩))).run flMap >>=
          fun r => (dhMultiMappedOracle F SID (dhRandomTripleOfPair F d) d).runFrom (k r.1) r.2)
          s0P)).map (fun x => x.1.1) := by
  have hs := hinv.sessSpec sid
  obtain ⟨hkn, hsEn, hsPn, -, ha0, ha1⟩ := hs.2.2.2.2.2.2.2.2.1 hnot
  dsimp only [dhMultiIdealExpsOracle, dhMultiMappedOracle, StateT.run]
  simp only [hkn, Option.isNone_none, ↓reduceIte, bind_assoc, pure_bind]
  have hsamp : ∀ (p : ProbComp (List Bool))
      (f : List Bool → ProbOracleComp (SSP.dynSessionSpec SID (fun _ : Unit => DhExps))
        (β × DhIdealExpsState SID)),
      (Machine.closeEval ((SSP.parFinLazy fun _ : SID =>
        dhUnitResource (dhResolveExps F κ d none)).runFrom (ProbOracleComp.sample p >>= f)
          s0E)).map (fun x => x.1.1) =
      p.eval.bind fun c => (Machine.closeEval ((SSP.parFinLazy fun _ : SID =>
        dhUnitResource (dhResolveExps F κ d none)).runFrom (f c) s0E)).map (fun x => x.1.1) :=
    fun p f => by
      erw [Machine.runFrom_bind, Machine.runFrom_sample, Machine.closeEval_bind,
        Machine.closeEval_map, Machine.closeEval_sample, PMF.map_bind, PMF.bind_map]
      rfl
  erw [hsamp (uniformKey F d)]
  erw [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind, PMF.map_bind,
    closeEval_parFinLazy_unitResource_none _ sid s0P hsPn]
  conv_rhs => erw [PMF.bind_map]
  have hid : (dhIdealPairDraw F κ d).eval = (uniformKey F d).eval.bind fun k =>
      (dhResolveExps F κ d none).eval.bind fun e => PMF.pure (e, k) := by
    simp only [dhIdealPairDraw, ProbComp.eval_bind, ProbComp.eval_pure]
    exact PMF.bind_comm _ _ _
  conv_rhs => erw [hid, PMF.bind_bind]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun kVal _ => ?_
  erw [PMF.bind_bind, Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind,
    PMF.map_bind, closeEval_parFinLazy_unitResource_none _ sid s0E hsEn, PMF.bind_map]
  simp only [PMF.pure_bind]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun eVal he => ?_
  rw [eval_runFrom_dhMultiIdeal_empty_step3_key_first_out i sid hinv hnot eVal kVal]
  exact ih _ _ _ _ _ (idealLazyInv3_key_first_step F i sid hinv hnot he kVal)

private theorem eval_runFrom_dhMultiIdeal_empty_step3_key (F : DecodablePrimeOrderGroupFamily)
    {SID : Type} [DecidableEq SID] (κ : ℕ) (d : F.Desc) {β : Type}
    (i : Fin 2) (sid : SID)
    (k : Option (F.Desc ⊕ List Bool) → ProbOracleComp (execSpec 2 (SubSessionInput SID KeGroupInput)
      (F.Desc ⊕ List Bool) (DhMultiRealQ SID) (DhMultiRealR F)) β)
    (s0E : (SSP.parFinLazy fun _ : SID => dhUnitResource (dhResolveExps F κ d none)).State)
    (s1 : DhIdealExpsState SID)
    (s0P : (SSP.parFinLazy fun _ : SID => dhUnitResource (dhIdealPairDraw F κ d)).State)
    (flMap : List (SID × DhSessFlags)) (hinv : IdealLazyInv3 F κ d s0E s1 s0P flMap)
    (ih : ∀ r s0E' s1' s0P' flMap', IdealLazyInv3 F κ d s0E' s1' s0P' flMap' →
      (Machine.closeEval ((SSP.parFinLazy fun _ : SID =>
        dhUnitResource (dhResolveExps F κ d none)).runFrom
          ((dhMultiIdealExpsOracle F SID κ d true).runFrom (k r) s1') s0E')).map (fun x => x.1.1) =
      (Machine.closeEval ((SSP.parFinLazy fun _ : SID =>
        dhUnitResource (dhIdealPairDraw F κ d)).runFrom
          ((dhMultiMappedOracle F SID (dhRandomTripleOfPair F d) d).runFrom (k r) flMap')
          s0P')).map (fun x => x.1.1)) :
    (Machine.closeEval ((SSP.parFinLazy fun _ : SID =>
      dhUnitResource (dhResolveExps F κ d none)).runFrom
        (((dhMultiIdealExpsOracle F SID κ d true).handle (.inl (i, ⟨sid, .key⟩))).run s1 >>=
          fun r => (dhMultiIdealExpsOracle F SID κ d true).runFrom (k r.1) r.2) s0E)).map
        (fun x => x.1.1) =
    (Machine.closeEval ((SSP.parFinLazy fun _ : SID =>
      dhUnitResource (dhIdealPairDraw F κ d)).runFrom
        (((dhMultiMappedOracle F SID (dhRandomTripleOfPair F d) d).handle
          (.inl (i, ⟨sid, .key⟩))).run flMap >>=
          fun r => (dhMultiMappedOracle F SID (dhRandomTripleOfPair F d) d).runFrom (k r.1) r.2)
          s0P)).map (fun x => x.1.1) := by
  let ke0 := (assocGet s1.2 sid).getD { secParam := κ, external := false, key := none }
  by_cases hreq : ke0.req0 || ke0.req1
  · exact eval_runFrom_dhMultiIdeal_empty_step3_key_later F κ d i sid k s0E s1 s0P flMap hinv hreq
      ih
  · have hnot : (!ke0.req0 && !ke0.req1) = true := by
      cases h0 : ke0.req0 <;> cases h1 : ke0.req1 <;> simp_all
    exact eval_runFrom_dhMultiIdeal_empty_step3_key_first F κ d i sid k s0E s1 s0P flMap hinv hnot
      ih

private theorem eval_runFrom_dhMultiIdeal_empty_step3_duplex_leak
    (F : DecodablePrimeOrderGroupFamily)
    {SID : Type} [DecidableEq SID] (κ : ℕ) (d : F.Desc) {β : Type} (sid' : SID) (j : Fin 2)
    (k : DhMultiRealR F → ProbOracleComp (execSpec 2 (SubSessionInput SID KeGroupInput)
      (F.Desc ⊕ List Bool) (DhMultiRealQ SID) (DhMultiRealR F)) β)
    (s0E : (SSP.parFinLazy fun _ : SID => dhUnitResource (dhResolveExps F κ d none)).State)
    (s1 : DhIdealExpsState SID)
    (s0P : (SSP.parFinLazy fun _ : SID => dhUnitResource (dhIdealPairDraw F κ d)).State)
    (flMap : List (SID × DhSessFlags)) (hinv : IdealLazyInv3 F κ d s0E s1 s0P flMap)
    (hreq : (((assocGet s1.2 sid').getD { secParam := κ, external := false, key := none }).req0 ||
      ((assocGet s1.2 sid').getD { secParam := κ, external := false, key := none }).req1) = true)
    (e0 : DhExps) (k0 : List Bool) (hsE0 : s0E sid' = some e0) (hsP0 : s0P sid' = some (e0, k0))
    (ih : ∀ r s0E' s1' s0P' flMap', IdealLazyInv3 F κ d s0E' s1' s0P' flMap' →
      (Machine.closeEval ((SSP.parFinLazy fun _ : SID =>
        dhUnitResource (dhResolveExps F κ d none)).runFrom
          ((dhMultiIdealExpsOracle F SID κ d true).runFrom (k r) s1') s0E')).map (fun x => x.1.1) =
      (Machine.closeEval ((SSP.parFinLazy fun _ : SID =>
        dhUnitResource (dhIdealPairDraw F κ d)).runFrom
          ((dhMultiMappedOracle F SID (dhRandomTripleOfPair F d) d).runFrom (k r) flMap')
          s0P')).map (fun x => x.1.1)) :
    let sim0 := (assocGet s1.1 sid').getD { auth := { secParam := κ } }
    let ke0 := (assocGet s1.2 sid').getD { secParam := κ, external := false, key := none }
    let step := dhMultiIdealDuplexStep F κ ∅ (routedNetToSingle (.inr ⟨sid', .leak j⟩))
      e0 sim0 d ke0
    (Machine.closeEval ((SSP.parFinLazy fun _ : SID =>
      dhUnitResource (dhResolveExps F κ d none)).runFrom
        ((dhMultiIdealExpsOracle F SID κ d true).runFrom (k (.inr (.inr step.1)))
          (assocSet s1.1 sid' step.2.1, assocSet s1.2 sid' step.2.2)) s0E)).map
        (fun x => x.1.1) =
    (Machine.closeEval ((SSP.parFinLazy fun _ : SID =>
      dhUnitResource (dhIdealPairDraw F κ d)).runFrom
        (((dhMultiMappedOracle F SID (dhRandomTripleOfPair F d) d).handle
          (.inr (.inr (.inr (.inr ⟨sid', .leak j⟩))))).run flMap >>=
          fun r => (dhMultiMappedOracle F SID (dhRandomTripleOfPair F d) d).runFrom (k r.1) r.2)
          s0P)).map (fun x => x.1.1) := by
  have hs := hinv.sessSpec sid'
  have hnext := idealLazyInv3_duplex_preserves F sid' (routedNetToSingle (.inr ⟨sid', .leak j⟩))
    hinv hreq e0 hsE0
  have hsj := idealLazyInv3_syncSlot hinv hreq e0 hsE0 j
  dsimp only [dhMultiMappedOracle, StateT.run]
  dsimp only [dhMultiIdealDuplexStep, routedNetToSingle, DuplexState.routed, routedPure,
    routeNet, DuplexState.backdoor]
  dsimp only [dhMultiIdealDuplexStep, routedNetToSingle, DuplexState.routed] at hnext
  have hleak_run (st : DuplexState) :
      (StateT.run ((Sum.inr : Option (List Bool) → Option (List Bool) ⊕ Option (List Bool)) <$>
        StateT.mk (fun s : DuplexState => (pure ((s.get j).msg, s) : Id _))) st).run =
        (Sum.inr (st.get j).msg, st) := rfl
  have hst : ((assocGet flMap sid').getD {}).started j =
      keReq ((assocGet s1.2 sid').getD { secParam := κ, external := false, key := none }) j := by
    fin_cases j <;> simp [DhSessFlags.started, keReq, hs.2.2.1, hs.2.2.2.1]
  erw [hleak_run _, hsj]
  by_cases hsi :
      keReq ((assocGet s1.2 sid').getD { secParam := κ, external := false, key := none }) j
  · have hsfl : ((assocGet flMap sid').getD {}).started j = true := hst.trans hsi
    simp only [hsi, hsfl, ↓reduceIte, bind_assoc, pure_bind]
    erw [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind, PMF.map_bind,
      closeEval_parFinLazy_unitResource_some _ sid' s0P (e0, k0) hsP0, PMF.pure_bind]
    have hupdP : Function.update s0P sid' (some (e0, k0)) = s0P := by
      funext x
      by_cases hx : x = sid'
      · subst hx
        erw [Function.update_self, hsP0]
      · erw [Function.update_of_ne hx]
    rw [hupdP]
    have hsh : (dhRandomTripleOfPair F d (e0, k0)).share j = shareWord F d (e0.get j) := by
      fin_cases j <;> rfl
    rw [hsh]
    exact ih _ _ _ _ _ hnext
  · have hsfl : ((assocGet flMap sid').getD {}).started j = false := by
      rw [hst]
      exact Bool.eq_false_iff.mpr hsi
    simp only [hsi, hsfl, Bool.false_eq_true, ↓reduceIte, pure_bind]
    exact ih _ _ _ _ _ hnext

private theorem eval_runFrom_dhMultiIdeal_empty_step3_duplex_ready
    (F : DecodablePrimeOrderGroupFamily)
    {SID : Type} [DecidableEq SID] (κ : ℕ) (d : F.Desc) {β : Type}
    (a : RoutedNetQ 2 (SubSessionInput SID AuthInput) (SubSessionBackdoor SID DuplexBackdoor))
    (k : DhMultiRealR F → ProbOracleComp (execSpec 2 (SubSessionInput SID KeGroupInput)
      (F.Desc ⊕ List Bool) (DhMultiRealQ SID) (DhMultiRealR F)) β)
    (s0E : (SSP.parFinLazy fun _ : SID => dhUnitResource (dhResolveExps F κ d none)).State)
    (s1 : DhIdealExpsState SID)
    (s0P : (SSP.parFinLazy fun _ : SID => dhUnitResource (dhIdealPairDraw F κ d)).State)
    (flMap : List (SID × DhSessFlags)) (hinv : IdealLazyInv3 F κ d s0E s1 s0P flMap)
    (hreq : (((assocGet s1.2 (routedNetSID a)).getD
        { secParam := κ, external := false, key := none }).req0 ||
      ((assocGet s1.2 (routedNetSID a)).getD
        { secParam := κ, external := false, key := none }).req1) = true)
    (ih : ∀ r s0E' s1' s0P' flMap', IdealLazyInv3 F κ d s0E' s1' s0P' flMap' →
      (Machine.closeEval ((SSP.parFinLazy fun _ : SID =>
        dhUnitResource (dhResolveExps F κ d none)).runFrom
          ((dhMultiIdealExpsOracle F SID κ d true).runFrom (k r) s1') s0E')).map (fun x => x.1.1) =
      (Machine.closeEval ((SSP.parFinLazy fun _ : SID =>
        dhUnitResource (dhIdealPairDraw F κ d)).runFrom
          ((dhMultiMappedOracle F SID (dhRandomTripleOfPair F d) d).runFrom (k r) flMap')
          s0P')).map (fun x => x.1.1)) :
    (Machine.closeEval ((SSP.parFinLazy fun _ : SID =>
      dhUnitResource (dhResolveExps F κ d none)).runFrom
        (((dhMultiIdealExpsOracle F SID κ d true).handle (.inr (.inr (.inr a)))).run s1 >>=
          fun r => (dhMultiIdealExpsOracle F SID κ d true).runFrom (k r.1) r.2) s0E)).map
        (fun x => x.1.1) =
    (Machine.closeEval ((SSP.parFinLazy fun _ : SID =>
      dhUnitResource (dhIdealPairDraw F κ d)).runFrom
        (((dhMultiMappedOracle F SID (dhRandomTripleOfPair F d) d).handle
          (.inr (.inr (.inr a)))).run flMap >>=
          fun r => (dhMultiMappedOracle F SID (dhRandomTripleOfPair F d) d).runFrom (k r.1) r.2)
          s0P)).map (fun x => x.1.1) := by
  let sid := routedNetSID a
  have hs := hinv.sessSpec sid
  obtain ⟨e0, k0, hsE0, _, hsP0, _, _, _⟩ := hs.2.2.2.2.2.2.2.2.2.1 hreq
  dsimp only [dhMultiIdealExpsOracle, StateT.run]
  simp only [hreq, ↓reduceIte, bind_assoc, pure_bind]
  erw [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind, PMF.map_bind,
    closeEval_parFinLazy_unitResource_some _ sid s0E e0 hsE0, PMF.pure_bind]
  have hupd : Function.update s0E sid (some e0) = s0E := by
    funext x
    by_cases hx : x = sid
    · subst hx
      erw [Function.update_self, hsE0]
    · erw [Function.update_of_ne hx]
  rw [hupd]
  let sim0 := (assocGet s1.1 sid).getD { auth := { secParam := κ } }
  let ke0 := (assocGet s1.2 sid).getD { secParam := κ, external := false, key := none }
  have hnext := idealLazyInv3_duplex_preserves F sid (routedNetToSingle a) hinv hreq e0 hsE0
  rcases a with ⟨i, x⟩ | ⟨sid', b⟩
  · simp only [routedNetSID] at hnext hupd ⊢
    have hr : (DuplexState.routed (fun _ _ => true) ∅ (.inl (i, x.input))
        (dhSyncAuth F ∅ { desc := d, req0 := ke0.req0, req1 := ke0.req1 } e0
          { sim0.auth with secParam := κ })).1 = .inl none := by
      simp [DuplexState.routed, routedPure, routeNet, Finset.notMem_empty]
    dsimp only [dhMultiIdealDuplexStep, routedNetToSingle] at hnext ⊢
    erw [hr]
    exact ih _ _ _ _ _ hnext
  · cases b with
    | leak j =>
      exact eval_runFrom_dhMultiIdeal_empty_step3_duplex_leak F κ d sid' j k s0E s1 s0P flMap hinv
        hreq e0 k0 hsE0 hsP0 ih
    | release j =>
      dsimp only [dhMultiIdealDuplexStep, routedNetToSingle, DuplexState.routed] at hnext ⊢
      exact ih _ _ _ _ _ hnext

private theorem eval_runFrom_dhMultiIdeal_empty_step3_duplex_noop
    {F : DecodablePrimeOrderGroupFamily}
    {SID : Type} [DecidableEq SID] {κ : ℕ} {d : F.Desc}
    (a : RoutedNetQ 2 (SubSessionInput SID AuthInput) (SubSessionBackdoor SID DuplexBackdoor))
    {s0E : (SSP.parFinLazy fun _ : SID => dhUnitResource (dhResolveExps F κ d none)).State}
    {s1 : DhIdealExpsState SID}
    {s0P : (SSP.parFinLazy fun _ : SID => dhUnitResource (dhIdealPairDraw F κ d)).State}
    {flMap : List (SID × DhSessFlags)} (hinv : IdealLazyInv3 F κ d s0E s1 s0P flMap)
    (hnot : ((!((assocGet s1.2 (routedNetSID a)).getD
        { secParam := κ, external := false, key := none }).req0 &&
      !((assocGet s1.2 (routedNetSID a)).getD
        { secParam := κ, external := false, key := none }).req1)) = true) :
    let sid := routedNetSID a
    DuplexState.routed (fun _ _ => true) ∅ (routedNetToSingle a)
      { (assocGet s1.1 sid).getD { auth := { secParam := κ } } |>.auth with secParam := κ } =
      (match a with
        | .inl _ => .inl none
        | .inr ⟨_, .leak _⟩ => .inr none
        | .inr ⟨_, .release _⟩ => .inr none,
      { (assocGet s1.1 sid).getD { auth := { secParam := κ } } |>.auth with secParam := κ }) := by
  let sid := routedNetSID a
  obtain ⟨-, -, -, -, ha0, ha1⟩ := (hinv.sessSpec sid).2.2.2.2.2.2.2.2.1 hnot
  rcases a with ⟨i, x⟩ | ⟨sid', b⟩
  · simp [routedNetToSingle, DuplexState.routed, routedPure, routeNet, Finset.notMem_empty]
  · dsimp only [sid, routedNetSID] at ha0 ha1 ⊢
    cases b with
    | leak i =>
      fin_cases i
      · simp [routedNetToSingle, DuplexState.routed, routedPure, routeNet,
          DuplexState.backdoor, DuplexState.get, ha0]
      · simp [routedNetToSingle, DuplexState.routed, routedPure, routeNet,
          DuplexState.backdoor, DuplexState.get, ha1]
    | release i =>
      fin_cases i
      · simp [routedNetToSingle, DuplexState.routed, routedPure, routeNet,
          DuplexState.backdoor, DuplexState.get, DuplexState.set, AuthSlot.release, ha0]
      · simp [routedNetToSingle, DuplexState.routed, routedPure, routeNet,
          DuplexState.backdoor, DuplexState.get, DuplexState.set, AuthSlot.release, ha1]

private theorem eval_runFrom_dhMultiIdeal_empty_step3_duplex_idle
    (F : DecodablePrimeOrderGroupFamily)
    {SID : Type} [DecidableEq SID] (κ : ℕ) (d : F.Desc) {β : Type}
    (a : RoutedNetQ 2 (SubSessionInput SID AuthInput) (SubSessionBackdoor SID DuplexBackdoor))
    (k : DhMultiRealR F → ProbOracleComp (execSpec 2 (SubSessionInput SID KeGroupInput)
      (F.Desc ⊕ List Bool) (DhMultiRealQ SID) (DhMultiRealR F)) β)
    (s0E : (SSP.parFinLazy fun _ : SID => dhUnitResource (dhResolveExps F κ d none)).State)
    (s1 : DhIdealExpsState SID)
    (s0P : (SSP.parFinLazy fun _ : SID => dhUnitResource (dhIdealPairDraw F κ d)).State)
    (flMap : List (SID × DhSessFlags)) (hinv : IdealLazyInv3 F κ d s0E s1 s0P flMap)
    (hreq : (((assocGet s1.2 (routedNetSID a)).getD
        { secParam := κ, external := false, key := none }).req0 ||
      ((assocGet s1.2 (routedNetSID a)).getD
        { secParam := κ, external := false, key := none }).req1) ≠ true)
    (ih : ∀ r s0E' s1' s0P' flMap', IdealLazyInv3 F κ d s0E' s1' s0P' flMap' →
      (Machine.closeEval ((SSP.parFinLazy fun _ : SID =>
        dhUnitResource (dhResolveExps F κ d none)).runFrom
          ((dhMultiIdealExpsOracle F SID κ d true).runFrom (k r) s1') s0E')).map (fun x => x.1.1) =
      (Machine.closeEval ((SSP.parFinLazy fun _ : SID =>
        dhUnitResource (dhIdealPairDraw F κ d)).runFrom
          ((dhMultiMappedOracle F SID (dhRandomTripleOfPair F d) d).runFrom (k r) flMap')
          s0P')).map (fun x => x.1.1)) :
    (Machine.closeEval ((SSP.parFinLazy fun _ : SID =>
      dhUnitResource (dhResolveExps F κ d none)).runFrom
        (((dhMultiIdealExpsOracle F SID κ d true).handle (.inr (.inr (.inr a)))).run s1 >>=
          fun r => (dhMultiIdealExpsOracle F SID κ d true).runFrom (k r.1) r.2) s0E)).map
        (fun x => x.1.1) =
    (Machine.closeEval ((SSP.parFinLazy fun _ : SID =>
      dhUnitResource (dhIdealPairDraw F κ d)).runFrom
        (((dhMultiMappedOracle F SID (dhRandomTripleOfPair F d) d).handle
          (.inr (.inr (.inr a)))).run flMap >>=
          fun r => (dhMultiMappedOracle F SID (dhRandomTripleOfPair F d) d).runFrom (k r.1) r.2)
          s0P)).map (fun x => x.1.1) := by
  let sid := routedNetSID a
  have hs := hinv.sessSpec sid
  let ke0 := (assocGet s1.2 sid).getD { secParam := κ, external := false, key := none }
  have hnot : (!ke0.req0 && !ke0.req1) = true := by
    simp only [Bool.and_eq_true, Bool.not_eq_true']
    exact Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr hreq)
  obtain ⟨-, -, -, -, ha0, ha1⟩ := hs.2.2.2.2.2.2.2.2.1 hnot
  dsimp only [dhMultiIdealExpsOracle, StateT.run]
  simp only [hreq, Bool.false_eq_true, ↓reduceIte, pure_bind]
  have hsamp_noop := eval_runFrom_dhMultiIdeal_empty_step3_duplex_noop a hinv hnot
  have hflf : ∀ i : Fin 2, ((assocGet flMap sid).getD {}).started i = false := fun i => by
    have hnot' : ke0.req0 = false ∧ ke0.req1 = false := by
      simpa [Bool.and_eq_true, Bool.not_eq_true'] using hnot
    dsimp only [ke0] at hnot'
    fin_cases i <;> simp [DhSessFlags.started, hs.2.2.1, hs.2.2.2.1, hnot'.1, hnot'.2]
  have hinv' : IdealLazyInv3 F κ d s0E
      (assocSet s1.1 sid { (assocGet s1.1 sid).getD { auth := { secParam := κ } } with
        auth := { (assocGet s1.1 sid).getD { auth := { secParam := κ } } |>.auth with
          secParam := κ } }, s1.2) s0P flMap := ⟨fun x => by
    by_cases hx : x = sid
    · subst hx
      simp only [assocGet_assocSet_self, Option.getD_some]
      simpa [ha0, ha1, DuplexState.get] using hs
    · simp only [assocGet_assocSet_ne _ hx]
      exact hinv.sessSpec x⟩
  rcases a with ⟨i, x⟩ | ⟨sid', b⟩
  · erw [hsamp_noop]
    exact ih _ _ _ _ _ hinv'
  · cases b with
    | leak i =>
      have hsfl := hflf i
      erw [hsamp_noop]
      dsimp only [dhMultiMappedOracle, StateT.run, sid, routedNetSID] at hsfl hinv' ⊢
      simp only [hsfl, Bool.false_eq_true, ↓reduceIte, pure_bind]
      exact ih _ _ _ _ _ hinv'
    | release i =>
      have hsfl := hflf i
      erw [hsamp_noop]
      dsimp only [dhMultiMappedOracle, StateT.run, sid, routedNetSID] at hsfl hinv' ⊢
      simp only [hsfl, Bool.false_eq_true, ↓reduceIte, pure_bind]
      exact ih _ _ _ _ _ hinv'

private theorem eval_runFrom_dhMultiIdeal_empty_step3_duplex (F : DecodablePrimeOrderGroupFamily)
    {SID : Type} [DecidableEq SID] (κ : ℕ) (d : F.Desc) {β : Type}
    (a : RoutedNetQ 2 (SubSessionInput SID AuthInput) (SubSessionBackdoor SID DuplexBackdoor))
    (k : DhMultiRealR F → ProbOracleComp (execSpec 2 (SubSessionInput SID KeGroupInput)
      (F.Desc ⊕ List Bool) (DhMultiRealQ SID) (DhMultiRealR F)) β)
    (s0E : (SSP.parFinLazy fun _ : SID => dhUnitResource (dhResolveExps F κ d none)).State)
    (s1 : DhIdealExpsState SID)
    (s0P : (SSP.parFinLazy fun _ : SID => dhUnitResource (dhIdealPairDraw F κ d)).State)
    (flMap : List (SID × DhSessFlags)) (hinv : IdealLazyInv3 F κ d s0E s1 s0P flMap)
    (ih : ∀ r s0E' s1' s0P' flMap', IdealLazyInv3 F κ d s0E' s1' s0P' flMap' →
      (Machine.closeEval ((SSP.parFinLazy fun _ : SID =>
        dhUnitResource (dhResolveExps F κ d none)).runFrom
          ((dhMultiIdealExpsOracle F SID κ d true).runFrom (k r) s1') s0E')).map (fun x => x.1.1) =
      (Machine.closeEval ((SSP.parFinLazy fun _ : SID =>
        dhUnitResource (dhIdealPairDraw F κ d)).runFrom
          ((dhMultiMappedOracle F SID (dhRandomTripleOfPair F d) d).runFrom (k r) flMap')
          s0P')).map (fun x => x.1.1)) :
    (Machine.closeEval ((SSP.parFinLazy fun _ : SID =>
      dhUnitResource (dhResolveExps F κ d none)).runFrom
        (((dhMultiIdealExpsOracle F SID κ d true).handle (.inr (.inr (.inr a)))).run s1 >>=
          fun r => (dhMultiIdealExpsOracle F SID κ d true).runFrom (k r.1) r.2) s0E)).map
        (fun x => x.1.1) =
    (Machine.closeEval ((SSP.parFinLazy fun _ : SID =>
      dhUnitResource (dhIdealPairDraw F κ d)).runFrom
        (((dhMultiMappedOracle F SID (dhRandomTripleOfPair F d) d).handle
          (.inr (.inr (.inr a)))).run flMap >>=
          fun r => (dhMultiMappedOracle F SID (dhRandomTripleOfPair F d) d).runFrom (k r.1) r.2)
          s0P)).map (fun x => x.1.1) := by
  by_cases hreq :
      ((assocGet s1.2 (routedNetSID a)).getD
          { secParam := κ, external := false, key := none }).req0 ||
        ((assocGet s1.2 (routedNetSID a)).getD
          { secParam := κ, external := false, key := none }).req1
  · exact eval_runFrom_dhMultiIdeal_empty_step3_duplex_ready F κ d a k s0E s1 s0P flMap hinv hreq ih
  · exact eval_runFrom_dhMultiIdeal_empty_step3_duplex_idle F κ d a k s0E s1 s0P flMap hinv hreq ih

private theorem eval_runFrom_dhMultiIdeal_empty_step3 (F : DecodablePrimeOrderGroupFamily)
    {SID : Type} [DecidableEq SID] (κ : ℕ) (d : F.Desc) {β : Type}
    (cont : ProbOracleComp (execSpec 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiRealQ SID) (DhMultiRealR F)) β)
    (s0E : (SSP.parFinLazy fun _ : SID => dhUnitResource (dhResolveExps F κ d none)).State)
    (s1 : DhIdealExpsState SID)
    (s0P : (SSP.parFinLazy fun _ : SID => dhUnitResource (dhIdealPairDraw F κ d)).State)
    (flMap : List (SID × DhSessFlags))
    (hinv : IdealLazyInv3 F κ d s0E s1 s0P flMap) :
    (Machine.closeEval ((SSP.parFinLazy fun _ : SID =>
      dhUnitResource (dhResolveExps F κ d none)).runFrom
        ((dhMultiIdealExpsOracle F SID κ d true).runFrom cont s1) s0E)).map (fun x => x.1.1) =
    (Machine.closeEval ((SSP.parFinLazy fun _ : SID =>
      dhUnitResource (dhIdealPairDraw F κ d)).runFrom
        ((dhMultiMappedOracle F SID (dhRandomTripleOfPair F d) d).runFrom cont flMap) s0P)).map
        (fun x => x.1.1) := by
  induction cont using OracleComp.induction generalizing s0E s1 s0P flMap with
  | pure b => simp only [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
  | query_bind q k ih =>
    rcases q with m | q
    · rw [runFrom_coin_eq (dhMultiIdealExpsOracle F SID κ d true),
        runFrom_coin_eq (dhMultiMappedOracle F SID (dhRandomTripleOfPair F d) d)]
      simp only [Machine.runFrom_bind, Machine.runFrom_sample, Machine.closeEval_bind,
        Machine.closeEval_map, Machine.closeEval_sample, PMF.map_bind, PMF.bind_map]
      exact Probability.PMF.bind_congr_on_support _ _ _ fun c _ => ih c s0E s1 s0P flMap hinv
    · change (Machine.closeEval ((SSP.parFinLazy fun _ : SID =>
          dhUnitResource (dhResolveExps F κ d none)).runFrom
            ((dhMultiIdealExpsOracle F SID κ d true).runFrom (ProbOracleComp.query q >>= k) s1)
            s0E)).map (fun x => x.1.1) =
        (Machine.closeEval ((SSP.parFinLazy fun _ : SID =>
          dhUnitResource (dhIdealPairDraw F κ d)).runFrom
            ((dhMultiMappedOracle F SID (dhRandomTripleOfPair F d) d).runFrom
              (ProbOracleComp.query q >>= k) flMap) s0P)).map (fun x => x.1.1)
      erw [runFrom_query_bind (dhMultiIdealExpsOracle F SID κ d true),
        runFrom_query_bind (dhMultiMappedOracle F SID (dhRandomTripleOfPair F d) d)]
      rcases q with ⟨i, ⟨sid, inp⟩⟩ | ⟨i, req⟩ | ⟨⟨⟩ | a⟩
      · cases inp with
        | params => exact ih (some (.inl d)) s0E s1 s0P flMap hinv
        | key =>
          exact eval_runFrom_dhMultiIdeal_empty_step3_key F κ d i sid k s0E s1 s0P flMap hinv ih
      · exact ih (.inl none) s0E s1 s0P flMap hinv
      · exact ih (.inr (.inl (some d))) s0E s1 s0P flMap hinv
      · exact eval_runFrom_dhMultiIdeal_empty_step3_duplex F κ d a k s0E s1 s0P flMap hinv ih

/-- Exact all-honest (`C = ∅`) ideal-world execution equals the `parFinLazy` `dhRandomTriple` tuple
world. -/
private theorem eval_runFrom_dhMultiIdealMachine_eq_step1 (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) {SID : Type} [DecidableEq SID] (κ : ℕ) (d : F.Desc)
    {β : Type}
    (prog : ProbOracleComp (execSpec 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiRealQ SID) (DhMultiRealR F)) β) :
    (Machine.closeEval ((dhMultiIdealMachine F gen SID κ ∅).runFrom prog
      ([], { secParam := κ, external := false, desc := d, sessions := [] }))).map Prod.fst =
    (Machine.closeEval ((SSP.parFinLazy fun _ : SID =>
      dhUnitResource (dhResolveExps F κ d none)).runFrom
        ((dhMultiIdealExpsOracle F SID κ d false).runFrom prog ([], []))
        (fun _ => none))).map (fun x => x.1.1) := by
  symm
  refine eval_runFrom_eq_parFinLazy_comp_prob_inv
    (M₀ := dhUnitResource (dhResolveExps F κ d none)) (dhMultiIdealExpsOracle F SID κ d false)
    (dhMultiIdealMachine F gen SID κ ∅) (IdealLazyInv1 F κ d)
    (fun s0 s1 s2 hinv q => ?_) prog (fun _ => none) ([], [])
    ([], { secParam := κ, external := false, desc := d, sessions := [] })
    { simEq := rfl, secEq := rfl, extFalse := rfl, descEq := rfl,
      keEq := fun _ => rfl, expsMatch := fun _ => ⟨rfl, fun _ h => by simp at h⟩ }
  rcases q with ⟨i, ⟨sid, inp⟩⟩ | ⟨i, req⟩ | ⟨⟨⟩ | a⟩
  · cases inp with
    | params =>
      refine .inl ⟨pure (some (.inl d), s1), fun _ => s2, rfl, ?_, ?_⟩
      · erw [dhMultiIdealMachine_handle_inl_params _ _ _ _ (Finset.notMem_empty i),
          hinv.descEq, ProbComp.eval_pure, PMF.pure_map]
        rfl
      · intro y hy
        rw [ProbComp.eval_pure] at hy
        obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy
        exact hinv
    | key =>
      obtain ⟨p, g, h1k, h2k, h3k⟩ := idealLazyInv1_key_step F gen κ d i sid s0 s1 s2 hinv
      exact .inl ⟨p, g, h1k, h2k, h3k⟩
  · refine .inl ⟨pure (.inl none, s1), fun _ => s2, rfl, ?_, ?_⟩
    · erw [dhMultiIdealMachine_handle_inr_inl, ProbComp.eval_pure, PMF.pure_map]
      rfl
    · intro y hy
      rw [ProbComp.eval_pure] at hy
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy
      exact hinv
  · refine .inl ⟨pure (.inr (.inl (some d)), s1), fun _ => s2, rfl, ?_, ?_⟩
    · erw [dhMultiIdealMachine_handle_inr_inr_inl, hinv.descEq, ProbComp.eval_pure, PMF.pure_map]
      rfl
    · intro y hy
      rw [ProbComp.eval_pure] at hy
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy
      exact hinv
  · exact idealLazyInv1_duplex_step F gen κ d a s0 s1 s2 hinv

private theorem idealLazyInv3_init (F : DecodablePrimeOrderGroupFamily) {SID : Type}
    [DecidableEq SID] (κ : ℕ) (d : F.Desc) :
    IdealLazyInv3 F κ d (SID := SID) (fun _ => none) ([], []) (fun _ => none) [] := by
  have hinit3_rel : ∀ j : Fin 2,
      (({ secParam := κ } : DuplexState).get j).released = true →
        (({ secParam := κ } : DuplexState).get j).msg.isSome = true := by
    intro j h
    fin_cases j <;> simp only [DuplexState.get] at h <;> cases h
  have hinit3_msg : ∀ j : Fin 2,
      (({ secParam := κ } : DuplexState).get j).msg.isSome = true →
        keReq { secParam := κ, external := false, key := none } j = true ∧
          ∀ e, (none : Option DhExps) = some e →
            (({ secParam := κ } : DuplexState).get j).msg = some (shareWord F d (e.get j)) := by
    intro j h
    fin_cases j <;> simp only [DuplexState.get] at h <;> cases h
  exact ⟨fun _ =>
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
      fun h => by simp at h, fun _ => ⟨rfl, rfl⟩, hinit3_rel, hinit3_msg⟩⟩

theorem eval_exec_dhMultiIdeal_empty (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) {SID : Type} [DecidableEq SID] {AdvQ AdvR : Type}
    (A : ExecAdversary 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiNetQ SID) (DhNetR F) AdvQ AdvR)
    (Z : Environment 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool) AdvQ AdvR)
    (κ : ℕ) (aux : List Bool) :
    (exec (fkeGroupMulti F gen SID).toProtocol (compSim (dhMultiSim F SID) A) ∅ Z κ aux).eval =
      (gen κ).eval.bind fun d =>
        ((SSP.parFinLazy fun _ : SID => dhUnitResource (dhRandomTriple F κ d)).run
          ((dhMultiTupleOracle F SID d).link (absorbAdversary ∅ A Z κ aux))).eval := by
  rw [exec_compSim (fkeGroupMulti F gen SID).toProtocol (dhMultiSim F SID) A ∅ Z κ aux]
  set Z' := absorbAdversary ∅ A Z κ aux
  dsimp only [exec, Machine.run, Machine.link]
  have hinitI : (dhMultiIdealMachine F gen SID κ ∅).init =
      (fun d => (([] : List (SID × DhSimState)),
        ({ secParam := κ, external := false, desc := d,
           sessions := [] } : KeGroupMultiState F SID))) <$>
        gen κ := by
    dsimp only [dhMultiIdealMachine, execMachine, dhMultiSim, liftAdversary, Machine.liftRight,
      Machine.comp, corruptRouter, fkeGroupMulti, IdealFunctionality.toProtocol]
    simp only [bind_pure_comp, map_pure, Functor.map_map, ne_eq, not_true_eq_false, decide_false]
  erw [hinitI, ProbOracleComp.sample_map, bind_map_left, Machine.closeProgram_bind,
    Machine.closeProgram_sample, ProbComp.eval_bind]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun d _ => ?_
  rw [Machine.closeProgram_map, ProbComp.eval_map]
  change (Machine.closeEval ((dhMultiIdealMachine F gen SID κ ∅).runFrom Z'
      ([], { secParam := κ, external := false, desc := d, sessions := [] }))).map Prod.fst = _
  have h1 := eval_runFrom_dhMultiIdealMachine_eq_step1 F gen κ d Z'
  have h2 := eval_runFrom_dhMultiIdeal_empty_step2 F κ d Z' (fun _ => none) ([], [])
  have h3 := eval_runFrom_dhMultiIdeal_empty_step3 F κ d Z' (fun _ => none) ([], [])
    (fun _ => none) [] (idealLazyInv3_init F κ d)
  have h4 := eval_runFrom_parFinLazy_map_unitResource F d (dhIdealPairDraw F κ d)
    (dhRandomTriple F κ d) (dhRandomTripleOfPair F d) (eval_dhRandomTriple_eq_pair F κ d) Z'
    (fun _ => none) (fun _ => none) (fun _ => rfl) []
  erw [eval_parFinLazy_comp_eq_run (dhRandomTriple F κ d) (dhMultiTupleOracle F SID d) [] rfl]
  have h2' : (Machine.closeEval ((SSP.parFinLazy fun _ : SID =>
      dhUnitResource (dhResolveExps F κ d none)).runFrom
        ((dhMultiIdealExpsOracle F SID κ d false).runFrom Z' ([], [])) (fun _ => none))).map
          (fun x => x.1.1) =
      (Machine.closeEval ((SSP.parFinLazy fun _ : SID =>
        dhUnitResource (dhResolveExps F κ d none)).runFrom
          ((dhMultiIdealExpsOracle F SID κ d true).runFrom Z' ([], [])) (fun _ => none))).map
          (fun x => x.1.1) := by
    rw [show (fun x : (Bool × DhIdealExpsState SID) ×
          (SSP.parFinLazy fun _ : SID =>
            dhUnitResource (dhResolveExps F κ d none)).State => x.1.1) =
        Prod.fst ∘ Prod.fst from rfl, ← PMF.map_comp, ← PMF.map_comp, h2]
  exact h1.trans (h2'.trans (h3.trans h4))

/-! ### Query-bounded reduction to `MultiDDH` and tight single-`DDH` advantage bound -/

/-- Linking through `dhMultiMappedOracle` preserves query bounds because every activation makes at
most one query to `SSP.dynSessionSpec SID`. -/
theorem isQueryBounded_link_dhMultiMappedOracle (F : DecodablePrimeOrderGroupFamily) (SID : Type)
    [DecidableEq SID] {α γ : Type} (proj : α → DhTriple F) (d : F.Desc)
    {prog : ProbOracleComp (execSpec 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiRealQ SID) (DhMultiRealR F)) γ}
    {b : ℕ} (h : ProbOracleComp.IsQueryBounded prog b) :
    ProbOracleComp.IsQueryBounded ((dhMultiMappedOracle F SID proj d).link prog) b := by
  have hrun : ∀ (st : List (SID × DhSessFlags)) {δ : Type}
      (p : ProbOracleComp (execSpec 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
        (DhMultiRealQ SID) (DhMultiRealR F)) δ)
      {k : ℕ} (hp : ProbOracleComp.IsQueryBounded p k),
      ProbOracleComp.IsQueryBounded
        (Prod.fst <$> (dhMultiMappedOracle F SID proj d).runFrom p st) k := by
    intro st δ p k hp
    induction hp generalizing st with
    | pure a n => erw [Machine.runFrom_pure, map_pure]; exact OracleComp.IsCostBounded.pure _ _
    | liftBind q cont n hcont ih =>
      rcases q with r | q
      · erw [Machine.runFrom_bind]
        have hs : (dhMultiMappedOracle F SID proj d).runFrom (OracleComp.query (Sum.inl r)) st =
            (fun a => (a, st)) <$> ProbOracleComp.sample (ProbComp.unifFin r) := by
          erw [← ProbOracleComp.sample_unifFin, Machine.runFrom_sample]
        erw [hs, bind_map_left, map_bind]; rw [ProbOracleComp.sample_unifFin]
        exact ((OracleComp.IsCostBounded.query (cost := Sum.elim (fun _ => 0) (fun _ => 1))
          (Sum.inl r)).bind fun a => by simpa only [ProbComp.unifFin] using ih a st).mono
          (by simp)
      · erw [Machine.runFrom_bind, Machine.runFrom_query, map_bind]
        rcases q with ⟨i, ⟨sid, inp⟩⟩ | ⟨i, req⟩ | ⟨⟨⟩ | a⟩
        · cases inp with
          | params => erw [pure_bind]; exact (ih _ st).mono (by simp only [Sum.elim]; omega)
          | key =>
            dsimp only [dhMultiMappedOracle, StateT.run]
            simp only [bind_assoc, pure_bind]
            exact ((OracleComp.IsCostBounded.query (cost := Sum.elim (fun _ => 0) (fun _ => 1))
              (Sum.inr (sid, ()))).bind fun t => ih _ _).mono (by simp only [Sum.elim]; omega)
        · erw [pure_bind]; exact (ih _ st).mono (by simp only [Sum.elim]; omega)
        · erw [pure_bind]; exact (ih _ st).mono (by simp only [Sum.elim]; omega)
        · rcases a with ⟨i, req⟩ | ⟨sid, bk⟩
          · exact (ih _ st).mono (by simp only [Sum.elim]; omega)
          · cases bk with
            | leak i =>
              dsimp only [dhMultiMappedOracle, StateT.run]; split_ifs
              · simp only [bind_assoc, pure_bind]
                exact ((OracleComp.IsCostBounded.query (cost := Sum.elim (fun _ => 0) (fun _ => 1))
                  (Sum.inr (sid, ()))).bind fun t => ih _ _).mono
                  (by simp only [Sum.elim]; omega)
              · exact (ih _ st).mono (by simp only [Sum.elim]; omega)
            | release i => exact (ih _ _).mono (by simp only [Sum.elim]; omega)
  dsimp only [Machine.link]
  rw [ProbOracleComp.sample_pure, pure_bind]
  exact hrun [] prog (k := b) h

private theorem parFin_unitResource_runFrom {F : DecodablePrimeOrderGroupFamily}
    {draw : ProbComp (DhTriple F)} {m : ℕ} {γ : Type}
    (prog : ProbOracleComp (SSP.sessionSpec m (fun _ : Unit => DhTriple F)) γ)
    (f : Fin m → DhTriple F) :
    (SSP.parFin fun _ : Fin m => dhUnitResource draw).runFrom prog f =
      (fun a => (a, f)) <$> ProbOracleComp.sample
        (OracleComp.interpret (OracleComp.sumHandler ProbComp.unifFin fun q => pure (f q.1))
          prog) := by
  induction prog using OracleComp.induction with
  | pure a => rfl
  | query_bind q cont ih =>
    simp only [PFunctor.FreeM.bind_eq_bind]
    erw [Machine.runFrom_bind, Machine.runFrom_call]
    simp only [OracleComp.interpret_bind, OracleComp.interpret_query,
      ProbOracleComp.sample_bind, map_bind]
    cases q with
    | inl k =>
      simp only [Machine.handler, OracleComp.sumHandler]
      exact congrArg (fun g => ProbOracleComp.sample (ProbComp.unifFin k) >>= g) (funext ih)
    | inr q =>
      rcases q with ⟨j, u⟩
      have hupd : Function.update f j (f j) = f := by
        funext i; by_cases hi : i = j <;> simp [hi]
      simp only [Machine.handler, OracleComp.sumHandler]
      erw [SSP.parFin_handle]
      simp only [dhUnitResource, StateT.run, ProbOracleComp.sample_pure, map_pure, pure_bind, hupd]
      exact ih (f j)

private theorem eval_run_parFin_unitResource {F : DecodablePrimeOrderGroupFamily}
    {draw : ProbComp (DhTriple F)} {m : ℕ} {γ : Type}
    (prog : ProbOracleComp (SSP.sessionSpec m (fun _ : Unit => DhTriple F)) γ) :
    ((SSP.parFin fun _ : Fin m => dhUnitResource draw).run prog).eval =
      (Probability.PMF.iid draw.eval m).bind fun f =>
        (OracleComp.interpret (OracleComp.sumHandler ProbComp.unifFin fun q => pure (f q.1))
          prog).eval := by
  simp only [Machine.run, Machine.link, Machine.closeProgram_bind, Machine.closeProgram_sample,
    ProbComp.eval_bind]
  have hinit : ProbComp.eval ((SSP.parFin fun _ : Fin m => dhUnitResource draw).init) =
      Probability.PMF.iid draw.eval m := by
    change ProbComp.eval (OracleComp.pi fun _ : Fin m => draw) = _
    rw [ProbComp.eval_pi_eq_piFin, Probability.PMF.piFin_const]
  rw [hinit]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun f _ => ?_
  erw [Machine.closeProgram_map]
  have hr := congrArg
    (fun p : ProbOracleComp OracleSpec.empty (γ × (Fin m → DhTriple F)) =>
      (Prod.fst <$> Machine.closeProgram p).eval)
    (parFin_unitResource_runFrom (draw := draw) prog f)
  refine hr.trans ?_
  simp only [Machine.closeProgram_map, Machine.closeProgram_sample, ProbComp.eval_map,
    PMF.map_comp, Function.comp_def]
  exact PMF.map_id _

private theorem answerMultiTriples_dhMultiChallenge_leak (F : DecodablePrimeOrderGroupFamily)
    {SID : Type} [DecidableEq SID] (Q : ℕ → ℕ) (κ : ℕ) (d : F.Desc)
    (f : Fin (Q κ + 1) → DhTriple F) {β : Type} (sid : SID) (i : Fin 2)
    (k : DhMultiRealR F → ProbOracleComp (execSpec 2 (SubSessionInput SID KeGroupInput)
      (F.Desc ⊕ List Bool) (DhMultiRealQ SID) (DhMultiRealR F)) β)
    (seen : List SID) (flMap : List (SID × DhSessFlags))
    (ih : ∀ r seen' flMap',
      answerMultiTriples (Prod.fst <$> (dhMultiChallenge F SID Q κ ∅).runFrom (k r)
          (seen', flMap')) { desc := d, triples := List.ofFn f } =
        OracleComp.interpret (OracleComp.sumHandler ProbComp.unifFin fun q => pure (f q.1))
          (Prod.fst <$> (SSP.allocMachine SID (Q κ) (fun _ : Unit => DhTriple F)).runFrom
            (Prod.fst <$> (dhMultiTupleOracle F SID d).runFrom (k r) flMap') seen')) :
    answerMultiTriples (Prod.fst <$> (((dhMultiChallenge F SID Q κ ∅).handle
        (.inr (.inr (.inr (.inr ⟨sid, .leak i⟩))))).run (seen, flMap) >>=
          fun r => (dhMultiChallenge F SID Q κ ∅).runFrom (k r.1) r.2))
        { desc := d, triples := List.ofFn f } =
      OracleComp.interpret (OracleComp.sumHandler ProbComp.unifFin fun q => pure (f q.1))
        (Prod.fst <$> (SSP.allocMachine SID (Q κ) (fun _ : Unit => DhTriple F)).runFrom
          (Prod.fst <$> (((dhMultiTupleOracle F SID d).handle
            (.inr (.inr (.inr (.inr ⟨sid, .leak i⟩))))).run flMap >>=
              fun r => (dhMultiTupleOracle F SID d).runFrom (k r.1) r.2)) seen) := by
  have getD_ofFn (j : Fin (Q κ + 1)) :
      (List.ofFn f).getD j.val (dhDefaultTriple F d) = f j := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    simp only [j.isLt, ↓reduceDIte, Option.getD_some]
  dsimp only [dhMultiChallenge, dhMultiTupleOracle, dhMultiMappedOracle, StateT.run,
    queryNet, answerMultiTriples]
  split_ifs with hs
  · erw [map_bind, bind_assoc]
    simp only [bind_assoc, pure_bind]
    erw [OracleComp.interpret_bind, OracleComp.interpret_query]
    simp only [OracleComp.sumHandler, pure_bind, getD_ofFn]
    erw [map_bind, Machine.runFrom_bind, Machine.runFrom_query]
    dsimp only [SSP.allocMachine, StateT.run]
    erw [map_bind, bind_assoc]
    simp only [pure_bind]
    erw [OracleComp.interpret_bind, OracleComp.interpret_query]
    simp only [OracleComp.sumHandler, pure_bind]
    exact ih _ _ _
  · erw [map_bind, pure_bind, pure_bind]
    exact ih _ seen flMap

private theorem answerMultiTriples_dhMultiChallenge_key (F : DecodablePrimeOrderGroupFamily)
    {SID : Type} [DecidableEq SID] (Q : ℕ → ℕ) (κ : ℕ) (d : F.Desc)
    (f : Fin (Q κ + 1) → DhTriple F) {β : Type} (i : Fin 2) (sid : SID)
    (k : Option (F.Desc ⊕ List Bool) → ProbOracleComp (execSpec 2 (SubSessionInput SID KeGroupInput)
      (F.Desc ⊕ List Bool) (DhMultiRealQ SID) (DhMultiRealR F)) β)
    (seen : List SID) (flMap : List (SID × DhSessFlags))
    (ih : ∀ r seen' flMap',
      answerMultiTriples (Prod.fst <$> (dhMultiChallenge F SID Q κ ∅).runFrom (k r)
          (seen', flMap')) { desc := d, triples := List.ofFn f } =
        OracleComp.interpret (OracleComp.sumHandler ProbComp.unifFin fun q => pure (f q.1))
          (Prod.fst <$> (SSP.allocMachine SID (Q κ) (fun _ : Unit => DhTriple F)).runFrom
            (Prod.fst <$> (dhMultiTupleOracle F SID d).runFrom (k r) flMap') seen')) :
    answerMultiTriples (Prod.fst <$> (((dhMultiChallenge F SID Q κ ∅).handle
        (.inl (i, ⟨sid, .key⟩))).run (seen, flMap) >>=
          fun r => (dhMultiChallenge F SID Q κ ∅).runFrom (k r.1) r.2))
        { desc := d, triples := List.ofFn f } =
      OracleComp.interpret (OracleComp.sumHandler ProbComp.unifFin fun q => pure (f q.1))
        (Prod.fst <$> (SSP.allocMachine SID (Q κ) (fun _ : Unit => DhTriple F)).runFrom
          (Prod.fst <$> (((dhMultiTupleOracle F SID d).handle
            (.inl (i, ⟨sid, .key⟩))).run flMap >>=
              fun r => (dhMultiTupleOracle F SID d).runFrom (k r.1) r.2)) seen) := by
  have getD_ofFn (j : Fin (Q κ + 1)) :
      (List.ofFn f).getD j.val (dhDefaultTriple F d) = f j := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    simp only [j.isLt, ↓reduceDIte, Option.getD_some]
  dsimp only [dhMultiChallenge, dhMultiTupleOracle, dhMultiMappedOracle, StateT.run,
    queryNet, answerMultiTriples]
  erw [map_bind, bind_assoc]
  simp only [bind_assoc, pure_bind]
  erw [OracleComp.interpret_bind, OracleComp.interpret_query]
  simp only [OracleComp.sumHandler, pure_bind, getD_ofFn]
  erw [map_bind, Machine.runFrom_bind, Machine.runFrom_query]
  dsimp only [SSP.allocMachine, StateT.run]
  erw [map_bind, bind_assoc]
  simp only [pure_bind]
  erw [OracleComp.interpret_bind, OracleComp.interpret_query]
  simp only [OracleComp.sumHandler, pure_bind]
  exact ih _ _ _

private theorem answerMultiTriples_dhMultiChallenge_eq (F : DecodablePrimeOrderGroupFamily)
    {SID : Type} [DecidableEq SID] (Q : ℕ → ℕ) (κ : ℕ) (d : F.Desc)
    (f : Fin (Q κ + 1) → DhTriple F) {β : Type}
    (prog : ProbOracleComp (execSpec 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiRealQ SID) (DhMultiRealR F)) β)
    (seen : List SID) (flMap : List (SID × DhSessFlags)) :
    answerMultiTriples (Prod.fst <$> (dhMultiChallenge F SID Q κ ∅).runFrom prog (seen, flMap))
        { desc := d, triples := List.ofFn f } =
      OracleComp.interpret (OracleComp.sumHandler ProbComp.unifFin fun q => pure (f q.1))
        (Prod.fst <$> (SSP.allocMachine SID (Q κ) (fun _ : Unit => DhTriple F)).runFrom
          (Prod.fst <$> (dhMultiTupleOracle F SID d).runFrom prog flMap) seen) := by
  induction prog using OracleComp.induction generalizing seen flMap with
  | pure b =>
    simp only [Machine.runFrom_pure, map_pure, answerMultiTriples]
    erw [Machine.runFrom_pure]
    simp only [map_pure, OracleComp.interpret_pure]
  | query_bind q k ih =>
    rcases q with m | q
    · simp only [answerMultiTriples]
      erw [runFrom_coin_eq (dhMultiChallenge F SID Q κ ∅),
        runFrom_coin_eq (dhMultiTupleOracle F SID d)]
      simp only [map_bind]
      erw [Machine.runFrom_bind, Machine.runFrom_sample]
      simp only [bind_map_left, map_bind, OracleComp.interpret_bind, ProbOracleComp.sample,
        ProbComp.unifFin]
      congr 1
      funext c
      exact ih c seen flMap
    · change answerMultiTriples (Prod.fst <$> (dhMultiChallenge F SID Q κ ∅).runFrom
          (ProbOracleComp.query q >>= k) (seen, flMap)) _ =
        OracleComp.interpret _ (Prod.fst <$>
          (SSP.allocMachine SID (Q κ) (fun _ : Unit => DhTriple F)).runFrom
            (Prod.fst <$> (dhMultiTupleOracle F SID d).runFrom
              (ProbOracleComp.query q >>= k) flMap) seen)
      erw [runFrom_query_bind (dhMultiChallenge F SID Q κ ∅),
        runFrom_query_bind (dhMultiTupleOracle F SID d)]
      rcases q with ⟨i, ⟨sid, inp⟩⟩ | ⟨i, req⟩ | ⟨⟨⟩ | a⟩
      · cases inp with
        | params =>
          dsimp only [dhMultiChallenge, dhMultiTupleOracle, dhMultiMappedOracle, StateT.run,
            queryNet, answerMultiTriples]
          simp only [map_bind, bind_assoc, pure_bind]
          erw [OracleComp.interpret_bind, OracleComp.interpret_query]
          simp only [OracleComp.sumHandler, pure_bind]
          exact ih (some (.inl d)) seen flMap
        | key =>
          exact answerMultiTriples_dhMultiChallenge_key F Q κ d f i sid k seen flMap ih
      · dsimp only [dhMultiChallenge, dhMultiTupleOracle, dhMultiMappedOracle, StateT.run,
          answerMultiTriples]
        simp only [pure_bind]
        exact ih _ seen flMap
      · dsimp only [dhMultiChallenge, dhMultiTupleOracle, dhMultiMappedOracle, StateT.run,
          queryNet, answerMultiTriples]
        simp only [map_bind, bind_assoc, pure_bind]
        erw [OracleComp.interpret_bind, OracleComp.interpret_query]
        simp only [OracleComp.sumHandler, pure_bind]
        exact ih _ seen flMap
      · rcases a with ⟨i, req⟩ | ⟨sid, bk⟩
        · dsimp only [dhMultiChallenge, dhMultiTupleOracle, dhMultiMappedOracle, StateT.run,
            answerMultiTriples]
          simp only [pure_bind]
          exact ih _ seen flMap
        · cases bk with
          | leak i =>
            exact answerMultiTriples_dhMultiChallenge_leak F Q κ d f sid i k seen flMap ih
          | release i =>
            dsimp only [dhMultiChallenge, dhMultiTupleOracle, dhMultiMappedOracle, StateT.run,
              answerMultiTriples]
            erw [map_bind, pure_bind, pure_bind]
            exact ih _ seen _

/-- `MultiDDHDistinguisher` built from any program `prog : ℕ → ProbOracleComp ... Bool` and
query-bound schedule `Q`. -/
@[expose] def dhMultiMultiDDHDistinguisherProg (F : DecodablePrimeOrderGroupFamily) (SID : Type)
    [DecidableEq SID] (Q : ℕ → ℕ)
    (prog : ℕ → ProbOracleComp (execSpec 2 (SubSessionInput SID KeGroupInput)
      (F.Desc ⊕ List Bool) (DhMultiRealQ SID) (DhMultiRealR F)) Bool) :
    F.toPrimeOrderGroupFamily.MultiDDHDistinguisher :=
  fun κ d blocks =>
    answerMultiTriples ((dhMultiChallenge F SID Q κ ∅).link (prog κ))
      { desc := d, triples := blocks.map (dhTripleOfBlock F d) }

/-- `MultiDDHDistinguisher` built from adversary `A`, environment `Z`, auxiliary input `aux`, and
query bound `Q`. -/
@[expose] def dhMultiMultiDDHDistinguisher (F : DecodablePrimeOrderGroupFamily) (SID : Type)
    [DecidableEq SID] (Q : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiNetQ SID) (DhNetR F) AdvQ AdvR)
    (Z : Environment 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool) AdvQ AdvR)
    (aux : List Bool) : F.toPrimeOrderGroupFamily.MultiDDHDistinguisher :=
  dhMultiMultiDDHDistinguisherProg F SID Q (fun κ => absorbAdversary ∅ A Z κ aux)

/-- One-secret Multi-DDH (I) block obtained by shifting `(u, v, w)` by `ρ ← F.sampleExp κ d`
and rerandomizing `(v, w)` with `σ, τ ← F.sampleExp κ d` ([BonehShoup2023], Exercises 10.8 &
10.11). -/
@[expose] noncomputable def dhShiftRerandomizeBlock (F : PrimeOrderGroupFamily) (κ : ℕ)
    (d : F.Desc) (u v w : F.Carrier d) :
    ProbComp (F.Carrier d × List (F.Carrier d × F.Carrier d)) := do
  let ρ ← F.sampleExp κ d
  let (u', w') := F.ddhShift d u v w ρ
  let σ ← F.sampleExp κ d
  let τ ← F.sampleExp κ d
  return (u', [F.ddhFixedURerandomize d u' v w' σ τ])

/-- Word-level reduction from a `MultiDDHDistinguisher` with `secretCount κ` one-pair blocks to a
single `DDHDistinguisher` via `dhShiftRerandomizeBlock`. -/
@[expose] noncomputable def dhMultiToDDHDistinguisher (F : PrimeOrderGroupFamily)
    (secretCount : ℕ → ℕ) (D : F.MultiDDHDistinguisher) : F.DDHDistinguisher :=
  fun κ d u v w => do
    let blocks ← OracleComp.replicate (secretCount κ) (dhShiftRerandomizeBlock F κ d u v w)
    D κ d blocks

/-- Explicit single-DDH distinguisher obtained via `dhMultiToDDHDistinguisher` with
`secretCount κ = Q κ + 1`. -/
@[expose] noncomputable def dhMultiDistinguisherOfQueryBounded
    (F : DecodablePrimeOrderGroupFamily) (SID : Type) [DecidableEq SID] (Q : ℕ → ℕ)
    {AdvQ AdvR : Type}
    (A : ExecAdversary 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiNetQ SID) (DhNetR F) AdvQ AdvR)
    (Z : Environment 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool) AdvQ AdvR)
    (aux : List Bool) : F.toPrimeOrderGroupFamily.DDHDistinguisher :=
  dhMultiToDDHDistinguisher F.toPrimeOrderGroupFamily (fun κ => Q κ + 1)
    (dhMultiMultiDDHDistinguisher F SID Q A Z aux)

private noncomputable def dhShiftRerandomizeBlockLaw (F : PrimeOrderGroupFamily) (d : F.Desc)
    (u v w : F.Carrier d) : PMF (F.Carrier d × List (F.Carrier d × F.Carrier d)) := do
  let ρ ← Probability.PMF.uniformOfFintype (ZMod (F.order d))
  let (u', w') := F.ddhShift d u v w ρ
  let σ ← Probability.PMF.uniformOfFintype (ZMod (F.order d))
  let τ ← Probability.PMF.uniformOfFintype (ZMod (F.order d))
  return (u', [F.ddhFixedURerandomize d u' v w' σ τ])

private theorem advantage_bind_dhShiftRerandomizeBlock_le (F : PrimeOrderGroupFamily) (κ : ℕ)
    (d : F.Desc) (u v w : F.Carrier d)
    (k : F.Carrier d × List (F.Carrier d × F.Carrier d) → Game) :
    Game.advantage ((dhShiftRerandomizeBlock F κ d u v w).eval.bind k)
      ((dhShiftRerandomizeBlockLaw F d u v w).bind k) ≤ 3 / 2 ^ κ := by
  simp only [dhShiftRerandomizeBlock, dhShiftRerandomizeBlockLaw, ProbComp.eval_bind,
    ProbComp.eval_pure, pmf_norm, PMF.bind_bind, PMF.pure_bind]
  refine (Game.advantage_triangle _
    ((Probability.PMF.uniformOfFintype (ZMod (F.order d))).bind fun ρ =>
      (F.sampleExp κ d).eval.bind fun σ => (F.sampleExp κ d).eval.bind fun τ =>
        let p := F.ddhShift d u v w ρ
        k (p.1, [F.ddhFixedURerandomize d p.1 v p.2 σ τ])) _).trans ?_
  have h1 := F.advantage_bind_sampleExp_le κ d fun ρ =>
    (F.sampleExp κ d).eval.bind fun σ => (F.sampleExp κ d).eval.bind fun τ =>
      let p := F.ddhShift d u v w ρ
      k (p.1, [F.ddhFixedURerandomize d p.1 v p.2 σ τ])
  have h2 := Game.advantage_bind_le_nnreal (Probability.PMF.uniformOfFintype (ZMod (F.order d)))
    _ _ fun ρ => F.advantage_bind_sampleExp_pair_le κ d fun σ τ =>
      let p := F.ddhShift d u v w ρ
      k (p.1, [F.ddhFixedURerandomize d p.1 v p.2 σ τ])
  refine (add_le_add h1 h2).trans_eq (NNReal.eq ?_)
  push_cast; ring

private theorem advantage_replicate_dhShiftRerandomizeBlock_le (F : PrimeOrderGroupFamily)
    (κ m : ℕ) (d : F.Desc) (u v w : F.Carrier d)
    (k : List (F.Carrier d × List (F.Carrier d × F.Carrier d)) → Game) :
    Game.advantage
      ((ProbComp.eval (OracleComp.replicate m (dhShiftRerandomizeBlock F κ d u v w))).bind k)
      ((Probability.PMF.iid (dhShiftRerandomizeBlockLaw F d u v w) m).bind fun blocks =>
        k (List.ofFn blocks)) ≤ 3 * m / 2 ^ κ := by
  induction m generalizing k with
  | zero => simp [OracleComp.replicate_zero, Probability.PMF.iid, List.ofFn_zero]
  | succ m ih =>
    simp only [OracleComp.replicate_succ, Probability.PMF.iid, ProbComp.eval_bind,
      ProbComp.eval_map, pmf_norm, Function.comp_def, List.ofFn_succ]
    refine (Game.advantage_triangle _
      ((dhShiftRerandomizeBlockLaw F d u v w).bind fun x =>
        (ProbComp.eval (OracleComp.replicate m (dhShiftRerandomizeBlock F κ d u v w))).bind
          fun xs => k (x :: xs)) _).trans ?_
    have hhead := advantage_bind_dhShiftRerandomizeBlock_le F κ d u v w fun x =>
      (ProbComp.eval (OracleComp.replicate m (dhShiftRerandomizeBlock F κ d u v w))).bind
        fun xs => k (x :: xs)
    have htail := Game.advantage_bind_le_nnreal (dhShiftRerandomizeBlockLaw F d u v w) _ _ fun x =>
      ih (fun xs => k (x :: xs))
    refine (add_le_add hhead htail).trans_eq (NNReal.eq ?_)
    push_cast; ring

private noncomputable def dhRealTripleLaw (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) :
    PMF (DhTriple F) :=
  (Probability.PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
    (Probability.PMF.uniformOfFintype (ZMod (F.order d))).bind fun β =>
      PMF.pure {
        share0 := F.encode d (α • F.generator d)
        share1 := F.encode d (β • F.generator d)
        key := F.encode d ((α * β) • F.generator d) }

private noncomputable def dhRandomTripleLaw (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) :
    PMF (DhTriple F) :=
  (Probability.PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
    (Probability.PMF.uniformOfFintype (ZMod (F.order d))).bind fun β =>
      (Probability.PMF.uniformOfFintype (ZMod (F.order d))).bind fun γ =>
        PMF.pure {
          share0 := F.encode d (α • F.generator d)
          share1 := F.encode d (β • F.generator d)
          key := F.encode d (γ • F.generator d) }

private theorem dhTripleOfBlock_shiftRerandomize_real (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (α β : ZMod (F.order d)) :
    (dhShiftRerandomizeBlockLaw F.toPrimeOrderGroupFamily d
        (α • F.generator d) (β • F.generator d) ((α * β) • F.generator d)).map
        (dhTripleOfBlock F d) = dhRealTripleLaw F d := by
  simp only [dhShiftRerandomizeBlockLaw, dhRealTripleLaw,
    PrimeOrderGroupFamily.ddhShift_smul_generator,
    PrimeOrderGroupFamily.ddhFixedURerandomize_smul_generator, sub_self, add_zero, mul_zero,
    pmf_norm, PMF.map_bind, PMF.pure_map, dhTripleOfBlock, List.headD_cons]
  relabel_uniform (Equiv.addLeft α) with ρ'
  rw [PMF.bind_comm]
  have hinner (τ : ZMod (F.order d)) :
      ((Probability.PMF.uniformOfFintype (ZMod (F.order d))).bind fun σ =>
        PMF.pure (⟨F.encode d ((α + ρ') • F.generator d),
          F.encode d ((σ + τ * β) • F.generator d),
          F.encode d (((α + ρ') * (σ + τ * β)) • F.generator d)⟩ : DhTriple F)) =
      ((Probability.PMF.uniformOfFintype (ZMod (F.order d))).bind fun σ' =>
        PMF.pure (⟨F.encode d ((α + ρ') • F.generator d),
          F.encode d (σ' • F.generator d),
          F.encode d (((α + ρ') * σ') • F.generator d)⟩ : DhTriple F)) := by
    relabel_uniform (Equiv.addRight (τ * β))
  simp_rw [hinner, PMF.bind_const]; rfl

private theorem dhTripleOfBlock_shiftRerandomize_random (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) {α β γ : ZMod (F.order d)} (hγ : γ ≠ α * β) :
    (dhShiftRerandomizeBlockLaw F.toPrimeOrderGroupFamily d
        (α • F.generator d) (β • F.generator d) (γ • F.generator d)).map
        (dhTripleOfBlock F d) = dhRandomTripleLaw F d := by
  simp only [dhShiftRerandomizeBlockLaw, dhRandomTripleLaw,
    PrimeOrderGroupFamily.ddhShift_smul_generator,
    PrimeOrderGroupFamily.ddhFixedURerandomize_smul_generator, pmf_norm, PMF.map_bind,
    PMF.pure_map, dhTripleOfBlock, List.headD_cons]
  relabel_uniform (fun p : ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d) =>
    (α + p.1, p.2.1 + p.2.2 * β,
      (α + p.1) * (p.2.1 + p.2.2 * β) + p.2.2 * (γ - α * β)))
  · rintro ⟨ρ₁, σ₁, τ₁⟩ ⟨ρ₂, σ₂, τ₂⟩ h
    simp only [Prod.mk.injEq] at h
    have hρ : ρ₁ = ρ₂ := add_left_cancel h.1
    subst hρ
    have hτ : τ₁ = τ₂ := by
      apply mul_right_cancel₀ (sub_ne_zero.mpr hγ)
      linear_combination -(α + ρ₁) * h.2.1 + h.2.2
    subst hτ
    exact Prod.ext rfl (Prod.ext (add_right_cancel h.2.1) rfl)
  · refine congrArg PMF.pure ?_
    congr 3; ring

private theorem advantage_iid_realTriple_le (F : DecodablePrimeOrderGroupFamily)
    (κ : ℕ) (d : F.Desc) (m : ℕ) (test : (Fin m → DhTriple F) → Game) :
    Game.advantage ((Probability.PMF.iid (dhRealTriple F κ d).eval m).bind test)
      ((Probability.PMF.iid (dhRealTripleLaw F d) m).bind test) ≤ 2 * m / 2 ^ κ := by
  have hone : Probability.CloseTo (dhRealTriple F κ d).eval (dhRealTripleLaw F d)
      ((2 / 2 ^ κ : ℝ≥0) : ℝ≥0∞) :=
    Game.closeTo_iff_forall_advantage_bind_le.2 fun k => by
      simpa [dhRealTriple, dhRealTripleLaw, shareWord_eq_encode, ProbComp.eval_bind,
        ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, Function.comp_def] using
        F.toPrimeOrderGroupFamily.advantage_bind_sampleExp_pair_le κ d fun α β => k
          { share0 := F.encode d (α • F.generator d)
            share1 := F.encode d (β • F.generator d)
            key := F.encode d ((α * β) • F.generator d) }
  have h := Game.coe_advantage_bind_le_of_closeTo
    (Probability.CloseTo.piFin (k := m) fun _ => hone) test
  rw [Probability.PMF.piFin_const, Probability.PMF.piFin_const, ← ENNReal.coe_natCast,
    ← ENNReal.coe_mul] at h
  refine (ENNReal.coe_le_coe.1 h).trans_eq ?_
  ring

private theorem advantage_iid_randomTriple_le (F : DecodablePrimeOrderGroupFamily)
    (κ : ℕ) (d : F.Desc) (m : ℕ) (test : (Fin m → DhTriple F) → Game) :
    Game.advantage ((Probability.PMF.iid (dhRandomTriple F κ d).eval m).bind test)
      ((Probability.PMF.iid (dhRandomTripleLaw F d) m).bind test) ≤ 2 * m / 2 ^ κ := by
  have hone : Probability.CloseTo (dhRandomTriple F κ d).eval (dhRandomTripleLaw F d)
      ((2 / 2 ^ κ : ℝ≥0) : ℝ≥0∞) :=
    Game.closeTo_iff_forall_advantage_bind_le.2 fun k => by
      simp only [dhRandomTriple, dhRandomTripleLaw, uniformKey, shareWord_eq_encode,
        ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform, PMF.bind_bind, PMF.pure_bind]
      exact F.toPrimeOrderGroupFamily.advantage_bind_sampleExp_pair_le κ d fun α β =>
        (Probability.PMF.uniformOfFintype (ZMod (F.order d))).bind fun γ =>
          k { share0 := F.encode d (α • F.generator d)
              share1 := F.encode d (β • F.generator d)
              key := F.encode d (γ • F.generator d) }
  have h := Game.coe_advantage_bind_le_of_closeTo
    (Probability.CloseTo.piFin (k := m) fun _ => hone) test
  rw [Probability.PMF.piFin_const, Probability.PMF.piFin_const, ← ENNReal.coe_natCast,
    ← ENNReal.coe_mul] at h
  refine (ENNReal.coe_le_coe.1 h).trans_eq ?_
  ring

private theorem advantage_dhMulti_realHop_le (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (κ m : ℕ) (D : F.toPrimeOrderGroupFamily.MultiDDHDistinguisher)
    (evalF : F.Desc → (Fin m → DhTriple F) → Game)
    (hblock : ∀ d blocks, ProbComp.eval (D κ d (List.ofFn blocks)) =
      evalF d (fun j => dhTripleOfBlock F d (blocks j))) :
    Game.advantage
        ((gen κ).eval.bind fun d =>
          (Probability.PMF.iid (dhRealTriple F κ d).eval m).bind (evalF d))
        (F.toPrimeOrderGroupFamily.ddhRealGame (fun n => (gen n).eval)
          (dhMultiToDDHDistinguisher F.toPrimeOrderGroupFamily (fun _ => m) D) κ) ≤
      (5 * m : ℝ≥0) / 2 ^ κ := by
  let exactReal : Game := (gen κ).eval.bind fun d =>
    (Probability.PMF.iid (dhRealTripleLaw F d) m).bind (evalF d)
  have h1 : Game.advantage
      ((gen κ).eval.bind fun d => (Probability.PMF.iid (dhRealTriple F κ d).eval m).bind (evalF d))
      exactReal ≤ 2 * m / 2 ^ κ :=
    Game.advantage_bind_le_nnreal (gen κ).eval _ _ fun d =>
      advantage_iid_realTriple_le F κ d m (evalF d)
  have hrealEq : exactReal =
      (gen κ).eval.bind fun d =>
        (F.toPrimeOrderGroupFamily.ddhRealTupleLaw d).bind fun (u, v, w) =>
          (Probability.PMF.iid (dhShiftRerandomizeBlockLaw F.toPrimeOrderGroupFamily d u v w)
            m).bind fun blocks => ProbComp.eval (D κ d (List.ofFn blocks)) := by
    dsimp only [exactReal]
    congr 1; funext d
    simp only [PrimeOrderGroupFamily.ddhRealTupleLaw, pmf_norm, PMF.bind_bind, PMF.pure_bind]
    rw [← PMF.bind_const (Probability.PMF.uniformOfFintype (ZMod (F.order d)))
      ((Probability.PMF.iid (dhRealTripleLaw F d) m).bind (evalF d))]
    peel_binds α
    rw [← PMF.bind_const (Probability.PMF.uniformOfFintype (ZMod (F.order d)))
      ((Probability.PMF.iid (dhRealTripleLaw F d) m).bind (evalF d))]
    peel_binds β
    have hmap := dhTripleOfBlock_shiftRerandomize_real F d α β
    simp_rw [hblock, ← hmap, Probability.PMF.iid_map, PMF.bind_map]; rfl
  have h2 : Game.advantage exactReal
      (F.toPrimeOrderGroupFamily.ddhRealGame (fun n => (gen n).eval)
        (dhMultiToDDHDistinguisher F.toPrimeOrderGroupFamily (fun _ => m) D) κ) ≤
      3 * m / 2 ^ κ := by
    rw [hrealEq, Game.advantage_comm]
    simp only [PrimeOrderGroupFamily.ddhRealGame, Game.withSetup,
      Cslib.Crypto.ddhRealExperiment, PrimeOrderGroupFamily.ddhRealTupleLaw,
      dhMultiToDDHDistinguisher, ProbComp.eval_bind, ProbComp.eval_uniform, pmf_norm, PMF.bind_bind]
    refine Game.advantage_bind_le_nnreal (gen κ).eval _ _ fun d => ?_
    refine Game.advantage_bind_le_nnreal _ _ _ fun α => ?_
    refine Game.advantage_bind_le_nnreal _ _ _ fun β => ?_
    simpa only [PMF.pure_bind] using advantage_replicate_dhShiftRerandomizeBlock_le
      F.toPrimeOrderGroupFamily κ m d (α • F.generator d) (β • F.generator d)
      ((α * β) • F.generator d) fun blocks => ProbComp.eval (D κ d blocks)
  refine ((Game.advantage_triangle _ exactReal _).trans (add_le_add h1 h2)).trans_eq (NNReal.eq ?_)
  push_cast; ring

private theorem advantage_dhMulti_randomHop_le (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (κ m : ℕ) (D : F.toPrimeOrderGroupFamily.MultiDDHDistinguisher)
    (evalF : F.Desc → (Fin m → DhTriple F) → Game)
    (hblock : ∀ d blocks, ProbComp.eval (D κ d (List.ofFn blocks)) =
      evalF d (fun j => dhTripleOfBlock F d (blocks j))) :
    Game.advantage
        (F.toPrimeOrderGroupFamily.ddhRandomGame (fun n => (gen n).eval)
          (dhMultiToDDHDistinguisher F.toPrimeOrderGroupFamily (fun _ => m) D) κ)
        ((gen κ).eval.bind fun d =>
          (Probability.PMF.iid (dhRandomTriple F κ d).eval m).bind (evalF d)) ≤
      (∑' d, (gen κ).eval d * (F.order d : ℝ≥0∞)⁻¹).toNNReal + (5 * m : ℝ≥0) / 2 ^ κ := by
  let exactRandom : Game := (gen κ).eval.bind fun d =>
    (Probability.PMF.iid (dhRandomTripleLaw F d) m).bind (evalF d)
  let midRandom : Game := (gen κ).eval.bind fun d =>
    (F.toPrimeOrderGroupFamily.ddhRandomTupleLaw d).bind fun (u, v, w) =>
      (Probability.PMF.iid (dhShiftRerandomizeBlockLaw F.toPrimeOrderGroupFamily d u v w) m).bind
        fun blocks => ProbComp.eval (D κ d (List.ofFn blocks))
  have h1 : Game.advantage
      (F.toPrimeOrderGroupFamily.ddhRandomGame (fun n => (gen n).eval)
        (dhMultiToDDHDistinguisher F.toPrimeOrderGroupFamily (fun _ => m) D) κ)
      midRandom ≤ 3 * m / 2 ^ κ := by
    dsimp only [midRandom]
    simp only [PrimeOrderGroupFamily.ddhRandomGame, Game.withSetup,
      Cslib.Crypto.ddhRandomExperiment, PrimeOrderGroupFamily.ddhRandomTupleLaw,
      dhMultiToDDHDistinguisher, ProbComp.eval_bind, ProbComp.eval_uniform, pmf_norm, PMF.bind_bind]
    refine Game.advantage_bind_le_nnreal (gen κ).eval _ _ fun d => ?_
    refine Game.advantage_bind_le_nnreal _ _ _ fun α => ?_
    refine Game.advantage_bind_le_nnreal _ _ _ fun β => ?_
    refine Game.advantage_bind_le_nnreal _ _ _ fun γ => ?_
    simpa only [PMF.pure_bind] using advantage_replicate_dhShiftRerandomizeBlock_le
      F.toPrimeOrderGroupFamily κ m d (α • F.generator d) (β • F.generator d)
      (γ • F.generator d) fun blocks => ProbComp.eval (D κ d blocks)
  have h2 : Game.advantage midRandom exactRandom ≤
      (∑' d, (gen κ).eval d * (F.order d : ℝ≥0∞)⁻¹).toNNReal := by
    dsimp only [midRandom, exactRandom]
    refine F.toPrimeOrderGroupFamily.advantage_bind_le_expected_inv_order
      (gen κ).eval _ _ fun d => ?_
    simp only [PrimeOrderGroupFamily.ddhRandomTupleLaw, pmf_norm, PMF.bind_bind, PMF.pure_bind]
    rw [← PMF.bind_const (Probability.PMF.uniformOfFintype (ZMod (F.order d)))
      ((Probability.PMF.iid (dhRandomTripleLaw F d) m).bind (evalF d))]
    peel_binds α
    rw [← PMF.bind_const (Probability.PMF.uniformOfFintype (ZMod (F.order d)))
      ((Probability.PMF.iid (dhRandomTripleLaw F d) m).bind (evalF d))]
    peel_binds β
    simpa only [ZMod.card] using Game.advantage_bind_uniformOfFintype_of_ne_le (α * β)
      (fun γ => (Probability.PMF.iid (dhShiftRerandomizeBlockLaw F.toPrimeOrderGroupFamily d
        (α • F.generator d) (β • F.generator d) (γ • F.generator d)) m).bind fun blocks =>
        ProbComp.eval (D κ d (List.ofFn blocks)))
      ((Probability.PMF.iid (dhRandomTripleLaw F d) m).bind (evalF d))
      fun γ hγ => by
        have hmap := dhTripleOfBlock_shiftRerandomize_random F d hγ
        simp_rw [hblock, ← hmap, Probability.PMF.iid_map, PMF.bind_map]; rfl
  have h3 : Game.advantage exactRandom
      ((gen κ).eval.bind fun d =>
        (Probability.PMF.iid (dhRandomTriple F κ d).eval m).bind (evalF d)) ≤ 2 * m / 2 ^ κ := by
    rw [Game.advantage_comm]
    exact Game.advantage_bind_le_nnreal (gen κ).eval _ _ fun d =>
      advantage_iid_randomTriple_le F κ d m (evalF d)
  have h12 := (Game.advantage_triangle _ midRandom exactRandom).trans (add_le_add h1 h2)
  refine ((Game.advantage_triangle _ exactRandom _).trans (add_le_add h12 h3)).trans_eq
    (NNReal.eq ?_)
  push_cast; ring

/-- Concrete tight factor-`1` DDH reduction bound for any `Q κ`-query-bounded execution program
`prog κ` against the `parFinLazy` `dhRealTriple` and `dhRandomTriple` worlds. -/
theorem advantage_dhMulti_prog_le_of_queryBounded (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) {SID : Type} [DecidableEq SID] (Q : ℕ → ℕ)
    (prog : ℕ → ProbOracleComp (execSpec 2 (SubSessionInput SID KeGroupInput)
      (F.Desc ⊕ List Bool) (DhMultiRealQ SID) (DhMultiRealR F)) Bool)
    (κ : ℕ) (hQ : ProbOracleComp.IsQueryBounded (prog κ) (Q κ)) :
    Game.advantage
        ((gen κ).eval.bind fun d =>
          ((SSP.parFinLazy fun _ : SID => dhUnitResource (dhRealTriple F κ d)).run
            ((dhMultiTupleOracle F SID d).link (prog κ))).eval)
        ((gen κ).eval.bind fun d =>
          ((SSP.parFinLazy fun _ : SID => dhUnitResource (dhRandomTriple F κ d)).run
            ((dhMultiTupleOracle F SID d).link (prog κ))).eval) ≤
      Game.advantage
        (F.toPrimeOrderGroupFamily.ddhRealGame (fun n => (gen n).eval)
          (dhMultiToDDHDistinguisher F.toPrimeOrderGroupFamily (fun n => Q n + 1)
            (dhMultiMultiDDHDistinguisherProg F SID Q prog)) κ)
        (F.toPrimeOrderGroupFamily.ddhRandomGame (fun n => (gen n).eval)
          (dhMultiToDDHDistinguisher F.toPrimeOrderGroupFamily (fun n => Q n + 1)
            (dhMultiMultiDDHDistinguisherProg F SID Q prog)) κ) +
        (∑' d, (gen κ).eval d * (F.order d : ℝ≥0∞)⁻¹).toNNReal +
        (10 * (Q κ + 1) : ℝ≥0) / 2 ^ κ := by
  let D := dhMultiMultiDDHDistinguisherProg F SID Q prog
  let evalF (d : F.Desc) (f : Fin (Q κ + 1) → DhTriple F) : Game :=
    (OracleComp.interpret (OracleComp.sumHandler ProbComp.unifFin fun q => pure (f q.1))
      ((SSP.allocMachine SID (Q κ) (fun _ : Unit => DhTriple F)).link
        ((dhMultiTupleOracle F SID d).link (prog κ)))).eval
  have sideEq (draw : F.Desc → ProbComp (DhTriple F)) (d : F.Desc) :
      ((SSP.parFinLazy fun _ : SID => dhUnitResource (draw d)).run
        ((dhMultiTupleOracle F SID d).link (prog κ))).eval =
      (Probability.PMF.iid (draw d).eval (Q κ + 1)).bind (evalF d) := by
    rw [SSP.eval_run_parFinLazy_eq_parFin_alloc_of_costBounded _ _
      (isQueryBounded_link_dhMultiMappedOracle F SID id d hQ)]
    exact eval_run_parFin_unitResource _
  have blockEq (d : F.Desc)
      (blocks : Fin (Q κ + 1) → F.Carrier d × List (F.Carrier d × F.Carrier d)) :
      ProbComp.eval (D κ d (List.ofFn blocks)) =
        evalF d (fun j => dhTripleOfBlock F d (blocks j)) := by
    dsimp only [D, dhMultiMultiDDHDistinguisherProg, evalF]
    have hch := answerMultiTriples_dhMultiChallenge_eq F Q κ d
      (fun j => dhTripleOfBlock F d (blocks j)) (prog κ) [] []
    have hl : List.map (dhTripleOfBlock F d) (List.ofFn blocks) =
        List.ofFn (fun j => dhTripleOfBlock F d (blocks j)) := by
      simp [List.map_ofFn, Function.comp_def]
    change (answerMultiTriples (Prod.fst <$> (dhMultiChallenge F SID Q κ ∅).runFrom (prog κ)
      ([], [])) { desc := d, triples := List.map (dhTripleOfBlock F d) (List.ofFn blocks) }).eval =
      _
    rw [hl, hch]; rfl
  have hrealHop := advantage_dhMulti_realHop_le F gen κ (Q κ + 1) D evalF blockEq
  have hidealHop := advantage_dhMulti_randomHop_le F gen κ (Q κ + 1) D evalF blockEq
  dsimp only [PrimeOrderGroupFamily.ddhRealGame, PrimeOrderGroupFamily.ddhRandomGame]
    at hrealHop hidealHop ⊢
  let gReal : Game := (gen κ).eval.bind fun d =>
    (Probability.PMF.iid (dhRealTriple F κ d).eval (Q κ + 1)).bind (evalF d)
  let gDDHReal : Game := Game.withSetup (gen κ).eval fun d =>
    ddhRealExperiment (F.order d) (F.generator d)
      (dhMultiToDDHDistinguisher F.toPrimeOrderGroupFamily (fun n => Q n + 1) D κ d)
  let gDDHRand : Game := Game.withSetup (gen κ).eval fun d =>
    ddhRandomExperiment (F.order d) (F.generator d)
      (dhMultiToDDHDistinguisher F.toPrimeOrderGroupFamily (fun n => Q n + 1) D κ d)
  let gIdeal : Game := (gen κ).eval.bind fun d =>
    (Probability.PMF.iid (dhRandomTriple F κ d).eval (Q κ + 1)).bind (evalF d)
  have h1 : gReal.advantage gDDHRand ≤
      (5 * ↑(Q κ + 1) / 2 ^ κ : NNReal) + gDDHReal.advantage gDDHRand :=
    (Game.advantage_triangle gReal gDDHReal gDDHRand).trans (add_le_add hrealHop le_rfl)
  have h2 : gReal.advantage gIdeal ≤
      gReal.advantage gDDHRand + gDDHRand.advantage gIdeal :=
    Game.advantage_triangle gReal gDDHRand gIdeal
  simp_rw [sideEq (dhRealTriple F κ), sideEq (dhRandomTriple F κ)]
  refine (h2.trans (add_le_add h1 hidealHop)).trans_eq (NNReal.eq ?_)
  push_cast; ring

/-- **Tight single-DDH concrete reduction for all-honest multi-session UC DHKE** (#11047, #8377,
#6043, #5293): for any `Q κ`-query-bounded absorbed execution `absorbAdversary ∅ A Z κ aux`, the
all-honest (`C = ∅`) distinguishing advantage between `dhMultiReal F gen SID` with `A` and
`(fkeGroupMulti F gen SID).toProtocol` with `compSim (dhMultiSim F SID) A` is bounded by **1** ×
the DDH advantage of `dhMultiDistinguisherOfQueryBounded F SID Q A Z aux` plus the expected
inverse group order and `10 * (Q κ + 1) / 2 ^ κ`. -/
theorem advantage_dhMulti_le_of_queryBounded (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) {SID : Type} [DecidableEq SID] (Q : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiNetQ SID) (DhNetR F) AdvQ AdvR)
    (Z : Environment 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool) AdvQ AdvR)
    (κ : ℕ) (aux : List Bool)
    (hQ : ProbOracleComp.IsQueryBounded (absorbAdversary ∅ A Z κ aux) (Q κ)) :
    advantage (dhMultiReal F gen SID) (fkeGroupMulti F gen SID).toProtocol
        A (compSim (dhMultiSim F SID) A) ∅ Z κ aux ≤
      Game.advantage
        (F.toPrimeOrderGroupFamily.ddhRealGame (fun n => (gen n).eval)
          (dhMultiDistinguisherOfQueryBounded F SID Q A Z aux) κ)
        (F.toPrimeOrderGroupFamily.ddhRandomGame (fun n => (gen n).eval)
          (dhMultiDistinguisherOfQueryBounded F SID Q A Z aux) κ) +
        (∑' d, (gen κ).eval d * (F.order d : ℝ≥0∞)⁻¹).toNNReal +
        (10 * (Q κ + 1) : ℝ≥0) / 2 ^ κ := by
  unfold advantage
  rw [eval_exec_dhMultiReal_empty, eval_exec_dhMultiIdeal_empty]
  exact advantage_dhMulti_prog_le_of_queryBounded F gen Q
    (fun n => absorbAdversary ∅ A Z n aux) κ hQ

end Cslib.Crypto.Protocols.UC
