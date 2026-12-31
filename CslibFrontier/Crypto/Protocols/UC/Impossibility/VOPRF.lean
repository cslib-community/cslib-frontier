/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.Impossibility.VOPRF.Model
public import CslibFrontier.Crypto.Protocols.UC.Impossibility.VOPRF.Potential
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Tactic.SuppCases
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Plain-Model Impossibility of UC Verifiable OPRF (`fvoprf`)

This module proves concrete quantitative trade-offs and asymptotic impossibility results showing
that no plain-model two-party VOPRF protocol `PlainVOPRFProtocol` (without random oracle, CRS,
or trusted setup) can UC-realize the ideal verifiable OPRF functionality `fvoprf`
(`CslibFrontier/Crypto/Protocols/UC/Functionality/VOPRF.lean`) whenever `outBits kappa >= 1`.

This is an original library formalization tailored to `fvoprf` in `cslib-frontier`'s call-bounded,
pull-based, static-corruption UC port model (no external theorem claimed).

## Core argument

Fix `C = {0}` (statically corrupted server, honest client) and a nonempty list `inputs` of distinct
inputs (`inputs.Nodup`, `0 < inputs.length`). In
`CslibFrontier/Crypto/Protocols/UC/Impossibility/VOPRF/Model.lean`, `corruptServerEnv P inputs`
samples `(p, sk, pk)` and target digests `y_i <- P.serverDirect kappa sk x_i`, publishes `(p, pk)`,
runs honest-server rounds against honest client `1`, and checks agreement with every `y_i`.
* In the real world with `dummyAdversary`, success probability equals `P.multiAcceptProb`.
* In the ideal world with any `tS`-call-bounded simulator `S0`, `fvoprf_key_commitment_invariant`
  and pending-slot discipline force a single write-once key `pk*` matching all targets in
  `s'.table`. The table-potential martingale in
  `CslibFrontier/Crypto/Protocols/UC/Impossibility/VOPRF/Potential.lean` upper-bounds that event by
  `((1 + 2 * inputs.length * (P.extraRounds + 1)) * tS) * (2 ^ outBits kappa)^(-inputs.length)`.

## Model boundaries

* `PlainVOPRFProtocol` models bilateral, synchronous fixed-round (`extraRounds + 1 >= 1`)
  two-party protocols with explicit `publishPK` delivery, direct server evaluation `serverDirect`,
  and static corruptions without ROM, CRS, or trusted setup.
* Budgets count oracle and private random-sample calls (`OracleComp.IsQueryBounded`), not
  Turing-machine runtime; the ideal upper bound holds even for simulators with unbounded local
  computation (able to invert `pk` to `sk`).
* The impossibility relies on unprogrammability of `fvoprf`'s `T(some pk*, x)` table against a
  corrupted server (`C = {0}`): it explains why `UCVOPRF` requires a programmable random oracle,
  and does not rule out standalone plain-model OPRFs/VOPRFs or weaker functionalities where the
  adversary may choose corrupted-key evaluation outputs.
* Only static corruption (`C = {0}`) and pull-based UC (`UC.exec`) are treated here; ITM UC and
  adaptive corruptions are out of scope.

## Main results

* `Cslib.Crypto.Protocols.UC.VOPRF.succProbability_exec_fvoprf_corruptServerEnv_le`: ideal-world
  martingale upper bound against `fvoprf`.
* `Cslib.Crypto.Protocols.UC.VOPRF.multiAcceptProb_le_ideal_add_advantage`,
  `Cslib.Crypto.Protocols.UC.VOPRF.multiAcceptProb_le_of_indistinguishableWithin`: trade-offs.
* `Cslib.Crypto.Protocols.UC.VOPRF.not_indistinguishableWithin_fvoprf`,
  `Cslib.Crypto.Protocols.UC.VOPRF.not_emulatesDummyWithin_fvoprf`,
  `Cslib.Crypto.Protocols.UC.VOPRF.not_realizesWithin_fvoprf`,
  `Cslib.Crypto.Protocols.UC.VOPRF.not_realizes_fvoprf`,
  `Cslib.Crypto.Protocols.UC.VOPRF.not_realizes_fvoprf_of_single_input`,
  `Cslib.Crypto.Protocols.UC.VOPRF.not_realizes_fvoprf_of_perfectlyComplete`: concrete and
  asymptotic plain-model impossibilities.
-/

public section

namespace Cslib.Crypto.Protocols.UC.VOPRF

open Polynomial
open Cslib.Crypto.Protocols.UC
open scoped NNReal

/-! ### Ideal-world target matching and martingale upper bound -/

private theorem evalTable_lookup_mono {Param Key : Type} [DecidableEq Key]
    (outBits : ℕ → ℕ) (key : Option Key × List Bool) (s : VOPRFState Param Key)
    {y : ℕ} {s' : VOPRFState Param Key}
    (hm : (y, s') ∈ (evalTable outBits key s).eval.support) :
    s'.table.lookup key = some y ∧
      ∀ k v, s.table.lookup k = some v → s'.table.lookup k = some v := by
  rcases evalRandomOracleOn_mem_support _ _ _ _ key s rfl hm with ⟨hlk, rfl⟩ | ⟨hlk, rfl⟩
  · exact ⟨hlk, fun _ _ h => h⟩
  · refine ⟨by simp, fun k v hv => ?_⟩
    have hne : k ≠ key := fun h => by rw [h, hlk] at hv; cases hv
    simp [List.lookup_cons, beq_false_of_ne hne, hv]

private theorem routed_execMachine_adv_inv {Param Key : Type} [DecidableEq Key]
    (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    {AdvQ AdvR : Type} (S : ExecAdversary 2 VOPRFInput (VOPRFOutput Param Key)
      (VOPRFBackQ Key) (VOPRFBackR Param Key) AdvQ AdvR)
    (κ : ℕ) (P : VOPRFState Param Key → Prop)
    (hIn0 : ∀ inp s {out s'}, P s → (out, s') ∈ (fvoprfOnInput outBits 0 inp s).eval.support → P s')
    (hBk : ∀ qb s {out s'}, P s → (out, s') ∈ (fvoprfOnBackdoor outBits qb s).eval.support → P s')
    (qa : AdvQ) (tA : (S κ {0}).State) (tF : VOPRFState Param Key)
    {z : AdvR × ((S κ {0}).State × VOPRFState Param Key)} (ht : P tF)
    (hz : z ∈ (Machine.closeEval ((execMachine (fvoprf gen outBits).toProtocol S κ {0}).runFrom
        (queryAdv qa) (tA, tF))).support) : P z.2.2 := by
  let M := corruptRouter ({0} : Finset (Fin 2))
    ((fvoprf (Key := Key) gen outBits).toProtocol κ ({0} : Finset (Fin 2)))
  have hnet : ∀ {β} (p : ProbOracleComp (netSpec (RoutedNetQ 2 VOPRFInput (VOPRFBackQ Key))
        (RoutedNetR (VOPRFOutput Param Key) (VOPRFBackR Param Key))) β)
      (s1 : VOPRFState Param Key) (y1 : β × VOPRFState Param Key),
      P s1 → y1 ∈ (Machine.closeEval (M.runFrom (liftNet p) s1)).support → P y1.2 := by
    intro β p
    induction p with
    | pure a =>
      intro s1 y1 h1 hy1; let st1 : M.State := s1; let y1' : β × M.State := y1
      have hpure : y1' ∈ (Machine.closeEval (M.runFrom (pure a) st1)).support := hy1
      rw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.support_pure,
        Set.mem_singleton_iff] at hpure
      exact (Prod.mk.inj hpure).2 ▸ h1
    | liftBind qn kn ih =>
      intro s1 y1 h1 hy1; let st1 : M.State := s1
      let sp := protocolSpec 2 VOPRFInput (VOPRFOutput Param Key)
        (RoutedNetQ 2 VOPRFInput (VOPRFBackQ Key))
        (RoutedNetR (VOPRFOutput Param Key) (VOPRFBackR Param Key))
      rcases qn with kU | qn
      · have hlift : liftNet (PFunctor.FreeM.liftBind (Sum.inl kU) kn) =
            (OracleComp.query (spec := probOracleSpec sp) (.inl kU)) >>=
              fun r => liftNet (kn r) := by
          simp only [liftNet, Machine.liftRightProgram]; rfl
        let y1' : β × M.State := y1
        have hy' : y1' ∈ (Machine.closeEval (M.runFrom
            ((OracleComp.query (spec := probOracleSpec sp) (.inl kU)) >>=
              fun r => liftNet (kn r)) st1)).support := hlift ▸ hy1
        rw [Machine.runFrom_bind, Machine.runFrom_query_inl, Machine.closeEval_bind,
          Machine.closeEval_map, Machine.closeEval_sample, PMF.bind_map,
          PMF.mem_support_bind_iff] at hy'
        obtain ⟨r, _, hr⟩ := hy'
        exact ih r s1 y1 h1 hr
      · have hlift : liftNet (PFunctor.FreeM.liftBind (Sum.inr qn) kn) =
            (OracleComp.query (spec := probOracleSpec sp) (.inr (.inr qn))) >>=
              fun r => liftNet (kn r) := by
          simp only [liftNet, Machine.liftRightProgram]; rfl
        let y1' : β × M.State := y1
        have hy' : y1' ∈ (Machine.closeEval (M.runFrom
            ((OracleComp.query (spec := probOracleSpec sp) (.inr (.inr qn))) >>=
              fun r => liftNet (kn r)) st1)).support := hlift ▸ hy1
        rw [Machine.runFrom_bind, Machine.closeEval_bind, PMF.mem_support_bind_iff] at hy'
        obtain ⟨⟨r, s2⟩, hs2, hr⟩ := hy'
        refine ih r s2 y1 ?_ hr
        rcases qn with ⟨i0, x0⟩ | q0b
        · have h := closeEval_ideal_queryNet_inl (fvoprf (Key := Key) gen outBits) κ {0} i0 x0 s1
          have hs2' : (r, s2) ∈ (if i0 ∈ ({0} : Finset (Fin 2)) then
              (fvoprfOnInput outBits i0 x0 s1).eval.map fun (r0, t) => (.inl r0, t)
            else PMF.pure (.inl none, s1)).support :=
            (PMF.mem_support_iff _ _).mpr fun h0 =>
              (PMF.mem_support_iff _ _).mp hs2
                ((congrFun (congrArg DFunLike.coe h) (r, s2)).trans h0)
          split_ifs at hs2' with hi0
          · simp only [PMF.support_map] at hs2'
            obtain ⟨⟨_, _⟩, hm0, heq⟩ := hs2'
            have := Finset.mem_singleton.mp hi0
            subst this
            exact (Prod.mk.inj heq).2 ▸ hIn0 x0 s1 h1 hm0
          · simp only [PMF.support_pure] at hs2'
            exact (Prod.mk.inj hs2').2 ▸ h1
        · have h := closeEval_ideal_queryNet_inr (fvoprf (Key := Key) gen outBits) κ {0} q0b s1
          have hs2' : (r, s2) ∈
              ((fvoprfOnBackdoor outBits q0b s1).eval.map fun (r0, t) => (.inr r0, t)).support :=
            (PMF.mem_support_iff _ _).mpr fun h0 =>
              (PMF.mem_support_iff _ _).mp hs2
                ((congrFun (congrArg DFunLike.coe h) (r, s2)).trans h0)
          simp only [PMF.support_map, Set.mem_image] at hs2'
          obtain ⟨⟨_, _⟩, hm0, heq⟩ := hs2'
          exact (Prod.mk.inj heq).2 ▸ hBk q0b s1 h1 hm0
  let E := execMachine (fvoprf (Key := Key) gen outBits).toProtocol S κ ({0} : Finset (Fin 2))
  let st : E.State := (tA, tF)
  have hz' : z ∈ (Machine.closeEval (E.runFrom (queryAdv qa) st)).support := hz
  rw [queryAdv, Machine.runFrom_query, execMachine_handle_inr,
    Machine.closeEval_map, PMF.support_map] at hz'
  obtain ⟨⟨⟨rA, sA'⟩, sF'⟩, hrun, rfl⟩ := hz'
  exact hnet _ tF ((rA, sA'), sF') ht hrun

private theorem fvoprf_eval_inv_base {Param Key : Type} [DecidableEq Key]
    (outBits : ℕ → ℕ) (sF0 : VOPRFState Param Key) (inp : VOPRFInput) (t : VOPRFState Param Key)
    {out : Option (VOPRFOutput Param Key)} {t' : VOPRFState Param Key}
    (ht : t.serverCorrupt = true ∧ t.clientCorrupt = false ∧ t.KeyCommitmentInv ∧
      (∀ pk, sF0.committedKey = some pk → t.committedKey = some pk) ∧
      (∀ k v, sF0.table.lookup k = some v → t.table.lookup k = some v))
    (hin : (out, t') ∈ (fvoprfOnInput outBits 0 inp t).eval.support) :
    t'.serverCorrupt = true ∧ t'.clientCorrupt = false ∧ t'.KeyCommitmentInv ∧
      (∀ pk, sF0.committedKey = some pk → t'.committedKey = some pk) ∧
      (∀ k v, sF0.table.lookup k = some v → t'.table.lookup k = some v) := by
  rcases ht with ⟨hsc, hcc, hkc, hpkM, htabM⟩
  cases inp <;> simp only [fvoprfOnInput, ↓reduceIte] at hin <;>
    try (supp_cases hin; exact ⟨hsc, hcc, hkc, hpkM, htabM⟩)
  supp_cases hin with ⟨⟨_, t1⟩, hmem, -, rfl⟩
  have ⟨_, hmono⟩ := evalTable_lookup_mono outBits (none, _) t hmem
  obtain ⟨table', rfl⟩ := evalTable_mem_support outBits (none, _) t hmem
  exact ⟨hsc, hcc, fun d hd => let ⟨pk, hpk, hlu⟩ := hkc d hd; ⟨pk, hpk, hmono _ _ hlu⟩,
    hpkM, fun k v hv => hmono k v (htabM k v hv)⟩

private theorem fvoprf_round_inv_zero {Param Key : Type} [DecidableEq Key]
    (outBits : ℕ → ℕ) (sF0 : VOPRFState Param Key) (x : List Bool)
    (inp : VOPRFInput) (t : VOPRFState Param Key)
    {out : Option (VOPRFOutput Param Key)} {t' : VOPRFState Param Key}
    (ht : (t.serverCorrupt = true ∧ t.clientCorrupt = false ∧ t.KeyCommitmentInv ∧
        (∀ pk, sF0.committedKey = some pk → t.committedKey = some pk) ∧
        (∀ k v, sF0.table.lookup k = some v → t.table.lookup k = some v)) ∧
      ((t.pending = some x ∧ t.ready = none) ∨
        (t.pending = none ∧ ∀ d, t.ready = some d → d.input = x)))
    (hin : (out, t') ∈ (fvoprfOnInput outBits 0 inp t).eval.support) :
    (t'.serverCorrupt = true ∧ t'.clientCorrupt = false ∧ t'.KeyCommitmentInv ∧
        (∀ pk, sF0.committedKey = some pk → t'.committedKey = some pk) ∧
        (∀ k v, sF0.table.lookup k = some v → t'.table.lookup k = some v)) ∧
      ((t'.pending = some x ∧ t'.ready = none) ∨
        (t'.pending = none ∧ ∀ d, t'.ready = some d → d.input = x)) := by
  refine ⟨fvoprf_eval_inv_base outBits sF0 inp t ht.1 hin, ?_⟩
  cases inp <;> simp only [fvoprfOnInput, ↓reduceIte] at hin <;> try (supp_cases hin; exact ht.2)
  supp_cases hin with ⟨⟨_, t1⟩, hmem, -, rfl⟩
  obtain ⟨table', rfl⟩ := evalTable_mem_support outBits (none, _) t hmem
  exact ht.2

private theorem fvoprf_round_inv_backdoor {Param Key : Type} [DecidableEq Key]
    (outBits : ℕ → ℕ) (sF0 : VOPRFState Param Key) (x : List Bool)
    (qb : VOPRFBackQ Key) (t : VOPRFState Param Key)
    {out : VOPRFBackR Param Key} {t' : VOPRFState Param Key}
    (ht : (t.serverCorrupt = true ∧ t.clientCorrupt = false ∧ t.KeyCommitmentInv ∧
        (∀ pk, sF0.committedKey = some pk → t.committedKey = some pk) ∧
        (∀ k v, sF0.table.lookup k = some v → t.table.lookup k = some v)) ∧
      ((t.pending = some x ∧ t.ready = none) ∨
        (t.pending = none ∧ ∀ d, t.ready = some d → d.input = x)))
    (hb : (out, t') ∈ (fvoprfOnBackdoor outBits qb t).eval.support) :
    (t'.serverCorrupt = true ∧ t'.clientCorrupt = false ∧ t'.KeyCommitmentInv ∧
        (∀ pk, sF0.committedKey = some pk → t'.committedKey = some pk) ∧
        (∀ k v, sF0.table.lookup k = some v → t'.table.lookup k = some v)) ∧
      ((t'.pending = some x ∧ t'.ready = none) ∨
        (t'.pending = none ∧ ∀ d, t'.ready = some d → d.input = x)) := by
  rcases ht with ⟨⟨hsc, hcc, hkc, hpkM, htabM⟩, hpr⟩
  cases qb <;> dsimp only [fvoprfOnBackdoor] at hb
  · supp_cases hb; exact ⟨⟨hsc, hcc, hkc, hpkM, htabM⟩, hpr⟩
  · split_ifs at hb with hn <;> supp_cases hb
    · have hnone := Option.isNone_iff_eq_none.mp hn
      refine ⟨⟨hsc, hcc, ?_, ?_, htabM⟩, hpr⟩
      · intro d hd
        have h := hnone.symm.trans (hkc d hd).choose_spec.1
        cases h
      · intro pk0 h0
        have h := hnone.symm.trans (hpkM pk0 h0)
        cases h
    · exact ⟨⟨hsc, hcc, hkc, hpkM, htabM⟩, hpr⟩
  · cases hp : t.pending with
    | none =>
      simp only [hp] at hb; supp_cases hb; exact ⟨⟨hsc, hcc, hkc, hpkM, htabM⟩, hpr⟩
    | some inp =>
      cases hpk : t.committedKey with
      | none =>
        simp only [hp, hpk] at hb; supp_cases hb; exact ⟨⟨hsc, hcc, hkc, hpkM, htabM⟩, hpr⟩
      | some pk =>
        simp only [hp, hpk, hsc, ↓reduceIte] at hb
        supp_cases hb with ⟨⟨_, t1⟩, hmem, -, rfl⟩
        have ⟨hlu, hmono⟩ := evalTable_lookup_mono outBits (some pk, inp)
          { t with committedKey := some pk, serverCorrupt := true, pending := none } hmem
        obtain ⟨table', rfl⟩ := evalTable_mem_support outBits (some pk, inp)
          { t with committedKey := some pk, serverCorrupt := true, pending := none } hmem
        refine ⟨⟨rfl, hcc, fun d hd => Option.some.inj hd ▸ ⟨pk, rfl, by simpa using hlu⟩,
          fun pk0 h0 => hpk.symm.trans (hpkM pk0 h0), fun k v hv => hmono k v (htabM k v hv)⟩, ?_⟩
        rcases hpr with ⟨hpx, _⟩ | ⟨hnone, _⟩
        · exact Or.inr ⟨rfl, fun d hd => by
            cases Option.some.inj hd
            exact Option.some.inj (hp.symm.trans hpx)⟩
        · cases hnone.symm.trans hp
  · simp only [hsc, ↓reduceIte] at hb
    supp_cases hb with ⟨⟨_, t1⟩, hmem, -, rfl⟩
    have ⟨_, hmono⟩ := evalTable_lookup_mono outBits (some _, _) t hmem
    obtain ⟨table', rfl⟩ := evalTable_mem_support outBits (some _, _) t hmem
    exact ⟨⟨hsc, hcc, fun d hd => let ⟨pk, hpk, hlu⟩ := hkc d hd; ⟨pk, hpk, hmono _ _ hlu⟩,
      hpkM, fun k v hv => hmono k v (htabM k v hv)⟩, hpr⟩

private theorem fvoprf_roundLoop_step_inv {Param Key Sk MsgC MsgS : Type}
    [DecidableEq Key] (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    (P : PlainVOPRFProtocol Param Key Sk MsgC MsgS)
    (S : ExecAdversary 2 VOPRFInput (VOPRFOutput Param Key) (VOPRFBackQ Key) (VOPRFBackR Param Key)
      (RoutedNetQ 2 VOPRFInput (PlainVOPRFNetQ Param Key MsgC MsgS))
      (RoutedNetR (VOPRFOutput Param Key) (PlainVOPRFNetR Param Key MsgC MsgS)))
    (κ : ℕ) (sk : Sk) (x : List Bool) (sF0 : VOPRFState Param Key) :
    ∀ (rem : ℕ) (ss : P.ServerState) (sA : (S κ {0}).State) (sF : VOPRFState Param Key)
      (ok : Bool) (sA' : (S κ {0}).State) (sF' : VOPRFState Param Key),
      ((sF.serverCorrupt = true ∧ sF.clientCorrupt = false ∧ sF.KeyCommitmentInv ∧
          (∀ pk, sF0.committedKey = some pk → sF.committedKey = some pk) ∧
          (∀ k v, sF0.table.lookup k = some v → sF.table.lookup k = some v)) ∧
        ((sF.pending = some x ∧ sF.ready = none) ∨
          (sF.pending = none ∧ ∀ d, sF.ready = some d → d.input = x))) →
      (ok, (sA', sF')) ∈ (Machine.closeEval
          ((execMachine (fvoprf gen outBits).toProtocol S κ {0}).runFrom
            (corruptServerRoundLoop P κ sk rem ss) (sA, sF))).support →
      (sF'.serverCorrupt = true ∧ sF'.clientCorrupt = false ∧ sF'.KeyCommitmentInv ∧
          (∀ pk, sF0.committedKey = some pk → sF'.committedKey = some pk) ∧
          (∀ k v, sF0.table.lookup k = some v → sF'.table.lookup k = some v)) ∧
        ((sF'.pending = some x ∧ sF'.ready = none) ∨
          (sF'.pending = none ∧ ∀ d, sF'.ready = some d → d.input = x))
  | 0, _, sA, sF, ok, sA', sF', ht, hm => by
    let E := execMachine (fvoprf gen outBits).toProtocol S κ ({0} : Finset (Fin 2))
    let st : E.State := (sA, sF); let out : Bool × E.State := (ok, (sA', sF'))
    have hm' : out ∈ (Machine.closeEval (E.runFrom (pure true) st)).support := hm
    rw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.support_pure,
      Set.mem_singleton_iff] at hm'
    have hst : (sA', sF') = (sA, sF) := (Prod.mk.inj hm').2; exact (Prod.mk.inj hst).2 ▸ ht
  | rem + 1, ss, sA, sF, ok, sA', sF', ht, hm => by
    let E := execMachine (fvoprf gen outBits).toProtocol S κ ({0} : Finset (Fin 2))
    let st : E.State := (sA, sF); let out : Bool × E.State := (ok, (sA', sF'))
    let Pinv : VOPRFState Param Key → Prop := fun t =>
      (t.serverCorrupt = true ∧ t.clientCorrupt = false ∧ t.KeyCommitmentInv ∧
        (∀ pk, sF0.committedKey = some pk → t.committedKey = some pk) ∧
        (∀ k v, sF0.table.lookup k = some v → t.table.lookup k = some v)) ∧
      ((t.pending = some x ∧ t.ready = none) ∨
        (t.pending = none ∧ ∀ d, t.ready = some d → d.input = x))
    have hadv : ∀ (qa : RoutedNetQ 2 VOPRFInput (PlainVOPRFNetQ Param Key MsgC MsgS))
        (tA : (S κ {0}).State) (tF : VOPRFState Param Key)
        {z : RoutedNetR (VOPRFOutput Param Key) (PlainVOPRFNetR Param Key MsgC MsgS) ×
          ((S κ {0}).State × VOPRFState Param Key)}, Pinv tF →
        z ∈ (Machine.closeEval (E.runFrom (queryAdv qa) (tA, tF))).support → Pinv z.2.2 :=
      fun qa tA tF {_} hq hz =>
        routed_execMachine_adv_inv gen outBits S κ Pinv
          (fun inp t _ _ => fvoprf_round_inv_zero outBits sF0 x inp t)
          (fun qb t _ _ => fvoprf_round_inv_backdoor outBits sF0 x qb t) qa tA tF hq hz
    have hm' : out ∈ (Machine.closeEval
        (E.runFrom (corruptServerRoundLoop P κ sk (rem + 1) ss) st)).support := hm
    dsimp only [corruptServerRoundLoop] at hm'
    rw [Machine.runFrom_bind, Machine.closeEval_bind] at hm'
    simp only [PMF.support_bind, Set.mem_iUnion] at hm'
    obtain ⟨⟨rMsg, ⟨sA1, sF1⟩⟩, h1, hrest⟩ := hm'
    have hq1 := hadv _ sA sF ht h1
    cases rMsg with
    | inl _ =>
      rw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.support_pure,
        Set.mem_singleton_iff] at hrest
      have hst : (sA', sF') = (sA1, sF1) := (Prod.mk.inj hrest).2; exact (Prod.mk.inj hst).2 ▸ hq1
    | inr r =>
      cases r with
      | clientMsg opt =>
        cases opt with
        | none =>
          rw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.support_pure,
            Set.mem_singleton_iff] at hrest
          have hst : (sA', sF') = (sA1, sF1) := (Prod.mk.inj hrest).2
          exact (Prod.mk.inj hst).2 ▸ hq1
        | some _ =>
          rw [Machine.runFrom_bind, Machine.closeEval_bind, Machine.runFrom_sample,
            Machine.closeEval_map, Machine.closeEval_sample, PMF.bind_map] at hrest
          simp only [PMF.support_bind, Set.mem_iUnion, Function.comp_def] at hrest
          obtain ⟨⟨_, ss'⟩, _, hrest2⟩ := hrest
          let st2 : E.State := (sA1, sF1)
          change out ∈ (Machine.closeEval (E.runFrom _ st2)).support at hrest2
          rw [Machine.runFrom_bind, Machine.closeEval_bind] at hrest2
          simp only [PMF.support_bind, Set.mem_iUnion] at hrest2
          obtain ⟨⟨_, ⟨sA2, sF2⟩⟩, h3, h4⟩ := hrest2
          exact fvoprf_roundLoop_step_inv gen outBits P S κ sk x sF0 rem ss' sA2 sF2 ok sA' sF'
            (hadv _ sA1 sF1 hq1 h3) h4
      | _ =>
        rw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.support_pure,
          Set.mem_singleton_iff] at hrest
        have hst : (sA', sF') = (sA1, sF1) := (Prod.mk.inj hrest).2
        exact (Prod.mk.inj hst).2 ▸ hq1

private theorem closeEval_exec_fvoprf_party1 {Param Key : Type} [DecidableEq Key]
    (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    {AdvQ AdvR : Type} (S : ExecAdversary 2 VOPRFInput (VOPRFOutput Param Key)
      (VOPRFBackQ Key) (VOPRFBackR Param Key) AdvQ AdvR)
    (κ : ℕ) (inp : VOPRFInput) (tA : (S κ {0}).State) (tF : VOPRFState Param Key) :
    Machine.closeEval ((execMachine (fvoprf gen outBits).toProtocol S κ {0}).runFrom
        (queryParty 1 inp) (tA, tF)) =
      (fvoprfOnInput outBits 1 inp tF).eval.map fun (r, tF') => (r, (tA, tF')) := by
  let E := execMachine (fvoprf (Key := Key) gen outBits).toProtocol S κ ({0} : Finset (Fin 2))
  let st : E.State := (tA, tF)
  have h1 : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by decide
  change Machine.closeEval (E.runFrom (queryParty 1 inp) st) = _
  rw [queryParty, Machine.runFrom_query, execMachine_handle_inl_of_notMem _ _ _ _ h1 inp st]
  change Machine.closeEval
    ((fun p => (p.1, (tA, p.2))) <$> ProbOracleComp.sample (fvoprfOnInput outBits 1 inp tF)) = _
  rw [Machine.closeEval_map, Machine.closeEval_sample]; rfl

private theorem fvoprf_evalLoop_preserves_and_matches {Param Key Sk MsgC MsgS : Type}
    [DecidableEq Key] (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    (P : PlainVOPRFProtocol Param Key Sk MsgC MsgS)
    (S : ExecAdversary 2 VOPRFInput (VOPRFOutput Param Key) (VOPRFBackQ Key) (VOPRFBackR Param Key)
      (RoutedNetQ 2 VOPRFInput (PlainVOPRFNetQ Param Key MsgC MsgS))
      (RoutedNetR (VOPRFOutput Param Key) (PlainVOPRFNetR Param Key MsgC MsgS)))
    (κ : ℕ) (sk : Sk) :
    ∀ (targets : List (List Bool × ℕ)) (sA : (S κ {0}).State) (sF : VOPRFState Param Key)
      (sA' : (S κ {0}).State) (sF' : VOPRFState Param Key),
      sF.serverCorrupt = true → sF.clientCorrupt = false → sF.KeyCommitmentInv → sF.pending = none →
      (true, (sA', sF')) ∈ (Machine.closeEval
          ((execMachine (fvoprf gen outBits).toProtocol S κ {0}).runFrom
            (corruptServerEvalLoop P κ sk targets) (sA, sF))).support →
      (∀ pk, sF.committedKey = some pk → sF'.committedKey = some pk) ∧
        (∀ k v, sF.table.lookup k = some v → sF'.table.lookup k = some v) ∧
        ∀ pair ∈ targets, ∃ pk : Key, sF'.committedKey = some pk ∧
          sF'.table.lookup (some pk, pair.1) = some pair.2
  | [], sA, sF, sA', sF', _, _, _, _, hm => by
    let E := execMachine (fvoprf gen outBits).toProtocol S κ ({0} : Finset (Fin 2))
    let st : E.State := (sA, sF); let out : Bool × E.State := (true, (sA', sF'))
    have hm' : out ∈ (Machine.closeEval (E.runFrom (pure true) st)).support := hm
    rw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.support_pure,
      Set.mem_singleton_iff] at hm'
    exact (Prod.mk.inj (Prod.mk.inj hm').2).2 ▸ ⟨fun _ h => h, fun _ _ h => h, fun _ h => nomatch h⟩
  | (x, y) :: rest, sA, sF, sA', sF', hsc, hcc, _, hpend, hm => by
    let E := execMachine (fvoprf gen outBits).toProtocol S κ ({0} : Finset (Fin 2))
    let st : E.State := (sA, sF); let out : Bool × E.State := (true, (sA', sF'))
    have hm' : out ∈ (Machine.closeEval
        (E.runFrom (corruptServerEvalLoop P κ sk ((x, y) :: rest)) st)).support := hm
    dsimp only [corruptServerEvalLoop] at hm'
    rw [Machine.runFrom_bind, Machine.closeEval_bind, closeEval_exec_fvoprf_party1] at hm'
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [fvoprfOnInput, h10, ↓reduceIte, hcc, Bool.false_eq_true, hpend, ProbComp.eval_pure,
      PMF.pure_map, PMF.pure_bind] at hm'
    let sF1_in : VOPRFState Param Key :=
      { sF with clientCorrupt := false, pending := some x, ready := none }
    let st1 : E.State := (sA, sF1_in)
    change out ∈ (Machine.closeEval (E.runFrom _ st1)).support at hm'
    rw [Machine.runFrom_bind, Machine.closeEval_bind, Machine.runFrom_sample,
      Machine.closeEval_map, Machine.closeEval_sample, PMF.bind_map] at hm'
    simp only [PMF.support_bind, Set.mem_iUnion, Function.comp_def] at hm'
    obtain ⟨ss0, _, hrm⟩ := hm'
    rw [Machine.runFrom_bind, Machine.closeEval_bind] at hrm
    simp only [PMF.support_bind, Set.mem_iUnion] at hrm
    obtain ⟨⟨ok, ⟨sA1, sF1⟩⟩, hround, hm2⟩ := hrm
    cases ok with
    | false =>
      let st2 : E.State := (sA1, sF1)
      change out ∈ (Machine.closeEval (E.runFrom (pure false) st2)).support at hm2
      rw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.support_pure,
        Set.mem_singleton_iff] at hm2
      exact absurd (Prod.mk.inj hm2).1.symm Bool.false_ne_true
    | true =>
      have ⟨⟨hsc1, hcc1, hkc1, hpkMono1, htabMono1⟩, hpr1⟩ :=
        fvoprf_roundLoop_step_inv gen outBits P S κ sk x sF (P.extraRounds + 1) ss0
          sA sF1_in true sA1 sF1
          ⟨⟨hsc, rfl, (fun _ hd => nomatch hd), fun _ h => h, fun _ _ h => h⟩, Or.inl ⟨rfl, rfl⟩⟩
          hround
      let st2 : E.State := (sA1, sF1); let tA1 : (S κ {0}).State := sA1
      let tF1 : VOPRFState Param Key := sF1
      change out ∈ (Machine.closeEval (E.runFrom _ st2)).support at hm2
      simp only [↓reduceIte] at hm2; rw [Machine.runFrom_bind, Machine.closeEval_bind] at hm2
      rw [show Machine.closeEval (E.runFrom (queryParty 1 VOPRFInput.poll) st2) =
        (fvoprfOnInput outBits 1 .poll tF1).eval.map (fun (r, tF') => (r, (tA1, tF'))) from
          closeEval_exec_fvoprf_party1 gen outBits S κ .poll tA1 tF1] at hm2
      simp only [fvoprfOnInput, h10, ↓reduceIte, ProbComp.eval_pure, PMF.pure_map,
        PMF.pure_bind] at hm2
      rw [show tF1 = sF1 from rfl] at hm2
      change out ∈ (Machine.closeEval (E.runFrom _ st2)).support at hm2
      cases hred : sF1.ready with
      | none =>
        simp only [hred, Option.map_none, Machine.runFrom_pure, Machine.closeEval_pure,
          PMF.support_pure, Set.mem_singleton_iff] at hm2
        exact absurd (Prod.mk.inj hm2).1.symm Bool.false_ne_true
      | some d =>
        simp only [hred, Option.map_some] at hm2
        by_cases hval : d.value = y
        · subst hval
          simp only [↓reduceIte] at hm2
          rcases hpr1 with ⟨_, hnone⟩ | ⟨hpend1, hdin⟩
          · cases hnone.symm.trans hred
          · obtain ⟨pkx, hpkx, hlu1⟩ := hkc1 d hred
            have hx_eq : d.input = x := hdin d hred
            simp only [hsc1, ↓reduceIte, hx_eq] at hlu1
            have ⟨hpkMono2, htabMono2, hrest⟩ :=
              fvoprf_evalLoop_preserves_and_matches gen outBits P S κ sk rest sA1 sF1 sA' sF'
                hsc1 hcc1 hkc1 hpend1 hm2
            refine ⟨fun pk h0 => hpkMono2 pk (hpkMono1 pk h0),
              fun k v h0 => htabMono2 k v (htabMono1 k v h0), fun pair hp => ?_⟩
            rcases List.mem_cons.mp hp with rfl | hp'
            · exact ⟨pkx, hpkMono2 pkx hpkx, htabMono2 _ _ hlu1⟩
            · exact hrest pair hp'
        · simp only [hval, ↓reduceIte, Machine.runFrom_pure, Machine.closeEval_pure,
            PMF.support_pure, Set.mem_singleton_iff] at hm2
          exact absurd (Prod.mk.inj hm2).1.symm Bool.false_ne_true

private theorem fvoprf_publishPK_inv {Param Key : Type} [DecidableEq Key]
    (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    {AdvQ AdvR : Type} (S0 : ExecAdversary 2 VOPRFInput (VOPRFOutput Param Key)
      (VOPRFBackQ Key) (VOPRFBackR Param Key) AdvQ AdvR)
    (κ : ℕ) (qa : AdvQ) (sA : (S0 κ {0}).State) (sF : VOPRFState Param Key)
    {z : AdvR × ((S0 κ {0}).State × VOPRFState Param Key)}
    (ht : sF.serverCorrupt = true ∧ sF.clientCorrupt = false ∧
      sF.KeyCommitmentInv ∧ sF.pending = none)
    (hz : z ∈ (Machine.closeEval ((execMachine (fvoprf gen outBits).toProtocol S0 κ {0}).runFrom
        (queryAdv qa) (sA, sF))).support) :
    z.2.2.serverCorrupt = true ∧ z.2.2.clientCorrupt = false ∧
      z.2.2.KeyCommitmentInv ∧ z.2.2.pending = none :=
  routed_execMachine_adv_inv gen outBits S0 κ
    (fun t : VOPRFState Param Key => t.serverCorrupt = true ∧ t.clientCorrupt = false ∧
      t.KeyCommitmentInv ∧ t.pending = none)
    (fun inp t _ _ h hin => by
      rcases h with ⟨hsc, hcc, hkc, hpend⟩
      cases inp <;> simp only [fvoprfOnInput, ↓reduceIte] at hin <;>
        try (supp_cases hin; exact ⟨hsc, hcc, hkc, hpend⟩)
      supp_cases hin with ⟨⟨_, t1⟩, hmem, -, rfl⟩
      have ⟨_, hmono⟩ := evalTable_lookup_mono outBits (none, _) t hmem
      obtain ⟨table', rfl⟩ := evalTable_mem_support outBits (none, _) t hmem
      exact ⟨hsc, hcc, fun d hd => let ⟨pk0, hpk0, hlu⟩ := hkc d hd; ⟨pk0, hpk0, hmono _ _ hlu⟩,
        hpend⟩)
    (fun qb t _ _ h hb => by
      rcases h with ⟨hsc, hcc, hkc, hpend⟩
      cases qb <;> dsimp only [fvoprfOnBackdoor] at hb
      · supp_cases hb; exact ⟨hsc, hcc, hkc, hpend⟩
      · split_ifs at hb with hn <;> supp_cases hb
        · have hnone := Option.isNone_iff_eq_none.mp hn
          refine ⟨hsc, hcc, ?_, hpend⟩
          intro d hd
          have heq := hnone.symm.trans (hkc d hd).choose_spec.1
          cases heq
        · exact ⟨hsc, hcc, hkc, hpend⟩
      · simp only [hpend] at hb
        supp_cases hb
        exact ⟨hsc, hcc, hkc, hpend⟩
      · simp only [hsc, ↓reduceIte] at hb
        supp_cases hb with ⟨⟨_, t1⟩, hmem, -, rfl⟩
        have ⟨_, hmono⟩ := evalTable_lookup_mono outBits (some _, _) t hmem
        obtain ⟨table', rfl⟩ := evalTable_mem_support outBits (some _, _) t hmem
        exact ⟨hsc, hcc, fun d hd =>
          let ⟨pk0, hpk0, hlu⟩ := hkc d hd; ⟨pk0, hpk0, hmono _ _ hlu⟩, hpend⟩)
    qa sA sF ht hz

/-- **Ideal-world upper bound against `fvoprf`:** for any `tS`-call-bounded simulator `S0`, any
nonempty distinct-input list `inputs`, and any `gen`, `outBits`, the success probability of
`corruptServerEnv P inputs` against `(fvoprf gen outBits, S0)` at `C = {0}` is at most
`((1 + 2 * inputs.length * (P.extraRounds + 1)) * tS) * (2 ^ outBits kappa)^(-inputs.length)`. -/
theorem succProbability_exec_fvoprf_corruptServerEnv_le {Param Key Sk MsgC MsgS : Type}
    [DecidableEq Key] (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    (P : PlainVOPRFProtocol Param Key Sk MsgC MsgS)
    (S0 : ExecAdversary 2 VOPRFInput (VOPRFOutput Param Key) (VOPRFBackQ Key) (VOPRFBackR Param Key)
      (RoutedNetQ 2 VOPRFInput (PlainVOPRFNetQ Param Key MsgC MsgS))
      (RoutedNetR (VOPRFOutput Param Key) (PlainVOPRFNetR Param Key MsgC MsgS)))
    {inputs : List (List Bool)} (hnodup : inputs.Nodup) (hne : inputs ≠ [])
    {tS : ℕ} (κ : ℕ) (z : List Bool) (hS : (S0 κ {0}).IsBounded tS) :
    Game.succProbability
      (exec (fvoprf gen outBits).toProtocol S0 {0} (corruptServerEnv P inputs) κ z).eval ≤
      (((1 + 2 * inputs.length * (P.extraRounds + 1)) * tS : ℕ) : ℝ≥0) *
        ((2 : ℝ≥0) ^ outBits κ)⁻¹ ^ inputs.length := by
  let b := 1 + 2 * inputs.length * (P.extraRounds + 1)
  let bound : ℝ≥0 := ((b * tS : ℕ) : ℝ≥0) * ((2 : ℝ≥0) ^ outBits κ)⁻¹ ^ inputs.length
  let E := execMachine (fvoprf (Key := Key) gen outBits).toProtocol S0 κ ({0} : Finset (Fin 2))
  change Game.succProbability (Machine.closeEval (ProbOracleComp.sample E.init >>=
    fun st => Prod.fst <$> E.runFrom (corruptServerEnv P inputs κ z) st)) ≤ bound
  rw [Machine.closeEval_bind, Machine.closeEval_sample]; simp only [Machine.closeEval_map]
  refine Game.succProbability_bind_le_of_support _ _ fun ⟨sA, sF⟩ hst => ?_
  have hinit := mem_support_execMachine_init hst
  have hinit2 := hinit.2
  change sF ∈ (ProbComp.eval (gen κ >>= fun p => pure ({
    secParam := κ, param := p, serverCorrupt := true, clientCorrupt := false
  } : VOPRFState Param Key))).support at hinit2
  supp_cases hinit2 with ⟨pf, -, rfl⟩
  let sF0 : VOPRFState Param Key :=
    { secParam := κ, param := pf, serverCorrupt := true, clientCorrupt := false }
  let st0 : E.State := (sA, sF0)
  change Game.succProbability (PMF.map Prod.fst
    (Machine.closeEval (E.runFrom (corruptServerEnv P inputs κ z) st0))) ≤ bound
  dsimp only [corruptServerEnv]
  rw [Machine.runFrom_bind, Machine.closeEval_bind, Machine.runFrom_sample,
    Machine.closeEval_map, Machine.closeEval_sample, PMF.bind_map, PMF.map_bind]
  refine Game.succProbability_bind_le_of_support _ _ fun ⟨p, sk, pk⟩ _ => ?_
  simp only [Function.comp_def]
  rw [Machine.runFrom_bind, Machine.closeEval_bind, Machine.runFrom_sample,
    Machine.closeEval_map, Machine.closeEval_sample, PMF.bind_map, PMF.map_bind]
  refine Game.succProbability_bind_le_of_support _ _ fun targets htargets => ?_
  simp only [Function.comp_def]
  have hmap := sampleTargets_mem_support P κ sk htargets
  have hlen : targets.length = inputs.length := by simpa using congrArg List.length hmap
  have ht_ne : targets ≠ [] := fun hnil => hne (by simpa [hnil] using hmap.symm)
  have hadv : AdvBounded b
      (queryAdv (.inr (.publishPK p pk)) >>= fun _ => corruptServerEvalLoop P κ sk targets) :=
    ⟨by omega, fun _ =>
      AdvBounded.mono (by rw [hlen]; omega) (advBounded_corruptServerEvalLoop P κ sk targets)⟩
  have himp : ∀ sA' sF', (true, (sA', sF')) ∈ (Machine.closeEval
        (E.runFrom (queryAdv (.inr (.publishPK p pk)) >>= fun _ =>
          corruptServerEvalLoop P κ sk targets) (sA, sF0))).support →
      ∃ pk' : Key, ∀ pair ∈ targets, sF'.table.lookup (some pk', pair.1) = some pair.2 := by
    intro sA' sF' hm; let out : Bool × E.State := (true, (sA', sF'))
    change out ∈ (Machine.closeEval (E.runFrom _ st0)).support at hm
    rw [Machine.runFrom_bind, Machine.closeEval_bind, PMF.mem_support_bind_iff] at hm
    obtain ⟨⟨_, ⟨sA1, sF1⟩⟩, h1, h2⟩ := hm
    have ⟨hsc1, hcc1, hkc1, hpend1⟩ :=
      fvoprf_publishPK_inv gen outBits S0 κ _ sA sF0 ⟨rfl, rfl, (fun _ hd => nomatch hd), rfl⟩ h1
    have ⟨_, _, hmatch⟩ := fvoprf_evalLoop_preserves_and_matches gen outBits P S0 κ sk targets
      sA1 sF1 sA' sF' hsc1 hcc1 hkc1 hpend1 h2
    obtain ⟨pair0, hp0⟩ := List.exists_mem_of_ne_nil targets ht_ne
    obtain ⟨pk0, hpk0, _⟩ := hmatch pair0 hp0
    exact ⟨pk0, fun pair hp => by
      obtain ⟨pk1, hpk1, hlu1⟩ := hmatch pair hp
      simpa [Option.some.inj (hpk1.symm.trans hpk0)] using hlu1⟩
  simpa only [hlen, bound] using
    execMachine_fvoprf_true_le_of_matchesTargets gen outBits S0 (hmap ▸ hnodup) ht_ne κ b tS hS
      _ sA sF0 hadv rfl rfl rfl himp

/-! ### Quantitative trade-offs and plain-model impossibility -/

/-- **Quantitative Plain-Model Trade-Off for `fvoprf`:** for every plain-model protocol `P`,
every `tS`-bounded simulator `S0` at `C = {0}`, and every nonempty distinct-input list `inputs`,
`P.multiAcceptProb kappa inputs` is bounded by `((1 + 2 * inputs.length * (P.extraRounds + 1)) * tS)
* (2 ^ outBits kappa)^(-1) ^ inputs.length` plus the distinguishing advantage of
`corruptServerEnv P inputs`. -/
theorem multiAcceptProb_le_ideal_add_advantage {Param Key Sk MsgC MsgS : Type}
    [DecidableEq Key] (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    (P : PlainVOPRFProtocol Param Key Sk MsgC MsgS)
    (S0 : ExecAdversary 2 VOPRFInput (VOPRFOutput Param Key) (VOPRFBackQ Key) (VOPRFBackR Param Key)
      (RoutedNetQ 2 VOPRFInput (PlainVOPRFNetQ Param Key MsgC MsgS))
      (RoutedNetR (VOPRFOutput Param Key) (PlainVOPRFNetR Param Key MsgC MsgS)))
    {inputs : List (List Bool)} (hnodup : inputs.Nodup) (hne : inputs ≠ [])
    {tS : ℕ} (κ : ℕ) (z : List Bool) (hS : (S0 κ {0}).IsBounded tS) :
    P.multiAcceptProb κ inputs ≤ (((1 + 2 * inputs.length * (P.extraRounds + 1)) * tS : ℕ) : ℝ≥0) *
        ((2 : ℝ≥0) ^ outBits κ)⁻¹ ^ inputs.length +
      advantage P.toProtocol (fvoprf gen outBits).toProtocol (dummyAdversary 2 _ _) S0 {0}
        (corruptServerEnv P inputs) κ z := by
  rw [← succProbability_exec_real_corruptServerEnv P inputs κ z]
  have hbound := succProbability_exec_fvoprf_corruptServerEnv_le gen outBits P S0 hnodup hne κ z hS
  have hadv : Game.succProbability
        (exec P.toProtocol (dummyAdversary 2 _ _) {0} (corruptServerEnv P inputs) κ z).eval ≤
      Game.succProbability
        (exec (fvoprf gen outBits).toProtocol S0 {0} (corruptServerEnv P inputs) κ z).eval +
      advantage P.toProtocol (fvoprf gen outBits).toProtocol (dummyAdversary 2 _ _) S0 {0}
        (corruptServerEnv P inputs) κ z := by
    rw [advantage]; exact Game.succProbability_le_add_of_advantage_le le_rfl
  exact hadv.trans (add_le_add_left hbound _)

/-- Concrete `Game.IndistinguishableWithin` trade-off at `C = {0}` with pointwise simulator
budget `tS` and environment budget
`bK + m * (bE + bIS + (extraRounds + 1) * (bSM + 2) + 2) + 1`. -/
theorem multiAcceptProb_le_of_indistinguishableWithin {Param Key Sk MsgC MsgS : Type}
    [DecidableEq Key] (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    (P : PlainVOPRFProtocol Param Key Sk MsgC MsgS)
    (S0 : ExecAdversary 2 VOPRFInput (VOPRFOutput Param Key) (VOPRFBackQ Key) (VOPRFBackR Param Key)
      (RoutedNetQ 2 VOPRFInput (PlainVOPRFNetQ Param Key MsgC MsgS))
      (RoutedNetR (VOPRFOutput Param Key) (PlainVOPRFNetR Param Key MsgC MsgS)))
    {inputs : List (List Bool)} (hnodup : inputs.Nodup) (hne : inputs ≠ [])
    {κ bK bE bIS bSM tS : ℕ} (z : List Bool)
    (hK : (P.keygen κ).IsQueryBounded bK)
    (hE : ∀ sk inp, (P.serverDirect κ sk inp).IsQueryBounded bE)
    (hIS : ∀ sk, (P.initServer κ sk).IsQueryBounded bIS)
    (hSM : ∀ sk r mc ss, (P.serverMsg κ sk r mc ss).IsQueryBounded bSM)
    (hS : (S0 κ {0}).IsBounded tS) {ε : ℕ → ℕ → ℝ≥0}
    (hind : Game.IndistinguishableWithin (fun (Z : Environment 2 VOPRFInput (VOPRFOutput Param Key)
        (RoutedNetQ 2 VOPRFInput (PlainVOPRFNetQ Param Key MsgC MsgS))
        (RoutedNetR (VOPRFOutput Param Key) (PlainVOPRFNetR Param Key MsgC MsgS))) κ' =>
        (exec P.toProtocol (dummyAdversary 2 _ _) {0} Z κ' z).eval)
      (fun Z κ' => (exec (fvoprf gen outBits).toProtocol S0 {0} Z κ' z).eval)
      (fun κ' q Z => OracleComp.IsQueryBounded (Z κ' z) q) ε) :
    P.multiAcceptProb κ inputs ≤ (((1 + 2 * inputs.length * (P.extraRounds + 1)) * tS : ℕ) : ℝ≥0) *
        ((2 : ℝ≥0) ^ outBits κ)⁻¹ ^ inputs.length +
      ε κ (bK + inputs.length * (bE + bIS + (P.extraRounds + 1) * (bSM + 2) + 2) + 1) :=
  (multiAcceptProb_le_ideal_add_advantage gen outBits P S0 hnodup hne κ z hS).trans
    (add_le_add_right (hind κ _ _ (corruptServerEnv_isQueryBounded P inputs κ z hK hE hIS hSM)) _)

/-- Concrete refutation of `Game.IndistinguishableWithin` at `C = {0}` whenever the agreement
probability strictly exceeds the martingale upper bound plus `eps`. -/
theorem not_indistinguishableWithin_fvoprf {Param Key Sk MsgC MsgS : Type}
    [DecidableEq Key] (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    (P : PlainVOPRFProtocol Param Key Sk MsgC MsgS)
    (S0 : ExecAdversary 2 VOPRFInput (VOPRFOutput Param Key) (VOPRFBackQ Key) (VOPRFBackR Param Key)
      (RoutedNetQ 2 VOPRFInput (PlainVOPRFNetQ Param Key MsgC MsgS))
      (RoutedNetR (VOPRFOutput Param Key) (PlainVOPRFNetR Param Key MsgC MsgS)))
    {inputs : List (List Bool)} (hnodup : inputs.Nodup) (hne : inputs ≠ [])
    {κ bK bE bIS bSM tS : ℕ} (z : List Bool)
    (hK : (P.keygen κ).IsQueryBounded bK)
    (hE : ∀ sk inp, (P.serverDirect κ sk inp).IsQueryBounded bE)
    (hIS : ∀ sk, (P.initServer κ sk).IsQueryBounded bIS)
    (hSM : ∀ sk r mc ss, (P.serverMsg κ sk r mc ss).IsQueryBounded bSM)
    (hS : (S0 κ {0}).IsBounded tS) {ε : ℕ → ℕ → ℝ≥0}
    (hgap : (((1 + 2 * inputs.length * (P.extraRounds + 1)) * tS : ℕ) : ℝ≥0) *
        ((2 : ℝ≥0) ^ outBits κ)⁻¹ ^ inputs.length +
      ε κ (bK + inputs.length * (bE + bIS + (P.extraRounds + 1) * (bSM + 2) + 2) + 1) <
      P.multiAcceptProb κ inputs) :
    ¬ Game.IndistinguishableWithin (fun (Z : Environment 2 VOPRFInput (VOPRFOutput Param Key)
        (RoutedNetQ 2 VOPRFInput (PlainVOPRFNetQ Param Key MsgC MsgS))
        (RoutedNetR (VOPRFOutput Param Key) (PlainVOPRFNetR Param Key MsgC MsgS))) κ' =>
        (exec P.toProtocol (dummyAdversary 2 _ _) {0} Z κ' z).eval)
      (fun Z κ' => (exec (fvoprf gen outBits).toProtocol S0 {0} Z κ' z).eval)
      (fun κ' q Z => OracleComp.IsQueryBounded (Z κ' z) q) ε :=
  fun hind => not_lt_of_ge
    (multiAcceptProb_le_of_indistinguishableWithin gen outBits P S0 hnodup hne z
      hK hE hIS hSM hS hind) hgap

/-- Concrete impossibility against the dummy adversary (`EmulatesDummyWithin`). -/
theorem not_emulatesDummyWithin_fvoprf {Param Key Sk MsgC MsgS : Type}
    [DecidableEq Key] (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    {P : PlainVOPRFProtocol Param Key Sk MsgC MsgS}
    {pK pE pIS pSM : Polynomial ℕ}
    (hK : ∀ κ, (P.keygen κ).IsQueryBounded (pK.eval κ))
    (hE : ∀ κ sk inp, (P.serverDirect κ sk inp).IsQueryBounded (pE.eval κ))
    (hIS : ∀ κ sk, (P.initServer κ sk).IsQueryBounded (pIS.eval κ))
    (hSM : ∀ κ sk r mc ss, (P.serverMsg κ sk r mc ss).IsQueryBounded (pSM.eval κ))
    (pD : Polynomial ℕ) (ε : Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ)
    (hgap : (((1 + 2 * (κ + 1) * (P.extraRounds + 1)) * pD.eval κ : ℕ) : ℝ≥0) *
        ((2 : ℝ≥0) ^ outBits κ)⁻¹ ^ (κ + 1) +
      ε (pK + (X + 1) * (pE + pIS + C (P.extraRounds + 1) * (pSM + C 2) + C 2) + C 1) κ <
      P.multiAcceptProb κ (seqInputs (κ + 1))) :
    ¬ EmulatesDummyWithin P.toProtocol (fvoprf gen outBits).toProtocol pD ε := by
  rintro ⟨S, hS_poly, hadv⟩
  refine not_lt_of_ge ?_ hgap
  have htr := multiAcceptProb_le_ideal_add_advantage gen outBits P S
    (nodup_seqInputs (κ + 1)) (by intro h; have := congrArg List.length h; simp at this)
    κ [] (hS_poly κ {0})
  rw [length_seqInputs] at htr; exact htr.trans (add_le_add_right
    (hadv {0} _ _ (corruptServerEnvSeq_polyBounded P hK hE hIS hSM) κ []) _)

/-- Concrete impossibility of UC realization (`RealizesWithin`) for `fvoprf`. -/
theorem not_realizesWithin_fvoprf {Param Key Sk MsgC MsgS : Type}
    [DecidableEq Key] (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    {P : PlainVOPRFProtocol Param Key Sk MsgC MsgS}
    {pK pE pIS pSM : Polynomial ℕ}
    (hK : ∀ κ, (P.keygen κ).IsQueryBounded (pK.eval κ))
    (hE : ∀ κ sk inp, (P.serverDirect κ sk inp).IsQueryBounded (pE.eval κ))
    (hIS : ∀ κ sk, (P.initServer κ sk).IsQueryBounded (pIS.eval κ))
    (hSM : ∀ κ sk r mc ss, (P.serverMsg κ sk r mc ss).IsQueryBounded (pSM.eval κ))
    (g : Polynomial ℕ) (ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ)
    (hgap : ∀ pD, SimPolyBound g 1 pD →
      (((1 + 2 * (κ + 1) * (P.extraRounds + 1)) * pD.eval κ : ℕ) : ℝ≥0) *
          ((2 : ℝ≥0) ^ outBits κ)⁻¹ ^ (κ + 1) +
        ε 1 (pK + (X + 1) * (pE + pIS + C (P.extraRounds + 1) * (pSM + C 2) + C 2) + C 1) κ <
        P.multiAcceptProb κ (seqInputs (κ + 1))) :
    ¬ RealizesWithin P.toProtocol (fvoprf gen outBits) g ε :=
  fun h => h.emulatesDummyWithin.elim fun pD ⟨hg, hd⟩ =>
    not_emulatesDummyWithin_fvoprf gen outBits hK hE hIS hSM pD (ε 1) κ (hgap pD hg) hd

/-- Internal asymptotic helper: any polynomial times `2 ^ (-(kappa + 1))` tends to `0`. -/
theorem tendsto_poly_mul_inv_two_pow_succ_zero (q : Polynomial ℕ) :
    Filter.Tendsto (fun κ : ℕ => ((q.eval κ : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1))
      Filter.atTop (nhds 0) := by
  have hreal : Filter.Tendsto (fun κ : ℕ => ((q.eval κ : ℕ) : ℝ) * ((2 : ℝ)⁻¹) ^ (κ + 1))
      Filter.atTop (nhds 0) := by
    have hsum_bound : ∀ κ : ℕ, ((q.eval κ : ℕ) : ℝ) ≤
        (q.sum fun _ a => (a : ℝ)) * ((κ + 1 : ℝ) ^ q.natDegree) := by
      intro κ; rw [Polynomial.eval_eq_sum, Polynomial.sum_def, Polynomial.sum_def]
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      exact (pow_le_pow_left₀ (Nat.cast_nonneg κ) (by linarith : (κ : ℝ) ≤ κ + 1) i).trans
        (pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ κ + 1)
          (Polynomial.le_natDegree_of_mem_supp i hi))
    have hbase := tendsto_pow_const_div_const_pow_of_one_lt q.natDegree (by norm_num : (1 : ℝ) < 2)
    have hshift : Filter.Tendsto (fun κ : ℕ => ((κ + 1 : ℝ) ^ q.natDegree) / (2 : ℝ) ^ (κ + 1))
        Filter.atTop (nhds 0) := by
      simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
        hbase.comp (Filter.tendsto_add_atTop_nat 1)
    have hlim : Filter.Tendsto
        (fun κ : ℕ => (q.sum fun _ a => (a : ℝ)) * ((κ + 1 : ℝ) ^ q.natDegree / (2 : ℝ) ^ (κ + 1)))
        Filter.atTop (nhds 0) := by simpa using hshift.const_mul (q.sum fun _ a => (a : ℝ))
    have hcoeff_nn : 0 ≤ q.sum fun _ a => (a : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    refine squeeze_zero (fun _ => by positivity) (fun κ => ?_) hlim
    simpa only [div_eq_mul_inv, inv_pow, mul_assoc] using
      mul_le_mul_of_nonneg_right (hsum_bound κ) (by positivity)
  rw [← NNReal.tendsto_coe]
  simpa using hreal

/-- **Asymptotic Plain-Model Impossibility of UC VOPRF (`fvoprf`):** for every `outBits` with
`1 <= outBits kappa` eventually, no plain-model VOPRF protocol with polynomial-call-bounded server
algorithms whose multi-input agreement probability on `seqInputs (kappa + 1)` is eventually at least
a positive constant `c > 0` can UC-realize `fvoprf gen outBits`. -/
theorem not_realizes_fvoprf {Param Key Sk MsgC MsgS : Type}
    [DecidableEq Key] (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    {P : PlainVOPRFProtocol Param Key Sk MsgC MsgS}
    {pK pE pIS pSM : Polynomial ℕ}
    (hK : ∀ κ, (P.keygen κ).IsQueryBounded (pK.eval κ))
    (hE : ∀ κ sk inp, (P.serverDirect κ sk inp).IsQueryBounded (pE.eval κ))
    (hIS : ∀ κ sk, (P.initServer κ sk).IsQueryBounded (pIS.eval κ))
    (hSM : ∀ κ sk r mc ss, (P.serverMsg κ sk r mc ss).IsQueryBounded (pSM.eval κ))
    (hbits : ∀ᶠ κ in Filter.atTop, 1 ≤ outBits κ)
    {c : ℝ≥0} (hc : 0 < c)
    (hcomplete : ∀ᶠ κ in Filter.atTop, c ≤ P.multiAcceptProb κ (seqInputs (κ + 1))) :
    ¬ Realizes P.toProtocol (fvoprf gen outBits) := by
  intro hreal
  obtain ⟨S, pD, hS_poly, hsim⟩ := (emulates_iff_emulatesDummy _ _).mp hreal
  let pZ := pK + (X + 1) * (pE + pIS + C (P.extraRounds + 1) * (pSM + C 2) + C 2) + C 1
  obtain ⟨ε, hε_neg, hε⟩ := hsim pZ
  let q : Polynomial ℕ := (C 1 + C (2 * (P.extraRounds + 1)) * (X + 1)) * pD
  have hsum : Filter.Tendsto (fun κ : ℕ => ((q.eval κ : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1) + ε κ)
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_poly_mul_inv_two_pow_succ_zero q).add (by simpa using hε_neg 0)
  obtain ⟨κ, ⟨hκ_b, hκ_c⟩, hκ_lt⟩ :=
    ((hbits.and hcomplete).and (hsum.eventually_lt_const hc)).exists
  refine not_lt_of_ge ?_ hκ_lt
  have htr := multiAcceptProb_le_ideal_add_advantage gen outBits P S
    (nodup_seqInputs (κ + 1)) (by intro h; have := congrArg List.length h; simp at this)
    κ [] (hS_poly κ {0})
  rw [length_seqInputs] at htr
  have hpow : ((2 : ℝ≥0) ^ outBits κ)⁻¹ ^ (κ + 1) ≤ (2 : ℝ≥0)⁻¹ ^ (κ + 1) :=
    pow_le_pow_left (inv_anti₀ (by norm_num : (0 : ℝ≥0) < 2)
      (by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ≥0) ≤ 2) hκ_b)) _
  have hqeq : ((q.eval κ : ℕ) : ℝ≥0) =
      (((1 + 2 * (κ + 1) * (P.extraRounds + 1)) * pD.eval κ : ℕ) : ℝ≥0) := by
    simp only [q, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_one]
    norm_cast
    ring_nf
  exact hκ_c.trans (htr.trans (add_le_add
    (by rw [hqeq]; exact mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _))
    (hε {0} _ (corruptServerEnvSeq_polyBounded P hK hE hIS hSM) κ [])))

/-- **Single-Input Asymptotic Impossibility:** when `kappa <= outBits kappa` eventually, constant
agreement `c <= P.acceptProb kappa x` on a single fixed input `x` refutes `Realizes`. -/
theorem not_realizes_fvoprf_of_single_input {Param Key Sk MsgC MsgS : Type}
    [DecidableEq Key] (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    {P : PlainVOPRFProtocol Param Key Sk MsgC MsgS}
    {pK pE pIS pSM : Polynomial ℕ}
    (hK : ∀ κ, (P.keygen κ).IsQueryBounded (pK.eval κ))
    (hE : ∀ κ sk inp, (P.serverDirect κ sk inp).IsQueryBounded (pE.eval κ))
    (hIS : ∀ κ sk, (P.initServer κ sk).IsQueryBounded (pIS.eval κ))
    (hSM : ∀ κ sk r mc ss, (P.serverMsg κ sk r mc ss).IsQueryBounded (pSM.eval κ))
    (x : List Bool) (hbits : ∀ᶠ κ in Filter.atTop, κ ≤ outBits κ)
    {c : ℝ≥0} (hc : 0 < c) (hcomplete : ∀ᶠ κ in Filter.atTop, c ≤ P.acceptProb κ x) :
    ¬ Realizes P.toProtocol (fvoprf gen outBits) := by
  intro hreal
  obtain ⟨S, pD, hS_poly, hsim⟩ := (emulates_iff_emulatesDummy _ _).mp hreal
  let pZ := pK + (pE + pIS + C (P.extraRounds + 1) * (pSM + C 2) + C 2) + C 1
  have hZpoly : (corruptServerEnv P [x]).PolyBounded pZ := fun κ z => by
    refine (corruptServerEnv_isQueryBounded P [x] κ z (hK κ) (hE κ) (hIS κ) (hSM κ)).mono ?_
    simp only [pZ, List.length_singleton, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C]
    exact le_rfl
  obtain ⟨ε, hε_neg, hε⟩ := hsim pZ
  let q : Polynomial ℕ := C (1 + 2 * (P.extraRounds + 1)) * pD
  have hlim1 : Filter.Tendsto (fun κ : ℕ => ((q.eval κ : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ)
      Filter.atTop (nhds 0) := by
    have h := (tendsto_poly_mul_inv_two_pow_succ_zero q).const_mul (2 : ℝ≥0)
    have h2inv : (2 : ℝ≥0) * (2 : ℝ≥0)⁻¹ = 1 := mul_inv_cancel₀ (by norm_num)
    have heq : (fun κ : ℕ => (2 : ℝ≥0) * (((q.eval κ : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1))) =
        fun κ : ℕ => ((q.eval κ : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ := by
      funext κ
      calc (2 : ℝ≥0) * (((q.eval κ : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1))
          = ((q.eval κ : ℕ) : ℝ≥0) * ((2 : ℝ≥0) * (2 : ℝ≥0)⁻¹) * (2 : ℝ≥0)⁻¹ ^ κ := by
            rw [pow_succ']; ring
        _ = ((q.eval κ : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ := by rw [h2inv, mul_one]
    rw [mul_zero] at h; exact heq ▸ h
  have hsum : Filter.Tendsto (fun κ : ℕ => ((q.eval κ : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ + ε κ)
      Filter.atTop (nhds 0) := by simpa using hlim1.add (by simpa using hε_neg 0)
  obtain ⟨κ, ⟨hκ_b, hκ_c⟩, hκ_lt⟩ :=
    ((hbits.and hcomplete).and (hsum.eventually_lt_const hc)).exists
  refine not_lt_of_ge ?_ hκ_lt
  have htr := multiAcceptProb_le_ideal_add_advantage gen outBits P S
    (List.nodup_singleton x) (List.cons_ne_nil x []) κ [] (hS_poly κ {0})
  have hpow : ((2 : ℝ≥0) ^ outBits κ)⁻¹ ^ 1 ≤ (2 : ℝ≥0)⁻¹ ^ κ := by
    rw [pow_one, inv_pow]
    exact inv_anti₀ (pow_pos (by norm_num : (0 : ℝ≥0) < 2) κ)
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ≥0) ≤ 2) hκ_b)
  have hqeq : ((q.eval κ : ℕ) : ℝ≥0) =
      (((1 + 2 * 1 * (P.extraRounds + 1)) * pD.eval κ : ℕ) : ℝ≥0) := by
    simp only [q, Polynomial.eval_mul, Polynomial.eval_C, mul_one]
  exact hκ_c.trans (htr.trans (add_le_add (by
      simp only [List.length_singleton, ← hqeq]
      exact mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _))
    (hε {0} _ hZpoly κ [])))

/-- **Perfect-Completeness Impossibility Corollary:** no plain-model VOPRF protocol with
`multiAcceptProb kappa (seqInputs (kappa + 1)) = 1` for all `kappa` realizes `fvoprf gen outBits`
whenever `1 <= outBits kappa` eventually. -/
theorem not_realizes_fvoprf_of_perfectlyComplete {Param Key Sk MsgC MsgS : Type}
    [DecidableEq Key] (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    {P : PlainVOPRFProtocol Param Key Sk MsgC MsgS}
    {pK pE pIS pSM : Polynomial ℕ}
    (hK : ∀ κ, (P.keygen κ).IsQueryBounded (pK.eval κ))
    (hE : ∀ κ sk inp, (P.serverDirect κ sk inp).IsQueryBounded (pE.eval κ))
    (hIS : ∀ κ sk, (P.initServer κ sk).IsQueryBounded (pIS.eval κ))
    (hSM : ∀ κ sk r mc ss, (P.serverMsg κ sk r mc ss).IsQueryBounded (pSM.eval κ))
    (hbits : ∀ᶠ κ in Filter.atTop, 1 ≤ outBits κ)
    (hcomplete : ∀ κ, P.multiAcceptProb κ (seqInputs (κ + 1)) = 1) :
    ¬ Realizes P.toProtocol (fvoprf gen outBits) :=
  not_realizes_fvoprf gen outBits hK hE hIS hSM hbits zero_lt_one
    (Filter.Eventually.of_forall fun κ => (hcomplete κ).ge)

/-! ### Closed non-vacuous witnesses and sharpness checks -/

private def echoVOPRF : PlainVOPRFProtocol Unit Bool Bool (List Bool) ℕ where
  keygen := fun _ => pure ((), false, false)
  serverDirect := fun _ _ x => pure (x.length % 2)
  extraRounds := 0
  ClientState := List Bool
  ServerState := Unit
  initClient := fun _ _ _ x => pure x
  clientMsg := fun _ _ cs => pure (cs, cs)
  clientRecv := fun _ _ ms cs => pure (some ms, cs)
  initServer := fun _ _ => pure ()
  serverMsg := fun _ _ _ mc ss => pure (mc.length % 2, ss)

private def constZeroVOPRF : PlainVOPRFProtocol Unit Unit Unit Unit Unit where
  keygen := fun _ => pure ((), (), ())
  serverDirect := fun _ _ _ => pure 0
  extraRounds := 0
  ClientState := Unit
  ServerState := Unit
  initClient := fun _ _ _ _ => pure ()
  clientMsg := fun _ _ _ => pure ((), ())
  clientRecv := fun _ _ _ _ => pure (some 0, ())
  initServer := fun _ _ => pure ()
  serverMsg := fun _ _ _ _ _ => pure ((), ())

private def stallVOPRF : PlainVOPRFProtocol Unit Unit Unit Unit Unit where
  keygen := fun _ => pure ((), (), ())
  serverDirect := fun _ _ _ => pure 0
  extraRounds := 0
  ClientState := Unit
  ServerState := Unit
  initClient := fun _ _ _ _ => pure ()
  clientMsg := fun _ _ _ => pure ((), ())
  clientRecv := fun _ _ _ _ => pure (none, ())
  initServer := fun _ _ => pure ()
  serverMsg := fun _ _ _ _ _ => pure ((), ())

private theorem echoVOPRF_multiEvalLoop_eq_pure_true (κ : ℕ) (ts : List (List Bool × ℕ))
    (h : ∀ pair ∈ ts, pair.2 = pair.1.length % 2) :
    echoVOPRF.multiEvalLoop κ () false false ts = pure true := by
  induction ts with
  | nil => rfl
  | cons pair rest ih =>
    rcases pair with ⟨x, y⟩
    have hp := h (x, y) List.mem_cons_self
    simp only at hp
    subst hp
    simpa [PlainVOPRFProtocol.multiEvalLoop, PlainVOPRFProtocol.evalRoundLoop, echoVOPRF] using
      ih fun p' hp' => h p' (List.mem_cons_of_mem _ hp')

private theorem echoVOPRF_multiAcceptProb (κ : ℕ) (inputs : List (List Bool)) :
    echoVOPRF.multiAcceptProb κ inputs = 1 := by
  have htargets : ∀ xs, echoVOPRF.sampleTargets κ false xs =
      pure (xs.map fun x => (x, x.length % 2)) := fun xs => by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [PlainVOPRFProtocol.sampleTargets, ih, pure_bind]; rfl
  have hrun : echoVOPRF.multiEvalRun κ inputs = pure true := by
    simp only [PlainVOPRFProtocol.multiEvalRun]
    change (do let targets ← echoVOPRF.sampleTargets κ false inputs
               echoVOPRF.multiEvalLoop κ () false false targets) = pure true
    rw [htargets]; simp only [pure_bind]
    exact echoVOPRF_multiEvalLoop_eq_pure_true κ _ fun pair hp => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
      rfl
  simp [PlainVOPRFProtocol.multiAcceptProb, hrun, Game.succProbability]

-- Non-vacuity witness: echoVOPRF cannot UC-realize fvoprf even for 1-bit outputs.
private example : ¬ Realizes echoVOPRF.toProtocol (fvoprf (fun _ => pure ()) (fun _ => 1)) :=
  not_realizes_fvoprf_of_perfectlyComplete (fun _ => pure ()) (fun _ => 1)
    (pK := 0) (pE := 0) (pIS := 0) (pSM := 0)
    (fun _ => by rw [Polynomial.eval_zero]; exact OracleComp.IsCostBounded.pure _ 0)
    (fun _ _ _ => by rw [Polynomial.eval_zero]; exact OracleComp.IsCostBounded.pure _ 0)
    (fun _ _ => by rw [Polynomial.eval_zero]; exact OracleComp.IsCostBounded.pure _ 0)
    (fun _ _ _ _ _ => by rw [Polynomial.eval_zero]; exact OracleComp.IsCostBounded.pure _ 0)
    (Filter.Eventually.of_forall fun _ => le_rfl)
    fun κ => echoVOPRF_multiAcceptProb κ (seqInputs (κ + 1))

-- Sharpness witness for completeness: stallVOPRF has 0 agreement probability.
private example (κ : ℕ) (inputs : List (List Bool)) (hne : inputs ≠ []) :
    stallVOPRF.multiAcceptProb κ inputs = 0 := by
  cases inputs with
  | nil => exact absurd rfl hne
  | cons _ _ =>
    simp [PlainVOPRFProtocol.multiAcceptProb, PlainVOPRFProtocol.multiEvalRun,
      PlainVOPRFProtocol.sampleTargets, PlainVOPRFProtocol.multiEvalLoop,
      PlainVOPRFProtocol.evalRoundLoop, stallVOPRF, Game.succProbability]

private def deliverOnceSim : Adversary 2
    (RoutedNetQ 2 VOPRFInput (PlainVOPRFNetQ Unit Unit Unit Unit))
    (RoutedNetR (VOPRFOutput Unit Unit) (PlainVOPRFNetR Unit Unit Unit Unit))
    (RoutedNetQ 2 VOPRFInput (VOPRFBackQ Unit))
    (RoutedNetR (VOPRFOutput Unit Unit) (VOPRFBackR Unit Unit)) :=
  fun _ _ =>
    { State := Unit
      init := pure ()
      handle := fun q _ =>
        match q with
        | .inr (.publishPK _ pk) => do
          let _ ← queryNet (.inr (.registerKey pk))
          return (.inr (.status (some ((), pk)) 0 false), ())
        | .inr .readClientMsg => pure (.inr (.clientMsg (some (0, ()))), ())
        | .inr (.deliverServerMsg _ _) => do
          let _ ← queryNet (.inr .deliver)
          return (.inr (.ack true), ())
        | _ => pure (.inr (.ack false), ()) }

private theorem constZero_ideal_step_net (κ : ℕ)
    (q : PlainVOPRFNetQ Unit Unit Unit Unit) (qb : VOPRFBackQ Unit)
    (rOut : PlainVOPRFNetR Unit Unit Unit Unit) (sF : VOPRFState Unit Unit)
    (h : (q = .publishPK () () ∧ qb = .registerKey () ∧ rOut = .status (some ((), ())) 0 false) ∨
      (q = .deliverServerMsg 0 () ∧ qb = .deliver ∧ rOut = .ack true)) :
    let E := execMachine (fvoprf (Key := Unit) (fun _ => pure ()) (fun _ => 0)).toProtocol
      deliverOnceSim κ ({0} : Finset (Fin 2))
    Machine.closeEval ((E.handle (.inr (.inr q))).run (((), sF) : E.State)) =
      (fvoprfOnBackdoor (fun _ => 0) qb sF).eval.map fun (_, t) =>
        (Sum.inr rOut, (((), t) : E.State)) := by
  intro E; let M := corruptRouter ({0} : Finset (Fin 2))
    ((fvoprf (Key := Unit) (fun _ => pure ()) (fun _ => 0)).toProtocol κ ({0} : Finset (Fin 2)))
  let stA : (liftAdversary (n := 2) (In := VOPRFInput) (Out := VOPRFOutput Unit Unit)
    (deliverOnceSim κ {0})).State := ()
  let st : E.State := (stA, sF); let stF : M.State := sF
  change Machine.closeEval ((E.handle (.inr (.inr q))).run st) = _
  rw [execMachine_handle_inr, Machine.closeEval_map]
  have hstep : ∀ (q0 : VOPRFBackQ Unit) (r0 : PlainVOPRFNetR Unit Unit Unit Unit), PMF.map (fun x :
          (RoutedNetR (VOPRFOutput Unit Unit) (PlainVOPRFNetR Unit Unit Unit Unit) ×
            (liftAdversary (n := 2) (In := VOPRFInput)
              (Out := VOPRFOutput Unit Unit) (deliverOnceSim κ {0})).State) × M.State =>
          (x.1.1, (x.1.2, x.2)))
        (Machine.closeEval (M.runFrom
          (Machine.liftRightProgram (partySpec 2 VOPRFInput (VOPRFOutput Unit Unit))
            (queryNet (Sum.inr q0)) >>= fun _ => pure (Sum.inr r0, stA)) stF)) =
      (fvoprfOnBackdoor (fun _ => 0) q0 sF).eval.map fun (_, t) => (Sum.inr r0, (stA, t)) := by
    intro q0 r0; rw [Machine.runFrom_bind, Machine.closeEval_bind]
    rw [closeEval_ideal_queryNet_inr (fvoprf (Key := Unit) (fun _ => pure ()) (fun _ => 0))
      κ {0} q0 sF]
    simp [Machine.runFrom_pure, Machine.closeEval_pure, PMF.map_bind, PMF.bind_map,
      Function.comp_def, PMF.pure_map]
    rfl
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact hstep (.registerKey ()) (.status (some ((), ())) 0 false)
  · exact hstep .deliver (.ack true)

-- Sharpness witness for 1 <= outBits: at outBits = 0, constZeroVOPRF achieves advantage 0.
private example (κ : ℕ) (z : List Bool) :
    advantage constZeroVOPRF.toProtocol (fvoprf (fun _ => pure ()) (fun _ => 0)).toProtocol
      (dummyAdversary 2 _ _) deliverOnceSim {0} (corruptServerEnv constZeroVOPRF [[]]) κ z = 0 := by
  have hreal : (exec constZeroVOPRF.toProtocol (dummyAdversary 2 _ _) {0}
      (corruptServerEnv constZeroVOPRF [[]]) κ z).eval = PMF.pure true := by
    rw [eval_exec_real_corruptServerEnv]
    simp [PlainVOPRFProtocol.multiEvalRun, PlainVOPRFProtocol.sampleTargets,
      PlainVOPRFProtocol.multiEvalLoop, PlainVOPRFProtocol.evalRoundLoop, constZeroVOPRF]
  have h0 : (dyadicSample (fun _ => 0) κ).eval = PMF.pure 0 := by
    ext y; rw [eval_dyadicSample_apply]; cases y <;> simp [PMF.pure_apply]
  let E := execMachine (fvoprf (Key := Unit) (fun _ => pure ()) (fun _ => 0)).toProtocol
    deliverOnceSim κ ({0} : Finset (Fin 2))
  let stA : (liftAdversary (n := 2) (In := VOPRFInput) (Out := VOPRFOutput Unit Unit)
    (deliverOnceSim κ {0})).State := ()
  let mk : VOPRFState Unit Unit → E.State := fun sF => (stA, sF); let sF0 : VOPRFState Unit Unit :=
    { secParam := κ, param := (), serverCorrupt := true, clientCorrupt := false }
  let sF1 : VOPRFState Unit Unit := { sF0 with committedKey := some () }
  let sF2 : VOPRFState Unit Unit := { sF1 with pending := some [], ready := none }
  let sF3 : VOPRFState Unit Unit :=
    { sF2 with pending := none, ready := some { input := [], value := 0 },
               table := [((some (), []), 0)] }
  have hinit : Machine.closeEval (ProbOracleComp.sample E.init) = PMF.pure (mk sF0) := by
    simp [E, execMachine, deliverOnceSim, fvoprf, mk, stA, sF0, Machine.comp, liftAdversary,
      corruptRouter, IdealFunctionality.toProtocol, Machine.liftRight]
  have h1n : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by decide
  have hstep1 : Machine.closeEval ((E.handle (.inr (.inr (.publishPK () ())))).run (mk sF0)) =
      PMF.pure (Sum.inr (.status (some ((), ())) 0 false), mk sF1) := by
    rw [constZero_ideal_step_net κ (.publishPK () ()) (.registerKey ())
      (.status (some ((), ())) 0 false) sF0 (Or.inl ⟨rfl, rfl, rfl⟩)]
    simp [fvoprfOnBackdoor, ProbComp.eval_pure, sF0, sF1, mk, stA]
  have hstep4 : Machine.closeEval ((E.handle (.inr (.inr (.deliverServerMsg 0 ())))).run (mk sF2)) =
      PMF.pure (Sum.inr (.ack true), mk sF3) := by
    rw [constZero_ideal_step_net κ (.deliverServerMsg 0 ()) .deliver (.ack true)
      sF2 (Or.inr ⟨rfl, rfl, rfl⟩)]
    dsimp only [fvoprfOnBackdoor, sF2, sF1, sF0, evalTable, evalRandomOracleOn,
      evalRandomOracle, StateT.run, memoize]
    simp only [↓reduceIte, List.lookup_nil, ProbComp.eval_bind, ProbComp.eval_pure,
      h0, PMF.pure_bind, PMF.pure_map]
    dsimp only [sF3, sF2, sF1, sF0, mk, stA]
  have hstep2 : Machine.closeEval ((E.handle (.inl (1, .eval []))).run (mk sF1)) =
      PMF.pure (none, mk sF2) := by
    rw [execMachine_handle_inl_of_notMem _ _ _ _ h1n, Machine.closeEval_map]
    dsimp only [IdealFunctionality.toProtocol, fvoprf, fvoprfOnInput, StateT.run, mk, sF1, sF2, sF0]
    rw [Machine.closeEval_sample]
    simp only [show (1 : Fin 2) ≠ 0 by decide, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure]
    exact PMF.pure_map _ _
  have hstep3 : Machine.closeEval ((E.handle (.inr (.inr .readClientMsg))).run (mk sF2)) =
      PMF.pure (Sum.inr (.clientMsg (some (0, ()))), mk sF2) := by
    rw [execMachine_handle_inr, Machine.closeEval_map]
    let M := corruptRouter ({0} : Finset (Fin 2))
      ((fvoprf (Key := Unit) (fun _ => pure ()) (fun _ => 0)).toProtocol κ ({0} : Finset (Fin 2)))
    let stF2 : M.State := sF2
    change PMF.map (fun x :
        (RoutedNetR (VOPRFOutput Unit Unit) (PlainVOPRFNetR Unit Unit Unit Unit) ×
          (liftAdversary (n := 2) (In := VOPRFInput)
            (Out := VOPRFOutput Unit Unit) (deliverOnceSim κ {0})).State) × M.State =>
        (x.1.1, (x.1.2, x.2)))
      (Machine.closeEval (M.runFrom
        (pure (Sum.inr (PlainVOPRFNetR.clientMsg (some (0, ()))), stA)) stF2)) = _
    rw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]; rfl
  have hstep5 : Machine.closeEval ((E.handle (.inl (1, .poll))).run (mk sF3)) =
      PMF.pure (some (.value 0), mk sF3) := by
    rw [execMachine_handle_inl_of_notMem _ _ _ _ h1n, Machine.closeEval_map]
    dsimp only [IdealFunctionality.toProtocol, fvoprf, fvoprfOnInput, StateT.run, mk, sF3]
    rw [Machine.closeEval_sample]
    simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, Option.map_some, ProbComp.eval_pure]
    exact PMF.pure_map _ _
  have hpb : ∀ (a : E.State) (f : E.State → PMF Bool), (PMF.pure a).bind f = f a := PMF.pure_bind
  have hideal : (exec (fvoprf (fun _ => pure ()) (fun _ => 0)).toProtocol deliverOnceSim {0}
      (corruptServerEnv constZeroVOPRF [[]]) κ z).eval = PMF.pure true := by
    change Machine.closeEval (ProbOracleComp.sample E.init >>= fun st =>
      Prod.fst <$> E.runFrom (corruptServerEnv constZeroVOPRF [[]] κ z) st) = _
    rw [Machine.closeEval_bind, hinit, hpb, Machine.closeEval_map]
    dsimp only [corruptServerEnv, constZeroVOPRF, PlainVOPRFProtocol.sampleTargets]
    simp only [Machine.runFrom_bind, Machine.closeEval_bind, Machine.runFrom_sample,
      Machine.closeEval_sample, Machine.closeEval_map, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.pure_map, PMF.pure_bind, Machine.runFrom_query, hstep1,
      corruptServerEvalLoop, corruptServerRoundLoop, hstep2, hstep3, hstep4, hstep5,
      ↓reduceIte, Machine.runFrom_pure, Machine.closeEval_pure]
  rw [advantage, hreal, hideal]; simp [Game.advantage]

end Cslib.Crypto.Protocols.UC.VOPRF

end
