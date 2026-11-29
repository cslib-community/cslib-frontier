/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.Defs
public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Crypto.Game.FourHop
import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.Corrupted
import CslibFrontier.Crypto.Protocols.UC.HybridFunctionality
import CslibFrontier.Crypto.Protocols.UC.KernelIntertwine
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform

/-!
# Concrete DDH reduction lemma for all-honest UC Diffie–Hellman key exchange

This module proves the all-honest (`C = ∅`) concrete advantage bound `advantage_dh_le` for the
sampled-setup Diffie–Hellman key exchange of
`CslibFrontier/Crypto/Protocols/UC/Constructions/DHKeyExchange/Defs.lean`.

An explicit `PrimeOrderGroupFamily.DDHDistinguisher` `dhDistinguisher F A Z aux` embeds a
challenge tuple `(d, u, v, w)` as a constant private resource behind a four-flag
`HybridFunctionality` mirroring the all-honest protocol transcript and key. Two exact kernel
identities (`Machine.eval_run_eq_of_kernel`) identify:

1. `exec (dhReal F gen)` at `C = ∅` with the tuple world fed `(d, x₀ • g, x₁ • g, (x₀ * x₁) • g)`,
   where `d ← gen κ` and `x₀, x₁ ← F.sampleExp κ d`;
2. `exec (fkeGroup F gen).toProtocol` with `dhSim F` at `C = ∅` with the tuple world fed
   `(d, x₀ • g, x₁ • g, c • g)`, where `c` is drawn uniformly from `ZMod (F.order d)`.

Replacing each pair of fair-coin `sampleExp` draws by exact uniform draws via
`PrimeOrderGroupFamily.advantage_bind_sampleExp_pair_le` incurs `2 / 2 ^ κ` per side, giving
`advantage ≤ Game.advantage ddhRealGame ddhRandomGame + 4 / 2 ^ κ` with setup
`fun n => (gen n).eval`.

This is an original construction and concrete reduction lemma of this library adapted from Canetti
and Krawczyk (*Universally Composable Notions of Key Exchange and Secure Channels*, 2002) and
[KatzLindell2020], Construction 11.2, using sampled group parameters `gen`. It is a lemma, not yet
the computational emulation security statement: strict-PPT efficiency certificates and
`Computational.EmulatesOn` under `F.DDH (fun n => (gen n).eval)` are deferred to a stacked
follow-up PR (`feat/uc-dh-ke-ppt`, tracked under #8377 and #5293).

## Main definitions

* `Cslib.Crypto.Protocols.UC.dhDistinguisher`: explicit `PrimeOrderGroupFamily.DDHDistinguisher`
  built from any adversary `A`, environment `Z`, and auxiliary input `aux`.

## Main results

* `Cslib.Crypto.Protocols.UC.advantage_dh_le`: concrete all-honest distinguishing-advantage bound
  by the DDH advantage of `dhDistinguisher F A Z aux` under setup `fun n => (gen n).eval` plus
  `4 / 2 ^ κ`.

## References

* R. Canetti, H. Krawczyk, *Universally Composable Notions of Key Exchange and Secure Channels*,
  2002.
* [R. Canetti, *Universally Composable Security*][Canetti2020].
* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*, 3rd ed.][KatzLindell2020],
  Construction 11.2.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 10.5, Attack Game 10.6 (DDH).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open scoped NNReal

/-! ### Private all-honest tuple world -/

private structure DhTuple (F : DecodablePrimeOrderGroupFamily) : Type where
  desc : F.Desc
  share0 : List Bool
  share1 : List Bool
  key : List Bool

private def DhTuple.share {F : DecodablePrimeOrderGroupFamily} (t : DhTuple F) (i : Fin 2) :
    List Bool :=
  if i = 0 then t.share0 else t.share1

private abbrev DhTuplePort (F : DecodablePrimeOrderGroupFamily) : Unit → Type :=
  fun _ => DhTuple F

private structure DhFlags : Type where
  started0 : Bool := false
  started1 : Bool := false
  released0 : Bool := false
  released1 : Bool := false
  deriving DecidableEq, Repr

private def DhFlags.started (s : DhFlags) (i : Fin 2) : Bool :=
  if i = 0 then s.started0 else s.started1

private def DhFlags.setStarted (s : DhFlags) (i : Fin 2) : DhFlags :=
  if i = 0 then { s with started0 := true } else { s with started1 := true }

private def DhFlags.released (s : DhFlags) (i : Fin 2) : Bool :=
  if i = 0 then s.released0 else s.released1

private def DhFlags.setReleased (s : DhFlags) (i : Fin 2) : DhFlags :=
  if i = 0 then { s with released0 := true } else { s with released1 := true }

private def dhTupleChallenge (F : DecodablePrimeOrderGroupFamily) :
    HybridFunctionality 2 KeGroupInput (F.Desc ⊕ List Bool) DhNetQ (DhNetR F) (DhTuplePort F) where
  State := DhFlags
  init _ _ := pure {}
  onInput i x s := do
    let t ← ProbOracleComp.query (spec := DhTuplePort F) ()
    match x with
    | .params => pure (some (.inl t.desc), s)
    | .key =>
      let s₁ := s.setStarted i
      pure (if s₁.released (1 - i) then some (.inr t.key) else none, s₁)
  onBackdoor q s :=
    match q with
    | .inl () => do
      let t ← ProbOracleComp.query (spec := DhTuplePort F) ()
      pure (.inl (some t.desc), s)
    | .inr (.inl _) => pure (.inr (.inl none), s)
    | .inr (.inr (.leak i)) => do
      let t ← ProbOracleComp.query (spec := DhTuplePort F) ()
      pure (.inr (.inr (if s.started i then some (t.share i) else none)), s)
    | .inr (.inr (.release i)) =>
      pure (.inr (.inr none), if s.started i then s.setReleased i else s)

private abbrev tupleResource {F : DecodablePrimeOrderGroupFamily} (draw : ProbComp (DhTuple F)) :
    Machine OracleSpec.empty (DhTuplePort F) where
  State := DhTuple F
  init := draw
  handle _ t := pure (t, t)

private abbrev dhTupleWorld (F : DecodablePrimeOrderGroupFamily)
    (draw : ℕ → ProbComp (DhTuple F)) :
    Protocol 2 KeGroupInput (F.Desc ⊕ List Bool) DhNetQ (DhNetR F) :=
  (dhTupleChallenge F).close fun κ _ => tupleResource (draw κ)

private def answerTuple {F : DecodablePrimeOrderGroupFamily} {α : Type}
    (prog : ProbOracleComp (DhTuplePort F) α) (t : DhTuple F) : ProbComp α :=
  OracleComp.interpret (OracleComp.sumHandler ProbComp.unifFin fun _ => pure t) prog

private def dhTupleContext (F : DecodablePrimeOrderGroupFamily) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 KeGroupInput (F.Desc ⊕ List Bool) DhNetQ (DhNetR F) AdvQ AdvR)
    (Z : Environment 2 KeGroupInput (F.Desc ⊕ List Bool) AdvQ AdvR)
    (κ : ℕ) (aux : List Bool) : ProbOracleComp (DhTuplePort F) Bool :=
  (routeCorrupt ∅ ((dhTupleChallenge F).toMachine κ ∅)).link (absorbAdversary ∅ A Z κ aux)

private theorem tupleResource_runFrom {F : DecodablePrimeOrderGroupFamily} {α : Type}
    (draw : ProbComp (DhTuple F)) (prog : ProbOracleComp (DhTuplePort F) α) (t : DhTuple F) :
    (tupleResource draw).runFrom prog t =
      (fun a => (a, t)) <$> ProbOracleComp.sample (answerTuple prog t) := by
  induction prog using OracleComp.induction with
  | pure a => rfl
  | query_bind q cont ih =>
    simp only [PFunctor.FreeM.bind_eq_bind]
    rw [Machine.runFrom_bind, Machine.runFrom_call]
    simp only [answerTuple, OracleComp.interpret_bind, OracleComp.interpret_query,
      ProbOracleComp.sample_bind, map_bind]
    cases q with
    | inl k =>
      simp only [Machine.handler, OracleComp.sumHandler, StateT.run_lift, bind_assoc, pure_bind]
      exact congrArg (fun f => ProbOracleComp.sample (ProbComp.unifFin k) >>= f) (funext ih)
    | inr u =>
      simp only [Machine.handler, OracleComp.sumHandler, tupleResource, StateT.run,
        ProbOracleComp.sample_pure, pure_bind]
      exact ih t

private theorem exec_dhTupleWorld (F : DecodablePrimeOrderGroupFamily)
    (draw : ℕ → ProbComp (DhTuple F)) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 KeGroupInput (F.Desc ⊕ List Bool) DhNetQ (DhNetR F) AdvQ AdvR)
    (Z : Environment 2 KeGroupInput (F.Desc ⊕ List Bool) AdvQ AdvR)
    (κ : ℕ) (aux : List Bool) :
    exec (dhTupleWorld F draw) A ∅ Z κ aux =
      draw κ >>= fun t => answerTuple (dhTupleContext F A Z κ aux) t := by
  rw [HybridFunctionality.exec_close]
  simp only [Machine.run, Machine.link, Machine.closeProgram_bind, Machine.closeProgram_sample,
    dhTupleContext]
  refine congrArg (fun f => draw κ >>= f) (funext fun t => ?_)
  rw [tupleResource_runFrom, Functor.map_map]
  simp only [Machine.closeProgram_sample, id_map']

private noncomputable def dhRealTuple (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (κ : ℕ) : ProbComp (DhTuple F) := do
  let d ← gen κ
  let x0 ← F.sampleExp κ d
  let x1 ← F.sampleExp κ d
  return {
    desc := d
    share0 := shareWord F d x0
    share1 := shareWord F d x1
    key := F.encode d
      (((x0 : ZMod (F.order d)) * (x1 : ZMod (F.order d))) • F.generator d) }

private noncomputable def dhRandomTuple (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (κ : ℕ) : ProbComp (DhTuple F) := do
  let d ← gen κ
  let x0 ← F.sampleExp κ d
  let x1 ← F.sampleExp κ d
  let k ← uniformKey F d
  return {
    desc := d
    share0 := shareWord F d x0
    share1 := shareWord F d x1
    key := k }

/-! ### One-step equations for the tuple-world machine at `C = ∅` -/

private abbrev dhTupleMachine (F : DecodablePrimeOrderGroupFamily)
    (draw : ℕ → ProbComp (DhTuple F)) (κ : ℕ) :
    Machine OracleSpec.empty (execSpec 2 KeGroupInput (F.Desc ⊕ List Bool) DhRealQ (DhRealR F)) :=
  corruptRouter ∅ (dhTupleWorld F draw κ ∅)

private theorem dhTupleMachine_handle_params (F : DecodablePrimeOrderGroupFamily)
    (draw : ℕ → ProbComp (DhTuple F)) (κ : ℕ) (i : Fin 2) (fl : DhFlags) (t : DhTuple F) :
    ((dhTupleMachine F draw κ).handle (.inl (i, .params))).run (fl, t) =
      pure (some (.inl t.desc), (fl, t)) := by
  rw [corruptRouter_handle_inl_of_notMem _ _ (Finset.notMem_empty i)]; rfl

private theorem dhTupleMachine_handle_key (F : DecodablePrimeOrderGroupFamily)
    (draw : ℕ → ProbComp (DhTuple F)) (κ : ℕ) (i : Fin 2) (fl : DhFlags) (t : DhTuple F) :
    ((dhTupleMachine F draw κ).handle (.inl (i, .key))).run (fl, t) =
      let fl₁ := fl.setStarted i
      pure (if fl₁.released (1 - i) then some (.inr t.key) else none, (fl₁, t)) := by
  rw [corruptRouter_handle_inl_of_notMem _ _ (Finset.notMem_empty i)]; rfl

private theorem dhTupleMachine_handle_inr_inl (F : DecodablePrimeOrderGroupFamily)
    (draw : ℕ → ProbComp (DhTuple F)) (κ : ℕ) (i : Fin 2) (x : KeGroupInput) (fl : DhFlags)
    (t : DhTuple F) :
    ((dhTupleMachine F draw κ).handle (.inr (.inl (i, x)))).run (fl, t) =
      pure (.inl none, (fl, t)) := by
  rw [corruptRouter_handle_inr_inl_of_notMem _ _ (Finset.notMem_empty i)]; rfl

private theorem dhTupleMachine_handle_net_params (F : DecodablePrimeOrderGroupFamily)
    (draw : ℕ → ProbComp (DhTuple F)) (κ : ℕ) (fl : DhFlags) (t : DhTuple F) :
    ((dhTupleMachine F draw κ).handle (.inr (.inr (.inl ())))).run (fl, t) =
      pure (.inr (.inl (some t.desc)), (fl, t)) := by
  rw [corruptRouter_handle_inr_inr]; rfl

private theorem dhTupleMachine_handle_net_duplex (F : DecodablePrimeOrderGroupFamily)
    (draw : ℕ → ProbComp (DhTuple F)) (κ : ℕ) (a : RoutedNetQ 2 AuthInput DuplexBackdoor)
    (fl : DhFlags) (t : DhTuple F) :
    ((dhTupleMachine F draw κ).handle (.inr (.inr (.inr a)))).run (fl, t) =
      match a with
      | .inl _ => pure (.inr (.inr (.inl none)), (fl, t))
      | .inr (.leak i) =>
        pure (.inr (.inr (.inr (if fl.started i then some (t.share i) else none))), (fl, t))
      | .inr (.release i) =>
        pure (.inr (.inr (.inr none)), (if fl.started i then fl.setReleased i else fl, t)) := by
  rw [corruptRouter_handle_inr_inr]
  rcases a with ⟨i, x⟩ | ⟨i | i⟩ <;> rfl

/-! ### All-honest real world equals `dhTupleWorld F (dhRealTuple F gen)` -/

private structure RealEmptyInv (F : DecodablePrimeOrderGroupFamily) (p : DhState F)
    (d : DuplexState) : Prop where
  slotMsg : ∀ i : Fin 2, (d.get i).msg =
    if p.started i then some (shareWord F p.desc (p.exps.get i)) else none
  relImp : ∀ i : Fin 2, (d.get i).released = true → p.started i = true

private def realToTuple {F : DecodablePrimeOrderGroupFamily} (s : DhState F × DuplexState) :
    DhFlags × DhTuple F :=
  let (p, d) := s
  ({ started0 := p.started0
     started1 := p.started1
     released0 := d.slot0.released
     released1 := d.slot1.released },
   { desc := p.desc
     share0 := shareWord F p.desc p.exps.exp0
     share1 := shareWord F p.desc p.exps.exp1
     key := F.encode p.desc
       (((p.exps.exp0 : ZMod (F.order p.desc)) * (p.exps.exp1 : ZMod (F.order p.desc))) •
         F.generator p.desc) })

private theorem realEmpty_step (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc)
    (κ : ℕ) (q : (Fin 2 × KeGroupInput) ⊕ DhRealQ) (p : DhState F) (d : DuplexState)
    (hinv : RealEmptyInv F p d) :
    (PMF.pure (realToTuple (p, d))).bind
        (fun s₁ => Machine.closeEval (((dhTupleMachine F (dhRealTuple F gen) κ).handle q).run s₁)) =
      (Machine.closeEval (((dhRealMachine F gen κ ∅).handle q).run (p, d))).bind
        fun y => (PMF.pure (realToTuple y.2)).map fun s₁ => (y.1, s₁) := by
  rw [PMF.pure_bind]
  rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | ⟨⟨⟩ | a⟩⟩
  · have hi : i ∉ (∅ : Finset (Fin 2)) := Finset.notMem_empty i
    cases x with
    | params =>
      erw [dhTupleMachine_handle_params, dhRealMachine_handle_params _ _ _ _ hi,
        Machine.closeEval_pure, Machine.closeEval_pure, PMF.pure_bind, PMF.pure_map]
      rfl
    | key =>
      erw [dhTupleMachine_handle_key, dhRealMachine_handle_key _ _ _ _ hi,
        Machine.closeEval_pure, Machine.closeEval_pure, PMF.pure_bind, PMF.pure_map]
      apply congrArg PMF.pure
      have hmsg0 := hinv.slotMsg 0
      have hmsg1 := hinv.slotMsg 1
      have hrel0 := hinv.relImp 0
      have hrel1 := hinv.relImp 1
      have hk01 := deriveKey_shareWord F p.desc p.exps.exp0 p.exps.exp1
      have hk10 : deriveKey F p.desc p.exps.exp1 (shareWord F p.desc p.exps.exp0) =
          some (F.encode p.desc
            (((p.exps.exp0 : ZMod (F.order p.desc)) * (p.exps.exp1 : ZMod (F.order p.desc))) •
              F.generator p.desc)) := by
        rw [deriveKey_shareWord, mul_comm]
      rcases p with ⟨desc, exps, s0, s1⟩
      rcases d with ⟨sp, sl0, sl1⟩
      dsimp only [DhState.started, DhExps.get, DuplexState.get] at hmsg0 hmsg1 hrel0 hrel1 hk01 hk10
      match i with
      | 0 =>
        cases s0 <;> cases s1 <;> cases hr1 : sl1.released <;>
          simp_all only [realToTuple, dhRealKeyStep, DhFlags.setStarted, DhFlags.released,
            DhState.started, DhState.setStarted, DhExps.get, DuplexState.get, DuplexState.set,
            AuthSlot.read, AuthSlot.submit, Bool.not_false, Bool.not_true, Bool.false_eq_true,
            ↓reduceIte, Option.bind_none, Option.bind_some, forall_const, imp_false,
            Bool.not_eq_true, one_ne_zero, sub_zero] <;>
          rfl
      | 1 =>
        cases s0 <;> cases s1 <;> cases hr0 : sl0.released <;>
          simp_all only [realToTuple, dhRealKeyStep, DhFlags.setStarted, DhFlags.released,
            DhState.started, DhState.setStarted, DhExps.get, DuplexState.get, DuplexState.set,
            AuthSlot.read, AuthSlot.submit, Bool.not_false, Bool.not_true, Bool.false_eq_true,
            ↓reduceIte, Option.bind_none, Option.bind_some, forall_const, imp_false,
            Bool.not_eq_true, one_ne_zero, sub_self] <;>
          rfl
  · erw [dhTupleMachine_handle_inr_inl, dhRealMachine_handle_inr_inl, Machine.closeEval_pure,
      Machine.closeEval_pure, PMF.pure_bind, PMF.pure_map]
    rfl
  · erw [dhTupleMachine_handle_net_params, dhRealMachine_handle_net_params,
      Machine.closeEval_pure, Machine.closeEval_pure, PMF.pure_bind, PMF.pure_map]
    rfl
  · erw [dhTupleMachine_handle_net_duplex, dhRealMachine_handle_net_duplex]
    rcases a with ⟨i, x⟩ | ⟨i | i⟩
    · erw [Machine.closeEval_pure, Machine.closeEval_pure, PMF.pure_bind, PMF.pure_map]
      have h0 : DuplexState.routed (fun _ _ => true) ∅ (.inl (i, x)) d = (.inl none, d) := by
        simp only [DuplexState.routed, routeNet, Finset.notMem_empty, ↓reduceIte]; rfl
      rw [h0]
      rfl
    · erw [Machine.closeEval_pure, Machine.closeEval_pure, PMF.pure_bind, PMF.pure_map]
      have hmi := hinv.slotMsg i
      have hlk : DuplexState.routed (fun _ _ => true) ∅ (.inr (.leak i)) d =
          (.inr (d.get i).msg, d) := rfl
      rw [hlk, hmi]
      match i with
      | 0 => cases hs0 : p.started0 <;>
          simp only [realToTuple, DhFlags.started, DhTuple.share, DhState.started, DhExps.get,
            hs0, ↓reduceIte, Bool.false_eq_true] <;> rfl
      | 1 => cases hs1 : p.started1 <;>
          simp only [realToTuple, DhFlags.started, DhTuple.share, DhState.started, DhExps.get,
            hs1, ↓reduceIte, Bool.false_eq_true, one_ne_zero] <;> rfl
    · erw [Machine.closeEval_pure, Machine.closeEval_pure, PMF.pure_bind, PMF.pure_map]
      have hmi := hinv.slotMsg i
      have hrl : DuplexState.routed (fun _ _ => true) ∅ (.inr (.release i)) d =
          (.inr none, d.set i (d.get i).release) := rfl
      rw [hrl]
      match i, hmi with
      | 0, hmi =>
        cases hs0 : p.started0 <;>
          simp_all only [realToTuple, DhFlags.started, DhFlags.setReleased, DhState.started,
            DuplexState.get, DuplexState.set, AuthSlot.release, ↓reduceIte, Bool.false_eq_true,
            Option.isSome_none, Option.isSome_some] <;> rfl
      | 1, hmi =>
        cases hs1 : p.started1 <;>
          simp_all only [realToTuple, DhFlags.started, DhFlags.setReleased, DhState.started,
            DuplexState.get, DuplexState.set, AuthSlot.release, ↓reduceIte, Bool.false_eq_true,
            one_ne_zero, Option.isSome_none, Option.isSome_some] <;> rfl

private theorem realEmpty_keep (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc)
    (κ : ℕ) (q : (Fin 2 × KeGroupInput) ⊕ DhRealQ) (p : DhState F) (d : DuplexState)
    (hinv : RealEmptyInv F p d)
    (y : execSpec 2 KeGroupInput (F.Desc ⊕ List Bool) DhRealQ (DhRealR F) q ×
      (DhState F × DuplexState))
    (hy : y ∈ (Machine.closeEval (((dhRealMachine F gen κ ∅).handle q).run (p, d))).support) :
    RealEmptyInv F y.2.1 y.2.2 := by
  rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | ⟨⟨⟩ | a⟩⟩
  · have hi : i ∉ (∅ : Finset (Fin 2)) := Finset.notMem_empty i
    cases x with
    | params =>
      erw [dhRealMachine_handle_params _ _ _ _ hi, Machine.closeEval_pure] at hy
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy
      exact hinv
    | key =>
      erw [dhRealMachine_handle_key _ _ _ _ hi, Machine.closeEval_pure] at hy
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy
      have hmsg0 := hinv.slotMsg 0
      have hmsg1 := hinv.slotMsg 1
      have hrel0 := hinv.relImp 0
      have hrel1 := hinv.relImp 1
      refine ⟨fun k => ?_, fun k => ?_⟩ <;> fin_cases i <;> fin_cases k <;>
        cases hs0 : p.started0 <;> cases hs1 : p.started1 <;>
        simp_all [dhRealKeyStep, DhState.started, DhState.setStarted, DhExps.get,
          DuplexState.get, DuplexState.set, AuthSlot.submit]
  · erw [dhRealMachine_handle_inr_inl, Machine.closeEval_pure] at hy
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy
    exact hinv
  · erw [dhRealMachine_handle_net_params, Machine.closeEval_pure] at hy
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy
    exact hinv
  · erw [dhRealMachine_handle_net_duplex, Machine.closeEval_pure] at hy
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy
    have hrel0 : ∀ i : Fin 2, (d.get i).released = true → (d.get i).msg.isSome = true :=
      fun i h => by rw [hinv.slotMsg i, hinv.relImp i h]; rfl
    obtain ⟨hrel', hmsg', -, -, -⟩ := duplexRouted_props ∅ a d hrel0
    refine ⟨fun i => (hmsg' i (Finset.notMem_empty i)).trans (hinv.slotMsg i), fun i hr => ?_⟩
    have hm := hrel' i hr
    rw [hmsg' i (Finset.notMem_empty i), hinv.slotMsg i] at hm
    cases hs : p.started i <;> simp [hs] at hm
    rfl

private theorem eval_exec_dhReal_empty (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc)
    (Z : Environment 2 KeGroupInput (F.Desc ⊕ List Bool) DhRealQ (DhRealR F))
    (κ : ℕ) (aux : List Bool) :
    (exec (dhReal F gen) (dummyAdversary 2 _ _) ∅ Z κ aux).eval =
      (exec (dhTupleWorld F (dhRealTuple F gen)) (dummyAdversary 2 _ _) ∅ Z κ aux).eval := by
  rw [exec_dummyAdversary, exec_dummyAdversary]
  refine (Machine.eval_run_eq_of_kernel (dhTupleMachine F (dhRealTuple F gen) κ)
    (dhRealMachine F gen κ ∅)
    (fun s : DhState F × DuplexState => RealEmptyInv F s.1 s.2)
    (fun s : DhState F × DuplexState => PMF.pure (realToTuple s))
    (fun q (s : DhState F × DuplexState) hs => realEmpty_step F gen κ q s.1 s.2 hs)
    (fun q (s : DhState F × DuplexState) hs y hy => realEmpty_keep F gen κ q s.1 s.2 hs y hy)
    ?_ ?_ (Z κ aux)).symm
  · change ((dhRealTuple F gen κ >>= fun t => pure (({} : DhFlags), t)).eval) =
      (((fauthDuplex fun _ _ => true).init κ ∅ >>= fun d =>
        (dhProtocol F gen κ ∅).init >>= fun p => pure (p, d)).eval).bind
        fun s => PMF.pure (realToTuple s)
    simp only [dhRealTuple, fauthDuplex, dhProtocol, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.pure_bind, PMF.bind_bind]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun d _ => ?_
    refine Probability.PMF.bind_congr_on_support _ _ _ fun x0 _ => ?_
    refine Probability.PMF.bind_congr_on_support _ _ _ fun x1 _ => ?_
    apply congrArg PMF.pure
    simp only [realToTuple, shareWord_mod, ZMod.natCast_mod]
  · intro (s : DhState F × DuplexState) hs
    change s ∈ ((fauthDuplex fun _ _ => true).init κ ∅ >>= fun d =>
      (dhProtocol F gen κ ∅).init >>= fun p => pure (p, d)).eval.support at hs
    simp only [fauthDuplex, dhProtocol, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.bind_bind, PMF.pure_bind] at hs
    rcases (PMF.mem_support_bind_iff _ _ _).mp hs with ⟨d, -, hs⟩
    rcases (PMF.mem_support_bind_iff _ _ _).mp hs with ⟨x0, -, hs⟩
    rcases (PMF.mem_support_bind_iff _ _ _).mp hs with ⟨x1, -, hs⟩
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hs
    exact ⟨fun i => by fin_cases i <;> rfl,
      fun i h => by fin_cases i <;> simp [DuplexState.get] at h⟩

/-! ### All-honest ideal world equals `dhTupleWorld F (dhRandomTuple F gen)` -/

private structure IdealEmptyInv (F : DecodablePrimeOrderGroupFamily) (sim : DhSimState)
    (ke : KeGroupState F) : Prop where
  keySome : ke.ke.key.isSome = true
  emptyOfNone : sim.exps = none →
    sim.auth.slot0 = {} ∧ sim.auth.slot1 = {} ∧ ke.ke.out0 = false ∧ ke.ke.out1 = false
  expsLt : ∀ e, sim.exps = some e → e.exp0 < F.order ke.desc ∧ e.exp1 < F.order ke.desc
  relImp : ∀ i : Fin 2, (sim.auth.get i).released = true → (sim.auth.get i).msg.isSome = true
  slotMsg : ∀ i : Fin 2, (sim.auth.get i).msg.isSome = true →
    ke.req i = true ∧ ∀ e, sim.exps = some e →
      (sim.auth.get i).msg = some (shareWord F ke.desc (e.get i))
  outSync : ∀ j : Fin 2, ke.ke.out j = (sim.auth.get (1 - j)).released

private def idealToTuple {F : DecodablePrimeOrderGroupFamily} (e : DhExps)
    (s : DhSimState × KeGroupState F) : DhFlags × DhTuple F :=
  let (sim, ke) := s
  ({ started0 := ke.ke.req0
     started1 := ke.ke.req1
     released0 := sim.auth.slot0.released
     released1 := sim.auth.slot1.released },
   { desc := ke.desc
     share0 := shareWord F ke.desc e.exp0
     share1 := shareWord F ke.desc e.exp1
     key := ke.ke.key.getD [] })

private noncomputable def idealEmptyKernel (F : DecodablePrimeOrderGroupFamily) (κ : ℕ)
    (s : DhSimState × KeGroupState F) : PMF (DhFlags × DhTuple F) :=
  (dhResolveExps F κ s.2.desc s.1.exps).eval.map fun e => idealToTuple e s

private theorem idealEmpty_syncSlot {F : DecodablePrimeOrderGroupFamily} {κ : ℕ}
    {sim : DhSimState} {ke : KeGroupState F} {e : DhExps} (hinv : IdealEmptyInv F sim ke)
    (he : e ∈ (dhResolveExps F κ ke.desc sim.exps).eval.support) (i : Fin 2) :
    (dhSyncAuth F ∅ ke.toStatus e { sim.auth with secParam := κ }).get i =
      { msg := if ke.req i then some (shareWord F ke.desc (e.get i)) else none
        released := (sim.auth.get i).released } := by
  rw [dhSyncAuth_get]
  have hget : ({ sim.auth with secParam := κ } : DuplexState).get i = sim.auth.get i := by
    fin_cases i <;> rfl
  have hreqE : ke.toStatus.req i = ke.req i := by fin_cases i <;> rfl
  rw [hget, hreqE]
  simp only [Finset.notMem_empty, not_false_eq_true, true_and]
  rcases hsi : sim.auth.get i with ⟨m, r⟩
  cases m with
  | none => cases ke.req i <;> rfl
  | some w =>
    have hmsg : (sim.auth.get i).msg.isSome = true := by rw [hsi]; rfl
    obtain ⟨hreq, hval⟩ := hinv.slotMsg i hmsg
    have hw : w = shareWord F ke.desc (e.get i) := by
      cases hox : sim.exps with
      | none =>
        obtain ⟨hs0, hs1, -, -⟩ := hinv.emptyOfNone hox
        fin_cases i <;> simp [DuplexState.get, hs0, hs1] at hsi
      | some prev =>
        obtain rfl := eq_of_mem_support_dhResolveExps_some (hinv.expsLt prev hox) (hox ▸ he)
        exact Option.some.inj ((congrArg AuthSlot.msg hsi).symm.trans (hval e hox))
    simp only [hreq, ↓reduceIte, AuthSlot.submit, Option.isNone_some, Bool.false_and,
      Bool.false_eq_true, hw]

private theorem idealEmpty_flush_props {F : DecodablePrimeOrderGroupFamily} {ke : KeGroupState F}
    {e : DhExps} {auth₂ : DuplexState} (hks : ke.ke.key.isSome = true) :
    let ke' := (dhFlushBackdoor F ∅ ke.desc e auth₂).foldl
      (fun st b => (KeGroupState.backdoor F b st).2) ke
    ke'.desc = ke.desc ∧ ke'.ke.key = ke.ke.key ∧
      ke'.ke.req0 = ke.ke.req0 ∧ ke'.ke.req1 = ke.ke.req1 ∧
      ke'.ke.out0 = (ke.ke.out0 || auth₂.slot1.released) ∧
      ke'.ke.out1 = (ke.ke.out1 || auth₂.slot0.released) := by
  have h10 : (1 : Fin 2) - 0 = 1 := rfl
  have h11 : (1 : Fin 2) - 1 = 0 := rfl
  rcases Option.isSome_iff_exists.mp hks with ⟨k, hk⟩
  dsimp only [dhFlushBackdoor]
  simp only [h10, h11, Finset.notMem_empty, not_false_eq_true, true_and, ↓reduceIte,
    DuplexState.get, Fin.reduceEq]
  cases auth₂.slot1.released <;> cases auth₂.slot0.released <;>
    simp [KeGroupState.backdoor, KeState.backdoor, KeState.setOut, hk]

private theorem idealEmpty_step (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc)
    (κ : ℕ) (q : (Fin 2 × KeGroupInput) ⊕ DhRealQ) (sim : DhSimState) (ke : KeGroupState F)
    (hinv : IdealEmptyInv F sim ke) :
    (idealEmptyKernel F κ (sim, ke)).bind
        (fun s₁ =>
          Machine.closeEval (((dhTupleMachine F (dhRandomTuple F gen) κ).handle q).run s₁)) =
      (Machine.closeEval (((dhIdealMachine F gen κ ∅).handle q).run (sim, ke))).bind
        fun y => (idealEmptyKernel F κ y.2).map fun s₁ => (y.1, s₁) := by
  rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | ⟨⟨⟩ | a⟩⟩
  · have hi : i ∉ (∅ : Finset (Fin 2)) := Finset.notMem_empty i
    cases x with
    | params =>
      erw [dhIdealMachine_handle_inl_of_notMem _ _ _ _ hi, Machine.closeEval_pure, PMF.pure_bind]
      simp only [idealEmptyKernel, PMF.bind_map, PMF.map_comp, Function.comp_def,
        KeGroupState.input]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun e _ => ?_
      erw [dhTupleMachine_handle_params, Machine.closeEval_pure]; rfl
    | key =>
      erw [dhIdealMachine_handle_inl_of_notMem _ _ _ _ hi, Machine.closeEval_pure, PMF.pure_bind]
      have hdesc : (KeGroupState.input i .key ke).2.desc = ke.desc := rfl
      simp only [idealEmptyKernel, PMF.bind_map, PMF.map_comp, Function.comp_def, hdesc]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun e _ => ?_
      erw [dhTupleMachine_handle_key, Machine.closeEval_pure]
      apply congrArg PMF.pure
      have ho := hinv.outSync i
      rcases Option.isSome_iff_exists.mp hinv.keySome with ⟨k, hk⟩
      match i, ho with
      | 0, ho =>
        have h0 : ke.ke.out0 = sim.auth.slot1.released := ho
        cases hr : sim.auth.slot1.released <;>
          simp only [KeGroupState.input, KeState.input, KeState.setReq, KeState.out, idealToTuple,
            DhFlags.setStarted, DhFlags.released, hk, h0, hr, ↓reduceIte, Bool.false_eq_true,
            sub_zero, one_ne_zero, Option.getD_some] <;>
          rfl
      | 1, ho =>
        have h1 : ke.ke.out1 = sim.auth.slot0.released := ho
        cases hr : sim.auth.slot0.released <;>
          simp only [KeGroupState.input, KeState.input, KeState.setReq, KeState.out, idealToTuple,
            DhFlags.setStarted, DhFlags.released, hk, h1, hr, ↓reduceIte, Bool.false_eq_true,
            sub_self, one_ne_zero, Option.getD_some] <;>
          rfl
  · erw [dhIdealMachine_handle_inr_inl, Machine.closeEval_pure, PMF.pure_bind]
    simp only [idealEmptyKernel, PMF.bind_map, PMF.map_comp, Function.comp_def]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun e _ => ?_
    erw [dhTupleMachine_handle_inr_inl, Machine.closeEval_pure]; rfl
  · erw [dhIdealMachine_handle_net_params, Machine.closeEval_pure, PMF.pure_bind]
    simp only [idealEmptyKernel, PMF.bind_map, PMF.map_comp, Function.comp_def]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun e _ => ?_
    erw [dhTupleMachine_handle_net_params, Machine.closeEval_pure]; rfl
  · erw [dhIdealMachine_handle_net_duplex, idealEmptyKernel, PMF.bind_map, PMF.bind_map]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun e he => ?_
    obtain ⟨hl0, hl1⟩ := mem_support_dhResolveExps he
    dsimp only [Function.comp_apply]
    erw [dhTupleMachine_handle_net_duplex]
    let auth₁ : DuplexState :=
      dhSyncAuth F ∅ ke.toStatus e
        { secParam := κ, slot0 := sim.auth.slot0, slot1 := sim.auth.slot1 }
    have hs0 : auth₁.slot0 = {
        msg := if ke.ke.req0 then some (shareWord F ke.desc e.exp0) else none
        released := sim.auth.slot0.released } := idealEmpty_syncSlot hinv he 0
    have hs1 : auth₁.slot1 = {
        msg := if ke.ke.req1 then some (shareWord F ke.desc e.exp1) else none
        released := sim.auth.slot1.released } := idealEmpty_syncSlot hinv he 1
    have hrhsEq (a' : RoutedNetQ 2 AuthInput DuplexBackdoor) :
        (idealEmptyKernel F κ (dhIdealDuplexStep F κ ∅ a' e sim ke).2).map
            (fun s₁ => ((Sum.inr (Sum.inr (dhIdealDuplexStep F κ ∅ a' e sim ke).1) : DhRealR F),
              s₁)) =
          let r := DuplexState.routed (fun _ _ => true) ∅ a' auth₁
          PMF.pure (Sum.inr (Sum.inr r.1),
            { started0 := ke.ke.req0, started1 := ke.ke.req1,
              released0 := r.2.slot0.released, released1 := r.2.slot1.released },
            { desc := ke.desc, share0 := shareWord F ke.desc e.exp0,
              share1 := shareWord F ke.desc e.exp1, key := ke.ke.key.getD [] }) := by
      obtain ⟨hd, hk, hr0, hr1, -, -⟩ :=
        idealEmpty_flush_props (e := e)
          (auth₂ := (DuplexState.routed (fun _ _ => true) ∅ a' auth₁).2) hinv.keySome
      have hres : dhResolveExps F κ
          ((dhFlushBackdoor F ∅ ke.desc e
            (DuplexState.routed (fun _ _ => true) ∅ a' auth₁).2).foldl
            (fun st b => (KeGroupState.backdoor F b st).2) ke).desc (some e) = pure e := by
        rw [hd]; exact dhResolveExps_some_eq hl0 hl1
      change (idealEmptyKernel F κ (let r := DuplexState.routed (fun _ _ => true) ∅ a' auth₁
        let ke' := (dhFlushBackdoor F ∅ ke.desc e r.2).foldl
          (fun st b => (KeGroupState.backdoor F b st).2) ke
        ({ exps := some e, auth := r.2 }, ke'))).map _ = _
      dsimp only [idealEmptyKernel]
      erw [hres, ProbComp.eval_pure, PMF.pure_map, PMF.pure_map]
      apply congrArg PMF.pure
      dsimp only [idealToTuple]
      rw [hr0, hr1, hd, hk]
      rfl
    rcases a with ⟨i, x⟩ | ⟨i | i⟩
    · erw [Machine.closeEval_pure]
      refine Eq.trans ?_ (hrhsEq (.inl (i, x))).symm
      have hstep : DuplexState.routed (fun _ _ => true) ∅ (.inl (i, x)) auth₁ =
          (.inl none, auth₁) := by
        simp only [DuplexState.routed, routeNet, Finset.notMem_empty, ↓reduceIte]; rfl
      dsimp only
      rw [hstep, hs0, hs1]
      rfl
    · erw [Machine.closeEval_pure]
      refine Eq.trans ?_ (hrhsEq (.inr (.leak i))).symm
      have hstep : DuplexState.routed (fun _ _ => true) ∅ (.inr (.leak i)) auth₁ =
          (.inr (auth₁.get i).msg, auth₁) := rfl
      dsimp only
      rw [hstep]
      apply congrArg PMF.pure
      match i with
      | 0 =>
        simp only [DhFlags.started, DhTuple.share, DuplexState.get, ↓reduceIte, hs0, hs1]
        rfl
      | 1 =>
        simp only [DhFlags.started, DhTuple.share, DuplexState.get, one_ne_zero, ↓reduceIte,
          hs0, hs1]
        rfl
    · erw [Machine.closeEval_pure]
      refine Eq.trans ?_ (hrhsEq (.inr (.release i))).symm
      have hstep : DuplexState.routed (fun _ _ => true) ∅ (.inr (.release i)) auth₁ =
          (.inr none, auth₁.set i (auth₁.get i).release) := rfl
      dsimp only
      rw [hstep]
      apply congrArg PMF.pure
      match i with
      | 0 => cases hq0 : ke.ke.req0 <;>
          simp only [DhFlags.started, DhFlags.setReleased, DuplexState.get, DuplexState.set,
            AuthSlot.release, ↓reduceIte, Bool.false_eq_true, Option.isSome_none,
            Option.isSome_some, hs0, hs1, hq0] <;> rfl
      | 1 => cases hq1 : ke.ke.req1 <;>
          simp only [DhFlags.started, DhFlags.setReleased, DuplexState.get, DuplexState.set,
            AuthSlot.release, one_ne_zero, ↓reduceIte, Bool.false_eq_true, Option.isSome_none,
            Option.isSome_some, hs0, hs1, hq1] <;> rfl

private theorem idealEmpty_keep (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc)
    (κ : ℕ) (q : (Fin 2 × KeGroupInput) ⊕ DhRealQ) (sim : DhSimState) (ke : KeGroupState F)
    (hinv : IdealEmptyInv F sim ke)
    (y : execSpec 2 KeGroupInput (F.Desc ⊕ List Bool) DhRealQ (DhRealR F) q ×
      (DhSimState × KeGroupState F))
    (hy : y ∈ (Machine.closeEval (((dhIdealMachine F gen κ ∅).handle q).run (sim, ke))).support) :
    IdealEmptyInv F y.2.1 y.2.2 := by
  rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | ⟨⟨⟩ | a⟩⟩
  · have hi : i ∉ (∅ : Finset (Fin 2)) := Finset.notMem_empty i
    rw [dhIdealMachine_handle_inl_of_notMem _ _ _ _ hi] at hy
    erw [Machine.closeEval_pure] at hy
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy
    cases x with
    | params => exact hinv
    | key =>
      refine {
        keySome := by fin_cases i <;> exact hinv.keySome
        emptyOfNone := fun h => by
          obtain ⟨a, b, c, d⟩ := hinv.emptyOfNone h
          fin_cases i <;> exact ⟨a, b, c, d⟩
        expsLt := fun e he => by fin_cases i <;> exact hinv.expsLt e he
        relImp := hinv.relImp
        slotMsg := fun k hm => by
          obtain ⟨hreq, hval⟩ := hinv.slotMsg k hm
          refine ⟨?_, fun e he => ?_⟩
          · fin_cases i <;> fin_cases k <;>
              simp_all [KeGroupState.input, KeState.input, KeState.setReq, KeGroupState.req]
          · fin_cases i <;> exact hval e he
        outSync := fun j => by fin_cases i <;> fin_cases j <;> exact hinv.outSync _ }
  · erw [dhIdealMachine_handle_inr_inl, Machine.closeEval_pure] at hy
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy
    exact hinv
  · erw [dhIdealMachine_handle_net_params, Machine.closeEval_pure] at hy
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy
    exact hinv
  · rw [dhIdealMachine_handle_net_duplex] at hy
    rcases (PMF.mem_support_map_iff _ _ _).mp hy with ⟨e, he, rfl⟩
    obtain ⟨hl0, hl1⟩ := mem_support_dhResolveExps he
    dsimp only [dhIdealDuplexStep]
    set auth₁ := dhSyncAuth F ∅ ke.toStatus e { sim.auth with secParam := κ }
    set auth₂ := (DuplexState.routed (fun _ _ => true) ∅ a auth₁).2
    have hrel1 : ∀ i : Fin 2, (auth₁.get i).released = true → (auth₁.get i).msg.isSome = true := by
      intro i hr
      rw [idealEmpty_syncSlot hinv he i] at hr ⊢
      simp [(hinv.slotMsg i (hinv.relImp i hr)).1]
    obtain ⟨hrel2, hmsg2, -, hmonoR, -⟩ := duplexRouted_props ∅ a auth₁ hrel1
    obtain ⟨hd, hk, hr0, hr1, ho0, ho1⟩ :=
      idealEmpty_flush_props (e := e) (auth₂ := auth₂) hinv.keySome
    refine {
      keySome := by rw [hk]; exact hinv.keySome
      emptyOfNone := fun h => by simp at h
      expsLt := fun e' he' => by
        obtain rfl := Option.some.inj he'
        rw [hd]; exact ⟨hl0, hl1⟩
      relImp := hrel2
      slotMsg := fun i hm => by
        have hmi := hmsg2 i (Finset.notMem_empty i)
        rw [idealEmpty_syncSlot hinv he i] at hmi
        rw [hmi] at hm
        have hreq : ke.req i = true := by
          cases hri : ke.req i <;> simp [hri] at hm; rfl
        refine ⟨?_, fun e' he' => ?_⟩
        · fin_cases i <;> simpa only [KeGroupState.req, hr0, hr1] using hreq
        · obtain rfl := Option.some.inj he'
          rw [hmi, hreq, hd]; rfl
      outSync := fun j => by
        have hm0 : sim.auth.slot0.released = true → auth₂.slot0.released = true := fun h => by
          have : (auth₁.get 0).released = true := by rw [idealEmpty_syncSlot hinv he 0]; exact h
          exact hmonoR 0 this
        have hm1 : sim.auth.slot1.released = true → auth₂.slot1.released = true := fun h => by
          have : (auth₁.get 1).released = true := by rw [idealEmpty_syncSlot hinv he 1]; exact h
          exact hmonoR 1 this
        match j with
        | 0 =>
          have hs : ke.ke.out0 = sim.auth.slot1.released := hinv.outSync 0
          dsimp only [KeState.out, DuplexState.get]
          rw [ho0, hs]
          cases h1 : sim.auth.slot1.released <;> simp [hm1, h1]
        | 1 =>
          have hs : ke.ke.out1 = sim.auth.slot0.released := hinv.outSync 1
          dsimp only [KeState.out, DuplexState.get]
          rw [ho1, hs]
          cases h0 : sim.auth.slot0.released <;> simp [hm0, h0] }

private theorem eval_exec_dhIdeal_empty (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc)
    (Z : Environment 2 KeGroupInput (F.Desc ⊕ List Bool) DhRealQ (DhRealR F))
    (κ : ℕ) (aux : List Bool) :
    (exec (fkeGroup F gen).toProtocol (dhSim F) ∅ Z κ aux).eval =
      (exec (dhTupleWorld F (dhRandomTuple F gen)) (dummyAdversary 2 _ _) ∅ Z κ aux).eval := by
  rw [exec_dummyAdversary]
  refine (Machine.eval_run_eq_of_kernel (dhTupleMachine F (dhRandomTuple F gen) κ)
    (dhIdealMachine F gen κ ∅)
    (fun s : DhSimState × KeGroupState F => IdealEmptyInv F s.1 s.2)
    (idealEmptyKernel F κ)
    (fun q (s : DhSimState × KeGroupState F) hs => idealEmpty_step F gen κ q s.1 s.2 hs)
    (fun q (s : DhSimState × KeGroupState F) hs y hy => idealEmpty_keep F gen κ q s.1 s.2 hs y hy)
    ?_ ?_ (Z κ aux)).symm
  · change ((dhRandomTuple F gen κ >>= fun t => pure (({} : DhFlags), t)).eval) =
      (((fkeGroup F gen).init κ ∅ >>= fun ke =>
        (dhSim F κ ∅).init >>= fun sim => pure (sim, ke)).eval).bind (idealEmptyKernel F κ)
    simp only [dhRandomTuple, fkeGroup, dhSim, ↓reduceIte, idealEmptyKernel, dhResolveExps,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, PMF.bind_bind, PMF.map_bind,
      PMF.pure_map]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun d _ => ?_
    symm
    rw [PMF.bind_comm]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun x0 _ => ?_
    rw [PMF.bind_comm]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun x1 _ => ?_
    refine Probability.PMF.bind_congr_on_support _ _ _ fun k _ => ?_
    apply congrArg PMF.pure
    simp only [idealToTuple, shareWord_mod, Option.getD_some]
  · intro (s : DhSimState × KeGroupState F) hs
    change s ∈ ((fkeGroup F gen).init κ ∅ >>= fun ke =>
      (dhSim F κ ∅).init >>= fun sim => pure (sim, ke)).eval.support at hs
    simp only [fkeGroup, dhSim, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.bind_bind, PMF.pure_bind] at hs
    rcases (PMF.mem_support_bind_iff _ _ _).mp hs with ⟨d, -, hs⟩
    rcases (PMF.mem_support_bind_iff _ _ _).mp hs with ⟨k, -, hs⟩
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hs
    exact {
      keySome := rfl
      emptyOfNone := fun _ => ⟨rfl, rfl, rfl, rfl⟩
      expsLt := fun _ h => by simp at h
      relImp := fun i h => by fin_cases i <;> simp [DuplexState.get] at h
      slotMsg := fun i h => by fin_cases i <;> simp [DuplexState.get] at h
      outSync := fun j => by fin_cases j <;> rfl }

/-! ### Explicit DDH distinguisher and concrete advantage bound -/

/-- Explicit `PrimeOrderGroupFamily.DDHDistinguisher` built from adversary `A`, environment `Z`,
and auxiliary input `aux`: on challenge `(d, u, v, w)`, it encodes `(u, v, w)` as words and answers
every private resource query of the all-honest Diffie–Hellman tuple context with that tuple. -/
def dhDistinguisher (F : DecodablePrimeOrderGroupFamily) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 KeGroupInput (F.Desc ⊕ List Bool) DhNetQ (DhNetR F) AdvQ AdvR)
    (Z : Environment 2 KeGroupInput (F.Desc ⊕ List Bool) AdvQ AdvR)
    (aux : List Bool) : F.toPrimeOrderGroupFamily.DDHDistinguisher :=
  fun κ d u v w =>
    answerTuple (dhTupleContext F A Z κ aux)
      { desc := d, share0 := F.encode d u, share1 := F.encode d v, key := F.encode d w }

/-- **Concrete all-honest DDH reduction lemma.** For every `DecodablePrimeOrderGroupFamily` `F`,
every parameter sampler `gen : ℕ → ProbComp F.Desc`, every adversary `A`, every environment `Z`,
and every `(κ, aux)`, the all-honest (`C = ∅`) distinguishing advantage between `dhReal F gen` with
`A` and `(fkeGroup F gen).toProtocol` with `compSim (dhSim F) A` is at most the DDH distinguishing
advantage of `dhDistinguisher F A Z aux` under setup `fun n => (gen n).eval` plus `4 / 2 ^ κ`
(`2 / 2 ^ κ` per side from replacing two fair-coin `sampleExp` draws with exact uniform draws).

This is a concrete reduction lemma, not yet an asymptotic computational security theorem:
strict-PPT efficiency certificates and `Computational.EmulatesOn` under
`F.DDH (fun n => (gen n).eval)` are deferred to a stacked follow-up PR (`feat/uc-dh-ke-ppt`,
tracked under #8377 and #5293). -/
theorem advantage_dh_le (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc)
    {AdvQ AdvR : Type}
    (A : ExecAdversary 2 KeGroupInput (F.Desc ⊕ List Bool) DhNetQ (DhNetR F) AdvQ AdvR)
    (Z : Environment 2 KeGroupInput (F.Desc ⊕ List Bool) AdvQ AdvR)
    (κ : ℕ) (aux : List Bool) :
    advantage (dhReal F gen) (fkeGroup F gen).toProtocol A (compSim (dhSim F) A) ∅ Z κ aux ≤
      Game.advantage
        (F.toPrimeOrderGroupFamily.ddhRealGame (fun n => (gen n).eval)
          (dhDistinguisher F A Z aux) κ)
        (F.toPrimeOrderGroupFamily.ddhRandomGame (fun n => (gen n).eval)
          (dhDistinguisher F A Z aux) κ) +
        4 / 2 ^ κ := by
  have hrealEq : (exec (dhReal F gen) A ∅ Z κ aux).eval =
      (dhRealTuple F gen κ).eval.bind fun t =>
        (answerTuple (dhTupleContext F A Z κ aux) t).eval := by
    rw [exec_eq_exec_dummy (dhReal F gen) A ∅ Z κ aux, eval_exec_dhReal_empty,
      ← exec_eq_exec_dummy (dhTupleWorld F (dhRealTuple F gen)) A ∅ Z κ aux,
      exec_dhTupleWorld, ProbComp.eval_bind]
  have hidealEq : (exec (fkeGroup F gen).toProtocol (compSim (dhSim F) A) ∅ Z κ aux).eval =
      (dhRandomTuple F gen κ).eval.bind fun t =>
        (answerTuple (dhTupleContext F A Z κ aux) t).eval := by
    rw [exec_compSim (fkeGroup F gen).toProtocol (dhSim F) A ∅ Z κ aux, eval_exec_dhIdeal_empty,
      ← exec_eq_exec_dummy (dhTupleWorld F (dhRandomTuple F gen)) A ∅ Z κ aux,
      exec_dhTupleWorld, ProbComp.eval_bind]
  let ktuple (t : DhTuple F) : Game := (answerTuple (dhTupleContext F A Z κ aux) t).eval
  have hrealHop :
      Game.advantage (exec (dhReal F gen) A ∅ Z κ aux).eval
        (F.toPrimeOrderGroupFamily.ddhRealGame (fun n => (gen n).eval)
          (dhDistinguisher F A Z aux) κ) ≤ 2 / 2 ^ κ := by
    rw [hrealEq]
    have hlhs :
        (dhRealTuple F gen κ).eval.bind ktuple =
          (gen κ).eval.bind fun d =>
            (F.sampleExp κ d).eval.bind fun x0 =>
              (F.sampleExp κ d).eval.bind fun x1 =>
                ktuple {
                  desc := d
                  share0 := F.encode d ((x0 : ZMod (F.order d)) • F.generator d)
                  share1 := F.encode d ((x1 : ZMod (F.order d)) • F.generator d)
                  key := F.encode d
                    (((x0 : ZMod (F.order d)) * (x1 : ZMod (F.order d))) • F.generator d) } := by
      simp only [dhRealTuple, shareWord_eq_encode, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.bind_bind, PMF.pure_bind]
    have hrhs :
        F.toPrimeOrderGroupFamily.ddhRealGame (fun n => (gen n).eval)
            (dhDistinguisher F A Z aux) κ =
          (gen κ).eval.bind fun d =>
            (Probability.PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
              (Probability.PMF.uniformOfFintype (ZMod (F.order d))).bind fun β =>
                ktuple {
                  desc := d
                  share0 := F.encode d (α • F.generator d)
                  share1 := F.encode d (β • F.generator d)
                  key := F.encode d ((α * β) • F.generator d) } := by
      simp only [PrimeOrderGroupFamily.ddhRealGame, Game.withSetup, eval_ddhRealExperiment,
        dhDistinguisher]
      rfl
    change Game.advantage ((dhRealTuple F gen κ).eval.bind ktuple) _ ≤ _
    rw [hlhs, hrhs]
    exact Game.advantage_bind_le_nnreal (gen κ).eval _ _ fun d =>
      F.toPrimeOrderGroupFamily.advantage_bind_sampleExp_pair_le κ d fun α β =>
        ktuple {
          desc := d
          share0 := F.encode d (α • F.generator d)
          share1 := F.encode d (β • F.generator d)
          key := F.encode d ((α * β) • F.generator d) }
  have hidealHop :
      Game.advantage (exec (fkeGroup F gen).toProtocol (compSim (dhSim F) A) ∅ Z κ aux).eval
        (F.toPrimeOrderGroupFamily.ddhRandomGame (fun n => (gen n).eval)
          (dhDistinguisher F A Z aux) κ) ≤ 2 / 2 ^ κ := by
    rw [hidealEq]
    have hlhs :
        (dhRandomTuple F gen κ).eval.bind ktuple =
          (gen κ).eval.bind fun d =>
            (F.sampleExp κ d).eval.bind fun x0 =>
              (F.sampleExp κ d).eval.bind fun x1 =>
                (Probability.PMF.uniformOfFintype (ZMod (F.order d))).bind fun γ =>
                  ktuple {
                    desc := d
                    share0 := F.encode d ((x0 : ZMod (F.order d)) • F.generator d)
                    share1 := F.encode d ((x1 : ZMod (F.order d)) • F.generator d)
                    key := F.encode d (γ • F.generator d) } := by
      simp only [dhRandomTuple, uniformKey, shareWord_eq_encode, ProbComp.eval_bind,
        ProbComp.eval_pure, ProbComp.eval_uniform, PMF.bind_bind, PMF.pure_bind]
    have hrhs :
        F.toPrimeOrderGroupFamily.ddhRandomGame (fun n => (gen n).eval)
            (dhDistinguisher F A Z aux) κ =
          (gen κ).eval.bind fun d =>
            (Probability.PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
              (Probability.PMF.uniformOfFintype (ZMod (F.order d))).bind fun β =>
                (Probability.PMF.uniformOfFintype (ZMod (F.order d))).bind fun γ =>
                  ktuple {
                    desc := d
                    share0 := F.encode d (α • F.generator d)
                    share1 := F.encode d (β • F.generator d)
                    key := F.encode d (γ • F.generator d) } := by
      simp only [PrimeOrderGroupFamily.ddhRandomGame, Game.withSetup, eval_ddhRandomExperiment,
        dhDistinguisher]
      rfl
    change Game.advantage ((dhRandomTuple F gen κ).eval.bind ktuple) _ ≤ _
    rw [hlhs, hrhs]
    exact Game.advantage_bind_le_nnreal (gen κ).eval _ _ fun d =>
      F.toPrimeOrderGroupFamily.advantage_bind_sampleExp_pair_le κ d fun α β =>
        (Probability.PMF.uniformOfFintype (ZMod (F.order d))).bind fun γ =>
          ktuple {
            desc := d
            share0 := F.encode d (α • F.generator d)
            share1 := F.encode d (β • F.generator d)
            key := F.encode d (γ • F.generator d) }
  refine (Game.advantage_four_hop_le hrealHop hidealHop).trans_eq (NNReal.eq ?_)
  push_cast
  ring

end Cslib.Crypto.Protocols.UC
