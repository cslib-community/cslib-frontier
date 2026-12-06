/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCJointStateCRS.SimCore
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Crypto.Protocols.SSP.Basic
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCJointStateCRS.Protocol
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation

/-!
# Shared-CRS Corrupt-Committer Simulation and Binding for `UCJointStateCRS`

This module proves exact `0`-error simulation for `0 ∈ C ∧ 1 ∈ C` (`eval_exec_jucCRS_corruptBoth`)
and unconditional straight-line extraction (`0 ∈ C ∧ 1 ∉ C`, `advantage_jucCRS_corruptCommitter_le`)
for `Cslib.Crypto.Protocols.UC.JointStateCRS.jucCRSProtocol F d m` against
`(fcom.multiSession (Fin m)).toProtocol` using `jucCRSSim` across all `m` sessions sharing one
CRS triple (#8377, #5293).

## Design

* For `0 ∈ C ∧ 1 ∈ C`, every party query is dropped and every channel query yields an idle/ack
  reply, preserving `JucCRSState.empty m` and the initial simulator state `(simInitCorrupt, fSt0)`.
* For `0 ∈ C ∧ 1 ∉ C`, a single shared non-DDH CRS (`t ≠ x * s`) extracts every session `j : Fin m`
  simultaneously via `dualModeExtract_eq_some_of_verify`. Overlength deliveries rejected by the
  simulator are quotiented on the real fixed-CRS machine via `normReal` and `overlengthCommit`,
  yielding pointwise advantage at most `(F.order (d κ))⁻¹ + 1 / 2 ^ κ`, independent of `m`.

## Model boundary

All theorems hold in this library's fixed-`m`, single-committer (`0 → 1`), single static corruption
set `C`, pull-based UC execution model with approximate exponent sampling
(`PrimeOrderGroupFamily.sampleExp`). Honest-committer DDH reductions (`0 ∉ C`) and strict-PPT
emulation certificates live in follow-up `UCJointStateCRS` modules (#8377).

## Main definitions

* `Cslib.Crypto.Protocols.UC.JointStateCRS.jucCRSSimWith`,
  `Cslib.Crypto.Protocols.UC.JointStateCRS.jucCRSSim` (from `SimCore`): unified shared-CRS
  simulator.

## Main results

* `Cslib.Crypto.Protocols.UC.JointStateCRS.eval_exec_jucCRS_corruptBoth`: exact `0`-error PMF
  simulation when both committer `0` and receiver `1` are corrupted (`0 ∈ C ∧ 1 ∈ C`),
  independent of `m`.
* `Cslib.Crypto.Protocols.UC.JointStateCRS.advantage_jucCRS_corruptCommitter_le`: unconditional
  pointwise advantage bound `(F.order (d κ))⁻¹ + 1 / 2 ^ κ` against the dummy adversary when
  `0 ∈ C ∧ 1 ∉ C`, independent of `m`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.JointStateCRS

open Probability
open Cslib.Crypto Cslib.Crypto.Protocols.UC
open JointStateCRSInternal
open scoped ENNReal NNReal

private theorem mk_slot_eq {sl : JucCRSSlot} {rc : CRSReceiverState} (hr : sl.receiver = rc) :
    ({ committer := sl.committer, receiver := rc } : JucCRSSlot) = sl := by
  cases sl; cases hr; rfl

private theorem mk_slot_committer_eq {sl : JucCRSSlot}
    {cm : CommitterState CRSCommitMsg CRSOpenMsg} (hc : sl.committer = cm) :
    ({ committer := cm, receiver := sl.receiver } : JucCRSSlot) = sl := by
  cases sl; cases hc; rfl

private theorem sanitize_simInitCorrupt (F : PrimeOrderGroupFamily) (desc : F.Desc) {m : ℕ}
    (x s t : ZMod (F.order desc)) :
    sanitizeJucCRSSimState (elemLenBound F desc) (F.order desc)
        (simInitCorrupt F desc m x s t) =
      simInitCorrupt F desc m x s t := by
  have hx : x.val % F.order desc = x.val := Nat.mod_eq_of_lt x.val_lt
  have hs : s.val % F.order desc = s.val := Nat.mod_eq_of_lt s.val_lt
  have hcEnc : ∀ g, clampWord (elemLenBound F desc) (F.encode desc g) = F.encode desc g :=
    fun g => clampWord_of_le (length_encode_le_elemLenBound F desc g)
  have hslots : (fun _ : Fin m => sanitizeJucCRSSimSlot (elemLenBound F desc) (F.order desc) {}) =
      fun _ => ({} : JucCRSSimSlot) := by
    funext _; simp only [sanitizeJucCRSSimSlot, Option.map_none]
  simp only [sanitizeJucCRSSimState, simInitCorrupt, crsOfExponents, hx, hs, hcEnc, hslots]

/-! ### Case 1: Both parties corrupted (`0 ∈ C ∧ 1 ∈ C`) -/

private noncomputable def CorruptBothStep (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) {m : ℕ}
    (κ : ℕ) (C : Finset (Fin 2)) (x s t : ℕ)
    (q : (Fin 2 × SubSessionInput (Fin m) CommitmentInput) ⊕ JucCRSRoutedQ m)
    (st : JucCRSState m) : Prop :=
  let desc := d κ
  let qOrd := F.order desc
  let crs := crsOfExponents F desc x s t
  let stS0 := simInitCorrupt F desc m (x : ZMod qOrd) (s : ZMod qOrd) (t : ZMod qOrd)
  let fSt0 : MultiSessionState 2 (Fin m) CommitmentState :=
    { secParam := κ, corrupted := C, sessions := fun _ => none }
  let f₁ := fun q st =>
    Machine.closeEval (((jucFixedCRSMachine F desc m crs κ C).handle q).run st)
  let f₂ := fun q st => Machine.closeEval
    (((execMachine (fcom.multiSession (Fin m)).toProtocol (jucCRSSim F d m) κ C).handle
      q).run st)
  (∀ a st', (a, st') ∈ (f₁ q st).support → st' = JucCRSState.empty m) ∧
  (f₁ q st).map (fun (a, _) => (a, (stS0, fSt0))) = f₂ q (stS0, fSt0)

private theorem corruptBoth_pure_step {F : PrimeOrderGroupFamily} {d : ℕ → F.Desc} {m κ : ℕ}
    {C : Finset (Fin 2)} {x s t : ℕ}
    {q : (Fin 2 × SubSessionInput (Fin m) CommitmentInput) ⊕ JucCRSRoutedQ m}
    {r : JucCRSExecSpec m q}
    (hr : Machine.closeEval (((jucFixedCRSMachine F (d κ) m
        (crsOfExponents F (d κ) x s t) κ C).handle q).run (JucCRSState.empty m)) =
      PMF.pure (r, JucCRSState.empty m))
    (hi : Machine.closeEval (((execMachine (fcom.multiSession (Fin m)).toProtocol
        (jucCRSSim F d m) κ C).handle q).run
        (simInitCorrupt F (d κ) m (x : ZMod (F.order (d κ)))
          (s : ZMod (F.order (d κ))) (t : ZMod (F.order (d κ))),
          ({ secParam := κ, corrupted := C, sessions := fun _ => none } :
            MultiSessionState 2 (Fin m) CommitmentState))) =
      PMF.pure (r, (simInitCorrupt F (d κ) m (x : ZMod (F.order (d κ)))
          (s : ZMod (F.order (d κ))) (t : ZMod (F.order (d κ))),
          ({ secParam := κ, corrupted := C, sessions := fun _ => none } :
            MultiSessionState 2 (Fin m) CommitmentState)))) :
    CorruptBothStep F d κ C x s t q (JucCRSState.empty m) := by
  dsimp only [CorruptBothStep]
  refine ⟨fun a st' hmem => ?_, ?_⟩
  · have hmem' : (a, st') ∈ (PMF.pure (r, JucCRSState.empty m)).support := by
      erw [← hr]; exact hmem
    erw [PMF.mem_support_pure_iff] at hmem'
    exact (Prod.mk.inj hmem').2
  · exact (congrArg (PMF.map _) hr).trans ((PMF.pure_map _ _).trans hi.symm)

private theorem corruptBoth_commit_step (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) {m : ℕ}
    (κ : ℕ) {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∈ C)
    (x s t : ℕ) (j : Fin m) (cq : CRSCommitNetQ) :
    CorruptBothStep F d κ C x s t (.inr (.inr (.inl ⟨j, cq⟩))) (JucCRSState.empty m) := by
  have hsan : sanitizeJucCRSSimState (elemLenBound F (d κ)) (F.order (d κ))
      (simInitCorrupt F (d κ) m (x : ZMod (F.order (d κ))) (s : ZMod (F.order (d κ)))
        (t : ZMod (F.order (d κ)))) = _ := sanitize_simInitCorrupt F (d κ) _ _ _
  have hcomm : (JucCRSState.empty m j).committer = .idle := rfl
  have hrec : (JucCRSState.empty m j).receiver = .waiting := rfl
  have hupd : Function.update (JucCRSState.empty m) j {} = JucCRSState.empty m :=
    Function.update_eq_self j (JucCRSState.empty m)
  rcases cq with ⟨⟩ | ⟨⟩ | c | o
  · refine corruptBoth_pure_step (r := .inr (.inl (.commitMsg none))) ?_ ?_
    · simp only [jucFixedCRSMachine, jucFixedCRSMachineWith, fixedCRSMachineWith, StateT.run,
        JucCRSSlot.toPair, hcomm, hrec, JucCRSSlot.ofPair, hupd, Machine.closeEval_map,
        Machine.closeEval_pure, pmf_norm]
    · rw [closeEval_execIdeal_inr]
      simp only [jucCRSSim, jucCRSSimWith, StateT.run, hsan, h0, ↓reduceIte,
        evalMultiFcomSimProg_pure, pmf_norm]; rfl
  · refine corruptBoth_pure_step (r := .inr (.inl (.openMsg none))) ?_ ?_
    · simp only [jucFixedCRSMachine, jucFixedCRSMachineWith, fixedCRSMachineWith, StateT.run,
        JucCRSSlot.toPair, hcomm, hrec, JucCRSSlot.ofPair, hupd, Machine.closeEval_map,
        Machine.closeEval_pure, pmf_norm]
    · rw [closeEval_execIdeal_inr]
      simp only [jucCRSSim, jucCRSSimWith, StateT.run, hsan, h0, ↓reduceIte,
        evalMultiFcomSimProg_pure, pmf_norm]; rfl
  all_goals
    refine corruptBoth_pure_step (r := .inr (.inl .ack)) ?_ ?_
    · simp only [jucFixedCRSMachine, jucFixedCRSMachineWith, fixedCRSMachineWith, StateT.run, h1,
        ↓reduceIte, JucCRSSlot.ofPair_toPair, Function.update_eq_self, Machine.closeEval_map,
        Machine.closeEval_pure, pmf_norm]
    · rw [closeEval_execIdeal_inr]
      simp only [jucCRSSim, jucCRSSimWith, StateT.run, hsan, h1, ↓reduceIte,
        evalMultiFcomSimProg_pure, pmf_norm]; rfl

private theorem corruptBoth_net_step (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) {m : ℕ}
    (κ : ℕ) {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∈ C)
    (x s t : ℕ) (qNet : JucCRSRoutedQ m) :
    CorruptBothStep F d κ C x s t (.inr qNet) (JucCRSState.empty m) := by
  have hsan : sanitizeJucCRSSimState (elemLenBound F (d κ)) (F.order (d κ))
      (simInitCorrupt F (d κ) m (x : ZMod (F.order (d κ))) (s : ZMod (F.order (d κ)))
        (t : ZMod (F.order (d κ)))) = _ := sanitize_simInitCorrupt F (d κ) _ _ _
  have hwh : (simInitCorrupt F (d κ) m x s t).wh = (crsOfExponents F (d κ) x s t).h := rfl
  have hwu : (simInitCorrupt F (d κ) m x s t).wu = (crsOfExponents F (d κ) x s t).u := rfl
  have hwv : (simInitCorrupt F (d κ) m x s t).wv = (crsOfExponents F (d κ) x s t).v := rfl
  rcases qNet with ⟨i, req⟩ | ⟨j, cq⟩ | ⟨i, ⟨⟩⟩ | ⟨⟩
  · refine corruptBoth_pure_step (r := Sum.inl none) ?_ ?_
    · simp only [jucFixedCRSMachine, jucFixedCRSMachineWith, StateT.run, Machine.closeEval_pure]
    · rw [closeEval_execIdeal_inr]
      simp only [jucCRSSim, jucCRSSimWith, StateT.run, hsan, evalMultiFcomSimProg_pure, pmf_norm]
      rfl
  · exact corruptBoth_commit_step F d κ h0 h1 x s t j cq
  · by_cases hi : i ∈ C
    · refine corruptBoth_pure_step
        (r := Sum.inr (Sum.inr (Sum.inl (some (crsOfExponents F (d κ) x s t))))) ?_ ?_
      · simp only [jucFixedCRSMachine, jucFixedCRSMachineWith, StateT.run, hi, ↓reduceIte,
          clampCRS_crsOfExponents, Machine.closeEval_pure]
      · rw [closeEval_execIdeal_inr]
        simp only [jucCRSSim, jucCRSSimWith, StateT.run, hsan, hwh, hwu, hwv, hi, ↓reduceIte,
          evalMultiFcomSimProg_pure, pmf_norm]; rfl
    · refine corruptBoth_pure_step (r := Sum.inr (Sum.inr (Sum.inl none))) ?_ ?_
      · simp only [jucFixedCRSMachine, jucFixedCRSMachineWith, StateT.run, hi, ↓reduceIte,
          Machine.closeEval_pure]
      · rw [closeEval_execIdeal_inr]
        simp only [jucCRSSim, jucCRSSimWith, StateT.run, hsan, hi, ↓reduceIte,
          evalMultiFcomSimProg_pure, pmf_norm]; rfl
  · refine corruptBoth_pure_step
      (r := Sum.inr (Sum.inr (Sum.inr (crsOfExponents F (d κ) x s t)))) ?_ ?_
    · simp only [jucFixedCRSMachine, jucFixedCRSMachineWith, StateT.run,
        clampCRS_crsOfExponents, Machine.closeEval_pure]
    · rw [closeEval_execIdeal_inr]
      simp only [jucCRSSim, jucCRSSimWith, StateT.run, hsan, hwh, hwu, hwv,
        evalMultiFcomSimProg_pure, pmf_norm]; rfl

/-- Exact `0`-error simulation when both committer `0` and receiver `1` are corrupted,
even under approximate exponent sampling across any number `m` of sessions. -/
theorem eval_exec_jucCRS_corruptBoth (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) (m : ℕ)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∈ C)
    (Z : Environment 2 (SubSessionInput (Fin m) CommitmentInput) CommitmentOutput
      (JucCRSRoutedQ m) JucCRSRoutedR)
    (κ : ℕ) (z : List Bool) :
    (exec (jucCRSProtocol F d m) (dummyAdversary 2 _ _) C Z κ z).eval =
      (exec (fcom.multiSession (Fin m)).toProtocol (jucCRSSim F d m) C Z κ z).eval := by
  let desc := d κ
  let qOrd := F.order desc
  rw [exec_dummyAdversary, eval_exec_jucCRSProtocol_eq_bind_exponents, exec,
    eval_execIdeal_corrupt_eq_bind_exponents F d m κ h0]
  refine congrArg _ (funext fun x => congrArg _ (funext fun s => congrArg _ (funext fun t => ?_)))
  let stS0 := simInitCorrupt F desc m (x : ZMod qOrd) (s : ZMod qOrd) (t : ZMod qOrd)
  let fSt0 : MultiSessionState 2 (Fin m) CommitmentState :=
    { secParam := κ, corrupted := C, sessions := fun _ => none }
  rw [SSP.eval_run_eq_runWith_of_pure_init _ (JucCRSState.empty m) (ProbComp.eval_pure _)]
  let f₁ := fun q st => Machine.closeEval
    (((jucFixedCRSMachine F desc m (crsOfExponents F desc x s t) κ C).handle q).run st)
  let f₂ := fun q st => Machine.closeEval
    (((execMachine (fcom.multiSession (Fin m)).toProtocol (jucCRSSim F d m) κ C).handle q).run st)
  suffices hstep : ∀ q st, st = JucCRSState.empty m → CorruptBothStep F d κ C x s t q st from
    ProbOracleComp.runWith_map_fst_of_invariant f₁ f₂ (fun _ => (stS0, fSt0))
      (fun st => st = JucCRSState.empty m) (fun q st hs => (hstep q st hs).1)
      (fun q st hs => (hstep q st hs).2) (Z κ z) (JucCRSState.empty m) rfl
  intro q st hst; subst hst
  rcases q with ⟨i, req⟩ | qNet
  · have hi : i ∈ C := by fin_cases i <;> assumption
    refine corruptBoth_pure_step (r := none) ?_ (closeEval_execIdeal_inl_of_mem F d m κ hi req _ _)
    simp only [jucFixedCRSMachine, jucFixedCRSMachineWith, fixedCRSMachineWith, hi, ↓reduceIte,
      StateT.run, JucCRSSlot.ofPair_toPair, Function.update_eq_self, Machine.closeEval_map,
      Machine.closeEval_pure, pmf_norm]
  · exact corruptBoth_net_step F d κ h0 h1 x s t qNet

/-! ### Case 2: Corrupted committer, honest receiver (`0 ∈ C ∧ 1 ∉ C`) -/

/-- Canonical overlength commitment word used to quotient rejected overlength deliveries on the
real fixed-CRS machine: its first component exceeds `elemLenBound F desc`, so `dualModeVerify`
never accepts it. -/
private noncomputable def overlengthCommit (F : PrimeOrderGroupFamily) (desc : F.Desc) :
    CRSCommitMsg :=
  { c₁ := List.replicate (elemLenBound F desc + 1) false, c₂ := [] }

private theorem overlengthCommit_not_le (F : PrimeOrderGroupFamily) (desc : F.Desc) :
    ¬((overlengthCommit F desc).c₁.length ≤ elemLenBound F desc ∧
      (overlengthCommit F desc).c₂.length ≤ elemLenBound F desc) := by
  intro h; have h1 := h.1; simp only [overlengthCommit, List.length_replicate] at h1; omega

private theorem dualModeVerify_eq_false_of_overlength (F : PrimeOrderGroupFamily)
    (desc : F.Desc) (x s t : ZMod (F.order desc)) {c : CRSCommitMsg}
    (hlen : ¬(c.c₁.length ≤ elemLenBound F desc ∧ c.c₂.length ≤ elemLenBound F desc))
    (o : CRSOpenMsg) :
    dualModeVerify F desc (crsOfExponents F desc x s t) c o = false := by
  by_cases hv : dualModeVerify F desc (crsOfExponents F desc x s t) c o = true
  · have hc : c = dualModeCommit F desc (crsOfExponents F desc x s t) o.bit o.rand :=
      beq_iff_eq.mp (Bool.and_eq_true_iff.mp hv).2
    exact absurd (hc ▸ length_dualModeCommit_le F desc x s t o.bit o.rand) hlen
  · exact Bool.eq_false_iff.mpr hv

private theorem dualModeVerify_overlengthCommit_eq_false (F : PrimeOrderGroupFamily)
    (desc : F.Desc) (x s t : ZMod (F.order desc)) (o : CRSOpenMsg) :
    dualModeVerify F desc (crsOfExponents F desc x s t) (overlengthCommit F desc) o = false :=
  dualModeVerify_eq_false_of_overlength F desc x s t (overlengthCommit_not_le F desc) o

private noncomputable def normSlot (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (sl : JucCRSSlot) : JucCRSSlot :=
  { sl with
    receiver := match sl.receiver with
      | .committed c =>
        if decide (c.c₁.length ≤ elemLenBound F desc ∧ c.c₂.length ≤ elemLenBound F desc) then
          .committed c
        else .committed (overlengthCommit F desc)
      | other => other }

private noncomputable def normReal (F : PrimeOrderGroupFamily) (desc : F.Desc) {m : ℕ}
    (st : JucCRSState m) : JucCRSState m :=
  fun j => normSlot F desc (st j)

private theorem normSlot_idem (F : PrimeOrderGroupFamily) (desc : F.Desc) (sl : JucCRSSlot) :
    normSlot F desc (normSlot F desc sl) = normSlot F desc sl := by
  cases hr : sl.receiver with
  | waiting | opened _ => simp only [normSlot, hr]
  | committed c =>
    by_cases hv : c.c₁.length ≤ elemLenBound F desc ∧ c.c₂.length ≤ elemLenBound F desc
    · simp only [normSlot, hr, hv, and_self, decide_true, ↓reduceIte]
    · simp only [normSlot, hr, decide_eq_false hv, Bool.false_eq_true, ↓reduceIte,
        decide_eq_false (overlengthCommit_not_le F desc)]

private theorem normReal_idem (F : PrimeOrderGroupFamily) (desc : F.Desc) {m : ℕ}
    (st : JucCRSState m) : normReal F desc (normReal F desc st) = normReal F desc st :=
  funext fun j => normSlot_idem F desc (st j)

private theorem normReal_update (F : PrimeOrderGroupFamily) (desc : F.Desc) {m : ℕ}
    (st : JucCRSState m) (j : Fin m) (sl : JucCRSSlot) :
    normReal F desc (Function.update st j sl) =
      Function.update (normReal F desc st) j (normSlot F desc sl) := by
  funext k
  by_cases hk : k = j
  · subst hk; simp only [normReal, Function.update_self]
  · simp only [normReal, Function.update_of_ne hk]

private theorem normReal_committer (F : PrimeOrderGroupFamily) (desc : F.Desc) {m : ℕ}
    (st : JucCRSState m) (j : Fin m) : (normReal F desc st j).committer = (st j).committer := rfl

private noncomputable def FixedCRSQuotStep (F : PrimeOrderGroupFamily) (desc : F.Desc)
    {m : ℕ} (crs : CRSTriple) (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × SubSessionInput (Fin m) CommitmentInput) ⊕ JucCRSRoutedQ m)
    (st : JucCRSState m) : Prop :=
  let f₂ := fun q s => Machine.closeEval (((jucFixedCRSMachine F desc m crs κ C).handle q).run s)
  (f₂ q st).map (fun (a, s') => (a, normReal F desc s')) =
    (f₂ q (normReal F desc st)).map (fun (a, s') => (a, normReal F desc s'))

private theorem normStep_deliverCommit (F : PrimeOrderGroupFamily) (desc : F.Desc) {m : ℕ} (κ : ℕ)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C)
    (crs : CRSTriple) (j : Fin m) (c : CRSCommitMsg) (st : JucCRSState m) :
    FixedCRSQuotStep F desc crs κ C (.inr (.inr (.inl ⟨j, .deliverCommit c⟩))) st := by
  simp only [FixedCRSQuotStep, jucFixedCRSMachine, jucFixedCRSMachineWith, fixedCRSMachineWith,
    StateT.run, h1, h0, ↓reduceIte]
  cases hr : (st j).receiver with
  | waiting =>
    simp only [normReal, normSlot, hr, JucCRSSlot.toPair, JucCRSSlot.ofPair,
      Machine.closeEval_map, Machine.closeEval_pure, pmf_norm, normReal_update, normReal_idem]
  | committed c₀ =>
    by_cases hv : c₀.c₁.length ≤ elemLenBound F desc ∧ c₀.c₂.length ≤ elemLenBound F desc
    · have hnorm_rec : (normReal F desc st j).receiver = .committed c₀ := by
        simp only [normReal, normSlot, hr, hv, and_self, decide_true, ↓reduceIte]
      simp only [JucCRSSlot.toPair, hr, hnorm_rec, JucCRSSlot.ofPair, mk_slot_eq hr,
        mk_slot_eq hnorm_rec, Function.update_eq_self, Machine.closeEval_map,
        Machine.closeEval_pure, pmf_norm, normReal_idem]
    · have hnorm_rec : (normReal F desc st j).receiver = .committed (overlengthCommit F desc) := by
        simp only [normReal, normSlot, hr, decide_eq_false hv, Bool.false_eq_true, ↓reduceIte]
      simp only [JucCRSSlot.toPair, hr, hnorm_rec, JucCRSSlot.ofPair, mk_slot_eq hr,
        mk_slot_eq hnorm_rec, Function.update_eq_self, Machine.closeEval_map,
        Machine.closeEval_pure, pmf_norm, normReal_idem]
  | opened b =>
    have hnorm_rec : (normReal F desc st j).receiver = .opened b := by
      simp only [normReal, normSlot, hr]
    simp only [JucCRSSlot.toPair, hr, hnorm_rec, JucCRSSlot.ofPair, mk_slot_eq hr,
      mk_slot_eq hnorm_rec, Function.update_eq_self, Machine.closeEval_map, Machine.closeEval_pure,
      pmf_norm, normReal_idem]

private theorem normStep_deliverOpen (F : PrimeOrderGroupFamily) (desc : F.Desc) {m : ℕ} (κ : ℕ)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C)
    (x s t : ZMod (F.order desc)) (j : Fin m) (o : CRSOpenMsg) (st : JucCRSState m) :
    FixedCRSQuotStep F desc (crsOfExponents F desc x s t) κ C
      (.inr (.inr (.inl ⟨j, .deliverOpen o⟩))) st := by
  have hclamp : clampCRS (elemLenBound F desc) (crsOfExponents F desc x s t) =
      crsOfExponents F desc x s t := clampCRS_crsOfExponents F desc x s t
  simp only [FixedCRSQuotStep, jucFixedCRSMachine, jucFixedCRSMachineWith, fixedCRSMachineWith,
    StateT.run, h1, h0, decide_true, Bool.true_or, Bool.true_and, ↓reduceIte, hclamp]
  cases hr : (st j).receiver with
  | waiting | opened _ =>
    have hnorm_rec : (normReal F desc st j).receiver = (st j).receiver := by
      simp only [normReal, normSlot, hr]
    rw [hr] at hnorm_rec
    simp only [JucCRSSlot.toPair, hr, hnorm_rec, JucCRSSlot.ofPair, mk_slot_eq hr,
      mk_slot_eq hnorm_rec, Function.update_eq_self, Machine.closeEval_map,
      Machine.closeEval_pure, pmf_norm, normReal_idem]
  | committed c =>
    by_cases hv : c.c₁.length ≤ elemLenBound F desc ∧ c.c₂.length ≤ elemLenBound F desc
    · have hnorm_rec : (normReal F desc st j).receiver = .committed c := by
        simp only [normReal, normSlot, hr, hv, and_self, decide_true, ↓reduceIte]
      by_cases hver : dualModeVerify F desc (crsOfExponents F desc x s t) c o = true
      · simp only [JucCRSSlot.toPair, hr, hnorm_rec, hver, ↓reduceIte, JucCRSSlot.ofPair,
          Machine.closeEval_map, Machine.closeEval_pure, pmf_norm, normReal_update, normReal_idem,
          normReal_committer]
      · have hvF := Bool.eq_false_iff.mpr hver
        simp only [JucCRSSlot.toPair, hr, hnorm_rec, hvF, Bool.false_eq_true, ↓reduceIte,
          JucCRSSlot.ofPair, mk_slot_eq hr, mk_slot_eq hnorm_rec, Function.update_eq_self,
          Machine.closeEval_map, Machine.closeEval_pure, pmf_norm, normReal_idem]
    · have hnorm_rec : (normReal F desc st j).receiver = .committed (overlengthCommit F desc) := by
        simp only [normReal, normSlot, hr, decide_eq_false hv, Bool.false_eq_true, ↓reduceIte]
      have hvF₁ := dualModeVerify_eq_false_of_overlength F desc x s t hv o
      have hvF₂ := dualModeVerify_overlengthCommit_eq_false F desc x s t o
      simp only [JucCRSSlot.toPair, hr, hnorm_rec, hvF₁, hvF₂, Bool.false_eq_true, ↓reduceIte,
        JucCRSSlot.ofPair, mk_slot_eq hr, mk_slot_eq hnorm_rec, Function.update_eq_self,
        Machine.closeEval_map, Machine.closeEval_pure, pmf_norm, normReal_idem]

private theorem normStep_party (F : PrimeOrderGroupFamily) (desc : F.Desc) {m : ℕ} (κ : ℕ)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C) (crs : CRSTriple) (i : Fin 2)
    (ssid : Fin m) (inp : CommitmentInput) (st : JucCRSState m) :
    FixedCRSQuotStep F desc crs κ C (.inl ⟨i, ⟨ssid, inp⟩⟩) st := by
  dsimp only [FixedCRSQuotStep]
  by_cases hi : i ∈ C
  · simp only [jucFixedCRSMachine, jucFixedCRSMachineWith, fixedCRSMachineWith, hi, ↓reduceIte,
      StateT.run, JucCRSSlot.ofPair_toPair, Function.update_eq_self, Machine.closeEval_map,
      Machine.closeEval_pure, pmf_norm, normReal_idem]
  · have hi0 : i ≠ 0 := fun h => hi (h ▸ h0)
    cases inp with
    | commit _ | openCom =>
      simp only [jucFixedCRSMachine, jucFixedCRSMachineWith, fixedCRSMachineWith, hi, hi0,
        ↓reduceIte, StateT.run, JucCRSSlot.ofPair_toPair, Function.update_eq_self,
        Machine.closeEval_map, Machine.closeEval_pure, pmf_norm, normReal_idem]
    | query =>
      simp only [jucFixedCRSMachine, jucFixedCRSMachineWith, fixedCRSMachineWith, hi, hi0,
        ↓reduceIte, StateT.run, JucCRSSlot.toPair]
      cases hr : (st ssid).receiver with
      | waiting | opened _ =>
        have hnorm_rec : (normReal F desc st ssid).receiver = (st ssid).receiver := by
          simp only [normReal, normSlot, hr]
        rw [hr] at hnorm_rec
        simp only [hnorm_rec, JucCRSSlot.ofPair, mk_slot_eq hr, mk_slot_eq hnorm_rec,
          Function.update_eq_self, Machine.closeEval_map, Machine.closeEval_pure, pmf_norm,
          normReal_idem]
      | committed c =>
        by_cases hv : c.c₁.length ≤ elemLenBound F desc ∧ c.c₂.length ≤ elemLenBound F desc
        · have hnorm_rec : (normReal F desc st ssid).receiver = .committed c := by
            simp only [normReal, normSlot, hr, hv, and_self, decide_true, ↓reduceIte]
          simp only [hnorm_rec, JucCRSSlot.ofPair, mk_slot_eq hr, mk_slot_eq hnorm_rec,
            Function.update_eq_self, Machine.closeEval_map, Machine.closeEval_pure, pmf_norm,
            normReal_idem]
        · have hnorm_rec : (normReal F desc st ssid).receiver =
              .committed (overlengthCommit F desc) := by
            simp only [normReal, normSlot, hr, decide_eq_false hv, Bool.false_eq_true, ↓reduceIte]
          simp only [hnorm_rec, JucCRSSlot.ofPair, mk_slot_eq hr, mk_slot_eq hnorm_rec,
            Function.update_eq_self, Machine.closeEval_map, Machine.closeEval_pure, pmf_norm,
            normReal_idem]

private theorem eval_fixedCRS_eq_norm_corruptCommitter (F : PrimeOrderGroupFamily)
    (desc : F.Desc) (m κ : ℕ) {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C)
    (x s t : ZMod (F.order desc)) (prog : ProbOracleComp (JucCRSExecSpec m) Bool) :
    let crs := crsOfExponents F desc x s t
    ((jucFixedCRSMachine F desc m crs κ C).run prog).eval =
      (ProbOracleComp.runWith
        (fun q st => (Machine.closeEval (((jucFixedCRSMachine F desc m crs κ C).handle
          q).run st)).map (fun (a, st') => (a, normReal F desc st')))
        prog (JucCRSState.empty m)).map Prod.fst := by
  dsimp only
  let crs := crsOfExponents F desc x s t
  rw [SSP.eval_run_eq_runWith_of_pure_init _ (JucCRSState.empty m) (ProbComp.eval_pure _)]
  let f₂ := fun q st => Machine.closeEval (((jucFixedCRSMachine F desc m crs κ C).handle q).run st)
  let fNorm := fun q st => (f₂ q st).map (fun (a, st') => (a, normReal F desc st'))
  suffices hstep : ∀ q (st : JucCRSState m), FixedCRSQuotStep F desc crs κ C q st from
    ProbOracleComp.runWith_map_fst_of_invariant f₂ fNorm (normReal F desc) (fun _ => True)
      (fun _ _ _ _ _ _ => trivial) (fun q st _ => hstep q st) prog (JucCRSState.empty m) trivial
  intro q st
  rcases q with ⟨i, ⟨ssid, inp⟩⟩ | qNet
  · exact normStep_party F desc κ h0 crs i ssid inp st
  · rcases qNet with ⟨i, req⟩ | ⟨j, ⟨⟩ | ⟨⟩ | c | o⟩ | ⟨i, ⟨⟩⟩ | ⟨⟩
    · simp only [FixedCRSQuotStep, jucFixedCRSMachine, jucFixedCRSMachineWith, StateT.run,
        Machine.closeEval_pure, pmf_norm, normReal_idem]
    · simp only [FixedCRSQuotStep, jucFixedCRSMachine, jucFixedCRSMachineWith, fixedCRSMachineWith,
        StateT.run, JucCRSSlot.toPair]
      cases hcm : (st j).committer <;>
      · have hncm := (normReal_committer F desc st j).trans hcm
        simp only [hncm, JucCRSSlot.ofPair, mk_slot_committer_eq hcm, mk_slot_committer_eq hncm,
          Function.update_eq_self, Machine.closeEval_map, Machine.closeEval_pure, pmf_norm,
          normReal_idem]
    · simp only [FixedCRSQuotStep, jucFixedCRSMachine, jucFixedCRSMachineWith, fixedCRSMachineWith,
        StateT.run, JucCRSSlot.toPair]
      cases hcm : (st j).committer <;>
      · have hncm := (normReal_committer F desc st j).trans hcm
        simp only [hncm, JucCRSSlot.ofPair, mk_slot_committer_eq hcm, mk_slot_committer_eq hncm,
          Function.update_eq_self, Machine.closeEval_map, Machine.closeEval_pure, pmf_norm,
          normReal_idem]
    · exact normStep_deliverCommit F desc κ h0 h1 crs j c st
    · exact normStep_deliverOpen F desc κ h0 h1 x s t j o st
    · by_cases hi : i ∈ C <;>
        simp only [FixedCRSQuotStep, jucFixedCRSMachine, jucFixedCRSMachineWith, StateT.run, hi,
          ↓reduceIte, Machine.closeEval_pure, pmf_norm, normReal_idem]
    · simp only [FixedCRSQuotStep, jucFixedCRSMachine, jucFixedCRSMachineWith, StateT.run,
        Machine.closeEval_pure, pmf_norm, normReal_idem]

private def CorruptSlotInv (F : PrimeOrderGroupFamily) (desc : F.Desc) (x : ZMod (F.order desc))
    (wDelta : List Bool) (sl : JucCRSSimSlot) (cs : CommitmentState) : Prop :=
  let B := elemLenBound F desc
  sl.simCommit = none ∧ match sl.recState with
  | .waiting => cs = .idle ∧ sl.extracted = none
  | .committed (some c) =>
    c.c₁.length ≤ B ∧ c.c₂.length ≤ B ∧
      sl.extracted = dualModeExtract F desc x.val wDelta c ∧
      ∃ ph : CommitmentPhase, ph.opened = false ∧ ph.recDelivered = true ∧
        ph.openDelivered = false ∧ cs = .active (sl.extracted.getD false) ph
  | .committed none =>
    sl.extracted = none ∧ ∃ ph : CommitmentPhase, ph.opened = false ∧ ph.recDelivered = true ∧
      ph.openDelivered = false ∧ cs = .active false ph
  | .opened =>
    ∃ b : Bool, sl.extracted = some b ∧
      cs = .active b { opened := true, recDelivered := true, openDelivered := true }

private structure CorruptInv (F : PrimeOrderGroupFamily) (desc : F.Desc) {m : ℕ}
    (x s t : ZMod (F.order desc)) (stS : JucCRSSimState m)
    (fSt : MultiSessionState 2 (Fin m) CommitmentState) : Prop where
  hx : stS.x = x.val
  hs : stS.s = s.val
  hwh : stS.wh = (crsOfExponents F desc x s t).h
  hwu : stS.wu = (crsOfExponents F desc x s t).u
  hwv : stS.wv = (crsOfExponents F desc x s t).v
  hwDelta : stS.wDelta = (simInitCorrupt F desc m x s t).wDelta
  hslots : ∀ j : Fin m,
    CorruptSlotInv F desc x stS.wDelta (stS.slots j) ((fSt.sessions j).getD .idle)

private theorem CorruptInv.sanitize_eq {F : PrimeOrderGroupFamily} {desc : F.Desc} {m : ℕ}
    {x s t : ZMod (F.order desc)} {stS : JucCRSSimState m}
    {fSt : MultiSessionState 2 (Fin m) CommitmentState}
    (h : CorruptInv F desc x s t stS fSt) :
    sanitizeJucCRSSimState (elemLenBound F desc) (F.order desc) stS = stS := by
  have hx : stS.x % F.order desc = stS.x := h.hx ▸ Nat.mod_eq_of_lt x.val_lt
  have hs : stS.s % F.order desc = stS.s := h.hs ▸ Nat.mod_eq_of_lt s.val_lt
  have hcEnc : ∀ g, clampWord (elemLenBound F desc) (F.encode desc g) = F.encode desc g :=
    fun g => clampWord_of_le (length_encode_le_elemLenBound F desc g)
  have hslots : (fun j : Fin m =>
      sanitizeJucCRSSimSlot (elemLenBound F desc) (F.order desc) (stS.slots j)) = stS.slots := by
    funext j
    have hj := h.hslots j
    rcases sl : stS.slots j with ⟨sc, rState, ext⟩
    rw [sl] at hj
    have hsc : sc = none := hj.1; subst hsc
    rcases rState with _ | (_ | c) | _ <;> simp only [sanitizeJucCRSSimSlot, Option.map_none]
    obtain ⟨h1, h2, _⟩ := hj.2
    simp only [h1, h2, and_self, ↓reduceIte]
  have hwh : clampWord (elemLenBound F desc) stS.wh = stS.wh := by rw [h.hwh]; exact hcEnc _
  have hwu : clampWord (elemLenBound F desc) stS.wu = stS.wu := by rw [h.hwu]; exact hcEnc _
  have hwv : clampWord (elemLenBound F desc) stS.wv = stS.wv := by rw [h.hwv]; exact hcEnc _
  have hwDelta : clampWord (elemLenBound F desc) stS.wDelta = stS.wDelta := by
    rw [h.hwDelta]; exact hcEnc _
  dsimp only [sanitizeJucCRSSimState]
  rw [hx, hs, hwh, hwu, hwv, hwDelta, hslots]

private noncomputable def realSlotOfIdeal (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (sl : JucCRSSimSlot) (cs : CommitmentState) : JucCRSSlot :=
  { committer := .idle
    receiver := match sl.recState with
      | .waiting => .waiting
      | .committed (some c) => .committed c
      | .committed none => .committed (overlengthCommit F desc)
      | .opened => .opened (match cs with | .active b _ => b | .idle => false) }

private noncomputable def realOfIdeal (F : PrimeOrderGroupFamily) (desc : F.Desc) {m : ℕ}
    (st : JucCRSSimState m × MultiSessionState 2 (Fin m) CommitmentState) : JucCRSState m :=
  fun j => realSlotOfIdeal F desc (st.1.slots j) ((st.2.sessions j).getD .idle)

private theorem CorruptInv.normReal_realOfIdeal {F : PrimeOrderGroupFamily} {desc : F.Desc}
    {m : ℕ} {x s t : ZMod (F.order desc)} {stS : JucCRSSimState m}
    {fSt : MultiSessionState 2 (Fin m) CommitmentState}
    (hp : CorruptInv F desc x s t stS fSt) :
    normReal F desc (realOfIdeal F desc (stS, fSt)) = realOfIdeal F desc (stS, fSt) := by
  funext j
  have hslot := hp.hslots j
  dsimp only [CorruptSlotInv] at hslot
  rcases hsl : (stS.slots j).recState with _ | (_ | c) | _ <;> rw [hsl] at hslot
  · simp only [normReal, normSlot, realOfIdeal, realSlotOfIdeal, hsl]
  · simp only [normReal, normSlot, realOfIdeal, realSlotOfIdeal, hsl,
      decide_eq_false (overlengthCommit_not_le F desc), Bool.false_eq_true, ↓reduceIte]
  · obtain ⟨h1, h2, _⟩ := hslot.2
    simp only [normReal, normSlot, realOfIdeal, realSlotOfIdeal, hsl, h1, h2, and_self,
      decide_true, ↓reduceIte]
  · simp only [normReal, normSlot, realOfIdeal, realSlotOfIdeal, hsl]

private theorem CorruptInv.update_slot {F : PrimeOrderGroupFamily} {desc : F.Desc} {m : ℕ}
    {x s t : ZMod (F.order desc)} {stS : JucCRSSimState m}
    {fSt : MultiSessionState 2 (Fin m) CommitmentState}
    (hp : CorruptInv F desc x s t stS fSt) (j : Fin m) (sl' : JucCRSSimSlot)
    (cs' : CommitmentState) (hcs' : CorruptSlotInv F desc x stS.wDelta sl' cs') :
    CorruptInv F desc x s t { stS with slots := Function.update stS.slots j sl' }
      { fSt with sessions := Function.update fSt.sessions j (some cs') } :=
  { hp with
    hslots := fun k => by
      by_cases hk : k = j
      · subst hk; simp only [Function.update_self, Option.getD_some]; exact hcs'
      · simp only [Function.update_of_ne hk]; exact hp.hslots k }

private theorem realOfIdeal_update_slot (F : PrimeOrderGroupFamily) (desc : F.Desc) {m : ℕ}
    (stS : JucCRSSimState m) (fSt : MultiSessionState 2 (Fin m) CommitmentState)
    (j : Fin m) (sl' : JucCRSSimSlot) (cs' : CommitmentState) :
    realOfIdeal F desc
        ({ stS with slots := Function.update stS.slots j sl' },
          { fSt with sessions := Function.update fSt.sessions j (some cs') }) =
      Function.update (realOfIdeal F desc (stS, fSt)) j (realSlotOfIdeal F desc sl' cs') := by
  funext k
  by_cases hk : k = j
  · subst hk; simp only [realOfIdeal, Function.update_self, Option.getD_some]
  · simp only [realOfIdeal, Function.update_of_ne hk]

private theorem corrupt_sanitize_update {m : ℕ} (B q : ℕ) (stS : JucCRSSimState m) (j : Fin m)
    (sl' : JucCRSSimSlot) (hsan : sanitizeJucCRSSimState B q stS = stS)
    (hsl' : sanitizeJucCRSSimSlot B q sl' = sl') :
    sanitizeJucCRSSimState B q { stS with slots := Function.update stS.slots j sl' } =
      { stS with slots := Function.update stS.slots j sl' } := by
  have hid := sanitizeJucCRSSimState_update B q stS j sl'
  rw [hsan] at hid; rw [hid, hsl']

private noncomputable def CorruptCommitStep (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    {m : ℕ} (κ : ℕ) (C : Finset (Fin 2)) (x s t : ZMod (F.order (d κ)))
    (q : (Fin 2 × SubSessionInput (Fin m) CommitmentInput) ⊕ JucCRSRoutedQ m)
    (stS : JucCRSSimState m) (fSt : MultiSessionState 2 (Fin m) CommitmentState) : Prop :=
  let desc := d κ
  let crs := crsOfExponents F desc x s t
  let f₁ := fun q st => Machine.closeEval
    (((execMachine (fcom.multiSession (Fin m)).toProtocol (jucCRSSim F d m) κ C).handle
      q).run st)
  let fNorm := fun q st => (Machine.closeEval
    (((jucFixedCRSMachine F desc m crs κ C).handle q).run st)).map
      (fun (a, st') => (a, normReal F desc st'))
  (∀ a s', (a, s') ∈ (f₁ q (stS, fSt)).support → CorruptInv F desc x s t s'.1 s'.2) ∧
  (f₁ q (stS, fSt)).map (fun (a, s') => (a, realOfIdeal F desc s')) =
    fNorm q (realOfIdeal F desc (stS, fSt))

private theorem corruptCommit_pure_step {F : PrimeOrderGroupFamily} {d : ℕ → F.Desc}
    {m κ : ℕ} {C : Finset (Fin 2)} {x s t : ZMod (F.order (d κ))}
    {q : (Fin 2 × SubSessionInput (Fin m) CommitmentInput) ⊕ JucCRSRoutedQ m}
    {r : JucCRSExecSpec m q} {stS stS' : JucCRSSimState m}
    {fSt fSt' : MultiSessionState 2 (Fin m) CommitmentState}
    (hp' : CorruptInv F (d κ) x s t stS' fSt')
    (hi : Machine.closeEval (((execMachine (fcom.multiSession (Fin m)).toProtocol
        (jucCRSSim F d m) κ C).handle q).run (stS, fSt)) = PMF.pure (r, (stS', fSt')))
    (hr : (Machine.closeEval (((jucFixedCRSMachine F (d κ) m
        (crsOfExponents F (d κ) x s t) κ C).handle q).run
        (realOfIdeal F (d κ) (stS, fSt)))).map (fun (a, st') => (a, normReal F (d κ) st')) =
      PMF.pure (r, realOfIdeal F (d κ) (stS', fSt'))) :
    CorruptCommitStep F d κ C x s t q stS fSt := by
  dsimp only [CorruptCommitStep]
  rw [hi, hr, ← Machine.closeEval_pure]
  exact Machine.closeEval_pure_step hp' rfl

private theorem corruptStep_party_receiverReply (F : PrimeOrderGroupFamily) (desc : F.Desc)
    {m : ℕ} {x s t : ZMod (F.order desc)} {stS : JucCRSSimState m}
    {fSt : MultiSessionState 2 (Fin m) CommitmentState}
    (hp : CorruptInv F desc x s t stS fSt) (req : SubSessionInput (Fin m) CommitmentInput) :
    (match req.input, (realOfIdeal F desc (stS, fSt) req.ssid).receiver with
      | .query, .waiting => none
      | .query, .committed _ => some .receipt
      | .query, .opened b => some (.opened b)
      | _, _ => none) =
      (((fSt.sessions req.ssid).getD .idle).stepInput 0 1 req.input).1 := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rcases req.input with b | _ | _
  · rfl
  · rfl
  · have hslot := hp.hslots req.ssid
    dsimp only [CorruptSlotInv] at hslot
    rcases hsl : (stS.slots req.ssid).recState with _ | (_ | c) | _ <;> rw [hsl] at hslot
    · obtain ⟨_, hcs, _⟩ := hslot
      simp only [realOfIdeal, realSlotOfIdeal, hsl, ValComState.stepInput,
        ValComState.receiverView, hcs, h10, ↓reduceIte]
    · obtain ⟨_, _, ph, _, hphR, hphOD, hcs⟩ := hslot
      simp only [realOfIdeal, realSlotOfIdeal, hsl, ValComState.stepInput,
        ValComState.receiverView, hcs, h10, hphR, hphOD, Bool.false_eq_true, ↓reduceIte]
    · obtain ⟨_, _, _, _, ph, _, hphR, hphOD, hcs⟩ := hslot
      simp only [realOfIdeal, realSlotOfIdeal, hsl, ValComState.stepInput,
        ValComState.receiverView, hcs, h10, hphR, hphOD, Bool.false_eq_true, ↓reduceIte]
    · obtain ⟨_, b', _, hcs⟩ := hslot
      simp only [realOfIdeal, realSlotOfIdeal, hsl, ValComState.stepInput,
        ValComState.receiverView, hcs, h10, ↓reduceIte]

private theorem corruptStep_party (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) {m : ℕ} (κ : ℕ)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C)
    (x s t : ZMod (F.order (d κ))) (i : Fin 2) (req : SubSessionInput (Fin m) CommitmentInput)
    (stS : JucCRSSimState m) (fSt : MultiSessionState 2 (Fin m) CommitmentState)
    (hp : CorruptInv F (d κ) x s t stS fSt) :
    CorruptCommitStep F d κ C x s t (.inl (i, req)) stS fSt := by
  by_cases hi0 : i = 0
  · subst hi0
    refine corruptCommit_pure_step hp (closeEval_execIdeal_inl_of_mem F d m κ h0 req stS fSt) ?_
    simp only [jucFixedCRSMachine, jucFixedCRSMachineWith, fixedCRSMachineWith, h0, ↓reduceIte,
      StateT.run, JucCRSSlot.ofPair_toPair, Function.update_eq_self, Machine.closeEval_map,
      Machine.closeEval_pure, pmf_norm, hp.normReal_realOfIdeal]
  · have hi1 : i = 1 := by omega
    subst hi1
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have hst2 : ∀ cs : CommitmentState, (cs.stepInput 0 1 req.input).2 = cs := fun cs => by
      rcases req.input with b | _ | _ <;> rfl
    let nextSess := Function.update fSt.sessions req.ssid
      (some (((fSt.sessions req.ssid).getD .idle).stepInput 0 1 req.input).2)
    have hcsEq : ∀ k, (({ fSt with sessions := nextSess }).sessions k).getD .idle =
        (fSt.sessions k).getD .idle := fun k => by
      by_cases hk : k = req.ssid
      · subst hk; cases hs : fSt.sessions req.ssid <;>
          simp only [nextSess, Function.update_self, hst2, hs, Option.getD_some, Option.getD_none]
      · simp only [nextSess, Function.update_of_ne hk]
    have hinv' : CorruptInv F (d κ) x s t stS { fSt with sessions := nextSess } :=
      { hp with hslots := fun k => by rw [hcsEq k]; exact hp.hslots k }
    have hrealUpd : realOfIdeal F (d κ) (stS, { fSt with sessions := nextSess }) =
        realOfIdeal F (d κ) (stS, fSt) := by funext k; simp only [realOfIdeal, hcsEq k]
    have hreply := corruptStep_party_receiverReply F (d κ) hp req
    refine corruptCommit_pure_step hinv'
      (closeEval_execIdeal_inl_of_notMem F d m κ h1 req stS fSt) ?_
    dsimp only [nextSess] at hrealUpd
    erw [hrealUpd]
    rcases hinp : req.input with b | _ | _
    · simp only [jucFixedCRSMachine, jucFixedCRSMachineWith, fixedCRSMachineWith, h1, h10,
        ↓reduceIte, StateT.run, ValComState.stepInput]
      rw [hinp]
      simp only [JucCRSSlot.ofPair_toPair, Function.update_eq_self, Machine.closeEval_map,
        Machine.closeEval_pure, pmf_norm, hp.normReal_realOfIdeal]
    · simp only [jucFixedCRSMachine, jucFixedCRSMachineWith, fixedCRSMachineWith, h1, h10,
        ↓reduceIte, StateT.run, ValComState.stepInput]
      rw [hinp]
      simp only [JucCRSSlot.ofPair_toPair, Function.update_eq_self, Machine.closeEval_map,
        Machine.closeEval_pure, pmf_norm, hp.normReal_realOfIdeal]
    · rw [hinp] at hreply
      simp only [jucFixedCRSMachine, jucFixedCRSMachineWith, fixedCRSMachineWith, h1, h10,
        ↓reduceIte, StateT.run, JucCRSSlot.toPair]
      rw [hinp]
      cases hrv : (realOfIdeal F (d κ) (stS, fSt) req.ssid).receiver <;>
      · simp only [hrv] at hreply
        simp only [← hreply, JucCRSSlot.ofPair, mk_slot_eq hrv, Function.update_eq_self,
          Machine.closeEval_map, Machine.closeEval_pure, pmf_norm, hp.normReal_realOfIdeal]

private theorem corruptStep_deliverCommit_waiting (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    {m : ℕ} (κ : ℕ) {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C)
    (x s t : ZMod (F.order (d κ))) (j : Fin m) (c : CRSCommitMsg) (stS : JucCRSSimState m)
    (fSt : MultiSessionState 2 (Fin m) CommitmentState) (hp : CorruptInv F (d κ) x s t stS fSt)
    (hrec : (stS.slots j).recState = .waiting) :
    CorruptCommitStep F d κ C x s t (.inr (.inr (.inl ⟨j, .deliverCommit c⟩))) stS fSt := by
  have hsan := hp.sanitize_eq
  have hslot := hp.hslots j
  dsimp only [CorruptSlotInv] at hslot
  rw [hrec] at hslot
  obtain ⟨hsc, hcs, _⟩ := hslot
  let validLen :=
    decide (c.c₁.length ≤ elemLenBound F (d κ) ∧ c.c₂.length ≤ elemLenBound F (d κ))
  let ext := if validLen then dualModeExtract F (d κ) stS.x stS.wDelta c else none
  let sl' : JucCRSSimSlot :=
    { stS.slots j with
      recState := .committed (if validLen then some c else none), extracted := ext }
  let cs' : CommitmentState := .active (ext.getD false)
    { opened := false, recDelivered := true, openDelivered := false }
  have hslot' : CorruptSlotInv F (d κ) x stS.wDelta sl' cs' := by
    by_cases hv : validLen = true
    · obtain ⟨hc1, hc2⟩ := of_decide_eq_true hv
      simp only [CorruptSlotInv, sl', cs', hv, ↓reduceIte, ext, hp.hx, hc1, hc2, true_and]
      exact ⟨hsc, _, rfl, rfl, rfl, rfl⟩
    · simp only [CorruptSlotInv, sl', cs', hv, Bool.false_eq_true, ↓reduceIte, ext,
        Option.getD_none]
      exact ⟨hsc, trivial, _, rfl, rfl, rfl, rfl⟩
  have hinv' := hp.update_slot j sl' cs' hslot'
  have hsan' : sanitizeJucCRSSimState (elemLenBound F (d κ)) (F.order (d κ))
      { stS with slots := Function.update stS.slots j sl' } =
      { stS with slots := Function.update stS.slots j sl' } := by
    refine corrupt_sanitize_update _ _ stS j sl' hsan ?_
    simp only [sanitizeJucCRSSimSlot, sl', hsc, Option.map_none]
    by_cases hv : validLen = true <;> simp only [hv, Bool.false_eq_true, ↓reduceIte]
    have := of_decide_eq_true hv; simp only [this, and_self, ↓reduceIte]
  dsimp only [sl', cs', ext, validLen] at hsan' hinv'
  refine corruptCommit_pure_step (r := Sum.inr (Sum.inl PlainNetR.ack))
    (by simpa only [ValComState.committed] using hinv') ?_ ?_
  · rw [closeEval_execIdeal_inr]
    dsimp only [jucCRSSim, jucCRSSimWith, StateT.run]
    rw [hsan, hrec]; simp only [h0, h1, ↓reduceIte]
    rw [evalMultiFcomSimProg_bind, evalMultiFcomSimProg_query_inl_of_mem κ h0 j]
    simp only [hcs, ValComState.stepInput, ValComState.committed, ↓reduceIte, pmf_norm]
    rw [evalMultiFcomSimProg_bind, evalMultiFcomSimProg_query_inr]
    simp only [ValComState.stepBackdoor, ValComState.applyDeliverCommit, evalMultiFcomSimProg_pure,
      Function.update_idem, Function.update_self, Option.getD_some, pmf_norm, hsan']
    rfl
  · simp only [jucFixedCRSMachine, jucFixedCRSMachineWith, fixedCRSMachineWith, StateT.run, h0, h1,
      ↓reduceIte, realOfIdeal, realSlotOfIdeal, hrec, JucCRSSlot.toPair, JucCRSSlot.ofPair,
      Machine.closeEval_map, Machine.closeEval_pure, pmf_norm, normReal_update,
      hp.normReal_realOfIdeal]
    have hnormSlot : normSlot F (d κ) { committer := .idle, receiver := .committed c } =
        realSlotOfIdeal F (d κ) sl' cs' := by
      dsimp only [sl']
      by_cases hv : validLen = true <;>
        (simp only [realSlotOfIdeal, hv, Bool.false_eq_true, ↓reduceIte];
          dsimp only [validLen] at hv; simp only [normSlot, hv, Bool.false_eq_true, ↓reduceIte])
    have hupd := realOfIdeal_update_slot F (d κ) stS fSt j sl' cs'
    dsimp only [sl', cs', ext, validLen] at hnormSlot hupd
    rw [hnormSlot, ← hupd]

private theorem corruptStep_deliverCommit (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) {m : ℕ}
    (κ : ℕ) {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C)
    (x s t : ZMod (F.order (d κ))) (j : Fin m) (c : CRSCommitMsg) (stS : JucCRSSimState m)
    (fSt : MultiSessionState 2 (Fin m) CommitmentState) (hp : CorruptInv F (d κ) x s t stS fSt) :
    CorruptCommitStep F d κ C x s t (.inr (.inr (.inl ⟨j, .deliverCommit c⟩))) stS fSt := by
  have hsan := hp.sanitize_eq
  have hslot := hp.hslots j
  dsimp only [CorruptSlotInv] at hslot
  rcases hrec : (stS.slots j).recState with _ | (_ | c₀) | _
  · exact corruptStep_deliverCommit_waiting F d κ h0 h1 x s t j c stS fSt hp hrec
  · have hrec0 : (realOfIdeal F (d κ) (stS, fSt) j).receiver =
        .committed (overlengthCommit F (d κ)) := by simp only [realOfIdeal, realSlotOfIdeal, hrec]
    refine corruptCommit_pure_step (r := Sum.inr (Sum.inl PlainNetR.ack)) hp ?_ ?_
    · rw [closeEval_execIdeal_inr]
      simp only [jucCRSSim, jucCRSSimWith, StateT.run, hsan, h1, hrec, ↓reduceIte,
        evalMultiFcomSimProg_pure, pmf_norm]; rfl
    · simp only [jucFixedCRSMachine, jucFixedCRSMachineWith, fixedCRSMachineWith, StateT.run,
        h1, ↓reduceIte, JucCRSSlot.toPair, hrec0, JucCRSSlot.ofPair, mk_slot_eq hrec0,
        Function.update_eq_self, Machine.closeEval_map, Machine.closeEval_pure, pmf_norm,
        hp.normReal_realOfIdeal]
  · have hrec0 : (realOfIdeal F (d κ) (stS, fSt) j).receiver = .committed c₀ := by
      simp only [realOfIdeal, realSlotOfIdeal, hrec]
    refine corruptCommit_pure_step (r := Sum.inr (Sum.inl PlainNetR.ack)) hp ?_ ?_
    · rw [closeEval_execIdeal_inr]
      simp only [jucCRSSim, jucCRSSimWith, StateT.run, hsan, h1, hrec, ↓reduceIte,
        evalMultiFcomSimProg_pure, pmf_norm]; rfl
    · simp only [jucFixedCRSMachine, jucFixedCRSMachineWith, fixedCRSMachineWith, StateT.run,
        h1, ↓reduceIte, JucCRSSlot.toPair, hrec0, JucCRSSlot.ofPair, mk_slot_eq hrec0,
        Function.update_eq_self, Machine.closeEval_map, Machine.closeEval_pure, pmf_norm,
        hp.normReal_realOfIdeal]
  · rw [hrec] at hslot
    obtain ⟨_, b₀, _, hcs0⟩ := hslot
    have hrec0 : (realOfIdeal F (d κ) (stS, fSt) j).receiver = .opened b₀ := by
      simp only [realOfIdeal, realSlotOfIdeal, hrec, hcs0]
    refine corruptCommit_pure_step (r := Sum.inr (Sum.inl PlainNetR.ack)) hp ?_ ?_
    · rw [closeEval_execIdeal_inr]
      simp only [jucCRSSim, jucCRSSimWith, StateT.run, hsan, h1, hrec, ↓reduceIte,
        evalMultiFcomSimProg_pure, pmf_norm]; rfl
    · simp only [jucFixedCRSMachine, jucFixedCRSMachineWith, fixedCRSMachineWith, StateT.run,
        h1, ↓reduceIte, JucCRSSlot.toPair, hrec0, JucCRSSlot.ofPair, mk_slot_eq hrec0,
        Function.update_eq_self, Machine.closeEval_map, Machine.closeEval_pure, pmf_norm,
        hp.normReal_realOfIdeal]

private theorem corruptStep_deliverOpen_accept (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    {m : ℕ} (κ : ℕ) {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C)
    (x s t : ZMod (F.order (d κ))) (ht : t ≠ x * s) (j : Fin m) (c : CRSCommitMsg)
    (o : CRSOpenMsg) (stS : JucCRSSimState m)
    (fSt : MultiSessionState 2 (Fin m) CommitmentState)
    (hp : CorruptInv F (d κ) x s t stS fSt) (hrec : (stS.slots j).recState = .committed (some c))
    (hver : dualModeVerify F (d κ) (crsOfExponents F (d κ) x s t) c o = true) :
    CorruptCommitStep F d κ C x s t (.inr (.inr (.inl ⟨j, .deliverOpen o⟩))) stS fSt := by
  have hslot := hp.hslots j
  dsimp only [CorruptSlotInv] at hslot
  rw [hrec] at hslot
  obtain ⟨hsc, _, _, hext, ph, _, hphR, _, hcs⟩ := hslot
  have hext' : (stS.slots j).extracted = some o.bit := by
    rw [hext, hp.hwDelta]
    exact dualModeExtract_eq_some_of_verify F (d κ) x s t ht c o hver
  let sl' : JucCRSSimSlot := { stS.slots j with recState := .opened }
  let cs' : CommitmentState :=
    .active o.bit { opened := true, recDelivered := true, openDelivered := true }
  have hinv' := hp.update_slot j sl' cs' ⟨hsc, o.bit, hext', rfl⟩
  have hsan' : sanitizeJucCRSSimState (elemLenBound F (d κ)) (F.order (d κ))
      { stS with slots := Function.update stS.slots j sl' } =
      { stS with slots := Function.update stS.slots j sl' } :=
    corrupt_sanitize_update _ _ stS j sl' hp.sanitize_eq
      (by simp only [sanitizeJucCRSSimSlot, sl', hsc, Option.map_none])
  dsimp only [sl', cs'] at hsan' hinv'
  rw [hext'] at hsan' hinv'
  rw [hp.hwh, hp.hwu, hp.hwv] at hsan'
  refine corruptCommit_pure_step (r := Sum.inr (Sum.inl PlainNetR.ack)) hinv' ?_ ?_
  · rw [closeEval_execIdeal_inr]
    dsimp only [jucCRSSim, jucCRSSimWith, StateT.run]
    rw [hp.sanitize_eq]
    simp only [hp.hwh, hp.hwu, hp.hwv, h0, h1, hrec, hver, hext', beq_self_eq_true, Bool.and_self,
      ↓reduceIte]
    rw [evalMultiFcomSimProg_bind, evalMultiFcomSimProg_query_inl_of_mem κ h0 j]
    simp only [hcs, ValComState.stepInput, ValComState.applyOpen, hext', Option.getD_some,
      ↓reduceIte, pmf_norm]
    rw [evalMultiFcomSimProg_bind, evalMultiFcomSimProg_query_inr]
    simp only [ValComState.stepBackdoor, ValComState.applyDeliverOpen, hphR, Bool.and_self,
      ↓reduceIte, evalMultiFcomSimProg_pure, Function.update_idem, Function.update_self,
      Option.getD_some, pmf_norm, hsan']
    rfl
  · have hrec0 : (realOfIdeal F (d κ) (stS, fSt) j).receiver = .committed c := by
      simp only [realOfIdeal, realSlotOfIdeal, hrec]
    have hcm0 : (realOfIdeal F (d κ) (stS, fSt) j).committer = .idle := rfl
    simp only [jucFixedCRSMachine, jucFixedCRSMachineWith, fixedCRSMachineWith, StateT.run, h0, h1,
      JucCRSSlot.toPair, hrec0, hcm0, decide_true, Bool.true_or, Bool.true_and,
      clampCRS_crsOfExponents, hver, ↓reduceIte, JucCRSSlot.ofPair, Machine.closeEval_map,
      Machine.closeEval_pure, pmf_norm]
    have hslotEq : realSlotOfIdeal F (d κ) sl' cs' =
        { committer := .idle, receiver := .opened o.bit } := rfl
    have hupd := realOfIdeal_update_slot F (d κ) stS fSt j sl' cs'
    rw [hslotEq] at hupd
    dsimp only [sl', cs'] at hupd
    rw [hext'] at hupd
    erw [← hupd, hinv'.normReal_realOfIdeal]

private theorem corruptStep_deliverOpen (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) {m : ℕ}
    (κ : ℕ) {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C)
    (x s t : ZMod (F.order (d κ))) (ht : t ≠ x * s) (j : Fin m) (o : CRSOpenMsg)
    (stS : JucCRSSimState m) (fSt : MultiSessionState 2 (Fin m) CommitmentState)
    (hp : CorruptInv F (d κ) x s t stS fSt) :
    CorruptCommitStep F d κ C x s t (.inr (.inr (.inl ⟨j, .deliverOpen o⟩))) stS fSt := by
  have hsan := hp.sanitize_eq
  rcases hrec : (stS.slots j).recState with _ | (_ | c) | _
  · have hrec0 : (realOfIdeal F (d κ) (stS, fSt) j).receiver = .waiting := by
      simp only [realOfIdeal, realSlotOfIdeal, hrec]
    refine corruptCommit_pure_step (r := Sum.inr (Sum.inl PlainNetR.ack)) hp ?_ ?_
    · rw [closeEval_execIdeal_inr]
      simp only [jucCRSSim, jucCRSSimWith, StateT.run, hsan, h1, hrec, ↓reduceIte,
        evalMultiFcomSimProg_pure, pmf_norm]; rfl
    · simp only [jucFixedCRSMachine, jucFixedCRSMachineWith, fixedCRSMachineWith, StateT.run,
        h1, ↓reduceIte, JucCRSSlot.toPair, hrec0, JucCRSSlot.ofPair, mk_slot_eq hrec0,
        Function.update_eq_self, Machine.closeEval_map, Machine.closeEval_pure, pmf_norm,
        hp.normReal_realOfIdeal]
  · have hf := dualModeVerify_overlengthCommit_eq_false F (d κ) x s t o
    have hrec0 : (realOfIdeal F (d κ) (stS, fSt) j).receiver =
        .committed (overlengthCommit F (d κ)) := by simp only [realOfIdeal, realSlotOfIdeal, hrec]
    refine corruptCommit_pure_step (r := Sum.inr (Sum.inl PlainNetR.ack)) hp ?_ ?_
    · rw [closeEval_execIdeal_inr]
      simp only [jucCRSSim, jucCRSSimWith, StateT.run, hsan, h0, h1, hrec, ↓reduceIte,
        evalMultiFcomSimProg_pure, pmf_norm]; rfl
    · simp only [jucFixedCRSMachine, jucFixedCRSMachineWith, fixedCRSMachineWith, StateT.run, h0,
        h1, ↓reduceIte, JucCRSSlot.toPair, hrec0, decide_true, Bool.true_or, Bool.true_and,
        clampCRS_crsOfExponents, hf, Bool.false_eq_true, JucCRSSlot.ofPair, mk_slot_eq hrec0,
        Function.update_eq_self, Machine.closeEval_map, Machine.closeEval_pure, pmf_norm,
        hp.normReal_realOfIdeal]
  · by_cases hver : dualModeVerify F (d κ) (crsOfExponents F (d κ) x s t) c o = true
    · exact corruptStep_deliverOpen_accept F d κ h0 h1 x s t ht j c o stS fSt hp hrec hver
    · have hvF := Bool.eq_false_iff.mpr hver
      have hrec0 : (realOfIdeal F (d κ) (stS, fSt) j).receiver = .committed c := by
        simp only [realOfIdeal, realSlotOfIdeal, hrec]
      refine corruptCommit_pure_step (r := Sum.inr (Sum.inl PlainNetR.ack)) hp ?_ ?_
      · rw [closeEval_execIdeal_inr]
        simp only [jucCRSSim, jucCRSSimWith, StateT.run, hsan, hp.hwh, hp.hwu, hp.hwv, h0, h1, hrec,
          hvF, Bool.false_and, Bool.false_eq_true, ↓reduceIte, evalMultiFcomSimProg_pure, pmf_norm]
        rfl
      · simp only [jucFixedCRSMachine, jucFixedCRSMachineWith, fixedCRSMachineWith, StateT.run, h0,
          h1, ↓reduceIte, JucCRSSlot.toPair, hrec0, decide_true, Bool.true_or, Bool.true_and,
          clampCRS_crsOfExponents, hvF, Bool.false_eq_true, JucCRSSlot.ofPair, mk_slot_eq hrec0,
          Function.update_eq_self, Machine.closeEval_map, Machine.closeEval_pure, pmf_norm,
          hp.normReal_realOfIdeal]
  · have hslot := hp.hslots j
    dsimp only [CorruptSlotInv] at hslot
    rw [hrec] at hslot
    obtain ⟨_, b₀, _, hcs0⟩ := hslot
    have hrec0 : (realOfIdeal F (d κ) (stS, fSt) j).receiver = .opened b₀ := by
      simp only [realOfIdeal, realSlotOfIdeal, hrec, hcs0]
    refine corruptCommit_pure_step (r := Sum.inr (Sum.inl PlainNetR.ack)) hp ?_ ?_
    · rw [closeEval_execIdeal_inr]
      simp only [jucCRSSim, jucCRSSimWith, StateT.run, hsan, h1, hrec, ↓reduceIte,
        evalMultiFcomSimProg_pure, pmf_norm]; rfl
    · simp only [jucFixedCRSMachine, jucFixedCRSMachineWith, fixedCRSMachineWith, StateT.run,
        h1, ↓reduceIte, JucCRSSlot.toPair, hrec0, JucCRSSlot.ofPair, mk_slot_eq hrec0,
        Function.update_eq_self, Machine.closeEval_map, Machine.closeEval_pure, pmf_norm,
        hp.normReal_realOfIdeal]

private theorem corruptStep_net (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) {m : ℕ} (κ : ℕ)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C)
    (x s t : ZMod (F.order (d κ))) (ht : t ≠ x * s) (qNet : JucCRSRoutedQ m)
    (stS : JucCRSSimState m) (fSt : MultiSessionState 2 (Fin m) CommitmentState)
    (hp : CorruptInv F (d κ) x s t stS fSt) :
    CorruptCommitStep F d κ C x s t (.inr qNet) stS fSt := by
  have hsan := hp.sanitize_eq
  have hclamp : clampCRS (elemLenBound F (d κ)) (crsOfExponents F (d κ) x s t) =
      crsOfExponents F (d κ) x s t := clampCRS_crsOfExponents F (d κ) x s t
  have hcm0 : ∀ j, (realOfIdeal F (d κ) (stS, fSt) j).committer = .idle := fun _ => rfl
  rcases qNet with ⟨i, req⟩ | ⟨j, ⟨⟩ | ⟨⟩ | c | o⟩ | ⟨i, ⟨⟩⟩ | ⟨⟩
  · refine corruptCommit_pure_step hp (r := Sum.inl none) ?_ ?_
    · rw [closeEval_execIdeal_inr]
      simp only [jucCRSSim, jucCRSSimWith, StateT.run, hsan, evalMultiFcomSimProg_pure, pmf_norm]
      rfl
    · simp only [jucFixedCRSMachine, jucFixedCRSMachineWith, StateT.run, Machine.closeEval_pure,
        pmf_norm, hp.normReal_realOfIdeal]
  · refine corruptCommit_pure_step hp (r := Sum.inr (Sum.inl (PlainNetR.commitMsg none))) ?_ ?_
    · rw [closeEval_execIdeal_inr]
      simp only [jucCRSSim, jucCRSSimWith, StateT.run, hsan, h0, ↓reduceIte,
        evalMultiFcomSimProg_pure, pmf_norm]; rfl
    · simp only [jucFixedCRSMachine, jucFixedCRSMachineWith, fixedCRSMachineWith, StateT.run,
        JucCRSSlot.toPair, hcm0 j, JucCRSSlot.ofPair, mk_slot_committer_eq (hcm0 j),
        Function.update_eq_self, Machine.closeEval_map, Machine.closeEval_pure, pmf_norm,
        hp.normReal_realOfIdeal]
  · refine corruptCommit_pure_step hp (r := Sum.inr (Sum.inl (PlainNetR.openMsg none))) ?_ ?_
    · rw [closeEval_execIdeal_inr]
      simp only [jucCRSSim, jucCRSSimWith, StateT.run, hsan, h0, ↓reduceIte,
        evalMultiFcomSimProg_pure, pmf_norm]; rfl
    · simp only [jucFixedCRSMachine, jucFixedCRSMachineWith, fixedCRSMachineWith, StateT.run,
        JucCRSSlot.toPair, hcm0 j, JucCRSSlot.ofPair, mk_slot_committer_eq (hcm0 j),
        Function.update_eq_self, Machine.closeEval_map, Machine.closeEval_pure, pmf_norm,
        hp.normReal_realOfIdeal]
  · exact corruptStep_deliverCommit F d κ h0 h1 x s t j c stS fSt hp
  · exact corruptStep_deliverOpen F d κ h0 h1 x s t ht j o stS fSt hp
  · by_cases hi : i ∈ C
    · refine corruptCommit_pure_step hp
        (r := Sum.inr (Sum.inr (Sum.inl (some (crsOfExponents F (d κ) x s t))))) ?_ ?_
      · rw [closeEval_execIdeal_inr]
        simp only [jucCRSSim, jucCRSSimWith, StateT.run, hsan, hp.hwh, hp.hwu, hp.hwv, hi,
          ↓reduceIte, evalMultiFcomSimProg_pure, pmf_norm]; rfl
      · simp only [jucFixedCRSMachine, jucFixedCRSMachineWith, StateT.run, hi, ↓reduceIte, hclamp,
          Machine.closeEval_pure, pmf_norm, hp.normReal_realOfIdeal]
    · refine corruptCommit_pure_step hp (r := Sum.inr (Sum.inr (Sum.inl none))) ?_ ?_
      · rw [closeEval_execIdeal_inr]
        simp only [jucCRSSim, jucCRSSimWith, StateT.run, hsan, hi, ↓reduceIte,
          evalMultiFcomSimProg_pure, pmf_norm]; rfl
      · simp only [jucFixedCRSMachine, jucFixedCRSMachineWith, StateT.run, hi, ↓reduceIte,
          Machine.closeEval_pure, pmf_norm, hp.normReal_realOfIdeal]
  · refine corruptCommit_pure_step hp
      (r := Sum.inr (Sum.inr (Sum.inr (crsOfExponents F (d κ) x s t)))) ?_ ?_
    · rw [closeEval_execIdeal_inr]
      simp only [jucCRSSim, jucCRSSimWith, StateT.run, hsan, hp.hwh, hp.hwu, hp.hwv,
        evalMultiFcomSimProg_pure, pmf_norm]; rfl
    · simp only [jucFixedCRSMachine, jucFixedCRSMachineWith, StateT.run, hclamp,
        Machine.closeEval_pure, pmf_norm, hp.normReal_realOfIdeal]

private theorem eval_ideal_eq_fixedCRS_corruptCommitter_of_ne (F : PrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (m κ : ℕ) {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C)
    (x s t : ZMod (F.order (d κ))) (ht : t ≠ x * s)
    (prog : ProbOracleComp (JucCRSExecSpec m) Bool) :
    (ProbOracleComp.runWith
        (fun q st => Machine.closeEval
          (((execMachine (fcom.multiSession (Fin m)).toProtocol (jucCRSSim F d m) κ C).handle
            q).run st))
        prog (simInitCorrupt F (d κ) m x s t,
          ({ secParam := κ, corrupted := C, sessions := fun _ => none } :
            MultiSessionState 2 (Fin m) CommitmentState))).map Prod.fst =
      ((jucFixedCRSMachine F (d κ) m (crsOfExponents F (d κ) x s t) κ C).run prog).eval := by
  let desc := d κ
  let crs := crsOfExponents F desc x s t
  rw [eval_fixedCRS_eq_norm_corruptCommitter F desc m κ h0 h1 x s t prog]
  let f₁ := fun q st => Machine.closeEval
    (((execMachine (fcom.multiSession (Fin m)).toProtocol (jucCRSSim F d m) κ C).handle q).run st)
  let fNorm := fun q st => (Machine.closeEval
    (((jucFixedCRSMachine F desc m crs κ C).handle q).run st)).map
      (fun (a, st') => (a, normReal F desc st'))
  let fSt0 : MultiSessionState 2 (Fin m) CommitmentState :=
    { secParam := κ, corrupted := C, sessions := fun _ => none }
  have hinit : CorruptInv F desc x s t (simInitCorrupt F desc m x s t) fSt0 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩
  suffices hstep : ∀ q (st : JucCRSSimState m × MultiSessionState 2 (Fin m) CommitmentState),
      CorruptInv F desc x s t st.1 st.2 → CorruptCommitStep F d κ C x s t q st.1 st.2 from
    (ProbOracleComp.runWith_map_fst_of_invariant f₁ fNorm (realOfIdeal F desc)
      (fun st => CorruptInv F desc x s t st.1 st.2) (fun q st hs => (hstep q st hs).1)
      (fun q st hs => (hstep q st hs).2) prog (simInitCorrupt F desc m x s t, fSt0) hinit).trans
      rfl
  intro q ⟨stS, fSt⟩ hp
  rcases q with ⟨i, req⟩ | qNet
  · exact corruptStep_party F d κ h0 h1 x s t i req stS fSt hp
  · exact corruptStep_net F d κ h0 h1 x s t ht qNet stS fSt hp

/-- Unconditional pointwise advantage bound against the dummy adversary when committer `0` is
corrupted and receiver `1` is honest: across any `m` sessions sharing one CRS and for any (even
unbounded) environment `Z` and auxiliary input `z`, distinguishing advantage is at most
`(F.order (d κ))⁻¹ + 1 / 2 ^ κ`, independent of `m`. -/
theorem advantage_jucCRS_corruptCommitter_le (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) (m : ℕ)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C)
    (Z : Environment 2 (SubSessionInput (Fin m) CommitmentInput) CommitmentOutput
      (JucCRSRoutedQ m) JucCRSRoutedR)
    (κ : ℕ) (z : List Bool) :
    advantage (jucCRSProtocol F d m) (fcom.multiSession (Fin m)).toProtocol
      (dummyAdversary 2 _ _) (jucCRSSim F d m) C Z κ z ≤
      (F.order (d κ) : ℝ≥0)⁻¹ + 1 / (2 : ℝ≥0) ^ κ := by
  let desc := d κ
  let qOrd := F.order desc
  rw [advantage, exec_dummyAdversary, eval_exec_jucCRSProtocol_eq_bind_exponents, exec,
    eval_execIdeal_corrupt_eq_bind_exponents F d m κ h0]
  let realG : ZMod qOrd → ZMod qOrd → ZMod qOrd → Game := fun x s t =>
    ((jucFixedCRSMachine F desc m (crsOfExponents F desc x s t) κ C).run (Z κ z)).eval
  let idealG : ZMod qOrd → ZMod qOrd → ZMod qOrd → Game := fun x s t =>
    (ProbOracleComp.runWith
      (fun q st => Machine.closeEval
        (((execMachine (fcom.multiSession (Fin m)).toProtocol (jucCRSSim F d m) κ C).handle
          q).run st))
      (Z κ z) (simInitCorrupt F desc m x s t,
        ({ secParam := κ, corrupted := C, sessions := fun _ => none } :
          MultiSessionState 2 (Fin m) CommitmentState))).map Prod.fst
  refine Game.advantage_bind_le_nnreal _ _ _ fun x => ?_
  refine Game.advantage_bind_le_nnreal _ _ _ fun s => ?_
  exact F.advantage_bind_sampleExp_of_eq_of_ne κ desc ((x : ZMod qOrd) * s)
    (realG (x : ZMod qOrd) (s : ZMod qOrd)) (idealG (x : ZMod qOrd) (s : ZMod qOrd))
    fun t ht =>
      (eval_ideal_eq_fixedCRS_corruptCommitter_of_ne F d m κ h0 h1 x s t ht (Z κ z)).symm

end Cslib.Crypto.Protocols.UC.JointStateCRS
