/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.Advantage.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.BarIlanBeaver
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Concrete Security and Separations for `MPC.BarIlanBeaver`

This module equips `CslibFrontier/Crypto/Protocols/MPC/BarIlanBeaver.lean` with resource-indexed
`Game.SuccWithin` output-sum correctness, `0`-error `Game.IndistinguishableWithin` simulation
bounds (built atop `JointDistinguisher`, `jointIdealGame`, and `jointRealGame` from
`MPC.Advantage.Concrete`), and sharp concrete boundary separations.

## Scope

* **Ideal-oracle hybrid model without runtime bounds (`#5293`):**
  `invProtocol_indistinguishableWithin` and `divProtocol_indistinguishableWithin` hold in the
  memoryless `invWorld` hybrid model with the unrestricted `noncomputable` `ProbComp` simulators
  `invSim` and `divSim`; polynomial-time runtime certificates are out of scope (`#5293`).
* **Boundary conditions are sharp:**
  Every assumption (`∑ x ≠ 0` for `invProtocol`, `I ≠ Finset.univ` and `∑ b ≠ 0` for
  `divProtocol`, and nonzero denominator for cleared-denominator checking) is witnessed by a
  positive probability-`1` or `1 - |F|⁻¹` concrete distinguishing advantage, composing directly
  with `Game.SuccWithin.not_of_lt` and `Game.IndistinguishableWithin.not_of_lt`.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.BarIlanBeaver.invSumErrorGame`,
  `Cslib.Crypto.Protocols.MPC.BarIlanBeaver.invMulCheckErrorGame`,
  `Cslib.Crypto.Protocols.MPC.BarIlanBeaver.divSumErrorGame`,
  `Cslib.Crypto.Protocols.MPC.BarIlanBeaver.divClearDenomErrorGame`: algebraic output-sum and
  cleared-denominator error games for `invProtocol` and `divProtocol`.
* `Cslib.Crypto.Protocols.MPC.BarIlanBeaver.invZeroOpenDistinguisher`,
  `Cslib.Crypto.Protocols.MPC.BarIlanBeaver.divZeroDenomDistinguisher`,
  `Cslib.Crypto.Protocols.MPC.BarIlanBeaver.divUnivInvSumDistinguisher`: explicit coalition
  distinguishers witnessing zero-sum opening (`= 1`) and full-coalition (`I = Finset.univ`,
  `= 1 - |F|⁻¹`) separations.

## Main results

* `Cslib.Crypto.Protocols.MPC.BarIlanBeaver.invSumError_succWithin`,
  `Cslib.Crypto.Protocols.MPC.BarIlanBeaver.invMulCheckError_succWithin`,
  `Cslib.Crypto.Protocols.MPC.BarIlanBeaver.succProbability_invMulCheckErrorGame_eq_one`,
  `Cslib.Crypto.Protocols.MPC.BarIlanBeaver.divSumError_succWithin`,
  `Cslib.Crypto.Protocols.MPC.BarIlanBeaver.divClearDenomError_succWithin`,
  `Cslib.Crypto.Protocols.MPC.BarIlanBeaver.succProbability_divClearDenomErrorGame_eq_one`:
  `0`-error `Game.SuccWithin` sum-correctness bounds and probability-`1` zero-denominator breaks.
* `Cslib.Crypto.Protocols.MPC.BarIlanBeaver.invProtocol_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.BarIlanBeaver.divProtocol_indistinguishableWithin`: concrete
  `0`-error `Game.IndistinguishableWithin` simulation security over arbitrary `{Resource, Within}`.
* `Cslib.Crypto.Protocols.MPC.BarIlanBeaver.advantage_invProtocol_zero_sum_eq_one`,
  `Cslib.Crypto.Protocols.MPC.BarIlanBeaver.advantage_invReal_zero_vs_nonzero_eq_one`,
  `Cslib.Crypto.Protocols.MPC.BarIlanBeaver.advantage_divProtocol_zero_denom_eq_one`,
  `Cslib.Crypto.Protocols.MPC.BarIlanBeaver.advantage_divProtocol_univ_eq`: sharp concrete
  separation advantages (`= 1` for zero input/denominator sum; `= 1 - |F|⁻¹` for
  `I = Finset.univ`).
-/

public section

namespace Cslib.Crypto.Protocols.MPC.BarIlanBeaver

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.MPC Cslib.Probability Cslib.ProbComp
open scoped ENNReal NNReal

/-! ### 1. Concrete output-sum correctness (`Game.SuccWithin`) and zero-denominator breaks -/

/-- Algebraic output-sum error game for `invProtocol`: adversary `A n` picks inputs `x`,
`invProtocol` executes in `invWorld`, and the game accepts iff `(∑ i, out i) ≠ (∑ i, x i)⁻¹`. -/
noncomputable def invSumErrorGame (F : ℕ → Type) (m : ℕ → ℕ)
    [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    (A : ∀ n, ProbComp (Fin (m n) → F n)) (n : ℕ) : Game :=
  (ProbComp.eval (A n)).bind fun x =>
    ((invProtocol (F n) (m n)).evalWith (invWorld (F n) (m n)) x).map fun res =>
      decide (∑ i : Fin (m n), res.snd i ≠ (∑ i : Fin (m n), x i)⁻¹)

/-- Exact `0`-error `Game.SuccWithin` output-sum correctness of `invProtocol` over arbitrary
`{Resource, Within}`. -/
theorem invSumError_succWithin {Resource : Type*} (F : ℕ → Type) (m : ℕ → ℕ)
    [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    (Within : ℕ → Resource → (∀ n, ProbComp (Fin (m n) → F n)) → Prop) :
    Game.SuccWithin (invSumErrorGame F m) Within (fun _ _ => 0) := by
  intro n _ A _
  have hpure : invSumErrorGame F m A n = PMF.pure false := by
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun x _ =>
      Probability.PMF.map_eq_pure_iff.mpr fun res hres => ?_
    simp [sum_output_invProtocol x hres]
  simp [Game.succProbability, hpure]

/-- Cleared-inverse check error game for `invProtocol`: accepts iff
`(∑ i, out i) * (∑ i, x i) ≠ 1`. -/
noncomputable def invMulCheckErrorGame (F : ℕ → Type) (m : ℕ → ℕ)
    [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    (A : ∀ n, ProbComp (Fin (m n) → F n)) (n : ℕ) : Game :=
  (ProbComp.eval (A n)).bind fun x =>
    ((invProtocol (F n) (m n)).evalWith (invWorld (F n) (m n)) x).map fun res =>
      decide ((∑ i : Fin (m n), res.snd i) * (∑ i : Fin (m n), x i) ≠ 1)

/-- Concrete `0`-error `Game.SuccWithin` correctness of `(∑ i, out i) * (∑ i, x i) = 1`
whenever `Within` enforces nonzero input sums on support. -/
theorem invMulCheckError_succWithin {Resource : Type*} (F : ℕ → Type) (m : ℕ → ℕ)
    [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    (Within : ℕ → Resource → (∀ n, ProbComp (Fin (m n) → F n)) → Prop)
    (hnz : ∀ n r A, Within n r A → ∀ x ∈ (ProbComp.eval (A n)).support, ∑ i : Fin (m n), x i ≠ 0) :
    Game.SuccWithin (invMulCheckErrorGame F m) Within (fun _ _ => 0) := by
  intro n r A hw
  have hpure : invMulCheckErrorGame F m A n = PMF.pure false := by
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun x hx =>
      Probability.PMF.map_eq_pure_iff.mpr fun res hres => ?_
    simp [sum_output_invProtocol x hres, inv_mul_cancel₀ (hnz n r A hw x hx)]
  simp [Game.succProbability, hpure]

/-- Concrete `= 1` failure probability of `(∑ i, out i) * (∑ i, x i) = 1` whenever `A n`
produces zero-sum inputs on its entire support. -/
theorem succProbability_invMulCheckErrorGame_eq_one (F : ℕ → Type) (m : ℕ → ℕ)
    [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    (n : ℕ) (A : ∀ n, ProbComp (Fin (m n) → F n))
    (hx : ∀ x ∈ (ProbComp.eval (A n)).support, ∑ i : Fin (m n), x i = 0) :
    Game.succProbability (invMulCheckErrorGame F m A n) = 1 := by
  have hpure : invMulCheckErrorGame F m A n = PMF.pure true := by
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun x hx_supp =>
      Probability.PMF.map_eq_pure_iff.mpr fun res hres => ?_
    simp [sum_output_invProtocol x hres, hx x hx_supp]
  simp [Game.succProbability, hpure]

/-- Algebraic output-sum error game for `divProtocol`: accepts iff
`(∑ i, out i) ≠ (∑ i, (ab i).1) / (∑ i, (ab i).2)`. -/
noncomputable def divSumErrorGame (F : ℕ → Type) (m : ℕ → ℕ)
    [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    (A : ∀ n, ProbComp (Fin (m n) → F n × F n)) (n : ℕ) : Game :=
  (ProbComp.eval (A n)).bind fun ab =>
    ((divProtocol (F n) (m n)).evalWith (invWorld (F n) (m n)) ab).map fun res =>
      decide (∑ i : Fin (m n), res.snd i ≠ (∑ i : Fin (m n), (ab i).1) / ∑ i : Fin (m n), (ab i).2)

/-- Exact `0`-error `Game.SuccWithin` output-sum correctness of `divProtocol` over arbitrary
`{Resource, Within}`. -/
theorem divSumError_succWithin {Resource : Type*} (F : ℕ → Type) (m : ℕ → ℕ)
    [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    (Within : ℕ → Resource → (∀ n, ProbComp (Fin (m n) → F n × F n)) → Prop) :
    Game.SuccWithin (divSumErrorGame F m) Within (fun _ _ => 0) := by
  intro n _ A _
  have hpure : divSumErrorGame F m A n = PMF.pure false := by
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun ab _ =>
      Probability.PMF.map_eq_pure_iff.mpr fun res hres => ?_
    simp [sum_output_divProtocol ab hres]
  simp [Game.succProbability, hpure]

/-- Cleared-denominator quotient check error game for `divProtocol`: accepts iff
`(∑ i, out i) * (∑ i, (ab i).2) ≠ ∑ i, (ab i).1`. -/
noncomputable def divClearDenomErrorGame (F : ℕ → Type) (m : ℕ → ℕ)
    [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    (A : ∀ n, ProbComp (Fin (m n) → F n × F n)) (n : ℕ) : Game :=
  (ProbComp.eval (A n)).bind fun ab =>
    ((divProtocol (F n) (m n)).evalWith (invWorld (F n) (m n)) ab).map fun res =>
      decide
        ((∑ i : Fin (m n), res.snd i) * (∑ i : Fin (m n), (ab i).2) ≠ ∑ i : Fin (m n), (ab i).1)

/-- Concrete `0`-error `Game.SuccWithin` correctness of `(∑ i, out i) * (∑ i, b i) = ∑ i, a i`
whenever `Within` enforces nonzero denominator sums on support. -/
theorem divClearDenomError_succWithin {Resource : Type*} (F : ℕ → Type) (m : ℕ → ℕ)
    [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    (Within : ℕ → Resource → (∀ n, ProbComp (Fin (m n) → F n × F n)) → Prop)
    (hnz : ∀ n r A, Within n r A →
      ∀ ab ∈ (ProbComp.eval (A n)).support, ∑ i : Fin (m n), (ab i).2 ≠ 0) :
    Game.SuccWithin (divClearDenomErrorGame F m) Within (fun _ _ => 0) := by
  intro n r A hw
  have hpure : divClearDenomErrorGame F m A n = PMF.pure false := by
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun ab hab =>
      Probability.PMF.map_eq_pure_iff.mpr fun res hres => ?_
    simp [sum_output_divProtocol ab hres, div_mul_cancel₀ _ (hnz n r A hw ab hab)]
  simp [Game.succProbability, hpure]

/-- Concrete `= 1` failure probability of `(∑ i, out i) * (∑ i, b i) = ∑ i, a i` whenever `A n`
produces zero denominator sums and nonzero numerator sums on its entire support. -/
theorem succProbability_divClearDenomErrorGame_eq_one (F : ℕ → Type) (m : ℕ → ℕ)
    [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    (n : ℕ) (A : ∀ n, ProbComp (Fin (m n) → F n × F n))
    (hab : ∀ ab ∈ (ProbComp.eval (A n)).support,
      ∑ i : Fin (m n), (ab i).2 = 0 ∧ ∑ i : Fin (m n), (ab i).1 ≠ 0) :
    Game.succProbability (divClearDenomErrorGame F m A n) = 1 := by
  have hpure : divClearDenomErrorGame F m A n = PMF.pure true := by
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun ab hab_supp =>
      Probability.PMF.map_eq_pure_iff.mpr fun res hres => ?_
    have ⟨hb₀, ha₀⟩ := hab ab hab_supp
    simp [sum_output_divProtocol ab hres, hb₀, ha₀.symm]
  simp [Game.succProbability, hpure]

/-! ### 2. Concrete `0`-error simulation security (`Game.IndistinguishableWithin`) -/

/-- **Concrete `0`-error simulation security of `invProtocol`:** for every field family `F`, party
counts `m`, coalitions `I`, and nonzero-sum inputs `x` (`∀ n, ∑ i, x n i ≠ 0`), `jointIdealGame`
and `jointRealGame` are `0`-indistinguishable over arbitrary `{Resource, Within}` (`#5293`). -/
theorem invProtocol_indistinguishableWithin {Resource : Type*} (F : ℕ → Type) (m : ℕ → ℕ)
    [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    (I : ∀ n, Finset (Fin (m n))) (x : ∀ n, Fin (m n) → F n)
    (hx : ∀ n, ∑ i : Fin (m n), x n i ≠ 0)
    (Within : ℕ → Resource →
      (∀ n, JointDistinguisher (invSchedule (F n) (m n)) (fun _ => F n) (fun _ => Unit)
        (fun _ => F n) (I n)) → Prop) :
    Game.IndistinguishableWithin
      (fun D n => jointIdealGame (invFunctionality (F n) (m n)) (I n) (invSim (F n) (m n) (I n))
        (x n) (D n) n)
      (fun D n => jointRealGame (invProtocol (F n) (m n)) (invWorld (F n) (m n)) (I n)
        (x n) (D n) n)
      Within (fun _ _ => 0) :=
  fun n _ D _ => by
    dsimp only [jointIdealGame, jointRealGame]
    rw [ProbComp.eval_bind, idealJoint_eq_realJoint_invProtocol (I n) (x n) (hx n)]
    exact (Game.advantage_self _).le

/-- **Concrete `0`-error simulation security of `divProtocol`:** for every proper coalition
`I n ≠ Finset.univ` and nonzero-denominator input tuple `ab` (`∀ n, ∑ i, (ab n i).2 ≠ 0`),
`jointIdealGame` and `jointRealGame` are `0`-indistinguishable over arbitrary `{Resource, Within}`
(`#5293`). -/
theorem divProtocol_indistinguishableWithin {Resource : Type*} (F : ℕ → Type) (m : ℕ → ℕ)
    [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    (I : ∀ n, Finset (Fin (m n))) (hI : ∀ n, I n ≠ Finset.univ)
    (ab : ∀ n, Fin (m n) → F n × F n) (hb : ∀ n, ∑ i : Fin (m n), (ab n i).2 ≠ 0)
    (Within : ℕ → Resource →
      (∀ n, JointDistinguisher (divSchedule (F n) (m n)) (fun _ => F n × F n) (divCoins (m n))
        (fun _ => F n) (I n)) → Prop) :
    Game.IndistinguishableWithin
      (fun D n => jointIdealGame (divFunctionality (F n) (m n)) (I n) (divSim (F n) (m n) (I n))
        (ab n) (D n) n)
      (fun D n => jointRealGame (divProtocol (F n) (m n)) (invWorld (F n) (m n)) (I n)
        (ab n) (D n) n)
      Within (fun _ _ => 0) :=
  fun n _ D _ => by
    dsimp only [jointIdealGame, jointRealGame]
    rw [ProbComp.eval_bind, idealJoint_eq_realJoint_divProtocol (I n) (hI n) (ab n) (hb n)]
    exact (Game.advantage_self _).le

/-! ### 3. Sharp concrete separations: zero-sum opening (`= 1`) and `I = Finset.univ` -/

/-- Sums all point-to-point `allToAllSchedule` inbox entries received by party `i`. -/
@[expose] def sumInboxMsgs {F : Type} [AddCommMonoid F] {m : ℕ} (i : Fin m) :
    (L : List (Fin m × Fin m)) →
      (msgSchedule (spec := invHybridSpec F m) F L).Received i → F
  | [], _ => 0
  | p :: L, (r_head, r_tail) =>
      (if h : i = p.2 then r_head h else 0) + sumInboxMsgs i L r_tail

private theorem list_sum_flatMap {α : Type*} {F : Type} [AddCommMonoid F]
    (L : List α) (f : α → List F) :
    (L.flatMap f).sum = (L.map fun a => (f a).sum).sum := by
  induction L with
  | nil => rfl
  | cons _ _ ih => simp [ih]

private theorem sumInboxMsgs_receivedScheduleOfInbox {F : Type} [AddCommMonoid F] {m : ℕ}
    (i : Fin m) (w : Fin m → F) :
    sumInboxMsgs i (allPairs m) (receivedScheduleOfInbox i w (allPairs m)) = ∑ s : Fin m, w s := by
  have hL : ∀ L : List (Fin m × Fin m),
      sumInboxMsgs i L (receivedScheduleOfInbox i w L) =
        (L.map fun p => if i = p.2 then w p.1 else 0).sum := by
    intro L
    induction L with
    | nil => rfl
    | cons p L ih => simp [sumInboxMsgs, receivedScheduleOfInbox, receivedMsgOfInbox, ih]
  rw [hL, allPairs]
  simp only [List.map_flatMap, list_sum_flatMap, List.map_map]
  rw [← Fin.sum_univ_def]
  refine Finset.sum_congr rfl fun s _ => ?_
  change (List.map (fun x => if i = x then w s else 0) (List.finRange m)).sum = w s
  rw [← Fin.sum_univ_def]
  simp

/-- Explicit coalition distinguisher for `invProtocol`: tests whether the opened broadcast sum
observed by corrupted party `i₀ : I` vanishes (`∑ s, msgs s = 0`). -/
@[expose] def invZeroOpenDistinguisher (F : Type) [AddCommMonoid F] [DecidableEq F] (m : ℕ)
    (I : Finset (Fin m)) (i₀ : I) :
    JointDistinguisher (invSchedule F m) (fun _ => F) (fun _ => Unit) (fun _ => F) I :=
  fun (views, _) =>
    let (_, _, inbox) := (views i₀).received
    pure (decide (sumInboxMsgs i₀.val (allPairs m) inbox = 0))

private theorem bind_invZeroOpen_ideal_eq {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} {I : Finset (Fin m)} (i₀ : I) (x : Fin m → F) :
    (ProbComp.eval (idealJoint (invFunctionality F m) I (invSim F m I) x >>=
        invZeroOpenDistinguisher F m I i₀)) = PMF.pure false := by
  have : NeZero m := ⟨Nat.ne_of_gt i₀.val.pos⟩
  rw [ProbComp.eval_bind, eval_idealJoint_invSim]
  simp only [invZeroOpenDistinguisher, invViewOf, pmf_norm]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support (b := false) fun _ _ =>
    Probability.PMF.bind_eq_pure_of_forall_mem_support (b := false) fun u _ =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support (b := false) fun w hw => ?_
  rw [sumInboxMsgs_receivedScheduleOfInbox, ProbComp.sum_sampleAdditiveShares _ hw]
  simp [u.ne_zero]

private theorem bind_invZeroOpen_real_eq {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} {I : Finset (Fin m)} (i₀ : I) (x : Fin m → F) :
    ((invProtocol F m).realJoint (invWorld F m) I x).bind
        (fun r => ProbComp.eval (invZeroOpenDistinguisher F m I i₀ r)) =
      PMF.pure (decide (∑ i : Fin m, x i = 0)) := by
  have : NeZero m := ⟨Nat.ne_of_gt i₀.val.pos⟩
  simp only [Protocol.realJoint, evalWith_invProtocol, invZeroOpenDistinguisher, invViewOf,
    Prod.map_apply, Finset.restrict, pmf_norm]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun r _ =>
    Probability.PMF.bind_eq_pure_of_forall_mem_support fun rShares hrShares =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun w hw => ?_
  have hw' : ∑ j : Fin m, w j = (∑ i : Fin m, x i) * (r : F) := by
    dsimp only [sharedMulFunctionality] at hw
    rw [ProbComp.sum_sampleAdditiveShares _ hw, ProbComp.sum_sampleAdditiveShares _ hrShares]
  simp [sumInboxMsgs_receivedScheduleOfInbox, hw', r.ne_zero]

/-- **Sharp `= 1` zero-sum separation for `invProtocol`:** whenever `i₀ : I` and `∑ i, x i = 0`,
`invZeroOpenDistinguisher` achieves distinguishing advantage `1` between `jointIdealGame` and
`jointRealGame`. -/
theorem advantage_invProtocol_zero_sum_eq_one {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} {I : Finset (Fin m)} (i₀ : I) (x : Fin m → F)
    (hx : ∑ i : Fin m, x i = 0) {n : ℕ} :
    Game.advantage
        (jointIdealGame (invFunctionality F m) I (invSim F m I) x
          (invZeroOpenDistinguisher F m I i₀) n)
        (jointRealGame (invProtocol F m) (invWorld F m) I x
          (invZeroOpenDistinguisher F m I i₀) n) = 1 := by
  simp only [jointIdealGame, jointRealGame, bind_invZeroOpen_ideal_eq, bind_invZeroOpen_real_eq, hx,
    decide_true]
  exact Game.advantage_pure_of_ne Bool.false_ne_true

/-- **Sharp `= 1` real-execution zero-vs-nonzero sum separation for `invProtocol`:** whenever
`i₀ : I`, `∑ i, x₀ i = 0`, and `∑ i, x₁ i ≠ 0`, `invZeroOpenDistinguisher` distinguishes the two
real executions with exact advantage `1`. -/
theorem advantage_invReal_zero_vs_nonzero_eq_one {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} {I : Finset (Fin m)} (i₀ : I) (x₀ x₁ : Fin m → F)
    (hx₀ : ∑ i : Fin m, x₀ i = 0) (hx₁ : ∑ i : Fin m, x₁ i ≠ 0) {n : ℕ} :
    Game.advantage
        (jointRealGame (invProtocol F m) (invWorld F m) I x₀
          (invZeroOpenDistinguisher F m I i₀) n)
        (jointRealGame (invProtocol F m) (invWorld F m) I x₁
          (invZeroOpenDistinguisher F m I i₀) n) = 1 := by
  simp only [jointRealGame, bind_invZeroOpen_real_eq, hx₀, hx₁, decide_true, decide_false]
  exact Game.advantage_pure_of_ne Bool.false_ne_true.symm

private theorem pullScheduleReceived_pushScheduleReceivedRestrict {k m : ℕ} {spec : MultiOracleSpec}
    (parties : Fin k ↪ Fin m) (I : Finset (Fin m)) (sc : Schedule k spec)
    (recv : (i : Composition.subCoalition parties I) → sc.Received i.val)
    {s : Fin k} (hsI : parties s ∈ I) :
    Composition.pullScheduleReceived parties sc rfl
        (Composition.pushScheduleReceivedRestrict parties I sc recv ⟨parties s, hsI⟩) =
      recv ⟨s, Composition.mem_subCoalition.mpr hsI⟩ := by
  induction sc with
  | nil => rfl
  | cons r rest ih =>
    cases r with
    | message a b Msg =>
      dsimp only [Composition.pullScheduleReceived, Composition.pushScheduleReceivedRestrict]
      refine Prod.ext (funext fun h => ?_) (ih (fun i => (recv i).2))
      dsimp only [Composition.pullRoundReceived, Composition.pushRoundReceivedRestrict]
      cases h
      rfl
    | oracle op p =>
      dsimp only [Composition.pullScheduleReceived, Composition.pushScheduleReceivedRestrict]
      refine Prod.ext (funext fun idx => funext fun h => ?_) (ih (fun i => (recv i).2))
      dsimp only [Composition.pullRoundReceived, Composition.pushRoundReceivedRestrict]
      cases h
      rfl

private theorem mem_subCoalition_refl {m : ℕ} {I : Finset (Fin m)} (i : I) :
    i.val ∈ Composition.subCoalition (Function.Embedding.refl (Fin m)) I :=
  Composition.mem_subCoalition.mpr i.prop

private theorem pull_refl_pushRestrict {m : ℕ} {spec : MultiOracleSpec}
    (I : Finset (Fin m)) (sc : Schedule m spec)
    (recv : (i : Composition.subCoalition (Function.Embedding.refl (Fin m)) I) →
      sc.Received i.val)
    (i : I) :
    Composition.pullScheduleReceived (Function.Embedding.refl (Fin m)) sc rfl
        (Composition.pushScheduleReceivedRestrict (Function.Embedding.refl (Fin m)) I sc
          recv i) =
      recv ⟨i.val, mem_subCoalition_refl i⟩ := by
  rcases i with ⟨s, hs⟩
  exact pullScheduleReceived_pushScheduleReceivedRestrict (Function.Embedding.refl (Fin m)) I sc
    recv hs

/-- Explicit coalition distinguisher for `divProtocol`: extracts party `i₀`'s embedded
`invProtocol` broadcast inbox from its `divSchedule` view and tests whether the opened sum
vanishes. -/
@[expose] def divZeroDenomDistinguisher (F : Type) [AddCommMonoid F] [DecidableEq F] (m : ℕ)
    (I : Finset (Fin m)) (i₀ : I) :
    JointDistinguisher (divSchedule F m) (fun _ => F × F) (divCoins m) (fun _ => F) I :=
  fun (views, _) =>
    let (recvInv, _) :=
      Schedule.Received.split
        (sc₁ := (invSchedule F m).map (Round.embed (Function.Embedding.refl (Fin m))))
        (views i₀).received
    let (_, _, inbox) :=
      Composition.pullScheduleReceived (Function.Embedding.refl (Fin m)) (invSchedule F m) rfl
        recvInv
    pure (decide (sumInboxMsgs i₀.val (allPairs m) inbox = 0))

private theorem bind_divZeroDenom_ideal_eq {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} {I : Finset (Fin m)} (i₀ : I) (ab : Fin m → F × F) :
    ProbComp.eval (idealJoint (divFunctionality F m) I (divSim F m I) ab >>=
        divZeroDenomDistinguisher F m I i₀) = PMF.pure false := by
  have : NeZero m := ⟨Nat.ne_of_gt i₀.val.pos⟩
  rw [ProbComp.eval_bind, eval_idealJoint_divSim]
  simp only [divZeroDenomDistinguisher, pmf_norm, Schedule.Received.split_append,
    pull_refl_pushRestrict, invViewOf]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support (b := false) fun _ _ =>
    Probability.PMF.bind_eq_pure_of_forall_mem_support (b := false) fun _ _ =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support (b := false) fun u _ =>
        Probability.PMF.bind_eq_pure_of_forall_mem_support (b := false) fun w hw => ?_
  rw [sumInboxMsgs_receivedScheduleOfInbox, ProbComp.sum_sampleAdditiveShares _ hw]
  simp [u.ne_zero]

private theorem bind_divZeroDenom_real_eq {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} {I : Finset (Fin m)} (i₀ : I) (ab : Fin m → F × F) :
    ((divProtocol F m).realJoint (invWorld F m) I ab).bind
        (fun r => ProbComp.eval (divZeroDenomDistinguisher F m I i₀ r)) =
      PMF.pure (decide (∑ i : Fin m, (ab i).2 = 0)) := by
  have : NeZero m := ⟨Nat.ne_of_gt i₀.val.pos⟩
  rw [realJoint_divProtocol_eq, evalWith_invProtocol]
  simp only [divZeroDenomDistinguisher, pmf_norm, Schedule.Received.split_append,
    pull_refl_pushRestrict, invViewOf]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun r _ =>
    Probability.PMF.bind_eq_pure_of_forall_mem_support fun rShares hrShares =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun w hw =>
        Probability.PMF.bind_eq_pure_of_forall_mem_support fun _ _ => ?_
  have hw' : ∑ j : Fin m, w j = (∑ i : Fin m, (ab i).2) * (r : F) := by
    dsimp only [sharedMulFunctionality] at hw
    rw [ProbComp.sum_sampleAdditiveShares _ hw]
    simp [ProbComp.sum_sampleAdditiveShares _ hrShares]
  simp [sumInboxMsgs_receivedScheduleOfInbox, hw', r.ne_zero]

/-- **Sharp `= 1` zero-denominator separation for `divProtocol`:** whenever `i₀ : I` and
`∑ i, (ab i).2 = 0`, `divZeroDenomDistinguisher` achieves distinguishing advantage `1` between
`jointIdealGame` and `jointRealGame`. -/
theorem advantage_divProtocol_zero_denom_eq_one {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} {I : Finset (Fin m)} (i₀ : I) (ab : Fin m → F × F)
    (hb : ∑ i : Fin m, (ab i).2 = 0) {n : ℕ} :
    Game.advantage
        (jointIdealGame (divFunctionality F m) I (divSim F m I) ab
          (divZeroDenomDistinguisher F m I i₀) n)
        (jointRealGame (divProtocol F m) (invWorld F m) I ab
          (divZeroDenomDistinguisher F m I i₀) n) = 1 := by
  simp only [jointIdealGame, jointRealGame, bind_divZeroDenom_ideal_eq, bind_divZeroDenom_real_eq,
    hb, decide_true]
  exact Game.advantage_pure_of_ne Bool.false_ne_true

/-- Explicit full-coalition distinguisher for `divProtocol` (`I = Finset.univ`): reconstructs
every party's sub-protocol inversion output `yi` and denominator share `(vi.input).2` from its
`divSchedule` view and tests whether `∑ i, yi = (∑ i, vi.input.2)⁻¹`. -/
@[expose] def divUnivInvSumDistinguisher (F : Type) [Field F] [DecidableEq F] (m : ℕ)
    (I : Finset (Fin m)) (hI : I = Finset.univ) :
    JointDistinguisher (divSchedule F m) (fun _ => F × F) (divCoins m) (fun _ => F) I :=
  fun v =>
    let yi (i : Fin m) : F :=
      let vi := v.1 ⟨i, hI ▸ Finset.mem_univ i⟩
      let recvInv :=
        Composition.pullScheduleReceived (Function.Embedding.refl (Fin m)) (invSchedule F m) rfl
          (Schedule.Received.split
            (sc₁ := (invSchedule F m).map (Round.embed (Function.Embedding.refl (Fin m))))
            vi.received).1
      (invProtocol F m).steps.outputAt i (vi.input.2, ()) recvInv
    pure (decide ((∑ i : Fin m, yi i) =
      (∑ i : Fin m, (v.1 ⟨i, hI ▸ Finset.mem_univ i⟩).input.2)⁻¹))

private theorem eval_uniform_univ_sum_decide {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (hm : 0 < m) (target : F) :
    ((PMF.uniformOfFintype (↥(Finset.univ : Finset (Fin m)) → F)).bind fun yI =>
      PMF.pure (decide ((∑ i : Fin m, yI ⟨i, Finset.mem_univ i⟩) = target))) true =
      (Fintype.card F : ℝ≥0∞)⁻¹ := by
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  let e : (↥(Finset.univ : Finset (Fin m)) → F) ≃ (Fin m → F) :=
    Equiv.piCongrLeft' (fun _ => F) (Equiv.subtypeUnivEquiv Finset.mem_univ)
  have hrel : (PMF.uniformOfFintype (↥(Finset.univ : Finset (Fin m)) → F)).map
      (fun yI => ∑ i : Fin m, yI ⟨i, Finset.mem_univ i⟩) =
      (PMF.uniformOfFintype (Fin m → F)).map (fun r => ∑ i : Fin m, r i) := by
    relabel_uniform e with yI
  have hsum : (PMF.uniformOfFintype (Fin m → F)).map (fun r => ∑ i : Fin m, r i) =
      PMF.uniformOfFintype F := by
    simpa [PMF.map_comp, Function.comp_def, ProbComp.eval_uniform, PMF.map, PMF.bind_const] using
      congrArg (PMF.map Prod.snd)
        (ProbComp.eval_uniform_pi_sum_eq_bind_sampleAdditiveShares (G := F) m)
  have hbm := (PMF.bind_map (PMF.uniformOfFintype (↥(Finset.univ : Finset (Fin m)) → F))
    (fun yI => ∑ i : Fin m, yI ⟨i, Finset.mem_univ i⟩)
    (fun s => PMF.pure (decide (s = target)))).symm
  simp only [Function.comp_def] at hbm
  rw [hbm, hrel, hsum, Probability.PMF.bind_pure_decide_eq_apply_true',
    PMF.uniformOfFintype_apply]

private theorem bind_divUnivInvSum_ideal_eq {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (hm : 0 < m) {I : Finset (Fin m)} (hI : I = Finset.univ) (ab : Fin m → F × F)
    {n : ℕ} :
    (jointIdealGame (divFunctionality F m) I (divSim F m I) ab
      (divUnivInvSumDistinguisher F m I hI) n) true = (Fintype.card F : ℝ≥0∞)⁻¹ := by
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  subst hI
  rw [jointIdealGame, ProbComp.eval_bind, eval_idealJoint_divSim]
  simp only [divUnivInvSumDistinguisher, pmf_norm, Schedule.Received.split_append,
    pull_refl_pushRestrict, invViewOf]
  have hinner : ∀ (yI : ↥(Finset.univ : Finset (Fin m)) → F) (u : Fˣ),
      ((ProbComp.eval (ProbComp.sampleAdditiveShares m (u : F))).bind fun w =>
        PMF.pure (decide ((∑ i : Fin m, (invProtocol F m).steps.outputAt i ((ab i).2, ())
          (Round.receivedOracleRefl (spec := invHybridSpec F m) (op := .sampleMask) i
            ((u : F) * yI ⟨(Function.Embedding.refl (Fin m)) i,
              Composition.mem_subCoalition.1 (mem_subCoalition_refl
                ⟨i, Finset.mem_univ i⟩)⟩),
           Round.receivedOracleRefl (spec := invHybridSpec F m) (op := .sharedMul) i (w i),
           receivedScheduleOfInbox i w (allPairs m))) = (∑ i : Fin m, (ab i).2)⁻¹))) =
        PMF.pure (decide ((∑ i : Fin m, yI ⟨i, Finset.mem_univ i⟩) =
          (∑ i : Fin m, (ab i).2)⁻¹)) := fun yI u =>
    Probability.PMF.bind_eq_pure_of_forall_mem_support fun _ hw => by
      rw [Finset.sum_congr rfl fun i _ => by
        rw [outputAt_invProtocol, ProbComp.sum_sampleAdditiveShares _ hw,
          inv_mul_cancel_left₀ u.ne_zero]]
      rfl
  simp only [hinner, PMF.bind_const]
  exact eval_uniform_univ_sum_decide hm (∑ i : Fin m, (ab i).2)⁻¹

private theorem bind_divUnivInvSum_real_eq {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} {I : Finset (Fin m)} (hI : I = Finset.univ) (ab : Fin m → F × F) {n : ℕ} :
    jointRealGame (divProtocol F m) (invWorld F m) I ab
        (divUnivInvSumDistinguisher F m I hI) n = PMF.pure true := by
  subst hI
  rw [jointRealGame, realJoint_divProtocol_eq]
  simp only [divUnivInvSumDistinguisher, ProbComp.eval_pure, PMF.map, PMF.bind_bind,
    PMF.pure_bind, Function.comp_def, Schedule.Received.split_append, pull_refl_pushRestrict]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun res hres =>
    Probability.PMF.bind_eq_pure_of_forall_mem_support fun _ _ => ?_
  have hsnd := Protocol.snd_eq_outputOfView_of_mem_support_evalWith hres
  have hsum := sum_output_invProtocol (fun i => (ab i).2) hres
  have hout : ∀ i : Fin m,
      (invProtocol F m).steps.outputAt i ((ab i).2, ()) (res.1 i).received = res.2 i := fun i => by
    supp_cases hres [evalWith_invProtocol] with ⟨_, _, _, _, _, rfl⟩
    exact congrFun hsnd.symm i
  simp [hout, hsum]

/-- **Exact `1 - |F|⁻¹` full-coalition separation for `divProtocol`:** whenever `0 < m` and
`I = Finset.univ`, `divUnivInvSumDistinguisher` achieves distinguishing advantage
`1 - (Fintype.card F : ℝ≥0)⁻¹` between `jointIdealGame` and `jointRealGame` (in particular
`≥ 1 / 2` for every finite field `F`). -/
theorem advantage_divProtocol_univ_eq {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (hm : 0 < m) {I : Finset (Fin m)} (hI : I = Finset.univ) (ab : Fin m → F × F)
    {n : ℕ} :
    Game.advantage
        (jointIdealGame (divFunctionality F m) I (divSim F m I) ab
          (divUnivInvSumDistinguisher F m I hI) n)
        (jointRealGame (divProtocol F m) (invWorld F m) I ab
          (divUnivInvSumDistinguisher F m I hI) n) =
      1 - (Fintype.card F : ℝ≥0)⁻¹ := by
  have hid : Game.succProbability (jointIdealGame (divFunctionality F m) I (divSim F m I) ab
      (divUnivInvSumDistinguisher F m I hI) n) = (Fintype.card F : ℝ≥0)⁻¹ := by
    rw [Game.succProbability, bind_divUnivInvSum_ideal_eq hm hI ab, ENNReal.toNNReal_inv,
      ENNReal.toNNReal_natCast]
  have hre : Game.succProbability (jointRealGame (divProtocol F m) (invWorld F m) I ab
      (divUnivInvSumDistinguisher F m I hI) n) = 1 := by
    simp [bind_divUnivInvSum_real_eq hI ab, Game.succProbability]
  rw [Game.advantage, hid, hre, NNReal.nnDist_eq,
    tsub_eq_zero_of_le (inv_le_one_of_one_le₀ (by exact_mod_cast Fintype.card_pos (α := F))),
    zero_max]

end Cslib.Crypto.Protocols.MPC.BarIlanBeaver
