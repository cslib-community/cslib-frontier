/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedOTExt.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedOTExt.SetPlant
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Internal Cylinder-Shift Engine for Salted IKNP OT Extension

Internal helper module (not re-exported by `CslibFrontier.Crypto.Models.AIROM.SaltedOTExt`).
Provides the generic two-stage `cylinderAcc` correlation-robustness theorem
`bfrom_shift_challenge_le` built on `CslibFrontier.Crypto.Models.AIROM.SaltedOTExt.SetPlant`.
-/

namespace Cslib.Crypto.AIROM.SaltedOTExt.Internal

open Cslib.Crypto.AIROM Cslib.Crypto.AIROM.SaltedOTExt
open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Generic `BF-ROM` Two-Stage Shifted-Challenge Bound -/

section CylinderShift

variable {Salt α β : Type} {k m msgLen : ℕ}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]

/-- Extend a `BitFixingOracle` `O` by additionally fixing a disjoint finite set `J` to `z`. -/
private def refineOracle {D R : Type} [DecidableEq D] {P : ℕ}
    (O : BitFixingOracle D R P) (J : Finset D) (z : D → R) :
    BitFixingOracle D R (P + J.card) where
  fixed := O.fixed ∪ J
  card_le := (Finset.card_union_le O.fixed J).trans (Nat.add_le_add_right O.card_le J.card)
  vals q := if q ∈ O.fixed then O.vals q else z q

private theorem oracle_toPMF_toReal {D R : Type}
    [Fintype D] [DecidableEq D] [Fintype R] [Nonempty R] {P : ℕ}
    (O : BitFixingOracle D R P) {H : D → R} (hH : ∀ x ∈ O.fixed, H x = O.vals x) :
    (O.toPMF H).toReal = (Fintype.card R : ℝ)⁻¹ ^ (Fintype.card D - O.fixed.card) := by
  rw [O.toPMF_eq_pi, Probability.PMF.pi_apply, ENNReal.toReal_prod]
  calc ∏ d : D, ((if d ∈ O.fixed then PMF.pure (O.vals d)
          else PMF.uniformOfFintype R) (H d)).toReal
      = ∏ d : D, if d ∈ O.fixed then (1 : ℝ) else (Fintype.card R : ℝ)⁻¹ :=
        Finset.prod_congr rfl fun d _ => by
          by_cases hd : d ∈ O.fixed <;> simp [hd, hH, PMF.pure_apply]
    _ = (Fintype.card R : ℝ)⁻¹ ^ (Fintype.card D - O.fixed.card) := by
        rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
        have hf : (Finset.univ.filter fun d : D => d ∉ O.fixed) = O.fixedᶜ := by
          ext d
          simp
        rw [hf, Finset.card_compl]

private theorem cylinder_toReal_eq_mul_refine {D R : Type}
    [Fintype D] [DecidableEq D] [Fintype R] [Nonempty R] [DecidableEq R] {P : ℕ}
    (O : BitFixingOracle D R P) {J : Finset D} {z : D → R} (hJI : Disjoint J O.fixed)
    (g : (D → R) → ℝ) :
    (∑ H : D → R, if ∀ x ∈ J, H x = z x then (O.toPMF H).toReal * g H else 0) =
      Pr[O.toPMF, {H | ∀ x ∈ J, H x = z x}] *
        ∑ H : D → R, ((refineOracle O J z).toPMF H).toReal * g H := by
  let O' := refineOracle O J z
  have hR_pos : (0 : ℝ) < (Fintype.card R : ℝ) ^ J.card := by positivity
  rw [O.toPMF_cylinder_toReal hJI z, Finset.mul_sum]
  refine Finset.sum_congr rfl fun H _ => ?_
  by_cases hH : ∀ x ∈ O.fixed, H x = O.vals x
  · by_cases hJ : ∀ x ∈ J, H x = z x
    · have hH' : ∀ x ∈ O'.fixed, H x = O'.vals x := fun x hx => by
        rcases Finset.mem_union.mp hx with hxI | hxJ
        · simp [O', refineOracle, hxI, hH x hxI]
        · simp [O', refineOracle, Finset.disjoint_left.mp hJI hxJ, hJ x hxJ]
      have hsub : Fintype.card D - O.fixed.card =
          J.card + (Fintype.card D - O'.fixed.card) := by
        have hle : (O.fixed ∪ J).card ≤ Fintype.card D := Finset.card_le_univ _
        have hun : (O.fixed ∪ J).card = O.fixed.card + J.card :=
          Finset.card_union_of_disjoint hJI.symm
        change Fintype.card D - O.fixed.card = J.card + (Fintype.card D - (O.fixed ∪ J).card)
        omega
      rw [ite_eq_left hJ, ← mul_assoc, oracle_toPMF_toReal O hH, oracle_toPMF_toReal O' hH',
        hsub, pow_add, one_div, inv_pow]
    · have hnot : H ∉ O'.toPMF.support := fun hs => hJ fun x hxJ => by
        simpa [O', refineOracle, Finset.disjoint_left.mp hJI hxJ] using
          (O'.mem_support_toPMF_iff H).mp hs x (Finset.mem_union_right _ hxJ)
      rw [ite_eq_right hJ, (O'.toPMF.apply_eq_zero_iff H).mpr hnot,
        ENNReal.toReal_zero, zero_mul, mul_zero]
  · have hnotO : H ∉ O.toPMF.support := fun hs => hH ((O.mem_support_toPMF_iff H).mp hs)
    have hnotO' : H ∉ O'.toPMF.support := fun hs => hH fun x hxI => by
      simpa [O', refineOracle, hxI] using
        (O'.mem_support_toPMF_iff H).mp hs x (Finset.mem_union_left _ hxI)
    rw [(O.toPMF.apply_eq_zero_iff H).mpr hnotO, (O'.toPMF.apply_eq_zero_iff H).mpr hnotO',
      ENNReal.toReal_zero, zero_mul, ite_self, mul_zero]

private theorem sum_cylinder_insert_eq {D R : Type}
    [Fintype D] [DecidableEq D] [Fintype R] [Nonempty R] {P : ℕ}
    (O : BitFixingOracle D R P) {J : Finset D} (z : D → R) {q : D}
    (hJI : Disjoint J O.fixed) (hqI : q ∉ O.fixed) (hqJ : q ∉ J) :
    ∑ r : R, Pr[O.toPMF, {H | ∀ x ∈ insert q J, H x = Function.update z q r x}] =
      Pr[O.toPMF, {H | ∀ x ∈ J, H x = z x}] := by
  have hJI' : Disjoint (insert q J) O.fixed := Finset.disjoint_insert_left.mpr ⟨hqI, hJI⟩
  have hR : (Fintype.card R : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := R)
  rw [Finset.sum_congr rfl fun r _ => O.toPMF_cylinder_toReal hJI' (Function.update z q r),
    O.toPMF_cylinder_toReal hJI z, Finset.card_insert_of_notMem hqJ,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, pow_succ]
  field_simp [hR]

omit [Nonempty Salt] in
private theorem refine_resamp_shift_eq {P : ℕ}
    (O : BitFixingOracle (SaltedOTExtDomain Salt k m) (BitString msgLen) P)
    (a : Salt) (t : Fin m → BitString k) (s : BitString k)
    (hfree : Disjoint (shiftCoordSet a t s) O.fixed)
    (g : (SaltedOTExtDomain Salt k m → BitString msgLen) → ℝ) :
    ∑ H, (O.toPMF H).toReal * g H =
      ∑ H, (O.toPMF H).toReal *
        ∑ v : Fin m → BitString msgLen,
          (uniformOracle (Fin m) (BitString msgLen) v).toReal * g (plantShift a t s H v) := by
  have hpmf := O.toPMF_bind_bind_extend (e := fun j : Fin m => (a, t j + s, j))
    (shiftEmb_injective a t s)
    (fun j hj => Finset.disjoint_left.mp hfree (by simp [shiftCoordSet]) hj)
    PMF.pure
  have hrew : (O.toPMF.bind fun H => (uniformOracle (Fin m) (BitString msgLen)).map
      fun v => plantShift a t s H v) = O.toPMF := by
    simpa only [PMF.map, Function.comp_def, plantShift, PMF.bind_pure] using hpmf
  conv_lhs => rw [← hrew]
  rw [Probability.PMF.sum_bind_mul]
  exact Finset.sum_congr rfl fun H _ => by rw [Probability.PMF.sum_map_mul]

omit [Nonempty Salt] in
private theorem avg_plant_sub_le {P T : ℕ}
    (O' : BitFixingOracle (SaltedOTExtDomain Salt k m) (BitString msgLen) P)
    (a : Salt) (t : Fin m → BitString k) (s : BitString k)
    (hfree : Disjoint (shiftCoordSet a t s) O'.fixed)
    (realP : ProbOracleComp (fun _ : SaltedOTExtDomain Salt k m => BitString msgLen) Bool)
    (blindP : (SaltedOTExtDomain Salt k m → BitString msgLen) → (Fin m → BitString msgLen) →
      ProbOracleComp (fun _ : SaltedOTExtDomain Salt k m => BitString msgLen) Bool)
    (hrun : ∀ H v,
      Pr[realP.run fun x => pure (plantShift a t s H v x)] =
        Pr[(blindP H v).run fun x => pure (plantShift a t s H v x)])
    (hqbd : ∀ H v, (blindP H v).IsQueryBounded T) :
    |(∑ H, (O'.toPMF H).toReal * Pr[realP.run fun x => pure (H x)]) -
      (∑ H, (O'.toPMF H).toReal *
        ∑ v : Fin m → BitString msgLen,
          (uniformOracle (Fin m) (BitString msgLen) v).toReal *
            Pr[(blindP H v).run fun x => pure (H x)])| ≤
      ∑ H, (O'.toPMF H).toReal *
        ∑ v : Fin m → BitString msgLen,
          (uniformOracle (Fin m) (BitString msgLen) v).toReal *
            Pr[evalFlagSet H (shiftCoordSet a t s) false (blindP H v)] := by
  have _ := hqbd
  rw [refine_resamp_shift_eq O' a t s hfree, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun H _ => ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, hrun H v]
  exact mul_le_mul_of_nonneg_left
    (abs_run_sub_le_evalFlagSet H (plantShift a t s H v) (shiftCoordSet a t s)
      (fun _ hq => plantShift_apply_of_notMem a t s H v hq) (blindP H v))
    ENNReal.toReal_nonneg

private theorem pmf_sum_mul_le_of_le {α : Type*} [Fintype α] (μ : PMF α)
    (f : α → ℝ) (B : ℝ) (hf : ∀ x, f x ≤ B) :
    ∑ x : α, (μ x).toReal * f x ≤ B :=
  (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hf x) ENNReal.toReal_nonneg).trans_eq
    (by rw [← Finset.sum_mul, Probability.PMF.sum_toReal μ, one_mul])

omit [Fintype Salt] [Nonempty Salt] in
/-- Cardinality bound on offsets `s` that are either `0` (when `needNeZero` and `0 < m`) or hit
`O.fixed union J` under `shiftCoordSet a t s`. -/
public theorem card_bad_s_le {P : ℕ}
    (O : BitFixingOracle (SaltedOTExtDomain Salt k m) (BitString msgLen) P)
    (a : Salt) (J : Finset (SaltedOTExtDomain Salt k m)) (t : Fin m → BitString k)
    (needNeZero : Bool) :
    (Finset.univ.filter fun s : BitString k =>
        (needNeZero = true ∧ 0 < m ∧ s = 0) ∨
          ¬ Disjoint (shiftCoordSet a t s) (O.fixed ∪ J)).card ≤
      (O.fixed.filter fun q => q.1 = a).card + J.card + (if needNeZero then min 1 m else 0) := by
  let sZero : Finset (BitString k) := if needNeZero = true ∧ 0 < m then {0} else ∅
  let sO := Finset.univ.filter fun s : BitString k => ¬ Disjoint (shiftCoordSet a t s) O.fixed
  let sJ := Finset.univ.filter fun s : BitString k => ¬ Disjoint (shiftCoordSet a t s) J
  have hsub : (Finset.univ.filter fun s : BitString k =>
      (needNeZero = true ∧ 0 < m ∧ s = 0) ∨
        ¬ Disjoint (shiftCoordSet a t s) (O.fixed ∪ J)) ⊆ sZero ∪ (sO ∪ sJ) := by
    intro s hs
    rcases (Finset.mem_filter.mp hs).2 with ⟨hn, hm, rfl⟩ | hnd
    · exact Finset.mem_union_left _ (by simp [sZero, hn, hm])
    · rw [Finset.disjoint_union_right, not_and_or] at hnd
      rcases hnd with h1 | h2
      · exact Finset.mem_union_right _
          (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨by simp, h1⟩))
      · exact Finset.mem_union_right _
          (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨by simp, h2⟩))
  have hc0 : sZero.card ≤ if needNeZero then min 1 m else 0 := by
    cases needNeZero <;> by_cases hm : 0 < m <;> simp [sZero, hm]
    omega
  have hcO : sO.card ≤ (O.fixed.filter fun q => q.1 = a).card := card_s_hit_finset_le a t O.fixed
  have hcJ : sJ.card ≤ J.card := (card_s_hit_finset_le a t J).trans (Finset.card_filter_le J _)
  have hu1 := Finset.card_union_le sZero (sO ∪ sJ)
  have hu2 := Finset.card_union_le sO sJ
  have hcard := Finset.card_le_card hsub
  omega

private theorem abs_branch_le (bad idealRight : Bool) (r b hit : Bool → ℝ)
    (hr : ∀ s, 0 ≤ r s ∧ r s ≤ 1) (hhit : ∀ s, 0 ≤ hit s)
    (h0 : bad = false → |r false - b false| ≤ hit false)
    (h1 : bad = false → idealRight = false → |r true - b true| ≤ hit true)
    (hideal : idealRight = true → r true = b true) (hblind : b false = b true) :
    |r false - r true| ≤ (if bad then (1 : ℝ) else 0) + hit false +
      if idealRight then 0 else hit true := by
  cases bad
  · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
    cases idealRight
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h0' := h0 rfl
      rw [hblind] at h0'
      linarith [abs_sub_le (r false) (b true) (r true), abs_sub_comm (r true) (b true), h1 rfl rfl]
    · simp only [↓reduceIte, add_zero]
      rw [hideal rfl, ← hblind]
      exact h0 rfl
  · simp only [↓reduceIte]
    have hnn : 0 ≤ if idealRight then (0 : ℝ) else hit true := by cases idealRight <;> simp [hhit]
    have habs : |r false - r true| ≤ 1 := abs_sub_le_iff.mpr
      ⟨by linarith [hr false, hr true], by linarith [hr false, hr true]⟩
    linarith [hhit false]

omit [Nonempty Salt] in
/-- Single-challenge `(P, T)`-`BF-ROM` bound over a uniform hidden offset `s` conditioned on a
cylinder `J = z`. -/
public theorem abs_leaf_diff_single_le {P T : ℕ}
    (O : BitFixingOracle (SaltedOTExtDomain Salt k m) (BitString msgLen) P)
    (a : Salt) {J : Finset (SaltedOTExtDomain Salt k m)}
    {z : SaltedOTExtDomain Salt k m → BitString msgLen} (hJI : Disjoint J O.fixed)
    (t : Fin m → BitString k) (needNeZero idealRight : Bool)
    (realP : Bool → BitString k → ProbOracleComp (fun _ : SaltedOTExtDomain Salt k m =>
      BitString msgLen) Bool)
    (blindP : Bool → (SaltedOTExtDomain Salt k m → BitString msgLen) →
      (Fin m → BitString msgLen) → ProbOracleComp (fun _ : SaltedOTExtDomain Salt k m =>
        BitString msgLen) Bool)
    (hrun : ∀ side s H v, (side = false ∨ idealRight = false) →
      (needNeZero = true → 0 < m → s ≠ 0) →
      Pr[(realP side s).run fun x => pure (plantShift a t s H v x)] =
        Pr[(blindP side H v).run fun x => pure (plantShift a t s H v x)])
    (hideal : idealRight = true → ∀ s H,
      Pr[(realP true s).run fun x => pure (H x)] =
        ∑ v : Fin m → BitString msgLen,
          (uniformOracle (Fin m) (BitString msgLen) v).toReal *
            Pr[(blindP true H v).run fun x => pure (H x)])
    (hblind : ∀ H,
      ∑ v : Fin m → BitString msgLen,
        (uniformOracle (Fin m) (BitString msgLen) v).toReal *
          Pr[(blindP false H v).run fun x => pure (H x)] =
      ∑ v : Fin m → BitString msgLen,
        (uniformOracle (Fin m) (BitString msgLen) v).toReal *
          Pr[(blindP true H v).run fun x => pure (H x)])
    (hqbd : ∀ side H v, (blindP side H v).IsQueryBounded T) :
    |(Fintype.card (BitString k) : ℝ)⁻¹ * ∑ s : BitString k,
        (cylinderAcc O.toPMF J z (realP false s) - cylinderAcc O.toPMF J z (realP true s))| ≤
      (((O.fixed.filter fun q => q.1 = a).card + J.card +
          (if needNeZero then min 1 m else 0) +
          (if idealRight then T else 2 * T) : ℕ) : ℝ) /
        (Fintype.card (BitString k) : ℝ) * Pr[O.toPMF, {H | ∀ x ∈ J, H x = z x}] := by
  let O' := refineOracle O J z
  let bad (s : BitString k) : Prop :=
    (needNeZero = true ∧ 0 < m ∧ s = 0) ∨ ¬ Disjoint (shiftCoordSet a t s) (O.fixed ∪ J)
  classical
  let hit (side : Bool) (s : BitString k) : ℝ :=
    ∑ H, (O'.toPMF H).toReal * ∑ v : Fin m → BitString msgLen,
      (uniformOracle (Fin m) (BitString msgLen) v).toReal *
        Pr[evalFlagSet H (shiftCoordSet a t s) false (blindP side H v)]
  have hterm (s : BitString k) :
      |cylinderAcc O.toPMF J z (realP false s) - cylinderAcc O.toPMF J z (realP true s)| ≤
        Pr[O.toPMF, {H | ∀ x ∈ J, H x = z x}] *
        ((if bad s then (1 : ℝ) else 0) + hit false s + if idealRight then 0 else hit true s) := by
    let r (side : Bool) : ℝ :=
      ∑ H, (O'.toPMF H).toReal * Pr[(realP side s).run fun x => pure (H x)]
    let b (side : Bool) : ℝ := ∑ H, (O'.toPMF H).toReal * ∑ v : Fin m → BitString msgLen,
      (uniformOracle (Fin m) (BitString msgLen) v).toReal *
        Pr[(blindP side H v).run fun x => pure (H x)]
    change |(∑ H, if ∀ x ∈ J, H x = z x then (O.toPMF H).toReal * _ else 0) -
      (∑ H, if ∀ x ∈ J, H x = z x then (O.toPMF H).toReal * _ else 0)| ≤ _
    rw [cylinder_toReal_eq_mul_refine O hJI, cylinder_toReal_eq_mul_refine O hJI,
      ← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    have hok (hb : decide (bad s) = false) (side : Bool) (hs : side = false ∨ idealRight = false) :
        |r side - b side| ≤ hit side s :=
      avg_plant_sub_le O' a t s (show Disjoint _ (O.fixed ∪ J) from by simp_all [bad])
        (realP side s) (blindP side)
        (fun H v => hrun side s H v hs fun hn hm hs0 => by simp_all [bad]) (hqbd side)
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    simpa only [decide_eq_true_eq] using abs_branch_le (decide (bad s)) idealRight r b (hit · s)
      (fun _ => ⟨by positivity,
        pmf_sum_mul_le_of_le O'.toPMF _ 1 fun _ => Probability.PMF.toReal_apply_le_one _ _⟩)
      (fun _ => by positivity)
      (fun hb => hok hb false (Or.inl rfl)) (fun hb hi => hok hb true (Or.inr hi))
      (fun hi => Finset.sum_congr rfl fun H _ => congrArg _ (hideal hi s H))
      (Finset.sum_congr rfl fun H _ => congrArg _ (hblind H))
  have hsum_hit (side : Bool) : ∑ s : BitString k, hit side s ≤ (T : ℝ) := by
    rw [show (∑ s, hit side s) = ∑ H, (O'.toPMF H).toReal * ∑ v,
        (uniformOracle (Fin m) (BitString msgLen) v).toReal *
          ∑ s, Pr[evalFlagSet H (shiftCoordSet a t s) false (blindP side H v)] by
      simp_rw [hit, Finset.mul_sum]
      exact Finset.sum_comm.trans (Finset.sum_congr rfl fun H _ => Finset.sum_comm)]
    exact pmf_sum_mul_le_of_le O'.toPMF _ (T : ℝ) fun H =>
      pmf_sum_mul_le_of_le (uniformOracle (Fin m) (BitString msgLen)) _ (T : ℝ) fun v =>
        sum_prob_evalFlagSet_shift_le H a t (hqbd side H v)
  have hbad_card : ((Finset.univ.filter bad).card : ℝ) ≤
      (((O.fixed.filter fun q => q.1 = a).card + J.card +
        (if needNeZero then min 1 m else 0) : ℕ) : ℝ) := by
    exact_mod_cast card_bad_s_le O a J t needNeZero
  rw [abs_mul, abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun s _ => hterm s)) (by positivity)).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_boole]
  have hsum_le : ((Finset.univ.filter bad).card : ℝ) + ∑ s : BitString k, hit false s +
      ∑ s : BitString k, (if idealRight then (0 : ℝ) else hit true s) ≤
      (((O.fixed.filter fun q => q.1 = a).card + J.card +
        (if needNeZero then min 1 m else 0) + (if idealRight then T else 2 * T) : ℕ) : ℝ) := by
    cases idealRight <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, Finset.sum_const_zero] at hbad_card ⊢ <;>
      linarith [hbad_card, hsum_hit false, hsum_hit true]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_le ENNReal.toReal_nonneg)
    (by positivity)).trans_eq (by ring)

omit [Nonempty Salt] in
/-- Inductive `(P, T)`-`BF-ROM` bound over stage-1 query-bounded programs conditioned on a
cylinder `J = z`. -/
public theorem abs_avg_s_cyl_shift_le {P T : ℕ}
    (O : BitFixingOracle (SaltedOTExtDomain Salt k m) (BitString msgLen) P)
    (a : Salt) (t : α → Fin m → BitString k) (needNeZero idealRight : Bool)
    (realC : Bool → BitString k → α → ProbOracleComp (fun _ : SaltedOTExtDomain Salt k m =>
      BitString msgLen) Bool)
    (blindP : Bool → α → (SaltedOTExtDomain Salt k m → BitString msgLen) →
      (Fin m → BitString msgLen) → ProbOracleComp (fun _ : SaltedOTExtDomain Salt k m =>
        BitString msgLen) Bool)
    (hrun : ∀ side s ch H v, (side = false ∨ idealRight = false) →
      (needNeZero = true → 0 < m → s ≠ 0) →
      Pr[(realC side s ch).run fun x => pure (plantShift a (t ch) s H v x)] =
        Pr[(blindP side ch H v).run fun x => pure (plantShift a (t ch) s H v x)])
    (hideal : idealRight = true → ∀ s ch H,
      Pr[(realC true s ch).run fun x => pure (H x)] =
        ∑ v : Fin m → BitString msgLen,
          (uniformOracle (Fin m) (BitString msgLen) v).toReal *
            Pr[(blindP true ch H v).run fun x => pure (H x)])
    (hblind : ∀ ch H,
      ∑ v : Fin m → BitString msgLen,
        (uniformOracle (Fin m) (BitString msgLen) v).toReal *
          Pr[(blindP false ch H v).run fun x => pure (H x)] =
      ∑ v : Fin m → BitString msgLen,
        (uniformOracle (Fin m) (BitString msgLen) v).toReal *
          Pr[(blindP true ch H v).run fun x => pure (H x)])
    (hqbd : ∀ side ch H v, (blindP side ch H v).IsQueryBounded T)
    {n : ℕ} {p : ProbOracleComp (fun _ : SaltedOTExtDomain Salt k m => BitString msgLen) (α ⊕ Bool)}
    (hp : p.IsQueryBounded n) :
    ∀ {J : Finset (SaltedOTExtDomain Salt k m)}
      {z : SaltedOTExtDomain Salt k m → BitString msgLen}, Disjoint J O.fixed →
      |(Fintype.card (BitString k) : ℝ)⁻¹ * ∑ s : BitString k,
          (cylinderAcc O.toPMF J z (p >>= Sum.elim (realC false s) pure) -
           cylinderAcc O.toPMF J z (p >>= Sum.elim (realC true s) pure))| ≤
        (((O.fixed.filter fun q => q.1 = a).card + J.card + n +
            (if needNeZero then min 1 m else 0) +
            (if idealRight then T else 2 * T) : ℕ) : ℝ) /
          (Fintype.card (BitString k) : ℝ) * Pr[O.toPMF, {H | ∀ x ∈ J, H x = z x}] := by
  induction hp with
  | pure resp n' =>
    intro J z hJI
    cases resp with
    | inr g =>
      simp only [pure_bind, Sum.elim_inr, sub_self, Finset.sum_const_zero, mul_zero, abs_zero]
      exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ENNReal.toReal_nonneg
    | inl ch =>
      simp only [pure_bind, Sum.elim_inl]
      refine (abs_leaf_diff_single_le O a hJI (t ch) needNeZero idealRight
        (fun side s => realC side s ch) (fun side => blindP side ch)
        (fun side s H v hs hne => hrun side s ch H v hs hne)
        (fun hid s H => hideal hid s ch H) (hblind ch) (fun side => hqbd side ch)).trans ?_
      have hnat : (O.fixed.filter fun q => q.1 = a).card + J.card +
            (if needNeZero then min 1 m else 0) + (if idealRight then T else 2 * T) ≤
          (O.fixed.filter fun q => q.1 = a).card + J.card + n' +
            (if needNeZero then min 1 m else 0) + (if idealRight then T else 2 * T) := by omega
      gcongr
  | liftBind q cont n' _ ih =>
    intro J z hJI
    cases q with
    | inl d =>
      simp_rw [bind_assoc, cylinderAcc_query_inl O.toPMF J z d, ← mul_sub, ← Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      rw [Finset.sum_comm, mul_left_comm, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (d + 1))), Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun c _ => ih c hJI))
        (inv_nonneg.mpr (Nat.cast_nonneg (d + 1)))).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        inv_mul_cancel_left₀ (by positivity)]
      simp only [Sum.elim_inl, add_zero]
    | inr q =>
      by_cases hqI : q ∈ O.fixed
      · simp_rw [bind_assoc, cylinderAcc_query_inr_fixed O.toPMF J z
          (fun H hH => (O.mem_support_toPMF_iff H).mp hH) hqI]
        refine (ih (O.vals q) hJI).trans ?_
        gcongr
        omega
      · by_cases hqJ : q ∈ J
        · simp_rw [bind_assoc, cylinderAcc_query_inr_mem O.toPMF z hqJ]
          refine (ih (z q) hJI).trans ?_
          gcongr
          omega
        · simp_rw [bind_assoc, cylinderAcc_split_coord O.toPMF z hqJ, ← Finset.sum_sub_distrib]
          rw [Finset.sum_comm, Finset.mul_sum]
          have hJI' : Disjoint (insert q J) O.fixed := Finset.disjoint_insert_left.mpr ⟨hqI, hJI⟩
          have hcard : (O.fixed.filter fun q => q.1 = a).card + (insert q J).card + n' =
              (O.fixed.filter fun q => q.1 = a).card + J.card + (n' + 1) := by
            rw [Finset.card_insert_of_notMem hqJ]
            omega
          simp only [Sum.elim_inr]
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          refine (Finset.sum_le_sum (g := fun r =>
            (((O.fixed.filter fun q => q.1 = a).card + J.card + (n' + 1) +
                (if needNeZero then min 1 m else 0) + (if idealRight then T else 2 * T) : ℕ) : ℝ) /
              (Fintype.card (BitString k) : ℝ) *
              Pr[O.toPMF, {H | ∀ x ∈ insert q J, H x = Function.update z q r x}])
            fun r _ => (ih r hJI').trans_eq (by rw [hcard])).trans_eq ?_
          rw [← Finset.mul_sum, sum_cylinder_insert_eq O z hJI hqI hqJ]

/-- Generic `(P, T)`-`BF-ROM` bound for two-stage adaptive adversaries receiving a uniformly
salted, hidden-offset-shifted oracle tuple `{(a, t ch j + s, j)}`. -/
public theorem bfrom_shift_challenge_le {P T : ℕ}
    (O : BitFixingOracle (SaltedOTExtDomain Salt k m) (BitString msgLen) P)
    (B : Salt ⊕ β → ProbOracleComp (fun _ : SaltedOTExtDomain Salt k m => BitString msgLen)
      (α ⊕ Bool))
    (hB : ∀ c, (B c).IsQueryBounded T)
    (t : α → Fin m → BitString k) (needNeZero idealRight : Bool)
    (realC : Bool → Salt → BitString k → α →
      ProbOracleComp (fun _ : SaltedOTExtDomain Salt k m => BitString msgLen) Bool)
    (blindP : Bool → Salt → α → (SaltedOTExtDomain Salt k m → BitString msgLen) →
      (Fin m → BitString msgLen) →
      ProbOracleComp (fun _ : SaltedOTExtDomain Salt k m => BitString msgLen) Bool)
    (hrun : ∀ side a s ch H v, (side = false ∨ idealRight = false) →
      (needNeZero = true → 0 < m → s ≠ 0) →
      Pr[(realC side a s ch).run fun x => pure (plantShift a (t ch) s H v x)] =
        Pr[(blindP side a ch H v).run fun x => pure (plantShift a (t ch) s H v x)])
    (hideal : idealRight = true → ∀ a s ch H,
      Pr[(realC true a s ch).run fun x => pure (H x)] =
        ∑ v : Fin m → BitString msgLen,
          (uniformOracle (Fin m) (BitString msgLen) v).toReal *
            Pr[(blindP true a ch H v).run fun x => pure (H x)])
    (hblind : ∀ a ch H,
      ∑ v : Fin m → BitString msgLen,
        (uniformOracle (Fin m) (BitString msgLen) v).toReal *
          Pr[(blindP false a ch H v).run fun x => pure (H x)] =
      ∑ v : Fin m → BitString msgLen,
        (uniformOracle (Fin m) (BitString msgLen) v).toReal *
          Pr[(blindP true a ch H v).run fun x => pure (H x)])
    (hqbd : ∀ side a ch H v, (blindP side a ch H v).IsQueryBounded T) :
    |(Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card (BitString k) : ℝ)⁻¹ *
        ∑ s : BitString k,
          (Pr[evalAgainstOracle O.toPMF (B (.inl a) >>= Sum.elim (realC false a s) pure)] -
           Pr[evalAgainstOracle O.toPMF (B (.inl a) >>= Sum.elim (realC true a s) pure)])| ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card (BitString k) : ℝ)) +
        (((if idealRight then 2 * T else 3 * T) +
            (if needNeZero then min 1 m else 0) : ℕ) : ℝ) /
          (Fintype.card (BitString k) : ℝ) := by
  have hSalt : (0 : ℝ) < Fintype.card Salt := by exact_mod_cast Fintype.card_pos (α := Salt)
  have hK : (0 : ℝ) < Fintype.card (BitString k) := by
    exact_mod_cast Fintype.card_pos (α := BitString k)
  let z₀ : SaltedOTExtDomain Salt k m → BitString msgLen := fun _ _ => false
  have hstep (a : Salt) :
      |(Fintype.card (BitString k) : ℝ)⁻¹ * ∑ s : BitString k,
        (Pr[evalAgainstOracle O.toPMF (B (.inl a) >>= Sum.elim (realC false a s) pure)] -
         Pr[evalAgainstOracle O.toPMF (B (.inl a) >>= Sum.elim (realC true a s) pure)])| ≤
        (((O.fixed.filter fun q => q.1 = a).card +
            ((if idealRight then 2 * T else 3 * T) +
              (if needNeZero then min 1 m else 0)) : ℕ) : ℝ) /
          (Fintype.card (BitString k) : ℝ) := by
    have h := abs_avg_s_cyl_shift_le O a t needNeZero idealRight
      (fun side => realC side a) (fun side => blindP side a)
      (fun side s ch H v hs hne => hrun side a s ch H v hs hne)
      (fun hid s ch H => hideal hid a s ch H) (hblind a) (fun side => hqbd side a)
      (hB (.inl a)) (J := ∅) (z := z₀) (Finset.disjoint_empty_left _)
    have hcyl1 : Pr[O.toPMF, {H | ∀ x ∈ (∅ : Finset (SaltedOTExtDomain Salt k m)), H x = z₀ x}] =
        1 := by
      have := O.toPMF_cylinder_toReal (J := ∅) (Finset.disjoint_empty_left _) z₀
      simpa using this
    simp only [cylinderAcc_empty, Finset.card_empty, add_zero, hcyl1, mul_one] at h
    refine h.trans_eq ?_
    congr 1
    cases idealRight <;> simp <;> ring
  have hbad_sum : ∑ a : Salt, ((O.fixed.filter fun q => q.1 = a).card : ℝ) ≤ (P : ℝ) := by
    exact_mod_cast (Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _).symm.trans_le
      O.card_le
  rw [abs_mul, abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun a _ => hstep a)) (by positivity)).trans ?_
  simp_rw [Nat.cast_add, add_div, Finset.sum_add_distrib, ← Finset.sum_div,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [mul_add, mul_add]
  have h1 : (Fintype.card Salt : ℝ)⁻¹ *
      ((∑ a : Salt, ((O.fixed.filter fun q => q.1 = a).card : ℝ)) /
        (Fintype.card (BitString k) : ℝ)) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card (BitString k) : ℝ)) := by
    have : (Fintype.card Salt : ℝ)⁻¹ *
        ((∑ a : Salt, ((O.fixed.filter fun q => q.1 = a).card : ℝ)) /
          (Fintype.card (BitString k) : ℝ)) =
        (∑ a : Salt, ((O.fixed.filter fun q => q.1 = a).card : ℝ)) /
          ((Fintype.card Salt : ℝ) * (Fintype.card (BitString k) : ℝ)) := by
      field_simp [hSalt.ne', hK.ne']
    rw [this]
    gcongr
  have h2 (c : ℕ) : (Fintype.card Salt : ℝ)⁻¹ *
        ((Fintype.card Salt : ℝ) * (c : ℝ) / (Fintype.card (BitString k) : ℝ)) =
      (c : ℝ) / (Fintype.card (BitString k) : ℝ) := by
    field_simp [hSalt.ne', hK.ne']
  rw [h2 (if idealRight then 2 * T else 3 * T), h2 (if needNeZero then min 1 m else 0)]
  linarith

end CylinderShift

end Cslib.Crypto.AIROM.SaltedOTExt.Internal
