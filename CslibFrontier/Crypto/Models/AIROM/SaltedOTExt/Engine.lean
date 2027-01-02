/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedOTExt.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedOTExt.SetPlant
import CslibFrontier.Languages.Probabilistic.Oracle.Latch
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Internal Cylinder-Shift Engine for Salted IKNP OT Extension

Internal helper module (not re-exported by `CslibFrontier.Crypto.Models.AIROM.SaltedOTExt`).
Provides the private challenge specification `ShiftSpec`, single-challenge and inductive cylinder
bounds (`abs_leaf_diff_single_le`, `abs_avg_s_cyl_shift_le`), and the generic two-stage `BF-ROM`
correlation-robustness theorem `bfrom_shift_challenge_le` built on
`CslibFrontier.Crypto.Models.AIROM.SaltedOTExt.SetPlant` and
`CslibFrontier.Languages.Probabilistic.Oracle.Latch`.
-/

namespace Cslib.Crypto.AIROM.SaltedOTExt.Internal

open Cslib.ProbOracleComp
open scoped Probability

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

/-- Bundled specification of a fixed-salt shifted-challenge experiment pair for `Engine.lean`. -/
private structure ShiftSpec (Salt α : Type) (k m msgLen T : ℕ) where
  /-- Fixed public salt `a`. -/
  a : Salt
  /-- Challenge input rows `t ch : Fin m -> BitString k`. -/
  t : α → Fin m → BitString k
  /-- Whether `s != 0` is required when `0 < m` (e.g. to separate keep and hide coordinates). -/
  needNeZero : Bool
  /-- Whether the right (`true`) branch is already idealized as uniform `v`. -/
  idealRight : Bool
  /-- Real/ideal stage-2 program on each branch `side`, offset `s`, and challenge `ch`. -/
  realC : Bool → BitString k → α →
    ProbOracleComp (fun _ : SaltedOTExtDomain Salt k m => BitString msgLen) Bool
  /-- Blinded stage-2 program taking the planted tuple `v` explicitly instead of querying `s`. -/
  blindP : Bool → α → (SaltedOTExtDomain Salt k m → BitString msgLen) →
    (Fin m → BitString msgLen) →
    ProbOracleComp (fun _ : SaltedOTExtDomain Salt k m => BitString msgLen) Bool
  /-- Under `plantShift a (t ch) s H v`, `realC` matches `blindP` on non-idealized branches. -/
  hrun : ∀ side s ch H v, (side = false ∨ idealRight = false) →
    (needNeZero = true → 0 < m → s ≠ 0) →
    Pr[(realC side s ch).run fun x => pure (plantShift a (t ch) s H v x)] =
      Pr[(blindP side ch H v).run fun x => pure (plantShift a (t ch) s H v x)]
  /-- When `idealRight = true`, the right branch equals the uniform-`v` average of `blindP`. -/
  hideal : idealRight = true → ∀ s ch H,
    Pr[(realC true s ch).run fun x => pure (H x)] =
      ∑ v : Fin m → BitString msgLen,
        (uniformOracle (Fin m) (BitString msgLen) v).toReal *
          Pr[(blindP true ch H v).run fun x => pure (H x)]
  /-- The uniform-`v` blinded averages agree between the left and right branches. -/
  hblind : ∀ ch H,
    ∑ v : Fin m → BitString msgLen,
      (uniformOracle (Fin m) (BitString msgLen) v).toReal *
        Pr[(blindP false ch H v).run fun x => pure (H x)] =
    ∑ v : Fin m → BitString msgLen,
      (uniformOracle (Fin m) (BitString msgLen) v).toReal *
        Pr[(blindP true ch H v).run fun x => pure (H x)]
  /-- Every blinded stage-2 program is `T`-query bounded. -/
  hqbd : ∀ side ch H v, (blindP side ch H v).IsQueryBounded T

private theorem cylinder_toReal_eq_mul_refine {D R : Type}
    [Fintype D] [DecidableEq D] [Fintype R] [Nonempty R] [DecidableEq R] {P : ℕ}
    (O : BitFixingOracle D R P) {J : Finset D} {z : D → R} (hJI : Disjoint J O.fixed)
    (g : (D → R) → ℝ) :
    (∑ H : D → R, if ∀ x ∈ J, H x = z x then (O.toPMF H).toReal * g H else 0) =
      Pr[O.toPMF, {H | ∀ x ∈ J, H x = z x}] *
        ∑ H : D → R, ((refineOracle O J z).toPMF H).toReal * g H := by
  let O' := refineOracle O J z
  rw [O.toPMF_cylinder_toReal hJI z, Finset.mul_sum]
  refine Finset.sum_congr rfl fun H _ => ?_
  have hfac : (if ∀ x ∈ J, H x = z x then (O.toPMF H).toReal else 0) =
      (1 / (Fintype.card R : ℝ) ^ J.card) * (O'.toPMF H).toReal := by
    rw [O.toPMF_eq_pi, O'.toPMF_eq_pi, Probability.PMF.pi_apply, Probability.PMF.pi_apply,
      ENNReal.toReal_prod, ENNReal.toReal_prod,
      show 1 / (Fintype.card R : ℝ) ^ J.card =
        ∏ d : D, if d ∈ J then (Fintype.card R : ℝ)⁻¹ else 1 by simp [one_div],
      ← Finset.prod_mul_distrib]
    by_cases hJ : ∀ x ∈ J, H x = z x
    · rw [ite_eq_left hJ]
      refine Finset.prod_congr rfl fun d _ => ?_
      by_cases hdJ : d ∈ J
      · simp [O', refineOracle, hdJ, Finset.disjoint_left.mp hJI hdJ, hJ d hdJ, PMF.pure_apply]
      · by_cases hdI : d ∈ O.fixed <;> simp [O', refineOracle, hdJ, hdI]
    · push Not at hJ
      obtain ⟨x, hxJ, hne⟩ := hJ
      rw [ite_eq_right fun h => hne (h x hxJ)]
      exact (Finset.prod_eq_zero (Finset.mem_univ x) (by
        simp [O', refineOracle, hxJ, Finset.disjoint_left.mp hJI hxJ, hne, PMF.pure_apply])).symm
  rw [← mul_assoc, ← hfac, ite_mul, zero_mul]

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
private theorem avg_plant_sub_le {P T : ℕ}
    (O' : BitFixingOracle (SaltedOTExtDomain Salt k m) (BitString msgLen) P)
    (sp : ShiftSpec Salt α k m msgLen T) (ch : α) (side : Bool) (s : BitString k)
    (hfree : Disjoint (shiftCoordSet sp.a (sp.t ch) s) O'.fixed)
    (hs : side = false ∨ sp.idealRight = false)
    (hne : sp.needNeZero = true → 0 < m → s ≠ 0) :
    |(∑ H, (O'.toPMF H).toReal * Pr[(sp.realC side s ch).run fun x => pure (H x)]) -
      (∑ H, (O'.toPMF H).toReal * ∑ v, (uniformOracle (Fin m) (BitString msgLen) v).toReal *
        Pr[(sp.blindP side ch H v).run fun x => pure (H x)])| ≤
      ∑ H, (O'.toPMF H).toReal * ∑ v, (uniformOracle (Fin m) (BitString msgLen) v).toReal *
        predHitProb H (fun q => decide (shiftProj sp.a (sp.t ch) q = some s))
          (sp.blindP side ch H v) := by
  have hrew : (O'.toPMF.bind fun H => (uniformOracle (Fin m) (BitString msgLen)).map
      (plantShift sp.a (sp.t ch) s H)) = O'.toPMF := by
    simpa only [PMF.map, Function.comp_def, plantShift, PMF.bind_pure] using
      O'.toPMF_bind_bind_extend (shiftEmb_injective sp.a (sp.t ch) s)
        (fun j hj => Finset.disjoint_left.mp hfree (by simp [shiftCoordSet]) hj) PMF.pure
  have hlhs : ∑ H, (O'.toPMF H).toReal * Pr[(sp.realC side s ch).run fun x => pure (H x)] =
      ∑ H, (O'.toPMF H).toReal * ∑ v, (uniformOracle (Fin m) (BitString msgLen) v).toReal *
        Pr[(sp.realC side s ch).run fun x => pure (plantShift sp.a (sp.t ch) s H v x)] := by
    conv_lhs => rw [← hrew]
    rw [Probability.PMF.sum_bind_mul]
    exact Finset.sum_congr rfl fun H _ => by rw [Probability.PMF.sum_map_mul]
  rw [hlhs, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun H _ => ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, ← Finset.sum_sub_distrib]
  refine mul_le_mul_of_nonneg_left
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => ?_))
    ENNReal.toReal_nonneg
  rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, sp.hrun side s ch H v hs hne]
  exact mul_le_mul_of_nonneg_left
    (abs_run_agree_sub_le (plantShift sp.a (sp.t ch) s H v) H
      (fun q => decide (shiftProj sp.a (sp.t ch) q = some s))
      (fun q hq => plantShift_apply_of_notMem sp.a (sp.t ch) s H v
        (by simpa [mem_shiftCoordSet_iff_shiftProj] using hq))
      (sp.blindP side ch H v))
    ENNReal.toReal_nonneg

omit [Fintype Salt] [Nonempty Salt] in
private theorem card_bad_s_le {P : ℕ}
    (O : BitFixingOracle (SaltedOTExtDomain Salt k m) (BitString msgLen) P)
    (a : Salt) (J : Finset (SaltedOTExtDomain Salt k m)) (t : Fin m → BitString k)
    (needNeZero : Bool) :
    (Finset.univ.filter fun s : BitString k =>
        (needNeZero = true ∧ 0 < m ∧ s = 0) ∨
          ¬ Disjoint (shiftCoordSet a t s) (O.fixed ∪ J)).card ≤
      (O.fixed.filter fun q => q.1 = a).card + J.card + (if needNeZero then min 1 m else 0) := by
  let s0 : Finset (BitString k) := if needNeZero = true ∧ 0 < m then {0} else ∅
  let sHit (F : Finset (SaltedOTExtDomain Salt k m)) :=
    Finset.univ.filter fun s => ¬ Disjoint (shiftCoordSet a t s) F
  have hc0 : s0.card ≤ if needNeZero then min 1 m else 0 := by
    cases needNeZero <;> by_cases hm : 0 < m <;> simp [s0, hm]
    omega
  refine ((Finset.card_le_card (t := s0 ∪ (sHit O.fixed ∪ sHit J)) fun s hs => ?_).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add hc0 ((Finset.card_union_le _ _).trans
      (Nat.add_le_add (card_s_hit_finset_le a t O.fixed)
        ((card_s_hit_finset_le a t J).trans (Finset.card_filter_le J _))))))).trans_eq (by omega)
  rcases (Finset.mem_filter.mp hs).2 with ⟨hn, hm, rfl⟩ | hnd
  · simp [s0, hn, hm]
  · rw [Finset.disjoint_union_right, not_and_or] at hnd
    rcases hnd with h1 | h2 <;> simp [sHit, *]

private theorem abs_branch_le (bad idealRight : Bool) (r b hit : Bool → ℝ)
    (hr : ∀ s, 0 ≤ r s ∧ r s ≤ 1) (hhit : ∀ s, 0 ≤ hit s)
    (h0 : bad = false → |r false - b false| ≤ hit false)
    (h1 : bad = false → idealRight = false → |r true - b true| ≤ hit true)
    (hideal : idealRight = true → r true = b true) (hblind : b false = b true) :
    |r false - r true| ≤ (if bad then (1 : ℝ) else 0) + hit false +
      if idealRight then 0 else hit true := by
  have habs : |r false - r true| ≤ 1 := abs_sub_le_iff.mpr
    ⟨by linarith [hr false, hr true], by linarith [hr false, hr true]⟩
  cases bad <;> cases idealRight <;> simp only [Bool.false_eq_true, ↓reduceIte, zero_add, add_zero]
  · linarith [abs_sub_le (r false) (b true) (r true), abs_sub_comm (r true) (b true),
      hblind ▸ h0 rfl, h1 rfl rfl]
  · simpa only [hideal rfl, ← hblind] using h0 rfl
  · linarith [habs, hhit false, hhit true]
  · linarith [habs, hhit false]

omit [Nonempty Salt] in
/-- Single-challenge `(P, T)`-`BF-ROM` bound over a uniform hidden offset `s` conditioned on a
cylinder `J = z`. -/
private theorem abs_leaf_diff_single_le {P T : ℕ}
    (O : BitFixingOracle (SaltedOTExtDomain Salt k m) (BitString msgLen) P)
    (sp : ShiftSpec Salt α k m msgLen T) (ch : α)
    {J : Finset (SaltedOTExtDomain Salt k m)}
    {z : SaltedOTExtDomain Salt k m → BitString msgLen} (hJI : Disjoint J O.fixed) :
    |(Fintype.card (BitString k) : ℝ)⁻¹ * ∑ s : BitString k,
        (cylinderAcc O.toPMF J z (sp.realC false s ch) -
          cylinderAcc O.toPMF J z (sp.realC true s ch))| ≤
      (((O.fixed.filter fun q => q.1 = sp.a).card + J.card +
          (if sp.needNeZero then min 1 m else 0) +
          (if sp.idealRight then T else 2 * T) : ℕ) : ℝ) /
        (Fintype.card (BitString k) : ℝ) * Pr[O.toPMF, {H | ∀ x ∈ J, H x = z x}] := by
  let O' := refineOracle O J z
  let bad (s : BitString k) : Prop := (sp.needNeZero = true ∧ 0 < m ∧ s = 0) ∨
    ¬ Disjoint (shiftCoordSet sp.a (sp.t ch) s) (O.fixed ∪ J)
  let p s q := decide (shiftProj sp.a (sp.t ch) q = some s)
  let u := uniformOracle (Fin m) (BitString msgLen)
  classical
  let hit side s : ℝ :=
    ∑ H, (O'.toPMF H).toReal * ∑ v, (u v).toReal * predHitProb H (p s) (sp.blindP side ch H v)
  have hterm (s : BitString k) :
      |cylinderAcc O.toPMF J z (sp.realC false s ch) -
        cylinderAcc O.toPMF J z (sp.realC true s ch)| ≤
        Pr[O.toPMF, {H | ∀ x ∈ J, H x = z x}] *
          ((if bad s then (1 : ℝ) else 0) + hit false s +
            if sp.idealRight then 0 else hit true s) := by
    rw [cylinderAcc, cylinderAcc, cylinder_toReal_eq_mul_refine O hJI,
      cylinder_toReal_eq_mul_refine O hJI, ← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    simpa only [decide_eq_true_eq] using abs_branch_le (decide (bad s)) sp.idealRight
      (fun side => ∑ H, (O'.toPMF H).toReal * Pr[(sp.realC side s ch).run fun x => pure (H x)])
      (fun side => ∑ H, (O'.toPMF H).toReal * ∑ v, (u v).toReal *
          Pr[(sp.blindP side ch H v).run fun x => pure (H x)])
      (hit · s)
      (fun _ => ⟨by positivity,
        Probability.PMF.sum_mul_le O'.toPMF _ 1 fun _ => Probability.PMF.toReal_apply_le_one _ _⟩)
      (fun _ => by dsimp only [hit, predHitProb]; positivity)
      (fun hb => avg_plant_sub_le O' sp ch false s (by simp_all [bad, O', refineOracle])
        (Or.inl rfl) fun hn hm hs0 => by simp_all [bad])
      (fun hb hi => avg_plant_sub_le O' sp ch true s (by simp_all [bad, O', refineOracle])
        (Or.inr hi) fun hn hm hs0 => by simp_all [bad])
      (fun hi => Finset.sum_congr rfl fun H _ => congrArg _ (sp.hideal hi s ch H))
      (Finset.sum_congr rfl fun H _ => congrArg _ (sp.hblind ch H))
  have hsum_hit (side : Bool) : ∑ s : BitString k, hit side s ≤ (T : ℝ) := by
    rw [show ∑ s, hit side s = ∑ H, (O'.toPMF H).toReal * ∑ v, (u v).toReal *
          ∑ s, predHitProb H (p s) (sp.blindP side ch H v) by
      simpa only [hit, Finset.mul_sum] using
        Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)]
    exact Probability.PMF.sum_mul_le O'.toPMF _ (T : ℝ) fun H =>
      Probability.PMF.sum_mul_le _ _ (T : ℝ) fun v =>
        sum_predHitProb_le H (shiftProj sp.a (sp.t ch)) (sp.hqbd side ch H v)
  have hbad_card : ((Finset.univ.filter bad).card : ℝ) ≤
      (((O.fixed.filter fun q => q.1 = sp.a).card + J.card +
        (if sp.needNeZero then min 1 m else 0) : ℕ) : ℝ) := by
    exact_mod_cast card_bad_s_le O sp.a J (sp.t ch) sp.needNeZero
  have hsum_le : ((Finset.univ.filter bad).card : ℝ) + ∑ s, hit false s +
      ∑ s, (if sp.idealRight then (0 : ℝ) else hit true s) ≤
      (((O.fixed.filter fun q => q.1 = sp.a).card + J.card +
        (if sp.needNeZero then min 1 m else 0) +
        (if sp.idealRight then T else 2 * T) : ℕ) : ℝ) := by
    cases sp.idealRight <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, Finset.sum_const_zero] at hbad_card ⊢ <;>
      linarith [hbad_card, hsum_hit false, hsum_hit true]
  rw [abs_mul, abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun s _ => hterm s)) (by positivity)).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_boole]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_le ENNReal.toReal_nonneg)
    (by positivity)).trans_eq (by ring)

omit [Nonempty Salt] in
/-- Inductive `(P, T)`-`BF-ROM` bound over stage-1 query-bounded programs conditioned on a
cylinder `J = z`. -/
private theorem abs_avg_s_cyl_shift_le {P T : ℕ}
    (O : BitFixingOracle (SaltedOTExtDomain Salt k m) (BitString msgLen) P)
    (sp : ShiftSpec Salt α k m msgLen T)
    {n : ℕ} {p : ProbOracleComp (fun _ : SaltedOTExtDomain Salt k m => BitString msgLen) (α ⊕ Bool)}
    (hp : p.IsQueryBounded n) :
    ∀ {J : Finset (SaltedOTExtDomain Salt k m)}
      {z : SaltedOTExtDomain Salt k m → BitString msgLen}, Disjoint J O.fixed →
      |(Fintype.card (BitString k) : ℝ)⁻¹ * ∑ s : BitString k,
          (cylinderAcc O.toPMF J z (p >>= Sum.elim (sp.realC false s) pure) -
           cylinderAcc O.toPMF J z (p >>= Sum.elim (sp.realC true s) pure))| ≤
        (((O.fixed.filter fun q => q.1 = sp.a).card + J.card + n +
            (if sp.needNeZero then min 1 m else 0) +
            (if sp.idealRight then T else 2 * T) : ℕ) : ℝ) /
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
      refine (abs_leaf_diff_single_le O sp ch hJI).trans ?_
      refine mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) (Nat.cast_nonneg _))
        ENNReal.toReal_nonneg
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
          have hcard : (O.fixed.filter fun q => q.1 = sp.a).card + (insert q J).card + n' =
              (O.fixed.filter fun q => q.1 = sp.a).card + J.card + (n' + 1) := by
            rw [Finset.card_insert_of_notMem hqJ]
            omega
          simp only [Sum.elim_inr]
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          refine (Finset.sum_le_sum (g := fun r =>
            (((O.fixed.filter fun q => q.1 = sp.a).card + J.card + (n' + 1) +
                (if sp.needNeZero then min 1 m else 0) +
                (if sp.idealRight then T else 2 * T) : ℕ) : ℝ) /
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
    let sp : ShiftSpec Salt α k m msgLen T :=
      ⟨a, t, needNeZero, idealRight, (fun side => realC side a), (fun side => blindP side a),
        (fun side s ch H v hs hne => hrun side a s ch H v hs hne),
        (fun hid s ch H => hideal hid a s ch H), (hblind a), (fun side => hqbd side a)⟩
    have h := abs_avg_s_cyl_shift_le O sp
      (hB (.inl a)) (J := ∅) (z := z₀) (Finset.disjoint_empty_left _)
    have hcyl1 : Pr[O.toPMF, {H | ∀ x ∈ (∅ : Finset (SaltedOTExtDomain Salt k m)), H x = z₀ x}] =
        1 := by
      have := O.toPMF_cylinder_toReal (J := ∅) (Finset.disjoint_empty_left _) z₀
      simpa using this
    simp only [cylinderAcc_empty, Finset.card_empty, add_zero, hcyl1, mul_one] at h
    refine h.trans_eq ?_
    congr 1
    cases idealRight <;> simp [sp] <;> ring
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
