/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.Layouts.Gaussian.PairBound.Analytic
import CslibFrontier.Computability.Circuit.Frontier.Layouts.Gaussian.PairBound.CertTop
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Soundness of the fixed-point certificate checker and `pairCost_zero_le`

This module proves that every interval combinator, domain-tightening step (`clampBox`), leaf
verifier (`chkSchur`, `chkGram`, `chkShep`, `chkPlanar`), and the step-list checker `runSteps`
in `CertChecker.lean` is sound with respect to real arithmetic and Gaussian measure on `E`.
Combining soundness with `Cert.rootBoxI_certified` from `CertTop.lean` and the
dihedral `D_4` reduction `exists_admissiblePair_wlog` yields the unconditional matched-pair bound

`pairCost_zero_le : IsAdmissiblePair u → pairCost u 0 ≤ 27735 / 100000`.

## Main results

* `Cslib.Circuits.Frontier.Gaussian.PairBound.pairCost_zero_le`:
  `IsAdmissiblePair u → pairCost u 0 ≤ 27735 / 100000`.
* `Cslib.Circuits.Frontier.Gaussian.PairBound.pairCost_le`:
  `IsAdmissiblePair u → ∀ t, pairCost u t ≤ 27735 / 100000`.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace

namespace Cslib.Circuits.Frontier.Gaussian.PairBound

/-! ### Part 1: Fixed-point `10 ^ 8` interval semantics and combinator soundness -/

private noncomputable def valI (n : Int) : ℝ := (n : ℝ) / 100000000

private def MemI (x : ℝ) (v : Cert.Ival) : Prop :=
  valI v.lo ≤ x ∧ x ≤ valI v.hi

private theorem forceNat_eq {α : Type} (n : Nat) (k : Nat → α) :
    Cert.forceNat n k = k n := by
  cases n <;> rfl

private theorem nat_ble_false_iff {a b : Nat} : Nat.ble a b = false ↔ b < a := by
  rw [Bool.eq_false_iff, ne_eq, Nat.ble_eq]; omega

private theorem bindInt_eq {α : Type} (x : Int) (k : Int → α) :
    Cert.bindInt x k = k x := rfl

private theorem bindIval_eq {α : Type} (v : Cert.Ival) (k : Cert.Ival → α) :
    Cert.bindIval v k = k v := rfl

private theorem forceInt_eq {α : Type} (x : Int) (k : Int → α) :
    Cert.forceInt x k = k x := by
  cases x with
  | ofNat n | negSucc n => simp only [Cert.forceInt, forceNat_eq]

private theorem evalBox_eq (b : Cert.BoxI) : Cert.evalBox b = some b := by
  cases b
  simp only [Cert.evalBox, forceInt_eq]

private theorem negNat_eq (n : Nat) : Cert.negNat n = -(n : Int) := by
  cases n <;> rfl

private theorem intAdd_eq (a b : Int) : Cert.intAdd a b = a + b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => rfl
    | negSucc k =>
      dsimp only [Cert.intAdd, Cert.intAddPosNeg]
      cases h : Nat.ble (Nat.add k 1) m <;>
        simp only [Nat.ble_eq, nat_ble_false_iff, Nat.add_eq, Nat.sub_eq,
          Int.ofNat_eq_natCast, Int.negSucc_eq] at h ⊢ <;> omega
  | negSucc k =>
    cases b with
    | ofNat n =>
      dsimp only [Cert.intAdd, Cert.intAddNeg]
      cases h : Nat.ble (Nat.add k 1) n <;>
        simp only [Nat.ble_eq, nat_ble_false_iff, Nat.add_eq, Nat.sub_eq,
          Int.ofNat_eq_natCast, Int.negSucc_eq] at h ⊢ <;> omega
    | negSucc j =>
      dsimp only [Cert.intAdd, Cert.intAddNeg]
      simp only [Nat.add_eq, Int.negSucc_eq]; omega

private theorem intSub_eq (a b : Int) : Cert.intSub a b = a - b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      dsimp only [Cert.intSub]
      cases h : Nat.ble n m <;>
        simp only [Nat.ble_eq, nat_ble_false_iff, Nat.sub_eq,
          Int.ofNat_eq_natCast, Int.negSucc_eq] at h ⊢ <;> omega
    | negSucc k =>
      dsimp only [Cert.intSub]
      simp only [Nat.add_eq, Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
  | negSucc k =>
    cases b with
    | ofNat n =>
      dsimp only [Cert.intSub, Cert.intSubNeg]
      simp only [Nat.add_eq, Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
    | negSucc j =>
      dsimp only [Cert.intSub, Cert.intSubNeg]
      cases h : Nat.ble k j <;>
        simp only [Nat.ble_eq, nat_ble_false_iff, Nat.sub_eq,
          Int.ofNat_eq_natCast, Int.negSucc_eq] at h ⊢ <;> omega

private theorem intNeg_eq (a : Int) : Cert.intNeg a = -a := by
  cases a with
  | ofNat m => exact negNat_eq m
  | negSucc k => rfl

private theorem if_true_eq {α : Type*} {c : Bool} (hc : c = true) (x y : α) :
    (if c = true then x else y) = x := by rw [hc]; rfl

private theorem if_false_eq {α : Type*} {c : Bool} (hc : c = false) (x y : α) :
    (if c = true then x else y) = y := by rw [hc]; rfl

private theorem ible_iff (a b : Int) : Cert.ible a b = true ↔ a ≤ b := by
  cases a <;> cases b <;>
    simp only [Cert.ible, Nat.ble_eq, Bool.false_eq_true, true_iff, false_iff,
      Int.ofNat_eq_natCast, Int.negSucc_eq] <;> omega

private theorem ible_false_iff (a b : Int) : Cert.ible a b = false ↔ b < a := by
  rw [Bool.eq_false_iff, ne_eq, ible_iff]; omega

private theorem iblt_iff (a b : Int) : Cert.iblt a b = true ↔ a < b := by
  cases a <;> cases b <;>
    simp only [Cert.iblt, Nat.ble_eq, Bool.false_eq_true, true_iff, false_iff, Nat.add_eq,
      Int.ofNat_eq_natCast, Int.negSucc_eq] <;> omega

private theorem iblt_false_iff (a b : Int) : Cert.iblt a b = false ↔ b ≤ a := by
  rw [Bool.eq_false_iff, ne_eq, iblt_iff]; omega

private theorem imax_eq (a b : Int) : Cert.imax a b = max a b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      dsimp only [Cert.imax]
      cases h : Nat.ble m n <;>
        simp only [Nat.ble_eq, nat_ble_false_iff, Int.ofNat_eq_natCast] at h ⊢ <;> omega
    | negSucc k =>
      dsimp only [Cert.imax]
      simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]
      omega
  | negSucc k =>
    cases b with
    | ofNat n =>
      dsimp only [Cert.imax]
      simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]
      omega
    | negSucc j =>
      dsimp only [Cert.imax]
      cases h : Nat.ble j k <;>
        simp only [Nat.ble_eq, nat_ble_false_iff, Int.negSucc_eq] at h ⊢ <;> omega

private theorem imin_eq (a b : Int) : Cert.imin a b = min a b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      dsimp only [Cert.imin]
      cases h : Nat.ble m n <;>
        simp only [Nat.ble_eq, nat_ble_false_iff, Int.ofNat_eq_natCast] at h ⊢ <;> omega
    | negSucc k =>
      dsimp only [Cert.imin]
      simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]
      omega
  | negSucc k =>
    cases b with
    | ofNat n =>
      dsimp only [Cert.imin]
      simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]
      omega
    | negSucc j =>
      dsimp only [Cert.imin]
      cases h : Nat.ble j k <;>
        simp only [Nat.ble_eq, nat_ble_false_iff, Int.negSucc_eq] at h ⊢ <;> omega

private theorem valI_strictMono : StrictMono valI :=
  fun _ _ h => div_lt_div_of_pos_right (by exact_mod_cast h) (by norm_num)

private theorem valI_mono {a b : Int} (h : a ≤ b) : valI a ≤ valI b :=
  valI_strictMono.monotone h

private theorem valI_lt {a b : Int} (h : a < b) : valI a < valI b :=
  valI_strictMono h

private theorem valI_zero : valI 0 = 0 := by
  unfold valI; simp only [Int.cast_zero, zero_div]

private theorem valI_pos {b : Int} (h : 0 < b) : 0 < valI b :=
  valI_zero ▸ valI_lt h

private theorem valI_nonneg {b : Int} (h : 0 ≤ b) : 0 ≤ valI b :=
  valI_zero ▸ valI_mono h

private theorem valI_neg {a : Int} (h : a < 0) : valI a < 0 :=
  valI_zero ▸ valI_lt h

private theorem valI_neg_int (a : Int) : valI (-a) = -valI a := by
  simp only [valI, Int.cast_neg, neg_div]

private theorem valI_neg_eq (a : Int) : valI (Int.neg a) = -valI a :=
  valI_neg_int a

private theorem valI_add (a b : Int) : valI (a + b) = valI a + valI b := by
  unfold valI; push_cast; ring

private theorem valI_sub (a b : Int) : valI (a - b) = valI a - valI b := by
  unfold valI; push_cast; ring

private theorem valI_int_mul (k a : Int) : valI (k * a) = k * valI a := by
  unfold valI; push_cast; ring

private theorem valI_max (a b : Int) : valI (max a b) = max (valI a) (valI b) :=
  valI_strictMono.monotone.map_max

private theorem valI_min (a b : Int) : valI (min a b) = min (valI a) (valI b) :=
  valI_strictMono.monotone.map_min

private theorem valI_imax (a b : Int) : valI (Cert.imax a b) = max (valI a) (valI b) := by
  rw [imax_eq, valI_max]

private theorem valI_ite (cond : Bool) (x : Int) :
    valI (if cond then x else 0) = if cond then valI x else 0 := by
  cases cond
  · exact valI_zero
  · rfl

private theorem valI_certScale : valI Cert.certScale = 1 := by
  unfold valI Cert.certScale; norm_num

private theorem valI_cminI : valI Cert.cminI = 79998000 / 100000000 := by
  unfold valI Cert.cminI; norm_num

private theorem valI_c2I : valI Cert.c2I = 1322905 / 1000000 := by
  unfold valI Cert.c2I; norm_num

private theorem valI_targetI : valI Cert.targetI = 27735 / 100000 := by
  unfold valI Cert.targetI; norm_num

private theorem imin4_le (a b c d : Int) :
    let m := Cert.imin (Cert.imin a b) (Cert.imin c d)
    m ≤ a ∧ m ≤ b ∧ m ≤ c ∧ m ≤ d := by
  simp only [imin_eq]
  exact ⟨(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
    (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩

private theorem ediv_real_le (a b : Int) (hb : 0 < b) :
    (Int.ediv a b : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hb_r : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [le_div_iff₀ hb_r]
  have hle : Int.ediv a b * b ≤ a := by
    have h1 := Int.mul_ediv_add_emod a b
    have h2 := Int.emod_nonneg a (by omega : b ≠ 0)
    change b * Int.ediv a b + a % b = a at h1
    linarith [mul_comm b (Int.ediv a b)]
  exact_mod_cast hle

private theorem fdivNeg_eq (m d : Nat) (hd : 0 < d) :
    Cert.fdivNeg m d = Int.ediv (-(m : Int)) (d : Int) := by
  cases d with
  | zero => omega
  | succ d' =>
    cases m with
    | zero =>
      change (0 : Int) = (0 : Int) / ((d' + 1 : Nat) : Int)
      simp only [Int.zero_ediv]
    | succ k => rfl

private theorem cdivNat_eq (m d : Nat) (hd : 0 < d) :
    (Cert.cdivNat m d : Int) = -Int.ediv (-(m : Int)) (d : Int) := by
  unfold Cert.cdivNat
  cases d with
  | zero => omega
  | succ d' =>
    cases m with
    | zero =>
      have hz : Nat.div (Nat.add 0 (Nat.sub (d' + 1) 1)) (d' + 1) = 0 := by
        change (0 + (d' + 1 - 1)) / (d' + 1) = 0
        exact Nat.div_eq_of_lt (by omega)
      rw [hz]
      change (0 : Int) = -((0 : Int) / ((d' + 1 : Nat) : Int))
      simp only [Int.zero_ediv, neg_zero]
    | succ k =>
      have hdiv : Int.ediv (-((k + 1 : Nat) : Int)) ((d' + 1 : Nat) : Int) =
          Int.negSucc (k / (d' + 1)) := rfl
      rw [hdiv]
      have hnat : Nat.div (Nat.add (k + 1) (Nat.sub (d' + 1) 1)) (d' + 1) = k / (d' + 1) + 1 := by
        change (k + 1 + (d' + 1 - 1)) / (d' + 1) = k / (d' + 1) + 1
        have h1 : k + 1 + (d' + 1 - 1) = k + (d' + 1) := by omega
        rw [h1, Nat.add_div_right k (by omega)]
      rw [hnat, Int.negSucc_eq]
      omega

private theorem cdivNeg_eq (m d : Nat) :
    Cert.cdivNeg m d = -Int.ediv (m : Int) (d : Int) := by
  rw [Cert.cdivNeg, negNat_eq]; rfl

private theorem cdiv_eq_neg_ediv (a b : Int) (hb : 0 < b) :
    Cert.cdiv a b = -Int.ediv (-a) b := by
  cases b with
  | ofNat d =>
    have hd : 0 < d := by simp only [Int.ofNat_eq_natCast] at hb; omega
    cases a with
    | ofNat m => exact cdivNat_eq m d hd
    | negSucc k =>
      dsimp only [Cert.cdiv]
      rw [cdivNeg_eq]
      congr 2
  | negSucc _ => simp only [Int.negSucc_eq] at hb; omega

private theorem le_cdiv_real (a b : Int) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (Cert.cdiv a b : ℝ) := by
  rw [cdiv_eq_neg_ediv a b hb]
  simpa only [Int.cast_neg, neg_div, neg_neg] using neg_le_neg (ediv_real_le (-a) b hb)

-- Transfer the integer rounding inequalities to the fixed-point interpretation.
private theorem valI_ediv_le (a b : Int) (hb : 0 < b) :
    valI (a / b) ≤ valI a / (b : ℝ) := by
  unfold valI
  rw [div_right_comm (a : ℝ)]
  exact div_le_div_of_nonneg_right (ediv_real_le a b hb) (by norm_num)

private theorem valI_le_cdiv (a b : Int) (hb : 0 < b) :
    valI a / (b : ℝ) ≤ valI (Cert.cdiv a b) := by
  unfold valI
  rw [div_right_comm (a : ℝ)]
  exact div_le_div_of_nonneg_right (le_cdiv_real a b hb) (by norm_num)

private theorem valI_mul_scale (a b : Int) :
    valI (Int.mul a b) / (Cert.certScale : ℝ) = valI a * valI b := by
  unfold valI Cert.certScale
  change ((a * b : Int) : ℝ) / 100000000 / 100000000 = _
  push_cast
  ring

private theorem valI_div_scale (a b : Int) (hb : 0 < b) :
    valI (Int.mul a Cert.certScale) / (b : ℝ) = valI a / valI b := by
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  unfold valI Cert.certScale
  change ((a * 100000000 : Int) : ℝ) / 100000000 / (b : ℝ) = _
  push_cast
  field_simp

private theorem memI_const (n : Int) : MemI (valI n) (Cert.ivConst n) :=
  ⟨le_rfl, le_rfl⟩

private theorem memI_pi : MemI π Cert.ivPi := by
  refine ⟨?_, ?_⟩
  · unfold valI Cert.ivPi Cert.piLoI; linarith [pi_gt_d20]
  · unfold valI Cert.ivPi Cert.piHiI; linarith [pi_lt_d20]

private theorem memI_add {x y : ℝ} {a b : Cert.Ival} (ha : MemI x a) (hb : MemI y b) :
    MemI (x + y) (Cert.ivAdd a b) := by
  rcases ha with ⟨ha0, ha1⟩; rcases hb with ⟨hb0, hb1⟩
  simp only [Cert.ivAdd, intAdd_eq, MemI, valI] at ha0 ha1 hb0 hb1 ⊢
  constructor <;> cast_linarith

private theorem memI_sub {x y : ℝ} {a b : Cert.Ival} (ha : MemI x a) (hb : MemI y b) :
    MemI (x - y) (Cert.ivSub a b) := by
  rcases ha with ⟨ha0, ha1⟩; rcases hb with ⟨hb0, hb1⟩
  simp only [Cert.ivSub, intSub_eq, MemI, valI] at ha0 ha1 hb0 hb1 ⊢
  constructor <;> cast_linarith

private theorem memI_neg {x : ℝ} {a : Cert.Ival} (ha : MemI x a) :
    MemI (-x) (Cert.ivNeg a) := by
  rcases ha with ⟨ha0, ha1⟩
  simp only [Cert.ivNeg, intNeg_eq, MemI, valI] at ha0 ha1 ⊢
  constructor <;> cast_linarith

private theorem memI_max {x y : ℝ} {a b : Cert.Ival} (ha : MemI x a) (hb : MemI y b) :
    MemI (max x y) (Cert.ivMax a b) := by
  simp only [Cert.ivMax, imax_eq, MemI, valI_strictMono.monotone.map_max]
  exact ⟨max_le_max ha.1 hb.1, max_le_max ha.2 hb.2⟩

private theorem abs_le_valI_max {x : ℝ} {lo hi : Int} (h : MemI x ⟨lo, hi⟩) :
    |x| ≤ valI (max (Int.neg lo) hi) := by
  rw [valI_strictMono.monotone.map_max, valI_neg_eq, abs_le]
  have hneg := neg_le_neg (le_max_left (-valI lo) (valI hi))
  rw [neg_neg] at hneg
  exact ⟨hneg.trans h.1, h.2.trans (le_max_right _ _)⟩

private theorem abs_le_valI_ble_max {x : ℝ} {a0m a1 : Nat}
    (ha : MemI x ⟨.negSucc a0m, .ofNat a1⟩) :
    |x| ≤ valI (.ofNat (Bool.casesOn (Nat.ble (Nat.add a0m 1) a1) (Nat.add a0m 1) a1)) := by
  have hm := abs_le_valI_max ha
  cases h : Nat.ble (Nat.add a0m 1) a1
  · simp only [nat_ble_false_iff, Nat.add_eq] at h
    exact hm.trans (valI_mono (max_le le_rfl (Int.ofNat_le.mpr h.le)))
  · simp only [Nat.ble_eq, Nat.add_eq] at h
    exact hm.trans (valI_mono (max_le (Int.ofNat_le.mpr h) le_rfl))

private theorem memI_abs {x : ℝ} {a : Cert.Ival} (ha : MemI x a) :
    MemI |x| (Cert.ivAbs a) := by
  obtain ⟨lo, hi⟩ := a
  cases lo with
  | ofNat a0 =>
    have hnn : 0 ≤ valI (.ofNat a0) := valI_nonneg (Int.natCast_nonneg a0)
    simpa only [Cert.ivAbs, abs_of_nonneg (hnn.trans ha.1)] using ha
  | negSucc a0m =>
    cases hi with
    | ofNat a1 => exact ⟨valI_zero ▸ abs_nonneg x, abs_le_valI_ble_max ha⟩
    | negSucc a1m =>
      have hhi' : valI (.negSucc a1m) ≤ 0 :=
        valI_zero ▸ valI_mono (Int.le_of_lt (Int.negSucc_lt_zero a1m))
      rw [abs_of_nonpos (ha.2.trans hhi')]
      simpa only [Cert.ivAbs, Cert.ivAbsNeg, Cert.ivNeg, Cert.intNeg] using memI_neg ha

private theorem scaleInt_pos_eq (m : Nat) (z : Int) :
    Int.casesOn z (fun z0 => Int.ofNat (Nat.mul m z0))
      (fun z0m => Cert.negNat (Nat.mul m (Nat.add z0m 1))) = (m : Int) * z := by
  cases z with
  | ofNat z0 => rfl
  | negSucc z0m =>
    dsimp only
    rw [negNat_eq]
    simp only [Nat.mul_eq, Nat.add_eq, Int.negSucc_eq]
    push_cast
    ring

private theorem scaleInt_neg_eq (m : Nat) (z : Int) :
    Int.casesOn z (fun z0 => Cert.negNat (Nat.mul m z0))
      (fun z0m => Int.ofNat (Nat.mul m (Nat.add z0m 1))) = -(m : Int) * z := by
  cases z with
  | ofNat z0 =>
    dsimp only
    rw [negNat_eq]
    simp only [Nat.mul_eq, Int.ofNat_eq_natCast]
    push_cast
    ring
  | negSucc z0m =>
    dsimp only
    simp only [Nat.mul_eq, Nat.add_eq, Int.ofNat_eq_natCast, Int.negSucc_eq]
    push_cast
    ring

private theorem memI_scaleInt (k : Int) {x : ℝ} {a : Cert.Ival} (ha : MemI x a) :
    MemI ((k : ℝ) * x) (Cert.ivScaleInt k a) := by
  cases a with | mk alo ahi =>
  rcases ha with ⟨ha0, ha1⟩
  cases k with
  | ofNat m =>
    have hkr : (0 : ℝ) ≤ (m : ℝ) := by positivity
    simp only [Cert.ivScaleInt, scaleInt_pos_eq, MemI, valI] at ha0 ha1 ⊢
    push_cast
    exact ⟨by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left ha0 hkr,
      by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left ha1 hkr⟩
  | negSucc km =>
    have hk_eq : (Int.negSucc km : Int) = -((Nat.add km 1 : Nat) : Int) := by
      simp only [Nat.add_eq, Int.negSucc_eq]
      omega
    have hkr : ((Int.negSucc km : Int) : ℝ) ≤ 0 := by
      exact_mod_cast (show Int.negSucc km ≤ 0 by simp only [Int.negSucc_eq]; omega)
    simp only [Cert.ivScaleInt, Cert.ivScaleIntNeg, scaleInt_neg_eq, MemI, valI] at ha0 ha1 ⊢
    rw [← hk_eq]
    push_cast at hkr ⊢
    exact ⟨by rw [mul_div_assoc]; exact mul_le_mul_of_nonpos_left ha1 hkr,
      by rw [mul_div_assoc]; exact mul_le_mul_of_nonpos_left ha0 hkr⟩

private theorem memI_divInt {k : Int} (hk : 0 < k) {x : ℝ} {a : Cert.Ival} (ha : MemI x a) :
    MemI (x / (k : ℝ)) (Cert.ivDivInt a k) := by
  have hk' : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.le
  cases k with
  | negSucc _ => simp only [Int.negSucc_eq] at hk; omega
  | ofNat d =>
    cases d with
    | zero => simp only [Int.ofNat_eq_natCast] at hk; omega
    | succ d' =>
      cases a with | mk lo hi =>
      have hlo : (Cert.ivDivInt ⟨lo, hi⟩ (.ofNat (d' + 1))).lo = lo / ((d' + 1 : Nat) : Int) := by
        cases lo <;> rfl
      have hhi : (Cert.ivDivInt ⟨lo, hi⟩ (.ofNat (d' + 1))).hi =
          Cert.cdiv hi ((d' + 1 : Nat) : Int) := by
        cases hi <;> rfl
      have hkd : (0 : Int) < ((d' + 1 : Nat) : Int) := by omega
      exact ⟨hlo ▸ (valI_ediv_le lo ((d' + 1 : Nat) : Int) hkd).trans
          (div_le_div_of_nonneg_right ha.1 hk'),
        hhi ▸ (div_le_div_of_nonneg_right ha.2 hk').trans
          (valI_le_cdiv hi ((d' + 1 : Nat) : Int) hkd)⟩

private theorem memI_ofNat_mul (n : ℕ) [n.AtLeastTwo] {x : ℝ} {a : Cert.Ival} (ha : MemI x a) :
    MemI (OfNat.ofNat n * x) (Cert.ivScaleInt (OfNat.ofNat n) a) := by
  simpa only [Int.cast_ofNat] using memI_scaleInt (OfNat.ofNat n) ha

private theorem memI_div_ofNat (n : ℕ) [n.AtLeastTwo] {x : ℝ} {a : Cert.Ival} (ha : MemI x a) :
    MemI (x / OfNat.ofNat n) (Cert.ivDivInt a (OfNat.ofNat n)) := by
  have hn : (0 : Int) < OfNat.ofNat n := by
    have := Nat.AtLeastTwo.prop (n := n)
    change (0 : Int) < (n : Int)
    omega
  simpa only [Int.cast_ofNat] using memI_divInt hn ha

private theorem memI_zero : MemI 0 (Cert.ivConst 0) := by
  simpa only [valI_zero] using memI_const 0

private theorem memI_one : MemI 1 (Cert.ivConst Cert.certScale) := by
  simpa only [valI_certScale] using memI_const Cert.certScale

private theorem memI_ofNat_const (n : ℕ) [n.AtLeastTwo] :
    MemI (OfNat.ofNat n) (Cert.ivConst (OfNat.ofNat n * Cert.certScale)) := by
  have h : valI (OfNat.ofNat n * Cert.certScale) = OfNat.ofNat n := by
    rw [valI_int_mul, valI_certScale, mul_one]; norm_cast
  simpa only [h] using memI_const (OfNat.ofNat n * Cert.certScale)

private theorem pi_lo_pos : 0 < Cert.ivPi.lo := by decide

private theorem two_pi_lo_pos : 0 < Cert.ivTwoPi.lo := by decide

private theorem three_pi_lo_pos : 0 < (Cert.ivScaleInt 3 Cert.ivPi).lo := by decide

private theorem four_pi_lo_pos : 0 < Cert.ivFourPi.lo := by decide

private theorem ival_eq_of_lo_hi {a b : Cert.Ival} (hlo : a.lo = b.lo) (hhi : a.hi = b.hi) :
    a = b := by
  cases a; cases b; congr

private theorem memI_twoPi : MemI (2 * π) Cert.ivTwoPi := by
  have heq : Cert.ivTwoPi = Cert.ivScaleInt 2 Cert.ivPi :=
    ival_eq_of_lo_hi (by decide +kernel) (by decide +kernel)
  rw [heq]
  exact memI_ofNat_mul 2 memI_pi

private theorem memI_fourPi : MemI (4 * π) Cert.ivFourPi := by
  have heq : Cert.ivFourPi = Cert.ivScaleInt 4 Cert.ivPi :=
    ival_eq_of_lo_hi (by decide +kernel) (by decide +kernel)
  rw [heq]
  exact memI_ofNat_mul 4 memI_pi

private theorem memI_imax_zero_of_nonneg {x : ℝ} {v : Cert.Ival} (hx : 0 ≤ x) (hm : MemI x v) :
    MemI x ⟨Cert.imax 0 v.lo, v.hi⟩ := by
  simp only [imax_eq, MemI, valI_strictMono.monotone.map_max, valI_zero]
  exact ⟨max_le hx hm.1, hm.2⟩

private theorem memI_ivMax_zero_of_nonneg {x : ℝ} {v : Cert.Ival} (hx : 0 ≤ x) (hm : MemI x v) :
    MemI x (Cert.ivMax (Cert.ivConst 0) v) := by
  have h := memI_max memI_zero hm
  rwa [max_eq_right hx] at h

private theorem mul_mem_corners {x0 x1 y0 y1 x y : ℝ}
    (hx0 : x0 ≤ x) (hx1 : x ≤ x1) (hy0 : y0 ≤ y) (hy1 : y ≤ y1) :
    min (min (x0 * y0) (x0 * y1)) (min (x1 * y0) (x1 * y1)) ≤ x * y ∧
    x * y ≤ max (max (x0 * y0) (x0 * y1)) (max (x1 * y0) (x1 * y1)) := by
  have step1 : min (x0 * y) (x1 * y) ≤ x * y ∧ x * y ≤ max (x0 * y) (x1 * y) := by
    rcases le_or_gt 0 y with hy | hy
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right hx0 hy),
        (mul_le_mul_of_nonneg_right hx1 hy).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right hx1 hy.le),
        (mul_le_mul_of_nonpos_right hx0 hy.le).trans (le_max_left _ _)⟩
  have step_y (c : ℝ) : min (c * y0) (c * y1) ≤ c * y ∧ c * y ≤ max (c * y0) (c * y1) := by
    rcases le_or_gt 0 c with hc | hc
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left hy0 hc),
        (mul_le_mul_of_nonneg_left hy1 hc).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hy1 hc.le),
        (mul_le_mul_of_nonpos_left hy0 hc.le).trans (le_max_left _ _)⟩
  exact ⟨(min_le_min (step_y x0).1 (step_y x1).1).trans step1.1,
    step1.2.trans (max_le_max (step_y x0).2 (step_y x1).2)⟩

private theorem certScale_pos : 0 < Cert.certScale := by decide

private theorem nat_div_scale_eq (m : Nat) :
    Int.ofNat (Nat.div m 100000000) = (m : Int) / Cert.certScale := rfl

private theorem nat_cdiv_scale_eq (m : Nat) :
    Int.ofNat (Nat.div (Nat.add 99999999 m) 100000000) = Cert.cdiv (m : Int) Cert.certScale := by
  rw [Nat.add_eq, Nat.add_comm]
  rfl

private theorem fdivNeg_scale_eq (m : Nat) :
    Cert.fdivNeg m 100000000 = (-(m : Int)) / Cert.certScale :=
  fdivNeg_eq m 100000000 (by decide)

private theorem cdivNeg_scale_eq (m : Nat) :
    Cert.cdivNeg m 100000000 = Cert.cdiv (-(m : Int)) Cert.certScale := by
  rw [cdivNeg_eq, cdiv_eq_neg_ediv _ _ certScale_pos, neg_neg]
  rfl

private theorem valI_nat_div_scale_le (u v : Nat) :
    valI (.ofNat (Nat.div (Nat.mul u v) 100000000)) ≤ valI (.ofNat u) * valI (.ofNat v) := by
  rw [nat_div_scale_eq]
  exact (valI_ediv_le _ _ certScale_pos).trans_eq (valI_mul_scale (.ofNat u) (.ofNat v))

private theorem valI_fdivNeg_scale_le (u v : Nat) :
    valI (Cert.fdivNeg (Nat.mul u v) 100000000) ≤ -(valI (.ofNat u) * valI (.ofNat v)) := by
  rw [fdivNeg_scale_eq]
  refine (valI_ediv_le _ _ certScale_pos).trans_eq ?_
  have h : -((Nat.mul u v : Nat) : Int) = Int.mul (-(u : Int)) (v : Int) := by
    simp only [Nat.mul_eq, Int.mul_def]
    push_cast
    ring
  rw [h, valI_mul_scale, valI_neg_int, Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]
  ring

private theorem valI_le_nat_cdiv_scale (u v : Nat) :
    valI (.ofNat u) * valI (.ofNat v) ≤
      valI (.ofNat (Nat.div (Nat.add 99999999 (Nat.mul u v)) 100000000)) := by
  rw [nat_cdiv_scale_eq]
  exact (valI_mul_scale (.ofNat u) (.ofNat v)).symm.trans_le (valI_le_cdiv _ _ certScale_pos)

private theorem valI_le_cdivNeg_scale (u v : Nat) :
    -(valI (.ofNat u) * valI (.ofNat v)) ≤ valI (Cert.cdivNeg (Nat.mul u v) 100000000) := by
  rw [cdivNeg_scale_eq]
  have h : -((Nat.mul u v : Nat) : Int) = Int.mul (-(u : Int)) (v : Int) := by
    simp only [Nat.mul_eq, Int.mul_def]
    push_cast
    ring
  rw [h]
  have heq : -(valI (.ofNat u) * valI (.ofNat v)) =
      valI (Int.mul (-(u : Int)) (v : Int)) / (Cert.certScale : ℝ) := by
    rw [valI_mul_scale, valI_neg_int, Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]
    ring
  exact heq.trans_le (valI_le_cdiv _ _ certScale_pos)

private theorem valI_negSucc_eq (k : Nat) : valI (.negSucc k) = -valI (.ofNat (Nat.add k 1)) := by
  rw [← valI_neg_int]
  congr 1

private theorem valI_ble_max_mul_le (u1 v1 u2 v2 : Nat) :
    max (valI (.ofNat u1) * valI (.ofNat v1)) (valI (.ofNat u2) * valI (.ofNat v2)) ≤
      valI (.ofNat (Nat.div (Nat.add 99999999
        (Bool.casesOn (Nat.ble (Nat.mul u1 v1) (Nat.mul u2 v2)) (Nat.mul u1 v1) (Nat.mul u2 v2)))
        100000000)) := by
  cases h : Nat.ble (Nat.mul u1 v1) (Nat.mul u2 v2) <;>
    simp only [Nat.ble_eq, nat_ble_false_iff, Nat.mul_eq] at h
  · refine (max_le le_rfl ?_).trans (valI_le_nat_cdiv_scale u1 v1)
    unfold valI
    simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
    have h' : ((u2 * v2 : Nat) : ℝ) ≤ ((u1 * v1 : Nat) : ℝ) := by exact_mod_cast h.le
    push_cast at h'
    nlinarith
  · refine (max_le ?_ le_rfl).trans (valI_le_nat_cdiv_scale u2 v2)
    unfold valI
    simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
    have h' : ((u1 * v1 : Nat) : ℝ) ≤ ((u2 * v2 : Nat) : ℝ) := by exact_mod_cast h
    push_cast at h'
    nlinarith

private theorem valI_fdivNeg_ble_max_le (u1 v1 u2 v2 : Nat) :
    valI (Cert.fdivNeg
        (Bool.casesOn (Nat.ble (Nat.mul u1 v1) (Nat.mul u2 v2)) (Nat.mul u1 v1) (Nat.mul u2 v2))
        100000000) ≤
      min (-(valI (.ofNat u1) * valI (.ofNat v1))) (-(valI (.ofNat u2) * valI (.ofNat v2))) := by
  cases h : Nat.ble (Nat.mul u1 v1) (Nat.mul u2 v2) <;>
    simp only [Nat.ble_eq, nat_ble_false_iff, Nat.mul_eq] at h
  · refine (valI_fdivNeg_scale_le u1 v1).trans (le_min le_rfl ?_)
    unfold valI
    simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
    have h' : ((u2 * v2 : Nat) : ℝ) ≤ ((u1 * v1 : Nat) : ℝ) := by exact_mod_cast h.le
    push_cast at h'
    nlinarith
  · refine (valI_fdivNeg_scale_le u2 v2).trans (le_min ?_ le_rfl)
    unfold valI
    simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
    have h' : ((u1 * v1 : Nat) : ℝ) ≤ ((u2 * v2 : Nat) : ℝ) := by exact_mod_cast h
    push_cast at h'
    nlinarith

private theorem mul_prod_nonneg {x y u0 u1 v0 v1 : ℝ}
    (hu0 : 0 ≤ u0) (hv0 : 0 ≤ v0) (hx0 : u0 ≤ x) (hx1 : x ≤ u1) (hy0 : v0 ≤ y) (hy1 : y ≤ v1) :
    u0 * v0 ≤ x * y ∧ x * y ≤ u1 * v1 :=
  ⟨mul_le_mul hx0 hy0 hv0 (hu0.trans hx0),
    mul_le_mul hx1 hy1 (hv0.trans hy0) (hu0.trans (hx0.trans hx1))⟩

private theorem mul_prod_nonneg_neg {x y u0 u1 v0 v1 : ℝ}
    (hu0 : 0 ≤ u0) (hv1 : 0 ≤ v1) (hx0 : u0 ≤ x) (hx1 : x ≤ u1)
    (hy0 : -v0 ≤ y) (hy1 : y ≤ -v1) :
    -(u1 * v0) ≤ x * y ∧ x * y ≤ -(u0 * v1) := by
  have h := mul_prod_nonneg hu0 hv1 hx0 hx1 (le_neg.mp hy1) (neg_le.mp hy0)
  rw [mul_neg] at h
  exact ⟨neg_le.mp h.2, le_neg.mp h.1⟩

private theorem mul_prod_neg_neg {x y u0 u1 v0 v1 : ℝ}
    (hu1 : 0 ≤ u1) (hv1 : 0 ≤ v1) (hx0 : -u0 ≤ x) (hx1 : x ≤ -u1)
    (hy0 : -v0 ≤ y) (hy1 : y ≤ -v1) :
    u1 * v1 ≤ x * y ∧ x * y ≤ u0 * v0 := by
  have h := mul_prod_nonneg hu1 hv1 (le_neg.mp hx1) (neg_le.mp hx0) (le_neg.mp hy1) (neg_le.mp hy0)
  rwa [neg_mul_neg] at h

private theorem mul_prod_mix {x y u0 u1 v0 v1 : ℝ}
    (hu0 : 0 ≤ u0) (hv0 : 0 ≤ v0) (hv1 : 0 ≤ v1)
    (hx0 : u0 ≤ x) (hx1 : x ≤ u1) (hy0 : -v0 ≤ y) (hy1 : y ≤ v1) :
    -(u1 * v0) ≤ x * y ∧ x * y ≤ u1 * v1 := by
  have hx : 0 ≤ x := hu0.trans hx0
  have hu1 : 0 ≤ u1 := hx.trans hx1
  exact ⟨by nlinarith, by nlinarith⟩

private theorem mul_prod_mix_neg {x y u0 u1 v0 v1 : ℝ}
    (hu0 : 0 ≤ u0) (hu1 : 0 ≤ u1) (hv1 : 0 ≤ v1)
    (hx0 : -u0 ≤ x) (hx1 : x ≤ u1) (hy0 : -v0 ≤ y) (hy1 : y ≤ -v1) :
    -(u1 * v0) ≤ x * y ∧ x * y ≤ u0 * v0 := by
  have h := mul_prod_mix hv1 hu1 hu0 (le_neg.mp hy1) (neg_le.mp hy0)
    (neg_le_neg hx1) (neg_le.mp hx0)
  rw [neg_mul_neg, mul_comm y x] at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

private theorem memI_mul_straddle {x y u0 a1 v0 b1 : ℝ}
    (hu : 0 ≤ u0) (ha1 : 0 ≤ a1) (hv : 0 ≤ v0) (hb1 : 0 ≤ b1)
    (hx0 : -u0 ≤ x) (hx1 : x ≤ a1) (hy0 : -v0 ≤ y) (hy1 : y ≤ b1) :
    min (-(u0 * b1)) (-(a1 * v0)) ≤ x * y ∧ x * y ≤ max (u0 * v0) (a1 * b1) := by
  have hc := mul_mem_corners hx0 hx1 hy0 hy1
  have h1 := min_le_left (-(u0 * b1)) (-(a1 * v0))
  have h2 := min_le_right (-(u0 * b1)) (-(a1 * v0))
  have h3 := le_max_left (u0 * v0) (a1 * b1)
  have h4 := le_max_right (u0 * v0) (a1 * b1)
  exact ⟨(le_min (le_min (by nlinarith) (by linarith)) (le_min (by linarith) (by nlinarith))).trans
      hc.1,
    hc.2.trans (max_le (max_le (by linarith) (by nlinarith))
      (max_le (by nlinarith) (by linarith)))⟩

private theorem memI_mul {x y : ℝ} {a b : Cert.Ival} (ha : MemI x a) (hb : MemI y b) :
    MemI (x * y) (Cert.ivMul a b) := by
  obtain ⟨alo, ahi⟩ := a
  obtain ⟨blo, bhi⟩ := b
  have ha' : alo ≤ ahi := valI_strictMono.le_iff_le.mp (ha.1.trans ha.2)
  have hb' : blo ≤ bhi := valI_strictMono.le_iff_le.mp (hb.1.trans hb.2)
  have hnn : ∀ n : Nat, 0 ≤ valI (.ofNat n) := fun n => valI_nonneg (Int.natCast_nonneg n)
  have hbad {m k : Nat} (h : Int.ofNat m ≤ .negSucc k) : False :=
    not_le_of_gt (Int.negSucc_lt_zero k) ((Int.natCast_nonneg m).trans h)
  match alo, ahi, blo, bhi with
  | .ofNat _, .negSucc _, _, _ => exact (hbad ha').elim
  | _, _, .ofNat _, .negSucc _ => exact (hbad hb').elim
  | .ofNat a0, .ofNat _, .ofNat b0, .ofNat _ =>
    have h := mul_prod_nonneg (hnn a0) (hnn b0) ha.1 ha.2 hb.1 hb.2
    exact ⟨(valI_nat_div_scale_le _ _).trans h.1, h.2.trans (valI_le_nat_cdiv_scale _ _)⟩
  | .ofNat a0, .ofNat _, .negSucc b0m, .ofNat b1 =>
    have h := mul_prod_mix (hnn a0) (hnn _) (hnn b1) ha.1 ha.2 (valI_negSucc_eq b0m ▸ hb.1) hb.2
    exact ⟨(valI_fdivNeg_scale_le _ _).trans h.1, h.2.trans (valI_le_nat_cdiv_scale _ _)⟩
  | .ofNat a0, .ofNat _, .negSucc b0m, .negSucc b1m =>
    have h := mul_prod_nonneg_neg (hnn a0) (hnn _) ha.1 ha.2
      (valI_negSucc_eq b0m ▸ hb.1) (valI_negSucc_eq b1m ▸ hb.2)
    exact ⟨(valI_fdivNeg_scale_le _ _).trans h.1, h.2.trans (valI_le_cdivNeg_scale _ _)⟩
  | .negSucc a0m, .ofNat a1, .ofNat b0, .ofNat b1 =>
    have h := mul_prod_mix (hnn b0) (hnn _) (hnn a1) hb.1 hb.2 (valI_negSucc_eq a0m ▸ ha.1) ha.2
    refine ⟨(valI_fdivNeg_scale_le _ _).trans ?_, le_trans ?_ (valI_le_nat_cdiv_scale _ _)⟩
    · simpa only [mul_comm] using h.1
    · simpa only [mul_comm] using h.2
  | .negSucc a0m, .negSucc a1m, .ofNat b0, .ofNat b1 =>
    have h := mul_prod_nonneg_neg (hnn b0) (hnn _) hb.1 hb.2
      (valI_negSucc_eq a0m ▸ ha.1) (valI_negSucc_eq a1m ▸ ha.2)
    rw [mul_comm y x, mul_comm (valI (.ofNat b1)), mul_comm (valI (.ofNat b0))] at h
    exact ⟨(valI_fdivNeg_scale_le _ _).trans h.1, h.2.trans (valI_le_cdivNeg_scale _ _)⟩
  | .negSucc a0m, .ofNat a1, .negSucc b0m, .ofNat b1 =>
    have h := memI_mul_straddle (hnn _) (hnn a1) (hnn _) (hnn b1)
      (valI_negSucc_eq a0m ▸ ha.1) ha.2 (valI_negSucc_eq b0m ▸ hb.1) hb.2
    exact ⟨(valI_fdivNeg_ble_max_le _ _ _ _).trans h.1, h.2.trans (valI_ble_max_mul_le _ _ _ _)⟩
  | .negSucc a0m, .ofNat a1, .negSucc b0m, .negSucc b1m =>
    have h := mul_prod_mix_neg (hnn _) (hnn a1) (hnn _)
      (valI_negSucc_eq a0m ▸ ha.1) ha.2 (valI_negSucc_eq b0m ▸ hb.1) (valI_negSucc_eq b1m ▸ hb.2)
    exact ⟨(valI_fdivNeg_scale_le _ _).trans h.1, h.2.trans (valI_le_nat_cdiv_scale _ _)⟩
  | .negSucc a0m, .negSucc a1m, .negSucc b0m, .ofNat b1 =>
    have h := mul_prod_mix_neg (hnn _) (hnn b1) (hnn _)
      (valI_negSucc_eq b0m ▸ hb.1) hb.2 (valI_negSucc_eq a0m ▸ ha.1) (valI_negSucc_eq a1m ▸ ha.2)
    rw [mul_comm y x, mul_comm (valI (.ofNat b1)),
      mul_comm (valI (.ofNat (Nat.add b0m 1)))] at h
    exact ⟨(valI_fdivNeg_scale_le _ _).trans h.1, h.2.trans (valI_le_nat_cdiv_scale _ _)⟩
  | .negSucc a0m, .negSucc a1m, .negSucc b0m, .negSucc b1m =>
    have h := mul_prod_neg_neg (hnn _) (hnn _)
      (valI_negSucc_eq a0m ▸ ha.1) (valI_negSucc_eq a1m ▸ ha.2)
      (valI_negSucc_eq b0m ▸ hb.1) (valI_negSucc_eq b1m ▸ hb.2)
    exact ⟨(valI_nat_div_scale_le _ _).trans h.1, h.2.trans (valI_le_nat_cdiv_scale _ _)⟩

private theorem memI_sq {x : ℝ} {a : Cert.Ival} (ha : MemI x a) :
    MemI (x ^ 2) (Cert.ivSq a) := by
  obtain ⟨lo, hi⟩ := a
  have hle : lo ≤ hi := valI_strictMono.le_iff_le.mp (ha.1.trans ha.2)
  have hnn : ∀ n : Nat, 0 ≤ valI (.ofNat n) := fun n => valI_nonneg (Int.natCast_nonneg n)
  cases lo with
  | ofNat a0 =>
    cases hi with
    | ofNat a1 =>
      exact ⟨(valI_nat_div_scale_le a0 a0).trans (by nlinarith [ha.1, ha.2, hnn a0]),
        le_trans (by nlinarith [ha.1, ha.2, hnn a0]) (valI_le_nat_cdiv_scale a1 a1)⟩
    | negSucc k =>
      exact absurd ((Int.natCast_nonneg a0).trans hle) (not_le_of_gt (Int.negSucc_lt_zero k))
  | negSucc a0m =>
    cases hi with
    | ofNat a1 =>
      dsimp only [Cert.ivSq, Cert.ivSqNeg]
      have hsq_bound (u : Nat) (h : |x| ≤ valI (.ofNat u)) :
          MemI (x ^ 2)
            ⟨.ofNat 0, .ofNat (Nat.div (Nat.add 99999999 (Nat.mul u u)) 100000000)⟩ := by
        refine ⟨valI_zero ▸ sq_nonneg x, le_trans ?_ (valI_le_nat_cdiv_scale u u)⟩
        rw [← sq, ← sq_abs x]
        exact pow_le_pow_left₀ (abs_nonneg _) h _
      have habs := abs_le_valI_ble_max ha
      cases h : Nat.ble (Nat.add a0m 1) a1 <;> rw [h] at habs
      · exact hsq_bound (Nat.add a0m 1) habs
      · exact hsq_bound a1 habs
    | negSucc a1m =>
      dsimp only [Cert.ivSq, Cert.ivSqNeg]
      have ha0 := valI_negSucc_eq a0m ▸ ha.1
      have ha1 := valI_negSucc_eq a1m ▸ ha.2
      exact ⟨(valI_nat_div_scale_le _ _).trans (by nlinarith [ha0, ha1, hnn (Nat.add a1m 1)]),
        le_trans (by nlinarith [ha0, ha1, hnn (Nat.add a0m 1), hnn (Nat.add a1m 1)])
          (valI_le_nat_cdiv_scale _ _)⟩

private theorem divPos_lo_le {a0 : Int} {b0 b1 : Nat} (hb0 : 0 < b0) (hb1 : 0 < b1)
    {x y : ℝ} (hlo : valI a0 ≤ x) (hb : MemI y ⟨.ofNat b0, .ofNat b1⟩) :
    valI (Int.casesOn a0 (fun m => .ofNat (Nat.div (Nat.mul 100000000 m) b1))
      (fun m => Cert.fdivNeg (Nat.mul 100000000 (Nat.add m 1)) b0)) ≤ x / y := by
  have hb0_i : (0 : Int) < .ofNat b0 := by simp only [Int.ofNat_eq_natCast]; omega
  have hb1_i : (0 : Int) < .ofNat b1 := by simp only [Int.ofNat_eq_natCast]; omega
  have hy : 0 < y := (valI_pos hb0_i).trans_le hb.1
  refine le_trans ?_ (div_le_div_of_nonneg_right hlo hy.le)
  cases a0 with
  | ofNat m =>
    dsimp only
    have heq : Int.ofNat (Nat.div (Nat.mul 100000000 m) b1) =
        Int.mul (.ofNat m) Cert.certScale / (.ofNat b1) := by
      rw [Nat.mul_eq, Nat.mul_comm]
      rfl
    rw [heq]
    exact ((valI_ediv_le _ _ hb1_i).trans_eq (valI_div_scale (.ofNat m) (.ofNat b1) hb1_i)).trans
      (div_le_div_of_nonneg_left (valI_nonneg (Int.natCast_nonneg m)) hy hb.2)
  | negSucc m =>
    dsimp only
    have heq : Cert.fdivNeg (Nat.mul 100000000 (Nat.add m 1)) b0 =
        Int.mul (.negSucc m) Cert.certScale / (.ofNat b0) := by
      rw [fdivNeg_eq _ _ hb0]
      congr 1
      simp only [Nat.mul_eq, Nat.add_eq, Int.negSucc_eq, Cert.certScale, Int.mul_def]
      push_cast
      ring
    rw [heq]
    have hneg : valI (.negSucc m) ≤ 0 :=
      (valI_neg (by simp only [Int.negSucc_eq]; omega)).le
    have hmono : valI (.negSucc m) / valI (.ofNat b0) ≤ valI (.negSucc m) / y := by
      simpa only [neg_div, neg_le_neg_iff] using
        div_le_div_of_nonneg_left (neg_nonneg.mpr hneg) (valI_pos hb0_i) hb.1
    exact ((valI_ediv_le _ _ hb0_i).trans_eq (valI_div_scale (.negSucc m) (.ofNat b0) hb0_i)).trans
      hmono

private theorem divPos_hi_ge {a1 : Int} {b0 b1 : Nat} (hb0 : 0 < b0) (hb1 : 0 < b1)
    {x y : ℝ} (hhi : x ≤ valI a1) (hb : MemI y ⟨.ofNat b0, .ofNat b1⟩) :
    x / y ≤ valI (Int.casesOn a1 (fun m => .ofNat (Cert.cdivNat (Nat.mul 100000000 m) b0))
      (fun m => Cert.cdivNeg (Nat.mul 100000000 (Nat.add m 1)) b1)) := by
  have hb0_i : (0 : Int) < .ofNat b0 := by simp only [Int.ofNat_eq_natCast]; omega
  have hb1_i : (0 : Int) < .ofNat b1 := by simp only [Int.ofNat_eq_natCast]; omega
  have hy : 0 < y := (valI_pos hb0_i).trans_le hb.1
  refine (div_le_div_of_nonneg_right hhi hy.le).trans ?_
  cases a1 with
  | ofNat m =>
    dsimp only
    have heq : Int.ofNat (Cert.cdivNat (Nat.mul 100000000 m) b0) =
        Cert.cdiv (Int.mul (.ofNat m) Cert.certScale) (.ofNat b0) := by
      rw [Nat.mul_eq, Nat.mul_comm 100000000 m, Int.ofNat_eq_natCast, cdivNat_eq _ _ hb0,
        cdiv_eq_neg_ediv _ _ hb0_i]
      rfl
    rw [heq]
    exact (div_le_div_of_nonneg_left (valI_nonneg (Int.natCast_nonneg m)) (valI_pos hb0_i)
        hb.1).trans
      ((valI_div_scale (.ofNat m) (.ofNat b0) hb0_i).symm.trans_le (valI_le_cdiv _ _ hb0_i))
  | negSucc m =>
    dsimp only
    have heq : Cert.cdivNeg (Nat.mul 100000000 (Nat.add m 1)) b1 =
        Cert.cdiv (Int.mul (.negSucc m) Cert.certScale) (.ofNat b1) := by
      rw [cdivNeg_eq, cdiv_eq_neg_ediv _ _ hb1_i]
      congr 2
      simp only [Nat.mul_eq, Nat.add_eq, Int.negSucc_eq, Cert.certScale, Int.mul_def]
      push_cast
      ring
    rw [heq]
    have hneg : valI (.negSucc m) ≤ 0 :=
      (valI_neg (by simp only [Int.negSucc_eq]; omega)).le
    have hmono : valI (.negSucc m) / y ≤ valI (.negSucc m) / valI (.ofNat b1) := by
      simpa only [neg_div, neg_le_neg_iff] using
        div_le_div_of_nonneg_left (neg_nonneg.mpr hneg) hy hb.2
    exact hmono.trans
      ((valI_div_scale (.negSucc m) (.ofNat b1) hb1_i).symm.trans_le (valI_le_cdiv _ _ hb1_i))

private theorem memI_divPos {x y : ℝ} {a b : Cert.Ival} (ha : MemI x a) (hb : MemI y b)
    (hblo : 0 < b.lo) :
    MemI (x / y) (Cert.ivDivPos a b) := by
  obtain ⟨alo, ahi⟩ := a
  obtain ⟨blo, bhi⟩ := b
  have hbhi : 0 < bhi := hblo.trans_le (valI_strictMono.le_iff_le.mp (hb.1.trans hb.2))
  cases blo with
  | negSucc _ => simp only [Int.negSucc_eq] at hblo; omega
  | ofNat b0 =>
    cases bhi with
    | negSucc _ => simp only [Int.negSucc_eq] at hbhi; omega
    | ofNat b1 =>
      have hb0_n : 0 < b0 := by simp only [Int.ofNat_eq_natCast] at hblo; omega
      have hb1_n : 0 < b1 := by simp only [Int.ofNat_eq_natCast] at hbhi; omega
      exact ⟨divPos_lo_le hb0_n hb1_n ha.1 hb, divPos_hi_ge hb0_n hb1_n ha.2 hb⟩

private theorem memI_twoOverPiSq : MemI ((2 / π) ^ 2) Cert.ivTwoOverPiSq := by
  have heq : Cert.ivTwoOverPiSq =
      Cert.ivSq (Cert.ivDivPos (Cert.ivConst (2 * Cert.certScale)) Cert.ivPi) :=
    ival_eq_of_lo_hi (by decide +kernel) (by decide +kernel)
  rw [heq]
  exact memI_sq (memI_divPos (memI_ofNat_const 2) memI_pi pi_lo_pos)

private theorem memI_eightOverThreePi : MemI (8 / (3 * π)) Cert.ivEightOverThreePi := by
  have heq : Cert.ivEightOverThreePi =
      Cert.ivDivPos (Cert.ivConst (8 * Cert.certScale)) (Cert.ivScaleInt 3 Cert.ivPi) :=
    ival_eq_of_lo_hi (by decide +kernel) (by decide +kernel)
  rw [heq]
  exact memI_divPos (memI_ofNat_const 8) (memI_ofNat_mul 3 memI_pi) three_pi_lo_pos

private theorem memI_qeval (q : Cert.QuadI) {r : ℝ} {rv : Cert.Ival} (hr : MemI r rv) :
    MemI (quadEval q r) (Cert.ivQeval q rv) := by
  unfold quadEval Cert.ivQeval
  rw [bindIval_eq]
  change MemI (valI q.c0 - valI q.c1 * (r - valI q.r0) - valI q.c2 * (r - valI q.r0) ^ 2) _
  have hd := memI_sub hr (memI_const q.r0)
  exact memI_sub (memI_sub (memI_const q.c0) (memI_mul (memI_const q.c1) hd))
    (memI_mul (memI_const q.c2) (memI_sq hd))

private theorem memI_qslope (q : Cert.QuadI) {r : ℝ} {rv : Cert.Ival} (hr : MemI r rv) :
    MemI (quadSlope q r) (Cert.ivQslope q rv) := by
  unfold quadSlope Cert.ivQslope
  rw [bindIval_eq]
  change MemI (valI q.c1 + (2 : Int) * (valI q.c2 * (r - valI q.r0))) _
  have hd := memI_sub hr (memI_const q.r0)
  exact memI_add (memI_const q.c1) (memI_scaleInt 2 (memI_mul (memI_const q.c2) hd))

private theorem ivConst_lo_pos {x : Int} (h : 0 < x) : 0 < (Cert.ivConst x).lo := h

local macro "memI_pos" : tactic =>
  `(tactic| with_reducible first
    | exact four_pi_lo_pos
    | exact two_pi_lo_pos
    | exact pi_lo_pos
    | (apply ivConst_lo_pos; assumption)
    | assumption)

local macro "memI_step" : tactic =>
  `(tactic| with_reducible first
    | assumption
    | exact memI_const _
    | exact memI_pi
    | exact memI_twoPi
    | exact memI_fourPi
    | exact memI_twoOverPiSq
    | exact memI_eightOverThreePi
    | exact memI_zero
    | exact memI_one
    | refine memI_add ?_ ?_
    | refine memI_sub ?_ ?_
    | refine memI_mul ?_ ?_
    | refine memI_divPos ?_ ?_ (by memI_pos)
    | refine memI_neg ?_
    | refine memI_sq ?_
    | refine memI_abs ?_
    | refine memI_max ?_ ?_
    | refine memI_qeval _ ?_
    | refine memI_div_ofNat _ ?_
    | refine memI_ofNat_mul _ ?_
    | refine memI_scaleInt _ ?_
    | exact memI_ofNat_const _)

local syntax "memI_auto" (" [" term,* "]")? : tactic
local macro_rules
  | `(tactic| memI_auto) => `(tactic| repeat memI_step)
  | `(tactic| memI_auto [$t]) => `(tactic| (have := $t; memI_auto))
  | `(tactic| memI_auto [$t, $ts,*]) => `(tactic| (have := $t; memI_auto [$ts,*]))

private theorem ble_min_nat (u v : Nat) :
    Int.ofNat (Bool.casesOn (Nat.ble u v) v u) = min (.ofNat u) (.ofNat v) := by
  cases h : Nat.ble u v <;>
    simp only [Nat.ble_eq, nat_ble_false_iff, Int.ofNat_eq_natCast] at h ⊢ <;> omega

private theorem bound1dPt_mono_natAbs {sl1 sl2 curvLo : Int} {d : Nat}
    (h : Int.natAbs sl1 ≤ Int.natAbs sl2) :
    Cert.bound1dPt sl1 curvLo (.ofNat d) ≤ Cert.bound1dPt sl2 curvLo (.ofNat d) := by
  dsimp only [Cert.bound1dPt]
  set a1 := Int.natAbs sl1
  set a2 := Int.natAbs sl2
  have hlin : Nat.div (Nat.add 99999999 (Nat.mul a1 d)) 100000000 ≤
      Nat.div (Nat.add 99999999 (Nat.mul a2 d)) 100000000 :=
    Nat.div_le_div_right (Nat.add_le_add_left (Nat.mul_le_mul_right d h) _)
  cases curvLo with
  | ofNat c =>
    cases c with
    | zero => exact Int.ofNat_le.mpr hlin
    | succ c' =>
      dsimp only [Cert.bound1dNat]
      rw [ble_min_nat, ble_min_nat]
      have hsq : Nat.div (Nat.add 99999999 (Nat.mul a1 a1)) 100000000 ≤
          Nat.div (Nat.add 99999999 (Nat.mul a2 a2)) 100000000 :=
        Nat.div_le_div_right (Nat.add_le_add_left (Nat.mul_le_mul h h) _)
      have hv : Cert.cdivNat (Nat.mul 100000000 (Nat.div (Nat.add 99999999 (Nat.mul a1 a1))
            100000000)) (Nat.mul 4 (Nat.succ c')) ≤
          Cert.cdivNat (Nat.mul 100000000 (Nat.div (Nat.add 99999999 (Nat.mul a2 a2))
            100000000)) (Nat.mul 4 (Nat.succ c')) :=
        Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ hsq) _)
      exact min_le_min (Int.ofNat_le.mpr hlin) (Int.ofNat_le.mpr hv)
  | negSucc ck =>
    exact Int.ofNat_le.mpr (Nat.add_le_add_right hlin _)

private theorem valI_ofNat_add (u v : Nat) :
    valI (.ofNat (Nat.add u v)) = valI (.ofNat u) + valI (.ofNat v) := by
  rw [← valI_add]
  rfl

private theorem bound1dPt_sound {sl curvLo dmaxHi : Int} {δ A : ℝ}
    (hδ : |δ| ≤ valI dmaxHi) (hdmax : 0 ≤ dmaxHi) (hA : valI curvLo ≤ A) :
    valI sl * δ - A * δ ^ 2 ≤ valI (Cert.bound1dPt sl curvLo dmaxHi) := by
  cases dmaxHi with
  | negSucc _ => simp only [Int.negSucc_eq] at hdmax; omega
  | ofNat d =>
  dsimp only [Cert.bound1dPt]
  set a := Int.natAbs sl
  have habs_sl : |valI sl| = valI (.ofNat a) := by
    unfold valI
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 100000000), ← Int.cast_abs,
      Int.abs_eq_natAbs, Int.ofNat_eq_natCast]
  have hsl_nn : 0 ≤ valI (.ofNat a) := habs_sl ▸ abs_nonneg _
  have hlin_real : valI sl * δ ≤ valI (.ofNat a) * |δ| :=
    (le_abs_self _).trans_eq (by rw [abs_mul, habs_sl])
  have hlin_hi : valI (.ofNat a) * |δ| ≤
      valI (.ofNat (Nat.div (Nat.add 99999999 (Nat.mul a d)) 100000000)) :=
    (mul_le_mul_of_nonneg_left hδ hsl_nn).trans (valI_le_nat_cdiv_scale a d)
  cases curvLo with
  | ofNat c =>
    cases c with
    | zero =>
      change _ ≤ valI (.ofNat (Nat.div (Nat.add 99999999 (Nat.mul a d)) 100000000))
      have hA_nn : 0 ≤ A := valI_zero ▸ hA
      nlinarith [sq_nonneg δ, hlin_real, hlin_hi]
    | succ c' =>
      dsimp only [Cert.bound1dNat]
      rw [ble_min_nat, valI_min]
      have hA_pos : 0 < A := (valI_pos (Int.natCast_pos.mpr c'.succ_pos)).trans_le hA
      refine le_min (by nlinarith [sq_nonneg δ, hlin_real, hlin_hi]) ?_
      have hvert : valI (.ofNat a) * |δ| - A * δ ^ 2 ≤ (valI (.ofNat a)) ^ 2 / (4 * A) := by
        rw [le_div_iff₀ (by positivity), ← sq_abs δ]
        nlinarith [sq_nonneg (2 * A * |δ| - valI (.ofNat a))]
      have hsq : (valI (.ofNat a)) ^ 2 ≤
          valI (.ofNat (Nat.div (Nat.add 99999999 (Nat.mul a a)) 100000000)) :=
        (sq (valI (.ofNat a))).symm ▸ valI_le_nat_cdiv_scale a a
      have hc4_pos : 0 < Nat.mul 4 (Nat.succ c') := Nat.mul_pos (by decide) c'.succ_pos
      have h4eq : valI (.ofNat (Nat.mul 4 (Nat.succ c'))) = 4 * valI (.ofNat (Nat.succ c')) := by
        unfold valI
        simp only [Int.ofNat_eq_natCast, Nat.mul_eq]
        push_cast
        ring
      have hdiv_ge := divPos_hi_ge (a1 := .ofNat (Nat.div (Nat.add 99999999 (Nat.mul a a))
        100000000)) hc4_pos hc4_pos hsq ⟨h4eq.le, h4eq.symm.le⟩
      dsimp only at hdiv_ge
      have hA4 : (valI (.ofNat a)) ^ 2 / (4 * A) ≤
          (valI (.ofNat a)) ^ 2 / (4 * valI (.ofNat (Nat.succ c'))) :=
        div_le_div_of_nonneg_left (sq_nonneg _)
          (mul_pos (by norm_num) (valI_pos (Int.natCast_pos.mpr c'.succ_pos))) (by linarith)
      exact le_trans (by linarith [hlin_real, hvert]) (hA4.trans hdiv_ge)
  | negSucc ck =>
    dsimp only [Cert.bound1dNat]
    rw [valI_ofNat_add]
    have hnegA : -A ≤ valI (.ofNat (Nat.add ck 1)) := by
      have := valI_negSucc_eq ck ▸ hA
      linarith
    have hsq_le : δ ^ 2 ≤ valI (.ofNat (Nat.div (Nat.add 99999999 (Nat.mul d d)) 100000000)) :=
      (sq_abs δ ▸ pow_le_pow_left₀ (abs_nonneg δ) hδ 2).trans
        ((sq (valI (.ofNat d))).symm ▸ valI_le_nat_cdiv_scale d d)
    have hq_hi := (mul_le_mul hnegA hsq_le (sq_nonneg δ)
      (valI_nonneg (Int.natCast_nonneg _))).trans (valI_le_nat_cdiv_scale _ _)
    linarith [hlin_real, hlin_hi, hq_hi]

private theorem bound1dIv_sound {sl curv : Cert.Ival} {dmaxHi : Int} {s A δ : ℝ}
    (hs : MemI s sl) (hA : MemI A curv) (hδ : |δ| ≤ valI dmaxHi) (hdmax : 0 ≤ dmaxHi) :
    s * δ - A * δ ^ 2 ≤ valI (Cert.bound1dIv sl curv dmaxHi) := by
  cases dmaxHi with
  | negSucc _ => simp only [Int.negSucc_eq] at hdmax; omega
  | ofNat d =>
  have hmax : Cert.bound1dIv sl curv (.ofNat d) =
      max (Cert.bound1dPt sl.lo curv.lo (.ofNat d)) (Cert.bound1dPt sl.hi curv.lo (.ofNat d)) := by
    dsimp only [Cert.bound1dIv]
    cases h : Nat.ble (Int.natAbs sl.lo) (Int.natAbs sl.hi) <;>
      simp only [Nat.ble_eq, nat_ble_false_iff] at h
    · exact (max_eq_left (bound1dPt_mono_natAbs h.le)).symm
    · exact (max_eq_right (bound1dPt_mono_natAbs h)).symm
  rw [hmax, valI_max]
  rcases le_or_gt 0 δ with h0 | h0
  · exact le_trans (by nlinarith [hs.2])
      ((bound1dPt_sound hδ hdmax hA.1 (sl := sl.hi)).trans (le_max_right _ _))
  · exact le_trans (by nlinarith [hs.1])
      ((bound1dPt_sound hδ hdmax hA.1 (sl := sl.lo)).trans (le_max_left _ _))

/-! ### Part 2: Box semantics, `clampBox` soundness, and leaf checkers -/

section Space

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private noncomputable abbrev pairVx (u : Fin 4 → E) : ℝ := (1 + pairSab u) / 2
private noncomputable abbrev pairVy (u : Fin 4 → E) : ℝ := (1 + pairScd u) / 2
private noncomputable abbrev pairD (u : Fin 4 → E) : ℝ := pairVx u * pairVy u - pairRb u ^ 2
private noncomputable abbrev pairU1 (u : Fin 4 → E) : ℝ := pairO1 u / pairD u
private noncomputable abbrev pairU2 (u : Fin 4 → E) : ℝ := pairO2 u / pairD u
private noncomputable abbrev pairX1 (u : Fin 4 → E) : ℝ := pairU1 u * pairRb u
private noncomputable abbrev pairX2 (u : Fin 4 → E) : ℝ := pairU2 u * pairRb u
private noncomputable abbrev pairP (u : Fin 4 → E) : ℝ :=
  pairU1 u * pairU2 u * pairVx u * pairVy u
private noncomputable abbrev pairDetM (u : Fin 4 → E) : ℝ :=
  (1 - pairX1 u) * (1 - pairX2 u) - pairP u
private noncomputable abbrev pairDetM2 (u : Fin 4 → E) : ℝ :=
  (1 - pairX1 u) * (1 - pairX2 u) - 2 * pairP u
private noncomputable abbrev pairK00 (u : Fin 4 → E) : ℝ :=
  (1 - pairSab u) / 2 - pairO1 u ^ 2 * pairVx u / pairD u
private noncomputable abbrev pairK11 (u : Fin 4 → E) : ℝ :=
  (1 - pairScd u) / 2 - pairO2 u ^ 2 * pairVy u / pairD u
private noncomputable abbrev pairK01 (u : Fin 4 → E) : ℝ :=
  pairTau u + pairO1 u * pairO2 u * pairRb u / pairD u
private noncomputable abbrev pairDetK (u : Fin 4 → E) : ℝ :=
  pairK00 u * pairK11 u - pairK01 u ^ 2

private def MemBox (u : Fin 4 → E) (b : Cert.BoxI) : Prop :=
  MemI (pairSab u) ⟨b.a0, b.a1⟩ ∧
  MemI (pairScd u) ⟨b.b0, b.b1⟩ ∧
  MemI (pairRb u) ⟨b.r0, b.r1⟩ ∧
  MemI (pairO1 u) ⟨b.o10, b.o11⟩ ∧
  MemI (pairO2 u) ⟨b.o20, b.o21⟩ ∧
  MemI (pairTau u) ⟨b.t0, b.t1⟩

private def BoxValid (b : Cert.BoxI) : Prop :=
  ∀ u : Fin 4 → E, IsAdmissiblePair u → 0 ≤ pairO1 u → pairO1 u ≤ pairO2 u →
    MemBox u b → pairCost u 0 ≤ 27735 / 100000

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem not_memBox_of_isEmptyBox {b : Cert.BoxI} (hemp : Cert.isEmptyBox b = true)
    (u : Fin 4 → E) : ¬MemBox u b := by
  intro ⟨ha, hb, hr, ho1, ho2, ht⟩
  unfold Cert.isEmptyBox at hemp
  simp only [Bool.or_eq_true, iblt_iff] at hemp
  rcases hemp with ((((h | h) | h) | h) | h) | h
  · linarith [ha.1, ha.2, valI_lt h]
  · linarith [hb.1, hb.2, valI_lt h]
  · linarith [hr.1, hr.2, valI_lt h]
  · linarith [ho1.1, ho1.2, valI_lt h]
  · linarith [ho2.1, ho2.2, valI_lt h]
  · linarith [ht.1, ht.2, valI_lt h]

omit [BorelSpace E] in
private theorem boxValid_of_isEmptyBox {b : Cert.BoxI} (hemp : Cert.isEmptyBox b = true) :
    BoxValid (E := E) b :=
  fun u _ _ _ hm => (not_memBox_of_isEmptyBox hemp u hm).elim

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem box_nonempty_coords {u : Fin 4 → E} {b : Cert.BoxI} (hm : MemBox u b) :
    b.a0 ≤ b.a1 ∧ b.b0 ≤ b.b1 ∧ b.r0 ≤ b.r1 ∧
    b.o10 ≤ b.o11 ∧ b.o20 ≤ b.o21 ∧ b.t0 ≤ b.t1 := by
  have hle {x : ℝ} {lo hi : Int} (h : MemI x ⟨lo, hi⟩) : lo ≤ hi :=
    valI_strictMono.le_iff_le.mp (h.1.trans h.2)
  exact ⟨hle hm.1, hle hm.2.1, hle hm.2.2.1, hle hm.2.2.2.1, hle hm.2.2.2.2.1, hle hm.2.2.2.2.2⟩

private theorem intEq_iff (a b : Int) : Cert.intEq a b = true ↔ a = b := by
  cases a <;> cases b <;>
    simp only [Cert.intEq, Nat.beq_eq, Bool.false_eq_true, Int.ofNat.injEq,
      Int.negSucc.injEq, reduceCtorEq]

private theorem boxEq_iff (a b : Cert.BoxI) : Cert.boxEq a b = true ↔ a = b := by
  cases a; cases b
  simp only [Cert.boxEq, Bool.and_eq_true, intEq_iff, Cert.BoxI.mk.injEq]
  tauto

private theorem divPos_one_lo_le {y : ℝ} {b : Cert.Ival} (hy : 0 < y) (hb : MemI y b) :
    valI (Cert.ivDivPos (Cert.ivConst Cert.certScale) b).lo ≤ 1 / y := by
  cases b with | mk blo bhi =>
  rcases hb with ⟨_, hb1⟩
  have hbhi_pos : 0 < bhi :=
    valI_strictMono.lt_iff_lt.mp (valI_zero.symm ▸ lt_of_lt_of_le hy hb1)
  cases blo with
  | negSucc _ =>
    dsimp only [Cert.ivDivPos]
    rw [valI_zero]
    positivity
  | ofNat b0 =>
    cases bhi with
    | negSucc _ => omega
    | ofNat b1 =>
      dsimp only [Cert.ivDivPos, Cert.ivConst, Cert.certScale]
      exact (valI_ediv_le (Int.mul Cert.certScale Cert.certScale) (.ofNat b1) hbhi_pos).trans (by
    rw [valI_div_scale _ _ hbhi_pos, valI_certScale]
    exact one_div_le_one_div_of_le hy hb1)

private theorem valI_imax_zero_divPos_one_le {y : ℝ} {b : Cert.Ival} (hy : 0 < y)
    (hb : MemI y b) :
    0 ≤ valI (Cert.imax 0 (Cert.ivDivPos (Cert.ivConst Cert.certScale) b).lo) ∧
    valI (Cert.imax 0 (Cert.ivDivPos (Cert.ivConst Cert.certScale) b).lo) ≤ 1 / y := by
  rw [valI_imax, valI_zero]
  exact ⟨le_max_left _ _, max_le (div_nonneg zero_le_one hy.le) (divPos_one_lo_le hy hb)⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem pair_k00_k11_k01_psd {u : Fin 4 → E} (hadm : IsAdmissiblePair u)
    (hD_pos : 0 < pairD u) :
    0 ≤ pairK00 u ∧ 0 ≤ pairK11 u ∧ pairK01 u ^ 2 ≤ pairK00 u * pairK11 u := by
  obtain ⟨_, _, _, _, _, _, _, hwu_sq, hwv_sq, hwuv, _⟩ := pair_orth_residuals hadm.1 hD_pos
  dsimp only [pairK00, pairK11, pairK01, pairVx, pairVy, pairD]
  refine ⟨hwu_sq ▸ sq_nonneg _, hwv_sq ▸ sq_nonneg _, ?_⟩
  rw [← hwuv, ← hwu_sq, ← hwv_sq]
  simpa only [sq_abs, mul_pow] using
    pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem schur_mul2_eq (a b : ℝ) (sig : Int) :
    2 * (3 / 14 * a + (sig : ℝ) * (8 / 35) * b) =
      ((15 : Int) * a + (sig * 16 : Int) * b) / (35 : Int) := by
  push_cast; ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem schur_mul2_sq (a b : ℝ) (sig : Int) :
    (2 * (3 / 14 * a + (sig : ℝ) * (8 / 35) * b)) ^ 2 =
      ((15 : Int) * a + (sig * 16 : Int) * b) ^ 2 / (1225 : Int) := by
  rw [schur_mul2_eq]; push_cast; ring

private structure SchurBoxData (u : Fin 4 → E) (b : Cert.BoxI) (sig : Int) : Prop where
  ha1_m : MemI (1322905 / 1000000 - pairSab u) ⟨Cert.c2I - b.a1, Cert.c2I - b.a0⟩
  ha2_m : MemI (1322905 / 1000000 + pairSab u) ⟨Cert.c2I + b.a0, Cert.c2I + b.a1⟩
  hd1_m : MemI (1322905 / 1000000 - pairScd u) ⟨Cert.c2I - b.b1, Cert.c2I - b.b0⟩
  hd2_m : MemI (1322905 / 1000000 + pairScd u) ⟨Cert.c2I + b.b0, Cert.c2I + b.b1⟩
  hm11_35 : MemI ((15 : Int) * pairRb u + (sig * 16 : Int) * pairTau u)
    (Cert.ivAdd (Cert.ivScaleInt 15 ⟨b.r0, b.r1⟩) (Cert.ivScaleInt (sig * 16) ⟨b.t0, b.t1⟩))
  hm22_35 : MemI ((15 : Int) * pairTau u + (sig * 16 : Int) * pairRb u)
    (Cert.ivAdd (Cert.ivScaleInt 15 ⟨b.t0, b.t1⟩) (Cert.ivScaleInt (sig * 16) ⟨b.r0, b.r1⟩))
  hm12_35 : MemI ((15 : Int) * pairO2 u + (sig * 16 : Int) * pairO1 u)
    (Cert.ivAdd (Cert.ivScaleInt 15 ⟨b.o20, b.o21⟩) (Cert.ivScaleInt (sig * 16) ⟨b.o10, b.o11⟩))
  hm21_35 : MemI ((15 : Int) * pairO1 u + (sig * 16 : Int) * pairO2 u)
    (Cert.ivAdd (Cert.ivScaleInt 15 ⟨b.o10, b.o11⟩) (Cert.ivScaleInt (sig * 16) ⟨b.o20, b.o21⟩))
  hx1_m : MemI ((1322905 / 1000000 + pairSab u) *
      ((1322905 / 1000000 - pairSab u) * (1322905 / 1000000 - pairScd u) -
        (2 * (3 / 14 * pairRb u + (sig : ℝ) * (8 / 35) * pairTau u)) ^ 2) -
      (1322905 / 1000000 - pairSab u) *
        (2 * (3 / 14 * pairO1 u + (sig : ℝ) * (8 / 35) * pairO2 u)) ^ 2)
    (Cert.ivSub
      (Cert.ivMul ⟨Cert.c2I + b.a0, Cert.c2I + b.a1⟩
        (Cert.ivSub (Cert.ivMul ⟨Cert.c2I - b.a1, Cert.c2I - b.a0⟩
            ⟨Cert.c2I - b.b1, Cert.c2I - b.b0⟩)
          (Cert.ivDivInt (Cert.ivSq (Cert.ivAdd (Cert.ivScaleInt 15 ⟨b.r0, b.r1⟩)
            (Cert.ivScaleInt (sig * 16) ⟨b.t0, b.t1⟩))) 1225)))
      (Cert.ivMul ⟨Cert.c2I - b.a1, Cert.c2I - b.a0⟩
        (Cert.ivDivInt (Cert.ivSq (Cert.ivAdd (Cert.ivScaleInt 15 ⟨b.o10, b.o11⟩)
          (Cert.ivScaleInt (sig * 16) ⟨b.o20, b.o21⟩))) 1225)))
  hx2_m : MemI ((1322905 / 1000000 + pairSab u) *
      ((1322905 / 1000000 - pairSab u) * (1322905 / 1000000 + pairScd u) -
        (2 * (3 / 14 * pairO2 u + (sig : ℝ) * (8 / 35) * pairO1 u)) ^ 2) -
      (1322905 / 1000000 - pairSab u) *
        (2 * (3 / 14 * pairTau u + (sig : ℝ) * (8 / 35) * pairRb u)) ^ 2)
    (Cert.ivSub
      (Cert.ivMul ⟨Cert.c2I + b.a0, Cert.c2I + b.a1⟩
        (Cert.ivSub (Cert.ivMul ⟨Cert.c2I - b.a1, Cert.c2I - b.a0⟩
            ⟨Cert.c2I + b.b0, Cert.c2I + b.b1⟩)
          (Cert.ivDivInt (Cert.ivSq (Cert.ivAdd (Cert.ivScaleInt 15 ⟨b.o20, b.o21⟩)
            (Cert.ivScaleInt (sig * 16) ⟨b.o10, b.o11⟩))) 1225)))
      (Cert.ivMul ⟨Cert.c2I - b.a1, Cert.c2I - b.a0⟩
        (Cert.ivDivInt (Cert.ivSq (Cert.ivAdd (Cert.ivScaleInt 15 ⟨b.t0, b.t1⟩)
          (Cert.ivScaleInt (sig * 16) ⟨b.r0, b.r1⟩))) 1225)))
  hy_m : MemI ((1322905 / 1000000 + pairSab u) *
        |2 * (3 / 14 * pairRb u + (sig : ℝ) * (8 / 35) * pairTau u)| *
        |2 * (3 / 14 * pairO2 u + (sig : ℝ) * (8 / 35) * pairO1 u)| +
      (1322905 / 1000000 - pairSab u) *
        |2 * (3 / 14 * pairO1 u + (sig : ℝ) * (8 / 35) * pairO2 u)| *
        |2 * (3 / 14 * pairTau u + (sig : ℝ) * (8 / 35) * pairRb u)|)
    (Cert.ivDivInt (Cert.ivAdd
      (Cert.ivMul ⟨Cert.c2I + b.a0, Cert.c2I + b.a1⟩
        (Cert.ivMul
          (Cert.ivAbs (Cert.ivAdd (Cert.ivScaleInt 15 ⟨b.r0, b.r1⟩)
            (Cert.ivScaleInt (sig * 16) ⟨b.t0, b.t1⟩)))
          (Cert.ivAbs (Cert.ivAdd (Cert.ivScaleInt 15 ⟨b.o20, b.o21⟩)
            (Cert.ivScaleInt (sig * 16) ⟨b.o10, b.o11⟩)))))
      (Cert.ivMul ⟨Cert.c2I - b.a1, Cert.c2I - b.a0⟩
        (Cert.ivMul
          (Cert.ivAbs (Cert.ivAdd (Cert.ivScaleInt 15 ⟨b.o10, b.o11⟩)
            (Cert.ivScaleInt (sig * 16) ⟨b.o20, b.o21⟩)))
          (Cert.ivAbs (Cert.ivAdd (Cert.ivScaleInt 15 ⟨b.t0, b.t1⟩)
            (Cert.ivScaleInt (sig * 16) ⟨b.r0, b.r1⟩)))))) 1225)
  hsq21_m : MemI ((2 * (3 / 14 * pairO1 u + (sig : ℝ) * (8 / 35) * pairO2 u)) ^ 2)
    (Cert.ivDivInt (Cert.ivSq (Cert.ivAdd (Cert.ivScaleInt 15 ⟨b.o10, b.o11⟩)
      (Cert.ivScaleInt (sig * 16) ⟨b.o20, b.o21⟩))) 1225)
  hsch : schurPairIneq (pairSab u) (pairScd u) ⟪u 0, u 2⟫ ⟪u 1, u 3⟫
    ⟪u 0, u 3⟫ ⟪u 1, u 2⟫ (sig : ℝ)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem schurBoxData_of_memBox {u : Fin 4 → E} {b : Cert.BoxI} {sig : Int}
    (hadm : IsAdmissiblePair u) (hm : MemBox u b) (hsig : sig = 1 ∨ sig = -1) :
    SchurBoxData u b sig := by
  rcases hm with ⟨ha, hcd, hr, ho1, ho2, ht⟩
  have ha1_m : MemI (1322905 / 1000000 - pairSab u) ⟨Cert.c2I - b.a1, Cert.c2I - b.a0⟩ := by
    rw [← valI_c2I]
    simpa only [Cert.ivSub, Cert.ivConst, intSub_eq] using memI_sub (memI_const Cert.c2I) ha
  have hd1_m : MemI (1322905 / 1000000 - pairScd u) ⟨Cert.c2I - b.b1, Cert.c2I - b.b0⟩ := by
    rw [← valI_c2I]
    simpa only [Cert.ivSub, Cert.ivConst, intSub_eq] using memI_sub (memI_const Cert.c2I) hcd
  have ha2_m : MemI (1322905 / 1000000 + pairSab u) ⟨Cert.c2I + b.a0, Cert.c2I + b.a1⟩ := by
    rw [← valI_c2I]
    simpa only [Cert.ivAdd, Cert.ivConst, intAdd_eq] using memI_add (memI_const Cert.c2I) ha
  have hd2_m : MemI (1322905 / 1000000 + pairScd u) ⟨Cert.c2I + b.b0, Cert.c2I + b.b1⟩ := by
    rw [← valI_c2I]
    simpa only [Cert.ivAdd, Cert.ivConst, intAdd_eq] using memI_add (memI_const Cert.c2I) hcd
  have hm11_35 := memI_add (memI_scaleInt 15 hr) (memI_scaleInt (sig * 16) ht)
  have hm22_35 := memI_add (memI_scaleInt 15 ht) (memI_scaleInt (sig * 16) hr)
  have hm12_35 := memI_add (memI_scaleInt 15 ho2) (memI_scaleInt (sig * 16) ho1)
  have hm21_35 := memI_add (memI_scaleInt 15 ho1) (memI_scaleInt (sig * 16) ho2)
  have mk_sq {x y : ℝ} {v : Cert.Ival}
      (hm_xy : MemI ((15 : Int) * x + (sig * 16 : Int) * y) v) :
      MemI ((2 * (3 / 14 * x + (sig : ℝ) * (8 / 35) * y)) ^ 2)
        (Cert.ivDivInt (Cert.ivSq v) 1225) := by
    have h := memI_divInt (k := 1225) (by norm_num) (memI_sq hm_xy)
    rwa [← schur_mul2_sq x y sig] at h
  have hsq11_m := mk_sq hm11_35
  have hsq22_m := mk_sq hm22_35
  have hsq12_m := mk_sq hm12_35
  have hsq21_m := mk_sq hm21_35
  have hx1_m := memI_sub (memI_mul ha2_m (memI_sub (memI_mul ha1_m hd1_m) hsq11_m))
    (memI_mul ha1_m hsq21_m)
  have hx2_m := memI_sub (memI_mul ha2_m (memI_sub (memI_mul ha1_m hd2_m) hsq12_m))
    (memI_mul ha1_m hsq22_m)
  have hy_eq : ((1322905 / 1000000 + pairSab u) *
        (|(15 : Int) * pairRb u + (sig * 16 : Int) * pairTau u| *
          |(15 : Int) * pairO2 u + (sig * 16 : Int) * pairO1 u|) +
      (1322905 / 1000000 - pairSab u) *
        (|(15 : Int) * pairO1 u + (sig * 16 : Int) * pairO2 u| *
          |(15 : Int) * pairTau u + (sig * 16 : Int) * pairRb u|)) / (1225 : Int) =
      (1322905 / 1000000 + pairSab u) *
        |2 * (3 / 14 * pairRb u + (sig : ℝ) * (8 / 35) * pairTau u)| *
        |2 * (3 / 14 * pairO2 u + (sig : ℝ) * (8 / 35) * pairO1 u)| +
      (1322905 / 1000000 - pairSab u) *
        |2 * (3 / 14 * pairO1 u + (sig : ℝ) * (8 / 35) * pairO2 u)| *
        |2 * (3 / 14 * pairTau u + (sig : ℝ) * (8 / 35) * pairRb u)| := by
    have hdiv1225 (x y a b c d : ℝ) :
        (x * (a * b) + y * (c * d)) / ((1225 : Int) : ℝ) =
        x * (a / 35) * (b / 35) + y * (c / 35) * (d / 35) := by
      push_cast
      ring
    have habs35 (x y : ℝ) :
        |2 * (3 / 14 * x + (sig : ℝ) * (8 / 35) * y)| =
        |(15 : Int) * x + (sig * 16 : Int) * y| / 35 := by
      rw [schur_mul2_eq x y sig, abs_div]
      push_cast
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 35)]
    rw [habs35 (pairRb u), habs35 (pairO2 u), habs35 (pairO1 u), habs35 (pairTau u)]
    exact hdiv1225 _ _ _ _ _ _
  have hy_m := memI_divInt (k := 1225) (by norm_num) (memI_add
    (memI_mul ha2_m (memI_mul (memI_abs hm11_35) (memI_abs hm12_35)))
    (memI_mul ha1_m (memI_mul (memI_abs hm21_35) (memI_abs hm22_35))))
  rw [hy_eq] at hy_m
  have hsch : schurPairIneq (pairSab u) (pairScd u) ⟪u 0, u 2⟫ ⟪u 1, u 3⟫
      ⟪u 0, u 3⟫ ⟪u 1, u 2⟫ (sig : ℝ) := by
    rcases hadm with ⟨_, _, _, _, _, _, _, hs1, hs2, _, _⟩
    rcases hsig with rfl | rfl
    · simpa only [Int.cast_one, pairSab, pairScd] using hs1
    · simpa only [Int.cast_neg, Int.cast_one, pairSab, pairScd] using hs2
  exact ⟨ha1_m, ha2_m, hd1_m, hd2_m, hm11_35, hm22_35, hm12_35, hm21_35,
    hx1_m, hx2_m, hy_m, hsq21_m, hsch⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem calcSchurRhsHi_sound {u : Fin 4 → E} {b : Cert.BoxI} {sig : Int}
    (hadm : IsAdmissiblePair u) (hm : MemBox u b)
    (hsig : sig = 1 ∨ sig = -1) (hok : 0 ≤ Cert.calcSchurRhsHi b sig) :
    0 ≤ (pairSab u + pairScd u) / 2 + 3 / 7 * pairRb u +
      (sig : ℝ) * (16 / 35) * pairTau u - 1322905 / 1000000 +
      valI (Cert.calcSchurRhsHi b sig) := by
  unfold Cert.calcSchurRhsHi at hok ⊢
  cases hpre : Cert.schurPre b sig with
  | none => rw [hpre] at hok; dsimp only at hok; omega
  | some sp =>
    rw [hpre] at hok
    dsimp only at hok ⊢
    unfold Cert.schurPre at hpre
    simp only [bindIval_eq] at hpre hok ⊢
    split_ifs at hpre with hc1 hc2
    injection hpre with hsp; subst hsp
    split_ifs at hok ⊢ with hc3 hc4
    · omega
    · omega
    · simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, ible_false_iff] at hc1 hc4
      rw [Bool.not_eq_true, ible_false_iff] at hc2 hc3
      obtain ⟨ha1_m, ha2_m, _, _, hm11_35, _, _, _, _, hx2_m, hy_m, hsq21_m, hsch⟩ :=
        schurBoxData_of_memBox hadm hm hsig
      rcases hm with ⟨ha, hcd, _, _, _, _⟩
      have hsm_m := memI_div_ofNat 2 (memI_sub ha hcd)
      have hsp_m := memI_div_ofNat 2 (memI_add ha hcd)
      have hden_m := memI_add (memI_sub (memI_const Cert.c2I) hsp_m)
        (memI_divInt (k := 35) (by norm_num) hm11_35)
      rw [valI_c2I, ← schur_mul2_eq (pairRb u) (pairTau u) sig] at hden_m
      have hrhs_m := memI_divPos (memI_add (memI_sq hsm_m) (memI_add
        (memI_divPos (memI_mul ha1_m hsq21_m) ha2_m hc1.1.2)
        (memI_divPos (memI_sq hy_m) (memI_mul ha2_m hx2_m) hc4.2))) hden_m hc4.1
      have ha1_nn : 0 ≤ 1322905 / 1000000 - pairSab u :=
        (valI_pos hc1.1.1).le.trans ha1_m.1
      have ha2_pos : 0 < 1322905 / 1000000 + pairSab u :=
        lt_of_lt_of_le (valI_pos hc1.1.2) ha2_m.1
      have hm11_pos : 0 < 2 * (3 / 14 * pairRb u + (sig : ℝ) * (8 / 35) * pairTau u) := by
        rw [schur_mul2_eq]
        exact div_pos (lt_of_lt_of_le (valI_pos hc2) hm11_35.1) (by norm_num)
      have hx2_pos := lt_of_lt_of_le (valI_pos hc3) hx2_m.1
      have hden_pos := lt_of_lt_of_le (valI_pos hc4.1) hden_m.1
      have hrhs_le := hrhs_m.2
      rw [← add_assoc (((pairSab u - pairScd u) / 2) ^ 2)] at hrhs_le
      dsimp only [pairRb, pairO1, pairO2, pairTau] at hm11_pos hx2_pos hden_pos hrhs_le
      exact schurPairIneq_linear_rhs hsch ha1_nn ha2_pos hm11_pos hx2_pos hden_pos hrhs_le

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem clampStep1_sound {b0 b1 : Cert.BoxI} (h1 : Cert.clampStep1 b0 = some b1)
    {u : Fin 4 → E} (hadm : IsAdmissiblePair u)
    (ho1 : 0 ≤ pairO1 u) (ho12 : pairO1 u ≤ pairO2 u) (hm : MemBox u b0) :
    MemBox u b1 := by
  unfold Cert.clampStep1 at h1
  simp only [bindInt_eq, imax_eq, imin_eq, Option.some.injEq] at h1
  subst h1
  rcases hm with ⟨ha, hb, hr, h_o1, h_o2, ht⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, heq02, heq13, heq03, heq12,
    _, h02_1, h13_0, _, h03_0, _, _, h12_1⟩ := admissiblePair_root_bounds hadm ho1 ho12
  set o20 := max b0.o20 b0.o10
  set o11 := min b0.o11 b0.o21
  set dlo := max 0 (o20 - o11)
  have ho20_le : valI o20 ≤ pairO2 u := by
    rw [valI_max]; exact max_le h_o2.1 (h_o1.1.trans ho12)
  have ho11_ge : pairO1 u ≤ valI o11 := by
    rw [valI_min]; exact le_min h_o1.2 (ho12.trans h_o2.2)
  have hdlo_le : valI dlo ≤ pairO2 u - pairO1 u := by
    rw [valI_max, valI_zero, valI_sub]; exact max_le (by linarith) (by linarith)
  refine ⟨ha, hb, hr, ⟨h_o1.1, ho11_ge⟩, ⟨ho20_le, h_o2.2⟩, ?_, ?_⟩
  · simp only [valI_max, valI_add, valI_sub, valI_cminI, valI_certScale]
    exact max_le ht.1 (max_le (by linarith [hr.2, h_o1.1]) (by linarith [hr.1]))
  · simp only [valI_min, valI_sub, valI_cminI, valI_certScale]
    exact le_min ht.2 (le_min (by linarith [hr.1, h_o1.1]) (by linarith [hr.2]))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem clampStep2_sound {b1 : Cert.BoxI} {cs2 : Cert.ClampS2}
    (h2 : Cert.clampStep2 b1 = some cs2)
    {u : Fin 4 → E} (hadm : IsAdmissiblePair u) (hm1 : MemBox u b1) :
    MemBox u cs2.b ∧ cs2.srM = Cert.calcSchurRhsHi b1 (-1) ∧
    cs2.srP = Cert.calcSchurRhsHi b1 1 ∧
    cs2.b.a0 = b1.a0 ∧ cs2.b.a1 = b1.a1 ∧ cs2.b.b0 = b1.b0 ∧ cs2.b.b1 = b1.b1 ∧
    cs2.b.r0 = b1.r0 ∧ cs2.b.r1 = b1.r1 ∧ cs2.b.o10 = b1.o10 ∧ cs2.b.o11 = b1.o11 ∧
    cs2.b.o20 = b1.o20 ∧ cs2.b.o21 = b1.o21 := by
  unfold Cert.clampStep2 at h2
  simp only [bindInt_eq, imin_eq, imax_eq, Option.some.injEq] at h2
  subst h2
  rcases hm1 with ⟨ha, hb, hr, ho1, ho2, ht⟩
  have hsp_le : (pairSab u + pairScd u) / 2 ≤ valI (Cert.cdiv (b1.a1 + b1.b1) 2) :=
    (show (pairSab u + pairScd u) / 2 ≤ valI (b1.a1 + b1.b1) / (2 : Int) by
      rw [valI_add]; cast_linarith [ha.2, hb.2]).trans (valI_le_cdiv _ 2 (by norm_num))
  have hr_le : 3 / 7 * pairRb u ≤ valI (Cert.cdiv (3 * b1.r1) 7) :=
    (show 3 / 7 * pairRb u ≤ valI (3 * b1.r1) / (7 : Int) by
      rw [valI_int_mul]; cast_linarith [hr.2]).trans (valI_le_cdiv _ 7 (by norm_num))
  have htau_schur {sig : Int} (hsig : sig = 1 ∨ sig = -1)
      (hok : 0 ≤ Cert.calcSchurRhsHi b1 sig) :
      -(sig : ℝ) * pairTau u ≤ valI (Cert.cdiv (35 * (Cert.cdiv (b1.a1 + b1.b1) 2 +
        Cert.cdiv (3 * b1.r1) 7 - Cert.c2I + Cert.calcSchurRhsHi b1 sig)) 16) := by
    have hsch := calcSchurRhsHi_sound hadm ⟨ha, hb, hr, ho1, ho2, ht⟩ hsig hok
    refine (show -(sig : ℝ) * pairTau u ≤ valI (35 * (Cert.cdiv (b1.a1 + b1.b1) 2 +
        Cert.cdiv (3 * b1.r1) 7 - Cert.c2I + Cert.calcSchurRhsHi b1 sig)) / (16 : Int) by
      simp only [valI_int_mul, valI_add, valI_sub, valI_c2I]
      cast_linarith).trans (valI_le_cdiv _ 16 (by norm_num))
  refine ⟨⟨ha, hb, hr, ho1, ho2, ?_, ?_⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl⟩
  · dsimp only [MemI]; split_ifs with hp
    · rw [ible_iff] at hp
      rw [valI_max, valI_neg_int]
      exact max_le ht.1 (by cast_linarith [htau_schur (Or.inl rfl) hp])
    · exact ht.1
  · dsimp only [MemI]; split_ifs with hm
    · rw [ible_iff] at hm
      rw [valI_min]
      exact le_min ht.2 (by cast_linarith [htau_schur (Or.inr rfl) hm])
    · exact ht.2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem clampStep34_sound {b1 : Cert.BoxI} {cs2 : Cert.ClampS2} {cs3 : Cert.ClampS3}
    {b4 : Cert.BoxI}
    (hcs2 : cs2.srM = Cert.calcSchurRhsHi b1 (-1) ∧ cs2.srP = Cert.calcSchurRhsHi b1 1 ∧
      cs2.b.r1 = b1.r1)
    (h3 : Cert.clampStep3 cs2.b = some cs3) (h4 : Cert.clampStep4 b1 cs2 cs3 = some b4)
    {u : Fin 4 → E} (hadm : IsAdmissiblePair u) (hm1 : MemBox u b1) (hm2 : MemBox u cs2.b) :
    MemBox u b4 := by
  unfold Cert.clampStep3 at h3
  simp only [bindIval_eq] at h3
  split_ifs at h3 with hd_le
  rw [Bool.not_eq_true, ible_false_iff] at hd_le
  rcases hm2 with ⟨ha, hb, hr, ho1, ho2, ht⟩
  rcases cs3 with ⟨vxIv, vyIv, dIv, k00Iv, k11Iv⟩
  simp only [Option.some.injEq, Cert.ClampS3.mk.injEq] at h3
  rcases h3 with ⟨hvx_eq, hvy_eq, hdIv_eq, hk00_eq, hk11_eq⟩
  have hvx_m : MemI (pairVx u) vxIv := hvx_eq ▸ by memI_auto
  have hvy_m : MemI (pairVy u) vyIv := hvy_eq ▸ by memI_auto
  have hd_m : MemI (pairD u) dIv := hdIv_eq ▸ by rw [hvx_eq, hvy_eq]; memI_auto
  have hd_pos_i : 0 < dIv.lo := hdIv_eq ▸ hd_le
  have hD_pos : 0 < pairD u := lt_of_lt_of_le (valI_pos hd_pos_i) hd_m.1
  have hk00_m : MemI (pairK00 u) k00Iv := hk00_eq ▸ by rw [hdIv_eq, hvx_eq]; memI_auto
  have hk11_m : MemI (pairK11 u) k11Iv := hk11_eq ▸ by rw [hdIv_eq, hvy_eq]; memI_auto
  obtain ⟨hK00_nn, hK11_nn, hK01_sq⟩ := pair_k00_k11_k01_psd hadm hD_pos
  have hK01_abs : |pairK01 u| ≤ (pairK00 u + pairK11 u) / 2 := by
    have hsq : (2 * pairK01 u) ^ 2 ≤ (pairK00 u + pairK11 u) ^ 2 := by
      nlinarith only [hK01_sq, sq_nonneg (pairK00 u - pairK11 u)]
    exact abs_le.mpr ⟨by nlinarith only [hsq, hK00_nn, hK11_nn],
      by nlinarith only [hsq, hK00_nn, hK11_nn]⟩
  unfold Cert.clampStep4 at h4
  dsimp only at h4
  split at h4
  · rename_i hneg_k
    rw [Bool.or_eq_true, iblt_iff, iblt_iff] at hneg_k
    rcases hneg_k with hk0 | hk1
    · exfalso
      linarith only [hK00_nn, hk00_m.2, valI_neg hk0]
    · exfalso
      linarith only [hK11_nn, hk11_m.2, valI_neg hk1]
  · simp only [bindIval_eq, bindInt_eq, imin_eq, imax_eq, Option.some.injEq] at h4
    subst h4
    set sKK := Cert.cdiv (k00Iv.hi + k11Iv.hi) 2
    set prod := Cert.ivDivPos (Cert.ivMul
      (Cert.ivMul ⟨cs2.b.o10, cs2.b.o11⟩ ⟨cs2.b.o20, cs2.b.o21⟩) ⟨cs2.b.r0, cs2.b.r1⟩) dIv
    set uqIv := Cert.ivDivInt (Cert.ivAdd
      (Cert.ivDivPos (Cert.ivMul (Cert.ivSq ⟨cs2.b.o10, cs2.b.o11⟩) vxIv) dIv)
      (Cert.ivDivPos (Cert.ivMul (Cert.ivSq ⟨cs2.b.o20, cs2.b.o21⟩) vyIv) dIv)) 2
    set gramC := Cert.certScale / 2 - uqIv.lo
    have hprod_m : MemI (pairO1 u * pairO2 u * pairRb u / pairD u) prod := by memI_auto
    have huq_m : MemI ((pairO1 u ^ 2 * pairVx u / pairD u +
        pairO2 u ^ 2 * pairVy u / pairD u) / 2) uqIv := by memI_auto
    have hsKK_le : (pairK00 u + pairK11 u) / 2 ≤ valI sKK :=
      (show (pairK00 u + pairK11 u) / 2 ≤ valI (k00Iv.hi + k11Iv.hi) / (2 : Int) by
        rw [valI_add]
        cast_linarith only [hk00_m.2, hk11_m.2]).trans (valI_le_cdiv _ 2 (by norm_num))
    have hgram_id : (pairK00 u + pairK11 u) / 2 =
        1 / 2 - (pairSab u + pairScd u) / 4 -
          (pairO1 u ^ 2 * pairVx u / pairD u + pairO2 u ^ 2 * pairVy u / pairD u) / 2 := by
      dsimp only [pairK00, pairK11]
      ring
    have hgramc_eq : valI gramC = 1 / 2 - valI uqIv.lo := by
      dsimp only [gramC]
      unfold valI Cert.certScale
      push_cast
      ring
    have hr1_le : 3 / 7 * pairRb u ≤ valI (Cert.cdiv (3 * b1.r1) 7) :=
      (show 3 / 7 * pairRb u ≤ valI (3 * b1.r1) / (7 : Int) by
        rw [valI_int_mul]
        cast_linarith only [hm1.2.2.1.2]).trans (valI_le_cdiv _ 7 (by norm_num))
    have htau_comb {sig sr pB : Int} (hsig : sig = 1 ∨ sig = -1)
        (hsr : sr = Cert.calcSchurRhsHi b1 sig) (hok : 0 ≤ sr)
        (habs : -(sig : ℝ) * pairK01 u ≤ (pairK00 u + pairK11 u) / 2)
        (hpB : (sig : ℝ) * (pairO1 u * pairO2 u * pairRb u / pairD u) ≤ valI pB) :
        -(sig : ℝ) * pairTau u ≤
          valI (Cert.cdiv (35 * (Cert.cdiv (3 * b1.r1) 7 - Cert.c2I + sr)) 86) +
          valI (Cert.cdiv (35 * (gramC + pB)) 43) := by
      have hsch := calcSchurRhsHi_sound hadm hm1 hsig (hsr ▸ hok)
      have hcomb : -(sig : ℝ) * pairTau u ≤
          valI (35 * (Cert.cdiv (3 * b1.r1) 7 - Cert.c2I + sr)) / (86 : Int) +
          valI (35 * (gramC + pB)) / (43 : Int) := by
        simp only [valI_int_mul, valI_add, valI_sub, valI_c2I, hgramc_eq, hsr]
        dsimp only [pairK01] at habs
        cast_linarith only [hsch, hgram_id, habs, hpB, hr1_le, huq_m.1]
      linarith only [hcomb,
        valI_le_cdiv (35 * (Cert.cdiv (3 * b1.r1) 7 - Cert.c2I + sr)) 86 (by norm_num),
        valI_le_cdiv (35 * (gramC + pB)) 43 (by norm_num)]
    refine ⟨ha, hb, hr, ho1, ho2, ?_, ?_⟩
    · dsimp only [MemI]
      have ht0c_ok : valI (max cs2.b.t0 (-sKK - prod.hi)) ≤ pairTau u := by
        rw [valI_max, valI_sub, valI_neg_int]
        have habs := (abs_le.mp hK01_abs).1
        dsimp only [pairK01] at habs
        exact max_le ht.1 (by linarith only [habs, hsKK_le, hprod_m.2])
      split_ifs with hp
      · rw [ible_iff] at hp
        rw [valI_max, valI_sub, valI_neg_int]
        have h := htau_comb (Or.inl rfl) hcs2.2.1 hp (pB := prod.hi)
          (by cast_linarith only [(abs_le.mp hK01_abs).1])
          (by cast_linarith only [hprod_m.2])
        exact max_le ht0c_ok (by cast_linarith only [h])
      · exact ht0c_ok
    · dsimp only [MemI]
      have ht1c_ok : pairTau u ≤ valI (min cs2.b.t1 (sKK - prod.lo)) := by
        rw [valI_min, valI_sub]
        have habs := (abs_le.mp hK01_abs).2
        dsimp only [pairK01] at habs
        exact le_min ht.2 (by linarith only [habs, hsKK_le, hprod_m.1])
      split_ifs with hm
      · rw [ible_iff] at hm
        rw [valI_min, valI_add]
        have h := htau_comb (Or.inr rfl) hcs2.1 hm (pB := -prod.lo)
          (by cast_linarith only [(abs_le.mp hK01_abs).2])
          (by rw [valI_neg_int]; cast_linarith only [hprod_m.1])
        refine le_min ht1c_ok ?_
        rw [show gramC - prod.lo = gramC + -prod.lo from sub_eq_add_neg _ _]
        cast_linarith only [h]
      · exact ht1c_ok

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem clampBox_sound {b0 b : Cert.BoxI} (hcl : Cert.clampBox b0 = some b)
    {u : Fin 4 → E} (hadm : IsAdmissiblePair u)
    (ho1 : 0 ≤ pairO1 u) (ho12 : pairO1 u ≤ pairO2 u) (hm : MemBox u b0) :
    MemBox u b := by
  unfold Cert.clampBox at hcl
  rw [evalBox_eq] at hcl; dsimp only at hcl
  split at hcl; · cases hcl
  rename_i b1 h1
  have hm1 := clampStep1_sound h1 hadm ho1 ho12 hm
  split_ifs at hcl with hemp
  · injection hcl with hb; exact hb ▸ hm1
  · split at hcl; · cases hcl
    rename_i cs2 h2
    obtain ⟨hm2, hsrM, hsrP, _, _, _, _, _, hr1_eq, _, _, _, _⟩ :=
      clampStep2_sound h2 hadm hm1
    split_ifs at hcl with htem
    · injection hcl with hb; exact hb ▸ hm2
    · cases h3 : Cert.clampStep3 cs2.b with
      | none => rw [h3] at hcl; injection hcl with hb; exact hb ▸ hm2
      | some cs3 =>
        rw [h3] at hcl
        exact clampStep34_sound ⟨hsrM, hsrP, hr1_eq⟩ h3 hcl hadm hm1 hm2

omit [BorelSpace E] in
private theorem chkSchur_sound {b : Cert.BoxI} {sigPos : Bool}
    (hok : Cert.chkSchur b sigPos = true) : BoxValid (E := E) b := by
  intro u hadm ho1 ho12 hm
  exfalso
  unfold Cert.chkSchur at hok
  simp only [bindIval_eq, Bool.and_eq_true, iblt_iff] at hok
  rcases hok with ⟨⟨hx1_pos, hx2_pos⟩, hlt⟩
  set sig : Int := if sigPos then 1 else -1
  have hsig : sig = 1 ∨ sig = -1 := by dsimp only [sig]; split_ifs <;> simp
  have hrb := admissiblePair_root_bounds hadm ho1 ho12
  have ha1_nn : 0 ≤ 1322905 / 1000000 - pairSab u := by linarith only [hrb.2.1]
  have ha2_pos : 0 < 1322905 / 1000000 + pairSab u := by linarith only [hrb.1]
  obtain ⟨_, _, _, _, _, _, _, _, hx1_m, hx2_m, hy_m, _, hsch⟩ :=
    schurBoxData_of_memBox hadm hm hsig
  have hprod_lo := (memI_mul hx1_m hx2_m).1
  have hsq_y_hi := (memI_sq hy_m).2
  have hstrict := valI_lt hlt
  set M11 := 2 * (3 / 14 * pairRb u + (sig : ℝ) * (8 / 35) * pairTau u)
  set M12 := 2 * (3 / 14 * pairO2 u + (sig : ℝ) * (8 / 35) * pairO1 u)
  set M21 := 2 * (3 / 14 * pairO1 u + (sig : ℝ) * (8 / 35) * pairO2 u)
  set M22 := 2 * (3 / 14 * pairTau u + (sig : ℝ) * (8 / 35) * pairRb u)
  set A1 := 1322905 / 1000000 - pairSab u
  set A2 := 1322905 / 1000000 + pairSab u
  have hsch' : (A2 * (A1 * (1322905 / 1000000 - pairScd u) - M11 ^ 2) - A1 * M21 ^ 2) *
      (A2 * (A1 * (1322905 / 1000000 + pairScd u) - M12 ^ 2) - A1 * M22 ^ 2) ≤
      (A2 * M11 * M12 + A1 * M21 * M22) ^ 2 := hsch
  have hy_le : (A2 * M11 * M12 + A1 * M21 * M22) ^ 2 ≤
      (A2 * |M11| * |M12| + A1 * |M21| * |M22|) ^ 2 := by
    rw [← sq_abs (A2 * M11 * M12 + A1 * M21 * M22)]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    calc |A2 * M11 * M12 + A1 * M21 * M22|
        ≤ |A2 * M11 * M12| + |A1 * M21 * M22| := abs_add_le _ _
      _ = A2 * |M11| * |M12| + A1 * |M21| * |M22| := by
          have h1 : |A2 * M11 * M12| = A2 * |M11| * |M12| := by
            rw [abs_mul, abs_mul, abs_of_pos ha2_pos]
          have h2 : |A1 * M21 * M22| = A1 * |M21| * |M22| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha1_nn]
          rw [h1, h2]
  exact not_lt_of_ge ((hprod_lo.trans hsch').trans (hy_le.trans hsq_y_hi)) hstrict

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem pair_gram_psd_bounds {u : Fin 4 → E} (hadm : IsAdmissiblePair u) :
    0 ≤ pairD u ∧
    pairO1 u ^ 2 * pairVx u ≤ (1 - pairSab u) / 2 * pairD u ∧
    pairO2 u ^ 2 * pairVy u ≤ (1 - pairScd u) / 2 * pairD u := by
  rcases hadm with ⟨hu, hab, hcd, _⟩
  let p_x := (1 / 2 : ℝ) • (u 0 + u 1)
  let p_y := (1 / 2 : ℝ) • (u 2 + u 3)
  let d_x := (1 / 2 : ℝ) • (u 0 - u 1)
  let d_y := (1 / 2 : ℝ) • (u 2 - u 3)
  have hadd_sq {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
      ‖(1 / 2 : ℝ) • (a + b)‖ ^ 2 = (1 + ⟪a, b⟫) / 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_add_sq_real, ha, hb]; ring
  have hsub_sq {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
      ‖(1 / 2 : ℝ) • (a - b)‖ ^ 2 = (1 - ⟪a, b⟫) / 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_sub_sq_real, ha, hb]; ring
  have hpx : ‖p_x‖ ^ 2 = pairVx u := hadd_sq (hu 0) (hu 1)
  have hpy : ‖p_y‖ ^ 2 = pairVy u := hadd_sq (hu 2) (hu 3)
  have hdx : ‖d_x‖ ^ 2 = (1 - pairSab u) / 2 := hsub_sq (hu 0) (hu 1)
  have hdy : ‖d_y‖ ^ 2 = (1 - pairScd u) / 2 := hsub_sq (hu 2) (hu 3)
  have hpxy : ⟪p_x, p_y⟫ = pairRb u := by
    dsimp only [p_x, p_y, pairRb]
    simp only [real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right]; ring
  have horth {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
      ⟪(1 / 2 : ℝ) • (a + b), (1 / 2 : ℝ) • (a - b)⟫ = 0 := by
    simp only [real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_sub_right,
      real_inner_self_eq_norm_sq, ha, hb, real_inner_comm b a]; ring
  have hpd_yx : ⟪p_y, d_x⟫ = pairO1 u := by
    dsimp only [p_y, d_x, pairO1]
    simp only [real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_sub_right,
      real_inner_comm (u 2), real_inner_comm (u 3)]; ring
  have hpd_xy : ⟪p_x, d_y⟫ = pairO2 u := by
    dsimp only [p_x, d_y, pairO2]
    simp only [real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_sub_right]; ring
  have hD_nn : 0 ≤ pairD u := by
    have hsq := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm p_x p_y) 2
    rw [sq_abs, mul_pow, hpx, hpy, hpxy] at hsq
    dsimp only [pairD]; linarith
  have hproj {a b d : E} (ha : 0 < ‖a‖ ^ 2) (had : ⟪a, d⟫ = 0) :
      ⟪b, d⟫ ^ 2 * ‖a‖ ^ 2 ≤ ‖d‖ ^ 2 * (‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫ ^ 2) := by
    let q := (‖a‖ ^ 2) • b - ⟪a, b⟫ • a
    have hq_sq : ‖q‖ ^ 2 = ‖a‖ ^ 2 * (‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫ ^ 2) := by
      dsimp only [q]
      rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right,
        real_inner_comm b a]; ring
    have hq_in : ⟪q, d⟫ = ‖a‖ ^ 2 * ⟪b, d⟫ := by
      dsimp only [q]
      rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, had]; ring
    have hcs := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm q d) 2
    rw [sq_abs, mul_pow, hq_in, hq_sq] at hcs
    exact le_of_mul_le_mul_left (by linarith) ha
  have ho1_le := hproj (a := p_x) (b := p_y) (d := d_x)
    (by rw [hpx]; dsimp only [pairVx, pairSab]; linarith) (horth (hu 0) (hu 1))
  have ho2_le := hproj (a := p_y) (b := p_x) (d := d_y)
    (by rw [hpy]; dsimp only [pairVy, pairScd]; linarith) (horth (hu 2) (hu 3))
  rw [hpx, hpy, hdx, hpxy, hpd_yx] at ho1_le
  rw [hpx, hpy, hdy, real_inner_comm p_x p_y, hpxy, hpd_xy] at ho2_le
  exact ⟨hD_nn, ho1_le, by simpa only [mul_comm (pairVy u) (pairVx u)] using ho2_le⟩

omit [BorelSpace E] in
private theorem chkGram_sound {b : Cert.BoxI} (hok : Cert.chkGram b = true) :
    BoxValid (E := E) b := by
  intro u hadm _ _ hm
  exfalso
  rcases hm with ⟨ha, hcd, hr, h_o1, h_o2, ht⟩
  obtain ⟨hD_nn, ho1_le, ho2_le⟩ := pair_gram_psd_bounds hadm
  dsimp only [pairD, pairVx, pairVy] at hD_nn ho1_le ho2_le
  have hvx_m := memI_div_ofNat 2 (memI_add memI_one ha)
  have hvy_m := memI_div_ofNat 2 (memI_add memI_one hcd)
  have hd_m := memI_sub (memI_mul hvx_m hvy_m) (memI_sq hr)
  have hh1a_m := memI_div_ofNat 2 (memI_sub memI_one ha)
  have hh1b_m := memI_div_ofNat 2 (memI_sub memI_one hcd)
  unfold Cert.chkGram at hok
  simp only [bindIval_eq] at hok
  split_ifs at hok with c1 c2 c3 c4 c5
  · rw [iblt_iff] at c1
    linarith [hD_nn, hd_m.2, valI_neg c1]
  · rw [iblt_iff] at c2
    linarith [ho1_le, (memI_mul hh1a_m hd_m).2, (memI_mul (memI_sq h_o1) hvx_m).1, valI_lt c2]
  · rw [iblt_iff] at c3
    linarith [ho2_le, (memI_mul hh1b_m hd_m).2, (memI_mul (memI_sq h_o2) hvy_m).1, valI_lt c3]
  · rw [iblt_iff] at c4
    have hD_pos := lt_of_lt_of_le (valI_pos c4) hd_m.1
    obtain ⟨hK00_nn, hK11_nn, _⟩ := pair_k00_k11_k01_psd hadm hD_pos
    dsimp only [pairK00, pairK11, pairVx, pairVy, pairD] at hK00_nn hK11_nn
    have hk00_m := memI_sub hh1a_m (memI_divPos (memI_mul (memI_sq h_o1) hvx_m) hd_m c4)
    have hk11_m := memI_sub hh1b_m (memI_divPos (memI_mul (memI_sq h_o2) hvy_m) hd_m c4)
    rw [Bool.or_eq_true, iblt_iff, iblt_iff] at c5
    rcases c5 with c5 | c5
    · linarith [hK00_nn, hk00_m.2, valI_neg c5]
    · linarith [hK11_nn, hk11_m.2, valI_neg c5]
  · rw [iblt_iff] at c4 hok
    have hD_pos := lt_of_lt_of_le (valI_pos c4) hd_m.1
    obtain ⟨hK00_nn, hK11_nn, hK01_sq⟩ := pair_k00_k11_k01_psd hadm hD_pos
    have hk00_m := memI_sub hh1a_m (memI_divPos (memI_mul (memI_sq h_o1) hvx_m) hd_m c4)
    have hk11_m := memI_sub hh1b_m (memI_divPos (memI_mul (memI_sq h_o2) hvy_m) hd_m c4)
    have hk01_m := memI_add ht (memI_divPos (memI_mul (memI_mul h_o1 h_o2) hr) hd_m c4)
    have hprod_m := memI_mul (memI_imax_zero_of_nonneg hK00_nn hk00_m)
      (memI_imax_zero_of_nonneg hK11_nn hk11_m)
    exact not_lt_of_ge (((memI_sq hk01_m).1.trans hK01_sq).trans hprod_m.2) (valI_lt hok)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem cross_slos_le {u : Fin 4 → E} {b : Cert.BoxI}
    (hadm : IsAdmissiblePair u) (ho1 : 0 ≤ pairO1 u) (ho12 : pairO1 u ≤ pairO2 u)
    (hm : MemBox u b) :
    let dlo := Cert.imax 0 (b.o20 - b.o11)
    let s0 := Cert.imin Cert.certScale (Cert.imax Cert.cminI (b.r0 + b.o10 + b.o20 + b.t0))
    let s1 := Cert.imin Cert.certScale (Cert.imax Cert.cminI (b.r0 - b.o11 - b.o21 + b.t0))
    let s2 := Cert.imin Cert.certScale (Cert.imax Cert.cminI (b.r0 - (b.o21 - b.o10) - b.t1))
    let s3 := Cert.imin Cert.certScale (Cert.imax Cert.cminI (b.r0 + dlo - b.t1))
    valI s0 ≤ ⟪u 0, u 2⟫ ∧ ⟪u 0, u 2⟫ ≤ 1 ∧ s0 ≤ Cert.certScale ∧
    valI s1 ≤ ⟪u 1, u 3⟫ ∧ ⟪u 1, u 3⟫ ≤ 1 ∧ s1 ≤ Cert.certScale ∧
    valI s2 ≤ ⟪u 0, u 3⟫ ∧ ⟪u 0, u 3⟫ ≤ 1 ∧ s2 ≤ Cert.certScale ∧
    valI s3 ≤ ⟪u 1, u 2⟫ ∧ ⟪u 1, u 2⟫ ≤ 1 ∧ s3 ≤ Cert.certScale := by
  intro dlo s0 s1 s2 s3
  rcases hm with ⟨_, _, hr, h_o1, h_o2, ht⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, heq02, heq13, heq03, heq12,
    h02_0, h02_1, h13_0, h13_1, h03_0, h03_1, h12_0, h12_1⟩ :=
    admissiblePair_root_bounds hadm ho1 ho12
  have hdlo_le : valI dlo ≤ pairO2 u - pairO1 u := by
    rw [valI_imax, valI_zero, valI_sub]; exact max_le (by linarith) (by linarith [h_o1.2, h_o2.1])
  have clamp_le (x : ℝ) (raw : Int) (hlo1 : 79998000 / 100000000 ≤ x) (hhi : x ≤ 1)
      (hlo2 : valI raw ≤ x) :
      valI (Cert.imin Cert.certScale (Cert.imax Cert.cminI raw)) ≤ x ∧
      x ≤ 1 ∧ Cert.imin Cert.certScale (Cert.imax Cert.cminI raw) ≤ Cert.certScale := by
    rw [imin_eq]
    refine ⟨(valI_mono (min_le_right _ _)).trans ?_, hhi, min_le_left _ _⟩
    rw [valI_imax, valI_cminI]; exact max_le hlo1 hlo2
  have c0 := clamp_le ⟪u 0, u 2⟫ (b.r0 + b.o10 + b.o20 + b.t0) h02_0 h02_1 (by
    simp only [valI_add]; linarith [hr.1, h_o1.1, h_o2.1, ht.1])
  have c1 := clamp_le ⟪u 1, u 3⟫ (b.r0 - b.o11 - b.o21 + b.t0) h13_0 h13_1 (by
    simp only [valI_add, valI_sub]; linarith [hr.1, h_o1.2, h_o2.2, ht.1])
  have c2 := clamp_le ⟪u 0, u 3⟫ (b.r0 - (b.o21 - b.o10) - b.t1) h03_0 h03_1 (by
    simp only [valI_sub]; linarith [hr.1, h_o1.1, h_o2.2, ht.2])
  have c3 := clamp_le ⟪u 1, u 2⟫ (b.r0 + dlo - b.t1) h12_0 h12_1 (by
    simp only [valI_add, valI_sub]; linarith [hr.1, ht.2])
  exact ⟨c0.1, c0.2.1, c0.2.2, c1.1, c1.2.1, c1.2.2, c2.1, c2.2.1, c2.2.2,
    c3.1, c3.2.1, c3.2.2⟩

private theorem match_quad6 {β : Type*} {fail res : β} (hne : res ≠ fail)
    (ia ib ic0 ic1 ic2 ic3 : Nat)
    (f : Cert.QuadI → Cert.QuadI → Cert.QuadI → Cert.QuadI → Cert.QuadI → Cert.QuadI → β)
    (h : (match Cert.starQI ia, Cert.starQI ib, Cert.crossQI ic0,
            Cert.crossQI ic1, Cert.crossQI ic2, Cert.crossQI ic3 with
          | some qa, some qb, some qc0, some qc1, some qc2, some qc3 =>
            f qa qb qc0 qc1 qc2 qc3
          | _, _, _, _, _, _ => fail) = res) :
    ∃ qa qb qc0 qc1 qc2 qc3,
      Cert.starQI ia = some qa ∧ Cert.starQI ib = some qb ∧
      Cert.crossQI ic0 = some qc0 ∧ Cert.crossQI ic1 = some qc1 ∧
      Cert.crossQI ic2 = some qc2 ∧ Cert.crossQI ic3 = some qc3 ∧
      f qa qb qc0 qc1 qc2 qc3 = res := by
  cases hqa : Cert.starQI ia with
  | none => rw [hqa] at h; exact absurd h hne.symm
  | some qa =>
  cases hqb : Cert.starQI ib with
  | none => rw [hqa, hqb] at h; exact absurd h hne.symm
  | some qb =>
  cases hqc0 : Cert.crossQI ic0 with
  | none => rw [hqa, hqb, hqc0] at h; exact absurd h hne.symm
  | some qc0 =>
  cases hqc1 : Cert.crossQI ic1 with
  | none => rw [hqa, hqb, hqc0, hqc1] at h; exact absurd h hne.symm
  | some qc1 =>
  cases hqc2 : Cert.crossQI ic2 with
  | none => rw [hqa, hqb, hqc0, hqc1, hqc2] at h; exact absurd h hne.symm
  | some qc2 =>
  cases hqc3 : Cert.crossQI ic3 with
  | none => rw [hqa, hqb, hqc0, hqc1, hqc2, hqc3] at h; exact absurd h hne.symm
  | some qc3 =>
    rw [hqa, hqb, hqc0, hqc1, hqc2, hqc3] at h
    exact ⟨qa, qb, qc0, qc1, qc2, qc3, rfl, rfl, rfl, rfl, rfl, rfl, h⟩

private theorem chkShep_sound {b : Cert.BoxI} {mode ia ib ic0 ic1 ic2 ic3 : Nat}
    (hok : Cert.chkShep b mode ia ib ic0 ic1 ic2 ic3 = true) :
    BoxValid (E := E) b := by
  intro u hadm ho1 ho12 hm
  unfold Cert.chkShep at hok
  obtain ⟨qa, qb, qc0, qc1, qc2, qc3, hqa, hqb, hqc0, hqc1, hqc2, hqc3, hok⟩ :=
    match_quad6 (by decide : (true : Bool) ≠ false) ia ib ic0 ic1 ic2 ic3 _ hok
  split at hok; · cases hok
  rename_i sp hsp
  simp only [bindInt_eq] at hok
  unfold Cert.shepPre at hsp
  simp only [bindIval_eq, bindInt_eq] at hsp
  split_ifs at hsp with g1 g2 g3
  injection hsp with hsp_eq; subst hsp_eq
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, iblt_false_iff] at g1 g2 g3
  rcases hm with ⟨ha, hcd, hr, h_o1, h_o2, ht⟩
  have hrb := admissiblePair_root_bounds hadm ho1 ho12
  obtain ⟨hs0, h02_1, _, hs1, h13_1, _, hs2, h03_1, _, hs3, h12_1, _⟩ :=
    cross_slos_le hadm ho1 ho12 ⟨ha, hcd, hr, h_o1, h_o2, ht⟩
  have endpoint_bound {q : Cert.QuadI} {r : ℝ}
      (table : valI q.rmin ≤ r → r ≤ 1 → 0 ≤ (q.c2 : ℝ) ∧ arccos r ≤ quadEval q r)
      (s_lo : Int) (hr_min : q.rmin ≤ s_lo)
      (hsl : 0 ≤ (Cert.ivQslope q (Cert.ivConst s_lo)).lo)
      (hlo : valI s_lo ≤ r) (hhi : r ≤ 1) :
      arccos r ≤ valI (Cert.ivQeval q (Cert.ivConst s_lo)).hi := by
    obtain ⟨hc2, harc⟩ := table ((valI_mono hr_min).trans hlo) hhi
    have hsl_r : 0 ≤ quadSlope q (valI s_lo) :=
      (valI_nonneg hsl).trans (memI_qslope q (memI_const s_lo)).1
    exact (harc.trans (quadEval_anti_on hc2 hsl_r hlo)).trans
      (memI_qeval q (memI_const s_lo)).2
  rcases g3 with ⟨⟨⟨⟨⟨⟨⟨gc0_r, gc0_s⟩, gc1_r⟩, gc1_s⟩, gc2_r⟩, gc2_s⟩, gc3_r⟩, gc3_s⟩
  have hva := endpoint_bound (arccos_le_starQI hqa) b.a0 g1.1 g2.1 ha.1 hrb.2.1
  have hvb := endpoint_bound (arccos_le_starQI hqb) b.b0 g1.2 g2.2 hcd.1 hrb.2.2.2.1
  have hvc0 := endpoint_bound (arccos_le_crossQI hqc0) _ gc0_r gc0_s hs0 h02_1
  have hvc1 := endpoint_bound (arccos_le_crossQI hqc1) _ gc1_r gc1_s hs1 h13_1
  have hvc2 := endpoint_bound (arccos_le_crossQI hqc2) _ gc2_r gc2_s hs2 h03_1
  have hvc3 := endpoint_bound (arccos_le_crossQI hqc3) _ gc3_r gc3_s hs3 h12_1
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11⟩ :=
    pairCost_zero_le_shep_mode hadm.1 hva hvb hvc0 hvc1 hvc2 hvc3
  have finish_lhs (lhs : Int) (hpc : pairCost u 0 ≤ valI lhs / (4 * π))
      (htgt : Cert.ible (Cert.ivDivPos (Cert.ivConst lhs) Cert.ivFourPi).hi Cert.targetI = true) :
      pairCost u 0 ≤ 27735 / 100000 :=
    (hpc.trans (by memI_auto : MemI (valI lhs / (4 * π)) _).2).trans
      ((valI_mono ((ible_iff _ _).mp htgt)).trans_eq valI_targetI)
  match mode with
  | 0 =>
    dsimp only at hok
    split_ifs at hok with hm0
    simp only [bindIval_eq] at hok
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, iblt_false_iff] at hm0
    obtain ⟨hm0_0, hm0_1, hm0_2, hm0_3⟩ := imin4_le _ _ _ _
    have aq0 := arccos_le_crossQI hqc0 ((valI_mono (hm0.1.1.trans hm0_0)).trans hs0) h02_1
    have aq1 := (arccos_le_crossQI hqc0 ((valI_mono (hm0.1.1.trans hm0_1)).trans hs1) h13_1).2
    have aq2 := (arccos_le_crossQI hqc0 ((valI_mono (hm0.1.1.trans hm0_2)).trans hs2) h03_1).2
    have aq3 := (arccos_le_crossQI hqc0 ((valI_mono (hm0.1.1.trans hm0_3)).trans hs3) h12_1).2
    have hhad := pairCost_zero_le_hadamard hadm.1 hva hvb qc0 aq0.2 aq1 aq2 aq3
    have hsl_r0 : 0 ≤ quadSlope qc0 (valI b.r0) :=
      (valI_nonneg hm0.2).trans (memI_qslope qc0 (memI_const b.r0)).1
    have hqe_le := quadEval_anti_on aq0.1 hsl_r0 hr.1
    refine finish_lhs _ (hhad.trans (div_le_div_of_nonneg_right ?_
      (by have := pi_pos; positivity))) hok
    simp only [valI_add, valI_int_mul]
    have h4_le : 4 * (quadEval qc0 (pairRb u) -
        valI qc0.c2 * ((pairO1 u ^ 2 + pairO2 u ^ 2) + pairTau u ^ 2)) ≤
        4 * (quadEval qc0 (valI b.r0) -
          valI qc0.c2 * ((pairO1 u ^ 2 + pairO2 u ^ 2) + pairTau u ^ 2)) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_right hqe_le _) (by norm_num)
    exact add_le_add le_rfl (h4_le.trans (by memI_auto : MemI _ _).2)
  | 1 => exact finish_lhs _ (m1.trans_eq (by unfold valI; push_cast; ring)) hok
  | 2 => exact finish_lhs _ (m2.trans_eq (by unfold valI; push_cast; ring)) hok
  | 3 => exact finish_lhs _ (m3.trans_eq (by unfold valI; push_cast; ring)) hok
  | 4 => exact finish_lhs _ (m4.trans_eq (by unfold valI; push_cast; ring)) hok
  | 5 => exact finish_lhs _ (m5.trans_eq (by unfold valI; push_cast; ring)) hok
  | 6 => exact finish_lhs _ (m6.trans_eq (by unfold valI; push_cast; ring)) hok
  | 7 => exact finish_lhs _ (m7.trans_eq (by unfold valI; push_cast; ring)) hok
  | 8 => exact finish_lhs _ (m8.trans_eq (by unfold valI; push_cast; ring)) hok
  | 9 => exact finish_lhs _ (m9.trans_eq (by unfold valI; push_cast; ring)) hok
  | 10 => exact finish_lhs _ (m10.trans_eq (by unfold valI; push_cast; ring)) hok
  | 11 => exact finish_lhs _ (m11.trans_eq (by unfold valI; push_cast; ring)) hok
  | n + 12 => cases hok

/-! ### Part 3: Soundness of `chkPlanar` stages -/

private theorem checkCexOk_sound {bound : Cert.ExpectationBound} {absK01 kk : Cert.Ival}
    {K00 K11 K01 : ℝ}
    (hcex_nn : 0 ≤ valI bound.upper)
    (habs : MemI |K01| absK01) (hkk : MemI (K00 * K11) kk)
    (hok : Cert.checkCexOk bound absK01 kk = true) :
    ∀ w_u w_v : E, ‖w_u‖ ^ 2 = K00 → ‖w_v‖ ^ 2 = K11 → ⟪w_u, w_v⟫ = K01 →
      ∫ x, |⟪w_u, x⟫| * |⟪w_v, x⟫| ∂stdGaussian E ≤
        valI bound.upper * √(‖w_u‖ ^ 2 * ‖w_v‖ ^ 2) := by
  intro w_u w_v hwu hwv hwuv
  cases bound with
  | unit =>
    simpa only [Cert.ExpectationBound.upper, valI_certScale, one_mul] using
      integral_abs_mul_abs_le_sqrt_prod w_u w_v
  | determinant hi =>
    dsimp only [Cert.ExpectationBound.upper] at hcex_nn ⊢
    unfold Cert.checkCexOk at hok
    simp only [bindIval_eq] at hok
    split_ifs at hok with hdet_le
    rw [Bool.not_eq_true, ible_false_iff] at hdet_le
    rw [ible_iff] at hok
    have hsq_k01 : K01 ^ 2 ≤ valI (Cert.ivSq absK01).hi :=
      sq_abs K01 ▸ (memI_sq habs).2
    have hB_nn : 0 ≤ valI (Cert.ivSq absK01).hi := (sq_nonneg K01).trans hsq_k01
    set A := valI kk.lo
    set B := valI (Cert.ivSq absK01).hi
    have hdet_m := memI_sub (memI_const kk.lo) (memI_const (Cert.ivSq absK01).hi)
    have hAB_pos : 0 < A - B := lt_of_lt_of_le (valI_pos hdet_le) hdet_m.1
    have hdet_K : 0 < K00 * K11 - K01 ^ 2 := by linarith [hkk.1]
    have hdet_real : 0 < ‖w_u‖ ^ 2 * ‖w_v‖ ^ 2 - ⟪w_u, w_v⟫ ^ 2 := by rwa [hwu, hwv, hwuv]
    have hA_pos : 0 < A := by linarith
    have hKK_pos : 0 < K00 * K11 := lt_of_lt_of_le hA_pos hkk.1
    have hlhs_m := memI_mul memI_twoOverPiSq (memI_const kk.lo)
    have hrhs_m := memI_mul (memI_sq (memI_const hi)) hdet_m
    have hineq_A : (2 / π) ^ 2 * A ≤ (valI hi) ^ 2 * (A - B) :=
      hlhs_m.2.trans ((valI_mono hok).trans hrhs_m.1)
    have hc_ge : (2 / π) ^ 2 ≤ (valI hi) ^ 2 := le_of_mul_le_mul_right
      (hineq_A.trans (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _))) hA_pos
    have hineq_KK : (2 / π) ^ 2 * (K00 * K11) ≤ (valI hi) ^ 2 * (K00 * K11 - K01 ^ 2) := by
      have hdiff := mul_le_mul_of_nonneg_right hc_ge (show 0 ≤ K00 * K11 - A by linarith [hkk.1])
      have hsub_le := mul_le_mul_of_nonneg_left (show K00 * K11 - B ≤ K00 * K11 - K01 ^ 2 by
        linarith) (sq_nonneg (valI hi))
      linarith
    refine (integral_abs_mul_abs_le_div_sqrt hdet_real).trans ?_
    rw [hwu, hwv, hwuv, div_le_iff₀ (sqrt_pos.mpr hdet_K)]
    have hsq_le : (2 / π * (K00 * K11)) ^ 2 ≤
        (valI hi * √(K00 * K11) * √(K00 * K11 - K01 ^ 2)) ^ 2 := by
      calc (2 / π * (K00 * K11)) ^ 2
          = (2 / π) ^ 2 * (K00 * K11) * (K00 * K11) := by ring
        _ ≤ (valI hi) ^ 2 * (K00 * K11 - K01 ^ 2) * (K00 * K11) :=
            mul_le_mul_of_nonneg_right hineq_KK hKK_pos.le
        _ = (valI hi * √(K00 * K11) * √(K00 * K11 - K01 ^ 2)) ^ 2 := by
            rw [mul_pow, mul_pow, sq_sqrt hKK_pos.le, sq_sqrt hdet_K.le]; ring
    nlinarith [show 0 ≤ valI hi * √(K00 * K11) * √(K00 * K11 - K01 ^ 2) by positivity]
  | correlation hi rhoLo rhoHi =>
    dsimp only [Cert.ExpectationBound.upper] at hcex_nn ⊢
    unfold Cert.checkCexOk at hok
    dsimp only at hok
    split_ifs at hok with g1 g2
    simp only [Bool.and_eq_true, ible_iff] at hok
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, iblt_false_iff, ible_false_iff] at g1 g2
    rcases g1 with ⟨⟨⟨hr0_i, hr01_i⟩, hr1_i⟩, hkk_i⟩
    have hr0_nn : 0 ≤ valI rhoLo := valI_nonneg hr0_i
    have hr01 : valI rhoLo ≤ valI rhoHi := valI_mono hr01_i
    have hr1_le : valI rhoHi ≤ 1 := (valI_mono hr1_i).trans_eq valI_certScale
    have hKK_pos : 0 < ‖w_u‖ ^ 2 * ‖w_v‖ ^ 2 := by
      rw [hwu, hwv]; exact lt_of_lt_of_le (valI_pos hkk_i) hkk.1
    have hlo_r : (valI rhoLo) ^ 2 * (‖w_u‖ ^ 2 * ‖w_v‖ ^ 2) ≤ ⟪w_u, w_v⟫ ^ 2 := by
      rw [hwu, hwv, hwuv, ← sq_abs K01]
      exact (by memI_auto : MemI ((valI rhoLo) ^ 2 * (K00 * K11)) _).2.trans
        ((valI_mono g2.1).trans (memI_sq habs).1)
    have hhi_r : ⟪w_u, w_v⟫ ^ 2 ≤ (valI rhoHi) ^ 2 * (‖w_u‖ ^ 2 * ‖w_v‖ ^ 2) := by
      rw [hwu, hwv, hwuv, ← sq_abs K01]
      exact (memI_sq habs).2.trans
        ((valI_mono g2.2).trans (by memI_auto : MemI ((valI rhoHi) ^ 2 * (K00 * K11)) _).1)
    have hcub_le (ri : Int) (hri : (Cert.cubicCorrelation ri).hi ≤ hi) :
        hCub (valI ri) ≤ valI hi := by
      have hm : MemI (valI ri + 8 / (3 * π) * ((1 - valI ri) *
          (1 - valI ri + (valI ri) ^ 2 / 2))) (Cert.cubicCorrelation ri) := by
        unfold Cert.cubicCorrelation; simp only [bindIval_eq]; memI_auto [three_pi_lo_pos]
      exact (show hCub (valI ri) = valI ri + 8 / (3 * π) * ((1 - valI ri) *
          (1 - valI ri + (valI ri) ^ 2 / 2)) by unfold hCub; ring).trans_le
        (hm.2.trans (valI_mono hri))
    refine (integral_abs_mul_abs_le_cubic_corr hr0_nn hr01 hr1_le hKK_pos hlo_r hhi_r).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (max_le (hcub_le rhoLo hok.1) (hcub_le rhoHi hok.2))
      (sqrt_nonneg _)

private theorem starQI_rmin_nonneg {ia : Nat} {q : Cert.QuadI} (hq : Cert.starQI ia = some q) :
    0 ≤ q.rmin := by
  match ia with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => injection hq with hq'; subst hq'; decide
  | n + 7 => cases hq

private structure PlanarS1Valid (u : Fin 4 → E) (b : Cert.BoxI) (st : Cert.PlanarStep)
    (s1 : Cert.PlanarS1) : Prop where
  ho10 : 0 ≤ b.o10
  ho20 : 0 ≤ b.o20
  ha0 : 0 ≤ b.a0
  hb0 : 0 ≤ b.b0
  hlam : 0 ≤ valI st.lam
  hlamM : 0 ≤ valI st.lamM
  hrxy : 0 < valI st.rxy
  hrxy_i : 0 < st.rxy
  hslo : 0 < valI st.slo
  hslo_i : 0 < st.slo
  hshi : 0 < valI st.shi
  hsm : 0 < valI st.sm
  hcex : 0 ≤ valI st.expectation.upper
  hrb_pos : 0 < pairRb u
  hvxy : pairVx u * pairVy u ≤ 2 * pairRb u ^ 2
  hdIv_pos : 0 < s1.dIv.lo
  hD_pos : 0 < pairD u
  hvx_m : MemI (pairVx u) s1.vx
  hvy_m : MemI (pairVy u) s1.vy
  hd_m : MemI (pairD u) s1.dIv
  hslo_sq : (valI st.slo) ^ 2 ≤ valI s1.dIv.lo
  hslo_sD : valI st.slo ≤ √(pairD u)
  hshi_sD : √(pairD u) ≤ valI st.shi
  h35 : 3 * pairD u ≤ 5 * (valI st.sm) ^ 2
  hqa : 0 ≤ (s1.qa.c2 : ℝ) ∧ arccos ⟪u 0, u 1⟫ ≤ quadEval s1.qa (pairSab u)
  hqb : 0 ≤ (s1.qb.c2 : ℝ) ∧ arccos ⟪u 2, u 3⟫ ≤ quadEval s1.qb (pairScd u)
  hqc0 : 0 ≤ (s1.qc0.c2 : ℝ) ∧ arccos ⟪u 0, u 2⟫ ≤ quadEval s1.qc0 ⟪u 0, u 2⟫
  hqc1 : 0 ≤ (s1.qc1.c2 : ℝ) ∧ arccos ⟪u 1, u 3⟫ ≤ quadEval s1.qc1 ⟪u 1, u 3⟫
  hqc2 : 0 ≤ (s1.qc2.c2 : ℝ) ∧ arccos ⟪u 0, u 3⟫ ≤ quadEval s1.qc2 ⟪u 0, u 3⟫
  hqc3 : 0 ≤ (s1.qc3.c2 : ℝ) ∧ arccos ⟪u 1, u 2⟫ ≤ quadEval s1.qc3 ⟪u 1, u 2⟫
  hk00_m : MemI (pairK00 u) s1.k00
  hk11_m : MemI (pairK11 u) s1.k11
  hk01_m : MemI |pairK01 u| s1.absK01
  hkk_m : MemI (pairK00 u * pairK11 u) s1.kk
  hcorr : ∀ w_u w_v : E,
    ‖w_u‖ ^ 2 = pairK00 u → ‖w_v‖ ^ 2 = pairK11 u → ⟪w_u, w_v⟫ = pairK01 u →
    ∫ x, |⟪w_u, x⟫| * |⟪w_v, x⟫| ∂stdGaussian E ≤
      valI st.expectation.upper * √(‖w_u‖ ^ 2 * ‖w_v‖ ^ 2)

private theorem planarStage1_sound {b : Cert.BoxI} {st : Cert.PlanarStep} {s1 : Cert.PlanarS1}
    (hs1 : Cert.planarStage1 b st = some s1)
    {u : Fin 4 → E} (hadm : IsAdmissiblePair u)
    (ho1 : 0 ≤ pairO1 u) (ho12 : pairO1 u ≤ pairO2 u) (hm : MemBox u b) :
    PlanarS1Valid u b st s1 := by
  unfold Cert.planarStage1 at hs1
  split at hs1; · cases hs1
  rename_i s1a hs1a
  simp only [bindIval_eq] at hs1
  split_ifs at hs1 with hcex_ok
  injection hs1 with hs1_eq; subst hs1_eq
  unfold Cert.planarStage1a at hs1a
  split_ifs at hs1a with g1 g2
  obtain ⟨qa, qb, qc0, qc1, qc2, qc3, hqa, hqb, hqc0, hqc1, hqc2, hqc3, hs1a⟩ :=
    match_quad6 (Option.some_ne_none s1a) st.ia st.ib st.ic0 st.ic1 st.ic2 st.ic3 _ hs1a
  simp only [bindInt_eq, bindIval_eq] at hs1a
  split_ifs at hs1a with g3 g4 g5
  injection hs1a with hs1a_eq; subst hs1a_eq
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, iblt_false_iff,
    ible_false_iff] at g1 g2 g3 g4 g5
  rcases g1 with ⟨⟨⟨⟨⟨ho10, ho20⟩, _⟩, _⟩, _⟩, _⟩
  rcases g2 with ⟨⟨⟨⟨⟨⟨hlam_i, hlamM_i⟩, hrxy_i⟩, hslo_i⟩, hshi_i⟩, hsm_i⟩, hcex_i⟩
  rcases g3 with ⟨⟨⟨⟨⟨ga, gb⟩, gc0⟩, gc1⟩, gc2⟩, gc3⟩
  rcases g5 with ⟨⟨⟨hd_i, hslo_sq_i⟩, hshi_sq_i⟩, h35_i⟩
  rcases hm with ⟨ha, hcd, hr, h_o1, h_o2, ht⟩
  have hrb := admissiblePair_root_bounds hadm ho1 ho12
  obtain ⟨hc0, hc0_le, _, hc1, hc1_le, _, hc2, hc2_le, _, hc3, hc3_le, _⟩ :=
    cross_slos_le hadm ho1 ho12 ⟨ha, hcd, hr, h_o1, h_o2, ht⟩
  have hvx_m := memI_div_ofNat 2 (memI_add memI_one ha)
  have hvy_m := memI_div_ofNat 2 (memI_add memI_one hcd)
  have hd_m := memI_sub (memI_mul hvx_m hvy_m) (memI_sq hr)
  have hD_pos := lt_of_lt_of_le (valI_pos hd_i) hd_m.1
  have hvxy : pairVx u * pairVy u ≤ 2 * pairRb u ^ 2 :=
    (memI_mul hvx_m hvy_m).2.trans ((valI_mono g4).trans (memI_ofNat_mul 2 (memI_sq hr)).1)
  have hslo_pos := valI_pos hslo_i
  have hshi_pos := valI_pos hshi_i
  have hslo_sq : (valI st.slo) ^ 2 ≤ valI _ :=
    (memI_sq (memI_const st.slo)).2.trans (valI_mono hslo_sq_i)
  have hslo_sD : valI st.slo ≤ √(pairD u) := by
    simpa only [sqrt_sq hslo_pos.le] using sqrt_le_sqrt (hslo_sq.trans hd_m.1)
  have hshi_sD : √(pairD u) ≤ valI st.shi :=
    sqrt_le_iff.mpr ⟨hshi_pos.le,
      hd_m.2.trans ((valI_mono hshi_sq_i).trans (memI_sq (memI_const st.shi)).1)⟩
  have h35 : 3 * pairD u ≤ 5 * (valI st.sm) ^ 2 :=
    (memI_ofNat_mul 3 hd_m).2.trans
      ((valI_mono h35_i).trans (memI_ofNat_mul 5 (memI_sq (memI_const st.sm))).1)
  obtain ⟨hK00_nn, hK11_nn, _⟩ := pair_k00_k11_k01_psd hadm hD_pos
  have hk00_m := memI_ivMax_zero_of_nonneg hK00_nn
    (memI_sub (memI_div_ofNat 2 (memI_sub memI_one ha))
      (memI_divPos (memI_mul (memI_sq h_o1) hvx_m) hd_m hd_i))
  have hk11_m := memI_ivMax_zero_of_nonneg hK11_nn
    (memI_sub (memI_div_ofNat 2 (memI_sub memI_one hcd))
      (memI_divPos (memI_mul (memI_sq h_o2) hvy_m) hd_m hd_i))
  have hk01_m := memI_abs (memI_add ht
    (memI_divPos (memI_mul (memI_mul h_o1 h_o2) hr) hd_m hd_i))
  have hkk_m := memI_mul hk00_m hk11_m
  have hcex_nn : 0 ≤ valI st.expectation.upper := valI_nonneg hcex_i
  refine ⟨ho10, ho20, (starQI_rmin_nonneg hqa).trans ga, (starQI_rmin_nonneg hqb).trans gb,
    valI_nonneg hlam_i, valI_nonneg hlamM_i, valI_pos hrxy_i, hrxy_i,
    hslo_pos, hslo_i, hshi_pos, valI_pos hsm_i, hcex_nn, by linarith [hrb.2.2.2.2.1],
    hvxy, hd_i, hD_pos, hvx_m, hvy_m, hd_m, hslo_sq, hslo_sD, hshi_sD, h35,
    arccos_le_starQI hqa ((valI_mono ga).trans ha.1) hrb.2.1,
    arccos_le_starQI hqb ((valI_mono gb).trans hcd.1) hrb.2.2.2.1,
    arccos_le_crossQI hqc0 ((valI_mono gc0).trans hc0) hc0_le,
    arccos_le_crossQI hqc1 ((valI_mono gc1).trans hc1) hc1_le,
    arccos_le_crossQI hqc2 ((valI_mono gc2).trans hc2) hc2_le,
    arccos_le_crossQI hqc3 ((valI_mono gc3).trans hc3) hc3_le,
    hk00_m, hk11_m, hk01_m, hkk_m, checkCexOk_sound hcex_nn hk01_m hkk_m hcex_ok⟩

private noncomputable def cuReal (v D detM omxa omxb opxa opxb : ℝ) : ℝ :=
  v / 2 * max
    (1 / (opxb * omxa ^ 2) + 1 / (omxb * opxa ^ 2) + omxb / detM ^ 2 + 1 / opxa)
    (1 / (omxb * opxa ^ 2) + 1 / (opxb * omxa ^ 2) + 1 / opxb + 1 / (omxa * detM)) / D

private theorem cuReal_mul_eq_pairCxMax {oVal v D xa xb detM : ℝ}
    (ho : 0 ≤ oVal) (hv : 0 ≤ v) (hD : 0 < D) :
    pairCxMax (oVal / D) v xa xb detM =
      cuReal v D detM (1 - xa) (1 - xb) (1 + xa) (1 + xb) * oVal := by
  unfold pairCxMax pairCxp pairCxm cuReal
  rw [mul_comm ((1 + xa) ^ 2), mul_comm ((1 - xa) ^ 2)]
  set wp := 1 / ((1 + xb) * (1 - xa) ^ 2) + 1 / ((1 - xb) * (1 + xa) ^ 2) +
    (1 - xb) / detM ^ 2 + 1 / (1 + xa)
  set wm := 1 / ((1 - xb) * (1 + xa) ^ 2) + 1 / ((1 + xb) * (1 - xa) ^ 2) +
    1 / (1 + xb) + 1 / ((1 - xa) * detM)
  rw [show oVal / D * v / 2 * wp = oVal * v / (2 * D) * wp by ring,
    show oVal / D * v / 2 * wm = oVal * v / (2 * D) * wm by ring,
    ← mul_max_of_nonneg wp wm (by positivity)]
  ring

private theorem calcCuOpt_sound {v D detM omxa omxb opxa opxb : ℝ}
    {vIv dIv detMIv omxaIv omxbIv opxaIv opxbIv cuIv : Cert.Ival}
    (hv : MemI v vIv) (hd : MemI D dIv) (hd_pos : 0 < dIv.lo)
    (hdet : MemI detM detMIv)
    (homxa : MemI omxa omxaIv) (homxb : MemI omxb omxbIv)
    (hopxa : MemI opxa opxaIv) (hopxb : MemI opxb opxbIv)
    (hopt : Cert.calcCuOpt vIv dIv detMIv omxaIv omxbIv opxaIv opxbIv = some cuIv) :
    MemI (cuReal v D detM omxa omxb opxa opxb) cuIv := by
  unfold Cert.calcCuOpt at hopt
  split at hopt; · cases hopt
  rename_i cd hcd
  simp only [bindIval_eq, Option.some.injEq] at hopt
  subst hopt
  unfold Cert.calcCuDenoms at hcd
  split_ifs at hcd with g1
  simp only [bindIval_eq] at hcd
  split_ifs at hcd with g2
  injection hcd with hcd_eq; subst hcd_eq
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, ible_false_iff] at g1 g2
  rcases g1 with ⟨hopxa_p, hopxb_p⟩
  rcases g2 with ⟨⟨⟨hd1_p, hd2_p⟩, hd3_p⟩, hd4_p⟩
  unfold cuReal
  rw [add_assoc (1 / _ + 1 / _), add_assoc (1 / _ + 1 / _)]
  memI_auto

private structure PlanarS2Valid (u : Fin 4 → E) (s2 : Cert.PlanarS2) : Prop where
  hx1_lt : pairX1 u < 1
  hx2_lt : pairX2 u < 1
  hdetM_pos : 0 < pairDetM u
  hcxU_hi_nn : 0 ≤ valI s2.cxU.hi
  hceU_hi_nn : 0 ≤ valI s2.ceU.hi
  hcx_le : pairCxMax (pairU2 u) (pairVy u) (pairX1 u) (pairX2 u) (pairDetM u) ≤
    valI s2.cxU.hi * pairO2 u
  hce_le : pairCxMax (pairU1 u) (pairVx u) (pairX2 u) (pairX1 u) (pairDetM u) ≤
    valI s2.ceU.hi * pairO1 u
  hcxU_m : MemI (cuReal (pairVy u) (pairD u) (pairDetM u)
    (1 - pairX1 u) (1 - pairX2 u) (1 + pairX1 u) (1 + pairX2 u)) s2.cxU
  hceU_m : MemI (cuReal (pairVx u) (pairD u) (pairDetM u)
    (1 - pairX2 u) (1 - pairX1 u) (1 + pairX2 u) (1 + pairX1 u)) s2.ceU
  hu1_m : MemI (pairU1 u) s2.u1
  hu2_m : MemI (pairU2 u) s2.u2
  hx1_m : MemI (pairX1 u) s2.x1
  hx2_m : MemI (pairX2 u) s2.x2
  hp_m : MemI (pairP u) s2.pIv
  homx1_m : MemI (1 - pairX1 u) s2.omx1
  homx2_m : MemI (1 - pairX2 u) s2.omx2
  hdetM_m : MemI (pairDetM u) s2.detM
  homx1sq_m : MemI (1 - pairX1 u ^ 2) s2.omx1sq
  hdenX12_m : MemI ((1 - pairX1 u ^ 2) * (1 - pairX2 u ^ 2)) s2.denX12
  hdenX12_pos : 0 < s2.denX12.lo
  hdenO12_m : MemI (((1 - pairX1 u) * (1 - pairX2 u)) * pairDetM u) s2.denO12
  hdenO12_pos : 0 < s2.denO12.lo
  hcAB_m : MemI (pairCAB (pairX1 u) (pairX2 u) (pairP u) (pairDetM u)) s2.cAB

omit [BorelSpace E] in
private theorem planarStage2_sound {b : Cert.BoxI} {st : Cert.PlanarStep} {s1 : Cert.PlanarS1}
    {s2 : Cert.PlanarS2} (hs2 : Cert.planarStage2 b s1 = some s2)
    {u : Fin 4 → E} (hadm : IsAdmissiblePair u)
    (ho1 : 0 ≤ pairO1 u) (ho12 : pairO1 u ≤ pairO2 u) (hm : MemBox u b)
    (hv1 : PlanarS1Valid u b st s1) :
    PlanarS2Valid u s2 := by
  unfold Cert.planarStage2 at hs2
  split at hs2; · cases hs2
  rename_i s2a hs2a
  split at hs2; swap; · cases hs2
  rename_i cxU ceU hcx hce
  simp only [bindIval_eq] at hs2
  split_ifs at hs2 with g_den
  injection hs2 with hs2_eq; subst hs2_eq
  unfold Cert.planarStage2a at hs2a
  simp only [bindIval_eq] at hs2a
  split_ifs at hs2a with gx hdet_le
  injection hs2a with hs2a_eq; subst hs2a_eq
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, ible_false_iff] at gx g_den
  rw [Bool.not_eq_true, ible_false_iff] at hdet_le
  rcases hm with ⟨_, _, hr, h_o1, h_o2, _⟩
  have hrb := admissiblePair_root_bounds hadm ho1 ho12
  have hu1_m := memI_divPos h_o1 hv1.hd_m hv1.hdIv_pos
  have hu2_m := memI_divPos h_o2 hv1.hd_m hv1.hdIv_pos
  have hx1_m := memI_mul hu1_m hr
  have hx2_m := memI_mul hu2_m hr
  have hx1_lt : pairX1 u < 1 := lt_of_le_of_lt hx1_m.2 ((valI_lt gx.1).trans_eq valI_certScale)
  have hx2_lt : pairX2 u < 1 := lt_of_le_of_lt hx2_m.2 ((valI_lt gx.2).trans_eq valI_certScale)
  have hp_m := memI_mul (memI_mul hu1_m hu2_m) (memI_mul hv1.hvx_m hv1.hvy_m)
  simp only [← mul_assoc] at hp_m
  have homx1_m := memI_sub memI_one hx1_m
  have homx2_m := memI_sub memI_one hx2_m
  have hopx1_m := memI_add memI_one hx1_m
  have hopx2_m := memI_add memI_one hx2_m
  have hdetM_m := memI_sub (memI_mul homx1_m homx2_m) hp_m
  have hdetM_pos := lt_of_lt_of_le (valI_pos hdet_le) hdetM_m.1
  have hcxU_m := calcCuOpt_sound hv1.hvy_m hv1.hd_m hv1.hdIv_pos hdetM_m
    homx1_m homx2_m hopx1_m hopx2_m hcx
  have hceU_m := calcCuOpt_sound hv1.hvx_m hv1.hd_m hv1.hdIv_pos hdetM_m
    homx2_m homx1_m hopx2_m hopx1_m hce
  have ho2_nn : 0 ≤ pairO2 u := ho1.trans ho12
  have hvx_nn : 0 ≤ pairVx u := by dsimp only [pairVx]; linarith [hrb.1]
  have hvy_nn : 0 ≤ pairVy u := by dsimp only [pairVy]; linarith [hrb.2.2.1]
  have hx1_nn : 0 ≤ pairX1 u := mul_nonneg (div_nonneg ho1 hv1.hD_pos.le) hv1.hrb_pos.le
  have hx2_nn : 0 ≤ pairX2 u := mul_nonneg (div_nonneg ho2_nn hv1.hD_pos.le) hv1.hrb_pos.le
  have hcu_nn {v D detM xa xb : ℝ} (hv_n : 0 ≤ v) (hD_p : 0 < D) (hdM : 0 < detM)
      (ha0 : 0 ≤ xa) (ha1 : xa < 1) (hb0 : 0 ≤ xb) (hb1 : xb < 1) :
      0 ≤ cuReal v D detM (1 - xa) (1 - xb) (1 + xa) (1 + xb) := by
    unfold cuReal
    have : 0 < 1 - xa := by linarith
    have : 0 < 1 - xb := by linarith
    exact div_nonneg (mul_nonneg (by positivity)
      (le_trans (by positivity) (le_max_left _ _))) hD_p.le
  refine ⟨hx1_lt, hx2_lt, hdetM_pos,
    (hcu_nn hvy_nn hv1.hD_pos hdetM_pos hx1_nn hx1_lt hx2_nn hx2_lt).trans hcxU_m.2,
    (hcu_nn hvx_nn hv1.hD_pos hdetM_pos hx2_nn hx2_lt hx1_nn hx1_lt).trans hceU_m.2,
    ?_, ?_, hcxU_m, hceU_m, hu1_m, hu2_m, hx1_m, hx2_m, hp_m, homx1_m, homx2_m, hdetM_m,
    by memI_auto, by memI_auto, g_den.1, by memI_auto, g_den.2,
    by unfold pairCAB; memI_auto [g_den.1, g_den.2]⟩
  · rw [cuReal_mul_eq_pairCxMax ho2_nn hvy_nn hv1.hD_pos]
    exact mul_le_mul_of_nonneg_right hcxU_m.2 ho2_nn
  · rw [cuReal_mul_eq_pairCxMax ho1 hvx_nn hv1.hD_pos]
    exact mul_le_mul_of_nonneg_right hceU_m.2 ho1

private theorem ivSq_lo_nonneg (a : Cert.Ival) : 0 ≤ (Cert.ivSq a).lo := by
  cases a with | mk alo ahi =>
  cases alo <;> cases ahi <;> simp only [Cert.ivSq, Cert.ivSqNeg]
  · exact Int.natCast_nonneg _
  · exact le_rfl
  · cases Nat.ble _ _ <;> exact Int.natCast_nonneg _
  · exact Int.natCast_nonneg _

private noncomputable def boxMid (lo hi : Int) : ℝ := valI (lo + hi) / 2

private noncomputable abbrev boxMidD (b : Cert.BoxI) : ℝ :=
  (1 + boxMid b.a0 b.a1) / 2 * ((1 + boxMid b.b0 b.b1) / 2) - (boxMid b.r0 b.r1) ^ 2

private theorem boxMid_mem_and_rad {lo hi : Int} {x : ℝ} (h : MemI x ⟨lo, hi⟩) :
    MemI (boxMid lo hi) (Cert.ivDivInt (Cert.ivConst (lo + hi)) 2) ∧
    |x - boxMid lo hi| ≤ valI (Cert.cdiv (hi - lo) 2) ∧
    0 ≤ Cert.cdiv (hi - lo) 2 := by
  have hm : MemI (boxMid lo hi) (Cert.ivDivInt (Cert.ivConst (lo + hi)) 2) := by
    unfold boxMid; memI_auto
  have habs : |x - boxMid lo hi| ≤ valI (hi - lo) / (2 : Int) := by
    rw [abs_le]; unfold MemI valI at h; unfold boxMid valI
    constructor <;> cast_linarith [h.1, h.2]
  have hrad := habs.trans (valI_le_cdiv (hi - lo) 2 (by norm_num))
  refine ⟨hm, hrad, valI_strictMono.le_iff_le.mp ?_⟩
  rw [valI_zero]
  exact (abs_nonneg _).trans hrad

private structure PlanarS3Valid (u : Fin 4 → E) (b : Cert.BoxI) (s3 : Cert.PlanarS3) : Prop where
  haM : MemI (boxMid b.a0 b.a1) s3.aM
  hbM : MemI (boxMid b.b0 b.b1) s3.bM
  hrM : MemI (boxMid b.r0 b.r1) s3.rM
  ho1M : MemI (boxMid b.o10 b.o11) s3.o1M
  ho2M : MemI (boxMid b.o20 b.o21) s3.o2M
  htM : MemI (boxMid b.t0 b.t1) s3.tM
  hda : |pairSab u - boxMid b.a0 b.a1| ≤ valI s3.daHi ∧ 0 ≤ s3.daHi
  hdb : |pairScd u - boxMid b.b0 b.b1| ≤ valI s3.dbHi ∧ 0 ≤ s3.dbHi
  hdr : |pairRb u - boxMid b.r0 b.r1| ≤ valI s3.drHi ∧ 0 ≤ s3.drHi
  hdo1 : |pairO1 u - boxMid b.o10 b.o11| ≤ valI s3.do1Hi ∧ 0 ≤ s3.do1Hi
  hdo2 : |pairO2 u - boxMid b.o20 b.o21| ≤ valI s3.do2Hi ∧ 0 ≤ s3.do2Hi
  hdt : |pairTau u - boxMid b.t0 b.t1| ≤ valI s3.dtHi ∧ 0 ≤ s3.dtHi
  hvxM : MemI ((1 + boxMid b.a0 b.a1) / 2) s3.vxM
  hvyM : MemI ((1 + boxMid b.b0 b.b1) / 2) s3.vyM
  hdM : MemI (boxMidD b) s3.dM
  hsec : ∃ cInv_r invM_r gM_r gSl_r : ℝ,
    0 ≤ cInv_r ∧ MemI cInv_r s3.cInv ∧ MemI invM_r s3.invM ∧
    0 ≤ gM_r ∧ MemI gM_r s3.gM ∧ MemI gSl_r s3.gSl ∧
    1 / √(pairD u) ≤ invM_r - cInv_r * (pairD u - boxMidD b) ∧
    |cInv_r * (pairD u - boxMidD b)| ≤ valI s3.dLMax ∧
    gM_r - gSl_r * (pairD u - boxMidD b) ≤ 1 / (pairD u * √(pairD u)) ∧
    |1 / (pairD u * √(pairD u)) - gM_r| ≤ valI s3.gVarMax

omit [BorelSpace E] in
private theorem planarStage3_sound {b : Cert.BoxI} {st : Cert.PlanarStep} {s1 : Cert.PlanarS1}
    {s3 : Cert.PlanarS3} (hs3 : Cert.planarStage3 b st s1 = some s3)
    {u : Fin 4 → E} (hm : MemBox u b) (hv1 : PlanarS1Valid u b st s1) :
    PlanarS3Valid u b s3 := by
  unfold Cert.planarStage3 at hs3
  split at hs3; · cases hs3
  rename_i pm hpm
  split at hs3; · cases hs3
  rename_i sb hsb
  simp only [bindIval_eq, bindInt_eq] at hs3
  split_ifs at hs3 with gsm5 hgM_neg hsR3
  rcases s3 with ⟨aM, bM, rM, o1M, o2M, tM, daHi, dbHi, drHi, do1Hi, do2Hi, dtHi,
    vxM, vyM, dM, cInv, invM, dLMax, gM, gSl, gVarMax⟩
  simp only [Option.some.injEq, Cert.PlanarS3.mk.injEq] at hs3
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, hgM_eq, hgSl_eq, hgVar_eq⟩ := hs3
  unfold Cert.planarMid Cert.planarMidCoords at hpm
  simp only [bindIval_eq, bindInt_eq, Option.some.injEq] at hpm; subst hpm
  rcases sb with ⟨vxM, vyM, dM, cInv, invM, dLMax⟩
  unfold Cert.planarStage3b at hsb
  simp only [bindIval_eq, bindInt_eq, Option.some.injEq, Cert.PlanarS3b.mk.injEq] at hsb
  obtain ⟨hvxM_eq, hvyM_eq, hdM_eq, hcInv_eq, hinvM_eq, hdLMax_eq⟩ := hsb
  rw [Bool.not_eq_true, ible_false_iff] at gsm5 hsR3
  rw [Bool.not_eq_true, iblt_false_iff] at hgM_neg
  rcases hm with ⟨ha, hcd, hr, h_o1, h_o2, ht⟩
  obtain ⟨haM, hda, hda_nn⟩ := boxMid_mem_and_rad ha
  obtain ⟨hbM, hdb, hdb_nn⟩ := boxMid_mem_and_rad hcd
  obtain ⟨hrM, hdr, hdr_nn⟩ := boxMid_mem_and_rad hr
  obtain ⟨ho1M, hdo1, hdo1_nn⟩ := boxMid_mem_and_rad h_o1
  obtain ⟨ho2M, hdo2, hdo2_nn⟩ := boxMid_mem_and_rad h_o2
  obtain ⟨htM, hdt, hdt_nn⟩ := boxMid_mem_and_rad ht
  have hvxM : MemI ((1 + boxMid b.a0 b.a1) / 2) vxM := hvxM_eq ▸ by memI_auto
  have hvyM : MemI ((1 + boxMid b.b0 b.b1) / 2) vyM := hvyM_eq ▸ by memI_auto
  have hdM : MemI (boxMidD b) dM := hdM_eq ▸ by memI_auto
  have hden_sec_pos : 0 < valI st.slo * valI st.shi * (valI st.slo + valI st.shi) := by
    have := hv1.hslo; have := hv1.hshi; positivity
  set cInvI := Cert.imax 0 (Cert.ivDivPos (Cert.ivConst Cert.certScale)
    (Cert.ivMul (Cert.ivMul (Cert.ivConst st.slo) (Cert.ivConst st.shi))
      (Cert.ivAdd (Cert.ivConst st.slo) (Cert.ivConst st.shi)))).lo
  have hcInv_m : MemI (valI cInvI) cInv := hcInv_eq ▸ memI_const cInvI
  obtain ⟨hcInv_nn, hcInv_le⟩ :
      0 ≤ valI cInvI ∧ valI cInvI ≤ 1 / (valI st.slo * valI st.shi * (valI st.slo + valI st.shi)) :=
    valI_imax_zero_divPos_one_le hden_sec_pos (by memI_auto)
  set invM_r := 1 / valI st.slo - valI cInvI * (boxMidD b - valI s1.dIv.lo)
  have hinvM_m : MemI invM_r invM := hinvM_eq ▸ by memI_auto [hv1.hslo_i]
  have hsec_ineq : 1 / √(pairD u) ≤ invM_r - valI cInvI * (pairD u - boxMidD b) :=
    (inv_sqrt_le_secant hv1.hslo hv1.hslo_sq hv1.hd_m.1 hv1.hshi_sD hcInv_nn hcInv_le).trans_eq
      (by dsimp only [invM_r]; ring)
  have hdLMax_le : |valI cInvI * (pairD u - boxMidD b)| ≤ valI dLMax :=
    (by rw [abs_mul, abs_of_nonneg hcInv_nn] :
      |valI cInvI * (pairD u - boxMidD b)| = valI cInvI * |pairD u - boxMidD b|).trans_le
      (hdLMax_eq ▸ (by memI_auto [hv1.hd_m] : MemI (valI cInvI * |pairD u - boxMidD b|) _).2)
  -- Tangent `1 / (D * √D)`:
  set sm5Iv := Cert.ivMul (Cert.ivMul (Cert.ivSq (Cert.ivConst st.sm))
    (Cert.ivSq (Cert.ivConst st.sm))) (Cert.ivConst st.sm)
  have hsm5_m : MemI ((valI st.sm) ^ 5) sm5Iv :=
    (by ring : ((valI st.sm) ^ 2 * (valI st.sm) ^ 2) * valI st.sm = (valI st.sm) ^ 5) ▸ by memI_auto
  have h2sm5_pos : 0 < 2 * (valI st.sm) ^ 5 := by have := hv1.hsm; positivity
  set inv2sm5I := Cert.imax 0 (Cert.ivDivPos (Cert.ivConst Cert.certScale)
    (Cert.ivScaleInt 2 sm5Iv)).lo
  obtain ⟨hinv2_nn, hinv2_le⟩ :
      0 ≤ valI inv2sm5I ∧ valI inv2sm5I ≤ 1 / (2 * (valI st.sm) ^ 5) :=
    valI_imax_zero_divPos_one_le h2sm5_pos (by memI_auto)
  set gM_r := valI inv2sm5I * (5 * (valI st.sm) ^ 2 - 3 * boxMidD b)
  set gSl_r := 3 * valI inv2sm5I
  have hgM_m : MemI gM_r gM := hgM_eq ▸ by memI_auto
  have hgM_nn : 0 ≤ gM_r := (valI_nonneg (hgM_eq ▸ hgM_neg)).trans hgM_m.1
  have htan_ineq : gM_r - gSl_r * (pairD u - boxMidD b) ≤ 1 / (pairD u * √(pairD u)) := by
    refine le_trans (le_of_eq ?_)
      (inv_D_sqrt_ge_tangent hv1.hD_pos hv1.hsm hv1.h35 hinv2_nn hinv2_le)
    dsimp only [gM_r, gSl_r]; ring
  have hsRange_m : MemI (√(pairD u)) ⟨st.slo, st.shi⟩ := ⟨hv1.hslo_sD, hv1.hshi_sD⟩
  have hsRange3_m := memI_mul (memI_sq hsRange_m) hsRange_m
  rw [sq_sqrt hv1.hD_pos.le] at hsRange3_m
  have hgVar_le : |1 / (pairD u * √(pairD u)) - gM_r| ≤ valI gVarMax :=
    hgVar_eq ▸ (by rw [hgM_eq]; memI_auto : MemI |1 / (pairD u * √(pairD u)) - gM_r| _).2
  exact ⟨haM, hbM, hrM, ho1M, ho2M, htM, ⟨hda, hda_nn⟩, ⟨hdb, hdb_nn⟩, ⟨hdr, hdr_nn⟩,
    ⟨hdo1, hdo1_nn⟩, ⟨hdo2, hdo2_nn⟩, ⟨hdt, hdt_nn⟩, hvxM, hvyM, hdM,
    ⟨valI cInvI, invM_r, gM_r, gSl_r, hcInv_nn, hcInv_m, hinvM_m,
      hgM_nn, hgM_m, hgSl_eq ▸ by memI_auto, hsec_ineq, hdLMax_le, htan_ineq, hgVar_le⟩⟩

private theorem ival_mid_rad {x : ℝ} {v : Cert.Ival} (h : MemI x v) :
    |x - valI ((v.lo + v.hi) / 2)| ≤ valI (Cert.cdiv (v.hi - v.lo) 2) ∧
    0 ≤ Cert.cdiv (v.hi - v.lo) 2 := by
  have hle_i : v.lo ≤ v.hi := valI_strictMono.le_iff_le.mp (h.1.trans h.2)
  let mid := (v.lo + v.hi) / 2
  let rad := Cert.cdiv (v.hi - v.lo) 2
  have hr : rad = -((-(v.hi - v.lo)) / 2) := cdiv_eq_neg_ediv _ 2 (by decide)
  have hl := (valI_mono (by dsimp only [mid]; omega : mid - rad ≤ v.lo)).trans h.1
  have hu := h.2.trans (valI_mono (by dsimp only [mid]; omega : v.hi ≤ mid + rad))
  rw [valI_sub] at hl; rw [valI_add] at hu
  exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, by omega⟩

private structure PlanarModelValid (u : Fin 4 → E) (b : Cert.BoxI) (st : Cert.PlanarStep)
    (md : Cert.PlanarModel) : Prop where
  hm : ∃ bK0_m bK1_m bK0_sl bK1_sl cEx_sl1 cEx_sl2 cEx_curv : ℝ,
    0 ≤ bK0_m ∧ MemI bK0_m md.bK0M ∧
    0 ≤ bK1_m ∧ MemI bK1_m md.bK1M ∧
    0 ≤ valI md.cExM.hi ∧
    MemI bK0_sl md.bK0Sl ∧ MemI bK1_sl md.bK1Sl ∧
    MemI cEx_sl1 md.cExSl1 ∧ MemI cEx_sl2 md.cExSl2 ∧
    0 ≤ cEx_curv ∧ MemI cEx_curv md.cExCurv ∧
    (let W := valI st.expectation.upper * √(pairK00 u * pairK11 u) / (4 * π * √(pairD u))
     pairCost u 0 ≤
       (arccos ⟪u 0, u 1⟫ + arccos ⟪u 2, u 3⟫) / (2 * π) +
       (arccos ⟪u 0, u 2⟫ + arccos ⟪u 1, u 3⟫ + arccos ⟪u 0, u 3⟫ + arccos ⟪u 1, u 2⟫) /
         (4 * π) +
       (bK0_m * pairK00 u + bK1_m * pairK11 u +
           valI md.cExM.hi * (valI st.expectation.upper * √(pairK00 u * pairK11 u))) /
         (4 * π * √(pairD u)) +
       (bK0_sl + cEx_sl2 * W) * (pairO2 u - boxMid b.o20 b.o21) +
       (bK1_sl + cEx_sl1 * W) * (pairO1 u - boxMid b.o10 b.o11) +
       cEx_curv * W * ((pairO1 u - boxMid b.o10 b.o11) ^ 2 +
         (pairO2 u - boxMid b.o20 b.o21) ^ 2) +
       valI md.bK0Rem + valI md.bK1Rem)

private theorem planarModelOut_sound {b : Cert.BoxI} {st : Cert.PlanarStep}
    {s1 : Cert.PlanarS1} {s2 : Cert.PlanarS2} {s3 : Cert.PlanarS3} {md : Cert.PlanarModel}
    (hmd : Cert.planarModelOut b st s1 s2 s3 = some md)
    {u : Fin 4 → E} (hadm : IsAdmissiblePair u)
    (ho1 : 0 ≤ pairO1 u) (ho12 : pairO1 u ≤ pairO2 u) (hm : MemBox u b)
    (hv1 : PlanarS1Valid u b st s1) (hv2 : PlanarS2Valid u s2) (hv3 : PlanarS3Valid u b s3) :
    PlanarModelValid u b st md := by
  unfold Cert.planarModelOut at hmd
  split at hmd; · cases hmd
  rename_i m1 hm1
  split at hmd; · cases hmd
  rename_i m2 hm2
  simp only [bindIval_eq, Option.some.injEq] at hmd; subst hmd
  rcases m1 with ⟨bK0M, bK1M, mK0, vK0, mK1, vK1⟩
  unfold Cert.planarModelOut1 at hm1
  simp only [bindIval_eq, bindInt_eq, Option.some.injEq, Cert.ModelOut1.mk.injEq] at hm1
  obtain ⟨hbK0M, hbK1M, hmK0, hvK0, hmK1, hvK1⟩ := hm1
  rcases m2 with ⟨bK0Sl, bK1Sl, bK0Rem, bK1Rem, cXsqHi, cO12Hi⟩
  unfold Cert.planarModelOut2 at hm2
  simp only [bindIval_eq, bindInt_eq] at hm2
  split_ifs at hm2 with gdSq
  simp only [Option.some.injEq, Cert.ModelOut2.mk.injEq] at hm2
  obtain ⟨hbK0Sl, hbK1Sl, hbK0Rem, hbK1Rem, hcXsqHi, hcO12Hi⟩ := hm2
  rw [Bool.not_eq_true, ible_false_iff] at gdSq
  have hcoords := box_nonempty_coords hm
  have mid_nonneg {lo hi : ℤ} (hlo : 0 ≤ lo) (h : lo ≤ hi) : 0 ≤ boxMid lo hi :=
    div_nonneg (valI_nonneg (add_nonneg hlo (hlo.trans h))) zero_le_two
  obtain ⟨hK00_nn, hK11_nn, _⟩ := pair_k00_k11_k01_psd hadm hv1.hD_pos
  have hsD : 0 < √(pairD u) := sqrt_pos.mpr hv1.hD_pos
  have h4piD_pos : 0 < 4 * π * √(pairD u) := by positivity
  -- Symmetric linear + remainder decomposition for `bK0` and `bK1`:
  have hsRange_m : MemI (√(pairD u)) ⟨st.slo, st.shi⟩ := ⟨hv1.hslo_sD, hv1.hshi_sD⟩
  have bK_split {cI radI mK vK remI : ℤ} {kIv slIv : Cert.Ival} {o o_m K : ℝ}
      (hc : 0 ≤ valI cI) (ho : |o - o_m| ≤ valI radI) (hK : MemI K kIv)
      (hmK : ((Cert.ivDivPos kIv ⟨st.slo, st.shi⟩).lo +
        (Cert.ivDivPos kIv ⟨st.slo, st.shi⟩).hi) / 2 = mK)
      (hvK : Cert.cdiv ((Cert.ivDivPos kIv ⟨st.slo, st.shi⟩).hi -
        (Cert.ivDivPos kIv ⟨st.slo, st.shi⟩).lo) 2 = vK)
      (hsl : Cert.ivDivPos (Cert.ivMul (Cert.ivConst cI) (Cert.ivConst mK)) Cert.ivFourPi = slIv)
      (hrem : (Cert.ivDivPos (Cert.ivMul (Cert.ivMul (Cert.ivConst cI) (Cert.ivConst vK))
        (Cert.ivConst radI)) Cert.ivFourPi).hi = remI) :
      MemI (valI cI * valI mK / (4 * π)) slIv ∧
      valI cI * o * K / (4 * π * √(pairD u)) ≤
        (valI cI * o_m) * K / (4 * π * √(pairD u)) +
        (valI cI * valI mK / (4 * π)) * (o - o_m) + valI remI := by
    have hk_rad : |K / √(pairD u) - valI mK| ≤ valI vK :=
      hmK ▸ hvK ▸ (ival_mid_rad (memI_divPos hK hsRange_m hv1.hslo_i)).1
    have hid : valI cI * o * K / (4 * π * √(pairD u)) =
        (valI cI * o_m) * K / (4 * π * √(pairD u)) +
        (valI cI * valI mK / (4 * π)) * (o - o_m) +
        valI cI * (o - o_m) * (K / √(pairD u) - valI mK) / (4 * π) := by
      simp only [div_eq_mul_inv, mul_inv]; ring
    have hnum : valI cI * (o - o_m) * (K / √(pairD u) - valI mK) ≤
        valI cI * valI vK * valI radI := calc
      _ ≤ |valI cI * (o - o_m) * (K / √(pairD u) - valI mK)| := le_abs_self _
      _ = valI cI * |o - o_m| * |K / √(pairD u) - valI mK| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hc]
      _ ≤ valI cI * valI radI * valI vK :=
        mul_le_mul (mul_le_mul_of_nonneg_left ho hc) hk_rad (abs_nonneg _)
          (mul_nonneg hc ((abs_nonneg _).trans ho))
      _ = valI cI * valI vK * valI radI := by ring
    have hrem_le : valI cI * (o - o_m) * (K / √(pairD u) - valI mK) / (4 * π) ≤ valI remI :=
      hrem ▸ (div_le_div_of_nonneg_right hnum (by positivity)).trans
        (by memI_auto : MemI (valI cI * valI vK * valI radI / (4 * π)) _).2
    exact ⟨hsl ▸ by memI_auto, by linarith only [hid, hrem_le]⟩
  obtain ⟨hbK0_sl_m, hbK0_le⟩ :=
    bK_split hv2.hcxU_hi_nn hv3.hdo2.1 hv1.hk00_m hmK0 hvK0 hbK0Sl hbK0Rem
  obtain ⟨hbK1_sl_m, hbK1_le⟩ :=
    bK_split hv2.hceU_hi_nn hv3.hdo1.1 hv1.hk11_m hmK1 hvK1 hbK1Sl hbK1Rem
  -- Quadratic bound on `pairCAB`:
  have hdSq_m : MemI (pairD u ^ 2) (Cert.ivSq s1.dIv) := by memI_auto [hv1.hd_m]
  have hcXsq_hi : 4 / ((1 - pairX1 u ^ 2) * (1 - pairX2 u ^ 2)) * pairRb u ^ 2 / pairD u ^ 2 ≤
      valI cXsqHi :=
    hcXsqHi ▸ (by memI_auto [hv2.hdenX12_m, hv2.hdenX12_pos, hm.2.2.1] :
      MemI (4 / ((1 - pairX1 u ^ 2) * (1 - pairX2 u ^ 2)) * pairRb u ^ 2 / pairD u ^ 2) _).2
  have hcO12_hi : pairVx u * pairVy u / pairD u ^ 2 /
        (((1 - pairX1 u) * (1 - pairX2 u)) * pairDetM u) ≤ valI cO12Hi :=
    hcO12Hi ▸ (by memI_auto [hv1.hvx_m, hv1.hvy_m, hv2.hdenO12_m, hv2.hdenO12_pos] :
      MemI (pairVx u * pairVy u / pairD u ^ 2 /
        (((1 - pairX1 u) * (1 - pairX2 u)) * pairDetM u)) _).2
  have hdenX12_pos_r := lt_of_lt_of_le (valI_pos hv2.hdenX12_pos) hv2.hdenX12_m.1
  have hdenO12_pos_r := lt_of_lt_of_le (valI_pos hv2.hdenO12_pos) hv2.hdenO12_m.1
  have hrb_bo := admissiblePair_root_bounds hadm ho1 ho12
  have hvx_nn : 0 ≤ pairVx u := by dsimp only [pairVx]; linarith only [hrb_bo.1]
  have hvy_nn : 0 ≤ pairVy u := by dsimp only [pairVy]; linarith only [hrb_bo.2.2.1]
  have hcXsq_nn : 0 ≤ valI cXsqHi :=
    (div_nonneg (mul_nonneg (div_nonneg zero_le_four hdenX12_pos_r.le) (sq_nonneg _))
      (sq_nonneg _)).trans hcXsq_hi
  have hcO12_nn : 0 ≤ valI cO12Hi :=
    (div_nonneg (div_nonneg (mul_nonneg hvx_nn hvy_nn) (sq_nonneg _)) hdenO12_pos_r.le).trans
      hcO12_hi
  have hcAB_quad : pairCAB (pairX1 u) (pairX2 u) (pairP u) (pairDetM u) ≤
      4 + valI cXsqHi * (pairO1 u ^ 2 + pairO2 u ^ 2) +
        valI cO12Hi * (pairO1 u * pairO2 u) := by
    unfold pairCAB
    have hnum : 4 ≤ 4 * ((1 - pairX1 u ^ 2) * (1 - pairX2 u ^ 2)) +
        4 * (pairX1 u ^ 2 + pairX2 u ^ 2) := by
      nlinarith only [sq_nonneg (pairX1 u * pairX2 u)]
    have hx_sq : pairX1 u ^ 2 + pairX2 u ^ 2 =
        pairRb u ^ 2 / pairD u ^ 2 * (pairO1 u ^ 2 + pairO2 u ^ 2) := by
      dsimp only [pairX1, pairX2, pairU1, pairU2]
      rw [← div_pow]; ring
    have ht1 : 4 / ((1 - pairX1 u ^ 2) * (1 - pairX2 u ^ 2)) ≤
        4 + 4 / ((1 - pairX1 u ^ 2) * (1 - pairX2 u ^ 2)) * pairRb u ^ 2 / pairD u ^ 2 *
          (pairO1 u ^ 2 + pairO2 u ^ 2) := by
      refine (div_le_div_of_nonneg_right hnum hdenX12_pos_r.le).trans_eq ?_
      rw [add_div, mul_div_cancel_right₀ _ hdenX12_pos_r.ne', hx_sq]; ring
    have hP_eq : pairP u = pairVx u * pairVy u / pairD u ^ 2 * (pairO1 u * pairO2 u) := by
      dsimp only [pairP, pairU1, pairU2]
      rw [sq (pairD u), ← div_div]; ring
    have ht2 : pairP u / ((1 - pairX1 u) * (1 - pairX2 u) * pairDetM u) =
        (pairVx u * pairVy u / pairD u ^ 2 / (((1 - pairX1 u) * (1 - pairX2 u)) * pairDetM u)) *
          (pairO1 u * pairO2 u) := by
      rw [hP_eq, mul_div_right_comm]
    have hm1 := mul_le_mul_of_nonneg_right hcXsq_hi
      (add_nonneg (sq_nonneg (pairO1 u)) (sq_nonneg (pairO2 u)))
    have hm2 := mul_le_mul_of_nonneg_right hcO12_hi (mul_nonneg ho1 (ho1.trans ho12))
    linarith only [ht1, ht2, hm1, hm2]
  let o1_m := boxMid b.o10 b.o11
  let o2_m := boxMid b.o20 b.o21
  let cExM_r := 4 + (valI cXsqHi * (o1_m ^ 2 + o2_m ^ 2) + valI cO12Hi * (o1_m * o2_m))
  let cExSl1_r := 2 * (valI cXsqHi * o1_m) + valI cO12Hi * o2_m
  let cExSl2_r := 2 * (valI cXsqHi * o2_m) + valI cO12Hi * o1_m
  let cExCurv_r := valI cXsqHi + valI cO12Hi / 2
  let cExM_iv := Cert.ivAdd (Cert.ivConst (4 * Cert.certScale))
    (Cert.ivAdd
      (Cert.ivMul (Cert.ivConst cXsqHi) (Cert.ivAdd (Cert.ivSq s3.o1M) (Cert.ivSq s3.o2M)))
      (Cert.ivMul (Cert.ivConst cO12Hi) (Cert.ivMul s3.o1M s3.o2M)))
  have hcExM_iv : MemI cExM_r cExM_iv := by memI_auto [hv3.ho1M, hv3.ho2M]
  have hcAB_exp : 4 + valI cXsqHi * (pairO1 u ^ 2 + pairO2 u ^ 2) +
        valI cO12Hi * (pairO1 u * pairO2 u) ≤
      cExM_r + cExSl1_r * (pairO1 u - o1_m) + cExSl2_r * (pairO2 u - o2_m) +
        cExCurv_r * ((pairO1 u - o1_m) ^ 2 + (pairO2 u - o2_m) ^ 2) := by
    have hid : cExM_r + cExSl1_r * (pairO1 u - o1_m) + cExSl2_r * (pairO2 u - o2_m) +
        cExCurv_r * ((pairO1 u - o1_m) ^ 2 + (pairO2 u - o2_m) ^ 2) -
        (4 + valI cXsqHi * (pairO1 u ^ 2 + pairO2 u ^ 2) + valI cO12Hi * (pairO1 u * pairO2 u)) =
        valI cO12Hi / 2 * ((pairO1 u - o1_m) - (pairO2 u - o2_m)) ^ 2 := by
      dsimp only [cExM_r, cExSl1_r, cExSl2_r, cExCurv_r]; ring
    linarith only [hid, mul_nonneg (div_nonneg hcO12_nn zero_le_two)
      (sq_nonneg ((pairO1 u - o1_m) - (pairO2 u - o2_m)))]
  have hout := pairCost_zero_le_planar_out hadm.1 ho1 (ho1.trans ho12) hv1.hrb_pos hv1.hcex
    hv1.hD_pos hv2.hx1_lt hv2.hx2_lt hv1.hvxy hv2.hdetM_pos hv1.hcorr
  dsimp only at hout
  have ho1M_nn := mid_nonneg hv1.ho10 hcoords.2.2.2.1
  have ho2M_nn := mid_nonneg hv1.ho20 hcoords.2.2.2.2.1
  refine ⟨⟨valI s2.cxU.hi * o2_m, valI s2.ceU.hi * o1_m, _, _, cExSl1_r, cExSl2_r, cExCurv_r,
    mul_nonneg hv2.hcxU_hi_nn ho2M_nn, hbK0M ▸ by memI_auto [hv3.ho2M],
    mul_nonneg hv2.hceU_hi_nn ho1M_nn, hbK1M ▸ by memI_auto [hv3.ho1M],
    (add_nonneg zero_le_four (add_nonneg (mul_nonneg hcXsq_nn
      (add_nonneg (sq_nonneg _) (sq_nonneg _)))
      (mul_nonneg hcO12_nn (mul_nonneg ho1M_nn ho2M_nn)))).trans hcExM_iv.2,
    hbK0_sl_m, hbK1_sl_m,
    by memI_auto [hv3.ho1M, hv3.ho2M], by memI_auto [hv3.ho1M, hv3.ho2M],
    add_nonneg hcXsq_nn (div_nonneg hcO12_nn zero_le_two), by memI_auto, ?_⟩⟩
  dsimp only
  have h1_cx := mul_le_mul_of_nonneg_right hv2.hcx_le hK00_nn
  have h1_ce := mul_le_mul_of_nonneg_right hv2.hce_le hK11_nn
  have h1_cab := mul_le_mul_of_nonneg_right
    (by linarith only [hcAB_quad, hcAB_exp, hcExM_iv.2] :
      pairCAB (pairX1 u) (pairX2 u) (pairP u) (pairDetM u) ≤
        valI cExM_iv.hi + cExSl1_r * (pairO1 u - o1_m) + cExSl2_r * (pairO2 u - o2_m) +
          cExCurv_r * ((pairO1 u - o1_m) ^ 2 + (pairO2 u - o2_m) ^ 2))
    (mul_nonneg hv1.hcex (sqrt_nonneg (pairK00 u * pairK11 u)))
  have hstep := hout.trans (add_le_add le_rfl
    (div_le_div_of_nonneg_right (add_le_add (add_le_add h1_cx h1_ce) h1_cab) h4piD_pos.le))
  set W := valI st.expectation.upper * √(pairK00 u * pairK11 u) / (4 * π * √(pairD u))
  have hcab_split (v : ℝ) : (v + cExSl1_r * (pairO1 u - o1_m) + cExSl2_r * (pairO2 u - o2_m) +
        cExCurv_r * ((pairO1 u - o1_m) ^ 2 + (pairO2 u - o2_m) ^ 2)) *
        (valI st.expectation.upper * √(pairK00 u * pairK11 u)) / (4 * π * √(pairD u)) =
      v * (valI st.expectation.upper * √(pairK00 u * pairK11 u)) / (4 * π * √(pairD u)) +
      cExSl1_r * W * (pairO1 u - o1_m) + cExSl2_r * W * (pairO2 u - o2_m) +
      cExCurv_r * W * ((pairO1 u - o1_m) ^ 2 + (pairO2 u - o2_m) ^ 2) := by
    dsimp only [W]; ring
  have hdiv3 (x y z : ℝ) : (x + y + z) / (4 * π * √(pairD u)) =
      x / (4 * π * √(pairD u)) + y / (4 * π * √(pairD u)) + z / (4 * π * √(pairD u)) := by ring
  rw [hdiv3] at hstep ⊢
  dsimp only [o1_m, o2_m] at hstep hbK0_le hbK1_le
  linarith only [hstep, hbK0_le, hbK1_le, hcab_split (valI cExM_iv.hi)]

private structure ModelIn1Valid (u : Fin 4 → E) (invSdetK : Int)
    (mi1 : Cert.ModelIn1) : Prop where
  hm :
    0 < mi1.detM2.lo ∧ 0 < pairDetM2 u ∧ MemI (pairDetM2 u) mi1.detM2 ∧
    0 < pairDetK u ∧ 1 / √(pairDetK u) ≤ valI invSdetK ∧
    0 < mi1.qpQm.lo ∧ 4 ≤ pairCxe (pairU1 u) (pairU2 u) (pairRb u) (pairD u) ∧
    pairCxe (pairU1 u) (pairU2 u) (pairRb u) (pairD u) ≤ valI mi1.cExMHi ∧
    ∃ qpQm_lb : ℝ, 0 < qpQm_lb ∧ MemI qpQm_lb mi1.qpQm ∧
      qpQm_lb ≤ pairQp (pairU1 u) (pairU2 u) (pairRb u) (pairD u) *
        pairQm (pairU1 u) (pairU2 u) (pairRb u) (pairD u)

omit [BorelSpace E] in
private theorem planarModelIn1_sound {b : Cert.BoxI} {st : Cert.PlanarStep} {invSdetK : Int}
    {s1 : Cert.PlanarS1} {s2 : Cert.PlanarS2} {mi1 : Cert.ModelIn1}
    (hmi1 : Cert.planarModelIn1 b invSdetK s1 s2 = some mi1)
    {u : Fin 4 → E} (ho1 : 0 ≤ pairO1 u) (hm : MemBox u b)
    (hv1 : PlanarS1Valid u b st s1) (hv2 : PlanarS2Valid u s2) :
    ModelIn1Valid u invSdetK mi1 := by
  unfold Cert.planarModelIn1 at hmi1
  simp only [bindIval_eq, bindInt_eq] at hmi1
  split_ifs at hmi1 with g1 g2 g3
  injection hmi1 with hmi1_eq; subst hmi1_eq
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, ible_false_iff,
    iblt_false_iff] at g1 g2 g3
  rcases hm with ⟨_, _, hr, h_o1, _, _⟩
  have hu1_nn : 0 ≤ pairU1 u := div_nonneg ho1 hv1.hD_pos.le
  have hx1_nn : 0 ≤ pairX1 u := mul_nonneg hu1_nn hv1.hrb_pos.le
  have h1mx1 : 0 < 1 - pairX1 u := by linarith only [hv2.hx1_lt]
  have h1px1 : 0 < 1 + pairX1 u := by linarith only [hx1_nn]
  have hdetM2_m := memI_sub hv2.hdetM_m hv2.hp_m
  rw [show pairDetM u - pairP u = pairDetM2 u by dsimp only [pairDetM, pairDetM2]; ring] at hdetM2_m
  have hdetM2_pos := lt_of_lt_of_le (valI_pos g1.1.1) hdetM2_m.1
  have hdetK_m := memI_sub hv1.hkk_m (memI_sq hv1.hk01_m)
  rw [sq_abs] at hdetK_m
  have hdetK_pos := lt_of_lt_of_le (valI_pos g1.1.2) hdetK_m.1
  have hinvS_pos := valI_pos g1.2
  have hinvS_ge : 1 / √(pairDetK u) ≤ valI invSdetK := by
    have h1_le : (1 : ℝ) ≤ (valI invSdetK) ^ 2 * pairDetK u :=
      valI_certScale ▸ (valI_mono g2).trans (memI_mul (memI_sq (memI_const invSdetK)) hdetK_m).1
    rw [div_le_iff₀ (sqrt_pos.mpr hdetK_pos)]
    have hnn : 0 ≤ valI invSdetK * √(pairDetK u) :=
      mul_nonneg hinvS_pos.le (sqrt_nonneg _)
    have hsq : (valI invSdetK * √(pairDetK u)) ^ 2 = (valI invSdetK) ^ 2 * pairDetK u := by
      rw [mul_pow, sq_sqrt hdetK_pos.le]
    nlinarith only [h1_le, hsq, hnn]
  have hu1D : pairU1 u * pairD u = pairO1 u := div_mul_cancel₀ _ hv1.hD_pos.ne'
  set s_plus := pairU2 u ^ 2 * (pairRb u + pairO1 u) ^ 2
  set s_minus := pairU2 u ^ 2 * (pairRb u - pairO1 u) ^ 2
  have hs_le : s_minus ≤ s_plus :=
    mul_le_mul_of_nonneg_left (by nlinarith only [hv1.hrb_pos, ho1]) (sq_nonneg _)
  have hs2Iv_m := memI_mul (memI_sq hv2.hu2_m) (memI_sq (memI_add hr h_o1))
  have hqp_m := memI_sub (memI_sq hv2.homx1_m) hs2Iv_m
  have hQm_pos : 0 < pairQm (pairU1 u) (pairU2 u) (pairRb u) (pairD u) := by
    unfold pairQm; rw [hu1D]; exact lt_of_lt_of_le (valI_pos g3.1) hqp_m.1
  have hQp_pos : 0 < pairQp (pairU1 u) (pairU2 u) (pairRb u) (pairD u) := by
    refine lt_of_lt_of_le hQm_pos ?_
    unfold pairQp pairQm; rw [hu1D]; nlinarith only [hs_le, hx1_nn]
  set qpQm_lb := (1 - pairX1 u ^ 2) ^ 2 - 2 * ((1 + pairX1 u ^ 2) * s_plus)
  have hqpQm_m := memI_sub (memI_sq hv2.homx1sq_m)
    (memI_ofNat_mul 2 (memI_mul (memI_add memI_one (memI_sq hv2.hx1_m)) hs2Iv_m))
  have hqpQm_lb_pos := lt_of_lt_of_le (valI_pos g3.2) hqpQm_m.1
  have hqpQm_le : qpQm_lb ≤ pairQp (pairU1 u) (pairU2 u) (pairRb u) (pairD u) *
      pairQm (pairU1 u) (pairU2 u) (pairRb u) (pairD u) := by
    unfold pairQp pairQm; rw [hu1D]
    have hid : ((1 + pairX1 u) ^ 2 - s_minus) * ((1 - pairX1 u) ^ 2 - s_plus) - qpQm_lb =
        (1 - pairX1 u) ^ 2 * (s_plus - s_minus) + s_minus * s_plus := by
      dsimp only [qpQm_lb]; ring
    have hnn : 0 ≤ (1 - pairX1 u) ^ 2 * (s_plus - s_minus) + s_minus * s_plus := by
      have := sub_nonneg.mpr hs_le; dsimp only [s_minus, s_plus]; positivity
    linarith only [hid, hnn]
  have hcxe_ge4 : 4 ≤ pairCxe (pairU1 u) (pairU2 u) (pairRb u) (pairD u) := by
    unfold pairCxe
    have hterm {a s : ℝ} (ha : 0 < a) (hden : 0 < a ^ 2 - s) (hs : 0 ≤ s) :
        2 / a ≤ 2 * a / (a ^ 2 - s) := by
      rw [show 2 / a = 2 * a / a ^ 2 by rw [sq, mul_div_mul_right _ _ ha.ne']]
      exact div_le_div_of_nonneg_left (by positivity) hden (by linarith only [hs])
    have h1 := hterm h1px1 (by simpa only [pairQp, hu1D] using hQp_pos)
      (by positivity : 0 ≤ s_minus)
    have h2 := hterm h1mx1 (by simpa only [pairQm, hu1D] using hQm_pos)
      (by positivity : 0 ≤ s_plus)
    have hsum : 2 / (1 + pairX1 u) + 2 / (1 - pairX1 u) = 4 / (1 - pairX1 u ^ 2) := by
      rw [div_add_div _ _ h1px1.ne' h1mx1.ne']; congr 1 <;> ring
    have h4 : 4 ≤ 4 / (1 - pairX1 u ^ 2) := by
      rw [le_div_iff₀ (by nlinarith only [h1px1, h1mx1])]; nlinarith only [sq_nonneg (pairX1 u)]
    simp only [pairQp, pairQm, hu1D]; linarith only [h1, h2, hsum, h4]
  set rbo1_iv := Cert.ivMax (Cert.ivConst 0) (Cert.ivSub ⟨b.r0, b.r1⟩ (Cert.ivConst b.o11))
  have hs_minus_ge : valI (Cert.ivSq s2.u2).lo * valI (Cert.ivSq rbo1_iv).lo ≤ s_minus := by
    have hmax_le : max 0 (pairRb u - valI b.o11) ≤ |pairRb u - pairO1 u| :=
      max_le (abs_nonneg _)
        ((by linarith only [h_o1.2] : pairRb u - valI b.o11 ≤ pairRb u - pairO1 u).trans
          (le_abs_self _))
    have h2 : valI (Cert.ivSq rbo1_iv).lo ≤ (pairRb u - pairO1 u) ^ 2 :=
      (by memI_auto : MemI (max 0 (pairRb u - valI b.o11) ^ 2) (Cert.ivSq rbo1_iv)).1.trans
        ((pow_le_pow_left₀ (le_max_left _ _) hmax_le 2).trans_eq (sq_abs _))
    exact mul_le_mul (memI_sq hv2.hu2_m).1 h2 (valI_nonneg (ivSq_lo_nonneg rbo1_iv)) (sq_nonneg _)
  have hcxe_div_m := memI_divPos (memI_sub (memI_ofNat_mul 4 hv2.homx1sq_m)
    (memI_ofNat_mul 4 (memI_mul (memI_const (Cert.ivSq s2.u2).lo)
      (memI_const (Cert.ivSq rbo1_iv).lo)))) hqpQm_m g3.2
  have hcxe_real_le : pairCxe (pairU1 u) (pairU2 u) (pairRb u) (pairD u) ≤
      (4 * (1 - pairX1 u ^ 2) - 4 * (valI (Cert.ivSq s2.u2).lo * valI (Cert.ivSq rbo1_iv).lo)) /
        qpQm_lb := by
    have hnum_eq : pairCxe (pairU1 u) (pairU2 u) (pairRb u) (pairD u) =
        (2 * (1 + pairX1 u) * pairQm (pairU1 u) (pairU2 u) (pairRb u) (pairD u) +
          2 * (1 - pairX1 u) * pairQp (pairU1 u) (pairU2 u) (pairRb u) (pairD u)) /
          (pairQp (pairU1 u) (pairU2 u) (pairRb u) (pairD u) *
            pairQm (pairU1 u) (pairU2 u) (pairRb u) (pairD u)) := by
      unfold pairCxe; rw [div_add_div _ _ hQp_pos.ne' hQm_pos.ne']; ring
    have hnum_le : 2 * (1 + pairX1 u) * pairQm (pairU1 u) (pairU2 u) (pairRb u) (pairD u) +
          2 * (1 - pairX1 u) * pairQp (pairU1 u) (pairU2 u) (pairRb u) (pairD u) ≤
        4 * (1 - pairX1 u ^ 2) -
          4 * (valI (Cert.ivSq s2.u2).lo * valI (Cert.ivSq rbo1_iv).lo) := by
      have hid : 2 * (1 + pairX1 u) * pairQm (pairU1 u) (pairU2 u) (pairRb u) (pairD u) +
          2 * (1 - pairX1 u) * pairQp (pairU1 u) (pairU2 u) (pairRb u) (pairD u) =
          4 * (1 - pairX1 u ^ 2) - 4 * s_minus - 2 * (1 + pairX1 u) * (s_plus - s_minus) := by
        unfold pairQp pairQm; rw [hu1D]; ring
      nlinarith only [hid, hs_minus_ge, hs_le, h1px1]
    rw [hnum_eq]
    exact (div_le_div_of_nonneg_left (by positivity) hqpQm_lb_pos hqpQm_le).trans
      (div_le_div_of_nonneg_right hnum_le hqpQm_lb_pos.le)
  exact ⟨⟨g1.1.1, hdetM2_pos, hdetM2_m, hdetK_pos, hinvS_ge,
    g3.2, hcxe_ge4, hcxe_real_le.trans hcxe_div_m.2, qpQm_lb, hqpQm_lb_pos, hqpQm_m, hqpQm_le⟩⟩

private theorem planarModelIn_sound {b : Cert.BoxI} {st : Cert.PlanarStep} {invSdetK : Int}
    {s1 : Cert.PlanarS1} {s2 : Cert.PlanarS2} {md : Cert.PlanarModel}
    (hmd : Cert.planarModelIn b invSdetK s1 s2 = some md)
    {u : Fin 4 → E} (hadm : IsAdmissiblePair u)
    (ho1 : 0 ≤ pairO1 u) (ho12 : pairO1 u ≤ pairO2 u) (hm : MemBox u b)
    (hv1 : PlanarS1Valid u b st s1) (hv2 : PlanarS2Valid u s2) :
    PlanarModelValid u b st md := by
  unfold Cert.planarModelIn at hmd
  split at hmd; · cases hmd
  rename_i mi1 hmi1
  split at hmd; · cases hmd
  rename_i mi2 hmi2
  have hv_mi1 := planarModelIn1_sound hmi1 ho1 hm hv1 hv2
  simp only [bindIval_eq, bindInt_eq, Option.some.injEq] at hmd; subst hmd
  rcases mi2 with ⟨acx, ace, k2, k1, cxmB, cemB, cabM4⟩
  unfold Cert.planarModelIn2 at hmi2
  simp only [bindIval_eq, Option.some.injEq, Cert.ModelIn2.mk.injEq] at hmi2
  obtain ⟨hacx, hace, hk2, hk1, hcxmB, hcemB, hcabM4⟩ := hmi2
  rcases hm with ⟨_, _, hr, h_o1, h_o2, _⟩
  have hrb_bo := admissiblePair_root_bounds hadm ho1 ho12
  obtain ⟨hdetM2_i, hdetM2_pos, hdetM2_m, hdetK_pos, hinvS_ge,
    hqpQm_i, hcxe_ge4, hcxe_le, qpQm_lb, hqpQm_lb_pos, hqpQm_m, hqpQm_le⟩ := hv_mi1.hm
  obtain ⟨hK00_nn, hK11_nn, _⟩ := pair_k00_k11_k01_psd hadm hv1.hD_pos
  have ho2_nn : 0 ≤ pairO2 u := ho1.trans ho12
  have hvx_nn : 0 ≤ pairVx u := by dsimp only [pairVx]; linarith only [hrb_bo.1]
  have hvy_nn : 0 ≤ pairVy u := by dsimp only [pairVy]; linarith only [hrb_bo.2.2.1]
  have hu1_nn : 0 ≤ pairU1 u := div_nonneg ho1 hv1.hD_pos.le
  have hu2_nn : 0 ≤ pairU2 u := div_nonneg ho2_nn hv1.hD_pos.le
  have hx1_abs : |pairX1 u| < 1 := abs_of_nonneg (mul_nonneg hu1_nn hv1.hrb_pos.le) ▸ hv2.hx1_lt
  have hx2_abs : |pairX2 u| < 1 := abs_of_nonneg (mul_nonneg hu2_nn hv1.hrb_pos.le) ▸ hv2.hx2_lt
  have h1mx1 : 0 < 1 - pairX1 u := by linarith only [hv2.hx1_lt]
  have h1mx2 : 0 < 1 - pairX2 u := by linarith only [hv2.hx2_lt]
  have hqpQm_prod_pos := hqpQm_lb_pos.trans_le hqpQm_le
  have hcxm_nn :=
    pairCxMax_nonneg (x := pairX1 u) (d := pairDetM u) hu2_nn hvy_nn hx2_abs hx1_abs.ne
      hv2.hdetM_pos.ne'
  have hcem_nn :=
    pairCxMax_nonneg (x := pairX2 u) (d := pairDetM u) hu1_nn hvx_nn hx1_abs hx2_abs.ne
      hv2.hdetM_pos.ne'
  have hcxm_m : MemI (pairCxMax (pairU2 u) (pairVy u) (pairX1 u) (pairX2 u) (pairDetM u)) cxmB :=
    hcxmB ▸ (cuReal_mul_eq_pairCxMax ho2_nn hvy_nn hv1.hD_pos).symm ▸ memI_mul hv2.hcxU_m h_o2
  have hcem_m : MemI (pairCxMax (pairU1 u) (pairVx u) (pairX2 u) (pairX1 u) (pairDetM u)) cemB :=
    hcemB ▸ (cuReal_mul_eq_pairCxMax ho1 hvx_nn hv1.hD_pos).symm ▸ memI_mul hv2.hceU_m h_o1
  have hcabM4_m : MemI (max 0 (pairCAB (pairX1 u) (pairX2 u) (pairP u) (pairDetM u) - 4)) cabM4 :=
    hcabM4 ▸ by memI_auto [hv2.hcAB_m]
  -- Unified marginal bound for both `bK0` (marginal 0) and `bK1` (marginal 1):
  have marginal_bound {v u_s omx K cx_a cx_b ac : ℝ}
      {vIv uIv omxIv kIv acIv kIv' cxaIv cxbIv : Cert.Ival}
      (hv_m : MemI v vIv) (hu_m : MemI u_s uIv) (homx_m : MemI omx omxIv)
      (hK_m : MemI K kIv) (hcxa_m : MemI cx_a cxaIv) (hcxb_m : MemI cx_b cxbIv)
      (hv_nn : 0 ≤ v) (hu_nn : 0 ≤ u_s) (homx_nn : 0 ≤ omx) (hK_nn : 0 ≤ K)
      (hcxa_nn : 0 ≤ cx_a) (hcxb_nn : 0 ≤ cx_b)
      (hac_iv : Cert.ivDivPos (Cert.ivScaleInt 4
        (Cert.ivMul (Cert.ivMul (Cert.ivMul s2.u1 s2.u2) (Cert.ivMul ⟨b.r0, b.r1⟩ vIv))
          (Cert.ivAdd (Cert.ivConst Cert.certScale) (Cert.ivMul (Cert.ivSq uIv) s1.dIv))))
        mi1.qpQm = acIv)
      (hk_iv : Cert.ivDivPos (Cert.ivMul (Cert.ivMul uIv vIv) omxIv) mi1.detM2 = kIv')
      (hac : ac = 4 * |pairU1 u| * |pairU2 u| * pairRb u * v * (1 + u_s ^ 2 * pairD u) /
        (pairQp (pairU1 u) (pairU2 u) (pairRb u) (pairD u) *
          pairQm (pairU1 u) (pairU2 u) (pairRb u) (pairD u))) :
      let k := u_s * v * omx / pairDetM2 u
      let tcIv := Cert.ivAdd cxaIv (Cert.ivAdd (Cert.ivMul cabM4 kIv')
        (Cert.ivMul cxbIv (Cert.ivSq kIv')))
      let facIv := Cert.ivMul (Cert.ivDivPos (Cert.ivScaleInt 4 (Cert.ivMul kIv' kIv))
        Cert.ivPi) (Cert.ivConst invSdetK)
      let hi := (Cert.ivAdd acIv (Cert.ivMul tcIv facIv)).hi
      0 ≤ valI hi ∧
      ac + (cx_a + max 0 (pairCAB (pairX1 u) (pairX2 u) (pairP u) (pairDetM u) -
          pairCxe (pairU1 u) (pairU2 u) (pairRb u) (pairD u)) * k + cx_b * k ^ 2) *
        (4 * k * K / (π * √(pairDetK u))) ≤ valI hi := by
    intro k tcIv facIv hi
    have hk_nn : 0 ≤ k :=
      div_nonneg (mul_nonneg (mul_nonneg hu_nn hv_nn) homx_nn) hdetM2_pos.le
    have hac_num_nn : 0 ≤ 4 * ((pairU1 u * pairU2 u) * (pairRb u * v) *
        (1 + u_s ^ 2 * pairD u)) :=
      mul_nonneg zero_le_four (mul_nonneg (mul_nonneg (mul_nonneg hu1_nn hu2_nn)
        (mul_nonneg hv1.hrb_pos.le hv_nn))
        (add_nonneg zero_le_one (mul_nonneg (sq_nonneg u_s) hv1.hD_pos.le)))
    have hac_eq : ac = 4 * ((pairU1 u * pairU2 u) * (pairRb u * v) *
        (1 + u_s ^ 2 * pairD u)) /
        (pairQp (pairU1 u) (pairU2 u) (pairRb u) (pairD u) *
          pairQm (pairU1 u) (pairU2 u) (pairRb u) (pairD u)) := by
      rw [hac, abs_of_nonneg hu1_nn, abs_of_nonneg hu2_nn]; ring
    have hac_nn : 0 ≤ ac := hac_eq ▸ div_nonneg hac_num_nn hqpQm_prod_pos.le
    have hac_le : ac ≤ (4 * ((pairU1 u * pairU2 u) * (pairRb u * v) *
        (1 + u_s ^ 2 * pairD u))) / qpQm_lb :=
      hac_eq ▸ div_le_div_of_nonneg_left hac_num_nn hqpQm_lb_pos hqpQm_le
    have hcab_sub := max_le_max (le_rfl : (0 : ℝ) ≤ 0)
      (by linarith only [hcxe_ge4] :
        pairCAB (pairX1 u) (pairX2 u) (pairP u) (pairDetM u) -
          pairCxe (pairU1 u) (pairU2 u) (pairRb u) (pairD u) ≤
        pairCAB (pairX1 u) (pairX2 u) (pairP u) (pairDetM u) - 4)
    have htc_le : cx_a + max 0 (pairCAB (pairX1 u) (pairX2 u) (pairP u) (pairDetM u) -
          pairCxe (pairU1 u) (pairU2 u) (pairRb u) (pairD u)) * k + cx_b * k ^ 2 ≤
        cx_a + (max 0 (pairCAB (pairX1 u) (pairX2 u) (pairP u) (pairDetM u) - 4) * k +
          cx_b * k ^ 2) := by
      linarith only [mul_le_mul_of_nonneg_right hcab_sub hk_nn]
    have hfac_nn : 0 ≤ 4 * k * K / (π * √(pairDetK u)) :=
      div_nonneg (mul_nonneg (mul_nonneg zero_le_four hk_nn) hK_nn)
        (mul_nonneg pi_pos.le (sqrt_nonneg _))
    have hfac_le : 4 * k * K / (π * √(pairDetK u)) ≤ 4 * (k * K) / π * valI invSdetK := by
      rw [show 4 * k * K / (π * √(pairDetK u)) = 4 * (k * K) / π * (1 / √(pairDetK u)) by ring]
      exact mul_le_mul_of_nonneg_left hinvS_ge
        (div_nonneg (mul_nonneg zero_le_four (mul_nonneg hk_nn hK_nn)) pi_pos.le)
    have hac_m : MemI (4 * ((pairU1 u * pairU2 u) * (pairRb u * v) *
        (1 + u_s ^ 2 * pairD u)) / qpQm_lb) acIv :=
      hac_iv ▸ by memI_auto [hv2.hu1_m, hv2.hu2_m, hv1.hd_m]
    have hk_m : MemI k kIv' := hk_iv ▸ by memI_auto
    have htc_rhs_nn : 0 ≤ cx_a + (max 0 (pairCAB (pairX1 u) (pairX2 u) (pairP u) (pairDetM u) - 4) *
        k + cx_b * k ^ 2) :=
      add_nonneg hcxa_nn (add_nonneg (mul_nonneg (le_max_left 0 _) hk_nn)
        (mul_nonneg hcxb_nn (sq_nonneg k)))
    have hbound : _ ≤ valI hi :=
      (add_le_add hac_le (mul_le_mul htc_le hfac_le hfac_nn htc_rhs_nn)).trans
        (by memI_auto : MemI (_ + (cx_a + (_ * k + cx_b * k ^ 2)) *
          (4 * (k * K) / π * valI invSdetK)) (Cert.ivAdd acIv (Cert.ivMul tcIv facIv))).2
    have hlhs_nn : 0 ≤ ac + (cx_a + max 0 (pairCAB (pairX1 u) (pairX2 u) (pairP u) (pairDetM u) -
          pairCxe (pairU1 u) (pairU2 u) (pairRb u) (pairD u)) * k + cx_b * k ^ 2) *
        (4 * k * K / (π * √(pairDetK u))) :=
      add_nonneg hac_nn (mul_nonneg (add_nonneg (add_nonneg hcxa_nn
        (mul_nonneg (le_max_left 0 _) hk_nn)) (mul_nonneg hcxb_nn (sq_nonneg k))) hfac_nn)
    exact ⟨hlhs_nn.trans hbound, hbound⟩
  obtain ⟨hbK0_nn, hbK0_bound⟩ := marginal_bound hv1.hvy_m hv2.hu2_m hv2.homx2_m hv1.hk00_m
    hcxm_m hcem_m hvy_nn hu2_nn h1mx2.le hK00_nn hcxm_nn hcem_nn hacx hk2 rfl
  obtain ⟨hbK1_nn, hbK1_bound⟩ := marginal_bound hv1.hvx_m hv2.hu1_m hv2.homx1_m hv1.hk11_m
    hcem_m hcxm_m hvx_nn hu1_nn h1mx1.le hK11_nn hcem_nn hcxm_nn hace hk1 rfl
  have hin := pairCost_zero_le_planar_in hadm.1 ho1 ho2_nn hv1.hrb_pos hv1.hcex
    hv1.hD_pos hv2.hx1_lt hv2.hx2_lt hv1.hvxy hdetM2_pos hdetK_pos hv1.hcorr
  dsimp only at hin
  refine ⟨⟨_, _, 0, 0, 0, 0, 0,
    hbK0_nn, memI_const _, hbK1_nn, memI_const _,
    (by linarith only [hcxe_ge4] : (0 : ℝ) ≤ _).trans hcxe_le,
    memI_zero, memI_zero, memI_zero, memI_zero, le_rfl, memI_zero, ?_⟩⟩
  dsimp only
  have h4piD_pos : 0 < 4 * π * √(pairD u) := by have := hv1.hD_pos; positivity
  have hstep := hin.trans (add_le_add le_rfl (div_le_div_of_nonneg_right
    (add_le_add (add_le_add (mul_le_mul_of_nonneg_right hbK0_bound hK00_nn)
      (mul_le_mul_of_nonneg_right hbK1_bound hK11_nn))
      (mul_le_mul_of_nonneg_right hcxe_le (mul_nonneg hv1.hcex (sqrt_nonneg _))))
    h4piD_pos.le))
  simpa only [Cert.ivConst, valI_zero, zero_mul, add_zero] using hstep

private theorem planarStageModel_sound {b : Cert.BoxI} {st : Cert.PlanarStep}
    {s1 : Cert.PlanarS1} {s2 : Cert.PlanarS2} {s3 : Cert.PlanarS3} {md : Cert.PlanarModel}
    (hmd : Cert.planarStageModel b st s1 s2 s3 = some md)
    {u : Fin 4 → E} (hadm : IsAdmissiblePair u)
    (ho1 : 0 ≤ pairO1 u) (ho12 : pairO1 u ≤ pairO2 u) (hm : MemBox u b)
    (hv1 : PlanarS1Valid u b st s1) (hv2 : PlanarS2Valid u s2) (hv3 : PlanarS3Valid u b s3) :
    PlanarModelValid u b st md := by
  cases hregion : st.region with
  | exterior =>
    exact planarModelOut_sound (by simpa only [Cert.planarStageModel, hregion] using hmd)
      hadm ho1 ho12 hm hv1 hv2 hv3
  | interior invSdetK =>
    exact planarModelIn_sound (by simpa only [Cert.planarStageModel, hregion] using hmd)
      hadm ho1 ho12 hm hv1 hv2

private structure PlanarS4Valid (u : Fin 4 → E) (b : Cert.BoxI)
    (s3 : Cert.PlanarS3) (md : Cert.PlanarModel) (s4 : Cert.PlanarS4) : Prop where
  hm : ∃ ck0 ck1 rectM_r cD_r cSKK_r invM_r gM_r cEx_sl1 cEx_sl2 cEx_curv bK0_sl bK1_sl W : ℝ,
    MemI ck0 s4.ck0 ∧ MemI ck1 s4.ck1 ∧
    MemI rectM_r s4.rectM ∧ MemI cD_r s4.cD ∧
    MemI invM_r s3.invM ∧ MemI gM_r s3.gM ∧
    MemI bK0_sl md.bK0Sl ∧ MemI bK1_sl md.bK1Sl ∧
    MemI cEx_sl1 md.cExSl1 ∧ MemI cEx_sl2 md.cExSl2 ∧
    MemI cEx_curv md.cExCurv ∧
    MemI cSKK_r s4.cSKKHi ∧ MemI W s4.cSKKIv ∧
    pairCost u 0 ≤
      (arccos ⟪u 0, u 1⟫ + arccos ⟪u 2, u 3⟫) / (2 * π) +
      (arccos ⟪u 0, u 2⟫ + arccos ⟪u 1, u 3⟫ + arccos ⟪u 0, u 3⟫ + arccos ⟪u 1, u 2⟫) /
        (4 * π) +
      rectM_r + valI s4.remBilin +
      (-((ck0 * invM_r + (ck0 * (boxMid b.o10 b.o11) ^ 2) * gM_r) / 2) / (4 * π) +
          cD_r * (((1 + boxMid b.b0 b.b1) / 2) / 2)) * (pairSab u - boxMid b.a0 b.a1) +
      (-((ck1 * invM_r + (ck1 * (boxMid b.o20 b.o21) ^ 2) * gM_r) / 2) / (4 * π) +
          cD_r * (((1 + boxMid b.a0 b.a1) / 2) / 2)) * (pairScd u - boxMid b.b0 b.b1) +
      (-(2 * (cD_r * boxMid b.r0 b.r1))) * (pairRb u - boxMid b.r0 b.r1) -
      cD_r * (pairRb u - boxMid b.r0 b.r1) ^ 2 +
      (-(2 * (ck0 * (boxMid b.o10 b.o11 * (((1 + boxMid b.a0 b.a1) / 2) * gM_r)))) /
          (4 * π) + (bK1_sl + cEx_sl1 * W)) * (pairO1 u - boxMid b.o10 b.o11) +
      (-(2 * (ck1 * (boxMid b.o20 b.o21 * (((1 + boxMid b.b0 b.b1) / 2) * gM_r)))) /
          (4 * π) + (bK0_sl + cEx_sl2 * W)) * (pairO2 u - boxMid b.o20 b.o21) +
      cEx_curv * cSKK_r *
        ((pairO1 u - boxMid b.o10 b.o11) ^ 2 + (pairO2 u - boxMid b.o20 b.o21) ^ 2)

private noncomputable abbrev stage4Rem (δ cInv dD P f g gM Q q : ℝ) : ℝ :=
  (-δ / 2) * (-cInv * dD) + -(P - f) * (g - gM) + -(Q - q) * (δ / 2) * gM

/-- One endpoint's second-order remainder in `planarStage4_sound`, bounded term by term. -/
private theorem remainder_le {δ c e P f g gM Q q dHi dL fVar gVar qVar : ℝ}
    (hδ : |δ| ≤ dHi) (he : |c * e| ≤ dL) (hP : |P - f| ≤ fVar) (hg : |g - gM| ≤ gVar)
    (hQ : |Q - q| ≤ qVar) (hgM : 0 ≤ gM) :
    stage4Rem δ c e P f g gM Q q ≤
      dHi / 2 * dL + (fVar * gVar + (dHi / 2 * qVar) * gM) := by
  have hδ2 : |δ| / 2 ≤ dHi / 2 := div_le_div_of_nonneg_right hδ zero_le_two
  have hd2 : 0 ≤ dHi / 2 := (div_nonneg (abs_nonneg δ) zero_le_two).trans hδ2
  have t1 : (-δ / 2) * (-c * e) ≤ dHi / 2 * dL := calc
    _ ≤ |δ / 2 * (c * e)| := by
      rw [show (-δ / 2) * (-c * e) = δ / 2 * (c * e) by ring]; exact le_abs_self _
    _ = |δ| / 2 * |c * e| := by rw [abs_mul, abs_div, abs_two]
    _ ≤ dHi / 2 * dL := mul_le_mul hδ2 he (abs_nonneg _) hd2
  have t2 : -(P - f) * (g - gM) ≤ fVar * gVar := calc
    _ ≤ |-(P - f) * (g - gM)| := le_abs_self _
    _ = |P - f| * |g - gM| := by rw [abs_mul, abs_neg]
    _ ≤ fVar * gVar := mul_le_mul hP hg (abs_nonneg _) ((abs_nonneg _).trans hP)
  have t3 : -(Q - q) * (δ / 2) ≤ dHi / 2 * qVar := calc
    _ ≤ |-(Q - q) * (δ / 2)| := le_abs_self _
    _ = |δ| / 2 * |Q - q| := by rw [abs_mul, abs_neg, abs_div, abs_two, mul_comm]
    _ ≤ dHi / 2 * qVar := mul_le_mul hδ2 hQ (abs_nonneg _) hd2
  dsimp only [stage4Rem]
  linarith only [t1, t2, mul_le_mul_of_nonneg_right t3 hgM]

private theorem sqrt_mul_le_weighted_amgm {rxy invRxy K00 K11 : ℝ} (hrxy : 0 < rxy)
    (hinv : 1 / rxy ≤ invRxy) (hK00 : 0 ≤ K00) (hK11 : 0 ≤ K11) :
    √(K00 * K11) ≤ (rxy * K00 + invRxy * K11) / 2 := by
  have h1 : √(K00 * K11) ≤ (rxy * K00 + 1 / rxy * K11) / 2 := by
    rw [sqrt_mul hK00]
    have hdiv_eq : (rxy * √K00 - √K11) ^ 2 / rxy =
        rxy * K00 + 1 / rxy * K11 - 2 * (√K00 * √K11) := by
      rw [div_eq_iff hrxy.ne']
      calc (rxy * √K00 - √K11) ^ 2
          = rxy ^ 2 * √K00 ^ 2 - 2 * rxy * (√K00 * √K11) + √K11 ^ 2 := by ring
        _ = rxy ^ 2 * K00 - 2 * rxy * (√K00 * √K11) + rxy * (1 / rxy) * K11 := by
            rw [sq_sqrt hK00, sq_sqrt hK11, mul_one_div_cancel hrxy.ne', one_mul]
        _ = (rxy * K00 + 1 / rxy * K11 - 2 * (√K00 * √K11)) * rxy := by ring
    linarith only [div_nonneg (sq_nonneg (rxy * √K00 - √K11)) hrxy.le, hdiv_eq]
  linarith only [h1, mul_le_mul_of_nonneg_right hinv hK11]

private theorem four_pi_mul_const_lo_pos {k : Int} (hk : 0 < k) :
    0 < (Cert.ivMul Cert.ivFourPi (Cert.ivConst k)).lo := by
  cases k with
  | negSucc _ => simp only [Int.negSucc_eq] at hk; omega
  | ofNat m =>
    change 0 < ((1256636800 * m / 100000000 : ℕ) : Int)
    simp only [Int.ofNat_eq_natCast] at hk
    omega

private theorem half_one_add_boxMid_nonneg {lo hi : Int} (hlo : 0 ≤ lo) (hle : lo ≤ hi) :
    0 ≤ (1 + boxMid lo hi) / 2 := by
  unfold boxMid valI
  cast_linarith

private theorem planarStage4_rect_expand
    {ck0 ck1 a_m b_m r_m o1_m o2_m sab scd rb o1 o2 invM_r cInv_r gM_r gSl_r
      rem0 rem1 vRemD vRemB : ℝ}
    (hck0_nn : 0 ≤ ck0) (hck1_nn : 0 ≤ ck1)
    (hN_nn : 0 ≤ ck0 * ((1 - sab) / 2) + ck1 * ((1 - scd) / 2))
    (hFm_nn : 0 ≤ ck0 * (o1_m ^ 2 * ((1 + a_m) / 2)) + ck1 * (o2_m ^ 2 * ((1 + b_m) / 2)))
    (hgM_nn : 0 ≤ gM_r) (hvxM_nn : 0 ≤ (1 + a_m) / 2) (hvyM_nn : 0 ≤ (1 + b_m) / 2)
    (hsec_ineq : 1 / √((1 + sab) / 2 * ((1 + scd) / 2) - rb ^ 2) ≤
      invM_r - cInv_r * (((1 + sab) / 2 * ((1 + scd) / 2) - rb ^ 2) -
        ((1 + a_m) / 2 * ((1 + b_m) / 2) - r_m ^ 2)))
    (htan_ineq : gM_r - gSl_r * (((1 + sab) / 2 * ((1 + scd) / 2) - rb ^ 2) -
        ((1 + a_m) / 2 * ((1 + b_m) / 2) - r_m ^ 2)) ≤
      1 / (((1 + sab) / 2 * ((1 + scd) / 2) - rb ^ 2) *
        √((1 + sab) / 2 * ((1 + scd) / 2) - rb ^ 2)))
    (hrem0 : stage4Rem (sab - a_m) cInv_r
      (((1 + sab) / 2 * ((1 + scd) / 2) - rb ^ 2) - ((1 + a_m) / 2 * ((1 + b_m) / 2) - r_m ^ 2))
      (o1 ^ 2 * ((1 + sab) / 2)) (o1_m ^ 2 * ((1 + a_m) / 2))
      (1 / (((1 + sab) / 2 * ((1 + scd) / 2) - rb ^ 2) *
        √((1 + sab) / 2 * ((1 + scd) / 2) - rb ^ 2))) gM_r (o1 ^ 2) (o1_m ^ 2) ≤ rem0)
    (hrem1 : stage4Rem (scd - b_m) cInv_r
      (((1 + sab) / 2 * ((1 + scd) / 2) - rb ^ 2) - ((1 + a_m) / 2 * ((1 + b_m) / 2) - r_m ^ 2))
      (o2 ^ 2 * ((1 + scd) / 2)) (o2_m ^ 2 * ((1 + b_m) / 2))
      (1 / (((1 + sab) / 2 * ((1 + scd) / 2) - rb ^ 2) *
        √((1 + sab) / 2 * ((1 + scd) / 2) - rb ^ 2))) gM_r (o2 ^ 2) (o2_m ^ 2) ≤ rem1)
    (hremDiv : (ck0 * rem0 + ck1 * rem1) / (4 * π) ≤ vRemD)
    (hcD_bilin : (((ck0 * (o1_m ^ 2 * ((1 + a_m) / 2)) +
          ck1 * (o2_m ^ 2 * ((1 + b_m) / 2))) * gSl_r -
        (ck0 * ((1 - a_m) / 2) + ck1 * ((1 - b_m) / 2)) * cInv_r) / (4 * π)) *
        ((sab - a_m) * (scd - b_m) / 4) ≤ vRemB) :
    let δ_a := sab - a_m; let δ_b := scd - b_m; let δ_r := rb - r_m
    let δ_1 := o1 - o1_m; let δ_2 := o2 - o2_m
    let vx_m := (1 + a_m) / 2; let vy_m := (1 + b_m) / 2
    let D := (1 + sab) / 2 * ((1 + scd) / 2) - rb ^ 2
    let N := ck0 * ((1 - sab) / 2) + ck1 * ((1 - scd) / 2)
    let F := ck0 * (o1 ^ 2 * ((1 + sab) / 2)) + ck1 * (o2 ^ 2 * ((1 + scd) / 2))
    let N_m := ck0 * ((1 - a_m) / 2) + ck1 * ((1 - b_m) / 2)
    let F_m := ck0 * (o1_m ^ 2 * vx_m) + ck1 * (o2_m ^ 2 * vy_m)
    let rectM_r := (N_m * invM_r - F_m * gM_r) / (4 * π)
    let cD_r := (F_m * gSl_r - N_m * cInv_r) / (4 * π)
    (N * (1 / √D) - F * (1 / (D * √D))) / (4 * π) ≤
      rectM_r +
      (-((ck0 * invM_r + (ck0 * o1_m ^ 2) * gM_r) / 2) / (4 * π) + cD_r * (vy_m / 2)) * δ_a +
      (-((ck1 * invM_r + (ck1 * o2_m ^ 2) * gM_r) / 2) / (4 * π) + cD_r * (vx_m / 2)) * δ_b +
      (-(2 * (cD_r * r_m))) * δ_r - cD_r * δ_r ^ 2 +
      (-(2 * (ck0 * (o1_m * (vx_m * gM_r)))) / (4 * π)) * δ_1 +
      (-(2 * (ck1 * (o2_m * (vy_m * gM_r)))) / (4 * π)) * δ_2 +
      vRemD + vRemB := by
  intro δ_a δ_b δ_r δ_1 δ_2 vx_m vy_m D N F N_m F_m rectM_r cD_r
  set D_m := vx_m * vy_m - r_m ^ 2
  set R0 := stage4Rem δ_a cInv_r (D - D_m) (o1 ^ 2 * ((1 + sab) / 2)) (o1_m ^ 2 * vx_m)
    (1 / (D * √D)) gM_r (o1 ^ 2) (o1_m ^ 2)
  set R1 := stage4Rem δ_b cInv_r (D - D_m) (o2 ^ 2 * ((1 + scd) / 2)) (o2_m ^ 2 * vy_m)
    (1 / (D * √D)) gM_r (o2 ^ 2) (o2_m ^ 2)
  have hD_diff : D - D_m = vy_m / 2 * δ_a + vx_m / 2 * δ_b - 2 * (r_m * δ_r) - δ_r ^ 2 +
      δ_a * δ_b / 4 := by
    dsimp only [D, D_m, vx_m, vy_m, δ_a, δ_b, δ_r]; ring
  have hN_le : N * (1 / √D) ≤ N * (invM_r - cInv_r * (D - D_m)) :=
    mul_le_mul_of_nonneg_left hsec_ineq hN_nn
  have hFm_le : -F_m * (1 / (D * √D)) ≤ -F_m * (gM_r - gSl_r * (D - D_m)) := by
    have h : F_m * (gM_r - gSl_r * (D - D_m)) ≤ F_m * (1 / (D * √D)) :=
      mul_le_mul_of_nonneg_left htan_ineq hFm_nn
    linarith only [h]
  have hdrop1 : 0 ≤ ck0 * vx_m * gM_r * δ_1 ^ 2 := by positivity
  have hdrop2 : 0 ≤ ck1 * vy_m * gM_r * δ_2 ^ 2 := by positivity
  have hid : N * (invM_r - cInv_r * (D - D_m)) +
      (-F_m * (gM_r - gSl_r * (D - D_m)) - (F - F_m) * gM_r -
        (F - F_m) * (1 / (D * √D) - gM_r)) =
      (N_m * invM_r - F_m * gM_r) + (F_m * gSl_r - N_m * cInv_r) * (D - D_m) -
      ((ck0 * invM_r + (ck0 * o1_m ^ 2) * gM_r) / 2) * δ_a -
      ((ck1 * invM_r + (ck1 * o2_m ^ 2) * gM_r) / 2) * δ_b -
      (2 * (ck0 * (o1_m * (vx_m * gM_r)))) * δ_1 -
      (2 * (ck1 * (o2_m * (vy_m * gM_r)))) * δ_2 -
      ck0 * vx_m * gM_r * δ_1 ^ 2 - ck1 * vy_m * gM_r * δ_2 ^ 2 +
      (ck0 * R0 + ck1 * R1) := by
    dsimp only [R0, R1, stage4Rem, N, N_m, F, F_m, vx_m, vy_m, δ_a, δ_b, δ_1, δ_2]; ring
  have hrem_div : (ck0 * R0 + ck1 * R1) / (4 * π) ≤ vRemD :=
    (div_le_div_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_left hrem0 hck0_nn)
        (mul_le_mul_of_nonneg_left hrem1 hck1_nn)) (by positivity)).trans hremDiv
  have hF_split : -F * (1 / (D * √D)) =
      -F_m * (1 / (D * √D)) - (F - F_m) * gM_r - (F - F_m) * (1 / (D * √D) - gM_r) := by ring
  have hdiv_step := div_le_div_of_nonneg_right
    (show N * (1 / √D) - F * (1 / (D * √D)) ≤
        (N_m * invM_r - F_m * gM_r) + (F_m * gSl_r - N_m * cInv_r) * (D - D_m) -
        ((ck0 * invM_r + (ck0 * o1_m ^ 2) * gM_r) / 2) * δ_a -
        ((ck1 * invM_r + (ck1 * o2_m ^ 2) * gM_r) / 2) * δ_b -
        (2 * (ck0 * (o1_m * (vx_m * gM_r)))) * δ_1 -
        (2 * (ck1 * (o2_m * (vy_m * gM_r)))) * δ_2 + (ck0 * R0 + ck1 * R1) by
      linarith only [hN_le, hFm_le, hF_split, hid, hdrop1, hdrop2])
    (by positivity : 0 ≤ 4 * π)
  have hrew_div : ((N_m * invM_r - F_m * gM_r) + (F_m * gSl_r - N_m * cInv_r) * (D - D_m) -
      ((ck0 * invM_r + (ck0 * o1_m ^ 2) * gM_r) / 2) * δ_a -
      ((ck1 * invM_r + (ck1 * o2_m ^ 2) * gM_r) / 2) * δ_b -
      (2 * (ck0 * (o1_m * (vx_m * gM_r)))) * δ_1 -
      (2 * (ck1 * (o2_m * (vy_m * gM_r)))) * δ_2 + (ck0 * R0 + ck1 * R1)) / (4 * π) =
      rectM_r +
      (-((ck0 * invM_r + (ck0 * o1_m ^ 2) * gM_r) / 2) / (4 * π) + cD_r * (vy_m / 2)) * δ_a +
      (-((ck1 * invM_r + (ck1 * o2_m ^ 2) * gM_r) / 2) / (4 * π) + cD_r * (vx_m / 2)) * δ_b +
      (-(2 * (cD_r * r_m))) * δ_r - cD_r * δ_r ^ 2 +
      (-(2 * (ck0 * (o1_m * (vx_m * gM_r)))) / (4 * π)) * δ_1 +
      (-(2 * (ck1 * (o2_m * (vy_m * gM_r)))) / (4 * π)) * δ_2 +
      cD_r * (δ_a * δ_b / 4) + (ck0 * R0 + ck1 * R1) / (4 * π) := by
    rw [hD_diff]; dsimp only [rectM_r, cD_r]; ring
  linarith only [hdiv_step, hrew_div, hrem_div, hcD_bilin]

omit [BorelSpace E] in
private theorem planarStage4_sound {b : Cert.BoxI} {st : Cert.PlanarStep}
    {s1 : Cert.PlanarS1} {s3 : Cert.PlanarS3} {md : Cert.PlanarModel} {s4 : Cert.PlanarS4}
    (hs4 : Cert.planarStage4 b st s1 s3 md = some s4)
    {u : Fin 4 → E} (hadm : IsAdmissiblePair u)
    (ho1 : 0 ≤ pairO1 u) (ho12 : pairO1 u ≤ pairO2 u) (hm : MemBox u b)
    (hv1 : PlanarS1Valid u b st s1) (hv3 : PlanarS3Valid u b s3)
    (hvmd : PlanarModelValid u b st md) :
    PlanarS4Valid u b s3 md s4 := by
  unfold Cert.planarStage4 at hs4
  split at hs4; · cases hs4
  rename_i s4a hs4a
  simp only [bindIval_eq, bindInt_eq, Option.some.injEq] at hs4; subst hs4
  rcases s4a with ⟨invRxyIv, ck0Iv, ck1Iv, f1MIv, f2MIv, rectMIv, cDIv⟩
  unfold Cert.planarStage4a at hs4a
  simp only [bindIval_eq, bindInt_eq, Option.some.injEq, Cert.PlanarS4a.mk.injEq] at hs4a
  obtain ⟨hinvRxyIv, hck0Iv, hck1Iv, hf1MIv, hf2MIv, hrectMIv, hcDIv⟩ := hs4a
  obtain ⟨cInv_r, invM_r, gM_r, gSl_r, hcInv_nn, hcInv_m, hinvM_m, hgM_nn, hgM_m, hgSl_m,
    hsec_ineq, hdLMax_le, htan_ineq, hgVar_le⟩ := hv3.hsec
  obtain ⟨bK0_m, bK1_m, bK0_sl, bK1_sl, cEx_sl1, cEx_sl2, cEx_curv,
    hbK0_nn, hbK0_m, hbK1_nn, hbK1_m, hcExM_nn,
    hbK0_sl_m, hbK1_sl_m, hcEx_sl1_m, hcEx_sl2_m, hcEx_curv_nn, hcEx_curv_m, hpc_md⟩ :=
    hvmd.hm
  dsimp only at hpc_md
  rcases hm with ⟨ha, hcd, hr, h_o1, h_o2, ht⟩
  have hrb_bo := admissiblePair_root_bounds hadm ho1 ho12
  set a_m := boxMid b.a0 b.a1; set b_m := boxMid b.b0 b.b1; set r_m := boxMid b.r0 b.r1
  set o1_m := boxMid b.o10 b.o11; set o2_m := boxMid b.o20 b.o21
  set δ_a := pairSab u - a_m; set δ_b := pairScd u - b_m; set δ_r := pairRb u - r_m
  set δ_1 := pairO1 u - o1_m; set δ_2 := pairO2 u - o2_m
  set vx_m := (1 + a_m) / 2; set vy_m := (1 + b_m) / 2
  set W := valI st.expectation.upper * √(pairK00 u * pairK11 u) / (4 * π * √(pairD u))
  obtain ⟨hK00_nn, hK11_nn, _⟩ := pair_k00_k11_k01_psd hadm hv1.hD_pos
  have hsD : 0 < √(pairD u) := sqrt_pos.mpr hv1.hD_pos
  -- Step A: `invRxy`, AM-GM on `√(K00 * K11)`, `ck0`, `ck1`, and `cSKK`:
  have hinvRxy_m : MemI (valI invRxyIv.hi) invRxyIv := hinvRxyIv ▸ memI_const _
  have hinvRxy_hi : (Cert.ivDivPos (Cert.ivConst Cert.certScale) (Cert.ivConst st.rxy)).hi =
      invRxyIv.hi := by simpa only [Cert.ivConst] using congrArg Cert.Ival.hi hinvRxyIv
  have hinvRxy_ge : 1 / valI st.rxy ≤ valI invRxyIv.hi :=
    hinvRxy_hi ▸ (by memI_auto [hv1.hrxy_i] : MemI (1 / valI st.rxy) _).2
  have hinvRxy_nn : 0 ≤ valI invRxyIv.hi :=
    (show (0 : ℝ) ≤ 1 / valI st.rxy by have := hv1.hrxy; positivity).trans hinvRxy_ge
  have hamgm_KK := sqrt_mul_le_weighted_amgm hv1.hrxy hinvRxy_ge hK00_nn hK11_nn
  set cExP_i := (Cert.ivMul (Cert.ivConst md.cExM.hi) (Cert.ivConst st.expectation.upper)).hi
  have hcExP_ge : valI md.cExM.hi * valI st.expectation.upper ≤ valI cExP_i :=
    (memI_mul (memI_const md.cExM.hi) (memI_const st.expectation.upper)).2
  have hcExP_nn : 0 ≤ valI cExP_i := (mul_nonneg hcExM_nn hv1.hcex).trans hcExP_ge
  have hck0_m : MemI (valI ck0Iv.hi) ck0Iv := hck0Iv ▸ memI_const _
  have hck1_m : MemI (valI ck1Iv.hi) ck1Iv := hck1Iv ▸ memI_const _
  have hck0_hi : (Cert.ivAdd md.bK0M
      (Cert.ivDivInt (Cert.ivMul (Cert.ivConst cExP_i) (Cert.ivConst st.rxy)) 2)).hi =
      ck0Iv.hi := by simpa only [Cert.ivConst] using congrArg Cert.Ival.hi hck0Iv
  have hck1_hi : (Cert.ivAdd md.bK1M
      (Cert.ivDivInt (Cert.ivMul (Cert.ivConst cExP_i) invRxyIv) 2)).hi =
      ck1Iv.hi := by
    have h : (Cert.ivAdd md.bK1M
        (Cert.ivDivInt (Cert.ivMul (Cert.ivConst cExP_i)
          (Cert.ivConst (Cert.ivDivPos (Cert.ivConst Cert.certScale)
            (Cert.ivConst st.rxy)).hi)) 2)).hi = ck1Iv.hi := by
      simpa only [Cert.ivConst] using congrArg Cert.Ival.hi hck1Iv
    rwa [hinvRxyIv] at h
  have hck0_ge : bK0_m + valI cExP_i * valI st.rxy / 2 ≤ valI ck0Iv.hi :=
    hck0_hi ▸ (by memI_auto : MemI (bK0_m + valI cExP_i * valI st.rxy / 2) _).2
  have hck1_ge : bK1_m + valI cExP_i * valI invRxyIv.hi / 2 ≤ valI ck1Iv.hi :=
    hck1_hi ▸ (by memI_auto : MemI (bK1_m + valI cExP_i * valI invRxyIv.hi / 2) _).2
  have hck0_nn : 0 ≤ valI ck0Iv.hi :=
    (add_nonneg hbK0_nn (div_nonneg (mul_nonneg hcExP_nn hv1.hrxy.le) zero_le_two)).trans hck0_ge
  have hck1_nn : 0 ≤ valI ck1Iv.hi :=
    (add_nonneg hbK1_nn (div_nonneg (mul_nonneg hcExP_nn hinvRxy_nn) zero_le_two)).trans hck1_ge
  have hck_comb : bK0_m * pairK00 u + bK1_m * pairK11 u +
      valI md.cExM.hi * (valI st.expectation.upper * √(pairK00 u * pairK11 u)) ≤
      valI ck0Iv.hi * pairK00 u + valI ck1Iv.hi * pairK11 u := by
    have h1 : valI md.cExM.hi * (valI st.expectation.upper * √(pairK00 u * pairK11 u)) ≤
        valI cExP_i * ((valI st.rxy * pairK00 u + valI invRxyIv.hi * pairK11 u) / 2) := by
      rw [← mul_assoc]
      exact (mul_le_mul_of_nonneg_right hcExP_ge (sqrt_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hamgm_KK hcExP_nn)
    linarith only [h1, mul_le_mul_of_nonneg_right hck0_ge hK00_nn,
      mul_le_mul_of_nonneg_right hck1_ge hK11_nn]
  -- Enclosure of `W` in `⟨0, cSKK⟩`:
  set sKKHi_i := (Cert.ivDivInt (Cert.ivAdd
    (Cert.ivMul (Cert.ivConst st.rxy) (Cert.ivConst s1.k00.hi))
    (Cert.ivMul invRxyIv (Cert.ivConst s1.k11.hi))) 2).hi
  have hsKK_ge : √(pairK00 u * pairK11 u) ≤ valI sKKHi_i :=
    hamgm_KK.trans ((div_le_div_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_left hv1.hk00_m.2 hv1.hrxy.le)
        (mul_le_mul_of_nonneg_left hv1.hk11_m.2 hinvRxy_nn)) zero_le_two).trans
      (by memI_auto : MemI ((valI st.rxy * valI s1.k00.hi +
        valI invRxyIv.hi * valI s1.k11.hi) / 2) _).2)
  set cSKK_i := (Cert.ivDivPos
    (Cert.ivMul (Cert.ivConst st.expectation.upper) (Cert.ivConst sKKHi_i))
    (Cert.ivMul Cert.ivFourPi (Cert.ivConst st.slo))).hi
  have hW_mem : MemI W ⟨0, cSKK_i⟩ := by
    refine ⟨valI_zero.symm ▸ div_nonneg (mul_nonneg hv1.hcex (sqrt_nonneg _)) (by positivity), ?_⟩
    refine (div_le_div₀ (mul_nonneg hv1.hcex ((sqrt_nonneg _).trans hsKK_ge))
      (mul_le_mul_of_nonneg_left hsKK_ge hv1.hcex) (by have := hv1.hslo; positivity)
      (mul_le_mul_of_nonneg_left hv1.hslo_sD (by positivity))).trans ?_
    dsimp only [cSKK_i]
    exact (by memI_auto [four_pi_mul_const_lo_pos hv1.hslo_i] :
      MemI (valI st.expectation.upper * valI sKKHi_i / (4 * π * valI st.slo)) _).2
  -- Step B: Bilinear expansion of `(ck0 * K00 + ck1 * K11) / (4 * π * √D)`:
  let ck0 := valI ck0Iv.hi; let ck1 := valI ck1Iv.hi
  let N_m := ck0 * ((1 - a_m) / 2) + ck1 * ((1 - b_m) / 2)
  let f1_m := o1_m ^ 2 * vx_m; let f2_m := o2_m ^ 2 * vy_m
  let F_m := ck0 * f1_m + ck1 * f2_m
  have hf1M_m : MemI f1_m f1MIv := hf1MIv ▸ by memI_auto [hv3.ho1M, hv3.hvxM]
  have hf2M_m : MemI f2_m f2MIv := hf2MIv ▸ by memI_auto [hv3.ho2M, hv3.hvyM]
  let rectM_r := (N_m * invM_r - F_m * gM_r) / (4 * π)
  let cD_r := (F_m * gSl_r - N_m * cInv_r) / (4 * π)
  have hrectM_m : MemI rectM_r rectMIv := hrectMIv ▸ by
    rw [hck0Iv, hck1Iv, hf1MIv, hf2MIv]
    memI_auto [hv3.haM, hv3.hbM]
  have hcD_m : MemI cD_r cDIv := hcDIv ▸ by
    rw [hck0Iv, hck1Iv, hf1MIv, hf2MIv]
    memI_auto [hv3.haM, hv3.hbM]
  have hcoords := box_nonempty_coords ⟨ha, hcd, hr, h_o1, h_o2, ht⟩
  have hvxM_nn := half_one_add_boxMid_nonneg hv1.ha0 hcoords.1
  have hvyM_nn := half_one_add_boxMid_nonneg hv1.hb0 hcoords.2.1
  have hFm_nn : 0 ≤ F_m :=
    add_nonneg (mul_nonneg hck0_nn (mul_nonneg (sq_nonneg _) hvxM_nn))
      (mul_nonneg hck1_nn (mul_nonneg (sq_nonneg _) hvyM_nn))
  let N := ck0 * ((1 - pairSab u) / 2) + ck1 * ((1 - pairScd u) / 2)
  let F := ck0 * (pairO1 u ^ 2 * pairVx u) + ck1 * (pairO2 u ^ 2 * pairVy u)
  have hN_nn : 0 ≤ N :=
    add_nonneg (mul_nonneg hck0_nn (by linarith only [hrb_bo.2.1]))
      (mul_nonneg hck1_nn (by linarith only [hrb_bo.2.2.2.1]))
  have hKK_eq : (ck0 * pairK00 u + ck1 * pairK11 u) / (4 * π * √(pairD u)) =
      (N * (1 / √(pairD u)) - F * (1 / (pairD u * √(pairD u)))) / (4 * π) := by
    dsimp only [pairK00, pairK11, N, F]
    simp only [div_eq_mul_inv, mul_inv]; ring
  -- Symmetric remainder bounds for endpoints 0 (`a`, `o1`, `vx`) and 1 (`b`, `o2`, `vy`):
  have endpoint_rem {s s_m o o_m v v_m : ℝ} {dHi : Int} {oIv oMIv vIv fMIv : Cert.Ival}
      (hδ : |s - s_m| ≤ valI dHi) (ho : MemI o oIv) (hoM : MemI o_m oMIv)
      (hv : MemI v vIv) (hfM : MemI (o_m ^ 2 * v_m) fMIv) :
      let fVar := (Cert.ivAbs (Cert.ivSub (Cert.ivMul (Cert.ivSq oIv) vIv) fMIv)).hi
      let oSqVar := (Cert.ivAbs (Cert.ivSub (Cert.ivSq oIv) (Cert.ivSq oMIv))).hi
      let remIv := Cert.ivAdd
        (Cert.ivMul (Cert.ivDivInt (Cert.ivConst dHi) 2) (Cert.ivConst s3.dLMax))
        (Cert.ivAdd (Cert.ivMul (Cert.ivConst fVar) (Cert.ivConst s3.gVarMax))
          (Cert.ivMul (Cert.ivMul (Cert.ivDivInt (Cert.ivConst dHi) 2) (Cert.ivConst oSqVar))
            s3.gM))
      ∃ r : ℝ, MemI r remIv ∧
        stage4Rem (s - s_m) cInv_r (pairD u - boxMidD b)
          (o ^ 2 * v) (o_m ^ 2 * v_m) (1 / (pairD u * √(pairD u))) gM_r (o ^ 2) (o_m ^ 2) ≤ r := by
    intro fVar oSqVar remIv
    have hfVar : |o ^ 2 * v - o_m ^ 2 * v_m| ≤ valI fVar := (by memI_auto : MemI _ _).2
    have hoSqVar : |o ^ 2 - o_m ^ 2| ≤ valI oSqVar := (by memI_auto : MemI _ _).2
    exact ⟨_, by memI_auto, remainder_le hδ hdLMax_le hfVar hgVar_le hoSqVar hgM_nn⟩
  obtain ⟨r0, hrem0_m, hrem0_real⟩ := endpoint_rem hv3.hda.1 h_o1 hv3.ho1M hv1.hvx_m hf1M_m
  obtain ⟨r1, hrem1_m, hrem1_real⟩ := endpoint_rem hv3.hdb.1 h_o2 hv3.ho2M hv1.hvy_m hf2M_m
  have hbilin_m := memI_mul (memI_abs hcD_m)
    (memI_div_ofNat 4 (memI_mul (memI_const s3.daHi) (memI_const s3.dbHi)))
  have hremDiv_m := memI_divPos (memI_add (memI_mul hck0_m hrem0_m) (memI_mul hck1_m hrem1_m))
    memI_fourPi four_pi_lo_pos
  have hcD_bilin : cD_r * (δ_a * δ_b / 4) ≤ _ := (calc
    cD_r * (δ_a * δ_b / 4) ≤ |cD_r * (δ_a * δ_b / 4)| := le_abs_self _
    _ = |cD_r| * (|δ_a| * |δ_b| / 4) := by
      rw [abs_mul cD_r, abs_div (δ_a * δ_b), abs_mul δ_a,
        abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    _ ≤ |cD_r| * ((valI s3.daHi * valI s3.dbHi) / 4) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (mul_le_mul hv3.hda.1 hv3.hdb.1 (abs_nonneg _) ((abs_nonneg _).trans hv3.hda.1))
        (by norm_num)) (abs_nonneg _)).trans hbilin_m.2
  have hrect_expand := planarStage4_rect_expand hck0_nn hck1_nn hN_nn hFm_nn hgM_nn
    hvxM_nn hvyM_nn hsec_ineq htan_ineq hrem0_real hrem1_real hremDiv_m.2 hcD_bilin
  have hcurv_W : cEx_curv * W * (δ_1 ^ 2 + δ_2 ^ 2) ≤
      cEx_curv * valI cSKK_i * (δ_1 ^ 2 + δ_2 ^ 2) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW_mem.2 hcEx_curv_nn)
      (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hlin12 : (-(2 * (ck0 * (o1_m * (vx_m * gM_r)))) / (4 * π)) * δ_1 +
        (bK1_sl + cEx_sl1 * W) * δ_1 +
        (-(2 * (ck1 * (o2_m * (vy_m * gM_r)))) / (4 * π)) * δ_2 +
        (bK0_sl + cEx_sl2 * W) * δ_2 =
      (-(2 * (ck0 * (o1_m * (vx_m * gM_r)))) / (4 * π) + (bK1_sl + cEx_sl1 * W)) * δ_1 +
        (-(2 * (ck1 * (o2_m * (vy_m * gM_r)))) / (4 * π) + (bK0_sl + cEx_sl2 * W)) * δ_2 := by
    ring
  have hrect_le :=
    (div_le_div_of_nonneg_right hck_comb (by positivity : 0 ≤ 4 * π * √(pairD u))).trans
      (hKK_eq.trans_le hrect_expand)
  refine ⟨⟨ck0, ck1, rectM_r, cD_r, valI cSKK_i, invM_r, gM_r, cEx_sl1, cEx_sl2, cEx_curv,
    bK0_sl, bK1_sl, W,
    hck0_m, hck1_m, hrectM_m, hcD_m, hinvM_m, hgM_m,
    hbK0_sl_m, hbK1_sl_m, hcEx_sl1_m, hcEx_sl2_m, hcEx_curv_m,
    memI_const cSKK_i, hW_mem, ?_⟩⟩
  dsimp only
  rw [valI_add, valI_add, valI_add]
  dsimp only [vx_m, vy_m, δ_a, δ_b, δ_r, δ_1, δ_2, a_m, b_m, r_m, o1_m, o2_m]
    at hpc_md hrect_le hcurv_W hlin12
  linarith only [hpc_md, hrect_le, hcurv_W, hlin12]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem schurPenalty_nonneg {u : Fin 4 → E} {b : Cert.BoxI} {s3 : Cert.PlanarS3}
    (hadm : IsAdmissiblePair u) (hm : MemBox u b) (hv3 : PlanarS3Valid u b s3)
    {sig : Int} (hsig : sig = 1 ∨ sig = -1) {lam : Int} (hlam_nn : 0 ≤ valI lam)
    (hsr_of_pos : 0 < lam → 0 ≤ Cert.calcSchurRhsHi b sig) :
    0 ≤ (if Cert.iblt 0 lam then
        valI (Cert.ivMul (Cert.ivConst lam)
          (Cert.ivAdd (Cert.ivSub (Cert.ivAdd (Cert.ivDivInt (Cert.ivAdd s3.aM s3.bM) 2)
            (Cert.ivAdd (Cert.ivDivInt (Cert.ivScaleInt 3 s3.rM) 7)
              (Cert.ivDivInt (Cert.ivScaleInt (sig * 16) s3.tM) 35)))
            (Cert.ivConst Cert.c2I))
            (Cert.ivConst (if Cert.iblt 0 lam then Cert.calcSchurRhsHi b sig else 0)))).hi
        else 0) +
      valI lam * ((pairSab u - boxMid b.a0 b.a1) / 2 +
        (pairScd u - boxMid b.b0 b.b1) / 2 +
        3 / 7 * (pairRb u - boxMid b.r0 b.r1) +
        (sig : ℝ) * (16 / 35) * (pairTau u - boxMid b.t0 b.t1)) := by
  by_cases hl : Cert.iblt 0 lam = true
  · rw [if_true_eq hl, if_true_eq hl]
    have hmul := mul_nonneg hlam_nn
      (calcSchurRhsHi_sound hadm hm hsig (hsr_of_pos ((iblt_iff 0 lam).mp hl)))
    have hsplit : valI lam * ((pairSab u + pairScd u) / 2 + 3 / 7 * pairRb u +
        (sig : ℝ) * (16 / 35) * pairTau u - 1322905 / 1000000 +
        valI (Cert.calcSchurRhsHi b sig)) =
        valI lam * ((((boxMid b.a0 b.a1 + boxMid b.b0 b.b1) / 2 +
          (3 * boxMid b.r0 b.r1 / 7 + ((sig * 16 : Int) : ℝ) * boxMid b.t0 b.t1 / 35)) -
          valI Cert.c2I) + valI (Cert.calcSchurRhsHi b sig)) +
        valI lam * ((pairSab u - boxMid b.a0 b.a1) / 2 +
          (pairScd u - boxMid b.b0 b.b1) / 2 +
          3 / 7 * (pairRb u - boxMid b.r0 b.r1) +
          (sig : ℝ) * (16 / 35) * (pairTau u - boxMid b.t0 b.t1)) := by
      rw [valI_c2I]; push_cast; ring
    refine (hmul.trans_eq hsplit).trans (add_le_add ?_ le_rfl)
    exact (by memI_auto [hv3.haM, hv3.hbM, hv3.hrM, hv3.htM] : MemI _ _).2
  · rw [if_false_eq (Bool.eq_false_iff.mpr hl)]
    rw [Bool.not_eq_true, iblt_false_iff] at hl
    have hlam0 : valI lam = 0 := le_antisymm ((valI_mono hl).trans_eq valI_zero) hlam_nn
    rw [hlam0]; ring_nf; exact le_rfl

omit [BorelSpace E] in
private theorem planarStage5_sound {b : Cert.BoxI} {st : Cert.PlanarStep}
    {s1 : Cert.PlanarS1} {s3 : Cert.PlanarS3} {md : Cert.PlanarModel} {s4 : Cert.PlanarS4}
    (hs5 : Cert.planarStage5 b st s1 s3 md s4 = true)
    {u : Fin 4 → E} (hadm : IsAdmissiblePair u)
    (ho1 : 0 ≤ pairO1 u) (ho12 : pairO1 u ≤ pairO2 u) (hm : MemBox u b)
    (hv1 : PlanarS1Valid u b st s1) (hv3 : PlanarS3Valid u b s3)
    (hv4 : PlanarS4Valid u b s3 md s4) :
    pairCost u 0 ≤ 27735 / 100000 := by
  unfold Cert.planarStage5 at hs5
  split at hs5; · cases hs5
  rename_i s5a hs5a
  split at hs5; · cases hs5
  rename_i s5b hs5b
  split at hs5; · cases hs5
  rename_i s5c hs5c
  simp only [bindIval_eq, bindInt_eq, ible_iff] at hs5
  rcases s5a with ⟨schPenHi, starMHi, saM, sbM⟩
  unfold Cert.planarStage5a at hs5a
  simp only [bindIval_eq, bindInt_eq] at hs5a
  have g_sch : ((Cert.iblt 0 st.lam &&
      Cert.iblt (if Cert.iblt 0 st.lam then Cert.calcSchurRhsHi b 1 else 0) 0) ||
    (Cert.iblt 0 st.lamM &&
      Cert.iblt (if Cert.iblt 0 st.lamM then Cert.calcSchurRhsHi b (-1) else 0) 0)) = false := by
    by_contra h; rw [Bool.not_eq_false] at h; rw [if_true_eq h] at hs5a; cases hs5a
  rw [if_false_eq g_sch] at hs5a
  simp only [Option.some.injEq, Cert.PlanarS5a.mk.injEq] at hs5a
  obtain ⟨hschPenHi, hstarMHi, hsaM, hsbM⟩ := hs5a
  rcases s5b with ⟨crossMHi, c2Min, slc0, slc1, slc2, slc3⟩
  unfold Cert.planarStage5b at hs5b
  split at hs5b; · cases hs5b
  rename_i sb1 hsb1
  simp only [bindIval_eq, bindInt_eq, Option.some.injEq, Cert.PlanarS5b.mk.injEq] at hs5b
  obtain ⟨hcrossMHi, hc2Min, hslc0, hslc1, hslc2, hslc3⟩ := hs5b
  rcases sb1 with ⟨sacM, sbdM, sadM, sbcM, crossMHi'⟩
  unfold Cert.planarStage5b1 at hsb1
  simp only [bindIval_eq, bindInt_eq, Option.some.injEq, Cert.PlanarS5b1.mk.injEq] at hsb1
  obtain ⟨hsacM, hsbdM, hsadM, hsbcM, hcrossMHi'⟩ := hsb1
  rcases s5c with ⟨slA, slB, slR, slO1, slO2, slT⟩
  unfold Cert.planarStage5c at hs5c
  simp only [bindIval_eq, Option.some.injEq, Cert.PlanarS5c.mk.injEq] at hs5c
  obtain ⟨hslA, hslB, hslR, hslO1, hslO2, hslT⟩ := hs5c
  dsimp only at hs5
  obtain ⟨ck0, ck1, rectM_r, cD_r, cSKK_r, invM_r, gM_r, cEx_sl1, cEx_sl2, cEx_curv,
    bK0_sl, bK1_sl, W, hck0_m, hck1_m, hrectM_m, hcD_m, hinvM_m, hgM_m,
    hbK0_sl_m, hbK1_sl_m, hcEx_sl1_m, hcEx_sl2_m, hcEx_curv_m,
    hcSKKHi_m, hW_mem, hpc_s4⟩ := hv4.hm
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, he02, he13, he03, he12, _⟩ :=
    admissiblePair_root_bounds hadm ho1 ho12
  set a_m := boxMid b.a0 b.a1; set b_m := boxMid b.b0 b.b1; set r_m := boxMid b.r0 b.r1
  set o1_m := boxMid b.o10 b.o11; set o2_m := boxMid b.o20 b.o21; set t_m := boxMid b.t0 b.t1
  set δ_a := pairSab u - a_m; set δ_b := pairScd u - b_m; set δ_r := pairRb u - r_m
  set δ_1 := pairO1 u - o1_m; set δ_2 := pairO2 u - o2_m; set δ_t := pairTau u - t_m
  let vx_m := (1 + a_m) / 2; let vy_m := (1 + b_m) / 2
  -- Step C: Schur Lagrange penalties `schP` and `schM` (`planarStage5a`):
  simp only [Bool.or_eq_false_iff, Bool.and_eq_false_imp, iblt_iff, iblt_false_iff] at g_sch
  have hschP := schurPenalty_nonneg hadm hm hv3 (Or.inl rfl) hv1.hlam
    (fun h => by simpa only [h, ↓reduceIte] using g_sch.1 h)
  have hschM := schurPenalty_nonneg hadm hm hv3 (Or.inr rfl) hv1.hlamM
    (fun h => by simpa only [h, ↓reduceIte] using g_sch.2 h)
  simp only [Int.cast_one, Int.cast_neg, one_mul, neg_mul, sub_eq_add_neg] at hschP hschM
  have hsch_nn : 0 ≤ valI schPenHi +
      valI st.lam * (δ_a / 2 + δ_b / 2 + 3 / 7 * δ_r + 16 / 35 * δ_t) +
      valI st.lamM * (δ_a / 2 + δ_b / 2 + 3 / 7 * δ_r + -(16 / 35 * δ_t)) := by
    rw [← hschPenHi, valI_add, valI_ite, valI_ite]
    change 0 ≤ (if Cert.iblt 0 st.lam then _ else 0) +
      valI st.lam * (δ_a / 2 + δ_b / 2 + 3 / 7 * δ_r + 16 / 35 * δ_t) at hschP
    change 0 ≤ (if Cert.iblt 0 st.lamM then _ else 0) +
      valI st.lamM * (δ_a / 2 + δ_b / 2 + 3 / 7 * δ_r + -(16 / 35 * δ_t)) at hschM
    linarith only [hschP, hschM]
  -- Step D: Star and cross Taylor expansions (`planarStage5a`, `planarStage5b`):
  have quad_taylor_le {q : Cert.QuadI} {c2b : Int} {x : ℝ} (m : ℝ)
      (hq : arccos x ≤ quadEval q x) (hc : c2b ≤ q.c2) :
      arccos x ≤ quadEval q m - quadSlope q m * (x - m) - valI c2b * (x - m) ^ 2 := by
    have ht := hq.trans_eq (quadEval_taylor q x m)
    have hsq := mul_le_mul_of_nonneg_right (valI_mono hc) (sq_nonneg (x - m))
    unfold valI at hsq ⊢; linarith only [ht, hsq]
  have hstar_hi : (quadEval s1.qa a_m + quadEval s1.qb b_m) / (2 * π) ≤ valI starMHi :=
    hstarMHi ▸ (by memI_auto [hv3.haM, hv3.hbM] : MemI _ _).2
  have hstar_exp : (arccos ⟪u 0, u 1⟫ + arccos ⟪u 2, u 3⟫) / (2 * π) ≤
      valI starMHi +
      (-quadSlope s1.qa a_m / (2 * π)) * δ_a - (valI s1.qa.c2 / (2 * π)) * δ_a ^ 2 +
      (-quadSlope s1.qb b_m / (2 * π)) * δ_b - (valI s1.qb.c2 / (2 * π)) * δ_b ^ 2 := by
    have hsum : arccos ⟪u 0, u 1⟫ + arccos ⟪u 2, u 3⟫ ≤
        (quadEval s1.qa a_m - quadSlope s1.qa a_m * δ_a - valI s1.qa.c2 * δ_a ^ 2) +
        (quadEval s1.qb b_m - quadSlope s1.qb b_m * δ_b - valI s1.qb.c2 * δ_b ^ 2) :=
      add_le_add (quad_taylor_le a_m hv1.hqa.2 le_rfl) (quad_taylor_le b_m hv1.hqb.2 le_rfl)
    have hdiv := div_le_div_of_nonneg_right hsum (mul_nonneg zero_le_two pi_pos.le)
    have hrew : ((quadEval s1.qa a_m - quadSlope s1.qa a_m * δ_a - valI s1.qa.c2 * δ_a ^ 2) +
          (quadEval s1.qb b_m - quadSlope s1.qb b_m * δ_b - valI s1.qb.c2 * δ_b ^ 2)) / (2 * π) =
        (quadEval s1.qa a_m + quadEval s1.qb b_m) / (2 * π) +
        (-quadSlope s1.qa a_m / (2 * π)) * δ_a - (valI s1.qa.c2 / (2 * π)) * δ_a ^ 2 +
        (-quadSlope s1.qb b_m / (2 * π)) * δ_b - (valI s1.qb.c2 / (2 * π)) * δ_b ^ 2 := by ring
    linarith only [hdiv, hrew, hstar_hi]
  let sac_m := (r_m + o1_m) + (o2_m + t_m)
  let sbd_m := (r_m - o1_m) + (t_m - o2_m)
  let sad_m := (r_m + o1_m) - (o2_m + t_m)
  let sbc_m := (r_m - o1_m) - (t_m - o2_m)
  have hsacM_m : MemI sac_m sacM := hsacM ▸ by memI_auto [hv3.hrM, hv3.ho1M, hv3.ho2M, hv3.htM]
  have hsbdM_m : MemI sbd_m sbdM := hsbdM ▸ by memI_auto [hv3.hrM, hv3.ho1M, hv3.ho2M, hv3.htM]
  have hsadM_m : MemI sad_m sadM := hsadM ▸ by memI_auto [hv3.hrM, hv3.ho1M, hv3.ho2M, hv3.htM]
  have hsbcM_m : MemI sbc_m sbcM := hsbcM ▸ by memI_auto [hv3.hrM, hv3.ho1M, hv3.ho2M, hv3.htM]
  have hcross_hi : ((quadEval s1.qc0 sac_m + quadEval s1.qc1 sbd_m) +
      (quadEval s1.qc2 sad_m + quadEval s1.qc3 sbc_m)) / (4 * π) ≤ valI crossMHi :=
    hcrossMHi ▸ hcrossMHi' ▸ (by rw [hsacM, hsbdM, hsadM, hsbcM]; memI_auto : MemI _ _).2
  obtain ⟨hc2_0, hc2_1, hc2_2, hc2_3⟩ := hc2Min ▸ imin4_le s1.qc0.c2 s1.qc1.c2 s1.qc2.c2 s1.qc3.c2
  let sl0 := quadSlope s1.qc0 sac_m; let sl1 := quadSlope s1.qc1 sbd_m
  let sl2 := quadSlope s1.qc2 sad_m; let sl3 := quadSlope s1.qc3 sbc_m
  let cR := ((sl0 + sl1) + (sl2 + sl3)) / (4 * π)
  let cO1 := ((sl0 - sl1) + (sl2 - sl3)) / (4 * π)
  let cO2 := ((sl0 - sl1) - (sl2 - sl3)) / (4 * π)
  let cT := ((sl0 + sl1) - (sl2 + sl3)) / (4 * π)
  have hcross_exp : (arccos ⟪u 0, u 2⟫ + arccos ⟪u 1, u 3⟫ +
      arccos ⟪u 0, u 3⟫ + arccos ⟪u 1, u 2⟫) / (4 * π) ≤
      valI crossMHi +
      (-cR) * δ_r + (-cO1) * δ_1 + (-cO2) * δ_2 + (-cT) * δ_t -
      (valI c2Min / π) * (δ_r ^ 2 + δ_1 ^ 2 + δ_2 ^ 2 + δ_t ^ 2) := by
    have hsum_le : arccos ⟪u 0, u 2⟫ + arccos ⟪u 1, u 3⟫ +
        arccos ⟪u 0, u 3⟫ + arccos ⟪u 1, u 2⟫ ≤
        ((quadEval s1.qc0 sac_m + quadEval s1.qc1 sbd_m) +
          (quadEval s1.qc2 sad_m + quadEval s1.qc3 sbc_m)) -
        sl0 * (⟪u 0, u 2⟫ - sac_m) - sl1 * (⟪u 1, u 3⟫ - sbd_m) -
        sl2 * (⟪u 0, u 3⟫ - sad_m) - sl3 * (⟪u 1, u 2⟫ - sbc_m) -
        valI c2Min * ((⟪u 0, u 2⟫ - sac_m) ^ 2 + (⟪u 1, u 3⟫ - sbd_m) ^ 2 +
          (⟪u 0, u 3⟫ - sad_m) ^ 2 + (⟪u 1, u 2⟫ - sbc_m) ^ 2) := by
      linarith only [quad_taylor_le sac_m hv1.hqc0.2 hc2_0, quad_taylor_le sbd_m hv1.hqc1.2 hc2_1,
        quad_taylor_le sad_m hv1.hqc2.2 hc2_2, quad_taylor_le sbc_m hv1.hqc3.2 hc2_3]
    have hdiv : (arccos ⟪u 0, u 2⟫ + arccos ⟪u 1, u 3⟫ +
        arccos ⟪u 0, u 3⟫ + arccos ⟪u 1, u 2⟫) / (4 * π) ≤
        ((quadEval s1.qc0 sac_m + quadEval s1.qc1 sbd_m) +
          (quadEval s1.qc2 sad_m + quadEval s1.qc3 sbc_m)) / (4 * π) +
        (-cR) * δ_r + (-cO1) * δ_1 + (-cO2) * δ_2 + (-cT) * δ_t -
        (valI c2Min / π) * (δ_r ^ 2 + δ_1 ^ 2 + δ_2 ^ 2 + δ_t ^ 2) := by
      refine (div_le_div_of_nonneg_right hsum_le (mul_nonneg zero_le_four pi_pos.le)).trans_eq ?_
      rw [he02, he13, he03, he12]
      dsimp only [cR, cO1, cO2, cT, sac_m, sbd_m, sad_m, sbc_m, δ_r, δ_1, δ_2, δ_t]
      simp only [div_eq_mul_inv, mul_inv]; ring
    linarith only [hdiv, hcross_hi]
  -- Step E: 6-coordinate `bound1dIv_sound` applications (`planarStage5c`, `planarStage5`):
  have hsaM_m : MemI (quadSlope s1.qa a_m) saM := hsaM ▸ memI_qslope s1.qa hv3.haM
  have hsbM_m : MemI (quadSlope s1.qb b_m) sbM := hsbM ▸ memI_qslope s1.qb hv3.hbM
  have hsl0_m : MemI sl0 slc0 := hslc0 ▸ memI_qslope s1.qc0 hsacM_m
  have hsl1_m : MemI sl1 slc1 := hslc1 ▸ memI_qslope s1.qc1 hsbdM_m
  have hsl2_m : MemI sl2 slc2 := hslc2 ▸ memI_qslope s1.qc2 hsadM_m
  have hsl3_m : MemI sl3 slc3 := hslc3 ▸ memI_qslope s1.qc3 hsbcM_m
  have hlamSum_m : MemI (valI st.lam + valI st.lamM) (Cert.ivConst (st.lam + st.lamM)) := by
    simpa only [valI_add] using memI_const (st.lam + st.lamM)
  have hlamDiff_m : MemI (valI st.lam - valI st.lamM) (Cert.ivConst (st.lam - st.lamM)) := by
    simpa only [valI_sub] using memI_const (st.lam - st.lamM)
  let sA := (ck0 * invM_r + (ck0 * o1_m ^ 2) * gM_r) / 2 / (4 * π)
  let sB := (ck1 * invM_r + (ck1 * o2_m ^ 2) * gM_r) / 2 / (4 * π)
  let sO1 := 2 * (ck0 * (o1_m * (vx_m * gM_r))) / (4 * π)
  let sO2 := 2 * (ck1 * (o2_m * (vy_m * gM_r))) / (4 * π)
  let slA_r := -(quadSlope s1.qa a_m / (2 * π)) +
    (-sA + (cD_r * (vy_m / 2) + (valI st.lam + valI st.lamM) / 2))
  let slB_r := -(quadSlope s1.qb b_m / (2 * π)) +
    (-sB + (cD_r * (vx_m / 2) + (valI st.lam + valI st.lamM) / 2))
  let slR_r := -cR - 2 * (cD_r * r_m) + 3 * (valI st.lam + valI st.lamM) / 7
  let slO1_r := -cO1 - sO1 + (bK1_sl + cEx_sl1 * W)
  let slO2_r := -cO2 - sO2 + (bK0_sl + cEx_sl2 * W)
  let slT_r := -cT + 16 * (valI st.lam - valI st.lamM) / 35
  have hc2Pi_m := memI_divPos (memI_const c2Min) memI_pi pi_lo_pos
  have haO_m := memI_sub hc2Pi_m (memI_mul hcEx_curv_m hcSKKHi_m)
  have hmDa := bound1dIv_sound (hslA ▸ by memI_auto [hv3.ho1M, hv3.hvyM] : MemI slA_r slA)
    (memI_divPos (memI_const s1.qa.c2) memI_twoPi two_pi_lo_pos)
    hv3.hda.1 hv3.hda.2
  have hmDb := bound1dIv_sound (hslB ▸ by memI_auto [hv3.ho2M, hv3.hvxM] : MemI slB_r slB)
    (memI_divPos (memI_const s1.qb.c2) memI_twoPi two_pi_lo_pos)
    hv3.hdb.1 hv3.hdb.2
  have hmDr := bound1dIv_sound (hslR ▸ by memI_auto [hv3.hrM] : MemI slR_r slR)
    (memI_add hc2Pi_m hcD_m) hv3.hdr.1 hv3.hdr.2
  have hmDo1 := bound1dIv_sound (hslO1 ▸ by memI_auto [hv3.ho1M, hv3.hvxM] : MemI slO1_r slO1)
    haO_m hv3.hdo1.1 hv3.hdo1.2
  have hmDo2 := bound1dIv_sound (hslO2 ▸ by memI_auto [hv3.ho2M, hv3.hvyM] : MemI slO2_r slO2)
    haO_m hv3.hdo2.1 hv3.hdo2.2
  have hmDt := bound1dIv_sound (hslT ▸ by memI_auto : MemI slT_r slT)
    hc2Pi_m hv3.hdt.1 hv3.hdt.2
  have htot_le := (valI_mono hs5).trans_eq valI_targetI
  repeat rw [valI_add] at htot_le
  have hcomb :
      ((-quadSlope s1.qa a_m / (2 * π) * δ_a - valI s1.qa.c2 / (2 * π) * δ_a ^ 2 +
          -quadSlope s1.qb b_m / (2 * π) * δ_b - valI s1.qb.c2 / (2 * π) * δ_b ^ 2) +
        (-cR * δ_r + -cO1 * δ_1 + -cO2 * δ_2 + -cT * δ_t -
          (valI c2Min / π) * (δ_r ^ 2 + δ_1 ^ 2 + δ_2 ^ 2 + δ_t ^ 2)) +
        ((-sA + cD_r * (vy_m / 2)) * δ_a + (-sB + cD_r * (vx_m / 2)) * δ_b +
          (-(2 * (cD_r * r_m))) * δ_r - cD_r * δ_r ^ 2 +
          (-sO1 + (bK1_sl + cEx_sl1 * W)) * δ_1 + (-sO2 + (bK0_sl + cEx_sl2 * W)) * δ_2 +
          cEx_curv * cSKK_r * (δ_1 ^ 2 + δ_2 ^ 2)) +
        valI st.lam * (δ_a / 2 + δ_b / 2 + 3 / 7 * δ_r + 16 / 35 * δ_t) +
        valI st.lamM * (δ_a / 2 + δ_b / 2 + 3 / 7 * δ_r + -(16 / 35 * δ_t))) =
      (slA_r * δ_a - (valI s1.qa.c2 / (2 * π)) * δ_a ^ 2) +
      (slB_r * δ_b - (valI s1.qb.c2 / (2 * π)) * δ_b ^ 2) +
      (slR_r * δ_r - (valI c2Min / π + cD_r) * δ_r ^ 2) +
      (slO1_r * δ_1 - (valI c2Min / π - cEx_curv * cSKK_r) * δ_1 ^ 2) +
      (slO2_r * δ_2 - (valI c2Min / π - cEx_curv * cSKK_r) * δ_2 ^ 2) +
      (slT_r * δ_t - (valI c2Min / π) * δ_t ^ 2) := by
    dsimp only [slA_r, slB_r, slR_r, slO1_r, slO2_r, slT_r]; ring
  have hpc_s4' : pairCost u 0 ≤
      (arccos ⟪u 0, u 1⟫ + arccos ⟪u 2, u 3⟫) / (2 * π) +
      (arccos ⟪u 0, u 2⟫ + arccos ⟪u 1, u 3⟫ + arccos ⟪u 0, u 3⟫ + arccos ⟪u 1, u 2⟫) / (4 * π) +
      rectM_r + valI s4.remBilin +
      (-sA + cD_r * (vy_m / 2)) * δ_a + (-sB + cD_r * (vx_m / 2)) * δ_b +
      (-(2 * (cD_r * r_m))) * δ_r - cD_r * δ_r ^ 2 +
      (-sO1 + (bK1_sl + cEx_sl1 * W)) * δ_1 + (-sO2 + (bK0_sl + cEx_sl2 * W)) * δ_2 +
      cEx_curv * cSKK_r * (δ_1 ^ 2 + δ_2 ^ 2) := by
    simpa only [sA, sB, sO1, sO2, vx_m, vy_m, neg_div] using hpc_s4
  linarith only [hpc_s4', hstar_exp, hcross_exp, hrectM_m.2, hsch_nn,
    hmDa, hmDb, hmDr, hmDo1, hmDo2, hmDt, htot_le, hcomb]

private theorem chkPlanar_sound {b : Cert.BoxI} {st : Cert.PlanarStep}
    (hok : Cert.chkPlanar b st = true) : BoxValid (E := E) b := by
  intro u hadm ho1 ho12 hm
  unfold Cert.chkPlanar at hok
  split at hok; · cases hok
  rename_i s1 hs1
  split at hok; · cases hok
  rename_i s2 hs2
  split at hok; · cases hok
  rename_i s3 hs3
  split at hok; · cases hok
  rename_i md hmd
  split at hok; · cases hok
  rename_i s4 hs4
  have hv1 := planarStage1_sound hs1 hadm ho1 ho12 hm
  have hv2 := planarStage2_sound hs2 hadm ho1 ho12 hm hv1
  have hv3 := planarStage3_sound hs3 hm hv1
  have hvmd := planarStageModel_sound hmd hadm ho1 ho12 hm hv1 hv2 hv3
  have hv4 := planarStage4_sound hs4 hadm ho1 ho12 hm hv1 hv3 hvmd
  exact planarStage5_sound hok hadm ho1 ho12 hm hv1 hv3 hv4

/-! ### Part 4: Subdivision proof soundness and `pairCost_le` -/
omit [BorelSpace E] in
private theorem splitBox_sound {b : Cert.BoxI} (d : Nat) (m : Int)
    (hL : BoxValid (E := E) (Cert.splitBox b d m).1)
    (hR : BoxValid (E := E) (Cert.splitBox b d m).2) :
    BoxValid (E := E) b := by
  intro u hadm ho1 ho12 ⟨ha, hcd, hr, h_o1, h_o2, ht⟩
  have hcut {x : ℝ} {lo hi : Int} (h : MemI x ⟨lo, hi⟩) : MemI x ⟨lo, m⟩ ∨ MemI x ⟨m, hi⟩ :=
    (le_total x (valI m)).imp (fun h1 => ⟨h.1, h1⟩) (fun h1 => ⟨h1, h.2⟩)
  unfold Cert.splitBox at hL hR
  match d with
  | 0 => rcases hcut ha with h | h <;>
      [exact hL u hadm ho1 ho12 ⟨h, hcd, hr, h_o1, h_o2, ht⟩;
       exact hR u hadm ho1 ho12 ⟨h, hcd, hr, h_o1, h_o2, ht⟩]
  | 1 => rcases hcut hcd with h | h <;>
      [exact hL u hadm ho1 ho12 ⟨ha, h, hr, h_o1, h_o2, ht⟩;
       exact hR u hadm ho1 ho12 ⟨ha, h, hr, h_o1, h_o2, ht⟩]
  | 2 => rcases hcut hr with h | h <;>
      [exact hL u hadm ho1 ho12 ⟨ha, hcd, h, h_o1, h_o2, ht⟩;
       exact hR u hadm ho1 ho12 ⟨ha, hcd, h, h_o1, h_o2, ht⟩]
  | 3 => rcases hcut h_o1 with h | h <;>
      [exact hL u hadm ho1 ho12 ⟨ha, hcd, hr, h, h_o2, ht⟩;
       exact hR u hadm ho1 ho12 ⟨ha, hcd, hr, h, h_o2, ht⟩]
  | 4 => rcases hcut h_o2 with h | h <;>
      [exact hL u hadm ho1 ho12 ⟨ha, hcd, hr, h_o1, h, ht⟩;
       exact hR u hadm ho1 ho12 ⟨ha, hcd, hr, h_o1, h, ht⟩]
  | _ + 5 => rcases hcut ht with h | h <;>
      [exact hL u hadm ho1 ho12 ⟨ha, hcd, hr, h_o1, h_o2, h⟩;
       exact hR u hadm ho1 ho12 ⟨ha, hcd, hr, h_o1, h_o2, h⟩]

private theorem stepBox_sound {subs : List Cert.BoxI}
    (hsubs : ∀ c ∈ subs, BoxValid (E := E) c) {s : Cert.Step} {b : Cert.BoxI}
    {opened : List Cert.BoxI} (h : Cert.stepBox subs s b = some opened)
    (hopen : ∀ c ∈ opened, BoxValid (E := E) c) : BoxValid (E := E) b := by
  have hsplit {d : Nat} {m : Int} (h : Cert.splitStep b d m = some opened) :
      BoxValid (E := E) b := by
    by_cases hempty : Cert.isEmptyBox b = true
    · exact boxValid_of_isEmptyBox hempty
    · cases hs : Cert.splitBox b d m with
      | mk bl br =>
        simp only [Cert.splitStep, hempty, hs, evalBox_eq, Bool.false_eq_true, ite_false,
          Option.some.injEq] at h
        subst h
        exact splitBox_sound d m (hs ▸ hopen bl (by simp)) (hs ▸ hopen br (by simp))
  have hclose {ok : Bool} (h : Cert.closeIf ok = some opened) : ok = true := by
    unfold Cert.closeIf at h
    split_ifs at h with hok
    exact hok
  cases s with
  | clamp =>
    cases hc : Cert.clampBox b with
    | none => simp [Cert.stepBox, hc] at h
    | some cur =>
      simp only [Cert.stepBox, hc, Option.some.injEq] at h
      subst h
      exact fun u hadm ho1 ho12 hm =>
        hopen cur (by simp) u hadm ho1 ho12 (clampBox_sound hc hadm ho1 ho12 hm)
  | split d => exact hsplit (by simpa only [Cert.stepBox, bindInt_eq] using h)
  | splitAt d m => exact hsplit h
  | empty => exact boxValid_of_isEmptyBox (hclose h)
  | schur sigPos => exact chkSchur_sound (Bool.and_eq_true_iff.mp (hclose h)).2
  | gram => exact chkGram_sound (Bool.and_eq_true_iff.mp (hclose h)).2
  | shep mode ia ib ic0 ic1 ic2 ic3 =>
    exact chkShep_sound (Bool.and_eq_true_iff.mp (hclose h)).2
  | ext kind ia ib ic0 ic1 ic2 ic3 lam lamM rxy =>
    exact chkPlanar_sound (Bool.and_eq_true_iff.mp (hclose h)).2
  | int kind ia ib ic0 ic1 ic2 ic3 lam lamM rxy =>
    exact chkPlanar_sound (Bool.and_eq_true_iff.mp (hclose h)).2
  | planar p => exact chkPlanar_sound (Bool.and_eq_true_iff.mp (hclose h)).2
  | sub idx =>
    cases hl : subs[idx]? with
    | none => simp [Cert.stepBox, hl] at h
    | some target =>
      have heq : b = target :=
        (boxEq_iff _ _).mp (hclose (by simpa only [Cert.stepBox, hl] using h))
      exact heq ▸ hsubs target (List.mem_of_getElem? hl)

private theorem runSteps_sound {subs : List Cert.BoxI}
    (hsubs : ∀ c ∈ subs, BoxValid (E := E) c) :
    ∀ (steps : List Cert.Step) (stack : List Cert.BoxI),
      Cert.runSteps subs steps stack = true → ∀ b ∈ stack, BoxValid (E := E) b
  | [], [], _, _, hb => nomatch hb
  | [], _ :: _, h, _, _ => nomatch h
  | _ :: _, [], _, _, hb => nomatch hb
  | s :: steps, b :: stack, h, c, hc => by
    cases hs : Cert.stepBox subs s b with
    | none => simp [Cert.runSteps, hs] at h
    | some opened =>
      have ih := runSteps_sound hsubs steps (opened ++ stack)
        (by simpa only [Cert.runSteps, hs] using h)
      rcases List.mem_cons.mp hc with rfl | hc
      · exact stepBox_sound hsubs hs fun c hc => ih c (List.mem_append_left _ hc)
      · exact ih c (List.mem_append_right _ hc)

private theorem boxValid_of_certified {b : Cert.BoxI} (hc : Cert.Certified b) :
    BoxValid (E := E) b := by
  induction hc with
  | run _ steps h ih => exact runSteps_sound ih steps _ h _ List.mem_cons_self

/-- **Zero-threshold matched-pair Gaussian majorant.** Any admissible `4`-tuple of unit vectors has
zero-threshold matched-pair cost at most `27735 / 100000`. -/
theorem pairCost_zero_le {u : Fin 4 → E} (h : IsAdmissiblePair u) :
    pairCost u 0 ≤ 27735 / 100000 := by
  obtain ⟨v, hv_adm, hcost_eq, ho1, ho12⟩ := exists_admissiblePair_wlog h
  rw [hcost_eq]
  obtain ⟨ha0, ha1, hb0, hb1, hr0, hr1, ho10, ho11, ho20, ho21, ht0, ht1, _⟩ :=
    admissiblePair_root_bounds hv_adm ho1 ho12
  have hsmin : valI Cert.sminI = 94280000 / 100000000 := by unfold valI Cert.sminI; norm_num
  have hmaxo : valI Cert.maxoI = 10001000 / 100000000 := by unfold valI Cert.maxoI; norm_num
  have hnmaxo : valI (-Cert.maxoI) = -(10001000 / 100000000) := by rw [valI_neg_int, hmaxo]
  exact boxValid_of_certified Cert.rootBoxI_certified v hv_adm ho1 ho12
    ⟨⟨hsmin.le.trans ha0, ha1.trans valI_certScale.ge⟩,
     ⟨hsmin.le.trans hb0, hb1.trans valI_certScale.ge⟩,
     ⟨valI_cminI.le.trans hr0, hr1.trans valI_certScale.ge⟩,
     ⟨valI_zero.le.trans ho10, ho11.trans hmaxo.ge⟩,
     ⟨valI_zero.le.trans ho20, ho21.trans hmaxo.ge⟩,
     ⟨hnmaxo.le.trans ht0, ht1.trans hmaxo.ge⟩⟩

/-- **All-threshold matched-pair Gaussian majorant.** Any admissible `4`-tuple of unit vectors has
matched-pair cost at most `27735 / 100000` at every threshold `t : ℝ`. -/
theorem pairCost_le {u : Fin 4 → E} (h : IsAdmissiblePair u) (t : ℝ) :
    pairCost u t ≤ 27735 / 100000 :=
  (pairCost_le_zero h.1 t).trans (pairCost_zero_le h)

end Space

end Cslib.Circuits.Frontier.Gaussian.PairBound
