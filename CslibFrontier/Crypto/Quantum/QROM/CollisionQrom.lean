/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Quantum.QROM.CompressedOracle
import CslibFrontier.Crypto.Quantum.QROM.PreimageQrom
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# QROM Collision-Resistance Bounds via Zhandry's Compressed Oracle

Derives concrete collision-resistance bounds in the Quantum Random Oracle Model (QROM) from
Zhandry's compressed standard oracle (`CslibFrontier.Crypto.Quantum.QROM.CompressedOracle`) and the
bad/good database splitting lemma (`qrom_bad_good_split_bound` in
`CslibFrontier.Crypto.Quantum.QROM.PreimageQrom`):

Any `q`-query quantum algorithm (`QuantumOracleAlg`: fixed query count `q`, additive XOR oracle
`addStep`, finite domain `ι`, finite `[AddCommGroup Y]`, subnormalized initial state `‖A.init‖ ≤ 1`)
finds distinct colliding inputs `x₁ ≠ x₂` with `H x₁ = H x₂` with probability at most
`6 * (q * √q + 2)² / |Y| ≤ (12 * q³ + 48) / |Y|`. This asymptotic `O(q³ / |Y|)` QROM lower bound
(proved via Zhandry's compressed-oracle method [Zhandry2019]) matches the `O(|Y|^{1/3})` quantum
collision-finding algorithm of Brassard, Høyer, and Tapp [BHT1998]. These are unverified-locator
compressed-oracle bounds (whose explicit constants differ from `[Zhandry2019]`'s exact constant)
without a `register_result` entry pending independent source verification.

## Main results

* `Cslib.Crypto.QROM.qrom_collision_bound`: `6 * (q * √q + 2)² / |Y|` QROM collision bound.
* `Cslib.Crypto.QROM.qrom_collision_bound_cubic`: `(12 * q³ + 48) / |Y|` cubic corollary.

## References

* [M. Zhandry, *How to Record Quantum Queries, and Applications to Quantum
  Indifferentiability*][Zhandry2019], CRYPTO 2019 (locator not verified).
* [G. Brassard, P. Høyer, A. Tapp, *Quantum Cryptanalysis of Hash and Claw-Free
  Functions*][BHT1998], LATIN 1998, LNCS 1380, pp. 163–169 (matching quantum algorithm;
  locator not verified).
-/

public section

namespace Cslib.Crypto.QROM

open Finset Cslib Cslib.Quantum
open scoped BigOperators

section Collision

private theorem inner_ket_eq_ofLp {κ : Type*} [Fintype κ] [DecidableEq κ]
    (x : κ) (v : EuclideanSpace ℂ κ) :
    inner ℂ (ket x) v = v.ofLp x := by
  rw [PiLp.inner_apply, sum_eq_single x
    (fun d _ hd => by simp only [ket_apply, hd, ↓reduceIte, inner_zero_left])
    (fun h' => absurd (mem_univ x) h')]
  simp only [ket_apply, ↓reduceIte, RCLike.inner_apply', map_one, one_mul]

private theorem decompList_comm_projOutcomes {ι Y W : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype Y] [DecidableEq Y] [Fintype W] [Nonempty Y]
    (l : List ι) (P : (ι × Y × W) × OracleDB ι Y → Prop) [DecidablePred P]
    (hinv : ∀ z ∈ l, ∀ a D d, P (a, Function.update D z d) ↔ P (a, D))
    (ψ : JointState ι Y W) :
    projOutcomes P (decompList l ψ) = decompList l (projOutcomes P ψ) := by
  have hslot (z : ι) (hz : ∀ a D d, P (a, Function.update D z d) ↔ P (a, D))
      (φ : JointState ι Y W) :
      projOutcomes P (decompSlot z φ) = decompSlot z (projOutcomes P φ) := by
    ext ⟨a, D⟩
    rw [projOutcomes_apply, decompSlot_apply, decompSlot_apply]
    by_cases hP : P (a, D)
    · simp only [hP, ↓reduceIte]
      refine congrArg (fun v => (localDecomp Y v).ofLp (D z)) ?_
      ext d
      simp only [projOutcomes_apply, (hz a D d).mpr hP, ↓reduceIte]
    · simp only [hP, ↓reduceIte]
      have hzero : (WithLp.toLp 2 fun d : Option Y =>
          (projOutcomes P φ).ofLp (a, Function.update D z d)) = 0 := by
        ext d
        have hd : ¬ P (a, Function.update D z d) := fun h => hP ((hz a D d).mp h)
        simp only [projOutcomes_apply, hd, ↓reduceIte, WithLp.ofLp_zero, Pi.zero_apply]
      rw [hzero, map_zero]
      rfl
  induction l generalizing ψ with
  | nil => rw [decompList_nil, decompList_nil]
  | cons z zs ih =>
    simp only [decompList_cons]
    rw [ih (fun w hw => hinv w (List.mem_cons_of_mem z hw)),
      hslot z (hinv z (List.mem_cons_self ..))]

private def BadColl {ι Y : Type*} (D : OracleDB ι Y) : Prop :=
  ∃ x₁ x₂ : ι, x₁ ≠ x₂ ∧ ∃ y : Y, D x₁ = some y ∧ D x₂ = some y

private def HitColl {ι Y W : Type*} (outX₁ outX₂ : ι × Y × W → ι)
    (p : (ι × Y × W) × OracleDB ι Y) : Prop :=
  outX₁ p.1 ≠ outX₂ p.1 ∧ ∃ y : Y, p.2 (outX₁ p.1) = some y ∧ p.2 (outX₂ p.1) = some y

private theorem badColl_stable {ι Y : Type*} [Fintype ι] [DecidableEq ι]
    (t : ℕ) (x : ι) (D : OracleDB ι Y) (hcard : (dbSupport D).card ≤ t) :
    ∃ F : Finset Y, (F.card : ℝ) ≤ (t : ℝ) ∧
      ((∀ d : Option Y, (∀ y ∈ F, d ≠ some y) → ¬ BadColl (Function.update D x d)) ∨
       (∀ d : Option Y, (∀ y ∈ F, d ≠ some y) → BadColl (Function.update D x d))) := by
  classical
  by_cases hex : ∃ x₁ x₂ : ι, x₁ ≠ x₂ ∧ x₁ ≠ x ∧ x₂ ≠ x ∧
      ∃ y : Y, D x₁ = some y ∧ D x₂ = some y
  · refine ⟨∅, by simp only [card_empty, Nat.cast_zero, Nat.cast_nonneg], Or.inr fun d _ => ?_⟩
    obtain ⟨x₁, x₂, h12, h1x, h2x, y, hD1, hD2⟩ := hex
    exact ⟨x₁, x₂, h12, y, by rw [Function.update_of_ne h1x, hD1],
      by rw [Function.update_of_ne h2x, hD2]⟩
  · let F : Finset Y := ((dbSupport D).erase x).biUnion fun j =>
      match D j with | none => ∅ | some y => {y}
    have hF_card : F.card ≤ (dbSupport D).card :=
      card_biUnion_le.trans <| (sum_le_sum (g := fun _ => 1) fun j _ => by
        cases D j <;> simp only [card_empty, card_singleton, Nat.zero_le, le_rfl]).trans <| by
          rw [sum_const, smul_eq_mul, mul_one]
          exact card_erase_le
    have hF_mem {j : ι} {y : Y} (hjx : j ≠ x) (hDj : D j = some y) : y ∈ F :=
      mem_biUnion.mpr ⟨j, mem_erase.mpr ⟨hjx, mem_filter.mpr
        ⟨mem_univ _, by simp only [hDj, ne_eq, reduceCtorEq, not_false_eq_true]⟩⟩,
        by simp only [hDj, mem_singleton]⟩
    refine ⟨F, by exact_mod_cast hF_card.trans hcard,
      Or.inl fun d hd ⟨x₁, x₂, h12, y, h1, h2⟩ => ?_⟩
    by_cases h1x : x₁ = x
    · subst h1x
      rw [Function.update_self] at h1
      rw [Function.update_of_ne h12.symm] at h2
      exact hd y (hF_mem h12.symm h2) h1
    · by_cases h2x : x₂ = x
      · subst h2x
        rw [Function.update_of_ne h1x] at h1
        rw [Function.update_self] at h2
        exact hd y (hF_mem h1x h1) h2
      · rw [Function.update_of_ne h1x] at h1
        rw [Function.update_of_ne h2x] at h2
        exact hex ⟨x₁, x₂, h12, h1x, h2x, y, h1, h2⟩

private noncomputable def toD2 {ι Y : Type*} [DecidableEq ι] (x₁ x₂ : ι)
    (Drest : {j : ι // j ≠ x₁ ∧ j ≠ x₂} → Option Y) (d₁ d₂ : Option Y) : OracleDB ι Y :=
  fun j => if h₁ : j = x₁ then d₁ else if h₂ : j = x₂ then d₂ else Drest ⟨j, h₁, h₂⟩

private noncomputable def slotTwoEquiv {ι Y : Type*} [DecidableEq ι] {x₁ x₂ : ι} (h12 : x₁ ≠ x₂) :
    OracleDB ι Y ≃ ({j : ι // j ≠ x₁ ∧ j ≠ x₂} → Option Y) × (Option Y × Option Y) where
  toFun D := (fun j => D j.val, (D x₁, D x₂))
  invFun q := toD2 x₁ x₂ q.1 q.2.1 q.2.2
  left_inv D := by
    funext j
    by_cases h₁ : j = x₁
    · subst h₁
      simp only [toD2, ↓reduceDIte]
    · by_cases h₂ : j = x₂
      · subst h₂
        simp only [toD2, h₁, ↓reduceDIte]
      · simp only [toD2, h₁, h₂, ↓reduceDIte]
  right_inv := by
    rintro ⟨Drest, d₁, d₂⟩
    refine Prod.ext (funext fun j => ?_) (Prod.ext ?_ ?_)
    · obtain ⟨h1, h2⟩ := j.property
      simp only [toD2, h1, h2, ↓reduceDIte]
    · simp only [toD2, ↓reduceDIte]
    · simp only [toD2, h12.symm, ↓reduceDIte]

private theorem toD2_update_left {ι Y : Type*} [DecidableEq ι] {x₁ x₂ : ι}
    (Drest : {j : ι // j ≠ x₁ ∧ j ≠ x₂} → Option Y) (d₁ d₂ d₁' : Option Y) :
    Function.update (toD2 x₁ x₂ Drest d₁ d₂) x₁ d₁' = toD2 x₁ x₂ Drest d₁' d₂ := by
  funext j
  by_cases h₁ : j = x₁
  · subst h₁
    simp only [Function.update_self, toD2, ↓reduceDIte]
  · by_cases h₂ : j = x₂
    · subst h₂
      simp only [Function.update_of_ne h₁, toD2, h₁, ↓reduceDIte]
    · simp only [Function.update_of_ne h₁, toD2, h₁, h₂, ↓reduceDIte]

private theorem toD2_update_right {ι Y : Type*} [DecidableEq ι] {x₁ x₂ : ι} (h12 : x₁ ≠ x₂)
    (Drest : {j : ι // j ≠ x₁ ∧ j ≠ x₂} → Option Y) (d₁ d₂ d₂' : Option Y) :
    Function.update (toD2 x₁ x₂ Drest d₁ d₂) x₂ d₂' = toD2 x₁ x₂ Drest d₁ d₂' := by
  funext j
  by_cases h₁ : j = x₁
  · subst h₁
    simp only [Function.update_of_ne h12, toD2, ↓reduceDIte]
  · by_cases h₂ : j = x₂
    · subst h₂
      simp only [Function.update_self, toD2, h₁, ↓reduceDIte]
    · simp only [Function.update_of_ne h₂, toD2, h₁, h₂, ↓reduceDIte]

variable {ι Y W : Type*} [Fintype ι] [DecidableEq ι] [Fintype Y] [DecidableEq Y]
  [Fintype W] [AddCommGroup Y]

private theorem norm_sq_decompDiff (Y : Type*) [Fintype Y] [DecidableEq Y] [Nonempty Y] :
    ‖decompDiff Y‖ ^ 2 = 2 := by
  have h := congrArg RCLike.re (inner_decompDiff_self Y)
  rw [inner_self_eq_norm_sq_to_K, ← map_pow, RCLike.ofReal_re, RCLike.re_to_complex] at h
  norm_num at h
  exact h

private noncomputable def decompDiffTwo (Y : Type*) [Fintype Y] [DecidableEq Y] :
    EuclideanSpace ℂ (Option Y × Option Y) :=
  WithLp.toLp 2 fun p => (decompDiff Y).ofLp p.1 * (decompDiff Y).ofLp p.2

private theorem norm_sq_decompDiffTwo (Y : Type*) [Fintype Y] [DecidableEq Y] [Nonempty Y] :
    ‖decompDiffTwo Y‖ ^ 2 = 4 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  have hfactor :
      (∑ d₁ : Option Y, ∑ d₂ : Option Y, ‖(decompDiffTwo Y).ofLp (d₁, d₂)‖ ^ 2) =
        (∑ d₁ : Option Y, ‖(decompDiff Y).ofLp d₁‖ ^ 2) *
          (∑ d₂ : Option Y, ‖(decompDiff Y).ofLp d₂‖ ^ 2) := by
    rw [sum_mul_sum]
    refine sum_congr rfl fun d₁ _ => sum_congr rfl fun d₂ _ => ?_
    change ‖(decompDiff Y).ofLp d₁ * (decompDiff Y).ofLp d₂‖ ^ 2 = _
    rw [norm_mul, mul_pow]
  rw [hfactor, ← EuclideanSpace.norm_sq_eq, norm_sq_decompDiff Y]
  norm_num

private theorem localDecomp_apply_some_eq (v : EuclideanSpace ℂ (Option Y)) (y : Y) :
    (localDecomp Y v).ofLp (some y) =
      v.ofLp (some y) +
        (((Real.sqrt (Fintype.card Y))⁻¹ : ℝ) : ℂ) * inner ℂ (decompDiff Y) v := by
  rw [← inner_ket_eq_ofLp, inner_localDecomp, localDecomp_ket_some, inner_add_left,
    inner_smul_left, inner_ket_eq_ofLp, Complex.conj_ofReal]

private theorem decompSlotTwo_apply_some_some
    {x₁ x₂ : ι} (h12 : x₁ ≠ x₂) (Drest : {j : ι // j ≠ x₁ ∧ j ≠ x₂} → Option Y)
    (a : ι × Y × W) (φ : JointState ι Y W)
    (hdiag : ∀ y : Y, φ.ofLp (a, toD2 x₁ x₂ Drest (some y) (some y)) = 0) (y : Y) :
    let M : EuclideanSpace ℂ (Option Y × Option Y) :=
      WithLp.toLp 2 fun p => φ.ofLp (a, toD2 x₁ x₂ Drest p.1 p.2)
    let Mcol : EuclideanSpace ℂ (Option Y) := WithLp.toLp 2 fun d₁ => M.ofLp (d₁, some y)
    let Mrow : EuclideanSpace ℂ (Option Y) := WithLp.toLp 2 fun d₂ => M.ofLp (some y, d₂)
    let c : ℂ := (((Real.sqrt (Fintype.card Y))⁻¹ : ℝ) : ℂ)
    (decompSlot x₂ (decompSlot x₁ φ)).ofLp (a, toD2 x₁ x₂ Drest (some y) (some y)) =
      c * inner ℂ (decompDiff Y) Mcol + c * inner ℂ (decompDiff Y) Mrow +
        (c * c) * inner ℂ (decompDiffTwo Y) M := by
  intro M Mcol Mrow c
  let colVec (d₂ : Option Y) : EuclideanSpace ℂ (Option Y) :=
    WithLp.toLp 2 fun d₁ => M.ofLp (d₁, d₂)
  let vouter : EuclideanSpace ℂ (Option Y) :=
    WithLp.toLp 2 fun d₂ => (localDecomp Y (colVec d₂)).ofLp (some y)
  have hslot2 :
      (decompSlot x₂ (decompSlot x₁ φ)).ofLp (a, toD2 x₁ x₂ Drest (some y) (some y)) =
        (localDecomp Y vouter).ofLp (some y) := by
    rw [decompSlot_apply, show toD2 x₁ x₂ Drest (some y) (some y) x₂ = some y by
      simp only [toD2, h12.symm, ↓reduceDIte]]
    refine congrArg (fun v => (localDecomp Y v).ofLp (some y)) ?_
    ext d₂
    change (decompSlot x₁ φ).ofLp (a, Function.update (toD2 x₁ x₂ Drest (some y) (some y)) x₂ d₂) =
      (localDecomp Y (colVec d₂)).ofLp (some y)
    rw [toD2_update_right h12, decompSlot_apply, show toD2 x₁ x₂ Drest (some y) d₂ x₁ = some y by
      simp only [toD2, ↓reduceDIte]]
    refine congrArg (fun v => (localDecomp Y v).ofLp (some y)) ?_
    ext d₁
    change φ.ofLp (a, Function.update (toD2 x₁ x₂ Drest (some y) d₂) x₁ d₁) = _
    rw [toD2_update_left]
  have hv0 : vouter.ofLp (some y) = c * inner ℂ (decompDiff Y) Mcol := by
    change (localDecomp Y (colVec (some y))).ofLp (some y) = _
    rw [localDecomp_apply_some_eq]
    change (colVec (some y)).ofLp (some y) + c * inner ℂ (decompDiff Y) (colVec (some y)) = _
    rw [show (colVec (some y)).ofLp (some y) = 0 from hdiag y, zero_add]
  have hinner : inner ℂ (decompDiff Y) vouter =
      inner ℂ (decompDiff Y) Mrow + c * inner ℂ (decompDiffTwo Y) M := by
    rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_prod_type_right]
    simp_rw [RCLike.inner_apply']
    have hterm (d₂ : Option Y) :
        starRingEnd ℂ ((decompDiff Y).ofLp d₂) * vouter.ofLp d₂ =
          starRingEnd ℂ ((decompDiff Y).ofLp d₂) * Mrow.ofLp d₂ +
            c * ∑ d₁ : Option Y,
              starRingEnd ℂ ((decompDiffTwo Y).ofLp (d₁, d₂)) * M.ofLp (d₁, d₂) := by
      have hv : vouter.ofLp d₂ = Mrow.ofLp d₂ + c * inner ℂ (decompDiff Y) (colVec d₂) := by
        change (localDecomp Y (colVec d₂)).ofLp (some y) = _
        rw [localDecomp_apply_some_eq]
      rw [hv, mul_add, mul_left_comm (starRingEnd ℂ ((decompDiff Y).ofLp d₂)) c]
      congr 1
      congr 1
      rw [PiLp.inner_apply, mul_sum]
      refine sum_congr rfl fun d₁ _ => ?_
      simp only [RCLike.inner_apply', decompDiffTwo, map_mul]
      ring
    simp_rw [hterm, sum_add_distrib, ← mul_sum]
  rw [hslot2, localDecomp_apply_some_eq, hv0, hinner]
  ring

private theorem sum_norm_sq_inner_decompDiff_le
    (f : Y → EuclideanSpace ℂ (Option Y)) {B : ℝ} (hsum : ∑ y : Y, ‖f y‖ ^ 2 ≤ B) :
    let c : ℂ := (((Real.sqrt (Fintype.card Y))⁻¹ : ℝ) : ℂ)
    ∑ y : Y, ‖c * inner ℂ (decompDiff Y) (f y)‖ ^ 2 ≤ (2 / (Fintype.card Y : ℝ)) * B := by
  intro c
  have hcard : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.mpr Fintype.card_pos
  have hc_sq : ‖c‖ ^ 2 = (Fintype.card Y : ℝ)⁻¹ := by
    simp only [c, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow, Real.sq_sqrt hcard.le]
  calc
    ∑ y : Y, ‖c * inner ℂ (decompDiff Y) (f y)‖ ^ 2
        ≤ ∑ y : Y, (2 / (Fintype.card Y : ℝ)) * ‖f y‖ ^ 2 := sum_le_sum fun y _ => by
      have hcs := norm_inner_le_norm (𝕜 := ℂ) (decompDiff Y) (f y)
      rw [norm_mul, mul_pow, hc_sq]
      calc
        (Fintype.card Y : ℝ)⁻¹ * ‖inner ℂ (decompDiff Y) (f y)‖ ^ 2
            ≤ (Fintype.card Y : ℝ)⁻¹ * (‖decompDiff Y‖ * ‖f y‖) ^ 2 := by gcongr
        _ = (2 / (Fintype.card Y : ℝ)) * ‖f y‖ ^ 2 := by
          rw [mul_pow, norm_sq_decompDiff Y]
          ring
    _ = (2 / (Fintype.card Y : ℝ)) * ∑ y : Y, ‖f y‖ ^ 2 := (mul_sum ..).symm
    _ ≤ (2 / (Fintype.card Y : ℝ)) * B := mul_le_mul_of_nonneg_left hsum (by positivity)

private theorem norm_sq_decompSlotTwo_diag_le
    (M : EuclideanSpace ℂ (Option Y × Option Y)) :
    let c : ℂ := (((Real.sqrt (Fintype.card Y))⁻¹ : ℝ) : ℂ)
    ∑ y : Y,
        ‖c * inner ℂ (decompDiff Y) (WithLp.toLp 2 fun d₁ => M.ofLp (d₁, some y)) +
          c * inner ℂ (decompDiff Y) (WithLp.toLp 2 fun d₂ => M.ofLp (some y, d₂)) +
          (c * c) * inner ℂ (decompDiffTwo Y) M‖ ^ 2 ≤
      (24 / (Fintype.card Y : ℝ)) * ‖M‖ ^ 2 := by
  intro c
  let col (y : Y) : EuclideanSpace ℂ (Option Y) := WithLp.toLp 2 fun d₁ => M.ofLp (d₁, some y)
  let row (y : Y) : EuclideanSpace ℂ (Option Y) := WithLp.toLp 2 fun d₂ => M.ofLp (some y, d₂)
  have hcard : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.mpr Fintype.card_pos
  have hc_sq : ‖c‖ ^ 2 = (Fintype.card Y : ℝ)⁻¹ := by
    simp only [c, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow, Real.sq_sqrt hcard.le]
  have hcol : ∑ y : Y, ‖c * inner ℂ (decompDiff Y) (col y)‖ ^ 2 ≤
      (2 / (Fintype.card Y : ℝ)) * ‖M‖ ^ 2 :=
    sum_norm_sq_inner_decompDiff_le col (by
      simp_rw [EuclideanSpace.norm_sq_eq]
      rw [Fintype.sum_prod_type_right, Fintype.sum_option]
      exact le_add_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _))
  have hrow : ∑ y : Y, ‖c * inner ℂ (decompDiff Y) (row y)‖ ^ 2 ≤
      (2 / (Fintype.card Y : ℝ)) * ‖M‖ ^ 2 :=
    sum_norm_sq_inner_decompDiff_le row (by
      simp_rw [EuclideanSpace.norm_sq_eq]
      rw [Fintype.sum_prod_type, Fintype.sum_option]
      exact le_add_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _))
  have htwo : ∑ _y : Y, ‖(c * c) * inner ℂ (decompDiffTwo Y) M‖ ^ 2 ≤
      (4 / (Fintype.card Y : ℝ)) * ‖M‖ ^ 2 := by
    have hcs := norm_inner_le_norm (𝕜 := ℂ) (decompDiffTwo Y) M
    rw [sum_const, card_univ, nsmul_eq_mul, norm_mul, norm_mul, mul_pow, mul_pow, hc_sq]
    calc
      (Fintype.card Y : ℝ) *
          ((Fintype.card Y : ℝ)⁻¹ * (Fintype.card Y : ℝ)⁻¹ * ‖inner ℂ (decompDiffTwo Y) M‖ ^ 2)
          ≤ (Fintype.card Y : ℝ) * ((Fintype.card Y : ℝ)⁻¹ * (Fintype.card Y : ℝ)⁻¹ *
              (‖decompDiffTwo Y‖ * ‖M‖) ^ 2) := by gcongr
      _ = (4 / (Fintype.card Y : ℝ)) * ‖M‖ ^ 2 := by
        rw [mul_pow, norm_sq_decompDiffTwo Y]
        field_simp [hcard.ne']
  have htri3 (z₁ z₂ z₃ : ℂ) : ‖z₁ + z₂ + z₃‖ ^ 2 ≤ 3 * (‖z₁‖ ^ 2 + ‖z₂‖ ^ 2 + ‖z₃‖ ^ 2) := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _)
      ((norm_add_le (z₁ + z₂) z₃).trans (add_le_add (norm_add_le z₁ z₂) le_rfl)) 2
    nlinarith [sq_nonneg (‖z₁‖ - ‖z₂‖), sq_nonneg (‖z₂‖ - ‖z₃‖), sq_nonneg (‖z₃‖ - ‖z₁‖)]
  calc
    ∑ y : Y, ‖c * inner ℂ (decompDiff Y) (col y) + c * inner ℂ (decompDiff Y) (row y) +
        (c * c) * inner ℂ (decompDiffTwo Y) M‖ ^ 2
        ≤ 3 * (∑ y : Y, ‖c * inner ℂ (decompDiff Y) (col y)‖ ^ 2 +
            ∑ y : Y, ‖c * inner ℂ (decompDiff Y) (row y)‖ ^ 2 +
            ∑ _y : Y, ‖(c * c) * inner ℂ (decompDiffTwo Y) M‖ ^ 2) := by
          rw [← sum_add_distrib, ← sum_add_distrib, mul_sum]
          exact sum_le_sum fun y _ => htri3 _ _ _
    _ ≤ 3 * ((2 / (Fintype.card Y : ℝ)) * ‖M‖ ^ 2 +
          (2 / (Fintype.card Y : ℝ)) * ‖M‖ ^ 2 + (4 / (Fintype.card Y : ℝ)) * ‖M‖ ^ 2) := by
      gcongr
    _ = (24 / (Fintype.card Y : ℝ)) * ‖M‖ ^ 2 := by ring

private theorem decompAll_eq_decompRestTwo_comp
    {x₁ x₂ : ι} (h12 : x₁ ≠ x₂) (ψ : JointState ι Y W) :
    decompAll ψ =
      decompList (((univ : Finset ι).erase x₁).erase x₂).toList
        (decompSlot x₂ (decompSlot x₁ ψ)) := by
  let Srest : Finset ι := ((univ : Finset ι).erase x₁).erase x₂
  have hnd : (x₁ :: x₂ :: Srest.toList).Nodup := by
    simp only [Srest, List.nodup_cons, List.mem_cons, Finset.mem_toList, mem_erase, h12, ne_eq,
      not_true_eq_false, false_and, and_false, or_self, not_false_eq_true, Finset.nodup_toList,
      and_self]
  have hperm : (univ : Finset ι).toList.Perm (x₁ :: x₂ :: Srest.toList) :=
    (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) hnd).mpr fun z => by
      simp only [Srest, Finset.mem_toList, mem_univ, List.mem_cons, mem_erase, ne_eq, and_true,
        true_iff]
      tauto
  rw [decompAll_eq_decompList, decompList_perm hperm, decompList_cons, decompList_cons]

open Classical in
private theorem sum_hitColl_fiber_eq_diag
    {x₁ x₂ : ι} (h12 : x₁ ≠ x₂) (φ : JointState ι Y W)
    (a : ι × Y × W) (Drest : {j : ι // j ≠ x₁ ∧ j ≠ x₂} → Option Y) :
    (∑ p : Option Y × Option Y,
        if a = a ∧ ∃ y : Y,
            ((slotTwoEquiv h12).symm (Drest, p)) x₁ = some y ∧
            ((slotTwoEquiv h12).symm (Drest, p)) x₂ = some y then
          ‖(decompSlot x₂ (decompSlot x₁ φ)).ofLp
            (a, (slotTwoEquiv h12).symm (Drest, p))‖ ^ 2 else 0) =
      ∑ y : Y, ‖(decompSlot x₂ (decompSlot x₁ φ)).ofLp
        (a, toD2 x₁ x₂ Drest (some y) (some y))‖ ^ 2 := by
  have hx1 (d₁ d₂ : Option Y) : ((slotTwoEquiv h12).symm (Drest, (d₁, d₂))) x₁ = d₁ := by
    change toD2 x₁ x₂ Drest d₁ d₂ x₁ = d₁
    simp only [toD2, ↓reduceDIte]
  have hx2 (d₁ d₂ : Option Y) : ((slotTwoEquiv h12).symm (Drest, (d₁, d₂))) x₂ = d₂ := by
    change toD2 x₁ x₂ Drest d₁ d₂ x₂ = d₂
    simp only [toD2, h12.symm, ↓reduceDIte]
  rw [Fintype.sum_prod_type, Fintype.sum_option,
    sum_eq_zero fun d₂ _ => by
      simp only [hx1, reduceCtorEq, false_and, exists_false, and_false, ↓reduceIte],
    zero_add]
  refine sum_congr rfl fun y _ => ?_
  rw [Fintype.sum_option, show (if a = a ∧ ∃ y' : Y,
      ((slotTwoEquiv h12).symm (Drest, (some y, none))) x₁ = some y' ∧
      ((slotTwoEquiv h12).symm (Drest, (some y, none))) x₂ = some y' then
      ‖(decompSlot x₂ (decompSlot x₁ φ)).ofLp
        (a, (slotTwoEquiv h12).symm (Drest, (some y, none)))‖ ^ 2 else 0) = 0 by
      simp only [hx2, reduceCtorEq, and_false, exists_false, ↓reduceIte],
    zero_add, sum_eq_single y]
  · simp only [hx1, hx2, Option.some.injEq, exists_eq', and_self, ↓reduceIte]
    rfl
  · intro y' _ hy'
    simp only [hx1, hx2, Option.some.injEq, exists_eq_left', hy', and_false, ↓reduceIte]
  · intro hy
    exact absurd (mem_univ y) hy

open Classical in
private theorem norm_sq_hitColl_slice_le
    (outX₁ outX₂ : ι × Y × W → ι) (φ : JointState ι Y W)
    (hgood : ∀ a D, BadColl D → φ.ofLp (a, D) = 0) (a : ι × Y × W) :
    ‖projOutcomes (fun p => p.1 = a ∧ HitColl outX₁ outX₂ p) (decompAll φ)‖ ^ 2 ≤
      (24 / (Fintype.card Y : ℝ)) * ∑ D : OracleDB ι Y, ‖φ.ofLp (a, D)‖ ^ 2 := by
  by_cases h12 : outX₁ a = outX₂ a
  · have hzero : projOutcomes (fun p => p.1 = a ∧ HitColl outX₁ outX₂ p) (decompAll φ) = 0 := by
      ext ⟨a', D⟩
      have hnot : ¬ (a' = a ∧ HitColl outX₁ outX₂ (a', D)) := fun ⟨ha, hne, _⟩ => hne (ha ▸ h12)
      simp only [projOutcomes_apply, hnot, ↓reduceIte, WithLp.ofLp_zero, Pi.zero_apply]
    rw [hzero, norm_zero, zero_pow two_ne_zero]
    positivity
  · let x₁ := outX₁ a
    let x₂ := outX₂ a
    have hne : x₁ ≠ x₂ := h12
    let P : (ι × Y × W) × OracleDB ι Y → Prop :=
      fun p => p.1 = a ∧ ∃ y : Y, p.2 x₁ = some y ∧ p.2 x₂ = some y
    have hproj_eq :
        projOutcomes (fun p => p.1 = a ∧ HitColl outX₁ outX₂ p) (decompAll φ) =
          projOutcomes P (decompAll φ) := by
      ext ⟨a', D⟩
      rw [projOutcomes_apply, projOutcomes_apply]
      by_cases ha : a' = a
      · subst ha
        simp only [HitColl, P, h12, ne_eq, not_false_eq_true, true_and, x₁, x₂]
      · simp only [P, ha, false_and, ↓reduceIte]
    let Srest : Finset ι := ((univ : Finset ι).erase x₁).erase x₂
    have hinv : ∀ z ∈ Srest.toList, ∀ a' D d, P (a', Function.update D z d) ↔ P (a', D) := by
      intro z hz a' D d
      rw [Finset.mem_toList] at hz
      have hz2 : z ≠ x₂ := (mem_erase.mp hz).1
      have hz1 : z ≠ x₁ := (mem_erase.mp (mem_erase.mp hz).2).1
      simp only [P, Function.update_of_ne hz1.symm, Function.update_of_ne hz2.symm]
    rw [hproj_eq, decompAll_eq_decompRestTwo_comp hne,
      decompList_comm_projOutcomes Srest.toList P hinv, LinearIsometryEquiv.norm_map,
      norm_projOutcomes_sq, measureProb, sum_filter, Fintype.sum_prod_type, sum_eq_single a
        (fun a' _ ha' => sum_eq_zero fun D _ => by simp only [ha', false_and, ↓reduceIte])
        (fun h' => absurd (mem_univ a) h'),
      ← (slotTwoEquiv hne).symm.sum_comp, Fintype.sum_prod_type]
    conv_rhs => rw [← (slotTwoEquiv hne).symm.sum_comp, Fintype.sum_prod_type, mul_sum]
    refine sum_le_sum fun Drest _ => ?_
    let M : EuclideanSpace ℂ (Option Y × Option Y) :=
      WithLp.toLp 2 fun p => φ.ofLp (a, toD2 x₁ x₂ Drest p.1 p.2)
    have hdiag : ∀ y : Y, φ.ofLp (a, toD2 x₁ x₂ Drest (some y) (some y)) = 0 := fun y =>
      hgood a _ ⟨x₁, x₂, hne, y, by simp only [toD2, ↓reduceDIte],
        by simp only [toD2, hne.symm, ↓reduceDIte]⟩
    rw [sum_hitColl_fiber_eq_diag hne φ a Drest,
      show (∑ p : Option Y × Option Y, ‖φ.ofLp (a, (slotTwoEquiv hne).symm (Drest, p))‖ ^ 2) =
        ‖M‖ ^ 2 from (EuclideanSpace.norm_sq_eq M).symm]
    simp_rw [decompSlotTwo_apply_some_some hne Drest a φ hdiag]
    exact norm_sq_decompSlotTwo_diag_le M

open Classical in
private theorem norm_hitColl_decompAll_good_le
    (outX₁ outX₂ : ι × Y × W → ι) (φ : JointState ι Y W)
    (hgood : ∀ a D, BadColl D → φ.ofLp (a, D) = 0) :
    ‖projOutcomes (HitColl outX₁ outX₂) (decompAll φ)‖ ≤
      Real.sqrt (24 / (Fintype.card Y : ℝ)) * ‖φ‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, Real.sq_sqrt (by positivity), norm_projOutcomes_sq, measureProb, sum_filter,
    Fintype.sum_prod_type]
  calc
    ∑ a : ι × Y × W, ∑ D : OracleDB ι Y,
        (if HitColl outX₁ outX₂ (a, D) then ‖(decompAll φ).ofLp (a, D)‖ ^ 2 else 0)
        = ∑ a : ι × Y × W,
            ‖projOutcomes (fun p => p.1 = a ∧ HitColl outX₁ outX₂ p) (decompAll φ)‖ ^ 2 :=
      sum_congr rfl fun a _ => by
        rw [norm_projOutcomes_sq, measureProb, sum_filter, Fintype.sum_prod_type, sum_eq_single a
          (fun a' _ ha' => sum_eq_zero fun D _ => by simp only [ha', false_and, ↓reduceIte])
          (fun h' => absurd (mem_univ a) h')]
        simp only [true_and]
    _ ≤ ∑ a : ι × Y × W, (24 / (Fintype.card Y : ℝ)) * ∑ D : OracleDB ι Y, ‖φ.ofLp (a, D)‖ ^ 2 :=
      sum_le_sum fun a _ => norm_sq_hitColl_slice_le outX₁ outX₂ φ hgood a
    _ = (24 / (Fintype.card Y : ℝ)) * ‖φ‖ ^ 2 := by
      rw [← mul_sum, EuclideanSpace.norm_sq_eq,
        Fintype.sum_prod_type (f := fun p : (ι × Y × W) × OracleDB ι Y => ‖φ.ofLp p‖ ^ 2)]

/-- **QROM Collision-Resistance Bound**: for any `QromRange Y`, `q`-query algorithm `A`
(`‖A.init‖ ≤ 1`), and pair of index readouts `outX₁, outX₂`, the expected collision probability
`Pr[outX₁ a ≠ outX₂ a ∧ H (outX₁ a) = H (outX₂ a)]` is at most `6 * (q * √q + 2)² / |Y|`.

Unverified-locator compressed-oracle bound after [Zhandry2019] (asymptotically matching the
`O(|Y|^{1/3})` quantum collision-finding algorithm of [BHT1998]; explicit constant differs from
Zhandry's constant; no `register_result` entry pending source check). -/
theorem qrom_collision_bound
    (R : QromRange Y) (A : QuantumOracleAlg ι Y W) (hinit : ‖A.init‖ ≤ 1)
    (outX₁ outX₂ : ι × Y × W → ι) (q : ℕ) :
    (𝔼 H : ι → Y,
      measureProb (A.runAt addStep H q)
        (univ.filter fun a => outX₁ a ≠ outX₂ a ∧ H (outX₁ a) = H (outX₂ a))) ≤
      6 * ((q : ℝ) * Real.sqrt (q : ℝ) + 2) ^ 2 / (Fintype.card Y : ℝ) := by
  classical
  have hbad : ‖projDB BadColl (compJointRun A q)‖ ≤
      ((q : ℝ) * Real.sqrt (6 * (q : ℝ) / (Fintype.card Y : ℝ))) * ‖A.init‖ := by
    have hb := norm_projDB_compJointRun_le R BadColl
      (by rintro ⟨_, _, _, _, h, _⟩; cases h) (fun t => (t : ℝ)) badColl_stable A q
    refine hb.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    calc
      ∑ t ∈ range q, Real.sqrt (6 * (t : ℝ) / (Fintype.card Y : ℝ))
          ≤ ∑ _t ∈ range q, Real.sqrt (6 * (q : ℝ) / (Fintype.card Y : ℝ)) :=
        sum_le_sum fun t ht => Real.sqrt_le_sqrt <| by
          have hle : (t : ℝ) ≤ (q : ℝ) := by exact_mod_cast (mem_range.mp ht).le
          gcongr
      _ = (q : ℝ) * Real.sqrt (6 * (q : ℝ) / (Fintype.card Y : ℝ)) := by
        rw [sum_const, card_range, nsmul_eq_mul]
  have hres := qrom_bad_good_split_bound A hinit q
    (fun a H => outX₁ a ≠ outX₂ a ∧ H (outX₁ a) = H (outX₂ a)) BadColl (HitColl outX₁ outX₂)
    (fun a H ⟨hne, heq⟩ => ⟨hne, H (outX₁ a), rfl, congrArg Option.some heq.symm⟩)
    (by positivity) (Real.sqrt_nonneg _) hbad (norm_hitColl_decompAll_good_le outX₁ outX₂)
  refine hres.trans_eq ?_
  have hq_eq : Real.sqrt (6 * (q : ℝ) / (Fintype.card Y : ℝ)) =
      Real.sqrt (q : ℝ) * Real.sqrt (6 / (Fintype.card Y : ℝ)) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg q)]
    congr 1
    ring
  have h24_eq : Real.sqrt (24 / (Fintype.card Y : ℝ)) =
      2 * Real.sqrt (6 / (Fintype.card Y : ℝ)) := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two],
      ← Real.sqrt_mul (by positivity)]
    congr 1
    ring
  rw [hq_eq, h24_eq, ← mul_assoc, ← add_mul, mul_pow, Real.sq_sqrt (by positivity)]
  ring

/-- Cubic form of the QROM collision-resistance bound:
`(𝔼 H, Pr[outX₁ a ≠ outX₂ a ∧ H (outX₁ a) = H (outX₂ a)]) ≤ (12 * q³ + 48) / |Y|`. -/
theorem qrom_collision_bound_cubic
    (R : QromRange Y) (A : QuantumOracleAlg ι Y W) (hinit : ‖A.init‖ ≤ 1)
    (outX₁ outX₂ : ι × Y × W → ι) (q : ℕ) :
    (𝔼 H : ι → Y,
      measureProb (A.runAt addStep H q)
        (univ.filter fun a => outX₁ a ≠ outX₂ a ∧ H (outX₁ a) = H (outX₂ a))) ≤
      (12 * (q : ℝ) ^ 3 + 48) / (Fintype.card Y : ℝ) := by
  refine (qrom_collision_bound R A hinit outX₁ outX₂ q).trans ?_
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have h2 : ((q : ℝ) * Real.sqrt (q : ℝ) + 2) ^ 2 ≤
      2 * (((q : ℝ) * Real.sqrt (q : ℝ)) ^ 2 + 2 ^ 2) := by
    nlinarith [sq_nonneg ((q : ℝ) * Real.sqrt (q : ℝ) - 2)]
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg q)] at h2
  nlinarith

end Collision

end Cslib.Crypto.QROM
