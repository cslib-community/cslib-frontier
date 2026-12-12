/-
Copyright (c) 2026 Phillipp Schoppmann, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Privacy
public import CslibFrontier.Crypto.Protocols.SecretSharing.Hierarchical.Polya
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Hadamard
import Mathlib.Algebra.Field.ZMod -- shake: keep
import Mathlib.Tactic.NormNum.Prime

/-!
# Prime-Field Pólya Characterization and Privacy for Birkhoff Secret Sharing

This module proves the finite-field prime-threshold characterization and `AccessScheme` / `PMF`
privacy bridges for Tassa's Birkhoff-interpolation hierarchical secret-sharing scheme (Tassa, TCC
2004 / *Journal of Cryptology*, 2007), building on
`CslibFrontier/Crypto/Protocols/SecretSharing/Hierarchical/Polya.lean` as a step toward #10772.

## Scope

* **Integer Hadamard bound and prime-field transfer:** `birkhoffPrimeBound k B` bounds
  `|(birkhoffMatrix k pt level).det|` for natural evaluation points `pt i ≤ B` via Hadamard's
  determinant inequality (`Matrix.hadamard_det_sq_le`). Over any commutative ring of characteristic
  `p > birkhoffPrimeBound k B`, real nonsingularity lifts to `det ≠ 0`
  (`det_birkhoffMatrix_ne_zero_charP_general`, `det_birkhoffMatrix_ne_zero_charP`). Over any field
  of characteristic `p > birkhoffPrimeBound (tailDim + 1) B`, positive monotone natural points
  yield the exact equivalence `(birkhoffMSP tailDim (fun i => (pt i : F)) level).Accepts S ↔
  PolyaSatisfied (tailDim + 1) level S` (`accepts_birkhoffMSP_charP_iff_polya`,
  `birkhoffMSP_accessStructure_charP_eq_polya`).
* **`AccessScheme`, `PMF` privacy, and zero mutual information:** connects `PolyaSatisfied` directly
  to `PerfectlyCorrect`, secret-independent unauthorized views
  (`birkhoffMSP_viewDist_eq_of_not_polya`), and vanishing Shannon mutual information
  (`birkhoffMSP_mutualInfo_eq_zero_of_not_polya`).
* **Out of scope here:** Computable modular sharing (`ComputableInPolyTime`) and elimination-based
  reconstruction circuit bounds follow in the next layer of #10772 (no registered cited headline
  is claimed here; references are plain-prose without verified primary-source locators).

## Main definitions

* `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.birkhoffPrimeBound`: Hadamard prime-threshold
  bound `k ^ ((k + 1) / 2) * ∏ j : Fin k, j.val.factorial * max B 1 ^ j.val`.

## Main results

* `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.birkhoffPrimeBound_mono_left`: monotonicity of
  `birkhoffPrimeBound` in matrix dimension `k`.
* `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.natAbs_det_birkhoffMatrix_le`: Hadamard
  determinant bound for integer Birkhoff matrices on natural points `pt i ≤ B`.
* `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.det_birkhoffMatrix_ne_zero_charP_general`:
  general Birkhoff nonsingularity over rings of characteristic `p > birkhoffPrimeBound k B`.
* `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.det_birkhoffMatrix_ne_zero_charP`:
  monotone-level nonsingularity over rings of characteristic `p > birkhoffPrimeBound k B`.
* `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.accepts_birkhoffMSP_charP_of_polya`:
  Pólya sufficiency for `birkhoffMSP` over large-characteristic fields (no positivity required).
* `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.accepts_birkhoffMSP_charP_iff_polya`:
  exact `PolyaSatisfied` acceptance characterization over positive monotone points in characteristic
  `p > birkhoffPrimeBound (tailDim + 1) B`.
* `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.birkhoffMSP_accessStructure_charP_eq_polya`:
  `birkhoffMSP` recognizes `polyaAccessStructure` over large-characteristic fields.
* `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.birkhoffMSP_perfectlyCorrect_charP`,
  `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.birkhoffMSP_viewDist_eq_of_not_polya`,
  `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.birkhoffMSP_mutualInfo_eq_zero_of_not_polya`:
  direct `AccessScheme`, `PMF` privacy, and zero mutual-information bridges.

## References

Plain-prose references (no primary-source section or theorem locators verified directly):

* K. Atkinson and A. Sharma, *A partial characterization of poised Hermite–Birkhoff interpolation
  problems*, 1969.
* T. Tassa, *Hierarchical Threshold Secret Sharing*, TCC 2004 / *Journal of Cryptology*, 2007.
-/

public section

namespace Cslib.Crypto.Protocols.SecretSharing.Hierarchical

open Cslib.Probability Cslib.Probability.PMF Polynomial Polynomial.Birkhoff
open scoped Matrix

/-! ### Hadamard integer determinant bound and prime-field transfer -/

/-- Explicit computable upper bound on `|(birkhoffMatrix k pt level).det|` for natural evaluation
points `pt i ≤ B`, derived from Hadamard's inequality applied columnwise. -/
@[expose] def birkhoffPrimeBound (k B : ℕ) : ℕ :=
  k ^ ((k + 1) / 2) * ∏ j : Fin k, j.val.factorial * max B 1 ^ j.val

/-- `birkhoffPrimeBound` is monotone non-decreasing in the matrix dimension `k`. -/
theorem birkhoffPrimeBound_mono_left {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (B : ℕ) :
    birkhoffPrimeBound k₁ B ≤ birkhoffPrimeBound k₂ B := by
  unfold birkhoffPrimeBound
  refine Nat.mul_le_mul ?_ ?_
  · rcases Nat.eq_zero_or_pos k₁ with rfl | hpos
    · rcases Nat.eq_zero_or_pos k₂ with rfl | hk₂
      · exact le_rfl
      · simpa using Nat.one_le_pow ((k₂ + 1) / 2) k₂ hk₂
    · exact (Nat.pow_le_pow_left hk _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  · rw [Fin.prod_univ_eq_prod_range (fun j => j.factorial * max B 1 ^ j),
      Fin.prod_univ_eq_prod_range (fun j => j.factorial * max B 1 ^ j)]
    refine Finset.prod_le_prod_of_subset_of_one_le (Finset.range_mono hk) fun j _ _ => ?_
    exact Nat.mul_pos (Nat.factorial_pos j) (Nat.pow_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one
      (le_max_right B 1)))

private theorem descFactorial_le_factorial (j d : ℕ) : j.descFactorial d ≤ j.factorial := by
  by_cases h : d ≤ j
  · have hmul : (j - d).factorial * j.descFactorial d = j.factorial :=
      Nat.factorial_mul_descFactorial h
    calc j.descFactorial d = 1 * j.descFactorial d := (one_mul _).symm
      _ ≤ (j - d).factorial * j.descFactorial d :=
        Nat.mul_le_mul_right _ (Nat.factorial_pos _)
      _ = j.factorial := hmul
  · rw [Nat.descFactorial_of_lt (Nat.lt_of_not_ge h)]
    exact Nat.zero_le _

private theorem intCast_det_birkhoffMatrix {R : Type*} [CommRing R] {k : ℕ}
    (pt : Fin k → ℕ) (level : Fin k → ℕ) :
    ((birkhoffMatrix k (fun i => (pt i : ℤ)) level).det : R) =
      (birkhoffMatrix k (fun i => (pt i : R)) level).det := by
  have hmap : (birkhoffMatrix k (fun i => (pt i : ℤ)) level).map (Int.castRingHom R) =
      birkhoffMatrix k (fun i => (pt i : R)) level := by
    ext i j
    simp [birkhoffMatrix, birkhoffEntry]
  exact (RingHom.map_det (Int.castRingHom R) _).trans (congrArg Matrix.det hmap)

/-- Columnwise Hadamard bound on integer Birkhoff determinants: if `pt : Fin k → ℕ` satisfies
`pt i ≤ B` for every `i`, then `|(birkhoffMatrix k pt level).det| ≤ birkhoffPrimeBound k B`. -/
theorem natAbs_det_birkhoffMatrix_le {k B : ℕ} {pt : Fin k → ℕ}
    (hB : ∀ i, pt i ≤ B) (level : Fin k → ℕ) :
    (birkhoffMatrix k (fun i => (pt i : ℤ)) level).det.natAbs ≤ birkhoffPrimeBound k B := by
  let M : Matrix (Fin k) (Fin k) ℝ := birkhoffMatrix k (fun i => (pt i : ℝ)) level
  let c : Fin k → ℕ := fun j => j.val.factorial * max B 1 ^ j.val
  have hdet_eq : ‖Mᵀ.det‖ ^ 2 = (((birkhoffMatrix k (fun i => (pt i : ℤ)) level).det.natAbs : ℕ) ^
      2 : ℝ) := by
    rw [Matrix.det_transpose, ← intCast_det_birkhoffMatrix (R := ℝ), Real.norm_eq_abs,
      ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  have hentry : ∀ (i j : Fin k), ‖Mᵀ j i‖ ≤ (c j : ℝ) := fun i j => by
    have hnonneg : (0 : ℝ) ≤ Mᵀ j i := by
      simp only [M, Matrix.transpose_apply, birkhoffMatrix, birkhoffEntry]
      positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    have hnat : j.val.descFactorial (level i) * pt i ^ (j.val - level i) ≤ c j := by
      refine Nat.mul_le_mul (descFactorial_le_factorial j.val (level i)) ?_
      exact (Nat.pow_le_pow_left ((hB i).trans (le_max_left B 1)) _).trans
        (Nat.pow_le_pow_right (le_max_right B 1) (Nat.sub_le j.val (level i)))
    have hcast : ((j.val.descFactorial (level i) * pt i ^ (j.val - level i) : ℕ) : ℝ) ≤ (c j : ℝ) :=
      Nat.cast_le.mpr hnat
    simpa only [M, Matrix.transpose_apply, birkhoffMatrix, birkhoffEntry, Nat.cast_mul,
      Nat.cast_pow] using hcast
  have hhad : (((birkhoffMatrix k (fun i => (pt i : ℤ)) level).det.natAbs : ℕ) ^ 2 : ℝ) ≤
      ∏ j : Fin k, (k : ℝ) * (c j : ℝ) ^ 2 := by
    rw [← hdet_eq]
    refine (Matrix.hadamard_det_sq_le Mᵀ).trans ?_
    refine Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) fun j _ => ?_
    calc (∑ i : Fin k, ‖Mᵀ j i‖ ^ 2)
        ≤ ∑ _i : Fin k, (c j : ℝ) ^ 2 :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hentry i j) 2
      _ = (k : ℝ) * (c j : ℝ) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hpow_k : k ^ k ≤ (k ^ ((k + 1) / 2)) ^ 2 := by
    rw [← pow_mul]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · exact Nat.pow_le_pow_right hk (by omega)
  have hprod_le :
      ∏ j : Fin k, (k : ℝ) * (c j : ℝ) ^ 2 ≤ ((birkhoffPrimeBound k B : ℕ) ^ 2 : ℝ) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_pow]
    have hk_real : (k : ℝ) ^ k ≤ ((k ^ ((k + 1) / 2) : ℕ) : ℝ) ^ 2 := by exact_mod_cast hpow_k
    calc (k : ℝ) ^ k * (∏ j : Fin k, (c j : ℝ)) ^ 2
        ≤ ((k ^ ((k + 1) / 2) : ℕ) : ℝ) ^ 2 * (∏ j : Fin k, (c j : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_right hk_real (sq_nonneg _)
      _ = ((birkhoffPrimeBound k B : ℕ) ^ 2 : ℝ) := by
          simp only [birkhoffPrimeBound, c, Nat.cast_mul, Nat.cast_prod, Nat.cast_pow, mul_pow]
  have hsq_nat :
      (birkhoffMatrix k (fun i => (pt i : ℤ)) level).det.natAbs ^ 2 ≤
        birkhoffPrimeBound k B ^ 2 := by
    exact_mod_cast hhad.trans hprod_le
  exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le _) hsq_nat

private theorem det_birkhoffMatrix_ne_zero_charP_of_real {F : Type*} [CommRing F] {p k B : ℕ}
    [CharP F p] {pt : Fin k → ℕ} {level : Fin k → ℕ}
    (hB : ∀ i, pt i ≤ B) (hp : birkhoffPrimeBound k B < p)
    (hreal : (birkhoffMatrix k (fun i => (pt i : ℝ)) level).det ≠ 0) :
    (birkhoffMatrix k (fun i => (pt i : F)) level).det ≠ 0 := by
  let d : ℤ := (birkhoffMatrix k (fun i => (pt i : ℤ)) level).det
  have hd_real : (d : ℝ) = (birkhoffMatrix k (fun i => (pt i : ℝ)) level).det :=
    intCast_det_birkhoffMatrix pt level
  have hd0 : d ≠ 0 := fun h0 => hreal (by rw [← hd_real, h0, Int.cast_zero])
  have hnat_pos : 0 < d.natAbs := Int.natAbs_pos.mpr hd0
  have hnat_lt : d.natAbs < p := (natAbs_det_birkhoffMatrix_le hB level).trans_lt hp
  rw [← intCast_det_birkhoffMatrix (R := F)]
  intro hzero
  have hdvd : (p : ℤ) ∣ d := (CharP.intCast_eq_zero_iff F p d).mp hzero
  have hdvd_nat : p ∣ d.natAbs := Int.natCast_dvd.mp hdvd
  exact (Nat.le_of_dvd hnat_pos hdvd_nat).not_gt hnat_lt

/-- General Birkhoff nonsingularity over any commutative ring of characteristic
`p > birkhoffPrimeBound k B`: if `pt : Fin k → ℕ` is strictly increasing with `pt i ≤ B`,
`PolyaSatisfied k level Finset.univ`, and `NoSupportedOddSequences (singleRowIncidence k level)`,
then `(birkhoffMatrix k (fun i => (pt i : F)) level).det ≠ 0`. -/
theorem det_birkhoffMatrix_ne_zero_charP_general {F : Type*} [CommRing F] {p k B : ℕ} [CharP F p]
    {pt : Fin k → ℕ} (hpt : StrictMono pt) (hB : ∀ i, pt i ≤ B) {level : Fin k → ℕ}
    (hpolya : PolyaSatisfied k level Finset.univ)
    (hno_odd : NoSupportedOddSequences (singleRowIncidence k level))
    (hp : birkhoffPrimeBound k B < p) :
    (birkhoffMatrix k (fun i => (pt i : F)) level).det ≠ 0 :=
  det_birkhoffMatrix_ne_zero_charP_of_real hB hp
    (det_birkhoffMatrix_ne_zero_real (fun _ _ h => Nat.cast_lt.mpr (hpt h)) hpolya hno_odd)

/-- Monotone-level nonsingularity over any commutative ring of characteristic
`p > birkhoffPrimeBound k B`: if `pt : Fin k → ℕ` is injective with `pt i ≤ B`, levels are
non-decreasing in `pt`, and `PolyaSatisfied k level Finset.univ` holds, then
`(birkhoffMatrix k (fun i => (pt i : F)) level).det ≠ 0`. -/
theorem det_birkhoffMatrix_ne_zero_charP {F : Type*} [CommRing F] {p k B : ℕ} [CharP F p]
    {pt : Fin k → ℕ} (hinj : Function.Injective pt) (hB : ∀ i, pt i ≤ B) {level : Fin k → ℕ}
    (hmono : ∀ i j, pt i < pt j → level i ≤ level j)
    (hpolya : PolyaSatisfied k level Finset.univ)
    (hp : birkhoffPrimeBound k B < p) :
    (birkhoffMatrix k (fun i => (pt i : F)) level).det ≠ 0 :=
  det_birkhoffMatrix_ne_zero_charP_of_real hB hp <|
    det_birkhoffMatrix_ne_zero_real_monotone (Nat.cast_injective.comp hinj)
      (fun i j hij => hmono i j (Nat.cast_lt.mp hij)) hpolya

/-! ### `MonotoneSpanProgram`, `AccessScheme`, and `PMF` privacy over large-characteristic fields -/

/-- Pólya sufficiency for `birkhoffMSP` over any field of characteristic
`p > birkhoffPrimeBound (tailDim + 1) B` (no positivity assumption is needed for acceptance). -/
theorem accepts_birkhoffMSP_charP_of_polya {F Party : Type*} [Field F] {p tailDim B : ℕ}
    [CharP F p] {pt : Party → ℕ} {level : Party → ℕ} {S : Finset Party}
    (hinj : Set.InjOn pt S) (hB : ∀ i ∈ S, pt i ≤ B)
    (hmono : ∀ i ∈ S, ∀ j ∈ S, pt i < pt j → level i ≤ level j)
    (hp : birkhoffPrimeBound (tailDim + 1) B < p)
    (hpolya : PolyaSatisfied (tailDim + 1) level S) :
    (birkhoffMSP tailDim (fun i => (pt i : F)) level).Accepts S := by
  classical
  obtain ⟨T, hTS, hTcard, hTpolya⟩ := exists_card_subset_polyaSatisfied hpolya
  let e : Fin (tailDim + 1) ≃ T := (Fintype.equivFinOfCardEq (by simpa using hTcard)).symm
  let idx : Fin (tailDim + 1) ↪ Party := e.toEmbedding.trans (Function.Embedding.subtype _)
  have himg : Finset.univ.image idx = T := by
    ext q
    simp only [Finset.mem_image, Finset.mem_univ, true_and, idx, Function.Embedding.trans_apply,
      Equiv.toEmbedding_apply, Function.Embedding.coe_subtype]
    exact ⟨fun ⟨a, ha⟩ => ha ▸ (e a).property, fun hq => ⟨e.symm ⟨q, hq⟩, by simp⟩⟩
  have hdet :
      (birkhoffMatrix (tailDim + 1) (fun a => (pt (idx a) : F)) (level ∘ idx)).det ≠ 0 :=
    det_birkhoffMatrix_ne_zero_charP
      (fun a b hab => idx.injective (hinj (hTS (e a).property) (hTS (e b).property) hab))
      (fun a => hB _ (hTS (e a).property))
      (fun a b hab => hmono _ (hTS (e a).property) _ (hTS (e b).property) hab)
      (polyaSatisfied_comp_equiv e hTpolya) hp
  exact (birkhoffMSP tailDim (fun i => (pt i : F)) level).accepts_mono (himg ▸ hTS)
    (accepts_birkhoffMSP_of_isUnit_det idx (isUnit_iff_ne_zero.mpr hdet))

private theorem not_accepts_birkhoffMSP_charP_of_not_polya {F Party : Type*} [Field F]
    {p tailDim B : ℕ} [CharP F p] {pt : Party → ℕ} {level : Party → ℕ} {S : Finset Party}
    (hinj : Set.InjOn pt S) (hpos : ∀ i ∈ S, 0 < pt i) (hB : ∀ i ∈ S, pt i ≤ B)
    (hmono : ∀ i ∈ S, ∀ j ∈ S, pt i < pt j → level i ≤ level j)
    (hp : birkhoffPrimeBound (tailDim + 1) B < p)
    (hnp : ¬ PolyaSatisfied (tailDim + 1) level S) :
    ¬ (birkhoffMSP tailDim (fun i => (pt i : F)) level).Accepts S := by
  classical
  obtain ⟨r, hr, hSr_card, hSr_polya⟩ := exists_minimal_polya_violation hnp
  let Sr := S.filter fun i => level i ≤ r
  let e : Fin r ≃ Sr := (Fintype.equivFinOfCardEq (by simpa [Sr] using hSr_card)).symm
  let pt' : Fin (r + 1) → ℕ := Fin.cons 0 fun j => pt (e j).val
  let lvl' : Fin (r + 1) → ℕ := Fin.cons 0 fun j => level (e j).val
  have hmem : ∀ j : Fin r, (e j).val ∈ S := fun j => (Finset.mem_filter.mp (e j).property).1
  have hpt'_inj : Function.Injective pt' := fun a b hab => by
    cases a using Fin.cases with
    | zero =>
      cases b using Fin.cases with
      | zero => rfl
      | succ b' =>
        have := hpos _ (hmem b')
        simp only [pt', Fin.cons_zero, Fin.cons_succ] at hab
        omega
    | succ a' =>
      cases b using Fin.cases with
      | zero =>
        have := hpos _ (hmem a')
        simp only [pt', Fin.cons_zero, Fin.cons_succ] at hab
        omega
      | succ b' =>
        simp only [pt', Fin.cons_succ] at hab
        exact congrArg Fin.succ (e.injective (Subtype.ext (hinj (hmem a') (hmem b') hab)))
  have hpt'_B : ∀ a, pt' a ≤ B := fun a =>
    Fin.cases (Nat.zero_le B) (fun j => hB _ (hmem j)) a
  have hpt'_mono : ∀ a b : Fin (r + 1), pt' a < pt' b → lvl' a ≤ lvl' b := fun a b hab => by
    cases a using Fin.cases with
    | zero => exact Nat.zero_le _
    | succ a' =>
      cases b using Fin.cases with
      | zero =>
        simp only [pt', Fin.cons_zero, Fin.cons_succ] at hab
        omega
      | succ b' =>
        simp only [pt', lvl', Fin.cons_succ] at hab ⊢
        exact hmono _ (hmem a') _ (hmem b') hab
  have hpolya' : PolyaSatisfied (r + 1) lvl' Finset.univ :=
    polyaSatisfied_cons_zero (fun j => (Finset.mem_filter.mp (e j).property).2)
      (polyaSatisfied_comp_equiv e hSr_polya)
  have hdet : (birkhoffMatrix (r + 1) (fun a => (pt' a : F)) lvl').det ≠ 0 :=
    det_birkhoffMatrix_ne_zero_charP hpt'_inj hpt'_B hpt'_mono hpolya'
      ((birkhoffPrimeBound_mono_left hr B).trans_lt hp)
  have hcast_pt : (fun a => (pt' a : F)) = Fin.cons 0 (fun j => (pt (e j).val : F)) := by
    funext a
    refine Fin.cases ?_ (fun j => ?_) a <;> simp [pt']
  rw [hcast_pt] at hdet
  exact not_accepts_birkhoffMSP_of_isUnit_cons_zero hr e (isUnit_iff_ne_zero.mpr hdet)

/-- Intermediate finite-field step toward Tassa (2004/2007) (#10772): exact authorized-set
characterization of `birkhoffMSP` over any field of characteristic
`p > birkhoffPrimeBound (tailDim + 1) B` for positive monotone natural points `pt i ≤ B`
(computable sharing and reconstruction circuit bounds follow in the efficiency layer). -/
theorem accepts_birkhoffMSP_charP_iff_polya {F Party : Type*} [Field F] {p tailDim B : ℕ}
    [CharP F p] {pt : Party → ℕ} {level : Party → ℕ} {S : Finset Party}
    (hinj : Set.InjOn pt S) (hpos : ∀ i ∈ S, 0 < pt i) (hB : ∀ i ∈ S, pt i ≤ B)
    (hmono : ∀ i ∈ S, ∀ j ∈ S, pt i < pt j → level i ≤ level j)
    (hp : birkhoffPrimeBound (tailDim + 1) B < p) :
    (birkhoffMSP tailDim (fun i => (pt i : F)) level).Accepts S ↔
      PolyaSatisfied (tailDim + 1) level S :=
  ⟨fun hacc => by_contra fun hnp =>
      not_accepts_birkhoffMSP_charP_of_not_polya hinj hpos hB hmono hp hnp hacc,
    accepts_birkhoffMSP_charP_of_polya hinj hB hmono hp⟩

/-- Intermediate finite-field step toward Tassa (2004/2007) (#10772): over injective positive
monotone natural points `pt i ≤ B` in characteristic `p > birkhoffPrimeBound (tailDim + 1) B`,
`birkhoffMSP` recognizes `polyaAccessStructure` (computable sharing and reconstruction circuit
bounds follow in the efficiency layer). -/
theorem birkhoffMSP_accessStructure_charP_eq_polya {F Party : Type*} [Field F] {p tailDim B : ℕ}
    [CharP F p] {pt : Party → ℕ} {level : Party → ℕ}
    (hinj : Function.Injective pt) (hpos : ∀ i, 0 < pt i) (hB : ∀ i, pt i ≤ B)
    (hmono : ∀ i j, pt i < pt j → level i ≤ level j)
    (hp : birkhoffPrimeBound (tailDim + 1) B < p) :
    (birkhoffMSP tailDim (fun i => (pt i : F)) level).accessStructure =
      polyaAccessStructure (tailDim + 1) level := by
  ext S
  exact accepts_birkhoffMSP_charP_iff_polya hinj.injOn (fun i _ => hpos i) (fun i _ => hB i)
    (fun i _ j _ h => hmono i j h) hp

/-- Universal correctness of `birkhoffMSP` relative to `polyaAccessStructure` over any
large-characteristic field (no positivity needed). -/
theorem birkhoffMSP_perfectlyCorrect_charP {F Party : Type*} [Field F] {p tailDim B : ℕ}
    [CharP F p] {pt : Party → ℕ} {level : Party → ℕ}
    (hinj : Function.Injective pt) (hB : ∀ i, pt i ≤ B)
    (hmono : ∀ i j, pt i < pt j → level i ≤ level j)
    (hp : birkhoffPrimeBound (tailDim + 1) B < p) :
    PerfectlyCorrect (polyaAccessStructure (tailDim + 1) level)
      (linearShare (birkhoffMSP tailDim (fun i => (pt i : F)) level))
      (linearReconstruct (birkhoffMSP tailDim (fun i => (pt i : F)) level)) :=
  fun k secret _ hpolya => linearReconstruct_linearShare _ k secret
    (accepts_birkhoffMSP_charP_of_polya hinj.injOn (fun i _ => hB i)
      (fun i _ j _ h => hmono i j h) hp hpolya)

/-- Exact `PMF` secret-independence of unauthorized Birkhoff views under any translation-invariant
key distribution (in particular `PMF.uniformOfFintype` over finite fields) whenever
`¬ PolyaSatisfied (tailDim + 1) level S`. -/
theorem birkhoffMSP_viewDist_eq_of_not_polya {F Party : Type*} [Field F] {p tailDim B : ℕ}
    [CharP F p] {pt : Party → ℕ} {level : Party → ℕ} {S : Finset Party}
    (hinj : Set.InjOn pt S) (hpos : ∀ i ∈ S, 0 < pt i) (hB : ∀ i ∈ S, pt i ≤ B)
    (hmono : ∀ i ∈ S, ∀ j ∈ S, pt i < pt j → level i ≤ level j)
    (hp : birkhoffPrimeBound (tailDim + 1) B < p)
    (hnp : ¬ PolyaSatisfied (tailDim + 1) level S)
    {Q : PMF (LinearKey (birkhoffMSP tailDim (fun i => (pt i : F)) level))}
    (hQ : Q ∈ SourceClass.translationInvariant _) (secret₀ secret₁ : F) :
    AccessStructure.viewDistOf Q
        (linearShare (birkhoffMSP tailDim (fun i => (pt i : F)) level)) S secret₀ =
      AccessStructure.viewDistOf Q
        (linearShare (birkhoffMSP tailDim (fun i => (pt i : F)) level)) S secret₁ :=
  linearView_eq_of_not_accepts _ hQ
    (not_accepts_birkhoffMSP_charP_of_not_polya hinj hpos hB hmono hp hnp) secret₀ secret₁

/-- Vanishing Shannon mutual information between any secret prior and the view of any
Pólya-violating coalition under uniform randomness over a finite field of characteristic
`p > birkhoffPrimeBound (tailDim + 1) B`. -/
theorem birkhoffMSP_mutualInfo_eq_zero_of_not_polya {F Party : Type*} [Field F] [Fintype F]
    {p tailDim B : ℕ} [CharP F p] {pt : Party → ℕ} {level : Party → ℕ} {S : Finset Party}
    (hinj : Set.InjOn pt S) (hpos : ∀ i ∈ S, 0 < pt i) (hB : ∀ i ∈ S, pt i ≤ B)
    (hmono : ∀ i ∈ S, ∀ j ∈ S, pt i < pt j → level i ≤ level j)
    (hp : birkhoffPrimeBound (tailDim + 1) B < p)
    (hnp : ¬ PolyaSatisfied (tailDim + 1) level S) (secretDist : PMF F) :
    PMF.mutualInfo (jointSecretView
      (PMF.uniformOfFintype (LinearKey (birkhoffMSP tailDim (fun i => (pt i : F)) level)))
      (linearShare (birkhoffMSP tailDim (fun i => (pt i : F)) level)) S secretDist) = 0 :=
  (linearUniformAccessScheme
    (birkhoffMSP tailDim (fun i => (pt i : F)) level)).mutualInfo_view_eq_zero
    (Set.mem_singleton _)
    (not_accepts_birkhoffMSP_charP_of_not_polya hinj hpos hB hmono hp hnp) secretDist

/-! ### Concrete `ZMod 2251` witness -/

/-- End-to-end finite-field witness over `ZMod 2251` (`birkhoffPrimeBound 3 5 = 2250 < 2251`):
five parties at points `1, 2, 3, 4, 5` with levels `![0, 0, 1, 1, 1]` and threshold `3` (a
two-level `(1, 3)` conjunctive hierarchical threshold) realize `polyaAccessStructure 3 lvl`,
reconstruct any secret on `{0, 2, 3}`, and satisfy exact `PMF` secret-independence and zero mutual
information on unauthorized `{2, 3, 4}` and `{0, 1}`. -/
private example (r : Fin 2 → ZMod 2251) (secret : ZMod 2251) :
    have : Fact (Nat.Prime 2251) := ⟨by norm_num⟩
    let pt : Fin 5 → ℕ := fun i => i.val + 1
    let lvl : Fin 5 → ℕ := ![0, 0, 1, 1, 1]
    let P := birkhoffMSP 2 (fun i => (pt i : ZMod 2251)) lvl
    birkhoffPrimeBound 3 5 = 2250 ∧
    (linearUniformAccessScheme P).access = polyaAccessStructure 3 lvl ∧
    linearReconstruct P ({0, 2, 3} : Finset (Fin 5)) (fun i => linearShare P r secret i.val) =
      secret ∧
    AccessStructure.viewDistOf (PMF.uniformOfFintype (LinearKey P)) (linearShare P)
      ({2, 3, 4} : Finset (Fin 5)) 4 =
    AccessStructure.viewDistOf (PMF.uniformOfFintype (LinearKey P)) (linearShare P)
      ({2, 3, 4} : Finset (Fin 5)) 6 ∧
    PMF.mutualInfo (jointSecretView (PMF.uniformOfFintype (LinearKey P)) (linearShare P)
      ({0, 1} : Finset (Fin 5)) (PMF.uniformOfFintype (ZMod 2251))) = 0 := by
  intro _ pt lvl P
  have hbound : birkhoffPrimeBound 3 5 = 2250 := by decide
  have hp : birkhoffPrimeBound 3 5 < 2251 := by omega
  have hinj : Function.Injective pt := fun a b h => Fin.ext (Nat.add_right_cancel h)
  have hpos : ∀ i : Fin 5, 0 < pt i := fun i => Nat.succ_pos i.val
  have hB : ∀ i : Fin 5, pt i ≤ 5 := fun i => i.isLt
  have hmono : ∀ i j : Fin 5, pt i < pt j → lvl i ≤ lvl j := fun i j hij => by
    have hlt : i.val < j.val := Nat.lt_of_add_lt_add_right hij
    fin_cases i <;> fin_cases j <;> simp [lvl] at hlt ⊢
  exact ⟨hbound,
    (linearUniformAccessScheme_access P).trans
      (birkhoffMSP_accessStructure_charP_eq_polya hinj hpos hB hmono hp),
    birkhoffMSP_perfectlyCorrect_charP hinj hB hmono hp r secret ({0, 2, 3} : Finset (Fin 5))
      ((polyaAccessStructure_authorized_iff 3 lvl _).mpr (by decide)),
    birkhoffMSP_viewDist_eq_of_not_polya hinj.injOn (fun i _ => hpos i) (fun i _ => hB i)
      (fun i _ j _ h => hmono i j h) hp (by decide)
      (SourceClass.uniformOfFintype_mem_translationInvariant _) 4 6,
    birkhoffMSP_mutualInfo_eq_zero_of_not_polya hinj.injOn (fun i _ => hpos i) (fun i _ => hB i)
      (fun i _ j _ h => hmono i j h) hp (by decide) (PMF.uniformOfFintype (ZMod 2251))⟩

end Cslib.Crypto.Protocols.SecretSharing.Hierarchical
