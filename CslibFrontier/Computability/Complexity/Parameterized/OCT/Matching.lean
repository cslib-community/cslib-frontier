/-
Copyright (c) 2026 SiliconRaven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SiliconRaven
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Polynomial.Div
import CslibFrontier.Algorithms.Matching.MVV
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue

/-!
# Simultaneous integer labeling of matchable minors

The external input is a universally isolating family of nonnegative weights on
the full square grid. The interpolant uses unnormalized integer Lagrange
factors. At each grid point, its matrix is a nonzero scalar times the
corresponding weighted matrix. Divisibility of differences of polynomial
values allows one large substitution point to preserve every good minor.
The formula and its size bound only involve the original grid and weights.

## Main definitions

* `Cslib.Complexity.OCT.Matching.Isolates` requires a unique minimum for a matchable minor.
* `Cslib.Complexity.OCT.Matching.label` evaluates a single matrix for all choices of minor.

## Main results

* `Cslib.Complexity.OCT.Matching.Universal.label_det_map` characterizes nonvanishing
  minors after mapping the labels to a characteristic-zero ring.
* `Cslib.Complexity.OCT.Matching.label_bound` bounds each entry in terms of the grid
  and weight bounds.

## References

Adapted from SiliconRaven's [OCT/Matching.lean][original].

[original]: https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/Matching.lean
-/

public section

namespace Cslib.Complexity.OCT.Matching
open Matrix Finset

variable {R C ι : Type*} [Fintype ι] {n : ℕ}

/-- The isolation property for one square minor. -/
@[expose] def Isolates (E : R → C → Prop) (w : Fin n → R → C → ℕ) (r : ι ↪ R) (c : ι ↪ C) : Prop :=
  (∃ σ : Equiv.Perm ι, ∀ i, E (r (σ i)) (c i)) →
    ∃ j σ, (∀ i, E (r (σ i)) (c i)) ∧
      ∀ τ : Equiv.Perm ι, τ ≠ σ → (∀ i, E (r (τ i)) (c i)) →
        ∑ i, w j (r (σ i)) (c i) < ∑ i, w j (r (τ i)) (c i)

/-- Grid matrix before scaling by the diagonal interpolation factor. -/
@[expose] def weighted (E : R → C → Prop) [DecidableRel E] (w : R → C → ℕ) : Matrix R C ℤ :=
  fun a b => if E a b then 2 ^ w a b else 0

private theorem unsupported_prod (E : ι → ι → Prop) (A : Matrix ι ι ℤ)
    (supp : ∀ a b, ¬ E a b → A a b = 0) (σ : Equiv.Perm ι) (h : ¬ ∀ i, E (σ i) i) :
    (∏ i, A (σ i) i) = 0 := by
  obtain ⟨i, hi⟩ := not_forall.mp h
  exact Finset.prod_eq_zero (mem_univ i) (supp _ _ hi)

variable [DecidableEq ι]

-- The Edmonds matrix indexes a permutation by rows, whereas here columns index it.
open Cslib.Algorithms.Matching in
private theorem weighted_det (E : ι → ι → Prop) [DecidableRel E] (w : ι → ι → ℕ)
    (σ : Equiv.Perm ι) (h : ∀ i, E (σ i) i)
    (hmin : ∀ τ : Equiv.Perm ι, τ ≠ σ → (∀ i, E (τ i) i) →
      ∑ i, w (σ i) i < ∑ i, w (τ i) i) :
    (weighted E w).det ≠ 0 := by
  let G := fun p : ι × ι => decide (E p.2 p.1)
  let W := fun p : ι × ι => w p.2 p.1
  have he : (weighted E w)ᵀ = weightedEdmonds G W := by
    ext i j
    simp [weighted, weightedEdmonds_apply, G, W]
  rw [← det_transpose, he]
  apply det_weightedEdmonds_ne_zero (σ₀ := σ)
  rw [isUniqueMinMatching_iff]
  simp only [mem_perfectMatchings, G, decide_eq_true_eq, matchingWeight_def, W]
  exact ⟨h, fun τ hτ hn => hmin τ hn hτ⟩

/-- Unnormalized integer Lagrange factor. -/
@[expose] def lagrange {K : Type*} [CommRing K] (x : K) (j : Fin n) : K :=
  ∏ i ∈ univ.erase j, (x - i.val)

/-- Evaluate the interpolant directly, without constructing polynomial coefficients. -/
@[expose] def interpolate {K : Type*} [CommRing K] (x : K) (A : Fin n → Matrix R C ℤ) :
    Matrix R C K := fun a b => ∑ j, lagrange x j * (A j a b : K)

private theorem lagrange_ne_zero (j : Fin n) : lagrange (j.val : ℤ) j ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  have := ne_of_mem_erase hi
  omega

private theorem interpolate_grid (A : Fin n → Matrix R C ℤ) (j : Fin n) :
    interpolate (j.val : ℤ) A = lagrange (j.val : ℤ) j • A j := by
  ext a b
  simp only [interpolate, Int.cast_id, Matrix.smul_apply, smul_eq_mul]
  apply Finset.sum_eq_single j
  · intro i _ hi
    have hx : lagrange (j.val : ℤ) i = 0 :=
      Finset.prod_eq_zero (mem_erase.mpr ⟨hi.symm, mem_univ _⟩) (sub_self _)
    rw [hx, zero_mul]
  · simp

private theorem interpolate_det_eval (A : Fin n → Matrix ι ι ℤ) (x : ℤ) :
    Polynomial.eval x (interpolate (Polynomial.X : Polynomial ℤ) A).det =
      (interpolate x A).det := by
  rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
  apply congrArg Matrix.det
  ext a b
  simp [RingHom.mapMatrix_apply, interpolate, lagrange, Polynomial.eval_finsetSum,
    Polynomial.eval_prod]

private theorem lagrange_bound {t B : ℤ} (hB : 1 ≤ B) (ht : ∀ i : Fin n, |t - i.val| ≤ B)
    (j : Fin n) : |lagrange t j| ≤ B ^ n := by
  rw [lagrange, Finset.abs_prod]
  calc
    _ ≤ ∏ _i ∈ univ.erase j, B :=
      Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => ht i)
    _ ≤ B ^ n := by
      simp only [prod_const]
      apply pow_le_pow_right₀ hB
      simp

/-- A polynomially bounded exponent for the common substitution point. -/
@[expose] def exponent (L n W : ℕ) := L * L + (n * n + W) * L + n + 1

/-- Common evaluation point for all minors of order at most `L`. -/
@[expose] def point (L n W : ℕ) : ℤ := 2 ^ exponent L n W

private theorem two_bound (n : ℕ) : (n : ℤ) < 2 ^ n := by
  exact_mod_cast Nat.lt_two_pow_self (n := n)

private theorem grid_bound {L W : ℕ} (A : Fin n → Matrix ι ι ℤ)
    (hA : ∀ j a b, |A j a b| ≤ 2 ^ W) (hL : Fintype.card ι ≤ L) (j : Fin n) :
    |(interpolate (j.val : ℤ) A).det| < point L n W - j.val := by
  have hg : |lagrange (j.val : ℤ) j| ≤ 2 ^ (n * n) := by
    rw [pow_mul]
    refine lagrange_bound (one_le_pow₀ (by decide)) ?_ _
    intro i
    rw [abs_le]
    have := two_bound n
    omega
  have he (a b : ι) : |interpolate (j.val : ℤ) A a b| ≤ 2 ^ (n * n + W) := by
    rw [interpolate_grid, Matrix.smul_apply, smul_eq_mul, abs_mul, pow_add]
    exact mul_le_mul hg (hA j a b) (abs_nonneg _) (by positivity)
  have hf : (L.factorial : ℤ) ≤ 2 ^ (L * L) := by
    calc
      _ ≤ (L : ℤ) ^ L := by exact_mod_cast Nat.factorial_le_pow L
      _ ≤ _ := by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) (two_bound L).le _
  let k := L * L + (n * n + W) * L
  have hdet := Matrix.det_le (abv := AbsoluteValue.abs)
    (A := interpolate (j.val : ℤ) A) (x := (2 : ℤ) ^ (n * n + W)) he
  simp only [AbsoluteValue.abs_apply, nsmul_eq_mul] at hdet
  have hd : |(interpolate (j.val : ℤ) A).det| ≤ 2 ^ k :=
    hdet.trans (by
      rw [show (2 : ℤ)^k = 2^(L * L) * (2^(n * n + W))^L by rw [← pow_mul, ← pow_add]]
      exact mul_le_mul ((Nat.cast_le.mpr (Nat.factorial_le hL)).trans hf)
        (pow_le_pow_right₀ (one_le_pow₀ (by decide)) hL) (by positivity) (by positivity))
  have hk : (2 : ℤ)^k ≤ 2^(k + n) := pow_le_pow_right₀ (by decide) (by omega)
  have hn : (2 : ℤ)^n ≤ 2^(k + n) := pow_le_pow_right₀ (by decide) (by omega)
  have := two_bound n
  change _ < 2 ^ (k + n + 1) - _
  rw [pow_succ]
  omega

/-- A vanishing specialization would make the distance to each grid point divide
its determinant, impossible at a good grid point. -/
private theorem interpolate_det {L W : ℕ} (A : Fin n → Matrix ι ι ℤ)
    (hA : ∀ j a b, |A j a b| ≤ 2 ^ W) (hL : Fintype.card ι ≤ L)
    (j : Fin n) (hj : (A j).det ≠ 0) :
    (interpolate (point L n W) A).det ≠ 0 := by
  have hg : (interpolate (j.val : ℤ) A).det ≠ 0 := by
    rw [interpolate_grid, Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (lagrange_ne_zero j)) hj
  intro hz
  have hd := Polynomial.sub_dvd_eval_sub (point L n W) (j.val : ℤ)
    (interpolate (Polynomial.X : Polynomial ℤ) A).det
  rw [interpolate_det_eval, interpolate_det_eval, hz, zero_sub, dvd_neg, ← dvd_abs] at hd
  exact (grid_bound A hA hL j).not_ge (Int.le_of_dvd (abs_pos.mpr hg) hd)

/-- Explicit integer labels. Only the grid size, weight and order bounds enter
the evaluation point. In particular no enumeration of minors is needed. -/
@[expose] def label (E : R → C → Prop) [DecidableRel E] (w : Fin n → R → C → ℕ) (L W : ℕ) :
    Matrix R C ℤ :=
  interpolate (point L n W) (fun j => weighted E (w j))

theorem label_zero (E : R → C → Prop) [DecidableRel E] (w : Fin n → R → C → ℕ)
    (L W : ℕ) (a : R) (b : C) (h : ¬ E a b) : label E w L W a b = 0 := by
  simp [label, interpolate, weighted, h]

private theorem weighted_bound (E : R → C → Prop) [DecidableRel E] (w : R → C → ℕ)
    {W : ℕ} (hw : ∀ a b, w a b ≤ W) (a : R) (b : C) :
    |weighted E w a b| ≤ 2 ^ W := by
  by_cases h : E a b
  · simp only [weighted, ite_eq_left h, abs_pow, abs_two]
    exact pow_le_pow_right₀ (by decide) (hw a b)
  · simp [weighted, h]

/-- The same labeling works for every minor isolated by at least one list member. -/
private theorem label_det (E : R → C → Prop) [DecidableRel E] (w : Fin n → R → C → ℕ)
    {L W : ℕ} (hw : ∀ j a b, w j a b ≤ W) (r : ι ↪ R) (c : ι ↪ C)
    (hL : Fintype.card ι ≤ L) (hi : Isolates E w r c) :
    ((label E w L W).submatrix r c).det ≠ 0 ↔
      ∃ σ : Equiv.Perm ι, ∀ i, E (r (σ i)) (c i) := by
  constructor
  · intro hd
    by_contra hm
    apply hd
    rw [Matrix.det_apply']
    apply Finset.sum_eq_zero
    intro σ _
    rw [unsupported_prod (fun a b => E (r a) (c b)) ((label E w L W).submatrix r c)
      (fun a b => label_zero E w L W (r a) (c b)) σ (fun h => hm ⟨σ, h⟩), mul_zero]
  · intro hm
    obtain ⟨j, σ, hσ, hmin⟩ := hi hm
    let A := fun i => (weighted E (w i)).submatrix r c
    have hj : (A j).det ≠ 0 :=
      weighted_det (fun a b => E (r a) (c b)) (fun a b => w j (r a) (c b)) σ hσ hmin
    exact interpolate_det A (fun i a b => weighted_bound E _ (hw i) (r a) (c b)) hL j hj

/-- The magnitude has a polynomial bit bound in the list parameters. -/
theorem label_bound (E : R → C → Prop) [DecidableRel E] (w : Fin n → R → C → ℕ)
    {L W : ℕ} (hw : ∀ j a b, w j a b ≤ W) (a : R) (b : C) :
    |label E w L W a b| ≤ 2 ^ (n + exponent L n W * n + W) := by
  let t := point L n W
  have h1 : 1 ≤ t := one_le_pow₀ (by decide)
  have hn : (n : ℤ) < t := (two_bound n).trans_le
    (pow_le_pow_right₀ (by decide) (by unfold exponent; omega))
  have hf (j : Fin n) : |lagrange t j| ≤ t ^ n := by
    refine lagrange_bound h1 ?_ j
    intro i
    rw [abs_le]
    omega
  unfold label interpolate
  simp only [Int.cast_id]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j : Fin n, t ^ n * 2 ^ W := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul (hf j) (weighted_bound E _ (hw j) a b) (abs_nonneg _) (by positivity)
    _ ≤ _ := by
      simp only [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, t, point,
        pow_add, pow_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_right (two_bound n).le (by positivity)

/-- Universal isolation premise on full-size bipartite graphs. -/
@[expose] def Universal {L : ℕ} (w : Fin n → Fin L → Fin L → ℕ) : Prop :=
  ∀ E : Fin L → Fin L → Prop, Isolates E w (.refl _) (.refl _)

omit [DecidableEq ι] in
/-- Pad with forced edges on the complement of the given row and column images. -/
private theorem Universal.restrict {L : ℕ} {w : Fin n → Fin L → Fin L → ℕ}
    (hu : Universal w) (r c : ι ↪ Fin L) (P : ι → ι → Prop) :
    Isolates P (fun j a b => w j (r a) (c b)) (.refl _) (.refl _) := by
  classical
  obtain ⟨p, hp⟩ := Equiv.Perm.exists_extending_pair c r c.injective r.injective
  let lift (σ : Equiv.Perm ι) := (σ.viaFintypeEmbedding c).trans p
  have hl (σ : Equiv.Perm ι) (i : ι) : lift σ (c i) = r (σ i) := by simp [lift, hp]
  have ho (σ : Equiv.Perm ι) (x : Fin L) (h : x ∉ Set.range c) : lift σ x = p x := by
    simp [lift, Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _ h]
  let E (a b : Fin L) :=
    (∃ i k, r i = a ∧ c k = b ∧ P i k) ∨ (b ∉ Set.range c ∧ a = p b)
  have he (σ : Equiv.Perm ι) (h : ∀ i, P (σ i) i) : ∀ b, E (lift σ b) b := by
    intro b
    by_cases hb : b ∈ Set.range c
    · obtain ⟨i, rfl⟩ := hb
      exact Or.inl ⟨σ i, i, (hl σ i).symm, rfl, h i⟩
    · exact Or.inr ⟨hb, ho σ b hb⟩
  rintro ⟨σ₀, h₀⟩
  obtain ⟨j, τ, hτ, hmin⟩ := hu E ⟨lift σ₀, he σ₀ h₀⟩
  change ∀ x, E (τ x) x at hτ
  have hin (i : ι) : ∃ k, r k = τ (c i) ∧ P k i := by
    rcases hτ (c i) with ⟨k, s, hk, hs, hh⟩ | ⟨hx, _⟩
    · exact ⟨k, hk, c.injective hs ▸ hh⟩
    · exact (hx ⟨i, rfl⟩).elim
  choose f hf hfP using hin
  have hfi : Function.Injective f := by
    intro a b hab
    exact c.injective (τ.injective (by rw [← hf, ← hf, hab]))
  let σ := Equiv.ofBijective f hfi.bijective_of_finite
  have hτ' : lift σ = τ := by
    ext x : 1
    by_cases hx : x ∈ Set.range c
    · obtain ⟨i, rfl⟩ := hx
      exact (hl σ i).trans (hf i)
    · rcases hτ x with ⟨_, i, _, hi, _⟩ | ⟨_, heq⟩
      · exact (hx ⟨i, hi⟩).elim
      · exact (ho σ x hx).trans heq.symm
  let S := univ.map c
  have weight (s : Equiv.Perm ι) :
      ∑ x, w j (lift s x) x =
        (∑ x ∈ univ \ S, w j (p x) x) + ∑ i, w j (r (s i)) (c i) := by
    rw [← Finset.sum_sdiff (subset_univ S)]
    congr 1
    · apply Finset.sum_congr rfl
      intro x hx
      rw [ho s x (by simpa [S] using (mem_sdiff.mp hx).2)]
    · simp [S, hl]
  refine ⟨j, σ, hfP, ?_⟩
  intro s hs hsP
  have hne : lift s ≠ τ := by
    intro hh
    apply hs
    ext i
    apply r.injective
    rw [← hl, ← hl, hτ', hh]
  have hlt := hmin (lift s) hne (he s hsP)
  change ∑ x, w j (τ x) x < ∑ x, w j (lift s x) x at hlt
  rw [← hτ', weight, weight] at hlt
  exact Nat.lt_of_add_lt_add_left hlt

/-- The matrix labeling lemma for a rectangular pattern embedded in an L by L grid. -/
private theorem Universal.label_det {L W : ℕ} {w : Fin n → Fin L → Fin L → ℕ}
    (hu : Universal w) (hw : ∀ j a b, w j a b ≤ W)
    (E : R → C → Prop) [DecidableRel E] (u : R ↪ Fin L) (v : C ↪ Fin L)
    (r : ι ↪ R) (c : ι ↪ C) :
    ((label E (fun j a b => w j (u a) (v b)) L W).submatrix r c).det ≠ 0 ↔
      ∃ σ : Equiv.Perm ι, ∀ i, E (r (σ i)) (c i) := by
  apply Matching.label_det _ _ (fun j a b => hw j (u a) (v b)) r c
  · simpa using Fintype.card_le_of_injective _ (r.trans u).injective
  · exact hu.restrict (r.trans u) (c.trans v) (fun a b => E (r a) (c b))

/-- The integer labels may be used unchanged over the rationals. -/
theorem Universal.label_det_map {L W : ℕ} {w : Fin n → Fin L → Fin L → ℕ}
    (hu : Universal w) (hw : ∀ j a b, w j a b ≤ W)
    (E : R → C → Prop) [DecidableRel E] (u : R ↪ Fin L) (v : C ↪ Fin L)
    (r : ι ↪ R) (c : ι ↪ C) (K : Type*) [CommRing K] [CharZero K] :
    (((label E (fun j a b => w j (u a) (v b)) L W).map
      (Int.castRingHom K)).submatrix r c).det ≠ 0 ↔
      ∃ σ : Equiv.Perm ι, ∀ i, E (r (σ i)) (c i) := by
  let A := (label E (fun j a b => w j (u a) (v b)) L W).submatrix r c
  change ((Int.castRingHom K).mapMatrix A).det ≠ 0 ↔ _
  rw [← RingHom.map_det]
  change (A.det : K) ≠ 0 ↔ _
  rw [Int.cast_ne_zero]
  exact hu.label_det hw E u v r c

-- The premise is inhabited even on an empty grid. A list indexed by all permutations
-- gives each matching its own zero-weight edges. No small list size follows from this.
private example (L : ℕ) :
    ∃ n, ∃ w : Fin n → Fin L → Fin L → ℕ, Universal w ∧ ∀ j a b, w j a b ≤ 1 := by
  let e := Fintype.equivFin (Equiv.Perm (Fin L))
  let w := fun j a b => if a = e.symm j b then 0 else 1
  refine ⟨_, w, ?_, fun j a b => by unfold w; split <;> decide⟩
  rintro E ⟨σ, hσ⟩
  refine ⟨e σ, σ, hσ, ?_⟩
  intro τ hn _
  obtain ⟨i, hi⟩ : ∃ i, τ i ≠ σ i := not_forall.mp fun h => hn (Equiv.ext h)
  simp only [w, Function.Embedding.refl_apply, Equiv.symm_apply_apply, ↓reduceIte, sum_const_zero]
  exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨i, mem_univ _, by simp [hi]⟩

end Cslib.Complexity.OCT.Matching
