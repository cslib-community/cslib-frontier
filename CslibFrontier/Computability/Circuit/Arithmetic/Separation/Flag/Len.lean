/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.Normed.Group.Seminorm
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Length functions, matrix blow-ups, and growth over `F₂`

Length functions on groups (`Flag.Len`), averages `Flag.DM` over pairs of invertible matrices over
`F₂`, matrix blow-ups `N ↦ N ⊗ 1` (`Flag.blow`), the growth function `Flag.grow` and contracting
lengths along homomorphisms (`Flag.Good`), and window-size asymptotics (`Flag.exists_log_large`).

## Main definitions

* `Flag.Len`, `Flag.GLM`, `Flag.DM`, `Flag.dg`, `Flag.permU`: group seminorms and matrix averages.
* `Flag.incl`, `Flag.inc`, `Flag.blow`, `Flag.blowC`, `Flag.blowU`: blow-ups of matrices over `F₂`.
* `Flag.grow`, `Flag.Good`: growth function and contracting lengths along homomorphisms.

## Main results

* `Flag.Len.conj`, `Flag.sqrt_sum_le`, `Flag.DM_dg_congr`, `Flag.DM_dg_le`.
* `Flag.blow_mul`, `Flag.blow_dg`, `Flag.blowU_mul`, `Flag.DM_blow`, `Flag.DM_digit`.
* `Flag.grow_mono`, `Flag.good_of_contr`, `Flag.Good.dg_zero`, `Flag.exists_log_large`.

## References

* [Anthropic, *VP ≠ VNP over every field*, paper and Lean formalization][AnthropicVPVNP2026],
  modules `Nc.Flag.Len`, `Nc.Flag.Blow`, `Nc.Flag.Rank`, and `Nc.Flag.Num`
-/

/-! ## Length functions and matrix averages -/

public section

open Finset Matrix

namespace Cslib.Circuits.Arithmetic.Separation.Flag

/-- Length functions on a group, such as `g ↦ dist z (g • z)` for an isometric action: Mathlib's
group seminorms. The abbreviation keeps the Flag-specific quantities (`Len.S`, `Len.T`,
`Len.rms`) available by dot notation; the laws are `map_one_eq_zero`, `map_inv_eq_map`,
`map_mul_le_add` and `apply_nonneg`. -/
abbrev Len (G : Type*) [Group G] := GroupSeminorm G

namespace Len
variable {G : Type*} [Group G] (l : Len G)

theorem conj (g h : G) : l (g * h * g⁻¹) ≤ 2 * l g + l h := by
  have h1 := map_mul_le_add l (g * h) g⁻¹
  rw [map_inv_eq_map l] at h1
  linarith [map_mul_le_add l g h]

end Len

/-- Minkowski's inequality for square sums over a finset, after a coordinatewise bound
`0 ≤ c ≤ a + b`: the triangle inequality in `EuclideanSpace ℝ s`. -/
theorem sqrt_sum_le {α : Type*} (s : Finset α) (a b c : α → ℝ)
    (hc : ∀ i, 0 ≤ c i) (h : ∀ i, c i ≤ a i + b i) :
    √(∑ i ∈ s, c i ^ 2) ≤ √(∑ i ∈ s, a i ^ 2) + √(∑ i ∈ s, b i ^ 2) := by
  refine (Real.sqrt_le_sqrt (sum_le_sum fun i _ => pow_le_pow_left₀ (hc i) (h i) 2)).trans ?_
  have hn := norm_add_le (WithLp.toLp 2 fun i : s => a i : EuclideanSpace ℝ s)
    (WithLp.toLp 2 fun i : s => b i)
  simp only [EuclideanSpace.norm_eq, ← WithLp.toLp_add, Pi.add_apply,
    Real.norm_eq_abs, sq_abs] at hn
  simpa only [Finset.sum_coe_sort s (fun i => (a i + b i) ^ 2),
    Finset.sum_coe_sort s (fun i => a i ^ 2), Finset.sum_coe_sort s (fun i => b i ^ 2)] using hn

/-- The field with two elements. -/
abbrev F2 := ZMod 2

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Invertible matrices. -/
abbrev GLM (ι : Type*) [Fintype ι] [DecidableEq ι] := (Matrix ι ι F2)ˣ

noncomputable instance : Fintype (GLM ι) := Fintype.ofFinite _

/-- The sum of `f(PMQ)²` over invertible `P`, `Q`. -/
@[expose] noncomputable def DM (f : Matrix ι ι F2 → ℝ) (M : Matrix ι ι F2) : ℝ :=
  ∑ p : GLM ι, ∑ q : GLM ι, f ((p : Matrix ι ι F2) * M * (q : Matrix ι ι F2)) ^ 2

theorem DM_mul (f : Matrix ι ι F2 → ℝ) (a b : GLM ι) (M : Matrix ι ι F2) :
    DM f ((a : Matrix ι ι F2) * M * (b : Matrix ι ι F2)) = DM f M := by
  unfold DM
  rw [← Equiv.sum_comp (Equiv.mulRight a)
    (fun p : GLM ι => ∑ q : GLM ι, f ((p : Matrix ι ι F2) * M * (q : Matrix ι ι F2)) ^ 2)]
  refine sum_congr rfl fun p _ => ?_
  rw [← Equiv.sum_comp (Equiv.mulLeft b)
    (fun q : GLM ι => f (((Equiv.mulRight a p : GLM ι) : Matrix ι ι F2) * M *
      (q : Matrix ι ι F2)) ^ 2)]
  refine sum_congr rfl fun q _ => ?_
  simp only [Equiv.coe_mulRight, Equiv.coe_mulLeft, Units.val_mul, Matrix.mul_assoc]

/-- The diagonal idempotent of a set of indices. -/
@[expose] def dg (S : Finset ι) : Matrix ι ι F2 := Matrix.diagonal fun i => if i ∈ S then 1 else 0

omit [Fintype ι] in
theorem dg_empty : dg (∅ : Finset ι) = 0 := by
  simp [dg]

omit [Fintype ι] in
theorem dg_union {S T : Finset ι} (h : Disjoint S T) : dg (S ∪ T) = dg S + dg T := by
  rw [dg, dg, dg, Matrix.diagonal_add]
  refine congrArg Matrix.diagonal (funext fun i => ?_)
  by_cases hS : i ∈ S
  · simp [hS, Finset.disjoint_left.1 h hS]
  · simp [hS]

/-- The unit of a permutation. -/
def permU (σ : Equiv.Perm ι) : GLM ι where
  val := (1 : Matrix ι ι F2).submatrix σ id
  inv := (1 : Matrix ι ι F2).submatrix id σ
  val_inv := by
    ext i j
    simp [Matrix.mul_apply, Matrix.one_apply, σ.injective.eq_iff]
  inv_val := by
    rw [Matrix.submatrix_mul_equiv (1 : Matrix ι ι F2) (1 : Matrix ι ι F2) id σ id]
    simp

theorem permU_conj (σ : Equiv.Perm ι) (M : Matrix ι ι F2) :
    (permU σ : Matrix ι ι F2) * M * ((permU σ)⁻¹ : GLM ι) = M.submatrix σ σ := by
  ext i j
  simp [permU, Matrix.mul_apply, Matrix.one_apply]

theorem DM_dg_congr (f : Matrix ι ι F2 → ℝ) {S T : Finset ι} (h : S.card = T.card) :
    DM f (dg S) = DM f (dg T) := by
  have e : {i // i ∈ T} ≃ {i // i ∈ S} := Fintype.equivOfCardEq (by simp [h])
  have hσ (i : ι) : e.extendSubtype i ∈ S ↔ i ∈ T :=
    ⟨fun hi => by_contra fun hT => e.extendSubtype_not_mem i hT hi, e.extendSubtype_mem i⟩
  rw [← DM_mul f (permU e.extendSubtype) ((permU e.extendSubtype)⁻¹) (dg S), permU_conj]
  congr 1
  ext i j
  simp only [dg, Matrix.submatrix_apply, Matrix.diagonal_apply, e.extendSubtype.injective.eq_iff,
    hσ]

theorem DM_dg_le (f : Matrix ι ι F2 → ℝ) (hf : ∀ M, 0 ≤ f M)
    (hadd : ∀ M N, f (M + N) ≤ f M + f N) {S T : Finset ι} (h : Disjoint S T) :
    √(DM f (dg (S ∪ T))) ≤ √(DM f (dg S)) + √(DM f (dg T)) := by
  unfold DM
  simp only [← Fintype.sum_prod_type']
  refine sqrt_sum_le univ _ _ _ (fun _ => hf _) fun _ => ?_
  rw [dg_union h, Matrix.mul_add, Matrix.add_mul]
  exact hadd _ _

end Cslib.Circuits.Arithmetic.Separation.Flag

end

/-! ## Matrix blow-ups over `F₂` -/

public section

open Finset Matrix

namespace Cslib.Circuits.Arithmetic.Separation.Flag

section Incl

variable {α β γ : Type*} [DecidableEq β]

/-- The inclusion matrix of an embedding `e : α ↪ β`: the columns `e x` of the identity. -/
@[expose] def incl (e : α ↪ β) : Matrix β α F2 := (1 : Matrix β β F2).submatrix id e

theorem incl_apply (e : α ↪ β) (i : β) (x : α) : incl e i x = if i = e x then 1 else 0 :=
  Matrix.one_apply

theorem incl_t_mul_incl [Fintype β] (e : α ↪ β) (e' : γ ↪ β) :
    (incl e)ᵀ * incl e' = (1 : Matrix β β F2).submatrix e e' := by
  rw [incl, incl, Matrix.transpose_submatrix, Matrix.transpose_one,
    ← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id]
  simp

theorem incl_t_mul [Fintype β] [DecidableEq α] (e : α ↪ β) : (incl e)ᵀ * incl e = 1 := by
  rw [incl_t_mul_incl, Matrix.submatrix_one_embedding]

/-- Embeddings with disjoint ranges have orthogonal inclusion matrices. -/
theorem incl_t_mul_eq_zero [Fintype β] (e : α ↪ β) (e' : γ ↪ β) (h : ∀ x y, e x ≠ e' y) :
    (incl e)ᵀ * incl e' = 0 := by
  ext x y
  simp [incl_t_mul_incl, h x y]

end Incl

variable {μ κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]

/-- The inclusion matrix of the embedding `μ × κ ↪ ι` of a blow-up. -/
abbrev inc (e : μ × κ ↪ ι) : Matrix ι (μ × κ) F2 := incl e

omit [Fintype μ] [Fintype κ] in
theorem inc_t_mul (e : μ × κ ↪ ι) : (inc e)ᵀ * inc e = 1 := incl_t_mul e

omit [Fintype ι] in
theorem inc_mul_diag (e : μ × κ ↪ ι) (T : Finset (μ × κ)) :
    inc e * dg T * (inc e)ᵀ = dg (T.map e) := by
  ext i j
  simp only [Matrix.mul_apply, inc, incl_apply, dg, Matrix.transpose_apply, Matrix.diagonal_apply,
    Finset.mem_map, mul_ite, mul_one, mul_zero]
  by_cases hi : ∃ x, e x = i
  · obtain ⟨x, rfl⟩ := hi
    by_cases hj : ∃ y, e y = j
    · obtain ⟨y, rfl⟩ := hj
      by_cases hxy : x = y <;> simp [e.injective.eq_iff, hxy]
    · simp [not_exists.mp hj, fun y => Ne.symm (not_exists.mp hj y)]
  · simp [not_exists.mp hi, fun y => Ne.symm (not_exists.mp hi y)]

/-- The blow-up of a matrix along an embedding. -/
def blow (e : μ × κ ↪ ι) (N : Matrix μ μ F2) : Matrix ι ι F2 :=
  inc e * (Matrix.of fun (i j : μ × κ) => N i.1 j.1 * (1 : Matrix κ κ F2) i.2 j.2) * (inc e)ᵀ

omit [DecidableEq μ] [Fintype ι] in
theorem blow_add (e : μ × κ ↪ ι) (M N : Matrix μ μ F2) :
    blow e (M + N) = blow e M + blow e N := by
  have h (P) : blow e P = inc e * Matrix.kroneckerMap (· * ·) P 1 * (inc e)ᵀ := rfl
  rw [h, h, h, Matrix.add_kronecker, Matrix.mul_add, Matrix.add_mul]

omit [DecidableEq μ] in
theorem blow_mul (e : μ × κ ↪ ι) (M N : Matrix μ μ F2) :
    blow e (M * N) = blow e M * blow e N := by
  classical
  have h (P) : blow e P = inc e * Matrix.kroneckerMap (· * ·) P 1 * (inc e)ᵀ := rfl
  simp only [h, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (inc e)ᵀ (inc e), inc_t_mul, Matrix.one_mul,
    ← Matrix.mul_assoc (Matrix.kroneckerMap _ M 1), ← Matrix.mul_kronecker_mul, Matrix.mul_one]

omit [Fintype ι] in
theorem blow_dg (e : μ × κ ↪ ι) (T : Finset μ) :
    blow e (dg T) = dg ((T ×ˢ (univ : Finset κ)).map e) := by
  unfold blow
  rw [← inc_mul_diag]
  congr 2
  ext ⟨a, c⟩ ⟨b, d⟩
  simp only [dg, Matrix.diagonal_apply, Matrix.one_apply,
    Finset.mem_product, Finset.mem_univ, and_true, Prod.mk.injEq]
  by_cases h1 : a = b <;> by_cases h2 : c = d <;> simp [h1, h2]

/-- The complement of the blow-up of one. -/
def blowC (e : μ × κ ↪ ι) : Matrix ι ι F2 := 1 - blow e 1

theorem blow_mul_blowC (e : μ × κ ↪ ι) (M : Matrix μ μ F2) : blow e M * blowC e = 0 := by
  rw [blowC, Matrix.mul_sub, ← blow_mul, Matrix.mul_one, Matrix.mul_one, sub_self]

theorem blowC_mul_blow (e : μ × κ ↪ ι) (M : Matrix μ μ F2) : blowC e * blow e M = 0 := by
  rw [blowC, Matrix.sub_mul, ← blow_mul, Matrix.one_mul, Matrix.one_mul, sub_self]

theorem blowC_sq (e : μ × κ ↪ ι) : blowC e * blowC e = blowC e := by
  conv_lhs => rw [blowC, Matrix.sub_mul, ← blowC, blow_mul_blowC, Matrix.one_mul, sub_zero]

theorem blow_unit_aux (e : μ × κ ↪ ι) {M N : Matrix μ μ F2} (h : M * N = 1) :
    (blow e M + blowC e) * (blow e N + blowC e) = 1 := by
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, ← blow_mul, h, blow_mul_blowC,
    blowC_mul_blow, blowC_sq, add_zero, zero_add, blowC]
  abel

/-- Blow-ups of invertible matrices, extended by the identity. -/
def blowU (e : μ × κ ↪ ι) (p : GLM μ) : GLM ι where
  val := blow e p + blowC e
  inv := blow e (p⁻¹ : GLM μ) + blowC e
  val_inv := blow_unit_aux e (by rw [← Units.val_mul, mul_inv_cancel, Units.val_one])
  inv_val := blow_unit_aux e (by rw [← Units.val_mul, inv_mul_cancel, Units.val_one])

theorem blowU_mul (e : μ × κ ↪ ι) (p q : GLM μ) (M : Matrix μ μ F2) :
    (blowU e p : Matrix ι ι F2) * blow e M * (blowU e q : Matrix ι ι F2) =
      blow e ((p : Matrix μ μ F2) * M * (q : Matrix μ μ F2)) := by
  change (blow e p + blowC e) * blow e M * (blow e q + blowC e) = _
  rw [Matrix.add_mul, blowC_mul_blow, add_zero, Matrix.mul_add, ← blow_mul, blow_mul_blowC,
    add_zero, ← blow_mul]

/-- The contraction hypothesis of the contracting case for a function on a group: along every
additive map
from μ×μ matrices, full rank is only `s²` times as far as rank one. -/
@[expose] def Contr {G : Type*} [Group G] (l : Len G) (μ : ℕ) (s : ℝ) : Prop :=
  ∀ τ : Matrix (Fin μ) (Fin μ) F2 → G, (∀ M N, τ (M + N) = τ M * τ N) →
    ∀ i, DM (fun M => l (τ M)) (dg univ) ≤ s ^ 2 * DM (fun M => l (τ M)) (dg {i})

theorem DM_blow (e : μ × κ ↪ ι) (f : Matrix ι ι F2 → ℝ) (M : Matrix μ μ F2) :
    ∑ p : GLM ι, ∑ q : GLM ι,
      DM (fun N => f ((p : Matrix ι ι F2) * blow e N * (q : Matrix ι ι F2))) M =
      (Fintype.card (GLM μ) : ℝ) ^ 2 * DM f (blow e M) := by
  have h (a b : GLM μ) : ∑ p : GLM ι, ∑ q : GLM ι,
      f ((p : Matrix ι ι F2) * blow e ((a : Matrix μ μ F2) * M * (b : Matrix μ μ F2)) *
        (q : Matrix ι ι F2)) ^ 2 = DM f (blow e M) := by
    rw [← blowU_mul, ← DM_mul f (blowU e a) (blowU e b) (blow e M)]; rfl
  simp only [DM] at h ⊢
  calc _ = ∑ a : GLM μ, ∑ p : GLM ι, ∑ q : GLM ι, ∑ b : GLM μ, _ :=
        (sum_congr rfl fun _ _ => sum_comm).trans sum_comm
    _ = ∑ a : GLM μ, ∑ b : GLM μ, ∑ p : GLM ι, ∑ q : GLM ι, _ :=
        sum_congr rfl fun _ _ => (sum_congr rfl fun _ _ => sum_comm).trans sum_comm
    _ = _ := by simp only [h, sum_const, card_univ, nsmul_eq_mul]; ring

variable {G : Type*} [Group G]

omit [DecidableEq κ] in
theorem DM_digit (l : Len G) {m : ℕ} {s : ℝ} (hC : Contr l m s)
    (τ : Matrix ι ι F2 → G) (hτ : ∀ M N, τ (M + N) = τ M * τ N) (e : Fin m × κ ↪ ι) (i : Fin m) :
    DM (fun M => l (τ M)) (dg ((univ : Finset (Fin m × κ)).map e)) ≤
      s ^ 2 * DM (fun M => l (τ M)) (dg ((({i} : Finset (Fin m)) ×ˢ univ).map e)) := by
  classical
  have : 0 < Fintype.card (GLM (Fin m)) := Fintype.card_pos
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < (Fintype.card (GLM (Fin m)) : ℝ) ^ 2)
  rw [mul_left_comm, ← univ_product_univ, ← blow_dg, ← blow_dg, ← DM_blow, ← DM_blow]
  simp_rw [mul_sum]
  exact sum_le_sum fun p _ => sum_le_sum fun q _ =>
    hC (fun N => τ ((p : Matrix ι ι F2) * blow e N * (q : Matrix ι ι F2)))
      (fun M N => by rw [blow_add, Matrix.mul_add, Matrix.add_mul, hτ]) i

end Cslib.Circuits.Arithmetic.Separation.Flag

end

/-! ## Growth functions and contracting lengths -/

public section

open Finset Matrix

namespace Cslib.Circuits.Arithmetic.Separation.Flag

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Type*} [Group G]

/-- The growth allowed by the contraction. -/
@[expose] noncomputable def grow (m : ℕ) (s : ℝ) (r : ℕ) : ℝ :=
  m * (Nat.log m r + 1) * s ^ Nat.log m r

theorem grow_nonneg (m : ℕ) {s : ℝ} (hs : 1 ≤ s) (r : ℕ) : 0 ≤ grow m s r := by
  unfold grow
  positivity

theorem grow_mono (m : ℕ) {s : ℝ} (hs : 1 ≤ s) {r r' : ℕ} (h : r ≤ r') :
    grow m s r ≤ grow m s r' := by
  unfold grow
  have hl : Nat.log m r ≤ Nat.log m r' := Nat.log_mono_right h
  have : 0 ≤ s ^ Nat.log m r := by positivity
  gcongr

/-- Facts about `f = l ∘ τ`. -/
structure Good (f : Matrix ι ι F2 → ℝ) (m : ℕ) (s : ℝ) : Prop where
  nonneg : ∀ M, 0 ≤ f M
  zero : f 0 = 0
  add : ∀ M N, f (M + N) ≤ f M + f N
  digit : ∀ (q : ℕ) (e : Fin m × Fin q ↪ ι) (i : Fin m),
    DM f (dg ((univ : Finset (Fin m × Fin q)).map e)) ≤
      s ^ 2 * DM f (dg ((({i} : Finset (Fin m)) ×ˢ univ).map e))

theorem good_of_contr (l : Len G) {m : ℕ} {s : ℝ} (hC : Contr l m s)
    (τ : Matrix ι ι F2 → G) (hτ : ∀ M N, τ (M + N) = τ M * τ N) :
    Good (fun M => l (τ M)) m s where
  nonneg _ := apply_nonneg l _
  zero := by
    have : τ 0 = 1 := by simpa using hτ 0 0
    simp only [this, map_one_eq_zero l]
  add M N := hτ M N ▸ map_mul_le_add l _ _
  digit _ e i := DM_digit l hC τ hτ e i

variable {f : Matrix ι ι F2 → ℝ} {m : ℕ} {s : ℝ}

theorem Good.dg_zero (h : Good f m s) : DM f (dg (∅ : Finset ι)) = 0 := by
  simp [DM, dg_empty, h.zero]

end Cslib.Circuits.Arithmetic.Separation.Flag

end

/-! ## Window-size asymptotics -/

public section

open Finset Filter Topology

namespace Cslib.Circuits.Arithmetic.Separation.Flag

theorem exists_log_large {ρ ε : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (hε : 0 < ε) :
    ∃ L0 : ℕ, ∀ L ≥ L0, ((L : ℝ) + 1) ^ 4 * ρ ^ L ≤ ε := by
  have h := tendsto_pow_const_mul_const_pow_of_abs_lt_one 4 (r := ρ) ((abs_of_pos h0).trans_lt h1)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h.eventually (gt_mem_nhds (mul_pos hε h0)))
  refine ⟨N, fun L hL => le_of_lt (lt_of_mul_lt_mul_right ?_ h0.le)⟩
  calc ((L : ℝ) + 1) ^ 4 * ρ ^ L * ρ = ((L : ℝ) + 1) ^ 4 * ρ ^ (L + 1) := by rw [pow_succ]; ring
    _ < ε * ρ := by simpa using hN (L + 1) (Nat.le_add_right_of_le hL)

end Cslib.Circuits.Arithmetic.Separation.Flag

end
