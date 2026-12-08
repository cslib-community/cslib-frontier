/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.Operations
public import CslibFrontier.Computability.Communication.Rank
public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Foundations.Data.BitString.Parity
public import Mathlib.Analysis.Real.Sqrt
import CslibFrontier.Foundations.Analysis.BernoulliInequality
import CslibFrontier.Foundations.BooleanAnalysis.FourierBitVal
import CslibFrontier.Foundations.Data.BitString.ZModSpace
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tsang–Wong–Xie–Zhang XOR Log-Rank and Parity Decision Tree Upper Bound

This module formalizes the classical [TsangWongXieZhang2013] upper bound relating Fourier
sparsity, parity decision tree complexity, real communication-matrix rank, and deterministic
communication complexity of XOR-composed Boolean functions `F(x, y) = f(x + y)` on `ι → Bool`:

1. **Exact Fourier-sparsity / XOR-rank identity**: over `ℝ`, the Hadamard matrix
   `H_{x, S} = χ_S(x)` satisfies `(2⁻ⁿ Hᵀ) H = I` and factors `g(x + y)` as
   `H · diag(ĝ) · Hᵀ`. Hence `(communicationMatrix ℝ (f ∘ XOR)).rank = fourierSparsity f`
   (nonzero `0/1`-valued Fourier coefficients) and `(signMatrix ℝ (f ∘ XOR)).rank =
   fourierSparsitySign f` (nonzero `±1`-valued Fourier coefficients), differing by at most `1`
   on `∅`.
2. **Parity decision trees and XOR protocols**: `ParityDecisionTree ι β` queries arbitrary
   parities `parityOn S x` and satisfies `D^{cc}(f ∘ XOR) ≤ 2 · PDT(f)` via the `2`-bit
   Alice–Bob XOR evaluation protocol `ParityDecisionTree.toXorProtocol`.
3. **Affine coset restriction and folding collapse**: restricting `f` to an affine subspace
   `a + im(L)` pulls back Fourier coefficients along the adjoint `S ↦ adj S`, preserving spectral
   norm `‖·‖₁` and sparsity, and if one coset is constant, every nonempty `adj`-fiber in
   `supp(f̂)` has size at least `2`, forcing every other coset to be constant or have sparsity
   at most `(s + 1) / 2`.
4. **Monochromatic affine subspace**: any nonconstant `f` of `±1`-sparsity `s` and spectral norm
   `< m` admits a monochromatic affine subspace of codimension at most `m · ⌈log₂(s + 1)⌉` by
   finding a large non-empty Fourier coefficient `|ĝ₀₁(T*)| ≥ p / m` and applying Bernoulli's
   inequality (`((m - 1) / m)^m ≤ 1 / 2`).
5. **Main upper bounds**: induction on `s` yields `PDT(f) ≤ 20 · √s · ⌈log₂(s + 1)⌉` and
   `D^{cc}(f ∘ XOR) ≤ 60 · √r · (⌈log₂(r + 1)⌉ + 1)` for `r = rank(M_{f ∘ XOR})`.

## References

* [H. Y. Tsang, C. H. Wong, N. Xie, S. Zhang, *Fourier Sparsity, Spectral Norm, and the
  Log-Rank Conjecture*][TsangWongXieZhang2013]
-/

public section

namespace Cslib.Communication

open Finset BitString
open scoped BigOperators Matrix

/-! ### Part 1: Fourier sparsity and exact XOR matrix rank -/

section FourierRank

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The set of parities `S : Finset ι` on which a real-valued function `g : (ι → Bool) → ℝ` has
nonzero Fourier coefficient. -/
@[expose] noncomputable def fourierSupport (g : (ι → Bool) → ℝ) : Finset (Finset ι) :=
  Finset.univ.filter fun S : Finset ι => BitString.fourierCoeff g S ≠ 0

/-- The `0/1`-Fourier sparsity of `f : (ι → Bool) → Bool`: the number of nonzero Fourier
coefficients of `fun x => BitString.bitVal ℝ (f x)`. -/
@[expose] noncomputable def fourierSparsity (f : (ι → Bool) → Bool) : ℕ :=
  #(fourierSupport fun x => BitString.bitVal ℝ (f x))

/-- The `±1`-Fourier sparsity of `f : (ι → Bool) → Bool`: the number of nonzero Fourier
coefficients of `fun x => BitString.signVal (f x)`. -/
@[expose] noncomputable def fourierSparsitySign (f : (ι → Bool) → Bool) : ℕ :=
  #(fourierSupport fun x => BitString.signVal (f x))

/-- The Fourier `L₁` (spectral) norm `∑ S, |f̂(S)|` of `fun x => BitString.signVal (f x)`. -/
@[expose] noncomputable def spectralNorm (f : (ι → Bool) → Bool) : ℝ :=
  ∑ S : Finset ι, |BitString.fourierCoeff (fun x => BitString.signVal (f x)) S|

/-- Every Boolean function has `±1`-Fourier sparsity at least `1` by Parseval's identity. -/
theorem one_le_fourierSparsitySign (f : (ι → Bool) → Bool) : 1 ≤ fourierSparsitySign f := by
  by_contra hlt
  have h0 : fourierSparsitySign f = 0 := by omega
  unfold fourierSparsitySign fourierSupport at h0
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
  have hzero : ∀ S : Finset ι,
      BitString.fourierCoeff (fun x => BitString.signVal (f x)) S = 0 := fun S =>
    not_not.mp (h0 (Finset.mem_univ S))
  have hsum := BitString.sum_fourierCoeff_sq_signVal f
  simp [hzero] at hsum

/-- Cauchy–Schwarz upper bound on the spectral norm: `spectralNorm f ≤ √(fourierSparsitySign f)`. -/
theorem spectralNorm_le_sqrt_fourierSparsitySign (f : (ι → Bool) → Bool) :
    spectralNorm f ≤ √(fourierSparsitySign f : ℝ) := by
  refine Real.le_sqrt_of_sq_le ?_
  let supp := fourierSupport fun x => BitString.signVal (f x)
  have hsplit : spectralNorm f =
      ∑ S ∈ supp, |BitString.fourierCoeff (fun x => BitString.signVal (f x)) S| := by
    rw [spectralNorm]
    refine (Finset.sum_subset (Finset.subset_univ supp) ?_).symm
    intro S _ hS
    simp only [supp, fourierSupport, Finset.mem_filter, Finset.mem_univ, true_and,
      not_not] at hS
    simp [hS]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq supp (fun _ => (1 : ℝ))
    (fun S => |BitString.fourierCoeff (fun x => BitString.signVal (f x)) S|)
  have hsq : ∑ S ∈ supp,
      |BitString.fourierCoeff (fun x => BitString.signVal (f x)) S| ^ 2 = 1 := by
    simp_rw [sq_abs]
    rw [← BitString.sum_fourierCoeff_sq_signVal f]
    refine Finset.sum_subset (Finset.subset_univ supp) ?_
    intro S _ hS
    simp only [supp, fourierSupport, Finset.mem_filter, Finset.mem_univ, true_and,
      not_not] at hS
    simp [hS]
  rw [hsplit]
  have hone : ∑ S ∈ supp, (1 : ℝ) *
      |BitString.fourierCoeff (fun x => BitString.signVal (f x)) S| =
      ∑ S ∈ supp, |BitString.fourierCoeff (fun x => BitString.signVal (f x)) S| := by
    simp
  have honesq : (∑ _S ∈ supp, (1 : ℝ) ^ 2) = (#supp : ℝ) := by simp
  rw [hone, honesq, hsq] at hcs
  simpa [supp, fourierSparsitySign] using hcs

/-- The real XOR matrix `M_{x, y} = g (x + y)` has rank equal to `#(fourierSupport g)`. -/
theorem rank_xorMatrix_eq (g : (ι → Bool) → ℝ) :
    (Matrix.of fun x y : ι → Bool => g (x + y)).rank = #(fourierSupport g) := by
  classical
  let H : Matrix (ι → Bool) (Finset ι) ℝ := Matrix.of fun x S => BitString.chi ℝ S x
  let D : Matrix (Finset ι) (Finset ι) ℝ := Matrix.diagonal (BitString.fourierCoeff g)
  let c : ℝ := (2 : ℝ) ^ Fintype.card ι
  have hc : c ≠ 0 := by positivity
  let L : Matrix (Finset ι) (ι → Bool) ℝ := c⁻¹ • Hᵀ
  have hHTH : Hᵀ * H = c • (1 : Matrix (Finset ι) (Finset ι) ℝ) := by
    ext S T
    simp only [Matrix.mul_apply, Matrix.transpose_apply, H, Matrix.of_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    have hexp : (𝔼 x : ι → Bool, BitString.chi ℝ S x * BitString.chi ℝ T x) =
        if S = T then 1 else 0 := BitString.expect_chi_mul_chi S T
    rw [Fintype.expect_eq_sum_div_card] at hexp
    have hcard : (Fintype.card (ι → Bool) : ℝ) = c := by simp [c]
    rw [hcard, div_eq_iff hc] at hexp
    rw [hexp]
    split_ifs <;> ring
  have hLH : L * H = 1 := by
    rw [show L = c⁻¹ • Hᵀ from rfl, Matrix.smul_mul, hHTH, smul_smul, inv_mul_cancel₀ hc,
      one_smul]
  have hHL : Hᵀ * Lᵀ = 1 := by
    rw [← Matrix.transpose_mul, hLH, Matrix.transpose_one]
  have hM : Matrix.of (fun x y : ι → Bool => g (x + y)) = H * D * Hᵀ := by
    ext x y
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, H, D,
      Matrix.diagonal_apply]
    have hsum := BitString.sum_fourierCoeff_mul_chi g (x + y)
    rw [← hsum]
    refine Finset.sum_congr rfl fun S _ => ?_
    have hmul : ∑ S' : Finset ι, BitString.chi ℝ S' x *
        (if S' = S then BitString.fourierCoeff g S' else 0) =
        BitString.chi ℝ S x * BitString.fourierCoeff g S := by
      rw [Finset.sum_eq_single S]
      · simp
      · intro S' _ hne; simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ S) hmem
    rw [hmul, BitString.chi_add]
    ring
  have hD : L * Matrix.of (fun x y : ι → Bool => g (x + y)) * Lᵀ = D := by
    rw [hM, Matrix.mul_assoc L (H * D * Hᵀ) Lᵀ, Matrix.mul_assoc (H * D) Hᵀ Lᵀ, hHL,
      Matrix.mul_one, ← Matrix.mul_assoc L H D, hLH, Matrix.one_mul]
  have hle₁ : (Matrix.of fun x y : ι → Bool => g (x + y)).rank ≤ D.rank := by
    rw [hM]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  have hle₂ : D.rank ≤ (Matrix.of fun x y : ι → Bool => g (x + y)).rank := by
    rw [← hD]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  have hrD : D.rank = #(fourierSupport g) := by
    rw [Matrix.rank_diagonal, fourierSupport, Fintype.card_subtype]
  exact (le_antisymm hle₁ hle₂).trans hrD

/-- **Exact XOR communication-matrix rank identity** ([TsangWongXieZhang2013]): the real
communication-matrix rank of `fun x y => f (x + y)` equals the `0/1`-Fourier sparsity
`fourierSparsity f`. -/
theorem rank_communicationMatrix_xor_eq (f : (ι → Bool) → Bool) :
    (communicationMatrix ℝ fun x y : ι → Bool => f (x + y)).rank = fourierSparsity f := by
  have hmat : (communicationMatrix ℝ fun x y : ι → Bool => f (x + y)) =
      Matrix.of (fun x y : ι → Bool => BitString.bitVal ℝ (f (x + y))) := by
    ext x y
    simp [communicationMatrix_apply, BitString.bitVal]
  rw [hmat, rank_xorMatrix_eq (fun x : ι → Bool => BitString.bitVal ℝ (f x)), fourierSparsity]

/-- **Exact XOR sign-matrix rank identity** ([TsangWongXieZhang2013]): the real sign-matrix rank
of `fun x y => f (x + y)` equals the `±1`-Fourier sparsity `fourierSparsitySign f`. -/
theorem rank_signMatrix_xor_eq (f : (ι → Bool) → Bool) :
    (signMatrix ℝ fun x y : ι → Bool => f (x + y)).rank = fourierSparsitySign f := by
  have hmat : (signMatrix ℝ fun x y : ι → Bool => f (x + y)) =
      Matrix.of (fun x y : ι → Bool => BitString.signVal (f (x + y))) := by
    ext x y
    simp [signMatrix_apply, BitString.signVal]
  rw [hmat, rank_xorMatrix_eq (fun x : ι → Bool => BitString.signVal (f x)), fourierSparsitySign]

/-- Switching from `0/1`-valued (`bitVal ℝ`) to `±1`-valued (`signVal`) Fourier coefficients
adds at most the constant mode `∅` to the support. -/
theorem fourierSparsitySign_le_fourierSparsity_add_one (f : (ι → Bool) → Bool) :
    fourierSparsitySign f ≤ fourierSparsity f + 1 := by
  let sBit := fourierSupport fun x => BitString.bitVal ℝ (f x)
  let sSign := fourierSupport fun x => BitString.signVal (f x)
  have hsub : sSign ⊆ insert (∅ : Finset ι) sBit := by
    intro S hS
    by_cases hSne : S = ∅
    · subst hSne; exact Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      simp only [sSign, sBit, fourierSupport, Finset.mem_filter, Finset.mem_univ, true_and]
        at hS ⊢
      have hrel :=
        BitString.fourierCoeff_bitVal_of_nonempty f (Finset.ne_empty_iff_nonempty.mp hSne)
      rw [hrel]
      intro hzero
      apply hS
      linarith
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

/-- A Boolean function has `0/1`-Fourier sparsity `0` if and only if it is identically `false`. -/
theorem fourierSparsity_eq_zero_iff (f : (ι → Bool) → Bool) :
    fourierSparsity f = 0 ↔ ∀ x : ι → Bool, f x = false := by
  constructor
  · intro h0 x
    unfold fourierSparsity fourierSupport at h0
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
    have hcoeff : ∀ S : Finset ι,
        BitString.fourierCoeff (fun z => BitString.bitVal ℝ (f z)) S = 0 := fun S =>
      not_not.mp (h0 (Finset.mem_univ S))
    have hsum := BitString.sum_fourierCoeff_mul_chi (fun z => BitString.bitVal ℝ (f z)) x
    simp only [hcoeff, zero_mul, Finset.sum_const_zero] at hsum
    cases hfx : f x
    · rfl
    · simp [hfx] at hsum
  · intro hf
    unfold fourierSparsity fourierSupport
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro S _
    rw [not_not, BitString.fourierCoeff_eq_sum]
    simp [hf]

end FourierRank

/-! ### Part 2: Parity decision trees and simulation by 2-bit XOR protocols -/

/-- A **parity decision tree** (`PDT`) over Boolean inputs `ι → Bool` with leaves in `β`. Each
internal node queries the `GF(2)` parity `parityOn query x` of a subset `query : Finset ι` of
coordinates, branching to `ifFalse` (`0`) or `ifTrue` (`1`). -/
inductive ParityDecisionTree (ι β : Type*) : Type _
  | leaf (val : β) : ParityDecisionTree ι β
  | node (query : Finset ι) (ifFalse ifTrue : ParityDecisionTree ι β) : ParityDecisionTree ι β

namespace ParityDecisionTree

section Core

variable {ι ι' β : Type*}

/-- Evaluate a parity decision tree on input `x : ι → Bool`. -/
@[expose] def eval : ParityDecisionTree ι β → (ι → Bool) → β
  | .leaf b, _ => b
  | .node S t₀ t₁, x => if parityOn S x then t₁.eval x else t₀.eval x

/-- The depth (worst-case number of parity queries) of a parity decision tree. -/
@[expose] def depth : ParityDecisionTree ι β → ℕ
  | .leaf _ => 0
  | .node _ t₀ t₁ => 1 + max t₀.depth t₁.depth

/-- The number of leaves of a parity decision tree. -/
@[expose] def leafCount : ParityDecisionTree ι β → ℕ
  | .leaf _ => 1
  | .node _ t₀ t₁ => t₀.leafCount + t₁.leafCount

/-- Predicate asserting that `t` computes `f` on every input `x : ι → Bool`. -/
@[expose] def Computes (t : ParityDecisionTree ι β) (f : (ι → Bool) → β) : Prop :=
  ∀ x : ι → Bool, t.eval x = f x

/-- Deterministic **parity decision tree complexity** `PDT(f)`: the minimum depth of a
`ParityDecisionTree` computing `f`. Finiteness ensures the feasible set is nonempty. -/
-- Finiteness restricts the public domain; `sInf` itself does not require it.
@[expose, nolint unusedArguments]
noncomputable def complexity [Finite ι] (f : (ι → Bool) → β) : ℕ :=
  sInf {d : ℕ | ∃ t : ParityDecisionTree ι β, t.Computes f ∧ t.depth ≤ d}

/-- Embed an ordinary coordinate decision tree as a parity decision tree querying singletons
`{i}`. -/
@[expose] def ofDecisionTree : DecisionTree ι β → ParityDecisionTree ι β
  | .leaf b => .leaf b
  | .node i t₀ t₁ => .node {i} (ofDecisionTree t₀) (ofDecisionTree t₁)

@[simp]
theorem eval_ofDecisionTree (t : DecisionTree ι β) (x : ι → Bool) :
    (ofDecisionTree t).eval x = t.eval x := by
  induction t with
  | leaf b => rfl
  | node i t₀ t₁ ih₀ ih₁ =>
      simp only [ofDecisionTree, eval, DecisionTree.eval, parityOn_singleton]
      cases x i <;> simp [ih₀, ih₁]

@[simp]
theorem depth_ofDecisionTree (t : DecisionTree ι β) : (ofDecisionTree t).depth = t.depth := by
  induction t with
  | leaf b => rfl
  | node i t₀ t₁ ih₀ ih₁ =>
      simp only [ofDecisionTree, depth, DecisionTree.depth, ih₀, ih₁]
      omega

/-- Every function `(ι → Bool) → β` is computed by a parity decision tree of depth at most `|ι|`. -/
theorem exists_computes [Fintype ι] (f : (ι → Bool) → β) :
    ∃ t : ParityDecisionTree ι β, t.Computes f ∧ t.depth ≤ Fintype.card ι := by
  obtain ⟨t, ht, hd⟩ := DecisionTree.exists_computes f
  exact ⟨ofDecisionTree t, fun x => (eval_ofDecisionTree t x).trans (ht x),
    (depth_ofDecisionTree t).le.trans hd⟩

/-- Witness extraction for `ParityDecisionTree.complexity`: there exists a tree of depth
`complexity f` computing `f`. -/
theorem exists_computes_complexity [Finite ι] (f : (ι → Bool) → β) :
    ∃ t : ParityDecisionTree ι β, t.Computes f ∧ t.depth ≤ complexity f := by
  have := Fintype.ofFinite ι
  obtain ⟨t₀, ht₀, _⟩ := exists_computes f
  have hne : {d : ℕ | ∃ t : ParityDecisionTree ι β, t.Computes f ∧ t.depth ≤ d}.Nonempty :=
    ⟨t₀.depth, t₀, ht₀, le_rfl⟩
  exact Nat.sInf_mem hne

/-- Upper bound `PDT(f) ≤ t.depth` when `t` computes `f`. -/
theorem complexity_le_of_computes [Finite ι] {f : (ι → Bool) → β} {t : ParityDecisionTree ι β}
    (ht : t.Computes f) : complexity f ≤ t.depth :=
  Nat.sInf_le ⟨t, ht, le_rfl⟩

/-- Pull back every parity query along a mask transformation `φ : Finset ι' → Finset ι`. -/
@[expose] def mapQueries (φ : Finset ι' → Finset ι) :
    ParityDecisionTree ι' β → ParityDecisionTree ι β
  | .leaf b => .leaf b
  | .node S t₀ t₁ => .node (φ S) (t₀.mapQueries φ) (t₁.mapQueries φ)

@[simp]
theorem depth_mapQueries (φ : Finset ι' → Finset ι) (t : ParityDecisionTree ι' β) :
    (t.mapQueries φ).depth = t.depth := by
  induction t with
  | leaf _ => rfl
  | node _ _ _ ih₀ ih₁ => simp [mapQueries, depth, ih₀, ih₁]

theorem eval_mapQueries (φ : Finset ι' → Finset ι) (π : (ι → Bool) → (ι' → Bool))
    (hφ : ∀ S x, parityOn (φ S) x = parityOn S (π x))
    (t : ParityDecisionTree ι' β) (x : ι → Bool) :
    (t.mapQueries φ).eval x = t.eval (π x) := by
  induction t with
  | leaf _ => rfl
  | node S t₀ t₁ ih₀ ih₁ =>
      simp only [mapQueries, eval, hφ]
      cases parityOn S (π x) <;> simp [ih₀, ih₁]

open Classical in
/-- Build a parity decision tree that queries every parity in `Ss` and then delegates each
reachable coset to `leafTree a` for an arbitrary representative `a` of that coset. -/
@[expose] noncomputable def queryList (defaultVal : β)
    (leafTree : (ι → Bool) → ParityDecisionTree ι β) :
    List (Finset ι) → List (Finset ι × Bool) → ParityDecisionTree ι β
  | [], eqs =>
      if h : ∃ a : ι → Bool, ∀ p ∈ eqs, parityOn p.1 a = p.2 then
        leafTree h.choose
      else
        .leaf defaultVal
  | S :: Ss, eqs =>
      .node S (queryList defaultVal leafTree Ss ((S, false) :: eqs))
        (queryList defaultVal leafTree Ss ((S, true) :: eqs))

theorem depth_queryList_le (defaultVal : β)
    (leafTree : (ι → Bool) → ParityDecisionTree ι β)
    (M : ℕ) (hM : ∀ a : ι → Bool, (leafTree a).depth ≤ M)
    (Ss : List (Finset ι)) (eqs : List (Finset ι × Bool)) :
    (queryList defaultVal leafTree Ss eqs).depth ≤ Ss.length + M := by
  classical
  induction Ss generalizing eqs with
  | nil =>
      simp only [queryList, List.length_nil, zero_add]
      split_ifs
      · exact hM _
      · simp [depth]
  | cons S Ss ih =>
      simp only [queryList, depth, List.length_cons]
      have h₀ := ih ((S, false) :: eqs)
      have h₁ := ih ((S, true) :: eqs)
      omega

theorem eval_queryList (defaultVal : β)
    (leafTree : (ι → Bool) → ParityDecisionTree ι β)
    (Ss : List (Finset ι)) (eqs : List (Finset ι × Bool)) (x : ι → Bool)
    (hx : ∀ p ∈ eqs, parityOn p.1 x = p.2) :
    ∃ a : ι → Bool,
      (∀ p ∈ eqs, parityOn p.1 a = p.2) ∧
      (∀ S ∈ Ss, parityOn S a = parityOn S x) ∧
      (queryList defaultVal leafTree Ss eqs).eval x = (leafTree a).eval x := by
  classical
  induction Ss generalizing eqs with
  | nil =>
      have hex : ∃ a : ι → Bool, ∀ p ∈ eqs, parityOn p.1 a = p.2 := ⟨x, hx⟩
      refine ⟨hex.choose, hex.choose_spec, by simp, ?_⟩
      simp only [queryList]
      split_ifs
      rfl
  | cons S Ss ih =>
      simp only [queryList, eval]
      have hbranch :
          (if parityOn S x then (queryList defaultVal leafTree Ss ((S, true) :: eqs)).eval x
            else (queryList defaultVal leafTree Ss ((S, false) :: eqs)).eval x) =
          (queryList defaultVal leafTree Ss ((S, parityOn S x) :: eqs)).eval x := by
        cases parityOn S x <;> rfl
      rw [hbranch]
      have hx' : ∀ p ∈ ((S, parityOn S x) :: eqs), parityOn p.1 x = p.2 := by
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · rfl
        · exact hx p hp
      obtain ⟨a, ha_eqs, ha_Ss, heval⟩ := ih ((S, parityOn S x) :: eqs) hx'
      refine ⟨a, fun p hp => ha_eqs p (List.mem_cons_of_mem _ hp), fun T hT => ?_, heval⟩
      rcases List.mem_cons.mp hT with rfl | hT
      · exact ha_eqs (T, parityOn T x) (List.mem_cons_self ..)
      · exact ha_Ss T hT

/-- Simulate a parity decision tree `t` on `x + y` by a two-party protocol: for each queried
parity `S`, Alice sends `parityOn S x` (1 bit) and Bob sends `parityOn S y` (1 bit), so both
recover `parityOn S (x + y) = parityOn S x + parityOn S y`. -/
@[expose] def toXorProtocol :
    ParityDecisionTree ι β → Protocol (ι → Bool) (ι → Bool) β
  | .leaf b => .output b
  | .node S t₀ t₁ =>
      .alice (parityOn S)
        (.bob (parityOn S) (toXorProtocol t₀) (toXorProtocol t₁))
        (.bob (parityOn S) (toXorProtocol t₁) (toXorProtocol t₀))

theorem depth_toXorProtocol_le (t : ParityDecisionTree ι β) :
    (toXorProtocol t).depth ≤ 2 * t.depth := by
  induction t with
  | leaf _ => simp [toXorProtocol, depth]
  | node _ t₀ t₁ ih₀ ih₁ =>
      simp only [toXorProtocol, depth, Protocol.depth]
      omega

@[simp]
theorem run_toXorProtocol (t : ParityDecisionTree ι β) (x y : ι → Bool) :
    (toXorProtocol t).run x y = t.eval (x + y) := by
  induction t with
  | leaf _ => rfl
  | node S t₀ t₁ ih₀ ih₁ =>
      simp only [toXorProtocol, Protocol.run, eval, parityOn_add]
      cases parityOn S x <;> cases parityOn S y <;> simp [ih₀, ih₁]

end Core

/-- **Two-bit parity-query simulation** ([TsangWongXieZhang2013]): the deterministic
communication complexity of `fun x y => f (x + y)` is at most twice the parity decision tree
complexity `PDT(f)`. -/
theorem ecomplexityFun_xor_le_two_mul_pdt {ι β : Type*} [Finite ι]
    (f : (ι → Bool) → β) :
    Protocol.ecomplexityFun (fun x y : ι → Bool => f (x + y)) ≤
      ((2 * ParityDecisionTree.complexity f : ℕ) : ℕ∞) := by
  obtain ⟨t, ht, htd⟩ := ParityDecisionTree.exists_computes_complexity f
  have hrun : (ParityDecisionTree.toXorProtocol t).run = fun x y : ι → Bool => f (x + y) := by
    funext x y
    simp only [ParityDecisionTree.run_toXorProtocol]
    exact ht (x + y)
  have hle := Protocol.ecomplexityFun_le_depth hrun
  exact hle.trans (by
    exact_mod_cast (ParityDecisionTree.depth_toXorProtocol_le t).trans (Nat.mul_le_mul_left 2 htd))

end ParityDecisionTree

/-! ### Part 3: Affine coset Fourier restriction and folding collapse -/

section AffineRestriction

/-- Adjoint mask pulling a parity `S : Finset ι` back across a `Bool`-linear map
`L : (κ → Bool) →ₗ[Bool] (ι → Bool)`. -/
private noncomputable def linearAdj {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (L : (κ → Bool) →ₗ[Bool] (ι → Bool)) (S : Finset ι) : Finset κ :=
  Finset.univ.filter fun j : κ => parityOn S (L (Pi.single j true))

private theorem parityOn_linearMap {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (L : (κ → Bool) →ₗ[Bool] (ι → Bool)) (S : Finset ι) (u : κ → Bool) :
    parityOn S (L u) = parityOn (linearAdj L S) u := by
  have hu : u = ∑ j : κ, (if u j = true then Pi.single j (true : Bool) else 0) := by
    ext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · cases u j
      · simp; rfl
      · simp
    · intro k _ hkj
      cases u k <;> simp [hkj.symm]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hLu : L u = ∑ j : κ, L (if u j = true then Pi.single j (true : Bool) else 0) := by
    conv_lhs => rw [hu]
    exact map_sum L _ _
  have hpar : parityOn S (L u) =
      ∑ j : κ, parityOn S (L (if u j = true then Pi.single j (true : Bool) else 0)) := by
    rw [hLu]
    exact map_sum (parityOnAddMonoidHom S) _ Finset.univ
  have hterm : ∀ j : κ,
      parityOn S (L (if u j = true then Pi.single j (true : Bool) else 0)) =
        if j ∈ linearAdj L S then u j else 0 := by
    intro j
    simp only [linearAdj, Finset.mem_filter, Finset.mem_univ, true_and]
    cases huj : u j
    · simp only [Bool.false_eq_true, ↓reduceIte, map_zero]
      cases parityOn S (L (Pi.single j true)) <;>
        exact (parityOnAddMonoidHom S).map_zero
    · simp only [↓reduceIte]
      cases parityOn S (L (Pi.single j true)) <;> rfl
  rw [hpar]
  simp_rw [hterm]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← parityOn_eq_sum]

section WithFintype

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Exact Fourier restriction formula on an affine coset `u ↦ a + L u`. -/
private theorem fourierCoeff_affine_comp (f : (ι → Bool) → Bool) (a : ι → Bool)
    (L : (κ → Bool) →ₗ[Bool] (ι → Bool)) (T : Finset κ) :
    BitString.fourierCoeff (fun u => BitString.signVal (f (a + L u))) T =
      ∑ S ∈ Finset.univ.filter (fun S => linearAdj L S = T),
        BitString.fourierCoeff (fun x => BitString.signVal (f x)) S * BitString.chi ℝ S a := by
  have hexp : (fun u : κ → Bool => BitString.signVal (f (a + L u))) =
      fun u => ∑ S : Finset ι,
        BitString.fourierCoeff (fun x => BitString.signVal (f x)) S *
          BitString.chi ℝ S a * BitString.chi ℝ (linearAdj L S) u := by
    ext u
    have hsum := BitString.sum_fourierCoeff_mul_chi (fun x => BitString.signVal (f x)) (a + L u)
    rw [← hsum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [BitString.chi_add, BitString.chi_eq_signVal_parityOn S (L u), parityOn_linearMap,
      ← BitString.chi_eq_signVal_parityOn, mul_assoc]
  rw [hexp, BitString.fourierCoeff_eq_sum]
  have hcard : (Fintype.card (κ → Bool) : ℝ) = (2 : ℝ) ^ Fintype.card κ := by simp
  rw [← hcard, ← Fintype.expect_eq_sum_div_card]
  have hswap :
      (𝔼 u : κ → Bool,
        (∑ S : Finset ι, BitString.fourierCoeff (fun x => BitString.signVal (f x)) S *
            BitString.chi ℝ S a * BitString.chi ℝ (linearAdj L S) u) *
          BitString.chi ℝ T u) =
      ∑ S : Finset ι,
        BitString.fourierCoeff (fun x => BitString.signVal (f x)) S * BitString.chi ℝ S a *
          (𝔼 u : κ → Bool, BitString.chi ℝ (linearAdj L S) u * BitString.chi ℝ T u) := by
    simp_rw [Finset.sum_mul, Finset.expect_sum_comm, mul_assoc, ← Finset.mul_expect]
  rw [hswap]
  have heach : ∀ S : Finset ι,
      BitString.fourierCoeff (fun x => BitString.signVal (f x)) S * BitString.chi ℝ S a *
          (𝔼 u : κ → Bool, BitString.chi ℝ (linearAdj L S) u * BitString.chi ℝ T u) =
        if linearAdj L S = T then
          BitString.fourierCoeff (fun x => BitString.signVal (f x)) S * BitString.chi ℝ S a
        else 0 := by
    intro S
    rw [BitString.expect_chi_mul_chi]
    split_ifs <;> ring
  simp_rw [heach, ← Finset.sum_filter]

private theorem spectralNorm_affine_comp_le (f : (ι → Bool) → Bool) (a : ι → Bool)
    (L : (κ → Bool) →ₗ[Bool] (ι → Bool)) :
    spectralNorm (fun u => f (a + L u)) ≤ spectralNorm f := by
  let g (S : Finset ι) : ℝ :=
    |BitString.fourierCoeff (fun x => BitString.signVal (f x)) S * BitString.chi ℝ S a|
  calc spectralNorm (fun u => f (a + L u))
      = ∑ T : Finset κ, |∑ S ∈ Finset.univ.filter (fun S => linearAdj L S = T),
          BitString.fourierCoeff (fun x => BitString.signVal (f x)) S *
            BitString.chi ℝ S a| := by
          refine Finset.sum_congr rfl fun T _ => by rw [fourierCoeff_affine_comp]
    _ ≤ ∑ T : Finset κ, ∑ S ∈ Finset.univ.filter (fun S => linearAdj L S = T), g S :=
        Finset.sum_le_sum fun T _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ S : Finset ι, g S := by
        rw [← Finset.sum_fiberwise (Finset.univ : Finset (Finset ι)) (linearAdj L) g]
    _ = spectralNorm f := by
        refine Finset.sum_congr rfl fun S _ => ?_
        have hchi : |BitString.chi ℝ S a| = 1 := by simp
        simp [g, abs_mul]

private theorem fourierSparsitySign_affine_comp_le (f : (ι → Bool) → Bool) (a : ι → Bool)
    (L : (κ → Bool) →ₗ[Bool] (ι → Bool)) :
    fourierSparsitySign (fun u => f (a + L u)) ≤ fourierSparsitySign f := by
  let suppF := fourierSupport fun x => BitString.signVal (f x)
  let suppH := fourierSupport fun u => BitString.signVal (f (a + L u))
  have himg : suppH ⊆ suppF.image (linearAdj L) := by
    intro T hT
    simp only [suppH, fourierSupport, Finset.mem_filter, Finset.mem_univ, true_and] at hT
    rw [fourierCoeff_affine_comp] at hT
    obtain ⟨S, hS_mem, hS_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hT
    rw [Finset.mem_filter] at hS_mem
    refine Finset.mem_image.mpr ⟨S, ?_, hS_mem.2⟩
    simp only [suppF, fourierSupport, Finset.mem_filter, Finset.mem_univ, true_and]
    intro h0
    apply hS_ne
    simp [h0]
  exact (Finset.card_le_card himg).trans Finset.card_image_le

/-- **Constant-coset folding collapse** ([TsangWongXieZhang2013]): if `f` is constant on one
affine coset `a₀ + im(L)`, then on *every* parallel coset `a + im(L)`, either `u ↦ f (a + L u)`
is constant or its `±1`-Fourier sparsity drops to at most `(fourierSparsitySign f + 1) / 2`. -/
private theorem folding_collapse_of_const_coset (f : (ι → Bool) → Bool) (a₀ a : ι → Bool)
    (L : (κ → Bool) →ₗ[Bool] (ι → Bool))
    (hconst : ∀ u : κ → Bool, f (a₀ + L u) = f a₀) :
    (∀ u : κ → Bool, f (a + L u) = f a) ∨
      fourierSparsitySign (fun u => f (a + L u)) ≤ (fourierSparsitySign f + 1) / 2 := by
  let suppF := fourierSupport fun x => BitString.signVal (f x)
  let A := suppF.filter fun S => linearAdj L S ≠ ∅
  let A₀ := suppF.filter fun S => ¬ (linearAdj L S ≠ ∅)
  have hpart : #A + #A₀ = fourierSparsitySign f :=
    Finset.card_filter_add_card_filter_not _
  by_cases hA : A = ∅
  · left
    have hvanish : ∀ T : Finset κ, T ≠ ∅ →
        BitString.fourierCoeff (fun u => BitString.signVal (f (a + L u))) T = 0 := by
      intro T hT
      rw [fourierCoeff_affine_comp]
      refine Finset.sum_eq_zero fun S hS => ?_
      rw [Finset.mem_filter] at hS
      have hSne : BitString.fourierCoeff (fun x => BitString.signVal (f x)) S = 0 := by
        by_contra hne
        have hSF : S ∈ suppF := Finset.mem_filter.mpr ⟨Finset.mem_univ S, hne⟩
        have hSA : S ∈ A := Finset.mem_filter.mpr ⟨hSF, hS.2 ▸ hT⟩
        rw [hA] at hSA
        exact Finset.notMem_empty S hSA
      rw [hSne, zero_mul]
    intro u
    have hdiff : BitString.signVal (f (a + L u)) = BitString.signVal (f a) := by
      have hu := BitString.sum_fourierCoeff_mul_chi
        (fun w => BitString.signVal (f (a + L w))) u
      have h0 := BitString.sum_fourierCoeff_mul_chi
        (fun w => BitString.signVal (f (a + L w))) 0
      have hL0 : a + L 0 = a := by simp
      rw [hL0] at h0
      rw [← hu, ← h0]
      refine Finset.sum_congr rfl fun T _ => ?_
      by_cases hT : T = ∅
      · subst hT; simp
      · simp [hvanish T hT]
    cases hfa : f a <;> cases hfu : f (a + L u)
    · rfl
    · simp [hfa, hfu] at hdiff; norm_num at hdiff
    · simp [hfa, hfu] at hdiff; norm_num at hdiff
    · rfl
  · right
    have hfiber_two : ∀ T ∈ A.image (linearAdj L),
        2 ≤ #(A.filter fun S => linearAdj L S = T) := by
      intro T hT
      obtain ⟨S₁, hS₁, rfl⟩ := Finset.mem_image.mp hT
      have hTne : linearAdj L S₁ ≠ ∅ := (Finset.mem_filter.mp hS₁).2
      have hcoeff0 :
          BitString.fourierCoeff (fun u => BitString.signVal (f (a₀ + L u)))
            (linearAdj L S₁) = 0 := by
        have hfn : (fun u : κ → Bool => BitString.signVal (f (a₀ + L u))) =
            fun _ => BitString.signVal (f a₀) := funext fun u => by rw [hconst u]
        rw [hfn, BitString.fourierCoeff_const]
        simp [hTne]
      rw [fourierCoeff_affine_comp] at hcoeff0
      by_contra hlt
      have huniq : ∀ S ∈ Finset.univ.filter (fun S => linearAdj L S = linearAdj L S₁),
          S ≠ S₁ → BitString.fourierCoeff (fun x => BitString.signVal (f x)) S = 0 := by
        intro S hS hne
        by_contra hneF
        have hSF : S ∈ suppF := Finset.mem_filter.mpr ⟨Finset.mem_univ S, hneF⟩
        have hSA : S ∈ A := Finset.mem_filter.mpr
          ⟨hSF, (Finset.mem_filter.mp hS).2 ▸ hTne⟩
        have hsub : ({S, S₁} : Finset (Finset ι)) ⊆
            A.filter fun U => linearAdj L U = linearAdj L S₁ := by
          intro U hU
          rcases Finset.mem_insert.mp hU with rfl | hU
          · exact Finset.mem_filter.mpr ⟨hSA, (Finset.mem_filter.mp hS).2⟩
          · rw [Finset.mem_singleton] at hU; subst hU
            exact Finset.mem_filter.mpr ⟨hS₁, rfl⟩
        exact hlt ((Finset.card_pair hne).symm.trans_le (Finset.card_le_card hsub))
      have hS₁_mem :
          S₁ ∈ Finset.univ.filter (fun S => linearAdj L S = linearAdj L S₁) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ S₁, rfl⟩
      rw [Finset.sum_eq_single_of_mem S₁ hS₁_mem
        (fun S hS hne => by rw [huniq S hS hne, zero_mul])] at hcoeff0
      have hchi_ne : BitString.chi ℝ S₁ a₀ ≠ 0 := by
        rw [BitString.chi_eq_signVal_parityOn]
        cases parityOn S₁ a₀ <;> simp
      rcases mul_eq_zero.mp hcoeff0 with h0 | h0
      · have hS₁F : BitString.fourierCoeff (fun x => BitString.signVal (f x)) S₁ ≠ 0 :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp hS₁).1).2
        exact hS₁F h0
      · exact hchi_ne h0
    have h2mul : 2 * #(A.image (linearAdj L)) ≤ #A := by
      have hsum_le :
          ∑ T ∈ A.image (linearAdj L), 2 ≤
            ∑ T ∈ A.image (linearAdj L), #(A.filter fun S => linearAdj L S = T) :=
        Finset.sum_le_sum hfiber_two
      rw [Finset.sum_const, smul_eq_mul, Finset.sum_card_fiberwise_eq_card_filter] at hsum_le
      simpa [mul_comm] using
        hsum_le.trans (Finset.card_filter_le A (fun S => linearAdj L S ∈ A.image (linearAdj L)))
    let suppH := fourierSupport fun u => BitString.signVal (f (a + L u))
    have hsupp_sub : suppH ⊆ insert ∅ (A.image (linearAdj L)) := by
      intro T hT
      by_cases hT0 : T = ∅
      · subst hT0; exact Finset.mem_insert_self _ _
      · apply Finset.mem_insert_of_mem
        simp only [suppH, fourierSupport, Finset.mem_filter, Finset.mem_univ, true_and] at hT
        rw [fourierCoeff_affine_comp] at hT
        obtain ⟨S, hS_mem, hS_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hT
        rw [Finset.mem_filter] at hS_mem
        refine Finset.mem_image.mpr ⟨S, ?_, hS_mem.2⟩
        have hSF : S ∈ suppF := by
          simp only [suppF, fourierSupport, Finset.mem_filter, Finset.mem_univ, true_and]
          intro h0; apply hS_ne; rw [h0, zero_mul]
        exact Finset.mem_filter.mpr ⟨hSF, hS_mem.2 ▸ hT0⟩
    by_cases hA₀ : #A₀ = 0
    · have hno0 : (∅ : Finset κ) ∉ suppH := by
        simp only [suppH, fourierSupport, Finset.mem_filter, Finset.mem_univ, true_and, not_not]
        rw [fourierCoeff_affine_comp]
        refine Finset.sum_eq_zero fun S hS => ?_
        rw [Finset.mem_filter] at hS
        have hSne : BitString.fourierCoeff (fun x => BitString.signVal (f x)) S = 0 := by
          by_contra hneF
          have hSF : S ∈ suppF := Finset.mem_filter.mpr ⟨Finset.mem_univ S, hneF⟩
          have hSA₀ : S ∈ A₀ := Finset.mem_filter.mpr ⟨hSF, not_not.mpr hS.2⟩
          rw [Finset.card_eq_zero.mp hA₀] at hSA₀
          exact Finset.notMem_empty S hSA₀
        rw [hSne, zero_mul]
      have hsub' : suppH ⊆ A.image (linearAdj L) := fun T hT => by
        rcases Finset.mem_insert.mp (hsupp_sub hT) with rfl | hmem
        · exact absurd hT hno0
        · exact hmem
      have hcard_le : fourierSparsitySign (fun u => f (a + L u)) ≤ #(A.image (linearAdj L)) :=
        Finset.card_le_card hsub'
      omega
    · have hcard_le : #suppH ≤ 1 + #(A.image (linearAdj L)) := by finset_card
      change #suppH ≤ (fourierSparsitySign f + 1) / 2
      omega

end WithFintype

end AffineRestriction

/-! ### Part 4: Monochromatic affine subspace via Fourier density decay -/

section MonochromaticSubspace

private theorem splitEquiv_sum_erase {κ : Type*} [Fintype κ] [DecidableEq κ] (S : Finset κ)
    (i₀ : κ) (f : κ → Bool) (y : {j : κ // j ≠ i₀} → Bool)
    (hfg : ∀ j, (hj : j ≠ i₀) → f j = y ⟨j, hj⟩) :
    ∑ i ∈ S.erase i₀, f i = ∑ j : {j : κ // j ≠ i₀}, if j.val ∈ S then y j else false := by
  simp_rw [← Bool.zero_eq_false]
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun j hj => ⟨j, (Finset.mem_erase.mp hj).1⟩)
    (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_erase.mp hj).2⟩)
    (fun _ _ _ _ h => congrArg Subtype.val h)
    (fun j hj => ⟨j.val, Finset.mem_erase.mpr ⟨j.property, (Finset.mem_filter.mp hj).2⟩, rfl⟩)
    (fun j hj => hfg j (Finset.mem_erase.mp hj).1)

private theorem bool_add_cancel_right (a b : Bool) : a + b + b = a := by
  cases a <;> cases b <;> rfl

private theorem splitEquiv_left_inv {κ : Type*} [Fintype κ] [DecidableEq κ] (S : Finset κ)
    (i₀ : κ) (hi₀ : i₀ ∈ S) (x : κ → Bool) :
    (fun i => if _ : i = i₀ then
        parityOn S x + ∑ j : {j : κ // j ≠ i₀}, if j.val ∈ S then x j.val else false
      else x i) = x := by
  ext i
  by_cases hi : i = i₀
  · subst hi
    simp only [↓reduceDIte]
    rw [parityOn_eq_sum, ← Finset.add_sum_erase S x hi₀,
      splitEquiv_sum_erase S i x (fun j => x j.val) (fun _ _ => rfl)]
    exact bool_add_cancel_right _ _
  · simp [hi]

private theorem splitEquiv_right_inv {κ : Type*} [Fintype κ] [DecidableEq κ] (S : Finset κ)
    (i₀ : κ) (hi₀ : i₀ ∈ S) (p : Bool × ({j : κ // j ≠ i₀} → Bool)) :
    (parityOn S (fun i => if h : i = i₀ then
        p.1 + ∑ j : {j : κ // j ≠ i₀}, if j.val ∈ S then p.2 j else false
      else p.2 ⟨i, h⟩),
      fun j : {j : κ // j ≠ i₀} => if h : j.val = i₀ then
        p.1 + ∑ j' : {j : κ // j ≠ i₀}, if j'.val ∈ S then p.2 j' else false
      else p.2 ⟨j.val, h⟩) = p := by
  rcases p with ⟨b, y⟩
  ext
  · simp only
    rw [parityOn_eq_sum, ← Finset.add_sum_erase S _ hi₀]
    simp only [↓reduceDIte]
    rw [splitEquiv_sum_erase S i₀ _ y (fun _ hj => dite_eq_right hj)]
    exact bool_add_cancel_right _ _
  · rename_i j
    simp [j.property]

/-- Single-bit affine coordinate elimination splitting `(κ → Bool)` across `parityOn S* x`. -/
private def splitEquiv {κ : Type*} [Fintype κ] [DecidableEq κ] (S : Finset κ) (i₀ : κ)
    (hi₀ : i₀ ∈ S) : (κ → Bool) ≃ Bool × ({j : κ // j ≠ i₀} → Bool) where
  toFun x := (parityOn S x, fun j => x j.val)
  invFun p i :=
    if h : i = i₀ then p.1 + ∑ j : {j : κ // j ≠ i₀}, if j.val ∈ S then p.2 j else false
    else p.2 ⟨i, h⟩
  left_inv := splitEquiv_left_inv S i₀ hi₀
  right_inv := splitEquiv_right_inv S i₀ hi₀

private def splitHom {κ : Type*} [Fintype κ] [DecidableEq κ] (S : Finset κ) (i₀ : κ)
    (hi₀ : i₀ ∈ S) : ({j : κ // j ≠ i₀} → Bool) →ₗ[Bool] (κ → Bool) where
  toFun y := (splitEquiv S i₀ hi₀).symm (false, y)
  map_add' y₁ y₂ := by
    ext i
    by_cases hi : i = i₀
    · subst hi
      simp only [splitEquiv, Equiv.coe_fn_symm_mk, ↓reduceDIte, Pi.add_apply]
      have hzero : ∀ a : Bool, false + a = a := fun a => by cases a <;> rfl
      simp_rw [hzero]
      have hsplit (j : {j : κ // j ≠ i}) :
          (if j.val ∈ S then y₁ j + y₂ j else false) =
            (if j.val ∈ S then y₁ j else false) + (if j.val ∈ S then y₂ j else false) := by
        by_cases hj : j.val ∈ S
        · simp [hj]
        · simp [hj]; rfl
      simp_rw [hsplit, Finset.sum_add_distrib]
    · simp [splitEquiv, hi]
  map_smul' b y := by
    ext i
    by_cases hi : i = i₀
    · subst hi
      simp only [splitEquiv, Equiv.coe_fn_symm_mk, ↓reduceDIte, Pi.smul_apply, smul_eq_mul,
        RingHom.id_apply]
      have hzero : ∀ a : Bool, false + a = a := fun a => by cases a <;> rfl
      simp_rw [hzero]
      have hfm : ∀ a : Bool, false * a = false := fun a => by cases a <;> rfl
      have htm : ∀ a : Bool, true * a = a := fun a => by cases a <;> rfl
      cases b
      · simp_rw [hfm]
        simp only [ite_self, show (false : Bool) = 0 from rfl, Finset.sum_const_zero]
      · simp_rw [htm]
    · cases b <;> simp [splitEquiv, hi]

private theorem splitEquiv_symm_true {κ : Type*} [Fintype κ] [DecidableEq κ] (S : Finset κ)
    (i₀ : κ) (hi₀ : i₀ ∈ S) (y : {j : κ // j ≠ i₀} → Bool) :
    (splitEquiv S i₀ hi₀).symm (true, y) = Pi.single i₀ true + splitHom S i₀ hi₀ y := by
  ext i
  by_cases hi : i = i₀
  · subst hi; simp [splitEquiv, splitHom]; rfl
  · simp [splitEquiv, splitHom, hi]

private noncomputable def minorityFrac {κ : Type*} [Fintype κ] [DecidableEq κ]
    (h : (κ → Bool) → Bool) : ℝ :=
  min (𝔼 x, BitString.bitVal ℝ (h x)) (𝔼 x, BitString.bitVal ℝ (!h x))

private theorem minorityFrac_nonneg {κ : Type*} [Fintype κ] [DecidableEq κ]
    (h : (κ → Bool) → Bool) : 0 ≤ minorityFrac h :=
  le_min (Finset.expect_nonneg fun _ _ => by cases h _ <;> norm_num)
    (Finset.expect_nonneg fun _ _ => by cases h _ <;> norm_num)

private theorem expect_bitVal_add_not {κ : Type*} [Fintype κ] [DecidableEq κ]
    (h : (κ → Bool) → Bool) :
    (𝔼 x, BitString.bitVal ℝ (h x)) + (𝔼 x, BitString.bitVal ℝ (!h x)) = 1 := by
  rw [← Finset.expect_add_distrib]
  have h1 : ∀ x, BitString.bitVal ℝ (h x) + BitString.bitVal ℝ (!h x) = 1 := fun x => by
    cases h x <;> norm_num
  simp_rw [h1]
  exact Fintype.expect_const 1

private theorem minorityFrac_le_half {κ : Type*} [Fintype κ] [DecidableEq κ]
    (h : (κ → Bool) → Bool) : minorityFrac h ≤ 1 / 2 := by
  have hsum := expect_bitVal_add_not h
  rcases le_total (𝔼 x, BitString.bitVal ℝ (h x)) (𝔼 x, BitString.bitVal ℝ (!h x)) with hle | hle
  · rw [minorityFrac, min_eq_left hle]; linarith
  · rw [minorityFrac, min_eq_right hle]; linarith

private theorem min_two_eq (a b : ℝ) : min a b = (a + b) / 2 - |a - b| / 2 := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, abs_of_nonpos (sub_nonpos.mpr hab)]
    ring
  · rw [min_eq_right hba, abs_of_nonneg (sub_nonneg.mpr hba)]
    ring

private noncomputable def minorityIndicator {κ : Type*} [Fintype κ] [DecidableEq κ]
    (h : (κ → Bool) → Bool) : (κ → Bool) → ℝ :=
  fun x => BitString.bitVal ℝ (if (𝔼 z, BitString.bitVal ℝ (h z)) ≤ 1 / 2 then h x else !h x)

private theorem minorityIndicator_eq_pos {κ : Type*} [Fintype κ] [DecidableEq κ]
    {h : (κ → Bool) → Bool} (hle : (𝔼 z, BitString.bitVal ℝ (h z)) ≤ 1 / 2) :
    minorityIndicator h = fun x => BitString.bitVal ℝ (h x) := by
  ext x; dsimp only [minorityIndicator]; rw [ite_eq_left hle]

private theorem minorityIndicator_eq_neg {κ : Type*} [Fintype κ] [DecidableEq κ]
    {h : (κ → Bool) → Bool} (hle : ¬ (𝔼 z, BitString.bitVal ℝ (h z)) ≤ 1 / 2) :
    minorityIndicator h = fun x => BitString.bitVal ℝ (!h x) := by
  ext x; dsimp only [minorityIndicator]; rw [ite_eq_right hle]

private theorem expect_minorityIndicator {κ : Type*} [Fintype κ] [DecidableEq κ]
    (h : (κ → Bool) → Bool) : 𝔼 x, minorityIndicator h x = minorityFrac h := by
  have hsum := expect_bitVal_add_not h
  by_cases hle : (𝔼 z, BitString.bitVal ℝ (h z)) ≤ 1 / 2
  · rw [minorityIndicator_eq_pos hle, minorityFrac, min_eq_left (by linarith)]
  · rw [minorityIndicator_eq_neg hle, minorityFrac, min_eq_right (by linarith)]

private theorem sum_fourierCoeff_sq_minorityIndicator {κ : Type*} [Fintype κ] [DecidableEq κ]
    (h : (κ → Bool) → Bool) :
    ∑ T : Finset κ, BitString.fourierCoeff (minorityIndicator h) T ^ 2 = minorityFrac h := by
  simp_rw [sq]
  rw [← BitString.expect_mul_eq_sum_fourierCoeff_mul (minorityIndicator h) (minorityIndicator h),
    ← expect_minorityIndicator h]
  refine Finset.expect_congr rfl fun x _ => ?_
  dsimp only [minorityIndicator]
  by_cases hle : (𝔼 z, BitString.bitVal ℝ (h z)) ≤ 1 / 2 <;>
    simp only [hle, ↓reduceIte] <;> cases h x <;> norm_num

private theorem abs_fourierCoeff_minorityIndicator_of_ne_empty {κ : Type*} [Fintype κ]
    [DecidableEq κ] (h : (κ → Bool) → Bool) {T : Finset κ} (hT : T ≠ ∅) :
    |BitString.fourierCoeff (minorityIndicator h) T| =
      (1 / 2 : ℝ) * |BitString.fourierCoeff (fun x => BitString.signVal (h x)) T| := by
  have hTne : T.Nonempty := Finset.ne_empty_iff_nonempty.mp hT
  have hneg : BitString.fourierCoeff (fun x => BitString.signVal (!h x)) T =
      -BitString.fourierCoeff (fun x => BitString.signVal (h x)) T := by
    have hfn : (fun x => BitString.signVal (!h x)) =
        fun x => (-1 : ℝ) * BitString.signVal (h x) := by
      ext x; cases h x <;> norm_num
    rw [hfn, BitString.fourierCoeff_const_mul, neg_one_mul]
  by_cases hle : (𝔼 z, BitString.bitVal ℝ (h z)) ≤ 1 / 2
  · rw [minorityIndicator_eq_pos hle, BitString.fourierCoeff_bitVal_of_nonempty h hTne, abs_div,
      abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_eq_mul_inv, one_div, mul_comm]
  · rw [minorityIndicator_eq_neg hle,
      BitString.fourierCoeff_bitVal_of_nonempty (fun x => !h x) hTne, hneg, abs_div, abs_neg,
      abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_eq_mul_inv, one_div, mul_comm]

private theorem minorityFrac_ge_inv_sparsity {κ : Type*} [Fintype κ] [DecidableEq κ]
    (h : (κ → Bool) → Bool) {s : ℕ} (hs : fourierSparsitySign h ≤ s)
    (hnonconst : ∃ x₀ x₁, h x₀ ≠ h x₁) :
    (s + 1 : ℝ)⁻¹ ≤ minorityFrac h := by
  let g₀₁ := minorityIndicator h
  have hex_one : ∃ x : κ → Bool, g₀₁ x = 1 := by
    obtain ⟨x₀, x₁, hne⟩ := hnonconst
    have hchoose : ∀ b : Bool, ∃ x : κ → Bool, h x = b := fun b => by
      cases hx₀ : h x₀ <;> cases hx₁ : h x₁ <;> cases b
      all_goals first | exact ⟨x₀, hx₀⟩ | exact ⟨x₁, hx₁⟩ | exact absurd (hx₀.trans hx₁.symm) hne
    by_cases hle : (𝔼 z, BitString.bitVal ℝ (h z)) ≤ 1 / 2
    · obtain ⟨x, hx⟩ := hchoose true
      exact ⟨x, by simp [g₀₁, minorityIndicator_eq_pos hle, hx]⟩
    · obtain ⟨x, hx⟩ := hchoose false
      exact ⟨x, by simp [g₀₁, minorityIndicator_eq_neg hle, hx]⟩
  let suppG := fourierSupport g₀₁
  have hsuppG_card : #suppG ≤ s + 1 := by
    let suppH := fourierSupport fun x => BitString.signVal (h x)
    have hsub : suppG ⊆ insert (∅ : Finset κ) suppH := by
      intro T hT
      by_cases hT0 : T = ∅
      · subst hT0; exact Finset.mem_insert_self _ _
      · apply Finset.mem_insert_of_mem
        simp only [suppG, suppH, fourierSupport, Finset.mem_filter, Finset.mem_univ,
          true_and] at hT ⊢
        intro h0
        apply hT
        have := abs_fourierCoeff_minorityIndicator_of_ne_empty h hT0
        rw [h0, abs_zero, mul_zero, abs_eq_zero] at this
        exact this
    have hs_h : #suppH ≤ s := hs
    finset_card
  obtain ⟨x_one, hx_one⟩ := hex_one
  have hexpand := BitString.sum_fourierCoeff_mul_chi g₀₁ x_one
  rw [hx_one] at hexpand
  have h1_le : (1 : ℝ) ≤ ∑ T ∈ suppG, |BitString.fourierCoeff g₀₁ T| := by
    calc (1 : ℝ) = ∑ T : Finset κ, BitString.fourierCoeff g₀₁ T * BitString.chi ℝ T x_one :=
          hexpand.symm
      _ = ∑ T ∈ suppG, BitString.fourierCoeff g₀₁ T * BitString.chi ℝ T x_one := by
          refine (Finset.sum_subset (Finset.subset_univ suppG) ?_).symm
          intro T _ hT
          simp only [suppG, fourierSupport, Finset.mem_filter, Finset.mem_univ, true_and,
            not_not] at hT
          simp [hT]
      _ ≤ ∑ T ∈ suppG, |BitString.fourierCoeff g₀₁ T * BitString.chi ℝ T x_one| :=
          Finset.sum_le_sum fun _ _ => le_abs_self _
      _ = ∑ T ∈ suppG, |BitString.fourierCoeff g₀₁ T| := by
          refine Finset.sum_congr rfl fun T _ => by simp [abs_mul]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq suppG (fun _ => (1 : ℝ))
    (fun T => |BitString.fourierCoeff g₀₁ T|)
  have h1_sq : (1 : ℝ) ≤ (#suppG : ℝ) * ∑ T ∈ suppG, BitString.fourierCoeff g₀₁ T ^ 2 := by
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs] at hcs
    exact (show (1 : ℝ) ≤ (∑ T ∈ suppG, |BitString.fourierCoeff g₀₁ T|) ^ 2 by nlinarith).trans hcs
  have hsum_eq : ∑ T ∈ suppG, BitString.fourierCoeff g₀₁ T ^ 2 = minorityFrac h := by
    rw [← sum_fourierCoeff_sq_minorityIndicator h]
    refine Finset.sum_subset (Finset.subset_univ suppG) ?_
    intro T _ hT
    simp only [suppG, fourierSupport, Finset.mem_filter, Finset.mem_univ, true_and,
      not_not] at hT
    simp [hT]
  have hm_nonneg : 0 ≤ minorityFrac h := minorityFrac_nonneg h
  rw [hsum_eq] at h1_sq
  have hspos : (0 : ℝ) < s + 1 := by positivity
  rw [inv_eq_one_div, div_le_iff₀ hspos]
  cast_nlinarith [hsuppG_card]

private theorem exists_large_fourierCoeff_minority {κ : Type*} [Fintype κ] [DecidableEq κ]
    (h : (κ → Bool) → Bool) {m : ℕ} (hm : 1 ≤ m) (hspec : spectralNorm h ≤ m)
    (hp_pos : 0 < minorityFrac h) :
    ∃ T : Finset κ, T.Nonempty ∧
      minorityFrac h / m ≤ |BitString.fourierCoeff (minorityIndicator h) T| := by
  let g₀₁ := minorityIndicator h
  have hp_le : minorityFrac h ≤ 1 / 2 := minorityFrac_le_half h
  have hvar : ∑ T ∈ Finset.univ.erase (∅ : Finset κ), BitString.fourierCoeff g₀₁ T ^ 2 =
      minorityFrac h * (1 - minorityFrac h) := by
    have hparseval := sum_fourierCoeff_sq_minorityIndicator h
    have h0 : BitString.fourierCoeff g₀₁ ∅ = minorityFrac h := by
      rw [BitString.fourierCoeff_empty]
      exact expect_minorityIndicator h
    rw [← Finset.sum_erase_add Finset.univ (fun T => BitString.fourierCoeff g₀₁ T ^ 2)
      (Finset.mem_univ (∅ : Finset κ)), h0] at hparseval
    linarith
  have hnonempty_var : (Finset.univ.erase (∅ : Finset κ)).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Finset.sum_empty] at hvar
    nlinarith
  obtain ⟨Tstar, hTstar_mem, hTstar_max⟩ :=
    Finset.exists_max_image (Finset.univ.erase (∅ : Finset κ))
      (fun T => |BitString.fourierCoeff g₀₁ T|) hnonempty_var
  have hTstar_nonempty : Tstar.Nonempty :=
    Finset.ne_empty_iff_nonempty.mp (Finset.mem_erase.mp hTstar_mem).1
  have hL1_erase : ∑ T ∈ Finset.univ.erase (∅ : Finset κ), |BitString.fourierCoeff g₀₁ T| ≤
      (m : ℝ) / 2 := by
    calc ∑ T ∈ Finset.univ.erase (∅ : Finset κ), |BitString.fourierCoeff g₀₁ T|
        = ∑ T ∈ Finset.univ.erase (∅ : Finset κ),
            (1 / 2 : ℝ) * |BitString.fourierCoeff (fun x => BitString.signVal (h x)) T| :=
          Finset.sum_congr rfl fun T hT =>
            abs_fourierCoeff_minorityIndicator_of_ne_empty h (Finset.mem_erase.mp hT).1
      _ = (1 / 2 : ℝ) * ∑ T ∈ Finset.univ.erase (∅ : Finset κ),
            |BitString.fourierCoeff (fun x => BitString.signVal (h x)) T| := by
          rw [← Finset.mul_sum]
      _ ≤ (1 / 2 : ℝ) * spectralNorm h := by
          gcongr
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            fun _ _ _ => abs_nonneg _
      _ ≤ (m : ℝ) / 2 := by linarith
  have hsq_le :
      ∑ T ∈ Finset.univ.erase (∅ : Finset κ), BitString.fourierCoeff g₀₁ T ^ 2 ≤
        |BitString.fourierCoeff g₀₁ Tstar| *
          ∑ T ∈ Finset.univ.erase (∅ : Finset κ), |BitString.fourierCoeff g₀₁ T| := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun T hT => ?_
    rw [← sq_abs, sq]
    exact mul_le_mul_of_nonneg_right (hTstar_max T hT) (abs_nonneg _)
  have hprod : minorityFrac h / 2 ≤ |BitString.fourierCoeff g₀₁ Tstar| * ((m : ℝ) / 2) := by
    calc minorityFrac h / 2 ≤ minorityFrac h * (1 - minorityFrac h) := by nlinarith
      _ = ∑ T ∈ Finset.univ.erase (∅ : Finset κ), BitString.fourierCoeff g₀₁ T ^ 2 := hvar.symm
      _ ≤ |BitString.fourierCoeff g₀₁ Tstar| *
            ∑ T ∈ Finset.univ.erase (∅ : Finset κ), |BitString.fourierCoeff g₀₁ T| := hsq_le
      _ ≤ |BitString.fourierCoeff g₀₁ Tstar| * ((m : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left hL1_erase (abs_nonneg _)
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  refine ⟨Tstar, hTstar_nonempty, ?_⟩
  rw [div_le_iff₀ hmpos]
  linarith

private theorem splitEquiv_branch_expectations {κ : Type*} [Fintype κ] [DecidableEq κ]
    (h : (κ → Bool) → Bool) (T : Finset κ) (i₀ : κ) (hi₀ : i₀ ∈ T) :
    let pf := 𝔼 y : {j : κ // j ≠ i₀} → Bool,
      minorityIndicator h ((splitEquiv T i₀ hi₀).symm (false, y))
    let pt := 𝔼 y : {j : κ // j ≠ i₀} → Bool,
      minorityIndicator h ((splitEquiv T i₀ hi₀).symm (true, y))
    (pf + pt) / 2 = minorityFrac h ∧
      (pf - pt) / 2 = BitString.fourierCoeff (minorityIndicator h) T := by
  let g₀₁ := minorityIndicator h
  have hbool (φ : Bool → ℝ) : 𝔼 b : Bool, φ b = (φ false + φ true) / 2 := by
    rw [Fintype.expect_eq_sum_div_card]
    simp [Fintype.card_bool]
    ring
  refine ⟨?_, ?_⟩
  · rw [← expect_minorityIndicator h, Fintype.expect_equiv (splitEquiv T i₀ hi₀)
      g₀₁ (fun p => g₀₁ ((splitEquiv T i₀ hi₀).symm p)) (fun x => by simp),
      Fintype.expect_prod_type]
    simp_rw [hbool]
    rfl
  · have hchi_b (b : Bool) (y : {j : κ // j ≠ i₀} → Bool) :
        BitString.chi ℝ T ((splitEquiv T i₀ hi₀).symm (b, y)) = BitString.signVal b := by
      rw [BitString.chi_eq_signVal_parityOn]
      have hpar : parityOn T ((splitEquiv T i₀ hi₀).symm (b, y)) = b :=
        congrArg Prod.fst ((splitEquiv T i₀ hi₀).apply_symm_apply (b, y))
      rw [hpar]
    have heq : (𝔼 x : κ → Bool, BitString.chi ℝ T x * g₀₁ x) =
        𝔼 p : Bool × ({j : κ // j ≠ i₀} → Bool),
          BitString.chi ℝ T ((splitEquiv T i₀ hi₀).symm p) *
            g₀₁ ((splitEquiv T i₀ hi₀).symm p) :=
      Fintype.expect_equiv (splitEquiv T i₀ hi₀) _ _ (fun x => by simp)
    have hex_swap :
        (𝔼 p : Bool × ({j : κ // j ≠ i₀} → Bool),
          BitString.chi ℝ T ((splitEquiv T i₀ hi₀).symm p) *
            g₀₁ ((splitEquiv T i₀ hi₀).symm p)) =
        𝔼 b : Bool, BitString.signVal b *
          (𝔼 y : {j : κ // j ≠ i₀} → Bool, g₀₁ ((splitEquiv T i₀ hi₀).symm (b, y))) := by
      rw [Fintype.expect_prod_type]
      refine Finset.expect_congr rfl fun b _ => ?_
      simp_rw [hchi_b b, ← Finset.mul_expect]
    have hfc_eq : BitString.fourierCoeff g₀₁ T = 𝔼 x : κ → Bool, BitString.chi ℝ T x * g₀₁ x := by
      rw [BitString.fourierCoeff_eq_sum]
      have hcard : (Fintype.card (κ → Bool) : ℝ) = (2 : ℝ) ^ Fintype.card κ := by simp
      rw [← hcard, ← Fintype.expect_eq_sum_div_card]
      refine Finset.expect_congr rfl fun x _ => mul_comm _ _
    rw [hfc_eq, heq, hex_swap, hbool]
    simp only [BitString.signVal_false, one_mul, BitString.signVal_true, neg_mul]
    ring

private theorem splitEquiv_affine_bounds {κ : Type*} [Fintype κ] [DecidableEq κ]
    (h : (κ → Bool) → Bool) (T : Finset κ) (i₀ : κ) (hi₀ : i₀ ∈ T) (b : Bool) :
    fourierSparsitySign (fun y => h ((splitEquiv T i₀ hi₀).symm (b, y))) ≤ fourierSparsitySign h ∧
      spectralNorm (fun y => h ((splitEquiv T i₀ hi₀).symm (b, y))) ≤ spectralNorm h := by
  cases b
  · exact ⟨by simpa [splitHom] using fourierSparsitySign_affine_comp_le h 0 (splitHom T i₀ hi₀),
      by simpa [splitHom] using spectralNorm_affine_comp_le h 0 (splitHom T i₀ hi₀)⟩
  · have hfn : (fun y => h ((splitEquiv T i₀ hi₀).symm (true, y))) =
        fun y => h (Pi.single i₀ true + splitHom T i₀ hi₀ y) :=
      funext fun y => congrArg h (splitEquiv_symm_true T i₀ hi₀ y)
    rw [hfn]
    exact ⟨fourierSparsitySign_affine_comp_le h (Pi.single i₀ true) (splitHom T i₀ hi₀),
      spectralNorm_affine_comp_le h (Pi.single i₀ true) (splitHom T i₀ hi₀)⟩

/-- **TWXZ13 Density-Decay Step** ([TsangWongXieZhang2013]): if `h : (κ → Bool) → Bool` is
nonconstant with `fourierSparsitySign h ≤ s` (`1 ≤ s`) and `spectralNorm h ≤ m` (`1 ≤ m`), then
`(s + 1 : ℝ)⁻¹ ≤ minorityFrac h` and there exist a nonempty parity `T*` and branch `b_min`
reducing `minorityFrac` by at least a `(1 - 1 / m)` factor while preserving sparsity and spectral
norm bounds. -/
private theorem density_decay_step {κ : Type*} [Fintype κ] [DecidableEq κ]
    (h : (κ → Bool) → Bool) {s m : ℕ} (hs : fourierSparsitySign h ≤ s) (hm : 1 ≤ m)
    (hspec : spectralNorm h ≤ m) (hnonconst : ∃ x₀ x₁, h x₀ ≠ h x₁) :
    (s + 1 : ℝ)⁻¹ ≤ minorityFrac h ∧
      ∃ (T : Finset κ) (hT : T.Nonempty) (b : Bool),
        let i₀ := hT.choose
        let h' : ({j : κ // j ≠ i₀} → Bool) → Bool :=
          fun y => h ((splitEquiv T i₀ hT.choose_spec).symm (b, y))
        minorityFrac h' ≤ minorityFrac h * (1 - (m : ℝ)⁻¹) ∧
        fourierSparsitySign h' ≤ fourierSparsitySign h ∧
        spectralNorm h' ≤ spectralNorm h := by
  have hp_lb : (s + 1 : ℝ)⁻¹ ≤ minorityFrac h := minorityFrac_ge_inv_sparsity h hs hnonconst
  have hp_pos : 0 < minorityFrac h := lt_of_lt_of_le (by positivity) hp_lb
  obtain ⟨Tstar, hTstar_nonempty, hM_lb⟩ :=
    exists_large_fourierCoeff_minority h hm hspec hp_pos
  let i₀ := hTstar_nonempty.choose
  have hi₀ : i₀ ∈ Tstar := hTstar_nonempty.choose_spec
  let pf := 𝔼 y : {j : κ // j ≠ i₀} → Bool,
    minorityIndicator h ((splitEquiv Tstar i₀ hi₀).symm (false, y))
  let pt := 𝔼 y : {j : κ // j ≠ i₀} → Bool,
    minorityIndicator h ((splitEquiv Tstar i₀ hi₀).symm (true, y))
  obtain ⟨havg, hdiff⟩ := splitEquiv_branch_expectations h Tstar i₀ hi₀
  let b_branch : Bool := if pf ≤ pt then false else true
  have hbounds := splitEquiv_affine_bounds h Tstar i₀ hi₀ b_branch
  refine ⟨hp_lb, Tstar, hTstar_nonempty, b_branch, ?_, hbounds.1, hbounds.2⟩
  have hmin_le : min pf pt ≤ minorityFrac h * (1 - (m : ℝ)⁻¹) := by
    have hm2 := min_two_eq pf pt
    have habs : |pf - pt| / 2 = |(pf - pt) / 2| := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h1 : minorityFrac h * (m : ℝ)⁻¹ ≤
        |BitString.fourierCoeff (minorityIndicator h) Tstar| := by
      simpa [div_eq_mul_inv] using hM_lb
    rw [havg, habs, hdiff] at hm2
    linarith
  have hbranch_eq : (𝔼 y : {j : κ // j ≠ i₀} → Bool,
      minorityIndicator h ((splitEquiv Tstar i₀ hi₀).symm (b_branch, y))) = min pf pt := by
    by_cases hpfpt : pf ≤ pt
    · simp [b_branch, hpfpt, pf]
    · simp [b_branch, hpfpt, min_eq_right (le_of_not_ge hpfpt), pt]
  have hmin_branch :
      minorityFrac (fun y => h ((splitEquiv Tstar i₀ hi₀).symm (b_branch, y))) ≤
        𝔼 y : {j : κ // j ≠ i₀} → Bool,
          minorityIndicator h ((splitEquiv Tstar i₀ hi₀).symm (b_branch, y)) := by
    unfold minorityFrac
    by_cases hle : (𝔼 z, BitString.bitVal ℝ (h z)) ≤ 1 / 2
    · rw [minorityIndicator_eq_pos hle]
      exact min_le_left _ _
    · rw [minorityIndicator_eq_neg hle]
      exact min_le_right _ _
  exact hmin_branch.trans (hbranch_eq.le.trans hmin_le)

private theorem exists_const_affine_of_decay {n s m : ℕ} (hm : 1 ≤ m) :
    ∀ {κ : Type*} [Fintype κ] [DecidableEq κ] (h : (κ → Bool) → Bool),
      fourierSparsitySign h ≤ s → spectralNorm h ≤ m →
      minorityFrac h * (1 - (m : ℝ)⁻¹) ^ n < (s + 1 : ℝ)⁻¹ →
      ∃ (Ss : List (Finset κ)) (a : κ → Bool),
        Ss.length ≤ n ∧ ∀ x : κ → Bool,
          (∀ S ∈ Ss, parityOn S x = parityOn S a) → h x = h a := by
  induction n with
  | zero =>
      intro κ _ _ h hs' hspec hlt
      simp only [pow_zero, mul_one] at hlt
      refine ⟨[], 0, by simp, fun x _ => ?_⟩
      by_contra hne
      have := (density_decay_step h hs' hm hspec ⟨x, 0, hne⟩).1
      linarith
  | succ n ih =>
      intro κ _ _ h hs' hspec hlt
      by_cases hconst : ∀ x : κ → Bool, h x = h 0
      · exact ⟨[], 0, by simp, fun x _ => hconst x⟩
      · push Not at hconst
        obtain ⟨x₀, hx₀⟩ := hconst
        obtain ⟨_, T, hT, b, hmin, hs_sub, hspec_sub⟩ :=
          density_decay_step h hs' hm hspec ⟨x₀, 0, hx₀⟩
        let i₀ := hT.choose
        have hi₀ := hT.choose_spec
        let h' : ({j : κ // j ≠ i₀} → Bool) → Bool :=
          fun y => h ((splitEquiv T i₀ hi₀).symm (b, y))
        have hdecay_pos : 0 ≤ (1 - (m : ℝ)⁻¹) ^ n := by
          apply pow_nonneg
          have : (m : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hm)
          linarith
        have hlt' : minorityFrac h' * (1 - (m : ℝ)⁻¹) ^ n < (s + 1 : ℝ)⁻¹ := by
          calc minorityFrac h' * (1 - (m : ℝ)⁻¹) ^ n
              ≤ (minorityFrac h * (1 - (m : ℝ)⁻¹)) * (1 - (m : ℝ)⁻¹) ^ n :=
                mul_le_mul_of_nonneg_right hmin hdecay_pos
            _ = minorityFrac h * (1 - (m : ℝ)⁻¹) ^ (n + 1) := by ring
            _ < (s + 1 : ℝ)⁻¹ := hlt
        obtain ⟨Ss', a', hlen', ha'⟩ := ih h' (hs_sub.trans hs') (hspec_sub.trans hspec) hlt'
        let valEmb : {j : κ // j ≠ i₀} ↪ κ := ⟨Subtype.val, Subtype.val_injective⟩
        let a : κ → Bool := (splitEquiv T i₀ hi₀).symm (b, a')
        refine ⟨T :: Ss'.map (Finset.map valEmb), a, by simpa using Nat.succ_le_succ hlen', ?_⟩
        intro x hx
        have hTx : parityOn T x = parityOn T a :=
          hx T (List.mem_cons_self ..)
        have hTa : parityOn T a = b :=
          congrArg Prod.fst ((splitEquiv T i₀ hi₀).apply_symm_apply (b, a'))
        let y : {j : κ // j ≠ i₀} → Bool := fun j => x j.val
        have hx_eq : x = (splitEquiv T i₀ hi₀).symm (b, y) := by
          have hpair : splitEquiv T i₀ hi₀ x = (b, y) := by
            ext <;> simp [splitEquiv, hTx, hTa, y]
          rw [← hpair, Equiv.symm_apply_apply]
        have hy_Ss : ∀ S ∈ Ss', parityOn S y = parityOn S a' := by
          intro S hS
          have hmemb : S.map valEmb ∈ T :: Ss'.map (Finset.map valEmb) :=
            List.mem_cons_of_mem _ (List.mem_map_of_mem hS)
          have heq := hx (S.map valEmb) hmemb
          have hmap (z : κ → Bool) :
              parityOn (S.map valEmb) z = parityOn S (fun j => z j.val) := by
            simp only [parityOn_eq_sum, Finset.sum_map]
            rfl
          have ha'_eq : (fun j : {j : κ // j ≠ i₀} => a j.val) = a' := by
            ext j
            exact congrArg (fun p => p.2 j) ((splitEquiv T i₀ hi₀).apply_symm_apply (b, a'))
          rw [hmap x, hmap a, ha'_eq] at heq
          exact heq
        have hfa := ha' y hy_Ss
        change h ((splitEquiv T i₀ hi₀).symm (b, y)) = h a at hfa
        rwa [← hx_eq] at hfa

/-- **Existence of a low-codimension monochromatic affine subspace** ([TsangWongXieZhang2013]):
every Boolean function `f : (ι → Bool) → Bool` of `±1`-Fourier sparsity `s` is constant on an
affine subspace defined by at most `(Nat.sqrt s + 1) * Nat.clog 2 (s + 1)` parity equations. -/
theorem exists_const_affineSubspace_of_fourierSparsity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) :
    ∃ (Ss : List (Finset ι)) (a : ι → Bool),
      Ss.length ≤
        (Nat.sqrt (fourierSparsitySign f) + 1) * Nat.clog 2 (fourierSparsitySign f + 1) ∧
      ∀ x : ι → Bool,
        (∀ S ∈ Ss, parityOn S x = parityOn S a) → f x = f a := by
  set s := fourierSparsitySign f
  set m := Nat.sqrt s + 1
  have hs1 : 1 ≤ s := one_le_fourierSparsitySign f
  have hm1 : 1 ≤ m := by omega
  have hspec_le_m : spectralNorm f ≤ m := by
    have hsqrt : √(s : ℝ) ≤ m := by
      have hs_lt : s < m ^ 2 := by
        simpa [m, sq] using Nat.lt_succ_sqrt' s
      exact Real.sqrt_le_iff.mpr ⟨by positivity, by exact_mod_cast hs_lt.le⟩
    exact (spectralNorm_le_sqrt_fourierSparsitySign f).trans hsqrt
  have hber : (1 - (m : ℝ)⁻¹) ^ m ≤ 1 / 2 := by
    have hm_pos : (0 : ℝ) < m := by positivity
    have h1 := Real.one_sub_pow_le_one_div_one_add_mul (p := (m : ℝ)⁻¹) (by positivity)
      (inv_le_one_of_one_le₀ (by exact_mod_cast hm1)) m
    have hm_cancel : (m : ℝ) * (m : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hm_pos.ne'
    rwa [hm_cancel, show (1 + 1 : ℝ) = 2 by norm_num] at h1
  have hpow : (1 - (m : ℝ)⁻¹) ^ (m * Nat.clog 2 (s + 1)) ≤ (s + 1 : ℝ)⁻¹ := by
    rw [pow_mul]
    calc ((1 - (m : ℝ)⁻¹) ^ m) ^ Nat.clog 2 (s + 1)
        ≤ (1 / 2 : ℝ) ^ Nat.clog 2 (s + 1) :=
          pow_le_pow_left₀ (pow_nonneg (by
            have : (m : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hm1)
            linarith) _) hber _
      _ = ((2 ^ Nat.clog 2 (s + 1) : ℕ) : ℝ)⁻¹ := by simp [one_div, inv_pow]
      _ ≤ (s + 1 : ℝ)⁻¹ := by
          gcongr
          exact_mod_cast Nat.le_pow_clog (by norm_num) (s + 1)
  have hlt : minorityFrac f * (1 - (m : ℝ)⁻¹) ^ (m * Nat.clog 2 (s + 1)) < (s + 1 : ℝ)⁻¹ := by
    have hp_le := minorityFrac_le_half f
    have hpow_nonneg : 0 ≤ (1 - (m : ℝ)⁻¹) ^ (m * Nat.clog 2 (s + 1)) :=
      pow_nonneg (by
        have : (m : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hm1)
        linarith) _
    have hspos : (0 : ℝ) < (s + 1 : ℝ)⁻¹ := by positivity
    calc minorityFrac f * (1 - (m : ℝ)⁻¹) ^ (m * Nat.clog 2 (s + 1))
        ≤ (1 / 2 : ℝ) * (1 - (m : ℝ)⁻¹) ^ (m * Nat.clog 2 (s + 1)) :=
          mul_le_mul_of_nonneg_right hp_le hpow_nonneg
      _ ≤ (1 / 2 : ℝ) * (s + 1 : ℝ)⁻¹ := by linarith
      _ < (s + 1 : ℝ)⁻¹ := by linarith
  exact exists_const_affine_of_decay hm1 f le_rfl hspec_le_m hlt

end MonochromaticSubspace

/-! ### Part 5: Tsang–Wong–Xie–Zhang PDT and XOR Log-Rank Upper Bounds -/

section UpperBounds

/-- Parameterize a `Bool`-linear subspace `V : Submodule Bool (ι → Bool)` over `ZMod 2` via
`BitString.linearMapZModEquiv`, returning `k`, `L : (Fin k → Bool) →ₗ[Bool] (ι → Bool)`,
`π : (ι → Bool) →ₗ[Bool] (Fin k → Bool)` with `π (L u) = u`, and `∀ v ∈ V, L (π v) = v`. -/
private theorem exists_submodule_retract {ι : Type*} [Finite ι]
    (V : Submodule Bool (ι → Bool)) :
    ∃ (k : ℕ) (L : (Fin k → Bool) →ₗ[Bool] (ι → Bool))
      (π : (ι → Bool) →ₗ[Bool] (Fin k → Bool)),
      (∀ u, π (L u) = u) ∧ (∀ v ∈ V, L (π v) = v) ∧ ∀ u, L u ∈ V := by
  classical
  let W := BitString.submoduleZModIso ι V
  let k := Module.finrank (ZMod 2) W
  let eW : (Fin k → ZMod 2) ≃ₗ[ZMod 2] W := LinearEquiv.ofFinrankEq (Fin k → ZMod 2) W (by simp [k])
  let LZ : (Fin k → ZMod 2) →ₗ[ZMod 2] (ι → ZMod 2) := W.subtype.comp eW.toLinearMap
  obtain ⟨C, hWC⟩ := Submodule.exists_isCompl W
  let q := W.projectionOnto C hWC
  let πZ : (ι → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2) := eW.symm.toLinearMap.comp q
  let L : (Fin k → Bool) →ₗ[Bool] (ι → Bool) := (BitString.linearMapZModEquiv (Fin k) ι).symm LZ
  let π : (ι → Bool) →ₗ[Bool] (Fin k → Bool) := (BitString.linearMapZModEquiv ι (Fin k)).symm πZ
  have hπ : ∀ x, BitString.toZModSpace (Fin k) (π x) = πZ (BitString.toZModSpace ι x) := fun x => by
    dsimp [π]
    rw [BitString.linearMapZModEquiv_symm_apply]
    exact (BitString.toZModSpace (Fin k)).apply_symm_apply _
  have hL : ∀ y, BitString.toZModSpace ι (L y) = LZ (BitString.toZModSpace (Fin k) y) := fun y => by
    dsimp [L]
    rw [BitString.linearMapZModEquiv_symm_apply]
    exact (BitString.toZModSpace ι).apply_symm_apply _
  refine ⟨k, L, π, fun u => ?_, fun v hv => ?_, fun u => ?_⟩
  · apply (BitString.toZModSpace (Fin k)).injective
    rw [hπ, hL]
    dsimp [πZ, LZ, q]
    change eW.symm (W.projectionOnto C hWC ↑(eW (BitString.toZModSpace (Fin k) u))) =
      BitString.toZModSpace (Fin k) u
    rw [Submodule.projectionOnto_apply_left hWC (eW (BitString.toZModSpace (Fin k) u)),
      eW.symm_apply_apply]
  · have hvW : BitString.toZModSpace ι v ∈ W :=
      BitString.toZModSpace_mem_submoduleZModIso.mpr hv
    apply (BitString.toZModSpace ι).injective
    rw [hL, hπ]
    dsimp [LZ, πZ, q]
    rw [eW.apply_symm_apply]
    exact Subtype.ext_iff.mp (Submodule.projectionOnto_apply_left hWC ⟨_, hvW⟩)
  · have hmem : BitString.toZModSpace ι (L u) ∈ W := by
      rw [hL]
      exact (eW (BitString.toZModSpace (Fin k) u)).property
    exact BitString.toZModSpace_mem_submoduleZModIso.mp hmem

/-- A Boolean function with `fourierSparsitySign f = 1` is either constant or a single parity
(or its negation), hence has `ParityDecisionTree.complexity f ≤ 1`. -/
private theorem complexity_le_one_of_fourierSparsitySign_eq_one {ι : Type*} [Fintype ι]
    [DecidableEq ι] (f : (ι → Bool) → Bool) (hs : fourierSparsitySign f = 1) :
    ParityDecisionTree.complexity f ≤ 1 := by
  let supp := fourierSupport fun x => BitString.signVal (f x)
  obtain ⟨S₀, hS₀⟩ := Finset.card_eq_one.mp hs
  have hsupp_eq : supp = {S₀} := hS₀
  have hzero : ∀ S ≠ S₀, BitString.fourierCoeff (fun x => BitString.signVal (f x)) S = 0 := by
    intro S hne
    have hmem : S ∉ supp := by rw [hsupp_eq]; simp [hne]
    simp only [supp, fourierSupport, Finset.mem_filter, Finset.mem_univ, true_and,
      not_not] at hmem
    exact hmem
  have hsq : BitString.fourierCoeff (fun x => BitString.signVal (f x)) S₀ ^ 2 = 1 := by
    have hsum := BitString.sum_fourierCoeff_sq_signVal f
    rw [Finset.sum_eq_single S₀ (fun S _ hne => by simp [hzero S hne])
      (fun hmem => absurd (Finset.mem_univ S₀) hmem)] at hsum
    exact hsum
  have hval : BitString.fourierCoeff (fun x => BitString.signVal (f x)) S₀ = 1 ∨
      BitString.fourierCoeff (fun x => BitString.signVal (f x)) S₀ = -1 := sq_eq_one_iff.mp hsq
  have hchi : ∀ x : ι → Bool, BitString.signVal (f x) =
      BitString.fourierCoeff (fun z => BitString.signVal (f z)) S₀ * BitString.chi ℝ S₀ x := by
    intro x
    have hex := BitString.sum_fourierCoeff_mul_chi (fun z => BitString.signVal (f z)) x
    rw [← hex, Finset.sum_eq_single S₀ (fun S _ hne => by simp [hzero S hne])
      (fun hmem => absurd (Finset.mem_univ S₀) hmem)]
  have hex : ∃ b : Bool, ∀ x : ι → Bool,
      BitString.signVal (f x) = BitString.signVal b * BitString.chi ℝ S₀ x := by
    rcases hval with h1 | hm1
    · exact ⟨false, fun x => by simpa [h1] using hchi x⟩
    · exact ⟨true, fun x => by simpa [hm1] using hchi x⟩
  obtain ⟨b, hb⟩ := hex
  refine (ParityDecisionTree.complexity_le_of_computes
    (t := .node S₀ (.leaf b) (.leaf (!b))) (fun x => ?_)).trans
      (by simp [ParityDecisionTree.depth])
  have hx := hb x
  rw [BitString.chi_eq_signVal_parityOn] at hx
  simp only [ParityDecisionTree.eval]
  cases b <;> cases hp : parityOn S₀ x <;> cases hfx : f x <;>
    simp [hp, hfx] at hx ⊢ <;> norm_num at hx

private theorem sqrt_le_two_mul_natSqrt {n : ℕ} (hn : 1 ≤ n) :
    √(n : ℝ) ≤ 2 * (Nat.sqrt n : ℝ) := by
  have hle : √(n : ℝ) ≤ (Nat.sqrt n : ℝ) + 1 :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by
      exact_mod_cast (show n ≤ (Nat.sqrt n + 1) ^ 2 by simpa [sq] using (Nat.lt_succ_sqrt' n).le)⟩
  cast_linarith [Nat.sqrt_pos.mpr hn]

private theorem pdt_folding_arith_le {s len B : ℕ} (hs2 : 2 ≤ s)
    (hlen : len ≤ (Nat.sqrt s + 1) * Nat.clog 2 (s + 1))
    (hB : (B : ℝ) ≤ 10 * √(((s + 1) / 2 : ℕ) : ℝ) * (Nat.clog 2 ((s + 1) / 2 + 1) : ℝ)) :
    (len : ℝ) + (B : ℝ) ≤ 10 * √(s : ℝ) * (Nat.clog 2 (s + 1) : ℝ) := by
  by_cases hs4 : 4 ≤ s
  · have hsqrt_s : ((Nat.sqrt s + 1 : ℕ) : ℝ) ≤ 2 * √(s : ℝ) := by
      have hle1 : (Nat.sqrt s : ℝ) ≤ √(s : ℝ) :=
        Real.le_sqrt_of_sq_le (by rw [sq]; exact_mod_cast Nat.sqrt_le s)
      cast_linarith [Nat.sqrt_pos.mpr (by omega : 0 < s)]
    have hsqrt_half : √(((s + 1) / 2 : ℕ) : ℝ) ≤ (4 / 5 : ℝ) * √(s : ℝ) := by
      have hsq_le : (((s + 1) / 2 : ℕ) : ℝ) ≤ (16 / 25 : ℝ) * (s : ℝ) := by
        cast_linarith [Nat.mul_div_le (s + 1) 2, hs4]
      calc √(((s + 1) / 2 : ℕ) : ℝ) ≤ √((16 / 25 : ℝ) * (s : ℝ)) := Real.sqrt_le_sqrt hsq_le
        _ = √((4 / 5 : ℝ) ^ 2 * (s : ℝ)) := by ring_nf
        _ = (4 / 5 : ℝ) * √(s : ℝ) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    have hclog_half : Nat.clog 2 ((s + 1) / 2 + 1) ≤ Nat.clog 2 (s + 1) :=
      Nat.clog_mono_right 2 (by omega)
    have hlen_r : (len : ℝ) ≤ ((Nat.sqrt s + 1 : ℕ) : ℝ) * (Nat.clog 2 (s + 1) : ℝ) := by
      exact_mod_cast hlen
    have hterm1 : (len : ℝ) ≤ 2 * √(s : ℝ) * (Nat.clog 2 (s + 1) : ℝ) := by
      have : 0 ≤ (Nat.clog 2 (s + 1) : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hterm2 : (B : ℝ) ≤ 8 * √(s : ℝ) * (Nat.clog 2 (s + 1) : ℝ) := by
      have : 0 ≤ √(((s + 1) / 2 : ℕ) : ℝ) := Real.sqrt_nonneg _
      have : 0 ≤ √(s : ℝ) := Real.sqrt_nonneg _
      cast_nlinarith [hclog_half]
    linarith
  · have hs23 : s = 2 ∨ s = 3 := by omega
    have hns : Nat.sqrt s = 1 := le_antisymm
      (Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr (by rcases hs23 with rfl | rfl <;> decide)))
      (Nat.le_sqrt.mpr (by omega))
    have hclog : Nat.clog 2 (s + 1) = 2 := by rcases hs23 with rfl | rfl <;> decide
    have hlen4 : len ≤ 4 := by rw [hns, hclog] at hlen; omega
    rcases hs23 with rfl | rfl
    · have hclog2 : Nat.clog 2 2 = 1 := by decide
      have hB10 : (B : ℝ) ≤ 10 := by simpa [hclog2] using hB
      have hsqrt_ge : (1 : ℝ) ≤ √(2 : ℝ) := Real.le_sqrt_of_sq_le (by norm_num)
      rw [hclog]
      cast_linarith [hlen4]
    · have hclog3 : Nat.clog 2 3 = 2 := by decide
      have hB20 : (B : ℝ) ≤ 20 * √(2 : ℝ) := by
        have hhalf3 : (3 + 1) / 2 = 2 := rfl
        rw [hhalf3, hclog3] at hB
        cast_linarith [hB]
      have hsqrt_ge : (4 : ℝ) + 20 * √(2 : ℝ) ≤ 20 * √(3 : ℝ) := by
        have hsq2 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have hsq3 : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        have hsqrt2_le : √(2 : ℝ) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
        nlinarith [Real.sqrt_nonneg (2 : ℝ), Real.sqrt_nonneg (3 : ℝ)]
      rw [hclog]
      cast_linarith [hlen4]

/-- Folding reduction step reducing any `f : (ι → Bool) → Bool` with `2 ≤ fourierSparsitySign f`
to subproblems on `Fin k → Bool` of sparsity at most `(fourierSparsitySign f + 1) / 2` after
querying at most `(Nat.sqrt s + 1) * Nat.clog 2 (s + 1)` parities. -/
private theorem pdt_folding_step {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → Bool)
    (hs2 : 2 ≤ fourierSparsitySign f)
    (hrec : ∀ (k : ℕ) (h : (Fin k → Bool) → Bool),
      fourierSparsitySign h ≤ (fourierSparsitySign f + 1) / 2 →
      (ParityDecisionTree.complexity h : ℝ) ≤
        10 * √(fourierSparsitySign h : ℝ) * (Nat.clog 2 (fourierSparsitySign h + 1) : ℝ)) :
    (ParityDecisionTree.complexity f : ℝ) ≤
      10 * √(fourierSparsitySign f : ℝ) * (Nat.clog 2 (fourierSparsitySign f + 1) : ℝ) := by
  set s := fourierSparsitySign f
  obtain ⟨Ss, a_mono, hlen, ha_mono⟩ := exists_const_affineSubspace_of_fourierSparsity f
  let V : Submodule Bool (ι → Bool) :=
    { carrier := {v | ∀ S ∈ Ss, parityOn S v = false}
      add_mem' := fun {u v} hu hv S hS => by
        rw [parityOn_add, hu S hS, hv S hS]; rfl
      zero_mem' := fun S _ => by
        change parityOn S (0 : ι → Bool) = false
        simp [parityOn_eq_sum]; rfl
      smul_mem' := fun b v hv S hS => by
        cases b
        · change parityOn S (false • v) = false
          rw [show (false : Bool) = 0 from rfl, zero_smul]
          simp [parityOn_eq_sum]
        · change parityOn S (true • v) = false
          rw [show (true : Bool) = 1 from rfl, one_smul]
          exact hv S hS }
  obtain ⟨k, L, πB, _, hLπ, hLV⟩ := exists_submodule_retract V
  let lift (T : Finset (Fin k)) : Finset ι :=
    Finset.univ.filter fun i : ι => parityOn T (πB (Pi.single i true))
  have hpar_lift : ∀ T x, parityOn (lift T) x = parityOn T (πB x) := fun T x =>
    (parityOn_linearMap πB T x).symm
  let normPt (a' : ι → Bool) : ι → Bool := a' + L (πB a')
  have hLw_eq : ∀ (a' : ι → Bool) (w : Fin k → Bool),
      ∀ S ∈ Ss, parityOn S (a' + L w) = parityOn S a' := by
    intro a' w S hS
    have h0 : parityOn S (L w) = false := hLV w S hS
    rw [parityOn_add, h0, Bool.xor_false]
  have hmono_norm : ∀ u : Fin k → Bool, f (normPt a_mono + L u) = f (normPt a_mono) := by
    intro u
    have h1 : normPt a_mono + L u = a_mono + L (πB a_mono + u) := by
      simp only [normPt, map_add, add_assoc]
    have ha1 := ha_mono (a_mono + L (πB a_mono + u)) (hLw_eq a_mono _)
    have ha2 := ha_mono (a_mono + L (πB a_mono)) (hLw_eq a_mono _)
    rw [h1, ha1]
    exact ha2.symm
  let subTree (a' : ι → Bool) : ParityDecisionTree (Fin k) Bool :=
    (ParityDecisionTree.exists_computes_complexity
      (fun u : Fin k → Bool => f (normPt a' + L u))).choose
  have hsub_computes (a' : ι → Bool) :
      (subTree a').Computes (fun u : Fin k → Bool => f (normPt a' + L u)) :=
    (ParityDecisionTree.exists_computes_complexity _).choose_spec.1
  have hsub_depth_le (a' : ι → Bool) :
      (subTree a').depth ≤
        ParityDecisionTree.complexity (fun u : Fin k → Bool => f (normPt a' + L u)) :=
    (ParityDecisionTree.exists_computes_complexity _).choose_spec.2
  have hsub_bound : ∀ a' : ι → Bool, ((subTree a').depth : ℝ) ≤
      10 * √(((s + 1) / 2 : ℕ) : ℝ) * (Nat.clog 2 ((s + 1) / 2 + 1) : ℝ) := by
    intro a'
    rcases folding_collapse_of_const_coset f (normPt a_mono) (normPt a') L hmono_norm with
      hconst | hsp
    · have hc0 :
          ParityDecisionTree.complexity (fun u : Fin k → Bool => f (normPt a' + L u)) = 0 :=
        Nat.eq_zero_of_le_zero <|
          (ParityDecisionTree.complexity_le_of_computes
            (t := .leaf (f (normPt a'))) (fun u => (hconst u).symm)).trans
            (by simp [ParityDecisionTree.depth])
      have h0 : (subTree a').depth = 0 := by have := hsub_depth_le a'; omega
      rw [h0, Nat.cast_zero]
      exact mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (Nat.cast_nonneg _)
    · have hrec' := hrec k (fun u => f (normPt a' + L u)) hsp
      have hdepth_r : ((subTree a').depth : ℝ) ≤
          (ParityDecisionTree.complexity
            (fun u : Fin k → Bool => f (normPt a' + L u)) : ℝ) := by
        exact_mod_cast hsub_depth_le a'
      have hsqrt_mono : √(fourierSparsitySign (fun u => f (normPt a' + L u)) : ℝ) ≤
          √(((s + 1) / 2 : ℕ) : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hsp)
      have hclog_mono :
          (Nat.clog 2 (fourierSparsitySign (fun u => f (normPt a' + L u)) + 1) : ℝ) ≤
            (Nat.clog 2 ((s + 1) / 2 + 1) : ℝ) := by
        exact_mod_cast Nat.clog_mono_right 2 (Nat.add_le_add_right hsp 1)
      have h1 : 0 ≤ √(fourierSparsitySign (fun u => f (normPt a' + L u)) : ℝ) :=
        Real.sqrt_nonneg _
      have h2 : 0 ≤ (Nat.clog 2 ((s + 1) / 2 + 1) : ℝ) := Nat.cast_nonneg _
      nlinarith
  let B : ℕ :=
    Nat.floor (10 * √(((s + 1) / 2 : ℕ) : ℝ) * (Nat.clog 2 ((s + 1) / 2 + 1) : ℝ))
  have hsub_nat (a' : ι → Bool) : (subTree a').depth ≤ B :=
    Nat.le_floor (hsub_bound a')
  let leafTree (a' : ι → Bool) : ParityDecisionTree ι Bool := (subTree a').mapQueries lift
  let t : ParityDecisionTree ι Bool := ParityDecisionTree.queryList (f 0) leafTree Ss []
  have ht_computes : t.Computes f := by
    intro x
    obtain ⟨a', -, ha'_Ss, heval⟩ :=
      ParityDecisionTree.eval_queryList (f 0) leafTree Ss [] x (by simp)
    rw [heval]
    dsimp [leafTree]
    rw [ParityDecisionTree.eval_mapQueries lift πB hpar_lift]
    have hsub := hsub_computes a' (πB x)
    dsimp only at hsub
    rw [hsub]
    have hdiff_in_V : x + a' ∈ V := by
      intro S hS
      rw [parityOn_add, ha'_Ss S hS]
      cases parityOn S x <;> rfl
    have hrec_eq := hLπ (x + a') hdiff_in_V
    have hx_eq : normPt a' + L (πB x) = x := by
      have hadd : L (πB a') + L (πB x) = L (πB (x + a')) := by
        rw [← map_add, ← map_add, add_comm a' x]
      rw [show normPt a' = a' + L (πB a') from rfl, add_assoc, hadd, hrec_eq]
      ext i
      simp only [Pi.add_apply]
      cases a' i <;> cases x i <;> rfl
    rw [hx_eq]
  have ht_depth : t.depth ≤ Ss.length + B := by
    refine ParityDecisionTree.depth_queryList_le (f 0) leafTree B (fun a' => ?_) Ss []
    simpa [leafTree, ParityDecisionTree.depth_mapQueries] using hsub_nat a'
  have hpdt_le : (ParityDecisionTree.complexity f : ℝ) ≤ (Ss.length : ℝ) + (B : ℝ) := by
    exact_mod_cast (ParityDecisionTree.complexity_le_of_computes ht_computes).trans ht_depth
  have hB_le : (B : ℝ) ≤ 10 * √(((s + 1) / 2 : ℕ) : ℝ) * (Nat.clog 2 ((s + 1) / 2 + 1) : ℝ) :=
    Nat.floor_le (by positivity)
  exact hpdt_le.trans (pdt_folding_arith_le hs2 hlen hB_le)

/-- Strong-induction real-valued PDT upper bound for types in `Type`. -/
private theorem parityDecisionTree_complexity_real_le_type0 (N : ℕ) :
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → Bool),
      fourierSparsitySign f ≤ N →
      (ParityDecisionTree.complexity f : ℝ) ≤
        10 * √(fourierSparsitySign f : ℝ) * (Nat.clog 2 (fourierSparsitySign f + 1) : ℝ) := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
      intro ι _ _ f hsN
      have hs1 : 1 ≤ fourierSparsitySign f := one_le_fourierSparsitySign f
      by_cases hs1_eq : fourierSparsitySign f = 1
      · have h1 := complexity_le_one_of_fourierSparsitySign_eq_one f hs1_eq
        have hr1 : (ParityDecisionTree.complexity f : ℝ) ≤ 1 := by exact_mod_cast h1
        have hclog : Nat.clog 2 2 = 1 := by decide
        have hr : 10 * √(fourierSparsitySign f : ℝ) *
            (Nat.clog 2 (fourierSparsitySign f + 1) : ℝ) = 10 := by
          rw [hs1_eq, Nat.cast_one, Real.sqrt_one, show 1 + 1 = 2 from rfl, hclog, Nat.cast_one]
          norm_num
        linarith
      · have hs2 : 2 ≤ fourierSparsitySign f := by omega
        refine pdt_folding_step f hs2 fun k h hh => ih (fourierSparsitySign h) ?_ h le_rfl
        omega

/-- Real-valued TWXZ13 PDT upper bound in any universe:
`(ParityDecisionTree.complexity f : ℝ) ≤ 10 * √s * Nat.clog 2 (s + 1)`. -/
theorem parityDecisionTree_complexity_real_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) :
    (ParityDecisionTree.complexity f : ℝ) ≤
      10 * √(fourierSparsitySign f : ℝ) * (Nat.clog 2 (fourierSparsitySign f + 1) : ℝ) := by
  set s := fourierSparsitySign f
  have hs1 : 1 ≤ s := one_le_fourierSparsitySign f
  by_cases hs1_eq : s = 1
  · have h1 := complexity_le_one_of_fourierSparsitySign_eq_one f hs1_eq
    have hr1 : (ParityDecisionTree.complexity f : ℝ) ≤ 1 := by exact_mod_cast h1
    have hclog : Nat.clog 2 2 = 1 := by decide
    have hr : 10 * √(s : ℝ) * (Nat.clog 2 (s + 1) : ℝ) = 10 := by
      rw [hs1_eq, Nat.cast_one, Real.sqrt_one, show 1 + 1 = 2 from rfl, hclog, Nat.cast_one]
      norm_num
    linarith
  · refine pdt_folding_step f (by omega) fun k h hh =>
      parityDecisionTree_complexity_real_le_type0 (fourierSparsitySign h) h le_rfl

/-- **Tsang–Wong–Xie–Zhang Parity Decision Tree upper bound** ([TsangWongXieZhang2013]):
every Boolean function `f : (ι → Bool) → Bool` of `±1`-Fourier sparsity `s = fourierSparsitySign f`
has deterministic parity decision tree complexity
`PDT(f) ≤ 20 * Nat.sqrt s * Nat.clog 2 (s + 1)`. -/
theorem parityDecisionTree_complexity_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) :
    ParityDecisionTree.complexity f ≤
      20 * Nat.sqrt (fourierSparsitySign f) * Nat.clog 2 (fourierSparsitySign f + 1) := by
  set s := fourierSparsitySign f
  have hreal := parityDecisionTree_complexity_real_le f
  have hsqrt_le : √(s : ℝ) ≤ 2 * (Nat.sqrt s : ℝ) :=
    sqrt_le_two_mul_natSqrt (one_le_fourierSparsitySign f)
  have hnat_r : (ParityDecisionTree.complexity f : ℝ) ≤
      ((20 * Nat.sqrt s * Nat.clog 2 (s + 1) : ℕ) : ℝ) := by
    have : 0 ≤ (Nat.clog 2 (s + 1) : ℝ) := Nat.cast_nonneg _
    cast_nlinarith
  exact_mod_cast hnat_r

/-- **Tsang–Wong–Xie–Zhang XOR Log-Rank upper bound** ([TsangWongXieZhang2013]):
if `r = (communicationMatrix ℝ fun x y => f (x + y)).rank` is the real communication-matrix rank
of the XOR function `F(x, y) = f (x + y)`, then its deterministic communication complexity
satisfies `D^{cc}(f ∘ XOR) ≤ 60 * Nat.sqrt r * (Nat.clog 2 (r + 1) + 1)`. -/
theorem ecomplexityFun_xor_le_sqrt_rank_log {ι : Type*} [Finite ι]
    (f : (ι → Bool) → Bool) :
    let r := (communicationMatrix ℝ fun x y : ι → Bool => f (x + y)).rank
    Protocol.ecomplexityFun (fun x y : ι → Bool => f (x + y)) ≤
      ((60 * Nat.sqrt r * (Nat.clog 2 (r + 1) + 1) : ℕ) : ℕ∞) := by
  classical
  cases nonempty_fintype ι
  intro r
  have hr_eq : r = fourierSparsity f := rank_communicationMatrix_xor_eq f
  by_cases hr0 : r = 0
  · have hf0 : ∀ x : ι → Bool, f x = false := (fourierSparsity_eq_zero_iff f).mp (hr_eq ▸ hr0)
    have hpdt0 : ParityDecisionTree.complexity f = 0 :=
      Nat.eq_zero_of_le_zero <|
        (ParityDecisionTree.complexity_le_of_computes
          (t := .leaf false) (fun x => (hf0 x).symm)).trans
          (by simp [ParityDecisionTree.depth])
    have hcc := ParityDecisionTree.ecomplexityFun_xor_le_two_mul_pdt f
    rw [hpdt0, mul_zero] at hcc
    simpa [hr0] using hcc
  · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
    set s := fourierSparsitySign f
    have hs_le : s ≤ r + 1 := hr_eq ▸ fourierSparsitySign_le_fourierSparsity_add_one f
    have hreal := parityDecisionTree_complexity_real_le f
    have hsqrt_s : √(s : ℝ) ≤ (3 / 2 : ℝ) * √(r : ℝ) := by
      have hs2r : (s : ℝ) ≤ (9 / 4 : ℝ) * (r : ℝ) := by
        cast_linarith [show s ≤ 2 * r by omega]
      calc √(s : ℝ) ≤ √((9 / 4 : ℝ) * (r : ℝ)) := Real.sqrt_le_sqrt hs2r
        _ = √((3 / 2 : ℝ) ^ 2 * (r : ℝ)) := by ring_nf
        _ = (3 / 2 : ℝ) * √(r : ℝ) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    have hsqrt_r : √(r : ℝ) ≤ 2 * (Nat.sqrt r : ℝ) := sqrt_le_two_mul_natSqrt hr1
    have hclog_le : Nat.clog 2 (s + 1) ≤ Nat.clog 2 (r + 1) + 1 := by
      have hmono : Nat.clog 2 (s + 1) ≤ Nat.clog 2 (2 * (r + 1)) :=
        Nat.clog_mono_right 2 (by omega)
      have htwo : Nat.clog 2 (2 * (r + 1)) ≤ Nat.clog 2 (r + 1) + 1 := by
        rw [Nat.clog_of_two_le (by norm_num) (by omega)]
        have hrem : (2 * (r + 1) + 2 - 1) / 2 = r + 1 := by omega
        rw [hrem]
      exact hmono.trans htwo
    have hclog_r : (Nat.clog 2 (s + 1) : ℝ) ≤ (Nat.clog 2 (r + 1) + 1 : ℕ) := by
      exact_mod_cast hclog_le
    have hclog_nn : 0 ≤ (Nat.clog 2 (s + 1) : ℝ) := Nat.cast_nonneg _
    have hsqrt_nn : 0 ≤ √(s : ℝ) := Real.sqrt_nonneg _
    have hns_nn : 0 ≤ (Nat.sqrt r : ℝ) := Nat.cast_nonneg _
    have hr_nn : 0 ≤ √(r : ℝ) := Real.sqrt_nonneg _
    have hpdt_real : (ParityDecisionTree.complexity f : ℝ) ≤
        ((30 * Nat.sqrt r * (Nat.clog 2 (r + 1) + 1) : ℕ) : ℝ) := by
      have h1 : 10 * √(s : ℝ) * (Nat.clog 2 (s + 1) : ℝ) ≤
          15 * √(r : ℝ) * (Nat.clog 2 (s + 1) : ℝ) := by nlinarith
      have h2 : 15 * √(r : ℝ) * (Nat.clog 2 (s + 1) : ℝ) ≤
          30 * (Nat.sqrt r : ℝ) * (Nat.clog 2 (s + 1) : ℝ) := by nlinarith
      have h3 : 30 * (Nat.sqrt r : ℝ) * (Nat.clog 2 (s + 1) : ℝ) ≤
          30 * (Nat.sqrt r : ℝ) * ((Nat.clog 2 (r + 1) + 1 : ℕ) : ℝ) := by nlinarith
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
      linarith
    have hpdt_nat : ParityDecisionTree.complexity f ≤
        30 * Nat.sqrt r * (Nat.clog 2 (r + 1) + 1) := by
      exact_mod_cast hpdt_real
    refine (ParityDecisionTree.ecomplexityFun_xor_le_two_mul_pdt f).trans ?_
    exact_mod_cast (Nat.mul_le_mul_left 2 hpdt_nat).trans (by ring_nf; omega)

/-- `2 ≤ r` form of the TWXZ13 XOR Log-Rank upper bound in terms of `Nat.clog 2 r`:
`D^{cc}(f ∘ XOR) ≤ 180 * Nat.sqrt r * Nat.clog 2 r` whenever `2 ≤ rank(M_{f ∘ XOR})`. -/
theorem ecomplexityFun_xor_le_sqrt_rank_clog {ι : Type*} [Finite ι]
    (f : (ι → Bool) → Bool)
    (hr2 : 2 ≤ (communicationMatrix ℝ fun x y : ι → Bool => f (x + y)).rank) :
    let r := (communicationMatrix ℝ fun x y : ι → Bool => f (x + y)).rank
    Protocol.ecomplexityFun (fun x y : ι → Bool => f (x + y)) ≤
      ((180 * Nat.sqrt r * Nat.clog 2 r : ℕ) : ℕ∞) := by
  intro r
  have h1 := ecomplexityFun_xor_le_sqrt_rank_log f
  have hclog1 : 1 ≤ Nat.clog 2 r := Nat.clog_pos (by norm_num) (by omega)
  have hclog_le : Nat.clog 2 (r + 1) + 1 ≤ 3 * Nat.clog 2 r := by
    have h2r : Nat.clog 2 (r + 1) ≤ Nat.clog 2 (2 * r) := Nat.clog_mono_right 2 (by omega)
    have hstep : Nat.clog 2 (2 * r) ≤ Nat.clog 2 r + 1 := by
      rw [Nat.clog_of_two_le (by norm_num) (by omega)]
      have hrem : (2 * r + 2 - 1) / 2 = r := by omega
      rw [hrem]
    omega
  have hnat : 60 * Nat.sqrt r * (Nat.clog 2 (r + 1) + 1) ≤ 180 * Nat.sqrt r * Nat.clog 2 r := by
    calc 60 * Nat.sqrt r * (Nat.clog 2 (r + 1) + 1)
        ≤ 60 * Nat.sqrt r * (3 * Nat.clog 2 r) := Nat.mul_le_mul_left _ hclog_le
      _ = 180 * Nat.sqrt r * Nat.clog 2 r := by ring
  change Protocol.ecomplexityFun (fun x y : ι → Bool => f (x + y)) ≤
      ((180 * Nat.sqrt r * Nat.clog 2 r : ℕ) : ℕ∞)
  exact h1.trans (Nat.cast_le.mpr hnat)

end UpperBounds

end Cslib.Communication
