/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.SubspaceExpr.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Threshold ranks of labeled matrices

The threshold rank of [OpenAI2026HamiltonianPermanent, Section 9.1] measures how much of `K^e` a
list of labeled suppliers supplies. A scalar matrix with labeled columns uses one supplier
per label, the span of the columns with that label. A *threshold rank*
(`Cslib.SubspaceExpr.ThresholdRank`) is a real function of labeled matrices with the properties
of [OpenAI2026HamiltonianPermanent, Lemma 9.1] used in the proof of Proposition 9.2: it depends
monotonically on the column span of each label, is invariant under isomorphisms of `K^e` and
unused ambient dimensions, adds on direct sums, has diminishing increments, and gives
unrestricted columns their ordinary rank.

The *quotient formula* (`Cslib.SubspaceExpr.ThresholdRank.rank_fromCols_one`): adjoining
unrestricted columns spanning the first coordinates `K^{e₁}` of `K^{e₁ ⊕ e₂}` gives rank
`|e₁| + r(B mod K^{e₁})`, as in the proof of [OpenAI2026HamiltonianPermanent, Proposition 9.2].

The rank laws are hypotheses. Their realization by suppliers is a separate step of #8623.

## Main definitions

* `Cslib.SubspaceExpr.spanOf`, `Cslib.SubspaceExpr.ThresholdRank`.

## Main results

* `Cslib.SubspaceExpr.ThresholdRank.rank_fromCols_one`.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Lemma 9.1 and the
  proof of Proposition 9.2][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset Matrix Module

namespace Cslib.SubspaceExpr

variable {K J : Type} [Field K]

/-- The span of the columns of `B` with label `j`. -/
@[expose] def spanOf {e σ : Type} (lab : σ → Option J) (B : Matrix e σ K) (j : Option J) :
    Submodule K (e → K) :=
  Submodule.span K {x | ∃ s, lab s = j ∧ x = fun r => B r s}

theorem col_mem_spanOf {e σ : Type} (lab : σ → Option J) (B : Matrix e σ K) (s : σ) :
    (fun r => B r s) ∈ spanOf lab B (lab s) :=
  Submodule.subset_span ⟨s, rfl, rfl⟩

theorem spanOf_le_iff {e σ : Type} (lab : σ → Option J) (B : Matrix e σ K) (j : Option J)
    (W : Submodule K (e → K)) :
    spanOf lab B j ≤ W ↔ ∀ s, lab s = j → (fun r => B r s) ∈ W := by
  rw [spanOf, Submodule.span_le]
  constructor
  · intro h s hs; exact h ⟨s, hs, rfl⟩
  · rintro h _ ⟨s, hs, rfl⟩; exact h s hs

theorem spanOf_fromCols {e σ₁ σ₂ : Type} (lab₁ : σ₁ → Option J) (lab₂ : σ₂ → Option J)
    (B₁ : Matrix e σ₁ K) (B₂ : Matrix e σ₂ K) (j : Option J) :
    spanOf (Sum.elim lab₁ lab₂) (Matrix.fromCols B₁ B₂) j =
      spanOf lab₁ B₁ j ⊔ spanOf lab₂ B₂ j := by
  refine le_antisymm ((spanOf_le_iff _ _ _ _).mpr ?_) (sup_le ((spanOf_le_iff _ _ _ _).mpr ?_)
    ((spanOf_le_iff _ _ _ _).mpr ?_))
  · rintro (s | s) hs
    · simp only [Sum.elim_inl] at hs
      subst hs
      exact Submodule.mem_sup_left (by simpa [Matrix.fromCols] using col_mem_spanOf lab₁ B₁ s)
    · simp only [Sum.elim_inr] at hs
      subst hs
      exact Submodule.mem_sup_right (by simpa [Matrix.fromCols] using col_mem_spanOf lab₂ B₂ s)
  · intro s hs
    subst hs
    simpa [Matrix.fromCols] using
      col_mem_spanOf (Sum.elim lab₁ lab₂) (Matrix.fromCols B₁ B₂) (Sum.inl s)
  · intro s hs
    subst hs
    simpa [Matrix.fromCols] using
      col_mem_spanOf (Sum.elim lab₁ lab₂) (Matrix.fromCols B₁ B₂) (Sum.inr s)

/-- A *threshold rank* on labeled scalar matrices: the properties of the threshold rank of
[OpenAI2026HamiltonianPermanent, Lemma 9.1] used in the proof of Proposition 9.2. `none` is the
unrestricted label. -/
structure ThresholdRank (K J : Type) [Field K] where
  /-- The threshold rank of a labeled matrix in its output space. -/
  rank : ∀ {e σ : Type} [Fintype e] [Fintype σ], (σ → Option J) → Matrix e σ K → ℝ
  /-- Monotone in the column span of each label (merging, permutations, enlargement). -/
  rank_mono : ∀ {e σ σ' : Type} [Fintype e] [Fintype σ] [Fintype σ'] (lab : σ → Option J)
    (B : Matrix e σ K) (lab' : σ' → Option J) (B' : Matrix e σ' K),
    (∀ j, spanOf lab B j ≤ spanOf lab' B' j) → rank lab B ≤ rank lab' B'
  /-- Invariant under relabeling the coordinates of the output space. -/
  rank_reindex : ∀ {e e' σ : Type} [Fintype e] [Fintype e'] [Fintype σ] (ρ : e' ≃ e)
    (lab : σ → Option J) (B : Matrix e σ K), rank lab (B.submatrix ρ id) = rank lab B
  /-- Invariant under isomorphisms of the output space. -/
  rank_mul : ∀ {e σ : Type} [Fintype e] [DecidableEq e] [Fintype σ] (G G' : Matrix e e K),
    G' * G = 1 → ∀ (lab : σ → Option J) (B : Matrix e σ K), rank lab (G * B) = rank lab B
  /-- Adds on direct sums. -/
  rank_fromBlocks : ∀ {e₁ e₂ σ₁ σ₂ : Type} [Fintype e₁] [Fintype e₂] [Fintype σ₁] [Fintype σ₂]
    (lab₁ : σ₁ → Option J) (lab₂ : σ₂ → Option J) (B₁ : Matrix e₁ σ₁ K) (B₂ : Matrix e₂ σ₂ K),
    rank (Sum.elim lab₁ lab₂) (Matrix.fromBlocks B₁ 0 0 B₂) = rank lab₁ B₁ + rank lab₂ B₂
  /-- Adds on finite direct sums. -/
  rank_blockDiagonal : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {e σ : ι → Type}
    [∀ i, Fintype (e i)] [∀ i, Fintype (σ i)] (lab : ∀ i, σ i → Option J)
    (B : ∀ i, Matrix (e i) (σ i) K),
    rank (fun x : Σ i, σ i => lab x.1 x.2) (Matrix.blockDiagonal' B) = ∑ i, rank (lab i) (B i)
  /-- Unused ambient dimensions do not change the rank. -/
  rank_fromRows_zero : ∀ {e e' σ : Type} [Fintype e] [Fintype e'] [Fintype σ]
    (lab : σ → Option J) (B : Matrix e σ K),
    rank lab (Matrix.fromRows B (0 : Matrix e' σ K)) = rank lab B
  /-- Unrestricted columns have their ordinary rank. -/
  rank_none : ∀ {e σ : Type} [Fintype e] [Fintype σ] (lab : σ → Option J) (B : Matrix e σ K),
    (∀ s, lab s = none) → rank lab B = finrank K (spanOf lab B none)
  /-- Columns within the span of the unrestricted ones add nothing. -/
  rank_le_none : ∀ {e σ : Type} [Fintype e] [Fintype σ] (lab : σ → Option J) (B : Matrix e σ K),
    (∀ s, (fun r => B r s) ∈ spanOf lab B none) → rank lab B ≤ finrank K (spanOf lab B none)
  /-- **Diminishing increments**: adjoining columns gains less to a larger list. -/
  rank_submod : ∀ {e σ σ' τ : Type} [Fintype e] [Fintype σ] [Fintype σ'] [Fintype τ]
    (lab : σ → Option J) (B : Matrix e σ K) (lab' : σ' → Option J) (B' : Matrix e σ' K)
    (labC : τ → Option J) (C : Matrix e τ K), (∀ j, spanOf lab B j ≤ spanOf lab' B' j) →
    rank (Sum.elim lab' labC) (Matrix.fromCols B' C) - rank lab' B' ≤
      rank (Sum.elim lab labC) (Matrix.fromCols B C) - rank lab B

namespace ThresholdRank

variable (R : ThresholdRank K J)

theorem rank_eq_of_span {e σ σ' : Type} [Fintype e] [Fintype σ] [Fintype σ'] (lab : σ → Option J)
    (B : Matrix e σ K) (lab' : σ' → Option J) (B' : Matrix e σ' K)
    (h : ∀ j, spanOf lab B j = spanOf lab' B' j) : R.rank lab B = R.rank lab' B' :=
  le_antisymm (R.rank_mono _ _ _ _ fun j => (h j).le) (R.rank_mono _ _ _ _ fun j => (h j).ge)

/-- **Columns in the span of the unrestricted ones add nothing**, whatever their labels. -/
theorem rank_fromCols_of_mem_none {n σ τ : Type} [Fintype n] [Fintype σ] [Fintype τ]
    (labX : σ → Option J) (X : Matrix n σ K) (labD : τ → Option J) (D : Matrix n τ K)
    (hD : ∀ u, (fun r => D r u) ∈ spanOf labX X none) :
    R.rank (Sum.elim labX labD) (Matrix.fromCols X D) = R.rank labX X := by
  classical
  set Xn : Matrix n {k // (labX k).isNone} K := X.submatrix id Subtype.val
  set labN : {k // (labX k).isNone} → Option J := fun _ => none
  have hspanN : spanOf labN Xn none = spanOf labX X none := by
    refine le_antisymm ((spanOf_le_iff _ _ _ _).mpr fun k _ => ?_)
      ((spanOf_le_iff _ _ _ _).mpr fun k hk => ?_)
    · have := col_mem_spanOf labX X k.val
      rwa [Option.isNone_iff_eq_none.mp k.property] at this
    · exact col_mem_spanOf labN Xn ⟨k, Option.isNone_iff_eq_none.mpr hk⟩
  have hle : ∀ j, spanOf labN Xn j ≤ spanOf labX X j := by
    intro j
    rcases j with _ | j
    · exact hspanN.le
    · exact (spanOf_le_iff _ _ _ _).mpr fun k hk => absurd hk (by simp [labN])
  refine le_antisymm ?_ (R.rank_mono _ _ _ _ fun j => by
    rw [spanOf_fromCols]; exact le_sup_left)
  have h1 := R.rank_submod labN Xn labX X labD D hle
  have hall : spanOf (Sum.elim labN labD) (Matrix.fromCols Xn D) none = spanOf labN Xn none := by
    rw [spanOf_fromCols]
    refine le_antisymm (sup_le le_rfl ((spanOf_le_iff _ _ _ _).mpr fun u _ => ?_)) le_sup_left
    rw [hspanN]; exact hD u
  have h2 : R.rank (Sum.elim labN labD) (Matrix.fromCols Xn D) ≤ R.rank labN Xn := by
    calc R.rank (Sum.elim labN labD) (Matrix.fromCols Xn D)
        ≤ finrank K (spanOf (Sum.elim labN labD) (Matrix.fromCols Xn D) none) := by
          refine R.rank_le_none _ _ fun x => ?_
          rw [hall]
          rcases x with k | u
          · simpa [Matrix.fromCols] using col_mem_spanOf labN Xn k
          · rw [hspanN]; simpa [Matrix.fromCols] using hD u
      _ = R.rank labN Xn := by rw [hall, R.rank_none _ _ fun _ => rfl]
  linarith

private theorem finrank_spanOf_one {e : Type} [Fintype e] [DecidableEq e] :
    finrank K (spanOf (fun _ : e => (none : Option J)) (1 : Matrix e e K) none) =
      Fintype.card e := by
  have : spanOf (fun _ : e => (none : Option J)) (1 : Matrix e e K) none = ⊤ := by
    refine eq_top_iff.mpr fun x _ => ?_
    have hx : x = ∑ i, x i • fun r => (1 : Matrix e e K) r i := by
      funext r; simp [Matrix.one_apply, Finset.sum_apply]
    rw [hx]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (col_mem_spanOf _ _ i)
  rw [this, finrank_top, Module.finrank_fintype_fun_eq_card]

/-- **The quotient formula** [OpenAI2026HamiltonianPermanent, proof of Proposition 9.2]: adjoining
unrestricted columns spanning the first coordinates `K^{e₁}` gives rank `|e₁| + r(B mod K^{e₁})`. -/
theorem rank_fromCols_one {e₁ e₂ σ : Type} [Fintype e₁] [DecidableEq e₁] [Fintype e₂] [Fintype σ]
    (lab : σ → Option J) (B : Matrix (e₁ ⊕ e₂) σ K) :
    R.rank (Sum.elim lab fun _ => none)
        (Matrix.fromCols B (Matrix.fromRows (1 : Matrix e₁ e₁ K) 0)) =
      Fintype.card e₁ + R.rank lab (B.submatrix Sum.inr id) := by
  set C : Matrix (e₁ ⊕ e₂) e₁ K := Matrix.fromRows 1 0
  set B' : Matrix (e₁ ⊕ e₂) σ K := Matrix.fromRows 0 (B.submatrix Sum.inr id)
  -- Copies of `C`, one for each column of `B`, with its label.
  set Cc : Matrix (e₁ ⊕ e₂) (σ × e₁) K := fun r p => C r p.2
  set labc : σ × e₁ → Option J := fun p => lab p.1
  have hCc : ∀ u, (fun r => Cc r u) ∈ spanOf (fun _ : e₁ => (none : Option J)) C none := fun u =>
    col_mem_spanOf (fun _ : e₁ => (none : Option J)) C u.2
  have red (X : Matrix (e₁ ⊕ e₂) σ K) :=
    R.rank_fromCols_of_mem_none (Sum.elim lab fun _ => none) (Matrix.fromCols X C)
      labc Cc (fun u => by rw [spanOf_fromCols]; exact Submodule.mem_sup_right (hCc u))
  have h1 := red B
  have h2 := red B'
  -- The top part of each column of `B` lies in the span of its copies of `C`.
  have htop : ∀ s, (fun r => B r s) - (fun r => B' r s) ∈ spanOf labc Cc (lab s) := by
    intro s
    have : (fun r => B r s) - (fun r => B' r s) = ∑ i, B (Sum.inl i) s • fun r => Cc r (s, i) := by
      funext r
      rcases r with r | r
      · simp [B', Cc, C, Matrix.fromRows_apply_inl, Matrix.one_apply, Finset.sum_apply]
      · simp [B', Cc, C, Matrix.fromRows_apply_inr, Finset.sum_apply]
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (col_mem_spanOf labc Cc (s, i))
  have hspan : ∀ j, spanOf (Sum.elim (Sum.elim lab fun _ => none) labc)
      (Matrix.fromCols (Matrix.fromCols B C) Cc) j =
      spanOf (Sum.elim (Sum.elim lab fun _ => none) labc)
        (Matrix.fromCols (Matrix.fromCols B' C) Cc) j := by
    intro j
    simp only [spanOf_fromCols]
    have hBB' : ∀ X Y : Matrix (e₁ ⊕ e₂) σ K,
        (∀ s, (fun r => X r s) - (fun r => Y r s) ∈ spanOf labc Cc (lab s)) →
        spanOf lab X j ≤ spanOf lab Y j ⊔ spanOf (fun _ : e₁ => (none : Option J)) C j ⊔
          spanOf labc Cc j := by
      intro X Y hXY
      refine (spanOf_le_iff _ _ _ _).mpr fun s hs => ?_
      subst hs
      have h1 : (fun r => Y r s) ∈
          spanOf lab Y (lab s) ⊔ spanOf (fun _ : e₁ => (none : Option J)) C (lab s) ⊔
            spanOf labc Cc (lab s) :=
        Submodule.mem_sup_left (Submodule.mem_sup_left (col_mem_spanOf lab Y s))
      have h2 : (fun r => X r s) - (fun r => Y r s) ∈
          spanOf lab Y (lab s) ⊔ spanOf (fun _ : e₁ => (none : Option J)) C (lab s) ⊔
            spanOf labc Cc (lab s) :=
        Submodule.mem_sup_right (hXY s)
      simpa using Submodule.add_mem _ h1 h2
    refine le_antisymm (sup_le (sup_le (hBB' B B' htop) (le_sup_right.trans le_sup_left))
      le_sup_right) (sup_le (sup_le (hBB' B' B fun s => ?_) (le_sup_right.trans le_sup_left))
      le_sup_right)
    have := Submodule.neg_mem _ (htop s)
    simpa using this
  have h3 := R.rank_eq_of_span _ _ _ _ hspan
  -- `[B' | C]` is block diagonal.
  have hblock : R.rank (Sum.elim lab fun _ => none) (Matrix.fromCols B' C) =
      R.rank (Sum.elim (fun _ : e₁ => (none : Option J)) lab)
        (Matrix.fromBlocks (1 : Matrix e₁ e₁ K) 0 0 (B.submatrix Sum.inr id)) := by
    refine R.rank_eq_of_span _ _ _ _ fun j => ?_
    have : Matrix.fromBlocks (1 : Matrix e₁ e₁ K) 0 0 (B.submatrix Sum.inr id) =
        Matrix.fromCols C B' := by
      ext r c
      rcases r with r | r <;> rcases c with c | c <;> simp [C, B', Matrix.fromRows_apply_inl,
        Matrix.fromRows_apply_inr, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr]
    rw [this, spanOf_fromCols, spanOf_fromCols, sup_comm]
  rw [← h1, h3, h2, hblock, R.rank_fromBlocks, R.rank_none _ _ fun _ => rfl, finrank_spanOf_one]

end ThresholdRank

end Cslib.SubspaceExpr
