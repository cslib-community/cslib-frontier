/-
Copyright (c) 2026 Josh Liebow-Feeser, Daniel M. Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser, Daniel M. Borkhus
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# ΠΣ and ΣΠΣ lines over `𝔽₂` and their rank

The lines of semantic `ΣΠΣ` polynomial calculus over `𝔽₂` are sums of products of affine forms,
read as functions on the Boolean cube. An affine form over `𝔽₂` is `x ↦ ∑_{v ∈ S} x v + c`
(`AffineForm`); a `ΠΣ` circuit is a product of affine forms (`PiSigma`), and a `ΣΠΣ` circuit a
sum of `ΠΣ` circuits (`SigmaPiSigma`).

Following Definition 3.3 of [AlekseevGryaznovItsyksonPitassiRobereTzameret2026], the rank of a
`ΠΣ` circuit `f = ∏ L_j` is `0` if `f` vanishes on the cube and otherwise the dimension of the span
of the functions `L_j + 1` (`PiSigma.rank`); the rank of a `ΣΠΣ` circuit is the largest rank of its
terms (`SigmaPiSigma.rank`). A nonzero `ΠΣ` circuit is the indicator of the affine subspace
`{L_1 = ⋯ = L_s = 1}`, whose codimension is its rank. The basic fact used in the size lower bound
for the bit pigeonhole principle is that the degree of the multilinear representation is at most
the rank (`PiSigma.eval_mem_lowDegree_rank`, `SigmaPiSigma.eval_mem_lowDegree_rank`): over `𝔽₂`,
`f` equals the product of `L_j` over any `j` whose forms `L_j + 1` form a basis of the span.

## Relation to depth-three terms

`Cslib.Circuits.DepthThree.Term` is also a product of affine forms, so `PiSigma` and `Term` describe
the same gate. `Term` is not reused directly because the proof system works with the function a
line computes on the Boolean cube rather than a formal polynomial:

* on the cube `x ^ 2 = x`, so different formal polynomials can be the same line and the degree
  bounds below are statements about the multilinear representation of the cube function;
* the rank of Definition 3.3 is defined from the individual forms `L_j`, which the formal
  polynomial of their product does not determine;
* a `Term` has its fan-in `d` in its type, with padding by the constant form `1`, whereas a `ΠΣ`
  line is a list of any length.

`Cslib.Logic.PL.SemanticPC.PiSigma.eval_eq_eval_polynomial` (in
`CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.SigmaPiSigmaDepthThree`) states the
relation once: `PiSigma.eval` is the cube evaluation of the polynomial of `PiSigma.toTerm`.

## Main definitions

* `Cslib.Logic.PL.SemanticPC.AffineForm`, `PiSigma`, `SigmaPiSigma` and their evaluations.
* `Cslib.Logic.PL.SemanticPC.PiSigma.rank`, `SigmaPiSigma.rank`: Definition 3.3.

## Main results

* `Cslib.Logic.PL.SemanticPC.PiSigma.eval_mem_lowDegree_rank`: `deg f ≤ rank f` for `ΠΣ`.
* `Cslib.Logic.PL.SemanticPC.SigmaPiSigma.eval_mem_lowDegree_rank`: the same for `ΣΠΣ`.
* `Cslib.Logic.PL.SemanticPC.mul_eval_mem_lowDegree`: annihilating every product term of rank
  greater than `r` brings a `ΣΠΣ` circuit down to degree at most `deg f + r`.

## References

* [Y. Alekseev, S. Gryaznov, D. Itsykson, T. Pitassi, R. Robere, I. Tzameret, *Hard Instances for
  Strong Semantic Proof Systems*][AlekseevGryaznovItsyksonPitassiRobereTzameret2026],
  Definition 3.3 (p. 20).
-/

@[expose] public section

namespace Cslib.Logic.PL.SemanticPC

open Finset Cslib.BitString

variable {V : Type*}

/-- An affine form over `𝔽₂` in the cube variables `V`: `x ↦ ∑_{v ∈ support} x v + const`. -/
structure AffineForm (V : Type*) where
  /-- The variables with coefficient `1`. -/
  support : Finset V
  /-- The constant term. -/
  const : ZMod 2

/-- An affine form evaluated on the cube. -/
def AffineForm.eval (L : AffineForm V) (x : V → Bool) : ZMod 2 :=
  ∑ v ∈ L.support, bitVal (ZMod 2) (x v) + L.const

/-- An affine form has degree at most `1`. -/
theorem AffineForm.eval_mem_lowDegree (L : AffineForm V) :
    L.eval ∈ lowDegree (ZMod 2) V 1 := by
  have h : L.eval = (∑ v ∈ L.support, fun x : V → Bool => bitVal (ZMod 2) (x v)) +
      fun _ => L.const := by
    funext x; simp [AffineForm.eval, Finset.sum_apply]
  rw [h]
  exact Submodule.add_mem _ (sum_mem_lowDegree _ fun v _ => bitVal_mem_lowDegree v)
    (const_mem_lowDegree 1 _)

/-- A `ΠΣ` circuit over `𝔽₂`: a product of affine forms. -/
abbrev PiSigma (V : Type*) := List (AffineForm V)

/-- A `ΣΠΣ` circuit over `𝔽₂`: a sum of `ΠΣ` circuits. -/
abbrev SigmaPiSigma (V : Type*) := List (PiSigma V)

/-- A `ΠΣ` circuit evaluated on the cube. -/
def PiSigma.eval (f : PiSigma V) (x : V → Bool) : ZMod 2 :=
  (f.map fun L => L.eval x).prod

/-- A `ΣΠΣ` circuit evaluated on the cube. -/
def SigmaPiSigma.eval (g : SigmaPiSigma V) (x : V → Bool) : ZMod 2 :=
  (g.map fun f => PiSigma.eval f x).sum

/-- The empty `ΣΠΣ` circuit computes `0`. -/
@[simp] theorem SigmaPiSigma.eval_nil : SigmaPiSigma.eval ([] : SigmaPiSigma V) = 0 := by
  funext x
  simp [SigmaPiSigma.eval]

/-- Adding a term to a `ΣΠΣ` circuit adds the function of the term. -/
@[simp] theorem SigmaPiSigma.eval_cons (f : PiSigma V) (g : SigmaPiSigma V) :
    SigmaPiSigma.eval (f :: g) = f.eval + SigmaPiSigma.eval g := by
  funext x
  simp [SigmaPiSigma.eval]

open Classical in
/-- **Rank of a `ΠΣ` circuit** (Definition 3.3): `0` if it vanishes on the cube, and otherwise the
dimension of the span of the functions `L + 1` over its affine forms `L`. -/
noncomputable def PiSigma.rank (f : PiSigma V) : ℕ :=
  if f.eval = 0 then 0
  else Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {g | ∃ L ∈ f, g = L.eval + 1})

/-- **Rank of a `ΣΠΣ` circuit**: the largest rank of its terms. -/
noncomputable def SigmaPiSigma.rank (g : SigmaPiSigma V) : ℕ :=
  (g.map PiSigma.rank).foldr max 0

/-- In `𝔽₂`, a product is `1` exactly when both factors are. -/
private theorem mul_eq_one_iff : ∀ a b : ZMod 2, a * b = 1 ↔ a = 1 ∧ b = 1 := by
  decide

/-! ### Elements of `𝔽₂`

The two facts about `ZMod 2` shared by the `ΣΠΣ` files. -/

/-- A nonzero element of `𝔽₂` is `1`. -/
theorem eq_one_of_ne_zero : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide

/-- Two elements of `𝔽₂` are equal when they are `1` together. -/
theorem eq_of_eq_one_iff {a b : ZMod 2} (h : a = 1 ↔ b = 1) : a = b := by
  revert a b; decide

/-- A product of a list in `𝔽₂` is `1` exactly when every factor is `1`. -/
private theorem list_prod_eq_one_iff (l : List (ZMod 2)) : l.prod = 1 ↔ ∀ a ∈ l, a = 1 := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.prod_cons, mul_eq_one_iff, ih, List.forall_mem_cons]

/-- A `ΠΣ` circuit is `1` at a point exactly when each of its affine forms is. -/
theorem PiSigma.eval_eq_one_iff_forall (f : PiSigma V) (x : V → Bool) :
    f.eval x = 1 ↔ ∀ L ∈ f, L.eval x = 1 := by
  rw [PiSigma.eval, list_prod_eq_one_iff, List.forall_mem_map]

/-- A product over a finite set in `𝔽₂` of the values `g + 1` is `1` exactly when every `g` is
`0`. -/
private theorem finset_prod_add_one_eq_one_iff {α : Type*} (s : Finset α) (g : α → ZMod 2) :
    ∏ a ∈ s, (g a + 1) = 1 ↔ ∀ a ∈ s, g a = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, mul_eq_one_iff, ih, Finset.forall_mem_insert]
    have key : ∀ b : ZMod 2, b + 1 = 1 ↔ b = 0 := by decide
    rw [key]

/-- Over `𝔽₂`, a `ΠΣ` circuit equals the product of `g + 1` over any finite family `B` of the
functions `L + 1` whose span contains all of them. -/
private theorem eval_eq_prod_of_span {f : PiSigma V} (B : Finset ((V → Bool) → ZMod 2))
    (hB : ∀ g ∈ B, ∃ L ∈ f, g = L.eval + 1)
    (hspan : ∀ L ∈ f, L.eval + 1 ∈ Submodule.span (ZMod 2) (B : Set ((V → Bool) → ZMod 2))) :
    f.eval = ∏ g ∈ B, (g + 1) := by
  funext x
  refine eq_of_eq_one_iff ?_
  rw [PiSigma.eval, list_prod_eq_one_iff, Finset.prod_apply]
  simp only [Pi.add_apply, Pi.one_apply]
  rw [finset_prod_add_one_eq_one_iff]
  -- In `𝔽₂`, `a = 1 ↔ a + 1 = 0`.
  have key : ∀ a : ZMod 2, a = 1 ↔ a + 1 = 0 := by decide
  simp only [List.forall_mem_map]
  constructor
  · intro h g hg
    obtain ⟨L, hL, rfl⟩ := hB g hg
    simpa using (key _).mp (h L hL)
  · intro h L hL
    refine (key _).mpr ?_
    -- Evaluation at `x` is linear and kills `B`, so it kills the span of `B`.
    let ev : ((V → Bool) → ZMod 2) →ₗ[ZMod 2] ZMod 2 := LinearMap.proj x
    have hle : Submodule.span (ZMod 2) (B : Set ((V → Bool) → ZMod 2)) ≤ LinearMap.ker ev :=
      Submodule.span_le.mpr fun g hg => by simpa [ev] using h g hg
    simpa [ev] using hle (hspan L hL)

/-- **Degree at most rank** for `ΠΣ` circuits: the multilinear representation of a `ΠΣ` circuit
has degree at most its rank. -/
theorem PiSigma.eval_mem_lowDegree_rank (f : PiSigma V) :
    f.eval ∈ lowDegree (ZMod 2) V f.rank := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  by_cases h0 : f.eval = 0
  · rw [h0]; exact Submodule.zero_mem _
  set S : Set ((V → Bool) → ZMod 2) := {g | ∃ L ∈ f, g = L.eval + 1} with hS
  have hSfin : S.Finite := by
    have : S = (fun L : AffineForm V => L.eval + 1) '' {L | L ∈ f} := by
      ext g; simp [hS, eq_comm]
    rw [this]; exact (List.finite_toSet f).image _
  obtain ⟨b, hbS, -, hbspan, hbli⟩ :=
    exists_linearIndepOn_id_extension (K := ZMod 2) (linearIndepOn_empty (ZMod 2) id)
      (Set.empty_subset S)
  have hbfin : b.Finite := hSfin.subset hbS
  set B := hbfin.toFinset with hBdef
  have hBcoe : (B : Set _) = b := hbfin.coe_toFinset
  have hspanB : Submodule.span (ZMod 2) (B : Set ((V → Bool) → ZMod 2)) =
      Submodule.span (ZMod 2) S := by
    rw [hBcoe]
    exact le_antisymm (Submodule.span_mono hbS) (Submodule.span_le.mpr hbspan)
  have hmem {g} (hg : g ∈ B) : g ∈ b := by rw [← hBcoe]; exact hg
  have hcard : B.card = f.rank := by
    simp only [PiSigma.rank, h0, ↓reduceIte]
    rw [← hS, ← hspanB]
    exact (finrank_span_finset_eq_card (by rwa [hBcoe])).symm
  have heq : f.eval = ∏ g ∈ B, (g + 1) := by
    refine eval_eq_prod_of_span B (fun g hg => ?_) fun L hL => ?_
    · exact hbS (hmem hg)
    · rw [hspanB]; exact Submodule.subset_span ⟨L, hL, rfl⟩
  rw [heq, ← hcard, ← Nat.mul_one B.card]
  refine prod_mem_lowDegree B fun g hg => ?_
  obtain ⟨L, -, rfl⟩ := hbS (hmem hg)
  -- `L + 1 + 1 = L` in characteristic two.
  have : L.eval + 1 + 1 = L.eval := by
    funext x; simp only [Pi.add_apply, Pi.one_apply, add_assoc]
    rw [show (1 : ZMod 2) + 1 = 0 from rfl, add_zero]
  rw [this]; exact L.eval_mem_lowDegree

/-- **Degree at most rank** for `ΣΠΣ` circuits. -/
theorem SigmaPiSigma.eval_mem_lowDegree_rank (g : SigmaPiSigma V) :
    SigmaPiSigma.eval g ∈ lowDegree (ZMod 2) V (SigmaPiSigma.rank g) := by
  induction g with
  | nil => rw [SigmaPiSigma.eval_nil]; exact Submodule.zero_mem _
  | cons f g ih =>
    have hr : SigmaPiSigma.rank (f :: g) = max f.rank (SigmaPiSigma.rank g) := by
      simp [SigmaPiSigma.rank]
    rw [SigmaPiSigma.eval_cons, hr]
    exact Submodule.add_mem _ (lowDegree_mono (le_max_left _ _) f.eval_mem_lowDegree_rank)
      (lowDegree_mono (le_max_right _ _) ih)

/-- A function that annihilates every product term of rank greater than `r` brings a `ΣΠΣ` circuit
down to degree at most `k + r`. A term of rank at most `r` already has degree at most `r`. -/
theorem mul_eval_mem_lowDegree {k r : ℕ} {f : (V → Bool) → ZMod 2}
    (hf : f ∈ lowDegree (ZMod 2) V k) (g : SigmaPiSigma V)
    (h : ∀ T ∈ g, r < T.rank → T.eval * f = 0) :
    f * SigmaPiSigma.eval g ∈ lowDegree (ZMod 2) V (k + r) := by
  induction g with
  | nil => simp
  | cons T g ih =>
    rw [SigmaPiSigma.eval_cons, mul_add]
    refine Submodule.add_mem _ ?_ (ih fun T' hT' => h T' (List.mem_cons_of_mem _ hT'))
    by_cases hr : r < T.rank
    · rw [mul_comm, h T List.mem_cons_self hr]
      exact Submodule.zero_mem _
    · exact mul_mem_lowDegree hf
        (lowDegree_mono (by omega : T.rank ≤ r) T.eval_mem_lowDegree_rank)

end Cslib.Logic.PL.SemanticPC
