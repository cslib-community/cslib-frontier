/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.Groebner.Division

/-!
# Executable Buchberger criterion over the rationals

This original library algorithm searches ordered pairs in list order. It stops at
the first nonzero S-polynomial remainder, which can be adjoined to the generators
without changing their ideal. The basis characterization assumes nonzero generators
as required by the library definition of a Gröbner basis.
-/

public section

namespace Cslib.Algorithms.Lean.Groebner

open MonomialOrder Cslib.RingTheory.BuchbergerGroebner

variable {n : ℕ}

/-- Cross-multiply the leading coefficients and shift both leading powers to their join. -/
def sPoly (f g : List (Term n)) : List (Term n) :=
  match leading? f, leading? g with
  | some a, some b =>
    subtractMultiple (subtractMultiple [] (b.powers - a.powers) (-b.coeff) f)
      (a.powers - b.powers) a.coeff g
  | _, _ => []

private theorem shift_eq (a b : Fin n →₀ ℕ) :
    Finsupp.equivFunOnFinite.symm ((a : Exponent n) - (b : Exponent n)) = a - b := by
  ext
  rfl

/-- The sparse operation computes Mathlib's S-polynomial, including zero inputs. -/
theorem denote_sPoly (f g : List (Term n)) :
    denote (sPoly f g) = lex.sPolynomial (denote f) (denote g) := by
  unfold sPoly
  rw [leading?_eq, leading?_eq]
  by_cases hf : denote f = 0
  · simp [hf]
  by_cases hg : denote g = 0
  · simp [hf, hg]
  simp only [hf, hg, ↓reduceIte, denote_subtractMultiple, denote_nil, shift_eq, map_neg,
    neg_mul, zero_sub, neg_neg, MonomialOrder.sPolynomial]

private theorem mem_generators {gs : List (List (Term n))} {f : List (Term n)} (hf : f ∈ gs) :
    denote f ∈ (gs.map denote).toFinset :=
  List.mem_toFinset.mpr (List.mem_map_of_mem hf)

/-- Search for a nonzero normal remainder of a pair of generators. -/
def obstruction? (gs : List (List (Term n))) : Option (List (Term n)) :=
  gs.findSome? fun f => gs.findSome? fun g =>
    let r := remainder gs (sPoly f g)
    if (leading? r).isSome then some r else none

/-- A successful search supplies a nonzero reduced element of the original ideal. -/
theorem obstruction?_eq_some {gs : List (List (Term n))} {r : List (Term n)}
    (h : obstruction? gs = some r) :
    denote r ≠ 0 ∧ IsNormalRem lex (gs.map denote).toFinset (denote r) ∧
      denote r ∈ Ideal.span (↑(gs.map denote).toFinset : Set (MvPolynomial (Fin n) ℚ)) := by
  obtain ⟨f, hf, h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨g, hg, h⟩ := List.exists_of_findSome?_eq_some h
  dsimp only at h
  split at h
  · next hn =>
    cases Option.some.inj h
    obtain ⟨hr, q, he, _⟩ := remainder_spec gs (sPoly f g)
    refine ⟨?_, hr, ?_⟩
    · intro hz
      simp [leading?_eq, hz] at hn
    · rw [← sub_eq_of_eq_add' he, denote_sPoly]
      exact (Ideal.span _).sub_mem
        (sPolynomial_mem_span lex (mem_generators hf) (mem_generators hg))
        ((Ideal.span _).sum_mem fun a ha => (Ideal.span _).mul_mem_left _ (Ideal.subset_span ha))
  · contradiction

/-- For nonzero generators, the search returns nothing exactly on Gröbner bases
of the generated ideal. -/
theorem obstruction?_eq_none_iff (gs : List (List (Term n)))
    (h0 : ∀ g ∈ (gs.map denote).toFinset, g ≠ 0) :
    obstruction? gs = none ↔
      IsGroebnerBasis lex (Ideal.span (↑(gs.map denote).toFinset : Set (MvPolynomial (Fin n) ℚ)))
        (gs.map denote).toFinset := by
  simp only [obstruction?, List.findSome?_eq_none_iff]
  constructor
  · intro h
    apply (buchberger_sPoly_criterion_iff lex h0).mpr
    intro a ha b hb
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hb)
    rw [← denote_sPoly]
    apply hasZeroRem_of_remainder_eq_zero
    by_contra hn
    simpa [leading?_eq, hn] using h f hf g hg
  · intro hG f hf g hg
    have hz : denote (remainder gs (sPoly f g)) = 0 := by
      rw [denote_remainder_eq_normalForm gs _ hG, denote_sPoly]
      exact (mem_ideal_iff_groebnerNormalForm_eq_zero lex hG _).mp
        (sPolynomial_mem_span lex (mem_generators hf) (mem_generators hg))
    simp [leading?_eq, hz]

end Cslib.Algorithms.Lean.Groebner
