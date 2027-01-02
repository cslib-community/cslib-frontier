/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.Groebner.Leading

/-!
# Lexicographic division of sparse rational polynomials

This original library algorithm tries divisors in list order. It cancels the leading
term with the first applicable multiple or moves that term to the remainder.
The zero polynomial ranks strictly below nonzero constants in the termination order.

## Main results

* `remainder_spec` proves normality and gives a degree-bounded representation of
  the difference, even when the divisors do not form a Gröbner basis.
* `hasZeroRem_of_remainder_eq_zero` supplies the representation used by the
  Buchberger criterion.
-/

public section

namespace Cslib.Algorithms.Lean.Groebner

open MonomialOrder Cslib.RingTheory.BuchbergerGroebner

variable {n : ℕ}

private abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℚ

/-- Subtract a monomial multiple without combining equal powers. -/
def subtractMultiple (ts : List (Term n)) (a : Exponent n) (c : ℚ)
    (g : List (Term n)) : List (Term n) :=
  g.map (fun u => ⟨a + u.powers, -(c * u.coeff)⟩) ++ ts

/-- Sparse subtraction represents subtraction of the corresponding multiple. -/
theorem denote_subtractMultiple (ts : List (Term n)) (a : Exponent n) (c : ℚ)
    (g : List (Term n)) :
    denote (subtractMultiple ts a c g) =
      denote ts - MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm a) c * denote g := by
  induction g with
  | nil => simp [subtractMultiple]
  | cons t g ih =>
    have he : Finsupp.equivFunOnFinite.symm (a + t.powers) =
        Finsupp.equivFunOnFinite.symm a + Finsupp.equivFunOnFinite.symm t.powers := by
      ext
      rfl
    rw [show subtractMultiple ts a c (t :: g) =
      ⟨a + t.powers, -(c * t.coeff)⟩ :: subtractMultiple ts a c g from rfl,
      denote_cons, ih, denote_cons, mul_add, MvPolynomial.monomial_mul_monomial, he, map_neg]
    abel

private def cancel? (ts : List (Term n)) (t : Term n) (g : List (Term n)) :
    Option (List (Term n)) := do
  let u ← leading? g
  if ∀ i, u.powers i ≤ t.powers i then
    some (subtractMultiple ts (t.powers - u.powers) (t.coeff / u.coeff) g)
  else none

private theorem head_eq {ts : List (Term n)} {t : Term n} (ht : leading? ts = some t) :
    denote ts ≠ 0 ∧ t = ⟨lex.degree (denote ts), lex.leadingCoeff (denote ts)⟩ := by
  rw [leading?_eq] at ht
  split at ht
  · contradiction
  · exact ⟨by assumption, (Option.some.inj ht).symm⟩

private theorem cancel_spec {gs : List (List (Term n))} {ts us : List (Term n)} {t : Term n}
    (ht : leading? ts = some t) (hc : gs.findSome? (cancel? ts t) = some us) :
    ∃ g ∈ (gs.map denote).toFinset, ∃ q : Poly n,
      denote us = denote ts - q * g ∧ lex.leadingTerm (q * g) = lex.leadingTerm (denote ts) := by
  obtain ⟨g, hg, h⟩ := List.exists_of_findSome?_eq_some hc
  obtain ⟨_, rfl⟩ := head_eq ht
  unfold cancel? at h
  rw [leading?_eq] at h
  split at h
  · contradiction
  next hn =>
    simp only [Option.bind_eq_bind, Option.bind] at h
    split at h
    · next hd =>
        cases Option.some.inj h
        have he : Finsupp.equivFunOnFinite.symm
            (⇑(lex.degree (denote ts)) - ⇑(lex.degree (denote g))) =
            lex.degree (denote ts) - lex.degree (denote g) := by
          ext
          rfl
        refine ⟨denote g, List.mem_toFinset.mpr (List.mem_map_of_mem hg), _,
          denote_subtractMultiple .., ?_⟩
        rw [lex.leadingTerm_mul, lex.leadingTerm_monomial, leadingTerm, leadingTerm,
          MvPolynomial.monomial_mul_monomial, he, tsub_add_cancel_of_le (show
            lex.degree (denote g) ≤ lex.degree (denote ts) from hd),
          div_mul_cancel₀ _ (lex.leadingCoeff_eq_zero_iff.not.mpr hn)]
    · contradiction

private theorem drop_lt {f p : Poly n} (hf : f ≠ 0)
    (hp : lex.leadingTerm p = lex.leadingTerm f) :
    lex.withBotDegree (f - p) ≺'[lex] lex.withBotDegree f := by
  rw [lex.withBotDegree_lt_withBotDegree_iff]
  by_cases hz : f - p = 0
  · exact .inr ⟨hz, hf⟩
  obtain ⟨hc, hd⟩ := lex.leadingTerm_eq_leadingTerm_iff.mp hp
  left
  refine lt_of_le_of_ne (lex.degree_sub_le.trans (sup_le le_rfl (le_of_eq (congrArg _ hd)))) ?_
  intro he
  apply hz
  rw [← lex.leadingCoeff_eq_zero_iff, leadingCoeff, lex.toSyn.injective he,
    AddMonoidAlgebra.coeff_sub, sub_apply, sub_eq_zero]
  rw [leadingCoeff, leadingCoeff, hd] at hc
  exact hc.symm

private def Spec (G : Finset (Poly n)) (f r : Poly n) : Prop :=
  IsNormalRem lex G r ∧ ∃ q : Poly n → Poly n,
    f = (∑ g ∈ G, q g * g) + r ∧ ∀ g ∈ G, lex.degree (q g * g) ≼[lex] lex.degree f

private theorem keep_multiple {G : Finset (Poly n)} {f g q r : Poly n}
    (hg : g ∈ G) (hp : lex.leadingTerm (q * g) = lex.leadingTerm f)
    (hr : Spec G (f - q * g) r) : Spec G f r := by
  obtain ⟨hn, a, ha, hb⟩ := hr
  have hd := (lex.leadingTerm_eq_leadingTerm_iff.mp hp).2
  have hle : lex.degree (f - q * g) ≼[lex] lex.degree f :=
    lex.degree_sub_le.trans (sup_le le_rfl (le_of_eq (congrArg _ hd)))
  refine ⟨hn, fun b => a b + if b = g then q else 0, ?_, ?_⟩
  · simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', hg,
      ↓reduceIte]
    rw [sub_eq_iff_eq_add.mp ha]
    ac_rfl
  · intro b h
    rw [add_mul]
    refine lex.degree_add_le.trans (sup_le ((hb b h).trans hle) ?_)
    split
    · subst b
      exact le_of_eq (congrArg _ hd)
    · rw [zero_mul, lex.degree_zero, map_zero]
      exact lex.zero_le _

private theorem keep_term {gs : List (List (Term n))} {ts : List (Term n)} {t : Term n}
    {r : Poly n} (ht : leading? ts = some t) (hc : gs.findSome? (cancel? ts t) = none)
    (hr : Spec (gs.map denote).toFinset (denote ts - lex.leadingTerm (denote ts)) r) :
    Spec (gs.map denote).toFinset (denote ts) (lex.leadingTerm (denote ts) + r) := by
  obtain ⟨hf, rfl⟩ := head_eq ht
  obtain ⟨hn, a, ha, hb⟩ := hr
  refine ⟨?_, a, ?_, fun b h => (hb b h).trans (lex.degree_sub_leadingTerm_le _)⟩
  · intro d hd b h hne hle
    rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with hm | hm
    · rw [lex.support_leadingTerm' hf, Finset.mem_singleton] at hm
      subst d
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
      have he := List.findSome?_eq_none_iff.mp hc g hg
      have hdiv : ∀ i, lex.degree (denote g) i ≤ lex.degree (denote ts) i := hle
      simp [cancel?, leading?_eq, hne, hdiv] at he
    · exact hn d hm b h hne hle
  · exact (sub_eq_iff_eq_add.mp ha).trans (by ac_rfl)

private def peel (t : Term n) (ts : List (Term n)) : List (Term n) :=
  ⟨t.powers, -t.coeff⟩ :: ts

private theorem peel_eq {ts : List (Term n)} {t : Term n} (ht : leading? ts = some t) :
    denote (peel t ts) = denote ts - lex.leadingTerm (denote ts) ∧
    MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm t.powers) t.coeff =
      lex.leadingTerm (denote ts) := by
  obtain ⟨_, rfl⟩ := head_eq ht
  constructor
  · rw [peel, denote_cons, map_neg, sub_eq_add_neg, add_comm]
    simp [leadingTerm]
  · simp [leadingTerm]

private noncomputable local instance : WellFoundedRelation (WithBot (lex (σ := Fin n)).syn) :=
  WellFoundedLT.toWellFoundedRelation

private def divideAux (gs : List (List (Term n))) (ts : List (Term n)) :
    {rs : List (Term n) // Spec (gs.map denote).toFinset (denote ts) (denote rs)} :=
  match ht : leading? ts with
  | none => ⟨[], by
      have hz : denote ts = 0 := by
        rw [leading?_eq] at ht
        split at ht
        · assumption
        · contradiction
      refine ⟨by simp [IsNormalRem], fun _ => 0, by simp [hz], ?_⟩
      intro g _
      rw [zero_mul, hz]⟩
  | some t =>
    match hc : gs.findSome? (cancel? ts t) with
    | some us =>
      let recResult := divideAux gs us
      ⟨recResult.val, by
        obtain ⟨g, hg, q, he, hp⟩ := cancel_spec ht hc
        exact keep_multiple hg hp (he ▸ recResult.property : Spec _ (denote ts - q * g) _)⟩
    | none =>
      let recResult := divideAux gs (peel t ts)
      ⟨t :: recResult.val, by
        rw [denote_cons, (peel_eq ht).2]
        apply keep_term ht hc
        rw [← (peel_eq ht).1]
        exact recResult.property⟩
termination_by lex.toWithBotSyn (lex.withBotDegree (denote ts))
decreasing_by
  · obtain ⟨g, _, q, he, hp⟩ := cancel_spec ht hc
    rw [he]
    exact drop_lt (head_eq ht).1 hp
  · rw [(peel_eq ht).1]
    exact drop_lt (head_eq ht).1 (lex.leadingTerm_leadingTerm _)

/-- Divide in list order, skipping zero divisors, and return the lexicographic remainder. -/
def remainder (gs : List (List (Term n))) (ts : List (Term n)) : List (Term n) :=
  (divideAux gs ts).val

/-- The output is reduced and subtracting it leaves a sum of divisor multiples
whose individual degrees are bounded by the dividend's degree. -/
theorem remainder_spec (gs : List (List (Term n))) (ts : List (Term n)) :
    IsNormalRem lex (gs.map denote).toFinset (denote (remainder gs ts)) ∧
    ∃ q : MvPolynomial (Fin n) ℚ → MvPolynomial (Fin n) ℚ,
      denote ts = (∑ g ∈ (gs.map denote).toFinset, q g * g) + denote (remainder gs ts) ∧
      ∀ g ∈ (gs.map denote).toFinset, lex.degree (q g * g) ≼[lex] lex.degree (denote ts) :=
  (divideAux gs ts).property

/-- A computed zero remainder certifies the bounded representation for Buchberger's test. -/
theorem hasZeroRem_of_remainder_eq_zero {gs : List (List (Term n))} {ts : List (Term n)}
    (h : denote (remainder gs ts) = 0) :
    HasZeroRem lex (gs.map denote).toFinset (denote ts) := by
  obtain ⟨q, he, hd⟩ := (remainder_spec gs ts).2
  rw [h, add_zero] at he
  exact ⟨q, he, fun g hg _ => hd g hg⟩

/-- On a Gröbner basis, the computed remainder is the canonical normal form. -/
theorem denote_remainder_eq_normalForm (gs : List (List (Term n))) (ts : List (Term n))
    {I : Ideal (MvPolynomial (Fin n) ℚ)}
    (hG : IsGroebnerBasis lex I (gs.map denote).toFinset) :
    denote (remainder gs ts) = groebnerNormalForm lex hG (denote ts) := by
  obtain ⟨hn, q, he, _⟩ := remainder_spec gs ts
  refine (groebnerNormalForm_eq_of_spec lex hG ?_ hn).symm
  rw [sub_eq_of_eq_add he]
  exact I.sum_mem fun g hg => I.mul_mem_left (q g) (hG.left hg)

end Cslib.Algorithms.Lean.Groebner
