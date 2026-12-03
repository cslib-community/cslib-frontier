/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable

/-!
# Counting the parse choices in a coefficient

Each ordered derivation in the parse table chooses an input variable at a leaf, or a
degree split and two ordered child slots at an internal node. It contributes a single
input monomial and a single parameter monomial. Distinct derivations with the same
exponents contribute separately to the integer coefficient.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 16, Lemma 16.2][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset MvPolynomial
namespace Cslib.Circuits.Arithmetic.ParseTable

/-- A finite family of parse choices with the input and parameter exponents of each choice. -/
structure Derivations (m s n : ℕ) where
  /-- An ordered derivation. -/
  Choice : Type
  [fintype : Fintype Choice]
  /-- Node records in preorder, including their gate slots and degree splits. -/
  preorder : Choice → List (Param m s n)

attribute [instance] Derivations.fintype

open Derivations

variable {m s n : ℕ}

/-- The histogram of input variables in a stream of parse-table records. -/
@[expose] noncomputable def inputHistogram (xs : List (Param m s n)) : Fin m →₀ ℕ :=
  (xs.map fun r => Sum.elim (fun a => Finsupp.single a.2 1) (fun _ => 0) r).sum

/-- The histogram of parameter records, including repeated occurrences. -/
@[expose] noncomputable def paramHistogram (xs : List (Param m s n)) : Param m s n →₀ ℕ :=
  (xs.map fun r => Finsupp.single r 1).sum

/-- Input exponents contributed by an ordered derivation. -/
noncomputable abbrev Derivations.inputs (D : Derivations m s n) (t : D.Choice) : Fin m →₀ ℕ :=
  inputHistogram (D.preorder t)

/-- Parameter exponents contributed by an ordered derivation. -/
noncomputable abbrev Derivations.params (D : Derivations m s n) (t : D.Choice) :
    Param m s n →₀ ℕ :=
  paramHistogram (D.preorder t)

/-- At degree one a derivation chooses a single input variable. -/
@[expose] noncomputable def Derivations.leaves (g : Fin (s + 1)) : Derivations m s n where
  Choice := Fin m
  preorder i := [.inl (g, i)]

/-- Combine two ordered choices and record the split and its two child slots. -/
@[expose] noncomputable def Derivations.branches (d : ℕ) (g : Fin (s + 1))
    (L R : Fin (d + 1) → Fin (s + 1) → Derivations m s n) : Derivations m s n where
  Choice := (e : Fin (d + 1)) × (a : Fin (s + 1)) × (b : Fin (s + 1)) ×
    ((L e a).Choice × (R e b).Choice)
  preorder := fun ⟨e, a, b, l, r⟩ =>
    .inr (g, deg n (d + 2), deg n (e + 1), a, b) :: (L e a).preorder l ++ (R e b).preorder r

/-- The actual ordered choices for the recursion at degree `d` and gate slot `g`.
At degree zero there are no choices. -/
@[expose] noncomputable def derivations (m s n : ℕ) : ℕ → Fin (s + 1) → Derivations m s n
  | 0, _ => { Choice := Empty, preorder := Empty.elim }
  | 1, g => leaves g
  | d + 2, g => branches d g (fun e => derivations m s n (e + 1))
      (fun e => derivations m s n (d + 1 - e))
  decreasing_by all_goals have := e.isLt; omega

/-- A degree-`d` derivation has exactly `2d - 1` records, one for each node. -/
theorem length_preorder (d : ℕ) (g : Fin (s + 1)) :
    ∀ t : (derivations m s n d g).Choice,
      ((derivations m s n d g).preorder t).length = 2 * d - 1 := by
  induction d using Nat.strong_induction_on generalizing g with
  | _ d ih =>
    match d with
    | 0 => rw [derivations]; intro t; exact t.elim
    | 1 => rw [derivations]; intro t; rfl
    | d + 2 =>
      rw [derivations]
      rintro ⟨e, a, b, l, r⟩
      have he := e.isLt
      change (_ :: (_ ++ _)).length = _
      rw [List.length_cons, List.length_append, ih (e + 1) (by omega), ih (d + 1 - e) (by omega)]
      omega

/-- The preorder record string identifies one derivation. In the table's degree range
the uncapped split in its first record determines the two child string lengths. -/
theorem preorder_injective (d : ℕ) (hd : d ≤ n) (g : Fin (s + 1)) :
    Function.Injective (derivations m s n d g).preorder := by
  induction d using Nat.strong_induction_on generalizing g with
  | _ d ih =>
    match d with
    | 0 => rw [derivations]; exact fun x => Empty.elim x
    | 1 =>
      rw [derivations]
      intro x y h
      exact congrArg Prod.snd (Sum.inl.inj (List.singleton_inj.mp h))
    | d + 2 =>
      rw [derivations]
      rintro ⟨e, a, b, l, r⟩ ⟨e', a', b', l', r'⟩ h
      change _ :: _ ++ _ = _ :: _ ++ _ at h
      obtain ⟨ht, hs⟩ := List.cons.inj h
      have he := e.isLt
      have he' := e'.isLt
      change Sum.inr _ = Sum.inr _ at ht
      simp only [Sum.inr.injEq, Prod.mk.injEq, true_and] at ht
      obtain ⟨hsplit, rfl, rfl⟩ := ht
      have hh := congrArg Fin.val hsplit
      rw [deg_val (by omega), deg_val (by omega)] at hh
      have hsame : e = e' := Fin.ext (by omega)
      subst e'
      have hlen := length_preorder (m := m) (n := n) (e + 1) a l
      have hlen' := length_preorder (m := m) (n := n) (e + 1) a l'
      obtain ⟨hl, hr⟩ := List.append_inj hs (hlen.trans hlen'.symm)
      obtain rfl := ih (e + 1) (by omega) (by omega) a hl
      obtain rfl := ih (d + 1 - e) (by omega) (by omega) b hr
      rfl

/-- Sum of the bivariate monomials contributed by the parse choices. -/
noncomputable def Derivations.expansion (D : Derivations m s n) :
    MvPolynomial (Fin m) (MvPolynomial (Param m s n) ℤ) :=
  ∑ t : D.Choice, monomial (D.inputs t) (monomial (D.params t) 1)

private theorem expansion_leaves (g : Fin (s + 1)) : (leaves (m := m) (n := n) g).expansion =
    ∑ i, C (X (.inl (g, i))) * X i := by
  unfold Derivations.expansion
  apply sum_congr rfl
  intro i _
  simp [leaves, Derivations.inputs, Derivations.params, inputHistogram, paramHistogram, X,
    C_mul_monomial]

private theorem expansion_branches (d : ℕ) (g : Fin (s + 1))
    (L R : Fin (d + 1) → Fin (s + 1) → Derivations m s n) :
    (branches d g L R).expansion = ∑ e : Fin (d + 1), ∑ a, ∑ b,
      C (X (.inr (g, deg n (d + 2), deg n (e + 1), a, b))) *
        (L e a).expansion * (R e b).expansion := by
  unfold Derivations.expansion branches
  dsimp only
  rw [Fintype.sum_sigma]
  simp only [Fintype.sum_sigma, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro e _
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
  apply sum_congr rfl
  intro l _
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro r _
  simp [Derivations.inputs, Derivations.params, inputHistogram, paramHistogram, X,
    C_mul_monomial, monomial_mul_monomial]

/-- The parse choices with their multiplicities expand the full table at a gate. -/
theorem expansion_derivations (d : ℕ) (g : Fin (s + 1)) :
    (derivations m s n d g).expansion = table m s n d g := by
  induction d using Nat.strong_induction_on generalizing g with
  | _ d ih =>
    match d with
    | 0 => rw [derivations, table]; simp [Derivations.expansion]
    | 1 => rw [derivations, table_one, expansion_leaves]
    | d + 2 =>
      rw [derivations, expansion_branches, table_add_two]
      apply sum_congr rfl
      intro e _
      have he := e.isLt
      simp only [ih (e + 1) (by omega), ih (d + 1 - e) (by omega)]

open Classical in
/-- A double coefficient counts exactly the derivations with the two requested exponents. -/
theorem coeff_coeff_table_eq_card (d : ℕ) (g : Fin (s + 1))
    (μ : Fin m →₀ ℕ) (ν : Param m s n →₀ ℕ) :
    (((table m s n d g).coeff μ).coeff ν) =
      (univ.filter fun t : (derivations m s n d g).Choice =>
        (derivations m s n d g).inputs t = μ ∧ (derivations m s n d g).params t = ν).card := by
  classical
  rw [← expansion_derivations, Derivations.expansion, coeff_sum, coeff_sum]
  rw [Finset.card_filter, Nat.cast_sum]
  apply sum_congr rfl
  intro t _
  by_cases h : (derivations m s n d g).inputs t = μ <;> simp [coeff_monomial, h]

open Classical in
/-- For a finite processor wiring, the parameter coefficient counts one shared assignment
and one ordered parse per processor. Each parse must match its requested input monomial,
and the combined parameter histogram must equal the queried exponent.
This is the counting identity of [OpenAI2026HamiltonianPermanent, Lemma 16.2]. -/
theorem coeff_contraction_eq_card {A P : Type*} [Fintype A] [Fintype P]
    (query : A → P → Fin m →₀ ℕ) (ν : Param m s n →₀ ℕ) :
    let D := derivations m s n n (Fin.last s)
    (∑ a, ∏ p, coord m s n (query a p)).coeff ν =
      (univ.filter fun w : A × (P → D.Choice) =>
        (∀ p, D.inputs (w.2 p) = query w.1 p) ∧ ∑ p, D.params (w.2 p) = ν).card := by
  classical
  let D := derivations m s n n (Fin.last s)
  have hcoord (μ : Fin m →₀ ℕ) : coord m s n μ =
      ∑ t : D.Choice, if D.inputs t = μ then monomial (D.params t) 1 else 0 := by
    rw [coord, ← expansion_derivations, Derivations.expansion, coeff_sum]
    simp only [coeff_monomial, D]
  change _ = ((univ.filter (fun w : A × (P → D.Choice) =>
    (∀ p, D.inputs (w.2 p) = query w.1 p) ∧ ∑ p, D.params (w.2 p) = ν)).card : ℤ)
  rw [Finset.card_filter, Nat.cast_sum, Fintype.sum_prod_type, coeff_sum]
  refine sum_congr rfl fun a _ => ?_
  simp_rw [hcoord, Fintype.prod_sum, coeff_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [Fintype.prod_ite_zero, ← monomial_sum_one]
  by_cases h : ∀ p, D.inputs (w p) = query a p <;> simp [h, coeff_monomial]

end Cslib.Circuits.Arithmetic.ParseTable
