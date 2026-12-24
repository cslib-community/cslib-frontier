/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/
module
-- upstream: candidate
public import CslibFrontier.Logics.Propositional.Algebraic.Hitting.Cube

/-!
# Polynomials vanishing on the valid assignments are multiples of the complementarity axioms

A multilinear polynomial in the dual variables `x_v` and `x̄_v` with no monomial containing both,
which vanishes at every valid assignment `x̄_v = 1 - x_v` over `{0, 1}`, is an explicit combination
`∑_v Q_v · (x_v + x̄_v - 1)` of the complementarity axioms with polynomials `Q_v` free of `x_v`
and `x̄_v`. This is Lemma 3.1 of [Braulov, Filmus, Smal][BraulovFilmusSmal2026]. The construction
splits the polynomial along one variable into the three parts `P_*`, `P_0`, `P_1` (monomials free
of the variable, with `x̄_v`, with `x_v`), multiplies the sparsest part by the axiom, and recurses
on the two remaining parts with the variable removed.

The lemma states, besides the identity, the three quantitative bounds that the source proves:
the total sparsity of the multipliers is polynomial in the sparsity of the polynomial
(here `σ ^ 2 - σ`; the proof of the source reaches `σ ^ (log_{3/2} 2) - σ`, a smaller exponent, and
with the sparsest part as the pivot the exponent 2 needs only `a² ≤ 2 b c`), the degree of every
multiplier is at most `3 / 2` times the degree of the polynomial, and every coefficient of every
multiplier is, in any seminorm, at most the sum of the norms of the coefficients of the polynomial.
The seminorm is a parameter so that the one statement covers the absolute value over `ℤ` and `ℚ`
and, with the zero seminorm, any coefficient ring such as `ZMod p`.

## Main results

* `Cslib.Logic.PL.Hitting.exists_dual_decomposition`: Lemma 3.1 as an identity in
  `MvPolynomial (Literal V) R`.

The proof is by induction on the number of variables, on tables of coefficients: the private
`IsDecomp` collects the structural conclusions (the identity, the supports, the sparsity and the
coefficient bound), `IsDecomp.assemble` combines the decompositions of two parts with a pivot, and
`exists_isDecomp` is the induction.

## References

* [G. Braulov, Y. Filmus, A. V. Smal, *Hitting is Nullstellensatz in disguise*, arXiv:2612.37676,
  Lemma 3.1][BraulovFilmusSmal2026]
-/

public section

namespace Cslib.Logic.PL.Hitting

open MvPolynomial Function

section Plain

variable {V : Type*} {R : Type*} [CommRing R]

private theorem free_add {k : V} {P Q : Cube V → R} (hP : Free k P) (hQ : Free k Q) :
    Free k (P + Q) := by
  intro c hc
  by_contra h
  rcases ne_or_eq (P c) 0 with h1 | h1
  · exact h (hP c h1)
  · rcases ne_or_eq (Q c) 0 with h2 | h2
    · exact h (hQ c h2)
    · exact hc (by simp [h1, h2])

private theorem supp_add {S : Finset V} {P Q : Cube V → R} (hP : Supp S P) (hQ : Supp S Q) :
    Supp S (P + Q) := by
  intro c hc v hv
  rcases ne_or_eq (P c) 0 with h1 | h1
  · exact hP c h1 v hv
  · rcases ne_or_eq (Q c) 0 with h2 | h2
    · exact hQ c h2 v hv
    · exact absurd (by simp [h1, h2]) hc

private theorem supp_mono {S T : Finset V} (h : S ⊆ T) {P : Cube V → R} (hP : Supp S P) :
    Supp T P :=
  fun c hc v hv => hP c hc v fun hvS => hv (h hvS)

private theorem supp_neg {S : Finset V} {P : Cube V → R} (hP : Supp S P) : Supp S (-P) :=
  fun c hc v hv => hP c (by simpa using hc) v hv

private theorem supp_zero (S : Finset V) : Supp S (0 : Cube V → R) := fun _ hc => absurd rfl hc

end Plain

section Decidable

variable {V : Type*} [DecidableEq V] {R : Type*} [CommRing R]

/-- Multiplication of a table by the complementarity polynomial `x_k + x̄_k - 1`. -/
private def mulU (k : V) (Q : Cube V → R) : Cube V → R := ext k true Q + ext k false Q - Q

/-- Multiplication by the variable `X (k, o)` for `o = some b`, and the identity for `o = none`. -/
private def extO (k : V) : Option Bool → (Cube V → R) → Cube V → R
  | none, Q => Q
  | some b, Q => ext k b Q

private theorem mulU_add (k : V) (P Q : Cube V → R) : mulU k (P + Q) = mulU k P + mulU k Q := by
  simp only [mulU, ext_add]
  abel

private theorem mulU_zero (k : V) : mulU k (0 : Cube V → R) = 0 := by
  simp [mulU, ext_zero]

private theorem ext_ext_comm {k l : V} (h : k ≠ l) (b b' : Bool) (Q : Cube V → R) :
    ext k b (ext l b' Q) = ext l b' (ext k b Q) := by
  funext c
  simp only [ext, update_of_ne h, update_of_ne h.symm]
  by_cases hk : c k = some b <;> by_cases hl : c l = some b' <;>
    simp [hk, hl, update_comm h.symm]

private theorem ext_mulU_comm {k l : V} (h : k ≠ l) (b : Bool) (Q : Cube V → R) :
    ext k b (mulU l Q) = mulU l (ext k b Q) := by
  unfold mulU
  rw [ext_sub, ext_add, ext_ext_comm h, ext_ext_comm h]

private theorem extO_mulU_comm {k l : V} (h : k ≠ l) (o : Option Bool) (Q : Cube V → R) :
    extO k o (mulU l Q) = mulU l (extO k o Q) := by
  cases o with
  | none => rfl
  | some b => exact ext_mulU_comm h b Q

private theorem extO_sum {ι : Type*} (s : Finset ι) (k : V) (o : Option Bool) (Q : ι → Cube V → R) :
    extO k o (∑ i ∈ s, Q i) = ∑ i ∈ s, extO k o (Q i) := by
  cases o with
  | none => rfl
  | some b => exact ext_sum s k b Q

private theorem free_ext_of_ne {k l : V} (h : k ≠ l) (b : Bool) {Q : Cube V → R} (hQ : Free l Q) :
    Free l (ext k b Q) := by
  intro c hc
  have hc' : Q (update c k none) ≠ 0 := by
    by_contra h'; exact hc (by simp [ext, h'])
  have := hQ _ hc'
  rwa [update_of_ne h.symm] at this

private theorem free_extO_of_ne {k l : V} (h : k ≠ l) (o : Option Bool) {Q : Cube V → R}
    (hQ : Free l Q) : Free l (extO k o Q) := by
  cases o with
  | none => exact hQ
  | some b => exact free_ext_of_ne h b hQ

private theorem supp_ext {S : Finset V} {k : V} (hk : k ∈ S) (b : Bool) {Q : Cube V → R}
    (hQ : Supp S Q) : Supp S (ext k b Q) := by
  intro c hc v hv
  have hc' : Q (update c k none) ≠ 0 := by
    by_contra h'; exact hc (by simp [ext, h'])
  have hvk : v ≠ k := fun h => hv (h ▸ hk)
  have := hQ _ hc' v hv
  rwa [update_of_ne hvk] at this

private theorem supp_extO {S : Finset V} {k : V} (hk : k ∈ S) (o : Option Bool) {Q : Cube V → R}
    (hQ : Supp S Q) : Supp S (extO k o Q) := by
  cases o with
  | none => exact hQ
  | some b => exact supp_ext hk b hQ

private theorem supp_part {S : Finset V} {P : Cube V → R} (hP : Supp S P) (k : V)
    (o : Option Bool) :
    Supp (S.erase k) (part P k o) := by
  intro c hc v hv
  have hck : c k = none := by by_contra h; exact hc (by simp [part, h])
  have hc' : P (update c k o) ≠ 0 := by
    by_contra h; exact hc (by simp [part, h])
  by_cases hvk : v = k
  · rw [hvk]; exact hck
  · have := hP _ hc' v fun hvS => hv (Finset.mem_erase.2 ⟨hvk, hvS⟩)
    rwa [update_of_ne hvk] at this

/-- A cube on which an extension is nonzero fixes `k` as the extension says. -/
private theorem extO_ne_zero {S : Finset V} {k : V} {A : Cube V → R}
    (hA : Supp (S.erase k) A) (o : Option Bool) {c : Cube V} (hc : extO k o A c ≠ 0) :
    c k = o := by
  cases o with
  | none =>
    exact hA c hc k (by simp)
  | some b =>
    by_contra h
    exact hc (by simp [extO, ext, h])

private theorem extO_apply_cases (k : V) (o : Option Bool) (A : Cube V → R) (c : Cube V) :
    extO k o A c = 0 ∨ ∃ c', extO k o A c = A c' := by
  cases o with
  | none => exact Or.inr ⟨c, rfl⟩
  | some b =>
    by_cases h : c k = some b
    · exact Or.inr ⟨update c k none, by simp [extO, ext, h]⟩
    · exact Or.inl (by simp [extO, ext, h])

end Decidable


section Arithmetic

private theorem sq_mono {T s m : ℕ} (hsm : s ≤ m) (h : T + s ≤ s ^ 2) : T + m ≤ m ^ 2 := by
  rcases hsm.eq_or_lt with rfl | hlt
  · exact h
  · nlinarith

private theorem sparsity_arith {a b c s₁ s₂ T₁ T₂ p : ℕ} (hab : a ≤ b) (hac : a ≤ c)
    (h₁ : T₁ + s₁ ≤ s₁ ^ 2) (h₂ : T₂ + s₂ ≤ s₂ ^ 2) (hs₁ : s₁ ≤ a + b) (hs₂ : s₂ ≤ a + c)
    (hp : a + b + c ≤ p) : a + T₁ + T₂ + p ≤ p ^ 2 := by
  have t₁ := sq_mono hs₁ h₁
  have t₂ := sq_mono hs₂ h₂
  have key : a + T₁ + T₂ + (a + b + c) ≤ (a + b + c) ^ 2 := by
    nlinarith [Nat.mul_le_mul hab hac, Nat.zero_le (b * c)]
  exact sq_mono hp key

private theorem ne_or_ne_of_add_ne_zero {M : Type*} [AddZeroClass M] {x y : M} (h : x + y ≠ 0) :
    x ≠ 0 ∨ y ≠ 0 := by
  by_contra hcon
  rw [not_or, not_not, not_not] at hcon
  exact h (by rw [hcon.1, hcon.2, add_zero])

private theorem ne_or_ne_of_sub_ne_zero {M : Type*} [SubtractionMonoid M] {x y : M}
    (h : x - y ≠ 0) :
    x ≠ 0 ∨ y ≠ 0 := by
  by_contra hcon
  rw [not_or, not_not, not_not] at hcon
  exact h (by rw [hcon.1, hcon.2, sub_zero])

end Arithmetic

section Finite

variable {V : Type*} [Fintype V] [DecidableEq V] {R : Type*} [CommRing R]

private theorem toPoly_ext {k : V} {b : Bool} {Q : Cube V → R} (hQ : Free k Q) :
    toPoly (ext k b Q) = X (k, b) * toPoly Q := by
  unfold toPoly
  have h1 : ∀ c : Cube V, C (ext k b Q c) * Cube.poly R c =
      if c k = some b then C (Q (update c k none)) * Cube.poly R c else 0 := by
    intro c; unfold ext; split_ifs <;> simp
  simp only [h1]
  rw [sum_ite_some (fun c => C (Q (update c k none)) * Cube.poly R c) k b, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : c k = none
  · simp only [hc, ↓reduceIte, update_idem, update_self_of_eq hc,
      Cube.poly_update_none R c k hc b]
    ring
  · have : Q c = 0 := by by_contra h; exact hc (hQ c h)
    simp [hc, this]

private theorem toPoly_mulU {k : V} {Q : Cube V → R} (hQ : Free k Q) :
    toPoly (mulU k Q) = toPoly Q * (X (k, true) + X (k, false) - 1) := by
  unfold mulU
  rw [toPoly_sub, toPoly_add, toPoly_ext hQ, toPoly_ext hQ]
  ring

open scoped Classical in
private theorem sparsity_extO_le (k : V) (o : Option Bool) (Q : Cube V → R) :
    sparsity (extO k o Q) ≤ sparsity Q := by
  cases o with
  | none => exact le_rfl
  | some b => exact sparsity_ext_le k b Q

omit [DecidableEq V] in
private theorem card_le_of_supp {S : Finset V} {P : Cube V → R} (hP : Supp S P) {c : Cube V}
    (hc : P c ≠ 0) : Cube.card c ≤ S.card := by
  unfold Cube.card
  refine Finset.card_le_card fun v hv => ?_
  by_contra h
  exact (Finset.mem_filter.1 hv).2 (hP c hc v h)

omit [DecidableEq V] in
private theorem card_eq_zero_iff (c : Cube V) : Cube.card c = 0 ↔ c = fun _ => none := by
  unfold Cube.card
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h
    funext v
    by_contra hv
    exact h (Finset.mem_univ v) hv
  · rintro rfl v _
    simp

private theorem eq_zero_of_card_zero {P : Cube V → R} (hv : Vanishes P)
    (h : ∀ c, P c ≠ 0 → Cube.card c = 0) : P = 0 := by
  funext c
  by_contra hc
  have hc0 := (card_eq_zero_iff c).1 (h c hc)
  have h1 := hv (fun _ => false)
  unfold val at h1
  rw [Finset.sum_eq_single c] at h1
  · have hH : Cube.Holds c (fun _ => false) := fun v => Or.inl (by rw [hc0])
    simp only [hH, ↓reduceIte] at h1
    exact hc h1
  · intro c' _ hne
    by_cases hP : P c' = 0
    · simp [hP]
    · exact absurd ((card_eq_zero_iff c').1 (h c' hP)) (by rw [hc0] at hne; exact hne)
  · intro hcu
    exact absurd (Finset.mem_univ c) hcu

private theorem card_part_none_le {P : Cube V → R} {k : V} {d : ℕ}
    (hd : ∀ c, P c ≠ 0 → Cube.card c ≤ d) {c : Cube V} (hc : part P k none c ≠ 0) :
    Cube.card c ≤ d := by
  have hck : c k = none := by by_contra h; exact hc (by simp [part, h])
  exact hd c (by rwa [part_none P k c hck] at hc)

private theorem card_part_some_le {P : Cube V → R} {k : V} {b : Bool} {d : ℕ}
    (hd : ∀ c, P c ≠ 0 → Cube.card c ≤ d) {c : Cube V} (hc : part P k (some b) c ≠ 0) :
    Cube.card c + 1 ≤ d := by
  have hck : c k = none := by by_contra h; exact hc (by simp [part, h])
  have hc' : P (update c k (some b)) ≠ 0 := by
    by_contra h; exact hc (by simp [part, hck, h])
  have := hd _ hc'
  rwa [Cube.card_update_none c k hck b] at this

private theorem l1_part_le (ν : AddGroupSeminorm R) (P : Cube V → R) (k : V) (o : Option Bool) :
    l1 ν (part P k o) ≤ l1 ν P := by
  have := l1_part_sum ν P k
  have h0 := l1_nonneg ν (part P k none)
  have h1 := l1_nonneg ν (part P k (some false))
  have h2 := l1_nonneg ν (part P k (some true))
  rcases o with _ | b
  · linarith
  · cases b <;> linarith

private theorem l1_part_none_some (ν : AddGroupSeminorm R) (P : Cube V → R) (k : V) (b : Bool) :
    l1 ν (part P k none) + l1 ν (part P k (some b)) ≤ l1 ν P := by
  have := l1_part_sum ν P k
  have h1 := l1_nonneg ν (part P k (some false))
  have h2 := l1_nonneg ν (part P k (some true))
  cases b <;> linarith

private theorem l1_part_some_some (ν : AddGroupSeminorm R) (P : Cube V → R) (k : V) (b : Bool) :
    l1 ν (part P k (some !b)) + l1 ν (part P k (some b)) ≤ l1 ν P := by
  have := l1_part_sum ν P k
  have h0 := l1_nonneg ν (part P k none)
  cases b <;> simp only [Bool.not_false, Bool.not_true] <;> linarith

open scoped Classical in
private theorem two_mul_card_le {S : Finset V} {P : Cube V → R} {d : ℕ} (hS : Supp S P) (hP : P ≠ 0)
    (hd : ∀ c, P c ≠ 0 → Cube.card c ≤ d)
    (h : ∀ k ∈ S, sparsity (part P k none) ≤ sparsity (part P k (some false)) ∧
      sparsity (part P k none) ≤ sparsity (part P k (some true))) :
    2 * S.card ≤ 3 * d := by
  set T : Finset (Cube V) := Finset.univ.filter fun c => P c ≠ 0 with hT
  have hσ : sparsity P = T.card := rfl
  have hTpos : 0 < T.card := by
    obtain ⟨c, hc⟩ : ∃ c, P c ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hP (funext hcon)
    exact Finset.card_pos.2 ⟨c, by simp [hT, hc]⟩
  have hk : ∀ k ∈ S, 2 * T.card ≤ 3 * (T.filter fun c => c k ≠ none).card := by
    intro k hkS
    have e1 := sparsity_part_sum P k
    have e2 : sparsity (part P k none) = (T.filter fun c => c k = none).card := by
      rw [sparsity_part_none, hT, Finset.filter_filter]
    have e3 := Finset.card_filter_add_card_filter_not (s := T) (fun c => c k = none)
    have := h k hkS
    simp only [ne_eq] at e3 ⊢
    omega
  have hsum : ∑ k ∈ S, (T.filter fun c => c k ≠ none).card = ∑ c ∈ T, Cube.card c := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c hc => ?_
    have hcP : P c ≠ 0 := (Finset.mem_filter.1 hc).2
    unfold Cube.card
    rw [Finset.card_filter]
    refine Finset.sum_subset (Finset.subset_univ S) ?_
    intro v _ hv
    simp [hS c hcP v hv]
  have h1 : S.card * (2 * T.card) ≤ 3 * ∑ c ∈ T, Cube.card c := by
    calc S.card * (2 * T.card) = ∑ _k ∈ S, 2 * T.card := by simp
      _ ≤ ∑ k ∈ S, 3 * (T.filter fun c => c k ≠ none).card := Finset.sum_le_sum hk
      _ = 3 * ∑ c ∈ T, Cube.card c := by rw [← Finset.mul_sum, hsum]
  have h2 : ∑ c ∈ T, Cube.card c ≤ T.card * d := by
    calc _ ≤ ∑ _c ∈ T, d := Finset.sum_le_sum fun c hc => hd c (Finset.mem_filter.1 hc).2
      _ = T.card * d := by simp
  have h3 : T.card * (2 * S.card) ≤ T.card * (3 * d) := by nlinarith
  exact Nat.le_of_mul_le_mul_left h3 hTpos

private theorem vanishes_part_add {P : Cube V → R} (hv : Vanishes P) (k : V) (b : Bool) :
    Vanishes (part P k none + part P k (some b)) := fun σ => by
  rw [val_add, ← val_update P σ k b]
  exact hv _

private theorem vanishes_part_sub {P : Cube V → R} (hv : Vanishes P) (k : V) (b b' : Bool) :
    Vanishes (part P k (some b') - part P k (some b)) := fun σ => by
  have h := vanishes_part_add hv k b σ
  have h' := vanishes_part_add hv k b' σ
  rw [val_add] at h h'
  rw [val_sub, sub_eq_zero]
  exact add_left_cancel (h'.trans h.symm)

omit [Fintype V] in
private theorem pivot_b (P : Cube V → R) (k : V) (b : Bool) :
    P = mulU k (part P k (some b)) + extO k none (part P k none + part P k (some b)) +
      extO k (some !b) (part P k (some !b) - part P k (some b)) := by
  refine (eq_part_add_ext P k).trans ?_
  cases b <;> simp only [mulU, extO, ext_sub, Bool.not_false, Bool.not_true] <;> abel

omit [Fintype V] in
private theorem pivot_star (P : Cube V → R) (k : V) :
    P = mulU k (-part P k none) + extO k (some false) (part P k (some false) + part P k none) +
      extO k (some true) (part P k (some true) + part P k none) := by
  refine (eq_part_add_ext P k).trans ?_
  simp only [mulU, extO, ext_add, ext_neg]
  abel

/-- The structural conclusions of Lemma 3.1 for a table `P` over the variables `S`: the
identity `P = ∑ k, Q k · (x_k + x̄_k - 1)`, the multipliers free of their variable and supported on
`S`, the bound on the total sparsity, and the bound on the coefficients in the seminorm `ν`. -/
private def IsDecomp (ν : AddGroupSeminorm R) (S : Finset V) (P : Cube V → R)
    (Q : V → Cube V → R) : Prop :=
  P = ∑ k ∈ S, mulU k (Q k) ∧ (∀ k ∈ S, Free k (Q k) ∧ Supp S (Q k)) ∧
    ∑ k ∈ S, sparsity (Q k) + sparsity P ≤ sparsity P ^ 2 ∧
    ∀ k ∈ S, ∀ c, ν (Q k c) ≤ l1 ν P

private theorem isDecomp_zero (ν : AddGroupSeminorm R) (S : Finset V) :
    IsDecomp ν S (0 : Cube V → R) (fun _ => 0) := by
  refine ⟨?_, fun k _ => ⟨fun c hc => absurd rfl hc, supp_zero S⟩, ?_, fun k _ c => ?_⟩
  · simp [mulU_zero]
  · simp [sparsity]
  · simp [l1]


private theorem IsDecomp.assemble {ν : AddGroupSeminorm R} {S : Finset V} {k : V} (hk : k ∈ S)
    {P Z R₁ R₂ : Cube V → R} {Q₁ Q₂ : V → Cube V → R} {o₁ o₂ : Option Bool} (ho : o₁ ≠ o₂)
    (hP : P = mulU k Z + extO k o₁ R₁ + extO k o₂ R₂) (hZ : Free k Z) (hZS : Supp S Z)
    (h₁ : IsDecomp ν (S.erase k) R₁ Q₁) (h₂ : IsDecomp ν (S.erase k) R₂ Q₂)
    {a b c : ℕ} (hab : a ≤ b) (hac : a ≤ c) (hsum : a + b + c ≤ sparsity P)
    (hZa : sparsity Z ≤ a) (hR₁ : sparsity R₁ ≤ a + b) (hR₂ : sparsity R₂ ≤ a + c)
    (hνZ : ∀ c, ν (Z c) ≤ l1 ν P) (hν₁ : l1 ν R₁ ≤ l1 ν P) (hν₂ : l1 ν R₂ ≤ l1 ν P) :
    IsDecomp ν S P
      (fun l => if l = k then Z else extO k o₁ (Q₁ l) + extO k o₂ (Q₂ l)) := by
  obtain ⟨hid₁, hfs₁, hsp₁, hnu₁⟩ := h₁
  obtain ⟨hid₂, hfs₂, hsp₂, hnu₂⟩ := h₂
  have hQk : (fun l => if l = k then Z else extO k o₁ (Q₁ l) + extO k o₂ (Q₂ l)) k = Z := by
    simp
  have hQl : ∀ l, l ≠ k → (fun l => if l = k then Z else extO k o₁ (Q₁ l) + extO k o₂ (Q₂ l)) l
      = extO k o₁ (Q₁ l) + extO k o₂ (Q₂ l) := fun l hl => by simp [hl]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hrest : ∑ l ∈ S.erase k, mulU l
        ((fun l => if l = k then Z else extO k o₁ (Q₁ l) + extO k o₂ (Q₂ l)) l) =
          extO k o₁ R₁ + extO k o₂ R₂ := by
      rw [hid₁, hid₂, extO_sum, extO_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l hl => ?_
      have hlk : l ≠ k := Finset.ne_of_mem_erase hl
      rw [hQl l hlk, mulU_add, extO_mulU_comm hlk.symm, extO_mulU_comm hlk.symm]
    rw [← Finset.add_sum_erase S _ hk, hQk, hrest, hP, add_assoc]
  · intro l hl
    by_cases hlk : l = k
    · rw [hlk, hQk]
      exact ⟨hZ, hZS⟩
    · rw [hQl l hlk]
      have hl' : l ∈ S.erase k := Finset.mem_erase.2 ⟨hlk, hl⟩
      obtain ⟨hf₁, hs₁⟩ := hfs₁ l hl'
      obtain ⟨hf₂, hs₂⟩ := hfs₂ l hl'
      exact ⟨free_add (free_extO_of_ne (Ne.symm hlk) o₁ hf₁)
        (free_extO_of_ne (Ne.symm hlk) o₂ hf₂),
        supp_add (supp_extO hk o₁ (supp_mono (Finset.erase_subset k S) hs₁))
          (supp_extO hk o₂ (supp_mono (Finset.erase_subset k S) hs₂))⟩
  · have hsplit : ∑ l ∈ S,
        sparsity ((fun l => if l = k then Z else extO k o₁ (Q₁ l) + extO k o₂ (Q₂ l)) l) =
          sparsity Z + ∑ l ∈ S.erase k,
            sparsity ((fun l => if l = k then Z else
              extO k o₁ (Q₁ l) + extO k o₂ (Q₂ l)) l) := by
      rw [← Finset.add_sum_erase S _ hk, hQk]
    have hbound : ∑ l ∈ S.erase k,
        sparsity ((fun l => if l = k then Z else extO k o₁ (Q₁ l) + extO k o₂ (Q₂ l)) l) ≤
          ∑ l ∈ S.erase k, sparsity (Q₁ l) + ∑ l ∈ S.erase k, sparsity (Q₂ l) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun l hl => ?_
      rw [hQl l (Finset.ne_of_mem_erase hl)]
      exact (sparsity_add_le _ _).trans
        (Nat.add_le_add (sparsity_extO_le _ _ _) (sparsity_extO_le _ _ _))
    have := sparsity_arith hab hac hsp₁ hsp₂ hR₁ hR₂ hsum
    omega
  · intro l hl c'
    by_cases hlk : l = k
    · rw [hlk, hQk]
      exact hνZ c'
    · rw [hQl l hlk]
      have hl' : l ∈ S.erase k := Finset.mem_erase.2 ⟨hlk, hl⟩
      obtain ⟨-, hs₁⟩ := hfs₁ l hl'
      obtain ⟨-, hs₂⟩ := hfs₂ l hl'
      have hB : 0 ≤ l1 ν P := l1_nonneg ν P
      have hbd : ∀ (o : Option Bool) (A : Cube V → R), (∀ c'', ν (A c'') ≤ l1 ν P) →
          ν (extO k o A c') ≤ l1 ν P := by
        intro o A hA
        rcases extO_apply_cases k o A c' with h0 | ⟨c'', h0⟩
        · rw [h0, map_zero]
          exact hB
        · rw [h0]
          exact hA c''
      have hone : extO k o₁ (Q₁ l) c' = 0 ∨ extO k o₂ (Q₂ l) c' = 0 := by
        by_contra hcon
        rw [not_or] at hcon
        exact ho ((extO_ne_zero hs₁ o₁ hcon.1).symm.trans (extO_ne_zero hs₂ o₂ hcon.2))
      rcases hone with h0 | h0
      · simp only [Pi.add_apply, h0, zero_add]
        exact hbd o₂ (Q₂ l) fun c'' => (hnu₂ l hl' c'').trans hν₂
      · simp only [Pi.add_apply, h0, add_zero]
        exact hbd o₁ (Q₁ l) fun c'' => (hnu₁ l hl' c'').trans hν₁

/-- **Lemma 3.1** of [Braulov, Filmus, Smal][BraulovFilmusSmal2026], on tables of coefficients.
A succinct polynomial `P` in the dual variables of `S` which vanishes at every valid assignment
(`Vanishes`) is `∑_{k ∈ S} Q_k · (x_k + x̄_k - 1)` for succinct polynomials `Q_k` free of the
variable `k` and supported on `S`, with the total sparsity of the `Q_k` at most `σ ^ 2 - σ` where
`σ` is the sparsity of `P`, the cubes of the `Q_k` of degree at most `3 / 2` times a bound `d` on
the degree of `P`, and every coefficient of every `Q_k` at most the sum of the coefficients of `P`
in any seminorm `ν` (the absolute value over `ℤ` and `ℚ`). -/
private theorem exists_isDecomp (ν : AddGroupSeminorm R) :
    ∀ (n : ℕ) (S : Finset V), S.card = n → ∀ (P : Cube V → R) (d : ℕ),
      Supp S P → Vanishes P → (∀ c, P c ≠ 0 → Cube.card c ≤ d) →
      ∃ Q : V → Cube V → R, IsDecomp ν S P Q ∧
        ∀ k ∈ S, ∀ c, Q k c ≠ 0 → 2 * Cube.card c ≤ 3 * d := by
  intro n
  induction n with
  | zero =>
    intro S hS P d hSupp hv hd
    have hP0 : P = 0 := eq_zero_of_card_zero hv fun c hc => by
      have := card_le_of_supp hSupp hc
      rw [hS] at this
      omega
    subst hP0
    exact ⟨fun _ => 0, isDecomp_zero ν S, fun k _ c hc => absurd rfl hc⟩
  | succ n ih =>
    intro S hS P d hSupp hv hd
    by_cases hP0 : P = 0
    · subst hP0
      exact ⟨fun _ => 0, isDecomp_zero ν S, fun k _ c hc => absurd rfl hc⟩
    have hd1 : 1 ≤ d := by
      by_contra hlt
      exact hP0 (eq_zero_of_card_zero hv fun c hc => by
        have := hd c hc
        omega)
    have hSne : S.Nonempty := Finset.card_pos.1 (by omega)
    by_cases hcase : ∃ k ∈ S, ∃ b : Bool, sparsity (part P k (some b)) ≤
        sparsity (part P k (some !b)) ∧ sparsity (part P k (some b)) < sparsity (part P k none)
    · obtain ⟨k, hk, b, hb₁, hb₂⟩ := hcase
      have hSk : (S.erase k).card = n := by
        rw [Finset.card_erase_of_mem hk, hS, Nat.add_sub_cancel]
      have hR₁v := vanishes_part_add hv k b
      have hR₂v := vanishes_part_sub hv k b !b
      have hR₁s : Supp (S.erase k) (part P k none + part P k (some b)) :=
        supp_add (supp_part hSupp k none) (supp_part hSupp k (some b))
      have hR₂s : Supp (S.erase k) (part P k (some !b) - part P k (some b)) := by
        rw [sub_eq_add_neg]
        exact supp_add (supp_part hSupp k _) (supp_neg (supp_part hSupp k _))
      have hdR₁ : ∀ c, (part P k none + part P k (some b)) c ≠ 0 → Cube.card c ≤ d := by
        intro c hc
        rcases ne_or_ne_of_add_ne_zero hc with h | h
        · exact card_part_none_le hd h
        · exact (Nat.le_succ _).trans (card_part_some_le hd h)
      have hdR₂ : ∀ c, (part P k (some !b) - part P k (some b)) c ≠ 0 →
          Cube.card c ≤ d - 1 := by
        intro c hc
        rcases ne_or_ne_of_sub_ne_zero hc with h | h
        · have := card_part_some_le hd h
          omega
        · have := card_part_some_le hd h
          omega
      obtain ⟨Q₁, hQ₁, hdeg₁⟩ := ih (S.erase k) hSk _ d hR₁s hR₁v hdR₁
      obtain ⟨Q₂, hQ₂, hdeg₂⟩ := ih (S.erase k) hSk _ (d - 1) hR₂s hR₂v hdR₂
      have hsum3 : sparsity (part P k (some b)) + sparsity (part P k none) +
          sparsity (part P k (some !b)) ≤ sparsity P := by
        have := sparsity_part_sum P k
        cases b <;> simp only [Bool.not_false, Bool.not_true] <;> omega
      have hres := IsDecomp.assemble (ν := ν) hk (o₁ := none) (o₂ := some !b)
        (by simp) (pivot_b P k b) (free_part P k _)
        (supp_mono (Finset.erase_subset k S) (supp_part hSupp k _)) hQ₁ hQ₂
        (a := sparsity (part P k (some b))) (b := sparsity (part P k none))
        (c := sparsity (part P k (some !b))) hb₂.le hb₁ hsum3 le_rfl
        ((sparsity_add_le _ _).trans (by omega)) ((sparsity_sub_le _ _).trans (by omega))
        (fun c => (le_l1 ν _ c).trans (l1_part_le ν P k _))
        ((l1_add_le ν _ _).trans (l1_part_none_some ν P k b))
        ((l1_sub_le ν _ _).trans (l1_part_some_some ν P k b))
      refine ⟨_, hres, ?_⟩
      intro l hl c hc
      by_cases hlk : l = k
      · simp only [hlk, ↓reduceIte] at hc
        have := card_part_some_le hd hc
        omega
      · simp only [hlk, ↓reduceIte, Pi.add_apply] at hc
        have hl' : l ∈ S.erase k := Finset.mem_erase.2 ⟨hlk, hl⟩
        rcases ne_or_ne_of_add_ne_zero hc with h | h
        · exact hdeg₁ l hl' c h
        · have hck : c k = some !b := extO_ne_zero (hQ₂.2.1 l hl').2 (some !b) h
          have h' : Q₂ l (update c k none) ≠ 0 := by
            by_contra h0
            exact h (by simp [extO, ext, h0])
          have e := hdeg₂ l hl' _ h'
          have e2 := Cube.card_eq_of_get c k (!b) hck
          omega
    · have hcase' : ∀ k ∈ S, ∀ b : Bool, sparsity (part P k (some b)) ≤
          sparsity (part P k (some !b)) → sparsity (part P k none) ≤ sparsity (part P k (some b)) :=
        fun k hk b hb => by
          by_contra hlt
          exact hcase ⟨k, hk, b, hb, not_le.1 hlt⟩
      have hstar : ∀ k ∈ S, sparsity (part P k none) ≤ sparsity (part P k (some false)) ∧
          sparsity (part P k none) ≤ sparsity (part P k (some true)) := by
        intro k hk
        rcases le_total (sparsity (part P k (some false))) (sparsity (part P k (some true)))
          with h | h
        · have := hcase' k hk false h
          exact ⟨this, this.trans h⟩
        · have := hcase' k hk true h
          exact ⟨this.trans h, this⟩
      obtain ⟨k, hk⟩ := hSne
      have hSk : (S.erase k).card = n := by
        rw [Finset.card_erase_of_mem hk, hS, Nat.add_sub_cancel]
      have hR₁v : Vanishes (part P k (some false) + part P k none) := by
        rw [add_comm]
        exact vanishes_part_add hv k false
      have hR₂v : Vanishes (part P k (some true) + part P k none) := by
        rw [add_comm]
        exact vanishes_part_add hv k true
      have hR₁s : Supp (S.erase k) (part P k (some false) + part P k none) :=
        supp_add (supp_part hSupp k _) (supp_part hSupp k _)
      have hR₂s : Supp (S.erase k) (part P k (some true) + part P k none) :=
        supp_add (supp_part hSupp k _) (supp_part hSupp k _)
      have hdR : ∀ b : Bool, ∀ c, (part P k (some b) + part P k none) c ≠ 0 →
          Cube.card c ≤ d := by
        intro b c hc
        rcases ne_or_ne_of_add_ne_zero hc with h | h
        · exact (Nat.le_succ _).trans (card_part_some_le hd h)
        · exact card_part_none_le hd h
      obtain ⟨Q₁, hQ₁, -⟩ := ih (S.erase k) hSk _ d hR₁s hR₁v (hdR false)
      obtain ⟨Q₂, hQ₂, -⟩ := ih (S.erase k) hSk _ d hR₂s hR₂v (hdR true)
      have hsum3 := sparsity_part_sum P k
      have hres := IsDecomp.assemble (ν := ν) hk (o₁ := some false) (o₂ := some true)
        (by simp) (pivot_star P k)
        (fun c hc => free_part P k none c (by simpa using hc))
        (supp_neg (supp_mono (Finset.erase_subset k S) (supp_part hSupp k _))) hQ₁ hQ₂
        (a := sparsity (part P k none)) (b := sparsity (part P k (some false)))
        (c := sparsity (part P k (some true))) (hstar k hk).1 (hstar k hk).2 hsum3.le
        (sparsity_neg _).le ((sparsity_add_le _ _).trans (by omega))
        ((sparsity_add_le _ _).trans (by omega))
        (fun c => by
          rw [Pi.neg_apply, map_neg_eq_map]
          exact (le_l1 ν _ c).trans (l1_part_le ν P k _))
        ((l1_add_le ν _ _).trans (by
          have := l1_part_none_some ν P k false
          linarith))
        ((l1_add_le ν _ _).trans (by
          have := l1_part_none_some ν P k true
          linarith))
      refine ⟨_, hres, ?_⟩
      intro l hl c hc
      have h1 := card_le_of_supp (hres.2.1 l hl).2 hc
      have h2 := two_mul_card_le hSupp hP0 hd hstar
      omega

/-- **Lemma 3.1** of [Braulov, Filmus, Smal][BraulovFilmusSmal2026], with the identity read in
`MvPolynomial (Literal V) R`. A succinct polynomial `P` in the twin variables, over a finite type of
variables `S`, which is `0` at every valid assignment (`x̄_k = 1 - x_k` with `x_k ∈ {0, 1}`) is
`∑_{k ∈ S} Q_k · (x_k + x̄_k - 1)` where `x_k = X (k, true)` and `x̄_k = X (k, false)`, with `Q_k`
succinct and free of `x_k` and `x̄_k`. The multipliers satisfy the bounds on sparsity, degree and
coefficients in any seminorm that the source states, with explicit constants. -/
theorem exists_dual_decomposition (ν : AddGroupSeminorm R) {S : Finset V} {P : Cube V → R}
    {d : ℕ} (hS : Supp S P) (hv : Vanishes P) (hd : ∀ c, P c ≠ 0 → Cube.card c ≤ d) :
    ∃ Q : V → Cube V → R,
      toPoly P = ∑ k ∈ S, toPoly (Q k) * (X (k, true) + X (k, false) - 1) ∧
      (∀ k ∈ S, Free k (Q k) ∧ Supp S (Q k)) ∧
      ∑ k ∈ S, sparsity (Q k) + sparsity P ≤ sparsity P ^ 2 ∧
      (∀ k ∈ S, ∀ c, Q k c ≠ 0 → 2 * Cube.card c ≤ 3 * d) ∧
      (∀ k ∈ S, ∀ c, ν (Q k c) ≤ l1 ν P) := by
  obtain ⟨Q, ⟨hid, hfs, hsp, hnu⟩, hdeg⟩ := exists_isDecomp ν S.card S rfl P d hS hv hd
  refine ⟨Q, ?_, hfs, hsp, hdeg, hnu⟩
  conv_lhs => rw [hid]
  rw [toPoly_sum]
  exact Finset.sum_congr rfl fun k hk => toPoly_mulU (hfs k hk).1

end Finite

end Cslib.Logic.PL.Hitting
