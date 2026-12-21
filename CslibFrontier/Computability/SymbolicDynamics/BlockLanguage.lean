/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.SymbolicDynamics.Basic

/-!
# Factorial and extendable block languages of two-sided subshifts

This module establishes the bijection between two-sided subshifts (`Subshift A`) and factorial
extendable formal languages over `A`, following [Béal and Perrin][BealPerrin1997].

A formal language `L : Language A` is **factorial** (`IsFactorial`) if it is closed under
contiguous factors (infixes `<:+:`) and **extendable** (`IsExtendable`) if every word in `L` can be
prolonged by a symbol on both the left and the right. The finite block language `S.language` of any
subshift `S` is factorial and extendable (`Subshift.isFactorial_language`,
`Subshift.isExtendable_language`), and `S` is recovered by forbidding the complement of its block
language (`Subshift.eq_ofForbidden_compl_language`, `Subshift.ofLanguage_language`). Conversely,
every factorial extendable language `L` is the block language of `Subshift.ofLanguage L`
(`Subshift.language_ofLanguage`).

## Main definitions

* `Cslib.SymbolicDynamics.IsFactorial`: closure of a language under contiguous factors (`<:+:`).
* `Cslib.SymbolicDynamics.IsExtendable`: two-sided prolongability of a language.
* `Cslib.SymbolicDynamics.Subshift.ofLanguage`: the subshift of bi-infinite sequences all of whose
  finite blocks lie in `L`.

## Main results

* `Cslib.SymbolicDynamics.Subshift.isFactorial_language`,
  `Cslib.SymbolicDynamics.Subshift.isExtendable_language`: the block language of a subshift is
  factorial and extendable.
* `Cslib.SymbolicDynamics.Subshift.eq_ofForbidden_compl_language`: every subshift is defined by
  forbidding the complement of its block language.
* `Cslib.SymbolicDynamics.Subshift.ofLanguage_language`,
  `Cslib.SymbolicDynamics.Subshift.language_ofLanguage`: bijection between two-sided subshifts and
  factorial extendable languages.

## References

* [M.-P. Béal and D. Perrin, *Symbolic Dynamics and Finite Automata*][BealPerrin1997]
-/

public section

namespace Cslib.SymbolicDynamics

universe u

variable {A : Type u}

/-! ### Factorial and extendable languages -/

/-- A language is **factorial** if it is closed under taking contiguous factors (infixes). -/
@[expose] def IsFactorial (L : _root_.Language A) : Prop :=
  ∀ ⦃u v : List A⦄, v ∈ L → u <:+: v → u ∈ L

/-- A language is **extendable** (prolongable on both sides) if every word in it can be extended
by a letter on the left and by a letter on the right. -/
@[expose] def IsExtendable (L : _root_.Language A) : Prop :=
  ∀ u ∈ L, (∃ a : A, a :: u ∈ L) ∧ (∃ b : A, u ++ [b] ∈ L)

/-- Every word in an extendable language extends simultaneously on both the left and the right. -/
theorem IsExtendable.exists_cons_append_singleton {L : _root_.Language A}
    (hext : IsExtendable L) {u : List A} (hu : u ∈ L) :
    ∃ a b : A, a :: u ++ [b] ∈ L := by
  obtain ⟨a, ha⟩ := (hext u hu).1
  obtain ⟨b, hb⟩ := (hext (a :: u) ha).2
  exact ⟨a, b, hb⟩

namespace Subshift

/-- The block language of any subshift is factorial. -/
theorem isFactorial_language (S : Subshift A) : IsFactorial S.language :=
  fun _ _ hv huv => S.mem_language_of_infix huv hv

/-- The block language of any subshift is extendable on both sides. -/
theorem isExtendable_language (S : Subshift A) : IsExtendable S.language := by
  rintro u ⟨x, hx, i, hi⟩
  constructor
  · refine ⟨x (i - 1), x, hx, i - 1, ?_⟩
    rw [List.length_cons, Nat.add_comm, block_add, block_one, List.singleton_append,
      Nat.cast_one, sub_add_cancel, hi]
  · refine ⟨x (i + u.length), x, hx, i, ?_⟩
    rw [List.length_append, List.length_singleton, block_add, block_one, hi]

/-- Every subshift is defined by forbidding the complement of its block language. -/
theorem eq_ofForbidden_compl_language (S : Subshift A) :
    S = ofForbidden (S.language)ᶜ := by
  ext x
  rw [mem_ofForbidden, S.mem_iff_forall_block_mem_language]
  constructor
  · intro hx w hw ⟨i, hi⟩
    exact hw (hi ▸ hx i w.length)
  · intro hx i n
    by_contra hnot
    exact hx (block x i n) hnot ⟨i, by rw [length_block]⟩

/-- The subshift consisting of all bi-infinite sequences whose finite blocks all lie in `L`. -/
def ofLanguage (L : _root_.Language A) : Subshift A :=
  ofForbidden Lᶜ

@[simp]
theorem mem_ofLanguage_iff (L : _root_.Language A) (x : ℤ → A) :
    x ∈ ofLanguage L ↔ ∀ (i : ℤ) (n : ℕ), block x i n ∈ L := by
  rw [ofLanguage, mem_ofForbidden]
  constructor
  · intro hx i n
    by_contra hnot
    exact hx (block x i n) hnot ⟨i, by rw [length_block]⟩
  · intro hx w hw ⟨i, hi⟩
    exact hw (hi ▸ hx i w.length)

@[simp]
theorem ofLanguage_language (S : Subshift A) : ofLanguage S.language = S :=
  S.eq_ofForbidden_compl_language.symm

/-- Inductive two-sided extension step for an extendable language: builds nested words
of length `w.length + 2 * n` belonging to `L`, extending `w` by one symbol on each side
at every step. -/
private noncomputable def extChain {L : _root_.Language A} (hext : IsExtendable L)
    (w : List A) (hw : w ∈ L) : ℕ → {u : List A // u ∈ L}
  | 0 => ⟨w, hw⟩
  | n + 1 =>
    let prev := extChain hext w hw n
    let h := hext.exists_cons_append_singleton prev.property
    ⟨h.choose :: prev.val ++ [h.choose_spec.choose], h.choose_spec.choose_spec⟩

private theorem extChain_length {L : _root_.Language A} (hext : IsExtendable L)
    (w : List A) (hw : w ∈ L) :
    ∀ n : ℕ, (extChain hext w hw n).val.length = w.length + 2 * n
  | 0 => by simp [extChain]
  | n + 1 => by
    have ih := extChain_length hext w hw n
    simp only [extChain, List.length_cons, List.length_append, List.length_nil]
    omega

private theorem extChain_getElem_step {L : _root_.Language A} (hext : IsExtendable L)
    (w : List A) (hw : w ∈ L) (n k : ℕ) (hk : k < (extChain hext w hw n).val.length) :
    (extChain hext w hw (n + 1)).val[k + 1]'(by
      rw [extChain_length]; rw [extChain_length] at hk; omega) =
      (extChain hext w hw n).val[k]'hk := by
  simp only [extChain, List.cons_append, List.getElem_cons_succ, List.getElem_append_left hk]

private theorem extChain_getElem_le {L : _root_.Language A} (hext : IsExtendable L)
    (w : List A) (hw : w ∈ L) {m n k : ℕ} (hmn : m ≤ n)
    (hk : k < (extChain hext w hw m).val.length) :
    (extChain hext w hw n).val[k + (n - m)]'(by
      rw [extChain_length]; rw [extChain_length] at hk; omega) =
      (extChain hext w hw m).val[k]'hk := by
  induction n with
  | zero =>
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hmn
    simp
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
    · simp
    · have hle : m ≤ n := Nat.lt_succ_iff.mp hlt
      have hidx : k + (n + 1 - m) = (k + (n - m)) + 1 := by omega
      have hk' : k + (n - m) < (extChain hext w hw n).val.length := by
        rw [extChain_length]; rw [extChain_length] at hk; omega
      simpa only [hidx] using (extChain_getElem_step hext w hw n (k + (n - m)) hk').trans (ih hle)

/-- Every factorial extendable language `L` is the finite block language of `Subshift.ofLanguage L`.
-/
theorem language_ofLanguage {L : _root_.Language A}
    (hfac : IsFactorial L) (hext : IsExtendable L) :
    (ofLanguage L).language = L := by
  ext w
  constructor
  · rintro ⟨x, hx, i, hi⟩
    exact hi ▸ (mem_ofLanguage_iff L x).mp hx i w.length
  · intro hw
    let x : ℤ → A := fun i =>
      let N : ℕ := i.natAbs
      (extChain hext w hw (N + 1)).val[(i + (N + 1 : ℕ)).toNat]'(by
        rw [extChain_length]; omega)
    have hx_agree : ∀ (M : ℕ) (i : ℤ) (hlo : -(M : ℤ) ≤ i) (hhi : i < w.length + M),
        x i = (extChain hext w hw M).val[(i + M).toNat]'(by
          rw [extChain_length]; omega) := by
      intro M i hlo hhi
      dsimp only [x]
      set N : ℕ := i.natAbs
      by_cases hNM : N + 1 ≤ M
      · have h1 := extChain_getElem_le hext w hw hNM
          (k := (i + (N + 1 : ℕ)).toNat) (by rw [extChain_length]; omega)
        have hidx : (i + (N + 1 : ℕ)).toNat + (M - (N + 1)) = (i + M).toNat := by omega
        simpa only [hidx] using h1.symm
      · have hMN : M ≤ N + 1 := by omega
        have h1 := extChain_getElem_le hext w hw hMN
          (k := (i + M).toNat) (by rw [extChain_length]; omega)
        have hidx : (i + M).toNat + (N + 1 - M) = (i + (N + 1 : ℕ)).toNat := by omega
        simpa only [hidx] using h1
    have hx_mem : x ∈ ofLanguage L := by
      rw [mem_ofLanguage_iff]
      intro i n
      set M : ℕ := i.natAbs + n
      set u := (extChain hext w hw M).val
      have hlen : u.length = w.length + 2 * M := extChain_length hext w hw M
      have hstart : (i + M).toNat + n ≤ u.length := by omega
      have hblk : block x i n = (u.drop (i + M).toNat).take n := by
        refine List.ext_getElem (by simp; omega) fun k hk₁ hk₂ => ?_
        rw [length_block] at hk₁
        rw [getElem_block, List.getElem_take, List.getElem_drop,
          hx_agree M (i + k) (by omega) (by omega)]
        congr 1
        omega
      have hinf : (u.drop (i + M).toNat).take n <:+: u :=
        (List.take_prefix n _).isInfix.trans (List.drop_suffix _ u).isInfix
      exact hblk ▸ hfac (extChain hext w hw M).property hinf
    refine ⟨x, hx_mem, 0, ?_⟩
    refine List.ext_getElem (by simp) fun k hk₁ hk₂ => ?_
    rw [length_block] at hk₁
    rw [getElem_block, hx_agree 0 (0 + k) (by omega) (by omega)]
    simp [extChain]

end Subshift

/-! ### Boundary checks -/

-- Two-sided shift invariance is strictly stronger than forward shift invariance: the set of
-- sequences that are `false` on `i ≥ 0` is closed and forward-invariant (`x ∈ S → shift x ∈ S`)
-- but fails backward shift invariance (`shift x ∈ S → x ∈ S`).
private example :
    let S : Set (ℤ → Bool) := {x | ∀ i : ℤ, 0 ≤ i → x i = false}
    (∀ x ∈ S, shift x ∈ S) ∧ ¬ (∀ x, shift x ∈ S → x ∈ S) := by
  intro S
  refine ⟨fun x hx i hi => hx (i + 1) (by omega), fun h => ?_⟩
  let x : ℤ → Bool := fun i => decide (i = 0)
  have hshift : shift x ∈ S := fun i hi => by
    simp only [shift_apply, x, decide_eq_false_iff_not]
    omega
  have hx0 : x 0 = false := h x hshift 0 le_rfl
  simp [x] at hx0

-- Without extendability, a factorial language need not be recovered as `(ofLanguage L).language`:
-- `L = {[], [false]}` is factorial, yet `ofLanguage L` is empty so its block language is `0`.
private example :
    let L : _root_.Language Bool := {w | w = [] ∨ w = [false]}
    IsFactorial L ∧ ¬ IsExtendable L ∧ (Subshift.ofLanguage L).language ≠ L := by
  intro L
  refine ⟨?_, ?_, ?_⟩
  · rintro u v (rfl | rfl) huv
    · exact Or.inl (List.infix_nil.mp huv)
    · rcases List.infix_cons_iff.mp huv with hpre | hnil
      · rcases u with _ | ⟨b, u⟩
        · exact Or.inl rfl
        · rcases List.cons_prefix_cons.mp hpre with ⟨rfl, hu⟩
          exact Or.inr (congrArg (false :: ·) (List.prefix_nil.mp hu))
      · exact Or.inl (List.infix_nil.mp hnil)
  · intro hext
    obtain ⟨b, hb⟩ := (hext [false] (Or.inr rfl)).2
    rcases hb with hb | hb <;> simp at hb
  · intro heq
    have hmem : [] ∈ (Subshift.ofLanguage L).language := heq.symm ▸ Or.inl rfl
    obtain ⟨x, hx, -⟩ := hmem
    have h2 : block x 0 2 ∈ L := (Subshift.mem_ofLanguage_iff L x).mp hx 0 2
    have hlen : (block x 0 2).length = 2 := length_block x 0 2
    rcases h2 with h2 | h2 <;> simp [h2] at hlen

end Cslib.SymbolicDynamics
