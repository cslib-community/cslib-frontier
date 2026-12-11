/-
Copyright (c) 2026 Chris Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.SuffixAutomaton.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Lattice.Nat

/-!
# Linear Size Bounds and Sharpness for Suffix and Factor Automata

This module proves the exact worst-case state and transition bounds for the suffix automaton
(DAWG) and minimal factor automaton of a finite word `w : List α` over any alphabet with decidable
equality (`[BlumerBlumerHausslerEhrenfeuchtChenSeiferas1985]`; `[CrochemoreHancart1997]`, §7):

* **State bounds for the suffix automaton (`EndposState w`):**
  - `|w| + 1 ≤ Fintype.card (EndposState w)` for every word `w`, with exact values `1` on `[]` and
    `2` on singletons `[a]`.
  - `Fintype.card (EndposState w) ≤ 2 * |w| - 1` whenever `2 ≤ |w|`.
  - For `3 ≤ |w|`, equality `Fintype.card (EndposState w) = 2 * |w| - 1` holds only for words of
    the form `a :: List.replicate (|w| - 1) b` with `a ≠ b`
    (`eq_cons_replicate_of_card_endposState_eq`),
    and every such word attains `2 * |w| - 1` for all `2 ≤ |w|` (`card_endposState_extremal`).
* **Transition bounds for the suffix automaton (`dawgTransitions w`):**
  - `(dawgTransitions w).card ≤ 3 * |w| - 4` whenever `3 ≤ |w|`, proved by decomposing active
    transitions into the longest-path spanning tree of size `|Q| - 1` and injecting non-tree
    transitions into nonempty proper suffixes of `w` (`card_dawgTransitions_le`).
  - For pairwise distinct `a, b, c` and `3 ≤ n`, the word `a :: List.replicate (n - 2) b ++ [c]`
    attains exactly `3 * n - 4` active transitions (`card_dawgTransitions_extremal`).
* **Minimal factor automaton state bound (`factorClasses w`):**
  - `factorRightContext w u = {z ∈ w.factors | u ++ z <:+: w}` represents the exact Myhill–Nerode
    left quotient `(factorLang w).leftQuotient u` computably
    (`factorRightContext_eq_iff_leftQuotient_eq`).
  - Whenever `3 ≤ |w|`, `(factorClasses w).card ≤ 2 * |w| - 2` (`card_factorClasses_le`), strictly
    below `2 * |w| - 1` because on extremal words `a :: b^{n-1}` the distinct `endpos` classes of
    `[a, b]` and `[b]` collapse (`factorDFA_not_isReduced_extremal`).

## Main definitions

* `Cslib.Algorithms.Lean.SuffixAutomaton.factorRightContext`: computable finite right factor
  context `{z ∈ w.factors | u ++ z <:+: w}` of `u` in `w`.
* `Cslib.Algorithms.Lean.SuffixAutomaton.factorClasses`: finite set of active Myhill–Nerode
  right-factor equivalence classes of `w`.

## Main results

* `Cslib.Algorithms.Lean.SuffixAutomaton.length_add_one_le_card_endposState`:
  `w.length + 1 ≤ Fintype.card (EndposState w)`.
* `Cslib.Algorithms.Lean.SuffixAutomaton.card_endposState_le` and `card_endposState_extremal`:
  exact `2 * |w| - 1` state bound (`2 ≤ |w|`) and sharpness on `a :: b^{n-1}`.
* `Cslib.Algorithms.Lean.SuffixAutomaton.card_dawgTransitions_le` and
  `card_dawgTransitions_extremal`: exact `3 * |w| - 4` transition bound (`3 ≤ |w|`) and sharpness
  on `a :: b^{n-2} ++ [c]`.
* `Cslib.Algorithms.Lean.SuffixAutomaton.factorRightContext_eq_iff_leftQuotient_eq`,
  `card_factorClasses_le`, and `factorDFA_not_isReduced_extremal`: exact `2 * |w| - 2` bound for
  active states of the minimal factor automaton (`3 ≤ |w|`) and non-minimality witness for
  `factorDFA`.

## References

* [A. Blumer, J. Blumer, D. Haussler, A. Ehrenfeucht, M.-T. Chen, and J. Seiferas, *The smallest
  automaton recognizing the subwords of a text*][BlumerBlumerHausslerEhrenfeuchtChenSeiferas1985].
* [M. Crochemore and C. Hancart, *Automata for Matching Patterns*][CrochemoreHancart1997], §7.
-/

public section

assert_not_exists Real

namespace Cslib.Algorithms.Lean.SuffixAutomaton

variable {α : Type*} [DecidableEq α]

/-! ## Laminar family cardinality bounds -/

/-- A finite family of finite sets is laminar if any two members are either disjoint or nested. -/
private def IsLaminar (ℱ : Finset (Finset ℕ)) : Prop :=
  ∀ A ∈ ℱ, ∀ B ∈ ℱ, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A

private theorem IsLaminar.subset {ℱ₁ ℱ₂ : Finset (Finset ℕ)} (h : IsLaminar ℱ₂) (hsub : ℱ₁ ⊆ ℱ₂) :
    IsLaminar ℱ₁ :=
  fun _ hA _ hB => h _ (hsub hA) _ (hsub hB)

/-- Three-part size bound for a laminar family `ℱ` of nonempty subsets of `S`:
1. `|ℱ| + 1 ≤ 2 * |S|` when `1 ≤ |S|`;
2. `|ℱ| + 2 ≤ 2 * |S|` when `1 ≤ |S|` and `S ∉ ℱ`;
3. `|ℱ| + 3 ≤ 2 * |S|` when `2 ≤ |S|`, `S ∉ ℱ`, and some singleton `{x}` (`x ∈ S`) is missing. -/
private theorem laminar_card_bounds :
    ∀ n : ℕ, ∀ (S : Finset ℕ), S.card = n →
      ∀ (ℱ : Finset (Finset ℕ)),
        (∀ A ∈ ℱ, A.Nonempty ∧ A ⊆ S) →
        IsLaminar ℱ →
        (1 ≤ S.card → ℱ.card + 1 ≤ 2 * S.card) ∧
        (1 ≤ S.card → S ∉ ℱ → ℱ.card + 2 ≤ 2 * S.card) ∧
        (2 ≤ S.card → S ∉ ℱ → (∃ x ∈ S, {x} ∉ ℱ) → ℱ.card + 3 ≤ 2 * S.card) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hSn
    have hproper : ∀ (ℱ : Finset (Finset ℕ)),
        (∀ A ∈ ℱ, A.Nonempty ∧ A ⊆ S) → IsLaminar ℱ → S ∉ ℱ →
        (1 ≤ S.card → ℱ.card + 2 ≤ 2 * S.card) ∧
        (2 ≤ S.card → (∃ x ∈ S, {x} ∉ ℱ) → ℱ.card + 3 ≤ 2 * S.card) := by
      intro ℱ hSub hLam hSnot
      let M : Finset (Finset ℕ) := ℱ.filter fun A => ∀ B ∈ ℱ, A ⊆ B → B = A
      have hM_sub : M ⊆ ℱ := Finset.filter_subset _ _
      have hM_disj : Set.PairwiseDisjoint (M : Set (Finset ℕ)) id := by
        intro A hA B hB hne
        simp only [Finset.mem_coe, M, Finset.mem_filter] at hA hB
        rcases hLam A hA.1 B hB.1 with hd | hAB | hBA
        · exact hd
        · exact absurd (hA.2 B hB.1 hAB).symm hne
        · exact absurd (hB.2 A hA.1 hBA) hne
      have hcover : ∀ B ∈ ℱ, ∃ A ∈ M, B ⊆ A := by
        intro B hB
        have hne : (ℱ.filter (B ⊆ ·)).Nonempty := ⟨B, Finset.mem_filter.mpr ⟨hB, Finset.Subset.rfl⟩⟩
        obtain ⟨A, hA_mem, hA_max⟩ := Finset.exists_max_image (ℱ.filter (B ⊆ ·)) Finset.card hne
        obtain ⟨hA_in, hBA⟩ := Finset.mem_filter.mp hA_mem
        refine ⟨A, Finset.mem_filter.mpr ⟨hA_in, fun C hC hAC => ?_⟩, hBA⟩
        exact (Finset.eq_of_subset_of_card_le hAC
          (hA_max C (Finset.mem_filter.mpr ⟨hC, hBA.trans hAC⟩))).symm
      have hbiUnion : ℱ = M.biUnion fun A => ℱ.filter (· ⊆ A) := by
        ext B
        simp only [Finset.mem_biUnion, Finset.mem_filter]
        exact ⟨fun hB => let ⟨A, hA, hBA⟩ := hcover B hB; ⟨A, hA, hB, hBA⟩,
          fun ⟨_, _, hB, _⟩ => hB⟩
      have hbiUnion_disj :
          Set.PairwiseDisjoint (M : Set (Finset ℕ)) (fun A => ℱ.filter (· ⊆ A)) := by
        intro A₁ hA₁ A₂ hA₂ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro B hB₁ hB₂
        obtain ⟨hB_in, hBA₁⟩ := Finset.mem_filter.mp hB₁
        obtain ⟨_, hBA₂⟩ := Finset.mem_filter.mp hB₂
        obtain ⟨z, hz⟩ := (hSub B hB_in).1
        exact Finset.disjoint_left.mp (hM_disj hA₁ hA₂ hne) (hBA₁ hz) (hBA₂ hz)
      have hℱ_card : ℱ.card = ∑ A ∈ M, (ℱ.filter (· ⊆ A)).card := by
        conv_lhs => rw [hbiUnion]
        exact Finset.card_biUnion hbiUnion_disj
      have hsum_card : ∑ A ∈ M, A.card = (M.biUnion id).card :=
        (Finset.card_biUnion hM_disj).symm
      have hbiUnion_sub : M.biUnion id ⊆ S := by
        intro x hx
        obtain ⟨A, hA, hxA⟩ := Finset.mem_biUnion.mp hx
        exact (hSub A (hM_sub hA)).2 hxA
      have hsum_le_S : ∑ A ∈ M, A.card ≤ S.card := hsum_card ▸ Finset.card_le_card hbiUnion_sub
      have hA_lt {A : Finset ℕ} (hA : A ∈ M) : A.card < n := by
        have hAS : A ⊆ S := (hSub A (hM_sub hA)).2
        have hAne : A ≠ S := fun h => hSnot (h ▸ hM_sub hA)
        exact hSn ▸ Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hAS, hAne⟩)
      have hA_bound {A : Finset ℕ} (hA : A ∈ M) : (ℱ.filter (· ⊆ A)).card + 1 ≤ 2 * A.card := by
        have hA_pos : 1 ≤ A.card := Finset.one_le_card.mpr (hSub A (hM_sub hA)).1
        exact (ih A.card (hA_lt hA) A rfl (ℱ.filter (· ⊆ A))
          (fun B hB => let ⟨hB1, hB2⟩ := Finset.mem_filter.mp hB; ⟨(hSub B hB1).1, hB2⟩)
          (hLam.subset (Finset.filter_subset _ _))).1 hA_pos
      have hsum_bound : ℱ.card + M.card ≤ 2 * ∑ A ∈ M, A.card := by
        have h := Finset.sum_le_sum fun A hA => hA_bound hA
        rw [Finset.sum_add_distrib, Finset.sum_const_nat (fun _ _ => rfl), mul_one, ← hℱ_card,
          ← Finset.mul_sum] at h
        exact h
      refine ⟨fun hS1 => ?_, fun hS2 ⟨x, hxS, hxNot⟩ => ?_⟩
      · rcases Nat.lt_trichotomy M.card 1 with h0 | h1 | hgt
        · have hMe : M = ∅ := Finset.card_eq_zero.mp (by omega)
          rw [hℱ_card, hMe, Finset.sum_empty]
          omega
        · obtain ⟨A, hMA⟩ := Finset.card_eq_one.mp h1
          have hAM : A ∈ M := hMA ▸ Finset.mem_singleton_self A
          have h1A := hA_bound hAM
          have hlt := hA_lt hAM
          rw [hℱ_card, hMA, Finset.sum_singleton]
          omega
        · omega
      · rcases Nat.lt_trichotomy M.card 2 with hlt2 | hM2 | hgt2
        · rcases Nat.eq_zero_or_pos M.card with h0 | hpos
          · have hMe : M = ∅ := Finset.card_eq_zero.mp h0
            rw [hℱ_card, hMe, Finset.sum_empty]
            omega
          · obtain ⟨A, hMA⟩ := Finset.card_eq_one.mp (by omega : M.card = 1)
            have hAM : A ∈ M := hMA ▸ Finset.mem_singleton_self A
            have h1A := hA_bound hAM
            have hlt := hA_lt hAM
            rw [hℱ_card, hMA, Finset.sum_singleton]
            omega
        · by_cases hsum_lt : ∑ A ∈ M, A.card < S.card
          · omega
          · have hsum_eq : (M.biUnion id).card = S.card := by omega
            have hEqS : M.biUnion id = S := Finset.eq_of_subset_of_card_le hbiUnion_sub hsum_eq.ge
            obtain ⟨A₀, hA₀, hxA₀⟩ := Finset.mem_biUnion.mp (hEqS.symm ▸ hxS)
            have hA₀_ge2 : 2 ≤ A₀.card := by
              by_contra hlt
              have hpos : 1 ≤ A₀.card := Finset.one_le_card.mpr (hSub A₀ (hM_sub hA₀)).1
              obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (by omega : A₀.card = 1)
              have hxy : x = y := Finset.mem_singleton.mp (hy ▸ hxA₀)
              exact hxNot (by rw [hxy, ← hy]; exact hM_sub hA₀)
            let ℱ₀ := (ℱ.filter (· ⊆ A₀)).erase A₀
            have hA₀_in : A₀ ∈ ℱ.filter (· ⊆ A₀) :=
              Finset.mem_filter.mpr ⟨hM_sub hA₀, Finset.Subset.rfl⟩
            have hℱ₀_bound : ℱ₀.card + 3 ≤ 2 * A₀.card :=
              (ih A₀.card (hA_lt hA₀) A₀ rfl ℱ₀
                (fun B hB =>
                  let ⟨_, hB'⟩ := Finset.mem_erase.mp hB
                  let ⟨hB1, hB2⟩ := Finset.mem_filter.mp hB'
                  ⟨(hSub B hB1).1, hB2⟩)
                (hLam.subset ((Finset.erase_subset _ _).trans (Finset.filter_subset _ _)))).2.2
                hA₀_ge2 (Finset.notMem_erase A₀ _)
                ⟨x, hxA₀, fun h => hxNot (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).1⟩
            have hA₀_tight : (ℱ.filter (· ⊆ A₀)).card + 2 ≤ 2 * A₀.card := by
              have hce : ℱ₀.card + 1 = (ℱ.filter (· ⊆ A₀)).card := Finset.card_erase_add_one hA₀_in
              omega
            have hrest : ∑ A ∈ M.erase A₀, ((ℱ.filter (· ⊆ A)).card + 1) ≤
                ∑ A ∈ M.erase A₀, (2 * A.card) :=
              Finset.sum_le_sum fun A hA => hA_bound (Finset.mem_of_mem_erase hA)
            rw [Finset.sum_add_distrib, Finset.sum_const_nat (fun _ _ => rfl), mul_one,
              Finset.card_erase_of_mem hA₀] at hrest
            have hsplitℱ := Finset.add_sum_erase M (fun A => (ℱ.filter (· ⊆ A)).card) hA₀
            have hsplitS := Finset.add_sum_erase M (fun A => 2 * A.card) hA₀
            simp only [← Finset.mul_sum] at hrest hsplitS
            omega
        · omega
    intro ℱ hSub hLam
    refine ⟨fun hS1 => ?_, fun hS1 hSnot => (hproper ℱ hSub hLam hSnot).1 hS1,
      fun hS2 hSnot hmiss => (hproper ℱ hSub hLam hSnot).2 hS2 hmiss⟩
    by_cases hSin : S ∈ ℱ
    · have h2 := (hproper (ℱ.erase S)
        (fun A hA => hSub A (Finset.mem_of_mem_erase hA))
        (hLam.subset (Finset.erase_subset _ _))
        (Finset.notMem_erase S ℱ)).1 hS1
      have hce := Finset.card_erase_add_one hSin
      omega
    · have h2 := (hproper ℱ hSub hLam hSin).1 hS1
      omega

/-! ## Basic and lower state bounds -/

private theorem card_endposState_eq_card_endposClasses (w : List α) :
    Fintype.card (EndposState w) = (endposClasses w).card :=
  Fintype.card_coe (endposClasses w)

theorem card_endposState_nil : Fintype.card (EndposState ([] : List α)) = 1 := by
  rw [card_endposState_eq_card_endposClasses]
  have h : endposClasses ([] : List α) = {{0}} := by
    ext E
    simp only [mem_endposClasses_iff, List.infix_nil, Finset.mem_singleton]
    constructor
    · rintro ⟨_, rfl, rfl⟩
      ext i
      simp
    · rintro rfl
      refine ⟨[], rfl, ?_⟩
      ext i
      simp
  rw [h, Finset.card_singleton]

theorem card_endposState_singleton (a : α) : Fintype.card (EndposState [a]) = 2 := by
  rw [card_endposState_eq_card_endposClasses]
  have h : endposClasses [a] = {{0, 1}, {1}} := by
    ext E
    simp only [mem_endposClasses_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hu_cases : u = [] ∨ u = [a] := by
        obtain ⟨x, y, hxy⟩ := hu
        cases x with
        | nil =>
          cases u with
          | nil => exact Or.inl rfl
          | cons b u' =>
            simp only [List.nil_append, List.cons_append, List.cons.injEq] at hxy
            obtain ⟨hba, hnil⟩ := hxy
            exact Or.inr (by rw [hba, (List.append_eq_nil_iff.mp hnil).1])
        | cons _ x' =>
          simp only [List.cons_append, List.cons.injEq] at hxy
          exact Or.inl (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp hxy.2).1).2
      rcases hu_cases with rfl | rfl
      · left
        ext i
        simp only [mem_endpos_iff, List.length_singleton, List.nil_suffix, and_true,
          Finset.mem_insert, Finset.mem_singleton]
        omega
      · right
        ext i
        simp only [mem_endpos_iff, List.length_singleton, Finset.mem_singleton]
        constructor
        · rintro ⟨hi, hsuf⟩
          have := hsuf.length_le
          rw [List.length_take_of_le hi, List.length_singleton] at this
          omega
        · rintro rfl
          exact ⟨le_rfl, List.suffix_rfl⟩
    · rintro (rfl | rfl)
      · refine ⟨[], List.nil_infix, ?_⟩
        ext i
        simp only [mem_endpos_iff, List.length_singleton, List.nil_suffix, and_true,
          Finset.mem_insert, Finset.mem_singleton]
        omega
      · refine ⟨[a], List.infix_rfl, ?_⟩
        ext i
        simp only [mem_endpos_iff, List.length_singleton, Finset.mem_singleton]
        constructor
        · rintro ⟨hi, hsuf⟩
          have := hsuf.length_le
          rw [List.length_take_of_le hi, List.length_singleton] at this
          omega
        · rintro rfl
          exact ⟨le_rfl, List.suffix_rfl⟩
  rw [h, Finset.card_pair]
  intro heq
  have h0 : (0 : ℕ) ∈ ({0, 1} : Finset ℕ) := by simp
  rw [heq] at h0
  simp at h0

/-- Lower bound: the suffix automaton of `w` has at least `|w| + 1` active states (the `|w| + 1`
prefixes `w.take k` have distinct minimum end positions `k`). -/
theorem length_add_one_le_card_endposState (w : List α) :
    w.length + 1 ≤ Fintype.card (EndposState w) := by
  rw [card_endposState_eq_card_endposClasses]
  have hinj : Set.InjOn (fun k => endpos w (w.take k)) (Finset.range (w.length + 1) : Set ℕ) := by
    intro k₁ hk₁ k₂ hk₂ heq
    dsimp only at heq
    have hk₁' : k₁ ≤ w.length := Nat.le_of_lt_succ (Finset.mem_range.mp hk₁)
    have hk₂' : k₂ ≤ w.length := Nat.le_of_lt_succ (Finset.mem_range.mp hk₂)
    have h12 : k₁ ≤ k₂ := by
      have hm : k₂ ∈ endpos w (w.take k₁) := heq ▸ mem_endpos_take_self w hk₂'
      have := le_of_mem_endpos hm
      rwa [List.length_take_of_le hk₁'] at this
    have h21 : k₂ ≤ k₁ := by
      have hm : k₁ ∈ endpos w (w.take k₂) := heq.symm ▸ mem_endpos_take_self w hk₁'
      have := le_of_mem_endpos hm
      rwa [List.length_take_of_le hk₂'] at this
    omega
  have hsub : (Finset.range (w.length + 1)).image (fun k => endpos w (w.take k)) ⊆
      endposClasses w := by
    intro E hE
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hE
    exact endpos_mem_endposClasses w (List.take_prefix k w).isInfix
  calc w.length + 1
      = (Finset.range (w.length + 1)).card := (Finset.card_range _).symm
    _ = ((Finset.range (w.length + 1)).image (fun k => endpos w (w.take k))).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (endposClasses w).card := Finset.card_le_card hsub

/-! ## Upper state bound (`≤ 2|w| - 1`) and extremal characterization -/

private theorem mem_endpos_singleton_iff {w : List α} {c : α} {i : ℕ} :
    i ∈ endpos w [c] ↔ 1 ≤ i ∧ i ≤ w.length ∧ ∃ h : i - 1 < w.length, w[i - 1]'h = c := by
  rw [mem_endpos_iff]
  constructor
  · rintro ⟨hi, hsuf⟩
    have h1 : 1 ≤ i := by
      have := hsuf.length_le
      rw [List.length_take_of_le hi, List.length_singleton] at this
      exact this
    have hlt : i - 1 < w.length := by omega
    have htake : w.take i = w.take (i - 1) ++ [w[i - 1]'hlt] := by
      conv_lhs => rw [← Nat.sub_add_cancel h1]
      rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some]
    rw [htake] at hsuf
    obtain ⟨s, hs⟩ := hsuf
    have hlast := congrArg (fun l : List α => l[l.length - 1]?) hs
    have hlen : (s ++ [c]).length = (w.take (i - 1) ++ [w[i - 1]'hlt]).length :=
      congrArg List.length hs
    simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel,
      List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero,
      Option.some.injEq] at hlast
    exact ⟨h1, hi, hlt, hlast.symm⟩
  · rintro ⟨h1, hi, hlt, hc⟩
    refine ⟨hi, ?_⟩
    have htake : w.take i = w.take (i - 1) ++ [c] := by
      conv_lhs => rw [← Nat.sub_add_cancel h1]
      rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some, hc]
    rw [htake]
    exact List.suffix_append _ _

private theorem card_endposClasses_replicate (n : ℕ) (a : α) :
    (endposClasses (List.replicate n a)).card ≤ n + 1 := by
  have hsub : endposClasses (List.replicate n a) ⊆
      (Finset.range (n + 1)).image (fun k => endpos (List.replicate n a) (List.replicate k a)) := by
    intro E hE
    obtain ⟨u, hu, rfl⟩ := mem_endposClasses_iff.mp hE
    have hu_eq : u = List.replicate u.length a :=
      List.eq_replicate_iff.mpr ⟨rfl, fun x hx =>
        List.eq_of_mem_replicate (hu.subset hx)⟩
    have hlen : u.length ≤ n := by simpa only [List.length_replicate] using hu.length_le
    exact Finset.mem_image.mpr ⟨u.length, Finset.mem_range.mpr (Nat.lt_succ_of_le hlen),
      congrArg _ hu_eq.symm⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by rw [Finset.card_range]))

/-- Letter-partition laminar bound: if `ℱ' = (endposClasses w).erase (endpos w [])`, then
`ℱ'.card + w.toFinset.card ≤ 2 * w.length`. -/
private theorem card_erase_root_add_alphabet_le (w : List α) :
    ((endposClasses w).erase (endpos w [])).card + w.toFinset.card ≤ 2 * w.length := by
  let ℱ' := (endposClasses w).erase (endpos w [])
  let P (c : α) : Finset ℕ := endpos w [c]
  have hP_disj : Set.PairwiseDisjoint (w.toFinset : Set α) P := by
    intro c₁ _ c₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro i h₁ h₂
    obtain ⟨_, _, hlt₁, heq₁⟩ := mem_endpos_singleton_iff.mp h₁
    obtain ⟨_, _, hlt₂, heq₂⟩ := mem_endpos_singleton_iff.mp h₂
    exact hne (heq₁.symm.trans heq₂)
  have hP_union : w.toFinset.biUnion P = Finset.Icc 1 w.length := by
    ext i
    simp only [Finset.mem_biUnion, List.mem_toFinset, Finset.mem_Icc, P, mem_endpos_singleton_iff]
    constructor
    · rintro ⟨_, _, h1, hi, _, _⟩
      exact ⟨h1, hi⟩
    · rintro ⟨h1, hi⟩
      have hlt : i - 1 < w.length := by omega
      exact ⟨w[i - 1]'hlt, List.getElem_mem hlt, h1, hi, hlt, rfl⟩
  have hP_sum : ∑ c ∈ w.toFinset, (P c).card = w.length := by
    rw [← Finset.card_biUnion hP_disj, hP_union, Nat.card_Icc]
    omega
  have hℱ'_cover : ℱ' = w.toFinset.biUnion fun c => ℱ'.filter (· ⊆ P c) := by
    ext E
    simp only [Finset.mem_biUnion, List.mem_toFinset, Finset.mem_filter]
    refine ⟨fun hE => ?_, fun ⟨_, _, hE, _⟩ => hE⟩
    obtain ⟨hEne, hEin⟩ := Finset.mem_erase.mp hE
    obtain ⟨u, hu, rfl⟩ := mem_endposClasses_iff.mp hEin
    have hune : u ≠ [] := fun h0 => hEne (by rw [h0])
    let c := u.getLast hune
    have hcmem : c ∈ w := hu.subset (List.getLast_mem hune)
    have hcsuf : [c] <:+ u := ⟨u.dropLast, List.dropLast_append_getLast hune⟩
    exact ⟨c, hcmem, hE, endpos_subset_of_suffix hcsuf⟩
  have hℱ'_disj : Set.PairwiseDisjoint (w.toFinset : Set α) (fun c => ℱ'.filter (· ⊆ P c)) := by
    intro c₁ hc₁ c₂ hc₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro E hE₁ hE₂
    obtain ⟨hE_in, hEP₁⟩ := Finset.mem_filter.mp hE₁
    obtain ⟨_, hEP₂⟩ := Finset.mem_filter.mp hE₂
    obtain ⟨i, hi⟩ := nonempty_of_mem_endposClasses (Finset.mem_of_mem_erase hE_in)
    exact Finset.disjoint_left.mp (hP_disj hc₁ hc₂ hne) (hEP₁ hi) (hEP₂ hi)
  have hℱ'_card : ℱ'.card = ∑ c ∈ w.toFinset, (ℱ'.filter (· ⊆ P c)).card := by
    conv_lhs => rw [hℱ'_cover]
    exact Finset.card_biUnion hℱ'_disj
  have hlam : IsLaminar ℱ' := fun _ hA _ hB =>
    endpos_laminar (Finset.mem_of_mem_erase hA) (Finset.mem_of_mem_erase hB)
  have hstep : ∑ c ∈ w.toFinset, ((ℱ'.filter (· ⊆ P c)).card + 1) ≤
      ∑ c ∈ w.toFinset, (2 * (P c).card) := by
    refine Finset.sum_le_sum fun c hc => ?_
    have hc_pos : 1 ≤ (P c).card := by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hc)
      exact Finset.one_le_card.mpr
        ⟨i + 1, mem_endpos_singleton_iff.mpr ⟨by omega, hi, by omega, by simp⟩⟩
    exact (laminar_card_bounds (P c).card (P c) rfl (ℱ'.filter (· ⊆ P c))
      (fun A hA => let ⟨hA1, hA2⟩ := Finset.mem_filter.mp hA
        ⟨nonempty_of_mem_endposClasses (Finset.mem_of_mem_erase hA1), hA2⟩)
      (hlam.subset (Finset.filter_subset _ _))).1 hc_pos
  rw [Finset.sum_add_distrib, Finset.sum_const_nat (fun _ _ => rfl), mul_one, ← hℱ'_card,
    ← Finset.mul_sum, hP_sum] at hstep
  exact hstep

/-- **Linear state upper bound for the suffix automaton**
(`[BlumerBlumerHausslerEhrenfeuchtChenSeiferas1985]`; `[CrochemoreHancart1997]`, §7):
for every word `w` of length `≥ 2`, the suffix automaton has at most `2 * |w| - 1` active states. -/
theorem card_endposState_le {w : List α} (hw : 2 ≤ w.length) :
    Fintype.card (EndposState w) ≤ 2 * w.length - 1 := by
  rw [card_endposState_eq_card_endposClasses]
  have hroot : endpos w [] ∈ endposClasses w := endpos_mem_endposClasses w List.nil_infix
  have hce : ((endposClasses w).erase (endpos w [])).card + 1 = (endposClasses w).card :=
    Finset.card_erase_add_one hroot
  have hbound := card_erase_root_add_alphabet_le w
  rcases Nat.lt_or_ge w.toFinset.card 2 with hlt | hge
  · have hpos : 0 < w.length := by omega
    have hne : w.toFinset.Nonempty :=
      ⟨w[0], List.mem_toFinset.mpr (List.getElem_mem hpos)⟩
    have h1 : w.toFinset.card = 1 := by
      have := Finset.one_le_card.mpr hne; omega
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
    have hw_rep : w = List.replicate w.length a :=
      List.eq_replicate_iff.mpr ⟨rfl, fun x hx =>
        Finset.mem_singleton.mp (ha ▸ List.mem_toFinset.mpr hx)⟩
    have hrep := card_endposClasses_replicate w.length a
    rw [← hw_rep] at hrep
    omega
  · omega

/-- **Extremal classification**: for `3 ≤ |w|`, attaining the maximum `2 * |w| - 1` active states
forces `w = a :: List.replicate (|w| - 1) b` for two distinct letters `a ≠ b`. -/
theorem eq_cons_replicate_of_card_endposState_eq {w : List α} (hw : 3 ≤ w.length)
    (hcard : Fintype.card (EndposState w) = 2 * w.length - 1) :
    ∃ a b : α, a ≠ b ∧ w = a :: List.replicate (w.length - 1) b := by
  rw [card_endposState_eq_card_endposClasses] at hcard
  let ℱ' := (endposClasses w).erase (endpos w [])
  have hroot : endpos w [] ∈ endposClasses w := endpos_mem_endposClasses w List.nil_infix
  have hce : ℱ'.card + 1 = (endposClasses w).card := Finset.card_erase_add_one hroot
  have hℱ'_card : ℱ'.card = 2 * w.length - 2 := by omega
  have hbound : ℱ'.card + w.toFinset.card ≤ 2 * w.length := card_erase_root_add_alphabet_le w
  have halph_le : w.toFinset.card ≤ 2 := by omega
  have hw0_pos : 0 < w.length := by omega
  let a : α := w[0]
  have ha_mem : a ∈ w.toFinset := List.mem_toFinset.mpr (List.getElem_mem hw0_pos)
  have halph_eq : w.toFinset.card = 2 := by
    by_contra hne
    have h1 : w.toFinset.card = 1 := by
      have := Finset.one_le_card.mpr ⟨a, ha_mem⟩; omega
    obtain ⟨c, hc⟩ := Finset.card_eq_one.mp h1
    have hw_rep : w = List.replicate w.length c :=
      List.eq_replicate_iff.mpr ⟨rfl, fun x hx =>
        Finset.mem_singleton.mp (hc ▸ List.mem_toFinset.mpr hx)⟩
    have hrep := card_endposClasses_replicate w.length c
    rw [← hw_rep] at hrep
    omega
  obtain ⟨b, hb_mem, hab⟩ : ∃ b ∈ w.toFinset, a ≠ b := by
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < w.toFinset.card)
    by_cases hax : a = x
    · exact ⟨y, hy, hax ▸ hxy⟩
    · exact ⟨x, hx, hax⟩
  have htoFinset_eq : w.toFinset = {a, b} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact ha_mem
      · exact Finset.mem_singleton.mp hx' ▸ hb_mem
    · rw [Finset.card_pair hab, halph_eq]
  -- Every set in `ℱ'` is a nonempty subset of `S = Icc 1 w.length`, and `S ∉ ℱ'`.
  let S := Finset.Icc 1 w.length
  have hS_card : S.card = w.length := by simp [S]
  have hSub : ∀ E ∈ ℱ', E.Nonempty ∧ E ⊆ S := by
    intro E hE
    obtain ⟨hEne, hEin⟩ := Finset.mem_erase.mp hE
    refine ⟨nonempty_of_mem_endposClasses hEin, fun i hi => ?_⟩
    obtain ⟨u, _, rfl⟩ := mem_endposClasses_iff.mp hEin
    have hi_le : i ≤ w.length := (mem_endpos_iff.mp hi).1
    have hi_ne0 : i ≠ 0 := fun h0 => by
      have hu0 : u = [] := zero_mem_endpos_iff.mp (h0 ▸ hi)
      exact hEne (by rw [hu0])
    exact Finset.mem_Icc.mpr ⟨by omega, hi_le⟩
  have hSnot : S ∉ ℱ' := by
    intro hSin
    obtain ⟨_, hEin⟩ := Finset.mem_erase.mp hSin
    obtain ⟨u, _, huS⟩ := mem_endposClasses_iff.mp hEin
    have h1u : 1 ∈ endpos w u := huS.symm ▸ Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    have hule : u.length ≤ 1 := le_of_mem_endpos h1u
    have hune : u ≠ [] := fun h0 => by
      have h0S : 0 ∈ S := huS ▸ (h0 ▸ zero_mem_endpos_iff.mpr rfl)
      simp [S] at h0S
    have hu_eq : u = [a] := by
      cases u with
      | nil => exact absurd rfl hune
      | cons c u' =>
        obtain rfl : u' = [] := List.eq_nil_of_length_eq_zero
          (by simp only [List.length_cons] at hule; omega)
        obtain ⟨_, _, _, hc⟩ := mem_endpos_singleton_iff.mp h1u
        exact congrArg (· :: []) hc.symm
    have hbm : b ∈ w := List.mem_toFinset.mp hb_mem
    obtain ⟨j, hj, hjb⟩ := List.mem_iff_getElem.mp hbm
    have hj1 : j + 1 ∈ endpos w [a] := hu_eq ▸ huS.symm ▸ Finset.mem_Icc.mpr ⟨by omega, hj⟩
    obtain ⟨_, _, _, hja⟩ := mem_endpos_singleton_iff.mp hj1
    exact hab (hja.symm.trans (by simpa using hjb))
  -- By part 3 of `laminar_card_bounds`, `{1} ∈ ℱ'`, so `a` occurs only at index `0`.
  have h1_in : ({1} : Finset ℕ) ∈ ℱ' := by
    by_contra hnot
    have h3 := (laminar_card_bounds w.length S hS_card ℱ' hSub
      (fun _ hA _ hB =>
        endpos_laminar (Finset.mem_of_mem_erase hA) (Finset.mem_of_mem_erase hB))).2.2
      (by omega) hSnot ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, hnot⟩
    omega
  obtain ⟨_, h1_in'⟩ := Finset.mem_erase.mp h1_in
  obtain ⟨u₁, _, hu₁⟩ := mem_endposClasses_iff.mp h1_in'
  have hu₁_eq : u₁ = [a] := by
    have h1m : 1 ∈ endpos w u₁ := hu₁.symm ▸ Finset.mem_singleton_self 1
    have hle : u₁.length ≤ 1 := le_of_mem_endpos h1m
    have hne : u₁ ≠ [] := fun h0 => by
      have h0m : (0 : ℕ) ∈ ({1} : Finset ℕ) := hu₁ ▸ (h0 ▸ zero_mem_endpos_iff.mpr rfl)
      simp at h0m
    cases u₁ with
    | nil => exact absurd rfl hne
    | cons c u' =>
      obtain rfl : u' = [] := List.eq_nil_of_length_eq_zero
        (by simp only [List.length_cons] at hle; omega)
      obtain ⟨_, _, _, hc⟩ := mem_endpos_singleton_iff.mp h1m
      exact congrArg (· :: []) hc.symm
  have hendpos_a : endpos w [a] = {1} := hu₁_eq ▸ hu₁
  refine ⟨a, b, hab, ?_⟩
  refine List.ext_getElem (by simp only [List.length_cons, List.length_replicate]; omega)
    fun j hj1 hj2 => ?_
  cases j with
  | zero => rfl
  | succ k =>
    simp only [List.getElem_cons_succ, List.getElem_replicate]
    have hmem : w[k + 1]'hj1 ∈ ({a, b} : Finset α) :=
      htoFinset_eq ▸ List.mem_toFinset.mpr (List.getElem_mem hj1)
    rcases Finset.mem_insert.mp hmem with ha' | hb'
    · exfalso
      have hk2 : k + 2 ∈ endpos w [a] :=
        mem_endpos_singleton_iff.mpr ⟨by omega, hj1, by omega, by simpa using ha'⟩
      rw [hendpos_a, Finset.mem_singleton] at hk2
      omega
    · exact Finset.mem_singleton.mp hb'

/-! ## Sharpness of `2 * n - 1` states on `a :: b^{n-1}` -/

/-- If `a` does not occur in `t` and `u` is a prefix of `t`, then `a :: u` occurs in `a :: t`
uniquely at its leading position `u.length + 1`. -/
private theorem endpos_cons_of_notMem_tail {a : α} {t u : List α}
    (ha : a ∉ t) (hu : u <+: t) :
    endpos (a :: t) (a :: u) = {u.length + 1} := by
  ext i
  rw [mem_endpos_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨hi, hsuf⟩
    obtain ⟨s, hs⟩ := hsuf
    cases s with
    | nil =>
      have := congrArg List.length hs
      rw [List.nil_append, List.length_cons, List.length_take_of_le hi] at this
      exact this.symm
    | cons x s' =>
      exfalso
      have hidx : (x :: s').length < ((a :: t).take i).length := by
        rw [← hs]
        simp only [List.length_append, List.length_cons]
        omega
      have hget := congrArg (fun l : List α => l[(x :: s').length]?) hs
      rw [List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero,
        List.getElem?_take_of_lt (by rw [List.length_take_of_le hi] at hidx; exact hidx)] at hget
      have hlt : (x :: s').length < (a :: t).length := by
        rw [List.length_take_of_le hi] at hidx
        omega
      rw [List.getElem?_eq_getElem hlt] at hget
      have hlt_t : s'.length < t.length := by
        simp only [List.length_cons] at hlt
        omega
      have ha_eq : a = t[s'.length]'hlt_t := by
        have h1 : (a :: t)[(x :: s').length]'hlt = t[s'.length]'hlt_t := by
          simp only [List.length_cons, List.getElem_cons_succ]
        exact (Option.some.inj hget).trans h1
      exact ha (ha_eq ▸ List.getElem_mem hlt_t)
  · rintro rfl
    have hle : u.length ≤ t.length := hu.length_le
    refine ⟨by simp only [List.length_cons]; omega, ?_⟩
    rw [List.take_succ_cons, ← List.prefix_iff_eq_take.mp hu]

private theorem endpos_cons_replicate_head {a b : α} (hab : a ≠ b) (m : ℕ) {k : ℕ} (hk : k ≤ m) :
    endpos (a :: List.replicate m b) (a :: List.replicate k b) = {k + 1} := by
  have ha : a ∉ List.replicate m b := fun h => hab (List.eq_of_mem_replicate h)
  have hu : List.replicate k b <+: List.replicate m b :=
    ⟨List.replicate (m - k) b, by rw [← List.replicate_add, Nat.add_sub_of_le hk]⟩
  simpa only [List.cons_append, List.length_replicate] using endpos_cons_of_notMem_tail ha hu

private theorem endpos_cons_replicate_tail {a b : α} (hab : a ≠ b) (m : ℕ) {k : ℕ}
    (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    endpos (a :: List.replicate m b) (List.replicate k b) = Finset.Icc (k + 1) (m + 1) := by
  let w := a :: List.replicate m b
  ext i
  rw [mem_endpos_iff, Finset.mem_Icc]
  constructor
  · rintro ⟨hi, hsuf⟩
    have hi_le : i ≤ m + 1 := by simpa [w] using hi
    have hki : k ≤ i := by
      have := hsuf.length_le
      rw [List.length_take_of_le hi, List.length_replicate] at this
      exact this
    refine ⟨?_, hi_le⟩
    by_contra hlt
    have hik : i = k := by omega
    subst i
    have htake : w.take k = a :: List.replicate (k - 1) b := by
      cases k with
      | zero => omega
      | succ r =>
        simp [w, List.take_succ_cons, List.take_replicate, Nat.min_eq_left (by omega : r ≤ m)]
    have heq : List.replicate k b = w.take k :=
      hsuf.eq_of_length (by rw [List.length_replicate, List.length_take_of_le hi])
    rw [htake] at heq
    have h0 := congrArg List.head? heq
    cases k with
    | zero => omega
    | succ r =>
      simp only [List.replicate_succ, List.head?_cons, Option.some.injEq] at h0
      exact hab h0.symm
  · rintro ⟨hk1_le, him⟩
    have hi_le : i ≤ w.length := by
      simp only [w, List.length_cons, List.length_replicate]; omega
    refine ⟨hi_le, ?_⟩
    have htake : w.take i = a :: List.replicate (i - 1) b := by
      cases i with
      | zero => omega
      | succ r =>
        simp [w, List.take_succ_cons, List.take_replicate, Nat.min_eq_left (by omega : r ≤ m)]
    rw [htake]
    refine ⟨a :: List.replicate (i - 1 - k) b, ?_⟩
    rw [List.cons_append, ← List.replicate_add, show i - 1 - k + k = i - 1 by omega]

/-- **Sharpness of `2 * n - 1` active states**
(`[BlumerBlumerHausslerEhrenfeuchtChenSeiferas1985]`; `[CrochemoreHancart1997]`, §7):
for `2 ≤ n` and distinct letters `a ≠ b`, the word `a :: List.replicate (n - 1) b` has length `n`
and exactly `2 * n - 1` active DAWG states. -/
theorem card_endposState_extremal {a b : α} (hab : a ≠ b) {n : ℕ} (hn : 2 ≤ n) :
    Fintype.card (EndposState (a :: List.replicate (n - 1) b)) = 2 * n - 1 := by
  let m := n - 1
  let w := a :: List.replicate m b
  have hwlen : w.length = n := by
    simp only [w, m, List.length_cons, List.length_replicate]; omega
  apply le_antisymm
  · calc Fintype.card (EndposState w)
        ≤ 2 * w.length - 1 := card_endposState_le (by omega)
      _ = 2 * n - 1 := by rw [hwlen]
  · rw [card_endposState_eq_card_endposClasses]
    let A : Finset (Finset ℕ) := {Finset.range (n + 1)}
    let B : Finset (Finset ℕ) := (Finset.range n).image fun k => ({k + 1} : Finset ℕ)
    let C : Finset (Finset ℕ) := (Finset.Icc 1 (m - 1)).image fun k => Finset.Icc (k + 1) n
    have hA_sub : A ⊆ endposClasses w := by
      intro E hE
      rw [Finset.mem_singleton.mp hE, ← hwlen, ← endpos_nil w]
      exact endpos_mem_endposClasses w List.nil_infix
    have hB_sub : B ⊆ endposClasses w := by
      intro E hE
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hE
      have hkm : k ≤ m := by rw [Finset.mem_range] at hk; omega
      rw [← endpos_cons_replicate_head hab m hkm]
      refine endpos_mem_endposClasses w ⟨[], List.replicate (m - k) b, ?_⟩
      simp [w, show k + (m - k) = m by omega]
    have hC_sub : C ⊆ endposClasses w := by
      intro E hE
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hE
      obtain ⟨hk1, hkm⟩ := Finset.mem_Icc.mp hk
      have hmn : m + 1 = n := by omega
      rw [← hmn, ← endpos_cons_replicate_tail hab m hk1 (by omega)]
      refine endpos_mem_endposClasses w ⟨[a], List.replicate (m - k) b, ?_⟩
      simp [w, show k + (m - k) = m by omega]
    have hAB : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro E hEA hEB
      rw [Finset.mem_singleton.mp hEA] at hEB
      obtain ⟨k, _, heq⟩ := Finset.mem_image.mp hEB
      have h0 : (0 : ℕ) ∈ ({k + 1} : Finset ℕ) := heq ▸ Finset.mem_range.mpr (Nat.succ_pos n)
      simp at h0
    have hAC : Disjoint A C := by
      rw [Finset.disjoint_left]
      intro E hEA hEC
      rw [Finset.mem_singleton.mp hEA] at hEC
      obtain ⟨k, _, heq⟩ := Finset.mem_image.mp hEC
      have h0 : (0 : ℕ) ∈ Finset.Icc (k + 1) n := heq ▸ Finset.mem_range.mpr (Nat.succ_pos n)
      simp at h0
    have hBC : Disjoint B C := by
      rw [Finset.disjoint_left]
      intro E hEB hEC
      obtain ⟨k₁, _, rfl⟩ := Finset.mem_image.mp hEB
      obtain ⟨k₂, hk₂, heq⟩ := Finset.mem_image.mp hEC
      obtain ⟨_, hk₂_le⟩ := Finset.mem_Icc.mp hk₂
      have hcard := congrArg Finset.card heq
      rw [Nat.card_Icc, Finset.card_singleton] at hcard
      omega
    have hA_card : A.card = 1 := Finset.card_singleton _
    have hB_card : B.card = n := by
      rw [Finset.card_image_of_injective _ (fun x y h => by simpa using h), Finset.card_range]
    have hC_card : C.card = n - 2 := by
      rw [Finset.card_image_of_injOn, Nat.card_Icc]
      · omega
      · intro x hx y hy hxy
        have hx' := Finset.mem_Icc.mp hx
        have hy' := Finset.mem_Icc.mp hy
        have hcard := congrArg Finset.card hxy
        rw [Nat.card_Icc, Nat.card_Icc] at hcard
        omega
    have htot : (A ∪ B ∪ C).card = 2 * n - 1 := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩),
        Finset.card_union_of_disjoint hAB, hA_card, hB_card, hC_card]
      omega
    exact htot ▸ Finset.card_le_card
      (Finset.union_subset (Finset.union_subset hA_sub hB_sub) hC_sub)

/-! ## Transition upper bound (`≤ 3|w| - 4`) via longest-path spanning tree -/

/-- Parent state of a non-root active state `q` in the longest-path spanning tree of the DAWG. -/
private def parentState (w : List α) (q : EndposState w) : EndposState w :=
  ⟨endpos w (longestWord w q).dropLast,
    endpos_mem_endposClasses w ((List.dropLast_prefix _).isInfix.trans (longestWord_isInfix w q))⟩

private def treeEdge (w : List α) (q : EndposState w) (hq : q ≠ rootState w) :
    EndposState w × α × EndposState w :=
  (parentState w q, (longestWord w q).getLast (longestWord_ne_nil_of_ne_root hq), q)

private def treeEdges (w : List α) : Finset (EndposState w × α × EndposState w) :=
  ((Finset.univ : Finset (EndposState w)).erase (rootState w)).attach.image fun ⟨q, hq⟩ =>
    treeEdge w q (Finset.ne_of_mem_erase hq)

private theorem mem_treeEdges_iff {w : List α} {p q : EndposState w} {a : α}
    (htr : (p, a, q) ∈ dawgTransitions w) :
    (p, a, q) ∈ treeEdges w ↔ longestWord w p ++ [a] = longestWord w q := by
  have hstep : stepState w p a = some q := mem_dawgTransitions_iff.mp htr
  constructor
  · intro hmem
    obtain ⟨⟨q', hq'⟩, _, heq⟩ := Finset.mem_image.mp hmem
    simp only [treeEdge, Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl, rfl⟩ := heq
    have hne := longestWord_ne_nil_of_ne_root (Finset.ne_of_mem_erase hq')
    have hsplit := List.dropLast_append_getLast hne
    have hlong := eq_longestWord_of_append_eq hsplit
    exact (congrArg (· ++ [_]) hlong.symm).trans hsplit
  · intro hlong
    have hqne : q ≠ rootState w := by
      intro h0
      have := congrArg List.length hlong
      rw [h0, longestWord_rootState, List.length_append, List.length_singleton,
        List.length_nil] at this
      omega
    have hq_erase : q ∈ (Finset.univ : Finset (EndposState w)).erase (rootState w) :=
      Finset.mem_erase.mpr ⟨hqne, Finset.mem_univ q⟩
    refine Finset.mem_image.mpr ⟨⟨q, hq_erase⟩, Finset.mem_attach _ _, ?_⟩
    simp only [treeEdge, Prod.mk.injEq, and_true]
    have hne := longestWord_ne_nil_of_ne_root hqne
    have ha_eq : (longestWord w q).getLast hne = a := by
      have := congrArg (fun l : List α => l.getLast?) hlong
      rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton,
        List.getLast?_eq_some_getLast hne] at this
      exact Option.some.inj this.symm
    have hdl_eq : (longestWord w q).dropLast = longestWord w p := by
      rw [← hlong, List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _), List.dropLast_singleton,
        List.append_nil]
    refine ⟨Subtype.ext ?_, ha_eq⟩
    simp only [parentState, hdl_eq, endpos_longestWord]

private theorem treeEdges_subset_dawgTransitions (w : List α) :
    treeEdges w ⊆ dawgTransitions w := by
  intro e he
  obtain ⟨⟨q, hq⟩, _, rfl⟩ := Finset.mem_image.mp he
  simp only [treeEdge, mem_dawgTransitions_iff]
  have hne := longestWord_ne_nil_of_ne_root (Finset.ne_of_mem_erase hq)
  unfold stepState
  have hstep : stepEndpos w (parentState w q).val ((longestWord w q).getLast hne) = q.val := by
    change stepEndpos w (endpos w (longestWord w q).dropLast) ((longestWord w q).getLast hne) = _
    rw [stepEndpos_endpos, List.dropLast_append_getLast hne, endpos_longestWord]
  have hnonempty : (stepEndpos w (parentState w q).val ((longestWord w q).getLast hne)).Nonempty :=
    hstep ▸ nonempty_of_mem_endposClasses q.property
  simp only [hnonempty, ↓reduceDIte]
  exact congrArg some (Subtype.ext hstep)

private theorem card_treeEdges (w : List α) :
    (treeEdges w).card = Fintype.card (EndposState w) - 1 := by
  unfold treeEdges
  rw [Finset.card_image_of_injective]
  · rw [Finset.card_attach, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  · intro ⟨q₁, _⟩ ⟨q₂, _⟩ h
    simp only [treeEdge, Prod.mk.injEq] at h
    exact Subtype.ext h.2.2

/-- Non-tree edge suffix map `(p, a, q) ↦ longestWord w p ++ [a] ++ w.drop (max q)`. -/
private def edgeSuffix (w : List α) (e : EndposState w × α × EndposState w) : List α :=
  longestWord w e.1 ++ [e.2.1] ++
    w.drop (e.2.2.val.max' (nonempty_of_mem_endposClasses e.2.2.property))

private theorem stepState_eq_some_endpos {w : List α} {p q : EndposState w} {a : α}
    (h : stepState w p a = some q) :
    endpos w (longestWord w p ++ [a]) = q.val := by
  unfold stepState at h
  split_ifs at h with hne
  have hval : stepEndpos w p.val a = q.val := congrArg Subtype.val (Option.some.inj h)
  rw [← hval, ← endpos_longestWord w p, stepEndpos_endpos]

private theorem edgeSuffix_props {w : List α} {e : EndposState w × α × EndposState w}
    (he : e ∈ dawgTransitions w \ treeEdges w) :
    edgeSuffix w e <:+ w ∧ edgeSuffix w e ≠ [] ∧ edgeSuffix w e ≠ w := by
  obtain ⟨p, a, q⟩ := e
  obtain ⟨htr, hnot⟩ := Finset.mem_sdiff.mp he
  have hend := stepState_eq_some_endpos (mem_dawgTransitions_iff.mp htr)
  let m := q.val.max' (nonempty_of_mem_endposClasses q.property)
  have hm_mem : m ∈ q.val := Finset.max'_mem _ _
  have hm_le : m ≤ w.length := (mem_endpos_iff.mp (hend ▸ hm_mem)).1
  have hsuf : edgeSuffix w (p, a, q) <:+ w := by
    rw [edgeSuffix, append_isSuffix_iff_mem_endpos]
    refine ⟨List.drop_suffix m w, ?_⟩
    rw [List.length_drop, show w.length - (w.length - m) = m by omega, hend]
    exact hm_mem
  have hne_nil : edgeSuffix w (p, a, q) ≠ [] := by
    intro h0
    have := congrArg List.length h0
    simp [edgeSuffix] at this
  have hne_w : edgeSuffix w (p, a, q) ≠ w := by
    intro hw_eq
    have hlen := congrArg List.length hw_eq
    simp only [edgeSuffix, List.length_append, List.length_singleton, List.length_drop] at hlen
    have hm_eq : (longestWord w p ++ [a]).length = m := by
      simp only [List.length_append, List.length_singleton]; omega
    have hq_le : (longestWord w q).length ≤ m :=
      le_of_mem_endpos ((endpos_longestWord w q).symm ▸ hm_mem)
    have hlong_eq : longestWord w p ++ [a] = longestWord w q :=
      eq_longestWord_of_length_eq hend (le_antisymm (length_le_longestWord hend) (by omega))
    exact hnot ((mem_treeEdges_iff htr).mpr hlong_eq)
  exact ⟨hsuf, hne_nil, hne_w⟩

private theorem edgeSuffix_injOn (w : List α) :
    Set.InjOn (edgeSuffix w) ((dawgTransitions w \ treeEdges w : Finset _) : Set _) := by
  rintro ⟨p₁, a₁, q₁⟩ h₁ ⟨p₂, a₂, q₂⟩ h₂ heq
  obtain ⟨htr₁, hnot₁⟩ := Finset.mem_sdiff.mp h₁
  obtain ⟨htr₂, hnot₂⟩ := Finset.mem_sdiff.mp h₂
  have hstep₁ : stepState w p₁ a₁ = some q₁ := mem_dawgTransitions_iff.mp htr₁
  have hstep₂ : stepState w p₂ a₂ = some q₂ := mem_dawgTransitions_iff.mp htr₂
  have hend₁ := stepState_eq_some_endpos hstep₁
  have hend₂ := stepState_eq_some_endpos hstep₂
  have hnot_lt {p p' q q' : EndposState w} {a a' : α}
      (htr : (p, a, q) ∈ dawgTransitions w) (hnot : (p, a, q) ∉ treeEdges w)
      (hend : endpos w (longestWord w p ++ [a]) = q.val)
      (hsuf_eq : edgeSuffix w (p, a, q) = edgeSuffix w (p', a', q'))
      (hlt : (longestWord w p).length < (longestWord w p').length) : False := by
    have htake := congrArg (List.take ((longestWord w p).length + 1)) hsuf_eq
    simp only [edgeSuffix, List.append_assoc] at htake
    rw [← List.append_assoc (longestWord w p) [a],
      List.take_left' (by simp : (longestWord w p ++ [a]).length = (longestWord w p).length + 1),
      List.take_append_of_le_length
        (by omega : (longestWord w p).length + 1 ≤ (longestWord w p').length)]
      at htake
    have hpref := eq_longestWord_of_append_eq
      (List.take_append_drop ((longestWord w p).length + 1) (longestWord w p'))
    have hq_eq : longestWord w p ++ [a] = longestWord w q := by
      have hsub : (⟨endpos w ((longestWord w p').take ((longestWord w p).length + 1)),
          endpos_mem_endposClasses w
            ((List.take_prefix _ _).isInfix.trans (longestWord_isInfix w p'))⟩ :
          EndposState w) = q := Subtype.ext ((congrArg (endpos w) htake.symm).trans hend)
      rw [htake]
      exact hpref.trans (congrArg (longestWord w) hsub)
    exact hnot ((mem_treeEdges_iff htr).mpr hq_eq)
  have hlen_eq : (longestWord w p₁).length = (longestWord w p₂).length := by
    rcases Nat.lt_trichotomy (longestWord w p₁).length (longestWord w p₂).length with hlt | he | hgt
    · exact absurd hlt (hnot_lt htr₁ hnot₁ hend₁ heq)
    · exact he
    · exact absurd hgt (hnot_lt htr₂ hnot₂ hend₂ heq.symm)
  have hlong_eq : longestWord w p₁ = longestWord w p₂ := by
    have htake := congrArg (List.take (longestWord w p₁).length) heq
    simp only [edgeSuffix, List.append_assoc] at htake
    rwa [List.take_left, hlen_eq, List.take_left] at htake
  have hp_eq : p₁ = p₂ := Subtype.ext
    (by rw [← endpos_longestWord w p₁, ← endpos_longestWord w p₂, hlong_eq])
  have ha_eq : a₁ = a₂ := by
    have htake := congrArg (List.take ((longestWord w p₁).length + 1)) heq
    simp only [edgeSuffix] at htake
    rw [List.take_left' (by simp), hlen_eq, List.take_left' (by simp), hlong_eq] at htake
    exact List.singleton_inj.mp (List.append_cancel_left htake)
  subst hp_eq ha_eq
  have hq_eq : q₁ = q₂ := Option.some.inj (hstep₁.symm.trans hstep₂)
  subst hq_eq
  rfl

/-- **Linear transition upper bound for the suffix automaton**
(`[BlumerBlumerHausslerEhrenfeuchtChenSeiferas1985]`; `[CrochemoreHancart1997]`, §7):
for every word `w` of length `≥ 3`, the DAWG has at most `3 * |w| - 4` active transitions. -/
theorem card_dawgTransitions_le {w : List α} (hw : 3 ≤ w.length) :
    (dawgTransitions w).card ≤ 3 * w.length - 4 := by
  let S := (Finset.Icc 1 (w.length - 1)).image fun k => w.drop k
  have hS_card : S.card ≤ w.length - 1 :=
    Finset.card_image_le.trans (by rw [Nat.card_Icc]; omega)
  have hmaps : Set.MapsTo (edgeSuffix w)
      ((dawgTransitions w \ treeEdges w : Finset _) : Set _) (S : Set _) := by
    intro e he
    obtain ⟨hsuf, hne_nil, hne_w⟩ := edgeSuffix_props he
    refine Finset.mem_image.mpr ⟨w.length - (edgeSuffix w e).length, ?_,
      (List.suffix_iff_eq_drop.mp hsuf).symm⟩
    have hle := hsuf.length_le
    have hpos : 0 < (edgeSuffix w e).length := List.length_pos_iff.mpr hne_nil
    have hlt : (edgeSuffix w e).length < w.length :=
      lt_of_le_of_ne hle fun h => hne_w (hsuf.eq_of_length h)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hnonTree_le : (dawgTransitions w \ treeEdges w).card ≤ S.card :=
    Finset.card_le_card_of_injOn (edgeSuffix w) hmaps (edgeSuffix_injOn w)
  have hsplit : (dawgTransitions w).card =
      (treeEdges w).card + (dawgTransitions w \ treeEdges w).card := by
    rw [Finset.card_sdiff_of_subset (treeEdges_subset_dawgTransitions w)]
    have hle := Finset.card_le_card (treeEdges_subset_dawgTransitions w)
    omega
  have hQ_le := card_endposState_le (w := w) (by omega)
  rcases Nat.lt_or_eq_of_le hQ_le with hQ_lt | hQ_eq
  · rw [hsplit, card_treeEdges]
    omega
  · obtain ⟨a, b, hab, hw_eq⟩ := eq_cons_replicate_of_card_endposState_eq hw hQ_eq
    have hb_in_S : [b] ∈ S := by
      refine Finset.mem_image.mpr ⟨w.length - 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, ?_⟩
      have h1 : w.length - 1 = (w.length - 2) + 1 := by omega
      rw [h1]
      conv_lhs => arg 2; rw [hw_eq]
      rw [List.drop_succ_cons, List.drop_replicate,
        show w.length - 1 - (w.length - 2) = 1 by omega]
      rfl
    have hmaps' : Set.MapsTo (edgeSuffix w)
        ((dawgTransitions w \ treeEdges w : Finset _) : Set _) (S.erase [b] : Set _) := by
      intro e he
      refine Finset.mem_erase.mpr ⟨?_, hmaps he⟩
      intro heq_b
      obtain ⟨p, c, q⟩ := e
      obtain ⟨htr, hnot⟩ := Finset.mem_sdiff.mp he
      have hstep := mem_dawgTransitions_iff.mp htr
      have hend := stepState_eq_some_endpos hstep
      have hlen_b := congrArg List.length heq_b
      simp only [edgeSuffix, List.length_append, List.length_singleton, List.length_drop] at hlen_b
      have hp_len0 : (longestWord w p).length = 0 := by omega
      have hp_nil : longestWord w p = [] := List.eq_nil_of_length_eq_zero hp_len0
      have hc_eq : c = b := by
        have hhead := congrArg List.head? heq_b
        simp only [edgeSuffix, hp_nil, List.nil_append, List.singleton_append,
          List.head?_cons, Option.some.injEq] at hhead
        exact hhead
      subst c
      have hq_end : q.val = endpos w [b] := by
        rw [← hend, hp_nil, List.nil_append]
      have hq_long : longestWord w q = [b] := by
        have hq_len : (longestWord w q).length ≤ 1 := by
          by_contra hge2
          have h2 : 2 ∈ endpos w (longestWord w q) := by
            rw [endpos_longestWord, hq_end, hw_eq, ← List.replicate_one,
              endpos_cons_replicate_tail hab (w.length - 1) le_rfl (by omega)]
            exact Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
          have h3 : 3 ∈ endpos w (longestWord w q) := by
            rw [endpos_longestWord, hq_end, hw_eq, ← List.replicate_one,
              endpos_cons_replicate_tail hab (w.length - 1) le_rfl (by omega)]
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          have hlen2 : (longestWord w q).length = 2 := le_antisymm (le_of_mem_endpos h2) (by omega)
          have ht2 : w.take 2 = [a, b] := by
            rw [hw_eq]
            have hm : w.length - 1 = (w.length - 2) + 1 := by omega
            rw [hm, List.replicate_succ]
            rfl
          have ht3 : w.take 3 = [a, b, b] := by
            rw [hw_eq]
            have hm : w.length - 1 = 2 + (w.length - 3) := by omega
            rw [hm, List.replicate_add]
            rfl
          have hq_ab : longestWord w q = [a, b] :=
            ((mem_endpos_iff.mp h2).2.eq_of_length (by rw [ht2, hlen2]; rfl)).trans ht2
          have hab_suf : [a, b] <:+ [a, b, b] := by
            simpa only [hq_ab, ht3] using (mem_endpos_iff.mp h3).2
          obtain ⟨s, hs⟩ := hab_suf
          cases s with
          | nil => simp at hs
          | cons x s' =>
            cases s' with
            | nil =>
              simp only [List.cons_append, List.nil_append, List.cons.injEq] at hs
              exact hab hs.2.1
            | cons _ _ =>
              have := congrArg List.length hs
              simp only [List.length_append, List.length_cons, List.length_nil] at this
              omega
        have hge1 : 1 ≤ (longestWord w q).length := by
          simpa using length_le_longestWord (w := w) (q := q) (u := [b]) hq_end.symm
        have hlen1 : ([b] : List α).length = (longestWord w q).length := by
          simp only [List.length_singleton]; omega
        exact (eq_longestWord_of_length_eq hq_end.symm hlen1).symm
      exact hnot ((mem_treeEdges_iff htr).mpr (by rw [hp_nil, List.nil_append, hq_long]))
    have hnonTree_le' : (dawgTransitions w \ treeEdges w).card ≤ (S.erase [b]).card :=
      Finset.card_le_card_of_injOn (edgeSuffix w) hmaps' (edgeSuffix_injOn w)
    have hS_erase : (S.erase [b]).card + 1 = S.card := Finset.card_erase_add_one hb_in_S
    rw [hsplit, card_treeEdges]
    omega

/-! ## Sharpness of `3 * n - 4` transitions on `a :: b^{n-2} ++ [c]` -/

private theorem endpos_abmc_head {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (m : ℕ)
    {k : ℕ} (hk : k ≤ m) :
    endpos (a :: List.replicate m b ++ [c]) (a :: List.replicate k b) = {k + 1} := by
  have ha : a ∉ List.replicate m b ++ [c] := fun h =>
    (List.mem_append.mp h).elim (fun h1 => hab (List.eq_of_mem_replicate h1))
      (fun h2 => hac (List.mem_singleton.mp h2))
  have hu : List.replicate k b <+: List.replicate m b ++ [c] :=
    ⟨List.replicate (m - k) b ++ [c], by
      rw [← List.append_assoc, ← List.replicate_add, Nat.add_sub_of_le hk]⟩
  simpa only [List.cons_append, List.length_replicate] using endpos_cons_of_notMem_tail ha hu

private theorem endpos_abmc_b {a b c : α} (hab : a ≠ b) (hbc : b ≠ c) (m : ℕ)
    {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    endpos (a :: List.replicate m b ++ [c]) (List.replicate k b) = Finset.Icc (k + 1) (m + 1) := by
  let w := a :: List.replicate m b ++ [c]
  ext i
  rw [mem_endpos_iff, Finset.mem_Icc]
  constructor
  · rintro ⟨hi, hsuf⟩
    have hi_le : i ≤ m + 2 := by simpa [w] using hi
    have hki : k ≤ i := by
      have := hsuf.length_le
      rw [List.length_take_of_le hi, List.length_replicate] at this
      exact this
    have hi_ne_top : i ≠ m + 2 := by
      rintro rfl
      have htake_full : w.take (m + 2) = w :=
        List.take_of_length_le (by
          simp only [w, List.length_append, List.length_cons, List.length_replicate,
            List.length_nil]; omega)
      have hlast : [b] <:+ w :=
        List.IsSuffix.trans
          ⟨List.replicate (k - 1) b, by rw [← List.replicate_succ', Nat.sub_add_cancel hk1]⟩
          (htake_full ▸ hsuf)
      obtain ⟨s, hs⟩ := hlast
      have hget := congrArg List.getLast? hs
      rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton] at hget
      have hgetw : w.getLast? = some c := by
        change ((a :: List.replicate m b) ++ [c]).getLast? = some c
        rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton]
      rw [hgetw] at hget
      exact hbc (Option.some.inj hget)
    refine ⟨?_, by omega⟩
    by_contra hlt
    have hik : i = k := by omega
    subst i
    have htake : w.take k = a :: List.replicate (k - 1) b := by
      cases k with
      | zero => omega
      | succ r =>
        change (a :: (List.replicate m b ++ [c])).take (r + 1) = _
        rw [List.take_succ_cons,
          List.take_append_of_le_length (by simp only [List.length_replicate]; omega),
          List.take_replicate, Nat.min_eq_left (by omega)]
        rfl
    have heq : List.replicate k b = w.take k :=
      hsuf.eq_of_length (by rw [List.length_replicate, List.length_take_of_le hi])
    rw [htake] at heq
    have h0 := congrArg List.head? heq
    cases k with
    | zero => omega
    | succ r =>
      simp only [List.replicate_succ, List.head?_cons, Option.some.injEq] at h0
      exact hab h0.symm
  · rintro ⟨hk1_le, him⟩
    have hi_le : i ≤ w.length := by
      simp only [w, List.length_append, List.length_cons, List.length_replicate,
        List.length_nil]; omega
    refine ⟨hi_le, ?_⟩
    have htake : w.take i = a :: List.replicate (i - 1) b := by
      cases i with
      | zero => omega
      | succ r =>
        change (a :: (List.replicate m b ++ [c])).take (r + 1) = _
        rw [List.take_succ_cons,
          List.take_append_of_le_length (by simp only [List.length_replicate]; omega),
          List.take_replicate, Nat.min_eq_left (by omega)]
        rfl
    rw [htake]
    refine ⟨a :: List.replicate (i - 1 - k) b, ?_⟩
    rw [List.cons_append, ← List.replicate_add, show i - 1 - k + k = i - 1 by omega]

private def dawgEdgeKeys (w : List α) : Finset (Finset ℕ × α) :=
  (dawgTransitions w).image fun e => (e.1.val, e.2.1)

private theorem mem_dawgEdgeKeys_of_isInfix {w u : List α} {x : α} (hux : u ++ [x] <:+: w) :
    (endpos w u, x) ∈ dawgEdgeKeys w := by
  have hu : u <:+: w := (List.prefix_append u [x]).isInfix.trans hux
  let p : EndposState w := ⟨endpos w u, endpos_mem_endposClasses w hu⟩
  let q : EndposState w := ⟨endpos w (u ++ [x]), endpos_mem_endposClasses w hux⟩
  have hstep : stepState w p x = some q := by
    unfold stepState
    have hne : (stepEndpos w p.val x).Nonempty := by
      change (stepEndpos w (endpos w u) x).Nonempty
      rw [stepEndpos_endpos]
      exact endpos_nonempty_iff_isInfix.mpr hux
    simp only [hne, ↓reduceDIte]
    exact congrArg some (Subtype.ext (stepEndpos_endpos w u x))
  exact Finset.mem_image.mpr ⟨(p, x, q), mem_dawgTransitions_iff.mpr hstep, rfl⟩

private theorem mem_dawgEdgeKeys_of_eq {w u : List α} {E : Finset ℕ} {x : α}
    (hE : endpos w u = E) (hux : u ++ [x] <:+: w) :
    (E, x) ∈ dawgEdgeKeys w :=
  hE ▸ mem_dawgEdgeKeys_of_isInfix hux

private def abmcEdgeKeys (a b c : α) (m : ℕ) : Finset (Finset ℕ × α) :=
  {(Finset.range (m + 3), a), (Finset.range (m + 3), b), (Finset.range (m + 3), c)} ∪
  ((Finset.range m).image fun k => (({k + 1} : Finset ℕ), b)) ∪
  {(({m + 1} : Finset ℕ), c)} ∪
  ((Finset.range (m - 1)).image fun k => (Finset.Icc (k + 1 + 1) (m + 1), b)) ∪
  ((Finset.range (m - 1)).image fun k => (Finset.Icc (k + 1 + 1) (m + 1), c))

private theorem card_abmcEdgeKeys {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {m : ℕ} (hm : 1 ≤ m) :
    (abmcEdgeKeys a b c m).card = 3 * m + 2 := by
  let K₁ : Finset (Finset ℕ × α) :=
    {(Finset.range (m + 3), a), (Finset.range (m + 3), b), (Finset.range (m + 3), c)}
  let K₂ : Finset (Finset ℕ × α) := (Finset.range m).image fun k => (({k + 1} : Finset ℕ), b)
  let K₃ : Finset (Finset ℕ × α) := {(({m + 1} : Finset ℕ), c)}
  let KI (x : α) : Finset (Finset ℕ × α) :=
    (Finset.range (m - 1)).image fun k => (Finset.Icc (k + 1 + 1) (m + 1), x)
  have hK₁ : K₁.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair]
    · simp [hbc]
    · simp [hab, hac]
  have hK₂ : K₂.card = m := by
    rw [Finset.card_image_of_injective _ (fun x y h => by simpa using h), Finset.card_range]
  have hK₃ : K₃.card = 1 := Finset.card_singleton _
  have hKI (x : α) : (KI x).card = m - 1 := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    have hc := congrArg (fun p : Finset ℕ × α => p.1.card) hij
    simp only [Nat.card_Icc] at hc
    omega
  have zero_K₁ : ∀ p ∈ K₁, (0 : ℕ) ∈ p.1 := by
    intro p hp
    simp only [K₁, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> exact Finset.mem_range.mpr (Nat.succ_pos (m + 2))
  have card_K₂ : ∀ p ∈ K₂, (0 : ℕ) ∉ p.1 ∧ p.1.card = 1 := by
    rintro p hp
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨by simp, Finset.card_singleton _⟩
  have card_K₃ : ∀ p ∈ K₃, (0 : ℕ) ∉ p.1 ∧ p.1.card = 1 := by
    rintro p hp
    rw [Finset.mem_singleton.mp hp]
    exact ⟨by simp, Finset.card_singleton _⟩
  have card_KI (x : α) : ∀ p ∈ KI x, (0 : ℕ) ∉ p.1 ∧ 2 ≤ p.1.card := by
    rintro p hp
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hp
    have hk' := Finset.mem_range.mp hk
    refine ⟨by simp, ?_⟩
    simp only [Nat.card_Icc]
    omega
  have disj_zero {A : Finset (Finset ℕ × α)} (hA : ∀ p ∈ A, (0 : ℕ) ∉ p.1) : Disjoint K₁ A :=
    Finset.disjoint_left.mpr fun p h1 h2 => hA p h2 (zero_K₁ p h1)
  have disj_card {A B : Finset (Finset ℕ × α)}
      (hA : ∀ p ∈ A, p.1.card = 1) (hB : ∀ p ∈ B, 2 ≤ p.1.card) : Disjoint A B :=
    Finset.disjoint_left.mpr fun p h1 h2 => absurd (hA p h1 ▸ hB p h2) (by decide)
  have d23 : Disjoint K₂ K₃ := Finset.disjoint_left.mpr fun p h2 h3 => by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h2
    exact hbc (Prod.mk.inj (Finset.mem_singleton.mp h3)).2
  have d45 : Disjoint (KI b) (KI c) := Finset.disjoint_left.mpr fun p h4 h5 => by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h4
    obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h5
    exact hbc (Prod.mk.inj heq).2.symm
  change (K₁ ∪ K₂ ∪ K₃ ∪ KI b ∪ KI c).card = _
  rw [Finset.card_union_of_disjoint
      (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨disj_zero fun p hp => (card_KI c p hp).1,
          disj_card (fun p hp => (card_K₂ p hp).2) (fun p hp => (card_KI c p hp).2)⟩,
          disj_card (fun p hp => (card_K₃ p hp).2) (fun p hp => (card_KI c p hp).2)⟩, d45⟩),
    Finset.card_union_of_disjoint
      (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
        ⟨disj_zero fun p hp => (card_KI b p hp).1,
          disj_card (fun p hp => (card_K₂ p hp).2) (fun p hp => (card_KI b p hp).2)⟩,
        disj_card (fun p hp => (card_K₃ p hp).2) (fun p hp => (card_KI b p hp).2)⟩),
    Finset.card_union_of_disjoint
      (Finset.disjoint_union_left.mpr ⟨disj_zero fun p hp => (card_K₃ p hp).1, d23⟩),
    Finset.card_union_of_disjoint (disj_zero fun p hp => (card_K₂ p hp).1),
    hK₁, hK₂, hK₃, hKI b, hKI c]
  omega

/-- **Sharpness of `3 * n - 4` active transitions**
(`[BlumerBlumerHausslerEhrenfeuchtChenSeiferas1985]`; `[CrochemoreHancart1997]`, §7):
for pairwise distinct `a, b, c` and `3 ≤ n`, the word `a :: List.replicate (n - 2) b ++ [c]` has
length `n` and exactly `3 * n - 4` active DAWG transitions. -/
theorem card_dawgTransitions_extremal {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {n : ℕ} (hn : 3 ≤ n) :
    (dawgTransitions (a :: List.replicate (n - 2) b ++ [c])).card = 3 * n - 4 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [Nat.add_sub_cancel]
  have hm1 : 1 ≤ m := by omega
  have hwlen : (a :: List.replicate m b ++ [c]).length = m + 2 := by
    simp only [List.length_append, List.length_cons, List.length_replicate, List.length_nil]
  apply le_antisymm
  · calc (dawgTransitions (a :: List.replicate m b ++ [c])).card
        ≤ 3 * (a :: List.replicate m b ++ [c]).length - 4 := card_dawgTransitions_le (by omega)
      _ = 3 * (m + 2) - 4 := by rw [hwlen]
  · have hnil : endpos (a :: List.replicate m b ++ [c]) [] = Finset.range (m + 3) := by
      rw [endpos_nil, hwlen]
    have hK_sub : abmcEdgeKeys a b c m ⊆ dawgEdgeKeys (a :: List.replicate m b ++ [c]) := by
      unfold abmcEdgeKeys
      refine Finset.union_subset (Finset.union_subset (Finset.union_subset
        (Finset.union_subset ?_ ?_) ?_) ?_) ?_
      · intro key hkey
        simp only [Finset.mem_insert, Finset.mem_singleton] at hkey
        rcases hkey with rfl | rfl | rfl
        · exact mem_dawgEdgeKeys_of_eq hnil ⟨[], List.replicate m b ++ [c], rfl⟩
        · refine mem_dawgEdgeKeys_of_eq hnil ⟨[a], List.replicate (m - 1) b ++ [c], ?_⟩
          simp only [List.nil_append, List.cons_append, List.cons.injEq, true_and]
          rw [← List.cons_append, ← List.replicate_succ, Nat.sub_add_cancel hm1]
        · exact mem_dawgEdgeKeys_of_eq hnil
            ⟨a :: List.replicate m b, [], by simp only [List.nil_append, List.append_nil]⟩
      · intro key hkey
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hkey
        have hk' := Finset.mem_range.mp hk
        refine mem_dawgEdgeKeys_of_eq (endpos_abmc_head hab hac m (by omega : k ≤ m))
          ⟨[], List.replicate (m - (k + 1)) b ++ [c], ?_⟩
        simp only [List.nil_append, List.cons_append, List.cons.injEq, true_and]
        rw [← List.replicate_succ', ← List.append_assoc, ← List.replicate_add,
          show k + 1 + (m - (k + 1)) = m by omega]
      · intro key hkey
        rw [Finset.mem_singleton.mp hkey]
        exact mem_dawgEdgeKeys_of_eq (endpos_abmc_head hab hac m le_rfl)
          ⟨[], [], by simp only [List.nil_append, List.append_nil]⟩
      · intro key hkey
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hkey
        have hk' := Finset.mem_range.mp hk
        refine mem_dawgEdgeKeys_of_eq
          (endpos_abmc_b hab hbc m (by omega : 1 ≤ k + 1) (by omega : k + 1 ≤ m))
          ⟨[a], List.replicate (m - (k + 2)) b ++ [c], ?_⟩
        simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and]
        rw [← List.replicate_succ', ← List.append_assoc, ← List.replicate_add,
          show k + 1 + 1 + (m - (k + 2)) = m by omega]
      · intro key hkey
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hkey
        have hk' := Finset.mem_range.mp hk
        refine mem_dawgEdgeKeys_of_eq
          (endpos_abmc_b hab hbc m (by omega : 1 ≤ k + 1) (by omega : k + 1 ≤ m))
          ⟨a :: List.replicate (m - (k + 1)) b, [], ?_⟩
        simp only [List.cons_append, List.append_nil, List.cons.injEq, true_and]
        rw [← List.append_assoc, ← List.replicate_add,
          show m - (k + 1) + (k + 1) = m by omega]
    calc 3 * (m + 2) - 4 = 3 * m + 2 := by omega
      _ = (abmcEdgeKeys a b c m).card := (card_abmcEdgeKeys hab hac hbc hm1).symm
      _ ≤ (dawgEdgeKeys (a :: List.replicate m b ++ [c])).card := Finset.card_le_card hK_sub
      _ ≤ (dawgTransitions (a :: List.replicate m b ++ [c])).card := Finset.card_image_le

/-! ## Minimal factor automaton state bound (`≤ 2|w| - 2`) and non-minimality of `factorDFA` -/

/-- Computable finite right factor context `{z ∈ w.factors | u ++ z <:+: w}` of `u` in `w`. -/
@[expose] def factorRightContext (w u : List α) : Finset (List α) :=
  w.factors.filter fun z => u ++ z <:+: w

theorem mem_factorRightContext_iff {w u z : List α} :
    z ∈ factorRightContext w u ↔ u ++ z <:+: w := by
  simp only [factorRightContext, Finset.mem_filter, List.mem_factors, and_iff_right_iff_imp]
  intro h
  exact (List.suffix_append u z).isInfix.trans h

/-- Exact agreement between computable `factorRightContext` and Mathlib's `Language.leftQuotient`
for `factorLang w`. -/
theorem factorRightContext_eq_iff_leftQuotient_eq (w u v : List α) :
    factorRightContext w u = factorRightContext w v ↔
      (factorLang w).leftQuotient u = (factorLang w).leftQuotient v := by
  constructor
  · intro h
    ext z
    simp only [Language.mem_leftQuotient, mem_factorLang, ← mem_factorRightContext_iff, h]
  · intro h
    ext z
    rw [mem_factorRightContext_iff, mem_factorRightContext_iff]
    have hz : z ∈ (factorLang w).leftQuotient u ↔ z ∈ (factorLang w).leftQuotient v := by rw [h]
    exact hz

/-- The computable finite set of active Myhill–Nerode equivalence classes of `factorLang w`. -/
@[expose] def factorClasses (w : List α) : Finset (Finset (List α)) :=
  w.factors.image (factorRightContext w)

private theorem endpos_append_eq_of_endpos_eq {w u v : List α}
    (h : endpos w u = endpos w v) (z : List α) :
    endpos w (u ++ z) = endpos w (v ++ z) := by
  induction z using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton z c ih =>
    rw [← List.append_assoc, ← List.append_assoc, ← stepEndpos_endpos, ← stepEndpos_endpos, ih]

private theorem factorRightContext_eq_of_endpos_eq {w u v : List α}
    (h : endpos w u = endpos w v) :
    factorRightContext w u = factorRightContext w v := by
  ext z
  rw [mem_factorRightContext_iff, mem_factorRightContext_iff, ← endpos_nonempty_iff_isInfix,
    ← endpos_nonempty_iff_isInfix, endpos_append_eq_of_endpos_eq h z]

private theorem factorRightContext_ab_eq_b {a b : α} (hab : a ≠ b) (n : ℕ) :
    factorRightContext (a :: List.replicate (n - 1) b) [a, b] =
      factorRightContext (a :: List.replicate (n - 1) b) [b] := by
  let m := n - 1
  let w := a :: List.replicate m b
  ext z
  rw [mem_factorRightContext_iff, mem_factorRightContext_iff]
  constructor
  · exact fun h => List.IsInfix.trans ⟨[a], [], by simp⟩ h
  · intro hbz
    change [b] ++ z <:+: w at hbz
    have hmem : ∀ x ∈ z, x = b := fun x hx => by
      have hx_in : x ∈ [b] ++ z := List.mem_append_right _ hx
      rcases List.mem_cons.mp (hbz.subset hx_in) with hxa | hx'
      · exfalso
        obtain ⟨u, v, huv⟩ := hbz
        obtain ⟨i, hi, hzi⟩ := List.mem_iff_getElem.mp hx
        have hidx : (u ++ [b]).length + i < w.length := by
          have := congrArg List.length huv
          simp only [List.length_append, List.length_cons, List.length_nil] at this ⊢
          omega
        have hget : w[(u ++ [b]).length + i]'hidx = z[i]'hi := by
          have h1 : w = (u ++ [b]) ++ (z ++ v) := by
            simpa only [List.append_assoc] using huv.symm
          have h2 := congrArg (fun l : List α => l[(u ++ [b]).length + i]?) h1
          rw [List.getElem?_eq_getElem hidx, List.getElem?_append_right (Nat.le_add_right _ _),
            Nat.add_sub_cancel_left, List.getElem?_append_left hi,
            List.getElem?_eq_getElem hi] at h2
          exact Option.some.inj h2
        have hwb : w[(u ++ [b]).length + i]'hidx = b := by
          have hidx_eq : (u ++ [b]).length + i = (u.length + i) + 1 := by
            simp only [List.length_append, List.length_cons, List.length_nil]
            omega
          simp only [w, hidx_eq, List.getElem_cons_succ, List.getElem_replicate]
        exact hab (hxa.symm.trans (hzi.symm.trans (hget.symm.trans hwb)))
      · exact List.eq_of_mem_replicate hx'
    have hz_rep : z = List.replicate z.length b := List.eq_replicate_iff.mpr ⟨rfl, hmem⟩
    have hz_len : z.length + 1 ≤ m := by
      obtain ⟨u, v, huv⟩ := hbz
      cases u with
      | nil =>
        have hhead := congrArg List.head? huv
        simp only [w, List.nil_append, List.cons_append, List.head?_cons,
          Option.some.injEq] at hhead
        exact absurd hhead.symm hab
      | cons x u' =>
        have hlen := congrArg List.length huv
        simp only [w, List.length_append, List.length_cons, List.length_replicate,
          List.length_nil] at hlen
        omega
    refine ⟨[], List.replicate (m - 1 - z.length) b, ?_⟩
    change [] ++ ([a, b] ++ z) ++ List.replicate (m - 1 - z.length) b = w
    generalize hk : z.length = k at hz_rep hz_len ⊢
    rw [hz_rep]
    simp only [w, List.nil_append, List.cons_append, List.cons.injEq, true_and]
    rw [← List.replicate_add, ← List.replicate_succ]
    congr 1
    omega

/-- **Non-minimality of `factorDFA` on extremal words** (`[CrochemoreHancart1997]`, §7):
for `3 ≤ n` and `a ≠ b`, `[a, b]` and `[b]` have distinct `endpos` sets in `a :: b^{n-1}` yet
identical right factor contexts, so `factorDFA` is not reduced. -/
theorem factorDFA_not_isReduced_extremal {a b : α} (hab : a ≠ b) {n : ℕ} (hn : 3 ≤ n) :
    ¬ (factorDFA (a :: List.replicate (n - 1) b)).IsReduced := by
  let m := n - 1
  let w := a :: List.replicate m b
  have hab_inf : [a, b] <:+: w := ⟨[], List.replicate (m - 1) b, by
    simp [w, ← List.replicate_succ, show m - 1 + 1 = m by omega]⟩
  have hb_inf : [b] <:+: w := ⟨[a], List.replicate (m - 1) b, by
    simp [w, ← List.replicate_succ, show m - 1 + 1 = m by omega]⟩
  intro hRed
  have heq_acc : (factorDFA w).acceptsFrom ((factorDFA w).eval [a, b]) =
      (factorDFA w).acceptsFrom ((factorDFA w).eval [b]) := by
    ext z
    have hacc (u : List α) :
        z ∈ (factorDFA w).acceptsFrom ((factorDFA w).eval u) ↔ u ++ z ∈ (factorDFA w).accepts := by
      rw [DFA.mem_acceptsFrom, DFA.eval, ← DFA.evalFrom_of_append]
      rfl
    rw [hacc [a, b], hacc [b], mem_accepts_factorDFA_iff, mem_accepts_factorDFA_iff,
      ← mem_factorRightContext_iff, ← mem_factorRightContext_iff,
      factorRightContext_ab_eq_b hab n]
  have heval_eq := hRed _ _ heq_acc
  rw [eval_factorDFA, eval_factorDFA, eval_suffixDFA, eval_suffixDFA] at heval_eq
  simp only [hab_inf, hb_inf, ↓reduceDIte] at heval_eq
  have hend_eq : endpos w [a, b] = endpos w [b] := congrArg Subtype.val (Option.some.inj heval_eq)
  have h1 : endpos w [a, b] = {2} := by
    simpa [List.replicate_one] using endpos_cons_replicate_head hab m (k := 1) (by omega)
  have h2 : endpos w [b] = Finset.Icc 2 (m + 1) := by
    simpa [List.replicate_one] using endpos_cons_replicate_tail hab m (k := 1) le_rfl (by omega)
  rw [h1, h2] at hend_eq
  have h3 : 3 ∈ Finset.Icc 2 (m + 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [← hend_eq] at h3
  simp at h3

/-- **Minimal factor automaton state bound**
(`[BlumerBlumerHausslerEhrenfeuchtChenSeiferas1985]`; `[CrochemoreHancart1997]`, §7):
for every word `w` of length `≥ 3`, the minimal factor automaton has at most `2 * |w| - 2` active
(non-sink) states. -/
theorem card_factorClasses_le {w : List α} (hw : 3 ≤ w.length) :
    (factorClasses w).card ≤ 2 * w.length - 2 := by
  let φ : EndposState w → Finset (List α) := fun q => factorRightContext w (longestWord w q)
  have himg : factorClasses w = Finset.univ.image φ := by
    ext C
    simp only [factorClasses, Finset.mem_image, List.mem_factors, Finset.mem_univ, true_and, φ]
    constructor
    · rintro ⟨u, hu, rfl⟩
      let q : EndposState w := ⟨endpos w u, endpos_mem_endposClasses w hu⟩
      exact ⟨q, factorRightContext_eq_of_endpos_eq (endpos_longestWord w q)⟩
    · rintro ⟨q, rfl⟩
      exact ⟨longestWord w q, longestWord_isInfix w q, rfl⟩
  have hle_Q : (factorClasses w).card ≤ Fintype.card (EndposState w) := by
    rw [himg, ← Finset.card_univ]
    exact Finset.card_image_le
  have hQ_le := card_endposState_le (w := w) (by omega)
  rcases Nat.lt_or_eq_of_le hQ_le with hQ_lt | hQ_eq
  · omega
  · obtain ⟨a, b, hab, hw_eq⟩ := eq_cons_replicate_of_card_endposState_eq hw hQ_eq
    have hm : 2 ≤ w.length - 1 := by omega
    have hab_inf : [a, b] <:+: w := by
      rw [hw_eq]
      exact ⟨[], List.replicate (w.length - 2) b, by
        simp [← List.replicate_succ, show w.length - 2 + 1 = w.length - 1 by omega]⟩
    have hb_inf : [b] <:+: w := by
      rw [hw_eq]
      exact ⟨[a], List.replicate (w.length - 2) b, by
        simp [← List.replicate_succ, show w.length - 2 + 1 = w.length - 1 by omega]⟩
    let q₁ : EndposState w := ⟨endpos w [a, b], endpos_mem_endposClasses w hab_inf⟩
    let q₂ : EndposState w := ⟨endpos w [b], endpos_mem_endposClasses w hb_inf⟩
    have hq_ne : q₁ ≠ q₂ := by
      intro h
      have he := congrArg Subtype.val h
      change endpos w [a, b] = endpos w [b] at he
      rw [hw_eq] at he
      have h1 : endpos (a :: List.replicate (w.length - 1) b) [a, b] = {2} := by
        simpa [List.replicate_one] using
          endpos_cons_replicate_head hab (w.length - 1) (k := 1) (by omega)
      have h2 : endpos (a :: List.replicate (w.length - 1) b) [b] = Finset.Icc 2 w.length := by
        have := endpos_cons_replicate_tail hab (w.length - 1) (k := 1) le_rfl (by omega)
        simpa [List.replicate_one, show w.length - 1 + 1 = w.length by omega] using this
      rw [h1, h2] at he
      have h3 : 3 ∈ Finset.Icc 2 w.length := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rw [← he] at h3
      simp at h3
    have hφ_eq : φ q₁ = φ q₂ := by
      dsimp only [φ]
      rw [factorRightContext_eq_of_endpos_eq (endpos_longestWord w q₁),
        factorRightContext_eq_of_endpos_eq (endpos_longestWord w q₂)]
      rw [hw_eq]
      exact factorRightContext_ab_eq_b hab w.length
    have himg_erase : Finset.univ.image φ = (Finset.univ.erase q₁).image φ := by
      ext C
      simp only [Finset.mem_image, Finset.mem_univ, Finset.mem_erase, true_and, and_true]
      refine ⟨fun ⟨q, hq⟩ => ?_, fun ⟨q, _, hq⟩ => ⟨q, hq⟩⟩
      by_cases hqq : q = q₁
      · exact ⟨q₂, hq_ne.symm, hφ_eq.symm.trans (hqq ▸ hq)⟩
      · exact ⟨q, hqq, hq⟩
    have hlt : (factorClasses w).card < Fintype.card (EndposState w) := by
      rw [himg, himg_erase]
      refine lt_of_le_of_lt Finset.card_image_le ?_
      rw [Finset.card_erase_of_mem (Finset.mem_univ q₁), Finset.card_univ]
      have := length_add_one_le_card_endposState w
      omega
    omega

/-! ## Concrete boundary and sharpness witnesses -/

private example :
    ("bb".toList ∈ (suffixDFA "abb".toList).accepts) ∧
    ("ab".toList ∉ (suffixDFA "abb".toList).accepts) ∧
    ("ab".toList ∈ (factorDFA "abb".toList).accepts) ∧
    ("ba".toList ∉ (factorDFA "abb".toList).accepts) := by
  simp only [mem_accepts_suffixDFA_iff, mem_accepts_factorDFA_iff]
  decide

private example :
    Fintype.card (EndposState ([0, 1, 1] : List ℕ)) = 5 ∧
    (dawgTransitions ([0, 1, 1, 2] : List ℕ)).card = 8 ∧
    (factorClasses ([0, 1, 1] : List ℕ)).card ≤ 4 :=
  ⟨card_endposState_extremal (a := (0 : ℕ)) (b := 1) (by decide) (n := 3) (by decide),
    card_dawgTransitions_extremal (a := (0 : ℕ)) (b := 1) (c := 2) (by decide) (by decide)
      (by decide) (n := 4) (by decide),
    card_factorClasses_le (w := ([0, 1, 1] : List ℕ)) (by decide)⟩

end Cslib.Algorithms.Lean.SuffixAutomaton
