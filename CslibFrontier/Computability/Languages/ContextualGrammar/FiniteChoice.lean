/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.ContextualGrammar.CrossSerial
import Cslib.Computability.Languages.RegularLanguage
import Mathlib.Data.Set.Finite.Lattice

import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# Internal contextual grammars with finite choice

Section 3.1 of [Ehrenfeucht, Păun, and Rozenberg] [EhrenfeuchtPaunRozenberg1997]: for a family
`F`, `ICC(F)` is the family of languages generated internally by grammars whose selectors are in
`F`. With finite selectors, the pumping lemma for internal contextual languages (Lemma 2.4) also
bounds the length of the pumped core.

## Main results

* `Cslib.IsContextualLanguage.internal_pumping_finite`: Lemma 3.1.
* `Cslib.Language.crossSerial_mem_iccReg_not_mem_iccFin`: `{aⁿbᵐaⁿbᵐ}` is in `ICC(REG)` but not
  in `ICC(FIN)` (Lemma 3.4, first strict inclusion).
-/

public section

namespace Cslib

variable {T : Type*}

/-- Finitely many finite selectors have a common bound on the lengths of their words. -/
private theorem exists_selector_bound (rules : List (ContextualRule T))
    (h : ∀ r ∈ rules, Set.Finite (α := List T) r.selector) :
    ∃ R, ∀ r ∈ rules, ∀ x ∈ r.selector, x.length ≤ R := by
  induction rules with
  | nil => exact ⟨0, by simp⟩
  | cons r rules ih =>
    obtain ⟨R, hR⟩ := ih fun r' hr' => h r' (List.mem_cons_of_mem _ hr')
    obtain ⟨R', hR'⟩ := ((h r (List.mem_cons_self ..)).image List.length).bddAbove
    refine ⟨max R R', fun r' hr' x hx => ?_⟩
    rcases List.mem_cons.mp hr' with rfl | hr'
    · exact (hR' ⟨x, hx, rfl⟩).trans (le_max_right _ _)
    · exact (hR r' hr' x hx).trans (le_max_left _ _)

/-- **Lemma 3.1** [EhrenfeuchtPaunRozenberg1997]: for an internal contextual language with finite
choice there are constants `p, q, r` such that every `z ∈ L` with `|z| > p` can be written
`z = uvwxy` with `0 < |vx| ≤ q`, `|w| ≤ r`, and `uvⁱwxⁱy ∈ L` for all `i ≥ 0`. Here `p = q`, and
`r` bounds the lengths of the words in the selectors. -/
theorem IsContextualLanguage.internal_pumping_finite {L : _root_.Language T}
    (h : IsContextualLanguage .internal (fun S => Set.Finite (α := List T) S) L) :
    ∃ p r : ℕ, ∀ z ∈ L, p < z.length → ∃ u v w x y : List T, z = u ++ v ++ w ++ x ++ y ∧
      0 < (v ++ x).length ∧ (v ++ x).length ≤ p ∧ w.length ≤ r ∧
      ∀ i : ℕ, u ++ (List.replicate i v).flatten ++ w ++ (List.replicate i x).flatten ++ y ∈ L := by
  obtain ⟨G, hG, rfl⟩ := h
  obtain ⟨R, hR⟩ := exists_selector_bound G.rules hG
  set p := (G.axioms.map List.length).sum +
    (G.rules.map fun r => (r.context.left ++ r.context.right).length).sum with hp
  refine ⟨p, R, fun z hz => ?_⟩
  refine G.language_ind (P := fun z => p < z.length → ∃ u v w x y : List T,
    z = u ++ v ++ w ++ x ++ y ∧ 0 < (v ++ x).length ∧ (v ++ x).length ≤ p ∧ w.length ≤ R ∧
      ∀ i : ℕ, u ++ (List.replicate i v).flatten ++ w ++ (List.replicate i x).flatten ++ y ∈
        G.language .internal) ?_ ?_ hz
  · intro a ha hlen
    have := List.le_sum_of_mem (List.mem_map_of_mem (f := List.length) ha)
    omega
  · intro u₀ v₀ hu₀ hstep ih hlen
    obtain ⟨pre, x₂, suf, rfl, r, hr, hsel, rfl⟩ := G.internalStep_iff.mp hstep
    have hc := List.le_sum_of_mem
      (List.mem_map_of_mem (f := fun r : ContextualRule T =>
        (r.context.left ++ r.context.right).length) hr)
    by_cases he : r.context.left ++ r.context.right = []
    · obtain ⟨hl, hr'⟩ := List.append_eq_nil_iff.mp he
      have hv : pre ++ r.context.adjoin x₂ ++ suf = pre ++ x₂ ++ suf := by
        simp [WordContext.adjoin, hl, hr']
      rw [hv] at hlen ⊢
      exact ih hlen
    · refine ⟨pre, r.context.left, x₂, r.context.right, suf,
        by simp [WordContext.adjoin, List.append_assoc], List.length_pos_iff.mpr he,
        by omega, hR r hr x₂ hsel, fun i => ?_⟩
      induction i with
      | zero => simpa using hu₀
      | succ i ih' =>
        have hstep' : G.Step .internal
            (pre ++ (List.replicate i r.context.left).flatten ++ x₂ ++
              (List.replicate i r.context.right).flatten ++ suf)
            (pre ++ (List.replicate i r.context.left).flatten ++ r.context.adjoin x₂ ++
              (List.replicate i r.context.right).flatten ++ suf) :=
          G.internalStep_iff.mpr ⟨pre ++ (List.replicate i r.context.left).flatten, x₂,
            (List.replicate i r.context.right).flatten ++ suf, by simp [List.append_assoc], r,
            hr, hsel, by simp [List.append_assoc]⟩
        have hmem := G.mem_language_of_step ih' hstep'
        have hL : (List.replicate (i + 1) r.context.left).flatten =
            (List.replicate i r.context.left).flatten ++ r.context.left := by
          rw [List.replicate_succ', List.flatten_append, List.flatten_singleton]
        have hR' : (List.replicate (i + 1) r.context.right).flatten =
            r.context.right ++ (List.replicate i r.context.right).flatten := by
          rw [List.replicate_succ, List.flatten_cons]
        rw [hL, hR']
        convert hmem using 1
        simp [WordContext.adjoin, List.append_assoc]

namespace Language

private theorem block_inj' {c e e' : T} {ρ ρ' : ℕ} {rest rest' : List T} (he : e ≠ c)
    (he' : e' ≠ c)
    (h : List.replicate ρ c ++ e :: rest = List.replicate ρ' c ++ e' :: rest') : ρ = ρ' := by
  induction ρ generalizing ρ' with
  | zero =>
    cases ρ' with
    | zero => rfl
    | succ ρ' =>
      simp only [List.replicate_zero, List.nil_append, List.replicate_succ, List.cons_append,
        List.cons.injEq] at h
      exact absurd h.1 he
  | succ ρ ih =>
    cases ρ' with
    | zero =>
      simp only [List.replicate_zero, List.nil_append, List.replicate_succ, List.cons_append,
        List.cons.injEq] at h
      exact absurd h.1.symm he'
    | succ ρ' =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
      rw [ih h]

/-- In `cᴺdᴹ`, no `d` is followed by `c`. -/
private theorem no_desc {c d : T} (hcd : c ≠ d) (N M : ℕ) (X Y : List T) :
    List.replicate N c ++ List.replicate M d ≠ X ++ d :: c :: Y := by
  induction N generalizing X with
  | zero =>
    intro h
    have : c ∈ List.replicate M d := by
      rw [List.replicate_zero, List.nil_append] at h
      rw [h]
      simp
    exact hcd (List.eq_of_mem_replicate this)
  | succ N ih =>
    intro h
    rcases X with _ | ⟨e, X⟩
    · simp only [List.replicate_succ, List.cons_append, List.nil_append, List.cons.injEq] at h
      exact hcd h.1
    · simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at h
      exact ih X h.2

/-- If the pumped window lies in the first half of `(cᴺdᴺ)²`, pumping down cannot give a word
`(cⁿdᵐ)²`: the second half `cᴺdᴺ` would contain the factor `dc`. -/
private theorem window_first_half {c d : T} (hcd : c ≠ d) {N n m : ℕ} (hn : 1 ≤ n)
    (hm : 1 ≤ m) {u v w x y : List T}
    (hz : u ++ v ++ w ++ x ++ y =
      (List.replicate N c ++ List.replicate N d) ++ (List.replicate N c ++ List.replicate N d))
    (hz0 : u ++ w ++ y =
      (List.replicate n c ++ List.replicate m d) ++ (List.replicate n c ++ List.replicate m d))
    (hpos : 0 < (v ++ x).length) (hwin : (u ++ v ++ w ++ x).length ≤ 2 * N) : False := by
  set H := List.replicate N c ++ List.replicate N d with hH
  set H0 := List.replicate n c ++ List.replicate m d with hH0
  have hHlen : H.length = 2 * N := by simp [hH]; omega
  have hlz := congrArg List.length hz
  have hlz0 := congrArg List.length hz0
  simp only [List.length_append] at hlz hlz0 hpos hwin
  obtain ⟨t, hHt, rfl⟩ : ∃ t, H = u ++ v ++ w ++ x ++ t ∧ y = t ++ H := by
    rcases List.append_eq_append_iff.mp hz with ⟨t, h1, h2⟩ | ⟨t, h1, h2⟩
    · exact ⟨t, h1, h2⟩
    · have : t = [] := List.eq_nil_of_length_eq_zero (by
        have := congrArg List.length h1
        simp only [List.length_append] at this
        omega)
      subst this
      simp only [List.append_nil] at h1
      exact ⟨[], by rw [← h1]; simp, by simpa using h2.symm⟩
  have hl0 : H0.length < H.length := by
    simp only [List.length_append] at hlz0 hlz
    omega
  obtain ⟨sfx, hH0s, hHs⟩ : ∃ sfx, H0 = u ++ w ++ t ++ sfx ∧ H = sfx ++ H0 := by
    have hz0' : (u ++ w ++ t) ++ H = H0 ++ H0 := by simpa [List.append_assoc] using hz0
    rcases List.append_eq_append_iff.mp hz0' with ⟨sfx, h1, h2⟩ | ⟨sfx, h1, h2⟩
    · exact ⟨sfx, h1, h2⟩
    · exfalso
      have := congrArg List.length h2
      simp only [List.length_append] at this
      omega
  have hsne : sfx ≠ [] := by
    intro h0
    rw [h0, List.nil_append] at hHs
    rw [hHs] at hl0
    omega
  obtain ⟨s', e, rfl⟩ : ∃ s' e, sfx = s' ++ [e] := by
    rcases List.eq_nil_or_concat sfx with h | ⟨s', e, h⟩
    · exact absurd h hsne
    · exact ⟨s', e, by rw [h, List.concat_eq_append]⟩
  have hed : e = d := by
    have h1 : (u ++ w ++ t ++ s') ++ [e] =
        (List.replicate n c ++ List.replicate (m - 1) d) ++ [d] := by
      rw [List.append_assoc (List.replicate n c), ← List.replicate_succ',
        Nat.sub_add_cancel hm, ← hH0, hH0s]
      simp [List.append_assoc]
    exact List.head_eq_of_cons_eq (List.append_inj' h1 rfl).2
  subst hed
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  apply no_desc hcd N N s' (List.replicate n' c ++ List.replicate m e)
  rw [← hH, hHs, hH0]
  simp [List.replicate_succ, List.append_assoc]

/-- A prefix `u` of `cᴺdᴺ⋯` longer than `N` fixes the first block of a word `cⁿdᵐ⋯` starting
with `u`: `n = N`. -/
private theorem prefix_block {c d : T} (hcd : c ≠ d) {N n m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m)
    {u r t K K' : List T} (hz : u ++ r = List.replicate N c ++ List.replicate N d ++ K)
    (hz0 : u ++ t = List.replicate n c ++ List.replicate m d ++ K') (hu : N < u.length) :
    n = N := by
  obtain ⟨u', rfl⟩ : ∃ u', u = List.replicate N c ++ d :: u' := by
    have hz' : u ++ r = List.replicate N c ++ (d :: (List.replicate (N - 1) d ++ K)) := by
      rw [hz, ← List.cons_append, ← List.replicate_succ, Nat.sub_add_cancel hN,
        List.append_assoc]
    rcases List.append_eq_append_iff.mp hz' with ⟨e, h1, -⟩ | ⟨e, h1, h2⟩
    · have := congrArg List.length h1
      simp only [List.length_append, List.length_replicate] at this
      omega
    · rcases e with _ | ⟨f, e⟩
      · simp only [List.append_nil] at h1
        subst h1
        simp only [List.length_replicate] at hu
        omega
      · simp only [List.cons_append, List.cons.injEq] at h2
        obtain ⟨rfl, -⟩ := h2
        exact ⟨e, h1⟩
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have h : List.replicate N c ++ d :: (u' ++ t) =
      List.replicate n c ++ d :: (List.replicate m' d ++ K') := by
    simpa [List.replicate_succ, List.append_assoc] using hz0
  exact (block_inj' (Ne.symm hcd) (Ne.symm hcd) h).symm

/-- **Lemma 3.4** (first strict inclusion) [EhrenfeuchtPaunRozenberg1997]: for distinct letters
`a, b`, `{aⁿbᵐaⁿbᵐ | n, m ≥ 1}` is not an internal contextual language with finite choice; it
violates the pumping property of Lemma 3.1. -/
theorem not_isContextualLanguage_internal_finite_crossSerial {a b : T} (hab : a ≠ b) :
    ¬ IsContextualLanguage .internal (fun S => Set.Finite (α := List T) S)
      (crossSerial a b a b) := by
  intro h
  obtain ⟨p, R, hp⟩ := h.internal_pumping_finite
  set N := p + R + 1 with hN
  set H := List.replicate N a ++ List.replicate N b with hH
  have hzL : H ++ H ∈ crossSerial a b a b :=
    ⟨N, N, by omega, by omega, by simp [hH, List.append_assoc]⟩
  obtain ⟨u, v, w, x, y, hz, hpos, hle, hw, hpump⟩ :=
    hp (H ++ H) hzL (by simp [hH]; omega)
  obtain ⟨n, m, hn, hm, hz0⟩ : u ++ w ++ y ∈ crossSerial a b a b := by
    simpa using hpump 0
  have hz0' : u ++ w ++ y =
      (List.replicate n a ++ List.replicate m b) ++ (List.replicate n a ++ List.replicate m b) := by
    rw [hz0]
    simp [List.append_assoc]
  have hlz := congrArg List.length hz
  have hlz0 := congrArg List.length hz0'
  simp only [List.length_append, List.length_replicate, hH] at hlz hlz0 hpos hle
  by_cases hA : (u ++ v ++ w ++ x).length ≤ 2 * N
  · exact window_first_half hab hn hm hz.symm hz0' (by simp only [List.length_append]; omega) hA
  by_cases hB : (y.reverse ++ x.reverse ++ w.reverse ++ v.reverse).length ≤ 2 * N
  · refine window_first_half (Ne.symm hab) hm hn (u := y.reverse) (v := x.reverse)
      (w := w.reverse) (x := v.reverse) (y := u.reverse) ?_ ?_
      (by simp only [List.length_append, List.length_reverse]; omega) hB
    · have := congrArg List.reverse hz.symm
      simpa [hH, List.append_assoc] using this
    · have := congrArg List.reverse hz0'
      simpa [List.append_assoc] using this
  simp only [List.length_append, List.length_reverse] at hA hB
  -- the window straddles the middle, so `u` and `y` determine `n = N` and `m = N`
  have hnN : n = N :=
    prefix_block hab (by omega) hm (r := v ++ w ++ x ++ y) (t := w ++ y)
      (K := H) (K' := List.replicate n a ++ List.replicate m b)
      (by simpa [hH, List.append_assoc] using hz.symm)
      (by simpa [List.append_assoc] using hz0')
      (by omega)
  have hmN : m = N :=
    prefix_block (Ne.symm hab) (by omega) hn (u := y.reverse)
      (r := x.reverse ++ w.reverse ++ v.reverse ++ u.reverse) (t := w.reverse ++ u.reverse)
      (K := List.replicate N b ++ List.replicate N a)
      (K' := List.replicate m b ++ List.replicate n a)
      (by simpa [hH, List.append_assoc] using congrArg List.reverse hz.symm)
      (by simpa [List.append_assoc] using congrArg List.reverse hz0')
      (by simp only [List.length_reverse]; omega)
  omega

/-- **Lemma 3.4** (first strict inclusion) [EhrenfeuchtPaunRozenberg1997]: `ICC(FIN) ⊊ ICC(REG)`,
witnessed by `{aⁿbᵐaⁿbᵐ | n, m ≥ 1}` for distinct letters `a, b`. -/
theorem crossSerial_mem_iccReg_not_mem_iccFin {a b : T} (hab : a ≠ b) :
    IsContextualLanguage .internal _root_.Language.IsRegular (crossSerial a b a b) ∧
      ¬ IsContextualLanguage .internal (fun S => Set.Finite (α := List T) S)
        (crossSerial a b a b) :=
  ⟨ContextualGrammar.isContextualLanguage_crossSerial a b a b,
    not_isContextualLanguage_internal_finite_crossSerial hab⟩

end Language


end Cslib
