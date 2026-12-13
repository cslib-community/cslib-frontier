/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import Mathlib.Computability.DFA
public import CslibFrontier.Init

/-!
# The classical pumping condition does not imply regularity

Yu's Example 4.1 [Yu1997, §4.1]: for an arbitrary language `L ⊆ Σ*` and a fresh letter `#`,
the language `L# = #⁺ L ∪ Σ*` satisfies the pumping condition of Lemma 4.1 with constant `1`,
yet `L#` is regular only if `L` is. Taking `L` nonregular gives nonregular languages that
satisfy the classical pumping lemma.

## Main definitions

* `Language.hashPad L`: the language `L# = #⁺ L ∪ Σ*` over `Option α`, with `none` as `#`.
* `Language.SatisfiesPumping L k`: the pumping condition of [Yu1997, §4.1, Lemma 4.1].

## Main results

* `Language.satisfiesPumping_hashPad` [Yu1997, §4.1, Example 4.1]: `L#` pumps with `k = 1`.
* `Language.IsRegular.of_hashPad` [Yu1997, §4.1, Example 4.1]: if `L#` is regular, so is `L`.
* `Language.exists_satisfiesPumping_not_isRegular`: a nonregular `L` yields a nonregular
  language satisfying the pumping condition.
* `Language.not_pumping_in_context_hashPad_anbn` [Yu1997, §4.1, p. 85]: for `L = {aⁿ bⁿ}`,
  `L#` violates the pumping-in-context condition of Lemma 4.2, so Lemma 4.2 is strictly stronger.

## Implementation notes

Yu shows `L = h(L# ∩ #⁺Σ*)` for the morphism erasing `#`. We instead read `L` off a DFA for
`L#` directly: start in the state reached after one `#` and feed `some a` for each letter `a`,
so `u ∈ L ↔ # u ∈ L#`.

## References

* [S. Yu, *Regular Languages*, Handbook of Formal Languages, Vol. 1, Ch. 2, §4.1][Yu1997]
-/

@[expose] public section

namespace Language

variable {α : Type*}

/-- Yu's `L# = #⁺ L ∪ Σ*` [Yu1997, §4.1, Example 4.1], over `Option α` with `none` as `#`. -/
def hashPad (L : Language α) : Language (Option α) :=
  {w | (∃ n : ℕ, ∃ u ∈ L, w = List.replicate (n + 1) none ++ u.map some) ∨ none ∉ w}

/-- The pumping condition of [Yu1997, §4.1, Lemma 4.1] with constant `k`: every word of `L` of
length at least `k` factors as `x y z` with `|x y| ≤ k`, `y` nonempty and `x yᵗ z ∈ L` for all
`t ≥ 0`. -/
def SatisfiesPumping (L : Language α) (k : ℕ) : Prop :=
  ∀ w ∈ L, k ≤ w.length → ∃ x y z : List α, w = x ++ y ++ z ∧ (x ++ y).length ≤ k ∧ y ≠ [] ∧
    ∀ t : ℕ, x ++ (List.replicate t y).flatten ++ z ∈ L

end Language

end

public section

namespace Language

variable {α : Type*}

private theorem flatten_replicate_singleton (c : α) (t : ℕ) :
    (List.replicate t [c]).flatten = List.replicate t c := by
  induction t with
  | zero => rfl
  | succ t ih => simp [List.replicate_succ, ih]

/-- `L#` satisfies the pumping condition of Lemma 4.1 with constant `1`
[Yu1997, §4.1, Example 4.1]. -/
theorem satisfiesPumping_hashPad (L : Language α) : L.hashPad.SatisfiesPumping 1 := by
  rintro w (⟨n, u, hu, rfl⟩ | hw) hlen
  · refine ⟨[], [none], List.replicate n none ++ u.map some, ?_, by simp, by simp, fun t => ?_⟩
    · simp [List.replicate_succ]
    · rw [flatten_replicate_singleton]
      cases t with
      | zero =>
        cases n with
        | zero => exact Or.inr (by simp)
        | succ n => exact Or.inl ⟨n, u, hu, by simp⟩
      | succ t =>
        refine Or.inl ⟨t + n, u, hu, ?_⟩
        rw [Nat.add_right_comm]
        simp only [List.nil_append, ← List.append_assoc, List.replicate_append_replicate]
  · obtain ⟨c, w', rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos hlen)
    refine ⟨[], [c], w', by simp, by simp, by simp, fun t => Or.inr ?_⟩
    have hc : c ≠ none := fun h => hw (h ▸ List.mem_cons_self ..)
    have hw' : none ∉ w' := fun h => hw (List.mem_cons_of_mem _ h)
    rw [flatten_replicate_singleton]
    simp only [List.nil_append, List.mem_append, List.mem_replicate, not_or]
    exact ⟨fun h => hc h.2.symm, hw'⟩

private theorem cons_none_map_mem_hashPad {L : Language α} {u : List α} :
    none :: u.map some ∈ L.hashPad ↔ u ∈ L := by
  constructor
  · rintro (⟨n, v, hv, h⟩ | h)
    · cases n with
      | zero =>
        obtain rfl : u = v :=
          List.map_injective_iff.mpr (Option.some_injective α) (by simpa using h)
        exact hv
      | succ n =>
        simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
        cases u with
        | nil => simp at h
        | cons a u => simp at h
    · exact absurd (List.mem_cons_self ..) h
  · exact fun hu => Or.inl ⟨0, u, hu, by simp⟩

/-- If `L#` is regular then so is `L` [Yu1997, §4.1, Example 4.1]. -/
theorem IsRegular.of_hashPad {L : Language α} (h : L.hashPad.IsRegular) : L.IsRegular := by
  obtain ⟨σ, _, M, hM⟩ := h
  refine ⟨σ, inferInstance, ⟨fun s a => M.step s (some a), M.step M.start none, M.accept⟩, ?_⟩
  ext u
  have key : ∀ s, (⟨fun s a => M.step s (some a), M.step M.start none, M.accept⟩ :
      DFA α σ).evalFrom s u = M.evalFrom s (u.map some) := by
    induction u with
    | nil => simp
    | cons a u ih => intro s; simp [DFA.evalFrom_cons, ih]
  change (DFA.evalFrom _ _ u) ∈ M.accept ↔ u ∈ L
  rw [key, ← cons_none_map_mem_hashPad, ← hM]
  rfl

/-- **The pumping lemma is not sufficient** [Yu1997, §4.1, Example 4.1]: a nonregular language
`L` yields the nonregular language `L#` satisfying the pumping condition with constant `1`. -/
theorem exists_satisfiesPumping_not_isRegular {L : Language α} (hL : ¬ L.IsRegular) :
    L.hashPad.SatisfiesPumping 1 ∧ ¬ L.hashPad.IsRegular :=
  ⟨satisfiesPumping_hashPad L, fun h => hL h.of_hashPad⟩

/-- `L#` for `L = {aⁿ bⁿ}` violates the pumping-in-context condition of Lemma 4.2
[Yu1997, §4.1, p. 85]: take the context `#` before and `bᵏ` after the factor `aᵏ`. -/
theorem not_pumping_in_context_hashPad_anbn {a b : α} (hab : a ≠ b) :
    ¬ ∃ k : ℕ, ∀ u v w : List (Option α), k ≤ w.length → ∃ x y z : List (Option α),
      w = x ++ y ++ z ∧ y ≠ [] ∧ ∀ t : ℕ, u ++ x ++ (List.replicate t y).flatten ++ z ++ v ∈
        hashPad ({w | ∃ n, w = List.replicate n a ++ List.replicate n b} : Language α) ↔
        u ++ w ++ v ∈
        hashPad ({w | ∃ n, w = List.replicate n a ++ List.replicate n b} : Language α) := by
  classical
  rintro ⟨k, hk⟩
  obtain ⟨x, y, z, hw, hy, ht⟩ := hk [none] ((List.replicate k b).map some)
    ((List.replicate k a).map some) (by simp)
  rw [List.map_replicate] at hw
  have hxz : x ++ z = List.replicate (x ++ z).length (some a) :=
    List.eq_replicate_iff.mpr ⟨rfl, fun c hc => by
      have : c ∈ List.replicate k (some a) := by
        rw [hw]; simp only [List.mem_append] at hc ⊢; tauto
      exact List.eq_of_mem_replicate this⟩
  have hlen := congrArg List.length hw
  simp only [List.length_replicate, List.length_append] at hlen
  have hy0 := List.length_pos_of_ne_nil hy
  have h0 := ht 0
  simp only [List.replicate_zero, List.flatten_nil, List.append_nil, List.append_assoc] at h0
  rw [← List.append_assoc x z, hxz, ← List.map_replicate, ← List.map_append,
    List.singleton_append] at h0
  obtain ⟨n, hn⟩ := cons_none_map_mem_hashPad.mp
    (h0.mpr (Or.inl ⟨0, List.replicate k a ++ List.replicate k b, ⟨k, rfl⟩, by simp⟩))
  have hb := congrArg (List.count b) hn
  have ha := congrArg (List.count a) hn
  simp only [List.count_append, List.count_replicate, beq_iff_eq, hab, Ne.symm hab,
    ite_true, ite_false, add_zero, zero_add] at ha hb
  simp only [List.length_append] at ha
  omega

end Language
