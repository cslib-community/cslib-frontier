/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.Solid

/-!
# Solid codes inside `a⁺b⁺`

For two distinct letters `a` and `b`, a solid code contains at most one word of the form
`a^m b^n` with `m, n ≥ 1`. Jürgensen and Konstantinidis note this as the case `k = 0` of their
Lemma 11.1 on solid codes in `(0⁺1⁺)⁺`, `|C ∩ 0⁺1⁺| ≤ 1`
[JurgensenKonstantinidis1997, §11, p. 592]. Conversely every such word forms a solid code on its
own, since `a^m b^n` has no nonempty proper border. Together: a language contained in `a⁺b⁺` is a
solid code iff it has at most one element.

## Main results

* `IsSolid.subsingleton_blocks`: a solid code contains at most one word `a^m b^n`, `m, n ≥ 1`.
* `isSolid_singleton_blocks`: `{a^m b^n}` is a solid code for `m, n ≥ 1`.
* `isSolid_iff_subsingleton_of_subset_blocks`: a language inside `a⁺b⁺` is a solid code iff it
  has at most one element.
-/

@[expose] public section

namespace Cslib.Language

variable {α : Type*}

/-- The words `a^m b^n` with `m, n ≥ 1`, that is, the language `a⁺b⁺`. -/
def blocks (a b : α) : Set (List α) :=
  {w | ∃ m n, 0 < m ∧ 0 < n ∧ w = List.replicate m a ++ List.replicate n b}

theorem replicate_append_replicate_infix {a b : α} {m n p q : ℕ} (hmp : m ≤ p) (hnq : n ≤ q) :
    List.replicate m a ++ List.replicate n b <:+: List.replicate p a ++ List.replicate q b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmp
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hnq
  refine ⟨List.replicate d a, List.replicate e b, ?_⟩
  rw [Nat.add_comm m d, List.replicate_add, List.replicate_add]
  simp only [List.append_assoc]

/-- **[JurgensenKonstantinidis1997, §11, p. 592]** A solid code contains at most one word of
`a⁺b⁺`. -/
theorem IsSolid.subsingleton_blocks {K : Set (List α)} (hK : IsSolid K) (a b : α) :
    (K ∩ blocks a b).Subsingleton := by
  rintro x ⟨hx, m, n, hm, hn, rfl⟩ y ⟨hy, p, q, hp, hq, rfl⟩
  wlog hmp : m ≤ p generalizing m n p q
  · exact (this p q hp hq hy m n hm hn hx (by omega)).symm
  rcases le_total n q with hnq | hqn
  · exact hK.2.1 _ hx _ hy (replicate_append_replicate_infix hmp hnq)
  rcases hmp.eq_or_lt with rfl | hmp'
  · exact (hK.2.1 _ hy _ hx (replicate_append_replicate_infix le_rfl hqn)).symm
  rcases hqn.eq_or_lt with rfl | hqn'
  · exact hK.2.1 _ hx _ hy (replicate_append_replicate_infix hmp le_rfl)
  exfalso
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hmp'
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_lt hqn'
  refine hK.2.2 (List.replicate (d + 1) a) (List.replicate m a ++ List.replicate q b)
    (List.replicate (e + 1) b) (by simp) (by simp; omega) (by simp) ?_ ?_
  · rw [← List.append_assoc, ← List.replicate_add, Nat.add_comm (d + 1) m, ← Nat.add_assoc]
    exact hy
  · rw [List.append_assoc, ← List.replicate_add, ← Nat.add_assoc]
    exact hx

theorem getElem?_replicate_append_replicate {a b : α} {m n i : ℕ} :
    (List.replicate m a ++ List.replicate n b)[i]? =
      if i < m then some a else if i < m + n then some b else none := by
  rw [List.getElem?_append]
  split_ifs with h₁ h₂ <;> simp_all [List.getElem?_replicate]
  all_goals omega

/-- A word `a^m b^n` with `a ≠ b` and `m, n ≥ 1` has no nonempty proper border. -/
theorem not_overlap_replicate_append_replicate {a b : α} (hab : a ≠ b) {m n : ℕ} (hm : 0 < m)
    (hn : 0 < n)
    {u₁ u₂ u₃ : List α} (h₁ : u₁ ≠ []) (h₂ : u₂ ≠ [])
    (h₁₂ : u₁ ++ u₂ = List.replicate m a ++ List.replicate n b)
    (h₂₃ : u₂ ++ u₃ = List.replicate m a ++ List.replicate n b) : False := by
  -- The word has period `s = |u₁|` on the first `|u₂|` positions.
  have hper : ∀ i < u₂.length, (u₁ ++ u₂)[u₁.length + i]? = (u₂ ++ u₃)[i]? := by
    intro i hi
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left hi]
  rw [h₁₂, h₂₃] at hper
  have hlen : u₁.length + u₂.length = m + n := by
    simpa using congrArg List.length h₁₂
  have hs : 0 < u₁.length := List.length_pos_iff.mpr h₁
  have hs₂ : 0 < u₂.length := List.length_pos_iff.mpr h₂
  -- Position `0` forces `s < m`, then position `m - s` gives `a = b`.
  have hsm : u₁.length < m := by
    by_contra hge
    have h0 := hper 0 hs₂
    simp only [getElem?_replicate_append_replicate, Nat.add_zero, hge, hm,
      show u₁.length < m + n by omega, ↓reduceIte, Option.some.injEq] at h0
    exact hab h0.symm
  have h1 := hper (m - u₁.length) (by omega)
  simp only [getElem?_replicate_append_replicate, show ¬u₁.length + (m - u₁.length) < m by omega,
    show u₁.length + (m - u₁.length) < m + n by omega, show m - u₁.length < m by omega,
    ↓reduceIte, Option.some.injEq] at h1
  exact hab h1.symm

/-- **[JurgensenKonstantinidis1997, Lemma 11.1, `k = 0`]** For distinct letters `a` and `b`
and `m, n ≥ 1`, the singleton `{a^m b^n}` is a solid code. -/
theorem isSolid_singleton_blocks {a b : α} (hab : a ≠ b) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    IsSolid {List.replicate m a ++ List.replicate n b} := by
  refine ⟨fun h => ?_, fun x hx y hy _ => hx.trans hy.symm, ?_⟩
  · have := congrArg List.length (Set.mem_singleton_iff.mp h)
    simp at this
    omega
  · intro u₁ u₂ u₃ h₁ h₂ _ h₁₂ h₂₃
    exact not_overlap_replicate_append_replicate hab hm hn h₁ h₂ h₁₂ h₂₃

/-- **[JurgensenKonstantinidis1997, §11, p. 592]** For distinct letters `a` and `b`, a language
contained in `a⁺b⁺` is a solid code iff it has at most one element. -/
theorem isSolid_iff_subsingleton_of_subset_blocks {a b : α} (hab : a ≠ b) {K : Set (List α)}
    (hK : K ⊆ blocks a b) : IsSolid K ↔ K.Subsingleton := by
  refine ⟨fun h => fun x hx y hy => h.subsingleton_blocks a b ⟨hx, hK hx⟩ ⟨hy, hK hy⟩,
    fun h => ?_⟩
  rcases h.eq_empty_or_singleton with rfl | ⟨w, rfl⟩
  · exact ⟨id, fun x hx => hx.elim, fun _ _ _ _ _ _ hx => hx.elim⟩
  · obtain ⟨m, n, hm, hn, rfl⟩ := hK (Set.mem_singleton _)
    exact isSolid_singleton_blocks hab hm hn

end Cslib.Language
