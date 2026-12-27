/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Debate.SAT.CubicBipartite
public import CslibFrontier.GameTheory.Debate.SAT.Switch

/-!
# Ordered switches on a cubic graph

`switchCount` counts ordered edge pairs, and `Switch.cubic` shows that a switch preserves
degree three. The involution `reverseMarked` lets the comparison of adjacent corank
classes count a graph together with its chosen switch [HeckettCostaWaldchen2026, Appendix A].

Reversal pairs switches in the comparison of adjacent corank layers.

## Main definitions

* `switchCount`
* `Switch.reverse`

## Main results

* `Switch.cubic`
* `reverseMarked_involutive`

## References

* [HeckettCostaWaldchen2026, A.7, pp. 37 to 39]
-/

public section
namespace Cslib.GameTheory.Debate.SAT

open Finset
noncomputable section

variable {N : ℕ}

variable (G : Fin N → Fin N → Prop)

open Classical in
/-- `switchCount G P` counts the ordered pairs of edges of `G` that form a switch satisfying
`P`. -/
@[expose] def switchCount (P : Switch G → Prop) : ℕ :=
  #{p : (Fin N × Fin N) × (Fin N × Fin N) |
    ∃ s : Switch G, ((s.i, s.a), (s.j, s.b)) = p ∧ P s}

variable {G}

/-- `s.reverse` is the switch on the new graph that exchanges the columns back while keeping the
rows in their original order. -/
@[expose] def Switch.reverse (s : Switch G) : Switch s.switched where
  i := s.i
  j := s.j
  a := s.b
  b := s.a
  ia := Or.inl ⟨rfl, rfl⟩
  jb := Or.inr (Or.inl ⟨rfl, rfl⟩)
  ib := by
    simp [switched, s.rows, s.cols]
  ja := by
    simp [switched, s.rows.symm, s.cols.symm]

/-- Applying the reverse switch to the new graph recovers the original relation. -/
theorem Switch.reverse_switched (s : Switch G) : s.reverse.switched = G := by
  funext i a
  apply propext
  simp only [switched, reverse]
  have := s.ia
  have := s.jb
  have := s.ib
  have := s.ja
  grind

/-- `reverseMarked` sends a graph and its chosen switch to the resulting graph and the reverse
switch. -/
@[expose] def reverseMarked (p : Σ R : Fin N → Fin N → Prop, Switch R) :
    Σ R : Fin N → Fin N → Prop, Switch R :=
  ⟨p.2.switched, p.2.reverse⟩

private theorem marked_eq {p q : Σ R : Fin N → Fin N → Prop, Switch R}
    (h : p.1 = q.1) (hi : p.2.i = q.2.i) (hj : p.2.j = q.2.j)
    (ha : p.2.a = q.2.a) (hb : p.2.b = q.2.b) : p = q := by
  rcases p with ⟨G, i, j, a, b, _⟩
  rcases q with ⟨R, k, l, c, d, _⟩
  simp only at h hi hj ha hb
  subst_vars
  rfl

/-- Reversing twice recovers both the graph and its chosen ordered switch. -/
theorem reverseMarked_involutive : Function.Involutive (reverseMarked (N := N)) := by
  rintro ⟨G, s⟩
  exact marked_eq s.reverse_switched rfl rfl rfl rfl

/-- A switch preserves degree three in every row and column of a cubic bipartite graph. -/
theorem Switch.cubic (s : Switch G) (hd : CubicBipartite G) : CubicBipartite s.switched := by
  classical
  rw [cubicBipartite_iff_card_filter] at hd ⊢
  have hi := s.rows
  have ha := s.cols
  have := s.ia
  have := s.jb
  have := s.ib
  have := s.ja
  constructor
  · intro i
    rw [← hd.1 i]
    let e := if i = s.i ∨ i = s.j then Equiv.swap s.a s.b else Equiv.refl _
    apply card_equiv e
    intro a
    simp only [mem_filter, mem_univ, true_and, switched, e]
    split <;> simp only [Equiv.refl_apply, Equiv.swap_apply_def] <;> grind
  · intro a
    rw [← hd.2 a]
    let e := if a = s.a ∨ a = s.b then Equiv.swap s.i s.j else Equiv.refl _
    apply card_equiv e
    intro i
    simp only [mem_filter, mem_univ, true_and, switched, e]
    split <;> simp only [Equiv.refl_apply, Equiv.swap_apply_def] <;> grind

private example : ¬ BalancedSpace (⊤ : Submodule (ZMod 2) (Fin 4 → ZMod 2)) := by
  intro h
  have h₁ : hammingNorm (fun _ : Fin 4 => (1 : ZMod 2)) = 4 := by decide
  have h₂ := (h (fun _ => 1) (by simp) (by decide)).2
  omega

open Classical in
private example (U : Submodule (ZMod 2) (Fin N → ZMod 2)) (i : Fin N) :
    (i, i) ∈ tiedPairs U := by
  simp [tiedPairs]

open Matrix in
-- Two equal rows give a kernel vector on each side. Swapping the corner edges
-- raises the rank by one, so the reverse switch meets the hypothesis of Lemma A.5.
private example :
    ∃ (G : Fin 3 → Fin 3 → Prop) (d : ∀ i j, Decidable (G i j)) (s : Switch G),
      letI := d
      (parityCoeffMatrix s.switched).rank = (parityCoeffMatrix G).rank + 1 ∧
      ∃ y, parityCoeffMatrix s.switched *ᵥ y = unitPair s.i s.j ∧ y s.b ≠ y s.a := by
  let G (i j : Fin 3) := (i = 2 ↔ j = 2)
  let _ : ∀ i j, Decidable (G i j) := fun i j => by unfold G; infer_instance
  let s : Switch G := ⟨0, 2, 0, 2, by decide +revert, by decide +revert,
    by decide +revert, by decide +revert⟩
  let v := unitPair (0 : Fin 3) 1
  have hv : parityCoeffMatrix G *ᵥ v = 0 := by
    funext i
    fin_cases i <;> decide +kernel
  have hw : (parityCoeffMatrix G)ᵀ *ᵥ v = 0 := by
    funext i
    fin_cases i <;> decide +kernel
  have hn : v 0 ≠ v 2 := by decide +revert
  have hr := (s.lower ⟨v, hw, hn⟩ ⟨v, hv, hn⟩).2.1
  have he : parityCoeffMatrix s.reverse.switched = parityCoeffMatrix G := by
    congr 1
    exact s.reverse_switched
  have ha := s.reverse.raise (by rw [he, hr]; exact Nat.lt_succ_self _)
  obtain ⟨y, hy⟩ := ha.2.1
  exact ⟨G, inferInstance, s, hr, y, hy, ha.2.2 y hy⟩

end

end Cslib.GameTheory.Debate.SAT
