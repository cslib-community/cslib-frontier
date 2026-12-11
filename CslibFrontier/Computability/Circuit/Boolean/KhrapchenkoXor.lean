/-
Copyright (c) 2026 Alexej Hörner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexej Hörner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Khrapchenko
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Khrapchenko's bound for formulas with few XOR gates

Khrapchenko's bound (`Cslib.Circuits.Formula.sq_card_hammingEdges_le`) fails over the full binary
basis `B₂` (`Cslib.Circuits.fullSignature 2 Bool`): parity of `n` bits has a `B₂` formula with `n`
leaves (`Cslib.Circuits.Boolean.b2FormulaSize_parity`). The only obstruction is the XOR gates.
Call a binary operation of `B₂` an *XOR gate* if it changes whenever either of its arguments
changes, that is, if it is `x ⊕ y` or `¬(x ⊕ y)`; `Formula.xorCost` charges `1` for these and
`0` for every other operation, so `F.cost xorCost` counts the XOR gates of `F`.

A `B₂` formula with `k` XOR gates and leaf size `L` that is true on `A` and false on `B` satisfies
`|E(A, B)| ^ 2 ≤ (k + 1) L |A| |B|`, where `E(A, B)` are the pairs of `A × B` at Hamming distance
one (`Formula.sq_card_hammingEdges_le_xorCost`). For `k = 0` this is Khrapchenko's bound
[Khrapchenko1971b], [Jukna, Section 6.8][Jukna2012], extended from De Morgan gates to all binary
gates other than XOR. Consequently a `B₂` formula with `k` XOR gates computing the parity of `n`
bits has `n ^ 2 ≤ (k + 1) L` (`Boolean.sq_le_mul_leafSize_of_computes_parity_b2`). This
interpolates between `n ^ 2 ≤ L` for De Morgan formulas
(`Boolean.sq_le_leafSize_of_computes_parity`) and `n ≤ L` with `n - 1` XOR gates, and it is tight
for every `k`: splitting the `n = (k + 1) m` bits into `k + 1` blocks, with `m` a power of two,
computing the parity of each block by a De Morgan formula of leaf size `m ^ 2`
(`Boolean.isLeast_leafSize_parity_two_pow`) and joining the blocks with `k` XOR gates gives
`L = (k + 1) m ^ 2 = n ^ 2 / (k + 1)`.

The proof is the induction of Khrapchenko's bound. At a binary gate `g(u, v)`, an edge between
`A` and `B` changes `u` or leaves `u` fixed and changes `v`. If `g` is not an XOR gate, fixing
one argument to a suitable value `t` makes `g` constant, so `A` or `B` avoids that value; then the
edges of `u` and of `v` lie in two rectangles with a common side, and the Cauchy–Schwarz step costs
nothing, as for AND and OR. At an XOR gate the edges of `u` and the edges of `v` each spread over
all of `A × B`, and the Cauchy–Schwarz step adds the two constants, which is where the `+ 1` per
XOR gate comes from.

## Main definitions

* `Cslib.Circuits.Formula.xorCost`: weight `1` on the XOR gates of `B₂`, `0` elsewhere.

## Main results

* `Cslib.Circuits.Formula.sq_card_hammingEdges_le_xorCost`: Khrapchenko's bound for `B₂`
  formulas with `k` XOR gates.
* `Cslib.Circuits.Boolean.sq_le_mul_leafSize_of_computes_parity_b2`: a `B₂` formula with `k` XOR
  gates computing parity has leaf size at least `n ^ 2 / (k + 1)`.

## References

* [V. M. Khrapchenko, *Method of determining lower bounds for the complexity of
  Π-schemes*][Khrapchenko1971b]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*][Jukna2012]
-/

@[expose] public section

namespace Cslib.Circuits

open Finset

variable {n : ℕ} {A B : Finset (BitString n)}

namespace Formula

/-- Weight `1` on the *XOR gates* of `B₂`, the binary operations that change whenever either
argument changes (`x ⊕ y` and `¬(x ⊕ y)`), and `0` on all other operations, constants included.
`F.cost xorCost` is the number of XOR gates of `F`. -/
def xorCost : (fullSignature 2 Bool).Op → ℕ
  | .con _ => 0
  | .fn op => if ∀ x y : Bool, op ![!x, y] ≠ op ![x, y] ∧ op ![x, !y] ≠ op ![x, y] then 1 else 0

/-- XOR is an XOR gate. -/
example : xorCost (.fn fun v : Fin 2 → Bool => v 0 ^^ v 1) = 1 := by decide

/-- AND, OR, negation and projections are not. -/
example : xorCost (.fn fun v : Fin 2 → Bool => v 0 && v 1) = 0 ∧
    xorCost (.fn fun v : Fin 2 → Bool => v 0 || !v 1) = 0 ∧
    xorCost (.fn fun v : Fin 2 → Bool => !v 0) = 0 := by decide

/-- Khrapchenko's bound with constant `c` and leaf size `L` for a function `u`: whenever `u`
separates `A` from `B`, there are at most `√(c L |A| |B|)` edges between them. -/
private def KhrBound (u : BitString n → Bool) (c L : ℕ) : Prop :=
  ∀ A B : Finset (BitString n), (∀ a ∈ A, ∀ b ∈ B, u a ≠ u b) →
    #(hammingEdges A B) ^ 2 ≤ c * L * #A * #B

private theorem KhrBound.mono {u : BitString n → Bool} {c c' L : ℕ} (h : KhrBound u c L)
    (hc : c ≤ c') : KhrBound u c' L := fun A B hAB =>
  (h A B hAB).trans (by gcongr)

/-- The Cauchy–Schwarz step: if `e₁ ^ 2 ≤ p₁ q₁` and `e₂ ^ 2 ≤ p₂ q₂`, then
`(e₁ + e₂) ^ 2 ≤ (p₁ + p₂) (q₁ + q₂)`. -/
private theorem sq_add_le_mul_add {e₁ e₂ p₁ p₂ q₁ q₂ : ℕ} (h₁ : e₁ ^ 2 ≤ p₁ * q₁)
    (h₂ : e₂ ^ 2 ≤ p₂ * q₂) : (e₁ + e₂) ^ 2 ≤ (p₁ + p₂) * (q₁ + q₂) := by
  have h4 : 4 * ((p₁ * q₂) * (p₂ * q₁)) ≤ (p₁ * q₂ + p₂ * q₁) ^ 2 := by
    zify
    nlinarith [sq_nonneg ((p₁ * q₂ : ℤ) - p₂ * q₁)]
  have hX : (2 * (e₁ * e₂)) ^ 2 ≤ (p₁ * q₂ + p₂ * q₁) ^ 2 :=
    calc (2 * (e₁ * e₂)) ^ 2 = 4 * (e₁ ^ 2 * e₂ ^ 2) := by ring
      _ ≤ 4 * ((p₁ * q₁) * (p₂ * q₂)) := by gcongr
      _ = 4 * ((p₁ * q₂) * (p₂ * q₁)) := by ring
      _ ≤ _ := h4
  have h₃ := (Nat.pow_le_pow_iff_left two_ne_zero).1 hX
  calc (e₁ + e₂) ^ 2 = e₁ ^ 2 + 2 * (e₁ * e₂) + e₂ ^ 2 := by ring
    _ ≤ p₁ * q₁ + (p₁ * q₂ + p₂ * q₁) + p₂ * q₂ := by gcongr
    _ = (p₁ + p₂) * (q₁ + q₂) := by ring

/-- Splitting `A` splits the edges. -/
private theorem card_hammingEdges_filter_add_filter_not_left (p : BitString n → Prop)
    [DecidablePred p] :
    #(hammingEdges (A.filter p) B) + #(hammingEdges (A.filter fun a => ¬p a) B) =
      #(hammingEdges A B) := by
  rw [card_hammingEdges_comm _ B, card_hammingEdges_comm _ B, card_hammingEdges_comm A B]
  exact card_hammingEdges_filter_add_card_hammingEdges_filter_not p

/-- Bounds with the same constant on the two parts of `A` add up. -/
private theorem sq_card_hammingEdges_le_of_split_left (p : BitString n → Prop) [DecidablePred p]
    {c L₁ L₂ : ℕ} (h₁ : #(hammingEdges (A.filter p) B) ^ 2 ≤ c * L₁ * #(A.filter p) * #B)
    (h₂ : #(hammingEdges (A.filter fun a => ¬p a) B) ^ 2 ≤
      c * L₂ * #(A.filter fun a => ¬p a) * #B) :
    #(hammingEdges A B) ^ 2 ≤ c * (L₁ + L₂) * #A * #B := by
  rw [← card_hammingEdges_filter_add_filter_not_left p,
    ← card_filter_add_card_filter_not (s := A) p]
  exact (sq_add_le_mul_add (p₁ := L₁) (q₁ := c * #(A.filter p) * #B) (p₂ := L₂)
    (q₂ := c * #(A.filter fun a => ¬p a) * #B) (h₁.trans_eq (by ring))
    (h₂.trans_eq (by ring))).trans_eq (by ring)

private theorem khrBound_input (i : Fin n) : KhrBound (fun x : BitString n => x i) 1 1 := by
  intro A B h
  rcases A.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
  · simp [hammingEdges]
  rcases B.eq_empty_or_nonempty with rfl | ⟨b₀, hb₀⟩
  · simp [hammingEdges]
  have hA (a) (ha : a ∈ A) : a i = a₀ i :=
    (Bool.eq_not_of_ne (h a ha b₀ hb₀)).trans (Bool.eq_not_of_ne (h a₀ ha₀ b₀ hb₀)).symm
  have hB (b) (hb : b ∈ B) : b i = !a₀ i := by
    have h' : a₀ i ≠ b i := h a₀ ha₀ b hb
    revert h'
    cases a₀ i <;> cases b i <;> decide
  cases hs : a₀ i
  · rw [card_hammingEdges_comm]
    refine ((Formula.input i : Formula Boolean.signature n).sq_card_hammingEdges_le
      (A := B) (B := A) (fun b hb => ?_) fun a ha => ?_).trans_eq ?_
    · simpa [hs] using hB b hb
    · simpa [hs] using hA a ha
    · simp only [leafSize_input]; ring
  · refine ((Formula.input i : Formula Boolean.signature n).sq_card_hammingEdges_le
      (A := A) (B := B) (fun a ha => ?_) fun b hb => ?_).trans_eq ?_
    · simpa [hs] using hA a ha
    · simpa [hs] using hB b hb
    · simp only [leafSize_input]

/-- At any binary gate the constants add: the edges where `u` changes lie in
`{u = 1} × {u = 0} ∪ {u = 0} × {u = 1}`, the others in `{u = 1} × {u = 1} ∪ {u = 0} × {u = 0}`,
where `v` changes. -/
private theorem khrBound_gate_add {u v : BitString n → Bool} {G : Bool → Bool → Bool}
    {c₁ c₂ L₁ L₂ : ℕ} (hu : KhrBound u c₁ L₁) (hv : KhrBound v c₂ L₂) :
    KhrBound (fun x => G (u x) (v x)) (c₁ + c₂) (L₁ + L₂) := by
  intro A B h
  set A₁ := A.filter fun a => u a = true
  set A₀ := A.filter fun a => ¬u a = true
  set B₁ := B.filter fun b => u b = true
  set B₀ := B.filter fun b => ¬u b = true
  have hE : #(hammingEdges A B) = (#(hammingEdges A₁ B₀) + #(hammingEdges A₀ B₁)) +
      (#(hammingEdges A₁ B₁) + #(hammingEdges A₀ B₀)) := by
    have e₁ : #(hammingEdges A B₁) + #(hammingEdges A B₀) = #(hammingEdges A B) :=
      card_hammingEdges_filter_add_card_hammingEdges_filter_not _
    have e₂ : #(hammingEdges A₁ B₁) + #(hammingEdges A₀ B₁) = #(hammingEdges A B₁) :=
      card_hammingEdges_filter_add_filter_not_left _
    have e₃ : #(hammingEdges A₁ B₀) + #(hammingEdges A₀ B₀) = #(hammingEdges A B₀) :=
      card_hammingEdges_filter_add_filter_not_left _
    omega
  have hAc : #A₁ + #A₀ = #A := card_filter_add_card_filter_not _
  have hBc : #B₁ + #B₀ = #B := card_filter_add_card_filter_not _
  have mem {S : Finset (BitString n)} {q : BitString n → Prop} [DecidablePred q] {x}
      (hx : x ∈ S.filter q) : x ∈ S ∧ q x := mem_filter.1 hx
  -- edges along which `u` changes
  have e₁ := hu A₁ B₀ fun a ha b hb => by rw [(mem ha).2]; exact Ne.symm (mem hb).2
  have e₂ := hu A₀ B₁ fun a ha b hb => by rw [(mem hb).2]; exact (mem ha).2
  -- edges along which `u` stays and `v` changes
  have e₃ := hv A₁ B₁ fun a ha b hb hab =>
    h a (mem ha).1 b (mem hb).1 (by
      change G (u a) (v a) = G (u b) (v b)
      rw [(mem ha).2, (mem hb).2, hab])
  have e₄ := hv A₀ B₀ fun a ha b hb hab =>
    h a (mem ha).1 b (mem hb).1 (by
      change G (u a) (v a) = G (u b) (v b)
      rw [Bool.eq_not_of_ne (mem ha).2, Bool.eq_not_of_ne (mem hb).2, hab])
  have hx := sq_add_le_mul_add (p₁ := c₁ * L₁ * #A₁) (q₁ := #B₀) (p₂ := c₁ * L₁ * #A₀)
    (q₂ := #B₁) (e₁.trans_eq (by ring)) (e₂.trans_eq (by ring))
  have hy := sq_add_le_mul_add (p₁ := c₂ * L₂ * #A₁) (q₁ := #B₁) (p₂ := c₂ * L₂ * #A₀)
    (q₂ := #B₀) (e₃.trans_eq (by ring)) (e₄.trans_eq (by ring))
  rw [hE]
  refine (sq_add_le_mul_add (p₁ := c₁ * #A * #B) (q₁ := L₁) (p₂ := c₂ * #A * #B) (q₂ := L₂)
    (hx.trans_eq ?_) (hy.trans_eq ?_)).trans_eq (by ring)
  · rw [← hAc, ← hBc]; ring
  · rw [← hAc, ← hBc]; ring

/-- At a gate that is constant once its first argument is `t`, the constants do not add: one of
`A`, `B` avoids `u = t`, and the edges of `u` and of `v` lie in two rectangles with a common
side. -/
private theorem khrBound_gate_of_const {u v : BitString n → Bool} {G : Bool → Bool → Bool}
    {c L₁ L₂ : ℕ} (hu : KhrBound u c L₁) (hv : KhrBound v c L₂) {t : Bool}
    (ht : G t false = G t true) : KhrBound (fun x => G (u x) (v x)) c (L₁ + L₂) := by
  have hG (y z : Bool) : G t y = G t z := by cases y <;> cases z <;> simp [ht]
  have key {A B : Finset (BitString n)} (h : ∀ a ∈ A, ∀ b ∈ B, G (u a) (v a) ≠ G (u b) (v b))
      (hB : ∀ b ∈ B, u b ≠ t) : #(hammingEdges A B) ^ 2 ≤ c * (L₁ + L₂) * #A * #B := by
    refine sq_card_hammingEdges_le_of_split_left (fun a => u a = t)
      (hu _ _ fun a ha b hb => ?_) (hv _ _ fun a ha b hb hab => ?_)
    · rw [(mem_filter.1 ha).2]; exact Ne.symm (hB b hb)
    · refine h a (mem_filter.1 ha).1 b hb ?_
      rw [Bool.eq_not_of_ne (mem_filter.1 ha).2, Bool.eq_not_of_ne (hB b hb), hab]
  intro A B h
  by_cases hB : ∀ b ∈ B, u b ≠ t
  · exact key h hB
  · simp only [ne_eq, not_forall, not_not] at hB
    obtain ⟨b₀, hb₀, hb₀t⟩ := hB
    have hA (a) (ha : a ∈ A) : u a ≠ t := fun hat =>
      h a ha b₀ hb₀ (by
        change G (u a) (v a) = G (u b₀) (v b₀)
        rw [hat, hb₀t]; exact hG _ _)
    rw [card_hammingEdges_comm]
    exact (key (fun b hb a ha => (h a ha b hb).symm) hA).trans_eq (by ring)

private theorem khrBound (F : Formula (fullSignature 2 Bool) n) :
    KhrBound (F.eval fullInterpretation) (F.cost xorCost + 1) F.leafSize := by
  induction F with
  | input i =>
    intro A B h
    exact (khrBound_input i A B h).trans_eq (by simp)
  | gate op args ih =>
    cases op with
    | con c =>
      intro A B h
      rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
      · simp [hammingEdges]
      rcases B.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
      · simp [hammingEdges]
      exact (h a ha b hb rfl).elim
    | fn g =>
      let i₀ : Fin ((fullSignature 2 Bool).Arity (.fn g)) := ⟨0, by simp [fullSignature]⟩
      let i₁ : Fin ((fullSignature 2 Bool).Arity (.fn g)) := ⟨1, by simp [fullSignature]⟩
      have hev : (gate (σ := fullSignature 2 Bool) (.fn g) args).eval fullInterpretation = fun x =>
          (fun y z => g ![y, z]) ((args i₀).eval fullInterpretation x)
            ((args i₁).eval fullInterpretation x) := by
        funext x
        change g (fun j : Fin 2 => (args j).eval fullInterpretation x) = g ![_, _]
        exact congrArg g (funext fun j => by fin_cases j <;> rfl)
      have hleaf : (gate (σ := fullSignature 2 Bool) (.fn g) args).leafSize =
          (args i₀).leafSize + (args i₁).leafSize :=
        (leafSize_gate _ args).trans (Fin.sum_univ_two fun j : Fin 2 => (args j).leafSize)
      have hcost : (gate (σ := fullSignature 2 Bool) (.fn g) args).cost xorCost =
          (args i₀).cost xorCost + (args i₁).cost xorCost + xorCost (.fn g) :=
        (cost_gate xorCost _ args).trans (congrArg (· + xorCost (.fn g))
          (Fin.sum_univ_two fun j : Fin 2 => (args j).cost xorCost))
      rw [hev, hleaf, hcost]
      by_cases hx : ∀ x y : Bool, g ![!x, y] ≠ g ![x, y] ∧ g ![x, !y] ≠ g ![x, y]
      · rw [show xorCost (.fn g) = 1 from ite_eq_left hx]
        refine (khrBound_gate_add (G := fun y z => g ![y, z]) (ih i₀) (ih i₁)).mono ?_
        omega
      · rw [show xorCost (.fn g) = 0 from ite_eq_right hx]
        have h₀ := (ih i₀).mono (c' := (args i₀).cost xorCost + (args i₁).cost xorCost + 0 + 1)
          (by omega)
        have h₁ := (ih i₁).mono (c' := (args i₀).cost xorCost + (args i₁).cost xorCost + 0 + 1)
          (by omega)
        simp only [ne_eq, not_forall, not_and_or, not_not] at hx
        obtain ⟨x, y, hxy | hxy⟩ := hx
        · -- `g` is constant once its second argument is `y`
          rw [add_comm (args i₀).leafSize]
          exact khrBound_gate_of_const (G := fun z y => g ![y, z]) h₁ h₀ (t := y)
            (by cases x <;> simp_all)
        · -- `g` is constant once its first argument is `x`
          exact khrBound_gate_of_const (G := fun y z => g ![y, z]) h₀ h₁ (t := x)
            (by cases y <;> simp_all)

/-- **Khrapchenko's bound with XOR gates.** A `B₂` formula with `k` XOR gates that is true on `A`
and false on `B` has `|E(A, B)| ^ 2 ≤ (k + 1) L |A| |B|`, where `L` is its leaf size and
`E(A, B)` are the pairs at Hamming distance one. -/
theorem sq_card_hammingEdges_le_xorCost (F : Formula (fullSignature 2 Bool) n)
    (hA : ∀ a ∈ A, F.eval fullInterpretation a = true)
    (hB : ∀ b ∈ B, F.eval fullInterpretation b = false) :
    #(hammingEdges A B) ^ 2 ≤ (F.cost xorCost + 1) * F.leafSize * #A * #B :=
  khrBound F A B fun a ha b hb => by simp [hA a ha, hB b hb]

end Formula

namespace Boolean

/-- **Khrapchenko's bound for parity with XOR gates.** A `B₂` formula with `k` XOR gates computing
the parity of `n` bits has `n ^ 2 ≤ (k + 1) L`, where `L` is its leaf size. -/
theorem sq_le_mul_leafSize_of_computes_parity_b2 {F : Formula (fullSignature 2 Bool) n}
    (hF : F.Computes fullInterpretation (parity n)) :
    n ^ 2 ≤ (F.cost Formula.xorCost + 1) * F.leafSize :=
  sq_le_of_sq_card_hammingEdges_parity_le (F.sq_card_hammingEdges_le_xorCost
    (fun a ha => (hF a).trans (mem_filter.1 ha).2) fun b hb => (hF b).trans (mem_filter.1 hb).2)

end Boolean

end Cslib.Circuits
