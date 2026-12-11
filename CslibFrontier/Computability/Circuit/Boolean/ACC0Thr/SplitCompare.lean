/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.ACC0Thr.Basic
public import CslibFrontier.Computability.Circuit.Boolean.SymAnd.Evaluate
public import Mathlib.Data.Nat.NthRoot.Defs
import CslibFrontier.Foundations.Data.List.OfFn
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Tactic.Linarith

/-!
# Lemma R strict-count ranks, depth-4 `AC⁰` comparator, and batched `ACC⁰ ∘ THR` leaf circuits

This module provides the pure combinatorial and circuit-semantic core of the Williams
`ACC⁰ ∘ THR`-SAT and `#(ACC⁰ ∘ THR)-SAT` reductions (after [Williams2014Thr], clean-room proof):

1. **Lemma R (`rankBelow`, `le_iff_rankBelow_le`, `rankBelow_apply_lt_card`,
   `rankBelow_le_card`):** for any finite index type `ι`, `a : ι → ℤ`, and `t : ℤ`, the strict
   count `rankBelow a t = #{i | a i < t}` satisfies `t ≤ a i ↔ rankBelow a t ≤ rankBelow a (a i)`
   with exact tie handling and values bounded by `|ι|`.
2. **Depth-4 `AC⁰` integer comparator (`geCircuit`, built from `geLayer1`–`geLayer4` and
   `geGtArgs`):** a depth-`≤ 4`, size-`≤ 5 * W + 2` circuit over `Unbounded.extSignature` using
   only `.ac` gates that computes `decide (b ≤ a)` on LSB-first `W`-bit encodings of
   `a, b < 2 ^ W` under `Unbounded.extInterpretation g` for every gate family `g`.
3. **Batched leaf-circuit reductions (`AccThrCircuit.splitLeftLeaves`, `splitRightLeaves`,
   `splitMultiLeafTyped`, `splitMultiLeafCircuit`, `splitLeafCircuit`):** splitting `n = h + h + r`
   into `(x, y, γ)`, replacing every bottom LTF by `geCircuit (h + 1)` on `(h + 1)`-bit
   strict-count rank labels produces the `2 ^ r`-output `splitMultiLeafCircuit` of depth
   `≤ C.top.depth + 4` and size `≤ 2 ^ r * (C.top.size + C.thr.length * (5 * h + 7) + 2)`; adding
   a top `OR` gives the 1-output `splitLeafCircuit` with exact equivalence `eval_splitLeafCircuit`.
4. **Rank-one `SYM ∘ AND` mask split (`SymAnd.count_append_eq_sum`):** for any `SymAndInstance`
   with `I.n = a + b`, the satisfied-AND count on `Fin.append u v` equals the `{0, 1}` inner product
   `∑ k, (I.leftAnd a k u).toNat * (I.rightAnd a b k v).toNat`.

## Main definitions

* `Cslib.Circuits.Boolean.rankBelow`: strict-count rank `#{i | a i < t}`.
* `Cslib.Circuits.Boolean.geCircuit` (and exposed layers `geLayer1`–`geLayer4`, `geGtArgs`):
  depth-`≤ 4` `AC⁰` comparator for `b ≤ a`.
* `Cslib.Circuits.Boolean.ACC0Thr.AccThrCircuit.splitLeftLeaves`,
  `Cslib.Circuits.Boolean.ACC0Thr.AccThrCircuit.splitRightLeaves`,
  `Cslib.Circuits.Boolean.ACC0Thr.AccThrCircuit.splitMultiLeafTyped`,
  `Cslib.Circuits.Boolean.ACC0Thr.AccThrCircuit.splitMultiLeafCircuit`,
  `Cslib.Circuits.Boolean.ACC0Thr.AccThrCircuit.splitLeafCircuit`: batched leaf vectors and
  circuits.
* `Cslib.Circuits.Boolean.SymAnd.SymAndInstance.leftAnd`,
  `Cslib.Circuits.Boolean.SymAnd.SymAndInstance.rightAnd`: left/right AND-mask projections.

## Main results

* `Cslib.Circuits.Boolean.le_iff_rankBelow_le`,
  `Cslib.Circuits.Boolean.rankBelow_apply_lt_card`,
  `Cslib.Circuits.Boolean.rankBelow_le_card`: Lemma R.
* `Cslib.Circuits.Boolean.eval_geCircuit`,
  `Cslib.Circuits.Boolean.depth_geCircuit_le_four`,
  `Cslib.Circuits.Boolean.size_geCircuit_le_five_mul_add_two`: comparator correctness and bounds.
* `Cslib.Circuits.Boolean.ACC0Thr.AccThrCircuit.eval_splitMultiLeafCircuit`,
  `Cslib.Circuits.Boolean.ACC0Thr.AccThrCircuit.depth_splitMultiLeafCircuit_le`,
  `Cslib.Circuits.Boolean.ACC0Thr.AccThrCircuit.size_splitMultiLeafCircuit_le`,
  `Cslib.Circuits.Boolean.ACC0Thr.AccThrCircuit.eval_splitLeafCircuit`,
  `Cslib.Circuits.Boolean.ACC0Thr.AccThrCircuit.depth_splitLeafCircuit_le`,
  `Cslib.Circuits.Boolean.ACC0Thr.AccThrCircuit.size_splitLeafCircuit_le`: batched leaf-circuit
  theorems.
* `Cslib.Circuits.Boolean.SymAnd.count_append_eq_sum`: `{0, 1}` rank-one inner-product split.

## References

* [R. R. Williams, *New Algorithms and Lower Bounds for Circuits With Linear Threshold Gates*]
  [Williams2014Thr]
-/

public section

namespace Cslib.Circuits.Boolean

open Finset

/-! ### 1. Lemma R: strict-count ranks -/

/-- Strict-count rank of `t : ℤ` against `a : ι → ℤ`: the number of indices `i` with `a i < t`. -/
@[expose] def rankBelow {ι : Type*} [Fintype ι] (a : ι → ℤ) (t : ℤ) : ℕ :=
  (Finset.univ.filter fun i => a i < t).card

/-- **Lemma R (R1)**: `t ≤ a i` holds if and only if `rankBelow a t ≤ rankBelow a (a i)` (with
exact tie handling when `t = a i`). -/
theorem le_iff_rankBelow_le {ι : Type*} [Fintype ι] (a : ι → ℤ) (i : ι) (t : ℤ) :
    t ≤ a i ↔ rankBelow a t ≤ rankBelow a (a i) := by
  constructor
  · intro hle
    exact Finset.card_le_card fun j hj =>
      Finset.mem_filter.2 ⟨Finset.mem_univ j, lt_of_lt_of_le (Finset.mem_filter.1 hj).2 hle⟩
  · intro hcard
    by_contra hnot
    have hlt : a i < t := lt_of_not_ge hnot
    have hssub : (Finset.univ.filter fun j => a j < a i) ⊂
        (Finset.univ.filter fun j => a j < t) := by
      refine Finset.ssubset_iff_subset_ne.2 ⟨fun j hj =>
        Finset.mem_filter.2 ⟨Finset.mem_univ j, lt_trans (Finset.mem_filter.1 hj).2 hlt⟩, ?_⟩
      intro heq
      have hi : i ∈ Finset.univ.filter (fun j => a j < t) :=
        Finset.mem_filter.2 ⟨Finset.mem_univ i, hlt⟩
      rw [← heq] at hi
      exact lt_irrefl (a i) (Finset.mem_filter.1 hi).2
    exact not_lt_of_ge hcard (Finset.card_lt_card hssub)

/-- **Lemma R (R2a)**: `rankBelow a (a i)` is strictly less than `Fintype.card ι`. -/
theorem rankBelow_apply_lt_card {ι : Type*} [Fintype ι] (a : ι → ℤ) (i : ι) :
    rankBelow a (a i) < Fintype.card ι := by
  have hssub : (Finset.univ.filter fun j => a j < a i) ⊂ Finset.univ := by
    refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_univ _, fun heq => ?_⟩
    have hi : i ∈ Finset.univ.filter (fun j => a j < a i) := by
      rw [heq]
      exact Finset.mem_univ i
    exact lt_irrefl (a i) (Finset.mem_filter.1 hi).2
  rw [rankBelow]
  exact (Finset.card_lt_card hssub).trans_eq Finset.card_univ

/-- **Lemma R (R2b)**: `rankBelow a t` is at most `Fintype.card ι`. -/
theorem rankBelow_le_card {ι : Type*} [Fintype ι] (a : ι → ℤ) (t : ℤ) :
    rankBelow a t ≤ Fintype.card ι := by
  simpa only [rankBelow, Finset.card_univ] using
    Finset.card_filter_le Finset.univ (fun j => a j < t)

/-! ### 2. Depth-4 `AC⁰` binary comparator `geCircuit` -/

section Comparator

private theorem le_iff_testBit_lex : ∀ (W a b : ℕ), a < 2 ^ W → b < 2 ^ W →
    (b ≤ a ↔
      (∀ j : Fin W, a.testBit j.val = b.testBit j.val) ∨
      ∃ i : Fin W, a.testBit i.val = true ∧ b.testBit i.val = false ∧
        ∀ j : Fin W, i.val < j.val → a.testBit j.val = b.testBit j.val)
  | 0, a, b, ha, hb => by
    have ha0 : a = 0 := by simpa only [pow_zero, Nat.lt_one_iff] using ha
    have hb0 : b = 0 := by simpa only [pow_zero, Nat.lt_one_iff] using hb
    subst ha0; subst hb0
    simp only [le_refl, true_iff]
    exact Or.inl fun j => j.elim0
  | W + 1, a, b, ha, hb => by
    have hpow : 2 ^ (W + 1) = 2 * 2 ^ W := by rw [pow_succ']
    have ha_div : a / 2 < 2 ^ W := by rw [hpow] at ha; omega
    have hb_div : b / 2 < 2 ^ W := by rw [hpow] at hb; omega
    have hIH := le_iff_testBit_lex W (a / 2) (b / 2) ha_div hb_div
    have hbit0 (n : ℕ) : n.testBit 0 = decide (n % 2 = 1) := by
      simp [Nat.testBit_zero]
    have hbitS (n k : ℕ) : (n / 2).testBit k = n.testBit (k + 1) := by
      rw [Nat.testBit_div_two]
    constructor
    · intro hle
      by_cases hdiv : b / 2 = a / 2
      · by_cases hmod : b % 2 = a % 2
        · left
          intro j
          rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
          · simp only [Fin.val_zero, hbit0, hmod]
          · simp only [Fin.val_succ, ← hbitS, hdiv]
        · right
          refine ⟨⟨0, Nat.succ_pos W⟩, ?_, ?_, fun j hj => ?_⟩
          · rw [hbit0, decide_eq_true_eq]; omega
          · rw [hbit0, decide_eq_false_iff_not]; omega
          · obtain ⟨j', hj'⟩ : ∃ j', j.val = j' + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
            rw [hj', ← hbitS, ← hbitS, hdiv]
      · have hlt_div : b / 2 < a / 2 := by omega
        have hle_div : b / 2 ≤ a / 2 := hlt_div.le
        rcases hIH.1 hle_div with heq_bits | ⟨i, hai, hbi, hhi⟩
        · exfalso
          have heq_ab : a / 2 = b / 2 := by
            apply Nat.eq_of_testBit_eq
            intro k
            by_cases hk : k < W
            · exact heq_bits ⟨k, hk⟩
            · have hge : W ≤ k := Nat.le_of_not_lt hk
              rw [Nat.testBit_lt_two_pow
                  (ha_div.trans_le (Nat.pow_le_pow_right Nat.one_lt_two.le hge)),
                Nat.testBit_lt_two_pow
                  (hb_div.trans_le (Nat.pow_le_pow_right Nat.one_lt_two.le hge))]
          exact hdiv heq_ab.symm
        · right
          refine ⟨i.succ, ?_, ?_, fun j hj => ?_⟩
          · simpa only [Fin.val_succ, ← hbitS] using hai
          · simpa only [Fin.val_succ, ← hbitS] using hbi
          · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
            · simp at hj
            · simp only [Fin.val_succ, ← hbitS]
              exact hhi j' (by simpa only [Fin.val_succ, Nat.succ_lt_succ_iff] using hj)
    · rintro (hall | ⟨i, hai, hbi, hhi⟩)
      · have heq : a = b := by
          apply Nat.eq_of_testBit_eq
          intro k
          by_cases hk : k < W + 1
          · exact hall ⟨k, hk⟩
          · have hge : W + 1 ≤ k := Nat.le_of_not_lt hk
            rw [Nat.testBit_lt_two_pow
                (ha.trans_le (Nat.pow_le_pow_right Nat.one_lt_two.le hge)),
              Nat.testBit_lt_two_pow
                (hb.trans_le (Nat.pow_le_pow_right Nat.one_lt_two.le hge))]
        omega
      · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
        · have hdiv_eq : a / 2 = b / 2 := by
            apply Nat.eq_of_testBit_eq
            intro k
            by_cases hk : k < W
            · rw [hbitS, hbitS]
              exact hhi ⟨k + 1, Nat.succ_lt_succ hk⟩ (Nat.succ_pos k)
            · have hge : W ≤ k := Nat.le_of_not_lt hk
              rw [Nat.testBit_lt_two_pow
                  (ha_div.trans_le (Nat.pow_le_pow_right Nat.one_lt_two.le hge)),
                Nat.testBit_lt_two_pow
                  (hb_div.trans_le (Nat.pow_le_pow_right Nat.one_lt_two.le hge))]
          rw [Fin.val_zero, hbit0, decide_eq_true_eq] at hai
          rw [Fin.val_zero, hbit0, decide_eq_false_iff_not] at hbi
          omega
        · have hle_div : b / 2 ≤ a / 2 := hIH.2 (Or.inr ⟨i', by rwa [hbitS], by rwa [hbitS],
            fun j hj => by
              rw [hbitS, hbitS]
              exact hhi j.succ (by simpa only [Fin.val_succ, Nat.succ_lt_succ_iff] using hj)⟩)
          have hne_div : a / 2 ≠ b / 2 := by
            intro heq
            have h1 := congrArg (fun n => n.testBit i'.val) heq
            rw [hbitS, hbitS] at h1
            simp only [Fin.val_succ] at hai hbi
            rw [hai, hbi] at h1
            exact Bool.noConfusion h1
          omega

/-- Layer 1 of `geCircuit W`: passes `(a, b)` through alongside their bitwise negations
`(!a, !b)`. -/
@[expose] def geLayer1 (W : ℕ) :
    Circuit Unbounded.extSignature (W + W) ((W + W) + (W + W)) :=
  (Circuit.wiring Unbounded.extSignature id).append
    (Circuit.pi fun p : Fin (W + W) =>
      Circuit.oneGate (σ := Unbounded.extSignature) (.ac .not) fun _ => p)

/-- Layer 2 of `geCircuit W`: keeps `(a, !b)` and computes the two per-bit implication wires
`a_j ∨ !b_j` and `!a_j ∨ b_j`. -/
@[expose] def geLayer2 (W : ℕ) :
    Circuit Unbounded.extSignature ((W + W) + (W + W)) ((W + W) + (W + W)) :=
  let keepSel : Fin (W + W) → Fin ((W + W) + (W + W)) :=
    Fin.addCases
      (fun j => Fin.castAdd (W + W) (Fin.castAdd W j))
      (fun j => Fin.natAdd (W + W) (Fin.natAdd W j))
  let imp1 : Circuit Unbounded.extSignature ((W + W) + (W + W)) W :=
    Circuit.pi fun j : Fin W =>
      Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.or 2))
        (Fin.cases (Fin.castAdd (W + W) (Fin.castAdd W j))
          fun _ => Fin.natAdd (W + W) (Fin.natAdd W j))
  let imp2 : Circuit Unbounded.extSignature ((W + W) + (W + W)) W :=
    Circuit.pi fun j : Fin W =>
      Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.or 2))
        (Fin.cases (Fin.natAdd (W + W) (Fin.castAdd W j))
          fun _ => Fin.castAdd (W + W) (Fin.natAdd W j))
  (Circuit.wiring Unbounded.extSignature keepSel).append (imp1.append imp2)

/-- Fan-in wiring for the `i`-th strict-greater conjunct of `geLayer3 W`: selects `a_i`, `!b_i`,
and both implication wires for every bit position `j > i`. -/
@[expose] def geGtArgs (W : ℕ) (i : Fin W) (p : Fin (2 + 2 * (W - 1 - i.val))) :
    Fin ((W + W) + (W + W)) :=
  if h0 : p.val = 0 then Fin.castAdd (W + W) (Fin.castAdd W i)
  else if h1 : p.val = 1 then Fin.castAdd (W + W) (Fin.natAdd W i)
  else
    let q := p.val - 2
    let rem := W - 1 - i.val
    if hq : q < rem then
      Fin.natAdd (W + W) (Fin.castAdd W ⟨i.val + 1 + q, by omega⟩)
    else
      Fin.natAdd (W + W) (Fin.natAdd W ⟨i.val + 1 + (q - rem), by omega⟩)

/-- Layer 3 of `geCircuit W`: one `AND` checking `a = b` across all implication wires, paired with
`W` `AND` gates checking `a_i ∧ !b_i ∧ ∀ j > i, a_j = b_j`. -/
@[expose] def geLayer3 (W : ℕ) :
    Circuit Unbounded.extSignature ((W + W) + (W + W)) (1 + W) :=
  (Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.and (W + W))) (Fin.natAdd (W + W))).append
    (Circuit.pi fun i : Fin W =>
      Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.and (2 + 2 * (W - 1 - i.val))))
        (geGtArgs W i))

/-- Layer 4 of `geCircuit W`: top `OR` combining the equality wire and all `W` strict-greater
wires. -/
@[expose] def geLayer4 (W : ℕ) : Circuit Unbounded.extSignature (1 + W) 1 :=
  Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.or (1 + W))) id

/-- **Depth-4 `AC⁰` integer comparator** over `Unbounded.extSignature` (using only `.ac` gates):
on `Fin.append a_bits b_bits` (`W + W` inputs, LSB-first), outputs `decide (b ≤ a)`. -/
@[expose] def geCircuit (W : ℕ) : Circuit Unbounded.extSignature (W + W) 1 :=
  (geLayer4 W).comp ((geLayer3 W).comp ((geLayer2 W).comp (geLayer1 W)))

/-- **Correctness of `geCircuit`**: for every extra-gate family `g` and `a, b < 2 ^ W`,
`geCircuit W` computes `decide (b ≤ a)` on LSB-first `W`-bit encodings of `a` and `b`. -/
theorem eval_geCircuit (g : ∀ k, BooleanFunction k) (W : ℕ) {a b : ℕ}
    (ha : a < 2 ^ W) (hb : b < 2 ^ W) :
    (geCircuit W).eval (Unbounded.extInterpretation g)
      (Fin.append (fun i : Fin W => a.testBit i.val) (fun i : Fin W => b.testBit i.val)) 0 =
    decide (b ≤ a) := by
  let I := Unbounded.extInterpretation g
  let inp : BitString (W + W) :=
    Fin.append (fun i : Fin W => a.testBit i.val) (fun i : Fin W => b.testBit i.val)
  let v1 := (geLayer1 W).eval I inp
  have hv1_a (j : Fin W) : v1 (Fin.castAdd (W + W) (Fin.castAdd W j)) = a.testBit j.val := by
    simp only [v1, geLayer1, Circuit.eval_append, Fin.append_left, Circuit.eval_wiring,
      Function.comp_id, inp]
  have hv1_b (j : Fin W) : v1 (Fin.castAdd (W + W) (Fin.natAdd W j)) = b.testBit j.val := by
    simp only [v1, geLayer1, Circuit.eval_append, Fin.append_left, Circuit.eval_wiring,
      Function.comp_id, inp, Fin.append_right]
  have hv1_na (j : Fin W) : v1 (Fin.natAdd (W + W) (Fin.castAdd W j)) = !a.testBit j.val := by
    simp only [v1, geLayer1, Circuit.eval_append, Fin.append_right, Circuit.eval_pi,
      Circuit.eval_oneGate, I, Unbounded.extInterpretation_ac, Unbounded.interpretation_not, inp,
      Fin.append_left]
  have hv1_nb (j : Fin W) : v1 (Fin.natAdd (W + W) (Fin.natAdd W j)) = !b.testBit j.val := by
    simp only [v1, geLayer1, Circuit.eval_append, Fin.append_right, Circuit.eval_pi,
      Circuit.eval_oneGate, I, Unbounded.extInterpretation_ac, Unbounded.interpretation_not, inp,
      Fin.append_right]
  let v2 := (geLayer2 W).eval I v1
  have hv2_a (j : Fin W) : v2 (Fin.castAdd (W + W) (Fin.castAdd W j)) = a.testBit j.val := by
    simp only [v2, geLayer2, Circuit.eval_append, Fin.append_left, Circuit.eval_wiring,
      Function.comp_apply, Fin.addCases_left, hv1_a]
  have hv2_nb (j : Fin W) : v2 (Fin.castAdd (W + W) (Fin.natAdd W j)) = !b.testBit j.val := by
    simp only [v2, geLayer2, Circuit.eval_append, Fin.append_left, Circuit.eval_wiring,
      Function.comp_apply, Fin.addCases_right, hv1_nb]
  have hor2 (w₁ w₂ : Fin (W + W + (W + W))) :
      (Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.or 2))
        (Fin.cases w₁ fun _ => w₂)).eval I v1 0 = (v1 w₁ || v1 w₂) := by
    rw [Circuit.eval_oneGate]
    dsimp only [I]
    rw [Unbounded.extInterpretation_ac, Unbounded.interpretation_or,
      Bool.eq_iff_iff, decide_eq_true_iff, Bool.or_eq_true]
    exact ⟨fun ⟨p, hp⟩ => Fin.cases (fun h => Or.inl h) (fun _ h => Or.inr h) p hp,
      fun h => h.elim (fun h => ⟨0, h⟩) (fun h => ⟨Fin.succ 0, h⟩)⟩
  have hv2_imp1 (j : Fin W) :
      v2 (Fin.natAdd (W + W) (Fin.castAdd W j)) = (a.testBit j.val || !b.testBit j.val) := by
    dsimp only [v2, geLayer2]
    rw [Circuit.eval_append, Fin.append_right, Circuit.eval_append, Fin.append_left,
      Circuit.eval_pi]
    exact (hor2 _ _).trans (by rw [hv1_a, hv1_nb])
  have hv2_imp2 (j : Fin W) :
      v2 (Fin.natAdd (W + W) (Fin.natAdd W j)) = (!a.testBit j.val || b.testBit j.val) := by
    dsimp only [v2, geLayer2]
    rw [Circuit.eval_append, Fin.append_right, Circuit.eval_append, Fin.append_right,
      Circuit.eval_pi]
    exact (hor2 _ _).trans (by rw [hv1_na, hv1_b])
  have himp_eq (x y : Bool) : ((x || !y) = true ∧ (!x || y) = true) ↔ x = y := by
    cases x <;> cases y <;> decide
  let v3 := (geLayer3 W).eval I v2
  have hv3_eq : v3 (Fin.castAdd W 0) = true ↔ ∀ j : Fin W, a.testBit j.val = b.testBit j.val := by
    dsimp only [v3, geLayer3, I]
    rw [Circuit.eval_append, Fin.append_left, Circuit.eval_oneGate,
      Unbounded.extInterpretation_ac, Unbounded.interpretation_and, decide_eq_true_iff]
    refine ⟨fun h j => (himp_eq _ _).1
        ⟨by simpa only [hv2_imp1] using h (Fin.castAdd W j),
          by simpa only [hv2_imp2] using h (Fin.natAdd W j)⟩, fun h p => ?_⟩
    cases p using Fin.addCases with
    | left j =>
      rw [hv2_imp1]
      exact ((himp_eq _ _).2 (h j)).1
    | right j =>
      rw [hv2_imp2]
      exact ((himp_eq _ _).2 (h j)).2
  have hv3_gt (i : Fin W) :
      v3 (Fin.natAdd 1 i) = true ↔
        a.testBit i.val = true ∧ b.testBit i.val = false ∧
          ∀ j : Fin W, i.val < j.val → a.testBit j.val = b.testBit j.val := by
    dsimp only [v3, geLayer3]
    rw [Circuit.eval_append, Fin.append_right, Circuit.eval_pi]
    dsimp only [I]
    rw [Circuit.eval_oneGate, Unbounded.extInterpretation_ac, Unbounded.interpretation_and,
      decide_eq_true_iff]
    constructor
    · intro h
      have h0 : a.testBit i.val = true := by
        simpa only [geGtArgs, ↓reduceDIte, hv2_a] using h ⟨0, by omega⟩
      have h1 : b.testBit i.val = false := by
        have h' := h ⟨1, by omega⟩
        simp only [geGtArgs, show (1 : ℕ) ≠ 0 by decide, ↓reduceDIte, hv2_nb,
          Bool.not_eq_true'] at h'
        exact h'
      refine ⟨h0, h1, fun j hj => (himp_eq _ _).1 ⟨?_, ?_⟩⟩
      · have hiW : i.val < W := i.isLt
        have hjW : j.val < W := j.isLt
        have hp1 := h ⟨2 + (j.val - (i.val + 1)), by omega⟩
        have hq : 2 + (j.val - (i.val + 1)) - 2 < W - 1 - i.val := by omega
        have heqj : (⟨i.val + 1 + (2 + (j.val - (i.val + 1)) - 2), by omega⟩ : Fin W) = j :=
          Fin.ext (show i.val + 1 + (2 + (j.val - (i.val + 1)) - 2) = j.val by omega)
        simp only [geGtArgs, show 2 + (j.val - (i.val + 1)) ≠ 0 by omega,
          show 2 + (j.val - (i.val + 1)) ≠ 1 by omega, ↓reduceDIte, hq, heqj, hv2_imp1] at hp1
        exact hp1
      · have hiW : i.val < W := i.isLt
        have hjW : j.val < W := j.isLt
        have hp2 := h ⟨2 + (W - 1 - i.val) + (j.val - (i.val + 1)), by omega⟩
        have hq : ¬ 2 + (W - 1 - i.val) + (j.val - (i.val + 1)) - 2 < W - 1 - i.val := by omega
        have heqj : (⟨i.val + 1 + (2 + (W - 1 - i.val) + (j.val - (i.val +
            1)) - 2 - (W - 1 - i.val)), by omega⟩ : Fin W) = j :=
          Fin.ext (show i.val + 1 + (2 + (W - 1 - i.val) + (j.val - (i.val +
            1)) - 2 - (W - 1 - i.val)) = j.val by omega)
        simp only [geGtArgs, show 2 + (W - 1 - i.val) + (j.val - (i.val + 1)) ≠ 0 by omega,
          show 2 + (W - 1 - i.val) + (j.val - (i.val + 1)) ≠ 1 by omega, ↓reduceDIte, hq, heqj,
          hv2_imp2] at hp2
        exact hp2
    · rintro ⟨h0, h1, hhi⟩ p
      have hiW : i.val < W := i.isLt
      have hpW : p.val < 2 + 2 * (W - 1 - i.val) := p.isLt
      dsimp only [geGtArgs]
      split_ifs with hp0 hp1 hq
      · rw [hv2_a]
        exact h0
      · rw [hv2_nb, h1]
        rfl
      · rw [hv2_imp1]
        exact ((himp_eq _ _).2 (hhi ⟨i.val + 1 + (p.val - 2), by omega⟩
          (show i.val < i.val + 1 + (p.val - 2) by omega))).1
      · rw [hv2_imp2]
        exact ((himp_eq _ _).2 (hhi ⟨i.val + 1 + (p.val - 2 - (W - 1 - i.val)), by omega⟩
          (show i.val < i.val + 1 + (p.val - 2 - (W - 1 - i.val)) by omega))).2
  dsimp only [geCircuit]
  rw [Circuit.eval_comp, Circuit.eval_comp, Circuit.eval_comp]
  change (geLayer4 W).eval I v3 0 = decide (b ≤ a)
  dsimp only [geLayer4, I]
  rw [Circuit.eval_oneGate, Unbounded.extInterpretation_ac, Unbounded.interpretation_or,
    Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff, le_iff_testBit_lex W a b ha hb]
  constructor
  · rintro ⟨p, hp⟩
    cases p using Fin.addCases with
    | left z =>
      rw [Subsingleton.elim z 0] at hp
      exact Or.inl (hv3_eq.1 hp)
    | right i =>
      exact Or.inr ⟨i, (hv3_gt i).1 hp⟩
  · rintro (heq | ⟨i, hi⟩)
    · exact ⟨Fin.castAdd W 0, hv3_eq.2 heq⟩
    · exact ⟨Fin.natAdd 1 i, (hv3_gt i).2 hi⟩

/-- `geCircuit W` has depth at most `4`. -/
theorem depth_geCircuit_le_four (W : ℕ) : (geCircuit W).depth ≤ 4 := by
  have hd1 : (geLayer1 W).depth ≤ 1 := by
    dsimp only [geLayer1]
    exact (Circuit.depth_append_le _ _).trans
      (max_le (by rw [Circuit.depth_wiring]; exact Nat.zero_le 1)
        (Circuit.depth_pi_le _ fun _ => (Circuit.depth_oneGate _ _).le))
  have hd2 : (geLayer2 W).depth ≤ 1 := by
    dsimp only [geLayer2]
    refine (Circuit.depth_append_le _ _).trans
      (max_le (by rw [Circuit.depth_wiring]; exact Nat.zero_le 1) ?_)
    exact (Circuit.depth_append_le _ _).trans
      (max_le (Circuit.depth_pi_le _ fun _ => (Circuit.depth_oneGate _ _).le)
        (Circuit.depth_pi_le _ fun _ => (Circuit.depth_oneGate _ _).le))
  have hd3 : (geLayer3 W).depth ≤ 1 := by
    dsimp only [geLayer3]
    exact (Circuit.depth_append_le _ _).trans
      (max_le (Circuit.depth_oneGate _ _).le
        (Circuit.depth_pi_le _ fun _ => (Circuit.depth_oneGate _ _).le))
  have hd4 : (geLayer4 W).depth ≤ 1 := (Circuit.depth_oneGate _ _).le
  dsimp only [geCircuit]
  have h12 := (Circuit.depth_comp_le (geLayer2 W) (geLayer1 W)).trans (Nat.add_le_add hd2 hd1)
  have h123 := (Circuit.depth_comp_le (geLayer3 W) _).trans (Nat.add_le_add hd3 h12)
  exact (Circuit.depth_comp_le (geLayer4 W) _).trans (Nat.add_le_add hd4 h123)

/-- `geCircuit W` uses at most `5 * W + 2` gates. -/
theorem size_geCircuit_le_five_mul_add_two (W : ℕ) : (geCircuit W).size ≤ 5 * W + 2 := by
  dsimp only [geCircuit, geLayer1, geLayer2, geLayer3, geLayer4]
  simp only [Circuit.size_comp, Circuit.size_append, Circuit.size_wiring, Circuit.size_pi,
    Circuit.size_oneGate, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    mul_one]
  omega

end Comparator

/-! ### 3. Batched leaf-circuit reduction for `AccThrCircuit (h + h + r) 1` -/

namespace ACC0Thr

namespace AccThrCircuit

section SplitLeaf

variable {h r : ℕ} (C : AccThrCircuit (h + h + r) 1)

/-- Left half-sum `α_j(x) = ∑_{i < h} w_{j, i} * x_i` of bottom gate `j` on `x : BitString h`. -/
@[expose] def leftSum (j : Fin C.thr.length) (x : BitString h) : ℤ :=
  ∑ i : Fin h, (C.thr.get j).weights.getD i.val 0 * ((x i).toNat : ℤ)

/-- Right shifted threshold `t_j(y, γ)` of bottom gate `j` on `y : BitString h` and `γ`. -/
@[expose] def rightThreshold (j : Fin C.thr.length) (y : BitString h) (γ : BitString r) : ℤ :=
  (C.thr.get j).threshold -
    (∑ i : Fin h, (C.thr.get j).weights.getD (h + i.val) 0 * ((y i).toNat : ℤ)) -
    (∑ i : Fin r, (C.thr.get j).weights.getD (h + h + i.val) 0 * ((γ i).toNat : ℤ))

/-- Splitting `IntLTFCode.eval` along `(x ++ y) ++ γ` gives
`rightThreshold j y γ ≤ leftSum j x`. -/
theorem thr_eval_eq_decide_rightThreshold_le_leftSum (j : Fin C.thr.length)
    (x y : BitString h) (γ : BitString r) :
    (C.thr.get j).eval (Fin.append (Fin.append x y) γ) =
      decide (C.rightThreshold j y γ ≤ C.leftSum j x) := by
  unfold IntLTFCode.eval rightThreshold leftSum
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq]
  rw [Fin.sum_univ_add, Fin.sum_univ_add]
  have hx :
      (∑ i : Fin h, (C.thr.get j).weights.getD (Fin.castAdd r (Fin.castAdd h i)).val 0 *
        ((Fin.append (Fin.append x y) γ (Fin.castAdd r (Fin.castAdd h i))).toNat : ℤ)) =
      ∑ i : Fin h, (C.thr.get j).weights.getD i.val 0 * ((x i).toNat : ℤ) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Fin.val_castAdd, Fin.append_left]
  have hy :
      (∑ i : Fin h, (C.thr.get j).weights.getD (Fin.castAdd r (Fin.natAdd h i)).val 0 *
        ((Fin.append (Fin.append x y) γ (Fin.castAdd r (Fin.natAdd h i))).toNat : ℤ)) =
      ∑ i : Fin h, (C.thr.get j).weights.getD (h + i.val) 0 * ((y i).toNat : ℤ) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Fin.val_castAdd, Fin.val_natAdd, Fin.append_left, Fin.append_right]
  have hγ :
      (∑ i : Fin r, (C.thr.get j).weights.getD (Fin.natAdd (h + h) i).val 0 *
        ((Fin.append (Fin.append x y) γ (Fin.natAdd (h + h) i)).toNat : ℤ)) =
      ∑ i : Fin r, (C.thr.get j).weights.getD (h + h + i.val) 0 * ((γ i).toNat : ℤ) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Fin.val_natAdd, Fin.append_right]
  rw [hx, hy, hγ]
  constructor <;> intro hle <;> omega

/-- Left leaves: `x` (`h` bits), followed by the `(h + 1)`-bit LSB-first encoding of
`rankBelow (leftSum j) (leftSum j x)` for each bottom LTF `j`. -/
@[expose] def splitLeftLeaves (x : BitString h) :
    BitString (h + C.thr.length * (h + 1)) :=
  Fin.append x fun p : Fin (C.thr.length * (h + 1)) =>
    let j : Fin C.thr.length :=
      ⟨p.val / (h + 1), Nat.div_lt_of_lt_mul (by linarith [p.isLt, mul_comm C.thr.length (h + 1)])⟩
    let b : ℕ := p.val % (h + 1)
    (rankBelow (C.leftSum j) (C.leftSum j x)).testBit b

/-- Right leaves: `y` (`h` bits), followed for each `γ` (indexed by `BitString.equivFin r`) and
each bottom LTF `j` by the `(h + 1)`-bit LSB-first encoding of
`rankBelow (leftSum j) (rightThreshold j y γ)`. -/
@[expose] def splitRightLeaves (y : BitString h) :
    BitString (h + 2 ^ r * (C.thr.length * (h + 1))) :=
  Fin.append y fun p : Fin (2 ^ r * (C.thr.length * (h + 1))) =>
    let ⟨idx, qb⟩ := finProdFinEquiv.symm p
    let γ : BitString r := (BitString.equivFin r).symm idx
    let j : Fin C.thr.length :=
      ⟨qb.val / (h + 1), Nat.div_lt_of_lt_mul (by
        linarith [qb.isLt, mul_comm C.thr.length (h + 1)])⟩
    let b : ℕ := qb.val % (h + 1)
    (rankBelow (C.leftSum j) (C.rightThreshold j y γ)).testBit b

/-- Total leaf input width for a batched `R2`-copy split leaf circuit with `h`-bit halves and `k`
bottom threshold gates. -/
abbrev splitLeafIn (h k R2 : ℕ) : ℕ :=
  (h + k * (h + 1)) + (h + R2 * (k * (h + 1)))

/-- Constant-`γ` generator for branch index `idx : Fin R2`, emitting the `r` LSB-first bits of
`idx.1`. -/
@[expose] def splitGammaCircuit (h r k R2 : ℕ) (idx : Fin R2) :
    Circuit Unbounded.extSignature (splitLeafIn h k R2) r :=
  let constPair : Circuit Unbounded.extSignature (splitLeafIn h k R2) (1 + 1) :=
    (Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.or 0)) Fin.elim0).append
      (Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.and 0)) Fin.elim0)
  (Circuit.wiring Unbounded.extSignature fun i : Fin r =>
    if idx.val.testBit i.val then Fin.natAdd 1 0 else Fin.castAdd 1 0).comp constPair

/-- Comparator gate for bottom LTF `j` in branch `idx : Fin R2`, feeding its left and right
`(h + 1)`-bit strict-count rank labels into `geCircuit (h + 1)`. -/
@[expose] def splitCmpGate (h k R2 : ℕ) (idx : Fin R2) (j : Fin k) :
    Circuit Unbounded.extSignature (splitLeafIn h k R2) 1 :=
  let L := h + k * (h + 1)
  let R := h + R2 * (k * (h + 1))
  let wArg : Fin ((h + 1) + (h + 1)) → Fin (L + R) :=
    Fin.addCases
      (fun b => Fin.castAdd R (Fin.natAdd h ⟨j.val * (h + 1) + b.val, by
        have := Nat.mul_le_mul_right (h + 1) j.isLt; nlinarith [b.isLt]⟩))
      (fun b => Fin.natAdd L (Fin.natAdd h (finProdFinEquiv
        (idx, ⟨j.val * (h + 1) + b.val, by
          have := Nat.mul_le_mul_right (h + 1) j.isLt; nlinarith [b.isLt]⟩))))
  (geCircuit (h + 1)).comp (Circuit.wiring Unbounded.extSignature wArg)

/-- Input feeder for branch `idx : Fin R2`: routes `(x, y)`, constant bits for `γ`, and the `k`
rank-comparator outputs into `top`. -/
@[expose] def splitCopyFeeder (h r k R2 : ℕ) (idx : Fin R2) :
    Circuit Unbounded.extSignature (splitLeafIn h k R2) ((h + h + r) + k) :=
  let L := h + k * (h + 1)
  let R := h + R2 * (k * (h + 1))
  let xW : Circuit Unbounded.extSignature (L + R) h :=
    Circuit.wiring Unbounded.extSignature fun i : Fin h => Fin.castAdd R (Fin.castAdd _ i)
  let yW : Circuit Unbounded.extSignature (L + R) h :=
    Circuit.wiring Unbounded.extSignature fun i : Fin h => Fin.natAdd L (Fin.castAdd _ i)
  ((xW.append yW).append (splitGammaCircuit h r k R2 idx)).append
    (Circuit.pi fun j : Fin k => splitCmpGate h k R2 idx j)

/-- Parametric `R2`-output batched leaf circuit assembling `R2` parallel copies of `top` fed by
`splitCopyFeeder`. -/
@[expose] def splitMultiLeafTyped (h r k R2 : ℕ)
    (top : Circuit Unbounded.extSignature ((h + h + r) + k) 1) :
    Circuit Unbounded.extSignature (splitLeafIn h k R2) R2 :=
  Circuit.pi fun idx : Fin R2 => top.comp (splitCopyFeeder h r k R2 idx)

/-- **Multi-output batched leaf circuit**: `2 ^ r` parallel copies of `C.top` with each bottom LTF
replaced by `geCircuit (h + 1)` reading the left and right `(h + 1)`-bit strict-count rank
labels. -/
@[expose] def splitMultiLeafCircuit :
    Circuit Unbounded.extSignature
      ((h + C.thr.length * (h + 1)) + (h + 2 ^ r * (C.thr.length * (h + 1)))) (2 ^ r) :=
  splitMultiLeafTyped h r C.thr.length (2 ^ r) C.top

/-- **Exact semantics of `splitMultiLeafCircuit`**: wire `idx` evaluates `C` on
`(x ++ y) ++ (BitString.equivFin r).symm idx`. -/
theorem eval_splitMultiLeafCircuit (m : ℕ) (x y : BitString h) (idx : Fin (2 ^ r)) :
    C.splitMultiLeafCircuit.eval (Unbounded.extInterpretation (modGate m))
      (Fin.append (C.splitLeftLeaves x) (C.splitRightLeaves y)) idx =
    C.eval m (Fin.append (Fin.append x y) ((BitString.equivFin r).symm idx)) 0 := by
  let I := Unbounded.extInterpretation (modGate m)
  let leaves : BitString (splitLeafIn h C.thr.length (2 ^ r)) :=
    Fin.append (C.splitLeftLeaves x) (C.splitRightLeaves y)
  dsimp only [splitMultiLeafCircuit, splitMultiLeafTyped]
  rw [Circuit.eval_pi]
  dsimp only
  rw [Circuit.eval_comp]
  dsimp only [eval]
  congr 1
  funext p
  dsimp only [splitCopyFeeder]
  rw [Circuit.eval_append]
  cases p using Fin.addCases with
  | left p1 =>
    rw [Fin.append_left, Fin.append_left, Circuit.eval_append]
    cases p1 using Fin.addCases with
    | left p2 =>
      rw [Fin.append_left, Fin.append_left, Circuit.eval_append]
      cases p2 using Fin.addCases with
      | left i =>
        rw [Fin.append_left, Fin.append_left, Circuit.eval_wiring]
        simp only [Function.comp_apply, Fin.append_left, splitLeftLeaves]
      | right i =>
        rw [Fin.append_right, Fin.append_right, Circuit.eval_wiring]
        simp only [Function.comp_apply, Fin.append_right, Fin.append_left, splitRightLeaves]
    | right i =>
      rw [Fin.append_right, Fin.append_right]
      dsimp only [splitGammaCircuit]
      rw [Circuit.eval_comp, Circuit.eval_wiring]
      simp only [Function.comp_apply, BitString.equivFin_symm_apply]
      cases idx.val.testBit i.val
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [Circuit.eval_append, Fin.append_left, Circuit.eval_oneGate]
        dsimp only [I]
        rw [Unbounded.extInterpretation_ac, Unbounded.interpretation_or]
        exact decide_eq_false fun ⟨j, _⟩ => j.elim0
      · simp only [↓reduceIte]
        rw [Circuit.eval_append, Fin.append_right, Circuit.eval_oneGate]
        dsimp only [I]
        rw [Unbounded.extInterpretation_ac, Unbounded.interpretation_and]
        exact decide_eq_true fun j => j.elim0
  | right j =>
    rw [Fin.append_right, Fin.append_right, Circuit.eval_pi]
    dsimp only [splitCmpGate]
    rw [Circuit.eval_comp, Circuit.eval_wiring]
    have hdiv (b : Fin (h + 1)) : (j.val * (h + 1) + b.val) / (h + 1) = j.val := by
      rw [mul_comm, Nat.mul_add_div (Nat.succ_pos h), Nat.div_eq_of_lt b.isLt, add_zero]
    have hmod (b : Fin (h + 1)) : (j.val * (h + 1) + b.val) % (h + 1) = b.val := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
    have harg : (leaves ∘ Fin.addCases
        (fun b : Fin (h + 1) => Fin.castAdd (h + 2 ^ r * (C.thr.length * (h + 1)))
          (Fin.natAdd h ⟨j.val * (h + 1) + b.val, by
            have := Nat.mul_le_mul_right (h + 1) j.isLt; nlinarith [b.isLt]⟩))
        (fun b : Fin (h + 1) => Fin.natAdd (h + C.thr.length * (h + 1))
          (Fin.natAdd h (finProdFinEquiv
            (idx, ⟨j.val * (h + 1) + b.val, by
              have := Nat.mul_le_mul_right (h + 1) j.isLt; nlinarith [b.isLt]⟩))))) =
        Fin.append (fun b : Fin (h + 1) => (rankBelow (C.leftSum j) (C.leftSum j x)).testBit b.val)
          (fun b : Fin (h + 1) =>
            (rankBelow (C.leftSum j) (C.rightThreshold j y
              ((BitString.equivFin r).symm idx))).testBit b.val) := by
      funext q
      cases q using Fin.addCases with
      | left b =>
        simp only [Function.comp_apply, Fin.addCases_left, Fin.append_left, leaves,
          splitLeftLeaves, Fin.append_right, hdiv b, hmod b, Fin.eta]
      | right b =>
        simp only [Function.comp_apply, Fin.addCases_right, Fin.append_right, leaves,
          splitRightLeaves, Equiv.symm_apply_apply, hdiv b, hmod b, Fin.eta]
    have hcard : Fintype.card (BitString h) = 2 ^ h := by
      simp only [BitString, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have hlt_pow : 2 ^ h < 2 ^ (h + 1) :=
      Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_succ_self h)
    have hL_lt : rankBelow (C.leftSum j) (C.leftSum j x) < 2 ^ (h + 1) :=
      (rankBelow_apply_lt_card (C.leftSum j) x).trans (by rw [hcard]; exact hlt_pow)
    have hR_lt : rankBelow (C.leftSum j)
        (C.rightThreshold j y ((BitString.equivFin r).symm idx)) < 2 ^ (h + 1) :=
      (rankBelow_le_card (C.leftSum j) _).trans_lt (by rw [hcard]; exact hlt_pow)
    rw [harg, eval_geCircuit (modGate m) (h + 1) hL_lt hR_lt, thrValues,
      C.thr_eval_eq_decide_rightThreshold_le_leftSum j x y _,
      Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff, ← le_iff_rankBelow_le]

/-- `splitMultiLeafCircuit` has depth at most `C.top.depth + 4`. -/
theorem depth_splitMultiLeafCircuit_le : C.splitMultiLeafCircuit.depth ≤ C.top.depth + 4 := by
  have hγ_d (idx : Fin (2 ^ r)) :
      (splitGammaCircuit h r C.thr.length (2 ^ r) idx).depth ≤ 1 := by
    dsimp only [splitGammaCircuit]
    refine (Circuit.depth_comp_le _ _).trans ?_
    rw [Circuit.depth_wiring, zero_add]
    exact (Circuit.depth_append_le _ _).trans
      (max_le (Circuit.depth_oneGate _ _).le (Circuit.depth_oneGate _ _).le)
  have hcmp_d (idx : Fin (2 ^ r)) (j : Fin C.thr.length) :
      (splitCmpGate h C.thr.length (2 ^ r) idx j).depth ≤ 4 := by
    dsimp only [splitCmpGate]
    refine (Circuit.depth_comp_le _ _).trans ?_
    rw [Circuit.depth_wiring, add_zero]
    exact depth_geCircuit_le_four (h + 1)
  have hfeed_d (idx : Fin (2 ^ r)) :
      (splitCopyFeeder h r C.thr.length (2 ^ r) idx).depth ≤ 4 := by
    dsimp only [splitCopyFeeder]
    refine (Circuit.depth_append_le _ _).trans
      (max_le ?_ (Circuit.depth_pi_le _ (hcmp_d idx)))
    refine (Circuit.depth_append_le _ _).trans (max_le ?_ ((hγ_d idx).trans (by decide)))
    exact (Circuit.depth_append_le _ _).trans
      (max_le (by rw [Circuit.depth_wiring]; exact Nat.zero_le 4)
        (by rw [Circuit.depth_wiring]; exact Nat.zero_le 4))
  exact Circuit.depth_pi_le _ fun idx =>
    (Circuit.depth_comp_le _ _).trans (Nat.add_le_add_left (hfeed_d idx) C.top.depth)

/-- `splitMultiLeafCircuit` has size at most
`2 ^ r * (C.top.size + C.thr.length * (5 * h + 7) + 2)`. -/
theorem size_splitMultiLeafCircuit_le :
    C.splitMultiLeafCircuit.size ≤
      2 ^ r * (C.top.size + C.thr.length * (5 * h + 7) + 2) := by
  have hγ_sz (idx : Fin (2 ^ r)) :
      (splitGammaCircuit h r C.thr.length (2 ^ r) idx).size = 2 := by
    dsimp only [splitGammaCircuit]
    rw [Circuit.size_comp, Circuit.size_wiring, add_zero, Circuit.size_append,
      Circuit.size_oneGate, Circuit.size_oneGate]
  have hcmp_sz (idx : Fin (2 ^ r)) (j : Fin C.thr.length) :
      (splitCmpGate h C.thr.length (2 ^ r) idx j).size ≤ 5 * h + 7 := by
    dsimp only [splitCmpGate]
    rw [Circuit.size_comp, Circuit.size_wiring, zero_add]
    exact (size_geCircuit_le_five_mul_add_two (h + 1)).trans (by omega)
  have hfeed_sz (idx : Fin (2 ^ r)) :
      (splitCopyFeeder h r C.thr.length (2 ^ r) idx).size ≤ C.thr.length * (5 * h + 7) + 2 := by
    dsimp only [splitCopyFeeder]
    rw [Circuit.size_append, Circuit.size_append, Circuit.size_append, Circuit.size_wiring,
      Circuit.size_wiring, zero_add, zero_add, hγ_sz, Circuit.size_pi]
    have hsum : ∑ j : Fin C.thr.length, (splitCmpGate h C.thr.length (2 ^ r) idx j).size ≤
        C.thr.length * (5 * h + 7) :=
      (Finset.sum_le_sum (g := fun _ => 5 * h + 7) fun j _ => hcmp_sz idx j).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul])
    omega
  dsimp only [splitMultiLeafCircuit, splitMultiLeafTyped]
  rw [Circuit.size_pi]
  exact (Finset.sum_le_sum (g := fun _ => C.top.size + C.thr.length * (5 * h + 7) + 2)
    fun idx _ => by rw [Circuit.size_comp]; have := hfeed_sz idx; omega).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul])

/-- **Batched leaf circuit**: `OR_γ` of `2 ^ r` copies of `C.top` with each bottom LTF replaced by
`geCircuit (h + 1)` reading the left and right `(h + 1)`-bit strict-count rank labels. -/
def splitLeafCircuit :
    Circuit Unbounded.extSignature
      ((h + C.thr.length * (h + 1)) + (h + 2 ^ r * (C.thr.length * (h + 1)))) 1 :=
  (Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.or (2 ^ r))) id).comp
    C.splitMultiLeafCircuit

/-- **Exact semantics of `splitLeafCircuit`**: evaluating on
`(splitLeftLeaves x, splitRightLeaves y)` decides whether there exists `γ : BitString r` with
`C.eval m (x ++ y ++ γ) 0 = true`. -/
theorem eval_splitLeafCircuit (m : ℕ) (x y : BitString h) :
    C.splitLeafCircuit.eval (Unbounded.extInterpretation (modGate m))
      (Fin.append (C.splitLeftLeaves x) (C.splitRightLeaves y)) 0 =
    decide (∃ γ : BitString r, C.eval m (Fin.append (Fin.append x y) γ) 0 = true) := by
  dsimp only [splitLeafCircuit]
  rw [Circuit.eval_comp, Circuit.eval_oneGate, Unbounded.extInterpretation_ac,
    Unbounded.interpretation_or, Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
  constructor
  · rintro ⟨idx, hidx⟩
    exact ⟨(BitString.equivFin r).symm idx,
      (C.eval_splitMultiLeafCircuit m x y idx).symm.trans hidx⟩
  · rintro ⟨γ, hγ⟩
    refine ⟨BitString.equivFin r γ, ?_⟩
    simpa only [id_eq, Equiv.symm_apply_apply] using
      (C.eval_splitMultiLeafCircuit m x y (BitString.equivFin r γ)).trans (by
        simpa only [Equiv.symm_apply_apply] using hγ)

/-- `splitLeafCircuit` has depth at most `C.top.depth + 5`. -/
theorem depth_splitLeafCircuit_le : C.splitLeafCircuit.depth ≤ C.top.depth + 5 := by
  dsimp only [splitLeafCircuit]
  have h1 := Circuit.depth_comp_le
    (Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.or (2 ^ r))) id) C.splitMultiLeafCircuit
  rw [Circuit.depth_oneGate] at h1
  have h2 := C.depth_splitMultiLeafCircuit_le
  omega

/-- `splitLeafCircuit` has size at most
`2 ^ r * (C.top.size + C.thr.length * (5 * h + 7) + 2) + 1`. -/
theorem size_splitLeafCircuit_le :
    C.splitLeafCircuit.size ≤
      2 ^ r * (C.top.size + C.thr.length * (5 * h + 7) + 2) + 1 := by
  dsimp only [splitLeafCircuit]
  rw [Circuit.size_comp, Circuit.size_oneGate]
  have h1 := C.size_splitMultiLeafCircuit_le
  omega

end SplitLeaf

end AccThrCircuit

end ACC0Thr

/-! ### 4. Rank-one `SYM ∘ AND` mask split (`SymAnd.count_append_eq_sum`) -/

namespace SymAnd

namespace SymAndInstance

/-- Left AND-mask evaluation for gate `k` of `I` on the first `a` inputs. -/
@[expose] def leftAnd (I : SymAndInstance) (a : ℕ)
    (k : Fin I.gates.length) (u : BitString a) : Bool :=
  decide (∀ i : Fin a, (I.gates.get k).getD i.val false = true → u i = true)

/-- Right AND-mask evaluation for gate `k` of `I` on the `b` inputs starting at offset `a`. -/
@[expose] def rightAnd (I : SymAndInstance) (a b : ℕ)
    (k : Fin I.gates.length) (v : BitString b) : Bool :=
  decide (∀ j : Fin b, (I.gates.get k).getD (a + j.val) false = true → v j = true)

end SymAndInstance

/-- **Rank-one mask split**: when `I.n = a + b`, the number of AND gates of `I` satisfied by
`Fin.append u v` equals the `{0, 1}` inner product
`∑ k, (I.leftAnd a k u).toNat * (I.rightAnd a b k v).toNat`. -/
theorem count_append_eq_sum (I : SymAndInstance) {a b : ℕ} (hn : I.n = a + b)
    (out : ℕ → Bool) (u : BitString a) (v : BitString b) :
    (I.toSymAnd out).count (hn ▸ Fin.append u v) =
      ∑ k : Fin I.gates.length, (I.leftAnd a k u).toNat * (I.rightAnd a b k v).toNat := by
  rcases I with ⟨n, gates⟩
  dsimp only at hn
  subst hn
  dsimp only [SymAnd.count, SymAndInstance.toSymAnd]
  rw [Multiset.coe_countP, List.countP_map, List.countP_eq_card_filter_getElem,
    Finset.card_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  dsimp only [Function.comp_apply]
  have hiff : (∀ p ∈ gateSet (a + b) gates[k], Fin.append u v p = true) ↔
      (∀ i : Fin a, (gates.get k).getD i.val false = true → u i = true) ∧
      (∀ j : Fin b, (gates.get k).getD (a + j.val) false = true → v j = true) := by
    rw [Fin.getElem_fin, ← List.get_eq_getElem]
    simp only [gateSet, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Fin.forall_fin_add]
    constructor
    · rintro ⟨hl, hr⟩
      exact ⟨fun i hi => by simpa only [Fin.val_castAdd, Fin.append_left] using hl i hi,
        fun j hj => by simpa only [Fin.val_natAdd, Fin.append_right] using hr j hj⟩
    · rintro ⟨hl, hr⟩
      exact ⟨fun i hi => by simpa only [Fin.val_castAdd, Fin.append_left] using hl i hi,
        fun j hj => by simpa only [Fin.val_natAdd, Fin.append_right] using hr j hj⟩
  have hdec (inst : Decidable (∀ i ∈ gateSet (a + b) gates[k], Fin.append u v i = true)) :
      @decide _ inst =
        (SymAndInstance.leftAnd ⟨a + b, gates⟩ a k u &&
          SymAndInstance.rightAnd ⟨a + b, gates⟩ a b k v) := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff, Bool.and_eq_true]
    simp only [SymAndInstance.leftAnd, SymAndInstance.rightAnd, decide_eq_true_eq]
    exact hiff
  have hite (b : Bool) : (if b = true then 1 else 0) = b.toNat := by cases b <;> rfl
  rw [hite, hdec _]
  cases SymAndInstance.leftAnd ⟨a + b, gates⟩ a k u <;>
    cases SymAndInstance.rightAnd ⟨a + b, gates⟩ a b k v <;> decide

end SymAnd

/-- Left/right half-input width `h = (n - ⌊n^(1/p_root)⌋) / 2` for split-and-batch reductions. -/
@[expose] def splitH (p_root n : ℕ) : ℕ := (n - Nat.nthRoot p_root n) / 2

/-- Remaining middle subcube width `r = n - 2 * splitH p_root n`. -/
@[expose] def splitR (p_root n : ℕ) : ℕ := n - 2 * splitH p_root n

/-- Exact partition identity `splitH p_root n + splitH p_root n + splitR p_root n = n`. -/
theorem splitH_add_splitR (p_root n : ℕ) :
    splitH p_root n + splitH p_root n + splitR p_root n = n := by
  dsimp only [splitH, splitR]
  omega

/-- Upper and lower bounds relating `splitR p_root n` and `splitH p_root n` to `Nat.nthRoot`. -/
theorem splitR_bounds {p_root : ℕ} (hp : 0 < p_root) (n : ℕ) :
    Nat.nthRoot p_root n ≤ splitR p_root n ∧ splitR p_root n ≤ Nat.nthRoot p_root n + 1 ∧
      2 * splitH p_root n ≤ n - Nat.nthRoot p_root n ∧ 2 * splitH p_root n ≤ n := by
  have hle : Nat.nthRoot p_root n ≤ n :=
    (Nat.le_self_pow hp.ne' _).trans ((Nat.le_nthRoot_iff hp.ne').1 le_rfl)
  dsimp only [splitH, splitR]
  omega

end Cslib.Circuits.Boolean
