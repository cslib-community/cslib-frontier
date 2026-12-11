/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Khrapchenko
public import CslibFrontier.Computability.Circuit.Boolean.KhrapchenkoDepth
public import CslibFrontier.Computability.Circuit.Boolean.Formula.Restriction
public import CslibFrontier.Computability.Circuit.Boolean.NegationNormalForm
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polarity-split multiplicity Khrapchenko and AM–HM integrality bounds for threshold and majority

This module strengthens Khrapchenko's quadratic De Morgan formula lower bound
(`CslibFrontier/Computability/Circuit/Boolean/Khrapchenko.lean`) on canonical
`Cslib.Circuits.Formula Boolean.signature n`:

1. **Exact monotonicity** (`formulaSize_majority_le_succ`, `formulaSize_majority_mono`):
   `formulaSize (majority n) ≤ formulaSize (majority (n + 1))` for every `n`.
2. **Polarity-split per-coordinate multiplicity Khrapchenko**
   (`Formula.oriented_multiplicity_khrapchenko`): for any De Morgan formula `F` separating `A` from
   `B`, `∑ i, |E_{±,i}(A, B)|^2 / m_i^±(F) ≤ |A| * |B|`. On adjacent Hamming layers
   `(weightLayer n k, weightLayer n (k - 1))`, this yields `∑ i, (posLeafCount F i)⁻¹ ≤ n² / K`
   (`sum_inv_posLeafCount_le_of_separates_weightLayer`), charges negative leaves as dead weight
   `K + F.totalNegLeaves ≤ F.leafSize`, and proves every De Morgan formula for `majority n` has at
   most three read-once variables (`card_readOnce_le_three_of_computes_majority`).
3. **AM–HM integrality lower bounds strictly beyond Khrapchenko**
   (`amhm_integrality_le_totalPosLeaves_of_separates_weightLayer`): via the integer secant bound
   `1 / m ≥ (2q + 1 - m) / (q(q + 1))` at `q = ⌊K / n⌋`,
   `n * (q + 1) - n * q * (n * (q + 1) - K) / K ≤ F.totalPosLeaves`. Whenever `¬ n ∣ K`, this beats
   Khrapchenko by `+1`—covering all odd `majority (2 * m + 1)` (`m ≥ 1`, giving exact
   `formulaSize (majority 3) = 5` and `2 * d + 1 ≤ formulaDepth (majority (2 ^ (d + 1) - 1))`) and
   all `majority (4 * r)` (`r ≥ 1`). At `n = 2 * k * (k - 1)` (`k ≥ 2`), it proves an unconditional
   `+(k + 1) / 2 = Ω(√n)` additive lower bound strictly above Khrapchenko
   (`threshold_sqrt_excess_le_formulaSize`).

## Main definitions

* `Cslib.Circuits.Formula.polarityLeafCount`, `Cslib.Circuits.Formula.posLeafCount`,
  `Cslib.Circuits.Formula.negLeafCount`, `Cslib.Circuits.Formula.totalPosLeaves`,
  `Cslib.Circuits.Formula.totalNegLeaves`: polarity-resolved leaf counts on De Morgan formulas.
* `Cslib.Circuits.Boolean.orientedHammingEdges`: coordinate-directed Hamming-1 edge sets.

## Main results

* `Cslib.Circuits.Boolean.formulaSize_majority_mono`: monotonicity of `formulaSize (majority n)`.
* `Cslib.Circuits.Formula.oriented_multiplicity_khrapchenko`: polarity-split per-coordinate
  multiplicity Khrapchenko inequality.
* `Cslib.Circuits.Boolean.card_readOnce_le_three_of_computes_majority`: at most three read-once
  variables in any De Morgan formula for `majority n`.
* `Cslib.Circuits.Boolean.amhm_integrality_le_totalPosLeaves_of_separates_weightLayer`: master
  AM–HM integrality lower bound beyond Khrapchenko.
* `Cslib.Circuits.Boolean.majority_four_mul_formulaSize_ge_add_one`: strict `+1` bound on
  `majority (4 * r)` (`r ≥ 1`).
* `Cslib.Circuits.Boolean.threshold_sqrt_excess_le_formulaSize`: unconditional `+(k + 1) / 2`
  excess above Khrapchenko on `threshold (2 * k * (k - 1)) k` (`k ≥ 2`).
* `Cslib.Circuits.Boolean.two_mul_add_one_le_formulaDepth_majority_two_pow_sub_one`: formula depth
  lower bound `2 * d + 1 ≤ formulaDepth (majority (2 ^ (d + 1) - 1))` (`d ≥ 1`).
* `Cslib.Circuits.Boolean.formulaSize_majority_three`: exact `formulaSize (majority 3) = 5`.

## References

* [V. M. Khrapchenko, *Method of determining lower bounds for the complexity of
  Π-schemes*][Khrapchenko1971b]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*][Jukna2012]
-/

@[expose] public section

namespace Cslib.Circuits

open Finset Function Boolean

section PolarityLeafCount

variable {n : ℕ}

/-- Count of occurrences of variable `i` in a De Morgan formula at polarity `neg` (`false` =
positive under even negation depth, `true` = negative under odd negation depth). -/
def Formula.polarityLeafCount : Formula signature n → Bool → Fin n → ℕ
  | .input j, false, i => if j = i then 1 else 0
  | .input _, true, _ => 0
  | .gate (.const _) _, _, _ => 0
  | .gate .not args, neg, i => polarityLeafCount (args 0) (!neg) i
  | .gate .and args, neg, i =>
      polarityLeafCount (args 0) neg i + polarityLeafCount (args 1) neg i
  | .gate .or args, neg, i =>
      polarityLeafCount (args 0) neg i + polarityLeafCount (args 1) neg i

/-- Positive-polarity leaf multiplicity of coordinate `i`. -/
def Formula.posLeafCount (F : Formula signature n) (i : Fin n) : ℕ := F.polarityLeafCount false i

/-- Negative-polarity leaf multiplicity of coordinate `i`. -/
def Formula.negLeafCount (F : Formula signature n) (i : Fin n) : ℕ := F.polarityLeafCount true i

/-- Total number of positive-polarity input leaves of `F`. -/
def Formula.totalPosLeaves (F : Formula signature n) : ℕ := ∑ i : Fin n, F.posLeafCount i

/-- Total number of negative-polarity input leaves of `F`. -/
def Formula.totalNegLeaves (F : Formula signature n) : ℕ := ∑ i : Fin n, F.negLeafCount i

@[simp] theorem Formula.polarityLeafCount_const (c neg : Bool) (i : Fin n) :
    (Formula.const c : Formula signature n).polarityLeafCount neg i = 0 := rfl

@[simp] theorem Formula.polarityLeafCount_not (F : Formula signature n) (neg : Bool) (i : Fin n) :
    F.not.polarityLeafCount neg i = F.polarityLeafCount (!neg) i := rfl

@[simp] theorem Formula.polarityLeafCount_and (F G : Formula signature n) (neg : Bool) (i : Fin n) :
    (F.and G).polarityLeafCount neg i = F.polarityLeafCount neg i + G.polarityLeafCount neg i := rfl

@[simp] theorem Formula.polarityLeafCount_or (F G : Formula signature n) (neg : Bool) (i : Fin n) :
    (F.or G).polarityLeafCount neg i = F.polarityLeafCount neg i + G.polarityLeafCount neg i := rfl

@[simp] theorem Formula.polarityLeafCount_nnf (F : Formula signature n) (b neg : Bool) (i : Fin n) :
    (F.nnf b).polarityLeafCount neg i = F.polarityLeafCount (neg ^^ b) i := by
  induction F generalizing b neg with
  | input j => cases b <;> cases neg <;> rfl
  | gate op args ih =>
    cases op with
    | const c => cases b <;> rfl
    | not => simp only [Formula.nnf, Formula.polarityLeafCount, ih 0]; cases b <;> cases neg <;> rfl
    | and | or =>
      cases b <;> simp only [Formula.nnf, polarityLeafCount_and, polarityLeafCount_or,
        Formula.polarityLeafCount, ih 0, ih 1, Bool.xor_false, Bool.xor_true]

/-- Positive and negative leaves partition the total leaf size of every De Morgan formula. -/
theorem Formula.totalPosLeaves_add_totalNegLeaves (F : Formula signature n) :
    F.totalPosLeaves + F.totalNegLeaves = F.leafSize := by
  unfold Formula.totalPosLeaves Formula.totalNegLeaves Formula.posLeafCount Formula.negLeafCount
  rw [← Finset.sum_add_distrib]
  induction F with
  | input j => simp [Formula.polarityLeafCount, Formula.leafSize_input]
  | gate op args ih =>
    cases op with
    | const c => simp [Formula.polarityLeafCount, Formula.leafSize_gate]
    | not =>
      simp only [Formula.polarityLeafCount, Bool.not_false, Bool.not_true, Formula.leafSize_gate,
        Fin.sum_univ_one]
      rw [← ih 0]; exact Finset.sum_congr rfl fun _ _ => add_comm _ _
    | and | or =>
      sum_ring [Formula.polarityLeafCount, Formula.leafSize_gate, Fin.sum_univ_two, ← ih 0, ← ih 1]

@[simp] theorem Formula.totalPosLeaves_nnf_false (F : Formula signature n) :
    (F.nnf false).totalPosLeaves = F.totalPosLeaves := by
  simp [Formula.totalPosLeaves, Formula.posLeafCount]

@[simp] theorem Formula.totalNegLeaves_nnf_false (F : Formula signature n) :
    (F.nnf false).totalNegLeaves = F.totalNegLeaves := by
  simp [Formula.totalNegLeaves, Formula.negLeafCount]

end PolarityLeafCount

namespace Boolean

section Monotonicity

private def fixLast {n : ℕ} : Formula signature (n + 1) → Bool → Formula signature n
  | .input i, b => if h : i.val < n then .input ⟨i.val, h⟩ else Formula.const b
  | .gate op args, b => .gate op fun j => fixLast (args j) b

private theorem eval_fixLast {n : ℕ} (F : Formula signature (n + 1)) (b : Bool) (x : BitString n) :
    (fixLast F b).eval interpretation x = F.eval interpretation (Fin.snoc x b) := by
  induction F with
  | input i =>
    simp only [fixLast]
    split_ifs with h
    · simp only [Formula.eval_input, Fin.snoc, h, ↓reduceDIte, cast_eq]; rfl
    · have hi : i = Fin.last n := Fin.ext (by simp only [Fin.val_last]; omega)
      subst hi; simp [Formula.eval_const, Fin.snoc]
  | gate op args ih => simp only [fixLast, Formula.eval_gate]; congr 1; funext j; exact ih j

private theorem leafSize_fixLast_le {n : ℕ} (F : Formula signature (n + 1)) (b : Bool) :
    (fixLast F b).leafSize ≤ F.leafSize := by
  induction F with
  | input i =>
    simp only [fixLast]; split_ifs <;> simp [Formula.leafSize_input, Formula.leafSize_const]
  | gate op args ih =>
    simp only [fixLast, Formula.leafSize_gate]; exact Finset.sum_le_sum fun j _ => ih j

/-- **Exact monotonicity of `formulaSize (majority n)`**: adding one input never decreases leaf
size. -/
theorem formulaSize_majority_le_succ (n : ℕ) :
    formulaSize (majority n) ≤ formulaSize (majority (n + 1)) := by
  obtain ⟨F, hF, hL⟩ := exists_computes_leafSize_eq (majority (n + 1))
  rw [← hL]
  have hw (x : BitString n) (b : Bool) :
      BitString.weight (Fin.snoc x b) = BitString.weight x + b.toNat := by
    simp only [BitString.weight_eq_sum_toNat, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
      Fin.snoc_last]
  by_cases hpar : n % 2 = 0
  · refine (formulaSize_le (F := fixLast F true) fun x => ?_).trans (leafSize_fixLast_le F true)
    rw [eval_fixLast, hF, majority, majority, threshold_apply, threshold_apply, hw]
    simp only [Bool.toNat_true, decide_eq_decide]; omega
  · refine (formulaSize_le (F := fixLast F false) fun x => ?_).trans (leafSize_fixLast_le F false)
    rw [eval_fixLast, hF, majority, majority, threshold_apply, threshold_apply, hw]
    simp only [Bool.toNat_false, add_zero, decide_eq_decide]; omega

/-- `formulaSize (majority n)` is monotone in `n`. -/
theorem formulaSize_majority_mono : Monotone (fun n => formulaSize (majority n)) :=
  monotone_nat_of_le_succ formulaSize_majority_le_succ

end Monotonicity

section OrientedKhrapchenko

variable {n : ℕ}

/-- Oriented Hamming-1 edges along coordinate `i`: pairs `(a, b) ∈ A × B` differing only at `i`
with `a i = !neg` and `b i = neg`. -/
def orientedHammingEdges (neg : Bool) (i : Fin n) (A B : Finset (BitString n)) :
    Finset (BitString n × BitString n) :=
  (A ×ˢ B).filter fun p => p.1 i = !neg ∧ p.2 i = neg ∧ ∀ j, j ≠ i → p.1 j = p.2 j

theorem mem_orientedHammingEdges {neg : Bool} {i : Fin n} {A B : Finset (BitString n)}
    {p : BitString n × BitString n} :
    p ∈ orientedHammingEdges neg i A B ↔
      p.1 ∈ A ∧ p.2 ∈ B ∧ p.1 i = !neg ∧ p.2 i = neg ∧ ∀ j, j ≠ i → p.1 j = p.2 j := by
  simp only [orientedHammingEdges, mem_filter, mem_product, and_assoc]

private theorem card_orientedHammingEdges_swap (neg : Bool) (i : Fin n)
    (A B : Finset (BitString n)) :
    #(orientedHammingEdges neg i A B) = #(orientedHammingEdges (!neg) i B A) := by
  refine card_nbij' Prod.swap Prod.swap (fun p hp => ?_) (fun p hp => ?_)
    (fun _ _ => Prod.swap_swap _) (fun _ _ => Prod.swap_swap _)
  · obtain ⟨ha, hb, h1, h2, hr⟩ := mem_orientedHammingEdges.1 hp
    exact mem_orientedHammingEdges.2 ⟨hb, ha, by simpa using h2, h1, fun j hj => (hr j hj).symm⟩
  · obtain ⟨hb, ha, h1, h2, hr⟩ := mem_orientedHammingEdges.1 hp
    exact mem_orientedHammingEdges.2 ⟨ha, hb, h2, by simpa using h1, fun j hj => (hr j hj).symm⟩

private theorem card_orientedHammingEdges_sq_le (neg : Bool) (i : Fin n)
    (A B : Finset (BitString n)) :
    (#(orientedHammingEdges neg i A B) : ℝ) ^ 2 ≤ (#A : ℝ) * #B := by
  have hnat : #(orientedHammingEdges neg i A B) ^ 2 ≤ #A * #B := by
    rw [sq]
    refine Nat.mul_le_mul
      (card_le_card_of_injOn Prod.fst (fun p hp => (mem_orientedHammingEdges.1 hp).1) ?_)
      (card_le_card_of_injOn Prod.snd (fun p hp => (mem_orientedHammingEdges.1 hp).2.1) ?_)
    · rintro ⟨a, b⟩ hp ⟨a', b'⟩ hp' (rfl : a = a')
      obtain ⟨-, -, -, hb, hr⟩ := mem_orientedHammingEdges.1 hp
      obtain ⟨-, -, -, hb', hr'⟩ := mem_orientedHammingEdges.1 hp'
      exact Prod.ext rfl <| funext fun j =>
        if hj : j = i then by subst hj; rw [hb, hb'] else (hr j hj).symm.trans (hr' j hj)
    · rintro ⟨a, b⟩ hp ⟨a', b'⟩ hp' (rfl : b = b')
      obtain ⟨-, -, ha, -, hr⟩ := mem_orientedHammingEdges.1 hp
      obtain ⟨-, -, ha', -, hr'⟩ := mem_orientedHammingEdges.1 hp'
      exact Prod.ext (funext fun j =>
        if hj : j = i then by subst hj; rw [ha, ha'] else (hr j hj).trans (hr' j hj).symm) rfl
  exact_mod_cast hnat

private theorem card_orientedHammingEdges_filter_snd (neg : Bool) (i : Fin n)
    (A B : Finset (BitString n)) (p : BitString n → Prop) [DecidablePred p] :
    #(orientedHammingEdges neg i A (B.filter p)) +
        #(orientedHammingEdges neg i A (B.filter fun b => ¬p b)) =
      #(orientedHammingEdges neg i A B) := by
  rw [← card_union_of_disjoint]
  · congr 1; ext ⟨a, b⟩; simp only [mem_union, mem_orientedHammingEdges, mem_filter]; tauto
  · rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2
    exact (mem_filter.1 (mem_orientedHammingEdges.1 h2).2.1).2
      (mem_filter.1 (mem_orientedHammingEdges.1 h1).2.1).2

private theorem card_orientedHammingEdges_filter_fst (neg : Bool) (i : Fin n)
    (A B : Finset (BitString n)) (p : BitString n → Prop) [DecidablePred p] :
    #(orientedHammingEdges neg i (A.filter p) B) +
        #(orientedHammingEdges neg i (A.filter fun a => ¬p a) B) =
      #(orientedHammingEdges neg i A B) := by
  rw [card_orientedHammingEdges_swap neg i (A.filter p) B,
    card_orientedHammingEdges_swap neg i (A.filter fun a => ¬p a) B,
    card_orientedHammingEdges_swap neg i A B]
  exact card_orientedHammingEdges_filter_snd (!neg) i B A p

/-- Shared binary-gate combination step for `and` and `or` in oriented multiplicity Khrapchenko. -/
private theorem oriented_khrapchenko_split {neg : Bool} {A B A₁ B₁ A₂ B₂ : Finset (BitString n)}
    {G₁ G₂ : Formula signature n}
    (hcard : ∀ i, #(orientedHammingEdges neg i A₁ B₁) + #(orientedHammingEdges neg i A₂ B₂) =
      #(orientedHammingEdges neg i A B))
    (harea : (#A₁ : ℝ) * #B₁ + (#A₂ : ℝ) * #B₂ = (#A : ℝ) * #B)
    (h1 : (∀ i, G₁.polarityLeafCount neg i = 0 → orientedHammingEdges neg i A₁ B₁ = ∅) ∧
      ∑ i : Fin n, (#(orientedHammingEdges neg i A₁ B₁) : ℝ) ^ 2 /
        (G₁.polarityLeafCount neg i : ℝ) ≤ (#A₁ : ℝ) * #B₁)
    (h2 : (∀ i, G₂.polarityLeafCount neg i = 0 → orientedHammingEdges neg i A₂ B₂ = ∅) ∧
      ∑ i : Fin n, (#(orientedHammingEdges neg i A₂ B₂) : ℝ) ^ 2 /
        (G₂.polarityLeafCount neg i : ℝ) ≤ (#A₂ : ℝ) * #B₂) :
    (∀ i, G₁.polarityLeafCount neg i + G₂.polarityLeafCount neg i = 0 →
      orientedHammingEdges neg i A B = ∅) ∧
      ∑ i : Fin n, (#(orientedHammingEdges neg i A B) : ℝ) ^ 2 /
        ((G₁.polarityLeafCount neg i + G₂.polarityLeafCount neg i : ℕ) : ℝ) ≤ (#A : ℝ) * #B := by
  have htitu : ∀ {e₁ e₂ m₁ m₂ : ℝ}, 0 ≤ m₁ → 0 ≤ m₂ → (m₁ = 0 → e₁ = 0) → (m₂ = 0 → e₂ = 0) →
      (e₁ + e₂) ^ 2 / (m₁ + m₂) ≤ e₁ ^ 2 / m₁ + e₂ ^ 2 / m₂ := by
    intro e₁ e₂ m₁ m₂ hm₁ hm₂ hz1 hz2
    rcases eq_or_lt_of_le hm₁ with rfl | hm₁'; · simp [hz1 rfl]
    rcases eq_or_lt_of_le hm₂ with rfl | hm₂'; · simp [hz2 rfl]
    rw [div_add_div _ _ hm₁'.ne' hm₂'.ne',
      div_le_div_iff₀ (by linarith only [hm₁', hm₂']) (mul_pos hm₁' hm₂')]
    nlinarith only [sq_nonneg (e₁ * m₂ - e₂ * m₁)]
  refine ⟨fun i hi => ?_, ?_⟩
  · have hc := hcard i
    rw [h1.1 i (by omega), h2.1 i (by omega)] at hc
    exact card_eq_zero.1 (by simpa using hc.symm)
  · calc ∑ i : Fin n, (#(orientedHammingEdges neg i A B) : ℝ) ^ 2 /
            ((G₁.polarityLeafCount neg i + G₂.polarityLeafCount neg i : ℕ) : ℝ)
        ≤ ∑ i : Fin n,
            ((#(orientedHammingEdges neg i A₁ B₁) : ℝ) ^ 2 / (G₁.polarityLeafCount neg i : ℝ) +
            (#(orientedHammingEdges neg i A₂ B₂) : ℝ) ^ 2 / (G₂.polarityLeafCount neg i : ℝ)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hci : (#(orientedHammingEdges neg i A B) : ℝ) =
              (#(orientedHammingEdges neg i A₁ B₁) : ℝ) + #(orientedHammingEdges neg i A₂ B₂) := by
            exact_mod_cast (hcard i).symm
          rw [hci, Nat.cast_add]
          exact htitu (Nat.cast_nonneg _) (Nat.cast_nonneg _)
            (fun h0 => by simp [h1.1 i (by exact_mod_cast h0)])
            (fun h0 => by simp [h2.1 i (by exact_mod_cast h0)])
      _ = (∑ i : Fin n,
              (#(orientedHammingEdges neg i A₁ B₁) : ℝ) ^ 2 / (G₁.polarityLeafCount neg i : ℝ)) +
            ∑ i : Fin n,
              (#(orientedHammingEdges neg i A₂ B₂) : ℝ) ^ 2 / (G₂.polarityLeafCount neg i : ℝ) :=
          Finset.sum_add_distrib
      _ ≤ (#A₁ : ℝ) * #B₁ + (#A₂ : ℝ) * #B₂ := add_le_add h1.2 h2.2
      _ = (#A : ℝ) * #B := harea

end OrientedKhrapchenko

end Boolean

section OrientedTheorem

variable {n : ℕ}

/-- **Polarity-split per-coordinate multiplicity Khrapchenko theorem.** -/
theorem Formula.oriented_multiplicity_khrapchenko (F : Formula signature n) (neg : Bool)
    {A B : Finset (BitString n)}
    (hA : ∀ a ∈ A, F.eval interpretation a = true)
    (hB : ∀ b ∈ B, F.eval interpretation b = false) :
    (∀ i, F.polarityLeafCount neg i = 0 → orientedHammingEdges neg i A B = ∅) ∧
      ∑ i : Fin n, (#(orientedHammingEdges neg i A B) : ℝ) ^ 2 /
          (F.polarityLeafCount neg i : ℝ) ≤ (#A : ℝ) * #B := by
  induction F generalizing neg A B with
  | input j =>
    have hdisj : ∀ i, neg = true ∨ i ≠ j → orientedHammingEdges neg i A B = ∅ := fun i hi =>
      Finset.eq_empty_iff_forall_notMem.2 fun ⟨a, b⟩ hp => by
        obtain ⟨ha, hb, hai, _, hrest⟩ := mem_orientedHammingEdges.1 hp
        have haj : a j = true := by simpa [Formula.eval_input] using hA a ha
        have hbj : b j = false := by simpa [Formula.eval_input] using hB b hb
        rcases hi with rfl | hij
        · by_cases hEq : i = j
          · subst hEq; simp [haj] at hai
          · exact Bool.noConfusion ((haj.symm.trans (hrest j (Ne.symm hEq))).trans hbj)
        · exact Bool.noConfusion ((haj.symm.trans (hrest j (Ne.symm hij))).trans hbj)
    cases neg with
    | true =>
      refine ⟨fun i _ => hdisj i (Or.inl rfl), ?_⟩
      have h0 : ∀ i : Fin n, (#(orientedHammingEdges true i A B) : ℝ) ^ 2 /
          ((Formula.input j : Formula signature n).polarityLeafCount true i : ℝ) = 0 := fun i => by
        rw [hdisj i (Or.inl rfl)]; simp
      simp only [h0, Finset.sum_const_zero]; positivity
    | false =>
      refine ⟨fun i hi =>
        hdisj i (Or.inr fun h => by subst h; simp [Formula.polarityLeafCount] at hi), ?_⟩
      rw [Finset.sum_eq_single j]
      · simp only [Formula.polarityLeafCount, ↓reduceIte, Nat.cast_one, div_one]
        exact card_orientedHammingEdges_sq_le false j A B
      · intro i _ hij; rw [hdisj i (Or.inr hij)]; simp
      · intro hj; exact absurd (mem_univ j) hj
  | gate op args ih =>
    cases op with
    | const c =>
      have hempty : ∀ i, orientedHammingEdges neg i A B = ∅ := fun i =>
        Finset.eq_empty_iff_forall_notMem.2 fun ⟨a, b⟩ hp => by
          obtain ⟨ha, hb, -⟩ := mem_orientedHammingEdges.1 hp
          exact Bool.noConfusion ((hA a ha).symm.trans (hB b hb))
      refine ⟨fun i _ => hempty i, ?_⟩
      simp only [hempty, card_empty, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_div, Finset.sum_const_zero]; positivity
    | not =>
      have hsub := ih 0 (!neg) (A := B) (B := A)
        (fun b hb => by simpa [interpretation] using hB b hb)
        (fun a ha => by simpa [interpretation] using hA a ha)
      refine ⟨fun i hi => card_eq_zero.1 ((card_orientedHammingEdges_swap neg i A B).trans
        (by simp [hsub.1 i hi])), ?_⟩
      have hsum : (∑ i : Fin n, (#(orientedHammingEdges neg i A B) : ℝ) ^ 2 /
            ((Formula.gate (σ := signature) .not args).polarityLeafCount neg i : ℝ)) =
          ∑ i : Fin n, (#(orientedHammingEdges (!neg) i B A) : ℝ) ^ 2 /
            ((args 0).polarityLeafCount (!neg) i : ℝ) :=
        Finset.sum_congr rfl fun i _ => by rw [card_orientedHammingEdges_swap neg i A B]; rfl
      rw [hsum, mul_comm]; exact hsub.2
    | and =>
      have hA' (a) (ha : a ∈ A) : (args 0).eval interpretation a = true ∧
          (args 1).eval interpretation a = true := by simpa [interpretation] using hA a ha
      let B₁ := B.filter fun b => (args 0).eval interpretation b = false
      let B₂ := B.filter fun b => ¬(args 0).eval interpretation b = false
      have hBcard : (#B : ℝ) = (#B₁ : ℝ) + (#B₂ : ℝ) := by
        exact_mod_cast (card_filter_add_card_filter_not (s := B)
          (fun b => (args 0).eval interpretation b = false)).symm
      exact oriented_khrapchenko_split (fun i => card_orientedHammingEdges_filter_snd neg i A B _)
        (by rw [hBcard]; ring)
        (ih 0 neg (fun a ha => (hA' a ha).1) fun _ hb => (mem_filter.1 hb).2)
        (ih 1 neg (fun a ha => (hA' a ha).2) fun b hb => by
          simpa [interpretation, Bool.eq_true_of_not_eq_false (mem_filter.1 hb).2] using
            hB b (mem_filter.1 hb).1)
    | or =>
      have hB' (b) (hb : b ∈ B) : (args 0).eval interpretation b = false ∧
          (args 1).eval interpretation b = false := by simpa [interpretation] using hB b hb
      let A₁ := A.filter fun a => (args 0).eval interpretation a = true
      let A₂ := A.filter fun a => ¬(args 0).eval interpretation a = true
      have hAcard : (#A : ℝ) = (#A₁ : ℝ) + (#A₂ : ℝ) := by
        exact_mod_cast (card_filter_add_card_filter_not (s := A)
          (fun a => (args 0).eval interpretation a = true)).symm
      exact oriented_khrapchenko_split (fun i => card_orientedHammingEdges_filter_fst neg i A B _)
        (by rw [hAcard]; ring)
        (ih 0 neg (fun _ ha => (mem_filter.1 ha).2) fun b hb => (hB' b hb).1)
        (ih 1 neg (fun a ha => by
          simpa [interpretation, Bool.eq_false_of_not_eq_true (mem_filter.1 ha).2] using
            hA a (mem_filter.1 ha).1) fun b hb => (hB' b hb).2)

end OrientedTheorem

namespace Boolean

section ThresholdMultiplicity

/-- Exact count of positive Hamming-1 edges along coordinate `i` between adjacent weight layers. -/
theorem card_orientedHammingEdges_weightLayer {n k : ℕ} (hk1 : 1 ≤ k) (i : Fin n) :
    #(orientedHammingEdges false i (BitString.weightLayer n k) (BitString.weightLayer n (k - 1))) =
      (n - 1).choose (k - 1) := by
  have hS : #((univ.erase i).powersetCard (k - 1)) = (n - 1).choose (k - 1) := by
    rw [card_powersetCard, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
  rw [← hS]; symm
  refine Finset.card_bij (fun s _ => (fun j => decide (j ∈ insert i s), fun j => decide (j ∈ s)))
    ?_ ?_ ?_
  · intro s hs
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.1 hs
    have hi_not : i ∉ s := fun hi => (mem_erase.1 (hsub hi)).1 rfl
    refine mem_orientedHammingEdges.2 ⟨BitString.mem_weightLayer.2 ?_,
      BitString.mem_weightLayer.2 ?_, by simp, by simp [hi_not], fun j hj => by simp [hj]⟩
    · rw [BitString.weight]
      have : ({j : Fin n | decide (j ∈ insert i s) = true} : Finset (Fin n)) = insert i s := by
        ext j; simp
      rw [this, card_insert_of_notMem hi_not, hcard]; omega
    · rw [BitString.weight]
      have : ({j : Fin n | decide (j ∈ s) = true} : Finset (Fin n)) = s := by ext j; simp
      rw [this, hcard]
  · intro s₁ _ s₂ _ heq
    ext j; have := congrFun (congrArg Prod.snd heq) j; simpa using this
  · intro p hp
    obtain ⟨_, hb, hai, hbi, hrest⟩ := mem_orientedHammingEdges.1 hp
    refine ⟨{j ∈ univ.erase i | p.2 j = true}, mem_powersetCard.2 ⟨filter_subset _ _, ?_⟩, ?_⟩
    · have hwb : BitString.weight p.2 = k - 1 := BitString.mem_weightLayer.1 hb
      rw [← hwb, BitString.weight]; congr 1; ext j
      by_cases hj : j = i
      · subst hj; simp [hbi]
      · simp [hj]
    · refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
      · by_cases hj : j = i
        · subst hj; simp [hai]
        · simp [hj, hrest j hj]
      · by_cases hj : j = i
        · subst hj; simp [hbi]
        · simp [hj]

private theorem sq_choose_pred_mul_sq_eq {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ((n - 1).choose (k - 1) : ℝ) ^ 2 * (n : ℝ) ^ 2 =
      (k : ℝ) * ((n + 1 - k : ℕ) : ℝ) * (n.choose k : ℝ) * (n.choose (k - 1) : ℝ) := by
  have h1 : n * (n - 1).choose (k - 1) = k * n.choose k := by
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have hstep := Nat.choose_succ_right_eq n' k'
    have hpas := Nat.choose_succ_succ n' k'
    have hadd : (k' + 1) + (n' - k') = n' + 1 := by omega
    calc (n' + 1) * n'.choose k'
        = n'.choose k' * (k' + 1) + n'.choose k' * (n' - k') := by rw [← mul_add, hadd, mul_comm]
      _ = n'.choose k' * (k' + 1) + n'.choose (k' + 1) * (k' + 1) := by rw [← hstep]
      _ = (k' + 1) * (n' + 1).choose (k' + 1) := by rw [hpas]; ring
  have h2 : n * (n - 1).choose (k - 1) = (n + 1 - k) * n.choose (k - 1) := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at h1 ⊢
    rw [h1, show (k' + 1) * n.choose (k' + 1) = (n - k') * n.choose k' by
        linarith only [Nat.choose_succ_right_eq n k'],
      show n - k' = n + 1 - (k' + 1) by omega]
  have hnat : (n - 1).choose (k - 1) ^ 2 * n ^ 2 =
      k * (n + 1 - k) * n.choose k * n.choose (k - 1) := by
    have := congrArg₂ (· * ·) h1 h2
    linarith [show (n - 1).choose (k - 1) ^ 2 * n ^ 2 =
        (n * (n - 1).choose (k - 1)) * (n * (n - 1).choose (k - 1)) by ring,
      show (k * n.choose k) * ((n + 1 - k) * n.choose (k - 1)) =
        k * (n + 1 - k) * n.choose k * n.choose (k - 1) by ring]
  exact_mod_cast hnat

/-- Harmonic positive-multiplicity bound on adjacent Hamming layers `(L_k, L_{k-1})`. -/
theorem sum_inv_posLeafCount_le_of_separates_weightLayer {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {F : Formula signature n}
    (hA : ∀ a ∈ BitString.weightLayer n k, F.eval interpretation a = true)
    (hB : ∀ b ∈ BitString.weightLayer n (k - 1), F.eval interpretation b = false) :
    (∀ i : Fin n, 1 ≤ F.posLeafCount i) ∧
      ∑ i : Fin n, ((F.posLeafCount i : ℝ))⁻¹ ≤
        (n : ℝ) ^ 2 / ((k : ℝ) * ((n + 1 - k : ℕ) : ℝ)) := by
  have hkh := F.oriented_multiplicity_khrapchenko false hA hB
  have hpos_edge : 0 < (n - 1).choose (k - 1) := Nat.choose_pos (by omega)
  have hpos_m : ∀ i : Fin n, 1 ≤ F.posLeafCount i := fun i => by_contra fun h0 => by
    have hc := card_orientedHammingEdges_weightLayer hk1 i
    rw [hkh.1 i (by unfold Formula.posLeafCount at h0; omega), card_empty] at hc; omega
  refine ⟨hpos_m, ?_⟩
  have hbound : ((n - 1).choose (k - 1) : ℝ) ^ 2 * ∑ i : Fin n, ((F.posLeafCount i : ℝ))⁻¹ ≤
      (n.choose k : ℝ) * (n.choose (k - 1) : ℝ) := by
    rw [Finset.mul_sum]
    calc ∑ i : Fin n, ((n - 1).choose (k - 1) : ℝ) ^ 2 * ((F.posLeafCount i : ℝ))⁻¹
        = ∑ i : Fin n, (#(orientedHammingEdges false i (BitString.weightLayer n k)
            (BitString.weightLayer n (k - 1))) : ℝ) ^ 2 / (F.polarityLeafCount false i : ℝ) :=
          Finset.sum_congr rfl fun i _ => by
            rw [card_orientedHammingEdges_weightLayer hk1 i, div_eq_mul_inv, Formula.posLeafCount]
      _ ≤ (#(BitString.weightLayer n k) : ℝ) * #(BitString.weightLayer n (k - 1)) := hkh.2
      _ = (n.choose k : ℝ) * (n.choose (k - 1) : ℝ) := by
          rw [BitString.card_weightLayer, BitString.card_weightLayer]
  have hCpos : 0 < ((n - 1).choose (k - 1) : ℝ) ^ 2 := by positivity
  have hKpos : 0 < (k : ℝ) * ((n + 1 - k : ℕ) : ℝ) := by
    have : 0 < n + 1 - k := by omega
    positivity
  have hratio := sq_choose_pred_mul_sq_eq hk1 hkn
  rw [le_div_iff₀ hKpos]
  refine le_of_mul_le_mul_left ?_ hCpos
  rw [hratio]
  calc ((n - 1).choose (k - 1) : ℝ) ^ 2 *
          ((∑ i : Fin n, ((F.posLeafCount i : ℝ))⁻¹) * ((k : ℝ) * ((n + 1 - k : ℕ) : ℝ)))
      = ((k : ℝ) * ((n + 1 - k : ℕ) : ℝ)) *
          (((n - 1).choose (k - 1) : ℝ) ^ 2 * ∑ i : Fin n, ((F.posLeafCount i : ℝ))⁻¹) := by ring
    _ ≤ ((k : ℝ) * ((n + 1 - k : ℕ) : ℝ)) * ((n.choose k : ℝ) * (n.choose (k - 1) : ℝ)) :=
        mul_le_mul_of_nonneg_left hbound hKpos.le
    _ = (k : ℝ) * ((n + 1 - k : ℕ) : ℝ) * (n.choose k : ℝ) * (n.choose (k - 1) : ℝ) := by ring

/-- For `n ≥ 1`, `r ≥ 1`, any De Morgan formula for `majority n` has `< 4 * r` coordinates of
positive multiplicity `≤ r`. -/
theorem card_posLeafCount_le_lt_four_mul_of_computes_majority {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    {F : Formula signature n} (hF : F.Computes interpretation (majority n)) :
    #{i : Fin n | F.posLeafCount i ≤ r} < 4 * r := by
  let t := (n + 1) / 2
  obtain ⟨hpos, hharm⟩ := sum_inv_posLeafCount_le_of_separates_weightLayer (k := t)
    (by omega) (by omega)
    (fun a ha => (hF a).trans (by
      simp [majority, threshold_apply, BitString.mem_weightLayer.1 ha, t]))
    (fun b hb => (hF b).trans (by
      simp only [majority, threshold_apply, BitString.mem_weightLayer.1 hb, decide_eq_false_iff_not]
      omega))
  have hlt4 : (n : ℝ) ^ 2 / ((t : ℝ) * ((n + 1 - t : ℕ) : ℝ)) < 4 := by
    have hKpos : 0 < (t : ℝ) * ((n + 1 - t : ℕ) : ℝ) := by
      have : 0 < t := by omega
      have : 0 < n + 1 - t := by omega
      positivity
    rw [div_lt_iff₀ hKpos]
    have hnat : n ^ 2 < 4 * (t * (n + 1 - t)) := by
      have hmul : 4 * (t * (n + 1 - t)) = (2 * t) * (2 * (n + 1 - t)) := by ring
      rcases (show 2 * t = n ∨ 2 * t = n + 1 by omega) with h | h
      · rw [hmul, h, show 2 * (n + 1 - t) = n + 2 by omega]
        nlinarith only [hn]
      · rw [hmul, h, show 2 * (n + 1 - t) = n + 1 by omega]
        nlinarith only [hn]
    exact_mod_cast hnat
  let S := (univ : Finset (Fin n)).filter fun i => F.posLeafCount i ≤ r
  have hS : (#S : ℝ) / (r : ℝ) ≤ ∑ i : Fin n, ((F.posLeafCount i : ℝ))⁻¹ := by
    calc (#S : ℝ) / (r : ℝ) = ∑ _i ∈ S, ((r : ℝ))⁻¹ := by simp [div_eq_mul_inv]
      _ ≤ ∑ i ∈ S, ((F.posLeafCount i : ℝ))⁻¹ := Finset.sum_le_sum fun i hi =>
          inv_anti₀ (by exact_mod_cast hpos i) (by exact_mod_cast (mem_filter.1 hi).2)
      _ ≤ ∑ i : Fin n, ((F.posLeafCount i : ℝ))⁻¹ :=
          Finset.sum_le_univ_sum_of_nonneg fun i => inv_nonneg.2 (Nat.cast_nonneg _)
  have hSlt : (#S : ℝ) < 4 * (r : ℝ) := (div_lt_iff₀ (by exact_mod_cast hr : (0 : ℝ) < r)).1
    (hS.trans_lt (hharm.trans_lt hlt4))
  exact_mod_cast hSlt

/-- **At most three read-once variables in any De Morgan formula for `majority n`.** -/
theorem card_readOnce_le_three_of_computes_majority {n : ℕ} (hn : 1 ≤ n)
    {F : Formula signature n} (hF : F.Computes interpretation (majority n)) :
    #{i : Fin n | F.posLeafCount i + F.negLeafCount i ≤ 1} ≤ 3 := by
  have hsub : #{i : Fin n | F.posLeafCount i + F.negLeafCount i ≤ 1} ≤
      #{i : Fin n | F.posLeafCount i ≤ 1} :=
    card_le_card fun i hi => mem_filter.2 ⟨mem_univ i, by have := (mem_filter.1 hi).2; omega⟩
  have hlt := card_posLeafCount_le_lt_four_mul_of_computes_majority hn le_rfl hF
  omega

end ThresholdMultiplicity

section AMHMIntegrality

/-- **Master AM–HM integrality lower bound for threshold separators**: for `1 ≤ k ≤ n`,
`K = k * (n + 1 - k)`, and `q = K / n`, every De Morgan formula separating `weightLayer n k` from
`weightLayer n (k - 1)` satisfies
`n * (q + 1) - n * q * (n * (q + 1) - K) / K ≤ F.totalPosLeaves`. -/
theorem amhm_integrality_le_totalPosLeaves_of_separates_weightLayer {n k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) {F : Formula signature n}
    (hA : ∀ a ∈ BitString.weightLayer n k, F.eval interpretation a = true)
    (hB : ∀ b ∈ BitString.weightLayer n (k - 1), F.eval interpretation b = false) :
    let K := k * (n + 1 - k)
    let q := K / n
    n * (q + 1) - n * q * (n * (q + 1) - K) / K ≤ F.totalPosLeaves := by
  intro K q
  obtain ⟨hm, hharm⟩ := sum_inv_posLeafCount_le_of_separates_weightLayer hk1 hkn hA hB
  have hn : 1 ≤ n := by omega
  have hnK : n ≤ K := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨d, rfl⟩ : ∃ d, n = k' + 1 + d := ⟨n - (k' + 1), by omega⟩
    have h1 : k' + 1 + d + 1 - (k' + 1) = d + 1 := by omega
    have h2 : (k' + 1) * (d + 1) = k' + 1 + d + k' * d := by ring
    change k' + 1 + d ≤ (k' + 1) * (k' + 1 + d + 1 - (k' + 1)); rw [h1, h2]; omega
  have hq : 1 ≤ q := Nat.div_pos hnK hn
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have hq1pos : (0 : ℝ) < (q : ℝ) + 1 := by linarith only [hqpos]
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (lt_of_lt_of_le hn hnK)
  have hsec : ∀ i : Fin n,
      (2 * (q : ℝ) + 1 - (F.posLeafCount i : ℝ)) / ((q : ℝ) * ((q : ℝ) + 1)) ≤
        ((F.posLeafCount i : ℝ))⁻¹ := fun i => by
    have hmi : (0 : ℝ) < F.posLeafCount i := by exact_mod_cast hm i
    rw [div_le_iff₀ (mul_pos hqpos hq1pos)]
    have hnn : (0 : ℝ) ≤
        ((F.posLeafCount i : ℝ) - q) * ((F.posLeafCount i : ℝ) - ((q : ℝ) + 1)) := by
      rcases le_or_gt (F.posLeafCount i) q with hle | hgt
      · have hleR : (F.posLeafCount i : ℝ) ≤ q := by exact_mod_cast hle
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith only [hleR]) (by linarith only [hleR])
      · have hgtR : (q : ℝ) + 1 ≤ F.posLeafCount i := by exact_mod_cast hgt
        exact mul_nonneg (by linarith only [hgtR]) (by linarith only [hgtR])
    rw [← div_eq_inv_mul, le_div_iff₀ hmi]
    linarith only [hnn, show (q : ℝ) * ((q : ℝ) + 1) -
        (2 * (q : ℝ) + 1 - (F.posLeafCount i : ℝ)) * (F.posLeafCount i : ℝ) =
        ((F.posLeafCount i : ℝ) - q) * ((F.posLeafCount i : ℝ) - ((q : ℝ) + 1)) by ring]
  have hsum_sec : ((n : ℝ) * (2 * (q : ℝ) + 1) - (F.totalPosLeaves : ℝ)) /
      ((q : ℝ) * ((q : ℝ) + 1)) ≤ (n : ℝ) ^ 2 / (K : ℝ) := by
    have htot : (F.totalPosLeaves : ℝ) = ∑ i : Fin n, (F.posLeafCount i : ℝ) := by
      simp [Formula.totalPosLeaves]
    calc ((n : ℝ) * (2 * (q : ℝ) + 1) - (F.totalPosLeaves : ℝ)) / ((q : ℝ) * ((q : ℝ) + 1))
        = ∑ i : Fin n, (2 * (q : ℝ) + 1 - (F.posLeafCount i : ℝ)) / ((q : ℝ) * ((q : ℝ) + 1)) := by
          sum_ring [htot, sub_div, card_univ, Fintype.card_fin]
      _ ≤ ∑ i : Fin n, ((F.posLeafCount i : ℝ))⁻¹ := Finset.sum_le_sum fun i _ => hsec i
      _ ≤ (n : ℝ) ^ 2 / (K : ℝ) := by simpa [K, Nat.cast_mul] using hharm
  have hcross : (K : ℝ) * ((n : ℝ) * (2 * (q : ℝ) + 1) - (F.totalPosLeaves : ℝ)) ≤
      (n : ℝ) ^ 2 * ((q : ℝ) * ((q : ℝ) + 1)) := by
    rwa [div_le_div_iff₀ (mul_pos hqpos hq1pos) hKpos, mul_comm _ (K : ℝ)] at hsum_sec
  have hKn : K < n * (q + 1) := by
    have hmod : n * q + K % n = K := Nat.div_add_mod K n
    have hrem : K % n < n := Nat.mod_lt K hn
    have hmul : n * (q + 1) = n * q + n := by ring
    omega
  by_cases hS : n * (q + 1) ≤ F.totalPosLeaves
  · exact (Nat.sub_le _ _).trans hS
  · have hnat : K * (n * (q + 1) - F.totalPosLeaves) ≤ n * q * (n * (q + 1) - K) := by
      have hcast : (K : ℝ) * ((n * (q + 1) - F.totalPosLeaves : ℕ) : ℝ) ≤
          ((n * q : ℕ) : ℝ) * ((n * (q + 1) - K : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_mul n q,
          Nat.cast_mul n (q + 1), Nat.cast_add, Nat.cast_one]
        linarith
      exact_mod_cast hcast
    have hdiv : n * (q + 1) - F.totalPosLeaves ≤ n * q * (n * (q + 1) - K) / K :=
      (Nat.le_div_iff_mul_le (lt_of_lt_of_le hn hnK)).2 (by rwa [mul_comm])
    omega

/-- Positive-leaf Khrapchenko with dead-weight negation penalty on adjacent Hamming layers. -/
theorem mul_add_totalNegLeaves_le_leafSize_of_separates_weightLayer {n k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) {F : Formula signature n}
    (hA : ∀ a ∈ BitString.weightLayer n k, F.eval interpretation a = true)
    (hB : ∀ b ∈ BitString.weightLayer n (k - 1), F.eval interpretation b = false) :
    k * (n + 1 - k) ≤ F.totalPosLeaves ∧ k * (n + 1 - k) + F.totalNegLeaves ≤ F.leafSize := by
  set K := k * (n + 1 - k); set q := K / n
  have hmaster : n * (q + 1) - n * q * (n * (q + 1) - K) / K ≤ F.totalPosLeaves :=
    amhm_integrality_le_totalPosLeaves_of_separates_weightLayer hk1 hkn hA hB
  have hquot : n * q * (n * (q + 1) - K) / K ≤ n * (q + 1) - K :=
    Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ (Nat.mul_div_le K n))
  have hpos : K ≤ F.totalPosLeaves := by
    have hmod : n * q + K % n = K := Nat.div_add_mod K n
    have := Nat.mod_lt K (by omega : 0 < n)
    have : n * (q + 1) = n * q + n := by ring
    omega
  exact ⟨hpos, by linarith [F.totalPosLeaves_add_totalNegLeaves]⟩

/-- Whenever `¬ n ∣ K`, every separator of `(L_k, L_{k-1})` has at least `K + 1` positive leaves. -/
theorem khrapchenko_add_one_le_totalPosLeaves_of_not_dvd {n k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (hndvd : ¬ n ∣ k * (n + 1 - k))
    {F : Formula signature n}
    (hA : ∀ a ∈ BitString.weightLayer n k, F.eval interpretation a = true)
    (hB : ∀ b ∈ BitString.weightLayer n (k - 1), F.eval interpretation b = false) :
    k * (n + 1 - k) + 1 ≤ F.totalPosLeaves := by
  set K := k * (n + 1 - k); set q := K / n
  have hmaster : n * (q + 1) - n * q * (n * (q + 1) - K) / K ≤ F.totalPosLeaves :=
    amhm_integrality_le_totalPosLeaves_of_separates_weightLayer hk1 hkn hA hB
  have hKpos : 0 < K := Nat.mul_pos (by omega) (by omega)
  have hrem_pos : 0 < K % n := Nat.pos_of_ne_zero fun h => hndvd (Nat.dvd_of_mod_eq_zero h)
  have := Nat.mod_lt K (by omega : 0 < n)
  have hmod : n * q + K % n = K := Nat.div_add_mod K n
  have : n * (q + 1) = n * q + n := by ring
  have hquot : n * q * (n * (q + 1) - K) / K < n * (q + 1) - K :=
    (Nat.div_lt_iff_lt_mul hKpos).2 <| by
      rw [mul_comm (n * (q + 1) - K) K]
      exact Nat.mul_lt_mul_of_pos_right (by omega : n * q < K) (by omega)
  omega

private theorem majority_layer_sep {n : ℕ} (hn : 1 ≤ n) {F : Formula signature n}
    (hF : F.Computes interpretation (majority n)) :
    (∀ a ∈ BitString.weightLayer n ((n + 1) / 2), F.eval interpretation a = true) ∧
      (∀ b ∈ BitString.weightLayer n ((n + 1) / 2 - 1), F.eval interpretation b = false) :=
  ⟨fun a ha => (hF a).trans (by
      simp only [majority, threshold_apply, BitString.mem_weightLayer.1 ha, decide_eq_true_eq]
      omega),
    fun b hb => (hF b).trans (by
      simp only [majority, threshold_apply, BitString.mem_weightLayer.1 hb, decide_eq_false_iff_not]
      omega)⟩

/-- Strict `+1` beat-Khrapchenko lower bound for all odd `majority (2 * m + 1)` (`m ≥ 1`). -/
theorem majority_odd_formulaSize_ge_add_one {m : ℕ} (hm : 1 ≤ m) :
    (m + 1) ^ 2 + 1 ≤ formulaSize (majority (2 * m + 1)) := by
  rw [le_formulaSize_iff]; intro F hF
  have hndvd : ¬ (2 * m + 1) ∣ (m + 1) * (2 * m + 1 + 1 - (m + 1)) := fun hdvd => by
    rw [show (m + 1) * (2 * m + 1 + 1 - (m + 1)) = (m + 1) * (m + 1) by congr 1; omega] at hdvd
    have hcop : Nat.Coprime (2 * m + 1) (m + 1) := Nat.eq_one_of_dvd_one (by
      simpa [show 2 * (m + 1) - (2 * m + 1) = 1 by omega] using
        Nat.dvd_sub (dvd_mul_of_dvd_right (Nat.gcd_dvd_right (2 * m + 1) (m + 1)) 2)
          (Nat.gcd_dvd_left (2 * m + 1) (m + 1)))
    have := Nat.le_of_dvd (by omega) (hcop.dvd_of_dvd_mul_left hdvd); omega
  have hsep := majority_layer_sep (by omega) hF
  rw [show (2 * m + 1 + 1) / 2 = m + 1 by omega] at hsep
  have hpos := khrapchenko_add_one_le_totalPosLeaves_of_not_dvd (by omega) (by omega) hndvd
    hsep.1 hsep.2
  rw [show (m + 1) * (2 * m + 1 + 1 - (m + 1)) = (m + 1) ^ 2 by
    rw [show 2 * m + 1 + 1 - (m + 1) = m + 1 by omega, sq]] at hpos
  linarith [F.totalPosLeaves_add_totalNegLeaves]

/-- Strict `+1` beat-Khrapchenko lower bound for all even `majority (4 * r)` (`r ≥ 1`). -/
theorem majority_four_mul_formulaSize_ge_add_one {r : ℕ} (hr : 1 ≤ r) :
    2 * r * (2 * r + 1) + 1 ≤ formulaSize (majority (4 * r)) := by
  rw [le_formulaSize_iff]; intro F hF
  have hndvd : ¬ (4 * r) ∣ (2 * r) * (4 * r + 1 - 2 * r) := fun ⟨c, hc⟩ => by
    rw [show (2 * r) * (4 * r + 1 - 2 * r) = 2 * r * (2 * r + 1) by congr 1; omega] at hc
    have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2 * r)
      (by linarith : 2 * r * (2 * r + 1) = 2 * r * (2 * c))
    omega
  have hsep := majority_layer_sep (by omega) hF
  rw [show (4 * r + 1) / 2 = 2 * r by omega] at hsep
  have hpos := khrapchenko_add_one_le_totalPosLeaves_of_not_dvd (by omega) (by omega) hndvd
    hsep.1 hsep.2
  rw [show (2 * r) * (4 * r + 1 - 2 * r) = 2 * r * (2 * r + 1) by congr 1; omega] at hpos
  linarith [F.totalPosLeaves_add_totalNegLeaves]

/-- **Unconditional `Ω(√n)` additive excess strictly beyond Khrapchenko on threshold functions**:
for `k ≥ 2` and `n = 2 * k * (k - 1)`, `k * (n + 1 - k) + (k + 1) / 2 ≤ F.totalPosLeaves`. -/
theorem threshold_sqrt_excess_le_totalPosLeaves {k : ℕ} (hk : 2 ≤ k)
    {F : Formula signature (2 * k * (k - 1))}
    (hA : ∀ a ∈ BitString.weightLayer (2 * k * (k - 1)) k, F.eval interpretation a = true)
    (hB : ∀ b ∈ BitString.weightLayer (2 * k * (k - 1)) (k - 1), F.eval interpretation b = false) :
    k * (2 * k * (k - 1) + 1 - k) + (k + 1) / 2 ≤ F.totalPosLeaves := by
  let n := 2 * k * (k - 1)
  set m := k - 2
  set P := k * (k - 1)
  have hkm1 : k - 1 = m + 1 := by omega
  have hk_eq : k = m + 2 := by omega
  have hP_eq : P = (m + 2) * (m + 1) := by dsimp only [P]; rw [hkm1, hk_eq]
  have hn_two : n = 2 * P := by dsimp only [n, P]; ring
  have hP_pos : 0 < P := Nat.mul_pos (by omega) (by omega)
  have hkn : k ≤ n := by
    rw [show n = k * (2 * (k - 1)) by dsimp only [n]; ring]
    exact Nat.le_mul_of_pos_right _ (by omega)
  set K := k * (n + 1 - k)
  have hmaster : n * (K / n + 1) - n * (K / n) * (n * (K / n + 1) - K) / K ≤ F.totalPosLeaves :=
    amhm_integrality_le_totalPosLeaves_of_separates_weightLayer (by omega) hkn hA hB
  have hsub : n + 1 - k = (m + 1) * (2 * m + 3) := by
    have : n + 1 = (m + 1) * (2 * m + 3) + k := by rw [hn_two, hP_eq, hk_eq]; ring
    omega
  have hK_eq : K = P * (2 * m + 3) := by
    change k * (n + 1 - k) = _; rw [hsub, hP_eq, hk_eq]; ring
  have hK_split : K = n * (k - 1) + P := by rw [hK_eq, hn_two, hP_eq, hkm1]; ring
  have hq_eq : K / n = k - 1 := by
    rw [hK_split, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
  have hnk : n * k = K + P := by
    rw [show n * k = n * (k - 1) + n by rw [← Nat.mul_add_one, show k - 1 + 1 = k by omega]]; omega
  rw [hq_eq, show k - 1 + 1 = k by omega, show n * k - K = P by omega] at hmaster
  set d := (k + 1) / 2
  have hd_le_P : d ≤ P := (show d ≤ k by omega).trans (Nat.le_mul_of_pos_right _ (by omega))
  have hlt : n * (k - 1) * P < (P - d + 1) * K := by
    have h1_dbl : 2 * ((2 * m + 3) * (d - 1)) ≤ (2 * m + 3) * (m + 1) := by
      rw [show 2 * ((2 * m + 3) * (d - 1)) = (2 * m + 3) * (2 * (d - 1)) by ring]
      exact Nat.mul_le_mul_left _ (by omega : 2 * (d - 1) ≤ m + 1)
    have h1_gap : (2 * m + 3) * (m + 1) + (m + 1) = 2 * P := by rw [hP_eq]; ring
    have h1 : (2 * m + 3) * (d - 1) < P := by omega
    have h2 : (P - d + 1) * K = P * ((2 * m + 3) * P - (2 * m + 3) * (d - 1)) := by
      rw [hK_eq, show P - d + 1 = P - (d - 1) by omega, Nat.sub_mul, Nat.mul_sub P]
      congr 1 <;> ring
    rw [h2, show n * (k - 1) * P = P * (2 * P * (k - 1)) by rw [hn_two]; ring]
    refine Nat.mul_lt_mul_of_pos_left ?_ hP_pos
    have : (2 * m + 3) * P = 2 * P * (k - 1) + P := by rw [hkm1]; ring
    omega
  have hdiv_lt : n * (k - 1) * P / K < P - d + 1 :=
    (Nat.div_lt_iff_lt_mul (by rw [hK_eq]; exact Nat.mul_pos hP_pos (by omega))).2 hlt
  omega

/-- Formula-size corollary: `k * (n + 1 - k) + (k + 1) / 2 ≤ formulaSize (threshold n k)` at
`n = 2 * k * (k - 1)` (`k ≥ 2`). -/
theorem threshold_sqrt_excess_le_formulaSize {k : ℕ} (hk : 2 ≤ k) :
    k * (2 * k * (k - 1) + 1 - k) + (k + 1) / 2 ≤ formulaSize (threshold (2 * k * (k - 1)) k) := by
  rw [le_formulaSize_iff]; intro F hF
  have hpos := threshold_sqrt_excess_le_totalPosLeaves hk (F := F)
    (fun a ha => (hF a).trans (by simp [threshold_apply, BitString.mem_weightLayer.1 ha]))
    (fun b hb => (hF b).trans (by
      simp only [threshold_apply, BitString.mem_weightLayer.1 hb, decide_eq_false_iff_not]; omega))
  linarith [F.totalPosLeaves_add_totalNegLeaves]

/-- **Formula-depth cliff improvement beyond Khrapchenko at all Mersenne majority sizes**:
for every `d ≥ 1`, `2 * d + 1 ≤ formulaDepth (majority (2 ^ (d + 1) - 1))`. -/
theorem two_mul_add_one_le_formulaDepth_majority_two_pow_sub_one {d : ℕ} (hd : 1 ≤ d) :
    2 * d + 1 ≤ formulaDepth (majority (2 ^ (d + 1) - 1)) := by
  have hm1 : 1 ≤ 2 ^ d - 1 := by
    have : 2 ≤ 2 ^ d := by simpa using Nat.pow_le_pow_right (by omega : 0 < 2) hd
    omega
  have hsz : 2 ^ (2 * d) + 1 ≤ formulaSize (majority (2 ^ (d + 1) - 1)) := by
    rw [show 2 ^ (d + 1) - 1 = 2 * (2 ^ d - 1) + 1 by rw [pow_succ]; omega]
    have h := majority_odd_formulaSize_ge_add_one hm1
    rwa [show (2 ^ d - 1 + 1) ^ 2 = 2 ^ (2 * d) by
      rw [show 2 ^ d - 1 + 1 = 2 ^ d by omega, ← pow_mul, mul_comm]] at h
  refine le_trans ?_ (clog_le_formulaDepth_of_le_leafSize fun F hF => hsz.trans (formulaSize_le hF))
  exact (Nat.lt_clog_iff_pow_lt one_lt_two).2 (by omega)

/-- Exact De Morgan formula size of `majority 3` is `5` (tight at the `+1` boundary). -/
theorem formulaSize_majority_three : formulaSize (majority 3) = 5 := by
  refine le_antisymm ?_ (by simpa using majority_odd_formulaSize_ge_add_one (m := 1) le_rfl)
  let F : Formula signature 3 :=
    ((Formula.input 0).and (Formula.input 1)).or
      (((Formula.input 0).or (Formula.input 1)).and (Formula.input 2))
  refine (formulaSize_le (F := F) fun x => ?_).trans_eq rfl
  simp only [F, Formula.eval_or, Formula.eval_and, Formula.eval_input, majority, threshold_apply,
    BitString.weight_eq_sum_toNat, Fin.sum_univ_three]
  cases x 0 <;> cases x 1 <;> cases x 2 <;> decide

end AMHMIntegrality

end Boolean

end Cslib.Circuits
