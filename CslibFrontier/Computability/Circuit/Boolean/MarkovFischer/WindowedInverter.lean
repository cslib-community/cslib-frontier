/-
Copyright (c) 2026 Michael Amir, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.DeMorgan
public import CslibFrontier.Computability.Circuit.Boolean.NotCost
public import CslibFrontier.Foundations.Data.BitString.Weight
public import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.Circuit.CompositionDepth
import CslibFrontier.Computability.Circuit.Parallel
import CslibFrontier.Computability.Circuit.Pi
import CslibFrontier.Computability.Circuit.Replication
import CslibFrontier.Computability.Circuit.Simps
import CslibFrontier.Computability.Circuit.Simulation
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Windowed truncated Markov–Fischer inverters

Over the canonical De Morgan basis with constants (`Cslib.Circuits.Boolean.signature`, where
`Boolean.binaryCost` and `Boolean.nonconstantCost` treat constants as free and `Circuit.size` counts
all gates), this module constructs explicit multi-output circuits inverting all `n` input bits on
any Hamming-weight window `[t₁, t₂)` (`0 ≤ t₁ < t₂ ≤ n + 1`, width `w = t₂ - t₁`):

* **Windowed inverter** (`windowedInverter`, `windowedInverterBundle`): exact
  `notCost = Nat.clog 2 w`, `O(n log² n)` binary gates (`≤ (5 * P * p ^ 2 + 3 * P * p) / 2 + 6 * P +
  (w - 1) * (k + 3)` for `p = Nat.clog 2 n`, `P = 2 ^ p`, `k = Nat.clog 2 w`), at most two shared
  constant gates, and `O(log² n)` depth (`≤ p ^ 2 + 2 * p + k * (k + 7) / 2 + 1`).
* **Monotone Batcher odd–even merge:** The internal single-bit sorting network uses the `0`-`NOT`
  monotone comparator `(a ∨ b, a ∧ b)` [Batcher1968]. It cannot reuse
  `Cslib.Circuits.Boolean.bitonicSortCircuit` (`Sorting.lean`), because `CompareSwap.lean`
  implements general multi-bit record comparisons via non-monotone `Formula.lexLt` with `NOT`
  gates.
* **Exact pigeonhole sharpness** (`clog_le_notCost_of_invertsOn`): every `Circuit Boolean.signature
  n n` inverting all inputs of weight in `[t₁, t₂)` uses at least `Nat.clog 2 (t₂ - t₁)` `NOT`
  gates [Markov1958].
* **Special cases & constant-free boundary:** `berkowitz_slice_inverter` recovers single-slice
  `0`-`NOT` inversion (`w = 1`) over `Boolean.signature` with constants [Berkowitz1982];
  `one_le_deMorgan_notCost_of_inverts_const` records that in the genuinely constant-free basis
  `Boolean.DeMorgan.signature`, inverting `0^n` or `1^n` requires at least `1` `NOT` gate.
  `markovFischer_inverter` recovers the full `[0, n + 1)` inverter with exact `Nat.clog 2 (n + 1)`
  `NOT` gates [Markov1958]; its `O(n log² n)` binary-gate size and `O(log² n)` depth come from
  this formalization's monotone Batcher-network construction [Batcher1968] (improving on
  [Fischer1975]'s quadratic-size inverter and matching the `O(n log² n)`-size, `O(log² n)`-depth
  Batcher-based construction of Tanaka–Nishino, whose journal version [BealsNishinoTanaka1998]
  further achieves `O(n log n)` size and `O(log n)` depth via AKS sorting networks).

## Main definitions

* `Cslib.Circuits.Boolean.MarkovFischer.windowedInverterBundle`: shared circuit outputting the `n`
  inverted coordinates, weight indicators `[weight x ≤ t₁]` and `[weight x ≤ t₂ - 2]`, and the
  descending sorted input array of length `2 ^ Nat.clog 2 n`.
* `Cslib.Circuits.Boolean.MarkovFischer.windowedInverter`: the `n`-output windowed truncated
  Markov–Fischer inverter `INV_{n, [t₁, t₂)}`.

## Main results

* `Cslib.Circuits.Boolean.MarkovFischer.windowedInverterBundle_spec`: full correctness, indicator
  and sorted-array semantics, exact `notCost`, `binaryCost`, `size`, and `depth` bounds.
* `Cslib.Circuits.Boolean.MarkovFischer.windowedInverter_spec`: full specification of
  `windowedInverter` (exact `notCost`, `O(n log² n)` binary cost, `size ≤ binaryCost + notCost + 2`,
  `O(log² n)` depth, and pointwise inversion on `[t₁, t₂)`).
* `Cslib.Circuits.Boolean.MarkovFischer.clog_le_notCost_of_invertsOn`: exact Markov pigeonhole
  sharpness lower bound `Nat.clog 2 (t₂ - t₁) ≤ c.program.cost notCost`.
* `Cslib.Circuits.Boolean.MarkovFischer.berkowitz_slice_inverter`: single-slice `w = 1` recovery
  with `0` `NOT` gates over `Boolean.signature` (with constants).
* `Cslib.Circuits.Boolean.MarkovFischer.one_le_deMorgan_notCost_of_inverts_const`: over the
  constant-free basis `Boolean.DeMorgan.signature`, inverting `0^n` or `1^n` requires `≥ 1` `NOT`.
* `Cslib.Circuits.Boolean.MarkovFischer.markovFischer_inverter`: full `[0, n + 1)` inverter with
  exact `Nat.clog 2 (n + 1)` `NOT` gates [Markov1958], plus `O(n log² n)` size and `O(log² n)`
  depth from this formalization's Batcher-network construction [Batcher1968] (improving on
  [Fischer1975]'s quadratic-size inverter; cf. [BealsNishinoTanaka1998] for `O(n log n)` size and
  `O(log n)` depth via AKS sorting networks).

## References

* [K. E. Batcher, *Sorting Networks and Their Applications*][Batcher1968]
* [R. Beals, T. Nishino, and K. Tanaka, *On the complexity of negation-limited Boolean
  networks*][BealsNishinoTanaka1998]
* [S. J. Berkowitz, *On Some Relationships Between Monotone and Non-Monotone Circuit
  Complexity*][Berkowitz1982]
* [M. J. Fischer, *The Complexity of Negation-Limited Networks — A Brief Survey*][Fischer1975]
* [A. A. Markov, *On the Inversion Complexity of a System of Functions*][Markov1958]
-/

public section

namespace Cslib.Circuits.Boolean.MarkovFischer

open Cslib.BitString Finset

/-! ### Primitive gates and depth helpers -/

private def constGate (b : Bool) : Circuit signature 0 1 :=
  ⟨Program.empty.gate ⟨.const b, Fin.elim0⟩, fun _ => .gate 0⟩

private def notGate : Circuit signature 1 1 :=
  ⟨Program.empty.gate ⟨.not, ![.input 0]⟩, fun _ => .gate 0⟩

private def andGate : Circuit signature 2 1 :=
  ⟨Program.empty.gate ⟨.and, ![.input 0, .input 1]⟩, fun _ => .gate 0⟩

private def orGate : Circuit signature 2 1 :=
  ⟨Program.empty.gate ⟨.or, ![.input 0, .input 1]⟩, fun _ => .gate 0⟩

private def maxMin : Circuit signature 2 2 :=
  let p1 : Program signature 2 1 := Program.empty.gate ⟨.or, ![.input 0, .input 1]⟩
  let p2 : Program signature 2 2 := p1.gate ⟨.and, ![.input 0, .input 1]⟩
  ⟨p2, ![.gate 0, .gate 1]⟩

private theorem eval_constGate (b : Bool) (x : BitString 0) :
    (constGate b).eval interpretation x 0 = b := rfl

private theorem eval_notGate (x : BitString 1) :
    notGate.eval interpretation x 0 = !(x 0) := rfl

private theorem eval_andGate (x : BitString 2) :
    andGate.eval interpretation x 0 = (x 0 && x 1) := rfl

private theorem eval_orGate (x : BitString 2) :
    orGate.eval interpretation x 0 = (x 0 || x 1) := rfl

private theorem eval_maxMin (x : BitString 2) :
    maxMin.eval interpretation x 0 = (x 0 || x 1) ∧
    maxMin.eval interpretation x 1 = (x 0 && x 1) := ⟨rfl, rfl⟩

private theorem cost_constGate (b : Bool) (cost : Op → ℕ) :
    (constGate b).program.cost cost = cost (.const b) := by
  simp only [constGate, Program.cost_gate, Program.cost_empty, Nat.zero_add]

private theorem cost_notGate (cost : Op → ℕ) :
    notGate.program.cost cost = cost .not := by
  simp only [notGate, Program.cost_gate, Program.cost_empty, Nat.zero_add]

private theorem cost_andGate (cost : Op → ℕ) :
    andGate.program.cost cost = cost .and := by
  simp only [andGate, Program.cost_gate, Program.cost_empty, Nat.zero_add]

private theorem cost_orGate (cost : Op → ℕ) :
    orGate.program.cost cost = cost .or := by
  simp only [orGate, Program.cost_gate, Program.cost_empty, Nat.zero_add]

private theorem cost_maxMin (cost : Op → ℕ) :
    maxMin.program.cost cost = cost .or + cost .and := by
  simp only [maxMin, Program.cost_gate, Program.cost_empty, Nat.zero_add]

private theorem depth_constGate (b : Bool) : (constGate b).depth = 1 := rfl
private theorem depth_notGate : notGate.depth = 1 := rfl
private theorem depth_andGate : andGate.depth = 1 := rfl
private theorem depth_orGate : orGate.depth = 1 := rfl
private theorem depth_maxMin : maxMin.depth = 1 := rfl

private theorem depth_parallel_le {n m p q : ℕ}
    (c : Circuit signature n m) (d : Circuit signature p q) :
    (c.parallel d).depth ≤ max c.depth d.depth := by
  refine (Circuit.depth_append_le _ _).trans (max_le_max ?_ ?_)
  · exact (Circuit.depth_comp_le _ _).trans (by rw [Circuit.depth_wiring, Nat.add_zero])
  · exact (Circuit.depth_comp_le _ _).trans (by rw [Circuit.depth_wiring, Nat.add_zero])

private theorem depth_parallelFamily_le {n m k : ℕ} (cs : Fin k → Circuit signature n m) {d : ℕ}
    (hd : ∀ j, (cs j).depth ≤ d) :
    (Circuit.parallelFamily cs).depth ≤ d := by
  induction k with
  | zero => simp [Circuit.parallelFamily]
  | succ k ih =>
    unfold Circuit.parallelFamily
    refine (Circuit.depth_comp_le _ _).trans ?_
    rw [Circuit.depth_wiring, Nat.zero_add]
    refine (Circuit.depth_comp_le _ _).trans ?_
    rw [Circuit.depth_wiring, Nat.add_zero]
    exact (depth_parallel_le _ _).trans
      (max_le (ih _ fun j => hd j.castSucc) (hd (Fin.last k)))

private theorem depth_replicate_le {n m : ℕ} (c : Circuit signature n m) (k : ℕ) :
    (c.replicate k).depth ≤ c.depth :=
  depth_parallelFamily_le _ fun _ => le_rfl

private theorem depth_comp_wiring_le {n m p : ℕ} (c : Circuit signature m p)
    (s : Fin m → Fin n) : (c.comp (Circuit.wiring signature s)).depth ≤ c.depth :=
  (Circuit.depth_comp_le _ _).trans (by rw [Circuit.depth_wiring, Nat.add_zero])

private theorem depth_wiring_comp_le {n m p : ℕ} (s : Fin p → Fin m)
    (c : Circuit signature n m) : ((Circuit.wiring signature s).comp c).depth ≤ c.depth :=
  (Circuit.depth_comp_le _ _).trans (by rw [Circuit.depth_wiring, Nat.zero_add])

private def constPair (n : ℕ) : Circuit signature n (n + 2) :=
  (Circuit.id signature n).append
    (((constGate false).comp (Circuit.wiring signature Fin.elim0)).append
      ((constGate true).comp (Circuit.wiring signature Fin.elim0)))

private theorem size_constPair (n : ℕ) : (constPair n).size = 2 := by
  simp [constPair, constGate]

private theorem cost_constPair (n : ℕ) (cost : Op → ℕ) :
    (constPair n).program.cost cost = cost (.const false) + cost (.const true) := by
  simp only [constPair, Circuit.cost_program_append, Circuit.cost_program_comp, Circuit.id,
    Circuit.cost_program_wiring, cost_constGate, Nat.zero_add]

private theorem depth_constPair_le (n : ℕ) : (constPair n).depth ≤ 1 := by
  unfold constPair
  refine (Circuit.depth_append_le _ _).trans (max_le ?_ ?_)
  · simp [Circuit.id]
  · refine (Circuit.depth_append_le _ _).trans (max_le ?_ ?_)
    · exact (depth_comp_wiring_le _ _).trans (by rw [depth_constGate])
    · exact (depth_comp_wiring_le _ _).trans (by rw [depth_constGate])

private theorem eval_constPair_left (n : ℕ) (x : BitString n) (i : Fin n) :
    (constPair n).eval interpretation x (Fin.castAdd 2 i) = x i := by
  simp [constPair, Circuit.id]

private theorem eval_constPair_false (n : ℕ) (x : BitString n) :
    (constPair n).eval interpretation x ⟨n, by omega⟩ = false := by
  have h : (⟨n, by omega⟩ : Fin (n + 2)) = Fin.natAdd n (Fin.castAdd 1 (0 : Fin 1)) :=
    Fin.ext (by simp)
  rw [h]; simp only [constPair, Circuit.eval_append, Fin.append_right, Fin.append_left,
    Circuit.eval_comp, eval_constGate]

private theorem eval_constPair_true (n : ℕ) (x : BitString n) :
    (constPair n).eval interpretation x ⟨n + 1, by omega⟩ = true := by
  have h : (⟨n + 1, by omega⟩ : Fin (n + 2)) = Fin.natAdd n (Fin.natAdd 1 (0 : Fin 1)) :=
    Fin.ext (by simp)
  rw [h]; simp only [constPair, Circuit.eval_append, Fin.append_right,
    Circuit.eval_comp, eval_constGate]

/-! ### Balanced nonempty OR tree and Kogge–Stone prefix-OR -/

private def orTree : (m : ℕ) → Circuit signature (m + 1) 1
  | 0 => Circuit.id signature 1
  | m + 1 =>
      let left := (m + 2) / 2
      let right := m + 2 - left
      let cL := (orTree (left - 1)).comp
        (Circuit.wiring signature fun i : Fin (left - 1 + 1) => ⟨i.val, by omega⟩)
      let cR := (orTree (right - 1)).comp
        (Circuit.wiring signature fun i : Fin (right - 1 + 1) => ⟨left + i.val, by omega⟩)
      orGate.comp (cL.append cR)
termination_by m => m
decreasing_by all_goals omega

private theorem clog_half_le {m : ℕ} (hm : 2 ≤ m) :
    Nat.clog 2 ((m + 1) / 2) + 1 ≤ Nat.clog 2 m := by
  have hk : 1 ≤ Nat.clog 2 m := Nat.clog_pos (by decide) (by omega)
  have hpow : m ≤ 2 ^ Nat.clog 2 m := Nat.le_pow_clog (by decide) m
  have hhalf : (m + 1) / 2 ≤ 2 ^ (Nat.clog 2 m - 1) := by
    have : 2 ^ Nat.clog 2 m = 2 * 2 ^ (Nat.clog 2 m - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hk]
    omega
  have hc : Nat.clog 2 ((m + 1) / 2) ≤ Nat.clog 2 m - 1 :=
    (Nat.clog_le_iff_le_pow (by decide)).2 hhalf
  omega

private theorem orTree_spec (m : ℕ) :
    (orTree m).size = m ∧
    (orTree m).program.cost binaryCost = m ∧
    (orTree m).program.cost notCost = 0 ∧
    (orTree m).depth ≤ Nat.clog 2 (m + 1) ∧
    ∀ x : BitString (m + 1),
      (orTree m).eval interpretation x 0 = decide (∃ i : Fin (m + 1), x i = true) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero =>
      refine ⟨by simp [orTree, Circuit.id],
        by rw [orTree, Circuit.id]; exact Circuit.cost_program_wiring _ _,
        by rw [orTree, Circuit.id]; exact Circuit.cost_program_wiring _ _,
        by simp [orTree, Circuit.id], fun x => ?_⟩
      simp only [orTree, Circuit.id, Circuit.eval_wiring, Function.comp_id]
      cases hx : x 0 <;> simp [Fin.exists_fin_one, hx]
    | succ m =>
      set left := (m + 2) / 2
      set right := m + 2 - left
      have hleft_ge : 1 ≤ left := by omega
      have hright_ge : 1 ≤ right := by omega
      have hlr : left + right = m + 2 := by omega
      have hL_lt : left - 1 < m + 1 := by omega
      have hR_lt : right - 1 < m + 1 := by omega
      obtain ⟨hsL, hbL, hnL, hdL, heL⟩ := ih (left - 1) hL_lt
      obtain ⟨hsR, hbR, hnR, hdR, heR⟩ := ih (right - 1) hR_lt
      rw [orTree]
      have hlr_eq : (m + 2) / 2 = left := rfl
      have hrr_eq : m + 2 - left = right := rfl
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp only [Circuit.size_comp, Circuit.size_append, Circuit.size_wiring]
        have ho : orGate.size = 1 := rfl
        rw [ho, hlr_eq, hrr_eq, hsL, hsR]; omega
      · erw [Circuit.cost_program_comp, Circuit.cost_program_append, Circuit.cost_program_comp,
          Circuit.cost_program_comp, Circuit.cost_program_wiring]
        rw [cost_orGate, binaryCost_or, hlr_eq, hrr_eq, hbL, hbR]
        omega
      · erw [Circuit.cost_program_comp, Circuit.cost_program_append, Circuit.cost_program_comp,
          Circuit.cost_program_comp, Circuit.cost_program_wiring, hnL, hnR]
      · refine (Circuit.depth_comp_le _ _).trans ?_
        rw [depth_orGate]
        have hstep := (Circuit.depth_append_le _ _).trans (max_le
          ((depth_comp_wiring_le (orTree (left - 1))
            (fun i : Fin (left - 1 + 1) =>
              (⟨i.val, by have := i.isLt; omega⟩ : Fin (m + 2)))).trans
            (hdL.trans (Nat.clog_mono_right 2 (show left - 1 + 1 ≤ (m + 2 + 1) / 2 by
              dsimp only [left] at hleft_ge ⊢; omega))))
          ((depth_comp_wiring_le (orTree (right - 1))
            (fun i : Fin (right - 1 + 1) =>
              (⟨left + i.val, by have := i.isLt; omega⟩ : Fin (m + 2)))).trans
            (hdR.trans (Nat.clog_mono_right 2 (show right - 1 + 1 ≤ (m + 2 + 1) / 2 by
              dsimp only [right, left] at hright_ge ⊢; omega)))))
        have hc := clog_half_le (m := m + 2) (by omega)
        exact (Nat.add_le_add_left hstep 1).trans (by rw [Nat.add_comm]; exact hc)
      · intro x
        simp only [Circuit.eval_comp, eval_orGate, Circuit.eval_append]
        have hf0 : (0 : Fin (1 + 1)) = Fin.castAdd 1 (0 : Fin 1) := rfl
        have hf1 : (1 : Fin (1 + 1)) = Fin.natAdd 1 (0 : Fin 1) := rfl
        rw [hf0, Fin.append_left, hf1, Fin.append_right,
          Circuit.eval_wiring, heL, Circuit.eval_wiring, heR]
        apply Bool.eq_iff_iff.2
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        constructor
        · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
          · exact ⟨⟨i.val, by omega⟩, hi⟩
          · exact ⟨⟨left + i.val, by omega⟩, hi⟩
        · rintro ⟨i, hi⟩
          by_cases hlt : i.val < left
          · exact Or.inl ⟨⟨i.val, by omega⟩, hi⟩
          · exact Or.inr ⟨⟨i.val - left, by omega⟩, by
              change x ⟨(m + 2) / 2 + (i.val - left), _⟩ = true
              have heq : (⟨(m + 2) / 2 + (i.val - left), by omega⟩ : Fin (m + 2)) = i :=
                Fin.ext (by
                  dsimp only
                  rw [hlr_eq]
                  exact Nat.add_sub_cancel' (Nat.le_of_not_lt hlt))
              rwa [heq]⟩

private theorem cost_dite {n m : ℕ} {p : Prop} [inst : Decidable p]
    (c₁ : p → Circuit signature n m) (c₂ : ¬p → Circuit signature n m) (f : Op → ℕ) :
    (if h : p then c₁ h else c₂ h).program.cost f =
      if h : p then (c₁ h).program.cost f else (c₂ h).program.cost f := by
  cases inst <;> rfl

private theorem cost_ite {n m : ℕ} (p : Prop) [inst : Decidable p]
    (c₁ c₂ : Circuit signature n m) (f : Op → ℕ) :
    (if p then c₁ else c₂).program.cost f =
      if p then c₁.program.cost f else c₂.program.cost f := by
  cases inst <;> rfl

private theorem size_ite {n m : ℕ} (p : Prop) [inst : Decidable p]
    (c₁ c₂ : Circuit signature n m) :
    (if p then c₁ else c₂).size = if p then c₁.size else c₂.size := by
  cases inst <;> rfl

private def ksStep (m d : ℕ) : Circuit signature m m :=
  Circuit.pi fun i : Fin m =>
    if h : d ≤ i.val then
      orGate.comp (Circuit.wiring signature ![⟨i.val - d, by omega⟩, i])
    else
      Circuit.wiring signature fun _ => i

private theorem ksStep_spec (m d : ℕ) :
    (ksStep m d).size ≤ m ∧
    (ksStep m d).program.cost binaryCost ≤ m ∧
    (ksStep m d).program.cost notCost = 0 ∧
    (ksStep m d).depth ≤ 1 ∧
    ∀ (x : BitString m) (i : Fin m),
      (ksStep m d).eval interpretation x i =
        if h : d ≤ i.val then x ⟨i.val - d, by omega⟩ || x i else x i := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [ksStep, Circuit.size_pi]
    calc (∑ i : Fin m, _) ≤ ∑ _i : Fin m, 1 := Finset.sum_le_sum fun i _ => by
          split_ifs <;> simp [orGate]
      _ = m := by simp
  · rw [ksStep, Circuit.cost_program_pi]
    calc (∑ i : Fin m, _) ≤ ∑ _i : Fin m, 1 := Finset.sum_le_sum fun i _ => by
          rw [cost_dite]; split_ifs
          · erw [Circuit.cost_program_comp, Circuit.cost_program_wiring]
            rw [cost_orGate, binaryCost_or]
          · erw [Circuit.cost_program_wiring]; exact Nat.zero_le 1
      _ = m := by simp
  · rw [ksStep, Circuit.cost_program_pi]
    exact Finset.sum_eq_zero fun i _ => by
      rw [cost_dite]; split_ifs
      · erw [Circuit.cost_program_comp, Circuit.cost_program_wiring]; rfl
      · exact Circuit.cost_program_wiring _ _
  · refine Circuit.depth_pi_le _ fun i => ?_
    split_ifs
    · exact (depth_comp_wiring_le _ _).trans (by rw [depth_orGate])
    · simp only [Circuit.depth_wiring, Nat.zero_le]
  · intro x i
    rw [ksStep, Circuit.eval_pi]
    by_cases h : d ≤ i.val
    · simp only [h, ↓reduceDIte, Circuit.eval_comp, eval_orGate, Circuit.eval_wiring,
        Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    · simp only [h, ↓reduceDIte, Circuit.eval_wiring, Function.comp_apply]

private def ksLoop (m : ℕ) : ℕ → Circuit signature m m
  | 0 => Circuit.id signature m
  | r + 1 => (ksStep m (2 ^ r)).comp (ksLoop m r)

private theorem ksLoop_spec (m r : ℕ) :
    (ksLoop m r).size ≤ m * r ∧
    (ksLoop m r).program.cost binaryCost ≤ m * r ∧
    (ksLoop m r).program.cost notCost = 0 ∧
    (ksLoop m r).depth ≤ r ∧
    ∀ (x : BitString m) (i : Fin m),
      (ksLoop m r).eval interpretation x i =
        decide (∃ j : Fin m, j.val ≤ i.val ∧ i.val < j.val + 2 ^ r ∧ x j = true) := by
  induction r with
  | zero =>
    refine ⟨by simp [ksLoop, Circuit.id], by simp [ksLoop, Circuit.id],
      by simp [ksLoop, Circuit.id], by simp [ksLoop, Circuit.id], fun x i => ?_⟩
    simp only [ksLoop, Circuit.id, Circuit.eval_wiring, Function.comp_id, pow_zero]
    apply Bool.eq_iff_iff.2
    simp only [decide_eq_true_eq]
    constructor
    · intro h; exact ⟨i, le_rfl, by omega, h⟩
    · rintro ⟨j, h1, h2, hj⟩
      have : j = i := Fin.ext (by omega)
      rwa [← this]
  | succ r ih =>
    obtain ⟨hs, hb, hn, hd, he⟩ := ih
    obtain ⟨hsS, hbS, hnS, hdS, heS⟩ := ksStep_spec m (2 ^ r)
    rw [ksLoop]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [Circuit.size_comp, Nat.mul_succ]; omega
    · rw [Circuit.cost_program_comp, Nat.mul_succ]; omega
    · rw [Circuit.cost_program_comp, hn, hnS]
    · exact (Circuit.depth_comp_le _ _).trans (by omega)
    · intro x i
      rw [Circuit.eval_comp, heS]
      apply Bool.eq_iff_iff.2
      by_cases hle : 2 ^ r ≤ i.val
      · simp only [hle, ↓reduceDIte, he, Bool.or_eq_true, decide_eq_true_eq, pow_succ]
        constructor
        · rintro (⟨j, hj1, hj2, hxj⟩ | ⟨j, hj1, hj2, hxj⟩) <;> exact ⟨j, by omega, by omega, hxj⟩
        · rintro ⟨j, hj1, hj2, hxj⟩
          by_cases hmid : j.val ≤ i.val - 2 ^ r
          · exact Or.inl ⟨j, hmid, by omega, hxj⟩
          · exact Or.inr ⟨j, hj1, by omega, hxj⟩
      · simp only [hle, ↓reduceDIte, he, decide_eq_true_eq, pow_succ]
        exact ⟨fun ⟨j, h1, _, hx⟩ => ⟨j, h1, by omega, hx⟩,
          fun ⟨j, h1, _, hx⟩ => ⟨j, h1, by omega, hx⟩⟩

private def prefixOrKS (m : ℕ) : Circuit signature m m :=
  ksLoop m (Nat.clog 2 m)

private theorem prefixOrKS_spec (m : ℕ) :
    (prefixOrKS m).size ≤ m * Nat.clog 2 m ∧
    (prefixOrKS m).program.cost binaryCost ≤ m * Nat.clog 2 m ∧
    (prefixOrKS m).program.cost notCost = 0 ∧
    (prefixOrKS m).depth ≤ Nat.clog 2 m ∧
    ∀ (x : BitString m) (i : Fin m),
      (prefixOrKS m).eval interpretation x i =
        decide (∃ j : Fin m, j.val ≤ i.val ∧ x j = true) := by
  obtain ⟨hs, hb, hn, hd, he⟩ := ksLoop_spec m (Nat.clog 2 m)
  refine ⟨hs, hb, hn, hd, fun x i => ?_⟩
  rw [prefixOrKS, he]
  have hpow : m ≤ 2 ^ Nat.clog 2 m := Nat.le_pow_clog (by decide) m
  apply Bool.eq_iff_iff.2
  simp only [decide_eq_true_eq]
  exact ⟨fun ⟨j, h1, _, hx⟩ => ⟨j, h1, hx⟩, fun ⟨j, h1, hx⟩ => ⟨j, h1, by omega, hx⟩⟩

/-! ### Monotone descending Batcher odd–even merge and top-down inversion -/

private def IsDesc {m : ℕ} (x : BitString m) (wt : ℕ) : Prop :=
  ∀ i : Fin m, x i = decide (i.val < wt)

private def oeMergeLayer (m : ℕ) (hm : 2 ≤ m) : Circuit signature (m + m) (2 * m) :=
  let pairs : Circuit signature (m + m) ((m - 1) * 2) :=
    (maxMin.replicate (m - 1)).comp (Circuit.wiring signature fun idx : Fin ((m - 1) * 2) =>
      let ab := finProdFinEquiv.symm idx
      if ab.2.val = 0 then ⟨m + ab.1.val, by omega⟩
      else ⟨ab.1.val + 1, by omega⟩)
  let ends : Circuit signature (m + m) 2 :=
    Circuit.wiring signature ![⟨0, by omega⟩, ⟨m + (m - 1), by omega⟩]
  (Circuit.wiring signature fun j : Fin (2 * m) =>
    if hj0 : j.val = 0 then Fin.castAdd ((m - 1) * 2) 0
    else if hjl : j.val = 2 * m - 1 then Fin.castAdd ((m - 1) * 2) 1
    else
      let i : Fin (m - 1) := ⟨(j.val - 1) / 2, by have := j.isLt; omega⟩
      let b : Fin 2 := ⟨(j.val - 1) % 2, by omega⟩
      Fin.natAdd 2 (finProdFinEquiv (i, b))).comp (ends.append pairs)

private theorem oeMergeLayer_spec (m : ℕ) (hm : 2 ≤ m) :
    (oeMergeLayer m hm).size = 2 * (m - 1) ∧
    (oeMergeLayer m hm).program.cost binaryCost = 2 * (m - 1) ∧
    (oeMergeLayer m hm).program.cost notCost = 0 ∧
    (oeMergeLayer m hm).depth ≤ 1 ∧
    ∀ (ev od : BitString m) (E O : ℕ),
      IsDesc ev E → IsDesc od O → E ≤ m → O ≤ E → E ≤ O + 2 →
      IsDesc ((oeMergeLayer m hm).eval interpretation (Fin.append ev od)) (E + O) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [oeMergeLayer, maxMin, Nat.mul_comm]
  · unfold oeMergeLayer
    erw [Circuit.cost_program_comp, Circuit.cost_program_wiring, Circuit.cost_program_append,
      Circuit.cost_program_wiring, Circuit.cost_program_comp, Circuit.cost_program_replicate,
      Circuit.cost_program_wiring]
    rw [cost_maxMin, binaryCost_or, binaryCost_and]; ring
  · unfold oeMergeLayer
    erw [Circuit.cost_program_comp, Circuit.cost_program_wiring, Circuit.cost_program_append,
      Circuit.cost_program_wiring, Circuit.cost_program_comp, Circuit.cost_program_replicate,
      Circuit.cost_program_wiring]
    simp
  · unfold oeMergeLayer
    refine (depth_wiring_comp_le _ _).trans ((Circuit.depth_append_le _ _).trans (max_le ?_ ?_))
    · simp only [Circuit.depth_wiring, Nat.zero_le]
    · exact (depth_comp_wiring_le _ _).trans
        ((depth_replicate_le _ _).trans (by rw [depth_maxMin]))
  · intro ev od E O hE hO hEm hOE hEO j
    have hL (k : Fin m) : Fin.append ev od ⟨k.val, by omega⟩ = ev k :=
      Fin.append_left ev od k
    have hR (k : Fin m) : Fin.append ev od ⟨m + k.val, by omega⟩ = od k :=
      Fin.append_right ev od k
    simp only [oeMergeLayer, Circuit.eval_comp, Circuit.eval_wiring, Circuit.eval_append,
      Function.comp_apply]
    split_ifs with h0 hlast
    · rw [Fin.append_left]
      have h0e : Fin.append ev od ⟨0, by omega⟩ = ev ⟨0, by omega⟩ := hL ⟨0, by omega⟩
      change Fin.append ev od ⟨0, by omega⟩ = _
      rw [h0e, hE]
      apply Bool.eq_iff_iff.2; simp only [decide_eq_true_eq]; omega
    · rw [Fin.append_left]
      have hre : Fin.append ev od ⟨m + (m - 1), by omega⟩ = od ⟨m - 1, by omega⟩ :=
        hR ⟨m - 1, by omega⟩
      change Fin.append ev od ⟨m + (m - 1), by omega⟩ = _
      rw [hre, hO]
      apply Bool.eq_iff_iff.2; simp only [decide_eq_true_eq]; omega
    · rw [Fin.append_right, Circuit.eval_replicate_apply]
      set i : Fin (m - 1) := ⟨(j.val - 1) / 2, by have := j.isLt; omega⟩
      have hinp0 : BitString.block
          (Fin.append ev od ∘ fun idx : Fin ((m - 1) * 2) =>
            if (finProdFinEquiv.symm idx).2.val = 0 then
              ⟨m + (finProdFinEquiv.symm idx).1.val, by omega⟩
            else ⟨(finProdFinEquiv.symm idx).1.val + 1, by omega⟩) i 0 =
          od ⟨i.val, by omega⟩ := by
        simp only [BitString.block_apply, Function.comp_apply, Equiv.symm_apply_apply,
          Fin.val_zero, ↓reduceIte]
        exact hR ⟨i.val, by omega⟩
      have hinp1 : BitString.block
          (Fin.append ev od ∘ fun idx : Fin ((m - 1) * 2) =>
            if (finProdFinEquiv.symm idx).2.val = 0 then
              ⟨m + (finProdFinEquiv.symm idx).1.val, by omega⟩
            else ⟨(finProdFinEquiv.symm idx).1.val + 1, by omega⟩) i 1 =
          ev ⟨i.val + 1, by omega⟩ := by
        simp only [BitString.block_apply, Function.comp_apply, Equiv.symm_apply_apply,
          Fin.val_one, one_ne_zero, ↓reduceIte]
        exact hL ⟨i.val + 1, by omega⟩
      have hival : i.val = (j.val - 1) / 2 := rfl
      rcases Nat.mod_two_eq_zero_or_one (j.val - 1) with hpar | hpar
      · have hb : (⟨(j.val - 1) % 2, by omega⟩ : Fin 2) = 0 := Fin.ext hpar
        rw [hb, (eval_maxMin _).1, hinp0, hinp1, hO, hE]
        apply Bool.eq_iff_iff.2
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        omega
      · have hb : (⟨(j.val - 1) % 2, by omega⟩ : Fin 2) = 1 := Fin.ext hpar
        rw [hb, (eval_maxMin _).2, hinp0, hinp1, hO, hE]
        apply Bool.eq_iff_iff.2
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        omega

/-- Monotone descending Batcher odd–even merge of two sorted arrays of length `2 ^ q` [Batcher1968].
Uses zero `NOT` gates and zero constant gates. -/
private def oeMerge : (q : ℕ) → Circuit signature (2 ^ q + 2 ^ q) (2 ^ (q + 1))
  | 0 => maxMin
  | q + 1 =>
      let m := 2 ^ (q + 1)
      let hm : 2 ≤ m := by
        have : 1 ≤ 2 ^ q := Nat.one_le_pow _ _ (by decide)
        dsimp [m]; rw [pow_succ]; omega
      let split : Circuit signature (m + m) ((2 ^ q + 2 ^ q) + (2 ^ q + 2 ^ q)) :=
        Circuit.wiring signature (Fin.addCases
          (Fin.addCases
            (fun i => ⟨2 * i.val, by dsimp [m]; rw [pow_succ]; omega⟩)
            (fun i => ⟨m + 2 * i.val, by dsimp [m]; rw [pow_succ]; omega⟩))
          (Fin.addCases
            (fun i => ⟨2 * i.val + 1, by dsimp [m]; rw [pow_succ]; omega⟩)
            (fun i => ⟨m + (2 * i.val + 1), by dsimp [m]; rw [pow_succ]; omega⟩)))
      (Circuit.wiring signature (Fin.cast (by dsimp [m]; rw [pow_succ, Nat.mul_comm]))).comp
        ((oeMergeLayer m hm).comp (((oeMerge q).parallel (oeMerge q)).comp split))

private theorem oeMerge_spec (q : ℕ) :
    (oeMerge q).size = 2 * (q * 2 ^ q + 1) ∧
    (oeMerge q).program.cost binaryCost = 2 * (q * 2 ^ q + 1) ∧
    (oeMerge q).program.cost notCost = 0 ∧
    (oeMerge q).depth ≤ q + 1 ∧
    ∀ (a b : BitString (2 ^ q)) (u v : ℕ),
      u ≤ 2 ^ q → v ≤ 2 ^ q → IsDesc a u → IsDesc b v →
      IsDesc ((oeMerge q).eval interpretation (Fin.append a b)) (u + v) := by
  induction q with
  | zero =>
    refine ⟨rfl, rfl, rfl, by rw [oeMerge, depth_maxMin], fun a b u v hu hv ha hb j => ?_⟩
    simp only [pow_zero] at hu hv
    fin_cases j
    · change maxMin.eval interpretation (Fin.append a b) 0 = decide (0 < u + v)
      rw [(eval_maxMin _).1]
      have h0 : Fin.append a b (0 : Fin 2) = a 0 := rfl
      have h1 : Fin.append a b (1 : Fin 2) = b 0 := rfl
      rw [h0, h1, ha 0, hb 0]
      apply Bool.eq_iff_iff.2; simp only [Bool.or_eq_true, decide_eq_true_eq, Fin.val_zero]; omega
    · change maxMin.eval interpretation (Fin.append a b) 1 = decide (1 < u + v)
      rw [(eval_maxMin _).2]
      have h0 : Fin.append a b (0 : Fin 2) = a 0 := rfl
      have h1 : Fin.append a b (1 : Fin 2) = b 0 := rfl
      rw [h0, h1, ha 0, hb 0]
      apply Bool.eq_iff_iff.2; simp only [Bool.and_eq_true, decide_eq_true_eq, Fin.val_zero]
      omega
  | succ q ih =>
    obtain ⟨hs, hb, hn, hd, he⟩ := ih
    set m := 2 ^ (q + 1)
    have hm : 2 ≤ m := by
      have : 1 ≤ 2 ^ q := Nat.one_le_pow _ _ (by decide)
      dsimp [m]; rw [pow_succ]; omega
    obtain ⟨hsL, hbL, hnL, hdL, heL⟩ := oeMergeLayer_spec m hm
    have hm2 : m = 2 * 2 ^ q := by dsimp [m]; rw [pow_succ, Nat.mul_comm]
    have hsum_size : 2 * (m - 1) + (2 * (q * 2 ^ q + 1) + 2 * (q * 2 ^ q + 1)) =
        2 * ((q + 1) * m + 1) := by
      have h1 : 2 * (m - 1) + 2 = 2 * m := by omega
      have h2 : 2 * (q * 2 ^ q) = q * m := by rw [hm2]; ring
      linarith
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [oeMerge, Circuit.size_comp, Circuit.size_wiring, Circuit.size_parallel, hs,
        Nat.zero_add, Nat.add_zero]
      change _ + (oeMergeLayer m _).size = 2 * ((q + 1) * m + 1)
      rw [hsL]
      linarith [hsum_size]
    · rw [oeMerge]
      erw [Circuit.cost_program_comp, Circuit.cost_program_wiring, Circuit.cost_program_comp,
        Circuit.cost_program_comp, Circuit.cost_program_parallel, Circuit.cost_program_wiring]
      rw [hbL, hb, Nat.zero_add, Nat.add_zero]
      change _ = 2 * ((q + 1) * m + 1)
      linarith [hsum_size]
    · rw [oeMerge]
      erw [Circuit.cost_program_comp, Circuit.cost_program_wiring, Circuit.cost_program_comp,
        Circuit.cost_program_comp, Circuit.cost_program_parallel, Circuit.cost_program_wiring]
      rw [hnL, hn]
    · unfold oeMerge
      refine (depth_wiring_comp_le _ _).trans ((Circuit.depth_comp_le _ _).trans ?_)
      exact (Nat.add_le_add hdL
        ((depth_comp_wiring_le _ _).trans ((depth_parallel_le _ _).trans (max_le hd hd)))).trans
        (by omega)
    · intro a b u v hu hv ha hb j
      simp only [oeMerge, Circuit.eval_comp, Circuit.eval_wiring, Circuit.eval_parallel,
        Function.comp_apply]
      let aEv : BitString (2 ^ q) := fun i => a ⟨2 * i.val, by omega⟩
      let bEv : BitString (2 ^ q) := fun i => b ⟨2 * i.val, by omega⟩
      let aOd : BitString (2 ^ q) := fun i => a ⟨2 * i.val + 1, by omega⟩
      let bOd : BitString (2 ^ q) := fun i => b ⟨2 * i.val + 1, by omega⟩
      have haEv : IsDesc aEv ((u + 1) / 2) := fun i => by
        dsimp [aEv]; rw [ha]; apply Bool.eq_iff_iff.2; simp only [decide_eq_true_eq]; omega
      have hbEv : IsDesc bEv ((v + 1) / 2) := fun i => by
        dsimp [bEv]; rw [hb]; apply Bool.eq_iff_iff.2; simp only [decide_eq_true_eq]; omega
      have haOd : IsDesc aOd (u / 2) := fun i => by
        dsimp [aOd]; rw [ha]; apply Bool.eq_iff_iff.2; simp only [decide_eq_true_eq]; omega
      have hbOd : IsDesc bOd (v / 2) := fun i => by
        dsimp [bOd]; rw [hb]; apply Bool.eq_iff_iff.2; simp only [decide_eq_true_eq]; omega
      have hEvEq : (Fin.append a b ∘ Fin.addCases
          (Fin.addCases (fun i : Fin (2 ^ q) => (⟨2 * i.val, by omega⟩ : Fin (m + m)))
            (fun i => ⟨m + 2 * i.val, by omega⟩))
          (Fin.addCases (fun i : Fin (2 ^ q) => (⟨2 * i.val + 1, by omega⟩ : Fin (m + m)))
            (fun i => ⟨m + (2 * i.val + 1), by omega⟩))) ∘ Fin.castAdd (2 ^ q + 2 ^ q) =
          Fin.append aEv bEv := by
        funext i
        cases i using Fin.addCases with
        | left i =>
          simp only [Function.comp_apply, Fin.addCases_left, Fin.append_left, aEv]
          exact Fin.append_left a b ⟨2 * i.val, by omega⟩
        | right i =>
          simp only [Function.comp_apply, Fin.addCases_left, Fin.addCases_right, Fin.append_right,
            aEv, bEv]
          exact Fin.append_right a b ⟨2 * i.val, by omega⟩
      have hOdEq : (Fin.append a b ∘ Fin.addCases
          (Fin.addCases (fun i : Fin (2 ^ q) => (⟨2 * i.val, by omega⟩ : Fin (m + m)))
            (fun i => ⟨m + 2 * i.val, by omega⟩))
          (Fin.addCases (fun i : Fin (2 ^ q) => (⟨2 * i.val + 1, by omega⟩ : Fin (m + m)))
            (fun i => ⟨m + (2 * i.val + 1), by omega⟩))) ∘ Fin.natAdd (2 ^ q + 2 ^ q) =
          Fin.append aOd bOd := by
        funext i
        cases i using Fin.addCases with
        | left i =>
          simp only [Function.comp_apply, Fin.addCases_right, Fin.addCases_left, Fin.append_left,
            aOd]
          exact Fin.append_left a b ⟨2 * i.val + 1, by omega⟩
        | right i =>
          simp only [Function.comp_apply, Fin.addCases_right, Fin.append_right, bOd]
          exact Fin.append_right a b ⟨2 * i.val + 1, by omega⟩
      rw [hEvEq, hOdEq]
      have hres := heL _ _ ((u + 1) / 2 + (v + 1) / 2) (u / 2 + v / 2)
        (he aEv bEv _ _ (by omega) (by omega) haEv hbEv)
        (he aOd bOd _ _ (by omega) (by omega) haOd hbOd) (by omega) (by omega) (by omega)
        (Fin.cast (by rw [pow_succ, Nat.mul_comm]) j)
      have hsum : (u + 1) / 2 + (v + 1) / 2 + (u / 2 + v / 2) = u + v := by omega
      simpa only [hsum, Fin.val_cast] using hres

private theorem pow_split {q ℓ : ℕ} (h : ℓ < q) :
    2 ^ (q - 1 - ℓ) * 2 ^ (ℓ + 1) = 2 ^ q := by
  rw [← pow_add]; congr 1; omega

private theorem pow_split_sum {q ℓ : ℕ} (h : ℓ < q) :
    2 ^ (q - 1 - ℓ) * (2 ^ ℓ + 2 ^ ℓ) = 2 ^ q := by
  rw [← Nat.two_mul, Nat.mul_comm 2, ← pow_succ]
  exact pow_split h

private def blockWeight {q : ℕ} (x : BitString (2 ^ q)) (ℓ b : ℕ) : ℕ :=
  #{k : Fin (2 ^ ℓ) | if h : b * 2 ^ ℓ + k.val < 2 ^ q then x ⟨b * 2 ^ ℓ + k.val, h⟩ else false}

private theorem blockWeight_le {q : ℕ} (x : BitString (2 ^ q)) (ℓ b : ℕ) :
    blockWeight x ℓ b ≤ 2 ^ ℓ :=
  (Finset.card_filter_le _ _).trans (by simp)

private theorem blockWeight_zero {q : ℕ} (x : BitString (2 ^ q)) (b : Fin (2 ^ q)) :
    blockWeight x 0 b.val = (x b).toNat := by
  unfold blockWeight
  cases hxb : x b <;> simp [hxb]

private theorem blockWeight_full {q : ℕ} (x : BitString (2 ^ q)) :
    blockWeight x q 0 = weight x := by
  unfold blockWeight weight
  congr 1; ext k; simp

private theorem blockWeight_succ {q ℓ : ℕ} (h : ℓ < q) (x : BitString (2 ^ q))
    (b : ℕ) (hb : b < 2 ^ (q - 1 - ℓ)) :
    blockWeight x (ℓ + 1) b = blockWeight x ℓ (2 * b) + blockWeight x ℓ (2 * b + 1) := by
  have hps := pow_split h
  have htot : (b + 1) * 2 ^ (ℓ + 1) ≤ 2 ^ q := by
    calc (b + 1) * 2 ^ (ℓ + 1) ≤ 2 ^ (q - 1 - ℓ) * 2 ^ (ℓ + 1) :=
          Nat.mul_le_mul_right _ hb
      _ = 2 ^ q := hps
  have h1 : ∀ k : Fin (2 ^ (ℓ + 1)), b * 2 ^ (ℓ + 1) + k.val < 2 ^ q := fun k => by
    have : b * 2 ^ (ℓ + 1) + 2 ^ (ℓ + 1) = (b + 1) * 2 ^ (ℓ + 1) := by ring
    omega
  have h2 : ∀ k : Fin (2 ^ ℓ), (2 * b) * 2 ^ ℓ + k.val < 2 ^ q := fun k => by
    have : (2 * b) * 2 ^ ℓ = b * 2 ^ (ℓ + 1) := by rw [pow_succ]; ring
    have : 2 ^ ℓ ≤ 2 ^ (ℓ + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ ℓ)
    have : b * 2 ^ (ℓ + 1) + 2 ^ (ℓ + 1) = (b + 1) * 2 ^ (ℓ + 1) := by ring
    omega
  have h3 : ∀ k : Fin (2 ^ ℓ), (2 * b + 1) * 2 ^ ℓ + k.val < 2 ^ q := fun k => by
    have : (2 * b + 1) * 2 ^ ℓ + 2 ^ ℓ = (b + 1) * 2 ^ (ℓ + 1) := by rw [pow_succ]; ring
    omega
  unfold blockWeight
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter]
  let e : Fin (2 ^ ℓ + 2 ^ ℓ) ≃ Fin (2 ^ (ℓ + 1)) :=
    finCongr (by rw [pow_succ, Nat.mul_two])
  rw [← Equiv.sum_comp e, Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    have hi : b * 2 ^ (ℓ + 1) + k.val = (2 * b) * 2 ^ ℓ + k.val := by rw [pow_succ]; ring
    have hk : b * 2 ^ (ℓ + 1) + k.val < 2 ^ q := hi ▸ h2 k
    simp only [e, finCongr_apply, Fin.val_cast, Fin.val_castAdd, hk, h2, ↓reduceDIte]
    have hf : (⟨b * 2 ^ (ℓ + 1) + k.val, hk⟩ : Fin (2 ^ q)) = ⟨(2 * b) * 2 ^ ℓ + k.val, h2 k⟩ :=
      Fin.ext hi
    rw [hf]
  · refine Finset.sum_congr rfl fun k _ => ?_
    have hi : b * 2 ^ (ℓ + 1) + (2 ^ ℓ + k.val) = (2 * b + 1) * 2 ^ ℓ + k.val := by
      rw [pow_succ]; ring
    have hk : b * 2 ^ (ℓ + 1) + (2 ^ ℓ + k.val) < 2 ^ q := hi ▸ h3 k
    simp only [e, finCongr_apply, Fin.val_cast, Fin.val_natAdd, hk, h3, ↓reduceDIte]
    have hf : (⟨b * 2 ^ (ℓ + 1) + (2 ^ ℓ + k.val), hk⟩ : Fin (2 ^ q)) =
        ⟨(2 * b + 1) * 2 ^ ℓ + k.val, h3 k⟩ := Fin.ext hi
    rw [hf]

private def LevelSorted {q : ℕ} (x y : BitString (2 ^ q)) (ℓ : ℕ) : Prop :=
  ∀ (b : ℕ) (k : Fin (2 ^ ℓ)) (h : b * 2 ^ ℓ + k.val < 2 ^ q),
    y ⟨b * 2 ^ ℓ + k.val, h⟩ = decide (k.val < blockWeight x ℓ b)

private def sortStep (q ℓ : ℕ) (h : ℓ < q) : Circuit signature (2 ^ q) (2 ^ q) :=
  (Circuit.wiring signature (Fin.cast (pow_split h).symm)).comp
    (((oeMerge ℓ).replicate (2 ^ (q - 1 - ℓ))).comp
      (Circuit.wiring signature (Fin.cast (pow_split_sum h))))

private theorem sortStep_spec {q ℓ : ℕ} (h : ℓ < q) :
    (sortStep q ℓ h).size = ℓ * 2 ^ q + 2 ^ (q - ℓ) ∧
    (sortStep q ℓ h).program.cost binaryCost = ℓ * 2 ^ q + 2 ^ (q - ℓ) ∧
    (sortStep q ℓ h).program.cost notCost = 0 ∧
    (sortStep q ℓ h).depth ≤ ℓ + 1 ∧
    ∀ x y : BitString (2 ^ q),
      LevelSorted x y ℓ → LevelSorted x ((sortStep q ℓ h).eval interpretation y) (ℓ + 1) := by
  obtain ⟨hs, hb, hn, hd, he⟩ := oeMerge_spec ℓ
  have hmul : 2 ^ (q - 1 - ℓ) * (2 * (ℓ * 2 ^ ℓ + 1)) = ℓ * 2 ^ q + 2 ^ (q - ℓ) := by
    have hps := pow_split h
    have h1 : 2 ^ (q - 1 - ℓ) * 2 = 2 ^ (q - ℓ) := by
      rw [← pow_succ]; congr 1; omega
    calc 2 ^ (q - 1 - ℓ) * (2 * (ℓ * 2 ^ ℓ + 1))
        = ℓ * (2 ^ (q - 1 - ℓ) * 2 ^ (ℓ + 1)) + 2 ^ (q - 1 - ℓ) * 2 := by rw [pow_succ]; ring
      _ = ℓ * 2 ^ q + 2 ^ (q - ℓ) := by rw [hps, h1]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [sortStep, hs, hmul]
  · unfold sortStep
    erw [Circuit.cost_program_comp, Circuit.cost_program_wiring, Circuit.cost_program_comp,
      Circuit.cost_program_replicate, Circuit.cost_program_wiring]
    rw [hb, hmul, Nat.zero_add, Nat.add_zero]
  · unfold sortStep
    erw [Circuit.cost_program_comp, Circuit.cost_program_wiring, Circuit.cost_program_comp,
      Circuit.cost_program_replicate, Circuit.cost_program_wiring]
    rw [hn]; simp
  · unfold sortStep
    exact (depth_wiring_comp_le _ _).trans
      ((depth_comp_wiring_le _ _).trans ((depth_replicate_le _ _).trans hd))
  · intro x y hy b k hbk
    have hps := pow_split h
    have hb_lt : b < 2 ^ (q - 1 - ℓ) := by
      by_contra hge
      have : 2 ^ (q - 1 - ℓ) * 2 ^ (ℓ + 1) ≤ b * 2 ^ (ℓ + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    have hidx : Fin.cast (pow_split h).symm ⟨b * 2 ^ (ℓ + 1) + k.val, hbk⟩ =
        finProdFinEquiv (⟨b, hb_lt⟩, k) := by
      apply Fin.ext; simp only [Fin.val_cast, finProdFinEquiv, Equiv.coe_fn_mk]; ring
    simp only [sortStep, Circuit.eval_comp, Circuit.eval_wiring, Function.comp_apply, hidx,
      Circuit.eval_replicate_apply]
    let aL : BitString (2 ^ ℓ) := fun i => y ⟨(2 * b) * 2 ^ ℓ + i.val, by
      have : (2 * b) * 2 ^ ℓ = b * 2 ^ (ℓ + 1) := by rw [pow_succ]; ring
      have : (b + 1) * 2 ^ (ℓ + 1) ≤ 2 ^ q := (Nat.mul_le_mul_right _ hb_lt).trans_eq hps
      have : 2 ^ ℓ ≤ 2 ^ (ℓ + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ ℓ)
      have : b * 2 ^ (ℓ + 1) + 2 ^ (ℓ + 1) = (b + 1) * 2 ^ (ℓ + 1) := by ring
      omega⟩
    let aR : BitString (2 ^ ℓ) := fun i => y ⟨(2 * b + 1) * 2 ^ ℓ + i.val, by
      have : (2 * b + 1) * 2 ^ ℓ + 2 ^ ℓ = (b + 1) * 2 ^ (ℓ + 1) := by rw [pow_succ]; ring
      have : (b + 1) * 2 ^ (ℓ + 1) ≤ 2 ^ q := (Nat.mul_le_mul_right _ hb_lt).trans_eq hps
      omega⟩
    have hblk : BitString.block (y ∘ Fin.cast (pow_split_sum h)) ⟨b, hb_lt⟩ =
        Fin.append aL aR := by
      funext i
      cases i using Fin.addCases with
      | left i =>
        simp only [BitString.block_apply, Function.comp_apply, Fin.append_left, aL]
        congr 1; apply Fin.ext
        simp only [Fin.val_cast, finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_castAdd]; ring
      | right i =>
        simp only [BitString.block_apply, Function.comp_apply, Fin.append_right, aR]
        congr 1; apply Fin.ext
        simp only [Fin.val_cast, finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_natAdd]; ring
    rw [hblk, he aL aR (blockWeight x ℓ (2 * b)) (blockWeight x ℓ (2 * b + 1))
      (blockWeight_le x ℓ (2 * b)) (blockWeight_le x ℓ (2 * b + 1))
      (fun i => hy (2 * b) i _) (fun i => hy (2 * b + 1) i _) k,
      blockWeight_succ h x b hb_lt]

/-- Outputs all `m + 1` sorted levels `0, …, m` concatenated (`(m + 1) * 2 ^ q` wires). -/
private def sortLevels (q : ℕ) : (m : ℕ) → m ≤ q → Circuit signature (2 ^ q) ((m + 1) * 2 ^ q)
  | 0, _ => Circuit.wiring signature (Fin.cast (Nat.one_mul (2 ^ q)))
  | m + 1, hm =>
      let prev := sortLevels q m (by omega)
      let takeLast : Circuit signature ((m + 1) * 2 ^ q) (2 ^ q) :=
        Circuit.wiring signature fun i : Fin (2 ^ q) =>
          ⟨m * 2 ^ q + i.val, by rw [Nat.succ_mul]; omega⟩
      let extend : Circuit signature ((m + 1) * 2 ^ q) ((m + 1) * 2 ^ q + 2 ^ q) :=
        (Circuit.id signature ((m + 1) * 2 ^ q)).append
          ((sortStep q m (by omega)).comp takeLast)
      (Circuit.wiring signature (Fin.cast (Nat.succ_mul (m + 1) (2 ^ q)))).comp (extend.comp prev)

private theorem sortLevels_spec (q m : ℕ) (hm : m ≤ q) :
    (sortLevels q m hm).size =
      ∑ ℓ ∈ Finset.range m, (ℓ * 2 ^ q + 2 ^ (q - ℓ)) ∧
    (sortLevels q m hm).program.cost binaryCost =
      ∑ ℓ ∈ Finset.range m, (ℓ * 2 ^ q + 2 ^ (q - ℓ)) ∧
    (sortLevels q m hm).program.cost notCost = 0 ∧
    (sortLevels q m hm).depth ≤ ∑ ℓ ∈ Finset.range m, (ℓ + 1) ∧
    ∀ (x : BitString (2 ^ q)) (ℓ : ℕ) (hℓ : ℓ ≤ m),
      LevelSorted x (fun i : Fin (2 ^ q) =>
        (sortLevels q m hm).eval interpretation x ⟨ℓ * 2 ^ q + i.val, by
          have : (ℓ + 1) * 2 ^ q ≤ (m + 1) * 2 ^ q := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.succ_mul] at this; omega⟩) ℓ := by
  induction m with
  | zero =>
    refine ⟨by simp [sortLevels], by simp [sortLevels], by simp [sortLevels],
      by simp [sortLevels], fun x ℓ hℓ b k hbk => ?_⟩
    obtain rfl : ℓ = 0 := by omega
    obtain rfl : k = 0 := Fin.ext (by have hk := k.isLt; simp only [pow_zero] at hk; omega)
    simp only [sortLevels, Circuit.eval_wiring, Function.comp_apply, Fin.val_zero, Nat.zero_mul,
      Nat.zero_add, Nat.add_zero]
    have hb : b < 2 ^ q := by simpa using hbk
    rw [blockWeight_zero x ⟨b, hb⟩]
    cases hx : x ⟨b, hb⟩ <;> simp [hx]
  | succ m ih =>
    obtain ⟨hs, hb, hn, hd, he⟩ := ih (by omega)
    obtain ⟨hsS, hbS, hnS, hdS, heS⟩ := sortStep_spec (q := q) (ℓ := m) (by omega)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [sortLevels, Circuit.size_comp, Circuit.size_wiring, Circuit.size_append,
        Circuit.id, hs, hsS, Finset.sum_range_succ, Nat.zero_add, Nat.add_zero]
    · simp only [sortLevels, Circuit.cost_program_comp, Circuit.cost_program_wiring,
        Circuit.cost_program_append, Circuit.id, hb, hbS, Finset.sum_range_succ,
        Nat.zero_add, Nat.add_zero]
    · simp only [sortLevels, Circuit.cost_program_comp, Circuit.cost_program_wiring,
        Circuit.cost_program_append, Circuit.id, hn, hnS, Nat.zero_add]
    · unfold sortLevels
      refine (depth_wiring_comp_le _ _).trans ((Circuit.depth_comp_le _ _).trans ?_)
      rw [Finset.sum_range_succ]
      exact (Nat.add_le_add
        ((Circuit.depth_append_le _ _).trans
          (max_le (by simp [Circuit.id]) ((depth_comp_wiring_le _ _).trans hdS))) hd).trans
        (by omega)
    · intro x ℓ hℓ
      by_cases hlt : ℓ ≤ m
      · have hprev := he x ℓ hlt
        intro b k hbk
        have hidx : ℓ * 2 ^ q + (b * 2 ^ ℓ + k.val) < (m + 1) * 2 ^ q := by
          have hm1 := Nat.mul_le_mul_right (2 ^ q) (show ℓ + 1 ≤ m + 1 by omega)
          rw [Nat.succ_mul] at hm1; omega
        have hidx2 : ℓ * 2 ^ q + (b * 2 ^ ℓ + k.val) < (m + 1 + 1) * 2 ^ q := by
          rw [Nat.succ_mul]; omega
        have heq : (sortLevels q (m + 1) hm).eval interpretation x
            ⟨ℓ * 2 ^ q + (b * 2 ^ ℓ + k.val), hidx2⟩ =
            (sortLevels q m (by omega)).eval interpretation x
              ⟨ℓ * 2 ^ q + (b * 2 ^ ℓ + k.val), hidx⟩ := by
          simp only [sortLevels, Circuit.eval_comp, Circuit.eval_wiring, Circuit.eval_append,
            Circuit.id, Function.comp_apply]
          have hc : Fin.cast (Nat.succ_mul (m + 1) (2 ^ q))
              ⟨ℓ * 2 ^ q + (b * 2 ^ ℓ + k.val), hidx2⟩ =
              Fin.castAdd (2 ^ q) ⟨ℓ * 2 ^ q + (b * 2 ^ ℓ + k.val), hidx⟩ := Fin.ext rfl
          rw [hc, Fin.append_left]
          rfl
        dsimp only
        rw [heq]; exact hprev b k hbk
      · obtain rfl : ℓ = m + 1 := by omega
        have hstep := heS x _ (he x m le_rfl)
        intro b k hbk
        have hidxm : (m + 1) * 2 ^ q + (b * 2 ^ (m + 1) + k.val) < (m + 1 + 1) * 2 ^ q := by
          rw [Nat.succ_mul (m + 1)]; exact Nat.add_lt_add_left hbk _
        have heq : (sortLevels q (m + 1) hm).eval interpretation x
            ⟨(m + 1) * 2 ^ q + (b * 2 ^ (m + 1) + k.val), hidxm⟩ =
            (sortStep q m (by omega)).eval interpretation
              (fun i : Fin (2 ^ q) => (sortLevels q m (by omega)).eval interpretation x
                ⟨m * 2 ^ q + i.val, by rw [Nat.succ_mul]; omega⟩)
              ⟨b * 2 ^ (m + 1) + k.val, hbk⟩ := by
          simp only [sortLevels, Circuit.eval_comp, Circuit.eval_wiring, Circuit.eval_append,
            Function.comp_apply]
          have hc : Fin.cast (Nat.succ_mul (m + 1) (2 ^ q))
              ⟨(m + 1) * 2 ^ q + (b * 2 ^ (m + 1) + k.val), hidxm⟩ =
              Fin.natAdd ((m + 1) * 2 ^ q) ⟨b * 2 ^ (m + 1) + k.val, hbk⟩ := Fin.ext rfl
          rw [hc, Fin.append_right]
          rfl
        dsimp only
        rw [heq]; exact hstep b k hbk

private def downStepCell (ℓ : ℕ) :
    Circuit signature (1 + (2 ^ ℓ + 2 ^ ℓ) + 2 ^ (ℓ + 1)) (2 ^ ℓ + 2 ^ ℓ) :=
  let h := 2 ^ ℓ
  let mergeFrom (isRight : Bool) :
      Circuit signature (1 + (h + h) + 2 ^ (ℓ + 1)) h :=
    let feed : Circuit signature (1 + (h + h) + 2 ^ (ℓ + 1)) (2 ^ (ℓ + 1) + 2 ^ (ℓ + 1)) :=
      Circuit.wiring signature (Fin.addCases
        (fun i : Fin (2 ^ (ℓ + 1)) =>
          if hi : i.val < h then
            if isRight then ⟨1 + h + i.val, by omega⟩ else ⟨1 + i.val, by omega⟩
          else ⟨0, by omega⟩)
        (fun i : Fin (2 ^ (ℓ + 1)) => ⟨1 + (h + h) + i.val, by omega⟩))
    (Circuit.wiring signature fun i : Fin h =>
      ⟨h + i.val, by rw [pow_succ, pow_succ]; omega⟩).comp ((oeMerge (ℓ + 1)).comp feed)
  (mergeFrom true).append (mergeFrom false)

private theorem downStepCell_spec (ℓ : ℕ) :
    (downStepCell ℓ).size = 4 * ((ℓ + 1) * 2 ^ (ℓ + 1) + 1) ∧
    (downStepCell ℓ).program.cost binaryCost = 4 * ((ℓ + 1) * 2 ^ (ℓ + 1) + 1) ∧
    (downStepCell ℓ).program.cost notCost = 0 ∧
    (downStepCell ℓ).depth ≤ ℓ + 2 ∧
    ∀ (inp : BitString (1 + (2 ^ ℓ + 2 ^ ℓ) + 2 ^ (ℓ + 1))) (a b : ℕ),
      inp 0 = false → a ≤ 2 ^ ℓ → b ≤ 2 ^ ℓ →
      (∀ i : Fin (2 ^ ℓ), inp ⟨1 + i.val, by omega⟩ = decide (i.val < a)) →
      (∀ i : Fin (2 ^ ℓ), inp ⟨1 + 2 ^ ℓ + i.val, by omega⟩ = decide (i.val < b)) →
      (∀ i : Fin (2 ^ (ℓ + 1)),
        inp ⟨1 + (2 ^ ℓ + 2 ^ ℓ) + i.val, by omega⟩ = decide (i.val < 2 ^ (ℓ + 1) - (a + b))) →
      (∀ i : Fin (2 ^ ℓ),
        (downStepCell ℓ).eval interpretation inp (Fin.castAdd (2 ^ ℓ) i) =
          decide (i.val < 2 ^ ℓ - a)) ∧
      (∀ i : Fin (2 ^ ℓ),
        (downStepCell ℓ).eval interpretation inp (Fin.natAdd (2 ^ ℓ) i) =
          decide (i.val < 2 ^ ℓ - b)) := by
  obtain ⟨hs, hb, hn, hd, he⟩ := oeMerge_spec (ℓ + 1)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [downStepCell, Circuit.size_append, Circuit.size_comp, Circuit.size_wiring, hs,
      Nat.zero_add, Nat.add_zero]
    omega
  · simp only [downStepCell, Circuit.cost_program_append, Circuit.cost_program_comp,
      Circuit.cost_program_wiring, hb, Nat.zero_add, Nat.add_zero]
    omega
  · simp only [downStepCell, Circuit.cost_program_append, Circuit.cost_program_comp,
      Circuit.cost_program_wiring, hn, Nat.zero_add]
  · unfold downStepCell
    exact (Circuit.depth_append_le _ _).trans (max_le
      ((depth_wiring_comp_le _ _).trans ((depth_comp_wiring_le _ _).trans hd))
      ((depth_wiring_comp_le _ _).trans ((depth_comp_wiring_le _ _).trans hd)))
  · intro inp a b hz ha hb hL hR hZ
    have h2 : 2 ^ (ℓ + 1) = 2 ^ ℓ + 2 ^ ℓ := by rw [pow_succ, Nat.mul_two]
    constructor
    · intro i
      simp only [downStepCell, Circuit.eval_append, Fin.append_left, Circuit.eval_comp,
        Circuit.eval_wiring, Function.comp_apply, ↓reduceIte]
      let padR : BitString (2 ^ (ℓ + 1)) := fun k =>
        if k.val < 2 ^ ℓ then inp ⟨1 + 2 ^ ℓ + k.val, by omega⟩ else inp 0
      let zVec : BitString (2 ^ (ℓ + 1)) := fun k =>
        inp ⟨1 + (2 ^ ℓ + 2 ^ ℓ) + k.val, by omega⟩
      have hfeed : inp ∘ Fin.addCases
          (fun k : Fin (2 ^ (ℓ + 1)) =>
            if hk : k.val < 2 ^ ℓ then
              (⟨1 + 2 ^ ℓ + k.val, by omega⟩ : Fin (1 + (2 ^ ℓ + 2 ^ ℓ) + 2 ^ (ℓ + 1)))
            else ⟨0, by omega⟩)
          (fun k : Fin (2 ^ (ℓ + 1)) => ⟨1 + (2 ^ ℓ + 2 ^ ℓ) + k.val, by omega⟩) =
          Fin.append padR zVec := by
        funext k; cases k using Fin.addCases with
        | left k =>
          simp only [Function.comp_apply, Fin.addCases_left, Fin.append_left, padR]
          split_ifs <;> rfl
        | right k => simp only [Function.comp_apply, Fin.addCases_right, Fin.append_right, zVec]
      have hpadR : IsDesc padR b := fun k => by
        dsimp [padR]; split_ifs with hk
        · exact hR ⟨k.val, hk⟩
        · rw [hz]; apply Bool.eq_iff_iff.2
          simp only [Bool.false_eq_true, decide_eq_true_eq, false_iff, not_lt]
          omega
      rw [hfeed, he padR zVec b (2 ^ (ℓ + 1) - (a + b)) (by omega) (Nat.sub_le _ _) hpadR hZ]
      apply Bool.eq_iff_iff.2; simp only [decide_eq_true_eq]; omega
    · intro i
      simp only [downStepCell, Circuit.eval_append, Fin.append_right, Circuit.eval_comp,
        Circuit.eval_wiring, Function.comp_apply, Bool.false_eq_true, ↓reduceIte]
      let padL : BitString (2 ^ (ℓ + 1)) := fun k =>
        if k.val < 2 ^ ℓ then inp ⟨1 + k.val, by omega⟩ else inp 0
      let zVec : BitString (2 ^ (ℓ + 1)) := fun k =>
        inp ⟨1 + (2 ^ ℓ + 2 ^ ℓ) + k.val, by omega⟩
      have hfeed : inp ∘ Fin.addCases
          (fun k : Fin (2 ^ (ℓ + 1)) =>
            if hk : k.val < 2 ^ ℓ then
              (⟨1 + k.val, by omega⟩ : Fin (1 + (2 ^ ℓ + 2 ^ ℓ) + 2 ^ (ℓ + 1)))
            else ⟨0, by omega⟩)
          (fun k : Fin (2 ^ (ℓ + 1)) => ⟨1 + (2 ^ ℓ + 2 ^ ℓ) + k.val, by omega⟩) =
          Fin.append padL zVec := by
        funext k; cases k using Fin.addCases with
        | left k =>
          simp only [Function.comp_apply, Fin.addCases_left, Fin.append_left, padL]
          split_ifs <;> rfl
        | right k => simp only [Function.comp_apply, Fin.addCases_right, Fin.append_right, zVec]
      have hpadL : IsDesc padL a := fun k => by
        dsimp [padL]; split_ifs with hk
        · exact hL ⟨k.val, hk⟩
        · rw [hz]; apply Bool.eq_iff_iff.2
          simp only [Bool.false_eq_true, decide_eq_true_eq, false_iff, not_lt]
          omega
      rw [hfeed, he padL zVec a (2 ^ (ℓ + 1) - (a + b)) (by omega) (Nat.sub_le _ _) hpadL hZ]
      apply Bool.eq_iff_iff.2; simp only [decide_eq_true_eq]; omega

private def CompSorted {q : ℕ} (x z : BitString (2 ^ q)) (ℓ : ℕ) : Prop :=
  ∀ (b : ℕ) (k : Fin (2 ^ ℓ)) (h : b * 2 ^ ℓ + k.val < 2 ^ q),
    z ⟨b * 2 ^ ℓ + k.val, h⟩ = decide (k.val < 2 ^ ℓ - blockWeight x ℓ b)

private def downStep (q ℓ : ℕ) (h : ℓ < q) :
    Circuit signature (1 + 2 ^ q + 2 ^ q) (2 ^ q) :=
  let r := 2 ^ (q - 1 - ℓ)
  let hps := pow_split h
  let wCell := 1 + (2 ^ ℓ + 2 ^ ℓ) + 2 ^ (ℓ + 1)
  let gather : Circuit signature (1 + 2 ^ q + 2 ^ q) (r * wCell) :=
    Circuit.wiring signature fun idx : Fin (r * wCell) =>
      let ab := finProdFinEquiv.symm idx
      let b := ab.1.val
      let pos := ab.2.val
      if hpos0 : pos = 0 then ⟨0, by omega⟩
      else if hposl : pos < 1 + (2 ^ ℓ + 2 ^ ℓ) then
        ⟨1 + b * 2 ^ (ℓ + 1) + (pos - 1), by
          have : (b + 1) * 2 ^ (ℓ + 1) ≤ 2 ^ q := (Nat.mul_le_mul_right _ ab.1.isLt).trans_eq hps
          have : 2 ^ (ℓ + 1) = 2 ^ ℓ + 2 ^ ℓ := by rw [pow_succ, Nat.mul_two]
          have : b * 2 ^ (ℓ + 1) + 2 ^ (ℓ + 1) = (b + 1) * 2 ^ (ℓ + 1) := by ring
          omega⟩
      else
        ⟨1 + 2 ^ q + b * 2 ^ (ℓ + 1) + (pos - (1 + (2 ^ ℓ + 2 ^ ℓ))), by
          have : (b + 1) * 2 ^ (ℓ + 1) ≤ 2 ^ q := (Nat.mul_le_mul_right _ ab.1.isLt).trans_eq hps
          have : b * 2 ^ (ℓ + 1) + 2 ^ (ℓ + 1) = (b + 1) * 2 ^ (ℓ + 1) := by ring
          have : pos < wCell := ab.2.isLt
          dsimp [wCell] at this
          omega⟩
  (Circuit.wiring signature (Fin.cast (pow_split_sum h).symm)).comp
    (((downStepCell ℓ).replicate r).comp gather)

private theorem downStep_spec {q ℓ : ℕ} (h : ℓ < q) :
    (downStep q ℓ h).size = 4 * (ℓ + 1) * 2 ^ q + 2 * 2 ^ (q - ℓ) ∧
    (downStep q ℓ h).program.cost binaryCost = 4 * (ℓ + 1) * 2 ^ q + 2 * 2 ^ (q - ℓ) ∧
    (downStep q ℓ h).program.cost notCost = 0 ∧
    (downStep q ℓ h).depth ≤ ℓ + 2 ∧
    ∀ (x lvl z : BitString (2 ^ q)),
      LevelSorted x lvl ℓ → CompSorted x z (ℓ + 1) →
      CompSorted x ((downStep q ℓ h).eval interpretation
        (Fin.append (Fin.append (fun _ => false) lvl) z)) ℓ := by
  obtain ⟨hs, hb, hn, hd, he⟩ := downStepCell_spec ℓ
  have hmul : 2 ^ (q - 1 - ℓ) * (4 * ((ℓ + 1) * 2 ^ (ℓ + 1) + 1)) =
      4 * (ℓ + 1) * 2 ^ q + 2 * 2 ^ (q - ℓ) := by
    have hps := pow_split h
    have h1 : 2 ^ (q - 1 - ℓ) * 2 = 2 ^ (q - ℓ) := by rw [← pow_succ]; congr 1; omega
    calc 2 ^ (q - 1 - ℓ) * (4 * ((ℓ + 1) * 2 ^ (ℓ + 1) + 1))
        = 4 * (ℓ + 1) * (2 ^ (q - 1 - ℓ) * 2 ^ (ℓ + 1)) + 2 * (2 ^ (q - 1 - ℓ) * 2) := by ring
      _ = 4 * (ℓ + 1) * 2 ^ q + 2 * 2 ^ (q - ℓ) := by rw [hps, h1]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [downStep, hs, hmul]
  · unfold downStep
    erw [Circuit.cost_program_comp, Circuit.cost_program_wiring, Circuit.cost_program_comp,
      Circuit.cost_program_replicate, Circuit.cost_program_wiring]
    rw [hb, hmul, Nat.zero_add, Nat.add_zero]
  · unfold downStep
    erw [Circuit.cost_program_comp, Circuit.cost_program_wiring, Circuit.cost_program_comp,
      Circuit.cost_program_replicate, Circuit.cost_program_wiring]
    rw [hn]; simp
  · unfold downStep
    exact (depth_wiring_comp_le _ _).trans
      ((depth_comp_wiring_le _ _).trans ((depth_replicate_le _ _).trans hd))
  · intro x lvl z hlvl hz b k hbk
    have hps := pow_split h
    have h2 : 2 ^ (ℓ + 1) = 2 ^ ℓ + 2 ^ ℓ := by rw [pow_succ, Nat.mul_two]
    set p := b / 2
    have hp : p < 2 ^ (q - 1 - ℓ) := by
      by_contra hge
      have h1 : 2 ^ (q - 1 - ℓ) * 2 ^ (ℓ + 1) ≤ p * 2 ^ (ℓ + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      have h2' : p * 2 ^ (ℓ + 1) ≤ b * 2 ^ ℓ := by
        rw [pow_succ]; calc p * (2 ^ ℓ * 2) = (2 * p) * 2 ^ ℓ := by ring
          _ ≤ b * 2 ^ ℓ := Nat.mul_le_mul_right _ (by omega)
      omega
    have hp_le : p * 2 ^ (ℓ + 1) + 2 ^ (ℓ + 1) ≤ 2 ^ q := by
      have hp1 := (Nat.mul_le_mul_right (2 ^ (ℓ + 1)) hp).trans_eq hps
      rw [Nat.succ_mul] at hp1; exact hp1
    let inp : BitString (1 + 2 ^ q + 2 ^ q) :=
      Fin.append (Fin.append (fun _ => false) lvl) z
    let cellInp : BitString (1 + (2 ^ ℓ + 2 ^ ℓ) + 2 ^ (ℓ + 1)) := fun j =>
      if hj0 : j.val = 0 then inp ⟨0, by omega⟩
      else if hjl : j.val < 1 + (2 ^ ℓ + 2 ^ ℓ) then
        inp ⟨1 + p * 2 ^ (ℓ + 1) + (j.val - 1), by omega⟩
      else
        inp ⟨1 + 2 ^ q + p * 2 ^ (ℓ + 1) + (j.val - (1 + (2 ^ ℓ + 2 ^ ℓ))), by
          have := j.isLt; omega⟩
    have hcell_idx : ∀ pos : Fin (2 ^ ℓ + 2 ^ ℓ),
        (downStep q ℓ h).eval interpretation inp
          ⟨p * (2 ^ ℓ + 2 ^ ℓ) + pos.val, by
            have := pos.isLt
            have : p * (2 ^ ℓ + 2 ^ ℓ) = p * 2 ^ (ℓ + 1) := by rw [h2]
            omega⟩ =
        (downStepCell ℓ).eval interpretation cellInp pos := by
      intro pos
      have hpos_lt : p * (2 ^ ℓ + 2 ^ ℓ) + pos.val < 2 ^ q := by
        have := pos.isLt
        have : p * (2 ^ ℓ + 2 ^ ℓ) = p * 2 ^ (ℓ + 1) := by rw [h2]
        omega
      have hc : Fin.cast (pow_split_sum h).symm ⟨p * (2 ^ ℓ + 2 ^ ℓ) + pos.val, hpos_lt⟩ =
          finProdFinEquiv (⟨p, hp⟩, pos) := by
        apply Fin.ext; simp only [Fin.val_cast, finProdFinEquiv, Equiv.coe_fn_mk]; ring
      simp only [downStep, Circuit.eval_comp, Circuit.eval_wiring, Function.comp_apply, hc,
        Circuit.eval_replicate_apply]
      congr 1; funext j
      simp only [BitString.block_apply, Function.comp_apply, Equiv.symm_apply_apply, cellInp]
      split_ifs <;> rfl
    have hspec := he cellInp (blockWeight x ℓ (2 * p)) (blockWeight x ℓ (2 * p + 1))
      (by
        simp only [cellInp, Fin.val_zero, ↓reduceDIte]
        have h0 : (⟨0, by omega⟩ : Fin (1 + 2 ^ q + 2 ^ q)) =
            Fin.castAdd (2 ^ q) (Fin.castAdd (2 ^ q) 0) := Fin.ext rfl
        rw [h0]; simp only [inp, Fin.append_left])
      (blockWeight_le x ℓ _) (blockWeight_le x ℓ _)
      (fun i => by
        simp only [cellInp, Nat.add_eq_zero_iff, one_ne_zero, false_and, ↓reduceDIte,
          show 1 + i.val < 1 + (2 ^ ℓ + 2 ^ ℓ) by omega, Nat.add_sub_cancel_left]
        have hlt1 : (2 * p) * 2 ^ ℓ + i.val < 2 ^ q := by
          have : (2 * p) * 2 ^ ℓ = p * 2 ^ (ℓ + 1) := by rw [pow_succ]; ring
          omega
        have hi : (⟨1 + p * 2 ^ (ℓ + 1) + i.val, by omega⟩ : Fin (1 + 2 ^ q + 2 ^ q)) =
            Fin.castAdd (2 ^ q) (Fin.natAdd 1 ⟨(2 * p) * 2 ^ ℓ + i.val, hlt1⟩) := by
          apply Fin.ext; simp only [Fin.val_castAdd, Fin.val_natAdd, h2]; ring
        rw [hi]; dsimp only [inp]; rw [Fin.append_left, Fin.append_right]
        exact hlvl (2 * p) i hlt1)
      (fun i => by
        simp only [cellInp, show ¬(1 + 2 ^ ℓ + i.val = 0) by omega, ↓reduceDIte,
          show 1 + 2 ^ ℓ + i.val < 1 + (2 ^ ℓ + 2 ^ ℓ) by omega]
        have hlt2 : (2 * p + 1) * 2 ^ ℓ + i.val < 2 ^ q := by
          have : (2 * p + 1) * 2 ^ ℓ + 2 ^ ℓ = p * 2 ^ (ℓ + 1) + 2 ^ (ℓ + 1) := by
            rw [pow_succ]; ring
          omega
        have hi : (⟨1 + p * 2 ^ (ℓ + 1) + (1 + 2 ^ ℓ + i.val - 1), by omega⟩ :
            Fin (1 + 2 ^ q + 2 ^ q)) =
            Fin.castAdd (2 ^ q) (Fin.natAdd 1 ⟨(2 * p + 1) * 2 ^ ℓ + i.val, hlt2⟩) := by
          apply Fin.ext; simp only [Fin.val_castAdd, Fin.val_natAdd, h2]; ring_nf; omega
        rw [hi]; dsimp only [inp]; rw [Fin.append_left, Fin.append_right]
        exact hlvl (2 * p + 1) i hlt2)
      (fun i => by
        simp only [cellInp, show ¬(1 + (2 ^ ℓ + 2 ^ ℓ) + i.val = 0) by omega, ↓reduceDIte,
          show ¬(1 + (2 ^ ℓ + 2 ^ ℓ) + i.val < 1 + (2 ^ ℓ + 2 ^ ℓ)) by omega,
          Nat.add_sub_cancel_left]
        have hlt3 : p * 2 ^ (ℓ + 1) + i.val < 2 ^ q := by omega
        have hi : (⟨1 + 2 ^ q + p * 2 ^ (ℓ + 1) + i.val, by omega⟩ : Fin (1 + 2 ^ q + 2 ^ q)) =
            Fin.natAdd (1 + 2 ^ q) ⟨p * 2 ^ (ℓ + 1) + i.val, hlt3⟩ := by
          apply Fin.ext; simp only [Fin.val_natAdd]; omega
        rw [hi]; dsimp only [inp]; rw [Fin.append_right]
        rw [hz p i hlt3, blockWeight_succ h x p hp])
    rcases Nat.mod_two_eq_zero_or_one b with hpar | hpar
    · have hb_eq : b = 2 * p := by omega
      have hfin : (⟨b * 2 ^ ℓ + k.val, hbk⟩ : Fin (2 ^ q)) =
          ⟨p * (2 ^ ℓ + 2 ^ ℓ) + (Fin.castAdd (2 ^ ℓ) k).val, by
            simp only [Fin.val_castAdd]; rw [hb_eq] at hbk; linarith⟩ := by
        apply Fin.ext; simp only [hb_eq, Fin.val_castAdd]; ring
      rw [hfin, hcell_idx (Fin.castAdd (2 ^ ℓ) k), hb_eq]
      exact hspec.1 k
    · have hb_eq : b = 2 * p + 1 := by omega
      have hfin : (⟨b * 2 ^ ℓ + k.val, hbk⟩ : Fin (2 ^ q)) =
          ⟨p * (2 ^ ℓ + 2 ^ ℓ) + (Fin.natAdd (2 ^ ℓ) k).val, by
            simp only [Fin.val_natAdd]; rw [hb_eq] at hbk; linarith⟩ := by
        apply Fin.ext; simp only [hb_eq, Fin.val_natAdd]; ring
      rw [hfin, hcell_idx (Fin.natAdd (2 ^ ℓ) k), hb_eq]
      exact hspec.2 k

/-- Top-down single-slice inversion reading `(zero, levels_{0..m-1}, z_m)` and outputting `z_0`. -/
private def topDownInvert (q : ℕ) : (m : ℕ) → m ≤ q →
    Circuit signature (1 + m * 2 ^ q + 2 ^ q) (2 ^ q)
  | 0, _ => Circuit.wiring signature fun i => Fin.natAdd (1 + 0 * 2 ^ q) i
  | m + 1, hm =>
      let keep : Circuit signature (1 + (m + 1) * 2 ^ q + 2 ^ q) (1 + m * 2 ^ q) :=
        Circuit.wiring signature fun i : Fin (1 + m * 2 ^ q) =>
          ⟨i.val, lt_of_lt_of_le i.isLt (by
            rw [Nat.succ_mul]
            exact (Nat.add_le_add_left (Nat.le_add_right _ _) 1).trans (Nat.le_add_right _ _))⟩
      let feedStep : Circuit signature (1 + (m + 1) * 2 ^ q + 2 ^ q) (1 + 2 ^ q + 2 ^ q) :=
        Circuit.wiring signature (Fin.addCases
          (Fin.addCases
            (fun _ => ⟨0, by positivity⟩)
            (fun i => ⟨1 + m * 2 ^ q + i.val, by have := i.isLt; rw [Nat.succ_mul]; omega⟩))
          (fun i => ⟨1 + (m + 1) * 2 ^ q + i.val, by have := i.isLt; omega⟩))
      (topDownInvert q m (by omega)).comp
        (keep.append ((downStep q m (by omega)).comp feedStep))

private theorem topDownInvert_spec (q m : ℕ) (hm : m ≤ q) :
    (topDownInvert q m hm).size =
      ∑ ℓ ∈ Finset.range m, (4 * (ℓ + 1) * 2 ^ q + 2 * 2 ^ (q - ℓ)) ∧
    (topDownInvert q m hm).program.cost binaryCost =
      ∑ ℓ ∈ Finset.range m, (4 * (ℓ + 1) * 2 ^ q + 2 * 2 ^ (q - ℓ)) ∧
    (topDownInvert q m hm).program.cost notCost = 0 ∧
    (topDownInvert q m hm).depth ≤ ∑ ℓ ∈ Finset.range m, (ℓ + 2) ∧
    ∀ (x : BitString (2 ^ q)) (inp : BitString (1 + m * 2 ^ q + 2 ^ q)),
      inp ⟨0, by positivity⟩ = false →
      (∀ (ℓ : ℕ) (hℓ : ℓ < m),
        LevelSorted x (fun i : Fin (2 ^ q) => inp ⟨1 + ℓ * 2 ^ q + i.val, by
          have := Nat.mul_le_mul_right (2 ^ q) hℓ
          rw [Nat.succ_mul] at this; omega⟩) ℓ) →
      CompSorted x (fun i : Fin (2 ^ q) => inp ⟨1 + m * 2 ^ q + i.val, by omega⟩) m →
      CompSorted x ((topDownInvert q m hm).eval interpretation inp) 0 := by
  induction m with
  | zero =>
    refine ⟨by simp [topDownInvert], by simp [topDownInvert], by simp [topDownInvert],
      by simp [topDownInvert], fun x inp _ _ hz => hz⟩
  | succ m ih =>
    obtain ⟨hs, hb, hn, hd, he⟩ := ih (by omega)
    obtain ⟨hsS, hbS, hnS, hdS, heS⟩ := downStep_spec (q := q) (ℓ := m) (by omega)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [topDownInvert, Circuit.size_comp, Circuit.size_append, Circuit.size_wiring,
        hs, hsS, Finset.sum_range_succ, Nat.zero_add]
      omega
    · simp only [topDownInvert, Circuit.cost_program_comp, Circuit.cost_program_append,
        Circuit.cost_program_wiring, hb, hbS, Finset.sum_range_succ, Nat.zero_add]
      omega
    · simp only [topDownInvert, Circuit.cost_program_comp, Circuit.cost_program_append,
        Circuit.cost_program_wiring, hn, hnS, Nat.zero_add]
    · unfold topDownInvert
      rw [Finset.sum_range_succ]
      refine (Circuit.depth_comp_le _ _).trans (Nat.add_le_add hd ?_)
      exact (Circuit.depth_append_le _ _).trans
        (max_le (by simp only [Circuit.depth_wiring, Nat.zero_le])
          ((depth_comp_wiring_le _ _).trans hdS))
    · intro x inp hz hlvls hzm
      simp only [topDownInvert, Circuit.eval_comp]
      apply he x
      · simp only [Circuit.eval_append]
        have : (⟨0, by positivity⟩ : Fin (1 + m * 2 ^ q + 2 ^ q)) =
            Fin.castAdd (2 ^ q) ⟨0, by positivity⟩ := Fin.ext rfl
        rw [this, Fin.append_left]; exact hz
      · intro ℓ hℓ b k hbk
        have hlt : 1 + ℓ * 2 ^ q + (b * 2 ^ ℓ + k.val) < 1 + m * 2 ^ q := by
          have := Nat.mul_le_mul_right (2 ^ q) hℓ; rw [Nat.succ_mul] at this; omega
        have : (⟨1 + ℓ * 2 ^ q + (b * 2 ^ ℓ + k.val), _⟩ : Fin (1 + m * 2 ^ q + 2 ^ q)) =
            Fin.castAdd (2 ^ q) ⟨1 + ℓ * 2 ^ q + (b * 2 ^ ℓ + k.val), hlt⟩ := Fin.ext rfl
        simp only [Circuit.eval_append, this, Fin.append_left, Circuit.eval_wiring,
          Function.comp_apply]
        exact hlvls ℓ (by omega) b k hbk
      · have hfeed : inp ∘ Fin.addCases
            (Fin.addCases (fun _ : Fin 1 => (⟨0, by positivity⟩ : Fin _))
              (fun i : Fin (2 ^ q) => ⟨1 + m * 2 ^ q + i.val, by rw [Nat.succ_mul]; omega⟩))
            (fun i : Fin (2 ^ q) => ⟨1 + (m + 1) * 2 ^ q + i.val, by omega⟩) =
            Fin.append (Fin.append (fun _ => false)
              (fun i : Fin (2 ^ q) => inp ⟨1 + m * 2 ^ q + i.val, by rw [Nat.succ_mul]; omega⟩))
              (fun i : Fin (2 ^ q) => inp ⟨1 + (m + 1) * 2 ^ q + i.val, by omega⟩) := by
          funext i
          cases i using Fin.addCases with
          | left i =>
            cases i using Fin.addCases with
            | left _ =>
              simp only [Function.comp_apply, Fin.addCases_left, Fin.append_left]
              exact hz
            | right _ =>
              simp only [Function.comp_apply, Fin.addCases_left, Fin.addCases_right,
                Fin.append_left, Fin.append_right]
          | right _ =>
            simp only [Function.comp_apply, Fin.addCases_right, Fin.append_right]
        intro b k hbk
        have : (⟨1 + m * 2 ^ q + (b * 2 ^ m + k.val), _⟩ : Fin (1 + m * 2 ^ q + 2 ^ q)) =
            Fin.natAdd (1 + m * 2 ^ q) ⟨b * 2 ^ m + k.val, hbk⟩ := Fin.ext rfl
        simp only [Circuit.eval_append, this, Fin.append_right, Circuit.eval_comp,
          Circuit.eval_wiring, hfeed]
        exact heS x _ _ (hlvls m (Nat.lt_succ_self m)) hzm b k hbk

/-! ### Arithmetic bounds for the Batcher stage -/

private theorem two_mul_sum_range (q : ℕ) :
    2 * ∑ ℓ ∈ Finset.range q, ℓ = q * (q - 1) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.sum_range_succ, Nat.mul_add, ih]
    cases q <;> simp; ring

private theorem two_mul_sum_range_succ (q : ℕ) :
    2 * ∑ ℓ ∈ Finset.range q, (ℓ + 1) = q * (q + 1) := by
  induction q with
  | zero => simp
  | succ q ih => rw [Finset.sum_range_succ, Nat.mul_add, ih]; ring

private theorem sum_pow_sub_le (q : ℕ) :
    ∑ ℓ ∈ Finset.range q, 2 ^ (q - ℓ) ≤ 2 * 2 ^ q := by
  suffices h : ∑ ℓ ∈ Finset.range q, 2 ^ (q - ℓ) + 2 = 2 * 2 ^ q by omega
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.sum_range_succ]
    have hs : ∑ ℓ ∈ Finset.range q, 2 ^ (q + 1 - ℓ) =
        2 * ∑ ℓ ∈ Finset.range q, 2 ^ (q - ℓ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ hℓ => ?_
      rw [Finset.mem_range] at hℓ
      rw [show q + 1 - ℓ = (q - ℓ) + 1 by omega, pow_succ, Nat.mul_comm]
    rw [hs, show q + 1 - q = 1 by omega, pow_one, pow_succ]
    omega

private theorem batcher_size_sum_le (q : ℕ) :
    (∑ ℓ ∈ Finset.range q, (ℓ * 2 ^ q + 2 ^ (q - ℓ))) +
      (∑ ℓ ∈ Finset.range q, (4 * (ℓ + 1) * 2 ^ q + 2 * 2 ^ (q - ℓ))) ≤
    (5 * 2 ^ q * q ^ 2 + 3 * 2 ^ q * q) / 2 + 6 * 2 ^ q := by
  simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  have h1 := two_mul_sum_range q
  have h2 := two_mul_sum_range_succ q
  have h3 := sum_pow_sub_le q
  have hlin : 2 * ((∑ ℓ ∈ Finset.range q, ℓ) * 2 ^ q +
      4 * (∑ ℓ ∈ Finset.range q, (ℓ + 1)) * 2 ^ q) ≤
      5 * 2 ^ q * q ^ 2 + 3 * 2 ^ q * q := by
    have ha : 2 * ((∑ ℓ ∈ Finset.range q, ℓ) * 2 ^ q) = q * (q - 1) * 2 ^ q := by
      calc _ = (2 * ∑ ℓ ∈ Finset.range q, ℓ) * 2 ^ q := by ring
        _ = q * (q - 1) * 2 ^ q := by rw [h1]
    have hb : 2 * (4 * (∑ ℓ ∈ Finset.range q, (ℓ + 1)) * 2 ^ q) = 4 * (q * (q + 1)) * 2 ^ q := by
      calc _ = 4 * (2 * ∑ ℓ ∈ Finset.range q, (ℓ + 1)) * 2 ^ q := by ring
        _ = 4 * (q * (q + 1)) * 2 ^ q := by rw [h2]
    rw [Nat.mul_add, ha, hb]
    cases q with
    | zero => simp
    | succ q =>
      simp only [Nat.add_sub_cancel]
      exact le_of_eq (by ring)
  omega

private theorem batcher_depth_sum_le (q : ℕ) :
    (∑ ℓ ∈ Finset.range q, (ℓ + 1)) + (∑ ℓ ∈ Finset.range q, (ℓ + 2)) = q ^ 2 + 2 * q := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    linarith

/-! ### Stage 2 & 3: exact `⌈log₂ w⌉`-`NOT` binary weight inverter -/

private def isSubmask (a b : ℕ) : Prop := a &&& b = a

private instance (a b : ℕ) : Decidable (isSubmask a b) :=
  inferInstanceAs (Decidable (a &&& b = a))

private theorem isSubmask_iff {a b : ℕ} :
    isSubmask a b ↔ ∀ i : ℕ, a.testBit i = true → b.testBit i = true := by
  unfold isSubmask
  constructor
  · intro h i hi
    have := congrArg (fun x => x.testBit i) h
    rw [Nat.testBit_and, hi, Bool.true_and] at this
    exact this
  · intro h
    refine Nat.eq_of_testBit_eq fun i => ?_
    rw [Nat.testBit_and]
    cases ha : a.testBit i with
    | false => rfl
    | true => simp [h i ha]

private theorem isSubmask_refl (a : ℕ) : isSubmask a a :=
  Nat.and_self a

private theorem isSubmask_le {a b : ℕ} (h : isSubmask a b) : a ≤ b :=
  h ▸ Nat.and_le_right

private theorem isSubmask_zero_iff (a : ℕ) : isSubmask a 0 ↔ a = 0 := by
  simp [isSubmask, eq_comm]

private theorem isSubmask_step_even (u j m : ℕ) :
    isSubmask (u / 2 ^ j) (2 * m) ↔ isSubmask (u / 2 ^ (j + 1)) m ∧ u.testBit j = false := by
  rw [isSubmask_iff, isSubmask_iff]
  have hd : (u / 2 ^ j) / 2 = u / 2 ^ (j + 1) := by
    rw [Nat.div_div_eq_div_mul, ← pow_succ]
  constructor
  · intro h
    refine ⟨fun i hi => ?_, ?_⟩
    · have := h (i + 1) (by rw [Nat.testBit_succ, hd]; exact hi)
      rw [Nat.testBit_succ, Nat.mul_div_cancel_left _ (by decide)] at this
      exact this
    · cases hj : u.testBit j with
      | false => rfl
      | true =>
        have h0 : (u / 2 ^ j).testBit 0 = true := by
          rw [Nat.testBit_div_two_pow, Nat.zero_add]; exact hj
        have := h 0 h0
        simp [Nat.testBit_zero] at this
  · rintro ⟨hsub, hj⟩ i hi
    cases i with
    | zero =>
      rw [Nat.testBit_div_two_pow, Nat.zero_add] at hi
      rw [hj] at hi; cases hi
    | succ i =>
      rw [Nat.testBit_succ, Nat.mul_div_cancel_left _ (by decide)]
      exact hsub i (by rwa [Nat.testBit_succ, hd] at hi)

private theorem isSubmask_step_odd (u j m : ℕ) :
    isSubmask (u / 2 ^ j) (2 * m + 1) ↔ isSubmask (u / 2 ^ (j + 1)) m := by
  rw [isSubmask_iff, isSubmask_iff]
  have hd : (u / 2 ^ j) / 2 = u / 2 ^ (j + 1) := by
    rw [Nat.div_div_eq_div_mul, ← pow_succ]
  constructor
  · intro h i hi
    have := h (i + 1) (by rw [Nat.testBit_succ, hd]; exact hi)
    rwa [Nat.testBit_succ, show (2 * m + 1) / 2 = m by omega] at this
  · intro h i hi
    cases i with
    | zero => simp [Nat.testBit_zero]
    | succ i =>
      rw [Nat.testBit_succ, show (2 * m + 1) / 2 = m by omega]
      exact h i (by rwa [Nat.testBit_succ, hd] at hi)

private def aLen (w r : ℕ) : ℕ := (w - 1) / 2 ^ r + 1

private def tLen (w j : ℕ) : ℕ := ((w - 1) + 2 ^ j) / 2 ^ (j + 1)

private theorem tLen_pos {w j : ℕ} (hj : j < Nat.clog 2 w) : 1 ≤ tLen w j := by
  have hlt : 2 ^ j < w := Nat.pow_lt_of_lt_clog hj
  unfold tLen
  rw [pow_succ, Nat.mul_two]
  exact Nat.div_pos (by omega) (by positivity)

private theorem lt_tLen_iff {w j m : ℕ} :
    m < tLen w j ↔ m * 2 ^ (j + 1) + 2 ^ j ≤ w - 1 := by
  unfold tLen
  have hp : 0 < 2 ^ (j + 1) := by positivity
  rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hp]
  have : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ, Nat.mul_comm]
  constructor <;> intro h <;> nlinarith

private theorem tLen_le_aLen (w j : ℕ) : tLen w j ≤ aLen w (j + 1) := by
  unfold tLen aLen
  have h : (w - 1) + 2 ^ j < (w - 1) + 2 ^ (j + 1) := by
    have : 0 < 2 ^ j := by positivity
    rw [pow_succ, Nat.mul_two]; omega
  calc ((w - 1) + 2 ^ j) / 2 ^ (j + 1)
      ≤ ((w - 1) + 2 ^ (j + 1)) / 2 ^ (j + 1) := Nat.div_le_div_right h.le
    _ = (w - 1) / 2 ^ (j + 1) + 1 := Nat.add_div_right _ (by positivity)

private theorem sum_tLen (k m : ℕ) (hm : m < 2 ^ k) :
    ∑ j ∈ Finset.range k, (m + 2 ^ j) / 2 ^ (j + 1) = m := by
  induction k generalizing m with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at hm
    simp only [hm, Finset.range_zero, Finset.sum_empty]
  | succ k ih =>
    rw [Finset.sum_range_succ']
    have hshift : ∑ j ∈ Finset.range k, (m + 2 ^ (j + 1)) / 2 ^ (j + 1 + 1) =
        ∑ j ∈ Finset.range k, (m / 2 + 2 ^ j) / 2 ^ (j + 1) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show 2 ^ (j + 1 + 1) = 2 ^ (j + 1) * 2 by rw [pow_succ],
        ← Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul,
        Nat.mul_comm (2 ^ (j + 1)) 2, ← Nat.div_div_eq_div_mul]
      congr 1
      rw [pow_succ, Nat.mul_comm (2 ^ j) 2]
      omega
    rw [hshift, ih (m / 2) (by rw [pow_succ] at hm; omega), pow_zero, pow_one]
    omega

private theorem sum_div_two_pow_le (k m : ℕ) :
    ∑ j ∈ Finset.range k, m / 2 ^ (j + 1) ≤ m := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ']
    have hshift : ∑ j ∈ Finset.range k, m / 2 ^ (j + 1 + 1) =
        ∑ j ∈ Finset.range k, (m / 2) / 2 ^ (j + 1) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_succ, Nat.mul_comm _ 2, ← Nat.div_div_eq_div_mul]
    rw [hshift, pow_one]
    have := ih (m / 2)
    omega

private def stage2Round (w j : ℕ) (hj : j < Nat.clog 2 w) :
    Circuit signature ((w - 1) + aLen w (j + 1)) (aLen w j) :=
  let t := tLen w j
  have ht : 1 ≤ t := tLen_pos hj
  have hta : t ≤ aLen w (j + 1) := tLen_le_aLen w j
  let terms : Circuit signature ((w - 1) + aLen w (j + 1)) t :=
    Circuit.pi fun m : Fin t =>
      andGate.comp (Circuit.wiring signature
        ![⟨(w - 1) + m.val, by omega⟩,
          ⟨m.val * 2 ^ (j + 1) + 2 ^ j - 1, by
            have h1 := lt_tLen_iff.1 m.isLt
            have : 1 ≤ 2 ^ j := Nat.one_le_pow _ _ (by decide)
            omega⟩])
  let bj : Circuit signature ((w - 1) + aLen w (j + 1)) 1 :=
    ((orTree (t - 1)).comp (Circuit.wiring signature (Fin.cast (by omega)))).comp terms
  let vj : Circuit signature ((w - 1) + aLen w (j + 1)) 1 := notGate.comp bj
  let withV : Circuit signature ((w - 1) + aLen w (j + 1)) (aLen w (j + 1) + 1) :=
    (Circuit.wiring signature fun i : Fin (aLen w (j + 1)) =>
      ⟨(w - 1) + i.val, by omega⟩).append vj
  let update : Circuit signature (aLen w (j + 1) + 1) (aLen w j) :=
    Circuit.pi fun i : Fin (aLen w j) =>
      have hi : i.val / 2 < aLen w (j + 1) := by
        have hlt := i.isLt
        dsimp [aLen] at hlt ⊢
        rw [show (w - 1) / 2 ^ (j + 1) = ((w - 1) / 2 ^ j) / 2 by
          rw [pow_succ, ← Nat.div_div_eq_div_mul]]
        omega
      if i.val % 2 = 0 then
        andGate.comp (Circuit.wiring signature ![⟨i.val / 2, by omega⟩, ⟨aLen w (j + 1), by omega⟩])
      else
        Circuit.wiring signature fun _ => ⟨i.val / 2, by omega⟩
  update.comp withV

private theorem card_even_lt (m : ℕ) :
    #{i : Fin m | i.val % 2 = 0} = (m + 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.card_filter, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [← Finset.card_filter, ih]
    by_cases h : m % 2 = 0 <;> simp [h] <;> omega

private theorem stage2Round_spec {w j : ℕ} (hj : j < Nat.clog 2 w) :
    let k := Nat.clog 2 w
    (stage2Round w j hj).program.cost notCost = 1 ∧
    (stage2Round w j hj).program.cost binaryCost =
      2 * tLen w j + (w - 1) / 2 ^ (j + 1) ∧
    (stage2Round w j hj).size =
      2 * tLen w j + (w - 1) / 2 ^ (j + 1) + 1 ∧
    (stage2Round w j hj).depth ≤ k - j + 2 ∧
    ∀ (g : BitString (w - 1)) (a : BitString (aLen w (j + 1))) (u : ℕ),
      u < w →
      (∀ ℓ : Fin (w - 1), g ℓ = decide (ℓ.val + 1 ≤ u)) →
      (∀ m : Fin (aLen w (j + 1)), a m = decide (isSubmask (u / 2 ^ (j + 1)) m.val)) →
      ∀ i : Fin (aLen w j),
        (stage2Round w j hj).eval interpretation (Fin.append g a) i =
          decide (isSubmask (u / 2 ^ j) i.val) := by
  have ht : 1 ≤ tLen w j := tLen_pos hj
  obtain ⟨hsO, hbO, hnO, hdO, heO⟩ := orTree_spec (tLen w j - 1)
  have hupd_count : (aLen w j + 1) / 2 = aLen w (j + 1) := by
    dsimp [aLen]
    rw [show (w - 1) / 2 ^ (j + 1) = ((w - 1) / 2 ^ j) / 2 by
      rw [pow_succ, ← Nat.div_div_eq_div_mul]]
    omega
  have hsum_even :
      (∑ i : Fin (aLen w j), if i.val % 2 = 0 then 1 else 0) = aLen w (j + 1) := by
    rw [← Finset.card_filter, card_even_lt, hupd_count]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold stage2Round
    erw [Circuit.cost_program_comp, Circuit.cost_program_pi, Circuit.cost_program_append,
      Circuit.cost_program_wiring, Circuit.cost_program_comp, cost_notGate, notCost_not,
      Circuit.cost_program_comp, Circuit.cost_program_comp, Circuit.cost_program_wiring,
      Circuit.cost_program_pi]
    rw [hnO,
      Finset.sum_eq_zero fun _ _ => by
        erw [Circuit.cost_program_comp, Circuit.cost_program_wiring]; rfl,
      Finset.sum_eq_zero fun i _ => by
        rw [cost_ite]; split_ifs
        · erw [Circuit.cost_program_comp, Circuit.cost_program_wiring]; rfl
        · exact Circuit.cost_program_wiring _ _]
    simp only [Nat.zero_add, Nat.add_zero]
  · unfold stage2Round
    erw [Circuit.cost_program_comp, Circuit.cost_program_pi, Circuit.cost_program_append,
      Circuit.cost_program_wiring, Circuit.cost_program_comp, cost_notGate, binaryCost_not,
      Circuit.cost_program_comp, Circuit.cost_program_comp, Circuit.cost_program_wiring,
      Circuit.cost_program_pi]
    rw [hbO]
    have ht_sum : (∑ m : Fin (tLen w j),
        (andGate.comp (Circuit.wiring signature
          ![(⟨w - 1 + m.val, by
              have := tLen_le_aLen w j; have := m.isLt; omega⟩ : Fin (w - 1 + aLen w (j + 1))),
            ⟨m.val * 2 ^ (j + 1) + 2 ^ j - 1, by
              have := lt_tLen_iff.1 m.isLt
              have : 1 ≤ 2 ^ j := Nat.one_le_pow _ _ (by decide)
              omega⟩])).program.cost binaryCost) = tLen w j := by
      trans ∑ _m : Fin (tLen w j), 1
      · refine Finset.sum_congr rfl fun _ _ => ?_
        erw [Circuit.cost_program_comp, Circuit.cost_program_wiring, cost_andGate, binaryCost_and]
      · simp
    have hi_lt (i : Fin (aLen w j)) : i.val / 2 < aLen w (j + 1) + 1 := by
      have hlt := i.isLt; dsimp only [aLen] at hlt ⊢
      rw [show (w - 1) / 2 ^ (j + 1) = ((w - 1) / 2 ^ j) / 2 by
        rw [pow_succ, ← Nat.div_div_eq_div_mul]]
      omega
    have hu_sum : ∀ i : Fin (aLen w j),
        (if i.val % 2 = 0 then
          andGate.comp (Circuit.wiring signature
            ![(⟨i.val / 2, hi_lt i⟩ : Fin (aLen w (j + 1) + 1)),
              ⟨aLen w (j + 1), by omega⟩])
        else Circuit.wiring signature fun _ : Fin 1 =>
          (⟨i.val / 2, hi_lt i⟩ : Fin (aLen w (j + 1) + 1))).program.cost binaryCost =
        if i.val % 2 = 0 then 1 else 0 := fun i => by
      rw [cost_ite]; split_ifs
      · erw [Circuit.cost_program_comp, Circuit.cost_program_wiring, cost_andGate, binaryCost_and]
      · exact Circuit.cost_program_wiring _ _
    rw [ht_sum, Finset.sum_congr rfl fun i _ => hu_sum i, hsum_even]
    dsimp only [aLen]; omega
  · simp only [stage2Round, Circuit.size_comp, Circuit.size_append, Circuit.size_pi,
      Circuit.size_wiring, hsO, Nat.zero_add]
    have hns : notGate.size = 1 := rfl
    have has : andGate.size = 1 := rfl
    have hi_lt (i : Fin (aLen w j)) : i.val / 2 < aLen w (j + 1) + 1 := by
      have hlt := i.isLt; dsimp only [aLen] at hlt ⊢
      rw [show (w - 1) / 2 ^ (j + 1) = ((w - 1) / 2 ^ j) / 2 by
        rw [pow_succ, ← Nat.div_div_eq_div_mul]]
      omega
    have hu_sz : (∑ i : Fin (aLen w j),
        (if i.val % 2 = 0 then
          andGate.comp (Circuit.wiring signature
            ![(⟨i.val / 2, hi_lt i⟩ : Fin (aLen w (j + 1) + 1)),
              ⟨aLen w (j + 1), by omega⟩])
        else Circuit.wiring signature fun _ : Fin 1 =>
          (⟨i.val / 2, hi_lt i⟩ : Fin (aLen w (j + 1) + 1))).size) = aLen w (j + 1) := by
      refine (Finset.sum_congr rfl fun i _ => ?_).trans hsum_even
      rw [size_ite]; split_ifs
      · simp only [Circuit.size_comp, Circuit.size_wiring, Nat.zero_add, has]
      · exact Circuit.size_wiring _
    rw [hns, has, hu_sz]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, aLen]
    omega
  · unfold stage2Round
    have htc : Nat.clog 2 (tLen w j) ≤ Nat.clog 2 w - j - 1 := by
      refine (Nat.clog_le_iff_le_pow (by decide)).2 ?_
      have hpow : w ≤ 2 ^ Nat.clog 2 w := Nat.le_pow_clog (by decide) w
      have hsplit : 2 ^ (j + 1) * 2 ^ (Nat.clog 2 w - j - 1) = 2 ^ Nat.clog 2 w := by
        rw [← pow_add]; congr 1; omega
      unfold tLen
      rw [Nat.div_le_iff_le_mul_add_pred (by positivity), hsplit]
      have : 2 ^ j < 2 ^ (j + 1) := by
        have : 0 < 2 ^ j := by positivity
        rw [pow_succ, Nat.mul_two]; omega
      omega
    refine (Circuit.depth_comp_le _ _).trans ?_
    refine (Nat.add_le_add
      (Circuit.depth_pi_le _ fun i => by
        dsimp only; split_ifs
        · exact (depth_comp_wiring_le _ _).trans (by rw [depth_andGate])
        · simp only [Circuit.depth_wiring, Nat.zero_le])
      ((Circuit.depth_append_le _ _).trans (max_le
        (by simp only [Circuit.depth_wiring, Nat.zero_le])
        ((Circuit.depth_comp_le _ _).trans (Nat.add_le_add
          (le_of_eq depth_notGate)
          ((Circuit.depth_comp_le _ _).trans (Nat.add_le_add
            ((depth_comp_wiring_le _ _).trans (by simpa only [Nat.sub_add_cancel ht] using hdO))
            (Circuit.depth_pi_le _ fun _ =>
              (depth_comp_wiring_le _ _).trans (by rw [depth_andGate]))))))))).trans ?_
    omega
  · intro g a u hu hg ha i
    have hbj :
        (((orTree (tLen w j - 1)).comp (Circuit.wiring signature (Fin.cast (by omega)))).comp
          (Circuit.pi fun m : Fin (tLen w j) =>
            andGate.comp (Circuit.wiring signature
              ![⟨w - 1 + m.val, by have := tLen_le_aLen w j; omega⟩,
                ⟨m.val * 2 ^ (j + 1) + 2 ^ j - 1, by
                  have := lt_tLen_iff.1 m.isLt
                  have : 1 ≤ 2 ^ j := Nat.one_le_pow _ _ (by decide)
                  omega⟩]))).eval interpretation (Fin.append g a) 0 = u.testBit j := by
      simp only [Circuit.eval_comp, Circuit.eval_wiring, heO]
      apply Bool.eq_iff_iff.2
      simp only [decide_eq_true_eq]
      constructor
      · rintro ⟨idx, hidx⟩
        set m : Fin (tLen w j) := Fin.cast (by omega) idx
        simp only [Function.comp_apply, Circuit.eval_pi, Circuit.eval_comp, eval_andGate,
          Circuit.eval_wiring, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Bool.and_eq_true] at hidx
        have hta := tLen_le_aLen w j
        have ha_m : Fin.append g a ⟨w - 1 + m.val, by omega⟩ = a ⟨m.val, by omega⟩ :=
          Fin.append_right g a ⟨m.val, by omega⟩
        have hm_lt : m.val * 2 ^ (j + 1) + 2 ^ j - 1 < w - 1 := by
          have := lt_tLen_iff.1 m.isLt
          have : 1 ≤ 2 ^ j := Nat.one_le_pow _ _ (by decide)
          omega
        have hg_m : Fin.append g a ⟨m.val * 2 ^ (j + 1) + 2 ^ j - 1, by omega⟩ =
            g ⟨m.val * 2 ^ (j + 1) + 2 ^ j - 1, hm_lt⟩ :=
          Fin.append_left g a ⟨m.val * 2 ^ (j + 1) + 2 ^ j - 1, hm_lt⟩
        change Fin.append g a ⟨w - 1 + m.val, _⟩ = true ∧
          Fin.append g a ⟨m.val * 2 ^ (j + 1) + 2 ^ j - 1, _⟩ = true at hidx
        rw [ha_m, hg_m, ha, hg, decide_eq_true_eq, decide_eq_true_eq] at hidx
        have hle := isSubmask_le hidx.1
        have h1 : 1 ≤ 2 ^ j := Nat.one_le_pow _ _ (by decide)
        have hmul : (u / 2 ^ (j + 1)) * 2 ^ (j + 1) ≤ m.val * 2 ^ (j + 1) :=
          Nat.mul_le_mul_right _ hle
        have hrem : u = (u / 2 ^ (j + 1)) * 2 ^ (j + 1) + u % 2 ^ (j + 1) :=
          (Nat.div_add_mod' u (2 ^ (j + 1))).symm
        have hidx2 : m.val * 2 ^ (j + 1) + 2 ^ j - 1 + 1 ≤ u := hidx.2
        have hge : 2 ^ j ≤ u % 2 ^ (j + 1) := by omega
        have hlt : u % 2 ^ (j + 1) < 2 ^ (j + 1) := Nat.mod_lt u (by positivity)
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two, bne_iff_ne, ne_eq]
        have hstep : u / 2 ^ j = 2 * (u / 2 ^ (j + 1)) + 1 := by
          have hp : 2 ^ (j + 1) = 2 ^ j * 2 := pow_succ 2 j
          refine Nat.div_eq_of_lt_le ?_ ?_
          · nlinarith
          · nlinarith
        omega
      · intro hbit
        set mv := u / 2 ^ (j + 1)
        have h1 : 1 ≤ 2 ^ j := Nat.one_le_pow _ _ (by decide)
        have hmod : (u / 2 ^ j) % 2 = 1 := by
          simpa only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two,
            bne_iff_ne, ne_eq, Nat.mod_two_ne_zero] using hbit
        have hge : mv * 2 ^ (j + 1) + 2 ^ j ≤ u := by
          have hd : u / 2 ^ j = 2 * mv + 1 := by
            have : (u / 2 ^ j) / 2 = mv := by
              dsimp [mv]; rw [Nat.div_div_eq_div_mul, ← pow_succ]
            omega
          have hdm := Nat.div_mul_le_self u (2 ^ j)
          rw [hd] at hdm
          rw [pow_succ]
          nlinarith
        have hmlt : mv < tLen w j := lt_tLen_iff.2 (by omega)
        refine ⟨⟨mv, by omega⟩, ?_⟩
        simp only [Function.comp_apply, Circuit.eval_pi, Circuit.eval_comp, eval_andGate,
          Circuit.eval_wiring, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Bool.and_eq_true]
        have hta := tLen_le_aLen w j
        have ha_m : Fin.append g a ⟨w - 1 + mv, by omega⟩ = a ⟨mv, by omega⟩ :=
          Fin.append_right g a ⟨mv, by omega⟩
        have hmv_lt : mv * 2 ^ (j + 1) + 2 ^ j - 1 < w - 1 := by omega
        have hg_m : Fin.append g a ⟨mv * 2 ^ (j + 1) + 2 ^ j - 1, by omega⟩ =
            g ⟨mv * 2 ^ (j + 1) + 2 ^ j - 1, hmv_lt⟩ :=
          Fin.append_left g a ⟨mv * 2 ^ (j + 1) + 2 ^ j - 1, hmv_lt⟩
        change Fin.append g a ⟨w - 1 + mv, _⟩ = true ∧
          Fin.append g a ⟨mv * 2 ^ (j + 1) + 2 ^ j - 1, _⟩ = true
        rw [ha_m, hg_m, ha, hg, decide_eq_true_eq, decide_eq_true_eq]
        exact ⟨isSubmask_refl _, by change mv * 2 ^ (j + 1) + 2 ^ j - 1 + 1 ≤ u; omega⟩
    simp only [stage2Round, Circuit.eval_comp, Circuit.eval_pi]
    have hi : i.val / 2 < aLen w (j + 1) := by
      have hlt := i.isLt
      dsimp [aLen] at hlt ⊢
      rw [show (w - 1) / 2 ^ (j + 1) = ((w - 1) / 2 ^ j) / 2 by
        rw [pow_succ, ← Nat.div_div_eq_div_mul]]
      omega
    split_ifs with hpar
    · rw [Circuit.eval_comp, eval_andGate, Circuit.eval_wiring, Function.comp_apply,
        Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Circuit.eval_append]
      have hleft : (⟨i.val / 2, by omega⟩ : Fin (aLen w (j + 1) + 1)) =
          Fin.castAdd 1 ⟨i.val / 2, hi⟩ := Fin.ext rfl
      have hright : (⟨aLen w (j + 1), by omega⟩ : Fin (aLen w (j + 1) + 1)) =
          Fin.natAdd (aLen w (j + 1)) 0 := Fin.ext rfl
      have hga : (⟨w - 1 + i.val / 2, by omega⟩ : Fin ((w - 1) + aLen w (j + 1))) =
          Fin.natAdd (w - 1) ⟨i.val / 2, hi⟩ := Fin.ext rfl
      rw [hleft, Fin.append_left, hright, Fin.append_right, Circuit.eval_comp, eval_notGate,
        Circuit.eval_wiring, Function.comp_apply, hga, Fin.append_right, ha, hbj]
      have hsub : isSubmask (u / 2 ^ j) i.val ↔
          isSubmask (u / 2 ^ (j + 1)) (i.val / 2) ∧ u.testBit j = false := by
        have hieq : i.val = 2 * (i.val / 2) := by omega
        conv_lhs => rw [hieq]
        exact isSubmask_step_even u j (i.val / 2)
      apply Bool.eq_iff_iff.2
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
      exact hsub.symm
    · rw [Circuit.eval_wiring, Function.comp_apply, Circuit.eval_append]
      have hleft : (⟨i.val / 2, by omega⟩ : Fin (aLen w (j + 1) + 1)) =
          Fin.castAdd 1 ⟨i.val / 2, hi⟩ := Fin.ext rfl
      have hga : (⟨w - 1 + i.val / 2, by omega⟩ : Fin ((w - 1) + aLen w (j + 1))) =
          Fin.natAdd (w - 1) ⟨i.val / 2, hi⟩ := Fin.ext rfl
      rw [hleft, Fin.append_left, Circuit.eval_wiring, Function.comp_apply,
        hga, Fin.append_right, ha]
      have hsub : isSubmask (u / 2 ^ j) i.val ↔ isSubmask (u / 2 ^ (j + 1)) (i.val / 2) := by
        have hieq : i.val = 2 * (i.val / 2) + 1 := by omega
        conv_lhs => rw [hieq]
        exact isSubmask_step_odd u j (i.val / 2)
      exact (decide_eq_decide.2 hsub).symm

private def stage2Loop (w : ℕ) : (r : ℕ) → r ≤ Nat.clog 2 w →
    Circuit signature ((w - 1) + aLen w r) (aLen w 0)
  | 0, _ => Circuit.wiring signature fun i => Fin.natAdd (w - 1) i
  | j + 1, hj =>
      let keepG : Circuit signature ((w - 1) + aLen w (j + 1)) (w - 1) :=
        Circuit.wiring signature (Fin.castAdd (aLen w (j + 1)))
      (stage2Loop w j (by omega)).comp (keepG.append (stage2Round w j (by omega)))

private theorem stage2Loop_spec (w r : ℕ) (hr : r ≤ Nat.clog 2 w) :
    let k := Nat.clog 2 w
    (stage2Loop w r hr).program.cost notCost = r ∧
    (stage2Loop w r hr).program.cost binaryCost =
      ∑ j ∈ Finset.range r, (2 * tLen w j + (w - 1) / 2 ^ (j + 1)) ∧
    (stage2Loop w r hr).size =
      (∑ j ∈ Finset.range r, (2 * tLen w j + (w - 1) / 2 ^ (j + 1))) + r ∧
    (stage2Loop w r hr).depth ≤ ∑ j ∈ Finset.range r, (k - j + 2) ∧
    ∀ (g : BitString (w - 1)) (a : BitString (aLen w r)) (u : ℕ),
      u < w →
      (∀ ℓ : Fin (w - 1), g ℓ = decide (ℓ.val + 1 ≤ u)) →
      (∀ m : Fin (aLen w r), a m = decide (isSubmask (u / 2 ^ r) m.val)) →
      ∀ i : Fin (aLen w 0),
        (stage2Loop w r hr).eval interpretation (Fin.append g a) i =
          decide (isSubmask u i.val) := by
  induction r with
  | zero =>
    refine ⟨by simp [stage2Loop], by simp [stage2Loop], by simp [stage2Loop],
      by simp [stage2Loop], fun g a u _ _ ha i => ?_⟩
    simp only [stage2Loop, Circuit.eval_wiring, Function.comp_apply, Fin.append_right, ha,
      pow_zero, Nat.div_one]
  | succ j ih =>
    obtain ⟨hn, hb, hs, hd, he⟩ := ih (by omega)
    obtain ⟨hnR, hbR, hsR, hdR, heR⟩ := stage2Round_spec (w := w) (j := j) (by omega)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [stage2Loop, Circuit.cost_program_comp, Circuit.cost_program_append,
        Circuit.cost_program_wiring, hn, hnR, Nat.zero_add]
      omega
    · simp only [stage2Loop, Circuit.cost_program_comp, Circuit.cost_program_append,
        Circuit.cost_program_wiring, hb, hbR, Finset.sum_range_succ, Nat.zero_add]
      omega
    · simp only [stage2Loop, Circuit.size_comp, Circuit.size_append, Circuit.size_wiring,
        hs, hsR, Finset.sum_range_succ, Nat.zero_add]
      omega
    · unfold stage2Loop
      rw [Finset.sum_range_succ]
      refine (Circuit.depth_comp_le _ _).trans (Nat.add_le_add hd ?_)
      exact (Circuit.depth_append_le _ _).trans
        (max_le (by simp only [Circuit.depth_wiring, Nat.zero_le]) hdR)
    · intro g a u hu hg ha i
      simp only [stage2Loop, Circuit.eval_comp, Circuit.eval_append, Circuit.eval_wiring]
      have hg' : Fin.append g a ∘ Fin.castAdd (aLen w (j + 1)) = g := Fin.append_comp_castAdd g a
      rw [hg']
      exact he g _ u hu hg (heR g a u hu hg ha) i

private theorem sum_stage2_depth_le (k : ℕ) :
    (∑ j ∈ Finset.range k, (k - j + 2)) + k ≤ k * (k + 7) / 2 := by
  have h : 2 * ((∑ j ∈ Finset.range k, (k - j + 2)) + k) = k * (k + 7) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ']
      have hs : ∑ j ∈ Finset.range k, (k + 1 - (j + 1) + 2) =
          ∑ j ∈ Finset.range k, (k - j + 2) :=
        Finset.sum_congr rfl fun j _ => by omega
      rw [hs, Nat.sub_zero]
      linarith
  omega

/-- Stage 2 + 3 binary weight inverter (`1 ≤ w`): takes `(one, g_0, …, g_{w-2})` and outputs
`(a0, zDesc)` where `a0 = [u = 0]` and `zDesc[idx] = [idx < (w - 1) - u]`, using exactly
`Nat.clog 2 w` `NOT` gates and zero constants. -/
private def binaryWeightInverter (w : ℕ) :
    Circuit signature (1 + (w - 1)) (1 + (w - 1)) :=
  let k := Nat.clog 2 w
  let init : Circuit signature (1 + (w - 1)) ((w - 1) + aLen w k) :=
    Circuit.wiring signature (Fin.addCases
      (fun i => Fin.natAdd 1 i)
      (fun _ => 0))
  let s2 : Circuit signature (1 + (w - 1)) (aLen w 0) :=
    (stage2Loop w k le_rfl).comp init
  let pref : Circuit signature (aLen w 0) (w - 1) :=
    (prefixOrKS (w - 1)).comp (Circuit.wiring signature fun i : Fin (w - 1) =>
      ⟨i.val, by dsimp [aLen]; omega⟩)
  let out : Circuit signature (aLen w 0) (1 + (w - 1)) :=
    (Circuit.wiring signature fun _ : Fin 1 =>
      (⟨0, by dsimp [aLen]; omega⟩ : Fin (aLen w 0))).append
      ((Circuit.wiring signature fun i : Fin (w - 1) =>
        ⟨w - 1 - 1 - i.val, by omega⟩).comp pref)
  out.comp s2

private theorem binaryWeightInverter_spec (w : ℕ) (hw : 1 ≤ w) :
    let k := Nat.clog 2 w
    (binaryWeightInverter w).program.cost notCost = k ∧
    (binaryWeightInverter w).program.cost binaryCost ≤ (w - 1) * (k + 3) ∧
    (binaryWeightInverter w).size =
      (binaryWeightInverter w).program.cost binaryCost + k ∧
    (binaryWeightInverter w).depth ≤ k * (k + 7) / 2 ∧
    ∀ (g : BitString (w - 1)) (u : ℕ), u < w →
      (∀ ℓ : Fin (w - 1), g ℓ = decide (ℓ.val + 1 ≤ u)) →
      let y := (binaryWeightInverter w).eval interpretation (Fin.append (fun _ => true) g)
      y (Fin.castAdd (w - 1) 0) = decide (u = 0) ∧
      ∀ idx : Fin (w - 1), y (Fin.natAdd 1 idx) = decide (idx.val < (w - 1) - u) := by
  set k := Nat.clog 2 w
  obtain ⟨hn2, hb2, hs2, hd2, he2⟩ := stage2Loop_spec w k le_rfl
  obtain ⟨hsP, hbP, hnP, hdP, heP⟩ := prefixOrKS_spec (w - 1)
  have hpow : w ≤ 2 ^ k := Nat.le_pow_clog (by decide) w
  have haLenK : aLen w k = 1 := by
    dsimp [aLen]
    rw [Nat.div_eq_of_lt (by omega)]
  have hsum_t : ∑ j ∈ Finset.range k, tLen w j = w - 1 :=
    sum_tLen k (w - 1) (by omega)
  have hsum_d : ∑ j ∈ Finset.range k, (w - 1) / 2 ^ (j + 1) ≤ w - 1 :=
    sum_div_two_pow_le k (w - 1)
  have hbin2_le : ∑ j ∈ Finset.range k, (2 * tLen w j + (w - 1) / 2 ^ (j + 1)) ≤ 3 * (w - 1) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_t]
    omega
  have hclogP : Nat.clog 2 (w - 1) ≤ k := Nat.clog_mono_right 2 (Nat.sub_le w 1)
  have hks_eq : (prefixOrKS (w - 1)).size = (prefixOrKS (w - 1)).program.cost binaryCost := by
    have hloop : ∀ r, (ksLoop (w - 1) r).size = (ksLoop (w - 1) r).program.cost binaryCost := by
      intro r; induction r with
      | zero => rfl
      | succ r ihr =>
        unfold ksLoop
        refine (Circuit.size_comp _ _).trans
          ((congrArg₂ (· + ·) ihr ?_).trans (Circuit.cost_program_comp _ _ _).symm)
        unfold ksStep
        refine (Circuit.size_pi _).trans
          ((Finset.sum_congr rfl fun i _ => ?_).trans (Circuit.cost_program_pi _ _).symm)
        rw [cost_dite]
        by_cases h : 2 ^ r ≤ i.val
        · simp only [h, ↓reduceDIte, Circuit.size_comp, Circuit.size_wiring, Nat.zero_add]
          erw [Circuit.cost_program_comp, Circuit.cost_program_wiring, cost_orGate, binaryCost_or]
          rfl
        · simp only [h, ↓reduceDIte, Circuit.size_wiring]
          erw [Circuit.cost_program_wiring]
    exact hloop _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold binaryWeightInverter
    erw [Circuit.cost_program_comp, Circuit.cost_program_append, Circuit.cost_program_wiring,
      Circuit.cost_program_comp, Circuit.cost_program_wiring, Circuit.cost_program_comp,
      Circuit.cost_program_wiring, Circuit.cost_program_comp, Circuit.cost_program_wiring,
      hn2, hnP]
    simp only [Nat.zero_add, Nat.add_zero]
  · unfold binaryWeightInverter
    erw [Circuit.cost_program_comp, Circuit.cost_program_append, Circuit.cost_program_wiring,
      Circuit.cost_program_comp, Circuit.cost_program_wiring, Circuit.cost_program_comp,
      Circuit.cost_program_wiring, Circuit.cost_program_comp, Circuit.cost_program_wiring, hb2]
    have hP : (prefixOrKS (w - 1)).program.cost binaryCost ≤ (w - 1) * k :=
      hbP.trans (Nat.mul_le_mul_left _ hclogP)
    nlinarith
  · have hszL : (binaryWeightInverter w).size =
        (stage2Loop w k le_rfl).size + (prefixOrKS (w - 1)).size := by
      unfold binaryWeightInverter
      simp only [Circuit.size_comp, Circuit.size_append, Circuit.size_wiring,
        Nat.zero_add, Nat.add_zero]
      rfl
    have hbinL : (binaryWeightInverter w).program.cost binaryCost =
        (stage2Loop w k le_rfl).program.cost binaryCost +
          (prefixOrKS (w - 1)).program.cost binaryCost := by
      unfold binaryWeightInverter
      erw [Circuit.cost_program_comp, Circuit.cost_program_append, Circuit.cost_program_wiring,
        Circuit.cost_program_comp, Circuit.cost_program_wiring, Circuit.cost_program_comp,
        Circuit.cost_program_wiring, Circuit.cost_program_comp, Circuit.cost_program_wiring]
      simp only [Nat.zero_add, Nat.add_zero]
      rfl
    exact hszL.trans (by rw [hbinL, hb2, ← hks_eq, hs2]; omega)
  · unfold binaryWeightInverter
    refine (Circuit.depth_comp_le _ _).trans ?_
    have hdout : (((Circuit.wiring signature fun _ : Fin 1 =>
        (⟨0, by dsimp [aLen]; omega⟩ : Fin (aLen w 0))).append
        ((Circuit.wiring signature fun i : Fin (w - 1) =>
          ⟨w - 1 - 1 - i.val, by omega⟩).comp
          ((prefixOrKS (w - 1)).comp (Circuit.wiring signature fun i : Fin (w - 1) =>
            ⟨i.val, by dsimp [aLen]; omega⟩))))).depth ≤ k :=
      (Circuit.depth_append_le _ _).trans
        (max_le (by simp only [Circuit.depth_wiring, Nat.zero_le])
          ((depth_wiring_comp_le _ _).trans
            ((depth_comp_wiring_le _ _).trans (hdP.trans hclogP))))
    have hds2 : ((stage2Loop w k le_rfl).comp (Circuit.wiring signature (Fin.addCases
        (fun i : Fin (w - 1) => Fin.natAdd 1 i)
        (fun _ : Fin (aLen w k) => (0 : Fin (1 + (w - 1))))))).depth ≤
        ∑ j ∈ Finset.range k, (k - j + 2) :=
      (depth_comp_wiring_le _ _).trans hd2
    have hsum := sum_stage2_depth_le k
    exact (Nat.add_le_add hdout hds2).trans (by rw [Nat.add_comm]; exact hsum)
  · intro g u hu hg
    have hinit : Fin.append (fun _ : Fin 1 => true) g ∘
        Fin.addCases (fun i : Fin (w - 1) => Fin.natAdd 1 i)
          (fun _ : Fin (aLen w k) => (0 : Fin (1 + (w - 1)))) =
        Fin.append g (fun _ => true) := by
      funext i; cases i using Fin.addCases with
      | left i =>
        simp only [Function.comp_apply, Fin.addCases_left, Fin.append_left, Fin.append_right]
      | right i =>
        simp only [Function.comp_apply, Fin.addCases_right, Fin.append_right]
        exact Fin.append_left (fun _ : Fin 1 => true) g (0 : Fin 1)
    have htriv : ∀ m : Fin (aLen w k),
        true = decide (isSubmask (u / 2 ^ k) m.val) := fun m => by
      have hm0 : m.val = 0 := by omega
      have hu0 : u / 2 ^ k = 0 := Nat.div_eq_of_lt (by omega)
      simp [hm0, hu0, isSubmask_zero_iff]
    constructor
    · simp only [binaryWeightInverter, Circuit.eval_comp, Circuit.eval_append, Fin.append_left,
        Circuit.eval_wiring, Function.comp_apply]
      erw [hinit, he2 g (fun _ => true) u hu hg htriv]
      simp only [isSubmask_zero_iff]
    · intro idx
      simp only [binaryWeightInverter, Circuit.eval_comp, Circuit.eval_append, Fin.append_right,
        Circuit.eval_wiring, Function.comp_apply, heP]
      apply Bool.eq_iff_iff.2
      simp only [decide_eq_true_eq]
      constructor
      · rintro ⟨j, hj, hsub⟩
        erw [hinit, he2 g (fun _ => true) u hu hg htriv] at hsub
        rw [decide_eq_true_eq] at hsub
        have hle : u ≤ j.val := isSubmask_le hsub
        have hjle : j.val ≤ w - 1 - 1 - idx.val := hj
        have := idx.isLt
        omega
      · intro hlt
        refine ⟨⟨u, by omega⟩, by change u ≤ w - 1 - 1 - idx.val; omega, ?_⟩
        erw [hinit, he2 g (fun _ => true) u hu hg htriv]
        rw [decide_eq_true_eq]
        exact isSubmask_refl _

/-! ### Windowed truncated Markov–Fischer inverter -/

private def zeroPad (n P : ℕ) (x : BitString n) : BitString P :=
  fun j => if h : j.val < n then x ⟨j.val, h⟩ else false

private theorem weight_zeroPad {n P : ℕ} (hnP : n ≤ P) (x : BitString n) :
    weight (zeroPad n P x) = weight x := by
  unfold weight
  refine Finset.card_bij
    (fun j hj => ⟨j.val, by
      have h := (Finset.mem_filter.1 hj).2
      dsimp only [zeroPad] at h
      split_ifs at h with hjn
      exact hjn⟩)
    (fun j hj => by
      have h := (Finset.mem_filter.1 hj).2
      dsimp only [zeroPad] at h
      split_ifs at h with hjn
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    (fun _ _ _ _ hab => Fin.ext (by simpa only [Fin.mk.injEq] using hab))
    (fun j hj => ⟨⟨j.val, lt_of_lt_of_le j.isLt hnP⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, by
        simp only [zeroPad, j.isLt, ↓reduceDIte, (Finset.mem_filter.1 hj).2]⟩,
      Fin.ext rfl⟩)

private def bundleWithWidth (n t₁ t₂ w : ℕ) :
    Circuit signature n (n + 2 + 2 ^ Nat.clog 2 n) :=
  let p := Nat.clog 2 n
  let P := 2 ^ p
  let pad : Circuit signature (n + 2) (2 + P) :=
    Circuit.wiring signature (Fin.addCases
      (fun b : Fin 2 => Fin.natAdd n b)
      (fun i : Fin P =>
        if h : i.val < n then Fin.castAdd 2 ⟨i.val, h⟩
        else Fin.natAdd n 0))
  let s1 : Circuit signature (2 + P) (2 + (p + 1) * P) :=
    (Circuit.id signature 2).parallel (sortLevels p p le_rfl)
  let feed2 : Circuit signature (2 + (p + 1) * P) (1 + (w - 1)) :=
    Circuit.wiring signature (Fin.addCases
      (fun _ => ⟨1, by omega⟩)
      (fun d : Fin (w - 1) =>
        if h : t₁ + d.val < P then
          ⟨2 + p * P + (t₁ + d.val), by rw [Nat.succ_mul]; omega⟩
        else ⟨0, by omega⟩))
  let s2 : Circuit signature (2 + (p + 1) * P) ((2 + (p + 1) * P) + (1 + (w - 1))) :=
    (Circuit.id signature (2 + (p + 1) * P)).append ((binaryWeightInverter w).comp feed2)
  let feedDown :
      Circuit signature ((2 + (p + 1) * P) + (1 + (w - 1))) (1 + p * P + P) :=
    Circuit.wiring signature (Fin.addCases
      (Fin.addCases
        (fun _ => ⟨0, by positivity⟩)
        (fun i : Fin (p * P) =>
          ⟨2 + i.val, lt_of_lt_of_le (Nat.add_lt_add_left i.isLt 2)
            (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right P (Nat.le_succ p)) 2)
              (Nat.le_add_right _ _))⟩))
      (fun i : Fin P =>
        if i.val < P + 1 - t₂ then ⟨1, by omega⟩
        else if h : i.val - (P + 1 - t₂) < w - 1 then
          ⟨(2 + (p + 1) * P) + 1 + (i.val - (P + 1 - t₂)), by omega⟩
        else ⟨0, by positivity⟩))
  let keepMeta :
      Circuit signature ((2 + (p + 1) * P) + (1 + (w - 1))) (2 + P) :=
    Circuit.wiring signature (Fin.addCases
      (fun b : Fin 2 =>
        if b.val = 0 then ⟨2 + (p + 1) * P, by omega⟩
        else if h : 0 < w - 1 then ⟨2 + (p + 1) * P + 1, by omega⟩
        else ⟨0, by positivity⟩)
      (fun i : Fin P =>
        ⟨2 + p * P + i.val, by have := i.isLt; dsimp only [P] at this ⊢; rw [Nat.succ_mul]; omega⟩))
  let s3 : Circuit signature ((2 + (p + 1) * P) + (1 + (w - 1))) (P + (2 + P)) :=
    ((topDownInvert p p le_rfl).comp feedDown).append keepMeta
  let proj : Circuit signature (P + (2 + P)) (n + 2 + P) :=
    Circuit.wiring signature (Fin.addCases
      (Fin.addCases
        (fun i : Fin n =>
          Fin.castAdd (2 + P) ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_pow_clog (by decide) n)⟩)
        (fun b : Fin 2 => Fin.natAdd P (Fin.castAdd P b)))
      (fun i : Fin P => Fin.natAdd P (Fin.natAdd 2 i)))
  proj.comp (s3.comp (s2.comp (s1.comp (pad.comp (constPair n)))))

/-- Shared canonical De Morgan circuit outputting `(inv, a0, z1, sRoot)` of width
`n + 2 + 2 ^ Nat.clog 2 n` on Hamming-weight window `[t₁, t₂)`:
* wires `0, …, n - 1`: inverted bits `!(x i)` whenever `t₁ ≤ weight x < t₂`;
* wire `n`: `decide (weight x ≤ t₁)` (when `2 ≤ t₂ - t₁`);
* wire `n + 1`: `decide (weight x ≤ t₂ - 2)` (when `2 ≤ t₂ - t₁`);
* wires `n + 2, …, n + 2 + P - 1`: descending sorted array `decide (i < weight x)`. -/
def windowedInverterBundle (n t₁ t₂ : ℕ) :
    Circuit signature n (n + 2 + 2 ^ Nat.clog 2 n) :=
  bundleWithWidth n t₁ t₂ (max 1 (t₂ - t₁))

/-- Full specification of `windowedInverterBundle`: exact `Nat.clog 2 (t₂ - t₁)` `NOT` gates,
`O(n log² n)` binary gates, at most two shared constant gates, `O(log² n)` depth, pointwise
inversion on `[t₁, t₂)`, global weight indicators, and descending sorted root array. -/
theorem windowedInverterBundle_spec {n t₁ t₂ : ℕ} (ht₁ : t₁ < t₂) (ht₂ : t₂ ≤ n + 1) :
    let w := t₂ - t₁
    let k := Nat.clog 2 w
    let p := Nat.clog 2 n
    let P := 2 ^ p
    let c := windowedInverterBundle n t₁ t₂
    c.program.cost notCost = k ∧
    c.program.cost binaryCost ≤
      (5 * P * p ^ 2 + 3 * P * p) / 2 + 6 * P + (w - 1) * (k + 3) ∧
    c.size = c.program.cost binaryCost + k + 2 ∧
    c.depth ≤ p ^ 2 + 2 * p + k * (k + 7) / 2 + 1 ∧
    (∀ x : BitString n, t₁ ≤ weight x → weight x < t₂ →
      ∀ i : Fin n, c.eval interpretation x
        ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_trans (Nat.le_add_right n 2)
          (Nat.le_add_right _ _))⟩ = !(x i)) ∧
    (2 ≤ w → ∀ x : BitString n,
      c.eval interpretation x
        ⟨n, lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) (Nat.le_add_right _ _)⟩ =
          decide (weight x ≤ t₁) ∧
      c.eval interpretation x
        ⟨n + 1, lt_of_lt_of_le (Nat.lt_succ_self (n + 1)) (Nat.le_add_right _ _)⟩ =
          decide (weight x ≤ t₂ - 2)) ∧
    (∀ (x : BitString n) (i : Fin P),
      c.eval interpretation x ⟨n + 2 + i.val, Nat.add_lt_add_left i.isLt (n + 2)⟩ =
        decide (i.val < weight x)) := by
  set p := Nat.clog 2 n
  set P := 2 ^ p
  set w := t₂ - t₁
  set k := Nat.clog 2 w
  have hw_eq : max 1 (t₂ - t₁) = w := Nat.max_eq_right (by omega)
  have hnP : n ≤ P := Nat.le_pow_clog (by decide) n
  obtain ⟨hsS, hbS, hnS, hdS, heS⟩ := sortLevels_spec p p le_rfl
  obtain ⟨hnB, hbB, hsB, hdB, heB⟩ := binaryWeightInverter_spec w (by omega)
  obtain ⟨hsD, hbD, hnD, hdD, heD⟩ := topDownInvert_spec p p le_rfl
  have hsetup (x : BitString n) := by
    let xPad : BitString P := zeroPad n P x
    have hwt : weight xPad = weight x := weight_zeroPad hnP x
    let lvls := (sortLevels p p le_rfl).eval interpretation xPad
    have hsRoot : ∀ j : Fin P,
        lvls ⟨p * 2 ^ p + j.val, by
          have := j.isLt; dsimp only [P] at this; rw [Nat.succ_mul]; omega⟩ =
          decide (j.val < weight x) := fun j => by
      have h := heS xPad p le_rfl 0 j (by simp)
      simp only [Nat.zero_mul, Nat.zero_add, blockWeight_full, hwt] at h
      exact h
    let u := min (w - 1) (weight x - t₁)
    have hu_lt : u < w := by omega
    let gVec : BitString (w - 1) := fun d => decide (d.val + 1 ≤ u)
    have hg_match : ∀ d : Fin (w - 1),
        (if h : t₁ + d.val < P then
          lvls ⟨p * 2 ^ p + (t₁ + d.val), by
            dsimp only [P] at h; rw [Nat.succ_mul]; omega⟩
        else false) = gVec d := fun d => by
      have hlt : t₁ + d.val < P := by have := d.isLt; omega
      simp only [hlt, ↓reduceDIte, hsRoot ⟨t₁ + d.val, hlt⟩, gVec, u]
      apply Bool.eq_iff_iff.2; simp only [decide_eq_true_eq]; omega
    have hPadEval : (constPair n).eval interpretation x ∘
        Fin.addCases (fun b : Fin 2 => Fin.natAdd n b)
          (fun j : Fin P => if h : j.val < n then Fin.castAdd 2 ⟨j.val, h⟩
            else Fin.natAdd n 0) =
        Fin.append ![false, true] xPad := by
      funext j; cases j using Fin.addCases with
      | left b =>
        simp only [Function.comp_apply, Fin.addCases_left, Fin.append_left]
        fin_cases b
        · exact eval_constPair_false n x
        · exact eval_constPair_true n x
      | right j =>
        simp only [Function.comp_apply, Fin.addCases_right, Fin.append_right, xPad, zeroPad]
        split_ifs with hjn
        · exact eval_constPair_left n x ⟨j.val, hjn⟩
        · exact eval_constPair_false n x
    have hS1 : ((Circuit.id signature 2).parallel (sortLevels p p le_rfl)).eval interpretation
        (Fin.append ![false, true] xPad) = Fin.append ![false, true] lvls := by
      simp [lvls, Circuit.id]
    have hFeed2 : (Fin.append ![false, true] lvls) ∘
        Fin.addCases (fun _ : Fin 1 => (⟨1, by omega⟩ : Fin (2 + (p + 1) * 2 ^ p)))
          (fun d : Fin (w - 1) =>
            if h : t₁ + d.val < P then
              ⟨2 + p * 2 ^ p + (t₁ + d.val), by dsimp only [P] at h; rw [Nat.succ_mul]; omega⟩
            else ⟨0, by omega⟩) =
        Fin.append (fun _ => true) gVec := by
      funext j; cases j using Fin.addCases with
      | left _ =>
        simp only [Function.comp_apply, Fin.addCases_left, Fin.append_left]
        exact Fin.append_left ![false, true] lvls 1
      | right d =>
        simp only [Function.comp_apply, Fin.addCases_right, Fin.append_right]
        rw [← hg_match d]
        split_ifs with hd
        · have : (⟨2 + p * 2 ^ p + (t₁ + d.val), by
              dsimp only [P] at hd; rw [Nat.succ_mul]; omega⟩ : Fin (2 + (p + 1) * 2 ^ p)) =
              Fin.natAdd 2 ⟨p * 2 ^ p + (t₁ + d.val), by
                dsimp only [P] at hd; rw [Nat.succ_mul]; omega⟩ := by
            apply Fin.ext; simp only [Fin.val_natAdd]; omega
          rw [this, Fin.append_right]
        · exact Fin.append_left ![false, true] lvls 0
    exact And.intro (And.intro hPadEval hS1) (And.intro hFeed2 (And.intro hwt hsRoot))
  have cost_bundle (f : Op → ℕ) :
      (windowedInverterBundle n t₁ t₂).program.cost f =
        f (.const false) + f (.const true) +
          (sortLevels p p le_rfl).program.cost f +
          (binaryWeightInverter w).program.cost f +
          (topDownInvert p p le_rfl).program.cost f := by
    have hcc : ∀ {a b d} (c₁ : Circuit signature b d) (c₂ : Circuit signature a b),
        (c₁.comp c₂).program.cost f = c₂.program.cost f + c₁.program.cost f :=
      fun c₁ c₂ => Circuit.cost_program_comp c₁ c₂ f
    have hca : ∀ {a b d} (c₁ : Circuit signature a b) (c₂ : Circuit signature a d),
        (c₁.append c₂).program.cost f = c₁.program.cost f + c₂.program.cost f :=
      fun c₁ c₂ => Circuit.cost_program_append c₁ c₂ f
    have hcp : ∀ {a b d e} (c₁ : Circuit signature a b) (c₂ : Circuit signature d e),
        (c₁.parallel c₂).program.cost f = c₁.program.cost f + c₂.program.cost f :=
      fun c₁ c₂ => Circuit.cost_program_parallel c₁ c₂ f
    have hcw : ∀ {a b} (s : Fin b → Fin a), (Circuit.wiring signature s).program.cost f = 0 :=
      fun _ => Circuit.cost_program_wiring _ _
    rw [windowedInverterBundle, hw_eq]
    unfold bundleWithWidth
    simp only [hcc, hca, hcp, hcw, Circuit.id, cost_constPair, Nat.zero_add, Nat.add_zero]
    rfl
  have size_bundle :
      (windowedInverterBundle n t₁ t₂).size =
        2 + (sortLevels p p le_rfl).size + (binaryWeightInverter w).size +
          (topDownInvert p p le_rfl).size := by
    rw [windowedInverterBundle, hw_eq]
    unfold bundleWithWidth
    simp only [Circuit.size_comp, Circuit.size_append, Circuit.size_parallel,
      Circuit.size_wiring, Circuit.id, size_constPair, Nat.zero_add, Nat.add_zero]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [cost_bundle notCost, notCost_const, notCost_const, hnS, hnB, hnD]
    simp only [Nat.zero_add, Nat.add_zero]
  · rw [cost_bundle binaryCost, binaryCost_const, binaryCost_const, hbS, hbD]
    have hsum := batcher_size_sum_le p
    change 0 + 0 + _ + _ + _ ≤
      (5 * 2 ^ p * p ^ 2 + 3 * 2 ^ p * p) / 2 + 6 * 2 ^ p + (w - 1) * (k + 3)
    linarith [hsum, hbB]
  · exact size_bundle.trans (by
      rw [cost_bundle binaryCost, binaryCost_const, binaryCost_const, hbS, hbD, hsS, hsD]
      linarith [hsB])
  · have hd_comp {a b d k₁ k₂} (c₁ : Circuit signature b d) (c₂ : Circuit signature a b)
        (h₁ : c₁.depth ≤ k₁) (h₂ : c₂.depth ≤ k₂) : (c₁.comp c₂).depth ≤ k₁ + k₂ :=
      (Circuit.depth_comp_le c₁ c₂).trans (Nat.add_le_add h₁ h₂)
    have hd_app {a b d k₁ k₂} (c₁ : Circuit signature a b) (c₂ : Circuit signature a d)
        (h₁ : c₁.depth ≤ k₁) (h₂ : c₂.depth ≤ k₂) : (c₁.append c₂).depth ≤ max k₁ k₂ :=
      (Circuit.depth_append_le c₁ c₂).trans (max_le_max h₁ h₂)
    have hd_par {a b d e k₁ k₂} (c₁ : Circuit signature a b) (c₂ : Circuit signature d e)
        (h₁ : c₁.depth ≤ k₁) (h₂ : c₂.depth ≤ k₂) : (c₁.parallel c₂).depth ≤ max k₁ k₂ :=
      (depth_parallel_le c₁ c₂).trans (max_le_max h₁ h₂)
    have hd_wir {a b} (s : Fin b → Fin a) : (Circuit.wiring signature s).depth ≤ 0 := by
      simp only [Circuit.depth_wiring, Nat.zero_le]
    have hd_id {a} : (Circuit.id signature a).depth ≤ 0 := hd_wir _
    have hbound : (windowedInverterBundle n t₁ t₂).depth ≤
        0 + (max (∑ ℓ ∈ Finset.range p, (ℓ + 2) + 0) 0 +
          (max 0 (k * (k + 7) / 2 + 0) +
            (max 0 (∑ ℓ ∈ Finset.range p, (ℓ + 1)) + (0 + 1)))) := by
      rw [windowedInverterBundle, hw_eq]
      unfold bundleWithWidth
      exact hd_comp _ _ (hd_wir _)
        (hd_comp _ _
          (hd_app _ _ (hd_comp _ _ hdD (hd_wir _)) (hd_wir _))
          (hd_comp _ _
            (hd_app _ _ hd_id (hd_comp _ _ hdB (hd_wir _)))
            (hd_comp _ _
              (hd_par _ _ hd_id hdS)
              (hd_comp _ _ (hd_wir _) (depth_constPair_le n)))))
    have hsum := batcher_depth_sum_le p
    simp only [Nat.zero_add, Nat.add_zero, max_eq_left (Nat.zero_le _),
      max_eq_right (Nat.zero_le _)] at hbound
    change _ ≤ p ^ 2 + 2 * p + k * (k + 7) / 2 + 1
    linarith [hbound, hsum]
  · intro x hlo hhi i
    let xPad : BitString P := zeroPad n P x
    let lvls := (sortLevels p p le_rfl).eval interpretation xPad
    let u := min (w - 1) (weight x - t₁)
    let gVec : BitString (w - 1) := fun d => decide (d.val + 1 ≤ u)
    let bOut := (binaryWeightInverter w).eval interpretation (Fin.append (fun _ => true) gVec)
    obtain ⟨⟨hPadEval, hS1⟩, hFeed2, hwt, _⟩ := hsetup x
    have hu_lt : u < w := by omega
    let downInp : BitString (1 + p * 2 ^ p + 2 ^ p) :=
      Fin.append (Fin.append ![false, true] lvls) bOut ∘
        Fin.addCases
          (Fin.addCases
            (fun _ => ⟨0, by positivity⟩)
            (fun j : Fin (p * 2 ^ p) => ⟨2 + j.val, by have := j.isLt; rw [Nat.succ_mul]; omega⟩))
          (fun j : Fin (2 ^ p) =>
            if j.val < 2 ^ p + 1 - t₂ then ⟨1, by omega⟩
            else if h : j.val - (2 ^ p + 1 - t₂) < w - 1 then
              ⟨(2 + (p + 1) * 2 ^ p) + 1 + (j.val - (2 ^ p + 1 - t₂)), by omega⟩
            else ⟨0, by positivity⟩)
    have hDown := heD xPad downInp
      (by
        dsimp only [downInp, Function.comp_apply]
        have h0 : (⟨0, by positivity⟩ : Fin (1 + p * 2 ^ p + 2 ^ p)) =
            Fin.castAdd (2 ^ p) (Fin.castAdd (p * 2 ^ p) 0) := Fin.ext rfl
        rw [h0, Fin.addCases_left, Fin.addCases_left]
        have h0' : (⟨0, by positivity⟩ : Fin ((2 + (p + 1) * 2 ^ p) + (1 + (w - 1)))) =
            Fin.castAdd (1 + (w - 1)) (Fin.castAdd ((p + 1) * 2 ^ p) 0) := Fin.ext rfl
        rw [h0', Fin.append_left, Fin.append_left]; rfl)
      (fun ℓ hℓ b k hbk => by
        dsimp only [downInp, Function.comp_apply]
        have hltp : ℓ * 2 ^ p + (b * 2 ^ ℓ + k.val) < p * 2 ^ p := by
          have := Nat.mul_le_mul_right (2 ^ p) hℓ; rw [Nat.succ_mul] at this; omega
        have hi1 : (⟨1 + ℓ * 2 ^ p + (b * 2 ^ ℓ + k.val), by omega⟩ :
            Fin (1 + p * 2 ^ p + 2 ^ p)) =
            Fin.castAdd (2 ^ p) (Fin.natAdd 1 ⟨ℓ * 2 ^ p + (b * 2 ^ ℓ + k.val), hltp⟩) := by
          apply Fin.ext; simp only [Fin.val_castAdd, Fin.val_natAdd]; omega
        rw [hi1, Fin.addCases_left, Fin.addCases_right]
        have h2 : (⟨2 + (ℓ * 2 ^ p + (b * 2 ^ ℓ + k.val)), by rw [Nat.succ_mul]; omega⟩ :
            Fin ((2 + (p + 1) * 2 ^ p) + (1 + (w - 1)))) =
            Fin.castAdd (1 + (w - 1)) (Fin.natAdd 2 ⟨ℓ * 2 ^ p + (b * 2 ^ ℓ + k.val), by
              rw [Nat.succ_mul]; omega⟩) := Fin.ext rfl
        rw [h2, Fin.append_left, Fin.append_right]
        exact heS xPad ℓ (Nat.le_of_lt hℓ) b k hbk)
      (fun b k hbk => by
        obtain rfl : b = 0 := by
          by_contra hne
          have : 1 * 2 ^ p ≤ b * 2 ^ p := Nat.mul_le_mul_right (2 ^ p) (by omega)
          omega
        dsimp only [downInp, Function.comp_apply]
        have hk1 : (⟨1 + p * 2 ^ p + (0 * 2 ^ p + k.val), by omega⟩ :
            Fin (1 + p * 2 ^ p + 2 ^ p)) =
            Fin.natAdd (1 + p * 2 ^ p) k := by
          apply Fin.ext; simp only [Fin.val_natAdd, Nat.zero_mul, Nat.zero_add]
        rw [hk1, Fin.addCases_right, blockWeight_full, hwt]
        split_ifs with h1 h2
        · have : (⟨1, by omega⟩ : Fin ((2 + (p + 1) * 2 ^ p) + (1 + (w - 1)))) =
              Fin.castAdd (1 + (w - 1)) (Fin.castAdd ((p + 1) * 2 ^ p) 1) := Fin.ext rfl
          rw [this, Fin.append_left, Fin.append_left]
          apply Bool.eq_iff_iff.2; simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one,
            decide_eq_true_eq, true_iff]; omega
        · have : (⟨2 + (p + 1) * 2 ^ p + 1 + (k.val - (2 ^ p + 1 - t₂)), by omega⟩ :
              Fin ((2 + (p + 1) * 2 ^ p) + (1 + (w - 1)))) =
              Fin.natAdd (2 + (p + 1) * 2 ^ p)
                (Fin.natAdd 1 ⟨k.val - (2 ^ p + 1 - t₂), h2⟩) := by
            apply Fin.ext; simp only [Fin.val_natAdd]; omega
          rw [this, Fin.append_right]
          dsimp only [bOut]
          rw [(heB gVec u hu_lt (fun _ => rfl)).2]
          apply Bool.eq_iff_iff.2; simp only [decide_eq_true_eq, u]; omega
        · have : (⟨0, by positivity⟩ : Fin ((2 + (p + 1) * 2 ^ p) + (1 + (w - 1)))) =
              Fin.castAdd (1 + (w - 1)) (Fin.castAdd ((p + 1) * 2 ^ p) 0) := Fin.ext rfl
          rw [this, Fin.append_left, Fin.append_left]
          apply Bool.eq_iff_iff.2; simp only [Matrix.cons_val_zero, Bool.false_eq_true,
            decide_eq_true_eq, false_iff]; omega)
      i.val 0 (by simpa only [pow_zero, Nat.mul_one, Fin.val_zero, Nat.add_zero] using
        lt_of_lt_of_le i.isLt hnP)
    simp only [Nat.mul_one, pow_zero, Nat.add_zero, Fin.val_zero,
      blockWeight_zero xPad ⟨i.val, lt_of_lt_of_le i.isLt hnP⟩] at hDown
    have hxPad_i : xPad ⟨i.val, lt_of_lt_of_le i.isLt hnP⟩ = x i := by
      simp only [xPad, zeroPad, i.isLt, ↓reduceDIte]
    rw [hxPad_i] at hDown
    have hres : (windowedInverterBundle n t₁ t₂).eval interpretation x
        ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_trans (Nat.le_add_right n 2)
          (Nat.le_add_right _ _))⟩ =
        (topDownInvert p p le_rfl).eval interpretation downInp
          ⟨i.val, lt_of_lt_of_le i.isLt hnP⟩ := by
      rw [windowedInverterBundle, hw_eq]
      simp only [bundleWithWidth, Circuit.eval_comp, Circuit.eval_append,
        Circuit.id, Circuit.eval_wiring]
      erw [hPadEval, hS1, hFeed2]
      have hidx : (⟨i.val, _⟩ : Fin (n + 2 + P)) = Fin.castAdd P (Fin.castAdd 2 i) := Fin.ext rfl
      rw [hidx, Function.comp_apply, Fin.addCases_left, Fin.addCases_left, Fin.append_left]
      rfl
    rw [hres, hDown]
    cases x i <;> decide
  · intro hw2 x
    let u := min (w - 1) (weight x - t₁)
    let gVec : BitString (w - 1) := fun d => decide (d.val + 1 ≤ u)
    obtain ⟨⟨hPadEval, hS1⟩, hFeed2, _, _⟩ := hsetup x
    have hbe := heB gVec u (by omega) (fun _ => rfl)
    constructor
    · rw [windowedInverterBundle, hw_eq]
      simp only [bundleWithWidth, Circuit.eval_comp, Circuit.eval_append,
        Circuit.id, Circuit.eval_wiring]
      erw [hPadEval, hS1, hFeed2]
      have h1 : (⟨n, _⟩ : Fin (n + 2 + P)) = Fin.castAdd P (Fin.natAdd n 0) := Fin.ext rfl
      have h3 : (⟨2 + (p + 1) * 2 ^ p, by omega⟩ :
          Fin ((2 + (p + 1) * 2 ^ p) + (1 + (w - 1)))) =
          Fin.natAdd (2 + (p + 1) * 2 ^ p) (Fin.castAdd (w - 1) 0) := Fin.ext rfl
      rw [h1, Function.comp_apply, Fin.addCases_left, Fin.addCases_right, Fin.append_right,
        Function.comp_apply, Fin.addCases_left, Fin.val_zero]
      simp only [↓reduceIte]
      erw [h3, Fin.append_right, hbe.1]
      apply Bool.eq_iff_iff.2; simp only [decide_eq_true_eq, u]; omega
    · rw [windowedInverterBundle, hw_eq]
      simp only [bundleWithWidth, Circuit.eval_comp, Circuit.eval_append,
        Circuit.id, Circuit.eval_wiring]
      erw [hPadEval, hS1, hFeed2]
      have h1 : (⟨n + 1, _⟩ : Fin (n + 2 + P)) = Fin.castAdd P (Fin.natAdd n 1) := Fin.ext rfl
      have h3 : (⟨2 + (p + 1) * 2 ^ p + 1, by omega⟩ :
          Fin ((2 + (p + 1) * 2 ^ p) + (1 + (w - 1)))) =
          Fin.natAdd (2 + (p + 1) * 2 ^ p) (Fin.natAdd 1 ⟨0, by omega⟩) := by
        apply Fin.ext; simp only [Fin.val_natAdd]
      rw [h1, Function.comp_apply, Fin.addCases_left, Fin.addCases_right, Fin.append_right,
        Function.comp_apply, Fin.addCases_left, Fin.val_one]
      have hwp : 0 < w - 1 := by omega
      simp only [one_ne_zero, ↓reduceIte, hwp, ↓reduceDIte]
      erw [h3, Fin.append_right, hbe.2 ⟨0, hwp⟩]
      apply Bool.eq_iff_iff.2; simp only [decide_eq_true_eq, u]; omega
  · intro x i
    obtain ⟨⟨hPadEval, hS1⟩, _, _, hsRoot⟩ := hsetup x
    rw [windowedInverterBundle, hw_eq]
    simp only [bundleWithWidth, Circuit.eval_comp, Circuit.eval_append,
      Circuit.id, Circuit.eval_wiring]
    erw [hPadEval, hS1]
    have h1 : (⟨n + 2 + i.val, _⟩ : Fin (n + 2 + P)) = Fin.natAdd (n + 2) i := Fin.ext rfl
    have hi2 : p * 2 ^ p + i.val < (p + 1) * 2 ^ p := by
      have hi : i.val < 2 ^ p := i.isLt
      rw [Nat.succ_mul]; omega
    have h3 : (⟨2 + p * 2 ^ p + i.val, by omega⟩ :
        Fin ((2 + (p + 1) * 2 ^ p) + (1 + (w - 1)))) =
        Fin.castAdd (1 + (w - 1)) (Fin.natAdd 2 ⟨p * 2 ^ p + i.val, hi2⟩) := by
      apply Fin.ext; simp only [Fin.val_castAdd, Fin.val_natAdd]; omega
    rw [h1, Function.comp_apply, Fin.addCases_right, Fin.append_right, Function.comp_apply,
      Fin.addCases_right, h3, Fin.append_left, Function.comp_id, Fin.append_right]
    exact hsRoot i

/-- Explicit `n`-output windowed truncated Markov–Fischer inverter `INV_{n, [t₁, t₂)}` over
`Boolean.signature` (with constants), shortcutting the boundary slices `(0, 1)` and `(n, n + 1)`
to a single constant gate (`0` binary gates, `0` `NOT` gates). -/
def windowedInverter (n t₁ t₂ : ℕ) : Circuit signature n n :=
  if n = 0 then
    Circuit.id signature n
  else if t₂ - t₁ = 1 ∧ t₁ = 0 then
    (Circuit.wiring signature fun _ => (0 : Fin 1)).comp
      ((constGate true).comp (Circuit.wiring signature Fin.elim0))
  else if t₂ - t₁ = 1 ∧ t₁ = n then
    (Circuit.wiring signature fun _ => (0 : Fin 1)).comp
      ((constGate false).comp (Circuit.wiring signature Fin.elim0))
  else
    (windowedInverterBundle n t₁ t₂).comapOutputs fun i =>
      ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_trans (Nat.le_add_right n 2) (Nat.le_add_right _ _))⟩

/-- Full specification of `windowedInverter`: exact `Nat.clog 2 (t₂ - t₁)` `NOT` gates,
`O(n log² n)` binary gates, `size ≤ binaryCost + notCost + 2`, `O(log² n)` depth, and pointwise
inversion on `{x : BitString n | t₁ ≤ weight x ∧ weight x < t₂}`. -/
theorem windowedInverter_spec {n t₁ t₂ : ℕ} (ht₁ : t₁ < t₂) (ht₂ : t₂ ≤ n + 1) :
    let w := t₂ - t₁
    let k := Nat.clog 2 w
    let p := Nat.clog 2 n
    let P := 2 ^ p
    let c := windowedInverter n t₁ t₂
    c.program.cost notCost = k ∧
    c.program.cost binaryCost ≤
      (5 * P * p ^ 2 + 3 * P * p) / 2 + 6 * P + (w - 1) * (k + 3) ∧
    c.size ≤ c.program.cost binaryCost + k + 2 ∧
    c.depth ≤ p ^ 2 + 2 * p + k * (k + 7) / 2 + 1 ∧
    ∀ x : BitString n, t₁ ≤ weight x → weight x < t₂ →
      ∀ i : Fin n, c.eval interpretation x i = !(x i) := by
  unfold windowedInverter
  split_ifs with hn h0 h1
  · subst hn
    have hw : t₂ - t₁ = 1 := by omega
    refine ⟨by simp [hw], by simp, by simp, by simp, fun _ _ _ i => i.elim0⟩
  · rcases h0 with ⟨hw, rfl⟩
    refine ⟨by simp [hw, cost_constGate], by simp [cost_constGate],
      by simp [constGate],
      (depth_wiring_comp_le _ _).trans ((depth_comp_wiring_le _ _).trans
        (by rw [depth_constGate]; omega)),
      fun x _ hhi i => ?_⟩
    have hx0 : weight x = 0 := by omega
    have hxi : x i = false := by
      by_contra h
      have ht : x i = true := by cases hx : x i <;> simp_all
      have : 0 < weight x := Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, ht⟩⟩
      omega
    simp [eval_constGate, hxi]
  · rcases h1 with ⟨hw, rfl⟩
    refine ⟨by simp [hw, cost_constGate], by simp [cost_constGate],
      by simp [constGate],
      (depth_wiring_comp_le _ _).trans ((depth_comp_wiring_le _ _).trans
        (by rw [depth_constGate]; omega)),
      fun x hlo _ i => ?_⟩
    have hxn : weight x = t₁ := le_antisymm (weight_le_length x) hlo
    have hxi : x i = true := by
      by_contra h
      have hf : x i = false := by cases hx : x i <;> simp_all
      have hcard := card_filter_eq_false_eq_card_sub_weight x
      rw [Fintype.card_fin, hxn, Nat.sub_self, Finset.card_eq_zero] at hcard
      exact (Finset.eq_empty_iff_forall_notMem.1 hcard) i
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, hf⟩)
    simp [eval_constGate, hxi]
  · obtain ⟨hnot, hbin, hsz, hd, hev, _, _⟩ := windowedInverterBundle_spec ht₁ ht₂
    refine ⟨hnot, hbin, by simpa only [Circuit.comapOutputs_size, Circuit.comapOutputs_program]
        using hsz.le, ?_, fun x hlo hhi i => hev x hlo hhi i⟩
    refine ((Circuit.depth_le_iff _).2 fun i => ?_).trans hd
    exact (windowedInverterBundle n t₁ t₂).outputDepths_le_depth ⟨i.val, by omega⟩

/-! ### Exact Markov pigeonhole sharpness and classical corollaries -/

private theorem trace_gate_castSucc_gate {σ : Signature} {n k : ℕ} {U : Type*}
    (I : Interpretation σ U) (q : Program σ n k) (line : Line σ n k)
    (x : Fin n → U) (j : Fin k) :
    (q.gate line).trace I x (.gate j.castSucc) = q.trace I x (.gate j) :=
  Program.trace_gate_castSucc (interpretation := I) q line x (.gate j)

private theorem trace_mono_of_not_eq {n g : ℕ} (p : Program signature n g)
    {x y : BitString n} (hxy : ∀ i : Fin n, x i = true → y i = true)
    (hnot : ∀ j : Fin g, (p.lines j).op = .not →
      p.trace interpretation x (.gate j) = p.trace interpretation y (.gate j))
    (w : Wire n g) :
    p.trace interpretation x w = true → p.trace interpretation y w = true := by
  induction p with
  | empty =>
    cases w with
    | input i => exact hxy i
    | gate j => exact j.elim0
  | @gate k q line ih =>
    have hnotq : ∀ j : Fin k, (q.lines j).op = .not →
        q.trace interpretation x (.gate j) = q.trace interpretation y (.gate j) := by
      intro j hj
      have := hnot j.castSucc (by rw [Program.lines_gate_castSucc]; exact hj)
      rwa [trace_gate_castSucc_gate, trace_gate_castSucc_gate] at this
    cases w with
    | input i => simpa only [Program.trace_input] using hxy i
    | gate j =>
      induction j using Fin.lastCases with
      | cast j' =>
        rw [trace_gate_castSucc_gate, trace_gate_castSucc_gate]
        exact ih hnotq (.gate j')
      | last =>
        intro hx
        rcases line with ⟨op, ws⟩
        cases op with
        | const b =>
          simpa only [Program.trace_gate_last, interpretation] using hx
        | not =>
          have heq := hnot (Fin.last k) (by simp [Program.lines_gate_last])
          rwa [← heq]
        | and =>
          simp only [Program.trace_gate_last, interpretation, Bool.and_eq_true] at hx ⊢
          exact ⟨ih hnotq (ws 0) hx.1, ih hnotq (ws 1) hx.2⟩
        | or =>
          simp only [Program.trace_gate_last, interpretation, Bool.or_eq_true] at hx ⊢
          exact hx.elim (fun h => Or.inl (ih hnotq (ws 0) h))
            (fun h => Or.inr (ih hnotq (ws 1) h))

/-- Weight of the length-`k` true prefix indicator on `Fin n`. -/
private theorem weight_prefix (n k : ℕ) (hk : k ≤ n) :
    weight (fun i : Fin n => decide (i.val < k)) = k := by
  unfold weight
  refine (Finset.card_bij (fun (i : Fin n) hi => (⟨i.val, by
      simpa using (Finset.mem_filter.1 hi).2⟩ : Fin k))
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => Fin.ext (by simpa only [Fin.mk.injEq] using h))
    (fun j _ => ⟨⟨j.val, by omega⟩, by simp [j.isLt], Fin.ext rfl⟩)).trans (by simp)

/-- **Markov pigeonhole lower bound along a monotone chain** [Markov1958]: if every strictly ordered
pair `a < b` on a pointwise-increasing `w`-element chain drops from `true` to `false` on some output
coordinate of `c`, then `Nat.clog 2 w ≤ c.program.cost notCost`. -/
theorem clog_le_notCost_of_chain_drop {n m w : ℕ} (c : Circuit signature n m)
    (chain : Fin w → BitString n)
    (hmono : ∀ a b : Fin w, a.val < b.val → ∀ i : Fin n, chain a i = true → chain b i = true)
    (hdrop : ∀ a b : Fin w, a.val < b.val →
      ∃ j : Fin m, c.eval interpretation (chain a) j = true ∧
        c.eval interpretation (chain b) j = false) :
    Nat.clog 2 w ≤ c.program.cost notCost := by
  by_contra hlt
  push Not at hlt
  let notGates : Finset (Fin c.size) := {j | (c.program.lines j).op = .not}
  have hcard_not : notGates.card = c.program.cost notCost := by
    rw [Program.cost_eq_sum, Finset.card_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    cases (c.program.lines j).op <;> simp
  have hpow : 2 ^ notGates.card < w := hcard_not ▸ Nat.pow_lt_of_lt_clog hlt
  let sig : Fin w → (notGates → Bool) := fun r j =>
    c.program.trace interpretation (chain r) (.gate j.val)
  have hcard : Fintype.card (notGates → Bool) < Fintype.card (Fin w) := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, Fintype.card_fin]
    exact hpow
  obtain ⟨p, q, hpq, hsig⟩ := Fintype.exists_ne_map_eq_of_card_lt sig hcard
  have ⟨a, b, hab, hsig_ab⟩ : ∃ a b : Fin w, a.val < b.val ∧ sig a = sig b := by
    by_cases h : p.val < q.val
    · exact ⟨p, q, h, hsig⟩
    · exact ⟨q, p, by have := Fin.val_ne_of_ne hpq; omega, hsig.symm⟩
  have hnot_eq : ∀ j : Fin c.size, (c.program.lines j).op = .not →
      c.program.trace interpretation (chain a) (.gate j) =
        c.program.trace interpretation (chain b) (.gate j) := fun j hj =>
    congrFun hsig_ab ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩⟩
  obtain ⟨j₀, heva, hevb⟩ := hdrop a b hab
  have hmt := trace_mono_of_not_eq c.program (hmono a b hab) hnot_eq (c.outputs j₀) heva
  change c.eval interpretation (chain b) j₀ = true at hmt
  rw [hevb] at hmt
  cases hmt

/-- **Markov pigeonhole sharpness** [Markov1958]: every canonical `Circuit Boolean.signature n n`
inverting all coordinates on `{x : BitString n | t₁ ≤ weight x ∧ weight x < t₂}` uses at least
`Nat.clog 2 (t₂ - t₁)` negation gates. -/
theorem clog_le_notCost_of_invertsOn {n t₁ t₂ : ℕ} (ht₁ : t₁ < t₂) (ht₂ : t₂ ≤ n + 1)
    (c : Circuit signature n n)
    (hinv : ∀ x : BitString n, t₁ ≤ weight x → weight x < t₂ →
      ∀ i : Fin n, c.eval interpretation x i = !(x i)) :
    Nat.clog 2 (t₂ - t₁) ≤ c.program.cost notCost := by
  let chain : Fin (t₂ - t₁) → BitString n := fun r i => decide (i.val < t₁ + r.val)
  refine clog_le_notCost_of_chain_drop c chain (fun a b hab i hi => ?_) (fun a b hab => ?_)
  · simp only [chain, decide_eq_true_eq] at hi ⊢; omega
  · refine ⟨⟨t₁ + a.val, by omega⟩, ?_, ?_⟩
    · have hwa : weight (chain a) = t₁ + a.val := weight_prefix n _ (by omega)
      rw [hinv (chain a) (by omega) (by omega)]; simp [chain]
    · have hwb : weight (chain b) = t₁ + b.val := weight_prefix n _ (by omega)
      rw [hinv (chain b) (by omega) (by omega)]; simp [chain, hab]

/-- **Berkowitz (1982) single-slice recovery** [Berkowitz1982]: over `Boolean.signature` (with
constants), `windowedInverter n t₁ (t₁ + 1)` inverts all inputs of a fixed Hamming weight `t₁ ≤ n`
and uses `0` `NOT` gates. -/
theorem berkowitz_slice_inverter {n t₁ : ℕ} (ht₁ : t₁ ≤ n) :
    let c := windowedInverter n t₁ (t₁ + 1)
    c.program.cost notCost = 0 ∧
    ∀ x : BitString n, weight x = t₁ → ∀ i : Fin n, c.eval interpretation x i = !(x i) := by
  have h := windowedInverter_spec (n := n) (t₁ := t₁) (t₂ := t₁ + 1) (by omega) (by omega)
  refine ⟨by simpa using h.1, fun x hx i => h.2.2.2.2 x (by omega) (by omega) i⟩

/-- **Constant-free boundary caveat:** over the strictly constant-free De Morgan basis
`Boolean.DeMorgan.signature` (`{∧, ∨, ¬}` with no constants), every `0`-`NOT` program maps any
constant vector `fun _ => b` to `b`, so inverting `0^n` or `1^n` (`n ≥ 1`) requires at least `1`
`NOT` gate (unlike `berkowitz_slice_inverter`, which uses `.const` at `t₁ = 0` and `t₁ = n`). -/
theorem one_le_deMorgan_notCost_of_inverts_const {n : ℕ} (hn : 1 ≤ n) (b : Bool)
    (c : Circuit DeMorgan.signature n n)
    (hinv : ∀ i : Fin n, c.eval DeMorgan.interpretation (fun _ => b) i = !b) :
    1 ≤ c.program.cost (notCost ∘ DeMorgan.toBoolean) := by
  by_contra hlt
  have h0 : c.program.cost (notCost ∘ DeMorgan.toBoolean) = 0 := by omega
  have hconst : ∀ {g : ℕ} (p : Program DeMorgan.signature n g),
      p.cost (notCost ∘ DeMorgan.toBoolean) = 0 →
      ∀ w : Wire n g, p.trace DeMorgan.interpretation (fun _ => b) w = b := by
    intro g p hp w
    induction p with
    | empty =>
      cases w with
      | input _ => rfl
      | gate j => exact j.elim0
    | gate q line ih =>
      rw [Program.cost_gate] at hp
      cases w with
      | input _ => rfl
      | gate j =>
        induction j using Fin.lastCases with
        | cast j' =>
          rw [trace_gate_castSucc_gate]
          exact ih (by omega) (.gate j')
        | last =>
          rcases line with ⟨op, ws⟩
          cases op with
          | not =>
            change q.cost (notCost ∘ DeMorgan.toBoolean) + notCost .not = 0 at hp
            rw [notCost_not] at hp; omega
          | and =>
            simp only [Program.trace_gate_last, DeMorgan.interpretation,
              ih (by omega) (ws 0), ih (by omega) (ws 1), Bool.and_self]
          | or =>
            simp only [Program.trace_gate_last, DeMorgan.interpretation,
              ih (by omega) (ws 0), ih (by omega) (ws 1), Bool.or_self]
  have h := hconst c.program h0 (c.outputs ⟨0, hn⟩)
  change c.eval DeMorgan.interpretation (fun _ => b) ⟨0, hn⟩ = b at h
  rw [hinv ⟨0, hn⟩] at h
  cases b <;> cases h

/-- **Full negation-limited inverter** (`windowedInverter n 0 (n + 1)`): inverts every `n`-bit
string using exactly `Nat.clog 2 (n + 1)` `NOT` gates (achieving the optimal bound of
[Markov1958]), together with `O(n log² n)` binary gates and `O(log² n)` depth from this
formalization's monotone Batcher sorting-network construction [Batcher1968]. This improves on the
quadratic-size inverter of [Fischer1975] and matches the `O(n log² n)`-size, `O(log² n)`-depth
Batcher-based construction of Tanaka–Nishino (STOC 1994); the journal version
[BealsNishinoTanaka1998] further achieves `O(n log n)` size and `O(log n)` depth via AKS sorting
networks. -/
theorem markovFischer_inverter (n : ℕ) :
    let k := Nat.clog 2 (n + 1)
    let p := Nat.clog 2 n
    let P := 2 ^ p
    let c := windowedInverter n 0 (n + 1)
    c.program.cost notCost = k ∧
    c.program.cost binaryCost ≤ (5 * P * p ^ 2 + 3 * P * p) / 2 + 6 * P + n * (k + 3) ∧
    c.size ≤ c.program.cost binaryCost + k + 2 ∧
    c.depth ≤ p ^ 2 + 2 * p + k * (k + 7) / 2 + 1 ∧
    c.Computes interpretation (fun x i => !(x i)) := by
  have h := windowedInverter_spec (n := n) (t₁ := 0) (t₂ := n + 1) (by omega) le_rfl
  refine ⟨by simpa using h.1, by simpa using h.2.1, by simpa using h.2.2.1,
    by simpa using h.2.2.2.1, fun x => funext fun i =>
      h.2.2.2.2 x (Nat.zero_le _) (Nat.lt_succ_of_le (weight_le_length x)) i⟩

end Cslib.Circuits.Boolean.MarkovFischer
