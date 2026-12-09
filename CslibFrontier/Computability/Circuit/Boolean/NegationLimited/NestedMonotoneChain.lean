/-
Copyright (c) 2026 Michael Amir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Circuit.Boolean.Basic
public import Cslib.Computability.Circuit.Composition
public import Cslib.Computability.Circuit.Depth
public import Cslib.Computability.Circuit.Simulation
public import CslibFrontier.Computability.Circuit.Boolean.NotCost
public import CslibFrontier.Computability.Circuit.CompositionDepth
public import CslibFrontier.Computability.Circuit.Monotone.Basic
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Probability.FinDist
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Rat.Defs
import Mathlib.Combinatorics.SetFamily.FourFunctions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Nested monotone chain compiler for negation-limited Boolean circuits

Every Boolean circuit `c` over the De Morgan basis (`Cslib.Circuits.Boolean.signature`) of gate
size `S`, output depth `d`, and `t` NOT gates compiles recursively into a nested antitone chain of
`2 ^ t + 1` monotone circuits (`Cslib.Circuits.Monotone.signature`),
`true ≡ U 0 ≥ U 1 ≥ ... ≥ U (2 ^ t) ≡ false`, together with `2 ^ t` monotone branch circuits `M k`
(size `≤ S`, depth `≤ d`). For `t ≥ 1`, every chain circuit `U k` has size `≤ t * (S + 1) - 1` and
depth `≤ d + t`. Forming `P k = M k ∧ U k` (with `P 0 = M 0`) and `Q k = M k ∧ U (k + 1)` yields
monotone circuits of size `≤ (t + 1) * S + t` and depth `≤ d + t + 1` satisfying the exact
pointwise alternating-difference identity

`c(x) = ∑ k : Fin (2 ^ t), P k (x) - ∑ k : Fin (2 ^ t - 1), Q k (x)`

over `ℤ` and `ℚ` (`NestedMonotoneChain.eval_eq_sub_int`, `NestedMonotoneChain.eval_eq_sub_rat`).

This refines the alternating monotone decompositions of [Markov1957] and
[BlaisCanonneOliveiraServedioTan2015] (see also [Fischer1975], [SanthaWilson1993], [Jukna2012])
with explicit DAG size `(t + 1) * S + t` and depth `d + t + 1`. For any stochastically dominated
pair of exact rational finite distributions `D₀ ⪯_{st} D₁` (`StochDom`), if every monotone circuit
of size `≤ (t + 1) * S + t` and depth `≤ d + t + 1` has distinguishing advantage at most `δ`, then

`-((2 : ℚ) ^ t - 1) * δ ≤ D₁.probBool (evalBool c) - D₀.probBool (evalBool c) ≤ (2 : ℚ) ^ t * δ`

(`stochDom_advantage_bounds`). The explicit DAG-size/depth compiler refinement and the asymmetric
`+2 ^ t` / `-(2 ^ t - 1)` bound saving one full NOT gate relative to the `(2 ^ (t + 1) - 1) * δ`
factor of [Rossman2015] without Holley coupling are original results in this repository. Combined
with Mathlib's Fortuin–Kasteleyn–Ginibre inequality
(`Mathlib.Combinatorics.SetFamily.FourFunctions`, `fkg`), the same identity bounds agreement with
any balanced monotone function (`fkg_of_satisfiesFKG`, `fkg_agreeProb_bounds`,
`prodDist_agreeProb_bounds`). Rational finite distributions reuse the canonical
`Cslib.Probability.FinDist ℚ` API.

Finally, on `t + 1` uniform Boolean inputs (`uniformDist`), `alternatingDiff_pos_cov_sharp` and
`alternatingDiff_neg_cov_sharp` exhibit explicit monotone families `(sharpPosP, sharpPosQ)` and
`(sharpNegP, sharpNegQ)` witnessing exact sharpness of the **abstract component-wise
`(2 ^ t, 2 ^ t - 1)` alternating-monotone-difference covariance inequality** (`+2 ^ t` and
`-(2 ^ t - 1)`). Because `dictator0 t` uses `0` NOT gates and `sharpNegFn t` uses `1` NOT gate for
every `t`, these do not claim tightness of `compileNestedChain t c` over general `t`-NOT circuits.

## Main definitions

* `Cslib.Circuits.Boolean.NegationLimited.evalBool`,
  `Cslib.Circuits.Boolean.NegationLimited.evalMono`: single-output circuit evaluation.
* `Cslib.Circuits.Boolean.NegationLimited.boolToInt`,
  `Cslib.Circuits.Boolean.NegationLimited.boolToRat`: `{0, 1}` indicators of a Boolean.
* `Cslib.Circuits.Boolean.NegationLimited.EarliestNotSplit`,
  `Cslib.Circuits.Boolean.NegationLimited.splitEarliestNot`: isolating the topologically earliest
  NOT gate of a Boolean program.
* `Cslib.Circuits.Boolean.NegationLimited.NestedMonotoneChain`,
  `Cslib.Circuits.Boolean.NegationLimited.compileNestedChain`: the recursive nested monotone chain
  compiler.
* `Cslib.Circuits.Boolean.NegationLimited.StochDom`,
  `Cslib.Circuits.Boolean.NegationLimited.SatisfiesFKG`,
  `Cslib.Circuits.Boolean.NegationLimited.PositivelyAssociated`,
  `Cslib.Circuits.Boolean.NegationLimited.prodDist`,
  `Cslib.Circuits.Boolean.NegationLimited.uniformDist`: stochastic dominance, FKG lattice
  condition, and product/uniform laws over `Cslib.Probability.FinDist ℚ`.
* `Cslib.Circuits.Boolean.NegationLimited.sharpPosP`,
  `Cslib.Circuits.Boolean.NegationLimited.sharpPosQ`,
  `Cslib.Circuits.Boolean.NegationLimited.sharpNegP`,
  `Cslib.Circuits.Boolean.NegationLimited.sharpNegQ`: exact component-wise alternating-difference
  sharpness families on `t + 1` uniform bits.

## Main results

* `Cslib.Circuits.Boolean.NegationLimited.compileNestedChain_chain_size_le`: each chain node has
  size `≤ t * (c.size + 1) - 1` when `1 ≤ t` and `1 ≤ c.size`.
* `Cslib.Circuits.Boolean.NegationLimited.compileNestedChain_posTerm_size_le`,
  `Cslib.Circuits.Boolean.NegationLimited.compileNestedChain_negTerm_size_le`: each `P k`, `Q k`
  has size `≤ (t + 1) * c.size + t`.
* `Cslib.Circuits.Boolean.NegationLimited.compileNestedChain_posTerm_depth_le`,
  `Cslib.Circuits.Boolean.NegationLimited.compileNestedChain_negTerm_depth_le`: each `P k`, `Q k`
  has depth `≤ c.depth + t + 1`.
* `Cslib.Circuits.Boolean.NegationLimited.compileNestedChain_eval_eq_sub_int`,
  `Cslib.Circuits.Boolean.NegationLimited.compileNestedChain_eval_eq_sub_rat`: exact pointwise
  alternating monotone difference identity.
* `Cslib.Circuits.Boolean.NegationLimited.stochDom_advantage_bounds`,
  `Cslib.Circuits.Boolean.NegationLimited.stochDom_balancedMixture_bounds`: sharp asymmetric
  `+2 ^ t` / `-(2 ^ t - 1)` correlation bounds under stochastic dominance.
* `Cslib.Circuits.Boolean.NegationLimited.fkg_of_satisfiesFKG`,
  `Cslib.Circuits.Boolean.NegationLimited.fkg_agreeProb_bounds`,
  `Cslib.Circuits.Boolean.NegationLimited.prodDist_agreeProb_bounds`: FKG positive association
  (via Mathlib `fkg`) and product-measure agreement bounds.
* `Cslib.Circuits.Boolean.NegationLimited.alternatingDiff_pos_cov_sharp`,
  `Cslib.Circuits.Boolean.NegationLimited.alternatingDiff_neg_cov_sharp`: bundled component-wise
  sharpness witnesses for the abstract `(2 ^ t, 2 ^ t - 1)` alternating-monotone-difference
  covariance bound on `t + 1` uniform bits.

## References

* [E. Blais, C. L. Canonne, I. C. Oliveira, R. A. Servedio, L.-Y. Tan, *Learning Circuits with Few
  Negations*][BlaisCanonneOliveiraServedioTan2015]
* [M. J. Fischer, *The Complexity of Negation-Limited Networks — A Brief Survey*][Fischer1975]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*][Jukna2012]
* [A. A. Markov, *On the Inversion Complexity of a System of Functions*][Markov1957]
* [B. Rossman, *Correlation Bounds Against Monotone NC¹*][Rossman2015]
* [M. Santha, C. B. Wilson, *Limiting Negations in Constant Depth Circuits*][SanthaWilson1993]
-/

public section

namespace Cslib.Circuits.Boolean.NegationLimited

open Cslib.Circuits Cslib.Probability
open scoped BigOperators

/-! ### Indicators and NOT-gate counts -/

/-- `{0, 1}` integer indicator of a Boolean value. -/
@[expose] def boolToInt (b : Bool) : ℤ :=
  if b then 1 else 0

/-- `{0, 1}` rational indicator of a Boolean value. -/
@[expose] def boolToRat (b : Bool) : ℚ :=
  if b then 1 else 0

@[simp] theorem boolToInt_false : boolToInt false = 0 := rfl
@[simp] theorem boolToInt_true : boolToInt true = 1 := rfl
@[simp] theorem boolToRat_false : boolToRat false = 0 := rfl
@[simp] theorem boolToRat_true : boolToRat true = 1 := rfl

theorem boolToRat_eq_intCast (b : Bool) : boolToRat b = (boolToInt b : ℚ) := by
  cases b <;> rfl

theorem boolToRat_nonneg (b : Bool) : 0 ≤ boolToRat b := by
  cases b <;> norm_num

theorem boolToRat_le_one (b : Bool) : boolToRat b ≤ 1 := by
  cases b <;> norm_num

theorem boolToRat_mono {a b : Bool} (h : a ≤ b) : boolToRat a ≤ boolToRat b := by
  cases a <;> cases b
  · exact le_rfl
  · norm_num
  · exact Bool.noConfusion (Bool.le_iff_imp.mp h rfl)
  · exact le_rfl

/-- Single-output evaluation of a De Morgan Boolean circuit. -/
@[expose] def evalBool {n : ℕ} (c : Circuit Boolean.signature n 1) (x : BitString n) : Bool :=
  c.eval Boolean.interpretation x 0

/-- Single-output evaluation of a monotone Boolean circuit. -/
@[expose] def evalMono {n : ℕ} (c : Circuit Monotone.signature n 1) (x : BitString n) : Bool :=
  c.eval Monotone.interpretation x 0

/-! ### Basic monotone circuit combinators -/

/-- Every wire trace of a monotone program is monotone in the Boolean input vector. -/
private theorem monotone_trace_mono {n g : ℕ} (p : Program Monotone.signature n g)
    (w : Wire n g) : Monotone (fun x : BitString n => p.trace Monotone.interpretation x w) := by
  induction p with
  | empty =>
    intro x y hxy
    cases w with
    | input i => exact hxy i
    | gate j => exact j.elim0
  | gate p line ih =>
    intro x y hxy
    cases w with
    | input i => exact hxy i
    | gate j =>
      refine Fin.lastCases ?_ (fun j => ?_) j
      · simp only [Program.trace, Wire.elim_gate, Program.eval_gate_last, Line.eval]
        exact Monotone.interpretation_mono line.op fun k => ih (line.wires k) hxy
      · simpa only [Program.trace, Wire.elim_gate, Program.eval_gate_castSucc] using
          ih (.gate j) hxy

/-- Every single-output monotone circuit computes a monotone Boolean function. -/
theorem monotone_evalMono {n : ℕ} (c : Circuit Monotone.signature n 1) :
    Monotone (evalMono c) :=
  monotone_trace_mono c.program (c.outputs 0)

/-- Single-gate constant monotone circuit (`size = 1`, `depth = 1`). -/
def constMono (n : ℕ) (b : Bool) : Circuit Monotone.signature n 1 where
  size := 1
  program := Program.empty.gate ⟨.const b, Fin.elim0⟩
  outputs _ := .gate ⟨0, Nat.zero_lt_one⟩

@[simp] theorem size_constMono (n : ℕ) (b : Bool) : (constMono n b).size = 1 := by
  unfold constMono; rfl

@[simp] theorem depth_constMono (n : ℕ) (b : Bool) : (constMono n b).depth = 1 := by
  unfold constMono; rfl

@[simp] theorem evalMono_constMono (n : ℕ) (b : Bool) (x : BitString n) :
    evalMono (constMono n b) x = b := by
  unfold evalMono constMono; rfl

/-- Zero-gate variable-projection monotone circuit (`size = 0`, `depth = 0`). -/
private def varMono (n : ℕ) (i : Fin n) : Circuit Monotone.signature n 1 where
  size := 0
  program := Program.empty
  outputs _ := .input i

@[simp] private theorem size_varMono (n : ℕ) (i : Fin n) : (varMono n i).size = 0 := rfl

@[simp] private theorem depth_varMono (n : ℕ) (i : Fin n) : (varMono n i).depth = 0 := rfl

@[simp] private theorem evalMono_varMono (n : ℕ) (i : Fin n) (x : BitString n) :
    evalMono (varMono n i) x = x i := rfl

/-- Combine two single-output monotone circuits with a binary monotone gate (`and` or `or`),
adding one gate and increasing depth by at most one. -/
private def binMono {n : ℕ} (op : Monotone.Op) (har : Monotone.signature.Arity op = 2)
    (c d : Circuit Monotone.signature n 1) : Circuit Monotone.signature n 1 :=
  let cd := c.append d
  let wires : Fin (Monotone.signature.Arity op) → Wire n cd.size := fun k =>
    if (har ▸ k : Fin 2) = 0 then cd.outputs ⟨0, by decide⟩ else cd.outputs ⟨1, by decide⟩
  ⟨cd.program.gate ⟨op, wires⟩, fun _ => .gate (Fin.last cd.size)⟩

/-- Conjunction of two single-output monotone circuits. -/
private def andMono {n : ℕ} (c d : Circuit Monotone.signature n 1) :
    Circuit Monotone.signature n 1 :=
  binMono .and rfl c d

/-- Disjunction of two single-output monotone circuits. -/
private def orMono {n : ℕ} (c d : Circuit Monotone.signature n 1) :
    Circuit Monotone.signature n 1 :=
  binMono .or rfl c d

@[simp] private theorem size_andMono {n : ℕ} (c d : Circuit Monotone.signature n 1) :
    (andMono c d).size = c.size + d.size + 1 := rfl

@[simp] private theorem size_orMono {n : ℕ} (c d : Circuit Monotone.signature n 1) :
    (orMono c d).size = c.size + d.size + 1 := rfl

@[simp] private theorem evalMono_andMono {n : ℕ} (c d : Circuit Monotone.signature n 1)
    (x : BitString n) :
    evalMono (andMono c d) x = (evalMono c x && evalMono d x) := by
  have h0 : (c.append d).eval Monotone.interpretation x ⟨0, by decide⟩ = evalMono c x := by
    rw [Circuit.eval_append]
    exact Fin.append_left (c.eval Monotone.interpretation x) (d.eval Monotone.interpretation x) 0
  have h1 : (c.append d).eval Monotone.interpretation x ⟨1, by decide⟩ = evalMono d x := by
    rw [Circuit.eval_append]
    exact Fin.append_right (c.eval Monotone.interpretation x) (d.eval Monotone.interpretation x) 0
  simp only [evalMono, andMono, binMono, Circuit.eval, Program.trace, Wire.elim_gate,
    Program.eval_gate_last, Line.eval, Monotone.interpretation, Function.comp_apply, ↓reduceIte]
  have hne : (1 : Fin 2) ≠ 0 := by decide
  simp only [hne, ↓reduceIte]
  exact congrArg₂ (· && ·) h0 h1

@[simp] private theorem evalMono_orMono {n : ℕ} (c d : Circuit Monotone.signature n 1)
    (x : BitString n) :
    evalMono (orMono c d) x = (evalMono c x || evalMono d x) := by
  have h0 : (c.append d).eval Monotone.interpretation x ⟨0, by decide⟩ = evalMono c x := by
    rw [Circuit.eval_append]
    exact Fin.append_left (c.eval Monotone.interpretation x) (d.eval Monotone.interpretation x) 0
  have h1 : (c.append d).eval Monotone.interpretation x ⟨1, by decide⟩ = evalMono d x := by
    rw [Circuit.eval_append]
    exact Fin.append_right (c.eval Monotone.interpretation x) (d.eval Monotone.interpretation x) 0
  simp only [evalMono, orMono, binMono, Circuit.eval, Program.trace, Wire.elim_gate,
    Program.eval_gate_last, Line.eval, Monotone.interpretation, Function.comp_apply, ↓reduceIte]
  have hne : (1 : Fin 2) ≠ 0 := by decide
  simp only [hne, ↓reduceIte]
  exact congrArg₂ (· || ·) h0 h1

private theorem depth_binMono_le {n : ℕ} (op : Monotone.Op)
    (har : Monotone.signature.Arity op = 2) (c d : Circuit Monotone.signature n 1) :
    (binMono op har c d).depth ≤ max c.depth d.depth + 1 := by
  refine (Circuit.depth_le_iff _).mpr fun _ => ?_
  change ((c.append d).program.gate _).depths (Fin.last (c.append d).size) ≤ _
  rw [Program.depths_gate_last, Line.depth_le_add_one_iff]
  intro j
  have hcd := Circuit.depth_append_le c d
  dsimp only
  split_ifs
  · exact (Circuit.outputDepths_le_depth (c.append d) ⟨0, by decide⟩).trans hcd
  · exact (Circuit.outputDepths_le_depth (c.append d) ⟨1, by decide⟩).trans hcd

private theorem depth_andMono_le {n : ℕ} (c d : Circuit Monotone.signature n 1) :
    (andMono c d).depth ≤ max c.depth d.depth + 1 :=
  depth_binMono_le .and rfl c d

private theorem depth_orMono_le {n : ℕ} (c d : Circuit Monotone.signature n 1) :
    (orMono c d).depth ≤ max c.depth d.depth + 1 :=
  depth_binMono_le .or rfl c d

/-! ### Converting NOT-free De Morgan programs to monotone programs -/

/-- Convert a single NOT-free De Morgan line into a monotone line. -/
private def toMonotoneLine {n g : ℕ} :
    (line : Line Boolean.signature n g) → notCost line.op = 0 → Line Monotone.signature n g
  | ⟨.const b, _⟩, _ => ⟨.const b, Fin.elim0⟩
  | ⟨.and, wires⟩, _ => ⟨.and, wires⟩
  | ⟨.or, wires⟩, _ => ⟨.or, wires⟩
  | ⟨.not, _⟩, h => absurd h (by simp [notCost])

/-- Convert a NOT-free De Morgan program into a monotone program of identical gate count. -/
def toMonotoneProgram {n g : ℕ} :
    (p : Program Boolean.signature n g) → p.cost notCost = 0 → Program Monotone.signature n g
  | .empty, _ => .empty
  | .gate p line, h =>
    have hp : p.cost notCost = 0 := by rw [Program.cost_gate] at h; omega
    have hl : notCost line.op = 0 := by rw [Program.cost_gate] at h; omega
    (toMonotoneProgram p hp).gate (toMonotoneLine line hl)

/-- Convert a NOT-free De Morgan circuit into a monotone circuit of identical size. -/
def toMonotoneCircuit {n m : ℕ} (c : Circuit Boolean.signature n m) (h : c.notCount = 0) :
    Circuit Monotone.signature n m where
  size := c.size
  program := toMonotoneProgram c.program h
  outputs := c.outputs

@[simp] theorem size_toMonotoneCircuit {n m : ℕ} (c : Circuit Boolean.signature n m)
    (h : c.notCount = 0) : (toMonotoneCircuit c h).size = c.size := by
  unfold toMonotoneCircuit; rfl

theorem trace_toMonotoneProgram {n g : ℕ} (p : Program Boolean.signature n g)
    (h : p.cost notCost = 0) (x : BitString n) (w : Wire n g) :
    (toMonotoneProgram p h).trace Monotone.interpretation x w =
      p.trace Boolean.interpretation x w := by
  induction p with
  | empty => cases w with
    | input _ => rfl
    | gate j => exact j.elim0
  | gate p line ih =>
    have hp : p.cost notCost = 0 := by rw [Program.cost_gate] at h; omega
    have hl : notCost line.op = 0 := by rw [Program.cost_gate] at h; omega
    cases w with
    | input _ => rfl
    | gate j =>
      refine Fin.lastCases ?_ (fun j => ?_) j
      · simp only [toMonotoneProgram, Program.trace, Wire.elim_gate, Program.eval_gate_last,
          Line.eval, toMonotoneLine]
        rcases line with ⟨op, wires⟩
        cases op with
        | const b => rfl
        | not => simp [notCost] at hl
        | and =>
          exact congrArg₂ (· && ·) (ih hp (wires 0)) (ih hp (wires 1))
        | or =>
          exact congrArg₂ (· || ·) (ih hp (wires 0)) (ih hp (wires 1))
      · simp only [toMonotoneProgram, Program.trace, Wire.elim_gate, Program.eval_gate_castSucc]
        exact ih hp (.gate j)

@[simp] theorem eval_toMonotoneCircuit {n m : ℕ} (c : Circuit Boolean.signature n m)
    (h : c.notCount = 0) (x : BitString n) :
    (toMonotoneCircuit c h).eval Monotone.interpretation x = c.eval Boolean.interpretation x := by
  funext o
  exact trace_toMonotoneProgram c.program h x (c.outputs o)

private theorem wireDepths_toMonotoneProgram {n g : ℕ} (p : Program Boolean.signature n g)
    (h : p.cost notCost = 0) (w : Wire n g) :
    (toMonotoneProgram p h).wireDepths w = p.wireDepths w := by
  induction p with
  | empty => cases w with
    | input _ => rfl
    | gate j => exact j.elim0
  | gate p line ih =>
    have hp : p.cost notCost = 0 := by rw [Program.cost_gate] at h; omega
    have hl : notCost line.op = 0 := by rw [Program.cost_gate] at h; omega
    cases w with
    | input _ => rfl
    | gate j =>
      refine Fin.lastCases ?_ (fun j => ?_) j
      · simp only [toMonotoneProgram, Program.wireDepths_gateWire, Program.depths_gate_last,
          Line.depth, toMonotoneLine]
        rcases line with ⟨op, wires⟩
        cases op with
        | const b => rfl
        | not => simp [notCost] at hl
        | and =>
          dsimp only
          simp only [Fin.foldl_succ_last, Fin.foldl_zero]
          exact congrArg Nat.succ (congrArg₂ max
            (congrArg (max 0) (ih hp (wires 0))) (ih hp (wires 1)))
        | or =>
          dsimp only
          simp only [Fin.foldl_succ_last, Fin.foldl_zero]
          exact congrArg Nat.succ (congrArg₂ max
            (congrArg (max 0) (ih hp (wires 0))) (ih hp (wires 1)))
      · simp only [toMonotoneProgram, Program.wireDepths_gateWire, Program.depths_gate_castSucc]
        exact ih hp (.gate j)

theorem depth_toMonotoneCircuit {n m : ℕ} (c : Circuit Boolean.signature n m)
    (h : c.notCount = 0) : (toMonotoneCircuit c h).depth = c.depth := by
  apply le_antisymm
  · refine (Circuit.depth_le_iff _).mpr fun o => ?_
    exact (wireDepths_toMonotoneProgram c.program h (c.outputs o)).trans_le
      (c.outputDepths_le_depth o)
  · refine (Circuit.depth_le_iff _).mpr fun o => ?_
    have hle := (toMonotoneCircuit c h).outputDepths_le_depth o
    exact (wireDepths_toMonotoneProgram c.program h (c.outputs o)).symm.trans_le hle

/-! ### Isolating the topologically earliest NOT gate -/

private theorem line_depth_mono {σ : Signature} {n g : ℕ} (line : Line σ n g)
    {d₁ d₂ : Wire n g → ℕ} (h : ∀ w, d₁ w ≤ d₂ w) :
    line.depth d₁ ≤ line.depth d₂ := by
  have hpos : 0 < line.depth d₂ := Line.depth_pos line d₂
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  rw [hk]
  exact (Line.depth_le_add_one_iff line d₁).mpr fun j =>
    (h _).trans ((Line.depth_le_add_one_iff line d₂).mp hk.le j)

/-- Result of isolating the topologically earliest `.not` gate of a Boolean program `p`: its gate
index, the monotone circuit computing its input wire `g₁`, and the two same-size programs obtained
by fixing the `.not` gate to `false` (when `g₁ = true`) or `true` (when `g₁ = false`). -/
structure EarliestNotSplit (n g : ℕ) where
  /-- Topological index of the earliest `.not` gate. -/
  gateIdx : Fin g
  /-- Monotone circuit computing the input wire `g₁` of the earliest `.not` gate. -/
  inputCircuit : Circuit Monotone.signature n 1
  /-- Program obtained by replacing the earliest `.not` gate with `.const false`. -/
  fixFalse : Program Boolean.signature n g
  /-- Program obtained by replacing the earliest `.not` gate with `.const true`. -/
  fixTrue : Program Boolean.signature n g

/-- Isolate the topologically earliest `.not` gate of any Boolean program with `0 < p.cost notCost`.
-/
def splitEarliestNot {n g : ℕ} :
    (p : Program Boolean.signature n g) → 0 < p.cost notCost → EarliestNotSplit n g
  | .empty, h => absurd h (by simp)
  | .gate p₀ line, h =>
    if h₀ : p₀.cost notCost = 0 then
      match line, h with
      | ⟨.not, wires⟩, _ =>
        { gateIdx := Fin.last _
          inputCircuit := ⟨toMonotoneProgram p₀ h₀, fun _ => wires 0⟩
          fixFalse := p₀.gate ⟨.const false, Fin.elim0⟩
          fixTrue := p₀.gate ⟨.const true, Fin.elim0⟩ }
      | ⟨.const _, _⟩, h => absurd h (by simp [Program.cost_gate, h₀])
      | ⟨.and, _⟩, h => absurd h (by simp [Program.cost_gate, h₀])
      | ⟨.or, _⟩, h => absurd h (by simp [Program.cost_gate, h₀])
    else
      let sp := splitEarliestNot p₀ (Nat.pos_of_ne_zero h₀)
      { gateIdx := sp.gateIdx.castSucc
        inputCircuit := sp.inputCircuit
        fixFalse := sp.fixFalse.gate line
        fixTrue := sp.fixTrue.gate line }

private theorem splitEarliestNot_input_size_lt {n g : ℕ} (p : Program Boolean.signature n g)
    (h : 0 < p.cost notCost) : (splitEarliestNot p h).inputCircuit.size < g := by
  induction p with
  | empty => simp at h
  | gate p₀ line ih =>
    simp only [splitEarliestNot]
    split_ifs with h₀
    · rcases line with ⟨op, wires⟩
      cases op with
      | not => exact Nat.lt_succ_self _
      | const _ | and | or => simp [Program.cost_gate, h₀] at h
    · exact Nat.lt_succ_of_lt (ih (Nat.pos_of_ne_zero h₀))

private theorem splitEarliestNot_input_depth_lt {n g : ℕ} (p : Program Boolean.signature n g)
    (h : 0 < p.cost notCost) :
    (splitEarliestNot p h).inputCircuit.depth < p.depths (splitEarliestNot p h).gateIdx := by
  induction p with
  | empty => simp at h
  | gate p₀ line ih =>
    simp only [splitEarliestNot]
    split_ifs with h₀
    · rcases line with ⟨op, wires⟩
      cases op with
      | not =>
        dsimp only
        rw [Program.depths_gate_last]
        have hd : (Circuit.mk (toMonotoneProgram p₀ h₀) (fun _ : Fin 1 => wires 0)).depth =
            p₀.wireDepths (wires 0) := by
          apply le_antisymm
          · refine (Circuit.depth_le_iff _).mpr fun _ => ?_
            change (toMonotoneProgram p₀ h₀).wireDepths (wires 0) ≤ _
            rw [wireDepths_toMonotoneProgram]
          · have hle := (Circuit.mk (toMonotoneProgram p₀ h₀)
              (fun _ : Fin 1 => wires 0)).outputDepths_le_depth 0
            change (toMonotoneProgram p₀ h₀).wireDepths (wires 0) ≤ _ at hle
            rw [wireDepths_toMonotoneProgram] at hle
            exact hle
        rw [hd]
        let lnot : Line Boolean.signature n _ := ⟨Boolean.Op.not, wires⟩
        have hpos := Line.depth_pos lnot p₀.wireDepths
        have hstep : lnot.depth p₀.wireDepths = (lnot.depth p₀.wireDepths - 1) + 1 := by omega
        have hlt := (Line.depth_le_add_one_iff lnot p₀.wireDepths).mp hstep.le 0
        change p₀.wireDepths (wires 0) ≤ lnot.depth p₀.wireDepths - 1 at hlt
        change p₀.wireDepths (wires 0) < lnot.depth p₀.wireDepths
        omega
      | const _ | and | or => simp [Program.cost_gate, h₀] at h
    · dsimp only
      rw [Program.depths_gate_castSucc]
      exact ih (Nat.pos_of_ne_zero h₀)

theorem splitEarliestNot_cost_fixFalse {n g : ℕ} (p : Program Boolean.signature n g)
    (h : 0 < p.cost notCost) :
    (splitEarliestNot p h).fixFalse.cost notCost = p.cost notCost - 1 := by
  induction p with
  | empty => simp at h
  | gate p₀ line ih =>
    simp only [splitEarliestNot]
    split_ifs with h₀
    · rcases line with ⟨op, wires⟩
      cases op with
      | not => simp [Program.cost_gate, h₀]
      | const _ | and | or => simp [Program.cost_gate, h₀] at h
    · dsimp only
      rw [Program.cost_gate, Program.cost_gate, ih (Nat.pos_of_ne_zero h₀)]
      omega

theorem splitEarliestNot_cost_fixTrue {n g : ℕ} (p : Program Boolean.signature n g)
    (h : 0 < p.cost notCost) :
    (splitEarliestNot p h).fixTrue.cost notCost = p.cost notCost - 1 := by
  induction p with
  | empty => simp at h
  | gate p₀ line ih =>
    simp only [splitEarliestNot]
    split_ifs with h₀
    · rcases line with ⟨op, wires⟩
      cases op with
      | not => simp [Program.cost_gate, h₀]
      | const _ | and | or => simp [Program.cost_gate, h₀] at h
    · dsimp only
      rw [Program.cost_gate, Program.cost_gate, ih (Nat.pos_of_ne_zero h₀)]
      omega

private theorem splitEarliestNot_wireDepths_fixFalse {n g : ℕ} (p : Program Boolean.signature n g)
    (h : 0 < p.cost notCost) (w : Wire n g) :
    (splitEarliestNot p h).fixFalse.wireDepths w ≤ p.wireDepths w := by
  induction p with
  | empty => simp at h
  | gate p₀ line ih =>
    simp only [splitEarliestNot]
    split_ifs with h₀
    · rcases line with ⟨op, wires⟩
      cases op with
      | not =>
        dsimp only
        cases w with
        | input _ => exact le_rfl
        | gate j =>
          refine Fin.lastCases ?_ (fun j => ?_) j
          · simp only [Program.wireDepths_gateWire, Program.depths_gate_last]
            exact Line.depth_pos _ _
          · simp only [Program.wireDepths_gateWire, Program.depths_gate_castSucc, le_refl]
      | const _ | and | or => simp [Program.cost_gate, h₀] at h
    · dsimp only
      cases w with
      | input _ => exact le_rfl
      | gate j =>
        refine Fin.lastCases ?_ (fun j => ?_) j
        · simp only [Program.wireDepths_gateWire, Program.depths_gate_last]
          exact line_depth_mono line (ih (Nat.pos_of_ne_zero h₀))
        · simp only [Program.wireDepths_gateWire, Program.depths_gate_castSucc]
          exact ih (Nat.pos_of_ne_zero h₀) (.gate j)

private theorem splitEarliestNot_wireDepths_fixTrue {n g : ℕ} (p : Program Boolean.signature n g)
    (h : 0 < p.cost notCost) (w : Wire n g) :
    (splitEarliestNot p h).fixTrue.wireDepths w ≤ p.wireDepths w := by
  induction p with
  | empty => simp at h
  | gate p₀ line ih =>
    simp only [splitEarliestNot]
    split_ifs with h₀
    · rcases line with ⟨op, wires⟩
      cases op with
      | not =>
        dsimp only
        cases w with
        | input _ => exact le_rfl
        | gate j =>
          refine Fin.lastCases ?_ (fun j => ?_) j
          · simp only [Program.wireDepths_gateWire, Program.depths_gate_last]
            exact Line.depth_pos _ _
          · simp only [Program.wireDepths_gateWire, Program.depths_gate_castSucc, le_refl]
      | const _ | and | or => simp [Program.cost_gate, h₀] at h
    · dsimp only
      cases w with
      | input _ => exact le_rfl
      | gate j =>
        refine Fin.lastCases ?_ (fun j => ?_) j
        · simp only [Program.wireDepths_gateWire, Program.depths_gate_last]
          exact line_depth_mono line (ih (Nat.pos_of_ne_zero h₀))
        · simp only [Program.wireDepths_gateWire, Program.depths_gate_castSucc]
          exact ih (Nat.pos_of_ne_zero h₀) (.gate j)

theorem splitEarliestNot_trace_fixFalse {n g : ℕ} (p : Program Boolean.signature n g)
    (h : 0 < p.cost notCost) (x : BitString n)
    (hx : evalMono (splitEarliestNot p h).inputCircuit x = true) (w : Wire n g) :
    (splitEarliestNot p h).fixFalse.trace Boolean.interpretation x w =
      p.trace Boolean.interpretation x w := by
  induction p with
  | empty => simp at h
  | gate p₀ line ih =>
    simp only [splitEarliestNot] at hx ⊢
    split_ifs at hx ⊢ with h₀
    · rcases line with ⟨op, wires⟩
      cases op with
      | not =>
        dsimp only at hx ⊢
        have hwire : p₀.trace Boolean.interpretation x (wires 0) = true := by
          rw [← trace_toMonotoneProgram p₀ h₀ x (wires 0)]
          exact hx
        cases w with
        | input _ => rfl
        | gate j =>
          refine Fin.lastCases ?_ (fun j => ?_) j
          · simp only [Program.trace, Wire.elim_gate, Program.eval_gate_last, Line.eval,
              Boolean.interpretation, Function.comp_apply]
            change false = !p₀.trace Boolean.interpretation x (wires 0)
            rw [hwire]
            rfl
          · simp only [Program.trace, Wire.elim_gate, Program.eval_gate_castSucc]
      | const _ | and | or => simp [Program.cost_gate, h₀] at h
    · dsimp only at hx ⊢
      cases w with
      | input _ => rfl
      | gate j =>
        refine Fin.lastCases ?_ (fun j => ?_) j
        · simp only [Program.trace, Wire.elim_gate, Program.eval_gate_last, Line.eval]
          congr 1
          funext k
          exact ih (Nat.pos_of_ne_zero h₀) hx (line.wires k)
        · simp only [Program.trace, Wire.elim_gate, Program.eval_gate_castSucc]
          exact ih (Nat.pos_of_ne_zero h₀) hx (.gate j)

theorem splitEarliestNot_trace_fixTrue {n g : ℕ} (p : Program Boolean.signature n g)
    (h : 0 < p.cost notCost) (x : BitString n)
    (hx : evalMono (splitEarliestNot p h).inputCircuit x = false) (w : Wire n g) :
    (splitEarliestNot p h).fixTrue.trace Boolean.interpretation x w =
      p.trace Boolean.interpretation x w := by
  induction p with
  | empty => simp at h
  | gate p₀ line ih =>
    simp only [splitEarliestNot] at hx ⊢
    split_ifs at hx ⊢ with h₀
    · rcases line with ⟨op, wires⟩
      cases op with
      | not =>
        dsimp only at hx ⊢
        have hwire : p₀.trace Boolean.interpretation x (wires 0) = false := by
          rw [← trace_toMonotoneProgram p₀ h₀ x (wires 0)]
          exact hx
        cases w with
        | input _ => rfl
        | gate j =>
          refine Fin.lastCases ?_ (fun j => ?_) j
          · simp only [Program.trace, Wire.elim_gate, Program.eval_gate_last, Line.eval,
              Boolean.interpretation, Function.comp_apply]
            change true = !p₀.trace Boolean.interpretation x (wires 0)
            rw [hwire]
            rfl
          · simp only [Program.trace, Wire.elim_gate, Program.eval_gate_castSucc]
      | const _ | and | or => simp [Program.cost_gate, h₀] at h
    · dsimp only at hx ⊢
      cases w with
      | input _ => rfl
      | gate j =>
        refine Fin.lastCases ?_ (fun j => ?_) j
        · simp only [Program.trace, Wire.elim_gate, Program.eval_gate_last, Line.eval]
          congr 1
          funext k
          exact ih (Nat.pos_of_ne_zero h₀) hx (line.wires k)
        · simp only [Program.trace, Wire.elim_gate, Program.eval_gate_castSucc]
          exact ih (Nat.pos_of_ne_zero h₀) hx (.gate j)

/-- Replacing a `.not` gate whose depth strictly exceeds a wire's depth leaves that wire's value
unchanged (eliminating disconnected or deeper-than-output NOT gates). -/
theorem splitEarliestNot_trace_fixFalse_of_depth_lt {n g : ℕ} (p : Program Boolean.signature n g)
    (h : 0 < p.cost notCost) (x : BitString n) (w : Wire n g)
    (hw : p.wireDepths w < p.depths (splitEarliestNot p h).gateIdx) :
    (splitEarliestNot p h).fixFalse.trace Boolean.interpretation x w =
      p.trace Boolean.interpretation x w := by
  induction p with
  | empty => simp at h
  | gate p₀ line ih =>
    simp only [splitEarliestNot] at hw ⊢
    split_ifs at hw ⊢ with h₀
    · rcases line with ⟨op, wires⟩
      cases op with
      | not =>
        dsimp only at hw ⊢
        cases w with
        | input _ => rfl
        | gate j =>
          revert hw
          refine Fin.lastCases ?_ (fun j => ?_) j <;> intro hw
          · simp only [Program.wireDepths_gateWire] at hw
            exact absurd hw (lt_irrefl _)
          · simp only [Program.trace, Wire.elim_gate, Program.eval_gate_castSucc]
      | const _ | and | or => simp [Program.cost_gate, h₀] at h
    · dsimp only at hw ⊢
      rw [Program.depths_gate_castSucc] at hw
      cases w with
      | input _ => rfl
      | gate j =>
        revert hw
        refine Fin.lastCases ?_ (fun j => ?_) j <;> intro hw
        · simp only [Program.wireDepths_gateWire, Program.depths_gate_last] at hw
          simp only [Program.trace, Wire.elim_gate, Program.eval_gate_last, Line.eval]
          congr 1
          funext k
          have hk : p₀.wireDepths (line.wires k) < line.depth p₀.wireDepths := by
            have hpos := Line.depth_pos line p₀.wireDepths
            have hstep : line.depth p₀.wireDepths = (line.depth p₀.wireDepths - 1) + 1 := by omega
            have hle := (Line.depth_le_add_one_iff line p₀.wireDepths).mp hstep.le k
            omega
          exact ih (Nat.pos_of_ne_zero h₀) (line.wires k) (hk.trans hw)
        · simp only [Program.wireDepths_gateWire, Program.depths_gate_castSucc] at hw
          simp only [Program.trace, Wire.elim_gate, Program.eval_gate_castSucc]
          exact ih (Nat.pos_of_ne_zero h₀) (.gate j) hw

/-! ### Recursive nested monotone chain compiler -/

/-- A nested antitone chain of `2 ^ t + 1` monotone circuits `U 0 ≥ U 1 ≥ ... ≥ U (2 ^ t)` together
with `2 ^ t` monotone branch circuits `M k`, generating the alternating monotone decomposition
`∑ k : Fin (2 ^ t), posTerm k - ∑ k : Fin (2 ^ t - 1), negTerm k`. -/
structure NestedMonotoneChain (n t : ℕ) where
  /-- Nested monotone threshold circuits `true ≡ U 0 ≥ U 1 ≥ ... ≥ U (2 ^ t) ≡ false`. -/
  chain : Fin (2 ^ t + 1) → Circuit Monotone.signature n 1
  /-- Monotone branch circuits `M 0, ..., M (2 ^ t - 1)`. -/
  branch : Fin (2 ^ t) → Circuit Monotone.signature n 1

/-- Positive monotone summands `P k = M k ∧ U k` (simplified to `M 0` at `k = 0`). -/
def NestedMonotoneChain.posTerm {n t : ℕ} (ch : NestedMonotoneChain n t)
    (k : Fin (2 ^ t)) : Circuit Monotone.signature n 1 :=
  if k.val = 0 then ch.branch k else andMono (ch.branch k) (ch.chain k.castSucc)

/-- Pointwise evaluation of a positive monotone chain summand. -/
theorem NestedMonotoneChain.evalMono_posTerm {n t : ℕ} (ch : NestedMonotoneChain n t)
    (k : Fin (2 ^ t)) (x : BitString n) :
    evalMono (ch.posTerm k) x =
      if k.val = 0 then evalMono (ch.branch k) x
      else evalMono (ch.branch k) x && evalMono (ch.chain k.castSucc) x := by
  unfold posTerm
  split_ifs <;> simp

/-- Negative monotone summands `Q k = M k ∧ U (k + 1)` for `0 ≤ k < 2 ^ t - 1`. -/
def NestedMonotoneChain.negTerm {n t : ℕ} (ch : NestedMonotoneChain n t)
    (k : Fin (2 ^ t - 1)) : Circuit Monotone.signature n 1 :=
  andMono (ch.branch ⟨k.val, by omega⟩) (ch.chain ⟨k.val + 1, by omega⟩)

/-- Pad a `t`-level nested chain to a `(t + 1)`-level nested chain by trailing `false`. -/
private def NestedMonotoneChain.pad {n t : ℕ} (ch : NestedMonotoneChain n t) :
    NestedMonotoneChain n (t + 1) where
  chain k :=
    if hk : k.val ≤ 2 ^ t then ch.chain ⟨k.val, by omega⟩ else constMono n false
  branch k :=
    if hk : k.val < 2 ^ t then ch.branch ⟨k.val, hk⟩
    else ch.branch ⟨0, Nat.two_pow_pos t⟩

/-- Merge two `t`-level nested chains `ch₁` (used when `g₁ = false`, so `¬g₁ = true`) and `ch₀`
(used when `g₁ = true`, so `¬g₁ = false`) along a monotone gate `g₁`. -/
private def NestedMonotoneChain.merge {n t : ℕ} (g₁ : Circuit Monotone.signature n 1)
    (ch₁ ch₀ : NestedMonotoneChain n t) : NestedMonotoneChain n (t + 1) where
  chain k :=
    if h0 : k.val = 0 then constMono n true
    else if hlt : k.val < 2 ^ t then orMono g₁ (ch₁.chain ⟨k.val, by omega⟩)
    else if heq : k.val = 2 ^ t then g₁
    else if hlt2 : k.val < 2 ^ (t + 1) then
      andMono g₁ (ch₀.chain ⟨k.val - 2 ^ t, by
        have hpow : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [Nat.pow_succ]; ring
        omega⟩)
    else constMono n false
  branch k :=
    if hlt : k.val < 2 ^ t then ch₁.branch ⟨k.val, hlt⟩
    else ch₀.branch ⟨k.val - 2 ^ t, by
      have hk := k.isLt
      have hpow : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [Nat.pow_succ]; ring
      omega⟩

/-- Recursive compiler mapping any Boolean circuit `c` with `c.notCount ≤ t` into a `t`-level
nested monotone chain. -/
def compileNestedChain {n : ℕ} :
    (t : ℕ) → (c : Circuit Boolean.signature n 1) → c.notCount ≤ t → NestedMonotoneChain n t
  | 0, c, h =>
    have h0 : c.notCount = 0 := Nat.le_zero.mp h
    { chain := fun k => if k.val = 0 then constMono n true else constMono n false
      branch := fun _ => toMonotoneCircuit c h0 }
  | t + 1, c, h =>
    if h0 : c.notCount = 0 then
      (compileNestedChain t c (by omega)).pad
    else if hdeep : c.depth < c.program.depths (splitEarliestNot c.program
        (Nat.pos_of_ne_zero h0)).gateIdx then
      let sp := splitEarliestNot c.program (Nat.pos_of_ne_zero h0)
      let c₀ : Circuit Boolean.signature n 1 := ⟨sp.fixFalse, c.outputs⟩
      have hc₀ : c₀.notCount ≤ t := by
        change sp.fixFalse.cost notCost ≤ t
        rw [splitEarliestNot_cost_fixFalse]
        change c.program.cost notCost ≤ t + 1 at h
        omega
      (compileNestedChain t c₀ hc₀).pad
    else
      let sp := splitEarliestNot c.program (Nat.pos_of_ne_zero h0)
      let c₁ : Circuit Boolean.signature n 1 := ⟨sp.fixTrue, c.outputs⟩
      let c₀ : Circuit Boolean.signature n 1 := ⟨sp.fixFalse, c.outputs⟩
      have hc₁ : c₁.notCount ≤ t := by
        change sp.fixTrue.cost notCost ≤ t
        rw [splitEarliestNot_cost_fixTrue]
        change c.program.cost notCost ≤ t + 1 at h
        omega
      have hc₀ : c₀.notCount ≤ t := by
        change sp.fixFalse.cost notCost ≤ t
        rw [splitEarliestNot_cost_fixFalse]
        change c.program.cost notCost ≤ t + 1 at h
        omega
      NestedMonotoneChain.merge sp.inputCircuit
        (compileNestedChain t c₁ hc₁) (compileNestedChain t c₀ hc₀)

private theorem depth_fixFalse_le {n : ℕ} (c : Circuit Boolean.signature n 1)
    (hpos : 0 < c.program.cost notCost) :
    (Circuit.mk (splitEarliestNot c.program hpos).fixFalse c.outputs).depth ≤ c.depth := by
  refine (Circuit.depth_le_iff _).mpr fun o => ?_
  change (splitEarliestNot c.program hpos).fixFalse.wireDepths (c.outputs o) ≤ c.depth
  exact (splitEarliestNot_wireDepths_fixFalse c.program hpos (c.outputs o)).trans
    (c.outputDepths_le_depth o)

private theorem depth_fixTrue_le {n : ℕ} (c : Circuit Boolean.signature n 1)
    (hpos : 0 < c.program.cost notCost) :
    (Circuit.mk (splitEarliestNot c.program hpos).fixTrue c.outputs).depth ≤ c.depth := by
  refine (Circuit.depth_le_iff _).mpr fun o => ?_
  change (splitEarliestNot c.program hpos).fixTrue.wireDepths (c.outputs o) ≤ c.depth
  exact (splitEarliestNot_wireDepths_fixTrue c.program hpos (c.outputs o)).trans
    (c.outputDepths_le_depth o)

/-- Structural correctness invariant of a nested monotone chain for a circuit `c`. -/
@[expose] def NestedMonotoneChain.IsValid {n t : ℕ} (ch : NestedMonotoneChain n t)
    (c : Circuit Boolean.signature n 1) : Prop :=
  (∀ x, evalMono (ch.chain ⟨0, by positivity⟩) x = true) ∧
  (∀ x, evalMono (ch.chain ⟨2 ^ t, Nat.lt_succ_self _⟩) x = false) ∧
  (∀ (k : Fin (2 ^ t)) (x : BitString n),
    evalMono (ch.chain k.succ) x ≤ evalMono (ch.chain k.castSucc) x) ∧
  (∀ (k : Fin (2 ^ t)) (x : BitString n),
    evalMono (ch.chain k.castSucc) x = true →
    evalMono (ch.chain k.succ) x = false →
    evalMono (ch.branch k) x = evalBool c x)

private theorem isValid_pad {n t : ℕ} {ch : NestedMonotoneChain n t}
    {c : Circuit Boolean.signature n 1} (hv : ch.IsValid c) :
    ch.pad.IsValid c := by
  rcases hv with ⟨hz, hlast, hanti, hbr⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    simp only [NestedMonotoneChain.pad, Nat.zero_le, ↓reduceDIte]
    exact hz x
  · intro x
    have hgt : ¬ (2 ^ (t + 1) ≤ 2 ^ t) := by rw [Nat.pow_succ]; have := Nat.two_pow_pos t; omega
    simp only [NestedMonotoneChain.pad, hgt, ↓reduceDIte, evalMono_constMono]
  · intro k x
    simp only [NestedMonotoneChain.pad, Fin.val_succ, Fin.val_castSucc]
    by_cases hk : k.val < 2 ^ t
    · have hk1 : k.val + 1 ≤ 2 ^ t := hk
      have hk0 : k.val ≤ 2 ^ t := Nat.le_of_lt hk
      simp only [hk1, hk0, ↓reduceDIte]
      exact hanti ⟨k.val, hk⟩ x
    · have hk1 : ¬ (k.val + 1 ≤ 2 ^ t) := by omega
      simp only [hk1, ↓reduceDIte, evalMono_constMono, Bool.false_le]
  · intro k x h1 h0
    simp only [NestedMonotoneChain.pad, Fin.val_castSucc, Fin.val_succ] at h1 h0 ⊢
    by_cases hk : k.val < 2 ^ t
    · have hk1 : k.val + 1 ≤ 2 ^ t := hk
      have hk0 : k.val ≤ 2 ^ t := Nat.le_of_lt hk
      simp only [hk, hk0, hk1, ↓reduceDIte] at h1 h0 ⊢
      exact hbr ⟨k.val, hk⟩ x h1 h0
    · by_cases heq : k.val = 2 ^ t
      · simp only [heq, le_refl, ↓reduceDIte] at h1
        exact absurd h1 (by rw [hlast x]; decide)
      · have hk0 : ¬ (k.val ≤ 2 ^ t) := by omega
        simp only [hk0, ↓reduceDIte, evalMono_constMono] at h1
        exact absurd h1 (by decide)

private theorem eval_merge_chain {n t : ℕ} (g₁ : Circuit Monotone.signature n 1)
    {ch₁ ch₀ : NestedMonotoneChain n t} {c₁ c₀ : Circuit Boolean.signature n 1}
    (hv₁ : ch₁.IsValid c₁) (hv₀ : ch₀.IsValid c₀)
    (k : Fin (2 ^ (t + 1) + 1)) (x : BitString n) :
    evalMono ((NestedMonotoneChain.merge g₁ ch₁ ch₀).chain k) x =
      if evalMono g₁ x then
        if hk : k.val < 2 ^ t then true
        else evalMono (ch₀.chain ⟨k.val - 2 ^ t, by
          have _ := k.isLt
          have _ : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [Nat.pow_succ]; ring
          omega⟩) x
      else
        if hk : k.val ≤ 2 ^ t then evalMono (ch₁.chain ⟨k.val, by omega⟩) x
        else false := by
  rcases hv₁ with ⟨hz₁, hlast₁, _, _⟩
  rcases hv₀ with ⟨hz₀, hlast₀, _, _⟩
  have h2pos : 0 < 2 ^ t := Nat.two_pow_pos t
  have hpow : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by rw [Nat.pow_succ]; omega
  dsimp only [NestedMonotoneChain.merge]
  cases hg : evalMono g₁ x
  · simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases h0 : k.val = 0
    · rw [dite_eq_left_of_eq_true (eq_true h0),
        dite_eq_left_of_eq_true (eq_true (show k.val ≤ 2 ^ t by omega)), evalMono_constMono]
      have : (⟨k.val, by omega⟩ : Fin (2 ^ t + 1)) = ⟨0, by positivity⟩ := Fin.ext h0
      rw [this, hz₁ x]
    · by_cases hlt : k.val < 2 ^ t
      · rw [dite_eq_right_of_eq_false (eq_false h0), dite_eq_left_of_eq_true (eq_true hlt),
          dite_eq_left_of_eq_true (eq_true (Nat.le_of_lt hlt)), evalMono_orMono, hg, Bool.false_or]
      · by_cases heq : k.val = 2 ^ t
        · rw [dite_eq_right_of_eq_false (eq_false h0), dite_eq_right_of_eq_false (eq_false hlt),
            dite_eq_left_of_eq_true (eq_true heq),
            dite_eq_left_of_eq_true (eq_true (le_of_eq heq)), hg]
          have : (⟨k.val, by omega⟩ : Fin (2 ^ t + 1)) = ⟨2 ^ t, Nat.lt_succ_self _⟩ := Fin.ext heq
          rw [this, hlast₁ x]
        · have hnle : ¬ (k.val ≤ 2 ^ t) := by omega
          by_cases hlt2 : k.val < 2 ^ (t + 1)
          · rw [dite_eq_right_of_eq_false (eq_false h0), dite_eq_right_of_eq_false (eq_false hlt),
              dite_eq_right_of_eq_false (eq_false heq), dite_eq_left_of_eq_true (eq_true hlt2),
              dite_eq_right_of_eq_false (eq_false hnle), evalMono_andMono, hg, Bool.false_and]
          · rw [dite_eq_right_of_eq_false (eq_false h0), dite_eq_right_of_eq_false (eq_false hlt),
              dite_eq_right_of_eq_false (eq_false heq), dite_eq_right_of_eq_false (eq_false hlt2),
              dite_eq_right_of_eq_false (eq_false hnle), evalMono_constMono]
  · simp only [↓reduceIte]
    by_cases h0 : k.val = 0
    · rw [dite_eq_left_of_eq_true (eq_true h0),
        dite_eq_left_of_eq_true (eq_true (show k.val < 2 ^ t by omega)), evalMono_constMono]
    · by_cases hlt : k.val < 2 ^ t
      · rw [dite_eq_right_of_eq_false (eq_false h0), dite_eq_left_of_eq_true (eq_true hlt),
          dite_eq_left_of_eq_true (eq_true hlt), evalMono_orMono, hg, Bool.true_or]
      · by_cases heq : k.val = 2 ^ t
        · rw [dite_eq_right_of_eq_false (eq_false h0), dite_eq_right_of_eq_false (eq_false hlt),
            dite_eq_left_of_eq_true (eq_true heq), dite_eq_right_of_eq_false (eq_false hlt), hg]
          have hk0 : (⟨k.val - 2 ^ t, by omega⟩ : Fin (2 ^ t + 1)) = ⟨0, by positivity⟩ := by
            apply Fin.ext; dsimp only; omega
          rw [hk0, hz₀ x]
        · by_cases hlt2 : k.val < 2 ^ (t + 1)
          · rw [dite_eq_right_of_eq_false (eq_false h0), dite_eq_right_of_eq_false (eq_false hlt),
              dite_eq_right_of_eq_false (eq_false heq), dite_eq_left_of_eq_true (eq_true hlt2),
              dite_eq_right_of_eq_false (eq_false hlt), evalMono_andMono, hg, Bool.true_and]
          · have hkeq : k.val = 2 ^ (t + 1) := by have := k.isLt; omega
            rw [dite_eq_right_of_eq_false (eq_false h0), dite_eq_right_of_eq_false (eq_false hlt),
              dite_eq_right_of_eq_false (eq_false heq), dite_eq_right_of_eq_false (eq_false hlt2),
              dite_eq_right_of_eq_false (eq_false hlt), evalMono_constMono]
            have hkl : (⟨k.val - 2 ^ t, by omega⟩ : Fin (2 ^ t + 1)) =
                ⟨2 ^ t, Nat.lt_succ_self _⟩ := by
              apply Fin.ext; dsimp only; omega
            rw [hkl, hlast₀ x]

theorem compileNestedChain_isValid {n : ℕ} (t : ℕ) (c : Circuit Boolean.signature n 1)
    (h : c.notCount ≤ t) : (compileNestedChain t c h).IsValid c := by
  induction t generalizing c with
  | zero =>
    have h0 : c.notCount = 0 := Nat.le_zero.mp h
    refine ⟨fun x => rfl, fun x => rfl, ?_, ?_⟩
    · intro k x
      simp [compileNestedChain]
    · intro k x _ _
      simp only [compileNestedChain, evalMono, eval_toMonotoneCircuit, evalBool]
  | succ t ih =>
    simp only [compileNestedChain]
    split_ifs with h0 hdeep
    · exact isValid_pad (ih c (by omega))
    · have hpos : 0 < c.program.cost notCost := Nat.pos_of_ne_zero h0
      let sp := splitEarliestNot c.program hpos
      let c₀ : Circuit Boolean.signature n 1 := ⟨sp.fixFalse, c.outputs⟩
      have hc₀ : c₀.notCount ≤ t := by
        change sp.fixFalse.cost notCost ≤ t
        rw [splitEarliestNot_cost_fixFalse]
        change c.program.cost notCost ≤ t + 1 at h
        omega
      have hv := isValid_pad (ih c₀ hc₀)
      rcases hv with ⟨hz, hlast, hanti, hbr⟩
      refine ⟨hz, hlast, hanti, fun k x h1 h0' => ?_⟩
      rw [hbr k x h1 h0']
      exact splitEarliestNot_trace_fixFalse_of_depth_lt c.program hpos x (c.outputs 0)
        ((c.outputDepths_le_depth 0).trans_lt hdeep)
    · have hpos : 0 < c.program.cost notCost := Nat.pos_of_ne_zero h0
      let sp := splitEarliestNot c.program hpos
      let c₁ : Circuit Boolean.signature n 1 := ⟨sp.fixTrue, c.outputs⟩
      let c₀ : Circuit Boolean.signature n 1 := ⟨sp.fixFalse, c.outputs⟩
      have hc₁ : c₁.notCount ≤ t := by
        change sp.fixTrue.cost notCost ≤ t
        rw [splitEarliestNot_cost_fixTrue]
        change c.program.cost notCost ≤ t + 1 at h
        omega
      have hc₀ : c₀.notCount ≤ t := by
        change sp.fixFalse.cost notCost ≤ t
        rw [splitEarliestNot_cost_fixFalse]
        change c.program.cost notCost ≤ t + 1 at h
        omega
      have hv₁ := ih c₁ hc₁
      have hv₀ := ih c₀ hc₀
      have h2pos : 0 < 2 ^ t := Nat.two_pow_pos t
      have hpow : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by rw [Nat.pow_succ]; omega
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro x; simp [NestedMonotoneChain.merge]
      · intro x
        have hne0 : 2 ^ (t + 1) ≠ 0 := by omega
        have hnlt : ¬ (2 ^ (t + 1) < 2 ^ t) := by omega
        have hneq : 2 ^ (t + 1) ≠ 2 ^ t := by omega
        have hnlt2 : ¬ (2 ^ (t + 1) < 2 ^ (t + 1)) := lt_irrefl _
        simp [NestedMonotoneChain.merge, hnlt, hneq]
      · intro k x
        rw [eval_merge_chain sp.inputCircuit hv₁ hv₀ k.succ x,
          eval_merge_chain sp.inputCircuit hv₁ hv₀ k.castSucc x]
        cases hg : evalMono sp.inputCircuit x
        · simp only [Bool.false_eq_true, ↓reduceIte, Fin.val_succ, Fin.val_castSucc]
          by_cases hk : k.val < 2 ^ t
          · simp only [show k.val + 1 ≤ 2 ^ t by omega, show k.val ≤ 2 ^ t by omega, ↓reduceDIte]
            exact hv₁.2.2.1 ⟨k.val, hk⟩ x
          · simp only [show ¬ (k.val + 1 ≤ 2 ^ t) by omega, ↓reduceDIte, Bool.false_le]
        · simp only [↓reduceIte, Fin.val_succ, Fin.val_castSucc]
          by_cases hk : k.val < 2 ^ t
          · simp only [hk, ↓reduceDIte, Bool.le_true]
          · simp only [show ¬ (k.val + 1 < 2 ^ t) by omega, hk, ↓reduceDIte]
            have hidx : (⟨k.val + 1 - 2 ^ t, by omega⟩ : Fin (2 ^ t + 1)) =
                (⟨k.val - 2 ^ t, by have := k.isLt; omega⟩ : Fin (2 ^ t)).succ := by
              ext; simp only [Fin.val_succ]; omega
            rw [hidx]
            exact hv₀.2.2.1 ⟨k.val - 2 ^ t, by have := k.isLt; omega⟩ x
      · intro k x h1 h0'
        rw [eval_merge_chain sp.inputCircuit hv₁ hv₀ k.castSucc x] at h1
        rw [eval_merge_chain sp.inputCircuit hv₁ hv₀ k.succ x] at h0'
        dsimp only [NestedMonotoneChain.merge]
        cases hg : evalMono sp.inputCircuit x
        · simp only [hg, Bool.false_eq_true, ↓reduceIte, Fin.val_castSucc, Fin.val_succ] at h1 h0'
          by_cases hk : k.val < 2 ^ t
          · simp only [show k.val ≤ 2 ^ t by omega, show k.val + 1 ≤ 2 ^ t by omega,
              ↓reduceDIte] at h1 h0'
            simp only [hk, ↓reduceDIte]
            rw [hv₁.2.2.2 ⟨k.val, hk⟩ x h1 h0']
            exact splitEarliestNot_trace_fixTrue c.program hpos x hg (c.outputs 0)
          · by_cases heq : k.val = 2 ^ t
            · simp only [heq, le_refl, ↓reduceDIte] at h1
              exact absurd h1 (by rw [hv₁.2.1 x]; decide)
            · simp only [show ¬ (k.val ≤ 2 ^ t) by omega, ↓reduceDIte] at h1
              exact absurd h1 (by decide)
        · simp only [hg, ↓reduceIte, Fin.val_castSucc, Fin.val_succ] at h1 h0'
          by_cases hk : k.val < 2 ^ t
          · by_cases hk1 : k.val + 1 < 2 ^ t
            · simp only [hk1, ↓reduceDIte] at h0'
              exact absurd h0' (by decide)
            · simp only [hk1, ↓reduceDIte] at h0'
              have hzero : (⟨k.val + 1 - 2 ^ t, by omega⟩ : Fin (2 ^ t + 1)) =
                  ⟨0, by positivity⟩ := by apply Fin.ext; dsimp only; omega
              rw [hzero, hv₀.1 x] at h0'
              exact absurd h0' (by decide)
          · simp only [hk, show ¬ (k.val + 1 < 2 ^ t) by omega, ↓reduceDIte] at h1 h0' ⊢
            have hidx : (⟨k.val + 1 - 2 ^ t, by omega⟩ : Fin (2 ^ t + 1)) =
                (⟨k.val - 2 ^ t, by have := k.isLt; omega⟩ : Fin (2 ^ t)).succ := by
              ext; simp only [Fin.val_succ]; omega
            rw [hidx] at h0'
            rw [hv₀.2.2.2 ⟨k.val - 2 ^ t, by have := k.isLt; omega⟩ x h1 h0']
            exact splitEarliestNot_trace_fixFalse c.program hpos x hg (c.outputs 0)

/-- Interior chain size bound (and full chain size bound when `1 ≤ t` and `1 ≤ c.size`). -/
theorem compileNestedChain_chain_size_le {n : ℕ} (t : ℕ) (c : Circuit Boolean.signature n 1)
    (h : c.notCount ≤ t) (ht : 1 ≤ t) (hS : 1 ≤ c.size) (k : Fin (2 ^ t + 1)) :
    ((compileNestedChain t c h).chain k).size ≤ t * (c.size + 1) - 1 := by
  induction t generalizing c with
  | zero => omega
  | succ t ih =>
    simp only [compileNestedChain]
    split_ifs with h0 hdeep
    · dsimp only [NestedMonotoneChain.pad]
      split_ifs with hk
      · cases t with
        | zero =>
          dsimp only [compileNestedChain]
          split_ifs <;> simp only [size_constMono] <;> omega
        | succ t' =>
          have hih := ih c (by omega) (Nat.succ_pos _) hS ⟨k.val, by omega⟩
          have hm : (t' + 1) * (c.size + 1) ≤ (t' + 2) * (c.size + 1) :=
            Nat.mul_le_mul_right (c.size + 1) (Nat.le_succ (t' + 1))
          exact hih.trans (Nat.sub_le_sub_right hm 1)
      · simp only [size_constMono]
        have hm : 1 * 2 ≤ (t + 1) * (c.size + 1) := Nat.mul_le_mul (Nat.succ_pos _) (by omega)
        omega
    · have hpos : 0 < c.program.cost notCost := Nat.pos_of_ne_zero h0
      let sp := splitEarliestNot c.program hpos
      let c₀ : Circuit Boolean.signature n 1 := ⟨sp.fixFalse, c.outputs⟩
      dsimp only [NestedMonotoneChain.pad]
      split_ifs with hk
      · cases t with
        | zero =>
          dsimp only [compileNestedChain]
          split_ifs <;> simp only [size_constMono] <;> omega
        | succ t' =>
          have hc₀ : c₀.notCount ≤ t' + 1 := by
            change sp.fixFalse.cost notCost ≤ t' + 1
            rw [splitEarliestNot_cost_fixFalse]
            change c.program.cost notCost ≤ t' + 2 at h
            omega
          have hih := ih c₀ hc₀ (Nat.succ_pos _) hS ⟨k.val, by omega⟩
          have hm : (t' + 1) * (c.size + 1) ≤ (t' + 2) * (c.size + 1) :=
            Nat.mul_le_mul_right (c.size + 1) (Nat.le_succ (t' + 1))
          exact hih.trans (Nat.sub_le_sub_right hm 1)
      · simp only [size_constMono]
        have hm : 1 * 2 ≤ (t + 1) * (c.size + 1) := Nat.mul_le_mul (Nat.succ_pos _) (by omega)
        omega
    · have hpos : 0 < c.program.cost notCost := Nat.pos_of_ne_zero h0
      let sp := splitEarliestNot c.program hpos
      have hg : sp.inputCircuit.size < c.size := splitEarliestNot_input_size_lt c.program hpos
      dsimp only [NestedMonotoneChain.merge]
      split_ifs with hk0 hlt heq hlt2
      · simp only [size_constMono]
        have hm : 1 * 2 ≤ (t + 1) * (c.size + 1) := Nat.mul_le_mul (Nat.succ_pos _) (by omega)
        omega
      · cases t with
        | zero => simp at hlt; omega
        | succ t' =>
          let c₁ : Circuit Boolean.signature n 1 := ⟨sp.fixTrue, c.outputs⟩
          have hc₁ : c₁.notCount ≤ t' + 1 := by
            change sp.fixTrue.cost notCost ≤ t' + 1
            rw [splitEarliestNot_cost_fixTrue]
            change c.program.cost notCost ≤ t' + 2 at h
            omega
          have hih := ih c₁ hc₁ (Nat.succ_pos _) hS ⟨k.val, by omega⟩
          change ((compileNestedChain (t' + 1) c₁ hc₁).chain ⟨k.val, by omega⟩).size ≤
            (t' + 1) * (c.size + 1) - 1 at hih
          change (orMono sp.inputCircuit
            ((compileNestedChain (t' + 1) c₁ hc₁).chain ⟨k.val, by omega⟩)).size ≤ _
          rw [size_orMono]
          have hmul : (t' + 1 + 1) * (c.size + 1) =
              (t' + 1) * (c.size + 1) + (c.size + 1) := by ring
          have hpos2 : 1 ≤ (t' + 1) * (c.size + 1) :=
            Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
          omega
      · have hmul : 1 * (c.size + 1) ≤ (t + 1) * (c.size + 1) :=
          Nat.mul_le_mul_right (c.size + 1) (Nat.succ_pos _)
        change sp.inputCircuit.size ≤ _
        omega
      · cases t with
        | zero =>
          have h2 : 2 ^ (0 + 1) = 2 := by decide
          have h1 : 2 ^ 0 = 1 := by decide
          omega
        | succ t' =>
          let c₀ : Circuit Boolean.signature n 1 := ⟨sp.fixFalse, c.outputs⟩
          have hc₀ : c₀.notCount ≤ t' + 1 := by
            change sp.fixFalse.cost notCost ≤ t' + 1
            rw [splitEarliestNot_cost_fixFalse]
            change c.program.cost notCost ≤ t' + 2 at h
            omega
          have hpow : 2 ^ (t' + 1 + 1) = 2 * 2 ^ (t' + 1) := by rw [Nat.pow_succ]; ring
          have hih := ih c₀ hc₀ (Nat.succ_pos _) hS
            ⟨k.val - 2 ^ (t' + 1), by omega⟩
          change ((compileNestedChain (t' + 1) c₀ hc₀).chain
            ⟨k.val - 2 ^ (t' + 1), by omega⟩).size ≤ (t' + 1) * (c.size + 1) - 1 at hih
          change (andMono sp.inputCircuit
            ((compileNestedChain (t' + 1) c₀ hc₀).chain
              ⟨k.val - 2 ^ (t' + 1), by omega⟩)).size ≤ _
          rw [size_andMono]
          have hmul : (t' + 1 + 1) * (c.size + 1) =
              (t' + 1) * (c.size + 1) + (c.size + 1) := by ring
          have hpos2 : 1 ≤ (t' + 1) * (c.size + 1) :=
            Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
          omega
      · simp only [size_constMono]
        have hm : 1 * 2 ≤ (t + 1) * (c.size + 1) := Nat.mul_le_mul (Nat.succ_pos _) (by omega)
        omega

/-- Every chain circuit `U k` has depth `≤ c.depth + t` when `1 ≤ t`. -/
theorem compileNestedChain_chain_depth_le {n : ℕ} (t : ℕ) (c : Circuit Boolean.signature n 1)
    (h : c.notCount ≤ t) (ht : 1 ≤ t) (k : Fin (2 ^ t + 1)) :
    ((compileNestedChain t c h).chain k).depth ≤ c.depth + t := by
  induction t generalizing c with
  | zero => omega
  | succ t ih =>
    simp only [compileNestedChain]
    split_ifs with h0 hdeep
    · dsimp only [NestedMonotoneChain.pad]
      split_ifs with hk
      · cases t with
        | zero =>
          dsimp only [compileNestedChain]
          split_ifs <;> simp only [depth_constMono] <;> omega
        | succ t' =>
          have := ih c (by omega) (Nat.succ_pos _) ⟨k.val, by omega⟩
          omega
      · simp only [depth_constMono]; omega
    · have hpos : 0 < c.program.cost notCost := Nat.pos_of_ne_zero h0
      let sp := splitEarliestNot c.program hpos
      let c₀ : Circuit Boolean.signature n 1 := ⟨sp.fixFalse, c.outputs⟩
      dsimp only [NestedMonotoneChain.pad]
      split_ifs with hk
      · cases t with
        | zero =>
          dsimp only [compileNestedChain]
          split_ifs <;> simp only [depth_constMono] <;> omega
        | succ t' =>
          have hc₀ : c₀.notCount ≤ t' + 1 := by
            change sp.fixFalse.cost notCost ≤ t' + 1
            rw [splitEarliestNot_cost_fixFalse]
            change c.program.cost notCost ≤ t' + 2 at h
            omega
          have hih := ih c₀ hc₀ (Nat.succ_pos _) ⟨k.val, by omega⟩
          have hd₀ : c₀.depth ≤ c.depth := depth_fixFalse_le c hpos
          change ((compileNestedChain (t' + 1) c₀ hc₀).chain ⟨k.val, by omega⟩).depth ≤ _
          omega
      · simp only [depth_constMono]; omega
    · have hpos : 0 < c.program.cost notCost := Nat.pos_of_ne_zero h0
      let sp := splitEarliestNot c.program hpos
      have hg : sp.inputCircuit.depth ≤ c.depth := by
        have hlt_in : sp.inputCircuit.depth < c.program.depths sp.gateIdx :=
          splitEarliestNot_input_depth_lt c.program hpos
        have hle_d : c.program.depths sp.gateIdx ≤ c.depth := not_lt.mp hdeep
        omega
      dsimp only [NestedMonotoneChain.merge]
      split_ifs with hk0 hlt heq hlt2
      · simp only [depth_constMono]; omega
      · cases t with
        | zero => simp at hlt; omega
        | succ t' =>
          let c₁ : Circuit Boolean.signature n 1 := ⟨sp.fixTrue, c.outputs⟩
          have hc₁ : c₁.notCount ≤ t' + 1 := by
            change sp.fixTrue.cost notCost ≤ t' + 1
            rw [splitEarliestNot_cost_fixTrue]
            change c.program.cost notCost ≤ t' + 2 at h
            omega
          have hih := ih c₁ hc₁ (Nat.succ_pos _) ⟨k.val, by omega⟩
          have hd₁ : c₁.depth ≤ c.depth := depth_fixTrue_le c hpos
          have hor := depth_orMono_le sp.inputCircuit
            ((compileNestedChain (t' + 1) c₁ hc₁).chain ⟨k.val, by omega⟩)
          change (orMono sp.inputCircuit
            ((compileNestedChain (t' + 1) c₁ hc₁).chain ⟨k.val, by omega⟩)).depth ≤ _
          omega
      · change sp.inputCircuit.depth ≤ _; omega
      · cases t with
        | zero =>
          have h2 : 2 ^ (0 + 1) = 2 := by decide
          have h1 : 2 ^ 0 = 1 := by decide
          omega
        | succ t' =>
          let c₀ : Circuit Boolean.signature n 1 := ⟨sp.fixFalse, c.outputs⟩
          have hc₀ : c₀.notCount ≤ t' + 1 := by
            change sp.fixFalse.cost notCost ≤ t' + 1
            rw [splitEarliestNot_cost_fixFalse]
            change c.program.cost notCost ≤ t' + 2 at h
            omega
          have hpow : 2 ^ (t' + 1 + 1) = 2 * 2 ^ (t' + 1) := by rw [Nat.pow_succ]; ring
          have hih := ih c₀ hc₀ (Nat.succ_pos _)
            ⟨k.val - 2 ^ (t' + 1), by omega⟩
          have hd₀ : c₀.depth ≤ c.depth := depth_fixFalse_le c hpos
          have hand := depth_andMono_le sp.inputCircuit
            ((compileNestedChain (t' + 1) c₀ hc₀).chain
              ⟨k.val - 2 ^ (t' + 1), by omega⟩)
          change (andMono sp.inputCircuit
            ((compileNestedChain (t' + 1) c₀ hc₀).chain
              ⟨k.val - 2 ^ (t' + 1), by omega⟩)).depth ≤ _
          omega
      · simp only [depth_constMono]; omega

/-- Every monotone branch circuit `M k` has size `≤ c.size`. -/
theorem compileNestedChain_branch_size_le {n : ℕ} (t : ℕ) (c : Circuit Boolean.signature n 1)
    (h : c.notCount ≤ t) (k : Fin (2 ^ t)) :
    ((compileNestedChain t c h).branch k).size ≤ c.size := by
  induction t generalizing c with
  | zero =>
    simp only [compileNestedChain, size_toMonotoneCircuit, le_refl]
  | succ t ih =>
    simp only [compileNestedChain]
    split_ifs with h0 hdeep
    · dsimp only [NestedMonotoneChain.pad]
      split_ifs with hk
      · exact ih c (by omega) ⟨k.val, hk⟩
      · exact ih c (by omega) ⟨0, Nat.two_pow_pos t⟩
    · have hpos : 0 < c.program.cost notCost := Nat.pos_of_ne_zero h0
      let sp := splitEarliestNot c.program hpos
      let c₀ : Circuit Boolean.signature n 1 := ⟨sp.fixFalse, c.outputs⟩
      have hc₀ : c₀.notCount ≤ t := by
        change sp.fixFalse.cost notCost ≤ t
        rw [splitEarliestNot_cost_fixFalse]
        change c.program.cost notCost ≤ t + 1 at h
        omega
      dsimp only [NestedMonotoneChain.pad]
      split_ifs with hk
      · exact ih c₀ hc₀ ⟨k.val, hk⟩
      · exact ih c₀ hc₀ ⟨0, Nat.two_pow_pos t⟩
    · have hpos : 0 < c.program.cost notCost := Nat.pos_of_ne_zero h0
      let sp := splitEarliestNot c.program hpos
      let c₁ : Circuit Boolean.signature n 1 := ⟨sp.fixTrue, c.outputs⟩
      let c₀ : Circuit Boolean.signature n 1 := ⟨sp.fixFalse, c.outputs⟩
      have hc₁ : c₁.notCount ≤ t := by
        change sp.fixTrue.cost notCost ≤ t
        rw [splitEarliestNot_cost_fixTrue]
        change c.program.cost notCost ≤ t + 1 at h
        omega
      have hc₀ : c₀.notCount ≤ t := by
        change sp.fixFalse.cost notCost ≤ t
        rw [splitEarliestNot_cost_fixFalse]
        change c.program.cost notCost ≤ t + 1 at h
        omega
      dsimp only [NestedMonotoneChain.merge]
      split_ifs with hk
      · exact ih c₁ hc₁ ⟨k.val, hk⟩
      · have hpow : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [Nat.pow_succ]; ring
        have hklt := k.isLt
        exact ih c₀ hc₀ ⟨k.val - 2 ^ t, by omega⟩

/-- Every monotone branch circuit `M k` has depth `≤ c.depth`. -/
theorem compileNestedChain_branch_depth_le {n : ℕ} (t : ℕ) (c : Circuit Boolean.signature n 1)
    (h : c.notCount ≤ t) (k : Fin (2 ^ t)) :
    ((compileNestedChain t c h).branch k).depth ≤ c.depth := by
  induction t generalizing c with
  | zero =>
    simp only [compileNestedChain, depth_toMonotoneCircuit, le_refl]
  | succ t ih =>
    simp only [compileNestedChain]
    split_ifs with h0 hdeep
    · dsimp only [NestedMonotoneChain.pad]
      split_ifs with hk
      · exact ih c (by omega) ⟨k.val, hk⟩
      · exact ih c (by omega) ⟨0, Nat.two_pow_pos t⟩
    · have hpos : 0 < c.program.cost notCost := Nat.pos_of_ne_zero h0
      let sp := splitEarliestNot c.program hpos
      let c₀ : Circuit Boolean.signature n 1 := ⟨sp.fixFalse, c.outputs⟩
      have hc₀ : c₀.notCount ≤ t := by
        change sp.fixFalse.cost notCost ≤ t
        rw [splitEarliestNot_cost_fixFalse]
        change c.program.cost notCost ≤ t + 1 at h
        omega
      dsimp only [NestedMonotoneChain.pad]
      split_ifs with hk
      · exact (ih c₀ hc₀ ⟨k.val, hk⟩).trans (depth_fixFalse_le c hpos)
      · exact (ih c₀ hc₀ ⟨0, Nat.two_pow_pos t⟩).trans (depth_fixFalse_le c hpos)
    · have hpos : 0 < c.program.cost notCost := Nat.pos_of_ne_zero h0
      let sp := splitEarliestNot c.program hpos
      let c₁ : Circuit Boolean.signature n 1 := ⟨sp.fixTrue, c.outputs⟩
      let c₀ : Circuit Boolean.signature n 1 := ⟨sp.fixFalse, c.outputs⟩
      have hc₁ : c₁.notCount ≤ t := by
        change sp.fixTrue.cost notCost ≤ t
        rw [splitEarliestNot_cost_fixTrue]
        change c.program.cost notCost ≤ t + 1 at h
        omega
      have hc₀ : c₀.notCount ≤ t := by
        change sp.fixFalse.cost notCost ≤ t
        rw [splitEarliestNot_cost_fixFalse]
        change c.program.cost notCost ≤ t + 1 at h
        omega
      dsimp only [NestedMonotoneChain.merge]
      split_ifs with hk
      · exact (ih c₁ hc₁ ⟨k.val, hk⟩).trans (depth_fixTrue_le c hpos)
      · have hpow : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [Nat.pow_succ]; ring
        have hklt := k.isLt
        exact (ih c₀ hc₀ ⟨k.val - 2 ^ t, by omega⟩).trans (depth_fixFalse_le c hpos)

/-- Every positive monotone summand `P k` has size `≤ (t + 1) * c.size + t` when
`t = 0 ∨ 1 ≤ c.size` (in particular whenever `c.notCount = t`). -/
theorem compileNestedChain_posTerm_size_le {n : ℕ} (t : ℕ) (c : Circuit Boolean.signature n 1)
    (h : c.notCount ≤ t) (hS : t = 0 ∨ 1 ≤ c.size) (k : Fin (2 ^ t)) :
    ((compileNestedChain t c h).posTerm k).size ≤ (t + 1) * c.size + t := by
  dsimp only [NestedMonotoneChain.posTerm]
  split_ifs with hk
  · have hb := compileNestedChain_branch_size_le t c h k
    have hmul : 1 * c.size ≤ (t + 1) * c.size := Nat.mul_le_mul_right c.size (Nat.succ_pos t)
    omega
  · have ht : 1 ≤ t := by
      cases t with
      | zero => have := k.isLt; omega
      | succ _ => exact Nat.succ_pos _
    have hS1 : 1 ≤ c.size := hS.resolve_left (by omega)
    rw [size_andMono]
    have hb := compileNestedChain_branch_size_le t c h k
    have hc := compileNestedChain_chain_size_le t c h ht hS1 k.castSucc
    have hpos : 1 ≤ t * (c.size + 1) := Nat.mul_pos ht (Nat.succ_pos _)
    have hmul : (t + 1) * c.size + t = c.size + t * (c.size + 1) := by ring
    omega

/-- Every negative monotone summand `Q k` has size `≤ (t + 1) * c.size + t` when
`t = 0 ∨ 1 ≤ c.size` (in particular whenever `c.notCount = t`). -/
theorem compileNestedChain_negTerm_size_le {n : ℕ} (t : ℕ) (c : Circuit Boolean.signature n 1)
    (h : c.notCount ≤ t) (hS : t = 0 ∨ 1 ≤ c.size) (k : Fin (2 ^ t - 1)) :
    ((compileNestedChain t c h).negTerm k).size ≤ (t + 1) * c.size + t := by
  have ht : 1 ≤ t := by
    cases t with
    | zero => exact absurd k.isLt (by simp)
    | succ _ => exact Nat.succ_pos _
  have hS1 : 1 ≤ c.size := hS.resolve_left (by omega)
  dsimp only [NestedMonotoneChain.negTerm]
  rw [size_andMono]
  have hb := compileNestedChain_branch_size_le t c h ⟨k.val, by omega⟩
  have hc := compileNestedChain_chain_size_le t c h ht hS1 ⟨k.val + 1, by omega⟩
  have hpos : 1 ≤ t * (c.size + 1) := Nat.mul_pos ht (Nat.succ_pos _)
  have hmul : (t + 1) * c.size + t = c.size + t * (c.size + 1) := by ring
  omega

/-- Every positive monotone summand `P k` has depth `≤ c.depth + t + 1`. -/
theorem compileNestedChain_posTerm_depth_le {n : ℕ} (t : ℕ) (c : Circuit Boolean.signature n 1)
    (h : c.notCount ≤ t) (k : Fin (2 ^ t)) :
    ((compileNestedChain t c h).posTerm k).depth ≤ c.depth + t + 1 := by
  dsimp only [NestedMonotoneChain.posTerm]
  split_ifs with hk
  · have hb := compileNestedChain_branch_depth_le t c h k
    omega
  · have ht : 1 ≤ t := by
      cases t with
      | zero => have := k.isLt; omega
      | succ _ => exact Nat.succ_pos _
    have hb := compileNestedChain_branch_depth_le t c h k
    have hc := compileNestedChain_chain_depth_le t c h ht k.castSucc
    have hand := depth_andMono_le ((compileNestedChain t c h).branch k)
      ((compileNestedChain t c h).chain k.castSucc)
    omega

/-- Every negative monotone summand `Q k` has depth `≤ c.depth + t + 1`. -/
theorem compileNestedChain_negTerm_depth_le {n : ℕ} (t : ℕ) (c : Circuit Boolean.signature n 1)
    (h : c.notCount ≤ t) (k : Fin (2 ^ t - 1)) :
    ((compileNestedChain t c h).negTerm k).depth ≤ c.depth + t + 1 := by
  have ht : 1 ≤ t := by
    cases t with
    | zero => exact absurd k.isLt (by simp)
    | succ _ => exact Nat.succ_pos _
  dsimp only [NestedMonotoneChain.negTerm]
  have hb := compileNestedChain_branch_depth_le t c h ⟨k.val, by omega⟩
  have hc := compileNestedChain_chain_depth_le t c h ht ⟨k.val + 1, by omega⟩
  have hand := depth_andMono_le ((compileNestedChain t c h).branch ⟨k.val, by omega⟩)
    ((compileNestedChain t c h).chain ⟨k.val + 1, by omega⟩)
  omega

private theorem antitone_fin_zero_le {m : ℕ} (u : Fin (m + 1) → Bool)
    (hanti : ∀ k : Fin m, u k.succ ≤ u k.castSucc) (i : Fin (m + 1)) :
    u i ≤ u ⟨0, Nat.zero_lt_succ m⟩ := by
  rcases i with ⟨iv, hiv⟩
  induction iv with
  | zero => exact le_rfl
  | succ iv ih =>
    have hstep := hanti ⟨iv, Nat.lt_of_succ_lt_succ hiv⟩
    exact hstep.trans (ih (Nat.lt_of_succ_lt hiv))

private theorem antitone_bool_step_sum {m : ℕ} (u : Fin (m + 1) → Bool) (v : Fin m → Bool)
    (hanti : ∀ k : Fin m, u k.succ ≤ u k.castSucc)
    (target : Bool)
    (hbr : ∀ k : Fin m, u k.castSucc = true → u k.succ = false → v k = target) :
    ∑ k : Fin m, (boolToInt (v k && u k.castSucc) - boolToInt (v k && u k.succ)) =
      if u ⟨0, Nat.zero_lt_succ m⟩ = true ∧ u ⟨m, Nat.lt_succ_self m⟩ = false then
        boolToInt target
      else 0 := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hprev := ih (fun i => u i.castSucc) (fun i => v i.castSucc)
      (fun k => hanti k.castSucc) (fun k h1 h0 => hbr k.castSucc h1 h0)
    simp only [Fin.castSucc_succ] at hprev
    rw [hprev]
    have hcm : (Fin.last m).castSucc = ⟨m, by omega⟩ := rfl
    have hsm : (Fin.last m).succ = ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ := rfl
    have hc0 : (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)).castSucc =
        ⟨0, Nat.zero_lt_succ (m + 1)⟩ := rfl
    have hcm' : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)).castSucc = ⟨m, by omega⟩ := rfl
    have hlast_le : u ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ ≤ u ⟨m, by omega⟩ := by
      simpa only [hcm, hsm] using hanti (Fin.last m)
    have h0m : u ⟨m, by omega⟩ ≤ u ⟨0, Nat.zero_lt_succ (m + 1)⟩ :=
      antitone_fin_zero_le u hanti ⟨m, by omega⟩
    rw [hc0, hcm', hcm, hsm]
    cases hu0 : u ⟨0, Nat.zero_lt_succ (m + 1)⟩ <;>
      cases hum : u ⟨m, by omega⟩ <;>
      cases hum1 : u ⟨m + 1, Nat.lt_succ_self (m + 1)⟩
    · simp
    · rw [hum, hum1] at hlast_le; exact Bool.noConfusion (Bool.le_iff_imp.mp hlast_le rfl)
    · rw [hu0, hum] at h0m; exact Bool.noConfusion (Bool.le_iff_imp.mp h0m rfl)
    · rw [hu0, hum] at h0m; exact Bool.noConfusion (Bool.le_iff_imp.mp h0m rfl)
    · simp
    · rw [hum, hum1] at hlast_le; exact Bool.noConfusion (Bool.le_iff_imp.mp hlast_le rfl)
    · have hv : v (Fin.last m) = target := by
        apply hbr (Fin.last m)
        · rw [hcm]; exact hum
        · rw [hsm]; exact hum1
      simp [hv]
    · simp

/-- Exact pointwise alternating monotone difference identity over `ℤ` for any valid chain. -/
theorem NestedMonotoneChain.eval_eq_sub_int {n t : ℕ} {ch : NestedMonotoneChain n t}
    {c : Circuit Boolean.signature n 1} (hv : ch.IsValid c) (x : BitString n) :
    boolToInt (evalBool c x) =
      ∑ k : Fin (2 ^ t), boolToInt (evalMono (ch.posTerm k) x) -
      ∑ k : Fin (2 ^ t - 1), boolToInt (evalMono (ch.negTerm k) x) := by
  rcases hv with ⟨hz, hlast, hanti, hbr⟩
  have hstep := antitone_bool_step_sum (fun i => evalMono (ch.chain i) x)
    (fun k => evalMono (ch.branch k) x) (fun k => hanti k x) (evalBool c x)
    (fun k h1 h0 => hbr k x h1 h0)
  rw [hz x, hlast x] at hstep
  simp only [and_self, ↓reduceIte] at hstep
  rw [Finset.sum_sub_distrib] at hstep
  have hpos_eq : ∑ k : Fin (2 ^ t), boolToInt (evalMono (ch.posTerm k) x) =
      ∑ k : Fin (2 ^ t),
        boolToInt (evalMono (ch.branch k) x && evalMono (ch.chain k.castSucc) x) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [NestedMonotoneChain.posTerm]
    split_ifs with hk
    · have : k.castSucc = ⟨0, by positivity⟩ := by ext; exact hk
      rw [this, hz x, Bool.and_true]
    · rw [evalMono_andMono]
  have h2pos : 0 < 2 ^ t := Nat.two_pow_pos t
  have hneg_eq : ∑ k : Fin (2 ^ t - 1), boolToInt (evalMono (ch.negTerm k) x) =
      ∑ k : Fin (2 ^ t), boolToInt (evalMono (ch.branch k) x && evalMono (ch.chain k.succ) x) := by
    have heq : 2 ^ t = (2 ^ t - 1) + 1 := by omega
    let e : Fin ((2 ^ t - 1) + 1) ≃ Fin (2 ^ t) := finCongr heq.symm
    rw [← Equiv.sum_comp e, Fin.sum_univ_castSucc]
    have hzero : boolToInt (evalMono (ch.branch (e (Fin.last _))) x &&
        evalMono (ch.chain (e (Fin.last _)).succ) x) = 0 := by
      have hidx : (e (Fin.last (2 ^ t - 1))).succ = ⟨2 ^ t, Nat.lt_succ_self _⟩ := by
        ext; simp [e]; omega
      rw [hidx, hlast x, Bool.and_false, boolToInt_false]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [NestedMonotoneChain.negTerm]
    rw [evalMono_andMono]
    congr 2
  rw [hpos_eq, hneg_eq, hstep]

/-- Exact pointwise alternating monotone difference identity over `ℤ` for `compileNestedChain`. -/
theorem compileNestedChain_eval_eq_sub_int {n : ℕ} (t : ℕ) (c : Circuit Boolean.signature n 1)
    (h : c.notCount ≤ t) (x : BitString n) :
    boolToInt (evalBool c x) =
      ∑ k : Fin (2 ^ t), boolToInt (evalMono ((compileNestedChain t c h).posTerm k) x) -
      ∑ k : Fin (2 ^ t - 1), boolToInt (evalMono ((compileNestedChain t c h).negTerm k) x) :=
  NestedMonotoneChain.eval_eq_sub_int (compileNestedChain_isValid t c h) x

/-- Exact pointwise alternating monotone difference identity over `ℚ` for `compileNestedChain`. -/
theorem compileNestedChain_eval_eq_sub_rat {n : ℕ} (t : ℕ) (c : Circuit Boolean.signature n 1)
    (h : c.notCount ≤ t) (x : BitString n) :
    boolToRat (evalBool c x) =
      ∑ k : Fin (2 ^ t), boolToRat (evalMono ((compileNestedChain t c h).posTerm k) x) -
      ∑ k : Fin (2 ^ t - 1), boolToRat (evalMono ((compileNestedChain t c h).negTerm k) x) := by
  have hint := compileNestedChain_eval_eq_sub_int t c h x
  have hq : (boolToInt (evalBool c x) : ℚ) =
      ((∑ k : Fin (2 ^ t), boolToInt (evalMono ((compileNestedChain t c h).posTerm k) x) -
        ∑ k : Fin (2 ^ t - 1), boolToInt (evalMono ((compileNestedChain t c h).negTerm k) x)) :
          ℤ) := congrArg (Int.cast : ℤ → ℚ) hint
  simp only [Int.cast_sub, Int.cast_sum, ← boolToRat_eq_intCast] at hq
  exact hq

/-! ### Stochastic dominance and correlation bounds over `Cslib.Probability.FinDist ℚ` -/

theorem probBool_eq_expect_boolToRat {α : Type*} [Fintype α] (D : FinDist ℚ α) (f : α → Bool) :
    D.probBool f = D.expect (fun x => boolToRat (f x)) :=
  D.probBool_eq_expect_ite f

/-- Stochastic dominance `D₀ ⪯_{st} D₁`: every monotone Boolean function has at least as large an
expectation under `D₁` as under `D₀`. -/
@[expose] def StochDom {n : ℕ} (D₀ D₁ : FinDist ℚ (BitString n)) : Prop :=
  ∀ M : BitString n → Bool, Monotone M → D₀.probBool M ≤ D₁.probBool M

/-- Expectation-difference identity induced by a valid nested monotone chain. -/
theorem prob_sub_eq_chain_sum {n t : ℕ} (D₀ D₁ : FinDist ℚ (BitString n))
    (c : Circuit Boolean.signature n 1) (h : c.notCount ≤ t) :
    D₁.probBool (evalBool c) - D₀.probBool (evalBool c) =
      ∑ k : Fin (2 ^ t),
        (D₁.probBool (evalMono ((compileNestedChain t c h).posTerm k)) -
          D₀.probBool (evalMono ((compileNestedChain t c h).posTerm k))) -
      ∑ k : Fin (2 ^ t - 1),
        (D₁.probBool (evalMono ((compileNestedChain t c h).negTerm k)) -
          D₀.probBool (evalMono ((compileNestedChain t c h).negTerm k))) := by
  have hD : ∀ D : FinDist ℚ (BitString n),
      D.probBool (evalBool c) =
        ∑ k : Fin (2 ^ t), D.probBool (evalMono ((compileNestedChain t c h).posTerm k)) -
        ∑ k : Fin (2 ^ t - 1), D.probBool (evalMono ((compileNestedChain t c h).negTerm k)) := by
    intro D
    simp only [probBool_eq_expect_boolToRat, compileNestedChain_eval_eq_sub_rat t c h,
      D.expect_sub, D.expect_sum]
  rw [hD D₁, hD D₀, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  ring

/-- **Sharp asymmetric stochastic-dominance correlation bound** (original `+1`-NOT refinement of
[Rossman2015] without Holley coupling):
if `D₀ ⪯_{st} D₁` and every monotone circuit of size `≤ (t + 1) * c.size + t` and depth
`≤ c.depth + t + 1` has distinguishing advantage at most `δ`, then any circuit `c` with
`c.notCount ≤ t` satisfies `-((2 : ℚ) ^ t - 1) * δ ≤ E_{D₁}[c] - E_{D₀}[c] ≤ (2 : ℚ) ^ t * δ`. -/
theorem stochDom_advantage_bounds {n t : ℕ} {D₀ D₁ : FinDist ℚ (BitString n)}
    (hdom : StochDom D₀ D₁) (c : Circuit Boolean.signature n 1) (ht : c.notCount ≤ t) {δ : ℚ}
    (hmono : ∀ M : Circuit Monotone.signature n 1,
      M.size ≤ (t + 1) * c.size + t → M.depth ≤ c.depth + t + 1 →
      D₁.probBool (evalMono M) - D₀.probBool (evalMono M) ≤ δ) :
    -((2 : ℚ) ^ t - 1) * δ ≤ D₁.probBool (evalBool c) - D₀.probBool (evalBool c) ∧
      D₁.probBool (evalBool c) - D₀.probBool (evalBool c) ≤ (2 : ℚ) ^ t * δ := by
  set t₀ := c.notCount
  have hS : t₀ = 0 ∨ 1 ≤ c.size := by
    by_cases h0 : t₀ = 0
    · exact Or.inl h0
    · exact Or.inr (Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero h0) c.notCount_le_size)
  have hsum := prob_sub_eq_chain_sum D₀ D₁ c (le_refl t₀)
  have hsize_le : (t₀ + 1) * c.size + t₀ ≤ (t + 1) * c.size + t := by
    have hm : (t₀ + 1) * c.size ≤ (t + 1) * c.size :=
      Nat.mul_le_mul_right c.size (Nat.succ_le_succ ht)
    omega
  have hpos_nonneg : ∀ k : Fin (2 ^ t₀),
      0 ≤ D₁.probBool (evalMono ((compileNestedChain t₀ c le_rfl).posTerm k)) -
        D₀.probBool (evalMono ((compileNestedChain t₀ c le_rfl).posTerm k)) := fun k =>
    sub_nonneg.mpr (hdom _ (monotone_evalMono _))
  have hneg_nonneg : ∀ k : Fin (2 ^ t₀ - 1),
      0 ≤ D₁.probBool (evalMono ((compileNestedChain t₀ c le_rfl).negTerm k)) -
        D₀.probBool (evalMono ((compileNestedChain t₀ c le_rfl).negTerm k)) := fun k =>
    sub_nonneg.mpr (hdom _ (monotone_evalMono _))
  have hpos_le : ∀ k : Fin (2 ^ t₀),
      D₁.probBool (evalMono ((compileNestedChain t₀ c le_rfl).posTerm k)) -
        D₀.probBool (evalMono ((compileNestedChain t₀ c le_rfl).posTerm k)) ≤ δ := fun k =>
    hmono _ ((compileNestedChain_posTerm_size_le t₀ c le_rfl hS k).trans hsize_le)
      ((compileNestedChain_posTerm_depth_le t₀ c le_rfl k).trans (by omega))
  have hneg_le : ∀ k : Fin (2 ^ t₀ - 1),
      D₁.probBool (evalMono ((compileNestedChain t₀ c le_rfl).negTerm k)) -
        D₀.probBool (evalMono ((compileNestedChain t₀ c le_rfl).negTerm k)) ≤ δ := fun k =>
    hmono _ ((compileNestedChain_negTerm_size_le t₀ c le_rfl hS k).trans hsize_le)
      ((compileNestedChain_negTerm_depth_le t₀ c le_rfl k).trans (by omega))
  have hδ : 0 ≤ δ := (hpos_nonneg ⟨0, Nat.two_pow_pos t₀⟩).trans (hpos_le ⟨0, Nat.two_pow_pos t₀⟩)
  have hpow_le : (2 : ℚ) ^ t₀ ≤ (2 : ℚ) ^ t := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) ht
  have hcard_neg : ((2 ^ t₀ - 1 : ℕ) : ℚ) = (2 : ℚ) ^ t₀ - 1 := by
    have h1 : 1 ≤ 2 ^ t₀ := Nat.two_pow_pos t₀
    rw [Nat.cast_sub h1]
    push_cast
    rfl
  constructor
  · have hP : (0 : ℚ) ≤ ∑ k : Fin (2 ^ t₀),
        (D₁.probBool (evalMono ((compileNestedChain t₀ c le_rfl).posTerm k)) -
          D₀.probBool (evalMono ((compileNestedChain t₀ c le_rfl).posTerm k))) :=
      Finset.sum_nonneg fun k _ => hpos_nonneg k
    have hQ : ∑ k : Fin (2 ^ t₀ - 1),
        (D₁.probBool (evalMono ((compileNestedChain t₀ c le_rfl).negTerm k)) -
          D₀.probBool (evalMono ((compileNestedChain t₀ c le_rfl).negTerm k))) ≤
        ((2 : ℚ) ^ t₀ - 1) * δ := by
      calc _ ≤ ∑ _k : Fin (2 ^ t₀ - 1), δ := Finset.sum_le_sum fun k _ => hneg_le k
        _ = ((2 ^ t₀ - 1 : ℕ) : ℚ) * δ := by simp
        _ = ((2 : ℚ) ^ t₀ - 1) * δ := by rw [hcard_neg]
    have hmono_t : ((2 : ℚ) ^ t₀ - 1) * δ ≤ ((2 : ℚ) ^ t - 1) * δ :=
      mul_le_mul_of_nonneg_right (by linarith) hδ
    linarith
  · have hQ : (0 : ℚ) ≤ ∑ k : Fin (2 ^ t₀ - 1),
        (D₁.probBool (evalMono ((compileNestedChain t₀ c le_rfl).negTerm k)) -
          D₀.probBool (evalMono ((compileNestedChain t₀ c le_rfl).negTerm k))) :=
      Finset.sum_nonneg fun k _ => hneg_nonneg k
    have hP : ∑ k : Fin (2 ^ t₀),
        (D₁.probBool (evalMono ((compileNestedChain t₀ c le_rfl).posTerm k)) -
          D₀.probBool (evalMono ((compileNestedChain t₀ c le_rfl).posTerm k))) ≤
        (2 : ℚ) ^ t₀ * δ := by
      calc _ ≤ ∑ _k : Fin (2 ^ t₀), δ := Finset.sum_le_sum fun k _ => hpos_le k
        _ = (2 : ℚ) ^ t₀ * δ := by simp
    have hmono_t : (2 : ℚ) ^ t₀ * δ ≤ (2 : ℚ) ^ t * δ :=
      mul_le_mul_of_nonneg_right hpow_le hδ
    linarith

/-- Size-only variant of `stochDom_advantage_bounds` (dropping the depth condition). -/
theorem stochDom_advantage_bounds_of_size {n t : ℕ} {D₀ D₁ : FinDist ℚ (BitString n)}
    (hdom : StochDom D₀ D₁) (c : Circuit Boolean.signature n 1) (ht : c.notCount ≤ t) {δ : ℚ}
    (hmono : ∀ M : Circuit Monotone.signature n 1,
      M.size ≤ (t + 1) * c.size + t →
      D₁.probBool (evalMono M) - D₀.probBool (evalMono M) ≤ δ) :
    -((2 : ℚ) ^ t - 1) * δ ≤ D₁.probBool (evalBool c) - D₀.probBool (evalBool c) ∧
      D₁.probBool (evalBool c) - D₀.probBool (evalBool c) ≤ (2 : ℚ) ^ t * δ :=
  stochDom_advantage_bounds hdom c ht fun M hs _ => hmono M hs

/-- Balanced-mixture accuracy `(1 / 2) * E_{D₁}[f] + (1 / 2) * (1 - E_{D₀}[f])` for distinguishing
`D₁` (label `1`) from `D₀` (label `0`). -/
@[expose] def balancedMixtureAccuracy {n : ℕ} (D₀ D₁ : FinDist ℚ (BitString n))
    (f : BitString n → Bool) : ℚ :=
  (1 / 2) * D₁.probBool f + (1 / 2) * (1 - D₀.probBool f)

/-- Balanced-mixture version of `stochDom_advantage_bounds`: if every monotone circuit of size
`≤ (t + 1) * c.size + t` and depth `≤ c.depth + t + 1` has balanced-mixture accuracy `≤ 1 / 2 + δ`,
then `1 / 2 - ((2 : ℚ) ^ t - 1) * δ ≤ balancedMixtureAccuracy D₀ D₁ (evalBool c) ≤
1 / 2 + (2 : ℚ) ^ t * δ`. -/
theorem stochDom_balancedMixture_bounds {n t : ℕ} {D₀ D₁ : FinDist ℚ (BitString n)}
    (hdom : StochDom D₀ D₁) (c : Circuit Boolean.signature n 1) (ht : c.notCount ≤ t) {δ : ℚ}
    (hmono : ∀ M : Circuit Monotone.signature n 1,
      M.size ≤ (t + 1) * c.size + t → M.depth ≤ c.depth + t + 1 →
      balancedMixtureAccuracy D₀ D₁ (evalMono M) ≤ 1 / 2 + δ) :
    1 / 2 - ((2 : ℚ) ^ t - 1) * δ ≤ balancedMixtureAccuracy D₀ D₁ (evalBool c) ∧
      balancedMixtureAccuracy D₀ D₁ (evalBool c) ≤ 1 / 2 + (2 : ℚ) ^ t * δ := by
  have hbound := stochDom_advantage_bounds hdom c ht (δ := 2 * δ) fun M hs hd => by
    have := hmono M hs hd
    unfold balancedMixtureAccuracy at this
    linarith
  unfold balancedMixtureAccuracy
  constructor <;> linarith

/-! ### FKG positive association (via Mathlib `fkg`) and product-measure correlation bounds -/

/-- The FKG lattice condition `μ(x) μ(y) ≤ μ(x ⊔ y) μ(x ⊓ y)` on the Boolean cube `{0, 1}^n`. -/
@[expose] def SatisfiesFKG {n : ℕ} (μ : FinDist ℚ (BitString n)) : Prop :=
  ∀ x y : BitString n, μ.pmf x * μ.pmf y ≤ μ.pmf (x ⊔ y) * μ.pmf (x ⊓ y)

/-- Positive association: every pair of monotone Boolean functions has nonnegative covariance. -/
@[expose] def PositivelyAssociated {n : ℕ} (μ : FinDist ℚ (BitString n)) : Prop :=
  ∀ f g : BitString n → Bool, Monotone f → Monotone g → 0 ≤ μ.cov f g

/-- **Finite-cube FKG inequality over `ℚ`:** every distribution satisfying the FKG lattice
condition (including zero point masses) is positively associated, derived from Mathlib's `fkg`. -/
theorem fkg_of_satisfiesFKG {n : ℕ} {μ : FinDist ℚ (BitString n)} (hfkg : SatisfiesFKG μ) :
    PositivelyAssociated μ := by
  intro f g hf hg
  have h := fkg (μ := μ.pmf) (f := fun x => boolToRat (f x)) (g := fun x => boolToRat (g x))
    (fun x => μ.nonneg x) (fun x => boolToRat_nonneg (f x)) (fun x => boolToRat_nonneg (g x))
    (fun _ _ hxy => boolToRat_mono (hf hxy)) (fun _ _ hxy => boolToRat_mono (hg hxy))
    (fun a b => by rw [mul_comm (μ.pmf (a ⊓ b))]; exact hfkg a b)
  have hprod : ∀ x, boolToRat (f x) * boolToRat (g x) = boolToRat (f x && g x) := fun x => by
    cases f x <;> cases g x <;> norm_num
  simp_rw [hprod] at h
  rw [μ.sum_eq_one, one_mul] at h
  simp only [FinDist.cov, FinDist.probBool_eq_expect_ite, FinDist.expect]
  exact sub_nonneg.mpr h

/-- Product Bernoulli distribution `⊗_i Bernoulli(p i)` on `BitString n` over `ℚ`. -/
@[expose] def prodDist {n : ℕ} (p : Fin n → ℚ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
    FinDist ℚ (BitString n) where
  pmf x := ∏ i : Fin n, if x i then p i else 1 - p i
  nonneg x := Finset.prod_nonneg fun i _ => by
    have := hp i
    split_ifs <;> linarith
  sum_eq_one := by
    have := (Fintype.prod_sum (fun (i : Fin n) (b : Bool) => if b then p i else 1 - p i)).symm
    rw [this]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [Fintype.sum_bool]
    simp

/-- Every product Bernoulli distribution satisfies the FKG lattice condition with equality. -/
theorem satisfiesFKG_prodDist {n : ℕ} (p : Fin n → ℚ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
    SatisfiesFKG (prodDist p hp) := by
  intro x y
  simp only [prodDist, ← Finset.prod_mul_distrib]
  refine le_of_eq (Finset.prod_congr rfl fun i _ => ?_)
  change (if x i then p i else 1 - p i) * (if y i then p i else 1 - p i) =
    (if (x i || y i) then p i else 1 - p i) * (if (x i && y i) then p i else 1 - p i)
  cases x i <;> cases y i <;> simp [mul_comm]

/-- Uniform distribution on `BitString n` (`p i = 1 / 2`). -/
@[expose] def uniformDist (n : ℕ) : FinDist ℚ (BitString n) :=
  prodDist (fun _ => 1 / 2) (fun _ => by norm_num)

private theorem uniformDist_pmf (n : ℕ) (x : BitString n) :
    (uniformDist n).pmf x = 1 / (2 : ℚ) ^ n := by
  simp only [uniformDist, prodDist]
  have hterm : ∀ i : Fin n, (if x i then (1 / 2 : ℚ) else 1 - 1 / 2) = 1 / 2 := by
    intro i; cases x i <;> norm_num
  rw [Finset.prod_congr rfl fun i _ => hterm i]
  simp

/-- **Sharp asymmetric covariance bound under positive association** (original `+1`-NOT refinement
using `compileNestedChain`). -/
theorem cov_bounds_of_positivelyAssociated {n t : ℕ} {μ : FinDist ℚ (BitString n)}
    (hpa : PositivelyAssociated μ) {f : BitString n → Bool} (hf : Monotone f)
    (c : Circuit Boolean.signature n 1) (ht : c.notCount ≤ t) {ε : ℚ}
    (hmono : ∀ M : Circuit Monotone.signature n 1,
      M.size ≤ (t + 1) * c.size + t → M.depth ≤ c.depth + t + 1 →
      μ.cov f (evalMono M) ≤ ε) :
    -((2 : ℚ) ^ t - 1) * ε ≤ μ.cov f (evalBool c) ∧
      μ.cov f (evalBool c) ≤ (2 : ℚ) ^ t * ε := by
  set t₀ := c.notCount
  have hS : t₀ = 0 ∨ 1 ≤ c.size := by
    by_cases h0 : t₀ = 0
    · exact Or.inl h0
    · exact Or.inr (Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero h0) c.notCount_le_size)
  have hcov_id : μ.cov f (evalBool c) =
      ∑ k : Fin (2 ^ t₀), μ.cov f (evalMono ((compileNestedChain t₀ c le_rfl).posTerm k)) -
      ∑ k : Fin (2 ^ t₀ - 1), μ.cov f (evalMono ((compileNestedChain t₀ c le_rfl).negTerm k)) := by
    have hpt_fg : ∀ x, boolToRat (f x && evalBool c x) =
        ∑ k : Fin (2 ^ t₀),
          boolToRat (f x && evalMono ((compileNestedChain t₀ c le_rfl).posTerm k) x) -
        ∑ k : Fin (2 ^ t₀ - 1),
          boolToRat (f x && evalMono ((compileNestedChain t₀ c le_rfl).negTerm k) x) := by
      intro x
      cases hfx : f x
      · simp
      · simpa only [Bool.true_and] using compileNestedChain_eval_eq_sub_rat t₀ c le_rfl x
    have h1 : μ.probBool (fun x => f x && evalBool c x) =
        ∑ k : Fin (2 ^ t₀),
          μ.probBool (fun x => f x && evalMono ((compileNestedChain t₀ c le_rfl).posTerm k) x) -
        ∑ k : Fin (2 ^ t₀ - 1),
          μ.probBool (fun x => f x && evalMono ((compileNestedChain t₀ c le_rfl).negTerm k) x) := by
      simp only [probBool_eq_expect_boolToRat, hpt_fg, μ.expect_sub, μ.expect_sum]
    have h2 : μ.probBool (evalBool c) =
        ∑ k : Fin (2 ^ t₀), μ.probBool (evalMono ((compileNestedChain t₀ c le_rfl).posTerm k)) -
        ∑ k : Fin (2 ^ t₀ - 1),
          μ.probBool (evalMono ((compileNestedChain t₀ c le_rfl).negTerm k)) := by
      simp only [probBool_eq_expect_boolToRat, compileNestedChain_eval_eq_sub_rat t₀ c le_rfl,
        μ.expect_sub, μ.expect_sum]
    unfold FinDist.cov
    rw [h1, h2, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  have hsize_le : (t₀ + 1) * c.size + t₀ ≤ (t + 1) * c.size + t := by
    have hm : (t₀ + 1) * c.size ≤ (t + 1) * c.size :=
      Nat.mul_le_mul_right c.size (Nat.succ_le_succ ht)
    omega
  have hpos_nn : ∀ k : Fin (2 ^ t₀),
      0 ≤ μ.cov f (evalMono ((compileNestedChain t₀ c le_rfl).posTerm k)) := fun k =>
    hpa f _ hf (monotone_evalMono _)
  have hneg_nn : ∀ k : Fin (2 ^ t₀ - 1),
      0 ≤ μ.cov f (evalMono ((compileNestedChain t₀ c le_rfl).negTerm k)) := fun k =>
    hpa f _ hf (monotone_evalMono _)
  have hpos_le : ∀ k : Fin (2 ^ t₀),
      μ.cov f (evalMono ((compileNestedChain t₀ c le_rfl).posTerm k)) ≤ ε := fun k =>
    hmono _ ((compileNestedChain_posTerm_size_le t₀ c le_rfl hS k).trans hsize_le)
      ((compileNestedChain_posTerm_depth_le t₀ c le_rfl k).trans (by omega))
  have hneg_le : ∀ k : Fin (2 ^ t₀ - 1),
      μ.cov f (evalMono ((compileNestedChain t₀ c le_rfl).negTerm k)) ≤ ε := fun k =>
    hmono _ ((compileNestedChain_negTerm_size_le t₀ c le_rfl hS k).trans hsize_le)
      ((compileNestedChain_negTerm_depth_le t₀ c le_rfl k).trans (by omega))
  have hε : 0 ≤ ε := (hpos_nn ⟨0, Nat.two_pow_pos t₀⟩).trans (hpos_le ⟨0, Nat.two_pow_pos t₀⟩)
  have hpow_le : (2 : ℚ) ^ t₀ ≤ (2 : ℚ) ^ t := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) ht
  have hcard_neg : ((2 ^ t₀ - 1 : ℕ) : ℚ) = (2 : ℚ) ^ t₀ - 1 := by
    have h1 : 1 ≤ 2 ^ t₀ := Nat.two_pow_pos t₀
    rw [Nat.cast_sub h1]; push_cast; rfl
  constructor
  · have hP : (0 : ℚ) ≤ ∑ k : Fin (2 ^ t₀),
        μ.cov f (evalMono ((compileNestedChain t₀ c le_rfl).posTerm k)) :=
      Finset.sum_nonneg fun k _ => hpos_nn k
    have hQ : ∑ k : Fin (2 ^ t₀ - 1),
        μ.cov f (evalMono ((compileNestedChain t₀ c le_rfl).negTerm k)) ≤
        ((2 : ℚ) ^ t₀ - 1) * ε := by
      calc _ ≤ ∑ _k : Fin (2 ^ t₀ - 1), ε := Finset.sum_le_sum fun k _ => hneg_le k
        _ = ((2 ^ t₀ - 1 : ℕ) : ℚ) * ε := by simp
        _ = ((2 : ℚ) ^ t₀ - 1) * ε := by rw [hcard_neg]
    have hm : ((2 : ℚ) ^ t₀ - 1) * ε ≤ ((2 : ℚ) ^ t - 1) * ε :=
      mul_le_mul_of_nonneg_right (by linarith) hε
    linarith
  · have hQ : (0 : ℚ) ≤ ∑ k : Fin (2 ^ t₀ - 1),
        μ.cov f (evalMono ((compileNestedChain t₀ c le_rfl).negTerm k)) :=
      Finset.sum_nonneg fun k _ => hneg_nn k
    have hP : ∑ k : Fin (2 ^ t₀),
        μ.cov f (evalMono ((compileNestedChain t₀ c le_rfl).posTerm k)) ≤
        (2 : ℚ) ^ t₀ * ε := by
      calc _ ≤ ∑ _k : Fin (2 ^ t₀), ε := Finset.sum_le_sum fun k _ => hpos_le k
        _ = (2 : ℚ) ^ t₀ * ε := by simp
    have hm : (2 : ℚ) ^ t₀ * ε ≤ (2 : ℚ) ^ t * ε :=
      mul_le_mul_of_nonneg_right hpow_le hε
    linarith

/-- **FKG agreement bound for negation-limited circuits:** for any FKG distribution `μ` and balanced
monotone `f`, `1 / 2 - ((2 : ℚ) ^ t - 1) * δ ≤ Pr_μ[c = f] ≤ 1 / 2 + (2 : ℚ) ^ t * δ`. -/
theorem fkg_agreeProb_bounds {n t : ℕ} {μ : FinDist ℚ (BitString n)} (hfkg : SatisfiesFKG μ)
    {f : BitString n → Bool} (hf : Monotone f) (hbal : μ.probBool f = 1 / 2)
    (c : Circuit Boolean.signature n 1) (ht : c.notCount ≤ t) {δ : ℚ}
    (hmono : ∀ M : Circuit Monotone.signature n 1,
      M.size ≤ (t + 1) * c.size + t → M.depth ≤ c.depth + t + 1 →
      μ.agreeProb f (evalMono M) ≤ 1 / 2 + δ) :
    1 / 2 - ((2 : ℚ) ^ t - 1) * δ ≤ μ.agreeProb f (evalBool c) ∧
      μ.agreeProb f (evalBool c) ≤ 1 / 2 + (2 : ℚ) ^ t * δ := by
  have hcov := cov_bounds_of_positivelyAssociated (fkg_of_satisfiesFKG hfkg) hf c ht
    (ε := δ / 2) fun M hs hd => by
      have := hmono M hs hd
      rw [μ.agreeProb_eq_half_add_two_cov hbal] at this
      linarith
  rw [μ.agreeProb_eq_half_add_two_cov hbal]
  constructor <;> linarith

/-- **Harris/FKG product-measure corollary:** `fkg_agreeProb_bounds` specialized to any product
measure `⊗_i Bernoulli(p i)`. -/
theorem prodDist_agreeProb_bounds {n t : ℕ} (p : Fin n → ℚ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    {f : BitString n → Bool} (hf : Monotone f) (hbal : (prodDist p hp).probBool f = 1 / 2)
    (c : Circuit Boolean.signature n 1) (ht : c.notCount ≤ t) {δ : ℚ}
    (hmono : ∀ M : Circuit Monotone.signature n 1,
      M.size ≤ (t + 1) * c.size + t → M.depth ≤ c.depth + t + 1 →
      (prodDist p hp).agreeProb f (evalMono M) ≤ 1 / 2 + δ) :
    1 / 2 - ((2 : ℚ) ^ t - 1) * δ ≤ (prodDist p hp).agreeProb f (evalBool c) ∧
      (prodDist p hp).agreeProb f (evalBool c) ≤ 1 / 2 + (2 : ℚ) ^ t * δ :=
  fkg_agreeProb_bounds (satisfiesFKG_prodDist p hp) hf hbal c ht hmono

/-! ### Sharpness of the abstract `(2 ^ t, 2 ^ t - 1)` alternating-monotone-difference bound -/

private theorem monotone_val_equivFin (t : ℕ) :
    Monotone (fun z : BitString t => (BitString.equivFin t z : ℕ)) := by
  intro z₁ z₂ hz
  dsimp only
  rw [BitString.val_equivFin_eq_sum, BitString.val_equivFin_eq_sum]
  refine Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ ?_
  have hi := hz i
  cases h1 : z₁ i <;> cases h2 : z₂ i
  · exact le_rfl
  · exact Nat.zero_le 1
  · rw [h1, h2] at hi; exact Bool.noConfusion (Bool.le_iff_imp.mp hi rfl)
  · exact le_rfl

/-- Dictator target `f(x) = x 0` on `t + 1` Boolean inputs (computable with `0` NOT gates). -/
@[expose] def dictator0 (t : ℕ) (x : BitString (t + 1)) : Bool :=
  x 0

private theorem monotone_dictator0 (t : ℕ) : Monotone (dictator0 t) :=
  fun _ _ hxy => hxy 0

/-- Monotone threshold chain `U_k(x) = 1[equivFin t (tail x) ≥ k]` on `t + 1` Boolean inputs. -/
private def sharpU (t k : ℕ) (x : BitString (t + 1)) : Bool :=
  decide (k ≤ (BitString.equivFin t (fun i : Fin t => x i.succ) : ℕ))

private theorem monotone_sharpU (t k : ℕ) : Monotone (sharpU t k) := by
  intro x y hxy
  simp only [sharpU, Bool.le_iff_imp, decide_eq_true_eq]
  intro hk
  exact hk.trans (monotone_val_equivFin t fun i => hxy i.succ)

/-- Upper-bound sharpness family `P⁺_k(x) = (x 0 ∧ U_k(x)) ∨ U_{k+1}(x)`. -/
def sharpPosP (t : ℕ) (k : Fin (2 ^ t)) (x : BitString (t + 1)) : Bool :=
  (x 0 && sharpU t k.val x) || sharpU t (k.val + 1) x

/-- Upper-bound sharpness family `Q⁺_k(x) = U_{k+1}(x)`. -/
def sharpPosQ (t : ℕ) (k : Fin (2 ^ t - 1)) (x : BitString (t + 1)) : Bool :=
  sharpU t (k.val + 1) x

/-- Lower-bound sharpness family `P⁻_k(x) = U_k(x)`. -/
def sharpNegP (t : ℕ) (k : Fin (2 ^ t)) (x : BitString (t + 1)) : Bool :=
  sharpU t k.val x

/-- Lower-bound sharpness family `Q⁻_k(x) = (x 0 ∧ U_k(x)) ∨ U_{k+1}(x)`. -/
def sharpNegQ (t : ℕ) (k : Fin (2 ^ t - 1)) (x : BitString (t + 1)) : Bool :=
  (x 0 && sharpU t k.val x) || sharpU t (k.val + 1) x

/-- Boolean function realized by the lower-bound sharpness difference `∑ P⁻_k - ∑ Q⁻_k`, namely
`(⋀_{i=1}^t x_i) ∨ ¬x_0` (computable with `1` NOT gate for every `t`). -/
@[expose] def sharpNegFn (t : ℕ) (x : BitString (t + 1)) : Bool :=
  decide ((BitString.equivFin t (fun i : Fin t => x i.succ) : ℕ) = 2 ^ t - 1) || !x 0

private theorem monotone_sharpPosP (t : ℕ) (k : Fin (2 ^ t)) : Monotone (sharpPosP t k) := by
  intro x y hxy
  have hx0 : x 0 ≤ y 0 := hxy 0
  have hu1 : sharpU t k.val x ≤ sharpU t k.val y := monotone_sharpU t k.val hxy
  have hu2 : sharpU t (k.val + 1) x ≤ sharpU t (k.val + 1) y := monotone_sharpU t (k.val + 1) hxy
  dsimp only [sharpPosP]
  revert hx0 hu1 hu2
  cases x 0 <;> cases y 0 <;> cases sharpU t k.val x <;> cases sharpU t k.val y <;>
    cases sharpU t (k.val + 1) x <;> cases sharpU t (k.val + 1) y <;> decide

private theorem monotone_sharpPosQ (t : ℕ) (k : Fin (2 ^ t - 1)) : Monotone (sharpPosQ t k) :=
  monotone_sharpU t (k.val + 1)

private theorem monotone_sharpNegP (t : ℕ) (k : Fin (2 ^ t)) : Monotone (sharpNegP t k) :=
  monotone_sharpU t k.val

private theorem monotone_sharpNegQ (t : ℕ) (k : Fin (2 ^ t - 1)) : Monotone (sharpNegQ t k) :=
  monotone_sharpPosP t ⟨k.val, by omega⟩

private theorem cov_dictator0_eq {t : ℕ} (g : BitString (t + 1) → Bool) :
    (uniformDist (t + 1)).cov (dictator0 t) g =
      (1 / (2 : ℚ) ^ (t + 2)) *
        ∑ z : BitString t,
          (boolToRat (g (Fin.cons true z)) - boolToRat (g (Fin.cons false z))) := by
  let split : Bool × BitString t ≃ BitString (t + 1) :=
    { toFun := fun p => Fin.cons p.1 p.2
      invFun := fun x => (x 0, fun i => x i.succ)
      left_inv := fun ⟨b, y⟩ => by ext <;> simp
      right_inv := fun x => by
        funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp }
  have hprob : ∀ h : BitString (t + 1) → Bool,
      (uniformDist (t + 1)).probBool h =
        (1 / (2 : ℚ) ^ (t + 1)) *
          ∑ z : BitString t,
            (boolToRat (h (Fin.cons true z)) + boolToRat (h (Fin.cons false z))) := by
    intro h
    simp only [FinDist.probBool_eq_expect_ite, FinDist.expect, uniformDist_pmf, ← Finset.mul_sum]
    congr 1
    rw [← Equiv.sum_comp split, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Fintype.sum_bool]
    rfl
  have hf : (uniformDist (t + 1)).probBool (dictator0 t) = 1 / 2 := by
    rw [hprob]
    simp only [dictator0, Fin.cons_zero, boolToRat_true, boolToRat_false, add_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    push_cast
    rw [pow_succ]
    field_simp
  have hfg : (uniformDist (t + 1)).probBool (fun x => dictator0 t x && g x) =
      (1 / (2 : ℚ) ^ (t + 1)) * ∑ z : BitString t, boolToRat (g (Fin.cons true z)) := by
    rw [hprob]
    congr 1
    refine Finset.sum_congr rfl fun z _ => by
      simp [dictator0]
  unfold FinDist.cov
  rw [hfg, hf, hprob g, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hpow : (2 : ℚ) ^ (t + 2) = 2 * (2 : ℚ) ^ (t + 1) := by ring
  rw [hpow]
  field_simp
  ring

private theorem sharpU_cov_eq_zero (t k : ℕ) :
    (uniformDist (t + 1)).cov (dictator0 t) (sharpU t k) = 0 := by
  rw [cov_dictator0_eq]
  have hzero : ∀ z : BitString t,
      boolToRat (sharpU t k (Fin.cons true z)) - boolToRat (sharpU t k (Fin.cons false z)) = 0 := by
    intro z
    simp [sharpU]
  simp [hzero]

private theorem sharpPosP_cov_eq (t : ℕ) (k : Fin (2 ^ t)) :
    (uniformDist (t + 1)).cov (dictator0 t) (sharpPosP t k) = 1 / (2 : ℚ) ^ (t + 2) := by
  rw [cov_dictator0_eq]
  have hsum : ∑ z : BitString t,
      (boolToRat (sharpPosP t k (Fin.cons true z)) -
        boolToRat (sharpPosP t k (Fin.cons false z))) = 1 := by
    rw [Fintype.sum_eq_single ((BitString.equivFin t).symm k)]
    · simp only [sharpPosP, sharpU, Fin.cons_zero, Fin.cons_succ, Equiv.apply_symm_apply,
        le_refl, decide_true, Bool.true_and, Bool.false_and, Bool.false_or]
      have hlt : ¬ (k.val + 1 ≤ k.val) := by omega
      simp [hlt]
    · intro z hz
      have hne : (BitString.equivFin t z : ℕ) ≠ k.val := fun heq =>
        hz ((BitString.equivFin t).injective
          ((Fin.ext heq).trans ((BitString.equivFin t).apply_symm_apply k).symm))
      simp only [sharpPosP, sharpU, Fin.cons_zero, Fin.cons_succ, Bool.true_and, Bool.false_and,
        Bool.false_or]
      by_cases hle : k.val ≤ (BitString.equivFin t z : ℕ)
      · have hle1 : k.val + 1 ≤ (BitString.equivFin t z : ℕ) := by omega
        simp [hle, hle1]
      · have hle1 : ¬ (k.val + 1 ≤ (BitString.equivFin t z : ℕ)) := by omega
        simp [hle, hle1]
  rw [hsum, mul_one]

private theorem sharpPos_sum_eq (t : ℕ) (x : BitString (t + 1)) :
    ∑ k : Fin (2 ^ t), boolToRat (sharpPosP t k x) -
      ∑ k : Fin (2 ^ t - 1), boolToRat (sharpPosQ t k x) =
      boolToRat (dictator0 t x) := by
  have h2pos : 0 < 2 ^ t := Nat.two_pow_pos t
  have heq : 2 ^ t = (2 ^ t - 1) + 1 := by omega
  let e : Fin ((2 ^ t - 1) + 1) ≃ Fin (2 ^ t) := finCongr heq.symm
  rw [← Equiv.sum_comp e, Fin.sum_univ_castSucc]
  have hsub : (∑ i : Fin (2 ^ t - 1), boolToRat (sharpPosP t (e i.castSucc) x) +
      boolToRat (sharpPosP t (e (Fin.last _)) x)) -
      ∑ k : Fin (2 ^ t - 1), boolToRat (sharpPosQ t k x) =
      ∑ k : Fin (2 ^ t - 1),
        (boolToRat (sharpPosP t (e k.castSucc) x) - boolToRat (sharpPosQ t k x)) +
      boolToRat (sharpPosP t (e (Fin.last _)) x) := by
    rw [Finset.sum_sub_distrib]; ring
  rw [hsub]
  set z : BitString t := fun i => x i.succ
  set vz : ℕ := (BitString.equivFin t z : ℕ)
  have hz : vz < 2 ^ t := (BitString.equivFin t z).isLt
  have hterm : ∀ k : Fin (2 ^ t - 1),
      boolToRat (sharpPosP t (e k.castSucc) x) - boolToRat (sharpPosQ t k x) =
        if vz = k.val then boolToRat (x 0) else 0 := by
    intro k
    have hkv : (e k.castSucc).val = k.val := rfl
    simp only [sharpPosP, sharpPosQ, sharpU, hkv]
    change boolToRat ((x 0 && decide (k.val ≤ vz)) || decide (k.val + 1 ≤ vz)) -
      boolToRat (decide (k.val + 1 ≤ vz)) = _
    by_cases hzk : vz = k.val
    · rw [hzk]; simp
    · by_cases hle : k.val ≤ vz
      · have hle1 : k.val + 1 ≤ vz := by omega
        simp [hzk, hle, hle1]
      · have hle1 : ¬ (k.val + 1 ≤ vz) := by omega
        simp [hzk, hle, hle1]
  have hlast : boolToRat (sharpPosP t (e (Fin.last _)) x) =
      if vz = 2 ^ t - 1 then boolToRat (x 0) else 0 := by
    have hkv : (e (Fin.last (2 ^ t - 1))).val = 2 ^ t - 1 := rfl
    simp only [sharpPosP, sharpU, hkv]
    change boolToRat ((x 0 && decide (2 ^ t - 1 ≤ vz)) ||
      decide (2 ^ t - 1 + 1 ≤ vz)) = _
    have hno : ¬ (2 ^ t - 1 + 1 ≤ vz) := by omega
    by_cases hzk : vz = 2 ^ t - 1
    · simp [hzk]
    · have hlt : ¬ (2 ^ t - 1 ≤ vz) := by omega
      simp [hzk, hlt, hno]
  simp only [hterm, hlast]
  by_cases htop : vz = 2 ^ t - 1
  · have hzero : ∑ k : Fin (2 ^ t - 1), (if vz = k.val then boolToRat (x 0) else 0) = 0 :=
      Finset.sum_eq_zero fun k _ => ite_eq_right_iff.mpr fun h => absurd h (by omega)
    rw [hzero, zero_add]
    simp [htop, dictator0]
  · have hlt : vz < 2 ^ t - 1 := by omega
    rw [Fintype.sum_eq_single ⟨vz, hlt⟩]
    · simp [htop, dictator0]
    · intro k hk
      have hne : vz ≠ k.val := fun h => hk (by ext; exact h.symm)
      simp [hne]

/-- **Sharpness of `+2 ^ t` for the abstract `(2 ^ t, 2 ^ t - 1)` alternating-monotone-difference
covariance inequality:** on `t + 1` uniform bits with monotone target `dictator0 t`, the monotone
families `sharpPosP t` and `sharpPosQ t` satisfy the pointwise identity
`∑ P⁺_k - ∑ Q⁺_k = dictator0 t`, every component has covariance at most `1 / 2 ^ (t + 2)` (in fact
`= 1 / 2 ^ (t + 2)` for `sharpPosP t` and `= 0` for `sharpPosQ t`), and their difference attains
`+2 ^ t * (1 / 2 ^ (t + 2))`. Note `dictator0 t` uses `0` NOT gates, so this witnesses sharpness of
the abstract component-wise alternating-difference bound rather than of `compileNestedChain t c`. -/
theorem alternatingDiff_pos_cov_sharp (t : ℕ) :
    let ε : ℚ := 1 / (2 : ℚ) ^ (t + 2)
    Monotone (dictator0 t) ∧
    (∀ k : Fin (2 ^ t), Monotone (sharpPosP t k)) ∧
    (∀ k : Fin (2 ^ t - 1), Monotone (sharpPosQ t k)) ∧
    (∀ x : BitString (t + 1),
      ∑ k : Fin (2 ^ t), boolToRat (sharpPosP t k x) -
        ∑ k : Fin (2 ^ t - 1), boolToRat (sharpPosQ t k x) =
        boolToRat (dictator0 t x)) ∧
    (∀ k : Fin (2 ^ t), (uniformDist (t + 1)).cov (dictator0 t) (sharpPosP t k) ≤ ε) ∧
    (∀ k : Fin (2 ^ t - 1), (uniformDist (t + 1)).cov (dictator0 t) (sharpPosQ t k) ≤ ε) ∧
    (uniformDist (t + 1)).cov (dictator0 t) (dictator0 t) = (2 : ℚ) ^ t * ε := by
  refine ⟨monotone_dictator0 t, monotone_sharpPosP t, monotone_sharpPosQ t, sharpPos_sum_eq t,
    fun k => (sharpPosP_cov_eq t k).le, fun k => ?_, ?_⟩
  · change (uniformDist (t + 1)).cov (dictator0 t) (sharpU t (k.val + 1)) ≤ 1 / (2 : ℚ) ^ (t + 2)
    rw [sharpU_cov_eq_zero]
    exact div_nonneg zero_le_one (pow_nonneg (by norm_num) _)
  · rw [cov_dictator0_eq]
    simp only [dictator0, Fin.cons_zero, boolToRat_true, boolToRat_false, sub_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    push_cast
    ring

private theorem sharpNeg_sum_eq (t : ℕ) (x : BitString (t + 1)) :
    ∑ k : Fin (2 ^ t), boolToRat (sharpNegP t k x) -
      ∑ k : Fin (2 ^ t - 1), boolToRat (sharpNegQ t k x) =
      boolToRat (sharpNegFn t x) := by
  have h2pos : 0 < 2 ^ t := Nat.two_pow_pos t
  have heq : 2 ^ t = (2 ^ t - 1) + 1 := by omega
  let e : Fin ((2 ^ t - 1) + 1) ≃ Fin (2 ^ t) := finCongr heq.symm
  rw [← Equiv.sum_comp e, Fin.sum_univ_castSucc]
  have hsub : (∑ i : Fin (2 ^ t - 1), boolToRat (sharpNegP t (e i.castSucc) x) +
      boolToRat (sharpNegP t (e (Fin.last _)) x)) -
      ∑ k : Fin (2 ^ t - 1), boolToRat (sharpNegQ t k x) =
      ∑ k : Fin (2 ^ t - 1),
        (boolToRat (sharpNegP t (e k.castSucc) x) - boolToRat (sharpNegQ t k x)) +
      boolToRat (sharpNegP t (e (Fin.last _)) x) := by
    rw [Finset.sum_sub_distrib]; ring
  rw [hsub]
  set z : BitString t := fun i => x i.succ
  set vz : ℕ := (BitString.equivFin t z : ℕ)
  have hz : vz < 2 ^ t := (BitString.equivFin t z).isLt
  have hterm : ∀ k : Fin (2 ^ t - 1),
      boolToRat (sharpNegP t (e k.castSucc) x) - boolToRat (sharpNegQ t k x) =
        if vz = k.val then boolToRat (!x 0) else 0 := by
    intro k
    have hkv : (e k.castSucc).val = k.val := rfl
    simp only [sharpNegP, sharpNegQ, sharpU, hkv]
    change boolToRat (decide (k.val ≤ vz)) -
      boolToRat ((x 0 && decide (k.val ≤ vz)) || decide (k.val + 1 ≤ vz)) = _
    by_cases hzk : vz = k.val
    · rw [hzk]
      cases x 0 <;> simp
    · by_cases hle : k.val ≤ vz
      · have hle1 : k.val + 1 ≤ vz := by omega
        simp [hzk, hle, hle1]
      · have hle1 : ¬ (k.val + 1 ≤ vz) := by omega
        simp [hzk, hle, hle1]
  have hlast : boolToRat (sharpNegP t (e (Fin.last _)) x) =
      if vz = 2 ^ t - 1 then 1 else 0 := by
    have hkv : (e (Fin.last (2 ^ t - 1))).val = 2 ^ t - 1 := rfl
    simp only [sharpNegP, sharpU, hkv]
    change boolToRat (decide (2 ^ t - 1 ≤ vz)) = _
    by_cases hzk : vz = 2 ^ t - 1
    · simp [hzk]
    · have hlt : ¬ (2 ^ t - 1 ≤ vz) := by omega
      simp [hzk, hlt]
  simp only [hterm, hlast, sharpNegFn]
  change _ = boolToRat (decide (vz = 2 ^ t - 1) || !x 0)
  by_cases htop : vz = 2 ^ t - 1
  · have hzero : ∑ k : Fin (2 ^ t - 1), (if vz = k.val then boolToRat (!x 0) else 0) = 0 :=
      Finset.sum_eq_zero fun k _ => ite_eq_right_iff.mpr fun h => absurd h (by omega)
    rw [hzero, zero_add]
    simp [htop]
  · have hlt : vz < 2 ^ t - 1 := by omega
    rw [Fintype.sum_eq_single ⟨vz, hlt⟩]
    · simp [htop]
    · intro k hk
      have hne : vz ≠ k.val := fun h => hk (by ext; exact h.symm)
      simp [hne]

/-- **Sharpness of `-(2 ^ t - 1)` for the abstract `(2 ^ t, 2 ^ t - 1)`
alternating-monotone-difference covariance inequality:** on `t + 1` uniform bits with monotone
target `dictator0 t`, the monotone families `sharpNegP t` and `sharpNegQ t` satisfy
`∑ P⁻_k - ∑ Q⁻_k = sharpNegFn t`, every component has covariance at most `1 / 2 ^ (t + 2)` (`= 0`
for `sharpNegP t` and `= 1 / 2 ^ (t + 2)` for `sharpNegQ t`), and their difference attains
`-((2 : ℚ) ^ t - 1) * (1 / 2 ^ (t + 2))`. Note `sharpNegFn t` uses only `1` NOT gate for all `t`,
so this witnesses sharpness of the abstract component-wise alternating-difference bound rather than
of `compileNestedChain t c`. -/
theorem alternatingDiff_neg_cov_sharp (t : ℕ) :
    let ε : ℚ := 1 / (2 : ℚ) ^ (t + 2)
    Monotone (dictator0 t) ∧
    (∀ k : Fin (2 ^ t), Monotone (sharpNegP t k)) ∧
    (∀ k : Fin (2 ^ t - 1), Monotone (sharpNegQ t k)) ∧
    (∀ x : BitString (t + 1),
      ∑ k : Fin (2 ^ t), boolToRat (sharpNegP t k x) -
        ∑ k : Fin (2 ^ t - 1), boolToRat (sharpNegQ t k x) =
        boolToRat (sharpNegFn t x)) ∧
    (∀ k : Fin (2 ^ t), (uniformDist (t + 1)).cov (dictator0 t) (sharpNegP t k) ≤ ε) ∧
    (∀ k : Fin (2 ^ t - 1), (uniformDist (t + 1)).cov (dictator0 t) (sharpNegQ t k) ≤ ε) ∧
    (uniformDist (t + 1)).cov (dictator0 t) (sharpNegFn t) = -((2 : ℚ) ^ t - 1) * ε := by
  refine ⟨monotone_dictator0 t, monotone_sharpNegP t, monotone_sharpNegQ t, sharpNeg_sum_eq t,
    fun k => ?_, fun k => (sharpPosP_cov_eq t ⟨k.val, by omega⟩).le, ?_⟩
  · change (uniformDist (t + 1)).cov (dictator0 t) (sharpU t k.val) ≤ 1 / (2 : ℚ) ^ (t + 2)
    rw [sharpU_cov_eq_zero]
    exact div_nonneg zero_le_one (pow_nonneg (by norm_num) _)
  · rw [cov_dictator0_eq]
    let topIdx : Fin (2 ^ t) := ⟨2 ^ t - 1, Nat.sub_lt (Nat.two_pow_pos t) Nat.zero_lt_one⟩
    let zTop : BitString t := (BitString.equivFin t).symm topIdx
    have hterm : ∀ z : BitString t,
        boolToRat (sharpNegFn t (Fin.cons true z)) - boolToRat (sharpNegFn t (Fin.cons false z)) =
          if z = zTop then 0 else -1 := by
      intro z
      simp only [sharpNegFn, Fin.cons_zero, Fin.cons_succ]
      by_cases hz : z = zTop
      · subst hz
        simp [zTop, topIdx]
      · have hne : (BitString.equivFin t z : ℕ) ≠ 2 ^ t - 1 := fun h =>
          hz ((BitString.equivFin t).injective
            ((Fin.ext h).trans ((BitString.equivFin t).apply_symm_apply topIdx).symm))
        simp [hz, hne]
    simp only [hterm, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const,
      nsmul_eq_mul, mul_neg, mul_one]
    have hcard : (Finset.univ.filter (fun z : BitString t => z ≠ zTop)).card = 2 ^ t - 1 := by
      rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    rw [hcard]
    have h1 : 1 ≤ 2 ^ t := Nat.two_pow_pos t
    rw [Nat.cast_sub h1]
    push_cast
    ring

end Cslib.Circuits.Boolean.NegationLimited
