/-
Copyright (c) 2026 Michael Amir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Circuit.Basic
public import Cslib.Computability.Circuit.Program
public import Cslib.Computability.Circuit.Signature
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Signed-input extended scalar tropical circuits, homogenization, face restriction, and ICNNs

This module defines **signed-input extended scalar tropical circuits** over
`(min, max, +, ·_{≥ 0}, ±x, ℝ)` using the canonical `Cslib.Circuits` straight-line program
framework. Compared with the monotone basis in
`CslibFrontier/Computability/Circuit/ScalarTropical/Basic.lean` (following [HertrichStargalla2026]),
this basis simultaneously allows:
* arbitrary signed affine leaves `⟨a, x⟩ + b` with `a : Fin N → ℝ` (arbitrary negative weights and
  skip-from-input connections into every layer) and finite real bias `b : ℝ`;
* nonnegative scalar multiplication gates `λ · g₁` (`λ ≥ 0`);
* binary addition gates `g₁ + g₂` (including self-addition `g₁ = g₂`);
* arbitrarily interleaved unbounded finite nonempty fan-in `max` and `min` gates.

We prove:
1. **Homogenization & `0 · g` elimination:** `homogenizeCircuit` removes all additive biases and
   `0 · g` gates without changing any complexity parameter, yielding the exact recession limit
   `lim_{M → +∞} f(M x) / M`. Any circuit approximating a positively 1-homogeneous target on a cone
   `D` up to raywise sublinear additive error (`ApproxRaywise`) homogenizes to an exact circuit on
   `D`.
2. **Exact finite-real directional-derivative face restriction:** `faceRestrictDir` computes the
   right directional derivative `D f(u; v) = lim_{t → 0^+} (f(u + t v) - f(u)) / t` of any
   bias-free circuit `C` without increasing any of the seven complexity parameters
   `(s_+, s_max, W_max, s_min, W_min, q_min, q_max)` and preserving purity and monotone
   single-variable leaves.
3. **Standard circuit transforms:** input projection / zero-padding (`mapInputsOpt`), negation
   involution (`negateCircuit`, computing `-f(x)`), double-negation (`negateCircuitNegInput`,
   computing `-f(-x)`), and affine-leaf translation (`addAffineLeaf`, `f(x) + ⟨a, x⟩ + b`).
4. **Exact neural-network embeddings:** unrestricted signed-input Amos–Xu–Kolter ReLU-ICNNs
   (`ReLUICNN`, [AmosXuKolter2017]) embed into pure `max`-circuits with
   `2 * (s_+ + s_max + W_max) ≤ s_neur * (s_neur + 7)` (no dimension factor `N`), and general
   input-convex maxout networks (`MaxoutICNN`) embed with
   `s_+ + s_max + W_max ≤ N_aff ^ 2 + 2 * N_aff`.

## Main definitions

* `Cslib.Circuits.SignedTropical.Op`, `Cslib.Circuits.SignedTropical.signature`,
  `Cslib.Circuits.SignedTropical.interpretation`, `Cslib.Circuits.SignedTropical.evalCircuit`
* `Cslib.Circuits.SignedTropical.nonnegCone`, `Cslib.Circuits.SignedTropical.ApproxRaywise`
* `Cslib.Circuits.SignedTropical.circuitAddGates`, `Cslib.Circuits.SignedTropical.circuitMaxGates`,
  `Cslib.Circuits.SignedTropical.circuitMaxWires`, `Cslib.Circuits.SignedTropical.circuitMinGates`,
  `Cslib.Circuits.SignedTropical.circuitMinWires`,
  `Cslib.Circuits.SignedTropical.circuitMinFanInProd`,
  `Cslib.Circuits.SignedTropical.circuitMaxFanInProd`
* `Cslib.Circuits.SignedTropical.StatsLe`, `Cslib.Circuits.SignedTropical.IsBiasFree`,
  `Cslib.Circuits.SignedTropical.IsNoZeroScale`, `Cslib.Circuits.SignedTropical.IsMonotoneSingleVar`
* `Cslib.Circuits.SignedTropical.homogenizeCircuit`, `Cslib.Circuits.SignedTropical.faceRestrictDir`
* `Cslib.Circuits.SignedTropical.mapInputsOpt`, `Cslib.Circuits.SignedTropical.negateCircuit`,
  `Cslib.Circuits.SignedTropical.negateCircuitNegInput`,
  `Cslib.Circuits.SignedTropical.addAffineLeaf`
* `Cslib.Circuits.SignedTropical.ReLUICNN`, `Cslib.Circuits.SignedTropical.MaxoutICNN`

## Main results

* `Cslib.Circuits.SignedTropical.homogenize_recession_tendsto`
* `Cslib.Circuits.SignedTropical.homogenize_eq_target`
* `Cslib.Circuits.SignedTropical.faceRestrictDir_tendsto`
* `Cslib.Circuits.SignedTropical.ReLUICNN.eval_toCircuit`
* `Cslib.Circuits.SignedTropical.ReLUICNN.toCircuit_complexity_le`
* `Cslib.Circuits.SignedTropical.MaxoutICNN.eval_toCircuit`
* `Cslib.Circuits.SignedTropical.MaxoutICNN.toCircuit_complexity_le`

## References

* [B. Amos, L. Xu, and J. Z. Kolter, *Input Convex Neural Networks*][AmosXuKolter2017]
* [C. Hertrich and M. Stargalla, *Tropical Circuits with Scalar Multiplication
  Gates*][HertrichStargalla2026]
* [S. Jukna and H. Seiwert, *Sorting Can Exponentially Speed Up Pure Dynamic
  Programming*][JuknaSeiwert2020]
-/

public section

namespace Cslib.Circuits.SignedTropical

open Finset Filter Topology

/-! ### Operations, signature, and finite real semantics -/

/-- Operations of the signed-input extended scalar tropical circuit basis on `ℝ^N`. -/
inductive Op (N : ℕ) where
  /-- Arbitrary signed affine leaf `⟨coeffs, x⟩ + bias` (negative coordinates allowed). -/
  | affine (coeffs : Fin N → ℝ) (bias : ℝ)
  /-- Nonnegative scalar multiplication gate `coeff · g₁` (`0 ≤ coeff`). -/
  | scale (coeff : ℝ) (hcoeff : 0 ≤ coeff)
  /-- Binary addition gate `g₁ + g₂` (including self-addition `g₁ = g₂`). -/
  | add
  /-- Unbounded finite nonempty fan-in `max` gate of arity `fanInPred + 1 ≥ 1`. -/
  | max (fanInPred : ℕ)
  /-- Unbounded finite nonempty fan-in `min` gate of arity `fanInPred + 1 ≥ 1`. -/
  | min (fanInPred : ℕ)

/-- Signature of signed-input extended scalar tropical circuits on `ℝ^N`. -/
abbrev signature (N : ℕ) : Signature where
  Op := Op N
  Arity
    | .affine _ _ => 0
    | .scale _ _ => 1
    | .add => 2
    | .max r => r + 1
    | .min r => r + 1

/-- Finite real interpretation of `signature N` at input vector `x : Fin N → ℝ`. -/
@[expose] noncomputable def interpretation {N : ℕ} (x : Fin N → ℝ) :
    Interpretation (signature N) ℝ
  | .affine a b, _ => (∑ i : Fin N, a i * x i) + b
  | .scale c _, args => c * args 0
  | .add, args => args 0 + args 1
  | .max _, args => Finset.univ.sup' Finset.univ_nonempty args
  | .min _, args => Finset.univ.inf' Finset.univ_nonempty args

/-- Evaluate a wire in a program at input vector `x : Fin N → ℝ`. -/
@[expose] noncomputable def evalWire {N g : ℕ} (P : Program (signature N) N g)
    (x : Fin N → ℝ) (w : Wire N g) : ℝ :=
  P.trace (interpretation x) x w

/-- Evaluate a single-output signed-input extended scalar tropical circuit at `x : Fin N → ℝ`. -/
@[expose] noncomputable def evalCircuit {N : ℕ} (C : Circuit (signature N) N 1)
    (x : Fin N → ℝ) : ℝ :=
  C.eval (interpretation x) x 0

theorem evalCircuit_eq_evalWire {N : ℕ} (C : Circuit (signature N) N 1) (x : Fin N → ℝ) :
    evalCircuit C x = evalWire C.program x (C.outputs 0) :=
  rfl

@[simp]
theorem evalWire_input {N g : ℕ} (P : Program (signature N) N g) (x : Fin N → ℝ) (i : Fin N) :
    evalWire P x (.input i) = x i :=
  rfl

@[simp]
theorem evalWire_gate_castSucc {N g : ℕ} (p : Program (signature N) N g)
    (line : Line (signature N) N g) (x : Fin N → ℝ) (j : Fin g) :
    evalWire (p.gate line) x (.gate j.castSucc) = evalWire p x (.gate j) := by
  simp only [evalWire, Program.trace, Wire.elim_gate, Program.eval_gate_castSucc]

theorem evalWire_gate_last {N g : ℕ} (p : Program (signature N) N g)
    (line : Line (signature N) N g) (x : Fin N → ℝ) :
    evalWire (p.gate line) x (.gate (Fin.last g)) =
      interpretation x line.op (fun i => evalWire p x (line.wires i)) := by
  simp only [evalWire, Program.trace, Wire.elim_gate, Program.eval_gate_last, Line.eval]
  rfl

/-- Standard nonnegative orthant `ℝ_{≥ 0}^N`. -/
@[expose] def nonnegCone (N : ℕ) : Set (Fin N → ℝ) :=
  { x | ∀ i : Fin N, 0 ≤ x i }

theorem smul_mem_nonnegCone {N : ℕ} {x : Fin N → ℝ} (hx : x ∈ nonnegCone N)
    {M : ℝ} (hM : 0 ≤ M) : M • x ∈ nonnegCone N :=
  fun i => mul_nonneg hM (hx i)

/-- Raywise sublinear additive error on a domain `D ⊆ ℝ^N`: for every `x ∈ D`,
`lim_{M → +∞} |f_C(M • x) - target(M • x)| / M = 0`. -/
@[expose] def ApproxRaywise {N : ℕ} (D : Set (Fin N → ℝ))
    (C : Circuit (signature N) N 1) (target : (Fin N → ℝ) → ℝ) : Prop :=
  ∀ x ∈ D,
    Tendsto (fun M : ℝ => |evalCircuit C (M • x) - target (M • x)| / M) atTop (nhds 0)

theorem ApproxRaywise.of_exact {N : ℕ} {D : Set (Fin N → ℝ)}
    {C : Circuit (signature N) N 1} {target : (Fin N → ℝ) → ℝ}
    (hcone : ∀ x ∈ D, ∀ M : ℝ, 0 < M → M • x ∈ D)
    (hex : ∀ x ∈ D, evalCircuit C x = target x) :
    ApproxRaywise D C target := by
  intro x hx
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
  simp [hex (M • x) (hcone x hx M hM)]

theorem ApproxRaywise.of_boundedError {N : ℕ} {D : Set (Fin N → ℝ)}
    {C : Circuit (signature N) N 1} {target : (Fin N → ℝ) → ℝ} {B : ℝ}
    (hcone : ∀ x ∈ D, ∀ M : ℝ, 0 < M → M • x ∈ D)
    (hb : ∀ x ∈ D, |evalCircuit C x - target x| ≤ B) :
    ApproxRaywise D C target := by
  intro x hx
  have htop : Tendsto (fun M : ℝ => B / M) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine squeeze_zero' ?_ ?_ htop
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
    exact div_nonneg (abs_nonneg _) hM.le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
    exact div_le_div_of_nonneg_right (hb (M • x) (hcone x hx M hM)) hM.le

theorem ApproxRaywise.of_sublinearL1 {N : ℕ} {D : Set (Fin N → ℝ)}
    {C : Circuit (signature N) N 1} {target : (Fin N → ℝ) → ℝ}
    (hcone : ∀ x ∈ D, ∀ M : ℝ, 0 < M → M • x ∈ D)
    (hsub : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ x ∈ D,
      R ≤ (∑ i : Fin N, |x i|) →
      |evalCircuit C x - target x| ≤ ε * (∑ i : Fin N, |x i|)) :
    ApproxRaywise D C target := by
  intro x hx
  set L : ℝ := ∑ i : Fin N, |x i| with hL_def
  by_cases hL0 : L = 0
  · have hx0 : x = 0 := by
      funext i
      have hi : |x i| ≤ L := Finset.single_le_sum (fun j _ => abs_nonneg (x j)) (Finset.mem_univ i)
      have h0 : |x i| = 0 := le_antisymm (hL0 ▸ hi) (abs_nonneg _)
      exact abs_eq_zero.mp h0
    subst hx0
    have hsmul : ∀ M : ℝ, M • (0 : Fin N → ℝ) = 0 := fun M => smul_zero M
    have hconst : Tendsto (fun M : ℝ => |evalCircuit C 0 - target 0| / M) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa only [hsmul] using hconst
  · have hLpos : 0 < L := lt_of_le_of_ne
      (Finset.sum_nonneg fun i _ => abs_nonneg (x i)) (Ne.symm hL0)
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨R, hR⟩ := hsub (ε / (2 * L)) (by positivity)
    refine ⟨max 1 (R / L), fun M hM => ?_⟩
    have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hM)
    have hML : R ≤ M * L := by
      have := le_trans (le_max_right 1 (R / L)) hM
      exact (div_le_iff₀ hLpos).mp this
    have hsum : ∑ i : Fin N, |(M • x) i| = M * L := by
      rw [hL_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hMpos]
    have herr := hR (M • x) (hcone x hx M hMpos) (hsum ▸ hML)
    rw [hsum] at herr
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (abs_nonneg _) hMpos.le)]
    have hdiv : |evalCircuit C (M • x) - target (M • x)| / M ≤ ε / 2 := by
      rw [div_le_iff₀ hMpos]
      have : ε / (2 * L) * (M * L) = ε / 2 * M := by
        have hLne : L ≠ 0 := hLpos.ne'
        field_simp
      linarith
    linarith

/-! ### Exact complexity parameters and structural predicates -/

/-- Per-operation contribution to `s_+`. -/
@[expose] def Op.addCount {N : ℕ} : Op N → ℕ
  | .add => 1
  | _ => 0

/-- Per-operation contribution to `s_max`. -/
@[expose] def Op.maxCount {N : ℕ} : Op N → ℕ
  | .max _ => 1
  | _ => 0

/-- Per-operation contribution to `W_max` (total `max`-gate fan-in). -/
@[expose] def Op.maxWireCount {N : ℕ} : Op N → ℕ
  | .max r => r + 1
  | _ => 0

/-- Per-operation contribution to `s_min`. -/
@[expose] def Op.minCount {N : ℕ} : Op N → ℕ
  | .min _ => 1
  | _ => 0

/-- Per-operation contribution to `W_min` (total `min`-gate fan-in). -/
@[expose] def Op.minWireCount {N : ℕ} : Op N → ℕ
  | .min r => r + 1
  | _ => 0

/-- Per-operation factor in `q_min = ∏_{u ∈ G_min} fanin(u)`. -/
@[expose] def Op.minFanInFactor {N : ℕ} : Op N → ℕ
  | .min r => r + 1
  | _ => 1

/-- Per-operation factor in `q_max = ∏_{u ∈ G_max} fanin(u)`. -/
@[expose] def Op.maxFanInFactor {N : ℕ} : Op N → ℕ
  | .max r => r + 1
  | _ => 1

/-- Number of binary addition gates `s_+` in a program. -/
@[expose] def addGates {N : ℕ} : ∀ {g : ℕ}, Program (signature N) N g → ℕ
  | _, .empty => 0
  | _, .gate p l => addGates p + l.op.addCount

/-- Number of `max` gates `s_max` in a program. -/
@[expose] def maxGates {N : ℕ} : ∀ {g : ℕ}, Program (signature N) N g → ℕ
  | _, .empty => 0
  | _, .gate p l => maxGates p + l.op.maxCount

/-- Total fan-in `W_max` of `max` gates in a program. -/
@[expose] def maxWires {N : ℕ} : ∀ {g : ℕ}, Program (signature N) N g → ℕ
  | _, .empty => 0
  | _, .gate p l => maxWires p + l.op.maxWireCount

/-- Number of `min` gates `s_min` in a program. -/
@[expose] def minGates {N : ℕ} : ∀ {g : ℕ}, Program (signature N) N g → ℕ
  | _, .empty => 0
  | _, .gate p l => minGates p + l.op.minCount

/-- Total fan-in `W_min` of `min` gates in a program. -/
@[expose] def minWires {N : ℕ} : ∀ {g : ℕ}, Program (signature N) N g → ℕ
  | _, .empty => 0
  | _, .gate p l => minWires p + l.op.minWireCount

/-- Product of `min`-gate fan-ins `q_min` (empty product `= 1`). -/
@[expose] def minFanInProd {N : ℕ} : ∀ {g : ℕ}, Program (signature N) N g → ℕ
  | _, .empty => 1
  | _, .gate p l => minFanInProd p * l.op.minFanInFactor

/-- Product of `max`-gate fan-ins `q_max` (empty product `= 1`). -/
@[expose] def maxFanInProd {N : ℕ} : ∀ {g : ℕ}, Program (signature N) N g → ℕ
  | _, .empty => 1
  | _, .gate p l => maxFanInProd p * l.op.maxFanInFactor

theorem minFanInProd_pos {N g : ℕ} (P : Program (signature N) N g) : 0 < minFanInProd P := by
  induction P with
  | empty => exact Nat.one_pos
  | gate p l ih =>
    refine Nat.mul_pos ih ?_
    cases l.op <;> simp [Op.minFanInFactor]

theorem maxFanInProd_pos {N g : ℕ} (P : Program (signature N) N g) : 0 < maxFanInProd P := by
  induction P with
  | empty => exact Nat.one_pos
  | gate p l ih =>
    refine Nat.mul_pos ih ?_
    cases l.op <;> simp [Op.maxFanInFactor]

/-- Binary addition gate count `s_+(C)`. -/
@[expose] def circuitAddGates {N o : ℕ} (C : Circuit (signature N) N o) : ℕ := addGates C.program
/-- `max`-gate count `s_max(C)`. -/
@[expose] def circuitMaxGates {N o : ℕ} (C : Circuit (signature N) N o) : ℕ := maxGates C.program
/-- Total `max`-gate fan-in `W_max(C)`. -/
@[expose] def circuitMaxWires {N o : ℕ} (C : Circuit (signature N) N o) : ℕ := maxWires C.program
/-- `min`-gate count `s_min(C)`. -/
@[expose] def circuitMinGates {N o : ℕ} (C : Circuit (signature N) N o) : ℕ := minGates C.program
/-- Total `min`-gate fan-in `W_min(C)`. -/
@[expose] def circuitMinWires {N o : ℕ} (C : Circuit (signature N) N o) : ℕ := minWires C.program
/-- Product of `min`-gate fan-ins `q_min(C)`. -/
@[expose] def circuitMinFanInProd {N o : ℕ} (C : Circuit (signature N) N o) : ℕ :=
  minFanInProd C.program
/-- Product of `max`-gate fan-ins `q_max(C)`. -/
@[expose] def circuitMaxFanInProd {N o : ℕ} (C : Circuit (signature N) N o) : ℕ :=
  maxFanInProd C.program

theorem circuitMinFanInProd_pos {N o : ℕ} (C : Circuit (signature N) N o) :
    0 < circuitMinFanInProd C :=
  minFanInProd_pos C.program

theorem circuitMaxFanInProd_pos {N o : ℕ} (C : Circuit (signature N) N o) :
    0 < circuitMaxFanInProd C :=
  maxFanInProd_pos C.program

/-- Componentwise `≤` comparison of all seven complexity parameters between two circuits
(possibly over different input dimensions). -/
@[expose] def StatsLe {N₁ N₂ o₁ o₂ : ℕ}
    (C₁ : Circuit (signature N₁) N₁ o₁) (C₂ : Circuit (signature N₂) N₂ o₂) : Prop :=
  circuitAddGates C₁ ≤ circuitAddGates C₂ ∧
  circuitMaxGates C₁ ≤ circuitMaxGates C₂ ∧
  circuitMaxWires C₁ ≤ circuitMaxWires C₂ ∧
  circuitMinGates C₁ ≤ circuitMinGates C₂ ∧
  circuitMinWires C₁ ≤ circuitMinWires C₂ ∧
  circuitMinFanInProd C₁ ≤ circuitMinFanInProd C₂ ∧
  circuitMaxFanInProd C₁ ≤ circuitMaxFanInProd C₂

theorem StatsLe.refl {N o : ℕ} (C : Circuit (signature N) N o) : StatsLe C C :=
  ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩

theorem StatsLe.trans {N₁ N₂ N₃ o₁ o₂ o₃ : ℕ}
    {C₁ : Circuit (signature N₁) N₁ o₁} {C₂ : Circuit (signature N₂) N₂ o₂}
    {C₃ : Circuit (signature N₃) N₃ o₃}
    (h₁ : StatsLe C₁ C₂) (h₂ : StatsLe C₂ C₃) : StatsLe C₁ C₃ :=
  ⟨h₁.1.trans h₂.1, h₁.2.1.trans h₂.2.1, h₁.2.2.1.trans h₂.2.2.1,
   h₁.2.2.2.1.trans h₂.2.2.2.1, h₁.2.2.2.2.1.trans h₂.2.2.2.2.1,
   h₁.2.2.2.2.2.1.trans h₂.2.2.2.2.2.1, h₁.2.2.2.2.2.2.trans h₂.2.2.2.2.2.2⟩

/-- Lift an operation predicate to every line of a program. -/
@[expose] def AllOps {N : ℕ} (Q : Op N → Prop) : ∀ {g : ℕ}, Program (signature N) N g → Prop
  | _, .empty => True
  | _, .gate p l => AllOps Q p ∧ Q l.op

/-- An operation is bias-free if every affine leaf has bias `0`. -/
@[expose] def Op.IsBiasFree {N : ℕ} : Op N → Prop
  | .affine _ b => b = 0
  | _ => True

/-- An operation has no zero-scaling gate (`0 · g`). -/
@[expose] def Op.IsNoZeroScale {N : ℕ} : Op N → Prop
  | .scale c _ => 0 < c
  | _ => True

/-- An operation is monotone single-variable if every affine leaf has linear part `0` or a
single positive unit coordinate `e_i` (allowing arbitrary constant biases before homogenization). -/
@[expose] def Op.IsMonotoneSingleVar {N : ℕ} : Op N → Prop
  | .affine a _ => a = 0 ∨ ∃ i : Fin N, a = fun j => if j = i then 1 else 0
  | _ => True

/-- A program has every `min`-gate of fan-in at most `2`. -/
@[expose] def Op.IsBinaryMin {N : ℕ} : Op N → Prop
  | .min r => r + 1 ≤ 2
  | _ => True

/-- A program has every `max`-gate of fan-in at most `2`. -/
@[expose] def Op.IsBinaryMax {N : ℕ} : Op N → Prop
  | .max r => r + 1 ≤ 2
  | _ => True

/-- A program is bias-free. -/
@[expose] def IsBiasFree {N g : ℕ} (P : Program (signature N) N g) : Prop :=
  AllOps Op.IsBiasFree P

/-- A program contains no `0 · g` scaling gates. -/
@[expose] def IsNoZeroScale {N g : ℕ} (P : Program (signature N) N g) : Prop :=
  AllOps Op.IsNoZeroScale P

/-- A program is monotone single-variable (affine leaves are constants or `+x_i + b`). -/
@[expose] def IsMonotoneSingleVar {N g : ℕ} (P : Program (signature N) N g) : Prop :=
  AllOps Op.IsMonotoneSingleVar P

/-- Every `min`-gate in `P` has fan-in at most `2`, hence `q_min(P) ≤ 2 ^ s_min(P)`. -/
theorem minFanInProd_le_two_pow {N g : ℕ} (P : Program (signature N) N g)
    (hbin : AllOps Op.IsBinaryMin P) :
    minFanInProd P ≤ 2 ^ minGates P := by
  induction P with
  | empty => simp [minFanInProd, minGates]
  | gate p l ih =>
    rcases hbin with ⟨hp, hl⟩
    have ihp := ih hp
    cases h : l.op with
    | min r =>
      rw [h] at hl
      simp only [minFanInProd, minGates, h, Op.minFanInFactor, Op.minCount, pow_add, pow_one]
      exact Nat.mul_le_mul ihp hl
    | affine _ _ | scale _ _ | add | max _ =>
      simp only [minFanInProd, minGates, h, Op.minFanInFactor, Op.minCount, mul_one, add_zero]
      exact ihp

/-- Every `max`-gate in `P` has fan-in at most `2`, hence `q_max(P) ≤ 2 ^ s_max(P)`. -/
theorem maxFanInProd_le_two_pow {N g : ℕ} (P : Program (signature N) N g)
    (hbin : AllOps Op.IsBinaryMax P) :
    maxFanInProd P ≤ 2 ^ maxGates P := by
  induction P with
  | empty => simp [maxFanInProd, maxGates]
  | gate p l ih =>
    rcases hbin with ⟨hp, hl⟩
    have ihp := ih hp
    cases h : l.op with
    | max r =>
      rw [h] at hl
      simp only [maxFanInProd, maxGates, h, Op.maxFanInFactor, Op.maxCount, pow_add, pow_one]
      exact Nat.mul_le_mul ihp hl
    | affine _ _ | scale _ _ | add | min _ =>
      simp only [maxFanInProd, maxGates, h, Op.maxFanInFactor, Op.maxCount, mul_one, add_zero]
      exact ihp

theorem sum_addCount_eq_addGates {N g : ℕ} (P : Program (signature N) N g) :
    (Finset.univ.filter fun j : Fin g => (P.lines j).op.addCount = 1).card = addGates P := by
  induction P with
  | empty => simp [addGates]
  | gate p l ih =>
    rw [addGates, ← ih, Finset.card_filter, Fin.sum_univ_castSucc]
    have hsum : ∑ j : Fin _, (if ((p.gate l).lines j.castSucc).op.addCount = 1 then 1 else 0) =
        ∑ j : Fin _, (if (p.lines j).op.addCount = 1 then 1 else 0) :=
      Finset.sum_congr rfl fun j _ => by simp [Program.lines]
    rw [hsum, ← Finset.card_filter]
    have hlast : ((p.gate l).lines (Fin.last _)).op = l.op := by simp [Program.lines]
    rw [hlast]
    cases l.op <;> simp [Op.addCount]

theorem sum_maxCount_eq_maxGates {N g : ℕ} (P : Program (signature N) N g) :
    (Finset.univ.filter fun j : Fin g => (P.lines j).op.maxCount = 1).card = maxGates P := by
  induction P with
  | empty => simp [maxGates]
  | gate p l ih =>
    rw [maxGates, ← ih, Finset.card_filter, Fin.sum_univ_castSucc]
    have hsum : ∑ j : Fin _, (if ((p.gate l).lines j.castSucc).op.maxCount = 1 then 1 else 0) =
        ∑ j : Fin _, (if (p.lines j).op.maxCount = 1 then 1 else 0) :=
      Finset.sum_congr rfl fun j _ => by simp [Program.lines]
    rw [hsum, ← Finset.card_filter]
    have hlast : ((p.gate l).lines (Fin.last _)).op = l.op := by simp [Program.lines]
    rw [hlast]
    cases l.op <;> simp [Op.maxCount]

theorem sum_minCount_eq_minGates {N g : ℕ} (P : Program (signature N) N g) :
    (Finset.univ.filter fun j : Fin g => (P.lines j).op.minCount = 1).card = minGates P := by
  induction P with
  | empty => simp [minGates]
  | gate p l ih =>
    rw [minGates, ← ih, Finset.card_filter, Fin.sum_univ_castSucc]
    have hsum : ∑ j : Fin _, (if ((p.gate l).lines j.castSucc).op.minCount = 1 then 1 else 0) =
        ∑ j : Fin _, (if (p.lines j).op.minCount = 1 then 1 else 0) :=
      Finset.sum_congr rfl fun j _ => by simp [Program.lines]
    rw [hsum, ← Finset.card_filter]
    have hlast : ((p.gate l).lines (Fin.last _)).op = l.op := by simp [Program.lines]
    rw [hlast]
    cases l.op <;> simp [Op.minCount]

/-! ### Helper lemmas for limits of finite `sup'` and `inf'` -/

theorem tendsto_finset_sup' {α ι : Type*} {l : Filter α} {s : Finset ι} (hs : s.Nonempty)
    {f : ι → α → ℝ} {b : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (nhds (b i))) :
    Tendsto (fun x => s.sup' hs (fun i => f i x)) l (nhds (s.sup' hs b)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa only [Finset.sup'_singleton] using hf a (Finset.mem_singleton_self a)
  | cons a t hat ht ih =>
    have ha := hf a (Finset.mem_cons_self a t)
    have hts := ih (fun i hi => hf i (Finset.mem_cons_of_mem hi))
    have hcons : (fun x => (Finset.cons a t hat).sup' (Finset.cons_nonempty hat)
        (fun i => f i x)) = (fun x => max (f a x) (t.sup' ht (fun i => f i x))) := by
      funext x; exact Finset.sup'_cons ht (fun i => f i x)
    have hconsb : (Finset.cons a t hat).sup' (Finset.cons_nonempty hat) b =
        max (b a) (t.sup' ht b) :=
      Finset.sup'_cons ht b
    rw [hcons, hconsb]
    exact ha.max hts

theorem tendsto_finset_inf' {α ι : Type*} {l : Filter α} {s : Finset ι} (hs : s.Nonempty)
    {f : ι → α → ℝ} {b : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (nhds (b i))) :
    Tendsto (fun x => s.inf' hs (fun i => f i x)) l (nhds (s.inf' hs b)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa only [Finset.inf'_singleton] using hf a (Finset.mem_singleton_self a)
  | cons a t hat ht ih =>
    have ha := hf a (Finset.mem_cons_self a t)
    have hts := ih (fun i hi => hf i (Finset.mem_cons_of_mem hi))
    have hcons : (fun x => (Finset.cons a t hat).inf' (Finset.cons_nonempty hat)
        (fun i => f i x)) = (fun x => min (f a x) (t.inf' ht (fun i => f i x))) := by
      funext x; exact Finset.inf'_cons ht (fun i => f i x)
    have hconsb : (Finset.cons a t hat).inf' (Finset.cons_nonempty hat) b =
        min (b a) (t.inf' ht b) :=
      Finset.inf'_cons ht b
    rw [hcons, hconsb]
    exact ha.min hts

private theorem sup'_div_pos {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (f : ι → ℝ) {c : ℝ} (hc : 0 < c) :
    s.sup' hs f / c = s.sup' hs (fun i => f i / c) := by
  apply le_antisymm
  · rw [div_le_iff₀ hc]
    refine Finset.sup'_le hs _ fun i hi => ?_
    rw [← div_le_iff₀ hc]
    exact Finset.le_sup' (fun j => f j / c) hi
  · refine Finset.sup'_le hs _ fun i hi => ?_
    exact div_le_div_of_nonneg_right (Finset.le_sup' f hi) hc.le

private theorem inf'_div_pos {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (f : ι → ℝ) {c : ℝ} (hc : 0 < c) :
    s.inf' hs f / c = s.inf' hs (fun i => f i / c) := by
  apply le_antisymm
  · refine Finset.le_inf' hs _ fun i hi => ?_
    exact div_le_div_of_nonneg_right (Finset.inf'_le f hi) hc.le
  · rw [le_div_iff₀ hc]
    refine Finset.le_inf' hs _ fun i hi => ?_
    rw [← le_div_iff₀ hc]
    exact Finset.inf'_le (fun j => f j / c) hi

private theorem sup'_sub_const {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (f : ι → ℝ) (c : ℝ) :
    s.sup' hs f - c = s.sup' hs (fun i => f i - c) := by
  apply le_antisymm
  · rw [sub_le_iff_le_add]
    refine Finset.sup'_le hs _ fun i hi => ?_
    rw [← sub_le_iff_le_add]
    exact Finset.le_sup' (fun j => f j - c) hi
  · refine Finset.sup'_le hs _ fun i hi => sub_le_sub_right (Finset.le_sup' f hi) c

private theorem inf'_sub_const {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (f : ι → ℝ) (c : ℝ) :
    s.inf' hs f - c = s.inf' hs (fun i => f i - c) := by
  apply le_antisymm
  · refine Finset.le_inf' hs _ fun i hi => sub_le_sub_right (Finset.inf'_le f hi) c
  · rw [le_sub_iff_add_le]
    refine Finset.le_inf' hs _ fun i hi => ?_
    rw [← le_sub_iff_add_le]
    exact Finset.inf'_le (fun j => f j - c) hi

/-! ### Lemma W1.1(1): Zero-elimination and recession homogenization -/

/-- Homogenize one line: drop affine biases and replace `0 · g` with the zero leaf `⟨0, x⟩ + 0`. -/
@[expose] noncomputable def homogenizeLine {N g : ℕ} (l : Line (signature N) N g) :
    Line (signature N) N g := by
  classical
  exact match l with
  | ⟨.affine a _, _⟩ => ⟨.affine a 0, Fin.elim0⟩
  | ⟨.scale c hc, w⟩ => if c = 0 then ⟨.affine 0 0, Fin.elim0⟩ else ⟨.scale c hc, w⟩
  | ⟨.add, w⟩ => ⟨.add, w⟩
  | ⟨.max r, w⟩ => ⟨.max r, w⟩
  | ⟨.min r, w⟩ => ⟨.min r, w⟩

/-- Homogenize a program preserving gate count and wire indexing. -/
@[expose] noncomputable def homogenizeProgram {N : ℕ} :
    ∀ {g : ℕ}, Program (signature N) N g → Program (signature N) N g
  | _, .empty => .empty
  | _, .gate p l => (homogenizeProgram p).gate (homogenizeLine l)

/-- Homogenize a single-output circuit (`C^∞`). -/
@[expose] noncomputable def homogenizeCircuit {N : ℕ} (C : Circuit (signature N) N 1) :
    Circuit (signature N) N 1 where
  size := C.size
  program := homogenizeProgram C.program
  outputs := C.outputs

theorem homogenizeProgram_isBiasFree {N g : ℕ} (P : Program (signature N) N g) :
    IsBiasFree (homogenizeProgram P) := by
  classical
  induction P with
  | empty => trivial
  | gate p l ih =>
    refine ⟨ih, ?_⟩
    rcases l with ⟨op, w⟩
    cases op with
    | affine a b => simp [homogenizeLine, Op.IsBiasFree]
    | scale c hc =>
      by_cases h0 : c = 0 <;> simp [homogenizeLine, h0, Op.IsBiasFree]
    | add | max _ | min _ => simp [homogenizeLine, Op.IsBiasFree]

theorem homogenizeProgram_isNoZeroScale {N g : ℕ} (P : Program (signature N) N g) :
    IsNoZeroScale (homogenizeProgram P) := by
  classical
  induction P with
  | empty => trivial
  | gate p l ih =>
    refine ⟨ih, ?_⟩
    rcases l with ⟨op, w⟩
    cases op with
    | scale c hc =>
      by_cases h0 : c = 0
      · simp [homogenizeLine, h0, Op.IsNoZeroScale]
      · simp only [homogenizeLine, h0, ↓reduceIte, Op.IsNoZeroScale]
        exact lt_of_le_of_ne hc (Ne.symm h0)
    | affine _ _ | add | max _ | min _ => simp [homogenizeLine, Op.IsNoZeroScale]

theorem homogenizeProgram_isMonotoneSingleVar {N g : ℕ} (P : Program (signature N) N g)
    (hm : IsMonotoneSingleVar P) :
    IsMonotoneSingleVar (homogenizeProgram P) := by
  classical
  induction P with
  | empty => trivial
  | gate p l ih =>
    rcases hm with ⟨hmp, hml⟩
    refine ⟨ih hmp, ?_⟩
    rcases l with ⟨op, w⟩
    cases op with
    | affine a b => simpa [homogenizeLine, Op.IsMonotoneSingleVar] using hml
    | scale c hc =>
      by_cases h0 : c = 0 <;> simp [homogenizeLine, h0, Op.IsMonotoneSingleVar]
    | add | max _ | min _ => simp [homogenizeLine, Op.IsMonotoneSingleVar]

theorem homogenizeProgram_addGates {N g : ℕ} (P : Program (signature N) N g) :
    addGates (homogenizeProgram P) = addGates P := by
  classical
  induction P with
  | empty => rfl
  | gate p l ih =>
    rcases l with ⟨op, w⟩
    cases op with
    | scale c hc => by_cases h0 : c = 0 <;> simp [homogenizeProgram, homogenizeLine, addGates, h0,
        Op.addCount, ih]
    | affine _ _ | add | max _ | min _ =>
      simp [homogenizeProgram, homogenizeLine, addGates, Op.addCount, ih]

theorem homogenizeProgram_maxGates {N g : ℕ} (P : Program (signature N) N g) :
    maxGates (homogenizeProgram P) = maxGates P := by
  classical
  induction P with
  | empty => rfl
  | gate p l ih =>
    rcases l with ⟨op, w⟩
    cases op with
    | scale c hc => by_cases h0 : c = 0 <;> simp [homogenizeProgram, homogenizeLine, maxGates, h0,
        Op.maxCount, ih]
    | affine _ _ | add | max _ | min _ =>
      simp [homogenizeProgram, homogenizeLine, maxGates, Op.maxCount, ih]

theorem homogenizeProgram_maxWires {N g : ℕ} (P : Program (signature N) N g) :
    maxWires (homogenizeProgram P) = maxWires P := by
  classical
  induction P with
  | empty => rfl
  | gate p l ih =>
    rcases l with ⟨op, w⟩
    cases op with
    | scale c hc => by_cases h0 : c = 0 <;> simp [homogenizeProgram, homogenizeLine, maxWires, h0,
        Op.maxWireCount, ih]
    | affine _ _ | add | max _ | min _ =>
      simp [homogenizeProgram, homogenizeLine, maxWires, Op.maxWireCount, ih]

theorem homogenizeProgram_minGates {N g : ℕ} (P : Program (signature N) N g) :
    minGates (homogenizeProgram P) = minGates P := by
  classical
  induction P with
  | empty => rfl
  | gate p l ih =>
    rcases l with ⟨op, w⟩
    cases op with
    | scale c hc => by_cases h0 : c = 0 <;> simp [homogenizeProgram, homogenizeLine, minGates, h0,
        Op.minCount, ih]
    | affine _ _ | add | max _ | min _ =>
      simp [homogenizeProgram, homogenizeLine, minGates, Op.minCount, ih]

theorem homogenizeProgram_minWires {N g : ℕ} (P : Program (signature N) N g) :
    minWires (homogenizeProgram P) = minWires P := by
  classical
  induction P with
  | empty => rfl
  | gate p l ih =>
    rcases l with ⟨op, w⟩
    cases op with
    | scale c hc => by_cases h0 : c = 0 <;> simp [homogenizeProgram, homogenizeLine, minWires, h0,
        Op.minWireCount, ih]
    | affine _ _ | add | max _ | min _ =>
      simp [homogenizeProgram, homogenizeLine, minWires, Op.minWireCount, ih]

theorem homogenizeProgram_minFanInProd {N g : ℕ} (P : Program (signature N) N g) :
    minFanInProd (homogenizeProgram P) = minFanInProd P := by
  classical
  induction P with
  | empty => rfl
  | gate p l ih =>
    rcases l with ⟨op, w⟩
    cases op with
    | scale c hc => by_cases h0 : c = 0 <;> simp [homogenizeProgram, homogenizeLine, minFanInProd,
        h0, Op.minFanInFactor, ih]
    | affine _ _ | add | max _ | min _ =>
      simp [homogenizeProgram, homogenizeLine, minFanInProd, Op.minFanInFactor, ih]

theorem homogenizeProgram_maxFanInProd {N g : ℕ} (P : Program (signature N) N g) :
    maxFanInProd (homogenizeProgram P) = maxFanInProd P := by
  classical
  induction P with
  | empty => rfl
  | gate p l ih =>
    rcases l with ⟨op, w⟩
    cases op with
    | scale c hc => by_cases h0 : c = 0 <;> simp [homogenizeProgram, homogenizeLine, maxFanInProd,
        h0, Op.maxFanInFactor, ih]
    | affine _ _ | add | max _ | min _ =>
      simp [homogenizeProgram, homogenizeLine, maxFanInProd, Op.maxFanInFactor, ih]

theorem homogenizeCircuit_statsLe {N : ℕ} (C : Circuit (signature N) N 1) :
    StatsLe (homogenizeCircuit C) C := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (homogenizeProgram_addGates C.program).le
  · exact (homogenizeProgram_maxGates C.program).le
  · exact (homogenizeProgram_maxWires C.program).le
  · exact (homogenizeProgram_minGates C.program).le
  · exact (homogenizeProgram_minWires C.program).le
  · exact (homogenizeProgram_minFanInProd C.program).le
  · exact (homogenizeProgram_maxFanInProd C.program).le

/-- **Lemma W1.1(1) (wire-level recession limit):**
`evalWire P (M • x) w / M → evalWire P^∞ x w`. -/
theorem evalWire_homogenize_tendsto {N g : ℕ} (P : Program (signature N) N g)
    (x : Fin N → ℝ) (w : Wire N g) :
    Tendsto (fun M : ℝ => evalWire P (M • x) w / M) atTop
      (nhds (evalWire (homogenizeProgram P) x w)) := by
  classical
  induction P with
  | empty =>
    cases w with
    | input i =>
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
      simp only [evalWire_input, Pi.smul_apply, smul_eq_mul]
      field_simp
    | gate j => exact j.elim0
  | gate p l ih =>
    cases w with
    | input i =>
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
      simp only [evalWire_input, Pi.smul_apply, smul_eq_mul]
      field_simp
    | gate j =>
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · rcases l with ⟨op, ws⟩
        cases op with
        | affine a b =>
          simp only [homogenizeProgram, homogenizeLine, evalWire_gate_last, interpretation]
          have hlim : Tendsto (fun M : ℝ => (∑ i : Fin N, a i * x i) + b / M) atTop
              (nhds ((∑ i : Fin N, a i * x i) + 0)) :=
            tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
          refine hlim.congr' ?_
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
          simp only [Pi.smul_apply, smul_eq_mul]
          have hsum : ∑ i : Fin N, a i * (M * x i) = M * ∑ i : Fin N, a i * x i := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by ring
          rw [hsum, add_div, mul_div_cancel_left₀ _ hM.ne']
        | scale c hc =>
          by_cases h0 : c = 0
          · subst h0
            simp only [homogenizeProgram, evalWire_gate_last, homogenizeLine, ↓reduceIte,
              interpretation, zero_mul, zero_div, Finset.sum_const_zero, add_zero, Pi.zero_apply]
            exact tendsto_const_nhds
          · simp only [homogenizeProgram, evalWire_gate_last, homogenizeLine, h0, ↓reduceIte,
              interpretation]
            have hc_lim := (ih (ws 0)).const_mul c
            refine hc_lim.congr' ?_
            filter_upwards [eventually_gt_atTop (0 : ℝ)] with M _
            exact (mul_div_assoc c _ M).symm
        | add =>
          have hadd := (ih (ws 0)).add (ih (ws 1))
          simpa only [homogenizeProgram, evalWire_gate_last, homogenizeLine, interpretation,
            add_div] using hadd
        | max r =>
          simp only [homogenizeProgram, evalWire_gate_last, homogenizeLine, interpretation]
          have hsup := tendsto_finset_sup' (Finset.univ_nonempty (α := Fin (r + 1)))
            (fun i _ => ih (ws i))
          refine hsup.congr' ?_
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
          exact (sup'_div_pos Finset.univ_nonempty _ hM).symm
        | min r =>
          simp only [homogenizeProgram, evalWire_gate_last, homogenizeLine, interpretation]
          have hinf := tendsto_finset_inf' (Finset.univ_nonempty (α := Fin (r + 1)))
            (fun i _ => ih (ws i))
          refine hinf.congr' ?_
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
          exact (inf'_div_pos Finset.univ_nonempty _ hM).symm
      · simp only [homogenizeProgram, evalWire_gate_castSucc]
        exact ih (.gate j')

/-- **Lemma W1.1(1) (circuit-level recession limit).** -/
theorem homogenize_recession_tendsto {N : ℕ} (C : Circuit (signature N) N 1) (x : Fin N → ℝ) :
    Tendsto (fun M : ℝ => evalCircuit C (M • x) / M) atTop
      (nhds (evalCircuit (homogenizeCircuit C) x)) :=
  evalWire_homogenize_tendsto C.program x (C.outputs 0)

/-- Any circuit approximating a positively 1-homogeneous `target` on a domain `D` up to raywise
sublinear error homogenizes to a bias-free, no-zero-scale circuit computing `target` identically
on `D`. -/
theorem homogenize_eq_target {N : ℕ} {D : Set (Fin N → ℝ)}
    {C : Circuit (signature N) N 1} {target : (Fin N → ℝ) → ℝ}
    (hhom : ∀ x ∈ D, ∀ M : ℝ, 0 < M → target (M • x) = M * target x)
    (happrox : ApproxRaywise D C target) :
    ∀ x ∈ D, evalCircuit (homogenizeCircuit C) x = target x := by
  intro x hx
  have h1 := homogenize_recession_tendsto C x
  have h2 : Tendsto (fun M : ℝ => evalCircuit C (M • x) / M) atTop (nhds (target x)) := by
    have hdiff : Tendsto (fun M : ℝ => |evalCircuit C (M • x) / M - target x|) atTop (nhds 0) := by
      refine (happrox x hx).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
      have hne : M ≠ 0 := hM.ne'
      rw [hhom x hx M hM]
      calc |evalCircuit C (M • x) - M * target x| / M
          = |evalCircuit C (M • x) - M * target x| / |M| := by rw [abs_of_pos hM]
        _ = |(evalCircuit C (M • x) - M * target x) / M| := (abs_div _ _).symm
        _ = |evalCircuit C (M • x) / M - target x| := by
            rw [sub_div, mul_div_cancel_left₀ _ hne]
    rw [Metric.tendsto_atTop] at hdiff ⊢
    intro ε hε
    obtain ⟨R, hR⟩ := hdiff ε hε
    exact ⟨R, fun M hM => by
      have := hR M hM
      rwa [Real.dist_eq, sub_zero, abs_abs, ← Real.dist_eq] at this⟩
  exact tendsto_nhds_unique h1 h2

/-! ### Lemma W1.1(2): Finite-real directional-derivative face restriction -/

/-- Restrict one line to its active `argmax`/`argmin` branches at base point `u`. -/
@[expose] noncomputable def faceRestrictLine {N g : ℕ} (val : Wire N g → ℝ)
    (l : Line (signature N) N g) : Line (signature N) N g := by
  classical
  exact match l with
  | ⟨.affine a _, _⟩ => ⟨.affine a 0, Fin.elim0⟩
  | ⟨.scale c hc, ws⟩ => ⟨.scale c hc, ws⟩
  | ⟨.add, ws⟩ => ⟨.add, ws⟩
  | ⟨.max r, ws⟩ =>
    let μ : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (r + 1) => val (ws i))
    let I : Finset (Fin (r + 1)) := Finset.univ.filter (fun i => val (ws i) = μ)
    let e : I ≃ Fin I.card := I.equivFin
    ⟨.max (I.card - 1), fun j =>
      let j' : Fin I.card := ⟨j.val, by
        have hj : j.val < I.card - 1 + 1 := j.isLt
        have hne : I.Nonempty := by
          obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
            (fun i : Fin (r + 1) => val (ws i))
          exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀.symm⟩⟩
        have hpos : 0 < I.card := hne.card_pos
        omega⟩
      ws (e.symm j').val⟩
  | ⟨.min r, ws⟩ =>
    let μ : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i : Fin (r + 1) => val (ws i))
    let I : Finset (Fin (r + 1)) := Finset.univ.filter (fun i => val (ws i) = μ)
    let e : I ≃ Fin I.card := I.equivFin
    ⟨.min (I.card - 1), fun j =>
      let j' : Fin I.card := ⟨j.val, by
        have hj : j.val < I.card - 1 + 1 := j.isLt
        have hne : I.Nonempty := by
          obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
            (fun i : Fin (r + 1) => val (ws i))
          exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀.symm⟩⟩
        have hpos : 0 < I.card := hne.card_pos
        omega⟩
      ws (e.symm j').val⟩

/-- Program computing the right directional derivative `D f(u; ·)` of a bias-free program `P`. -/
@[expose] noncomputable def faceRestrictProgram {N : ℕ} (u : Fin N → ℝ) :
    ∀ {g : ℕ}, Program (signature N) N g → Program (signature N) N g
  | _, .empty => .empty
  | _, .gate p l => (faceRestrictProgram u p).gate (faceRestrictLine (evalWire p u) l)

/-- Circuit computing the right directional derivative `D f_C(u; ·)` on `ℝ^N`. -/
@[expose] noncomputable def faceRestrictDir {N : ℕ} (C : Circuit (signature N) N 1)
    (u : Fin N → ℝ) : Circuit (signature N) N 1 where
  size := C.size
  program := faceRestrictProgram u C.program
  outputs := C.outputs

private theorem filter_card_sub_one_add_one_le {r : ℕ} (I : Finset (Fin (r + 1)))
    (hne : I.Nonempty) : I.card - 1 + 1 ≤ r + 1 := by
  have h1 : 1 ≤ I.card := hne.card_pos
  have h2 : I.card ≤ r + 1 := (Finset.card_le_univ I).trans (by rw [Fintype.card_fin])
  omega

theorem faceRestrictProgram_isBiasFree {N g : ℕ} (u : Fin N → ℝ)
    (P : Program (signature N) N g) : IsBiasFree (faceRestrictProgram u P) := by
  induction P with
  | empty => trivial
  | gate p l ih =>
    refine ⟨ih, ?_⟩
    rcases l with ⟨op, ws⟩
    cases op <;> simp [faceRestrictLine, Op.IsBiasFree]

theorem faceRestrictProgram_isNoZeroScale {N g : ℕ} (u : Fin N → ℝ)
    (P : Program (signature N) N g) (h : IsNoZeroScale P) :
    IsNoZeroScale (faceRestrictProgram u P) := by
  induction P with
  | empty => trivial
  | gate p l ih =>
    rcases h with ⟨hp, hl⟩
    refine ⟨ih hp, ?_⟩
    rcases l with ⟨op, ws⟩
    cases op with
    | scale _ _ => exact hl
    | affine _ _ | add | max _ | min _ => trivial

theorem faceRestrictProgram_isMonotoneSingleVar {N g : ℕ} (u : Fin N → ℝ)
    (P : Program (signature N) N g) (h : IsMonotoneSingleVar P) :
    IsMonotoneSingleVar (faceRestrictProgram u P) := by
  induction P with
  | empty => trivial
  | gate p l ih =>
    rcases h with ⟨hp, hl⟩
    refine ⟨ih hp, ?_⟩
    rcases l with ⟨op, ws⟩
    cases op with
    | affine _ _ => exact hl
    | scale _ _ | add | max _ | min _ => trivial

theorem faceRestrictDir_statsLe {N : ℕ} (C : Circuit (signature N) N 1) (u : Fin N → ℝ) :
    StatsLe (faceRestrictDir C u) C := by
  classical
  suffices h : ∀ {g : ℕ} (P : Program (signature N) N g),
      addGates (faceRestrictProgram u P) ≤ addGates P ∧
      maxGates (faceRestrictProgram u P) ≤ maxGates P ∧
      maxWires (faceRestrictProgram u P) ≤ maxWires P ∧
      minGates (faceRestrictProgram u P) ≤ minGates P ∧
      minWires (faceRestrictProgram u P) ≤ minWires P ∧
      minFanInProd (faceRestrictProgram u P) ≤ minFanInProd P ∧
      maxFanInProd (faceRestrictProgram u P) ≤ maxFanInProd P from h C.program
  intro g P
  induction P with
  | empty => exact ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
  | gate p l ih =>
    rcases ih with ⟨h1, h2, h3, h4, h5, h6, h7⟩
    rcases l with ⟨op, ws⟩
    cases op with
    | affine a b =>
      simpa only [faceRestrictProgram, faceRestrictLine, addGates, maxGates, maxWires,
        minGates, minWires, minFanInProd, maxFanInProd, Op.addCount, Op.maxCount, Op.maxWireCount,
        Op.minCount, Op.minWireCount, Op.minFanInFactor, Op.maxFanInFactor, add_zero, mul_one] using
        ⟨h1, h2, h3, h4, h5, h6, h7⟩
    | scale c hc =>
      simpa only [faceRestrictProgram, faceRestrictLine, addGates, maxGates, maxWires,
        minGates, minWires, minFanInProd, maxFanInProd, Op.addCount, Op.maxCount, Op.maxWireCount,
        Op.minCount, Op.minWireCount, Op.minFanInFactor, Op.maxFanInFactor, add_zero, mul_one] using
        ⟨h1, h2, h3, h4, h5, h6, h7⟩
    | add =>
      exact ⟨Nat.add_le_add_right h1 1, h2, h3, h4, h5, by simpa [faceRestrictProgram,
        faceRestrictLine, minFanInProd, Op.minFanInFactor] using h6,
        by simpa [faceRestrictProgram, faceRestrictLine, maxFanInProd, Op.maxFanInFactor] using h7⟩
    | max r =>
      have hne : (Finset.univ.filter fun i : Fin (r + 1) =>
          evalWire p u (ws i) = Finset.univ.sup' Finset.univ_nonempty
            (fun j : Fin (r + 1) => evalWire p u (ws j))).Nonempty := by
        obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
          (fun j : Fin (r + 1) => evalWire p u (ws j))
        exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀.symm⟩⟩
      have hle := filter_card_sub_one_add_one_le _ hne
      refine ⟨h1, Nat.add_le_add_right h2 1, Nat.add_le_add h3 hle, h4, h5,
        by simpa [faceRestrictProgram, faceRestrictLine, minFanInProd, Op.minFanInFactor] using h6,
        Nat.mul_le_mul h7 hle⟩
    | min r =>
      have hne : (Finset.univ.filter fun i : Fin (r + 1) =>
          evalWire p u (ws i) = Finset.univ.inf' Finset.univ_nonempty
            (fun j : Fin (r + 1) => evalWire p u (ws j))).Nonempty := by
        obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
          (fun j : Fin (r + 1) => evalWire p u (ws j))
        exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀.symm⟩⟩
      have hle := filter_card_sub_one_add_one_le _ hne
      refine ⟨h1, h2, h3, Nat.add_le_add_right h4 1, Nat.add_le_add h5 hle,
        Nat.mul_le_mul h6 hle,
        by simpa [faceRestrictProgram, faceRestrictLine, maxFanInProd, Op.maxFanInFactor] using h7⟩

private theorem tendsto_of_rightDeriv {f : ℝ → ℝ} {a d : ℝ}
    (hf : Tendsto (fun t : ℝ => (f t - a) / t) (nhdsWithin 0 (Set.Ioi 0)) (nhds d)) :
    Tendsto f (nhdsWithin 0 (Set.Ioi 0)) (nhds a) := by
  have hmul : Tendsto (fun t : ℝ => a + t * ((f t - a) / t))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (a + 0 * d)) :=
    tendsto_const_nhds.add (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id |>.mul hf)
  rw [zero_mul, add_zero] at hmul
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  field_simp [ht.ne']
  ring

/-- Right directional derivative of a finite nonempty `sup'` of functions admitting finite
right directional derivatives at `0`. -/
theorem tendsto_sup'_rightDeriv {ι : Type*} [Fintype ι] [Nonempty ι]
    {f : ι → ℝ → ℝ} {a d : ι → ℝ}
    (hf : ∀ i : ι, Tendsto (fun t : ℝ => (f i t - a i) / t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (d i))) :
    let μ := Finset.univ.sup' Finset.univ_nonempty a
    let I := Finset.univ.filter fun i : ι => a i = μ
    ∀ (hI : I.Nonempty),
      Tendsto (fun t : ℝ => (Finset.univ.sup' Finset.univ_nonempty (fun i => f i t) - μ) / t)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (I.sup' hI d)) := by
  classical
  intro μ I hI
  obtain ⟨i₀, hi₀⟩ := hI
  have hi₀_eq : a i₀ = μ := (Finset.mem_filter.mp hi₀).2
  have hcont : ∀ i : ι, Tendsto (f i) (nhdsWithin 0 (Set.Ioi 0)) (nhds (a i)) :=
    fun i => tendsto_of_rightDeriv (hf i)
  have hstrict : ∀ j : ι, j ∉ I →
      ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), f j t < f i₀ t := by
    intro j hj
    have hj_lt : a j < a i₀ := by
      rw [hi₀_eq]
      refine lt_of_le_of_ne (Finset.le_sup' a (Finset.mem_univ j)) fun heq =>
        hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, heq⟩)
    exact (hcont j).eventually_lt (hcont i₀) hj_lt
  have hall : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ j : ι, j ∉ I → f j t < f i₀ t := by
    rw [eventually_all]
    intro j
    by_cases hj : j ∈ I
    · exact Eventually.of_forall fun _ h => absurd hj h
    · exact (hstrict j hj).mono fun _ ht _ => ht
  have hlim : Tendsto (fun t : ℝ => I.sup' ⟨i₀, hi₀⟩ (fun i => (f i t - a i) / t))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (I.sup' ⟨i₀, hi₀⟩ d)) :=
    tendsto_finset_sup' ⟨i₀, hi₀⟩ fun i _ => hf i
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hall] with t (ht : 0 < t) hlt
  have hsup_eq : Finset.univ.sup' Finset.univ_nonempty (fun i => f i t) =
      I.sup' ⟨i₀, hi₀⟩ (fun i => f i t) := by
    apply le_antisymm
    · refine Finset.sup'_le Finset.univ_nonempty _ fun j _ => ?_
      by_cases hj : j ∈ I
      · exact Finset.le_sup' (fun i => f i t) hj
      · exact (hlt j hj).le.trans (Finset.le_sup' (fun i => f i t) hi₀)
    · refine Finset.sup'_le ⟨i₀, hi₀⟩ _ fun i _ =>
        Finset.le_sup' (fun j => f j t) (Finset.mem_univ i)
  rw [hsup_eq, sup'_sub_const ⟨i₀, hi₀⟩ (fun i => f i t) μ,
    sup'_div_pos ⟨i₀, hi₀⟩ (fun i => f i t - μ) ht]
  refine Finset.sup'_congr ⟨i₀, hi₀⟩ rfl fun i hi => ?_
  rw [(Finset.mem_filter.mp hi).2]

/-- Right directional derivative of a finite nonempty `inf'` of functions admitting finite
right directional derivatives at `0`. -/
theorem tendsto_inf'_rightDeriv {ι : Type*} [Fintype ι] [Nonempty ι]
    {f : ι → ℝ → ℝ} {a d : ι → ℝ}
    (hf : ∀ i : ι, Tendsto (fun t : ℝ => (f i t - a i) / t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (d i))) :
    let μ := Finset.univ.inf' Finset.univ_nonempty a
    let I := Finset.univ.filter fun i : ι => a i = μ
    ∀ (hI : I.Nonempty),
      Tendsto (fun t : ℝ => (Finset.univ.inf' Finset.univ_nonempty (fun i => f i t) - μ) / t)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (I.inf' hI d)) := by
  classical
  intro μ I hI
  obtain ⟨i₀, hi₀⟩ := hI
  have hi₀_eq : a i₀ = μ := (Finset.mem_filter.mp hi₀).2
  have hcont : ∀ i : ι, Tendsto (f i) (nhdsWithin 0 (Set.Ioi 0)) (nhds (a i)) :=
    fun i => tendsto_of_rightDeriv (hf i)
  have hstrict : ∀ j : ι, j ∉ I →
      ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), f i₀ t < f j t := by
    intro j hj
    have hj_lt : a i₀ < a j := by
      rw [hi₀_eq]
      refine lt_of_le_of_ne (Finset.inf'_le a (Finset.mem_univ j)) fun heq =>
        hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, heq.symm⟩)
    exact (hcont i₀).eventually_lt (hcont j) hj_lt
  have hall : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ j : ι, j ∉ I → f i₀ t < f j t := by
    rw [eventually_all]
    intro j
    by_cases hj : j ∈ I
    · exact Eventually.of_forall fun _ h => absurd hj h
    · exact (hstrict j hj).mono fun _ ht _ => ht
  have hlim : Tendsto (fun t : ℝ => I.inf' ⟨i₀, hi₀⟩ (fun i => (f i t - a i) / t))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (I.inf' ⟨i₀, hi₀⟩ d)) :=
    tendsto_finset_inf' ⟨i₀, hi₀⟩ fun i _ => hf i
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hall] with t (ht : 0 < t) hlt
  have hinf_eq : Finset.univ.inf' Finset.univ_nonempty (fun i => f i t) =
      I.inf' ⟨i₀, hi₀⟩ (fun i => f i t) := by
    apply le_antisymm
    · refine Finset.le_inf' ⟨i₀, hi₀⟩ _ fun i _ =>
        Finset.inf'_le (fun j => f j t) (Finset.mem_univ i)
    · refine Finset.le_inf' Finset.univ_nonempty _ fun j _ => ?_
      by_cases hj : j ∈ I
      · exact Finset.inf'_le (fun i => f i t) hj
      · exact (Finset.inf'_le (fun i => f i t) hi₀).trans (hlt j hj).le
  rw [hinf_eq, inf'_sub_const ⟨i₀, hi₀⟩ (fun i => f i t) μ,
    inf'_div_pos ⟨i₀, hi₀⟩ (fun i => f i t - μ) ht]
  refine Finset.inf'_congr ⟨i₀, hi₀⟩ rfl fun i hi => ?_
  rw [(Finset.mem_filter.mp hi).2]

/-- **Lemma W1.1(2) (wire-level finite-real directional derivative):** holds for every program
(note additive biases cancel in `(f(u + t • v) - f(u)) / t`). -/
theorem evalWire_faceRestrict_tendsto {N g : ℕ} (P : Program (signature N) N g)
    (u v : Fin N → ℝ) (w : Wire N g) :
    Tendsto (fun t : ℝ => (evalWire P (u + t • v) w - evalWire P u w) / t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (evalWire (faceRestrictProgram u P) v w)) := by
  classical
  induction P with
  | empty =>
    cases w with
    | input i =>
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      simp only [evalWire_input, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left]
      field_simp [ht.ne']
    | gate j => exact j.elim0
  | gate p l ih =>
    cases w with
    | input i =>
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      simp only [evalWire_input, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left]
      field_simp [ht.ne']
    | gate j =>
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · rcases l with ⟨op, ws⟩
        cases op with
        | affine a b =>
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
          simp only [faceRestrictProgram, faceRestrictLine, evalWire_gate_last, interpretation,
            Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_zero]
          have hsub : (∑ i : Fin N, a i * (u i + t * v i)) + b -
              ((∑ i : Fin N, a i * u i) + b) = t * ∑ i : Fin N, a i * v i := by
            rw [Finset.mul_sum]
            have : (∑ i : Fin N, a i * (u i + t * v i)) - ∑ i : Fin N, a i * u i =
                ∑ i : Fin N, t * (a i * v i) := by
              rw [← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun i _ => by ring
            linarith
          rw [hsub, mul_div_cancel_left₀ _ ht.ne']
        | scale c hc =>
          simp only [faceRestrictProgram, faceRestrictLine, evalWire_gate_last, interpretation]
          have hc_lim := (ih (ws 0)).const_mul c
          refine hc_lim.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with t _
          ring
        | add =>
          simp only [faceRestrictProgram, faceRestrictLine, evalWire_gate_last, interpretation]
          have hadd := (ih (ws 0)).add (ih (ws 1))
          refine hadd.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with t _
          ring
        | max r =>
          set μ := Finset.univ.sup' Finset.univ_nonempty
            (fun i : Fin (r + 1) => evalWire p u (ws i))
          set I := Finset.univ.filter fun i : Fin (r + 1) => evalWire p u (ws i) = μ
          have hI : I.Nonempty := by
            obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
              (fun i : Fin (r + 1) => evalWire p u (ws i))
            exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀.symm⟩⟩
          have hder := tendsto_sup'_rightDeriv
            (f := fun i t => evalWire p (u + t • v) (ws i))
            (a := fun i => evalWire p u (ws i))
            (d := fun i => evalWire (faceRestrictProgram u p) v (ws i))
            (fun i => ih (ws i)) hI
          have hval : I.sup' hI (fun i => evalWire (faceRestrictProgram u p) v (ws i)) =
              evalWire (faceRestrictProgram u (p.gate ⟨.max r, ws⟩)) v (.gate (Fin.last _)) := by
            simp only [faceRestrictProgram, evalWire_gate_last, faceRestrictLine, interpretation]
            apply le_antisymm
            · refine Finset.sup'_le hI _ fun i hi => ?_
              let k : Fin I.card := I.equivFin ⟨i, hi⟩
              have hk : k.val < I.card - 1 + 1 := by have := hI.card_pos; omega
              refine le_trans ?_ (Finset.le_sup' (b := ⟨k.val, hk⟩) _ (Finset.mem_univ _))
              have hsymm : (I.equivFin.symm ⟨k.val, by omega⟩).val = i := by
                change (I.equivFin.symm k).val = i
                simp [k]
              rw [hsymm]
            · refine Finset.sup'_le Finset.univ_nonempty _ fun j _ =>
                Finset.le_sup' (fun i => evalWire (faceRestrictProgram u p) v (ws i))
                  (I.equivFin.symm ⟨j.val, by
                    have hj : j.val < I.card - 1 + 1 := j.isLt
                    have hp : 0 < I.card := hI.card_pos
                    omega⟩).property
          rw [← hval]
          simpa only [evalWire_gate_last, interpretation] using hder
        | min r =>
          set μ := Finset.univ.inf' Finset.univ_nonempty
            (fun i : Fin (r + 1) => evalWire p u (ws i))
          set I := Finset.univ.filter fun i : Fin (r + 1) => evalWire p u (ws i) = μ
          have hI : I.Nonempty := by
            obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
              (fun i : Fin (r + 1) => evalWire p u (ws i))
            exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀.symm⟩⟩
          have hder := tendsto_inf'_rightDeriv
            (f := fun i t => evalWire p (u + t • v) (ws i))
            (a := fun i => evalWire p u (ws i))
            (d := fun i => evalWire (faceRestrictProgram u p) v (ws i))
            (fun i => ih (ws i)) hI
          have hval : I.inf' hI (fun i => evalWire (faceRestrictProgram u p) v (ws i)) =
              evalWire (faceRestrictProgram u (p.gate ⟨.min r, ws⟩)) v (.gate (Fin.last _)) := by
            simp only [faceRestrictProgram, evalWire_gate_last, faceRestrictLine, interpretation]
            apply le_antisymm
            · refine Finset.le_inf' Finset.univ_nonempty _ fun j _ =>
                Finset.inf'_le (fun i => evalWire (faceRestrictProgram u p) v (ws i))
                  (I.equivFin.symm ⟨j.val, by
                    have hj : j.val < I.card - 1 + 1 := j.isLt
                    have hp : 0 < I.card := hI.card_pos
                    omega⟩).property
            · refine Finset.le_inf' hI _ fun i hi => ?_
              let k : Fin I.card := I.equivFin ⟨i, hi⟩
              have hk : k.val < I.card - 1 + 1 := by have := hI.card_pos; omega
              refine le_trans (Finset.inf'_le (b := ⟨k.val, hk⟩) _ (Finset.mem_univ _)) ?_
              have hsymm : (I.equivFin.symm ⟨k.val, by omega⟩).val = i := by
                change (I.equivFin.symm k).val = i
                simp [k]
              rw [hsymm]
          rw [← hval]
          simpa only [evalWire_gate_last, interpretation] using hder
      · simp only [faceRestrictProgram, evalWire_gate_castSucc]
        exact ih (.gate j')

/-- **Lemma W1.1(2) (circuit-level directional derivative).** -/
theorem faceRestrictDir_tendsto {N : ℕ} (C : Circuit (signature N) N 1) (u v : Fin N → ℝ) :
    Tendsto (fun t : ℝ => (evalCircuit C (u + t • v) - evalCircuit C u) / t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (evalCircuit (faceRestrictDir C u) v)) :=
  evalWire_faceRestrict_tendsto C.program u v (C.outputs 0)

/-! ### Standard circuit transforms: input pullback/zero-padding, negation, and translation -/

/-- Pull back a vector `y : Fin M → ℝ` along `f : Fin N → Option (Fin M)`, padding `none` with
`0`. -/
@[expose] def pullOpt {N M : ℕ} (f : Fin N → Option (Fin M)) (y : Fin M → ℝ) : Fin N → ℝ :=
  fun k => match f k with
  | some i => y i
  | none => 0

private def remapWireOpt {N M g : ℕ} (f : Fin N → Option (Fin M)) :
    Wire N g → Wire M (g + 1)
  | .input k =>
    match f k with
    | some i => .input i
    | none => .gate ⟨0, Nat.succ_pos g⟩
  | .gate j => .gate j.succ

private noncomputable def remapLineOpt {N M g : ℕ} (f : Fin N → Option (Fin M))
    (l : Line (signature N) N g) : Line (signature M) M (g + 1) := by
  classical
  exact match l with
  | ⟨.affine a b, _⟩ =>
    ⟨.affine (fun i => ∑ k ∈ Finset.univ.filter (fun k => f k = some i), a k) b, Fin.elim0⟩
  | ⟨.scale c hc, ws⟩ => ⟨.scale c hc, fun i => remapWireOpt f (ws i)⟩
  | ⟨.add, ws⟩ => ⟨.add, fun i => remapWireOpt f (ws i)⟩
  | ⟨.max r, ws⟩ => ⟨.max r, fun i => remapWireOpt f (ws i)⟩
  | ⟨.min r, ws⟩ => ⟨.min r, fun i => remapWireOpt f (ws i)⟩

/-- Transform a program on `Fin N` into one on `Fin M` by pulling inputs back along
`f : Fin N → Option (Fin M)` (mapping `none` to `0`). Prepends a single zero affine leaf at gate
`0`, leaving all seven complexity parameters unchanged. -/
noncomputable def mapProgramOpt {N M : ℕ} (f : Fin N → Option (Fin M)) :
    ∀ {g : ℕ}, Program (signature N) N g → Program (signature M) M (g + 1)
  | _, .empty => Program.empty.gate ⟨.affine 0 0, Fin.elim0⟩
  | _, .gate p l => (mapProgramOpt f p).gate (remapLineOpt f l)

/-- Circuit input pullback / zero-padding along `f : Fin N → Option (Fin M)`. -/
noncomputable def mapInputsOpt {N M : ℕ} (f : Fin N → Option (Fin M))
    (C : Circuit (signature N) N 1) : Circuit (signature M) M 1 where
  size := C.size + 1
  program := mapProgramOpt f C.program
  outputs _ := remapWireOpt f (C.outputs 0)

private theorem evalWire_mapProgramOpt_zero {N M g : ℕ} (f : Fin N → Option (Fin M))
    (P : Program (signature N) N g) (y : Fin M → ℝ) :
    evalWire (mapProgramOpt f P) y (.gate ⟨0, Nat.succ_pos g⟩) = 0 := by
  induction P with
  | empty =>
    change evalWire (Program.empty.gate ⟨.affine 0 0, Fin.elim0⟩) y (.gate (Fin.last 0)) = 0
    rw [evalWire_gate_last]
    simp [interpretation]
  | @gate m p l ih =>
    have h0 : (⟨0, Nat.succ_pos (m + 1)⟩ : Fin (m + 2)) =
        (⟨0, Nat.succ_pos m⟩ : Fin (m + 1)).castSucc := rfl
    rw [mapProgramOpt, h0, evalWire_gate_castSucc]
    exact ih

private theorem evalWire_mapProgramOpt {N M g : ℕ} (f : Fin N → Option (Fin M))
    (P : Program (signature N) N g) (y : Fin M → ℝ) (w : Wire N g) :
    evalWire (mapProgramOpt f P) y (remapWireOpt f w) = evalWire P (pullOpt f y) w := by
  classical
  induction P with
  | empty =>
    cases w with
    | input k =>
      cases hf : f k with
      | none =>
        simp only [remapWireOpt, hf, evalWire_input, pullOpt]
        exact evalWire_mapProgramOpt_zero f .empty y
      | some i =>
        simp [remapWireOpt, hf, pullOpt]
    | gate j => exact j.elim0
  | @gate m p l ih =>
    cases w with
    | input k =>
      cases hf : f k with
      | none =>
        simp only [remapWireOpt, hf, evalWire_input, pullOpt]
        exact evalWire_mapProgramOpt_zero f (p.gate l) y
      | some i =>
        simp [remapWireOpt, hf, pullOpt]
    | gate j =>
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · have hlast : (Fin.last m).succ = Fin.last (m + 1) := rfl
        simp only [remapWireOpt, hlast, mapProgramOpt, evalWire_gate_last]
        rcases l with ⟨op, ws⟩
        cases op with
        | affine a b =>
          simp only [remapLineOpt, interpretation, add_left_inj]
          have h1 : ∑ i : Fin M,
              (∑ k ∈ Finset.univ.filter (fun k => f k = some i), a k) * y i =
              ∑ i : Fin M, ∑ k ∈ Finset.univ.filter (fun k => f k = some i), a k * y i :=
            Finset.sum_congr rfl fun i _ => Finset.sum_mul _ _ _
          rw [h1]
          symm
          calc ∑ k : Fin N, a k * pullOpt f y k
              = ∑ k ∈ Finset.univ.filter (fun k => (f k).isSome), a k * pullOpt f y k := by
                symm
                refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk => ?_
                cases hfk : f k with
                | none => simp [pullOpt, hfk]
                | some i =>
                  exfalso; exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hfk]⟩)
            _ = ∑ i : Fin M, ∑ k ∈ Finset.univ.filter (fun k => f k = some i), a k * y i := by
                rw [Finset.sum_filter]
                have hsum : ∀ k : Fin N,
                    (if (f k).isSome then a k * pullOpt f y k else 0) =
                      ∑ i : Fin M, if f k = some i then a k * y i else 0 := by
                  intro k
                  cases hfk : f k with
                  | none => simp
                  | some i =>
                    simp only [Option.isSome_some, ↓reduceIte, pullOpt, hfk, Option.some.injEq]
                    rw [Finset.sum_eq_single i]
                    · simp
                    · intro j _ hji; simp [Ne.symm hji]
                    · intro h; exact absurd (Finset.mem_univ i) h
                simp_rw [hsum, Finset.sum_comm (s := (Finset.univ : Finset (Fin N)))]
                exact Finset.sum_congr rfl fun i _ => (Finset.sum_filter _ _).symm
        | scale c hc =>
          simp only [remapLineOpt, interpretation]
          exact congrArg (c * ·) (ih (ws 0))
        | add =>
          simp only [remapLineOpt, interpretation]
          rw [ih (ws 0), ih (ws 1)]
        | max r =>
          simp only [remapLineOpt, interpretation]
          exact Finset.sup'_congr Finset.univ_nonempty rfl fun i _ => ih (ws i)
        | min r =>
          simp only [remapLineOpt, interpretation]
          exact Finset.inf'_congr Finset.univ_nonempty rfl fun i _ => ih (ws i)
      · have hs : j'.castSucc.succ = j'.succ.castSucc := rfl
        simp only [remapWireOpt, hs, mapProgramOpt, evalWire_gate_castSucc]
        exact ih (.gate j')

theorem evalCircuit_mapInputsOpt {N M : ℕ} (f : Fin N → Option (Fin M))
    (C : Circuit (signature N) N 1) (y : Fin M → ℝ) :
    evalCircuit (mapInputsOpt f C) y = evalCircuit C (pullOpt f y) :=
  evalWire_mapProgramOpt f C.program y (C.outputs 0)

theorem mapProgramOpt_isBiasFree {N M g : ℕ} (f : Fin N → Option (Fin M))
    (P : Program (signature N) N g) (h : IsBiasFree P) :
    IsBiasFree (mapProgramOpt f P) := by
  induction P with
  | empty => exact ⟨trivial, rfl⟩
  | gate p l ih =>
    rcases h with ⟨hp, hl⟩
    refine ⟨ih hp, ?_⟩
    rcases l with ⟨op, ws⟩
    cases op with
    | affine _ _ => exact hl
    | scale _ _ | add | max _ | min _ => trivial

theorem mapProgramOpt_isNoZeroScale {N M g : ℕ} (f : Fin N → Option (Fin M))
    (P : Program (signature N) N g) (h : IsNoZeroScale P) :
    IsNoZeroScale (mapProgramOpt f P) := by
  induction P with
  | empty => exact ⟨trivial, trivial⟩
  | gate p l ih =>
    rcases h with ⟨hp, hl⟩
    refine ⟨ih hp, ?_⟩
    rcases l with ⟨op, ws⟩
    cases op with
    | scale _ _ => exact hl
    | affine _ _ | add | max _ | min _ => trivial

theorem mapProgramOpt_isMonotoneSingleVar {N M g : ℕ} (f : Fin N → Option (Fin M))
    (P : Program (signature N) N g) (h : IsMonotoneSingleVar P)
    (hinj : ∀ k₁ k₂ i, f k₁ = some i → f k₂ = some i → k₁ = k₂) :
    IsMonotoneSingleVar (mapProgramOpt f P) := by
  classical
  induction P with
  | empty => exact ⟨trivial, Or.inl rfl⟩
  | gate p l ih =>
    rcases h with ⟨hp, hl⟩
    refine ⟨ih hp, ?_⟩
    rcases l with ⟨op, ws⟩
    cases op with
    | affine a b =>
      simp only [remapLineOpt, Op.IsMonotoneSingleVar]
      rcases hl with rfl | ⟨k₀, rfl⟩
      · left; funext i; simp
      · cases hfk : f k₀ with
        | none =>
          left
          funext i
          refine Finset.sum_eq_zero fun k hk => ?_
          have hne : k ≠ k₀ := fun heq => by
            subst heq
            have hfk' : f k = some i := (Finset.mem_filter.mp hk).2
            rw [hfk] at hfk'; exact Option.some_ne_none i hfk'.symm
          simp [hne]
        | some i₀ =>
          right
          refine ⟨i₀, ?_⟩
          funext i
          by_cases hi : i = i₀
          · subst hi
            have hfset : Finset.univ.filter (fun k : Fin N => f k = some i) = {k₀} := by
              ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              exact ⟨fun hk => hinj k k₀ i hk hfk, fun hk => hk ▸ hfk⟩
            simp [hfset]
          · simp only [hi, ↓reduceIte]
            refine Finset.sum_eq_zero fun k hk => ?_
            have hne : k ≠ k₀ := fun heq => by
              subst heq
              have hfk' : f k = some i := (Finset.mem_filter.mp hk).2
              rw [hfk] at hfk'
              exact hi (Option.some.inj hfk'.symm)
            simp [hne]
    | scale _ _ | add | max _ | min _ => simp [remapLineOpt, Op.IsMonotoneSingleVar]

theorem mapInputsOpt_statsEq {N M : ℕ} (f : Fin N → Option (Fin M))
    (C : Circuit (signature N) N 1) :
    circuitAddGates (mapInputsOpt f C) = circuitAddGates C ∧
    circuitMaxGates (mapInputsOpt f C) = circuitMaxGates C ∧
    circuitMaxWires (mapInputsOpt f C) = circuitMaxWires C ∧
    circuitMinGates (mapInputsOpt f C) = circuitMinGates C ∧
    circuitMinWires (mapInputsOpt f C) = circuitMinWires C ∧
    circuitMinFanInProd (mapInputsOpt f C) = circuitMinFanInProd C ∧
    circuitMaxFanInProd (mapInputsOpt f C) = circuitMaxFanInProd C := by
  suffices h : ∀ {g : ℕ} (P : Program (signature N) N g),
      addGates (mapProgramOpt f P) = addGates P ∧
      maxGates (mapProgramOpt f P) = maxGates P ∧
      maxWires (mapProgramOpt f P) = maxWires P ∧
      minGates (mapProgramOpt f P) = minGates P ∧
      minWires (mapProgramOpt f P) = minWires P ∧
      minFanInProd (mapProgramOpt f P) = minFanInProd P ∧
      maxFanInProd (mapProgramOpt f P) = maxFanInProd P from h C.program
  intro g P
  induction P with
  | empty =>
    simp [mapProgramOpt, addGates, maxGates, maxWires, minGates, minWires,
      minFanInProd, maxFanInProd, Op.addCount, Op.maxCount, Op.maxWireCount,
      Op.minCount, Op.minWireCount, Op.minFanInFactor, Op.maxFanInFactor]
  | gate p l ih =>
    rcases ih with ⟨h1, h2, h3, h4, h5, h6, h7⟩
    rcases l with ⟨op, ws⟩
    cases op <;> simp [mapProgramOpt, remapLineOpt, addGates, maxGates, maxWires, minGates,
      minWires, minFanInProd, maxFanInProd, Op.addCount, Op.maxCount, Op.maxWireCount,
      Op.minCount, Op.minWireCount, Op.minFanInFactor, Op.maxFanInFactor,
      h1, h2, h3, h4, h5, h6, h7]

theorem mapInputsOpt_isBiasFree {N M : ℕ} (f : Fin N → Option (Fin M))
    (C : Circuit (signature N) N 1) (h : IsBiasFree C.program) :
    IsBiasFree (mapInputsOpt f C).program :=
  mapProgramOpt_isBiasFree f C.program h

theorem mapInputsOpt_isNoZeroScale {N M : ℕ} (f : Fin N → Option (Fin M))
    (C : Circuit (signature N) N 1) (h : IsNoZeroScale C.program) :
    IsNoZeroScale (mapInputsOpt f C).program :=
  mapProgramOpt_isNoZeroScale f C.program h

theorem mapInputsOpt_isMonotoneSingleVar {N M : ℕ} (f : Fin N → Option (Fin M))
    (C : Circuit (signature N) N 1) (h : IsMonotoneSingleVar C.program)
    (hinj : ∀ k₁ k₂ i, f k₁ = some i → f k₂ = some i → k₁ = k₂) :
    IsMonotoneSingleVar (mapInputsOpt f C).program :=
  mapProgramOpt_isMonotoneSingleVar f C.program h hinj

theorem mapInputsOpt_statsLe {N M : ℕ} (f : Fin N → Option (Fin M))
    (C : Circuit (signature N) N 1) : StatsLe (mapInputsOpt f C) C := by
  rcases mapInputsOpt_statsEq f C with ⟨h1, h2, h3, h4, h5, h6, h7⟩
  exact ⟨h1.le, h2.le, h3.le, h4.le, h5.le, h6.le, h7.le⟩

/-- Pullback option map associated with an injection `e : Fin M ↪ Fin N`. -/
@[expose] noncomputable def invOpt {N M : ℕ} (e : Fin M ↪ Fin N) : Fin N → Option (Fin M) := by
  classical
  exact fun k => if h : ∃ i : Fin M, e i = k then some h.choose else none

theorem pullOpt_invOpt_apply {N M : ℕ} (e : Fin M ↪ Fin N) (y : Fin M → ℝ) (i : Fin M) :
    pullOpt (invOpt e) y (e i) = y i := by
  classical
  have hex : ∃ j : Fin M, e j = e i := ⟨i, rfl⟩
  simp only [pullOpt, invOpt, hex, ↓reduceDIte]
  exact congrArg y (e.injective hex.choose_spec)

theorem pullOpt_invOpt_eq_zero {N M : ℕ} (e : Fin M ↪ Fin N) (y : Fin M → ℝ) {k : Fin N}
    (hk : ∀ i : Fin M, e i ≠ k) :
    pullOpt (invOpt e) y k = 0 := by
  classical
  have hnot : ¬ ∃ i : Fin M, e i = k := fun ⟨i, hi⟩ => hk i hi
  simp [pullOpt, invOpt, hnot]

theorem invOpt_inj {N M : ℕ} (e : Fin M ↪ Fin N) :
    ∀ k₁ k₂ i, invOpt e k₁ = some i → invOpt e k₂ = some i → k₁ = k₂ := by
  classical
  intro k₁ k₂ i h₁ h₂
  have hget : ∀ k, invOpt e k = some i → e i = k := by
    intro k hk
    by_cases hex : ∃ j : Fin M, e j = k
    · simp only [invOpt, hex, ↓reduceDIte, Option.some.injEq] at hk
      rw [← hk]; exact hex.choose_spec
    · simp [invOpt, hex] at hk
  rw [← hget k₁ h₁, ← hget k₂ h₂]

/-! ### Negation involutions (`-f(x)` and `-f(-x)`) and affine translation -/

/-- Build a program of `k` affine leaves evaluating to `-x_0, ..., -x_{k-1}`. -/
private def negInputPrefix (N : ℕ) : ∀ k : ℕ, Program (signature N) N k
  | 0 => .empty
  | k + 1 =>
    (negInputPrefix N k).gate
      ⟨.affine (fun j => if j.val = k then -1 else 0) 0, Fin.elim0⟩

private theorem evalWire_negInputPrefix {N : ℕ} (x : Fin N → ℝ) :
    ∀ (k : ℕ) (i : Fin k) (hi : i.val < N),
      evalWire (negInputPrefix N k) x (.gate i) = -x ⟨i.val, hi⟩
  | 0, i, _ => i.elim0
  | k + 1, i, hi => by
    induction i using Fin.lastCases with
    | last =>
      rw [negInputPrefix, evalWire_gate_last]
      simp only [interpretation, add_zero]
      have h : ∑ j : Fin N, (if j.val = k then (-1 : ℝ) else 0) * x j = -x ⟨k, hi⟩ := by
        rw [Finset.sum_eq_single ⟨k, hi⟩]
        · simp
        · intro j _ hne
          have : j.val ≠ k := fun hv => hne (Fin.ext hv)
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      exact h
    | cast i' =>
      rw [negInputPrefix, evalWire_gate_castSucc]
      exact evalWire_negInputPrefix x k i' hi

private def negRemapWire {N g : ℕ} : Wire N g → Wire N (N + g)
  | .input i => .gate ⟨i.val, by omega⟩
  | .gate j => .gate ⟨N + j.val, by omega⟩

private def negFlipLine {N g : ℕ} (l : Line (signature N) N g) : Line (signature N) N (N + g) :=
  match l with
  | ⟨.affine a b, _⟩ => ⟨.affine (fun i => -a i) (-b), Fin.elim0⟩
  | ⟨.scale c hc, ws⟩ => ⟨.scale c hc, fun i => negRemapWire (ws i)⟩
  | ⟨.add, ws⟩ => ⟨.add, fun i => negRemapWire (ws i)⟩
  | ⟨.max r, ws⟩ => ⟨.min r, fun i => negRemapWire (ws i)⟩
  | ⟨.min r, ws⟩ => ⟨.max r, fun i => negRemapWire (ws i)⟩

/-- Program negation involution computing `-evalWire P x w` while swapping `max ↔ min`. -/
private def negateProgram {N : ℕ} :
    ∀ {g : ℕ}, Program (signature N) N g → Program (signature N) N (N + g)
  | _, .empty => negInputPrefix N N
  | _, .gate p l => (negateProgram p).gate (negFlipLine l)

/-- Circuit negation involution `-C`, computing `-evalCircuit C x` everywhere and swapping
`(s_max, W_max, q_max) ↔ (s_min, W_min, q_min)` with `s_+` unchanged. -/
def negateCircuit {N : ℕ} (C : Circuit (signature N) N 1) :
    Circuit (signature N) N 1 where
  size := N + C.size
  program := negateProgram C.program
  outputs _ := negRemapWire (C.outputs 0)

private theorem evalWire_negateProgram_prefix {N g : ℕ} (P : Program (signature N) N g)
    (x : Fin N → ℝ) (i : Fin N) :
    evalWire (negateProgram P) x (.gate ⟨i.val, by omega⟩) = -x i := by
  induction P with
  | empty => exact evalWire_negInputPrefix x N i i.isLt
  | @gate m p l ih =>
    have hc : (⟨i.val, by omega⟩ : Fin (N + (m + 1))) =
        (⟨i.val, by omega⟩ : Fin (N + m)).castSucc := rfl
    rw [negateProgram, hc, evalWire_gate_castSucc]
    exact ih

private theorem evalWire_negateProgram {N g : ℕ} (P : Program (signature N) N g)
    (x : Fin N → ℝ) (w : Wire N g) :
    evalWire (negateProgram P) x (negRemapWire w) = -evalWire P x w := by
  induction P with
  | empty =>
    cases w with
    | input i => exact evalWire_negateProgram_prefix .empty x i
    | gate j => exact j.elim0
  | @gate m p l ih =>
    cases w with
    | input i => exact evalWire_negateProgram_prefix (p.gate l) x i
    | gate j =>
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · have hlast : (⟨N + (Fin.last m).val, by omega⟩ : Fin (N + (m + 1))) = Fin.last (N + m) := by
          ext; simp
        simp only [negRemapWire, hlast, negateProgram, evalWire_gate_last]
        rcases l with ⟨op, ws⟩
        cases op with
        | affine a b =>
          simp only [negFlipLine, interpretation, neg_mul, Finset.sum_neg_distrib]
          ring
        | scale c hc =>
          simp only [negFlipLine, interpretation, ih (ws 0), mul_neg]
        | add =>
          simp only [negFlipLine, interpretation, ih (ws 0), ih (ws 1)]
          ring
        | max r =>
          simp only [negFlipLine, interpretation]
          have h := Finset.inf'_congr (s := (Finset.univ : Finset (Fin (r + 1))))
            Finset.univ_nonempty rfl fun i _ => ih (ws i)
          rw [h]
          apply le_antisymm
          · rw [le_neg]
            refine Finset.sup'_le Finset.univ_nonempty _ fun i hi => ?_
            rw [← le_neg]
            exact Finset.inf'_le (fun j => -evalWire p x (ws j)) hi
          · refine Finset.le_inf' Finset.univ_nonempty _ fun i hi =>
              neg_le_neg (Finset.le_sup' (fun j => evalWire p x (ws j)) hi)
        | min r =>
          simp only [negFlipLine, interpretation]
          have h := Finset.sup'_congr (s := (Finset.univ : Finset (Fin (r + 1))))
            Finset.univ_nonempty rfl fun i _ => ih (ws i)
          rw [h]
          apply le_antisymm
          · refine Finset.sup'_le Finset.univ_nonempty _ fun i hi =>
              neg_le_neg (Finset.inf'_le (fun j => evalWire p x (ws j)) hi)
          · rw [neg_le]
            refine Finset.le_inf' Finset.univ_nonempty _ fun i hi => ?_
            rw [← neg_le]
            exact Finset.le_sup' (fun j => -evalWire p x (ws j)) hi
      · have hc : (⟨N + j'.castSucc.val, by omega⟩ : Fin (N + (m + 1))) =
            (⟨N + j'.val, by omega⟩ : Fin (N + m)).castSucc := rfl
        simp only [negRemapWire, hc, negateProgram, evalWire_gate_castSucc]
        exact ih (.gate j')

theorem evalCircuit_negateCircuit {N : ℕ} (C : Circuit (signature N) N 1) (x : Fin N → ℝ) :
    evalCircuit (negateCircuit C) x = -evalCircuit C x :=
  evalWire_negateProgram C.program x (C.outputs 0)

private theorem negInputPrefix_stats (N : ℕ) : ∀ k : ℕ,
    addGates (negInputPrefix N k) = 0 ∧
    maxGates (negInputPrefix N k) = 0 ∧
    maxWires (negInputPrefix N k) = 0 ∧
    minGates (negInputPrefix N k) = 0 ∧
    minWires (negInputPrefix N k) = 0 ∧
    minFanInProd (negInputPrefix N k) = 1 ∧
    maxFanInProd (negInputPrefix N k) = 1
  | 0 => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | k + 1 => by
    rcases negInputPrefix_stats N k with ⟨h1, h2, h3, h4, h5, h6, h7⟩
    simp [negInputPrefix, addGates, maxGates, maxWires, minGates, minWires,
      minFanInProd, maxFanInProd, Op.addCount, Op.maxCount, Op.maxWireCount,
      Op.minCount, Op.minWireCount, Op.minFanInFactor, Op.maxFanInFactor,
      h1, h2, h3, h4, h5, h6, h7]

theorem negateCircuit_stats {N : ℕ} (C : Circuit (signature N) N 1) :
    circuitAddGates (negateCircuit C) = circuitAddGates C ∧
    circuitMaxGates (negateCircuit C) = circuitMinGates C ∧
    circuitMaxWires (negateCircuit C) = circuitMinWires C ∧
    circuitMinGates (negateCircuit C) = circuitMaxGates C ∧
    circuitMinWires (negateCircuit C) = circuitMaxWires C ∧
    circuitMinFanInProd (negateCircuit C) = circuitMaxFanInProd C ∧
    circuitMaxFanInProd (negateCircuit C) = circuitMinFanInProd C := by
  suffices h : ∀ {g : ℕ} (P : Program (signature N) N g),
      addGates (negateProgram P) = addGates P ∧
      maxGates (negateProgram P) = minGates P ∧
      maxWires (negateProgram P) = minWires P ∧
      minGates (negateProgram P) = maxGates P ∧
      minWires (negateProgram P) = maxWires P ∧
      minFanInProd (negateProgram P) = maxFanInProd P ∧
      maxFanInProd (negateProgram P) = minFanInProd P from h C.program
  intro g P
  induction P with
  | empty => exact negInputPrefix_stats N N
  | gate p l ih =>
    rcases ih with ⟨h1, h2, h3, h4, h5, h6, h7⟩
    rcases l with ⟨op, ws⟩
    cases op <;> simp [negateProgram, negFlipLine, addGates, maxGates, maxWires, minGates,
      minWires, minFanInProd, maxFanInProd, Op.addCount, Op.maxCount, Op.maxWireCount,
      Op.minCount, Op.minWireCount, Op.minFanInFactor, Op.maxFanInFactor,
      h1, h2, h3, h4, h5, h6, h7]

/-- Simultaneous output and input negation `x ↦ -f_C(-x)`: keeps linear coefficients and input
wires unchanged, flips biases `b ↦ -b`, and swaps `max ↔ min`. -/
@[expose] def negateProgramNegInput {N : ℕ} :
    ∀ {g : ℕ}, Program (signature N) N g → Program (signature N) N g
  | _, .empty => .empty
  | _, .gate p ⟨.affine a b, _⟩ => (negateProgramNegInput p).gate ⟨.affine a (-b), Fin.elim0⟩
  | _, .gate p ⟨.scale c hc, ws⟩ => (negateProgramNegInput p).gate ⟨.scale c hc, ws⟩
  | _, .gate p ⟨.add, ws⟩ => (negateProgramNegInput p).gate ⟨.add, ws⟩
  | _, .gate p ⟨.max r, ws⟩ => (negateProgramNegInput p).gate ⟨.min r, ws⟩
  | _, .gate p ⟨.min r, ws⟩ => (negateProgramNegInput p).gate ⟨.max r, ws⟩

/-- Circuit computing `x ↦ -evalCircuit C (-x)` everywhere on `ℝ^N`. -/
@[expose] def negateCircuitNegInput {N : ℕ} (C : Circuit (signature N) N 1) :
    Circuit (signature N) N 1 where
  size := C.size
  program := negateProgramNegInput C.program
  outputs := C.outputs

theorem evalCircuit_negateCircuitNegInput {N : ℕ} (C : Circuit (signature N) N 1)
    (x : Fin N → ℝ) :
    evalCircuit (negateCircuitNegInput C) x = -evalCircuit C (-x) := by
  suffices h : ∀ {g : ℕ} (P : Program (signature N) N g) (w : Wire N g),
      evalWire (negateProgramNegInput P) x w = -evalWire P (-x) w from h C.program (C.outputs 0)
  intro g P
  induction P with
  | empty =>
    intro w; cases w with
    | input i => simp
    | gate j => exact j.elim0
  | gate p l ih =>
    intro w; cases w with
    | input i => simp
    | gate j =>
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · rcases l with ⟨op, ws⟩
        cases op with
        | affine a b =>
          simp only [negateProgramNegInput, evalWire_gate_last, interpretation, Pi.neg_apply,
            mul_neg, Finset.sum_neg_distrib]
          ring
        | scale c hc =>
          simp only [negateProgramNegInput, evalWire_gate_last, interpretation, ih (ws 0), mul_neg]
        | add =>
          simp only [negateProgramNegInput, evalWire_gate_last, interpretation,
            ih (ws 0), ih (ws 1)]
          ring
        | max r =>
          simp only [negateProgramNegInput, evalWire_gate_last, interpretation]
          rw [Finset.inf'_congr Finset.univ_nonempty rfl fun i _ => ih (ws i)]
          apply le_antisymm
          · rw [le_neg]
            refine Finset.sup'_le Finset.univ_nonempty _ fun i hi => ?_
            rw [← le_neg]
            exact Finset.inf'_le (fun j => -evalWire p (-x) (ws j)) hi
          · refine Finset.le_inf' Finset.univ_nonempty _ fun i hi =>
              neg_le_neg (Finset.le_sup' (fun j => evalWire p (-x) (ws j)) hi)
        | min r =>
          simp only [negateProgramNegInput, evalWire_gate_last, interpretation]
          rw [Finset.sup'_congr Finset.univ_nonempty rfl fun i _ => ih (ws i)]
          apply le_antisymm
          · refine Finset.sup'_le Finset.univ_nonempty _ fun i hi =>
              neg_le_neg (Finset.inf'_le (fun j => evalWire p (-x) (ws j)) hi)
          · rw [neg_le]
            refine Finset.le_inf' Finset.univ_nonempty _ fun i hi => ?_
            rw [← neg_le]
            exact Finset.le_sup' (fun j => -evalWire p (-x) (ws j)) hi
      · rcases l with ⟨op, ws⟩
        cases op <;>
          simp only [negateProgramNegInput, evalWire_gate_castSucc] <;>
          exact ih (.gate j')

theorem negateCircuitNegInput_stats {N : ℕ} (C : Circuit (signature N) N 1) :
    circuitAddGates (negateCircuitNegInput C) = circuitAddGates C ∧
    circuitMaxGates (negateCircuitNegInput C) = circuitMinGates C ∧
    circuitMaxWires (negateCircuitNegInput C) = circuitMinWires C ∧
    circuitMinGates (negateCircuitNegInput C) = circuitMaxGates C ∧
    circuitMinWires (negateCircuitNegInput C) = circuitMaxWires C ∧
    circuitMinFanInProd (negateCircuitNegInput C) = circuitMaxFanInProd C ∧
    circuitMaxFanInProd (negateCircuitNegInput C) = circuitMinFanInProd C := by
  suffices h : ∀ {g : ℕ} (P : Program (signature N) N g),
      addGates (negateProgramNegInput P) = addGates P ∧
      maxGates (negateProgramNegInput P) = minGates P ∧
      maxWires (negateProgramNegInput P) = minWires P ∧
      minGates (negateProgramNegInput P) = maxGates P ∧
      minWires (negateProgramNegInput P) = maxWires P ∧
      minFanInProd (negateProgramNegInput P) = maxFanInProd P ∧
      maxFanInProd (negateProgramNegInput P) = minFanInProd P from h C.program
  intro g P
  induction P with
  | empty => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | gate p l ih =>
    rcases ih with ⟨h1, h2, h3, h4, h5, h6, h7⟩
    rcases l with ⟨op, ws⟩
    cases op <;> simp [negateProgramNegInput, addGates, maxGates, maxWires, minGates, minWires,
      minFanInProd, maxFanInProd, Op.addCount, Op.maxCount, Op.maxWireCount, Op.minCount,
      Op.minWireCount, Op.minFanInFactor, Op.maxFanInFactor, h1, h2, h3, h4, h5, h6, h7]

private def liftWireOne {N g : ℕ} : Wire N g → Wire N (g + 1)
  | .input i => .input i
  | .gate j => .gate j.castSucc

/-- Append one signed affine leaf `⟨a, x⟩ + b` and one binary `+`-gate to `C`, increasing `s_+`
by `1` and leaving all other six parameters identical. -/
def addAffineLeaf {N : ℕ} (C : Circuit (signature N) N 1)
    (a : Fin N → ℝ) (b : ℝ) : Circuit (signature N) N 1 where
  size := C.size + 2
  program :=
    let p₁ := C.program.gate ⟨.affine a b, Fin.elim0⟩
    p₁.gate ⟨.add, fun i => if i.val = 0 then liftWireOne (C.outputs 0)
      else .gate (Fin.last C.size)⟩
  outputs _ := .gate (Fin.last (C.size + 1))

theorem evalCircuit_addAffineLeaf {N : ℕ} (C : Circuit (signature N) N 1)
    (a : Fin N → ℝ) (b : ℝ) (x : Fin N → ℝ) :
    evalCircuit (addAffineLeaf C a b) x = evalCircuit C x + ((∑ i : Fin N, a i * x i) + b) := by
  simp only [evalCircuit_eq_evalWire, addAffineLeaf, evalWire_gate_last, interpretation]
  have h0 : evalWire (C.program.gate ⟨.affine a b, Fin.elim0⟩) x (liftWireOne (C.outputs 0)) =
      evalWire C.program x (C.outputs 0) := by
    cases C.outputs 0 <;> simp [liftWireOne]
  have h1 : evalWire (C.program.gate ⟨.affine a b, Fin.elim0⟩) x (.gate (Fin.last C.size)) =
      (∑ i : Fin N, a i * x i) + b := by
    rw [evalWire_gate_last]; rfl
  simp [h0, h1]

theorem addAffineLeaf_stats {N : ℕ} (C : Circuit (signature N) N 1)
    (a : Fin N → ℝ) (b : ℝ) :
    circuitAddGates (addAffineLeaf C a b) = circuitAddGates C + 1 ∧
    circuitMaxGates (addAffineLeaf C a b) = circuitMaxGates C ∧
    circuitMaxWires (addAffineLeaf C a b) = circuitMaxWires C ∧
    circuitMinGates (addAffineLeaf C a b) = circuitMinGates C ∧
    circuitMinWires (addAffineLeaf C a b) = circuitMinWires C ∧
    circuitMinFanInProd (addAffineLeaf C a b) = circuitMinFanInProd C ∧
    circuitMaxFanInProd (addAffineLeaf C a b) = circuitMaxFanInProd C := by
  simp [addAffineLeaf, circuitAddGates, circuitMaxGates, circuitMaxWires, circuitMinGates,
    circuitMinWires, circuitMinFanInProd, circuitMaxFanInProd, addGates, maxGates, maxWires,
    minGates, minWires, minFanInProd, maxFanInProd, Op.addCount, Op.maxCount, Op.maxWireCount,
    Op.minCount, Op.minWireCount, Op.minFanInFactor, Op.maxFanInFactor]

/-! ### Exact Amos–Xu–Kolter ReLU-ICNN and Maxout-ICNN models & embeddings -/

private def liftWireLE {N g g' : ℕ} (h : g ≤ g') : Wire N g → Wire N g'
  | .input i => .input i
  | .gate j => .gate (Fin.castLE h j)

/-- A bundled extension step appending a nonnegative weighted sum to an accumulator wire using
exactly `k` binary `+`-gates and zero `max`/`min` gates. -/
private def appendWeightedSum {N g : ℕ} (p : Program (signature N) N g)
    (acc : Wire N g) :
    ∀ (k : ℕ) (w : Fin k → ℝ) (_hw : ∀ i, 0 ≤ w i), (Fin k → Wire N g) →
      Program (signature N) N (g + 2 * k)
  | 0, _, _, _ => p
  | k + 1, w, hw, src =>
    let p₁ := appendWeightedSum p acc k (fun i => w i.castSucc) (fun i => hw i.castSucc)
      (fun i => src i.castSucc)
    let acc₁ : Wire N (g + 2 * k) :=
      if hk : k = 0 then liftWireLE (by omega) acc
      else .gate ⟨g + 2 * k - 1, by omega⟩
    let p₂ := p₁.gate ⟨.scale (w (Fin.last k)) (hw (Fin.last k)),
      fun _ => liftWireLE (by omega) (src (Fin.last k))⟩
    p₂.gate ⟨.add, fun i => if i.val = 0 then liftWireOne acc₁
      else .gate (Fin.last (g + 2 * k))⟩

private def appendWeightedSumOut {N g : ℕ} (acc : Wire N g) (k : ℕ) :
    Wire N (g + 2 * k) :=
  if hk : k = 0 then liftWireLE (by omega) acc
  else .gate ⟨g + 2 * k - 1, by omega⟩

private theorem evalWire_appendWeightedSum_old {N g : ℕ} (p : Program (signature N) N g)
    (acc : Wire N g) (x : Fin N → ℝ) (old : Wire N g) :
    ∀ (k : ℕ) (w : Fin k → ℝ) (hw : ∀ i, 0 ≤ w i) (src : Fin k → Wire N g),
      evalWire (appendWeightedSum p acc k w hw src) x (liftWireLE (by omega) old) =
        evalWire p x old
  | 0, _, _, _ => by cases old <;> rfl
  | k + 1, w, hw, src => by
    cases old with
    | input i => rfl
    | gate j =>
      let p₁ := appendWeightedSum p acc k (fun i => w i.castSucc) (fun i => hw i.castSucc)
        (fun i => src i.castSucc)
      let p₂ := p₁.gate ⟨.scale (w (Fin.last k)) (hw (Fin.last k)),
        fun _ => liftWireLE (by omega) (src (Fin.last k))⟩
      have h1 : (Fin.castLE (show g ≤ g + 2 * (k + 1) by omega) j) =
          (Fin.castLE (show g ≤ g + 2 * k + 1 by omega) j).castSucc := rfl
      have h2 : (Fin.castLE (show g ≤ g + 2 * k + 1 by omega) j) =
          (Fin.castLE (show g ≤ g + 2 * k by omega) j).castSucc := rfl
      change evalWire (p₂.gate _) x (.gate (Fin.castLE _ j)) = _
      rw [h1, evalWire_gate_castSucc]
      change evalWire (p₁.gate _) x (.gate (Fin.castLE _ j)) = _
      rw [h2, evalWire_gate_castSucc]
      exact evalWire_appendWeightedSum_old p acc x (.gate j) k _ _ _

private theorem evalWire_appendWeightedSum_out {N g : ℕ} (p : Program (signature N) N g)
    (acc : Wire N g) (x : Fin N → ℝ) :
    ∀ (k : ℕ) (w : Fin k → ℝ) (hw : ∀ i, 0 ≤ w i) (src : Fin k → Wire N g),
      evalWire (appendWeightedSum p acc k w hw src) x (appendWeightedSumOut acc k) =
        evalWire p x acc + ∑ i : Fin k, w i * evalWire p x (src i)
  | 0, _, _, _ => by
    simp only [appendWeightedSum, appendWeightedSumOut, ↓reduceDIte, Finset.univ_eq_empty,
      Finset.sum_empty, add_zero]
    cases acc <;> rfl
  | k + 1, w, hw, src => by
    let p₁ := appendWeightedSum p acc k (fun i => w i.castSucc) (fun i => hw i.castSucc)
      (fun i => src i.castSucc)
    let p₂ := p₁.gate ⟨.scale (w (Fin.last k)) (hw (Fin.last k)),
      fun _ => liftWireLE (by omega) (src (Fin.last k))⟩
    have hlast : (⟨g + 2 * (k + 1) - 1, by omega⟩ : Fin (g + 2 * (k + 1))) =
        Fin.last (g + 2 * k + 1) := by ext; simp only [Fin.val_last]; omega
    have h1 : ∀ {m : ℕ} (q : Program (signature N) N m) (l : Line (signature N) N m)
        (u : Wire N m), evalWire (q.gate l) x (liftWireOne u) = evalWire q x u := by
      intro m q l u; cases u <;> simp [liftWireOne]
    change evalWire (p₂.gate _) x (.gate (⟨g + 2 * (k + 1) - 1, _⟩ : Fin (g + 2 * (k + 1)))) = _
    rw [hlast, evalWire_gate_last]
    simp only [interpretation, Fin.isValue, Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero]
    have hacc : evalWire p₂ x (liftWireOne (appendWeightedSumOut acc k)) =
        evalWire p x acc + ∑ i : Fin k, w i.castSucc * evalWire p x (src i.castSucc) := by
      rw [h1]
      exact evalWire_appendWeightedSum_out p acc x k _ _ _
    have hsc : evalWire p₂ x (.gate (Fin.last (g + 2 * k))) =
        w (Fin.last k) * evalWire p x (src (Fin.last k)) := by
      dsimp only [p₂]
      rw [evalWire_gate_last]
      simp only [interpretation]
      rw [evalWire_appendWeightedSum_old p acc x (src (Fin.last k)) k]
    change evalWire p₂ x (liftWireOne (appendWeightedSumOut acc k)) +
      evalWire p₂ x (.gate (Fin.last (g + 2 * k))) = _
    rw [hacc, hsc, Fin.sum_univ_castSucc]
    ring

private theorem appendWeightedSum_stats {N g : ℕ} (p : Program (signature N) N g)
    (acc : Wire N g) :
    ∀ (k : ℕ) (w : Fin k → ℝ) (hw : ∀ i, 0 ≤ w i) (src : Fin k → Wire N g),
      addGates (appendWeightedSum p acc k w hw src) = addGates p + k ∧
      maxGates (appendWeightedSum p acc k w hw src) = maxGates p ∧
      maxWires (appendWeightedSum p acc k w hw src) = maxWires p ∧
      minGates (appendWeightedSum p acc k w hw src) = minGates p ∧
      minWires (appendWeightedSum p acc k w hw src) = minWires p ∧
      minFanInProd (appendWeightedSum p acc k w hw src) = minFanInProd p
  | 0, _, _, _ => ⟨by simp [appendWeightedSum], rfl, rfl, rfl, rfl, rfl⟩
  | k + 1, w, hw, src => by
    rcases appendWeightedSum_stats p acc k (fun i => w i.castSucc) (fun i => hw i.castSucc)
      (fun i => src i.castSucc) with ⟨h1, h2, h3, h4, h5, h6⟩
    simp only [appendWeightedSum, addGates, maxGates, maxWires, minGates, minWires, minFanInProd,
      Op.addCount, Op.maxCount, Op.maxWireCount, Op.minCount, Op.minWireCount, Op.minFanInFactor,
      h1, h2, h3, h4, h5, h6, add_zero, mul_one, and_true]
    omega

/-- An unrestricted signed-input **Amos–Xu–Kolter ReLU-ICNN** ([AmosXuKolter2017]) on `ℝ^N` with
`s` hidden ReLU neurons in topological order. All hidden-to-hidden and hidden-to-output weights
are nonnegative (`≥ 0`), while all direct input and skip-from-input weights `hiddenA`, `outA` are
completely unrestricted signed real vectors, and biases `hiddenB`, `outB` are arbitrary reals. -/
structure ReLUICNN (N s : ℕ) where
  /-- Nonnegative hidden-to-hidden weights `w_{ij} ≥ 0` (`j < i`). -/
  hiddenW : (i : Fin s) → Fin i.val → ℝ
  /-- Nonnegativity of hidden-to-hidden weights. -/
  hiddenW_nonneg : ∀ (i : Fin s) (j : Fin i.val), 0 ≤ hiddenW i j
  /-- Unrestricted signed input/skip weights `a_i ∈ ℝ^N`. -/
  hiddenA : Fin s → Fin N → ℝ
  /-- Arbitrary real bias `b_i ∈ ℝ`. -/
  hiddenB : Fin s → ℝ
  /-- Nonnegative output weights `w_{out, j} ≥ 0`. -/
  outW : Fin s → ℝ
  /-- Nonnegativity of output weights. -/
  outW_nonneg : ∀ j : Fin s, 0 ≤ outW j
  /-- Unrestricted signed direct input-to-output weights `a_{out} ∈ ℝ^N`. -/
  outA : Fin N → ℝ
  /-- Arbitrary real output bias `b_{out} ∈ ℝ`. -/
  outB : ℝ

/-- Evaluate hidden neuron `k` (`k < s`) of a `ReLUICNN` by well-founded recursion on `k`. -/
@[expose] noncomputable def ReLUICNN.hiddenVal {N s : ℕ} (net : ReLUICNN N s) (x : Fin N → ℝ)
    (k : ℕ) (hk : k < s) : ℝ :=
  max 0 (((∑ m : Fin N, net.hiddenA ⟨k, hk⟩ m * x m) + net.hiddenB ⟨k, hk⟩) +
    ∑ j : Fin k, net.hiddenW ⟨k, hk⟩ j * net.hiddenVal x j.val (lt_trans j.isLt hk))

/-- Evaluate a `ReLUICNN` at input vector `x : Fin N → ℝ`. -/
@[expose] noncomputable def ReLUICNN.eval {N s : ℕ} (net : ReLUICNN N s) (x : Fin N → ℝ) : ℝ :=
  ((∑ m : Fin N, net.outA m * x m) + net.outB) +
    ∑ j : Fin s, net.outW j * net.hiddenVal x j.val j.isLt

private structure PartialBuild (N k : ℕ) where
  size : ℕ
  prog : Program (signature N) N size
  neuronWire : Fin k → Wire N size

private def ReLUICNN.buildPrefix {N s : ℕ} (net : ReLUICNN N s) :
    ∀ k : ℕ, k ≤ s → PartialBuild N k
  | 0, _ => ⟨0, .empty, Fin.elim0⟩
  | k + 1, hk =>
    let prev := net.buildPrefix k (Nat.le_of_succ_le hk)
    let i : Fin s := ⟨k, hk⟩
    let p₁ := prev.prog.gate ⟨.affine (net.hiddenA i) (net.hiddenB i), Fin.elim0⟩
    let acc : Wire N (prev.size + 1) := .gate (Fin.last prev.size)
    let src : Fin k → Wire N (prev.size + 1) := fun j => liftWireOne (prev.neuronWire j)
    let p₂ := appendWeightedSum p₁ acc k (net.hiddenW i) (net.hiddenW_nonneg i) src
    let preWire := appendWeightedSumOut acc k
    let p₃ := p₂.gate ⟨.affine 0 0, Fin.elim0⟩
    let p₄ := p₃.gate ⟨.max 1, fun b => if b.val = 0 then .gate (Fin.last _)
      else liftWireOne preWire⟩
    { size := prev.size + 1 + 2 * k + 2
      prog := p₄
      neuronWire := Fin.snoc (fun j => liftWireLE (by omega) (prev.neuronWire j))
        (.gate (Fin.last _)) }

/-- Embed a `ReLUICNN` into a pure signed-input `max`-circuit (`G_min = ∅`). -/
def ReLUICNN.toCircuit {N s : ℕ} (net : ReLUICNN N s) :
    Circuit (signature N) N 1 :=
  let pref := net.buildPrefix s le_rfl
  let p₁ := pref.prog.gate ⟨.affine net.outA net.outB, Fin.elim0⟩
  let acc : Wire N (pref.size + 1) := .gate (Fin.last pref.size)
  let src : Fin s → Wire N (pref.size + 1) := fun j => liftWireOne (pref.neuronWire j)
  { size := pref.size + 1 + 2 * s
    program := appendWeightedSum p₁ acc s net.outW net.outW_nonneg src
    outputs _ := appendWeightedSumOut acc s }

private theorem ReLUICNN.eval_buildPrefix {N s : ℕ} (net : ReLUICNN N s) (x : Fin N → ℝ) :
    ∀ (k : ℕ) (hk : k ≤ s) (j : Fin k),
      evalWire (net.buildPrefix k hk).prog x ((net.buildPrefix k hk).neuronWire j) =
        net.hiddenVal x j.val (lt_of_lt_of_le j.isLt hk)
  | 0, _, j => j.elim0
  | k + 1, hk, j => by
    have hlift : ∀ {m : ℕ} (q : Program (signature N) N m) (l : Line (signature N) N m)
        (u : Wire N m), evalWire (q.gate l) x (liftWireOne u) = evalWire q x u := by
      intro m q l u; cases u <;> simp [liftWireOne]
    have hold : ∀ (j' : Fin k),
        evalWire (net.buildPrefix (k + 1) hk).prog x
          (liftWireLE (show (net.buildPrefix k (Nat.le_of_succ_le hk)).size ≤
            (net.buildPrefix k (Nat.le_of_succ_le hk)).size + 1 + 2 * k + 2 by omega)
            ((net.buildPrefix k (Nat.le_of_succ_le hk)).neuronWire j')) =
          net.hiddenVal x j'.val (lt_of_lt_of_le j'.isLt (Nat.le_of_succ_le hk)) := by
      intro j'
      let prev := net.buildPrefix k (Nat.le_of_succ_le hk)
      let p₁ := prev.prog.gate ⟨.affine (net.hiddenA ⟨k, hk⟩) (net.hiddenB ⟨k, hk⟩), Fin.elim0⟩
      let acc : Wire N (prev.size + 1) := .gate (Fin.last prev.size)
      let src : Fin k → Wire N (prev.size + 1) := fun j => liftWireOne (prev.neuronWire j)
      let p₂ := appendWeightedSum p₁ acc k (net.hiddenW ⟨k, hk⟩) (net.hiddenW_nonneg ⟨k, hk⟩) src
      let p₃ := p₂.gate ⟨.affine 0 0, Fin.elim0⟩
      have hgate2 : ∀ (w : Wire N prev.size),
          evalWire (net.buildPrefix (k + 1) hk).prog x
            (liftWireLE (show prev.size ≤ prev.size + 1 + 2 * k + 2 by omega) w) =
            evalWire prev.prog x w := by
        intro w; cases w with
        | input i => rfl
        | gate g₀ =>
          have hA : Fin.castLE (show prev.size ≤ prev.size + 1 + 2 * k + 2 by omega) g₀ =
              (Fin.castLE (show prev.size ≤ prev.size + 1 + 2 * k + 1 by omega) g₀).castSucc := rfl
          have hB : Fin.castLE (show prev.size ≤ prev.size + 1 + 2 * k + 1 by omega) g₀ =
              (Fin.castLE (show prev.size ≤ prev.size + 1 + 2 * k by omega) g₀).castSucc := rfl
          change evalWire (p₃.gate _) x (.gate (Fin.castLE _ g₀)) = _
          rw [hA, evalWire_gate_castSucc]
          change evalWire (p₂.gate _) x (.gate (Fin.castLE _ g₀)) = _
          rw [hB, evalWire_gate_castSucc]
          have := evalWire_appendWeightedSum_old p₁ acc x (.gate g₀.castSucc) k
            (net.hiddenW ⟨k, hk⟩) (net.hiddenW_nonneg ⟨k, hk⟩) src
          rw [evalWire_gate_castSucc] at this
          exact this
      rw [hgate2]
      exact net.eval_buildPrefix x k (Nat.le_of_succ_le hk) j'
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · let prev := net.buildPrefix k (Nat.le_of_succ_le hk)
      let p₁ := prev.prog.gate ⟨.affine (net.hiddenA ⟨k, hk⟩) (net.hiddenB ⟨k, hk⟩), Fin.elim0⟩
      let acc : Wire N (prev.size + 1) := .gate (Fin.last prev.size)
      let src : Fin k → Wire N (prev.size + 1) := fun j => liftWireOne (prev.neuronWire j)
      let p₂ := appendWeightedSum p₁ acc k (net.hiddenW ⟨k, hk⟩) (net.hiddenW_nonneg ⟨k, hk⟩) src
      let p₃ := p₂.gate ⟨.affine 0 0, Fin.elim0⟩
      change evalWire (p₃.gate _) x
        (Fin.snoc (α := fun _ => Wire N (prev.size + 1 + 2 * k + 2))
          (fun j => liftWireLE (show prev.size ≤ prev.size + 1 + 2 * k + 2 by omega)
            (prev.neuronWire j)) (Wire.gate (Fin.last _)) (Fin.last k)) = _
      rw [Fin.snoc_last, evalWire_gate_last]
      simp only [interpretation]
      have hsup2 : ∀ f : Fin 2 → ℝ, Finset.univ.sup' Finset.univ_nonempty f = max (f 0) (f 1) := by
        intro f
        apply le_antisymm
        · refine Finset.sup'_le _ _ fun b _ => by fin_cases b <;> simp
        · exact max_le (Finset.le_sup' f (Finset.mem_univ 0))
            (Finset.le_sup' f (Finset.mem_univ 1))
      rw [hsup2]
      simp only [Fin.isValue, Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero]
      have hz : evalWire p₃ x (.gate (Fin.last (prev.size + 1 + 2 * k))) = 0 := by
        dsimp only [p₃]; rw [evalWire_gate_last]; simp [interpretation]
      rw [hz, hlift, evalWire_appendWeightedSum_out, evalWire_gate_last]
      simp only [interpretation]
      rw [ReLUICNN.hiddenVal]
      have hsum : ∑ m : Fin k, net.hiddenW ⟨k, hk⟩ m * evalWire p₁ x (src m) =
          ∑ m : Fin k, net.hiddenW ⟨k, hk⟩ m *
            net.hiddenVal x m.val (lt_trans m.isLt hk) :=
        Finset.sum_congr rfl fun m _ => by
          rw [hlift, net.eval_buildPrefix x k (Nat.le_of_succ_le hk) m]
      exact congrArg (max 0) (congrArg _ hsum)
    · dsimp only [ReLUICNN.buildPrefix]
      rw [Fin.snoc_castSucc]
      exact hold j'

/-- Exact evaluation equivalence between a `ReLUICNN` and its pure `max`-circuit embedding. -/
theorem ReLUICNN.eval_toCircuit {N s : ℕ} (net : ReLUICNN N s) (x : Fin N → ℝ) :
    evalCircuit net.toCircuit x = net.eval x := by
  simp only [evalCircuit_eq_evalWire, ReLUICNN.toCircuit, evalWire_appendWeightedSum_out,
    evalWire_gate_last, interpretation, ReLUICNN.eval]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : ∀ {m : ℕ} (q : Program (signature N) N m) (l : Line (signature N) N m)
      (u : Wire N m), evalWire (q.gate l) x (liftWireOne u) = evalWire q x u := by
    intro m q l u; cases u <;> simp [liftWireOne]
  rw [h1, net.eval_buildPrefix x s le_rfl j]

private theorem ReLUICNN.buildPrefix_stats {N s : ℕ} (net : ReLUICNN N s) :
    ∀ (k : ℕ) (hk : k ≤ s),
      2 * addGates (net.buildPrefix k hk).prog = k * (k - 1) ∧
      maxGates (net.buildPrefix k hk).prog = k ∧
      maxWires (net.buildPrefix k hk).prog = 2 * k ∧
      minGates (net.buildPrefix k hk).prog = 0 ∧
      minFanInProd (net.buildPrefix k hk).prog = 1
  | 0, _ => by simp [ReLUICNN.buildPrefix, addGates, maxGates, maxWires, minGates, minFanInProd]
  | k + 1, hk => by
    rcases net.buildPrefix_stats k (Nat.le_of_succ_le hk) with ⟨h1, h2, h3, h4, h5⟩
    have hws := appendWeightedSum_stats
      ((net.buildPrefix k (Nat.le_of_succ_le hk)).prog.gate
        ⟨.affine (net.hiddenA ⟨k, hk⟩) (net.hiddenB ⟨k, hk⟩), Fin.elim0⟩)
      (.gate (Fin.last _)) k (net.hiddenW ⟨k, hk⟩) (net.hiddenW_nonneg ⟨k, hk⟩)
      (fun j => liftWireOne ((net.buildPrefix k (Nat.le_of_succ_le hk)).neuronWire j))
    rcases hws with ⟨ha, hm, hmw, hmi, _, hq⟩
    simp only [ReLUICNN.buildPrefix, addGates, maxGates, maxWires, minGates, minFanInProd,
      Op.addCount, Op.maxCount, Op.maxWireCount, Op.minCount, Op.minFanInFactor,
      add_zero, mul_one] at ha hm hmw hmi hq ⊢
    refine ⟨?_, by omega, by omega, by omega, by rw [hq, h5]⟩
    rw [ha]
    cases k with
    | zero => simp only [zero_add, add_zero, mul_zero, Nat.zero_sub] at h1 ⊢; omega
    | succ k' =>
      simp only [Nat.add_sub_cancel] at h1 ⊢
      linarith

/-- Exact pure-`max` circuit complexity of `ReLUICNN.toCircuit` (zero dimension `N` factor!). -/
theorem ReLUICNN.toCircuit_complexity_le {N s : ℕ} (net : ReLUICNN N s) :
    circuitMinGates net.toCircuit = 0 ∧
    circuitMinFanInProd net.toCircuit = 1 ∧
    2 * (circuitAddGates net.toCircuit + circuitMaxGates net.toCircuit +
      circuitMaxWires net.toCircuit) ≤ s * (s + 7) := by
  rcases net.buildPrefix_stats s le_rfl with ⟨h1, h2, h3, h4, h5⟩
  have hws := appendWeightedSum_stats
    ((net.buildPrefix s le_rfl).prog.gate ⟨.affine net.outA net.outB, Fin.elim0⟩)
    (.gate (Fin.last _)) s net.outW net.outW_nonneg
    (fun j => liftWireOne ((net.buildPrefix s le_rfl).neuronWire j))
  rcases hws with ⟨ha, hm, hmw, hmi, _, hq⟩
  simp only [ReLUICNN.toCircuit, circuitAddGates, circuitMaxGates, circuitMaxWires,
    circuitMinGates, circuitMinFanInProd, addGates, maxGates, maxWires, minGates, minFanInProd,
    Op.addCount, Op.maxCount, Op.maxWireCount, Op.minCount, Op.minFanInFactor,
    add_zero, mul_one] at ha hm hmw hmi hq ⊢
  refine ⟨by omega, by rw [hq, h5], ?_⟩
  rw [ha, hm, hmw, h2, h3]
  cases s with
  | zero => simp only [zero_add, add_zero, mul_zero, Nat.zero_sub] at h1 ⊢; omega
  | succ s' =>
    simp only [Nat.add_sub_cancel] at h1 ⊢
    nlinarith

/-- A general signed-input **input-convex maxout network** on `ℝ^N` with `s` hidden maxout
neurons, where neuron `i` takes the maximum of `rankPred i + 1 ≥ 1` affine pre-activations with
nonnegative hidden weights and arbitrary signed input/skip weights. -/
structure MaxoutICNN (N s : ℕ) where
  /-- One less than the rank `r_i ≥ 1` of hidden neuron `i`. -/
  rankPred : Fin s → ℕ
  /-- Nonnegative hidden-to-hidden weights `w_{i, m, j} ≥ 0`. -/
  hiddenW : (i : Fin s) → Fin (rankPred i + 1) → Fin i.val → ℝ
  /-- Nonnegativity of hidden-to-hidden weights. -/
  hiddenW_nonneg : ∀ (i : Fin s) (m : Fin (rankPred i + 1)) (j : Fin i.val), 0 ≤ hiddenW i m j
  /-- Unrestricted signed input/skip weights. -/
  hiddenA : (i : Fin s) → Fin (rankPred i + 1) → Fin N → ℝ
  /-- Arbitrary real biases. -/
  hiddenB : (i : Fin s) → Fin (rankPred i + 1) → ℝ
  /-- Nonnegative output weights. -/
  outW : Fin s → ℝ
  /-- Nonnegativity of output weights. -/
  outW_nonneg : ∀ j : Fin s, 0 ≤ outW j
  /-- Unrestricted signed direct input-to-output weights. -/
  outA : Fin N → ℝ
  /-- Arbitrary real output bias. -/
  outB : ℝ

/-- Total number of affine pre-activations `N_aff = ∑_{i=1}^s r_i ≥ s`. -/
@[expose] def MaxoutICNN.totalAffine {N s : ℕ} (net : MaxoutICNN N s) : ℕ :=
  ∑ i : Fin s, (net.rankPred i + 1)

/-- Evaluate hidden neuron `k` (`k < s`) of a `MaxoutICNN`. -/
@[expose] noncomputable def MaxoutICNN.hiddenVal {N s : ℕ} (net : MaxoutICNN N s)
    (x : Fin N → ℝ) (k : ℕ) (hk : k < s) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun m : Fin (net.rankPred ⟨k, hk⟩ + 1) =>
    ((∑ e : Fin N, net.hiddenA ⟨k, hk⟩ m e * x e) + net.hiddenB ⟨k, hk⟩ m) +
      ∑ j : Fin k, net.hiddenW ⟨k, hk⟩ m j * net.hiddenVal x j.val (lt_trans j.isLt hk)

/-- Evaluate a `MaxoutICNN` at input vector `x : Fin N → ℝ`. -/
@[expose] noncomputable def MaxoutICNN.eval {N s : ℕ} (net : MaxoutICNN N s) (x : Fin N → ℝ) : ℝ :=
  ((∑ e : Fin N, net.outA e * x e) + net.outB) +
    ∑ j : Fin s, net.outW j * net.hiddenVal x j.val j.isLt

private structure PartialBuildGe (N g k : ℕ) where
  size : ℕ
  size_ge : g ≤ size
  prog : Program (signature N) N size
  neuronWire : Fin k → Wire N size

private def appendBranches {N g k : ℕ} (base : Program (signature N) N g)
    (src : Fin k → Wire N g) :
    ∀ (r : ℕ) (w : Fin r → Fin k → ℝ) (_hw : ∀ m j, 0 ≤ w m j),
      (Fin r → Fin N → ℝ) → (Fin r → ℝ) → PartialBuildGe N g r
  | 0, _, _, _, _ => ⟨g, le_rfl, base, Fin.elim0⟩
  | r + 1, w, hw, a, b =>
    let prev := appendBranches base src r (fun m => w m.castSucc) (fun m => hw m.castSucc)
      (fun m => a m.castSucc) (fun m => b m.castSucc)
    let p₁ := prev.prog.gate ⟨.affine (a (Fin.last r)) (b (Fin.last r)), Fin.elim0⟩
    let acc : Wire N (prev.size + 1) := .gate (Fin.last prev.size)
    let src' : Fin k → Wire N (prev.size + 1) :=
      fun j => liftWireLE (Nat.le_succ_of_le prev.size_ge) (src j)
    let p₂ := appendWeightedSum p₁ acc k (w (Fin.last r)) (hw (Fin.last r)) src'
    { size := prev.size + 1 + 2 * k
      size_ge := Nat.le_trans prev.size_ge (by omega)
      prog := p₂
      neuronWire := Fin.snoc (fun m => liftWireLE (by omega) (prev.neuronWire m))
        (appendWeightedSumOut acc k) }

private theorem evalWire_appendBranches_old {N g k : ℕ} (base : Program (signature N) N g)
    (src : Fin k → Wire N g) (x : Fin N → ℝ) (old : Wire N g) :
    ∀ (r : ℕ) (w : Fin r → Fin k → ℝ) (hw : ∀ m j, 0 ≤ w m j)
      (a : Fin r → Fin N → ℝ) (b : Fin r → ℝ),
      evalWire (appendBranches base src r w hw a b).prog x
        (liftWireLE (appendBranches base src r w hw a b).size_ge old) =
        evalWire base x old
  | 0, _, _, _, _ => by cases old <;> rfl
  | r + 1, w, hw, a, b => by
    cases old with
    | input i => rfl
    | gate g₀ =>
      let prev := appendBranches base src r (fun m => w m.castSucc) (fun m => hw m.castSucc)
        (fun m => a m.castSucc) (fun m => b m.castSucc)
      let p₁ := prev.prog.gate ⟨.affine (a (Fin.last r)) (b (Fin.last r)), Fin.elim0⟩
      have hws := evalWire_appendWeightedSum_old p₁ (.gate (Fin.last prev.size)) x
        (.gate (Fin.castLE prev.size_ge g₀).castSucc) k (w (Fin.last r)) (hw (Fin.last r))
        (fun j => liftWireLE (Nat.le_succ_of_le prev.size_ge) (src j))
      have heq := evalWire_gate_castSucc prev.prog
        ⟨.affine (a (Fin.last r)) (b (Fin.last r)), Fin.elim0⟩ x (Fin.castLE prev.size_ge g₀)
      have ih := evalWire_appendBranches_old base src x (.gate g₀) r
        (fun m => w m.castSucc) (fun m => hw m.castSucc)
        (fun m => a m.castSucc) (fun m => b m.castSucc)
      exact hws.trans (heq.trans ih)

private theorem evalWire_appendBranches_branch {N g k : ℕ} (base : Program (signature N) N g)
    (src : Fin k → Wire N g) (x : Fin N → ℝ) :
    ∀ (r : ℕ) (w : Fin r → Fin k → ℝ) (hw : ∀ m j, 0 ≤ w m j)
      (a : Fin r → Fin N → ℝ) (b : Fin r → ℝ) (m : Fin r),
      evalWire (appendBranches base src r w hw a b).prog x
        ((appendBranches base src r w hw a b).neuronWire m) =
        ((∑ e : Fin N, a m e * x e) + b m) + ∑ j : Fin k, w m j * evalWire base x (src j)
  | 0, _, _, _, _, m => m.elim0
  | r + 1, w, hw, a, b, m => by
    let prev := appendBranches base src r (fun m => w m.castSucc) (fun m => hw m.castSucc)
      (fun m => a m.castSucc) (fun m => b m.castSucc)
    let p₁ := prev.prog.gate ⟨.affine (a (Fin.last r)) (b (Fin.last r)), Fin.elim0⟩
    refine Fin.lastCases ?_ (fun m' => ?_) m
    · dsimp only [appendBranches]
      rw [Fin.snoc_last, evalWire_appendWeightedSum_out, evalWire_gate_last]
      simp only [interpretation]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      cases hj : src j with
      | input i => rfl
      | gate g₀ =>
        change w (Fin.last r) j * evalWire p₁ x (.gate (Fin.castLE prev.size_ge g₀).castSucc) = _
        rw [evalWire_gate_castSucc]
        exact congrArg (w (Fin.last r) j * ·)
          (evalWire_appendBranches_old base src x (.gate g₀) r _ _ _ _)
    · dsimp only [appendBranches]
      rw [Fin.snoc_castSucc]
      have ih := evalWire_appendBranches_branch base src x r
        (fun m => w m.castSucc) (fun m => hw m.castSucc)
        (fun m => a m.castSucc) (fun m => b m.castSucc) m'
      generalize hmw : prev.neuronWire m' = u at ih ⊢
      cases u with
      | input i => exact ih
      | gate g₀ =>
        have hws := evalWire_appendWeightedSum_old p₁ (.gate (Fin.last prev.size)) x
          (.gate g₀.castSucc) k (w (Fin.last r)) (hw (Fin.last r))
          (fun j => liftWireLE (Nat.le_succ_of_le prev.size_ge) (src j))
        have heq := evalWire_gate_castSucc prev.prog
          ⟨.affine (a (Fin.last r)) (b (Fin.last r)), Fin.elim0⟩ x g₀
        exact hws.trans (heq.trans ih)

private theorem appendBranches_stats {N g k : ℕ} (base : Program (signature N) N g)
    (src : Fin k → Wire N g) :
    ∀ (r : ℕ) (w : Fin r → Fin k → ℝ) (hw : ∀ m j, 0 ≤ w m j)
      (a : Fin r → Fin N → ℝ) (b : Fin r → ℝ),
      addGates (appendBranches base src r w hw a b).prog = addGates base + r * k ∧
      maxGates (appendBranches base src r w hw a b).prog = maxGates base ∧
      maxWires (appendBranches base src r w hw a b).prog = maxWires base ∧
      minGates (appendBranches base src r w hw a b).prog = minGates base ∧
      minFanInProd (appendBranches base src r w hw a b).prog = minFanInProd base
  | 0, _, _, _, _ => ⟨by simp [appendBranches], rfl, rfl, rfl, rfl⟩
  | r + 1, w, hw, a, b => by
    let prev := appendBranches base src r (fun m => w m.castSucc) (fun m => hw m.castSucc)
      (fun m => a m.castSucc) (fun m => b m.castSucc)
    rcases appendBranches_stats base src r (fun m => w m.castSucc) (fun m => hw m.castSucc)
      (fun m => a m.castSucc) (fun m => b m.castSucc) with ⟨h1, h2, h3, h4, h5⟩
    have hws := appendWeightedSum_stats
      (prev.prog.gate ⟨.affine (a (Fin.last r)) (b (Fin.last r)), Fin.elim0⟩)
      (.gate (Fin.last prev.size)) k (w (Fin.last r)) (hw (Fin.last r))
      (fun j => liftWireLE (Nat.le_succ_of_le prev.size_ge) (src j))
    rcases hws with ⟨ha, hm, hmw, hmi, _, hq⟩
    simp only [appendBranches, addGates, maxGates, maxWires, minGates, minFanInProd,
      Op.addCount, Op.maxCount, Op.maxWireCount, Op.minCount, Op.minFanInFactor,
      add_zero, mul_one] at ha hm hmw hmi hq ⊢
    refine ⟨?_, hm.trans h2, hmw.trans h3, hmi.trans h4, hq.trans h5⟩
    rw [ha, h1]; ring

private def MaxoutICNN.buildPrefix {N s : ℕ} (net : MaxoutICNN N s) :
    ∀ k : ℕ, k ≤ s → PartialBuild N k
  | 0, _ => ⟨0, .empty, Fin.elim0⟩
  | k + 1, hk =>
    let prev := net.buildPrefix k (Nat.le_of_succ_le hk)
    let i : Fin s := ⟨k, hk⟩
    let br := appendBranches prev.prog prev.neuronWire (net.rankPred i + 1)
      (net.hiddenW i) (net.hiddenW_nonneg i) (net.hiddenA i) (net.hiddenB i)
    { size := br.size + 1
      prog := br.prog.gate ⟨.max (net.rankPred i), br.neuronWire⟩
      neuronWire := Fin.snoc
        (fun j => liftWireLE (Nat.le_succ_of_le br.size_ge) (prev.neuronWire j))
        (.gate (Fin.last br.size)) }

/-- Embed a `MaxoutICNN` into a pure signed-input `max`-circuit (`G_min = ∅`). -/
def MaxoutICNN.toCircuit {N s : ℕ} (net : MaxoutICNN N s) :
    Circuit (signature N) N 1 :=
  let pref := net.buildPrefix s le_rfl
  let p₁ := pref.prog.gate ⟨.affine net.outA net.outB, Fin.elim0⟩
  let acc : Wire N (pref.size + 1) := .gate (Fin.last pref.size)
  let src : Fin s → Wire N (pref.size + 1) := fun j => liftWireOne (pref.neuronWire j)
  { size := pref.size + 1 + 2 * s
    program := appendWeightedSum p₁ acc s net.outW net.outW_nonneg src
    outputs _ := appendWeightedSumOut acc s }

private theorem MaxoutICNN.eval_buildPrefix {N s : ℕ} (net : MaxoutICNN N s) (x : Fin N → ℝ) :
    ∀ (k : ℕ) (hk : k ≤ s) (j : Fin k),
      evalWire (net.buildPrefix k hk).prog x ((net.buildPrefix k hk).neuronWire j) =
        net.hiddenVal x j.val (lt_of_lt_of_le j.isLt hk)
  | 0, _, j => j.elim0
  | k + 1, hk, j => by
    let prev := net.buildPrefix k (Nat.le_of_succ_le hk)
    let br := appendBranches prev.prog prev.neuronWire (net.rankPred ⟨k, hk⟩ + 1)
      (net.hiddenW ⟨k, hk⟩) (net.hiddenW_nonneg ⟨k, hk⟩) (net.hiddenA ⟨k, hk⟩) (net.hiddenB ⟨k, hk⟩)
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · dsimp only [MaxoutICNN.buildPrefix]
      rw [Fin.snoc_last, evalWire_gate_last]
      simp only [interpretation]
      rw [MaxoutICNN.hiddenVal]
      refine Finset.sup'_congr Finset.univ_nonempty rfl fun m _ => ?_
      rw [evalWire_appendBranches_branch]
      congr 1
      refine Finset.sum_congr rfl fun t _ =>
        congrArg _ (net.eval_buildPrefix x k (Nat.le_of_succ_le hk) t)
    · dsimp only [MaxoutICNN.buildPrefix]
      rw [Fin.snoc_castSucc]
      have ih := net.eval_buildPrefix x k (Nat.le_of_succ_le hk) j'
      generalize hw : prev.neuronWire j' = u at ih ⊢
      cases u with
      | input i => exact ih
      | gate g₀ =>
        change evalWire (br.prog.gate _) x (.gate (Fin.castLE br.size_ge g₀).castSucc) = _
        rw [evalWire_gate_castSucc]
        exact (evalWire_appendBranches_old prev.prog prev.neuronWire x (.gate g₀)
          (net.rankPred ⟨k, hk⟩ + 1) (net.hiddenW ⟨k, hk⟩) (net.hiddenW_nonneg ⟨k, hk⟩)
          (net.hiddenA ⟨k, hk⟩) (net.hiddenB ⟨k, hk⟩)).trans ih

/-- Exact evaluation equivalence between a `MaxoutICNN` and its pure `max`-circuit embedding. -/
theorem MaxoutICNN.eval_toCircuit {N s : ℕ} (net : MaxoutICNN N s) (x : Fin N → ℝ) :
    evalCircuit net.toCircuit x = net.eval x := by
  simp only [evalCircuit_eq_evalWire, MaxoutICNN.toCircuit, evalWire_appendWeightedSum_out,
    evalWire_gate_last, interpretation, MaxoutICNN.eval]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : ∀ {m : ℕ} (q : Program (signature N) N m) (l : Line (signature N) N m)
      (u : Wire N m), evalWire (q.gate l) x (liftWireOne u) = evalWire q x u := by
    intro m q l u; cases u <;> simp [liftWireOne]
  rw [h1, net.eval_buildPrefix x s le_rfl j]

private theorem MaxoutICNN.buildPrefix_stats {N s : ℕ} (net : MaxoutICNN N s) :
    ∀ (k : ℕ) (hk : k ≤ s),
      addGates (net.buildPrefix k hk).prog =
        ∑ i : Fin k, (net.rankPred ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ + 1) * i.val ∧
      maxGates (net.buildPrefix k hk).prog = k ∧
      maxWires (net.buildPrefix k hk).prog =
        ∑ i : Fin k, (net.rankPred ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ + 1) ∧
      minGates (net.buildPrefix k hk).prog = 0 ∧
      minFanInProd (net.buildPrefix k hk).prog = 1
  | 0, _ => by simp [MaxoutICNN.buildPrefix, addGates, maxGates, maxWires, minGates, minFanInProd]
  | k + 1, hk => by
    rcases net.buildPrefix_stats k (Nat.le_of_succ_le hk) with ⟨h1, h2, h3, h4, h5⟩
    rcases appendBranches_stats (net.buildPrefix k (Nat.le_of_succ_le hk)).prog
      (net.buildPrefix k (Nat.le_of_succ_le hk)).neuronWire
      (net.rankPred ⟨k, hk⟩ + 1) (net.hiddenW ⟨k, hk⟩) (net.hiddenW_nonneg ⟨k, hk⟩)
      (net.hiddenA ⟨k, hk⟩) (net.hiddenB ⟨k, hk⟩) with ⟨ha, hm, hmw, hmi, hq⟩
    simp only [MaxoutICNN.buildPrefix, addGates, maxGates, maxWires, minGates, minFanInProd,
      Op.addCount, Op.maxCount, Op.maxWireCount, Op.minCount, Op.minFanInFactor,
      add_zero, mul_one, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
    exact ⟨by rw [ha, h1], by rw [hm, h2], by rw [hmw, h3], by rw [hmi, h4], by rw [hq, h5]⟩

/-- Exact pure-`max` circuit complexity of `MaxoutICNN.toCircuit`:
`s_+ + s_max + W_max ≤ N_aff ^ 2 + 2 * N_aff`. -/
theorem MaxoutICNN.toCircuit_complexity_le {N s : ℕ} (net : MaxoutICNN N s) :
    circuitMinGates net.toCircuit = 0 ∧
    circuitMinFanInProd net.toCircuit = 1 ∧
    circuitAddGates net.toCircuit + circuitMaxGates net.toCircuit +
      circuitMaxWires net.toCircuit ≤ net.totalAffine ^ 2 + 2 * net.totalAffine := by
  rcases net.buildPrefix_stats s le_rfl with ⟨h1, h2, h3, h4, h5⟩
  have hws := appendWeightedSum_stats
    ((net.buildPrefix s le_rfl).prog.gate ⟨.affine net.outA net.outB, Fin.elim0⟩)
    (.gate (Fin.last _)) s net.outW net.outW_nonneg
    (fun j => liftWireOne ((net.buildPrefix s le_rfl).neuronWire j))
  rcases hws with ⟨ha, hm, hmw, hmi, _, hq⟩
  simp only [MaxoutICNN.toCircuit, circuitAddGates, circuitMaxGates, circuitMaxWires,
    circuitMinGates, circuitMinFanInProd, addGates, maxGates, maxWires, minGates, minFanInProd,
    Op.addCount, Op.maxCount, Op.maxWireCount, Op.minCount, Op.minFanInFactor,
    add_zero, mul_one] at ha hm hmw hmi hq ⊢
  refine ⟨by omega, by rw [hq, h5], ?_⟩
  rw [ha, hm, hmw, h1, h2, h3]
  have hs_le : s ≤ net.totalAffine := by
    calc s = ∑ _ : Fin s, 1 := by simp
      _ ≤ ∑ i : Fin s, (net.rankPred i + 1) := Finset.sum_le_sum fun i _ => by omega
  have hsum_eq : ∑ i : Fin s, (net.rankPred ⟨i.val, i.isLt⟩ + 1) = net.totalAffine := rfl
  have hadd_le : ∑ i : Fin s, (net.rankPred ⟨i.val, i.isLt⟩ + 1) * i.val ≤
      net.totalAffine * (s - 1) := by
    rw [MaxoutICNN.totalAffine, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (by omega)
  cases s with
  | zero => simp [MaxoutICNN.totalAffine]
  | succ s' =>
    have hmul : net.totalAffine * s' + (s' + 1) ≤ net.totalAffine ^ 2 := by
      have : net.totalAffine * s' + (s' + 1) ≤ net.totalAffine * (s' + 1) := by
        rw [Nat.mul_succ]; exact Nat.add_le_add_left hs_le _
      exact this.trans (by rw [sq]; exact Nat.mul_le_mul_left _ hs_le)
    simp only [Nat.add_sub_cancel] at hadd_le
    rw [hsum_eq]
    omega

end Cslib.Circuits.SignedTropical
