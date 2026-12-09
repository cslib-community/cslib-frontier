/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.ArithmeticNepomnjascii.CRT
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Quantum.Basic
import CslibFrontier.Computability.WordRAM.Compile
import CslibFrontier.Computability.WordRAM.Randomized.Law
import CslibFrontier.Computability.WordRAM.Randomized.Structured
import CslibFrontier.Computability.WordRAM.Structured
import CslibFrontier.Foundations.Data.Nat.Bitwise.Projection
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Tactic.SuppCases
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# van Melkebeek–Watson pair-of-paths simulation (`BQTISP_RAM ⊆ PrTISP_RAM`)

This module formalizes the time-and-space efficient unbounded-error probabilistic simulation of
bounded-error random-access quantum computations with mid-circuit measurements, qubit resets, and
classically controlled gates, following [vanMelkebeekWatson2012].

## Proof overview

1. **Exact pair-of-paths channel identity (`signedExpectMat_pairRunPMF`, `vmwAcceptProb_eq`):**
   Maintaining two classical `q`-bit basis configurations `(x, x')`, a parity sign bit `σ`, and an
   active flag, every well-formed `ChannelOp` updates `(x, x', σ)` via at most two fair coins:
   classical gates act deterministically on both paths, Hadamard gates branch both paths with
   phase `(-1)^(x_t b + x'_t b')`, mid-circuit measurements and resets abort cross-terms with
   `x_t ≠ x'_t` (contributing zero bias), and classically controlled Hadamards draw a balancing
   coin on the `0`-branch so that every branching operation multiplies the tracked signed
   expectation matrix by `1 / 2` uniformly. Combining this trace with an equal-weight `-1 / 2`
   threshold-shift branch yields exact acceptance probability
   `1 / 2 + (acceptProb q ops - 1 / 2) / 2 ^ (branchCount ops + 2)` with zero amplitude rounding
   and zero deferred-measurement ancilla blowup.
2. **Machine-checked word-RAM compiler (private `compileVMW`):**
   At word size `w ≥ logWidth (k + 2) n`, the simulator executes the classical controller at
   effective width `w - 2` (so all controller addresses and qubit indices lie below `2 ^ (w - 2)`)
   and stores the two qubit registers `x` and `x'` in the disjoint high memory blocks starting at
   `2 ^ (w - 1)` and `2 ^ (w - 1) + 2 ^ (w - 2)`, maintaining `diffCount = |{j < q | x_j ≠ x'_j}|`
   in `O(1)` time per operation. Within the random-access word-RAM model (unit-cost indirect
   addressing on `O(log n)`-bit words), this achieves `O(t)` instructions and `O(s)` written words
   on `Basis.standard` (`BQTISP_RAM_subset_PrTISP_RAM`).

## Model scope

Relative to [vanMelkebeekWatson2012] (which simulates general multi-tape quantum
Turing machines with algebraic/approximable transition amplitudes in
`PrTISP(O(t log t), O(s + log t))` bit-space), the formalized word-RAM theorem
`BQTISP_RAM_subset_PrTISP_RAM` has three explicit scope differences:

1. **Measurement-oblivious classical controller:** `BQTISP_RAM`'s classical word-RAM controller is
   deterministic and cannot branch on or store mid-circuit measurement outcomes; feedback is
   restricted to local `condNot` and `condHadamard` operations on the qubit register.
   In particular, Branch 1 replays the controller deterministically to match `branchCount` without
   requiring a separate step/branch counter or constructibility hypotheses.
2. **Restricted real dyadic gate basis:** quantum operations use `{H, NOT, CNOT, Toffoli}` plus
   mid-circuit `measure`, `reset`, `condNot`, and `condHadamard`, whose amplitudes lie in
   `ℤ[1/√2]` with exact dyadic path-sum weights (no amplitude rounding).
3. **Word-RAM word-space vs. Turing-machine bit-space:** space counts distinct written memory words
   plus active qubits (`W.card + q`) at logarithmic word width `w ≥ logWidth k n`, so within the
   word-RAM model the simulation directly achieves `O(t)` instructions and `O(s)` words.

## Main definitions

* `Cslib.Quantum.PairState`, `Cslib.Quantum.pairStepPMF`, `Cslib.Quantum.pairRunPMF`,
  `Cslib.Quantum.pairReadoutPMF`, `Cslib.Quantum.shiftBranchPMF`, `Cslib.Quantum.vmwAcceptPMF`:
  abstract pair-of-paths channel simulator.
* `Cslib.Quantum.signedExpectMat`: signed expectation matrix of a `PairState` distribution.

## Main results

* `Cslib.Quantum.signedExpectMat_bind_pairStepPMF`, `Cslib.Quantum.signedExpectMat_pairRunPMF`:
  exact single-step and multi-step matrix invariants
  `signedExpectMat (pairRunPMF q ops (pairInit q)) = (2 ^ ops.branchCount)⁻¹ • evalDM q ops`.
* `Cslib.Quantum.vmwAcceptProb_eq`, `Cslib.Quantum.half_lt_vmwAcceptProb_iff`: exact acceptance
  bias identity and strict-majority threshold preservation.
* `Cslib.Complexity.BQTISP_RAM_subset_FairPrTISP_RAM`,
  `Cslib.Complexity.BQTISP_RAM_subset_PrTISP_RAM`: tight fair-coin word-RAM inclusions
  `BQTISP_RAM .standard enc t s ⊆ FairPrTISP_RAM .standard enc t s ⊆ PrTISP_RAM .standard enc t s`.

## References

* [D. van Melkebeek, T. Watson, *Time-Space Efficient Simulations of Quantum
  Computations*][vanMelkebeekWatson2012]
* [L. Fortnow, J. Rogers, *Complexity limitations on quantum computation*][FortnowRogers1999]
* [J. Watrous, *On the complexity of simulating space-bounded quantum computations*][Watrous2003]
-/

public section

namespace Cslib.Quantum

open Matrix Finset Cslib.Probability
open scoped ENNReal

/-! ### Section 1: Abstract pair-of-paths channel simulation -/

/-- State of the pair-of-paths bias simulator on `q` qubits: either aborted (`dead`, contributing
zero acceptance bias) or active with two basis configurations `(x, x')` and parity sign `sign`
(`false` for `+1`, `true` for `-1`). -/
inductive PairState (q : ℕ) where
  /-- Aborted branch (will output a fresh fair coin, contributing zero bias). -/
  | dead
  /-- Active pair of computational-basis states with accumulated parity sign. -/
  | alive (x x' : Fin q → Bool) (sign : Bool)
  deriving DecidableEq

/-- `Fintype` instance for `PairState q`. -/
noncomputable instance (q : ℕ) : Fintype (PairState q) :=
  Fintype.ofEquiv (Option ((Fin q → Bool) × (Fin q → Bool) × Bool))
    { toFun
        | none => .dead
        | some (x, x', σ) => .alive x x' σ
      invFun
        | .dead => none
        | .alive x x' σ => some (x, x', σ)
      left_inv := fun o => by rcases o with _ | ⟨x, x', σ⟩ <;> rfl
      right_inv := fun s => by cases s <;> rfl }

/-- Whether a `ChannelOp` performs a Hadamard branch (`hadamard` or `condHadamard`). -/
@[expose] def ChannelOp.isBranching : ChannelOp → Bool
  | .hadamard _ | .condHadamard _ _ => true
  | _ => false

private theorem ChannelOp.branchCount_cons (op : ChannelOp) (ops : List ChannelOp) :
    ChannelOp.branchCount (op :: ops) =
      ChannelOp.branchCount ops + if op.isBranching then 1 else 0 := by
  cases op <;> simp [ChannelOp.branchCount, ChannelOp.isBranching]

/-- Uniform fair coin distribution on `Bool`. -/
@[expose] noncomputable def fairCoin : PMF Bool :=
  PMF.uniformOfFintype Bool

/-- Uniform pair of fair coins on `Bool × Bool`. -/
@[expose] noncomputable def fairCoinPair : PMF (Bool × Bool) :=
  PMF.uniformOfFintype (Bool × Bool)

private theorem fairCoin_apply (b : Bool) : fairCoin b = (2 : ℝ≥0∞)⁻¹ := by
  simp [fairCoin]

private theorem fairCoinPair_apply (p : Bool × Bool) : fairCoinPair p = (4 : ℝ≥0∞)⁻¹ := by
  simp [fairCoinPair]

/-- Single-step pair-of-paths transition kernel for `op : ChannelOp` on `q` qubits. -/
@[expose] noncomputable def pairStepPMF (q : ℕ) (op : ChannelOp) :
    PairState q → PMF (PairState q)
  | .dead => PMF.pure .dead
  | .alive x x' σ =>
    match op with
    | .hadamard t =>
      if ht : t < q then
        fairCoinPair.map fun bb =>
          .alive (Function.update x ⟨t, ht⟩ bb.1) (Function.update x' ⟨t, ht⟩ bb.2)
            (σ ^^ (x ⟨t, ht⟩ && bb.1) ^^ (x' ⟨t, ht⟩ && bb.2))
      else PMF.pure (.alive x x' σ)
    | .not t =>
      if ht : t < q then
        PMF.pure (.alive (Function.update x ⟨t, ht⟩ (!(x ⟨t, ht⟩)))
          (Function.update x' ⟨t, ht⟩ (!(x' ⟨t, ht⟩))) σ)
      else PMF.pure (.alive x x' σ)
    | .cnot c t =>
      if h : c < q ∧ t < q then
        PMF.pure (.alive (Function.update x ⟨t, h.2⟩ (x ⟨t, h.2⟩ ^^ x ⟨c, h.1⟩))
          (Function.update x' ⟨t, h.2⟩ (x' ⟨t, h.2⟩ ^^ x' ⟨c, h.1⟩)) σ)
      else PMF.pure (.alive x x' σ)
    | .toffoli c₁ c₂ t =>
      if h : c₁ < q ∧ c₂ < q ∧ t < q then
        let ⟨hc₁, hc₂, ht⟩ := h
        PMF.pure (.alive
          (Function.update x ⟨t, ht⟩ (x ⟨t, ht⟩ ^^ (x ⟨c₁, hc₁⟩ && x ⟨c₂, hc₂⟩)))
          (Function.update x' ⟨t, ht⟩ (x' ⟨t, ht⟩ ^^ (x' ⟨c₁, hc₁⟩ && x' ⟨c₂, hc₂⟩))) σ)
      else PMF.pure (.alive x x' σ)
    | .measure t =>
      if ht : t < q then
        if x ⟨t, ht⟩ = x' ⟨t, ht⟩ then PMF.pure (.alive x x' σ) else PMF.pure .dead
      else PMF.pure (.alive x x' σ)
    | .reset t =>
      if ht : t < q then
        if x ⟨t, ht⟩ = x' ⟨t, ht⟩ then
          PMF.pure (.alive (Function.update x ⟨t, ht⟩ false)
            (Function.update x' ⟨t, ht⟩ false) σ)
        else PMF.pure .dead
      else PMF.pure (.alive x x' σ)
    | .condNot c t =>
      if h : c < q ∧ t < q then
        if x ⟨c, h.1⟩ = x' ⟨c, h.1⟩ then
          if x ⟨c, h.1⟩ then
            PMF.pure (.alive (Function.update x ⟨t, h.2⟩ (!(x ⟨t, h.2⟩)))
              (Function.update x' ⟨t, h.2⟩ (!(x' ⟨t, h.2⟩))) σ)
          else PMF.pure (.alive x x' σ)
        else PMF.pure .dead
      else PMF.pure (.alive x x' σ)
    | .condHadamard c t =>
      if h : c < q ∧ t < q then
        if x ⟨c, h.1⟩ = x' ⟨c, h.1⟩ then
          if x ⟨c, h.1⟩ then
            fairCoinPair.map fun bb =>
              .alive (Function.update x ⟨t, h.2⟩ bb.1) (Function.update x' ⟨t, h.2⟩ bb.2)
                (σ ^^ (x ⟨t, h.2⟩ && bb.1) ^^ (x' ⟨t, h.2⟩ && bb.2))
          else
            fairCoin.map fun b => if b then .dead else .alive x x' σ
        else PMF.pure .dead
      else PMF.pure (.alive x x' σ)

/-- Initial point-mass pair state `(|0^q⟩, |0^q⟩, +1)`. -/
@[expose] noncomputable def pairInit (q : ℕ) : PMF (PairState q) :=
  PMF.pure (.alive (inputState q []) (inputState q []) false)

/-- Run a sequence of `ChannelOp`s through the pair-of-paths kernel. -/
@[expose] noncomputable def pairRunPMF (q : ℕ) (ops : List ChannelOp)
    (μ : PMF (PairState q)) : PMF (PairState q) :=
  ops.foldl (fun ν op => ν.bind (pairStepPMF q op)) μ

@[simp] theorem pairRunPMF_nil (q : ℕ) (μ : PMF (PairState q)) :
    pairRunPMF q [] μ = μ := rfl

@[simp] theorem pairRunPMF_cons (q : ℕ) (op : ChannelOp) (ops : List ChannelOp)
    (μ : PMF (PairState q)) :
    pairRunPMF q (op :: ops) μ = pairRunPMF q ops (μ.bind (pairStepPMF q op)) := rfl

/-- Signed expectation matrix of a `PairState q` distribution: entry `(y, y')` is
`Pr[alive y y' false] - Pr[alive y y' true]`. -/
@[expose] noncomputable def signedExpectMat {q : ℕ} (μ : PMF (PairState q)) :
    Matrix (Fin q → Bool) (Fin q → Bool) ℂ :=
  Matrix.of fun y y' =>
    ((μ (.alive y y' false)).toReal : ℂ) - ((μ (.alive y y' true)).toReal : ℂ)

private theorem signedExpectMat_pairInit (q : ℕ) :
    signedExpectMat (pairInit q) = pureState (ket (inputState q [])) := by
  ext y y'
  simp only [signedExpectMat, of_apply, pairInit, PMF.pure_apply, pureState_apply, ket_apply]
  by_cases hy : y = inputState q [] <;> by_cases hy' : y' = inputState q [] <;>
    simp [hy, hy']

private theorem sum_pairState {q : ℕ} (f : PairState q → ℝ) :
    ∑ st : PairState q, f st =
      f .dead + ∑ x : Fin q → Bool, ∑ x' : Fin q → Bool,
        (f (.alive x x' false) + f (.alive x x' true)) := by
  let e : Option ((Fin q → Bool) × (Fin q → Bool) × Bool) ≃ PairState q :=
    { toFun
        | none => .dead
        | some (x, x', σ) => .alive x x' σ
      invFun
        | .dead => none
        | .alive x x' σ => some (x, x', σ)
      left_inv := fun o => by rcases o with _ | ⟨x, x', σ⟩ <;> rfl
      right_inv := fun s => by cases s <;> rfl }
  rw [← Equiv.sum_comp e]
  simp only [Fintype.sum_option, e, Equiv.coe_fn_mk, Fintype.sum_prod_type, Fintype.sum_bool]
  congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => by ring

private theorem projBitMat_mul_mul_projBitMat {q t : ℕ} (ht : t < q) (b : Bool)
    (M : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) (y y' : Fin q → Bool) :
    (projBitMat q t b * M * (projBitMat q t b)ᴴ) y y' =
      if y ⟨t, ht⟩ = b ∧ y' ⟨t, ht⟩ = b then M y y' else 0 := by
  rw [projBitMat_conjTranspose]
  simp only [projBitMat, diagonal_mul, mul_diagonal, ht, ↓reduceDIte]
  by_cases hy : y ⟨t, ht⟩ = b <;> by_cases hy' : y' ⟨t, ht⟩ = b <;> simp [hy, hy']

private theorem sum_update_pair {q : ℕ} (idx : Fin q) (y : Fin q → Bool)
    (g : (Fin q → Bool) → ℂ) (hzero : ∀ x, ¬(∀ j, j ≠ idx → y j = x j) → g x = 0) :
    ∑ x : Fin q → Bool, g x = ∑ a : Bool, g (Function.update y idx a) := by
  let S : Finset (Fin q → Bool) := {Function.update y idx false, Function.update y idx true}
  have hmem_iff (x : Fin q → Bool) : x ∈ S ↔ ∀ j, j ≠ idx → y j = x j := by
    constructor
    · intro hx j hj
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [Function.update_of_ne hj]
    · intro hx
      have hxeq : x = Function.update y idx (x idx) := by
        funext j; by_cases hj : j = idx
        · subst hj; simp
        · simp [Function.update_of_ne hj, hx j hj]
      cases hxi : x idx
      · rw [hxeq, hxi]; exact Finset.mem_insert_self _ _
      · rw [hxeq, hxi]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hsub : ∑ x : Fin q → Bool, g x = ∑ x ∈ S, g x := by
    symm
    refine Finset.sum_subset (Finset.subset_univ S) fun x _ hnot => ?_
    exact hzero x (mt (hmem_iff x).mpr hnot)
  have hne : Function.update y idx false ≠ Function.update y idx true := fun h => by
    have := congrFun h idx; simp at this
  rw [hsub, Finset.sum_pair hne, Fintype.sum_bool, add_comm]

private theorem signedExpectMat_bind_apply {q : ℕ} (μ : PMF (PairState q))
    (K : PairState q → PMF (PairState q)) (hdead : K .dead = PMF.pure .dead)
    (y y' : Fin q → Bool) :
    signedExpectMat (μ.bind K) y y' =
      ∑ x : Fin q → Bool, ∑ x' : Fin q → Bool,
        (((μ (.alive x x' false)).toReal *
            ((K (.alive x x' false) (.alive y y' false)).toReal -
             (K (.alive x x' false) (.alive y y' true)).toReal) +
          (μ (.alive x x' true)).toReal *
            ((K (.alive x x' true) (.alive y y' false)).toReal -
             (K (.alive x x' true) (.alive y y' true)).toReal) : ℝ) : ℂ) := by
  simp only [signedExpectMat, of_apply]
  rw [Cslib.Probability.PMF.bind_apply_toReal, Cslib.Probability.PMF.bind_apply_toReal,
    sum_pairState, sum_pairState]
  simp only [hdead, PMF.pure_apply, reduceCtorEq, ↓reduceIte, ENNReal.toReal_zero, mul_zero,
    zero_add]
  norm_cast
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x' _ => by ring

private theorem gateMat_of_involution {q : ℕ} {g : GateCode}
    {f : (Fin q → Bool) → (Fin q → Bool)}
    (hf : ∀ x, (Circuit.run (Circuit.ofCodes q [g]) x) = ket (f x))
    (hfinv : ∀ x, f (f x) = x) (M : Matrix (Fin q → Bool) (Fin q → Bool) ℂ)
    (y y' : Fin q → Bool) :
    ((Circuit.matrix (Circuit.ofCodes q [g])).val * M *
      (Circuit.matrix (Circuit.ofCodes q [g])).valᴴ) y y' = M (f y) (f y') := by
  have hcol (a b : Fin q → Bool) :
      (Circuit.matrix (Circuit.ofCodes q [g])).val a b = if a = f b then 1 else 0 := by
    have h1 := congrArg (fun v : Qubits q => v.ofLp a) (hf b)
    simpa only [Circuit.run, Circuit.eval, unitaryEquiv_apply, Matrix.mulVec, dotProduct,
      ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using
      h1
  simp only [Matrix.mul_apply, conjTranspose_apply, hcol]
  have h1 : ∀ a : Fin q → Bool,
      (∑ x : Fin q → Bool, (if y = f x then (1 : ℂ) else 0) * M x a) = M (f y) a := by
    intro a
    rw [Finset.sum_eq_single (f y)]
    · simp [hfinv]
    · intro x _ hne
      have : y ≠ f x := fun h => hne (by rw [h, hfinv])
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [h1]
  rw [Finset.sum_eq_single (f y')]
  · simp [hfinv]
  · intro a _ hne
    have : y' ≠ f a := fun h => hne (by rw [h, hfinv])
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem signedExpectMat_bind_perm {q : ℕ} (μ : PMF (PairState q))
    {f : (Fin q → Bool) → (Fin q → Bool)} (hfinv : ∀ x, f (f x) = x)
    (K : PairState q → PMF (PairState q)) (hdead : K .dead = PMF.pure .dead)
    (halive : ∀ x x' σ, K (.alive x x' σ) = PMF.pure (.alive (f x) (f x') σ))
    (y y' : Fin q → Bool) :
    signedExpectMat (μ.bind K) y y' = signedExpectMat μ (f y) (f y') := by
  rw [signedExpectMat_bind_apply μ K hdead y y']
  rw [Finset.sum_eq_single (f y)]
  · rw [Finset.sum_eq_single (f y')]
    · simp only [halive, hfinv, PMF.pure_apply, PairState.alive.injEq, true_and, ↓reduceIte,
        Bool.false_eq_true, Bool.true_eq_false, ENNReal.toReal_one, ENNReal.toReal_zero,
        sub_zero, zero_sub, mul_one, mul_neg, signedExpectMat, of_apply]
      push_cast; ring
    · intro x' _ hne
      have hfx : y' ≠ f x' := fun h => hne (by rw [h, hfinv])
      simp [halive, PMF.pure_apply, hfx]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro x _ hne
    have hfx : y ≠ f x := fun h => hne (by rw [h, hfinv])
    refine Finset.sum_eq_zero fun x' _ => ?_
    simp [halive, PMF.pure_apply, hfx]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem gateMat_hadamard_apply {q t : ℕ} (ht : t < q) (y x : Fin q → Bool) :
    (Circuit.matrix (Circuit.ofCodes q [(true, t, [])])).val y x =
      if ∀ j, j ≠ ⟨t, ht⟩ → y j = x j then
        (if x ⟨t, ht⟩ && y ⟨t, ht⟩ then -1 else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
      else 0 := by
  have hpg : GateCode.toPlacedGate? q (true, t, []) =
      some ⟨1, Gate.hadamard, ⟨![⟨t, ht⟩], fun i j _ => Subsingleton.elim i j⟩⟩ := by
    simp [GateCode.toPlacedGate?, ht]
  have hrun : Circuit.run (Circuit.ofCodes q [(true, t, [])]) x =
      ∑ c : Bool, ((if x ⟨t, ht⟩ && c then (-1 : ℂ) else 1) *
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) • ket (Function.update x ⟨t, ht⟩ c) := by
    simpa only [Circuit.run, Circuit.ofCodes, List.filterMap_cons, List.filterMap_nil, hpg,
      Circuit.eval_cons, Circuit.eval_nil] using
      GateCode.eval_toPlacedGate_hadamard_ket hpg ht x
  have heq := congrArg (fun v : Qubits q => v.ofLp y) hrun
  have hlhs : (Circuit.run (Circuit.ofCodes q [(true, t, [])]) x).ofLp y =
      (Circuit.matrix (Circuit.ofCodes q [(true, t, [])])).val y x := by
    simp only [Circuit.run, Circuit.eval, unitaryEquiv_apply, Matrix.mulVec, dotProduct,
      ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hlhs] at heq
  rw [heq]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    ket_apply]
  by_cases hall : ∀ j, j ≠ ⟨t, ht⟩ → y j = x j
  · rw [ite_eq_left hall]
    rw [Finset.sum_eq_single (y ⟨t, ht⟩)]
    · have hy : Function.update x ⟨t, ht⟩ (y ⟨t, ht⟩) = y := by
        funext j; by_cases hj : j = ⟨t, ht⟩
        · subst hj; simp
        · simp [Function.update_of_ne hj, hall j hj]
      rw [hy]
      simp
    · intro c _ hne
      have hy : y ≠ Function.update x ⟨t, ht⟩ c := fun h => by
        have := congrFun h ⟨t, ht⟩; simp at this; exact hne this.symm
      simp [hy]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [ite_eq_right hall]
    refine Finset.sum_eq_zero fun c _ => ?_
    have hy : y ≠ Function.update x ⟨t, ht⟩ c := fun h => hall fun j hj => by
      have := congrFun h j; simpa [Function.update_of_ne hj] using this
    simp [hy]

private theorem hadamard_conj_apply {q t : ℕ} (ht : t < q)
    (M : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) (y y' : Fin q → Bool) :
    ((Circuit.matrix (Circuit.ofCodes q [(true, t, [])])).val * M *
      (Circuit.matrix (Circuit.ofCodes q [(true, t, [])])).valᴴ) y y' =
      (1 / 2 : ℂ) * ∑ a : Bool, ∑ a' : Bool,
        (if (a && y ⟨t, ht⟩) ^^ (a' && y' ⟨t, ht⟩) then (-1 : ℂ) else 1) *
          M (Function.update y ⟨t, ht⟩ a) (Function.update y' ⟨t, ht⟩ a') := by
  have hsqrt : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hinner (x' : Fin q → Bool) :
      (∑ x : Fin q → Bool,
          (Circuit.matrix (Circuit.ofCodes q [(true, t, [])])).val y x * M x x') =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ∑ a : Bool,
          (if a && y ⟨t, ht⟩ then (-1 : ℂ) else 1) * M (Function.update y ⟨t, ht⟩ a) x' := by
    rw [sum_update_pair ⟨t, ht⟩ y _ fun x hx => by rw [gateMat_hadamard_apply ht,
      ite_eq_right hx, zero_mul], Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have ha : ∀ j, j ≠ ⟨t, ht⟩ → y j = Function.update y ⟨t, ht⟩ a j := fun j hj => by
      simp [Function.update_of_ne hj]
    rw [gateMat_hadamard_apply ht, ite_eq_left ha, Function.update_self]
    ring
  simp only [Matrix.mul_apply, conjTranspose_apply]
  simp_rw [hinner]
  rw [sum_update_pair ⟨t, ht⟩ y' _ fun x' hx' => by
    rw [gateMat_hadamard_apply ht, ite_eq_right hx', star_zero, mul_zero]]
  have hstep :
      (∑ a' : Bool,
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ∑ a : Bool,
          (if a && y ⟨t, ht⟩ then (-1 : ℂ) else 1) *
            M (Function.update y ⟨t, ht⟩ a) (Function.update y' ⟨t, ht⟩ a')) *
        star ((Circuit.matrix (Circuit.ofCodes q [(true, t, [])])).val y'
          (Function.update y' ⟨t, ht⟩ a'))) =
      (1 / 2 : ℂ) * ∑ a' : Bool, ∑ a : Bool,
        (if (a && y ⟨t, ht⟩) ^^ (a' && y' ⟨t, ht⟩) then (-1 : ℂ) else 1) *
          M (Function.update y ⟨t, ht⟩ a) (Function.update y' ⟨t, ht⟩ a') := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a' _ => ?_
    have ha' : ∀ j, j ≠ ⟨t, ht⟩ → y' j = Function.update y' ⟨t, ht⟩ a' j := fun j hj => by
      simp [Function.update_of_ne hj]
    rw [gateMat_hadamard_apply ht, ite_eq_left ha', Function.update_self, star_mul',
      Complex.star_def, Complex.conj_ofReal, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    set v := M (Function.update y ⟨t, ht⟩ a) (Function.update y' ⟨t, ht⟩ a')
    cases a <;> cases a' <;> cases y ⟨t, ht⟩ <;> cases y' ⟨t, ht⟩ <;>
      simp only [Bool.and_false, Bool.and_true, Bool.xor_false,
        Bool.xor_true, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, map_one, map_neg, one_mul, neg_mul] <;>
      first | linear_combination v * hsqrt | linear_combination -v * hsqrt
  rw [hstep, Finset.sum_comm]

private theorem pairStepPMF_hadamard_apply {q t : ℕ} (ht : t < q)
    (x x' y y' : Fin q → Bool) (σ τ : Bool) :
    ((fairCoinPair.map fun bb =>
      PairState.alive (Function.update x ⟨t, ht⟩ bb.1) (Function.update x' ⟨t, ht⟩ bb.2)
        (σ ^^ (x ⟨t, ht⟩ && bb.1) ^^ (x' ⟨t, ht⟩ && bb.2))) (.alive y y' τ)).toReal =
      if (∀ j, j ≠ ⟨t, ht⟩ → y j = x j) ∧ (∀ j, j ≠ ⟨t, ht⟩ → y' j = x' j) ∧
         ((σ ^^ (x ⟨t, ht⟩ && y ⟨t, ht⟩) ^^ (x' ⟨t, ht⟩ && y' ⟨t, ht⟩)) = τ)
      then (1 / 4 : ℝ) else 0 := by
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum fun bb _ => by
    split_ifs <;> simp [fairCoinPair_apply]]
  by_cases hcond : (∀ j, j ≠ ⟨t, ht⟩ → y j = x j) ∧ (∀ j, j ≠ ⟨t, ht⟩ → y' j = x' j) ∧
      ((σ ^^ (x ⟨t, ht⟩ && y ⟨t, ht⟩) ^^ (x' ⟨t, ht⟩ && y' ⟨t, ht⟩)) = τ)
  · rw [ite_eq_left hcond]
    rw [Finset.sum_eq_single (y ⟨t, ht⟩, y' ⟨t, ht⟩)]
    · have hupd : ∀ u v : Fin q → Bool, (∀ j, j ≠ ⟨t, ht⟩ → v j = u j) →
          Function.update u ⟨t, ht⟩ (v ⟨t, ht⟩) = v := fun u v hv => by
        funext j
        by_cases hj : j = ⟨t, ht⟩
        · subst hj
          simp
        · simp [Function.update_of_ne hj, hv j hj]
      have heq : PairState.alive y y' τ =
          PairState.alive (Function.update x ⟨t, ht⟩ (y ⟨t, ht⟩))
            (Function.update x' ⟨t, ht⟩ (y' ⟨t, ht⟩))
            (σ ^^ (x ⟨t, ht⟩ && y ⟨t, ht⟩) ^^ (x' ⟨t, ht⟩ && y' ⟨t, ht⟩)) := by
        rw [hupd x y hcond.1, hupd x' y' hcond.2.1, hcond.2.2]
      rw [ite_eq_left heq, fairCoinPair_apply]
      norm_num
    · intro bb _ hne
      rw [ite_eq_right]
      · simp
      · intro heq
        simp only [PairState.alive.injEq] at heq
        have h1 := congrFun heq.1 ⟨t, ht⟩
        have h2 := congrFun heq.2.1 ⟨t, ht⟩
        simp only [Function.update_self] at h1 h2
        exact hne (Prod.ext h1.symm h2.symm)
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [ite_eq_right hcond]
    refine Finset.sum_eq_zero fun bb _ => ?_
    rw [ite_eq_right]
    · simp
    · intro heq
      simp only [PairState.alive.injEq] at heq
      have h1 : ∀ j, j ≠ ⟨t, ht⟩ → y j = x j := fun j hj => by
        simpa [Function.update_of_ne hj] using congrFun heq.1 j
      have h2 : ∀ j, j ≠ ⟨t, ht⟩ → y' j = x' j := fun j hj => by
        simpa [Function.update_of_ne hj] using congrFun heq.2.1 j
      have hb1 : y ⟨t, ht⟩ = bb.1 := by simpa using congrFun heq.1 ⟨t, ht⟩
      have hb2 : y' ⟨t, ht⟩ = bb.2 := by simpa using congrFun heq.2.1 ⟨t, ht⟩
      exact hcond ⟨h1, h2, by rw [hb1, hb2]; exact heq.2.2.symm⟩

private theorem signedExpectMat_hadamard_core {q t : ℕ} (ht : t < q) (μ : PMF (PairState q))
    (y y' : Fin q → Bool) :
    (∑ x : Fin q → Bool, ∑ x' : Fin q → Bool,
      (((μ (.alive x x' false)).toReal *
          ((pairStepPMF q (.hadamard t) (.alive x x' false) (.alive y y' false)).toReal -
           (pairStepPMF q (.hadamard t) (.alive x x' false) (.alive y y' true)).toReal) +
        (μ (.alive x x' true)).toReal *
          ((pairStepPMF q (.hadamard t) (.alive x x' true) (.alive y y' false)).toReal -
           (pairStepPMF q (.hadamard t) (.alive x x' true) (.alive y y' true)).toReal) : ℝ) : ℂ)) =
      (1 / 2 : ℂ) * (ChannelOp.applyDM q (.hadamard t) (signedExpectMat μ)) y y' := by
  have hterm (x x' : Fin q → Bool) :
      ((μ (.alive x x' false)).toReal *
          ((pairStepPMF q (.hadamard t) (.alive x x' false) (.alive y y' false)).toReal -
           (pairStepPMF q (.hadamard t) (.alive x x' false) (.alive y y' true)).toReal) +
        (μ (.alive x x' true)).toReal *
          ((pairStepPMF q (.hadamard t) (.alive x x' true) (.alive y y' false)).toReal -
           (pairStepPMF q (.hadamard t) (.alive x x' true) (.alive y y' true)).toReal) : ℝ) =
      if (∀ j, j ≠ ⟨t, ht⟩ → y j = x j) ∧ (∀ j, j ≠ ⟨t, ht⟩ → y' j = x' j) then
        (1 / 4 : ℝ) * (if (x ⟨t, ht⟩ && y ⟨t, ht⟩) ^^ (x' ⟨t, ht⟩ && y' ⟨t, ht⟩) then -1 else 1) *
          ((μ (.alive x x' false)).toReal - (μ (.alive x x' true)).toReal)
      else 0 := by
    simp only [pairStepPMF, ht, ↓reduceDIte, pairStepPMF_hadamard_apply ht]
    by_cases hxy : (∀ j, j ≠ ⟨t, ht⟩ → y j = x j) ∧ (∀ j, j ≠ ⟨t, ht⟩ → y' j = x' j)
    · rw [ite_eq_left hxy]
      have ha (σ τ : Bool) :
          ((∀ j, j ≠ ⟨t, ht⟩ → y j = x j) ∧ (∀ j, j ≠ ⟨t, ht⟩ → y' j = x' j) ∧
            ((σ ^^ (x ⟨t, ht⟩ && y ⟨t, ht⟩) ^^ (x' ⟨t, ht⟩ && y' ⟨t, ht⟩)) = τ)) ↔
          ((σ ^^ (x ⟨t, ht⟩ && y ⟨t, ht⟩) ^^ (x' ⟨t, ht⟩ && y' ⟨t, ht⟩)) = τ) := by
        exact ⟨fun h => h.2.2, fun h => ⟨hxy.1, hxy.2, h⟩⟩
      simp_rw [ha]
      cases (x ⟨t, ht⟩ && y ⟨t, ht⟩) <;> cases (x' ⟨t, ht⟩ && y' ⟨t, ht⟩) <;> simp <;> ring
    · rw [ite_eq_right hxy]
      have h1 : ¬((∀ j, j ≠ ⟨t, ht⟩ → y j = x j) ∧ (∀ j, j ≠ ⟨t, ht⟩ → y' j = x' j) ∧
          ((false ^^ (x ⟨t, ht⟩ && y ⟨t, ht⟩) ^^ (x' ⟨t, ht⟩ && y' ⟨t, ht⟩)) = false)) :=
        fun h => hxy ⟨h.1, h.2.1⟩
      have h2 : ¬((∀ j, j ≠ ⟨t, ht⟩ → y j = x j) ∧ (∀ j, j ≠ ⟨t, ht⟩ → y' j = x' j) ∧
          ((false ^^ (x ⟨t, ht⟩ && y ⟨t, ht⟩) ^^ (x' ⟨t, ht⟩ && y' ⟨t, ht⟩)) = true)) :=
        fun h => hxy ⟨h.1, h.2.1⟩
      have h3 : ¬((∀ j, j ≠ ⟨t, ht⟩ → y j = x j) ∧ (∀ j, j ≠ ⟨t, ht⟩ → y' j = x' j) ∧
          ((true ^^ (x ⟨t, ht⟩ && y ⟨t, ht⟩) ^^ (x' ⟨t, ht⟩ && y' ⟨t, ht⟩)) = false)) :=
        fun h => hxy ⟨h.1, h.2.1⟩
      have h4 : ¬((∀ j, j ≠ ⟨t, ht⟩ → y j = x j) ∧ (∀ j, j ≠ ⟨t, ht⟩ → y' j = x' j) ∧
          ((true ^^ (x ⟨t, ht⟩ && y ⟨t, ht⟩) ^^ (x' ⟨t, ht⟩ && y' ⟨t, ht⟩)) = true)) :=
        fun h => hxy ⟨h.1, h.2.1⟩
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4]
      ring
  simp_rw [hterm]
  rw [ChannelOp.applyDM, ChannelOp.toRealChannelStep, RealChannelStep.applyDM,
    hadamard_conj_apply ht]
  have hcast :
      (∑ x : Fin q → Bool, ∑ x' : Fin q → Bool,
        ((if (∀ j, j ≠ ⟨t, ht⟩ → y j = x j) ∧ (∀ j, j ≠ ⟨t, ht⟩ → y' j = x' j) then
            (1 / 4 : ℝ) *
              (if (x ⟨t, ht⟩ && y ⟨t, ht⟩) ^^ (x' ⟨t, ht⟩ && y' ⟨t, ht⟩) then -1 else 1) *
              ((μ (.alive x x' false)).toReal - (μ (.alive x x' true)).toReal)
          else 0 : ℝ) : ℂ)) =
      ∑ x : Fin q → Bool, ∑ x' : Fin q → Bool,
        if (∀ j, j ≠ ⟨t, ht⟩ → y j = x j) ∧ (∀ j, j ≠ ⟨t, ht⟩ → y' j = x' j) then
          (1 / 4 : ℂ) *
            (if (x ⟨t, ht⟩ && y ⟨t, ht⟩) ^^ (x' ⟨t, ht⟩ && y' ⟨t, ht⟩) then (-1 : ℂ) else 1) *
            signedExpectMat μ x x'
        else 0 := by
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
    by_cases h1 : (∀ j, j ≠ ⟨t, ht⟩ → y j = x j) ∧ (∀ j, j ≠ ⟨t, ht⟩ → y' j = x' j)
    · rw [ite_eq_left h1, ite_eq_left h1]
      simp only [signedExpectMat, of_apply]
      cases (x ⟨t, ht⟩ && y ⟨t, ht⟩) ^^ (x' ⟨t, ht⟩ && y' ⟨t, ht⟩) <;>
        simp only [Bool.false_eq_true, ↓reduceIte] <;> push_cast <;> ring
    · rw [ite_eq_right h1, ite_eq_right h1, Complex.ofReal_zero]
  rw [hcast]
  rw [sum_update_pair ⟨t, ht⟩ y _ fun x hx => Finset.sum_eq_zero fun x' _ =>
    ite_eq_right fun h => hx h.1]
  have hinner_col (a : Bool) :
      (∑ x' : Fin q → Bool,
        if (∀ j, j ≠ ⟨t, ht⟩ → y j = Function.update y ⟨t, ht⟩ a j) ∧
           (∀ j, j ≠ ⟨t, ht⟩ → y' j = x' j) then
          (1 / 4 : ℂ) *
            (if (Function.update y ⟨t, ht⟩ a ⟨t, ht⟩ && y ⟨t, ht⟩) ^^
                (x' ⟨t, ht⟩ && y' ⟨t, ht⟩) then (-1 : ℂ) else 1) *
            signedExpectMat μ (Function.update y ⟨t, ht⟩ a) x'
        else 0) =
      ∑ a' : Bool,
        (1 / 4 : ℂ) * (if (a && y ⟨t, ht⟩) ^^ (a' && y' ⟨t, ht⟩) then (-1 : ℂ) else 1) *
          signedExpectMat μ (Function.update y ⟨t, ht⟩ a) (Function.update y' ⟨t, ht⟩ a') := by
    rw [sum_update_pair ⟨t, ht⟩ y' _ fun x' hx' => ite_eq_right fun h => hx' h.2]
    refine Finset.sum_congr rfl fun a' _ => ?_
    have ha : ∀ j, j ≠ ⟨t, ht⟩ → y j = Function.update y ⟨t, ht⟩ a j := fun j hj => by
      simp [Function.update_of_ne hj]
    have ha' : ∀ j, j ≠ ⟨t, ht⟩ → y' j = Function.update y' ⟨t, ht⟩ a' j := fun j hj => by
      simp [Function.update_of_ne hj]
    rw [ite_eq_left ⟨ha, ha'⟩, Function.update_self, Function.update_self]
  simp_rw [hinner_col]
  rw [← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a' _ => by ring

private theorem flipBit_involutive {q : ℕ} (i : Fin q) (x : Fin q → Bool) :
    Function.update (Function.update x i (!(x i))) i
      (!((Function.update x i (!(x i))) i)) = x := by
  funext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [Function.update_of_ne hj]

private theorem reset_indicator_iff {q : ℕ} {i : Fin q} {z x : Fin q → Bool}
    (hz : z i = false) :
    (z = Function.update x i false ∧ x i = true) ↔ x = Function.update z i true := by
  constructor
  · rintro ⟨h1, h2⟩
    funext j
    by_cases hj : j = i
    · subst hj; simp [h2]
    · have := congrFun h1 j; simpa [Function.update_of_ne hj] using this.symm
  · rintro rfl
    refine ⟨?_, by simp⟩
    funext j
    by_cases hj : j = i
    · subst hj; simp [hz]
    · simp [Function.update_of_ne hj]

private theorem projBitMat_mul_conj_apply {q c : ℕ} (hc : c < q) (b : Bool)
    (U ρ : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) (y y' : Fin q → Bool) :
    (projBitMat q c b * U * ρ * (projBitMat q c b * U)ᴴ) y y' =
      if y ⟨c, hc⟩ = b ∧ y' ⟨c, hc⟩ = b then (U * ρ * Uᴴ) y y' else 0 := by
  have hassoc :
      projBitMat q c b * U * ρ * (projBitMat q c b * U)ᴴ =
        projBitMat q c b * (U * ρ * Uᴴ) * (projBitMat q c b)ᴴ := by
    rw [conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [hassoc, projBitMat_mul_mul_projBitMat hc]

private theorem signedExpectMat_bind_ctrlNot {q t : ℕ} (ht : t < q) (cs : List ℕ)
    (hwf : GateCode.WellFormed q (false, t, cs)) (μ : PMF (PairState q))
    (K : PairState q → PMF (PairState q)) (hdead : K .dead = PMF.pure .dead)
    (f : (Fin q → Bool) → (Fin q → Bool))
    (hf : ∀ x, f x = Function.update x ⟨t, ht⟩
      (x ⟨t, ht⟩ ^^ cs.all fun c => (List.ofFn x).getD c false))
    (hfinv : ∀ x, f (f x) = x)
    (halive : ∀ x x' σ, K (.alive x x' σ) = PMF.pure (.alive (f x) (f x') σ))
    (y y' : Fin q → Bool) :
    signedExpectMat (μ.bind K) y y' =
      ((Circuit.matrix (Circuit.ofCodes q [(false, t, cs)])).val * signedExpectMat μ *
        (Circuit.matrix (Circuit.ofCodes q [(false, t, cs)])).valᴴ) y y' := by
  have hrun : ∀ x, Circuit.run (Circuit.ofCodes q [(false, t, cs)]) x = ket (f x) := fun x => by
    obtain ⟨pg, hpg⟩ := Option.isSome_iff_exists.mp (GateCode.isSome_toPlacedGate?_iff.mpr hwf)
    simpa only [Circuit.run, Circuit.ofCodes, List.filterMap_cons, List.filterMap_nil, hpg,
      Circuit.eval_cons, Circuit.eval_nil, hf] using GateCode.eval_toPlacedGate_ket hpg ht x
  rw [gateMat_of_involution hrun hfinv]
  exact signedExpectMat_bind_perm μ hfinv K hdead halive y y'

private theorem signedExpectMat_bind_controlled {q : ℕ} (i : Fin q) (μ : PMF (PairState q))
    (K K₀ K₁ : PairState q → PMF (PairState q))
    (hdead : K .dead = PMF.pure .dead) (hdead0 : K₀ .dead = PMF.pure .dead)
    (hdead1 : K₁ .dead = PMF.pure .dead)
    (hsplit : ∀ x x' σ, K (.alive x x' σ) =
      if x i = x' i then if x i = true then K₁ (.alive x x' σ) else K₀ (.alive x x' σ)
      else PMF.pure .dead)
    (hpres0 : ∀ x x' y y' σ τ, (y i ≠ x i ∨ y' i ≠ x' i) →
      K₀ (.alive x x' σ) (.alive y y' τ) = 0)
    (hpres1 : ∀ x x' y y' σ τ, (y i ≠ x i ∨ y' i ≠ x' i) →
      K₁ (.alive x x' σ) (.alive y y' τ) = 0)
    (y y' : Fin q → Bool) :
    signedExpectMat (μ.bind K) y y' =
      (if y i = false ∧ y' i = false then signedExpectMat (μ.bind K₀) y y' else 0) +
      (if y i = true ∧ y' i = true then signedExpectMat (μ.bind K₁) y y' else 0) := by
  rw [signedExpectMat_bind_apply μ K hdead y y']
  have hmatch (b : Bool) (Kb : PairState q → PMF (PairState q))
      (hdb : Kb .dead = PMF.pure .dead)
      (hpb : ∀ x x' y y' σ τ, (y i ≠ x i ∨ y' i ≠ x' i) →
        Kb (.alive x x' σ) (.alive y y' τ) = 0)
      (hy : y i = b) (hy' : y' i = b)
      (heq : ∀ x x' σ, x i = b → x' i = b → K (.alive x x' σ) = Kb (.alive x x' σ)) :
      (∑ x, ∑ x', (((μ (.alive x x' false)).toReal *
          ((K (.alive x x' false) (.alive y y' false)).toReal -
           (K (.alive x x' false) (.alive y y' true)).toReal) +
        (μ (.alive x x' true)).toReal *
          ((K (.alive x x' true) (.alive y y' false)).toReal -
           (K (.alive x x' true) (.alive y y' true)).toReal) : ℝ) : ℂ)) =
      signedExpectMat (μ.bind Kb) y y' := by
    rw [signedExpectMat_bind_apply μ Kb hdb y y']
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
    by_cases hx : x i = b ∧ x' i = b
    · rw [heq x x' false hx.1 hx.2, heq x x' true hx.1 hx.2]
    · have hne : y i ≠ x i ∨ y' i ≠ x' i := by
        rw [hy, hy']
        exact not_and_or.mp fun ⟨h1, h2⟩ => hx ⟨h1.symm, h2.symm⟩
      have hKzero : ∀ σ τ, K (.alive x x' σ) (.alive y y' τ) = 0 := fun σ τ => by
        rw [hsplit]
        split_ifs with h1 h2
        · exact hpres1 x x' y y' σ τ hne
        · exact hpres0 x x' y y' σ τ hne
        · simp [PMF.pure_apply]
      simp [hKzero, hpb x x' y y' _ _ hne]
  cases hy : y i <;> cases hy' : y' i
  · simp only [↓reduceIte, Bool.false_eq_true, and_self, add_zero]
    exact hmatch false K₀ hdead0 hpres0 hy hy' fun x x' σ h1 h2 => by
      simp [hsplit, h1, h2]
  · simp only [Bool.false_eq_true, false_and, ↓reduceIte, add_zero]
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun x' _ => ?_
    have hKzero : ∀ σ τ, K (.alive x x' σ) (.alive y y' τ) = 0 := fun σ τ => by
      rw [hsplit]
      split_ifs with h1 h2
      · exact hpres1 x x' y y' σ τ (Or.inl (by rw [hy, h2]; decide))
      · exact hpres0 x x' y y' σ τ (Or.inr (by rw [hy', ← h1]; exact Ne.symm h2))
      · simp [PMF.pure_apply]
    simp [hKzero]
  · simp only [Bool.false_eq_true, and_false, ↓reduceIte, add_zero]
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun x' _ => ?_
    have hKzero : ∀ σ τ, K (.alive x x' σ) (.alive y y' τ) = 0 := fun σ τ => by
      rw [hsplit]
      split_ifs with h1 h2
      · exact hpres1 x x' y y' σ τ (Or.inr (by rw [hy', ← h1, h2]; decide))
      · exact hpres0 x x' y y' σ τ (Or.inl (by rw [hy]; exact Ne.symm h2))
      · simp [PMF.pure_apply]
    simp [hKzero]
  · simp only [Bool.true_eq_false, and_self, ↓reduceIte, zero_add]
    exact hmatch true K₁ hdead1 hpres1 hy hy' fun x x' σ h1 h2 => by
      simp [hsplit, h1, h2]

private noncomputable def coinKillPMF {q : ℕ} : PairState q → PMF (PairState q)
  | .dead => PMF.pure .dead
  | .alive x x' σ => fairCoin.map fun b => if b then .dead else .alive x x' σ

private theorem signedExpectMat_bind_coinKill {q : ℕ} (μ : PMF (PairState q))
    (y y' : Fin q → Bool) :
    signedExpectMat (μ.bind coinKillPMF) y y' = (1 / 2 : ℂ) * signedExpectMat μ y y' := by
  have hcoin (x x' : Fin q → Bool) (σ τ : Bool) :
      (coinKillPMF (.alive x x' σ) (.alive y y' τ)).toReal =
        if x = y ∧ x' = y' ∧ σ = τ then (1 / 2 : ℝ) else 0 := by
    change ((fairCoin.map fun b => if b then PairState.dead else .alive x x' σ)
      (.alive y y' τ)).toReal = _
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
    simp only [↓reduceIte, reduceCtorEq, Bool.false_eq_true, PairState.alive.injEq, zero_add]
    by_cases h : x = y ∧ x' = y' ∧ σ = τ
    · rw [ite_eq_left h, ite_eq_left ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩, fairCoin_apply]
      norm_num
    · rw [ite_eq_right h, ite_eq_right fun h' => h ⟨h'.1.symm, h'.2.1.symm, h'.2.2.symm⟩]
      simp
  rw [signedExpectMat_bind_apply μ coinKillPMF rfl y y', Finset.sum_eq_single y]
  · rw [Finset.sum_eq_single y']
    · simp only [hcoin, true_and, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
        sub_zero, zero_sub, signedExpectMat, of_apply]
      push_cast
      ring
    · intro x' _ hne
      simp [hcoin, hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro x _ hne
    exact Finset.sum_eq_zero fun x' _ => by simp [hcoin, hne]
  · intro h
    exact absurd (Finset.mem_univ _) h

private theorem signedExpectMat_bind_reset {q t : ℕ} (ht : t < q) (μ : PMF (PairState q))
    (y y' : Fin q → Bool) :
    signedExpectMat (μ.bind (pairStepPMF q (.reset t))) y y' =
      (ChannelOp.applyDM q (.reset t) (signedExpectMat μ)) y y' := by
  simp only [ChannelOp.applyDM, ChannelOp.toRealChannelStep, RealChannelStep.applyDM]
  rw [signedExpectMat_bind_apply μ (pairStepPMF q (.reset t)) rfl y y']
  have hK1 :
      (flipBitMat q t * projBitMat q t true * signedExpectMat μ *
        (flipBitMat q t * projBitMat q t true)ᴴ) y y' =
        if y ⟨t, ht⟩ = false ∧ y' ⟨t, ht⟩ = false then
          signedExpectMat μ (Function.update y ⟨t, ht⟩ true) (Function.update y' ⟨t, ht⟩ true)
        else 0 := by
    have hfp (a b : Fin q → Bool) :
        (flipBitMat q t * projBitMat q t true) a b =
          if a = Function.update b ⟨t, ht⟩ false ∧ b ⟨t, ht⟩ = true then 1 else 0 := by
      simp only [flipBitMat, projBitMat, ht, ↓reduceDIte, mul_diagonal, of_apply]
      by_cases hb : b ⟨t, ht⟩ = true <;> simp [hb]
    simp only [Matrix.mul_apply, conjTranspose_apply, hfp]
    by_cases hy : y ⟨t, ht⟩ = false ∧ y' ⟨t, ht⟩ = false
    · simp only [hy, and_self, ↓reduceIte, reset_indicator_iff hy.1, reset_indicator_iff hy.2,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, apply_ite, star_one,
        star_zero, mul_one, mul_zero]
    · rw [ite_eq_right hy]
      have hno : ∀ {z w : Fin q → Bool}, z ⟨t, ht⟩ ≠ false →
          ¬(z = Function.update w ⟨t, ht⟩ false ∧ w ⟨t, ht⟩ = true) :=
        fun hz ⟨h1, _⟩ => by simpa [hz] using congrFun h1 ⟨t, ht⟩
      refine Finset.sum_eq_zero fun a _ => ?_
      by_cases hy1 : y ⟨t, ht⟩ = false
      · simp [hno (fun h => hy ⟨hy1, h⟩)]
      · simp [hno hy1]
  simp only [Matrix.add_apply, projBitMat_mul_mul_projBitMat ht, hK1]
  have hpre (x x' : Fin q → Bool) :
      (x ⟨t, ht⟩ = x' ⟨t, ht⟩ ∧
        y = Function.update x ⟨t, ht⟩ false ∧ y' = Function.update x' ⟨t, ht⟩ false) ↔
      (y ⟨t, ht⟩ = false ∧ y' ⟨t, ht⟩ = false) ∧
        ((x = y ∧ x' = y') ∨
         (x = Function.update y ⟨t, ht⟩ true ∧ x' = Function.update y' ⟨t, ht⟩ true)) := by
    constructor
    · rintro ⟨hxeq, rfl, rfl⟩
      refine ⟨by simp, ?_⟩
      cases hxt : x ⟨t, ht⟩
      · left
        exact ⟨by simp [hxt], by simp [← hxeq, hxt]⟩
      · right
        exact ⟨by rw [Function.update_idem, Function.update_eq_self_iff.mpr hxt.symm],
          by rw [Function.update_idem, Function.update_eq_self_iff.mpr (hxt.symm.trans hxeq)]⟩
    · rintro ⟨⟨hy1, hy2⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact ⟨hy1.trans hy2.symm, (Function.update_eq_self_iff.mpr hy1.symm).symm,
          (Function.update_eq_self_iff.mpr hy2.symm).symm⟩
      · exact ⟨by simp, by rw [Function.update_idem, Function.update_eq_self_iff.mpr hy1.symm],
          by rw [Function.update_idem, Function.update_eq_self_iff.mpr hy2.symm]⟩
  have hterm (x x' : Fin q → Bool) :
      (((μ (.alive x x' false)).toReal *
          ((pairStepPMF q (.reset t) (.alive x x' false) (.alive y y' false)).toReal -
           (pairStepPMF q (.reset t) (.alive x x' false) (.alive y y' true)).toReal) +
        (μ (.alive x x' true)).toReal *
          ((pairStepPMF q (.reset t) (.alive x x' true) (.alive y y' false)).toReal -
           (pairStepPMF q (.reset t) (.alive x x' true) (.alive y y' true)).toReal) : ℝ) : ℂ) =
      if (y ⟨t, ht⟩ = false ∧ y' ⟨t, ht⟩ = false) ∧
         ((x = y ∧ x' = y') ∨
          (x = Function.update y ⟨t, ht⟩ true ∧ x' = Function.update y' ⟨t, ht⟩ true))
      then signedExpectMat μ x x' else 0 := by
    simp only [pairStepPMF, ht, ↓reduceDIte, ← hpre x x']
    by_cases h : x ⟨t, ht⟩ = x' ⟨t, ht⟩ ∧
        y = Function.update x ⟨t, ht⟩ false ∧ y' = Function.update x' ⟨t, ht⟩ false
    · rw [ite_eq_left h]
      simp only [h.1, ↓reduceIte, PMF.pure_apply, PairState.alive.injEq, h.2.1, h.2.2, true_and,
        Bool.false_eq_true, Bool.true_eq_false, ENNReal.toReal_one, ENNReal.toReal_zero,
        sub_zero, zero_sub, mul_one, mul_neg, signedExpectMat, of_apply]
      push_cast
      ring
    · rw [ite_eq_right h]
      by_cases h1 : x ⟨t, ht⟩ = x' ⟨t, ht⟩
      · rcases not_and_or.mp (fun h2 => h ⟨h1, h2⟩) with h2 | h2 <;>
          simp [h1, PMF.pure_apply, h2]
      · simp [h1, PMF.pure_apply]
  simp_rw [hterm]
  by_cases hy : y ⟨t, ht⟩ = false ∧ y' ⟨t, ht⟩ = false
  · simp only [hy, true_and, ↓reduceIte]
    set y1 := Function.update y ⟨t, ht⟩ true
    set y1' := Function.update y' ⟨t, ht⟩ true
    have hne : y ≠ y1 := fun h => by simpa [y1, hy.1] using congrFun h ⟨t, ht⟩
    have hsplit (x : Fin q → Bool) :
        (∑ x', if (x = y ∧ x' = y') ∨ (x = y1 ∧ x' = y1') then signedExpectMat μ x x' else 0) =
        (if x = y then signedExpectMat μ y y' else 0) +
        (if x = y1 then signedExpectMat μ y1 y1' else 0) := by
      by_cases hxy : x = y <;> by_cases hxy1 : x = y1 <;> simp_all [hne.symm]
    simp [hsplit, Finset.sum_add_distrib]
  · simp [hy]

private theorem signedExpectMat_bind_not {q t : ℕ} (ht : t < q) (μ : PMF (PairState q))
    (y y' : Fin q → Bool) :
    signedExpectMat (μ.bind (pairStepPMF q (.not t))) y y' =
      (ChannelOp.applyDM q (.not t) (signedExpectMat μ)) y y' := by
  simp only [ChannelOp.applyDM, ChannelOp.toRealChannelStep, RealChannelStep.applyDM]
  exact signedExpectMat_bind_ctrlNot ht [] (by simp [GateCode.WellFormed, ht]) μ
    (pairStepPMF q (.not t)) rfl (fun x => Function.update x ⟨t, ht⟩ (!x ⟨t, ht⟩))
    (fun x => by simp) (flipBit_involutive ⟨t, ht⟩) (fun x x' σ => by simp [pairStepPMF, ht]) y y'

/-- **One-step pair-of-paths matrix invariant:** for every well-formed `ChannelOp` (unitary,
mid-circuit measurement, reset, or classically controlled gate), advancing `μ` by `pairStepPMF`
applies `op.applyDM q` to `signedExpectMat μ`, scaled by `1 / 2` on branching gates and `1`
otherwise. -/
theorem signedExpectMat_bind_pairStepPMF {q : ℕ} {op : ChannelOp} (hwf : op.WellFormed q)
    (μ : PMF (PairState q)) :
    signedExpectMat (μ.bind (pairStepPMF q op)) =
      (if op.isBranching then (1 / 2 : ℂ) else 1) • op.applyDM q (signedExpectMat μ) := by
  have hpure_pres (i : Fin q) (x x' y y' : Fin q → Bool) (σ τ : Bool)
      (hne : y i ≠ x i ∨ y' i ≠ x' i) :
      PMF.pure (PairState.alive x x' σ) (.alive y y' τ) = 0 := by
    rw [PMF.pure_apply, ite_eq_right]
    rintro ⟨rfl, rfl, rfl⟩
    exact hne.elim (fun h => h rfl) (fun h => h rfl)
  have hxor_inv (i : Fin q) (g : (Fin q → Bool) → Bool)
      (hg : ∀ x b, g (Function.update x i b) = g x) (x : Fin q → Bool) :
      Function.update (Function.update x i (x i ^^ g x)) i
          (Function.update x i (x i ^^ g x) i ^^ g (Function.update x i (x i ^^ g x))) = x :=
    funext fun j => by by_cases hj : j = i <;> simp [hj, hg, Function.update_of_ne]
  ext y y'
  simp only [Matrix.smul_apply, smul_eq_mul, ChannelOp.applyDM, ChannelOp.toRealChannelStep,
    RealChannelStep.applyDM, ChannelOp.isBranching]
  cases op with
  | hadamard t =>
    simp only [↓reduceIte]
    rw [signedExpectMat_bind_apply μ (pairStepPMF q (.hadamard t)) rfl y y']
    exact signedExpectMat_hadamard_core hwf μ y y'
  | not t => simpa [ChannelOp.applyDM, ChannelOp.toRealChannelStep, RealChannelStep.applyDM] using
      signedExpectMat_bind_not hwf μ y y'
  | cnot c t =>
    obtain ⟨hc, ht, hne⟩ := hwf
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
    exact signedExpectMat_bind_ctrlNot ht [c]
      (by simp [GateCode.WellFormed, hc, ht, hne.symm]) μ (pairStepPMF q (.cnot c t)) rfl
      (fun x => Function.update x ⟨t, ht⟩ (x ⟨t, ht⟩ ^^ x ⟨c, hc⟩))
      (fun x => by simp [List.getD_eq_getElem?_getD, hc])
      (hxor_inv ⟨t, ht⟩ (fun x => x ⟨c, hc⟩) fun x b => by
        simp [Function.update_of_ne (show (⟨c, hc⟩ : Fin q) ≠ ⟨t, ht⟩ from
          fun h => hne (congrArg Fin.val h))])
      (fun x x' σ => by simp [pairStepPMF, hc, ht]) y y'
  | toffoli c₁ c₂ t =>
    obtain ⟨hc1, hc2, ht, h12, h1t, h2t⟩ := hwf
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
    exact signedExpectMat_bind_ctrlNot ht [c₁, c₂]
      (by simp [GateCode.WellFormed, hc1, hc2, ht, h12, h1t.symm, h2t.symm]) μ
      (pairStepPMF q (.toffoli c₁ c₂ t)) rfl
      (fun x => Function.update x ⟨t, ht⟩ (x ⟨t, ht⟩ ^^ (x ⟨c₁, hc1⟩ && x ⟨c₂, hc2⟩)))
      (fun x => by simp [List.getD_eq_getElem?_getD, hc1, hc2])
      (hxor_inv ⟨t, ht⟩ (fun x => x ⟨c₁, hc1⟩ && x ⟨c₂, hc2⟩) fun x b => by
        simp [Function.update_of_ne (show (⟨c₁, hc1⟩ : Fin q) ≠ ⟨t, ht⟩ from
            fun h => h1t (congrArg Fin.val h)),
          Function.update_of_ne (show (⟨c₂, hc2⟩ : Fin q) ≠ ⟨t, ht⟩ from
            fun h => h2t (congrArg Fin.val h))])
      (fun x x' σ => by simp [pairStepPMF, hc1, hc2, ht]) y y'
  | measure t =>
    have ht : t < q := hwf
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul, Matrix.add_apply,
      projBitMat_mul_mul_projBitMat ht]
    simpa only [PMF.bind_pure] using signedExpectMat_bind_controlled ⟨t, ht⟩ μ
      (pairStepPMF q (.measure t)) PMF.pure PMF.pure rfl rfl rfl
      (fun x x' σ => by simp [pairStepPMF, ht]) (hpure_pres ⟨t, ht⟩) (hpure_pres ⟨t, ht⟩) y y'
  | reset t => simpa [ChannelOp.applyDM, ChannelOp.toRealChannelStep, RealChannelStep.applyDM] using
      signedExpectMat_bind_reset hwf μ y y'
  | condNot c t =>
    obtain ⟨hc, ht, hne⟩ := hwf
    have hct : (⟨c, hc⟩ : Fin q) ≠ ⟨t, ht⟩ := fun h => hne (congrArg Fin.val h)
    have hnot := signedExpectMat_bind_not ht μ y y'
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul, ChannelOp.applyDM,
      ChannelOp.toRealChannelStep, RealChannelStep.applyDM, Matrix.add_apply,
      projBitMat_mul_mul_projBitMat hc, projBitMat_mul_conj_apply hc] at hnot ⊢
    simpa only [PMF.bind_pure, hnot] using signedExpectMat_bind_controlled ⟨c, hc⟩ μ
      (pairStepPMF q (.condNot c t)) PMF.pure (pairStepPMF q (.not t)) rfl rfl rfl
      (fun x x' σ => by simp [pairStepPMF, hc, ht]) (hpure_pres ⟨c, hc⟩)
      (fun x x' y y' σ τ hne => by
        simp only [pairStepPMF, ht, ↓reduceDIte, PMF.pure_apply, PairState.alive.injEq]
        exact ite_eq_right fun ⟨h1, h2, _⟩ => hne.elim
          (fun h => h (by simpa [Function.update_of_ne hct] using congrFun h1 ⟨c, hc⟩))
          (fun h => h (by simpa [Function.update_of_ne hct] using congrFun h2 ⟨c, hc⟩))) y y'
  | condHadamard c t =>
    obtain ⟨hc, ht, hne⟩ := hwf
    have hct : (⟨c, hc⟩ : Fin q) ≠ ⟨t, ht⟩ := fun h => hne (congrArg Fin.val h)
    have hH := (signedExpectMat_bind_apply μ (pairStepPMF q (.hadamard t)) rfl y y').trans
      (signedExpectMat_hadamard_core ht μ y y')
    simp only [↓reduceIte, ChannelOp.applyDM, ChannelOp.toRealChannelStep,
      RealChannelStep.applyDM, Matrix.add_apply, projBitMat_mul_mul_projBitMat hc,
      projBitMat_mul_conj_apply hc] at hH ⊢
    rw [signedExpectMat_bind_controlled ⟨c, hc⟩ μ (pairStepPMF q (.condHadamard c t))
      coinKillPMF (pairStepPMF q (.hadamard t)) rfl rfl rfl
      (fun x x' σ => by simp [pairStepPMF, hc, ht, coinKillPMF])
      (fun x x' y y' σ τ hne => by
        simp only [coinKillPMF, PMF.map_apply, tsum_fintype, Fintype.sum_bool, ↓reduceIte,
          reduceCtorEq, Bool.false_eq_true, PairState.alive.injEq, zero_add]
        exact ite_eq_right fun ⟨h1, h2, _⟩ =>
          hne.elim (fun h => h (congrFun h1 _)) (fun h => h (congrFun h2 _)))
      (fun x x' y y' σ τ hne => by
        simp only [pairStepPMF, ht, ↓reduceDIte, PMF.map_apply, tsum_fintype, PairState.alive.injEq]
        refine Finset.sum_eq_zero fun bb _ => ite_eq_right fun ⟨h1, h2, _⟩ => hne.elim
          (fun h => h (by simpa [Function.update_of_ne hct] using congrFun h1 ⟨c, hc⟩))
          (fun h => h (by simpa [Function.update_of_ne hct] using congrFun h2 ⟨c, hc⟩))) y y',
      signedExpectMat_bind_coinKill μ y y', hH]
    split_ifs <;> ring

private theorem applyDM_smul {q : ℕ} (op : ChannelOp) (c : ℂ)
    (M : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) :
    op.applyDM q (c • M) = c • op.applyDM q M := by
  cases op <;> simp [ChannelOp.applyDM, ChannelOp.toRealChannelStep, RealChannelStep.applyDM,
    smul_add]

/-- **Multi-step pair-of-paths matrix invariant:** running `ops` from `pairInit q` produces a
signed expectation matrix equal to `evalDM q ops` divided by `2 ^ ops.branchCount`. -/
theorem signedExpectMat_pairRunPMF {q : ℕ} {ops : List ChannelOp}
    (hwf : ∀ op ∈ ops, op.WellFormed q) :
    signedExpectMat (pairRunPMF q ops (pairInit q)) =
      ((2 : ℂ) ^ ChannelOp.branchCount ops)⁻¹ • ChannelOp.evalDM q ops := by
  have hgen : ∀ (ops : List ChannelOp) (hwf : ∀ op ∈ ops, op.WellFormed q) (μ : PMF (PairState q)),
      signedExpectMat (pairRunPMF q ops μ) =
        ((2 : ℂ) ^ ChannelOp.branchCount ops)⁻¹ • ChannelOp.runDM q ops (signedExpectMat μ) := by
    intro ops
    induction ops with
    | nil => intro _ μ; simp [ChannelOp.branchCount]
    | cons op ops ih =>
      intro hwf μ
      rw [pairRunPMF_cons, ChannelOp.runDM_cons,
        ih (fun op' h => hwf op' (List.mem_cons_of_mem _ h)),
        signedExpectMat_bind_pairStepPMF (hwf op List.mem_cons_self),
        ChannelOp.branchCount_cons]
      have hrun_smul : ∀ (l : List ChannelOp) (c : ℂ) (M : Matrix (Fin q → Bool) (Fin q → Bool) ℂ),
          ChannelOp.runDM q l (c • M) = c • ChannelOp.runDM q l M := by
        intro l
        induction l with
        | nil => intro c M; rfl
        | cons o os ihl =>
          intro c M
          rw [ChannelOp.runDM_cons, ChannelOp.runDM_cons, applyDM_smul, ihl]
      rw [hrun_smul, smul_smul]
      congr 1
      cases op.isBranching <;> simp [pow_succ, mul_comm]
  rw [hgen ops hwf (pairInit q), signedExpectMat_pairInit]
  rfl

/-- Branch-0 final readout of a `PairState q`: if active with matching registers and qubit `0`
equal to `1`, emit `!sign`; otherwise emit a fair coin. -/
@[expose] noncomputable def pairReadoutPMF (q : ℕ) : PairState q → PMF Bool
  | .dead => fairCoin
  | .alive x x' σ =>
    if x = x' ∧ ∃ h0 : 0 < q, x ⟨0, h0⟩ = true then PMF.pure (!σ) else fairCoin

/-- Branch-1 threshold-shift distribution for `h` branching operations: with probability
`2 ^ (-(h + 1))` emit `false`, otherwise emit a fair coin. -/
@[expose] noncomputable def shiftBranchPMF : ℕ → PMF Bool
  | 0 => fairCoin.bind fun b => if b then fairCoin else PMF.pure false
  | h + 1 => fairCoin.bind fun b => if b then fairCoin else shiftBranchPMF h

/-- Full two-branch van Melkebeek–Watson acceptance distribution for `ops` on `q` qubits. -/
@[expose] noncomputable def vmwAcceptPMF (q : ℕ) (ops : List ChannelOp) : PMF Bool :=
  fairCoin.bind fun branch =>
    if branch then shiftBranchPMF (ChannelOp.branchCount ops)
    else (pairRunPMF q ops (pairInit q)).bind (pairReadoutPMF q)

private theorem shiftBranchPMF_true (h : ℕ) :
    ((shiftBranchPMF h) true).toReal = 1 / 2 - 1 / 2 ^ (h + 2) := by
  induction h with
  | zero =>
    rw [shiftBranchPMF, Cslib.Probability.PMF.bind_apply_toReal, Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true, PMF.pure_apply, fairCoin_apply, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat]
    norm_num
  | succ h ih =>
    rw [shiftBranchPMF, Cslib.Probability.PMF.bind_apply_toReal, Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true, fairCoin_apply, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat, ih]
    ring

private theorem pairReadoutPMF_true_toReal {q : ℕ} (hq : 0 < q) (μ : PMF (PairState q)) :
    ((μ.bind (pairReadoutPMF q)) true).toReal =
      1 / 2 + (1 / 2 : ℝ) * (∑ y ∈ onesAt q [0], (signedExpectMat μ y y).re) := by
  have hsum1 : ∑ st : PairState q, (μ st).toReal = 1 := by
    have htsum : (∑ st : PairState q, μ st).toReal = 1 := by
      have h := congrArg ENNReal.toReal (PMF.tsum_coe μ)
      simpa only [tsum_fintype, ENNReal.toReal_one] using h
    rw [← htsum, ENNReal.toReal_sum fun st _ => PMF.apply_ne_top μ st]
  have hdiff :
      ((μ.bind (pairReadoutPMF q)) true).toReal -
        (1 / 2 : ℝ) * (∑ st : PairState q, (μ st).toReal) =
        (1 / 2 : ℝ) * (∑ y ∈ onesAt q [0], (signedExpectMat μ y y).re) := by
    rw [Cslib.Probability.PMF.bind_apply_toReal, Finset.mul_sum, ← Finset.sum_sub_distrib,
      sum_pairState]
    have hdead : (μ .dead).toReal * (pairReadoutPMF q .dead true).toReal -
        (1 / 2 : ℝ) * (μ .dead).toReal = 0 := by
      simp only [pairReadoutPMF, fairCoin_apply, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
      ring
    rw [hdead, zero_add]
    have hinner (x : Fin q → Bool) :
        (∑ x' : Fin q → Bool,
          (((μ (.alive x x' false)).toReal *
              (pairReadoutPMF q (.alive x x' false) true).toReal -
            (1 / 2 : ℝ) * (μ (.alive x x' false)).toReal) +
           ((μ (.alive x x' true)).toReal *
              (pairReadoutPMF q (.alive x x' true) true).toReal -
            (1 / 2 : ℝ) * (μ (.alive x x' true)).toReal))) =
          if x ∈ onesAt q [0] then (1 / 2 : ℝ) * (signedExpectMat μ x x).re else 0 := by
      have hx_mem : x ∈ onesAt q [0] ↔ x ⟨0, hq⟩ = true := by
        simp [onesAt, hq]
      by_cases hx : x ⟨0, hq⟩ = true
      · rw [ite_eq_left (hx_mem.mpr hx)]
        rw [Finset.sum_eq_single x]
        · have hcond : x = x ∧ ∃ h0 : 0 < q, x ⟨0, h0⟩ = true := ⟨rfl, hq, hx⟩
          rw [pairReadoutPMF, ite_eq_left hcond, pairReadoutPMF, ite_eq_left hcond]
          simp only [Bool.not_false, Bool.not_true, PMF.pure_apply, Bool.true_eq_false,
            ↓reduceIte, ENNReal.toReal_one, ENNReal.toReal_zero, signedExpectMat, of_apply,
            Complex.sub_re, Complex.ofReal_re]
          ring
        · intro x' _ hne
          have hno : ¬(x = x' ∧ ∃ h0 : 0 < q, x ⟨0, h0⟩ = true) := fun h => hne h.1.symm
          simp only [pairReadoutPMF, hno, ↓reduceIte, fairCoin_apply, ENNReal.toReal_inv,
            ENNReal.toReal_ofNat]
          ring
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [ite_eq_right (mt hx_mem.mp hx)]
        refine Finset.sum_eq_zero fun x' _ => ?_
        have hno : ¬(x = x' ∧ ∃ h0 : 0 < q, x ⟨0, h0⟩ = true) := fun h => hx h.2.2
        simp only [pairReadoutPMF, hno, ↓reduceIte, fairCoin_apply, ENNReal.toReal_inv,
          ENNReal.toReal_ofNat]
        ring
    simp_rw [hinner]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.mul_sum]
  rw [hsum1, mul_one] at hdiff
  linarith

/-- **Exact van Melkebeek–Watson acceptance probability identity:** for every well-formed channel
sequence `ops` on `q > 0` qubits, the two-branch pair-of-paths simulator accepts with probability
`1 / 2 + (acceptProb q ops - 1 / 2) / 2 ^ (branchCount ops + 2)`. -/
theorem vmwAcceptProb_eq {q : ℕ} (hq : 0 < q) {ops : List ChannelOp}
    (hwf : ∀ op ∈ ops, op.WellFormed q) :
    ((vmwAcceptPMF q ops) true).toReal =
      1 / 2 + (ChannelOp.acceptProb q ops - 1 / 2) / 2 ^ (ChannelOp.branchCount ops + 2) := by
  rw [vmwAcceptPMF, Cslib.Probability.PMF.bind_apply_toReal, Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true, fairCoin_apply, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, shiftBranchPMF_true, pairReadoutPMF_true_toReal hq,
    signedExpectMat_pairRunPMF hwf]
  have hsum :
      (∑ y ∈ onesAt q [0],
        ((((2 : ℂ) ^ ChannelOp.branchCount ops)⁻¹ • ChannelOp.evalDM q ops) y y).re) =
      ChannelOp.acceptProb q ops / 2 ^ ChannelOp.branchCount ops := by
    rw [ChannelOp.acceptProb, RealChannelStep.acceptProb, RealChannelStep.onesProb, Complex.re_sum,
      Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [Matrix.smul_apply, smul_eq_mul, ChannelOp.evalDM]
    have hinv : (((2 : ℂ) ^ ChannelOp.branchCount ops)⁻¹ : ℂ) =
        (((2 : ℝ) ^ ChannelOp.branchCount ops)⁻¹ : ℝ) := by
      push_cast; rfl
    rw [hinv, Complex.re_ofReal_mul, div_eq_inv_mul]
  rw [hsum]
  have hpow : (2 : ℝ) ^ (ChannelOp.branchCount ops + 2) = 4 * 2 ^ ChannelOp.branchCount ops := by
    rw [pow_add]; ring
  rw [hpow]
  have hpos : (2 : ℝ) ^ ChannelOp.branchCount ops ≠ 0 := by positivity
  field_simp [hpos]
  ring

/-- **Strict-majority threshold preservation:** the pair-of-paths simulator accepts with
probability strictly greater than `1 / 2` iff the quantum channel circuit accepts with probability
strictly greater than `1 / 2`. -/
theorem half_lt_vmwAcceptProb_iff {q : ℕ} (hq : 0 < q) {ops : List ChannelOp}
    (hwf : ∀ op ∈ ops, op.WellFormed q) :
    (1 / 2 : ℝ) < ((vmwAcceptPMF q ops) true).toReal ↔
      (1 / 2 : ℝ) < ChannelOp.acceptProb q ops := by
  rw [vmwAcceptProb_eq hq hwf]
  have hpos : (0 : ℝ) < 2 ^ (ChannelOp.branchCount ops + 2) := by positivity
  constructor <;> intro h
  · have h1 : 0 < (ChannelOp.acceptProb q ops - 1 / 2) / 2 ^ (ChannelOp.branchCount ops + 2) := by
      linarith
    have h2 : 0 < ChannelOp.acceptProb q ops - 1 / 2 := (div_pos_iff_of_pos_right hpos).mp h1
    linarith
  · have h1 : 0 < (ChannelOp.acceptProb q ops - 1 / 2) / 2 ^ (ChannelOp.branchCount ops + 2) :=
      div_pos (by linarith) hpos
    linarith

end Cslib.Quantum


namespace Cslib.Complexity

open Cslib.WordRAM Cslib.Quantum Cslib.Probability
open scoped ENNReal

/-! ### Section 2: Loop-free randomized word-RAM blocks with write-set tracking -/

section RandBlock

variable {r : ℕ}

/-- Loop-free structured randomized execution of `c : Code .standard r` from `x` producing
`ProbComp (Data r × ℕ)` computation `m`, with every memory store targeting an address in `W`. -/
private inductive ExecRandInW (w : ℕ) (W : Finset ℕ) :
    Code .standard r → Data r → ProbComp (Data r × ℕ) → Prop where
  | op {o : Op .standard r} {x y : Data r} (ho : o.eval w x = some y)
      (hW : Probe.writes (o.probes x) ⊆ W) :
      ExecRandInW w W (.op o) x (pure (y, 1))
  | rand {dst src : Fin r} {x : Data r} (hfit : Fits w (x.regs src)) (hfair : x.regs src = 1) :
      ExecRandInW w W (.rand dst src) x (do
        let k ← ProbComp.unifFin (x.regs src)
        pure (x.set dst k.val, 1))
  | seq {c₁ c₂ : Code .standard r} {x : Data r} {m₁ : ProbComp (Data r × ℕ)}
      {m₂ : Data r → ProbComp (Data r × ℕ)}
      (h₁ : ExecRandInW w W c₁ x m₁)
      (h₂ : ∀ z ∈ m₁.support, ExecRandInW w W c₂ z.1 (m₂ z.1)) :
      ExecRandInW w W (.seq c₁ c₂) x (do
        let z₁ ← m₁
        let z₂ ← m₂ z₁.1
        pure (z₂.1, z₁.2 + z₂.2))
  | branch_pos {cond : Cond r} {pos neg : Code .standard r} {x : Data r}
      {m : ProbComp (Data r × ℕ)} (hc : cond.Holds x) (h : ExecRandInW w W pos x m) :
      ExecRandInW w W (.branch cond pos neg) x ((fun z => (z.1, z.2 + 1)) <$> m)
  | branch_neg {cond : Cond r} {pos neg : Code .standard r} {x : Data r}
      {m : ProbComp (Data r × ℕ)} (hc : ¬cond.Holds x) (h : ExecRandInW w W neg x m) :
      ExecRandInW w W (.branch cond pos neg) x ((fun z => (z.1, z.2 + 2)) <$> m)

private theorem ExecRandInW.execRand {w : ℕ} {W : Finset ℕ} {c : Code .standard r}
    {x : Data r} {m : ProbComp (Data r × ℕ)} (h : ExecRandInW w W c x m) :
    ExecRand w c x m := by
  induction h with
  | op ho _ => exact .op ho
  | rand hfit _ => exact .rand hfit
  | seq _ _ ih₁ ih₂ => exact .seq ih₁ ih₂
  | branch_pos hc _ ih => exact .branch_pos hc ih
  | branch_neg hc _ ih => exact .branch_neg hc ih

private theorem ExecRandInW.steps_le_size {w : ℕ} {W : Finset ℕ} {c : Code .standard r}
    {x : Data r} {m : ProbComp (Data r × ℕ)} (h : ExecRandInW w W c x m) :
    ∀ z ∈ m.support, z.2 ≤ c.size := by
  induction h with
  | op _ _ => intro z hz; cases OracleComp.eq_of_mem_supportWith_pure hz; exact le_rfl
  | rand _ _ => intro z hz; supp_cases hz with ⟨_, rfl⟩; exact le_rfl
  | seq _ _ ih₁ ih₂ =>
    intro z hz; supp_cases hz with ⟨z₁, hz₁, z₂, hz₂, rfl⟩
    exact Nat.add_le_add (ih₁ z₁ hz₁) (ih₂ z₁ hz₁ z₂ hz₂)
  | branch_pos _ _ ih | branch_neg _ _ ih =>
    intro z hz; supp_cases hz with ⟨z₀, hz₀, rfl⟩
    have h := ih z₀ hz₀; simp only [Code.size, Cslib.Program.Code.size] at h ⊢; omega

private theorem ExecRandInW.seq_pure {w n₁ : ℕ} {W : Finset ℕ} {c₁ c₂ : Code .standard r}
    {x y : Data r} {m₂ : ProbComp (Data r × ℕ)}
    (h₁ : ExecRandInW w W c₁ x (pure (y, n₁))) (h₂ : ExecRandInW w W c₂ y m₂) :
    ExecRandInW w W (.seq c₁ c₂) x ((fun z => (z.1, n₁ + z.2)) <$> m₂) := by
  simpa only [pure_bind, ← bind_pure_comp] using
    ExecRandInW.seq h₁ (m₂ := fun _ => m₂) fun z hz =>
      (OracleComp.eq_of_mem_supportWith_pure hz).symm ▸ h₂

private theorem ExecRandInW.seq_pure_pure {w n₁ n₂ : ℕ} {W : Finset ℕ} {c₁ c₂ : Code .standard r}
    {x y z : Data r} (h₁ : ExecRandInW w W c₁ x (pure (y, n₁)))
    (h₂ : ExecRandInW w W c₂ y (pure (z, n₂))) :
    ExecRandInW w W (.seq c₁ c₂) x (pure (z, n₁ + n₂)) := by
  simpa only [map_pure] using h₁.seq_pure h₂

private abbrev RandInWAndFair (w : ℕ) (p : Program .standard r) (W : Finset ℕ) (T : ℕ)
    (cfg : RandCfg r) : Prop :=
  RandRunsInWriteSet w p W T cfg ∧ RandFairCoins w p T cfg

private theorem randInWAndFair_jump {w T : ℕ} {p : Program .standard r} {W : Finset ℕ}
    {s : State r} {target : ℕ} (hj : p[s.pc]? = some (.jump target))
    (h : RandInWAndFair w p W T (.running ⟨target, s.data⟩)) :
    RandInWAndFair w p W (T + 1) (.running s) := by
  refine ⟨⟨by simp [probes, hj, Probe.writes], fun cfg' hm => ?_⟩,
    ⟨by simp [hj], fun cfg' hm => ?_⟩⟩
  · rw [stepRand_jump hj] at hm; cases OracleComp.eq_of_mem_supportWith_pure hm; exact h.1
  · rw [stepRand_jump hj] at hm; cases OracleComp.eq_of_mem_supportWith_pure hm; exact h.2

private theorem randInWAndFair_branch {w T : ℕ} {p : Program .standard r} {W : Finset ℕ}
    {s : State r} {c : Cond r} {target : ℕ} (hbr : p[s.pc]? = some (.branch c target))
    (h : RandInWAndFair w p W T (.running ⟨if c.Holds s.data then target else s.pc + 1, s.data⟩)) :
    RandInWAndFair w p W (T + 1) (.running s) := by
  refine ⟨⟨by simp [probes, hbr, Probe.writes], fun cfg' hm => ?_⟩,
    ⟨by simp [hbr], fun cfg' hm => ?_⟩⟩
  · rw [stepRand_branch hbr] at hm; cases OracleComp.eq_of_mem_supportWith_pure hm; exact h.1
  · rw [stepRand_branch hbr] at hm; cases OracleComp.eq_of_mem_supportWith_pure hm; exact h.2

private theorem randInWAndFair_halt {w T : ℕ} {p : Program .standard r} {W : Finset ℕ}
    {s : State r} {i : Fin r} (hh : p[s.pc]? = some (.halt i)) :
    RandInWAndFair w p W (T + 1) (.running s) := by
  refine ⟨⟨by simp [probes, hh, Probe.writes], fun cfg' hm => ?_⟩,
    ⟨by simp [hh], fun cfg' hm => ?_⟩⟩
  · rw [stepRand_halt hh] at hm; cases OracleComp.eq_of_mem_supportWith_pure hm
    exact RandRunsInWriteSet.halted _ _ _ _ _ _
  · rw [stepRand_halt hh] at hm; cases OracleComp.eq_of_mem_supportWith_pure hm
    exact RandFairCoins.halted _ _ _ _ _

private theorem randInWAndFair_assemble_branch {w pc T d : ℕ} {W : Finset ℕ}
    {cond : Cond r} {pos neg : Code .standard r} {p : Program .standard r} {x : Data r}
    {m : ProbComp (Data r × ℕ)} (hd : 1 ≤ d)
    (hp : p.Contains pc ((Code.branch cond pos neg).assemble pc))
    (hT : ∀ z ∈ ((fun z => (z.1, z.2 + d)) <$> m).support, z.2 ≤ T ∧
      RandInWAndFair w p W (T - z.2) (.running ⟨pc + (Code.branch cond pos neg).size, z.1⟩))
    (hcont : ∀ k, T = k + 1 → d ≤ k + 1 →
      RandInWAndFair w p W k (.running ⟨if cond.Holds x then pc + neg.size + 2 else pc + 1, x⟩)) :
    RandInWAndFair w p W T (.running ⟨pc, x⟩) := by
  rw [Code.assemble] at hp
  obtain ⟨z₀, hz₀⟩ := ProbComp.support_nonempty m
  have hTd : d ≤ T := by
    have := (hT (z₀.1, z₀.2 + d) (OracleComp.mem_supportWith_map_iff.mpr ⟨z₀, hz₀, rfl⟩)).1
    omega
  obtain ⟨k, rfl⟩ : ∃ k, T = k + 1 := ⟨T - 1, by omega⟩
  exact randInWAndFair_branch hp.head (hcont k rfl hTd)

private theorem ExecRandInW.randRunsInWriteSet_assemble {w pc T : ℕ} {W : Finset ℕ}
    {c : Code .standard r} {p : Program .standard r} {x : Data r}
    {m : ProbComp (Data r × ℕ)} (h : ExecRandInW w W c x m)
    (hp : p.Contains pc (c.assemble pc))
    (hT : ∀ z ∈ m.support, z.2 ≤ T ∧
      RandInWAndFair w p W (T - z.2) (.running ⟨pc + c.size, z.1⟩)) :
    RandInWAndFair w p W T (.running ⟨pc, x⟩) := by
  induction h generalizing pc T with
  | @op o x y ho hW =>
    have h1 := hT (y, 1) rfl
    obtain ⟨k, rfl⟩ : ∃ k, T = k + 1 := ⟨T - 1, by omega⟩
    have hget : p[pc]? = some (.op o) := hp.head
    refine ⟨⟨by simpa [probes, hget] using hW, fun cfg' hmem => ?_⟩,
      ⟨by simp [hget], fun cfg' hmem => ?_⟩⟩
    · rw [stepRand_op hget ho] at hmem; cases OracleComp.eq_of_mem_supportWith_pure hmem
      simpa [Code.size] using h1.2.1
    · rw [stepRand_op hget ho] at hmem; cases OracleComp.eq_of_mem_supportWith_pure hmem
      simpa [Code.size] using h1.2.2
  | @rand dst src x hfit hfair =>
    have hget : p[pc]? = some (.rand dst src) := hp.head
    have h0 : (x.set dst 0, 1) ∈ (ProbComp.unifFin (x.regs src) >>=
        fun k => pure (x.set dst k.val, 1)).support :=
      OracleComp.mem_supportWith_bind_iff.mpr ⟨⟨0, Nat.succ_pos _⟩, by simp, rfl⟩
    have hT1 : 1 ≤ T := (hT _ h0).1
    obtain ⟨k, rfl⟩ : ∃ k, T = k + 1 := ⟨T - 1, by omega⟩
    have hstep : ∀ cfg' ∈ (stepRand w p (.running ⟨pc, x⟩)).support,
        RandInWAndFair w p W k cfg' := fun cfg' hmem => by
      rw [stepRand_rand_of_fits hget hfit] at hmem
      obtain ⟨j, _, hj⟩ := OracleComp.mem_supportWith_bind_iff.mp hmem
      cases OracleComp.eq_of_mem_supportWith_pure hj
      have hmem' : (x.set dst j.val, 1) ∈ (ProbComp.unifFin (x.regs src) >>=
          fun k => pure (x.set dst k.val, 1)).support :=
        OracleComp.mem_supportWith_bind_iff.mpr ⟨j, by simp, rfl⟩
      simpa [Code.size] using (hT _ hmem').2
    exact ⟨⟨by simp [probes, hget, Probe.writes], fun c' hm => (hstep c' hm).1⟩,
      ⟨by simpa [hget] using hfair, fun c' hm => (hstep c' hm).2⟩⟩
  | @seq c₁ c₂ x m₁ m₂ h₁ h₂ ih₁ ih₂ =>
    change p.Contains pc (c₁.assemble pc ++ c₂.assemble (pc + c₁.size)) at hp
    refine ih₁ hp.append_left fun z₁ hz₁ => ?_
    obtain ⟨z₂, hz₂⟩ := ProbComp.support_nonempty (m₂ z₁.1)
    have hmem : (z₂.1, z₁.2 + z₂.2) ∈
        (m₁ >>= fun a => m₂ a.1 >>= fun b => pure (b.1, a.2 + b.2)).support :=
      OracleComp.mem_supportWith_bind_iff.mpr ⟨z₁, hz₁,
        OracleComp.mem_supportWith_bind_iff.mpr ⟨z₂, hz₂, rfl⟩⟩
    have hle1 : z₁.2 ≤ T := by have := (hT _ hmem).1; omega
    refine ⟨hle1, ih₂ z₁ hz₁ (by simpa only [Code.length_assemble] using hp.append_right)
      fun z₂' hz₂' => ?_⟩
    have hmem' : (z₂'.1, z₁.2 + z₂'.2) ∈
        (m₁ >>= fun a => m₂ a.1 >>= fun b => pure (b.1, a.2 + b.2)).support :=
      OracleComp.mem_supportWith_bind_iff.mpr ⟨z₁, hz₁,
        OracleComp.mem_supportWith_bind_iff.mpr ⟨z₂', hz₂', rfl⟩⟩
    have h12 := hT _ hmem'
    refine ⟨by omega, ?_⟩
    have hsub : T - z₁.2 - z₂'.2 = T - (z₁.2 + z₂'.2) := by omega
    have hpc : pc + c₁.size + c₂.size = pc + (c₁.size + c₂.size) := by omega
    simpa only [hsub, Code.size, Cslib.Program.Code.size, hpc] using h12.2
  | @branch_pos cond pos neg x m hc h ih =>
    refine randInWAndFair_assemble_branch le_rfl hp hT fun k hk _ => ?_
    subst hk
    change p.Contains pc (.branch cond (pc + neg.size + 2) :: neg.assemble (pc + 1) ++
      .jump (pc + neg.size + pos.size + 2) :: pos.assemble (pc + neg.size + 2)) at hp
    simp only [hc, ↓reduceIte]
    have hpos_in : p.Contains (pc + neg.size + 2) (pos.assemble (pc + neg.size + 2)) := by
      have h1 := hp.cons_tail.append_right; rw [Code.length_assemble] at h1
      have h2 := h1.cons_tail
      have heq : pc + 1 + neg.size + 1 = pc + neg.size + 2 := by omega
      rwa [heq] at h2
    refine ih hpos_in fun z hz => ?_
    have hz' := hT (z.1, z.2 + 1) (OracleComp.mem_supportWith_map_iff.mpr ⟨z, hz, rfl⟩)
    refine ⟨by omega, ?_⟩
    have hsub : k - z.2 = k + 1 - (z.2 + 1) := by omega
    have hpc : pc + neg.size + 2 + pos.size = pc + (neg.size + pos.size + 2) := by omega
    simpa only [hsub, Code.size, Cslib.Program.Code.size, hpc] using hz'.2
  | @branch_neg cond pos neg x m hc h ih =>
    refine randInWAndFair_assemble_branch (by decide) hp hT fun k hk hT2 => ?_
    subst hk
    change p.Contains pc (.branch cond (pc + neg.size + 2) :: neg.assemble (pc + 1) ++
      .jump (pc + neg.size + pos.size + 2) :: pos.assemble (pc + neg.size + 2)) at hp
    simp only [hc, ↓reduceIte]
    have hneg_in : p.Contains (pc + 1) (neg.assemble (pc + 1)) := hp.cons_tail.append_left
    have hjmp_in : p.Contains (pc + 1 + neg.size)
        (.jump (pc + neg.size + pos.size + 2) :: pos.assemble (pc + neg.size + 2)) := by
      have h1 := hp.cons_tail.append_right; rwa [Code.length_assemble] at h1
    have hjmp : p[pc + 1 + neg.size]? = some (.jump (pc + neg.size + pos.size + 2)) := hjmp_in.head
    refine ih hneg_in fun z hz => ?_
    have hz' := hT (z.1, z.2 + 2) (OracleComp.mem_supportWith_map_iff.mpr ⟨z, hz, rfl⟩)
    refine ⟨by omega, ?_⟩
    have hrem : k - z.2 = (k - z.2 - 1) + 1 := by omega
    rw [hrem]
    refine randInWAndFair_jump hjmp ?_
    have hsub : k - z.2 - 1 = k + 1 - (z.2 + 2) := by omega
    simpa only [hsub, Code.size, Cslib.Program.Code.size, Nat.add_assoc] using hz'.2

private theorem ExecRandInW.runRand_jump {w pc nextPC T : ℕ} {W : Finset ℕ}
    {c : Code .standard r} {p : Program .standard r} {x : Data r}
    {m : ProbComp (Data r × ℕ)} (h : ExecRandInW w W c x m)
    (hp : p.Contains pc (c.assemble pc)) (hj : p[pc + c.size]? = some (.jump nextPC))
    (hT : ∀ z ∈ m.support, z.2 + 1 ≤ T) :
    runRand w p T (.running ⟨pc, x⟩) = (do
      let z ← m
      runRand w p (T - (z.2 + 1)) (.running ⟨nextPC, z.1⟩)) := by
  rw [h.execRand.runRand_assemble hp fun z hz => Nat.le_of_succ_le (hT z hz)]
  refine OracleComp.bind_congr_on_support fun z hz => ?_
  have hrem : T - z.2 = T - (z.2 + 1) + 1 := by have := hT z hz; omega
  rw [hrem, runRand_succ, stepRand_jump hj, pure_bind]

private theorem ExecRandInW.randRunsInWriteSet_jump {w pc nextPC T : ℕ} {W : Finset ℕ}
    {c : Code .standard r} {p : Program .standard r} {x : Data r}
    {m : ProbComp (Data r × ℕ)} (h : ExecRandInW w W c x m)
    (hp : p.Contains pc (c.assemble pc)) (hj : p[pc + c.size]? = some (.jump nextPC))
    (hT : ∀ z ∈ m.support, z.2 + 1 ≤ T ∧
      RandInWAndFair w p W (T - (z.2 + 1)) (.running ⟨nextPC, z.1⟩)) :
    RandInWAndFair w p W T (.running ⟨pc, x⟩) := by
  refine h.randRunsInWriteSet_assemble hp fun z hz => ?_
  have hz' := hT z hz
  refine ⟨Nat.le_of_succ_le hz'.1, ?_⟩
  have hrem : T - z.2 = T - (z.2 + 1) + 1 := by omega
  rw [hrem]
  exact randInWAndFair_jump hj hz'.2

private theorem eval_bin_eq {w : ℕ} {f : BinOp} {dst i j : Fin r} {d : Data r} {v : ℕ}
    (hv : f.eval (d.regs i) (d.regs j) = v) (hfit : Fits w v) :
    (Op.bin f dst i j).eval w d = some (d.set dst v) :=
  Op.eval_alu_eq_some.mpr ⟨v, congrArg some hv, hfit, rfl⟩

private theorem exec_bin {w : ℕ} {W : Finset ℕ} {f : BinOp} {dst i j : Fin r} {d : Data r} {v : ℕ}
    (hv : f.eval (d.regs i) (d.regs j) = v) (hfit : Fits w v) :
    ExecRandInW w W (.op (.bin f dst i j)) d (pure (d.set dst v, 1)) :=
  .op (eval_bin_eq hv hfit) (by simp [Op.bin, Op.probes, Probe.writes])

private theorem eval_unifFin_one_map {α : Type} (f : ℕ → α) :
    ((fun k : Fin 2 => f k.val) <$> ProbComp.unifFin 1).eval =
      fairCoin.map fun b : Bool => f b.toNat := by
  rw [ProbComp.eval_map, ProbComp.eval_unifFin]
  ext a
  simp only [PMF.map_apply, tsum_fintype, fairCoin, PMF.uniformOfFintype_apply,
    Fintype.card_fin, Fintype.card_bool, Fin.sum_univ_two, Fintype.sum_bool,
    Fin.val_zero, Fin.val_one, Bool.toNat_false, Bool.toNat_true]
  exact add_comm _ _

private theorem fairCoin_bind_fairCoin {α : Type*} (f : Bool → Bool → α) :
    (fairCoin.bind fun b => fairCoin.map fun b' => f b b') =
      fairCoinPair.map fun bb => f bb.1 bb.2 := by
  ext a
  simp only [PMF.bind_apply, PMF.map_apply, tsum_fintype, fairCoin_apply, fairCoinPair_apply,
    Fintype.sum_prod_type, Fintype.sum_bool]
  have h4 : (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ = (4 : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num
  simp only [mul_add, mul_ite, mul_zero, h4]

end RandBlock

/-! ### Section 3: Machine-checked van Melkebeek–Watson word-RAM compiler (`compileVMW`) -/

section VMWCompiler

variable {r : ℕ}

private def regOrig (i : Fin r) : Fin (r + 12) := Fin.castAdd 12 i
private def rOne (r : ℕ) : Fin (r + 12) := ⟨r + 0, by omega⟩
private def rBase1 (r : ℕ) : Fin (r + 12) := ⟨r + 1, by omega⟩
private def rBase2 (r : ℕ) : Fin (r + 12) := ⟨r + 2, by omega⟩
private def rSign (r : ℕ) : Fin (r + 12) := ⟨r + 3, by omega⟩
private def rAlive (r : ℕ) : Fin (r + 12) := ⟨r + 4, by omega⟩
private def rDiff (r : ℕ) : Fin (r + 12) := ⟨r + 5, by omega⟩
private def rTmp0 (r : ℕ) : Fin (r + 12) := ⟨r + 6, by omega⟩
private def rTmp1 (r : ℕ) : Fin (r + 12) := ⟨r + 7, by omega⟩
private def rTmp2 (r : ℕ) : Fin (r + 12) := ⟨r + 8, by omega⟩
private def rTmp3 (r : ℕ) : Fin (r + 12) := ⟨r + 9, by omega⟩
private def rTmp4 (r : ℕ) : Fin (r + 12) := ⟨r + 10, by omega⟩
private def rTmp5 (r : ℕ) : Fin (r + 12) := ⟨r + 11, by omega⟩

private theorem reg_ne {i j : Fin (r + 12)} (h : i.val ≠ j.val) : i ≠ j :=
  fun heq => h (congrArg Fin.val heq)

private theorem set_regs_of_val_ne {d : Data (r + 12)} {dst src : Fin (r + 12)} {v : ℕ}
    (h : src.val ≠ dst.val) : (d.set dst v).regs src = d.regs src := by
  simpa [Data.set] using Function.update_of_ne (reg_ne h) v d.regs

private theorem set_regs_ne (src dst : Fin (r + 12)) {d : Data (r + 12)} {v : ℕ}
    (h : src.val ≠ dst.val := by
      simp only [regOrig, rOne, rBase1, rBase2, rSign, rAlive, rDiff,
        rTmp0, rTmp1, rTmp2, rTmp3, rTmp4, rTmp5, Fin.val_castAdd]; omega) :
    (d.set dst v).regs src = d.regs src :=
  set_regs_of_val_ne h

private def noopCode (r : ℕ) : Code .standard (r + 12) :=
  .op (.copy (rOne r) (rOne r))

private def seqCodes (r : ℕ) : List (Code .standard (r + 12)) → Code .standard (r + 12)
  | [] => noopCode r
  | [c] => c
  | c :: cs => .seq c (seqCodes r cs)

private def updateBitCode (r : ℕ) : Code .standard (r + 12) :=
  seqCodes r
    [ .op (.store (rTmp4 r) (rTmp2 r)),
      .op (.store (rTmp5 r) (rTmp3 r)),
      .op (.bin .xor (rTmp0 r) (rTmp0 r) (rTmp1 r)),
      .op (.bin .xor (rTmp2 r) (rTmp2 r) (rTmp3 r)),
      .op (.bin .sub (rDiff r) (rDiff r) (rTmp0 r)),
      .op (.bin .add (rDiff r) (rDiff r) (rTmp2 r)) ]

private def hadamardBody (t : Fin r) : Code .standard (r + 12) :=
  seqCodes r
    [ .op (.bin .add (rTmp4 r) (rBase1 r) (regOrig t)),
      .op (.bin .add (rTmp5 r) (rBase2 r) (regOrig t)),
      .op (.load (rTmp0 r) (rTmp4 r)),
      .op (.load (rTmp1 r) (rTmp5 r)),
      .rand (rTmp2 r) (rOne r),
      .rand (rTmp3 r) (rOne r),
      .op (.bin .and (rTmp4 r) (rTmp0 r) (rTmp2 r)),
      .op (.bin .xor (rSign r) (rSign r) (rTmp4 r)),
      .op (.bin .and (rTmp4 r) (rTmp1 r) (rTmp3 r)),
      .op (.bin .xor (rSign r) (rSign r) (rTmp4 r)),
      .op (.bin .add (rTmp4 r) (rBase1 r) (regOrig t)),
      updateBitCode r ]

private def notBody (t : Fin r) : Code .standard (r + 12) :=
  seqCodes r
    [ .op (.bin .add (rTmp4 r) (rBase1 r) (regOrig t)),
      .op (.bin .add (rTmp5 r) (rBase2 r) (regOrig t)),
      .op (.load (rTmp0 r) (rTmp4 r)),
      .op (.load (rTmp1 r) (rTmp5 r)),
      .op (.bin .xor (rTmp2 r) (rTmp0 r) (rOne r)),
      .op (.bin .xor (rTmp3 r) (rTmp1 r) (rOne r)),
      updateBitCode r ]

private def cnotBody (c t : Fin r) : Code .standard (r + 12) :=
  seqCodes r
    [ .op (.bin .add (rTmp4 r) (rBase1 r) (regOrig c)),
      .op (.bin .add (rTmp5 r) (rBase2 r) (regOrig c)),
      .op (.load (rTmp2 r) (rTmp4 r)),
      .op (.load (rTmp3 r) (rTmp5 r)),
      .op (.bin .add (rTmp4 r) (rBase1 r) (regOrig t)),
      .op (.bin .add (rTmp5 r) (rBase2 r) (regOrig t)),
      .op (.load (rTmp0 r) (rTmp4 r)),
      .op (.load (rTmp1 r) (rTmp5 r)),
      .op (.bin .xor (rTmp2 r) (rTmp0 r) (rTmp2 r)),
      .op (.bin .xor (rTmp3 r) (rTmp1 r) (rTmp3 r)),
      updateBitCode r ]

private def toffoliBody (c₁ c₂ t : Fin r) : Code .standard (r + 12) :=
  seqCodes r
    [ .op (.bin .add (rTmp4 r) (rBase1 r) (regOrig c₁)),
      .op (.bin .add (rTmp5 r) (rBase2 r) (regOrig c₁)),
      .op (.load (rTmp2 r) (rTmp4 r)),
      .op (.load (rTmp3 r) (rTmp5 r)),
      .op (.bin .add (rTmp4 r) (rBase1 r) (regOrig c₂)),
      .op (.bin .add (rTmp5 r) (rBase2 r) (regOrig c₂)),
      .op (.load (rTmp0 r) (rTmp4 r)),
      .op (.load (rTmp1 r) (rTmp5 r)),
      .op (.bin .and (rTmp2 r) (rTmp2 r) (rTmp0 r)),
      .op (.bin .and (rTmp3 r) (rTmp3 r) (rTmp1 r)),
      .op (.bin .add (rTmp4 r) (rBase1 r) (regOrig t)),
      .op (.bin .add (rTmp5 r) (rBase2 r) (regOrig t)),
      .op (.load (rTmp0 r) (rTmp4 r)),
      .op (.load (rTmp1 r) (rTmp5 r)),
      .op (.bin .xor (rTmp2 r) (rTmp0 r) (rTmp2 r)),
      .op (.bin .xor (rTmp3 r) (rTmp1 r) (rTmp3 r)),
      updateBitCode r ]

private def measureBody (t : Fin r) : Code .standard (r + 12) :=
  seqCodes r
    [ .op (.bin .add (rTmp4 r) (rBase1 r) (regOrig t)),
      .op (.bin .add (rTmp5 r) (rBase2 r) (regOrig t)),
      .op (.load (rTmp0 r) (rTmp4 r)),
      .op (.load (rTmp1 r) (rTmp5 r)),
      .branch (.eq (rTmp0 r) (rTmp1 r)) (noopCode r) (.op (.const (rAlive r) 0)) ]

private def resetBody (t : Fin r) : Code .standard (r + 12) :=
  seqCodes r
    [ .op (.bin .add (rTmp4 r) (rBase1 r) (regOrig t)),
      .op (.bin .add (rTmp5 r) (rBase2 r) (regOrig t)),
      .op (.load (rTmp0 r) (rTmp4 r)),
      .op (.load (rTmp1 r) (rTmp5 r)),
      .branch (.eq (rTmp0 r) (rTmp1 r))
        (seqCodes r [.op (.const (rTmp2 r) 0), .op (.const (rTmp3 r) 0), updateBitCode r])
        (.op (.const (rAlive r) 0)) ]

private def condNotBody (c t : Fin r) : Code .standard (r + 12) :=
  seqCodes r
    [ .op (.bin .add (rTmp4 r) (rBase1 r) (regOrig c)),
      .op (.bin .add (rTmp5 r) (rBase2 r) (regOrig c)),
      .op (.load (rTmp2 r) (rTmp4 r)),
      .op (.load (rTmp3 r) (rTmp5 r)),
      .branch (.eq (rTmp2 r) (rTmp3 r))
        (seqCodes r
          [ .op (.bin .add (rTmp4 r) (rBase1 r) (regOrig t)),
            .op (.bin .add (rTmp5 r) (rBase2 r) (regOrig t)),
            .op (.load (rTmp0 r) (rTmp4 r)),
            .op (.load (rTmp1 r) (rTmp5 r)),
            .op (.bin .xor (rTmp2 r) (rTmp0 r) (rTmp2 r)),
            .op (.bin .xor (rTmp3 r) (rTmp1 r) (rTmp3 r)),
            updateBitCode r ])
        (.op (.const (rAlive r) 0)) ]

private def condHadamardBody (c t : Fin r) : Code .standard (r + 12) :=
  seqCodes r
    [ .op (.bin .add (rTmp4 r) (rBase1 r) (regOrig c)),
      .op (.bin .add (rTmp5 r) (rBase2 r) (regOrig c)),
      .op (.load (rTmp2 r) (rTmp4 r)),
      .op (.load (rTmp3 r) (rTmp5 r)),
      .branch (.eq (rTmp2 r) (rTmp3 r))
        (.branch (.eq (rTmp2 r) (rOne r))
          (hadamardBody t)
          (seqCodes r
            [ .rand (rTmp0 r) (rOne r),
              .branch (.eq (rTmp0 r) (rOne r)) (.op (.const (rAlive r) 0)) (noopCode r) ]))
        (.op (.const (rAlive r) 0)) ]

private def qopBranch0Code : QuantumRegOp r → Code .standard (r + 12)
  | .hadamard t => .branch (.eq (rAlive r) (rOne r)) (hadamardBody t) (noopCode r)
  | .not t => .branch (.eq (rAlive r) (rOne r)) (notBody t) (noopCode r)
  | .cnot c t => .branch (.eq (rAlive r) (rOne r)) (cnotBody c t) (noopCode r)
  | .toffoli c₁ c₂ t => .branch (.eq (rAlive r) (rOne r)) (toffoliBody c₁ c₂ t) (noopCode r)
  | .measure t => .branch (.eq (rAlive r) (rOne r)) (measureBody t) (noopCode r)
  | .reset t => .branch (.eq (rAlive r) (rOne r)) (resetBody t) (noopCode r)
  | .condNot c t => .branch (.eq (rAlive r) (rOne r)) (condNotBody c t) (noopCode r)
  | .condHadamard c t => .branch (.eq (rAlive r) (rOne r)) (condHadamardBody c t) (noopCode r)

private def branch1FlipCode (r : ℕ) : Code .standard (r + 12) :=
  .branch (.eq (rAlive r) (rOne r))
    (seqCodes r
      [ .rand (rTmp0 r) (rOne r),
        .branch (.eq (rTmp0 r) (rOne r)) (.op (.const (rAlive r) 0)) (noopCode r) ])
    (noopCode r)

private def liftClassicalOp (o : Op .standard r) : Code .standard (r + 12) :=
  match o with
  | .const d v => .op (.const (regOrig d) v)
  | .copy d s => .op (.copy (regOrig d) (regOrig s))
  | .alu (.bin f) d args => .op (.alu (.bin f) (regOrig d) (fun k => regOrig (args k)))
  | .alu .width d _ =>
    seqCodes r
      [ .op (.width (rTmp0 r)),
        .op (.const (rTmp1 r) 2),
        .op (.bin .sub (regOrig d) (rTmp0 r) (rTmp1 r)) ]
  | .load d a => .op (.load (regOrig d) (regOrig a))
  | .store a s => .op (.store (regOrig a) (regOrig s))

private def liftCond12 : Cond r → Cond (r + 12)
  | .eq i j => .eq (regOrig i) (regOrig j)
  | .lt i j => .lt (regOrig i) (regOrig j)

private def setupCode (r : ℕ) : Code .standard (r + 12) :=
  seqCodes r
    [ .op (.const (rOne r) 1),
      .op (.width (rTmp0 r)),
      .op (.bin .sub (rTmp1 r) (rTmp0 r) (rOne r)),
      .op (.bin .shiftLeft (rBase1 r) (rOne r) (rTmp1 r)),
      .op (.bin .sub (rTmp1 r) (rTmp1 r) (rOne r)),
      .op (.bin .shiftLeft (rTmp2 r) (rOne r) (rTmp1 r)),
      .op (.bin .add (rBase2 r) (rBase1 r) (rTmp2 r)),
      .op (.const (rSign r) 0),
      .op (.const (rAlive r) 1),
      .op (.const (rDiff r) 0),
      .rand (rTmp0 r) (rOne r) ]

private def final0Code (r : ℕ) : Code .standard (r + 12) :=
  seqCodes r
    [ .op (.load (rTmp0 r) (rBase1 r)),
      .op (.const (rTmp1 r) 0),
      .branch (.eq (rAlive r) (rOne r))
        (.branch (.eq (rDiff r) (rTmp1 r))
          (.branch (.eq (rTmp0 r) (rOne r))
            (.op (.bin .xor (rTmp2 r) (rSign r) (rOne r)))
            (.rand (rTmp2 r) (rOne r)))
          (.rand (rTmp2 r) (rOne r)))
        (.rand (rTmp2 r) (rOne r)) ]

private def final1Code (r : ℕ) : Code .standard (r + 12) :=
  seqCodes r
    [ .op (.const (rTmp1 r) 0),
      .branch (.eq (rAlive r) (rOne r))
        (seqCodes r
          [ .rand (rTmp0 r) (rOne r),
            .branch (.eq (rTmp0 r) (rTmp1 r))
              (.op (.const (rTmp2 r) 0))
              (.rand (rTmp2 r) (rOne r)) ])
        (.rand (rTmp2 r) (rOne r)) ]

private abbrev stride0 : ℕ := 40
private abbrev stride1 : ℕ := 12

private theorem qopBranch0Code_size_le (qo : QuantumRegOp r) :
    (qopBranch0Code qo).size + 1 ≤ stride0 := by
  cases qo <;>
    simp only [qopBranch0Code, hadamardBody, notBody, cnotBody, toffoliBody, measureBody,
      resetBody, condNotBody, condHadamardBody, updateBitCode, seqCodes, noopCode, Code.size,
      Cslib.Program.Code.size, stride0] <;> omega

private theorem liftClassicalOp_size_le (o : Op .standard r) :
    (liftClassicalOp o).size + 1 ≤ stride1 := by
  cases o with
  | alu f _ _ =>
    cases f <;> simp only [liftClassicalOp, seqCodes, Code.size, Cslib.Program.Code.size,
      stride1] <;> omega
  | _ => simp only [liftClassicalOp, Code.size, Cslib.Program.Code.size, stride1]; omega

private theorem branch1FlipCode_size_le : (branch1FlipCode r).size + 1 ≤ stride1 := by
  simp only [branch1FlipCode, seqCodes, noopCode, Code.size, Cslib.Program.Code.size, stride1]
  omega

private theorem setupCode_size : (setupCode r).size = 11 := by
  simp [setupCode, seqCodes, Code.size]
private theorem final0Code_size : (final0Code r).size = 12 := by
  simp [final0Code, seqCodes, Code.size]
private theorem final1Code_size : (final1Code r).size = 9 := by
  simp [final1Code, seqCodes, Code.size]

private def padTo (stride : ℕ) (ins : Program .standard (r + 12)) :
    Program .standard (r + 12) :=
  ins ++ List.replicate (stride - ins.length) (.halt (rTmp2 r))

private theorem length_padTo {stride : ℕ} {ins : Program .standard (r + 12)}
    (h : ins.length ≤ stride) : (padTo stride ins).length = stride := by
  simp [padTo, h]

private def compileBlock0 (base finalPC idx : ℕ) :
    QuantumInstr .standard r → Program .standard (r + 12)
  | .op o =>
    let pc := base + stride0 * idx
    padTo stride0 ((liftClassicalOp o).assemble pc ++ [.jump (base + stride0 * (idx + 1))])
  | .jump target => padTo stride0 [.jump (base + stride0 * target)]
  | .branch cond target =>
    padTo stride0 [.branch (liftCond12 cond) (base + stride0 * target),
      .jump (base + stride0 * (idx + 1))]
  | .halt => padTo stride0 [.jump finalPC]
  | .qop qo =>
    let pc := base + stride0 * idx
    padTo stride0 ((qopBranch0Code qo).assemble pc ++ [.jump (base + stride0 * (idx + 1))])

private def compileBlock1 (base finalPC idx : ℕ) :
    QuantumInstr .standard r → Program .standard (r + 12)
  | .op o =>
    let pc := base + stride1 * idx
    padTo stride1 ((liftClassicalOp o).assemble pc ++ [.jump (base + stride1 * (idx + 1))])
  | .jump target => padTo stride1 [.jump (base + stride1 * target)]
  | .branch cond target =>
    padTo stride1 [.branch (liftCond12 cond) (base + stride1 * target),
      .jump (base + stride1 * (idx + 1))]
  | .halt => padTo stride1 [.jump finalPC]
  | .qop qo =>
    let pc := base + stride1 * idx
    match qo with
    | .hadamard _ | .condHadamard _ _ =>
      padTo stride1 ((branch1FlipCode r).assemble pc ++ [.jump (base + stride1 * (idx + 1))])
    | _ => padTo stride1 [.jump (base + stride1 * (idx + 1))]

private theorem length_compileBlock0 (base finalPC idx : ℕ) (ins : QuantumInstr .standard r) :
    (compileBlock0 base finalPC idx ins).length = stride0 := by
  cases ins with
  | op o =>
    refine length_padTo ?_
    simp only [List.length_append, Code.length_assemble, List.length_singleton]
    have := liftClassicalOp_size_le o
    simp only [stride1, stride0] at this ⊢; omega
  | jump _ | branch _ _ | halt => exact length_padTo (by simp [stride0])
  | qop qo =>
    refine length_padTo ?_
    simp only [List.length_append, Code.length_assemble, List.length_singleton]
    exact qopBranch0Code_size_le qo

private theorem length_compileBlock1 (base finalPC idx : ℕ) (ins : QuantumInstr .standard r) :
    (compileBlock1 base finalPC idx ins).length = stride1 := by
  cases ins with
  | op o =>
    refine length_padTo ?_
    simp only [List.length_append, Code.length_assemble, List.length_singleton]
    exact liftClassicalOp_size_le o
  | jump _ | branch _ _ | halt => exact length_padTo (by simp [stride1])
  | qop qo =>
    cases qo <;> dsimp only [compileBlock1]
    all_goals
      refine length_padTo ?_
      simp only [List.length_append, Code.length_assemble, List.length_singleton]
      first | exact branch1FlipCode_size_le | simp [stride1]

private def b0Start : ℕ := 13
private def b0Final (L : ℕ) : ℕ := b0Start + stride0 * L
private def b1Start (L : ℕ) : ℕ := b0Final L + 13
private def b1Final (L : ℕ) : ℕ := b1Start L + stride1 * L

private def compileIndexed (f : ℕ → QuantumInstr .standard r → Program .standard (r + 12)) :
    ℕ → QuantumProgram .standard r → Program .standard (r + 12)
  | _, [] => []
  | idx, ins :: rest => f idx ins ++ compileIndexed f (idx + 1) rest

private def vmwSetup (r L : ℕ) : Program .standard (r + 12) :=
  (setupCode r).assemble 0 ++
    [Instr.branch (.eq (rTmp0 r) (rOne r)) (b1Start L), Instr.jump b0Start]

private def vmwFin0 (r L : ℕ) : Program .standard (r + 12) :=
  (final0Code r).assemble (b0Final L) ++ [Instr.halt (rTmp2 r)]

private def vmwFin1 (r L : ℕ) : Program .standard (r + 12) :=
  (final1Code r).assemble (b1Final L) ++ [Instr.halt (rTmp2 r)]

private def compileVMW (Q : QuantumProgram .standard r) : Program .standard (r + 12) :=
  let L := Q.length
  vmwSetup r L ++ compileIndexed (compileBlock0 b0Start (b0Final L)) 0 Q ++
    vmwFin0 r L ++ compileIndexed (compileBlock1 (b1Start L) (b1Final L)) 0 Q ++ vmwFin1 r L

private theorem length_compileIndexed {stride : ℕ}
    {f : ℕ → QuantumInstr .standard r → Program .standard (r + 12)}
    (hf : ∀ idx ins, (f idx ins).length = stride) (start : ℕ) (Q : QuantumProgram .standard r) :
    (compileIndexed f start Q).length = stride * Q.length := by
  induction Q generalizing start with
  | nil => simp [compileIndexed]
  | cons ins rest ih =>
    simp only [compileIndexed, List.length_append, hf, ih, List.length_cons]
    ring

private theorem contains_compileIndexed {stride : ℕ}
    {f : ℕ → QuantumInstr .standard r → Program .standard (r + 12)}
    (hf : ∀ idx ins, (f idx ins).length = stride) (start idx : ℕ)
    (Q : QuantumProgram .standard r) {ins : QuantumInstr .standard r} (hget : Q[idx]? = some ins) :
    (compileIndexed f start Q).Contains (stride * idx) (f (start + idx) ins) := by
  induction Q generalizing start idx with
  | nil => simp at hget
  | cons a rest ih =>
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      exact ⟨[], compileIndexed f (start + 1) rest, by simp [compileIndexed], by simp⟩
    | succ idx =>
      simp only [List.getElem?_cons_succ] at hget
      obtain ⟨pre, post, hrest, hlen⟩ := ih (start + 1) idx hget
      refine ⟨f start a ++ pre, post, ?_, ?_⟩
      · simp only [compileIndexed, hrest, List.append_assoc,
          show start + 1 + idx = start + (idx + 1) by omega]
      · simp only [List.length_append, hf, hlen]; ring

private theorem contains_prepend {p₁ p₂ q : Program .standard (r + 12)} {base : ℕ}
    (h : p₂.Contains base q) : (p₁ ++ p₂).Contains (p₁.length + base) q := by
  obtain ⟨pre, post, rfl, rfl⟩ := h
  exact ⟨p₁ ++ pre, post, by simp [List.append_assoc], by simp⟩

private theorem contains_append {p₁ p₂ q : Program .standard (r + 12)} {base : ℕ}
    (h : p₁.Contains base q) : (p₁ ++ p₂).Contains base q := by
  obtain ⟨pre, post, rfl, rfl⟩ := h
  exact ⟨pre, post ++ p₂, by simp [List.append_assoc], rfl⟩

private theorem length_vmwSetup (r L : ℕ) : (vmwSetup r L).length = b0Start := by
  simp [vmwSetup, b0Start, Code.length_assemble, setupCode_size]

private theorem length_vmwFin0 (r L : ℕ) : (vmwFin0 r L).length = 13 := by
  simp [vmwFin0, Code.length_assemble, final0Code_size]

private theorem compileVMW_contains_setup (Q : QuantumProgram .standard r) :
    (compileVMW Q).Contains 0 (vmwSetup r Q.length) := by
  unfold compileVMW
  exact contains_append (contains_append (contains_append (contains_append
    (Program.Contains.self _))))

private theorem compileVMW_contains_block0 (Q : QuantumProgram .standard r) {idx : ℕ}
    {ins : QuantumInstr .standard r} (hget : Q[idx]? = some ins) :
    (compileVMW Q).Contains (b0Start + stride0 * idx)
      (compileBlock0 b0Start (b0Final Q.length) idx ins) := by
  unfold compileVMW
  have h1 := contains_compileIndexed (length_compileBlock0 b0Start (b0Final Q.length)) 0 idx Q hget
  rw [Nat.zero_add] at h1
  have h2 := contains_prepend (p₁ := vmwSetup r Q.length) h1
  rw [length_vmwSetup] at h2
  exact contains_append (contains_append (contains_append h2))

private theorem compileVMW_contains_fin0 (Q : QuantumProgram .standard r) :
    (compileVMW Q).Contains (b0Final Q.length) (vmwFin0 r Q.length) := by
  unfold compileVMW
  have hpre : (vmwSetup r Q.length ++
      compileIndexed (compileBlock0 b0Start (b0Final Q.length)) 0 Q).length = b0Final Q.length := by
    rw [List.length_append, length_vmwSetup,
      length_compileIndexed (length_compileBlock0 b0Start (b0Final Q.length)), b0Final]
  have h1 := contains_prepend (p₁ := vmwSetup r Q.length ++
      compileIndexed (compileBlock0 b0Start (b0Final Q.length)) 0 Q)
    (Program.Contains.self (vmwFin0 r Q.length))
  have h1' : (vmwSetup r Q.length ++
      compileIndexed (compileBlock0 b0Start (b0Final Q.length)) 0 Q ++
      vmwFin0 r Q.length).Contains (b0Final Q.length) (vmwFin0 r Q.length) := by
    simpa only [hpre, Nat.add_zero] using h1
  exact contains_append (contains_append h1')

private theorem compileVMW_contains_block1 (Q : QuantumProgram .standard r) {idx : ℕ}
    {ins : QuantumInstr .standard r} (hget : Q[idx]? = some ins) :
    (compileVMW Q).Contains (b1Start Q.length + stride1 * idx)
      (compileBlock1 (b1Start Q.length) (b1Final Q.length) idx ins) := by
  unfold compileVMW
  have hpre : (vmwSetup r Q.length ++
      compileIndexed (compileBlock0 b0Start (b0Final Q.length)) 0 Q ++
      vmwFin0 r Q.length).length = b1Start Q.length := by
    rw [List.length_append, List.length_append, length_vmwSetup, length_vmwFin0,
      length_compileIndexed (length_compileBlock0 b0Start (b0Final Q.length)), b1Start, b0Final]
  have h1 := contains_compileIndexed (length_compileBlock1 (b1Start Q.length) (b1Final Q.length))
    0 idx Q hget
  rw [Nat.zero_add] at h1
  have h2 := contains_prepend (p₁ := vmwSetup r Q.length ++
      compileIndexed (compileBlock0 b0Start (b0Final Q.length)) 0 Q ++ vmwFin0 r Q.length) h1
  rw [hpre] at h2
  exact contains_append h2

private theorem compileVMW_contains_fin1 (Q : QuantumProgram .standard r) :
    (compileVMW Q).Contains (b1Final Q.length) (vmwFin1 r Q.length) := by
  unfold compileVMW
  have hpre : (vmwSetup r Q.length ++
      compileIndexed (compileBlock0 b0Start (b0Final Q.length)) 0 Q ++
      vmwFin0 r Q.length ++
      compileIndexed (compileBlock1 (b1Start Q.length) (b1Final Q.length)) 0 Q).length =
      b1Final Q.length := by
    rw [List.length_append, List.length_append, List.length_append, length_vmwSetup, length_vmwFin0,
      length_compileIndexed (length_compileBlock0 b0Start (b0Final Q.length)),
      length_compileIndexed (length_compileBlock1 (b1Start Q.length) (b1Final Q.length)),
      b1Final, b1Start, b0Final]
  have h1 := contains_prepend (p₁ := vmwSetup r Q.length ++
      compileIndexed (compileBlock0 b0Start (b0Final Q.length)) 0 Q ++
      vmwFin0 r Q.length ++
      compileIndexed (compileBlock1 (b1Start Q.length) (b1Final Q.length)) 0 Q)
    (Program.Contains.self (vmwFin1 r Q.length))
  simpa only [hpre, Nat.add_zero] using h1

/-! ### Simulation invariants and compact update lemmas -/

private def vmwWriteSet (w q : ℕ) (W : Finset ℕ) : Finset ℕ :=
  W ∪ (Finset.range q).image (2 ^ (w - 1) + ·) ∪
    (Finset.range q).image (2 ^ (w - 1) + 2 ^ (w - 2) + ·)

private theorem card_vmwWriteSet_le (w q : ℕ) (W : Finset ℕ) :
    (vmwWriteSet w q W).card ≤ W.card + 2 * q := by
  unfold vmwWriteSet
  have h1 := Finset.card_union_le
    (W ∪ (Finset.range q).image (2 ^ (w - 1) + ·))
    ((Finset.range q).image (2 ^ (w - 1) + 2 ^ (w - 2) + ·))
  have h2 := Finset.card_union_le W ((Finset.range q).image (2 ^ (w - 1) + ·))
  have h3 : ((Finset.range q).image (2 ^ (w - 1) + ·)).card ≤ q :=
    (Finset.card_image_le).trans (by rw [Finset.card_range])
  have h4 : ((Finset.range q).image (2 ^ (w - 1) + 2 ^ (w - 2) + ·)).card ≤ q :=
    (Finset.card_image_le).trans (by rw [Finset.card_range])
  omega

private structure SimInv0 (w q : ℕ) (d_cl : Data r) (st : PairState q) (d : Data (r + 12)) :
    Prop where
  regs_orig : ∀ i : Fin r, d.regs (regOrig i) = d_cl.regs i
  mem_low : ∀ a < 2 ^ (w - 2), d.mem a = d_cl.mem a
  reg_one : d.regs (rOne r) = 1
  reg_base1 : d.regs (rBase1 r) = 2 ^ (w - 1)
  reg_base2 : d.regs (rBase2 r) = 2 ^ (w - 1) + 2 ^ (w - 2)
  pair_match :
    match st with
    | .dead => d.regs (rAlive r) = 0
    | .alive x x' σ =>
      d.regs (rAlive r) = 1 ∧
      d.regs (rSign r) = σ.toNat ∧
      (∀ j : Fin q, j.val < 2 ^ (w - 2) →
        d.mem (2 ^ (w - 1) + j.val) = (x j).toNat ∧
        d.mem (2 ^ (w - 1) + 2 ^ (w - 2) + j.val) = (x' j).toNat) ∧
      (∀ j : Fin q, 2 ^ (w - 2) ≤ j.val → x j = false ∧ x' j = false) ∧
      d.regs (rDiff r) = (Finset.univ.filter fun j : Fin q => x j ≠ x' j).card

private structure SimInv1 (w : ℕ) (d_cl : Data r) (alive : Bool) (d : Data (r + 12)) : Prop where
  regs_orig : ∀ i : Fin r, d.regs (regOrig i) = d_cl.regs i
  mem_low : ∀ a < 2 ^ (w - 2), d.mem a = d_cl.mem a
  reg_one : d.regs (rOne r) = 1
  reg_alive : d.regs (rAlive r) = alive.toNat

/-- Writing any scratch register `t` with `r + 6 ≤ t.val` preserves `SimInv0`. -/
private theorem SimInv0.set_tmp {w q : ℕ} {d_cl : Data r} {st : PairState q} {d : Data (r + 12)}
    (hinv : SimInv0 w q d_cl st d) {t : Fin (r + 12)} (ht : r + 6 ≤ t.val) (v : ℕ) :
    SimInv0 w q d_cl st (d.set t v) := by
  refine ⟨fun i => by rw [set_regs_of_val_ne (by simp [regOrig]; omega), hinv.regs_orig i],
    hinv.mem_low,
    by rw [set_regs_of_val_ne (by simp [rOne]; omega), hinv.reg_one],
    by rw [set_regs_of_val_ne (by simp [rBase1]; omega), hinv.reg_base1],
    by rw [set_regs_of_val_ne (by simp [rBase2]; omega), hinv.reg_base2], ?_⟩
  cases st with
  | dead => rw [set_regs_of_val_ne (by simp [rAlive]; omega)]; exact hinv.pair_match
  | alive x x' σ =>
    exact ⟨by rw [set_regs_of_val_ne (by simp [rAlive]; omega)]; exact hinv.pair_match.1,
      by rw [set_regs_of_val_ne (by simp [rSign]; omega)]; exact hinv.pair_match.2.1,
      hinv.pair_match.2.2.1, hinv.pair_match.2.2.2.1,
      by rw [set_regs_of_val_ne (by simp [rDiff]; omega)]; exact hinv.pair_match.2.2.2.2⟩

/-- Updating classical register `dst` simultaneously in `d_cl` and `d` preserves `SimInv0`. -/
private theorem SimInv0.set_orig {w q : ℕ} {d_cl : Data r} {st : PairState q} {d : Data (r + 12)}
    (hinv : SimInv0 w q d_cl st d) (dst : Fin r) (v : ℕ) :
    SimInv0 w q (d_cl.set dst v) st (d.set (regOrig dst) v) := by
  refine ⟨fun i => ?_, hinv.mem_low,
    by rw [set_regs_of_val_ne (by simp [rOne, regOrig]; omega), hinv.reg_one],
    by rw [set_regs_of_val_ne (by simp [rBase1, regOrig]; omega), hinv.reg_base1],
    by rw [set_regs_of_val_ne (by simp [rBase2, regOrig]; omega), hinv.reg_base2], ?_⟩
  · by_cases hi : i = dst
    · subst hi; simp [Data.set]
    · have hne : (regOrig i).val ≠ (regOrig dst).val := fun h => hi (Fin.ext h)
      rw [set_regs_of_val_ne hne, hinv.regs_orig i, Data.set_regs, Function.update_of_ne hi]
  · cases st with
    | dead => rw [set_regs_of_val_ne (by simp [rAlive, regOrig]; omega)]; exact hinv.pair_match
    | alive x x' σ =>
      exact ⟨by rw [set_regs_of_val_ne (by simp [rAlive, regOrig]; omega)]; exact hinv.pair_match.1,
        by rw [set_regs_of_val_ne (by simp [rSign, regOrig]; omega)]; exact hinv.pair_match.2.1,
        hinv.pair_match.2.2.1, hinv.pair_match.2.2.2.1,
        by rw [set_regs_of_val_ne (by simp [rDiff, regOrig]; omega)]; exact hinv.pair_match.2.2.2.2⟩

private theorem SimInv0.set_dead {w q : ℕ} {d_cl : Data r} {st : PairState q} {d : Data (r + 12)}
    (hinv : SimInv0 w q d_cl st d) : SimInv0 w q d_cl .dead (d.set (rAlive r) 0) :=
  ⟨fun i => by rw [set_regs_ne (regOrig _) (rAlive r), hinv.regs_orig i],
   hinv.mem_low,
   by rw [set_regs_ne (rOne r) (rAlive r), hinv.reg_one],
   by rw [set_regs_ne (rBase1 r) (rAlive r), hinv.reg_base1],
   by rw [set_regs_ne (rBase2 r) (rAlive r), hinv.reg_base2], by simp [Data.set]⟩

private theorem SimInv0.set_sign {w q : ℕ} {d_cl : Data r} {x x' : Fin q → Bool} {σ τ : Bool}
    {d : Data (r + 12)} (hinv : SimInv0 w q d_cl (.alive x x' σ) d) :
    SimInv0 w q d_cl (.alive x x' τ) (d.set (rSign r) τ.toNat) :=
  ⟨fun i => by rw [set_regs_ne (regOrig _) (rSign r), hinv.regs_orig i],
   hinv.mem_low,
   by rw [set_regs_ne (rOne r) (rSign r), hinv.reg_one],
   by rw [set_regs_ne (rBase1 r) (rSign r), hinv.reg_base1],
   by rw [set_regs_ne (rBase2 r) (rSign r), hinv.reg_base2],
   ⟨by rw [set_regs_ne (rAlive r) (rSign r)]; exact hinv.pair_match.1,
    by simp [Data.set], hinv.pair_match.2.2.1, hinv.pair_match.2.2.2.1,
    by rw [set_regs_ne (rDiff r) (rSign r)]; exact hinv.pair_match.2.2.2.2⟩⟩

private theorem SimInv1.set_tmp {w : ℕ} {d_cl : Data r} {alive : Bool} {d : Data (r + 12)}
    (hinv : SimInv1 w d_cl alive d) {t : Fin (r + 12)} (ht : r + 6 ≤ t.val) (v : ℕ) :
    SimInv1 w d_cl alive (d.set t v) :=
  ⟨fun i => by rw [set_regs_of_val_ne (by simp [regOrig]; omega), hinv.regs_orig i],
   hinv.mem_low,
   by rw [set_regs_of_val_ne (by simp [rOne]; omega), hinv.reg_one],
   by rw [set_regs_of_val_ne (by simp [rAlive]; omega), hinv.reg_alive]⟩

private theorem SimInv1.set_orig {w : ℕ} {d_cl : Data r} {alive : Bool} {d : Data (r + 12)}
    (hinv : SimInv1 w d_cl alive d) (dst : Fin r) (v : ℕ) :
    SimInv1 w (d_cl.set dst v) alive (d.set (regOrig dst) v) := by
  refine ⟨fun i => ?_, hinv.mem_low,
    by rw [set_regs_of_val_ne (by simp [rOne, regOrig]; omega), hinv.reg_one],
    by rw [set_regs_of_val_ne (by simp [rAlive, regOrig]; omega), hinv.reg_alive]⟩
  by_cases hi : i = dst
  · subst hi; simp [Data.set]
  · rw [set_regs_of_val_ne (fun h => hi (Fin.ext h)), hinv.regs_orig i, Data.set_regs,
      Function.update_of_ne hi]

private theorem SimInv1.set_dead {w : ℕ} {d_cl : Data r} {alive : Bool} {d : Data (r + 12)}
    (hinv : SimInv1 w d_cl alive d) : SimInv1 w d_cl false (d.set (rAlive r) 0) :=
  ⟨fun i => by rw [set_regs_ne (regOrig _) (rAlive r), hinv.regs_orig i],
   hinv.mem_low,
   by rw [set_regs_ne (rOne r) (rAlive r), hinv.reg_one], by simp [Data.set]⟩

private theorem diff_update_eq {q : ℕ} (x x' : Fin q → Bool) (idx : Fin q) (a' b' : Bool) :
    ((Finset.univ.filter fun j : Fin q => x j ≠ x' j).card - (x idx ^^ x' idx).toNat) +
      (a' ^^ b').toNat =
    (Finset.univ.filter fun j : Fin q =>
      Function.update x idx a' j ≠ Function.update x' idx b' j).card := by
  let S := Finset.univ.filter fun j : Fin q => x j ≠ x' j
  let S' := Finset.univ.filter fun j : Fin q =>
    Function.update x idx a' j ≠ Function.update x' idx b' j
  have herase : S.erase idx = S'.erase idx := by
    ext j
    simp only [Finset.mem_erase, S, S', Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> rintro ⟨hne, h⟩ <;> refine ⟨hne, ?_⟩
    · simpa [Function.update_of_ne hne] using h
    · simpa [Function.update_of_ne hne] using h
  have h1 : (S.erase idx).card = S.card - (x idx ^^ x' idx).toNat := by
    by_cases hmem : idx ∈ S
    · have hne : x idx ≠ x' idx := (Finset.mem_filter.mp hmem).2
      have hxor : (x idx ^^ x' idx).toNat = 1 := by
        cases hxa : x idx <;> cases hxb : x' idx <;> simp_all
      rw [hxor, Finset.card_erase_of_mem hmem]
    · have heq : x idx = x' idx := by
        by_contra h; exact hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      rw [show (x idx ^^ x' idx).toNat = 0 by simp [heq], Nat.sub_zero,
        Finset.erase_eq_of_notMem hmem]
  have h2 : S'.card = (S'.erase idx).card + (a' ^^ b').toNat := by
    by_cases hmem : idx ∈ S'
    · have hne : a' ≠ b' := by have h := (Finset.mem_filter.mp hmem).2; simpa using h
      have hxor : (a' ^^ b').toNat = 1 := by cases a' <;> cases b' <;> simp_all
      rw [hxor, Finset.card_erase_add_one hmem]
    · have heq : a' = b' := by
        by_contra h; exact hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using h⟩)
      rw [show (a' ^^ b').toNat = 0 by simp [heq], Nat.add_zero, Finset.erase_eq_of_notMem hmem]
  rw [← h1, herase, ← h2]

private theorem card_diff_le_pow {w q : ℕ} (x x' : Fin q → Bool)
    (hhi : ∀ j : Fin q, 2 ^ (w - 2) ≤ j.val → x j = false ∧ x' j = false) :
    (Finset.univ.filter fun j : Fin q => x j ≠ x' j).card ≤ 2 ^ (w - 2) := by
  have hsub : (Finset.univ.filter fun j : Fin q => x j ≠ x' j).image Fin.val ⊆
      Finset.range (2 ^ (w - 2)) := by
    intro n hn
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hn
    rw [Finset.mem_range]
    by_contra hge
    have ⟨h1, h2⟩ := hhi j (Nat.le_of_not_lt hge)
    exact (Finset.mem_filter.mp hj).2 (h1.trans h2.symm)
  calc (Finset.univ.filter fun j : Fin q => x j ≠ x' j).card
      = ((Finset.univ.filter fun j : Fin q => x j ≠ x' j).image Fin.val).card :=
        (Finset.card_image_of_injective _ Fin.val_injective).symm
    _ ≤ (Finset.range (2 ^ (w - 2))).card := Finset.card_le_card hsub
    _ = 2 ^ (w - 2) := Finset.card_range _

private theorem two_pow_decomp {w : ℕ} (hw : 3 ≤ w) :
    2 ^ (w - 1) + 2 ^ (w - 2) + 2 ^ (w - 2) = 2 ^ w := by
  have h1 : 2 ^ w = 2 * 2 ^ (w - 1) := by
    conv_lhs => rw [show w = (w - 1) + 1 by omega, pow_succ']
  have h2 : 2 ^ (w - 1) = 2 * 2 ^ (w - 2) := by
    conv_lhs => rw [show w - 1 = (w - 2) + 1 by omega, pow_succ']
  omega

private theorem two_pow_sub_two_add_lt {w : ℕ} (hw : 3 ≤ w) :
    2 ^ (w - 1) + 2 ^ (w - 2) < 2 ^ w := by
  have hdecomp := two_pow_decomp hw
  have hpos : 0 < 2 ^ (w - 2) := Nat.two_pow_pos _
  omega

private theorem fits_of_lt_pow_sub_two {w v : ℕ} (hw : 3 ≤ w) (hv : v < 2 ^ (w - 2)) :
    Fits w v :=
  hv.trans_le (Nat.pow_le_pow_right Nat.two_pos (by omega))

private theorem fits_base1_add {w j : ℕ} (hw : 3 ≤ w) (hj : j < 2 ^ (w - 2)) :
    Fits w (2 ^ (w - 1) + j) :=
  Fits.of_le (show Fits w (2 ^ (w - 1) + 2 ^ (w - 2)) from two_pow_sub_two_add_lt hw) (by omega)

private theorem fits_base2_add {w j : ℕ} (hw : 3 ≤ w) (hj : j < 2 ^ (w - 2)) :
    Fits w (2 ^ (w - 1) + 2 ^ (w - 2) + j) :=
  Nat.lt_of_lt_of_eq (Nat.add_lt_add_left hj _) (two_pow_decomp hw)

private theorem fits_one {w : ℕ} (hw : 3 ≤ w) : Fits w 1 :=
  calc 1 < 2 ^ 1 := by decide
    _ ≤ 2 ^ w := Nat.pow_le_pow_right Nat.two_pos (by omega)

private theorem fits_two {w : ℕ} (hw : 3 ≤ w) : Fits w 2 :=
  calc 2 < 2 ^ 2 := by decide
    _ ≤ 2 ^ w := Nat.pow_le_pow_right Nat.two_pos (by omega)

private theorem bool_xor_toNat (a b : Bool) : a.toNat ^^^ b.toNat = (a ^^ b).toNat := by
  cases a <;> cases b <;> decide

private theorem exec_updateBitCode {w q : ℕ} (hw : 3 ≤ w) {W : Finset ℕ}
    {d_cl : Data r} {x x' : Fin q → Bool} {σ : Bool} {d : Data (r + 12)}
    (hinv : SimInv0 w q d_cl (.alive x x' σ) d)
    {idx : Fin q} (hidx : idx.val < 2 ^ (w - 2)) (a' b' : Bool)
    (ht0 : d.regs (rTmp0 r) = (x idx).toNat) (ht1 : d.regs (rTmp1 r) = (x' idx).toNat)
    (ht2 : d.regs (rTmp2 r) = a'.toNat) (ht3 : d.regs (rTmp3 r) = b'.toNat)
    (ht4 : d.regs (rTmp4 r) = 2 ^ (w - 1) + idx.val)
    (ht5 : d.regs (rTmp5 r) = 2 ^ (w - 1) + 2 ^ (w - 2) + idx.val) :
    ∃ d', ExecRandInW w (vmwWriteSet w q W) (updateBitCode r) d (pure (d', 6)) ∧
      SimInv0 w q d_cl (.alive (Function.update x idx a') (Function.update x' idx b') σ) d' := by
  have h1 : 2 ^ (w - 1) + idx.val ∈ vmwWriteSet w q W :=
    Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨idx.val, Finset.mem_range.mpr idx.isLt, rfl⟩))
  have h2 : 2 ^ (w - 1) + 2 ^ (w - 2) + idx.val ∈ vmwWriteSet w q W :=
    Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨idx.val, Finset.mem_range.mpr idx.isLt, rfl⟩)
  let d1 := d.write (d.regs (rTmp4 r)) (d.regs (rTmp2 r))
  let d2 := d1.write (d1.regs (rTmp5 r)) (d1.regs (rTmp3 r))
  let d3 := d2.set (rTmp0 r) (x idx ^^ x' idx).toNat
  let d4 := d3.set (rTmp2 r) (a' ^^ b').toNat
  let d5 := d4.set (rDiff r) (d.regs (rDiff r) - (x idx ^^ x' idx).toNat)
  let d6 := d5.set (rDiff r) ((d.regs (rDiff r) - (x idx ^^ x' idx).toNat) + (a' ^^ b').toNat)
  have hsub : d.regs (rDiff r) - (x idx ^^ x' idx).toNat ≤ 2 ^ (w - 2) := by
    rw [hinv.pair_match.2.2.2.2]
    exact (Nat.sub_le _ _).trans (card_diff_le_pow x x' hinv.pair_match.2.2.2.1)
  have hlt_w : Fits w (2 ^ (w - 1) + 2 ^ (w - 2)) := two_pow_sub_two_add_lt hw
  have hdiff_fit1 : Fits w (d.regs (rDiff r) - (x idx ^^ x' idx).toNat) :=
    hlt_w.of_le (hsub.trans (Nat.le_add_left _ _))
  have hdiff_fit2 : Fits w ((d.regs (rDiff r) - (x idx ^^ x' idx).toNat) + (a' ^^ b').toNat) :=
    hlt_w.of_le (by
      have := Bool.toNat_le (a' ^^ b')
      have : 1 ≤ 2 ^ (w - 1) := Nat.one_le_two_pow
      omega)
  have hs1 : ExecRandInW w (vmwWriteSet w q W) (.op (.store (rTmp4 r) (rTmp2 r)))
      d (pure (d1, 1)) :=
    .op rfl (by simp [Op.probes, Probe.writes, ht4, h1])
  have hs2 : ExecRandInW w (vmwWriteSet w q W) (.op (.store (rTmp5 r) (rTmp3 r)))
      d1 (pure (d2, 1)) :=
    .op rfl (by simp [Op.probes, Probe.writes, d1, ht5, h2])
  have hs3 : ExecRandInW w (vmwWriteSet w q W) (.op (.bin .xor (rTmp0 r) (rTmp0 r) (rTmp1 r)))
      d2 (pure (d3, 1)) :=
    exec_bin (by simp [d2, d1, ht0, ht1, bool_xor_toNat]) ((fits_one hw).of_le (Bool.toNat_le _))
  have hs4 : ExecRandInW w (vmwWriteSet w q W) (.op (.bin .xor (rTmp2 r) (rTmp2 r) (rTmp3 r)))
      d3 (pure (d4, 1)) :=
    exec_bin (by
      simp only [BinOp.eval, d3, set_regs_ne (rTmp2 r) (rTmp0 r),
        set_regs_ne (rTmp3 r) (rTmp0 r), d2, d1, Data.write_regs, ht2, ht3,
        bool_xor_toNat]) ((fits_one hw).of_le (Bool.toNat_le _))
  have hs5 : ExecRandInW w (vmwWriteSet w q W) (.op (.bin .sub (rDiff r) (rDiff r) (rTmp0 r)))
      d4 (pure (d5, 1)) :=
    exec_bin (by
      simp only [BinOp.eval, d4, set_regs_ne (rDiff r) (rTmp2 r),
        set_regs_ne (rTmp0 r) (rTmp2 r), d3, set_regs_ne (rDiff r) (rTmp0 r),
        Data.set_regs, Function.update_self, d2, d1, Data.write_regs]) hdiff_fit1
  have hs6 : ExecRandInW w (vmwWriteSet w q W) (.op (.bin .add (rDiff r) (rDiff r) (rTmp2 r)))
      d5 (pure (d6, 1)) :=
    exec_bin (by
      simp only [BinOp.eval, d5, set_regs_ne (rTmp2 r) (rDiff r), Data.set_regs,
        Function.update_self, d4]) hdiff_fit2
  refine ⟨d6, by simpa only [updateBitCode, seqCodes] using
    hs1.seq_pure_pure (hs2.seq_pure_pure (hs3.seq_pure_pure (hs4.seq_pure_pure
      (hs5.seq_pure_pure hs6)))), ?_⟩
  have hpow : 2 ^ (w - 2) ≤ 2 ^ (w - 1) := Nat.pow_le_pow_right Nat.two_pos (by omega)
  have hmem6 : d6.mem = Function.update
      (Function.update d.mem (2 ^ (w - 1) + idx.val) a'.toNat)
      (2 ^ (w - 1) + 2 ^ (w - 2) + idx.val) b'.toNat := by
    simp [d6, d5, d4, d3, d2, d1, ht2, ht3, ht4, ht5]
  have hinv4 : SimInv0 w q d_cl (.alive x x' σ) ((d.set (rTmp0 r) (x idx ^^ x' idx).toNat).set
      (rTmp2 r) (a' ^^ b').toNat) :=
    (hinv.set_tmp (t := rTmp0 r) (by simp [rTmp0]) _).set_tmp (t := rTmp2 r) (by simp [rTmp2]) _
  have hkeep : ∀ reg, reg ≠ rDiff r → d6.regs reg =
      ((d.set (rTmp0 r) (x idx ^^ x' idx).toNat).set (rTmp2 r) (a' ^^ b').toNat).regs reg :=
    fun reg hne => by simp only [d6, d5, Data.set_regs, Function.update_of_ne hne]; rfl
  refine ⟨fun i => (hkeep _ (reg_ne (by simp [regOrig, rDiff]; omega))).trans (hinv4.regs_orig i),
    fun a ha => by
      rw [hmem6, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact hinv.mem_low a ha,
    (hkeep _ (reg_ne (by simp [rOne, rDiff]))).trans hinv4.reg_one,
    (hkeep _ (reg_ne (by simp [rBase1, rDiff]))).trans hinv4.reg_base1,
    (hkeep _ (reg_ne (by simp [rBase2, rDiff]))).trans hinv4.reg_base2,
    ⟨(hkeep _ (reg_ne (by simp [rAlive, rDiff]))).trans hinv4.pair_match.1,
     (hkeep _ (reg_ne (by simp [rSign, rDiff]))).trans hinv4.pair_match.2.1,
     fun j hj => by
      rw [hmem6]
      by_cases hji : j = idx
      · subst hji
        have hpos : 0 < 2 ^ (w - 2) := Nat.two_pow_pos _
        rw [Function.update_of_ne (by omega), Function.update_self, Function.update_self]
        simp
      · have hval : j.val ≠ idx.val := fun h => hji (Fin.ext h)
        rw [Function.update_of_ne hji, Function.update_of_ne hji,
          Function.update_of_ne (by omega : 2 ^ (w - 1) + j.val ≠ _),
          Function.update_of_ne (by omega : 2 ^ (w - 1) + j.val ≠ _),
          Function.update_of_ne (by omega : 2 ^ (w - 1) + 2 ^ (w - 2) + j.val ≠ _),
          Function.update_of_ne (by omega : 2 ^ (w - 1) + 2 ^ (w - 2) + j.val ≠ _)]
        exact hinv.pair_match.2.2.1 j hj,
     fun j hj => by
      have hji : j ≠ idx := fun h => by subst h; omega
      rw [Function.update_of_ne hji, Function.update_of_ne hji]
      exact hinv.pair_match.2.2.2.1 j hj,
     by simp only [d6, Data.set_regs, Function.update_self, hinv.pair_match.2.2.2.2]
        exact diff_update_eq x x' idx a' b'⟩⟩

private theorem SimInv0.write_low {w q : ℕ} (hw : 3 ≤ w) {d_cl : Data r} {st : PairState q}
    {d : Data (r + 12)} (hinv : SimInv0 w q d_cl st d) {addr : ℕ} (hlt : addr < 2 ^ (w - 2))
    (v : ℕ) : SimInv0 w q (d_cl.write addr v) st (d.write addr v) := by
  have hpow : 2 ^ (w - 2) ≤ 2 ^ (w - 1) := Nat.pow_le_pow_right Nat.two_pos (by omega)
  refine ⟨hinv.regs_orig, fun a ha => by
      simp only [Data.write_mem]
      by_cases hae : a = addr <;> simp [hae, hinv.mem_low a ha],
    hinv.reg_one, hinv.reg_base1, hinv.reg_base2, ?_⟩
  cases st with
  | dead => exact hinv.pair_match
  | alive x x' σ =>
    refine ⟨hinv.pair_match.1, hinv.pair_match.2.1, fun j hj => ?_,
      hinv.pair_match.2.2.2.1, hinv.pair_match.2.2.2.2⟩
    simp only [Data.write_mem]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    exact hinv.pair_match.2.2.1 j hj

private theorem SimInv1.write_low {w : ℕ} {d_cl : Data r} {alive : Bool} {d : Data (r + 12)}
    (hinv : SimInv1 w d_cl alive d) (addr v : ℕ) :
    SimInv1 w (d_cl.write addr v) alive (d.write addr v) :=
  ⟨hinv.regs_orig, fun a ha => by
      simp only [Data.write_mem]
      by_cases hae : a = addr <;> simp [hae, hinv.mem_low a ha],
   hinv.reg_one, hinv.reg_alive⟩

private theorem exec_width_sub_two {w : ℕ} (hw : 3 ≤ w) {W : Finset ℕ}
    (dst : Fin r) (d : Data (r + 12)) (hfit : Fits w (w - 2)) :
    ExecRandInW w W
      (seqCodes r
        [ .op (.width (rTmp0 r)),
          .op (.const (rTmp1 r) 2),
          .op (.bin .sub (regOrig dst) (rTmp0 r) (rTmp1 r)) ]) d
      (pure (((d.set (rTmp0 r) w).set (rTmp1 r) 2).set (regOrig dst) (w - 2), 3)) := by
  let d1 := d.set (rTmp0 r) w
  let d2 := d1.set (rTmp1 r) 2
  let d3 := d2.set (regOrig dst) (w - 2)
  have hs1 : ExecRandInW w W (.op (.width (rTmp0 r))) d (pure (d1, 1)) :=
    .op (Op.eval_alu_eq_some.mpr ⟨w, rfl, Nat.lt_two_pow_self, rfl⟩)
      (by simp [Op.width, Op.probes, Probe.writes])
  have hs2 : ExecRandInW w W (.op (.const (rTmp1 r) 2)) d1 (pure (d2, 1)) :=
    .op (by simp [Op.eval, Data.put_of_fits (fits_two hw), d2])
      (by simp [Op.probes, Probe.writes])
  have hs3 : ExecRandInW w W
      (.op (.bin .sub (regOrig dst) (rTmp0 r) (rTmp1 r))) d2 (pure (d3, 1)) :=
    exec_bin (by
      simp only [BinOp.eval, d2, set_regs_ne (rTmp0 r) (rTmp1 r), d1, Data.set_regs,
        Function.update_self]) hfit
  simpa only [seqCodes] using hs1.seq_pure_pure (hs2.seq_pure_pure hs3)

private theorem exec_liftClassicalOp {w q : ℕ} (hw : 3 ≤ w) {W : Finset ℕ}
    {Inv : Data r → Data (r + 12) → Prop}
    (hregs : ∀ {dc d}, Inv dc d → ∀ i : Fin r, d.regs (regOrig i) = dc.regs i)
    (hmem : ∀ {dc d}, Inv dc d → ∀ a < 2 ^ (w - 2), d.mem a = dc.mem a)
    (hset_orig : ∀ {dc d}, Inv dc d → ∀ dst v, Inv (dc.set dst v) (d.set (regOrig dst) v))
    (hset_tmp : ∀ {dc d}, Inv dc d → ∀ {t : Fin (r + 12)}, r + 6 ≤ t.val → ∀ v, Inv dc (d.set t v))
    (hwrite : ∀ {dc d}, Inv dc d → ∀ addr v, addr < 2 ^ (w - 2) →
      Inv (dc.write addr v) (d.write addr v))
    {o : Op .standard r} {d_cl d_cl' : Data r} {d : Data (r + 12)}
    (hb : d_cl.Bounded (w - 2)) (ho : o.eval (w - 2) d_cl = some d_cl')
    (hW : Probe.writes (o.probes d_cl) ⊆ W) (hinv : Inv d_cl d) :
    ∃ (d' : Data (r + 12)) (k : ℕ),
      ExecRandInW w (vmwWriteSet w q W) (liftClassicalOp o) d (pure (d', k)) ∧
      Inv d_cl' d' := by
  have hsub : W ⊆ vmwWriteSet w q W := fun a ha =>
    Finset.mem_union_left _ (Finset.mem_union_left _ ha)
  cases o with
  | const dst v =>
    obtain ⟨hv, rfl⟩ := Data.put_eq_some.mp ho
    exact ⟨d.set (regOrig dst) v, 1,
      .op (by simp [Op.eval, Data.put_of_fits (fits_of_lt_pow_sub_two hw hv)])
        (by simp [Op.probes, Probe.writes]), hset_orig hinv dst v⟩
  | copy dst src =>
    cases ho
    exact ⟨d.set (regOrig dst) (d.regs (regOrig src)), 1,
      .op rfl (by simp [Op.probes, Probe.writes]), by
        rw [hregs hinv src]; exact hset_orig hinv dst (d_cl.regs src)⟩
  | alu f dst args =>
    cases f with
    | bin bop =>
      obtain ⟨v, hv, hfit, rfl⟩ := Op.eval_alu_eq_some.mp ho
      exact ⟨d.set (regOrig dst) v, 1,
        .op (Op.eval_alu_eq_some.mpr ⟨v, by
          change StandardOp.eval w (.bin bop) (d.regs ∘ fun k => regOrig (args k)) = some v
          change StandardOp.eval (w - 2) (.bin bop) (d_cl.regs ∘ args) = some v at hv
          have hargs : (d.regs ∘ fun k => regOrig (args k)) = d_cl.regs ∘ args :=
            funext fun k => hregs hinv (args k)
          rw [hargs]; exact hv,
          fits_of_lt_pow_sub_two hw hfit, rfl⟩) (by simp [Op.probes, Probe.writes]),
        hset_orig hinv dst v⟩
    | width =>
      obtain ⟨v, hv, hfit, rfl⟩ := Op.eval_alu_eq_some.mp ho
      have hveq : v = w - 2 := (Option.some.inj hv).symm
      subst hveq
      exact ⟨_, 3, exec_width_sub_two hw dst d (fits_of_lt_pow_sub_two hw hfit),
        hset_orig (hset_tmp (hset_tmp hinv (t := rTmp0 r) (by simp [rTmp0]) w)
          (t := rTmp1 r) (by simp [rTmp1]) 2) dst (w - 2)⟩
  | load dst addr =>
    cases ho
    refine ⟨d.set (regOrig dst) (d.mem (d.regs (regOrig addr))), 1,
      .op rfl (by simp [Op.probes, Probe.writes]), ?_⟩
    rw [hregs hinv addr, hmem hinv _ (hb.1 addr)]
    exact hset_orig hinv dst (d_cl.mem (d_cl.regs addr))
  | store addr src =>
    cases ho
    refine ⟨d.write (d.regs (regOrig addr)) (d.regs (regOrig src)), 1,
      .op rfl (by
        simp only [Op.probes, Probe.writes, hregs hinv addr] at hW ⊢; exact hW.trans hsub), ?_⟩
    rw [hregs hinv addr, hregs hinv src]
    exact hwrite hinv (d_cl.regs addr) (d_cl.regs src) (hb.1 addr)

private theorem exec_liftClassicalOp_0 {w q : ℕ} (hw : 3 ≤ w) {W : Finset ℕ}
    {o : Op .standard r} {d_cl d_cl' : Data r} {st : PairState q} {d : Data (r + 12)}
    (hb : d_cl.Bounded (w - 2)) (ho : o.eval (w - 2) d_cl = some d_cl')
    (hW : Probe.writes (o.probes d_cl) ⊆ W) (hinv : SimInv0 w q d_cl st d) :
    ∃ (d' : Data (r + 12)) (k : ℕ),
      ExecRandInW w (vmwWriteSet w q W) (liftClassicalOp o) d (pure (d', k)) ∧
      SimInv0 w q d_cl' st d' :=
  exec_liftClassicalOp hw (Inv := fun dc d => SimInv0 w q dc st d)
    (fun h => h.regs_orig) (fun h => h.mem_low) (fun h => h.set_orig)
    SimInv0.set_tmp (fun h _ v hlt => h.write_low hw hlt v) hb ho hW hinv

private theorem exec_liftClassicalOp_1 {w q : ℕ} (hw : 3 ≤ w) {W : Finset ℕ}
    {o : Op .standard r} {d_cl d_cl' : Data r} {alive : Bool} {d : Data (r + 12)}
    (hb : d_cl.Bounded (w - 2)) (ho : o.eval (w - 2) d_cl = some d_cl')
    (hW : Probe.writes (o.probes d_cl) ⊆ W) (hinv : SimInv1 w d_cl alive d) :
    ∃ (d' : Data (r + 12)) (k : ℕ),
      ExecRandInW w (vmwWriteSet w q W) (liftClassicalOp o) d (pure (d', k)) ∧
      SimInv1 w d_cl' alive d' :=
  exec_liftClassicalOp hw (Inv := fun dc d => SimInv1 w dc alive d)
    (fun h => h.regs_orig) (fun h => h.mem_low) (fun h => h.set_orig)
    SimInv1.set_tmp (fun h addr v _ => h.write_low addr v) hb ho hW hinv

private theorem QuantumRunsInSpace.head_elim {w q m : ℕ} {Q : QuantumProgram .standard r}
    {W : Finset ℕ} {s t : State r} {ops : List ChannelOp}
    (h : QuantumRunsInSpace w q Q W s t ops (m + 1)) :
    ∃ u opt ops', QuantumStep w q Q W s u opt ∧
      QuantumRunsInSpace w q Q W u t ops' m ∧ ops = opt.toList ++ ops' := by
  induction m generalizing t ops with
  | zero =>
    cases h with
    | tail hr hs => cases hr; exact ⟨t, _, [], hs, .refl t, by simp⟩
  | succ m ih =>
    cases h with
    | tail hr hs =>
      obtain ⟨u, opt₁, ops₁, hstep₁, hrest₁, rfl⟩ := ih hr
      exact ⟨u, opt₁, ops₁ ++ _, hstep₁, .tail hrest₁ hs, by simp [List.append_assoc]⟩

/-- Execute `[add rTmp4 rBase1 reg, add rTmp5 rBase2 reg, load rA rTmp4, load rB rTmp5]`
followed by any continuation `tail` while preserving `SimInv0`. -/
private theorem exec_loadPair {w q : ℕ} (hw : 3 ≤ w) {W : Finset ℕ}
    {d_cl : Data r} {x x' : Fin q → Bool} {σ : Bool} {d : Data (r + 12)}
    (hinv : SimInv0 w q d_cl (.alive x x' σ) d)
    (reg : Fin r) {idx : Fin q} (hreg : d_cl.regs reg = idx.val)
    (hidx : idx.val < 2 ^ (w - 2)) (rA rB : Fin (r + 12))
    (hA : r + 6 ≤ rA.val ∧ rA.val < r + 10) (hB : r + 6 ≤ rB.val ∧ rB.val < r + 10)
    (hAB : rA.val ≠ rB.val) :
    ∃ d', (∀ {tail : Code .standard (r + 12)} {m : ProbComp (Data (r + 12) × ℕ)},
        ExecRandInW w (vmwWriteSet w q W) tail d' m →
        ExecRandInW w (vmwWriteSet w q W)
          (.seq (.op (.bin .add (rTmp4 r) (rBase1 r) (regOrig reg)))
            (.seq (.op (.bin .add (rTmp5 r) (rBase2 r) (regOrig reg)))
              (.seq (.op (.load rA (rTmp4 r)))
                (.seq (.op (.load rB (rTmp5 r))) tail)))) d
          ((fun z => (z.1, 4 + z.2)) <$> m)) ∧
      SimInv0 w q d_cl (.alive x x' σ) d' ∧
      d'.regs (rTmp4 r) = 2 ^ (w - 1) + idx.val ∧
      d'.regs (rTmp5 r) = 2 ^ (w - 1) + 2 ^ (w - 2) + idx.val ∧
      d'.regs rA = (x idx).toNat ∧ d'.regs rB = (x' idx).toNat ∧
      (∀ k, k ≠ rTmp4 r → k ≠ rTmp5 r → k ≠ rA → k ≠ rB → d'.regs k = d.regs k) := by
  let a1 := 2 ^ (w - 1) + idx.val
  let a2 := 2 ^ (w - 1) + 2 ^ (w - 2) + idx.val
  let d1 := d.set (rTmp4 r) a1
  let d2 := d1.set (rTmp5 r) a2
  let d3 := d2.set rA (d.mem a1)
  let d4 := d3.set rB (d.mem a2)
  have hs1 : ExecRandInW w (vmwWriteSet w q W)
      (.op (.bin .add (rTmp4 r) (rBase1 r) (regOrig reg))) d (pure (d1, 1)) :=
    exec_bin (by simp [hinv.reg_base1, hinv.regs_orig, hreg, a1]) (fits_base1_add hw hidx)
  have hs2 : ExecRandInW w (vmwWriteSet w q W)
      (.op (.bin .add (rTmp5 r) (rBase2 r) (regOrig reg))) d1 (pure (d2, 1)) :=
    exec_bin (by
      simp only [BinOp.eval, d1, set_regs_ne (rBase2 r) (rTmp4 r),
        set_regs_ne (regOrig reg) (rTmp4 r), hinv.reg_base2, hinv.regs_orig, hreg, a2])
      (fits_base2_add hw hidx)
  have hs3 : ExecRandInW w (vmwWriteSet w q W) (.op (.load rA (rTmp4 r))) d2 (pure (d3, 1)) :=
    .op (by
      simp only [Op.eval, d3, d2, set_regs_ne (rTmp4 r) (rTmp5 r), d1, Data.set_regs,
        Function.update_self, Data.set_mem])
      (by simp [Op.probes, Probe.writes])
  have hs4 : ExecRandInW w (vmwWriteSet w q W) (.op (.load rB (rTmp5 r))) d3 (pure (d4, 1)) :=
    .op (by
      simp only [Op.eval, d4, d3, set_regs_ne (rTmp5 r) rA (by simp [rTmp5]; omega), d2,
        Data.set_regs, Function.update_self, Data.set_mem, d1])
      (by simp [Op.probes, Probe.writes])
  have hmem_eq := hinv.pair_match.2.2.1 idx hidx
  refine ⟨d4, fun {tail m} htail => by
      have h := hs1.seq_pure (hs2.seq_pure (hs3.seq_pure (hs4.seq_pure htail)))
      simp only [Functor.map_map] at h
      have hfn : (fun z : Data (r + 12) × ℕ => (z.1, 1 + (1 + (1 + (1 + z.2))))) =
          fun z => (z.1, 4 + z.2) := by funext z; simp only [Prod.mk.injEq, true_and]; omega
      rwa [hfn] at h,
    (((hinv.set_tmp (t := rTmp4 r) (by simp [rTmp4]) _).set_tmp
      (t := rTmp5 r) (by simp [rTmp5]) _).set_tmp hA.1 _).set_tmp
      hB.1 _,
    by simp only [d4, set_regs_ne (rTmp4 r) rB (by simp [rTmp4]; omega),
      set_regs_ne (rTmp4 r) rA (by simp [rTmp4]; omega), d3, d2,
      set_regs_ne (rTmp4 r) (rTmp5 r), d1, Data.set_regs, Function.update_self, a1],
    by simp only [d4, set_regs_ne (rTmp5 r) rB (by simp [rTmp5]; omega),
      set_regs_ne (rTmp5 r) rA (by simp [rTmp5]; omega), d3, d2,
      Data.set_regs, Function.update_self, a2],
    by simp only [d4, set_regs_of_val_ne hAB, d3, Data.set_regs, Function.update_self,
      a1, hmem_eq.1],
    by simp only [d4, Data.set_regs, Function.update_self, a2, hmem_eq.2],
    fun k h1 h2 h3 h4 => by
      simp [d4, d3, d2, d1, Data.set, Function.update_of_ne h4, Function.update_of_ne h3,
        Function.update_of_ne h2, Function.update_of_ne h1]⟩

private noncomputable def extractPairState (w q : ℕ) (d : Data (r + 12)) : PairState q :=
  if d.regs (rAlive r) = 0 then .dead
  else
    .alive
      (fun j : Fin q => if j.val < 2 ^ (w - 2) then decide (d.mem (2 ^ (w - 1) + j.val) = 1)
        else false)
      (fun j : Fin q => if j.val < 2 ^ (w - 2) then
        decide (d.mem (2 ^ (w - 1) + 2 ^ (w - 2) + j.val) = 1) else false)
      (decide (d.regs (rSign r) = 1))

private theorem extractPairState_of_simInv0 {w q : ℕ} {d_cl : Data r} {st : PairState q}
    {d : Data (r + 12)} (hinv : SimInv0 w q d_cl st d) :
    extractPairState w q d = st := by
  cases st with
  | dead => simp [extractPairState, hinv.pair_match]
  | alive x x' σ =>
    have halive : d.regs (rAlive r) = 1 := hinv.pair_match.1
    have hsign : d.regs (rSign r) = σ.toNat := hinv.pair_match.2.1
    simp only [extractPairState, halive, one_ne_zero, ↓reduceIte, PairState.alive.injEq]
    refine ⟨funext fun j => ?_, funext fun j => ?_, by cases σ <;> simp [hsign]⟩
    · by_cases hj : j.val < 2 ^ (w - 2)
      · simp only [hj, ↓reduceIte, (hinv.pair_match.2.2.1 j hj).1]; cases x j <;> decide
      · simp [hj, (hinv.pair_match.2.2.2.1 j (Nat.le_of_not_lt hj)).1]
    · by_cases hj : j.val < 2 ^ (w - 2)
      · simp only [hj, ↓reduceIte, (hinv.pair_match.2.2.1 j hj).2]; cases x' j <;> decide
      · simp [hj, (hinv.pair_match.2.2.2.1 j (Nat.le_of_not_lt hj)).2]

private theorem exec_phaseXor {w q : ℕ} (hw : 3 ≤ w) {W : Finset ℕ}
    {d_cl : Data r} {x x' : Fin q → Bool} {σ : Bool} {d : Data (r + 12)}
    (hinv : SimInv0 w q d_cl (.alive x x' σ) d)
    (rA rB : Fin (r + 12)) {a b : Bool} (hA : d.regs rA = a.toNat) (hB : d.regs rB = b.toNat) :
    let d' := (d.set (rTmp4 r) (a && b).toNat).set (rSign r) (σ ^^ (a && b)).toNat
    (∀ {c : Code .standard (r + 12)} {df : Data (r + 12)} {k : ℕ},
      ExecRandInW w (vmwWriteSet w q W) c d' (pure (df, k)) →
      ExecRandInW w (vmwWriteSet w q W)
        (Code.seq (.op (.bin .and (rTmp4 r) rA rB))
          (Code.seq (.op (.bin .xor (rSign r) (rSign r) (rTmp4 r))) c))
        d (pure (df, 2 + k))) ∧
    SimInv0 w q d_cl (.alive x x' (σ ^^ (a && b))) d' ∧
    ∀ reg, reg ≠ rTmp4 r → reg ≠ rSign r → d'.regs reg = d.regs reg := by
  intro d'
  have hs1 : ExecRandInW w (vmwWriteSet w q W) (.op (.bin .and (rTmp4 r) rA rB)) d
      (pure (d.set (rTmp4 r) (a && b).toNat, 1)) :=
    exec_bin (by simp [hA, hB, Bool.toNat_and_toNat]) ((fits_one hw).of_le (Bool.toNat_le _))
  have hs2 : ExecRandInW w (vmwWriteSet w q W) (.op (.bin .xor (rSign r) (rSign r) (rTmp4 r)))
      (d.set (rTmp4 r) (a && b).toNat) (pure (d', 1)) :=
    exec_bin (by
      simp only [BinOp.eval, set_regs_ne (rSign r) (rTmp4 r), Data.set_regs,
        Function.update_self, hinv.pair_match.2.1, bool_xor_toNat])
      ((fits_one hw).of_le (Bool.toNat_le _))
  refine ⟨fun {c df k} hc => ?_, (hinv.set_tmp (t := rTmp4 r) (by simp [rTmp4]) _).set_sign,
    fun reg h4 hs => by
      simp [d', Data.set_regs, Function.update_of_ne h4, Function.update_of_ne hs]⟩
  rw [show 2 + k = 1 + (1 + k) by omega]
  exact hs1.seq_pure_pure (hs2.seq_pure_pure hc)

private theorem exec_randBit_seq {w q : ℕ} (hw : 3 ≤ w) {W : Finset ℕ}
    {d : Data (r + 12)} (h1 : d.regs (rOne r) = 1) (dst : Fin (r + 12))
    {c : Code .standard (r + 12)} {f : Bool → ProbComp (Data (r + 12) × ℕ)}
    (hf : ∀ b : Bool, ExecRandInW w (vmwWriteSet w q W) c (d.set dst b.toNat) (f b)) :
    ExecRandInW w (vmwWriteSet w q W) (Code.seq (.rand dst (rOne r)) c) d
      (ProbComp.unifFin 1 >>= fun k =>
        (fun z => (z.1, 1 + z.2)) <$> f (decide (k.val = 1))) := by
  have hr := ExecRandInW.rand (W := vmwWriteSet w q W) (dst := dst) (src := rOne r)
    (by rw [h1]; exact fits_one hw) h1
  have hseq := ExecRandInW.seq hr (m₂ := fun d' => f (decide (d'.regs dst = 1))) fun z hz => by
    supp_cases hz with ⟨k, rfl⟩
    have hk : k.val = (decide (k.val = 1)).toNat := by
      have hlt : k.val < 2 := by simpa [h1] using k.isLt
      have : k.val = 0 ∨ k.val = 1 := by omega
      rcases this with h | h <;> simp [h]
    have hstep := hf (decide (k.val = 1))
    rw [← hk] at hstep
    simpa only [Data.set_regs, Function.update_self] using hstep
  rw [h1] at hseq
  simpa only [bind_assoc, pure_bind, Data.set_regs, Function.update_self, map_eq_bind_pure_comp,
    Function.comp_def] using hseq

private theorem exec_hadamardBody {w q : ℕ} (hw : 3 ≤ w) {W : Finset ℕ}
    {d_cl : Data r} {x x' : Fin q → Bool} {σ : Bool} {d : Data (r + 12)}
    (hb : d_cl.Bounded (w - 2)) (hinv : SimInv0 w q d_cl (.alive x x' σ) d)
    (t : Fin r) (ht : d_cl.regs t < q) :
    ∃ m, ExecRandInW w (vmwWriteSet w q W) (hadamardBody t) d m ∧
      (∀ z ∈ m.support, ∃ st', SimInv0 w q d_cl st' z.1) ∧
      ((fun z => extractPairState w q z.1) <$> m).eval =
        pairStepPMF q (.hadamard (d_cl.regs t)) (.alive x x' σ) := by
  let idx : Fin q := ⟨d_cl.regs t, ht⟩
  have hidx : idx.val < 2 ^ (w - 2) := hb.1 t
  obtain ⟨d4, hl4, hinv4, _, ht5, ht0, ht1, _⟩ :=
    exec_loadPair hw hinv t (idx := idx) rfl hidx (rTmp0 r) (rTmp1 r)
      (by simp [rTmp0]) (by simp [rTmp1]) (by simp [rTmp0, rTmp1])
  have htail : ∀ (b1 b2 : Bool),
      ∃ df, ExecRandInW w (vmwWriteSet w q W)
        (seqCodes r
          [ .op (.bin .and (rTmp4 r) (rTmp0 r) (rTmp2 r)),
            .op (.bin .xor (rSign r) (rSign r) (rTmp4 r)),
            .op (.bin .and (rTmp4 r) (rTmp1 r) (rTmp3 r)),
            .op (.bin .xor (rSign r) (rSign r) (rTmp4 r)),
            .op (.bin .add (rTmp4 r) (rBase1 r) (regOrig t)),
            updateBitCode r ])
        ((d4.set (rTmp2 r) b1.toNat).set (rTmp3 r) b2.toNat) (pure (df, 11)) ∧
      SimInv0 w q d_cl
        (.alive (Function.update x idx b1) (Function.update x' idx b2)
          (σ ^^ (x idx && b1) ^^ (x' idx && b2))) df := by
    intro b1 b2
    let d5 := (d4.set (rTmp2 r) b1.toNat).set (rTmp3 r) b2.toNat
    have hinv5 : SimInv0 w q d_cl (.alive x x' σ) d5 :=
      (hinv4.set_tmp (t := rTmp2 r) (by simp [rTmp2]) _).set_tmp (t := rTmp3 r) (by simp [rTmp3]) _
    obtain ⟨hp1, hinv7, hk7⟩ := exec_phaseXor hw (W := W) hinv5 (rTmp0 r) (rTmp2 r)
      (a := x idx) (b := b1)
      (by simp [d5, set_regs_ne (rTmp0 r) (rTmp3 r), set_regs_ne (rTmp0 r) (rTmp2 r), ht0])
      (by simp [d5, set_regs_ne (rTmp2 r) (rTmp3 r), Data.set_regs])
    obtain ⟨hp2, hinv9, hk9⟩ := exec_phaseXor hw (W := W) hinv7 (rTmp1 r) (rTmp3 r)
      (a := x' idx) (b := b2)
      (by rw [hk7 _ (reg_ne (by simp [rTmp1, rTmp4])) (reg_ne (by simp [rTmp1, rSign]))]
          simp [d5, set_regs_ne (rTmp1 r) (rTmp3 r), set_regs_ne (rTmp1 r) (rTmp2 r), ht1])
      (by rw [hk7 _ (reg_ne (by simp [rTmp3, rTmp4])) (reg_ne (by simp [rTmp3, rSign]))]
          simp [d5, Data.set])
    set d9 := ((d5.set (rTmp4 r) (x idx && b1).toNat).set (rSign r)
      (σ ^^ (x idx && b1)).toNat).set (rTmp4 r) (x' idx && b2).toNat |>.set (rSign r)
      (σ ^^ (x idx && b1) ^^ (x' idx && b2)).toNat
    let d10 := d9.set (rTmp4 r) (2 ^ (w - 1) + idx.val)
    have hs5 : ExecRandInW w (vmwWriteSet w q W)
        (.op (.bin .add (rTmp4 r) (rBase1 r) (regOrig t))) d9 (pure (d10, 1)) :=
      exec_bin (by simp [hinv9.reg_base1, hinv9.regs_orig t, idx]) (fits_base1_add hw hidx)
    have hk10 : ∀ reg, reg ≠ rTmp4 r → reg ≠ rSign r → d10.regs reg = d5.regs reg :=
      fun reg h4 hs => by
        rw [show d10.regs reg = d9.regs reg by simp [d10, Data.set_regs, Function.update_of_ne h4],
          hk9 reg h4 hs, hk7 reg h4 hs]
    have hinv10 : SimInv0 w q d_cl _ d10 := hinv9.set_tmp (t := rTmp4 r) (by simp [rTmp4]) _
    obtain ⟨df, hupd, hinvf⟩ := exec_updateBitCode hw hinv10 hidx b1 b2
      (by simp [hk10 (rTmp0 r) (reg_ne (by simp [rTmp0, rTmp4])) (reg_ne (by simp [rTmp0, rSign])),
        d5, set_regs_ne (rTmp0 r) (rTmp3 r), set_regs_ne (rTmp0 r) (rTmp2 r), ht0])
      (by simp [hk10 (rTmp1 r) (reg_ne (by simp [rTmp1, rTmp4])) (reg_ne (by simp [rTmp1, rSign])),
        d5, set_regs_ne (rTmp1 r) (rTmp3 r), set_regs_ne (rTmp1 r) (rTmp2 r), ht1])
      (by simp [hk10 (rTmp2 r) (reg_ne (by simp [rTmp2, rTmp4])) (reg_ne (by simp [rTmp2, rSign])),
        d5, set_regs_ne (rTmp2 r) (rTmp3 r), Data.set_regs])
      (by simp [hk10 (rTmp3 r) (reg_ne (by simp [rTmp3, rTmp4])) (reg_ne (by simp [rTmp3, rSign])),
        d5, Data.set])
      (by simp [d10, Data.set])
      (by simp [hk10 (rTmp5 r) (reg_ne (by simp [rTmp5, rTmp4])) (reg_ne (by simp [rTmp5, rSign])),
        d5, set_regs_ne (rTmp5 r) (rTmp3 r), set_regs_ne (rTmp5 r) (rTmp2 r), ht5])
    exact ⟨df, by simpa only [seqCodes] using hp1 (hp2 (hs5.seq_pure_pure hupd)), hinvf⟩
  choose df hdf hinvf using htail
  have hrand := exec_randBit_seq hw hinv4.reg_one (rTmp2 r) fun b1 =>
    exec_randBit_seq hw (hinv4.set_tmp (t := rTmp2 r) (by simp [rTmp2]) _).reg_one (rTmp3 r)
      fun b2 => hdf b1 b2
  refine ⟨_, by simpa only [hadamardBody, seqCodes, map_bind, map_pure] using hl4 hrand,
    fun z hz => by
      supp_cases hz with ⟨k1, k2, rfl⟩
      exact ⟨_, hinvf _ _⟩, ?_⟩
  simp only [map_bind, map_pure, ProbComp.eval_bind, ProbComp.eval_pure]
  have hmap (k1 : Fin 2) :
      ((ProbComp.unifFin 1).eval.bind fun k2 =>
        PMF.pure (extractPairState w q (df (decide (k1.val = 1)) (decide (k2.val = 1))))) =
      fairCoin.map fun b2 =>
        PairState.alive (Function.update x idx (decide (k1.val = 1)))
          (Function.update x' idx b2)
          (σ ^^ (x idx && decide (k1.val = 1)) ^^ (x' idx && b2)) := by
    have h1 := eval_unifFin_one_map (fun n2 =>
      extractPairState w q (df (decide (k1.val = 1)) (decide (n2 = 1))))
    rw [ProbComp.eval_map, ← PMF.bind_pure_comp] at h1
    rw [show ((ProbComp.unifFin 1).eval.bind fun k2 : Fin 2 =>
      PMF.pure (extractPairState w q (df (decide (k1.val = 1)) (decide (k2.val = 1))))) = _ from h1]
    exact congrArg (PMF.map · fairCoin) (funext fun b2 => by
      rw [extractPairState_of_simInv0 (hinvf _ _)]
      cases b2 <;> rfl)
  simp_rw [hmap]
  simp only [pairStepPMF, ht, ↓reduceDIte, ProbComp.eval_unifFin]
  rw [← fairCoin_bind_fairCoin (fun b1 b2 => PairState.alive (Function.update x idx b1)
    (Function.update x' idx b2) (σ ^^ (x idx && b1) ^^ (x' idx && b2)))]
  ext st
  simp only [PMF.bind_apply, tsum_fintype, fairCoin, PMF.uniformOfFintype_apply,
    Fintype.card_fin, Fintype.card_bool, Nat.reduceAdd, Fin.sum_univ_two, Fintype.sum_bool,
    Fin.val_zero, Fin.val_one, zero_ne_one, decide_false, decide_true, idx]
  exact add_comm _ _

private theorem exec_const_zero {w : ℕ} {W : Finset ℕ} (dst : Fin r) (d : Data r) :
    ExecRandInW w W (.op (.const dst 0)) d (pure (d.set dst 0, 1)) :=
  .op (by simp [Op.eval, Data.put_of_fits (fits_zero w)]) (by simp [Op.probes, Probe.writes])

private theorem exec_noop {w : ℕ} {W : Finset ℕ} (d : Data (r + 12)) :
    ExecRandInW w W (noopCode r) d (pure (d, 1)) :=
  .op (by simp [Op.eval, Data.set]) (by simp [Op.probes, Probe.writes])

private theorem exec_updateBitCode_afterSet23 {w q : ℕ} (hw : 3 ≤ w) {W : Finset ℕ}
    {d_cl : Data r} {x x' : Fin q → Bool} {σ : Bool} {d : Data (r + 12)}
    (hinv : SimInv0 w q d_cl (.alive x x' σ) d)
    {idx : Fin q} (hidx : idx.val < 2 ^ (w - 2)) (a' b' : Bool)
    (ht0 : d.regs (rTmp0 r) = (x idx).toNat) (ht1 : d.regs (rTmp1 r) = (x' idx).toNat)
    (ht4 : d.regs (rTmp4 r) = 2 ^ (w - 1) + idx.val)
    (ht5 : d.regs (rTmp5 r) = 2 ^ (w - 1) + 2 ^ (w - 2) + idx.val) :
    ∃ df, ExecRandInW w (vmwWriteSet w q W) (updateBitCode r)
        ((d.set (rTmp2 r) a'.toNat).set (rTmp3 r) b'.toNat) (pure (df, 6)) ∧
      SimInv0 w q d_cl (.alive (Function.update x idx a') (Function.update x' idx b') σ) df := by
  have hinv6 : SimInv0 w q d_cl (.alive x x' σ)
      ((d.set (rTmp2 r) a'.toNat).set (rTmp3 r) b'.toNat) :=
    (hinv.set_tmp (t := rTmp2 r) (by simp [rTmp2]) _).set_tmp (t := rTmp3 r) (by simp [rTmp3]) _
  exact exec_updateBitCode hw hinv6 hidx a' b'
    (by simp [set_regs_ne (rTmp0 r) (rTmp3 r), set_regs_ne (rTmp0 r) (rTmp2 r), ht0])
    (by simp [set_regs_ne (rTmp1 r) (rTmp3 r), set_regs_ne (rTmp1 r) (rTmp2 r), ht1])
    (by simp [set_regs_ne (rTmp2 r) (rTmp3 r), Data.set_regs, Function.update_self])
    (by simp [Data.set])
    (by simp [set_regs_ne (rTmp4 r) (rTmp3 r), set_regs_ne (rTmp4 r) (rTmp2 r), ht4])
    (by simp [set_regs_ne (rTmp5 r) (rTmp3 r), set_regs_ne (rTmp5 r) (rTmp2 r), ht5])

private theorem exec_set23_bin {w q : ℕ} (hw : 3 ≤ w) {W : Finset ℕ} {d : Data (r + 12)}
    (op : BinOp) (s1a s1b s2a s2b : Fin (r + 12)) (hs2a : s2a ≠ rTmp2 r) (hs2b : s2b ≠ rTmp2 r)
    {v1 v2 : Bool}
    (hv1 : op.eval (d.regs s1a) (d.regs s1b) = v1.toNat)
    (hv2 : op.eval (d.regs s2a) (d.regs s2b) = v2.toNat)
    {c : Code .standard (r + 12)} {df : Data (r + 12)} {k : ℕ}
    (hc : ExecRandInW w (vmwWriteSet w q W) c
      ((d.set (rTmp2 r) v1.toNat).set (rTmp3 r) v2.toNat) (pure (df, k))) :
    ExecRandInW w (vmwWriteSet w q W)
      (Code.seq (.op (.bin op (rTmp2 r) s1a s1b))
        (Code.seq (.op (.bin op (rTmp3 r) s2a s2b)) c))
      d (pure (df, 2 + k)) := by
  have hs1 : ExecRandInW w (vmwWriteSet w q W) (.op (.bin op (rTmp2 r) s1a s1b))
      d (pure (d.set (rTmp2 r) v1.toNat, 1)) :=
    exec_bin hv1 ((fits_one hw).of_le (Bool.toNat_le _))
  have hs2 : ExecRandInW w (vmwWriteSet w q W) (.op (.bin op (rTmp3 r) s2a s2b))
      (d.set (rTmp2 r) v1.toNat) (pure ((d.set (rTmp2 r) v1.toNat).set (rTmp3 r) v2.toNat, 1)) :=
    exec_bin
      (by simp only [Data.set_regs, Function.update_of_ne hs2a, Function.update_of_ne hs2b, hv2])
      ((fits_one hw).of_le (Bool.toNat_le _))
  rw [show 2 + k = 1 + (1 + k) by omega]
  exact hs1.seq_pure_pure (hs2.seq_pure_pure hc)

private theorem exec_xorUpdateTarget {w q : ℕ} (hw : 3 ≤ w) {W : Finset ℕ}
    {d_cl : Data r} {x x' : Fin q → Bool} {σ : Bool} {d : Data (r + 12)}
    (hinv : SimInv0 w q d_cl (.alive x x' σ) d)
    (t : Fin r) {idxT : Fin q} (hreg : d_cl.regs t = idxT.val)
    (hidx : idxT.val < 2 ^ (w - 2)) (a b : Bool)
    (ht2 : d.regs (rTmp2 r) = a.toNat) (ht3 : d.regs (rTmp3 r) = b.toNat) :
    ∃ df, ExecRandInW w (vmwWriteSet w q W)
        (seqCodes r
          [ .op (.bin .add (rTmp4 r) (rBase1 r) (regOrig t)),
            .op (.bin .add (rTmp5 r) (rBase2 r) (regOrig t)),
            .op (.load (rTmp0 r) (rTmp4 r)),
            .op (.load (rTmp1 r) (rTmp5 r)),
            .op (.bin .xor (rTmp2 r) (rTmp0 r) (rTmp2 r)),
            .op (.bin .xor (rTmp3 r) (rTmp1 r) (rTmp3 r)),
            updateBitCode r ]) d (pure (df, 12)) ∧
      SimInv0 w q d_cl
        (.alive (Function.update x idxT (x idxT ^^ a))
          (Function.update x' idxT (x' idxT ^^ b)) σ) df := by
  obtain ⟨d8, hl8, hinv8, ht4, ht5, htt, htt', hkeep8⟩ :=
    exec_loadPair hw hinv t (idx := idxT) hreg hidx (rTmp0 r) (rTmp1 r)
      (by simp [rTmp0]) (by simp [rTmp1]) (by simp [rTmp0, rTmp1])
  have htc8 : d8.regs (rTmp2 r) = a.toNat := by
    rw [hkeep8 _ (reg_ne (by simp [rTmp2, rTmp4])) (reg_ne (by simp [rTmp2, rTmp5]))
      (reg_ne (by simp [rTmp2, rTmp0])) (reg_ne (by simp [rTmp2, rTmp1])), ht2]
  have htc8' : d8.regs (rTmp3 r) = b.toNat := by
    rw [hkeep8 _ (reg_ne (by simp [rTmp3, rTmp4])) (reg_ne (by simp [rTmp3, rTmp5]))
      (reg_ne (by simp [rTmp3, rTmp0])) (reg_ne (by simp [rTmp3, rTmp1])), ht3]
  obtain ⟨df, hupd, hinvf⟩ :=
    exec_updateBitCode_afterSet23 hw hinv8 hidx (x idxT ^^ a) (x' idxT ^^ b) htt htt' ht4 ht5
  have hbin := exec_set23_bin hw .xor (rTmp0 r) (rTmp2 r) (rTmp1 r) (rTmp3 r)
    (reg_ne (by simp [rTmp1, rTmp2])) (reg_ne (by simp [rTmp3, rTmp2]))
    (by simp [htt, htc8, bool_xor_toNat]) (by simp [htt', htc8', bool_xor_toNat]) hupd
  exact ⟨df, by simpa only [seqCodes, map_pure] using hl8 hbin, hinvf⟩

private theorem exec_coinKill {w q : ℕ} (hw : 3 ≤ w) {W : Finset ℕ} {d : Data (r + 12)}
    (h1 : d.regs (rOne r) = 1) :
    ExecRandInW w (vmwWriteSet w q W)
      (seqCodes r
        [ .rand (rTmp0 r) (rOne r),
          .branch (.eq (rTmp0 r) (rOne r)) (.op (.const (rAlive r) 0)) (noopCode r) ])
      d (ProbComp.unifFin 1 >>= fun k =>
        pure (if k.val = 1 then ((d.set (rTmp0 r) k.val).set (rAlive r) 0, 3)
              else (d.set (rTmp0 r) k.val, 4))) := by
  let flipRes (k : ℕ) : Data (r + 12) × ℕ :=
    if k = 1 then ((d.set (rTmp0 r) k).set (rAlive r) 0, 2) else (d.set (rTmp0 r) k, 3)
  have hr := ExecRandInW.rand (W := vmwWriteSet w q W) (dst := rTmp0 r) (src := rOne r)
    (by rw [h1]; exact fits_one hw) h1
  have hseq := ExecRandInW.seq hr (m₂ := fun d5 => pure (flipRes (d5.regs (rTmp0 r))))
    fun z hz => by
      supp_cases hz with ⟨k, rfl⟩
      have hr1 : (d.set (rTmp0 r) k.val).regs (rOne r) = 1 := by
        rw [set_regs_ne (rOne r) (rTmp0 r), h1]
      by_cases hk1 : k.val = 1
      · simpa only [flipRes, Data.set_regs, Function.update_self, hk1, ↓reduceIte, map_pure] using
          ExecRandInW.branch_pos (cond := .eq (rTmp0 r) (rOne r)) (neg := noopCode r)
            (by simp only [Cond.Holds, hr1, Data.set_regs, Function.update_self]; exact hk1)
            (exec_const_zero (rAlive r) (d.set (rTmp0 r) k.val))
      · simpa only [flipRes, Data.set_regs, Function.update_self, hk1, ↓reduceIte, map_pure] using
          ExecRandInW.branch_neg (cond := .eq (rTmp0 r) (rOne r)) (pos := .op (.const (rAlive r) 0))
            (by simp only [Cond.Holds, hr1, Data.set_regs, Function.update_self]; exact hk1)
            (exec_noop (d.set (rTmp0 r) k.val))
  rw [h1] at hseq
  have hstep :
      (fun k : Fin 2 =>
        (pure ((flipRes k.val).1, 1 + (flipRes k.val).2) : ProbComp (Data (r + 12) × ℕ))) =
      fun k : Fin 2 =>
        pure (if k.val = 1 then ((d.set (rTmp0 r) k.val).set (rAlive r) 0, 3)
              else (d.set (rTmp0 r) k.val, 4)) := by
    funext k
    by_cases hk : k.val = 1 <;> simp [flipRes, hk]
  simpa only [seqCodes, bind_assoc, pure_bind, Data.set_regs, Function.update_self, hstep]
    using hseq

private theorem exec_loadPair_branchEq {w q : ℕ} (hw : 3 ≤ w) {W : Finset ℕ}
    {d_cl : Data r} {x x' : Fin q → Bool} {σ : Bool} {d : Data (r + 12)}
    (hinv : SimInv0 w q d_cl (.alive x x' σ) d)
    (reg : Fin r) {idx : Fin q} (hreg : d_cl.regs reg = idx.val)
    (hidx : idx.val < 2 ^ (w - 2)) (rA rB : Fin (r + 12))
    (hA : r + 6 ≤ rA.val ∧ rA.val < r + 10) (hB : r + 6 ≤ rB.val ∧ rB.val < r + 10)
    (hAB : rA.val ≠ rB.val)
    {pos : Code .standard (r + 12)} {target : PMF (PairState q)}
    (hpos : ∀ {d4}, SimInv0 w q d_cl (.alive x x' σ) d4 →
      d4.regs (rTmp4 r) = 2 ^ (w - 1) + idx.val →
      d4.regs (rTmp5 r) = 2 ^ (w - 1) + 2 ^ (w - 2) + idx.val →
      d4.regs rA = (x idx).toNat → d4.regs rB = (x' idx).toNat →
      x idx = x' idx →
      ∃ m, ExecRandInW w (vmwWriteSet w q W) pos d4 m ∧
        (∀ z ∈ m.support, ∃ st', SimInv0 w q d_cl st' z.1) ∧
        ((fun z => extractPairState w q z.1) <$> m).eval = target)
    (hdead : x idx ≠ x' idx → target = PMF.pure .dead) :
    ∃ m, ExecRandInW w (vmwWriteSet w q W)
        (seqCodes r
          [ .op (.bin .add (rTmp4 r) (rBase1 r) (regOrig reg)),
            .op (.bin .add (rTmp5 r) (rBase2 r) (regOrig reg)),
            .op (.load rA (rTmp4 r)),
            .op (.load rB (rTmp5 r)),
            .branch (.eq rA rB) pos (.op (.const (rAlive r) 0)) ]) d m ∧
      (∀ z ∈ m.support, ∃ st', SimInv0 w q d_cl st' z.1) ∧
      ((fun z => extractPairState w q z.1) <$> m).eval = target := by
  obtain ⟨d4, hl4, hinv4, ht4, ht5, hAeq, hBeq, _⟩ :=
    exec_loadPair hw hinv reg hreg hidx rA rB hA hB hAB
  by_cases heq : x idx = x' idx
  · have hcond : (Cond.eq rA rB).Holds d4 := by simp [Cond.Holds, hAeq, hBeq, heq]
    obtain ⟨m, hm, hsup, hlaw⟩ := hpos hinv4 ht4 ht5 hAeq hBeq heq
    refine ⟨_, (by simpa only [seqCodes] using hl4 (ExecRandInW.branch_pos hcond hm)),
      fun z hz => by
        simp only [Functor.map_map] at hz
        supp_cases hz with ⟨z₀, hz₀, rfl⟩; exact hsup z₀ hz₀,
      by simpa only [Functor.map_map] using hlaw⟩
  · have hcond : ¬(Cond.eq rA rB).Holds d4 := by
      simp only [Cond.Holds, hAeq, hBeq]
      cases ha : x idx <;> cases hb' : x' idx <;> simp_all
    have hbr : ExecRandInW w (vmwWriteSet w q W)
        (.branch (.eq rA rB) pos (.op (.const (rAlive r) 0))) d4
        (pure (d4.set (rAlive r) 0, 3)) := by
      simpa only [map_pure] using
        ExecRandInW.branch_neg (pos := pos) hcond (exec_const_zero (rAlive r) d4)
    refine ⟨pure (d4.set (rAlive r) 0, 7),
      (by simpa only [seqCodes, map_pure] using hl4 hbr),
      fun z hz => by
        cases OracleComp.eq_of_mem_supportWith_pure hz; exact ⟨.dead, hinv4.set_dead⟩,
      by simp [map_pure, ProbComp.eval_pure, extractPairState_of_simInv0 hinv4.set_dead,
        hdead heq]⟩

private theorem exec_toffoliBody {w q : ℕ} (hw : 3 ≤ w) {W : Finset ℕ}
    {d_cl : Data r} {x x' : Fin q → Bool} {σ : Bool} {d : Data (r + 12)}
    (hb : d_cl.Bounded (w - 2)) (hinv : SimInv0 w q d_cl (.alive x x' σ) d)
    (c₁ c₂ t : Fin r) (hc1 : d_cl.regs c₁ < q) (hc2 : d_cl.regs c₂ < q) (ht : d_cl.regs t < q) :
    ∃ m, ExecRandInW w (vmwWriteSet w q W) (toffoliBody c₁ c₂ t) d m ∧
      (∀ z ∈ m.support, ∃ st', SimInv0 w q d_cl st' z.1) ∧
      ((fun z => extractPairState w q z.1) <$> m).eval =
        pairStepPMF q (.toffoli (d_cl.regs c₁) (d_cl.regs c₂) (d_cl.regs t)) (.alive x x' σ) := by
  let idx1 : Fin q := ⟨d_cl.regs c₁, hc1⟩
  let idx2 : Fin q := ⟨d_cl.regs c₂, hc2⟩
  obtain ⟨d4, hl4, hinv4, _, _, h1a, h1b, _⟩ :=
    exec_loadPair hw hinv c₁ (idx := idx1) rfl (hb.1 c₁) (rTmp2 r) (rTmp3 r)
      (by simp [rTmp2]) (by simp [rTmp3]) (by simp [rTmp2, rTmp3])
  obtain ⟨d8, hl8, hinv8, _, _, h2a, h2b, hkeep8⟩ :=
    exec_loadPair hw hinv4 c₂ (idx := idx2) rfl (hb.1 c₂) (rTmp0 r) (rTmp1 r)
      (by simp [rTmp0]) (by simp [rTmp1]) (by simp [rTmp0, rTmp1])
  have h1a8 : d8.regs (rTmp2 r) = (x idx1).toNat := by
    rw [hkeep8 _ (reg_ne (by simp [rTmp2, rTmp4])) (reg_ne (by simp [rTmp2, rTmp5]))
      (reg_ne (by simp [rTmp2, rTmp0])) (reg_ne (by simp [rTmp2, rTmp1])), h1a]
  have h1b8 : d8.regs (rTmp3 r) = (x' idx1).toNat := by
    rw [hkeep8 _ (reg_ne (by simp [rTmp3, rTmp4])) (reg_ne (by simp [rTmp3, rTmp5]))
      (reg_ne (by simp [rTmp3, rTmp0])) (reg_ne (by simp [rTmp3, rTmp1])), h1b]
  have hinv10 : SimInv0 w q d_cl (.alive x x' σ)
      ((d8.set (rTmp2 r) (x idx1 && x idx2).toNat).set (rTmp3 r) (x' idx1 && x' idx2).toNat) :=
    (hinv8.set_tmp (t := rTmp2 r) (by simp [rTmp2]) _).set_tmp (t := rTmp3 r) (by simp [rTmp3]) _
  obtain ⟨df, hupd, hinvf⟩ := exec_xorUpdateTarget hw hinv10 t (idxT := ⟨d_cl.regs t, ht⟩)
    rfl (hb.1 t) (x idx1 && x idx2) (x' idx1 && x' idx2)
    (by simp [set_regs_ne (rTmp2 r) (rTmp3 r), Data.set_regs])
    (by simp [Data.set])
  have hbin := exec_set23_bin hw .and (rTmp2 r) (rTmp0 r) (rTmp3 r) (rTmp1 r)
    (reg_ne (by simp [rTmp3, rTmp2])) (reg_ne (by simp [rTmp1, rTmp2]))
    (by simp [h1a8, h2a, Bool.toNat_and_toNat]) (by simp [h1b8, h2b, Bool.toNat_and_toNat]) hupd
  refine ⟨_, by simpa only [toffoliBody, seqCodes, map_pure] using hl4 (hl8 hbin),
    fun z hz => by
      cases OracleComp.eq_of_mem_supportWith_pure hz
      exact ⟨_, hinvf⟩,
    by simp [map_pure, ProbComp.eval_pure, extractPairState_of_simInv0 hinvf, pairStepPMF,
      hc1, hc2, ht, idx1, idx2]⟩

private theorem exec_condHadamardBody {w q : ℕ} (hw : 3 ≤ w) {W : Finset ℕ}
    {d_cl : Data r} {x x' : Fin q → Bool} {σ : Bool} {d : Data (r + 12)}
    (hb : d_cl.Bounded (w - 2)) (hinv : SimInv0 w q d_cl (.alive x x' σ) d)
    (c t : Fin r) (hc : d_cl.regs c < q) (ht : d_cl.regs t < q) :
    ∃ m, ExecRandInW w (vmwWriteSet w q W) (condHadamardBody c t) d m ∧
      (∀ z ∈ m.support, ∃ st', SimInv0 w q d_cl st' z.1) ∧
      ((fun z => extractPairState w q z.1) <$> m).eval =
        pairStepPMF q (.condHadamard (d_cl.regs c) (d_cl.regs t)) (.alive x x' σ) := by
  let idxC : Fin q := ⟨d_cl.regs c, hc⟩
  exact exec_loadPair_branchEq hw hinv c (idx := idxC) rfl (hb.1 c)
    (rTmp2 r) (rTmp3 r) (by simp [rTmp2]) (by simp [rTmp3]) (by simp [rTmp2, rTmp3])
    (fun {d4} hinv4 _ _ htc _ heq => by
      by_cases hxc : x idxC = true
      · have hcond2 : (Cond.eq (rTmp2 r) (rOne r)).Holds d4 := by
          simp [Cond.Holds, htc, hxc, hinv4.reg_one]
        obtain ⟨mH, hmH, hsupH, hlawH⟩ := exec_hadamardBody hw hb hinv4 t ht
        refine ⟨_, ExecRandInW.branch_pos hcond2 hmH,
          fun z hz => by
            supp_cases hz with ⟨z₀, hz₀, rfl⟩
            exact hsupH z₀ hz₀,
          by
            simp only [Functor.map_map]
            rw [hlawH]
            simp only [pairStepPMF, hc, ht, and_self, ↓reduceDIte,
              show x' ⟨d_cl.regs c, hc⟩ = x ⟨d_cl.regs c, hc⟩ from heq.symm,
              show x ⟨d_cl.regs c, hc⟩ = true from hxc, ↓reduceIte]⟩
      · have hxc0 : x idxC = false := Bool.eq_false_iff.mpr hxc
        have hcond2 : ¬(Cond.eq (rTmp2 r) (rOne r)).Holds d4 := by
          simp [Cond.Holds, htc, hxc0, hinv4.reg_one]
        have hcoinExec := exec_coinKill hw (q := q) (W := W) hinv4.reg_one
        have hinv_k : ∀ k : ℕ, SimInv0 w q d_cl (.alive x x' σ) (d4.set (rTmp0 r) k) :=
          fun k => hinv4.set_tmp (t := rTmp0 r) (by simp [rTmp0]) k
        refine ⟨_, ExecRandInW.branch_neg hcond2 hcoinExec,
          fun z hz => by
            simp only [map_bind, map_pure] at hz
            supp_cases hz with ⟨k, rfl⟩
            by_cases hk : k.val = 1
            · exact ⟨.dead, by simpa only [hk, ↓reduceIte] using (hinv_k k.val).set_dead⟩
            · exact ⟨_, by simpa only [hk, ↓reduceIte] using hinv_k k.val⟩,
          ?_⟩
        simp only [map_bind, map_pure]
        have heval := eval_unifFin_one_map (fun k =>
          extractPairState w q
            (if k = 1 then ((d4.set (rTmp0 r) k).set (rAlive r) 0, 3)
             else (d4.set (rTmp0 r) k, 4)).1)
        rw [← bind_pure_comp] at heval
        rw [heval]
        simp only [pairStepPMF, hc, ht, and_self, ↓reduceDIte,
          show x' ⟨d_cl.regs c, hc⟩ = x ⟨d_cl.regs c, hc⟩ from heq.symm, ↓reduceIte,
          show x ⟨d_cl.regs c, hc⟩ = false from hxc0, Bool.false_eq_true]
        refine congrArg (PMF.map · fairCoin) (funext fun b => ?_)
        cases b
        · simp only [Bool.toNat_false, zero_ne_one, ↓reduceIte, Bool.false_eq_true]
          exact extractPairState_of_simInv0 (hinv_k 0)
        · simp only [Bool.toNat_true, ↓reduceIte]
          exact extractPairState_of_simInv0 (hinv_k 1).set_dead)
    (fun heq => by simp [pairStepPMF, hc, ht, idxC, heq])

private theorem exec_pure_branch_step {w q k : ℕ} {W : Finset ℕ} {code : Code .standard (r + 12)}
    {d_cl : Data r} {d df : Data (r + 12)} {st' : PairState q} {target : PMF (PairState q)}
    (hexec : ExecRandInW w (vmwWriteSet w q W) code d (pure (df, k)))
    (hinvf : SimInv0 w q d_cl st' df) (htarget : target = PMF.pure st') :
    ∃ m, ExecRandInW w (vmwWriteSet w q W) code d m ∧
      (∀ z ∈ m.support, ∃ st'', SimInv0 w q d_cl st'' z.1) ∧
      ((fun z => extractPairState w q z.1) <$> m).eval = target :=
  ⟨pure (df, k), hexec, fun _ hz => by
    cases OracleComp.eq_of_mem_supportWith_pure hz
    exact ⟨st', hinvf⟩,
   by simp [map_pure, ProbComp.eval_pure, extractPairState_of_simInv0 hinvf, htarget]⟩

private theorem exec_qopBranch0Code {w q : ℕ} (hw : 3 ≤ w) {W : Finset ℕ}
    {d_cl : Data r} {st : PairState q} {d : Data (r + 12)}
    (hb : d_cl.Bounded (w - 2)) (hinv : SimInv0 w q d_cl st d)
    (qo : QuantumRegOp r) (hwf : (qo.resolve d_cl).WellFormed q) :
    ∃ m, ExecRandInW w (vmwWriteSet w q W) (qopBranch0Code qo) d m ∧
      (∀ z ∈ m.support, ∃ st', SimInv0 w q d_cl st' z.1) ∧
      ((fun z => extractPairState w q z.1) <$> m).eval =
        pairStepPMF q (qo.resolve d_cl) st := by
  cases st with
  | dead =>
    have hnot : ¬(Cond.eq (rAlive r) (rOne r)).Holds d := by
      simp [Cond.Holds, hinv.pair_match, hinv.reg_one]
    exact exec_pure_branch_step
      (by cases qo <;> simpa only [qopBranch0Code, map_pure] using
        ExecRandInW.branch_neg (pos := _) hnot (exec_noop d))
      hinv (by simp [pairStepPMF])
  | alive x x' σ =>
    have hhold : (Cond.eq (rAlive r) (rOne r)).Holds d := by
      simp [Cond.Holds, hinv.pair_match.1, hinv.reg_one]
    suffices hbody :
        ∃ m, ExecRandInW w (vmwWriteSet w q W)
          (match qo with
           | .hadamard t => hadamardBody t | .not t => notBody t
           | .cnot c t => cnotBody c t | .toffoli c₁ c₂ t => toffoliBody c₁ c₂ t
           | .measure t => measureBody t | .reset t => resetBody t
           | .condNot c t => condNotBody c t | .condHadamard c t => condHadamardBody c t) d m ∧
        (∀ z ∈ m.support, ∃ st', SimInv0 w q d_cl st' z.1) ∧
        ((fun z => extractPairState w q z.1) <$> m).eval =
          pairStepPMF q (qo.resolve d_cl) (.alive x x' σ) by
      obtain ⟨m, hm, hsup, hlaw⟩ := hbody
      exact ⟨(fun z => (z.1, z.2 + 1)) <$> m,
        by cases qo <;> exact ExecRandInW.branch_pos hhold hm,
        fun z hz => by
          supp_cases hz with ⟨z₀, hz₀, rfl⟩
          exact hsup z₀ hz₀,
        by simpa only [Functor.map_map] using hlaw⟩
    cases qo with
    | hadamard t => exact exec_hadamardBody hw hb hinv t hwf
    | not t =>
      let idx : Fin q := ⟨d_cl.regs t, hwf⟩
      obtain ⟨d4, hl4, hinv4, ht4, ht5, ht0, ht1, _⟩ :=
        exec_loadPair hw hinv t (idx := idx) rfl (hb.1 t) (rTmp0 r) (rTmp1 r)
          (by simp [rTmp0]) (by simp [rTmp1]) (by simp [rTmp0, rTmp1])
      obtain ⟨df, hupd, hinvf⟩ := exec_updateBitCode_afterSet23 hw hinv4 (idx := idx) (hb.1 t)
        (!(x idx)) (!(x' idx)) ht0 ht1 ht4 ht5
      have hbin := exec_set23_bin hw .xor (rTmp0 r) (rOne r) (rTmp1 r) (rOne r)
        (reg_ne (by simp [rTmp1, rTmp2])) (reg_ne (by simp [rOne, rTmp2]))
        (by simp only [BinOp.eval, ht0, hinv4.reg_one]; cases x idx <;> decide)
        (by simp only [BinOp.eval, ht1, hinv4.reg_one]; cases x' idx <;> decide) hupd
      exact exec_pure_branch_step (by simpa only [notBody, seqCodes, map_pure] using hl4 hbin)
        hinvf (by
          have ht : d_cl.regs t < q := hwf
          simp [pairStepPMF, QuantumRegOp.resolve, ht, idx])
    | cnot c t =>
      obtain ⟨hc, ht, _⟩ := hwf
      obtain ⟨d4, hl4, hinv4, _, _, htc, htc', _⟩ :=
        exec_loadPair hw hinv c (idx := ⟨d_cl.regs c, hc⟩) rfl (hb.1 c) (rTmp2 r) (rTmp3 r)
          (by simp [rTmp2]) (by simp [rTmp3]) (by simp [rTmp2, rTmp3])
      obtain ⟨df, hupd, hinvf⟩ :=
        exec_xorUpdateTarget hw hinv4 t (idxT := ⟨d_cl.regs t, ht⟩) rfl (hb.1 t) _ _ htc htc'
      exact exec_pure_branch_step (by simpa only [cnotBody, seqCodes, map_pure] using hl4 hupd)
        hinvf (by simp [pairStepPMF, QuantumRegOp.resolve, hc, ht])
    | toffoli c₁ c₂ t => exact exec_toffoliBody hw hb hinv c₁ c₂ t hwf.1 hwf.2.1 hwf.2.2.1
    | measure t =>
      have ht : d_cl.regs t < q := hwf
      exact exec_loadPair_branchEq hw hinv t (idx := ⟨d_cl.regs t, ht⟩) rfl (hb.1 t)
        (rTmp0 r) (rTmp1 r) (by simp [rTmp0]) (by simp [rTmp1]) (by simp [rTmp0, rTmp1])
        (fun {d4} hinv4 _ _ _ _ heq => exec_pure_branch_step (exec_noop d4) hinv4
          (by simp [pairStepPMF, QuantumRegOp.resolve, ht, heq]))
        (fun heq => by simp [pairStepPMF, QuantumRegOp.resolve, ht, heq])
    | reset t =>
      have ht : d_cl.regs t < q := hwf
      exact exec_loadPair_branchEq hw hinv t (idx := ⟨d_cl.regs t, ht⟩) rfl (hb.1 t)
        (rTmp0 r) (rTmp1 r) (by simp [rTmp0]) (by simp [rTmp1]) (by simp [rTmp0, rTmp1])
        (fun {d4} hinv4 ht4 ht5 ht0 ht1 heq => by
          have hs1 := exec_const_zero (w := w) (W := vmwWriteSet w q W) (rTmp2 r) d4
          have hs2 :=
            exec_const_zero (w := w) (W := vmwWriteSet w q W) (rTmp3 r) (d4.set (rTmp2 r) 0)
          obtain ⟨df, hupd, hinvf⟩ := exec_updateBitCode_afterSet23 hw hinv4
            (idx := ⟨d_cl.regs t, ht⟩) (hb.1 t) false false ht0 ht1 ht4 ht5
          exact exec_pure_branch_step
            (by simpa only [seqCodes] using hs1.seq_pure_pure (hs2.seq_pure_pure hupd))
            hinvf (by simp [pairStepPMF, QuantumRegOp.resolve, ht, heq]))
        (fun heq => by simp [pairStepPMF, QuantumRegOp.resolve, ht, heq])
    | condNot c t =>
      obtain ⟨hc, ht, _⟩ := hwf
      let idxC : Fin q := ⟨d_cl.regs c, hc⟩
      let idxT : Fin q := ⟨d_cl.regs t, ht⟩
      exact exec_loadPair_branchEq hw hinv c (idx := idxC) rfl (hb.1 c)
        (rTmp2 r) (rTmp3 r) (by simp [rTmp2]) (by simp [rTmp3]) (by simp [rTmp2, rTmp3])
        (fun {d4} hinv4 _ _ htc htc' heq => by
          obtain ⟨df, hupd, hinvf⟩ :=
            exec_xorUpdateTarget hw hinv4 t (idxT := idxT) rfl (hb.1 t) (x idxC) (x' idxC) htc htc'
          refine exec_pure_branch_step hupd hinvf ?_
          simp only [pairStepPMF, QuantumRegOp.resolve, hc, ht, and_self, ↓reduceDIte, idxC, idxT]
          rw [ite_eq_left heq]
          cases hxc : x idxC
          · simp [heq.symm.trans hxc, idxC, Function.update_eq_self]
          · simp [heq.symm.trans hxc, idxC])
        (fun heq => by simp [pairStepPMF, QuantumRegOp.resolve, hc, ht, idxC, heq])
    | condHadamard c t => exact exec_condHadamardBody hw hb hinv c t hwf.1 hwf.2.1

private theorem eval_rand_tmp2_fairCoin {d : Data (r + 12)} (h1 : d.regs (rOne r) = 1) :
    ((fun z : Data (r + 12) × ℕ => decide (z.1.regs (rTmp2 r) = 1)) <$>
      (ProbComp.unifFin (d.regs (rOne r)) >>= fun k => pure (d.set (rTmp2 r) k.val, 1))).eval =
    fairCoin := by
  rw [h1]
  have hmap := eval_unifFin_one_map (fun k => decide (k = 1))
  rw [← bind_pure_comp] at hmap
  simp only [map_bind, map_pure, Data.set_regs, Function.update_self]
  have hid : (fun b : Bool => decide (b.toNat = 1)) = id :=
    funext fun b => by cases b <;> rfl
  rw [hmap, hid, PMF.map_id]

private theorem exec_final_halt {w pc T : ℕ} {p : Program .standard (r + 12)} {W : Finset ℕ}
    {code : Code .standard (r + 12)} {d : Data (r + 12)} {m : ProbComp (Data (r + 12) × ℕ)}
    {target : PMF Bool}
    (hcode : p.Contains pc (code.assemble pc))
    (hhalt : p[pc + code.size]? = some (.halt (rTmp2 r)))
    (hm : ExecRandInW w W code d m)
    (hsteps : ∀ z ∈ m.support, z.2 + 1 ≤ T)
    (hlaw : ((fun z => decide (z.1.regs (rTmp2 r) = 1)) <$> m).eval = target) :
    RandHaltsWithin w p ⟨pc, d⟩ T ∧
    RandInWAndFair w p W T (.running ⟨pc, d⟩) ∧
    (evalRand w p T ⟨pc, d⟩).map RandCfg.isAccept = target := by
  have hrun_eq : runRand w p T (.running ⟨pc, d⟩) =
      (fun z => RandCfg.halted (z.1.regs (rTmp2 r)) z.1) <$> m := by
    rw [hm.execRand.runRand_assemble hcode fun z hz => Nat.le_of_succ_le (hsteps z hz),
      ← bind_pure_comp]
    refine OracleComp.bind_congr_on_support fun z hz => ?_
    have hrem : T - z.2 = (T - z.2 - 1) + 1 := by have := hsteps z hz; omega
    rw [hrem, runRand_succ, stepRand_halt hhalt, pure_bind, runRand_halted]
  refine ⟨fun cfg hcfg => by
      rw [hrun_eq] at hcfg; supp_cases hcfg with ⟨z, _, rfl⟩; exact ⟨_, _, rfl⟩,
    hm.randRunsInWriteSet_assemble hcode fun z hz => ⟨Nat.le_of_succ_le (hsteps z hz), by
      have hrem : T - z.2 = (T - z.2 - 1) + 1 := by have := hsteps z hz; omega
      rw [hrem]; exact randInWAndFair_halt hhalt⟩, ?_⟩
  rw [evalRand, hrun_eq, ProbComp.eval_map, PMF.map_comp]
  have hfn : (RandCfg.isAccept ∘ fun z : Data (r + 12) × ℕ =>
      RandCfg.halted (z.1.regs (rTmp2 r)) z.1) = fun z => decide (z.1.regs (rTmp2 r) = 1) := by
    funext z; dsimp only [Function.comp_apply, RandCfg.isAccept]
    cases z.1.regs (rTmp2 r) with
    | zero => rfl
    | succ k => cases k <;> rfl
  rw [hfn, ← ProbComp.eval_map]; exact hlaw

private theorem contains_padTo_code_jump {pc nextPC stride : ℕ}
    {p : Program .standard (r + 12)} {code : Code .standard (r + 12)}
    (hblk : p.Contains pc (padTo stride (code.assemble pc ++ [.jump nextPC]))) :
    p.Contains pc (code.assemble pc) ∧ p[pc + code.size]? = some (.jump nextPC) := by
  unfold padTo at hblk
  refine ⟨hblk.append_left.append_left, ?_⟩
  have h1 := hblk.append_left.append_right
  rw [Code.length_assemble] at h1
  exact h1.head

private theorem sim_step_jump {w T pc nextPC : ℕ} {p : Program .standard r} {W : Finset ℕ}
    {d : Data r} {target : PMF Bool}
    (hjmp : p[pc]? = some (.jump nextPC)) (hT : 1 ≤ T)
    (hnext : RandHaltsWithin w p ⟨nextPC, d⟩ (T - 1) ∧
      RandInWAndFair w p W (T - 1) (.running ⟨nextPC, d⟩) ∧
      (evalRand w p (T - 1) ⟨nextPC, d⟩).map RandCfg.isAccept = target) :
    RandHaltsWithin w p ⟨pc, d⟩ T ∧
    RandInWAndFair w p W T (.running ⟨pc, d⟩) ∧
    (evalRand w p T ⟨pc, d⟩).map RandCfg.isAccept = target := by
  obtain ⟨k, rfl⟩ : ∃ k, T = k + 1 := ⟨T - 1, by omega⟩
  obtain ⟨hh, hW', hlaw⟩ := hnext
  exact ⟨fun cfg hcfg => by
      rw [runRand_succ, stepRand_jump hjmp, pure_bind] at hcfg; exact hh cfg hcfg,
    randInWAndFair_jump hjmp hW',
    by rw [evalRand, runRand_succ, stepRand_jump hjmp, pure_bind]; exact hlaw⟩

private theorem sim_step_liftBranch {w T base stride pc targetPC : ℕ}
    {p : Program .standard (r + 12)} {W : Finset ℕ}
    {d_cl : Data r} {d : Data (r + 12)} {cond : Cond r} {target : PMF Bool}
    (hregs : ∀ i : Fin r, d.regs (regOrig i) = d_cl.regs i)
    (hbr : p[base + stride * pc]? = some (.branch (liftCond12 cond) (base + stride * targetPC)))
    (hjmp : p[base + stride * pc + 1]? = some (.jump (base + stride * (pc + 1))))
    (hT : 2 ≤ T)
    (hnext : ∀ k, T - 2 ≤ k → k ≤ T - 1 →
      RandHaltsWithin w p
        ⟨base + stride * (if cond.Holds d_cl then targetPC else pc + 1), d⟩ k ∧
      RandInWAndFair w p W k
        (.running ⟨base + stride * (if cond.Holds d_cl then targetPC else pc + 1), d⟩) ∧
      (evalRand w p k
        ⟨base + stride * (if cond.Holds d_cl then targetPC else pc + 1), d⟩).map
        RandCfg.isAccept = target) :
    RandHaltsWithin w p ⟨base + stride * pc, d⟩ T ∧
    RandInWAndFair w p W T (.running ⟨base + stride * pc, d⟩) ∧
    (evalRand w p T ⟨base + stride * pc, d⟩).map RandCfg.isAccept = target := by
  have hiff : (liftCond12 cond).Holds d ↔ cond.Holds d_cl := by
    cases cond <;> simp [liftCond12, Cond.Holds, hregs]
  obtain ⟨k, rfl⟩ : ∃ k, T = k + 1 := ⟨T - 1, by omega⟩
  have hbranch :
      RandHaltsWithin w p
        ⟨if (liftCond12 cond).Holds d then base + stride * targetPC else base + stride * pc + 1,
          d⟩ k ∧
      RandInWAndFair w p W k
        (.running ⟨if (liftCond12 cond).Holds d then base + stride * targetPC
          else base + stride * pc + 1, d⟩) ∧
      (evalRand w p k
        ⟨if (liftCond12 cond).Holds d then base + stride * targetPC else base + stride * pc + 1,
          d⟩).map RandCfg.isAccept = target := by
    split_ifs with hc
    · simpa only [hiff.mp hc, ↓reduceIte] using hnext k (by omega) (by omega)
    · exact sim_step_jump hjmp (by omega) (by
        simpa only [mt hiff.mpr hc, ↓reduceIte] using hnext (k - 1) (by omega) (by omega))
  obtain ⟨hh, hW', hlaw⟩ := hbranch
  exact ⟨fun cfg hcfg => by
      rw [runRand_succ, stepRand_branch hbr, pure_bind] at hcfg; exact hh cfg hcfg,
    randInWAndFair_branch hbr hW',
    by rw [evalRand, runRand_succ, stepRand_branch hbr, pure_bind]; exact hlaw⟩

private theorem sim_step_pure_jump {w pc nextPC k T : ℕ} {p : Program .standard r}
    {W : Finset ℕ} {code : Code .standard r} {d d' : Data r} {target : PMF Bool}
    (hcode : p.Contains pc (code.assemble pc))
    (hjmp : p[pc + code.size]? = some (.jump nextPC))
    (hexec : ExecRandInW w W code d (pure (d', k)))
    (hkT : k + 1 ≤ T)
    (hnext : RandHaltsWithin w p ⟨nextPC, d'⟩ (T - (k + 1)) ∧
      RandInWAndFair w p W (T - (k + 1)) (.running ⟨nextPC, d'⟩) ∧
      (evalRand w p (T - (k + 1)) ⟨nextPC, d'⟩).map RandCfg.isAccept = target) :
    RandHaltsWithin w p ⟨pc, d⟩ T ∧
    RandInWAndFair w p W T (.running ⟨pc, d⟩) ∧
    (evalRand w p T ⟨pc, d⟩).map RandCfg.isAccept = target := by
  obtain ⟨hh, hW', hlaw⟩ := hnext
  have hrun_eq := hexec.runRand_jump (T := T) hcode hjmp fun z hz => by
    cases OracleComp.eq_of_mem_supportWith_pure hz; exact hkT
  simp only [pure_bind] at hrun_eq
  exact ⟨fun cfg hcfg => by rw [hrun_eq] at hcfg; exact hh cfg hcfg,
    hexec.randRunsInWriteSet_jump hcode hjmp fun z hz => by
      cases OracleComp.eq_of_mem_supportWith_pure hz; exact ⟨hkT, hW'⟩,
    by rw [evalRand, hrun_eq]; exact hlaw⟩

private theorem sim_branch_step {w q base stride T : ℕ}
    {Q : QuantumProgram .standard r} {W : Finset ℕ}
    {Inv : Data r → Data (r + 12) → Prop}
    {s₀ u : State r} {opt : Option ChannelOp} {d : Data (r + 12)} {target : PMF Bool}
    (hstride : stride1 ≤ stride) (hT : stride + 2 ≤ T)
    (hregs : ∀ {dc d'}, Inv dc d' → ∀ i : Fin r, d'.regs (regOrig i) = dc.regs i)
    (hlift : ∀ {o dc dc' d'}, dc.Bounded (w - 2) → o.eval (w - 2) dc = some dc' →
      Probe.writes (o.probes dc) ⊆ W → Inv dc d' →
      ∃ d'' k, ExecRandInW w (vmwWriteSet w q W) (liftClassicalOp o) d' (pure (d'', k)) ∧
        Inv dc' d'')
    (hblk_op : ∀ {pc o}, Q[pc]? = some (.op o) →
      (compileVMW Q).Contains (base + stride * pc)
        (padTo stride ((liftClassicalOp o).assemble (base + stride * pc) ++
          [.jump (base + stride * (pc + 1))])))
    (hblk_jmp : ∀ {pc targetPC}, Q[pc]? = some (.jump targetPC) →
      (compileVMW Q)[base + stride * pc]? = some (.jump (base + stride * targetPC)))
    (hblk_br : ∀ {pc cond targetPC}, Q[pc]? = some (.branch cond targetPC) →
      (compileVMW Q)[base + stride * pc]? =
        some (.branch (liftCond12 cond) (base + stride * targetPC)) ∧
      (compileVMW Q)[base + stride * pc + 1]? = some (.jump (base + stride * (pc + 1))))
    (hb : s₀.data.Bounded (w - 2)) (hinv : Inv s₀.data d)
    (hstep : QuantumStep (w - 2) q Q W s₀ u opt)
    (hnext_none : opt = none → ∀ {d' T'}, Inv u.data d' → T - stride ≤ T' →
      RandHaltsWithin w (compileVMW Q) ⟨base + stride * u.pc, d'⟩ T' ∧
      RandInWAndFair w (compileVMW Q) (vmwWriteSet w q W) T'
        (.running ⟨base + stride * u.pc, d'⟩) ∧
      (evalRand w (compileVMW Q) T' ⟨base + stride * u.pc, d'⟩).map RandCfg.isAccept = target)
    (hqop : ∀ qo, Q[s₀.pc]? = some (.qop qo) → (qo.resolve s₀.data).WellFormed q →
      opt = some (qo.resolve s₀.data) → u = ⟨s₀.pc + 1, s₀.data⟩ →
      RandHaltsWithin w (compileVMW Q) ⟨base + stride * s₀.pc, d⟩ T ∧
      RandInWAndFair w (compileVMW Q) (vmwWriteSet w q W) T
        (.running ⟨base + stride * s₀.pc, d⟩) ∧
      (evalRand w (compileVMW Q) T ⟨base + stride * s₀.pc, d⟩).map RandCfg.isAccept = target) :
    RandHaltsWithin w (compileVMW Q) ⟨base + stride * s₀.pc, d⟩ T ∧
    RandInWAndFair w (compileVMW Q) (vmwWriteSet w q W) T
      (.running ⟨base + stride * s₀.pc, d⟩) ∧
    (evalRand w (compileVMW Q) T ⟨base + stride * s₀.pc, d⟩).map RandCfg.isAccept = target := by
  cases hstep with
  | @op o d_cl' hget ho hWo =>
    have ⟨hcode, hjmp⟩ := contains_padTo_code_jump (hblk_op hget)
    obtain ⟨d', k, hexec, hinv'⟩ := hlift hb ho hWo hinv
    have hk : k + 1 ≤ stride :=
      (Nat.add_le_add_right (hexec.steps_le_size (d', k) rfl) 1).trans
        ((liftClassicalOp_size_le o).trans hstride)
    exact sim_step_pure_jump hcode hjmp hexec (by omega) (hnext_none rfl hinv' (by omega))
  | @jump targetPC hget =>
    exact sim_step_jump (hblk_jmp hget) (by omega)
      (hnext_none rfl hinv (by simp only [stride1] at hstride; omega))
  | @branch cond targetPC hget =>
    obtain ⟨hbr, hjmp⟩ := hblk_br hget
    exact sim_step_liftBranch (hregs hinv) hbr hjmp (by omega) fun k hk _ =>
      hnext_none rfl hinv (by simp only [stride1] at hstride; omega)
  | @qop qo hget hwf => exact hqop qo hget hwf rfl rfl

private theorem exec_fin0 {w q T : ℕ} (hw : 3 ≤ w) (hq : 0 < q)
    {Q : QuantumProgram .standard r} {W : Finset ℕ}
    {d_cl : Data r} {st : PairState q} {d : Data (r + 12)}
    (hinv : SimInv0 w q d_cl st d) (hT : 15 ≤ T) :
    RandHaltsWithin w (compileVMW Q) ⟨b0Final Q.length, d⟩ T ∧
    RandInWAndFair w (compileVMW Q) (vmwWriteSet w q W) T (.running ⟨b0Final Q.length, d⟩) ∧
    (evalRand w (compileVMW Q) T ⟨b0Final Q.length, d⟩).map RandCfg.isAccept =
      pairReadoutPMF q st := by
  have hcont := compileVMW_contains_fin0 Q
  unfold vmwFin0 at hcont
  have hcode : (compileVMW Q).Contains (b0Final Q.length)
      ((final0Code r).assemble (b0Final Q.length)) := hcont.append_left
  have hhalt_at : (compileVMW Q)[b0Final Q.length + (final0Code r).size]? =
      some (.halt (rTmp2 r)) := by
    have h1 := hcont.append_right
    rw [Code.length_assemble] at h1
    exact h1.head
  let d1 := d.set (rTmp0 r) (d.mem (2 ^ (w - 1)))
  let d2 := d1.set (rTmp1 r) 0
  have hinv2 : SimInv0 w q d_cl st d2 :=
    (hinv.set_tmp (t := rTmp0 r) (by simp [rTmp0]) _).set_tmp (t := rTmp1 r) (by simp [rTmp1]) _
  have hs1 : ExecRandInW w (vmwWriteSet w q W) (.op (.load (rTmp0 r) (rBase1 r)))
      d (pure (d1, 1)) :=
    .op (by simp [Op.eval, hinv.reg_base1, d1]) (by simp [Op.probes, Probe.writes])
  have hs2 := exec_const_zero (w := w) (W := vmwWriteSet w q W) (rTmp1 r) d1
  have hd2_fit1 : Fits w (d2.regs (rOne r)) := by
    rw [hinv2.reg_one]
    exact fits_one hw
  have hrun_code : ∃ m, ExecRandInW w (vmwWriteSet w q W) (final0Code r) d m ∧
      ((fun z => decide (z.1.regs (rTmp2 r) = 1)) <$> m).eval = pairReadoutPMF q st := by
    have hcoin_branch : ExecRandInW w (vmwWriteSet w q W) (.rand (rTmp2 r) (rOne r)) d2 _ :=
      .rand hd2_fit1 hinv2.reg_one
    have hcoin_eval := eval_rand_tmp2_fairCoin hinv2.reg_one
    have hattach {c_br : Code .standard (r + 12)} {mbr : ProbComp (Data (r + 12) × ℕ)}
        (hbr : ExecRandInW w (vmwWriteSet w q W) c_br d2 mbr) :
        ExecRandInW w (vmwWriteSet w q W)
          (seqCodes r [.op (.load (rTmp0 r) (rBase1 r)), .op (.const (rTmp1 r) 0), c_br]) d
          ((fun z => (z.1, 2 + z.2)) <$> mbr) := by
      have h := hs1.seq_pure (hs2.seq_pure hbr)
      simp only [Functor.map_map] at h
      have hfn : (fun z : Data (r + 12) × ℕ => (z.1, 1 + (1 + z.2))) = fun z => (z.1, 2 + z.2) :=
        funext fun z => by
          simp only [Prod.mk.injEq, true_and]
          omega
      simpa only [seqCodes, hfn] using h
    cases st with
    | dead =>
      have hal : ¬(Cond.eq (rAlive r) (rOne r)).Holds d2 := by
        simp [Cond.Holds, hinv2.pair_match, hinv2.reg_one]
      exact ⟨_, hattach (ExecRandInW.branch_neg hal hcoin_branch),
        by simpa only [Functor.map_map, pairReadoutPMF] using hcoin_eval⟩
    | alive x x' σ =>
      have hal : (Cond.eq (rAlive r) (rOne r)).Holds d2 := by
        simp [Cond.Holds, hinv2.pair_match.1, hinv2.reg_one]
      have hd2_t0 : d2.regs (rTmp0 r) = (x ⟨0, hq⟩).toNat := by
        have hmem0 := (hinv.pair_match.2.2.1 ⟨0, hq⟩ (Nat.two_pow_pos _)).1
        simp only [Nat.add_zero] at hmem0
        simp only [d2, set_regs_ne (rTmp0 r) (rTmp1 r), d1, Data.set_regs, Function.update_self,
          hmem0]
      by_cases hxx : x = x'
      · have hdiff0 : (Cond.eq (rDiff r) (rTmp1 r)).Holds d2 := by
          simp [Cond.Holds, hinv2.pair_match.2.2.2.2, hxx, d2, Data.set_regs]
        by_cases hx0 : x ⟨0, hq⟩ = true
        · have ht01 : (Cond.eq (rTmp0 r) (rOne r)).Holds d2 := by
            simp [Cond.Holds, hd2_t0, hx0, hinv2.reg_one]
          have hxor : ExecRandInW w (vmwWriteSet w q W)
              (.op (.bin .xor (rTmp2 r) (rSign r) (rOne r))) d2
              (pure (d2.set (rTmp2 r) (!σ).toNat, 1)) :=
            exec_bin
              (by simp only [BinOp.eval, hinv2.pair_match.2.1, hinv2.reg_one]; cases σ <;> decide)
              ((fits_one hw).of_le (Bool.toNat_le _))
          refine ⟨_, hattach (ExecRandInW.branch_pos hal (ExecRandInW.branch_pos hdiff0
            (ExecRandInW.branch_pos ht01 hxor))), ?_⟩
          rw [pairReadoutPMF, ite_eq_left ⟨hxx, hq, hx0⟩]
          simp only [map_pure, ProbComp.eval_pure, Data.set_regs, Function.update_self]
          cases σ <;> rfl
        · have ht01 : ¬(Cond.eq (rTmp0 r) (rOne r)).Holds d2 := by
            simp [Cond.Holds, hd2_t0, Bool.eq_false_iff.mpr hx0, hinv2.reg_one]
          refine ⟨_, hattach (ExecRandInW.branch_pos hal (ExecRandInW.branch_pos hdiff0
            (ExecRandInW.branch_neg ht01 hcoin_branch))), ?_⟩
          rw [pairReadoutPMF, ite_eq_right fun h => hx0 h.2.2]
          simpa only [Functor.map_map] using hcoin_eval
      · have hdiff0 : ¬(Cond.eq (rDiff r) (rTmp1 r)).Holds d2 := by
          simp only [Cond.Holds, hinv2.pair_match.2.2.2.2, d2, Data.set_regs, Function.update_self]
          obtain ⟨j, hj⟩ : ∃ j : Fin q, x j ≠ x' j :=
            Classical.not_forall.mp fun hall => hxx (funext hall)
          exact Nat.ne_of_gt
            (Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩)
        refine ⟨_, hattach (ExecRandInW.branch_pos hal
          (ExecRandInW.branch_neg hdiff0 hcoin_branch)), ?_⟩
        rw [pairReadoutPMF, ite_eq_right fun h => hxx h.1]
        simpa only [Functor.map_map] using hcoin_eval
  obtain ⟨m, hm, hlaw⟩ := hrun_code
  refine exec_final_halt hcode hhalt_at hm (fun z hz => ?_) hlaw
  have := hm.steps_le_size z hz
  rw [final0Code_size] at this
  omega

private theorem sim_branch0 {w q m : ℕ} (hw : 3 ≤ w) (hq : 0 < q)
    {Q : QuantumProgram .standard r} {W : Finset ℕ} :
    ∀ {s₀ t_end : State r} {ops : List ChannelOp} {st : PairState q} {d : Data (r + 12)} {T : ℕ},
      QuantumRunsInSpace (w - 2) q Q W s₀ t_end ops m →
      Q[t_end.pc]? = some .halt →
      s₀.data.Bounded (w - 2) →
      SimInv0 w q s₀.data st d →
      stride0 * m + 16 ≤ T →
      RandHaltsWithin w (compileVMW Q) ⟨b0Start + stride0 * s₀.pc, d⟩ T ∧
      RandInWAndFair w (compileVMW Q) (vmwWriteSet w q W) T
        (.running ⟨b0Start + stride0 * s₀.pc, d⟩) ∧
      (evalRand w (compileVMW Q) T ⟨b0Start + stride0 * s₀.pc, d⟩).map RandCfg.isAccept =
        (pairRunPMF q ops (PMF.pure st)).bind (pairReadoutPMF q) := by
  induction m with
  | zero =>
    intro s₀ t_end ops st d T hrun hhalt _ hinv hT
    cases hrun
    have hjmp : (compileVMW Q)[b0Start + stride0 * s₀.pc]? = some (.jump (b0Final Q.length)) :=
      (compileVMW_contains_block0 Q hhalt).head
    exact sim_step_jump hjmp (by omega) (by
      simpa only [pairRunPMF_nil, PMF.pure_bind] using
        exec_fin0 hw hq (Q := Q) (W := W) hinv (T := T - 1) (by omega))
  | succ m ih =>
    intro s₀ t_end ops st d T hrun hhalt hb hinv hT
    obtain ⟨u, opt, ops', hstep, hrest, rfl⟩ := QuantumRunsInSpace.head_elim hrun
    have hbu : u.data.Bounded (w - 2) := hstep.bounded hb
    refine sim_branch_step (base := b0Start) (stride := stride0)
      (Inv := fun dc d' => SimInv0 w q dc st d')
      (by simp [stride0, stride1]) (by simp only [stride0] at hT ⊢; omega)
      (fun h => h.regs_orig) (fun hb' ho' hW' hinv' => exec_liftClassicalOp_0 hw hb' ho' hW' hinv')
      (fun hget => by simpa only [compileBlock0] using compileVMW_contains_block0 Q hget)
      (fun hget => (compileVMW_contains_block0 Q hget).head)
      (fun hget => ⟨(compileVMW_contains_block0 Q hget).head,
        (compileVMW_contains_block0 Q hget).cons_tail.head⟩)
      hb hinv hstep
      (fun hopt {_ _} hinv' hT' => by
        subst hopt
        simpa only [Option.toList_none, List.nil_append] using
          ih hrest hhalt hbu hinv' (by simp only [stride0] at hT hT' ⊢; omega))
      (fun qo hget hwf hopt hu => by
        subst hopt; subst hu
        have hblk := compileVMW_contains_block0 Q hget
        unfold compileBlock0 at hblk
        obtain ⟨hcode, hjmp⟩ := contains_padTo_code_jump hblk
        obtain ⟨mStep, hexec, hsup, hlaw_step⟩ := exec_qopBranch0Code hw hb hinv qo hwf
        have hsz : ∀ z ∈ mStep.support, z.2 + 1 ≤ stride0 := fun z hz =>
          Nat.le_trans (Nat.add_le_add_right (hexec.steps_le_size z hz) 1)
            (qopBranch0Code_size_le qo)
        have hrun_eq := hexec.runRand_jump (T := T) hcode hjmp fun z hz =>
          (hsz z hz).trans (by simp only [stride0] at hT ⊢; omega)
        have hcont : ∀ z ∈ mStep.support,
            RandHaltsWithin w (compileVMW Q)
              ⟨b0Start + stride0 * (s₀.pc + 1), z.1⟩ (T - (z.2 + 1)) ∧
            RandInWAndFair w (compileVMW Q) (vmwWriteSet w q W) (T - (z.2 + 1))
              (.running ⟨b0Start + stride0 * (s₀.pc + 1), z.1⟩) ∧
            (evalRand w (compileVMW Q) (T - (z.2 + 1))
              ⟨b0Start + stride0 * (s₀.pc + 1), z.1⟩).map RandCfg.isAccept =
              (pairRunPMF q ops' (PMF.pure (extractPairState w q z.1))).bind
                (pairReadoutPMF q) := by
          intro z hz
          obtain ⟨st', hinv'⟩ := hsup z hz
          have h1 := ih hrest hhalt hbu hinv' (T := T - (z.2 + 1))
            (by have := hsz z hz; simp only [stride0] at hT this ⊢; omega)
          rwa [extractPairState_of_simInv0 hinv']
        refine ⟨fun cfg hcfg => by
            rw [hrun_eq] at hcfg
            obtain ⟨z, hz, hrc⟩ := OracleComp.mem_supportWith_bind_iff.mp hcfg
            exact (hcont z hz).1 cfg hrc,
          hexec.randRunsInWriteSet_jump hcode hjmp fun z hz =>
            ⟨(hsz z hz).trans (by simp only [stride0] at hT ⊢; omega), (hcont z hz).2.1⟩, ?_⟩
        rw [evalRand, hrun_eq, ProbComp.eval_bind, PMF.map_bind]
        have heq_bind :
            mStep.eval.bind (fun z =>
              (runRand w (compileVMW Q) (T - (z.2 + 1))
                (.running ⟨b0Start + stride0 * (s₀.pc + 1), z.1⟩)).eval.map RandCfg.isAccept) =
            mStep.eval.bind (fun z =>
              (pairRunPMF q ops' (PMF.pure (extractPairState w q z.1))).bind (pairReadoutPMF q)) :=
          Probability.PMF.bind_congr_on_support _ _ _ fun z hz =>
            (hcont z (ProbComp.support_eval mStep ▸ hz)).2.2
        rw [heq_bind]
        have hstep_bind :
            mStep.eval.bind (fun z =>
              (pairRunPMF q ops' (PMF.pure (extractPairState w q z.1))).bind (pairReadoutPMF q)) =
            (((fun z => extractPairState w q z.1) <$> mStep).eval).bind (fun st' =>
              (pairRunPMF q ops' (PMF.pure st')).bind (pairReadoutPMF q)) := by
          rw [ProbComp.eval_map, PMF.bind_map]; rfl
        rw [hstep_bind, hlaw_step]
        have hrun_bind : ∀ (l : List ChannelOp) (ν : PMF (PairState q)),
            ν.bind (fun s => pairRunPMF q l (PMF.pure s)) = pairRunPMF q l ν := by
          intro l; induction l with
          | nil => intro ν; simp
          | cons op l ihl =>
            intro ν
            simp only [pairRunPMF_cons, PMF.pure_bind]
            rw [← ihl (ν.bind (pairStepPMF q op)), PMF.bind_bind]
            exact Probability.PMF.bind_congr_on_support _ _ _ fun s _ => (ihl _).symm
        simp only [Option.toList_some, List.singleton_append, pairRunPMF_cons, PMF.pure_bind]
        rw [← PMF.bind_bind, hrun_bind])

private theorem exec_fin1 {w q T : ℕ} (hw : 3 ≤ w)
    {Q : QuantumProgram .standard r} {W : Finset ℕ}
    {d_cl : Data r} {alive : Bool} {d : Data (r + 12)}
    (hinv : SimInv1 w d_cl alive d) (hT : 11 ≤ T) :
    RandHaltsWithin w (compileVMW Q) ⟨b1Final Q.length, d⟩ T ∧
    RandInWAndFair w (compileVMW Q) (vmwWriteSet w q W) T (.running ⟨b1Final Q.length, d⟩) ∧
    (evalRand w (compileVMW Q) T ⟨b1Final Q.length, d⟩).map RandCfg.isAccept =
      if alive then shiftBranchPMF 0 else fairCoin := by
  have hcont := compileVMW_contains_fin1 Q
  unfold vmwFin1 at hcont
  have hcode := hcont.append_left
  have hhalt_at : (compileVMW Q)[b1Final Q.length + (final1Code r).size]? =
      some (.halt (rTmp2 r)) := by
    have h1 := hcont.append_right
    rw [Code.length_assemble] at h1
    exact h1.head
  let d1 := d.set (rTmp1 r) 0
  have hinv1 : SimInv1 w d_cl alive d1 := hinv.set_tmp (t := rTmp1 r) (by simp [rTmp1]) 0
  have hs1 := exec_const_zero (w := w) (W := vmwWriteSet w q W) (rTmp1 r) d
  have hd1_fit1 : Fits w (d1.regs (rOne r)) := by
    rw [hinv1.reg_one]
    exact fits_one hw
  have hrun_code : ∃ m, ExecRandInW w (vmwWriteSet w q W) (final1Code r) d m ∧
      ((fun z => decide (z.1.regs (rTmp2 r) = 1)) <$> m).eval =
        if alive then shiftBranchPMF 0 else fairCoin := by
    cases alive with
    | false =>
      have hal : ¬(Cond.eq (rAlive r) (rOne r)).Holds d1 := by
        simp [Cond.Holds, hinv1.reg_alive, hinv1.reg_one]
      have hbr := ExecRandInW.branch_neg (pos := seqCodes r
          [ .rand (rTmp0 r) (rOne r),
            .branch (.eq (rTmp0 r) (rTmp1 r)) (.op (.const (rTmp2 r) 0))
              (.rand (rTmp2 r) (rOne r)) ]) hal
        (.rand (W := vmwWriteSet w q W) (dst := rTmp2 r) (src := rOne r) hd1_fit1 hinv1.reg_one)
      exact ⟨_, by simpa only [final1Code, seqCodes] using hs1.seq_pure hbr,
        by simpa only [Functor.map_map, Bool.false_eq_true, ↓reduceIte] using
          eval_rand_tmp2_fairCoin hinv1.reg_one⟩
    | true =>
      have hal : (Cond.eq (rAlive r) (rOne r)).Holds d1 := by
        simp [Cond.Holds, hinv1.reg_alive, hinv1.reg_one]
      let m2 (d2 : Data (r + 12)) : ProbComp (Data (r + 12) × ℕ) :=
        if d2.regs (rTmp0 r) = 0 then pure (d2.set (rTmp2 r) 0, 2)
        else ProbComp.unifFin 1 >>= fun k => pure (d2.set (rTmp2 r) k.val, 3)
      have hinner := ExecRandInW.seq (.rand (W := vmwWriteSet w q W) (dst := rTmp0 r)
          (src := rOne r) hd1_fit1 hinv1.reg_one) (m₂ := m2) fun z hz => by
        supp_cases hz with ⟨k, rfl⟩
        have h1' := (hinv1.set_tmp (t := rTmp0 r) (by simp [rTmp0]) k.val).reg_one
        have ht1' : (d1.set (rTmp0 r) k.val).regs (rTmp1 r) = 0 := by
          simp only [set_regs_ne (rTmp1 r) (rTmp0 r), d1, Data.set_regs, Function.update_self]
        by_cases hk0 : k.val = 0
        · have hcond : (Cond.eq (rTmp0 r) (rTmp1 r)).Holds (d1.set (rTmp0 r) k.val) := by
            rw [Cond.holds_eq, ht1']
            simp [Data.set_regs, hk0]
          simpa only [m2, Data.set_regs, Function.update_self, hk0, ↓reduceIte, map_pure] using
            ExecRandInW.branch_pos (neg := .rand (rTmp2 r) (rOne r)) hcond
              (exec_const_zero (rTmp2 r) (d1.set (rTmp0 r) k.val))
        · have hcond : ¬(Cond.eq (rTmp0 r) (rTmp1 r)).Holds (d1.set (rTmp0 r) k.val) := by
            simp [Cond.Holds, ht1', hk0]
          have hr2 := ExecRandInW.branch_neg (pos := .op (.const (rTmp2 r) 0)) hcond
            (.rand (W := vmwWriteSet w q W) (dst := rTmp2 r) (src := rOne r)
              (by rw [h1']; exact fits_one hw) h1')
          rw [h1'] at hr2
          simpa only [m2, Data.set_regs, Function.update_self, hk0, ↓reduceIte, map_bind,
            map_pure] using hr2
      refine ⟨_, by simpa only [final1Code, seqCodes] using
          hs1.seq_pure (ExecRandInW.branch_pos (neg := .rand (rTmp2 r) (rOne r)) hal hinner), ?_⟩
      have h0 : ProbComp.eval (m2 (d1.set (rTmp0 r) 0) >>= fun x =>
          pure (decide (x.1.regs (rTmp2 r) = 1))) = PMF.pure false := by
        simp [m2, Data.set, ProbComp.eval_pure]
      have h1 : ProbComp.eval (m2 (d1.set (rTmp0 r) 1) >>= fun x =>
          pure (decide (x.1.regs (rTmp2 r) = 1))) = fairCoin := by
        have h1' := (hinv1.set_tmp (t := rTmp0 r) (by simp [rTmp0]) 1).reg_one
        have h := eval_rand_tmp2_fairCoin h1'
        rw [h1', ← bind_pure_comp] at h
        simpa only [m2, Data.set_regs, Function.update_self, one_ne_zero, ↓reduceIte,
          bind_assoc, pure_bind] using h
      simp only [↓reduceIte, shiftBranchPMF, map_bind, map_pure, bind_assoc, pure_bind]
      rw [hinv1.reg_one, ProbComp.eval_bind, ProbComp.eval_unifFin]
      ext b
      simp only [PMF.bind_apply, tsum_fintype, fairCoin, PMF.uniformOfFintype_apply,
        Fintype.card_fin, Fintype.card_bool, Nat.reduceAdd, Fin.sum_univ_two, Fintype.sum_bool,
        Fin.val_zero, Fin.val_one]
      rw [congrArg (fun ν : PMF Bool => ν b) h0, congrArg (fun ν : PMF Bool => ν b) h1]
      exact add_comm _ _
  obtain ⟨m, hm, hlaw⟩ := hrun_code
  refine exec_final_halt hcode hhalt_at hm (fun z hz => ?_) hlaw
  have := hm.steps_le_size z hz
  rw [final1Code_size] at this
  omega

private theorem sim_branch1_branching {w q T : ℕ} (hw : 3 ≤ w)
    {Q : QuantumProgram .standard r} {W : Finset ℕ}
    {s₀ : State r} {ops' : List ChannelOp} {d : Data (r + 12)}
    (hinv : SimInv1 w s₀.data true d) (hT : stride1 + 2 ≤ T)
    (hcode : (compileVMW Q).Contains (b1Start Q.length + stride1 * s₀.pc)
      ((branch1FlipCode r).assemble (b1Start Q.length + stride1 * s₀.pc)))
    (hjmp : (compileVMW Q)[b1Start Q.length + stride1 * s₀.pc + (branch1FlipCode r).size]? =
      some (.jump (b1Start Q.length + stride1 * (s₀.pc + 1))))
    (hnext : ∀ (alive' : Bool) {d' T'}, SimInv1 w s₀.data alive' d' → T - stride1 ≤ T' →
      RandHaltsWithin w (compileVMW Q) ⟨b1Start Q.length + stride1 * (s₀.pc + 1), d'⟩ T' ∧
      RandInWAndFair w (compileVMW Q) (vmwWriteSet w q W) T'
        (.running ⟨b1Start Q.length + stride1 * (s₀.pc + 1), d'⟩) ∧
      (evalRand w (compileVMW Q) T' ⟨b1Start Q.length + stride1 * (s₀.pc + 1), d'⟩).map
        RandCfg.isAccept =
        if alive' then shiftBranchPMF (ChannelOp.branchCount ops') else fairCoin) :
    RandHaltsWithin w (compileVMW Q) ⟨b1Start Q.length + stride1 * s₀.pc, d⟩ T ∧
    RandInWAndFair w (compileVMW Q) (vmwWriteSet w q W) T
      (.running ⟨b1Start Q.length + stride1 * s₀.pc, d⟩) ∧
    (evalRand w (compileVMW Q) T ⟨b1Start Q.length + stride1 * s₀.pc, d⟩).map RandCfg.isAccept =
      shiftBranchPMF (ChannelOp.branchCount ops' + 1) := by
  have hal : (Cond.eq (rAlive r) (rOne r)).Holds d := by
    simp [Cond.Holds, hinv.reg_alive, hinv.reg_one]
  have hexec := ExecRandInW.branch_pos (neg := noopCode r) hal
    (exec_coinKill hw (q := q) (W := W) hinv.reg_one)
  let nextPair (k : ℕ) : Data (r + 12) × ℕ :=
    if k = 1 then ((d.set (rTmp0 r) k).set (rAlive r) 0, 3) else (d.set (rTmp0 r) k, 4)
  have hsz : ∀ z ∈ ((fun z => (z.1, z.2 + 1)) <$>
      (ProbComp.unifFin 1 >>= fun k => pure (nextPair k.val))).support,
      z.2 + 1 ≤ stride1 :=
    fun z hz => Nat.le_trans (Nat.add_le_add_right (hexec.steps_le_size z hz) 1)
      branch1FlipCode_size_le
  have hrun_eq := hexec.runRand_jump (T := T) hcode hjmp fun z hz =>
    (hsz z hz).trans (by simp only [stride1] at hT ⊢; omega)
  have hinv_k : ∀ k : Fin 2, SimInv1 w s₀.data (decide (k.val = 0)) (nextPair k.val).1 := by
    intro k
    fin_cases k
    · simpa [nextPair] using hinv.set_tmp (t := rTmp0 r) (by simp [rTmp0]) 0
    · simpa [nextPair] using (hinv.set_tmp (t := rTmp0 r) (by simp [rTmp0]) 1).set_dead
  have hcont (k : Fin 2) :=
    hnext (decide (k.val = 0)) (hinv_k k) (T' := T - ((nextPair k.val).2 + 1 + 1))
      (by fin_cases k <;> simp only [nextPair, stride1, zero_ne_one, ↓reduceIte] at hT ⊢ <;> omega)
  refine ⟨fun cfg hcfg => by
      rw [hrun_eq] at hcfg
      simp only [map_bind, map_pure, bind_assoc, pure_bind] at hcfg
      obtain ⟨k, _, hrc⟩ := OracleComp.mem_supportWith_bind_iff.mp hcfg
      exact (hcont k).1 cfg hrc,
    hexec.randRunsInWriteSet_jump hcode hjmp fun z hz => by
      simp only [map_bind, map_pure] at hz
      supp_cases hz with ⟨k, rfl⟩
      exact ⟨by fin_cases k <;> simp only [stride1, zero_ne_one, ↓reduceIte] at hT ⊢ <;> omega,
        (hcont k).2.1⟩, ?_⟩
  rw [evalRand, hrun_eq]
  simp only [map_bind, map_pure, bind_assoc, pure_bind]
  rw [ProbComp.eval_bind, PMF.map_bind, ProbComp.eval_unifFin]
  simp only [shiftBranchPMF]
  ext b
  simp only [PMF.bind_apply, tsum_fintype, fairCoin, PMF.uniformOfFintype_apply,
    Fintype.card_fin, Fintype.card_bool, Nat.reduceAdd, Fin.sum_univ_two,
    Fintype.sum_bool, Fin.val_zero, Fin.val_one]
  have h0 := congrArg (fun ν : PMF Bool => ν b) (hcont 0).2.2
  have h1 := congrArg (fun ν : PMF Bool => ν b) (hcont 1).2.2
  simp only [nextPair, Fin.val_zero, Fin.val_one, decide_true, ↓reduceIte, one_ne_zero,
    decide_false, Bool.false_eq_true, zero_ne_one] at h0 h1 ⊢
  rw [evalRand] at h0 h1
  rw [h0, h1]
  exact add_comm _ _

private theorem sim_branch1 {w q m : ℕ} (hw : 3 ≤ w)
    {Q : QuantumProgram .standard r} {W : Finset ℕ} :
    ∀ {s₀ t_end : State r} {ops : List ChannelOp} {alive : Bool} {d : Data (r + 12)} {T : ℕ},
      QuantumRunsInSpace (w - 2) q Q W s₀ t_end ops m →
      Q[t_end.pc]? = some .halt →
      s₀.data.Bounded (w - 2) →
      SimInv1 w s₀.data alive d →
      stride1 * m + 12 ≤ T →
      RandHaltsWithin w (compileVMW Q) ⟨b1Start Q.length + stride1 * s₀.pc, d⟩ T ∧
      RandInWAndFair w (compileVMW Q) (vmwWriteSet w q W) T
        (.running ⟨b1Start Q.length + stride1 * s₀.pc, d⟩) ∧
      (evalRand w (compileVMW Q) T ⟨b1Start Q.length + stride1 * s₀.pc, d⟩).map RandCfg.isAccept =
        if alive then shiftBranchPMF (ChannelOp.branchCount ops) else fairCoin := by
  induction m with
  | zero =>
    intro s₀ t_end ops alive d T hrun hhalt _ hinv hT
    cases hrun
    have hjmp : (compileVMW Q)[b1Start Q.length + stride1 * s₀.pc]? =
        some (.jump (b1Final Q.length)) := (compileVMW_contains_block1 Q hhalt).head
    exact sim_step_jump hjmp (by omega) (by
      simpa only [ChannelOp.branchCount] using
        exec_fin1 hw (q := q) (Q := Q) (W := W) hinv (T := T - 1) (by omega))
  | succ m ih =>
    intro s₀ t_end ops alive d T hrun hhalt hb hinv hT
    obtain ⟨u, opt, ops', hstep, hrest, rfl⟩ := QuantumRunsInSpace.head_elim hrun
    have hbu : u.data.Bounded (w - 2) := hstep.bounded hb
    have hT_step : stride1 + 2 ≤ T := by
      simp only [stride1] at hT ⊢
      omega
    have hblk1 := fun {pc} {i} (h : Q[pc]? = some i) => compileVMW_contains_block1 Q h
    refine sim_branch_step (base := b1Start Q.length) (stride := stride1)
      (Inv := fun dc d' => SimInv1 w dc alive d') le_rfl hT_step (fun h => h.regs_orig)
      (fun hb' ho' hW' hinv' => exec_liftClassicalOp_1 hw hb' ho' hW' hinv')
      (fun hget => by simpa only [compileBlock1] using hblk1 hget)
      (fun hget => (hblk1 hget).head)
      (fun hget => ⟨(hblk1 hget).head, (hblk1 hget).cons_tail.head⟩)
      hb hinv hstep
      (fun hopt {_ _} hinv' hT' => by
        subst hopt
        simpa only [Option.toList_none, List.nil_append] using
          ih hrest hhalt hbu hinv' (by simp only [stride1] at hT hT' ⊢; omega))
      (fun qo hget _ hopt hu => by
        subst hopt
        subst hu
        have hblk := hblk1 hget
        have hcase :
            (compileBlock1 (b1Start Q.length) (b1Final Q.length) s₀.pc (.qop qo) =
              padTo stride1 ((branch1FlipCode r).assemble (b1Start Q.length + stride1 * s₀.pc) ++
                [.jump (b1Start Q.length + stride1 * (s₀.pc + 1))]) ∧
             ChannelOp.branchCount ((qo.resolve s₀.data) :: ops') =
               ChannelOp.branchCount ops' + 1) ∨
            (compileBlock1 (b1Start Q.length) (b1Final Q.length) s₀.pc (.qop qo) =
              padTo stride1 [.jump (b1Start Q.length + stride1 * (s₀.pc + 1))] ∧
             ChannelOp.branchCount ((qo.resolve s₀.data) :: ops') =
               ChannelOp.branchCount ops') := by
          cases qo <;> simp [compileBlock1, QuantumRegOp.resolve, ChannelOp.branchCount]
        simp only [Option.toList_some, List.singleton_append]
        rcases hcase with ⟨hblk_eq, hbc⟩ | ⟨hblk_eq, hbc⟩
        · rw [hblk_eq] at hblk
          obtain ⟨hcode, hjmp⟩ := contains_padTo_code_jump hblk
          cases alive with
          | false =>
            have hal : ¬(Cond.eq (rAlive r) (rOne r)).Holds d := by
              simp [Cond.Holds, hinv.reg_alive, hinv.reg_one]
            have hexec : ExecRandInW w (vmwWriteSet w q W) (branch1FlipCode r) d (pure (d, 3)) := by
              simpa only [branch1FlipCode, map_pure] using ExecRandInW.branch_neg hal (exec_noop d)
            exact sim_step_pure_jump hcode hjmp hexec (by simp only [stride1] at hT ⊢; omega) (by
              simpa only [Bool.false_eq_true, ↓reduceIte] using
                ih hrest hhalt hbu hinv (T := T - 4) (by simp only [stride1] at hT ⊢; omega))
          | true =>
            simpa only [↓reduceIte, hbc] using
              sim_branch1_branching hw hinv hT_step hcode hjmp fun alive' {_ _} hinv' hT' =>
                ih hrest hhalt hbu hinv' (by simp only [stride1] at hT hT' ⊢; omega)
        · rw [hblk_eq] at hblk
          exact sim_step_jump hblk.head (by simp only [stride1] at hT ⊢; omega) (by
            simpa only [hbc] using
              ih hrest hhalt hbu hinv (T := T - 1) (by simp only [stride1] at hT ⊢; omega)))

private theorem exec_setupCode {w q : ℕ} (hw : 3 ≤ w) {W : Finset ℕ} {input : List ℕ}
    (hfit : InputFits (w - 2) input) :
    ∃ d10 : Data (r + 12),
      ExecRandInW w (vmwWriteSet w q W) (setupCode r) (Data.init input)
        (ProbComp.unifFin 1 >>= fun k => pure (d10.set (rTmp0 r) k.val, 11)) ∧
      SimInv0 w q (Data.init input) (.alive (inputState q []) (inputState q []) false) d10 ∧
      SimInv1 w (Data.init input) true d10 := by
  let d0 : Data (r + 12) := Data.init input
  let d1 := d0.set (rOne r) 1
  let d2 := d1.set (rTmp0 r) w
  let d3 := d2.set (rTmp1 r) (w - 1)
  let d4 := d3.set (rBase1 r) (2 ^ (w - 1))
  let d5 := d4.set (rTmp1 r) (w - 2)
  let d6 := d5.set (rTmp2 r) (2 ^ (w - 2))
  let d7 := d6.set (rBase2 r) (2 ^ (w - 1) + 2 ^ (w - 2))
  let d8 := d7.set (rSign r) 0
  let d9 := d8.set (rAlive r) 1
  let d10 := d9.set (rDiff r) 0
  have hd10_one : d10.regs (rOne r) = 1 := by
    simp [d10, d9, d8, d7, d6, d5, d4, d3, d2, d1, set_regs_ne (rOne r) (rDiff r),
      set_regs_ne (rOne r) (rAlive r), set_regs_ne (rOne r) (rSign r),
      set_regs_ne (rOne r) (rBase2 r), set_regs_ne (rOne r) (rTmp2 r),
      set_regs_ne (rOne r) (rTmp1 r), set_regs_ne (rOne r) (rBase1 r),
      set_regs_ne (rOne r) (rTmp0 r), Data.set_regs]
  have h1 : ExecRandInW w (vmwWriteSet w q W) (.op (.const (rOne r) 1)) d0 (pure (d1, 1)) :=
    .op (by simp [Op.eval, Data.put_of_fits (fits_one hw), d1]) (by simp [Op.probes, Probe.writes])
  have h2 : ExecRandInW w (vmwWriteSet w q W) (.op (.width (rTmp0 r))) d1 (pure (d2, 1)) :=
    .op (Op.eval_alu_eq_some.mpr ⟨w, rfl, Nat.lt_two_pow_self, rfl⟩)
      (by simp [Op.width, Op.probes, Probe.writes])
  have h3 : ExecRandInW w (vmwWriteSet w q W)
      (.op (.bin .sub (rTmp1 r) (rTmp0 r) (rOne r))) d2 (pure (d3, 1)) :=
    exec_bin (by simp [d2, set_regs_ne (rOne r) (rTmp0 r), d1, Data.set_regs])
      (Fits.of_le Nat.lt_two_pow_self (by omega))
  have h4 : ExecRandInW w (vmwWriteSet w q W)
      (.op (.bin .shiftLeft (rBase1 r) (rOne r) (rTmp1 r))) d3 (pure (d4, 1)) :=
    exec_bin (by simp [d3, d2, set_regs_ne (rOne r) (rTmp1 r), set_regs_ne (rOne r) (rTmp0 r),
      d1, Data.set_regs, Nat.shiftLeft_eq]) (Nat.pow_lt_pow_right Nat.one_lt_two (by omega))
  have h5 : ExecRandInW w (vmwWriteSet w q W)
      (.op (.bin .sub (rTmp1 r) (rTmp1 r) (rOne r))) d4 (pure (d5, 1)) :=
    exec_bin (by
      simp only [BinOp.eval, d4, d3, d2, set_regs_ne (rTmp1 r) (rBase1 r),
        set_regs_ne (rOne r) (rBase1 r), set_regs_ne (rOne r) (rTmp1 r),
        set_regs_ne (rOne r) (rTmp0 r), d1, Data.set_regs, Function.update_self]
      omega) (Fits.of_le Nat.lt_two_pow_self (by omega))
  have h6 : ExecRandInW w (vmwWriteSet w q W)
      (.op (.bin .shiftLeft (rTmp2 r) (rOne r) (rTmp1 r))) d5 (pure (d6, 1)) :=
    exec_bin (by simp [d5, d4, d3, d2, set_regs_ne (rOne r) (rTmp1 r),
      set_regs_ne (rOne r) (rBase1 r), set_regs_ne (rOne r) (rTmp0 r),
      d1, Data.set_regs, Nat.shiftLeft_eq]) (Nat.pow_lt_pow_right Nat.one_lt_two (by omega))
  have h7 : ExecRandInW w (vmwWriteSet w q W)
      (.op (.bin .add (rBase2 r) (rBase1 r) (rTmp2 r))) d6 (pure (d7, 1)) :=
    exec_bin (by simp [d6, d5, set_regs_ne (rBase1 r) (rTmp2 r),
      set_regs_ne (rBase1 r) (rTmp1 r), d4, Data.set_regs]) (two_pow_sub_two_add_lt hw)
  have h8 := exec_const_zero (w := w) (W := vmwWriteSet w q W) (rSign r) d7
  have h9 : ExecRandInW w (vmwWriteSet w q W) (.op (.const (rAlive r) 1)) d8 (pure (d9, 1)) :=
    .op (by simp [Op.eval, Data.put_of_fits (fits_one hw), d9]) (by simp [Op.probes, Probe.writes])
  have h10 := exec_const_zero (w := w) (W := vmwWriteSet w q W) (rDiff r) d9
  have h11 : ExecRandInW w (vmwWriteSet w q W) (.rand (rTmp0 r) (rOne r)) d10
      (ProbComp.unifFin 1 >>= fun k => pure (d10.set (rTmp0 r) k.val, 1)) := by
    have hr := ExecRandInW.rand (W := vmwWriteSet w q W) (dst := rTmp0 r) (src := rOne r)
      (by rw [hd10_one]; exact fits_one hw) hd10_one
    rwa [hd10_one] at hr
  have hpow : 2 ^ (w - 2) ≤ 2 ^ (w - 1) := Nat.pow_le_pow_right Nat.two_pos (by omega)
  have hmem_zero : ∀ a ≥ 2 ^ (w - 1), d0.mem a = 0 := fun a ha => by
    have hlen : input.length < 2 ^ (w - 2) := hfit.1
    cases a with
    | zero => exact absurd (Nat.two_pow_pos (w - 1)) (by omega)
    | succ j =>
      change input.getD j 0 = 0
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (show input.length ≤ j by omega)]
  have hinv0 : SimInv0 w q (Data.init input)
      (.alive (inputState q []) (inputState q []) false) d10 :=
    ⟨fun i => by
        simp [d10, d9, d8, d7, d6, d5, d4, d3, d2, d1, d0,
          set_regs_ne (regOrig i) (rDiff r), set_regs_ne (regOrig i) (rAlive r),
          set_regs_ne (regOrig i) (rSign r), set_regs_ne (regOrig i) (rBase2 r),
          set_regs_ne (regOrig i) (rTmp2 r), set_regs_ne (regOrig i) (rTmp1 r),
          set_regs_ne (regOrig i) (rBase1 r), set_regs_ne (regOrig i) (rTmp0 r),
          set_regs_ne (regOrig i) (rOne r), Data.init],
      fun _ _ => rfl, hd10_one,
      by simp [d10, d9, d8, d7, d6, d5, d4, set_regs_ne (rBase1 r) (rDiff r),
          set_regs_ne (rBase1 r) (rAlive r), set_regs_ne (rBase1 r) (rSign r),
          set_regs_ne (rBase1 r) (rBase2 r), set_regs_ne (rBase1 r) (rTmp2 r),
          set_regs_ne (rBase1 r) (rTmp1 r), Data.set_regs],
      by simp [d10, d9, d8, d7, set_regs_ne (rBase2 r) (rDiff r),
          set_regs_ne (rBase2 r) (rAlive r), set_regs_ne (rBase2 r) (rSign r), Data.set_regs],
      ⟨by simp [d10, d9, set_regs_ne (rAlive r) (rDiff r), Data.set_regs],
       by simp [d10, d9, d8, set_regs_ne (rSign r) (rDiff r), set_regs_ne (rSign r) (rAlive r),
           Data.set_regs],
       fun j _ => ⟨by simpa [d10, d9, d8, d7, d6, d5, d4, d3, d2, d1, inputState] using
             hmem_zero (2 ^ (w - 1) + j.val) (by omega),
           by simpa [d10, d9, d8, d7, d6, d5, d4, d3, d2, d1, inputState] using
             hmem_zero (2 ^ (w - 1) + 2 ^ (w - 2) + j.val) (by omega)⟩,
       fun _ _ => by simp [inputState], by simp [d10, Data.set]⟩⟩
  exact ⟨d10, by simpa only [setupCode, seqCodes, Functor.map_map, map_bind, map_pure] using
      h1.seq_pure (h2.seq_pure (h3.seq_pure (h4.seq_pure (h5.seq_pure
        (h6.seq_pure (h7.seq_pure (h8.seq_pure (h9.seq_pure (h10.seq_pure h11))))))))),
    hinv0, ⟨hinv0.regs_orig, hinv0.mem_low, hinv0.reg_one, hinv0.pair_match.1⟩⟩

private theorem sim_compileVMW {w q n T : ℕ} (hw : 3 ≤ w) (hq : 0 < q)
    {Q : QuantumProgram .standard r} {W : Finset ℕ} {input : List ℕ} {ops : List ChannelOp}
    (hfit : InputFits (w - 2) input)
    (hex : QuantumExecInSpace (w - 2) q Q W (.init input) ops n)
    (hT : stride0 * n + 32 ≤ T) :
    RandHaltsWithin w (compileVMW Q) (.init input) T ∧
    RandInWAndFair w (compileVMW Q) (vmwWriteSet w q W) T (.running (.init input)) ∧
    randAcceptProb w (compileVMW Q) T input = ((vmwAcceptPMF q ops) true).toReal := by
  obtain ⟨t_end, m, hrun, hhalt, rfl⟩ := hex
  have hcont := compileVMW_contains_setup Q
  unfold vmwSetup at hcont
  have hcode : (compileVMW Q).Contains 0 ((setupCode r).assemble 0) := hcont.append_left
  have hbr : (compileVMW Q)[11]? =
      some (.branch (.eq (rTmp0 r) (rOne r)) (b1Start Q.length)) := by
    have h1 := hcont.append_right
    rw [Code.length_assemble, setupCode_size] at h1
    exact h1.head
  have hjmp : (compileVMW Q)[12]? = some (.jump b0Start) := by
    have h1 := hcont.append_right.cons_tail
    rw [Code.length_assemble, setupCode_size] at h1
    exact h1.head
  obtain ⟨d10, hsetup_det, hinv10_0, hinv10_1⟩ := exec_setupCode hw (q := q) (W := W) hfit
  have hinv0 := hinv10_0.set_tmp (t := rTmp0 r) (by simp [rTmp0]) 0
  have hinv1 := hinv10_1.set_tmp (t := rTmp0 r) (by simp [rTmp0]) 1
  have hb_init : (State.init input : State r).data.Bounded (w - 2) := Data.Bounded.init hfit
  have hb0 := sim_branch0 hw hq hrun hhalt hb_init hinv0 (T := T - 13)
    (by simp only [stride0] at hT ⊢; omega)
  have hb1 := sim_branch1 hw hrun hhalt hb_init hinv1 (T := T - 12)
    (by simp only [stride0, stride1] at hT ⊢; omega)
  simp only [State.init, Nat.mul_zero, Nat.add_zero] at hb0 hb1
  have hnc : ¬(Cond.eq (rTmp0 r) (rOne r)).Holds (d10.set (rTmp0 r) 0) := by
    simp only [Cond.Holds, hinv0.reg_one, Data.set_regs, Function.update_self]
    decide
  have hc : (Cond.eq (rTmp0 r) (rOne r)).Holds (d10.set (rTmp0 r) 1) := by
    simp only [Cond.Holds, hinv1.reg_one, Data.set_regs, Function.update_self]
  have hrem0 : T - 11 = (T - 13 + 1) + 1 := by
    simp only [stride0] at hT
    omega
  have hrem1 : T - 11 = (T - 12) + 1 := by
    simp only [stride0] at hT
    omega
  have hrun_top : runRand w (compileVMW Q) T (.running (.init input)) =
      (ProbComp.unifFin 1 >>= fun k =>
        if k.val = 1 then
          runRand w (compileVMW Q) (T - 12) (.running ⟨b1Start Q.length, d10.set (rTmp0 r) 1⟩)
        else
          runRand w (compileVMW Q) (T - 13) (.running ⟨b0Start, d10.set (rTmp0 r) 0⟩)) := by
    have ha := hsetup_det.execRand.runRand_assemble (T := T) hcode fun z hz => by
      supp_cases hz with ⟨_, rfl⟩
      simp only [stride0] at hT
      omega
    change runRand w (compileVMW Q) T (.running ⟨0, Data.init input⟩) = _
    rw [ha, bind_assoc]
    refine OracleComp.bind_congr_on_support fun k _ => ?_
    simp only [pure_bind, Nat.zero_add, setupCode_size]
    fin_cases k
    · rw [hrem0, runRand_succ, stepRand_branch hbr, pure_bind, ite_eq_right hnc,
        runRand_succ, stepRand_jump hjmp, pure_bind]
      simp
    · rw [hrem1, runRand_succ, stepRand_branch hbr, pure_bind, ite_eq_left hc]
      simp
  refine ⟨fun cfg hcfg => by
      rw [hrun_top] at hcfg
      obtain ⟨k, _, hrc⟩ := OracleComp.mem_supportWith_bind_iff.mp hcfg
      fin_cases k
      · simp only [zero_ne_one, ↓reduceIte] at hrc
        exact hb0.1 cfg hrc
      · simp only [↓reduceIte] at hrc
        exact hb1.1 cfg hrc,
    hsetup_det.randRunsInWriteSet_assemble hcode fun z hz => by
      supp_cases hz with ⟨k, rfl⟩
      refine ⟨by simp only [stride0] at hT; omega, ?_⟩
      simp only [Nat.zero_add, setupCode_size]
      fin_cases k
      · rw [hrem0]
        exact randInWAndFair_branch hbr
          (by simpa only [hnc, ↓reduceIte] using randInWAndFair_jump hjmp hb0.2.1)
      · rw [hrem1]
        exact randInWAndFair_branch hbr (by simpa only [hc, ↓reduceIte] using hb1.2.1), ?_⟩
  unfold randAcceptProb
  have hlaw_all : (evalRand w (compileVMW Q) T (.init input)).map RandCfg.isAccept =
      vmwAcceptPMF q ops := by
    rw [evalRand, hrun_top, ProbComp.eval_bind, PMF.map_bind, ProbComp.eval_unifFin, vmwAcceptPMF]
    ext b
    simp only [PMF.bind_apply, tsum_fintype, fairCoin, PMF.uniformOfFintype_apply,
      Fintype.card_fin, Fintype.card_bool, Nat.reduceAdd, Fin.sum_univ_two, Fintype.sum_bool,
      Fin.val_zero, Fin.val_one, zero_ne_one, ↓reduceIte, Bool.false_eq_true]
    have h0 := congrArg (fun ν : PMF Bool => ν b) hb0.2.2
    have h1 := congrArg (fun ν : PMF Bool => ν b) hb1.2.2
    simp only [evalRand, PMF.bind_apply, tsum_fintype, ↓reduceIte] at h0 h1
    rw [h0, h1, pairInit]
    exact add_comm _ _
  rw [hlaw_all]

end VMWCompiler

/-! ### Section 4: Headline van Melkebeek–Watson inclusion theorems -/

variable {α : Type} {enc : α ↪ List Bool}

private theorem inputFits_bits_of_logWidth {k w : ℕ} (hk : 0 < k) (bs : List Bool)
    (hw : logWidth k bs.length ≤ w) :
    InputFits w (bs.map Bool.toNat) := by
  have h1 : bs.length < 2 ^ (Nat.log 2 bs.length + 1) :=
    Nat.lt_pow_succ_log_self Nat.one_lt_two bs.length
  have h2 : Nat.log 2 bs.length + 1 ≤ w := by
    have hle : 1 * (Nat.log 2 bs.length + 1) ≤ k * (Nat.log 2 bs.length + 1) :=
      Nat.mul_le_mul_right _ hk
    have : logWidth k bs.length = k * (Nat.log 2 bs.length + 1) := rfl
    omega
  refine ⟨?_, fun v hv => ?_⟩
  · simp only [List.length_map]
    exact h1.trans_le (Nat.pow_le_pow_right Nat.two_pos h2)
  · obtain ⟨b, _, rfl⟩ := List.mem_map.mp hv
    have hb : b.toNat < 2 ^ 1 := by cases b <;> decide
    exact hb.trans_le (Nat.pow_le_pow_right Nat.two_pos (by omega))

/-- **Tight fair-coin word-RAM van Melkebeek–Watson simulation over `{H, NOT, CNOT, Toffoli}` with
mid-circuit measurements, resets, and local classical control:** every language in
`BQTISP_RAM .standard enc t s` (measurement-oblivious deterministic word-RAM controller, real
dyadic gate basis, word-space `W.card + q`) is decided by a fair-coin unbounded-error randomized
word-RAM program in `FairPrTISP_RAM .standard enc t s` with constant-factor word-RAM time and space
overhead and zero ancilla blowup (word-RAM real-basis specialization following
[vanMelkebeekWatson2012]). -/
theorem BQTISP_RAM_subset_FairPrTISP_RAM {t s : ℕ → ℕ} :
    BQTISP_RAM .standard enc t s ⊆ FairPrTISP_RAM .standard enc t s := by
  rintro A ⟨c, k, hk, r, Q, hQ, _⟩
  refine ⟨40 * c + 32, k + 2, by omega, r + 12, compileVMW Q, fun a w hw _ => ?_,
    inputAdmissible_of_widthIndependent _ _⟩
  have hw_sim : logWidth k (enc a).length ≤ w - 2 := by
    unfold logWidth at hw ⊢
    have hpos : 1 ≤ Nat.log 2 (enc a).length + 1 := Nat.succ_pos _
    have hmul : (k + 2) * (Nat.log 2 (enc a).length + 1) =
        k * (Nat.log 2 (enc a).length + 1) + 2 * (Nat.log 2 (enc a).length + 1) := by ring
    omega
  have hw3 : 3 ≤ w := by
    unfold logWidth at hw; have hpos : 1 ≤ Nat.log 2 (enc a).length + 1 := Nat.succ_pos _; nlinarith
  have hfit_sim : InputFits (w - 2) ((enc a).map Bool.toNat) :=
    inputFits_bits_of_logWidth hk (enc a) hw_sim
  obtain ⟨q, n, W, ops, hq, hex, hn, hcard, hyes, hno⟩ := hQ a (w - 2) hw_sim hfit_sim
  dsimp only at hn hcard ⊢
  have hT_le : stride0 * n + 32 ≤ (40 * c + 32) * t (enc a).length + (40 * c + 32) := by
    have h1 : 40 * n ≤ 40 * (c * t (enc a).length + c) := Nat.mul_le_mul_left 40 hn
    have h2 : (40 * c + 32) * t (enc a).length + (40 * c + 32) =
        40 * (c * t (enc a).length + c) + 32 * t (enc a).length + 32 := by ring
    simp only [stride0]; omega
  obtain ⟨hhalt, ⟨hW', hfair'⟩, hprob⟩ := sim_compileVMW hw3 hq hfit_sim hex hT_le
  refine ⟨vmwWriteSet w q W, hhalt, hW', hfair', ?_, ?_⟩
  · have hWcard := card_vmwWriteSet_le w q W
    have h1 : W.card + 2 * q ≤ 2 * (W.card + q) := by omega
    have h2 : 2 * (W.card + q) ≤ 2 * (c * s (enc a).length + c) := Nat.mul_le_mul_left 2 hcard
    have h3 : (40 * c + 32) * s (enc a).length + (40 * c + 32) =
        2 * (c * s (enc a).length + c) + (38 * c + 32) * s (enc a).length + (38 * c + 32) := by
      ring
    omega
  · rw [hprob, half_lt_vmwAcceptProb_iff hq hex.wellFormed]
    exact ⟨fun ha => by have := hyes ha; linarith,
      fun hgt => by by_contra ha; have := hno ha; linarith⟩

/-- **Tight word-RAM van Melkebeek–Watson simulation (`BQTISP_RAM ⊆ PrTISP_RAM`):** immediate
corollary of `BQTISP_RAM_subset_FairPrTISP_RAM` (following [vanMelkebeekWatson2012]). -/
theorem BQTISP_RAM_subset_PrTISP_RAM {t s : ℕ → ℕ} :
    BQTISP_RAM .standard enc t s ⊆ PrTISP_RAM .standard enc t s :=
  BQTISP_RAM_subset_FairPrTISP_RAM.trans FairPrTISP_RAM_subset_PrTISP_RAM

end Cslib.Complexity
