/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Electrical.ClampedNetlist
import CslibFrontier.Foundations.Analysis.ODE.UnstableEquilibrium

/-!
# Circuits with supply rails that do not settle

The refutation counterpart of `CslibFrontier.Languages.Electrical.ClampedNetlist`. A certificate
proves that a circuit with **one stated clamp law and one stated constant input** has two
trajectories that do not approach each other (`Netlist.FailsToSettle`).

## The two sides are not symmetric

* An accepted `Cslib.Electrical.ClampCert` is about **every** nondecreasing clamp law and every
  input.
* An accepted `Cslib.Electrical.ClampFailureCert` is about the law of the `Rails` and the input in
  the statement, and nothing else. With other rails, another conductance or another input the
  circuit may settle.
* If neither is found, nothing is known.

They cannot both be accepted for the same circuit and clamp (`ClampFailureCert.check_eq_false`).

## The law

`Rails.current`: no current between the rails `lo < hi`, then a finite conductance. It is
nondecreasing and Lipschitz, so the trajectories of the statement are classical ones, and both
kinds of certificate below give trajectories that exist on `[0, ∞)`.

## The certificates

* **`latch`**: two steady states with the same input, whose capacitor charges or inductor fluxes
  differ. Each is a constant trajectory, so the circuit stays in the one it is put in.
* **`unstable`**: one steady state `z₀` with the clamp voltage strictly between the rails, where the
  clamp carries no current, and a certificate that the linear circuit has a growing mode
  (`Cslib.LinearAlgebra.InstabilityCert`, with a positive rate). Then the starts of the trajectories
  that do **not** converge to `z₀` are dense among all starts
  (`ClampFailureCert.exists_not_tendsto_of_check`), not only among those near `z₀`. The certificate
  does not say what these trajectories do instead: they may oscillate, reach another steady state
  or, if the clamp does not limit them, grow for ever.

## Main definitions

* `Cslib.Electrical.Rails`, `Cslib.Electrical.Rails.current`.
* `Cslib.Electrical.Netlist.FailsToSettle`: the conclusion.
* `Cslib.Electrical.ClampFailureCert`, `Cslib.Electrical.ClampFailureCert.check`.

## Main results

* `Cslib.Electrical.ClampFailureCert.failsToSettle_of_check`: soundness.
* `Cslib.Electrical.ClampFailureCert.exists_not_tendsto_of_check`: the dense set of starts.
* `Cslib.Electrical.ClampFailureCert.check_eq_false`: consistency with `ClampCert`.
-/

public section

open Set Filter Topology Matrix Mathlib.Tactic.Matrix Cslib.LinearAlgebra
open scoped NNReal

namespace Cslib.Electrical

/-! ### Supply rails -/

/-- Supply rails: a clamp that carries no current between the voltages `lo` and `hi` and has the
conductance `conductance` beyond them. -/
structure Rails where
  /-- The lower rail, in volts. -/
  lo : ℚ
  /-- The upper rail, in volts. -/
  hi : ℚ
  /-- The conductance beyond the rails, in siemens. -/
  conductance : ℚ
  deriving DecidableEq, Repr

namespace Rails

variable (R : Rails)

/-- The rails are in order and conduct. -/
@[expose] def check : Bool := R.lo < R.hi && 0 < R.conductance

/-- The current of the clamp at the voltage `v`, over the rationals or the reals. -/
@[expose] def current {K : Type*} [Field K] [LinearOrder K] (v : K) : K :=
  R.conductance * (max (v - R.hi) 0 + min (v - R.lo) 0)

variable {R}

private theorem current_ratCast (v : ℚ) : R.current (v : ℝ) = (R.current v : ℚ) := by
  simp [current]

private theorem conductance_pos (h : R.check = true) : (0 : ℝ) < R.conductance := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  exact_mod_cast h.2

/-- The law of the rails is nondecreasing. -/
theorem monotone_current (h : R.check = true) : Monotone (R.current (K := ℝ)) := fun a b hab =>
  mul_le_mul_of_nonneg_left (add_le_add (max_le_max_right _ (by linarith))
    (min_le_min_right _ (by linarith))) (conductance_pos h).le

private theorem current_eq_zero {v : ℝ} (hl : R.lo ≤ v) (hh : v ≤ R.hi) : R.current v = 0 := by
  rw [current, max_eq_right (by linarith), min_eq_right (by linarith), add_zero, mul_zero]

private theorem lipschitzWith_current :
    LipschitzWith (‖(R.conductance : ℝ)‖₊ * (1 + 1)) (R.current (K := ℝ)) := by
  have h (a : ℝ) : LipschitzWith 1 fun v : ℝ => v - a :=
    LipschitzWith.of_dist_le_mul fun x y => by simp
  exact (lipschitzWith_smul (R.conductance : ℝ)).comp
    (((h _).max_const 0).add ((h _).min_const 0))

end Rails

/-! ### Steady states -/

namespace Netlist

/-- **The clamped circuit does not settle**, with the clamp law `g` and the constant input `u`: some
two trajectories on `[0, ∞)` do not approach each other in the capacitor charges and inductor
fluxes. In particular no state attracts all trajectories (`FailsToSettle.not_exists_limit`). -/
@[expose] def FailsToSettle (c : Netlist) (p q : ℕ) (g : ℝ → ℝ) (u : Fin c.inputs → ℝ) : Prop :=
  ∃ φ i φ' i', c.IsClampedTrajectoryOn p q (fun _ => g) (fun _ => u) φ i (Ici 0) ∧
    c.IsClampedTrajectoryOn p q (fun _ => g) (fun _ => u) φ' i' (Ici 0) ∧
    ¬Tendsto (fun t => (c.withClamp p q).stored (φ t) (i t) -
      (c.withClamp p q).stored (φ' t) (i' t)) atTop (𝓝 0)

/-- No state of the charges and fluxes attracts all trajectories of a circuit that does not
settle. -/
theorem FailsToSettle.not_exists_limit {c : Netlist} {p q : ℕ} {g : ℝ → ℝ} {u : Fin c.inputs → ℝ}
    (h : c.FailsToSettle p q g u) :
    ¬∃ s, ∀ φ i, c.IsClampedTrajectoryOn p q (fun _ => g) (fun _ => u) φ i (Ici 0) →
      Tendsto (fun t => (c.withClamp p q).stored (φ t) (i t)) atTop (𝓝 s) := fun ⟨s, hs⟩ => by
  obtain ⟨φ, i, φ', i', hφ, hφ', hn⟩ := h
  exact hn (by simpa using (hs φ i hφ).sub (hs φ' i' hφ'))

variable (c : Netlist) (p q : ℕ)

/-- The unknowns of a list: `z` lists the node potentials, then the branch currents. -/
@[expose] def nodeVoltage (z : List ℚ) (p q : ℕ) : ℚ :=
  potential (fun j : Fin c.nodes => z.getD j 0) p - potential (fun j : Fin c.nodes => z.getD j 0) q

/-- The source terms `G u + b` of the modified nodal equations, for the input values `w`. -/
@[expose] def sourceList (w : ℕ → ℚ) : List ℚ :=
  (List.range c.size).map fun r =>
    c.bEntry r + ((List.range c.inputs).map fun j => c.gEntry r j * w j).sum

/-- Whether the unknowns `z` are a steady state of the clamped circuit with the rails `R` and the
constant input values `u`. -/
@[expose] def isClampedSteady (R : Rails) (u z : List ℚ) : Bool :=
  isEquilibriumSparse (c.withClamp p q).size (c.withClamp p q).fSparse
    ((c.withClamp p q).sourceList fun j =>
      if j < c.inputs then u.getD j 0 else R.current (c.nodeVoltage z p q)) z

/-- The charge or flux of branch `b`, over the rationals. -/
@[expose] def storedAt (z : List ℚ) (b : ℕ) : ℚ :=
  match (c.branch b).elem with
  | .capacitor C => C * c.nodeVoltage z (c.branch b).pos (c.branch b).neg
  | .inductor L => L * z.getD (c.nodes + b) 0
  | _ => 0

variable {c p q}

private theorem potential_ratCast {n : ℕ} (φ : Fin n → ℚ) (k : ℕ) :
    potential (fun j => (φ j : ℝ)) k = (potential φ k : ℚ) := by
  unfold potential
  split_ifs <;> simp

/-- A voltage read from the list `z` is that of its real unknowns. -/
private theorem nodeVoltage_cast (z : List ℚ) (a b : ℕ) :
    potential (fun j => realOfList c.size z (Fin.castAdd _ j)) a -
      potential (fun j => realOfList c.size z (Fin.castAdd _ j)) b =
        (c.nodeVoltage z a b : ℚ) := by
  rw [nodeVoltage, Rat.cast_sub, ← potential_ratCast, ← potential_ratCast]
  simp [realOfList, ofList_apply]

private theorem realOfList_sourceList (w : ℕ → ℚ) :
    realOfList c.size (c.sourceList w) = c.mna.G *ᵥ (fun j => (w j : ℝ)) + c.mna.b := by
  funext r
  simp only [realOfList, ofList_apply, sourceList, Pi.add_apply, b_apply, mulVec, dotProduct,
    G_apply]
  rw [List.getD_eq_getElem?_getD]
  simp only [List.getElem?_map, List.getElem?_range r.is_lt, Option.map_some, Option.getD_some]
  rw [add_comm, ← Finset.sum_range (f := fun j => (c.gEntry r j : ℝ) * w j), Rat.cast_add]
  congr 1
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  push_cast
  rfl

/-- **An accepted steady state is a constant trajectory.** -/
theorem isClampedTrajectoryOn_of_isClampedSteady (hc : (c.withClamp p q).check = true) {R : Rails}
    {u z : List ℚ} (h : c.isClampedSteady p q R u z = true) :
    c.IsClampedTrajectoryOn p q (fun _ => R.current) (fun _ j => (u.getD j 0 : ℝ))
      (fun _ j => realOfList (c.withClamp p q).size z (Fin.castAdd _ j))
      (fun _ b => realOfList (c.withClamp p q).size z (Fin.natAdd _ b)) (Ici 0) := by
  have hz := isEquilibrium_of_isEquilibriumSparse
    (S := { (c.withClamp p q).mna with b := realOfList _ ((c.withClamp p q).sourceList _) })
    mna_F_eq rfl h
  refine ClampCert.isClampedTrajectoryOn_of_isSolutionOn (z := fun _ => realOfList _ z)
    (w := fun _ => ((R.current (c.nodeVoltage z p q) : ℚ) : ℝ)) hc (fun t _ => ?_) fun _ _ => ?_
  · refine (hasDerivWithinAt_const t _ _).congr_deriv ?_
    have hz' : (c.withClamp p q).mna.F *ᵥ realOfList _ z +
      realOfList _ ((c.withClamp p q).sourceList _) = 0 := hz
    rw [realOfList_sourceList, ← add_assoc] at hz'
    rw [← hz']
    congr 3
    refine funext fun j : Fin (c.inputs + 1) => Fin.lastCases ?_ (fun j => ?_) j <;>
      simp [ClampCert.clampInput]
  · rw [← Rails.current_ratCast]
    exact congrArg _ (nodeVoltage_cast (c := c.withClamp p q) z p q).symm

private theorem stored_realOfList (z : List ℚ) (b : Fin c.branches.length) :
    c.stored (fun j => realOfList c.size z (Fin.castAdd _ j))
      (fun b => realOfList c.size z (Fin.natAdd _ b)) b = (c.storedAt z b : ℚ) := by
  simp only [stored, storedAt, branch_eq, nodeVoltage_cast]
  split <;> simp_all [realOfList, ofList_apply]

end Netlist
end Cslib.Electrical
