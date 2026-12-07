/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Circuit.Quantum.LocalLightCone

/-!
# Tests for `CslibFrontier.Computability.Circuit.Quantum.LocalLightCone`

Strict-`module` client tests exercising `QubitSupportedOn`, `singleQubitOp`,
`LayeredLocalCircuit`, causal light-cone commutator and correlator-factorization bounds, and
`localAncillaExt` on a concrete 4-qubit path graph.
-/

public section

namespace CslibFrontierTests.Computability.Circuit.Quantum.LocalLightCone

open Matrix Cslib.Quantum

/-- The 4-vertex path graph `0 - 1 - 2 - 3`. -/
def path4 : SimpleGraph (Fin 4) where
  Adj u v := u.val + 1 = v.val ∨ v.val + 1 = u.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by omega⟩

private theorem path4_walk_length_ge {u v : Fin 4} (p : path4.Walk u v) :
    (u.val : ℤ) - v.val ≤ p.length ∧ (v.val : ℤ) - u.val ≤ p.length := by
  induction p with
  | nil => simp
  | @cons a b c hab _ ih =>
    have hab' : a.val + 1 = b.val ∨ b.val + 1 = a.val := hab
    rw [SimpleGraph.Walk.length_cons]
    omega

theorem path4_two_lt_edist_0_3 : ((2 : ℕ) : ℕ∞) < path4.edist 0 3 := by
  by_cases htop : path4.edist 0 3 = ⊤
  · rw [htop]; exact WithTop.coe_lt_top 2
  · obtain ⟨p, hp⟩ := path4.exists_walk_of_edist_ne_top htop
    have hlen := (path4_walk_length_ge p).2
    rw [← hp]
    exact_mod_cast (show 2 < p.length by change (3 : ℤ) - 0 ≤ p.length at hlen; omega)

/-- A 1-local CNOT gate on adjacent vertices `0` and `1` of `path4`. -/
noncomputable def cnot01 : PlacedGate 4 :=
  ⟨2, Gate.cnot, ⟨fun i => if i = 0 then 0 else 1, fun i j h => by
    fin_cases i <;> fin_cases j <;> simp_all⟩⟩

theorem cnot01_isLocal : cnot01.IsLocal path4 1 := by
  intro u hu v hv
  obtain ⟨i, rfl⟩ := (cnot01.mem_wireSet u).mp hu
  obtain ⟨j, rfl⟩ := (cnot01.mem_wireSet v).mp hv
  fin_cases i <;> fin_cases j
  · simp [SimpleGraph.edist_self]
  · exact SimpleGraph.edist_le
      (SimpleGraph.Walk.cons (show path4.Adj 0 1 from Or.inl rfl) SimpleGraph.Walk.nil)
  · exact SimpleGraph.edist_le
      (SimpleGraph.Walk.cons (show path4.Adj 1 0 from Or.inr rfl) SimpleGraph.Walk.nil)
  · simp [SimpleGraph.edist_self]

/-- A depth-1 `1`-local layered circuit on `path4` containing `cnot01`. -/
noncomputable def depth1PathCircuit : LayeredLocalCircuit path4 1 :=
  LayeredLocalCircuit.ofLayer [cnot01] (IsLocalLayer.singleton cnot01_isLocal)

/-- Exact causal light-cone commutation, correlator factorization, and ancilla-extension isometry
for `depth1PathCircuit` between sites `0` and `3`. -/
example (M₀ M₃ : Matrix Bool Bool ℂ) (x : Fin 4 → Bool) :
    let A := singleQubitOp (0 : Fin 4) M₀
    let B := singleQubitOp (3 : Fin 4) M₃
    let U : Matrix (Fin 4 → Bool) (Fin 4 → Bool) ℂ := depth1PathCircuit.toCircuit.matrix
    depth1PathCircuit.depth = 1 ∧
    depth1PathCircuit.reverse.reverse = depth1PathCircuit ∧
    (Uᴴ * A * U) * B = B * (Uᴴ * A * U) ∧
    QubitSupportedOn (path4.graphBall {0} (1 * depth1PathCircuit.depth)) (U * A * Uᴴ) ∧
    star (depth1PathCircuit.toCircuit.run x).ofLp ⬝ᵥ
        ((A * B) *ᵥ (depth1PathCircuit.toCircuit.run x).ofLp) =
      (star (depth1PathCircuit.toCircuit.run x).ofLp ⬝ᵥ
          (A *ᵥ (depth1PathCircuit.toCircuit.run x).ofLp)) *
        (star (depth1PathCircuit.toCircuit.run x).ofLp ⬝ᵥ
          (B *ᵥ (depth1PathCircuit.toCircuit.run x).ofLp)) ∧
    (localAncillaExt path4 1 fun _ => 0).graph.edist (Fin.castAdd 1 0) (Fin.castAdd 1 3) =
      path4.edist 0 3 := by
  intro A B U
  have hA : QubitSupportedOn {(0 : Fin 4)} A := qubitSupportedOn_singleQubitOp 0 M₀
  have hB : QubitSupportedOn {(3 : Fin 4)} B := qubitSupportedOn_singleQubitOp 3 M₃
  have hdist2 : ∀ u ∈ ({(0 : Fin 4)} : Finset (Fin 4)), ∀ v ∈ ({(3 : Fin 4)} : Finset (Fin 4)),
      ((2 * 1 * depth1PathCircuit.depth : ℕ) : ℕ∞) < path4.edist u v := by
    intro u hu v hv
    rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv]
    exact path4_two_lt_edist_0_3
  have hdist1 : ∀ u ∈ ({(0 : Fin 4)} : Finset (Fin 4)), ∀ v ∈ ({(3 : Fin 4)} : Finset (Fin 4)),
      ((1 * depth1PathCircuit.depth : ℕ) : ℕ∞) < path4.edist u v := by
    intro u hu v hv
    exact lt_trans (Nat.cast_lt.mpr (by decide : 1 < 2)) (hdist2 u hu v hv)
  exact ⟨rfl, depth1PathCircuit.reverse_reverse,
    layeredLocalCircuit_comm_of_edist_gt depth1PathCircuit hA hB hdist1,
    layeredLocalCircuit_forward_supportedOn depth1PathCircuit hA,
    layeredLocalCircuit_run_correlator_factorizes depth1PathCircuit x hA hB hdist2,
    localAncillaExt_edist_eq path4 1 (fun _ => 0) 0 3⟩

end CslibFrontierTests.Computability.Circuit.Quantum.LocalLightCone
