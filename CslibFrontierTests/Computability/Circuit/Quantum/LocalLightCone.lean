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

/-- Host assignment attaching ancilla `0` to system site `0` and ancilla `1` to system site `1`. -/
private def path4AncHost : Fin 2 → Fin 4 :=
  fun k => if k = 0 then 0 else 1

/-- Local ancilla extension of `path4` with two ancillas attached to host sites `0` and `1`. -/
private def path4AncExt : DistancePreservingExt path4 (4 + 2) :=
  localAncillaExt path4 2 path4AncHost

/-- CNOT gate acting on host qubit `0` and its attached ancilla `4` in `path4AncExt`. -/
private noncomputable def cnotHostAnc : PlacedGate (4 + 2) :=
  ⟨2, Gate.cnot, ⟨fun i => if i = 0 then Fin.castAdd 2 0 else Fin.natAdd 4 0, fun i j h => by
    fin_cases i <;> fin_cases j <;> simp_all⟩⟩

/-- CNOT gate acting on embedded system qubits `1` and `2` in `path4AncExt`. -/
private noncomputable def cnotSys12 : PlacedGate (4 + 2) :=
  ⟨2, Gate.cnot, ⟨fun i => if i = 0 then Fin.castAdd 2 1 else Fin.castAdd 2 2, fun i j h => by
    fin_cases i <;> fin_cases j <;> simp_all⟩⟩

private theorem cnotHostAnc_isLocal : cnotHostAnc.IsLocal path4AncExt.graph 1 := by
  intro u hu v hv
  obtain ⟨i, rfl⟩ := (cnotHostAnc.mem_wireSet u).mp hu
  obtain ⟨j, rfl⟩ := (cnotHostAnc.mem_wireSet v).mp hv
  have hadj : path4AncExt.graph.Adj (Fin.castAdd 2 0) (Fin.natAdd 4 0) :=
    (localAncillaExt_adj_castAdd_natAdd path4 2 path4AncHost 0 0).mpr rfl
  fin_cases i <;> fin_cases j
  · simp [SimpleGraph.edist_self]
  · exact SimpleGraph.edist_le (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil)
  · exact SimpleGraph.edist_le (SimpleGraph.Walk.cons hadj.symm SimpleGraph.Walk.nil)
  · simp [SimpleGraph.edist_self]

private theorem cnotSys12_isLocal : cnotSys12.IsLocal path4AncExt.graph 1 := by
  intro u hu v hv
  obtain ⟨i, rfl⟩ := (cnotSys12.mem_wireSet u).mp hu
  obtain ⟨j, rfl⟩ := (cnotSys12.mem_wireSet v).mp hv
  have hadj : path4AncExt.graph.Adj (Fin.castAdd 2 1) (Fin.castAdd 2 2) :=
    (localAncillaExt_adj_castAdd path4 2 path4AncHost 1 2).mpr (Or.inl rfl)
  fin_cases i <;> fin_cases j
  · simp [SimpleGraph.edist_self]
  · exact SimpleGraph.edist_le (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil)
  · exact SimpleGraph.edist_le (SimpleGraph.Walk.cons hadj.symm SimpleGraph.Walk.nil)
  · simp [SimpleGraph.edist_self]

/-- Depth-1 `1`-local layered circuit on `path4AncExt` containing both a host–ancilla gate and a
system-edge gate, constructed externally without `import all`. -/
private noncomputable def depth1AncCircuit : LayeredLocalCircuit path4AncExt.graph 1 :=
  LayeredLocalCircuit.ofLayer [cnotHostAnc, cnotSys12] <| by
    refine ⟨?_, ?_⟩
    · refine List.Pairwise.cons (fun g hg => ?_) (List.pairwise_singleton _ _)
      rw [List.mem_singleton.mp hg, Finset.disjoint_left]
      intro q hq1 hq2
      obtain ⟨i, rfl⟩ := (cnotHostAnc.mem_wireSet q).mp hq1
      obtain ⟨j, hj⟩ := (cnotSys12.mem_wireSet _).mp hq2
      fin_cases i <;> fin_cases j <;>
        exact absurd hj (by dsimp [cnotHostAnc, cnotSys12]; decide)
    · intro g hg
      rcases List.mem_cons.mp hg with rfl | hg'
      · exact cnotHostAnc_isLocal
      · rw [List.mem_singleton.mp hg']
        exact cnotSys12_isLocal

/-- Strict-`module` witness exercising `localAncillaExt_emb`, adjacency characterizations
(including non-adjacency of distinct ancillas), local gates on both system and host–ancilla edges,
and `layeredLocalCircuit_ext_heisenberg_disjoint_of_two_mul_lt`. -/
example (M₀ M₃ : Matrix Bool Bool ℂ) :
    let A := singleQubitOp (0 : Fin 4) M₀
    let B := singleQubitOp (3 : Fin 4) M₃
    let U : Matrix (Fin (4 + 2) → Bool) (Fin (4 + 2) → Bool) ℂ :=
      depth1AncCircuit.toCircuit.matrix
    path4AncExt.emb = Fin.castAddEmb 2 ∧
    path4AncExt.graph.Adj (Fin.castAdd 2 1) (Fin.natAdd 4 1) ∧
    ¬ path4AncExt.graph.Adj (Fin.castAdd 2 3) (Fin.natAdd 4 0) ∧
    ¬ path4AncExt.graph.Adj (Fin.castAdd 2 0) (Fin.natAdd 4 1) ∧
    Fin.natAdd 4 (0 : Fin 2) ≠ Fin.natAdd 4 (1 : Fin 2) ∧
    ¬ path4AncExt.graph.Adj (Fin.natAdd 4 0) (Fin.natAdd 4 1) ∧
    Disjoint (path4AncExt.graph.graphBall (({(0 : Fin 4)} : Finset (Fin 4)).map path4AncExt.emb)
        (1 * depth1AncCircuit.depth))
      (path4AncExt.graph.graphBall (({(3 : Fin 4)} : Finset (Fin 4)).map path4AncExt.emb)
        (1 * depth1AncCircuit.depth)) ∧
    (Uᴴ * liftToExt path4AncExt A * U) * (Uᴴ * liftToExt path4AncExt B * U) =
      (Uᴴ * liftToExt path4AncExt B * U) * (Uᴴ * liftToExt path4AncExt A * U) := by
  intro A B U
  have hdist2 : ∀ u ∈ ({(0 : Fin 4)} : Finset (Fin 4)), ∀ v ∈ ({(3 : Fin 4)} : Finset (Fin 4)),
      ((2 * 1 * depth1AncCircuit.depth : ℕ) : ℕ∞) < path4.edist u v := by
    intro u hu v hv
    rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv]
    exact path4_two_lt_edist_0_3
  obtain ⟨hdisj, -, -, hcomm⟩ :=
    layeredLocalCircuit_ext_heisenberg_disjoint_of_two_mul_lt path4AncExt depth1AncCircuit
      (qubitSupportedOn_singleQubitOp 0 M₀) (qubitSupportedOn_singleQubitOp 3 M₃) hdist2
  refine ⟨localAncillaExt_emb path4 2 path4AncHost, ?_, ?_, ?_, by decide,
    localAncillaExt_adj_natAdd path4 2 path4AncHost 0 1, hdisj, hcomm⟩
  · exact (localAncillaExt_adj_castAdd_natAdd path4 2 path4AncHost 1 1).mpr rfl
  · rw [path4AncExt, localAncillaExt_adj_castAdd_natAdd]
    decide
  · rw [path4AncExt, localAncillaExt_adj_castAdd_natAdd]
    decide

end CslibFrontierTests.Computability.Circuit.Quantum.LocalLightCone
