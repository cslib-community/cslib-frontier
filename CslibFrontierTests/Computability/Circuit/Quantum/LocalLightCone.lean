/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Circuit.Quantum.LocalLightCone
import CslibFrontier.Computability.Circuit.Quantum.TopologicalDepthLB
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.BallPath
import CslibFrontier.Foundations.Quantum.ErrorCorrection.FiveQubitCode
import CslibFrontier.Foundations.Quantum.StabilizerCode

/-!
# Tests for `CslibFrontier.Computability.Circuit.Quantum.LocalLightCone`

Strict-`module` client tests exercising `QubitSupportedOn`, `singleQubitOp`,
`LayeredLocalCircuit`, causal light-cone commutator and correlator-factorization bounds,
`localAncillaExt` on a concrete 4-qubit path graph, a positive non-vacuous witness instantiating
`code_state_bipartite_depth_lb` on the non-local `[[4, 2, 2]]` code over `SimpleGraph.pathGraph 4`,
and a `G`-local Pauli stabilizer code vacuity witness via
`StabilizerCode.isCorrectable_union_of_decoupled`.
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

/-- Depth-1 `1`-local layered circuit on `path4AncExt` containing both a host-ancilla gate and a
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
(including non-adjacency of distinct ancillas), local gates on both system and host-ancilla edges,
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

section BipartiteDepthWitness

open Cslib.Quantum.ErrorCorrection SimpleGraph

/-- Two-Bell-pair code state `|Φ⁺⟩₀₁ ⊗ |Φ⁺⟩₂₃` of `[[4, 2, 2]]`. -/
private noncomputable def bellPair4 : Qubits 4 :=
  WithLp.toLp 2 fun b => if b 0 = b 1 ∧ b 2 = b 3 then (2 : ℂ)⁻¹ else 0

/-- Initial product state `|+⟩₀ ⊗ |0⟩₁ ⊗ |+⟩₂ ⊗ |0⟩₃` for depth-1 preparation of `bellPair4`. -/
private noncomputable def plusZeroProd : Fin 4 → EuclideanSpace ℂ Bool
  | 0 => WithLp.toLp 2 fun _ => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  | 1 => WithLp.toLp 2 fun b => if b then 0 else 1
  | 2 => WithLp.toLp 2 fun _ => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  | 3 => WithLp.toLp 2 fun b => if b then 0 else 1

private theorem norm_plusZeroProd (i : Fin 4) : ‖plusZeroProd i‖ = 1 := by
  have hsq : ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ)‖ ^ 2 = (2 : ℝ)⁻¹ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)), inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [one_pow, EuclideanSpace.norm_sq_eq, Fintype.sum_bool]
  fin_cases i
  · change ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ)‖ ^ 2 + ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ)‖ ^ 2 = 1
    rw [hsq]
    norm_num
  · simp [plusZeroProd]
  · change ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ)‖ ^ 2 + ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ)‖ ^ 2 = 1
    rw [hsq]
    norm_num
  · simp [plusZeroProd]

/-- Adjacent CNOT gate on vertices `2` and `3` of `SimpleGraph.pathGraph 4`. -/
private noncomputable def cnot23 : PlacedGate 4 :=
  ⟨2, Gate.cnot, ⟨fun i => if i = 0 then 2 else 3, fun i j h => by
    fin_cases i <;> fin_cases j <;> simp_all⟩⟩

private theorem cnot01_isLocal_pathGraph : cnot01.IsLocal (SimpleGraph.pathGraph 4) 1 := by
  intro u hu v hv
  obtain ⟨i, rfl⟩ := (cnot01.mem_wireSet u).mp hu
  obtain ⟨j, rfl⟩ := (cnot01.mem_wireSet v).mp hv
  rw [SimpleGraph.edist_pathGraph]
  fin_cases i <;> fin_cases j <;> decide

private theorem cnot23_isLocal_pathGraph : cnot23.IsLocal (SimpleGraph.pathGraph 4) 1 := by
  intro u hu v hv
  obtain ⟨i, rfl⟩ := (cnot23.mem_wireSet u).mp hu
  obtain ⟨j, rfl⟩ := (cnot23.mem_wireSet v).mp hv
  rw [SimpleGraph.edist_pathGraph]
  fin_cases i <;> fin_cases j <;> decide

private theorem bellPairLayer_isLocal :
    IsLocalLayer (SimpleGraph.pathGraph 4) 1 [cnot01, cnot23] := by
  refine ⟨?_, ?_⟩
  · refine List.Pairwise.cons (fun g hg => ?_) (List.pairwise_singleton _ _)
    rw [List.mem_singleton.mp hg, Finset.disjoint_left]
    intro q hq1 hq2
    obtain ⟨i, rfl⟩ := (cnot01.mem_wireSet q).mp hq1
    obtain ⟨j, hj⟩ := (cnot23.mem_wireSet _).mp hq2
    fin_cases i <;> fin_cases j <;> exact absurd hj (by dsimp [cnot01, cnot23]; decide)
  · intro g hg
    rcases List.mem_cons.mp hg with rfl | hg'
    · exact cnot01_isLocal_pathGraph
    · rw [List.mem_singleton.mp hg']
      exact cnot23_isLocal_pathGraph

/-- Depth-1 `1`-local circuit `[cnot01, cnot23]` on `SimpleGraph.pathGraph 4`. -/
private noncomputable def bellPairCircuit : LayeredLocalCircuit (SimpleGraph.pathGraph 4) 1 :=
  LayeredLocalCircuit.ofLayer [cnot01, cnot23] bellPairLayer_isLocal

private theorem eval_cnot_apply {a b : Fin 4} (hab : a ≠ b) (ψ : Qubits 4) (y : Fin 4 → Bool) :
    ((PlacedGate.mk 2 Gate.cnot ⟨fun i => if i = 0 then a else b, fun i j h => by
        fin_cases i <;> fin_cases j <;> simp_all [hab.symm]⟩).eval ψ).ofLp y =
      ψ.ofLp (Function.update y b (y b ^^ y a)) := by
  let emb : Fin 2 ↪ Fin 4 := ⟨fun i => if i = 0 then a else b, fun i j h => by
    fin_cases i <;> fin_cases j <;> simp_all [hab.symm]⟩
  have hf : Function.Involutive (fun x : Fin 4 → Bool => Function.update x b (x b ^^ x a)) :=
    fun x => funext fun q => by
      by_cases hqb : q = b
      · rw [hqb]
        simp only [Function.update_self, Function.update_of_ne hab]
        cases x a <;> cases x b <;> rfl
      · simp only [Function.update_of_ne hqb]
  refine PlacedGate.eval_apply_of_involutive _ hf (fun x => ?_) ψ y
  exact PlacedGate.eval_ofPerm_ket_of_update _ emb 1 (fun z => z 1 ^^ z 0) (fun _ => rfl) x

private theorem bellPairCircuit_eval :
    bellPairCircuit.toCircuit.eval (piProdState plusZeroProd) = bellPair4 := by
  have hsqrt : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  ext y
  simp only [bellPairCircuit, LayeredLocalCircuit.toCircuit, LayeredLocalCircuit.ofLayer,
    List.flatten_cons, List.flatten_nil, List.append_nil, Circuit.eval_cons, Circuit.eval_nil]
  rw [show cnot23 = PlacedGate.mk 2 Gate.cnot ⟨fun i => if i = 0 then 2 else 3, _⟩ from rfl,
    eval_cnot_apply (by decide : (2 : Fin 4) ≠ 3),
    show cnot01 = PlacedGate.mk 2 Gate.cnot ⟨fun i => if i = 0 then 0 else 1, _⟩ from rfl,
    eval_cnot_apply (by decide : (0 : Fin 4) ≠ 1)]
  simp only [piProdState_apply, bellPair4, Fin.prod_univ_four, plusZeroProd, Function.update]
  cases y 0 <;> cases y 1 <;> cases y 2 <;> cases y 3 <;> simp [hsqrt]

private theorem fourQubitProjector_fixes_bellPair4 :
    fourQubitProjector *ᵥ (reindexVec (qubitConfigEquiv 4) bellPair4).ofLp =
      (reindexVec (qubitConfigEquiv 4) bellPair4).ofLp := by
  have hval (z : QuditConfig 4 2) : (reindexVec (qubitConfigEquiv 4) bellPair4).ofLp z =
      if z 0 = z 1 ∧ z 2 = z 3 then (2 : ℂ)⁻¹ else 0 := by
    change (if finTwoEquiv (z 0) = finTwoEquiv (z 1) ∧ finTwoEquiv (z 2) = finTwoEquiv (z 3) then
      (2 : ℂ)⁻¹ else 0) = _
    simp only [EmbeddingLike.apply_eq_iff_eq]
  rw [fourQubitProjector_mulVec_eq_self_iff]
  refine ⟨fun x => ?_, fun x hx => ?_⟩
  · simp only [hval, add_left_inj]
  · rw [hval, ite_eq_right]
    rintro ⟨h01, h23⟩
    apply hx
    rw [Fin.sum_univ_four, h01, h23]
    generalize x 1 = a
    generalize x 3 = b
    fin_cases a <;> fin_cases b <;> decide

private theorem fourQubitProjector_fixes_ghz4 :
    fourQubitProjector *ᵥ (reindexVec (qubitConfigEquiv 4) (ghzState 4)).ofLp =
      (reindexVec (qubitConfigEquiv 4) (ghzState 4)).ofLp := by
  have hft0 (b : Fin 2) : finTwoEquiv b = false ↔ b = 0 := by fin_cases b <;> decide
  have hft1 (b : Fin 2) : finTwoEquiv b = true ↔ b = 1 := by fin_cases b <;> decide
  have hval (z : QuditConfig 4 2) : (reindexVec (qubitConfigEquiv 4) (ghzState 4)).ofLp z =
      if z = (fun _ => 0) ∨ z = (fun _ => 1) then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0 := by
    have h0 : (qubitConfigEquiv 4).symm z = (fun _ => false) ↔ z = (fun _ => 0) := by
      simp only [funext_iff]
      exact forall_congr' fun i => hft0 (z i)
    have h1 : (qubitConfigEquiv 4).symm z = (fun _ => true) ↔ z = (fun _ => 1) := by
      simp only [funext_iff]
      exact forall_congr' fun i => hft1 (z i)
    rw [reindexVec_apply, ghzState_apply, if_congr (or_congr h0 h1) rfl rfl]
  rw [fourQubitProjector_mulVec_eq_self_iff]
  refine ⟨fun x => ?_, fun x hx => ?_⟩
  · simp only [hval]
    refine if_congr ?_ rfl rfl
    have h0 : (fun i : Fin 4 => x i + 1) = (fun _ => 0) ↔ x = (fun _ => 1) := by
      simp only [funext_iff]
      exact forall_congr' fun i => by generalize x i = b; fin_cases b <;> decide
    have h1 : (fun i : Fin 4 => x i + 1) = (fun _ => 1) ↔ x = (fun _ => 0) := by
      simp only [funext_iff]
      exact forall_congr' fun i => by generalize x i = b; fin_cases b <;> decide
    rw [h0, h1, or_comm]
  · rw [hval, ite_eq_right]
    rintro (rfl | rfl) <;> exact hx (by decide)

private theorem singleQubitOp_pauliZ_mulVec_4 (i : Fin 4) (v : (Fin 4 → Bool) → ℂ)
    (y : Fin 4 → Bool) :
    (singleQubitOp i pauliZ *ᵥ v) y = (if y i then -1 else 1) * v y := by
  simp only [mulVec, dotProduct, singleQubitOp_apply, pauliZ_apply]
  rw [Finset.sum_eq_single y]
  · simp only [implies_true, ↓reduceIte]
  · intro x _ hxy
    by_cases h1 : ∀ j, j ≠ i → y j = x j
    · by_cases h2 : y i = x i
      · exfalso
        apply hxy
        funext j
        by_cases hj : j = i
        · exact hj ▸ h2.symm
        · exact (h1 j hj).symm
      · rw [ite_eq_left h1, ite_eq_right h2, zero_mul]
    · rw [ite_eq_right h1, zero_mul]
  · intro hy
    exact absurd (Finset.mem_univ y) hy

private theorem expectVal_bellPair4_Z0Z3 :
    expectVal bellPair4
      (singleQubitOp (0 : Fin 4) pauliZ * singleQubitOp (3 : Fin 4) pauliZ) = 0 := by
  simp only [expectVal, dotProduct, Pi.star_apply, ← Matrix.mulVec_mulVec,
    singleQubitOp_pauliZ_mulVec_4, bellPair4]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image fun p : Bool × Bool =>
        (![p.1, p.1, p.2, p.2] : Fin 4 → Bool))) fun x _ hx => by
      have hnot : ¬ (x 0 = x 1 ∧ x 2 = x 3) := fun h => hx <| Finset.mem_image.2
        ⟨(x 0, x 2), Finset.mem_univ _, funext fun i => by fin_cases i <;> simp [h.1, h.2]⟩
      simp only [ite_eq_right hnot, star_zero, zero_mul],
    Finset.sum_image fun p _ q _ hpq => Prod.ext (congrFun hpq 0) (congrFun hpq 2),
    Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  norm_num

private theorem expectVal_ghz4_Z0Z3 :
    expectVal (ghzState 4)
      (singleQubitOp (0 : Fin 4) pauliZ * singleQubitOp (3 : Fin 4) pauliZ) = 1 := by
  have hsq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, ← sq, inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  simp only [expectVal, dotProduct, Pi.star_apply, ← Matrix.mulVec_mulVec,
    singleQubitOp_pauliZ_mulVec_4, ghzState_apply]
  rw [← Finset.sum_subset
      (Finset.subset_univ ({(fun _ : Fin 4 => false), (fun _ : Fin 4 => true)} :
        Finset (Fin 4 → Bool))) fun x _ hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      simp only [not_or.2 hx, ↓reduceIte, star_zero, zero_mul],
    Finset.sum_pair fun h => Bool.false_ne_true (congrFun h 0)]
  simp only [true_or, or_true, ↓reduceIte, Bool.false_eq_true, Complex.star_def,
    Complex.conj_ofReal]
  linear_combination 2 * hsq

/-- Positive non-vacuous witness instantiating `code_state_bipartite_depth_lb` on the non-local
`[[4, 2, 2]]` code over `SimpleGraph.pathGraph 4` at `L = 3`, `r = 1`: `|Φ⁺⟩₀₁ ⊗ |Φ⁺⟩₂₃` is
prepared at exact depth `1` (`bellPairCircuit.depth = 1`), forcing `2 ≤ C₂.depth` for every
`1`-local layered circuit `C₂` that exactly prepares `ghzState 4` from any product state. -/
example (C₂ : LayeredLocalCircuit (SimpleGraph.pathGraph 4) 1)
    {φ₂ : Fin 4 → EuclideanSpace ℂ Bool} (hφ₂ : ∀ i, ‖φ₂ i‖ = 1)
    (hprep₂ : C₂.toCircuit.eval (piProdState φ₂) = ghzState 4) :
    bellPairCircuit.depth = 1 ∧ 2 ≤ C₂.depth := by
  let ext : DistancePreservingExt (SimpleGraph.pathGraph 4) 4 :=
    ⟨SimpleGraph.pathGraph 4, Function.Embedding.refl _, fun _ _ => le_rfl⟩
  let anc : EuclideanSpace ℂ ({j : Fin 4 // ¬ ∃ i, ext.emb i = j} → Bool) :=
    WithLp.toLp 2 fun _ => 1
  have hanc : ‖anc‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    let : Unique ({j : Fin 4 // ¬ ∃ i, ext.emb i = j} → Bool) :=
      ⟨⟨fun x => (x.property ⟨x.val, rfl⟩).elim⟩,
        fun _ => funext fun x => (x.property ⟨x.val, rfl⟩).elim⟩
    rw [one_pow, EuclideanSpace.norm_sq_eq, Fintype.sum_unique]
    simp [anc]
  have htensor (ψ : Qubits 4) : tensorExt ext ψ anc = ψ := by
    ext x
    simp only [tensorExt, reindexVec_apply, prodState_apply, anc, mul_one]
    rfl
  have hL : ((3 : ℕ) : ℕ∞) ≤ setEdist (SimpleGraph.pathGraph 4) {(0 : Fin 4)} {(3 : Fin 4)} :=
    le_of_eq (SimpleGraph.setEdist_pathGraph_endpoints (n := 4) (by omega)).symm
  have hdiff :
      expectVal bellPair4
        (singleQubitOp (0 : Fin 4) pauliZ * singleQubitOp (3 : Fin 4) pauliZ) ≠
      expectVal (ghzState 4)
        (singleQubitOp (0 : Fin 4) pauliZ * singleQubitOp (3 : Fin 4) pauliZ) := by
    rw [expectVal_bellPair4_Z0Z3, expectVal_ghz4_Z0Z3]
    exact zero_ne_one
  have hlb := code_state_bipartite_depth_lb fourQubitProjector_hasDistance ext bellPairCircuit C₂
    norm_plusZeroProd hφ₂ fourQubitProjector_fixes_bellPair4 fourQubitProjector_fixes_ghz4 hanc
    hanc (bellPairCircuit_eval.trans (htensor bellPair4).symm)
    (hprep₂.trans (htensor (ghzState 4)).symm)
    (by decide : ({(0 : Fin 4)} : Finset (Fin 4)).card < 2)
    (by decide : ({(3 : Fin 4)} : Finset (Fin 4)).card < 2)
    hL (qubitSupportedOn_singleQubitOp 0 pauliZ) (qubitSupportedOn_singleQubitOp 3 pauliZ) hdiff
  have hd1 : bellPairCircuit.depth = 1 := rfl
  rw [hd1] at hlb
  exact ⟨hd1, by omega⟩

/-- Vacuity witness for `code_state_bipartite_depth_lb` on `G`-local Pauli stabilizer codes:
if every generator in `gens` has graph diameter at most `w` in `G`, then any two regions `X, Y`
with `X.card < d`, `Y.card < d`, and `w < L ≤ setEdist G X Y` are decoupled and therefore have
correctable union `X ∪ Y` via `StabilizerCode.isCorrectable_union_of_decoupled`. Moreover, for
any code projector `P` detecting `A * B`, every pair of unit code states has equal expectation
value on `A * B`, refuting the distinguishing hypothesis `hdiff`. -/
example {n d w L : ℕ} {G : SimpleGraph (Fin n)} (C : StabilizerCode n)
    {gens : Finset (PauliVec n)}
    (hgens : Submodule.span (ZMod 2) (gens : Set (PauliVec n)) = C.stab)
    (hD : C.HasDistance d)
    (hloc : ∀ g ∈ gens, ∀ u ∈ pauliSupp g, ∀ v ∈ pauliSupp g, G.edist u v ≤ w)
    {X Y : Finset (Fin n)} (hXd : X.card < d) (hYd : Y.card < d)
    (hwL : w < L) (hL : (L : ℕ∞) ≤ setEdist G X Y) :
    IsDecoupled gens X Y ∧ C.IsCorrectable (X ∪ Y) := by
  have hXY : Disjoint X Y := Finset.disjoint_left.mpr fun u huX huY => by
    have h0 := ((le_setEdist_iff G X Y L).mp hL u huX u huY)
    rw [SimpleGraph.edist_self] at h0
    have hL0 : L ≤ 0 := Nat.cast_le.mp h0
    omega
  have hdec : IsDecoupled gens X Y := ⟨hXY, fun g hg => by
    by_contra hnot
    push Not at hnot
    obtain ⟨u, hug, huX⟩ := Finset.not_disjoint_iff.mp hnot.1
    obtain ⟨v, hvg, hvY⟩ := Finset.not_disjoint_iff.mp hnot.2
    have hle := ((le_setEdist_iff G X Y L).mp hL u huX v hvY).trans (hloc g hg u hug v hvg)
    exact not_lt_of_ge (Nat.cast_le.mp hle) hwL⟩
  exact ⟨hdec, C.isCorrectable_union_of_decoupled hgens
    (C.isCorrectable_of_card_lt hD hXd) (C.isCorrectable_of_card_lt hD hYd) hdec⟩

/-- When a code projector `P` detects `A * B` (`P * qubitToQuditOp (A * B) * P = c • P`), every
pair of unit code states has identical expectation value on `A * B`, making `hdiff` in
`code_state_bipartite_depth_lb` unsatisfiable. -/
example {n : ℕ} {P : QuditOp n 2} (hP : IsCodeProjector P)
    {A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} {c : ℂ}
    (hdet : P * qubitToQuditOp (A * B) * P = c • P)
    {ψ₁ ψ₂ : Qubits n} (hψ₁_norm : ‖ψ₁‖ = 1) (hψ₂_norm : ‖ψ₂‖ = 1)
    (hψ₁ : P *ᵥ (reindexVec (qubitConfigEquiv n) ψ₁).ofLp =
      (reindexVec (qubitConfigEquiv n) ψ₁).ofLp)
    (hψ₂ : P *ᵥ (reindexVec (qubitConfigEquiv n) ψ₂).ofLp =
      (reindexVec (qubitConfigEquiv n) ψ₂).ofLp) :
    expectVal ψ₁ (A * B) = expectVal ψ₂ (A * B) := by
  have h1 := expectVal_eq_of_proj_sandwich_eq_smul hP hdet hψ₁
    (by rw [LinearIsometryEquiv.norm_map, hψ₁_norm])
  have h2 := expectVal_eq_of_proj_sandwich_eq_smul hP hdet hψ₂
    (by rw [LinearIsometryEquiv.norm_map, hψ₂_norm])
  rw [qubitToQuditOp, expectVal_reindexVec] at h1 h2
  exact h1.trans h2.symm

end BipartiteDepthWitness

end CslibFrontierTests.Computability.Circuit.Quantum.LocalLightCone
