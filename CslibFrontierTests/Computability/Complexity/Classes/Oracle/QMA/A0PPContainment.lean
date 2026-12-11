/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.A0PPContainment
import CslibFrontier.Computability.Circuit.Quantum.Classical
import CslibFrontier.Computability.Circuit.Quantum.PathSum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Foundations.Data.List.Lookup

/-!
# Tests for Relativized `A₀PP^A` and `QMA^{languagePhaseOracle A} ⊆ A₀PP^A ⊆ PP^A`

Concrete non-vacuous instantiations of:
1. A concrete Boolean oracle `singletonOracle = {[true]}` and a polynomial-time uniform 1-query
   phase-kickback verifier `phaseKickbackVerifier` querying `languagePhaseOracle A` with exact
   acceptance probability `1` on `x ∈ A` and `0` on `x ∉ A`.
2. Concrete `A0PPWithOracle` and `PPWithOracle` membership witnesses derived from
   `QMA_phaseOracle_subset_A0PPWithOracle` and `QMA_phaseOracle_subset_PPWithOracle`, explicitly
   evaluated on both accepting (`[true]`) and rejecting (`[false]`, `[]`) inputs.
3. Concrete finite-instance trace-of-powers bounds via `re_trace_phaseRealAcceptOp_pow_bounds`.
4. Unrelativized, polynomial-time oracle, and `PSPACE` corollaries.
-/

public section

namespace CslibFrontierTests.OracleQMAA0PPContainment

open Cslib.Quantum Cslib.Complexity Finset Turing.MultiTapeTM

/-! ### 1. Concrete oracle and 1-query phase-kickback verifier -/

/-- Concrete nontrivial classical Boolean oracle `{[true]}`: accepts `[true]` and rejects `[false]`
and `[]`. -/
@[expose] def singletonOracle : Set (List Bool) := {[true]}

private def kickbackInstructions (ℓ : ℕ) : UnitaryOracleCircuit :=
  [ .gate (false, (true, ℓ + 1, [])),
    .query ⟨false, some (ℓ + 1), List.range ℓ⟩,
    .gate (false, (true, ℓ + 1, [])) ] ++
    (GateCode.swapWireCodes 0 (ℓ + 1)).map fun g => .gate (false, g)

/-- Concrete 1-query polynomial-time uniform phase-kickback verifier family: for every classical
oracle `A`, `phaseKickbackVerifier` decides `A` against `languagePhaseOracle A` with exact
completeness `1` and exact soundness `0`. -/
def phaseKickbackVerifier : UniformUnitaryOracleVerifierFamily where
  description ℓ :=
    { width := ℓ + 2
      witnessLength := 0
      instructions := kickbackInstructions ℓ }
  computableInPolyTime_description := by
    open scoped UnitaryOracleCircuitDescription UnitaryOracleQueryCode in
    have hphase : ComputableInPolyTime (fun g : GateCode => (false, g))
        encGateCode encPhaseGateCode := by
      unfold encPhaseGateCode
      fun_prop
    have hgate : ComputableInPolyTime (fun g : GateCode => UnitaryOracleGateCode.gate (false, g))
        encGateCode encUnitaryOracleGateCode := by
      fun_prop
    have hswap : ComputableInPolyTime (fun ℓ : ℕ => GateCode.swapWireCodes 0 (ℓ + 1))
        encUnary (encList encGateCode) := by
      unfold GateCode.swapWireCodes
      fun_prop
    have hinst : ComputableInPolyTime kickbackInstructions encUnary
        (encList encUnitaryOracleGateCode) := by
      unfold kickbackInstructions
      fun_prop
    fun_prop
  wellFormed ℓ := by
    refine ⟨by dsimp only; omega, by dsimp only; omega, fun g hg => ?_⟩
    dsimp only [kickbackInstructions] at hg ⊢
    rcases List.mem_append.mp hg with hg | hg
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl
      · exact ⟨by omega, rfl⟩
      · refine ⟨List.nodup_range, fun w hw => ?_, fun c hc => ?_⟩
        · rw [List.mem_range] at hw; omega
        · cases hc
          refine ⟨by omega, ?_⟩
          rw [List.mem_range]; omega
      · exact ⟨by omega, rfl⟩
    · obtain ⟨gc, hgc, rfl⟩ := List.mem_map.mp hg
      exact (GateCode.isClassical_swapWireCodes (by omega) (by omega) (by omega) gc hgc).2

/-- Exact acceptance probability of `phaseKickbackVerifier` against `languagePhaseOracle A`:
equals `1` when `x ∈ A` and `0` when `x ∉ A`. -/
theorem phaseKickbackVerifier_acceptProb (A : Set (List Bool)) (x : List Bool)
    (ψ : Qubits (phaseKickbackVerifier.description x.length).witnessLength) (hψ : ‖ψ‖ = 1) :
    phaseKickbackVerifier.acceptProb (languagePhaseOracle A) x ψ =
      open Classical in if x ∈ A then 1 else 0 := by
  let ℓ := x.length
  let z₀ : Fin (ℓ + 2) → Bool := inputState (ℓ + 2) x
  let q : UnitaryOracleQueryCode := ⟨false, some (ℓ + 1), List.range ℓ⟩
  have hwf_q : q.WellFormed (ℓ + 2) :=
    ⟨List.nodup_range, fun w hw => by rw [List.mem_range] at hw; omega,
      fun c hc => by cases hc; exact ⟨by omega, by rw [List.mem_range]; omega⟩⟩
  have hwf_h : GateCode.WellFormed (ℓ + 2) (true, ℓ + 1, []) := ⟨by omega, rfl⟩
  obtain ⟨pgH, hpgH⟩ := Option.isSome_iff_exists.mp (GateCode.isSome_toPlacedGate?_iff.mpr hwf_h)
  have hswap_cl : GateCode.IsClassical (ℓ + 2) (GateCode.swapWireCodes 0 (ℓ + 1)) :=
    GateCode.isClassical_swapWireCodes (by omega) (by omega) (by omega)
  have hψ_ket : ψ = ψ.ofLp (fun _ => false) • ket (fun _ => false) := by
    ext y
    have hy : y = fun _ => false := funext fun i => Fin.elim0 i
    subst hy
    simp [ket_apply]
  have hnorm_c : ‖ψ.ofLp (fun _ => false)‖ ^ 2 = 1 := by
    have h1 : ‖ψ‖ ^ 2 = 1 := by rw [hψ, one_pow]
    rw [← h1, EuclideanSpace.norm_sq_eq]
    symm
    exact Finset.sum_eq_single (fun _ => false)
      (fun y _ hy => absurd (funext fun i => Fin.elim0 i) hy)
      (fun hm => absurd (Finset.mem_univ _) hm)
  have hinit : phaseKickbackVerifier.initialState x (ket fun _ => false) = ket z₀ := by
    rw [UniformUnitaryOracleVerifierFamily.initialState, embedState_ket]
    exact congrArg ket (funext fun j => glue_of_not _ _ _ fun i => Fin.elim0 i)
  have hz₀_ctrl : z₀ ⟨ℓ + 1, by omega⟩ = false := by
    dsimp only [z₀, inputState]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    rfl
  let z₁ : Fin (ℓ + 2) → Bool := Function.update z₀ ⟨ℓ + 1, by omega⟩ true
  have hz₀_upd_false : Function.update z₀ ⟨ℓ + 1, by omega⟩ false = z₀ := by
    funext i
    by_cases hi : i = ⟨ℓ + 1, by omega⟩
    · subst hi; simp [hz₀_ctrl]
    · simp [Function.update_of_ne hi]
  have hz₁_upd_false : Function.update z₁ ⟨ℓ + 1, by omega⟩ false = z₀ := by
    funext i
    by_cases hi : i = ⟨ℓ + 1, by omega⟩
    · subst hi; simp [hz₀_ctrl]
    · simp [z₁, Function.update_of_ne hi]
  have hz₁_upd_true : Function.update z₁ ⟨ℓ + 1, by omega⟩ true = z₁ := by
    funext i
    by_cases hi : i = ⟨ℓ + 1, by omega⟩
    · subst hi; simp [z₁]
    · simp [z₁, Function.update_of_ne hi]
  have hH_z₀ : pgH.eval (ket z₀) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ket z₀ + (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ket z₁ := by
    rw [GateCode.eval_toPlacedGate_hadamard_ket hpgH (by omega), Fintype.sum_bool]
    simp only [hz₀_ctrl, Bool.false_and, Bool.false_eq_true, ↓reduceIte, one_mul, hz₀_upd_false, z₁]
    exact add_comm _ _
  have hH_z₁ : pgH.eval (ket z₁) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ket z₀ - (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ket z₁ := by
    rw [GateCode.eval_toPlacedGate_hadamard_ket hpgH (by omega), Fintype.sum_bool]
    have hz₁_c : z₁ ⟨ℓ + 1, by omega⟩ = true := by simp [z₁]
    simp only [hz₁_c, Bool.true_and, Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul,
      hz₁_upd_false, hz₁_upd_true, neg_smul, sub_eq_add_neg]
    exact add_comm _ _
  have hflip_z₀ : phaseQueryFlip A q (List.ofFn z₀) = false := by
    simp only [phaseQueryFlip, q, Option.elim_some,
      List.getD_ofFn_of_lt z₀ (show ℓ + 1 < ℓ + 2 by omega) false, hz₀_ctrl, Bool.false_and]
  have hwires_z₁ : (List.range ℓ).map (fun w => (List.ofFn z₁).getD w false) = x := by
    apply List.ext_getElem
    · simp only [List.length_map, List.length_range, ℓ]
    · intro i hi₁ hi₂
      simp only [List.length_map, List.length_range] at hi₁
      rw [List.getElem_map, List.getElem_range,
        List.getD_ofFn_of_lt z₁ (show i < ℓ + 2 by omega) false]
      have hne : (⟨i, by omega⟩ : Fin (ℓ + 2)) ≠ ⟨ℓ + 1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp only at this; omega
      simp only [z₁, Function.update_of_ne hne, z₀, inputState, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hi₂, Option.getD_some]
  have hflip_z₁ : phaseQueryFlip A q (List.ofFn z₁) = open Classical in decide (x ∈ A) := by
    have hz₁_c : z₁ ⟨ℓ + 1, by omega⟩ = true := by simp [z₁]
    simp only [phaseQueryFlip, q, Option.elim_some,
      List.getD_ofFn_of_lt z₁ (show ℓ + 1 < ℓ + 2 by omega) false, hz₁_c, Bool.true_and]
    by_cases hxA : x ∈ A
    · have hx' : (List.range ℓ).map (fun w => (List.ofFn z₁).getD w false) ∈ A :=
        hwires_z₁.symm ▸ hxA
      simp only [hxA, hx', decide_true]
    · have hx' : (List.range ℓ).map (fun w => (List.ofFn z₁).getD w false) ∉ A :=
        hwires_z₁.symm ▸ hxA
      simp only [hxA, hx', decide_false]
  have hhalf : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hrun_ket :
      phaseKickbackVerifier.run (languagePhaseOracle A) x (ket fun _ => false) =
        open Classical in
        ket (GateCode.classicalRun (GateCode.swapWireCodes 0 (ℓ + 1))
          (if x ∈ A then z₁ else z₀)) := by
    rw [UniformUnitaryOracleVerifierFamily.run, hinit]
    change Circuit.eval
        (UnitaryOracleCircuit.toCircuit (ℓ + 2) (languagePhaseOracle A) (kickbackInstructions ℓ))
        (ket z₀) = _
    unfold kickbackInstructions
    rw [UnitaryOracleCircuit.toCircuit_append, Circuit.eval_append,
      UnitaryOracleCircuit.toCircuit_map_gateCode]
    have hq_pg : (UnitaryOracleGateCode.query q).toPlacedGate? (ℓ + 2) (languagePhaseOracle A) =
        some (q.toPlacedGate (languagePhaseOracle A) hwf_q) := by
      simp only [UnitaryOracleGateCode.toPlacedGate?, dite_eq_left hwf_q]
    have hH_pg : (UnitaryOracleGateCode.gate (false, (true, ℓ + 1, []))).toPlacedGate? (ℓ + 2)
        (languagePhaseOracle A) = some pgH := by
      simp only [UnitaryOracleGateCode.toPlacedGate?, PhaseGateCode.toPlacedGate?, hpgH]
    change Circuit.eval (Circuit.ofCodes (ℓ + 2) (GateCode.swapWireCodes 0 (ℓ + 1)))
        (Circuit.eval
          (UnitaryOracleCircuit.toCircuit (ℓ + 2) (languagePhaseOracle A)
            [.gate (false, (true, ℓ + 1, [])), .query q, .gate (false, (true, ℓ + 1, []))])
          (ket z₀)) = _
    rw [UnitaryOracleCircuit.toCircuit, List.filterMap_cons, hH_pg, List.filterMap_cons, hq_pg,
      List.filterMap_cons, hH_pg, List.filterMap_nil, Circuit.eval_cons, Circuit.eval_cons,
      Circuit.eval_cons, Circuit.eval_nil]
    rw [hH_z₀, map_add, map_smul, map_smul,
      eval_query_languagePhaseOracle_ket A q hwf_q z₀,
      eval_query_languagePhaseOracle_ket A q hwf_q z₁,
      hflip_z₀, hflip_z₁]
    simp only [Bool.false_eq_true, ↓reduceIte, one_smul]
    rw [map_add, map_smul, map_smul, map_smul, hH_z₀, hH_z₁]
    by_cases hxA : x ∈ A
    · have hstate :
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
              ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ket z₀ + (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ket z₁) +
            (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (-1 : ℂ) •
              ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ket z₀ - (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ket z₁) =
            ket z₁ := by
        ext u
        simp only [WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.add_apply, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul]
        linear_combination (ket z₁).ofLp u * (2 * hhalf)
      simp only [hxA, decide_true, ↓reduceIte, hstate, Circuit.eval_ofCodes_ket hswap_cl]
    · have hstate :
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
              ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ket z₀ + (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ket z₁) +
            (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (1 : ℂ) •
              ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ket z₀ - (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ket z₁) =
            ket z₀ := by
        ext u
        simp only [WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.add_apply, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul]
        linear_combination (ket z₀).ofLp u * (2 * hhalf)
      simp only [hxA, decide_false, Bool.false_eq_true, ↓reduceIte, hstate,
        Circuit.eval_ofCodes_ket hswap_cl]
  have hrun_psi :
      phaseKickbackVerifier.run (languagePhaseOracle A) x ψ =
        ψ.ofLp (fun _ => false) •
          phaseKickbackVerifier.run (languagePhaseOracle A) x (ket fun _ => false) := by
    conv_lhs => rw [hψ_ket]
    simp only [UniformUnitaryOracleVerifierFamily.run, map_smul]
  rw [UniformUnitaryOracleVerifierFamily.acceptProb, hrun_psi, hrun_ket]
  unfold measureProb
  have hscale (z : Fin (ℓ + 2) → Bool) :
      ∑ y ∈ accepting (ℓ + 2), ‖(ψ.ofLp (fun _ => false) • ket z).ofLp y‖ ^ 2 =
        if z ⟨0, by omega⟩ = true then 1 else 0 := by
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, hnorm_c, one_mul,
      ket_apply]
    have hterm (y : Fin (ℓ + 2) → Bool) :
        ‖if y = z then (1 : ℂ) else 0‖ ^ 2 = if y = z then (1 : ℝ) else 0 := by
      by_cases hyz : y = z <;> simp [hyz]
    simp_rw [hterm]
    rw [Finset.sum_ite_eq' (accepting (ℓ + 2)) z]
    exact if_congr (mem_accepting (by omega)) rfl rfl
  change ∑ y ∈ accepting (ℓ + 2),
    ‖(ψ.ofLp (fun _ => false) •
      ket (GateCode.classicalRun (GateCode.swapWireCodes 0 (ℓ + 1))
        (open Classical in if x ∈ A then z₁ else z₀))).ofLp y‖ ^ 2 = _
  rw [hscale]
  by_cases hxA : x ∈ A
  · simp only [hxA, ↓reduceIte]
    have hbit := GateCode.readBit_classicalRun_swapWireCodes (left := 0) (right := ℓ + 1)
      (width := ℓ + 2) (by omega) (by omega) (by omega) z₁
    rw [readBit_of_lt _ (show 0 < ℓ + 2 by omega),
      readBit_of_lt _ (show ℓ + 1 < ℓ + 2 by omega)] at hbit
    have hz₁_c : z₁ ⟨ℓ + 1, by omega⟩ = true := by simp [z₁]
    simp only [hbit, hz₁_c, ↓reduceIte]
  · simp only [hxA, ↓reduceIte]
    have hbit := GateCode.readBit_classicalRun_swapWireCodes (left := 0) (right := ℓ + 1)
      (width := ℓ + 2) (by omega) (by omega) (by omega) z₀
    rw [readBit_of_lt _ (show 0 < ℓ + 2 by omega),
      readBit_of_lt _ (show ℓ + 1 < ℓ + 2 by omega)] at hbit
    simp only [hbit, hz₀_ctrl, Bool.false_eq_true, ↓reduceIte]

/-- For every classical oracle `A`, `A` belongs to
`QMAWithUnitaryOracle (languagePhaseOracle A)`. -/
theorem oracle_mem_QMA_languagePhaseOracle (A : Set (List Bool)) :
    A ∈ QMAWithUnitaryOracle (languagePhaseOracle A) encBits := by
  refine ⟨phaseKickbackVerifier, fun x => ⟨fun hx => ?_, fun hx ψ hψ => ?_⟩⟩
  · refine ⟨ket (fun _ => false), norm_ket _, ?_⟩
    have hacc := phaseKickbackVerifier_acceptProb A (encBits x) (ket fun _ => false) (norm_ket _)
    rw [hacc, ite_eq_left (show encBits x ∈ A from hx)]
    norm_num
  · have hacc := phaseKickbackVerifier_acceptProb A (encBits x) ψ hψ
    rw [hacc, ite_eq_right (show encBits x ∉ A from hx)]
    norm_num

/-! ### 2. Concrete `A0PPWithOracle` and `PPWithOracle` membership witnesses -/

/-- Non-vacuous instantiation on `singletonOracle = {[true]}`:
`QMA_phaseOracle_subset_A0PPWithOracle` produces concrete `(g, T)` witnessing `T [true] < g [true]`
on accepting input `[true]` and `0 ≤ g x ∧ 2 * g x < T x` on rejecting inputs `[false]` and `[]`. -/
example :
    ∃ g ∈ GapPWithOracle singletonOracle encBits, ∃ T : List Bool → ℤ,
      ComputableInPolyTimeWithOracle singletonOracle T encBits encIntBin ∧
      T [true] < g [true] ∧
      (0 ≤ g [false] ∧ 2 * g [false] < T [false]) ∧
      (0 ≤ g [] ∧ 2 * g [] < T []) := by
  have hQMA :
      singletonOracle ∈ QMAWithUnitaryOracle (languagePhaseOracle singletonOracle) encBits :=
    oracle_mem_QMA_languagePhaseOracle singletonOracle
  obtain ⟨g, hg, T, hT, hsep⟩ := QMA_phaseOracle_subset_A0PPWithOracle singletonOracle encBits hQMA
  have hacc : [true] ∈ singletonOracle := rfl
  have hrej1 : [false] ∉ singletonOracle := by simp [singletonOracle]
  have hrej2 : ([] : List Bool) ∉ singletonOracle := by simp [singletonOracle]
  exact ⟨g, hg, T, hT, (hsep [true]).1 hacc, (hsep [false]).2 hrej1, (hsep []).2 hrej2⟩

/-- Non-vacuous instantiation of `QMA_phaseOracle_subset_PPWithOracle` on `singletonOracle`:
produces a concrete `PPWithOracle` verifier accepting `[true]` by strict majority and rejecting
`[false]` and `[]`. -/
example :
    ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool),
      ComputableInPolyTimeWithOracle singletonOracle V (encProd encBits encBits) encBool ∧
      2 ^ p.eval 1 < 2 * acceptCount V [true] (p.eval 1) ∧
      ¬(2 ^ p.eval 1 < 2 * acceptCount V [false] (p.eval 1)) ∧
      ¬(2 ^ p.eval 0 < 2 * acceptCount V [] (p.eval 0)) := by
  have hQMA :
      singletonOracle ∈ QMAWithUnitaryOracle (languagePhaseOracle singletonOracle) encBits :=
    oracle_mem_QMA_languagePhaseOracle singletonOracle
  obtain ⟨p, V, hV, hdec⟩ := QMA_phaseOracle_subset_PPWithOracle singletonOracle encBits hQMA
  have hacc : [true] ∈ singletonOracle := rfl
  have hrej1 : [false] ∉ singletonOracle := by simp [singletonOracle]
  have hrej2 : ([] : List Bool) ∉ singletonOracle := by simp [singletonOracle]
  refine ⟨p, V, hV, ?_, ?_, ?_⟩
  · simpa only [encBits_apply, List.length_singleton] using (hdec [true]).mp hacc
  · intro h
    exact hrej1 ((hdec [false]).mpr (by simpa only [encBits_apply, List.length_singleton] using h))
  · intro h
    exact hrej2 ((hdec []).mpr (by simpa only [encBits_apply, List.length_nil] using h))

/-! ### 3. Concrete trace-of-powers eigenvalue gap bounds -/

/-- Concrete finite-instance check of `re_trace_phaseRealAcceptOp_pow_bounds` on
`phaseKickbackVerifier` and `singletonOracle`: on accepting input `[true]`, `1 ≤ Re Tr(Q^2) ≤ 2`,
while on rejecting input `[false]`, `Re Tr(Q^2) = 0`. -/
example :
    (1 ≤ RCLike.re (LinearMap.trace ℂ _
        (phaseRealAcceptOp phaseKickbackVerifier singletonOracle [true] ^ 2)) ∧
      RCLike.re (LinearMap.trace ℂ _
        (phaseRealAcceptOp phaseKickbackVerifier singletonOracle [true] ^ 2)) ≤ 2) ∧
    RCLike.re (LinearMap.trace ℂ _
      (phaseRealAcceptOp phaseKickbackVerifier singletonOracle [false] ^ 2)) = 0 := by
  have hacc : [true] ∈ singletonOracle := rfl
  have hrej : [false] ∉ singletonOracle := by simp [singletonOracle]
  have h1 := re_trace_phaseRealAcceptOp_pow_bounds phaseKickbackVerifier singletonOracle [true]
    (c := 1) (s := 1) (by norm_num)
    ⟨ket (fun _ => false), norm_ket _, by
      rw [phaseKickbackVerifier_acceptProb _ _ _ (norm_ket _), ite_eq_left hacc]⟩
    (fun ψ hψ => by rw [phaseKickbackVerifier_acceptProb _ _ ψ hψ, ite_eq_left hacc]) 2
  have h0 := re_trace_phaseRealAcceptOp_pow_bounds phaseKickbackVerifier singletonOracle [false]
    (c := 0) (s := 0) le_rfl
    ⟨ket (fun _ => false), norm_ket _, by
      rw [phaseKickbackVerifier_acceptProb _ _ _ (norm_ket _), ite_eq_right hrej]⟩
    (fun ψ hψ => by rw [phaseKickbackVerifier_acceptProb _ _ ψ hψ, ite_eq_right hrej]) 2
  dsimp only [phaseKickbackVerifier] at h1 h0
  norm_num at h1 h0
  exact ⟨h1, le_antisymm h0.2 h0.1⟩

/-! ### 4. Unrelativized, polynomial-time oracle, and `PSPACE` corollaries -/

/-- Concrete check of `A0PPWithOracle_eq_A0PP`, `QMA_phaseOracle_empty_subset_A0PP`,
`QMA_phaseOracle_subset_A0PP_of_mem_P`, and `QMA_phaseOracle_subset_PSPACE`. -/
example :
    (∅ : Set (List Bool)) ∈ A0PP encBits ∧
    singletonOracle ∈ A0PP encBits ∧
    singletonOracle ∈ PSPACE encBits := by
  have hEmptyP : (∅ : Set (List Bool)) ∈ P encBits :=
    ⟨fun _ => false, .const false, fun _ => by simp⟩
  have hSingP : singletonOracle ∈ P encBits :=
    ⟨fun w => decide (w = [true]), by fun_prop, fun w => by simp [singletonOracle]⟩
  have hEmptyA0PP : (∅ : Set (List Bool)) ∈ A0PP encBits :=
    QMA_phaseOracle_empty_subset_A0PP encBits (oracle_mem_QMA_languagePhaseOracle ∅)
  have hSingA0PP : singletonOracle ∈ A0PP encBits :=
    QMA_phaseOracle_subset_A0PP_of_mem_P hSingP encBits
      (oracle_mem_QMA_languagePhaseOracle singletonOracle)
  have hSingPSPACE : singletonOracle ∈ PSPACE encBits :=
    QMA_phaseOracle_subset_PSPACE (P_subset_PSPACE hSingP) encBits
      (oracle_mem_QMA_languagePhaseOracle singletonOracle)
  have _ : A0PPWithOracle (∅ : Set (List Bool)) encBits = A0PP encBits :=
    A0PPWithOracle_eq_A0PP hEmptyP encBits
  exact ⟨hEmptyA0PP, hSingA0PP, hSingPSPACE⟩

/-! ### 4b. Concrete `witnessLength := 1` verifier exercising witness optimization -/

private def witnessKickbackInstructions (ℓ : ℕ) : UnitaryOracleCircuit :=
  [ .gate (false, (true, ℓ + 1, [])),
    .query ⟨false, some (ℓ + 1), List.range ℓ⟩,
    .gate (false, (true, ℓ + 1, [])),
    .gate (false, (false, ℓ + 2, [ℓ, ℓ + 1])) ] ++
    (GateCode.swapWireCodes 0 (ℓ + 2)).map fun g => .gate (false, g)

/-- Concrete 1-witness-qubit (`witnessLength := 1`) polynomial-time uniform phase-oracle verifier
family: accepts basis witness `|b⟩` with probability `1` iff `b = true ∧ x ∈ A` and `0` otherwise,
exercising nontrivial witness optimization and `(m + 1)`-qubit realified witness embedding. -/
def witnessPhaseVerifier : UniformUnitaryOracleVerifierFamily where
  description ℓ :=
    { width := ℓ + 3
      witnessLength := 1
      instructions := witnessKickbackInstructions ℓ }
  computableInPolyTime_description := by
    open scoped UnitaryOracleCircuitDescription UnitaryOracleQueryCode in
    have hphase : ComputableInPolyTime (fun g : GateCode => (false, g))
        encGateCode encPhaseGateCode := by
      unfold encPhaseGateCode
      fun_prop
    have hgate : ComputableInPolyTime (fun g : GateCode => UnitaryOracleGateCode.gate (false, g))
        encGateCode encUnitaryOracleGateCode := by
      fun_prop
    have hswap : ComputableInPolyTime (fun ℓ : ℕ => GateCode.swapWireCodes 0 (ℓ + 2))
        encUnary (encList encGateCode) := by
      unfold GateCode.swapWireCodes
      fun_prop
    have hinst : ComputableInPolyTime witnessKickbackInstructions encUnary
        (encList encUnitaryOracleGateCode) := by
      unfold witnessKickbackInstructions
      fun_prop
    fun_prop
  wellFormed ℓ := by
    refine ⟨by dsimp only; omega, by dsimp only; omega, fun g hg => ?_⟩
    dsimp only [witnessKickbackInstructions] at hg ⊢
    rcases List.mem_append.mp hg with hg | hg
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl
      · exact ⟨by omega, rfl⟩
      · refine ⟨List.nodup_range, fun w hw => ?_, fun c hc => ?_⟩
        · rw [List.mem_range] at hw; omega
        · cases hc
          refine ⟨by omega, ?_⟩
          rw [List.mem_range]; omega
      · exact ⟨by omega, rfl⟩
      · refine ⟨by simp, ?_, fun w hw => ?_⟩
        · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
            not_false_eq_true, and_true, not_or]
          exact ⟨⟨by omega, by omega⟩, by omega⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl | rfl <;> omega
    · obtain ⟨gc, hgc, rfl⟩ := List.mem_map.mp hg
      exact (GateCode.isClassical_swapWireCodes (by omega) (by omega) (by omega) gc hgc).2

/-- Exact acceptance probability of `witnessPhaseVerifier` against `languagePhaseOracle A` on any
1-qubit witness `ψ`: equals `‖ψ(|1⟩)‖^2` when `x ∈ A` and `0` when `x ∉ A`. -/
theorem witnessPhaseVerifier_acceptProb (A : Set (List Bool)) (x : List Bool)
    (ψ : Qubits (witnessPhaseVerifier.description x.length).witnessLength) :
    witnessPhaseVerifier.acceptProb (languagePhaseOracle A) x ψ =
      open Classical in if x ∈ A then ‖ψ.ofLp (fun _ => true)‖ ^ 2 else 0 := by
  let ℓ := x.length
  let q : UnitaryOracleQueryCode := ⟨false, some (ℓ + 1), List.range ℓ⟩
  have hwf_q : q.WellFormed (ℓ + 3) :=
    ⟨List.nodup_range, fun w hw => by rw [List.mem_range] at hw; omega,
      fun c hc => by cases hc; exact ⟨by omega, by rw [List.mem_range]; omega⟩⟩
  have hwf_h : GateCode.WellFormed (ℓ + 3) (true, ℓ + 1, []) := ⟨by omega, rfl⟩
  obtain ⟨pgH, hpgH⟩ := Option.isSome_iff_exists.mp (GateCode.isSome_toPlacedGate?_iff.mpr hwf_h)
  have hwf_tof : GateCode.WellFormed (ℓ + 3) (false, ℓ + 2, [ℓ, ℓ + 1]) := by
    refine ⟨by simp, ?_, fun w hw => ?_⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
        not_false_eq_true, and_true, not_or]
      exact ⟨⟨by omega, by omega⟩, by omega⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl <;> omega
  obtain ⟨pgT, hpgT⟩ := Option.isSome_iff_exists.mp (GateCode.isSome_toPlacedGate?_iff.mpr hwf_tof)
  have hswap_cl : GateCode.IsClassical (ℓ + 3) (GateCode.swapWireCodes 0 (ℓ + 2)) :=
    GateCode.isClassical_swapWireCodes (by omega) (by omega) (by omega)
  have hhalf : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hdesc_m : (witnessPhaseVerifier.description ℓ).witnessLength = 1 := rfl
  have hdesc_w : (witnessPhaseVerifier.description ℓ).width = ℓ + 3 := rfl
  have hwit_val (i : Fin (witnessPhaseVerifier.description ℓ).witnessLength) :
      (witnessPhaseVerifier.witnessQubits ℓ i).val = ℓ + i.val := by
    simp only [UniformUnitaryOracleVerifierFamily.witnessQubits, blockEmb_apply_val]
    omega
  -- Basis state of the `(ℓ + 3)`-qubit register with witness bit `b`.
  let z0 (b : Bool) : Fin (ℓ + 3) → Bool :=
    glue (witnessPhaseVerifier.witnessQubits ℓ) (fun _ => b) (inputState (ℓ + 3) x)
  have hz0_wit (b : Bool) : z0 b ⟨ℓ, by omega⟩ = b := by
    have h0 : witnessPhaseVerifier.witnessQubits ℓ ⟨0, by rw [hdesc_m]; omega⟩ =
        ⟨ℓ, by rw [hdesc_w]; omega⟩ :=
      Fin.ext (by rw [hwit_val]; dsimp only; omega)
    change glue (witnessPhaseVerifier.witnessQubits ℓ) (fun _ => b) (inputState (ℓ + 3) x)
      ⟨ℓ, by rw [hdesc_w]; omega⟩ = b
    rw [← h0]; exact glue_apply_emb _ _ _ _
  have hz0_ctrl (b : Bool) : z0 b ⟨ℓ + 1, by omega⟩ = false := by
    have hnot : ∀ i : Fin (witnessPhaseVerifier.description ℓ).witnessLength,
        witnessPhaseVerifier.witnessQubits ℓ i ≠ ⟨ℓ + 1, by rw [hdesc_w]; omega⟩ := by
      intro i h
      have hv := congrArg Fin.val h
      rw [hwit_val] at hv
      have hi : i.val < 1 := hdesc_m ▸ i.isLt
      dsimp only at hv
      omega
    change glue (witnessPhaseVerifier.witnessQubits ℓ) (fun _ => b)
      (inputState (witnessPhaseVerifier.description ℓ).width x)
      ⟨ℓ + 1, by rw [hdesc_w]; omega⟩ = false
    rw [glue_of_not _ _ _ hnot, inputState, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by dsimp only; omega)]
    rfl
  have hz0_out (b : Bool) : z0 b ⟨ℓ + 2, by omega⟩ = false := by
    have hnot : ∀ i : Fin (witnessPhaseVerifier.description ℓ).witnessLength,
        witnessPhaseVerifier.witnessQubits ℓ i ≠ ⟨ℓ + 2, by rw [hdesc_w]; omega⟩ := by
      intro i h
      have hv := congrArg Fin.val h
      rw [hwit_val] at hv
      have hi : i.val < 1 := hdesc_m ▸ i.isLt
      dsimp only at hv
      omega
    change glue (witnessPhaseVerifier.witnessQubits ℓ) (fun _ => b)
      (inputState (witnessPhaseVerifier.description ℓ).width x)
      ⟨ℓ + 2, by rw [hdesc_w]; omega⟩ = false
    rw [glue_of_not _ _ _ hnot, inputState, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by dsimp only; omega)]
    rfl
  let z1 (b : Bool) : Fin (ℓ + 3) → Bool := Function.update (z0 b) ⟨ℓ + 1, by omega⟩ true
  have hrun_basis (b : Bool) :
      witnessPhaseVerifier.run (languagePhaseOracle A) x (ket fun _ => b) =
        open Classical in
        let mid := if x ∈ A then z1 b else z0 b
        let afterT := Function.update mid ⟨ℓ + 2, by omega⟩
          (mid ⟨ℓ + 2, by omega⟩ ^^ [ℓ, ℓ + 1].all fun c => (List.ofFn mid).getD c false)
        ket (GateCode.classicalRun (GateCode.swapWireCodes 0 (ℓ + 2)) afterT) := by
    have hinit : witnessPhaseVerifier.initialState x (ket fun _ => b) = ket (z0 b) := by
      rw [UniformUnitaryOracleVerifierFamily.initialState, embedState_ket]
      rfl
    have hz0_uf : Function.update (z0 b) ⟨ℓ + 1, by omega⟩ false = z0 b := by
      funext i; by_cases hi : i = ⟨ℓ + 1, by omega⟩
      · subst hi; simp [hz0_ctrl b]
      · simp [Function.update_of_ne hi]
    have hz1_uf : Function.update (z1 b) ⟨ℓ + 1, by omega⟩ false = z0 b := by
      funext i; by_cases hi : i = ⟨ℓ + 1, by omega⟩
      · subst hi; simp [hz0_ctrl b]
      · simp [z1, Function.update_of_ne hi]
    have hz1_ut : Function.update (z1 b) ⟨ℓ + 1, by omega⟩ true = z1 b := by
      funext i; by_cases hi : i = ⟨ℓ + 1, by omega⟩
      · subst hi; simp [z1]
      · simp [z1, Function.update_of_ne hi]
    have hH_z0 : pgH.eval (ket (z0 b)) =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ket (z0 b) + (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ket (z1 b) := by
      rw [GateCode.eval_toPlacedGate_hadamard_ket hpgH (by omega), Fintype.sum_bool]
      simp only [hz0_ctrl b, Bool.false_and, Bool.false_eq_true, ↓reduceIte, one_mul, hz0_uf, z1]
      exact add_comm _ _
    have hH_z1 : pgH.eval (ket (z1 b)) =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ket (z0 b) - (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ket (z1 b) := by
      rw [GateCode.eval_toPlacedGate_hadamard_ket hpgH (by omega), Fintype.sum_bool]
      have hz1_c : z1 b ⟨ℓ + 1, by omega⟩ = true := by simp [z1]
      simp only [hz1_c, Bool.true_and, Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul,
        hz1_uf, hz1_ut, neg_smul, sub_eq_add_neg]
      exact add_comm _ _
    have hflip_z0 : phaseQueryFlip A q (List.ofFn (z0 b)) = false := by
      simp only [phaseQueryFlip, q, Option.elim_some,
        List.getD_ofFn_of_lt (z0 b) (show ℓ + 1 < ℓ + 3 by omega) false, hz0_ctrl b, Bool.false_and]
    have hwires_z1 : (List.range ℓ).map (fun w => (List.ofFn (z1 b)).getD w false) = x := by
      apply List.ext_getElem
      · simp only [List.length_map, List.length_range, ℓ]
      · intro i hi₁ hi₂
        simp only [List.length_map, List.length_range] at hi₁
        rw [List.getElem_map, List.getElem_range,
          List.getD_ofFn_of_lt (z1 b) (show i < ℓ + 3 by omega) false]
        have hne : (⟨i, by omega⟩ : Fin (ℓ + 3)) ≠ ⟨ℓ + 1, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp only at this; omega
        have hnot : ∀ j : Fin (witnessPhaseVerifier.description ℓ).witnessLength,
            witnessPhaseVerifier.witnessQubits ℓ j ≠ ⟨i, by rw [hdesc_w]; omega⟩ := by
          intro j h
          have hv := congrArg Fin.val h
          rw [hwit_val] at hv
          dsimp only at hv
          omega
        simp only [z1, Function.update_of_ne hne, z0]
        change glue (witnessPhaseVerifier.witnessQubits ℓ) (fun _ => b)
          (inputState (witnessPhaseVerifier.description ℓ).width x)
          ⟨i, by rw [hdesc_w]; omega⟩ = x[i]
        rw [glue_of_not _ _ _ hnot, inputState, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hi₂, Option.getD_some]
    have hflip_z1 : phaseQueryFlip A q (List.ofFn (z1 b)) = open Classical in decide (x ∈ A) := by
      have hz1_c : z1 b ⟨ℓ + 1, by omega⟩ = true := by simp [z1]
      simp only [phaseQueryFlip, q, Option.elim_some,
        List.getD_ofFn_of_lt (z1 b) (show ℓ + 1 < ℓ + 3 by omega) false, hz1_c, Bool.true_and]
      by_cases hxA : x ∈ A
      · have hx' : (List.range ℓ).map (fun w => (List.ofFn (z1 b)).getD w false) ∈ A :=
          hwires_z1.symm ▸ hxA
        simp only [hxA, hx', decide_true]
      · have hx' : (List.range ℓ).map (fun w => (List.ofFn (z1 b)).getD w false) ∉ A :=
          hwires_z1.symm ▸ hxA
        simp only [hxA, hx', decide_false]
    rw [UniformUnitaryOracleVerifierFamily.run, hinit]
    change Circuit.eval
        (UnitaryOracleCircuit.toCircuit (ℓ + 3) (languagePhaseOracle A)
          (witnessKickbackInstructions ℓ))
        (ket (z0 b)) = _
    unfold witnessKickbackInstructions
    rw [UnitaryOracleCircuit.toCircuit_append, Circuit.eval_append,
      UnitaryOracleCircuit.toCircuit_map_gateCode]
    have hq_pg : (UnitaryOracleGateCode.query q).toPlacedGate? (ℓ + 3) (languagePhaseOracle A) =
        some (q.toPlacedGate (languagePhaseOracle A) hwf_q) := by
      simp only [UnitaryOracleGateCode.toPlacedGate?, dite_eq_left hwf_q]
    have hH_pg : (UnitaryOracleGateCode.gate (false, (true, ℓ + 1, []))).toPlacedGate? (ℓ + 3)
        (languagePhaseOracle A) = some pgH := by
      simp only [UnitaryOracleGateCode.toPlacedGate?, PhaseGateCode.toPlacedGate?, hpgH]
    have hT_pg :
        (UnitaryOracleGateCode.gate (false, (false, ℓ + 2, [ℓ, ℓ + 1]))).toPlacedGate? (ℓ + 3)
          (languagePhaseOracle A) = some pgT := by
      simp only [UnitaryOracleGateCode.toPlacedGate?, PhaseGateCode.toPlacedGate?, hpgT]
    change Circuit.eval (Circuit.ofCodes (ℓ + 3) (GateCode.swapWireCodes 0 (ℓ + 2)))
        (Circuit.eval
          (UnitaryOracleCircuit.toCircuit (ℓ + 3) (languagePhaseOracle A)
            [.gate (false, (true, ℓ + 1, [])), .query q,
             .gate (false, (true, ℓ + 1, [])), .gate (false, (false, ℓ + 2, [ℓ, ℓ + 1]))])
          (ket (z0 b))) = _
    rw [UnitaryOracleCircuit.toCircuit, List.filterMap_cons, hH_pg, List.filterMap_cons, hq_pg,
      List.filterMap_cons, hH_pg, List.filterMap_cons, hT_pg, List.filterMap_nil,
      Circuit.eval_cons, Circuit.eval_cons, Circuit.eval_cons, Circuit.eval_cons, Circuit.eval_nil]
    rw [hH_z0, map_add, map_smul, map_smul,
      eval_query_languagePhaseOracle_ket A q hwf_q (z0 b),
      eval_query_languagePhaseOracle_ket A q hwf_q (z1 b),
      hflip_z0, hflip_z1]
    simp only [Bool.false_eq_true, ↓reduceIte, one_smul]
    rw [map_add, map_smul, map_smul, map_smul, hH_z0, hH_z1]
    by_cases hxA : x ∈ A
    · have hstate :
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
              ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ket (z0 b) +
                (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ket (z1 b)) +
            (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (-1 : ℂ) •
              ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ket (z0 b) -
                (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ket (z1 b)) =
            ket (z1 b) := by
        ext u
        simp only [WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.add_apply, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul]
        linear_combination (ket (z1 b)).ofLp u * (2 * hhalf)
      simp only [hxA, decide_true, ↓reduceIte, hstate,
        GateCode.eval_toPlacedGate_ket hpgT (show ℓ + 2 < ℓ + 3 by omega),
        Circuit.eval_ofCodes_ket hswap_cl]
    · have hstate :
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
              ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ket (z0 b) +
                (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ket (z1 b)) +
            (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (1 : ℂ) •
              ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ket (z0 b) -
                (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ket (z1 b)) =
            ket (z0 b) := by
        ext u
        simp only [WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.add_apply, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul]
        linear_combination (ket (z0 b)).ofLp u * (2 * hhalf)
      simp only [hxA, decide_false, Bool.false_eq_true, ↓reduceIte, hstate,
        GateCode.eval_toPlacedGate_ket hpgT (show ℓ + 2 < ℓ + 3 by omega),
        Circuit.eval_ofCodes_ket hswap_cl]
  -- Decompose any 1-qubit witness `ψ = c0 • |0⟩ + c1 • |1⟩`.
  have hψ_dec : ψ = ψ.ofLp (fun _ => false) • ket (fun _ => false) +
      ψ.ofLp (fun _ => true) • ket (fun _ => true) := by
    let idx0 : Fin (witnessPhaseVerifier.description x.length).witnessLength :=
      ⟨0, by rw [hdesc_m]; omega⟩
    ext y
    have hy : y = (fun _ => y idx0) := funext fun i => by
      have hi_lt : i.val < 1 := hdesc_m ▸ i.isLt
      have hi : i = idx0 := Fin.ext (by dsimp only [idx0]; omega)
      rw [hi]
    rw [hy]
    cases y idx0
    · simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        ket_apply, ↓reduceIte, mul_one]
      have hne : (fun _ : Fin (witnessPhaseVerifier.description x.length).witnessLength => false) ≠
          fun _ => true := fun h => by
        have := congrFun h idx0; cases this
      simp [hne]
    · simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        ket_apply, ↓reduceIte, mul_one]
      have hne : (fun _ : Fin (witnessPhaseVerifier.description x.length).witnessLength => true) ≠
          fun _ => false := fun h => by
        have := congrFun h idx0; cases this
      simp [hne]
  let outState (b : Bool) : Fin (ℓ + 3) → Bool :=
    open Classical in
    let mid := if x ∈ A then z1 b else z0 b
    let afterT := Function.update mid ⟨ℓ + 2, by omega⟩
      (mid ⟨ℓ + 2, by omega⟩ ^^ [ℓ, ℓ + 1].all fun c => (List.ofFn mid).getD c false)
    GateCode.classicalRun (GateCode.swapWireCodes 0 (ℓ + 2)) afterT
  have hrun_psi :
      witnessPhaseVerifier.run (languagePhaseOracle A) x ψ =
        ψ.ofLp (fun _ => false) • ket (outState false) +
        ψ.ofLp (fun _ => true) • ket (outState true) := by
    conv_lhs => rw [hψ_dec]
    simp only [UniformUnitaryOracleVerifierFamily.run, map_add, map_smul]
    rw [← UniformUnitaryOracleVerifierFamily.run, ← UniformUnitaryOracleVerifierFamily.run,
      hrun_basis false, hrun_basis true]
    rfl
  have hout_bit (b : Bool) :
      outState b ⟨0, by omega⟩ = open Classical in (decide (x ∈ A) && b) := by
    dsimp only [outState]
    have hswap := GateCode.readBit_classicalRun_swapWireCodes (left := 0) (right := ℓ + 2)
      (width := ℓ + 3) (by omega) (by omega) (by omega)
      (Function.update (open Classical in if x ∈ A then z1 b else z0 b) ⟨ℓ + 2, by omega⟩
        ((open Classical in if x ∈ A then z1 b else z0 b) ⟨ℓ + 2, by omega⟩ ^^
          [ℓ, ℓ + 1].all fun c =>
            (List.ofFn (open Classical in if x ∈ A then z1 b else z0 b)).getD c false))
    rw [readBit_of_lt _ (show 0 < ℓ + 3 by omega),
      readBit_of_lt _ (show ℓ + 2 < ℓ + 3 by omega)] at hswap
    rw [hswap, Function.update_self]
    by_cases hxA : x ∈ A
    · have hne_out : (⟨ℓ + 2, by omega⟩ : Fin (ℓ + 3)) ≠ ⟨ℓ + 1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp only at this; omega
      have hne_wit : (⟨ℓ, by omega⟩ : Fin (ℓ + 3)) ≠ ⟨ℓ + 1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp only at this; omega
      simp only [hxA, ↓reduceIte, decide_true, Bool.true_and, List.all_cons, List.all_nil,
        List.getD_ofFn_of_lt (z1 b) (show ℓ < ℓ + 3 by omega) false,
        List.getD_ofFn_of_lt (z1 b) (show ℓ + 1 < ℓ + 3 by omega) false,
        z1, Function.update_of_ne hne_out, Function.update_of_ne hne_wit, Function.update_self,
        hz0_out b, hz0_wit b, Bool.false_xor, Bool.and_true]
    · simp only [hxA, ↓reduceIte, decide_false, Bool.false_and, List.all_cons, List.all_nil,
        List.getD_ofFn_of_lt (z0 b) (show ℓ < ℓ + 3 by omega) false,
        List.getD_ofFn_of_lt (z0 b) (show ℓ + 1 < ℓ + 3 by omega) false,
        hz0_out b, hz0_ctrl b, Bool.and_false, Bool.false_xor]
  have hout_false_not_acc : outState false ∉ accepting (ℓ + 3) := by
    rw [mem_accepting (by omega), hout_bit false]
    simp
  rw [UniformUnitaryOracleVerifierFamily.acceptProb, hrun_psi]
  unfold measureProb
  have hterm (y : Fin (ℓ + 3) → Bool) (hy : y ∈ accepting (ℓ + 3)) :
      ‖(ψ.ofLp (fun _ => false) • ket (outState false) +
        ψ.ofLp (fun _ => true) • ket (outState true)).ofLp y‖ ^ 2 =
      if y = outState true then ‖ψ.ofLp (fun _ => true)‖ ^ 2 else 0 := by
    have hne : y ≠ outState false := fun h => hout_false_not_acc (h ▸ hy)
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      ket_apply, hne, ↓reduceIte, mul_zero, zero_add]
    by_cases hyt : y = outState true
    · simp [hyt]
    · simp [hyt]
  change ∑ y ∈ accepting (ℓ + 3),
    ‖(ψ.ofLp (fun _ => false) • ket (outState false) +
      ψ.ofLp (fun _ => true) • ket (outState true)).ofLp y‖ ^ 2 = _
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (accepting (ℓ + 3)) (outState true)]
  by_cases hxA : x ∈ A
  · have hmem : outState true ∈ accepting (ℓ + 3) := by
      rw [mem_accepting (by omega), hout_bit true]
      simp [hxA]
    simp [hxA, hmem]
  · have hmem : outState true ∉ accepting (ℓ + 3) := by
      rw [mem_accepting (by omega), hout_bit true]
      simp [hxA]
    simp [hxA, hmem]

/-- Non-vacuous `witnessLength := 1` instantiation on `singletonOracle = {[true]}`:
1. Witness optimization is strictly nontrivial (`|0⟩` has acceptance probability `0`, `|1⟩` has
   acceptance probability `1` on `[true] ∈ singletonOracle`, while every unit witness has
   acceptance probability `0` on `[false] ∉ singletonOracle`).
2. `re_trace_phaseRealAcceptOp_pow_bounds` yields `1 ≤ Re Tr(Q_{[true]}^2) ≤ 4` (with `2^{m+1}=4`)
   and `Re Tr(Q_{[false]}^2) = 0`.
3. `QMA_phaseOracle_subset_A0PPWithOracle` produces a concrete `A0PPWithOracle` witness for
   `singletonOracle` through this `witnessLength := 1` verifier. -/
example :
    witnessPhaseVerifier.acceptProb (languagePhaseOracle singletonOracle) [true]
        (ket fun _ => false) = 0 ∧
    witnessPhaseVerifier.acceptProb (languagePhaseOracle singletonOracle) [true]
        (ket fun _ => true) = 1 ∧
    (1 ≤ RCLike.re (LinearMap.trace ℂ _
        (phaseRealAcceptOp witnessPhaseVerifier singletonOracle [true] ^ 2)) ∧
      RCLike.re (LinearMap.trace ℂ _
        (phaseRealAcceptOp witnessPhaseVerifier singletonOracle [true] ^ 2)) ≤ 4) ∧
    RCLike.re (LinearMap.trace ℂ _
      (phaseRealAcceptOp witnessPhaseVerifier singletonOracle [false] ^ 2)) = 0 ∧
    singletonOracle ∈ A0PPWithOracle singletonOracle encBits := by
  have hacc : [true] ∈ singletonOracle := rfl
  have hrej : [false] ∉ singletonOracle := by simp [singletonOracle]
  have hp0 : witnessPhaseVerifier.acceptProb (languagePhaseOracle singletonOracle) [true]
      (ket fun _ => false) = 0 := by
    rw [witnessPhaseVerifier_acceptProb, ite_eq_left hacc, ket_apply]
    have hne :
        (fun _ : Fin (witnessPhaseVerifier.description [true].length).witnessLength => true) ≠
          fun _ => false := by
      intro h
      have := congrFun h ⟨0, by dsimp [witnessPhaseVerifier]; omega⟩
      cases this
    rw [ite_eq_right hne]
    simp
  have hp1 : witnessPhaseVerifier.acceptProb (languagePhaseOracle singletonOracle) [true]
      (ket fun _ => true) = 1 := by
    rw [witnessPhaseVerifier_acceptProb, ite_eq_left hacc, ket_apply]
    simp
  have hle1 (ψ : Qubits 1) (hψ : ‖ψ‖ = 1) : ‖ψ.ofLp (fun _ => true)‖ ^ 2 ≤ 1 := by
    have hsq : ‖ψ‖ ^ 2 = 1 := by rw [hψ, one_pow]
    rw [← hsq, EuclideanSpace.norm_sq_eq]
    exact Finset.single_le_sum (f := fun i : Fin 1 → Bool => ‖ψ.ofLp i‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ (fun _ => true))
  have htr1 := re_trace_phaseRealAcceptOp_pow_bounds witnessPhaseVerifier singletonOracle [true]
    (c := 1) (s := 1) (by norm_num)
    ⟨ket (fun _ => true), norm_ket _, by rw [hp1]⟩
    (fun ψ hψ => by rw [witnessPhaseVerifier_acceptProb, ite_eq_left hacc]; exact hle1 ψ hψ) 2
  have htr0 := re_trace_phaseRealAcceptOp_pow_bounds witnessPhaseVerifier singletonOracle [false]
    (c := 0) (s := 0) le_rfl
    ⟨ket (fun _ => false), norm_ket _, by rw [witnessPhaseVerifier_acceptProb, ite_eq_right hrej]⟩
    (fun ψ _ => by rw [witnessPhaseVerifier_acceptProb, ite_eq_right hrej]) 2
  dsimp only [witnessPhaseVerifier] at htr1 htr0
  norm_num at htr1 htr0
  have hQMA :
      singletonOracle ∈ QMAWithUnitaryOracle (languagePhaseOracle singletonOracle) encBits := by
    refine ⟨witnessPhaseVerifier, fun x => ⟨fun hx => ?_, fun hx ψ _ => ?_⟩⟩
    · refine ⟨ket (fun _ => true), norm_ket _, ?_⟩
      rw [witnessPhaseVerifier_acceptProb, ite_eq_left (show encBits x ∈ singletonOracle from hx),
        ket_apply]
      norm_num
    · rw [witnessPhaseVerifier_acceptProb, ite_eq_right (show encBits x ∉ singletonOracle from hx)]
      norm_num
  exact ⟨hp0, hp1, htr1, le_antisymm htr0.2 htr0.1,
    QMA_phaseOracle_subset_A0PPWithOracle singletonOracle encBits hQMA⟩

end CslibFrontierTests.OracleQMAA0PPContainment
