/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.Formula.MartonTransportationKW
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.Filter

/-!
# Tests for `CslibFrontier.Computability.Circuit.Boolean.Formula.MartonTransportationKW`

Concrete verification of:
1. 1-round non-solvability of `KW_{parity 2}` (`¬p.Solves DiffersAt ...` when `p.depth ≤ 1`);
2. Strict `< 1 / 2` expected Marton $T_1$ transportation for the 2-bit lifted protocol
   `pTwoBitBlock0On3` across `m = 3` independent `parity 2` blocks;
3. Exact outer/inner KL conservation (`expected_innerEventKL_step_eq`) versus strict slack and
   tightness in `expected_innerEventKL_step_le` on `Bool × (Fin 1 → Bool)` under outer-revealing
   (`msg z = z.1`) and inner-revealing (`msg z = z.2 0`) 1-bit messages.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Circuit.Boolean.Formula.MartonKW

open Cslib Cslib.Circuits.Boolean Cslib.Communication Cslib.Probability Cslib.Probability.PMF
  Finset

/-- No 1-round (`depth ≤ 1`) protocol can solve `KW_{parity 2}`: by pigeonhole on the 4 valid input
pairs, `leafCount ≤ 2` forces two incompatible pairs to share a leaf. -/
example (p : KWProtocol (Fin 2)) (hp : p.depth ≤ 1) :
    ¬p.Solves DiffersAt {x | parity 2 x = true} {y | parity 2 y = false} := by
  intro hsolves
  let x₀ : BitString 2 := ![true, false]
  let x₁ : BitString 2 := ![false, true]
  let y₀ : BitString 2 := ![false, false]
  let y₁ : BitString 2 := ![true, true]
  have hx₀ : parity 2 x₀ = true := by decide
  have hx₁ : parity 2 x₁ = true := by decide
  have hy₀ : parity 2 y₀ = false := by decide
  have hy₁ : parity 2 y₁ = false := by decide
  have hleaves : p.leafCount ≤ 2 := by
    have h := p.leafCount_le_two_pow_depth
    have hpow : 2 ^ p.depth ≤ 2 ^ 1 := Nat.pow_le_pow_right (by omega) hp
    omega
  have hneq_row : p.leaf x₀ y₀ ≠ p.leaf x₀ y₁ := by
    intro heq
    have hc0 := hsolves x₀ hx₀ y₀ hy₀
    have hc1 := hsolves x₀ hx₀ y₁ hy₁
    rw [Protocol.run_eq_leafOutput_leaf] at hc0 hc1
    rw [heq] at hc0
    generalize p.leafOutput (p.leaf x₀ y₁) = c at hc0 hc1
    fin_cases c
    · exact hc1 (by decide)
    · exact hc0 (by decide)
  have hneq_col : p.leaf x₀ y₀ ≠ p.leaf x₁ y₀ := by
    intro heq
    have hc0 := hsolves x₀ hx₀ y₀ hy₀
    have hc1 := hsolves x₁ hx₁ y₀ hy₀
    rw [Protocol.run_eq_leafOutput_leaf] at hc0 hc1
    rw [heq] at hc0
    generalize p.leafOutput (p.leaf x₁ y₀) = c at hc0 hc1
    fin_cases c
    · exact hc1 (by decide)
    · exact hc0 (by decide)
  have hneq_diag : p.leaf x₀ y₁ ≠ p.leaf x₁ y₀ := by
    intro heq
    have hm1 := (Protocol.leaf_eq_iff.mp rfl : x₀ ∈ p.leafAlice (p.leaf x₀ y₁) ∧ _)
    have hm2 := (Protocol.leaf_eq_iff.mp heq.symm : x₁ ∈ p.leafAlice (p.leaf x₀ y₁) ∧
      y₀ ∈ p.leafBob (p.leaf x₀ y₁))
    have hrect : p.leaf x₀ y₀ = p.leaf x₀ y₁ := Protocol.leaf_eq_iff.mpr ⟨hm1.1, hm2.2⟩
    exact hneq_row hrect
  have hcard3 : 3 ≤ Fintype.card (Fin p.leafCount) := by
    have hsub : ({p.leaf x₀ y₀, p.leaf x₀ y₁, p.leaf x₁ y₀} :
        Finset (Fin p.leafCount)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hneq_diag]
      · simp [hneq_row, hneq_col]
    rw [← hsub]
    exact Finset.card_le_univ _
  rw [Fintype.card_fin] at hcard3
  omega

/-- Concrete 2-bit protocol lifting `pXor2` to block `0` of `m = 3` independent `parity 2` blocks,
verifying strict `< 1 / 2` expected Marton $T_1$ transportation across its 4 leaves. -/
example :
    let pTwoBitBlock0On3 : Protocol (Fin 3 → BitString 2) (Fin 3 → BitString 2) (Fin 2) :=
      pXor2.comap (fun x => x 0) (fun y => y 0)
    let ν : Unit → Fin 3 → PMF (BitString 2 × BitString 2) := fun _ _ => parity2KWPMF
    let proj : Unit × (Fin 3 → BitString 2 × BitString 2) →
        (Fin 3 → BitString 2) × (Fin 3 → BitString 2) :=
      fun uz => (fun i => (uz.2 i).1, fun i => (uz.2 i).2)
    ∑ ℓ : Fin pTwoBitBlock0On3.leafCount,
        ((liftedBlockPMF (PMF.pure ()) ν).toOuterMeasure
          (protocolLeafEvent pTwoBitBlock0On3 proj Set.univ ℓ)).toReal *
          martonRectTransport1 (fun _ => activeUniformWeight univ) (PMF.pure ()) ν
            (protocolLeafEvent pTwoBitBlock0On3 proj Set.univ ℓ) < 1 / 2 := by
  intro pTwoBitBlock0On3 ν proj
  have hdepth : pTwoBitBlock0On3.depth ≤ 2 := by
    simp [pTwoBitBlock0On3, Protocol.depth_comap, depth_pXor2]
  exact expected_transport_twoBit_protocol_lt_half (by omega) pTwoBitBlock0On3 hdepth _

private theorem sum_fin1_bool (f : (Fin 1 → Bool) → ℝ) :
    (∑ x : Fin 1 → Bool, f x) = f (fun _ => true) + f (fun _ => false) :=
  (Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) f (fun b => f (fun _ => b)) fun x =>
    congrArg f (funext fun i => by fin_cases i; rfl)).trans (Fintype.sum_bool _)

private theorem liftedBlock_bool_fin1_toReal (z : Bool × (Fin 1 → Bool)) :
    (liftedBlockPMF (PMF.uniformOfFintype Bool)
      (fun _ (_ : Fin 1) => PMF.uniformOfFintype Bool) z).toReal = 1 / 4 := by
  rcases z with ⟨θ, x⟩
  rw [liftedBlockPMF, bind_map_prodMk_apply]
  simp [PMF.pi_apply, PMF.uniformOfFintype_apply]
  norm_num

/-- Outer-revealing message `msg z = z.1` on `Bool × (Fin 1 → Bool)`: outer KL increases by
`Real.log 2`, expected inner KL stays `0` (`expected_innerEventKL_step_eq`), and
`expected_innerEventKL_step_le` has strict `< Real.log 2` slack. -/
example :
    let μ_out : PMF Bool := PMF.uniformOfFintype Bool
    let ν : Bool → Fin 1 → PMF Bool := fun _ _ => PMF.uniformOfFintype Bool
    let L := liftedBlockPMF μ_out ν
    let msg : Bool × (Fin 1 → Bool) → Bool := Prod.fst
    ∀ hR : ∃ z ∈ (Set.univ : Set (Bool × (Fin 1 → Bool))), z ∈ L.support,
      let q := stepTrueProb L Set.univ hR msg
      (1 - q) * outerEventKL μ_out ν (splitFalse Set.univ msg) +
          q * outerEventKL μ_out ν (splitTrue Set.univ msg) -
          outerEventKL μ_out ν Set.univ = Real.log 2 ∧
      (1 - q) * innerEventKL μ_out ν (splitFalse Set.univ msg) +
          q * innerEventKL μ_out ν (splitTrue Set.univ msg) = 0 ∧
      (1 - q) * innerEventKL μ_out ν (splitFalse Set.univ msg) +
          q * innerEventKL μ_out ν (splitTrue Set.univ msg) <
        innerEventKL μ_out ν Set.univ + binaryNatEntropy q := by
  intro μ_out ν L msg hR q
  have hfilt : L.filter Set.univ hR = L :=
    filter_eq_self_of_support_subset L Set.univ hR (Set.subset_univ _)
  have hq : q = 1 / 2 := by
    rw [show q = ((L.filter Set.univ hR).toOuterMeasure {z | msg z = true}).toReal from rfl,
      hfilt, toOuterMeasure_apply_toReal, Fintype.sum_prod_type, Fintype.sum_bool, sum_fin1_bool,
      sum_fin1_bool]
    simp [msg, L, μ_out, ν, liftedBlock_bool_fin1_toReal]
    norm_num
  have hsupp (b : Bool) : ∃ z ∈ ({z : Bool × (Fin 1 → Bool) | z.1 = b} : Set _), z ∈ L.support :=
    ⟨(b, fun _ => false), rfl, by
      rw [PMF.mem_support_iff]
      intro h0
      have := liftedBlock_bool_fin1_toReal (b, fun _ => false)
      dsimp only [L, μ_out, ν] at h0
      simp [h0] at this⟩
  have hout (b : Bool) (S : Set (Bool × (Fin 1 → Bool)))
      (hS : S = {z | z.1 = b}) : outerEventKL μ_out ν S = Real.log 2 := by
    subst hS
    have hmap : ((L.filter {z | z.1 = b} (hsupp b)).map Prod.fst) = PMF.pure b := by
      ext θ
      rw [map_apply_eq_toOuterMeasure]
      by_cases hθ : θ = b
      · subst hθ
        rw [PMF.pure_apply_self]
        exact (L.filter _ (hsupp θ)).toOuterMeasure_apply_eq_one_iff _ |>.mpr fun z hz =>
          ((PMF.mem_support_filter_iff (hsupp θ)).mp hz).1
      · rw [PMF.pure_apply_of_ne _ _ hθ]
        exact toOuterMeasure_eq_zero_of_forall_notMem_support _ fun z hz h =>
          hθ (h.symm.trans ((PMF.mem_support_filter_iff (hsupp b)).mp hz).1)
    rw [outerEventKL, dite_eq_left (hsupp b), hmap]
    cases b <;>
      simp [klSum, μ_out, PMF.uniformOfFintype_apply]
  have hout_univ : outerEventKL μ_out ν Set.univ = 0 := by
    linarith [eventKL_liftedBlockPMF_eq_outer_add_inner μ_out ν Set.univ,
      eventKL_univ L, innerEventKL_univ μ_out ν]
  have hΔ : (1 - q) * outerEventKL μ_out ν (splitFalse Set.univ msg) +
      q * outerEventKL μ_out ν (splitTrue Set.univ msg) - outerEventKL μ_out ν Set.univ =
      Real.log 2 := by
    rw [hout false _ (by simp [splitFalse, msg]), hout true _ (by simp [splitTrue, msg]),
      hout_univ, hq]
    ring
  have hent : binaryNatEntropy q = Real.log 2 := by rw [hq, binaryNatEntropy_half]
  have hinn : (1 - q) * innerEventKL μ_out ν (splitFalse Set.univ msg) +
      q * innerEventKL μ_out ν (splitTrue Set.univ msg) = 0 := by
    linarith [expected_innerEventKL_step_eq μ_out ν Set.univ hR msg,
      innerEventKL_univ μ_out ν, hΔ, hent]
  exact ⟨hΔ, hinn, by
    rw [hinn, innerEventKL_univ, zero_add, hent]
    exact Real.log_pos (by norm_num)⟩

/-- Inner-revealing message `msg z = z.2 0` on `Bool × (Fin 1 → Bool)`: outer KL stays `0` on
both branches (`Δ_out = 0`), and expected inner KL attains the full `Real.log 2` upper bound of
`expected_innerEventKL_step_le` with equality. -/
example :
    let μ_out : PMF Bool := PMF.uniformOfFintype Bool
    let ν : Bool → Fin 1 → PMF Bool := fun _ _ => PMF.uniformOfFintype Bool
    let L := liftedBlockPMF μ_out ν
    let msg : Bool × (Fin 1 → Bool) → Bool := fun z => z.2 0
    ∀ hR : ∃ z ∈ (Set.univ : Set (Bool × (Fin 1 → Bool))), z ∈ L.support,
      let q := stepTrueProb L Set.univ hR msg
      (1 - q) * outerEventKL μ_out ν (splitFalse Set.univ msg) +
          q * outerEventKL μ_out ν (splitTrue Set.univ msg) -
          outerEventKL μ_out ν Set.univ = 0 ∧
      (1 - q) * innerEventKL μ_out ν (splitFalse Set.univ msg) +
          q * innerEventKL μ_out ν (splitTrue Set.univ msg) = Real.log 2 ∧
      (1 - q) * innerEventKL μ_out ν (splitFalse Set.univ msg) +
          q * innerEventKL μ_out ν (splitTrue Set.univ msg) =
        innerEventKL μ_out ν Set.univ + binaryNatEntropy q := by
  intro μ_out ν L msg hR q
  have hfilt : L.filter Set.univ hR = L :=
    filter_eq_self_of_support_subset L Set.univ hR (Set.subset_univ _)
  have hq : q = 1 / 2 := by
    rw [show q = ((L.filter Set.univ hR).toOuterMeasure {z | msg z = true}).toReal from rfl,
      hfilt, toOuterMeasure_apply_toReal, Fintype.sum_prod_type, Fintype.sum_bool, sum_fin1_bool,
      sum_fin1_bool]
    simp [msg, L, μ_out, ν, liftedBlock_bool_fin1_toReal]
    norm_num
  have hout (b : Bool) (S : Set (Bool × (Fin 1 → Bool)))
      (hS : S = {z | z.2 0 = b}) : outerEventKL μ_out ν S = 0 := by
    subst hS
    have hb : ∃ z ∈ ({z : Bool × (Fin 1 → Bool) | z.2 0 = b} : Set _), z ∈ L.support :=
      ⟨(false, fun _ => b), rfl, by
        rw [PMF.mem_support_iff]
        intro h0
        have := liftedBlock_bool_fin1_toReal (false, fun _ => b)
        dsimp only [L, μ_out, ν] at h0
        simp [h0] at this⟩
    have hmap : ((L.filter {z | z.2 0 = b} hb).map Prod.fst) = μ_out := by
      ext θ
      rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
        map_apply_eq_toOuterMeasure, toOuterMeasure_apply_toReal, Fintype.sum_prod_type,
        Fintype.sum_bool, sum_fin1_bool, sum_fin1_bool]
      simp only [filter_apply_toReal, toOuterMeasure_apply_toReal, Fintype.sum_prod_type,
        Fintype.sum_bool, sum_fin1_bool, Set.mem_ofPred_eq, L, μ_out, ν,
        liftedBlock_bool_fin1_toReal, PMF.uniformOfFintype_apply]
      cases θ <;> cases b <;> norm_num
    rw [outerEventKL, dite_eq_left hb, hmap, klSum_self]
  have hout_univ : outerEventKL μ_out ν Set.univ = 0 := by
    linarith [eventKL_liftedBlockPMF_eq_outer_add_inner μ_out ν Set.univ,
      eventKL_univ L, innerEventKL_univ μ_out ν]
  have hΔ : (1 - q) * outerEventKL μ_out ν (splitFalse Set.univ msg) +
      q * outerEventKL μ_out ν (splitTrue Set.univ msg) - outerEventKL μ_out ν Set.univ = 0 := by
    rw [hout false _ (by simp [splitFalse, msg]), hout true _ (by simp [splitTrue, msg]),
      hout_univ]
    ring
  have hent : binaryNatEntropy q = Real.log 2 := by rw [hq, binaryNatEntropy_half]
  have hinn : (1 - q) * innerEventKL μ_out ν (splitFalse Set.univ msg) +
      q * innerEventKL μ_out ν (splitTrue Set.univ msg) = Real.log 2 := by
    linarith [expected_innerEventKL_step_eq μ_out ν Set.univ hR msg,
      innerEventKL_univ μ_out ν, hΔ, hent]
  exact ⟨hΔ, hinn, by rw [hinn, innerEventKL_univ, zero_add, hent]⟩

end CslibFrontierTests.Computability.Circuit.Boolean.Formula.MartonKW
