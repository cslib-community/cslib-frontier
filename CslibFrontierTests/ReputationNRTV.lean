/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.GameTheory.Reputation.PeerPrediction
import CslibFrontier.GameTheory.Reputation.Sybilproof
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Non-vacuous boundary tests for NRTV Chapter 27 (Reputation Systems)

Exercises the definitions, characterizations, and subtle model boundaries across:
* `CslibFrontier.GameTheory.Reputation.PeerPrediction` (§27.4, Proposition 1, Exercise 27.6), and
* `CslibFrontier.GameTheory.Reputation.Sybilproof` (§27.5, Theorems 27.5 & 27.7–27.9, Figure 27.2).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.ReputationNRTV

open Finset
open Cslib.GameTheory Cslib.GameTheory.Reputation

/-! ## 1. Peer prediction (NRTV §27.4.1–27.4.2, MRZ 2005) -/

/-- Exact binary Bayesian peer-prediction model from [FriedmanResnickSami2007, §27.4.1, pp. 685–686]
(`0 = H / h`, `1 = L / l`): uniform prior `1 / 2`, `f(h | H) = 17 / 20`, `f(h | L) = 9 / 20`. -/
noncomputable def nrtvPeerModel : PeerPredictionModel (Fin 2) (Fin 2) where
  prior _ := 1 / 2
  isMixedStrategy_prior := isMixedStrategy_iff.mpr ⟨fun _ => by norm_num, by simp⟩
  prior_pos _ := by norm_num
  likelihood
    | 0, 0 => 17 / 20
    | 0, 1 => 3 / 20
    | 1, 0 => 9 / 20
    | 1, 1 => 11 / 20
  isMixedStrategy_likelihood θ := isMixedStrategy_iff.mpr
    ⟨fun s => by fin_cases θ <;> fin_cases s <;> norm_num,
     by fin_cases θ <;> simp [Fin.sum_univ_two] <;> norm_num⟩
  likelihood_pos θ s := by fin_cases θ <;> fin_cases s <;> norm_num

/-- Checks the exact rational posteriors of [FriedmanResnickSami2007, §27.4.1, p. 686]:
`Pr(h) = 13/20`, `Pr(l) = 7/20`, `Pr(S^j = h | S^i = l) = 15/28` (`≈ 0.54`),
`Pr(S^j = h | S^i = h) = 37/52` (`≈ 0.71`), `Pr(S^j = l | S^i = l) = 13/28`, and
`Pr(S^j = l | S^i = h) = 15/52`. -/
theorem test_nrtvPeerModel_posteriors :
    nrtvPeerModel.signalProb 0 = 13 / 20 ∧
    nrtvPeerModel.signalProb 1 = 7 / 20 ∧
    nrtvPeerModel.peerPosterior 1 0 = 15 / 28 ∧
    nrtvPeerModel.peerPosterior 0 0 = 37 / 52 ∧
    nrtvPeerModel.peerPosterior 1 1 = 13 / 28 ∧
    nrtvPeerModel.peerPosterior 0 1 = 15 / 52 := by
  have heval : ∀ s s' : Fin 2, nrtvPeerModel.peerPosterior s s' =
      ∑ θ : Fin 2, (nrtvPeerModel.prior θ * nrtvPeerModel.likelihood θ s /
        (∑ θ' : Fin 2, nrtvPeerModel.prior θ' * nrtvPeerModel.likelihood θ' s)) *
          nrtvPeerModel.likelihood θ s' := fun _ _ => rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [PeerPredictionModel.signalProb, nrtvPeerModel, Fin.sum_univ_two]; norm_num
  · simp [PeerPredictionModel.signalProb, nrtvPeerModel, Fin.sum_univ_two]; norm_num
  · rw [heval]; simp [nrtvPeerModel, Fin.sum_univ_two]; norm_num
  · rw [heval]; simp [nrtvPeerModel, Fin.sum_univ_two]; norm_num
  · rw [heval]; simp [nrtvPeerModel, Fin.sum_univ_two]; norm_num
  · rw [heval]; simp [nrtvPeerModel, Fin.sum_univ_two]; norm_num

theorem test_nrtvPeerModel_stochasticallyRelevant : nrtvPeerModel.StochasticallyRelevant := by
  rw [PeerPredictionModel.stochasticallyRelevant_iff]
  intro s₁ s₂ hne
  use 0
  have hpost := test_nrtvPeerModel_posteriors
  fin_cases s₁ <;> fin_cases s₂
  · exact absurd rfl hne
  · change nrtvPeerModel.peerPosterior 0 0 ≠ nrtvPeerModel.peerPosterior 1 0
    linarith [hpost.2.2.1, hpost.2.2.2.1]
  · change nrtvPeerModel.peerPosterior 1 0 ≠ nrtvPeerModel.peerPosterior 0 0
    linarith [hpost.2.2.1, hpost.2.2.2.1]
  · exact absurd rfl hne

/-- Proposition 1 instantiated on `nrtvPeerModel` with 3 raters and cyclic reference `r i = i + 1`.
-/
theorem test_nrtvPeerModel_strictBNE :
    nrtvPeerModel.IsStrictBayesNashReporting
      (nrtvPeerModel.logPeerTransfer (fun i : Fin 3 => i + 1) 1 0)
      (PeerPredictionModel.truthfulStrategy (Fin 3)) :=
  nrtvPeerModel.truthful_isStrictBayesNash_logPeerTransfer
    (fun i => by fin_cases i <;> decide)
    test_nrtvPeerModel_stochasticallyRelevant zero_lt_one 0

/-- Effort elicitation + ex-post individual rationality instantiated on `nrtvPeerModel`
(`c = 1 / 10`). -/
theorem test_nrtvPeerModel_effort_scaling :
    ∃ α β : ℝ, 0 < α ∧
      (∀ s₀ : Fin 2,
        α * nrtvPeerModel.uninformedExpectedLogScore s₀ + β <
          α * nrtvPeerModel.informedExpectedLogScore + β - 1 / 10) ∧
      (∀ (r : Fin 3 → Fin 3) (x : Fin 3 → Fin 2) (i : Fin 3),
        0 ≤ nrtvPeerModel.logPeerTransfer r α β x i) := by
  obtain ⟨α, β, hα, heff, hexpost⟩ :=
    nrtvPeerModel.exists_scale_effort_incentive test_nrtvPeerModel_stochasticallyRelevant
      (c := 1 / 10) (by norm_num)
  exact ⟨α, β, hα, heff, fun r x i => hexpost r x i⟩

/-- Budget-balanced peer prediction on `Fin 3` (`r i = i + 1`, `b = Equiv.addRight 1`):
ex-post transfers sum to `0` and truthful reporting remains a strict Bayes–Nash equilibrium. -/
theorem test_nrtvPeerModel_budget_balanced_fin3 :
    let r : Fin 3 → Fin 3 := fun i => i + 1
    let b : Fin 3 ≃ Fin 3 := Equiv.addRight 1
    (∀ x : Fin 3 → Fin 2,
      ∑ i : Fin 3, nrtvPeerModel.balancedLogPeerTransfer r b 1 x i = 0) ∧
    nrtvPeerModel.IsStrictBayesNashReporting
      (nrtvPeerModel.balancedLogPeerTransfer r b 1)
      (PeerPredictionModel.truthfulStrategy (Fin 3)) := by
  intro r b
  refine ⟨fun x => nrtvPeerModel.sum_balancedLogPeerTransfer_eq_zero r b 1 x, ?_⟩
  exact nrtvPeerModel.truthful_isStrictBayesNash_balancedLogPeerTransfer
    (fun i => by fin_cases i <;> decide)
    (fun i => by fin_cases i <;> decide)
    (fun i => by fin_cases i <;> decide)
    test_nrtvPeerModel_stochasticallyRelevant zero_lt_one

/-- Boundary witness (`|I| ≥ 3` necessity for MRZ Equation `(4)`): on `Fin 2`, no reference map `r`
and balancing bijection `b` can simultaneously satisfy `r i ≠ i`, `b i ≠ i`, and `r (b i) ≠ i`. -/
theorem test_no_balanced_pairing_fin2 :
    ¬ ∃ (r : Fin 2 → Fin 2) (b : Fin 2 ≃ Fin 2),
      (∀ i, r i ≠ i) ∧ (∀ i, b i ≠ i) ∧ (∀ i, r (b i) ≠ i) := by
  rintro ⟨r, b, hr, hb, hrb⟩
  have hb0 : b 0 ≠ 0 := hb 0
  have hb0_eq : b 0 = 1 := by
    have hx : b 0 = 0 ∨ b 0 = 1 := by generalize b 0 = z; fin_cases z <;> simp
    exact hx.resolve_left hb0
  have hr1 : r 1 ≠ 1 := hr 1
  have hrb0 : r (b 0) ≠ 0 := hrb 0
  rw [hb0_eq] at hrb0
  have hy : r 1 = 0 ∨ r 1 = 1 := by generalize r 1 = z; fin_cases z <;> simp
  exact hy.elim hrb0 hr1

/-- Footnote 2 & Exercise 27.6 witnesses on `nrtvPeerModel`: both constant profiles (`0` and `1`)
are strict Bayes–Nash equilibria, and observing peer report `0` (`h`) when one's private signal is
`1` (`l`) makes misreporting `0` strictly profitable. -/
theorem test_nrtvPeerModel_uninformative_and_ex27_6 :
    nrtvPeerModel.IsStrictBayesNashReporting
      (nrtvPeerModel.logPeerTransfer (fun i : Fin 2 => i + 1) 1 0)
      (fun _ _ => 0) ∧
    nrtvPeerModel.IsStrictBayesNashReporting
      (nrtvPeerModel.logPeerTransfer (fun i : Fin 2 => i + 1) 1 0)
      (fun _ _ => 1) ∧
    nrtvPeerModel.logPeerTransfer (fun i : Fin 2 => i + 1) 1 0
        (Function.update (fun _ : Fin 2 => (0 : Fin 2)) 0 1) 0 <
      nrtvPeerModel.logPeerTransfer (fun i : Fin 2 => i + 1) 1 0
        (Function.update (fun _ : Fin 2 => (0 : Fin 2)) 0 0) 0 := by
  have hpost := test_nrtvPeerModel_posteriors
  refine ⟨?_, ?_, ?_⟩
  · refine nrtvPeerModel.constStrategy_isStrictBayesNash_logPeerTransfer
      (r := fun i : Fin 2 => i + 1) (fun i => by fin_cases i <;> decide)
      (fun s hs => ?_) zero_lt_one 0
    fin_cases s
    · exact absurd rfl hs
    · change nrtvPeerModel.peerPosterior 1 0 < nrtvPeerModel.peerPosterior 0 0
      linarith [hpost.2.2.1, hpost.2.2.2.1]
  · refine nrtvPeerModel.constStrategy_isStrictBayesNash_logPeerTransfer
      (r := fun i : Fin 2 => i + 1) (fun i => by fin_cases i <;> decide)
      (fun s hs => ?_) zero_lt_one 0
    fin_cases s
    · change nrtvPeerModel.peerPosterior 0 1 < nrtvPeerModel.peerPosterior 1 1
      linarith [hpost.2.2.2.2.1, hpost.2.2.2.2.2]
    · exact absurd rfl hs
  · refine nrtvPeerModel.observedPeer_misreport_strict_gain
      (r := fun i : Fin 2 => i + 1) (i := 0) (by decide) zero_lt_one 0
      (fun _ : Fin 2 => (0 : Fin 2)) (s_true := 1) (s_lie := 0) ?_
    linarith [hpost.2.2.1, hpost.2.2.2.1]

/-! ## 2. Transitive trust graphs, Max-Flow, and Pathrank (NRTV §27.5) -/

/-- Weighted in-degree global reputation `F_in(G, v) = ∑_u G.weight u v`: canonical nontrivial
isomorphism-invariant global reputation function. -/
def inDegreeRep : GlobalRepFn :=
  fun G v => ∑ u, G.weight u v

theorem test_inDegreeRep_symmetric_and_nontrivial :
    inDegreeRep.IsSymmetric ∧ inDegreeRep.IsNontrivial := by
  constructor
  · intro V V' _ _ _ _ G e x
    simp only [inDegreeRep, TrustGraph.relabel_weight, Equiv.symm_apply_apply]
    exact Fintype.sum_equiv e.symm _ (fun u => G.weight u x) fun _ => rfl
  · refine ⟨Fin 3, inferInstance, inferInstance, maxFlowCounterexampleGraph, 0, 1, ?_⟩
    simp [inDegreeRep, Fin.sum_univ_three, maxFlowCounterexampleGraph]

/-- Instantiates Theorems 27.7, 27.5, and §27.5.1 on `inDegreeRep`, and additionally exhibits a
concrete 2-Sybil internal-edge attack breaking value-sybilproofness of `inDegreeRep`. -/
theorem test_inDegreeRep_impossibilities :
    (∀ K, 1 ≤ K → ¬ inDegreeRep.IsKRankSybilproof K) ∧
    ¬ inDegreeRep.IsRankSybilproof ∧
    ¬ inDegreeRep.IsRankStrategyproof ∧
    ¬ inDegreeRep.IsValueSybilproof := by
  have ⟨hSym, hNon⟩ := test_inDegreeRep_symmetric_and_nontrivial
  refine ⟨fun K hK => GlobalRepFn.not_isKRankSybilproof_of_isSymmetric hK hSym hNon,
    GlobalRepFn.not_isRankSybilproof_of_isSymmetric hSym hNon,
    GlobalRepFn.not_isRankStrategyproof_of_isSymmetric hSym hNon, ?_⟩
  intro hVSP
  let G₀ : TrustGraph (Fin 2) := TrustGraph.empty (Fin 2)
  let G' : TrustGraph (Fin 3) :=
    { weight := fun i j => if i = 1 ∧ j = 2 then 5 else 0
      weight_nonneg := fun i j => by split_ifs <;> norm_num
      weight_diag := fun i => by fin_cases i <;> simp }
  let S : SybilStrategy G₀ 1 :=
    { Vertex := Fin 3
      instFintype := inferInstance
      instDecidableEq := inferInstance
      graph := G'
      collapse := fun
        | 0 => 0
        | 1 => 1
        | 2 => 1
      exists_collapse_eq := ⟨2, rfl⟩
      honestEmbed := fun _ => 0
      collapse_honestEmbed := fun ⟨w, hw⟩ => by
        fin_cases w
        · rfl
        · exact absurd rfl hw
      honestEmbed_collapse := fun x hx => by
        fin_cases x
        · rfl
        · exact absurd rfl hx
        · exact absurd rfl hx
      contract_eq := by
        ext i j
        by_cases hij : i = j
        · subst hij; rw [TrustGraph.weight_diag, G₀.weight_diag]
        · rw [TrustGraph.contract_weight_of_ne _ _ hij]
          fin_cases i <;> fin_cases j <;>
            simp [sum_filter, Fin.sum_univ_three, G', G₀, TrustGraph.empty] at hij ⊢ }
  have hmem : (2 : S.Vertex) ∈ S.sybils := S.mem_sybils.mpr rfl
  have hle := hVSP G₀ 1 S (2 : Fin 3) hmem
  change inDegreeRep G' 2 ≤ inDegreeRep G₀ 1 at hle
  simp [inDegreeRep, G', G₀, TrustGraph.empty] at hle
  linarith

end CslibFrontierTests.ReputationNRTV
