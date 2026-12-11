/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Concrete
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Generic
public import CslibFrontier.Languages.Probabilistic.QueryCount
public import CslibFrontier.Probability.Entropy
import CslibFrontier.Languages.Probabilistic.Oracle.Vector
import CslibFrontier.Probability.PMF.UniformPoint

/-!
# Concrete Secrecy, Key-Sampling Budgets, and Separations for Generic Secret Sharing

Complements `CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Generic` and
`CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Concrete` with finite-resource
key-sampling query/cost/entropy budgets, share cardinalities, `Game.IndistinguishableWithin` privacy
and uniform-view equivalence, and `Game.SuccWithin` uniform-secret guessing bounds vs authorized
reconstruction breaks.

## Main definitions

* `Cslib.Crypto.Protocols.SecretSharing.sampleGenericKeys`: finite-type key sampler for
  `GenericKey A G`, drawing `∑ J ∈ A.authorizedSets, (J.card - 1)` uniform elements of `G`.
* `Cslib.Crypto.Protocols.SecretSharing.genericGuessGame`: concrete uniform-secret guessing game
  for arbitrary `ProbComp` coalition guessers (`Game.SuccWithin`).

## Main results

* `Cslib.Crypto.Protocols.SecretSharing.card_genericShare`, `.card_genericKey`,
  `.eval_sampleGenericKeys`, `.isQueryBounded_sampleGenericKeys`,
  `.isCostBounded_sampleGenericKeys`, `.entropy_eval_sampleGenericKeys`,
  `.entropy_genericUniform_viewDist`: concrete size, query, cost, and Shannon entropy accounting.
* `Cslib.Crypto.Protocols.SecretSharing.genericUniform_viewGame_indistinguishable_uniform`:
  resource-polymorphic `0`-advantage equivalence between `accessSchemeViewGame` (for arbitrary
  `m₀`, `m₁`, `b`) and fresh uniform share vectors under `sampleGenericKeys`.
* `Cslib.Crypto.Protocols.SecretSharing.succWithin_genericGuessGame_unauthorized`,
  `.succProbability_genericGuessGame_authorized_eq_one`: `|G|⁻¹` unauthorized randomized guessing
  cap vs `= 1` authorized reconstruction break in `genericGuessGame`.
-/

public section

namespace Cslib.Crypto.Protocols.SecretSharing

open Cslib Cslib.Probability Cslib.Probability.PMF
open scoped NNReal ENNReal

section KeyAndShareBudgets

/-- Cardinality of party `i`'s generic share type `GenericShare A G i`: `|G| ^ |A^(i)|`. -/
theorem card_genericShare {Party : Type*} [Fintype Party] [DecidableEq Party]
    (A : AccessStructure Party) [DecidablePred A.authorized] (G : Type*) [Fintype G]
    (i : Party) :
    Fintype.card (GenericShare A G i) = Fintype.card G ^ (A.authorizedContaining i).card := by
  rw [Fintype.card_fun, Fintype.card_coe]

/-- Cardinality of the generic key space `GenericKey A G`:
`|G| ^ (∑ J ∈ A.authorizedSets, (J.card - 1))`. -/
theorem card_genericKey {Party : Type*} [Fintype Party] [DecidableEq Party]
    (A : AccessStructure Party) [DecidablePred A.authorized] (G : Type*) [Fintype G] :
    Fintype.card (GenericKey A G) =
      Fintype.card G ^ ∑ J ∈ A.authorizedSets, (J.card - 1) := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fun, Fintype.card_fin, Finset.prod_pow_eq_pow_sum]
  rw [Finset.sum_coe_sort A.authorizedSets fun J => J.card - 1]

private noncomputable def genericKeyTupleEquiv {Party : Type} [Fintype Party]
    (A : AccessStructure Party) [DecidablePred A.authorized] (G : Type) :
    (Fin (∑ J ∈ A.authorizedSets, (J.card - 1)) → G) ≃ GenericKey A G :=
  have hcard : Fintype.card ((J : A.authorizedSets) × Fin (J.val.card - 1)) =
      ∑ J ∈ A.authorizedSets, (J.card - 1) := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [Finset.sum_coe_sort A.authorizedSets fun J => J.card - 1]
  let idxEquiv :=
    (Fintype.equivFin ((J : A.authorizedSets) × Fin (J.val.card - 1))).trans (finCongr hcard)
  (Equiv.piCongrLeft (fun _ => G) idxEquiv.symm).trans (Equiv.piCurry fun _ _ => G)

/-- Probabilistic program sampling uniform key pads for Construction 22.1 over a finite nonempty
group `G`, making one `ProbComp.uniform G` call per pad coordinate. -/
noncomputable def sampleGenericKeys {Party : Type} [Fintype Party]
    (A : AccessStructure Party) [DecidablePred A.authorized]
    (G : Type) [Fintype G] [Nonempty G] : ProbComp (GenericKey A G) :=
  (genericKeyTupleEquiv A G) <$>
    OracleComp.pi (fun _ : Fin (∑ J ∈ A.authorizedSets, (J.card - 1)) => ProbComp.uniform G)

/-- `sampleGenericKeys A G` evaluates to the uniform distribution on `GenericKey A G`. -/
@[simp]
theorem eval_sampleGenericKeys {Party : Type} [Fintype Party] [DecidableEq Party]
    (A : AccessStructure Party) [DecidablePred A.authorized]
    (G : Type) [Fintype G] [Nonempty G] :
    (sampleGenericKeys A G).eval = uniformOfFintype (GenericKey A G) := by
  rw [sampleGenericKeys, ProbComp.eval_map, ProbComp.eval_pi_uniform]
  exact uniformOfFintype_map_equiv (genericKeyTupleEquiv A G)

/-- Under any query-cost weight `cost : ℕ → ℕ` on `unifSpec`, `sampleGenericKeys A G` has total
cost at most `(∑ J ∈ A.authorizedSets, (J.card - 1)) * cost (Fintype.card G - 1)`. -/
theorem isCostBounded_sampleGenericKeys {Party : Type} [Fintype Party]
    (A : AccessStructure Party) [DecidablePred A.authorized]
    (G : Type) [Fintype G] [Nonempty G] (cost : ℕ → ℕ) :
    (sampleGenericKeys A G).IsCostBounded cost
      ((∑ J ∈ A.authorizedSets, (J.card - 1)) * cost (Fintype.card G - 1)) := by
  rw [sampleGenericKeys]
  refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
  refine OracleComp.isCostBounded_pi fun _ => ?_
  rw [ProbComp.uniform, PFunctor.FreeM.map_eq_map, OracleComp.isCostBounded_map_iff]
  exact OracleComp.IsCostBounded.query (spec := unifSpec) (cost := cost) (Fintype.card G - 1)

/-- `sampleGenericKeys A G` makes at most `∑ J ∈ A.authorizedSets, (J.card - 1)` `unifSpec`
queries. -/
theorem isQueryBounded_sampleGenericKeys {Party : Type} [Fintype Party]
    (A : AccessStructure Party) [DecidablePred A.authorized]
    (G : Type) [Fintype G] [Nonempty G] :
    (sampleGenericKeys A G).IsQueryBounded (∑ J ∈ A.authorizedSets, (J.card - 1)) := by
  simpa only [mul_one] using isCostBounded_sampleGenericKeys A G (fun _ => 1)

/-- Shannon entropy (in bits) of the key distribution generated by `sampleGenericKeys A G`. -/
theorem entropy_eval_sampleGenericKeys {Party : Type} [Fintype Party]
    (A : AccessStructure Party) [DecidablePred A.authorized]
    (G : Type) [Fintype G] [Nonempty G] :
    entropy (sampleGenericKeys A G).eval =
      ((∑ J ∈ A.authorizedSets, (J.card - 1) : ℕ) : ℝ) * Real.logb 2 (Fintype.card G) := by
  classical
  rw [eval_sampleGenericKeys, entropy_uniform, card_genericKey, Nat.cast_pow, Real.logb_pow]

/-- Shannon entropy (in bits) of an unauthorized coalition `s`'s view under `sampleGenericKeys`. -/
theorem entropy_genericUniform_viewDist {Party : Type} [Fintype Party] [DecidableEq Party]
    (A : AccessStructure Party) [DecidablePred A.authorized]
    (G : Type) [AddCommGroup G] [Fintype G] (hempty : ¬ A.authorized ∅)
    {s : Finset Party} (hs : ¬ A.authorized s) (secret : G) :
    entropy ((genericUniformAccessScheme A G hempty).viewDist (sampleGenericKeys A G).eval s
        secret) =
      ((∑ i ∈ s, (A.authorizedContaining i).card : ℕ) : ℝ) * Real.logb 2 (Fintype.card G) := by
  have hcard : Fintype.card ((i : s) → GenericShare A G i.val) =
      Fintype.card G ^ ∑ i ∈ s, (A.authorizedContaining i).card := by
    rw [Fintype.card_pi]
    simp_rw [card_genericShare]
    rw [Finset.prod_pow_eq_pow_sum, Finset.sum_coe_sort s fun i => (A.authorizedContaining i).card]
  rw [eval_sampleGenericKeys, genericUniform_viewDist_eq A G hempty hs secret, entropy_uniform,
    hcard, Nat.cast_pow, Real.logb_pow]

end KeyAndShareBudgets

section ConcretePrivacy

/-- Under `sampleGenericKeys`, every unauthorized coalition's view in `accessSchemeViewGame` is
`0`-indistinguishable from a fresh uniform share vector for arbitrary `Within`. -/
theorem genericUniform_viewGame_indistinguishable_uniform {Party G : ℕ → Type} {Resource : Type*}
    [∀ κ, Fintype (Party κ)] [∀ κ, DecidableEq (Party κ)]
    (A : ∀ κ, AccessStructure (Party κ)) [∀ κ, DecidablePred (A κ).authorized]
    [∀ κ, AddCommGroup (G κ)] [∀ κ, Fintype (G κ)] (hempty : ∀ κ, ¬ (A κ).authorized ∅)
    (I : ∀ κ, Finset (Party κ)) (hI : ∀ κ, ¬ (A κ).authorized (I κ))
    (m₀ m₁ : ∀ κ, G κ) (b : Bool)
    (Within : ℕ → Resource →
      (∀ κ, ((i : I κ) → GenericShare (A κ) (G κ) i.val) → Game) → Prop) :
    Game.IndistinguishableWithin
      (accessSchemeViewGame (fun κ => genericUniformAccessScheme (A κ) (G κ) (hempty κ))
        (fun κ => (sampleGenericKeys (A κ) (G κ)).eval) I m₀ m₁ b)
      (fun D κ => (uniformOfFintype ((i : I κ) → GenericShare (A κ) (G κ) i.val)).bind (D κ))
      Within (fun _ _ => 0) := by
  intro κ _ D _
  rw [accessSchemeViewGame, eval_sampleGenericKeys,
    genericUniform_viewDist_eq (A κ) (G κ) (hempty κ) (hI κ), Game.advantage_self]

end ConcretePrivacy

section ReconstructionAndGuessing

/-- Concrete uniform-secret guessing game for Construction 22.1: samples a uniform secret in `G κ`,
generates coalition `I κ`'s view under `P κ`, runs randomized guesser `guess κ`, and succeeds iff
the guess equals `secret`. -/
@[expose] noncomputable def genericGuessGame {Party G : ℕ → Type}
    [∀ κ, Fintype (Party κ)] [∀ κ, DecidableEq (Party κ)]
    (A : ∀ κ, AccessStructure (Party κ)) [∀ κ, DecidablePred (A κ).authorized]
    [∀ κ, AddCommGroup (G κ)] [∀ κ, Fintype (G κ)] [∀ κ, DecidableEq (G κ)]
    (hempty : ∀ κ, ¬ (A κ).authorized ∅)
    (P : ∀ κ, PMF (GenericKey (A κ) (G κ))) (I : ∀ κ, Finset (Party κ))
    (guess : ∀ κ, ((i : I κ) → GenericShare (A κ) (G κ) i.val) → ProbComp (G κ)) (κ : ℕ) : Game :=
  (uniformOfFintype (G κ)).bind fun secret =>
    ((genericAccessScheme (A κ) (G κ) (hempty κ)).viewDist (P κ) (I κ) secret).bind fun v =>
      (guess κ v).eval.map fun g => decide (g = secret)

/-- Every (possibly randomized) coalition guesser on an unauthorized coalition under an allowed key
source succeeds in `genericGuessGame` with probability at most `|G κ|⁻¹`. -/
theorem succWithin_genericGuessGame_unauthorized {Party G : ℕ → Type} {Resource : Type*}
    [∀ κ, Fintype (Party κ)] [∀ κ, DecidableEq (Party κ)]
    (A : ∀ κ, AccessStructure (Party κ)) [∀ κ, DecidablePred (A κ).authorized]
    [∀ κ, AddCommGroup (G κ)] [∀ κ, Fintype (G κ)] [∀ κ, DecidableEq (G κ)]
    (hempty : ∀ κ, ¬ (A κ).authorized ∅)
    (P : ∀ κ, PMF (GenericKey (A κ) (G κ)))
    (hP : ∀ κ, P κ ∈ (genericAccessScheme (A κ) (G κ) (hempty κ)).sources)
    (I : ∀ κ, Finset (Party κ)) (hI : ∀ κ, ¬ (A κ).authorized (I κ))
    (Within : ℕ → Resource →
      (∀ κ, ((i : I κ) → GenericShare (A κ) (G κ) i.val) → ProbComp (G κ)) → Prop) :
    Game.SuccWithin (genericGuessGame A hempty P I) Within
      (fun κ _ => (Fintype.card (G κ) : ℝ≥0)⁻¹) := by
  intro κ _ guess _
  let S := genericAccessScheme (A κ) (G κ) (hempty κ)
  have hind : ∀ secret : G κ, S.viewDist (P κ) (I κ) secret = S.viewDist (P κ) (I κ) 0 :=
    fun secret => S.viewDist_eq_of_not_authorized (hP κ) (hI κ) secret 0
  have htrue : genericGuessGame A hempty P I guess κ true =
      (Fintype.card (G κ) : ℝ≥0∞)⁻¹ := by
    simp only [genericGuessGame]
    change ((uniformOfFintype (G κ)).bind fun secret =>
      (S.viewDist (P κ) (I κ) secret).bind fun v =>
        (guess κ v).eval.bind fun g => PMF.pure (decide (g = secret))) true = _
    simp_rw [hind]
    rw [PMF.bind_comm, PMF.bind_apply]
    have hinner : ∀ v, ((uniformOfFintype (G κ)).bind fun secret =>
        (guess κ v).eval.bind fun g => PMF.pure (decide (g = secret))) true =
        (Fintype.card (G κ) : ℝ≥0∞)⁻¹ := by
      intro v
      rw [PMF.bind_comm, PMF.bind_apply]
      simp_rw [uniformOfFintype_bind_decide_eq_apply_true]
      rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    simp_rw [hinner]
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  simp [Game.succProbability, htrue]

/-- On any authorized coalition `I κ₀`, wrapping `genericReconstruct` in `pure` succeeds in
`genericGuessGame` with probability `1`. -/
theorem succProbability_genericGuessGame_authorized_eq_one {Party G : ℕ → Type}
    [∀ κ, Fintype (Party κ)] [∀ κ, DecidableEq (Party κ)]
    (A : ∀ κ, AccessStructure (Party κ)) [∀ κ, DecidablePred (A κ).authorized]
    [∀ κ, AddCommGroup (G κ)] [∀ κ, Fintype (G κ)] [∀ κ, DecidableEq (G κ)]
    (hempty : ∀ κ, ¬ (A κ).authorized ∅)
    (P : ∀ κ, PMF (GenericKey (A κ) (G κ))) (I : ∀ κ, Finset (Party κ))
    (κ₀ : ℕ) (hauth : (A κ₀).authorized (I κ₀)) :
    Game.succProbability (genericGuessGame A hempty P I
      (fun κ v => pure (genericReconstruct (A κ) (I κ) v)) κ₀) = 1 := by
  have hgame : genericGuessGame A hempty P I
      (fun κ v => pure (genericReconstruct (A κ) (I κ) v)) κ₀ = PMF.pure true := by
    simp only [genericGuessGame, AccessScheme.viewDist,
      AccessStructure.viewDistOf, PMF.bind_map, Function.comp_def, ProbComp.eval_pure]
    have hrec : ∀ secret : G κ₀,
        (P κ₀).bind (fun k => PMF.map (fun g => decide (g = secret))
          (PMF.pure (genericReconstruct (A κ₀) (I κ₀)
            (fun i => (genericAccessScheme (A κ₀) (G κ₀) (hempty κ₀)).share k secret i.val)))) =
          PMF.pure true := fun secret => by
      simp [genericAccessScheme, genericReconstruct_genericShare (A κ₀) (hempty κ₀) _ secret hauth]
    simp_rw [hrec, PMF.bind_const]
  rw [hgame]
  simp [Game.succProbability]

end ReconstructionAndGuessing

end Cslib.Crypto.Protocols.SecretSharing
