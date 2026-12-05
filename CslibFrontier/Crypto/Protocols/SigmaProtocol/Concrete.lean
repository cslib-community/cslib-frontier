/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Computational
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Interactive
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.ProofOfKnowledge

/-!
# Concrete security and composition for interactive Sigma protocols

This module packages interactive Sigma protocol security into `Game.IndistinguishableWithin` and
`Game.SuccWithin` bounds over arbitrary concrete resource predicates `(Resource, Within)`:

* **Concrete special HVZK in Attack Game 20.4** (`chvzkRealGame` vs `chvzkSimGame`):
  `indistinguishableWithin_chvzkGame_of_closeTo`, with exact additive composition under
  `andProof` (`indistinguishableWithin_chvzkGame_andProof`), exact additive composition under
  `orProofWith` (`indistinguishableWithin_chvzkGame_orProofWith`), and linear error scaling `k * δ`
  under `k`-fold `parallelRepetition` (`indistinguishableWithin_chvzkGame_parallelRepetition`).
* **Concrete `k`-fold parallel soundness amplification**:
  `parallelRepetition_rbrSound` and `parallelRepetition_sound` show that `k`-fold parallel
  repetition reduces plain-model interactive soundness error exponentially to `(1 / |C|) ^ k`
  (`andProof_sound` and `orProofWith_sound` give the corresponding `1 / |C|` bounds for `AND` and
  `OR` composition). `succWithin_verifierAcceptGame_parallelRepetition` packages plain-model
  verifier acceptance into `Game.SuccWithin`, and `succWithin_acceptanceGame_parallelRepetition`
  establishes the exact `(1 / |C|) ^ k` `Game.SuccWithin` bound for `MaliciousProver` on false
  statements in `acceptanceGame`.
* **Conditional concrete PoK extraction helper**: `succWithin_acceptanceGame_of_reduction_le`
  transfers a `Game.SuccWithin` bound on the rewinding `knowledgeExtractor` (in `extractionGame`) to
  a `1 / |C| + 2 * δ + √ε_ext` `Game.SuccWithin` bound on `acceptanceGame`. Because it assumes a
  bound on the constructed reduction `knowledgeExtractor`, it is an intermediate algebraic helper
  step rather than a standalone security theorem; meaningful computational bounds on `ε_ext` require
  `Within` to account for adversary description/runtime budgets rather than transitions alone.
* **Non-vacuity boundary refutations**: `not_succWithin_acceptanceGame_of_card_one` and
  `not_succWithin_acceptanceGame_parallelRepetition_zero` exhibit explicit trivial provers achieving
  acceptance probability `1` when the challenge space has size `1` or the repetition count is `0`.

## Main definitions

* `Cslib.Crypto.Protocols.SigmaProtocol.verifierAcceptGame`: the `Game` recording whether an
  interactive verifier accepts a prover strategy in the plain model.
* `Cslib.Crypto.Protocols.SigmaProtocol.constantProver`: a stateless `MaliciousProver` returning a
  fixed commitment and response word, used in non-vacuity boundary refutations.

## Main results

* `Cslib.Crypto.Protocols.SigmaProtocol.indistinguishableWithin_chvzkGame_of_closeTo`,
  `Cslib.Crypto.Protocols.SigmaProtocol.indistinguishableWithin_chvzkGame_andProof`,
  `Cslib.Crypto.Protocols.SigmaProtocol.indistinguishableWithin_chvzkGame_orProofWith`,
  `Cslib.Crypto.Protocols.SigmaProtocol.indistinguishableWithin_chvzkGame_parallelRepetition`
* `Cslib.Crypto.Protocols.SigmaProtocol.parallelRepetition_rbrSound`,
  `Cslib.Crypto.Protocols.SigmaProtocol.parallelRepetition_sound`,
  `Cslib.Crypto.Protocols.SigmaProtocol.andProof_sound`,
  `Cslib.Crypto.Protocols.SigmaProtocol.orProofWith_sound`
* `Cslib.Crypto.Protocols.SigmaProtocol.succWithin_verifierAcceptGame_of_sound`,
  `Cslib.Crypto.Protocols.SigmaProtocol.succWithin_verifierAcceptGame_parallelRepetition`,
  `Cslib.Crypto.Protocols.SigmaProtocol.succWithin_acceptanceGame_parallelRepetition`
* `Cslib.Crypto.Protocols.SigmaProtocol.succWithin_acceptanceGame_of_reduction_le`
* `Cslib.Crypto.Protocols.SigmaProtocol.not_succWithin_acceptanceGame_of_card_one`,
  `Cslib.Crypto.Protocols.SigmaProtocol.not_succWithin_acceptanceGame_parallelRepetition_zero`
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.SigmaProtocol

open Probability Interactive Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Concrete Attack Game 20.4 SHVZK and composition -/

section ConcreteSHVZK

/-- Concrete Attack Game 20.4 indistinguishability (`Game.IndistinguishableWithin`) between a
realized Sigma protocol family `P'` and a typed simulator `sim` realizing an ideal `SpecialHVZK`
simulator `simulate` over arbitrary resource predicate `Within`. -/
theorem indistinguishableWithin_chvzkGame_of_closeTo
    {I : Type} {X Y T C Z : I → Type} {σ : Type} {Resource : Type*}
    {P P' : ∀ i, SigmaProtocol (X i) (Y i) (T i) (C i) (Z i)}
    [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)]
    {R : ∀ i, X i → Y i → Prop} {setup : ℕ → PMF I}
    {simulate : ∀ i, Y i → C i → PMF (T i × Z i)} {sim : Simulator I Y T C Z}
    {δ : I → ℝ≥0∞}
    {Within : ℕ → Resource → CHVZKAdversary I X Y T C Z σ → Prop}
    {εP εS : ℕ → Resource → ℝ≥0}
    (hS : ∀ i, (P i).SpecialHVZK (R i) (simulate i))
    (hreal : SimulatorRealizedBy simulate sim δ)
    (htrans : ∀ n r, ∀ i ∈ (setup n).support, ∀ x y, R i x y → ∀ c,
      CloseTo ((P i).transcript x y c) ((P' i).transcript x y c) (εP n r))
    (hδ : ∀ n r, ∀ i ∈ (setup n).support, δ i ≤ εS n r) :
    Game.IndistinguishableWithin (chvzkRealGame P' R setup) (chvzkSimGame R setup sim)
      Within (fun n r => εP n r + εS n r) :=
  fun n r A _ =>
    hreal.advantage_chvzkGame_le_of_closeTo_transcript hS (htrans n r) (hδ n r) A

/-- Concrete Attack Game 20.4 indistinguishability for `AND`-composed Sigma protocols
`P₀'.andProof P₁'` against `andSimulator sim₀ sim₁`, adding honest-transcript and simulator
realization errors across both components. -/
theorem indistinguishableWithin_chvzkGame_andProof
    {I : Type} {X₀ Y₀ T₀ Z₀ X₁ Y₁ T₁ Z₁ C : I → Type} {σ : Type} {Resource : Type*}
    {P₀ P₀' : ∀ i, SigmaProtocol (X₀ i) (Y₀ i) (T₀ i) (C i) (Z₀ i)}
    {P₁ P₁' : ∀ i, SigmaProtocol (X₁ i) (Y₁ i) (T₁ i) (C i) (Z₁ i)}
    [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)]
    {R₀ : ∀ i, X₀ i → Y₀ i → Prop} {R₁ : ∀ i, X₁ i → Y₁ i → Prop}
    {setup : ℕ → PMF I}
    {simulate₀ : ∀ i, Y₀ i → C i → PMF (T₀ i × Z₀ i)}
    {simulate₁ : ∀ i, Y₁ i → C i → PMF (T₁ i × Z₁ i)}
    {sim₀ : Simulator I Y₀ T₀ C Z₀} {sim₁ : Simulator I Y₁ T₁ C Z₁}
    {δ₀ δ₁ : I → ℝ≥0∞}
    {Within : ℕ → Resource →
      CHVZKAdversary I (fun i => X₀ i × X₁ i) (fun i => Y₀ i × Y₁ i)
        (fun i => T₀ i × T₁ i) C (fun i => Z₀ i × Z₁ i) σ → Prop}
    {εP₀ εP₁ εS₀ εS₁ : ℕ → Resource → ℝ≥0}
    (hS₀ : ∀ i, (P₀ i).SpecialHVZK (R₀ i) (simulate₀ i))
    (hS₁ : ∀ i, (P₁ i).SpecialHVZK (R₁ i) (simulate₁ i))
    (hreal₀ : SimulatorRealizedBy simulate₀ sim₀ δ₀)
    (hreal₁ : SimulatorRealizedBy simulate₁ sim₁ δ₁)
    (htrans₀ : ∀ n r, ∀ i ∈ (setup n).support, ∀ x₀ y₀, R₀ i x₀ y₀ → ∀ c,
      CloseTo ((P₀ i).transcript x₀ y₀ c) ((P₀' i).transcript x₀ y₀ c) (εP₀ n r))
    (htrans₁ : ∀ n r, ∀ i ∈ (setup n).support, ∀ x₁ y₁, R₁ i x₁ y₁ → ∀ c,
      CloseTo ((P₁ i).transcript x₁ y₁ c) ((P₁' i).transcript x₁ y₁ c) (εP₁ n r))
    (hδ₀ : ∀ n r, ∀ i ∈ (setup n).support, δ₀ i ≤ εS₀ n r)
    (hδ₁ : ∀ n r, ∀ i ∈ (setup n).support, δ₁ i ≤ εS₁ n r) :
    Game.IndistinguishableWithin
      (chvzkRealGame (fun i => (P₀' i).andProof (P₁' i))
        (fun i x y => R₀ i x.1 y.1 ∧ R₁ i x.2 y.2) setup)
      (chvzkSimGame (fun i x y => R₀ i x.1 y.1 ∧ R₁ i x.2 y.2) setup
        (andSimulator sim₀ sim₁))
      Within (fun n r => (εP₀ n r + εP₁ n r) + (εS₀ n r + εS₁ n r)) := by
  refine indistinguishableWithin_chvzkGame_of_closeTo
    (fun i => andProof_specialHVZK (hS₀ i) (hS₁ i))
    (simulatorRealizedBy_andSimulator hreal₀ hreal₁) ?_ ?_
  · intro n r i hi x y hxy c
    simpa only [ENNReal.coe_add] using
      closeTo_andProof_transcript (htrans₀ n r i hi x.1 y.1 hxy.1 c)
        (htrans₁ n r i hi x.2 y.2 hxy.2 c)
  · intro n r i hi
    simpa only [ENNReal.coe_add] using add_le_add (hδ₀ n r i hi) (hδ₁ n r i hi)

/-- Concrete Attack Game 20.4 indistinguishability for `OR`-composed Sigma protocols
`orProofWith (ProbComp.eval ∘ sampleC) P₀' P₁' simP₀ simP₁` against `orSimulator sampleC sim₀ sim₁`,
combining challenge-sampler error, simulated-branch error, witness-branch transcript error, and
simulator realization error. -/
theorem indistinguishableWithin_chvzkGame_orProofWith
    {I : Type} {X₀ Y₀ T₀ Z₀ X₁ Y₁ T₁ Z₁ C : I → Type} {σ : Type} {Resource : Type*}
    [∀ i, AddCommGroup (C i)] [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)]
    {sampleC : ∀ i, ProbComp (C i)}
    {P₀ P₀' : ∀ i, SigmaProtocol (X₀ i) (Y₀ i) (T₀ i) (C i) (Z₀ i)}
    {P₁ P₁' : ∀ i, SigmaProtocol (X₁ i) (Y₁ i) (T₁ i) (C i) (Z₁ i)}
    {R₀ : ∀ i, X₀ i → Y₀ i → Prop} {R₁ : ∀ i, X₁ i → Y₁ i → Prop}
    {setup : ℕ → PMF I}
    {simulate₀ : ∀ i, Y₀ i → C i → PMF (T₀ i × Z₀ i)}
    {simulate₁ : ∀ i, Y₁ i → C i → PMF (T₁ i × Z₁ i)}
    {simP₀ : ∀ i, Y₀ i → C i → PMF (T₀ i × Z₀ i)}
    {simP₁ : ∀ i, Y₁ i → C i → PMF (T₁ i × Z₁ i)}
    {sim₀ : Simulator I Y₀ T₀ C Z₀} {sim₁ : Simulator I Y₁ T₁ C Z₁}
    {δC δ₀ δ₁ : I → ℝ≥0∞}
    {Within : ℕ → Resource →
      CHVZKAdversary I (fun i => X₀ i ⊕ X₁ i) (fun i => Y₀ i × Y₁ i)
        (fun i => T₀ i × T₁ i) C (fun i => C i × Z₀ i × Z₁ i) σ → Prop}
    {εC εSim εP εS₀ εS₁ : ℕ → Resource → ℝ≥0}
    (hS₀ : ∀ i, (P₀ i).SpecialHVZK (R₀ i) (simulate₀ i))
    (hS₁ : ∀ i, (P₁ i).SpecialHVZK (R₁ i) (simulate₁ i))
    (hsample : ∀ i, CloseTo (PMF.uniformOfFintype (C i)) (ProbComp.eval (sampleC i)) (δC i))
    (hreal₀ : SimulatorRealizedBy simulate₀ sim₀ δ₀)
    (hreal₁ : SimulatorRealizedBy simulate₁ sim₁ δ₁)
    (hs₀ : ∀ n r, ∀ i ∈ (setup n).support, ∀ y₀ c₀,
      CloseTo (simulate₀ i y₀ c₀) (simP₀ i y₀ c₀) (εSim n r))
    (hs₁ : ∀ n r, ∀ i ∈ (setup n).support, ∀ y₁ c₁,
      CloseTo (simulate₁ i y₁ c₁) (simP₁ i y₁ c₁) (εSim n r))
    (hp₀ : ∀ n r, ∀ i ∈ (setup n).support, ∀ x₀ y₀, R₀ i x₀ y₀ → ∀ c₀,
      CloseTo ((P₀ i).transcript x₀ y₀ c₀) ((P₀' i).transcript x₀ y₀ c₀) (εP n r))
    (hp₁ : ∀ n r, ∀ i ∈ (setup n).support, ∀ x₁ y₁, R₁ i x₁ y₁ → ∀ c₁,
      CloseTo ((P₁ i).transcript x₁ y₁ c₁) ((P₁' i).transcript x₁ y₁ c₁) (εP n r))
    (hδC : ∀ n r, ∀ i ∈ (setup n).support, δC i ≤ εC n r)
    (hδ₀ : ∀ n r, ∀ i ∈ (setup n).support, δ₀ i ≤ εS₀ n r)
    (hδ₁ : ∀ n r, ∀ i ∈ (setup n).support, δ₁ i ≤ εS₁ n r) :
    Game.IndistinguishableWithin
      (chvzkRealGame
        (fun i => orProofWith (ProbComp.eval (sampleC i)) (P₀' i) (P₁' i) (simP₀ i) (simP₁ i))
        (fun i => orRelation (R₀ i) (R₁ i)) setup)
      (chvzkSimGame (fun i => orRelation (R₀ i) (R₁ i)) setup
        (orSimulator sampleC sim₀ sim₁))
      Within (fun n r => (εC n r + (εSim n r + εP n r)) + (εC n r + (εS₀ n r + εS₁ n r))) := by
  refine indistinguishableWithin_chvzkGame_of_closeTo
    (fun i => orProof_specialHVZK (hS₀ i) (hS₁ i))
    (simulatorRealizedBy_orSimulator hsample hreal₀ hreal₁) ?_ ?_
  · intro n r i hi x y hxy c
    simpa only [ENNReal.coe_add] using
      closeTo_orProofWith_transcript hxy c ((hsample i).mono (hδC n r i hi))
        (fun c₀ => hs₀ n r i hi y.1 c₀) (fun c₁ => hs₁ n r i hi y.2 c₁)
        (fun x₀ hx₀ c₀ => hp₀ n r i hi x₀ y.1 hx₀ c₀)
        (fun x₁ hx₁ c₁ => hp₁ n r i hi x₁ y.2 hx₁ c₁)
  · intro n r i hi
    simpa only [ENNReal.coe_add] using
      add_le_add (hδC n r i hi) (add_le_add (hδ₀ n r i hi) (hδ₁ n r i hi))

/-- Concrete Attack Game 20.4 indistinguishability for `k`-fold `parallelRepetition` against
`parallelSimulator sim k`, scaling per-session transcript and realization errors linearly by `K n`
whenever `k i ≤ K n` on `(setup n).support`. -/
theorem indistinguishableWithin_chvzkGame_parallelRepetition
    {I : Type} {X Y T C Z : I → Type} {σ : Type} {Resource : Type*}
    {P P' : ∀ i, SigmaProtocol (X i) (Y i) (T i) (C i) (Z i)}
    [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)]
    {R : ∀ i, X i → Y i → Prop} {setup : ℕ → PMF I}
    (k : I → ℕ) (K : ℕ → ℕ)
    {simulate : ∀ i, Y i → C i → PMF (T i × Z i)} {sim : Simulator I Y T C Z}
    {δ : I → ℝ≥0∞}
    {Within : ℕ → Resource →
      CHVZKAdversary I X Y (fun i => Fin (k i) → T i) (fun i => Fin (k i) → C i)
        (fun i => Fin (k i) → Z i) σ → Prop}
    {εP εS : ℕ → Resource → ℝ≥0}
    (hS : ∀ i, (P i).SpecialHVZK (R i) (simulate i))
    (hreal : SimulatorRealizedBy simulate sim δ)
    (hk : ∀ n, ∀ i ∈ (setup n).support, k i ≤ K n)
    (htrans : ∀ n r, ∀ i ∈ (setup n).support, ∀ x y, R i x y → ∀ c,
      CloseTo ((P i).transcript x y c) ((P' i).transcript x y c) (εP n r))
    (hδ : ∀ n r, ∀ i ∈ (setup n).support, δ i ≤ εS n r) :
    Game.IndistinguishableWithin
      (chvzkRealGame (fun i => (P' i).parallelRepetition (k i)) R setup)
      (chvzkSimGame R setup (parallelSimulator sim k))
      Within (fun n r => (K n : ℝ≥0) * εP n r + (K n : ℝ≥0) * εS n r) := by
  refine indistinguishableWithin_chvzkGame_of_closeTo
    (fun i => parallelRepetition_specialHVZK (hS i))
    (simulatorRealizedBy_parallelSimulator k hreal) ?_ ?_
  · intro n r i hi x y hxy c
    refine (closeTo_parallelRepetition_transcript fun j =>
      htrans n r i hi x y hxy (c j)).mono ?_
    simpa only [ENNReal.coe_mul, ENNReal.coe_natCast] using
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hk n i hi)) zero_le
  · intro n r i hi
    simpa only [ENNReal.coe_mul, ENNReal.coe_natCast] using
      mul_le_mul' (Nat.cast_le.mpr (hk n i hi)) (hδ n r i hi)

end ConcreteSHVZK

/-! ### Interactive soundness of parallel repetition, AND, and OR composition -/

section InteractiveSoundness

private theorem card_fin_fun_inv_eq {C : Type} [Fintype C] (k : ℕ) :
    1 / (Fintype.card (Fin k → C) : ℝ≥0∞) = (1 / (Fintype.card C : ℝ≥0∞)) ^ k := by
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, one_div, one_div, ENNReal.inv_pow]

/-- Plain-model round-by-round soundness of `k`-fold `parallelRepetition`: challenge error
amplifies exponentially to `(1 / |C|) ^ k`. -/
theorem parallelRepetition_rbrSound {X Y T C Z W : Type} [Inhabited W]
    [Fintype C] [Nonempty C]
    {P : SigmaProtocol X Y T C Z} {R : W → Y → Prop}
    {extract : Y → T → C → Z → C → Z → W}
    (h : P.SpecialSoundness R extract) (k : ℕ) (langOut : Set Unit := Set.univ) :
    (P.parallelRepetition k).toInteractiveVerifier.RbrSound (language (Function.swap R)) langOut
      ((1 / (Fintype.card C : ℝ≥0∞)) ^ k, ()) := by
  classical
  simpa only [card_fin_fun_inv_eq] using
    (parallelRepetition_specialSoundness (W := W) (k := k) h).rbrSound langOut

/-- Plain-model interactive soundness of `k`-fold `parallelRepetition` against arbitrary unbounded
provers: soundness error amplifies exponentially from `1 / |C|` to `(1 / |C|) ^ k`. -/
theorem parallelRepetition_sound {X Y T C Z W : Type} [Inhabited W]
    [Fintype C] [Nonempty C]
    {P : SigmaProtocol X Y T C Z} {R : W → Y → Prop}
    {extract : Y → T → C → Z → C → Z → W}
    (h : P.SpecialSoundness R extract) (k : ℕ) (langOut : Set Unit := Set.univ) :
    (P.parallelRepetition k).toInteractiveVerifier.Sound World.plain
      (language (Function.swap R)) langOut ((1 / (Fintype.card C : ℝ≥0∞)) ^ k) := by
  classical
  simpa only [card_fin_fun_inv_eq] using
    (parallelRepetition_specialSoundness (W := W) (k := k) h).sound langOut

/-- Plain-model interactive soundness of `andProof` with error `1 / |C|`. -/
theorem andProof_sound {X₀ Y₀ T₀ Z₀ W₀ X₁ Y₁ T₁ Z₁ W₁ C : Type} [Fintype C] [Nonempty C]
    {P₀ : SigmaProtocol X₀ Y₀ T₀ C Z₀} {P₁ : SigmaProtocol X₁ Y₁ T₁ C Z₁}
    {R₀ : W₀ → Y₀ → Prop} {R₁ : W₁ → Y₁ → Prop}
    {extract₀ : Y₀ → T₀ → C → Z₀ → C → Z₀ → W₀}
    {extract₁ : Y₁ → T₁ → C → Z₁ → C → Z₁ → W₁}
    (h₀ : P₀.SpecialSoundness R₀ extract₀) (h₁ : P₁.SpecialSoundness R₁ extract₁)
    (langOut : Set Unit := Set.univ) :
    (P₀.andProof P₁).toInteractiveVerifier.Sound World.plain
      (language (Function.swap fun (w : W₀ × W₁) (y : Y₀ × Y₁) => R₀ w.1 y.1 ∧ R₁ w.2 y.2))
      langOut (1 / (Fintype.card C : ℝ≥0∞)) :=
  (andProof_specialSoundness h₀ h₁).sound langOut

/-- Plain-model interactive soundness of `orProofWith` with error `1 / |C|`. -/
theorem orProofWith_sound {X₀ Y₀ T₀ Z₀ W₀ X₁ Y₁ T₁ Z₁ W₁ C : Type}
    [AddCommGroup C] [Fintype C] [Nonempty C]
    {sampleChallenge : PMF C}
    {P₀ : SigmaProtocol X₀ Y₀ T₀ C Z₀} {P₁ : SigmaProtocol X₁ Y₁ T₁ C Z₁}
    {simulate₀ : Y₀ → C → PMF (T₀ × Z₀)} {simulate₁ : Y₁ → C → PMF (T₁ × Z₁)}
    {R₀ : W₀ → Y₀ → Prop} {R₁ : W₁ → Y₁ → Prop}
    {extract₀ : Y₀ → T₀ → C → Z₀ → C → Z₀ → W₀}
    {extract₁ : Y₁ → T₁ → C → Z₁ → C → Z₁ → W₁}
    (h₀ : P₀.SpecialSoundness R₀ extract₀) (h₁ : P₁.SpecialSoundness R₁ extract₁)
    (langOut : Set Unit := Set.univ) :
    (orProofWith sampleChallenge P₀ P₁ simulate₀ simulate₁).toInteractiveVerifier.Sound
      World.plain (language (Function.swap (orRelation R₀ R₁))) langOut
      (1 / (Fintype.card C : ℝ≥0∞)) := by
  classical
  exact (orProofWith_specialSoundness h₀ h₁).sound langOut

end InteractiveSoundness

/-! ### Concrete soundness and PoK bounds in `Game.SuccWithin` -/

section ConcreteSoundness

/-- Plain-model verifier acceptance as a `Game`: `true` iff `V.execute x P` outputs `some _`. -/
noncomputable def verifierAcceptGame {s : Spec} {StmtIn StmtOut α : Type}
    (V : Interactive.Verifier OracleSpec.empty s StmtIn StmtOut)
    (x : StmtIn)
    (P : ProbOracleComp OracleSpec.empty (ProverStrategy (ProbOracleComp OracleSpec.empty) s α)) :
    Game :=
  (World.plain.eval (V.execute x P)).map fun r => decide r.output.isSome

private theorem succProbability_verifierAcceptGame_le {s : Spec} {StmtIn StmtOut α : Type}
    {V : Interactive.Verifier OracleSpec.empty s StmtIn StmtOut}
    {langIn : Set StmtIn} {ε : ℝ≥0∞}
    (hsound : V.Sound World.plain langIn Set.univ ε) (hfin : ε ≠ ⊤)
    {x : StmtIn} (hx : x ∉ langIn)
    (P : ProbOracleComp OracleSpec.empty (ProverStrategy (ProbOracleComp OracleSpec.empty) s α)) :
    Game.succProbability (verifierAcceptGame V x P) ≤ ε.toNNReal := by
  have hmeas : (verifierAcceptGame V x P) true ≤
      (World.plain.eval (V.execute x P)).toOuterMeasure
        {r | ∃ x' ∈ Set.univ, r.output = some x'} := by
    rw [verifierAcceptGame, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    exact MeasureTheory.measure_mono fun r hr => by
      obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp (decide_eq_true_iff.mp (by simpa using hr))
      exact ⟨o, Set.mem_univ o, ho⟩
  rw [Game.succProbability, ← ENNReal.coe_le_coe,
    ENNReal.coe_toNNReal (PMF.apply_ne_top _ _), ENNReal.coe_toNNReal hfin]
  exact hmeas.trans (hsound x hx α P)

/-- Any plain-model interactive soundness bound `ε ≠ ⊤` lifts directly to `Game.SuccWithin` on
`verifierAcceptGame` against any resource predicate `Within` on false statements `x n ∉ langIn n`.
-/
theorem succWithin_verifierAcceptGame_of_sound {s : Spec} {StmtIn StmtOut α : Type}
    {Resource : Type*}
    {V : ℕ → Interactive.Verifier OracleSpec.empty s StmtIn StmtOut}
    {langIn : ℕ → Set StmtIn} {x : ℕ → StmtIn} {ε : ℕ → ℝ≥0∞}
    {Within : ℕ → Resource →
      ProbOracleComp OracleSpec.empty
        (ProverStrategy (ProbOracleComp OracleSpec.empty) s α) → Prop}
    (hsound : ∀ n, (V n).Sound World.plain (langIn n) Set.univ (ε n))
    (hfin : ∀ n, ε n ≠ ⊤) (hx : ∀ n, x n ∉ langIn n) :
    Game.SuccWithin (fun P n => verifierAcceptGame (V n) (x n) P) Within
      (fun n _ => (ε n).toNNReal) :=
  fun n _ P _ => succProbability_verifierAcceptGame_le (hsound n) (hfin n) (hx n) P

/-- Concrete exponential `Game.SuccWithin` soundness bound `(1 / |C n|) ^ (k n)` for `k`-fold
`parallelRepetition` of a special-sound Sigma protocol against all plain-model interactive prover
families on false statements `y n ∉ language (Function.swap (R n))`. -/
theorem succWithin_verifierAcceptGame_parallelRepetition
    {X Y T C Z W : ℕ → Type} {α : Type} {Resource : Type*}
    [∀ n, Inhabited (W n)] [∀ n, Fintype (C n)] [∀ n, Nonempty (C n)]
    {P : ∀ n, SigmaProtocol (X n) (Y n) (T n) (C n) (Z n)}
    {R : ∀ n, W n → Y n → Prop}
    {extract : ∀ n, Y n → T n → C n → Z n → C n → Z n → W n}
    (hsound : ∀ n, (P n).SpecialSoundness (R n) (extract n))
    (k : ℕ → ℕ) {y : ∀ n, Y n} (hy : ∀ n, y n ∉ language (Function.swap (R n)))
    {Within : ℕ → Resource →
      ((n : ℕ) → ProbOracleComp OracleSpec.empty
        (ProverStrategy (ProbOracleComp OracleSpec.empty)
          ((P n).parallelRepetition (k n)).interactiveSpec α)) → Prop} :
    Game.SuccWithin
      (fun A n => verifierAcceptGame ((P n).parallelRepetition (k n)).toInteractiveVerifier
        (y n) (A n))
      Within (fun n _ => (1 / (Fintype.card (C n) : ℝ≥0)) ^ (k n)) := by
  intro n _ A _
  have hfin : ((1 / (Fintype.card (C n) : ℝ≥0∞)) ^ (k n)) ≠ ⊤ :=
    ENNReal.pow_ne_top (by simp)
  refine (succProbability_verifierAcceptGame_le
    (parallelRepetition_sound (hsound n) (k n)) hfin (hy n) (A n)).trans_eq ?_
  rw [ENNReal.toNNReal_pow, ENNReal.toNNReal_div, ENNReal.toNNReal_one, ENNReal.toNNReal_natCast]

open Classical in
/-- On any false statement `y` (`¬ ∃ w, R i w y`), `extractionGame` outputs `false` with
probability `1`, regardless of the extractor `E`. -/
theorem extractionGame_eq_pure_false_of_not_mem {I : Type} {Y T C Z W : I → Type}
    {enc : Encoding I Y T C Z} {encW : ∀ i, W i ↪ List Bool}
    {R : ∀ i, W i → Y i → Prop} (E : I × List Bool → ProbComp (List Bool))
    {i : I} {y : Y i} (hy : ¬ ∃ w, R i w y) :
    extractionGame enc encW R E i y = PMF.pure false := by
  have hdecide : ∀ w : List Bool, decide (∃ x, encW i x = w ∧ R i x y) = false := fun w =>
    decide_eq_false fun ⟨x, _, hx⟩ => hy ⟨x, hx⟩
  simp only [extractionGame, hdecide]
  simp

/-- Concrete soundness in `Game.SuccWithin` for `acceptanceGame` of `k`-fold `parallelRepetition`
against `MaliciousProver I` over arbitrary `(Resource, Within)` on false statements
`∀ n, ¬ ∃ w, R (idx n) w (y n)`: the acceptance probability is at most
`(1 / |C (idx n)|) ^ (k (idx n))`. -/
theorem succWithin_acceptanceGame_parallelRepetition
    {I : Type} {X Y T C Z W : I → Type} {Resource : Type*}
    [∀ i, Inhabited (W i)]
    [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)]
    {P : ∀ i, SigmaProtocol (X i) (Y i) (T i) (C i) (Z i)}
    {enc : Encoding I Y T C Z} {encW : ∀ i, W i ↪ List Bool}
    {R : ∀ i, W i → Y i → Prop}
    {extract : ∀ i, Y i → T i → C i → Z i → C i → Z i → W i}
    (hsound : ∀ i, (P i).SpecialSoundness (R i) (extract i))
    {extractWord : I × List Bool × List Bool × List Bool × List Bool × List Bool × List Bool →
      List Bool}
    (k : I → ℕ)
    (hreal : ExtractorRealizedBy enc encW extract extractWord)
    {idx : ℕ → I} {y : ∀ n, Y (idx n)} (hy : ∀ n, ¬ ∃ w, R (idx n) w (y n))
    {Within : ℕ → Resource → MaliciousProver I → Prop} :
    Game.SuccWithin
      (fun A n => acceptanceGame (fun i => (P i).parallelRepetition (k i))
        (enc.parallelRepetition k) A (idx n) (y n)
        (PMF.uniformOfFintype (Fin (k (idx n)) → C (idx n))))
      Within (fun n _ => (1 / (Fintype.card (C (idx n)) : ℝ≥0)) ^ (k (idx n))) := by
  classical
  intro n _ A _
  have hrealPar : ExtractorRealizedBy (enc.parallelRepetition k) encW
      (fun i => parallelExtract (extract i) (k i))
      (parallelExtractWord (fun i => encW i default) extractWord) :=
    extractorRealizedBy_parallelExtractWord (fun _ _ => rfl) hreal
  have hle := le_add_sqrt_extractionGame
    (fun i => parallelRepetition_specialSoundness (hsound i)) hrealPar
    (sampleChallenge := fun i => ProbComp.uniform (Fin (k i) → C i))
    A (idx n) (y n) (δ := 0)
    (by rw [ProbComp.eval_uniform]; exact CloseTo.refl _)
  rw [extractionGame_eq_pure_false_of_not_mem _ (hy n)] at hle
  have hzero : Game.succProbability (PMF.pure false) = 0 := by simp [Game.succProbability]
  rw [hzero] at hle
  simp only [NNReal.coe_zero, mul_zero, add_zero, Real.sqrt_zero, Fintype.card_fun,
    Fintype.card_fin, Nat.cast_pow] at hle
  rw [← NNReal.coe_le_coe]
  simpa only [NNReal.coe_pow, NNReal.coe_inv, NNReal.coe_div, NNReal.coe_one, NNReal.coe_natCast,
    one_div, inv_pow] using hle

/-- Conditional PoK transfer helper (not a standalone headline; see `policy/statements.md`,
"Faithful headlines"): if `sampleChallenge` is within statistical distance `δ n r` of uniform and
`knowledgeExtractor` succeeds with `Game.SuccWithin` probability at most `ε_ext n r`, then
honest-verifier acceptance is at most `1 / |C (idx n)| + 2 * δ n r + √(ε_ext n r)`.
Meaningful computational bounds on `ε_ext` require `Within` to charge adversary descriptions or
runtime budgets, not transitions alone. -/
theorem succWithin_acceptanceGame_of_reduction_le
    {I : Type} {X Y T C Z W : I → Type} {Resource : Type*}
    [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)]
    {P : ∀ i, SigmaProtocol (X i) (Y i) (T i) (C i) (Z i)}
    {enc : Encoding I Y T C Z} {encW : ∀ i, W i ↪ List Bool}
    {R : ∀ i, W i → Y i → Prop}
    {extract : ∀ i, Y i → T i → C i → Z i → C i → Z i → W i}
    (hsound : ∀ i, (P i).SpecialSoundness (R i) (extract i))
    {extractWord : I × List Bool × List Bool × List Bool × List Bool × List Bool × List Bool →
      List Bool}
    (hreal : ExtractorRealizedBy enc encW extract extractWord)
    (sampleChallenge : ∀ i, ProbComp (C i))
    {idx : ℕ → I} {y : ∀ n, Y (idx n)}
    {Within : ℕ → Resource → MaliciousProver I → Prop}
    {δ ε_ext : ℕ → Resource → ℝ≥0}
    (hclose : ∀ n r, CloseTo (PMF.uniformOfFintype (C (idx n)))
      (ProbComp.eval (sampleChallenge (idx n))) (δ n r))
    (hext : Game.SuccWithin
      (fun A n => extractionGame enc encW R
        (knowledgeExtractor enc sampleChallenge extractWord A) (idx n) (y n))
      Within ε_ext) :
    Game.SuccWithin
      (fun A n => acceptanceGame P enc A (idx n) (y n) (PMF.uniformOfFintype (C (idx n))))
      Within
      (fun n r =>
        1 / (Fintype.card (C (idx n)) : ℝ≥0) + 2 * δ n r + ⟨√(ε_ext n r), Real.sqrt_nonneg _⟩) := by
  intro n r A hw
  have hle := le_add_sqrt_extractionGame hsound hreal A (idx n) (y n) (hclose n r)
  have hsqrt : √(Game.succProbability (extractionGame enc encW R
      (knowledgeExtractor enc sampleChallenge extractWord A) (idx n) (y n))) ≤
      √(ε_ext n r) :=
    Real.sqrt_le_sqrt (NNReal.coe_le_coe.mpr (hext n r A hw))
  rw [← NNReal.coe_le_coe]
  push_cast
  exact hle.trans (add_le_add le_rfl hsqrt)

end ConcreteSoundness

/-! ### Non-vacuity boundary refutations -/

section BoundaryRefutations

/-- A stateless `MaliciousProver` returning fixed encoded commitment and response words. -/
noncomputable def constantProver {I : Type} {Y T C Z : I → Type}
    (enc : Encoding I Y T C Z) (t : ∀ i, T i) (z : ∀ i, Z i) : MaliciousProver I where
  commit i _ := pure (enc.commitment i (t i), [])
  respond i _ _ := pure (enc.response i (z i))

open Classical in
private theorem succProbability_acceptanceGame_constantProver
    {I : Type} {X Y T C Z : I → Type}
    [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)]
    (P : ∀ i, SigmaProtocol (X i) (Y i) (T i) (C i) (Z i))
    (enc : Encoding I Y T C Z) (t : ∀ i, T i) (z : ∀ i, Z i)
    {i : I} {y : Y i} (hacc : ∀ c : C i, (P i).Accepts y (t i) c (z i)) :
    Game.succProbability
      (acceptanceGame P enc (constantProver enc t z) i y (PMF.uniformOfFintype (C i))) = 1 := by
  have hdec : ∀ c : C i,
      decide (AcceptsWord P enc i y (enc.commitment i (t i)) c (enc.response i (z i))) = true :=
    fun c => decide_eq_true ⟨t i, z i, rfl, rfl, hacc c⟩
  simp only [acceptanceGame, constantProver, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    ProbComp.eval_pure, PMF.pure_bind, hdec, PMF.bind_const, Game.succProbability, PMF.pure_apply,
    ↓reduceIte, ENNReal.toNNReal_one]

/-- Non-vacuity boundary refutation: if the challenge space at `(idx n₀)` has cardinality `1` and
`(t, c₀, z)` is accepting for the unique challenge `c₀`, `constantProver` convinces the verifier
with probability `1`, refuting `Game.SuccWithin` for every bound `ε n₀ r₀ < 1`. -/
theorem not_succWithin_acceptanceGame_of_card_one
    {I : Type} {X Y T C Z : I → Type} {Resource : Type*}
    [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)]
    (P : ∀ i, SigmaProtocol (X i) (Y i) (T i) (C i) (Z i))
    (enc : Encoding I Y T C Z) (t : ∀ i, T i) (z : ∀ i, Z i)
    {idx : ℕ → I} {y : ∀ n, Y (idx n)} {n₀ : ℕ} {r₀ : Resource}
    {Within : ℕ → Resource → MaliciousProver I → Prop} {ε : ℕ → Resource → ℝ≥0}
    (hcard : Fintype.card (C (idx n₀)) = 1) (c₀ : C (idx n₀))
    (hacc : (P (idx n₀)).Accepts (y n₀) (t (idx n₀)) c₀ (z (idx n₀)))
    (hw : Within n₀ r₀ (constantProver enc t z)) (hlt : ε n₀ r₀ < 1) :
    ¬ Game.SuccWithin
      (fun A n => acceptanceGame P enc A (idx n) (y n) (PMF.uniformOfFintype (C (idx n))))
      Within ε := by
  have : Subsingleton (C (idx n₀)) := Fintype.card_le_one_iff_subsingleton.mp hcard.le
  intro hsucc
  have h1 := hsucc n₀ r₀ (constantProver enc t z) hw
  have haccAll : ∀ c, (P (idx n₀)).Accepts (y n₀) (t (idx n₀)) c (z (idx n₀)) := fun c => by
    rwa [Subsingleton.elim c c₀]
  rw [succProbability_acceptanceGame_constantProver P enc t z haccAll] at h1
  exact hlt.not_ge h1

/-- Non-vacuity boundary refutation for `parallelRepetition`: when the repetition count is `0` at
`idx n₀`, the empty-tuple challenge space has size `1` and an explicit constant prover achieves
acceptance probability `1`, refuting `Game.SuccWithin` for every `ε n₀ r₀ < 1`. -/
theorem not_succWithin_acceptanceGame_parallelRepetition_zero
    {I : Type} {X Y T C Z : I → Type} {Resource : Type*}
    [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)]
    (P : ∀ i, SigmaProtocol (X i) (Y i) (T i) (C i) (Z i))
    (enc : Encoding I Y T C Z) (k : I → ℕ)
    (t : ∀ i, Fin (k i) → T i) (z : ∀ i, Fin (k i) → Z i)
    {idx : ℕ → I} {y : ∀ n, Y (idx n)} {n₀ : ℕ} {r₀ : Resource}
    {Within : ℕ → Resource → MaliciousProver I → Prop} {ε : ℕ → Resource → ℝ≥0}
    (hk0 : k (idx n₀) = 0)
    (hw : Within n₀ r₀ (constantProver (enc.parallelRepetition k) t z)) (hlt : ε n₀ r₀ < 1) :
    ¬ Game.SuccWithin
      (fun A n => acceptanceGame (fun i => (P i).parallelRepetition (k i))
        (enc.parallelRepetition k) A (idx n) (y n)
        (PMF.uniformOfFintype (Fin (k (idx n)) → C (idx n))))
      Within ε := by
  refine not_succWithin_acceptanceGame_of_card_one (fun i => (P i).parallelRepetition (k i))
    (enc.parallelRepetition k) t z (n₀ := n₀) (r₀ := r₀) ?_
    (fun j => False.elim (by have := j.isLt; omega)) ?_ hw hlt
  · simp [hk0]
  · refine parallelRepetition_accepts_iff.mpr fun j => ?_
    exact False.elim (by have := j.isLt; omega)

end BoundaryRefutations

end Cslib.Crypto.Protocols.SigmaProtocol
