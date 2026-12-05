/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.SchnorrGuessing
public import CslibFrontier.Crypto.Computational.SchnorrProofOfKnowledge
public import CslibFrontier.Crypto.Game.Concrete
-- Reads unexposed `schnorrDirectProbGame` and `schnorrEavesdropProbGame` bodies.
import all CslibFrontier.Crypto.Computational.SchnorrEavesdrop
-- Reads unexposed `schnorrGuessingImpersonator` body.
import all CslibFrontier.Crypto.Computational.SchnorrGuessing
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind

/-!
# Concrete security for Schnorr identification and proof-of-knowledge protocols

This module formulates resource-indexed `Game.IndistinguishableWithin` and `Game.SuccWithin`
bounds, intermediate conditional discrete-logarithm reduction steps, and genuine honest-game
tightness refutations for Schnorr's identification protocol, fair-coin Sigma protocol, composed
AND/OR/parallel protocols, and proof-of-knowledge game across
`CslibFrontier/Crypto/Computational/SchnorrProtocol.lean`,
`CslibFrontier/Crypto/Computational/SchnorrEavesdrop.lean`,
`CslibFrontier/Crypto/Computational/SchnorrIdentification.lean`,
`CslibFrontier/Crypto/Computational/SchnorrGuessing.lean`, and
`CslibFrontier/Crypto/Computational/SchnorrProofOfKnowledge.lean`.

Resource model and scope (`#5285`, `#11120`):
* **Unconditional statistical SHVZK and key-generation / transcript hops:** Attack Game 20.4
  special HVZK advantages for `schnorrProbFamily` (`2 * (1 / 2) ^ n`), `andProof`
  (`4 * (1 / 2) ^ n`), `schnorrOrProbFamily` (`6 * (1 / 2) ^ n`), and `parallelRepetition`
  (`2 * K n * (1 / 2) ^ n`), as well as native-vs-ideal key generation in
  `schnorrDirectProbGame` (`(1 / 2) ^ n`) and `schnorrEavesdropProbGame`
  (`(2 * Q n + 1) * (1 / 2) ^ n`), hold against *every* adversary regardless of runtime.
* **Intermediate conditional reduction steps (`*_of_reduction_le`):** The discrete-logarithm and
  extraction transfer lemmas take an explicit source `Game.SuccWithin` hypothesis together with a
  resource map `mapRes` certifying the concrete adversary reduction (`A.rewind k`,
  `(A.toDirect k Q).rewind k`, `schnorrPoKToDLogSolver A`, or `schnorrKnowledgeExtractor`). When
  instantiated with transition-only predicates without bounding finite-control size, these steps
  remain conditional transfers rather than standalone asymptotic reductions.
* **Genuine tightness and boundary refutations:**
  `inv_two_pow_le_succProbability_schnorrDirectProbGame` lifts the guessing impersonator lower
  bound `(1 / 2) ^ k n` directly to the native-key game `schnorrDirectProbGame`, yielding
  refutations `not_succWithin_schnorrDirectGame_lt`, `not_succWithin_schnorrDirectProbGame_lt`,
  and `not_succWithin_schnorrEavesdropProbGame_lt`; `schnorrZeroProver` witnesses the
  `1 / F.order (d n)` special-soundness acceptance floor in
  `not_succWithin_acceptanceGame_schnorrProb_lt`.

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.schnorrGuessingEavesdropper`: PPT guessing adversary in the
  eavesdropping game.
* `Cslib.Crypto.PrimeOrderGroupFamily.schnorrZeroProver`: malicious prover guessing a single
  challenge `c₀` for `schnorrProbFamily`.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.indistinguishableWithin_chvzkGame_schnorrProb`,
  `indistinguishableWithin_chvzkGame_schnorrProb_andProof`,
  `indistinguishableWithin_chvzkGame_schnorrOrProb`,
  `indistinguishableWithin_chvzkGame_schnorrProb_parallelRepetition`: concrete Attack Game 20.4
  SHVZK bounds.
* `Cslib.Crypto.PrimeOrderGroupFamily.indistinguishableWithin_schnorrDirectProbGame_ideal`,
  `indistinguishableWithin_schnorrEavesdropProbGame_direct`: concrete native-key and eavesdropper
  simulation hops.
* `Cslib.Crypto.PrimeOrderGroupFamily.succWithin_schnorrDirectProbGame_of_reduction_le`,
  `succWithin_schnorrEavesdropProbGame_of_reduction_le`,
  `succWithin_schnorrPoKGame_of_reduction_le`,
  `succWithin_schnorrPoKAcceptanceGame_of_reduction_le`: intermediate conditional concrete reduction
  steps.
* `Cslib.Crypto.PrimeOrderGroupFamily.inv_two_pow_le_succProbability_schnorrDirectProbGame`,
  `not_succWithin_schnorrDirectGame_lt`, `not_succWithin_schnorrDirectProbGame_lt`,
  `not_succWithin_schnorrEavesdropProbGame_lt`,
  `le_succProbability_acceptanceGame_schnorrProb`,
  `not_succWithin_acceptanceGame_schnorrProb_lt`: honest-game tightness and boundary refutations.
-/

@[expose] public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Protocols Protocols.SigmaProtocol Turing.MultiTapeTM
open scoped ENNReal NNReal

variable (F : PrimeOrderGroupFamily)

/-! ### Concrete Attack Game 20.4 SHVZK and identification simulation hops -/

section ConcreteIndistinguishability

/-- Concrete Attack Game 20.4 SHVZK indistinguishability for fair-coin `schnorrProbFamily`
against `schnorrSimulator`: distinguishing advantage is at most `2 * (1 / 2) ^ n` for every
resource predicate `Within`. -/
theorem indistinguishableWithin_chvzkGame_schnorrProb {σ : Type} {Resource : Type*}
    (setup : ℕ → PMF F.Desc)
    {Within : ℕ → Resource →
      CHVZKAdversary (ℕ × F.Desc) (fun i => ZMod (F.order i.2))
        (fun i => F.Carrier i.2) (fun i => F.Carrier i.2)
        (fun i => ZMod (F.order i.2)) (fun i => ZMod (F.order i.2)) σ → Prop} :
    Game.IndistinguishableWithin
      (chvzkRealGame F.schnorrProbFamily (fun i α u => α • F.generator i.2 = u)
        (fun m => (setup m).map (m, ·)))
      (chvzkSimGame (fun i α u => α • F.generator i.2 = u)
        (fun m => (setup m).map (m, ·)) F.schnorrSimulator)
      Within (fun n _ => 2 * (1 / 2 : ℝ≥0) ^ n) := by
  intro n _ A _
  refine (F.advantage_chvzkGame_schnorrProbFamily_le setup A n).trans_eq ?_
  ext
  simp [div_eq_mul_inv, NNReal.coe_pow]

/-- Concrete Attack Game 20.4 SHVZK indistinguishability for the AND-composition of two fair-coin
Schnorr protocols against `andSimulator F.schnorrSimulator F.schnorrSimulator`: advantage is at
most `4 * (1 / 2) ^ n` over any resource predicate `Within`. -/
theorem indistinguishableWithin_chvzkGame_schnorrProb_andProof {σ : Type} {Resource : Type*}
    (setup : ℕ → PMF F.Desc)
    {Within : ℕ → Resource →
      CHVZKAdversary (ℕ × F.Desc)
        (fun i => ZMod (F.order i.2) × ZMod (F.order i.2))
        (fun i => F.Carrier i.2 × F.Carrier i.2)
        (fun i => F.Carrier i.2 × F.Carrier i.2)
        (fun i => ZMod (F.order i.2))
        (fun i => ZMod (F.order i.2) × ZMod (F.order i.2)) σ → Prop} :
    Game.IndistinguishableWithin
      (chvzkRealGame (fun i => (F.schnorrProbFamily i).andProof (F.schnorrProbFamily i))
        (fun i x y => x.1 • F.generator i.2 = y.1 ∧ x.2 • F.generator i.2 = y.2)
        (fun m => (setup m).map (m, ·)))
      (chvzkSimGame (fun i x y => x.1 • F.generator i.2 = y.1 ∧ x.2 • F.generator i.2 = y.2)
        (fun m => (setup m).map (m, ·))
        (andSimulator F.schnorrSimulator F.schnorrSimulator))
      Within (fun n _ => 4 * (1 / 2 : ℝ≥0) ^ n) := by
  intro n _ A _
  refine (F.advantage_chvzkGame_andProof_schnorrProbFamily_le setup A n).trans_eq ?_
  ext
  simp [div_eq_mul_inv, NNReal.coe_pow]

/-- Concrete Attack Game 20.4 SHVZK indistinguishability for the OR-composition
`schnorrOrProbFamily` against
`orSimulator F.schnorrSampleChallenge F.schnorrSimulator F.schnorrSimulator`: advantage is at most
`6 * (1 / 2) ^ n` over any resource predicate `Within`. -/
theorem indistinguishableWithin_chvzkGame_schnorrOrProb {σ : Type} {Resource : Type*}
    (setup : ℕ → PMF F.Desc)
    {Within : ℕ → Resource →
      CHVZKAdversary (ℕ × F.Desc)
        (fun i => ZMod (F.order i.2) ⊕ ZMod (F.order i.2))
        (fun i => F.Carrier i.2 × F.Carrier i.2)
        (fun i => F.Carrier i.2 × F.Carrier i.2)
        (fun i => ZMod (F.order i.2))
        (fun i => ZMod (F.order i.2) × ZMod (F.order i.2) × ZMod (F.order i.2)) σ → Prop} :
    Game.IndistinguishableWithin
      (chvzkRealGame F.schnorrOrProbFamily
        (fun i => orRelation (fun α u => α • F.generator i.2 = u)
          (fun α u => α • F.generator i.2 = u))
        (fun m => (setup m).map (m, ·)))
      (chvzkSimGame
        (fun i => orRelation (fun α u => α • F.generator i.2 = u)
          (fun α u => α • F.generator i.2 = u))
        (fun m => (setup m).map (m, ·))
        (orSimulator F.schnorrSampleChallenge F.schnorrSimulator F.schnorrSimulator))
      Within (fun n _ => 6 * (1 / 2 : ℝ≥0) ^ n) := by
  intro n _ A _
  refine (F.advantage_chvzkGame_schnorrOrProbFamily_le setup A n).trans_eq ?_
  ext
  simp [div_eq_mul_inv, NNReal.coe_pow]

/-- Concrete Attack Game 20.4 SHVZK indistinguishability for `k`-fold parallel repetition of
`schnorrProbFamily` against `parallelSimulator F.schnorrSimulator k`: whenever
`k (n, d) ≤ K n` on `(setup n).support`, advantage is at most `2 * (K n : ℝ≥0) * (1 / 2) ^ n`
over any resource predicate `Within`. -/
theorem indistinguishableWithin_chvzkGame_schnorrProb_parallelRepetition
    {σ : Type} {Resource : Type*} (k : ℕ × F.Desc → ℕ) (setup : ℕ → PMF F.Desc)
    (K : ℕ → ℕ) (hk : ∀ n, ∀ d ∈ (setup n).support, k (n, d) ≤ K n)
    {Within : ℕ → Resource →
      CHVZKAdversary (ℕ × F.Desc) (fun i => ZMod (F.order i.2))
        (fun i => F.Carrier i.2) (fun i => Fin (k i) → F.Carrier i.2)
        (fun i => Fin (k i) → ZMod (F.order i.2))
        (fun i => Fin (k i) → ZMod (F.order i.2)) σ → Prop} :
    Game.IndistinguishableWithin
      (chvzkRealGame (fun i => (F.schnorrProbFamily i).parallelRepetition (k i))
        (fun i α u => α • F.generator i.2 = u)
        (fun m => (setup m).map (m, ·)))
      (chvzkSimGame (fun i α u => α • F.generator i.2 = u)
        (fun m => (setup m).map (m, ·)) (parallelSimulator F.schnorrSimulator k))
      Within (fun n _ => (2 * K n : ℝ≥0) * (1 / 2 : ℝ≥0) ^ n) := by
  intro n _ A _
  refine (F.advantage_chvzkGame_parallelRepetition_schnorrProbFamily_le
    k setup n (K n) (hk n) A).trans_eq ?_
  ext
  simp [div_eq_mul_inv, NNReal.coe_pow]

/-- Concrete game-hop indistinguishability between the native-key direct impersonation game
`schnorrDirectProbGame` and the ideal-key game `schnorrDirectGame`: statistical error is at most
`(1 / 2) ^ n` over every resource predicate `Within`. -/
theorem indistinguishableWithin_schnorrDirectProbGame_ideal {Resource : Type*}
    (setup : ℕ → PMF F.Desc) (k : ℕ → ℕ)
    {Within : ℕ → Resource → F.SchnorrImpersonator → Prop} :
    Game.IndistinguishableWithin
      (F.schnorrDirectProbGame setup k) (F.schnorrDirectGame setup k)
      Within (fun n _ => (1 / 2 : ℝ≥0) ^ n) := by
  intro n _ A _
  refine (F.advantage_schnorrDirectProbGame_schnorrDirectGame_le setup k A n).trans_eq ?_
  ext
  simp [div_eq_mul_inv, NNReal.coe_pow]

/-- Concrete game-hop indistinguishability between the native eavesdropping game
`schnorrEavesdropProbGame setup k Q A` and the simulated direct impersonation game
`schnorrDirectGame setup k (A.toDirect k Q)`: error is at most
`(2 * Q n + 1 : ℝ≥0) * (1 / 2) ^ n` over every resource predicate `Within`. -/
theorem indistinguishableWithin_schnorrEavesdropProbGame_direct {Resource : Type*}
    (setup : ℕ → PMF F.Desc) (k Q : ℕ → ℕ)
    {Within : ℕ → Resource → F.SchnorrEavesdropAdversary → Prop} :
    Game.IndistinguishableWithin
      (F.schnorrEavesdropProbGame setup k Q)
      (fun A n => F.schnorrDirectGame setup k (A.toDirect k Q) n)
      Within (fun n _ => (2 * Q n + 1 : ℝ≥0) * (1 / 2 : ℝ≥0) ^ n) := by
  intro n _ A _
  refine (F.advantage_schnorrEavesdropProbGame_schnorrDirectGame_le setup k Q A n).trans_eq ?_
  ext
  simp [div_eq_mul_inv, NNReal.coe_pow]

end ConcreteIndistinguishability

/-! ### Intermediate conditional discrete-logarithm and extraction reduction steps -/

section ConditionalReductions

private lemma nnreal_coe_le_real_add_sqrt {a b : ℝ≥0} {x : ℝ}
    (hx : (a : ℝ) ≤ (b : ℝ) + √x) :
    a ≤ b + ⟨√x, Real.sqrt_nonneg x⟩ := by
  rw [← NNReal.coe_le_coe]
  exact hx

private lemma coe_half_pow_eq (n : ℕ) : (((1 / 2 : ℝ≥0) ^ n : ℝ≥0) : ℝ) = 1 / 2 ^ n := by
  simp [one_div, inv_pow]

/-- Intermediate conditional reduction step (`#5285`, `#11120`), not a standalone theorem: given a
concrete `Game.SuccWithin` discrete-logarithm hypothesis `(DLWithin, ε_dl)` and a resource map
`mapRes` preserving `A.rewind k`, native-key Schnorr identification `schnorrDirectProbGame`
satisfies `Game.SuccWithin` with error `(1 / 2) ^ n + (1 / 2) ^ k n + √(ε_dl n (mapRes n r))`.
Meaningful runtime instantiation requires `DLWithin` to account for machine code size as well as
halting steps. -/
theorem succWithin_schnorrDirectProbGame_of_reduction_le
    {DLRes ImpRes : Type*} (setup : ℕ → PMF F.Desc) (k : ℕ → ℕ)
    (hkq : ∀ n, ∀ d ∈ (setup n).support, 2 ^ k n ≤ F.order d)
    {DLWithin : ℕ → DLRes → (ℕ → F.Desc × List Bool → ProbComp (List Bool)) → Prop}
    {ε_dl : ℕ → DLRes → ℝ≥0}
    (hdl : Game.SuccWithin (F.discreteLogGame setup) DLWithin ε_dl)
    (mapRes : ℕ → ImpRes → DLRes)
    {ImpWithin : ℕ → ImpRes → F.SchnorrImpersonator → Prop}
    (hred : ∀ n r A, ImpWithin n r A → DLWithin n (mapRes n r) (A.rewind k)) :
    Game.SuccWithin (F.schnorrDirectProbGame setup k) ImpWithin
      (fun n r =>
        (1 / 2 : ℝ≥0) ^ n + (1 / 2 : ℝ≥0) ^ k n +
          ⟨√(ε_dl n (mapRes n r)), Real.sqrt_nonneg _⟩) := by
  intro n r A hw
  have hbound := F.succProbability_schnorrDirectProbGame_le setup k A n (hkq n)
  have hdl_n : (Game.succProbability (F.discreteLogGame setup (A.rewind k) n) : ℝ) ≤
      ε_dl n (mapRes n r) :=
    NNReal.coe_le_coe.mpr (hdl n (mapRes n r) (A.rewind k) (hred n r A hw))
  have hsqrt : (Game.succProbability (F.schnorrDirectProbGame setup k A n) : ℝ) ≤
      (((1 / 2 : ℝ≥0) ^ n + (1 / 2 : ℝ≥0) ^ k n : ℝ≥0) : ℝ) + √(ε_dl n (mapRes n r)) := by
    rw [NNReal.coe_add, coe_half_pow_eq, coe_half_pow_eq]
    exact hbound.trans (by gcongr)
  exact nnreal_coe_le_real_add_sqrt hsqrt

/-- Intermediate conditional reduction step (`#5285`, `#11120`), not a standalone theorem: given a
concrete `Game.SuccWithin` discrete-logarithm hypothesis `(DLWithin, ε_dl)` and a resource map
`mapRes` preserving `(A.toDirect k Q).rewind k`, native Schnorr eavesdropping security
`schnorrEavesdropProbGame` holds with error
`(2 * Q n + 1) * (1 / 2) ^ n + (1 / 2) ^ k n + √(ε_dl n (mapRes n r))`. -/
theorem succWithin_schnorrEavesdropProbGame_of_reduction_le
    {DLRes EavRes : Type*} (setup : ℕ → PMF F.Desc) (k Q : ℕ → ℕ)
    (hkq : ∀ n, ∀ d ∈ (setup n).support, 2 ^ k n ≤ F.order d)
    {DLWithin : ℕ → DLRes → (ℕ → F.Desc × List Bool → ProbComp (List Bool)) → Prop}
    {ε_dl : ℕ → DLRes → ℝ≥0}
    (hdl : Game.SuccWithin (F.discreteLogGame setup) DLWithin ε_dl)
    (mapRes : ℕ → EavRes → DLRes)
    {EavWithin : ℕ → EavRes → F.SchnorrEavesdropAdversary → Prop}
    (hred : ∀ n r A, EavWithin n r A → DLWithin n (mapRes n r) ((A.toDirect k Q).rewind k)) :
    Game.SuccWithin (F.schnorrEavesdropProbGame setup k Q) EavWithin
      (fun n r =>
        (2 * Q n + 1 : ℝ≥0) * (1 / 2 : ℝ≥0) ^ n + (1 / 2 : ℝ≥0) ^ k n +
          ⟨√(ε_dl n (mapRes n r)), Real.sqrt_nonneg _⟩) := by
  intro n r A hw
  have hbound := F.succProbability_schnorrEavesdropProbGame_le setup k Q A n (hkq n)
  have hdl_n : (Game.succProbability (F.discreteLogGame setup ((A.toDirect k Q).rewind k) n) :
      ℝ) ≤ ε_dl n (mapRes n r) :=
    NNReal.coe_le_coe.mpr (hdl n (mapRes n r) ((A.toDirect k Q).rewind k) (hred n r A hw))
  have hsqrt : (Game.succProbability (F.schnorrEavesdropProbGame setup k Q A n) : ℝ) ≤
      (((2 * Q n + 1 : ℝ≥0) * (1 / 2 : ℝ≥0) ^ n + (1 / 2 : ℝ≥0) ^ k n : ℝ≥0) : ℝ) +
        √(ε_dl n (mapRes n r)) := by
    rw [NNReal.coe_add, NNReal.coe_mul, coe_half_pow_eq, coe_half_pow_eq]
    push_cast
    rw [mul_one_div]
    exact hbound.trans (by gcongr)
  exact nnreal_coe_le_real_add_sqrt hsqrt

/-- Intermediate conditional reduction step (`#5285`, `#11120`), not a standalone theorem: given a
concrete `Game.SuccWithin` discrete-logarithm hypothesis `(DLWithin, ε_dl)` and a resource map
`mapRes` preserving `F.schnorrPoKToDLogSolver A`, average-key proof-of-knowledge security
`schnorrPoKGame setup` holds with error
`1 / m n + 2 * (1 / 2) ^ n + √(ε_dl n (mapRes n r))` whenever `0 < m n ≤ F.order d` on
`(setup n).support`. -/
theorem succWithin_schnorrPoKGame_of_reduction_le
    {DLRes ProverRes : Type*} (setup : ℕ → PMF F.Desc) (m : ℕ → ℕ)
    (hm0 : ∀ n, 0 < m n) (hm : ∀ n, ∀ d ∈ (setup n).support, m n ≤ F.order d)
    {DLWithin : ℕ → DLRes → (ℕ → F.Desc × List Bool → ProbComp (List Bool)) → Prop}
    {ε_dl : ℕ → DLRes → ℝ≥0}
    (hdl : Game.SuccWithin (F.discreteLogGame setup) DLWithin ε_dl)
    (mapRes : ℕ → ProverRes → DLRes)
    {ProverWithin : ℕ → ProverRes → MaliciousProver (ℕ × F.Desc) → Prop}
    (hred : ∀ n r A, ProverWithin n r A → DLWithin n (mapRes n r) (F.schnorrPoKToDLogSolver A)) :
    Game.SuccWithin (F.schnorrPoKGame setup) ProverWithin
      (fun n r =>
        (1 / (m n : ℝ≥0)) + 2 * (1 / 2 : ℝ≥0) ^ n +
          ⟨√(ε_dl n (mapRes n r)), Real.sqrt_nonneg _⟩) := by
  intro n r A hw
  have hbound := F.succProbability_schnorrPoKGame_le setup A n (m n) (hm0 n) (hm n)
  have hdl_n : (Game.succProbability
      (F.discreteLogGame setup (F.schnorrPoKToDLogSolver A) n) : ℝ) ≤ ε_dl n (mapRes n r) :=
    NNReal.coe_le_coe.mpr (hdl n (mapRes n r) (F.schnorrPoKToDLogSolver A) (hred n r A hw))
  have hsqrt : (Game.succProbability (F.schnorrPoKGame setup A n) : ℝ) ≤
      (((1 / (m n : ℝ≥0)) + 2 * (1 / 2 : ℝ≥0) ^ n : ℝ≥0) : ℝ) + √(ε_dl n (mapRes n r)) := by
    rw [NNReal.coe_add, NNReal.coe_mul, coe_half_pow_eq]
    push_cast
    rw [mul_one_div]
    exact hbound.trans (by gcongr)
  exact nnreal_coe_le_real_add_sqrt hsqrt

/-- Intermediate conditional extraction step (`#5285`, `#11120`), not a standalone theorem: for a
statement family `(d n, y n)`, a concrete `Game.SuccWithin` bound `ε_ext n r` on
`schnorrKnowledgeExtractor A` in `extractionGame` yields acceptance probability at most
`1 / F.order (d n) + 2 * (1 / 2) ^ n + √(ε_ext n r)` in `acceptanceGame` for
`schnorrFamily`. -/
theorem succWithin_schnorrPoKAcceptanceGame_of_reduction_le {Resource : Type*}
    (d : ℕ → F.Desc) (y : ∀ n, F.Carrier (d n))
    {Within : ℕ → Resource → MaliciousProver (ℕ × F.Desc) → Prop}
    {ε_ext : ℕ → Resource → ℝ≥0}
    (hext : Game.SuccWithin
      (fun A n => extractionGame F.schnorrEncoding (fun i => F.encScalar i.2)
        (fun i α u => α • F.generator i.2 = u) (F.schnorrKnowledgeExtractor A) (n, d n) (y n))
      Within ε_ext) :
    Game.SuccWithin
      (fun A n => acceptanceGame F.schnorrFamily F.schnorrEncoding A (n, d n) (y n)
        (PMF.uniformOfFintype (ZMod (F.order (d n)))))
      Within
      (fun n r =>
        1 / (F.order (d n) : ℝ≥0) + 2 * (1 / 2 : ℝ≥0) ^ n +
          ⟨√(ε_ext n r), Real.sqrt_nonneg _⟩) := by
  intro n r A hw
  have hbound := F.le_add_sqrt_schnorrExtractionGame A n (d n) (y n)
  have hext_n : (Game.succProbability (extractionGame F.schnorrEncoding
      (fun i => F.encScalar i.2) (fun i α u => α • F.generator i.2 = u)
      (F.schnorrKnowledgeExtractor A) (n, d n) (y n)) : ℝ) ≤ ε_ext n r :=
    NNReal.coe_le_coe.mpr (hext n r A hw)
  have hsqrt : (Game.succProbability (acceptanceGame F.schnorrFamily F.schnorrEncoding A
      (n, d n) (y n) (PMF.uniformOfFintype (ZMod (F.order (d n))))) : ℝ) ≤
      ((1 / (F.order (d n) : ℝ≥0) + 2 * (1 / 2 : ℝ≥0) ^ n : ℝ≥0) : ℝ) + √(ε_ext n r) := by
    rw [NNReal.coe_add, NNReal.coe_mul, coe_half_pow_eq]
    push_cast
    rw [mul_one_div]
    exact hbound.trans (by gcongr)
  exact nnreal_coe_le_real_add_sqrt hsqrt

end ConditionalReductions

/-! ### Honest-game tightness and boundary refutations -/

section TightnessRefutations

/-- Guessing impersonator lower bound in the native-key direct game `schnorrDirectProbGame`:
whenever `m n ≤ k n`, `schnorrGuessingImpersonator m` succeeds with probability at least
`(1 / 2) ^ k n`, matching the guessing term of
`succWithin_schnorrDirectProbGame_of_reduction_le`. -/
theorem inv_two_pow_le_succProbability_schnorrDirectProbGame
    (setup : ℕ → PMF F.Desc) (k m : ℕ → ℕ) (n : ℕ) (hm : m n ≤ k n) :
    (1 / 2 : ℝ≥0) ^ k n ≤
      Game.succProbability
        (F.schnorrDirectProbGame setup k (F.schnorrGuessingImpersonator m) n) := by
  have key : (1 : ℝ≥0∞) / 2 ^ k n ≤
      F.schnorrDirectProbGame setup k (F.schnorrGuessingImpersonator m) n true := by
    simp only [schnorrDirectProbGame, eval_schnorrSigKeyGen, schnorrGuessingImpersonator,
      pmf_norm]
    refine PMF.le_bind_apply_on_support _ fun d _ => ?_
    refine PMF.le_bind_apply_on_support _ fun α _ => ?_
    rw [eval_schnorrSimulatedTranscript]
    simp only [PMF.bind_bind, PMF.map, PMF.pure_bind, Function.comp_apply, encScalar,
      Function.Embedding.coeFn_mk, encNat_apply, ofBits_bits, ZMod.natCast_zmod_val]
    refine PMF.le_bind_apply_on_support _ fun c₀ hc₀ => ?_
    refine PMF.le_bind_apply_on_support _ fun z _ => ?_
    obtain ⟨r₀, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hc₀
    rw [BitString.uniformList, PMF.map, PMF.bind_bind, PMF.bind_apply]
    have hpad :
        ofBits (List.ofFn fun i : Fin (k n) => if h : i.val < m n then r₀ ⟨i, h⟩ else false) =
          ofBits (List.ofFn r₀) := by
      have hlist :
          (List.ofFn fun i : Fin (k n) => if h : i.val < m n then r₀ ⟨i, h⟩ else false) =
            List.ofFn r₀ ++ List.replicate (k n - m n) false := by
        refine List.ext_getElem (by simp; omega) fun i h₁ h₂ => ?_
        by_cases hi : i < m n <;> simp [List.getElem_append, hi]
      rw [hlist, ofBits_append, ofBits_replicate_false]
      simp
    refine le_trans ?_
      (le_tsum _ fun i : Fin (k n) => if h : i.val < m n then r₀ ⟨i, h⟩ else false)
    simp [PMF.uniformOfFintype_apply, hpad]
  rw [one_div_pow, Game.succProbability, ← ENNReal.toNNReal_coe ((1 : ℝ≥0) / 2 ^ k n)]
  refine ENNReal.toNNReal_mono (PMF.apply_ne_top _ _) ?_
  rwa [ENNReal.coe_div (by positivity), ENNReal.coe_one, ENNReal.coe_pow, ENNReal.coe_ofNat]

/-- Tightness refutation for ideal-key direct Schnorr identification: if
`Within n₀ r₀ (F.schnorrGuessingImpersonator m)`, `m n₀ ≤ k n₀`, and `ε n₀ r₀ < (1 / 2) ^ k n₀`,
then `Game.SuccWithin` fails for `schnorrDirectGame setup k`. -/
theorem not_succWithin_schnorrDirectGame_lt {Resource : Type*}
    (setup : ℕ → PMF F.Desc) (k m : ℕ → ℕ) {n₀ : ℕ} {r₀ : Resource}
    {Within : ℕ → Resource → F.SchnorrImpersonator → Prop} {ε : ℕ → Resource → ℝ≥0}
    (hw : Within n₀ r₀ (F.schnorrGuessingImpersonator m)) (hm : m n₀ ≤ k n₀)
    (hlt : ε n₀ r₀ < (1 / 2 : ℝ≥0) ^ k n₀) :
    ¬ Game.SuccWithin (F.schnorrDirectGame setup k) Within ε := by
  intro hsucc
  have h1 : (1 / 2 : ℝ≥0) ^ k n₀ ≤
      Game.succProbability
        (F.schnorrDirectGame setup k (F.schnorrGuessingImpersonator m) n₀) := by
    simpa [one_div_pow] using F.inv_two_pow_le_succProbability_schnorrDirectGame setup k m n₀ hm
  exact hlt.not_ge (h1.trans (hsucc n₀ r₀ (F.schnorrGuessingImpersonator m) hw))

/-- Tightness refutation for native-key direct Schnorr identification: if
`Within n₀ r₀ (F.schnorrGuessingImpersonator m)`, `m n₀ ≤ k n₀`, and `ε n₀ r₀ < (1 / 2) ^ k n₀`,
then `Game.SuccWithin` fails for `schnorrDirectProbGame setup k`. -/
theorem not_succWithin_schnorrDirectProbGame_lt {Resource : Type*}
    (setup : ℕ → PMF F.Desc) (k m : ℕ → ℕ) {n₀ : ℕ} {r₀ : Resource}
    {Within : ℕ → Resource → F.SchnorrImpersonator → Prop} {ε : ℕ → Resource → ℝ≥0}
    (hw : Within n₀ r₀ (F.schnorrGuessingImpersonator m)) (hm : m n₀ ≤ k n₀)
    (hlt : ε n₀ r₀ < (1 / 2 : ℝ≥0) ^ k n₀) :
    ¬ Game.SuccWithin (F.schnorrDirectProbGame setup k) Within ε := by
  intro hsucc
  exact hlt.not_ge
    ((F.inv_two_pow_le_succProbability_schnorrDirectProbGame setup k m n₀ hm).trans
      (hsucc n₀ r₀ (F.schnorrGuessingImpersonator m) hw))

/-- Eavesdropping guessing adversary that discards overheard conversations and runs
`F.schnorrGuessingImpersonator m`. -/
noncomputable def schnorrGuessingEavesdropper (m : ℕ → ℕ) : F.SchnorrEavesdropAdversary where
  commit n input :=
    let (d, pk, _) := input
    (F.schnorrGuessingImpersonator m).commit n (d, pk)
  respond n input := (F.schnorrGuessingImpersonator m).respond n input

/-- `schnorrGuessingEavesdropper m` is uniform strict PPT whenever `m` is computable in
polynomial time in unary. -/
theorem isPPT_schnorrGuessingEavesdropper {m : ℕ → ℕ}
    (hm : ComputableInPolyTime m encUnary encUnary) :
    (F.schnorrGuessingEavesdropper m).IsPPT := by
  have hBase := F.isPPT_schnorrGuessingImpersonator hm
  refine ⟨?_, hBase.2⟩
  exact hBase.1.preprocess
    (prepare := fun p : ℕ × F.Desc × List Bool × List (List Bool × List Bool × List Bool) =>
      (p.1, (p.2.1, p.2.2.1)))
    (by fun_prop)

/-- Guessing lower bound in the native eavesdropping game `schnorrEavesdropProbGame`: ignoring the
`Q n` overheard transcripts, `schnorrGuessingEavesdropper m` succeeds with probability at least
`(1 / 2) ^ k n` whenever `m n ≤ k n`. -/
theorem inv_two_pow_le_succProbability_schnorrEavesdropProbGame
    (setup : ℕ → PMF F.Desc) (k Q m : ℕ → ℕ) (n : ℕ) (hm : m n ≤ k n) :
    (1 / 2 : ℝ≥0) ^ k n ≤
      Game.succProbability
        (F.schnorrEavesdropProbGame setup k Q (F.schnorrGuessingEavesdropper m) n) := by
  have heq :
      F.schnorrEavesdropProbGame setup k Q (F.schnorrGuessingEavesdropper m) n =
        F.schnorrDirectProbGame setup k (F.schnorrGuessingImpersonator m) n := by
    simp only [schnorrEavesdropProbGame, schnorrDirectProbGame, schnorrGuessingEavesdropper,
      PMF.monad_bind_eq_bind, PMF.bind_const]
  rw [heq]
  exact F.inv_two_pow_le_succProbability_schnorrDirectProbGame setup k m n hm

/-- Tightness refutation for native Schnorr eavesdropping: if
`Within n₀ r₀ (F.schnorrGuessingEavesdropper m)`, `m n₀ ≤ k n₀`, and `ε n₀ r₀ < (1 / 2) ^ k n₀`,
then `Game.SuccWithin` fails for `schnorrEavesdropProbGame setup k Q`. -/
theorem not_succWithin_schnorrEavesdropProbGame_lt {Resource : Type*}
    (setup : ℕ → PMF F.Desc) (k Q m : ℕ → ℕ) {n₀ : ℕ} {r₀ : Resource}
    {Within : ℕ → Resource → F.SchnorrEavesdropAdversary → Prop} {ε : ℕ → Resource → ℝ≥0}
    (hw : Within n₀ r₀ (F.schnorrGuessingEavesdropper m)) (hm : m n₀ ≤ k n₀)
    (hlt : ε n₀ r₀ < (1 / 2 : ℝ≥0) ^ k n₀) :
    ¬ Game.SuccWithin (F.schnorrEavesdropProbGame setup k Q) Within ε := by
  intro hsucc
  exact hlt.not_ge
    ((F.inv_two_pow_le_succProbability_schnorrEavesdropProbGame setup k Q m n₀ hm).trans
      (hsucc n₀ r₀ (F.schnorrGuessingEavesdropper m) hw))

/-- Explicit prover that guesses a fixed challenge `c₀ i` in `schnorrProbFamily` on statement
`y i` by committing `-c₀ i • y i` and answering `0`. -/
noncomputable def schnorrZeroProver
    (y : ∀ i : ℕ × F.Desc, F.Carrier i.2)
    (c₀ : ∀ i : ℕ × F.Desc, ZMod (F.order i.2)) :
    MaliciousProver (ℕ × F.Desc) where
  commit i _ := pure (F.schnorrEncoding.commitment i (-c₀ i • y i), [])
  respond i _ _ := pure (F.schnorrEncoding.response i 0)

/-- `schnorrZeroProver` convinces the honest verifier of `schnorrProbFamily` with probability at
least `1 / F.order i.2` on every statement `y i`, witnessing tightness of the `1 / q` special
soundness floor. -/
theorem le_succProbability_acceptanceGame_schnorrProb
    (y : ∀ i : ℕ × F.Desc, F.Carrier i.2)
    (c₀ : ∀ i : ℕ × F.Desc, ZMod (F.order i.2)) (i : ℕ × F.Desc) :
    1 / (F.order i.2 : ℝ≥0) ≤
      Game.succProbability
        (acceptanceGame F.schnorrProbFamily F.schnorrEncoding (F.schnorrZeroProver y c₀)
          i (y i) (PMF.uniformOfFintype (ZMod (F.order i.2)))) := by
  classical
  have hacc : (F.schnorrProbFamily i).Accepts (y i) (-c₀ i • y i) (c₀ i) 0 := by
    simp only [Accepts, schnorrProbFamily, linearProbFamily, decide_eq_true_eq,
      LinearMap.toSpanSingleton_apply, zero_smul, Function.Embedding.refl_apply, id_eq, neg_smul,
      neg_add_cancel]
  have hwin : AcceptsWord F.schnorrProbFamily F.schnorrEncoding i (y i)
      (F.schnorrEncoding.commitment i (-c₀ i • y i)) (c₀ i) (F.schnorrEncoding.response i 0) :=
    ⟨_, _, rfl, rfl, hacc⟩
  have hcard : (1 / (F.order i.2 : ℝ≥0)) =
      ((PMF.uniformOfFintype (ZMod (F.order i.2))) (c₀ i)).toNNReal := by
    rw [PMF.uniformOfFintype_apply, ZMod.card, ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast,
      one_div]
  rw [hcard, Game.succProbability, ← ENNReal.coe_le_coe,
    ENNReal.coe_toNNReal (PMF.apply_ne_top _ _), ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)]
  simp only [acceptanceGame, schnorrZeroProver, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure, ProbComp.eval_pure, PMF.pure_bind, PMF.bind_apply]
  have hdec : decide (AcceptsWord F.schnorrProbFamily F.schnorrEncoding i (y i)
      (F.schnorrEncoding.commitment i (-c₀ i • y i)) (c₀ i)
      (F.schnorrEncoding.response i 0)) = true := decide_eq_true hwin
  calc (PMF.uniformOfFintype (ZMod (F.order i.2))) (c₀ i)
      = (PMF.uniformOfFintype (ZMod (F.order i.2))) (c₀ i) *
          (PMF.pure (decide (AcceptsWord F.schnorrProbFamily F.schnorrEncoding i (y i)
            (F.schnorrEncoding.commitment i (-c₀ i • y i)) (c₀ i)
            (F.schnorrEncoding.response i 0)))) true := by
          simp only [hdec, PMF.pure_apply, ↓reduceIte, mul_one]
    _ ≤ _ := le_tsum (fun a : ZMod (F.order i.2) =>
        (PMF.uniformOfFintype (ZMod (F.order i.2))) a *
          (PMF.pure (decide (AcceptsWord F.schnorrProbFamily F.schnorrEncoding i (y i)
            (F.schnorrEncoding.commitment i (-c₀ i • y i)) a
            (F.schnorrEncoding.response i 0)))) true) (c₀ i)

/-- Tightness refutation for fair-coin Schnorr proof-of-knowledge acceptance: for
`ε n₀ r₀ < 1 / F.order (d n₀)` where `schnorrZeroProver` satisfies `Within n₀ r₀`,
`Game.SuccWithin` fails. -/
theorem not_succWithin_acceptanceGame_schnorrProb_lt {Resource : Type*}
    (d : ℕ → F.Desc) (y : ∀ i : ℕ × F.Desc, F.Carrier i.2)
    (c₀ : ∀ i : ℕ × F.Desc, ZMod (F.order i.2)) {n₀ : ℕ} {r₀ : Resource}
    {Within : ℕ → Resource → MaliciousProver (ℕ × F.Desc) → Prop} {ε : ℕ → Resource → ℝ≥0}
    (hw : Within n₀ r₀ (F.schnorrZeroProver y c₀))
    (hlt : ε n₀ r₀ < 1 / (F.order (d n₀) : ℝ≥0)) :
    ¬ Game.SuccWithin
      (fun A n => acceptanceGame F.schnorrProbFamily F.schnorrEncoding A (n, d n) (y (n, d n))
        (PMF.uniformOfFintype (ZMod (F.order (d n)))))
      Within ε := by
  intro hsucc
  exact hlt.not_ge ((F.le_succProbability_acceptanceGame_schnorrProb y c₀ (n₀, d n₀)).trans
    (hsucc n₀ r₀ (F.schnorrZeroProver y c₀) hw))

end TightnessRefutations

end Cslib.Crypto.PrimeOrderGroupFamily
