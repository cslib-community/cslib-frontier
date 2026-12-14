/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.PublicKeyCPA
public import CslibFrontier.Crypto.Computational.Encryption.StageControl
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Foundations.Data.BitString.ListParity
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.InputPrefix
import CslibFrontier.Computability.Probabilistic.Realization.OpenOracleSimulation
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Oracle.QueryBoundedSimulation
import CslibFrontier.Probability.BitString
import CslibFrontier.Probability.BitString.Parity
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete Security, Clocked Oracle Reductions, and Separations for Public-Key CPA

Complements `CslibFrontier/Crypto/Computational/Encryption/PublicKeyCPA.lean` with exact
finite-parameter advantage identities, zero-query embeddings and oracle elimination, explicit
clocked `MultiTapePTM.runOracle` finite-control transfers (`StageControlProfile`), deterministic
`1`-query CPA-oracle breaks, and a sharp `3 * n + 1`-step eavesdropper-vs-oracle separation
([KatzLindell2020], Definition 3.21 and Section 12.2.1, Proposition 12.3, pp. 405–406;
[BonehShoup2023], Sections 11.2–11.3.1, pp. 436–439).

## Model and scope (`#4088`, `#5285`)

* **Typed and word exactness:** `PKE.advantage_cpaOracleExperiment_eq`,
  `Encryption.advantage_cpaOracleGameOn_eq_gameOn`, and
  `Encryption.advantage_cpaOracleGameOn_eq_cpaOracleExperiment` transfer exact distinguishing
  advantage with factor `1` (`0` query/statistical slack).
* **Zero-query symmetries:** `WordAdversary.toWordCPAAdversary` embeds any `WordAdversary` into a
  `0`-query `WordCPAAdversary` with no efficiency assumptions on `encrypt`; conversely,
  `WordCPAAdversary.toPureAdversary` eliminates the encryption oracle for every `0`-query CPA
  adversary, yielding unconditional unbounded concrete transfer
  (`cpaOracleGameOn_indistinguishableWithin_unbounded`) even for uncomputable `encrypt`.
* **Clocked finite-control reductions (`runOracle`):** `clockedCPAToWordAdversary` runs two explicit
  `MultiTapePTM` witnesses under polynomial-time clocks `(clockChoose, clockGuess)` against
  `encryptionOracle` using `OpenOracleSimulation.isOraclePPTOn_run`, extracting an
  `n`-independent `WithinStageControl encBits` profile
  (`exists_withinStageControl_clockedCPAToWordAdversary`,
  `exists_uniform_wordAdversary_of_computesOracleInTime`) and bounding `cpaOracleGameOn` advantage
  without caller-supplied admissibility wrappers.
* **Concrete `1`-query deterministic break and step-threshold separation:** `detCPAOracleAdversary`
  makes `0` queries in `choose` and `1` query in `guess`, breaks every deterministic scheme with
  exact advantage `1`, and breaks `parityMaskEncrypt` with `choose` runtime `10` steps while every
  eavesdropper whose `choose` runs in at most `3 * n + 1` steps has exact advantage `0` (even
  with an unbounded `guess` stage).

## Main definitions

* `Cslib.Crypto.Encryption.WordAdversary.toWordCPAAdversary`,
  `Cslib.Crypto.Encryption.WordCPAAdversary.toPureAdversary`: zero-query eavesdropper-to-CPA
  embedding and oracle-free projection.
* `Cslib.Crypto.Encryption.clockedCPAToWordAdversary`: explicit clocked eavesdropper simulating
  two `MultiTapePTM` stages against `encryptionOracle`.
* `Cslib.Crypto.PKE.detOracleAdversary`, `Cslib.Crypto.Encryption.detCPAOracleAdversary`:
  `1`-query typed and universal word CPA-oracle attackers against deterministic encryption.
* `Cslib.Crypto.Encryption.parityMaskKeyGen`, `Cslib.Crypto.Encryption.parityMaskEncrypt`,
  `Cslib.Crypto.Encryption.parityMaskDecrypt`: bit-message-correct PKE scheme separating
  `≤ (3 * n + 1)`-step eavesdroppers (`= 0`) from constant-`choose` `1`-query CPA-oracle attackers
  (`= 1`).

## Main results

* `Cslib.Crypto.PKE.advantage_cpaOracleExperiment_eq`,
  `Cslib.Crypto.Encryption.advantage_cpaOracleGameOn_eq_gameOn`,
  `Cslib.Crypto.Encryption.advantage_cpaOracleGameOn_eq_cpaOracleExperiment`: lossless concrete
  advantage identities.
* `Cslib.Crypto.Encryption.eval_cpaOracleGameOn_toWordCPAAdversary`,
  `Cslib.Crypto.Encryption.wordINDCPAOracleOn_implies_indcpaOn`,
  `Cslib.Crypto.Encryption.eval_cpaOracleGameOn_eq_gameOn_toPureAdversary`,
  `Cslib.Crypto.Encryption.cpaOracleGameOn_indistinguishableWithin_unbounded`: zero-query bridges
  and unbounded concrete transfer.
* `Cslib.Crypto.Encryption.isPPT_clockedCPAToWordAdversary`,
  `Cslib.Crypto.Encryption.exists_withinStageControl_clockedCPAToWordAdversary`,
  `Cslib.Crypto.Encryption.advantage_cpaOracleGameOn_le_of_runOracle`,
  `Cslib.Crypto.Encryption.exists_uniform_wordAdversary_of_computesOracleInTime`,
  `Cslib.Crypto.Encryption.indcpaOn_of_withinStageControl`,
  `Cslib.Crypto.Encryption.wordINDCPAOracleOn_of_eavesdrop_controlWithin`,
  `Cslib.Crypto.Encryption.wordINDCPAOracle_of_eavesdrop_controlWithin`: concrete clocked
  reductions and asymptotic recovery.
* `Cslib.Crypto.PKE.advantage_cpaOracleExperiment_detOracleAdversary`,
  `Cslib.Crypto.Encryption.advantage_cpaOracleGameOn_detCPAOracleAdversary`,
  `Cslib.Crypto.Encryption.not_wordINDCPAOracleOn_of_deterministic`,
  `Cslib.Crypto.Encryption.advantage_game_parityMask_eq_zero_of_steps_le`,
  `Cslib.Crypto.Encryption.advantage_cpaOracleGameOn_parityMask_detCPAOracleAdversary`,
  `Cslib.Crypto.Encryption.not_wordINDCPAOracle_parityMask`: `1`-query deterministic breaks and
  exact `0`-vs-`1` eavesdropper-vs-oracle separation.

## References

* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*, 3rd ed.][KatzLindell2020],
  Definition 3.21 and Section 12.2.1 (Definition 12.2 and Proposition 12.3, pp. 405–406).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 11.2 (Attack Game 11.1, pp. 436–437) and Section 11.3.1 (pp. 438–439).
-/

public section

namespace Cslib.Crypto.PKE

variable {PK SK M C σ : Type}

/-- Exact `0`-loss typed advantage equality between `E.cpaOracleExperiment valid A` and
`E.cpaExperiment valid (A.toTwoStage E)` ([KatzLindell2020], Proposition 12.3, typed form). -/
theorem advantage_cpaOracleExperiment_eq (E : PKE PK SK M C) (valid : PK → M → M → Bool)
    (A : CPAOracleAdversary PK M C σ) :
    Experiment.advantage (E.cpaOracleExperiment valid A false)
        (E.cpaOracleExperiment valid A true) =
      Experiment.advantage (E.cpaExperiment valid (A.toTwoStage E) false)
        (E.cpaExperiment valid (A.toTwoStage E) true) := by
  rw [cpaOracleExperiment_eq_cpaExperiment E valid A false,
    cpaOracleExperiment_eq_cpaExperiment E valid A true]

/-- A `1`-query typed CPA-oracle adversary breaking deterministic encryption of `m₀`: `choose`
makes `0` oracle queries (`()`) and `guess` queries `m₀` on the encryption oracle (`1` query) and
outputs `c != c₀` ([BonehShoup2023], Section 11.3.1, pp. 438–439). -/
@[expose] def detOracleAdversary [BEq C] (m₀ m₁ : M) : CPAOracleAdversary PK M C Unit where
  choose _ := pure (⟨m₀, m₁⟩, ())
  guess _ c := do
    let c₀ ← ProbOracleComp.query m₀
    return c != c₀

/-- In experiment `false`, `detOracleAdversary m₀ m₁` outputs `false` with probability `1`
whenever `E.encrypt keys.1 m₀` is deterministic on supported key pairs. -/
theorem eval_cpaOracleExperiment_detOracleAdversary_false [BEq C] [LawfulBEq C]
    (E : PKE PK SK M C) (valid : PK → M → M → Bool) {m₀ m₁ : M}
    (hdet : ∀ keys ∈ (ProbComp.eval E.keyGen).support,
      ∃ c, ProbComp.eval (E.encrypt keys.1 m₀) = PMF.pure c) :
    ProbComp.eval (E.cpaOracleExperiment valid (detOracleAdversary m₀ m₁) false) =
      PMF.pure false := by
  simp only [cpaOracleExperiment, detOracleAdversary, ProbOracleComp.run_pure,
    ProbOracleComp.run_bind, ProbOracleComp.run_query, ProbComp.eval_bind]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun keys hkeys => ?_
  obtain ⟨c, hc⟩ := hdet keys hkeys
  by_cases hv : valid keys.1 m₀ m₁ = true <;> simp [hv, hc]

/-- In experiment `true`, `detOracleAdversary m₀ m₁` outputs `true` with probability `1` whenever
`(m₀, m₁)` is admissible and the ciphertext supports of `m₀` and `m₁` are disjoint. -/
theorem eval_cpaOracleExperiment_detOracleAdversary_true [BEq C] [LawfulBEq C]
    (E : PKE PK SK M C) (valid : PK → M → M → Bool) {m₀ m₁ : M}
    (hvalid : ∀ keys ∈ (ProbComp.eval E.keyGen).support, valid keys.1 m₀ m₁ = true)
    (hne : ∀ keys ∈ (ProbComp.eval E.keyGen).support,
      ∀ c₁ ∈ (ProbComp.eval (E.encrypt keys.1 m₁)).support,
        c₁ ∉ (ProbComp.eval (E.encrypt keys.1 m₀)).support) :
    ProbComp.eval (E.cpaOracleExperiment valid (detOracleAdversary m₀ m₁) true) =
      PMF.pure true := by
  simp only [cpaOracleExperiment, detOracleAdversary, ProbOracleComp.run_pure,
    ProbOracleComp.run_bind, ProbOracleComp.run_query, ProbComp.eval_bind, pure_bind]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun keys hkeys => ?_
  simp only [hvalid keys hkeys, ↓reduceIte, MessagePair.select_true, ProbComp.eval_bind,
    ProbComp.eval_pure]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun c₁ hc₁ => ?_
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun c₀ hc₀ => ?_
  have hneq : c₁ ≠ c₀ := fun h => hne keys hkeys c₁ hc₁ (h ▸ hc₀)
  simp [bne_iff_ne.mpr hneq]

/-- `detOracleAdversary m₀ m₁` achieves `cpaOracleExperiment` advantage `1` with `1` oracle query
against deterministic encryption of `m₀`. -/
theorem advantage_cpaOracleExperiment_detOracleAdversary [BEq C] [LawfulBEq C]
    (E : PKE PK SK M C) (valid : PK → M → M → Bool) {m₀ m₁ : M}
    (hvalid : ∀ keys ∈ (ProbComp.eval E.keyGen).support, valid keys.1 m₀ m₁ = true)
    (hdet : ∀ keys ∈ (ProbComp.eval E.keyGen).support,
      ∃ c, ProbComp.eval (E.encrypt keys.1 m₀) = PMF.pure c)
    (hne : ∀ keys ∈ (ProbComp.eval E.keyGen).support,
      ∀ c₁ ∈ (ProbComp.eval (E.encrypt keys.1 m₁)).support,
        c₁ ∉ (ProbComp.eval (E.encrypt keys.1 m₀)).support) :
    Experiment.advantage (E.cpaOracleExperiment valid (detOracleAdversary m₀ m₁) false)
        (E.cpaOracleExperiment valid (detOracleAdversary m₀ m₁) true) = 1 := by
  rw [Experiment.advantage, eval_cpaOracleExperiment_detOracleAdversary_false E valid hdet,
    eval_cpaOracleExperiment_detOracleAdversary_true E valid hvalid hne]
  simp [Game.advantage, Game.succProbability]

end Cslib.Crypto.PKE

namespace Cslib.Crypto.Encryption

open Probability Probability.ControlTime _root_.Turing _root_.Turing.MultiTapeTM
  _root_.Turing.MultiTapePTM
open scoped NNReal

/-! ### 1. Word-Level Exact Advantage Identities and Unbounded Transfer -/

/-- Exact `0`-loss word-level advantage identity between `cpaOracleGameOn` and
`gameOn ... (adversary.toAdversary encrypt)`. -/
theorem advantage_cpaOracleGameOn_eq_gameOn
    (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (adversary : WordCPAAdversary) (n : ℕ) :
    Game.advantage
        (ProbComp.eval (cpaOracleGameOn valid keyGen encrypt adversary false n))
        (ProbComp.eval (cpaOracleGameOn valid keyGen encrypt adversary true n)) =
      Game.advantage
        (ProbComp.eval (gameOn valid keyGen encrypt (adversary.toAdversary encrypt) false n))
        (ProbComp.eval (gameOn valid keyGen encrypt (adversary.toAdversary encrypt) true n)) := by
  rw [← WordCPAAdversary.eval_gameOn_toAdversary valid keyGen encrypt adversary false n,
    ← WordCPAAdversary.eval_gameOn_toAdversary valid keyGen encrypt adversary true n]

/-- Exact equality between word-level `cpaOracleGameOn` advantage at parameter `n` and typed
`PKE.cpaOracleExperiment` advantage for `adversary.toCPAOracleAdversary n`. -/
theorem advantage_cpaOracleGameOn_eq_cpaOracleExperiment
    (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (decrypt : List Bool → List Bool → Option (List Bool))
    (adversary : WordCPAAdversary) (n : ℕ) :
    Game.advantage
        (ProbComp.eval (cpaOracleGameOn valid keyGen encrypt adversary false n))
        (ProbComp.eval (cpaOracleGameOn valid keyGen encrypt adversary true n)) =
      Experiment.advantage
        ((PKE.mk (keyGen n) (encrypt n) decrypt).cpaOracleExperiment (valid n)
          (adversary.toCPAOracleAdversary n) false)
        ((PKE.mk (keyGen n) (encrypt n) decrypt).cpaOracleExperiment (valid n)
          (adversary.toCPAOracleAdversary n) true) := by
  rw [cpaOracleGameOn_eq_cpaOracleExperiment valid keyGen encrypt decrypt adversary false n,
    cpaOracleGameOn_eq_cpaOracleExperiment valid keyGen encrypt decrypt adversary true n]

/-- Unconditional concrete transfer for information-theoretic / computationally unbounded schemes:
an arbitrary-adversary eavesdropping bound `ε` on `gameOn` transfers with factor `1` to every
`WordCPAAdversary`, with no efficiency premise on `encrypt`. -/
theorem cpaOracleGameOn_indistinguishableWithin_unbounded
    (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool))
    {ε : ℕ → Unit → ℝ≥0}
    (hE : Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (gameOn valid keyGen encrypt A false n))
      (fun A n => ProbComp.eval (gameOn valid keyGen encrypt A true n))
      (fun _ (_ : Unit) _ => True) ε) :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (cpaOracleGameOn valid keyGen encrypt A false n))
      (fun A n => ProbComp.eval (cpaOracleGameOn valid keyGen encrypt A true n))
      (fun _ (_ : Unit) _ => True) ε := by
  intro n _ A _
  rw [advantage_cpaOracleGameOn_eq_gameOn]
  exact hE n () (A.toAdversary encrypt) trivial

/-! ### 2. Zero-Query Embedding and Oracle Elimination -/

/-- Embed any eavesdropping `WordAdversary` into a `0`-query `WordCPAAdversary` via
`ProbOracleComp.sample`. -/
@[expose] def WordAdversary.toWordCPAAdversary (adversary : WordAdversary) :
    WordCPAAdversary where
  choose n pk := ProbOracleComp.sample (adversary.choose n pk)
  guess n st ct := ProbOracleComp.sample (adversary.guess n st ct)

/-- Both stages of `adversary.toWordCPAAdversary` issue `0` oracle queries on every input. -/
theorem isQueryBounded_toWordCPAAdversary (adversary : WordAdversary) (n : ℕ)
    (pk st ct : List Bool) :
    (adversary.toWordCPAAdversary.choose n pk).IsQueryBounded 0 ∧
      (adversary.toWordCPAAdversary.guess n st ct).IsQueryBounded 0 :=
  ⟨ProbOracleComp.IsQueryBounded.sample _, ProbOracleComp.IsQueryBounded.sample _⟩

/-- Embedding a uniform strict-PPT `WordAdversary` via `toWordCPAAdversary` preserves PPT. -/
theorem WordAdversary.isPPT_toWordCPAAdversary {adversary : WordAdversary}
    (h : adversary.IsPPT) : adversary.toWordCPAAdversary.IsPPT where
  choose := h.choose.on.isOraclePPTOn
  guess := h.guess.isOraclePPTOn

/-- Evaluating `cpaOracleGameOn` on `adversary.toWordCPAAdversary` gives the exact same output
distribution as `gameOn` on `adversary`, regardless of `encrypt`. -/
theorem eval_cpaOracleGameOn_toWordCPAAdversary
    (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (adversary : WordAdversary) (bit : Bool) (n : ℕ) :
    ProbComp.eval (cpaOracleGameOn valid keyGen encrypt adversary.toWordCPAAdversary bit n) =
      ProbComp.eval (gameOn valid keyGen encrypt adversary bit n) := by
  simp only [cpaOracleGameOn, gameOn, WordAdversary.toWordCPAAdversary, runWithEncryption_eq_run,
    ProbOracleComp.simulate_sample, ProbOracleComp.run_sample, ProbComp.eval_bind]

/-- Concrete advantage preservation for `WordAdversary.toWordCPAAdversary`. -/
theorem advantage_cpaOracleGameOn_toWordCPAAdversary
    (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (adversary : WordAdversary) (n : ℕ) :
    Game.advantage
        (ProbComp.eval
          (cpaOracleGameOn valid keyGen encrypt adversary.toWordCPAAdversary false n))
        (ProbComp.eval
          (cpaOracleGameOn valid keyGen encrypt adversary.toWordCPAAdversary true n)) =
      Game.advantage
        (ProbComp.eval (gameOn valid keyGen encrypt adversary false n))
        (ProbComp.eval (gameOn valid keyGen encrypt adversary true n)) := by
  rw [eval_cpaOracleGameOn_toWordCPAAdversary valid keyGen encrypt adversary false n,
    eval_cpaOracleGameOn_toWordCPAAdversary valid keyGen encrypt adversary true n]

/-- Converse of Proposition 12.3: chosen-plaintext oracle security implies eavesdropping security
with no efficiency premise on `encrypt`. -/
theorem wordINDCPAOracleOn_implies_indcpaOn
    {valid : ℕ → List Bool → List Bool → List Bool → Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    (h : WordINDCPAOracleOn valid keyGen encrypt) :
    INDCPAOn valid encBits keyGen encrypt := by
  intro adversary hadv
  simpa only [eval_cpaOracleGameOn_toWordCPAAdversary] using
    h (WordAdversary.toWordCPAAdversary adversary) (WordAdversary.isPPT_toWordCPAAdversary hadv)

/-- Project any `WordCPAAdversary` to an oracle-free `WordAdversary` by supplying the dummy
constant oracle `fun _ _ _ => pure []`, independent of `encrypt`. -/
@[expose] noncomputable def WordCPAAdversary.toPureAdversary
    (adversary : WordCPAAdversary) : WordAdversary where
  choose n pk := runWithEncryption (fun _ _ _ => pure []) n pk (adversary.choose n pk)
  guess n st ct := runWithEncryption (fun _ _ _ => pure []) n [] (adversary.guess n st ct)

/-- Stateful `ProbOracleComp.runWith` view of `runWithEncryption`. -/
private theorem eval_runWithEncryption_eq_map_fst {α : Type}
    (encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (n : ℕ) (pk : List Bool) (program : FunctionOracleComp Unit α) :
    ProbComp.eval (runWithEncryption encrypt n pk program) =
      (ProbOracleComp.runWith (fun q (s : Unit) => ((·, s) <$> ProbComp.eval (encrypt n pk q.2)))
        program ()).map Prod.fst := by
  simp only [runWithEncryption, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbOracleComp.eval_run_interpret_eq_runWith, encryptionOracle]
  rfl

/-- Any `0`-query oracle program runs identically under `runWithEncryption` across arbitrary
encryption algorithms and public keys. -/
theorem eval_runWithEncryption_eq_of_isQueryBounded_zero {α : Type}
    (encrypt₁ encrypt₂ : ℕ → List Bool → List Bool → ProbComp (List Bool))
    {n₁ n₂ : ℕ} {pk₁ pk₂ : List Bool} {program : FunctionOracleComp Unit α}
    (hq : program.IsQueryBounded 0) :
    ProbComp.eval (runWithEncryption encrypt₁ n₁ pk₁ program) =
      ProbComp.eval (runWithEncryption encrypt₂ n₂ pk₂ program) := by
  rw [eval_runWithEncryption_eq_map_fst, eval_runWithEncryption_eq_map_fst]
  exact ProbOracleComp.map_fst_runWith_of_isQueryBounded_zero _ _ hq () ()

/-- A `0`-query `WordCPAAdversary` plays `cpaOracleGameOn` identically to its oracle-free
projection `adversary.toPureAdversary`, independent of `encrypt`. -/
theorem eval_cpaOracleGameOn_eq_gameOn_toPureAdversary
    (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (adversary : WordCPAAdversary) (bit : Bool) (n : ℕ)
    (hc : ∀ pk, (adversary.choose n pk).IsQueryBounded 0)
    (hg : ∀ st ct, (adversary.guess n st ct).IsQueryBounded 0) :
    ProbComp.eval (cpaOracleGameOn valid keyGen encrypt adversary bit n) =
      ProbComp.eval (gameOn valid keyGen encrypt adversary.toPureAdversary bit n) := by
  simp only [cpaOracleGameOn, gameOn, WordCPAAdversary.toPureAdversary, ProbComp.eval_bind]
  refine congrArg (PMF.bind _) (funext fun keys => ?_)
  rw [eval_runWithEncryption_eq_of_isQueryBounded_zero encrypt (fun _ _ _ => pure []) (hc keys.1)]
  refine congrArg (PMF.bind _) (funext fun choice => ?_)
  by_cases hv : valid n keys.1 choice.msg₀ choice.msg₁ = true
  · simp only [hv, ↓reduceIte, ProbComp.eval_bind]
    refine congrArg (PMF.bind _) (funext fun ct => ?_)
    exact eval_runWithEncryption_eq_of_isQueryBounded_zero encrypt (fun _ _ _ => pure [])
      (hg choice.state ct)
  · simp [hv]

/-! ### 3. Explicit Clocked Oracle Reduction and Finite-Control Transfer -/

/-- Total polynomial-time decoder for `encChoiceOut encBits : ChoiceOut (List Bool) ↪ List Bool`. -/
private def decChoiceOut : Decoder (encChoiceOut encBits) :=
  (Decoder.pair (Decoder.pair Decoder.bits Decoder.bits) Decoder.bits).map
    (fun p => ⟨⟨p.1.1, p.1.2⟩, p.2⟩)
    (fun c => ((c.msg₀, c.msg₁), c.state))
    (fun _ => rfl)
    (fun _ => rfl)

/-- Total polynomial-time decoder for
`encProd encBits encBits : (List Bool × List Bool) ↪ List Bool`. -/
private def decPKState : Decoder (encProd encBits encBits) :=
  Decoder.pair Decoder.bits Decoder.bits

/-- Explicit clocked eavesdropping `WordAdversary` running two `MultiTapePTM` stages against
`encryptionOracle encrypt` up to step budgets `(clockChoose, clockGuess)` and decoding via
`decChoiceOut` / `decPKState` / `Decoder.bool`. -/
noncomputable def clockedCPAToWordAdversary
    (encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool))
    {kC kG : ℕ} {ControlC ControlG : Type}
    (machineChoose : MultiTapePTM kC Bool ControlC Unit)
    (machineGuess : MultiTapePTM kG Bool ControlG Unit)
    (clockChoose : ℕ → List Bool → ℕ)
    (clockGuess : ℕ → List Bool → List Bool → ℕ) : WordAdversary where
  choose n pk := do
    let raw ← runWithEncryption encrypt n pk
      (machineChoose.runOracle (clockChoose n pk) (encProd encUnary encBits (n, pk)))
    let choice := decChoiceOut.decode raw
    return ⟨choice.toMessagePair, encProd encBits encBits (pk, choice.state)⟩
  guess n state ciphertext := do
    let pkState := decPKState.decode state
    let raw ← runWithEncryption encrypt n pkState.1
      (machineGuess.runOracle (clockGuess n pkState.2 ciphertext)
        (encGuessInput (n, pkState.2, ciphertext)))
    return Decoder.bool.decode raw

private theorem isPPTOn_runWithEncryption_runOracle
    {Caller : Type} {input : Caller ↪ List Bool}
    {encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    {kTM : ℕ} {Control : Type} [Finite Control]
    (machine : MultiTapePTM kTM Bool Control Unit)
    {param : Caller → ℕ} {pk : Caller → List Bool}
    {word : Caller → List Bool} {count : Caller → ℕ}
    (hencrypt : IsPPTOn encEncryptInput encBits (fun p => encrypt p.1 p.2.1 p.2.2))
    (hparam : ComputableInPolyTime param input encUnary)
    (hpk : ComputableInPolyTime pk input encBits)
    (hword : ComputableInPolyTime word input encBits)
    (hcount : ComputableInPolyTime count input encUnary) :
    IsPPTOn input encBits (fun a =>
      runWithEncryption encrypt (param a) (pk a) (machine.runOracle (count a) (word a))) := by
  obtain ⟨tE, htE, hcompE⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hencrypt
  obtain ⟨cE, dE, hcE⟩ := htE.exists_le
  have henc_in : ComputableInPolyTime (fun a => (param a, pk a)) input
      (encProd encUnary encBits) := hparam.prod hpk
  obtain ⟨cP, dP, hcP⟩ := henc_in.polyBounded_length.exists_le
  let resPoly (L : ℕ) : ℕ := cE * (2 * (cP + 1) * (L + 1) ^ (max 1 dP) + L + 5) ^ dE
  have hresPoly : PolynomiallyBounded resPoly := by dsimp only [resPoly]; fun_prop
  have hhandler : IsOraclePPTOn (Operation := Empty)
      (encProd input (encProd (encProd (encFinEnum Unit) encBits) (encFinEnum Unit)))
      (encProd encBits (encFinEnum Unit))
      (fun ⟨a, req, s⟩ =>
        ProbOracleComp.sample (encryptionOracle encrypt (param a) (pk a) req s)) := by
    have _ := hparam
    have _ := hpk
    have hcl : IsPPTOn
        (encProd input (encProd (encProd (encFinEnum Unit) encBits) (encFinEnum Unit)))
        (encProd encBits (encFinEnum Unit))
        (fun p : Caller × (Unit × List Bool) × Unit =>
          encryptionOracle encrypt (param p.1) (pk p.1) p.2.1 p.2.2) := by
      realize_ppt [encryptionOracle]
    exact hcl.isOraclePPTOn
  have hpreserve : ∀ a req (s : Unit), True →
      ∀ res ∈ OracleComp.support
        (@ProbOracleComp.sample (Empty × List Bool) (List Bool × Unit) (fun _ => List Bool)
          (encryptionOracle encrypt (param a) (pk a) req s)),
        True ∧ res.1.length ≤ resPoly ((input a).length + req.2.length) ∧
        (encFinEnum Unit res.2).length ≤ (encFinEnum Unit s).length +
          resPoly ((input a).length + req.2.length) := by
    rintro a req ⟨⟩ _ ⟨ct, ⟨⟩⟩ hres
    rw [ProbOracleComp.support_sample] at hres
    simp only [encryptionOracle, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Prod.mk.injEq] at hres
    obtain ⟨ct', hct', rfl, _⟩ := hres
    have hct_len : ct.length ≤ cE * ((encEncryptInput (param a, pk a, req.2)).length + 1) ^ dE :=
      (hcompE.length_le (param a, pk a, req.2) hct').trans (hcE _)
    have hp_len : (encProd encUnary encBits (param a, pk a)).length ≤
        cP * ((input a).length + 1) ^ dP := hcP a
    have h1 : (encUnary (param a)).length + (pk a).length ≤
        (cP + 1) * ((input a).length + req.2.length + 1) ^ (max 1 dP) := by
      have hlen_p : (encUnary (param a)).length + (pk a).length ≤
          (encProd encUnary encBits (param a, pk a)).length := by enc_len
      calc
        (encUnary (param a)).length + (pk a).length
            ≤ cP * ((input a).length + 1) ^ dP := hlen_p.trans hp_len
        _ ≤ (cP + 1) * ((input a).length + req.2.length + 1) ^ (max 1 dP) :=
          Nat.mul_le_mul (Nat.le_succ cP)
            ((Nat.pow_le_pow_left (by omega) dP).trans
              (Nat.pow_le_pow_right (by omega) (le_max_right 1 dP)))
    have hin_le : (encEncryptInput (param a, pk a, req.2)).length + 1 ≤
        2 * (cP + 1) * ((input a).length + req.2.length + 1) ^ (max 1 dP) +
          ((input a).length + req.2.length) + 5 := by
      have hlen_in : (encEncryptInput (param a, pk a, req.2)).length ≤
          2 * (encUnary (param a)).length + 2 * (pk a).length + req.2.length + 4 := by
        dsimp only [encEncryptInput]
        enc_len
      nlinarith
    have hfin : ct.length ≤ resPoly ((input a).length + req.2.length) :=
      hct_len.trans (Nat.mul_le_mul_left cE (Nat.pow_le_pow_left hin_le dE))
    exact ⟨trivial, hfin, Nat.le_add_right _ _⟩
  have hloop := ((OpenOracleSimulation.isOraclePPTOn_run (External := Empty)
    (handler := fun a req s =>
      ProbOracleComp.sample (encryptionOracle encrypt (param a) (pk a) req s))
    machine hword hcount hhandler (ComputableInPolyTime.const ()) (fun _ _ => True)
    (fun _ => trivial) hresPoly hpreserve).congr
    fun _ _ _ _ => by rw [ProbOracleComp.sample_run_interpret]).isPPTOn
  realize_ppt [runWithEncryption]

/-- `clockedCPAToWordAdversary` is uniformly strict PPT when honest encryption is uniform strict
PPT and the two step clocks are polynomial-time computable. -/
theorem isPPT_clockedCPAToWordAdversary
    {encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    {kC kG : ℕ} {ControlC ControlG : Type} [Finite ControlC] [Finite ControlG]
    (machineChoose : MultiTapePTM kC Bool ControlC Unit)
    (machineGuess : MultiTapePTM kG Bool ControlG Unit)
    {clockChoose : ℕ → List Bool → ℕ}
    {clockGuess : ℕ → List Bool → List Bool → ℕ}
    (hencrypt : IsPPTOn encEncryptInput encBits (fun p => encrypt p.1 p.2.1 p.2.2))
    (hclockC : ComputableInPolyTime (fun p : ℕ × List Bool => clockChoose p.1 p.2)
      (encProd encUnary encBits) encUnary)
    (hclockG : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => clockGuess p.1 p.2.1 p.2.2)
      encGuessInput encUnary) :
    (clockedCPAToWordAdversary encrypt machineChoose machineGuess
      clockChoose clockGuess).IsPPT := by
  have hcRun : IsPPTOn (encProd encUnary encBits) encBits (fun p : ℕ × List Bool =>
      runWithEncryption encrypt p.1 p.2
        (machineChoose.runOracle (clockChoose p.1 p.2) (encProd encUnary encBits p))) :=
    isPPTOn_runWithEncryption_runOracle machineChoose hencrypt (by fun_prop) (by fun_prop)
      (ComputableInPolyTime.of_enc_eq (ComputableInPolyTime.id' (encIn := encProd encUnary encBits))
        fun _ => rfl)
      hclockC
  have _ := decPKState.computableInPolyTime
  have hgMap : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => (p.1, (decPKState.decode p.2.1).2, p.2.2))
      encGuessInput encGuessInput := by
    fun_prop
  have hgRun : IsPPTOn encGuessInput encBits (fun p : ℕ × List Bool × List Bool =>
      runWithEncryption encrypt p.1 (decPKState.decode p.2.1).1
        (machineGuess.runOracle (clockGuess p.1 (decPKState.decode p.2.1).2 p.2.2)
          (encGuessInput (p.1, (decPKState.decode p.2.1).2, p.2.2)))) :=
    isPPTOn_runWithEncryption_runOracle machineGuess hencrypt (by fun_prop) (by fun_prop)
      (ComputableInPolyTime.of_enc_eq hgMap fun _ => rfl)
      (hclockG.comp hgMap)
  have _ := decChoiceOut.computableInPolyTime
  have _ := Decoder.bool.computableInPolyTime
  refine ⟨?_, ?_⟩
  · change IsPPTOn (encProd encUnary encBits) (encChoiceOut encBits) _
    realize_ppt [clockedCPAToWordAdversary]
  · realize_ppt [clockedCPAToWordAdversary]

/-- Finite-control `WithinStageControl` extraction for `clockedCPAToWordAdversary`, producing a
fixed `n`-independent `StageControlProfile` `B` with polynomially bounded stage profiles. -/
theorem exists_withinStageControl_clockedCPAToWordAdversary
    {encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    {kC kG : ℕ} {ControlC ControlG : Type} [Finite ControlC] [Finite ControlG]
    (machineChoose : MultiTapePTM kC Bool ControlC Unit)
    (machineGuess : MultiTapePTM kG Bool ControlG Unit)
    {clockChoose : ℕ → List Bool → ℕ}
    {clockGuess : ℕ → List Bool → List Bool → ℕ}
    (hencrypt : IsPPTOn encEncryptInput encBits (fun p => encrypt p.1 p.2.1 p.2.2))
    (hclockC : ComputableInPolyTime (fun p : ℕ × List Bool => clockChoose p.1 p.2)
      (encProd encUnary encBits) encUnary)
    (hclockG : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => clockGuess p.1 p.2.1 p.2.2)
      encGuessInput encUnary) :
    ∃ B : StageControlProfile,
      PolynomiallyBounded B.choose.profile ∧ PolynomiallyBounded B.guess.profile ∧
      ∀ n, WithinStageControl encBits n B
        (clockedCPAToWordAdversary encrypt machineChoose machineGuess clockChoose clockGuess) :=
  (isPPT_clockedCPAToWordAdversary machineChoose machineGuess hencrypt hclockC
    hclockG).exists_withinStageControl

private theorem eval_runWithEncryption_runOracle_eq {α : Type}
    (encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool)) (n : ℕ) (pk : List Bool)
    {encOut : α ↪ List Bool} (dec : Decoder encOut)
    {kTM : ℕ} {Control : Type} (machine : MultiTapePTM kTM Bool Control Unit)
    (clock T : ℕ) (word : List Bool) (prog : FunctionOracleComp Unit α)
    (hT : ∀ (State : Type) (oracle : Unit × List Bool → StateT State PMF (List Bool)) (s : State),
      ProbOracleComp.runWith oracle (encOut <$> prog) s =
        ProbOracleComp.runWith oracle (machine.runOracle T word) s ∧
      ∀ final ∈ (ProbOracleComp.runWith oracle
          (machine.runOracleConfigFrom T (machine.initialConfig word)) s).support,
        final.1.tapes.state = none)
    (hle : T ≤ clock) :
    ProbComp.eval (dec.decode <$> runWithEncryption encrypt n pk
        (machine.runOracle clock word)) =
      ProbComp.eval (runWithEncryption encrypt n pk prog) := by
  let oracle : Unit × List Bool → StateT Unit PMF (List Bool) :=
    fun q s => (·, s) <$> ProbComp.eval (encrypt n pk q.2)
  obtain ⟨hlaw, hhalt⟩ := hT Unit oracle ()
  have hpad : ProbOracleComp.runWith oracle (machine.runOracle clock word) () =
      ProbOracleComp.runWith oracle (machine.runOracle T word) () := by
    rw [MultiTapePTM.runOracle_eq_map, MultiTapePTM.runOracle_eq_map,
      ProbOracleComp.runWith_map, ProbOracleComp.runWith_map,
      MultiTapePTM.run_interpret_runOracleConfigFrom_eq_of_halted machine oracle _ hle () hhalt]
  rw [ProbComp.eval_map, eval_runWithEncryption_eq_map_fst,
    eval_runWithEncryption_eq_map_fst, PMF.map_comp, hpad, ← hlaw,
    ProbOracleComp.runWith_map, PMF.map_comp]
  change (ProbOracleComp.runWith oracle prog ()).map (fun x => dec.decode (encOut x.1)) =
    (ProbOracleComp.runWith oracle prog ()).map Prod.fst
  congr 1 with x
  exact dec.decode_enc x.1

/-- Exact distributional agreement between `gameOn ... (clockedCPAToWordAdversary ...)` and
`cpaOracleGameOn ... adversary` whenever `(machineChoose, machineGuess)` realize `adversary`
within `(clockChoose, clockGuess)` at security parameter `n`. -/
theorem eval_gameOn_clockedCPAToWordAdversary
    (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool))
    {kC kG : ℕ} {ControlC ControlG : Type}
    (machineChoose : MultiTapePTM kC Bool ControlC Unit)
    (machineGuess : MultiTapePTM kG Bool ControlG Unit)
    (clockChoose : ℕ → List Bool → ℕ)
    (clockGuess : ℕ → List Bool → List Bool → ℕ)
    (adversary : WordCPAAdversary)
    (tChoose : List Bool → ℕ) (tGuess : List Bool → List Bool → ℕ) (bit : Bool) (n : ℕ)
    (hrunC : ∀ pk (State : Type)
      (oracle : Unit × List Bool → StateT State PMF (List Bool)) (s : State),
      ProbOracleComp.runWith oracle (encChoiceOut encBits <$> adversary.choose n pk) s =
        ProbOracleComp.runWith oracle
          (machineChoose.runOracle (tChoose pk) (encProd encUnary encBits (n, pk))) s ∧
      ∀ final ∈ (ProbOracleComp.runWith oracle
          (machineChoose.runOracleConfigFrom (tChoose pk)
            (machineChoose.initialConfig (encProd encUnary encBits (n, pk)))) s).support,
        final.1.tapes.state = none)
    (hleC : ∀ pk, tChoose pk ≤ clockChoose n pk)
    (hrunG : ∀ st ct (State : Type)
      (oracle : Unit × List Bool → StateT State PMF (List Bool)) (s : State),
      ProbOracleComp.runWith oracle (encBool <$> adversary.guess n st ct) s =
        ProbOracleComp.runWith oracle
          (machineGuess.runOracle (tGuess st ct) (encGuessInput (n, st, ct))) s ∧
      ∀ final ∈ (ProbOracleComp.runWith oracle
          (machineGuess.runOracleConfigFrom (tGuess st ct)
            (machineGuess.initialConfig (encGuessInput (n, st, ct)))) s).support,
        final.1.tapes.state = none)
    (hleG : ∀ st ct, tGuess st ct ≤ clockGuess n st ct) :
    ProbComp.eval (gameOn valid keyGen encrypt
        (clockedCPAToWordAdversary encrypt machineChoose machineGuess clockChoose clockGuess)
        bit n) =
      ProbComp.eval (cpaOracleGameOn valid keyGen encrypt adversary bit n) := by
  simp only [gameOn, cpaOracleGameOn, clockedCPAToWordAdversary, ProbComp.eval_bind]
  refine congrArg (PMF.bind _) (funext fun keys => ?_)
  have hcEq := eval_runWithEncryption_runOracle_eq encrypt n keys.1 decChoiceOut machineChoose
    (clockChoose n keys.1) (tChoose keys.1) (encProd encUnary encBits (n, keys.1))
    (adversary.choose n keys.1) (hrunC keys.1) (hleC keys.1)
  have hcMap :
      ((ProbComp.eval (runWithEncryption encrypt n keys.1
          (machineChoose.runOracle (clockChoose n keys.1)
            (encProd encUnary encBits (n, keys.1))))).bind
        fun raw =>
          ProbComp.eval (pure ({
            toMessagePair := (decChoiceOut.decode raw).toMessagePair
            state := encProd encBits encBits (keys.1, (decChoiceOut.decode raw).state) } :
            ChoiceOut (List Bool)))) =
      (ProbComp.eval (runWithEncryption encrypt n keys.1 (adversary.choose n keys.1))).map
        fun choice => ⟨choice.toMessagePair, encProd encBits encBits (keys.1, choice.state)⟩ := by
    rw [← hcEq]
    simp [ProbComp.eval_pure, ← PMF.bind_pure_comp, Function.comp_def]
  rw [hcMap, PMF.bind_map]
  dsimp only [Function.comp_def]
  refine congrArg (PMF.bind _) (funext fun choice => ?_)
  by_cases hv : valid n keys.1 choice.msg₀ choice.msg₁ = true
  · simp only [hv, ↓reduceIte, ProbComp.eval_bind, decPKState.decode_enc]
    refine congrArg (PMF.bind _) (funext fun ct => ?_)
    have hgEq := eval_runWithEncryption_runOracle_eq encrypt n keys.1 Decoder.bool machineGuess
      (clockGuess n choice.state ct) (tGuess choice.state ct) (encGuessInput (n, choice.state, ct))
      (adversary.guess n choice.state ct) (hrunG choice.state ct) (hleG choice.state ct)
    rw [← hgEq]
    simp only [ProbComp.eval_pure, ProbComp.eval_map]
    rfl
  · simp [hv]

/-- Concrete finite-control eavesdropping-to-CPA advantage bound via `clockedCPAToWordAdversary`:
if `gameOn` satisfies `IndistinguishableWithin` under `WithinStageControl encBits` with error `ε`,
then `cpaOracleGameOn` advantage of `adversary` at parameter `n` is at most `ε n B` for any
finite-control profile `B` witnessing `clockedCPAToWordAdversary`. -/
theorem advantage_cpaOracleGameOn_le_of_runOracle
    {valid : ℕ → List Bool → List Bool → List Bool → Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    {ε : ℕ → StageControlProfile → ℝ≥0}
    (hE : Game.IndistinguishableWithin
      (fun A m => ProbComp.eval (gameOn valid keyGen encrypt A false m))
      (fun A m => ProbComp.eval (gameOn valid keyGen encrypt A true m))
      (WithinStageControl encBits) ε)
    {kC kG : ℕ} {ControlC ControlG : Type}
    (machineChoose : MultiTapePTM kC Bool ControlC Unit)
    (machineGuess : MultiTapePTM kG Bool ControlG Unit)
    (clockChoose : ℕ → List Bool → ℕ)
    (clockGuess : ℕ → List Bool → List Bool → ℕ)
    (adversary : WordCPAAdversary)
    (tChoose : List Bool → ℕ) (tGuess : List Bool → List Bool → ℕ) (n : ℕ)
    (hrunC : ∀ pk (State : Type)
      (oracle : Unit × List Bool → StateT State PMF (List Bool)) (s : State),
      ProbOracleComp.runWith oracle (encChoiceOut encBits <$> adversary.choose n pk) s =
        ProbOracleComp.runWith oracle
          (machineChoose.runOracle (tChoose pk) (encProd encUnary encBits (n, pk))) s ∧
      ∀ final ∈ (ProbOracleComp.runWith oracle
          (machineChoose.runOracleConfigFrom (tChoose pk)
            (machineChoose.initialConfig (encProd encUnary encBits (n, pk)))) s).support,
        final.1.tapes.state = none)
    (hleC : ∀ pk, tChoose pk ≤ clockChoose n pk)
    (hrunG : ∀ st ct (State : Type)
      (oracle : Unit × List Bool → StateT State PMF (List Bool)) (s : State),
      ProbOracleComp.runWith oracle (encBool <$> adversary.guess n st ct) s =
        ProbOracleComp.runWith oracle
          (machineGuess.runOracle (tGuess st ct) (encGuessInput (n, st, ct))) s ∧
      ∀ final ∈ (ProbOracleComp.runWith oracle
          (machineGuess.runOracleConfigFrom (tGuess st ct)
            (machineGuess.initialConfig (encGuessInput (n, st, ct)))) s).support,
        final.1.tapes.state = none)
    (hleG : ∀ st ct, tGuess st ct ≤ clockGuess n st ct)
    {B : StageControlProfile}
    (hB : WithinStageControl encBits n B
      (clockedCPAToWordAdversary encrypt machineChoose machineGuess clockChoose clockGuess)) :
    Game.advantage
        (ProbComp.eval (cpaOracleGameOn valid keyGen encrypt adversary false n))
        (ProbComp.eval (cpaOracleGameOn valid keyGen encrypt adversary true n)) ≤
      ε n B := by
  rw [← eval_gameOn_clockedCPAToWordAdversary valid keyGen encrypt machineChoose machineGuess
      clockChoose clockGuess adversary tChoose tGuess false n hrunC hleC hrunG hleG,
    ← eval_gameOn_clockedCPAToWordAdversary valid keyGen encrypt machineChoose machineGuess
      clockChoose clockGuess adversary tChoose tGuess true n hrunC hleC hrunG hleG]
  exact hE n B _ hB

/-- Unpack two `ComputesOracleInTimeOn` adversary stages bounded by polynomial-time clocks
`(clockChoose, clockGuess)` into a single uniform PPT `WordAdversary` `A` and fixed finite-control
profile `B` with exact distributional agreement across all `(valid, keyGen, bit, n)`. -/
theorem exists_uniform_wordAdversary_of_computesOracleInTime
    {encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    (hencrypt : IsPPTOn encEncryptInput encBits (fun p => encrypt p.1 p.2.1 p.2.2))
    {tChoose : ℕ × List Bool → ℕ} {tGuess : ℕ × List Bool × List Bool → ℕ}
    {clockChoose : ℕ → List Bool → ℕ} {clockGuess : ℕ → List Bool → List Bool → ℕ}
    {adversary : WordCPAAdversary}
    (hchoose : ComputesOracleInTimeOn (encProd encUnary encBits) (encChoiceOut encBits) tChoose
      (fun p => adversary.choose p.1 p.2))
    (hguess : ComputesOracleInTimeOn encGuessInput encBool tGuess
      (fun p => adversary.guess p.1 p.2.1 p.2.2))
    (hclockC : ComputableInPolyTime (fun p : ℕ × List Bool => clockChoose p.1 p.2)
      (encProd encUnary encBits) encUnary)
    (hleC : ∀ n pk, tChoose (n, pk) ≤ clockChoose n pk)
    (hclockG : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => clockGuess p.1 p.2.1 p.2.2)
      encGuessInput encUnary)
    (hleG : ∀ n st ct, tGuess (n, st, ct) ≤ clockGuess n st ct) :
    ∃ (A : WordAdversary) (B : StageControlProfile),
      A.IsPPT ∧ PolynomiallyBounded B.choose.profile ∧ PolynomiallyBounded B.guess.profile ∧
      (∀ n, WithinStageControl encBits n B A) ∧
      ∀ valid keyGen bit n,
        ProbComp.eval (gameOn valid keyGen encrypt A bit n) =
          ProbComp.eval (cpaOracleGameOn valid keyGen encrypt adversary bit n) := by
  obtain ⟨_, kC, ControlC, finC, mC, hrC⟩ := hchoose
  obtain ⟨_, kG, ControlG, finG, mG, hrG⟩ := hguess
  let _ := finC
  let _ := finG
  let A := clockedCPAToWordAdversary encrypt mC mG clockChoose clockGuess
  obtain ⟨B, hBc, hBg, hBA⟩ := exists_withinStageControl_clockedCPAToWordAdversary mC mG hencrypt
    hclockC hclockG
  refine ⟨A, B, isPPT_clockedCPAToWordAdversary mC mG hencrypt hclockC hclockG, hBc, hBg, hBA,
    fun valid keyGen bit n => ?_⟩
  exact eval_gameOn_clockedCPAToWordAdversary valid keyGen encrypt mC mG clockChoose clockGuess
    adversary (fun pk => tChoose (n, pk)) (fun st ct => tGuess (n, st, ct)) bit n
    (fun pk State oracle s => hrC (n, pk) State oracle s) (hleC n)
    (fun st ct State oracle s => hrG (n, st, ct) State oracle s) (hleG n)

/-- Recover asymptotic `INDCPAOn valid encMsg keyGen encrypt` from finite-control
`WithinStageControl` eavesdropping security whose error is negligible along every pair of
polynomially bounded profiles. -/
theorem indcpaOn_of_withinStageControl {Msg : Type} {encMsg : Msg ↪ List Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)}
    {ε : ℕ → StageControlProfile → ℝ≥0}
    (hE : Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (gameOn valid keyGen encrypt A false n))
      (fun A n => ProbComp.eval (gameOn valid keyGen encrypt A true n))
      (WithinStageControl encMsg) ε)
    (hneg : ∀ B : StageControlProfile,
      PolynomiallyBounded B.choose.profile → PolynomiallyBounded B.guess.profile →
      Negligible fun n => ε n B) :
    INDCPAOn valid encMsg keyGen encrypt := by
  intro A hA
  obtain ⟨B, hBc, hBg, hBA⟩ := hA.exists_withinStageControl
  exact negligible_of_le (hneg B hBc hBg) fun n => hE n B A (hBA n)

/-- Concrete-to-asymptotic Katz–Lindell Proposition 12.3: recover `WordINDCPAOracleOn` from
uniform strict-PPT encryption and negligible `WithinStageControl encBits` eavesdropping bounds. -/
theorem wordINDCPAOracleOn_of_eavesdrop_controlWithin
    {valid : ℕ → List Bool → List Bool → List Bool → Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    {ε : ℕ → StageControlProfile → ℝ≥0}
    (hencrypt : IsPPTOn encEncryptInput encBits (fun p => encrypt p.1 p.2.1 p.2.2))
    (hE : Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (gameOn valid keyGen encrypt A false n))
      (fun A n => ProbComp.eval (gameOn valid keyGen encrypt A true n))
      (WithinStageControl encBits) ε)
    (hneg : ∀ B : StageControlProfile,
      PolynomiallyBounded B.choose.profile → PolynomiallyBounded B.guess.profile →
      Negligible fun n => ε n B) :
    WordINDCPAOracleOn valid keyGen encrypt :=
  INDCPAOn.wordINDCPAOracleOn hencrypt (indcpaOn_of_withinStageControl hE hneg)

/-- Concrete-to-asymptotic recovery of equal-length `WordINDCPAOracle` from uniform strict-PPT
encryption and negligible `WithinStageControl encBits` eavesdropping bounds. -/
theorem wordINDCPAOracle_of_eavesdrop_controlWithin
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    {ε : ℕ → StageControlProfile → ℝ≥0}
    (hencrypt : IsPPTOn encEncryptInput encBits (fun p => encrypt p.1 p.2.1 p.2.2))
    (hE : Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (gameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length)
        keyGen encrypt A false n))
      (fun A n => ProbComp.eval (gameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length)
        keyGen encrypt A true n))
      (WithinStageControl encBits) ε)
    (hneg : ∀ B : StageControlProfile,
      PolynomiallyBounded B.choose.profile → PolynomiallyBounded B.guess.profile →
      Negligible fun n => ε n B) :
    WordINDCPAOracle keyGen encrypt :=
  wordINDCPAOracleOn_of_eavesdrop_controlWithin hencrypt hE hneg

/-! ### 4. `1`-Query Deterministic Break and `3 * n + 2`-Step Separation -/

/-- Universal `1`-query word-level deterministic-PKE oracle attacker: `choose` outputs
`(m₀ n, m₁ n, [])` with `0` queries, and `guess` queries `m₀ n` (`1` query) and returns
`ct != c₀` ([BonehShoup2023], Section 11.3.1, pp. 438–439). -/
@[expose] def detCPAOracleAdversary (m₀ m₁ : ℕ → List Bool) : WordCPAAdversary where
  choose n _ := pure { msg₀ := m₀ n, msg₁ := m₁ n, state := [] }
  guess n _ ct := do
    let c₀ ← List.take (ct.length + 1) <$>
      ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), m₀ n)
    return ct != c₀

/-- `detCPAOracleAdversary` uses `0` queries in `choose` and `1` query in `guess`. -/
theorem isQueryBounded_detCPAOracleAdversary (m₀ m₁ : ℕ → List Bool) (n : ℕ)
    (pk st ct : List Bool) :
    ((detCPAOracleAdversary m₀ m₁).choose n pk).IsQueryBounded 0 ∧
      ((detCPAOracleAdversary m₀ m₁).guess n st ct).IsQueryBounded 1 :=
  ⟨OracleComp.IsCostBounded.pure _ 0,
    ((OracleComp.isCostBounded_map_iff _ _ _).mpr
      (ProbOracleComp.IsQueryBounded.query _)).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0⟩

/-- `detCPAOracleAdversary m₀ m₁` is uniform strict oracle PPT whenever `m₀` and `m₁` are
computable in polynomial time from the unary security parameter. -/
theorem isPPT_detCPAOracleAdversary {m₀ m₁ : ℕ → List Bool}
    (hm₀ : ComputableInPolyTime m₀ encUnary encBits)
    (hm₁ : ComputableInPolyTime m₁ encUnary encBits) :
    (detCPAOracleAdversary m₀ m₁).IsPPT where
  choose := by
    have _ := hm₀
    have _ := hm₁
    have hc : IsPPTOn (encProd encUnary encBits) (encChoiceOut encBits)
        (fun p : ℕ × List Bool =>
          (pure ⟨⟨m₀ p.1, m₁ p.1⟩, []⟩ : ProbComp (ChoiceOut (List Bool)))) := by
      realize_ppt
    exact hc.isOraclePPTOn
  guess := by
    have _ := hm₀
    change IsOraclePPTOn encGuessInput encBool
      (fun p : ℕ × List Bool × List Bool => (detCPAOracleAdversary m₀ m₁).guess p.1 p.2.1 p.2.2)
    realize_ppt [detCPAOracleAdversary, encGuessInput]

private theorem bne_take_succ_eq {a b : List Bool} :
    (a != List.take (a.length + 1) b) = (a != b) := by
  by_cases h : a = b
  · subst h; simp
  · have hneq : a ≠ List.take (a.length + 1) b := fun htake => by
      have hlen : (List.take (a.length + 1) b).length = a.length := by rw [← htake]
      rw [List.length_take] at hlen
      have hblt : b.length < a.length + 1 := by omega
      rw [List.take_of_length_le (by omega)] at htake
      exact h htake
    simp [bne_iff_ne.mpr hneq, bne_iff_ne.mpr h]

/-- `detCPAOracleAdversary m₀ m₁` outputs `false` with certainty in experiment `false` at `n`
when encryption of `m₀ n` is deterministic on supported key pairs. -/
theorem eval_cpaOracleGameOn_detCPAOracleAdversary_false
    (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (m₀ m₁ : ℕ → List Bool) (n : ℕ)
    (hdet : ∀ keys ∈ (ProbComp.eval (keyGen n)).support,
      ∃ c, ProbComp.eval (encrypt n keys.1 (m₀ n)) = PMF.pure c) :
    ProbComp.eval
        (cpaOracleGameOn valid keyGen encrypt (detCPAOracleAdversary m₀ m₁) false n) =
      PMF.pure false := by
  simp only [cpaOracleGameOn, detCPAOracleAdversary, runWithEncryption_eq_run,
    ProbOracleComp.simulate_pure, ProbOracleComp.run_pure, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_map, ProbOracleComp.simulate_query, ProbOracleComp.run_bind,
    ProbOracleComp.run_map, ProbOracleComp.run_query, ProbComp.eval_bind, ProbComp.eval_pure]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun keys hkeys => ?_
  obtain ⟨c, hc⟩ := hdet keys hkeys
  by_cases hv : valid n keys.1 (m₀ n) (m₁ n) = true <;>
    simp [hv, hc, bne_take_succ_eq]

/-- `detCPAOracleAdversary m₀ m₁` outputs `true` with certainty in experiment `true` at `n`
when `(m₀ n, m₁ n)` is admissible and the ciphertext supports of `m₀ n` and `m₁ n` are disjoint. -/
theorem eval_cpaOracleGameOn_detCPAOracleAdversary_true
    (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (m₀ m₁ : ℕ → List Bool) (n : ℕ)
    (hvalid : ∀ keys ∈ (ProbComp.eval (keyGen n)).support, valid n keys.1 (m₀ n) (m₁ n) = true)
    (hne : ∀ keys ∈ (ProbComp.eval (keyGen n)).support,
      ∀ c₁ ∈ (ProbComp.eval (encrypt n keys.1 (m₁ n))).support,
        c₁ ∉ (ProbComp.eval (encrypt n keys.1 (m₀ n))).support) :
    ProbComp.eval
        (cpaOracleGameOn valid keyGen encrypt (detCPAOracleAdversary m₀ m₁) true n) =
      PMF.pure true := by
  simp only [cpaOracleGameOn, detCPAOracleAdversary, runWithEncryption_eq_run,
    ProbOracleComp.simulate_pure, ProbOracleComp.run_pure, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_map, ProbOracleComp.simulate_query, ProbOracleComp.run_bind,
    ProbOracleComp.run_map, ProbOracleComp.run_query, ProbComp.eval_bind]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun keys hkeys => ?_
  simp only [hvalid keys hkeys, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbComp.eval_map, PMF.bind_map, PMF.pure_bind]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun c₁ hc₁ => ?_
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun c₀ hc₀ => ?_
  have hneq : c₁ ≠ c₀ := fun h => hne keys hkeys c₁ hc₁ (h ▸ hc₀)
  simp [bne_take_succ_eq, bne_iff_ne.mpr hneq]

/-- `detCPAOracleAdversary m₀ m₁` achieves `cpaOracleGameOn` advantage `1` at `n` with `1`
oracle query against any deterministic encryption of `m₀ n`. -/
theorem advantage_cpaOracleGameOn_detCPAOracleAdversary
    (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (m₀ m₁ : ℕ → List Bool) (n : ℕ)
    (hvalid : ∀ keys ∈ (ProbComp.eval (keyGen n)).support, valid n keys.1 (m₀ n) (m₁ n) = true)
    (hdet : ∀ keys ∈ (ProbComp.eval (keyGen n)).support,
      ∃ c, ProbComp.eval (encrypt n keys.1 (m₀ n)) = PMF.pure c)
    (hne : ∀ keys ∈ (ProbComp.eval (keyGen n)).support,
      ∀ c₁ ∈ (ProbComp.eval (encrypt n keys.1 (m₁ n))).support,
        c₁ ∉ (ProbComp.eval (encrypt n keys.1 (m₀ n))).support) :
    Game.advantage
        (ProbComp.eval
          (cpaOracleGameOn valid keyGen encrypt (detCPAOracleAdversary m₀ m₁) false n))
        (ProbComp.eval
          (cpaOracleGameOn valid keyGen encrypt (detCPAOracleAdversary m₀ m₁) true n)) = 1 := by
  rw [eval_cpaOracleGameOn_detCPAOracleAdversary_false valid keyGen encrypt m₀ m₁ n hdet,
    eval_cpaOracleGameOn_detCPAOracleAdversary_true valid keyGen encrypt m₀ m₁ n hvalid hne]
  simp [Game.advantage, Game.succProbability]

/-- No scheme whose `m₀ n` encryption is eventually deterministic and whose `(m₀ n, m₁ n)`
ciphertext supports are disjoint can satisfy `WordINDCPAOracleOn`. -/
theorem not_wordINDCPAOracleOn_of_deterministic
    (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool))
    {m₀ m₁ : ℕ → List Bool} (n₀ : ℕ)
    (hm₀ : ComputableInPolyTime m₀ encUnary encBits)
    (hm₁ : ComputableInPolyTime m₁ encUnary encBits)
    (hvalid : ∀ n, n₀ ≤ n →
      ∀ keys ∈ (ProbComp.eval (keyGen n)).support, valid n keys.1 (m₀ n) (m₁ n) = true)
    (hdet : ∀ n, n₀ ≤ n → ∀ keys ∈ (ProbComp.eval (keyGen n)).support,
      ∃ c, ProbComp.eval (encrypt n keys.1 (m₀ n)) = PMF.pure c)
    (hne : ∀ n, n₀ ≤ n → ∀ keys ∈ (ProbComp.eval (keyGen n)).support,
      ∀ c₁ ∈ (ProbComp.eval (encrypt n keys.1 (m₁ n))).support,
        c₁ ∉ (ProbComp.eval (encrypt n keys.1 (m₀ n))).support) :
    ¬ WordINDCPAOracleOn valid keyGen encrypt := by
  intro hsec
  have hneg := hsec (detCPAOracleAdversary m₀ m₁) (isPPT_detCPAOracleAdversary hm₀ hm₁)
  have hev : ∀ᶠ n in Filter.atTop, (1 : ℝ≥0) ≤ Game.advantage
      (ProbComp.eval
        (cpaOracleGameOn valid keyGen encrypt (detCPAOracleAdversary m₀ m₁) false n))
      (ProbComp.eval
        (cpaOracleGameOn valid keyGen encrypt (detCPAOracleAdversary m₀ m₁) true n)) :=
    Filter.eventually_atTop.mpr ⟨n₀, fun n hn =>
      le_of_eq (advantage_cpaOracleGameOn_detCPAOracleAdversary valid keyGen encrypt m₀ m₁ n
        (hvalid n hn) (hdet n hn) (hne n hn)).symm⟩
  exact not_negligible_const (c := 1) one_ne_zero (negligible_of_eventually_le hneg hev)

/-! ### `3 * n + 2`-step eavesdropper-vs-oracle separation (`parityMask`) -/

/-- Key generator sampling a uniform `(n + 1)`-bit public key (copied to the secret key). -/
noncomputable def parityMaskKeyGen (n : ℕ) : ProbComp (List Bool × List Bool) := do
  let pk ← BitString.sampleList (n + 1)
  return (pk, pk)

/-- Word encryption emitting the single-bit masked ciphertext
`[msg.headD false ^^ BitString.wordParity pk]` ([BonehShoup2023], Section 11.3.1). -/
@[expose] def parityMaskEncrypt (_ : ℕ) (pk msg : List Bool) : ProbComp (List Bool) :=
  pure [msg.headD false ^^ BitString.wordParity pk]

/-- Decryption matching `parityMaskEncrypt` on `1`-bit messages `[b]`. -/
@[expose] def parityMaskDecrypt (_ : ℕ) (sk ct : List Bool) : Option (List Bool) :=
  if ct.length == 1 then some [ct.headD false ^^ BitString.wordParity sk] else none

/-- `parityMask` decrypts every ciphertext produced on any `1`-bit plaintext `[b]` under every
supported key pair. -/
theorem parityMask_correct (n : ℕ) (keys : List Bool × List Bool)
    (hkeys : keys ∈ (ProbComp.eval (parityMaskKeyGen n)).support) (b : Bool)
    (ct : List Bool) (hct : ct ∈ (ProbComp.eval (parityMaskEncrypt n keys.1 [b])).support) :
    parityMaskDecrypt n keys.2 ct = some [b] := by
  simp only [parityMaskKeyGen, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hkeys
  obtain ⟨pk, _, rfl⟩ := hkeys
  simp only [parityMaskEncrypt, List.headD_cons, ProbComp.eval_pure,
    PMF.mem_support_pure_iff] at hct
  subst hct
  simp [parityMaskDecrypt]

/-- `parityMaskKeyGen` is uniform strict PPT. -/
theorem isPPTOn_parityMaskKeyGen :
    IsPPTOn encUnary (encProd encBits encBits) parityMaskKeyGen := by
  unfold parityMaskKeyGen
  realize_ppt

/-- `parityMaskEncrypt` is uniform strict PPT on `encEncryptInput`. -/
theorem isPPTOn_parityMaskEncrypt :
    IsPPTOn encEncryptInput encBits (fun p => parityMaskEncrypt p.1 p.2.1 p.2.2) := by
  have hpar : ComputableInPolyTime (fun pk : List Bool => BitString.wordParity pk) encBits
      encBool := by
    simpa only [BitString.wordParity, List.foldr_eq_foldl] using
      ComputableInPolyTime.bitsFoldlWithInput Bool.xor
        (ComputableInPolyTime.id' (encIn := encBits)) (ComputableInPolyTime.const false)
  have _ := hpar
  realize_ppt [parityMaskEncrypt]

private theorem config_matches_runConfigFrom_of_prefix
    {k : ℕ} {State : Type} (machine : MultiTapePTM k Bool State Empty)
    {p y₁ y₂ : List Bool} :
    ∀ (t : ℕ) (cfg₁ : MultiTapeMachine.Config k Bool State Empty (p ++ y₁))
      (cfg₂ : MultiTapeMachine.Config k Bool State Empty (p ++ y₂)),
      cfg₁.tapes.Matches cfg₂.tapes →
      cfg₁.tapes.inputPos.val + t ≤ p.length + 1 →
      cfg₂.tapes.inputPos.val + t ≤ p.length + 1 →
      (ProbComp.eval (machine.runConfigFrom (ProbComp.uniform Bool) Empty.elim t cfg₁)).map
        (fun cfg => cfg.tapes.output) =
      (ProbComp.eval (machine.runConfigFrom (ProbComp.uniform Bool) Empty.elim t cfg₂)).map
        (fun cfg => cfg.tapes.output) := by
  intro t
  induction t with
  | zero =>
    intro cfg₁ cfg₂ hab _ _
    simp only [MultiTapePTM.runConfigFrom, MultiTapeMachine.runConfigFrom, ProbComp.eval_pure,
      PMF.pure_map, hab.output]
  | succ t ih =>
    intro cfg₁ cfg₂ hab ha hb
    cases hs : cfg₁.tapes.state with
    | none =>
      have hbs : cfg₂.tapes.state = none := hab.state.symm.trans hs
      simp only [MultiTapePTM.runConfigFrom, MultiTapeMachine.runConfigFrom, hs, hbs,
        ProbComp.eval_pure, PMF.pure_map, hab.output]
    | some q =>
      have hbs : cfg₂.tapes.state = some q := hab.state.symm.trans hs
      have hin : cfg₁.tapes.inputSymbol = cfg₂.tapes.inputSymbol := by
        rw [Turing.Cfg.inputSymbol_eq_inputAt, Turing.Cfg.inputSymbol_eq_inputAt, ← hab.inputPos,
          Turing.inputAt, Turing.inputAt]
        split_ifs with hz
        · rfl
        · have hidx : cfg₁.tapes.inputPos.val - 1 < p.length := by omega
          rw [List.getElem?_append_left hidx, List.getElem?_append_left hidx]
      have hw : cfg₁.tapes.workTapeSymbols = cfg₂.tapes.workTapeSymbols :=
        funext fun _ => by
          simp only [Turing.Cfg.workTapeSymbols, hab.workTapes, hab.workTapePos]
      have hlen₁ : (p ++ y₁).length = p.length + y₁.length := by simp only [List.length_append]
      have hlen₂ : (p ++ y₂).length = p.length + y₂.length := by simp only [List.length_append]
      have haLen : cfg₁.tapes.inputPos.val ≤ (p ++ y₁).length := by omega
      have hbLen : cfg₂.tapes.inputPos.val ≤ (p ++ y₂).length := by omega
      simp only [MultiTapePTM.runConfigFrom, MultiTapeMachine.runConfigFrom, hs, hbs,
        bind_map_left, ProbComp.eval_bind, PMF.map_bind]
      refine congrArg (PMF.bind _) (funext fun coin => ?_)
      have hanswer₁ : cfg₁.answerSymbols = Empty.elim := funext fun e => e.elim
      have hanswer₂ : cfg₂.answerSymbols = Empty.elim := funext fun e => e.elim
      rw [hanswer₁, hanswer₂, hin, hw]
      cases htr : machine.tr q cfg₂.tapes.inputSymbol cfg₂.tapes.workTapeSymbols Empty.elim coin
      with
      | step action sym mov =>
        have hm' := hab.apply_action haLen hbLen action
        have hposA : (cfg₁.step action sym mov).tapes.inputPos.val ≤
            cfg₁.tapes.inputPos.val + 1 := by
          change (action.apply cfg₁.tapes).inputPos.val ≤ cfg₁.tapes.inputPos.val + 1
          rw [Turing.Action.apply_inputPos, Turing.val_moveInputPos_eq_moveInputPosNat]
          rcases action.inputTape with _ | _ | _ <;>
            simp only [Turing.moveInputPosNat, SignType.zero_eq_zero, SignType.neg_eq_neg_one,
              SignType.pos_eq_one, SignType.coe_zero, SignType.coe_neg_one, SignType.coe_one] <;>
            omega
        have hposB : (cfg₂.step action sym mov).tapes.inputPos.val ≤
            cfg₂.tapes.inputPos.val + 1 := by
          change (action.apply cfg₂.tapes).inputPos.val ≤ cfg₂.tapes.inputPos.val + 1
          rw [← hm'.inputPos, ← hab.inputPos]
          exact hposA
        exact ih (cfg₁.step action sym mov) (cfg₂.step action sym mov) hm'
          (by omega) (by omega)
      | query op _ => exact op.elim

private theorem eval_runClosed_eq_of_prefix
    {k : ℕ} {State : Type} (machine : MultiTapePTM k Bool State Empty)
    {p y₁ y₂ : List Bool} {fuel : ℕ} (hf : fuel ≤ p.length) :
    ProbComp.eval (machine.runClosed fuel (p ++ y₁)) =
      ProbComp.eval (machine.runClosed fuel (p ++ y₂)) := by
  simp only [MultiTapePTM.runClosed, MultiTapePTM.run, MultiTapePTM.runFrom,
    ProbComp.eval_map]
  exact config_matches_runConfigFrom_of_prefix machine fuel
    (machine.initialConfig (p ++ y₁)) (machine.initialConfig (p ++ y₂))
    (Turing.Cfg.Matches.init machine.initial)
    (by simp [MultiTapeMachine.initialConfig, Turing.Cfg.init]; omega)
    (by simp [MultiTapeMachine.initialConfig, Turing.Cfg.init]; omega)

private def flipLastBit (n : ℕ) (r : BitString (n + 1)) : BitString (n + 1) :=
  Function.update r (Fin.last n) (!r (Fin.last n))

private theorem flipLastBit_involutive (n : ℕ) : Function.Involutive (flipLastBit n) := by
  intro r
  ext i
  by_cases hi : i = Fin.last n
  · subst hi; simp [flipLastBit]
  · simp [flipLastBit, hi]

private theorem take_ofFn_flipLastBit {n : ℕ} (r : BitString (n + 1)) :
    (List.ofFn (flipLastBit n r)).take n = (List.ofFn r).take n := by
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  simp only [List.length_take, List.length_ofFn, min_eq_left (Nat.le_succ n)] at hi
  rw [List.getElem_take, List.getElem_take, List.getElem_ofFn, List.getElem_ofFn]
  have hne : (⟨i, by omega⟩ : Fin (n + 1)) ≠ Fin.last n := by
    intro heq
    have hv := congrArg Fin.val heq
    simp only [Fin.val_last] at hv
    omega
  simp [flipLastBit, hne]

private theorem foldr_xor_append_singleton (l : List Bool) (b : Bool) :
    (l ++ [b]).foldr xor false = (l.foldr xor false ^^ b) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.cons_append, List.foldr_cons, ih, List.foldr_cons]
    cases a <;> cases t.foldr xor false <;> cases b <;> rfl

private theorem wordParity_ofFn_flipLastBit {n : ℕ} (r : BitString (n + 1)) :
    BitString.wordParity (List.ofFn (flipLastBit n r)) =
      !(BitString.wordParity (List.ofFn r)) := by
  have hsplit₁ : (List.ofFn r).take n ++ [r (Fin.last n)] = List.ofFn r := by
    have hget : (List.ofFn r)[n]'(by simp only [List.length_ofFn]; omega) = r (Fin.last n) := by
      rw [List.getElem_ofFn]; rfl
    rw [← hget, ← List.take_succ_eq_append_getElem (by simp only [List.length_ofFn]; omega),
      List.take_of_length_le (by simp only [List.length_ofFn]; omega)]
  have hsplit₂ :
      (List.ofFn (flipLastBit n r)).take n ++ [!r (Fin.last n)] =
        List.ofFn (flipLastBit n r) := by
    have hget : (List.ofFn (flipLastBit n r))[n]'(by simp only [List.length_ofFn]; omega) =
        !r (Fin.last n) := by
      rw [List.getElem_ofFn]
      simp [flipLastBit, Fin.last]
    rw [← hget, ← List.take_succ_eq_append_getElem (by simp only [List.length_ofFn]; omega),
      List.take_of_length_le (by simp only [List.length_ofFn]; omega)]
  rw [← hsplit₂, ← hsplit₁, take_ofFn_flipLastBit]
  simp only [BitString.wordParity]
  rw [foldr_xor_append_singleton, foldr_xor_append_singleton]
  cases r (Fin.last n) <;> cases ((List.ofFn r).take n).foldr xor false <;> rfl

private theorem choose_parityMask_flipLastBit_eq
    (A : WordAdversary) {t : ℕ × List Bool → ℕ} (n : ℕ)
    (hcomp : ComputesInTimeOn (encProd encUnary encBits) (encChoiceOut encBits) t
      (fun p => A.choose p.1 p.2))
    (hle : ∀ pk : List Bool, pk.length = n + 1 → t (n, pk) ≤ 3 * n + 1)
    (r : BitString (n + 1)) :
    ProbComp.eval (A.choose n (List.ofFn r)) =
      ProbComp.eval (A.choose n (List.ofFn (flipLastBit n r))) := by
  obtain ⟨k, State, hfin, machine, hm⟩ := hcomp
  let _ := hfin
  let pk := List.ofFn r
  let pk' := List.ofFn (flipLastBit n r)
  let p := delimit (encUnary n) ++ pk.take n
  have hplen : p.length = 3 * n + 1 := by
    simp [p, pk, length_delimit]; omega
  have heq₁ : encProd encUnary encBits (n, pk) =
      p ++ [pk[n]'(by simp only [pk, List.length_ofFn]; omega)] := by
    have hsplit : pk.take n ++ [pk[n]'(by simp only [pk, List.length_ofFn]; omega)] = pk := by
      rw [← List.take_succ_eq_append_getElem (by simp only [pk, List.length_ofFn]; omega),
        List.take_of_length_le (by simp only [pk, List.length_ofFn]; omega)]
    simp only [p, encProd_apply, encBits_apply, List.append_assoc, hsplit]
  have heq₂ : encProd encUnary encBits (n, pk') =
      p ++ [pk'[n]'(by simp only [pk', List.length_ofFn]; omega)] := by
    have hsplit : pk'.take n ++ [pk'[n]'(by simp only [pk', List.length_ofFn]; omega)] = pk' := by
      rw [← List.take_succ_eq_append_getElem (by simp only [pk', List.length_ofFn]; omega),
        List.take_of_length_le (by simp only [pk', List.length_ofFn]; omega)]
    simp only [p, pk', pk, encProd_apply, encBits_apply, List.append_assoc,
      (take_ofFn_flipLastBit r).symm, hsplit]
  have hpad₁ :
      ProbComp.eval (machine.runClosed (3 * n + 1) (encProd encUnary encBits (n, pk))) =
        ProbComp.eval (machine.runClosed (t (n, pk)) (encProd encUnary encBits (n, pk))) :=
    machine.eval_runClosed_eq_of_halted _
      (hle pk (by simp only [pk, List.length_ofFn])) (hm (n, pk)).2
  have hpad₂ :
      ProbComp.eval (machine.runClosed (3 * n + 1) (encProd encUnary encBits (n, pk'))) =
        ProbComp.eval (machine.runClosed (t (n, pk')) (encProd encUnary encBits (n, pk'))) :=
    machine.eval_runClosed_eq_of_halted _
      (hle pk' (by simp only [pk', List.length_ofFn])) (hm (n, pk')).2
  have hclosed :
      ProbComp.eval (machine.runClosed (3 * n + 1) (encProd encUnary encBits (n, pk))) =
        ProbComp.eval (machine.runClosed (3 * n + 1) (encProd encUnary encBits (n, pk'))) := by
    rw [heq₁, heq₂]
    exact eval_runClosed_eq_of_prefix machine (by omega)
  have hmap : (ProbComp.eval (A.choose n pk)).map (encChoiceOut encBits) =
      (ProbComp.eval (A.choose n pk')).map (encChoiceOut encBits) := by
    rw [(hm (n, pk)).1, (hm (n, pk')).1, ← hpad₁, ← hpad₂, hclosed]
  ext c
  have hc := congrArg (· (encChoiceOut encBits c)) hmap
  rw [PMF.map_apply, PMF.map_apply] at hc
  simp_rw [EmbeddingLike.apply_eq_iff_eq] at hc
  simpa only [eq_comm (a := c), tsum_ite_eq] using hc

private noncomputable def parityMaskBody (A : WordAdversary) (n : ℕ) (bit : Bool)
    (pk : List Bool) : Game :=
  (ProbComp.eval (A.choose n pk)).bind fun choice =>
    (ProbComp.eval (parityMaskEncrypt n pk (if bit then choice.msg₁ else choice.msg₀))).bind
      fun ct => ProbComp.eval (A.guess n choice.state ct)

private theorem parityMaskBody_pair_eq (A : WordAdversary) (n : ℕ)
    (hinv : ∀ r : BitString (n + 1),
      ProbComp.eval (A.choose n (List.ofFn r)) =
        ProbComp.eval (A.choose n (List.ofFn (flipLastBit n r))))
    (r : BitString (n + 1)) (out : Bool) :
    parityMaskBody A n false (List.ofFn r) out +
        parityMaskBody A n false (List.ofFn (flipLastBit n r)) out =
      parityMaskBody A n true (List.ofFn r) out +
        parityMaskBody A n true (List.ofFn (flipLastBit n r)) out := by
  simp only [parityMaskBody, parityMaskEncrypt, ProbComp.eval_pure, PMF.pure_bind, ite_true,
    Bool.false_eq_true, ite_false, wordParity_ofFn_flipLastBit]
  rw [← hinv r, PMF.bind_apply, PMF.bind_apply, PMF.bind_apply, PMF.bind_apply, ← tsum_add,
    ← tsum_add]
  refine tsum_congr fun choice => ?_
  rw [← mul_add, ← mul_add]
  refine congrArg (ProbComp.eval (A.choose n (List.ofFn r)) choice * ·) ?_
  cases h₀ : choice.msg₀.headD false <;>
    cases h₁ : choice.msg₁.headD false <;>
    cases BitString.wordParity (List.ofFn r) <;>
    simp only [Bool.not_false, Bool.not_true, Bool.xor_false, Bool.xor_true]
  all_goals rw [add_comm]

/-- Any eavesdropping `WordAdversary` whose `choose` runs in at most `3 * n + 1` steps on
`(n + 1)`-bit public keys achieves exact advantage `0` against `parityMaskEncrypt`, regardless of
how `A.guess` behaves. -/
theorem advantage_game_parityMask_eq_zero_of_steps_le
    (A : WordAdversary) {t : ℕ × List Bool → ℕ} (n : ℕ)
    (hcomp : ComputesInTimeOn (encProd encUnary encBits) (encChoiceOut encBits) t
      (fun p => A.choose p.1 p.2))
    (hle : ∀ pk : List Bool, pk.length = n + 1 → t (n, pk) ≤ 3 * n + 1) :
    Game.advantage
        (ProbComp.eval (game parityMaskKeyGen parityMaskEncrypt A false n))
        (ProbComp.eval (game parityMaskKeyGen parityMaskEncrypt A true n)) = 0 := by
  have hinv := choose_parityMask_flipLastBit_eq A n hcomp hle
  have hgame (bit : Bool) :
      ProbComp.eval (game parityMaskKeyGen parityMaskEncrypt A bit n) =
        (PMF.uniformOfFintype (BitString (n + 1))).bind
          fun r => parityMaskBody A n bit (List.ofFn r) := by
    simp only [game, gameOn, parityMaskKeyGen, parityMaskBody, BitString.eval_sampleList,
      BitString.uniformList, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind,
      PMF.bind_map, Function.comp_apply, ite_true]
  have heq : ProbComp.eval (game parityMaskKeyGen parityMaskEncrypt A false n) =
      ProbComp.eval (game parityMaskKeyGen parityMaskEncrypt A true n) := by
    ext out
    have hflip (bit : Bool) :
        ProbComp.eval (game parityMaskKeyGen parityMaskEncrypt A bit n) out =
          ((PMF.uniformOfFintype (BitString (n + 1))).bind
            fun r => parityMaskBody A n bit (List.ofFn (flipLastBit n r))) out := by
      rw [hgame bit]
      conv_lhs => rw [← PMF.uniformOfFintype_map_equiv
        ⟨flipLastBit n, flipLastBit n, flipLastBit_involutive n, flipLastBit_involutive n⟩,
        PMF.bind_map]
      rfl
    have hdouble (bit : Bool) :
        2 * ProbComp.eval (game parityMaskKeyGen parityMaskEncrypt A bit n) out =
          ∑' r : BitString (n + 1), PMF.uniformOfFintype (BitString (n + 1)) r *
            (parityMaskBody A n bit (List.ofFn r) out +
              parityMaskBody A n bit (List.ofFn (flipLastBit n r)) out) := by
      rw [two_mul]
      conv_lhs =>
        arg 1; rw [hgame bit, PMF.bind_apply]
      conv_lhs =>
        arg 2; rw [hflip bit, PMF.bind_apply]
      rw [← tsum_add]
      refine tsum_congr fun r => by rw [← mul_add]
    have hsum : 2 * ProbComp.eval (game parityMaskKeyGen parityMaskEncrypt A false n) out =
        2 * ProbComp.eval (game parityMaskKeyGen parityMaskEncrypt A true n) out := by
      rw [hdouble false, hdouble true]
      refine tsum_congr fun r => ?_
      rw [parityMaskBody_pair_eq A n hinv r out]
    exact (ENNReal.mul_right_inj (by norm_num) (by norm_num)).mp hsum
  rw [heq]
  simp

/-- Any finite-control eavesdropping profile `B` satisfying `B.choose.profile (3 * n + 2) ≤
3 * n + 1` yields exact advantage `0` against `parityMaskEncrypt`. -/
theorem advantage_game_parityMask_withinStageControl_eq_zero
    (A : WordAdversary) (B : StageControlProfile) (n : ℕ)
    (hA : WithinStageControl encBits n B A)
    (hle : B.choose.profile (3 * n + 2) ≤ 3 * n + 1) :
    Game.advantage
        (ProbComp.eval (game parityMaskKeyGen parityMaskEncrypt A false n))
        (ProbComp.eval (game parityMaskKeyGen parityMaskEncrypt A true n)) = 0 := by
  refine advantage_game_parityMask_eq_zero_of_steps_le A n hA.1.computesInTimeOn fun pk hpk => ?_
  have hlen : (encProd encUnary encBits (n, pk)).length = 3 * n + 2 := by
    simp only [encProd_apply, List.length_append, length_delimit, encUnary_apply,
      List.length_replicate, encBits_apply, hpk]
    omega
  simpa only [hlen] using hle

/-- Constant-output `MultiTapePTM` emitting fixed word `w` in `w.length + 1` steps with `0`
work tapes. -/
private def constWordPTM (w : List Bool) : MultiTapePTM 0 Bool (Fin (w.length + 1)) Unit where
  initial := ⟨0, Nat.succ_pos _⟩
  tr state _ _ _ _ :=
    if h : state.val < w.length then
      .step
        { inputTape := 0
          workTapes := Fin.elim0
          output := some w[state.val]
          state := some ⟨state.val + 1, by omega⟩ }
        (fun _ => none) (fun _ => 0)
    else
      .step (Turing.Action.idle none) (fun _ => none) (fun _ => 0)

private theorem runOracleConfigFrom_constWordPTM (w x : List Bool) {OracleState : Type}
    (oracle : Unit × List Bool → StateT OracleState PMF (List Bool)) (s : OracleState) :
    ∀ k (j : ℕ) (hj : j ≤ w.length) (cfg : MultiTapeMachine.Config 0 Bool
        (Fin (w.length + 1)) Unit x),
      k + j = w.length + 1 →
      cfg.tapes.state = some ⟨j, by omega⟩ →
      cfg.tapes.output = w.take j →
      ProbOracleComp.runWith oracle ((constWordPTM w).runOracleConfigFrom k cfg) s =
        (PMF.pure ({ cfg with tapes := { cfg.tapes with state := none, output := w } }, s)) := by
  intro k
  induction k with
  | zero =>
    intro j hj cfg hkj _ _
    omega
  | succ k ih =>
    intro j hj cfg hkj hst hout
    simp only [MultiTapePTM.runOracleConfigFrom, MultiTapePTM.runConfigFrom,
      MultiTapeMachine.runConfigFrom, hst, bind_map_left, ProbOracleComp.runWith_bind]
    have hcoin : ProbOracleComp.runWith oracle
        (ProbOracleComp.sample (ProbComp.uniform Bool)) s =
        (ProbComp.eval (ProbComp.uniform Bool)).map (·, s) := by
      rw [ProbOracleComp.runWith_sample]
    rw [hcoin, PMF.bind_map]
    by_cases hlt : j < w.length
    · have htr (b : Bool) : (constWordPTM w).tr ⟨j, by omega⟩ cfg.tapes.inputSymbol
          cfg.tapes.workTapeSymbols cfg.answerSymbols b = .step
            { inputTape := 0, workTapes := Fin.elim0, output := some w[j],
              state := some ⟨j + 1, by omega⟩ }
            (fun _ => none) (fun _ => 0) := by
        simp [constWordPTM, hlt]
      let cfg' := cfg.step
        { inputTape := 0, workTapes := Fin.elim0, output := some w[j],
          state := some ⟨j + 1, by omega⟩ }
        (fun _ => none) (fun _ => 0)
      have hconst (b : Bool) :
          ProbOracleComp.runWith oracle
              (MultiTapeMachine.runConfigFrom (constWordPTM w)
                (fun choices => choices <$> ProbOracleComp.sample (ProbComp.uniform Bool))
                (fun op word => ProbOracleComp.query (op, word)) k cfg') s =
            PMF.pure ({ cfg with tapes := { cfg.tapes with state := none, output := w } }, s) := by
        have hout' : cfg'.tapes.output = w.take (j + 1) := by
          dsimp only [cfg', MultiTapeMachine.Config.step]
          rw [Turing.Action.apply_output, hout, List.take_succ_eq_append_getElem hlt]
          rfl
        have hstep := ih (j + 1) (by omega) cfg' (by omega) rfl hout'
        simp only [MultiTapePTM.runOracleConfigFrom, MultiTapePTM.runConfigFrom] at hstep
        have hcfgEq :
            ({ cfg' with tapes := { cfg'.tapes with state := none, output := w } } :
              MultiTapeMachine.Config 0 Bool (Fin (w.length + 1)) Unit x) =
            { cfg with tapes := { cfg.tapes with state := none, output := w } } := by
          refine MultiTapeMachine.Config.ext ?_ ?_
          · refine Turing.Cfg.ext rfl ?_
              (funext fun i => i.elim0) (funext fun i => i.elim0) rfl
            dsimp only [cfg', MultiTapeMachine.Config.step]
            simp [Turing.Action.apply_inputPos]
          · funext u
            dsimp only [cfg', MultiTapeMachine.Config.step]
            simp
        simpa only [hcfgEq] using hstep
      simp only [htr, Function.comp_def]
      have hbody : (fun b : Bool =>
          ProbOracleComp.runWith oracle
            (MultiTapeMachine.runConfigFrom (constWordPTM w)
              (fun choices => choices <$> ProbOracleComp.sample (ProbComp.uniform Bool))
              (fun op word => ProbOracleComp.query (op, word)) k cfg') s) =
          fun _ => PMF.pure
            ({ cfg with tapes := { cfg.tapes with state := none, output := w } }, s) :=
        funext hconst
      rw [hbody]
      exact PMF.bind_const _ _
    · have hjw : j = w.length := by omega
      have hhk : k = 0 := by omega
      subst hhk
      have htr (b : Bool) : (constWordPTM w).tr ⟨j, by omega⟩ cfg.tapes.inputSymbol
          cfg.tapes.workTapeSymbols cfg.answerSymbols b =
          .step (Turing.Action.idle none) (fun _ => none) (fun _ => 0) := by
        simp [constWordPTM, hlt]
      simp only [htr, MultiTapeMachine.runConfigFrom, MultiTapeMachine.Config.step_idle,
        ProbOracleComp.runWith_pure, Function.comp_def]
      have hf : ({ cfg with tapes := cfg.tapes.withState none } :
          MultiTapeMachine.Config 0 Bool (Fin (w.length + 1)) Unit x) =
          { cfg with tapes := { cfg.tapes with state := none, output := w } } := by
        refine MultiTapeMachine.Config.ext (Turing.Cfg.ext rfl rfl rfl rfl ?_) rfl
        simpa [hjw] using hout
      rw [hf]
      exact PMF.bind_const _ _

/-- `detCPAOracleAdversary (fun _ => [false]) (fun _ => [true]).choose` is realized in
constant `10` steps (independent of `n` and `pk`) and `0` oracle queries. -/
theorem computesOracleInTimeOn_detCPAOracle_choose :
    ComputesOracleInTimeOn (encProd encUnary encBits) (encChoiceOut encBits)
      (fun _ => 10)
      (fun p => (detCPAOracleAdversary (fun _ => [false]) (fun _ => [true])).choose p.1 p.2) := by
  let w : List Bool := encChoiceOut encBits ⟨⟨[false], [true]⟩, []⟩
  have hw : (10 : ℕ) = w.length + 1 := by decide
  rw [show (fun _ : ℕ × List Bool => (10 : ℕ)) = fun _ => w.length + 1 from funext fun _ => hw]
  refine ⟨inferInstance, 0, Fin (w.length + 1), inferInstance, constWordPTM w,
    fun a OracleState oracle s => ?_⟩
  have hcfg := runOracleConfigFrom_constWordPTM w (encProd encUnary encBits a) oracle s
    (w.length + 1) 0 (Nat.zero_le _)
    ((constWordPTM w).initialConfig (encProd encUnary encBits a)) rfl rfl rfl
  refine ⟨?_, ?_⟩
  · simp only [detCPAOracleAdversary, ProbOracleComp.runWith_pure,
      MultiTapePTM.runOracle_eq_map, ProbOracleComp.runWith_map, hcfg, PMF.pure_map]
    rfl
  · intro final hfinal
    rw [hcfg] at hfinal
    simp only [PMF.mem_support_pure_iff] at hfinal
    subst hfinal
    rfl

/-- `detCPAOracleAdversary (fun _ => [false]) (fun _ => [true])` breaks `parityMaskEncrypt` in
`cpaOracleGameOn` with exact advantage `1` at every `n` (with `10`-step `choose` and `1` query
in `guess`). -/
theorem advantage_cpaOracleGameOn_parityMask_detCPAOracleAdversary (n : ℕ) :
    Game.advantage
        (ProbComp.eval (cpaOracleGameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length)
          parityMaskKeyGen parityMaskEncrypt
          (detCPAOracleAdversary (fun _ => [false]) (fun _ => [true])) false n))
        (ProbComp.eval (cpaOracleGameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length)
          parityMaskKeyGen parityMaskEncrypt
          (detCPAOracleAdversary (fun _ => [false]) (fun _ => [true])) true n)) = 1 := by
  refine advantage_cpaOracleGameOn_detCPAOracleAdversary
    (fun _ _ m₀ m₁ => m₀.length == m₁.length) parityMaskKeyGen parityMaskEncrypt
    (fun _ => [false]) (fun _ => [true]) n ?_ ?_ ?_
  · intro _ _; rfl
  · intro keys _
    exact ⟨[false ^^ BitString.wordParity keys.1], by simp [parityMaskEncrypt]⟩
  · intro keys _ c₁ hc₁ hc₀
    simp only [parityMaskEncrypt, List.headD_cons, ProbComp.eval_pure,
      PMF.mem_support_pure_iff] at hc₁ hc₀
    subst hc₁
    cases BitString.wordParity keys.1 <;> simp at hc₀

/-- Concrete refutation for `parityMask`: no resource predicate admitting
`detCPAOracleAdversary (fun _ => [false]) (fun _ => [true])` at `n` can bound `cpaOracleGameOn`
advantage strictly below `1`. -/
theorem not_indistinguishableWithin_cpaOracle_parityMask {Resource : Type*}
    {Within : ℕ → Resource → WordCPAAdversary → Prop} {ε : ℕ → Resource → ℝ≥0}
    {n : ℕ} {r : Resource}
    (hadmit : Within n r (detCPAOracleAdversary (fun _ => [false]) (fun _ => [true])))
    (hε : ε n r < 1) :
    ¬ Game.IndistinguishableWithin
      (fun A m => ProbComp.eval
        (cpaOracleGameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length)
          parityMaskKeyGen parityMaskEncrypt A false m))
      (fun A m => ProbComp.eval
        (cpaOracleGameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length)
          parityMaskKeyGen parityMaskEncrypt A true m))
      Within ε :=
  Game.IndistinguishableWithin.not_of_lt n r _ hadmit (lt_of_lt_of_le hε
    (le_of_eq (advantage_cpaOracleGameOn_parityMask_detCPAOracleAdversary n).symm))

/-- Asymptotic refutation: `(parityMaskKeyGen, parityMaskEncrypt)` is not `WordINDCPAOracle`. -/
theorem not_wordINDCPAOracle_parityMask :
    ¬ WordINDCPAOracle parityMaskKeyGen parityMaskEncrypt :=
  not_wordINDCPAOracleOn_of_deterministic _ _ _ 0
    (ComputableInPolyTime.const [false]) (ComputableInPolyTime.const [true])
    (fun _ _ _ _ => rfl)
    (fun _ _ keys _ => ⟨[false ^^ BitString.wordParity keys.1], by simp [parityMaskEncrypt]⟩)
    (fun _ _ keys _ c₁ hc₁ hc₀ => by
      simp only [parityMaskEncrypt, List.headD_cons, ProbComp.eval_pure,
        PMF.mem_support_pure_iff] at hc₁ hc₀
      subst hc₁
      cases BitString.wordParity keys.1 <;> simp at hc₀)

end Cslib.Crypto.Encryption
