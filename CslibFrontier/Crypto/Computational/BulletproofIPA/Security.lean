/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.BulletproofIPA.Scheme
public import CslibFrontier.Crypto.Computational.BulletproofIPA.ForkCommon
import CslibFrontier.Crypto.Game.AttackReplay
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Languages.Probabilistic.Norm -- shake: keep
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.PowerExpect
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Computational Soundness and 1-Round Tree-Forking Extraction for Bulletproofs IPA

This module reduces computational soundness of a single Bulletproofs inner-product argument (IPA)
halving step (`2 ^ (k + 1) → 2 ^ k`) and 4-fork extraction of the 1-round (`2 → 1`) interactive
protocol to the discrete-logarithm assumption `Cslib.Crypto.PrimeOrderGroupFamily.DiscreteLog`:

1. **Single-step 4-transcript soundness (`IPAStepAdversary`, `ipaStepSoundGame`,
   `ipaStepToDLAdversary`):**
   Flattening an extracted `DLRelation` into a `VectorRelWord` delegates the generator-embedding
   reduction directly to `CslibFrontier.Crypto.Computational.DiscreteLog.VectorRelation`. Every
   uniform strict PPT step adversary wins `ipaStepSoundGame` (producing four verified
   distinct-square folded transcripts for a valid target without a consistent folded preimage
   witness) with probability bounded concretely by the discrete-logarithm advantage of
   `ipaStepToDLAdversary` plus `((len * (len + 3) / 2 + 1) / m + 3 * len / 2 ^ n)` (where
   `len = 2 * 2 ^ (k n + 1) + 1`), hence negligibly under `DiscreteLog`.
2. **1-round (`2 → 1`) interactive prover and tree-forking extractor (`IPARound1Prover`,
   `ipaRound1AcceptGameOn`, `ipaRound1AcceptGame`, `ipaTreeExtract`, `ipaExtractSuccGame`,
   `ipaTreeExtractSuccGame`, `ipaTreeExtractFailGame`, `proverToStepAdversary`):**
   Forking a two-stage prover on four fair-coin nonzero challenges (`sampleNonzeroExp`) recovers a
   valid witness whenever all four branches accept with distinct-square challenges, up to
   `ipaTreeExtractFailGame`, which reduces directly to `ipaStepSoundGame`
   (`DiscreteLog.negligible_ipaTreeExtractFailGame`).
   Extraction is coupled to `P.commit` both via the exposed definition of `ipaTreeExtract`
   (`exists_commit_of_mem_support_ipaTreeExtract`) and in `ipaExtractSuccGame` /
   `ipaTreeExtractSuccGame`, which require the extracted `targetWord` to satisfy a target predicate
   `Q` and lie in the committed-target support of `P.commit`.
   By repeated Jensen (`(E[g])^4 ≤ E[g^4]`), for every target predicate `Q`, the predicated
   single-run acceptance probability `ε` satisfies
   `ε^4 ≤ succProbability(ipaExtractSuccGame) + succProbability(ipaTreeExtractFailGame) +
   12 / (m - 1) + 4 / 2 ^ n`, specializing at `Q := fun _ _ _ => True` to `ipaRound1AcceptGame` and
   `ipaTreeExtractSuccGame`, while `honestRound1Prover_completeness` verifies acceptance `1`, zero
   extractor failure, and this extraction lower bound on an honest length-`2` prover.

## Scope

The reductions proved here cover arbitrary-dimension **single-step** 4-transcript soundness
(`2 ^ (k + 1) → 2 ^ k`) and **1-round** (`2 → 1`, `k = 1`) interactive tree-forking target-coupled
extraction with polynomial witness length `2 ^ (k n)`. Multi-round recursive tree-forking
extraction across multiple interactive challenge rounds is outside this module (tracked in #12979).

An `IPARound1Prover` takes only `(n, (d, gensWord))` with no external statement or auxiliary input,
so `targetWord` is chosen adaptively by `P.commit`. Accordingly, the 1-round extraction theorems
establish **target-predicated** 4th-power extraction (`ipaRound1AcceptGameOn` /
`ipaExtractSuccGame`) for arbitrary (including non-PPT or typed-target-induced) predicates `Q`,
rather than full witness-extended emulation (WEE). The unpredicated specializations
(`ipaRound1AcceptGame` / `ipaTreeExtractSuccGame`, at `Q := fun _ _ _ => True`) only bound
extraction of some `P.commit`-supported target; on a prover mixing `encode 0` with a nontrivial
target, isolating extraction on the nontrivial branch requires `ipaRound1AcceptGameOn` and
`ipaExtractSuccGame` with an appropriate `Q`.

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.IPAStepTranscriptWord`, `IPAStepAdversary`,
  `ipaStepSoundGame`, `ipaStepToVectorRelAdversary`, `ipaStepToDLAdversary`: 4-transcript
  single-step soundness game and reduction.
* `Cslib.Crypto.PrimeOrderGroupFamily.IPARound1Prover`, `ipaRound1AcceptGameOn`,
  `ipaRound1AcceptGame`, `ipaTreeExtract`, `ipaExtractSuccGame`, `ipaTreeExtractSuccGame`,
  `ipaTreeExtractFailGame`, `proverToStepAdversary`, `honestRound1Prover`: 1-round (`2 → 1`)
  prover, exposed 4-fork extractor, target-coupled acceptance/extraction games, and honest-prover
  instance.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.computableInPolyTime_ipaStepToVectorRelPost`,
  `Cslib.Crypto.PrimeOrderGroupFamily.isPPTOn_ipaStepToDLAdversary`,
  `succProbability_ipaStepSoundGame_le`, `DiscreteLog.negligible_ipaStepSoundGame`:
  strict-PPT single-step soundness reduction to `DiscreteLog`.
* `Cslib.Crypto.PrimeOrderGroupFamily.ipaRound1AcceptProp_iff_ipaVerifyWord`,
  `Cslib.Crypto.PrimeOrderGroupFamily.ipaRound1AcceptGame_eq_ipaVerifyWord`,
  `Cslib.Crypto.PrimeOrderGroupFamily.isPPTOn_ipaTreeExtract`,
  `Cslib.Crypto.PrimeOrderGroupFamily.exists_commit_of_mem_support_ipaTreeExtract`,
  `Cslib.Crypto.PrimeOrderGroupFamily.ipaRound1AcceptGameOn_eq_zero_of_not_Q`,
  `Cslib.Crypto.PrimeOrderGroupFamily.ipaExtractSuccGame_eq_zero_of_not_Q`,
  `isPPTOn_proverToStepAdversary`,
  `DiscreteLog.negligible_ipaTreeExtractFailGame`,
  `ipaTreeExtractFailGame_eq_zero_of_respond_foldWitness`,
  `pow_four_succProbability_ipaRound1AcceptGameOn_le`,
  `pow_four_succProbability_ipaRound1AcceptGame_le`,
  `DiscreteLog.succProbability_ipaRound1AcceptGameOn_pow_four_le`,
  `DiscreteLog.succProbability_ipaRound1AcceptGame_pow_four_le`,
  `honestRound1Prover_commit_target_eq`,
  `honestRound1Prover_completeness`: raw-word verifier equivalence for `ipaRound1AcceptGame`,
  1-round (`2 → 1`) tree-forking extractor efficiency, `P.commit`-support coupling, excluded-target
  zero-probability lemmas, failure negligibility under `DiscreteLog`, uniform-in-`Q`
  target-predicated and unpredicated 4th-power extraction bounds, and honest completeness.
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Turing.MultiTapeTM Protocols.BulletproofIPA
open scoped ENNReal NNReal BigOperators

section StepSoundness

variable (F : PrimeOrderGroupFamily)

/-- Word-level transcript tuple for one IPA halving step from dimension `2 ^ (k + 1)` to `2 ^ k`
evaluated at four challenges: target `P`, cross-terms `(L, R)`, four challenges, and four folded
witnesses. -/
@[ext] structure IPAStepTranscriptWord where
  /-- Encoded commitment target `P`. -/
  target : List Bool
  /-- Encoded cross-term pair `(L, R)`. -/
  round : IPARoundWord
  /-- Four natural-number challenges. -/
  challenges : List ℕ
  /-- Four folded word witnesses. -/
  witnesses : List IPAWitnessWord
  deriving DecidableEq

/-- Bit-string encoding of `IPAStepTranscriptWord`. -/
enc_structure encIPAStepTranscriptWord : IPAStepTranscriptWord where
  target : encBits,
  round : encIPARoundWord,
  challenges : (encList encNat),
  witnesses : (encList encIPAWitnessWord)

/-- A single-step 4-transcript IPA adversary: given `(n, d, gensWord)`, outputs an
`IPAStepTranscriptWord`. -/
abbrev IPAStepAdversary : Type :=
  ℕ → F.Desc × IPAGensWord → ProbComp IPAStepTranscriptWord

/-- Uniform strict PPT predicate for a single-step 4-transcript IPA adversary. -/
@[expose] def IPAStepAdversary.IsPPT (A : F.IPAStepAdversary) : Prop :=
  IsPPTOn (encProd encUnary (encProd F.encDesc encIPAGensWord)) encIPAStepTranscriptWord
    (fun input => A input.1 input.2)

/-- Verification predicate for a 4-transcript IPA halving step `tr` from dimension `2 ^ (k + 1)` to
`2 ^ k` relative to generator vector `gens`. -/
@[expose] noncomputable def ipaStepTranscriptsProp (d : F.Desc) (k : ℕ)
    (gens : IPAGens (ZMod (F.order d)) (F.Carrier d) (2 ^ (k + 1)))
    (tr : IPAStepTranscriptWord) : Prop :=
  ∃ (P : F.Carrier d) (round : IPARound (F.Carrier d)) (x : Fin 4 → (ZMod (F.order d))ˣ),
    Pairwise (fun i j => (x i).val ^ 2 ≠ (x j).val ^ 2) ∧
    tr.target = F.encode d P ∧
    tr.round = round.toWord F d ∧
    tr.challenges.length = 4 ∧
    tr.witnesses.length = 4 ∧
    (∀ j : Fin 4, (tr.challenges.getD j.val 0 : ZMod (F.order d)) = (x j).val) ∧
    (∀ j : Fin 4,
      (tr.witnesses.getD j.val ⟨[], []⟩).a.length = 2 ^ k ∧
      (tr.witnesses.getD j.val ⟨[], []⟩).b.length = 2 ^ k) ∧
    ∀ j : Fin 4,
      ipaCommit (ipaFoldGenerators gens (x j))
          (wordToWitness (F.order d) (2 ^ k) (tr.witnesses.getD j.val ⟨[], []⟩)) =
        ipaFoldTarget P round (x j)

/-- Single-step 4-transcript computational soundness game for Bulletproofs IPA at dimension
`2 ^ (k n + 1)`: sample generators with `ipaSampleGensWord n d (2 ^ (k n + 1))`, run `A`, and
accept when `A` outputs four verified distinct-square folded transcripts whose `ipaExtractStepWord`
result is `.relation` (equivalently, no consistent preimage witness exists). -/
@[expose] noncomputable def ipaStepSoundGame (setup : ℕ → PMF F.Desc) (k : ℕ → ℕ)
    (A : F.IPAStepAdversary) (n : ℕ) : Game := do
  let d ← setup n
  let gensWord ← ProbComp.eval (F.ipaSampleGensWord n d (2 ^ (k n + 1)))
  let tr ← ProbComp.eval (A n (d, gensWord))
  return open Classical in
    decide (∃ gens : IPAGens (ZMod (F.order d)) (F.Carrier d) (2 ^ (k n + 1)),
      gens.toWord F d = gensWord ∧
      F.ipaStepTranscriptsProp d (k n) gens tr ∧
      (F.ipaExtractStepWord d
        (tr.challenges.getD 0 0) (tr.challenges.getD 1 0)
        (tr.challenges.getD 2 0) (tr.challenges.getD 3 0)
        (tr.witnesses.getD 0 ⟨[], []⟩) (tr.witnesses.getD 1 ⟨[], []⟩)
        (tr.witnesses.getD 2 ⟨[], []⟩) (tr.witnesses.getD 3 ⟨[], []⟩)).relation?.isSome)

private lemma ipaExtractStepWord_wordToWitness_tr (d : F.Desc) {k : ℕ}
    (x : Fin 4 → (ZMod (F.order d))ˣ) (tr : IPAStepTranscriptWord)
    (hch : ∀ j : Fin 4, (tr.challenges.getD j.val 0 : ZMod (F.order d)) = (x j).val)
    (hws : ∀ j : Fin 4,
      (tr.witnesses.getD j.val ⟨[], []⟩).a.length = 2 ^ k ∧
      (tr.witnesses.getD j.val ⟨[], []⟩).b.length = 2 ^ k) :
    F.ipaExtractStepWord d (tr.challenges.getD 0 0) (tr.challenges.getD 1 0)
        (tr.challenges.getD 2 0) (tr.challenges.getD 3 0)
        (tr.witnesses.getD 0 ⟨[], []⟩) (tr.witnesses.getD 1 ⟨[], []⟩)
        (tr.witnesses.getD 2 ⟨[], []⟩) (tr.witnesses.getD 3 ⟨[], []⟩) =
      F.ipaExtractStepWord d (x 0).val.val (x 1).val.val (x 2).val.val (x 3).val.val
        (wordToWitness (F.order d) (2 ^ k) (tr.witnesses.getD 0 ⟨[], []⟩)).toWord
        (wordToWitness (F.order d) (2 ^ k) (tr.witnesses.getD 1 ⟨[], []⟩)).toWord
        (wordToWitness (F.order d) (2 ^ k) (tr.witnesses.getD 2 ⟨[], []⟩)).toWord
        (wordToWitness (F.order d) (2 ^ k) (tr.witnesses.getD 3 ⟨[], []⟩)).toWord := by
  simpa using F.ipaExtractStepWord_wordToWitness d x (fun j => tr.challenges.getD j.val 0) hch
    (fun j => tr.witnesses.getD j.val ⟨[], []⟩) hws

/-- On valid verified transcripts `(P, round, x, w')`, `ipaExtractStepWord` returns `.relation`
if and only if no common witness `w` for `P` folds to every `w' j`. -/
theorem ipaStepSound_relation_iff_not_exists_witness (d : F.Desc) {k : ℕ}
    (gens : IPAGens (ZMod (F.order d)) (F.Carrier d) (2 ^ (k + 1)))
    (P : F.Carrier d) (round : IPARound (F.Carrier d)) (x : Fin 4 → (ZMod (F.order d))ˣ)
    (hx : Pairwise (fun i j => (x i).val ^ 2 ≠ (x j).val ^ 2))
    (tr : IPAStepTranscriptWord)
    (hch : ∀ j : Fin 4, (tr.challenges.getD j.val 0 : ZMod (F.order d)) = (x j).val)
    (hws : ∀ j : Fin 4,
      (tr.witnesses.getD j.val ⟨[], []⟩).a.length = 2 ^ k ∧
      (tr.witnesses.getD j.val ⟨[], []⟩).b.length = 2 ^ k)
    (hver : ∀ j : Fin 4,
      ipaCommit (ipaFoldGenerators gens (x j))
          (wordToWitness (F.order d) (2 ^ k) (tr.witnesses.getD j.val ⟨[], []⟩)) =
        ipaFoldTarget P round (x j)) :
    (F.ipaExtractStepWord d
        (tr.challenges.getD 0 0) (tr.challenges.getD 1 0)
        (tr.challenges.getD 2 0) (tr.challenges.getD 3 0)
        (tr.witnesses.getD 0 ⟨[], []⟩) (tr.witnesses.getD 1 ⟨[], []⟩)
        (tr.witnesses.getD 2 ⟨[], []⟩) (tr.witnesses.getD 3 ⟨[], []⟩)).relation?.isSome = true ↔
      ¬ ∃ w : IPAWitness (ZMod (F.order d)) (2 ^ (k + 1)),
        ipaCommit gens w = P ∧
        ∀ j : Fin 4,
          wordToWitness (F.order d) (2 ^ k) (tr.witnesses.getD j.val ⟨[], []⟩) =
            ipaFoldWitness w (x j) := by
  rw [F.ipaExtractStepWord_wordToWitness_tr d x tr hch hws]
  constructor
  · rintro hrel ⟨w, _, hw⟩
    have hfw := F.ipaExtractStepWord_of_foldWitness d x hx w
      (fun j => wordToWitness (F.order d) (2 ^ k) (tr.witnesses.getD j.val ⟨[], []⟩)) hw
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at hfw
    rw [show (3 : Fin 4).val = 3 from rfl] at hfw
    rw [hfw] at hrel
    simp [IPAExtractResultWord.relation?] at hrel
  · intro hno
    cases hext : F.ipaExtractStepWord d (x 0).val.val (x 1).val.val (x 2).val.val
        (x 3).val.val _ _ _ _ with
    | witness wWord =>
      obtain ⟨w, _, hP, hw⟩ :=
        F.ipaExtractStepWord_witness_spec d gens P round x hx _ hver hext
      exact absurd ⟨w, hP, hw⟩ hno
    | relation relWord =>
      simp [IPAExtractResultWord.relation?]

/-- Run `ipaExtractStepWord` on the four challenges and four witnesses stored in `tr`. -/
private def trExtractWord (d : F.Desc) (tr : IPAStepTranscriptWord) : IPAExtractResultWord :=
  F.ipaExtractStepWord d
    (tr.challenges.getD 0 0) (tr.challenges.getD 1 0)
    (tr.challenges.getD 2 0) (tr.challenges.getD 3 0)
    (tr.witnesses.getD 0 ⟨[], []⟩) (tr.witnesses.getD 1 ⟨[], []⟩)
    (tr.witnesses.getD 2 ⟨[], []⟩) (tr.witnesses.getD 3 ⟨[], []⟩)

/-- Extract the optional linear-relation decomposition word from `tr`. -/
private def ipaStepRelWord? (d : F.Desc) (tr : IPAStepTranscriptWord) :
    Option IPABasisDecompWord :=
  (F.trExtractWord d tr).relation?

attribute [local fun_prop] PrimeOrderGroupFamily.computableInPolyTime_ipaExtractStepWord

@[local fun_prop]
private lemma computableInPolyTime_tr_extractStepWord {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {tr : α → IPAStepTranscriptWord}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (htr : ComputableInPolyTime tr enc encIPAStepTranscriptWord) :
    ComputableInPolyTime (fun a => F.trExtractWord (d a) (tr a))
      enc encIPAExtractResultWord := by
  realize_ppt [trExtractWord]

/-- Lift a single-step 4-transcript IPA adversary `A` to a `VectorRelAdversary` on
`2 * 2 ^ (k n + 1) + 1` generators. -/
@[expose] noncomputable def ipaStepToVectorRelAdversary (k : ℕ → ℕ) (A : F.IPAStepAdversary) :
    F.VectorRelAdversary := fun n input => do
  let gw := ipaGensFromList (2 ^ (k n + 1)) input.2
  let tr ← A n (input.1, gw)
  return (F.ipaExtractStepWord input.1
    (tr.challenges.getD 0 0) (tr.challenges.getD 1 0)
    (tr.challenges.getD 2 0) (tr.challenges.getD 3 0)
    (tr.witnesses.getD 0 ⟨[], []⟩) (tr.witnesses.getD 1 ⟨[], []⟩)
    (tr.witnesses.getD 2 ⟨[], []⟩) (tr.witnesses.getD 3 ⟨[], []⟩)).relation?.elim
    ⟨0, []⟩ ipaDecompWordToVectorRel

/-- Polynomial-time post-processing mapping `(d, tr)` to its extracted `VectorRelWord`. -/
theorem computableInPolyTime_ipaStepToVectorRelPost :
    ComputableInPolyTime
      (fun r : F.Desc × IPAStepTranscriptWord =>
        (F.ipaExtractStepWord r.1
          (r.2.challenges.getD 0 0) (r.2.challenges.getD 1 0)
          (r.2.challenges.getD 2 0) (r.2.challenges.getD 3 0)
          (r.2.witnesses.getD 0 ⟨[], []⟩) (r.2.witnesses.getD 1 ⟨[], []⟩)
          (r.2.witnesses.getD 2 ⟨[], []⟩) (r.2.witnesses.getD 3 ⟨[], []⟩)).relation?.elim
          ⟨0, []⟩ ipaDecompWordToVectorRel)
      (encProd F.encDesc encIPAStepTranscriptWord) encVectorRelWord := by
  change ComputableInPolyTime
    (fun r : F.Desc × IPAStepTranscriptWord =>
      (F.ipaStepRelWord? r.1 r.2).elim ⟨0, []⟩ ipaDecompWordToVectorRel)
    (encProd F.encDesc encIPAStepTranscriptWord) encVectorRelWord
  realize_ppt [ipaStepRelWord?, ipaDecompWordToVectorRel]

private theorem isPPTOn_ipaStepToVectorRelAdversary {k : ℕ → ℕ}
    (hk : ComputableInPolyTime (fun n => 2 ^ k n) encUnary encUnary)
    {A : F.IPAStepAdversary} (hA : A.IsPPT) :
    (F.ipaStepToVectorRelAdversary k A).IsPPT := by
  have hlen : ComputableInPolyTime (fun n => 2 ^ (k n + 1)) encUnary encUnary :=
    (by polytime : ComputableInPolyTime (fun n => 2 * 2 ^ k n) encUnary encUnary).of_enc_eq fun n =>
      by rw [Nat.pow_succ, Nat.mul_comm]
  have _ : IsPPTOn (encProd encUnary (encProd F.encDesc encIPAGensWord)) encIPAStepTranscriptWord
      (fun input => A input.1 input.2) := hA
  have _ := F.computableInPolyTime_ipaStepToVectorRelPost
  realize_ppt [VectorRelAdversary.IsPPT, ipaStepToVectorRelAdversary, ipaGensFromList,
    ipaDecompWordToVectorRel]

/-- Discrete-logarithm adversary constructed from a single-step IPA adversary `A`: embeds `h` via
`(c, β)` into `2 * 2 ^ (k n + 1) + 1` IPA generators using `vectorRelationToDLAdversary` and, when
`A` causes `ipaExtractStepWord` to output `.relation relWord`, solves the linear equation
`(c ⋅ relWord) * α + (β ⋅ relWord) = 0`. -/
noncomputable def ipaStepToDLAdversary (k : ℕ → ℕ) (A : F.IPAStepAdversary)
    (n : ℕ) (input : F.Desc × List Bool) : ProbComp (List Bool) :=
  F.vectorRelationToDLAdversary (fun n => 2 * 2 ^ (k n + 1) + 1)
    (F.ipaStepToVectorRelAdversary k A) n input

private lemma computableInPolyTime_ipaVecLen {k : ℕ → ℕ}
    (hk : ComputableInPolyTime (fun n => 2 ^ k n) encUnary encUnary) :
    ComputableInPolyTime (fun n => 2 * 2 ^ (k n + 1) + 1) encUnary encUnary := by
  have hk1 : ComputableInPolyTime (fun n => 2 ^ (k n + 1)) encUnary encUnary :=
    (by polytime : ComputableInPolyTime (fun n => 2 * 2 ^ k n) encUnary encUnary).of_enc_eq
      fun n => by rw [Nat.pow_succ, Nat.mul_comm]
  polytime

/-- `ipaStepToDLAdversary k A` is uniform strict PPT whenever `A` is uniform strict PPT and
`n ↦ 2 ^ (k n)` is computable in unary polynomial time. -/
theorem isPPTOn_ipaStepToDLAdversary {k : ℕ → ℕ}
    (hk : ComputableInPolyTime (fun n => 2 ^ k n) encUnary encUnary)
    {A : F.IPAStepAdversary} (hA : A.IsPPT) :
    IsPPTOn (encProd encUnary (encProd F.encDesc encBits)) encBits
      (fun input => F.ipaStepToDLAdversary k A input.1 input.2) :=
  F.isPPTOn_vectorRelationToDLAdversary (computableInPolyTime_ipaVecLen hk)
    (F.isPPTOn_ipaStepToVectorRelAdversary hk hA)

/-- Distributional form of `ipaStepToDLAdversary` expressed directly via public word extraction so
downstream finite-control reductions can lift through `vectorRelationToDLAdversary`. -/
theorem eval_ipaStepToDLAdversary (k : ℕ → ℕ) (A : F.IPAStepAdversary)
    (n : ℕ) (input : F.Desc × List Bool) :
    ProbComp.eval (F.ipaStepToDLAdversary k A n input) =
      ProbComp.eval (F.vectorRelationToDLAdversary (fun n => 2 * 2 ^ (k n + 1) + 1)
        (fun n inp => do
          let gw := ipaGensFromList (2 ^ (k n + 1)) inp.2
          let tr ← A n (inp.1, gw)
          return (F.ipaExtractStepWord inp.1
            (tr.challenges.getD 0 0) (tr.challenges.getD 1 0)
            (tr.challenges.getD 2 0) (tr.challenges.getD 3 0)
            (tr.witnesses.getD 0 ⟨[], []⟩) (tr.witnesses.getD 1 ⟨[], []⟩)
            (tr.witnesses.getD 2 ⟨[], []⟩) (tr.witnesses.getD 3 ⟨[], []⟩)).relation?.elim
            ⟨0, []⟩ fun rel => ⟨0, rel.a ++ rel.b ++ [rel.z]⟩)
        n input) := by
  unfold ipaStepToDLAdversary ipaStepToVectorRelAdversary ipaDecompWordToVectorRel
  rfl

private theorem ipaStepSoundGame_le_vectorRelationGame (setup : ℕ → PMF F.Desc) (k : ℕ → ℕ)
    (A : F.IPAStepAdversary) (n : ℕ) :
    Game.succProbability (F.ipaStepSoundGame setup k A n) ≤
      Game.succProbability (F.vectorRelationGame setup (fun n => 2 * 2 ^ (k n + 1) + 1)
        (F.ipaStepToVectorRelAdversary k A) n) := by
  classical
  refine ENNReal.coe_le_coe.mp ?_
  simp only [Game.coe_succProbability_ennreal, ipaStepSoundGame, vectorRelationGame,
    ipaStepToVectorRelAdversary, F.eval_ipaSampleGensWord, pmf_norm]
  refine Probability.PMF.bind_apply_mono_on_support _ _ fun d _ =>
    Probability.PMF.bind_apply_mono_on_support _ _ fun gw hgw =>
    Probability.PMF.bind_apply_mono_on_support _ _ fun tr _ => ?_
  by_cases hwin : ∃ gens : IPAGens (ZMod (F.order d)) (F.Carrier d) (2 ^ (k n + 1)),
      gens.toWord F d = ipaGensFromList (2 ^ (k n + 1)) gw ∧
      F.ipaStepTranscriptsProp d (k n) gens tr ∧ (F.trExtractWord d tr).relation?.isSome
  · obtain ⟨gens, hgens, ⟨P, rnd, x, hx, _, _, _, _, hch, hws, hver⟩, hrel⟩ := hwin
    by_cases hord : 2 * 2 ^ (k n + 1) + 1 + 2 ≤ F.order d
    · obtain ⟨v, rfl, _, _, _⟩ :=
        F.mem_support_vectorSampleGensWord n d (2 * 2 ^ (k n + 1) + 1) hord hgw
      obtain rfl : gens = F.ipaGensOfVec d (2 ^ (k n + 1)) v := F.toWord_injective d _
        (hgens.trans (F.ipaGensFromList_ofFn d _ v))
      cases hext : F.trExtractWord d tr with
      | witness _ => simp [hext, IPAExtractResultWord.relation?] at hrel
      | relation relWord =>
        obtain ⟨rel, rfl⟩ := F.ipaExtractStepWord_relation_spec d _ P rnd x hx _ hver
          ((F.ipaExtractStepWord_wordToWitness_tr d x tr hch hws).symm.trans hext)
        exact (PMF.coe_le_one _ true).trans_eq (by
          rw [decide_eq_true ⟨v, rfl, by
            change F.IsVectorRelation d v
              ((F.trExtractWord d tr).relation?.elim ⟨0, []⟩ ipaDecompWordToVectorRel)
            simpa [hext, IPAExtractResultWord.relation?] using
              F.isVectorRelation_ipaDecompWordToVectorRel d (2 ^ (k n + 1)) v rfl⟩,
          PMF.pure_apply_self])
    · rw [F.vectorSampleGensWord_of_lt n d (by omega),
        ProbComp.eval_pure, PMF.mem_support_pure_iff] at hgw
      subst hgw
      have hlen := congrArg (fun w => w.g.length) hgens
      simp only [IPAGens.toWord, ipaGensFromList, List.length_ofFn, List.take_nil,
        List.length_nil] at hlen
      exact absurd hlen (Nat.ne_of_gt (Nat.two_pow_pos _))
  · simp only [trExtractWord] at hwin
    rw [decide_eq_false hwin, PMF.pure_apply]
    simp only [Bool.true_eq_false, ↓reduceIte, zero_le]

/-- Concrete single-step 4-transcript computational soundness bound: `succProbability` of
`ipaStepSoundGame setup k A n` is at most the discrete-log success probability of
`ipaStepToDLAdversary k A` plus
`((len * (len + 3) / 2 + 1) / m + 3 * len / 2 ^ n)` (where `len = 2 * 2 ^ (k n + 1) + 1`) whenever
every supported group at `n` has order at least `m > 0`. -/
theorem succProbability_ipaStepSoundGame_le (setup : ℕ → PMF F.Desc) (k : ℕ → ℕ)
    (A : F.IPAStepAdversary) (n m : ℕ) (hm0 : 0 < m)
    (hm : ∀ d ∈ (setup n).support, m ≤ F.order d) :
    (Game.succProbability (F.ipaStepSoundGame setup k A n) : ℝ) ≤
      Game.succProbability (F.discreteLogGame setup (F.ipaStepToDLAdversary k A) n) +
        (((2 * 2 ^ (k n + 1) + 1) * (2 * 2 ^ (k n + 1) + 4) / 2 + 1 : ℕ) : ℝ) / m +
        3 * (2 * 2 ^ (k n + 1) + 1 : ℝ) / 2 ^ n := by
  have h1 : (Game.succProbability (F.ipaStepSoundGame setup k A n) : ℝ) ≤
      Game.succProbability (F.vectorRelationGame setup (fun n => 2 * 2 ^ (k n + 1) + 1)
        (F.ipaStepToVectorRelAdversary k A) n) :=
    NNReal.coe_le_coe.mpr (F.ipaStepSoundGame_le_vectorRelationGame setup k A n)
  have h2 := F.succProbability_vectorRelationGame_le setup (fun n => 2 * 2 ^ (k n + 1) + 1)
    (F.ipaStepToVectorRelAdversary k A) n m hm0 hm
  rw [show F.ipaStepToDLAdversary k A =
    F.vectorRelationToDLAdversary (fun n => 2 * 2 ^ (k n + 1) + 1)
      (F.ipaStepToVectorRelAdversary k A) from rfl]
  have hadd : 2 * 2 ^ (k n + 1) + 1 + 3 = 2 * 2 ^ (k n + 1) + 4 := by omega
  rw [hadd] at h2
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using
    h1.trans h2

/-- **Single-step 4-transcript soundness under `DiscreteLog`**: when `n ↦ 2 ^ (k n)` is
computable in unary polynomial time, every uniform strict PPT adversary succeeds in
`ipaStepSoundGame` with negligible probability under `F.DiscreteLog setup`. -/
theorem DiscreteLog.negligible_ipaStepSoundGame {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} (hDL : F.DiscreteLog setup)
    {k : ℕ → ℕ} (hk : ComputableInPolyTime (fun n => 2 ^ k n) encUnary encUnary)
    {A : F.IPAStepAdversary} (hA : A.IsPPT) :
    Negligible fun n => Game.succProbability (F.ipaStepSoundGame setup k A n) := by
  have hneg := hDL.negligible_vectorRelationGame (computableInPolyTime_ipaVecLen hk)
    (F.isPPTOn_ipaStepToVectorRelAdversary hk hA)
  negligible using fun n =>
    NNReal.coe_le_coe.mpr (F.ipaStepSoundGame_le_vectorRelationGame setup k A n)

end StepSoundness

section Round1TreeForking

variable (F : PrimeOrderGroupFamily)

/-- Two-stage malicious prover for the 1-round (`2 → 1`) Bulletproofs IPA protocol: `commit` sends
the claimed commitment word `P`, cross-terms `(L, R)`, and prover state, and `respond` answers a
scalar challenge with a length-`1` folded witness. -/
structure IPARound1Prover where
  /-- First-stage commitment `P`, cross-terms `(L, R)`, and saved state. -/
  commit : ℕ → F.Desc × IPAGensWord → ProbComp (List Bool × IPARoundWord × List Bool)
  /-- Second-stage response on saved state and challenge. -/
  respond : ℕ → F.Desc × IPAGensWord → List Bool → ℕ → ProbComp IPAWitnessWord

/-- Uniform strict PPT predicate for a 1-round malicious IPA prover. -/
@[expose] def IPARound1Prover.IsPPT {F : PrimeOrderGroupFamily} (P : F.IPARound1Prover) : Prop :=
  IsPPTOn (encProd encUnary (encProd F.encDesc encIPAGensWord))
    (encProd encBits (encProd encIPARoundWord encBits)) (fun input => P.commit input.1 input.2) ∧
  IsPPTOn (encProd (encProd encUnary (encProd F.encDesc encIPAGensWord))
      (encProd encBits encNat))
    encIPAWitnessWord (fun input => P.respond input.1.1 input.1.2 input.2.1 input.2.2)

/-- Verification predicate asserting a valid 1-round (`2 → 1`) IPA opening transcript
`(targetWord, roundWord, x, wWord)` relative to length-`2` generator vector `gens`. -/
@[expose] noncomputable def ipaRound1AcceptProp (d : F.Desc)
    (gens : IPAGens (ZMod (F.order d)) (F.Carrier d) 2)
    (targetWord : List Bool) (roundWord : IPARoundWord)
    (x : (ZMod (F.order d))ˣ) (wWord : IPAWitnessWord) : Prop :=
  ∃ (target : F.Carrier d) (round : IPARound (F.Carrier d)),
    targetWord = F.encode d target ∧
    roundWord = round.toWord F d ∧
    wWord.a.length = 1 ∧
    wWord.b.length = 1 ∧
    ipaCommit (ipaFoldGenerators (k := 0) gens x) (wordToWitness (F.order d) 1 wWord) =
      ipaFoldTarget target round x

/-- A raw 1-round transcript `(targetWord, roundWord, x, wWord)` satisfies the soundness
acceptance predicate `ipaRound1AcceptProp` if and only if `wWord` has length-`1` halves and the
membership-checked word verifier `ipaVerifyWord` accepts it. -/
theorem ipaRound1AcceptProp_iff_ipaVerifyWord (cm : CanonicalElemMembership F) (d : F.Desc)
    (gens : IPAGens (ZMod (F.order d)) (F.Carrier d) 2)
    (targetWord : List Bool) (roundWord : IPARoundWord)
    (x : (ZMod (F.order d))ˣ) (wWord : IPAWitnessWord) :
    F.ipaRound1AcceptProp d gens targetWord roundWord x wWord ↔
      wWord.a.length = 1 ∧ wWord.b.length = 1 ∧
      F.ipaVerifyWord cm d (gens.toWord F d) targetWord [x.val.val]
        ⟨[roundWord], wWord.a.getD 0 0 % F.order d, wWord.b.getD 0 0 % F.order d⟩ = true := by
  have hch : (List.ofFn fun i : Fin 1 => ((![x] i).val.val)) = [x.val.val] := rfl
  rw [← hch, F.ipaVerifyWord_eq_true_iff cm d (k := 1) gens targetWord ![x]]
  let w1 := wordToWitness (F.order d) 1 wWord
  have hvalA : wWord.a.getD 0 0 % F.order d = (w1.a 0).val := by
    simp [w1, wordToWitness, ZMod.val_natCast]
  have hvalB : wWord.b.getD 0 0 % F.order d = (w1.b 0).val := by
    simp [w1, wordToWitness, ZMod.val_natCast]
  constructor
  · rintro ⟨target, round, hT, hR, ha, hb, hEq⟩
    let pf : IPAProof (ZMod (F.order d)) (F.Carrier d) 1 := ⟨fun _ => round, w1.a 0, w1.b 0⟩
    refine ⟨ha, hb, target, pf, hT, IPAProofWord.ext ?_ hvalA hvalB, ?_⟩
    · simp [pf, IPAProof.toWord, hR]
    · have hw : (⟨fun _ => pf.finalA, fun _ => pf.finalB⟩ : IPAWitness (ZMod (F.order d)) 1) =
          w1 := by
        ext i <;> fin_cases i <;> rfl
      simp only [ipaVerify, decide_eq_true_eq, hw]
      exact hEq
  · rintro ⟨ha, hb, target, pf, hT, hpf, hv⟩
    have hR : roundWord = (pf.rounds 0).toWord F d := by
      simpa [IPAProof.toWord] using congrArg IPAProofWord.rounds hpf
    have hA : pf.finalA = w1.a 0 :=
      ZMod.val_injective _ ((congrArg IPAProofWord.finalA hpf).symm.trans hvalA)
    have hB : pf.finalB = w1.b 0 :=
      ZMod.val_injective _ ((congrArg IPAProofWord.finalB hpf).symm.trans hvalB)
    have hw : (⟨fun _ => pf.finalA, fun _ => pf.finalB⟩ : IPAWitness (ZMod (F.order d)) 1) =
        w1 := by
      ext i <;> fin_cases i <;> assumption
    simp only [ipaVerify, decide_eq_true_eq, hw] at hv
    exact ⟨target, pf.rounds 0, hT, hR, ha, hb, hv⟩

/-- Target-predicated 1-round (`2 → 1`) interactive acceptance game: sample generators via
`ipaSampleGensWord n d 2`, run `P.commit`, draw a uniform nonzero challenge `x`, run `P.respond`,
and accept when the committed target satisfies `Q d gensWord targetWord` and `ipaRound1AcceptProp`
holds. -/
@[expose] noncomputable def ipaRound1AcceptGameOn (setup : ℕ → PMF F.Desc)
    (Q : F.Desc → IPAGensWord → List Bool → Prop)
    (P : F.IPARound1Prover) (n : ℕ) : Game := do
  let d ← setup n
  let gensWord ← ProbComp.eval (F.ipaSampleGensWord n d 2)
  let (targetWord, roundWord, st) ← ProbComp.eval (P.commit n (d, gensWord))
  let x ← PMF.uniformOfFintype (ZMod (F.order d))ˣ
  let wWord ← ProbComp.eval (P.respond n (d, gensWord) st x.val.val)
  return open Classical in
    decide (Q d gensWord targetWord ∧
      ∃ gens : IPAGens (ZMod (F.order d)) (F.Carrier d) 2,
        gens.toWord F d = gensWord ∧
        F.ipaRound1AcceptProp d gens targetWord roundWord x wWord)

/-- 1-round (`2 → 1`) interactive acceptance game: specialization of `ipaRound1AcceptGameOn` with
the trivial target predicate `Q := fun _ _ _ => True`. -/
@[expose] noncomputable def ipaRound1AcceptGame (setup : ℕ → PMF F.Desc)
    (P : F.IPARound1Prover) (n : ℕ) : Game :=
  F.ipaRound1AcceptGameOn setup (fun _ _ _ => True) P n

/-- On any group family equipped with `cm : CanonicalElemMembership F`, `ipaRound1AcceptGame`
agrees identically with running the executable membership-checked word verifier `ipaVerifyWord cm`
directly on the prover's raw word outputs. -/
theorem ipaRound1AcceptGame_eq_ipaVerifyWord (cm : CanonicalElemMembership F)
    (setup : ℕ → PMF F.Desc) (P : F.IPARound1Prover) (n : ℕ) :
    F.ipaRound1AcceptGame setup P n = do
      let d ← setup n
      let gensWord ← ProbComp.eval (F.ipaSampleGensWord n d 2)
      let (targetWord, roundWord, st) ← ProbComp.eval (P.commit n (d, gensWord))
      let x ← PMF.uniformOfFintype (ZMod (F.order d))ˣ
      let wWord ← ProbComp.eval (P.respond n (d, gensWord) st x.val.val)
      return decide (wWord.a.length = 1 ∧ wWord.b.length = 1) &&
        F.ipaVerifyWord cm d gensWord targetWord [x.val.val]
          ⟨[roundWord], wWord.a.getD 0 0 % F.order d, wWord.b.getD 0 0 % F.order d⟩ := by
  refine PMF.bind_congr_on_support _ _ _ fun d _ =>
    PMF.bind_congr_on_support _ _ _ fun gensWord hgw =>
      PMF.bind_congr_on_support _ _ _ fun ⟨targetWord, roundWord, st⟩ _ =>
        PMF.bind_congr_on_support _ _ _ fun x _ =>
          PMF.bind_congr_on_support _ _ _ fun wWord _ => ?_
  congr 1
  by_cases h7 : 7 ≤ F.order d
  · obtain ⟨gens, hgens, _⟩ := F.mem_support_ipaSampleGensWord n d 2 h7 hgw
    rw [hgens]
    have hiff : (True ∧ ∃ g : IPAGens (ZMod (F.order d)) (F.Carrier d) 2,
        g.toWord F d = gens.toWord F d ∧
        F.ipaRound1AcceptProp d g targetWord roundWord x wWord) ↔
        (wWord.a.length = 1 ∧ wWord.b.length = 1) ∧
          F.ipaVerifyWord cm d (gens.toWord F d) targetWord [x.val.val]
            ⟨[roundWord], wWord.a.getD 0 0 % F.order d, wWord.b.getD 0 0 % F.order d⟩ = true := by
      constructor
      · rintro ⟨_, g, hg, hacc⟩
        rw [F.toWord_injective d 2 hg] at hacc
        obtain ⟨ha, hb, hv⟩ := (F.ipaRound1AcceptProp_iff_ipaVerifyWord cm d gens targetWord
          roundWord x wWord).mp hacc
        exact ⟨⟨ha, hb⟩, hv⟩
      · rintro ⟨⟨ha, hb⟩, hv⟩
        exact ⟨trivial, gens, rfl, (F.ipaRound1AcceptProp_iff_ipaVerifyWord cm d gens targetWord
          roundWord x wWord).mpr ⟨ha, hb, hv⟩⟩
    rw [Bool.eq_iff_iff]
    simpa only [decide_eq_true_eq, Bool.and_eq_true] using hiff
  · simp only [F.eval_ipaSampleGensWord,
      F.vectorSampleGensWord_of_lt n d (len := 2 * 2 + 1) (by omega),
      ProbComp.eval_pure, PMF.mem_support_map_iff, PMF.mem_support_pure_iff,
      exists_eq_left] at hgw
    rw [← hgw, F.ipaVerifyWord_eq_false_of_g_nil cm d _ _ _ _ rfl, Bool.and_false,
      decide_eq_false_iff_not]
    rintro ⟨_, g, hg, _⟩
    have hlen := congrArg (fun w => w.g.length) hg
    simp [IPAGens.toWord, ipaGensFromList] at hlen

/-- Single-step adversary obtained from a 1-round prover `P` by running `P.commit` once and
forking `P.respond` across four canonicalized fair-coin nonzero challenges sampled with
`F.sampleNonzeroExp`. -/
@[expose] noncomputable def proverToStepAdversary (P : F.IPARound1Prover) : F.IPAStepAdversary :=
  fun n input => do
    let (targetWord, roundWord, st) ← P.commit n input
    let xs ← OracleComp.replicate 4 (F.sampleNonzeroExp n input.1)
    let q := F.order input.1
    let x0 := xs.getD 0 0 % q
    let x1 := xs.getD 1 0 % q
    let x2 := xs.getD 2 0 % q
    let x3 := xs.getD 3 0 % q
    let w0 ← P.respond n input st x0
    let w1 ← P.respond n input st x1
    let w2 ← P.respond n input st x2
    let w3 ← P.respond n input st x3
    return ⟨targetWord, roundWord, [x0, x1, x2, x3], [w0, w1, w2, w3]⟩

/-- `proverToStepAdversary P` is uniform strict PPT whenever `P` is. -/
theorem isPPTOn_proverToStepAdversary {P : F.IPARound1Prover} (hP : P.IsPPT) :
    (F.proverToStepAdversary P).IsPPT := by
  have _ := hP.1
  have _ := hP.2
  realize_ppt [IPAStepAdversary.IsPPT, proverToStepAdversary]

/-- 4-transcript tree-forking witness extractor for a 1-round (`2 → 1`) IPA prover: forks `P`
across four fair-coin challenges, checks `allFourSquaresDistinct`, and returns
`some (targetWord, wWord)` when `ipaExtractStepWord` outputs `.witness wWord`. -/
@[expose] noncomputable def ipaTreeExtract (P : F.IPARound1Prover) (n : ℕ)
    (input : F.Desc × IPAGensWord) : ProbComp (Option (List Bool × IPAWitnessWord)) := do
  let tr ← F.proverToStepAdversary P n input
  return if allFourSquaresDistinct (F.order input.1) tr.challenges then
    (F.ipaExtractStepWord input.1
      (tr.challenges.getD 0 0) (tr.challenges.getD 1 0)
      (tr.challenges.getD 2 0) (tr.challenges.getD 3 0)
      (tr.witnesses.getD 0 ⟨[], []⟩) (tr.witnesses.getD 1 ⟨[], []⟩)
      (tr.witnesses.getD 2 ⟨[], []⟩) (tr.witnesses.getD 3 ⟨[], []⟩)).witness?.map
      (fun wWord => (tr.target, wWord))
  else none

/-- `ipaTreeExtract P` is uniform strict PPT whenever `P` is. -/
theorem isPPTOn_ipaTreeExtract {P : F.IPARound1Prover} (hP : P.IsPPT) :
    IsPPTOn (encProd encUnary (encProd F.encDesc encIPAGensWord))
      (encSilentOption (encProd encBits encIPAWitnessWord))
      (fun input => F.ipaTreeExtract P input.1 input.2) := by
  have _ : IsPPTOn (encProd encUnary (encProd F.encDesc encIPAGensWord))
      encIPAStepTranscriptWord (fun input => F.proverToStepAdversary P input.1 input.2) :=
    F.isPPTOn_proverToStepAdversary hP
  have _ := F.computableInPolyTime_ipaExtractStepWord
    (enc := encProd (encProd encUnary (encProd F.encDesc encIPAGensWord)) encIPAStepTranscriptWord)
    (d := fun p => p.1.2.1)
    (x0 := fun p => p.2.challenges.getD 0 0) (x1 := fun p => p.2.challenges.getD 1 0)
    (x2 := fun p => p.2.challenges.getD 2 0) (x3 := fun p => p.2.challenges.getD 3 0)
    (w0 := fun p => p.2.witnesses.getD 0 ⟨[], []⟩) (w1 := fun p => p.2.witnesses.getD 1 ⟨[], []⟩)
    (w2 := fun p => p.2.witnesses.getD 2 ⟨[], []⟩) (w3 := fun p => p.2.witnesses.getD 3 ⟨[], []⟩)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
  realize_ppt [ipaTreeExtract, allFourSquaresDistinct]

/-- Every non-`none` output of `F.ipaTreeExtract P n (d, gw)` witnesses four units in
`ZMod (F.order d)` with pairwise distinct squares. -/
theorem exists_four_distinct_sq_of_mem_support_ipaTreeExtract (P : F.IPARound1Prover)
    (n : ℕ) (d : F.Desc) (gw : IPAGensWord) {out : List Bool × IPAWitnessWord}
    (hout : some out ∈ (ProbComp.eval (F.ipaTreeExtract P n (d, gw))).support) :
    ∃ x : Fin 4 → (ZMod (F.order d))ˣ, Pairwise (fun i j => (x i).val ^ 2 ≠ (x j).val ^ 2) := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  simp only [ipaTreeExtract] at hout
  supp_cases hout with ⟨tr, -, htr⟩
  split_ifs at htr with hv
  obtain ⟨x, -, hx⟩ := exists_units_of_allFourSquaresDistinct hv
  exact ⟨x, hx⟩

private lemma exists_commit_of_mem_support_proverToStep (P : F.IPARound1Prover)
    (n : ℕ) (input : F.Desc × IPAGensWord) {tr : IPAStepTranscriptWord}
    (htr : tr ∈ (ProbComp.eval (F.proverToStepAdversary P n input)).support) :
    ∃ (roundWord : IPARoundWord) (st : List Bool),
      (tr.target, roundWord, st) ∈ (ProbComp.eval (P.commit n input)).support := by
  simp only [proverToStepAdversary] at htr
  supp_cases htr with ⟨⟨tw, rw, st⟩, hcom, _, _, _, _, _, _, _, _, _, _, rfl⟩
  exact ⟨rw, st, hcom⟩

/-- Every non-`none` output `some (targetWord, wWord)` of `F.ipaTreeExtract P n input` comes from
a commitment triple `(targetWord, roundWord, st)` in the support of `P.commit n input`. -/
theorem exists_commit_of_mem_support_ipaTreeExtract (P : F.IPARound1Prover)
    (n : ℕ) (input : F.Desc × IPAGensWord) {targetWord : List Bool} {wWord : IPAWitnessWord}
    (hout : some (targetWord, wWord) ∈ (ProbComp.eval (F.ipaTreeExtract P n input)).support) :
    ∃ (roundWord : IPARoundWord) (st : List Bool),
      (targetWord, roundWord, st) ∈ (ProbComp.eval (P.commit n input)).support := by
  simp only [ipaTreeExtract] at hout
  supp_cases hout with ⟨tr, htr, hret⟩
  split_ifs at hret with hsq
  obtain ⟨_, _, hpair⟩ := Option.map_eq_some_iff.mp hret.symm
  exact (Prod.mk.inj hpair).1 ▸ F.exists_commit_of_mem_support_proverToStep P n input htr

/-- Coupled target-predicated extraction success game for an extractor `E` against a 1-round prover
`P`: runs `E` on fresh length-`2` generators and accepts when `E` returns
`some (targetWord, wWord)` such that `Q d gensWord targetWord` holds, `targetWord` lies in the
committed-target support of `P.commit n (d, gensWord)`, and `wWord` encodes a valid opening `w` for
`targetWord`. -/
@[expose] noncomputable def ipaExtractSuccGame (setup : ℕ → PMF F.Desc)
    (Q : F.Desc → IPAGensWord → List Bool → Prop) (P : F.IPARound1Prover)
    (E : ℕ → F.Desc × IPAGensWord → ProbComp (Option (List Bool × IPAWitnessWord)))
    (n : ℕ) : Game := do
  let d ← setup n
  let gensWord ← ProbComp.eval (F.ipaSampleGensWord n d 2)
  let res ← ProbComp.eval (E n (d, gensWord))
  return open Classical in
    decide (∃ gens : IPAGens (ZMod (F.order d)) (F.Carrier d) 2,
      gens.toWord F d = gensWord ∧
      ∃ (targetWord : List Bool) (wWord : IPAWitnessWord),
        res = some (targetWord, wWord) ∧
        Q d gensWord targetWord ∧
        (∃ roundWord st,
          (targetWord, roundWord, st) ∈ (ProbComp.eval (P.commit n (d, gensWord))).support) ∧
        ∃ (target : F.Carrier d) (w : IPAWitness (ZMod (F.order d)) 2),
          F.encode d target = targetWord ∧ w.toWord = wWord ∧ ipaCommit gens w = target)

/-- Coupled extraction success game for `ipaTreeExtract`: runs `ipaTreeExtract P` on fresh
length-`2` generators and accepts when it returns `some (targetWord, wWord)` where `targetWord`
lies in the committed-target support of `P.commit` and `wWord` encodes a valid opening `w` for
`targetWord`. -/
@[expose] noncomputable def ipaTreeExtractSuccGame (setup : ℕ → PMF F.Desc)
    (P : F.IPARound1Prover) (n : ℕ) : Game :=
  F.ipaExtractSuccGame setup (fun _ _ _ => True) P (F.ipaTreeExtract P) n

/-- If no commitment emitted by `P.commit n (d, gw)` satisfies `Q d gw targetWord`, then
`ipaRound1AcceptGameOn setup Q P n` succeeds with probability `0`. -/
theorem ipaRound1AcceptGameOn_eq_zero_of_not_Q (setup : ℕ → PMF F.Desc)
    (Q : F.Desc → IPAGensWord → List Bool → Prop) (P : F.IPARound1Prover) (n : ℕ)
    (hQ : ∀ d ∈ (setup n).support,
      ∀ gw ∈ (ProbComp.eval (F.ipaSampleGensWord n d 2)).support,
      ∀ tw rw st, (tw, rw, st) ∈ (ProbComp.eval (P.commit n (d, gw))).support →
        ¬ Q d gw tw) :
    Game.succProbability (F.ipaRound1AcceptGameOn setup Q P n) = 0 := by
  classical
  refine Game.succProbability_eq_zero_of_support fun b hb => ?_
  supp_cases hb [ipaRound1AcceptGameOn] with ⟨d, hd, gw, hgw, ⟨tw, rw, st⟩, hcom, _, _, _, _, rfl⟩
  exact decide_eq_false fun h => hQ d hd gw hgw tw rw st hcom h.1

/-- If no commitment emitted by `P.commit n (d, gw)` satisfies `Q d gw targetWord`, then
`ipaExtractSuccGame setup Q P E n` succeeds with probability `0` for every extractor `E`. -/
theorem ipaExtractSuccGame_eq_zero_of_not_Q (setup : ℕ → PMF F.Desc)
    (Q : F.Desc → IPAGensWord → List Bool → Prop) (P : F.IPARound1Prover)
    (E : ℕ → F.Desc × IPAGensWord → ProbComp (Option (List Bool × IPAWitnessWord))) (n : ℕ)
    (hQ : ∀ d ∈ (setup n).support,
      ∀ gw ∈ (ProbComp.eval (F.ipaSampleGensWord n d 2)).support,
      ∀ tw rw st, (tw, rw, st) ∈ (ProbComp.eval (P.commit n (d, gw))).support →
        ¬ Q d gw tw) :
    Game.succProbability (F.ipaExtractSuccGame setup Q P E n) = 0 := by
  classical
  refine Game.succProbability_eq_zero_of_support fun b hb => ?_
  supp_cases hb [ipaExtractSuccGame] with ⟨d, hd, gw, hgw, _, _, rfl⟩
  refine decide_eq_false ?_
  rintro ⟨_, _, tw, _, _, hQt, ⟨rw, st, hcom⟩, _⟩
  exact hQ d hd gw hgw tw rw st hcom hQt

/-- Tree-extraction failure game for `ipaTreeExtract`: runs `proverToStepAdversary P` on fresh
length-`2` generators and accepts when all four forked transcripts pass verification with valid
distinct-square challenges yet `ipaExtractStepWord` returns `.relation` instead of a valid
witness. -/
@[expose] noncomputable def ipaTreeExtractFailGame (setup : ℕ → PMF F.Desc)
    (P : F.IPARound1Prover) (n : ℕ) : Game := do
  let d ← setup n
  let gensWord ← ProbComp.eval (F.ipaSampleGensWord n d 2)
  let tr ← ProbComp.eval (F.proverToStepAdversary P n (d, gensWord))
  return open Classical in
    decide (∃ gens : IPAGens (ZMod (F.order d)) (F.Carrier d) 2,
      gens.toWord F d = gensWord ∧
      F.ipaStepTranscriptsProp d 0 gens tr ∧
      (F.ipaExtractStepWord d
        (tr.challenges.getD 0 0) (tr.challenges.getD 1 0)
        (tr.challenges.getD 2 0) (tr.challenges.getD 3 0)
        (tr.witnesses.getD 0 ⟨[], []⟩) (tr.witnesses.getD 1 ⟨[], []⟩)
        (tr.witnesses.getD 2 ⟨[], []⟩) (tr.witnesses.getD 3 ⟨[], []⟩)).relation?.isSome)

/-- `ipaTreeExtractFailGame` is definitionally `ipaStepSoundGame` played by
`proverToStepAdversary P` at depth `0` (vector length `2`). -/
theorem ipaTreeExtractFailGame_eq_ipaStepSoundGame (setup : ℕ → PMF F.Desc)
    (P : F.IPARound1Prover) (n : ℕ) :
    F.ipaTreeExtractFailGame setup P n =
      F.ipaStepSoundGame setup (fun _ => 0) (F.proverToStepAdversary P) n := by
  rfl

/-- **1-round tree-extraction failure negligibility under `DiscreteLog`**: any uniform strict PPT
1-round prover causes `ipaTreeExtractFailGame` with negligible probability under
`F.DiscreteLog setup`. -/
theorem DiscreteLog.negligible_ipaTreeExtractFailGame {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} (hDL : F.DiscreteLog setup)
    {P : F.IPARound1Prover} (hP : P.IsPPT) :
    Negligible fun n => Game.succProbability (F.ipaTreeExtractFailGame setup P n) := by
  simp_rw [F.ipaTreeExtractFailGame_eq_ipaStepSoundGame]
  exact hDL.negligible_ipaStepSoundGame (k := fun _ => 0) (.const 1)
    (F.isPPTOn_proverToStepAdversary hP)

/-- Any 1-round (`2 → 1`) prover whose second-stage response deterministically folds a single
length-`2` witness `w` for each supported `(d, gw)` causes `ipaTreeExtractFailGame` to succeed with
probability `0`. -/
theorem ipaTreeExtractFailGame_eq_zero_of_respond_foldWitness (setup : ℕ → PMF F.Desc)
    (P : F.IPARound1Prover) (n : ℕ)
    (hresp : ∀ d ∈ (setup n).support,
      ∀ gw ∈ (ProbComp.eval (F.ipaSampleGensWord n d 2)).support,
      ∃ w : IPAWitness (ZMod (F.order d)) 2, ∀ st x,
        P.respond n (d, gw) st x = pure (ipaFoldWitnessWord (F.order d) w.toWord x)) :
    Game.succProbability (F.ipaTreeExtractFailGame setup P n) = 0 := by
  refine Game.succProbability_eq_zero_of_support fun b hb => ?_
  supp_cases hb [ipaTreeExtractFailGame, proverToStepAdversary] with
    ⟨d, hd, gw, hgw, _, ⟨⟨_, _, st⟩, _, xs, _, w0, hw0, w1, hw1, w2, hw2, w3, hw3, rfl⟩, rfl⟩
  obtain ⟨w, hw⟩ := hresp d hd gw hgw
  simp only [hw, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hw0 hw1 hw2 hw3
  rw [hw0, hw1, hw2, hw3]
  simp only [List.getD_cons_zero, List.getD_cons_succ, decide_eq_false_iff_not]
  rintro ⟨_, _, ⟨_, _, x, hx, _, _, _, _, hch, _, _⟩, hrel⟩
  have hxv (j : Fin 4) : xs.getD j.val 0 % F.order d = (x j).val.val := by
    have hchj := hch j
    have hv : ((xs.getD j.val 0 % F.order d : ℕ) : ZMod (F.order d)) = (x j).val := by
      fin_cases j <;> simpa [ZMod.natCast_mod] using hchj
    exact ((congrArg ZMod.val hv).symm.trans
      (ZMod.val_natCast_of_lt (Nat.mod_lt _ (F.prime_order d).pos))).symm
  have hwf (j : Fin 4) :
      ipaFoldWitnessWord (F.order d) w.toWord (xs.getD j.val 0 % F.order d) =
        (ipaFoldWitness (k := 0) w (x j)).toWord := by
    rw [hxv j, ipaFoldWitnessWord_toWord (k := 0) w (x j)]
  have hstep := F.ipaExtractStepWord_of_foldWitness d (k := 0) x hx w
    (fun j => ipaFoldWitness (k := 0) w (x j)) (fun _ => rfl)
  simp only [← hwf, ← hxv, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 4).val = 3 from rfl] at hstep
  rw [hstep] at hrel
  simp [IPAExtractResultWord.relation?] at hrel

private noncomputable def forkProbGame (setup : ℕ → PMF F.Desc)
    (Q : F.Desc → IPAGensWord → List Bool → Prop)
    (P : F.IPARound1Prover) (n : ℕ) : Game := do
  let d ← setup n
  let gensWord ← ProbComp.eval (F.ipaSampleGensWord n d 2)
  let tr ← ProbComp.eval (F.proverToStepAdversary P n (d, gensWord))
  return open Classical in
    decide (Q d gensWord tr.target ∧
      ∃ gens : IPAGens (ZMod (F.order d)) (F.Carrier d) 2,
        gens.toWord F d = gensWord ∧ F.ipaStepTranscriptsProp d 0 gens tr)

private lemma ipaStepTranscriptsProp_of_four_round1Accept (d : F.Desc) (gw : IPAGensWord)
    (tw : List Bool) (rw : IPARoundWord) (f : Fin 4 → (ZMod (F.order d))ˣ)
    (hsq : Pairwise fun i j : Fin 4 => (f i : ZMod (F.order d)) ^ 2 ≠ (f j : ZMod (F.order d)) ^ 2)
    (w0 w1 w2 w3 : IPAWitnessWord)
    (hacc : ∀ j : Fin 4, ∃ g : IPAGens (ZMod (F.order d)) (F.Carrier d) 2,
      g.toWord F d = gw ∧ F.ipaRound1AcceptProp d g tw rw (f j) (![w0, w1, w2, w3] j)) :
    ∃ gens : IPAGens (ZMod (F.order d)) (F.Carrier d) 2,
      gens.toWord F d = gw ∧ F.ipaStepTranscriptsProp d 0 gens
        ⟨tw, rw, [(f 0 : ZMod (F.order d)).val, (f 1 : ZMod (F.order d)).val,
          (f 2 : ZMod (F.order d)).val, (f 3 : ZMod (F.order d)).val], [w0, w1, w2, w3]⟩ := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  obtain ⟨gens, hgens, t0, r0, ht0, hr0, _, _, _⟩ := hacc 0
  have injR : ∀ {a b : IPARound (F.Carrier d)}, a.toWord F d = b.toWord F d → a = b :=
    fun {a b} hab => by
      cases a; cases b
      exact congrArg₂ IPARound.mk (F.encode_injective d (congrArg IPARoundWord.leftCommit hab))
        (F.encode_injective d (congrArg IPARoundWord.rightCommit hab))
  refine ⟨gens, hgens, t0, r0, f, hsq, ht0, hr0, rfl, rfl, (fun j => by fin_cases j <;> simp),
    (fun j => by obtain ⟨_, _, _, _, _, _, ha, hb, _⟩ := hacc j; fin_cases j <;> exact ⟨ha, hb⟩),
    fun j => by
      obtain ⟨gj, hgj, tj, rj, htj, hrj, _, _, hv⟩ := hacc j
      rw [F.toWord_injective d 2 (hgj.trans hgens.symm), F.encode_injective d (htj.symm.trans ht0),
        injR (hrj.symm.trans hr0)] at hv
      fin_cases j <;> exact hv⟩

private theorem pow_four_ipaRound1Accept_inner_le (Q : F.Desc → IPAGensWord → List Bool → Prop)
    (P : F.IPARound1Prover) (n : ℕ) (d : F.Desc) (gw : IPAGensWord) (tw : List Bool)
    (rw : IPARoundWord) (st : List Bool) :
    ((((PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun x =>
        (ProbComp.eval (P.respond n (d, gw) st x.val.val)).bind fun wWord =>
        PMF.pure (open Classical in decide (Q d gw tw ∧
          ∃ gens : IPAGens (ZMod (F.order d)) (F.Carrier d) 2,
            gens.toWord F d = gw ∧ F.ipaRound1AcceptProp d gens tw rw x wWord))) true).toReal) ^ 4 ≤
      (((ProbComp.eval (OracleComp.replicate 4 (F.sampleNonzeroExp n d))).bind fun xs =>
        (ProbComp.eval (P.respond n (d, gw) st (xs.getD 0 0 % F.order d))).bind fun w0 =>
        (ProbComp.eval (P.respond n (d, gw) st (xs.getD 1 0 % F.order d))).bind fun w1 =>
        (ProbComp.eval (P.respond n (d, gw) st (xs.getD 2 0 % F.order d))).bind fun w2 =>
        (ProbComp.eval (P.respond n (d, gw) st (xs.getD 3 0 % F.order d))).bind fun w3 =>
        PMF.pure (open Classical in decide (Q d gw tw ∧
          ∃ gens : IPAGens (ZMod (F.order d)) (F.Carrier d) 2,
            gens.toWord F d = gw ∧ F.ipaStepTranscriptsProp d 0 gens
              ⟨tw, rw, [xs.getD 0 0 % F.order d, xs.getD 1 0 % F.order d,
                xs.getD 2 0 % F.order d, xs.getD 3 0 % F.order d], [w0, w1, w2, w3]⟩)))
        true).toReal + (12 / ((F.order d : ℝ) - 1) + 4 / (2 : ℝ) ^ n) := by
  classical
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  let br (x : (ZMod (F.order d))ˣ) : PMF Bool :=
    (ProbComp.eval (P.respond n (d, gw) st x.val.val)).bind fun wWord =>
      PMF.pure (decide (Q d gw tw ∧
        ∃ gens : IPAGens (ZMod (F.order d)) (F.Carrier d) 2,
          gens.toWord F d = gw ∧ F.ipaRound1AcceptProp d gens tw rw x wWord))
  let K (y : Fin 4 → ZMod (F.order d)) : PMF Bool :=
    (ProbComp.eval (P.respond n (d, gw) st (y 0).val)).bind fun w0 =>
    (ProbComp.eval (P.respond n (d, gw) st (y 1).val)).bind fun w1 =>
    (ProbComp.eval (P.respond n (d, gw) st (y 2).val)).bind fun w2 =>
    (ProbComp.eval (P.respond n (d, gw) st (y 3).val)).bind fun w3 =>
    PMF.pure (decide (Q d gw tw ∧
      ∃ gens : IPAGens (ZMod (F.order d)) (F.Carrier d) 2,
        gens.toWord F d = gw ∧ F.ipaStepTranscriptsProp d 0 gens
          ⟨tw, rw, [(y 0).val, (y 1).val, (y 2).val, (y 3).val], [w0, w1, w2, w3]⟩))
  have hfork := F.pow_four_uniformUnits_bind_le_sampleNonzeroExp_four n d br K fun f hsq => by
    rw [Fin.prod_univ_four, ← Probability.PMF.toReal_bind_and4]
    refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
    simp only [br, K, PMF.bind_bind, PMF.pure_bind]
    refine Probability.PMF.bind_apply_mono_on_support _ true fun w0 _ =>
      Probability.PMF.bind_apply_mono_on_support _ true fun w1 _ =>
      Probability.PMF.bind_apply_mono_on_support _ true fun w2 _ =>
      Probability.PMF.bind_apply_mono_on_support _ true fun w3 _ => ?_
    simp only [PMF.pure_apply, Bool.true_eq, Bool.and_eq_true, decide_eq_true_eq]
    split_ifs with hA hB
    all_goals first | exact le_rfl | exact zero_le | (
      rcases hA with ⟨⟨⟨⟨hQ, h0⟩, ⟨_, h1⟩⟩, ⟨_, h2⟩⟩, ⟨_, h3⟩⟩
      exact absurd ⟨hQ, F.ipaStepTranscriptsProp_of_four_round1Accept d gw tw rw f hsq w0 w1 w2 w3
        fun j => by fin_cases j <;> assumption⟩ hB)
  rw [PMF.iid_map, PMF.bind_map] at hfork
  rw [ProbComp.eval_replicate_iid, PMF.bind_map]
  refine hfork.trans_eq ?_
  rw [add_assoc]
  congr 2
  refine congrArg (· true) (Probability.PMF.bind_congr_on_support _ _ _ fun y _ => ?_)
  simp only [K, Function.comp_apply, ZMod.val_natCast, List.ofFn_succ, List.ofFn_zero,
    List.getD_cons_zero, List.getD_cons_succ, Fin.isValue]
  rfl

private lemma forkProb_point_cases (d : F.Desc) (gw : IPAGensWord) (tr : IPAStepTranscriptWord)
    (htr : ∃ gens : IPAGens (ZMod (F.order d)) (F.Carrier d) 2,
      gens.toWord F d = gw ∧ F.ipaStepTranscriptsProp d 0 gens tr) :
    (∃ gens : IPAGens (ZMod (F.order d)) (F.Carrier d) 2, gens.toWord F d = gw ∧
        ∃ wWord : IPAWitnessWord,
          (if allFourSquaresDistinct (F.order d) tr.challenges then
            (F.ipaExtractStepWord d (tr.challenges.getD 0 0) (tr.challenges.getD 1 0)
              (tr.challenges.getD 2 0) (tr.challenges.getD 3 0)
              (tr.witnesses.getD 0 ⟨[], []⟩) (tr.witnesses.getD 1 ⟨[], []⟩)
              (tr.witnesses.getD 2 ⟨[], []⟩) (tr.witnesses.getD 3 ⟨[], []⟩)).witness?.map
              (fun wWord => (tr.target, wWord))
          else none) = some (tr.target, wWord) ∧
          ∃ (target : F.Carrier d) (w : IPAWitness (ZMod (F.order d)) 2),
            F.encode d target = tr.target ∧ w.toWord = wWord ∧ ipaCommit gens w = target) ∨
      (∃ gens : IPAGens (ZMod (F.order d)) (F.Carrier d) 2, gens.toWord F d = gw ∧
        F.ipaStepTranscriptsProp d 0 gens tr ∧ (F.ipaStepRelWord? d tr).isSome) := by
  obtain ⟨gens, hgens, ⟨target, round, x, hx, htrg, hrnd, hlenC, hlenW, hch, hws, hver⟩⟩ := htr
  have hvc : allFourSquaresDistinct (F.order d) tr.challenges = true :=
    allFourSquaresDistinct_of_units x hx hlenC hch
  let w' : Fin 4 → IPAWitness (ZMod (F.order d)) (2 ^ 0) :=
    fun j => wordToWitness (F.order d) (2 ^ 0) (tr.witnesses.getD j.val ⟨[], []⟩)
  change ∀ j : Fin 4, ipaCommit (ipaFoldGenerators gens (x j)) (w' j) =
    ipaFoldTarget target round (x j) at hver
  have hrw : F.trExtractWord d tr =
      F.ipaExtractStepWord d (x 0).val.val (x 1).val.val (x 2).val.val (x 3).val.val
        (w' 0).toWord (w' 1).toWord (w' 2).toWord (w' 3).toWord :=
    F.ipaExtractStepWord_wordToWitness_tr d x tr hch hws
  cases hext : F.trExtractWord d tr with
  | witness wWord =>
    obtain ⟨w, hw, hcom, _⟩ :=
      F.ipaExtractStepWord_witness_spec d gens target round x hx w' hver (hrw.symm.trans hext)
    left; refine ⟨gens, hgens, wWord, ?_, target, w, htrg.symm, hw, hcom⟩
    change (if allFourSquaresDistinct (F.order d) tr.challenges then
      (F.trExtractWord d tr).witness?.map (fun wWord => (tr.target, wWord)) else none) = _
    simp [hvc, hext, IPAExtractResultWord.witness?]
  | relation relWord =>
    right
    refine ⟨gens, hgens,
      ⟨target, round, x, hx, htrg, hrnd, hlenC, hlenW, hch, hws, hver⟩, ?_⟩
    simp [ipaStepRelWord?, hext, IPAExtractResultWord.relation?]

private theorem forkProb_le_succ_add_fail (setup : ℕ → PMF F.Desc)
    (Q : F.Desc → IPAGensWord → List Bool → Prop) (P : F.IPARound1Prover) (n : ℕ) :
    Game.succProbability (F.forkProbGame setup Q P n) ≤
      Game.succProbability (F.ipaExtractSuccGame setup Q P (F.ipaTreeExtract P) n) +
        Game.succProbability (F.ipaTreeExtractFailGame setup P n) := by
  classical
  let μ : PMF (F.Desc × IPAGensWord × IPAStepTranscriptWord) := do
    let d ← setup n
    let gensWord ← ProbComp.eval (F.ipaSampleGensWord n d 2)
    let tr ← ProbComp.eval (F.proverToStepAdversary P n (d, gensWord))
    return (d, gensWord, tr)
  have hfp : F.forkProbGame setup Q P n = μ.bind fun p => PMF.pure (decide
      (Q p.1 p.2.1 p.2.2.target ∧
        ∃ gens : IPAGens (ZMod (F.order p.1)) (F.Carrier p.1) 2,
          gens.toWord F p.1 = p.2.1 ∧ F.ipaStepTranscriptsProp p.1 0 gens p.2.2)) := by
    simp [forkProbGame, μ, pmf_norm]
  have hfail : F.ipaTreeExtractFailGame setup P n = μ.bind fun p => PMF.pure (decide
      (∃ gens : IPAGens (ZMod (F.order p.1)) (F.Carrier p.1) 2,
        gens.toWord F p.1 = p.2.1 ∧ F.ipaStepTranscriptsProp p.1 0 gens p.2.2 ∧
        (F.ipaStepRelWord? p.1 p.2.2).isSome)) := by
    simp [ipaTreeExtractFailGame, ipaStepRelWord?, trExtractWord, μ, pmf_norm]
  have hsucc : F.ipaExtractSuccGame setup Q P (F.ipaTreeExtract P) n = μ.bind fun p =>
      PMF.pure (open Classical in decide
        (∃ gens : IPAGens (ZMod (F.order p.1)) (F.Carrier p.1) 2,
          gens.toWord F p.1 = p.2.1 ∧
          ∃ (targetWord : List Bool) (wWord : IPAWitnessWord),
            (if allFourSquaresDistinct (F.order p.1) p.2.2.challenges then
              (F.ipaExtractStepWord p.1 (p.2.2.challenges.getD 0 0) (p.2.2.challenges.getD 1 0)
                (p.2.2.challenges.getD 2 0) (p.2.2.challenges.getD 3 0)
                (p.2.2.witnesses.getD 0 ⟨[], []⟩) (p.2.2.witnesses.getD 1 ⟨[], []⟩)
                (p.2.2.witnesses.getD 2 ⟨[], []⟩)
                (p.2.2.witnesses.getD 3 ⟨[], []⟩)).witness?.map (fun wWord => (p.2.2.target, wWord))
            else none) = some (targetWord, wWord) ∧
            Q p.1 p.2.1 targetWord ∧
            (∃ roundWord st,
              (targetWord, roundWord, st) ∈ (ProbComp.eval (P.commit n (p.1, p.2.1))).support) ∧
            ∃ (target : F.Carrier p.1) (w : IPAWitness (ZMod (F.order p.1)) 2),
              F.encode p.1 target = targetWord ∧ w.toWord = wWord ∧
              ipaCommit gens w = target)) := by
    dsimp only [ipaExtractSuccGame, ipaTreeExtract, μ]
    simp only [pmf_norm]
  rw [hfp, hsucc, hfail]
  refine Game.succProbability_bind_pure_le_add μ ?_
  rintro ⟨d, gw, tr⟩ hmem htr
  simp only [decide_eq_true_eq] at htr ⊢
  have htr_supp : tr ∈ (ProbComp.eval (F.proverToStepAdversary P n (d, gw))).support := by
    supp_cases hmem [μ] with ⟨_, _, _, _, _, htr', rfl, rfl, rfl⟩
    exact htr'
  rcases F.forkProb_point_cases d gw tr htr.2 with
      ⟨gens, hgens, wWord, hres, target, w, hT, hW, hC⟩ | hrel
  · exact Or.inl ⟨gens, hgens, tr.target, wWord, hres, htr.1,
      F.exists_commit_of_mem_support_proverToStep P n (d, gw) htr_supp, target, w, hT, hW, hC⟩
  · exact Or.inr hrel

private theorem pow_four_ipaRound1AcceptGameOn_le_forkProb_err (setup : ℕ → PMF F.Desc)
    (Q : F.Desc → IPAGensWord → List Bool → Prop) (P : F.IPARound1Prover) (n : ℕ)
    {err : F.Desc → ℝ} {B : ℝ}
    (herr0 : ∀ d ∈ (setup n).support, 0 ≤ err d) (herr1 : ∀ d ∈ (setup n).support, err d ≤ 1)
    (herrB : ∀ d ∈ (setup n).support,
      min 1 (12 / ((F.order d : ℝ) - 1) + 4 / (2 : ℝ) ^ n) ≤ err d)
    (hE : ∑' d, ((setup n) d).toReal * err d ≤ B) :
    (Game.succProbability (F.ipaRound1AcceptGameOn setup Q P n) : ℝ) ^ 4 ≤
      Game.succProbability (F.forkProbGame setup Q P n) + B := by
  classical
  have hpow : ((F.ipaRound1AcceptGameOn setup Q P n) true).toReal ^ 4 ≤
      ((F.forkProbGame setup Q P n) true).toReal + ∑' d, ((setup n) d).toReal * err d := by
    simp only [ipaRound1AcceptGameOn, forkProbGame, proverToStepAdversary, pmf_norm]
    simpa only [pow_one] using Probability.PMF.pow_four_pow_bind_bool_le_expect (setup n) 1
      _ _ herr0 herr1 fun d hd =>
      Probability.PMF.pow_four_pow_bind_bool_min_le _ 1 _ _ (herrB d hd) fun gw _ =>
        Probability.PMF.pow_four_pow_bind_bool_le _ 1 _ _ fun ⟨tw, rw, st⟩ _ => by
          simpa only [pow_one] using F.pow_four_ipaRound1Accept_inner_le Q P n d gw tw rw st
  rw [Game.coe_succProbability, Game.coe_succProbability]
  linarith

/-- **Target-predicated 1-round (`2 → 1`) tree-forking extraction inequality**: for any target
predicate `Q` (including non-PPT or typed-target-induced predicates), 1-round prover `P`, and lower
bound `1 < m ≤ F.order d` across `(setup n).support`, single-run acceptance `ε` on targets
satisfying `Q` and coupled 4-fork extraction satisfy `ε^4 ≤ succProb(ipaExtractSuccGame) +
succProb(ipaTreeExtractFailGame) + 12 / (m - 1) + 4 / 2 ^ n`. Because `IPARound1Prover` takes no
external statement or auxiliary input and emits `targetWord` adaptively in `P.commit`, this is
target-predicated extraction rather than full witness-extended emulation (WEE). -/
theorem pow_four_succProbability_ipaRound1AcceptGameOn_le (setup : ℕ → PMF F.Desc)
    (Q : F.Desc → IPAGensWord → List Bool → Prop) (P : F.IPARound1Prover) (n m : ℕ) (hm1 : 1 < m)
    (hm : ∀ d ∈ (setup n).support, m ≤ F.order d) :
    (Game.succProbability (F.ipaRound1AcceptGameOn setup Q P n) : ℝ) ^ 4 ≤
      Game.succProbability (F.ipaExtractSuccGame setup Q P (F.ipaTreeExtract P) n) +
        Game.succProbability (F.ipaTreeExtractFailGame setup P n) +
        12 / ((m : ℝ) - 1) + 4 / 2 ^ n := by
  let B : ℝ := 12 / ((m : ℝ) - 1) + 4 / (2 : ℝ) ^ n
  have hmpos : 0 < (m : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hm1)
  by_cases hB1 : 1 ≤ B
  · have h1 : (Game.succProbability (F.ipaRound1AcceptGameOn setup Q P n) : ℝ) ^ 4 ≤ 1 :=
      pow_le_one₀ (NNReal.coe_nonneg _) (by exact_mod_cast Game.succProbability_le_one _)
    linarith [NNReal.coe_nonneg (Game.succProbability
        (F.ipaExtractSuccGame setup Q P (F.ipaTreeExtract P) n)),
      NNReal.coe_nonneg (Game.succProbability (F.ipaTreeExtractFailGame setup P n))]
  · have hle := F.pow_four_ipaRound1AcceptGameOn_le_forkProb_err setup Q P n (err := fun _ => B)
      (B := B) (fun _ _ => by positivity) (fun _ _ => le_of_not_ge hB1)
      (fun d hd => (min_le_right _ _).trans (add_le_add
        (div_le_div_of_nonneg_left (by norm_num) hmpos
          (sub_le_sub_right (by exact_mod_cast hm d hd) 1)) le_rfl))
      (by rw [tsum_mul_right, Probability.PMF.tsum_toReal, one_mul])
    have hfp : (Game.succProbability (F.forkProbGame setup Q P n) : ℝ) ≤
        Game.succProbability (F.ipaExtractSuccGame setup Q P (F.ipaTreeExtract P) n) +
          Game.succProbability (F.ipaTreeExtractFailGame setup P n) := by
      simpa only [NNReal.coe_add] using
        NNReal.coe_le_coe.mpr (F.forkProb_le_succ_add_fail setup Q P n)
    linarith

/-- **Unpredicated 1-round (`2 → 1`) tree-forking extraction inequality**: `Q := fun _ _ _ => True`
specialization of `pow_four_succProbability_ipaRound1AcceptGameOn_le`, bounding extraction of some
`P.commit`-supported target. Because `IPARound1Prover` has no external statement or auxiliary input
and this is not full WEE, isolating extraction on a specific target branch of a mixed prover
requires `pow_four_succProbability_ipaRound1AcceptGameOn_le` with an appropriate `Q`. -/
theorem pow_four_succProbability_ipaRound1AcceptGame_le (setup : ℕ → PMF F.Desc)
    (P : F.IPARound1Prover) (n m : ℕ) (hm1 : 1 < m)
    (hm : ∀ d ∈ (setup n).support, m ≤ F.order d) :
    (Game.succProbability (F.ipaRound1AcceptGame setup P n) : ℝ) ^ 4 ≤
      Game.succProbability (F.ipaTreeExtractSuccGame setup P n) +
        Game.succProbability (F.ipaTreeExtractFailGame setup P n) +
        12 / ((m : ℝ) - 1) + 4 / 2 ^ n :=
  F.pow_four_succProbability_ipaRound1AcceptGameOn_le setup (fun _ _ _ => True) P n m hm1 hm

/-- **Uniform target-predicated asymptotic 1-round (`2 → 1`) extraction under `DiscreteLog`**:
for any uniform strict PPT 1-round prover `P`, there exists a single negligible slack `ν`
(independent of the target predicate `Q`) such that `(ε_accept(Q, n)) ^ 4 ≤
succProb(ipaExtractSuccGame setup Q P (ipaTreeExtract P) n) + ν n` simultaneously for every target
predicate `Q` and every `n`. Because `IPARound1Prover` takes no external statement or auxiliary
input, this is target-predicated extraction rather than full witness-extended emulation (WEE). -/
theorem DiscreteLog.succProbability_ipaRound1AcceptGameOn_pow_four_le
    {F : PrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc} (hDL : F.DiscreteLog setup)
    {P : F.IPARound1Prover} (hP : P.IsPPT) :
    ∃ ν : ℕ → ℝ≥0, Negligible ν ∧
      ∀ (Q : F.Desc → IPAGensWord → List Bool → Prop) (n : ℕ),
        (Game.succProbability (F.ipaRound1AcceptGameOn setup Q P n) : ℝ) ^ 4 ≤
          Game.succProbability (F.ipaExtractSuccGame setup Q P (F.ipaTreeExtract P) n) + ν n := by
  have hfail := hDL.negligible_ipaTreeExtractFailGame hP
  have htriv := hDL _ F.isPPTOn_dlogZeroGuesser
  let err (n : ℕ) : ℝ≥0 :=
    24 * Game.succProbability (F.discreteLogGame setup F.dlogZeroGuesser n) +
      (4 : ℝ≥0) / 2 ^ n
  have herr : Negligible err := by dsimp only [err]; negligible
  refine ⟨fun n => Game.succProbability (F.ipaTreeExtractFailGame setup P n) + err n,
    hfail.add herr, fun Q n => ?_⟩
  have hle := F.pow_four_ipaRound1AcceptGameOn_le_forkProb_err setup Q P n
    (err := fun d => min 1 (12 / ((F.order d : ℝ) - 1) + 4 / (2 : ℝ) ^ n))
    (fun d _ => le_min zero_le_one (add_nonneg (div_nonneg (by norm_num)
      (sub_nonneg.mpr (by exact_mod_cast (F.prime_order d).one_lt.le))) (by positivity)))
    (fun _ _ => min_le_left _ _) (fun _ _ => le_rfl)
    (by simpa only [one_mul, mul_one] using
      F.sum_setup_fourFork_err_le_zeroGuesser setup 1 zero_le_one n)
  have hfp : (Game.succProbability (F.forkProbGame setup Q P n) : ℝ) ≤
      Game.succProbability (F.ipaExtractSuccGame setup Q P (F.ipaTreeExtract P) n) +
        Game.succProbability (F.ipaTreeExtractFailGame setup P n) := by
    simpa only [NNReal.coe_add] using
      NNReal.coe_le_coe.mpr (F.forkProb_le_succ_add_fail setup Q P n)
  have herr_coe : (err n : ℝ) =
      24 * Game.succProbability (F.discreteLogGame setup F.dlogZeroGuesser n) +
        4 / (2 : ℝ) ^ n := by
    simp only [err, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_div,
      NNReal.coe_pow]
  rw [NNReal.coe_add, herr_coe]
  linarith

/-- **Asymptotic unpredicated 1-round (`2 → 1`) extraction under `DiscreteLog`**: `Q := True`
specialization of `DiscreteLog.succProbability_ipaRound1AcceptGameOn_pow_four_le`, bounding
extraction of some `P.commit`-supported target. Because `IPARound1Prover` has no external statement
or auxiliary input and this is not full WEE, isolating extraction on a specific target branch of a
mixed prover requires `DiscreteLog.succProbability_ipaRound1AcceptGameOn_pow_four_le`. -/
theorem DiscreteLog.succProbability_ipaRound1AcceptGame_pow_four_le {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} (hDL : F.DiscreteLog setup)
    {P : F.IPARound1Prover} (hP : P.IsPPT) :
    ∃ ν : ℕ → ℝ≥0, Negligible ν ∧ ∀ n,
      (Game.succProbability (F.ipaRound1AcceptGame setup P n) : ℝ) ^ 4 ≤
        Game.succProbability (F.ipaTreeExtractSuccGame setup P n) + ν n := by
  obtain ⟨ν, hν, hle⟩ := hDL.succProbability_ipaRound1AcceptGameOn_pow_four_le hP
  exact ⟨ν, hν, fun n => hle (fun _ _ _ => True) n⟩

/-- Specialized word-level commitment for length-`2` generator and witness vectors `gens` and
`w`. -/
private def honestCommit2Word (d : F.Desc) (gens : IPAGensWord) (w : IPAWitnessWord) :
    List Bool :=
  let g0 := F.encode d 0
  let a0 := w.a.getD 0 0; let a1 := w.a.getD 1 0
  let b0 := w.b.getD 0 0; let b1 := w.b.getD 1 0
  let gg0 := gens.g.getD 0 g0; let gg1 := gens.g.getD 1 g0
  let gh0 := gens.h.getD 0 g0; let gh1 := gens.h.getD 1 g0
  let gSum := F.add (d, F.add (d, g0, F.smul (d, a0, gg0)), F.smul (d, a1, gg1))
  let hSum := F.add (d, F.add (d, g0, F.smul (d, b0, gh0)), F.smul (d, b1, gh1))
  let z := (a0 * b0 + a1 * b1) % F.order d
  F.add (d, F.add (d, gSum, hSum), F.smul (d, z, gens.u))

/-- Specialized word-level 1-round cross-terms `(L, R)` for length-`2` vectors `gens` and `w`. -/
private def honestCrossTerms2Word (d : F.Desc) (gens : IPAGensWord) (w : IPAWitnessWord) :
    IPARoundWord :=
  let g0 := F.encode d 0
  let q := F.order d
  let a0 := w.a.getD 0 0; let a1 := w.a.getD 1 0
  let b0 := w.b.getD 0 0; let b1 := w.b.getD 1 0
  let gg0 := gens.g.getD 0 g0; let gg1 := gens.g.getD 1 g0
  let gh0 := gens.h.getD 0 g0; let gh1 := gens.h.getD 1 g0
  let cL := F.add (d, F.add (d, F.add (d, g0, F.smul (d, a0, gg1)),
    F.add (d, g0, F.smul (d, b1, gh0))), F.smul (d, (a0 * b1) % q, gens.u))
  let cR := F.add (d, F.add (d, F.add (d, g0, F.smul (d, a1, gg0)),
    F.add (d, g0, F.smul (d, b0, gh1))), F.smul (d, (a1 * b0) % q, gens.u))
  ⟨cL, cR⟩

private theorem honestCommit2Word_toWord (d : F.Desc)
    (gens : IPAGens (ZMod (F.order d)) (F.Carrier d) 2)
    (w : IPAWitness (ZMod (F.order d)) 2) :
    F.honestCommit2Word d (gens.toWord F d) w.toWord = F.encode d (ipaCommit gens w) := by
  simp [honestCommit2Word, IPAGens.toWord, IPAWitness.toWord, List.ofFn_succ,
    F.smul_encode, F.add_encode, ipaCommit, dotProduct, Fin.sum_univ_two]

private theorem honestCrossTerms2Word_toWord (d : F.Desc)
    (gens : IPAGens (ZMod (F.order d)) (F.Carrier d) 2)
    (w : IPAWitness (ZMod (F.order d)) 2) :
    F.honestCrossTerms2Word d (gens.toWord F d) w.toWord =
      IPARound.toWord F d (ipaCrossTerms (k := 0) gens w) := by
  simp [honestCrossTerms2Word, IPARound.toWord, IPAGens.toWord, IPAWitness.toWord,
    List.ofFn_succ, F.smul_encode, F.add_encode, ipaCrossTerms, dotProduct,
    leftHalf, rightHalf, leftIdx, rightIdx]

@[local fun_prop]
private lemma computableInPolyTime_listGetD_encode {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {l : α → List (List Bool)}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hl : ComputableInPolyTime l enc (encList encBits)) (j : ℕ) :
    ComputableInPolyTime (fun a => (l a).getD j (F.encode (d a) 0)) enc encBits :=
  (ComputableInPolyTime.listHeadDWithInput
    (ComputableInPolyTime.listDropWithInput hl (.const j))
    (computableInPolyTime_encode_zero hd)).of_enc_eq fun a => by
    rw [List.getD_eq_getElem?_getD, List.headD_eq_head?_getD, List.head?_eq_getElem?,
      List.getElem?_drop, Nat.add_zero]

/-- Honest 1-round (`2 → 1`) prover executing `honestCommit2Word`, `honestCrossTerms2Word`, and
`ipaFoldWitnessWord` on a witness oracle `witness : ℕ → F.Desc × IPAGensWord → IPAWitnessWord`. -/
noncomputable def honestRound1Prover
    (witness : ℕ → F.Desc × IPAGensWord → IPAWitnessWord) : F.IPARound1Prover where
  commit n input :=
    let w := witness n input
    return (F.honestCommit2Word input.1 input.2 w,
      F.honestCrossTerms2Word input.1 input.2 w, [])
  respond n input _ x :=
    return ipaFoldWitnessWord (F.order input.1) (witness n input) x

private theorem computableInPolyTime_honestRound1Msg
    {witness : ℕ → F.Desc × IPAGensWord → IPAWitnessWord}
    (hw : ComputableInPolyTime (fun p : ℕ × F.Desc × IPAGensWord => witness p.1 p.2)
      (encProd encUnary (encProd F.encDesc encIPAGensWord)) encIPAWitnessWord) :
    ComputableInPolyTime (fun p : ℕ × F.Desc × IPAGensWord =>
        (F.honestCommit2Word p.2.1 p.2.2 (witness p.1 p.2),
          F.honestCrossTerms2Word p.2.1 p.2.2 (witness p.1 p.2), ([] : List Bool)))
      (encProd encUnary (encProd F.encDesc encIPAGensWord))
      (encProd encBits (encProd encIPARoundWord encBits)) := by
  let E0 := encProd encUnary (encProd F.encDesc encIPAGensWord)
  have hd : ComputableInPolyTime (fun p : ℕ × F.Desc × IPAGensWord => p.2.1) E0 F.encDesc := by
    realize_ppt [E0]
  have hadd {x y : (ℕ × F.Desc × IPAGensWord) → List Bool}
      (hx : ComputableInPolyTime x E0 encBits) (hy : ComputableInPolyTime y E0 encBits) :=
    F.computableInPolyTime_add.comp (hd.prod (hx.prod hy))
  have hsmul {s : (ℕ × F.Desc × IPAGensWord) → ℕ} {e : (ℕ × F.Desc × IPAGensWord) → List Bool}
      (hs : ComputableInPolyTime s E0 encNat) (he : ComputableInPolyTime e E0 encBits) :=
    F.computableInPolyTime_smul.comp (hd.prod (hs.prod he))
  have hz0 : ComputableInPolyTime (fun p : ℕ × F.Desc × IPAGensWord => F.encode p.2.1 0) E0
      encBits := by realize_ppt [E0]
  have hterm {sa sb : (ℕ × F.Desc × IPAGensWord) → ℕ}
      {eg eh : (ℕ × F.Desc × IPAGensWord) → List Bool}
      (hsa : ComputableInPolyTime sa E0 encNat) (hsb : ComputableInPolyTime sb E0 encNat)
      (heg : ComputableInPolyTime eg E0 encBits) (heh : ComputableInPolyTime eh E0 encBits) :
      ComputableInPolyTime (fun p : ℕ × F.Desc × IPAGensWord =>
        F.add (p.2.1, F.add (p.2.1, F.add (p.2.1, F.encode p.2.1 0, F.smul (p.2.1, sa p, eg p)),
          F.add (p.2.1, F.encode p.2.1 0, F.smul (p.2.1, sb p, eh p))),
          F.smul (p.2.1, (sa p * sb p) % F.order p.2.1, p.2.2.u))) E0 encBits :=
    hadd (hadd (hadd hz0 (hsmul hsa heg)) (hadd hz0 (hsmul hsb heh)))
      (hsmul (by realize_ppt [E0]) (by realize_ppt [E0]))
  have hc : ComputableInPolyTime
      (fun p : ℕ × F.Desc × IPAGensWord => F.honestCommit2Word p.2.1 p.2.2 (witness p.1 p.2))
      E0 encBits :=
    (hadd (hadd (hadd (hadd hz0 (hsmul (by realize_ppt [E0]) (by realize_ppt [E0])))
        (hsmul (by realize_ppt [E0]) (by realize_ppt [E0])))
      (hadd (hadd hz0 (hsmul (by realize_ppt [E0]) (by realize_ppt [E0])))
        (hsmul (by realize_ppt [E0]) (by realize_ppt [E0]))))
      (hsmul (by realize_ppt [E0]) (by realize_ppt [E0]))).of_enc_eq fun _ => rfl
  have hr : ComputableInPolyTime
      (fun p : ℕ × F.Desc × IPAGensWord => F.honestCrossTerms2Word p.2.1 p.2.2 (witness p.1 p.2))
      E0 encIPARoundWord :=
    (encIPARoundWord_mk_polyTime
      (hterm (by realize_ppt [E0]) (by realize_ppt [E0]) (by realize_ppt [E0])
        (by realize_ppt [E0]))
      (hterm (by realize_ppt [E0]) (by realize_ppt [E0]) (by realize_ppt [E0])
        (by realize_ppt [E0]))).of_enc_eq fun _ => rfl
  exact hc.prod (hr.prod (.const []))

/-- `honestRound1Prover witness` is uniform strict PPT whenever `witness` is computable in
polynomial time. -/
theorem isPPT_honestRound1Prover {witness : ℕ → F.Desc × IPAGensWord → IPAWitnessWord}
    (hw : ComputableInPolyTime (fun p : ℕ × F.Desc × IPAGensWord => witness p.1 p.2)
      (encProd encUnary (encProd F.encDesc encIPAGensWord)) encIPAWitnessWord) :
    (F.honestRound1Prover witness).IsPPT :=
  ⟨(F.computableInPolyTime_honestRound1Msg hw).isPPTOn.congr fun _ => rfl,
    by realize_ppt [honestRound1Prover]⟩

private lemma honestRound1Prover_round1Accept_succ (setup : ℕ → PMF F.Desc)
    (witness : ℕ → F.Desc × IPAGensWord → IPAWitnessWord) (n : ℕ)
    (h7 : ∀ d ∈ (setup n).support, 7 ≤ F.order d)
    (hw : ∀ d ∈ (setup n).support,
      ∀ gw ∈ (ProbComp.eval (F.ipaSampleGensWord n d 2)).support,
      ∃ w : IPAWitness (ZMod (F.order d)) 2, witness n (d, gw) = w.toWord) :
    Game.succProbability (F.ipaRound1AcceptGame setup (F.honestRound1Prover witness) n) = 1 := by
  refine Game.succProbability_eq_one_of_support fun b hb => ?_
  supp_cases hb [ipaRound1AcceptGame, ipaRound1AcceptGameOn, honestRound1Prover] with
    ⟨d, hd, gw, hgw, x, rfl⟩
  obtain ⟨gens, rfl, _⟩ := F.mem_support_ipaSampleGensWord n d 2 (h7 d hd) hgw
  obtain ⟨w, hwW⟩ := hw d hd _ hgw
  have hfw : ipaFoldWitnessWord (F.order d) (witness n (d, gens.toWord F d)) x.val.val =
      (ipaFoldWitness (k := 0) w x).toWord := by
    rw [hwW, ipaFoldWitnessWord_toWord (k := 0) w x]
  have hw1 : wordToWitness (F.order d) 1
      (ipaFoldWitnessWord (F.order d) (witness n (d, gens.toWord F d)) x.val.val) =
      ipaFoldWitness (k := 0) w x := by
    rw [hfw]
    ext i <;> fin_cases i <;> simp [wordToWitness, IPAWitness.toWord]
  classical
  simp only [decide_eq_true_eq]
  refine ⟨trivial, gens, rfl, ipaCommit gens w, ipaCrossTerms (k := 0) gens w,
    hwW ▸ F.honestCommit2Word_toWord d gens w, hwW ▸ F.honestCrossTerms2Word_toWord d gens w,
    by rw [hfw]; simp [IPAWitness.toWord], by rw [hfw]; simp [IPAWitness.toWord], ?_⟩
  rw [hw1]
  exact ipaCommit_fold (k := 0) gens w x

/-- Every commitment triple `(tw, rw, st)` emitted by `(F.honestRound1Prover witness).commit`
on encoded generators `gens.toWord F d` with `witness n (d, gens.toWord F d) = w.toWord` has
target word `tw = F.encode d (ipaCommit gens w)`. -/
theorem honestRound1Prover_commit_target_eq (witness : ℕ → F.Desc × IPAGensWord → IPAWitnessWord)
    (n : ℕ) (d : F.Desc) (gens : IPAGens (ZMod (F.order d)) (F.Carrier d) 2)
    (w : IPAWitness (ZMod (F.order d)) 2) (hw : witness n (d, gens.toWord F d) = w.toWord)
    {tw : List Bool} {rw : IPARoundWord} {st : List Bool}
    (hcom : (tw, rw, st) ∈
      (ProbComp.eval ((F.honestRound1Prover witness).commit n (d, gens.toWord F d))).support) :
    tw = F.encode d (ipaCommit gens w) := by
  simp only [honestRound1Prover, ProbComp.eval_pure, PMF.mem_support_pure_iff,
    Prod.mk.injEq] at hcom
  rw [hcom.1, hw, F.honestCommit2Word_toWord]

/-- On an honest length-`2` witness oracle over groups of order `≥ m ≥ 7`, `ipaRound1AcceptGame`
succeeds with probability `1` and `ipaTreeExtractFailGame` succeeds with probability `0`, so
`ipaTreeExtractSuccGame` succeeds with probability at least `1 - 12 / (m - 1) - 4 / 2 ^ n`. -/
theorem honestRound1Prover_completeness (setup : ℕ → PMF F.Desc)
    (witness : ℕ → F.Desc × IPAGensWord → IPAWitnessWord) (n m : ℕ)
    (hw : ∀ d ∈ (setup n).support, ∀ gw ∈ (ProbComp.eval (F.ipaSampleGensWord n d 2)).support,
      ∃ w : IPAWitness (ZMod (F.order d)) 2, witness n (d, gw) = w.toWord)
    (hm7 : 7 ≤ m) (hm : ∀ d ∈ (setup n).support, m ≤ F.order d) :
    Game.succProbability (F.ipaRound1AcceptGame setup (F.honestRound1Prover witness) n) = 1 ∧
      Game.succProbability (F.ipaTreeExtractFailGame setup (F.honestRound1Prover witness) n) = 0 ∧
      1 - (12 / ((m : ℝ) - 1) + 4 / 2 ^ n) ≤
        Game.succProbability (F.ipaTreeExtractSuccGame setup (F.honestRound1Prover witness) n) := by
  have hacc := F.honestRound1Prover_round1Accept_succ setup witness n
    (fun d hd => hm7.trans (hm d hd)) hw
  have hfail := F.ipaTreeExtractFailGame_eq_zero_of_respond_foldWitness setup
    (F.honestRound1Prover witness) n fun d hd gw hgw =>
      let ⟨w, hwW⟩ := hw d hd gw hgw
      ⟨w, fun _ _ => hwW ▸ rfl⟩
  have hbound := F.pow_four_succProbability_ipaRound1AcceptGame_le setup
    (F.honestRound1Prover witness) n m (lt_of_lt_of_le (by decide : 1 < 7) hm7) hm
  rw [hacc, hfail] at hbound
  simp only [NNReal.coe_one, one_pow, NNReal.coe_zero, add_zero] at hbound
  exact ⟨hacc, hfail, by linarith⟩

end Round1TreeForking

end Cslib.Crypto.PrimeOrderGroupFamily
