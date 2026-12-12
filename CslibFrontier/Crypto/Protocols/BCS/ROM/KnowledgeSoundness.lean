/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.BCS.ROM.VerifyBounds
import CslibFrontier.Crypto.Protocols.BCS.ROM.StateRestoration

/-!
# Adaptive straight-line random-oracle knowledge soundness of the BCS transform

Proves explicit non-asymptotic bounds on straight-line extraction failure
(`bcsROMKnowledgeSoundness_bound`, `bcsROMKnowledgeSoundness_bound_of_prover_verifier`) from the
deterministic-extraction round-by-round predicate `IOPDeterministicRoundByRoundKnowledgeSoundness`
for `bcsExecROM` and `bcsKnowledgeSoundnessGame` (defined in and re-exported from
`ROM.VerifyBounds`), by composing `bcsROMKnowledgeSoundness_of_stateRestoration` with the
deterministic-extraction special case
`stateRestorationKnowledgeSoundness_of_deterministicRoundByRound` (strictly stronger hypothesis
than [ChiesaYogev2024], Definition 31.1.6; not a formalization of Theorem 31.3.1, which remains
open in #6042 and #5293; compare [BenSassonChiesaSpooner2016] and [ChiesaYogev2024], Theorem 26.1.1
and Construction 26.1.3, printed pp. 288–291).

## Main results

* `Cslib.Crypto.Protocols.BCS.bcsROMKnowledgeSoundness_bound`,
  `Cslib.Crypto.Protocols.BCS.bcsROMKnowledgeSoundness_bound_of_prover_verifier`: adaptive
  straight-line ROM knowledge-soundness bounds under deterministic round-by-round extraction,
  without rewinding.

## References

* [E. Ben-Sasson, A. Chiesa, N. Spooner, *Interactive Oracle Proofs*][BenSassonChiesaSpooner2016]
* [A. Chiesa, E. Yogev, *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024],
  Chapter 26 (Theorem 26.1.1 and Construction 26.1.3).
-/

public section

namespace Cslib.Crypto.Protocols.BCS

open Cslib.Crypto Turing.MultiTapeTM Cslib.Probability Cslib.OracleComp
open scoped ENNReal

section ROMKnowledgeSoundness

variable {r d : ℕ} {Stmt Wit Sym Chal : Type}

/-- Deterministic-extraction round-by-round specialization of
`bcsROMKnowledgeSoundness_of_stateRestoration` (strictly stronger hypothesis than
[ChiesaYogev2024], Definition 31.1.6; not a formalization of Theorem 31.3.1, which remains open in
#6042 and #5293; compare [BenSassonChiesaSpooner2016] and [ChiesaYogev2024], Theorem 26.1.1 and
Construction 26.1.3, printed pp. 288–291): under `IOPDeterministicRoundByRoundKnowledgeSoundness
iop rel iopExtract doomed goodStep` with per-round challenge escape probability `≤ ε_rbr`, for any
adaptive cheating prover `P` making at most `t_FS` Fiat–Shamir queries such that `bcsExecROM iop
encSym P` makes at most `Q_MT` Merkle hash queries, the probability that `bcsVerifyROM` accepts
`(x, prf)` while the straight-line witness `bcsExtractWitness iopExtract decSym defaultSym tr_P x
prf.roots` (extracted from the prover's own Merkle trace `tr_P` with zero rewinding, before running
the verifier) fails `rel x` is at most
`(t_FS + r) * (ε_rbr + (t_FS + r) * (1 / Fintype.card Chal)) +`
`Q_MT * ((3 * Q_MT + r * (t_FS + r)) * (1 / 2 ^ σ))`. -/
theorem bcsROMKnowledgeSoundness_bound [DecidableEq Stmt] [DecidableEq Chal]
    [Fintype Chal] [Nonempty Chal]
    {iop : PublicCoinIOP r d Stmt Wit Sym Chal} {rel : Stmt → Wit → Prop}
    {iopExtract : Stmt → (Fin r → OracleTable d Sym) → Wit}
    {doomed : Stmt → List (OracleTable d Sym × Chal) → Prop}
    {goodStep : Stmt → List (OracleTable d Sym × Chal) → OracleTable d Sym → Chal → Prop}
    (hks : IOPDeterministicRoundByRoundKnowledgeSoundness iop rel iopExtract doomed goodStep)
    {ε_rbr : ℝ≥0∞}
    (hescape : ∀ x pref π, doomed x pref →
      (PMF.uniformOfFintype Chal).toOuterMeasure {c | ¬ goodStep x pref π c} ≤ ε_rbr)
    {encSym : Sym → List Bool} {decSym : List Bool → Sym}
    (hdec : Function.LeftInverse decSym encSym) (defaultSym : Sym) (σ : ℕ)
    {P : OracleComp (BCSROMSpec Stmt Chal) (Stmt × BCSProof r Sym)} {t_FS Q_MT : ℕ}
    (hFS : IsCostBounded bcsFSCost P t_FS)
    (hMT : IsCostBounded bcsMTCost (bcsExecROM iop encSym P) Q_MT) :
    bcsKnowledgeSoundnessGame iop rel iopExtract encSym decSym defaultSym P σ true ≤
      ((t_FS + r : ℕ) : ℝ≥0∞) *
          (ε_rbr + ((t_FS + r : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / Fintype.card Chal)) +
        (Q_MT : ℝ≥0∞) *
          (((3 * Q_MT + r * (t_FS + r) : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ σ)) := by
  rw [mul_add]
  exact bcsROMKnowledgeSoundness_of_stateRestoration
    (stateRestorationKnowledgeSoundness_of_deterministicRoundByRound hks hescape)
    hdec defaultSym σ hFS hMT

/-- Deterministic-extraction round-by-round specialization of adaptive straight-line BCS ROM
knowledge soundness (separate prover/verifier Merkle budgets on `P.support`, assuming
`IOPDeterministicRoundByRoundKnowledgeSoundness`): if `P` makes at most `t_MT` Merkle hash queries
and `t_FS` Fiat–Shamir queries, and `bcsVerifyROM iop encSym x prf` makes at most `q_V` Merkle hash
queries for outputs `(x, prf) ∈ P.support`, then `bcsKnowledgeSoundnessGame` fails straight-line
witness extraction on an accepted proof with probability at most
`(t_FS + r) * (ε_rbr + (t_FS + r) * (1 / Fintype.card Chal)) +`
`(t_MT + q_V) * ((3 * (t_MT + q_V) + r * (t_FS + r)) * (1 / 2 ^ σ))`. -/
theorem bcsROMKnowledgeSoundness_bound_of_prover_verifier
    [DecidableEq Stmt] [DecidableEq Chal] [Fintype Chal] [Nonempty Chal]
    {iop : PublicCoinIOP r d Stmt Wit Sym Chal} {rel : Stmt → Wit → Prop}
    {iopExtract : Stmt → (Fin r → OracleTable d Sym) → Wit}
    {doomed : Stmt → List (OracleTable d Sym × Chal) → Prop}
    {goodStep : Stmt → List (OracleTable d Sym × Chal) → OracleTable d Sym → Chal → Prop}
    (hks : IOPDeterministicRoundByRoundKnowledgeSoundness iop rel iopExtract doomed goodStep)
    {ε_rbr : ℝ≥0∞}
    (hescape : ∀ x pref π, doomed x pref →
      (PMF.uniformOfFintype Chal).toOuterMeasure {c | ¬ goodStep x pref π c} ≤ ε_rbr)
    {encSym : Sym → List Bool} {decSym : List Bool → Sym}
    (hdec : Function.LeftInverse decSym encSym) (defaultSym : Sym) (σ : ℕ)
    {P : OracleComp (BCSROMSpec Stmt Chal) (Stmt × BCSProof r Sym)} {t_MT t_FS q_V : ℕ}
    (hMT : IsCostBounded bcsMTCost P t_MT)
    (hFS : IsCostBounded bcsFSCost P t_FS)
    (hV : ∀ x prf, (x, prf) ∈ P.support →
      IsCostBounded bcsMTCost (bcsVerifyROM iop encSym x prf) q_V) :
    bcsKnowledgeSoundnessGame iop rel iopExtract encSym decSym defaultSym P σ true ≤
      ((t_FS + r : ℕ) : ℝ≥0∞) *
          (ε_rbr + ((t_FS + r : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / Fintype.card Chal)) +
        ((t_MT + q_V : ℕ) : ℝ≥0∞) *
          (((3 * (t_MT + q_V) + r * (t_FS + r) : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ σ)) :=
  bcsROMKnowledgeSoundness_bound hks hescape hdec defaultSym σ hFS
    (isCostBounded_bcsMTCost_bcsExecROM iop encSym hMT hV)

end ROMKnowledgeSoundness

end Cslib.Crypto.Protocols.BCS
