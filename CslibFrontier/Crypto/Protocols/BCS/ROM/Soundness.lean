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
# Adaptive two-channel random-oracle soundness of the BCS transform

Proves explicit non-asymptotic adaptive two-channel BCS random-oracle soundness bounds
(`bcsROMSoundness_bound`, `bcsROMSoundness_bound_of_prover_verifier`) from
`IOPRoundByRoundSoundness` for `bcsSoundnessProg` and `bcsSoundnessGame` (defined in and
re-exported from `ROM.VerifyBounds`), by composing `bcsROMSoundness_of_stateRestoration` with
`stateRestorationSoundness_of_roundByRound` ([BenSassonChiesaSpooner2016]; compare
[ChiesaYogev2024], Theorem 25.2.1, printed pp. 276–278, and Chapter 31, Definitions 31.1.1–31.1.2
and Theorem 31.2.1).

## Main results

* `Cslib.Crypto.Protocols.BCS.bcsROMSoundness_bound`,
  `Cslib.Crypto.Protocols.BCS.bcsROMSoundness_bound_of_prover_verifier`: adaptive two-channel ROM
  soundness bounds under combined or separate prover/verifier Merkle query budgets.

## References

* [E. Ben-Sasson, A. Chiesa, N. Spooner, *Interactive Oracle Proofs*][BenSassonChiesaSpooner2016]
* [A. Chiesa, E. Yogev, *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024],
  Chapter 25 (Theorem 25.2.1) and Chapter 31 (Definitions 31.1.1–31.1.2 and Theorem 31.2.1).
-/

public section

namespace Cslib.Crypto.Protocols.BCS

open Cslib.Crypto Turing.MultiTapeTM Cslib.Probability Cslib.OracleComp
open scoped ENNReal

section ROMSoundness

variable {r d : ℕ} {Stmt Wit Sym Chal : Type}

/-- **Adaptive two-channel BCS ROM soundness theorem** (compare state-restoration soundness in
[BenSassonChiesaSpooner2016] and [ChiesaYogev2024], Theorem 25.2.1, printed pp. 276–278, and the
round-by-round reduction in [ChiesaYogev2024], Chapter 31, Definitions 31.1.1–31.1.2 and Theorem
31.2.1): under `IOPRoundByRoundSoundness iop lang doomed goodStep` with per-round challenge escape
probability `≤ ε_rbr`, any adaptive cheating prover `P` making at most `t_FS` Fiat–Shamir queries
such that `bcsSoundnessProg iop encSym lang P` makes at most `Q_MT` Merkle hash queries convinces
`bcsVerifyROM` on a false statement `x ∉ lang` with probability at most
`(t_FS + r) * (ε_rbr + (t_FS + r) * (1 / Fintype.card Chal)) +`
`Q_MT * ((3 * Q_MT + r * (t_FS + r)) * (1 / 2 ^ σ))`. -/
theorem bcsROMSoundness_bound [DecidableEq Stmt] [DecidableEq Chal] [Fintype Chal] [Nonempty Chal]
    {iop : PublicCoinIOP r d Stmt Wit Sym Chal} {lang : Set Stmt}
    {doomed : Stmt → List (OracleTable d Sym × Chal) → Prop}
    {goodStep : Stmt → List (OracleTable d Sym × Chal) → OracleTable d Sym → Chal → Prop}
    (hrbr : IOPRoundByRoundSoundness iop lang doomed goodStep)
    {ε_rbr : ℝ≥0∞}
    (hescape : ∀ x ∉ lang, ∀ pref π, doomed x pref →
      (PMF.uniformOfFintype Chal).toOuterMeasure {c | ¬ goodStep x pref π c} ≤ ε_rbr)
    {encSym : Sym → List Bool} {decSym : List Bool → Sym}
    (hdec : Function.LeftInverse decSym encSym) (defaultSym : Sym) (σ : ℕ)
    {P : OracleComp (BCSROMSpec Stmt Chal) (Stmt × BCSProof r Sym)} {t_FS Q_MT : ℕ}
    (hFS : IsCostBounded bcsFSCost P t_FS)
    (hMT : IsCostBounded bcsMTCost (bcsSoundnessProg iop encSym lang P) Q_MT) :
    bcsSoundnessGame iop encSym lang P σ true ≤
      ((t_FS + r : ℕ) : ℝ≥0∞) *
          (ε_rbr + ((t_FS + r : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / Fintype.card Chal)) +
        (Q_MT : ℝ≥0∞) *
          (((3 * Q_MT + r * (t_FS + r) : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ σ)) := by
  rw [mul_add]
  exact bcsROMSoundness_of_stateRestoration
    (stateRestorationSoundness_of_roundByRound hrbr hescape) hdec defaultSym σ hFS hMT

/-- **Adaptive two-channel BCS ROM soundness (separate prover/verifier Merkle budgets on
`P.support`)**: if `P` makes at most `t_MT` Merkle hash queries and `t_FS` Fiat–Shamir queries, and
`bcsVerifyROM iop encSym x prf` makes at most `q_V` Merkle hash queries for outputs `(x, prf) ∈
P.support`, then `bcsSoundnessGame` accepts a false statement with probability at most
`(t_FS + r) * (ε_rbr + (t_FS + r) * (1 / Fintype.card Chal)) +`
`(t_MT + q_V) * ((3 * (t_MT + q_V) + r * (t_FS + r)) * (1 / 2 ^ σ))`. -/
theorem bcsROMSoundness_bound_of_prover_verifier [DecidableEq Stmt] [DecidableEq Chal]
    [Fintype Chal] [Nonempty Chal]
    {iop : PublicCoinIOP r d Stmt Wit Sym Chal} {lang : Set Stmt}
    {doomed : Stmt → List (OracleTable d Sym × Chal) → Prop}
    {goodStep : Stmt → List (OracleTable d Sym × Chal) → OracleTable d Sym → Chal → Prop}
    (hrbr : IOPRoundByRoundSoundness iop lang doomed goodStep)
    {ε_rbr : ℝ≥0∞}
    (hescape : ∀ x ∉ lang, ∀ pref π, doomed x pref →
      (PMF.uniformOfFintype Chal).toOuterMeasure {c | ¬ goodStep x pref π c} ≤ ε_rbr)
    {encSym : Sym → List Bool} {decSym : List Bool → Sym}
    (hdec : Function.LeftInverse decSym encSym) (defaultSym : Sym) (σ : ℕ)
    {P : OracleComp (BCSROMSpec Stmt Chal) (Stmt × BCSProof r Sym)} {t_MT t_FS q_V : ℕ}
    (hMT : IsCostBounded bcsMTCost P t_MT)
    (hFS : IsCostBounded bcsFSCost P t_FS)
    (hV : ∀ x prf, (x, prf) ∈ P.support →
      IsCostBounded bcsMTCost (bcsVerifyROM iop encSym x prf) q_V) :
    bcsSoundnessGame iop encSym lang P σ true ≤
      ((t_FS + r : ℕ) : ℝ≥0∞) *
          (ε_rbr + ((t_FS + r : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / Fintype.card Chal)) +
        ((t_MT + q_V : ℕ) : ℝ≥0∞) *
          (((3 * (t_MT + q_V) + r * (t_FS + r) : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ σ)) :=
  bcsROMSoundness_bound hrbr hescape hdec defaultSym σ hFS
    (isCostBounded_bcsMTCost_bcsSoundnessProg iop encSym lang hMT hV)

end ROMSoundness

end Cslib.Crypto.Protocols.BCS
