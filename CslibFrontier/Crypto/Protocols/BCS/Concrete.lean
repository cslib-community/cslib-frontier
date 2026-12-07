/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.BCS.ROM.Soundness
import CslibFrontier.Crypto.Protocols.BCS.ROM.VerifyBounds

/-!
# Concrete `Game.SuccWithin` Security for the BCS Transform in the ROM

This module packages the adaptive two-channel random-oracle BCS soundness bounds of
`CslibFrontier.Crypto.Protocols.BCS.ROM.Soundness` into `Cslib.Crypto.Game.SuccWithin` concrete
security statements over `ℝ≥0`, together with named-field Fiat–Shamir and Merkle-tree query
budget structures and predicates:

* `Cslib.Crypto.Protocols.BCS.BCSBudget`: combined Fiat–Shamir / soundness-verifier Merkle budget
  `{ tFS, qMT }`.
* `Cslib.Crypto.Protocols.BCS.BCSProverVerifierBudget`: separate prover Fiat–Shamir budget `tFS`,
  prover Merkle budget `tMT`, and Merkle opening path-length cap `pathLen` `{ tFS, tMT, pathLen }`.
* `Cslib.Crypto.Protocols.BCS.BCSWithinCost`: combined `BCSBudget` cost predicate on
  `bcsSoundnessProg`.
* `Cslib.Crypto.Protocols.BCS.BCSWithinProverVerifierCost`: split prover/verifier cost predicate
  on `BCSProverVerifierBudget`.
* `Cslib.Crypto.Protocols.BCS.bcsROMErrorNN`: closed-form `ℝ≥0` two-channel BCS ROM soundness
  error expression (`0 < cardChal` expected, as guaranteed by `[Nonempty Chal]`).

## Main definitions

* `Cslib.Crypto.Protocols.BCS.BCSBudget`
* `Cslib.Crypto.Protocols.BCS.BCSProverVerifierBudget`
* `Cslib.Crypto.Protocols.BCS.BCSWithinCost`
* `Cslib.Crypto.Protocols.BCS.BCSWithinProverVerifierCost`
* `Cslib.Crypto.Protocols.BCS.bcsROMErrorNN`

## Main results

* `Cslib.Crypto.Protocols.BCS.bcsROMErrorNN_coe`: exact coercion to `ℝ≥0∞` when `0 < cardChal`.
* `Cslib.Crypto.Protocols.BCS.bcsROMSoundness_succWithin`: generic concrete `Game.SuccWithin`
  bound for any round-by-round sound `PublicCoinIOP` under combined `BCSBudget`.
* `Cslib.Crypto.Protocols.BCS.bcsROMSoundness_prover_verifier_succWithin`: generic concrete
  `Game.SuccWithin` bound under split `BCSProverVerifierBudget`.

## References

* [E. Ben-Sasson, A. Chiesa, N. Spooner, *Interactive Oracle Proofs*][BenSassonChiesaSpooner2016]
* [A. Chiesa, E. Yogev, *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024],
  Chapter 25 (Theorem 25.2.1) and Chapter 31 (Definitions 31.1.1–31.1.2 and Theorem 31.2.1).
-/

public section

namespace Cslib.Crypto.Protocols.BCS

open scoped ENNReal NNReal
open Cslib.Crypto Cslib.OracleComp Cslib.Probability

/-- Combined Fiat–Shamir random-oracle query budget `tFS` and soundness-verifier Merkle query
budget `qMT` for `BCSWithinCost`. -/
structure BCSBudget where
  /-- Prover Fiat–Shamir random-oracle query budget. -/
  tFS : ℕ
  /-- Whole-game soundness-verifier Merkle random-oracle query budget. -/
  qMT : ℕ

/-- Split prover Fiat–Shamir query budget `tFS`, prover Merkle query budget `tMT`, and Merkle
opening path-length cap `pathLen` for `BCSWithinProverVerifierCost`. -/
structure BCSProverVerifierBudget where
  /-- Prover Fiat–Shamir random-oracle query budget. -/
  tFS : ℕ
  /-- Prover Merkle random-oracle query budget. -/
  tMT : ℕ
  /-- Maximum Merkle opening path length across proof openings. -/
  pathLen : ℕ

/-- Combined Fiat–Shamir query budget `budget.tFS` and soundness-verifier Merkle budget
`budget.qMT` for compiled BCS ROM provers against a public-coin IOP `iop`. -/
@[expose] def BCSWithinCost {r d : ℕ} {Stmt Wit Sym Chal : Type}
    (iop : PublicCoinIOP r d Stmt Wit Sym Chal) (encSym : Sym → List Bool)
    (lang : Set Stmt) (_σ : ℕ) (budget : BCSBudget)
    (P : OracleComp (BCSROMSpec Stmt Chal) (Stmt × BCSProof r Sym)) : Prop :=
  IsCostBounded bcsFSCost P budget.tFS ∧
    IsCostBounded bcsMTCost (bcsSoundnessProg iop encSym lang P) budget.qMT

/-- Split prover Fiat–Shamir query budget `budget.tFS`, prover Merkle query budget `budget.tMT`,
and Merkle opening path-length cap `budget.pathLen` for `BCSROMSpec` provers. -/
@[expose] def BCSWithinProverVerifierCost {Stmt Chal Sym : Type} {r : ℕ}
    (_σ : ℕ) (budget : BCSProverVerifierBudget)
    (P : OracleComp (BCSROMSpec Stmt Chal) (Stmt × BCSProof r Sym)) : Prop :=
  IsCostBounded bcsFSCost P budget.tFS ∧
    IsCostBounded bcsMTCost P budget.tMT ∧
    ∀ x prf, (x, prf) ∈ P.support → ∀ op ∈ prf.openings, op.path.length ≤ budget.pathLen

/-- Closed-form `ℝ≥0` adaptive two-channel BCS-ROM soundness error for an `r`-round public-coin
IOP with per-round uniform RBR error `errRBR : ℝ≥0`, challenge cardinality `cardChal`,
Fiat–Shamir queries `t_FS`, Merkle queries `Q_MT`, and digest length `σ`. Note that `1 / 0 = 0`
in `ℝ≥0`, so callers should provide `0 < cardChal` when relating to `ℝ≥0∞` ROM bounds. -/
@[expose] noncomputable def bcsROMErrorNN (r : ℕ) (errRBR : ℝ≥0) (cardChal : ℕ)
    (t_FS Q_MT σ : ℕ) : ℝ≥0 :=
  ((t_FS + r : ℕ) : ℝ≥0) * (errRBR + ((t_FS + r : ℕ) : ℝ≥0) * ((1 : ℝ≥0) / cardChal)) +
    (Q_MT : ℝ≥0) * (((3 * Q_MT + r * (t_FS + r) : ℕ) : ℝ≥0) * ((1 : ℝ≥0) / 2 ^ σ))

/-- Exact `ℝ≥0∞` coercion of `bcsROMErrorNN` whenever the challenge alphabet is non-empty
(`0 < cardChal`). -/
theorem bcsROMErrorNN_coe {r cardChal t_FS Q_MT σ : ℕ} (hcard : 0 < cardChal) (errRBR : ℝ≥0) :
    (bcsROMErrorNN r errRBR cardChal t_FS Q_MT σ : ℝ≥0∞) =
      ((t_FS + r : ℕ) : ℝ≥0∞) *
          ((errRBR : ℝ≥0∞) + ((t_FS + r : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / cardChal)) +
        (Q_MT : ℝ≥0∞) *
          (((3 * Q_MT + r * (t_FS + r) : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ σ)) := by
  have hc0 : (cardChal : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hcard.ne'
  have h20 : ((2 : ℝ≥0) ^ σ) ≠ 0 := pow_ne_zero σ two_ne_zero
  simp only [bcsROMErrorNN, ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_natCast,
    ENNReal.coe_div hc0, ENNReal.coe_div h20, ENNReal.coe_one, ENNReal.coe_pow, ENNReal.coe_ofNat]

/-- Concrete `Game.SuccWithin` adaptive two-channel BCS ROM soundness for any round-by-round sound
public-coin IOP under combined `BCSBudget`. -/
theorem bcsROMSoundness_succWithin {r d : ℕ} {Stmt Wit Sym Chal : Type}
    [DecidableEq Stmt] [DecidableEq Chal] [Fintype Chal] [Nonempty Chal]
    {iop : PublicCoinIOP r d Stmt Wit Sym Chal} {lang : Set Stmt}
    {doomed : Stmt → List (OracleTable d Sym × Chal) → Prop}
    {goodStep : Stmt → List (OracleTable d Sym × Chal) → OracleTable d Sym → Chal → Prop}
    (hrbr : IOPRoundByRoundSoundness iop lang doomed goodStep)
    {ε_rbr : ℝ≥0∞} (hne : ε_rbr ≠ ⊤)
    (hescape : ∀ x ∉ lang, ∀ pref π, doomed x pref →
      (PMF.uniformOfFintype Chal).toOuterMeasure {c | ¬ goodStep x pref π c} ≤ ε_rbr)
    {encSym : Sym → List Bool} {decSym : List Bool → Sym}
    (hdec : Function.LeftInverse decSym encSym) (defaultSym : Sym) :
    Game.SuccWithin
      (fun (P : OracleComp (BCSROMSpec Stmt Chal) (Stmt × BCSProof r Sym)) σ =>
        bcsSoundnessGame iop encSym lang P σ)
      (BCSWithinCost iop encSym lang)
      (fun σ bud =>
        bcsROMErrorNN r ε_rbr.toNNReal (Fintype.card Chal) bud.tFS bud.qMT σ) := by
  rintro σ ⟨t_FS, Q_MT⟩ P ⟨hFS, hMT⟩
  have hcoe : bcsSoundnessGame iop encSym lang P σ true ≤
      (bcsROMErrorNN r ε_rbr.toNNReal (Fintype.card Chal) t_FS Q_MT σ : ℝ≥0∞) := by
    rw [bcsROMErrorNN_coe Fintype.card_pos, ENNReal.coe_toNNReal hne]
    exact bcsROMSoundness_bound hrbr hescape hdec defaultSym σ hFS hMT
  simpa only [Game.succProbability, PMF.toOuterMeasure_apply_singleton, ENNReal.toNNReal_coe]
    using ENNReal.toNNReal_mono ENNReal.coe_ne_top hcoe

/-- Concrete `Game.SuccWithin` adaptive two-channel BCS ROM soundness for any round-by-round sound
public-coin IOP with verifier query count at most `q_iop`, under separate prover/verifier budgets
`BCSProverVerifierBudget`. -/
theorem bcsROMSoundness_prover_verifier_succWithin {r d : ℕ} {Stmt Wit Sym Chal : Type}
    [DecidableEq Stmt] [DecidableEq Chal] [Fintype Chal] [Nonempty Chal]
    {iop : PublicCoinIOP r d Stmt Wit Sym Chal} {lang : Set Stmt}
    {doomed : Stmt → List (OracleTable d Sym × Chal) → Prop}
    {goodStep : Stmt → List (OracleTable d Sym × Chal) → OracleTable d Sym → Chal → Prop}
    (hrbr : IOPRoundByRoundSoundness iop lang doomed goodStep)
    {ε_rbr : ℝ≥0∞} (hne : ε_rbr ≠ ⊤)
    (hescape : ∀ x ∉ lang, ∀ pref π, doomed x pref →
      (PMF.uniformOfFintype Chal).toOuterMeasure {c | ¬ goodStep x pref π c} ≤ ε_rbr)
    {encSym : Sym → List Bool} {decSym : List Bool → Sym}
    (hdec : Function.LeftInverse decSym encSym) (defaultSym : Sym) {q_iop : ℕ}
    (hqs : ∀ x chals, (iop.queries x chals).length ≤ q_iop) :
    Game.SuccWithin
      (fun (P : OracleComp (BCSROMSpec Stmt Chal) (Stmt × BCSProof r Sym)) σ =>
        bcsSoundnessGame iop encSym lang P σ)
      BCSWithinProverVerifierCost
      (fun σ bud =>
        bcsROMErrorNN r ε_rbr.toNNReal (Fintype.card Chal) bud.tFS
          (bud.tMT + q_iop * (bud.pathLen + 1)) σ) := by
  rintro σ ⟨t_FS, t_MT, L_path⟩ P ⟨hFS, hMT, hops⟩
  have hcoe : bcsSoundnessGame iop encSym lang P σ true ≤
      (bcsROMErrorNN r ε_rbr.toNNReal (Fintype.card Chal)
        t_FS (t_MT + q_iop * (L_path + 1)) σ : ℝ≥0∞) := by
    rw [bcsROMErrorNN_coe Fintype.card_pos, ENNReal.coe_toNNReal hne]
    exact bcsROMSoundness_bound_of_prover_verifier hrbr hescape hdec defaultSym σ hMT hFS
      fun x prf hmem => isCostBounded_bcsMTCost_bcsVerifyROM_of_queries_le iop encSym x prf
        (hqs x) (hops x prf hmem)
  simpa only [Game.succProbability, PMF.toOuterMeasure_apply_singleton, ENNReal.toNNReal_coe]
    using ENNReal.toNNReal_mono ENNReal.coe_ne_top hcoe

end Cslib.Crypto.Protocols.BCS
