/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.ZK.IOP
public import CslibFrontier.Crypto.Protocols.BCS.ROM.StateRestoration

/-!
# Canonical BCS Transform: Merkle-IOP to Non-Interactive Arguments (`BCS`)

Canonical Ben-Sasson–Chiesa–Spooner (BCS) Merkle-IOP-to-NIZK compiler hub (`bcsCompile`) in the
two-channel random-oracle model, bridging `Cslib.Crypto.Protocols.ZK.IOP` directly to
`Cslib.Crypto.Protocols.BCS` (`Basic`, `ROM`, and `ROM.StateRestoration`) with all quantitative
errors and advantages stated cleanly in `ℝ≥0` via `Cslib.Crypto.Game.succProbability` and
`Cslib.Crypto.Game.advantage` ([BenSassonChiesaSpooner2016]; [ChiesaYogev2024], Chapters 23, 25,
and 31). Quantum random-oracle soundness (`Cslib.Crypto.QROM.bcs_qrom_soundness` in
`CslibFrontier/Crypto/Quantum/QROM/BcsQrom.lean`) provides the QROM counterpart without pulling
quantum Hilbert-space dependencies into this classical ROM hub.

## Main definitions

* `Cslib.Crypto.Protocols.ZK.BCSCompiledNIZK`: compiled two-channel ROM and deterministic
  non-interactive argument algorithms produced by the BCS transform.
* `Cslib.Crypto.Protocols.ZK.bcsCompile`: canonical BCS compiler from a depth-`d` `ZK.IOP`.
* `BCSCompiledNIZK.honestROMGame`, `BCSCompiledNIZK.romSoundnessGame`: honest completeness and
  adaptive soundness `Game`s in the lazy two-channel ROM.
* `Cslib.Crypto.Protocols.ZK.bcsChallengesOmitRootProg`,
  `Cslib.Crypto.Protocols.ZK.bcsVerifyOmitMerkleRoot`,
  `Cslib.Crypto.Protocols.ZK.bcsOmitRootSoundnessGame`: broken BCS verifier omitting Merkle root
  commitments from Fiat–Shamir challenge derivation.
* `Cslib.Crypto.Protocols.ZK.omitRootCheatingProver`: adaptive cheating prover against
  `bcsVerifyOmitMerkleRoot` on `ZK.challengeMatchIOP`.

## Main results

* `Cslib.Crypto.Protocols.ZK.bcsCompile_complete_det`,
  `Cslib.Crypto.Protocols.ZK.bcsCompile_complete`: perfect deterministic and lazy two-channel ROM
  completeness of `bcsCompile`.
* `Cslib.Crypto.Protocols.ZK.bcsCompile_rom_soundness_of_stateRestoration` and
  `Cslib.Crypto.Protocols.ZK.bcsCompile_rom_soundness_of_stateRestoration_of_prover_verifier`:
  adaptive two-channel ROM soundness in pure `ℝ≥0` from state-restoration soundness, bridging
  directly from `BCS.bcsROMSoundness_of_stateRestoration`.
* `Cslib.Crypto.Protocols.ZK.bcsCompile_omitMerkleRoot_soundness_advantage_one`: checked negative
  attack witness proving that omitting Merkle roots from Fiat–Shamir breaks BCS soundness on the
  `1 / |Chal|`-sound IOP `challengeMatchIOP` with exact advantage `1`.

## References

* [E. Ben-Sasson, A. Chiesa, N. Spooner, *Interactive Oracle Proofs*][BenSassonChiesaSpooner2016]
* [A. Chiesa, E. Yogev, *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024],
  Chapter 23 (Definition 23.2.2), Chapter 25 (Construction 25.1.1, Theorem 25.2.1), and
  Chapter 31 (Theorem 31.2.1).
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.ZK

open Cslib.Crypto Cslib.Crypto.Protocols.BCS Cslib.OracleComp Cslib.Probability
open scoped NNReal ENNReal

/-! ### Canonical BCS compiler (`bcsCompile`) -/

/-- A compiled non-interactive argument produced by the BCS transform for an `r`-round IOP,
exposing both two-channel ROM oracle programs and deterministic hash-instantiated algorithms. -/
structure BCSCompiledNIZK (r : ℕ) (Stmt Wit Sym Chal : Type) where
  /-- Honest prover program in the two-channel BCS random-oracle model. -/
  proveROM : Stmt → Wit → OracleComp (BCSROMSpec Stmt Chal) (BCSProof r Sym)
  /-- Verifier program in the two-channel BCS random-oracle model. -/
  verifyROM : Stmt → BCSProof r Sym → OracleComp (BCSROMSpec Stmt Chal) Bool
  /-- Deterministic prover instantiated with Merkle hash `(H, k)` and Fiat–Shamir oracle `hFS`. -/
  proveDet : (List Bool → List Bool → List Bool) → List Bool →
    (Stmt → List (List Bool) → Chal) → Stmt → Wit → BCSProof r Sym
  /-- Deterministic verifier instantiated with Merkle hash `(H, k)` and Fiat–Shamir oracle `hFS`. -/
  verifyDet : (List Bool → List Bool → List Bool) → List Bool →
    (Stmt → List (List Bool) → Chal) → Stmt → BCSProof r Sym → Bool

/-- **Canonical BCS compiler** (`bcsCompile`): compiles a depth-`d` `ZK.IOP` and symbol encoding
`encSym` into a non-interactive argument via Merkle commitments and transcript-chained Fiat–Shamir
([BenSassonChiesaSpooner2016]; [ChiesaYogev2024], Construction 25.1.1). -/
def bcsCompile {r d : ℕ} {Stmt Wit Sym Chal : Type}
    (iop : IOP r Stmt Wit (Fin (2 ^ d)) Sym Chal) (encSym : Sym → List Bool) :
    BCSCompiledNIZK r Stmt Wit Sym Chal where
  proveROM := bcsProveROM iop.toPublicCoinIOP encSym
  verifyROM := bcsVerifyROM iop.toPublicCoinIOP encSym
  proveDet H k hFS := bcsProve iop.toPublicCoinIOP H k encSym hFS
  verifyDet H k hFS := bcsVerify iop.toPublicCoinIOP H k encSym hFS

namespace BCSCompiledNIZK

variable {r : ℕ} {Stmt Wit Sym Chal : Type} (nizk : BCSCompiledNIZK r Stmt Wit Sym Chal)

/-- Honest ROM execution program: run `nizk.proveROM x w` and verify in the same oracle. -/
def honestROMProg (x : Stmt) (w : Wit) : OracleComp (BCSROMSpec Stmt Chal) Bool := do
  let prf ← nizk.proveROM x w
  nizk.verifyROM x prf

/-- Honest ROM completeness game with `σ`-bit Merkle digests. -/
noncomputable def honestROMGame [DecidableEq Stmt] [DecidableEq Chal]
    [Fintype Chal] [Nonempty Chal] (x : Stmt) (w : Wit) (σ : ℕ) : Game :=
  (OracleComp.runWith (RandomOracle.answer (bcsOracleDist Stmt Chal σ))
    (nizk.honestROMProg x w) (fun _ => none)).map Prod.fst

open Classical in
/-- Adaptive ROM soundness program: run cheating prover `P` to get `(x, prf)` and accept iff
`x ∉ lang` and `nizk.verifyROM x prf` returns `true`. -/
noncomputable def romSoundnessProg (lang : Set Stmt)
    (P : OracleComp (BCSROMSpec Stmt Chal) (Stmt × BCSProof r Sym)) :
    OracleComp (BCSROMSpec Stmt Chal) Bool := do
  let (x, prf) ← P
  let ok ← nizk.verifyROM x prf
  return decide (x ∉ lang) && ok

/-- Adaptive ROM soundness game with `σ`-bit Merkle digests. -/
noncomputable def romSoundnessGame [DecidableEq Stmt] [DecidableEq Chal]
    [Fintype Chal] [Nonempty Chal] (lang : Set Stmt)
    (P : OracleComp (BCSROMSpec Stmt Chal) (Stmt × BCSProof r Sym)) (σ : ℕ) : Game :=
  (OracleComp.runWith (RandomOracle.answer (bcsOracleDist Stmt Chal σ))
    (nizk.romSoundnessProg lang P) (fun _ => none)).map Prod.fst

end BCSCompiledNIZK

section CompilerTheorems

variable {r d : ℕ} {Stmt Wit Sym Chal : Type}

/-- `bcsCompile`'s `honestROMGame` equals `BCS.bcsHonestROMGame` on `iop.toPublicCoinIOP`. -/
@[simp, scoped grind =]
theorem bcsCompile_honestROMGame_eq [DecidableEq Stmt] [DecidableEq Chal]
    [Fintype Chal] [Nonempty Chal] (iop : IOP r Stmt Wit (Fin (2 ^ d)) Sym Chal)
    (encSym : Sym → List Bool) (x : Stmt) (w : Wit) (σ : ℕ) :
    (bcsCompile iop encSym).honestROMGame x w σ =
      bcsHonestROMGame iop.toPublicCoinIOP encSym x w σ := rfl

/-- `bcsCompile`'s `romSoundnessGame` equals `BCS.bcsSoundnessGame` on `iop.toPublicCoinIOP`. -/
@[simp, scoped grind =]
theorem bcsCompile_romSoundnessGame_eq [DecidableEq Stmt] [DecidableEq Chal]
    [Fintype Chal] [Nonempty Chal] (iop : IOP r Stmt Wit (Fin (2 ^ d)) Sym Chal)
    (encSym : Sym → List Bool) (lang : Set Stmt)
    (P : OracleComp (BCSROMSpec Stmt Chal) (Stmt × BCSProof r Sym)) (σ : ℕ) :
    (bcsCompile iop encSym).romSoundnessGame lang P σ =
      bcsSoundnessGame iop.toPublicCoinIOP encSym lang P σ := rfl

private theorem iopCompleteness_of_perfectCompleteness
    {iop : IOP r Stmt Wit (Fin (2 ^ d)) Sym Chal} {rel : Stmt → Wit → Prop}
    (hcomp : iop.PerfectCompleteness rel) :
    IOPCompleteness iop.toPublicCoinIOP rel := by
  intro x w hrel chals
  have h := hcomp x w hrel chals
  rw [← toZKIOP_toPublicCoinIOP iop, PublicCoinIOP.toZKIOP_verify,
    PublicCoinIOP.toZKIOP_honestOracles] at h
  exact h

/-- **Deterministic perfect completeness of `bcsCompile`**: for any fixed-length Merkle hash
`(H, k)` and any Fiat–Shamir oracle `hFS`, `verifyDet` accepts `proveDet` on every valid `(x, w)`.
-/
theorem bcsCompile_complete_det {iop : IOP r Stmt Wit (Fin (2 ^ d)) Sym Chal}
    {rel : Stmt → Wit → Prop} (hcomp : iop.PerfectCompleteness rel)
    (H : List Bool → List Bool → List Bool) (k : List Bool) {ℓ : ℕ}
    (hlen : ∀ y, (H k y).length = ℓ) (encSym : Sym → List Bool)
    (hFS : Stmt → List (List Bool) → Chal) {x : Stmt} {w : Wit} (hrel : rel x w) :
    (bcsCompile iop encSym).verifyDet H k hFS x
      ((bcsCompile iop encSym).proveDet H k hFS x w) = true :=
  bcsVerify_bcsProve_eq_true (iopCompleteness_of_perfectCompleteness hcomp) H k hlen encSym hFS hrel

/-- **Perfect lazy-ROM completeness of `bcsCompile`**: on every valid `(x, w)` and digest length
`σ`, `honestROMGame` outputs `PMF.pure true` (completeness error `0`). -/
theorem bcsCompile_complete [DecidableEq Stmt] [DecidableEq Chal] [Fintype Chal] [Nonempty Chal]
    {iop : IOP r Stmt Wit (Fin (2 ^ d)) Sym Chal} {rel : Stmt → Wit → Prop}
    (hcomp : iop.PerfectCompleteness rel) (encSym : Sym → List Bool)
    {x : Stmt} {w : Wit} (hrel : rel x w) (σ : ℕ) :
    (bcsCompile iop encSym).honestROMGame x w σ = PMF.pure true := by
  rw [bcsCompile_honestROMGame_eq]
  exact bcsHonestROMGame_eq_pure_true (iopCompleteness_of_perfectCompleteness hcomp) encSym hrel σ

/-- **Adaptive two-channel ROM soundness of `bcsCompile` from state-restoration soundness**
([BenSassonChiesaSpooner2016]; [ChiesaYogev2024], Theorem 25.2.1): stated cleanly in `ℝ≥0` via
`Game.succProbability` (converting internal `ℝ≥0∞` bounds from
`BCS.bcsROMSoundness_of_stateRestoration`). The state-restoration hypothesis `hsr` is
definitionally `iop.StateRestorationSoundness lang κ_sr`. -/
theorem bcsCompile_rom_soundness_of_stateRestoration
    [DecidableEq Stmt] [DecidableEq Chal] [Fintype Chal] [Nonempty Chal]
    {iop : IOP r Stmt Wit (Fin (2 ^ d)) Sym Chal} {lang : Set Stmt} {κ_sr : ℕ → ℝ≥0}
    (hsr : ∀ (b : ℕ)
      (P_SR : OracleComp (SRIOPSpec r d Stmt Sym Chal) (Stmt × SRIOPTranscript r d Sym Chal)),
      P_SR.IsQueryBounded b → Game.succProbability (iop.srSoundnessGame lang P_SR) ≤ κ_sr b)
    {encSym : Sym → List Bool} {decSym : List Bool → Sym}
    (hdec : Function.LeftInverse decSym encSym) (defaultSym : Sym) (σ : ℕ)
    {P : OracleComp (BCSROMSpec Stmt Chal) (Stmt × BCSProof r Sym)} {t_FS Q_MT : ℕ}
    (hFS : IsCostBounded bcsFSCost P t_FS)
    (hMT : IsCostBounded bcsMTCost ((bcsCompile iop encSym).romSoundnessProg lang P) Q_MT) :
    Game.succProbability ((bcsCompile iop encSym).romSoundnessGame lang P σ) ≤
      κ_sr (t_FS + r) +
        ((t_FS + r : ℕ) : ℝ≥0) * (((t_FS + r : ℕ) : ℝ≥0) * ((1 : ℝ≥0) / Fintype.card Chal)) +
        (Q_MT : ℝ≥0) * (((3 * Q_MT + r * (t_FS + r) : ℕ) : ℝ≥0) * ((1 : ℝ≥0) / 2 ^ σ)) := by
  have hsr' : IOPStateRestorationSoundness iop.toPublicCoinIOP lang (fun b => (κ_sr b : ℝ≥0∞)) := by
    intro b P_SR hb
    have h := hsr b P_SR hb
    rw [← ENNReal.coe_toNNReal (PMF.apply_ne_top (sriopSoundnessGame iop.toPublicCoinIOP lang P_SR)
      true)]
    exact ENNReal.coe_le_coe.mpr h
  have hrom := bcsROMSoundness_of_stateRestoration hsr' hdec defaultSym σ hFS hMT
  have hchal : (Fintype.card Chal : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hpow : ((2 : ℝ≥0) ^ σ) ≠ 0 := pow_ne_zero σ two_ne_zero
  have hrhs :
      (κ_sr (t_FS + r) : ℝ≥0∞) +
        ((t_FS + r : ℕ) : ℝ≥0∞) * (((t_FS + r : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / Fintype.card Chal)) +
        (Q_MT : ℝ≥0∞) * (((3 * Q_MT + r * (t_FS + r) : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ σ)) =
      ((κ_sr (t_FS + r) +
        ((t_FS + r : ℕ) : ℝ≥0) * (((t_FS + r : ℕ) : ℝ≥0) * ((1 : ℝ≥0) / Fintype.card Chal)) +
        (Q_MT : ℝ≥0) * (((3 * Q_MT + r * (t_FS + r) : ℕ) : ℝ≥0) * ((1 : ℝ≥0) / 2 ^ σ)) : ℝ≥0) :
        ℝ≥0∞) := by
    simp only [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_div hchal, ENNReal.coe_div hpow,
      ENNReal.coe_natCast, ENNReal.coe_one, ENNReal.coe_pow, ENNReal.coe_ofNat]
  rw [hrhs] at hrom
  refine ENNReal.coe_le_coe.mp ?_
  rw [Game.succProbability, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _),
    bcsCompile_romSoundnessGame_eq]
  exact hrom

/-- **Separate prover/verifier Merkle budget corollary** of
`bcsCompile_rom_soundness_of_stateRestoration` in pure `ℝ≥0`. -/
theorem bcsCompile_rom_soundness_of_stateRestoration_of_prover_verifier
    [DecidableEq Stmt] [DecidableEq Chal] [Fintype Chal] [Nonempty Chal]
    {iop : IOP r Stmt Wit (Fin (2 ^ d)) Sym Chal} {lang : Set Stmt} {κ_sr : ℕ → ℝ≥0}
    (hsr : ∀ (b : ℕ)
      (P_SR : OracleComp (SRIOPSpec r d Stmt Sym Chal) (Stmt × SRIOPTranscript r d Sym Chal)),
      P_SR.IsQueryBounded b → Game.succProbability (iop.srSoundnessGame lang P_SR) ≤ κ_sr b)
    {encSym : Sym → List Bool} {decSym : List Bool → Sym}
    (hdec : Function.LeftInverse decSym encSym) (defaultSym : Sym) (σ : ℕ)
    {P : OracleComp (BCSROMSpec Stmt Chal) (Stmt × BCSProof r Sym)} {t_MT t_FS q_V : ℕ}
    (hMT : IsCostBounded bcsMTCost P t_MT)
    (hFS : IsCostBounded bcsFSCost P t_FS)
    (hV : ∀ x prf, (x, prf) ∈ P.support →
      IsCostBounded bcsMTCost ((bcsCompile iop encSym).verifyROM x prf) q_V) :
    Game.succProbability ((bcsCompile iop encSym).romSoundnessGame lang P σ) ≤
      κ_sr (t_FS + r) +
        ((t_FS + r : ℕ) : ℝ≥0) * (((t_FS + r : ℕ) : ℝ≥0) * ((1 : ℝ≥0) / Fintype.card Chal)) +
        ((t_MT + q_V : ℕ) : ℝ≥0) *
          (((3 * (t_MT + q_V) + r * (t_FS + r) : ℕ) : ℝ≥0) * ((1 : ℝ≥0) / 2 ^ σ)) :=
  bcsCompile_rom_soundness_of_stateRestoration hsr hdec defaultSym σ hFS
    (isCostBounded_bcsMTCost_bcsSoundnessProg iop.toPublicCoinIOP encSym lang hMT hV)

end CompilerTheorems

/-! ### Checked negative attack witness: omitting Merkle roots from Fiat–Shamir -/

section OmitMerkleRootAttack

/-- Broken Fiat–Shamir challenge derivation that hashes the statement `x` (and prior challenges)
alone, omitting all Merkle root commitments (`[]` in place of `List.ofFn roots`). -/
def bcsChallengesOmitRootProg {r : ℕ} {Stmt Chal : Type} (x : Stmt) :
    OracleComp (BCSFSSpec Stmt Chal) (Fin r → Chal) :=
  match r with
  | 0 => return Fin.elim0
  | _ + 1 => do
    let prev ← bcsChallengesOmitRootProg x
    let c ← OracleComp.query (spec := BCSFSSpec Stmt Chal) (x, [], List.ofFn prev)
    return Fin.snoc prev c

/-- **Broken BCS ROM verifier (`bcsVerifyOmitMerkleRoot`)**: derives the Fiat–Shamir challenges
from the statement `x` alone (omitting the Merkle roots `prf.roots`), while still verifying all
Merkle authentication paths and running `iop.decide`. -/
def bcsVerifyOmitMerkleRoot {r d : ℕ} {Stmt Wit Sym Chal : Type}
    (iop : IOP r Stmt Wit (Fin (2 ^ d)) Sym Chal) (encSym : Sym → List Bool)
    (x : Stmt) (prf : BCSProof r Sym) : OracleComp (BCSROMSpec Stmt Chal) Bool := do
  let chals ← OracleComp.liftRight (spec₁ := MerkleHashSpec)
    (bcsChallengesOmitRootProg (r := r) x)
  OracleComp.liftLeft (spec₂ := BCSFSSpec Stmt Chal)
    (bcsVerifyOpeningsProg iop.toPublicCoinIOP encSym x prf chals)

open Classical in
/-- Soundness program for the broken Merkle-root-omitting BCS verifier. -/
noncomputable def bcsOmitRootSoundnessProg {r d : ℕ} {Stmt Wit Sym Chal : Type}
    (iop : IOP r Stmt Wit (Fin (2 ^ d)) Sym Chal) (encSym : Sym → List Bool) (lang : Set Stmt)
    (P : OracleComp (BCSROMSpec Stmt Chal) (Stmt × BCSProof r Sym)) :
    OracleComp (BCSROMSpec Stmt Chal) Bool := do
  let (x, prf) ← P
  let ok ← bcsVerifyOmitMerkleRoot iop encSym x prf
  return decide (x ∉ lang) && ok

/-- Soundness game in the lazy two-channel ROM for `bcsVerifyOmitMerkleRoot`. -/
noncomputable def bcsOmitRootSoundnessGame {r d : ℕ} {Stmt Wit Sym Chal : Type}
    [DecidableEq Stmt] [DecidableEq Chal] [Fintype Chal] [Nonempty Chal]
    (iop : IOP r Stmt Wit (Fin (2 ^ d)) Sym Chal) (encSym : Sym → List Bool) (lang : Set Stmt)
    (P : OracleComp (BCSROMSpec Stmt Chal) (Stmt × BCSProof r Sym)) (σ : ℕ) : Game :=
  (OracleComp.runWith (RandomOracle.answer (bcsOracleDist Stmt Chal σ))
    (bcsOmitRootSoundnessProg iop encSym lang P) (fun _ => none)).map Prod.fst

/-- Explicit cheating prover against `bcsVerifyOmitMerkleRoot`: queries the Fiat–Shamir oracle on
`(false, [], [])` *first* to learn `c`, builds the matching oracle table `fun _ => c`, computes
its genuine Merkle root and opening path, and outputs `(false, prf)`. -/
def omitRootCheatingProver {Chal : Type} (encSym : Chal → List Bool) :
    OracleComp (BCSROMSpec Bool Chal) (Bool × BCSProof 1 Chal) := do
  let c ← OracleComp.liftRight (spec₁ := MerkleHashSpec)
    (OracleComp.query (spec := BCSFSSpec Bool Chal) (false, [], []))
  let π : OracleTable 0 Chal := fun _ => c
  let rt ← OracleComp.liftLeft (spec₂ := BCSFSSpec Bool Chal)
    (merkleRootProg (oracleLeaves encSym 0 π))
  let path ← OracleComp.liftLeft (spec₂ := BCSFSSpec Bool Chal)
    (merklePathProg (oracleLeaves encSym 0 π) 0)
  return (false, { roots := fun _ => rt, openings := [⟨c, path⟩] })

/-- **Checked negative attack witness (`bcsCompile_omitMerkleRoot_soundness_advantage_one`)**:
omitting the Merkle root commitments from Fiat–Shamir challenge derivation allows
`omitRootCheatingProver` to make `bcsVerifyOmitMerkleRoot` accept the false statement `false`
(`false ∉ {true}`) on the `(1 / |Chal|)`-sound IOP `challengeMatchIOP` (see
`challengeMatchIOP_soundness`) with **exact soundness advantage `= 1`** for every challenge space
`Chal`, symbol encoding `encSym`, and digest length `σ`. -/
theorem bcsCompile_omitMerkleRoot_soundness_advantage_one (Chal : Type)
    [Fintype Chal] [Nonempty Chal] [DecidableEq Chal]
    (encSym : Chal → List Bool) (σ : ℕ) :
    (challengeMatchIOP Chal).Soundness iopBitRel (Fintype.card Chal : ℝ≥0)⁻¹ ∧
      (false ∉ ({true} : Set Bool)) ∧
      Game.advantage
        (bcsOmitRootSoundnessGame (challengeMatchIOP Chal) encSym {true}
          (omitRootCheatingProver encSym) σ)
        (PMF.pure false) = 1 := by
  refine ⟨challengeMatchIOP_soundness Chal, fun h => Bool.false_ne_true h, ?_⟩
  have hpure : bcsOmitRootSoundnessGame (challengeMatchIOP Chal) encSym {true}
      (omitRootCheatingProver encSym) σ = PMF.pure true := by
    refine OracleComp.map_fst_runWith_answer_eq_pure (bcsOracleDist Bool Chal σ)
      (bcsOmitRootSoundnessProg (challengeMatchIOP Chal) encSym {true}
        (omitRootCheatingProver encSym)) true fun h hh => ?_
    let hTree : List Bool → List Bool := fun msg => h (.inl msg)
    let f : BCSFSQuery Bool Chal → Chal := fun fsq => h (.inr fsq)
    have hEq : h = bcsOracle hTree f := funext fun | .inl _ => rfl | .inr _ => rfl
    have hlen : ∀ y, (hTree y).length = σ :=
      fun y => BitString.length_of_mem_support_uniformList (hh (.inl y))
    rw [hEq]
    set c : Chal := f (false, [], [])
    set π : OracleTable 0 Chal := fun _ => c
    have hmv : merkleVerify (fun _ => hTree) [] 0
        (merkleRoot (fun _ => hTree) [] (oracleLeaves encSym 0 π)) 0 (encSym c)
        (merklePath (fun _ => hTree) [] (oracleLeaves encSym 0 π) 0) = true :=
      merkleVerify_oracleLeaves (fun _ => hTree) [] hlen encSym 0 π ⟨0, by decide⟩
    have hnot : (false ∉ ({true} : Set Bool)) := fun h => Bool.false_ne_true h
    simp only [bcsOmitRootSoundnessProg, omitRootCheatingProver, bcsVerifyOmitMerkleRoot,
      bcsChallengesOmitRootProg, OracleComp.evalPure_bind, OracleComp.evalPure_liftRight,
      OracleComp.evalPure_liftLeft, OracleComp.evalPure_query, OracleComp.evalPure_pure,
      evalPure_merkleRootProg, evalPure_merklePathProg, evalPure_bcsVerifyOpeningsProg,
      bcsOracle, IOP.toPublicCoinIOP, challengeMatchIOP,
      List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_left, List.all_cons,
      List.all_nil, List.length_singleton, List.ofFn_zero, beq_self_eq_true, Bool.true_and,
      Bool.and_true, Bool.false_or, MerkleOpening.verify,
      decide_eq_true hnot, hmv, c, π]
    exact decide_eq_true rfl
  rw [hpure, Game.advantage_pure_false]
  simp only [Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one]

end OmitMerkleRootAttack

/-! ### Non-vacuity witness -/

-- Non-vacuity witness: `bcsCompile` on `challengeMatchIOP Bool` satisfies both perfect lazy-ROM
-- completeness on `true` (`iopBitRel true ()`) and the concrete `ℝ≥0` two-channel ROM soundness
-- bound (via `IOP.stateRestorationSoundness_of_roundByRound` and
-- `bcsCompile_rom_soundness_of_stateRestoration_of_prover_verifier`) for a concrete zero-query
-- cheating prover `P` (`t_FS = 0`, `t_MT = 0`, `q_V = 1`) with zero uninstantiated hypotheses.
private example (σ : ℕ) :
    let P : OracleComp (BCSROMSpec Bool Bool) (Bool × BCSProof 1 Bool) :=
      pure (false, { roots := fun _ => [], openings := [] })
    (bcsCompile (challengeMatchIOP Bool) (fun b => [b])).honestROMGame true () σ =
        PMF.pure true ∧
      Game.succProbability
          ((bcsCompile (challengeMatchIOP Bool) (fun b => [b])).romSoundnessGame {true} P σ) ≤
        ((0 + 1 : ℕ) : ℝ≥0) * (Fintype.card Bool : ℝ≥0)⁻¹ +
          ((0 + 1 : ℕ) : ℝ≥0) * (((0 + 1 : ℕ) : ℝ≥0) * ((1 : ℝ≥0) / Fintype.card Bool)) +
          ((0 + 1 : ℕ) : ℝ≥0) *
            (((3 * (0 + 1) + 1 * (0 + 1) : ℕ) : ℝ≥0) * ((1 : ℝ≥0) / 2 ^ σ)) := by
  let P : OracleComp (BCSROMSpec Bool Bool) (Bool × BCSProof 1 Bool) :=
    pure (false, { roots := fun _ => [], openings := [] })
  have hrbr := challengeMatchIOP_rbr Bool
  have hsr := IOP.stateRestorationSoundness_of_roundByRound hrbr.init_doomed hrbr.step_doomed
    hrbr.reject_of_doomed hrbr.escape_le
  have hdec : Function.LeftInverse (fun l : List Bool => l.headD false) (fun b => [b]) :=
    fun _ => rfl
  have hMT : IsCostBounded bcsMTCost P 0 := IsCostBounded.pure _ 0
  have hFS : IsCostBounded bcsFSCost P 0 := IsCostBounded.pure _ 0
  have hV : ∀ x prf, (x, prf) ∈ P.support →
      IsCostBounded bcsMTCost
        ((bcsCompile (challengeMatchIOP Bool) (fun b => [b])).verifyROM x prf) 1 :=
    fun x prf _ => isCostBounded_bcsMTCost_bcsVerifyROM_of_query_count
      (challengeMatchIOP Bool).toPublicCoinIOP (fun b => [b]) x prf (q_iop := 1) fun _ => le_rfl
  exact ⟨bcsCompile_complete (challengeMatchIOP_complete Bool) (fun b => [b]) rfl σ,
    bcsCompile_rom_soundness_of_stateRestoration_of_prover_verifier hsr hdec false σ hMT hFS hV⟩

end Cslib.Crypto.Protocols.ZK
