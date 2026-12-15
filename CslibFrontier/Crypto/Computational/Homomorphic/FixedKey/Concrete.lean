/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
public import CslibFrontier.Crypto.Computational.Control
public import CslibFrontier.Crypto.Computational.Encryption.StageControl
public import CslibFrontier.Crypto.Computational.Homomorphic.FixedKey.Bootstrapping
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete Finite-Control Bounds and Refutations for Fixed-Key FHE

Provides concrete finite-control (`ControlProfile` / `StageControlProfile`) IND-CPA bounds,
`< 1` operating-regime conditions, asymptotic `Encryption.INDCPA` recovery, and sharp necessity /
break refutation witnesses for the fixed-key homomorphic scheme construction
(`CslibFrontier/Crypto/Computational/Homomorphic/FixedKey/Basic.lean`, `Reduction.lean`, and
`Security.lean`, `#4088`, `#5285`, `#11120`):

* `fixedKeyConcreteError`, `fixedKeyConcreteError_mono`, and `fixedKeyConcreteError_lt_one`:
  concrete `2 * wCirc + wBase` advantage error surface, monotonicity, and explicit `< 1` regime
  whenever `wCirc < 1 / 4` and `wBase < 1 / 2`.
* `exists_withinDistinguisherControl_publicKeyGame` and `exists_withinStageControl_zeroAdversary`:
  adversary-independent finite-control `ControlProfile` / `StageControlProfile` lifts for the
  circular-key distinguishing wrapper `publicKeyGame` and the all-zero key reduction
  `zeroAdversary`, preserving tape counts, control-state cardinalities, and polynomial step
  schedules across all security parameters.
* `indistinguishableWithin_keyGen`, `indistinguishableWithin_scheme`,
  `indCPA_keyGen_of_controlWithin`, and `indCPA_scheme_of_controlWithin`: concrete
  `Game.IndistinguishableWithin` security transfer and asymptotic recovery of `Encryption.INDCPA`
  for `(keyGen E, encrypt E)` and `scheme D` from finite-control circular-key and base IND-CPA
  bounds.
* **Necessity and break refutations**:
  - `baseLeakScheme` and `baseLeakAdversary`: witnesses that `CircularSecure` holds with exact
    advantage `0` and constant secret width `0`, yet dropping base IND-CPA breaks `keyGen` /
    `encrypt` with exact advantage `1`, refuting every concrete bound `< 1`.
  - `varWidthScheme` and `varWidthMismatchAdversary`: witnesses that fixed secret-key width
    (`hwidth`) is necessary for `zeroAdversary` to simulate `circularPublicKey false`, separating
    the two distributions by exact advantage `1 / 2` despite `0` circular and `0` base advantage.
  - `keyRecoveryAdversary`, `advantage_keyGen_eq_one_of_recover`, and `circularRecoverScheme`:
    shows that any scheme admitting polynomial-time circular secret-key recovery and decryption
    breaks fixed-key IND-CPA with exact advantage `1`, with an explicit checked scheme witness.

## Main definitions

* `Cslib.Crypto.Homomorphic.FixedKey.fixedKeyConcreteError`: concrete `2 * wCirc + wBase`
  fixed-key IND-CPA error bound.
* `Cslib.Crypto.Homomorphic.FixedKey.baseLeakScheme`,
  `Cslib.Crypto.Homomorphic.FixedKey.baseLeakAdversary`: base-IND-CPA necessity counterexample.
* `Cslib.Crypto.Homomorphic.FixedKey.varWidthScheme`,
  `Cslib.Crypto.Homomorphic.FixedKey.varWidthMismatchAdversary`: secret-key width necessity
  counterexample for `zeroAdversary`.
* `Cslib.Crypto.Homomorphic.FixedKey.keyRecoveryAdversary`,
  `Cslib.Crypto.Homomorphic.FixedKey.circularRecoverScheme`: circular-key-recovery break adversary
  and concrete scheme witness.

## Main results

* `Cslib.Crypto.Homomorphic.FixedKey.fixedKeyConcreteError_lt_one`
* `Cslib.Crypto.Homomorphic.FixedKey.exists_withinDistinguisherControl_publicKeyGame`
* `Cslib.Crypto.Homomorphic.FixedKey.exists_withinStageControl_zeroAdversary`
* `Cslib.Crypto.Homomorphic.FixedKey.indistinguishableWithin_keyGen`
* `Cslib.Crypto.Homomorphic.FixedKey.indistinguishableWithin_scheme`
* `Cslib.Crypto.Homomorphic.FixedKey.indCPA_keyGen_of_controlWithin`
* `Cslib.Crypto.Homomorphic.FixedKey.indCPA_scheme_of_controlWithin`
* `Cslib.Crypto.Homomorphic.FixedKey.not_indCPA_baseLeakScheme`
* `Cslib.Crypto.Homomorphic.FixedKey.advantage_varWidth_zeroAdversary_gap`
* `Cslib.Crypto.Homomorphic.FixedKey.advantage_keyGen_eq_one_of_recover`
* `Cslib.Crypto.Homomorphic.FixedKey.not_indCPA_circularRecoverScheme`
* `Cslib.Crypto.Homomorphic.FixedKey.not_circularSecure_circularRecoverScheme`

## References

* [C. Gentry, *Fully homomorphic encryption using ideal lattices*][Gentry2009]
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Sections 3.11
  and 11.2.
-/

public section

namespace Cslib.Crypto.Homomorphic.FixedKey

open Cslib Cslib.Probability Cslib.Probability.ControlTime
open _root_.Turing _root_.Turing.MultiTapeTM
open scoped NNReal Encryption

section ConcreteError

/-- Concrete fixed-key IND-CPA error surface combining the two circular-key distinguishing terms
`wCirc` and the zero-key base IND-CPA term `wBase`. -/
@[expose] noncomputable def fixedKeyConcreteError (wCirc wBase : ℝ≥0) : ℝ≥0 :=
  2 * wCirc + wBase

/-- `fixedKeyConcreteError` is monotone in both arguments. -/
theorem fixedKeyConcreteError_mono {wCirc wCirc' wBase wBase' : ℝ≥0}
    (hcirc : wCirc ≤ wCirc') (hbase : wBase ≤ wBase') :
    fixedKeyConcreteError wCirc wBase ≤ fixedKeyConcreteError wCirc' wBase' :=
  add_le_add (mul_le_mul_right hcirc 2) hbase

/-- Non-trivial `< 1` operating regime for `fixedKeyConcreteError`: `wCirc < 1 / 4` and
`wBase < 1 / 2` guarantee `fixedKeyConcreteError wCirc wBase < 1`. -/
theorem fixedKeyConcreteError_lt_one {wCirc wBase : ℝ≥0}
    (hcirc : wCirc < 1 / 4) (hbase : wBase < 1 / 2) :
    fixedKeyConcreteError wCirc wBase < 1 := by
  rw [← NNReal.coe_lt_coe] at hcirc hbase ⊢
  simp only [fixedKeyConcreteError, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div,
    NNReal.coe_one, NNReal.coe_ofNat] at hcirc hbase ⊢
  linarith

end ConcreteError

section FiniteControl

/-- Adversary-independent finite-control lift for `publicKeyGame`: fixed reduction overheads
`(kCirc, sCirc, cCirc, dCirc)` lift any `WithinStageControl` adversary to a uniform
`WithinDistinguisherControl` bound across both challenge bits `false` and `true`. -/
theorem exists_withinDistinguisherControl_publicKeyGame {E : Scheme}
    (hencrypt : IsPPTOn (encKeyedInput encBool) encBits
      fun (n, pk, bit) => E.encrypt n pk bit) :
    ∃ kCirc sCirc cCirc dCirc : ℕ, 1 ≤ cCirc ∧ 1 ≤ dCirc ∧
      ∀ (n : ℕ) (adversary : Encryption.Adversary) (B : Encryption.StageControlProfile)
        (bit : Bool),
        Encryption.WithinStageControl encBool n B adversary →
        WithinDistinguisherControl n
          (Encryption.twoStageWrapperControlProfile kCirc sCirc cCirc dCirc B)
          fun κ word => publicKeyGame E adversary bit κ (publicKeyDecoder.decode word) := by
  let prepChoose : ℕ × List Bool → ℕ × List Bool :=
    fun x => (x.1, encPublicKey (publicKeyDecoder.decode x.2))
  let glue : Bool → (ℕ × List Bool) × Encryption.ChoiceOut Bool → ProbComp (List Bool) :=
    fun bit (x, choice) =>
      E.encrypt x.1 (publicKeyDecoder.decode x.2).1 (if bit then choice.msg₁ else choice.msg₀)
  let prepGuess : Bool → ((ℕ × List Bool) × Encryption.ChoiceOut Bool) × List Bool →
      ℕ × List Bool × List Bool :=
    fun _ ((x, choice), ct) => (x.1, choice.state, ct)
  let post : (((ℕ × List Bool) × Encryption.ChoiceOut Bool) × List Bool) × Bool → Bool :=
    fun (_, b) => b
  have hprepChoose :
      ComputableInPolyTime prepChoose (encProd encUnary encBits) (encProd encUnary encBits) := by
    ppt
  have hglue : ∀ bit : Bool,
      IsPPTOn (encProd (encProd encUnary encBits) (Encryption.encChoiceOut encBool)) encBits
        (glue bit) := by
    intro bit
    ppt
  have hprepGuess : ∀ bit : Bool,
      ComputableInPolyTime (prepGuess bit)
        (encProd (encProd (encProd encUnary encBits) (Encryption.encChoiceOut encBool)) encBits)
        Encryption.encGuessInput := by
    intro bit
    ppt
  have hpost :
      ComputableInPolyTime post
        (encProd (encProd (encProd (encProd encUnary encBits) (Encryption.encChoiceOut encBool))
          encBits) encBool)
        encBool := by
    ppt
  obtain ⟨kCirc, sCirc, cCirc, dCirc, hc, hd, hwrap⟩ :=
    Encryption.exists_twoStageWrapper_bool_controlTime hprepChoose hglue hprepGuess hpost
  refine ⟨kCirc, sCirc, cCirc, dCirc, hc, hd, fun n adversary B bit hB => ?_⟩
  refine (hwrap n adversary B bit hB).congr fun x => ?_
  simp only [publicKeyGame, prepChoose, glue, prepGuess, post, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.bind_pure]

/-- Adversary-independent finite-control lift for `zeroAdversary`: fixed reduction overheads
`(kZero, sZero, cZero, dZero)` lift `B.choose` via `samplePrepareControlProfile` while keeping
`B.guess` unchanged. -/
theorem exists_withinStageControl_zeroAdversary {E : Scheme}
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) E.keyGen)
    (hencrypt : IsPPTOn (encKeyedInput encBool) encBits
      fun (n, pk, bit) => E.encrypt n pk bit) :
    ∃ kZero sZero cZero dZero : ℕ, 1 ≤ cZero ∧ 1 ≤ dZero ∧
      ∀ (n : ℕ) (B : Encryption.StageControlProfile) (adversary : Encryption.Adversary),
        Encryption.WithinStageControl encBool n B adversary →
        Encryption.WithinStageControl encBool n
          ⟨samplePrepareControlProfile kZero sZero cZero dZero B.choose, B.guess⟩
          (zeroAdversary E adversary) := by
  let samp : ℕ × List Bool → ProbComp (List (List Bool)) := fun x => do
    let auxiliary ← E.keyGen x.1
    E.encryptBits x.1 x.2 (List.replicate auxiliary.2.length false)
  let prep : (ℕ × List Bool) × List (List Bool) → ℕ × List Bool :=
    fun (x, encrypted) => (x.1, encPublicKey (x.2, encrypted))
  have hsamp : IsPPTOn (encProd encUnary encBits) (encList encBits) samp := by
    have _ := Scheme.isPPTOn_encryptBits hencrypt
      (input := encProd (encProd encUnary encBits) (encProd encBits encBits))
      (n := fun p => p.1.1) (pk := fun p => p.1.2)
      (bits := fun p => List.replicate p.2.2.length false)
    ppt
  have hprep :
      ComputableInPolyTime prep
        (encProd (encProd encUnary encBits) (encList encBits))
        (encProd encUnary encBits) := by
    ppt
  obtain ⟨kZero, sZero, cZero, dZero, hc, hd, hwrap⟩ :=
    exists_withinControlProfile_samplePrepare hsamp hprep
  refine ⟨kZero, sZero, cZero, dZero, hc, hd, fun n B adversary hB => ⟨?_, hB.2⟩⟩
  refine (hwrap n B.choose (fun x => adversary.choose x.1 x.2) hB.1).congr fun x => ?_
  simp only [zeroAdversary, samp, prep, ProbComp.eval_bind, PMF.bind_bind]

/-- Concrete finite-control IND-CPA bound for `(keyGen E, encrypt E)` from
`WithinDistinguisherControl` circular-key indistinguishability `εCirc` and `WithinStageControl`
base IND-CPA indistinguishability `εBase`. -/
theorem indistinguishableWithin_keyGen {E : Scheme}
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) E.keyGen)
    (hencrypt : IsPPTOn (encKeyedInput encBool) encBits
      fun (n, pk, bit) => E.encrypt n pk bit)
    (width : ℕ → ℕ)
    (hwidth : ∀ n, ∀ keys ∈ (ProbComp.eval (E.keyGen n)).support, keys.2.length = width n)
    {εCirc : ℕ → ControlProfile → ℝ≥0}
    (hcirc : Game.IndistinguishableWithin
      (fun D n => distinguishingGame
        (ProbComp.eval (encPublicKey <$> Encryption.circularPublicKey E.keyGen E.encrypt true n))
        (D n))
      (fun D n => distinguishingGame
        (ProbComp.eval (encPublicKey <$> Encryption.circularPublicKey E.keyGen E.encrypt false n))
        (D n))
      WithinDistinguisherControl εCirc)
    {εBase : ℕ → Encryption.StageControlProfile → ℝ≥0}
    (hbase : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (Encryption.game E.keyGen E.encrypt adversary false n))
      (fun adversary n => ProbComp.eval (Encryption.game E.keyGen E.encrypt adversary true n))
      (Encryption.WithinStageControl encBool) εBase) :
    ∃ kCirc sCirc cCirc dCirc kZero sZero cZero dZero : ℕ,
      1 ≤ cCirc ∧ 1 ≤ dCirc ∧ 1 ≤ cZero ∧ 1 ≤ dZero ∧
        Game.IndistinguishableWithin
          (fun adversary n => ProbComp.eval
            (Encryption.game (keyGen E) (encrypt E) adversary false n))
          (fun adversary n => ProbComp.eval
            (Encryption.game (keyGen E) (encrypt E) adversary true n))
          (Encryption.WithinStageControl encBool)
          fun n B => fixedKeyConcreteError
            (εCirc n (Encryption.twoStageWrapperControlProfile kCirc sCirc cCirc dCirc B))
            (εBase n ⟨samplePrepareControlProfile kZero sZero cZero dZero B.choose, B.guess⟩) := by
  obtain ⟨kCirc, sCirc, cCirc, dCirc, hcCirc, hdCirc, hwrapCirc⟩ :=
    exists_withinDistinguisherControl_publicKeyGame hencrypt
  obtain ⟨kZero, sZero, cZero, dZero, hcZero, hdZero, hwrapZero⟩ :=
    exists_withinStageControl_zeroAdversary hkeyGen hencrypt
  refine ⟨kCirc, sCirc, cCirc, dCirc, kZero, sZero, cZero, dZero,
    hcCirc, hdCirc, hcZero, hdZero, fun n B adversary hB => ?_⟩
  have hle := advantage_keyGen_le adversary n (width n) (hwidth n)
  have hc (bit : Bool) : Game.advantage
      (ProbComp.eval (Encryption.circularPublicKey E.keyGen E.encrypt true n >>=
        publicKeyGame E adversary bit n))
      (ProbComp.eval (Encryption.circularPublicKey E.keyGen E.encrypt false n >>=
        publicKeyGame E adversary bit n)) ≤
      εCirc n (Encryption.twoStageWrapperControlProfile kCirc sCirc cCirc dCirc B) := by
    have h := hcirc n (Encryption.twoStageWrapperControlProfile kCirc sCirc cCirc dCirc B)
      (fun κ word => publicKeyGame E adversary bit κ (publicKeyDecoder.decode word))
      (hwrapCirc n adversary B bit hB)
    simp only [distinguishingGame, Game.withSetup, ProbComp.eval_map,
      PMF.bind_map, Function.comp_def] at h
    have hcongr : (fun x => (publicKeyGame E adversary bit n
        (publicKeyDecoder.decode (encPublicKey x))).eval) =
        fun x => (publicKeyGame E adversary bit n x).eval :=
      funext fun ⟨pk, cts⟩ => by rw [publicKeyDecoder_decode_enc]
    simp only [ProbComp.eval_bind]
    rwa [hcongr] at h
  have hb :
      Encryption.advantage (Encryption.game E.keyGen E.encrypt (zeroAdversary E adversary)) n ≤
        εBase n ⟨samplePrepareControlProfile kZero sZero cZero dZero B.choose, B.guess⟩ :=
    hbase n _ (zeroAdversary E adversary) (hwrapZero n B adversary hB)
  calc Encryption.advantage (Encryption.game (keyGen E) (encrypt E) adversary) n
      ≤ _ := hle
    _ ≤ εCirc n _ + εBase n _ + εCirc n _ := add_le_add (add_le_add (hc false) hb) (hc true)
    _ = fixedKeyConcreteError _ _ := by
        simp only [fixedKeyConcreteError]
        ring

/-- Concrete finite-control IND-CPA bound specialized to `FixedKey.scheme D`. -/
theorem indistinguishableWithin_scheme {E : Scheme} {secretWidth ciphertextWidth : ℕ → ℕ}
    (D : DecryptionCircuits E secretWidth ciphertextWidth)
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) E.keyGen)
    (hencrypt : IsPPTOn (encKeyedInput encBool) encBits
      fun (n, pk, bit) => E.encrypt n pk bit)
    (width : ℕ → ℕ)
    (hwidth : ∀ n, ∀ keys ∈ (ProbComp.eval (E.keyGen n)).support, keys.2.length = width n)
    {εCirc : ℕ → ControlProfile → ℝ≥0}
    (hcirc : Game.IndistinguishableWithin
      (fun D' n => distinguishingGame
        (ProbComp.eval (encPublicKey <$> Encryption.circularPublicKey E.keyGen E.encrypt true n))
        (D' n))
      (fun D' n => distinguishingGame
        (ProbComp.eval (encPublicKey <$> Encryption.circularPublicKey E.keyGen E.encrypt false n))
        (D' n))
      WithinDistinguisherControl εCirc)
    {εBase : ℕ → Encryption.StageControlProfile → ℝ≥0}
    (hbase : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (Encryption.game E.keyGen E.encrypt adversary false n))
      (fun adversary n => ProbComp.eval (Encryption.game E.keyGen E.encrypt adversary true n))
      (Encryption.WithinStageControl encBool) εBase) :
    ∃ kCirc sCirc cCirc dCirc kZero sZero cZero dZero : ℕ,
      1 ≤ cCirc ∧ 1 ≤ dCirc ∧ 1 ≤ cZero ∧ 1 ≤ dZero ∧
        Game.IndistinguishableWithin
          (fun adversary n => ProbComp.eval
            (Encryption.game (scheme D).keyGen (scheme D).encrypt adversary false n))
          (fun adversary n => ProbComp.eval
            (Encryption.game (scheme D).keyGen (scheme D).encrypt adversary true n))
          (Encryption.WithinStageControl encBool)
          fun n B => fixedKeyConcreteError
            (εCirc n (Encryption.twoStageWrapperControlProfile kCirc sCirc cCirc dCirc B))
            (εBase n ⟨samplePrepareControlProfile kZero sZero cZero dZero B.choose, B.guess⟩) :=
  indistinguishableWithin_keyGen hkeyGen hencrypt width hwidth hcirc hbase

/-- Recover uniform strict-PPT `Encryption.INDCPA (keyGen E) (encrypt E)` from finite-control
circular-key and base IND-CPA bounds whose concrete errors are negligible along polynomial step
schedules. -/
theorem indCPA_keyGen_of_controlWithin {E : Scheme}
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) E.keyGen)
    (hencrypt : IsPPTOn (encKeyedInput encBool) encBits
      fun (n, pk, bit) => E.encrypt n pk bit)
    (width : ℕ → ℕ)
    (hwidth : ∀ n, ∀ keys ∈ (ProbComp.eval (E.keyGen n)).support, keys.2.length = width n)
    {εCirc : ℕ → ControlProfile → ℝ≥0}
    (hcirc : Game.IndistinguishableWithin
      (fun D n => distinguishingGame
        (ProbComp.eval (encPublicKey <$> Encryption.circularPublicKey E.keyGen E.encrypt true n))
        (D n))
      (fun D n => distinguishingGame
        (ProbComp.eval (encPublicKey <$> Encryption.circularPublicKey E.keyGen E.encrypt false n))
        (D n))
      WithinDistinguisherControl εCirc)
    (hnegCirc : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => εCirc n B)
    {εBase : ℕ → Encryption.StageControlProfile → ℝ≥0}
    (hbase : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (Encryption.game E.keyGen E.encrypt adversary false n))
      (fun adversary n => ProbComp.eval (Encryption.game E.keyGen E.encrypt adversary true n))
      (Encryption.WithinStageControl encBool) εBase)
    (hnegBase : ∀ B : Encryption.StageControlProfile,
      PolynomiallyBounded B.choose.profile → PolynomiallyBounded B.guess.profile →
      Negligible fun n => εBase n B) :
    Encryption.INDCPA (keyGen E) (encrypt E) := by
  obtain ⟨kCirc, sCirc, cCirc, dCirc, kZero, sZero, cZero, dZero, _, _, _, _, hconc⟩ :=
    indistinguishableWithin_keyGen hkeyGen hencrypt width hwidth hcirc hbase
  intro adversary hadversary
  obtain ⟨B, hBchoose, hBguess, hB⟩ :=
    Encryption.AdversaryOf.IsPPT.exists_withinStageControl hadversary
  have hnegC := hnegCirc (Encryption.twoStageWrapperControlProfile kCirc sCirc cCirc dCirc B)
    (Encryption.polynomiallyBounded_twoStageWrapperSteps hBchoose hBguess)
  have hnegB := hnegBase ⟨samplePrepareControlProfile kZero sZero cZero dZero B.choose, B.guess⟩
    (polynomiallyBounded_samplePrepareSteps hBchoose) hBguess
  exact negligible_of_le ((hnegC.const_mul 2).add hnegB) fun n =>
    hconc n B adversary (hB n)

/-- Recover uniform strict-PPT `Encryption.INDCPA (scheme D).keyGen (scheme D).encrypt` from
finite-control circular-key and base IND-CPA bounds. -/
theorem indCPA_scheme_of_controlWithin {E : Scheme} {secretWidth ciphertextWidth : ℕ → ℕ}
    (D : DecryptionCircuits E secretWidth ciphertextWidth)
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) E.keyGen)
    (hencrypt : IsPPTOn (encKeyedInput encBool) encBits
      fun (n, pk, bit) => E.encrypt n pk bit)
    (width : ℕ → ℕ)
    (hwidth : ∀ n, ∀ keys ∈ (ProbComp.eval (E.keyGen n)).support, keys.2.length = width n)
    {εCirc : ℕ → ControlProfile → ℝ≥0}
    (hcirc : Game.IndistinguishableWithin
      (fun D' n => distinguishingGame
        (ProbComp.eval (encPublicKey <$> Encryption.circularPublicKey E.keyGen E.encrypt true n))
        (D' n))
      (fun D' n => distinguishingGame
        (ProbComp.eval (encPublicKey <$> Encryption.circularPublicKey E.keyGen E.encrypt false n))
        (D' n))
      WithinDistinguisherControl εCirc)
    (hnegCirc : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => εCirc n B)
    {εBase : ℕ → Encryption.StageControlProfile → ℝ≥0}
    (hbase : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (Encryption.game E.keyGen E.encrypt adversary false n))
      (fun adversary n => ProbComp.eval (Encryption.game E.keyGen E.encrypt adversary true n))
      (Encryption.WithinStageControl encBool) εBase)
    (hnegBase : ∀ B : Encryption.StageControlProfile,
      PolynomiallyBounded B.choose.profile → PolynomiallyBounded B.guess.profile →
      Negligible fun n => εBase n B) :
    Encryption.INDCPA (scheme D).keyGen (scheme D).encrypt :=
  indCPA_keyGen_of_controlWithin hkeyGen hencrypt width hwidth hcirc hnegCirc hbase hnegBase

end FiniteControl

section Refutations

/-! ### Base IND-CPA necessity (`baseLeakScheme`) -/

/-- A trivial-key homomorphic scheme whose secret key has constant width `0` (hence perfectly
circular-secure with `0` advantage) while its encryption directly outputs `[bit]`, violating
base IND-CPA. -/
@[expose] def baseLeakScheme : Scheme where
  keyGen _ := pure ([], [])
  encrypt _ _ bit := pure [bit]
  decrypt _ _ ct := ct.headD false
  evaluate _ _ _ _ := pure [false]
  permitted _ _ := True

/-- Adversary that challenges `(false, true)` and outputs the head bit of the ciphertext. -/
@[expose] def baseLeakAdversary : Encryption.Adversary where
  choose _ _ := pure ⟨⟨false, true⟩, []⟩
  guess _ _ ct := pure (ct.headD false)

/-- `baseLeakAdversary` is uniform strict PPT. -/
theorem isPPT_baseLeakAdversary : baseLeakAdversary.IsPPT := by
  dsimp only [Encryption.Adversary.IsPPT, Encryption.AdversaryOf.IsPPT, baseLeakAdversary]
  refine ⟨?_, ?_⟩ <;> ppt

/-- `baseLeakScheme` satisfies constant secret-key width `0` and exact `0` circular
distinguishing advantage. -/
theorem circular_advantage_baseLeakScheme_eq_zero (n : ℕ)
    (distinguisher : List Bool × List (List Bool) → ProbComp Bool) :
    Game.advantage
      (ProbComp.eval
        (Encryption.circularPublicKey baseLeakScheme.keyGen baseLeakScheme.encrypt true n >>=
          distinguisher))
      (ProbComp.eval
        (Encryption.circularPublicKey baseLeakScheme.keyGen baseLeakScheme.encrypt false n >>=
          distinguisher)) = 0 := by
  simp [Encryption.circularPublicKey, baseLeakScheme]

/-- Even with `0`-advantage circular security and constant secret width `0`, `baseLeakAdversary`
breaks fixed-key `baseLeakScheme` with exact advantage `1`, witnessing that base IND-CPA is
necessary. -/
theorem advantage_baseLeakAdversary_eq_one (n : ℕ) :
    Encryption.advantage
      (Encryption.game (keyGen baseLeakScheme) (encrypt baseLeakScheme) baseLeakAdversary) n =
      1 := by
  simp [Encryption.advantage, Encryption.game, Encryption.gameOn, keyGen, encrypt,
    baseLeakScheme, baseLeakAdversary, Scheme.encryptBits, Game.advantage, Game.succProbability]

/-- `baseLeakScheme` fails uniform asymptotic `Encryption.INDCPA` despite exact `0` circular
distinguishing advantage and constant secret width `0`. -/
theorem not_indCPA_baseLeakScheme :
    ¬ Encryption.INDCPA (keyGen baseLeakScheme) (encrypt baseLeakScheme) := by
  intro hsec
  have hneg := hsec baseLeakAdversary isPPT_baseLeakAdversary
  have h1 : ∀ n, (1 : ℝ≥0) ≤ Encryption.advantage
      (Encryption.game (keyGen baseLeakScheme) (encrypt baseLeakScheme) baseLeakAdversary) n :=
    fun n => le_of_eq (advantage_baseLeakAdversary_eq_one n).symm
  obtain ⟨m, hm⟩ := (negligible_iff _).mp (negligible_of_le hneg h1) 0 (1 : ℝ≥0) one_pos
  have h := hm m le_rfl
  norm_num at h

/-! ### Secret-key width necessity (`varWidthScheme`) -/

/-- A scheme with `0` circular advantage and `0` base IND-CPA advantage whose secret-key length
depends on the public key (`pk = [true] → sk = [true]` vs `pk = [false] → sk = []`), violating the
constant-width hypothesis `hwidth`. -/
@[expose] noncomputable def varWidthScheme : Scheme where
  keyGen _ := do
    let b ← ProbComp.uniform Bool
    pure ([b], if b then [true] else [])
  encrypt _ _ _ := pure [false]
  decrypt _ _ _ := false
  evaluate _ _ _ _ := pure [false]
  permitted _ _ := True

/-- Adversary checking whether `publicKeyDecoder.decode word` matches the `pk` vs `encrypted.length`
invariant `(pk == [true]) == (encrypted.length == 1)` and propagating that bit into `state`. -/
@[expose] def varWidthMismatchAdversary : Encryption.Adversary where
  choose _ word :=
    let (pk, encrypted) := publicKeyDecoder.decode word
    pure ⟨⟨false, true⟩, [(pk == [true]) == (encrypted.length == 1)]⟩
  guess _ state _ := pure (state.headD false)

/-- `varWidthMismatchAdversary` is uniform strict PPT. -/
theorem isPPT_varWidthMismatchAdversary : varWidthMismatchAdversary.IsPPT := by
  dsimp only [Encryption.Adversary.IsPPT, Encryption.AdversaryOf.IsPPT, varWidthMismatchAdversary]
  refine ⟨?_, ?_⟩ <;> ppt

/-- `varWidthScheme` has exact `0` circular distinguishing advantage and exact `0` base IND-CPA
advantage against every adversary, yet `varWidthMismatchAdversary` separates
`circularPublicKey false` (invariant probability `1`) from `zeroAdversary` (independent coin
probability `1 / 2`) by exact advantage `1 / 2`, refuting `eval_zeroAdversary` when `hwidth` is
dropped. -/
theorem advantage_varWidth_zeroAdversary_gap (n : ℕ) :
    Game.advantage
      (ProbComp.eval
        (Encryption.circularPublicKey varWidthScheme.keyGen varWidthScheme.encrypt false n >>=
          publicKeyGame varWidthScheme varWidthMismatchAdversary false n))
      (ProbComp.eval (Encryption.game varWidthScheme.keyGen varWidthScheme.encrypt
        (zeroAdversary varWidthScheme varWidthMismatchAdversary) false n)) = (1 / 2 : ℝ≥0) := by
  have hL_prog : (Encryption.circularPublicKey varWidthScheme.keyGen varWidthScheme.encrypt false n
      >>= publicKeyGame varWidthScheme varWidthMismatchAdversary false n) =
      (do
        let _ ← ProbComp.uniform Bool
        pure true) := by
    simp only [Encryption.circularPublicKey, varWidthScheme, publicKeyGame,
      varWidthMismatchAdversary, bind_assoc, pure_bind]
    congr 1; funext b
    cases b <;> simp [List.mapM_nil, List.mapM_cons, publicKeyDecoder_decode_enc]
  have hL : ProbComp.eval (Encryption.circularPublicKey varWidthScheme.keyGen
      varWidthScheme.encrypt false n >>=
        publicKeyGame varWidthScheme varWidthMismatchAdversary false n) = PMF.pure true := by
    rw [hL_prog]
    ext x
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform, PMF.bind_apply,
      PMF.pure_apply, PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat, tsum_bool]
    cases x <;> simp [ENNReal.inv_two_add_inv_two]
  have hR_prog : (Encryption.game varWidthScheme.keyGen varWidthScheme.encrypt
      (zeroAdversary varWidthScheme varWidthMismatchAdversary) false n) =
      (do
        let b₁ ← ProbComp.uniform Bool
        let b₂ ← ProbComp.uniform Bool
        pure (b₁ == b₂)) := by
    simp only [Encryption.game, Encryption.gameOn, varWidthScheme, zeroAdversary,
      varWidthMismatchAdversary, bind_assoc, pure_bind]
    congr 1; funext b₁
    congr 1; funext b₂
    cases b₁ <;> cases b₂ <;> simp [Scheme.encryptBits, List.mapM_nil, List.mapM_cons,
      publicKeyDecoder_decode_enc]
  have hR : ProbComp.eval (Encryption.game varWidthScheme.keyGen varWidthScheme.encrypt
      (zeroAdversary varWidthScheme varWidthMismatchAdversary) false n) =
      PMF.uniformOfFintype Bool := by
    rw [hR_prog]
    ext x
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform, PMF.bind_apply,
      PMF.pure_apply, PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat, tsum_bool]
    cases x <;> simp [← mul_add, ENNReal.inv_two_add_inv_two]
  rw [← NNReal.coe_inj, Game.coe_advantage, hL, hR]
  simp only [Game.succProbability, PMF.pure_apply, ↓reduceIte, PMF.uniformOfFintype_apply,
    Fintype.card_bool, Nat.cast_ofNat]
  ennreal_to_nnreal
  norm_num

/-! ### Circular key-recovery break (`keyRecoveryAdversary`, `circularRecoverScheme`) -/

/-- Adversary that extracts the secret key from the fixed-key public key using `recover` in `choose`
and decrypts the challenge ciphertext using `dec` in `guess`. -/
@[expose] def keyRecoveryAdversary (recover : ℕ → List Bool → List Bool)
    (dec : ℕ → List Bool → List Bool → Bool) : Encryption.Adversary where
  choose n pkWord := pure ⟨⟨false, true⟩, recover n pkWord⟩
  guess n skWord ct := pure (dec n skWord ct)

/-- Uniform strict PPT for `keyRecoveryAdversary` when `recover` and `dec` are computable in
polynomial time. -/
theorem isPPT_keyRecoveryAdversary {recover : ℕ → List Bool → List Bool}
    {dec : ℕ → List Bool → List Bool → Bool}
    (hrec : ComputableInPolyTime (fun p : ℕ × List Bool => recover p.1 p.2)
      (encProd encUnary encBits) encBits)
    (hdec : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => dec p.1 p.2.1 p.2.2)
      Encryption.encGuessInput encBool) :
    (keyRecoveryAdversary recover dec).IsPPT := by
  dsimp only [Encryption.Adversary.IsPPT, Encryption.AdversaryOf.IsPPT, keyRecoveryAdversary]
  refine ⟨?_, ?_⟩ <;> ppt

/-- Any scheme `E` whose fixed-key public key leaks a secret key enabling decryption `dec` breaks
fixed-key IND-CPA with exact advantage `1`. -/
theorem advantage_keyGen_eq_one_of_recover (E : Scheme) (n : ℕ)
    (recover : ℕ → List Bool → List Bool) (dec : ℕ → List Bool → List Bool → Bool)
    (hrec : ∀ keys ∈ (ProbComp.eval (E.keyGen n)).support,
      ∀ enc ∈ (ProbComp.eval (E.encryptBits n keys.1 keys.2)).support,
        recover n (encPublicKey (keys.1, enc)) = keys.2)
    (hdec : ∀ keys ∈ (ProbComp.eval (E.keyGen n)).support,
      ∀ bit : Bool, ∀ ct ∈ (ProbComp.eval (E.encrypt n keys.1 bit)).support,
        dec n keys.2 ct = bit) :
    Encryption.advantage
      (Encryption.game (keyGen E) (encrypt E) (keyRecoveryAdversary recover dec)) n = 1 := by
  have hrun (bit : Bool) : ProbComp.eval
      (Encryption.game (keyGen E) (encrypt E) (keyRecoveryAdversary recover dec) bit n) =
      PMF.pure bit := by
    refine PMF.ext fun b => ?_
    have hsupp : ∀ x ∈ (ProbComp.eval (Encryption.game (keyGen E) (encrypt E)
        (keyRecoveryAdversary recover dec) bit n)).support, x = bit := by
      intro b' hb'
      simp only [Encryption.game, Encryption.gameOn, keyGen, encrypt, keyRecoveryAdversary,
        ↓reduceIte] at hb'
      supp_cases hb' with ⟨⟨pk, sk⟩, ⟨keys, hkeys, enc, henc, hpair⟩, ct, hct, rfl⟩
      simp only [Prod.mk.injEq] at hpair
      obtain ⟨rfl, rfl⟩ := hpair
      have hrec' := hrec keys hkeys enc (by simpa [Scheme.encryptBits] using henc)
      have hct' : ct ∈ (E.encrypt n keys.1 bit).eval.support := by
        cases bit <;> simpa [publicKeyDecoder_decode_enc] using hct
      have hdec' := hdec keys hkeys bit ct hct'
      simp [hrec', hdec']
    rw [PMF.pure_apply]
    by_cases hb : b = bit
    · subst hb
      have hnot : (ProbComp.eval (Encryption.game (keyGen E) (encrypt E)
          (keyRecoveryAdversary recover dec) b n)) (!b) = 0 := by
        by_contra hne
        exact (Bool.not_ne_self b) (hsupp (!b) (by simpa [PMF.mem_support_iff] using hne))
      have hsum := PMF.tsum_coe (ProbComp.eval (Encryption.game (keyGen E) (encrypt E)
        (keyRecoveryAdversary recover dec) b n))
      rw [tsum_bool] at hsum
      cases b <;> simp_all
    · simp only [hb, ↓reduceIte]
      by_contra hne
      exact hb (hsupp b (by simpa [PMF.mem_support_iff] using hne))
  simp [Encryption.advantage, Game.advantage, Game.succProbability, hrun false, hrun true]

/-- Concrete correct homomorphic scheme witness where circular self-encryption enables
polynomial-time secret-key recovery and decryption (`advantage_keyGen_eq_one_of_recover`). -/
@[expose] noncomputable def circularRecoverScheme : Scheme where
  keyGen _ := do
    let s ← ProbComp.uniform Bool
    pure ([s], [s])
  encrypt _ pk bit := pure [xor bit (pk.headD false)]
  decrypt _ sk ct := xor (ct.headD false) (sk.headD false)
  evaluate _ _ _ _ := pure [false]
  permitted _ _ := True

/-- Concrete witness instantiating `advantage_keyGen_eq_one_of_recover` on
`circularRecoverScheme`. -/
theorem advantage_circularRecoverScheme_eq_one (n : ℕ) :
    Encryption.advantage (Encryption.game (keyGen circularRecoverScheme)
      (encrypt circularRecoverScheme)
      (keyRecoveryAdversary
        (fun _ pkWord =>
          let decoded := publicKeyDecoder.decode pkWord
          [xor ((decoded.2.headD []).headD false) (decoded.1.headD false)])
        (fun _ sk ct => xor (ct.headD false) (sk.headD false)))) n = 1 := by
  refine advantage_keyGen_eq_one_of_recover circularRecoverScheme n _ _ ?_ ?_
  · intro keys hkeys enc henc
    simp only [circularRecoverScheme] at hkeys
    supp_cases hkeys with ⟨s, _, rfl⟩
    have henc' : (Scheme.encryptBits circularRecoverScheme n [s] [s]).eval =
        PMF.pure [[false]] := by
      simp [Scheme.encryptBits, circularRecoverScheme, List.mapM_cons, List.mapM_nil,
        ProbComp.eval_pure]
    rw [henc', PMF.mem_support_pure_iff] at henc
    subst henc
    cases s <;> simp [publicKeyDecoder_decode_enc]
  · intro keys hkeys bit ct hct
    simp only [circularRecoverScheme] at hkeys hct
    supp_cases hkeys with ⟨s, _, rfl⟩
    supp_cases hct
    cases bit <;> cases s <;> rfl

/-- Uniform strict-PPT failure of `Encryption.INDCPA` on `circularRecoverScheme` via
`isPPT_keyRecoveryAdversary` and `advantage_circularRecoverScheme_eq_one`. -/
theorem not_indCPA_circularRecoverScheme :
    ¬ Encryption.INDCPA (keyGen circularRecoverScheme) (encrypt circularRecoverScheme) := by
  let recFn : ℕ → List Bool → List Bool := fun _ pkWord =>
    let decoded := publicKeyDecoder.decode pkWord
    [xor ((decoded.2.headD []).headD false) (decoded.1.headD false)]
  let decFn : ℕ → List Bool → List Bool → Bool := fun _ sk ct =>
    xor (ct.headD false) (sk.headD false)
  have hrec : ComputableInPolyTime (fun p : ℕ × List Bool => recFn p.1 p.2)
      (encProd encUnary encBits) encBits := by
    dsimp only [recFn]; ppt
  have hdec : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => decFn p.1 p.2.1 p.2.2)
      Encryption.encGuessInput encBool := by
    dsimp only [decFn]; ppt
  intro hsec
  have hneg := hsec (keyRecoveryAdversary recFn decFn) (isPPT_keyRecoveryAdversary hrec hdec)
  have h1 : ∀ n, (1 : ℝ≥0) ≤ Encryption.advantage
      (Encryption.game (keyGen circularRecoverScheme) (encrypt circularRecoverScheme)
        (keyRecoveryAdversary recFn decFn)) n :=
    fun n => le_of_eq (advantage_circularRecoverScheme_eq_one n).symm
  obtain ⟨m, hm⟩ := (negligible_iff _).mp (negligible_of_le hneg h1) 0 (1 : ℝ≥0) one_pos
  have h := hm m le_rfl
  norm_num at h

/-- `circularRecoverScheme` also fails `Encryption.CircularSecure` with exact distinguishing
advantage `1 / 2` (detected by checking whether the encrypted secret bit equals `[false]`). -/
theorem not_circularSecure_circularRecoverScheme :
    ¬ Encryption.CircularSecure circularRecoverScheme.keyGen circularRecoverScheme.encrypt := by
  let dist : Distinguisher := fun _ word => pure ((publicKeyDecoder.decode word).2 == [[false]])
  have hdist : IsPPTOn (encProd encUnary encBits) encBool fun x => dist x.1 x.2 := by
    dsimp only [dist]; ppt
  intro hcirc
  have hneg := hcirc dist hdist
  have hdist_eval (bit : Bool) (n : ℕ) : distinguishingGame
      (PMF.map (⇑Encryption.encCircularPublicKey) (Encryption.circularPublicKey
        circularRecoverScheme.keyGen circularRecoverScheme.encrypt bit n).eval) (dist n) =
      if bit then PMF.pure true else PMF.uniformOfFintype Bool := by
    have hprog : (Encryption.circularPublicKey circularRecoverScheme.keyGen
        circularRecoverScheme.encrypt bit n >>= fun x =>
          dist n (Encryption.encCircularPublicKey x)) =
        (do
          let s ← ProbComp.uniform Bool
          pure (if bit then true else !s)) := by
      simp only [Encryption.circularPublicKey, circularRecoverScheme, dist, bind_assoc, pure_bind]
      congr 1; funext s
      cases bit <;> cases s <;> simp [List.mapM_cons, List.mapM_nil, encPublicKey,
        publicKeyDecoder_decode_enc]
    have heq : distinguishingGame
        (PMF.map (⇑Encryption.encCircularPublicKey) (Encryption.circularPublicKey
          circularRecoverScheme.keyGen circularRecoverScheme.encrypt bit n).eval) (dist n) =
        ProbComp.eval (Encryption.circularPublicKey circularRecoverScheme.keyGen
          circularRecoverScheme.encrypt bit n >>= fun x =>
            dist n (Encryption.encCircularPublicKey x)) := by
      simp [distinguishingGame, Game.withSetup, ProbComp.eval_bind, PMF.bind_map,
        Function.comp_def]
    rw [heq, hprog]
    ext x
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform, PMF.bind_apply,
      PMF.pure_apply, PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat, tsum_bool]
    cases bit <;> cases x <;> simp [ENNReal.inv_two_add_inv_two]
  have hhalf : ∀ n, (1 / 2 : ℝ≥0) ≤ Game.advantage
      (distinguishingGame (PMF.map (⇑Encryption.encCircularPublicKey)
        (Encryption.circularPublicKey circularRecoverScheme.keyGen
          circularRecoverScheme.encrypt true n).eval) (dist n))
      (distinguishingGame (PMF.map (⇑Encryption.encCircularPublicKey)
        (Encryption.circularPublicKey circularRecoverScheme.keyGen
          circularRecoverScheme.encrypt false n).eval) (dist n)) := by
    intro n
    rw [← NNReal.coe_le_coe, Game.coe_advantage, hdist_eval true n, hdist_eval false n]
    simp [Game.succProbability, ENNReal.toNNReal_ofNat]
    norm_num
  obtain ⟨m, hm⟩ := (negligible_iff _).mp (negligible_of_le hneg hhalf) 0 (1 / 2 : ℝ≥0)
    (by norm_num)
  have h := hm m le_rfl
  norm_num at h

end Refutations

end Cslib.Crypto.Homomorphic.FixedKey

end
