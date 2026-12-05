/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Homomorphic.FixedKey.Security
public import CslibFrontier.Crypto.Computational.Homomorphic.KeyChain.Security
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PPT

/-!
# Concrete IND-CPA bounds, key-chain hybrid steps, and plaintext-probe attacks for FHE

`CslibFrontier.Crypto.Computational.Homomorphic.FixedKey.Security` and
`CslibFrontier.Crypto.Computational.Homomorphic.KeyChain.Security` prove asymptotic `INDCPA` and
`Negligible` security for Gentry-style self-encrypted fixed-key bootstrapping and acyclic encrypted
key chains. This module provides the corresponding concrete `Game.IndistinguishableWithin` bounds
and explicit certified PPT attacks:

* **Fixed-key concrete security:** `FixedKey.circularDistinguisher` realizes the serialized
  circular-security distinguisher (`FixedKey.isPPT_circularDistinguisher`), giving the
  unconditional pointwise bound `FixedKey.advantage_fixedKey_le`, the conditional
  `Game.IndistinguishableWithin` reduction step
  `FixedKey.indCPA_scheme_indistinguishableWithin_of_reduction_le`, and the concrete-to-asymptotic
  lift `FixedKey.indCPA_scheme_of_circularWithinTime`.
* **Key-chain concrete security:** `Scheme.keyChain_publicAdvantage_eq_linkAdversary` connects
  the generated public key chain and its all-zero-link hybrid with exact dyadic hybrid loss
  `(dyadicSize (depth n) : ℝ≥0) * dyadicSize (capacity n)`, yielding the conditional
  `Game.IndistinguishableWithin` step helper
  `Scheme.keyChain_indistinguishableWithin_of_reduction_le`. Under #5285 and #11120, conditional
  `…_of_reduction_le` and take explicit reduction admissibility hypotheses.
* **Plaintext-probe and link-leakage attacks:** `plaintextProbeAdversary` and `keyChainLinkBitTest`
  are certified PPT adversaries achieving exact advantage `1` and refuting
  `Game.IndistinguishableWithin` below `1` over arbitrary resource classes `Within` whenever base
  ciphertexts separate `false` from `true`.

## Main definitions

* `Cslib.Crypto.Homomorphic.FixedKey.circularDistinguisher`: serialized circular distinguisher for
  `FixedKey.publicKeyGame`.
* `Cslib.Crypto.Homomorphic.plaintextProbeAdversary`: certified PPT two-stage IND-CPA attack from
  a ciphertext bit separator.
* `Cslib.Crypto.Homomorphic.keyChainLinkBitTest`: certified PPT first-link distinguisher for
  `KeyChain` public artifacts.

## Main results

* `Cslib.Crypto.Homomorphic.FixedKey.isPPTOn_circularPublicKey`,
  `Cslib.Crypto.Homomorphic.FixedKey.advantage_fixedKey_le`,
  `Cslib.Crypto.Homomorphic.FixedKey.indCPA_scheme_indistinguishableWithin_of_reduction_le`,
  `Cslib.Crypto.Homomorphic.FixedKey.indCPA_scheme_of_circularWithinTime`: concrete fixed-key FHE
  IND-CPA bounds and asymptotic bridge.
* `Cslib.Crypto.Homomorphic.Scheme.keyChain_publicAdvantage_eq_linkAdversary`,
  `Cslib.Crypto.Homomorphic.Scheme.keyChain_indistinguishableWithin_of_reduction_le`: concrete
  key-chain hybrid bounds with explicit depth- and width-indexed dyadic loss.
* `Cslib.Crypto.Homomorphic.advantage_encryptionGame_plaintextProbe_eq_one`,
  `Cslib.Crypto.Homomorphic.not_indCPA_indistinguishableWithin_of_probe`,
  `Cslib.Crypto.Homomorphic.advantage_keyChain_linkBitTest_eq_one`,
  `Cslib.Crypto.Homomorphic.not_keyChain_indistinguishableWithin_of_probe`: exact advantage-`1`
  attacks and arbitrary-`Within` refutations.
-/

public section

open Cslib Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

namespace Cslib.Crypto.Homomorphic.FixedKey

/-- Explicit circular distinguisher invoked by `FixedKey.indCPA_scheme`: decodes the serialized
`(pk, encryptedKey)` artifact and runs `publicKeyGame E adversary bit n`. -/
@[expose] def circularDistinguisher (E : Scheme) (adversary : Encryption.Adversary)
    (bit : Bool) : Distinguisher :=
  fun n word => publicKeyGame E adversary bit n (publicKeyDecoder.decode word)

/-- `circularDistinguisher` plays `publicKeyGame` directly against
`Encryption.circularPublicKey`. -/
theorem eval_circularDistinguisher (E : Scheme) (adversary : Encryption.Adversary)
    (real bit : Bool) (n : ℕ) :
    distinguishingGame
        ((ProbComp.eval (Encryption.circularPublicKey E.keyGen E.encrypt real n)).map
          Encryption.encCircularPublicKey)
        (circularDistinguisher E adversary bit n) =
      ProbComp.eval (Encryption.circularPublicKey E.keyGen E.encrypt real n >>=
        publicKeyGame E adversary bit n) := by
  simp only [pmf_norm, circularDistinguisher, distinguishingGame_eq_bind,
    publicKeyDecoder.decode_enc]

/-- `circularDistinguisher` is uniformly strict PPT when `E.encrypt` and `adversary` are. -/
@[program_certificate]
theorem isPPT_circularDistinguisher {E : Scheme}
    (hencrypt : IsPPTOn (encKeyedInput encBool) encBits (fun (n, pk, bit) => E.encrypt n pk bit))
    {adversary : Encryption.Adversary} (hadversary : adversary.IsPPT) (bit : Bool) :
    IsPPT encBool (circularDistinguisher E adversary bit) :=
  (isPPTOn_publicKeyGame hencrypt hadversary bit).preprocess
    ((ComputableInPolyTime.fst encUnary encBits).prod
      (publicKeyDecoder.computableInPolyTime.comp
        (ComputableInPolyTime.snd encUnary encBits)))

/-- `Encryption.circularPublicKey` is uniformly strict PPT whenever `E.keyGen` and `E.encrypt`
are uniform strict PPT. -/
theorem isPPTOn_circularPublicKey {E : Scheme}
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) E.keyGen)
    (hencrypt : IsPPTOn (encKeyedInput encBool) encBits (fun (n, pk, bit) => E.encrypt n pk bit))
    (real : Bool) :
    IsPPTOn encUnary Encryption.encCircularPublicKey
      (Encryption.circularPublicKey E.keyGen E.encrypt real) := by
  unfold Encryption.circularPublicKey
  apply hkeyGen.bind_with
  have hbits : ComputableInPolyTime
      (fun p : ℕ × (List Bool × List Bool) =>
        if real then p.2.2 else List.replicate p.2.2.length false)
      (encProd encUnary (encProd encBits encBits)) encBits := by
    cases real <;> fun_prop
  apply (Scheme.isPPTOn_encryptBits hencrypt (by fun_prop) (by fun_prop) hbits).bind_with
  dsimp only [Encryption.encCircularPublicKey]
  ppt

/-- Unconditional concrete IND-CPA advantage bound for `FixedKey.scheme D`: its advantage is at
most the sum of the two `circularDistinguisher` advantages and the base `zeroAdversary` advantage.
-/
theorem advantage_fixedKey_le {E : Scheme} {secretWidth ciphertextWidth : ℕ → ℕ}
    (D : DecryptionCircuits E secretWidth ciphertextWidth)
    (adversary : Encryption.Adversary) (n width : ℕ)
    (hwidth : ∀ keys ∈ (ProbComp.eval (E.keyGen n)).support, keys.2.length = width) :
    Encryption.advantage (Encryption.game (scheme D).keyGen (scheme D).encrypt adversary) n ≤
      Game.advantage
          (distinguishingGame
            ((ProbComp.eval (Encryption.circularPublicKey E.keyGen E.encrypt true n)).map
              Encryption.encCircularPublicKey)
            (circularDistinguisher E adversary false n))
          (distinguishingGame
            ((ProbComp.eval (Encryption.circularPublicKey E.keyGen E.encrypt false n)).map
              Encryption.encCircularPublicKey)
            (circularDistinguisher E adversary false n)) +
        Encryption.advantage (Encryption.game E.keyGen E.encrypt (zeroAdversary E adversary)) n +
        Game.advantage
          (distinguishingGame
            ((ProbComp.eval (Encryption.circularPublicKey E.keyGen E.encrypt true n)).map
              Encryption.encCircularPublicKey)
            (circularDistinguisher E adversary true n))
          (distinguishingGame
            ((ProbComp.eval (Encryption.circularPublicKey E.keyGen E.encrypt false n)).map
              Encryption.encCircularPublicKey)
            (circularDistinguisher E adversary true n)) := by
  let gF := ProbComp.eval (Encryption.game (scheme D).keyGen (scheme D).encrypt adversary false n)
  let gT := ProbComp.eval (Encryption.game (scheme D).keyGen (scheme D).encrypt adversary true n)
  let zF := ProbComp.eval
    (Encryption.circularPublicKey E.keyGen E.encrypt false n >>= publicKeyGame E adversary false n)
  let zT := ProbComp.eval
    (Encryption.circularPublicKey E.keyGen E.encrypt false n >>= publicKeyGame E adversary true n)
  have hL : Game.advantage gF zF =
      Game.advantage
        (distinguishingGame
          ((ProbComp.eval (Encryption.circularPublicKey E.keyGen E.encrypt true n)).map
            Encryption.encCircularPublicKey)
          (circularDistinguisher E adversary false n))
        (distinguishingGame
          ((ProbComp.eval (Encryption.circularPublicKey E.keyGen E.encrypt false n)).map
            Encryption.encCircularPublicKey)
          (circularDistinguisher E adversary false n)) := by
    simp only [gF, scheme, eval_game_keyGen, eval_circularDistinguisher, zF]
  have hM : Game.advantage zF zT =
      Encryption.advantage (Encryption.game E.keyGen E.encrypt (zeroAdversary E adversary)) n := by
    simp only [zF, zT, ← eval_zeroAdversary E adversary _ n width hwidth, Encryption.advantage]
  have hR : Game.advantage zT gT =
      Game.advantage
        (distinguishingGame
          ((ProbComp.eval (Encryption.circularPublicKey E.keyGen E.encrypt true n)).map
            Encryption.encCircularPublicKey)
          (circularDistinguisher E adversary true n))
        (distinguishingGame
          ((ProbComp.eval (Encryption.circularPublicKey E.keyGen E.encrypt false n)).map
            Encryption.encCircularPublicKey)
          (circularDistinguisher E adversary true n)) := by
    simp only [gT, scheme, eval_game_keyGen, eval_circularDistinguisher, zT, Game.advantage_comm]
  calc
    Encryption.advantage (Encryption.game (scheme D).keyGen (scheme D).encrypt adversary) n
      = Game.advantage gF gT := rfl
    _ ≤ Game.advantage gF zT + Game.advantage zT gT := Game.advantage_triangle gF zT gT
    _ ≤ (Game.advantage gF zF + Game.advantage zF zT) + Game.advantage zT gT :=
        add_le_add (Game.advantage_triangle gF zF zT) le_rfl
    _ = _ := by rw [hL, hM, hR]

/-- Step helper: reduces concrete `Game.IndistinguishableWithin` IND-CPA security of
`FixedKey.scheme D` to concrete base IND-CPA and circular security with bound
`2 * ε_circ + ε_base`, assuming explicit reduction admissibility hypotheses `hwithin_base` and
`hwithin_circ`. -/
theorem indCPA_scheme_indistinguishableWithin_of_reduction_le
    {TargetResource BaseResource CircResource : Type*}
    {TargetWithin : ℕ → TargetResource → Encryption.Adversary → Prop}
    {BaseWithin : ℕ → BaseResource → Encryption.Adversary → Prop}
    {CircWithin : ℕ → CircResource → Distinguisher → Prop}
    {E : Scheme} {secretWidth ciphertextWidth : ℕ → ℕ}
    (D : DecryptionCircuits E secretWidth ciphertextWidth)
    (mapBase : ℕ → TargetResource → BaseResource)
    (mapCirc : ℕ → TargetResource → CircResource)
    (ε_base : ℕ → BaseResource → ℝ≥0) (ε_circ : ℕ → CircResource → ℝ≥0)
    {width : ℕ → ℕ}
    (hwidth : ∀ n keys, keys ∈ (ProbComp.eval (E.keyGen n)).support → keys.2.length = width n)
    (hbase : Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (Encryption.game E.keyGen E.encrypt A false n))
      (fun A n => ProbComp.eval (Encryption.game E.keyGen E.encrypt A true n))
      BaseWithin ε_base)
    (hcirc : Game.IndistinguishableWithin
      (fun dist n => distinguishingGame
        ((ProbComp.eval (Encryption.circularPublicKey E.keyGen E.encrypt true n)).map
          Encryption.encCircularPublicKey) (dist n))
      (fun dist n => distinguishingGame
        ((ProbComp.eval (Encryption.circularPublicKey E.keyGen E.encrypt false n)).map
          Encryption.encCircularPublicKey) (dist n))
      CircWithin ε_circ)
    (hwithin_base : ∀ n r A, TargetWithin n r A →
      BaseWithin n (mapBase n r) (zeroAdversary E A))
    (hwithin_circ : ∀ n r A, TargetWithin n r A →
      CircWithin n (mapCirc n r) (circularDistinguisher E A false) ∧
      CircWithin n (mapCirc n r) (circularDistinguisher E A true)) :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (Encryption.game (scheme D).keyGen (scheme D).encrypt A false n))
      (fun A n => ProbComp.eval (Encryption.game (scheme D).keyGen (scheme D).encrypt A true n))
      TargetWithin (fun n r => 2 * ε_circ n (mapCirc n r) + ε_base n (mapBase n r)) := by
  intro n r A hA
  have h1 := hcirc n (mapCirc n r) (circularDistinguisher E A false) (hwithin_circ n r A hA).1
  have h2 := hbase n (mapBase n r) (zeroAdversary E A) (hwithin_base n r A hA)
  have h3 := hcirc n (mapCirc n r) (circularDistinguisher E A true) (hwithin_circ n r A hA).2
  calc
    Game.advantage
        (ProbComp.eval (Encryption.game (scheme D).keyGen (scheme D).encrypt A false n))
        (ProbComp.eval (Encryption.game (scheme D).keyGen (scheme D).encrypt A true n))
      ≤ _ := advantage_fixedKey_le D A n (width n) (hwidth n)
    _ ≤ ε_circ n (mapCirc n r) + ε_base n (mapBase n r) + ε_circ n (mapCirc n r) :=
        add_le_add (add_le_add h1 h2) h3
    _ = 2 * ε_circ n (mapCirc n r) + ε_base n (mapBase n r) := by ring

/-- Concrete-to-asymptotic lift for fixed-key FHE: base `Encryption.INDCPA` together with a
concrete `Game.WithinTimeUpTo encBool auxLen` circular-security bound (along any polynomially
bounded length schedule `auxLen` and clock-negligible `ε_circ`) yields `Encryption.INDCPA` for
`FixedKey.scheme D`. -/
theorem indCPA_scheme_of_circularWithinTime
    {E : Scheme} {secretWidth ciphertextWidth : ℕ → ℕ}
    (D : DecryptionCircuits E secretWidth ciphertextWidth)
    (hsecure : Encryption.INDCPA E.keyGen E.encrypt)
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) E.keyGen)
    (hencrypt : IsPPTOn (encKeyedInput encBool) encBits (fun (n, pk, bit) => E.encrypt n pk bit))
    {width : ℕ → ℕ}
    (hwidth : ∀ n keys, keys ∈ (ProbComp.eval (E.keyGen n)).support → keys.2.length = width n)
    (auxLen : ℕ → ℕ) (haux : PolynomiallyBounded auxLen) (ε_circ : ℕ → ℕ → ℝ≥0)
    (hcirc : Game.IndistinguishableWithin
      (fun dist n => distinguishingGame
        ((ProbComp.eval (Encryption.circularPublicKey E.keyGen E.encrypt true n)).map
          Encryption.encCircularPublicKey) (dist n))
      (fun dist n => distinguishingGame
        ((ProbComp.eval (Encryption.circularPublicKey E.keyGen E.encrypt false n)).map
          Encryption.encCircularPublicKey) (dist n))
      (Game.WithinTimeUpTo encBool auxLen) ε_circ)
    (hneg : ∀ T : ℕ → ℕ, PolynomiallyBounded T → Negligible (fun n => ε_circ n (T n))) :
    Encryption.INDCPA (scheme D).keyGen (scheme D).encrypt :=
  indCPA_scheme D hsecure (Game.Indistinguishable.of_timeBounded_upTo auxLen haux ε_circ hcirc hneg)
    hkeyGen hencrypt hwidth

end Cslib.Crypto.Homomorphic.FixedKey

namespace Cslib.Crypto.Homomorphic.Scheme

/-- Exact concrete hybrid advantage between the generated key-chain public marginal and its
all-zero-link hybrid, with explicit dyadic range loss
`dyadicSize (depth n) * dyadicSize (capacity n)`. -/
theorem keyChain_publicAdvantage_eq_linkAdversary (E : Scheme) (depth capacity : ℕ → ℕ)
    (test : ℕ → (List (List Bool) × List (List (List Bool))) → ProbComp Bool)
    (n width : ℕ)
    (hwidth : ∀ keys ∈ (ProbComp.eval (E.keyGen n)).support, keys.2.length = width)
    (hcapacity : width ≤ capacity n) :
    Game.advantage
        ((ProbComp.eval (E.generateKeyChain n (depth n))).bind fun chain =>
          ProbComp.eval (test n (chain.1.map Prod.fst, chain.2)))
        (ProbComp.eval (E.publicKeyChainHybrid n (depth n) 0 >>= test n)) =
      (dyadicSize (depth n) : ℝ≥0) * dyadicSize (capacity n) *
        Encryption.advantage (Encryption.game E.keyGen E.encrypt
          (E.linkAdversary depth capacity test)) n := by
  have heq :
      ((ProbComp.eval (E.generateKeyChain n (depth n))).bind fun chain =>
        ProbComp.eval (test n (chain.1.map Prod.fst, chain.2))) =
        ProbComp.eval (E.publicKeyChainHybrid n (depth n) (depth n) >>= test n) := by
    rw [ProbComp.eval_bind, E.eval_publicKeyChainHybrid_depth, PMF.bind_map]
    rfl
  rw [heq]
  exact E.publicKeyChainHybrid_advantage_linkAdversary depth capacity test n width hwidth hcapacity

/-- Step helper: transfers concrete base IND-CPA `Game.IndistinguishableWithin` into concrete
`Game.IndistinguishableWithin` between the generated public key-chain marginal and its zero-link
hybrid with explicit depth- and width-indexed loss `dyadicSize (depth n) * dyadicSize (capacity n)`,
taking explicit reduction admissibility premise `hwithin`. -/
theorem keyChain_indistinguishableWithin_of_reduction_le
    {TestResource AdvResource : Type*}
    {TestWithin : ℕ → TestResource →
      (ℕ → (List (List Bool) × List (List (List Bool))) → ProbComp Bool) → Prop}
    {AdvWithin : ℕ → AdvResource → Encryption.Adversary → Prop}
    (E : Scheme) (depth capacity : ℕ → ℕ)
    (mapRes : ℕ → TestResource → AdvResource) (ε : ℕ → AdvResource → ℝ≥0)
    {width : ℕ → ℕ}
    (hwidth : ∀ n keys, keys ∈ (ProbComp.eval (E.keyGen n)).support → keys.2.length = width n)
    (hcap : ∀ n, width n ≤ capacity n)
    (hbase : Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (Encryption.game E.keyGen E.encrypt A false n))
      (fun A n => ProbComp.eval (Encryption.game E.keyGen E.encrypt A true n))
      AdvWithin ε)
    (hwithin : ∀ n r test, TestWithin n r test →
      AdvWithin n (mapRes n r) (E.linkAdversary depth capacity test)) :
    Game.IndistinguishableWithin
      (fun test n => (ProbComp.eval (E.generateKeyChain n (depth n))).bind fun chain =>
        ProbComp.eval (test n (chain.1.map Prod.fst, chain.2)))
      (fun test n => ProbComp.eval (E.publicKeyChainHybrid n (depth n) 0 >>= test n))
      TestWithin
      (fun n r => (dyadicSize (depth n) : ℝ≥0) * dyadicSize (capacity n) * ε n (mapRes n r)) := by
  simpa only [add_zero] using
    Game.IndistinguishableWithin.of_reduction hbase (E.linkAdversary depth capacity)
      mapRes (fun n _ => (dyadicSize (depth n) : ℝ≥0) * dyadicSize (capacity n))
      (fun _ _ => 0) hwithin fun n _ test _ => by
        rw [add_zero, keyChain_publicAdvantage_eq_linkAdversary E depth capacity test n (width n)
          (hwidth n) (hcap n)]

end Cslib.Crypto.Homomorphic.Scheme

namespace Cslib.Crypto.Homomorphic

/-- Two-stage chosen-message adversary attacking any encryption scheme whose ciphertexts can be
separated by `probe n pk ct`. -/
@[expose] def plaintextProbeAdversary (probe : ℕ → List Bool → List Bool → Bool) :
    Encryption.Adversary where
  choose _ pk := pure ((false, true), pk)
  guess n pk ciphertext := pure (probe n pk ciphertext)

/-- `plaintextProbeAdversary probe` is uniformly strict PPT whenever `probe` is polynomial-time
computable on `Encryption.encGuessInput`. -/
theorem isPPT_plaintextProbeAdversary (probe : ℕ → List Bool → List Bool → Bool)
    (hprobe : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => probe p.1 p.2.1 p.2.2)
      Encryption.encGuessInput encBool) :
    (plaintextProbeAdversary probe).IsPPT := by
  refine ⟨?_, ?_⟩
  · unfold Probability.IsPPT plaintextProbeAdversary
    ppt
  · unfold plaintextProbeAdversary
    exact hprobe.isPPTOn

/-- **Exact advantage-`1` plaintext-probe break.** Whenever `probe n pk` recovers the encrypted
bit on every supported key pair and ciphertext, `plaintextProbeAdversary probe` breaks IND-CPA
with advantage `1`. -/
theorem advantage_encryptionGame_plaintextProbe_eq_one
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Bool → ProbComp (List Bool))
    (probe : ℕ → List Bool → List Bool → Bool) (n : ℕ)
    (hsep : ∀ keys ∈ (ProbComp.eval (keyGen n)).support,
      ∀ b c, c ∈ (ProbComp.eval (encrypt n keys.1 b)).support → probe n keys.1 c = b) :
    Encryption.advantage (Encryption.game keyGen encrypt (plaintextProbeAdversary probe)) n =
      1 := by
  have heval (b : Bool) :
      ProbComp.eval (Encryption.game keyGen encrypt (plaintextProbeAdversary probe) b n) =
        PMF.pure b := by
    simp only [pmf_norm, Encryption.game, Encryption.gameOn, ↓reduceIte, plaintextProbeAdversary]
    refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure b)
      fun keys hkeys => ?_).trans (PMF.bind_const _ _)
    refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure b)
      fun c hc => ?_).trans (PMF.bind_const _ _)
    cases b <;> simp [hsep keys hkeys _ c hc]
  rw [Encryption.advantage, heval false, heval true]
  simp [Game.advantage, Game.succProbability]

/-- Any adversary class `Within` admitting `plaintextProbeAdversary probe` fails
`Game.IndistinguishableWithin` strictly below `1` whenever ciphertexts separate `false` from
`true`. -/
theorem not_indCPA_indistinguishableWithin_of_probe {Resource : Type*}
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Bool → ProbComp (List Bool))
    (probe : ℕ → List Bool → List Bool → Bool)
    (Within : ℕ → Resource → Encryption.Adversary → Prop)
    (ε : ℕ → Resource → ℝ≥0) (n : ℕ) (r : Resource)
    (hsep : ∀ keys ∈ (ProbComp.eval (keyGen n)).support,
      ∀ b c, c ∈ (ProbComp.eval (encrypt n keys.1 b)).support → probe n keys.1 c = b)
    (hA : Within n r (plaintextProbeAdversary probe)) (hε : ε n r < 1) :
    ¬ Game.IndistinguishableWithin
      (fun A m => ProbComp.eval (Encryption.game keyGen encrypt A false m))
      (fun A m => ProbComp.eval (Encryption.game keyGen encrypt A true m)) Within ε := by
  intro h
  have hle := h n r (plaintextProbeAdversary probe) hA
  change Encryption.advantage
    (Encryption.game keyGen encrypt (plaintextProbeAdversary probe)) n ≤ ε n r at hle
  rw [advantage_encryptionGame_plaintextProbe_eq_one keyGen encrypt probe n hsep] at hle
  exact not_le_of_gt hε hle

/-- First-link distinguisher on key-chain public artifacts `(pks, links)`: inspects the first
ciphertext of link `0` under the next key `pks.getD 1 []`. -/
@[expose] def keyChainLinkBitTest (probe : ℕ → List Bool → List Bool → Bool)
    (n : ℕ) (artifact : List (List Bool) × List (List (List Bool))) : ProbComp Bool :=
  pure (probe n (artifact.1.getD 1 []) ((artifact.2.headD []).headD []))

/-- `keyChainLinkBitTest probe` is uniformly strict PPT whenever `probe` is polynomial-time
computable on `Encryption.encGuessInput`. -/
@[program_certificate]
theorem isPPTOn_keyChainLinkBitTest (probe : ℕ → List Bool → List Bool → Bool)
    (hprobe : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => probe p.1 p.2.1 p.2.2)
      Encryption.encGuessInput encBool) :
    IsPPTOn (encProd encUnary (encProd (encList encBits) encKeyChainLinks)) encBool
      (fun p => keyChainLinkBitTest probe p.1 p.2) := by
  have hp := ComputableInPolyTime.id'
    (encIn := encProd encUnary (encProd (encList encBits) encKeyChainLinks))
  have hpk : ComputableInPolyTime
      (fun p : ℕ × List (List Bool) × List (List (List Bool)) => p.2.1.getD 1 [])
      (encProd encUnary (encProd (encList encBits) encKeyChainLinks)) encBits :=
    ComputableInPolyTime.listGetDWithInput hp.snd'.fst' (ComputableInPolyTime.const 1) []
  have hct : ComputableInPolyTime
      (fun p : ℕ × List (List Bool) × List (List (List Bool)) => (p.2.2.headD []).headD [])
      (encProd encUnary (encProd (encList encBits) encKeyChainLinks)) encBits :=
    (ComputableInPolyTime.headD (encA := encBits) []).comp
      ((ComputableInPolyTime.headD (encA := encList encBits) []).comp hp.snd'.snd')
  exact (hprobe.comp (hp.fst'.prod (hpk.prod hct))).isPPTOn

private theorem eval_keyChainLinkBitTest_aux (E : Scheme)
    (probe : ℕ → List Bool → List Bool → Bool) (n d : ℕ) (b₀ : Bool)
    (hd_links : ∀ keys : List (List Bool × List Bool), keys.length = d + 1 →
      (∀ k ∈ keys, k ∈ (ProbComp.eval (E.keyGen n)).support) →
      (ProbComp.eval (if b₀ then E.encryptKeyLinks n keys else E.encryptZeroKeyLinks n keys)).bind
        (fun links => PMF.pure (probe n ((keys.map Prod.fst).getD 1 [])
          ((links.headD []).headD []))) = PMF.pure b₀) :
    ((ProbComp.eval (E.generateKeys n d)).bind fun keys =>
      (ProbComp.eval (if b₀ then E.encryptKeyLinks n keys else E.encryptZeroKeyLinks n keys)).bind
        fun links => ProbComp.eval (keyChainLinkBitTest probe n
          (keys.map Prod.fst, links))) = PMF.pure b₀ := by
  refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure b₀)
    fun keys hkeys => ?_).trans (PMF.bind_const _ _)
  obtain ⟨hlen, hsupp⟩ := (E.mem_support_generateKeys_iff n d keys).mp hkeys
  simp only [keyChainLinkBitTest, ProbComp.eval_pure]
  exact hd_links keys hlen hsupp

private theorem head_link_probe_eq (E : Scheme) (probe : ℕ → List Bool → List Bool → Bool)
    (n : ℕ) (k₀ k₁ : List Bool × List Bool)
    (hk₁ : k₁ ∈ (ProbComp.eval (E.keyGen n)).support)
    (hsk : k₀.2.headD false = true)
    (hsep : ∀ keys ∈ (ProbComp.eval (E.keyGen n)).support,
      ∀ b c, c ∈ (ProbComp.eval (E.encrypt n keys.1 b)).support → probe n keys.1 c = b)
    (real : Bool) :
    (ProbComp.eval
        (E.encryptBits n k₁.1 (if real then k₀.2 else List.replicate k₀.2.length false))).bind
      (fun link => PMF.pure (probe n k₁.1 (link.headD []))) = PMF.pure real := by
  have hne : k₀.2 ≠ [] := by
    intro hempty
    rw [hempty, List.headD_nil] at hsk
    exact Bool.false_ne_true hsk
  rcases List.exists_cons_of_ne_nil hne with ⟨hd, tl, hcons⟩
  rw [hcons, List.headD_cons] at hsk
  subst hsk
  cases real
  · simp only [Bool.false_eq_true, ↓reduceIte, hcons, List.length_cons, List.replicate_succ,
      Scheme.encryptBits, List.mapM_cons, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind]
    refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false)
      fun c hc => ?_).trans (PMF.bind_const _ _)
    refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false)
      fun _ _ => ?_).trans (PMF.bind_const _ _)
    simp [hsep k₁ hk₁ false c hc]
  · simp only [↓reduceIte, hcons, Scheme.encryptBits, List.mapM_cons, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.bind_bind]
    refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true)
      fun c hc => ?_).trans (PMF.bind_const _ _)
    refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true)
      fun _ _ => ?_).trans (PMF.bind_const _ _)
    simp [hsep k₁ hk₁ true c hc]

/-- **Exact advantage-`1` key-chain link attack.** Whenever `1 ≤ depth n`, supported secret keys
start with `true`, and `probe n pk` recovers the encrypted bit, `keyChainLinkBitTest probe`
separates the generated key chain from its all-zero-link hybrid with exact advantage `1`. -/
theorem advantage_keyChain_linkBitTest_eq_one (E : Scheme) (depth : ℕ → ℕ)
    (probe : ℕ → List Bool → List Bool → Bool) (n : ℕ) (hd : 1 ≤ depth n)
    (hsk : ∀ keys ∈ (ProbComp.eval (E.keyGen n)).support, keys.2.headD false = true)
    (hsep : ∀ keys ∈ (ProbComp.eval (E.keyGen n)).support,
      ∀ b c, c ∈ (ProbComp.eval (E.encrypt n keys.1 b)).support → probe n keys.1 c = b) :
    Game.advantage
        ((ProbComp.eval (E.generateKeyChain n (depth n))).bind fun chain =>
          ProbComp.eval (keyChainLinkBitTest probe n (chain.1.map Prod.fst, chain.2)))
        (ProbComp.eval (E.publicKeyChainHybrid n (depth n) 0 >>= keyChainLinkBitTest probe n)) =
      1 := by
  have hd_links (b₀ : Bool) (keys : List (List Bool × List Bool)) (hlen : keys.length = depth n + 1)
      (hsupp : ∀ k ∈ keys, k ∈ (ProbComp.eval (E.keyGen n)).support) :
      (ProbComp.eval (if b₀ then E.encryptKeyLinks n keys else E.encryptZeroKeyLinks n keys)).bind
          (fun links => PMF.pure (probe n ((keys.map Prod.fst).getD 1 [])
            ((links.headD []).headD []))) = PMF.pure b₀ := by
    rcases keys with _ | ⟨k₀, _ | ⟨k₁, rest⟩⟩
    · simp at hlen
    · simp only [List.length_singleton] at hlen; omega
    · have hk₀ := hsupp k₀ (by simp)
      have hk₁ := hsupp k₁ (by simp)
      have hpk1 : ((k₀ :: k₁ :: rest).map Prod.fst).getD 1 [] = k₁.1 := by simp
      rw [hpk1]
      cases b₀
      · simp only [Bool.false_eq_true, ↓reduceIte, Scheme.encryptZeroKeyLinks_cons_cons,
          pmf_norm, List.headD_cons, PMF.bind_const]
        have h := head_link_probe_eq E probe n k₀ k₁ hk₁ (hsk k₀ hk₀) hsep false
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        exact h
      · simp only [↓reduceIte, Scheme.encryptKeyLinks, List.zip_cons_cons, List.tail_cons,
          List.mapM_cons, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
          PMF.pure_bind, List.headD_cons, PMF.bind_const]
        have h := head_link_probe_eq E probe n k₀ k₁ hk₁ (hsk k₀ hk₀) hsep true
        simp only [↓reduceIte] at h
        exact h
  have hreal :
      ((ProbComp.eval (E.generateKeyChain n (depth n))).bind fun chain =>
        ProbComp.eval (keyChainLinkBitTest probe n (chain.1.map Prod.fst, chain.2))) =
        PMF.pure true := by
    simp only [Scheme.generateKeyChain, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind]
    simpa using eval_keyChainLinkBitTest_aux E probe n (depth n) true (hd_links true)
  have hideal :
      ProbComp.eval (E.publicKeyChainHybrid n (depth n) 0 >>= keyChainLinkBitTest probe n) =
        PMF.pure false := by
    simp only [Scheme.publicKeyChainHybrid_zero, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.bind_bind]
    simpa using eval_keyChainLinkBitTest_aux E probe n (depth n) false (hd_links false)
  rw [hreal, hideal]
  simp [Game.advantage, Game.succProbability]

/-- Any test class `Within` admitting `keyChainLinkBitTest probe` fails
`Game.IndistinguishableWithin` strictly below `1` when `1 ≤ depth n`, supported secret keys start
with `true`, and `probe` separates `false` from `true`. -/
theorem not_keyChain_indistinguishableWithin_of_probe {Resource : Type*} (E : Scheme)
    (depth : ℕ → ℕ) (probe : ℕ → List Bool → List Bool → Bool)
    (Within : ℕ → Resource →
      (ℕ → (List (List Bool) × List (List (List Bool))) → ProbComp Bool) → Prop)
    (ε : ℕ → Resource → ℝ≥0) (n : ℕ) (r : Resource) (hd : 1 ≤ depth n)
    (hsk : ∀ keys ∈ (ProbComp.eval (E.keyGen n)).support, keys.2.headD false = true)
    (hsep : ∀ keys ∈ (ProbComp.eval (E.keyGen n)).support,
      ∀ b c, c ∈ (ProbComp.eval (E.encrypt n keys.1 b)).support → probe n keys.1 c = b)
    (hT : Within n r (keyChainLinkBitTest probe)) (hε : ε n r < 1) :
    ¬ Game.IndistinguishableWithin
      (fun test m => (ProbComp.eval (E.generateKeyChain m (depth m))).bind fun chain =>
        ProbComp.eval (test m (chain.1.map Prod.fst, chain.2)))
      (fun test m => ProbComp.eval (E.publicKeyChainHybrid m (depth m) 0 >>= test m))
      Within ε := by
  intro h
  have hle := h n r (keyChainLinkBitTest probe) hT
  rw [advantage_keyChain_linkBitTest_eq_one E depth probe n hd hsk hsep] at hle
  exact not_le_of_gt hε hle

end Cslib.Crypto.Homomorphic
