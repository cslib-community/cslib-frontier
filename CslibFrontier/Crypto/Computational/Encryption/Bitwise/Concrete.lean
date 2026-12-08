/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.Bitwise
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PolyTime

/-!
# Converse reduction and bit-leak separation for bitwise public-key encryption

Zero-loss single-bit converse reduction and certified advantage-`1` bit-leak distinguisher for
`Cslib.Crypto.Encryption.bitwiseEncrypt` from
`CslibFrontier/Crypto/Computational/Encryption/Bitwise.lean`.

## Main definitions

* `Cslib.Crypto.Encryption.singleToWordAdversary`: lifts any single-bit `Adversary` to a `1`-bit
  `WordAdversary`.
* `Cslib.Crypto.Encryption.wordBitProbeAdversary`: deterministic polynomial-time word adversary
  applying a bit-recovery `probe` to the first ciphertext coordinate.

## Main results

* `Cslib.Crypto.Encryption.isPPT_singleToWordAdversary`,
  `Cslib.Crypto.Encryption.eval_gameOn_singleToWordAdversary`: uniform strict-PPT certificate and
  exact experiment-distribution preservation for `singleToWordAdversary` whenever `valid` admits
  all `1`-bit pairs.
* `Cslib.Crypto.Encryption.indcpa_of_indcpaOn_bitwiseEncrypt`: asymptotic converse showing that
  `INDCPAOn valid encBits keyGen (bitwiseEncrypt encrypt)` (in particular `WordINDCPA`) implies
  single-bit `INDCPA keyGen encrypt` whenever `valid` admits all `1`-bit pairs.
* `Cslib.Crypto.Encryption.isPPT_wordBitProbeAdversary`,
  `Cslib.Crypto.Encryption.advantage_bitwiseEncrypt_wordBitProbeAdversary_eq_one`: PPT certificate
  and exact advantage `1` against `bitwiseEncrypt` whenever a polynomial-time `probe` recovers
  single-bit encryptions.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 11.2 (Attack Game 11.1, p. 436).
* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*, 3rd ed.][KatzLindell2020],
  Section 12.2.2 (locator not verified).
-/

public section

namespace Cslib.Crypto.Encryption

open Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Zero-loss converse via single-bit challenge embedding -/

/-- Embed any single-bit adversary `D : Adversary` into `WordAdversary` by lifting its bit pair
`(b₀, b₁)` to `([b₀], [b₁])` and extracting the first framed ciphertext in `guess`. -/
@[expose]
def singleToWordAdversary (D : Adversary) : WordAdversary where
  choose n pk := do
    let choice ← D.choose n pk
    return (([ChoiceOut.msg₀ choice], [ChoiceOut.msg₁ choice]), ChoiceOut.state choice)
  guess n st ct :=
    D.guess n st ((frames ct).headD [])

/-- `singleToWordAdversary D` is uniform strict PPT whenever `D` is. -/
theorem isPPT_singleToWordAdversary {D : Adversary} (hD : D.IsPPT) :
    (singleToWordAdversary D).IsPPT where
  choose := by
    have hpost : ComputableInPolyTime
        (fun c : ChoiceOut Bool =>
          (([ChoiceOut.msg₀ c], [ChoiceOut.msg₁ c]), ChoiceOut.state c))
        (encChoiceOut encBool) (encChoiceOut encBits) := by
      dsimp only [encChoiceOut, ChoiceOut.msg₀, ChoiceOut.msg₁, ChoiceOut.msgs, ChoiceOut.state]
      polytime
    exact (hD.choose.on.bind hpost.isPPTOn).congr fun ⟨_, _⟩ => by
      simp only [singleToWordAdversary, ProbComp.eval_bind, ProbComp.eval_pure]
  guess := by
    have hframes : ComputableInPolyTime (fun x : ℕ × List Bool × List Bool => frames x.2.2)
        encGuessInput (encList encBits) :=
      computableInPolyTime_frames.comp (by dsimp only [encGuessInput]; fun_prop)
    have hhead : ComputableInPolyTime
        (fun x : ℕ × List Bool × List Bool => (frames x.2.2).headD [])
        encGuessInput encBits :=
      ComputableInPolyTime.listHeadDWithInput hframes (ComputableInPolyTime.const [])
    have hprep : ComputableInPolyTime
        (fun x : ℕ × List Bool × List Bool => (x.1, x.2.1, (frames x.2.2).headD []))
        encGuessInput encGuessInput := by
      dsimp only [encGuessInput]
      exact (by fun_prop : ComputableInPolyTime (fun x : ℕ × List Bool × List Bool => x.1)
        (encProd encUnary (encProd encBits encBits)) encUnary).prod
        ((by fun_prop : ComputableInPolyTime (fun x : ℕ × List Bool × List Bool => x.2.1)
          (encProd encUnary (encProd encBits encBits)) encBits).prod hhead)
    exact hD.guess.preprocess hprep

/-- On any scheme where `valid` accepts every `1`-bit pair `([b₀], [b₁])` on `(keyGen n).support`,
playing `gameOn valid keyGen (bitwiseEncrypt encrypt)` with `singleToWordAdversary D` has the exact
same distribution as playing single-bit `game keyGen encrypt` with `D`. -/
theorem eval_gameOn_singleToWordAdversary
    (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Bool → ProbComp (List Bool))
    (D : Adversary) (bit : Bool) (n : ℕ)
    (h1 : ∀ keys ∈ (ProbComp.eval (keyGen n)).support, ∀ b₀ b₁ : Bool,
      valid n keys.1 [b₀] [b₁] = true) :
    ProbComp.eval (gameOn valid keyGen (bitwiseEncrypt encrypt) (singleToWordAdversary D) bit n) =
      ProbComp.eval (game keyGen encrypt D bit n) := by
  simp only [gameOn, game, singleToWordAdversary, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind]
  refine PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_
  refine congrArg (PMF.bind _) (funext fun ⟨⟨b₀, b₁⟩, st⟩ => ?_)
  simp only [ChoiceOut.msg₀_mk, ChoiceOut.msg₁_mk, ChoiceOut.state_mk, h1 keys hkeys, ↓reduceIte]
  have hbit :
      (if bit then ([b₁] : List Bool) else [b₀]) = [if bit then b₁ else b₀] := by
    cases bit <;> rfl
  rw [hbit]
  simp only [bitwiseEncrypt, List.mapM_cons, List.mapM_nil, ProbComp.eval_map,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, PMF.map_bind,
    PMF.pure_map, frames_encList]
  rfl

/-- Asymptotic single-bit converse for `bitwiseEncrypt`: whenever `valid` admits all `1`-bit pairs
`([b₀], [b₁])` on supported keys (in particular for `WordINDCPA`), `INDCPAOn` security of
`bitwiseEncrypt encrypt` implies single-bit `INDCPA keyGen encrypt`. -/
theorem indcpa_of_indcpaOn_bitwiseEncrypt
    {valid : ℕ → List Bool → List Bool → List Bool → Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → Bool → ProbComp (List Bool)}
    (h1 : ∀ n, ∀ keys ∈ (ProbComp.eval (keyGen n)).support, ∀ b₀ b₁ : Bool,
      valid n keys.1 [b₀] [b₁] = true)
    (h : INDCPAOn valid encBits keyGen (bitwiseEncrypt encrypt)) :
    INDCPA keyGen encrypt := by
  intro D hD
  simpa only [eval_gameOn_singleToWordAdversary valid keyGen encrypt D false _ (h1 _),
    eval_gameOn_singleToWordAdversary valid keyGen encrypt D true _ (h1 _)] using
    h (singleToWordAdversary D) (isPPT_singleToWordAdversary hD)

/-! ### Certified bit-leak attack and exact advantage-1 separation -/

/-- Deterministic polynomial-time probe adversary against `bitwiseEncrypt`: selects the `1`-bit
challenge pair `([false], [true])` and applies `probe` to the first ciphertext coordinate via
`bitwiseDecrypt`. -/
@[expose]
def wordBitProbeAdversary (probe : List Bool → Bool) : WordAdversary where
  choose _ _ := pure (([false], [true]), [])
  guess _ _ ct := pure ((bitwiseDecrypt (fun _ c => probe c) [] ct).headD false)

/-- `wordBitProbeAdversary probe` is uniform strict PPT whenever `probe` is computable in
polynomial time. -/
theorem isPPT_wordBitProbeAdversary {probe : List Bool → Bool}
    (hprobe : ComputableInPolyTime probe encBits encBool) :
    (wordBitProbeAdversary probe).IsPPT where
  choose :=
    (ComputableInPolyTime.const (([false], [true]), ([] : List Bool))).isPPTOn.congr fun _ => rfl
  guess := by
    have hdec := computableInPolyTime_bitwiseDecrypt (decrypt := fun _ c => probe c)
      (hprobe.comp (ComputableInPolyTime.snd encBits encBits))
    have hpair : ComputableInPolyTime
        (fun x : ℕ × List Bool × List Bool => (([] : List Bool), x.2.2))
        encGuessInput (encProd encBits encBits) := by
      dsimp only [encGuessInput]; fun_prop
    have hdecIn := hdec.comp hpair
    have hhead : ComputableInPolyTime
        (fun x : ℕ × List Bool × List Bool =>
          (bitwiseDecrypt (fun _ c => probe c) [] x.2.2).headD false)
        encGuessInput encBool :=
      ((ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false).comp
        hdecIn).of_enc_eq fun _ => rfl
    exact hhead.isPPTOn.congr fun ⟨_, _, _⟩ => rfl

/-- If `probe` recovers `false`/`true` bit encryptions on `(keyGen n).support` and `valid` accepts
`([false], [true])`, then `wordBitProbeAdversary probe` achieves exact advantage `1` against
`bitwiseEncrypt encrypt`. -/
theorem advantage_bitwiseEncrypt_wordBitProbeAdversary_eq_one
    (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Bool → ProbComp (List Bool))
    (probe : List Bool → Bool) (n : ℕ)
    (h1 : ∀ keys ∈ (ProbComp.eval (keyGen n)).support, valid n keys.1 [false] [true] = true)
    (hprobe : ∀ keys ∈ (ProbComp.eval (keyGen n)).support, ∀ b : Bool,
      ∀ ct ∈ (ProbComp.eval (encrypt n keys.1 b)).support, probe ct = b) :
    advantage (gameOn valid keyGen (bitwiseEncrypt encrypt) (wordBitProbeAdversary probe)) n =
      1 := by
  have hside (b : Bool) :
      ProbComp.eval
          (gameOn valid keyGen (bitwiseEncrypt encrypt) (wordBitProbeAdversary probe) b n) =
        PMF.pure b := by
    rw [← PMF.bind_const (ProbComp.eval (keyGen n)) (PMF.pure b)]
    simp only [gameOn, wordBitProbeAdversary, ChoiceOut.msg₀_mk, ChoiceOut.msg₁_mk,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
    refine PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_
    simp only [h1 keys hkeys, ↓reduceIte]
    have hbit : (if b then ([true] : List Bool) else [false]) = [b] := by cases b <;> rfl
    rw [hbit]
    simp only [bitwiseEncrypt, List.mapM_cons, List.mapM_nil, ProbComp.eval_map,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, PMF.map_bind,
      PMF.pure_map, bitwiseDecrypt_encList, List.map_cons, List.map_nil]
    rw [← PMF.bind_const (ProbComp.eval (encrypt n keys.1 b)) (PMF.pure b)]
    refine PMF.bind_congr_on_support _ _ _ fun ct hct => ?_
    simp only [hprobe keys hkeys b ct hct, List.headD_cons]
  rw [advantage, hside false, hside true]
  simp [Game.succProbability]

end Cslib.Crypto.Encryption
