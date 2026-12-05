/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.Bitwise
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.PPT

/-!
# Concrete security of bitwise multi-bit public-key encryption

Concrete-security transfers, converse reductions, and certified bit-leak attacks for
`Cslib.Crypto.Encryption.bitwiseEncrypt` over `Cslib.Crypto.Game.IndistinguishableWithin`:

* **Forward concrete transfer:** `bitwiseEncrypt_indistinguishableWithin_of_single` transfers
  concrete `(SourceWithin, ε)` security of a single-bit scheme `(keyGen, encrypt)` to concrete
  `(TargetWithin, fun n r => dyadicSize (maxLen n) * ε n (mapRes n r))` security of
  `bitwiseEncrypt encrypt` via `advantage_bitwiseEncrypt_eq`.
* **Concrete-to-asymptotic bridges:** `INDCPA.of_indistinguishableWithin` and
  `indcpaOn_bitwiseEncrypt_of_indistinguishableWithin` lift concrete single-bit indistinguishability
  along polynomial resource schedules to `INDCPA`, `INDCPAOn`, and `WordINDCPA`.
* **Zero-loss single-bit converse:** `singleToWordAdversary` embeds any single-bit adversary into
  `WordAdversary` as a `1`-bit word challenge (`isPPT_singleToWordAdversary`,
  `eval_gameOn_singleToWordAdversary`), giving zero-loss converse security
  `singleBit_indistinguishableWithin_of_bitwiseEncrypt`.
* **Certified bit-leak attack:** `wordBitProbeAdversary` (`isPPT_wordBitProbeAdversary`) breaks
  `bitwiseEncrypt` with exact advantage `1` whenever a polynomial-time probe distinguishes
  `encrypt` on `0` vs `1` (`not_bitwiseEncrypt_indistinguishableWithin_of_probe`), instantiated
  explicitly on `bitEchoEncrypt` (`isPPTOn_bitEchoEncrypt`,
  `not_bitwiseEncrypt_indistinguishableWithin_bitEcho`).
-/

@[expose] public section

namespace Cslib.Crypto.Encryption

open Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Forward concrete transfer and asymptotic bridges -/

/-- Concrete multi-bit hybrid transfer for `bitwiseEncrypt`: when every admissible challenge pair
on supported keys has equal lengths at most `maxLen n` and `bitwiseToSingle valid encrypt maxLen`
maps `TargetWithin n r` adversaries to `SourceWithin n (mapRes n r)`, concrete single-bit
`(SourceWithin, ε)` security yields concrete multi-bit security with loss
`dyadicSize (maxLen n)`. -/
theorem bitwiseEncrypt_indistinguishableWithin_of_single {Resource : Type*}
    {valid : ℕ → List Bool → List Bool → List Bool → Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → Bool → ProbComp (List Bool)}
    {maxLen : ℕ → ℕ}
    {SourceWithin : ℕ → Resource → Adversary → Prop}
    {TargetWithin : ℕ → Resource → WordAdversary → Prop}
    {ε : ℕ → Resource → ℝ≥0} (mapRes : ℕ → Resource → Resource)
    (hlen : ∀ n, ∀ keys ∈ (ProbComp.eval (keyGen n)).support, ∀ m₀ m₁,
      valid n keys.1 m₀ m₁ = true → m₀.length = m₁.length ∧ m₀.length ≤ maxLen n)
    (hsingle : Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (game keyGen encrypt A false n))
      (fun A n => ProbComp.eval (game keyGen encrypt A true n))
      SourceWithin ε)
    (hwithin : ∀ n r A, TargetWithin n r A →
      SourceWithin n (mapRes n r) (bitwiseToSingle valid encrypt maxLen A)) :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (gameOn valid keyGen (bitwiseEncrypt encrypt) A false n))
      (fun A n => ProbComp.eval (gameOn valid keyGen (bitwiseEncrypt encrypt) A true n))
      TargetWithin
      (fun n r => dyadicSize (maxLen n) * ε n (mapRes n r)) := by
  intro n r A hw
  calc
    advantage (gameOn valid keyGen (bitwiseEncrypt encrypt) A) n
      = dyadicSize (maxLen n) *
          advantage (game keyGen encrypt (bitwiseToSingle valid encrypt maxLen A)) n :=
        advantage_bitwiseEncrypt_eq valid keyGen encrypt maxLen A n (hlen n)
    _ ≤ dyadicSize (maxLen n) * ε n (mapRes n r) :=
        mul_le_mul_of_nonneg_left
          (hsingle n (mapRes n r) _ (hwithin n r A hw)) zero_le

/-- Concrete single-bit indistinguishability along polynomial resource schedules implies asymptotic
single-bit `INDCPA`. -/
theorem INDCPA.of_indistinguishableWithin {Resource : Type*}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → Bool → ProbComp (List Bool)}
    {Within : ℕ → Resource → Adversary → Prop} {ε : ℕ → Resource → ℝ≥0}
    (PolyResource : (ℕ → Resource) → Prop)
    (h : Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (game keyGen encrypt A false n))
      (fun A n => ProbComp.eval (game keyGen encrypt A true n))
      Within ε)
    (hsched : ∀ A : Adversary, A.IsPPT →
      ∃ r : ℕ → Resource, PolyResource r ∧ ∀ n, Within n (r n) A)
    (hneg : ∀ r : ℕ → Resource, PolyResource r → Negligible (fun n => ε n (r n))) :
    INDCPA keyGen encrypt :=
  Game.IndistinguishableWithin.indistinguishable PolyResource h hsched hneg

/-- Concrete single-bit indistinguishability implies asymptotic `INDCPAOn` for `bitwiseEncrypt`
whenever `maxLen` and `valid` are polynomial-time and `ε` along polynomial schedules is
negligible. -/
theorem indcpaOn_bitwiseEncrypt_of_indistinguishableWithin {Resource : Type*}
    {valid : ℕ → List Bool → List Bool → List Bool → Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → Bool → ProbComp (List Bool)}
    {maxLen : ℕ → ℕ}
    {Within : ℕ → Resource → Adversary → Prop} {ε : ℕ → Resource → ℝ≥0}
    (PolyResource : (ℕ → Resource) → Prop)
    (hvalid : ComputableInPolyTime (fun ⟨n, k, m₀, m₁⟩ => valid n k m₀ m₁)
      (encChallengePairInput encBits) encBool)
    (hencrypt : IsPPTOn (encKeyedInput encBool) encBits (fun ⟨n, k, b⟩ => encrypt n k b))
    (hmax : ComputableInPolyTime maxLen encUnary encUnary)
    (hlen : ∀ n, ∀ keys ∈ (ProbComp.eval (keyGen n)).support, ∀ m₀ m₁,
      valid n keys.1 m₀ m₁ = true → m₀.length = m₁.length ∧ m₀.length ≤ maxLen n)
    (h : Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (game keyGen encrypt A false n))
      (fun A n => ProbComp.eval (game keyGen encrypt A true n))
      Within ε)
    (hsched : ∀ A : Adversary, A.IsPPT →
      ∃ r : ℕ → Resource, PolyResource r ∧ ∀ n, Within n (r n) A)
    (hneg : ∀ r : ℕ → Resource, PolyResource r → Negligible (fun n => ε n (r n))) :
    INDCPAOn valid encBits keyGen (bitwiseEncrypt encrypt) :=
  (INDCPA.of_indistinguishableWithin PolyResource h hsched hneg).indcpaOn_bitwiseEncrypt
    hvalid hencrypt hmax hlen

/-! ### Zero-loss converse via single-bit challenge embedding -/

/-- Embed any single-bit adversary `D : Adversary` into `WordAdversary` by lifting its bit pair
`(b₀, b₁)` to `([b₀], [b₁])` and extracting the first framed ciphertext in `guess`. -/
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
    have hprep : ComputableInPolyTime
        (fun x : ℕ × List Bool × List Bool => (x.1, x.2.1, (frames x.2.2).headD []))
        encGuessInput encGuessInput := by
      have hframes : ComputableInPolyTime (fun x : ℕ × List Bool × List Bool => frames x.2.2)
          encGuessInput (encList encBits) :=
        computableInPolyTime_frames.comp (by dsimp only [encGuessInput]; fun_prop)
      have hhead : ComputableInPolyTime
          (fun x : ℕ × List Bool × List Bool => (frames x.2.2).headD [])
          encGuessInput encBits := by
        rw [show (fun x : ℕ × List Bool × List Bool => (frames x.2.2).headD []) =
            fun x => (frames x.2.2).getD 0 [] from funext fun _ => List.headD_eq_getD]
        exact ComputableInPolyTime.listGetDWithInput hframes
          (ComputableInPolyTime.const 0) []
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

/-- Concrete zero-loss converse: if `valid` accepts all `1`-bit pairs `([b₀], [b₁])`, any concrete
multi-bit `Game.IndistinguishableWithin` bound on `bitwiseEncrypt` yields the same bound for the
underlying single-bit cipher via `singleToWordAdversary`. -/
theorem singleBit_indistinguishableWithin_of_bitwiseEncrypt {Resource : Type*}
    {valid : ℕ → List Bool → List Bool → List Bool → Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → Bool → ProbComp (List Bool)}
    {SourceWithin : ℕ → Resource → WordAdversary → Prop}
    {TargetWithin : ℕ → Resource → Adversary → Prop}
    {ε : ℕ → Resource → ℝ≥0} (mapRes : ℕ → Resource → Resource)
    (h1 : ∀ n, ∀ keys ∈ (ProbComp.eval (keyGen n)).support, ∀ b₀ b₁ : Bool,
      valid n keys.1 [b₀] [b₁] = true)
    (hmulti : Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (gameOn valid keyGen (bitwiseEncrypt encrypt) A false n))
      (fun A n => ProbComp.eval (gameOn valid keyGen (bitwiseEncrypt encrypt) A true n))
      SourceWithin ε)
    (hwithin : ∀ n r D, TargetWithin n r D →
      SourceWithin n (mapRes n r) (singleToWordAdversary D)) :
    Game.IndistinguishableWithin
      (fun D n => ProbComp.eval (game keyGen encrypt D false n))
      (fun D n => ProbComp.eval (game keyGen encrypt D true n))
      TargetWithin
      (fun n r => ε n (mapRes n r)) := by
  intro n r D hw
  have h0 := eval_gameOn_singleToWordAdversary valid keyGen encrypt D false n (h1 n)
  have h1' := eval_gameOn_singleToWordAdversary valid keyGen encrypt D true n (h1 n)
  have hadv := hmulti n (mapRes n r) (singleToWordAdversary D) (hwithin n r D hw)
  dsimp only at hadv ⊢
  rwa [h0, h1'] at hadv

/-! ### Certified bit-leak attack and exact advantage-1 refutation -/

/-- Deterministic polynomial-time probe adversary against `bitwiseEncrypt`: selects the `1`-bit
challenge pair `([false], [true])` and applies `probe` to the first ciphertext coordinate via
`bitwiseDecrypt`. -/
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
    have hhead : ComputableInPolyTime
        (fun x : ℕ × List Bool × List Bool =>
          (bitwiseDecrypt (fun _ c => probe c) [] x.2.2).headD false)
        encGuessInput encBool := by
      rw [show (fun x : ℕ × List Bool × List Bool =>
          (bitwiseDecrypt (fun _ c => probe c) [] x.2.2).headD false) =
          fun x => (bitwiseDecrypt (fun _ c => probe c) [] x.2.2).getD 0 false from
        funext fun _ => List.headD_eq_getD]
      exact ComputableInPolyTime.bitsGetDWithInput
        (hdec.comp (show ComputableInPolyTime
          (fun x : ℕ × List Bool × List Bool => (([] : List Bool), x.2.2))
          encGuessInput (encProd encBits encBits) by
            dsimp only [encGuessInput]; fun_prop))
        (ComputableInPolyTime.const 0) false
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
  apply NNReal.eq
  rw [Game.coe_advantage]
  simp [Game.succProbability]

/-- Any `1`-bit distinguishing probe refutes every concrete `Game.IndistinguishableWithin` bound
strictly below `1` over arbitrary `{Within}` admitting `wordBitProbeAdversary probe`. -/
theorem not_bitwiseEncrypt_indistinguishableWithin_of_probe {Resource : Type*}
    {valid : ℕ → List Bool → List Bool → List Bool → Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → Bool → ProbComp (List Bool)}
    {Within : ℕ → Resource → WordAdversary → Prop} {ε : ℕ → Resource → ℝ≥0}
    (n : ℕ) (r : Resource) (probe : List Bool → Bool)
    (h1 : ∀ keys ∈ (ProbComp.eval (keyGen n)).support, valid n keys.1 [false] [true] = true)
    (hprobe : ∀ keys ∈ (ProbComp.eval (keyGen n)).support, ∀ b : Bool,
      ∀ ct ∈ (ProbComp.eval (encrypt n keys.1 b)).support, probe ct = b)
    (hw : Within n r (wordBitProbeAdversary probe))
    (hε : ε n r < 1) :
    ¬ Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (gameOn valid keyGen (bitwiseEncrypt encrypt) A false n))
      (fun A n => ProbComp.eval (gameOn valid keyGen (bitwiseEncrypt encrypt) A true n))
      Within ε := by
  intro hsec
  have hadv := advantage_bitwiseEncrypt_wordBitProbeAdversary_eq_one
    valid keyGen encrypt probe n h1 hprobe
  exact absurd (hadv.symm.le.trans (hsec n r _ hw)) (not_le_of_gt hε)

/-- Trivial plaintext-echo single-bit encryption scheme outputting `[b]` verbatim. -/
def bitEchoEncrypt : ℕ → List Bool → Bool → ProbComp (List Bool) :=
  fun _ _ b => pure [b]

/-- `bitEchoEncrypt` is uniformly strict PPT. -/
theorem isPPTOn_bitEchoEncrypt :
    IsPPTOn (encKeyedInput encBool) encBits (fun ⟨n, k, b⟩ => bitEchoEncrypt n k b) := by
  have hcomp : ComputableInPolyTime (fun p : ℕ × List Bool × Bool => [p.2.2])
      (encKeyedInput encBool) encBits := by
    dsimp only [encKeyedInput]
    fun_prop
  exact hcomp.isPPTOn.congr fun ⟨_, _, _⟩ => rfl

/-- `bitwiseEncrypt bitEchoEncrypt` fails every concrete `Game.IndistinguishableWithin` bound `< 1`
over arbitrary `{Within}` admitting `wordBitProbeAdversary (fun ct => ct == [true])`. -/
theorem not_bitwiseEncrypt_indistinguishableWithin_bitEcho {Resource : Type*}
    {valid : ℕ → List Bool → List Bool → List Bool → Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {Within : ℕ → Resource → WordAdversary → Prop} {ε : ℕ → Resource → ℝ≥0}
    (n : ℕ) (r : Resource)
    (h1 : ∀ keys ∈ (ProbComp.eval (keyGen n)).support, valid n keys.1 [false] [true] = true)
    (hw : Within n r (wordBitProbeAdversary fun ct => ct == [true]))
    (hε : ε n r < 1) :
    ¬ Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (gameOn valid keyGen (bitwiseEncrypt bitEchoEncrypt) A false n))
      (fun A n => ProbComp.eval (gameOn valid keyGen (bitwiseEncrypt bitEchoEncrypt) A true n))
      Within ε :=
  not_bitwiseEncrypt_indistinguishableWithin_of_probe n r (fun ct => ct == [true]) h1
    (fun _ _ b ct hct => by
      simp only [bitEchoEncrypt, ProbComp.eval_pure, PMF.support_pure,
        Set.mem_singleton_iff] at hct
      subst hct
      cases b <;> rfl)
    hw hε

end Cslib.Crypto.Encryption
