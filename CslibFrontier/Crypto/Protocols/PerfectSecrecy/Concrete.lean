/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.Cipher.Perfect
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Probability.PMF.UniformPoint
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Concrete One-Time Security and Shannon Shortage Bounds

Resource-indexed concrete `Game.IndistinguishableWithin` security bounds and quantitative
distinguishing attacks for symmetric one-time encryption (`Cipher.oneTimeExperiment`) and the
perfect-secrecy constructions of `CslibFrontier.Crypto.Protocols.PerfectSecrecy.ShannonCiphers`
and `CslibFrontier.Crypto.Computational.Encryption.Cipher.Perfect`.

Because perfect and information-theoretic secrecy hold against computationally unbounded
adversaries, the positive zero-error `Game.IndistinguishableWithin` bounds hold uniformly for any
caller-supplied resource predicate `Within` without machine-cost assumptions. Conversely, the
negative theorems evaluate explicit pure `TwoStage` distinguishers and assume admission by
`Within` (establishing no encoded runtime bound, e.g. for equality on an arbitrary ciphertext
type `C n`):

1. Length-leakage sharpness on `variableLengthOTPCipher (L n)` (`Experiment.advantage = 1` when
   `0 < L n` and `valid` admits `([], [false])`), refuting any `< 1` `Game.IndistinguishableWithin`
   bound under any `Within` admitting `varLenDistinguisher`.
2. Shannon's key-count argument ([Shannon 1949, §10, pp. 680–681][Shannon1949Secrecy]) shows that
   perfect secrecy for deterministic ciphers `Cipher.ofPure enc dec` with left-inverse decryption
   requires `|M n| ≤ |K n|`. As a quantitative game extension when `|K n| < |M n|`, for each
   starting message `m₀` the proof chooses a particular `m₁ ≠ m₀` and `c₀ : C n` from the cipher
   and key law (`exists_keyShortageDistinguisher_advantage_ge`) so that
   `keyShortageDistinguisher m₀ m₁ c₀` attains advantage at least `(Fintype.card (K n) : ℝ≥0)⁻¹`
   conditional on that chosen pair `(m₀, m₁)` being valid. The game refutation
   `not_keyShortage_indistinguishableWithin_lt` therefore assumes `valid n m₀ m₁ = true` for every
   `m₁ ≠ m₀` and `Within n r` for every point-testing family obtained by inserting `m₁, c₀` at rank
   `n`, refuting any `< |K n|⁻¹` `Game.IndistinguishableWithin` bound.
-/

public section

namespace Cslib.Crypto.Protocols.PerfectSecrecy

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.Cipher
open Cslib.Probability.PMF
open scoped ENNReal NNReal

/-! ### Family-indexed one-time security in `Game.IndistinguishableWithin` -/

section ConcreteSecurity

/-- Family-indexed one-time chosen-plaintext security game for cipher family `E`, key sampler
`sampleKey`, challenge-pair predicate `valid`, and challenge bit `b`. -/
@[expose] noncomputable def oneTimeCipherGame {K M C σ : ℕ → Type}
    (E : ∀ n, Cipher (K n) (M n) (C n))
    (sampleKey : ∀ n, ProbComp (K n))
    (valid : ∀ n, M n → M n → Bool) (b : Bool)
    (A : ∀ n, TwoStage Unit (MessagePair (M n)) (C n) Bool (σ n)) (n : ℕ) : Game :=
  ProbComp.eval ((E n).oneTimeExperiment (sampleKey n) (valid n) (A n) b)

/-- Equal key-averaged ciphertext distributions across admissible message pairs give zero concrete
`Game.IndistinguishableWithin` advantage under any adversary predicate `Within`. -/
theorem oneTimeCipherGame_indistinguishableWithin_of_ciphertextDist_eq
    {K M C σ : ℕ → Type} {Resource : Type*}
    (E : ∀ n, Cipher (K n) (M n) (C n))
    (sampleKey : ∀ n, ProbComp (K n))
    (valid : ∀ n, M n → M n → Bool)
    (hdist : ∀ n m₀ m₁, valid n m₀ m₁ = true →
      (E n).ciphertextDist (sampleKey n) m₀ = (E n).ciphertextDist (sampleKey n) m₁)
    (Within : ℕ → Resource → (∀ n, TwoStage Unit (MessagePair (M n)) (C n) Bool (σ n)) → Prop) :
    Game.IndistinguishableWithin
      (oneTimeCipherGame E sampleKey valid false)
      (oneTimeCipherGame E sampleKey valid true)
      Within (fun _ _ => 0) := by
  intro n _ A _
  rw [oneTimeCipherGame, oneTimeCipherGame, ← Experiment.advantage]
  exact le_of_eq (advantage_oneTimeExperiment_eq_zero_of_ciphertextDist_eq
    (E n) (sampleKey n) (valid n) (hdist n) (A n))

/-- Any cipher family matching a family of `EncScheme.PerfectlySecret` schemes has zero concrete
`Game.IndistinguishableWithin` advantage under any adversary predicate `Within`. -/
theorem oneTimeCipherGame_indistinguishableWithin_of_perfectlySecret
    {K M C σ : ℕ → Type} {Resource : Type*}
    (E : ∀ n, Cipher (K n) (M n) (C n))
    (sampleKey : ∀ n, ProbComp (K n))
    (S : ∀ n, EncScheme (M n) (K n) (C n))
    (hgen : ∀ n, (S n).gen = ProbComp.eval (sampleKey n))
    (henc : ∀ n k m, ProbComp.eval ((E n).encrypt k m) = (S n).enc k m)
    (hS : ∀ n, (S n).PerfectlySecret)
    (valid : ∀ n, M n → M n → Bool)
    (Within : ℕ → Resource → (∀ n, TwoStage Unit (MessagePair (M n)) (C n) Bool (σ n)) → Prop) :
    Game.IndistinguishableWithin
      (oneTimeCipherGame E sampleKey valid false)
      (oneTimeCipherGame E sampleKey valid true)
      Within (fun _ _ => 0) := by
  intro n _ A _
  rw [oneTimeCipherGame, oneTimeCipherGame, ← Experiment.advantage]
  exact le_of_eq (advantage_oneTimeExperiment_eq_zero_of_perfectlySecret
    (E n) (sampleKey n) (S n) (hgen n) (henc n) (hS n) (valid n) (A n))

/-- The fixed-length one-time pad `otpCipher (l n)` has zero concrete `Game.IndistinguishableWithin`
advantage under any adversary predicate `Within`. -/
theorem otpCipher_indistinguishableWithin {σ : ℕ → Type} {Resource : Type*} (l : ℕ → ℕ)
    (valid : ∀ n, BitVec (l n) → BitVec (l n) → Bool)
    (Within : ℕ → Resource →
      (∀ n, TwoStage Unit (MessagePair (BitVec (l n))) (BitVec (l n)) Bool (σ n)) → Prop) :
    Game.IndistinguishableWithin
      (oneTimeCipherGame (fun n => otpCipher (l n))
        (fun n => ProbComp.uniform (BitVec (l n))) valid false)
      (oneTimeCipherGame (fun n => otpCipher (l n))
        (fun n => ProbComp.uniform (BitVec (l n))) valid true)
      Within (fun _ _ => 0) := by
  intro n _ A _
  rw [oneTimeCipherGame, oneTimeCipherGame, ← Experiment.advantage]
  exact le_of_eq (advantage_oneTimeExperiment_otpCipher (l n) (valid n) (A n))

/-- The additive one-time pad over a finite additive group `G` packaged as a `Cipher`. -/
@[expose] def additiveOTPCipher (G : Type) [AddGroup G] : Cipher G G G :=
  Cipher.ofPure (fun k m => m + k) (fun k c => c - k)

/-- Decryption inverts encryption for `additiveOTPCipher G`. -/
theorem additiveOTPCipher_correct (G : Type) [AddGroup G] : (additiveOTPCipher G).Correct :=
  Cipher.ofPure_correct _ _ fun k m => by simp

/-- The additive one-time pad `additiveOTPCipher (G n)` has zero concrete
`Game.IndistinguishableWithin` advantage under any adversary predicate `Within`. -/
theorem additiveOTPCipher_indistinguishableWithin {G σ : ℕ → Type} {Resource : Type*}
    [∀ n, AddGroup (G n)] [∀ n, Fintype (G n)]
    (valid : ∀ n, G n → G n → Bool)
    (Within : ℕ → Resource →
      (∀ n, TwoStage Unit (MessagePair (G n)) (G n) Bool (σ n)) → Prop) :
    Game.IndistinguishableWithin
      (oneTimeCipherGame (fun n => additiveOTPCipher (G n))
        (fun n => ProbComp.uniform (G n)) valid false)
      (oneTimeCipherGame (fun n => additiveOTPCipher (G n))
        (fun n => ProbComp.uniform (G n)) valid true)
      Within (fun _ _ => 0) := by
  intro n _ A _
  rw [oneTimeCipherGame, oneTimeCipherGame, ← Experiment.advantage]
  refine le_of_eq (advantage_oneTimeExperiment_eq_zero_of_perfectlySecret
    (additiveOTPCipher (G n)) (ProbComp.uniform (G n)) (additiveOTP (G n))
    (ProbComp.eval_uniform (G n)).symm (fun _ _ => ProbComp.eval_pure _)
    (additiveOTP_perfectlySecret (G n)) (valid n) (A n))

/-- On equal-length challenge pairs, `variableLengthOTPCipher (L n)` has zero concrete
`Game.IndistinguishableWithin` advantage under any adversary predicate `Within`. -/
theorem variableLengthOTPCipher_equalLen_indistinguishableWithin
    {σ : ℕ → Type} {Resource : Type*} (L : ℕ → ℕ)
    (Within : ℕ → Resource → (∀ n, TwoStage Unit
      (MessagePair {w : List Bool // w.length ≤ L n})
      {w : List Bool // w.length ≤ L n} Bool (σ n)) → Prop) :
    Game.IndistinguishableWithin
      (oneTimeCipherGame (fun n => variableLengthOTPCipher (L n))
        (fun n => ProbComp.uniform (BitString (L n)))
        (fun _ m₀ m₁ => decide (m₀.val.length = m₁.val.length)) false)
      (oneTimeCipherGame (fun n => variableLengthOTPCipher (L n))
        (fun n => ProbComp.uniform (BitString (L n)))
        (fun _ m₀ m₁ => decide (m₀.val.length = m₁.val.length)) true)
      Within (fun _ _ => 0) := by
  intro n _ A _
  rw [oneTimeCipherGame, oneTimeCipherGame, ← Experiment.advantage]
  exact le_of_eq (advantage_oneTimeExperiment_variableLengthOTPCipher (L n) (A n))

end ConcreteSecurity

/-! ### Variable-length OTP length-leakage sharpness -/

section LengthLeakage

/-- Distinguisher separating `[]` from `[false]` by checking whether ciphertext length is `0`. -/
@[expose] def varLenDistinguisher (L : ℕ) (hL : 0 < L) :
    TwoStage Unit (MessagePair {w : List Bool // w.length ≤ L})
      {w : List Bool // w.length ≤ L} Bool Unit where
  choose _ := pure (⟨⟨[], Nat.zero_le L⟩, ⟨[false], by simp [Nat.succ_le_of_lt hL]⟩⟩, ())
  guess _ ct := pure (decide (ct.val.length = 0))

/-- When `0 < L` and `valid` admits `([], [false])`, `varLenDistinguisher L hL` achieves exact
semantic-security advantage `1` against `variableLengthOTPCipher L`. -/
theorem advantage_variableLengthOTPCipher_varLenDistinguisher_eq_one (L : ℕ) (hL : 0 < L)
    (valid : {w : List Bool // w.length ≤ L} → {w : List Bool // w.length ≤ L} → Bool)
    (hvalid : valid ⟨[], Nat.zero_le L⟩ ⟨[false], by simp [Nat.succ_le_of_lt hL]⟩ = true) :
    Experiment.advantage
      ((variableLengthOTPCipher L).oneTimeExperiment (ProbComp.uniform (BitString L))
        valid (varLenDistinguisher L hL) false)
      ((variableLengthOTPCipher L).oneTimeExperiment (ProbComp.uniform (BitString L))
        valid (varLenDistinguisher L hL) true) = 1 := by
  have heval : ∀ b : Bool,
      ProbComp.eval ((variableLengthOTPCipher L).oneTimeExperiment (ProbComp.uniform (BitString L))
        valid (varLenDistinguisher L hL) b) = PMF.pure (!b) := by
    intro b
    cases b <;>
      simp only [Cipher.oneTimeExperiment, variableLengthOTPCipher, ofPure, varLenDistinguisher,
        lrExperiment, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform,
        PMF.pure_bind, MessagePair.select_false, MessagePair.select_true, hvalid, ↓reduceIte,
        length_varXor, List.length_nil, List.length_singleton, decide_true,
        Bool.not_false, Bool.not_true, PMF.bind_const]
    exact congrArg PMF.pure (by decide)
  rw [Experiment.advantage, heval false, heval true]
  simp [Game.advantage, Game.succProbability]

/-- Any concrete `Game.IndistinguishableWithin` bound on `variableLengthOTPCipher (L n)` whose
resource predicate admits `varLenDistinguisher` cannot drop below `1` when `0 < L n` and `valid n`
admits `([], [false])`. -/
theorem not_variableLengthOTPCipher_indistinguishableWithin_lt {Resource : Type*}
    (L : ℕ → ℕ) (hL : ∀ n, 0 < L n)
    (valid : ∀ n, {w : List Bool // w.length ≤ L n} → {w : List Bool // w.length ≤ L n} → Bool)
    (Within : ℕ → Resource → (∀ n, TwoStage Unit
      (MessagePair {w : List Bool // w.length ≤ L n})
      {w : List Bool // w.length ≤ L n} Bool Unit) → Prop)
    (ε : ℕ → Resource → ℝ≥0) (n : ℕ) (r : Resource)
    (hvalid : valid n ⟨[], Nat.zero_le (L n)⟩
      ⟨[false], by simp [Nat.succ_le_of_lt (hL n)]⟩ = true)
    (hw : Within n r fun k => varLenDistinguisher (L k) (hL k))
    (hε : ε n r < 1) :
    ¬ Game.IndistinguishableWithin
      (oneTimeCipherGame (fun k => variableLengthOTPCipher (L k))
        (fun k => ProbComp.uniform (BitString (L k))) valid false)
      (oneTimeCipherGame (fun k => variableLengthOTPCipher (L k))
        (fun k => ProbComp.uniform (BitString (L k))) valid true)
      Within ε := by
  intro hind
  have hadv := hind n r (fun k => varLenDistinguisher (L k) (hL k)) hw
  rw [oneTimeCipherGame, oneTimeCipherGame, ← Experiment.advantage,
    advantage_variableLengthOTPCipher_varLenDistinguisher_eq_one (L n) (hL n) (valid n) hvalid]
    at hadv
  exact absurd (hadv.trans_lt hε) (lt_irrefl 1)

end LengthLeakage

/-! ### Quantitative Shannon key-space shortage (`|K| < |M|`) -/

section KeyShortage

/-- Distinguisher choosing challenge pair `(m₀, m₁)` and testing ciphertext equality with `c₀`. -/
@[expose] def keyShortageDistinguisher {M C : Type} [DecidableEq C]
    (m₀ m₁ : M) (c₀ : C) : TwoStage Unit (MessagePair M) C Bool Unit where
  choose _ := pure (⟨m₀, m₁⟩, ())
  guess _ ct := pure (decide (ct = c₀))

/-- Exact `oneTimeExperiment` distribution of `keyShortageDistinguisher m₀ m₁ c₀` for a
deterministic cipher `Cipher.ofPure enc dec` when `valid m₀ m₁ = true`. -/
private theorem eval_oneTimeExperiment_keyShortageDistinguisher
    {K M C : Type} [DecidableEq C]
    (enc : K → M → C) (dec : K → C → M) (sampleKey : ProbComp K)
    (valid : M → M → Bool) {m₀ m₁ : M} (c₀ : C) (hvalid : valid m₀ m₁ = true) (b : Bool) :
    ProbComp.eval ((Cipher.ofPure enc dec).oneTimeExperiment sampleKey valid
      (keyShortageDistinguisher m₀ m₁ c₀) b) =
      ((Cipher.ofPure enc dec).ciphertextDist sampleKey (if b then m₁ else m₀)).map
        fun c => decide (c = c₀) := by
  cases b <;>
    simp only [Cipher.oneTimeExperiment, Cipher.ofPure, keyShortageDistinguisher, lrExperiment,
      ciphertextDist, hvalid, MessagePair.select_false, MessagePair.select_true,
      ProbComp.eval_bind, ProbComp.eval_pure, ↓reduceIte, Bool.false_eq_true,
      PMF.pure_bind, PMF.map_bind, PMF.pure_map]

private theorem ciphertextDist_ofPure_eq_zero {K M C : Type}
    (enc : K → M → C) (dec : K → C → M) (sampleKey : ProbComp K) {m : M} {c : C}
    (h : ∀ k, enc k m ≠ c) :
    (Cipher.ofPure enc dec).ciphertextDist sampleKey m c = 0 := by
  rw [ciphertextDist_ofPure, PMF.apply_eq_zero_iff, PMF.mem_support_map_iff]
  rintro ⟨k, -, hk⟩
  exact h k hk

/-- When `m₁` can never encrypt to `c₀`, `keyShortageDistinguisher m₀ m₁ c₀` achieves advantage
equal to `((ProbComp.eval sampleKey).map (fun k => enc k m₀) c₀).toNNReal`. -/
theorem advantage_oneTimeExperiment_keyShortageDistinguisher
    {K M C : Type} [DecidableEq C]
    (enc : K → M → C) (dec : K → C → M) (sampleKey : ProbComp K)
    (valid : M → M → Bool) {m₀ m₁ : M} {c₀ : C}
    (hvalid : valid m₀ m₁ = true) (hzero : ∀ k, enc k m₁ ≠ c₀) :
    Experiment.advantage
        ((Cipher.ofPure enc dec).oneTimeExperiment sampleKey valid
          (keyShortageDistinguisher m₀ m₁ c₀) false)
        ((Cipher.ofPure enc dec).oneTimeExperiment sampleKey valid
          (keyShortageDistinguisher m₀ m₁ c₀) true) =
      ((ProbComp.eval sampleKey).map (fun k => enc k m₀) c₀).toNNReal := by
  have hp0 : (ProbComp.eval ((Cipher.ofPure enc dec).oneTimeExperiment sampleKey valid
      (keyShortageDistinguisher m₀ m₁ c₀) false)) true =
      (ProbComp.eval sampleKey).map (fun k => enc k m₀) c₀ := by
    rw [eval_oneTimeExperiment_keyShortageDistinguisher enc dec sampleKey valid c₀ hvalid false]
    simp only [Bool.false_eq_true, ↓reduceIte, map_decide_eq_apply_true, ciphertextDist_ofPure]
  have hp1 : (ProbComp.eval ((Cipher.ofPure enc dec).oneTimeExperiment sampleKey valid
      (keyShortageDistinguisher m₀ m₁ c₀) true)) true = 0 := by
    rw [eval_oneTimeExperiment_keyShortageDistinguisher enc dec sampleKey valid c₀ hvalid true]
    simp only [↓reduceIte, map_decide_eq_apply_true]
    exact ciphertextDist_ofPure_eq_zero enc dec sampleKey hzero
  rw [Experiment.advantage, Game.advantage, Game.succProbability, Game.succProbability, hp0, hp1,
    ENNReal.toNNReal_zero]
  simp [NNReal.nnDist_eq]

/-- Finite pigeonhole helper: if a probability distribution has support contained in `s : Finset α`
with `s.card ≤ K` and `0 < K`, some `c ∈ s` carries probability mass at least `(K : ℝ≥0)⁻¹`. -/
private theorem exists_mem_inv_le_pmf_of_card_le {α : Type}
    (p : PMF α) (s : Finset α) (K : ℕ) (hK : 0 < K)
    (hs : ∀ a, a ∉ s → p a = 0) (hcard : s.card ≤ K) :
    ∃ c ∈ s, (K : ℝ≥0)⁻¹ ≤ (p c).toNNReal := by
  have hsumE : ∑ c ∈ s, p c = 1 := by
    rw [← p.tsum_coe]
    exact (tsum_eq_sum hs).symm
  have hsum : ∑ c ∈ s, (p c).toNNReal = 1 := by
    rw [← ENNReal.toNNReal_sum (fun c _ => p.apply_ne_top c), hsumE, ENNReal.toNNReal_one]
  have hsne : s.Nonempty := by
    by_contra hsemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hsemp, Finset.sum_empty] at hsum
    exact zero_ne_one hsum
  by_contra hlt
  push Not at hlt
  have hltSum : ∑ c ∈ s, (p c).toNNReal < ∑ _ ∈ s, (K : ℝ≥0)⁻¹ :=
    Finset.sum_lt_sum_of_nonempty hsne hlt
  have hbound : ∑ _ ∈ s, (K : ℝ≥0)⁻¹ ≤ 1 := by
    rw [Finset.sum_const, nsmul_eq_mul]
    have hKpos : (0 : ℝ≥0) < K := Nat.cast_pos.mpr hK
    calc (s.card : ℝ≥0) * (K : ℝ≥0)⁻¹
        ≤ (K : ℝ≥0) * (K : ℝ≥0)⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ hKpos.ne'
  rw [hsum] at hltSum
  exact absurd (hltSum.trans_le hbound) (lt_irrefl 1)

/-- Quantitative game extension of Shannon's key-count argument
([Shannon 1949, §10, pp. 680–681][Shannon1949Secrecy]): for any deterministic cipher
`Cipher.ofPure enc dec` with decryption left-inverse `hdec` and `|K| < |M|`, each starting message
`m₀ : M` determines a particular `m₁ ≠ m₀` and `c₀ : C` (from the cipher and key law) such that
`keyShortageDistinguisher m₀ m₁ c₀` attains advantage at least `|K|⁻¹` conditional on that chosen
pair satisfying `valid m₀ m₁ = true`. -/
theorem exists_keyShortageDistinguisher_advantage_ge
    {K M C : Type} [Fintype K] [Nonempty K] [Fintype M] [DecidableEq C]
    (enc : K → M → C) (dec : K → C → M) (hdec : ∀ k, Function.LeftInverse (dec k) (enc k))
    (hcard : Fintype.card K < Fintype.card M)
    (sampleKey : ProbComp K) (valid : M → M → Bool) (m₀ : M) :
    ∃ m₁ : M, ∃ c₀ : C, m₁ ≠ m₀ ∧
      (∀ k, enc k m₁ ≠ c₀) ∧
      (valid m₀ m₁ = true →
        (Fintype.card K : ℝ≥0)⁻¹ ≤
          Experiment.advantage
            ((Cipher.ofPure enc dec).oneTimeExperiment sampleKey valid
              (keyShortageDistinguisher m₀ m₁ c₀) false)
            ((Cipher.ofPure enc dec).oneTimeExperiment sampleKey valid
              (keyShortageDistinguisher m₀ m₁ c₀) true)) := by
  classical
  let s : Finset C := Finset.univ.image (fun k : K => enc k m₀)
  have hs : ∀ c, c ∉ s → (Cipher.ofPure enc dec).ciphertextDist sampleKey m₀ c = 0 :=
    fun c hns => ciphertextDist_ofPure_eq_zero enc dec sampleKey fun k hk =>
      hns (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, hk⟩)
  have hscard : s.card ≤ Fintype.card K := by
    simpa [s] using (Finset.card_image_le (s := (Finset.univ : Finset K)) (f := fun k => enc k m₀))
  obtain ⟨c₀, hc₀s, hc₀mass⟩ := exists_mem_inv_le_pmf_of_card_le
    ((Cipher.ofPure enc dec).ciphertextDist sampleKey m₀) s (Fintype.card K) Fintype.card_pos
    hs hscard
  let hitMsgs : Finset M := Finset.univ.image (fun k : K => dec k c₀)
  have hhit_lt : hitMsgs.card < (Finset.univ : Finset M).card := by
    have hle : hitMsgs.card ≤ Fintype.card K := by
      simpa [hitMsgs] using
        (Finset.card_image_le (s := (Finset.univ : Finset K)) (f := fun k => dec k c₀))
    exact hle.trans_lt (by simpa using hcard)
  obtain ⟨m₁, -, hm₁_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hhit_lt
  obtain ⟨k₀, -, hk₀⟩ := Finset.mem_image.mp hc₀s
  have hm₀_mem : m₀ ∈ hitMsgs :=
    Finset.mem_image.mpr ⟨k₀, Finset.mem_univ _, by rw [← hk₀, hdec k₀ m₀]⟩
  have hm₁_ne : m₁ ≠ m₀ := fun heq => hm₁_not (heq ▸ hm₀_mem)
  have hzero : ∀ k, enc k m₁ ≠ c₀ := fun k heq =>
    hm₁_not (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, by rw [← heq, hdec k m₁]⟩)
  refine ⟨m₁, c₀, hm₁_ne, hzero, fun hvalid => ?_⟩
  rw [advantage_oneTimeExperiment_keyShortageDistinguisher enc dec sampleKey valid hvalid hzero,
    ← ciphertextDist_ofPure]
  exact hc₀mass

/-- Quantitative key-shortage impossibility extending Shannon's key-count argument
([Shannon 1949, §10, pp. 680–681][Shannon1949Secrecy]): when `|K n| < |M n|`, `valid n m₀ m₁ = true`
holds for every `m₁ ≠ m₀`, and `Within n r` admits every point-testing family obtained by inserting
`keyShortageDistinguisher m₀ m₁ c₀` at rank `n` (over a fallback family `base`), no concrete
`Game.IndistinguishableWithin` bound with `ε n r < |K n|⁻¹` can hold. -/
theorem not_keyShortage_indistinguishableWithin_lt
    {K M C : ℕ → Type} {Resource : Type*}
    [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)]
    [∀ n, Fintype (M n)] [∀ n, DecidableEq (C n)]
    (enc : ∀ n, K n → M n → C n) (dec : ∀ n, K n → C n → M n)
    (hdec : ∀ n k, Function.LeftInverse (dec n k) (enc n k))
    (sampleKey : ∀ n, ProbComp (K n))
    (valid : ∀ n, M n → M n → Bool)
    (Within : ℕ → Resource →
      (∀ n, TwoStage Unit (MessagePair (M n)) (C n) Bool Unit) → Prop)
    (ε : ℕ → Resource → ℝ≥0) (n : ℕ) (r : Resource)
    (hcard : Fintype.card (K n) < Fintype.card (M n))
    (m₀ : M n)
    (base : ∀ k, TwoStage Unit (MessagePair (M k)) (C k) Bool Unit)
    (hvalid : ∀ m₁, m₁ ≠ m₀ → valid n m₀ m₁ = true)
    (hw : ∀ m₁ c₀, Within n r fun k =>
      if hkn : k = n then hkn ▸ keyShortageDistinguisher m₀ m₁ c₀ else base k)
    (hε : ε n r < (Fintype.card (K n) : ℝ≥0)⁻¹) :
    ¬ Game.IndistinguishableWithin
      (oneTimeCipherGame (fun k => Cipher.ofPure (enc k) (dec k)) sampleKey valid false)
      (oneTimeCipherGame (fun k => Cipher.ofPure (enc k) (dec k)) sampleKey valid true)
      Within ε := by
  intro hind
  obtain ⟨m₁, c₀, hm₁_ne, _, hadv_ge⟩ := exists_keyShortageDistinguisher_advantage_ge
    (enc n) (dec n) (hdec n) hcard (sampleKey n) (valid n) m₀
  let A : ∀ k, TwoStage Unit (MessagePair (M k)) (C k) Bool Unit :=
    fun k => if hkn : k = n then hkn ▸ keyShortageDistinguisher m₀ m₁ c₀ else base k
  have hAn : A n = keyShortageDistinguisher m₀ m₁ c₀ := by simp [A]
  have hle :
      Experiment.advantage
        ((Cipher.ofPure (enc n) (dec n)).oneTimeExperiment (sampleKey n) (valid n)
          (keyShortageDistinguisher m₀ m₁ c₀) false)
        ((Cipher.ofPure (enc n) (dec n)).oneTimeExperiment (sampleKey n) (valid n)
          (keyShortageDistinguisher m₀ m₁ c₀) true) ≤
      ε n r := by
    simpa [oneTimeCipherGame, Experiment.advantage, hAn] using hind n r A (hw m₁ c₀)
  exact absurd ((hadv_ge (hvalid m₁ hm₁_ne)).trans hle |>.trans_lt hε) (lt_irrefl _)

end KeyShortage

end Cslib.Crypto.Protocols.PerfectSecrecy
