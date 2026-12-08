/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PedersenCommitment
public import CslibFrontier.Crypto.Computational.PedersenCommitment.ProbComp
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Game.FourHop
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PPT

/-!
# Concrete hiding bounds, hiding sharpness, and converse binding reduction for Pedersen commitments

Concrete `Game.IndistinguishableWithin` bounds, matching statistical-hiding sharpness attacks, and
the converse discrete-logarithm-to-binding reduction for Pedersen commitments over a
`PrimeOrderGroupFamily` (`CslibFrontier.Crypto.Computational.PedersenCommitment` and
`CslibFrontier.Crypto.Computational.PedersenCommitment.ProbComp`, `#4088`):

* **Statistical hiding bounds (`Game.IndistinguishableWithin`)**:
  `indistinguishableWithin_pedersenHidingProbForKey` (`2 / 2 ^ n` at any fixed non-identity key
  `h ≠ 0`) and `indistinguishableWithin_pedersenHidingProbGame` (`1 / m n + 4 / 2 ^ n` when every
  group supported by `setup n` has order at least `m n > 0`), quantified over arbitrary
  `{Resource : Type*} (Within : ℕ → Resource → Encryption.WordAdversary → Prop)`. Both commitments
  and keys use bounded fair-coin sampling (`pedersenCommitProb`, `pedersenKeyDistProb`).
* **Hiding sharpness and `1 / m` tightness (`pedersenZeroKeyHidingAdversary`)**:
  a uniform strict-PPT `Encryption.WordAdversary` (`isPPT_pedersenZeroKeyHidingAdversary`) that
  achieves distinguishing advantage `1` at key `h = 0` even under fair-coin commitment sampling
  (`advantage_pedersenHidingProbForKey_zero_eq_one`, proving `h ≠ 0` is sharp), and advantage at
  least `(M : ℝ≥0)⁻¹ - 4 / 2 ^ n` in `pedersenHidingProbGame` whenever every supported group has
  order at most `M` (`inv_sub_le_advantage_pedersenHidingProbGame`, proving the `1 / m` key-zero
  term is tight).
* **Converse word-level binding reduction (`pedersenEquivocatorOfDL`)**:
  paired with `pedersenToDLAdversary`, maps any discrete-logarithm solver into a Pedersen binding
  adversary preserving uniform strict PPT whenever the group description decoder is polynomial-time
  (`isPPTOn_pedersenEquivocatorOfDL`), witnessing word-level concrete equivalence under
  `pedersenKeyDistProb`: `discreteLogGame` success probability is at most `bindingGame` success
  probability plus `(m : ℝ≥0)⁻¹ + 1 / 2 ^ n`
  (`succProbability_discreteLogGame_le_bindingGame_pedersenKeyDistProb_add`).

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.pedersenZeroKeyHidingAdversary`: uniform strict-PPT
  zero-key hiding distinguisher testing `c ≠ dropDelimited state` for challenge `(0, 1)`.
* `Cslib.Crypto.PrimeOrderGroupFamily.pedersenEquivocatorOfDL`: word-level discrete-logarithm to
  Pedersen binding adversary outputting `(h, (0, 1), (α mod q, 0))`.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.indistinguishableWithin_pedersenHidingProbForKey`,
  `Cslib.Crypto.PrimeOrderGroupFamily.indistinguishableWithin_pedersenHidingProbGame`:
  generalized unconditional concrete statistical hiding bounds under bounded fair-coin sampling.
* `Cslib.Crypto.PrimeOrderGroupFamily.isPPT_pedersenZeroKeyHidingAdversary`,
  `Cslib.Crypto.PrimeOrderGroupFamily.advantage_pedersenHidingProbForKey_zero_eq_one`,
  `Cslib.Crypto.PrimeOrderGroupFamily.inv_sub_le_advantage_pedersenHidingProbGame`:
  strict-PPT hiding attack breaking `h = 0` with advantage `1` and matching `(M : ℝ≥0)⁻¹` game
  advantage.
* `Cslib.Crypto.PrimeOrderGroupFamily.isPPTOn_pedersenEquivocatorOfDL`,
  `PrimeOrderGroupFamily.succProbability_discreteLogGame_le_bindingGame_pedersenKeyDistProb_add`:
  strict-PPT preservation and converse `discreteLogGame ≤ bindingGame + 1 / m + 1 / 2 ^ n`
  reduction under fair-coin key sampling `pedersenKeyDistProb`.

## References

* [T. P. Pedersen, *Non-Interactive and Information-Theoretic Secure Verifiable Secret
  Sharing*][Pedersen1991], Section 3, Theorem 3.1.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 10.6.1 (Theorem 10.4, pp. 414–415) and Exercise 20.5.
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

variable (F : PrimeOrderGroupFamily)

/-! ### Statistical hiding: unconditional concrete `Game.IndistinguishableWithin` -/

/-- **Concrete `2 / 2 ^ n` hiding at a fixed non-identity key under `pedersenHidingProbForKey`**:
when commitment randomness uses bounded fair-coin sampling (`pedersenCommitProb`), every
(even computationally unbounded) adversary satisfying `Within` has advantage at most `2 / 2 ^ n`. -/
theorem indistinguishableWithin_pedersenHidingProbForKey
    {Resource : Type*} (Within : ℕ → Resource → Encryption.WordAdversary → Prop)
    (d : F.Desc) {h : F.Carrier d} (hh : h ≠ 0) :
    Game.IndistinguishableWithin
      (fun adversary n => F.pedersenHidingProbForKey ⟨d, h⟩ adversary false n)
      (fun adversary n => F.pedersenHidingProbForKey ⟨d, h⟩ adversary true n)
      Within (fun n _ => 2 / 2 ^ n) :=
  fun n _ adversary _ => F.advantage_pedersenHidingProbForKey_le_of_ne_zero d hh adversary n

/-- **Concrete `1 / m + 4 / 2 ^ n` hiding bound for `pedersenHidingProbGame`**: when both key
generation and commitment randomness use bounded fair-coin sampling, every (even computationally
unbounded) adversary satisfying `Within` has advantage at most `1 / m n + 4 / 2 ^ n`. -/
theorem indistinguishableWithin_pedersenHidingProbGame
    {Resource : Type*} (Within : ℕ → Resource → Encryption.WordAdversary → Prop)
    (setup : ℕ → PMF F.Desc) {m : ℕ → ℕ}
    (hm0 : ∀ n, 0 < m n) (hm : ∀ n, ∀ d ∈ (setup n).support, m n ≤ F.order d) :
    Game.IndistinguishableWithin
      (fun adversary n => F.pedersenHidingProbGame setup adversary false n)
      (fun adversary n => F.pedersenHidingProbGame setup adversary true n)
      Within (fun n _ => 1 / m n + 4 / 2 ^ n) :=
  fun n _ adversary _ =>
    F.advantage_pedersenHidingProbGame_le setup adversary n (m n) (hm0 n) (hm n)

/-! ### Sharpness and `1 / m` tightness of fair-coin statistical hiding -/

/-- Uniform zero-key hiding distinguisher: saves the encoded public key word `pkWord`, requests
challenge messages `([] = 0, [true] = 1)`, and outputs `decide (commitment ≠ dropDelimited state)`.
When the key element is `0`, `0` always commits to `encode d 0 = dropDelimited pkWord` while `1`
commits to `encode d (generator d) ≠ encode d 0`. -/
@[expose] def pedersenZeroKeyHidingAdversary : Encryption.WordAdversary where
  choose _ pkWord := pure (([], [true]), pkWord)
  guess _ state commitment := pure (decide (commitment ≠ dropDelimited state))

/-- `pedersenZeroKeyHidingAdversary` is uniform strict PPT. -/
theorem isPPT_pedersenZeroKeyHidingAdversary : pedersenZeroKeyHidingAdversary.IsPPT := by
  refine ⟨?_, ?_⟩
  · unfold pedersenZeroKeyHidingAdversary
    ppt
  · unfold pedersenZeroKeyHidingAdversary
    dsimp only
    have hdrop : ComputableInPolyTime dropDelimited encBits encBits :=
      ComputableInPolyTime.dropDelimited
    ppt

private theorem pedersenHidingForKey_zeroKeyAdversary_zero (d : F.Desc) (bit : Bool) (n : ℕ) :
    F.pedersenScheme.hidingForKey ⟨d, 0⟩ pedersenZeroKeyHidingAdversary bit n = PMF.pure bit := by
  have hv0 : F.ValidPedersenMessage d [] := ⟨(F.prime_order d).pos, rfl⟩
  have hv1 : F.ValidPedersenMessage d [true] := ⟨(F.prime_order d).one_lt, rfl⟩
  have h0b : ofBits [] = 0 := rfl
  have h1b : ofBits [true] = 1 := rfl
  have hne : F.encode d (F.generator d) ≠ F.encode d 0 :=
    (F.encode_injective d).ne (F.generator_ne_zero d)
  simp only [CommitmentScheme.hidingForKey, pedersenZeroKeyHidingAdversary, ProbComp.eval_pure,
    PMF.monad_bind_eq_bind, PMF.pure_bind, pedersenScheme, pedersenCommitPairLaw, PMF.bind_map,
    Function.comp_def]
  cases bit
  · simp [pedersenCommit, h0b, PMF.bind_const]
  · simp [hv0, hv1, pedersenCommit, h1b, hne, PMF.bind_const]

/-- **Fixed-key hiding sharpness (`h ≠ 0` is necessary even for fair-coin commitments)**: at the
identity key `h = 0`, `pedersenZeroKeyHidingAdversary` achieves distinguishing advantage `1` in
`pedersenHidingProbForKey` for every group description `d` and accuracy parameter `n`. -/
theorem advantage_pedersenHidingProbForKey_zero_eq_one (d : F.Desc) (n : ℕ) :
    Game.advantage
      (F.pedersenHidingProbForKey ⟨d, 0⟩ pedersenZeroKeyHidingAdversary false n)
      (F.pedersenHidingProbForKey ⟨d, 0⟩ pedersenZeroKeyHidingAdversary true n) = 1 := by
  have hv0 : F.validPedersenMessageBool d [] = true :=
    (F.validPedersenMessageBool_eq_true_iff d _).mpr ⟨(F.prime_order d).pos, rfl⟩
  have hv1 : F.validPedersenMessageBool d [true] = true :=
    (F.validPedersenMessageBool_eq_true_iff d _).mpr ⟨(F.prime_order d).one_lt, rfl⟩
  have hne : F.encode d (F.generator d) ≠ F.encode d 0 :=
    (F.encode_injective d).ne (F.generator_ne_zero d)
  have h0 : (ofBits [] : ZMod (F.order d)) = 0 := by simp [show ofBits [] = 0 from rfl]
  have h1 : (ofBits [true] : ZMod (F.order d)) = 1 := by simp [show ofBits [true] = 1 from rfl]
  have hrun (bit : Bool) :
      F.pedersenHidingProbForKey ⟨d, 0⟩ pedersenZeroKeyHidingAdversary bit n = PMF.pure bit := by
    simp only [pedersenHidingProbForKey, pedersenZeroKeyHidingAdversary, ProbComp.eval_pure,
      PMF.monad_bind_eq_bind, PMF.pure_bind, hv0, hv1, pedersenScheme_encodeKey, encProd_apply,
      encBits_apply, dropDelimited_delimit_append, eval_pedersenCommitProb, PMF.bind_map,
      Function.comp_def]
    cases bit <;>
      simp [pedersenCommit, h0, h1, hne, PMF.bind_const]
  rw [hrun false, hrun true]
  simp [Game.advantage, Game.succProbability]

private theorem advantage_pedersenHidingProbGame_zeroKey_le (setup : ℕ → PMF F.Desc)
    (bit : Bool) (n : ℕ) :
    Game.advantage (F.pedersenHidingProbGame setup pedersenZeroKeyHidingAdversary bit n)
      (F.pedersenScheme.hidingGame (F.pedersenKeyDist setup)
        pedersenZeroKeyHidingAdversary bit n) ≤ 2 / 2 ^ n := by
  have hkey :
      Game.advantage (F.pedersenHidingProbGame setup pedersenZeroKeyHidingAdversary bit n)
        ((F.pedersenKeyDist setup n).bind fun key =>
          F.pedersenHidingProbForKey key pedersenZeroKeyHidingAdversary bit n) ≤ 1 / 2 ^ n := by
    unfold pedersenHidingProbGame
    simp only [PMF.monad_bind_eq_bind]
    exact F.advantage_bind_pedersenKeyDistProb_le setup n _
  have hcom :
      Game.advantage
        ((F.pedersenKeyDist setup n).bind fun key =>
          F.pedersenHidingProbForKey key pedersenZeroKeyHidingAdversary bit n)
        (F.pedersenScheme.hidingGame (F.pedersenKeyDist setup)
          pedersenZeroKeyHidingAdversary bit n) ≤ 1 / 2 ^ n := by
    refine Game.advantage_bind_le_nnreal _ _ _ fun key => ?_
    have hv0 : F.validPedersenMessageBool key.desc [] = true :=
      (F.validPedersenMessageBool_eq_true_iff key.desc _).mpr
        ⟨(F.prime_order key.desc).pos, rfl⟩
    have hv1 : F.validPedersenMessageBool key.desc [true] = true :=
      (F.validPedersenMessageBool_eq_true_iff key.desc _).mpr
        ⟨(F.prime_order key.desc).one_lt, rfl⟩
    have hv0' : F.pedersenScheme.ValidMessage key [] := ⟨(F.prime_order key.desc).pos, rfl⟩
    have hv1' : F.pedersenScheme.ValidMessage key [true] :=
      ⟨(F.prime_order key.desc).one_lt, rfl⟩
    simp only [pedersenHidingProbForKey, CommitmentScheme.hidingForKey,
      pedersenZeroKeyHidingAdversary, ProbComp.eval_pure, PMF.monad_bind_eq_bind, PMF.pure_bind,
      hv0, hv1, hv0', hv1', Bool.and_true, and_true]
    exact F.advantage_bind_pedersenCommitProb_le n key (if bit = true then [true] else [])
      fun ⟨c, _⟩ =>
        ProbComp.eval (pure (decide (c ≠ dropDelimited (F.pedersenScheme.encodeKey key))))
  exact ((Game.advantage_triangle _ _ _).trans (add_le_add hkey hcom)).trans_eq (by ring)

private theorem advantage_hidingGame_zeroKey_ge_inv (setup : ℕ → PMF F.Desc) {n M : ℕ}
    (hM : ∀ d ∈ (setup n).support, F.order d ≤ M) :
    (M : ℝ≥0)⁻¹ ≤
      Game.advantage
        (F.pedersenScheme.hidingGame (F.pedersenKeyDist setup) pedersenZeroKeyHidingAdversary
          false n)
        (F.pedersenScheme.hidingGame (F.pedersenKeyDist setup) pedersenZeroKeyHidingAdversary
          true n) := by
  classical
  rcases (setup n).support_nonempty with ⟨d₀, hd₀⟩
  have hM0 : 0 < M := lt_of_lt_of_le (F.prime_order d₀).pos (hM d₀ hd₀)
  let H0 :=
    F.pedersenScheme.hidingGame (F.pedersenKeyDist setup) pedersenZeroKeyHidingAdversary false n
  let H1 :=
    F.pedersenScheme.hidingGame (F.pedersenKeyDist setup) pedersenZeroKeyHidingAdversary true n
  have hinv : (M : ℝ≥0∞)⁻¹ ≤ ((setup n).bind fun d =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
        PMF.pure (decide (α = 0))) true := by
    refine Probability.PMF.le_bind_apply_on_support _ fun d hd => ?_
    simp only [PMF.bind_apply]
    rw [tsum_eq_single (0 : ZMod (F.order d)) fun α hα => by simp [hα]]
    simpa [PMF.uniformOfFintype_apply, ZMod.card] using
      ENNReal.inv_le_inv.mpr (Nat.cast_le.mpr (hM d hd))
  have hadd_tsum : ∀ {α : Type} (μ : PMF α) (f g h : α → ℝ≥0∞),
      (∀ a, f a + g a ≤ h a) → (∑' a, μ a * f a) + (∑' a, μ a * g a) ≤ ∑' a, μ a * h a := by
    intro α μ f g h ha
    rw [← tsum_add]
    exact tsum_le_tsum fun a => by
      rw [← mul_add (μ a) (f a) (g a)]
      gcongr
      exact ha a
  have hdiff : (M : ℝ≥0∞)⁻¹ + H0 true ≤ H1 true := by
    refine (add_le_add hinv le_rfl).trans ?_
    simp only [H0, H1, CommitmentScheme.hidingGame, pedersenKeyDist, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind, PMF.bind_apply]
    refine hadd_tsum (setup n) _ _ _ fun d =>
      hadd_tsum (PMF.uniformOfFintype (ZMod (F.order d))) _ _ _ fun α => ?_
    by_cases hα : α = 0
    · simp [hα, F.pedersenHidingForKey_zeroKeyAdversary_zero]
    · have hh : α • F.generator d ≠ 0 := by
        simpa only [zero_smul] using (F.smul_generator_injective d).ne hα
      simp [hα, F.pedersenHidingForKey_eq_of_ne_zero d hh _ false true n]
  have hcoeff : (M : ℝ≥0)⁻¹ + H0.succProbability ≤ H1.succProbability := by
    have he := ENNReal.toNNReal_mono (PMF.apply_ne_top _ _) hdiff
    rw [ENNReal.toNNReal_add (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hM0.ne'))
        (PMF.apply_ne_top _ _),
      ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast] at he
    simpa [Game.succProbability] using he
  have hge : H1.succProbability ≤ Game.advantage H0 H1 + H0.succProbability := by
    simpa [Game.advantage_comm, add_comm] using
      Game.succProbability_le_add_of_advantage_le (g₀ := H1) (g₁ := H0) le_rfl
  exact le_of_add_le_add_right (hcoeff.trans hge)

/-- **`1 / m` hiding tightness**: whenever every group in `(setup n).support` has order at most
`M`, the uniform strict-PPT distinguisher `pedersenZeroKeyHidingAdversary` achieves hiding
advantage at least `(M : ℝ≥0)⁻¹ - 4 / 2 ^ n` in `pedersenHidingProbGame`. Combined with
`indistinguishableWithin_pedersenHidingProbGame`, this proves the `1 / m` term cannot be
improved. -/
theorem inv_sub_le_advantage_pedersenHidingProbGame (setup : ℕ → PMF F.Desc) {n M : ℕ}
    (hM : ∀ d ∈ (setup n).support, F.order d ≤ M) :
    (M : ℝ≥0)⁻¹ - 4 / 2 ^ n ≤
      Game.advantage
        (F.pedersenHidingProbGame setup pedersenZeroKeyHidingAdversary false n)
        (F.pedersenHidingProbGame setup pedersenZeroKeyHidingAdversary true n) := by
  rw [tsub_le_iff_right]
  refine (F.advantage_hidingGame_zeroKey_ge_inv setup hM).trans ?_
  calc Game.advantage
        (F.pedersenScheme.hidingGame (F.pedersenKeyDist setup) pedersenZeroKeyHidingAdversary
          false n)
        (F.pedersenScheme.hidingGame (F.pedersenKeyDist setup) pedersenZeroKeyHidingAdversary
          true n)
      ≤ 2 / 2 ^ n +
          Game.advantage
            (F.pedersenHidingProbGame setup pedersenZeroKeyHidingAdversary false n)
            (F.pedersenHidingProbGame setup pedersenZeroKeyHidingAdversary true n) +
          2 / 2 ^ n :=
        Game.advantage_four_hop_le
          ((Game.advantage_comm _ _).trans_le
            (F.advantage_pedersenHidingProbGame_zeroKey_le setup false n))
          ((Game.advantage_comm _ _).trans_le
            (F.advantage_pedersenHidingProbGame_zeroKey_le setup true n))
    _ = Game.advantage
          (F.pedersenHidingProbGame setup pedersenZeroKeyHidingAdversary false n)
          (F.pedersenHidingProbGame setup pedersenZeroKeyHidingAdversary true n) + 4 / 2 ^ n := by
        ring

/-! ### Converse word-level binding reduction from discrete logarithms -/

/-- Turn a word-level discrete-logarithm solver into a Pedersen binding adversary using group
description decoder `decodeDesc`. Given encoded public key word `encodeKey ⟨d, h⟩`, it runs
`αWord ← dlSolver n (decodeDesc (undelimit keyWord), dropDelimited keyWord)` and outputs two
openings of `c = hWord`: `(0, 1)` (`0 • g + 1 • h = h`) and `(ofBits αWord % F.order d, 0)`
(`α • g + 0 • h = h`). Whenever `α ≠ 0` and `dlSolver` recovers `α`, the two openings are a valid
`pedersenScheme` binding collision. -/
@[expose] def pedersenEquivocatorOfDL (decodeDesc : List Bool → F.Desc)
    (dlSolver : ℕ → F.Desc × List Bool → ProbComp (List Bool))
    (n : ℕ) (keyWord : List Bool) :
    ProbComp (List Bool × (List Bool × List Bool) × (List Bool × List Bool)) := do
  let d := decodeDesc (undelimit keyWord)
  let hWord := dropDelimited keyWord
  let αWord ← dlSolver n (d, hWord)
  return (hWord, ([], [true]), ((ofBits αWord % F.order d).bits, []))

/-- `pedersenEquivocatorOfDL` preserves uniform strict PPT whenever `decodeDesc` is computable in
polynomial time and `dlSolver` is uniform strict PPT. -/
theorem isPPTOn_pedersenEquivocatorOfDL
    {decodeDesc : List Bool → F.Desc}
    (hdec : ComputableInPolyTime decodeDesc encBits F.encDesc)
    {dlSolver : ℕ → F.Desc × List Bool → ProbComp (List Bool)}
    (hDL : IsPPTOn (encProd encUnary (encProd F.encDesc encBits)) encBits
      (fun input => dlSolver input.1 input.2)) :
    IsPPTOn (encProd encUnary encBits)
      (encProd encBits (encProd (encProd encBits encBits) (encProd encBits encBits)))
      (fun input => F.pedersenEquivocatorOfDL decodeDesc dlSolver input.1 input.2) := by
  have hund : ComputableInPolyTime undelimit encBits encBits := ComputableInPolyTime.undelimit
  have hdrop : ComputableInPolyTime dropDelimited encBits encBits :=
    ComputableInPolyTime.dropDelimited
  have horder := F.computableInPolyTime_order
  have hprep : ComputableInPolyTime
      (fun input : ℕ × List Bool =>
        (input.1, decodeDesc (undelimit input.2), dropDelimited input.2))
      (encProd encUnary encBits) (encProd encUnary (encProd F.encDesc encBits)) := by
    polytime
  have hpost1 : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool => dropDelimited p.1.2)
      (encProd (encProd encUnary encBits) encBits) encBits := by
    have hsub : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.1.2)
        (encProd (encProd encUnary encBits) encBits) encBits := by polytime
    exact hdrop.comp hsub
  have hpost2 : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool =>
        (ofBits p.2 % F.order (decodeDesc (undelimit p.1.2))).bits)
      (encProd (encProd encUnary encBits) encBits) encBits := by
    have hsub1 : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => undelimit p.1.2)
        (encProd (encProd encUnary encBits) encBits) encBits :=
      hund.comp (by polytime)
    have hord : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × List Bool => F.order (decodeDesc (undelimit p.1.2)))
        (encProd (encProd encUnary encBits) encBits) encNat :=
      horder.comp (hdec.comp hsub1)
    simpa only [encNat_apply] using
      (ComputableInPolyTime.binary_mod' (by polytime) hord).encoding_comp
  have hpost : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool =>
        (dropDelimited p.1.2, (([], [true]),
          ((ofBits p.2 % F.order (decodeDesc (undelimit p.1.2))).bits, []))))
      (encProd (encProd encUnary encBits) encBits)
      (encProd encBits (encProd (encProd encBits encBits) (encProd encBits encBits))) := by
    polytime
  unfold pedersenEquivocatorOfDL
  exact (hDL.preprocess hprep).bind_with hpost.isPPTOn

private theorem isBindingCollision_pedersenEquivocatorOfDL (d : F.Desc)
    {α : ZMod (F.order d)} (hα : α ≠ 0) {αWord : List Bool}
    (hwin : (ofBits αWord : ZMod (F.order d)) = α) :
    F.pedersenScheme.isBindingCollision ⟨d, α • F.generator d⟩
      (F.encode d (α • F.generator d), ([], [true]),
        ((ofBits αWord % F.order d).bits, [])) = true := by
  have hklt : ofBits αWord % F.order d < F.order d := Nat.mod_lt _ (F.prime_order d).pos
  have hkcast : ((ofBits αWord % F.order d : ℕ) : ZMod (F.order d)) = α := by
    simpa [ZMod.natCast_mod] using hwin
  have hkne : (ofBits αWord % F.order d).bits ≠ [] := by
    intro he
    have h0 : ofBits αWord % F.order d = 0 := by
      rw [← ofBits_bits (ofBits αWord % F.order d), he]
      rfl
    rw [h0, Nat.cast_zero] at hkcast
    exact hα hkcast.symm
  have hv0 : F.pedersenVerify d (α • F.generator d) []
      (F.encode d (α • F.generator d)) [true] = true := by
    simp [pedersenVerify, pedersenCommit, show ofBits [] = 0 from rfl,
      show ofBits [true] = 1 from rfl, (F.prime_order d).pos]
  have hv1 : F.pedersenVerify d (α • F.generator d) (ofBits αWord % F.order d).bits
      (F.encode d (α • F.generator d)) [] = true := by
    simp [pedersenVerify, pedersenCommit, show ofBits [] = 0 from rfl, hklt, ofBits_bits, hkcast]
  simp [CommitmentScheme.isBindingCollision, pedersenScheme, hkne.symm, hv0, hv1]

/-- **Converse word-level binding reduction under `pedersenKeyDistProb`**: whenever every group in
`(setup n).support` has order at least `m > 0` and `decodeDesc` inverts `F.encDesc` on
`(setup n).support`, any discrete-logarithm solver succeeds in `discreteLogGame setup dlSolver n`
with probability at most the binding success probability of
`pedersenEquivocatorOfDL decodeDesc dlSolver` under fair-coin keys `pedersenKeyDistProb setup` plus
`(m : ℝ≥0)⁻¹ + 1 / 2 ^ n`. Paired with
`succProbability_pedersenBindingGame_pedersenKeyDistProb_le`, this characterizes Pedersen binding
under `pedersenKeyDistProb` concretely up to `1 / m + 1 / 2 ^ n`. -/
theorem succProbability_discreteLogGame_le_bindingGame_pedersenKeyDistProb_add
    (decodeDesc : List Bool → F.Desc)
    (setup : ℕ → PMF F.Desc)
    (dlSolver : ℕ → F.Desc × List Bool → ProbComp (List Bool))
    {n m : ℕ} (hm0 : 0 < m)
    (hm : ∀ d ∈ (setup n).support, m ≤ F.order d)
    (hdec : ∀ d ∈ (setup n).support, decodeDesc (F.encDesc d) = d) :
    Game.succProbability (F.discreteLogGame setup dlSolver n) ≤
      Game.succProbability
        (F.pedersenScheme.bindingGame (F.pedersenKeyDistProb setup)
          (F.pedersenEquivocatorOfDL decodeDesc dlSolver) n) +
        (m : ℝ≥0)⁻¹ + 1 / 2 ^ n := by
  classical
  let Gideal := F.pedersenScheme.bindingGame (F.pedersenKeyDist setup)
    (F.pedersenEquivocatorOfDL decodeDesc dlSolver) n
  let Gprob := F.pedersenScheme.bindingGame (F.pedersenKeyDistProb setup)
    (F.pedersenEquivocatorOfDL decodeDesc dlSolver) n
  have hprob : Game.succProbability Gideal ≤ Game.succProbability Gprob + 1 / 2 ^ n := by
    refine Game.succProbability_le_add_of_advantage_le ?_
    rw [Game.advantage_comm]
    exact F.advantage_bind_pedersenKeyDistProb_le setup n _
  have hzero :
      ((setup n).bind fun d => (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
        PMF.pure (decide (α = 0))) true ≤ (m : ℝ≥0∞)⁻¹ := by
    refine Probability.PMF.bind_apply_le_on_support _ fun d hd => ?_
    simp only [PMF.bind_apply]
    rw [tsum_eq_single (0 : ZMod (F.order d)) fun α hα => by simp [hα]]
    simpa [PMF.uniformOfFintype_apply, ZMod.card] using
      ENNReal.inv_le_inv.mpr (Nat.cast_le.mpr (hm d hd))
  have hdl : (F.discreteLogGame setup dlSolver n) true ≤
      Gideal true + ((setup n).bind fun d => (PMF.uniformOfFintype (ZMod (F.order d))).bind
        fun α => PMF.pure (decide (α = 0))) true := by
    simp only [discreteLogGame, Gideal, CommitmentScheme.bindingGame, pedersenKeyDist,
      pedersenEquivocatorOfDL, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, pedersenScheme_encodeKey, encProd_apply,
      encBits_apply, undelimit_delimit_append, dropDelimited_delimit_append]
    refine Probability.PMF.bind_apply_le_add_on_support (setup n) true fun d hd => ?_
    simp only [hdec d hd]
    refine Probability.PMF.bind_apply_le_add_on_support _ true fun α _ => ?_
    by_cases hα : α = 0
    · simp only [hα, decide_true, PMF.pure_apply, ↓reduceIte]
      exact le_add_of_le_right (PMF.coe_le_one _ _)
    · refine le_add_of_le_left
        (Probability.PMF.bind_apply_mono_on_support _ true fun αWord _ => ?_)
      by_cases hwin : (ofBits αWord : ZMod (F.order d)) = α
      · simp [hwin, F.isBindingCollision_pedersenEquivocatorOfDL d hα hwin]
      · simp [hwin]
  have hideal : Game.succProbability (F.discreteLogGame setup dlSolver n) ≤
      Game.succProbability Gideal + (m : ℝ≥0)⁻¹ := by
    have he := ENNReal.toNNReal_mono
      (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _,
        ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hm0.ne')⟩)
      (hdl.trans (add_le_add_right hzero _))
    rw [ENNReal.toNNReal_add (PMF.apply_ne_top _ _)
        (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hm0.ne')),
      ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast] at he
    simpa [Game.succProbability] using he
  exact (hideal.trans (add_le_add hprob le_rfl)).trans_eq (add_right_comm _ _ _)

end Cslib.Crypto.PrimeOrderGroupFamily
