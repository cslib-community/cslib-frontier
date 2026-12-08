/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.PseudorandomPermutation.Concrete
import CslibFrontier.Crypto.Computational.KeyExchange.Concrete
import CslibFrontier.Crypto.Protocols.BellareMicaliOT.Concrete
import CslibFrontier.Crypto.Protocols.BurmesterDesmedt.Concrete
import CslibFrontierTests.Crypto.PrimeFieldGroups
import Mathlib.Data.Fin.VecNotation

/-!
# Checked concrete security tests for PRP switching, DHKE–CDH, DH OT, and Burmester–Desmedt

Exercises concrete query-bounded PRP/PRF switching and birthday refutations, finite-control
`PolyControlBudget` DHKE–CDH bounds with an input-reading adversary, and Bellare–Micali /
Chou–Orlandi OT and Burmester–Desmedt advantage equalities and polymorphic refutations across:

* `CslibFrontier/Crypto/Computational/PseudorandomPermutation/Concrete.lean`
* `CslibFrontier/Crypto/Computational/KeyExchange/Concrete.lean`
* `CslibFrontier/Crypto/Protocols/BellareMicaliOT/Concrete.lean`
* `CslibFrontier/Crypto/Protocols/BurmesterDesmedt/Concrete.lean`
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcretePrpDhkeOt

open Cslib Cslib.Probability Cslib.Crypto
open Cslib.Crypto.PrimeOrderGroupFamily Cslib.Crypto.Protocols.BellareMicaliOT
open Cslib.Crypto.Protocols.BurmesterDesmedt Turing.MultiTapeTM
open CslibFrontierTests.Crypto.PrimeFieldGroups
open scoped NNReal

/-! ### 1. Concrete query-bounded PRP switching and birthday refutations -/

/-- `1`-query bidirectional distinguisher querying forward on `0^n` and returning its lead bit. -/
private def oneQueryParityPRP : StrongPRPDistinguisher := fun n _ => do
  let reply ← ProbOracleComp.query
    (spec := fun _ : Bool × List Bool => List Bool) (false, List.replicate n false)
  return reply.headD false

private theorem withinQueries_oneQueryParityPRP (n : ℕ) :
    Game.WithinQueries n 1 oneQueryParityPRP := by
  unfold Game.WithinQueries oneQueryParityPRP
  have hq : ProbOracleComp.IsQueryBounded
      (ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool)
        (false, List.replicate n false)) 1 :=
    ProbOracleComp.IsQueryBounded.query _
  exact (hq.bind (m := 0) fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by omega)

example (n : ℕ) :
    Game.advantage
      (ProbComp.eval (strongPRPIdealGame (fun _ => 128) oneQueryParityPRP n))
      (strongPRPForgetfulGame (fun _ => 128) oneQueryParityPRP n) ≤
        ((1 : ℕ).choose 2 : ℝ≥0) * ((2 : ℝ≥0) ^ 128)⁻¹ :=
  indistinguishableWithin_strongPRPIdealGame_forgetful_queries (fun _ => 128) n 1
    oneQueryParityPRP (withinQueries_oneQueryParityPRP n)

/-- `1`-query oracle distinguisher querying `0^n` and returning its leading bit. -/
private def oneQueryParityOracle : OracleDistinguisher := fun n _ => do
  let reply ← ProbOracleComp.query
    (spec := fun _ : Unit × List Bool => List Bool) ((), List.replicate n false)
  return reply.headD false

private theorem withinQueries_oneQueryParityOracle (n : ℕ) :
    Game.WithinQueries n 1 oneQueryParityOracle := by
  unfold Game.WithinQueries oneQueryParityOracle
  have hq : ProbOracleComp.IsQueryBounded
      (ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
        ((), List.replicate n false)) 1 :=
    ProbOracleComp.IsQueryBounded.query _
  exact (hq.bind (m := 0) fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by omega)

example (n : ℕ) :
    Game.advantage
      (ProbComp.eval (prpIdealGame (fun _ => 128) oneQueryParityOracle n))
      (ProbComp.eval (prfIdealGame (fun _ => 128) (fun _ => 128) oneQueryParityOracle n)) ≤
        ((1 : ℕ).choose 2 : ℝ≥0) * ((2 : ℝ≥0) ^ 128)⁻¹ :=
  indistinguishableWithin_prpIdealGame_prfIdealGame_queries (fun _ => 128) n 1
    oneQueryParityOracle (withinQueries_oneQueryParityOracle n)

/-- Concrete 4-bit identity cipher exercising concrete birthday lower-bound refutations. -/
private def fourBitIdCipher : BlockCipher where
  keyLen := id
  blockLen := fun _ => 4
  keyLen_polyTime := ComputableInPolyTime.id'
  blockLen_polyTime := ComputableInPolyTime.const 4
  encrypt _ _ block := block
  decrypt _ _ block := block
  encrypt_polyTime := ComputableInPolyTime.snd' (.snd _ _)
  decrypt_polyTime := ComputableInPolyTime.snd' (.snd _ _)
  length_encrypt _ _ _ _ hblock := hblock
  length_decrypt _ _ _ _ hblock := hblock
  decrypt_encrypt _ _ _ _ _ := rfl
  encrypt_decrypt _ _ _ _ _ := rfl

example :
    ¬ Game.IndistinguishableWithin
        (fun adversary n => ProbComp.eval (fourBitIdCipher.prpRealGame adversary n))
        (fun adversary n => ProbComp.eval
          (prfIdealGame fourBitIdCipher.blockLen fourBitIdCipher.blockLen adversary n))
        Game.WithinQueries
        fun _ _ => 1 / 3 := by
  have hw : Game.WithinQueries 0 16
      (wordBirthdayDistinguisher fourBitIdCipher.blockLen fun _ => 16) := by
    simpa [fourBitIdCipher, Game.WithinQueries] using
      isQueryBounded_wordBirthdayDistinguisher fourBitIdCipher.blockLen (fun _ => 16) 0 []
  exact Game.IndistinguishableWithin.not_of_lt 0 16
    (wordBirthdayDistinguisher fourBitIdCipher.blockLen fun _ => 16) hw
    (lt_of_lt_of_le (by norm_num)
      (half_le_advantage_wordBirthdayDistinguisher fourBitIdCipher (fun _ => 16)
        (n := 0) (by decide) (by decide)))

example :
    ∃ T : ℕ → ℕ → ℕ,
      PolyBounded (fun p : ℕ × ℕ => p.1 + p.2) (Function.uncurry T) ∧
      ∀ {ε : ℕ → ℕ × ℕ → ℝ≥0},
        ε 0 (T 0 0, 16) < 1 / 2 →
        ¬ Game.IndistinguishableWithin
            (fun adversary n => ProbComp.eval (fourBitIdCipher.prpRealGame adversary n))
            (fun adversary n => ProbComp.eval
              (prfIdealGame fourBitIdCipher.blockLen fourBitIdCipher.blockLen adversary n))
            (Game.WithinTimeAndQueries encBool) ε := by
  obtain ⟨T, hpoly, href⟩ :=
    not_indistinguishableWithin_prpRealGame_prfIdealGame_half fourBitIdCipher (fun _ => 16)
      (ComputableInPolyTime.const 16)
  exact ⟨T, hpoly, fun hε => href 0 (by decide) (by decide) hε⟩

example :
    ∃ T : ℕ → ℕ → ℕ,
      PolyBounded (fun p : ℕ × ℕ => p.1 + p.2) (Function.uncurry T) ∧
      ¬ Game.IndistinguishableWithin
          (fun adversary n =>
            ProbComp.eval (prfRealGame fourBitIdCipher.blockLen
              (fun k x => fourBitIdCipher.encrypt k.length k x) adversary n))
          (fun adversary n => ProbComp.eval
            (prfIdealGame fourBitIdCipher.blockLen fourBitIdCipher.blockLen adversary n))
          (Game.WithinTimeAndQueries encBool)
          fun _ _ => 1 / 3 := by
  obtain ⟨T, hpoly, href⟩ :=
    not_indistinguishableWithin_prfRealGame_of_birthday fourBitIdCipher rfl (fun _ => 16)
      (ComputableInPolyTime.const 16)
  refine ⟨T, hpoly, href 0 ?_⟩
  norm_num [fourBitIdCipher]

/-! ### 2. Input-reading finite-control witness, concrete refutation, and DHKE transfer -/

/-- Input-reading finite-control CDH adversary echoing the left public element `gX`. -/
private def leftPublicCDH (F : PrimeOrderGroupFamily) : F.CDHAdversary :=
  fun _ _ gX _ => pure gX

private theorem isPPT_leftPublicCDH (F : PrimeOrderGroupFamily) : (leftPublicCDH F).IsPPT :=
  (F.encCDHInput_leftPublic_polyTime .id').isPPTOn.congr fun x => by
    simp [leftPublicCDH, ProbComp.eval_pure]

private def prime7 : PrimeDesc := ⟨7, by decide⟩

/-- Distinct inputs yield distinct output distributions under `leftPublicCDH`. -/
example :
    ProbComp.eval (leftPublicCDH primeFields 0 prime7 (1 : ZMod 7) (0 : ZMod 7)) ≠
      ProbComp.eval (leftPublicCDH primeFields 0 prime7 (2 : ZMod 7) (0 : ZMod 7)) := by
  intro h
  dsimp only [leftPublicCDH] at h
  change ProbComp.eval (pure (1 : ZMod 7)) = ProbComp.eval (pure (2 : ZMod 7)) at h
  rw [ProbComp.eval_pure, ProbComp.eval_pure] at h
  have h1 := congrArg (fun p : PMF (ZMod 7) => p 1) h
  have hne : (1 : ZMod 7) ≠ 2 := by decide
  simp [PMF.pure_apply, hne] at h1

/-- Positive finite-control witness (`PolyControlBudget`): `leftPublicCDH` and its converted key
guesser satisfy `WithinCDHPolyTime` and `WithinDHKeyGuessPolyTime` (with `.mono` monotonicity) at
a constant `PolyControlBudget`, while `states = 0` rejects both. -/
example (F : PrimeOrderGroupFamily) :
    ∃ r : PolyControlBudget,
      (∀ n, F.WithinCDHPolyTime n r (leftPublicCDH F)) ∧
      (∀ n, F.WithinDHKeyGuessPolyTime n r (F.cdhToDHKeyGuesser (leftPublicCDH F))) ∧
      (∀ n, F.WithinCDHPolyTime n ⟨r.tapes + 1, r.states + 1, r.coeff + 1, r.degree + 1⟩
        (leftPublicCDH F)) ∧
      ¬ F.WithinCDHPolyTime 0 ⟨r.tapes, 0, r.coeff, r.degree⟩ (leftPublicCDH F) := by
  obtain ⟨r, hr⟩ := (isPPT_leftPublicCDH F).exists_withinCDHPolyTime
  refine ⟨r, hr, fun n => withinDHKeyGuessPolyTime_cdhToDHKeyGuesser (hr n), fun n => ?_, ?_⟩
  · exact (hr n).mono ⟨Nat.le_succ _, Nat.le_succ _, Nat.le_succ _, Nat.le_succ _⟩
  · exact WithinCDHPolyTime.not_within_zero_states

/-- Concrete `primeFields` (`p = 7`) CDH refutation using input-reading `leftPublicCDH` (wins on
`b = 1` for every `a`, so success probability `≥ 1 / 7 > 1 / 8`). -/
example :
    ¬ Game.SuccWithin (primeFields.cdhGame fun _ => PMF.pure prime7)
        primeFields.WithinCDHPolyTime fun _ _ => 1 / 8 := by
  intro h
  obtain ⟨r, hr⟩ := (isPPT_leftPublicCDH primeFields).exists_withinCDHPolyTime
  have hadv := h 0 r (leftPublicCDH primeFields) (hr 0)
  have hge : (1 / 7 : ℝ≥0) ≤
      Game.succProbability ((primeFields.cdhGame fun _ => PMF.pure prime7)
        (leftPublicCDH primeFields) 0) := by
    rw [Game.succProbability]
    have h7 : (1 / 7 : ℝ≥0) ≤ ((7 : ENNReal)⁻¹).toNNReal := by
      simp only [ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat, one_div, le_refl]
    refine h7.trans (ENNReal.toNNReal_mono (PMF.apply_ne_top _ true) ?_)
    have : NeZero (primeFields.order prime7) := ⟨by decide⟩
    rw [PrimeOrderGroupFamily.cdhGame, Game.withSetup_pure, Cslib.Crypto.cdhExperiment]
    simp only [leftPublicCDH, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform,
      PMF.pure_bind, PMF.bind_apply]
    have hsum : ((7 : ENNReal)⁻¹ : ENNReal) =
        ∑' _ : ZMod (primeFields.order prime7), (7 : ENNReal)⁻¹ * (7 : ENNReal)⁻¹ := by
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, ZMod.card]
      have hord : primeFields.order prime7 = 7 := rfl
      rw [hord, nsmul_eq_mul, Nat.cast_ofNat, ← mul_assoc,
        ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
    rw [hsum]
    refine tsum_le_tsum fun a => ?_
    have hord : primeFields.order prime7 = 7 := rfl
    have ha : (PMF.uniformOfFintype (ZMod (primeFields.order prime7))) a = (7 : ENNReal)⁻¹ := by
      rw [PMF.uniformOfFintype_apply, ZMod.card, hord, Nat.cast_ofNat]
    rw [ha]
    gcongr
    refine le_trans ?_ (le_tsum _ (1 : ZMod (primeFields.order prime7)))
    have heq : a • (1 : ZMod ↑prime7) = (a * 1) • (1 : ZMod ↑prime7) := by rw [mul_one]
    have hdec : ∀ (d : Decidable (a • (1 : ZMod ↑prime7) = (a * 1) • (1 : ZMod ↑prime7))),
        @decide _ d = true := fun _ => decide_eq_true heq
    rw [hdec, PMF.pure_apply]
    simp only [↓reduceIte, mul_one]
    have hp7 : (↑prime7 : ℕ) = 7 := rfl
    have huni : (PMF.uniformOfFintype (ZMod ↑prime7)) 1 = (7 : ENNReal)⁻¹ := by
      rw [PMF.uniformOfFintype_apply, ZMod.card, hp7, Nat.cast_ofNat]
    rw [huni]
  have hlt : (1 / 8 : ℝ≥0) < (1 / 7 : ℝ≥0) := by norm_num
  exact hlt.not_ge (hge.trans hadv)

/-- Evaluating `dhKeyExchangeProb_succWithin_of_cdh` on input-reading `leftPublicCDH` at a concrete
`PolyControlBudget` (`n = 3`, additive sampling loss `2 / 2 ^ 3 = 1 / 4 < 1`). -/
example {ε : ℕ → PolyControlBudget → ℝ≥0}
    (hcdh : Game.SuccWithin (primeFields.cdhGame fun _ => PMF.pure prime7)
      primeFields.WithinCDHPolyTime ε) :
    ∃ r : PolyControlBudget,
      Game.succProbability
          ((primeFields.dhKeyExchangeProb fun _ => PMF.pure prime7).anonKEGame
            (primeFields.cdhToDHKeyGuesser (leftPublicCDH primeFields)) 3) ≤
        ε 3 r + 2 / 2 ^ 3 ∧ (2 : ℝ≥0) / 2 ^ 3 < 1 := by
  obtain ⟨r, hr⟩ := (isPPT_leftPublicCDH primeFields).exists_withinCDHPolyTime
  refine ⟨r, ?_, by norm_num⟩
  convert primeFields.dhKeyExchangeProb_succWithin_of_cdh (fun _ => PMF.pure prime7) hcdh 3 r
    (primeFields.cdhToDHKeyGuesser (leftPublicCDH primeFields))
    (withinDHKeyGuessPolyTime_cdhToDHKeyGuesser (hr 3))

/-! ### 3. Concrete Bellare–Micali & Chou–Orlandi OT privacy, exact `= 1` breaks, and refutations
-/

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

example {Resource : Type*}
    {Within : ℕ → Resource → (ℕ → ZMod 7 × ZMod 7 → ProbComp Bool) → Prop} :
    Game.IndistinguishableWithin
      (bmReceiverGame (q := 7) (3 : ZMod 7) ((5 : ZMod 7) • (3 : ZMod 7)) false)
      (bmReceiverGame (q := 7) (3 : ZMod 7) ((5 : ZMod 7) • (3 : ZMod 7)) true)
      Within fun _ _ => 0 :=
  bmReceiver_indistinguishableWithin ⟨5, rfl⟩

example {Resource : Type*}
    {Within : ℕ → Resource → (ℕ → (ZMod 7 × ZMod 7) × ZMod 7 × ZMod 7 → ProbComp Bool) → Prop}
    (r : Resource)
    (hw : Within 0 r (bmNotSmulDistinguisher (q := 7) (G := ZMod 7 × ZMod 7) (1, 0))) :
    Game.advantage
        (bmReceiverGame (q := 7) (G := ZMod 7 × ZMod 7) (1, 0) (0, 1) false
          (bmNotSmulDistinguisher (q := 7) (G := ZMod 7 × ZMod 7) (1, 0)) 0)
        (bmReceiverGame (q := 7) (G := ZMod 7 × ZMod 7) (1, 0) (0, 1) true
          (bmNotSmulDistinguisher (q := 7) (G := ZMod 7 × ZMod 7) (1, 0)) 0) = 1 ∧
      ¬ Game.IndistinguishableWithin
          (bmReceiverGame (q := 7) (G := ZMod 7 × ZMod 7) (1, 0) (0, 1) false)
          (bmReceiverGame (q := 7) (G := ZMod 7 × ZMod 7) (1, 0) (0, 1) true)
          Within fun _ (_ : Resource) => 3 / 4 := by
  have hnot : ¬ ∃ c : ZMod 7, ((0 : ZMod 7), (1 : ZMod 7)) = c • ((1 : ZMod 7), (0 : ZMod 7)) := by
    rintro ⟨c, hc⟩
    have := congrArg Prod.snd hc
    simp at this
  have hadv := bmReceiver_advantage_eq_one_of_not_smul (q := 7) (G := ZMod 7 × ZMod 7) hnot 0
  exact ⟨hadv, Game.IndistinguishableWithin.not_of_lt 0 r
    (bmNotSmulDistinguisher (q := 7) (G := ZMod 7 × ZMod 7) (1, 0)) hw
    (by rw [hadv]; norm_num)⟩

example {Resource : Type*}
    {Within : ℕ → Resource → (ℕ → ZMod 7 × ZMod 7 → ProbComp Bool) → Prop}
    (r : Resource)
    (hw : Within 0 r (coNotSmulDistinguisher (q := 7) (G := ZMod 7 × ZMod 7) (1, 0) (0, 1) 0)) :
    Game.advantage
        (coReceiverGame (q := 7) (G := ZMod 7 × ZMod 7) (1, 0) (0, 1) 0
          (coNotSmulDistinguisher (q := 7) (G := ZMod 7 × ZMod 7) (1, 0) (0, 1) 0) 0)
        (coReceiverGame (q := 7) (G := ZMod 7 × ZMod 7) (1, 0) (0, 1) 1
          (coNotSmulDistinguisher (q := 7) (G := ZMod 7 × ZMod 7) (1, 0) (0, 1) 0) 0) = 1 ∧
      ¬ Game.IndistinguishableWithin
          (coReceiverGame (q := 7) (G := ZMod 7 × ZMod 7) (1, 0) (0, 1) 0)
          (coReceiverGame (q := 7) (G := ZMod 7 × ZMod 7) (1, 0) (0, 1) 1)
          Within fun _ (_ : Resource) => 3 / 4 := by
  have hnot : ¬ ∃ t : ZMod 7, ((0 : ZMod 7), (1 : ZMod 7)) = t • ((1 : ZMod 7), (0 : ZMod 7)) := by
    rintro ⟨t, ht⟩
    have := congrArg Prod.snd ht
    simp at this
  have hadv := coReceiver_advantage_eq_one_of_not_smul (q := 7) (G := ZMod 7 × ZMod 7)
    (c := 0) (c' := 1) (by decide) hnot 0
  exact ⟨hadv, Game.IndistinguishableWithin.not_of_lt 0 r
    (coNotSmulDistinguisher (q := 7) (G := ZMod 7 × ZMod 7) (1, 0) (0, 1) 0) hw
    (by rw [hadv]; norm_num)⟩

/-- Composite modulus `q = 6` (`[NeZero 6]` without `[Fact (Nat.Prime 6)]`): `g = (0, 0)` and
`A = (0, 1) ≠ 0` yield exact advantage `1` and refute any `Within` admitting
`coZeroGenDistinguisher`. -/
example {Resource : Type*}
    {Within : ℕ → Resource → (ℕ → ZMod 6 × ZMod 6 → ProbComp Bool) → Prop}
    (r : Resource) (hw : Within 0 r (coZeroGenDistinguisher (G := ZMod 6 × ZMod 6))) :
    Game.advantage
        (coReceiverGame (q := 6) (G := ZMod 6 × ZMod 6) (0, 0) (0, 1) 0
          coZeroGenDistinguisher 0)
        (coReceiverGame (q := 6) (G := ZMod 6 × ZMod 6) (0, 0) (0, 1) 1
          coZeroGenDistinguisher 0) = 1 ∧
      ¬ Game.IndistinguishableWithin
          (coReceiverGame (q := 6) (G := ZMod 6 × ZMod 6) (0, 0) (0, 1) 0)
          (coReceiverGame (q := 6) (G := ZMod 6 × ZMod 6) (0, 0) (0, 1) 1)
          Within fun _ (_ : Resource) => 3 / 4 := by
  have hadv := coReceiver_advantage_eq_one_zeroGen (q := 6) (G := ZMod 6 × ZMod 6)
    (A := (0, 1)) (by decide) 0
  change Game.advantage
      (coReceiverGame (q := 6) (G := ZMod 6 × ZMod 6) (0, 0) (0, 1) 0 coZeroGenDistinguisher 0)
      (coReceiverGame (q := 6) (G := ZMod 6 × ZMod 6) (0, 0) (0, 1) 1 coZeroGenDistinguisher 0) =
    1 at hadv
  exact ⟨hadv, Game.IndistinguishableWithin.not_of_lt 0 r coZeroGenDistinguisher hw
    (by rw [hadv]; norm_num)⟩

/-! ### 4. Concrete Burmester–Desmedt uniformity, exact `1 - |G|⁻¹` breaks, and refutations -/

private def bdShares5 : ZMod 5 → ZMod 7 := ![1, 3, 2, 5, 4]

private def bdShares4Cancel : ZMod 4 → ZMod 7 := ![4, 2, 6, 5]

example {Resource : Type*}
    {Within : ℕ → Resource → (ℕ → ZMod 7 → ProbComp Bool) → Prop} :
    Game.IndistinguishableWithin
      (bdKeyRealGame (q := 7) (n := 5) (2 : ZMod 7) bdShares5 2)
      (bdKeyIdealGame (G := ZMod 7))
      Within fun _ _ => 0 :=
  bdKeyUpdate_indistinguishableWithin (ZMod.card 7) (by decide) (by decide)
    bdShares5 2 (by decide)

example {Resource : Type*}
    {Within : ℕ → Resource → (ℕ → ZMod 7 → ProbComp Bool) → Prop}
    (res : Resource)
    (hw : Within 0 res (bdPointMassDistinguisher
      ((∑ k ∈ Finset.univ \ {(2 : ZMod 4), 2 - 1},
        bdShares4Cancel k * bdShares4Cancel (k + 1)) • (2 : ZMod 7)))) :
    Game.advantage
        (bdKeyRealGame (q := 7) (n := 4) (2 : ZMod 7) bdShares4Cancel 2
          (bdPointMassDistinguisher
            ((∑ k ∈ Finset.univ \ {(2 : ZMod 4), 2 - 1},
              bdShares4Cancel k * bdShares4Cancel (k + 1)) • (2 : ZMod 7))) 0)
        (bdKeyIdealGame (G := ZMod 7)
          (bdPointMassDistinguisher
            ((∑ k ∈ Finset.univ \ {(2 : ZMod 4), 2 - 1},
              bdShares4Cancel k * bdShares4Cancel (k + 1)) • (2 : ZMod 7))) 0) =
        1 - (7 : ℝ≥0)⁻¹ ∧
      ¬ Game.IndistinguishableWithin
          (bdKeyRealGame (q := 7) (n := 4) (2 : ZMod 7) bdShares4Cancel 2)
          (bdKeyIdealGame (G := ZMod 7))
          Within fun _ (_ : Resource) => 4 / 5 := by
  have hadv := bdKeyUpdate_advantage_eq_of_slope_zero (by decide) (2 : ZMod 7) bdShares4Cancel 2
    (by decide) 0
  rw [Fintype.card_eq_nat_card, Nat.card_zmod, Nat.cast_ofNat] at hadv
  refine ⟨hadv, Game.IndistinguishableWithin.not_of_lt 0 res _ hw ?_⟩
  rw [hadv, ← NNReal.coe_lt_coe, NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; norm_num)]
  norm_num

example {Resource : Type*}
    {Within : ℕ → Resource → (ℕ → ZMod 7 → ProbComp Bool) → Prop}
    (res : Resource) (hw : Within 0 res (bdPointMassDistinguisher (0 : ZMod 7))) :
    Game.advantage
        (bdKeyRealGame (q := 7) (n := 5) (0 : ZMod 7) bdShares5 2
          (bdPointMassDistinguisher (0 : ZMod 7)) 0)
        (bdKeyIdealGame (G := ZMod 7) (bdPointMassDistinguisher (0 : ZMod 7)) 0) =
        1 - (7 : ℝ≥0)⁻¹ ∧
      ¬ Game.IndistinguishableWithin
          (bdKeyRealGame (q := 7) (n := 5) (0 : ZMod 7) bdShares5 2)
          (bdKeyIdealGame (G := ZMod 7))
          Within fun _ (_ : Resource) => 4 / 5 := by
  have hadv := bdKeyUpdate_advantage_eq_zeroGen (G := ZMod 7) bdShares5 2 0
  rw [ZMod.card 7, Nat.cast_ofNat] at hadv
  refine ⟨hadv, Game.IndistinguishableWithin.not_of_lt 0 res (bdPointMassDistinguisher (0 : ZMod 7))
    hw ?_⟩
  rw [hadv, ← NNReal.coe_lt_coe, NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; norm_num)]
  norm_num

end CslibFrontierTests.Crypto.ConcretePrpDhkeOt
