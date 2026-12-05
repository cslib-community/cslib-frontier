/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Paillier.Security
public import CslibFrontier.Crypto.Computational.Encryption.StageTime
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Computational.UnitSampling
import CslibFrontier.Crypto.Game.FourHop
import CslibFrontier.Crypto.Game.Statistical
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Uniform

/-!
# Concrete security for Paillier encryption

This module gives a concrete `(t, ε)` IND-CPA bound for Paillier encryption
(`Paillier.keyGen`, `Paillier.encrypt`) in the framework of `Game.IndistinguishableWithin`, from a
concrete decisional composite residuosity (DCR) bound against step-bounded distinguishers, and
recovers the asymptotic theorem `Paillier.DCR.indcpaOn_paillier` from it.

The adversary is measured by a two-stage step profile `T` (`Encryption.WithinStageTime`) and a
DCR distinguisher by a step profile in its encoded input length (`WithinStepProfile`). The
reduction `Paillier.dcrDistinguisher` runs message selection on `encNat N`, checks the challenge
pair, and runs guessing on `(1 + N) ^ m * y mod N ^ 2`; it runs within `twoStageWrapperTime c d T`
steps for glue constants `(c, d)` that do not depend on the adversary
(`exists_withinStepProfile_dcrDistinguisher`).
The bound is

  `Adv_IND-CPA(A) ≤ 2 * ε n (twoStageWrapperTime c d T) + 10 / 2 ^ n`,

where `10 / 2 ^ n` is the statistical distance of the encryption randomness from a uniform unit
modulo `N` for primes of at least `n` bits, counted once per challenge bit.

## Main definitions

* `Cslib.Crypto.Paillier.WithinDCRTime`: concrete step-profile predicate on DCR distinguishers.

## Main results

* `Cslib.Crypto.Paillier.exists_withinStepProfile_dcrDistinguisher`: explicit step-count bound of
  the reduction in terms of the adversary's profile.
* `Cslib.Crypto.Paillier.advantage_gameOn_le_dcr`: the per-adversary concrete bound.
* `Cslib.Crypto.Paillier.indcpaWithin_paillier`: concrete `(t, ε)` IND-CPA security from concrete
  DCR, for step profiles.
* `Cslib.Crypto.Paillier.indcpaWithin_upTo_paillier`: concrete `(t, ε)` IND-CPA security for scalar
  budgets up to explicit input-length thresholds.
* `Cslib.Crypto.Paillier.indcpaOn_paillier_of_dcrWithin`: concrete-to-asymptotic recovery of
  `Encryption.INDCPAOn`.

## References

* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*][KatzLindell2020], Chapter 15,
  Definition 15.10 and Theorem 15.13.
-/

@[expose] public section

namespace Cslib.Crypto.Paillier

open Probability Turing.MultiTapeTM BalancedModulus Encryption
open scoped ENNReal NNReal

/-- A DCR distinguisher runs within the step profile `T` of its encoded input
`encModulusChallengeInput (n, N, y)`. -/
abbrev WithinDCRTime (n : ℕ) (T : ℕ → ℕ) (distinguisher : ℕ → ℕ × ℕ → ProbComp Bool) : Prop :=
  WithinStepProfile encModulusChallengeInput encBool n T (fun x => distinguisher x.1 x.2)

/-! ### Running time of the reduction -/

section Timing

private def dcrPrepChoose (x : ℕ × ℕ × ℕ) : ℕ × List Bool :=
  (x.1, encNat x.2.1)

private def dcrPrepGuess (bit : Bool) (z : ((ℕ × ℕ × ℕ) × ChoiceOut ℕ) × Unit) :
    ℕ × List Bool × List Bool :=
  (z.1.1.1, ChoiceOut.state z.1.2, encNat (powMod (z.1.1.2.1 ^ 2) (1 + z.1.1.2.1)
    (if bit then ChoiceOut.msg₁ z.1.2 else ChoiceOut.msg₀ z.1.2) * z.1.1.2.2 % z.1.1.2.1 ^ 2))

private def dcrPost (w : (((ℕ × ℕ × ℕ) × ChoiceOut ℕ) × Unit) × Bool) : Bool :=
  validMessages w.1.1.1.1 (encNat w.1.1.1.2.1) (ChoiceOut.msg₀ w.1.1.2) (ChoiceOut.msg₁ w.1.1.2) &&
    w.2

private theorem computableInPolyTime_dcrPrepChoose :
    ComputableInPolyTime dcrPrepChoose encModulusChallengeInput (encProd encUnary encBits) :=
  (ComputableInPolyTime.fst encUnary (encProd encNat encNat)).prod
    ((ComputableInPolyTime.fst encNat encNat).comp
      (ComputableInPolyTime.snd encUnary (encProd encNat encNat))).encoding_comp

private theorem computableInPolyTime_dcrPrepGuess (bit : Bool) :
    ComputableInPolyTime (dcrPrepGuess bit)
      (encProd (encProd encModulusChallengeInput (encChoiceOut encNat)) (encFinEnum Unit))
      encGuessInput := by
  let EIn := encModulusChallengeInput
  let EChoice := encChoiceOut encNat
  have hp := ComputableInPolyTime.fst (encProd EIn EChoice) (encFinEnum Unit)
  have hx := (ComputableInPolyTime.fst EIn EChoice).comp hp
  have hch := (ComputableInPolyTime.snd EIn EChoice).comp hp
  have hn := (ComputableInPolyTime.fst encUnary (encProd encNat encNat)).comp hx
  have hNy := (ComputableInPolyTime.snd encUnary (encProd encNat encNat)).comp hx
  have hN := (ComputableInPolyTime.fst encNat encNat).comp hNy
  have hy := (ComputableInPolyTime.snd encNat encNat).comp hNy
  have hmsgs := (ComputableInPolyTime.fst (encProd encNat encNat) encBits).comp hch
  have hst := (ComputableInPolyTime.snd (encProd encNat encNat) encBits).comp hch
  have hm0 := (ComputableInPolyTime.fst encNat encNat).comp hmsgs
  have hm1 := (ComputableInPolyTime.snd encNat encNat).comp hmsgs
  have hm : ComputableInPolyTime
      (fun z : ((ℕ × ℕ × ℕ) × ChoiceOut ℕ) × Unit =>
        if bit then ChoiceOut.msg₁ z.1.2 else ChoiceOut.msg₀ z.1.2)
      (encProd (encProd EIn EChoice) (encFinEnum Unit)) encNat := by cases bit <;> assumption
  have hN2 := computableInPolyTime_sq hN
  have hct := ComputableInPolyTime.binary_mod'
    (ComputableInPolyTime.binary_mul'
      (computableInPolyTime_powMod hN2
        (ComputableInPolyTime.binary_add' (ComputableInPolyTime.const 1) hN) hm) hy) hN2
  exact hn.prod (hst.prod hct.encoding_comp)

private theorem computableInPolyTime_dcrPost :
    ComputableInPolyTime dcrPost
      (encProd (encProd (encProd encModulusChallengeInput (encChoiceOut encNat))
        (encFinEnum Unit)) encBool) encBool := by
  let E₁ := encProd encModulusChallengeInput (encChoiceOut encNat)
  let E₂ := encProd E₁ (encFinEnum Unit)
  have hp := (ComputableInPolyTime.fst E₁ (encFinEnum Unit)).comp
    (ComputableInPolyTime.fst E₂ encBool)
  have hx := (ComputableInPolyTime.fst encModulusChallengeInput (encChoiceOut encNat)).comp hp
  have hch := (ComputableInPolyTime.snd encModulusChallengeInput (encChoiceOut encNat)).comp hp
  have hN := ((ComputableInPolyTime.fst encNat encNat).comp
    (ComputableInPolyTime.snd encUnary (encProd encNat encNat))).comp hx
  have hmsgs := (ComputableInPolyTime.fst (encProd encNat encNat) encBits).comp hch
  have hm0 := (ComputableInPolyTime.fst encNat encNat).comp hmsgs
  have hm1 := (ComputableInPolyTime.snd encNat encNat).comp hmsgs
  have hvalid : ComputableInPolyTime
      (fun w : (((ℕ × ℕ × ℕ) × ChoiceOut ℕ) × Unit) × Bool =>
        validMessages w.1.1.1.1 (encNat w.1.1.1.2.1) (ChoiceOut.msg₀ w.1.1.2)
          (ChoiceOut.msg₁ w.1.1.2)) (encProd E₂ encBool) encBool := by
    simpa only [validMessages, ofBits_encNat, Function.comp_def] using
      ComputableInPolyTime.decide_and
        (ComputableInPolyTime.binary_lt' hm0 hN)
        (ComputableInPolyTime.binary_lt' hm1 hN)
  exact ComputableInPolyTime.bool_and.comp (hvalid.prod (ComputableInPolyTime.snd E₂ encBool))

end Timing

/-- **Explicit running time of the Paillier-to-DCR reduction.** There are glue constants `(c, d)`
such that for every adversary with two-stage step profile `T` and both challenge bits, the DCR
distinguisher `dcrDistinguisher adversary bit` runs within `twoStageWrapperTime c d T` steps of its
encoded input length. -/
theorem exists_withinStepProfile_dcrDistinguisher :
    ∃ c d : ℕ, ∀ (n : ℕ) (adversary : AdversaryOf ℕ) (T : (ℕ → ℕ) × (ℕ → ℕ)) (bit : Bool),
      WithinStageTime encNat n T adversary →
      WithinDCRTime n (twoStageWrapperTime c d T) (dcrDistinguisher adversary bit) := by
  have hwrap (bit : Bool) := exists_twoStageWrapper_time (encΓ := encFinEnum Unit)
    (glue := fun _ => (pure () : ProbComp Unit)) computableInPolyTime_dcrPrepChoose
    (ComputableInPolyTime.const ()).isPPTOn (computableInPolyTime_dcrPrepGuess bit)
    computableInPolyTime_dcrPost
  obtain ⟨c₀, d₀, h₀⟩ := hwrap false
  obtain ⟨c₁, d₁, h₁⟩ := hwrap true
  refine ⟨c₀ + c₁, d₀ + d₁, fun n adversary T bit hA => ?_⟩
  have hbit : ∃ c d, c ≤ c₀ + c₁ ∧ d ≤ d₀ + d₁ ∧ ComputesInTimeOn encModulusChallengeInput encBool
      (fun x => twoStageWrapperTime c d T (encModulusChallengeInput x).length) (fun x => do
        let choice ← adversary.choose (dcrPrepChoose x).1 (dcrPrepChoose x).2
        let g ← (pure () : ProbComp Unit)
        let b ← adversary.guess (dcrPrepGuess bit ((x, choice), g)).1
          (dcrPrepGuess bit ((x, choice), g)).2.1 (dcrPrepGuess bit ((x, choice), g)).2.2
        return dcrPost (((x, choice), g), b)) := by
    cases bit
    · exact ⟨c₀, d₀, by omega, by omega, h₀ n adversary T hA⟩
    · exact ⟨c₁, d₁, by omega, by omega, h₁ n adversary T hA⟩
  obtain ⟨c, d, hc, hd, htime⟩ := hbit
  refine (htime.congr fun x => ?_).mono fun x => twoStageWrapperTime_le hc hd T _
  simp only [dcrDistinguisher, dcrPrepChoose, dcrPrepGuess, dcrPost, ProbComp.eval_bind,
    ProbComp.eval_pure]
  refine congrArg _ (funext fun choice => ?_)
  by_cases hv : validMessages x.1 (encNat x.2.1) (ChoiceOut.msg₀ choice) (ChoiceOut.msg₁ choice)
  · simp only [hv, Bool.true_and, ↓reduceIte, PMF.bind_pure]
  · simp only [hv, Bool.false_and, Bool.false_eq_true, ↓reduceIte, PMF.bind_const,
      ProbComp.eval_pure]

/-! ### Statistical and algebraic hops -/

section Hops

/-- The IND-CPA experiment for challenge bit `b` is within `5 / 2 ^ n` of the DCR real game of
`dcrDistinguisher adversary b` when the primes at parameter `n` have at least `n` bits. -/
private theorem advantage_gameOn_dcrRealGame_le' {gen : ℕ → ProbComp Desc} {n : ℕ}
    (hsize : ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (adversary : AdversaryOf ℕ) (bit : Bool) :
    Game.advantage (ProbComp.eval (gameOn validMessages (keyGen gen) encrypt adversary bit n))
      (dcrRealGame (fun n => ProbComp.eval (gen n)) (dcrDistinguisher adversary bit) n) ≤
      5 / 2 ^ n := by
  have hct (N : ℕ) [NeZero N] (m : ℕ) (s : (ZMod (N ^ 2))ˣ) :
      powMod (N ^ 2) (1 + N) m * ((s ^ N : (ZMod (N ^ 2))ˣ) : ZMod (N ^ 2)).val % N ^ 2 =
        ciphertext N m (unitOrOne N
          ((ZMod.unitsMap (dvd_pow_self N two_ne_zero) s : ZMod N)).val) := by
    have hN2 : N ^ 2 ≠ 0 := pow_ne_zero 2 (NeZero.ne N)
    rw [unitOrOne_val_coe_unit]
    refine Nat.ModEq.eq_of_lt_of_lt ((ZMod.natCast_eq_natCast_iff _ _ _).mp ?_)
      (Nat.mod_lt _ (Nat.pos_of_ne_zero hN2)) ?_
    · rw [natCast_ciphertext (NeZero.ne N), ZMod.unitsMap_val, ZMod.cast_eq_val,
        ZMod.val_natCast, ← ZMod.natCast_pow_self_mod, ZMod.natCast_zmod_val]
      simp only [powMod_of_ne_zero hN2, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow,
        Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val, Units.val_pow_eq_pow_val]
    · unfold ciphertext
      exact Nat.mod_lt _ (Nat.pos_of_ne_zero hN2)
  simp only [gameOn, keyGen, encrypt, dcrRealGame, Game.withSetup, dcrRealExperiment,
    dcrDistinguisher, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform, PMF.bind_bind,
    PMF.pure_bind, apply_ite ProbComp.eval, ofBits_encNat, ChoiceOut.msg₀, ChoiceOut.msg₁,
    ChoiceOut.msgs]
  refine Game.advantage_bind_le_of_support _ _ _ fun d hd => ?_
  rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod (d.modulus ^ 2))ˣ)]
  refine Game.advantage_bind_le_nnreal _ _ _ fun choice => ?_
  by_cases hv : validMessages n (encNat d.modulus) choice.1.1 choice.1.2 = true
  · simp only [hv, ↓reduceIte]
    -- Reduction modulo `N` sends the uniform unit modulo `N ^ 2` to the uniform unit modulo `N`.
    let K : ℕ → Game := fun x => ProbComp.eval (adversary.guess n choice.2
      (encNat (ciphertext d.modulus (if bit then choice.1.2 else choice.1.1)
        (unitOrOne d.modulus x))))
    convert Game.advantage_sampleModNat_units_le d.property.prime_fst d.property.prime_snd
      d.property.fst_ne_snd (hsize d hd).1 (hsize d hd).2 K using 2
    rw [← Probability.PMF.uniformOfFintype_map_monoidHom
      (ZMod.unitsMap (dvd_pow_self d.modulus two_ne_zero)) (ZMod.unitsMap_surjective _),
      PMF.bind_map]
    exact congrArg _ (funext fun s => by simp only [Function.comp_apply, K, hct])
  · simp only [hv, Bool.false_eq_true, ↓reduceIte, PMF.bind_const, Game.advantage_self, zero_le]

/-- Random-world hop at a fixed modulus: with a uniform unit `y` modulo `N ^ 2`, multiplying by
the unit `(1 + N) ^ m` leaves `y` uniform, so the challenge bit disappears. -/
private theorem eval_dcrRandomExperiment_dcrDistinguisher (d : Desc) (adversary : AdversaryOf ℕ)
    (n : ℕ) (bit : Bool) :
    ProbComp.eval (dcrRandomExperiment d.modulus fun y =>
      dcrDistinguisher adversary bit n (d.modulus, (y : ZMod (d.modulus ^ 2)).val)) =
    (ProbComp.eval (adversary.choose n (encNat d.modulus))).bind fun choice =>
      if validMessages n (encNat d.modulus) (ChoiceOut.msg₀ choice) (ChoiceOut.msg₁ choice) then
        (PMF.uniformOfFintype (ZMod (d.modulus ^ 2))ˣ).bind fun y =>
          ProbComp.eval (adversary.guess n (ChoiceOut.state choice)
            (encNat (y : ZMod (d.modulus ^ 2)).val))
      else PMF.pure false := by
  have hunit (N : ℕ) [NeZero N] (m : ℕ) (r : (ZMod (N ^ 2))ˣ) :
      powMod (N ^ 2) (1 + N) m * (r : ZMod (N ^ 2)).val % N ^ 2 =
        ((oneAddUnit N ^ m * r : (ZMod (N ^ 2))ˣ) : ZMod (N ^ 2)).val := by
    rw [← ZMod.val_natCast]
    congr 1
    simp only [powMod_of_ne_zero (pow_ne_zero 2 (NeZero.ne N)), ZMod.natCast_mod, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val, Units.val_mul,
      Units.val_pow_eq_pow_val, coe_oneAddUnit]
  simp only [dcrRandomExperiment, dcrDistinguisher, ProbComp.eval_bind, ProbComp.eval_uniform]
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun choice => ?_)
  by_cases hv : validMessages n (encNat d.modulus) (ChoiceOut.msg₀ choice)
    (ChoiceOut.msg₁ choice)
  · simp only [hv, ↓reduceIte, hunit]
    exact Probability.PMF.uniformOfFintype_bind_equiv (Equiv.mulLeft (oneAddUnit d.modulus ^
      (if bit then ChoiceOut.msg₁ choice else ChoiceOut.msg₀ choice) : (ZMod (d.modulus ^ 2))ˣ))
      fun y =>
      ProbComp.eval (adversary.guess n (ChoiceOut.state choice)
        (encNat (y : ZMod (d.modulus ^ 2)).val))
  · simp only [hv, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, PMF.bind_const]

end Hops

/-! ### Concrete IND-CPA security -/

private theorem le_add_add_of_four_hop {b a x y : ℝ≥0} {n : ℕ} (hb : b ≤ 5 / 2 ^ n + a + 5 / 2 ^ n)
    (ha : a ≤ x + y) : b ≤ x + y + 10 / 2 ^ n := by
  refine hb.trans ?_
  have h10 : (10 : ℝ≥0) / 2 ^ n = 5 / 2 ^ n + 5 / 2 ^ n := by rw [← add_div]; norm_num
  rw [h10, add_comm (5 / 2 ^ n : ℝ≥0) a, add_assoc]
  exact add_le_add ha le_rfl

/-- **Concrete IND-CPA bound for Paillier encryption** (after [KatzLindell2020], Theorem 15.13):
for every adversary, every challenge bit, and every parameter `n` at which `gen n` draws primes of
at least `n` bits, the IND-CPA advantage of `(keyGen gen, encrypt)` is at most the DCR advantages
of `dcrDistinguisher adversary false` and `dcrDistinguisher adversary true` plus `10 / 2 ^ n`. -/
theorem advantage_gameOn_le_dcr {gen : ℕ → ProbComp Desc} {n : ℕ}
    (hsize : ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (adversary : AdversaryOf ℕ) :
    Game.advantage (ProbComp.eval (gameOn validMessages (keyGen gen) encrypt adversary false n))
      (ProbComp.eval (gameOn validMessages (keyGen gen) encrypt adversary true n)) ≤
      Game.advantage
        (dcrRealGame (fun n => ProbComp.eval (gen n)) (dcrDistinguisher adversary false) n)
        (dcrRandomGame (fun n => ProbComp.eval (gen n)) (dcrDistinguisher adversary false) n) +
      Game.advantage
        (dcrRealGame (fun n => ProbComp.eval (gen n)) (dcrDistinguisher adversary true) n)
        (dcrRandomGame (fun n => ProbComp.eval (gen n)) (dcrDistinguisher adversary true) n) +
      10 / 2 ^ n := by
  have hrand : dcrRandomGame (fun n => ProbComp.eval (gen n)) (dcrDistinguisher adversary false) n =
      dcrRandomGame (fun n => ProbComp.eval (gen n)) (dcrDistinguisher adversary true) n := by
    simp only [dcrRandomGame, Game.withSetup, eval_dcrRandomExperiment_dcrDistinguisher]
  set real := dcrRealGame (fun n => ProbComp.eval (gen n))
  set rand := dcrRandomGame (fun n => ProbComp.eval (gen n))
  have hmid : Game.advantage (real (dcrDistinguisher adversary false) n)
      (real (dcrDistinguisher adversary true) n) ≤
      Game.advantage (real (dcrDistinguisher adversary false) n)
        (rand (dcrDistinguisher adversary false) n) +
      Game.advantage (real (dcrDistinguisher adversary true) n)
        (rand (dcrDistinguisher adversary true) n) := by
    refine (Game.advantage_triangle _ (rand (dcrDistinguisher adversary false) n) _).trans_eq ?_
    rw [hrand, Game.advantage_comm (rand (dcrDistinguisher adversary true) n)]
  exact le_add_add_of_four_hop (Game.advantage_four_hop_le
    (advantage_gameOn_dcrRealGame_le' hsize adversary false)
    (advantage_gameOn_dcrRealGame_le' hsize adversary true)) hmid

/-- **Concrete `(t, ε)` IND-CPA security of Paillier encryption from concrete DCR** (after
[KatzLindell2020], Definition 15.10 and Theorem 15.13). If every DCR distinguisher with step
profile `T'` has advantage at most `ε n T'` relative to `gen`, and `gen n` draws primes of at least
`n` bits, then every adversary with two-stage step profile `T` has IND-CPA advantage at most
`2 * ε n (twoStageWrapperTime c d T) + 10 / 2 ^ n`, for glue constants `(c, d)` independent of the
adversary. -/
theorem indcpaWithin_paillier {gen : ℕ → ProbComp Desc} {ε : ℕ → (ℕ → ℕ) → ℝ≥0}
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hDCR : Game.IndistinguishableWithin (dcrRealGame fun n => ProbComp.eval (gen n))
      (dcrRandomGame fun n => ProbComp.eval (gen n)) WithinDCRTime ε) :
    ∃ c d : ℕ, Game.IndistinguishableWithin
      (fun adversary n =>
        ProbComp.eval (gameOn validMessages (keyGen gen) encrypt adversary false n))
      (fun adversary n =>
        ProbComp.eval (gameOn validMessages (keyGen gen) encrypt adversary true n))
      (WithinStageTime encNat) fun n T => 2 * ε n (twoStageWrapperTime c d T) + 10 / 2 ^ n := by
  obtain ⟨c, d, htime⟩ := exists_withinStepProfile_dcrDistinguisher
  refine ⟨c, d, fun n T adversary hA => (advantage_gameOn_le_dcr (hsize n) adversary).trans ?_⟩
  dsimp only
  rw [two_mul]
  exact add_le_add (add_le_add (hDCR n _ _ (htime n adversary T false hA))
    (hDCR n _ _ (htime n adversary T true hA))) le_rfl

/-- **Scalar `(t, ε)` IND-CPA security of Paillier encryption from scalar concrete DCR** (after
[KatzLindell2020], Definition 15.10 and Theorem 15.13). If every DCR distinguisher respecting the
scalar budget `t'` on encoded inputs of length at most `maxLen n` has advantage at most `ε n t'`
relative to `gen`, and `gen n` draws primes of at least `n` bits, then every adversary respecting
the scalar budget `t` up to the explicit thresholds `stageChooseLen c d (maxLen n)` and
`stageGuessLen c d t (maxLen n)` has IND-CPA advantage at most
`2 * ε n (twoStageWrapperTime c d (fun _ => t, fun _ => t) (maxLen n)) + 10 / 2 ^ n`, provided the
reductions' inputs at parameter `n` have encoded length at most `maxLen n`. -/
theorem indcpaWithin_upTo_paillier {gen : ℕ → ProbComp Desc} {maxLen : ℕ → ℕ}
    {ε : ℕ → ℕ → ℝ≥0}
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hDCR : Game.IndistinguishableWithin (dcrRealGame fun n => ProbComp.eval (gen n))
      (dcrRandomGame fun n => ProbComp.eval (gen n))
      (fun n t D => WithinStepProfileUpTo encModulusChallengeInput encBool maxLen n t
        (fun x => D x.1 x.2)) ε) :
    ∃ c d : ℕ, Game.IndistinguishableWithin
      (fun adversary n =>
        ProbComp.eval (gameOn validMessages (keyGen gen) encrypt adversary false n))
      (fun adversary n =>
        ProbComp.eval (gameOn validMessages (keyGen gen) encrypt adversary true n))
      (WithinStageTimeUpTo encNat (fun n _ => stageChooseLen c d (maxLen n))
        (fun n t => stageGuessLen c d t (maxLen n)))
      fun n t => 2 * ε n (twoStageWrapperTime c d (fun _ => t, fun _ => t) (maxLen n)) +
        10 / 2 ^ n := by
  obtain ⟨c, d, htime⟩ := exists_withinStepProfile_dcrDistinguisher
  refine ⟨c, d, fun n t adversary hA => (advantage_gameOn_le_dcr (hsize n) adversary).trans ?_⟩
  dsimp only
  rw [two_mul]
  exact add_le_add (add_le_add
    (hDCR n _ _ (withinStepProfileUpTo_of_twoStageWrapperTime
      (fun T hT => htime n adversary T false hT) hA))
    (hDCR n _ _ (withinStepProfileUpTo_of_twoStageWrapperTime
      (fun T hT => htime n adversary T true hT) hA))) le_rfl

/-- **Concrete-to-asymptotic recovery** (after [KatzLindell2020], Theorem 15.13): concrete DCR
against step-profile distinguishers, with `ε` negligible along every polynomial profile, implies
asymptotic IND-CPA security `Encryption.INDCPAOn validMessages encNat` of
`(keyGen gen, encrypt)` when `gen n` draws primes of at least `n` bits. -/
theorem indcpaOn_paillier_of_dcrWithin {gen : ℕ → ProbComp Desc} {ε : ℕ → (ℕ → ℕ) → ℝ≥0}
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hDCR : Game.IndistinguishableWithin (dcrRealGame fun n => ProbComp.eval (gen n))
      (dcrRandomGame fun n => ProbComp.eval (gen n)) WithinDCRTime ε)
    (hneg : ∀ T : ℕ → ℕ, PolynomiallyBounded T → Negligible fun n => ε n T) :
    INDCPAOn validMessages encNat (keyGen gen) encrypt := by
  obtain ⟨c, d, hconc⟩ := indcpaWithin_paillier hsize hDCR
  exact indistinguishable_of_twoStageWrapperBound hconc hneg

end Cslib.Crypto.Paillier
