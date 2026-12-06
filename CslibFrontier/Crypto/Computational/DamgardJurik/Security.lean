/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DamgardJurik.Scheme
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Game.CloseTo.UniformNat
import CslibFrontier.Crypto.Game.FourHop
import CslibFrontier.Crypto.Game.Statistical
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Languages.Probabilistic.UniformNat
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.UniformRelabel

/-!
# Damgård–Jurik encryption is IND-CPA secure under DCR

For any fixed expansion parameter `s ≥ 1`, if the standard decisional composite residuosity
problem modulo `N ^ 2` (`Cslib.Crypto.DCR`) is hard relative to the modulus generator `gen`
(whose prime factors have at least `n` bits at security parameter `n`), then the word-level
Damgård–Jurik scheme `(keyGen gen, encrypt s)` satisfies `Encryption.INDCPAOn (validMessages s)`.

The proof follows the `s`-step hybrid reduction of Damgård and Jurik (PKC 2001):

1. For `0 ≤ k ≤ s`, `hybridGame s k` encrypts the challenge message `m` with an added random
   multiple `a * N ^ (s - k)` in the `(1 + N)`-exponent and an exact uniform unit `r ∈ (ZMod N)ˣ`.
2. At `k = 0`, `a * N ^ s` vanishes modulo the order `N ^ s` of `1 + N`, so `hybridGame s 0` is
   within `5 / 2 ^ n` of the real IND-CPA game `gameOn (validMessages s) (keyGen gen) (encrypt s)`.
3. At `k = s`, `a` masks `m` uniformly in `ZMod (N ^ s)`, so `hybridGame s s` is identical for
   challenge bits `false` and `true`.
4. For each `0 ≤ k < s`, the uniform strict-PPT DCR distinguisher `dcrDistinguisher s k A bit`
   lifts the DCR challenge `y ∈ (ZMod (N ^ 2))ˣ` to `y ^ (N ^ (s - 1 - k)) mod N ^ (s + 1)` and
   multiplies by `(1 + N) ^ (m + a * N ^ (s - k)) * r ^ (N ^ s)`. For all `n ≥ s + 2` (so
   `s < minFac N`), its DCR real game is within `6 / 2 ^ n` of `hybridGame s k` and its DCR
   random game is within `6 / 2 ^ n` of `hybridGame s (k + 1)`.

## Main definitions

* `Cslib.Crypto.DamgardJurik.validMessages`: admissibility predicate `m₀ < N ^ s ∧ m₁ < N ^ s`.
* `Cslib.Crypto.DamgardJurik.dcrDistinguisher`: the uniform strict-PPT DCR distinguisher for the
  `k`-th hybrid step.

## Main results

* `Cslib.Crypto.DamgardJurik.isPPTOn_dcrDistinguisher`: each hybrid distinguisher is uniform
  strict PPT whenever the IND-CPA adversary is.
* `Cslib.Crypto.DamgardJurik.DCR.indcpaOn_damgardJurik`: standard `DCR` implies word-level
  IND-CPA security of Damgård–Jurik encryption for every fixed `s ≥ 1`.

## References

* I. Damgård and M. Jurik, *A Generalisation, a Simplification and Some Applications of Paillier's
  Probabilistic Public-Key System*, PKC 2001.
-/

public section

namespace Cslib.Crypto.DamgardJurik

open Probability Turing.MultiTapeTM BalancedModulus Encryption
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Admissibility and hybrid DCR distinguishers -/

/-- Admissible challenge pairs: both messages are strictly below `N ^ s`. -/
@[expose] def validMessages (s : ℕ) (_n : ℕ) (pk : List Bool) (m₀ m₁ : ℕ) : Bool :=
  decide (m₀ < ofBits pk ^ s ∧ m₁ < ofBits pk ^ s)

/-- Ciphertext assembled in the `k`-th hybrid DCR distinguisher from `(N, m, y, a, r)`:
`(1 + N) ^ m * y ^ (N ^ (s - 1 - k)) * (1 + N) ^ (a * N ^ (s - k)) * r ^ (N ^ s) mod N ^ (s + 1)`.
-/
@[expose] def hybridStepCiphertext (s k N m y a r : ℕ) : ℕ :=
  let M := N ^ (s + 1)
  powMod M (1 + N) m * powMod M y (N ^ (s - 1 - k)) % M *
    powMod M (1 + N) (a * N ^ (s - k)) % M * powMod M r (N ^ s) % M

/-- The `k`-th hybrid DCR distinguisher built from a chosen-message adversary and challenge bit:
on `(N, y)`, run `adversary.choose` on `N`, sample `a < N ^ s` and `r < N`, and pass
`hybridStepCiphertext s k N m y a (unitOrOne N r)` to `adversary.guess`. -/
@[expose] noncomputable def dcrDistinguisher (s k : ℕ) (adversary : AdversaryOf ℕ) (bit : Bool)
    (n : ℕ) (input : ℕ × ℕ) : ProbComp Bool := do
  let choice ← adversary.choose n (encNat input.1)
  if validMessages s n (encNat input.1) (ChoiceOut.msg₀ choice) (ChoiceOut.msg₁ choice) then
    let m := if bit then ChoiceOut.msg₁ choice else ChoiceOut.msg₀ choice
    let a ← ProbComp.sampleModNat (n + (encNat (input.1 ^ s)).length) (input.1 ^ s)
    let r ← ProbComp.sampleModNat (n + (encNat input.1).length) input.1
    adversary.guess n (ChoiceOut.state choice)
      (encNat (hybridStepCiphertext s k input.1 m input.2 a (unitOrOne input.1 r)))
  else
    return false

/-! ### Uniform strict-PPT certificate for the reduction -/

/-- `hybridStepCiphertext s k` is computable in polynomial time for any fixed `s, k`. -/
theorem computableInPolyTime_hybridStepCiphertext {α : Type} {enc : α ↪ List Bool}
    {N m y a r : α → ℕ} (s k : ℕ)
    (hN : ComputableInPolyTime N enc encNat) (hm : ComputableInPolyTime m enc encNat)
    (hy : ComputableInPolyTime y enc encNat) (ha : ComputableInPolyTime a enc encNat)
    (hr : ComputableInPolyTime r enc encNat) :
    ComputableInPolyTime (fun x => hybridStepCiphertext s k (N x) (m x) (y x) (a x) (r x))
      enc encNat := by
  unfold hybridStepCiphertext
  have hM := computableInPolyTime_pow_const hN (s + 1)
  have h1N := ComputableInPolyTime.binary_add' (.const 1) hN
  have hmsg := computableInPolyTime_powMod hM h1N hm
  have hyl := computableInPolyTime_powMod hM hy (computableInPolyTime_pow_const hN (s - 1 - k))
  have hmask := computableInPolyTime_powMod hM h1N
    (.binary_mul' ha (computableInPolyTime_pow_const hN (s - k)))
  have hblind := computableInPolyTime_powMod hM hr (computableInPolyTime_pow_const hN s)
  exact .binary_mod' (.binary_mul' (.binary_mod' (.binary_mul'
    (.binary_mod' (.binary_mul' hmsg hyl) hM) hmask) hM) hblind) hM

/-- The `then` branch of `dcrDistinguisher` (sampling `a, r` and calling `adversary.guess`) is
uniform strict PPT. -/
private theorem isPPTOn_dcrDistinguisher_branch (s k : ℕ) {adversary : AdversaryOf ℕ}
    (hA : adversary.IsPPT encNat) (bit : Bool) :
    IsPPTOn (encProd encModulusChallengeInput (encChoiceOut encNat)) encBool
      (fun p => do
        let m := if bit then ChoiceOut.msg₁ p.2 else ChoiceOut.msg₀ p.2
        let a ← ProbComp.sampleModNat (p.1.1 + (encNat (p.1.2.1 ^ s)).length) (p.1.2.1 ^ s)
        let r ← ProbComp.sampleModNat (p.1.1 + (encNat p.1.2.1).length) p.1.2.1
        adversary.guess p.1.1 (ChoiceOut.state p.2)
          (encNat (hybridStepCiphertext s k p.1.2.1 m p.1.2.2 a (unitOrOne p.1.2.1 r)))) := by
  let EP := encProd encModulusChallengeInput (encChoiceOut encNat)
  let EA := encProd EP encNat
  let ER := encProd EA encNat
  have hp1 := ComputableInPolyTime.fst encModulusChallengeInput (encChoiceOut encNat)
  have hp2 := ComputableInPolyTime.snd encModulusChallengeInput (encChoiceOut encNat)
  have hn := (ComputableInPolyTime.fst encUnary (encProd encNat encNat)).comp hp1
  have hNy := (ComputableInPolyTime.snd encUnary (encProd encNat encNat)).comp hp1
  have hN := (ComputableInPolyTime.fst encNat encNat).comp hNy
  have hy := (ComputableInPolyTime.snd encNat encNat).comp hNy
  have hNs := computableInPolyTime_pow_const hN s
  have hwA := hn.unary_add' ((ComputableInPolyTime.encoding_length encNat).comp hNs)
  have hEA1 := ComputableInPolyTime.fst EP encNat
  have hNA := hN.comp hEA1
  have hwR := (hn.comp hEA1).unary_add' ((ComputableInPolyTime.encoding_length encNat).comp hNA)
  have hER1 := ComputableInPolyTime.fst EA encNat
  have hEP_R := hEA1.comp hER1
  have hN_R := hN.comp hEP_R
  have hy_R := hy.comp hEP_R
  have ha_R := (ComputableInPolyTime.snd EP encNat).comp hER1
  have hr_R := ComputableInPolyTime.snd EA encNat
  have hmsgs := (ComputableInPolyTime.fst (encProd encNat encNat) encBits).comp (hp2.comp hEP_R)
  have hm0 := (ComputableInPolyTime.fst encNat encNat).comp hmsgs
  have hm1 := (ComputableInPolyTime.snd encNat encNat).comp hmsgs
  have hm : ComputableInPolyTime
      (fun q : (((ℕ × ℕ × ℕ) × ChoiceOut ℕ) × ℕ) × ℕ =>
        if bit then ChoiceOut.msg₁ q.1.1.2 else ChoiceOut.msg₀ q.1.1.2) ER encNat := by
    cases bit <;> assumption
  have hct := computableInPolyTime_hybridStepCiphertext s k hN_R hm hy_R ha_R
    (computableInPolyTime_unitOrOne hN_R hr_R)
  have hst := (ComputableInPolyTime.snd (encProd encNat encNat) encBits).comp (hp2.comp hEP_R)
  have hguess : IsPPTOn ER encBool (fun q =>
      adversary.guess q.1.1.1.1 (ChoiceOut.state q.1.1.2)
        (encNat (hybridStepCiphertext s k q.1.1.1.2.1
          (if bit then ChoiceOut.msg₁ q.1.1.2 else ChoiceOut.msg₀ q.1.1.2)
          q.1.1.1.2.2 q.1.2 (unitOrOne q.1.1.1.2.1 q.2)))) :=
    hA.guess.preprocess ((hn.comp hEP_R).prod (hst.prod hct.encoding_comp))
  exact (isPPTOn_sampleModNat hwA hNs).bind_with
    ((isPPTOn_sampleModNat hwR hNA).bind_with hguess)

/-- Each hybrid DCR distinguisher is uniform strict PPT whenever the adversary is. -/
theorem isPPTOn_dcrDistinguisher (s k : ℕ) {adversary : AdversaryOf ℕ}
    (hA : adversary.IsPPT encNat) (bit : Bool) :
    IsPPTOn encModulusChallengeInput encBool
      (fun input => dcrDistinguisher s k adversary bit input.1 input.2) := by
  let EP := encProd encModulusChallengeInput (encChoiceOut encNat)
  have hN_in := (ComputableInPolyTime.fst encNat encNat).comp
    (ComputableInPolyTime.snd encUnary (encProd encNat encNat))
  have hp1 := ComputableInPolyTime.fst encModulusChallengeInput (encChoiceOut encNat)
  have hp2 := ComputableInPolyTime.snd encModulusChallengeInput (encChoiceOut encNat)
  have hN := hN_in.comp hp1
  have hNs := computableInPolyTime_pow_const hN s
  have hmsgs := (ComputableInPolyTime.fst (encProd encNat encNat) encBits).comp hp2
  have hm0 := (ComputableInPolyTime.fst encNat encNat).comp hmsgs
  have hm1 := (ComputableInPolyTime.snd encNat encNat).comp hmsgs
  have hvalidStep : ComputableInPolyTime
      (fun p : (ℕ × ℕ × ℕ) × ChoiceOut ℕ =>
        validMessages s p.1.1 (encNat p.1.2.1) (ChoiceOut.msg₀ p.2) (ChoiceOut.msg₁ p.2))
      EP encBool := by
    simpa only [validMessages, ofBits_encNat, Function.comp_def] using
      ComputableInPolyTime.decide_and
        (ComputableInPolyTime.binary_lt' hm0 hNs)
        (ComputableInPolyTime.binary_lt' hm1 hNs)
  refine (hA.choose.on.preprocess
    (prepare := fun input : ℕ × ℕ × ℕ => (input.1, encNat input.2.1))
    ((ComputableInPolyTime.fst encUnary (encProd encNat encNat)).prod
      hN_in.encoding_comp)).bind_with
    (IsPPTOn.cond hvalidStep (isPPTOn_dcrDistinguisher_branch s k hA bit)
      (ComputableInPolyTime.const false).isPPTOn)

/-! ### Ideal hybrid games -/

/-- Ideal ciphertext in the `k`-th hybrid: least representative of
`(1 + N) ^ (m + a * N ^ (s - k)) * r ^ (N ^ s)` in `ZMod (N ^ (s + 1))`. -/
private def idealCiphertext (s k N m a r : ℕ) : ℕ :=
  ((1 + (N : ZMod (N ^ (s + 1)))) ^ (m + a * N ^ (s - k)) *
    (r : ZMod (N ^ (s + 1))) ^ N ^ s).val

/-- The `k`-th ideal hybrid game (`0 ≤ k ≤ s`). -/
private noncomputable def hybridGame (s k : ℕ) (gen : ℕ → ProbComp Desc)
    (adversary : AdversaryOf ℕ) (bit : Bool) (n : ℕ) : Game :=
  (ProbComp.eval (gen n)).bind fun d =>
    (ProbComp.eval (adversary.choose n (encNat d.modulus))).bind fun choice =>
      if validMessages s n (encNat d.modulus) (ChoiceOut.msg₀ choice) (ChoiceOut.msg₁ choice) then
        let m := if bit then ChoiceOut.msg₁ choice else ChoiceOut.msg₀ choice
        (PMF.uniformOfFintype (ZMod (d.modulus ^ s))).bind fun a =>
          (PMF.uniformOfFintype (ZMod d.modulus)ˣ).bind fun r =>
            ProbComp.eval (adversary.guess n (ChoiceOut.state choice)
              (encNat (idealCiphertext s k d.modulus m a.val (r : ZMod d.modulus).val)))
      else
        PMF.pure false

/-- At `k = 0`, `idealCiphertext` agrees with `ciphertext` (independent of `a`). -/
private theorem idealCiphertext_zero {N : ℕ} (hN : N ≠ 0) (s m a r : ℕ) :
    idealCiphertext s 0 N m a r = ciphertext s N m r := by
  have hM : N ^ (s + 1) ≠ 0 := pow_ne_zero (s + 1) hN
  have : NeZero (N ^ (s + 1)) := ⟨hM⟩
  have hpow : (1 + (N : ZMod (N ^ (s + 1)))) ^ (m + a * N ^ s) =
      (1 + (N : ZMod (N ^ (s + 1)))) ^ m := by
    rw [pow_add (1 + (N : ZMod (N ^ (s + 1)))) m (a * N ^ s), mul_comm a, pow_mul,
      one_add_pow_pow_eq_one, one_pow, mul_one]
  rw [idealCiphertext, Nat.sub_zero, hpow, ← natCast_ciphertext hN, ZMod.val_natCast,
    Nat.mod_eq_of_lt (show ciphertext s N m r < N ^ (s + 1) from
      Nat.mod_lt _ (Nat.pos_of_ne_zero hM))]

/-- At `k = s`, adding a uniform `a : ZMod (N ^ s)` completely hides `m`. -/
private theorem hybridGame_top_false_eq_true (s : ℕ) (gen : ℕ → ProbComp Desc)
    (adversary : AdversaryOf ℕ) (n : ℕ) :
    hybridGame s s gen adversary false n = hybridGame s s gen adversary true n := by
  have hinner : ∀ (d : Desc) (state : List Bool) (m : ℕ),
      (PMF.uniformOfFintype (ZMod (d.modulus ^ s))).bind (fun a =>
        (PMF.uniformOfFintype (ZMod d.modulus)ˣ).bind fun r =>
          ProbComp.eval (adversary.guess n state
            (encNat (idealCiphertext s s d.modulus m a.val (r : ZMod d.modulus).val)))) =
      (PMF.uniformOfFintype (ZMod (d.modulus ^ s))).bind (fun a =>
        (PMF.uniformOfFintype (ZMod d.modulus)ˣ).bind fun r =>
          ProbComp.eval (adversary.guess n state
            (encNat (idealCiphertext s s d.modulus 0 a.val (r : ZMod d.modulus).val)))) := by
    intro d state m
    have : NeZero (d.modulus ^ s) := ⟨pow_ne_zero s (NeZero.ne d.modulus)⟩
    relabel_uniform (Equiv.addLeft (m : ZMod (d.modulus ^ s))) with a
    congr 1 with r : 1
    simp only [Equiv.coe_addLeft, idealCiphertext, Nat.sub_self, pow_zero, mul_one, zero_add]
    have hexp : (1 + (d.modulus : ZMod (d.modulus ^ (s + 1)))) ^ (m + a.val) =
        (1 + (d.modulus : ZMod (d.modulus ^ (s + 1)))) ^ ((m : ZMod (d.modulus ^ s)) + a).val := by
      rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_add_mod,
        ← pow_eq_pow_mod (m + a.val) (one_add_pow_pow_eq_one d.modulus s)]
    rw [hexp]
  unfold hybridGame
  refine congrArg _ (funext fun d => congrArg _ (funext fun choice => ?_))
  by_cases hv : validMessages s n (encNat d.modulus)
      (ChoiceOut.msg₀ choice) (ChoiceOut.msg₁ choice) = true
  · simp only [hv, ↓reduceIte, Bool.false_eq_true]
    exact (hinner d _ _).trans (hinner d _ _).symm
  · simp only [hv, Bool.false_eq_true, ↓reduceIte]

/-- Hop 0: the real IND-CPA game is within `5 / 2 ^ n` of `hybridGame s 0`. -/
private theorem advantage_gameOn_hybridZero_le (s : ℕ) {gen : ℕ → ProbComp Desc}
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (adversary : AdversaryOf ℕ) (bit : Bool) (n : ℕ) :
    Game.advantage
        (ProbComp.eval (gameOn (validMessages s) (keyGen gen) (encrypt s) adversary bit n))
        (hybridGame s 0 gen adversary bit n) ≤
      5 / 2 ^ n := by
  simp only [gameOn, keyGen, encrypt, hybridGame, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind, apply_ite ProbComp.eval, ofBits_encNat]
  refine Game.advantage_bind_le_of_support _ _ _ fun d hd =>
    Game.advantage_bind_le_nnreal _ _ _ fun choice => ?_
  by_cases hv : validMessages s n (encNat d.modulus)
      (ChoiceOut.msg₀ choice) (ChoiceOut.msg₁ choice) = true
  · simp only [hv, ↓reduceIte, idealCiphertext_zero (NeZero.ne d.modulus), PMF.bind_const]
    let m := if bit then ChoiceOut.msg₁ choice else ChoiceOut.msg₀ choice
    let K : ℕ → Game := fun x => ProbComp.eval (adversary.guess n (ChoiceOut.state choice)
      (encNat (ciphertext s d.modulus m (unitOrOne d.modulus x))))
    convert Game.advantage_sampleModNat_units_le
      d.property.prime_fst d.property.prime_snd d.property.fst_ne_snd
      (hsize n d hd).1 (hsize n d hd).2 K using 2
    exact congrArg _ (funext fun r => by simp only [K, m, unitOrOne_val_coe_unit])
  · simp only [hv, Bool.false_eq_true, ↓reduceIte, Game.advantage_self, zero_le]

/-! ### Statistical and algebraic lemmas for each hybrid step -/

/-- Replacing the two `sampleModNat` draws `(a, r)` in `dcrDistinguisher` by exact uniform
`(a : ZMod (N ^ s), r : (ZMod N)ˣ)` changes advantage by at most `6 / 2 ^ n`. -/
private theorem advantage_sampleModNat_pair_le (s : ℕ) (d : Desc) (n : ℕ)
    (hsize : n ≤ d.p.size ∧ n ≤ d.q.size) (cont : ℕ → ℕ → Game) :
    Game.advantage
      ((ProbComp.eval (ProbComp.sampleModNat (n + (encNat (d.modulus ^ s)).length)
        (d.modulus ^ s))).bind fun a =>
        (ProbComp.eval (ProbComp.sampleModNat (n + (encNat d.modulus).length)
          d.modulus)).bind fun r => cont a r)
      ((PMF.uniformOfFintype (ZMod (d.modulus ^ s))).bind fun a =>
        (PMF.uniformOfFintype (ZMod d.modulus)ˣ).bind fun r =>
          cont a.val (r : ZMod d.modulus).val) ≤
      6 / 2 ^ n := by
  have : NeZero (d.modulus ^ s) := ⟨pow_ne_zero s (NeZero.ne d.modulus)⟩
  let lhs : Game :=
    (ProbComp.eval (ProbComp.sampleModNat (n + (encNat (d.modulus ^ s)).length)
      (d.modulus ^ s))).bind fun a =>
      (ProbComp.eval (ProbComp.sampleModNat (n + (encNat d.modulus).length)
        d.modulus)).bind fun r => cont a r
  let mid : Game := (PMF.uniformOfFintype (ZMod (d.modulus ^ s))).bind fun a =>
    (ProbComp.eval (ProbComp.sampleModNat (n + (encNat d.modulus).length) d.modulus)).bind
      fun r => cont a.val r
  let rhs : Game := (PMF.uniformOfFintype (ZMod (d.modulus ^ s))).bind fun a =>
    (PMF.uniformOfFintype (ZMod d.modulus)ˣ).bind fun r => cont a.val (r : ZMod d.modulus).val
  have h1 : Game.advantage lhs mid ≤ 1 / 2 ^ n := by
    let g : ℕ → Game := fun a =>
      (ProbComp.eval (ProbComp.sampleModNat (n + (encNat d.modulus).length) d.modulus)).bind
        fun r => cont a r
    have hsmp := Game.advantage_bind_sampleModNat_fin_le
      (n + (encNat (d.modulus ^ s)).length) (d.modulus ^ s) g
    rw [Probability.PMF.uniformOfFintype_fin_bind (M := d.modulus ^ s) (f := g)] at hsmp
    refine hsmp.trans ?_
    rw [encNat_apply, Nat.size_eq_bits_len, div_le_div_iff₀ (by positivity) (by positivity),
      one_mul, pow_add, mul_comm ((2 : ℝ≥0) ^ n)]
    gcongr
    exact_mod_cast (Nat.lt_size_self (d.modulus ^ s)).le
  have h2 : Game.advantage mid rhs ≤ 5 / 2 ^ n :=
    Game.advantage_bind_le_nnreal _ _ _ fun a =>
      Game.advantage_sampleModNat_units_le
        d.property.prime_fst d.property.prime_snd d.property.fst_ne_snd
        hsize.1 hsize.2 (cont a.val)
  calc Game.advantage lhs rhs
      ≤ Game.advantage lhs mid + Game.advantage mid rhs := Game.advantage_triangle lhs mid rhs
    _ ≤ 1 / 2 ^ n + 5 / 2 ^ n := add_le_add h1 h2
    _ = 6 / 2 ^ n := by ring

/-- Algebraic reduction of `hybridStepCiphertext` in `ZMod (N ^ (s + 1))`. -/
private theorem hybridStepCiphertext_eq_val {N : ℕ} (hN : N ≠ 0) (s k m y a r : ℕ) :
    hybridStepCiphertext s k N m y a r =
      ((1 + (N : ZMod (N ^ (s + 1)))) ^ m * (y : ZMod (N ^ (s + 1))) ^ N ^ (s - 1 - k) *
        (1 + (N : ZMod (N ^ (s + 1)))) ^ (a * N ^ (s - k)) *
        (r : ZMod (N ^ (s + 1))) ^ N ^ s).val := by
  have hM : N ^ (s + 1) ≠ 0 := pow_ne_zero (s + 1) hN
  have : NeZero (N ^ (s + 1)) := ⟨hM⟩
  rw [← Nat.mod_eq_of_lt (show hybridStepCiphertext s k N m y a r < N ^ (s + 1) from
    Nat.mod_lt _ (Nat.pos_of_ne_zero hM)), ← ZMod.val_natCast (n := N ^ (s + 1))]
  congr 1
  simp only [hybridStepCiphertext, powMod_of_ne_zero hM, ZMod.natCast_mod, Nat.cast_mul,
    Nat.cast_pow, Nat.cast_add, Nat.cast_one]

/-- Raising `liftUnitFromSq N s y` to `N ^ (s - 1 - k)` splits into its `(1 + N)`-factor and its
blinding factor. -/
private theorem liftUnitFromSq_pow_eq {N s k : ℕ} [NeZero N] (hn : 1 < N) (hs : s < N.minFac)
    (hcop : N.Coprime N.totient) (y : (ZMod (N ^ 2))ˣ) :
    let p := (unitsEquiv N s hn hs hcop).symm (liftUnitFromSq N s y)
    ((y : ZMod (N ^ 2)).val : ZMod (N ^ (s + 1))) ^ N ^ (s - 1 - k) =
      (1 + (N : ZMod (N ^ (s + 1)))) ^ ((Multiplicative.toAdd p.1).val * N ^ (s - 1 - k)) *
        (((p.2 ^ N ^ (s - 1 - k) : (ZMod N)ˣ) : ZMod N).val : ZMod (N ^ (s + 1))) ^ N ^ s := by
  intro p
  set e := unitsEquiv N s hn hs hcop
  set i : ZMod (N ^ s) := Multiplicative.toAdd p.1
  set t : (ZMod N)ˣ := p.2
  have hlift : ((y : ZMod (N ^ 2)).val : ZMod (N ^ (s + 1))) = (e (Multiplicative.ofAdd i, t)) := by
    have hpe : e (Multiplicative.ofAdd i, t) = liftUnitFromSq N s y := by
      simp only [i, t, ofAdd_toAdd, Prod.mk.eta, p, e, MulEquiv.apply_symm_apply]
    rw [hpe, coe_liftUnitFromSq]
  rw [hlift, ← Units.val_pow_eq_pow_val, ← map_pow]
  have h1 : (e ((Multiplicative.ofAdd i, t) ^ N ^ (s - 1 - k)) : ZMod (N ^ (s + 1))) =
      (oneAddPowHom N s (Multiplicative.ofAdd i) ^ N ^ (s - 1 - k) : (ZMod (N ^ (s + 1)))ˣ) *
        (powSelfPowHom N s (t ^ N ^ (s - 1 - k)) : (ZMod (N ^ (s + 1)))ˣ) := by
    rw [Prod.pow_def, unitsEquiv_apply, Units.val_mul, map_pow]
  rw [h1, Units.val_pow_eq_pow_val, coe_oneAddPowHom, toAdd_ofAdd, ← pow_mul,
    powSelfPowHom_apply, Units.val_pow_eq_pow_val, coe_liftUnit]

/-- Exponent-relabeling identity for powers of `1 + N` in `ZMod (N ^ (s + 1))`. -/
private theorem pow_one_add_hybrid_shift {N s k : ℕ} [NeZero N] (hk : k < s)
    (m : ℕ) (i a : ZMod (N ^ s)) :
    (1 + (N : ZMod (N ^ (s + 1)))) ^ m *
      (1 + (N : ZMod (N ^ (s + 1)))) ^ (i.val * N ^ (s - 1 - k)) *
      (1 + (N : ZMod (N ^ (s + 1)))) ^ (a.val * N ^ (s - k)) =
    (1 + (N : ZMod (N ^ (s + 1)))) ^
      (m + i.val % N * N ^ (s - 1 - k) +
        (((i.val / N : ℕ) : ZMod (N ^ s)) + a).val * N ^ (s - k)) := by
  have : NeZero (N ^ s) := ⟨pow_ne_zero s (NeZero.ne N)⟩
  rw [← pow_add, ← pow_add, pow_eq_pow_mod _ (one_add_pow_pow_eq_one N s)]
  symm
  rw [pow_eq_pow_mod _ (one_add_pow_pow_eq_one N s)]
  congr 1
  have hpow : N * N ^ (s - 1 - k) = N ^ (s - k) := by
    rw [← pow_succ', show s - 1 - k + 1 = s - k by omega]
  have hmod : (((i.val / N : ℕ) : ZMod (N ^ s)) + a).val * N ^ (s - k) % N ^ s =
      (i.val / N + a.val) * N ^ (s - k) % N ^ s := by
    rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_add_mod, Nat.mod_mul_mod]
  rw [Nat.add_mod, hmod, ← Nat.add_mod]
  congr 1
  have hdiv : i.val = i.val % N + N * (i.val / N) := (Nat.mod_add_div i.val N).symm
  calc m + i.val % N * N ^ (s - 1 - k) + (i.val / N + a.val) * N ^ (s - k)
      = m + (i.val % N + N * (i.val / N)) * N ^ (s - 1 - k) + a.val * N ^ (s - k) := by
        rw [add_mul, ← hpow]; ring
    _ = m + i.val * N ^ (s - 1 - k) + a.val * N ^ (s - k) := by rw [← hdiv]

/-- Pointwise algebraic identity for `hybridStepCiphertext` under `unitsEquiv`: shifting `a` by
`i.val / N` and `r` by `t ^ (N ^ (s - 1 - k))` turns `hybridStepCiphertext` into
`idealCiphertext` with message shifted by `(i.val % N) * N ^ (s - 1 - k)`. -/
private theorem hybridStepCiphertext_relabel {N s k : ℕ} [NeZero N] (hn : 1 < N)
    (hs1 : 1 ≤ s) (hs : s < N.minFac) (hcop : N.Coprime N.totient) (hk : k < s)
    (m : ℕ) (y : (ZMod (N ^ 2))ˣ) (a : ZMod (N ^ s)) (r : (ZMod N)ˣ) :
    let p := (unitsEquiv N s hn hs hcop).symm (liftUnitFromSq N s y)
    let i : ZMod (N ^ s) := Multiplicative.toAdd p.1
    let t : (ZMod N)ˣ := p.2
    hybridStepCiphertext s k N m (y : ZMod (N ^ 2)).val a.val (r : ZMod N).val =
      idealCiphertext s k N
        (m + (Multiplicative.toAdd ((Paillier.unitsEquiv N hcop).symm y).1).val *
          N ^ (s - 1 - k))
        (((i.val / N : ℕ) : ZMod (N ^ s)) + a).val
        ((t ^ N ^ (s - 1 - k) * r : (ZMod N)ˣ) : ZMod N).val := by
  intro p i t
  have hu : (Multiplicative.toAdd ((Paillier.unitsEquiv N hcop).symm y).1).val = i.val % N := by
    rw [← natCast_val_fst_symm_unitsEquiv_liftUnitFromSq N s hs1 hn hs hcop y, ZMod.val_natCast]
  have hblind :
      (((t ^ N ^ (s - 1 - k) : (ZMod N)ˣ) : ZMod N).val : ZMod (N ^ (s + 1))) ^ N ^ s *
        ((r : ZMod N).val : ZMod (N ^ (s + 1))) ^ N ^ s =
      (((t ^ N ^ (s - 1 - k) * r : (ZMod N)ˣ) : ZMod N).val : ZMod (N ^ (s + 1))) ^ N ^ s := by
    have hm := congrArg Units.val (map_mul (powSelfPowHom N s) (t ^ N ^ (s - 1 - k)) r).symm
    simpa only [powSelfPowHom_apply, Units.val_mul, Units.val_pow_eq_pow_val, coe_liftUnit] using hm
  rw [hybridStepCiphertext_eq_val (NeZero.ne N), idealCiphertext, hu,
    liftUnitFromSq_pow_eq hn hs hcop y]
  congr 1
  calc (1 + (N : ZMod (N ^ (s + 1)))) ^ m *
          ((1 + (N : ZMod (N ^ (s + 1)))) ^ (i.val * N ^ (s - 1 - k)) *
            (((t ^ N ^ (s - 1 - k) : (ZMod N)ˣ) : ZMod N).val : ZMod (N ^ (s + 1))) ^ N ^ s) *
          (1 + (N : ZMod (N ^ (s + 1)))) ^ (a.val * N ^ (s - k)) *
          ((r : ZMod N).val : ZMod (N ^ (s + 1))) ^ N ^ s
      = ((1 + (N : ZMod (N ^ (s + 1)))) ^ m *
          (1 + (N : ZMod (N ^ (s + 1)))) ^ (i.val * N ^ (s - 1 - k)) *
          (1 + (N : ZMod (N ^ (s + 1)))) ^ (a.val * N ^ (s - k))) *
          ((((t ^ N ^ (s - 1 - k) : (ZMod N)ˣ) : ZMod N).val : ZMod (N ^ (s + 1))) ^ N ^ s *
            ((r : ZMod N).val : ZMod (N ^ (s + 1))) ^ N ^ s) := by ring
    _ = _ := by rw [pow_one_add_hybrid_shift hk m i a, hblind]

/-- Key distributional identity: for any fixed DCR challenge `y : (ZMod (N ^ 2))ˣ`,
averaging `hybridStepCiphertext s k N m y.val a r` over uniform `(a, r)` absorbs both the
higher-order `(1 + N)`-digits and the blinding factor of `y`, leaving only `y`'s Paillier
`(1 + N)`-exponent scaled by `N ^ (s - 1 - k)`. -/
private theorem bind_uniform_hybridStepCiphertext (d : Desc) {s k : ℕ} (hs1 : 1 ≤ s)
    (hs : s < d.modulus.minFac) (hk : k < s) (m : ℕ) (y : (ZMod (d.modulus ^ 2))ˣ)
    (K : ℕ → Game) :
    (PMF.uniformOfFintype (ZMod (d.modulus ^ s))).bind (fun a =>
      (PMF.uniformOfFintype (ZMod d.modulus)ˣ).bind fun r =>
        K (hybridStepCiphertext s k d.modulus m (y : ZMod (d.modulus ^ 2)).val
          a.val (unitOrOne d.modulus (r : ZMod d.modulus).val))) =
    (PMF.uniformOfFintype (ZMod (d.modulus ^ s))).bind (fun a =>
      (PMF.uniformOfFintype (ZMod d.modulus)ˣ).bind fun r =>
        K (idealCiphertext s k d.modulus
          (m + (Multiplicative.toAdd ((Paillier.unitsEquiv d.modulus d.coprime_totient).symm
            y).1).val * d.modulus ^ (s - 1 - k))
          a.val (r : ZMod d.modulus).val)) := by
  have : NeZero (d.modulus ^ s) := ⟨pow_ne_zero s (NeZero.ne d.modulus)⟩
  let p := (unitsEquiv d.modulus s d.one_lt_modulus hs d.coprime_totient).symm
    (liftUnitFromSq d.modulus s y)
  relabel_uniform (Equiv.addLeft (((Multiplicative.toAdd p.1).val / d.modulus : ℕ) :
    ZMod (d.modulus ^ s))) with a
  relabel_uniform (Equiv.mulLeft (p.2 ^ d.modulus ^ (s - 1 - k))) with r
  congr 1
  simp only [Equiv.coe_addLeft, Equiv.coe_mulLeft, unitOrOne_val_coe_unit]
  exact hybridStepCiphertext_relabel d.one_lt_modulus hs1 hs d.coprime_totient hk m y a r

/-- Shared outer reduction wrapper for comparing either DCR game of `dcrDistinguisher s k`
against an ideal hybrid game `hybridGame s kTarget`. -/
private theorem advantage_dcrDistinguisher_hybridGame_le {s k kTarget : ℕ}
    {gen : ℕ → ProbComp Desc}
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (challenge : (d : Desc) → (ZMod (d.modulus ^ 2))ˣ → (ZMod (d.modulus ^ 2))ˣ)
    (adversary : AdversaryOf ℕ) (bit : Bool) (n : ℕ)
    (hcore : ∀ d ∈ (ProbComp.eval (gen n)).support, ∀ (m : ℕ) (K : ℕ → Game),
      (PMF.uniformOfFintype (ZMod (d.modulus ^ 2))ˣ).bind (fun u =>
        (PMF.uniformOfFintype (ZMod (d.modulus ^ s))).bind fun a =>
          (PMF.uniformOfFintype (ZMod d.modulus)ˣ).bind fun r =>
            K (hybridStepCiphertext s k d.modulus m
              ((challenge d u : (ZMod (d.modulus ^ 2))ˣ) : ZMod (d.modulus ^ 2)).val
              a.val (unitOrOne d.modulus (r : ZMod d.modulus).val))) =
      (PMF.uniformOfFintype (ZMod (d.modulus ^ s))).bind (fun c =>
        (PMF.uniformOfFintype (ZMod d.modulus)ˣ).bind fun r =>
          K (idealCiphertext s kTarget d.modulus m c.val (r : ZMod d.modulus).val))) :
    Game.advantage
        (Game.withSetup (ProbComp.eval (gen n)) fun d => do
          let u ← ProbComp.uniform (ZMod (d.modulus ^ 2))ˣ
          dcrDistinguisher s k adversary bit n
            (d.modulus, ((challenge d u : (ZMod (d.modulus ^ 2))ˣ) : ZMod (d.modulus ^ 2)).val))
        (hybridGame s kTarget gen adversary bit n) ≤
      6 / 2 ^ n := by
  simp only [Game.withSetup, dcrDistinguisher, hybridGame, ProbComp.eval_bind,
    ProbComp.eval_uniform, ProbComp.eval_pure, apply_ite ProbComp.eval]
  refine Game.advantage_bind_le_of_support _ _ _ fun d hd => ?_
  rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod (d.modulus ^ 2))ˣ)]
  refine Game.advantage_bind_le_nnreal _ _ _ fun choice => ?_
  by_cases hv : validMessages s n (encNat d.modulus)
      (ChoiceOut.msg₀ choice) (ChoiceOut.msg₁ choice) = true
  · simp only [hv, ↓reduceIte]
    let m := if bit then ChoiceOut.msg₁ choice else ChoiceOut.msg₀ choice
    let K : ℕ → Game := fun ct =>
      ProbComp.eval (adversary.guess n (ChoiceOut.state choice) (encNat ct))
    rw [← hcore d hd m K]
    exact Game.advantage_bind_le_nnreal _ _ _ fun u =>
      advantage_sampleModNat_pair_le s d n (hsize n d hd) (fun a r =>
        K (hybridStepCiphertext s k d.modulus m
          ((challenge d u : (ZMod (d.modulus ^ 2))ˣ) : ZMod (d.modulus ^ 2)).val
          a (unitOrOne d.modulus r)))
  · simp only [hv, Bool.false_eq_true, ↓reduceIte, PMF.bind_const, Game.advantage_self, zero_le]

/-- Real-world hop: for `n ≥ s + 2` and `k < s`, `dcrRealGame` of `dcrDistinguisher s k` is
within `6 / 2 ^ n` of `hybridGame s k`. -/
private theorem advantage_dcrRealGame_hybridGame_le {s k : ℕ} (hs1 : 1 ≤ s) (hk : k < s)
    {gen : ℕ → ProbComp Desc}
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (adversary : AdversaryOf ℕ) (bit : Bool) {n : ℕ} (hn : s + 2 ≤ n) :
    Game.advantage
        (dcrRealGame (fun n => ProbComp.eval (gen n)) (dcrDistinguisher s k adversary bit) n)
        (hybridGame s k gen adversary bit n) ≤
      6 / 2 ^ n := by
  refine advantage_dcrDistinguisher_hybridGame_le hsize
    (fun d s₀ => s₀ ^ d.modulus) adversary bit n fun d hd m K => ?_
  have hmin : s < d.modulus.minFac := lt_minFac_modulus_of_size hn (hsize n d hd)
  have hstep : ∀ s₀ : (ZMod (d.modulus ^ 2))ˣ,
      (PMF.uniformOfFintype (ZMod (d.modulus ^ s))).bind (fun a =>
        (PMF.uniformOfFintype (ZMod d.modulus)ˣ).bind fun r =>
          K (hybridStepCiphertext s k d.modulus m
            ((s₀ ^ d.modulus : (ZMod (d.modulus ^ 2))ˣ) : ZMod (d.modulus ^ 2)).val
            a.val (unitOrOne d.modulus (r : ZMod d.modulus).val))) =
      (PMF.uniformOfFintype (ZMod (d.modulus ^ s))).bind (fun a =>
        (PMF.uniformOfFintype (ZMod d.modulus)ˣ).bind fun r =>
          K (idealCiphertext s k d.modulus m a.val (r : ZMod d.modulus).val)) := fun s₀ => by
    rw [bind_uniform_hybridStepCiphertext d hs1 hmin hk m (s₀ ^ d.modulus) K]
    have hsymm : ((Paillier.unitsEquiv d.modulus d.coprime_totient).symm (s₀ ^ d.modulus)).1 =
        1 := by
      have hEq : s₀ ^ d.modulus = Paillier.unitsEquiv d.modulus d.coprime_totient
          (1, ZMod.unitsMap (dvd_pow_self d.modulus two_ne_zero) s₀) := by
        change s₀ ^ d.modulus =
          Paillier.oneAddPowHom d.modulus 1 *
            Paillier.powSelfHom d.modulus
              (ZMod.unitsMap (dvd_pow_self d.modulus two_ne_zero) s₀)
        rw [map_one, one_mul, Paillier.powSelfHom_unitsMap]
      rw [hEq, MulEquiv.symm_apply_apply]
    simp only [hsymm, toAdd_one, ZMod.val_zero, zero_mul, add_zero]
  simp_rw [hstep, PMF.bind_const]

/-- Random-world hop: for `n ≥ s + 2` and `k < s`, `dcrRandomGame` of `dcrDistinguisher s k` is
within `6 / 2 ^ n` of `hybridGame s (k + 1)`. -/
private theorem advantage_dcrRandomGame_hybridGame_le {s k : ℕ} (hs1 : 1 ≤ s) (hk : k < s)
    {gen : ℕ → ProbComp Desc}
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (adversary : AdversaryOf ℕ) (bit : Bool) {n : ℕ} (hn : s + 2 ≤ n) :
    Game.advantage
        (dcrRandomGame (fun n => ProbComp.eval (gen n)) (dcrDistinguisher s k adversary bit) n)
        (hybridGame s (k + 1) gen adversary bit n) ≤
      6 / 2 ^ n := by
  refine advantage_dcrDistinguisher_hybridGame_le hsize
    (fun _ y => y) adversary bit n fun d hd m K => ?_
  have hmin : s < d.modulus.minFac := lt_minFac_modulus_of_size hn (hsize n d hd)
  simp_rw [bind_uniform_hybridStepCiphertext d hs1 hmin hk m _ K]
  rw [← Probability.PMF.uniformOfFintype_map_equiv
      (Paillier.unitsEquiv d.modulus d.coprime_totient).toEquiv,
    PMF.bind_map, ← Probability.PMF.uniformOfFintype_prod, PMF.bind_bind]
  simp only [PMF.bind_map, Function.comp_def, MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe,
    MulEquiv.symm_apply_apply, PMF.bind_const]
  rw [← Probability.PMF.uniformOfFintype_map_equiv Multiplicative.ofAdd, PMF.bind_map]
  have hexp : ∀ (u : ZMod d.modulus) (a : ZMod (d.modulus ^ s)) (r : (ZMod d.modulus)ˣ),
      idealCiphertext s k d.modulus (m + u.val * d.modulus ^ (s - 1 - k)) a.val
          (r : ZMod d.modulus).val =
        idealCiphertext s (k + 1) d.modulus m
          ((u.val + d.modulus * a.val : ℕ) : ZMod (d.modulus ^ s)).val
          (r : ZMod d.modulus).val := fun u a r => by
    simp only [idealCiphertext]
    congr 2
    rw [pow_eq_pow_mod _ (one_add_pow_pow_eq_one d.modulus s)]
    symm
    rw [pow_eq_pow_mod _ (one_add_pow_pow_eq_one d.modulus s)]
    congr 1
    have hsub : s - (k + 1) = s - 1 - k := by omega
    have hpow : d.modulus * d.modulus ^ (s - 1 - k) = d.modulus ^ (s - k) := by
      rw [← pow_succ', show s - 1 - k + 1 = s - k by omega]
    rw [hsub, ZMod.val_natCast, Nat.add_mod, Nat.mod_mul_mod, ← Nat.add_mod]
    congr 1
    rw [← hpow]
    ring
  simp only [Function.comp_def, toAdd_ofAdd, hexp]
  exact bind_uniform_add_mul_modulus d.modulus s hs1 fun c =>
    (PMF.uniformOfFintype (ZMod d.modulus)ˣ).bind fun r =>
      K (idealCiphertext s (k + 1) d.modulus m c.val (r : ZMod d.modulus).val)

/-! ### Hybrid induction and headline IND-CPA theorem -/

private theorem negligible_of_eventually_le {f g : ℕ → ℝ≥0} (hg : Negligible g)
    (hle : ∀ᶠ n in Filter.atTop, f n ≤ g n) : Negligible f := by
  intro d
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hg d)
    (Filter.Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hle] with n hn
  exact mul_le_mul_of_nonneg_left hn zero_le

private theorem advantage_three_hop_le {g₀ g₁ g₂ g₃ : Game} {ε₁ ε₂ : ℝ≥0}
    (h1 : Game.advantage g₁ g₀ ≤ ε₁) (h2 : Game.advantage g₂ g₃ ≤ ε₂) :
    Game.advantage g₀ g₃ ≤ ε₁ + Game.advantage g₁ g₂ + ε₂ := by
  have h1' : Game.advantage g₀ g₁ ≤ ε₁ := by rwa [Game.advantage_comm]
  calc Game.advantage g₀ g₃
      ≤ Game.advantage g₀ g₁ + Game.advantage g₁ g₃ := Game.advantage_triangle g₀ g₁ g₃
    _ ≤ ε₁ + (Game.advantage g₁ g₂ + Game.advantage g₂ g₃) :=
        add_le_add h1' (Game.advantage_triangle g₁ g₂ g₃)
    _ ≤ ε₁ + (Game.advantage g₁ g₂ + ε₂) := add_le_add le_rfl (add_le_add le_rfl h2)
    _ = ε₁ + Game.advantage g₁ g₂ + ε₂ := (add_assoc _ _ _).symm

/-- One hybrid step from `k` to `k + 1` has negligible advantage under `DCR`. -/
private theorem negligible_hybrid_step {s k : ℕ} (hs1 : 1 ≤ s) (hk : k < s)
    {gen : ℕ → ProbComp Desc}
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hDCR : DCR fun n => ProbComp.eval (gen n))
    {adversary : AdversaryOf ℕ} (hA : adversary.IsPPT encNat) (bit : Bool) :
    Negligible fun n => Game.advantage
      (hybridGame s k gen adversary bit n) (hybridGame s (k + 1) gen adversary bit n) := by
  have hD := hDCR (dcrDistinguisher s k adversary bit) (isPPTOn_dcrDistinguisher s k hA bit)
  have h6 := negligible_const_div_two_pow 6
  refine negligible_of_eventually_le ((h6.add hD).add h6) ?_
  filter_upwards [Filter.eventually_ge_atTop (s + 2)] with n hn
  exact advantage_three_hop_le
    (advantage_dcrRealGame_hybridGame_le hs1 hk hsize adversary bit hn)
    (advantage_dcrRandomGame_hybridGame_le hs1 hk hsize adversary bit hn)

/-- Induction over `k ≤ s`: `hybridGame s 0` and `hybridGame s k` are negligibly close. -/
private theorem negligible_hybrid_zero_to {s : ℕ} (hs1 : 1 ≤ s) {gen : ℕ → ProbComp Desc}
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hDCR : DCR fun n => ProbComp.eval (gen n))
    {adversary : AdversaryOf ℕ} (hA : adversary.IsPPT encNat) (bit : Bool) :
    ∀ k ≤ s, Negligible fun n => Game.advantage
      (hybridGame s 0 gen adversary bit n) (hybridGame s k gen adversary bit n)
  | 0, _ => by
    simpa only [Game.advantage_self] using negligible_zero
  | k + 1, hk => by
    have hprev := negligible_hybrid_zero_to hs1 hsize hDCR hA bit k (by omega)
    have hstep := negligible_hybrid_step (s := s) (k := k) hs1 (by omega) hsize hDCR hA bit
    exact negligible_of_le (hprev.add hstep) fun n =>
      Game.advantage_triangle _ (hybridGame s k gen adversary bit n) _

/-- **Damgård–Jurik encryption is IND-CPA secure under DCR**: for any fixed expansion parameter
`s ≥ 1`, if standard decisional composite residuosity (`Cslib.Crypto.DCR`) holds for `gen` and
the prime factors of every generated modulus have at least `n` bits at security parameter `n`,
then `(keyGen gen, encrypt s)` satisfies `Encryption.INDCPAOn (validMessages s) encNat`. -/
theorem DCR.indcpaOn_damgardJurik {s : ℕ} (hs1 : 1 ≤ s) {gen : ℕ → ProbComp Desc}
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hDCR : DCR fun n => ProbComp.eval (gen n)) :
    INDCPAOn (validMessages s) encNat (keyGen gen) (encrypt s) := by
  intro adversary hA
  have hhyb (bit : Bool) := negligible_hybrid_zero_to hs1 hsize hDCR hA bit s le_rfl
  have hmid : Negligible fun n => Game.advantage
      (hybridGame s 0 gen adversary false n) (hybridGame s 0 gen adversary true n) :=
    negligible_of_le ((hhyb false).add (hhyb true)) fun n =>
      (Game.advantage_triangle _ (hybridGame s s gen adversary false n) _).trans
        (add_le_add le_rfl
          (hybridGame_top_false_eq_true s gen adversary n ▸ (Game.advantage_comm _ _).le))
  have h5 := negligible_const_div_two_pow 5
  exact negligible_of_le ((h5.add hmid).add h5) fun n =>
    Game.advantage_four_hop_le (advantage_gameOn_hybridZero_le s hsize adversary false n)
      (advantage_gameOn_hybridZero_le s hsize adversary true n)

end Cslib.Crypto.DamgardJurik
