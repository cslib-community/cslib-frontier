/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/
module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.OkamotoUchiyama.KeyGen
public import CslibFrontier.Crypto.Computational.Factoring
public import CslibFrontier.Crypto.Computational.Encryption.PolyTime
public import CslibFrontier.Crypto.Game.FourHop
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Sqrt
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Crypto.Computational.Encryption.PublicKeyReplacement
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.CloseTo.UniformNat
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.StatisticalDistance.TotalVariation
import CslibFrontier.Probability.StatisticalDistance.UniformMod
import CslibFrontier.Tactic.Negligible

/-!
# Cryptographic Security of the Okamoto–Uchiyama Cryptosystem

This file formalizes the computational security reductions for the Okamoto–Uchiyama public-key
cryptosystem over `N = p ^ 2 * q` under the `p`-subgroup indistinguishability assumption
`PSubgroupHard`.

## Main definitions

* `Cslib.Crypto.OkamotoUchiyama.PSubgroupChallenge`
* `Cslib.Crypto.OkamotoUchiyama.encPSubgroupChallenge`
* `Cslib.Crypto.OkamotoUchiyama.pSubgroupChallengeOf`
* `Cslib.Crypto.OkamotoUchiyama.pSubgroupRealGame`
* `Cslib.Crypto.OkamotoUchiyama.pSubgroupIdealGame`
* `Cslib.Crypto.OkamotoUchiyama.PSubgroupHard`
* `Cslib.Crypto.OkamotoUchiyama.extractPrimeP`
* `Cslib.Crypto.OkamotoUchiyama.psEulerTest`
* `Cslib.Crypto.OkamotoUchiyama.factorToPS`
* `Cslib.Crypto.OkamotoUchiyama.ouDistinguisher`

## Main theorems

* `Cslib.Crypto.OkamotoUchiyama.extractPrimeP_eq_p`
* `Cslib.Crypto.OkamotoUchiyama.PSubgroupHard.modulusFactoringHard`
* `Cslib.Crypto.OkamotoUchiyama.advantage_ouGameOn_le_pSubgroup`
* `Cslib.Crypto.OkamotoUchiyama.PSubgroupHard.indcpaOn`

## References

* Tatsuaki Okamoto and Shigenori Uchiyama, *A new public-key cryptosystem as secure as factoring*,
  EUROCRYPT 1998.
-/

open scoped ENNReal NNReal Cslib.Probability.PMF
open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

public section

namespace Cslib.Crypto.OkamotoUchiyama

private lemma modulus_pos (d : ModulusDesc) : 0 < modulus d.p d.q := by
  have := d.prime_p.pos
  have := d.prime_q.pos
  unfold modulus
  positivity

private lemma modulus_one_lt (d : ModulusDesc) : 1 < modulus d.p d.q := by
  have hp := d.two_lt_p
  have hq := d.two_lt_q
  unfold modulus
  nlinarith

private lemma map_equiv_uniform {α β : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] (e : α ≃ β) :
    (PMF.uniformOfFintype α).map e = PMF.uniformOfFintype β := by
  ext b
  rw [Probability.PMF.map_equiv_apply, PMF.uniformOfFintype_apply,
    PMF.uniformOfFintype_apply, Fintype.card_congr e]

/-! ### The `p`-Subgroup Indistinguishability Assumption -/

/-- A challenge instance `(N, g, h, x)` for the `p`-subgroup indistinguishability game. -/
structure PSubgroupChallenge where
  /-- The public modulus `N = p ^ 2 * q`. -/
  nMod : ℕ
  /-- The generator `g` of full order modulo `N`. -/
  baseG : ℕ
  /-- The subgroup generator `h = g ^ N mod N`. -/
  baseH : ℕ
  /-- The challenge element `x ∈ (ZMod N)ˣ`. -/
  elemX : ℕ
  deriving DecidableEq, Repr

/-- Canonical embedding of `PSubgroupChallenge` into nested natural number tuples. -/
@[expose] def PSubgroupChallenge.toTuple : PSubgroupChallenge ↪ ℕ × ℕ × ℕ × ℕ where
  toFun c := (c.nMod, c.baseG, c.baseH, c.elemX)
  inj' a b h := by
    rcases a with ⟨n1, g1, h1, x1⟩
    rcases b with ⟨n2, g2, h2, x2⟩
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    rfl

/-- Bitstring encoding of `PSubgroupChallenge`. -/
@[expose] def encPSubgroupChallenge : PSubgroupChallenge ↪ List Bool :=
  PSubgroupChallenge.toTuple.trans
    (encProd encNat (encProd encNat (encProd encNat encNat)))

/-- Extract the serialized public key `(N, g, h)` from a `p`-subgroup challenge. -/
@[expose] def PSubgroupChallenge.toPublicKey (c : PSubgroupChallenge) : List Bool :=
  publicKeyOf c.nMod c.baseG c.baseH

/-- Construct a `PSubgroupChallenge` from a modulus description, valid base `g`, and unit `x`. -/
noncomputable def pSubgroupChallengeOf (d : ModulusDesc) (g : validBaseUnits d.p d.q)
    (x : (ZMod (modulus d.p d.q))ˣ) : PSubgroupChallenge where
  nMod := modulus d.p d.q
  baseG := (g.val.val : ZMod (modulus d.p d.q)).val
  baseH := ((publicHUnit d.p d.q g.val).val : ZMod (modulus d.p d.q)).val
  elemX := (x.val : ZMod (modulus d.p d.q)).val

/-- The real `p`-subgroup game, where `x` is sampled uniformly from the `p`-subgroup `⟨h⟩`. -/
noncomputable def pSubgroupRealGame (setup : ℕ → PMF ModulusDesc)
    (D : ℕ → PSubgroupChallenge → ProbComp Bool) (n : ℕ) : Game := do
  let d ← setup n
  let g ← PMF.uniformOfFintype (validBaseUnits d.p d.q)
  let x ← PMF.uniformOfFintype (Subgroup.zpowers (publicHUnit d.p d.q g.val))
  ProbComp.eval (D n (pSubgroupChallengeOf d g x.val))

/-- The ideal `p`-subgroup game, where `x` is sampled uniformly from `(ZMod N)ˣ`. -/
noncomputable def pSubgroupIdealGame (setup : ℕ → PMF ModulusDesc)
    (D : ℕ → PSubgroupChallenge → ProbComp Bool) (n : ℕ) : Game := do
  let d ← setup n
  let g ← PMF.uniformOfFintype (validBaseUnits d.p d.q)
  let x ← PMF.uniformOfFintype (ZMod (modulus d.p d.q))ˣ
  ProbComp.eval (D n (pSubgroupChallengeOf d g x))

/-- The `p`-subgroup indistinguishability assumption for an Okamoto–Uchiyama modulus generator.

This computational assumption is novel to this library. It formalizes the subgroup decision
problem introduced by Tatsuaki Okamoto and Shigenori Uchiyama (*A new public-key cryptosystem as
secure as factoring*, EUROCRYPT 1998): no uniform strict-PPT distinguisher can distinguish a
uniform element of the `p`-subgroup `⟨h⟩` from a uniform unit in `(ZMod N)ˣ` given `(N, g, h)`.
Below we prove both its hardness relative to factoring `N = p ^ 2 * q` (`modulusFactoringHard`)
and the resulting IND-CPA security of Okamoto–Uchiyama encryption (`indcpaOn`). -/
@[expose] def PSubgroupHard (setup : ℕ → PMF ModulusDesc) : Prop :=
  ∀ D : ℕ → PSubgroupChallenge → ProbComp Bool,
    IsPPTOn (encProd encUnary encPSubgroupChallenge) encBool (fun p => D p.1 p.2) →
    Negligible fun n =>
      Game.advantage (pSubgroupRealGame setup D n) (pSubgroupIdealGame setup D n)

/-! ### Polynomial-Time Helpers for Challenge Projections -/

private theorem computableInPolyTime_toTuple :
    ComputableInPolyTime PSubgroupChallenge.toTuple encPSubgroupChallenge
      (encProd encNat (encProd encNat (encProd encNat encNat))) :=
  ComputableInPolyTime.of_eq fun _ => rfl

private theorem computableInPolyTime_nMod :
    ComputableInPolyTime PSubgroupChallenge.nMod encPSubgroupChallenge encNat :=
  computableInPolyTime_toTuple.fst'

private theorem computableInPolyTime_baseG :
    ComputableInPolyTime PSubgroupChallenge.baseG encPSubgroupChallenge encNat :=
  computableInPolyTime_toTuple.snd'.fst'

private theorem computableInPolyTime_baseH :
    ComputableInPolyTime PSubgroupChallenge.baseH encPSubgroupChallenge encNat :=
  computableInPolyTime_toTuple.snd'.snd'.fst'

private theorem computableInPolyTime_elemX :
    ComputableInPolyTime PSubgroupChallenge.elemX encPSubgroupChallenge encNat :=
  computableInPolyTime_toTuple.snd'.snd'.snd'

private theorem computableInPolyTime_toPublicKey :
    ComputableInPolyTime PSubgroupChallenge.toPublicKey encPSubgroupChallenge encBits :=
  (computableInPolyTime_nMod.prod
    (computableInPolyTime_baseG.prod computableInPolyTime_baseH)).encoding_comp

/-! ### Reduction from Factoring `N = p ^ 2 * q` to `PSubgroupHard` -/

/-- Recover the prime factor `p` from any nontrivial factorization `a * b = p ^ 2 * q`. -/
@[expose] def extractPrimeP (a b : ℕ) : ℕ :=
  let g := Nat.gcd a b
  if 1 < g then g else if a.sqrt ^ 2 = a then a.sqrt else b.sqrt

private theorem coprime_p_sq_q (d : ModulusDesc) : Nat.Coprime (d.p ^ 2) d.q :=
  (d.prime_p.coprime_iff_not_dvd.mpr fun h =>
    d.ne_pq ((Nat.prime_dvd_prime_iff_eq d.prime_p d.prime_q).mp h)).pow_left 2

private theorem prime_sqrt_sq_ne {q : ℕ} (hq : q.Prime) : q.sqrt ^ 2 ≠ q := by
  intro h
  have hdvd : q.sqrt ∣ q := ⟨q.sqrt, by linarith [sq q.sqrt]⟩
  rcases (Nat.dvd_prime hq).mp hdvd with h1 | hq'
  · rw [h1, one_pow] at h
    exact hq.ne_one h.symm
  · rw [hq'] at h
    nlinarith [hq.two_le]

private theorem factor_cases_modulusDesc (d : ModulusDesc) {a b : ℕ}
    (ha : 1 < a) (hb : 1 < b) (hab : a * b = modulus d.p d.q) :
    (a = d.p ∧ b = d.p * d.q) ∨ (a = d.p * d.q ∧ b = d.p) ∨
      (a = d.p ^ 2 ∧ b = d.q) ∨ (a = d.q ∧ b = d.p ^ 2) := by
  have hadvd : a ∣ d.p ^ 2 * d.q := ⟨b, hab.symm⟩
  rcases Nat.dvd_mul.mp hadvd with ⟨u, v, hu, hv, rfl⟩
  rcases (Nat.dvd_prime_pow d.prime_p).mp hu with ⟨i, hi, rfl⟩
  rcases (Nat.dvd_prime d.prime_q).mp hv with rfl | rfl
  · interval_cases i
    · simp at ha
    · left
      refine ⟨by ring, ?_⟩
      have hmul : d.p * b = d.p * (d.p * d.q) := by
        calc d.p * b = d.p ^ 1 * 1 * b := by ring
          _ = modulus d.p d.q := hab
          _ = d.p * (d.p * d.q) := by unfold modulus; ring
      exact Nat.eq_of_mul_eq_mul_left d.prime_p.pos hmul
    · right; right; left
      refine ⟨by ring, ?_⟩
      have hmul : d.p ^ 2 * b = d.p ^ 2 * d.q := by
        calc d.p ^ 2 * b = d.p ^ 2 * 1 * b := by ring
          _ = modulus d.p d.q := hab
          _ = d.p ^ 2 * d.q := rfl
      exact Nat.eq_of_mul_eq_mul_left (pow_pos d.prime_p.pos 2) hmul
  · interval_cases i
    · right; right; right
      refine ⟨by ring, ?_⟩
      have hmul : d.q * b = d.q * d.p ^ 2 := by
        calc d.q * b = d.p ^ 0 * d.q * b := by ring
          _ = modulus d.p d.q := hab
          _ = d.q * d.p ^ 2 := by unfold modulus; ring
      exact Nat.eq_of_mul_eq_mul_left d.prime_q.pos hmul
    · right; left
      refine ⟨by ring, ?_⟩
      have hmul : d.p * d.q * b = d.p * d.q * d.p := by
        calc d.p * d.q * b = d.p ^ 1 * d.q * b := by ring
          _ = modulus d.p d.q := hab
          _ = d.p * d.q * d.p := by unfold modulus; ring
      exact Nat.eq_of_mul_eq_mul_left (mul_pos d.prime_p.pos d.prime_q.pos) hmul
    · exfalso
      have hmul : d.p ^ 2 * d.q * b = d.p ^ 2 * d.q * 1 := by
        calc d.p ^ 2 * d.q * b = modulus d.p d.q := hab
          _ = d.p ^ 2 * d.q * 1 := by unfold modulus; ring
      have hb1 := Nat.eq_of_mul_eq_mul_left
        (mul_pos (pow_pos d.prime_p.pos 2) d.prime_q.pos) hmul
      omega

/-- Any nontrivial factorization `(a, b)` of `modulus d.p d.q` yields `extractPrimeP a b = d.p`. -/
theorem extractPrimeP_eq_p (d : ModulusDesc) {a b : ℕ}
    (ha : 1 < a) (hb : 1 < b) (hab : a * b = modulus d.p d.q) :
    extractPrimeP a b = d.p := by
  have hsq : (d.p ^ 2).sqrt = d.p := by simpa only [sq] using Nat.sqrt_eq d.p
  rcases factor_cases_modulusDesc d ha hb hab with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hg : Nat.gcd d.p (d.p * d.q) = d.p := Nat.gcd_eq_left (dvd_mul_right d.p d.q)
    simp only [extractPrimeP, hg, d.prime_p.one_lt, ↓reduceIte]
  · have hg : Nat.gcd (d.p * d.q) d.p = d.p := Nat.gcd_eq_right (dvd_mul_right d.p d.q)
    simp only [extractPrimeP, hg, d.prime_p.one_lt, ↓reduceIte]
  · have hg : Nat.gcd (d.p ^ 2) d.q = 1 := (coprime_p_sq_q d).gcd_eq_one
    simp only [extractPrimeP, hg, lt_irrefl, ↓reduceIte, hsq]
  · have hg : Nat.gcd d.q (d.p ^ 2) = 1 := (coprime_p_sq_q d).symm.gcd_eq_one
    simp only [extractPrimeP, hg, lt_irrefl, ↓reduceIte, prime_sqrt_sq_ne d.prime_q, hsq]

/-- Decision test checking whether `(a, b)` factors `N` and `x ^ (p - 1) ≡ 1 (mod p ^ 2)`. -/
@[expose] def psEulerTest (N x a b : ℕ) : Bool :=
  decide (1 < a ∧ 1 < b ∧ a * b = N ∧
    powMod (extractPrimeP a b ^ 2) x (extractPrimeP a b - 1) = 1)

/-- Reduction turning a factoring algorithm `F` into a `p`-subgroup distinguisher. -/
noncomputable def factorToPS (F : ℕ → ℕ → ProbComp (ℕ × ℕ)) (n : ℕ)
    (c : PSubgroupChallenge) : ProbComp Bool := do
  let ab ← F n c.nMod
  return psEulerTest c.nMod c.elemX ab.1 ab.2

private theorem computableInPolyTime_extractPrimeP :
    ComputableInPolyTime (fun p => extractPrimeP p.1 p.2) (encProd encNat encNat) encNat := by
  let h := ComputableInPolyTime.id' (encIn := encProd encNat encNat)
  have hg := ComputableInPolyTime.binary_gcd' h.fst' h.snd'
  have hc1 := ComputableInPolyTime.binary_lt' (.const 1) hg
  have hs1 := ComputableInPolyTime.binary_sqrt' h.fst'
  have hs2 := ComputableInPolyTime.binary_sqrt' h.snd'
  have hs1sq : ComputableInPolyTime (fun p : ℕ × ℕ => p.1.sqrt ^ 2)
      (encProd encNat encNat) encNat := by
    simpa only [sq] using ComputableInPolyTime.binary_mul' hs1 hs1
  have hc2 : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.1.sqrt ^ 2 = p.1))
      (encProd encNat encNat) encBool :=
    ComputableInPolyTime.decide_eq' hs1sq h.fst'
  exact (hc1.ite' hg (hc2.ite' hs1 hs2)).of_enc_eq fun p => congrArg encNat (by
    simp only [extractPrimeP, decide_eq_true_eq])

private theorem computableInPolyTime_psEulerTest :
    ComputableInPolyTime
      (fun t => match t with | ((N, x), (a, b)) => psEulerTest N x a b)
      (encProd (encProd encNat encNat) (encProd encNat encNat)) encBool := by
  let encIn := encProd (encProd encNat encNat) (encProd encNat encNat)
  let h := ComputableInPolyTime.id' (encIn := encIn)
  have hN := h.fst'.fst'
  have hx := h.fst'.snd'
  have ha := h.snd'.fst'
  have hb := h.snd'.snd'
  have hp := computableInPolyTime_extractPrimeP.comp h.snd'
  have hpsq : ComputableInPolyTime (fun t => extractPrimeP t.2.1 t.2.2 ^ 2) encIn encNat := by
    simpa only [sq, Function.comp_apply] using ComputableInPolyTime.binary_mul' hp hp
  have h1 := ComputableInPolyTime.binary_lt' (.const 1) ha
  have h2 := ComputableInPolyTime.binary_lt' (.const 1) hb
  have h3 := ComputableInPolyTime.decide_eq' (ComputableInPolyTime.binary_mul' ha hb) hN
  have hpow := computableInPolyTime_powMod hpsq hx
    (ComputableInPolyTime.binary_sub' hp (.const 1))
  have h4 := ComputableInPolyTime.decide_eq' hpow (.const 1)
  have hall := ((h1.bool_and' h2).bool_and' h3).bool_and' h4
  exact hall.of_enc_eq fun ⟨⟨N, x⟩, ⟨a, b⟩⟩ => congrArg encBool (by
    simp [psEulerTest, Bool.decide_and, Bool.and_assoc])

private theorem isPPTOn_factorToPS {F : ℕ → ℕ → ProbComp (ℕ × ℕ)}
    (hF : IsPPTOn (encProd encUnary encNat) (encProd encNat encNat) (fun p => F p.1 p.2)) :
    IsPPTOn (encProd encUnary encPSubgroupChallenge) encBool
      (fun p => factorToPS F p.1 p.2) := by
  let encChallengeIn := encProd encUnary encPSubgroupChallenge
  have hPairIn := ComputableInPolyTime.id' (encIn := encChallengeIn)
  have hPrep : ComputableInPolyTime (fun p : ℕ × PSubgroupChallenge => (p.1, p.2.nMod))
      encChallengeIn (encProd encUnary encNat) :=
    hPairIn.fst'.prod (computableInPolyTime_nMod.comp hPairIn.snd')
  have hCall : IsPPTOn encChallengeIn (encProd encNat encNat) (fun p => F p.1 p.2.nMod) :=
    hF.preprocess hPrep
  let encStep := encProd encChallengeIn (encProd encNat encNat)
  have hPair := ComputableInPolyTime.id' (encIn := encStep)
  have hc := hPair.fst'.snd'
  have hArgs : ComputableInPolyTime
      (fun t : (ℕ × PSubgroupChallenge) × (ℕ × ℕ) => ((t.1.2.nMod, t.1.2.elemX), t.2))
      encStep (encProd (encProd encNat encNat) (encProd encNat encNat)) :=
    ((computableInPolyTime_nMod.comp hc).prod (computableInPolyTime_elemX.comp hc)).prod
      hPair.snd'
  have hTest : ComputableInPolyTime
      (fun t : (ℕ × PSubgroupChallenge) × (ℕ × ℕ) =>
        psEulerTest t.1.2.nMod t.1.2.elemX t.2.1 t.2.2)
      encStep encBool :=
    computableInPolyTime_psEulerTest.comp hArgs
  exact hCall.bind_with hTest.isPPTOn

private theorem powMod_p_sq_eq_one_iff (d : ModulusDesc) (u : (ZMod (modulus d.p d.q))ˣ) :
    powMod (d.p ^ 2) (u.val : ZMod (modulus d.p d.q)).val (d.p - 1) = 1 ↔
      (reducePSq d.p d.q u.val) ^ (d.p - 1) = 1 := by
  have hp2 : 1 < d.p ^ 2 := one_lt_pow₀ d.prime_p.one_lt two_ne_zero
  have : Fact (1 < d.p ^ 2) := ⟨hp2⟩
  have hcast : ((u.val : ZMod (modulus d.p d.q)).val : ZMod (d.p ^ 2)) =
      reducePSq d.p d.q u.val := by
    conv_rhs => rw [← ZMod.natCast_zmod_val u.val]
    exact (map_natCast (reducePSq d.p d.q) _).symm
  rw [powMod_of_ne_zero (by omega)]
  constructor
  · intro h
    have h1 : (((u.val : ZMod (modulus d.p d.q)).val ^ (d.p - 1) % d.p ^ 2 : ℕ) :
        ZMod (d.p ^ 2)) = 1 := by
      rw [h, Nat.cast_one]
    rw [ZMod.natCast_mod, Nat.cast_pow, hcast] at h1
    exact h1
  · intro h
    have hlt : (u.val : ZMod (modulus d.p d.q)).val ^ (d.p - 1) % d.p ^ 2 < d.p ^ 2 :=
      Nat.mod_lt _ (by omega)
    rw [← ZMod.val_natCast_of_lt hlt, ZMod.natCast_mod, Nat.cast_pow, hcast, h, ZMod.val_one]

private theorem reducePSq_zpowers_pow_sub_one (d : ModulusDesc) (g : validBaseUnits d.p d.q)
    (x : Subgroup.zpowers (publicHUnit d.p d.q g.val)) :
    (reducePSq d.p d.q x.val.val) ^ (d.p - 1) = 1 := by
  have : Fact d.p.Prime := ⟨d.prime_p⟩
  have hcop : Nat.Coprime (g.val.val : ZMod (modulus d.p d.q)).val (modulus d.p d.q) :=
    (ZMod.isUnit_iff_coprime _ _).mp (by rw [ZMod.natCast_zmod_val]; exact g.val.isUnit)
  have hg_not_dvd : ¬ d.p ∣ (g.val.val : ZMod (modulus d.p d.q)).val := by
    intro hdvd
    have hdp_mod : d.p ∣ modulus d.p d.q := ⟨d.p * d.q, by unfold modulus; ring⟩
    exact d.prime_p.ne_one
      (Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdvd hdp_mod))
  rcases Subgroup.mem_zpowers_iff.mp x.property with ⟨k, hk⟩
  have hpos : 0 < orderOf (publicHUnit d.p d.q g.val) := orderOf_pos _
  have hm : ∃ m : ℕ, publicHUnit d.p d.q g.val ^ m = x.val := by
    refine ⟨(k % (orderOf (publicHUnit d.p d.q g.val) : ℤ)).toNat, ?_⟩
    have hnonneg : 0 ≤ k % (orderOf (publicHUnit d.p d.q g.val) : ℤ) :=
      Int.emod_nonneg _ (Int.ofNat_ne_zero.mpr hpos.ne')
    rw [← zpow_natCast, Int.toNat_of_nonneg hnonneg, zpow_mod_orderOf, hk]
  rcases hm with ⟨m, hm⟩
  have hred : reducePSq d.p d.q x.val.val =
      (reducePSq d.p d.q (publicH d.p d.q g.val)) ^ m := by
    rw [← hm, Units.val_pow_eq_pow_val, map_pow]
    rfl
  rw [hred, ← pow_mul, mul_comm, pow_mul, reducePSq_publicH_pow_sub_one d.prime_q.pos hg_not_dvd,
    one_pow]

private theorem pSubgroupRealGame_factorToPS (setup : ℕ → PMF ModulusDesc)
    (F : ℕ → ℕ → ProbComp (ℕ × ℕ)) (n : ℕ) :
    pSubgroupRealGame setup (factorToPS F) n =
      modulusFactoringGame (fun k => (setup k).map fun d => modulus d.p d.q) F n := by
  simp only [pSubgroupRealGame, factorToPS, modulusFactoringGame, pmf_norm]
  congr 1; funext d
  have hinner : ∀ (g : validBaseUnits d.p d.q)
      (x : Subgroup.zpowers (publicHUnit d.p d.q g.val)),
      ((ProbComp.eval (F n (pSubgroupChallengeOf d g x.val).nMod)).bind fun ab =>
        PMF.pure (psEulerTest (pSubgroupChallengeOf d g x.val).nMod
          (pSubgroupChallengeOf d g x.val).elemX ab.1 ab.2)) =
      (ProbComp.eval (F n (modulus d.p d.q))).bind fun ab =>
        PMF.pure (decide (1 < ab.1 ∧ 1 < ab.2 ∧ ab.1 * ab.2 = modulus d.p d.q)) := by
    intro g x
    congr 1; funext ab
    rcases ab with ⟨a, b⟩
    congr 1
    simp only [psEulerTest, pSubgroupChallengeOf]
    by_cases hfac : 1 < a ∧ 1 < b ∧ a * b = modulus d.p d.q
    · rcases hfac with ⟨ha, hb, hab⟩
      have hpow1 : powMod (extractPrimeP a b ^ 2) (x.val.val : ZMod (modulus d.p d.q)).val
          (extractPrimeP a b - 1) = 1 := by
        rw [extractPrimeP_eq_p d ha hb hab, powMod_p_sq_eq_one_iff]
        exact reducePSq_zpowers_pow_sub_one d g x
      simp [ha, hb, hab, hpow1]
    · have hneg : ¬ (1 < a ∧ 1 < b ∧ a * b = modulus d.p d.q ∧
          powMod (extractPrimeP a b ^ 2) (x.val.val : ZMod (modulus d.p d.q)).val
            (extractPrimeP a b - 1) = 1) :=
        fun hx => hfac ⟨hx.1, hx.2.1, hx.2.2.1⟩
      simp [hfac, hneg]
  simp_rw [hinner, PMF.bind_const]

private theorem mem_validBaseUnits_iff_pow_sub_one_ne (d : ModulusDesc)
    (u : (ZMod (modulus d.p d.q))ˣ) :
    u ∈ validBaseUnits d.p d.q ↔ (reducePSq d.p d.q u.val) ^ (d.p - 1) ≠ 1 := by
  rw [mem_validBaseUnits_iff_isValidBase d.prime_p.one_lt d.prime_q.pos, isValidBase_iff]
  have hlt : (u.val : ZMod (modulus d.p d.q)).val < modulus d.p d.q := ZMod.val_lt _
  have hu_unit : IsUnit ((u.val : ZMod (modulus d.p d.q)).val : ZMod (modulus d.p d.q)) := by
    rw [ZMod.natCast_zmod_val]
    exact u.isUnit
  have hgcd : Nat.gcd (u.val : ZMod (modulus d.p d.q)).val (modulus d.p d.q) = 1 :=
    ((ZMod.isUnit_iff_coprime _ _).mp hu_unit).gcd_eq_one
  have : Fact (1 < modulus d.p d.q) := ⟨modulus_one_lt d⟩
  constructor
  · rintro ⟨_, _, _, hpow⟩
    exact (powMod_p_sq_eq_one_iff d u).not.mp hpow
  · intro hpow
    have hne1 : (u.val : ZMod (modulus d.p d.q)).val ≠ 1 := by
      intro h1
      apply hpow
      have hu1 : u.val = 1 := ZMod.val_injective _ (by rw [h1, ZMod.val_one])
      rw [hu1, map_one, one_pow]
    have hne0 : (u.val : ZMod (modulus d.p d.q)).val ≠ 0 := by
      intro h0
      exact u.ne_zero (ZMod.val_injective _ (by rw [h0, ZMod.val_zero]))
    exact ⟨by omega, hlt, hgcd, (powMod_p_sq_eq_one_iff d u).not.mpr hpow⟩

private theorem three_mul_card_filter_pow_sub_one_le (d : ModulusDesc) :
    3 * (Finset.univ.filter fun u : (ZMod (modulus d.p d.q))ˣ =>
      (reducePSq d.p d.q u.val) ^ (d.p - 1) = 1).card ≤
      Fintype.card (ZMod (modulus d.p d.q))ˣ := by
  have : NeZero d.p := ⟨d.prime_p.ne_zero⟩
  have : NeZero d.q := ⟨d.prime_q.ne_zero⟩
  have htot : Fintype.card (ZMod (modulus d.p d.q))ˣ = d.p * (d.p - 1) * (d.q - 1) := by
    rw [Fintype.card_congr (validBaseEquiv d).toEquiv, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_multiplicative, ZMod.card, ZMod.card_units_eq_totient,
      ZMod.card_units_eq_totient, Nat.totient_prime d.prime_p, Nat.totient_prime d.prime_q]
  have hsplit := (Finset.univ : Finset (ZMod (modulus d.p d.q))ˣ).card_filter_add_card_filter_not
    (p := fun u => (reducePSq d.p d.q u.val) ^ (d.p - 1) = 1)
  have hvalid : (Finset.univ.filter fun u : (ZMod (modulus d.p d.q))ˣ =>
      ¬ (reducePSq d.p d.q u.val) ^ (d.p - 1) = 1).card = (d.p - 1) ^ 2 * (d.q - 1) := by
    have heq : Finset.univ.filter (fun u : (ZMod (modulus d.p d.q))ˣ =>
        ¬ (reducePSq d.p d.q u.val) ^ (d.p - 1) = 1) = validBaseUnits d.p d.q := by
      ext u
      simp [mem_validBaseUnits_iff_pow_sub_one_ne]
    rw [heq, card_validBaseUnits d]
    ring
  rw [Finset.card_univ, hvalid, htot] at hsplit
  have hbad : (Finset.univ.filter fun u : (ZMod (modulus d.p d.q))ˣ =>
      (reducePSq d.p d.q u.val) ^ (d.p - 1) = 1).card = (d.p - 1) * (d.q - 1) := by
    have hp1 : 1 ≤ d.p := d.prime_p.pos
    zify [hp1] at hsplit ⊢
    linarith
  rw [hbad, htot]
  have hp3 : 3 ≤ d.p := d.two_lt_p
  calc 3 * ((d.p - 1) * (d.q - 1)) ≤ d.p * ((d.p - 1) * (d.q - 1)) :=
        Nat.mul_le_mul_right _ hp3
    _ = d.p * (d.p - 1) * (d.q - 1) := by ring

private theorem uniform_psEulerTest_le_third (d : ModulusDesc) (a b : ℕ) :
    3 * (((PMF.uniformOfFintype (ZMod (modulus d.p d.q))ˣ).bind fun x =>
      PMF.pure (psEulerTest (modulus d.p d.q)
        (x.val : ZMod (modulus d.p d.q)).val a b)) true) ≤
      (PMF.pure (decide (1 < a ∧ 1 < b ∧ a * b = modulus d.p d.q)) true) := by
  by_cases hfac : 1 < a ∧ 1 < b ∧ a * b = modulus d.p d.q
  · rcases hfac with ⟨ha, hb, hab⟩
    simp only [ha, hb, hab, and_self, decide_true, PMF.pure_apply, ↓reduceIte]
    have hpred : ∀ x : (ZMod (modulus d.p d.q))ˣ,
        psEulerTest (modulus d.p d.q) (x.val : ZMod (modulus d.p d.q)).val a b =
          decide ((reducePSq d.p d.q x.val) ^ (d.p - 1) = 1) := by
      intro x
      simp only [psEulerTest, decide_eq_decide]
      refine ⟨fun ⟨_, _, _, hp⟩ => ?_, fun hp => ⟨ha, hb, hab, ?_⟩⟩
      · rwa [extractPrimeP_eq_p d ha hb hab, powMod_p_sq_eq_one_iff] at hp
      · rwa [extractPrimeP_eq_p d ha hb hab, powMod_p_sq_eq_one_iff]
    simp_rw [hpred]
    rw [PMF.bind_apply, tsum_fintype]
    have hfilt : (Finset.univ.filter fun u : (ZMod (modulus d.p d.q))ˣ =>
        (true = decide ((reducePSq d.p d.q u.val) ^ (d.p - 1) = 1))) =
        (Finset.univ.filter fun u : (ZMod (modulus d.p d.q))ˣ =>
          (reducePSq d.p d.q u.val) ^ (d.p - 1) = 1) := by
      ext u
      simp [eq_comm]
    have hsum : ∑ x : (ZMod (modulus d.p d.q))ˣ,
        PMF.uniformOfFintype (ZMod (modulus d.p d.q))ˣ x *
          PMF.pure (decide ((reducePSq d.p d.q x.val) ^ (d.p - 1) = 1)) true =
        ((Finset.univ.filter fun u : (ZMod (modulus d.p d.q))ˣ =>
          (reducePSq d.p d.q u.val) ^ (d.p - 1) = 1).card : ℝ≥0∞) /
          (Fintype.card (ZMod (modulus d.p d.q))ˣ : ℝ≥0∞) := by
      simp only [PMF.uniformOfFintype_apply, PMF.pure_apply, mul_ite, mul_one, mul_zero,
        ← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    rw [hsum]
    have hcard_pos : (0 : ℝ≥0∞) < Fintype.card (ZMod (modulus d.p d.q))ˣ :=
      Nat.cast_pos.mpr Fintype.card_pos
    rw [← mul_div_assoc, ENNReal.div_le_iff hcard_pos.ne' (ENNReal.natCast_ne_top _), one_mul]
    exact_mod_cast three_mul_card_filter_pow_sub_one_le d
  · have hfalse : ∀ x : (ZMod (modulus d.p d.q))ˣ,
        psEulerTest (modulus d.p d.q) (x.val : ZMod (modulus d.p d.q)).val a b = false := by
      intro x
      have hneg : ¬ (1 < a ∧ 1 < b ∧ a * b = modulus d.p d.q ∧
          powMod (extractPrimeP a b ^ 2) (x.val : ZMod (modulus d.p d.q)).val
            (extractPrimeP a b - 1) = 1) :=
        fun hx => hfac ⟨hx.1, hx.2.1, hx.2.2.1⟩
      simp [psEulerTest, hneg]
    simp [hfac, hfalse]

private theorem three_mul_succProbability_pSubgroupIdealGame_factorToPS_le
    (setup : ℕ → PMF ModulusDesc) (F : ℕ → ℕ → ProbComp (ℕ × ℕ)) (n : ℕ) :
    3 * Game.succProbability (pSubgroupIdealGame setup (factorToPS F) n) ≤
      Game.succProbability
        (modulusFactoringGame (fun k => (setup k).map fun d => modulus d.p d.q) F n) := by
  have hne_top : (modulusFactoringGame (fun k => (setup k).map fun d => modulus d.p d.q) F n)
      true ≠ ⊤ :=
    PMF.apply_ne_top _ _
  simp only [modulusFactoringGame, pmf_norm] at hne_top
  simp only [Game.succProbability, pSubgroupIdealGame, factorToPS, modulusFactoringGame,
    pmf_norm, PMF.bind_apply]
  rw [← ENNReal.toNNReal_ofNat (n := 3), ← ENNReal.toNNReal_mul]
  refine ENNReal.toNNReal_mono hne_top ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun d => ?_
  have hsumg : (∑' g : validBaseUnits d.p d.q,
      PMF.uniformOfFintype (validBaseUnits d.p d.q) g) = 1 :=
    PMF.tsum_coe _
  calc (3 : ℝ≥0∞) * (setup n d * ∑' g : validBaseUnits d.p d.q,
        PMF.uniformOfFintype (validBaseUnits d.p d.q) g *
        ∑' x : (ZMod (modulus d.p d.q))ˣ,
          PMF.uniformOfFintype (ZMod (modulus d.p d.q))ˣ x *
          ∑' ab : ℕ × ℕ, ProbComp.eval (F n (modulus d.p d.q)) ab *
            PMF.pure (psEulerTest (modulus d.p d.q)
              (x.val : ZMod (modulus d.p d.q)).val ab.1 ab.2) true)
      = setup n d * ∑' g : validBaseUnits d.p d.q,
          PMF.uniformOfFintype (validBaseUnits d.p d.q) g *
          ∑' ab : ℕ × ℕ, ProbComp.eval (F n (modulus d.p d.q)) ab *
            ((3 : ℝ≥0∞) * (((PMF.uniformOfFintype (ZMod (modulus d.p d.q))ˣ).bind fun x =>
              PMF.pure (psEulerTest (modulus d.p d.q)
                (x.val : ZMod (modulus d.p d.q)).val ab.1 ab.2)) true)) := by
          rw [mul_left_comm, ← ENNReal.tsum_mul_left]
          congr 1
          refine tsum_congr fun g => ?_
          rw [mul_left_comm, ← ENNReal.tsum_mul_left]
          congr 1
          have hswap : (∑' x : (ZMod (modulus d.p d.q))ˣ,
                PMF.uniformOfFintype (ZMod (modulus d.p d.q))ˣ x *
                  ∑' ab : ℕ × ℕ, ProbComp.eval (F n (modulus d.p d.q)) ab *
                    PMF.pure (psEulerTest (modulus d.p d.q)
                      (x.val : ZMod (modulus d.p d.q)).val ab.1 ab.2) true) =
              ∑' ab : ℕ × ℕ, ∑' x : (ZMod (modulus d.p d.q))ˣ,
                PMF.uniformOfFintype (ZMod (modulus d.p d.q))ˣ x *
                  (ProbComp.eval (F n (modulus d.p d.q)) ab *
                    PMF.pure (psEulerTest (modulus d.p d.q)
                      (x.val : ZMod (modulus d.p d.q)).val ab.1 ab.2) true) := by
            simp_rw [← ENNReal.tsum_mul_left]
            exact tsum_comm
          rw [ENNReal.tsum_mul_left, hswap, ← ENNReal.tsum_mul_left]
          refine tsum_congr fun ab => ?_
          simp only [PMF.bind_apply, ← ENNReal.tsum_mul_left]
          refine tsum_congr fun x => ?_
          ring
    _ ≤ setup n d * ∑' g : validBaseUnits d.p d.q,
          PMF.uniformOfFintype (validBaseUnits d.p d.q) g *
          ∑' ab : ℕ × ℕ, ProbComp.eval (F n (modulus d.p d.q)) ab *
            PMF.pure (decide (1 < ab.1 ∧ 1 < ab.2 ∧ ab.1 * ab.2 = modulus d.p d.q)) true := by
          refine mul_le_mul_of_nonneg_left (tsum_le_tsum fun g => ?_) zero_le
          refine mul_le_mul_of_nonneg_left (tsum_le_tsum fun ab => ?_) zero_le
          exact mul_le_mul_of_nonneg_left (uniform_psEulerTest_le_third d ab.1 ab.2) zero_le
    _ = setup n d * ∑' ab : ℕ × ℕ, ProbComp.eval (F n (modulus d.p d.q)) ab *
          PMF.pure (decide (1 < ab.1 ∧ 1 < ab.2 ∧ ab.1 * ab.2 = modulus d.p d.q)) true := by
          rw [ENNReal.tsum_mul_right, hsumg, one_mul]

private theorem succProbability_modulusFactoringGame_le_mul_advantage_pSubgroup
    (setup : ℕ → PMF ModulusDesc) (F : ℕ → ℕ → ProbComp (ℕ × ℕ)) (n : ℕ) :
    Game.succProbability
        (modulusFactoringGame (fun k => (setup k).map fun d => modulus d.p d.q) F n) ≤
      (3 / 2 : ℝ≥0) * Game.advantage (pSubgroupRealGame setup (factorToPS F) n)
        (pSubgroupIdealGame setup (factorToPS F) n) := by
  set pR := Game.succProbability (pSubgroupRealGame setup (factorToPS F) n)
  set pI := Game.succProbability (pSubgroupIdealGame setup (factorToPS F) n)
  have hpR : Game.succProbability
      (modulusFactoringGame (fun k => (setup k).map fun d => modulus d.p d.q) F n) = pR := by
    simp [pR, pSubgroupRealGame_factorToPS]
  rw [hpR]
  have h3 : 3 * pI ≤ pR := by
    simpa [pI, hpR] using three_mul_succProbability_pSubgroupIdealGame_factorToPS_le setup F n
  have hle_pi : pI ≤ pR :=
    (calc pI = 1 * pI := (one_mul _).symm
      _ ≤ 3 * pI := mul_le_mul_of_nonneg_right (by norm_num) (zero_le (a := pI))).trans h3
  have hadv : pR - pI ≤ Game.advantage (pSubgroupRealGame setup (factorToPS F) n)
      (pSubgroupIdealGame setup (factorToPS F) n) := by
    rw [← NNReal.coe_le_coe, NNReal.coe_sub hle_pi, Game.coe_advantage]
    exact le_abs_self ((pR : ℝ) - (pI : ℝ))
  calc pR = (3 / 2 : ℝ≥0) * ((2 / 3 : ℝ≥0) * pR) := by ring
    _ ≤ (3 / 2 : ℝ≥0) * (pR - pI) := by
        gcongr
        rw [← NNReal.coe_le_coe, NNReal.coe_sub hle_pi]
        have h3r : (3 : ℝ) * (pI : ℝ) ≤ (pR : ℝ) := by exact_mod_cast h3
        push_cast
        linarith
    _ ≤ (3 / 2 : ℝ≥0) * Game.advantage (pSubgroupRealGame setup (factorToPS F) n)
          (pSubgroupIdealGame setup (factorToPS F) n) := by
        gcongr

/-- Step toward factoring hardness from the `p`-subgroup indistinguishability assumption:
if `PSubgroupHard setup` holds, then factoring the induced modulus distribution `N = p ^ 2 * q`
is hard for all uniform strict-PPT factoring algorithms. -/
theorem PSubgroupHard.modulusFactoringHard {setup : ℕ → PMF ModulusDesc}
    (h : PSubgroupHard setup) :
    ModulusFactoringHard fun n => (setup n).map fun d => modulus d.p d.q := by
  intro F hF
  have hneg := h (factorToPS F) (isPPTOn_factorToPS hF)
  negligible using succProbability_modulusFactoringGame_le_mul_advantage_pSubgroup setup F

/-! ### Reduction from IND-CPA Security of Okamoto–Uchiyama to `PSubgroupHard` -/

/-- Distinguisher turning an IND-CPA adversary into a `p`-subgroup distinguisher for `bit`. -/
noncomputable def ouDistinguisher (adversary : Encryption.AdversaryOf ℕ) (bit : Bool)
    (n : ℕ) (c : PSubgroupChallenge) : ProbComp Bool := do
  let choice ← adversary.choose n c.toPublicKey
  if validMessages n c.toPublicKey (Encryption.ChoiceOut.msg₀ choice)
      (Encryption.ChoiceOut.msg₁ choice) then
    let m := if bit then Encryption.ChoiceOut.msg₁ choice else Encryption.ChoiceOut.msg₀ choice
    let ct := encNat ((powMod c.nMod c.baseG m * c.elemX) % c.nMod)
    adversary.guess n (Encryption.ChoiceOut.state choice) ct
  else
    return false

private theorem computableInPolyTime_choiceOut_msg₀ :
    ComputableInPolyTime Encryption.ChoiceOut.msg₀ (Encryption.encChoiceOut encNat) encNat :=
  (ComputableInPolyTime.id' (encIn := Encryption.encChoiceOut encNat)).fst'.fst'

private theorem computableInPolyTime_choiceOut_msg₁ :
    ComputableInPolyTime Encryption.ChoiceOut.msg₁ (Encryption.encChoiceOut encNat) encNat :=
  (ComputableInPolyTime.id' (encIn := Encryption.encChoiceOut encNat)).fst'.snd'

private theorem computableInPolyTime_choiceOut_state :
    ComputableInPolyTime Encryption.ChoiceOut.state (Encryption.encChoiceOut encNat) encBits :=
  (ComputableInPolyTime.id' (encIn := Encryption.encChoiceOut encNat)).snd'

private theorem computableInPolyTime_ouChallengeCt (bit : Bool) :
    ComputableInPolyTime
      (fun p =>
        let (nc, choice) := p
        let (_, c) := nc
        let m := if bit then Encryption.ChoiceOut.msg₁ choice else Encryption.ChoiceOut.msg₀ choice
        encNat ((powMod c.nMod c.baseG m * c.elemX) % c.nMod))
      (encProd (encProd encUnary encPSubgroupChallenge) (Encryption.encChoiceOut encNat))
      encBits := by
  let encStep := encProd (encProd encUnary encPSubgroupChallenge) (Encryption.encChoiceOut encNat)
  let h := ComputableInPolyTime.id' (encIn := encStep)
  have hc := h.fst'.snd'
  have hm : ComputableInPolyTime
      (fun p : (ℕ × PSubgroupChallenge) × Encryption.ChoiceOut ℕ =>
        if bit then Encryption.ChoiceOut.msg₁ p.2 else Encryption.ChoiceOut.msg₀ p.2)
      encStep encNat := by
    cases bit
    · exact computableInPolyTime_choiceOut_msg₀.comp h.snd'
    · exact computableInPolyTime_choiceOut_msg₁.comp h.snd'
  have hN := computableInPolyTime_nMod.comp hc
  have hg := computableInPolyTime_baseG.comp hc
  have hx := computableInPolyTime_elemX.comp hc
  have hpow := computableInPolyTime_powMod hN hg hm
  have hmod := ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_mul' hpow hx) hN
  exact hmod.encoding_comp

private theorem isPPTOn_ouDistinguisher {adversary : Encryption.AdversaryOf ℕ}
    (hadv : adversary.IsPPT encNat) (bit : Bool) :
    IsPPTOn (encProd encUnary encPSubgroupChallenge) encBool
      (fun p => ouDistinguisher adversary bit p.1 p.2) := by
  let encChallengeIn := encProd encUnary encPSubgroupChallenge
  let encStep := encProd encChallengeIn (Encryption.encChoiceOut encNat)
  have hPairIn := ComputableInPolyTime.id' (encIn := encChallengeIn)
  have hChooseIn : ComputableInPolyTime
      (fun p : ℕ × PSubgroupChallenge => (p.1, p.2.toPublicKey))
      encChallengeIn (encProd encUnary encBits) :=
    hPairIn.fst'.prod (computableInPolyTime_toPublicKey.comp hPairIn.snd')
  have hChoose : IsPPTOn encChallengeIn (Encryption.encChoiceOut encNat)
      (fun p => adversary.choose p.1 p.2.toPublicKey) :=
    hadv.choose.on.preprocess hChooseIn
  let h := ComputableInPolyTime.id' (encIn := encStep)
  have hCondIn : ComputableInPolyTime
      (fun p : (ℕ × PSubgroupChallenge) × Encryption.ChoiceOut ℕ =>
        (p.1.1, p.1.2.toPublicKey,
          (Encryption.ChoiceOut.msg₀ p.2, Encryption.ChoiceOut.msg₁ p.2)))
      encStep (encProd encUnary (encProd encBits (encProd encNat encNat))) :=
    h.fst'.fst'.prod ((computableInPolyTime_toPublicKey.comp h.fst'.snd').prod
      ((computableInPolyTime_choiceOut_msg₀.comp h.snd').prod
        (computableInPolyTime_choiceOut_msg₁.comp h.snd')))
  have hCond := computableInPolyTime_validMessages.comp hCondIn
  have hGuessIn : ComputableInPolyTime
      (fun p : (ℕ × PSubgroupChallenge) × Encryption.ChoiceOut ℕ =>
        let m := if bit then Encryption.ChoiceOut.msg₁ p.2 else Encryption.ChoiceOut.msg₀ p.2
        (p.1.1, (Encryption.ChoiceOut.state p.2,
          encNat ((powMod p.1.2.nMod p.1.2.baseG m * p.1.2.elemX) % p.1.2.nMod))))
      encStep Encryption.encGuessInput :=
    h.fst'.fst'.prod
      ((computableInPolyTime_choiceOut_state.comp h.snd').prod
        (computableInPolyTime_ouChallengeCt bit))
  have hYes : IsPPTOn encStep encBool
      (fun p : (ℕ × PSubgroupChallenge) × Encryption.ChoiceOut ℕ =>
        let m := if bit then Encryption.ChoiceOut.msg₁ p.2 else Encryption.ChoiceOut.msg₀ p.2
        adversary.guess p.1.1 (Encryption.ChoiceOut.state p.2)
          (encNat ((powMod p.1.2.nMod p.1.2.baseG m * p.1.2.elemX) % p.1.2.nMod))) :=
    hadv.guess.preprocess hGuessIn
  exact hChoose.bind_with (IsPPTOn.cond hCond hYes (ComputableInPolyTime.const false).isPPTOn)

private theorem closeTo_pow_publicHUnit_zpowers (d : ModulusDesc) (g : validBaseUnits d.p d.q) :
    dist ((PMF.uniformOfFintype (ZMod (modulus d.p d.q))).map
      fun r : ZMod (modulus d.p d.q) => publicHUnit d.p d.q g.val ^ r.val)
      ((PMF.uniformOfFintype (Subgroup.zpowers (publicHUnit d.p d.q g.val))).map Subtype.val) ≤
      1 / (d.p : ℝ≥0) := by
  let N := modulus d.p d.q
  let u := publicHUnit d.p d.q g.val
  let k := orderOf u
  have hN_pos : 0 < N := modulus_pos d
  have : NeZero N := ⟨hN_pos.ne'⟩
  have hk_pos : 0 < k := orderOf_pos u
  have : NeZero k := ⟨hk_pos.ne'⟩
  have : Fact d.p.Prime := ⟨d.prime_p⟩
  have : Fact d.q.Prime := ⟨d.prime_q⟩
  let f : ZMod k → Subgroup.zpowers u := fun a =>
    ⟨u ^ a.val, Subgroup.mem_zpowers_iff.mpr ⟨a.val, zpow_natCast u a.val⟩⟩
  have hf_inj : Function.Injective f := by
    intro a b hab
    have hval : u ^ a.val = u ^ b.val := congrArg Subtype.val hab
    exact ZMod.val_injective k (pow_injOn_Iio_orderOf (ZMod.val_lt a) (ZMod.val_lt b) hval)
  have hf_card : Fintype.card (ZMod k) = Fintype.card (Subgroup.zpowers u) := by
    rw [ZMod.card, Fintype.card_zpowers]
  let e : ZMod k ≃ Subgroup.zpowers u :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hf_card⟩)
  have hfactor : (fun r : ZMod N => u ^ r.val) =
      (Subtype.val ∘ e) ∘ ((Nat.cast : ℕ → ZMod k) ∘ ZMod.val) := by
    ext r
    simp only [Function.comp_apply, e, Equiv.ofBijective_apply, f, ZMod.val_natCast]
    conv_lhs => rw [← Nat.div_add_mod r.val k, pow_add, pow_mul, pow_orderOf_eq_one,
      one_pow, one_mul]
  have hfin : (PMF.uniformOfFintype (ZMod N)).map ((Nat.cast : ℕ → ZMod k) ∘ ZMod.val) =
      (PMF.uniformOfFintype (Fin N)).map (fun i : Fin N => (i.val : ZMod k)) := by
    simpa [PMF.map, Function.comp_def] using
      (Probability.PMF.uniformOfFintype_fin_bind N (fun m => PMF.pure (m : ZMod k))).symm
  have hunif : (PMF.uniformOfFintype (Subgroup.zpowers u)).map Subtype.val =
      (PMF.uniformOfFintype (ZMod k)).map (Subtype.val ∘ e) := by
    rw [← PMF.map_comp, map_equiv_uniform e]
  have hk_dvd : k ∣ (d.p - 1) * (d.q - 1) := orderOf_publicHUnit_dvd d.ne_pq g.val
  have hphi_pos : 0 < (d.p - 1) * (d.q - 1) :=
    mul_pos (Nat.sub_pos_of_lt d.prime_p.one_lt) (Nat.sub_pos_of_lt d.prime_q.one_lt)
  have hk_le : k ≤ d.p * d.q := (Nat.le_of_dvd hphi_pos hk_dvd).trans
    (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _))
  have hk_le_nn : (k : ℝ≥0) / (N : ℝ≥0) ≤ 1 / (d.p : ℝ≥0) := by
    have hp_pos : (0 : ℝ≥0) < d.p := Nat.cast_pos.mpr d.prime_p.pos
    have hN_posR : (0 : ℝ≥0) < N := Nat.cast_pos.mpr hN_pos
    rw [div_le_div_iff₀ hN_posR hp_pos, one_mul]
    have hk_leR : (k : ℝ≥0) ≤ d.p * d.q := by exact_mod_cast hk_le
    calc (k : ℝ≥0) * d.p ≤ (d.p * d.q) * d.p := mul_le_mul_of_nonneg_right hk_leR (by positivity)
      _ = N := by unfold N modulus; push_cast; ring
  have hdist_div : dist ((PMF.uniformOfFintype (Fin N)).map (fun i : Fin N => (i.val : ZMod k)))
      (PMF.uniformOfFintype (ZMod k)) ≤ ((k : ℝ≥0) / (N : ℝ≥0) : ℝ) := by
    simpa only [NNReal.coe_div, NNReal.coe_natCast] using
      Probability.PMF.dist_map_natCast_uniformOfFintype_le_div N k
  rw [hfactor, ← PMF.map_comp, hunif, hfin]
  calc dist (((PMF.uniformOfFintype (Fin N)).map (fun i : Fin N => (i.val : ZMod k))).map
        (Subtype.val ∘ e)) ((PMF.uniformOfFintype (ZMod k)).map (Subtype.val ∘ e))
      ≤ dist ((PMF.uniformOfFintype (Fin N)).map (fun i : Fin N => (i.val : ZMod k)))
          (PMF.uniformOfFintype (ZMod k)) := Probability.PMF.dist_map_le _ _ _
    _ ≤ ((k : ℝ≥0) / (N : ℝ≥0) : ℝ) := hdist_div
    _ ≤ ((1 / (d.p : ℝ≥0) : ℝ≥0) : ℝ) := NNReal.coe_le_coe.mpr hk_le_nn

private theorem inv_prime_le_two_div_two_pow {p n : ℕ} (hp : 0 < p) (hsize : n ≤ p.size) :
    1 / (p : ℝ≥0) ≤ 2 / (2 : ℝ≥0) ^ n := by
  have hpow_size : 2 ^ (p.size - 1) ≤ p := by
    by_contra hlt
    have hle := Nat.size_le.mpr (not_le.mp hlt)
    have hpos := Nat.size_pos.mpr hp
    omega
  have hpow_le : 2 ^ (n - 1) ≤ p :=
    (Nat.pow_le_pow_right (by omega : 1 ≤ 2) (Nat.sub_le_sub_right hsize 1)).trans hpow_size
  have hp_pos : (0 : ℝ≥0) < p := Nat.cast_pos.mpr hp
  have h2n_pos : (0 : ℝ≥0) < (2 : ℝ≥0) ^ n := pow_pos (by norm_num) n
  rw [div_le_div_iff₀ hp_pos h2n_pos, one_mul]
  cases n with
  | zero =>
    simp only [pow_zero]
    calc (1 : ℝ≥0) ≤ p := (Nat.one_le_cast (α := ℝ≥0)).mpr hp
      _ ≤ 2 * p := le_mul_of_one_le_left (zero_le (a := (p : ℝ≥0))) (by norm_num)
  | succ m =>
    have hpow_le' : 2 ^ m ≤ p := by simpa only [Nat.add_sub_cancel] using hpow_le
    rw [← NNReal.coe_le_coe]
    push_cast
    have hpowR : (2 : ℝ) ^ m ≤ (p : ℝ) := by exact_mod_cast hpow_le'
    rw [pow_succ']
    nlinarith

private lemma powMod_unit_val (d : ModulusDesc) (u : (ZMod (modulus d.p d.q))ˣ) (r : ℕ) :
    powMod (modulus d.p d.q) (u.val : ZMod (modulus d.p d.q)).val r =
      ((u ^ r).val : ZMod (modulus d.p d.q)).val := by
  let N := modulus d.p d.q
  have hN_pos : 0 < N := modulus_pos d
  have : NeZero N := ⟨hN_pos.ne'⟩
  have : Fact (1 < N) := ⟨modulus_one_lt d⟩
  rw [powMod_of_ne_zero hN_pos.ne', ← ZMod.val_natCast_of_lt (Nat.mod_lt _ hN_pos),
    ZMod.natCast_mod, Nat.cast_pow, ZMod.natCast_zmod_val, Units.val_pow_eq_pow_val]

private lemma mul_powMod_unit_val (d : ModulusDesc) (u x : (ZMod (modulus d.p d.q))ˣ) (m : ℕ) :
    (powMod (modulus d.p d.q) (u.val : ZMod (modulus d.p d.q)).val m *
      (x.val : ZMod (modulus d.p d.q)).val) % modulus d.p d.q =
      ((u ^ m * x).val : ZMod (modulus d.p d.q)).val := by
  let N := modulus d.p d.q
  have hN_pos : 0 < N := modulus_pos d
  have : NeZero N := ⟨hN_pos.ne'⟩
  have : Fact (1 < N) := ⟨modulus_one_lt d⟩
  rw [powMod_of_ne_zero hN_pos.ne']
  have hlt_mod :
      (((u.val : ZMod N).val ^ m % N) * (x.val : ZMod N).val) % N < N := Nat.mod_lt _ hN_pos
  rw [← ZMod.val_natCast_of_lt hlt_mod, ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod,
    Nat.cast_pow, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, Units.val_mul,
    Units.val_pow_eq_pow_val]

private theorem closeTo_encryptMsg_uniformZMod (d : ModulusDesc) (g : validBaseUnits d.p d.q)
    (n m : ℕ) :
    CloseTo
      (ProbComp.eval (encryptMsg n
        (publicKeyOf (modulus d.p d.q) (g.val.val : ZMod (modulus d.p d.q)).val
          ((publicHUnit d.p d.q g.val).val : ZMod (modulus d.p d.q)).val) m))
      ((PMF.uniformOfFintype (ZMod (modulus d.p d.q))).map fun r =>
        encNat ((powMod (modulus d.p d.q) (g.val.val : ZMod (modulus d.p d.q)).val m *
          powMod (modulus d.p d.q) ((publicHUnit d.p d.q g.val).val : ZMod (modulus d.p d.q)).val
            r.val) % modulus d.p d.q))
      (1 / (2 : ℝ≥0∞) ^ n) := by
  let N := modulus d.p d.q
  let gVal := (g.val.val : ZMod N).val
  let hVal := ((publicHUnit d.p d.q g.val).val : ZMod N).val
  let f : ℕ → List Bool := fun r => encNat ((powMod N gVal m * powMod N hVal r) % N)
  have hN_pos : 0 < N := modulus_pos d
  have : NeZero N := ⟨hN_pos.ne'⟩
  have hsamp := (closeTo_uniform_sampleModNat (n + (encNat N).length) N).symm
  have hlt_nn : (N : ℝ≥0) / (2 : ℝ≥0) ^ (n + (encNat N).length) ≤ 1 / (2 : ℝ≥0) ^ n := by
    have hN_lt : (N : ℝ) < (2 : ℝ) ^ (encNat N).length := by
      exact_mod_cast (width_bounds hN_pos).1
    rw [← NNReal.coe_le_coe]
    push_cast
    rw [pow_add, div_le_div_iff₀ (mul_pos (pow_pos (by norm_num) n) (pow_pos (by norm_num) _))
      (pow_pos (by norm_num) n)]
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) n]
  have hlt : (N : ℝ≥0∞) / (2 : ℝ≥0∞) ^ (n + (encNat N).length) ≤ 1 / (2 : ℝ≥0∞) ^ n := by
    simpa [ENNReal.coe_div (pow_ne_zero _ two_ne_zero), ENNReal.coe_pow, ENNReal.coe_ofNat] using
      ENNReal.coe_le_coe.mpr hlt_nn
  have hmap := (hsamp.mono hlt).map (f ∘ ZMod.val)
  have hcongr : ((ProbComp.eval (ProbComp.sampleModNat (n + (encNat N).length) N)).map
      (Nat.cast : ℕ → ZMod N)).map (f ∘ ZMod.val) =
      ProbComp.eval (encryptMsg n (publicKeyOf N gVal hVal) m) := by
    rw [eval_encryptMsg, PMF.map_comp, pkModulus_publicKeyOf, pkBaseG_publicKeyOf,
      pkBaseH_publicKeyOf]
    refine Probability.PMF.map_congr_on_support _ _ _ fun r hr => ?_
    rw [ProbComp.eval_sampleModNat, PMF.mem_support_map_iff] at hr
    obtain ⟨i, _, rfl⟩ := hr
    simp [Function.comp_def, ZMod.val_natCast, f, encryptNat]
  rw [hcongr] at hmap
  exact hmap

private theorem closeTo_encryptMsg_subgroup (d : ModulusDesc) (g : validBaseUnits d.p d.q)
    {n : ℕ} (hsize : n ≤ d.p.size) (m : ℕ) :
    CloseTo
      (ProbComp.eval (encryptMsg n
        (publicKeyOf (modulus d.p d.q) (g.val.val : ZMod (modulus d.p d.q)).val
          ((publicHUnit d.p d.q g.val).val : ZMod (modulus d.p d.q)).val) m))
      ((PMF.uniformOfFintype (Subgroup.zpowers (publicHUnit d.p d.q g.val))).map fun x =>
        encNat ((powMod (modulus d.p d.q)
          (g.val.val : ZMod (modulus d.p d.q)).val m *
          (x.val.val : ZMod (modulus d.p d.q)).val) % modulus d.p d.q))
      (3 / (2 : ℝ≥0∞) ^ n) := by
  let N := modulus d.p d.q
  let gVal := (g.val.val : ZMod N).val
  have h1 := closeTo_encryptMsg_uniformZMod d g n m
  have hfactor2 :
      (fun r : ZMod N => encNat ((powMod N gVal m *
          powMod N ((publicHUnit d.p d.q g.val).val : ZMod N).val r.val) % N)) =
        (fun u : (ZMod N)ˣ => encNat ((powMod N gVal m * (u.val : ZMod N).val) % N)) ∘
          (fun r : ZMod N => publicHUnit d.p d.q g.val ^ r.val) := by
    funext r
    rw [powMod_unit_val d (publicHUnit d.p d.q g.val) r.val]
    rfl
  have hdist_unit : dist
      ((PMF.uniformOfFintype (ZMod N)).map fun r : ZMod N => publicHUnit d.p d.q g.val ^ r.val)
      ((PMF.uniformOfFintype (Subgroup.zpowers (publicHUnit d.p d.q g.val))).map Subtype.val) ≤
      2 / (2 : ℝ≥0) ^ n :=
    (closeTo_pow_publicHUnit_zpowers d g).trans
      (inv_prime_le_two_div_two_pow d.prime_p.pos hsize)
  have hclose_unit : CloseTo
      ((PMF.uniformOfFintype (ZMod N)).map fun r : ZMod N => publicHUnit d.p d.q g.val ^ r.val)
      ((PMF.uniformOfFintype (Subgroup.zpowers (publicHUnit d.p d.q g.val))).map Subtype.val)
      (2 / (2 : ℝ≥0∞) ^ n) := by
    have hc := closeTo_of_dist_le (ε := 2 / (2 : ℝ≥0) ^ n) hdist_unit
    simpa [ENNReal.coe_div (pow_ne_zero n two_ne_zero), ENNReal.coe_ofNat,
      ENNReal.coe_pow] using hc
  have h2 : CloseTo
      ((PMF.uniformOfFintype (ZMod N)).map fun r : ZMod N =>
        encNat ((powMod N gVal m *
          powMod N ((publicHUnit d.p d.q g.val).val : ZMod N).val r.val) % N))
      ((PMF.uniformOfFintype (Subgroup.zpowers (publicHUnit d.p d.q g.val))).map fun x =>
        encNat ((powMod N gVal m * (x.val.val : ZMod N).val) % N))
      (2 / (2 : ℝ≥0∞) ^ n) := by
    simpa only [PMF.map_comp, hfactor2, Function.comp_def] using
      hclose_unit.map (fun u : (ZMod N)ˣ => encNat ((powMod N gVal m * (u.val : ZMod N).val) % N))
  have hsum : (1 / (2 : ℝ≥0∞) ^ n) + (2 / (2 : ℝ≥0∞) ^ n) = 3 / (2 : ℝ≥0∞) ^ n := by
    rw [← ENNReal.add_div]
    norm_num
  exact hsum ▸ h1.trans h2

private theorem pSubgroupIdealGame_ouDistinguisher_inner (d : ModulusDesc)
    (g : validBaseUnits d.p d.q) (adversary : Encryption.AdversaryOf ℕ) (n : ℕ) (b : Bool) :
    ((PMF.uniformOfFintype (ZMod (modulus d.p d.q))ˣ).bind fun x =>
      (ProbComp.eval (adversary.choose n (pSubgroupChallengeOf d g x).toPublicKey)).bind
        fun choice =>
          ProbComp.eval (if validMessages n (pSubgroupChallengeOf d g x).toPublicKey
              (Encryption.ChoiceOut.msg₀ choice) (Encryption.ChoiceOut.msg₁ choice) then
            let m := if b then Encryption.ChoiceOut.msg₁ choice
              else Encryption.ChoiceOut.msg₀ choice
            adversary.guess n (Encryption.ChoiceOut.state choice)
              (encNat ((powMod (pSubgroupChallengeOf d g x).nMod
                (pSubgroupChallengeOf d g x).baseG m *
                (pSubgroupChallengeOf d g x).elemX) %
                (pSubgroupChallengeOf d g x).nMod))
          else
            return false)) =
    (ProbComp.eval (adversary.choose n
      (publicKeyOf (modulus d.p d.q) (g.val.val : ZMod (modulus d.p d.q)).val
        ((publicHUnit d.p d.q g.val).val : ZMod (modulus d.p d.q)).val))).bind fun choice =>
      if validMessages n
          (publicKeyOf (modulus d.p d.q) (g.val.val : ZMod (modulus d.p d.q)).val
            ((publicHUnit d.p d.q g.val).val : ZMod (modulus d.p d.q)).val)
          (Encryption.ChoiceOut.msg₀ choice) (Encryption.ChoiceOut.msg₁ choice) then
        ((PMF.uniformOfFintype (ZMod (modulus d.p d.q))ˣ).map fun y : (ZMod (modulus d.p d.q))ˣ =>
          encNat (y.val : ZMod (modulus d.p d.q)).val).bind fun ct =>
          ProbComp.eval (adversary.guess n (Encryption.ChoiceOut.state choice) ct)
      else
        PMF.pure false := by
  have hpk : ∀ x : (ZMod (modulus d.p d.q))ˣ,
      (pSubgroupChallengeOf d g x).toPublicKey =
        publicKeyOf (modulus d.p d.q) (g.val.val : ZMod (modulus d.p d.q)).val
          ((publicHUnit d.p d.q g.val).val : ZMod (modulus d.p d.q)).val := fun _ => rfl
  simp_rw [hpk]
  rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun choice => ?_)
  by_cases hvalid : validMessages n
      (publicKeyOf (modulus d.p d.q) (g.val.val : ZMod (modulus d.p d.q)).val
        ((publicHUnit d.p d.q g.val).val : ZMod (modulus d.p d.q)).val)
      (Encryption.ChoiceOut.msg₀ choice) (Encryption.ChoiceOut.msg₁ choice) = true
  · let m := if b then Encryption.ChoiceOut.msg₁ choice else Encryption.ChoiceOut.msg₀ choice
    have hrelabel :
        (PMF.uniformOfFintype (ZMod (modulus d.p d.q))ˣ).map (fun x => g.val ^ m * x) =
          PMF.uniformOfFintype (ZMod (modulus d.p d.q))ˣ :=
      map_equiv_uniform (Equiv.mulLeft (g.val ^ m))
    simp only [hvalid, ↓reduceIte, pSubgroupChallengeOf]
    simp_rw [show (if b = true then Encryption.ChoiceOut.msg₁ choice
      else Encryption.ChoiceOut.msg₀ choice) = m from rfl]
    simp_rw [mul_powMod_unit_val d g.val _ m]
    have hbind :
        ((PMF.uniformOfFintype (ZMod (modulus d.p d.q))ˣ).bind
          fun a : (ZMod (modulus d.p d.q))ˣ =>
            ProbComp.eval (adversary.guess n (Encryption.ChoiceOut.state choice)
              (encNat ((g.val ^ m * a).val : ZMod (modulus d.p d.q)).val))) =
        ((PMF.uniformOfFintype (ZMod (modulus d.p d.q))ˣ).map
          (fun x => g.val ^ m * x)).bind fun y : (ZMod (modulus d.p d.q))ˣ =>
            ProbComp.eval (adversary.guess n (Encryption.ChoiceOut.state choice)
              (encNat (y.val : ZMod (modulus d.p d.q)).val)) := by
      rw [PMF.bind_map]
      rfl
    rw [hbind, hrelabel, eq_comm, PMF.bind_map]
    rfl
  · simp only [Bool.eq_false_iff.mpr hvalid, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure,
      PMF.bind_const]

private theorem pSubgroupIdealGame_ouDistinguisher_indep (setup : ℕ → PMF ModulusDesc)
    (adversary : Encryption.AdversaryOf ℕ) (n : ℕ) :
    pSubgroupIdealGame setup (ouDistinguisher adversary false) n =
      pSubgroupIdealGame setup (ouDistinguisher adversary true) n := by
  simp only [pSubgroupIdealGame, ouDistinguisher, ProbComp.eval_bind, PMF.monad_bind_eq_bind]
  refine congrArg (PMF.bind _) (funext fun d => congrArg (PMF.bind _) (funext fun g => ?_))
  exact (pSubgroupIdealGame_ouDistinguisher_inner d g adversary n false).trans
    (pSubgroupIdealGame_ouDistinguisher_inner d g adversary n true).symm

private theorem publicKeyGameOn_publicKeyLaw_closeTo_pSubgroupReal
    {gen : ℕ → ProbComp ModulusDesc} {n : ℕ}
    (hsize : ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size)
    (adversary : Encryption.AdversaryOf ℕ) (bit : Bool) :
    CloseTo
      (Encryption.publicKeyGameOn validMessages (publicKeyLaw (fun k => ProbComp.eval (gen k)) n)
        encryptMsg adversary bit n)
      (pSubgroupRealGame (fun k => ProbComp.eval (gen k)) (ouDistinguisher adversary bit) n)
      (3 / (2 : ℝ≥0∞) ^ n) := by
  simp only [Encryption.publicKeyGameOn, publicKeyLaw_eq, pSubgroupRealGame, ouDistinguisher,
    pmf_norm]
  refine CloseTo.bind_right _ fun d hd => ?_
  refine CloseTo.bind_right _ fun g _ => ?_
  have hH_eq : powMod (modulus d.p d.q) (g.val.val : ZMod (modulus d.p d.q)).val (modulus d.p d.q) =
      ((publicHUnit d.p d.q g.val).val : ZMod (modulus d.p d.q)).val := by
    rw [powMod_of_ne_zero (modulus_pos d).ne']
    have hlt_mod : (g.val.val : ZMod (modulus d.p d.q)).val ^ modulus d.p d.q % modulus d.p d.q <
        modulus d.p d.q :=
      Nat.mod_lt _ (modulus_pos d)
    have : Fact (1 < modulus d.p d.q) := ⟨modulus_one_lt d⟩
    rw [← ZMod.val_natCast_of_lt hlt_mod, ZMod.natCast_mod, Nat.cast_pow, ZMod.natCast_zmod_val]
    rfl
  have hpk : ∀ x : Subgroup.zpowers (publicHUnit d.p d.q g.val),
      (pSubgroupChallengeOf d g x.val).toPublicKey =
        publicKeyOf (modulus d.p d.q) (g.val.val : ZMod (modulus d.p d.q)).val
          (powMod (modulus d.p d.q) (g.val.val : ZMod (modulus d.p d.q)).val
            (modulus d.p d.q)) := by
    intro _
    simp [pSubgroupChallengeOf, PSubgroupChallenge.toPublicKey, hH_eq]
  simp_rw [hpk]
  rw [PMF.bind_comm (PMF.uniformOfFintype (Subgroup.zpowers (publicHUnit d.p d.q g.val)))]
  refine CloseTo.bind_right _ fun choice _ => ?_
  by_cases hvalid : validMessages n
      (publicKeyOf (modulus d.p d.q) (g.val.val : ZMod (modulus d.p d.q)).val
        (powMod (modulus d.p d.q) (g.val.val : ZMod (modulus d.p d.q)).val (modulus d.p d.q)))
      (Encryption.ChoiceOut.msg₀ choice) (Encryption.ChoiceOut.msg₁ choice) = true
  · simp only [hvalid, ↓reduceIte]
    let m := if bit then Encryption.ChoiceOut.msg₁ choice else Encryption.ChoiceOut.msg₀ choice
    simpa only [← hH_eq, pSubgroupChallengeOf, PMF.bind_map, Function.comp_def] using
      (closeTo_encryptMsg_subgroup d g (hsize d hd) m).bind_left
        (fun ct => ProbComp.eval (adversary.guess n (Encryption.ChoiceOut.state choice) ct))
  · simp only [Bool.eq_false_iff.mpr hvalid, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure,
      PMF.bind_const]
    exact (CloseTo.refl _).mono (zero_le (a := _))

/-- Concrete IND-CPA advantage bound for Okamoto–Uchiyama encryption in terms of the `p`-subgroup
distinguishing advantages on challenge bits `false` and `true`. -/
theorem advantage_ouGameOn_le_pSubgroup {gen : ℕ → ProbComp ModulusDesc} {n : ℕ}
    (hsize : ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size)
    (adversary : Encryption.AdversaryOf ℕ) :
    Encryption.advantage (Encryption.gameOn validMessages (keyGen gen) encryptMsg adversary) n ≤
      Game.advantage
        (pSubgroupRealGame (fun k => ProbComp.eval (gen k)) (ouDistinguisher adversary false) n)
        (pSubgroupIdealGame (fun k => ProbComp.eval (gen k)) (ouDistinguisher adversary false) n) +
      Game.advantage
        (pSubgroupRealGame (fun k => ProbComp.eval (gen k)) (ouDistinguisher adversary true) n)
        (pSubgroupIdealGame (fun k => ProbComp.eval (gen k)) (ouDistinguisher adversary true) n) +
      7 / (2 : ℝ≥0) ^ n := by
  let pkReal := (ProbComp.eval (keyGen gen n)).map Prod.fst
  let pkIdeal := publicKeyLaw (fun k => ProbComp.eval (gen k)) n
  let G := fun b =>
    Encryption.publicKeyGameOn validMessages pkReal encryptMsg adversary b n
  let H := fun b =>
    Encryption.publicKeyGameOn validMessages pkIdeal encryptMsg adversary b n
  let R := fun b =>
    pSubgroupRealGame (fun k => ProbComp.eval (gen k)) (ouDistinguisher adversary b) n
  let I := fun b =>
    pSubgroupIdealGame (fun k => ProbComp.eval (gen k)) (ouDistinguisher adversary b) n
  have hpk : CloseTo pkReal pkIdeal (1 / (2 : ℝ≥0) ^ (n + 1) : ℝ≥0) := by
    simpa [pkReal, pkIdeal, ENNReal.coe_div (pow_ne_zero _ two_ne_zero), ENNReal.coe_pow,
      ENNReal.coe_ofNat] using closeTo_keyGen_publicKeyLaw gen n
  have hGH (b : Bool) : Game.advantage (G b) (H b) ≤ 1 / (2 : ℝ≥0) ^ (n + 1) :=
    Game.advantage_bind_le_of_closeTo hpk _
  have hHR (b : Bool) : Game.advantage (H b) (R b) ≤ 3 / (2 : ℝ≥0) ^ n := by
    have hc : CloseTo (H b) (R b) ((3 / (2 : ℝ≥0) ^ n : ℝ≥0) : ℝ≥0∞) := by
      simpa [H, R, ENNReal.coe_div (pow_ne_zero _ two_ne_zero), ENNReal.coe_pow,
        ENNReal.coe_ofNat] using
          publicKeyGameOn_publicKeyLaw_closeTo_pSubgroupReal hsize adversary b
    exact Game.closeTo_iff_advantage_le.mp hc
  have hGI (b : Bool) :
      Game.advantage (G b) (I b) ≤
        1 / (2 : ℝ≥0) ^ (n + 1) + 3 / (2 : ℝ≥0) ^ n + Game.advantage (R b) (I b) :=
    calc Game.advantage (G b) (I b)
        ≤ Game.advantage (G b) (H b) + Game.advantage (H b) (I b) :=
          Game.advantage_triangle _ _ _
      _ ≤ Game.advantage (G b) (H b) + (Game.advantage (H b) (R b) + Game.advantage (R b) (I b)) :=
          add_le_add le_rfl (Game.advantage_triangle _ _ _)
      _ ≤ 1 / (2 : ℝ≥0) ^ (n + 1) + (3 / (2 : ℝ≥0) ^ n + Game.advantage (R b) (I b)) :=
          add_le_add (hGH b) (add_le_add (hHR b) le_rfl)
      _ = 1 / (2 : ℝ≥0) ^ (n + 1) + 3 / (2 : ℝ≥0) ^ n + Game.advantage (R b) (I b) := by ring
  have hI01 : I false = I true := pSubgroupIdealGame_ouDistinguisher_indep _ adversary n
  have hpow : 1 / (2 : ℝ≥0) ^ (n + 1) + 1 / (2 : ℝ≥0) ^ (n + 1) = 1 / (2 : ℝ≥0) ^ n := by
    rw [pow_succ']
    ring
  change Game.advantage
    (ProbComp.eval (Encryption.gameOn validMessages (keyGen gen) encryptMsg adversary false n))
    (ProbComp.eval (Encryption.gameOn validMessages (keyGen gen) encryptMsg adversary true n)) ≤ _
  rw [Encryption.eval_gameOn_eq_publicKeyGameOn, Encryption.eval_gameOn_eq_publicKeyGameOn]
  calc Game.advantage (G false) (G true)
      ≤ Game.advantage (G false) (I false) + Game.advantage (I true) (G true) := by
        simpa [hI01] using Game.advantage_triangle (G false) (I false) (G true)
    _ = Game.advantage (G false) (I false) + Game.advantage (G true) (I true) := by
        rw [Game.advantage_comm (I true) (G true)]
    _ ≤ (1 / (2 : ℝ≥0) ^ (n + 1) + 3 / (2 : ℝ≥0) ^ n + Game.advantage (R false) (I false)) +
        (1 / (2 : ℝ≥0) ^ (n + 1) + 3 / (2 : ℝ≥0) ^ n + Game.advantage (R true) (I true)) :=
        add_le_add (hGI false) (hGI true)
    _ = Game.advantage (R false) (I false) + Game.advantage (R true) (I true) +
        (1 / (2 : ℝ≥0) ^ (n + 1) + 1 / (2 : ℝ≥0) ^ (n + 1)) +
        3 / (2 : ℝ≥0) ^ n + 3 / (2 : ℝ≥0) ^ n := by ring
    _ = Game.advantage (R false) (I false) + Game.advantage (R true) (I true) +
        7 / (2 : ℝ≥0) ^ n := by
        rw [hpow]
        ring

/-- Step toward IND-CPA security of Okamoto–Uchiyama encryption from the `p`-subgroup
indistinguishability assumption: if `PSubgroupHard` holds and `gen n` samples primes `p` of
bit-length at least `n`, then Okamoto–Uchiyama encryption is IND-CPA secure on `validMessages`. -/
theorem PSubgroupHard.indcpaOn {gen : ℕ → ProbComp ModulusDesc}
    (h : PSubgroupHard fun n => ProbComp.eval (gen n))
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size) :
    Encryption.INDCPAOn validMessages encNat (keyGen gen) encryptMsg := by
  intro adversary hadv
  have hneg0 := h (ouDistinguisher adversary false) (isPPTOn_ouDistinguisher hadv false)
  have hneg1 := h (ouDistinguisher adversary true) (isPPTOn_ouDistinguisher hadv true)
  negligible using fun n => advantage_ouGameOn_le_pSubgroup (hsize n) adversary

end Cslib.Crypto.OkamotoUchiyama
