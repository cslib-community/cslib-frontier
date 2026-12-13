/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/
module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Computational.Encryption.PolyTime
public import CslibFrontier.Crypto.Computational.Factoring
public import CslibFrontier.Crypto.Computational.OkamotoUchiyama.KeyGen
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Sqrt
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Crypto.Computational.Encryption.PublicKeyReplacement
import CslibFrontier.Crypto.Game.CloseTo.UniformNat
import CslibFrontier.Probability.Uniform
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.UniformRelabel

/-!
# Cryptographic Security Steps for Okamoto–Uchiyama under `PSubgroupHard`

This module defines the library's novel `p`-subgroup indistinguishability assumption
`PSubgroupHard` over `N = p ^ 2 * q` (comparing a uniform element of `⟨h⟩` against a uniform
element of `⟨g⟩` for uniform valid bases `g ∈ validBaseUnits d.p d.q` and `h = g ^ N`), proves
that the Jacobi symbol `(x / N)` has identical distribution in both games
(`map_jacobiSym_pSubgroupReal_eq_ideal`), shows that `PSubgroupHard` implies
`ModulusFactoringHard` on the induced `p ^ 2 * q` modulus distribution
(`PSubgroupHard.modulusFactoringHard`), and proves an IND-CPA security step for
`(keyGenFromModulus gen, encrypt)` on `validMessages` under `PSubgroupHard`
(`PSubgroupHard.indcpaOn`).

## Main definitions

* `Cslib.Crypto.OkamotoUchiyama.PSubgroupChallenge`,
  `Cslib.Crypto.OkamotoUchiyama.encPSubgroupChallenge`,
  `Cslib.Crypto.OkamotoUchiyama.pSubgroupChallengeOf`: `p`-subgroup challenge record, its
  `enc_structure` bitstring encoding, and constructor.
* `Cslib.Crypto.OkamotoUchiyama.pSubgroupRealGame`,
  `Cslib.Crypto.OkamotoUchiyama.pSubgroupIdealGame`,
  `Cslib.Crypto.OkamotoUchiyama.PSubgroupHard`: the real (`⟨h⟩`) and ideal (`⟨g⟩`) subgroup
  games and the novel `p`-subgroup indistinguishability assumption.
* `Cslib.Crypto.OkamotoUchiyama.extractPrimeP`, `Cslib.Crypto.OkamotoUchiyama.psEulerTest`,
  `Cslib.Crypto.OkamotoUchiyama.factorToPS`: explicit uniform strict-PPT reduction from factoring
  `N = p ^ 2 * q` to `PSubgroupHard`.
* `Cslib.Crypto.OkamotoUchiyama.ouDistinguisher`: explicit uniform strict-PPT reduction from
  IND-CPA distinguishing against `(keyGenFromModulus gen, encrypt)` to `PSubgroupHard`.

## Main results

* `Cslib.Crypto.OkamotoUchiyama.map_jacobiSym_pSubgroupReal_eq_ideal`: the Jacobi symbol
  `jacobiSym x N` has the exact same distribution on `⟨h⟩` and `⟨g⟩` for every modulus `d` and
  valid base `g`.
* `Cslib.Crypto.OkamotoUchiyama.extractPrimeP_eq_p`: `extractPrimeP` recovers `d.p` from any
  nontrivial factorization of `modulus d.p d.q`.
* `Cslib.Crypto.OkamotoUchiyama.PSubgroupHard.modulusFactoringHard`: `PSubgroupHard` implies
  `ModulusFactoringHard` on the induced `p ^ 2 * q` modulus law.
* `Cslib.Crypto.OkamotoUchiyama.advantage_ouGameOn_le_pSubgroup`,
  `Cslib.Crypto.OkamotoUchiyama.PSubgroupHard.indcpaOn`: concrete and asymptotic IND-CPA security
  steps for Okamoto–Uchiyama encryption under `PSubgroupHard`.

## References

* Tatsuaki Okamoto and Shigenori Uchiyama, *A new public-key cryptosystem as secure as factoring*,
  EUROCRYPT 1998 (background motivation for the `p`-subgroup assumption; `PSubgroupHard` is novel to
  this library and no source locator is claimed).
-/

open scoped ENNReal NNReal Cslib.Probability.PMF
open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

public section

namespace Cslib.Crypto.OkamotoUchiyama

private lemma modulus_one_lt (d : ModulusDesc) : 1 < modulus d.p d.q := by
  have hp := d.two_lt_p
  have hq := d.two_lt_q
  unfold modulus
  nlinarith

/-! ### The `p`-Subgroup Indistinguishability Assumption -/

/-- A challenge instance `(N, g, h, x)` for the `p`-subgroup indistinguishability game. -/
structure PSubgroupChallenge where
  /-- The public modulus `N = p ^ 2 * q`. -/
  nMod : ℕ
  /-- The valid unit generator `g` modulo `N`. -/
  baseG : ℕ
  /-- The subgroup generator `h = g ^ N mod N`. -/
  baseH : ℕ
  /-- The challenge element `x ∈ ⟨g⟩ ≤ (ZMod N)ˣ`. -/
  elemX : ℕ
  deriving DecidableEq, Repr

/-- Bitstring encoding of `PSubgroupChallenge` as `(nMod, baseG, baseH, elemX)`. -/
enc_structure encPSubgroupChallenge : PSubgroupChallenge where
  nMod : encNat,
  baseG : encNat,
  baseH : encNat,
  elemX : encNat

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

/-- The real `p`-subgroup game, where `x` is sampled uniformly from the subgroup `⟨h⟩`. -/
noncomputable def pSubgroupRealGame (setup : ℕ → PMF ModulusDesc)
    (D : ℕ → PSubgroupChallenge → ProbComp Bool) (n : ℕ) : Game := do
  let d ← setup n
  let g ← PMF.uniformOfFintype (validBaseUnits d.p d.q)
  let x ← PMF.uniformOfFintype (Subgroup.zpowers (publicHUnit d.p d.q g.val))
  ProbComp.eval (D n (pSubgroupChallengeOf d g x.val))

/-- The ideal `p`-subgroup game, where `x` is sampled uniformly from the cyclic subgroup `⟨g⟩`. -/
noncomputable def pSubgroupIdealGame (setup : ℕ → PMF ModulusDesc)
    (D : ℕ → PSubgroupChallenge → ProbComp Bool) (n : ℕ) : Game := do
  let d ← setup n
  let g ← PMF.uniformOfFintype (validBaseUnits d.p d.q)
  let x ← PMF.uniformOfFintype (Subgroup.zpowers g.val)
  ProbComp.eval (D n (pSubgroupChallengeOf d g x.val))

/-- The `p`-subgroup indistinguishability assumption for an Okamoto–Uchiyama modulus generator.

This computational assumption is novel to this library; no local cited source in `references.bib`
states this exact `(N, g, h, x)` distinguishing game over an arbitrary `setup : ℕ → PMF ModulusDesc`
law. Motivated by the informal `p`-subgroup problem of Okamoto and Uchiyama (EUROCRYPT 1998), it
asserts that no uniform strict-PPT distinguisher can distinguish a uniform element of `⟨h⟩`
(`h = g ^ N`) from a uniform element of the ambient cyclic subgroup `⟨g⟩` given `(N, g, h)` for
uniform valid bases `g ∈ validBaseUnits d.p d.q`.

Relation and plausibility: `PSubgroupHard` implies `ModulusFactoringHard` on the induced
`p ^ 2 * q` modulus distribution (`PSubgroupHard.modulusFactoringHard`). For hard modulus
generators with large primes (such as balanced `n`-bit primes), `⟨h⟩ ≤ ⟨g⟩` has index dividing
`N = p ^ 2 * q` (exactly `p` whenever `gcd(N, (p - 1) * (q - 1)) = 1`), so `⟨h⟩` and `⟨g⟩` have
identical `ℓ`-primary structure for every prime `ℓ ∉ {p, q}`—and in particular identical Jacobi
symbol distribution `jacobiSym x N` (`map_jacobiSym_pSubgroupReal_eq_ideal`)—leaving no known
polynomial-time distinguisher without factoring `N`. -/
@[expose] def PSubgroupHard (setup : ℕ → PMF ModulusDesc) : Prop :=
  ∀ D : ℕ → PSubgroupChallenge → ProbComp Bool,
    IsPPTOn (encProd encUnary encPSubgroupChallenge) encBool (fun p => D p.1 p.2) →
    Negligible fun n =>
      Game.advantage (pSubgroupRealGame setup D n) (pSubgroupIdealGame setup D n)

/-! ### Jacobi-Symbol Invariance between `⟨h⟩` and `⟨g⟩` -/

private theorem modulus_odd (d : ModulusDesc) : Odd (modulus d.p d.q) := by
  have hp : Odd d.p := d.prime_p.odd_of_ne_two (by have := d.two_lt_p; omega)
  have hq : Odd d.q := d.prime_q.odd_of_ne_two (by have := d.two_lt_q; omega)
  exact (hp.pow).mul hq

private theorem jacobiSym_unit_cases (d : ModulusDesc) (u : (ZMod (modulus d.p d.q))ˣ) :
    jacobiSym ((u.val : ZMod (modulus d.p d.q)).val : ℤ) (modulus d.p d.q) = 1 ∨
      jacobiSym ((u.val : ZMod (modulus d.p d.q)).val : ℤ) (modulus d.p d.q) = -1 :=
  jacobiSym.eq_one_or_neg_one
    ((Int.gcd_natCast_natCast _ _).trans (ZMod.val_coe_unit_coprime u))

private def jacobiUnitsHom (d : ModulusDesc) : (ZMod (modulus d.p d.q))ˣ →* ℤˣ where
  toFun u := if jacobiSym ((u.val : ZMod (modulus d.p d.q)).val : ℤ) (modulus d.p d.q) = 1
    then 1 else -1
  map_one' := by
    have : Fact (1 < modulus d.p d.q) := ⟨modulus_one_lt d⟩
    simp [ZMod.val_one]
  map_mul' u v := by
    let N := modulus d.p d.q
    have hmul : jacobiSym (((u * v).val : ZMod N).val : ℤ) N =
        jacobiSym ((u.val : ZMod N).val : ℤ) N * jacobiSym ((v.val : ZMod N).val : ℤ) N := by
      have hval : ((u * v).val : ZMod N).val = ((u.val : ZMod N).val * (v.val : ZMod N).val) % N :=
        ZMod.val_mul u.val v.val
      rw [hval, Int.natCast_emod, ← jacobiSym.mod_left, Nat.cast_mul, jacobiSym.mul_left]
    change (if jacobiSym (((u * v).val : ZMod N).val : ℤ) N = 1 then (1 : ℤˣ) else -1) =
      (if jacobiSym ((u.val : ZMod N).val : ℤ) N = 1 then (1 : ℤˣ) else -1) *
      (if jacobiSym ((v.val : ZMod N).val : ℤ) N = 1 then (1 : ℤˣ) else -1)
    rw [hmul]
    rcases jacobiSym_unit_cases d u with hu | hu <;>
      rcases jacobiSym_unit_cases d v with hv | hv <;>
      simp only [N, hu, hv] <;> decide

private theorem coe_jacobiUnitsHom (d : ModulusDesc) (u : (ZMod (modulus d.p d.q))ˣ) :
    ((jacobiUnitsHom d u : ℤˣ) : ℤ) =
      jacobiSym ((u.val : ZMod (modulus d.p d.q)).val : ℤ) (modulus d.p d.q) := by
  change ((if jacobiSym ((u.val : ZMod (modulus d.p d.q)).val : ℤ) (modulus d.p d.q) = 1
      then (1 : ℤˣ) else -1 : ℤˣ) : ℤ) = _
  rcases jacobiSym_unit_cases d u with hu | hu <;> simp only [hu] <;> decide

private theorem map_jacobiUnitsHom_zpowers (d : ModulusDesc) (u : (ZMod (modulus d.p d.q))ˣ) :
    (PMF.uniformOfFintype (Subgroup.zpowers u)).map (fun x => jacobiUnitsHom d x.val) =
      if jacobiUnitsHom d u = 1 then PMF.pure 1 else PMF.uniformOfFintype ℤˣ := by
  let χ : Subgroup.zpowers u →* ℤˣ := (jacobiUnitsHom d).comp (Subgroup.zpowers u).subtype
  change (PMF.uniformOfFintype (Subgroup.zpowers u)).map χ = _
  split_ifs with h1
  · have hconst : ∀ x : Subgroup.zpowers u, χ x = 1 := by
      intro x
      rcases Subgroup.mem_zpowers_iff.mp x.property with ⟨k, hk⟩
      change jacobiUnitsHom d x.val = 1
      rw [← hk, map_zpow, h1, one_zpow]
    rw [show (⇑χ : Subgroup.zpowers u → ℤˣ) = Function.const _ 1 from funext hconst]
    exact PMF.map_const _ _
  · have hneg : jacobiUnitsHom d u = -1 := by
      rcases Int.units_eq_one_or (jacobiUnitsHom d u) with h | h
      · exact False.elim (h1 h)
      · exact h
    have hsurj : Function.Surjective χ := fun z => by
      rcases Int.units_eq_one_or z with rfl | rfl
      · exact ⟨1, map_one χ⟩
      · exact ⟨⟨u, Subgroup.mem_zpowers u⟩, hneg⟩
    exact Probability.PMF.uniformOfFintype_map_monoidHom χ hsurj

/-- The Jacobi symbol `(x / N)` has the exact same distribution on `⟨h⟩` and on `⟨g⟩` for every
modulus `d : ModulusDesc` and valid base `g : validBaseUnits d.p d.q`. -/
theorem map_jacobiSym_pSubgroupReal_eq_ideal (d : ModulusDesc) (g : validBaseUnits d.p d.q) :
    (PMF.uniformOfFintype (Subgroup.zpowers (publicHUnit d.p d.q g.val))).map
        (fun x => jacobiSym ((x.val.val : ZMod (modulus d.p d.q)).val : ℤ) (modulus d.p d.q)) =
      (PMF.uniformOfFintype (Subgroup.zpowers g.val)).map
        (fun x => jacobiSym ((x.val.val : ZMod (modulus d.p d.q)).val : ℤ) (modulus d.p d.q)) := by
  have hodd : Odd (modulus d.p d.q) := modulus_odd d
  have hh : jacobiUnitsHom d (publicHUnit d.p d.q g.val) = jacobiUnitsHom d g.val := by
    rw [publicHUnit, map_pow]
    rcases Int.units_eq_one_or (jacobiUnitsHom d g.val) with h | h
    · rw [h, one_pow]
    · rw [h, hodd.neg_one_pow]
  have hreal : (fun x : Subgroup.zpowers (publicHUnit d.p d.q g.val) =>
      jacobiSym ((x.val.val : ZMod (modulus d.p d.q)).val : ℤ) (modulus d.p d.q)) =
      (fun z : ℤˣ => (z : ℤ)) ∘ (fun x => jacobiUnitsHom d x.val) :=
    funext fun x => (coe_jacobiUnitsHom d x.val).symm
  have hideal : (fun x : Subgroup.zpowers g.val =>
      jacobiSym ((x.val.val : ZMod (modulus d.p d.q)).val : ℤ) (modulus d.p d.q)) =
      (fun z : ℤˣ => (z : ℤ)) ∘ (fun x => jacobiUnitsHom d x.val) :=
    funext fun x => (coe_jacobiUnitsHom d x.val).symm
  rw [hreal, hideal, ← PMF.map_comp, ← PMF.map_comp, map_jacobiUnitsHom_zpowers,
    map_jacobiUnitsHom_zpowers, hh]

/-! ### Reduction from Factoring `N = p ^ 2 * q` to `PSubgroupHard` -/

/-- Recover the prime factor `p` from any nontrivial factorization `a * b = p ^ 2 * q`. -/
@[expose] def extractPrimeP (a b : ℕ) : ℕ :=
  let g := Nat.gcd a b
  if 1 < g then g else if a.sqrt ^ 2 = a then a.sqrt else b.sqrt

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
    · refine Or.inl ⟨by ring, ?_⟩
      have hmul : d.p * b = d.p * (d.p * d.q) := by
        calc d.p * b = d.p ^ 1 * 1 * b := by ring
          _ = modulus d.p d.q := hab
          _ = d.p * (d.p * d.q) := by unfold modulus; ring
      exact Nat.eq_of_mul_eq_mul_left d.prime_p.pos hmul
    · refine Or.inr (Or.inr (Or.inl ⟨by ring, ?_⟩))
      have hmul : d.p ^ 2 * b = d.p ^ 2 * d.q := by
        calc d.p ^ 2 * b = d.p ^ 2 * 1 * b := by ring
          _ = modulus d.p d.q := hab
          _ = d.p ^ 2 * d.q := rfl
      exact Nat.eq_of_mul_eq_mul_left (pow_pos d.prime_p.pos 2) hmul
  · interval_cases i
    · refine Or.inr (Or.inr (Or.inr ⟨by ring, ?_⟩))
      have hmul : d.q * b = d.q * d.p ^ 2 := by
        calc d.q * b = d.p ^ 0 * d.q * b := by ring
          _ = modulus d.p d.q := hab
          _ = d.q * d.p ^ 2 := by unfold modulus; ring
      exact Nat.eq_of_mul_eq_mul_left d.prime_q.pos hmul
    · refine Or.inr (Or.inl ⟨by ring, ?_⟩)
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
  · have hg : Nat.gcd (d.p ^ 2) d.q = 1 := (modulus_coprime_parts d).gcd_eq_one
    simp only [extractPrimeP, hg, lt_irrefl, ↓reduceIte, hsq]
  · have hg : Nat.gcd d.q (d.p ^ 2) = 1 := (modulus_coprime_parts d).symm.gcd_eq_one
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

attribute [local fun_prop] computableInPolyTime_powMod ComputableInPolyTime.binary_sqrt'

private theorem isPPTOn_factorToPS {F : ℕ → ℕ → ProbComp (ℕ × ℕ)}
    (hF : IsPPTOn (encProd encUnary encNat) (encProd encNat encNat) (fun p => F p.1 p.2)) :
    IsPPTOn (encProd encUnary encPSubgroupChallenge) encBool
      (fun p => factorToPS F p.1 p.2) := by
  have _ : ComputableInPolyTime (fun p : ℕ × ℕ => Nat.gcd p.1 p.2) (encProd encNat encNat) encNat :=
    ComputableInPolyTime.binary_gcd' (.fst _ _) (.snd _ _)
  have hsq : ∀ m : ℕ, m ^ 2 = m * m := sq
  unfold factorToPS
  simp only [psEulerTest, extractPrimeP, hsq]
  realize_ppt

private theorem powMod_unit_psq_eq_one_iff (d : ModulusDesc) (u : (ZMod (modulus d.p d.q))ˣ) :
    powMod (d.p ^ 2) (u.val : ZMod (modulus d.p d.q)).val (d.p - 1) = 1 ↔
      (reducePSq d.p d.q u.val) ^ (d.p - 1) = 1 := by
  rw [powMod_psq_eq_one_iff d.prime_p.one_lt, ← map_natCast (reducePSq d.p d.q),
    ZMod.natCast_zmod_val]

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
        rw [extractPrimeP_eq_p d ha hb hab, powMod_unit_psq_eq_one_iff]
        exact reducePSq_zpowers_pow_sub_one d g x
      simp [ha, hb, hab, hpow1]
    · have hneg : ¬ (1 < a ∧ 1 < b ∧ a * b = modulus d.p d.q ∧
          powMod (extractPrimeP a b ^ 2) (x.val.val : ZMod (modulus d.p d.q)).val
            (extractPrimeP a b - 1) = 1) :=
        fun hx => hfac ⟨hx.1, hx.2.1, hx.2.2.1⟩
      simp [hfac, hneg]
  simp_rw [hinner, PMF.bind_const]

private theorem validBaseLeftHom_zpowers_surjective (d : ModulusDesc) (g : validBaseUnits d.p d.q) :
    Function.Surjective ((validBaseLeftHom d).comp (Subgroup.zpowers g.val).subtype) := by
  have : Fact d.p.Prime := ⟨d.prime_p⟩
  let ψ := (validBaseLeftHom d).comp (Subgroup.zpowers g.val).subtype
  have hg_ne : validBaseLeftHom d g.val ≠ 1 := by
    have hmem : (reducePSq d.p d.q g.val.val) ^ (d.p - 1) ≠ 1 :=
      (Finset.mem_filter.mp g.property).2
    exact (reducePSq_pow_eq_one_iff d g.val).not.mp hmem
  have ha_ne : Multiplicative.toAdd (validBaseLeftHom d g.val) ≠ 0 :=
    fun h0 => hg_ne (Multiplicative.toAdd.injective h0)
  intro y
  let k : ℕ := (Multiplicative.toAdd y * (Multiplicative.toAdd (validBaseLeftHom d g.val))⁻¹).val
  refine ⟨⟨g.val, Subgroup.mem_zpowers g.val⟩ ^ k, ?_⟩
  rw [map_pow]
  apply Multiplicative.toAdd.injective
  change (k : ℕ) • Multiplicative.toAdd (validBaseLeftHom d g.val) = Multiplicative.toAdd y
  rw [nsmul_eq_mul, ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ ha_ne, mul_one]

private theorem uniform_psEulerTest_le_third (d : ModulusDesc) (g : validBaseUnits d.p d.q)
    (a b : ℕ) :
    3 * (((PMF.uniformOfFintype (Subgroup.zpowers g.val)).bind fun x =>
      PMF.pure (psEulerTest (modulus d.p d.q)
        (x.val.val : ZMod (modulus d.p d.q)).val a b)) true) ≤
      (PMF.pure (decide (1 < a ∧ 1 < b ∧ a * b = modulus d.p d.q)) true) := by
  have : NeZero d.p := ⟨d.prime_p.ne_zero⟩
  by_cases hfac : 1 < a ∧ 1 < b ∧ a * b = modulus d.p d.q
  · rcases hfac with ⟨ha, hb, hab⟩
    simp only [ha, hb, hab, and_self, decide_true, PMF.pure_apply, ↓reduceIte]
    let ψ := (validBaseLeftHom d).comp (Subgroup.zpowers g.val).subtype
    have hpred : ∀ x : Subgroup.zpowers g.val,
        psEulerTest (modulus d.p d.q) (x.val.val : ZMod (modulus d.p d.q)).val a b =
          decide (ψ x = 1) := by
      intro x
      simp only [psEulerTest, decide_eq_decide]
      refine ⟨fun ⟨_, _, _, hp⟩ => ?_, fun hp => ⟨ha, hb, hab, ?_⟩⟩
      · rw [extractPrimeP_eq_p d ha hb hab, powMod_unit_psq_eq_one_iff,
          reducePSq_pow_eq_one_iff] at hp
        exact hp
      · rw [extractPrimeP_eq_p d ha hb hab, powMod_unit_psq_eq_one_iff,
          reducePSq_pow_eq_one_iff]
        exact hp
    have hmap : ((PMF.uniformOfFintype (Subgroup.zpowers g.val)).bind fun x =>
        PMF.pure (decide (ψ x = 1))) true =
        ((PMF.uniformOfFintype (Subgroup.zpowers g.val)).map ψ) 1 := by
      rw [PMF.bind_apply, PMF.map_apply]
      refine tsum_congr fun x => ?_
      by_cases hx : ψ x = 1
      · simp [hx]
      · simp [hx, Ne.symm hx]
    simp_rw [hpred]
    rw [hmap, Probability.PMF.uniformOfFintype_map_monoidHom ψ
        (validBaseLeftHom_zpowers_surjective d g),
      PMF.uniformOfFintype_apply, Fintype.card_multiplicative, ZMod.card]
    have hp3 : (3 : ℝ≥0∞) ≤ d.p := by exact_mod_cast (show 3 ≤ d.p from d.two_lt_p)
    calc (3 : ℝ≥0∞) * (d.p : ℝ≥0∞)⁻¹
        ≤ (d.p : ℝ≥0∞) * (d.p : ℝ≥0∞)⁻¹ := mul_le_mul_of_nonneg_right hp3 zero_le
      _ = 1 := ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr d.prime_p.ne_zero)
          (ENNReal.natCast_ne_top _)
  · have hfalse : ∀ x : Subgroup.zpowers g.val,
        psEulerTest (modulus d.p d.q) (x.val.val : ZMod (modulus d.p d.q)).val a b = false := by
      intro x
      have hneg : ¬ (1 < a ∧ 1 < b ∧ a * b = modulus d.p d.q ∧
          powMod (extractPrimeP a b ^ 2) (x.val.val : ZMod (modulus d.p d.q)).val
            (extractPrimeP a b - 1) = 1) :=
        fun hx => hfac ⟨hx.1, hx.2.1, hx.2.2.1⟩
      simp [psEulerTest, hneg]
    simp [hfac, hfalse]

private theorem three_mul_succProbability_pSubgroupIdealGame_factorToPS_le
    (setup : ℕ → PMF ModulusDesc) (F : ℕ → ℕ → ProbComp (ℕ × ℕ)) (n : ℕ) :
    3 * Game.succProbability (pSubgroupIdealGame setup (factorToPS F) n) ≤
      Game.succProbability
        (modulusFactoringGame (fun k => (setup k).map fun d => modulus d.p d.q) F n) := by
  have hswap : pSubgroupIdealGame setup (factorToPS F) n =
      (setup n).bind fun d =>
        (PMF.uniformOfFintype (validBaseUnits d.p d.q)).bind fun g =>
          (ProbComp.eval (F n (modulus d.p d.q))).bind fun ab =>
            (PMF.uniformOfFintype (Subgroup.zpowers g.val)).bind fun x =>
              PMF.pure (psEulerTest (modulus d.p d.q)
                (x.val.val : ZMod (modulus d.p d.q)).val ab.1 ab.2) := by
    simp only [pSubgroupIdealGame, factorToPS, pSubgroupChallengeOf, pmf_norm]
    pmf_swap with d g ab
    rfl
  have hle : (3 : ℝ≥0∞) * pSubgroupIdealGame setup (factorToPS F) n true ≤
      modulusFactoringGame (fun k => (setup k).map fun d => modulus d.p d.q) F n true := by
    rw [hswap]
    simp only [modulusFactoringGame, pmf_norm]
    rw [PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun d => ?_
    simp only [PMF.bind_apply]
    have hsumg : (∑' g : validBaseUnits d.p d.q,
        PMF.uniformOfFintype (validBaseUnits d.p d.q) g) = 1 := PMF.tsum_coe _
    calc (3 : ℝ≥0∞) * (setup n d * ∑' g : validBaseUnits d.p d.q,
          PMF.uniformOfFintype (validBaseUnits d.p d.q) g *
          ∑' ab : ℕ × ℕ, ProbComp.eval (F n (modulus d.p d.q)) ab *
            ∑' x : Subgroup.zpowers g.val,
              PMF.uniformOfFintype (Subgroup.zpowers g.val) x *
              PMF.pure (psEulerTest (modulus d.p d.q)
                (x.val.val : ZMod (modulus d.p d.q)).val ab.1 ab.2) true)
        = setup n d * ∑' g : validBaseUnits d.p d.q,
            PMF.uniformOfFintype (validBaseUnits d.p d.q) g *
            ∑' ab : ℕ × ℕ, ProbComp.eval (F n (modulus d.p d.q)) ab *
              (3 * (((PMF.uniformOfFintype (Subgroup.zpowers g.val)).bind fun x =>
                PMF.pure (psEulerTest (modulus d.p d.q)
                  (x.val.val : ZMod (modulus d.p d.q)).val ab.1 ab.2)) true)) := by
            rw [mul_left_comm, ← ENNReal.tsum_mul_left]
            congr 1; refine tsum_congr fun g => ?_
            rw [mul_left_comm, ← ENNReal.tsum_mul_left]
            congr 1; refine tsum_congr fun ab => ?_
            rw [PMF.bind_apply]
            ring
      _ ≤ setup n d * ∑' g : validBaseUnits d.p d.q,
            PMF.uniformOfFintype (validBaseUnits d.p d.q) g *
            ∑' ab : ℕ × ℕ, ProbComp.eval (F n (modulus d.p d.q)) ab *
              PMF.pure (decide (1 < ab.1 ∧ 1 < ab.2 ∧ ab.1 * ab.2 = modulus d.p d.q)) true := by
            refine mul_le_mul_of_nonneg_left (tsum_le_tsum fun g => ?_) zero_le
            refine mul_le_mul_of_nonneg_left (tsum_le_tsum fun ab => ?_) zero_le
            exact mul_le_mul_of_nonneg_left (uniform_psEulerTest_le_third d g ab.1 ab.2) zero_le
      _ = setup n d * ∑' ab : ℕ × ℕ, ProbComp.eval (F n (modulus d.p d.q)) ab *
            PMF.pure (decide (1 < ab.1 ∧ 1 < ab.2 ∧ ab.1 * ab.2 = modulus d.p d.q)) true := by
            rw [ENNReal.tsum_mul_right, hsumg, one_mul]
  ennreal_to_nnreal [Game.succProbability] using hle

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
        cast_linarith [h3]
    _ ≤ (3 / 2 : ℝ≥0) * Game.advantage (pSubgroupRealGame setup (factorToPS F) n)
          (pSubgroupIdealGame setup (factorToPS F) n) := by
        gcongr

/-- Step toward factoring hardness from the novel `p`-subgroup indistinguishability assumption:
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

private theorem isPPTOn_ouDistinguisher {adversary : Encryption.AdversaryOf ℕ}
    (hadv : adversary.IsPPT encNat) (bit : Bool) :
    IsPPTOn (encProd encUnary encPSubgroupChallenge) encBool
      (fun p => ouDistinguisher adversary bit p.1 p.2) := by
  have _ : ComputableInPolyTime (fun (n, pk, m₀, m₁) => validMessages n pk m₀ m₁)
      (encProd encUnary (encProd encBits (encProd encNat encNat))) encBool :=
    computableInPolyTime_validMessages
  dsimp only [ouDistinguisher, PSubgroupChallenge.toPublicKey, publicKeyOf]
  cases bit <;> realize_ppt

/-- Raising an element `u` of a finite group to a uniform exponent in `ZMod N` is within total
variation distance `orderOf u / N` of uniform over `Subgroup.zpowers u`. -/
private theorem dist_map_pow_uniformOfFintype_zpowers_le_div {G : Type*} [Group G] [Fintype G]
    (u : G) (N : ℕ) [NeZero N] :
    dist ((PMF.uniformOfFintype (ZMod N)).map fun r : ZMod N => u ^ r.val)
      ((PMF.uniformOfFintype (Subgroup.zpowers u)).map Subtype.val) ≤
      (orderOf u : ℝ) / (N : ℝ) := by
  classical
  let k := orderOf u
  have hk_pos : 0 < k := orderOf_pos u
  have : NeZero k := ⟨hk_pos.ne'⟩
  let f : ZMod k → Subgroup.zpowers u := fun a =>
    ⟨u ^ a.val, Subgroup.mem_zpowers_iff.mpr ⟨a.val, zpow_natCast u a.val⟩⟩
  have hf_inj : Function.Injective f := fun a b hab =>
    ZMod.val_injective k (pow_injOn_Iio_orderOf (ZMod.val_lt a) (ZMod.val_lt b)
      (congrArg Subtype.val hab))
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
    rw [← PMF.map_comp]
    relabel_uniform e.symm
    simp
  rw [hfactor, ← PMF.map_comp, hunif, hfin]
  exact (Probability.PMF.dist_map_le _ _ _).trans
    (Probability.PMF.dist_map_natCast_uniformOfFintype_le_div N k)

private theorem closeTo_pow_publicHUnit_zpowers (d : ModulusDesc) (g : validBaseUnits d.p d.q) :
    dist ((PMF.uniformOfFintype (ZMod (modulus d.p d.q))).map
      fun r : ZMod (modulus d.p d.q) => publicHUnit d.p d.q g.val ^ r.val)
      ((PMF.uniformOfFintype (Subgroup.zpowers (publicHUnit d.p d.q g.val))).map Subtype.val) ≤
      1 / (d.p : ℝ≥0) := by
  let N := modulus d.p d.q
  let u := publicHUnit d.p d.q g.val
  have hN_pos : 0 < N := modulus_pos d.prime_p.pos d.prime_q.pos
  have : NeZero N := ⟨hN_pos.ne'⟩
  have : Fact d.p.Prime := ⟨d.prime_p⟩
  have : Fact d.q.Prime := ⟨d.prime_q⟩
  have hk_dvd : orderOf u ∣ (d.p - 1) * (d.q - 1) := orderOf_publicHUnit_dvd d.ne_pq g.val
  have hphi_pos : 0 < (d.p - 1) * (d.q - 1) :=
    mul_pos (Nat.sub_pos_of_lt d.prime_p.one_lt) (Nat.sub_pos_of_lt d.prime_q.one_lt)
  have hk_le : orderOf u ≤ d.p * d.q := (Nat.le_of_dvd hphi_pos hk_dvd).trans
    (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _))
  have hk_le_nn : (orderOf u : ℝ≥0) / (N : ℝ≥0) ≤ 1 / (d.p : ℝ≥0) := by
    have hp_pos : (0 : ℝ≥0) < d.p := Nat.cast_pos.mpr d.prime_p.pos
    have hN_posR : (0 : ℝ≥0) < N := Nat.cast_pos.mpr hN_pos
    rw [div_le_div_iff₀ hN_posR hp_pos, one_mul]
    have hk_leR : (orderOf u : ℝ≥0) ≤ d.p * d.q := by exact_mod_cast hk_le
    calc (orderOf u : ℝ≥0) * d.p ≤ (d.p * d.q) * d.p :=
          mul_le_mul_of_nonneg_right hk_leR (by positivity)
      _ = N := by unfold N modulus; push_cast; ring
  exact (dist_map_pow_uniformOfFintype_zpowers_le_div u N).trans
    (by exact_mod_cast hk_le_nn)

private theorem inv_prime_le_two_div_two_pow {p n : ℕ} (hp : 0 < p) (hsize : n ≤ p.size) :
    1 / (p : ℝ≥0) ≤ 2 / (2 : ℝ≥0) ^ n := by
  have hpow_size : 2 ^ (p.size - 1) ≤ p :=
    Nat.lt_size.mp (Nat.sub_lt (Nat.size_pos.mpr hp) Nat.one_pos)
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
    rw [pow_succ']
    cast_nlinarith [hpow_le']

private lemma powMod_unit_val (d : ModulusDesc) (u : (ZMod (modulus d.p d.q))ˣ) (r : ℕ) :
    powMod (modulus d.p d.q) (u.val : ZMod (modulus d.p d.q)).val r =
      ((u ^ r).val : ZMod (modulus d.p d.q)).val := by
  let N := modulus d.p d.q
  have hN_pos : 0 < N := modulus_pos d.prime_p.pos d.prime_q.pos
  have : NeZero N := ⟨hN_pos.ne'⟩
  have : Fact (1 < N) := ⟨modulus_one_lt d⟩
  rw [powMod_of_ne_zero hN_pos.ne', ← ZMod.val_natCast_of_lt (Nat.mod_lt _ hN_pos),
    ZMod.natCast_mod, Nat.cast_pow, ZMod.natCast_zmod_val, Units.val_pow_eq_pow_val]

private lemma mul_powMod_unit_val (d : ModulusDesc) (u x : (ZMod (modulus d.p d.q))ˣ) (m : ℕ) :
    (powMod (modulus d.p d.q) (u.val : ZMod (modulus d.p d.q)).val m *
      (x.val : ZMod (modulus d.p d.q)).val) % modulus d.p d.q =
      ((u ^ m * x).val : ZMod (modulus d.p d.q)).val := by
  let N := modulus d.p d.q
  have hN_pos : 0 < N := modulus_pos d.prime_p.pos d.prime_q.pos
  have : NeZero N := ⟨hN_pos.ne'⟩
  have : Fact (1 < N) := ⟨modulus_one_lt d⟩
  rw [powMod_of_ne_zero hN_pos.ne']
  have hlt_mod :
      (((u.val : ZMod N).val ^ m % N) * (x.val : ZMod N).val) % N < N := Nat.mod_lt _ hN_pos
  rw [← ZMod.val_natCast_of_lt hlt_mod, ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod,
    Nat.cast_pow, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, Units.val_mul,
    Units.val_pow_eq_pow_val]

private theorem closeTo_encrypt_uniformZMod (d : ModulusDesc) (g : validBaseUnits d.p d.q)
    (n m : ℕ) :
    CloseTo
      (ProbComp.eval (encrypt n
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
  have hN_pos : 0 < N := modulus_pos d.prime_p.pos d.prime_q.pos
  have : NeZero N := ⟨hN_pos.ne'⟩
  have hsamp := (closeTo_uniform_sampleModNat (n + (encNat N).length) N).symm
  have hlt_nn : (N : ℝ≥0) / (2 : ℝ≥0) ^ (n + (encNat N).length) ≤ 1 / (2 : ℝ≥0) ^ n := by
    have hN_lt : (N : ℝ) < (2 : ℝ) ^ (encNat N).length := by
      have hlt : N < 2 ^ (encNat N).length := by
        simpa only [encNat_apply, Nat.size_eq_bits_len] using Nat.lt_size_self N
      exact_mod_cast hlt
    rw [← NNReal.coe_le_coe]
    push_cast
    rw [pow_add, div_le_div_iff₀ (mul_pos (pow_pos (by norm_num) n) (pow_pos (by norm_num) _))
      (pow_pos (by norm_num) n)]
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) n]
  have hlt : (N : ℝ≥0∞) / (2 : ℝ≥0∞) ^ (n + (encNat N).length) ≤ 1 / (2 : ℝ≥0∞) ^ n := by
    simpa [ENNReal.coe_div (pow_ne_zero _ two_ne_zero), ENNReal.coe_pow, ENNReal.coe_ofNat] using
      ENNReal.coe_le_coe.mpr hlt_nn
  have hmap := (hsamp.mono hlt).map (f ∘ ZMod.val)
  have heval : ProbComp.eval (encrypt n (publicKeyOf N gVal hVal) m) =
      (ProbComp.eval (ProbComp.sampleModNat (n + (encNat N).length) N)).map f := by
    simp only [encrypt, publicKeyOf, undelimit_encProd, dropDelimited_encProd, ofBits_encNat,
      ProbComp.eval_bind, ProbComp.eval_pure]
    exact PMF.bind_pure_comp _ _
  have hcongr : ((ProbComp.eval (ProbComp.sampleModNat (n + (encNat N).length) N)).map
      (Nat.cast : ℕ → ZMod N)).map (f ∘ ZMod.val) =
      ProbComp.eval (encrypt n (publicKeyOf N gVal hVal) m) := by
    rw [heval, PMF.map_comp]
    refine Probability.PMF.map_congr_on_support _ _ _ fun r hr => ?_
    rw [ProbComp.eval_sampleModNat, PMF.mem_support_map_iff] at hr
    obtain ⟨i, _, rfl⟩ := hr
    simp [Function.comp_def, ZMod.val_natCast, f]
  rw [hcongr] at hmap
  exact hmap

private theorem closeTo_encrypt_subgroup (d : ModulusDesc) (g : validBaseUnits d.p d.q)
    {n : ℕ} (hsize : n ≤ d.p.size) (m : ℕ) :
    CloseTo
      (ProbComp.eval (encrypt n
        (publicKeyOf (modulus d.p d.q) (g.val.val : ZMod (modulus d.p d.q)).val
          ((publicHUnit d.p d.q g.val).val : ZMod (modulus d.p d.q)).val) m))
      ((PMF.uniformOfFintype (Subgroup.zpowers (publicHUnit d.p d.q g.val))).map fun x =>
        encNat ((powMod (modulus d.p d.q)
          (g.val.val : ZMod (modulus d.p d.q)).val m *
          (x.val.val : ZMod (modulus d.p d.q)).val) % modulus d.p d.q))
      (3 / (2 : ℝ≥0∞) ^ n) := by
  let N := modulus d.p d.q
  let gVal := (g.val.val : ZMod N).val
  have h1 := closeTo_encrypt_uniformZMod d g n m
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
    ((PMF.uniformOfFintype (Subgroup.zpowers g.val)).bind fun x =>
      (ProbComp.eval (adversary.choose n (pSubgroupChallengeOf d g x.val).toPublicKey)).bind
        fun choice =>
          ProbComp.eval (if validMessages n (pSubgroupChallengeOf d g x.val).toPublicKey
              (Encryption.ChoiceOut.msg₀ choice) (Encryption.ChoiceOut.msg₁ choice) then
            let m := if b then Encryption.ChoiceOut.msg₁ choice
              else Encryption.ChoiceOut.msg₀ choice
            adversary.guess n (Encryption.ChoiceOut.state choice)
              (encNat ((powMod (pSubgroupChallengeOf d g x.val).nMod
                (pSubgroupChallengeOf d g x.val).baseG m *
                (pSubgroupChallengeOf d g x.val).elemX) %
                (pSubgroupChallengeOf d g x.val).nMod))
          else
            return false)) =
    (ProbComp.eval (adversary.choose n
      (publicKeyOf (modulus d.p d.q) (g.val.val : ZMod (modulus d.p d.q)).val
        ((publicHUnit d.p d.q g.val).val : ZMod (modulus d.p d.q)).val))).bind fun choice =>
      if validMessages n
          (publicKeyOf (modulus d.p d.q) (g.val.val : ZMod (modulus d.p d.q)).val
            ((publicHUnit d.p d.q g.val).val : ZMod (modulus d.p d.q)).val)
          (Encryption.ChoiceOut.msg₀ choice) (Encryption.ChoiceOut.msg₁ choice) then
        ((PMF.uniformOfFintype (Subgroup.zpowers g.val)).map
          fun y : Subgroup.zpowers g.val =>
            encNat (y.val.val : ZMod (modulus d.p d.q)).val).bind fun ct =>
          ProbComp.eval (adversary.guess n (Encryption.ChoiceOut.state choice) ct)
      else
        PMF.pure false := by
  have hpk : ∀ x : Subgroup.zpowers g.val,
      (pSubgroupChallengeOf d g x.val).toPublicKey =
        publicKeyOf (modulus d.p d.q) (g.val.val : ZMod (modulus d.p d.q)).val
          ((publicHUnit d.p d.q g.val).val : ZMod (modulus d.p d.q)).val := fun _ => rfl
  simp_rw [hpk]
  pmf_swap with choice
  by_cases hvalid : validMessages n
      (publicKeyOf (modulus d.p d.q) (g.val.val : ZMod (modulus d.p d.q)).val
        ((publicHUnit d.p d.q g.val).val : ZMod (modulus d.p d.q)).val)
      (Encryption.ChoiceOut.msg₀ choice) (Encryption.ChoiceOut.msg₁ choice) = true
  · let m := if b then Encryption.ChoiceOut.msg₁ choice else Encryption.ChoiceOut.msg₀ choice
    let gMem : Subgroup.zpowers g.val := ⟨g.val, Subgroup.mem_zpowers g.val⟩
    simp only [hvalid, ↓reduceIte, pSubgroupChallengeOf]
    simp_rw [show (if b = true then Encryption.ChoiceOut.msg₁ choice
      else Encryption.ChoiceOut.msg₀ choice) = m from rfl]
    simp_rw [mul_powMod_unit_val d g.val _ m]
    rw [PMF.bind_map]
    relabel_uniform (Equiv.mulLeft (gMem ^ m)) with x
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
        encrypt adversary bit n)
      (pSubgroupRealGame (fun k => ProbComp.eval (gen k)) (ouDistinguisher adversary bit) n)
      (3 / (2 : ℝ≥0∞) ^ n) := by
  simp only [Encryption.publicKeyGameOn, publicKeyLaw, pSubgroupRealGame, ouDistinguisher, pmf_norm]
  peel_binds d g
  have hH_eq : powMod (modulus d.p d.q) (g.val.val : ZMod (modulus d.p d.q)).val (modulus d.p d.q) =
      ((publicHUnit d.p d.q g.val).val : ZMod (modulus d.p d.q)).val :=
    powMod_unit_val d g.val (modulus d.p d.q)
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
      (closeTo_encrypt_subgroup d g (hsize d d_mem) m).bind_left
        (fun ct => ProbComp.eval (adversary.guess n (Encryption.ChoiceOut.state choice) ct))
  · simp only [Bool.eq_false_iff.mpr hvalid, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure,
      PMF.bind_const]
    exact (CloseTo.refl _).mono (zero_le (a := _))

/-- Concrete IND-CPA advantage bound for Okamoto–Uchiyama encryption in terms of the `p`-subgroup
distinguishing advantages on challenge bits `false` and `true`. -/
theorem advantage_ouGameOn_le_pSubgroup {gen : ℕ → ProbComp ModulusDesc} {n : ℕ}
    (hsize : ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size)
    (adversary : Encryption.AdversaryOf ℕ) :
    Encryption.advantage
        (Encryption.gameOn validMessages (keyGenFromModulus gen) encrypt adversary) n ≤
      Game.advantage
        (pSubgroupRealGame (fun k => ProbComp.eval (gen k)) (ouDistinguisher adversary false) n)
        (pSubgroupIdealGame (fun k => ProbComp.eval (gen k)) (ouDistinguisher adversary false) n) +
      Game.advantage
        (pSubgroupRealGame (fun k => ProbComp.eval (gen k)) (ouDistinguisher adversary true) n)
        (pSubgroupIdealGame (fun k => ProbComp.eval (gen k)) (ouDistinguisher adversary true) n) +
      7 / (2 : ℝ≥0) ^ n := by
  let pkReal := (ProbComp.eval (keyGenFromModulus gen n)).map Prod.fst
  let pkIdeal := publicKeyLaw (fun k => ProbComp.eval (gen k)) n
  let G := fun b =>
    Encryption.publicKeyGameOn validMessages pkReal encrypt adversary b n
  let H := fun b =>
    Encryption.publicKeyGameOn validMessages pkIdeal encrypt adversary b n
  let R := fun b =>
    pSubgroupRealGame (fun k => ProbComp.eval (gen k)) (ouDistinguisher adversary b) n
  let I := fun b =>
    pSubgroupIdealGame (fun k => ProbComp.eval (gen k)) (ouDistinguisher adversary b) n
  have hpk : CloseTo pkReal pkIdeal (1 / (2 : ℝ≥0) ^ (n + 1) : ℝ≥0) := by
    simpa [pkReal, pkIdeal, ENNReal.coe_div (pow_ne_zero _ two_ne_zero), ENNReal.coe_pow,
      ENNReal.coe_ofNat] using closeTo_keyGenFromModulus_publicKeyLaw gen n
  have hGH (b : Bool) : Game.advantage (G b) (H b) ≤ 1 / (2 : ℝ≥0) ^ (n + 1) :=
    Game.advantage_bind_le_of_closeTo hpk _
  have hHR (b : Bool) : Game.advantage (H b) (R b) ≤ 3 / (2 : ℝ≥0) ^ n := by
    have hc : CloseTo (H b) (R b) ((3 / (2 : ℝ≥0) ^ n : ℝ≥0) : ℝ≥0∞) := by
      simpa [H, R, ENNReal.coe_div (pow_ne_zero _ two_ne_zero), ENNReal.coe_pow,
        ENNReal.coe_ofNat] using
          publicKeyGameOn_publicKeyLaw_closeTo_pSubgroupReal hsize adversary b
    exact Game.closeTo_iff_advantage_le.mp hc
  have hI01 : I false = I true := pSubgroupIdealGame_ouDistinguisher_indep _ adversary n
  have hbound : Game.advantage (G false) (G true) ≤
      1 / (2 : ℝ≥0) ^ (n + 1) + 3 / (2 : ℝ≥0) ^ n + Game.advantage (R false) (I false) +
      Game.advantage (R true) (I true) + 3 / (2 : ℝ≥0) ^ n + 1 / (2 : ℝ≥0) ^ (n + 1) := by
    have hRI : Game.advantage (I false) (R true) = Game.advantage (R true) (I true) := by
      rw [hI01, Game.advantage_comm]
    game_trans [H false, R false, I false, R true, H true]
      using [hGH false, hHR false, le_rfl, hRI.le, hHR true, hGH true]
  have hpow : 1 / (2 : ℝ≥0) ^ (n + 1) + 1 / (2 : ℝ≥0) ^ (n + 1) = 1 / (2 : ℝ≥0) ^ n := by
    rw [pow_succ']
    ring
  change Game.advantage
    (ProbComp.eval (Encryption.gameOn validMessages (keyGenFromModulus gen) encrypt adversary
      false n))
    (ProbComp.eval (Encryption.gameOn validMessages (keyGenFromModulus gen) encrypt adversary
      true n)) ≤ _
  rw [Encryption.eval_gameOn_eq_publicKeyGameOn, Encryption.eval_gameOn_eq_publicKeyGameOn]
  calc Game.advantage (G false) (G true)
      ≤ 1 / (2 : ℝ≥0) ^ (n + 1) + 3 / (2 : ℝ≥0) ^ n + Game.advantage (R false) (I false) +
          Game.advantage (R true) (I true) + 3 / (2 : ℝ≥0) ^ n + 1 / (2 : ℝ≥0) ^ (n + 1) := hbound
    _ = Game.advantage (R false) (I false) + Game.advantage (R true) (I true) +
        (1 / (2 : ℝ≥0) ^ (n + 1) + 1 / (2 : ℝ≥0) ^ (n + 1)) +
        3 / (2 : ℝ≥0) ^ n + 3 / (2 : ℝ≥0) ^ n := by ring
    _ = Game.advantage (R false) (I false) + Game.advantage (R true) (I true) +
        7 / (2 : ℝ≥0) ^ n := by
        rw [hpow]
        ring

/-- Step toward IND-CPA security of Okamoto–Uchiyama encryption from the novel `p`-subgroup
indistinguishability assumption: if `PSubgroupHard` holds and `gen n` samples primes `p` of
bit-length at least `n`, then `(keyGenFromModulus gen, encrypt)` is IND-CPA secure on
`validMessages`. -/
theorem PSubgroupHard.indcpaOn {gen : ℕ → ProbComp ModulusDesc}
    (h : PSubgroupHard fun n => ProbComp.eval (gen n))
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size) :
    Encryption.INDCPAOn validMessages encNat (keyGenFromModulus gen) encrypt := by
  intro adversary hadv
  have hneg0 := h (ouDistinguisher adversary false) (isPPTOn_ouDistinguisher hadv false)
  have hneg1 := h (ouDistinguisher adversary true) (isPPTOn_ouDistinguisher hadv true)
  negligible using fun n => advantage_ouGameOn_le_pSubgroup (hsize n) adversary

end Cslib.Crypto.OkamotoUchiyama
