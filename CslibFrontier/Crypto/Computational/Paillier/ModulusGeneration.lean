/-
Copyright (c) 2026 Cslib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cslib contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.CompositeResiduosity
public import CslibFrontier.Crypto.Computational.ModulusGeneration
public import CslibFrontier.Crypto.Computational.Paillier.Security
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Crypto.Computational.Paillier.Statistical
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Foundations.NumberTheory.PrimeDensity
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Filter
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.NormNum.Prime

/-!
# Native balanced-modulus generation and IND-CPA Paillier instantiation

Constructs a native uniform strict-PPT balanced-modulus generator `genBalancedModulus` and Paillier
key generator `nativeKeyGen` on top of `Cslib.Crypto.genModulus`, proves statistical closeness to
the conditioned balanced-modulus setup `balancedModulusSetup : ℕ → PMF BalancedModulus.Desc`, and
instantiates Paillier IND-CPA security ([KatzLindell2020], Theorem 15.13) without an abstract
modulus-generator parameter.

## Main definitions

* `Cslib.Crypto.Paillier.isBalancedModulusPair`: decidable runtime check
  `2 < p ∧ 2 < q ∧ p ≠ q ∧ p.size = q.size`.
* `Cslib.Crypto.Paillier.balancedFallback`: canonical valid fallback factor pair `(5, 7)`.
* `Cslib.Crypto.Paillier.genBalancedModulus`: strict-PPT balanced-modulus pair generator wrapping
  `Cslib.Crypto.genModulus` with fallback `balancedFallback`.
* `Cslib.Crypto.Paillier.nativeKeyGen`: strict-PPT Paillier key generator returning
  `(encNat (p * q), encProd encNat encNat (p * q, (p - 1) * (q - 1)))`.
* `Cslib.Crypto.Paillier.GoodBalancedPair`: factor pairs yielding a `BalancedModulus.Desc` whose
  primes each have at least `n` bits.
* `Cslib.Crypto.Paillier.balancedModulusSetup`: `PMF BalancedModulus.Desc` obtained by conditioning
  `genBalancedModulus` on `GoodBalancedPair n`.
* `Cslib.Crypto.Paillier.nativeModulusErr`: failure-tail bound `(6 * n ^ 2 + 6 * n + 2) / 2 ^ n`.

## Main results

* `Cslib.Crypto.Paillier.isPPTOn_genBalancedModulus`,
  `Cslib.Crypto.Paillier.isPPTOn_nativeKeyGen`: uniform strict-PPT certificates for the modulus
  and key generators.
* `Cslib.Crypto.Paillier.eval_genBalancedModulus_lt_three`: for `n < 3`, the generator
  deterministically returns `balancedFallback`.
* `Cslib.Crypto.Paillier.toOuterMeasure_genBalancedModulus_not_good_le`: the generator fails to
  produce an `n`-bit balanced modulus with probability at most `(6 n² + 6 n + 2) / 2 ^ n`.
* `Cslib.Crypto.Paillier.closeTo_genBalancedModulus_balancedModulusSetup`,
  `Cslib.Crypto.Paillier.closeTo_nativeKeyGen_idealKeyGen`: statistical closeness (`CloseTo`)
  between the native generators and `balancedModulusSetup`.
* `Cslib.Crypto.Paillier.closeTo_decrypt_encrypt_nativeKeyGen`,
  `Cslib.Crypto.Paillier.closeTo_decrypt_addCiphertexts_nativeKeyGen`,
  `Cslib.Crypto.Paillier.closeTo_addCiphertexts_nativeKeyGen`: statistical correctness and additive
  homomorphism under `nativeKeyGen`.
* `Cslib.Crypto.Paillier.advantage_nativeGame_le_dcr`,
  `Cslib.Crypto.Paillier.DCR.indcpaOn_nativePaillier`: quantitative and asymptotic IND-CPA security
  of `(nativeKeyGen, encrypt)` under `DCR balancedModulusSetup` ([KatzLindell2020], Theorem 15.13).
* `Cslib.Crypto.Paillier.DCR.modulusFactoringHard_native`: factoring hardness of the native
  modulus distribution under `DCR balancedModulusSetup`.

## References

* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*, 3rd ed.][KatzLindell2020],
  Section 9.2.3 (`GenModulus`), Construction 15.11, and Theorem 15.13.
-/

public section

namespace Cslib.Crypto.Paillier

open Probability Turing.MultiTapeTM BalancedModulus Encryption
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Native balanced-modulus and key generators -/

/-- Decidable check that `(p, q)` are distinct numbers above `2` of equal bit length. -/
@[expose] def isBalancedModulusPair (p q : ℕ) : Bool :=
  decide (2 < p ∧ 2 < q ∧ p ≠ q ∧ p.size = q.size)

/-- Canonical valid fallback factor pair `(5, 7)` (modulus `35`, totient `24`). -/
@[expose] def balancedFallback : ℕ × ℕ := (5, 7)

/-- The canonical fallback `(5, 7)` satisfies `BalancedModulus.Valid`. -/
theorem valid_balancedFallback : Valid balancedFallback := by
  dsimp only [balancedFallback]
  exact ⟨by norm_num, by norm_num, by decide, by norm_num, by norm_num, by decide⟩

/-- Encode the Paillier key pair `(N, ⟨N, φ(N)⟩)` from prime factors `(p, q)`. -/
@[expose] def keyPairOfFactors (pq : ℕ × ℕ) : List Bool × List Bool :=
  let (p, q) := pq
  let N := p * q
  let t := (p - 1) * (q - 1)
  (encNat N, encProd encNat encNat (N, t))

/-- Map an optional output of `genModulus` to a candidate balanced factor pair `(p, q)`. -/
@[expose] def pairOfGenModulusOut : Option (ℕ × ℕ × ℕ) → ℕ × ℕ
  | some (_, p, q) => if isBalancedModulusPair p q then (p, q) else balancedFallback
  | none => balancedFallback

/-- **Native balanced-modulus generator**: runs `genModulus n` and keeps `(p, q)` when it passes
`isBalancedModulusPair`, falling back to `balancedFallback` otherwise. -/
@[expose] noncomputable def genBalancedModulus (n : ℕ) : ProbComp (ℕ × ℕ) := do
  let out ← genModulus n
  return pairOfGenModulusOut out

/-- **Native Paillier key generator**: samples `(p, q) ← genBalancedModulus n` and outputs
`pk = encNat (p * q)` and `sk = encProd encNat encNat (p * q, (p - 1) * (q - 1))`. -/
@[expose] noncomputable def nativeKeyGen (n : ℕ) : ProbComp (List Bool × List Bool) := do
  let pq ← genBalancedModulus n
  return keyPairOfFactors pq

/-- Failure-tail bound `(6 * n ^ 2 + 6 * n + 2) / 2 ^ n` for native balanced-modulus generation. -/
noncomputable abbrev nativeModulusErr (n : ℕ) : ℝ≥0 :=
  ((6 * n ^ 2 + 6 * n + 2 : ℕ) : ℝ≥0) / 2 ^ n

private theorem coe_nativeModulusErr (n : ℕ) :
    (nativeModulusErr n : ℝ≥0∞) =
      (6 * (n : ℝ≥0∞) ^ 2 + 6 * (n : ℝ≥0∞) + 2) * (2 ^ n : ℝ≥0∞)⁻¹ := by
  simp only [nativeModulusErr, div_eq_mul_inv]
  push_cast
  ring

/-! ### Efficiency certificates -/

/-- `isBalancedModulusPair` is computable in polynomial time on `encProd encNat encNat`. -/
theorem computableInPolyTime_isBalancedModulusPair :
    ComputableInPolyTime (fun pq : ℕ × ℕ => isBalancedModulusPair pq.fst pq.snd)
      (encProd encNat encNat) encBool := by
  have hfst := ComputableInPolyTime.fst encNat encNat
  have hsnd := ComputableInPolyTime.snd encNat encNat
  have h2p := ComputableInPolyTime.binary_lt' (.const 2) hfst
  have h2q := ComputableInPolyTime.binary_lt' (.const 2) hsnd
  have hne := ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.decide_eq' hfst hsnd)
  have hsize := ComputableInPolyTime.unary_decide_eq
    ((ComputableInPolyTime.encoding_length encNat).comp hfst)
    ((ComputableInPolyTime.encoding_length encNat).comp hsnd)
  have hcomb := ComputableInPolyTime.bool_and' h2p
    (ComputableInPolyTime.bool_and' h2q (ComputableInPolyTime.bool_and' hne hsize))
  refine hcomb.of_enc_eq fun pq => ?_
  simp only [isBalancedModulusPair, Bool.decide_and, decide_not, encNat_apply,
    Nat.size_eq_bits_len, Function.comp_apply]

/-- Postprocessing `genModulus` into a candidate pair is computable in polynomial time. -/
private theorem computableInPolyTime_pairOfGenModulusOut :
    ComputableInPolyTime pairOfGenModulusOut
      (encSilentOption (encProd encNat (encProd encNat encNat))) (encProd encNat encNat) := by
  let EOut := encSilentOption (encProd encNat (encProd encNat encNat))
  have hpair :
      ComputableInPolyTime (fun t : Option (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) => t.snd.snd)
        (encProd EOut (encProd encNat (encProd encNat encNat))) (encProd encNat encNat) :=
    (ComputableInPolyTime.snd encNat (encProd encNat encNat)).comp
      (ComputableInPolyTime.snd EOut (encProd encNat (encProd encNat encNat)))
  have hcond : ComputableInPolyTime
      (fun t : Option (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) =>
        if isBalancedModulusPair t.snd.snd.fst t.snd.snd.snd then t.snd.snd else balancedFallback)
      (encProd EOut (encProd encNat (encProd encNat encNat))) (encProd encNat encNat) :=
    ComputableInPolyTime.ite (computableInPolyTime_isBalancedModulusPair.comp hpair)
      hpair (.const balancedFallback)
  have helim := ComputableInPolyTime.optionElimWithInput
    (body := fun _ (x : ℕ × ℕ × ℕ) =>
      if isBalancedModulusPair x.snd.fst x.snd.snd then x.snd else balancedFallback)
    (ComputableInPolyTime.id' (encIn := EOut)) (.const balancedFallback) hcond
  refine helim.of_enc_eq fun out => ?_
  cases out with
  | none => rfl
  | some t => rfl

/-- `genBalancedModulus` is uniform strict PPT in `n`. -/
theorem isPPTOn_genBalancedModulus :
    IsPPTOn encUnary (encProd encNat encNat) genBalancedModulus := by
  refine (isPPTOn_genModulus.map computableInPolyTime_pairOfGenModulusOut).congr fun n => ?_
  simp only [genBalancedModulus, ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure]
  rfl

/-- `keyPairOfFactors` is computable in polynomial time. -/
theorem computableInPolyTime_keyPairOfFactors :
    ComputableInPolyTime keyPairOfFactors (encProd encNat encNat) (encProd encBits encBits) := by
  have hp := ComputableInPolyTime.fst encNat encNat
  have hq := ComputableInPolyTime.snd encNat encNat
  have hN := ComputableInPolyTime.binary_mul' hp hq
  have ht := ComputableInPolyTime.binary_mul'
    (ComputableInPolyTime.binary_sub' hp (.const 1))
    (ComputableInPolyTime.binary_sub' hq (.const 1))
  exact (hN.encoding_comp.prod (hN.prod ht).encoding_comp).of_enc_eq fun ⟨_, _⟩ => rfl

/-- `nativeKeyGen` is uniform strict PPT in `n`. -/
theorem isPPTOn_nativeKeyGen :
    IsPPTOn encUnary (encProd encBits encBits) nativeKeyGen := by
  refine (isPPTOn_genBalancedModulus.map computableInPolyTime_keyPairOfFactors).congr fun n => ?_
  simp only [nativeKeyGen, ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure]
  rfl

/-! ### Good balanced-modulus event and tail bound -/

/-- A balanced-modulus factor pair whose primes each have at least `n` bits. -/
@[expose] def GoodBalancedPair (n : ℕ) (pq : ℕ × ℕ) : Prop :=
  Valid pq ∧ n ≤ pq.fst.size ∧ n ≤ pq.snd.size

private theorem three_mul_lt_two_pow_sub_one {n : ℕ} (hn : 6 ≤ n) : 3 * n < 2 ^ (n - 1) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hpow : 32 ≤ 2 ^ (k - 1) :=
      (show 32 = 2 ^ 5 by norm_num) ▸ Nat.pow_le_pow_right (by decide) (by omega)
    have hk1 : k + 1 - 1 = (k - 1) + 1 := by omega
    rw [hk1, pow_succ', two_mul]
    omega

/-- Every `n ≥ 3` has at least two distinct `n`-bit primes in `[2 ^ (n - 1), 2 ^ n)`. -/
theorem exists_two_primes_Ico {n : ℕ} (hn : 3 ≤ n) :
    ∃ p q, p ∈ Finset.Ico (2 ^ (n - 1)) (2 ^ n) ∧
      q ∈ Finset.Ico (2 ^ (n - 1)) (2 ^ n) ∧ p.Prime ∧ q.Prime ∧ p ≠ q := by
  by_cases hn3 : n = 3
  · subst hn3
    exact ⟨5, 7, by decide, by decide, by norm_num, by norm_num, by decide⟩
  · by_cases hn4 : n = 4
    · subst hn4
      exact ⟨11, 13, by decide, by decide, by norm_num, by norm_num, by decide⟩
    · by_cases hn5 : n = 5
      · subst hn5
        exact ⟨17, 19, by decide, by decide, by norm_num, by norm_num, by decide⟩
      · have hlt := three_mul_lt_two_pow_sub_one (by omega : 6 ≤ n)
        have hdens := Nat.two_pow_sub_one_le_three_mul_card_primes (by omega : 1 < n)
        have hcard : 1 < ((Finset.Ico (2 ^ (n - 1)) (2 ^ n)).filter Nat.Prime).card := by
          by_contra hle
          have hle1 : ((Finset.Ico (2 ^ (n - 1)) (2 ^ n)).filter Nat.Prime).card ≤ 1 := by omega
          have hmul :
              3 * n * ((Finset.Ico (2 ^ (n - 1)) (2 ^ n)).filter Nat.Prime).card ≤ 3 * n :=
            (Nat.mul_le_mul_left (3 * n) hle1).trans_eq (mul_one _)
          omega
        obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp hcard
        rw [Finset.mem_filter] at hp hq
        exact ⟨p, q, hp.left, hq.left, hp.right, hq.right, hpq⟩

private theorem mem_support_genModulus_iff {n N p q : ℕ} :
    some (N, p, q) ∈ (ProbComp.eval (genModulus n)).support ↔
      some p ∈ (ProbComp.eval (randomPrime n)).support ∧
        some q ∈ (ProbComp.eval (randomPrime n)).support ∧ N = p * q := by
  simp only [genModulus, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.support_pure, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_ | p', hp', _ | q', hq', heq⟩
    · simp at heq
    · simp at heq
    · simp at heq
    · simp only [Option.bind_some, Option.map_some, Option.some.injEq, Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl, rfl⟩
      exact ⟨hp', hq', rfl⟩
  · rintro ⟨hp, hq, rfl⟩
    exact ⟨some p, hp, some q, hq, rfl⟩

private theorem mem_support_genModulus_bounds {n N p q : ℕ}
    (h : some (N, p, q) ∈ (ProbComp.eval (genModulus n)).support) :
    2 ^ (n - 1) ≤ p ∧ p < 2 ^ n ∧ 2 ^ (n - 1) ≤ q ∧ q < 2 ^ n ∧ N = p * q := by
  obtain ⟨hp, hq, hN⟩ := mem_support_genModulus_iff.mp h
  obtain ⟨hp_lo, hp_hi⟩ := mem_support_randomPrime hp
  obtain ⟨hq_lo, hq_hi⟩ := mem_support_randomPrime hq
  exact ⟨hp_lo, hp_hi, hq_lo, hq_hi, hN⟩

private theorem pairOfGenModulusOut_eq_fallback_of_lt_three {n : ℕ} (hn : n < 3)
    {out : Option (ℕ × ℕ × ℕ)} (hout : out ∈ (ProbComp.eval (genModulus n)).support) :
    pairOfGenModulusOut out = balancedFallback := by
  cases out with
  | none => rfl
  | some t =>
    rcases t with ⟨N, p, q⟩
    obtain ⟨hp_lo, hp_hi, hq_lo, hq_hi, _⟩ := mem_support_genModulus_bounds hout
    have hbal : isBalancedModulusPair p q = false := by
      simp only [isBalancedModulusPair, decide_eq_false_iff_not, not_and]
      intro hp2 hq2 hne
      rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl <;>
        simp only [Nat.zero_sub, Nat.add_one_sub_one, pow_zero, pow_one]
          at hp_lo hp_hi hq_lo hq_hi <;>
        omega
    simp only [pairOfGenModulusOut, hbal, Bool.false_eq_true, ↓reduceIte]

/-- For `n < 3`, no distinct odd `n`-bit prime pair exists, so `genBalancedModulus n` reduces
to `PMF.pure balancedFallback`. -/
theorem eval_genBalancedModulus_lt_three {n : ℕ} (hn : n < 3) :
    ProbComp.eval (genBalancedModulus n) = PMF.pure balancedFallback := by
  ext pq
  simp only [genBalancedModulus, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_apply]
  have hcongr : ∀ out,
      (ProbComp.eval (genModulus n)) out * (PMF.pure (pairOfGenModulusOut out)) pq =
        (ProbComp.eval (genModulus n)) out * (PMF.pure balancedFallback) pq := fun out => by
    by_cases hout : out ∈ (ProbComp.eval (genModulus n)).support
    · rw [pairOfGenModulusOut_eq_fallback_of_lt_three hn hout]
    · rw [(PMF.apply_eq_zero_iff (ProbComp.eval (genModulus n)) out).mpr hout, zero_mul,
        zero_mul]
  rw [tsum_congr hcongr, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

private theorem eval_randomPrime_prime_le {n p : ℕ} (hn : 1 < n)
    (hp_lo : 2 ^ (n - 1) ≤ p) (hp_hi : p < 2 ^ n) (hp_prime : p.Prime) :
    ProbComp.eval (randomPrime n) (some p) ≤ (6 * n : ℝ≥0∞) * (2 ^ n : ℝ≥0∞)⁻¹ := by
  let primesIco : Finset ℕ := (Finset.Ico (2 ^ (n - 1)) (2 ^ n)).filter Nat.Prime
  let c : ℝ≥0∞ := ProbComp.eval (randomPrime n) (some p)
  have hsum_eq : ∑ q ∈ primesIco, ProbComp.eval (randomPrime n) (some q) =
      (primesIco.card : ℝ≥0∞) * c := by
    have hcongr : ∀ q ∈ primesIco, ProbComp.eval (randomPrime n) (some q) = c := fun q hq => by
      simp only [primesIco, Finset.mem_filter, Finset.mem_Ico] at hq
      exact eval_randomPrime_some_eq hq.right hp_prime hq.left.left hq.left.right hp_lo hp_hi
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
  have hsum_le_one : (primesIco.card : ℝ≥0∞) * c ≤ 1 := by
    rw [← hsum_eq]
    calc ∑ q ∈ primesIco, ProbComp.eval (randomPrime n) (some q)
        = ∑ x ∈ primesIco.image some, ProbComp.eval (randomPrime n) x := by
          rw [Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
      _ ≤ ∑' x, ProbComp.eval (randomPrime n) x :=
          sum_le_tsum (primesIco.image some)
      _ = 1 := PMF.tsum_coe _
  have hdens : (2 ^ (n - 1) : ℝ≥0∞) ≤ (3 * n : ℝ≥0∞) * (primesIco.card : ℝ≥0∞) := by
    exact_mod_cast Nat.two_pow_sub_one_le_three_mul_card_primes hn
  have hmul_c : (2 ^ (n - 1) : ℝ≥0∞) * c ≤ 3 * n := calc
    (2 ^ (n - 1) : ℝ≥0∞) * c ≤ (3 * n : ℝ≥0∞) * (primesIco.card : ℝ≥0∞) * c := by gcongr
    _ = (3 * n : ℝ≥0∞) * ((primesIco.card : ℝ≥0∞) * c) := by ring
    _ ≤ (3 * n : ℝ≥0∞) * 1 := by gcongr
    _ = 3 * n := mul_one _
  have hc_div : c ≤ (3 * n : ℝ≥0∞) * (2 ^ (n - 1) : ℝ≥0∞)⁻¹ := by
    rw [← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl (pow_ne_zero _ two_ne_zero))
      (Or.inl (ENNReal.pow_ne_top (by norm_num))), mul_comm]
    exact hmul_c
  have hpow : (2 ^ n : ℝ≥0∞) = 2 * (2 ^ (n - 1) : ℝ≥0∞) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
  refine hc_div.trans_eq ?_
  rw [hpow, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  have h2_inv : (2 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ = 1 :=
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  calc (3 * n : ℝ≥0∞) * (2 ^ (n - 1) : ℝ≥0∞)⁻¹
      = 3 * n * ((2 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹) * (2 ^ (n - 1) : ℝ≥0∞)⁻¹ := by rw [h2_inv, mul_one]
    _ = 6 * n * ((2 : ℝ≥0∞)⁻¹ * (2 ^ (n - 1) : ℝ≥0∞)⁻¹) := by ring

private theorem toOuterMeasure_genModulus_diag_le {n : ℕ} (hn : 1 < n) :
    (ProbComp.eval (genModulus n)).toOuterMeasure
      {out | ∃ p, out = some (p * p, p, p) ∧ p.Prime ∧ 2 ^ (n - 1) ≤ p ∧ p < 2 ^ n} ≤
      (6 * n : ℝ≥0∞) * (2 ^ n : ℝ≥0∞)⁻¹ := by
  let diag : Set (Option (ℕ × ℕ × ℕ)) :=
    {out | ∃ p, out = some (p * p, p, p) ∧ p.Prime ∧ 2 ^ (n - 1) ≤ p ∧ p < 2 ^ n}
  have hgen : ProbComp.eval (genModulus n) =
      (ProbComp.eval (randomPrime n)).bind fun a =>
        (ProbComp.eval (randomPrime n)).bind fun b =>
          PMF.pure (a.bind fun p => b.map fun q => (p * q, p, q)) := by
    simp only [genModulus, ProbComp.eval_bind, ProbComp.eval_pure]
  rw [hgen]
  refine Probability.PMF.toOuterMeasure_bind_le _ _ diag fun a => ?_
  cases a with
  | none =>
    simp only [Option.bind_none, PMF.bind_const, PMF.toOuterMeasure_pure_apply, diag,
      Set.mem_ofPred_eq, reduceCtorEq, false_and, exists_false, ↓reduceIte, zero_le]
  | some p =>
    by_cases hp : p.Prime ∧ 2 ^ (n - 1) ≤ p ∧ p < 2 ^ n
    · obtain ⟨hp_prime, hp_lo, hp_hi⟩ := hp
      have hle : ((ProbComp.eval (randomPrime n)).bind fun b =>
          PMF.pure ((some p).bind fun p' => b.map fun q => (p' * q, p', q))).toOuterMeasure diag ≤
          ProbComp.eval (randomPrime n) (some p) := by
        change ((ProbComp.eval (randomPrime n)).map fun b =>
          (some p).bind fun p' => b.map fun q => (p' * q, p', q)).toOuterMeasure diag ≤ _
        rw [PMF.toOuterMeasure_map_apply]
        refine (MeasureTheory.measure_mono fun b hb => ?_).trans_eq
          (PMF.toOuterMeasure_apply_singleton _ _)
        cases b with
        | none => simp [diag] at hb
        | some q =>
          simp only [diag, Set.mem_preimage, Set.mem_ofPred_eq, Option.bind_some, Option.map_some,
            Option.some.injEq, Prod.mk.injEq] at hb
          rcases hb with ⟨r, ⟨_, rfl, rfl⟩, _⟩
          exact Set.mem_singleton _
      exact hle.trans (eval_randomPrime_prime_le hn hp_lo hp_hi hp_prime)
    · have h0 : ((ProbComp.eval (randomPrime n)).bind fun b =>
          PMF.pure ((some p).bind fun p' => b.map fun q => (p' * q, p', q))).toOuterMeasure diag =
          0 := by
        rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
        rintro out hout ⟨r, rfl, hr_p, hr_lo, hr_hi⟩
        rw [PMF.mem_support_bind_iff] at hout
        obtain ⟨_ | q, _, hq⟩ := hout
        · simp at hq
        · simp only [PMF.support_pure, Set.mem_singleton_iff, Option.bind_some, Option.map_some,
            Option.some.injEq, Prod.mk.injEq] at hq
          rcases hq with ⟨_, rfl, rfl⟩
          exact hp ⟨hr_p, hr_lo, hr_hi⟩
      rw [h0]
      exact zero_le

private theorem goodBalancedPair_of_primes {n p q : ℕ} (hn : 3 ≤ n)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hp_lo : 2 ^ (n - 1) ≤ p) (hp_hi : p < 2 ^ n)
    (hq_lo : 2 ^ (n - 1) ≤ q) (hq_hi : q < 2 ^ n) :
    GoodBalancedPair n (p, q) ∧ isBalancedModulusPair p q = true := by
  have h4 : 4 ≤ 2 ^ (n - 1) :=
    (show 4 = 2 ^ 2 by norm_num) ▸ Nat.pow_le_pow_right (by decide) (by omega)
  have hp2 : 2 < p := by omega
  have hq2 : 2 < q := by omega
  have hp_lt_sz : n - 1 < p.size := Nat.lt_size.mpr hp_lo
  have hq_lt_sz : n - 1 < q.size := Nat.lt_size.mpr hq_lo
  have hp_size : p.size = n := le_antisymm (Nat.size_le.mpr hp_hi) (by omega)
  have hq_size : q.size = n := le_antisymm (Nat.size_le.mpr hq_hi) (by omega)
  have hbal : isBalancedModulusPair p q = true := by
    simp only [isBalancedModulusPair, decide_eq_true_eq]
    exact ⟨hp2, hq2, hpq, hp_size.trans hq_size.symm⟩
  exact ⟨⟨⟨hp, hq, hpq, hp2, hq2, hp_size.trans hq_size.symm⟩,
    show n ≤ p.size by omega, show n ≤ q.size by omega⟩, hbal⟩

/-- **Failure tail of `genBalancedModulus`**: for every `n`, the probability that
`genBalancedModulus n` fails to output a valid balanced prime pair whose factors each have at least
`n` bits is at most `(6 * n ^ 2 + 6 * n + 2) / 2 ^ n`. -/
theorem toOuterMeasure_genBalancedModulus_not_good_le (n : ℕ) :
    (ProbComp.eval (genBalancedModulus n)).toOuterMeasure {pq | ¬ GoodBalancedPair n pq} ≤
      (nativeModulusErr n : ℝ≥0∞) := by
  by_cases hn : n < 3
  · rw [eval_genBalancedModulus_lt_three hn]
    have hgood : GoodBalancedPair n balancedFallback := by
      refine ⟨valid_balancedFallback, ?_, ?_⟩
      · have : balancedFallback.fst.size = 3 := by decide
        omega
      · have : balancedFallback.snd.size = 3 := by decide
        omega
    simp only [PMF.toOuterMeasure_pure_apply, Set.mem_ofPred_eq, hgood, not_true_eq_false,
      ↓reduceIte, zero_le]
  · have hn3 : 3 ≤ n := by omega
    have hn1 : 1 < n := by omega
    let badGen : Set (Option (ℕ × ℕ × ℕ)) :=
      {out | ¬ ∃ p q, out = some (p * q, p, q) ∧ p.Prime ∧ q.Prime ∧
        2 ^ (n - 1) ≤ p ∧ p < 2 ^ n ∧ 2 ^ (n - 1) ≤ q ∧ q < 2 ^ n}
    let diagGen : Set (Option (ℕ × ℕ × ℕ)) :=
      {out | ∃ p, out = some (p * p, p, p) ∧ p.Prime ∧ 2 ^ (n - 1) ≤ p ∧ p < 2 ^ n}
    have hmap : ProbComp.eval (genBalancedModulus n) =
        (ProbComp.eval (genModulus n)).map pairOfGenModulusOut := by
      simp only [genBalancedModulus, ProbComp.eval_bind, ProbComp.eval_pure, ← PMF.bind_pure_comp,
        Function.comp_def]
    have hsub : (ProbComp.eval (genBalancedModulus n)).toOuterMeasure
        {pq | ¬ GoodBalancedPair n pq} ≤
        (ProbComp.eval (genModulus n)).toOuterMeasure badGen +
          (ProbComp.eval (genModulus n)).toOuterMeasure diagGen := by
      rw [hmap, PMF.toOuterMeasure_map_apply]
      refine (MeasureTheory.measure_mono fun out hout => ?_).trans
        (MeasureTheory.measure_union_le _ _)
      by_cases hbad : out ∈ badGen
      · exact Or.inl hbad
      · right
        simp only [badGen, Set.mem_ofPred_eq, not_not] at hbad
        rcases hbad with ⟨p, q, rfl, hp, hq, hp_lo, hp_hi, hq_lo, hq_hi⟩
        by_cases hpq : p = q
        · subst hpq
          exact ⟨p, rfl, hp, hp_lo, hp_hi⟩
        · obtain ⟨hgood, hbal⟩ :=
            goodBalancedPair_of_primes hn3 hp hq hpq hp_lo hp_hi hq_lo hq_hi
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, pairOfGenModulusOut, hbal, ↓reduceIte]
            at hout
          exact False.elim (hout hgood)
    calc (ProbComp.eval (genBalancedModulus n)).toOuterMeasure {pq | ¬ GoodBalancedPair n pq}
        ≤ (ProbComp.eval (genModulus n)).toOuterMeasure badGen +
            (ProbComp.eval (genModulus n)).toOuterMeasure diagGen := hsub
      _ ≤ (6 * (n : ℝ≥0∞) ^ 2 + 2) * (2 ^ n : ℝ≥0∞)⁻¹ +
            (6 * (n : ℝ≥0∞)) * (2 ^ n : ℝ≥0∞)⁻¹ :=
          add_le_add (toOuterMeasure_genModulus_invalid_le_inv_two_pow hn1)
            (toOuterMeasure_genModulus_diag_le hn1)
      _ = (nativeModulusErr n : ℝ≥0∞) := by rw [coe_nativeModulusErr]; ring

/-- For every `n`, `genBalancedModulus n` assigns positive probability to `GoodBalancedPair n`. -/
theorem exists_goodBalancedPair_mem_support (n : ℕ) :
    ∃ pq ∈ {pq | GoodBalancedPair n pq},
      pq ∈ (ProbComp.eval (genBalancedModulus n)).support := by
  by_cases hn : n < 3
  · refine ⟨balancedFallback, ?_, ?_⟩
    · refine ⟨valid_balancedFallback, ?_, ?_⟩
      · have : balancedFallback.fst.size = 3 := by decide
        omega
      · have : balancedFallback.snd.size = 3 := by decide
        omega
    · rw [eval_genBalancedModulus_lt_three hn, PMF.support_pure]
      exact Set.mem_singleton _
  · have hn3 : 3 ≤ n := by omega
    obtain ⟨p, q, hp, hq, hp_prime, hq_prime, hpq⟩ := exists_two_primes_Ico hn3
    rw [Finset.mem_Ico] at hp hq
    have hprime_sup : ∀ r, 2 ^ (n - 1) ≤ r → r < 2 ^ n → r.Prime →
        some r ∈ (ProbComp.eval (randomPrime n)).support := fun r hr_lo hr_hi hr_p => by
      rw [PMF.mem_support_iff, eval_randomPrime_some hr_lo hr_hi hr_p]
      refine mul_ne_zero (ENNReal.inv_ne_zero.mpr (ENNReal.pow_ne_top (by norm_num))) ?_
      have hpos : 0 < 3 * n ^ 2 := by nlinarith
      have h0 : (0 : ℕ) ∈ Finset.range (3 * n ^ 2) := Finset.mem_range.mpr hpos
      have hle1 : (1 : ℝ≥0∞) ≤ ∑ i ∈ Finset.range (3 * n ^ 2),
          ((ProbComp.eval (primeAttempt n)).toOuterMeasure {a | ¬ a.snd = true}) ^ i := by
        simpa using Finset.single_le_sum (f := fun i =>
          ((ProbComp.eval (primeAttempt n)).toOuterMeasure {a | ¬ a.snd = true}) ^ i)
          (fun _ _ => zero_le) h0
      exact (lt_of_lt_of_le zero_lt_one hle1).ne'
    have hgen_sup : some (p * q, p, q) ∈ (ProbComp.eval (genModulus n)).support :=
      mem_support_genModulus_iff.mpr
        ⟨hprime_sup p hp.left hp.right hp_prime, hprime_sup q hq.left hq.right hq_prime, rfl⟩
    obtain ⟨hgood, hbal⟩ :=
      goodBalancedPair_of_primes hn3 hp_prime hq_prime hpq hp.left hp.right hq.left hq.right
    refine ⟨(p, q), hgood, ?_⟩
    simp only [genBalancedModulus, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.support_pure, Set.mem_singleton_iff]
    refine ⟨some (p * q, p, q), hgen_sup, ?_⟩
    simp only [pairOfGenModulusOut, hbal, ↓reduceIte]

/-! ### Conditioned `BalancedModulus.Desc` setup and `CloseTo` transfer -/

open Classical in
/-- Convert a factor pair to a `BalancedModulus.Desc`, falling back to `balancedFallback` when
invalid. -/
@[expose] noncomputable def toBalancedDesc (pq : ℕ × ℕ) : Desc :=
  if h : Valid pq then ⟨pq, h⟩ else ⟨balancedFallback, valid_balancedFallback⟩

/-- **Conditioned balanced-modulus setup**: conditions `genBalancedModulus n` on producing a
valid balanced modulus pair whose primes each have at least `n` bits. -/
@[expose] noncomputable def balancedModulusSetup (n : ℕ) : PMF Desc :=
  ((ProbComp.eval (genBalancedModulus n)).filter {pq | GoodBalancedPair n pq}
    (exists_goodBalancedPair_mem_support n)).map toBalancedDesc

/-- Every modulus description in the support of `balancedModulusSetup n` has factors of at least
`n` bits. -/
theorem mem_support_balancedModulusSetup_size (n : ℕ) :
    ∀ d ∈ (balancedModulusSetup n).support, n ≤ d.p.size ∧ n ≤ d.q.size := by
  intro d hd
  rw [balancedModulusSetup, PMF.support_map] at hd
  obtain ⟨pq, hpq, rfl⟩ := hd
  rw [PMF.mem_support_filter_iff] at hpq
  obtain ⟨⟨hvalid, hp_sz, hq_sz⟩, _⟩ := hpq
  have hdesc : toBalancedDesc pq = ⟨pq, hvalid⟩ := dite_eq_left hvalid
  simpa only [hdesc, Desc.p, Desc.q] using And.intro hp_sz hq_sz

private theorem map_val_balancedModulusSetup (n : ℕ) :
    (balancedModulusSetup n).map Subtype.val =
      (ProbComp.eval (genBalancedModulus n)).filter {pq | GoodBalancedPair n pq}
        (exists_goodBalancedPair_mem_support n) := by
  ext pq
  rw [balancedModulusSetup, PMF.map_comp, PMF.map_apply]
  refine Eq.trans ?_ (tsum_ite_eq' pq _)
  refine tsum_congr fun x => ?_
  dsimp only [Function.comp_apply]
  by_cases hx : x ∈ ((ProbComp.eval (genBalancedModulus n)).filter {pq | GoodBalancedPair n pq}
      (exists_goodBalancedPair_mem_support n)).support
  · rw [PMF.mem_support_filter_iff] at hx
    have hv : Valid x := hx.left.left
    have hdesc : toBalancedDesc x = ⟨x, hv⟩ := dite_eq_left hv
    simp only [hdesc]
  · simp only [(PMF.apply_eq_zero_iff _ _).mpr hx, ite_self]

private theorem closeTo_self_filter_of_le {α : Type} (μ : PMF α) (s : Set α)
    (hs : ∃ a ∈ s, a ∈ μ.support) {ε : ℝ≥0∞} (hle : μ.toOuterMeasure sᶜ ≤ ε) :
    CloseTo μ (μ.filter s hs) ε := by
  refine (CloseTo.of_one_sub_mul_le (ε := μ.toOuterMeasure sᶜ) fun a => ?_).mono hle
  have hsum : μ.toOuterMeasure s + μ.toOuterMeasure sᶜ = 1 :=
    Probability.PMF.toOuterMeasure_add_compl_ennreal μ s
  have h1sub : 1 - μ.toOuterMeasure sᶜ = μ.toOuterMeasure s := by
    rw [← hsum, ENNReal.add_sub_cancel_right (Probability.PMF.toOuterMeasure_ne_top μ _)]
  have hs0 : μ.toOuterMeasure s ≠ 0 := by
    obtain ⟨a, ha, has⟩ := hs
    rw [ne_eq, PMF.toOuterMeasure_apply_eq_zero_iff, Set.not_disjoint_iff]
    exact ⟨a, has, ha⟩
  rw [h1sub, PMF.filter_apply, ← PMF.toOuterMeasure_apply]
  by_cases ha : a ∈ s
  · rw [Set.indicator_of_mem ha, ← mul_assoc, mul_comm (μ.toOuterMeasure s) (μ a), mul_assoc,
      ENNReal.mul_inv_cancel hs0 (Probability.PMF.toOuterMeasure_ne_top μ _), mul_one]
  · simp [ha]

/-- `genBalancedModulus n` is within `nativeModulusErr n` statistical distance (`CloseTo`) of the
conditioned law `balancedModulusSetup n`. -/
theorem closeTo_genBalancedModulus_balancedModulusSetup (n : ℕ) :
    CloseTo (ProbComp.eval (genBalancedModulus n))
      ((balancedModulusSetup n).map Subtype.val) (nativeModulusErr n : ℝ≥0∞) := by
  rw [map_val_balancedModulusSetup]
  exact closeTo_self_filter_of_le _ _ _ (toOuterMeasure_genBalancedModulus_not_good_le n)

private theorem eval_nativeKeyGen (n : ℕ) :
    ProbComp.eval (nativeKeyGen n) =
      (ProbComp.eval (genBalancedModulus n)).map keyPairOfFactors := by
  rw [nativeKeyGen, ProbComp.eval_bind]
  simp only [ProbComp.eval_pure]
  exact PMF.bind_pure_comp keyPairOfFactors _

/-- The public-key marginal of `nativeKeyGen n` is within `nativeModulusErr n` statistical
distance of `(balancedModulusSetup n).map (fun d => encNat d.modulus)`. -/
theorem closeTo_nativeKeyGen_idealKeyGen (n : ℕ) :
    CloseTo ((ProbComp.eval (nativeKeyGen n)).map Prod.fst)
      ((balancedModulusSetup n).map fun d => encNat d.modulus) (nativeModulusErr n : ℝ≥0∞) := by
  have h1 : (ProbComp.eval (nativeKeyGen n)).map Prod.fst =
      (ProbComp.eval (genBalancedModulus n)).map fun pq => encNat (pq.fst * pq.snd) := by
    rw [eval_nativeKeyGen, PMF.map_comp]
    rfl
  have h2 : (balancedModulusSetup n).map (fun d => encNat d.modulus) =
      ((balancedModulusSetup n).map Subtype.val).map fun pq => encNat (pq.fst * pq.snd) := by
    simp only [PMF.map_comp, Function.comp_def, Desc.modulus, Desc.p, Desc.q]
  rw [h1, h2]
  exact (closeTo_genBalancedModulus_balancedModulusSetup n).map _

/-- Outside probability `nativeModulusErr n`, `nativeKeyGen n` outputs a valid Paillier key pair
`(encNat d.modulus, encProd encNat encNat (d.modulus, d.totient))` with `n`-bit factors. -/
theorem toOuterMeasure_nativeKeyGen_not_desc_le (n : ℕ) :
    (ProbComp.eval (nativeKeyGen n)).toOuterMeasure
      {keys | ¬ ∃ d : Desc, n ≤ d.p.size ∧ n ≤ d.q.size ∧
        keys = (encNat d.modulus, encProd encNat encNat (d.modulus, d.totient))} ≤
      (nativeModulusErr n : ℝ≥0∞) := by
  rw [eval_nativeKeyGen, PMF.toOuterMeasure_map_apply]
  refine (MeasureTheory.measure_mono ?_).trans
    (toOuterMeasure_genBalancedModulus_not_good_le n)
  intro pq hpq hgood
  apply hpq
  let d : Desc := ⟨pq, hgood.left⟩
  exact ⟨d, hgood.right.left, hgood.right.right, by
    simp [keyPairOfFactors, d, Desc.modulus, Desc.totient, Desc.p, Desc.q]⟩

/-! ### Conditional and statistical correctness and homomorphism -/

private theorem closeTo_nativeKeyGen_bind_pure {β : Type} (n : ℕ)
    (K : List Bool × List Bool → PMF β) (target : β)
    (hK : ∀ d : Desc, n ≤ d.p.size → n ≤ d.q.size →
      K (encNat d.modulus, encProd encNat encNat (d.modulus, d.totient)) = PMF.pure target) :
    CloseTo ((ProbComp.eval (nativeKeyGen n)).bind K) (PMF.pure target)
      (nativeModulusErr n : ℝ≥0∞) := by
  let good : Set (List Bool × List Bool) :=
    {keys | ∃ d : Desc, n ≤ d.p.size ∧ n ≤ d.q.size ∧
      keys = (encNat d.modulus, encProd encNat encNat (d.modulus, d.totient))}
  rw [closeTo_pure_iff]
  refine (Probability.PMF.toOuterMeasure_bind_failure_le (ProbComp.eval (nativeKeyGen n)) K
    good {target}ᶜ 0 ?_).trans ?_
  · rintro keys _ ⟨d, hp, hq, rfl⟩
    rw [hK d hp hq, PMF.toOuterMeasure_pure_apply]
    simp
  · rw [add_zero]
    exact toOuterMeasure_nativeKeyGen_not_desc_le n

private theorem bind_eq_pure_of_mem_support {α β : Type} (p : PMF α) (K : α → PMF β) (b : β)
    (h : ∀ a ∈ p.support, K a = PMF.pure b) : p.bind K = PMF.pure b :=
  (Probability.PMF.bind_congr_on_support p K (fun _ => PMF.pure b) h).trans (PMF.bind_const p _)

private theorem decrypt_of_desc_encrypt {n m : ℕ} (d : Desc) (hm : m < d.modulus)
    {ct : List Bool} (hct : ct ∈ (ProbComp.eval (encrypt n (encNat d.modulus) m)).support) :
    decrypt (encProd encNat encNat (d.modulus, d.totient)) ct = encNat m := by
  obtain ⟨r, hr, rfl⟩ := exists_of_mem_support_encrypt hct
  rw [decrypt, undelimit_encProd, dropDelimited_encProd, ofBits_encNat, ofBits_encNat,
    ofBits_encNat, d.totient_eq, decryptNat_eq d.one_lt_modulus d.coprime_totient hr
      (natCast_ciphertext (NeZero.ne _) m r), Nat.mod_eq_of_lt hm]

private theorem decrypt_addCiphertexts_of_desc {n m₁ m₂ : ℕ} (d : Desc) {ct₁ ct₂ : List Bool}
    (hct₁ : ct₁ ∈ (ProbComp.eval (encrypt n (encNat d.modulus) m₁)).support)
    (hct₂ : ct₂ ∈ (ProbComp.eval (encrypt n (encNat d.modulus) m₂)).support) :
    decrypt (encProd encNat encNat (d.modulus, d.totient))
        (addCiphertexts (encNat d.modulus) ct₁ ct₂) =
      encNat ((m₁ + m₂) % d.modulus) := by
  obtain ⟨r₁, hr₁, hct₁_eq⟩ := exists_of_mem_support_encrypt hct₁
  obtain ⟨r₂, hr₂, hct₂_eq⟩ := exists_of_mem_support_encrypt hct₂
  have hN : d.modulus ≠ 0 := NeZero.ne _
  simp only [hct₁_eq, hct₂_eq, addCiphertexts, ofBits_encNat, decrypt, undelimit_encProd,
    dropDelimited_encProd, d.totient_eq]
  rw [decryptNat_eq (m := m₁ + m₂) d.one_lt_modulus d.coprime_totient
    (Nat.Coprime.mul_left hr₁ hr₂)]
  rw [ZMod.natCast_mod, Nat.cast_mul, natCast_ciphertext hN, natCast_ciphertext hN]
  push_cast
  ring

private theorem two_pow_le_modulus_of_size {n : ℕ} (hn : 3 ≤ n) {d : Desc}
    (hp : n ≤ d.p.size) (hq : n ≤ d.q.size) :
    2 ^ (2 * n - 2) ≤ d.modulus := by
  have hp_lo : 2 ^ (n - 1) ≤ d.p := Nat.lt_size.mp (by omega : n - 1 < d.p.size)
  have hq_lo : 2 ^ (n - 1) ≤ d.q := Nat.lt_size.mp (by omega : n - 1 < d.q.size)
  rw [show 2 * n - 2 = (n - 1) + (n - 1) by omega, pow_add]
  exact Nat.mul_le_mul hp_lo hq_lo

/-- Deterministic correctness for any `GoodBalancedPair` output: every ciphertext encrypted under
`keyPairOfFactors pq` decrypts to `encNat m` whenever `m < pq.fst * pq.snd`. -/
theorem decrypt_encrypt_of_goodBalancedPair {n : ℕ} {pq : ℕ × ℕ}
    (hgood : GoodBalancedPair n pq) {m : ℕ} (hm : m < pq.fst * pq.snd) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (encrypt n (keyPairOfFactors pq).fst m)).support) :
    decrypt (keyPairOfFactors pq).snd ct = encNat m := by
  let d : Desc := ⟨pq, hgood.left⟩
  have hct' : ct ∈ (ProbComp.eval (encrypt n (encNat d.modulus) m)).support := hct
  have hdec := decrypt_of_desc_encrypt d hm hct'
  simpa only [keyPairOfFactors, d, Desc.modulus, Desc.totient, Desc.p, Desc.q] using hdec

/-- Statistical round-trip decryption correctness under `nativeKeyGen` for any message `m` (guarded
on `m < ofBits keys.fst`). -/
theorem closeTo_decrypt_encrypt_nativeKeyGen (n m : ℕ) :
    CloseTo
      (ProbComp.eval do
        let keys ← nativeKeyGen n
        if m < ofBits keys.fst then
          let ct ← encrypt n keys.fst m
          return decrypt keys.snd ct
        else
          return encNat m)
      (PMF.pure (encNat m)) (nativeModulusErr n : ℝ≥0∞) := by
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, apply_ite ProbComp.eval]
  refine closeTo_nativeKeyGen_bind_pure n _ (encNat m) fun d _ _ => ?_
  dsimp only
  rw [ofBits_encNat]
  split_ifs with hm
  · exact bind_eq_pure_of_mem_support _ _ _ fun ct hct =>
      congrArg PMF.pure (decrypt_of_desc_encrypt d hm hct)
  · rfl

/-- Unconditional statistical decryption correctness under `nativeKeyGen` for `3 ≤ n` and every
`n`-bit-safe message `m < 2 ^ (2 * n - 2)`. -/
theorem closeTo_decrypt_encrypt_nativeKeyGen_of_lt {n m : ℕ} (hn : 3 ≤ n)
    (hm : m < 2 ^ (2 * n - 2)) :
    CloseTo
      (ProbComp.eval do
        let keys ← nativeKeyGen n
        let ct ← encrypt n keys.fst m
        return decrypt keys.snd ct)
      (PMF.pure (encNat m)) (nativeModulusErr n : ℝ≥0∞) := by
  simp only [ProbComp.eval_bind, ProbComp.eval_pure]
  refine closeTo_nativeKeyGen_bind_pure n _ (encNat m) fun d hp hq => ?_
  exact bind_eq_pure_of_mem_support _ _ _ fun ct hct =>
    congrArg PMF.pure (decrypt_of_desc_encrypt d
      (lt_of_lt_of_le hm (two_pow_le_modulus_of_size hn hp hq)) hct)

/-- Statistical plaintext-addition correctness under `nativeKeyGen` (`addCiphertexts`). -/
theorem closeTo_decrypt_addCiphertexts_nativeKeyGen (n m₁ m₂ : ℕ) :
    CloseTo
      (ProbComp.eval do
        let keys ← nativeKeyGen n
        let ct₁ ← encrypt n keys.fst m₁
        let ct₂ ← encrypt n keys.fst m₂
        return decide (decrypt keys.snd (addCiphertexts keys.fst ct₁ ct₂) =
          encNat ((m₁ + m₂) % ofBits keys.fst)))
      (PMF.pure true) (nativeModulusErr n : ℝ≥0∞) := by
  simp only [ProbComp.eval_bind, ProbComp.eval_pure]
  refine closeTo_nativeKeyGen_bind_pure n _ true fun d _ _ => ?_
  refine bind_eq_pure_of_mem_support _ _ true fun ct₁ hct₁ => ?_
  exact bind_eq_pure_of_mem_support _ _ true fun ct₂ hct₂ =>
    congrArg PMF.pure
      (by rw [ofBits_encNat, decrypt_addCiphertexts_of_desc d hct₁ hct₂]; exact decide_eq_true rfl)

/-- Statistical plaintext-addition correctness under `nativeKeyGen` for `3 ≤ n` and
`m₁ + m₂ < 2 ^ (2 * n - 2)`. -/
theorem closeTo_decrypt_addCiphertexts_nativeKeyGen_of_lt {n m₁ m₂ : ℕ} (hn : 3 ≤ n)
    (hm : m₁ + m₂ < 2 ^ (2 * n - 2)) :
    CloseTo
      (ProbComp.eval do
        let keys ← nativeKeyGen n
        let ct₁ ← encrypt n keys.fst m₁
        let ct₂ ← encrypt n keys.fst m₂
        return decrypt keys.snd (addCiphertexts keys.fst ct₁ ct₂))
      (PMF.pure (encNat (m₁ + m₂))) (nativeModulusErr n : ℝ≥0∞) := by
  simp only [ProbComp.eval_bind, ProbComp.eval_pure]
  refine closeTo_nativeKeyGen_bind_pure n _ (encNat (m₁ + m₂)) fun d hp hq => ?_
  refine bind_eq_pure_of_mem_support _ _ _ fun ct₁ hct₁ => ?_
  exact bind_eq_pure_of_mem_support _ _ _ fun ct₂ hct₂ => congrArg PMF.pure (by
    rw [decrypt_addCiphertexts_of_desc d hct₁ hct₂,
      Nat.mod_eq_of_lt (lt_of_lt_of_le hm (two_pow_le_modulus_of_size hn hp hq))])

private theorem closeTo_addCiphertexts_pair (d : Desc) (n m₁ m₂ : ℕ)
    (hp : n ≤ d.p.size) (hq : n ≤ d.q.size) :
    CloseTo
      ((ProbComp.eval (encrypt n (encNat d.modulus) m₁)).bind fun ct₁ =>
        (ProbComp.eval (encrypt n (encNat d.modulus) m₂)).bind fun ct₂ =>
          PMF.pure (encNat d.modulus, addCiphertexts (encNat d.modulus) ct₁ ct₂))
      ((ProbComp.eval (encrypt n (encNat d.modulus) (m₁ + m₂))).bind fun ct =>
        PMF.pure (encNat d.modulus, ct))
      (10 / 2 ^ n) := by
  have h := (closeTo_addCiphertexts d n m₁ m₂ ⟨hp, hq⟩).map (fun ct => (encNat d.modulus, ct))
  have hlhs :
      (ProbComp.eval (do
        let ct₁ ← encrypt n (encNat d.modulus) m₁
        let ct₂ ← encrypt n (encNat d.modulus) m₂
        return addCiphertexts (encNat d.modulus) ct₁ ct₂)).map
          (fun ct => (encNat d.modulus, ct)) =
        (ProbComp.eval (encrypt n (encNat d.modulus) m₁)).bind fun ct₁ =>
          (ProbComp.eval (encrypt n (encNat d.modulus) m₂)).bind fun ct₂ =>
            PMF.pure (encNat d.modulus, addCiphertexts (encNat d.modulus) ct₁ ct₂) := by
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
  have hrhs :
      (ProbComp.eval (encrypt n (encNat d.modulus) (m₁ + m₂))).map
          (fun ct => (encNat d.modulus, ct)) =
        (ProbComp.eval (encrypt n (encNat d.modulus) (m₁ + m₂))).bind fun ct =>
          PMF.pure (encNat d.modulus, ct) :=
    (PMF.bind_pure_comp (fun ct => (encNat d.modulus, ct)) _).symm
  rwa [hlhs, hrhs] at h

/-- Statistical rerandomization under `nativeKeyGen`: multiplying two independent word encryptions
with the generated public key is within `(6 n² + 6 n + 12) / 2 ^ n` of fresh encryption of the sum
under the same public key. -/
theorem closeTo_addCiphertexts_nativeKeyGen (n m₁ m₂ : ℕ) :
    CloseTo
      (ProbComp.eval do
        let keys ← nativeKeyGen n
        let ct₁ ← encrypt n keys.fst m₁
        let ct₂ ← encrypt n keys.fst m₂
        return (keys.fst, addCiphertexts keys.fst ct₁ ct₂))
      (ProbComp.eval do
        let keys ← nativeKeyGen n
        let ct ← encrypt n keys.fst (m₁ + m₂)
        return (keys.fst, ct))
      (((6 * n ^ 2 + 6 * n + 12 : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0∞) := by
  classical
  let good : Set (List Bool × List Bool) :=
    {keys | ∃ d : Desc, n ≤ d.p.size ∧ n ≤ d.q.size ∧
      keys = (encNat d.modulus, encProd encNat encNat (d.modulus, d.totient))}
  let err : List Bool × List Bool → ℝ≥0∞ := fun keys =>
    if keys ∈ good then 10 / 2 ^ n else 1
  simp only [ProbComp.eval_bind, ProbComp.eval_pure]
  refine (CloseTo.bind_right_tsum (ProbComp.eval (nativeKeyGen n)) (err := err) fun keys _ =>
    ?_).mono ?_
  · by_cases hgood : keys ∈ good
    · obtain ⟨d, hp, hq, rfl⟩ := hgood
      have hmem : (encNat d.modulus, encProd encNat encNat (d.modulus, d.totient)) ∈ good :=
        ⟨d, hp, hq, rfl⟩
      have herr_eq : err (encNat d.modulus, encProd encNat encNat (d.modulus, d.totient)) =
          10 / 2 ^ n := by dsimp only [err]; exact ite_eq_left hmem
      rw [herr_eq]
      exact closeTo_addCiphertexts_pair d n m₁ m₂ hp hq
    · intro E
      have herr_eq : err keys = 1 := by dsimp only [err]; exact ite_eq_right hgood
      rw [herr_eq]
      exact (Probability.PMF.toOuterMeasure_le_one _ E).trans le_add_self
  · have hsplit : (∑' keys, ProbComp.eval (nativeKeyGen n) keys * err keys) ≤
        10 / 2 ^ n + (ProbComp.eval (nativeKeyGen n)).toOuterMeasure goodᶜ := by
      have hterm : ∀ keys, ProbComp.eval (nativeKeyGen n) keys * err keys ≤
          ProbComp.eval (nativeKeyGen n) keys * (10 / 2 ^ n) +
            goodᶜ.indicator (ProbComp.eval (nativeKeyGen n)) keys := fun keys => by
        by_cases hgood : keys ∈ good
        · simp [err, hgood]
        · simp [err, hgood]
      refine (tsum_le_tsum hterm).trans ?_
      rw [tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, ← PMF.toOuterMeasure_apply]
    refine hsplit.trans ?_
    calc 10 / 2 ^ n + (ProbComp.eval (nativeKeyGen n)).toOuterMeasure goodᶜ
        ≤ 10 / 2 ^ n + (nativeModulusErr n : ℝ≥0∞) :=
          add_le_add le_rfl (toOuterMeasure_nativeKeyGen_not_desc_le n)
      _ = (((6 * n ^ 2 + 6 * n + 12 : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0∞) := by
          rw [coe_nativeModulusErr]
          push_cast
          simp only [div_eq_mul_inv]
          ring

/-- Every public key emitted by `nativeKeyGen n` has bounded length (`≤ 2 * n + 6`). -/
theorem length_nativeKeyGen_modulus_le (n : ℕ) :
    ∀ keys ∈ (ProbComp.eval (nativeKeyGen n)).support,
      (3 ≤ n → ofBits keys.fst < 2 ^ (2 * n)) ∧
      keys.fst.length ≤ 2 * n + 6 := by
  intro keys hkeys
  rw [nativeKeyGen, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hkeys
  obtain ⟨pq, hpq, hpair⟩ := hkeys
  rw [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hpair
  rcases hpair with rfl
  simp only [keyPairOfFactors, ofBits_encNat]
  by_cases hn3 : 3 ≤ n
  · have hpq_lt : pq.fst * pq.snd < 2 ^ (2 * n) := by
      by_cases hfb : pq = balancedFallback
      · rw [hfb]
        calc balancedFallback.fst * balancedFallback.snd = 35 := rfl
          _ < 2 ^ 6 := by norm_num
          _ ≤ 2 ^ (2 * n) := Nat.pow_le_pow_right (by decide) (by omega)
      · rw [genBalancedModulus, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hpq
        obtain ⟨out, hout, hmatch⟩ := hpq
        rw [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hmatch
        cases out with
        | none =>
          simp only [pairOfGenModulusOut] at hmatch
          exact False.elim (hfb hmatch)
        | some t =>
          rcases t with ⟨N, p, q⟩
          obtain ⟨_, hp_hi, _, hq_hi, _⟩ := mem_support_genModulus_bounds hout
          by_cases hbal : isBalancedModulusPair p q = true
          · simp only [pairOfGenModulusOut, hbal, ↓reduceIte] at hmatch
            rw [hmatch, show 2 * n = n + n by omega, pow_add]
            exact Nat.mul_lt_mul'' hp_hi hq_hi
          · simp only [pairOfGenModulusOut, hbal, Bool.false_eq_true, ↓reduceIte] at hmatch
            exact False.elim (hfb hmatch)
    refine ⟨fun _ => hpq_lt, ?_⟩
    calc (encNat (pq.fst * pq.snd)).length = (pq.fst * pq.snd).size := by
          rw [encNat_apply, ← Nat.size_eq_bits_len]
      _ ≤ 2 * n := Nat.size_le.mpr hpq_lt
      _ ≤ 2 * n + 6 := Nat.le_add_right _ 6
  · rw [eval_genBalancedModulus_lt_three (by omega), PMF.support_pure, Set.mem_singleton_iff]
      at hpq
    rw [hpq]
    refine ⟨fun h => absurd h hn3, ?_⟩
    have h35 : (encNat (balancedFallback.fst * balancedFallback.snd)).length = 6 := by decide
    omega

/-! ### IND-CPA and factoring instantiation under DCR ([KatzLindell2020], Theorem 15.13) -/

/-- **Quantitative IND-CPA security bound for native Paillier** ([KatzLindell2020], Theorem 15.13):
the chosen-message distinguishing advantage of `adversary` against `(nativeKeyGen, encrypt)` at
parameter `n` is bounded by the two DCR advantages of `dcrDistinguisher` relative to
`balancedModulusSetup` plus `(12 * n ^ 2 + 12 * n + 14) / 2 ^ n`. -/
theorem advantage_nativeGame_le_dcr (adversary : AdversaryOf ℕ) (n : ℕ) :
    Encryption.advantage (gameOn validMessages nativeKeyGen encrypt adversary) n ≤
      Game.advantage (dcrRealGame balancedModulusSetup (dcrDistinguisher adversary false) n)
        (dcrRandomGame balancedModulusSetup (dcrDistinguisher adversary false) n) +
      Game.advantage (dcrRealGame balancedModulusSetup (dcrDistinguisher adversary true) n)
        (dcrRandomGame balancedModulusSetup (dcrDistinguisher adversary true) n) +
      ((12 * n ^ 2 + 12 * n + 14 : ℕ) : ℝ≥0) / 2 ^ n := by
  refine (advantage_gameOn_le_dcr_of_closeTo (closeTo_nativeKeyGen_idealKeyGen n)
    (mem_support_balancedModulusSetup_size n) adversary).trans_eq ?_
  congr 1
  dsimp only [nativeModulusErr]
  push_cast
  ring

/-- **IND-CPA security of native Paillier under DCR** ([KatzLindell2020], Theorem 15.13): if
decisional composite residuosity is hard relative to `balancedModulusSetup`, then
`(nativeKeyGen, encrypt)` satisfies `Encryption.INDCPAOn validMessages encNat`. -/
theorem DCR.indcpaOn_nativePaillier (hDCR : DCR balancedModulusSetup) :
    INDCPAOn validMessages encNat nativeKeyGen encrypt :=
  DCR.indcpaOn_of_closeTo closeTo_nativeKeyGen_idealKeyGen
    (PolynomiallyBounded.negligible_div_two_pow (by fun_prop))
    mem_support_balancedModulusSetup_size hDCR

/-- **Integer factoring hardness of native balanced moduli under DCR**: if DCR is hard relative to
`balancedModulusSetup`, then factoring the modulus distribution generated by `genBalancedModulus`
is hard. -/
theorem DCR.modulusFactoringHard_native (hDCR : DCR balancedModulusSetup) :
    ModulusFactoringHard (fun n => (ProbComp.eval (genBalancedModulus n)).map
      fun pq => pq.fst * pq.snd) := by
  have hideal : ModulusFactoringHard (fun n => (balancedModulusSetup n).map Desc.modulus) :=
    DCR.modulusFactoringHard hDCR
  intro A hA
  have hneg : Negligible nativeModulusErr :=
    PolynomiallyBounded.negligible_div_two_pow (by fun_prop)
  refine negligible_of_le ((hideal A hA).add hneg) fun n => ?_
  have hclose : CloseTo
      ((ProbComp.eval (genBalancedModulus n)).map fun pq => pq.fst * pq.snd)
      ((balancedModulusSetup n).map Desc.modulus) (nativeModulusErr n : ℝ≥0∞) := by
    have h2 : (balancedModulusSetup n).map Desc.modulus =
        ((balancedModulusSetup n).map Subtype.val).map fun pq => pq.fst * pq.snd := by
      simp only [PMF.map_comp, Function.comp_def]
    rw [h2]
    exact (closeTo_genBalancedModulus_balancedModulusSetup n).map _
  have hadv : Game.advantage
      (modulusFactoringGame
        (fun k => (ProbComp.eval (genBalancedModulus k)).map fun pq => pq.fst * pq.snd) A n)
      (modulusFactoringGame (fun k => (balancedModulusSetup k).map Desc.modulus) A n) ≤
      nativeModulusErr n := by
    simp only [modulusFactoringGame, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
    exact Game.advantage_bind_le_of_closeTo hclose _
  have hdiff := NNReal.nndist_eq
    (Game.succProbability (modulusFactoringGame
      (fun k => (ProbComp.eval (genBalancedModulus k)).map fun pq => pq.fst * pq.snd) A n))
    (Game.succProbability (modulusFactoringGame
      (fun k => (balancedModulusSetup k).map Desc.modulus) A n))
  have hsub : Game.succProbability (modulusFactoringGame
      (fun k => (ProbComp.eval (genBalancedModulus k)).map fun pq => pq.fst * pq.snd) A n) -
      Game.succProbability (modulusFactoringGame
        (fun k => (balancedModulusSetup k).map Desc.modulus) A n) ≤
      Game.advantage
        (modulusFactoringGame
          (fun k => (ProbComp.eval (genBalancedModulus k)).map fun pq => pq.fst * pq.snd) A n)
        (modulusFactoringGame (fun k => (balancedModulusSetup k).map Desc.modulus) A n) := by
    rw [Game.advantage, hdiff]
    exact le_max_left _ _
  exact (tsub_le_iff_left.mp hsub).trans (add_le_add le_rfl hadv)

end Cslib.Crypto.Paillier
