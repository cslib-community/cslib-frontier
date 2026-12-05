/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/
-- upstream: local-only (tests)

module

import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Crypto.Computational.CocksIBE.Security
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Tactic.PolyTime
import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.Tactic.NormNum.Prime

/-!
# Module Client Tests for Cocks IBE Probabilistic Encryption Security

Ordinary-import `module` client tests for `CslibFrontier.Crypto.Computational.CocksIBE.Security`
and `CslibFrontier.Crypto.Computational.CocksIBE.Sampling`:

* concrete `extractKeyNat`, `encryptBitNat`, `decrypt`, and CRT-boundary failure witnesses at
  `N = 21 = 3 * 7`;
* joint satisfiability of `(hblum, hsize)` and `(PolynomiallyBounded, hblum, hsize, hupper)` via
  Dirichlet primes in `3 (mod 4)` (`Nat.forall_exists_prime_gt_and_zmodEq`) and Chebyshev's theorem
  (`Chebyshev.tendsto_sum_log_prime_modEq_div_atTop`), instantiating `indcpa_cocksIBE` and
  `wordINDCPA_cocksIBE`;
* explicit nonvacuity witnesses refuting `QuadraticResiduosityHard` on `N = 21` (via `factorToQR`)
  and refuting `Encryption.INDCPA` / `Encryption.WordINDCPA` on plaintext-leaking schemes;
* `#guard_msgs in #print axioms` guards verifying all main theorems depend only on standard axioms.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.CocksIBESecurity

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.CocksIBE
open Turing.MultiTapeTM Filter Topology
open scoped NNReal ENNReal

/-! ### Concrete checks and CRT-boundary witness at `N = 21 = 3 * 7` -/

private def d21 : ModulusDesc := ⟨3, 7, by norm_num, by norm_num, by decide, by decide, by decide⟩

private theorem isBlumModulus_3_7 : IsBlumModulus 3 7 :=
  ⟨⟨by norm_num, by decide⟩, ⟨by norm_num, by decide⟩, by decide⟩

private noncomputable def constBlumGen : ℕ → ProbComp ModulusDesc := fun _ => pure d21

/-- Concrete PKG extraction (`extractKeyNat`) for residue `4` and `+1`-nonresidue `5` mod `21`. -/
theorem extractKeyNat_21_witnesses :
    extractKeyNat 3 7 4 = (true, 16) ∧ 16 ^ 2 % 21 = 4 ∧
    extractKeyNat 3 7 5 = (false, 4) ∧ 4 ^ 2 % 21 = (21 - 5) % 21 ∧
    extractKeyNat 3 7 16 = (true, 4) ∧ 4 ^ 2 % 21 = 16 := by
  decide

private theorem jacobiSym_10_21 : jacobiSym 10 21 = -1 := by
  rw [show (21 : ℕ) = 3 * 7 from rfl, jacobiSym.mul_right, jacobiSym.mod_left 10 3,
    jacobiSym.mod_left 10 7]
  norm_num [jacobiSym.one_left]
  rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl,
    jacobiSym.quadratic_reciprocity (by decide) (by decide), jacobiSym.mod_left _ 3]
  norm_num [jacobiSym.one_left]

private theorem jacobiSym_11_21 : jacobiSym 11 21 = -1 := by
  rw [show (21 : ℕ) = 3 * 7 from rfl, jacobiSym.mul_right, jacobiSym.mod_left 11 3,
    jacobiSym.mod_left 11 7]
  norm_num
  rw [show (4 : ℤ) = 2 * 2 from rfl, jacobiSym.mul_left,
    jacobiSym.at_two (b := 3) (by decide), jacobiSym.at_two (b := 7) (by decide)]
  decide

private theorem jacobiSym_13_21 : jacobiSym 13 21 = -1 := by
  rw [show (21 : ℕ) = 3 * 7 from rfl, jacobiSym.mul_right, jacobiSym.mod_left 13 3,
    jacobiSym.mod_left 13 7]
  norm_num [jacobiSym.one_left]
  rw [show (6 : ℤ) = 2 * 3 from rfl, jacobiSym.mul_left, jacobiSym.at_two (b := 7) (by decide),
    show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl,
    jacobiSym.quadratic_reciprocity (by decide) (by decide), jacobiSym.mod_left _ 3]
  norm_num [jacobiSym.one_left]

private theorem jacobiSym_9_21 : jacobiSym 9 21 = 0 := by
  rw [show (21 : ℕ) = 3 * 7 from rfl, jacobiSym.mul_right, jacobiSym.mod_left 9 3]
  norm_num [jacobiSym.zero_left (by norm_num : 1 < 3)]

private theorem encryptBitNat_21_4_10 : encryptBitNat 21 4 10 = 2 := by
  let t : (ZMod (d21.p * d21.q))ˣ := ⟨10, 19, by decide, by decide⟩
  have h := encryptBitNat_eq_encryptBit_val d21 4 t
  have hN : d21.p * d21.q = 21 := by decide
  have ha : (4 : ZMod (d21.p * d21.q)).val = 4 := by decide
  have ht : (t : ZMod (d21.p * d21.q)).val = 10 := by decide
  have hlhs : encryptBitNat (d21.p * d21.q) (4 : ZMod (d21.p * d21.q)).val
      (t : ZMod (d21.p * d21.q)).val = encryptBitNat 21 4 10 := by
    rw [ht, ha]
    exact congrFun (congrFun (congrArg encryptBitNat hN) 4) 10
  rw [← hlhs, h, encryptBit]
  decide

private theorem encryptBitNat_21_4_11 : encryptBitNat 21 4 11 = 19 := by
  let t : (ZMod (d21.p * d21.q))ˣ := ⟨11, 2, by decide, by decide⟩
  have h := encryptBitNat_eq_encryptBit_val d21 4 t
  have hN : d21.p * d21.q = 21 := by decide
  have ha : (4 : ZMod (d21.p * d21.q)).val = 4 := by decide
  have ht : (t : ZMod (d21.p * d21.q)).val = 11 := by decide
  have hlhs : encryptBitNat (d21.p * d21.q) (4 : ZMod (d21.p * d21.q)).val
      (t : ZMod (d21.p * d21.q)).val = encryptBitNat 21 4 11 := by
    rw [ht, ha]
    exact congrFun (congrFun (congrArg encryptBitNat hN) 4) 11
  rw [← hlhs, h, encryptBit]
  decide

/-- Concrete CRT-boundary decryption witness at `N = 21`, `a = 4`, `r = 16`: both `t = 10` and
`t = 11` satisfy `jacobiSym t 21 = -1` (`m = true`), `t = 10` decrypts to `true`, while `t = 11`
satisfies `¬ IsUnit (1 + 16 * 2 : ZMod 21)` (`11 * 2 ≡ 1 mod 21`) and fails to `false`. -/
theorem crt_boundary_witness_21 :
    jacobiSym 10 21 = -1 ∧
    jacobiSym 11 21 = -1 ∧
    decrypt (extractKey (Encoding.encProd Encoding.encNat Encoding.encNat (3, 7)) 4)
      (Encoding.encProd Encoding.encNat Encoding.encNat
        (encryptBitNat 21 4 10, encryptBitNat 21 17 1)) = true ∧
    decrypt (extractKey (Encoding.encProd Encoding.encNat Encoding.encNat (3, 7)) 4)
      (Encoding.encProd Encoding.encNat Encoding.encNat
        (encryptBitNat 21 4 11, encryptBitNat 21 17 1)) = false ∧
    (11 : ZMod 21) * 2 = 1 ∧
    ¬ IsUnit (1 + (16 : ZMod 21) * 2) := by
  have hex : extractKey (Encoding.encProd Encoding.encNat Encoding.encNat (3, 7)) 4 =
      secretKey 21 true 16 := by
    simp only [extractKey, undelimit_encProd, dropDelimited_encProd, ofBits_encNat]
    rfl
  refine ⟨jacobiSym_10_21, jacobiSym_11_21, ?_, ?_, by decide, ?_⟩
  · rw [hex, encryptBitNat_21_4_10]
    simp only [decrypt, secretKey, encSecretKey, undelimit_encProd, dropDelimited_encProd,
      ofBits_encNat]
    rw [decide_eq_true_eq]
    rw [show ((if Encoding.encBool true == [true] then 2 else encryptBitNat 21 17 1) +
      2 * 16) % 21 = 13 from by decide]
    exact_mod_cast jacobiSym_13_21
  · rw [hex, encryptBitNat_21_4_11]
    simp only [decrypt, secretKey, encSecretKey, undelimit_encProd, dropDelimited_encProd,
      ofBits_encNat]
    rw [decide_eq_false_iff_not]
    norm_num [show ((if Encoding.encBool true == [true] then 19 else encryptBitNat 21 17 1) +
      2 * 16) % 21 = 9 from by decide, jacobiSym_9_21]
  · rw [show (1 + (16 : ZMod 21) * 2) = (33 : ℕ) by norm_num, ZMod.isUnit_iff_coprime]
    decide

/-- Concrete instantiation of the keygen, extracted-key, and word decryption error bounds. -/
theorem decrypt_error_api_check {gen : ℕ → ProbComp ModulusDesc} {n : ℕ}
    (hsize : ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (keyGen gen n)).support) (bits : List Bool) :
    (ProbComp.eval (encryptWord n keys.1 bits)).toOuterMeasure
      {ct | decryptWord keys.2 ct ≠ bits} ≤ (bits.length : ℝ≥0∞) * (9 / 2 ^ n : ℝ≥0) :=
  toOuterMeasure_decryptWord_encryptWord_ne_le
    (fun m => toOuterMeasure_decrypt_encrypt_keyGen_ne_le hsize hkeys m) bits

/-! ### Joint satisfiability of `(hblum, hsize)` and `WordINDCPA` upper bounds -/

private theorem exists_isBlumPrime_gt (k : ℕ) :
    ∃ p > k, Nat.Prime p ∧ p % 4 = 3 := by
  obtain ⟨p, hgt, hprime, hmod⟩ :=
    Nat.forall_exists_prime_gt_and_zmodEq k (q := 4) (a := 3) (by decide) (by decide)
  refine ⟨p, hgt, hprime, ?_⟩
  rw [Int.ModEq, show (3 : ℤ) % (4 : ℕ) = 3 from by norm_num] at hmod
  have h : (p : ℤ) % 4 = 3 := hmod
  omega

private theorem isBlumModulus_of_lt_primes {p q : ℕ}
    (hp : Nat.Prime p) (hp3 : p % 4 = 3) (hq : Nat.Prime q) (hq3 : q % 4 = 3) (hlt : p < q) :
    IsBlumModulus p q :=
  ⟨⟨hp, hp3⟩, ⟨hq, hq3⟩, hlt.ne⟩

private noncomputable def blumWitnessGen (n : ℕ) : ProbComp ModulusDesc :=
  let p := Classical.choose (exists_isBlumPrime_gt (2 ^ n))
  have hp := Classical.choose_spec (exists_isBlumPrime_gt (2 ^ n))
  let q := Classical.choose (exists_isBlumPrime_gt p)
  have hq := Classical.choose_spec (exists_isBlumPrime_gt p)
  pure ⟨p, q, hp.2.1, hq.2.1, hq.1.ne, by have := hp.2.2; omega, by have := hq.2.2; omega⟩

private theorem blumWitnessGen_spec (n : ℕ) :
    ∀ d ∈ (ProbComp.eval (blumWitnessGen n)).support,
      IsBlumModulus d.p d.q ∧ n ≤ d.p.size ∧ n ≤ d.q.size := by
  intro d hd
  simp only [blumWitnessGen, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hd
  subst hd
  let p := Classical.choose (exists_isBlumPrime_gt (2 ^ n))
  have hp := Classical.choose_spec (exists_isBlumPrime_gt (2 ^ n))
  have hq := Classical.choose_spec (exists_isBlumPrime_gt p)
  have hps : n ≤ p.size := Nat.le_of_lt (Nat.lt_size.mpr hp.1.le)
  have hqs : n ≤ (Classical.choose (exists_isBlumPrime_gt p)).size :=
    Nat.le_of_lt (Nat.lt_size.mpr (hp.1.le.trans hq.1.le))
  exact ⟨isBlumModulus_of_lt_primes hp.2.1 hp.2.2 hq.2.1 hq.2.2 hq.1, hps, hqs⟩

/-- Joint satisfiability: `indcpa_cocksIBE` applied to `blumWitnessGen` leaves only
`QuadraticResiduosityHard`. -/
theorem indcpa_cocksIBE_blumWitnessGen
    (hQR : QuadraticResiduosityHard fun n => ProbComp.eval (blumWitnessGen n)) :
    Encryption.INDCPA (keyGen blumWitnessGen) encrypt :=
  indcpa_cocksIBE
    (fun n d hd => (blumWitnessGen_spec n d hd).1)
    (fun n d hd => (blumWitnessGen_spec n d hd).2)
    hQR

private theorem exists_blumPrime_Ioc_of_bounds {x : ℝ} (hxpos : 0 < x)
    (hhi : (∑ p ∈ Finset.Ioc 0 ⌊x⌋₊ with Nat.Prime p ∧ p ≡ 3 [MOD 4], Real.log p) / x <
      7 / 12)
    (hlo : 5 / 12 <
      (∑ p ∈ Finset.Ioc 0 ⌊2 * x⌋₊ with Nat.Prime p ∧ p ≡ 3 [MOD 4], Real.log p) / (2 * x)) :
    ∃ p ∈ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊, Nat.Prime p ∧ p ≡ 3 [MOD 4] := by
  let S (k : ℕ) := (Finset.Ioc 0 k).filter fun p => Nat.Prime p ∧ p ≡ 3 [MOD 4]
  have hsum1 : ∑ p ∈ S ⌊x⌋₊, Real.log p < (7 / 12) * x := (div_lt_iff₀ hxpos).mp hhi
  have hsum2 : (5 / 6) * x < ∑ p ∈ S ⌊2 * x⌋₊, Real.log p := by
    have h := (lt_div_iff₀ (mul_pos (by norm_num) hxpos)).mp hlo
    linarith
  have hsub : S ⌊x⌋₊ ⊆ S ⌊2 * x⌋₊ := Finset.filter_subset_filter _
    (Finset.Ioc_subset_Ioc_right (Nat.floor_mono (by linarith)))
  have hdiff_pos : 0 < ∑ p ∈ S ⌊2 * x⌋₊ \ S ⌊x⌋₊, Real.log p := by
    rw [Finset.sum_sdiff_eq_sub hsub]
    linarith
  obtain ⟨p, hp_mem, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hdiff_pos.ne'
  rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter, Finset.mem_Ioc,
    Finset.mem_Ioc] at hp_mem
  refine ⟨p, Finset.mem_Ioc.mpr ⟨?_, hp_mem.1.1.2⟩, hp_mem.1.2⟩
  by_contra hle
  exact hp_mem.2 ⟨⟨hp_mem.1.1.1, not_lt.mp hle⟩, hp_mem.1.2⟩

private theorem eventually_exists_blumPrime_Ioc :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∃ p, Nat.Prime p ∧ p % 4 = 3 ∧ 2 ^ n < p ∧ p ≤ 2 ^ (n + 1) := by
  let g (x : ℝ) :=
    (∑ p ∈ Finset.Ioc 0 ⌊x⌋₊ with Nat.Prime p ∧ p ≡ 3 [MOD 4], Real.log p) / x
  have htend : Filter.Tendsto g Filter.atTop (nhds (1 / 2 : ℝ)) := by
    have h := Chebyshev.tendsto_sum_log_prime_modEq_div_atTop (q := 4) (a := 3) (by decide)
    simpa only [show Nat.totient 4 = 2 from by decide, Nat.cast_ofNat, one_div] using h
  have hbot := ((htend.eventually (Ioi_mem_nhds (by norm_num : (5 / 12 : ℝ) < 1 / 2))).and
    (htend.eventually (Iio_mem_nhds (by norm_num : (1 / 2 : ℝ) < 7 / 12)))).and
    (Filter.eventually_ge_atTop (1 : ℝ))
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp hbot
  refine ⟨Nat.ceil X, fun n hn => ?_⟩
  have hXn : X ≤ (2 ^ n : ℝ) := (Nat.le_ceil X).trans
    (le_trans (Nat.cast_le.mpr hn) (by exact_mod_cast (@Nat.lt_two_pow_self n).le))
  have hx1 : (1 : ℝ) ≤ (2 ^ n : ℝ) := by exact_mod_cast Nat.one_le_two_pow
  have hx2 : X ≤ 2 * (2 ^ n : ℝ) := hXn.trans (by linarith)
  obtain ⟨p, hp_mem, hp_pr, hp_mod⟩ := exists_blumPrime_Ioc_of_bounds (by linarith)
    (hX (2 ^ n) hXn).1.2 (hX (2 * 2 ^ n) hx2).1.1
  have hfl1 : ⌊(2 ^ n : ℝ)⌋₊ = 2 ^ n := by exact_mod_cast Nat.floor_natCast (2 ^ n)
  have hfl2 : ⌊2 * (2 ^ n : ℝ)⌋₊ = 2 ^ (n + 1) := by
    rw [show (2 : ℝ) * (2 ^ n : ℝ) = ((2 ^ (n + 1) : ℕ) : ℝ) by push_cast; ring]
    exact Nat.floor_natCast (2 ^ (n + 1))
  rw [Finset.mem_Ioc, hfl1, hfl2] at hp_mem
  exact ⟨p, hp_pr, Nat.mod_eq_of_lt (by norm_num : 3 < 4) ▸ hp_mod, hp_mem.1, hp_mem.2⟩

private noncomputable def blumThreshold : ℕ :=
  Classical.choose eventually_exists_blumPrime_Ioc

private noncomputable def blumBoundedWitnessGen (n : ℕ) : ProbComp ModulusDesc :=
  if h : blumThreshold ≤ n then
    let hp₁ := Classical.choose_spec eventually_exists_blumPrime_Ioc n h
    let hp₂ := Classical.choose_spec eventually_exists_blumPrime_Ioc (n + 1) (Nat.le_succ_of_le h)
    let p := Classical.choose hp₁
    let q := Classical.choose hp₂
    have sp₁ := Classical.choose_spec hp₁
    have sp₂ := Classical.choose_spec hp₂
    pure ⟨p, q, sp₁.1, sp₂.1, (sp₁.2.2.2.trans_lt sp₂.2.2.1).ne,
      by have := sp₁.2.1; omega, by have := sp₂.2.1; omega⟩
  else
    blumWitnessGen n

private theorem blumBoundedWitnessGen_spec :
    ∃ sizeBound : ℕ → ℕ, PolynomiallyBounded sizeBound ∧
      (∀ n, ∀ d ∈ (ProbComp.eval (blumBoundedWitnessGen n)).support,
        IsBlumModulus d.p d.q ∧
        (n ≤ d.p.size ∧ n ≤ d.q.size) ∧
        (d.p.size ≤ sizeBound n ∧ d.q.size ≤ sizeBound n)) := by
  let C : ℕ := (Finset.range blumThreshold).sup fun k =>
    let d := Classical.choose (exists_isBlumPrime_gt (2 ^ k))
    let e := Classical.choose (exists_isBlumPrime_gt d)
    max d.size e.size
  refine ⟨fun n => max C (n + 3), ⟨2, Filter.eventually_atTop.mpr
    ⟨max C 4, fun n hn => ?_⟩⟩, fun n d hd => ?_⟩
  · have hC : C ≤ n := le_trans (le_max_left _ _) hn
    have h4 : 4 ≤ n := le_trans (le_max_right _ _) hn
    have hle : max C (n + 3) ≤ n + 3 := max_le (hC.trans (by omega)) le_rfl
    have hsq : n + 3 ≤ n ^ 2 := by nlinarith
    exact hle.trans hsq
  · by_cases h : blumThreshold ≤ n
    · simp only [blumBoundedWitnessGen, h, ↓reduceDIte, ProbComp.eval_pure, PMF.support_pure,
        Set.mem_singleton_iff] at hd
      subst hd
      have sp₁ := Classical.choose_spec (Classical.choose_spec eventually_exists_blumPrime_Ioc n h)
      have sp₂ := Classical.choose_spec
        (Classical.choose_spec eventually_exists_blumPrime_Ioc (n + 1) (Nat.le_succ_of_le h))
      refine ⟨isBlumModulus_of_lt_primes sp₁.1 sp₁.2.1 sp₂.1 sp₂.2.1
          (sp₁.2.2.2.trans_lt sp₂.2.2.1),
        ⟨Nat.le_of_lt (Nat.lt_size.mpr sp₁.2.2.1.le),
         Nat.le_of_lt (Nat.lt_size.mpr (Nat.le_trans (Nat.pow_le_pow_right (by norm_num)
           (Nat.le_succ n)) sp₂.2.2.1.le))⟩,
        ⟨le_trans (Nat.size_le.mpr (sp₁.2.2.2.trans_lt (Nat.pow_lt_pow_right (by norm_num)
           (Nat.lt_succ_self (n + 1))))) (le_trans (Nat.le_succ (n + 2)) (le_max_right C (n + 3))),
         le_trans (Nat.size_le.mpr (sp₂.2.2.2.trans_lt (Nat.pow_lt_pow_right (by norm_num)
           (Nat.lt_succ_self (n + 2))))) (le_max_right C (n + 3))⟩⟩
    · simp only [blumBoundedWitnessGen, h, ↓reduceDIte] at hd
      have hspec := blumWitnessGen_spec n d hd
      have hC : max d.p.size d.q.size ≤ C := by
        simp only [blumWitnessGen, ProbComp.eval_pure, PMF.support_pure,
          Set.mem_singleton_iff] at hd
        subst hd
        exact Finset.le_sup (f := fun k =>
            let d := Classical.choose (exists_isBlumPrime_gt (2 ^ k))
            let e := Classical.choose (exists_isBlumPrime_gt d)
            max d.size e.size) (Finset.mem_range.mpr (lt_of_not_ge h))
      exact ⟨hspec.1, hspec.2,
        ⟨(le_max_left _ _ |>.trans hC).trans (le_max_left _ _),
         (le_max_right _ _ |>.trans hC).trans (le_max_left _ _)⟩⟩

/-- Joint satisfiability: `wordINDCPA_cocksIBE` instantiated via Chebyshev's theorem leaves
`QuadraticResiduosityHard` as the sole assumption. -/
theorem wordINDCPA_cocksIBE_blumBoundedWitnessGen
    (hQR : QuadraticResiduosityHard fun n => ProbComp.eval (blumBoundedWitnessGen n)) :
    Encryption.WordINDCPA (keyGen blumBoundedWitnessGen) encryptWord :=
  let ⟨_, hpoly, hspec⟩ := blumBoundedWitnessGen_spec
  wordINDCPA_cocksIBE hpoly
    (fun n d hd => (hspec n d hd).1)
    (fun n d hd => (hspec n d hd).2.1)
    (fun n d hd => (hspec n d hd).2.2)
    hQR

/-- Explicit check of the uniform strict-PPT `gen` corollary `wordINDCPA_cocksIBE_of_isPPTOn`. -/
theorem wordINDCPA_cocksIBE_pptGen {gen : ℕ → ProbComp ModulusDesc}
    (hgen : IsPPTOn encUnary encModulusDesc gen)
    (hblum : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q)
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hQR : QuadraticResiduosityHard fun n => ProbComp.eval (gen n)) :
    Encryption.WordINDCPA (keyGen gen) encryptWord :=
  wordINDCPA_cocksIBE_of_isPPTOn hgen hblum hsize hQR

/-! ### Nonvacuity witnesses -/

/-- Nonvacuity of `QuadraticResiduosityHard`: factoring `N = 21 = 3 * 7` breaks it with
advantage `1`. -/
theorem not_quadraticResiduosityHard_const :
    ¬ QuadraticResiduosityHard fun _ => ProbComp.eval (constBlumGen 0) := by
  intro hQR
  let F : ℕ → ℕ → ProbComp (ℕ × ℕ) := fun _ _ => pure (3, 7)
  have hF : IsPPTOn (encProd encUnary encNat) (encProd encNat encNat)
      (fun input => F input.1 input.2) :=
    (ComputableInPolyTime.const (3, 7)).isPPTOn
  have hadv : ∀ n,
      Game.advantage
        (qrRealGame (fun _ => ProbComp.eval (constBlumGen 0)) (factorToQR F) n)
        (qrIdealGame (fun _ => ProbComp.eval (constBlumGen 0)) (factorToQR F) n) = 1 := by
    intro n
    rw [advantage_qrGame_factorToQR]
    simp [modulusFactoringGame, constBlumGen, d21, F, Game.succProbability,
      ModulusDesc.modulus]
  have hneg := hQR (factorToQR F) (isPPTOn_factorToQR hF)
  rw [show (fun n =>
    Game.advantage (qrRealGame (fun _ => ProbComp.eval (constBlumGen 0)) (factorToQR F) n)
      (qrIdealGame (fun _ => ProbComp.eval (constBlumGen 0)) (factorToQR F) n)) =
    fun _ => (1 : ℝ≥0) from funext hadv] at hneg
  exact not_negligible_const (one_ne_zero : (1 : ℝ≥0) ≠ 0) hneg

private noncomputable def leakBitAdversary : Encryption.Adversary where
  choose _ _ := pure ((false, true), [])
  guess _ _ ct := pure (ct == [true])

private theorem isPPT_leakBitAdversary : leakBitAdversary.IsPPT where
  choose := (ComputableInPolyTime.const (((false, true), []) : Encryption.ChoiceOut Bool)).isPPTOn
  guess := by
    have hct : ComputableInPolyTime (fun x : ℕ × List Bool × List Bool => x.2.2)
        Encryption.encGuessInput encBits := by
      dsimp only [Encryption.encGuessInput]; fun_prop
    exact (hct.beq (ComputableInPolyTime.const [true])).isPPTOn

/-- Nonvacuity of `Encryption.INDCPA`: a plaintext-echoing bit scheme fails `INDCPA`. -/
theorem not_indcpa_leakBit :
    ¬ Encryption.INDCPA (fun _ => pure ([], [])) (fun _ _ m => pure [m]) := by
  intro hsec
  have hadv : ∀ n,
      Game.advantage
        (ProbComp.eval
          (Encryption.game (fun _ => pure ([], [])) (fun _ _ m => pure [m]) leakBitAdversary
            false n))
        (ProbComp.eval
          (Encryption.game (fun _ => pure ([], [])) (fun _ _ m => pure [m]) leakBitAdversary
            true n)) = 1 := by
    intro n
    simp [Encryption.game, Encryption.gameOn, leakBitAdversary, Game.advantage,
      Game.succProbability]
  exact not_negligible_const (one_ne_zero : (1 : ℝ≥0) ≠ 0)
    (by simpa only [hadv] using hsec leakBitAdversary isPPT_leakBitAdversary)

private noncomputable def leakWordAdversary : Encryption.WordAdversary where
  choose _ _ := pure (([false], [true]), [])
  guess _ _ ct := pure (ct == [true])

private theorem isPPT_leakWordAdversary : leakWordAdversary.IsPPT where
  choose := (ComputableInPolyTime.const
    ((([false], [true]), []) : Encryption.ChoiceOut (List Bool))).isPPTOn
  guess := by
    have hct : ComputableInPolyTime (fun x : ℕ × List Bool × List Bool => x.2.2)
        Encryption.encGuessInput encBits := by
      dsimp only [Encryption.encGuessInput]; fun_prop
    exact (hct.beq (ComputableInPolyTime.const [true])).isPPTOn

/-- Nonvacuity of `Encryption.WordINDCPA`: a plaintext-echoing word scheme fails `WordINDCPA`. -/
theorem not_wordINDCPA_leakWord :
    ¬ Encryption.WordINDCPA (fun _ => pure ([], [])) (fun _ _ ms => pure ms) := by
  intro hsec
  have hadv : ∀ n,
      Game.advantage
        (ProbComp.eval
          (Encryption.gameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length)
            (fun _ => pure ([], [])) (fun _ _ ms => pure ms) leakWordAdversary false n))
        (ProbComp.eval
          (Encryption.gameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length)
            (fun _ => pure ([], [])) (fun _ _ ms => pure ms) leakWordAdversary true n)) =
        1 := by
    intro n
    simp [Encryption.gameOn, leakWordAdversary, Game.advantage, Game.succProbability]
  exact not_negligible_const (one_ne_zero : (1 : ℝ≥0) ≠ 0)
    (by simpa only [hadv] using hsec leakWordAdversary isPPT_leakWordAdversary)

/-! ### Axiom checks -/

/--
info: 'Cslib.Crypto.CocksIBE.indcpa_cocksIBE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms indcpa_cocksIBE

/--
info: 'Cslib.Crypto.CocksIBE.wordINDCPA_cocksIBE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms wordINDCPA_cocksIBE

/--
info: 'Cslib.Crypto.CocksIBE.wordINDCPA_cocksIBE_of_isPPTOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms wordINDCPA_cocksIBE_of_isPPTOn

/--
info: 'Cslib.Crypto.CocksIBE.toOuterMeasure_decrypt_encrypt_keyGen_ne_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms toOuterMeasure_decrypt_encrypt_keyGen_ne_le

/--
info: 'Cslib.Crypto.CocksIBE.toOuterMeasure_decrypt_extractKey_encrypt_ne_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms toOuterMeasure_decrypt_extractKey_encrypt_ne_le

/--
info: 'Cslib.Crypto.CocksIBE.toOuterMeasure_decryptWord_encryptWord_ne_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms toOuterMeasure_decryptWord_encryptWord_ne_le

end CslibFrontierTests.Crypto.CocksIBESecurity
