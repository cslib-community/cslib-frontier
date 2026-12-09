/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Submonoid.Basic
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Submonoid.Membership
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Totient
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.FrobeniusNumber
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Lifting the Exponent, Zsigmondy–Bang, Wolstenholme–Morley, Pépin, and Korselt

Pure-Mathlib, strictly zero-`Real` and zero-`Complex` (`assert_not_exists Real`),
zero-`noncomputable` public API formalization of three classical pillars of elementary number
theory:

1. **Complete Lifting-the-Exponent (LTE) & Zsigmondy–Bang (1886/1892) `iff` theorems:**
   Finite `ℕ`-valued `padicValInt` LTE corollaries (odd-prime sub/add and `p = 2` odd/even, derived
   directly from `Mathlib.NumberTheory.Multiplicity`), complete subtractive (`≠ (2, 1, 6)` and
   `¬ (n = 2 ∧ a + b = 2^k)`) and additive (`≠ (2, 1, 3)`) Zsigmondy–Bang primitive prime divisor
   `iff`s via a pure-`ℕ` squarefree Möbius cyclotomic inequality, and the infinitude of primes
   `p ≡ 1 [MOD n]` for every `n ≥ 1`.
2. **Wolstenholme (1862), Babbage (1819), Ljunggren (1952), Glaisher (1900), & Morley (1895):**
   Harmonic numerator and squared-harmonic congruences, `mod p²` and `mod p³` binomial
   supercongruences, uniform `C(ap, bp) ≡ C(a, b) [MOD p³]` and
   `C(ap - 1, bp - 1) ≡ C(a - 1, b - 1) [MOD p³]` via factor-splitting, and Morley's congruence
   `(-1)^((p-1)/2) C(p - 1, (p - 1)/2) ≡ 4^(p - 1) [ZMOD p³]`.
3. **Pocklington–Lehmer, Proth, Pépin's Fermat `iff`, Korselt's Carmichael `iff`, &
   Sylvester–Frobenius:**
   Factored-`(n - 1)` primality, Proth's test, Pépin's exact Fermat test (`F_1..F_4` prime,
   `641 ∣ F_5`), Korselt's Carmichael characterization (odd, `≥ 3` prime factors, `561, 1105, 1729`,
   and `561` strictly least), and Sylvester's mirror duality, exact gap count, and computable
   bounded-search decidability directly over `AddSubmonoid.closure ({a, b} : Set ℕ)` (extending
   Mathlib's `Mathlib.NumberTheory.FrobeniusNumber.frobeniusNumber_pair` and complementary to
   `CslibFrontier/Foundations/NumberTheory/Harmonic.lean`).

## Relation to Mathlib's `Fermat`, `CarmichaelNumber`, and `PrimesCongruentOne`

Mathlib defines `Nat.fermatNumber` (`Mathlib.NumberTheory.Fermat`, with one-way
`Nat.pepin_primality`), `Nat.IsCarmichael` (`Mathlib.NumberTheory.CarmichaelNumber`, with
`Nat.isCarmichael_iff_korselt` and `561`, `1105`, leaving minimality `< 561` open), and
`Nat.exists_prime_gt_modEq_one` (`Mathlib.NumberTheory.PrimesCongruentOne`). All three Mathlib
modules transitively `public import` `Real`/`Complex` and are therefore incompatible with this
module's `assert_not_exists Real` guarantee. Keeping `fermatNum`, `IsCarmichael`, and
`exists_prime_ge_and_modEq_one` self-contained here preserves the pure-`ℕ`/`ℤ` dependency cone
while strengthening Pépin's test to an exact `iff`, proving `F_1..F_4` prime and `641 ∣ F_5`, and
proving `3 ≤ n.primeFactors.card`, `1729`, and strict minimality of `561` among Carmichael numbers.
-/

assert_not_exists Real

public section

namespace Cslib.NumberTheory.ZsigmondyAndWolstenholme

open scoped BigOperators

/-! ### 1. Complete Lifting-the-Exponent (LTE) & Zsigmondy–Bang (1886/1892) `iff` theorems -/

private theorem emultiplicity_eq_padicValInt {p : ℕ} (hp : p.Prime) {z : ℤ} (hz : z ≠ 0) :
    emultiplicity (p : ℤ) z = (padicValInt p z : ℕ∞) := by
  have hfin : FiniteMultiplicity (p : ℤ) z :=
    Int.finiteMultiplicity_iff.mpr ⟨by have := hp.two_le; omega, hz⟩
  rw [padicValInt.of_ne_one_ne_zero]
  exact hfin.emultiplicity_eq_multiplicity

private theorem emultiplicity_two_eq_padicValInt {z : ℤ} (hz : z ≠ 0) :
    emultiplicity (2 : ℤ) z = (padicValInt 2 z : ℕ∞) :=
  emultiplicity_eq_padicValInt Nat.prime_two hz

/-- **Lifting the Exponent (LTE) for odd primes (`a^n - b^n`)**, finite `padicValInt` form
derived from `Int.emultiplicity_pow_sub_pow` (`Mathlib.NumberTheory.Multiplicity`). -/
theorem lte_odd_prime_sub {p n : ℕ} {a b : ℤ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hn : 1 ≤ n) (hab : a ≠ b) (hdvd : (p : ℤ) ∣ a - b) (ha : ¬ (p : ℤ) ∣ a) :
    padicValInt p (a ^ n - b ^ n) = padicValInt p (a - b) + padicValNat p n := by
  have h := Int.emultiplicity_pow_sub_pow hp (hp.odd_of_ne_two hp2) hdvd ha n
  have hsub : emultiplicity (p : ℤ) (a - b) = (padicValInt p (a - b) : ℕ∞) :=
    emultiplicity_eq_padicValInt hp (sub_ne_zero.mpr hab)
  have hn_em : emultiplicity p n = (padicValNat p n : ℕ∞) := by
    rw [Nat.padicValNat_def, multiplicity_eq_emultiplicity_of_ne_one hp.ne_one (by omega)]
  rw [hsub, hn_em, ← Nat.cast_add] at h
  have hne : a ^ n - b ^ n ≠ 0 := fun h0 => by
    rw [h0, emultiplicity_zero_right] at h
    exact ENat.top_ne_natCast _ h
  rw [emultiplicity_eq_padicValInt hp hne] at h
  exact Nat.cast_inj.mp h

/-- **Lifting the Exponent (LTE) for odd primes and odd-exponent `a^n + b^n`**, derived from
`Int.emultiplicity_pow_add_pow` (`Mathlib.NumberTheory.Multiplicity`). -/
theorem lte_odd_prime_add {p n : ℕ} {a b : ℤ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hn : Odd n) (hab : a ≠ -b) (hdvd : (p : ℤ) ∣ a + b) (ha : ¬ (p : ℤ) ∣ a) :
    padicValInt p (a ^ n + b ^ n) = padicValInt p (a + b) + padicValNat p n := by
  have h := Int.emultiplicity_pow_add_pow hp (hp.odd_of_ne_two hp2) hdvd ha hn
  have hadd : emultiplicity (p : ℤ) (a + b) = (padicValInt p (a + b) : ℕ∞) :=
    emultiplicity_eq_padicValInt hp (by omega)
  have hn_pos : n ≠ 0 := (Odd.pos hn).ne'
  have hn_em : emultiplicity p n = (padicValNat p n : ℕ∞) := by
    rw [Nat.padicValNat_def, multiplicity_eq_emultiplicity_of_ne_one hp.ne_one hn_pos]
  rw [hadd, hn_em, ← Nat.cast_add] at h
  have hne : a ^ n + b ^ n ≠ 0 := fun h0 => by
    rw [h0, emultiplicity_zero_right] at h
    exact ENat.top_ne_natCast _ h
  rw [emultiplicity_eq_padicValInt hp hne] at h
  exact Nat.cast_inj.mp h

/-- **Lifting the Exponent (LTE) for `p = 2` and odd exponent `n`**, derived from
`emultiplicity_pow_sub_pow_of_prime` (`Mathlib.NumberTheory.Multiplicity`). -/
theorem lte_two_odd {n : ℕ} {a b : ℤ} (hn : Odd n) (hab : a ≠ b)
    (ha : ¬ (2 : ℤ) ∣ a) (hb : ¬ (2 : ℤ) ∣ b) :
    padicValInt 2 (a ^ n - b ^ n) = padicValInt 2 (a - b) := by
  have h2_not_dvd : ¬ (2 : ℤ) ∣ (n : ℤ) := by
    obtain ⟨k, rfl⟩ := hn
    omega
  have h := emultiplicity_pow_sub_pow_of_prime Int.prime_two (by omega : (2 : ℤ) ∣ a - b) ha
    h2_not_dvd
  rw [emultiplicity_two_eq_padicValInt (sub_ne_zero.mpr hab)] at h
  have hne : a ^ n - b ^ n ≠ 0 := fun h0 => by
    rw [h0, emultiplicity_zero_right] at h
    exact ENat.top_ne_natCast _ h
  rw [emultiplicity_two_eq_padicValInt hne] at h
  exact Nat.cast_inj.mp h

/-- **Lifting the Exponent (LTE) for `p = 2` and even exponent `n ≥ 1`**, derived from
`Int.two_pow_sub_pow` (`Mathlib.NumberTheory.Multiplicity`). -/
theorem lte_two_even {n : ℕ} {a b : ℤ} (hn1 : 1 ≤ n) (hne : Even n)
    (hab : a ≠ b) (hanb : a ≠ -b) (ha : ¬ (2 : ℤ) ∣ a) (hb : ¬ (2 : ℤ) ∣ b) :
    padicValInt 2 (a ^ n - b ^ n) =
      padicValInt 2 (a - b) + padicValInt 2 (a + b) + padicValNat 2 n - 1 := by
  have h := Int.two_pow_sub_pow (by omega : (2 : ℤ) ∣ a - b) ha hne
  have hadd : emultiplicity (2 : ℤ) (a + b) = (padicValInt 2 (a + b) : ℕ∞) :=
    emultiplicity_two_eq_padicValInt (by omega)
  have hsub : emultiplicity (2 : ℤ) (a - b) = (padicValInt 2 (a - b) : ℕ∞) :=
    emultiplicity_two_eq_padicValInt (sub_ne_zero.mpr hab)
  have hn_em : emultiplicity (2 : ℤ) (n : ℤ) = (padicValNat 2 n : ℕ∞) := by
    change emultiplicity ((2 : ℕ) : ℤ) (n : ℤ) = _
    rw [Int.natCast_emultiplicity, Nat.padicValNat_def,
      multiplicity_eq_emultiplicity_of_ne_one (by decide) (by omega)]
  rw [hadd, hsub, hn_em, ← Nat.cast_add, ← Nat.cast_add] at h
  have hne_lhs : a ^ n - b ^ n ≠ 0 := fun h0 => by
    rw [h0, emultiplicity_zero_right, top_add] at h
    exact ENat.top_ne_natCast _ h
  rw [emultiplicity_two_eq_padicValInt hne_lhs, ← Nat.cast_one, ← Nat.cast_add] at h
  have hnat : padicValInt 2 (a ^ n - b ^ n) + 1 =
      padicValInt 2 (a + b) + padicValInt 2 (a - b) + padicValNat 2 n :=
    Nat.cast_inj.mp h
  omega

/-- `p` is a primitive prime divisor of `a ^ n - b ^ n` (intended for `b < a`, since `a ≤ b`
gives `a ^ k - b ^ k = 0` in `ℕ`). -/
@[expose] def IsPrimitivePrimeDivisor (a b n p : ℕ) : Prop :=
  p.Prime ∧ p ∣ a ^ n - b ^ n ∧ ∀ k : ℕ, 1 ≤ k → k < n → ¬ p ∣ a ^ k - b ^ k

/-- `p` is a primitive prime divisor of `a ^ n + b ^ n`. -/
@[expose] def IsAddPrimitivePrimeDivisor (a b n p : ℕ) : Prop :=
  p.Prime ∧ p ∣ a ^ n + b ^ n ∧ ∀ k : ℕ, 1 ≤ k → k < n → ¬ p ∣ a ^ k + b ^ k

/-! #### Pure-`ℕ` Squarefree Möbius Cyclotomic Engine (Zero `Real`, Zero `Complex`) -/

private def phiNum (n a b : ℕ) : ℕ :=
  ∏ T ∈ n.primeFactors.powerset.filter (fun T => Even T.card),
    (a ^ (n / ∏ q ∈ T, q) - b ^ (n / ∏ q ∈ T, q))

private def phiDen (n a b : ℕ) : ℕ :=
  ∏ T ∈ n.primeFactors.powerset.filter (fun T => Odd T.card),
    (a ^ (n / ∏ q ∈ T, q) - b ^ (n / ∏ q ∈ T, q))

private theorem primeFactors_prod_div_pos {m : ℕ} (hm : 0 < m) {T : Finset ℕ}
    (hT : T ⊆ m.primeFactors) : 0 < m / ∏ q ∈ T, q :=
  Nat.div_pos
    (Nat.le_of_dvd hm
      (dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ hT) (Nat.prod_primeFactors_dvd m)))
    (Finset.prod_pos fun _ hq => (Nat.prime_of_mem_primeFactors (hT hq)).pos)

private theorem powerset_even_odd_partition (s : Finset ℕ) :
    s.powerset.filter (fun T => Even T.card) ∪ s.powerset.filter (fun T => Odd T.card) =
      s.powerset ∧
    Disjoint (s.powerset.filter fun T => Even T.card)
      (s.powerset.filter fun T => Odd T.card) := by
  refine ⟨?_, Finset.disjoint_filter.mpr fun _ _ he ho => (Nat.not_odd_iff_even.mpr he) ho⟩
  ext T
  simp only [Finset.mem_union, Finset.mem_filter]
  exact ⟨by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h, fun h =>
    (Nat.even_or_odd T.card).elim (fun he => Or.inl ⟨h, he⟩) (fun ho => Or.inr ⟨h, ho⟩)⟩

private theorem powerset_singleton_filter_parity (p : ℕ) :
    ({p} : Finset ℕ).powerset.filter (fun T => Even T.card) = {∅} ∧
    ({p} : Finset ℕ).powerset.filter (fun T => Odd T.card) = {{p}} := by
  refine ⟨?_, ?_⟩
  · ext T
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_singleton_iff,
      Finset.mem_singleton]
    exact ⟨fun ⟨h, hev⟩ => h.elim id fun hT => by simp [hT] at hev,
      fun hT => ⟨Or.inl hT, by simp [hT]⟩⟩
  · ext T
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_singleton_iff,
      Finset.mem_singleton]
    exact ⟨fun ⟨h, hodd⟩ => h.elim (fun hT => by simp [hT] at hodd) id,
      fun hT => ⟨Or.inr hT, by simp [hT]⟩⟩

private theorem sum_powerset_even_eq_odd_of_toggle {s : Finset ℕ} {q₀ : ℕ} (hq₀ : q₀ ∈ s)
    (f : Finset ℕ → ℕ)
    (hf : ∀ T ∈ s.powerset, f (if q₀ ∈ T then T.erase q₀ else insert q₀ T) = f T) :
    ∑ T ∈ s.powerset.filter (fun T => Even T.card), f T =
      ∑ T ∈ s.powerset.filter (fun T => Odd T.card), f T := by
  let toggle (T : Finset ℕ) : Finset ℕ := if q₀ ∈ T then T.erase q₀ else insert q₀ T
  have hinvol : ∀ T, toggle (toggle T) = T := fun T => by
    dsimp only [toggle]
    by_cases h : q₀ ∈ T <;> simp [h]
  have hsub : ∀ T ∈ s.powerset, toggle T ∈ s.powerset := fun T hT => by
    dsimp only [toggle]
    split_ifs with h
    · exact Finset.mem_powerset.mpr
        (Finset.Subset.trans (Finset.erase_subset _ _) (Finset.mem_powerset.mp hT))
    · exact Finset.mem_powerset.mpr (Finset.insert_subset hq₀ (Finset.mem_powerset.mp hT))
  have hpar : ∀ T, Odd (toggle T).card ↔ Even T.card := fun T => by
    dsimp only [toggle]
    split_ifs with h
    · have h1 : 1 ≤ T.card := Finset.card_pos.mpr ⟨q₀, h⟩
      rw [Finset.card_erase_of_mem h, Nat.odd_iff, Nat.even_iff]; omega
    · rw [Finset.card_insert_of_notMem h, Nat.odd_iff, Nat.even_iff]; omega
  refine Finset.sum_bij (fun T _ => toggle T) ?_ ?_ ?_ ?_
  · intro T hT
    have hT' := Finset.mem_filter.mp hT
    exact Finset.mem_filter.mpr ⟨hsub T hT'.left, (hpar T).mpr hT'.right⟩
  · intro T₁ _ T₂ _ h
    have := congrArg toggle h
    rwa [hinvol, hinvol] at this
  · intro T hT
    have hT' := Finset.mem_filter.mp hT
    refine ⟨toggle T, Finset.mem_filter.mpr ⟨hsub T hT'.left, ?_⟩, hinvol T⟩
    exact (hpar (toggle T)).mp (by rw [hinvol]; exact hT'.right)
  · intro T hT
    exact (hf T (Finset.mem_filter.mp hT).left).symm

private theorem multiplicity_finset_prod {ι : Type*} (p : ℕ) (hp : p.Prime)
    (s : Finset ι) (f : ι → ℕ) (hf : ∀ i ∈ s, f i ≠ 0) :
    multiplicity p (∏ i ∈ s, f i) = ∑ i ∈ s, multiplicity p (f i) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ha0 : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hs0 : ∏ i ∈ s, f i ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Nat.multiplicity_mul ha0 hs0]
    rw [ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private theorem two_pow_le_totient {m : ℕ} (hm : 2 ≤ m) :
    2 ^ (m.primeFactors.card - 1) ≤ m.totient := by
  have hm0 : m ≠ 0 := by omega
  have hfac := Nat.totient_eq_prod_factorization hm0
  rw [Finsupp.prod] at hfac
  have hsupp : m.factorization.support = m.primeFactors := Nat.support_factorization m
  rw [hsupp] at hfac
  rw [hfac]
  have hterm : ∀ p ∈ m.primeFactors,
      (if p = 2 then 1 else 2) ≤ p ^ (m.factorization p - 1) * (p - 1) := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpow1 : 1 ≤ p ^ (m.factorization p - 1) := Nat.one_le_pow _ _ hpp.pos
    split_ifs with hp2
    · subst hp2; simp [hpow1]
    · have hp3 : 3 ≤ p := by have := hpp.two_le; omega
      have : 2 ≤ p - 1 := by omega
      calc 2 = 1 * 2 := (one_mul 2).symm
        _ ≤ p ^ (m.factorization p - 1) * (p - 1) := Nat.mul_le_mul hpow1 this
  have hprod_le : ∏ p ∈ m.primeFactors, (if p = 2 then 1 else 2) ≤
      ∏ p ∈ m.primeFactors, p ^ (m.factorization p - 1) * (p - 1) :=
    Finset.prod_le_prod hterm
  refine le_trans ?_ hprod_le
  by_cases h2 : 2 ∈ m.primeFactors
  · rw [← Finset.mul_prod_erase _ _ h2]
    simp only [↓reduceIte, one_mul]
    have hconst : ∏ p ∈ m.primeFactors.erase 2, (if p = 2 then 1 else 2) =
        ∏ _p ∈ m.primeFactors.erase 2, 2 :=
      Finset.prod_congr rfl fun p hp => by simp [(Finset.mem_erase.mp hp).left]
    rw [hconst, Finset.prod_const, Finset.card_erase_of_mem h2]
  · have hconst : ∏ p ∈ m.primeFactors, (if p = 2 then 1 else 2) =
        ∏ _p ∈ m.primeFactors, 2 :=
      Finset.prod_congr rfl fun p hp => by
        have hne : p ≠ 2 := fun h => h2 (h ▸ hp)
        simp [hne]
    rw [hconst, Finset.prod_const]
    exact Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)

private theorem mobius_sum_totient {m : ℕ} (hm : 1 ≤ m) :
    (∑ T ∈ m.primeFactors.powerset.filter (fun T => Even T.card), m / ∏ q ∈ T, q) =
      m.totient + ∑ T ∈ m.primeFactors.powerset.filter (fun T => Odd T.card), m / ∏ q ∈ T, q := by
  have hm0 : m ≠ 0 := by omega
  have hfac := Nat.totient_eq_prod_factorization hm0
  rw [Finsupp.prod, Nat.support_factorization] at hfac
  -- Prove the signed integer identity: ∑_{T ⊆ m.primeFactors} (-1)^|T| * (m / ∏ T) = m.totient
  have hZ : ∑ T ∈ m.primeFactors.powerset, (-1 : ℤ) ^ T.card * ((m / ∏ q ∈ T, q : ℕ) : ℤ) =
      (m.totient : ℤ) := by
    have hprod_id : ∀ s : Finset ℕ, s ⊆ m.primeFactors →
        (∏ q ∈ s, ((q : ℤ) - 1)) * ((m / ∏ q ∈ s, q : ℕ) : ℤ) =
          ∑ T ∈ s.powerset, (-1 : ℤ) ^ T.card * ((m / ∏ q ∈ T, q : ℕ) : ℤ) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro _
        simp
      | insert q₀ s hq₀ ih =>
        intro hsub
        have hsub_s : s ⊆ m.primeFactors := Finset.Subset.trans (Finset.subset_insert q₀ s) hsub
        have hq₀_mem : q₀ ∈ m.primeFactors := hsub (Finset.mem_insert_self q₀ s)
        have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_mem
        have hq₀_ne : q₀ ≠ 0 := hq₀_p.ne_zero
        have hdiv_all : ∀ U ⊆ insert q₀ s, (∏ q ∈ U, q) ∣ m := fun U hU =>
          dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.Subset.trans hU hsub))
            (Nat.prod_primeFactors_dvd m)
        have hpow_split : (insert q₀ s).powerset =
            s.powerset ∪ s.powerset.image (insert q₀) := Finset.powerset_insert s q₀
        have hpow_disj : Disjoint s.powerset (s.powerset.image (insert q₀)) := by
          rw [Finset.disjoint_left]
          intro T hT1 hT2
          rw [Finset.mem_image] at hT2
          obtain ⟨U, _, rfl⟩ := hT2
          exact hq₀ (Finset.mem_powerset.mp hT1 (Finset.mem_insert_self q₀ U))
        rw [hpow_split, Finset.sum_union hpow_disj]
        rw [Finset.sum_image (fun U₁ hU₁ U₂ hU₂ heq => by
          have h1 : q₀ ∉ U₁ := fun h => hq₀ (Finset.mem_powerset.mp hU₁ h)
          have h2 : q₀ ∉ U₂ := fun h => hq₀ (Finset.mem_powerset.mp hU₂ h)
          have := congrArg (fun X => X.erase q₀) heq
          simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this)]
        rw [← ih hsub_s, Finset.prod_insert hq₀]
        have hq_div_U : ∀ U ∈ s.powerset,
            q₀ * (m / ∏ q ∈ insert q₀ U, q) = m / ∏ q ∈ U, q := by
          intro U hU
          have hUnot : q₀ ∉ U := fun h => hq₀ (Finset.mem_powerset.mp hU h)
          rw [Finset.prod_insert hUnot]
          have hdvd : (q₀ * ∏ q ∈ U, q) ∣ m := by
            have := hdiv_all (insert q₀ U)
              (Finset.insert_subset_insert q₀ (Finset.mem_powerset.mp hU))
            rwa [Finset.prod_insert hUnot] at this
          have hprod_pos : 0 < ∏ q ∈ U, q := Finset.prod_pos fun q hq =>
            (Nat.prime_of_mem_primeFactors (hsub_s (Finset.mem_powerset.mp hU hq))).pos
          have hmul : (q₀ * ∏ q ∈ U, q) * (m / (q₀ * ∏ q ∈ U, q)) = m := Nat.mul_div_cancel' hdvd
          have hmul2 : (∏ q ∈ U, q) * (m / ∏ q ∈ U, q) = m :=
            Nat.mul_div_cancel' (dvd_trans (dvd_mul_left _ q₀) hdvd)
          apply Nat.eq_of_mul_eq_mul_left hprod_pos
          calc (∏ q ∈ U, q) * (q₀ * (m / (q₀ * ∏ q ∈ U, q)))
              = (q₀ * ∏ q ∈ U, q) * (m / (q₀ * ∏ q ∈ U, q)) := by ring
            _ = m := hmul
            _ = (∏ q ∈ U, q) * (m / ∏ q ∈ U, q) := hmul2.symm
        have hsum_ins : (q₀ : ℤ) * ∑ U ∈ s.powerset,
            (-1 : ℤ) ^ (insert q₀ U).card * ((m / ∏ q ∈ insert q₀ U, q : ℕ) : ℤ) =
            -(∑ U ∈ s.powerset, (-1 : ℤ) ^ U.card * ((m / ∏ q ∈ U, q : ℕ) : ℤ)) := by
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun U hU => ?_
          have hUnot : q₀ ∉ U := fun h => hq₀ (Finset.mem_powerset.mp hU h)
          rw [Finset.card_insert_of_notMem hUnot, pow_succ]
          have hqZ : (q₀ : ℤ) * ((m / ∏ q ∈ insert q₀ U, q : ℕ) : ℤ) =
              ((m / ∏ q ∈ U, q : ℕ) : ℤ) := by exact_mod_cast hq_div_U U hU
          calc (q₀ : ℤ) * ((-1 : ℤ) ^ U.card * (-1 : ℤ) * ((m / ∏ q ∈ insert q₀ U, q : ℕ) : ℤ))
              = -((-1 : ℤ) ^ U.card * ((q₀ : ℤ) * ((m / ∏ q ∈ insert q₀ U, q : ℕ) : ℤ))) := by ring
            _ = -((-1 : ℤ) ^ U.card * ((m / ∏ q ∈ U, q : ℕ) : ℤ)) := by rw [hqZ]
        have hqZ_s : (q₀ : ℤ) * ((m / ∏ q ∈ insert q₀ s, q : ℕ) : ℤ) =
            ((m / ∏ q ∈ s, q : ℕ) : ℤ) := by
          exact_mod_cast hq_div_U s (Finset.mem_powerset.mpr Finset.Subset.rfl)
        apply mul_left_cancel₀ (Int.natCast_ne_zero.mpr hq₀_ne)
        rw [mul_add, hsum_ins, ← ih hsub_s]
        have hre : (q₀ : ℤ) * (((q₀ : ℤ) - 1) * (∏ x ∈ s, ((x : ℤ) - 1)) *
            ((m / ∏ q ∈ insert q₀ s, q : ℕ) : ℤ)) =
            ((q₀ : ℤ) - 1) * (∏ x ∈ s, ((x : ℤ) - 1)) *
            ((q₀ : ℤ) * ((m / ∏ q ∈ insert q₀ s, q : ℕ) : ℤ)) := by ring
        rw [hre, hqZ_s]
        ring
    rw [← hprod_id m.primeFactors Finset.Subset.rfl, hfac]
    have hm_fac := Nat.prod_factorization_pow_eq_self hm0
    rw [Finsupp.prod, Nat.support_factorization] at hm_fac
    have hdiv_eq : m / ∏ q ∈ m.primeFactors, q =
        ∏ q ∈ m.primeFactors, q ^ (m.factorization q - 1) := by
      have hprod_pos : 0 < ∏ q ∈ m.primeFactors, q :=
        Finset.prod_pos fun q hq => (Nat.prime_of_mem_primeFactors hq).pos
      apply Nat.eq_of_mul_eq_mul_left hprod_pos
      rw [Nat.mul_div_cancel' (Nat.prod_primeFactors_dvd m), ← Finset.prod_mul_distrib]
      conv_lhs => rw [← hm_fac]
      refine Finset.prod_congr rfl fun q hq => ?_
      have hge1 : 1 ≤ m.factorization q := by
        have hq_supp : q ∈ m.factorization.support := by rwa [Nat.support_factorization]
        have hne0 : m.factorization q ≠ 0 := Finsupp.mem_support_iff.mp hq_supp
        omega
      conv_lhs => rw [← Nat.sub_add_cancel hge1, pow_succ, mul_comm]
    rw [hdiv_eq, Nat.cast_prod, Nat.cast_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun q hq => ?_
    have hq1 : 1 ≤ q := (Nat.prime_of_mem_primeFactors hq).pos
    push_cast [Nat.cast_sub hq1]
    ring
  -- Split powerset into S_even and S_odd
  let S_even := m.primeFactors.powerset.filter fun T => Even T.card
  let S_odd := m.primeFactors.powerset.filter fun T => Odd T.card
  obtain ⟨hu, hdisj⟩ := powerset_even_odd_partition m.primeFactors
  rw [← hu, Finset.sum_union hdisj] at hZ
  have hEvenZ : ∑ T ∈ S_even, (-1 : ℤ) ^ T.card * ((m / ∏ q ∈ T, q : ℕ) : ℤ) =
      ((∑ T ∈ S_even, m / ∏ q ∈ T, q : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [Even.neg_one_pow (Finset.mem_filter.mp hT).right, one_mul]
  have hOddZ : ∑ T ∈ S_odd, (-1 : ℤ) ^ T.card * ((m / ∏ q ∈ T, q : ℕ) : ℤ) =
      -((∑ T ∈ S_odd, m / ∏ q ∈ T, q : ℕ) : ℤ) := by
    rw [Nat.cast_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [Odd.neg_one_pow (Finset.mem_filter.mp hT).right, neg_one_mul]
  rw [hEvenZ, hOddZ] at hZ
  dsimp only [S_even, S_odd] at hZ
  omega

private theorem phiNum_gt_maxPrimeFac_mul_phiDen {a b n : ℕ} (hb : 1 ≤ b) (hba : b < a)
    (hn : 3 ≤ n) (hnot6 : (a, b, n) ≠ (2, 1, 6)) :
    let P := n.primeFactors.max' (by
      have hn1 : n ≠ 1 := by omega
      exact ⟨n.minFac, Nat.mem_primeFactors.mpr
        ⟨Nat.minFac_prime hn1, Nat.minFac_dvd n, by omega⟩⟩)
    P * phiDen n a b < phiNum n a b := by
  intro P
  have hP_mem : P ∈ n.primeFactors := Finset.max'_mem _ _
  have hP_prime : P.Prime := Nat.prime_of_mem_primeFactors hP_mem
  have hP_dvd : P ∣ n := Nat.dvd_of_mem_primeFactors hP_mem
  have hP_max : ∀ q ∈ n.primeFactors, q ≤ P := fun q hq => Finset.le_max' _ q hq
  have : Fact P.Prime := ⟨hP_prime⟩
  let r := multiplicity P n
  have hn0 : n ≠ 0 := by omega
  have hr1 : 1 ≤ r := (multiplicity_dvd_iff_le hn0).mp (by simpa using hP_dvd)
  obtain ⟨m, hm_eq⟩ := pow_multiplicity_dvd P n
  have hm1 : 1 ≤ m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    rw [hm0, mul_zero] at hm_eq
    omega
  have hndvd : ¬ P ∣ m := by
    intro hPm
    obtain ⟨m', rfl⟩ := hPm
    have h1 : P ^ (r + 1) ∣ n := ⟨m', by rw [hm_eq, pow_succ]; ring⟩
    have hle : r + 1 ≤ r := (multiplicity_dvd_iff_le hn0).mp h1
    omega
  let A : ℕ := a ^ (P ^ (r - 1))
  let B : ℕ := b ^ (P ^ (r - 1))
  have hB1 : 1 ≤ B := Nat.one_le_pow _ _ (by omega)
  have hBA : B < A := Nat.pow_lt_pow_left hba (pow_ne_zero _ hP_prime.ne_zero)
  -- Reduction: phiNum n a b = phiNum (P * m) A B and phiDen n a b = phiDen (P * m) A B
  have hpf_eq : n.primeFactors = (P * m).primeFactors := by
    rw [hm_eq, Nat.primeFactors_mul (pow_ne_zero r hP_prime.ne_zero) (by omega),
      Nat.primeFactors_mul hP_prime.ne_zero (by omega),
      Nat.primeFactors_pow P (by omega)]
  have hdiv_red : ∀ T ⊆ (P * m).primeFactors,
      n / ∏ q ∈ T, q = P ^ (r - 1) * (P * m / ∏ q ∈ T, q) := by
    intro T hT
    have hdvd : (∏ q ∈ T, q) ∣ P * m :=
      dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ hT) (Nat.prod_primeFactors_dvd _)
    have hprod_pos : 0 < ∏ q ∈ T, q :=
      Finset.prod_pos fun q hq => (Nat.prime_of_mem_primeFactors (hT hq)).pos
    have hnr : n = P ^ (r - 1) * (P * m) := by
      rw [hm_eq]
      have hpr : P ^ r = P ^ (r - 1) * P := by
        conv_lhs => rw [← Nat.sub_add_cancel hr1, pow_succ]
      rw [hpr, mul_assoc]
    have h1 : (∏ q ∈ T, q) * (n / ∏ q ∈ T, q) = n :=
      Nat.mul_div_cancel' (by rw [hnr]; exact dvd_mul_of_dvd_right hdvd _)
    have h2 : (∏ q ∈ T, q) * (P * m / ∏ q ∈ T, q) = P * m := Nat.mul_div_cancel' hdvd
    apply Nat.eq_of_mul_eq_mul_left hprod_pos
    calc (∏ q ∈ T, q) * (n / ∏ q ∈ T, q) = P ^ (r - 1) * (P * m) := h1.trans hnr
      _ = P ^ (r - 1) * ((∏ q ∈ T, q) * (P * m / ∏ q ∈ T, q)) := by rw [h2]
      _ = (∏ q ∈ T, q) * (P ^ (r - 1) * (P * m / ∏ q ∈ T, q)) := by ring
  have hnum_red : phiNum n a b = phiNum (P * m) A B := by
    unfold phiNum
    rw [hpf_eq]
    refine Finset.prod_congr rfl fun T hT => ?_
    rw [hdiv_red T (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).left), pow_mul, pow_mul]
  have hden_red : phiDen n a b = phiDen (P * m) A B := by
    unfold phiDen
    rw [hpf_eq]
    refine Finset.prod_congr rfl fun T hT => ?_
    rw [hdiv_red T (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).left), pow_mul, pow_mul]
  rw [hnum_red, hden_red]
  by_cases hm_one : m = 1
  · subst hm_one
    rw [mul_one]
    have hpfP : P.primeFactors = {P} := hP_prime.primeFactors
    have hnumP : phiNum P A B = A ^ P - B ^ P := by
      unfold phiNum
      rw [hpfP, (powerset_singleton_filter_parity P).left, Finset.prod_singleton]
      simp
    have hdenP : phiDen P A B = A - B := by
      unfold phiDen
      rw [hpfP, (powerset_singleton_filter_parity P).right, Finset.prod_singleton]
      simp [Nat.div_self hP_prime.pos]
    rw [hnumP, hdenP]
    have hsumZ : ((A ^ P - B ^ P : ℕ) : ℤ) =
        ((A - B : ℕ) : ℤ) * ∑ i ∈ Finset.range P, (A : ℤ) ^ i * (B : ℤ) ^ (P - 1 - i) := by
      rw [Nat.cast_sub (Nat.pow_le_pow_left hBA.le P), Nat.cast_pow, Nat.cast_pow,
        Nat.cast_sub hBA.le, mul_comm]
      exact (geom_sum₂_mul (A : ℤ) (B : ℤ) P).symm
    suffices hsum_gt : (P : ℤ) < ∑ i ∈ Finset.range P, (A : ℤ) ^ i * (B : ℤ) ^ (P - 1 - i) by
      have hAB_pos : (0 : ℤ) < ((A - B : ℕ) : ℤ) := by omega
      have hmulZ : (P : ℤ) * ((A - B : ℕ) : ℤ) < ((A ^ P - B ^ P : ℕ) : ℤ) := by
        rw [hsumZ, mul_comm ((A - B : ℕ) : ℤ)]
        exact mul_lt_mul_of_pos_right hsum_gt hAB_pos
      exact_mod_cast hmulZ
    by_cases hP2 : P = 2
    · rw [hP2]
      have hr2 : 2 ≤ r := by
        by_contra hlt
        have hr_eq : r = 1 := by omega
        have hm_eq' : n = P ^ r * 1 := hm_eq
        rw [hP2, hr_eq, pow_one, mul_one] at hm_eq'
        omega
      have hA4 : 4 ≤ A := by
        have h2a : 2 ≤ a := by omega
        have hexp : 2 ≤ 2 ^ (r - 1) := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by decide) (by omega)
        dsimp only [A]
        rw [hP2]
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (2 ^ (r - 1)) := Nat.pow_le_pow_right (by decide) hexp
          _ ≤ a ^ (2 ^ (r - 1)) := Nat.pow_le_pow_left h2a _
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp only [pow_zero, pow_one, one_mul, mul_one, Nat.reduceSub, Nat.sub_self]
      omega
    · have hP3 : 3 ≤ P := by have := hP_prime.two_le; omega
      have hA2 : 2 ≤ A := by omega
      have hsum_ge : (∑ i ∈ Finset.range P, (2 : ℤ) ^ i) ≤
          ∑ i ∈ Finset.range P, (A : ℤ) ^ i * (B : ℤ) ^ (P - 1 - i) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h1 : (2 : ℤ) ^ i ≤ (A : ℤ) ^ i := by exact_mod_cast Nat.pow_le_pow_left hA2 i
        have h2 : (1 : ℤ) ≤ (B : ℤ) ^ (P - 1 - i) := by
          exact_mod_cast Nat.one_le_pow (P - 1 - i) B (by omega)
        nlinarith [pow_nonneg (by norm_num : (0 : ℤ) ≤ 2) i]
      have hgeom : ∀ k : ℕ, 3 ≤ k → (k : ℤ) < ∑ i ∈ Finset.range k, (2 : ℤ) ^ i := by
        intro k hk
        induction k with
        | zero => omega
        | succ k ih =>
          by_cases hk3 : k = 2
          · subst hk3; norm_num [Finset.sum_range_succ]
          · have hk3' : 3 ≤ k := by omega
            rw [Finset.sum_range_succ]
            have h2k : (2 : ℤ) ≤ (2 : ℤ) ^ k := by
              have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
              exact_mod_cast this
            push_cast
            linarith [ih hk3']
      exact lt_of_lt_of_le (hgeom P hP3) hsum_ge
  · have hm2 : 2 ≤ m := by omega
    have hP3 : 3 ≤ P := by
      have hqn : m.minFac ∈ n.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega),
          dvd_trans (Nat.minFac_dvd m) ⟨P ^ r, by rw [hm_eq, mul_comm]⟩, hn0⟩
      have hle := hP_max m.minFac hqn
      have hne : m.minFac ≠ P := fun h => hndvd (h ▸ Nat.minFac_dvd m)
      have h2le := (Nat.minFac_prime (by omega : m ≠ 1)).two_le
      omega
    let primes := m.primeFactors
    let S_even := primes.powerset.filter fun T => Even T.card
    let S_odd := primes.powerset.filter fun T => Odd T.card
    let dT (T : Finset ℕ) : ℕ := m / (∏ q ∈ T, q)
    have hP_not_m : P ∉ primes := fun h => hndvd (Nat.dvd_of_mem_primeFactors h)
    have hpf_Pm : (P * m).primeFactors = insert P primes := by
      rw [Nat.primeFactors_mul hP_prime.ne_zero (by omega), hP_prime.primeFactors,
        Finset.singleton_union]
    have hdT_pos : ∀ T ∈ primes.powerset, 1 ≤ dT T := fun T hT =>
      primeFactors_prod_div_pos (by omega) (Finset.mem_powerset.mp hT)
    have hdiv_noP : ∀ T ∈ primes.powerset, (P * m) / ∏ q ∈ T, q = P * dT T := by
      intro T hT
      have hsub : T ⊆ primes := Finset.mem_powerset.mp hT
      have hdvd : (∏ q ∈ T, q) ∣ m :=
        dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ hsub) (Nat.prod_primeFactors_dvd m)
      exact Nat.mul_div_assoc P hdvd
    have hdiv_withP : ∀ T ∈ primes.powerset, (P * m) / ∏ q ∈ insert P T, q = dT T := by
      intro T hT
      have hnotP : P ∉ T := fun h => hP_not_m (Finset.mem_powerset.mp hT h)
      rw [Finset.prod_insert hnotP, Nat.mul_div_mul_left _ _ hP_prime.pos]
    -- Split phiNum (P * m) and phiDen (P * m) on P ∉ T vs P ∈ T
    have hprod_split : ∀ (Pred Qred : Finset ℕ → Prop)
        [DecidablePred Pred] [DecidablePred Qred],
        (∀ U ∈ primes.powerset, Pred (insert P U) ↔ Qred U) →
        ∏ T ∈ (P * m).primeFactors.powerset.filter Pred,
          (A ^ (P * m / ∏ q ∈ T, q) - B ^ (P * m / ∏ q ∈ T, q)) =
        (∏ T ∈ primes.powerset.filter Pred, (A ^ (P * dT T) - B ^ (P * dT T))) *
        (∏ T ∈ primes.powerset.filter Qred, (A ^ dT T - B ^ dT T)) := by
      intro Pred Qred _ _ hflip
      rw [hpf_Pm, Finset.powerset_insert]
      have hfilt : (primes.powerset ∪ primes.powerset.image (insert P)).filter Pred =
          primes.powerset.filter Pred ∪ (primes.powerset.filter Qred).image (insert P) := by
        ext T
        simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image]
        exact ⟨by
          rintro ⟨hT | ⟨U, hU, rfl⟩, hP⟩
          · exact Or.inl ⟨hT, hP⟩
          · exact Or.inr ⟨U, ⟨hU, (hflip U hU).mp hP⟩, rfl⟩, by
          rintro (⟨hT, hP⟩ | ⟨U, ⟨hU, hQ⟩, rfl⟩)
          · exact ⟨Or.inl hT, hP⟩
          · exact ⟨Or.inr ⟨U, hU, rfl⟩, (hflip U hU).mpr hQ⟩⟩
      have hdisj : Disjoint (primes.powerset.filter Pred)
          ((primes.powerset.filter Qred).image (insert P)) := by
        rw [Finset.disjoint_left]
        intro T hT1 hT2
        obtain ⟨U, _, rfl⟩ := Finset.mem_image.mp hT2
        exact hP_not_m (Finset.mem_powerset.mp (Finset.mem_filter.mp hT1).left
          (Finset.mem_insert_self P U))
      rw [hfilt, Finset.prod_union hdisj, Finset.prod_image (fun U₁ hU₁ U₂ hU₂ heq => by
        have h1 : P ∉ U₁ := fun h =>
          hP_not_m (Finset.mem_powerset.mp (Finset.mem_filter.mp hU₁).left h)
        have h2 : P ∉ U₂ := fun h =>
          hP_not_m (Finset.mem_powerset.mp (Finset.mem_filter.mp hU₂).left h)
        have := congrArg (fun X => X.erase P) heq
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this)]
      congr 1
      · exact Finset.prod_congr rfl fun T hT => by rw [hdiv_noP T (Finset.mem_filter.mp hT).left]
      · exact Finset.prod_congr rfl fun T hT => by rw [hdiv_withP T (Finset.mem_filter.mp hT).left]
    have hnum_split : phiNum (P * m) A B =
        (∏ T ∈ S_even, (A ^ (P * dT T) - B ^ (P * dT T))) *
        (∏ T ∈ S_odd, (A ^ dT T - B ^ dT T)) :=
      hprod_split _ _ fun U hU => by
        have hnotP : P ∉ U := fun h => hP_not_m (Finset.mem_powerset.mp hU h)
        rw [Finset.card_insert_of_notMem hnotP, Nat.even_iff, Nat.odd_iff]; omega
    have hden_split : phiDen (P * m) A B =
        (∏ T ∈ S_odd, (A ^ (P * dT T) - B ^ (P * dT T))) *
        (∏ T ∈ S_even, (A ^ dT T - B ^ dT T)) :=
      hprod_split _ _ fun U hU => by
        have hnotP : P ∉ U := fun h => hP_not_m (Finset.mem_powerset.mp hU h)
        rw [Finset.card_insert_of_notMem hnotP, Nat.odd_iff, Nat.even_iff]; omega
    rw [hnum_split, hden_split]
    -- Pure-ℕ inequalities on S_even and S_odd
    have hdiff_pos : ∀ k : ℕ, 1 ≤ k → 0 < A ^ k - B ^ k := fun k hk =>
      Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hBA (by omega))
    have hS_even_ne : S_even.Nonempty :=
      ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by simp⟩⟩
    have hS_even_gt : A ^ ((P - 1) * ∑ T ∈ S_even, dT T) *
        (∏ T ∈ S_even, (A ^ dT T - B ^ dT T)) <
        ∏ T ∈ S_even, (A ^ (P * dT T) - B ^ (P * dT T)) := by
      rw [Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
      have hterm_lt : ∀ T ∈ S_even,
          A ^ ((P - 1) * dT T) * (A ^ dT T - B ^ dT T) < A ^ (P * dT T) - B ^ (P * dT T) := by
        intro T hT
        have hd1 := hdT_pos T (Finset.mem_filter.mp hT).left
        have hexp : (P - 1) * dT T + dT T = P * dT T := by
          have : (P - 1) + 1 = P := by omega
          calc (P - 1) * dT T + dT T = ((P - 1) + 1) * dT T := by ring
            _ = P * dT T := by rw [this]
        have hlt1 : B ^ ((P - 1) * dT T) < A ^ ((P - 1) * dT T) :=
          Nat.pow_lt_pow_left hBA (mul_pos (by omega) hd1).ne'
        have hle2 : B ^ dT T ≤ A ^ dT T := Nat.pow_le_pow_left hBA.le _
        have hBpos : 0 < B ^ dT T := Nat.pow_pos hB1
        have h1 : A ^ ((P - 1) * dT T) * (A ^ dT T - B ^ dT T) +
            A ^ ((P - 1) * dT T) * B ^ dT T = A ^ (P * dT T) := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hle2, ← pow_add, hexp]
        have h2 : B ^ ((P - 1) * dT T) * B ^ dT T = B ^ (P * dT T) := by rw [← pow_add, hexp]
        have h3 : B ^ (P * dT T) < A ^ ((P - 1) * dT T) * B ^ dT T := by
          rw [← h2]; exact Nat.mul_lt_mul_of_pos_right hlt1 hBpos
        omega
      have h0_mem : ∅ ∈ S_even :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by simp⟩
      rw [← Finset.mul_prod_erase _ _ h0_mem, ← Finset.mul_prod_erase _ _ h0_mem]
      have hlt0 := hterm_lt ∅ h0_mem
      have hle_rest : ∏ T ∈ S_even.erase ∅, A ^ ((P - 1) * dT T) * (A ^ dT T - B ^ dT T) ≤
          ∏ T ∈ S_even.erase ∅, (A ^ (P * dT T) - B ^ (P * dT T)) :=
        Finset.prod_le_prod fun T hT => (hterm_lt T (Finset.mem_erase.mp hT).right).le
      have hpos_rest : 0 < ∏ T ∈ S_even.erase ∅, (A ^ (P * dT T) - B ^ (P * dT T)) :=
        Finset.prod_pos fun T hT => hdiff_pos _ (mul_pos hP_prime.pos
          (hdT_pos T (Finset.mem_filter.mp (Finset.mem_erase.mp hT).right).left))
      calc (A ^ ((P - 1) * dT ∅) * (A ^ dT ∅ - B ^ dT ∅)) *
            ∏ T ∈ S_even.erase ∅, A ^ ((P - 1) * dT T) * (A ^ dT T - B ^ dT T)
          ≤ (A ^ ((P - 1) * dT ∅) * (A ^ dT ∅ - B ^ dT ∅)) *
            ∏ T ∈ S_even.erase ∅, (A ^ (P * dT T) - B ^ (P * dT T)) :=
            Nat.mul_le_mul_left _ hle_rest
        _ < (A ^ (P * dT ∅) - B ^ (P * dT ∅)) *
            ∏ T ∈ S_even.erase ∅, (A ^ (P * dT T) - B ^ (P * dT T)) :=
            Nat.mul_lt_mul_of_pos_right hlt0 hpos_rest
    have hS_odd_card : S_odd.card = 2 ^ (primes.card - 1) := by
      have hw1 : 1 ≤ primes.card := Finset.card_pos.mpr
        ⟨m.minFac, Nat.mem_primeFactors.mpr
          ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd m, by omega⟩⟩
      let q₀ := primes.min' (Finset.card_pos.mp hw1)
      have hq₀ : q₀ ∈ primes := Finset.min'_mem _ _
      have hbij : S_even.card = S_odd.card := by
        simpa [S_even, S_odd] using
          sum_powerset_even_eq_odd_of_toggle hq₀ (fun _ => 1) (fun _ _ => rfl)
      obtain ⟨hu, hdisj⟩ := powerset_even_odd_partition primes
      have htot : S_even.card + S_odd.card = 2 ^ primes.card := by
        rw [← Finset.card_union_of_disjoint hdisj, hu, Finset.card_powerset]
      have hpow : 2 ^ primes.card = 2 * 2 ^ (primes.card - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hw1, pow_succ, mul_comm]
      omega
    have hS_odd_lo : A ^ (∑ T ∈ S_odd, dT T) ≤
        A ^ S_odd.card * ∏ T ∈ S_odd, (A ^ dT T - B ^ dT T) := by
      rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod fun T hT => ?_
      have hd1 := hdT_pos T (Finset.mem_filter.mp hT).left
      have hBd : B ^ dT T ≤ (A - 1) * A ^ (dT T - 1) := by
        have hstep : ∀ k : ℕ, 1 ≤ k → B ^ k ≤ (A - 1) * A ^ (k - 1) := by
          intro k hk
          induction k with
          | zero => omega
          | succ k ih =>
            by_cases hk0 : k = 0
            · subst hk0; simp; omega
            · have hk1 : 1 ≤ k := by omega
              have h1 := ih hk1
              have hexp : A ^ k = A ^ (k - 1) * A := by
                conv_lhs => rw [← Nat.sub_add_cancel hk1, pow_succ]
              rw [pow_succ, Nat.add_sub_cancel, hexp, ← mul_assoc]
              exact Nat.mul_le_mul h1 hBA.le
        exact hstep (dT T) hd1
      have hAk : A ^ dT T = A * A ^ (dT T - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hd1, pow_succ, mul_comm]
      have hA_mul : A * B ^ dT T ≤ (A - 1) * A ^ dT T := by
        calc A * B ^ dT T ≤ A * ((A - 1) * A ^ (dT T - 1)) := Nat.mul_le_mul_left A hBd
          _ = (A - 1) * (A * A ^ (dT T - 1)) := by ring
          _ = (A - 1) * A ^ dT T := by rw [← hAk]
      have hsub_id : (A - 1) * A ^ dT T + A ^ dT T = A * A ^ dT T := by
        have : (A - 1) + 1 = A := by omega
        calc (A - 1) * A ^ dT T + A ^ dT T = ((A - 1) + 1) * A ^ dT T := by ring
          _ = A * A ^ dT T := by rw [this]
      rw [Nat.mul_sub_left_distrib]
      omega
    have hS_odd_hi : ∏ T ∈ S_odd, (A ^ (P * dT T) - B ^ (P * dT T)) ≤
        A ^ (∑ T ∈ S_odd, P * dT T) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_le_prod fun T _ => Nat.sub_le _ _
    let E := (P - 1) * m.totient - 2 ^ (primes.card - 1)
    have htot_sum := mobius_sum_totient (by omega : 1 ≤ m)
    have hpow_le_tot : 2 ^ (primes.card - 1) ≤ (P - 1) * m.totient :=
      le_trans (two_pow_le_totient hm2) (Nat.le_mul_of_pos_left _ (by omega))
    have hexp_bal : E + S_odd.card + ∑ T ∈ S_odd, P * dT T =
        (P - 1) * (∑ T ∈ S_even, dT T) + ∑ T ∈ S_odd, dT T := by
      have h1 : ∑ T ∈ S_odd, P * dT T = P * ∑ T ∈ S_odd, dT T := (Finset.mul_sum _ _ _).symm
      have hP1 : (P - 1) + 1 = P := by omega
      have h2 : P * ∑ T ∈ S_odd, dT T = (P - 1) * ∑ T ∈ S_odd, dT T + ∑ T ∈ S_odd, dT T := by
        calc P * ∑ T ∈ S_odd, dT T = ((P - 1) + 1) * ∑ T ∈ S_odd, dT T := by rw [hP1]
          _ = (P - 1) * ∑ T ∈ S_odd, dT T + ∑ T ∈ S_odd, dT T := by ring
      have h3 : (P - 1) * ∑ T ∈ S_even, dT T =
          (P - 1) * m.totient + (P - 1) * ∑ T ∈ S_odd, dT T := by
        rw [htot_sum, mul_add]
      have h4 : E + S_odd.card = (P - 1) * m.totient := by
        dsimp only [E]; rw [hS_odd_card]; omega
      omega
    have hP_le_AE : P ≤ A ^ E := by
      have hA2 : 2 ≤ A := by omega
      by_cases hP5 : 5 ≤ P
      · have hE_ge : P - 2 ≤ E := by
          have h1 : 2 ^ (primes.card - 1) ≤ m.totient := two_pow_le_totient hm2
          have h2 : 1 ≤ m.totient := Nat.totient_pos.mpr (by omega)
          have h3 : (P - 2) * m.totient + m.totient = (P - 1) * m.totient := by
            have : (P - 2) + 1 = P - 1 := by omega
            calc (P - 2) * m.totient + m.totient = ((P - 2) + 1) * m.totient := by ring
              _ = (P - 1) * m.totient := by rw [this]
          have h4 : P - 2 ≤ (P - 2) * m.totient := Nat.le_mul_of_pos_right _ h2
          dsimp only [E]; omega
        have h2pow : ∀ k : ℕ, 5 ≤ k → k ≤ 2 ^ (k - 2) := by
          intro k hk
          induction k with
          | zero => omega
          | succ k ih =>
            by_cases hk4 : k = 4
            · subst hk4; decide
            · have hk5 : 5 ≤ k := by omega
              have h1 := ih hk5
              have hexp : k + 1 - 2 = (k - 2) + 1 := by omega
              rw [hexp, pow_succ]
              omega
        calc P ≤ 2 ^ (P - 2) := h2pow P hP5
          _ ≤ 2 ^ E := Nat.pow_le_pow_right (by decide) hE_ge
          _ ≤ A ^ E := Nat.pow_le_pow_left hA2 E
      · have hP_eq3 : P = 3 := by have := hP_prime.eq_two_or_odd; omega
        have hm_primes : primes = {2} := by
          ext q
          simp only [primes, Nat.mem_primeFactors, Finset.mem_singleton]
          constructor
          · rintro ⟨hqP, hqm, _⟩
            have hqn : q ∈ n.primeFactors :=
              Nat.mem_primeFactors.mpr ⟨hqP, dvd_trans hqm ⟨P ^ r, by rw [hm_eq, mul_comm]⟩, hn0⟩
            have hle := hP_max q hqn
            have hne3 : q ≠ 3 := fun h => hndvd (hP_eq3 ▸ h ▸ hqm)
            have h2le := hqP.two_le
            omega
          · rintro rfl
            refine ⟨Nat.prime_two, ?_, by omega⟩
            have hq := Nat.minFac_prime (by omega : m ≠ 1)
            have hqn : m.minFac ∈ n.primeFactors :=
              Nat.mem_primeFactors.mpr ⟨hq,
                dvd_trans (Nat.minFac_dvd m) ⟨P ^ r, by rw [hm_eq, mul_comm]⟩, hn0⟩
            have hle := hP_max m.minFac hqn
            have hne3 : m.minFac ≠ 3 := fun h => hndvd (hP_eq3 ▸ h ▸ Nat.minFac_dvd m)
            have h2le := hq.two_le
            have hm2_eq : m.minFac = 2 := by omega
            exact hm2_eq ▸ Nat.minFac_dvd m
        have hm_two_pow : m = 2 ^ multiplicity 2 m := by
          have h1 := Nat.prod_factorization_pow_eq_self (by omega : m ≠ 0)
          rw [Finsupp.prod, Nat.support_factorization] at h1
          have hm_pf2 : m.primeFactors = {2} := hm_primes
          rw [hm_pf2, Finset.prod_singleton] at h1
          simpa [Nat.factorization_def m Nat.prime_two] using h1.symm
        set s := multiplicity 2 m
        have hs1 : 1 ≤ s := by
          by_contra h0; have : s = 0 := by omega
          rw [this, pow_zero] at hm_two_pow; omega
        have htot_m : m.totient = 2 ^ (s - 1) := by
          rw [hm_two_pow, Nat.totient_prime_pow Nat.prime_two hs1]
          simp
        have hw_eq : primes.card = 1 := by rw [hm_primes, Finset.card_singleton]
        by_cases hs2 : 2 ≤ s
        · have hE3 : 3 ≤ E := by
            dsimp only [E]; rw [hP_eq3, htot_m, hw_eq]
            have : 2 ≤ 2 ^ (s - 1) := by
              calc 2 = 2 ^ 1 := by norm_num
                _ ≤ 2 ^ (s - 1) := Nat.pow_le_pow_right (by decide) (by omega)
            omega
          rw [hP_eq3]
          calc 3 ≤ 2 ^ 3 := by decide
            _ ≤ 2 ^ E := Nat.pow_le_pow_right (by decide) hE3
            _ ≤ A ^ E := Nat.pow_le_pow_left hA2 E
        · have hs_eq1 : s = 1 := by omega
          have hm_eq2 : m = 2 := by rw [hm_two_pow, hs_eq1, pow_one]
          have hE1 : E = 1 := by
            dsimp only [E]; rw [hP_eq3, htot_m, hs_eq1, hw_eq]; norm_num
          rw [hE1, pow_one, hP_eq3]
          by_contra hlt3
          have hA_eq2 : A = 2 := by omega
          have hr_eq1 : r = 1 := by
            by_contra hrne
            have hr2 : 2 ≤ r := by omega
            have h3le : 3 ≤ P ^ (r - 1) := by
              rw [hP_eq3]
              calc 3 = 3 ^ 1 := by norm_num
                _ ≤ 3 ^ (r - 1) := Nat.pow_le_pow_right (by decide) (by omega)
            have h8 : 8 ≤ A := by
              calc 8 = 2 ^ 3 := by norm_num
                _ ≤ 2 ^ (P ^ (r - 1)) := Nat.pow_le_pow_right (by decide) h3le
                _ ≤ a ^ (P ^ (r - 1)) := Nat.pow_le_pow_left (by omega) _
            omega
          have ha2 : a = 2 := by
            dsimp only [A] at hA_eq2; rw [hr_eq1, Nat.sub_self, pow_zero, pow_one] at hA_eq2
            exact hA_eq2
          have hb1 : b = 1 := by omega
          have hm_eq' : n = P ^ r * m := hm_eq
          have hn6 : n = 6 := by rw [hm_eq', hP_eq3, hr_eq1, hm_eq2]; norm_num
          exact hnot6 (by simp [ha2, hb1, hn6])
    -- Final multiplication chain cancelling A ^ S_odd.card
    have hAs_pos : 0 < A ^ S_odd.card := Nat.pow_pos (by omega)
    apply Nat.lt_of_mul_lt_mul_left (a := A ^ S_odd.card)
    calc A ^ S_odd.card * (P * ((∏ T ∈ S_odd, (A ^ (P * dT T) - B ^ (P * dT T))) *
            ∏ T ∈ S_even, (A ^ dT T - B ^ dT T)))
        ≤ A ^ S_odd.card * (A ^ E * (A ^ (∑ T ∈ S_odd, P * dT T) *
            ∏ T ∈ S_even, (A ^ dT T - B ^ dT T))) := by
          refine Nat.mul_le_mul_left _ (Nat.mul_le_mul hP_le_AE (Nat.mul_le_mul_right _ hS_odd_hi))
      _ = A ^ ((P - 1) * ∑ T ∈ S_even, dT T) *
            (∏ T ∈ S_even, (A ^ dT T - B ^ dT T)) * A ^ (∑ T ∈ S_odd, dT T) := by
          have hp1 : A ^ S_odd.card * (A ^ E * A ^ (∑ T ∈ S_odd, P * dT T)) =
              A ^ (E + S_odd.card + ∑ T ∈ S_odd, P * dT T) := by rw [pow_add, pow_add]; ring
          calc A ^ S_odd.card * (A ^ E * (A ^ (∑ T ∈ S_odd, P * dT T) *
                ∏ T ∈ S_even, (A ^ dT T - B ^ dT T)))
              = (A ^ S_odd.card * (A ^ E * A ^ (∑ T ∈ S_odd, P * dT T))) *
                ∏ T ∈ S_even, (A ^ dT T - B ^ dT T) := by ring
            _ = A ^ ((P - 1) * ∑ T ∈ S_even, dT T + ∑ T ∈ S_odd, dT T) *
                ∏ T ∈ S_even, (A ^ dT T - B ^ dT T) := by rw [hp1, hexp_bal]
            _ = A ^ ((P - 1) * ∑ T ∈ S_even, dT T) *
                (∏ T ∈ S_even, (A ^ dT T - B ^ dT T)) * A ^ (∑ T ∈ S_odd, dT T) := by
                rw [pow_add]; ring
      _ < (∏ T ∈ S_even, (A ^ (P * dT T) - B ^ (P * dT T))) * A ^ (∑ T ∈ S_odd, dT T) :=
          Nat.mul_lt_mul_of_pos_right hS_even_gt (Nat.pow_pos (by omega))
      _ ≤ (∏ T ∈ S_even, (A ^ (P * dT T) - B ^ (P * dT T))) *
            (A ^ S_odd.card * ∏ T ∈ S_odd, (A ^ dT T - B ^ dT T)) :=
          Nat.mul_le_mul_left _ hS_odd_lo
      _ = A ^ S_odd.card * ((∏ T ∈ S_even, (A ^ (P * dT T) - B ^ (P * dT T))) *
            ∏ T ∈ S_odd, (A ^ dT T - B ^ dT T)) := by ring

private theorem multiplicity_phiNum_le_of_no_primitive {a b n p : ℕ} (hba : b < a)
    (hcop : Nat.Coprime a b) (hn : 3 ≤ n) (hp : p.Prime)
    (hnoprim : ∀ q : ℕ, ¬ IsPrimitivePrimeDivisor a b n q) :
    let P := n.primeFactors.max' (by
      have hn1 : n ≠ 1 := by omega
      exact ⟨n.minFac, Nat.mem_primeFactors.mpr
        ⟨Nat.minFac_prime hn1, Nat.minFac_dvd n, by omega⟩⟩)
    multiplicity p (phiNum n a b) ≤
      multiplicity p (phiDen n a b) + if p = P then 1 else 0 := by
  intro P
  have : Fact p.Prime := ⟨hp⟩
  let S_even := n.primeFactors.powerset.filter fun T => Even T.card
  let S_odd := n.primeFactors.powerset.filter fun T => Odd T.card
  let dT (T : Finset ℕ) : ℕ := n / (∏ q ∈ T, q)
  have hdT_pos : ∀ T ∈ n.primeFactors.powerset, 1 ≤ dT T := fun T hT =>
    primeFactors_prod_div_pos (by omega) (Finset.mem_powerset.mp hT)
  have hdiff_ne : ∀ T ∈ n.primeFactors.powerset, a ^ dT T - b ^ dT T ≠ 0 := fun T hT => by
    have hd1 := hdT_pos T hT
    exact (Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hba (by omega))).ne'
  rw [phiNum, phiDen,
    multiplicity_finset_prod p hp _ _ (fun T hT => hdiff_ne T (Finset.mem_filter.mp hT).left),
    multiplicity_finset_prod p hp _ _ (fun T hT => hdiff_ne T (Finset.mem_filter.mp hT).left)]
  have hval_int : ∀ k : ℕ, 1 ≤ k →
      multiplicity p (a ^ k - b ^ k) = padicValInt p ((a : ℤ) ^ k - (b : ℤ) ^ k) := by
    intro k _
    have hle : b ^ k ≤ a ^ k := Nat.pow_le_pow_left hba.le k
    have hcast : ((a ^ k - b ^ k : ℕ) : ℤ) = (a : ℤ) ^ k - (b : ℤ) ^ k := by
      rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_pow]
    rw [← hcast, padicValInt.of_nat]
  by_cases hpab : p ∣ a ∨ p ∣ b
  · have hzero : ∀ T ∈ n.primeFactors.powerset, multiplicity p (a ^ dT T - b ^ dT T) = 0 := by
      intro T hT
      have hd1 := hdT_pos T hT
      refine multiplicity_eq_zero_of_not_dvd fun hdvd => ?_
      have hle : b ^ dT T ≤ a ^ dT T := Nat.pow_le_pow_left hba.le _
      rcases hpab with hpa | hpb
      · have hpa_pow : p ∣ a ^ dT T := dvd_pow hpa (by omega)
        have hpb_pow : p ∣ b ^ dT T := by
          have : b ^ dT T = a ^ dT T - (a ^ dT T - b ^ dT T) := by omega
          rw [this]; exact Nat.dvd_sub hpa_pow hdvd
        exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpa (hp.dvd_of_dvd_pow hpb_pow))
      · have hpb_pow : p ∣ b ^ dT T := dvd_pow hpb (by omega)
        have hpa_pow : p ∣ a ^ dT T := by
          have : a ^ dT T = (a ^ dT T - b ^ dT T) + b ^ dT T := by omega
          rw [this]; exact dvd_add hdvd hpb_pow
        exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (hp.dvd_of_dvd_pow hpa_pow) hpb)
    have h1 : ∑ T ∈ S_even, multiplicity p (a ^ dT T - b ^ dT T) = 0 :=
      Finset.sum_eq_zero fun T hT => hzero T (Finset.mem_filter.mp hT).left
    rw [h1]; omega
  · push Not at hpab
    have hpa : ¬ p ∣ a := hpab.left
    have hpb : ¬ p ∣ b := hpab.right
    have haZ_ne : (a : ZMod p) ≠ 0 := fun h0 => hpa ((ZMod.natCast_eq_zero_iff a p).mp h0)
    have hbZ_ne : (b : ZMod p) ≠ 0 := fun h0 => hpb ((ZMod.natCast_eq_zero_iff b p).mp h0)
    let u : ZMod p := (a : ZMod p) * (b : ZMod p)⁻¹
    have hu_ne : u ≠ 0 := mul_ne_zero haZ_ne (inv_ne_zero hbZ_ne)
    have hu_pow_iff : ∀ k : ℕ, u ^ k = 1 ↔ p ∣ a ^ k - b ^ k := by
      intro k
      have hle : b ^ k ≤ a ^ k := Nat.pow_le_pow_left hba.le k
      have h1 : p ∣ a ^ k - b ^ k ↔ (a : ZMod p) ^ k = (b : ZMod p) ^ k := by
        rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hle, Nat.cast_pow, Nat.cast_pow, sub_eq_zero]
      rw [h1]
      dsimp only [u]
      rw [mul_pow, inv_pow, mul_inv_eq_one₀ (pow_ne_zero k hbZ_ne)]
    let m₀ := orderOf u
    have hm₀_dvd_p1 : m₀ ∣ p - 1 :=
      orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hu_ne)
    have hm₀_pos : 1 ≤ m₀ :=
      orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr
        ⟨p - 1, by have := hp.two_le; omega, ZMod.pow_card_sub_one_eq_one hu_ne⟩)
    have hdiv_iff_m₀ : ∀ k : ℕ, p ∣ a ^ k - b ^ k ↔ m₀ ∣ k := fun k => by
      rw [← hu_pow_iff k, orderOf_dvd_iff_pow_eq_one]
    by_cases hm₀_dvd_n : m₀ ∣ n
    · have hm₀_lt_n : m₀ < n := by
        have hle := Nat.le_of_dvd (by omega) hm₀_dvd_n
        refine lt_of_le_of_ne hle fun heq => ?_
        apply hnoprim p
        refine ⟨hp, (hdiv_iff_m₀ n).mpr hm₀_dvd_n, fun k hk1 hkn hpk => ?_⟩
        have h1 := (hdiv_iff_m₀ k).mp hpk
        have h2 := Nat.le_of_dvd (by omega) h1
        omega
      obtain ⟨w, hw_eq⟩ := hm₀_dvd_n
      have hw2 : 2 ≤ w := by
        by_contra hlt; have : w = 0 ∨ w = 1 := by omega
        rcases this with rfl | rfl <;> simp at hw_eq <;> omega
      have hm₀_dvd_dT_iff : ∀ T ∈ n.primeFactors.powerset,
          m₀ ∣ dT T ↔ T ⊆ w.primeFactors := by
        intro T hT
        have hsub : T ⊆ n.primeFactors := Finset.mem_powerset.mp hT
        have hprod_dvd : (∏ q ∈ T, q) ∣ n :=
          dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ hsub) (Nat.prod_primeFactors_dvd n)
        have h1 : m₀ ∣ n / ∏ q ∈ T, q ↔ (∏ q ∈ T, q) * m₀ ∣ m₀ * w := by
          rw [Nat.dvd_div_iff_mul_dvd hprod_dvd, hw_eq, mul_comm]
        have h2 : (∏ q ∈ T, q) * m₀ ∣ m₀ * w ↔ (∏ q ∈ T, q) ∣ w := by
          rw [mul_comm (∏ q ∈ T, q) m₀]
          exact Nat.mul_dvd_mul_iff_left (by omega)
        dsimp only [dT]
        rw [h1, h2]
        constructor
        · intro hd q hq
          exact Nat.mem_primeFactors.mpr
            ⟨Nat.prime_of_mem_primeFactors (hsub hq), dvd_trans (Finset.dvd_prod_of_mem _ hq) hd,
              by omega⟩
        · intro hsub_w
          exact dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ hsub_w)
            (Nat.prod_primeFactors_dvd w)
      have hw_sub : w.primeFactors ⊆ n.primeFactors := fun q hq => by
        have hq' := Nat.mem_primeFactors.mp hq
        exact Nat.mem_primeFactors.mpr
          ⟨hq'.left, dvd_trans hq'.right.left ⟨m₀, by rw [hw_eq, mul_comm]⟩, by omega⟩
      let U_even := w.primeFactors.powerset.filter fun T => Even T.card
      let U_odd := w.primeFactors.powerset.filter fun T => Odd T.card
      have hsum_eq : ∀ (Pred : Finset ℕ → Prop) [DecidablePred Pred],
          ∑ T ∈ n.primeFactors.powerset.filter Pred, multiplicity p (a ^ dT T - b ^ dT T) =
            ∑ T ∈ w.primeFactors.powerset.filter Pred, multiplicity p (a ^ dT T - b ^ dT T) := by
        intro Pred _
        symm
        refine Finset.sum_subset (fun T hT => ?_) (fun T hT hTnot => ?_)
        · have h' := Finset.mem_filter.mp hT
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_powerset.mpr (Finset.Subset.trans (Finset.mem_powerset.mp h'.left) hw_sub),
              h'.right⟩
        · have hTpow := (Finset.mem_filter.mp hT).left
          have hnot_sub : ¬ T ⊆ w.primeFactors := fun hs =>
            hTnot (Finset.mem_filter.mpr
              ⟨Finset.mem_powerset.mpr hs, (Finset.mem_filter.mp hT).right⟩)
          have hnot_m₀ : ¬ m₀ ∣ dT T := fun h => hnot_sub ((hm₀_dvd_dT_iff T hTpow).mp h)
          exact multiplicity_eq_zero_of_not_dvd fun h => hnot_m₀ ((hdiv_iff_m₀ _).mp h)
      rw [hsum_eq (fun T => Even T.card), hsum_eq (fun T => Odd T.card)]
      change ∑ T ∈ U_even, multiplicity p (a ^ dT T - b ^ dT T) ≤
        ∑ T ∈ U_odd, multiplicity p (a ^ dT T - b ^ dT T) + if p = P then 1 else 0
      -- Split: either w has a prime factor q ≠ p (exact cancellation) or w = p^r (diff = 1, p = P)
      by_cases hother : ∃ q ∈ w.primeFactors, q ≠ p
      · obtain ⟨q₀, hq₀_w, hq₀_ne⟩ := hother
        have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_w
        let toggle (T : Finset ℕ) : Finset ℕ := if q₀ ∈ T then T.erase q₀ else insert q₀ T
        have hval_pair : ∀ T ∈ w.primeFactors.powerset,
            multiplicity p (a ^ dT (toggle T) - b ^ dT (toggle T)) =
              multiplicity p (a ^ dT T - b ^ dT T) := by
          have hstep_ins : ∀ U ∈ w.primeFactors.powerset, q₀ ∉ U →
              multiplicity p (a ^ dT U - b ^ dT U) =
                multiplicity p (a ^ dT (insert q₀ U) - b ^ dT (insert q₀ U)) := by
            intro U hU hnotq
            have hU_n : U ∈ n.primeFactors.powerset :=
              Finset.mem_powerset.mpr (Finset.Subset.trans (Finset.mem_powerset.mp hU) hw_sub)
            have hqU_w : insert q₀ U ∈ w.primeFactors.powerset :=
              Finset.mem_powerset.mpr (Finset.insert_subset hq₀_w (Finset.mem_powerset.mp hU))
            have hqU_n : insert q₀ U ∈ n.primeFactors.powerset :=
              Finset.mem_powerset.mpr (Finset.Subset.trans (Finset.mem_powerset.mp hqU_w) hw_sub)
            have hd1 := hdT_pos U hU_n
            have hd2 := hdT_pos (insert q₀ U) hqU_n
            have hrel : dT U = q₀ * dT (insert q₀ U) := by
              have hprod_dvd : (∏ q ∈ insert q₀ U, q) ∣ n :=
                dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _
                  (Finset.mem_powerset.mp hqU_n)) (Nat.prod_primeFactors_dvd n)
              have hprod_pos : 0 < ∏ q ∈ U, q := Finset.prod_pos fun q hq =>
                (Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hU_n hq)).pos
              rw [Finset.prod_insert hnotq] at hprod_dvd
              have h1 := Nat.mul_div_cancel' hprod_dvd
              have h2 := Nat.mul_div_cancel' (dvd_trans (dvd_mul_left _ q₀) hprod_dvd)
              apply Nat.eq_of_mul_eq_mul_left hprod_pos
              dsimp only [dT]
              rw [Finset.prod_insert hnotq]
              calc (∏ q ∈ U, q) * (n / ∏ q ∈ U, q) = n := h2
                _ = (q₀ * ∏ q ∈ U, q) * (n / (q₀ * ∏ q ∈ U, q)) := h1.symm
                _ = (∏ q ∈ U, q) * (q₀ * (n / (q₀ * ∏ q ∈ U, q))) := by ring
            have hm₀_d2 : m₀ ∣ dT (insert q₀ U) := (hm₀_dvd_dT_iff _ hqU_n).mpr
              (Finset.mem_powerset.mp hqU_w)
            have hp_dvd_d2 : (p : ℤ) ∣ (a : ℤ) ^ dT (insert q₀ U) - (b : ℤ) ^ dT (insert q₀ U) := by
              have hnat : p ∣ a ^ dT (insert q₀ U) - b ^ dT (insert q₀ U) :=
                (hdiv_iff_m₀ _).mpr hm₀_d2
              have hle : b ^ dT (insert q₀ U) ≤ a ^ dT (insert q₀ U) := Nat.pow_le_pow_left hba.le _
              have hcast : ((a ^ dT (insert q₀ U) - b ^ dT (insert q₀ U) : ℕ) : ℤ) =
                  (a : ℤ) ^ dT (insert q₀ U) - (b : ℤ) ^ dT (insert q₀ U) := by
                rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_pow]
              exact hcast ▸ Int.natCast_dvd_natCast.mpr hnat
            rw [hval_int _ hd1, hval_int _ hd2, hrel, mul_comm q₀, pow_mul, pow_mul]
            have hnot_dvd_q0 : ¬ p ∣ q₀ := fun h =>
              hq₀_ne ((Nat.prime_dvd_prime_iff_eq hp hq₀_p).mp h).symm
            have hna_d2 : ¬ (p : ℤ) ∣ (a : ℤ) ^ dT (insert q₀ U) := fun h =>
              hpa (Int.natCast_dvd_natCast.mp ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow h))
            have hab_d2 : (a : ℤ) ^ dT (insert q₀ U) - (b : ℤ) ^ dT (insert q₀ U) ≠ 0 := by
              have : b ^ dT (insert q₀ U) < a ^ dT (insert q₀ U) :=
                Nat.pow_lt_pow_left hba (by omega)
              have : (b : ℤ) ^ dT (insert q₀ U) < (a : ℤ) ^ dT (insert q₀ U) := by
                exact_mod_cast this
              omega
            have hem := emultiplicity_pow_sub_pow_of_prime (Nat.prime_iff_prime_int.mp hp)
              hp_dvd_d2 hna_d2 (n := q₀) (by exact_mod_cast hnot_dvd_q0)
            rw [emultiplicity_eq_padicValInt hp hab_d2] at hem
            have hne_lhs : ((a : ℤ) ^ dT (insert q₀ U)) ^ q₀ -
                ((b : ℤ) ^ dT (insert q₀ U)) ^ q₀ ≠ 0 := fun h0 => by simp [h0] at hem
            rw [emultiplicity_eq_padicValInt hp hne_lhs] at hem
            exact Nat.cast_inj.mp hem
          intro T hT
          dsimp only [toggle]
          by_cases hq : q₀ ∈ T
          · simp only [hq, ↓reduceIte]
            have hTer : T.erase q₀ ∈ w.primeFactors.powerset :=
              Finset.mem_powerset.mpr (Finset.Subset.trans (Finset.erase_subset _ _)
                (Finset.mem_powerset.mp hT))
            have h1 := hstep_ins (T.erase q₀) hTer (Finset.notMem_erase q₀ T)
            rw [Finset.insert_erase hq] at h1
            exact h1
          · simp only [hq, ↓reduceIte]
            exact (hstep_ins T hT hq).symm
        have heq_sums : ∑ T ∈ U_even, multiplicity p (a ^ dT T - b ^ dT T) =
            ∑ T ∈ U_odd, multiplicity p (a ^ dT T - b ^ dT T) :=
          sum_powerset_even_eq_odd_of_toggle hq₀_w
            (fun T => multiplicity p (a ^ dT T - b ^ dT T)) hval_pair
        omega
      · push Not at hother
        have hw_pf : w.primeFactors = {p} := by
          ext q
          simp only [Finset.mem_singleton]
          constructor
          · exact hother q
          · rintro rfl
            have hq_mem : w.minFac ∈ w.primeFactors :=
              Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd w, by omega⟩
            rwa [hother w.minFac hq_mem] at hq_mem
        have hw_pow : w = p ^ multiplicity p w := by
          have h1 := Nat.prod_factorization_pow_eq_self (by omega : w ≠ 0)
          rw [Finsupp.prod, Nat.support_factorization, hw_pf, Finset.prod_singleton] at h1
          simpa [Nat.factorization_def w hp] using h1.symm
        set r := multiplicity p w
        have hr1 : 1 ≤ r := by
          by_contra h0; have : r = 0 := by omega
          rw [this, pow_zero] at hw_pow; omega
        have hp_eq_P : p = P := by
          have hp_mem_n : p ∈ n.primeFactors := hw_sub (hw_pf ▸ Finset.mem_singleton_self p)
          apply le_antisymm (Finset.le_max' _ p hp_mem_n)
          refine Finset.max'_le _ _ _ fun q hq => ?_
          have hq_p := Nat.prime_of_mem_primeFactors hq
          have hq_dvd : q ∣ m₀ * w := hw_eq ▸ Nat.dvd_of_mem_primeFactors hq
          rcases hq_p.dvd_mul.mp hq_dvd with hqm | hqw
          · have hle := Nat.le_of_dvd (by have := hp.two_le; omega) (dvd_trans hqm hm₀_dvd_p1)
            omega
          · have hq_in : q ∈ w.primeFactors := Nat.mem_primeFactors.mpr ⟨hq_p, hqw, by omega⟩
            rw [hw_pf, Finset.mem_singleton] at hq_in
            omega
        have hUe : U_even = {∅} := by
          dsimp only [U_even]; rw [hw_pf]; exact (powerset_singleton_filter_parity p).left
        have hUo : U_odd = {{p}} := by
          dsimp only [U_odd]; rw [hw_pf]; exact (powerset_singleton_filter_parity p).right
        rw [hUe, hUo, Finset.sum_singleton, Finset.sum_singleton, ite_eq_left hp_eq_P]
        have hd_empty : dT ∅ = m₀ * p ^ r := by
          dsimp only [dT]
          rw [Finset.prod_empty, Nat.div_one, hw_eq, hw_pow]
        have hd_p : dT {p} = m₀ * p ^ (r - 1) := by
          dsimp only [dT]
          rw [Finset.prod_singleton, hw_eq, hw_pow]
          have hpr : p ^ r = p ^ (r - 1) * p := by
            conv_lhs => rw [← Nat.sub_add_cancel hr1, pow_succ]
          rw [hpr, ← mul_assoc, Nat.mul_div_cancel _ hp.pos]
        rw [hd_empty, hd_p]
        by_cases hp2 : p = 2
        · subst hp2
          have hm₀_1 : m₀ = 1 := by
            have := Nat.le_of_dvd (by decide) hm₀_dvd_p1
            omega
          rw [hm₀_1, one_mul, one_mul]
          have hr2 : 2 ≤ r := by
            by_contra hlt; have : r = 1 := by omega
            rw [hm₀_1, hw_pow, this, one_mul, pow_one] at hw_eq; omega
          have hev_r : Even (2 ^ r) := ⟨2 ^ (r - 1), by
            conv_lhs => rw [← Nat.sub_add_cancel hr1, pow_succ, mul_comm]
            ring⟩
          have hev_r1 : Even (2 ^ (r - 1)) := ⟨2 ^ (r - 2), by
            have h1 : 1 ≤ r - 1 := by omega
            have h2 : r - 1 - 1 = r - 2 := by omega
            conv_lhs => rw [← Nat.sub_add_cancel h1, h2, pow_succ, mul_comm]
            ring⟩
          have h2sub : 2 ∣ a - b := by omega
          have h1 := Nat.multiplicity_pow_two_sub_pow hba h2sub hpa
            (pow_ne_zero _ (by decide)) hev_r
          have h2 := Nat.multiplicity_pow_two_sub_pow hba h2sub hpa
            (pow_ne_zero _ (by decide)) hev_r1
          rw [Nat.multiplicity_prime_pow] at h1 h2
          omega
        · have : Fact p.Prime := ⟨hp⟩
          have hba_m : b ^ m₀ < a ^ m₀ := Nat.pow_lt_pow_left hba (by omega)
          have hna_m : ¬ p ∣ a ^ m₀ := fun h => hpa (hp.dvd_of_dvd_pow h)
          have hp_dvd_m : p ∣ a ^ m₀ - b ^ m₀ := (hdiv_iff_m₀ m₀).mpr dvd_rfl
          have h1 := Nat.multiplicity_pow_sub_pow (p := p) (hp.odd_of_ne_two hp2) hba_m hp_dvd_m
            hna_m (n := p ^ r) (pow_ne_zero _ hp.ne_zero)
          have h2 := Nat.multiplicity_pow_sub_pow (p := p) (hp.odd_of_ne_two hp2) hba_m hp_dvd_m
            hna_m (n := p ^ (r - 1)) (pow_ne_zero _ hp.ne_zero)
          rw [← pow_mul, ← pow_mul, Nat.multiplicity_prime_pow] at h1 h2
          rw [h1, h2]
          omega
    · have hzero : ∀ T ∈ n.primeFactors.powerset, multiplicity p (a ^ dT T - b ^ dT T) = 0 := by
        intro T hT
        have hsub : T ⊆ n.primeFactors := Finset.mem_powerset.mp hT
        have hdvd_n : dT T ∣ n := Nat.div_dvd_of_dvd
          (dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ hsub) (Nat.prod_primeFactors_dvd n))
        refine multiplicity_eq_zero_of_not_dvd fun h => ?_
        exact hm₀_dvd_n (dvd_trans ((hdiv_iff_m₀ _).mp h) hdvd_n)
      have h1 : ∑ T ∈ S_even, multiplicity p (a ^ dT T - b ^ dT T) = 0 :=
        Finset.sum_eq_zero fun T hT => hzero T (Finset.mem_filter.mp hT).left
      rw [h1]; omega

/-- **Zsigmondy–Bang Complete Primitive Prime Divisor Theorem (`iff`)** (A. S. Bang, 1886;
K. Zsigmondy, 1892; G. D. Birkhoff & H. S. Vandiver, 1904): for all `1 ≤ b < a` with
`Nat.Coprime a b` and `2 ≤ n`, `a ^ n - b ^ n` has a primitive prime divisor iff
`(a, b, n) ≠ (2, 1, 6)` and `¬ (n = 2 ∧ ∃ k : ℕ, a + b = 2 ^ k)`. -/
theorem zsigmondy_sub_iff {a b n : ℕ} (hb : 1 ≤ b) (hba : b < a)
    (hcop : Nat.Coprime a b) (hn : 2 ≤ n) :
    (∃ p : ℕ, IsPrimitivePrimeDivisor a b n p) ↔
      (a, b, n) ≠ (2, 1, 6) ∧ ¬ (n = 2 ∧ ∃ k : ℕ, a + b = 2 ^ k) := by
  constructor
  · rintro ⟨p, hp, hpn, hmin⟩
    refine ⟨?_, ?_⟩
    · intro h216
      have ha2 : a = 2 := congrArg Prod.fst h216
      have hb1 : b = 1 := congrArg (fun x => x.snd.fst) h216
      have hn6 : n = 6 := congrArg (fun x => x.snd.snd) h216
      subst ha2 hb1 hn6
      have h63 : p ∣ 63 := by simpa using hpn
      have hp_cases : p = 3 ∨ p = 7 := by
        have hfac : 63 = 3 * 3 * 7 := by norm_num
        rw [hfac] at h63
        rcases hp.dvd_mul.mp h63 with h9 | h7
        · rcases hp.dvd_mul.mp h9 with h3 | h3
          · left; exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3
          · left; exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3
        · right; exact (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h7
      rcases hp_cases with rfl | rfl
      · exact hmin 2 (by decide) (by decide) (by decide)
      · exact hmin 3 (by decide) (by decide) (by decide)
    · rintro ⟨rfl, k, hk⟩
      have hfac : a ^ 2 - b ^ 2 = (a + b) * (a - b) := Nat.sq_sub_sq a b
      rw [hfac] at hpn
      rcases hp.dvd_mul.mp hpn with hadd | hsub
      · rw [hk] at hadd
        have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
          (hp.dvd_of_dvd_pow hadd)
        subst hp2
        have h2_sum : 2 ∣ a + b := by
          have hk1 : 1 ≤ k := by
            by_contra h0
            have hk0 : k = 0 := by omega
            rw [hk0, pow_zero] at hk
            omega
          rw [hk]; exact dvd_pow_self 2 (by omega)
        have h2_sub : 2 ∣ a - b := by omega
        exact hmin 1 le_rfl (by decide) (by simpa using h2_sub)
      · exact hmin 1 le_rfl (by decide) (by simpa using hsub)
  · rintro ⟨hnot6, hnot2⟩
    by_cases hn2 : n = 2
    · subst hn2
      have hnot_pow : ¬ ∃ k : ℕ, a + b = 2 ^ k := fun h => hnot2 ⟨rfl, h⟩
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      set e := multiplicity 2 (a + b)
      set m := (a + b) / 2 ^ e
      have hmul : 2 ^ e * m = a + b := Nat.mul_div_cancel' (pow_multiplicity_dvd 2 (a + b))
      have hm_odd : Odd m := by
        rw [Nat.odd_iff]
        by_contra hne1
        have h2m : 2 ∣ m := by omega
        obtain ⟨m', hm'⟩ := h2m
        have h1 : 2 ^ (e + 1) ∣ a + b := ⟨m', by rw [← hmul, hm', pow_succ]; ring⟩
        have hle : e + 1 ≤ e := (multiplicity_dvd_iff_le (by omega)).mp h1
        omega
      have hm_gt1 : 1 < m := by
        by_contra hle1
        have hm0 : m ≠ 0 := by
          intro h0
          rw [h0, mul_zero] at hmul
          omega
        have hm1 : m = 1 := le_antisymm (not_lt.mp hle1) (Nat.pos_of_ne_zero hm0)
        rw [hm1, mul_one] at hmul
        exact hnot_pow ⟨e, hmul.symm⟩
      let p := m.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hp_dvd_m : p ∣ m := Nat.minFac_dvd m
      have hp_dvd_add : p ∣ a + b :=
        dvd_trans hp_dvd_m ⟨2 ^ e, by rw [← hmul, mul_comm]⟩
      have hp_ne2 : p ≠ 2 := by
        intro h2
        have : 2 ∣ m := h2 ▸ hp_dvd_m
        obtain ⟨t, ht⟩ := hm_odd
        omega
      refine ⟨p, hp, ?_, fun k hk1 hk2 hpk => ?_⟩
      · rw [Nat.sq_sub_sq]; exact dvd_mul_of_dvd_left hp_dvd_add _
      · have hk_eq1 : k = 1 := by omega
        subst hk_eq1
        simp only [pow_one] at hpk
        have h2a : p ∣ 2 * a := by
          have : 2 * a = (a - b) + (a + b) := by omega
          rw [this]; exact dvd_add hpk hp_dvd_add
        have hpa : p ∣ a := (hp.dvd_mul.mp h2a).resolve_left fun h2 =>
          hp_ne2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
        have hpb : p ∣ b := by
          have : b = (a + b) - a := by omega
          rw [this]; exact Nat.dvd_sub hp_dvd_add hpa
        exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpa hpb)
    · have hn3 : 3 ≤ n := by omega
      by_contra hnoprim
      push Not at hnoprim
      let P := n.primeFactors.max' (by
        have hn1 : n ≠ 1 := by omega
        exact ⟨n.minFac, Nat.mem_primeFactors.mpr
          ⟨Nat.minFac_prime hn1, Nat.minFac_dvd n, by omega⟩⟩)
      have hP_prime : P.Prime := Nat.prime_of_mem_primeFactors (Finset.max'_mem _ _)
      have hgt : P * phiDen n a b < phiNum n a b :=
        phiNum_gt_maxPrimeFac_mul_phiDen hb hba hn3 hnot6
      have hdiff_pos : ∀ T ∈ n.primeFactors.powerset,
          0 < a ^ (n / ∏ q ∈ T, q) - b ^ (n / ∏ q ∈ T, q) := fun T hT =>
        Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hba
          (primeFactors_prod_div_pos (by omega) (Finset.mem_powerset.mp hT)).ne')
      have hnum_pos : 0 < phiNum n a b :=
        Finset.prod_pos fun T hT => hdiff_pos T (Finset.mem_filter.mp hT).left
      have hden_pos : 0 < phiDen n a b :=
        Finset.prod_pos fun T hT => hdiff_pos T (Finset.mem_filter.mp hT).left
      have hdvd : phiNum n a b ∣ P * phiDen n a b := by
        rw [← Nat.factorization_le_iff_dvd hnum_pos.ne' (mul_pos hP_prime.pos hden_pos).ne']
        intro p
        by_cases hp : p.Prime
        · have : Fact p.Prime := ⟨hp⟩
          rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp]
          have hmul_val : multiplicity p (P * phiDen n a b) =
              multiplicity p P + multiplicity p (phiDen n a b) :=
            Nat.multiplicity_mul hP_prime.ne_zero hden_pos.ne'
          rw [hmul_val]
          have hbound := multiplicity_phiNum_le_of_no_primitive hba hcop hn3 hp hnoprim
          dsimp only at hbound
          by_cases hpP : p = P
          · rw [hpP] at hbound ⊢
            have h1 : multiplicity P P = 1 := by
              have : Fact P.Prime := ⟨hP_prime⟩
              simp
            rw [ite_eq_left rfl] at hbound
            omega
          · have h0 : multiplicity p P = 0 :=
              multiplicity_eq_zero_of_not_dvd fun h =>
                hpP ((Nat.prime_dvd_prime_iff_eq hp hP_prime).mp h)
            rw [ite_eq_right hpP] at hbound
            omega
        · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
      have hle := Nat.le_of_dvd (mul_pos hP_prime.pos hden_pos) hdvd
      omega

/-- **Additive Zsigmondy Complete `iff`:** for all `1 ≤ b < a` with `Nat.Coprime a b` and `2 ≤ n`,
`a ^ n + b ^ n` has a primitive prime divisor iff `(a, b, n) ≠ (2, 1, 3)`. -/
theorem zsigmondy_add_iff {a b n : ℕ} (hb : 1 ≤ b) (hba : b < a)
    (hcop : Nat.Coprime a b) (hn : 2 ≤ n) :
    (∃ p : ℕ, IsAddPrimitivePrimeDivisor a b n p) ↔ (a, b, n) ≠ (2, 1, 3) := by
  constructor
  · rintro ⟨p, hp, hpn, hmin⟩ h213
    have ha2 : a = 2 := congrArg Prod.fst h213
    have hb1 : b = 1 := congrArg (fun x => x.snd.fst) h213
    have hn3 : n = 3 := congrArg (fun x => x.snd.snd) h213
    subst ha2 hb1 hn3
    have h9 : p ∣ 3 ^ 2 := by simpa using hpn
    have hp3 : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h9)
    subst hp3
    exact hmin 1 le_rfl (by decide) (by decide)
  · intro hnot3
    have hnot6 : (a, b, 2 * n) ≠ (2, 1, 6) := by
      intro h
      apply hnot3
      have ha2 : a = 2 := congrArg Prod.fst h
      have hb1 : b = 1 := congrArg (fun x => x.snd.fst) h
      have h2n6 : 2 * n = 6 := congrArg (fun x => x.snd.snd) h
      have hn3 : n = 3 := by omega
      simp [ha2, hb1, hn3]
    have hnot2 : ¬ (2 * n = 2 ∧ ∃ k : ℕ, a + b = 2 ^ k) := fun h => by omega
    obtain ⟨p, hp, hpdvd, hmin⟩ :=
      (zsigmondy_sub_iff hb hba hcop (by omega : 2 ≤ 2 * n)).mpr ⟨hnot6, hnot2⟩
    have hfac : a ^ (2 * n) - b ^ (2 * n) = (a ^ n + b ^ n) * (a ^ n - b ^ n) := by
      rw [mul_comm, pow_mul, pow_mul, Nat.sq_sub_sq]
    rw [hfac] at hpdvd
    have hp_add : p ∣ a ^ n + b ^ n :=
      (hp.dvd_mul.mp hpdvd).resolve_right (hmin n (by omega) (by omega))
    refine ⟨p, hp, hp_add, fun k hk1 hkn hpk => ?_⟩
    have h2k : p ∣ a ^ (2 * k) - b ^ (2 * k) := by
      have hfk : a ^ (2 * k) - b ^ (2 * k) = (a ^ k + b ^ k) * (a ^ k - b ^ k) := by
        rw [mul_comm, pow_mul, pow_mul, Nat.sq_sub_sq]
      rw [hfk]
      exact dvd_mul_of_dvd_left hpk _
    exact hmin (2 * k) (by omega) (by omega) h2k

/-- **Infinitude of primes `p ≡ 1 [MOD n]`** for every `n ≥ 1` (via Zsigmondy on
`2 ^ (n * q) - 1`). -/
theorem exists_prime_ge_and_modEq_one {n : ℕ} (hn : 1 ≤ n) (B : ℕ) :
    ∃ p : ℕ, B ≤ p ∧ p.Prime ∧ p ≡ 1 [MOD n] := by
  obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes (max (max B 7) (n + 1))
  have hq7 : 7 ≤ q := le_trans (le_trans (le_max_right B 7) (le_max_left _ _)) hq_ge
  have hqB : B ≤ q := le_trans (le_trans (le_max_left B 7) (le_max_left _ _)) hq_ge
  let m := n * q
  have hm7 : 7 ≤ m := by
    have : q ≤ n * q := Nat.le_mul_of_pos_left q hn
    omega
  have hnot6 : (2, 1, m) ≠ (2, 1, 6) := fun h => by
    have : m = 6 := congrArg (fun x => x.snd.snd) h; omega
  have hnot2 : ¬ (m = 2 ∧ ∃ k : ℕ, 2 + 1 = 2 ^ k) := fun h => by omega
  obtain ⟨p, hp, hpdvd, hmin⟩ :=
    (zsigmondy_sub_iff (a := 2) (b := 1) (n := m) le_rfl (by decide) (by decide)
      (by omega)).mpr ⟨hnot6, hnot2⟩
  have : Fact p.Prime := ⟨hp⟩
  have hp_ne2 : p ≠ 2 := by
    intro h2; subst h2
    have h2m : 2 ∣ 2 ^ m := dvd_pow_self 2 (by omega)
    have h1 : 2 ∣ 1 := by
      have : 1 = 2 ^ m - (2 ^ m - 1) := by
        have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
        omega
      rw [this]
      exact Nat.dvd_sub h2m (by simpa using hpdvd)
    omega
  have h2_ne0 : (2 : ZMod p) ≠ 0 := fun h0 =>
    hp_ne2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp h0))
  have hord : orderOf (2 : ZMod p) = m := by
    have hpow_m : (2 : ZMod p) ^ m = 1 := by
      have h1 : p ∣ 2 ^ m - 1 := by simpa using hpdvd
      have h2 := (ZMod.natCast_eq_zero_iff (2 ^ m - 1) p).mpr h1
      rw [Nat.cast_sub (Nat.one_le_pow m 2 (by decide)), Nat.cast_pow, Nat.cast_ofNat,
        Nat.cast_one, sub_eq_zero] at h2
      exact h2
    have hdvd_m : orderOf (2 : ZMod p) ∣ m := orderOf_dvd_of_pow_eq_one hpow_m
    have hpos : 0 < orderOf (2 : ZMod p) :=
      orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨m, by omega, hpow_m⟩)
    by_contra hne
    have hlt : orderOf (2 : ZMod p) < m :=
      lt_of_le_of_ne (Nat.le_of_dvd (by omega) hdvd_m) hne
    have hpow_ord : (2 : ZMod p) ^ orderOf (2 : ZMod p) = 1 := pow_orderOf_eq_one _
    have hp_ord : p ∣ 2 ^ orderOf (2 : ZMod p) - 1 ^ orderOf (2 : ZMod p) := by
      simp only [one_pow]
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ 2 (by decide)),
        Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, hpow_ord, sub_self]
    exact hmin (orderOf (2 : ZMod p)) hpos hlt hp_ord
  have hm_dvd_p1 : m ∣ p - 1 := by
    rw [← hord]
    exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h2_ne0)
  have hle_p : m ≤ p - 1 := Nat.le_of_dvd (by have := hp.two_le; omega) hm_dvd_p1
  have hBp : B ≤ p := by
    have : q ≤ m := Nat.le_mul_of_pos_left q hn
    omega
  have hmod1 : p ≡ 1 [MOD n] := by
    have hn_dvd : n ∣ p - 1 := dvd_trans (dvd_mul_right n q) hm_dvd_p1
    obtain ⟨t, ht⟩ := hn_dvd
    have hp1 : 1 ≤ p := hp.one_lt.le
    have hpeq : p = 1 + n * t := by omega
    rw [hpeq]
    simp [Nat.ModEq]
  exact ⟨p, hBp, hp, hmod1⟩

/-! ### 2. Wolstenholme (1862), Babbage (1819), Ljunggren (1952), Glaisher (1900), & Morley -/

private theorem factorial_add_eq_mul_prod_Icc (n t : ℕ) :
    (n + t).factorial = n.factorial * ∏ k ∈ Finset.Icc 1 t, (n + k) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hins : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [← add_assoc, Nat.factorial_succ, ih, hins, Finset.prod_insert (by simp)]
    ring

private theorem prod_Icc_one_eq_factorial (n : ℕ) :
    ∏ j ∈ Finset.Icc 1 n, j = n.factorial := by
  simpa using (factorial_add_eq_mul_prod_Icc 0 n).symm

private theorem image_sub_Icc {a b c : ℕ} (hac : a ≤ c) (hbc : b ≤ c) :
    (Finset.Icc a b).image (fun k => c - k) = Finset.Icc (c - b) (c - a) := by
  ext x; simp only [Finset.mem_image, Finset.mem_Icc]
  exact ⟨fun ⟨k, ⟨h1, h2⟩, hk⟩ => by omega,
    fun ⟨h1, h2⟩ => ⟨c - x, ⟨by omega, by omega⟩, by omega⟩⟩

private theorem injOn_sub_Icc {a b c : ℕ} (hbc : b ≤ c) :
    Set.InjOn (fun k => c - k) (Finset.Icc a b) := fun _ h₁ _ h₂ h => by
  dsimp only at h
  have := (Finset.mem_Icc.mp (Finset.mem_coe.mp h₁)).right
  have := (Finset.mem_Icc.mp (Finset.mem_coe.mp h₂)).right
  omega

private theorem poly_eval_mul_modEq_cube (P : Polynomial ℤ) (c m : ℤ) :
    P.eval (c * m) ≡
      P.coeff 0 + P.coeff 1 * (c * m) + P.coeff 2 * (c * m) ^ 2 [ZMOD m ^ 3] := by
  let n := max (P.natDegree + 1) 3
  rw [Polynomial.eval_eq_sum_range' (n := n) (by omega)]
  have hsplit : Finset.range n = {0, 1, 2} ∪ Finset.Icc 3 (n - 1) := by
    ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_Icc]; omega
  have hdisj : Disjoint ({0, 1, 2} : Finset ℕ) (Finset.Icc 3 (n - 1)) := by
    rw [Finset.disjoint_left]; intro j hj1 hj2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj1
    have := Finset.mem_Icc.mp hj2; omega
  rw [hsplit, Finset.sum_union hdisj, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, Int.modEq_iff_dvd]
  have hsub : (P.coeff 0 + P.coeff 1 * (c * m) + P.coeff 2 * (c * m) ^ 2) -
      (P.coeff 0 * (c * m) ^ 0 + (P.coeff 1 * (c * m) ^ 1 + P.coeff 2 * (c * m) ^ 2) +
        ∑ j ∈ Finset.Icc 3 (n - 1), P.coeff j * (c * m) ^ j) =
      -(∑ j ∈ Finset.Icc 3 (n - 1), P.coeff j * (c * m) ^ j) := by ring
  rw [hsub]
  refine dvd_neg.mpr (Finset.dvd_sum fun j hj => ?_)
  rw [mul_pow]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (pow_dvd_pow m (Finset.mem_Icc.mp hj).left) _) _

private theorem zmod_sum_Icc_erase_prod_sq {p n : ℕ} [Fact p.Prime] (hn : n < p) :
    ∑ k ∈ Finset.Icc 1 n, (∏ j ∈ (Finset.Icc 1 n).erase k, (j : ZMod p)) ^ 2 =
      ((n.factorial : ZMod p) ^ 2) * ∑ k ∈ Finset.Icc 1 n, ((k : ZMod p)⁻¹) ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_Icc.mp hk
  have hkne : (k : ZMod p) ≠ 0 := fun h0 => by
    have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff k p).mp h0); omega
  have hprod : (k : ZMod p) * ∏ j ∈ (Finset.Icc 1 n).erase k, (j : ZMod p) =
      (n.factorial : ZMod p) := by
    rw [Finset.mul_prod_erase _ _ hk, ← Nat.cast_prod, prod_Icc_one_eq_factorial]
  have heq : ∏ j ∈ (Finset.Icc 1 n).erase k, (j : ZMod p) =
      (n.factorial : ZMod p) * (k : ZMod p)⁻¹ := by
    apply mul_left_cancel₀ hkne
    rw [hprod, mul_comm (n.factorial : ZMod p), ← mul_assoc, mul_inv_cancel₀ hkne, one_mul]
  rw [heq, mul_pow]

private theorem prod_C_sub_X_coeffs (s : Finset ℕ) :
    let H : Polynomial ℤ := ∏ j ∈ s, (Polynomial.C (j : ℤ) - Polynomial.X)
    H.coeff 0 = (∏ j ∈ s, (j : ℤ)) ∧
    H.coeff 1 = -(∑ k ∈ s, ∏ j ∈ s.erase k, (j : ℤ)) ∧
    2 * H.coeff 0 * H.coeff 2 =
      (H.coeff 1) ^ 2 - ∑ k ∈ s, (∏ j ∈ s.erase k, (j : ℤ)) ^ 2 := by
  induction s using Finset.induction_on with
  | empty =>
    simp [Polynomial.coeff_one]
  | insert a s ha ih =>
    dsimp only at ih ⊢
    set H := ∏ j ∈ s, (Polynomial.C (j : ℤ) - Polynomial.X)
    have hH_ins : ∏ j ∈ insert a s, (Polynomial.C (j : ℤ) - Polynomial.X) =
        (Polynomial.C (a : ℤ) - Polynomial.X) * H := Finset.prod_insert ha
    have hc0 : ((Polynomial.C (a : ℤ) - Polynomial.X) * H).coeff 0 = (a : ℤ) * H.coeff 0 := by
      rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul_zero,
        sub_zero]
    have hc1 : ((Polynomial.C (a : ℤ) - Polynomial.X) * H).coeff 1 =
        (a : ℤ) * H.coeff 1 - H.coeff 0 := by
      rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
    have hc2 : ((Polynomial.C (a : ℤ) - Polynomial.X) * H).coeff 2 =
        (a : ℤ) * H.coeff 2 - H.coeff 1 := by
      rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
    have hsum1 : ∑ k ∈ insert a s, ∏ j ∈ (insert a s).erase k, (j : ℤ) =
        (∏ j ∈ s, (j : ℤ)) + (a : ℤ) * ∑ k ∈ s, ∏ j ∈ s.erase k, (j : ℤ) := by
      rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      have hne : a ≠ k := fun h => ha (h ▸ hk)
      rw [Finset.erase_insert_of_ne hne,
        Finset.prod_insert (fun h => ha (Finset.mem_of_mem_erase h))]
    have hsum2 : ∑ k ∈ insert a s, (∏ j ∈ (insert a s).erase k, (j : ℤ)) ^ 2 =
        (∏ j ∈ s, (j : ℤ)) ^ 2 + (a : ℤ) ^ 2 * ∑ k ∈ s, (∏ j ∈ s.erase k, (j : ℤ)) ^ 2 := by
      rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      have hne : a ≠ k := fun h => ha (h ▸ hk)
      rw [Finset.erase_insert_of_ne hne,
        Finset.prod_insert (fun h => ha (Finset.mem_of_mem_erase h)), mul_pow]
    rw [hH_ins, hc0, hc1, hc2, Finset.prod_insert ha, hsum1, hsum2]
    obtain ⟨h0, h1, h2⟩ := ih
    refine ⟨by rw [h0], by rw [h0, h1]; ring, ?_⟩
    have hsq : ∑ k ∈ s, (∏ j ∈ s.erase k, (j : ℤ)) ^ 2 =
        (H.coeff 1) ^ 2 - 2 * H.coeff 0 * H.coeff 2 := by linarith
    rw [hsq, ← h0]
    ring

private theorem zmod_sum_sq_eq_zero {p : ℕ} [NeZero p] (hp : p.Prime) (hp5 : 5 ≤ p) :
    ∑ x : ZMod p, x ^ 2 = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have h2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    have := Nat.le_of_dvd (by decide) h2
    omega
  have h3ne : (3 : ZMod p) ≠ 0 := by
    intro h0
    have h3 : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h0
    have := Nat.le_of_dvd (by decide) h3
    omega
  have hbij : ∑ x : ZMod p, (2 * x) ^ 2 = ∑ x : ZMod p, x ^ 2 := by
    refine Fintype.sum_bijective (fun x : ZMod p => 2 * x) ?_ _ _ fun _ => rfl
    have hinj : Function.Injective (fun x : ZMod p => 2 * x) :=
      fun x y h => mul_left_cancel₀ h2ne h
    exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
  have h4 : (4 : ZMod p) * ∑ x : ZMod p, x ^ 2 = ∑ x : ZMod p, x ^ 2 := by
    rw [Finset.mul_sum, ← hbij]
    refine Finset.sum_congr rfl fun x _ => by ring
  have h3 : (3 : ZMod p) * ∑ x : ZMod p, x ^ 2 = 0 := by
    have : (3 : ZMod p) * ∑ x : ZMod p, x ^ 2 =
        (4 : ZMod p) * ∑ x : ZMod p, x ^ 2 - ∑ x : ZMod p, x ^ 2 := by ring
    rw [this, h4, sub_self]
  exact (mul_eq_zero.mp h3).resolve_left h3ne

private theorem zmod_sum_Icc_inv_sq_eq_zero {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ∑ k ∈ Finset.Icc 1 (p - 1), ((k : ZMod p)⁻¹) ^ 2 = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hsum_er : ∑ x ∈ Finset.univ.erase (0 : ZMod p), x ^ 2 = 0 := by
    have h1 := zmod_sum_sq_eq_zero hp hp5
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))] at h1
    simpa using h1
  have hinv_sum : ∑ x ∈ Finset.univ.erase (0 : ZMod p), (x⁻¹) ^ 2 =
      ∑ x ∈ Finset.univ.erase (0 : ZMod p), x ^ 2 := by
    refine Finset.sum_bij (fun x _ => x⁻¹) ?_ ?_ ?_ ?_
    · intro x hx
      exact Finset.mem_erase.mpr ⟨inv_ne_zero (Finset.mem_erase.mp hx).left, Finset.mem_univ _⟩
    · intro x _ y _ h; simpa using congrArg Inv.inv h
    · intro y hy
      exact ⟨y⁻¹, Finset.mem_erase.mpr ⟨inv_ne_zero (Finset.mem_erase.mp hy).left,
        Finset.mem_univ _⟩, inv_inv y⟩
    · intro _ _; rfl
  rw [← hsum_er, ← hinv_sum]
  refine Finset.sum_bij (fun k _ => (k : ZMod p)) ?_ ?_ ?_ ?_
  · intro k hk
    have hk' := Finset.mem_Icc.mp hk
    refine Finset.mem_erase.mpr ⟨fun h0 => ?_, Finset.mem_univ _⟩
    have hd := (ZMod.natCast_eq_zero_iff k p).mp h0
    have := Nat.le_of_dvd (by omega) hd
    omega
  · intro k₁ hk₁ k₂ hk₂ heq
    have h1 := Finset.mem_Icc.mp hk₁
    have h2 := Finset.mem_Icc.mp hk₂
    have hv := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
    exact hv
  · intro x hx
    have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).left
    have hvpos : 1 ≤ x.val := by
      by_contra h0
      have hv0 : x.val = 0 := by omega
      exact hx0 (by rw [← ZMod.natCast_zmod_val x, hv0]; simp)
    have hvlt : x.val < p := x.val_lt
    exact ⟨x.val, Finset.mem_Icc.mpr ⟨hvpos, by omega⟩, ZMod.natCast_zmod_val x⟩
  · intro _ _; rfl

private theorem wolstenholme_poly_properties {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    let H : Polynomial ℤ := ∏ k ∈ Finset.Icc 1 (p - 1), (Polynomial.C (k : ℤ) - Polynomial.X)
    H.natDegree = p - 1 ∧
    H.coeff 0 = ((p - 1).factorial : ℤ) ∧
    (∀ j : ℕ, 1 ≤ j → j ≤ p - 2 → (p : ℤ) ∣ H.coeff j) ∧
    (5 ≤ p → (p : ℤ) ^ 2 ∣ H.coeff 1) := by
  intro H
  have : Fact p.Prime := ⟨hp⟩
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hp1_even : Even (p - 1) := by obtain ⟨t, rfl⟩ := hp_odd; exact ⟨t, by omega⟩
  have hcard : (Finset.Icc 1 (p - 1)).card = p - 1 := by simp
  have hH_eq_neg : H = ∏ k ∈ Finset.Icc 1 (p - 1), (Polynomial.X - Polynomial.C (k : ℤ)) := by
    have h1 : H = ∏ k ∈ Finset.Icc 1 (p - 1), (-1 * (Polynomial.X - Polynomial.C (k : ℤ))) := by
      refine Finset.prod_congr rfl fun k _ => by ring
    rw [h1, Finset.prod_mul_distrib, Finset.prod_const, hcard, Even.neg_one_pow hp1_even, one_mul]
  have hmonic : H.Monic := by
    rw [hH_eq_neg]
    exact Polynomial.monic_prod_of_monic _ _ fun k _ => Polynomial.monic_X_sub_C _
  have hdeg : H.natDegree = p - 1 := by
    rw [hH_eq_neg, Polynomial.natDegree_prod_of_monic _ _ fun k _ => Polynomial.monic_X_sub_C _]
    have h1 : ∑ k ∈ Finset.Icc 1 (p - 1), (Polynomial.X - Polynomial.C (k : ℤ)).natDegree =
        ∑ _k ∈ Finset.Icc 1 (p - 1), 1 :=
      Finset.sum_congr rfl fun k _ => Polynomial.natDegree_X_sub_C (k : ℤ)
    rw [h1, Finset.sum_const, smul_eq_mul, mul_one, hcard]
  have hc0 : H.coeff 0 = ((p - 1).factorial : ℤ) := by
    rw [(prod_C_sub_X_coeffs (Finset.Icc 1 (p - 1))).left, ← prod_Icc_one_eq_factorial (p - 1),
      Nat.cast_prod]
  -- Over ZMod p, H maps to X^(p - 1) - 1
  have hmap : H.map (Int.castRingHom (ZMod p)) = Polynomial.X ^ (p - 1) - 1 := by
    let Fp : Polynomial (ZMod p) := H.map (Int.castRingHom (ZMod p))
    let Gp : Polynomial (ZMod p) := Polynomial.X ^ (p - 1) - 1
    have hFp_mon : Fp.Monic := hmonic.map _
    have hGp_mon : Gp.Monic := Polynomial.monic_X_pow_sub_C 1 (by omega)
    have hFp_deg : Fp.natDegree = p - 1 := by
      rw [hmonic.natDegree_map, hdeg]
    have hGp_deg : Gp.natDegree = p - 1 := by
      dsimp only [Gp]
      rw [show (1 : Polynomial (ZMod p)) = Polynomial.C (1 : ZMod p) from rfl]
      exact Polynomial.natDegree_X_pow_sub_C (1 : ZMod p)
    by_contra hne
    have hdiff_ne : Fp - Gp ≠ 0 := sub_ne_zero.mpr hne
    have hdiff_deg : (Fp - Gp).natDegree < p - 1 := by
      have hle : (Fp - Gp).natDegree ≤ p - 1 := by
        calc (Fp - Gp).natDegree ≤ max Fp.natDegree Gp.natDegree := Polynomial.natDegree_sub_le _ _
          _ = p - 1 := by rw [hFp_deg, hGp_deg, max_self]
      refine lt_of_le_of_ne hle fun heq => ?_
      have hlc : (Fp - Gp).coeff (p - 1) = 0 := by
        rw [Polynomial.coeff_sub, ← hFp_deg, Polynomial.coeff_natDegree, hFp_mon.leadingCoeff,
          hFp_deg, ← hGp_deg, Polynomial.coeff_natDegree, hGp_mon.leadingCoeff, sub_self]
      have hlc_ne : (Fp - Gp).coeff (p - 1) ≠ 0 := by
        rw [← heq, Polynomial.coeff_natDegree]
        exact Polynomial.leadingCoeff_ne_zero.mpr hdiff_ne
      exact hlc_ne hlc
    have hroots_sub : (Finset.Icc 1 (p - 1)).image (fun k : ℕ => (k : ZMod p)) ⊆
        (Fp - Gp).roots.toFinset := by
      intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨k, hk, rfl⟩ := hx
      have hk' := Finset.mem_Icc.mp hk
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hdiff_ne, Polynomial.IsRoot.def,
        Polynomial.eval_sub, sub_eq_zero]
      have hFp_eval : Fp.eval (k : ZMod p) = 0 := by
        dsimp only [Fp, H]
        rw [Polynomial.map_prod, Polynomial.eval_prod]
        refine Finset.prod_eq_zero hk ?_
        simp
      have hGp_eval : Gp.eval (k : ZMod p) = 0 := by
        dsimp only [Gp]
        have hk_ne : (k : ZMod p) ≠ 0 := fun h0 => by
          have hd := (ZMod.natCast_eq_zero_iff k p).mp h0
          have := Nat.le_of_dvd (by omega) hd
          omega
        simp [ZMod.pow_card_sub_one_eq_one hk_ne]
      rw [hFp_eval, hGp_eval]
    have hinj : Set.InjOn (fun k : ℕ => (k : ZMod p)) (Finset.Icc 1 (p - 1)) := by
      intro k₁ hk₁ k₂ hk₂ heq
      have h1 := Finset.mem_Icc.mp hk₁
      have h2 := Finset.mem_Icc.mp hk₂
      have hv := congrArg ZMod.val heq
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
      exact hv
    have hcard_roots : p - 1 ≤ (Fp - Gp).natDegree := by
      calc p - 1 = (Finset.Icc 1 (p - 1)).card := hcard.symm
        _ = ((Finset.Icc 1 (p - 1)).image (fun k : ℕ => (k : ZMod p))).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Fp - Gp).roots.toFinset.card := Finset.card_le_card hroots_sub
        _ ≤ (Fp - Gp).roots.card := Multiset.toFinset_card_le _
        _ ≤ (Fp - Gp).natDegree := Polynomial.card_roots' _
    omega
  have hmid_dvd : ∀ j : ℕ, 1 ≤ j → j ≤ p - 2 → (p : ℤ) ∣ H.coeff j := by
    intro j hj1 hj2
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hc : ((H.coeff j : ℤ) : ZMod p) = (H.map (Int.castRingHom (ZMod p))).coeff j := by
      simp
    rw [hc, hmap, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_one]
    have hne1 : j ≠ p - 1 := by omega
    have hne0 : j ≠ 0 := by omega
    simp [hne1, hne0]
  refine ⟨hdeg, hc0, hmid_dvd, fun hp5 => ?_⟩
  -- Evaluate H at p: H.eval p = (p - 1)! = H.coeff 0
  have heval_p : H.eval (p : ℤ) = ((p - 1).factorial : ℤ) := by
    dsimp only [H]
    rw [Polynomial.eval_prod]
    have h1 : ∏ k ∈ Finset.Icc 1 (p - 1), ((k : ℤ) - (p : ℤ)) =
        ∏ k ∈ Finset.Icc 1 (p - 1), (-((p - k : ℕ) : ℤ)) := by
      refine Finset.prod_congr rfl fun k hk => ?_
      have hk' := Finset.mem_Icc.mp hk
      rw [Nat.cast_sub (by omega)]; ring
    have h2 : ∏ k ∈ Finset.Icc 1 (p - 1), (-((p - k : ℕ) : ℤ)) =
        ∏ k ∈ Finset.Icc 1 (p - 1), ((p - k : ℕ) : ℤ) := by
      have : ∏ k ∈ Finset.Icc 1 (p - 1), (-((p - k : ℕ) : ℤ)) =
          ∏ k ∈ Finset.Icc 1 (p - 1), (-1 * ((p - k : ℕ) : ℤ)) :=
        Finset.prod_congr rfl fun _ _ => by ring
      rw [this, Finset.prod_mul_distrib, Finset.prod_const, hcard, Even.neg_one_pow hp1_even,
        one_mul]
    have h3 : ∏ k ∈ Finset.Icc 1 (p - 1), ((p - k : ℕ) : ℤ) =
        ∏ k ∈ Finset.Icc 1 (p - 1), (k : ℤ) := by
      rw [← Finset.prod_image (f := fun k : ℕ => (k : ℤ)) (g := fun k => p - k)
        (injOn_sub_Icc (by omega)), image_sub_Icc (by omega) (by omega)]
      simp [Nat.sub_sub_self (by omega : 1 ≤ p)]
    simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
    rw [h1, h2, h3, ← Nat.cast_prod, prod_Icc_one_eq_factorial]
  have hmod := poly_eval_mul_modEq_cube H 1 (p : ℤ)
  rw [one_mul, heval_p, ← hc0, Int.modEq_iff_dvd] at hmod
  have hc2p2_dvd : (p : ℤ) ^ 3 ∣ H.coeff 2 * (p : ℤ) ^ 2 := by
    obtain ⟨q, hq⟩ := hmid_dvd 2 (by decide) (by omega)
    exact ⟨q, by rw [hq]; ring⟩
  have hc1p_dvd : (p : ℤ) ^ 3 ∣ H.coeff 1 * (p : ℤ) := by
    have heq : H.coeff 1 * (p : ℤ) =
        (H.coeff 0 + H.coeff 1 * (p : ℤ) + H.coeff 2 * (p : ℤ) ^ 2 - H.coeff 0) -
          H.coeff 2 * (p : ℤ) ^ 2 := by ring
    rw [heq]
    exact dvd_sub hmod hc2p2_dvd
  obtain ⟨q, hq⟩ := hc1p_dvd
  refine ⟨q, ?_⟩
  apply mul_right_cancel₀ (Int.natCast_ne_zero.mpr hp.ne_zero)
  calc H.coeff 1 * (p : ℤ) = (p : ℤ) ^ 3 * q := hq
    _ = ((p : ℤ) ^ 2 * q) * (p : ℤ) := by ring

/-- **Wolstenholme's Harmonic & Squared-Harmonic Numerator Congruences** (1862): for every prime
`5 ≤ p`, `p ^ 2` divides `∑_{k=1}^{p-1} ∏_{j ≠ k} j` and `p` divides
`∑_{k=1}^{p-1} (∏_{j ≠ k} j) ^ 2`. -/
theorem wolstenholme_harmonic_numerator {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ((p ^ 2 : ℤ) ∣
      ∑ k ∈ Finset.Icc 1 (p - 1), ∏ j ∈ (Finset.Icc 1 (p - 1)).erase k, (j : ℤ)) ∧
    ((p : ℤ) ∣
      ∑ k ∈ Finset.Icc 1 (p - 1), (∏ j ∈ (Finset.Icc 1 (p - 1)).erase k, (j : ℤ)) ^ 2) := by
  have : Fact p.Prime := ⟨hp⟩
  constructor
  · have hpoly := (wolstenholme_poly_properties hp (by omega)).right.right.right hp5
    rw [(prod_C_sub_X_coeffs (Finset.Icc 1 (p - 1))).right.left] at hpoly
    exact dvd_neg.mp hpoly
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [zmod_sum_Icc_erase_prod_sq (by omega), zmod_sum_Icc_inv_sq_eq_zero hp hp5, mul_zero]

private theorem wolstenholme_block_mod_prime_cube {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (r : ℕ) :
    (∏ k ∈ Finset.Icc 1 (p - 1), (r * p + k)) ≡ (p - 1).factorial [MOD p ^ 3] := by
  let H : Polynomial ℤ := ∏ k ∈ Finset.Icc 1 (p - 1), (Polynomial.C (k : ℤ) - Polynomial.X)
  obtain ⟨_, hc0, hmid, hc1_dvd⟩ := wolstenholme_poly_properties hp (by omega)
  have hc1_p2 := hc1_dvd hp5
  have heval_eq : H.eval (-(r : ℤ) * (p : ℤ)) =
      ((∏ k ∈ Finset.Icc 1 (p - 1), (r * p + k) : ℕ) : ℤ) := by
    dsimp only [H]
    rw [Polynomial.eval_prod, Nat.cast_prod]
    refine Finset.prod_congr rfl fun k _ => ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X, Nat.cast_add,
      Nat.cast_mul]
    ring
  have hmodZ : H.eval (-(r : ℤ) * (p : ℤ)) ≡ H.coeff 0 [ZMOD (p : ℤ) ^ 3] := by
    refine (poly_eval_mul_modEq_cube H (-(r : ℤ)) (p : ℤ)).trans ?_
    rw [Int.modEq_iff_dvd]
    have hsub : H.coeff 0 - (H.coeff 0 + H.coeff 1 * (-(r : ℤ) * (p : ℤ)) +
        H.coeff 2 * (-(r : ℤ) * (p : ℤ)) ^ 2) =
        -(H.coeff 1 * (-(r : ℤ) * (p : ℤ)) + H.coeff 2 * (-(r : ℤ) * (p : ℤ)) ^ 2) := by ring
    rw [hsub]
    refine dvd_neg.mpr (dvd_add ?_ ?_)
    · obtain ⟨q, hq⟩ := hc1_p2
      exact ⟨-q * (r : ℤ), by rw [hq]; ring⟩
    · obtain ⟨q, hq⟩ := hmid 2 (by decide) (by omega)
      exact ⟨q * (r : ℤ) ^ 2, by rw [hq]; ring⟩
  rw [heval_eq, hc0] at hmodZ
  have hcast : ((p : ℤ) ^ 3) = ((p ^ 3 : ℕ) : ℤ) := by norm_cast
  rw [hcast, Int.natCast_modEq_iff] at hmodZ
  exact hmodZ

private def wolstenholmeBlocks (p m : ℕ) : ℕ :=
  ∏ r ∈ Finset.range m, ∏ k ∈ Finset.Icc 1 (p - 1), (r * p + k)

private theorem factorial_mul_prime_split (p m : ℕ) (hp : 1 ≤ p) :
    (m * p).factorial = p ^ m * m.factorial * wolstenholmeBlocks p m := by
  induction m with
  | zero => simp [wolstenholmeBlocks]
  | succ m ih =>
    rw [wolstenholmeBlocks, Finset.prod_range_succ]
    have hmp : (m + 1) * p = (m * p + (p - 1)) + 1 := by
      have : (m + 1) * p = m * p + p := by ring
      omega
    rw [hmp, Nat.factorial_succ, factorial_add_eq_mul_prod_Icc (m * p) (p - 1), ih,
      Nat.factorial_succ, pow_succ]
    have hfac : m * p + (p - 1) + 1 = (m + 1) * p := hmp.symm
    rw [hfac, wolstenholmeBlocks]
    ring

private theorem factorial_mul_prime_pred_split (p m : ℕ) (hp : 1 ≤ p) (hm : 1 ≤ m) :
    (m * p - 1).factorial = p ^ (m - 1) * (m - 1).factorial * wolstenholmeBlocks p m := by
  have hmp_pos : 0 < m * p := mul_pos hm hp
  apply Nat.eq_of_mul_eq_mul_left hmp_pos
  have h1 : m * p * (m * p - 1).factorial = (m * p).factorial :=
    Nat.mul_factorial_pred hmp_pos.ne'
  rw [h1, factorial_mul_prime_split p m hp]
  have hp_pow : p ^ m = p * p ^ (m - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ, mul_comm]
  have hm_fac : m.factorial = m * (m - 1).factorial := (Nat.mul_factorial_pred (by omega)).symm
  rw [hp_pow, hm_fac]
  ring

private theorem coprime_factorial_pred_pow_prime {p : ℕ} (hp : p.Prime) (a k : ℕ) :
    Nat.Coprime ((p - 1).factorial ^ a) (p ^ k) := by
  have hcop1 : Nat.Coprime (p - 1).factorial p := by
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    intro hdvd
    have hle := hp.dvd_factorial.mp hdvd
    have := hp.two_le
    omega
  exact (hcop1.pow_left a).pow_right k

private theorem modEq_prime_cube_of_block_mul {p a b x y : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hba : b ≤ a)
    (hident : wolstenholmeBlocks p b * wolstenholmeBlocks p (a - b) * x =
      wolstenholmeBlocks p a * y) :
    x ≡ y [MOD p ^ 3] := by
  have hP_mod : ∀ m : ℕ, wolstenholmeBlocks p m ≡ (p - 1).factorial ^ m [MOD p ^ 3] := by
    intro m
    induction m with
    | zero => simp [wolstenholmeBlocks, Nat.ModEq]
    | succ m ih =>
      rw [wolstenholmeBlocks, Finset.prod_range_succ, pow_succ]
      exact ih.mul (wolstenholme_block_mod_prime_cube hp hp5 m)
  have hmod_lhs : wolstenholmeBlocks p b * wolstenholmeBlocks p (a - b) * x ≡
      (p - 1).factorial ^ a * x [MOD p ^ 3] := by
    have h1 := ((hP_mod b).mul (hP_mod (a - b))).mul_right x
    rwa [← pow_add, Nat.add_sub_cancel' hba] at h1
  have hmod_rhs : wolstenholmeBlocks p a * y ≡ (p - 1).factorial ^ a * y [MOD p ^ 3] :=
    (hP_mod a).mul_right y
  exact Nat.ModEq.cancel_left_of_coprime (coprime_factorial_pred_pow_prime hp a 3).symm
    (hmod_lhs.symm.trans (hident ▸ hmod_rhs))

/-- **Ljunggren's (1952) `mod p³` Binomial Supercongruence:** for every prime `5 ≤ p` and all
`a b : ℕ`, `(a * p).choose (b * p) ≡ a.choose b [MOD p ^ 3]`. -/
theorem ljunggren_choose_mod_prime_cube {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (a b : ℕ) :
    (a * p).choose (b * p) ≡ a.choose b [MOD p ^ 3] := by
  by_cases hba : b ≤ a
  · refine modEq_prime_cube_of_block_mul hp hp5 hba ?_
    have hch_ap : (a * p).choose (b * p) * (b * p).factorial * ((a - b) * p).factorial =
        (a * p).factorial := by
      have hsub : a * p - b * p = (a - b) * p := (Nat.sub_mul a b p).symm
      rw [← hsub]
      exact Nat.choose_mul_factorial_mul_factorial (Nat.mul_le_mul_right p hba)
    have hch_a : a.choose b * b.factorial * (a - b).factorial = a.factorial :=
      Nat.choose_mul_factorial_mul_factorial hba
    rw [factorial_mul_prime_split p b hp.pos, factorial_mul_prime_split p (a - b) hp.pos,
      factorial_mul_prime_split p a hp.pos] at hch_ap
    have hpos : 0 < p ^ a * (b.factorial * (a - b).factorial) :=
      mul_pos (Nat.pow_pos hp.pos) (mul_pos (Nat.factorial_pos b) (Nat.factorial_pos (a - b)))
    apply Nat.eq_of_mul_eq_mul_left hpos
    have hpow : p ^ a = p ^ b * p ^ (a - b) := by rw [← pow_add, Nat.add_sub_cancel' hba]
    calc p ^ a * (b.factorial * (a - b).factorial) *
          (wolstenholmeBlocks p b * wolstenholmeBlocks p (a - b) * (a * p).choose (b * p))
        = (a * p).choose (b * p) * (p ^ b * b.factorial * wolstenholmeBlocks p b) *
            (p ^ (a - b) * (a - b).factorial * wolstenholmeBlocks p (a - b)) := by
          rw [hpow]; ring
      _ = p ^ a * a.factorial * wolstenholmeBlocks p a := hch_ap
      _ = p ^ a * (a.choose b * b.factorial * (a - b).factorial) * wolstenholmeBlocks p a := by
          rw [← hch_a]
      _ = p ^ a * (b.factorial * (a - b).factorial) * (wolstenholmeBlocks p a * a.choose b) := by
          ring
  · have hlt : a < b := Nat.lt_of_not_ge hba
    have hltp : a * p < b * p := Nat.mul_lt_mul_of_pos_right hlt hp.pos
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.choose_eq_zero_of_lt hltp]

/-- **Glaisher's (1900) `mod p³` Binomial Supercongruence:** for every prime `5 ≤ p` and all
`1 ≤ a, 1 ≤ b`, `(a * p - 1).choose (b * p - 1) ≡ (a - 1).choose (b - 1) [MOD p ^ 3]`. -/
theorem glaisher_choose_pred_mod_prime_cube {p a b : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (a * p - 1).choose (b * p - 1) ≡ (a - 1).choose (b - 1) [MOD p ^ 3] := by
  by_cases hba : b ≤ a
  · refine modEq_prime_cube_of_block_mul hp hp5 hba ?_
    have hle_pred : b * p - 1 ≤ a * p - 1 := Nat.sub_le_sub_right (Nat.mul_le_mul_right p hba) 1
    have hch_ap : (a * p - 1).choose (b * p - 1) *
        (b * p - 1).factorial * ((a - b) * p).factorial = (a * p - 1).factorial := by
      have hsub : (a * p - 1) - (b * p - 1) = (a - b) * p := by
        have hbp1 : 1 ≤ b * p := mul_pos hb hp.pos
        have hle : b * p ≤ a * p := Nat.mul_le_mul_right p hba
        have hsm : a * p - b * p = (a - b) * p := (Nat.sub_mul a b p).symm
        omega
      rw [← hsub]
      exact Nat.choose_mul_factorial_mul_factorial hle_pred
    have hch_a : (a - 1).choose (b - 1) * (b - 1).factorial * (a - b).factorial =
        (a - 1).factorial := by
      have hsub : (a - 1) - (b - 1) = a - b := by omega
      rw [← hsub]
      exact Nat.choose_mul_factorial_mul_factorial (by omega)
    rw [factorial_mul_prime_pred_split p b hp.pos hb,
      factorial_mul_prime_split p (a - b) hp.pos,
      factorial_mul_prime_pred_split p a hp.pos ha] at hch_ap
    have hpos : 0 < p ^ (a - 1) * ((b - 1).factorial * (a - b).factorial) :=
      mul_pos (Nat.pow_pos hp.pos)
        (mul_pos (Nat.factorial_pos (b - 1)) (Nat.factorial_pos (a - b)))
    apply Nat.eq_of_mul_eq_mul_left hpos
    have hpow : p ^ (a - 1) = p ^ (b - 1) * p ^ (a - b) := by
      rw [← pow_add]; congr 1; omega
    calc p ^ (a - 1) * ((b - 1).factorial * (a - b).factorial) *
          (wolstenholmeBlocks p b * wolstenholmeBlocks p (a - b) * (a * p - 1).choose (b * p - 1))
        = (a * p - 1).choose (b * p - 1) *
            (p ^ (b - 1) * (b - 1).factorial * wolstenholmeBlocks p b) *
            (p ^ (a - b) * (a - b).factorial * wolstenholmeBlocks p (a - b)) := by
          rw [hpow]; ring
      _ = p ^ (a - 1) * (a - 1).factorial * wolstenholmeBlocks p a := hch_ap
      _ = p ^ (a - 1) * ((a - 1).choose (b - 1) * (b - 1).factorial * (a - b).factorial) *
            wolstenholmeBlocks p a := by rw [← hch_a]
      _ = p ^ (a - 1) * ((b - 1).factorial * (a - b).factorial) *
            (wolstenholmeBlocks p a * (a - 1).choose (b - 1)) := by ring
  · have hlt : a - 1 < b - 1 := by omega
    have hltp : a * p - 1 < b * p - 1 := by
      have : a * p < b * p := Nat.mul_lt_mul_of_pos_right (by omega) hp.pos
      have : 1 ≤ a * p := mul_pos ha hp.pos
      omega
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.choose_eq_zero_of_lt hltp]

/-- **Babbage's (`p ≥ 3`, `mod p²`) & Wolstenholme's (`p ≥ 5`, `mod p³`) Binomial Theorems.** -/
theorem babbage_and_wolstenholme_binomial :
    (∀ p : ℕ, p.Prime → 3 ≤ p → p ^ 2 ∣ (2 * p - 1).choose (p - 1) - 1) ∧
    (∀ p : ℕ, p.Prime → 5 ≤ p →
      p ^ 3 ∣ (2 * p - 1).choose (p - 1) - 1 ∧ (2 * p).choose p ≡ 2 [MOD p ^ 3]) := by
  refine ⟨?_, ?_⟩
  · intro p hp hp3
    let H : Polynomial ℤ := ∏ k ∈ Finset.Icc 1 (p - 1), (Polynomial.C (k : ℤ) - Polynomial.X)
    obtain ⟨_, hc0, hmid, _⟩ := wolstenholme_poly_properties hp hp3
    have heval : H.eval (-1 * (p : ℤ)) = ((∏ k ∈ Finset.Icc 1 (p - 1), (p + k) : ℕ) : ℤ) := by
      dsimp only [H]
      rw [Polynomial.eval_prod, Nat.cast_prod]
      refine Finset.prod_congr rfl fun k _ => ?_
      simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X, Nat.cast_add]
      ring
    have hmodZ : H.eval (-1 * (p : ℤ)) ≡ H.coeff 0 [ZMOD (p : ℤ) ^ 2] := by
      refine ((poly_eval_mul_modEq_cube H (-1) (p : ℤ)).of_dvd
        (pow_dvd_pow (p : ℤ) (by decide : 2 ≤ 3))).trans ?_
      rw [Int.modEq_iff_dvd]
      have hsub : H.coeff 0 - (H.coeff 0 + H.coeff 1 * (-1 * (p : ℤ)) +
          H.coeff 2 * (-1 * (p : ℤ)) ^ 2) =
          H.coeff 1 * (p : ℤ) - H.coeff 2 * (p : ℤ) ^ 2 := by ring
      rw [hsub]
      obtain ⟨q, hq⟩ := hmid 1 le_rfl (by omega)
      exact ⟨q - H.coeff 2, by rw [hq]; ring⟩
    rw [heval, hc0] at hmodZ
    have hblock : ∏ k ∈ Finset.Icc 1 (p - 1), (p + k) ≡ (p - 1).factorial [MOD p ^ 2] := by
      have hcast : ((p : ℤ) ^ 2) = ((p ^ 2 : ℕ) : ℤ) := by norm_cast
      rwa [hcast, Int.natCast_modEq_iff] at hmodZ
    have hch_prod : (2 * p - 1).choose (p - 1) * (p - 1).factorial =
        ∏ k ∈ Finset.Icc 1 (p - 1), (p + k) := by
      have h1 := Nat.choose_mul_factorial_mul_factorial (n := 2 * p - 1) (k := p - 1) (by omega)
      have hsub : 2 * p - 1 - (p - 1) = p := by omega
      have h2p1 : 2 * p - 1 = p + (p - 1) := by omega
      have hfac_eq : (2 * p - 1).factorial = p.factorial * ∏ k ∈ Finset.Icc 1 (p - 1), (p + k) := by
        rw [h2p1, factorial_add_eq_mul_prod_Icc]
      rw [hsub, hfac_eq] at h1
      apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos p)
      calc (2 * p - 1).choose (p - 1) * (p - 1).factorial * p.factorial
          = p.factorial * ∏ k ∈ Finset.Icc 1 (p - 1), (p + k) := h1
        _ = (∏ k ∈ Finset.Icc 1 (p - 1), (p + k)) * p.factorial := by ring
    have hmod_mul : (2 * p - 1).choose (p - 1) * (p - 1).factorial ≡
        1 * (p - 1).factorial [MOD p ^ 2] := by
      rw [hch_prod, one_mul]; exact hblock
    have hcop : Nat.Coprime (p - 1).factorial (p ^ 2) := by
      simpa using coprime_factorial_pred_pow_prime hp 1 2
    have hmod1 : (2 * p - 1).choose (p - 1) ≡ 1 [MOD p ^ 2] :=
      Nat.ModEq.cancel_right_of_coprime hcop.symm hmod_mul
    have hge1 : 1 ≤ (2 * p - 1).choose (p - 1) := Nat.choose_pos (by omega)
    exact (Nat.modEq_iff_dvd' hge1).mp hmod1.symm
  · intro p hp hp5
    have hgl := glaisher_choose_pred_mod_prime_cube (p := p) (a := 2) (b := 1) hp hp5
      (by decide) le_rfl
    have hlj := ljunggren_choose_mod_prime_cube hp hp5 2 1
    simp only [one_mul, Nat.sub_self, Nat.choose_zero_right, Nat.choose_one_right] at hgl hlj
    have hge1 : 1 ≤ (2 * p - 1).choose (p - 1) := Nat.choose_pos (by omega)
    exact ⟨(Nat.modEq_iff_dvd' hge1).mp hgl.symm, hlj⟩

private theorem natDegree_prod_C_sub_X_le (s : Finset ℕ) (g : ℕ → ℤ) :
    (∏ j ∈ s, (Polynomial.C (g j) - Polynomial.X)).natDegree ≤ s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    calc ((Polynomial.C (g a) - Polynomial.X) *
            ∏ j ∈ s, (Polynomial.C (g j) - Polynomial.X)).natDegree
        ≤ (Polynomial.C (g a) - Polynomial.X).natDegree +
            (∏ j ∈ s, (Polynomial.C (g j) - Polynomial.X)).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ 1 + s.card := Nat.add_le_add
          (le_trans (Polynomial.natDegree_sub_le _ _)
            (by simp only [Polynomial.natDegree_C, Polynomial.natDegree_X]; omega)) ih
      _ = s.card + 1 := Nat.add_comm 1 s.card

private theorem prod_C_two_mul_sub_X_coeff (s : Finset ℕ) (r : ℕ) (hr : r ≤ s.card) :
    (∏ j ∈ s, (Polynomial.C ((2 : ℤ) * (j : ℤ)) - Polynomial.X)).coeff r =
      (2 : ℤ) ^ (s.card - r) * (∏ j ∈ s, (Polynomial.C (j : ℤ) - Polynomial.X)).coeff r := by
  induction s using Finset.induction_on generalizing r with
  | empty =>
    have hr0 : r = 0 := by simpa using hr
    subst hr0; simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    rw [Finset.card_insert_of_notMem ha] at hr ⊢
    cases r with
    | zero =>
      simp only [Nat.sub_zero, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_mul_zero, sub_zero]
      rw [ih 0 (Nat.zero_le _), Nat.sub_zero, pow_succ]
      ring
    | succ r =>
      simp only [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
      have hle_r : r ≤ s.card := Nat.succ_le_succ_iff.mp hr
      rw [ih r hle_r]
      by_cases hlt : r + 1 ≤ s.card
      · rw [ih (r + 1) hlt]
        have hexp : s.card + 1 - (r + 1) = (s.card - (r + 1)) + 1 := by omega
        have hexp2 : s.card + 1 - (r + 1) = s.card - r := by omega
        rw [hexp2]
        have hpow : (2 : ℤ) ^ (s.card - r) = 2 * (2 : ℤ) ^ (s.card - (r + 1)) := by
          rw [← hexp2, hexp, pow_succ, mul_comm]
        rw [hpow]
        ring
      · have hgt : s.card < r + 1 := by omega
        have hdeg1 := natDegree_prod_C_sub_X_le s (fun j => (2 : ℤ) * (j : ℤ))
        have hdeg2 := natDegree_prod_C_sub_X_le s (fun j => (j : ℤ))
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg1 hgt),
          Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg2 hgt)]
        have hexp2 : s.card + 1 - (r + 1) = s.card - r := by omega
        rw [hexp2]
        ring

/-- **Morley's `mod p³` Central Binomial Congruence** (1895): for every prime `5 ≤ p`,
`(-1) ^ ((p - 1) / 2) * C(p - 1, (p - 1) / 2) ≡ 4 ^ (p - 1) [ZMOD p ^ 3]`. -/
theorem morley_congruence {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    (-1 : ℤ) ^ ((p - 1) / 2) * ((p - 1).choose ((p - 1) / 2) : ℤ) ≡
      (4 : ℤ) ^ (p - 1) [ZMOD (p : ℤ) ^ 3] := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  let m : ℕ := (p - 1) / 2
  have h2m : 2 * m = p - 1 := by obtain ⟨t, rfl⟩ := hp_odd; dsimp only [m]; omega
  have hm2 : 2 ≤ m := by omega
  let M : ℤ := (-1 : ℤ) ^ m * ((p - 1).choose m : ℤ)
  let x : ℤ := (2 : ℤ) ^ (p - 1) - 1
  have hpx : (p : ℤ) ∣ x := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h2ne : (2 : ZMod p) ≠ 0 := fun h0 => by
      have h2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
      have := Nat.le_of_dvd (by decide) h2
      omega
    dsimp only [x]
    push_cast
    rw [ZMod.pow_card_sub_one_eq_one h2ne, sub_self]
  let H : Polynomial ℤ := ∏ j ∈ Finset.Icc 1 m, (Polynomial.C (j : ℤ) - Polynomial.X)
  let K : Polynomial ℤ := ∏ j ∈ Finset.Icc 1 m, (Polynomial.C ((2 : ℤ) * (j : ℤ)) - Polynomial.X)
  let a₀ : ℤ := H.coeff 0
  let a₁ : ℤ := -H.coeff 1
  let a₂ : ℤ := H.coeff 2
  have hcard_m : (Finset.Icc 1 m).card = m := by simp [Nat.card_Icc]
  have ha₀_eq : a₀ = (m.factorial : ℤ) := by
    dsimp only [a₀, H]
    rw [(prod_C_sub_X_coeffs (Finset.Icc 1 m)).left, ← prod_Icc_one_eq_factorial m, Nat.cast_prod]
  have hcentral : ∀ x : ℕ, m.factorial * x = (2 * m).factorial →
      m.factorial * (2 * m).choose m = x := by
    intro x hx
    have h1 := Nat.choose_mul_factorial_mul_factorial (n := 2 * m) (k := m) (by omega)
    have hsub : 2 * m - m = m := by omega
    rw [hsub] at h1
    apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos m)
    calc m.factorial * (m.factorial * (2 * m).choose m)
        = (2 * m).choose m * m.factorial * m.factorial := by ring
      _ = (2 * m).factorial := h1
      _ = m.factorial * x := hx.symm
  -- Exact identity (1): H.eval p = a₀ * M
  have hH_eval : H.eval (p : ℤ) = a₀ * M := by
    dsimp only [H]
    rw [Polynomial.eval_prod]
    have hprod_neg : ∏ j ∈ Finset.Icc 1 m, ((j : ℤ) - (p : ℤ)) =
        (-1 : ℤ) ^ m * ∏ j ∈ Finset.Icc 1 m, ((p - j : ℕ) : ℤ) := by
      have h1 : ∏ j ∈ Finset.Icc 1 m, ((j : ℤ) - (p : ℤ)) =
          ∏ j ∈ Finset.Icc 1 m, (-1 * ((p - j : ℕ) : ℤ)) := by
        refine Finset.prod_congr rfl fun j hj => ?_
        have hj' := Finset.mem_Icc.mp hj
        rw [Nat.cast_sub (by omega)]; ring
      rw [h1, Finset.prod_mul_distrib, Finset.prod_const, hcard_m]
    have hprod_nat : m.factorial * ∏ j ∈ Finset.Icc 1 m, (p - j) = (2 * m).factorial := by
      have hbij : ∏ j ∈ Finset.Icc 1 m, (p - j) = ∏ k ∈ Finset.Icc (m + 1) (2 * m), k := by
        rw [← Finset.prod_image (f := fun k : ℕ => k) (g := fun j => p - j)
          (injOn_sub_Icc (by omega)), image_sub_Icc (by omega) (by omega)]
        congr 1; ext k; simp only [Finset.mem_Icc]; omega
      rw [hbij, ← prod_Icc_one_eq_factorial m, ← prod_Icc_one_eq_factorial (2 * m)]
      have hu : Finset.Icc 1 (2 * m) = Finset.Icc 1 m ∪ Finset.Icc (m + 1) (2 * m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hd : Disjoint (Finset.Icc 1 m) (Finset.Icc (m + 1) (2 * m)) := by
        rw [Finset.disjoint_left]; intro k hk1 hk2
        have := Finset.mem_Icc.mp hk1; have := Finset.mem_Icc.mp hk2; omega
      rw [hu, Finset.prod_union hd]
    have hch : m.factorial * ((2 * m).choose m) = ∏ j ∈ Finset.Icc 1 m, (p - j) :=
      hcentral _ hprod_nat
    simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
    rw [hprod_neg, ← Nat.cast_prod, ← hch, Nat.cast_mul, h2m, ha₀_eq]
    dsimp only [M]
    ring
  -- Exact identity (2): 2 ^ m * K.eval p = a₀ * M
  have hK_eval : (2 : ℤ) ^ m * K.eval (p : ℤ) = a₀ * M := by
    dsimp only [K]
    rw [Polynomial.eval_prod]
    have hprod_neg : ∏ j ∈ Finset.Icc 1 m, ((2 * j : ℤ) - (p : ℤ)) =
        (-1 : ℤ) ^ m * ∏ j ∈ Finset.Icc 1 m, ((p - 2 * j : ℕ) : ℤ) := by
      have h1 : ∏ j ∈ Finset.Icc 1 m, ((2 * j : ℤ) - (p : ℤ)) =
          ∏ j ∈ Finset.Icc 1 m, (-1 * ((p - 2 * j : ℕ) : ℤ)) := by
        refine Finset.prod_congr rfl fun j hj => ?_
        have hj' := Finset.mem_Icc.mp hj
        rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]; ring
      rw [h1, Finset.prod_mul_distrib, Finset.prod_const, hcard_m]
    have heven_odd : (2 ^ m * m.factorial) * ∏ j ∈ Finset.Icc 1 m, (p - 2 * j) =
        (2 * m).factorial := by
      have heven : 2 ^ m * m.factorial = ∏ j ∈ Finset.Icc 1 m, (2 * j) := by
        rw [← prod_Icc_one_eq_factorial m, Finset.prod_mul_distrib, Finset.prod_const, hcard_m]
      rw [heven, ← prod_Icc_one_eq_factorial (2 * m)]
      let E := (Finset.Icc 1 (2 * m)).filter Even
      let O := (Finset.Icc 1 (2 * m)).filter Odd
      have hu : Finset.Icc 1 (2 * m) = E ∪ O := by
        ext k; simp only [E, O, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hk; rcases Nat.even_or_odd k with he | ho
          · exact Or.inl ⟨hk, he⟩
          · exact Or.inr ⟨hk, ho⟩
        · rintro (⟨hk, _⟩ | ⟨hk, _⟩) <;> exact hk
      have hd : Disjoint E O := by
        rw [Finset.disjoint_filter]; intro k _ he ho
        exact (Nat.not_odd_iff_even.mpr he) ho
      have hE : ∏ j ∈ Finset.Icc 1 m, (2 * j) = ∏ k ∈ E, k := by
        refine Finset.prod_bij (fun j _ => 2 * j) ?_ ?_ ?_ ?_
        · intro j hj; have := Finset.mem_Icc.mp hj
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ⟨j, by ring⟩⟩
        · intro j₁ _ j₂ _ h; omega
        · intro k hk
          have hk' := Finset.mem_filter.mp hk
          have hk_icc := Finset.mem_Icc.mp hk'.left
          obtain ⟨j, rfl⟩ := hk'.right
          exact ⟨j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by ring⟩
        · intro _ _; rfl
      have hO : ∏ j ∈ Finset.Icc 1 m, (p - 2 * j) = ∏ k ∈ O, k := by
        refine Finset.prod_bij (fun j _ => p - 2 * j) ?_ ?_ ?_ ?_
        · intro j hj; have := Finset.mem_Icc.mp hj
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
            ⟨m - j, by omega⟩⟩
        · intro j₁ hj₁ j₂ hj₂ h
          have := Finset.mem_Icc.mp hj₁; have := Finset.mem_Icc.mp hj₂; omega
        · intro k hk
          have hk' := Finset.mem_filter.mp hk
          have hk_icc := Finset.mem_Icc.mp hk'.left
          obtain ⟨t, rfl⟩ := hk'.right
          exact ⟨m - t, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro _ _; rfl
      rw [hE, hO, ← Finset.prod_union hd, ← hu]
    have hch : m.factorial * (2 * m).choose m = 2 ^ m * ∏ j ∈ Finset.Icc 1 m, (p - 2 * j) :=
      hcentral _ (by rw [← heven_odd]; ring)
    simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
    rw [hprod_neg, ← Nat.cast_prod]
    have hchZ : (m.factorial : ℤ) * ((2 * m).choose m : ℤ) =
        (2 : ℤ) ^ m * ((∏ j ∈ Finset.Icc 1 m, (p - 2 * j) : ℕ) : ℤ) := by exact_mod_cast hch
    rw [h2m] at hchZ
    rw [ha₀_eq]; dsimp only [M]
    calc (2 : ℤ) ^ m * ((-1 : ℤ) ^ m * ((∏ j ∈ Finset.Icc 1 m, (p - 2 * j) : ℕ) : ℤ))
        = (-1 : ℤ) ^ m * ((2 : ℤ) ^ m * ((∏ j ∈ Finset.Icc 1 m, (p - 2 * j) : ℕ) : ℤ)) := by ring
      _ = (-1 : ℤ) ^ m * ((m.factorial : ℤ) * ((p - 1).choose m : ℤ)) := by rw [← hchZ]
      _ = (m.factorial : ℤ) * ((-1 : ℤ) ^ m * ((p - 1).choose m : ℤ)) := by ring
  -- Truncation of H.eval p and K.eval p modulo p^3
  have heq1 : a₀ * M ≡ a₀ - a₁ * (p : ℤ) + a₂ * (p : ℤ) ^ 2 [ZMOD (p : ℤ) ^ 3] := by
    have h := poly_eval_mul_modEq_cube H 1 (p : ℤ)
    rw [one_mul, hH_eval] at h
    convert h using 1
    dsimp only [a₀, a₁, a₂]; ring
  have heq2 : 4 * a₀ * M ≡ (1 + x) * (4 * a₀ - 2 * a₁ * (p : ℤ) + a₂ * (p : ℤ) ^ 2)
      [ZMOD (p : ℤ) ^ 3] := by
    have hK_mod : K.eval (p : ℤ) ≡
        (2 : ℤ) ^ m * a₀ - (2 : ℤ) ^ (m - 1) * a₁ * (p : ℤ) +
          (2 : ℤ) ^ (m - 2) * a₂ * (p : ℤ) ^ 2 [ZMOD (p : ℤ) ^ 3] := by
      have hk0 : K.coeff 0 = (2 : ℤ) ^ m * a₀ := by
        have := prod_C_two_mul_sub_X_coeff (Finset.Icc 1 m) 0 (by omega)
        simpa [K, H, a₀, hcard_m] using this
      have hk1 : K.coeff 1 = -((2 : ℤ) ^ (m - 1) * a₁) := by
        have := prod_C_two_mul_sub_X_coeff (Finset.Icc 1 m) 1 (by omega)
        rw [hcard_m] at this
        change K.coeff 1 = (2 : ℤ) ^ (m - 1) * H.coeff 1 at this
        rw [this]; dsimp only [a₁]; ring
      have hk2 : K.coeff 2 = (2 : ℤ) ^ (m - 2) * a₂ := by
        have := prod_C_two_mul_sub_X_coeff (Finset.Icc 1 m) 2 (by omega)
        simpa [K, H, a₂, hcard_m] using this
      have h := poly_eval_mul_modEq_cube K 1 (p : ℤ)
      rw [one_mul, hk0, hk1, hk2] at h
      convert h using 1
      ring
    have hmul := hK_mod.mul_left (4 * (2 : ℤ) ^ m)
    have hlhs : 4 * (2 : ℤ) ^ m * K.eval (p : ℤ) = 4 * a₀ * M := by
      calc 4 * (2 : ℤ) ^ m * K.eval (p : ℤ) = 4 * ((2 : ℤ) ^ m * K.eval (p : ℤ)) := by ring
        _ = 4 * (a₀ * M) := by rw [hK_eval]
        _ = 4 * a₀ * M := by ring
    have h2pow_2m : (2 : ℤ) ^ m * (2 : ℤ) ^ m = 1 + x := by
      dsimp only [x]; rw [← pow_add, ← two_mul, h2m]; ring
    have hpow1 : (2 : ℤ) ^ m = 2 * (2 : ℤ) ^ (m - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ m), pow_succ, mul_comm]
    have hpow2 : (2 : ℤ) ^ m = 4 * (2 : ℤ) ^ (m - 2) := by
      have : (2 : ℤ) ^ (m - 2 + 2) = (2 : ℤ) ^ (m - 2) * 4 := by
        rw [pow_add]; norm_num
      rw [Nat.sub_add_cancel hm2] at this
      linarith
    have hrhs : 4 * (2 : ℤ) ^ m * ((2 : ℤ) ^ m * a₀ - (2 : ℤ) ^ (m - 1) * a₁ * (p : ℤ) +
          (2 : ℤ) ^ (m - 2) * a₂ * (p : ℤ) ^ 2) =
        (1 + x) * (4 * a₀ - 2 * a₁ * (p : ℤ) + a₂ * (p : ℤ) ^ 2) := by
      calc 4 * (2 : ℤ) ^ m * ((2 : ℤ) ^ m * a₀ - (2 : ℤ) ^ (m - 1) * a₁ * (p : ℤ) +
              (2 : ℤ) ^ (m - 2) * a₂ * (p : ℤ) ^ 2)
          = (2 : ℤ) ^ m * (4 * (2 : ℤ) ^ m * a₀ - 2 * (2 * (2 : ℤ) ^ (m - 1)) * a₁ * (p : ℤ) +
              (4 * (2 : ℤ) ^ (m - 2)) * a₂ * (p : ℤ) ^ 2) := by ring
        _ = (2 : ℤ) ^ m * (2 : ℤ) ^ m * (4 * a₀ - 2 * a₁ * (p : ℤ) + a₂ * (p : ℤ) ^ 2) := by
            rw [← hpow1, ← hpow2]; ring
        _ = (1 + x) * (4 * a₀ - 2 * a₁ * (p : ℤ) + a₂ * (p : ℤ) ^ 2) := by rw [h2pow_2m]
    rwa [hlhs, hrhs] at hmul
  -- Key relation mod p: 2 * a₀ * a₂ ≡ a₁ ^ 2 [ZMOD p]
  have hrel_a2 : (p : ℤ) ∣ 2 * a₀ * a₂ - a₁ ^ 2 := by
    have hcoeff := (prod_C_sub_X_coeffs (Finset.Icc 1 m)).right.right
    have hsq_eq : 2 * a₀ * a₂ - a₁ ^ 2 =
        -(∑ k ∈ Finset.Icc 1 m, (∏ j ∈ (Finset.Icc 1 m).erase k, (j : ℤ)) ^ 2) := by
      dsimp only [a₀, a₁, a₂]; linarith
    rw [hsq_eq, dvd_neg, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [zmod_sum_Icc_erase_prod_sq (by omega)]
    have hhalf_zero : ∑ k ∈ Finset.Icc 1 m, ((k : ZMod p)⁻¹) ^ 2 = 0 := by
      have h2ne : (2 : ZMod p) ≠ 0 := fun h0 => by
        have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp h0); omega
      have h2sum : (2 : ZMod p) * ∑ k ∈ Finset.Icc 1 m, ((k : ZMod p)⁻¹) ^ 2 = 0 := by
        have hupper : ∑ k ∈ Finset.Icc (m + 1) (p - 1), ((k : ZMod p)⁻¹) ^ 2 =
            ∑ k ∈ Finset.Icc 1 m, ((k : ZMod p)⁻¹) ^ 2 := by
          have himg : Finset.Icc (m + 1) (p - 1) = (Finset.Icc 1 m).image (fun k => p - k) := by
            rw [image_sub_Icc (by omega) (by omega)]; congr 1; omega
          rw [himg, Finset.sum_image (injOn_sub_Icc (by omega))]
          refine Finset.sum_congr rfl fun k hk => ?_
          have hk' := Finset.mem_Icc.mp hk
          have hneg : ((p - k : ℕ) : ZMod p) = -(k : ZMod p) := by
            rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
          rw [hneg, inv_neg, neg_sq]
        have hu : Finset.Icc 1 (p - 1) = Finset.Icc 1 m ∪ Finset.Icc (m + 1) (p - 1) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        have hd : Disjoint (Finset.Icc 1 m) (Finset.Icc (m + 1) (p - 1)) := by
          rw [Finset.disjoint_left]; intro k hk1 hk2
          have := Finset.mem_Icc.mp hk1; have := Finset.mem_Icc.mp hk2; omega
        have hfull := zmod_sum_Icc_inv_sq_eq_zero hp hp5
        rw [hu, Finset.sum_union hd, hupper, ← two_mul] at hfull
        exact hfull
      exact (mul_eq_zero.mp h2sum).resolve_left h2ne
    rw [hhalf_zero, mul_zero]
  -- Eliminate a₁ and a₂ modulo p^3
  obtain ⟨t, ht⟩ := hpx
  have ha1_mod : (p : ℤ) ∣ a₁ + 2 * a₀ * t := by
    have hdiff := (heq2.of_dvd (pow_dvd_pow (p : ℤ) (by decide : 2 ≤ 3))).sub
      ((heq1.of_dvd (pow_dvd_pow (p : ℤ) (by decide : 2 ≤ 3))).mul_left 4)
    have h0 : 4 * a₀ * M - 4 * (a₀ * M) = 0 := by ring
    rw [h0] at hdiff
    have hdiv2 : (p : ℤ) ^ 2 ∣
        (1 + x) * (4 * a₀ - 2 * a₁ * (p : ℤ) + a₂ * (p : ℤ) ^ 2) -
          4 * (a₀ - a₁ * (p : ℤ) + a₂ * (p : ℤ) ^ 2) :=
      Int.modEq_zero_iff_dvd.mp hdiff.symm
    have hsimp : (1 + x) * (4 * a₀ - 2 * a₁ * (p : ℤ) + a₂ * (p : ℤ) ^ 2) -
          4 * (a₀ - a₁ * (p : ℤ) + a₂ * (p : ℤ) ^ 2) =
        2 * (p : ℤ) * (a₁ + 2 * a₀ * t) +
          (p : ℤ) ^ 2 * (-2 * t * a₁ + (t * (p : ℤ) - 3) * a₂) := by
      rw [ht]; ring
    rw [hsimp] at hdiv2
    have hdiv3 : (p : ℤ) ^ 2 ∣ 2 * (p : ℤ) * (a₁ + 2 * a₀ * t) := by
      have h1 := dvd_sub hdiv2 (dvd_mul_right ((p : ℤ) ^ 2) (-2 * t * a₁ + (t * (p : ℤ) - 3) * a₂))
      simpa using h1
    have hdiv4 : (p : ℤ) ∣ 2 * (a₁ + 2 * a₀ * t) := by
      obtain ⟨q, hq⟩ := hdiv3
      refine ⟨q, ?_⟩
      apply mul_right_cancel₀ (Int.natCast_ne_zero.mpr hp.ne_zero)
      calc 2 * (a₁ + 2 * a₀ * t) * (p : ℤ) = 2 * (p : ℤ) * (a₁ + 2 * a₀ * t) := by ring
        _ = (p : ℤ) ^ 2 * q := hq
        _ = (p : ℤ) * q * (p : ℤ) := by ring
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    rcases hpZ.dvd_or_dvd hdiv4 with hp2 | hgoal
    · have h2 : p ∣ 2 := Int.natCast_dvd_natCast.mp (by simpa using hp2)
      have := Nat.le_of_dvd (by decide) h2
      omega
    · exact hgoal
  have h2a0a2_p3 : 2 * a₀ * a₂ * (p : ℤ) ^ 2 ≡ 4 * a₀ ^ 2 * x ^ 2 [ZMOD (p : ℤ) ^ 3] := by
    have h1 : (p : ℤ) ∣ a₁ ^ 2 - 4 * a₀ ^ 2 * t ^ 2 := by
      have : a₁ ^ 2 - 4 * a₀ ^ 2 * t ^ 2 = (a₁ - 2 * a₀ * t) * (a₁ + 2 * a₀ * t) := by ring
      rw [this]; exact dvd_mul_of_dvd_right ha1_mod _
    have h2 : (p : ℤ) ∣ 2 * a₀ * a₂ - 4 * a₀ ^ 2 * t ^ 2 := by
      have : 2 * a₀ * a₂ - 4 * a₀ ^ 2 * t ^ 2 =
          (2 * a₀ * a₂ - a₁ ^ 2) + (a₁ ^ 2 - 4 * a₀ ^ 2 * t ^ 2) := by ring
      rw [this]; exact dvd_add hrel_a2 h1
    rw [Int.modEq_iff_dvd]
    obtain ⟨q, hq⟩ := h2
    refine ⟨-q, ?_⟩
    rw [ht]
    calc 4 * a₀ ^ 2 * ((p : ℤ) * t) ^ 2 - 2 * a₀ * a₂ * (p : ℤ) ^ 2
        = -(2 * a₀ * a₂ - 4 * a₀ ^ 2 * t ^ 2) * (p : ℤ) ^ 2 := by ring
      _ = -((p : ℤ) * q) * (p : ℤ) ^ 2 := by rw [hq]
      _ = (p : ℤ) ^ 3 * (-q) := by ring
  have helim : 4 * a₀ ^ 2 * (1 - x) * M ≡ 4 * a₀ ^ 2 * (1 - x) * (1 + x) ^ 2
      [ZMOD (p : ℤ) ^ 3] := by
    have hcomb := ((heq2.mul_left 2).sub (heq1.mul_left (4 * (1 + x)))).mul_left a₀
    have hlhs : a₀ * (2 * (4 * a₀ * M) - 4 * (1 + x) * (a₀ * M)) =
        4 * a₀ ^ 2 * (1 - x) * M := by ring
    have hrhs1 : a₀ * (2 * ((1 + x) * (4 * a₀ - 2 * a₁ * (p : ℤ) + a₂ * (p : ℤ) ^ 2)) -
          4 * (1 + x) * (a₀ - a₁ * (p : ℤ) + a₂ * (p : ℤ) ^ 2)) =
        4 * a₀ ^ 2 * (1 + x) - (1 + x) * (2 * a₀ * a₂ * (p : ℤ) ^ 2) := by ring
    have hrhs2 : 4 * a₀ ^ 2 * (1 + x) - (1 + x) * (4 * a₀ ^ 2 * x ^ 2) =
        4 * a₀ ^ 2 * (1 - x) * (1 + x) ^ 2 := by ring
    rw [hlhs, hrhs1] at hcomb
    have hsub := Int.ModEq.sub_left (4 * a₀ ^ 2 * (1 + x)) (h2a0a2_p3.mul_left (1 + x))
    rw [hrhs2] at hsub
    exact hcomb.trans hsub
  -- Cancel 4 * a₀ ^ 2 * (1 - x) (coprime to p ^ 3)
  have hnot_dvd_fac : ¬ (p : ℤ) ∣ 4 * a₀ ^ 2 * (1 - x) := by
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    intro hdvd
    rcases hpZ.dvd_or_dvd hdvd with h4a | h1x
    · rcases hpZ.dvd_or_dvd h4a with h4 | ha2
      · have h4n : p ∣ 4 := Int.natCast_dvd_natCast.mp (by simpa using h4)
        have := Nat.le_of_dvd (by decide) h4n
        omega
      · have ha0_dvd : p ∣ m.factorial := by
          have := hpZ.dvd_of_dvd_pow ha2
          rw [ha₀_eq] at this
          exact Int.natCast_dvd_natCast.mp this
        have := hp.dvd_factorial.mp ha0_dvd
        omega
    · have h1 : (p : ℤ) ∣ 1 := by
        have : (1 : ℤ) = (1 - x) + x := by ring
        rw [this]; exact dvd_add h1x ⟨t, ht⟩
      exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp h1)
  have hcop_fac : IsCoprime (4 * a₀ ^ 2 * (1 - x)) ((p : ℤ) ^ 3) := by
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hcop1 : IsCoprime (4 * a₀ ^ 2 * (1 - x)) (p : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]
      have hnat : Nat.Coprime p (4 * a₀ ^ 2 * (1 - x)).natAbs := by
        rw [hp.coprime_iff_not_dvd]
        intro h
        exact hnot_dvd_fac (Int.natCast_dvd.mpr h)
      exact hnat
    exact hcop1.pow_right
  have hfinal : M ≡ (1 + x) ^ 2 [ZMOD (p : ℤ) ^ 3] := by
    rw [Int.modEq_iff_dvd] at helim ⊢
    have hmul : (p : ℤ) ^ 3 ∣ (4 * a₀ ^ 2 * (1 - x)) * ((1 + x) ^ 2 - M) := by
      have : (4 * a₀ ^ 2 * (1 - x)) * ((1 + x) ^ 2 - M) =
          4 * a₀ ^ 2 * (1 - x) * (1 + x) ^ 2 - 4 * a₀ ^ 2 * (1 - x) * M := by ring
      rwa [this]
    exact hcop_fac.symm.dvd_of_dvd_mul_left hmul
  have h4eq : (1 + x) ^ 2 = (4 : ℤ) ^ (p - 1) := by
    dsimp only [x]
    calc (1 + ((2 : ℤ) ^ (p - 1) - 1)) ^ 2 = ((2 : ℤ) ^ (p - 1)) ^ 2 := by ring
      _ = ((2 : ℤ) ^ 2) ^ (p - 1) := by rw [← pow_mul, mul_comm, pow_mul]
      _ = (4 : ℤ) ^ (p - 1) := by norm_num
  rwa [h4eq] at hfinal

/-! ### 3. Pocklington–Lehmer, Proth, Pépin Fermat `iff`, Korselt `iff`, & Sylvester–Frobenius -/

/-- **Pocklington–Lehmer Factored-`(n - 1)` Primality Criterion** (1914/1927). -/
theorem pocklington_primality {n F : ℕ} (hn : 2 ≤ n) (hdvd : F ∣ n - 1) (hlt : n < F ^ 2)
    (hwit : ∀ q : ℕ, q.Prime → q ∣ F →
      ∃ a : ZMod n, a ^ (n - 1) = 1 ∧ Nat.Coprime ((a ^ ((n - 1) / q) - 1).val) n) :
    n.Prime := by
  have hF_pos : 0 < F := by
    by_contra h0
    have hF0 : F = 0 := by omega
    rw [hF0] at hlt
    norm_num at hlt
  have hF2 : 2 ≤ F := by
    by_contra hlt2
    have hF1 : F = 1 := by omega
    rw [hF1] at hlt
    norm_num at hlt
    omega
  by_contra hnot_prime
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hp_dvd : p ∣ n := Nat.minFac_dvd n
  have hp_sq : p ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnot_prime
  have hp_lt_F : p < F := by nlinarith
  have : Fact p.Prime := ⟨hp⟩
  have hF_dvd_p1 : F ∣ p - 1 := by
    rw [← Nat.factorization_le_iff_dvd hF_pos.ne' (by have := hp.two_le; omega)]
    intro q
    by_cases hq : q.Prime
    · have : Fact q.Prime := ⟨hq⟩
      rw [Nat.factorization_def _ hq, Nat.factorization_def _ hq]
      by_cases hqF : q ∣ F
      · obtain ⟨a, ha1, hacop⟩ := hwit q hq hqF
        let f : ZMod n →+* ZMod p := ZMod.castHom hp_dvd (ZMod p)
        let b : ZMod p := f a
        have hb1 : b ^ (n - 1) = 1 := by
          dsimp only [b]; rw [← map_pow, ha1, map_one]
        have hb_ne0 : b ≠ 0 := fun h0 => by
          rw [h0, zero_pow (by omega)] at hb1
          exact zero_ne_one hb1
        have hord_dvd_n1 : orderOf b ∣ n - 1 := orderOf_dvd_of_pow_eq_one hb1
        have hord_dvd_p1 : orderOf b ∣ p - 1 :=
          orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hb_ne0)
        have hb_not1 : b ^ ((n - 1) / q) ≠ 1 := by
          intro h1
          have hsub0 : f (a ^ ((n - 1) / q) - 1) = 0 := by
            rw [map_sub, map_pow, map_one, h1, sub_self]
          have hval_cast : (f (a ^ ((n - 1) / q) - 1)) =
              (((a ^ ((n - 1) / q) - 1).val : ℕ) : ZMod p) := by
            have : NeZero n := ⟨by omega⟩
            conv_lhs => rw [← ZMod.natCast_zmod_val (a ^ ((n - 1) / q) - 1)]
            rw [map_natCast]
          rw [hval_cast] at hsub0
          have hp_dvd_val : p ∣ (a ^ ((n - 1) / q) - 1).val :=
            (ZMod.natCast_eq_zero_iff _ p).mp hsub0
          exact hp.not_dvd_one (hacop.gcd_eq_one ▸ Nat.dvd_gcd hp_dvd_val hp_dvd)
        have hord_not_dvd : ¬ orderOf b ∣ (n - 1) / q := fun hd =>
          hb_not1 (orderOf_dvd_iff_pow_eq_one.mp hd)
        have hord_pos : 0 < orderOf b :=
          orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨n - 1, by omega, hb1⟩)
        have hq_dvd_n1 : q ∣ n - 1 := dvd_trans hqF hdvd
        have hdiv_pos : 0 < (n - 1) / q := Nat.div_pos (Nat.le_of_dvd (by omega) hq_dvd_n1) hq.pos
        have hmult_n1_le_ord : multiplicity q (n - 1) ≤ multiplicity q (orderOf b) := by
          by_contra hlt_m
          push Not at hlt_m
          apply hord_not_dvd
          rw [← Nat.factorization_le_iff_dvd hord_pos.ne' hdiv_pos.ne']
          intro r
          by_cases hr : r.Prime
          · have : Fact r.Prime := ⟨hr⟩
            rw [Nat.factorization_def _ hr, Nat.factorization_def _ hr]
            have hmul_eq : multiplicity r (n - 1) =
                multiplicity r q + multiplicity r ((n - 1) / q) := by
              conv_lhs => rw [← Nat.mul_div_cancel' hq_dvd_n1]
              exact Nat.multiplicity_mul hq.ne_zero hdiv_pos.ne'
            have hle_n1 : multiplicity r (orderOf b) ≤ multiplicity r (n - 1) := by
              have hle := (Nat.factorization_le_iff_dvd hord_pos.ne' (by omega)).mpr hord_dvd_n1 r
              rwa [Nat.factorization_def _ hr, Nat.factorization_def _ hr] at hle
            by_cases hrq : r = q
            · subst hrq
              have h1 : multiplicity r r = 1 := by simp
              omega
            · have h0 : multiplicity r q = 0 :=
                multiplicity_eq_zero_of_not_dvd fun h =>
                  hrq ((Nat.prime_dvd_prime_iff_eq hr hq).mp h)
              omega
          · simp [Nat.factorization_eq_zero_of_not_prime _ hr]
        have hmult_F_le_n1 : multiplicity q F ≤ multiplicity q (n - 1) := by
          have hle := (Nat.factorization_le_iff_dvd hF_pos.ne' (by omega)).mpr hdvd q
          rwa [Nat.factorization_def _ hq, Nat.factorization_def _ hq] at hle
        have hmult_ord_le_p1 : multiplicity q (orderOf b) ≤ multiplicity q (p - 1) := by
          have hle := (Nat.factorization_le_iff_dvd hord_pos.ne' (by have := hp.two_le; omega)).mpr
            hord_dvd_p1 q
          rwa [Nat.factorization_def _ hq, Nat.factorization_def _ hq] at hle
        omega
      · rw [multiplicity_eq_zero_of_not_dvd hqF]; exact Nat.zero_le _
    · simp [Nat.factorization_eq_zero_of_not_prime _ hq]
  have hle := Nat.le_of_dvd (by have := hp.two_le; omega) hF_dvd_p1
  omega

/-- **Proth's Primality Theorem** (1878): holds for all `1 ≤ m` and `1 ≤ k < 2 ^ m`. -/
theorem proth_primality {k m : ℕ} (hm : 1 ≤ m) (hk1 : 1 ≤ k) (hk2 : k < 2 ^ m)
    (hwit : ∃ a : ZMod (k * 2 ^ m + 1), a ^ (k * 2 ^ (m - 1)) = -1) :
    (k * 2 ^ m + 1).Prime := by
  let n := k * 2 ^ m + 1
  have h2m_ge2 : 2 ≤ 2 ^ m := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
  have hn3 : 3 ≤ n := by dsimp only [n]; nlinarith
  have h2m_dvd : 2 ^ m ∣ n - 1 := ⟨k, by dsimp only [n]; rw [Nat.add_sub_cancel]; ring⟩
  have hlt : n < (2 ^ m) ^ 2 := by
    dsimp only [n]
    have h1 : k ≤ 2 ^ m - 1 := by omega
    nlinarith
  refine pocklington_primality (n := n) (F := 2 ^ m) (by omega) h2m_dvd hlt fun q hq hq2m => ?_
  have hq2 : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hq2m)
  subst hq2
  obtain ⟨a, ha⟩ := hwit
  have hdiv2 : (n - 1) / 2 = k * 2 ^ (m - 1) := by
    have h1 : n - 1 = 2 * (k * 2 ^ (m - 1)) := by
      dsimp only [n]
      rw [Nat.add_sub_cancel]
      have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ, mul_comm]
      rw [hpow]; ring
    rw [h1, Nat.mul_div_cancel_left _ (by decide)]
  refine ⟨a, ?_, ?_⟩
  · have h1 : n - 1 = (k * 2 ^ (m - 1)) * 2 := by
      dsimp only [n]
      rw [Nat.add_sub_cancel]
      have hpow : 2 ^ m = 2 ^ (m - 1) * 2 := by
        conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ]
      rw [hpow]; ring
    rw [h1, pow_mul, ha]; ring
  · rw [hdiv2, ha]
    have hneg2 : (-1 - 1 : ZMod n) = ((n - 2 : ℕ) : ZMod n) := by
      have : ((n - 2 : ℕ) : ZMod n) = (n : ZMod n) - (2 : ZMod n) := by
        rw [Nat.cast_sub (by omega)]; norm_num
      rw [this, ZMod.natCast_self]; ring
    rw [hneg2]
    have : NeZero n := ⟨by omega⟩
    rw [ZMod.val_natCast_of_lt (by omega)]
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne1
    let d := Nat.gcd (n - 2) n
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right (n - 2) (by omega)
    have hd_dvd2 : d ∣ 2 := by
      have h1 : d ∣ n - 2 := Nat.gcd_dvd_left (n - 2) n
      have h2 : d ∣ n := Nat.gcd_dvd_right (n - 2) n
      have : 2 = n - (n - 2) := by omega
      rw [this]; exact Nat.dvd_sub h2 h1
    have hd2 : d = 2 := by have := Nat.le_of_dvd (by decide) hd_dvd2; omega
    have h2n : 2 ∣ n := hd2 ▸ Nat.gcd_dvd_right (n - 2) n
    have h2_even : 2 ∣ k * 2 ^ m := dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) k
    have h2_1 : 2 ∣ 1 := by
      have : 1 = n - k * 2 ^ m := by dsimp only [n]; omega
      rw [this]; exact Nat.dvd_sub h2n h2_even
    omega

/-- The `m`-th Fermat number `F_m = 2 ^ (2 ^ m) + 1` (kept local rather than importing
`Mathlib.NumberTheory.Fermat` to preserve `assert_not_exists Real`). -/
@[expose] def fermatNum (m : ℕ) : ℕ := 2 ^ (2 ^ m) + 1

private structure Eis (p : ℕ) where
  re : ZMod p
  im : ZMod p

private theorem eis_ext {p : ℕ} {x y : Eis p} (hre : x.re = y.re) (him : x.im = y.im) : x = y := by
  cases x; cases y; simp_all

private instance instZeroEis (p : ℕ) : Zero (Eis p) := ⟨⟨0, 0⟩⟩
private instance instOneEis (p : ℕ) : One (Eis p) := ⟨⟨1, 0⟩⟩
private instance instAddEis (p : ℕ) : Add (Eis p) := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
private instance instNegEis (p : ℕ) : Neg (Eis p) := ⟨fun x => ⟨-x.re, -x.im⟩⟩
private instance instSubEis (p : ℕ) : Sub (Eis p) := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
private instance instMulEis (p : ℕ) : Mul (Eis p) :=
  ⟨fun x y => ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re - x.im * y.im⟩⟩

private theorem eis_zero_re (p : ℕ) : (0 : Eis p).re = 0 := rfl
private theorem eis_zero_im (p : ℕ) : (0 : Eis p).im = 0 := rfl
private theorem eis_one_re (p : ℕ) : (1 : Eis p).re = 1 := rfl
private theorem eis_one_im (p : ℕ) : (1 : Eis p).im = 0 := rfl
private theorem eis_add_re {p : ℕ} (x y : Eis p) : (x + y).re = x.re + y.re := rfl
private theorem eis_add_im {p : ℕ} (x y : Eis p) : (x + y).im = x.im + y.im := rfl
private theorem eis_neg_re {p : ℕ} (x : Eis p) : (-x).re = -x.re := rfl
private theorem eis_neg_im {p : ℕ} (x : Eis p) : (-x).im = -x.im := rfl
private theorem eis_sub_re {p : ℕ} (x y : Eis p) : (x - y).re = x.re - y.re := rfl
private theorem eis_sub_im {p : ℕ} (x y : Eis p) : (x - y).im = x.im - y.im := rfl
private theorem eis_mul_re {p : ℕ} (x y : Eis p) : (x * y).re = x.re * y.re - x.im * y.im := rfl
private theorem eis_mul_im {p : ℕ} (x y : Eis p) :
    (x * y).im = x.re * y.im + x.im * y.re - x.im * y.im := rfl

private instance instCommRingEis (p : ℕ) : CommRing (Eis p) :=
  { zero := 0
    one := 1
    add := (· + ·)
    neg := (-·)
    sub := (· - ·)
    mul := (· * ·)
    nsmul := nsmulRec
    zsmul := zsmulRec
    npow := npowRec
    natCast := fun n => ⟨(n : ZMod p), 0⟩
    intCast := fun n => ⟨(n : ZMod p), 0⟩
    add_assoc := fun a b c => by
      apply eis_ext <;> simp only [eis_add_re, eis_add_im] <;> ring
    zero_add := fun a => by
      apply eis_ext <;> simp only [eis_add_re, eis_add_im, eis_zero_re, eis_zero_im] <;> ring
    add_zero := fun a => by
      apply eis_ext <;> simp only [eis_add_re, eis_add_im, eis_zero_re, eis_zero_im] <;> ring
    add_comm := fun a b => by
      apply eis_ext <;> simp only [eis_add_re, eis_add_im] <;> ring
    neg_add_cancel := fun a => by
      apply eis_ext <;>
        simp only [eis_add_re, eis_add_im, eis_neg_re, eis_neg_im, eis_zero_re, eis_zero_im] <;>
        ring
    sub_eq_add_neg := fun a b => by
      apply eis_ext <;>
        simp only [eis_sub_re, eis_sub_im, eis_add_re, eis_add_im, eis_neg_re, eis_neg_im] <;> ring
    mul_assoc := fun a b c => by
      apply eis_ext <;> simp only [eis_mul_re, eis_mul_im] <;> ring
    one_mul := fun a => by
      apply eis_ext <;> simp only [eis_mul_re, eis_mul_im, eis_one_re, eis_one_im] <;> ring
    mul_one := fun a => by
      apply eis_ext <;> simp only [eis_mul_re, eis_mul_im, eis_one_re, eis_one_im] <;> ring
    left_distrib := fun a b c => by
      apply eis_ext <;> simp only [eis_mul_re, eis_mul_im, eis_add_re, eis_add_im] <;> ring
    right_distrib := fun a b c => by
      apply eis_ext <;> simp only [eis_mul_re, eis_mul_im, eis_add_re, eis_add_im] <;> ring
    zero_mul := fun a => by
      apply eis_ext <;> simp only [eis_mul_re, eis_mul_im, eis_zero_re, eis_zero_im] <;> ring
    mul_zero := fun a => by
      apply eis_ext <;> simp only [eis_mul_re, eis_mul_im, eis_zero_re, eis_zero_im] <;> ring
    mul_comm := fun a b => by
      apply eis_ext <;> simp only [eis_mul_re, eis_mul_im] <;> ring
    nsmul_zero := fun _ => rfl
    nsmul_succ := fun _ _ => rfl
    zsmul_zero' := fun _ => rfl
    zsmul_succ' := fun _ _ => rfl
    zsmul_neg' := fun _ _ => rfl
    npow_zero := fun _ => rfl
    npow_succ := fun _ _ => rfl
    natCast_zero := by
      apply eis_ext
      · change ((0 : ℕ) : ZMod p) = (0 : ZMod p); simp
      · rfl
    natCast_succ := fun n => by
      apply eis_ext
      · change ((n + 1 : ℕ) : ZMod p) = (n : ZMod p) + 1; simp
      · change (0 : ZMod p) = 0 + 0; ring
    intCast_ofNat := fun n => by
      apply eis_ext
      · change ((n : ℤ) : ZMod p) = (n : ZMod p); simp
      · rfl
    intCast_negSucc := fun n => by
      apply eis_ext
      · change (Int.negSucc n : ZMod p) = -((n + 1 : ℕ) : ZMod p); simp
      · change (0 : ZMod p) = -0; ring }

private theorem eis_mk_zero_pow {p : ℕ} (a : ZMod p) (n : ℕ) :
    (Eis.mk a 0) ^ n = Eis.mk (a ^ n) 0 := by
  induction n with
  | zero =>
    apply eis_ext
    · change (1 : ZMod p) = a ^ 0; rw [pow_zero]
    · rfl
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    apply eis_ext <;> simp only [eis_mul_re, eis_mul_im] <;> ring

private theorem charP_eis (p : ℕ) : CharP (Eis p) p := by
  constructor
  intro n
  change (Eis.mk (n : ZMod p) 0 = Eis.mk 0 0) ↔ p ∣ n
  constructor
  · intro h
    have hre : (n : ZMod p) = 0 := congrArg Eis.re h
    exact (ZMod.natCast_eq_zero_iff n p).mp hre
  · intro h
    apply eis_ext
    · exact (ZMod.natCast_eq_zero_iff n p).mpr h
    · rfl

/-- **Pépin's Exact Fermat Primality Test (`iff`)** (1877): for every `m ≥ 1`, `F_m` is prime iff
`(3 : ZMod F_m) ^ (2 ^ (2 ^ m - 1)) = -1`. -/
theorem pepin_fermat_prime_iff {m : ℕ} (hm : 1 ≤ m) :
    (fermatNum m).Prime ↔ (3 : ZMod (fermatNum m)) ^ (2 ^ (2 ^ m - 1)) = -1 := by
  constructor
  · intro hp
    let p := fermatNum m
    have : Fact p.Prime := ⟨hp⟩
    have : CharP (Eis p) p := charP_eis p
    have h2m_ge2 : 2 ≤ 2 ^ m := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
    have hmod3_all : ∀ k, 1 ≤ k → 2 ^ (2 ^ k) % 3 = 1 := by
      intro k hk
      induction k with
      | zero => omega
      | succ j ih =>
        by_cases hj0 : j = 0
        · subst hj0; norm_num
        · have hj1 : 1 ≤ j := by omega
          have h1 := ih hj1
          have hpow : 2 ^ (2 ^ (j + 1)) = 2 ^ (2 ^ j) * 2 ^ (2 ^ j) := by
            rw [pow_succ, mul_two, pow_add]
          rw [hpow, Nat.mul_mod, h1]
    have hmod3 : 2 ^ (2 ^ m) % 3 = 1 := hmod3_all m hm
    have hp_mod3 : p % 3 = 2 := by dsimp only [p, fermatNum]; omega
    let ω : Eis p := ⟨0, 1⟩
    let g : Eis p := ⟨1, 2⟩
    have hω2 : ω ^ 2 = ⟨-1, -1⟩ := by
      rw [sq]; apply eis_ext <;> simp only [eis_mul_re, eis_mul_im, ω] <;> ring
    have hω3 : ω ^ 3 = 1 := by
      rw [pow_succ, hω2]
      apply eis_ext <;> simp only [eis_mul_re, eis_mul_im, eis_one_re, eis_one_im, ω] <;> ring
    have hω_p : ω ^ p = ω ^ 2 := by
      have hp3 : p = 3 * (p / 3) + 2 := by omega
      calc ω ^ p = ω ^ (3 * (p / 3) + 2) := congrArg (ω ^ ·) hp3
        _ = (ω ^ 3) ^ (p / 3) * ω ^ 2 := by rw [pow_add, pow_mul]
        _ = ω ^ 2 := by rw [hω3, one_pow, one_mul]
    have hg_sq : g ^ 2 = ⟨-3, 0⟩ := by
      rw [sq]; apply eis_ext <;> simp only [eis_mul_re, eis_mul_im, g] <;> ring
    have hg_split : g = (1 : Eis p) + Eis.mk 2 0 * ω := by
      apply eis_ext <;>
        simp only [eis_add_re, eis_add_im, eis_mul_re, eis_mul_im, eis_one_re, eis_one_im, g, ω] <;>
        ring
    have hg_p_frob : g ^ p = -g := by
      rw [hg_split, add_pow_char, one_pow, mul_pow, eis_mk_zero_pow, hω_p, hω2]
      have h2p : (2 : ZMod p) ^ p = 2 := ZMod.pow_card (2 : ZMod p)
      rw [h2p]
      apply eis_ext <;>
        simp only [eis_add_re, eis_add_im, eis_mul_re, eis_mul_im, eis_neg_re, eis_neg_im,
          eis_one_re, eis_one_im] <;> ring
    have hp_exp : p = 2 * 2 ^ (2 ^ m - 1) + 1 := by
      dsimp only [p, fermatNum]
      have hpow : 2 ^ (2 ^ m) = 2 * 2 ^ (2 ^ m - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ 2 ^ m), pow_succ, mul_comm]
      omega
    have hg_p_sq : g ^ p = g * Eis.mk ((-3 : ZMod p) ^ (2 ^ (2 ^ m - 1))) 0 := by
      calc g ^ p = g ^ (2 * 2 ^ (2 ^ m - 1) + 1) := congrArg (g ^ ·) hp_exp
        _ = (g ^ 2) ^ (2 ^ (2 ^ m - 1)) * g := by rw [pow_succ, pow_mul]
        _ = g * Eis.mk ((-3 : ZMod p) ^ (2 ^ (2 ^ m - 1))) 0 := by
            rw [hg_sq, eis_mk_zero_pow, mul_comm]
    have hneg3 : (-3 : ZMod p) ^ (2 ^ (2 ^ m - 1)) = -1 := by
      have hre := congrArg Eis.re (hg_p_sq.symm.trans hg_p_frob)
      have h1 : (g * Eis.mk ((-3 : ZMod p) ^ (2 ^ (2 ^ m - 1))) 0).re =
          (-3 : ZMod p) ^ (2 ^ (2 ^ m - 1)) := by
        simp only [eis_mul_re, g]; ring
      have h2 : (-g).re = -1 := by simp only [eis_neg_re, g]
      rw [h1, h2] at hre
      exact hre
    have hev : Even (2 ^ (2 ^ m - 1)) := ⟨2 ^ (2 ^ m - 2), by
      have h1 : 1 ≤ 2 ^ m - 1 := by omega
      have h2 : 2 ^ m - 1 - 1 = 2 ^ m - 2 := by omega
      conv_lhs => rw [← Nat.sub_add_cancel h1, h2, pow_succ, mul_comm]
      ring⟩
    have hneg_eq : (-3 : ZMod p) ^ (2 ^ (2 ^ m - 1)) = (3 : ZMod p) ^ (2 ^ (2 ^ m - 1)) := by
      have : (-3 : ZMod p) = -((3 : ZMod p)) := by ring
      rw [this, hev.neg_pow]
    rwa [hneg_eq] at hneg3
  · intro h3
    have h2m_ge2 : 2 ≤ 2 ^ m := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
    have h1lt : 1 < 2 ^ (2 ^ m) := by
      calc 1 < 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (2 ^ m) := Nat.pow_le_pow_right (by decide) (by omega)
    have h1eq : 1 * 2 ^ (2 ^ m) + 1 = fermatNum m := by simp [fermatNum]
    have hproth := proth_primality (k := 1) (m := 2 ^ m) (by omega) le_rfl h1lt
      ⟨(3 : ZMod (1 * 2 ^ (2 ^ m) + 1)), by rw [h1eq, one_mul]; exact h3⟩
    rwa [h1eq] at hproth

private def powTwoPowMod (b m : ℕ) : ℕ → ℕ
  | 0 => b % m
  | k + 1 =>
    let r := powTwoPowMod b m k
    (r * r) % m

private theorem zmod_pow_two_pow_eq_of {b m k r : ℕ} (h : powTwoPowMod b m k = r) :
    (b : ZMod m) ^ (2 ^ k) = (r : ZMod m) := by
  have hmain : ∀ j : ℕ, (b : ZMod m) ^ (2 ^ j) = (powTwoPowMod b m j : ZMod m) := by
    intro j
    induction j with
    | zero => simp [powTwoPowMod]
    | succ j ih =>
      rw [pow_succ, pow_mul, ih, sq, powTwoPowMod]
      simp only [ZMod.natCast_mod, Nat.cast_mul]
  rw [hmain k, h]

/-- Primality of `F_1..F_4` and Euler's factorization `641 ∣ F_5`
(via Pépin repeated squaring and `norm_num`). -/
theorem fermatNum_small_and_euler_five :
    (fermatNum 1).Prime ∧ (fermatNum 2).Prime ∧ (fermatNum 3).Prime ∧ (fermatNum 4).Prime ∧
      641 ∣ fermatNum 5 ∧ ¬ (fermatNum 5).Prime := by
  have hF1 : (fermatNum 1).Prime := by decide
  have hF2 : (fermatNum 2).Prime := by decide
  have hF3 : (fermatNum 3).Prime := by
    rw [pepin_fermat_prime_iff (by decide), show fermatNum 3 = 257 by rfl,
      show 2 ^ 3 - 1 = 7 by rfl,
      show (3 : ZMod 257) ^ (2 ^ 7) = (256 : ZMod 257) from
        zmod_pow_two_pow_eq_of (by decide : powTwoPowMod 3 257 7 = 256)]
    decide
  have hF4 : (fermatNum 4).Prime := by
    rw [pepin_fermat_prime_iff (by decide), show fermatNum 4 = 65537 by rfl,
      show 2 ^ 4 - 1 = 15 by rfl,
      show (3 : ZMod 65537) ^ (2 ^ 15) = (65536 : ZMod 65537) from
        zmod_pow_two_pow_eq_of (by decide : powTwoPowMod 3 65537 15 = 65536)]
    decide
  have h641 : 641 ∣ fermatNum 5 := by
    rw [← ZMod.natCast_eq_zero_iff]
    have h5 : (fermatNum 5 : ZMod 641) = (2 : ZMod 641) ^ (2 ^ 5) + 1 := by
      unfold fermatNum
      rw [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    rw [h5, show (2 : ZMod 641) ^ (2 ^ 5) = (640 : ZMod 641) from
      zmod_pow_two_pow_eq_of (by decide : powTwoPowMod 2 641 5 = 640)]
    decide
  have hF5_not : ¬ (fermatNum 5).Prime := by
    intro hp5
    rcases hp5.eq_one_or_self_of_dvd 641 h641 with h1 | h2
    · omega
    · norm_num [fermatNum] at h2
  exact ⟨hF1, hF2, hF3, hF4, h641, hF5_not⟩

/-- A composite `n ≥ 2` satisfying `a ^ (n - 1) ≡ 1 [MOD n]` for every `a` coprime to `n`
(kept local rather than importing `Mathlib.NumberTheory.CarmichaelNumber` to preserve
`assert_not_exists Real`). -/
@[expose] def IsCarmichael (n : ℕ) : Prop :=
  2 ≤ n ∧ ¬ n.Prime ∧ ∀ a : ℕ, Nat.Coprime a n → a ^ (n - 1) ≡ 1 [MOD n]

private theorem coprime_of_modEq {a b m : ℕ} (h : a ≡ b [MOD m]) (hc : Nat.Coprime b m) :
    Nat.Coprime a m := by
  rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, h, ← Nat.gcd_rec, Nat.gcd_comm]
  exact hc.gcd_eq_one

private theorem one_add_pow_mod_sq (p k : ℕ) : (1 + p) ^ k ≡ 1 + k * p [MOD p ^ 2] := by
  induction k with
  | zero => simp [Nat.ModEq]
  | succ k ih =>
    rw [pow_succ]
    have h1 : (1 + p) ^ k * (1 + p) ≡ (1 + k * p) * (1 + p) [MOD p ^ 2] := ih.mul_right (1 + p)
    have h2 : (1 + k * p) * (1 + p) = 1 + (k + 1) * p + p ^ 2 * k := by ring
    have h3 : 1 + (k + 1) * p + p ^ 2 * k ≡ 1 + (k + 1) * p [MOD p ^ 2] := by
      simp [Nat.ModEq]
    exact h1.trans (h2 ▸ h3)

/-- **Korselt's Complete Carmichael Criterion (`iff`)** (1899). -/
theorem korselt_carmichael_iff {n : ℕ} :
    IsCarmichael n ↔
      3 ≤ n ∧ ¬ n.Prime ∧ Squarefree n ∧ ∀ p : ℕ, p.Prime → p ∣ n → p - 1 ∣ n - 1 := by
  constructor
  · rintro ⟨hn2, hnp, hferm⟩
    have hn3 : 3 ≤ n := by
      by_contra hlt
      have hn2' : n = 2 := by omega
      rw [hn2'] at hnp
      exact hnp Nat.prime_two
    have hsq : Squarefree n := by
      rw [Nat.squarefree_iff_prime_squarefree]
      intro p hp hp2
      have : Fact p.Prime := ⟨hp⟩
      let k := multiplicity p n
      have hk2 : 2 ≤ k := (multiplicity_dvd_iff_le (by omega)).mp (by simpa [sq] using hp2)
      obtain ⟨m, hm_eq⟩ := pow_multiplicity_dvd p n
      have hpm_not : ¬ p ∣ m := by
        intro hpm
        obtain ⟨m', rfl⟩ := hpm
        have h1 : p ^ (k + 1) ∣ n := ⟨m', by rw [hm_eq, pow_succ]; ring⟩
        have hle : k + 1 ≤ k := (multiplicity_dvd_iff_le (by omega)).mp h1
        omega
      have hcop_pm : Nat.Coprime (p ^ k) m := (hp.coprime_iff_not_dvd.mpr hpm_not).pow_left k
      let a := (Nat.chineseRemainder hcop_pm (1 + p) 1).val
      have ha_pk : a ≡ 1 + p [MOD p ^ k] := (Nat.chineseRemainder hcop_pm (1 + p) 1).property.left
      have ha_m : a ≡ 1 [MOD m] := (Nat.chineseRemainder hcop_pm (1 + p) 1).property.right
      have ha_cop_pk : Nat.Coprime a (p ^ k) := by
        have h1 : Nat.Coprime (1 + p) p := by
          rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
          intro hdvd
          have : p ∣ 1 := by
            have hsub : 1 = (1 + p) - p := by omega
            rw [hsub]; exact Nat.dvd_sub hdvd dvd_rfl
          exact hp.not_dvd_one this
        exact coprime_of_modEq ha_pk (h1.pow_right k)
      have ha_cop_m : Nat.Coprime a m := coprime_of_modEq ha_m (Nat.coprime_one_left m)
      have ha_cop_n : Nat.Coprime a n := by
        rw [hm_eq]; exact ha_cop_pk.mul_right ha_cop_m
      have hmod_n : a ^ (n - 1) ≡ 1 [MOD n] := hferm a ha_cop_n
      have hmod_p2 : (1 + p) ^ (n - 1) ≡ 1 [MOD p ^ 2] := by
        have hp2_pk : p ^ 2 ∣ p ^ k := pow_dvd_pow p hk2
        have h1 : a ^ (n - 1) ≡ 1 [MOD p ^ 2] := hmod_n.of_dvd (by simpa [sq] using hp2)
        have h2 : a ^ (n - 1) ≡ (1 + p) ^ (n - 1) [MOD p ^ 2] := (ha_pk.of_dvd hp2_pk).pow (n - 1)
        exact h2.symm.trans h1
      have hbinom : (1 + p) ^ (n - 1) ≡ 1 + (n - 1) * p [MOD p ^ 2] := one_add_pow_mod_sq p (n - 1)
      have hlin : 1 + (n - 1) * p ≡ 1 [MOD p ^ 2] := hbinom.symm.trans hmod_p2
      have hdvd_p2 : p ^ 2 ∣ (n - 1) * p := by
        have h1 := (Nat.modEq_iff_dvd' (by omega : 1 ≤ 1 + (n - 1) * p)).mp hlin.symm
        simpa using h1
      have hp_dvd_n1 : p ∣ n - 1 := by
        rw [sq] at hdvd_p2
        exact Nat.dvd_of_mul_dvd_mul_right hp.pos hdvd_p2
      have hp_dvd_n : p ∣ n := dvd_trans (dvd_mul_left p p) hp2
      have hp_dvd_1 : p ∣ 1 := by
        have : 1 = n - (n - 1) := by omega
        rw [this]; exact Nat.dvd_sub hp_dvd_n hp_dvd_n1
      exact hp.not_dvd_one hp_dvd_1
    refine ⟨hn3, hnp, hsq, fun p hp hpn => ?_⟩
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨m, hm_eq⟩ := hpn
    have hpm_not : ¬ p ∣ m := by
      intro hpm
      obtain ⟨m', rfl⟩ := hpm
      have hp2 : p * p ∣ n := ⟨m', by rw [hm_eq]; ring⟩
      exact hp.not_isUnit (hsq p hp2)
    have hcop_pm : Nat.Coprime p m := hp.coprime_iff_not_dvd.mpr hpm_not
    have hcyc : IsCyclic (ZMod p)ˣ := inferInstance
    obtain ⟨g, hg_gen⟩ := hcyc.exists_generator
    have hord_g : orderOf g = p - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg_gen, Nat.card_eq_fintype_card,
        ZMod.card_units_eq_totient, Nat.totient_prime hp]
    let g0 : ℕ := (g : ZMod p).val
    let a := (Nat.chineseRemainder hcop_pm g0 1).val
    have ha_p : a ≡ g0 [MOD p] := (Nat.chineseRemainder hcop_pm g0 1).property.left
    have ha_m : a ≡ 1 [MOD m] := (Nat.chineseRemainder hcop_pm g0 1).property.right
    have ha_cop_p : Nat.Coprime a p := by
      have hg0_cop : Nat.Coprime g0 p := by
        rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
        intro hpg0
        have h0 : (g : ZMod p) = 0 := by
          rw [← ZMod.natCast_zmod_val (g : ZMod p)]
          exact (ZMod.natCast_eq_zero_iff g0 p).mpr hpg0
        exact Units.ne_zero g h0
      exact coprime_of_modEq ha_p hg0_cop
    have ha_cop_m : Nat.Coprime a m := coprime_of_modEq ha_m (Nat.coprime_one_left m)
    have ha_cop_n : Nat.Coprime a n := by rw [hm_eq]; exact ha_cop_p.mul_right ha_cop_m
    have hmod_p : a ^ (n - 1) ≡ 1 [MOD p] := (hferm a ha_cop_n).of_dvd ⟨m, hm_eq⟩
    have haZ : (a : ZMod p) = (g : ZMod p) := by
      rw [← ZMod.natCast_zmod_val (g : ZMod p)]
      exact (ZMod.natCast_eq_natCast_iff a g0 p).mpr ha_p
    have hg_pow : g ^ (n - 1) = 1 := by
      apply Units.ext
      simp only [Units.val_pow_eq_pow_val, Units.val_one, ← haZ, ← Nat.cast_pow]
      simpa using (ZMod.natCast_eq_natCast_iff (a ^ (n - 1)) 1 p).mpr hmod_p
    rw [← hord_g]
    exact orderOf_dvd_of_pow_eq_one hg_pow
  · rintro ⟨hn3, hnp, hsq, hkors⟩
    refine ⟨by omega, hnp, fun a hcop => ?_⟩
    have ha_pos : 1 ≤ a := by
      by_contra h0
      have ha0 : a = 0 := by omega
      rw [ha0] at hcop
      simp at hcop
      omega
    have hpow_ge1 : 1 ≤ a ^ (n - 1) := Nat.one_le_pow _ _ ha_pos
    rw [Nat.ModEq.comm, Nat.modEq_iff_dvd' hpow_ge1]
    have hpf_prod : ∏ p ∈ n.primeFactors, p = n := Nat.prod_primeFactors_of_squarefree hsq
    have hprod_dvd : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
        (∀ p ∈ s, p ∣ a ^ (n - 1) - 1) → (∏ p ∈ s, p) ∣ a ^ (n - 1) - 1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _ _; simp
      | insert p s hp ih =>
        intro hpr hdvd
        rw [Finset.prod_insert hp]
        have hpp : p.Prime := hpr p (Finset.mem_insert_self p s)
        have hcop_ps : Nat.Coprime p (∏ q ∈ s, q) := by
          refine Nat.Coprime.prod_right fun q hq => ?_
          have hqp : q.Prime := hpr q (Finset.mem_insert_of_mem hq)
          have hne : p ≠ q := fun h => hp (h ▸ hq)
          exact (Nat.coprime_primes hpp hqp).mpr hne
        exact hcop_ps.mul_dvd_of_dvd_of_dvd (hdvd p (Finset.mem_insert_self p s))
          (ih (fun q hq => hpr q (Finset.mem_insert_of_mem hq))
            (fun q hq => hdvd q (Finset.mem_insert_of_mem hq)))
    conv_lhs => rw [← hpf_prod]
    refine hprod_dvd n.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp) fun p hp => ?_
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors hp
    have : Fact p.Prime := ⟨hpp⟩
    have hpa : ¬ p ∣ a := fun h =>
      hpp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd h hpn)
    have haZ_ne : (a : ZMod p) ≠ 0 := fun h0 => hpa ((ZMod.natCast_eq_zero_iff a p).mp h0)
    obtain ⟨t, ht⟩ := hkors p hpp hpn
    have hpow1 : (a : ZMod p) ^ (n - 1) = 1 := by
      rw [ht, pow_mul, ZMod.pow_card_sub_one_eq_one haZ_ne, one_pow]
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hpow_ge1, Nat.cast_pow, Nat.cast_one, hpow1,
      sub_self]

private theorem dvd_pred_of_dvd_mul_pred {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : b - 1 ∣ a * b - 1) : b - 1 ∣ a - 1 := by
  have hmul : a * b = a * (b - 1) + a := by
    conv_lhs => arg 2; rw [← Nat.sub_add_cancel hb]
    rw [mul_add, mul_one]
  have hsub : a - 1 = (a * b - 1) - a * (b - 1) := by omega
  rw [hsub]
  exact Nat.dvd_sub h (dvd_mul_left (b - 1) a)

private theorem isCarmichael_mul_three_primes {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (h1 : p - 1 ∣ p * q * r - 1) (h2 : q - 1 ∣ p * q * r - 1) (h3 : r - 1 ∣ p * q * r - 1) :
    IsCarmichael (p * q * r) := by
  rw [korselt_carmichael_iff]
  have hpq4 : 4 ≤ p * q := Nat.mul_le_mul hp.two_le hq.two_le
  have hpqr8 : 8 ≤ p * q * r := Nat.mul_le_mul hpq4 hr.two_le
  have hnotp : ¬ (p * q * r).Prime := fun h => by
    rcases h.eq_one_or_self_of_dvd p ⟨q * r, by ring⟩ with h1 | h2
    · have := hp.two_le; omega
    · have hqr4 : 4 ≤ q * r := Nat.mul_le_mul hq.two_le hr.two_le
      nlinarith [hp.two_le]
  refine ⟨by omega, hnotp, ?_, fun s hs hsn => ?_⟩
  · rw [mul_assoc, Nat.squarefree_mul_iff]
    refine ⟨((Nat.coprime_primes hp hq).mpr hpq).mul_right ((Nat.coprime_primes hp hr).mpr hpr),
      hp.squarefree, Nat.squarefree_mul_iff.mpr
        ⟨(Nat.coprime_primes hq hr).mpr hqr, hq.squarefree, hr.squarefree⟩⟩
  · rcases hs.dvd_mul.mp hsn with hspq | hsr
    · rcases hs.dvd_mul.mp hspq with hsp | hsq
      · exact (Nat.prime_dvd_prime_iff_eq hs hp).mp hsp ▸ h1
      · exact (Nat.prime_dvd_prime_iff_eq hs hq).mp hsq ▸ h2
    · exact (Nat.prime_dvd_prime_iff_eq hs hr).mp hsr ▸ h3

/-- Every Carmichael number is odd with at least `3` prime factors; `561, 1105, 1729` are
Carmichael numbers and `561` is strictly the smallest. -/
theorem carmichael_structure_and_witnesses :
    (∀ n : ℕ, IsCarmichael n → Odd n ∧ 3 ≤ n.primeFactors.card) ∧
      IsCarmichael 561 ∧ IsCarmichael 1105 ∧ IsCarmichael 1729 ∧
      (∀ n : ℕ, n < 561 → ¬ IsCarmichael n) := by
  have hstruct : ∀ n : ℕ, IsCarmichael n → Odd n ∧ 3 ≤ n.primeFactors.card := by
    intro n hc
    obtain ⟨hn3, hnp, hsq, hkors⟩ := korselt_carmichael_iff.mp hc
    have hpf_prod : ∏ p ∈ n.primeFactors, p = n := Nat.prod_primeFactors_of_squarefree hsq
    have hcard_ge2 : 2 ≤ n.primeFactors.card := by
      by_contra hlt2
      have h01 : n.primeFactors.card = 0 ∨ n.primeFactors.card = 1 := by omega
      rcases h01 with h0 | h1
      · rw [Finset.card_eq_zero.mp h0, Finset.prod_empty] at hpf_prod; omega
      · obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp h1
        have hp_mem : p ∈ n.primeFactors := by rw [hp_eq]; exact Finset.mem_singleton_self p
        rw [hp_eq, Finset.prod_singleton] at hpf_prod
        exact hnp (hpf_prod ▸ Nat.prime_of_mem_primeFactors hp_mem)
    have hodd : Odd n := by
      rw [Nat.odd_iff]
      by_contra hne1
      have h2n : 2 ∣ n := by omega
      have h2_mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2n, by omega⟩
      have her_ne : (n.primeFactors.erase 2).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem h2_mem]; omega
      obtain ⟨p, hp_er⟩ := her_ne
      have hp_ne2 : p ≠ 2 := (Finset.mem_erase.mp hp_er).left
      have hp_mem := (Finset.mem_erase.mp hp_er).right
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have hp_odd : Odd p := hpp.odd_of_ne_two hp_ne2
      have h2_p1 : 2 ∣ p - 1 := by obtain ⟨t, rfl⟩ := hp_odd; exact ⟨t, by omega⟩
      have h2_n1 : 2 ∣ n - 1 := dvd_trans h2_p1 (hkors p hpp (Nat.dvd_of_mem_primeFactors hp_mem))
      omega
    refine ⟨hodd, ?_⟩
    by_contra hlt3
    have hcard2 : n.primeFactors.card = 2 := by omega
    obtain ⟨p, q, hne, hpair⟩ := Finset.card_eq_two.mp hcard2
    wlog hlt_pq : p < q generalizing p q
    · exact this q p hne.symm (by rw [Finset.pair_comm]; exact hpair)
        (lt_of_le_of_ne (not_lt.mp hlt_pq) hne.symm)
    have hp_mem : p ∈ n.primeFactors := by rw [hpair]; simp
    have hq_mem : q ∈ n.primeFactors := by rw [hpair]; simp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    have hnq : n = p * q := by rw [← hpf_prod, hpair, Finset.prod_pair hne]
    have hq_kors : q - 1 ∣ p * q - 1 := hnq ▸ hkors q hqp (Nat.dvd_of_mem_primeFactors hq_mem)
    have hdiv_p1 : q - 1 ∣ p - 1 := dvd_pred_of_dvd_mul_pred hpp.pos hqp.pos hq_kors
    have hle := Nat.le_of_dvd (by have := hpp.two_le; omega) hdiv_p1
    have := hpp.two_le; have := hqp.two_le; omega
  have h561 : IsCarmichael 561 := by
    simpa using isCarmichael_mul_three_primes (p := 3) (q := 11) (r := 17)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have h1105 : IsCarmichael 1105 := by
    simpa using isCarmichael_mul_three_primes (p := 5) (q := 13) (r := 17)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have h1729 : IsCarmichael 1729 := by
    simpa using isCarmichael_mul_three_primes (p := 7) (q := 13) (r := 19)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  refine ⟨hstruct, h561, h1105, h1729, fun n hnlt hc => ?_⟩
  obtain ⟨hodd, hcard3⟩ := hstruct n hc
  obtain ⟨hn3, _, hsq, hkors⟩ := korselt_carmichael_iff.mp hc
  have hpf_prod : ∏ p ∈ n.primeFactors, p = n := Nat.prod_primeFactors_of_squarefree hsq
  -- Extract the 3 smallest prime factors p < q < r of n (all odd primes ≥ 3)
  set S := n.primeFactors
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  let p := S.min' hS_ne
  have hp_S : p ∈ S := Finset.min'_mem S hS_ne
  have hp_min : ∀ x ∈ S, p ≤ x := fun x hx => Finset.min'_le S x hx
  set S1 := S.erase p
  have hS1_card : S1.card = S.card - 1 := Finset.card_erase_of_mem hp_S
  have hS1_ne : S1.Nonempty := Finset.card_pos.mp (by omega)
  let q := S1.min' hS1_ne
  have hq_S1 : q ∈ S1 := Finset.min'_mem S1 hS1_ne
  have hq_S : q ∈ S := Finset.mem_of_mem_erase hq_S1
  have hpq : p < q := lt_of_le_of_ne (hp_min q hq_S) (Finset.mem_erase.mp hq_S1).left.symm
  have hq_min : ∀ x ∈ S1, q ≤ x := fun x hx => Finset.min'_le S1 x hx
  set S2 := S1.erase q
  have hS2_card : S2.card = S1.card - 1 := Finset.card_erase_of_mem hq_S1
  have hS2_ne : S2.Nonempty := Finset.card_pos.mp (by omega)
  let r := S2.min' hS2_ne
  have hr_S2 : r ∈ S2 := Finset.min'_mem S2 hS2_ne
  have hr_S1 : r ∈ S1 := Finset.mem_of_mem_erase hr_S2
  have hr_S : r ∈ S := Finset.mem_of_mem_erase hr_S1
  have hqr : q < r := lt_of_le_of_ne (hq_min r hr_S1) (Finset.mem_erase.mp hr_S2).left.symm
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp_S
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq_S
  have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr_S
  have hodd_pf : ∀ x ∈ S, 3 ≤ x ∧ Odd x := fun x hx => by
    have hxp := Nat.prime_of_mem_primeFactors hx
    have hx_ne2 : x ≠ 2 := fun h2 => by
      have : 2 ∣ n := h2 ▸ Nat.dvd_of_mem_primeFactors hx
      obtain ⟨t, ht⟩ := hodd; omega
    exact ⟨by have := hxp.two_le; omega, hxp.odd_of_ne_two hx_ne2⟩
  have hp3 : 3 ≤ p := (hodd_pf p hp_S).left
  have hq_odd : Odd q := (hodd_pf q hq_S).right
  have hr_odd : Odd r := (hodd_pf r hr_S).right
  have hpqr_dvd : p * q * r ∣ n := by
    rw [← hpf_prod]
    have hsub : ({p, q, r} : Finset ℕ) ⊆ S := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hprod3 : ∏ x ∈ ({p, q, r} : Finset ℕ), x = p * q * r := by
      rw [Finset.prod_insert (by simp; omega), Finset.prod_pair (by omega)]; ring
    rw [← hprod3]
    exact Finset.prod_dvd_prod_of_subset _ _ _ hsub
  have hpqr_lt : p * q * r < 561 := lt_of_le_of_lt (Nat.le_of_dvd (by omega) hpqr_dvd) hnlt
  -- Cannot have a 4th prime factor s > r since 3 * 5 * 7 * 11 = 1155 ≥ 561
  have hcard_eq3 : S.card = 3 := by
    by_contra hne3
    have hS3_ne : (S2.erase r).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hr_S2]; omega
    obtain ⟨s, hs_S3⟩ := hS3_ne
    have hs_S2 : s ∈ S2 := Finset.mem_of_mem_erase hs_S3
    have hs_S : s ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hs_S2)
    have hrs : r < s :=
      lt_of_le_of_ne (Finset.min'_le S2 s hs_S2) (Finset.mem_erase.mp hs_S3).left.symm
    have hq5 : 5 ≤ q := by obtain ⟨t, ht⟩ := hq_odd; omega
    have hr7 : 7 ≤ r := by obtain ⟨t, ht⟩ := hr_odd; omega
    have hs11 : 11 ≤ s := by
      have hsp := Nat.prime_of_mem_primeFactors hs_S
      have hso := (hodd_pf s hs_S).right
      by_contra hlt11
      have hs9 : s = 9 := by obtain ⟨t, ht⟩ := hso; omega
      rw [hs9] at hsp
      exact (by decide : ¬ Nat.Prime 9) hsp
    have h4dvd : p * q * r * s ∣ n := by
      rw [← hpf_prod]
      have hsub : ({p, q, r, s} : Finset ℕ) ⊆ S := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption
      have hprod4 : ∏ x ∈ ({p, q, r, s} : Finset ℕ), x = p * q * r * s := by
        rw [Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
          Finset.prod_pair (by omega)]; ring
      rw [← hprod4]
      exact Finset.prod_dvd_prod_of_subset _ _ _ hsub
    have h4le := Nat.le_of_dvd (by omega) h4dvd
    have h4ge : 1155 ≤ p * q * r * s := by
      calc 1155 = 3 * 5 * 7 * 11 := by norm_num
        _ ≤ p * q * r * s := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp3 hq5) hr7) hs11
    omega
  have hn_eq : n = p * q * r := by
    have hsub : ({p, q, r} : Finset ℕ) ⊆ S := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hcard_eq : ({p, q, r} : Finset ℕ).card = S.card := by
      rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_pair (by omega), hcard_eq3]
    have hS_eq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
    rw [← hpf_prod, ← hS_eq, Finset.prod_insert (by simp; omega), Finset.prod_pair (by omega)]
    ring
  have hr_kors : r - 1 ∣ p * q - 1 :=
    dvd_pred_of_dvd_mul_pred (mul_pos hpp.pos hqp.pos) hrp.pos
      (hn_eq ▸ hkors r hrp (Nat.dvd_of_mem_primeFactors hr_S))
  have hq_kors : q - 1 ∣ p * q * r - 1 :=
    hn_eq ▸ hkors q hqp (Nat.dvd_of_mem_primeFactors hq_S)
  have hq9 : q ≠ 9 := fun h9 => (by decide : ¬ Nat.Prime 9) (h9 ▸ hqp)
  have hq5 : 5 ≤ q := by obtain ⟨t, ht⟩ := hq_odd; omega
  have hp_mem : p ∈ ([3, 5] : List ℕ) := by
    have hp7 : p < 7 := by
      by_contra h
      have hq11 : 11 ≤ q := by obtain ⟨t, ht⟩ := hq_odd; omega
      have hr13 : 13 ≤ r := by obtain ⟨t, ht⟩ := hr_odd; omega
      have : 7 * 11 * 13 ≤ p * q * r :=
        Nat.mul_le_mul (Nat.mul_le_mul (by omega) hq11) hr13
      omega
    obtain ⟨t, ht⟩ := (hodd_pf p hp_S).right
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have hq_mem : q ∈ ([5, 7, 11] : List ℕ) := by
    have hq13 : q < 13 := by
      by_contra h
      have hr15 : r ≠ 15 := fun h15 => (by decide : ¬ Nat.Prime 15) (h15 ▸ hrp)
      have hr17 : 17 ≤ r := by obtain ⟨t, ht⟩ := hr_odd; omega
      have : 3 * 13 * 17 ≤ p * q * r :=
        Nat.mul_le_mul (Nat.mul_le_mul hp3 (by omega)) hr17
      omega
    obtain ⟨t, ht⟩ := hq_odd
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have hr_lt : r < 38 := by
    by_contra h
    have : 3 * 5 * 38 ≤ p * q * r :=
      Nat.mul_le_mul (Nat.mul_le_mul hp3 hq5) (by omega)
    omega
  have hr_mod2 : r % 2 ≠ 0 := by obtain ⟨t, ht⟩ := hr_odd; omega
  have hr_mod3 : r % 3 ≠ 0 := fun h3 => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hrp).mp (Nat.dvd_of_mod_eq_zero h3)
    omega
  have hno : ∀ p ∈ ([3, 5] : List ℕ), ∀ q ∈ ([5, 7, 11] : List ℕ), ∀ r ∈ List.range 38,
      p < q → q < r → p * q * r < 561 → r % 2 ≠ 0 → r % 3 ≠ 0 →
      r - 1 ∣ p * q - 1 → ¬ (q - 1 ∣ p * q * r - 1) := by
    decide
  exact hno p hp_mem q hq_mem r (List.mem_range.mpr hr_lt) hpq hqr hpqr_lt hr_mod2 hr_mod3
    hr_kors hq_kors

/-- Computable bounded-search decidability of membership in `AddSubmonoid.closure ({a, b} : Set ℕ)`.
Scoped so global `AddSubmonoid.closure` typeclass synthesis is unaffected. -/
scoped instance instDecidableMemClosurePair (a b : ℕ) :
    DecidablePred (· ∈ AddSubmonoid.closure ({a, b} : Set ℕ)) := fun m =>
  decidable_of_iff
    ((List.range (m + 1)).any fun x => (List.range (m + 1)).any fun y =>
      decide (x * a + y * b = m))
    (by
      dsimp only
      rw [AddSubmonoid.mem_closure_pair]
      simp only [smul_eq_mul, List.any_eq_true, List.mem_range, decide_eq_true_eq]
      constructor
      · rintro ⟨x, _, y, _, h⟩
        exact ⟨x, y, h⟩
      · rintro ⟨x, y, h⟩
        by_cases ha : a = 0
        · subst ha
          by_cases hb : b = 0
          · subst hb
            simp only [mul_zero, add_zero] at h
            exact ⟨0, Nat.succ_pos m, 0, Nat.succ_pos m, by simpa using h⟩
          · have hb1 : 1 ≤ b := Nat.pos_of_ne_zero hb
            have hy : y ≤ m := by
              have : y * 1 ≤ y * b := Nat.mul_le_mul_left y hb1
              omega
            exact ⟨0, Nat.succ_pos m, y, Nat.lt_succ_of_le hy, by simpa using h⟩
        · by_cases hb : b = 0
          · subst hb
            have ha1 : 1 ≤ a := Nat.pos_of_ne_zero ha
            have hx : x ≤ m := by
              have : x * 1 ≤ x * a := Nat.mul_le_mul_left x ha1
              omega
            exact ⟨x, Nat.lt_succ_of_le hx, 0, Nat.succ_pos m, by simpa using h⟩
          · have ha1 : 1 ≤ a := Nat.pos_of_ne_zero ha
            have hb1 : 1 ≤ b := Nat.pos_of_ne_zero hb
            have hx : x ≤ m := by
              have : x * 1 ≤ x * a := Nat.mul_le_mul_left x ha1
              omega
            have hy : y ≤ m := by
              have : y * 1 ≤ y * b := Nat.mul_le_mul_left y hb1
              omega
            exact ⟨x, Nat.lt_succ_of_le hx, y, Nat.lt_succ_of_le hy, h⟩)

/-- **Sylvester's Mirror Duality & Exact Gap Count** (1884) over
`AddSubmonoid.closure ({a, b} : Set ℕ)`, extending Mathlib's
`frobeniusNumber_pair` (`Mathlib.NumberTheory.FrobeniusNumber`). -/
theorem sylvester_frobenius_coin_theorem {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hcop : Nat.Coprime a b)
    [DecidablePred (· ∈ AddSubmonoid.closure ({a, b} : Set ℕ))] :
    (∀ m : ℕ, m ≤ a * b - a - b →
      (m ∈ AddSubmonoid.closure ({a, b} : Set ℕ) ↔
        a * b - a - b - m ∉ AddSubmonoid.closure ({a, b} : Set ℕ))) ∧
    ((Finset.range (a * b)).filter
      (fun m => m ∉ AddSubmonoid.closure ({a, b} : Set ℕ))).card =
      (a - 1) * (b - 1) / 2 := by
  let g := a * b - a - b
  have hab_ge : a + b < a * b := by
    have hne : a ≠ b := fun h => by
      subst h; rw [Nat.coprime_self] at hcop; omega
    have hge3 : 3 ≤ a ∨ 3 ≤ b := by omega
    rcases hge3 with ha3 | hb3 <;> nlinarith
  have hg_add : g + a + b = a * b := by dsimp only [g]; omega
  -- Unique canonical representation m = z * a + y * b with 0 ≤ y < a
  have hcanon : ∀ m : ℕ, ∃ (z : ℤ) (y : ℕ), y < a ∧ (m : ℤ) = z * (a : ℤ) + (y : ℤ) * (b : ℤ) := by
    intro m
    have hbez : (a : ℤ) * Int.gcdA (a : ℤ) (b : ℤ) + (b : ℤ) * Int.gcdB (a : ℤ) (b : ℤ) = 1 := by
      have h1 := (Int.gcd_eq_gcd_ab (a : ℤ) (b : ℤ)).symm
      have h2 : Int.gcd (a : ℤ) (b : ℤ) = 1 := hcop.gcd_eq_one
      rw [h2] at h1
      simpa using h1
    let yZ : ℤ := ((m : ℤ) * Int.gcdB (a : ℤ) (b : ℤ)) % (a : ℤ)
    have hyZ_nonneg : 0 ≤ yZ := Int.emod_nonneg _ (by omega)
    have hyZ_lt : yZ < (a : ℤ) := Int.emod_lt_of_pos _ (by omega)
    let y : ℕ := yZ.toNat
    have hy_cast : (y : ℤ) = yZ := Int.toNat_of_nonneg hyZ_nonneg
    have hy_lt : y < a := by omega
    have hq : yZ = (m : ℤ) * Int.gcdB (a : ℤ) (b : ℤ) -
        (a : ℤ) * (((m : ℤ) * Int.gcdB (a : ℤ) (b : ℤ)) / (a : ℤ)) := by
      have hdiv := Int.mul_ediv_add_emod ((m : ℤ) * Int.gcdB (a : ℤ) (b : ℤ)) (a : ℤ)
      dsimp only [yZ]; linarith
    refine ⟨(m : ℤ) * Int.gcdA (a : ℤ) (b : ℤ) +
        (b : ℤ) * (((m : ℤ) * Int.gcdB (a : ℤ) (b : ℤ)) / (a : ℤ)), y, hy_lt, ?_⟩
    rw [hy_cast, hq]
    have hm1 : (m : ℤ) = (m : ℤ) * ((a : ℤ) * Int.gcdA (a : ℤ) (b : ℤ) +
        (b : ℤ) * Int.gcdB (a : ℤ) (b : ℤ)) := by rw [hbez, mul_one]
    linarith
  have hrep_iff_nonneg : ∀ (m : ℕ) (z : ℤ) (y : ℕ), y < a →
      (m : ℤ) = z * (a : ℤ) + (y : ℤ) * (b : ℤ) →
      (m ∈ AddSubmonoid.closure ({a, b} : Set ℕ) ↔ 0 ≤ z) := by
    intro m z y hy hm_eq
    rw [AddSubmonoid.mem_closure_pair]
    simp only [smul_eq_mul]
    constructor
    · rintro ⟨x, y', hxy⟩
      have hxyZ : (x : ℤ) * (a : ℤ) + (y' : ℤ) * (b : ℤ) = z * (a : ℤ) + (y : ℤ) * (b : ℤ) := by
        rw [← hm_eq]
        exact_mod_cast hxy
      have ha_dvd : (a : ℤ) ∣ ((y' : ℤ) - (y : ℤ)) * (b : ℤ) :=
        ⟨z - (x : ℤ), by linarith⟩
      have hcopZ : IsCoprime (a : ℤ) (b : ℤ) := by
        rw [Int.isCoprime_iff_gcd_eq_one]; exact hcop.gcd_eq_one
      have ha_dvd_y : (a : ℤ) ∣ (y' : ℤ) - (y : ℤ) := hcopZ.dvd_of_dvd_mul_right ha_dvd
      obtain ⟨k, hk⟩ := ha_dvd_y
      have hk0 : 0 ≤ k := by
        by_contra hneg; push Not at hneg
        have : k ≤ -1 := by omega
        nlinarith
      have hy_le : (y : ℤ) ≤ (y' : ℤ) := by nlinarith
      have hza : 0 ≤ z * (a : ℤ) := by nlinarith
      nlinarith
    · intro hz0
      refine ⟨z.toNat, y, ?_⟩
      have h1 : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz0
      have h2 : ((z.toNat * a + y * b : ℕ) : ℤ) = (m : ℤ) := by
        push_cast; rw [h1]; linarith
      exact_mod_cast h2
  have hall_gt : ∀ m : ℕ, g < m → m ∈ AddSubmonoid.closure ({a, b} : Set ℕ) :=
    (frobeniusNumber_iff.mp (frobeniusNumber_pair hcop (by omega) (by omega))).right
  have hmirror : ∀ m : ℕ, m ≤ g →
      (m ∈ AddSubmonoid.closure ({a, b} : Set ℕ) ↔
        g - m ∉ AddSubmonoid.closure ({a, b} : Set ℕ)) := by
    intro m hm
    obtain ⟨z, y, hy, hm_eq⟩ := hcanon m
    have hgm_eq : ((g - m : ℕ) : ℤ) =
        (-1 - z) * (a : ℤ) + ((a - 1 - y : ℕ) : ℤ) * (b : ℤ) := by
      have hgZ : (g : ℤ) + (a : ℤ) + (b : ℤ) = (a : ℤ) * (b : ℤ) := by exact_mod_cast hg_add
      rw [Nat.cast_sub hm, Nat.cast_sub (by omega : y ≤ a - 1), Nat.cast_sub (by omega : 1 ≤ a),
        Nat.cast_one]
      linarith
    rw [hrep_iff_nonneg m z y hy hm_eq,
      hrep_iff_nonneg (g - m) (-1 - z) (a - 1 - y) (by omega) hgm_eq]
    omega
  refine ⟨hmirror, ?_⟩
  have hfilt_eq :
      (Finset.range (a * b)).filter (fun m => m ∉ AddSubmonoid.closure ({a, b} : Set ℕ)) =
      (Finset.range (g + 1)).filter (fun m => m ∉ AddSubmonoid.closure ({a, b} : Set ℕ)) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hm_lt, hnot⟩
      refine ⟨?_, hnot⟩
      by_contra hge
      exact hnot (hall_gt m (by omega))
    · rintro ⟨hm_le, hnot⟩
      exact ⟨by omega, hnot⟩
  rw [hfilt_eq]
  let rep := (Finset.range (g + 1)).filter (fun m => m ∈ AddSubmonoid.closure ({a, b} : Set ℕ))
  let gaps := (Finset.range (g + 1)).filter (fun m => m ∉ AddSubmonoid.closure ({a, b} : Set ℕ))
  have hbij : rep.card = gaps.card := by
    refine Finset.card_bij (fun m _ => g - m) ?_ ?_ ?_
    · intro m hm
      simp only [rep, gaps, Finset.mem_filter, Finset.mem_range] at hm ⊢
      exact ⟨by omega, (hmirror m (by omega)).mp hm.right⟩
    · intro m₁ hm₁ m₂ hm₂ h
      have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hm₁).left
      have h2 := Finset.mem_range.mp (Finset.mem_filter.mp hm₂).left
      omega
    · intro m hm
      simp only [rep, gaps, Finset.mem_filter, Finset.mem_range] at hm ⊢
      refine ⟨g - m, ⟨by omega, ?_⟩, by omega⟩
      have hmir := hmirror (g - m) (by omega)
      have hsub : g - (g - m) = m := by omega
      rw [hsub] at hmir
      exact hmir.mpr hm.right
  have hsum_card : rep.card + gaps.card = g + 1 := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
    have hu : rep ∪ gaps = Finset.range (g + 1) := by
      ext m
      simp only [rep, gaps, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        by_cases hr : m ∈ AddSubmonoid.closure ({a, b} : Set ℕ)
        · exact Or.inl ⟨h, hr⟩
        · exact Or.inr ⟨h, hr⟩
    rw [hu, Finset.card_range]
  have hg1 : g + 1 = (a - 1) * (b - 1) := by
    zify [show 1 ≤ a by omega, show 1 ≤ b by omega]
    have hgZ : (g : ℤ) + (a : ℤ) + (b : ℤ) = (a : ℤ) * (b : ℤ) := by exact_mod_cast hg_add
    linarith
  change gaps.card = (a - 1) * (b - 1) / 2
  omega

end Cslib.NumberTheory.ZsigmondyAndWolstenholme
