/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.StoredLoop
public import CslibFrontier.Foundations.NumberTheory.PrimeWindowSign
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ModularArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatPrime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatSize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Composition.Recompute
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Foundations.Data.Nat.Log2
import CslibFrontier.Foundations.FieldTheory.Finite.Basic
import CslibFrontier.Foundations.NumberTheory.CRTFiniteSet
import CslibFrontier.Foundations.NumberTheory.DyadicResidues
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Space
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Space-bounded prime-window CRT zero and sign recovery

Given binary magnitude and excluded-prime bounds `m` and `L` and a residue oracle `r (a, p)`
returning `X a mod p` for every prime `p` in `Cslib.PrimeWindowSign.primes (m a) (L a)`, this
module certifies two deterministic `MultiTapeTM` procedures in space linear in the binary lengths of
`m`, `L`, the per-prime residue workspace, and `log₂(|encA a| + 2)`:

* `primeWindowNonzero` checks whether `r (a, p) % p ≠ 0` for some prime `p` in the window,
  deciding `X ≠ 0` whenever `|X| ≤ 2 ^ m`.
* `primeWindowIsPos` runs the prime-window circle-doubling first-flag sign step of
  `Cslib.PrimeWindowSign` (formalizing the sign step of [OpenAI2026CountingHierarchy], preprint,
  not peer reviewed), deciding `0 < X` (including `X = 0` and `X < 0`) whenever `|X| ≤ 2 ^ m`.

Neither procedure constructs the represented integer `X` or the full prime product `∏ p`.

## Main definitions

* `Turing.MultiTapeTM.ComputableInSpace.primeWindowNonzero`: nonzero test over the prime window.
* `Turing.MultiTapeTM.ComputableInSpace.primeWindowIsPos`: strict positivity test via first-flag
  dyadic CRT sign recovery over the prime window.

## Main results

* `Turing.MultiTapeTM.ComputableInSpace.primeWindowNonzero_iff`: exactness of `primeWindowNonzero`
  for integers bounded by `2 ^ m`.
* `Turing.MultiTapeTM.ComputableInSpace.primeWindowIsPos_iff`: exactness of `primeWindowIsPos` for
  integers bounded by `2 ^ m`.
* `Turing.MultiTapeTM.ComputableInSpace.primeWindowNonzero_inSpace`,
  `Turing.MultiTapeTM.ComputableInSpace.primeWindowIsPos_inSpace`: `MultiTapeTM` workspace
  certificates.

## References

* [OpenAI2026CountingHierarchy] (preprint, not peer reviewed), Section 2, proof of Sign from
  residues.
-/

public section

namespace Turing.MultiTapeTM.ComputableInSpace

open Finset

/-! ### Modular exponentiation and prime-window cofactors in linear space -/

private def cofactorMod (Y L p : ℕ) : ℕ :=
  if p = 0 then 0
  else (∏ r ∈ (Finset.range (Y + 1)).filter (fun r => r.Prime ∧ L < r ∧ r ≠ p), r) % p

private theorem cofactorMod_cast {p : ℕ} (hp : 0 < p) (Y L : ℕ) :
    (cofactorMod Y L p : ZMod p) =
      ∏ r ∈ (Nat.primesLE Y \ Nat.primesLE L).erase p, (r : ZMod p) := by
  unfold cofactorMod
  rw [ite_eq_right hp.ne', ZMod.natCast_mod, Nat.cast_prod]
  congr 1
  ext r
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase,
    Nat.mem_primesLE_sdiff_primesLE_iff]
  constructor
  · rintro ⟨hrY, hrp, hLr, hrne⟩
    exact ⟨hrne, hrp, hLr, by omega⟩
  · rintro ⟨hrne, hrp, hLr, hrY⟩
    exact ⟨by omega, hrp, hLr, hrne⟩

private theorem cofactorMod_ne_zero {p : ℕ} [Fact p.Prime] (Y L : ℕ) :
    (cofactorMod Y L p : ZMod p) ≠ 0 := by
  have hp : p.Prime := Fact.out
  rw [cofactorMod_cast hp.pos Y L]
  refine Finset.prod_ne_zero_iff.mpr fun r hr hzero => (Finset.mem_erase.mp hr).1 ?_
  have hrp : r.Prime := (Nat.mem_primesLE_sdiff_primesLE_iff.mp (Finset.mem_erase.mp hr).2).1
  exact (hrp.dvd_iff_eq hp.ne_one).mp ((ZMod.natCast_eq_zero_iff r p).mp hzero)

/-! ### Weighted CRT coefficient in linear space -/

private def windowCoeff (Y L p k r : ℕ) : ℕ :=
  if p.Prime then
    (((if p = 0 then 0 else 2 ^ k % p) * (r % p)) % p *
      (if p = 0 then 0 else cofactorMod Y L p ^ (p - 2) % p)) % p
  else 0

private theorem windowCoeff_modEq {m L p k r : ℕ} {X : ℤ}
    (hpw : p ∈ Cslib.PrimeWindowSign.primes m L) (hr : (r : ℤ) ≡ X [ZMOD (p : ℤ)]) :
    (windowCoeff (Cslib.PrimeWindowSign.cutoff m L) L p k r : ℤ) *
        Cslib.crtCofactor (Cslib.PrimeWindowSign.modulus m L) ⟨p, hpw⟩ ≡
      (2 : ℤ) ^ k * X [ZMOD (p : ℤ)] := by
  have hp : p.Prime := Cslib.PrimeWindowSign.prime m L ⟨p, hpw⟩
  let : Fact p.Prime := ⟨hp⟩
  change (windowCoeff (Cslib.PrimeWindowSign.cutoff m L) L p k r : ℤ) *
      Cslib.crtCofactor (fun q : Cslib.PrimeWindowSign.primes m L => (q.val : ℤ)) ⟨p, hpw⟩ ≡
    (2 : ℤ) ^ k * X [ZMOD (p : ℤ)]
  rw [Cslib.crtCofactor_finset]
  apply (ZMod.intCast_eq_intCast_iff _ _ p).mp
  simp only [Int.cast_mul, Int.cast_natCast, Int.cast_prod, Int.cast_pow, Int.cast_ofNat]
  rw [windowCoeff, ite_eq_left hp, ite_eq_right hp.ne_zero, ite_eq_right hp.ne_zero,
    ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_mul,
    ZMod.natCast_mod, ZMod.natCast_mod, ZMod.natCast_mod,
    Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
    ZMod.pow_card_sub_two_eq_inv (cofactorMod_ne_zero (Cslib.PrimeWindowSign.cutoff m L) L),
    Cslib.PrimeWindowSign.primes, ← cofactorMod_cast hp.pos (Cslib.PrimeWindowSign.cutoff m L) L,
    mul_assoc, inv_mul_cancel₀ (cofactorMod_ne_zero (Cslib.PrimeWindowSign.cutoff m L) L), mul_one,
    show (r : ZMod p) = (X : ZMod p) by
      simpa only [Int.cast_natCast] using (ZMod.intCast_eq_intCast_iff _ _ p).mpr hr]

private structure CoeffArgs where
  Y : ℕ
  L : ℕ
  p : ℕ
  k : ℕ
  r : ℕ

private enc_structure encCoeffArgs : CoeffArgs where
  Y : encNat, L : encNat, p : encNat, k : encNat, r : encNat

private theorem windowCoeff_inSpace :
    ComputableInSpace (fun s : CoeffArgs => windowCoeff s.Y s.L s.p s.k s.r) encCoeffArgs encNat
      fun s => (encCoeffArgs s).length := by
  have hs := budget_id (BigOLe.refl fun s => (encCoeffArgs s).length)
  have hY := encCoeffArgs_Y_budget hs
  have hL := encCoeffArgs_L_budget hs
  have hp := encCoeffArgs_p_budget hs
  have hk := encCoeffArgs_k_budget hs
  have hr := encCoeffArgs_r_budget hs
  have hprime := budget_comp_linear natPrime hp
  have hpow2 := budget_powModGuarded hp (budget_const 2) hk
  have hcof := budget_primeWindowCofactorMod hY hL hp
  have hinv := budget_powModGuarded hp hcof (budget_natSub hp (budget_const 2))
  have hprod := budget_natMod
    (budget_natMul (budget_natMod (budget_natMul hpow2 (budget_natMod hr hp)) hp) hinv) hp
  exact (budget_ite hprime hprod (budget_const 0)).of_enc_eq fun s => by
    simp only [windowCoeff, cofactorMod, decide_eq_true_eq]

/-! ### Prime-window nonzero and positivity deciders -/

/-- Exact prime-window nonzero test: returns `true` iff some prime `p` in
`Cslib.PrimeWindowSign.primes m L` has `r p % p ≠ 0`. -/
@[expose] def primeWindowNonzero (m L : ℕ) (r : ℕ → ℕ) : Bool :=
  decide (∃ p ∈ Cslib.PrimeWindowSign.primes m L, r p % p ≠ 0)

/-- Exactness of `primeWindowNonzero` for any integer `X` with `|X| ≤ 2 ^ m` whose residues on
`Cslib.PrimeWindowSign.primes m L` are supplied by `r`. -/
theorem primeWindowNonzero_iff {m L : ℕ} {r : ℕ → ℕ} {X : ℤ}
    (hbound : |X| ≤ (2 : ℤ) ^ m)
    (hr : ∀ p ∈ Cslib.PrimeWindowSign.primes m L, (r p : ℤ) ≡ X [ZMOD (p : ℤ)]) :
    primeWindowNonzero m L r = true ↔ X ≠ 0 := by
  simp only [primeWindowNonzero, decide_eq_true_eq]
  constructor
  · rintro ⟨p, hpw, hne⟩ hX
    subst hX
    have hp := Cslib.PrimeWindowSign.prime m L ⟨p, hpw⟩
    have hdvd : (p : ℤ) ∣ (r p : ℤ) := Int.modEq_zero_iff_dvd.mp (hr p hpw)
    have hdvdN : p ∣ r p := Int.ofNat_dvd.mp hdvd
    exact hne (Nat.mod_eq_zero_of_dvd hdvdN)
  · intro hX
    by_contra hall
    push Not at hall
    have hdvd_each : ∀ p : Cslib.PrimeWindowSign.primes m L,
        Cslib.PrimeWindowSign.modulus m L p ∣ X := fun p => by
      have hzero : ((r p.val % p.val : ℕ) : ℤ) = 0 := by simp [hall p.val p.property]
      have hmod : (r p.val : ℤ) ≡ 0 [ZMOD (p.val : ℤ)] := by
        rw [Int.ModEq, Int.zero_emod, ← Int.natCast_emod]
        exact hzero
      exact Int.modEq_zero_iff_dvd.mp ((hr p.val p.property).symm.trans hmod)
    have hprod_dvd : (∏ p : Cslib.PrimeWindowSign.primes m L,
        Cslib.PrimeWindowSign.modulus m L p) ∣ X :=
      Fintype.prod_dvd_of_coprime (Cslib.PrimeWindowSign.moduli_pairwise_coprime m L) hdvd_each
    have hpos : 0 < |X| := abs_pos.mpr hX
    have hprod_dvd_abs : (∏ p : Cslib.PrimeWindowSign.primes m L,
        Cslib.PrimeWindowSign.modulus m L p) ∣ |X| := by
      rcases le_or_gt 0 X with h0 | h0
      · rwa [abs_of_nonneg h0]
      · rw [abs_of_neg h0]
        exact dvd_neg.mpr hprod_dvd
    have hprod_le : (∏ p : Cslib.PrimeWindowSign.primes m L,
        Cslib.PrimeWindowSign.modulus m L p) ≤ |X| :=
      Int.le_of_dvd hpos hprod_dvd_abs
    have hmag := Cslib.PrimeWindowSign.magnitude_lt m L X hbound
    have hprod_pos : (0 : ℚ) < (∏ p : Cslib.PrimeWindowSign.primes m L,
        Cslib.PrimeWindowSign.modulus m L p : ℤ) := by
      exact_mod_cast Finset.prod_pos fun p _ => Cslib.PrimeWindowSign.modulus_pos m L p
    have hle_q : ((∏ p : Cslib.PrimeWindowSign.primes m L,
        Cslib.PrimeWindowSign.modulus m L p : ℤ) : ℚ) ≤ |(X : ℚ)| := by
      exact_mod_cast hprod_le
    linarith

private def windowNumerator (Y L B k : ℕ) (r : ℕ → ℕ) : ℕ :=
  Cslib.dyadicResidueNumerator (Nat.primesLE Y \ Nat.primesLE L) B
    fun p => windowCoeff Y L p k (r p)

private theorem windowNumerator_eq_crt (m L k : ℕ) (r : ℕ → ℕ) :
    let Y := Cslib.PrimeWindowSign.cutoff m L
    let B := Y.size + 10
    (windowNumerator Y L B k r : ℚ) / (2 : ℚ) ^ B =
      Cslib.crtCircleApprox (Cslib.PrimeWindowSign.modulus m L) B
        fun p => (windowCoeff Y L p.val k (r p.val) : ℤ) := by
  exact Cslib.dyadicResidueNumerator_eq _ _ _

private def windowFlagStep (Y L B : ℕ) (r : ℕ → ℕ) (k : ℕ) (st : Bool × Bool) : Bool × Bool :=
  if st.1 then st
  else
    let N := windowNumerator Y L B k r
    let fl := decide (2 ^ B ≤ 8 * N) && decide (8 * N ≤ 7 * 2 ^ B)
    (fl, decide (2 * N < 2 ^ B))

private def windowFlagScan (Y L B : ℕ) (r : ℕ → ℕ) : ℕ → Bool × Bool
  | 0 => (false, false)
  | j + 1 => windowFlagStep Y L B r j (windowFlagScan Y L B r j)

/-- Exact prime-window strict positivity test: scans doubling indices
`k = 0, …, Y * Y.size + 1` for the first dyadic circle flag with margin `1/8` and returns `true`
iff the first flagged approximation lies strictly below `1/2`. -/
def primeWindowIsPos (m L : ℕ) (r : ℕ → ℕ) : Bool :=
  let Y := Cslib.PrimeWindowSign.cutoff m L
  let B := Y.size + 10
  let K := Y * Y.size + 1
  let st := windowFlagScan Y L B r (K + 1)
  st.1 && st.2

private theorem circleFlag_eighth_iff (B N : ℕ) :
    Cslib.CircleFlag (1 / 8) ((N : ℚ) / (2 : ℚ) ^ B) ↔
      2 ^ B ≤ 8 * N ∧ 8 * N ≤ 7 * 2 ^ B := by
  have hp : (0 : ℚ) < (2 : ℚ) ^ B := by positivity
  rw [Cslib.CircleFlag]
  have h1 : (1 / 8 : ℚ) ≤ (N : ℚ) / (2 : ℚ) ^ B ↔ (2 : ℚ) ^ B ≤ 8 * (N : ℚ) := by
    rw [div_le_div_iff₀ (by norm_num) hp]; ring_nf
  have h2 : (N : ℚ) / (2 : ℚ) ^ B ≤ 1 - 1 / 8 ↔ 8 * (N : ℚ) ≤ 7 * (2 : ℚ) ^ B := by
    rw [show (1 : ℚ) - 1 / 8 = 7 / 8 by norm_num, div_le_div_iff₀ hp (by norm_num)]; ring_nf
  rw [h1, h2]
  norm_cast

private theorem lt_half_iff (B N : ℕ) :
    (N : ℚ) / (2 : ℚ) ^ B < 1 / 2 ↔ 2 * N < 2 ^ B := by
  have hp : (0 : ℚ) < (2 : ℚ) ^ B := by positivity
  rw [div_lt_div_iff₀ hp (by norm_num)]
  norm_cast
  omega

private theorem windowFlagScan_spec (Y L B : ℕ) (r : ℕ → ℕ) (n : ℕ) :
    ((windowFlagScan Y L B r n).1 = true ↔
      ∃ k < n, Cslib.CircleFlag (1 / 8)
        ((windowNumerator Y L B k r : ℚ) / (2 : ℚ) ^ B)) ∧
    (∀ k < n, Cslib.FirstCircleFlag (1 / 8)
        (fun j => (windowNumerator Y L B j r : ℚ) / (2 : ℚ) ^ B) k →
      windowFlagScan Y L B r n =
        (true, decide ((windowNumerator Y L B k r : ℚ) / (2 : ℚ) ^ B < 1 / 2))) := by
  induction n with
  | zero =>
    simp [windowFlagScan]
  | succ n ih =>
    obtain ⟨hfl, hfirst⟩ := ih
    rw [windowFlagScan, windowFlagStep]
    constructor
    · cases hprev : (windowFlagScan Y L B r n).1 with
      | true =>
        simp only [↓reduceIte, hprev, true_iff]
        obtain ⟨k, hk, hfk⟩ := hfl.mp hprev
        exact ⟨k, by omega, hfk⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
          ← circleFlag_eighth_iff]
        constructor
        · intro hn
          exact ⟨n, Nat.lt_succ_self n, hn⟩
        · rintro ⟨k, hk, hfk⟩
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
          · exact absurd (hfl.mpr ⟨k, hlt, hfk⟩) (by simp [hprev])
          · exact hfk
    · intro k hk hfk
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
      · have hprev := hfirst k hlt hfk
        rw [hprev]
        simp
      · have hno : (windowFlagScan Y L B r k).1 = false := by
          by_contra hne
          obtain ⟨j, hj, hfj⟩ := hfl.mp (Bool.eq_true_of_not_eq_false hne)
          exact hfk.2 j hj hfj
        rw [hno]
        simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, Bool.and_eq_true,
          decide_eq_true_eq, ← circleFlag_eighth_iff, hfk.1, true_and]
        rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, lt_half_iff]

/-- Exactness of `primeWindowIsPos` for any integer `X` with `|X| ≤ 2 ^ m` (positive, zero, or
negative) whose residues on `Cslib.PrimeWindowSign.primes m L` are supplied by `r`. -/
theorem primeWindowIsPos_iff {m L : ℕ} {r : ℕ → ℕ} {X : ℤ}
    (hbound : |X| ≤ (2 : ℤ) ^ m)
    (hr : ∀ p ∈ Cslib.PrimeWindowSign.primes m L, (r p : ℤ) ≡ X [ZMOD (p : ℤ)]) :
    primeWindowIsPos m L r = true ↔ 0 < X := by
  let Y := Cslib.PrimeWindowSign.cutoff m L
  let B := Y.size + 10
  let K := Y * Y.size + 1
  have hnum_eq (j : ℕ) :
      (windowNumerator Y L B j r : ℚ) / (2 : ℚ) ^ B =
        Cslib.crtCircleApprox (Cslib.PrimeWindowSign.modulus m L) B
          fun p => (windowCoeff Y L p.val j (r p.val) : ℤ) :=
    windowNumerator_eq_crt m L j r
  unfold primeWindowIsPos
  change ((windowFlagScan Y L B r (K + 1)).1 && (windowFlagScan Y L B r (K + 1)).2) = true ↔ 0 < X
  by_cases hX : X = 0
  · subst hX
    have hnone : ∀ k, ¬ Cslib.CircleFlag (1 / 8)
        ((windowNumerator Y L B k r : ℚ) / (2 : ℚ) ^ B) := fun k => by
      rw [hnum_eq k]
      exact Cslib.PrimeWindowSign.not_flag_zero_of_coefficients m L _ fun p => by
        simpa only [mul_zero, Cslib.PrimeWindowSign.modulus] using
          windowCoeff_modEq (m := m) (L := L) (k := k) p.property (hr p.val p.property)
    have hfalse : (windowFlagScan Y L B r (K + 1)).1 = false := by
      by_contra hne
      obtain ⟨k, -, hfk⟩ := (windowFlagScan_spec Y L B r (K + 1)).1.mp
        (Bool.eq_true_of_not_eq_false hne)
      exact hnone k hfk
    simp [hfalse]
  · obtain ⟨k, hk, hfirst, hpos, -⟩ :=
      Cslib.PrimeWindowSign.firstCircleFlag_sign_of_coefficients m L
        (fun j p => (windowCoeff Y L p.val j (r p.val) : ℤ)) X hbound hX
        fun j _ p => by
          simpa only [Cslib.PrimeWindowSign.modulus] using
            windowCoeff_modEq (m := m) (L := L) (k := j) p.property (hr p.val p.property)
    have hfirst' : Cslib.FirstCircleFlag (1 / 8)
        (fun j => (windowNumerator Y L B j r : ℚ) / (2 : ℚ) ^ B) k := by
      simpa only [Cslib.FirstCircleFlag, hnum_eq] using hfirst
    have hscan := (windowFlagScan_spec Y L B r (K + 1)).2 k (Nat.lt_succ_of_le hk) hfirst'
    rw [hscan]
    simp only [Bool.true_and, decide_eq_true_eq, hnum_eq k]
    exact hpos.symm

/-! ### Space certification of `primeWindowNonzero` and `primeWindowIsPos` -/

private theorem size_cutoff_bound (m L : ℕ) :
    (Cslib.PrimeWindowSign.cutoff m L).size ≤ 4 * (m.size + L.size) + 23 := by
  have h := Nat.size_sign_prime_cutoff_le m L
  change (Cslib.PrimeWindowSign.cutoff m L).size ≤ _ at h
  omega

private theorem size_doublingLimit_bound (m L : ℕ) :
    (Cslib.PrimeWindowSign.cutoff m L * (Cslib.PrimeWindowSign.cutoff m L).size + 1).size ≤
      8 * (m.size + L.size) + 48 := by
  let Z := max 16 (max m L)
  have hZ : Z.size = max 5 (max m.size L.size) := by
    have hmono : Monotone Nat.size := fun _ _ => Nat.size_le_size
    dsimp only [Z]
    rw [hmono.map_max, hmono.map_max]
    rfl
  have h := Nat.size_prime_window_doubling_index_le (Z := Z) le_rfl
  change (Cslib.PrimeWindowSign.cutoff m L * (Cslib.PrimeWindowSign.cutoff m L).size + 1).size ≤
    8 * Z.size + 8 at h
  omega

private theorem budget_natMax {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {a b : α → ℕ} (ha : ComputableInSpace a encIn encNat Bs)
    (hb : ComputableInSpace b encIn encNat Bs) :
    ComputableInSpace (fun x => max (a x) (b x)) encIn encNat Bs :=
  (budget_ite (budget_natLt ha hb) hb ha).of_enc_eq fun x => by
    simp only [decide_eq_true_eq]
    by_cases h : a x < b x
    · rw [ite_eq_left h, Nat.max_eq_right h.le]
    · rw [ite_eq_right h, Nat.max_eq_left (Nat.not_lt.mp h)]

private theorem budget_cutoff {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {m L : α → ℕ} (hm : ComputableInSpace m encIn encNat Bs)
    (hL : ComputableInSpace L encIn encNat Bs) :
    ComputableInSpace (fun x => Cslib.PrimeWindowSign.cutoff (m x) (L x)) encIn encNat Bs :=
  budget_natMul (budget_const 2)
    (budget_natPow (budget_natMax (budget_const 16) (budget_natMax hm hL)) 4)

private structure NzReg where
  p : ℕ
  found : Bool

private enc_structure encNzReg : NzReg logspace where
  p : encNat, found : encBool

private def nzStep {α : Type} (m L : α → ℕ) (r : α × ℕ → ℕ) (inp : NzReg × α) : Option NzReg :=
  let Y := Cslib.PrimeWindowSign.cutoff (m inp.2) (L inp.2)
  if decide (inp.1.p ≤ Y) then
    if inp.1.found then some ⟨inp.1.p + 1, true⟩
    else if decide inp.1.p.Prime && decide (L inp.2 < inp.1.p) then
      some ⟨inp.1.p + 1, decide (r (inp.2, inp.1.p) % inp.1.p ≠ 0)⟩
    else some ⟨inp.1.p + 1, false⟩
  else none

private def nzTraj {α : Type} (L : α → ℕ) (r : α × ℕ → ℕ) (a : α) (j : ℕ) : NzReg :=
  ⟨j, decide (∃ p < j, p.Prime ∧ L a < p ∧ r (a, p) % p ≠ 0)⟩

/-- **Space certification of `primeWindowNonzero`**: given space-`g` bounds `m`, `L` and a residue
oracle `r (a, p)` running in space `Sr (a, p) ≤ Br a` on primes `p ∈ primes (m a) (L a)`,
`primeWindowNonzero` runs in space `O(g + Br + m.size + L.size + log₂(|encA a| + 2))`. -/
theorem primeWindowNonzero_inSpace {α : Type} {encA : α ↪ List Bool}
    {m L g Br : α → ℕ} {r : α × ℕ → ℕ} {Sr : α × ℕ → ℕ}
    (hm : ComputableInSpace m encA encNat g)
    (hL : ComputableInSpace L encA encNat g)
    (hr : ComputableInSpace r (encProd encA encNat) encNat Sr)
    (hBr : ∀ a, ∀ p ∈ Cslib.PrimeWindowSign.primes (m a) (L a), Sr (a, p) ≤ Br a) :
    ComputableInSpace
      (fun a => primeWindowNonzero (m a) (L a) (fun p => r (a, p)))
      encA encBool
      fun a => g a + Br a + (m a).size + (L a).size + Nat.log2 ((encA a).length + 2) := by
  let S0 (inp : NzReg × α) : ℕ :=
    (encNzReg inp.1).length + g inp.2 + Nat.log2 (encA inp.2).length
  have hreg : ComputableInSpace (fun inp : NzReg × α => inp.1)
      (encProd encNzReg encA) encNzReg S0 :=
    ((ComputableInLogSpace.fst encNzReg encA).inSpace_context
      (.of_le fun _ => Nat.le_add_right _ _)).mono_le fun inp => by dsimp only [S0]; omega
  have hp := encNzReg_p_budget hreg
  have hfound := encNzReg_found_budget hreg
  have hm' : ComputableInSpace (fun inp : NzReg × α => m inp.2)
      (encProd encNzReg encA) encNat S0 :=
    (hm.comp_logSpace (ComputableInLogSpace.snd encNzReg encA)).weaken ⟨4, fun inp => by
      have hlp := log2_length_encProd_le encNzReg encA inp
      dsimp only [S0] at hlp ⊢; omega⟩
  have hL' : ComputableInSpace (fun inp : NzReg × α => L inp.2)
      (encProd encNzReg encA) encNat S0 :=
    (hL.comp_logSpace (ComputableInLogSpace.snd encNzReg encA)).weaken ⟨4, fun inp => by
      have hlp := log2_length_encProd_le encNzReg encA inp
      dsimp only [S0] at hlp ⊢; omega⟩
  have hY := budget_cutoff hm' hL'
  have hcond_le := budget_natLe hp hY
  have hcond_win := budget_boolAnd (budget_comp_linear natPrime hp) (budget_natLt hL' hp)
  have hproj_r : ComputableInLogSpace (fun inp : NzReg × α => (inp.2, inp.1.p))
      (encProd encNzReg encA) (encProd encA encNat) := by fun_prop
  let S1 (inp : NzReg × α) : ℕ := S0 inp + Sr (inp.2, inp.1.p)
  have hr_call : ComputableInSpace (fun inp : NzReg × α => r (inp.2, inp.1.p))
      (encProd encNzReg encA) encNat S1 :=
    (hr.comp_logSpace hproj_r).weaken ⟨4, fun inp => by
      have hlp := log2_length_encProd_le encNzReg encA inp
      dsimp only [S1, S0] at hlp ⊢; omega⟩
  have hp_1 : ComputableInSpace (fun inp : NzReg × α => inp.1.p)
      (encProd encNzReg encA) encNat S1 :=
    hp.mono_le fun _ => Nat.le_add_right _ _
  have hbr_win : ComputableInSpace
      (fun inp : NzReg × α => some (⟨inp.1.p + 1, decide (r (inp.2, inp.1.p) % inp.1.p ≠ 0)⟩ :
        NzReg))
      (encProd encNzReg encA) (encOption encNzReg) S1 :=
    budget_optionSome (encNzReg_mk_budget (budget_natSucc hp_1)
      (budget_boolNot (budget_natIsZero (budget_natMod hr_call hp_1)))) |>.of_enc_eq fun inp => by
        simp only [decide_not]
  have hbr_const (b : Bool) : ComputableInSpace
      (fun inp : NzReg × α => some (⟨inp.1.p + 1, b⟩ : NzReg))
      (encProd encNzReg encA) (encOption encNzReg) S0 :=
    budget_optionSome (encNzReg_mk_budget (budget_natSucc hp) (budget_const b))
  have hinner := hcond_win.ite hbr_win (hbr_const false)
  have hmid := hfound.ite (hbr_const true) hinner
  have hstep := (hcond_le.ite hmid (constZero none)).of_enc_eq (g := nzStep m L r) fun _ => rfl
  let B (a : α) : ℕ :=
    60 * (g a + Br a + (m a).size + (L a).size + Nat.log2 ((encA a).length + 2)) + 600
  have hloop := ComputableInSpace.loopWith
    (r := nzTraj L r)
    (n := fun a => Cslib.PrimeWindowSign.cutoff (m a) (L a) + 1)
    (S := fun _ => 0)
    (B := B)
    (budget_const ⟨0, false⟩)
    hstep
    (fun a => by simp [nzTraj])
    (fun a j hj => by
      have hjle : j ≤ Cslib.PrimeWindowSign.cutoff (m a) (L a) := by omega
      dsimp only [nzTraj]
      simp only [nzStep, hjle, decide_true, ↓reduceIte]
      by_cases hex : ∃ p < j, p.Prime ∧ L a < p ∧ r (a, p) % p ≠ 0
      · have hex' : ∃ p < j + 1, p.Prime ∧ L a < p ∧ r (a, p) % p ≠ 0 :=
          let ⟨p, hpj, hrest⟩ := hex; ⟨p, by omega, hrest⟩
        simp only [hex, hex', decide_true, ↓reduceIte]
      · simp only [hex, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases hw : j.Prime ∧ L a < j
        · simp only [hw, decide_true, Bool.and_self, ↓reduceIte, Option.some.injEq, NzReg.mk.injEq,
            true_and]
          rw [Bool.eq_iff_iff]
          simp only [decide_eq_true_eq]
          constructor
          · intro hne; exact ⟨j, Nat.lt_succ_self j, hw.1, hw.2, hne⟩
          · rintro ⟨p, hpj, hp1, hp2, hp3⟩
            rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hpj) with hlt | rfl
            · exact absurd ⟨p, hlt, hp1, hp2, hp3⟩ hex
            · exact hp3
        · have hbf : (decide j.Prime && decide (L a < j)) = false := by
            simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; tauto
          simp only [hbf, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, NzReg.mk.injEq,
            true_and]
          symm
          rw [decide_eq_false_iff_not]
          rintro ⟨p, hpj, hp1, hp2, hp3⟩
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hpj) with hlt | rfl
          · exact hex ⟨p, hlt, hp1, hp2, hp3⟩
          · exact hw ⟨hp1, hp2⟩)
    (fun a => by
      dsimp only [nzTraj]
      simp only [nzStep, Nat.not_le_of_gt (Nat.lt_succ_self _), decide_false,
        Bool.false_eq_true, ↓reduceIte])
    (fun a j hj => by
      have hcut := size_cutoff_bound (m a) (L a)
      have hj_len : (encNat j).length ≤ 4 * ((m a).size + (L a).size) + 25 := by
        have h1 := length_encNat_mono hj
        have h2 := length_encNat_add_le_add (Cslib.PrimeWindowSign.cutoff (m a) (L a)) 1
        have h3 : (encNat (Cslib.PrimeWindowSign.cutoff (m a) (L a))).length =
            (Cslib.PrimeWindowSign.cutoff (m a) (L a)).size := length_encNat_eq_size _
        have h4 : (encNat 1).length = 1 := rfl
        omega
      have hreg_len : (encNzReg (nzTraj L r a j)).length ≤
          8 * ((m a).size + (L a).size) + 55 := by
        simp only [encNzReg_apply, encNzRegFields, length_encProd, encBool_apply,
          List.length_singleton, nzTraj]
        omega
      have hlog_a : Nat.log2 (encA a).length ≤ Nat.log2 ((encA a).length + 2) :=
        Nat.log2_mono_le (by omega)
      dsimp only [S0, S1, B]
      split_ifs with hle hfound' hwin
      · omega
      · have hpw : j ∈ Cslib.PrimeWindowSign.primes (m a) (L a) := by
          rw [Cslib.PrimeWindowSign.primes, Nat.mem_primesLE_sdiff_primesLE_iff]
          have hle' : j ≤ Cslib.PrimeWindowSign.cutoff (m a) (L a) := by
            have h := decide_eq_true_iff.mp hle
            simpa only [nzTraj] using h
          have hw' := Bool.and_eq_true_iff.mp (by simpa only [nzTraj] using hwin)
          exact ⟨of_decide_eq_true hw'.1, of_decide_eq_true hw'.2, hle'⟩
        have hSr := hBr a j hpw
        change (encNzReg (nzTraj L r a j)).length + g a + Nat.log2 (encA a).length +
            ((encNzReg (nzTraj L r a j)).length + g a + Nat.log2 (encA a).length +
              ((encNzReg (nzTraj L r a j)).length + g a + Nat.log2 (encA a).length +
                ((encNzReg (nzTraj L r a j)).length + g a + Nat.log2 (encA a).length +
                  Sr (a, j)))) ≤ _
        omega
      · omega
      · omega)
  refine ((encNzReg_found_budget hloop).of_enc_eq fun a => ?_).weaken ⟨700, fun a => by
    have hlog := Nat.log2_mono_le (show (encA a).length ≤ (encA a).length + 2 by omega)
    dsimp only [B]; omega⟩
  congr 1
  simp only [nzTraj, primeWindowNonzero]
  rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨p, hpw, h3⟩
    obtain ⟨h1, h2, hle⟩ := Nat.mem_primesLE_sdiff_primesLE_iff.mp hpw
    exact ⟨p, by omega, h1, h2, h3⟩
  · rintro ⟨p, hp, h1, h2, h3⟩
    exact ⟨p, (Nat.mem_primesLE_sdiff_primesLE_iff).mpr ⟨h1, h2, by omega⟩, h3⟩

private structure NumReg where
  p : ℕ
  k : ℕ
  acc : ℕ

private enc_structure encNumReg : NumReg logspace where
  p : encNat, k : encNat, acc : encNat

private def numStep {α : Type} (m L : α → ℕ) (r : α × ℕ → ℕ)
    (inp : NumReg × (ℕ × α)) : Option NumReg :=
  let Y := Cslib.PrimeWindowSign.cutoff (m inp.2.2) (L inp.2.2)
  let B := Y.size + 10
  if decide (inp.1.p ≤ Y) then
    if decide inp.1.p.Prime && decide (L inp.2.2 < inp.1.p) then
      let c := windowCoeff Y (L inp.2.2) inp.1.p inp.1.k (r (inp.2.2, inp.1.p))
      let term := (2 ^ B * c) / inp.1.p
      some ⟨inp.1.p + 1, inp.1.k, (inp.1.acc + term) % 2 ^ B⟩
    else
      some ⟨inp.1.p + 1, inp.1.k, inp.1.acc⟩
  else none

private def numTraj {α : Type} (m L : α → ℕ) (r : α × ℕ → ℕ) (ka : ℕ × α) (j : ℕ) : NumReg :=
  let Y := Cslib.PrimeWindowSign.cutoff (m ka.2) (L ka.2)
  let B := Y.size + 10
  ⟨j, ka.1, (∑ p ∈ Finset.range j,
    if p.Prime ∧ L ka.2 < p then
      (2 ^ B * windowCoeff Y (L ka.2) p ka.1 (r (ka.2, p))) / p
    else 0) % 2 ^ B⟩

private theorem windowNumerator_inSpace {α : Type} {encA : α ↪ List Bool}
    {m L g Br : α → ℕ} {r : α × ℕ → ℕ} {Sr : α × ℕ → ℕ}
    (hm : ComputableInSpace m encA encNat g)
    (hL : ComputableInSpace L encA encNat g)
    (hr : ComputableInSpace r (encProd encA encNat) encNat Sr)
    (hBr : ∀ a, ∀ p ∈ Cslib.PrimeWindowSign.primes (m a) (L a), Sr (a, p) ≤ Br a) :
    ComputableInSpace
      (fun ka : ℕ × α =>
        let Y := Cslib.PrimeWindowSign.cutoff (m ka.2) (L ka.2)
        windowNumerator Y (L ka.2) (Y.size + 10) ka.1 (fun p => r (ka.2, p)))
      (encProd encNat encA) encNat
      fun ka =>
        g ka.2 + Br ka.2 + (m ka.2).size + (L ka.2).size + (encNat ka.1).length +
          Nat.log2 ((encA ka.2).length + 2) := by
  let encIn := encProd encNat encA
  let S0 (inp : NumReg × (ℕ × α)) : ℕ :=
    (encNumReg inp.1).length + (encNat inp.2.1).length + g inp.2.2 +
      (m inp.2.2).size + (L inp.2.2).size + Nat.log2 (encA inp.2.2).length
  have hlog_inp (inp : NumReg × (ℕ × α)) :
      Nat.log2 (encProd encNumReg encIn inp).length ≤
        2 * (encNumReg inp.1).length + 2 * (encNat inp.2.1).length +
          Nat.log2 (encA inp.2.2).length + 6 := by
    have h1 := log2_length_encProd_le encNumReg encIn inp
    have h2 := log2_length_encProd_le encNat encA inp.2
    dsimp only [encIn] at h1 h2 ⊢
    omega
  have hreg : ComputableInSpace (fun inp : NumReg × (ℕ × α) => inp.1)
      (encProd encNumReg encIn) encNumReg S0 :=
    ((ComputableInLogSpace.fst encNumReg encIn).inSpace_context
      (.of_le fun _ => Nat.le_add_right _ _)).weaken ⟨6, fun inp => by
        have := log2_length_encProd_le encNat encA inp.2
        dsimp only [S0, encIn] at this ⊢; omega⟩
  have hp := encNumReg_p_budget hreg
  have hk := encNumReg_k_budget hreg
  have hacc := encNumReg_acc_budget hreg
  have hproj_a : ComputableInLogSpace (fun inp : NumReg × (ℕ × α) => inp.2.2)
      (encProd encNumReg encIn) encA := by fun_prop
  have hm' : ComputableInSpace (fun inp : NumReg × (ℕ × α) => m inp.2.2)
      (encProd encNumReg encIn) encNat S0 :=
    (hm.comp_logSpace hproj_a).weaken ⟨6, fun inp => by
      have := hlog_inp inp; dsimp only [S0] at *; omega⟩
  have hL' : ComputableInSpace (fun inp : NumReg × (ℕ × α) => L inp.2.2)
      (encProd encNumReg encIn) encNat S0 :=
    (hL.comp_logSpace hproj_a).weaken ⟨6, fun inp => by
      have := hlog_inp inp; dsimp only [S0] at *; omega⟩
  have hY := budget_cutoff hm' hL'
  have hcond_le := budget_natLe hp hY
  have hcond_win := budget_boolAnd (budget_comp_linear natPrime hp) (budget_natLt hL' hp)
  have hproj_r : ComputableInLogSpace (fun inp : NumReg × (ℕ × α) => (inp.2.2, inp.1.p))
      (encProd encNumReg encIn) (encProd encA encNat) := by fun_prop
  let S1 (inp : NumReg × (ℕ × α)) : ℕ := S0 inp + Sr (inp.2.2, inp.1.p)
  have hr_call : ComputableInSpace (fun inp : NumReg × (ℕ × α) => r (inp.2.2, inp.1.p))
      (encProd encNumReg encIn) encNat S1 :=
    (hr.comp_logSpace hproj_r).weaken ⟨6, fun inp => by
      have := hlog_inp inp; dsimp only [S1, S0] at *; omega⟩
  have hY1 : ComputableInSpace
      (fun inp : NumReg × (ℕ × α) => Cslib.PrimeWindowSign.cutoff (m inp.2.2) (L inp.2.2))
      (encProd encNumReg encIn) encNat S1 := hY.mono_le fun _ => Nat.le_add_right _ _
  have hL1 : ComputableInSpace (fun inp : NumReg × (ℕ × α) => L inp.2.2)
      (encProd encNumReg encIn) encNat S1 := hL'.mono_le fun _ => Nat.le_add_right _ _
  have hp1 : ComputableInSpace (fun inp : NumReg × (ℕ × α) => inp.1.p)
      (encProd encNumReg encIn) encNat S1 := hp.mono_le fun _ => Nat.le_add_right _ _
  have hk1 : ComputableInSpace (fun inp : NumReg × (ℕ × α) => inp.1.k)
      (encProd encNumReg encIn) encNat S1 := hk.mono_le fun _ => Nat.le_add_right _ _
  have hacc1 : ComputableInSpace (fun inp : NumReg × (ℕ × α) => inp.1.acc)
      (encProd encNumReg encIn) encNat S1 := hacc.mono_le fun _ => Nat.le_add_right _ _
  have hB1 : ComputableInSpace
      (fun inp : NumReg × (ℕ × α) =>
        (Cslib.PrimeWindowSign.cutoff (m inp.2.2) (L inp.2.2)).size + 10)
      (encProd encNumReg encIn) encNat S1 :=
    budget_natAdd (budget_comp_linear natSize hY1) (budget_const 10)
  have htwoB1 : ComputableInSpace
      (fun inp : NumReg × (ℕ × α) =>
        2 ^ ((Cslib.PrimeWindowSign.cutoff (m inp.2.2) (L inp.2.2)).size + 10))
      (encProd encNumReg encIn) encNat S1 :=
    budget_twoPow hB1 ⟨34, fun inp => by
      have := size_cutoff_bound (m inp.2.2) (L inp.2.2)
      dsimp only [S1, S0]; omega⟩
  have hcoeff := budget_comp_linear windowCoeff_inSpace
    (encCoeffArgs_mk_budget hY1 hL1 hp1 hk1 hr_call)
  have hterm := budget_natDiv (budget_natMul htwoB1 hcoeff) hp1
  have hacc' := budget_natMod (budget_natAdd hacc1 hterm) htwoB1
  have hbr_win : ComputableInSpace
      (fun inp : NumReg × (ℕ × α) =>
        let Y := Cslib.PrimeWindowSign.cutoff (m inp.2.2) (L inp.2.2)
        let B := Y.size + 10
        let c := windowCoeff Y (L inp.2.2) inp.1.p inp.1.k (r (inp.2.2, inp.1.p))
        some (⟨inp.1.p + 1, inp.1.k, (inp.1.acc + (2 ^ B * c) / inp.1.p) % 2 ^ B⟩ : NumReg))
      (encProd encNumReg encIn) (encOption encNumReg) S1 :=
    budget_optionSome (encNumReg_mk_budget (budget_natSucc hp1) hk1 hacc')
  have hbr_skip : ComputableInSpace
      (fun inp : NumReg × (ℕ × α) => some (⟨inp.1.p + 1, inp.1.k, inp.1.acc⟩ : NumReg))
      (encProd encNumReg encIn) (encOption encNumReg) S0 :=
    budget_optionSome (encNumReg_mk_budget (budget_natSucc hp) hk hacc)
  have hstep := (hcond_le.ite (hcond_win.ite hbr_win hbr_skip) (constZero none)).of_enc_eq
    (g := numStep m L r) fun _ => rfl
  have hk_init : ComputableInSpace (fun ka : ℕ × α => ka.1) encIn encNat
      fun ka => (encNat ka.1).length + Nat.log2 (encA ka.2).length :=
    (ComputableInLogSpace.fst encNat encA).inSpace_context (.of_le fun _ => Nat.le_add_right _ _)
  have hinit := encNumReg_mk_budget (budget_const 0) hk_init (budget_const 0)
  let Bbound (ka : ℕ × α) : ℕ :=
    80 * (g ka.2 + Br ka.2 + (m ka.2).size + (L ka.2).size + (encNat ka.1).length +
      Nat.log2 ((encA ka.2).length + 2)) + 800
  have hloop := ComputableInSpace.loopWith
    (r := numTraj m L r)
    (n := fun ka => Cslib.PrimeWindowSign.cutoff (m ka.2) (L ka.2) + 1)
    (B := Bbound)
    hinit
    hstep
    (fun ka => by simp [numTraj])
    (fun ka j hj => by
      have hjle : j ≤ Cslib.PrimeWindowSign.cutoff (m ka.2) (L ka.2) := by omega
      dsimp only [numTraj]
      simp only [numStep, hjle, decide_true, ↓reduceIte, Finset.sum_range_succ]
      by_cases hw : j.Prime ∧ L ka.2 < j
      · simp only [hw, decide_true, Bool.and_self, ↓reduceIte, Option.some.injEq, NumReg.mk.injEq,
          true_and]
        rw [Nat.mod_add_mod]
      · have hbf : (decide j.Prime && decide (L ka.2 < j)) = false := by
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; tauto
        simp only [hbf, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, NumReg.mk.injEq,
          true_and]
        simp [hw])
    (fun ka => by
      dsimp only [numTraj]
      simp only [numStep, Nat.not_le_of_gt (Nat.lt_succ_self _), decide_false,
        Bool.false_eq_true, ↓reduceIte])
    (fun ka j hj => by
      have hcut := size_cutoff_bound (m ka.2) (L ka.2)
      have hj_len : (encNat j).length ≤ 4 * ((m ka.2).size + (L ka.2).size) + 25 := by
        have h1 := length_encNat_mono hj
        have h2 := length_encNat_add_le_add (Cslib.PrimeWindowSign.cutoff (m ka.2) (L ka.2)) 1
        have h3 : (encNat (Cslib.PrimeWindowSign.cutoff (m ka.2) (L ka.2))).length =
            (Cslib.PrimeWindowSign.cutoff (m ka.2) (L ka.2)).size := length_encNat_eq_size _
        have h4 : (encNat 1).length = 1 := rfl
        omega
      have hacc_len : (encNat (numTraj m L r ka j).acc).length ≤
          4 * ((m ka.2).size + (L ka.2).size) + 33 := by
        dsimp only [numTraj]
        have hlt : (∑ p ∈ Finset.range j,
            if p.Prime ∧ L ka.2 < p then
              (2 ^ ((Cslib.PrimeWindowSign.cutoff (m ka.2) (L ka.2)).size + 10) *
                windowCoeff (Cslib.PrimeWindowSign.cutoff (m ka.2) (L ka.2)) (L ka.2) p ka.1
                  (r (ka.2, p))) / p
            else 0) % 2 ^ ((Cslib.PrimeWindowSign.cutoff (m ka.2) (L ka.2)).size + 10) <
            2 ^ ((Cslib.PrimeWindowSign.cutoff (m ka.2) (L ka.2)).size + 10) :=
          Nat.mod_lt _ (Nat.two_pow_pos _)
        have h1 := length_encNat_le_of_lt_two_pow hlt
        omega
      have hreg_len : (encNumReg (numTraj m L r ka j)).length ≤
          12 * ((m ka.2).size + (L ka.2).size) + 2 * (encNat ka.1).length + 86 := by
        simp only [encNumReg_apply, encNumRegFields, length_encProd]
        change 2 * (encNat j).length + 1 + (2 * (encNat ka.1).length + 1 +
          (encNat (numTraj m L r ka j).acc).length) ≤ _
        omega
      have hlog_a : Nat.log2 (encA ka.2).length ≤ Nat.log2 ((encA ka.2).length + 2) :=
        Nat.log2_mono_le (by omega)
      dsimp only [S0, S1, Bbound] at hreg_len ⊢
      split_ifs with hle hwin
      · have hpw : j ∈ Cslib.PrimeWindowSign.primes (m ka.2) (L ka.2) := by
          rw [Cslib.PrimeWindowSign.primes, Nat.mem_primesLE_sdiff_primesLE_iff]
          have hle' : j ≤ Cslib.PrimeWindowSign.cutoff (m ka.2) (L ka.2) := by
            have h := decide_eq_true_iff.mp hle
            simpa only [numTraj] using h
          have hw' := Bool.and_eq_true_iff.mp (by simpa only [numTraj] using hwin)
          exact ⟨of_decide_eq_true hw'.1, of_decide_eq_true hw'.2, hle'⟩
        have hSr := hBr ka.2 j hpw
        change (encNumReg (numTraj m L r ka j)).length + (encNat ka.1).length + g ka.2 +
            (m ka.2).size + (L ka.2).size + Nat.log2 (encA ka.2).length +
            ((encNumReg (numTraj m L r ka j)).length + (encNat ka.1).length + g ka.2 +
              (m ka.2).size + (L ka.2).size + Nat.log2 (encA ka.2).length +
              ((encNumReg (numTraj m L r ka j)).length + (encNat ka.1).length + g ka.2 +
                (m ka.2).size + (L ka.2).size + Nat.log2 (encA ka.2).length + Sr (ka.2, j))) ≤ _
        omega
      · omega
      · omega)
  refine ((encNumReg_acc_budget hloop).of_enc_eq fun ka => ?_).weaken ⟨900, fun ka => by
    have h1 := log2_length_encProd_le encNat encA ka
    have h2 : Nat.log2 (encA ka.2).length ≤ Nat.log2 ((encA ka.2).length + 2) :=
      Nat.log2_mono_le (by omega)
    dsimp only [Bbound, encIn] at h1 ⊢
    omega⟩
  congr 1
  simp only [numTraj, windowNumerator, Cslib.dyadicResidueNumerator]
  congr 1
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext p
  simp only [Finset.mem_filter, Finset.mem_range, Nat.mem_primesLE_sdiff_primesLE_iff]
  constructor
  · rintro ⟨hp1, hp2, hle⟩; exact ⟨by omega, hp1, hp2⟩
  · rintro ⟨hp, hp1, hp2⟩; exact ⟨hp1, hp2, by omega⟩

private structure SignReg where
  k : ℕ
  flagged : Bool
  pos : Bool

private enc_structure encSignReg : SignReg logspace where
  k : encNat, flagged : encBool, pos : encBool

private def signStep {α : Type} (m L : α → ℕ) (r : α × ℕ → ℕ)
    (inp : SignReg × α) : Option SignReg :=
  let Y := Cslib.PrimeWindowSign.cutoff (m inp.2) (L inp.2)
  let B := Y.size + 10
  let K := Y * Y.size + 1
  if decide (inp.1.k ≤ K) then
    if inp.1.flagged then some ⟨inp.1.k + 1, true, inp.1.pos⟩
    else
      let N := windowNumerator Y (L inp.2) B inp.1.k (fun p => r (inp.2, p))
      let fl := decide (2 ^ B ≤ 8 * N) && decide (8 * N ≤ 7 * 2 ^ B)
      some ⟨inp.1.k + 1, fl, decide (2 * N < 2 ^ B)⟩
  else none

private def signTraj {α : Type} (m L : α → ℕ) (r : α × ℕ → ℕ) (a : α) (j : ℕ) : SignReg :=
  let Y := Cslib.PrimeWindowSign.cutoff (m a) (L a)
  let st := windowFlagScan Y (L a) (Y.size + 10) (fun p => r (a, p)) j
  ⟨j, st.1, st.2⟩

private theorem signStep_windowFlagStep (Y L B : ℕ) (r : ℕ → ℕ) (j : ℕ) (st : Bool × Bool) :
    (if st.1 = true then some (⟨j + 1, true, st.2⟩ : SignReg)
     else some ⟨j + 1,
       decide (2 ^ B ≤ 8 * windowNumerator Y L B j r) &&
         decide (8 * windowNumerator Y L B j r ≤ 7 * 2 ^ B),
       decide (2 * windowNumerator Y L B j r < 2 ^ B)⟩) =
    some ⟨j + 1, (windowFlagStep Y L B r j st).1, (windowFlagStep Y L B r j st).2⟩ := by
  rcases st with ⟨_ | _, _⟩ <;> rfl

/-- **Space certification of `primeWindowIsPos`**: given space-`g` bounds `m`, `L` and a residue
oracle `r (a, p)` running in space `Sr (a, p) ≤ Br a` on primes `p ∈ primes (m a) (L a)`,
`primeWindowIsPos` runs in space `O(g + Br + m.size + L.size + log₂(|encA a| + 2))`. -/
theorem primeWindowIsPos_inSpace {α : Type} {encA : α ↪ List Bool}
    {m L g Br : α → ℕ} {r : α × ℕ → ℕ} {Sr : α × ℕ → ℕ}
    (hm : ComputableInSpace m encA encNat g)
    (hL : ComputableInSpace L encA encNat g)
    (hr : ComputableInSpace r (encProd encA encNat) encNat Sr)
    (hBr : ∀ a, ∀ p ∈ Cslib.PrimeWindowSign.primes (m a) (L a), Sr (a, p) ≤ Br a) :
    ComputableInSpace
      (fun a => primeWindowIsPos (m a) (L a) (fun p => r (a, p)))
      encA encBool
      fun a => g a + Br a + (m a).size + (L a).size + Nat.log2 ((encA a).length + 2) := by
  let S0 (inp : SignReg × α) : ℕ :=
    (encSignReg inp.1).length + g inp.2 + Br inp.2 + (m inp.2).size + (L inp.2).size +
      Nat.log2 ((encA inp.2).length + 2)
  have hlog_a (a : α) : Nat.log2 (encA a).length ≤ Nat.log2 ((encA a).length + 2) :=
    Nat.log2_mono_le (by omega)
  have hreg : ComputableInSpace (fun inp : SignReg × α => inp.1)
      (encProd encSignReg encA) encSignReg S0 :=
    ((ComputableInLogSpace.fst encSignReg encA).inSpace_context
      (.of_le fun _ => Nat.le_add_right _ _)).mono_le fun inp => by
        have := hlog_a inp.2; dsimp only [S0]; omega
  have hk := encSignReg_k_budget hreg
  have hfl := encSignReg_flagged_budget hreg
  have hpos := encSignReg_pos_budget hreg
  have hm' : ComputableInSpace (fun inp : SignReg × α => m inp.2)
      (encProd encSignReg encA) encNat S0 :=
    (hm.comp_logSpace (ComputableInLogSpace.snd encSignReg encA)).weaken ⟨4, fun inp => by
      have hlp := log2_length_encProd_le encSignReg encA inp
      have := hlog_a inp.2; dsimp only [S0] at hlp ⊢; omega⟩
  have hL' : ComputableInSpace (fun inp : SignReg × α => L inp.2)
      (encProd encSignReg encA) encNat S0 :=
    (hL.comp_logSpace (ComputableInLogSpace.snd encSignReg encA)).weaken ⟨4, fun inp => by
      have hlp := log2_length_encProd_le encSignReg encA inp
      have := hlog_a inp.2; dsimp only [S0] at hlp ⊢; omega⟩
  have hY := budget_cutoff hm' hL'
  have hYsz := budget_comp_linear natSize hY
  have hK := budget_natSucc (budget_natMul hY hYsz)
  have hB := budget_natAdd hYsz (budget_const 10)
  have htwoB : ComputableInSpace
      (fun inp : SignReg × α =>
        2 ^ ((Cslib.PrimeWindowSign.cutoff (m inp.2) (L inp.2)).size + 10))
      (encProd encSignReg encA) encNat S0 :=
    budget_twoPow hB ⟨34, fun inp => by
      have := size_cutoff_bound (m inp.2) (L inp.2)
      dsimp only [S0]; omega⟩
  have hproj_num : ComputableInLogSpace (fun inp : SignReg × α => (inp.1.k, inp.2))
      (encProd encSignReg encA) (encProd encNat encA) := by fun_prop
  have hnum : ComputableInSpace
      (fun inp : SignReg × α =>
        let Y := Cslib.PrimeWindowSign.cutoff (m inp.2) (L inp.2)
        windowNumerator Y (L inp.2) (Y.size + 10) inp.1.k (fun p => r (inp.2, p)))
      (encProd encSignReg encA) encNat S0 :=
    ((windowNumerator_inSpace hm hL hr hBr).comp_logSpace hproj_num).weaken ⟨6, fun inp => by
      have hlp := log2_length_encProd_le encSignReg encA inp
      have hk_len : (encNat inp.1.k).length ≤ (encSignReg inp.1).length := by
        simp only [encSignReg_apply, encSignRegFields, length_encProd]; omega
      have := hlog_a inp.2
      dsimp only [S0] at hlp ⊢
      omega⟩
  have h8N := budget_natMul (budget_const 8) hnum
  have hfl_new := budget_boolAnd (budget_natLe htwoB h8N)
    (budget_natLe h8N (budget_natMul (budget_const 7) htwoB))
  have hpos_new := budget_natLt (budget_natMul (budget_const 2) hnum) htwoB
  have hstep : ComputableInSpace (signStep m L r) (encProd encSignReg encA)
      (encOption encSignReg) S0 :=
    (budget_ite (budget_natLe hk hK)
      (budget_ite hfl
        (budget_optionSome (encSignReg_mk_budget (budget_natSucc hk) (budget_const true) hpos))
        (budget_optionSome (encSignReg_mk_budget (budget_natSucc hk) hfl_new hpos_new)))
      (budget_const none)).of_enc_eq fun _ => rfl
  let Bbound (a : α) : ℕ :=
    30 * (g a + Br a + (m a).size + (L a).size + Nat.log2 ((encA a).length + 2)) + 200
  have hloop := ComputableInSpace.loopWith
    (r := signTraj m L r)
    (n := fun a =>
      Cslib.PrimeWindowSign.cutoff (m a) (L a) *
        (Cslib.PrimeWindowSign.cutoff (m a) (L a)).size + 1 + 1)
    (S := fun _ => 0)
    (B := Bbound)
    (budget_const ⟨0, false, false⟩)
    hstep
    (fun a => by simp [signTraj, windowFlagScan])
    (fun a j hj => by
      have hjle : j ≤ Cslib.PrimeWindowSign.cutoff (m a) (L a) *
          (Cslib.PrimeWindowSign.cutoff (m a) (L a)).size + 1 := by omega
      simp only [signStep, signTraj, hjle, decide_true, ↓reduceIte, windowFlagScan]
      exact signStep_windowFlagStep _ _ _ _ _ _)
    (fun a => by
      simp only [signStep, signTraj, Nat.not_le_of_gt (Nat.lt_succ_self _), decide_false,
        Bool.false_eq_true, ↓reduceIte])
    (fun a j hj => by
      have hK_sz := size_doublingLimit_bound (m a) (L a)
      have hj_len : (encNat j).length ≤ 8 * ((m a).size + (L a).size) + 50 := by
        have h1 := length_encNat_mono hj
        have h2 := length_encNat_add_le_add
          (Cslib.PrimeWindowSign.cutoff (m a) (L a) *
            (Cslib.PrimeWindowSign.cutoff (m a) (L a)).size + 1) 1
        have h3 : (encNat (Cslib.PrimeWindowSign.cutoff (m a) (L a) *
            (Cslib.PrimeWindowSign.cutoff (m a) (L a)).size + 1)).length =
            (Cslib.PrimeWindowSign.cutoff (m a) (L a) *
              (Cslib.PrimeWindowSign.cutoff (m a) (L a)).size + 1).size :=
          length_encNat_eq_size _
        have h4 : (encNat 1).length = 1 := rfl
        omega
      have hreg_len : (encSignReg (signTraj m L r a j)).length ≤
          16 * ((m a).size + (L a).size) + 110 := by
        simp only [encSignReg_apply, encSignRegFields, length_encProd, encBool_apply,
          List.length_singleton, signTraj]
        omega
      dsimp only [S0, Bbound]
      omega)
  have hout := budget_boolAnd (encSignReg_flagged_budget hloop) (encSignReg_pos_budget hloop)
  exact (hout.of_enc_eq fun _ => rfl).weaken ⟨300, fun a => by
    have := hlog_a a
    dsimp only [Bbound]; omega⟩

end Turing.MultiTapeTM.ComputableInSpace
