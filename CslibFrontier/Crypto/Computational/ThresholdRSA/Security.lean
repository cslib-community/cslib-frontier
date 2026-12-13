/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
public import CslibFrontier.Crypto.Computational.RSAUnitInversion
public import CslibFrontier.Crypto.Computational.ThresholdRSA.Scheme
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Computability.Interactive.Security.Oracle
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Computational.UnitSampling
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Foundations.Data.Nat.Bits
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryBoundedSimulation
import CslibFrontier.Languages.Probabilistic.UniformNat
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.EncLen
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.Finite.Basic

/-!
# Computational security of Shoup's `2Δ`-scaled threshold RSA

This module proves static-corruption existential unforgeability under chosen-message attack in
the random-oracle model (`ThresholdRSASecure`) for the word-level Shoup `2Δ`-scaled threshold RSA
signature scheme (`CslibFrontier/Crypto/Computational/ThresholdRSA/Scheme.lean`) under the
existing RSA inversion assumptions `RSAUnitOneWay` and `RSAOneWay` (`[Shoup2000Threshold]`,
EUROCRYPT 2000, §4.1–4.2, Theorem 1).

## Model scope and deviations from `[Shoup2000Threshold]`

1. **Unforgeability without robustness layer**: formalizes the core `2Δ`-scaled partial signing,
   combination, and Bézout extraction protocol without Shoup's verification keys `v, VK_i = v^{s_i}
   mod N` or NIZK proofs of partial-signature correctness `(c, z)`.
2. **Single-uncorrupted-query freshness**: `realThresholdOracle` records `msg` as signed as soon as
   *any single* uncorrupted server is queried on `msg` (`!signed.contains out.1`). This matches
   Shoup's unforgeability condition when `|rawC| = threshold - 1` (where `1` uncorrupted share plus
   `threshold - 1` corrupted shares suffices to combine), and is weaker when
   `|rawC| < threshold - 1`.
3. **Random oracle codomain and fixed `(parties, threshold)`**: `realHashLookup` maps directly into
   `(ZMod N)ˣ`, `parties` and `threshold` are fixed constants independent of `n`, and
   `ThresholdForger.corrupt` does not pass auxiliary state to `ThresholdForger.forge`.

## Main definitions

* `Cslib.Crypto.ThresholdRSA.safePrimeM`, `Cslib.Crypto.ThresholdRSA.SafePrimeRSAWitness`:
  safe-prime RSA witness `p = 2 * p' + 1`, `q = 2 * q' + 1` with `p', q' > parties` and
  `Nat.Coprime e (4 * (parties!) ^ 2)`.
* `Cslib.Crypto.ThresholdRSA.padCoalition`: deterministic padding of a coalition of size `< t` to
  `t - 1`.
* `Cslib.Crypto.ThresholdRSA.simLagrangeInt0`, `Cslib.Crypto.ThresholdRSA.simLagrangeIntAt`,
  `Cslib.Crypto.ThresholdRSA.thresholdSimPartialWord`: Shoup's integer Lagrange partial-signature
  simulator from `t - 1` corrupted shares and a target `e`-th root `u` of the message digest.
* `Cslib.Crypto.ThresholdRSA.ThresholdForger`, `Cslib.Crypto.ThresholdRSA.ThresholdForger.IsPPT`,
  `Cslib.Crypto.ThresholdRSA.shamirPoly`, `Cslib.Crypto.ThresholdRSA.realHashLookup`,
  `Cslib.Crypto.ThresholdRSA.realThresholdOracle`,
  `Cslib.Crypto.ThresholdRSA.thresholdRSAEufCmaGame`,
  `Cslib.Crypto.ThresholdRSA.ThresholdRSASecure`: static-corruption ROM EUF-CMA game and
  security predicate against two-stage uniform PPT / oracle-PPT forgers.
* `Cslib.Crypto.ThresholdRSA.thresholdRSAToUnitRSA`: strict PPT reduction from `ThresholdForger`
  to `RSAInverter` (`rsaUnitInversionGame`).

## Main results

* `Cslib.Crypto.ThresholdRSA.thresholdSimPartialWord_eq_partialSigShoup`: exact algebraic match
  between simulated and real Shoup partial signatures on safe-prime RSA keys.
* `Cslib.Crypto.ThresholdRSA.computableInPolyTime_thresholdSimPartialWord`: polynomial-time
  certificate for the word-level partial-signature simulator.
* `Cslib.Crypto.ThresholdRSA.isPPT_thresholdRSAToUnitRSA`: strict PPT certificate for the
  reduction `thresholdRSAToUnitRSA`.
* `Cslib.Crypto.ThresholdRSA.succProbability_thresholdRSAEufCmaGame_le`: concrete reduction bound
  relating `thresholdRSAEufCmaGame` to `rsaUnitInversionGame` of `thresholdRSAToUnitRSA`.
* `Cslib.Crypto.ThresholdRSA.RSAUnitOneWay.thresholdRSA_eufCma`,
  `Cslib.Crypto.ThresholdRSA.RSAOneWay.thresholdRSA_eufCma`: EUF-CMA security from `RSAUnitOneWay`
  and `RSAOneWay`.

## References

* [V. Shoup, *Practical Threshold Signatures*, EUROCRYPT 2000, §4.1–4.2,
  Theorem 1][Shoup2000Threshold].
-/

public section

namespace Cslib.Crypto.ThresholdRSA

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM Protocols.ThresholdRSA
open scoped BigOperators ENNReal NNReal

/-! ### 1. Safe-prime RSA keys and group exponent `2 * p' * q'` -/

/-- Canonical safe-prime subgroup order `m = ((p - 1) / 2) * ((q - 1) / 2)` extracted from an
`RSADesc`. -/
@[expose] def safePrimeM (desc : RSADesc) : ℕ :=
  ((desc.p - 1) / 2) * ((desc.q - 1) / 2)

/-- Witness that `desc` is a safe-prime RSA key suitable for `parties`-party `threshold`-threshold
Shoup RSA: `desc.p = 2 * p' + 1`, `desc.q = 2 * q' + 1` with Sophie Germain primes
`p', q' > parties`, `1 ≤ threshold ≤ parties`, and `Nat.Coprime desc.e (4 * (parties!) ^ 2)`. -/
structure SafePrimeRSAWitness (parties threshold : ℕ) (desc : RSADesc) where
  /-- Half-totient Sophie Germain prime for `desc.p`. -/
  p' : ℕ
  /-- Half-totient Sophie Germain prime for `desc.q`. -/
  q' : ℕ
  /-- Primality of `p'`. -/
  hp' : Nat.Prime p'
  /-- Primality of `q'`. -/
  hq' : Nat.Prime q'
  /-- Safe-prime equation for `desc.p`. -/
  hp_eq : desc.p = 2 * p' + 1
  /-- Safe-prime equation for `desc.q`. -/
  hq_eq : desc.q = 2 * q' + 1
  /-- Lower bound `parties < p'`. -/
  hparties_lt_p' : parties < p'
  /-- Lower bound `parties < q'`. -/
  hparties_lt_q' : parties < q'
  /-- Positive signing threshold. -/
  hthreshold_pos : 0 < threshold
  /-- Threshold at most party count. -/
  hthreshold_le : threshold ≤ parties
  /-- Public exponent coprime to `4 * (parties!) ^ 2`. -/
  he_coprime : Nat.Coprime desc.e (4 * Nat.factorial parties ^ 2)

namespace SafePrimeRSAWitness

variable {parties threshold : ℕ} {desc : RSADesc}

theorem m_eq (w : SafePrimeRSAWitness parties threshold desc) :
    safePrimeM desc = w.p' * w.q' := by
  rw [safePrimeM, w.hp_eq, w.hq_eq]
  simp

theorem m_pos (w : SafePrimeRSAWitness parties threshold desc) : 0 < w.p' * w.q' :=
  Nat.mul_pos w.hp'.pos w.hq'.pos

theorem totient_eq (w : SafePrimeRSAWitness parties threshold desc) :
    desc.totient = 4 * (w.p' * w.q') := by
  simp only [RSADesc.totient, w.hp_eq, w.hq_eq, Nat.add_sub_cancel]
  ring

theorem ed_modEq_m (w : SafePrimeRSAWitness parties threshold desc) :
    desc.e * desc.d ≡ 1 [MOD w.p' * w.q'] := by
  have hed : desc.e * desc.d ≡ 1 [MOD desc.totient] := desc.hed
  rw [w.totient_eq] at hed
  exact hed.of_dvd (dvd_mul_left _ 4)

theorem coprime_p'_q' (w : SafePrimeRSAWitness parties threshold desc) :
    Nat.Coprime w.p' w.q' :=
  (Nat.coprime_primes w.hp' w.hq').mpr fun h =>
    desc.hpq (by rw [w.hp_eq, w.hq_eq, h])

theorem coprime_factorial_m (w : SafePrimeRSAWitness parties threshold desc) :
    Nat.Coprime (Nat.factorial parties) (w.p' * w.q') := by
  have hdvd_le : ∀ {P k : ℕ}, P.Prime → P ∣ k.factorial → P ≤ k := by
    intro P k hP hd
    induction k with
    | zero =>
      rw [Nat.factorial_zero] at hd
      have := Nat.le_of_dvd Nat.one_pos hd
      have := hP.two_le; omega
    | succ k ih =>
      rw [Nat.factorial_succ, hP.dvd_mul] at hd
      rcases hd with h | h
      · exact Nat.le_of_dvd (Nat.succ_pos k) h
      · exact (ih h).trans (Nat.le_succ k)
  have hp' : Nat.Coprime (Nat.factorial parties) w.p' := by
    rw [Nat.coprime_comm, w.hp'.coprime_iff_not_dvd]
    exact fun hd => absurd (hdvd_le w.hp' hd) (not_le_of_gt w.hparties_lt_p')
  have hq' : Nat.Coprime (Nat.factorial parties) w.q' := by
    rw [Nat.coprime_comm, w.hq'.coprime_iff_not_dvd]
    exact fun hd => absurd (hdvd_le w.hq' hd) (not_le_of_gt w.hparties_lt_q')
  exact hp'.mul_right hq'

private theorem zmod_pow_eq_one_mod_prime {N p r E : ℕ} [NeZero N] (hp : Nat.Prime p)
    (hpN : p ∣ N) (hp_eq : p = 2 * r + 1) (hE : 2 * r ∣ E) (x : (ZMod N)ˣ) :
    ((x ^ E : (ZMod N)ˣ) : ZMod N).val ≡ 1 [MOD p] := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have hcop : Nat.Coprime (x : ZMod N).val p :=
    (ZMod.val_coe_unit_coprime x).coprime_dvd_right hpN
  have hxne : ((x : ZMod N).val : ZMod p) ≠ 0 := fun h0 =>
    (Nat.not_coprime_of_dvd_of_dvd hp.one_lt dvd_rfl
      ((ZMod.natCast_eq_zero_iff _ _).mp h0)) hcop.symm
  have hflt : ((x : ZMod N).val : ZMod p) ^ (2 * r) = 1 := by
    have h := ZMod.pow_card_sub_one_eq_one hxne
    rwa [show p - 1 = 2 * r by omega] at h
  rcases hE with ⟨k, rfl⟩
  have hpow : ((x : ZMod N).val : ZMod p) ^ (2 * r * k) = 1 := by
    rw [pow_mul, hflt, one_pow]
  have hv : (((x ^ (2 * r * k) : (ZMod N)ˣ) : ZMod N).val : ZMod N) =
      (x : ZMod N) ^ (2 * r * k) := by
    rw [ZMod.natCast_zmod_val, Units.val_pow_eq_pow_val]
  have hcast : (((((x ^ (2 * r * k) : (ZMod N)ˣ) : ZMod N).val : ℕ) : ZMod p)) = (1 : ZMod p) := by
    have hmap := congrArg (ZMod.castHom hpN (ZMod p)) hv
    have hxmap : ZMod.castHom hpN (ZMod p) (x : ZMod N) = ((x : ZMod N).val : ZMod p) := by
      calc ZMod.castHom hpN (ZMod p) (x : ZMod N)
          = ZMod.castHom hpN (ZMod p) (((x : ZMod N).val : ℕ) : ZMod N) := by
              rw [ZMod.natCast_zmod_val]
        _ = ((x : ZMod N).val : ZMod p) := map_natCast _ _
    rw [map_natCast, map_pow, hxmap] at hmap
    exact hmap.trans hpow
  rw [← Nat.cast_one (R := ZMod p)] at hcast
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast

theorem units_pow_two_mul_eq_one (w : SafePrimeRSAWitness parties threshold desc)
    (x : (ZMod desc.modulus)ˣ) : x ^ (2 * (w.p' * w.q')) = 1 := by
  have hp : ((x ^ (2 * (w.p' * w.q')) : (ZMod desc.modulus)ˣ) : ZMod desc.modulus).val ≡ 1
      [MOD desc.p] :=
    zmod_pow_eq_one_mod_prime desc.hp (dvd_mul_right _ _) w.hp_eq ⟨w.q', by ring⟩ x
  have hq : ((x ^ (2 * (w.p' * w.q')) : (ZMod desc.modulus)ˣ) : ZMod desc.modulus).val ≡ 1
      [MOD desc.q] :=
    zmod_pow_eq_one_mod_prime desc.hq (dvd_mul_left _ _) w.hq_eq ⟨w.p', by ring⟩ x
  have hpq : Nat.Coprime desc.p desc.q := (Nat.coprime_primes desc.hp desc.hq).mpr desc.hpq
  have hmod : ((x ^ (2 * (w.p' * w.q')) : (ZMod desc.modulus)ˣ) : ZMod desc.modulus).val ≡ 1
      [MOD desc.modulus] :=
    (Nat.modEq_and_modEq_iff_modEq_mul hpq).mp ⟨hp, hq⟩
  apply Units.ext
  rw [Units.val_one, ← ZMod.natCast_zmod_val ((x ^ (2 * (w.p' * w.q')) : (ZMod desc.modulus)ˣ) :
      ZMod desc.modulus), ← Nat.cast_one (R := ZMod desc.modulus)]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod

end SafePrimeRSAWitness

/-! ### 2. Deterministic coalition padding and Shoup Lagrange simulator -/

/-- Pad a coalition list `indices` deterministically up to length `target` using unused indices
from `0 ..< parties`. -/
@[expose] def padCoalition (parties target : ℕ) (indices : List ℕ) : List ℕ :=
  indices ++ ((List.range parties).filter fun j => !indices.contains j).take
    (target - indices.length)

theorem padCoalition_nodup {parties target : ℕ} {indices : List ℕ}
    (hnodup : indices.Nodup) : (padCoalition parties target indices).Nodup := by
  unfold padCoalition
  have htake : (((List.range parties).filter fun j => !indices.contains j).take
      (target - indices.length)).Nodup :=
    ((List.nodup_range).filter _).take
  refine List.nodup_append.mpr ⟨hnodup, htake, fun x hx1 y hy hxy => ?_⟩
  subst hxy
  have hmem := (List.mem_filter.mp (List.mem_of_mem_take hy)).2
  simp [hx1] at hmem

theorem padCoalition_lt {parties target : ℕ} {indices : List ℕ}
    (hbound : ∀ j ∈ indices, j < parties) :
    ∀ j ∈ padCoalition parties target indices, j < parties := by
  intro j hj
  unfold padCoalition at hj
  rcases List.mem_append.mp hj with h1 | h2
  · exact hbound j h1
  · exact List.mem_range.mp (List.mem_filter.mp (List.mem_of_mem_take h2)).1

theorem padCoalition_length {parties target : ℕ} {indices : List ℕ}
    (hlen : indices.length ≤ target) (htp : target ≤ parties) :
    (padCoalition parties target indices).length = target := by
  unfold padCoalition
  set avail := (List.range parties).filter fun j => !indices.contains j
  have hsub : List.range parties ⊆ avail ++ indices := by
    intro x hx
    by_cases hxm : x ∈ indices
    · exact List.mem_append_right _ hxm
    · exact List.mem_append_left _ (List.mem_filter.mpr ⟨hx, by simpa⟩)
  have hc : (List.range parties).toFinset.card ≤ (avail ++ indices).toFinset.card :=
    Finset.card_le_card fun x hx => List.mem_toFinset.mpr (hsub (List.mem_toFinset.mp hx))
  rw [List.toFinset_card_of_nodup List.nodup_range, List.length_range] at hc
  have hcard : parties ≤ avail.length + indices.length :=
    hc.trans ((List.toFinset_card_le _).trans (by rw [List.length_append]))
  rw [List.length_append, List.length_take_of_le (by omega)]
  omega

theorem subset_padCoalition {parties target : ℕ} {indices : List ℕ} {j : ℕ}
    (hj : j ∈ indices) : j ∈ padCoalition parties target indices :=
  List.mem_append_left _ hj

/-- `padCoalition` is computable in polynomial time for fixed `parties` and `target`. -/
@[fun_prop] theorem computableInPolyTime_padCoalition (parties target : ℕ) :
    ComputableInPolyTime (fun indices => padCoalition parties target indices)
      (encList encUnary) (encList encUnary) := by
  have heq : (fun indices : List ℕ =>
      (List.range parties).filter fun j => !indices.contains j) =
      (fun indices : List ℕ =>
        (List.range parties).filter fun j => !(indices.any fun a => a == j)) := by
    funext indices
    congr 1; funext j; congr 1
    exact Bool.eq_iff_iff.mpr (by simp)
  have hrange : ComputableInPolyTime (fun _ : List ℕ => List.range parties)
      (encList encUnary) (encList encUnary) := ComputableInPolyTime.const _
  have hany : ComputableInPolyTime (fun p : List ℕ × ℕ => p.1.any fun a => a == p.2)
      (encProd (encList encUnary) encUnary) encBool := by
    apply ComputableInPolyTime.anyWithInput (ComputableInPolyTime.fst _ _)
    fun_prop
  have hfilt : ComputableInPolyTime
      (fun indices => (List.range parties).filter fun j => !indices.contains j)
      (encList encUnary) (encList encUnary) := by
    rw [heq]
    apply ComputableInPolyTime.filterWithInput hrange
    exact ComputableInPolyTime.bool_not.comp hany
  have hcnt : ComputableInPolyTime (fun indices : List ℕ => target - indices.length)
      (encList encUnary) encUnary :=
    ComputableInPolyTime.unary_sub' (ComputableInPolyTime.const target)
      ((ComputableInPolyTime.length encUnary).comp ComputableInPolyTime.id')
  exact (ComputableInPolyTime.listAppend encUnary).comp
    (ComputableInPolyTime.id'.prod (ComputableInPolyTime.listTakeWithInput hfilt hcnt))

/-- Denominator at `0` for `S₀ = {0} ∪ {c + 1 | c ∈ C}`. -/
@[expose] def simLagrangeDenom0 (C : List ℕ) : ℤ :=
  (C.map fun c : ℕ => (c : ℤ) + 1).prod

/-- Numerator at `0` evaluated at `i + 1` for `S₀ = {0} ∪ {c + 1 | c ∈ C}`. -/
@[expose] def simLagrangeNum0 (C : List ℕ) (i : ℕ) : ℤ :=
  (C.map fun c : ℕ => ((c : ℤ) + 1) - ((i : ℤ) + 1)).prod

/-- Denominator at `c + 1` for `S₀ = {0} ∪ {c' + 1 | c' ∈ C}`. -/
@[expose] def simLagrangeDenomAt (C : List ℕ) (c : ℕ) : ℤ :=
  -((c : ℤ) + 1) *
    ((C.filter fun c' => c' != c).map fun c' : ℕ => (c' : ℤ) - (c : ℤ)).prod

/-- Numerator at `c + 1` evaluated at `i + 1` for `S₀ = {0} ∪ {c' + 1 | c' ∈ C}`. -/
@[expose] def simLagrangeNumAt (C : List ℕ) (i c : ℕ) : ℤ :=
  -(((i : ℤ) + 1)) *
    ((C.filter fun c' => c' != c).map fun c' : ℕ => (c' : ℤ) - (i : ℤ)).prod

/-- Scaled Lagrange integer weight at `0` (`Δ = parties!`). -/
@[expose] def simLagrangeInt0 (parties : ℕ) (C : List ℕ) (i : ℕ) : ℤ :=
  intDivExact (Nat.factorial parties : ℤ) (simLagrangeDenom0 C) * simLagrangeNum0 C i

/-- Scaled Lagrange integer weight at `c + 1` (`Δ = parties!`). -/
@[expose] def simLagrangeIntAt (parties : ℕ) (C : List ℕ) (i c : ℕ) : ℤ :=
  intDivExact (Nat.factorial parties : ℤ) (simLagrangeDenomAt C c) * simLagrangeNumAt C i c

private theorem prod_Icc_one_eq_factorial (m : ℕ) :
    (∏ y ∈ Finset.Icc 1 m, y) = Nat.factorial m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hset : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext y; simp; omega
    rw [hset, Finset.prod_insert (by simp), ih, Nat.factorial_succ]

private theorem prod_image_subset_Icc_dvd_factorial {S : Finset ℕ} {m : ℕ}
    (g : ℕ → ℕ) (hg_inj : ∀ a ∈ S, ∀ b ∈ S, g a = g b → a = b)
    (hg_rng : ∀ a ∈ S, 1 ≤ g a ∧ g a ≤ m) :
    (∏ a ∈ S, g a) ∣ Nat.factorial m := by
  have himg : (S.image g) ⊆ Finset.Icc 1 m := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨a, ha, rfl⟩
    exact Finset.mem_Icc.mpr (hg_rng a ha)
  have hdvd : (∏ y ∈ S.image g, y) ∣ ∏ y ∈ Finset.Icc 1 m, y :=
    Finset.prod_dvd_prod_of_subset _ _ id himg
  rw [Finset.prod_image fun a ha b hb h => hg_inj a ha b hb h,
    prod_Icc_one_eq_factorial] at hdvd
  exact hdvd

theorem simLagrangeDenom0_ne_zero (C : List ℕ) : simLagrangeDenom0 C ≠ 0 := by
  unfold simLagrangeDenom0
  apply List.prod_ne_zero
  intro hx
  rcases List.mem_map.mp hx with ⟨c, _, hc⟩
  omega

theorem simLagrangeDenom0_dvd_factorial {parties : ℕ} {C : List ℕ} (hnodup : C.Nodup)
    (hbound : ∀ c ∈ C, c < parties) :
    simLagrangeDenom0 C ∣ (Nat.factorial parties : ℤ) := by
  unfold simLagrangeDenom0
  have hnat : (∏ c ∈ C.toFinset, (c + 1)) ∣ Nat.factorial parties :=
    prod_image_subset_Icc_dvd_factorial (· + 1) (fun a _ b _ h => by omega)
      fun a ha => ⟨by omega, hbound a (List.mem_toFinset.mp ha)⟩
  have heq : (C.map fun c : ℕ => (c : ℤ) + 1).prod =
      ((∏ c ∈ C.toFinset, (c + 1) : ℕ) : ℤ) := by
    rw [← List.prod_toFinset (fun c : ℕ => (c : ℤ) + 1) hnodup, Nat.cast_prod]
    rfl
  rw [heq]
  exact Int.natCast_dvd_natCast.mpr hnat

theorem simLagrangeDenomAt_ne_zero {C : List ℕ} {c : ℕ} :
    simLagrangeDenomAt C c ≠ 0 := by
  unfold simLagrangeDenomAt
  refine mul_ne_zero (by omega) (List.prod_ne_zero fun hx => ?_)
  rcases List.mem_map.mp hx with ⟨c', hc', h0⟩
  have hne := (List.mem_filter.mp hc').2
  simp only [bne_iff_ne, ne_eq] at hne
  omega

private theorem filter_ne_toFinset_eq_erase (C : List ℕ) (c : ℕ) :
    (C.filter fun c' => c' != c).toFinset = C.toFinset.erase c := by
  ext x; simp only [List.mem_toFinset, List.mem_filter, bne_iff_ne, ne_eq, Finset.mem_erase]; tauto

theorem simLagrangeDenomAt_dvd_factorial {parties : ℕ} {C : List ℕ} (hnodup : C.Nodup)
    (hbound : ∀ x ∈ C, x < parties) {c : ℕ} (hc : c ∈ C) :
    simLagrangeDenomAt C c ∣ (Nat.factorial parties : ℤ) := by
  set S := C.toFinset.erase c
  have hsplit : S.filter (· < c) ∪ S.filter (c < ·) = S := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter, S, Finset.mem_erase]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hx; rcases lt_trichotomy x c with hlt | rfl | hgt
      · exact Or.inl ⟨hx, hlt⟩
      · exact absurd rfl hx.1
      · exact Or.inr ⟨hx, hgt⟩
  have hdisj : Disjoint (S.filter (· < c)) (S.filter (c < ·)) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
  have hdvd1 : (∏ x ∈ S.filter (· < c), (c - x)) ∣ Nat.factorial c :=
    prod_image_subset_Icc_dvd_factorial (fun x => c - x)
      (fun a ha b hb h => by simp only [Finset.mem_filter] at ha hb; omega)
      fun a ha => by
        simp only [Finset.mem_filter] at ha; exact ⟨Nat.sub_pos_of_lt ha.2, Nat.sub_le c a⟩
  have hc_lt : c < parties := hbound c hc
  have hdvd2 : (∏ x ∈ S.filter (c < ·), (x - c)) ∣ Nat.factorial (parties - (c + 1)) :=
    prod_image_subset_Icc_dvd_factorial (fun x => x - c)
      (fun a ha b hb h => by simp only [Finset.mem_filter] at ha hb; omega)
      fun a ha => by
        rcases Finset.mem_filter.mp ha with ⟨haS, ha'⟩
        have ham : a < parties := hbound a (List.mem_toFinset.mp (Finset.erase_subset _ _ haS))
        exact ⟨Nat.sub_pos_of_lt ha', by omega⟩
  have hprod : ((C.filter fun c' => c' != c).map fun c' : ℕ => (c' : ℤ) - (c : ℤ)).prod =
      ∏ x ∈ S, ((x : ℤ) - (c : ℤ)) := by
    rw [show S = (C.filter fun c' => c' != c).toFinset from
      (filter_ne_toFinset_eq_erase C c).symm, List.prod_toFinset _ (hnodup.filter _)]
  have hnat : (∏ x ∈ S, ((x : ℤ) - (c : ℤ))).natAbs =
      (∏ x ∈ S.filter (· < c), (c - x)) * (∏ x ∈ S.filter (c < ·), (x - c)) := by
    conv_lhs => rw [← hsplit, Finset.prod_union hdisj, Int.natAbs_mul]
    congr 1 <;> rw [Int.natAbs_prod] <;> refine Finset.prod_congr rfl fun x hx => ?_
    · rcases Finset.mem_filter.mp hx with ⟨_, hx'⟩; omega
    · rcases Finset.mem_filter.mp hx with ⟨_, hx'⟩; omega
  have hnatAbs : (simLagrangeDenomAt C c).natAbs =
      (c + 1) * (∏ x ∈ S.filter (· < c), (c - x)) * (∏ x ∈ S.filter (c < ·), (x - c)) := by
    rw [simLagrangeDenomAt, Int.natAbs_mul, show (-((c : ℤ) + 1)).natAbs = c + 1 by omega,
      hprod, hnat, mul_assoc]
  have hfac : (c + 1) * Nat.factorial c * Nat.factorial (parties - (c + 1)) ∣
      Nat.factorial parties := by
    rw [← Nat.factorial_succ c]
    exact ⟨Nat.choose parties (c + 1), by
      have h := Nat.choose_mul_factorial_mul_factorial (by omega : c + 1 ≤ parties)
      linarith⟩
  rw [← Int.natAbs_dvd]
  exact Int.natCast_dvd_natCast.mpr
    (hnatAbs ▸ (mul_dvd_mul (mul_dvd_mul_left (c + 1) hdvd1) hdvd2).trans hfac)

private noncomputable def simLagP0 (C : List ℕ) (P : ℕ) [Fact (Nat.Prime P)] (val0 : ℤ) :
    Polynomial (ZMod P) :=
  Polynomial.C ((val0 : ZMod P) / ((simLagrangeDenom0 C : ℤ) : ZMod P)) *
    ∏ c ∈ C.toFinset, (Polynomial.C ((c + 1 : ℕ) : ZMod P) - Polynomial.X)

private noncomputable def simLagPc (C : List ℕ) (P : ℕ) [Fact (Nat.Prime P)] (valc : ℕ → ℤ)
    (c : ℕ) : Polynomial (ZMod P) :=
  Polynomial.C (((valc c : ℤ) : ZMod P) / ((simLagrangeDenomAt C c : ℤ) : ZMod P)) *
    ((0 - Polynomial.X) *
      ∏ c' ∈ C.toFinset.erase c, (Polynomial.C ((c' + 1 : ℕ) : ZMod P) - Polynomial.X))

private theorem simLag_pts_nz {parties P : ℕ} (hnP : parties < P) :
    (∀ a : ℕ, a < parties → ((a + 1 : ℕ) : ZMod P) ≠ 0) ∧
    (∀ a b : ℕ, a < parties → b < parties → a ≠ b →
      ((a + 1 : ℕ) : ZMod P) ≠ ((b + 1 : ℕ) : ZMod P)) := by
  refine ⟨fun a ha h0 => ?_, fun a b ha hb hab h => ?_⟩
  · have hd : P ∣ a + 1 := (ZMod.natCast_eq_zero_iff (a + 1) P).mp h0
    exact absurd (Nat.le_of_dvd (by omega) hd) (by omega)
  · have hd : P ∣ Int.natAbs ((a : ℤ) - b) := by
      have hsub : ((a + 1 : ℕ) : ℤ) - ((b + 1 : ℕ) : ℤ) = (a : ℤ) - b := by push_cast; ring
      rw [← hsub]
      rcases (ZMod.intCast_eq_intCast_iff_dvd_sub (a + 1) (b + 1) P).mp (by exact_mod_cast h)
        with ⟨k, hk⟩
      exact Int.natCast_dvd.mp ⟨-k, by push_cast at hk ⊢; linarith⟩
    exact absurd (Nat.le_of_dvd (by omega) hd) (by omega)

private theorem simLag_denom0_nz {parties P : ℕ} (hP : Nat.Prime P) (hnP : parties < P)
    {C : List ℕ} (hnodup : C.Nodup) (hbound : ∀ c ∈ C, c < parties) :
    ((simLagrangeDenom0 C : ℤ) : ZMod P) ≠ 0 := by
  have : Fact (Nat.Prime P) := ⟨hP⟩
  have hnz0 := (simLag_pts_nz hnP).1
  unfold simLagrangeDenom0
  rw [← List.prod_toFinset _ hnodup]
  push_cast
  exact Finset.prod_ne_zero_iff.mpr fun c hc => by
    simpa [Nat.cast_add] using hnz0 c (hbound c (List.mem_toFinset.mp hc))

private theorem simLag_denomAt_nz {parties P : ℕ} (hP : Nat.Prime P) (hnP : parties < P)
    {C : List ℕ} (hnodup : C.Nodup) (hbound : ∀ c ∈ C, c < parties)
    (c : ℕ) (hc : c ∈ C.toFinset) :
    ((simLagrangeDenomAt C c : ℤ) : ZMod P) ≠ 0 := by
  have : Fact (Nat.Prime P) := ⟨hP⟩
  obtain ⟨hnz0, hnz⟩ := simLag_pts_nz hnP
  have hfilt : (C.filter fun c' => c' != c).toFinset = C.toFinset.erase c := by
    ext x; simp only [List.mem_toFinset, List.mem_filter, bne_iff_ne, ne_eq, Finset.mem_erase]
    tauto
  have hprod : ((C.filter fun c' => c' != c).map fun c' : ℕ => (c' : ℤ) - (c : ℤ)).prod =
      ∏ x ∈ C.toFinset.erase c, ((x : ℤ) - (c : ℤ)) := by
    rw [← hfilt, List.prod_toFinset _ (hnodup.filter _)]
  unfold simLagrangeDenomAt
  rw [hprod, Int.cast_mul, Int.cast_neg]
  have hcz : (((c : ℤ) + 1 : ℤ) : ZMod P) ≠ 0 := by
    simpa [Nat.cast_add] using hnz0 c (hbound c (List.mem_toFinset.mp hc))
  refine mul_ne_zero (neg_ne_zero.mpr hcz) ?_
  push_cast
  refine Finset.prod_ne_zero_iff.mpr fun c' hc' => ?_
  have hm := Finset.mem_erase.mp hc'
  have hneq := hnz c' c (hbound c' (List.mem_toFinset.mp hm.2))
    (hbound c (List.mem_toFinset.mp hc)) hm.1
  intro h0
  apply hneq
  push_cast
  have h0' : ((c' : ℕ) : ZMod P) = ((c : ℕ) : ZMod P) := sub_eq_zero.mp h0
  rw [h0']

private theorem simLag_pts_card {parties P : ℕ} (hP : Nat.Prime P) (hnP : parties < P)
    {C : List ℕ} (hnodup : C.Nodup) (hbound : ∀ c ∈ C, c < parties) :
    letI : Fact (Nat.Prime P) := ⟨hP⟩
    (insert (0 : ZMod P) (C.toFinset.image fun c : ℕ => ((c + 1 : ℕ) : ZMod P))).card =
      C.length + 1 := by
  have : Fact (Nat.Prime P) := ⟨hP⟩
  obtain ⟨hnz0, hnz⟩ := simLag_pts_nz hnP
  have hnot : (0 : ZMod P) ∉ C.toFinset.image fun c : ℕ => ((c + 1 : ℕ) : ZMod P) := by
    simp only [Finset.mem_image, not_exists, not_and]
    intro c hc h0; exact hnz0 c (hbound c (List.mem_toFinset.mp hc)) h0
  rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injOn (fun a ha b hb h =>
      by_contra fun hne => hnz a b (hbound a (List.mem_toFinset.mp ha))
        (hbound b (List.mem_toFinset.mp hb)) hne h),
    List.toFinset_card_of_nodup hnodup]

private theorem simLag_eval_at_c {parties P : ℕ} (hP : Nat.Prime P) (hnP : parties < P)
    {C : List ℕ} (hnodup : C.Nodup) (hbound : ∀ c ∈ C, c < parties) (f : Polynomial ℤ)
    {c : ℕ} (hc : c ∈ C.toFinset) :
    letI : Fact (Nat.Prime P) := ⟨hP⟩
    (simLagP0 C P (f.eval 0) +
        ∑ b ∈ C.toFinset, simLagPc C P (fun x => f.eval ((x : ℤ) + 1)) b).eval
        ((c + 1 : ℕ) : ZMod P) = ((f.eval ((c : ℤ) + 1) : ℤ) : ZMod P) := by
  have : Fact (Nat.Prime P) := ⟨hP⟩
  set x : ZMod P := ((c + 1 : ℕ) : ZMod P)
  have hDc := simLag_denomAt_nz hP hnP hnodup hbound c hc
  have hL0 : (simLagP0 C P (f.eval 0)).eval x = 0 := by
    simp only [simLagP0, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
      Polynomial.eval_sub, Polynomial.eval_X]
    rw [Finset.prod_eq_zero hc (sub_self x), mul_zero]
  have hLc_o : ∀ b ∈ C.toFinset, b ≠ c →
      (simLagPc C P (fun y => f.eval ((y : ℤ) + 1)) b).eval x = 0 := fun b _ hbc => by
    simp only [simLagPc, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_zero, Polynomial.eval_X, Polynomial.eval_prod]
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hbc.symm, hc⟩) (sub_self x), mul_zero, mul_zero]
  have hnum : (-x) * ∏ c' ∈ C.toFinset.erase c, (((c' + 1 : ℕ) : ZMod P) - x) =
      ((simLagrangeDenomAt C c : ℤ) : ZMod P) := by
    have hprod : ((C.filter fun c' => c' != c).map fun c' : ℕ => (c' : ℤ) - (c : ℤ)).prod =
        ∏ y ∈ C.toFinset.erase c, ((y : ℤ) - (c : ℤ)) := by
      rw [← filter_ne_toFinset_eq_erase, List.prod_toFinset _ (hnodup.filter _)]
    unfold simLagrangeDenomAt; rw [hprod, Int.cast_mul, Int.cast_neg]; push_cast
    congr 1
    · dsimp only [x]; simp [Nat.cast_add]
    · exact Finset.prod_congr rfl fun c' _ => by
        dsimp only [x]; simp only [Nat.cast_add, Nat.cast_one]; ring
  have hLc_s : (simLagPc C P (fun y => f.eval ((y : ℤ) + 1)) c).eval x =
      ((f.eval ((c : ℤ) + 1) : ℤ) : ZMod P) := by
    simp only [simLagPc, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_X, zero_sub, Polynomial.eval_neg, Polynomial.eval_prod]
    rw [hnum, div_mul_cancel₀ _ hDc]
  simp only [Polynomial.eval_add, hL0, zero_add, Polynomial.eval_finsetSum]
  rw [Finset.sum_eq_single c hLc_o (fun hc' => absurd hc hc'), hLc_s]

private theorem simLag_natDegree_lt {C : List ℕ} (hnodup : C.Nodup) (P : ℕ) [Fact (Nat.Prime P)]
    (f : Polynomial ℤ) :
    (simLagP0 C P (f.eval 0) +
      ∑ c ∈ C.toFinset, simLagPc C P (fun x => f.eval ((x : ℤ) + 1)) c).natDegree <
      C.length + 1 := by
  have hdeg_L0 : (simLagP0 C P (f.eval 0)).natDegree ≤ C.length := by
    refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
    simpa [List.toFinset_card_of_nodup hnodup] using Finset.sum_le_card_nsmul C.toFinset _ 1
      fun c _ => (Polynomial.natDegree_sub_le _ _).trans (by simp)
  have hdeg_Lc : ∀ c ∈ C.toFinset,
      (simLagPc C P (fun x => f.eval ((x : ℤ) + 1)) c).natDegree ≤ C.length := by
    intro c hc
    have h1 := Polynomial.natDegree_C_mul_le
      (((f.eval ((c : ℤ) + 1) : ℤ) : ZMod P) / ((simLagrangeDenomAt C c : ℤ) : ZMod P))
      ((0 - Polynomial.X : Polynomial (ZMod P)) *
        ∏ c' ∈ C.toFinset.erase c, (Polynomial.C ((c' + 1 : ℕ) : ZMod P) - Polynomial.X))
    have h2 := Polynomial.natDegree_mul_le (p := (0 - Polynomial.X : Polynomial (ZMod P)))
      (q := ∏ c' ∈ C.toFinset.erase c, (Polynomial.C ((c' + 1 : ℕ) : ZMod P) - Polynomial.X))
    have hprod_deg : (∏ c' ∈ C.toFinset.erase c,
        (Polynomial.C ((c' + 1 : ℕ) : ZMod P) - Polynomial.X)).natDegree ≤
        (C.toFinset.erase c).card :=
      (Polynomial.natDegree_prod_le _ _).trans (by
        simpa using Finset.sum_le_card_nsmul (C.toFinset.erase c) _ 1 fun c' _ =>
          (Polynomial.natDegree_sub_le _ _).trans (by simp))
    have hcard_erase : (C.toFinset.erase c).card + 1 = C.length := by
      rw [Finset.card_erase_of_mem hc, List.toFinset_card_of_nodup hnodup]
      have hpos : 0 < C.length := List.length_pos_of_mem (List.mem_toFinset.mp hc)
      omega
    have hx_deg : (0 - Polynomial.X : Polynomial (ZMod P)).natDegree ≤ 1 := by simp
    exact h1.trans (h2.trans (by omega))
  have hsum : (∑ c ∈ C.toFinset,
      simLagPc C P (fun x => f.eval ((x : ℤ) + 1)) c).natDegree ≤ C.length :=
    (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le hdeg_Lc)
  exact (Polynomial.natDegree_add_le _ _).trans_lt (by omega)

private theorem simLagrange_poly_eq {parties P : ℕ} (hP : Nat.Prime P) (hnP : parties < P)
    {C : List ℕ} (hnodup : C.Nodup) (hbound : ∀ c ∈ C, c < parties) (f : Polynomial ℤ)
    (hf : f.degree < (C.length + 1 : ℕ)) :
    letI : Fact (Nat.Prime P) := ⟨hP⟩
    f.map (Int.castRingHom (ZMod P)) =
      simLagP0 C P (f.eval 0) +
        ∑ c ∈ C.toFinset, simLagPc C P (fun x => f.eval ((x : ℤ) + 1)) c := by
  have : Fact (Nat.Prime P) := ⟨hP⟩
  let fp := f.map (Int.castRingHom (ZMod P))
  let L := simLagP0 C P (f.eval 0) +
    ∑ c ∈ C.toFinset, simLagPc C P (fun x => f.eval ((x : ℤ) + 1)) c
  have hD0 := simLag_denom0_nz hP hnP hnodup hbound
  have heval0 : L.eval 0 = ((f.eval 0 : ℤ) : ZMod P) := by
    have hL0 : (simLagP0 C P (f.eval 0)).eval 0 = ((f.eval 0 : ℤ) : ZMod P) := by
      have hnum : (∏ c ∈ C.toFinset, ((c + 1 : ℕ) : ZMod P)) =
          ((simLagrangeDenom0 C : ℤ) : ZMod P) := by
        unfold simLagrangeDenom0; rw [← List.prod_toFinset _ hnodup]; push_cast; rfl
      simp only [simLagP0, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
        Polynomial.eval_sub, Polynomial.eval_X, sub_zero, hnum]
      exact div_mul_cancel₀ _ hD0
    have hLc : ∀ c ∈ C.toFinset,
        (simLagPc C P (fun x => f.eval ((x : ℤ) + 1)) c).eval 0 = 0 := fun c _ => by
      simp [simLagPc]
    simp only [L, Polynomial.eval_add, hL0, Polynomial.eval_finsetSum,
      Finset.sum_eq_zero hLc, add_zero]
  let pts : Finset (ZMod P) := insert 0 (C.toFinset.image fun c : ℕ => ((c + 1 : ℕ) : ZMod P))
  have hpts_card : pts.card = C.length + 1 := simLag_pts_card hP hnP hnodup hbound
  have hdeg_fp : fp.natDegree < C.length + 1 := by
    have hm := Polynomial.natDegree_map_le (f := Int.castRingHom (ZMod P)) (p := f)
    rcases eq_or_ne f 0 with rfl | hf0
    · simp [fp]
    · exact hm.trans_lt ((Polynomial.natDegree_lt_iff_degree_lt hf0).mpr hf)
  have hdiff_zero : fp - L = 0 := by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (fp - L)
      (@Subtype.val_injective (ZMod P) (· ∈ pts)) (fun z => ?_) ?_
    · have hz := z.property; simp only [pts, Finset.mem_insert, Finset.mem_image] at hz
      rcases hz with h0 | ⟨c, hc, hcz⟩
      · simp [fp, Polynomial.eval_sub, h0, heval0]
      · have hcast : ∀ a : ℤ, Int.castRingHom (ZMod P) a = (a : ZMod P) := fun _ => rfl
        have hpt : ((c + 1 : ℕ) : ZMod P) = Int.castRingHom (ZMod P) ((c : ℤ) + 1) := by
          rw [hcast]; push_cast; rfl
        rw [Polynomial.eval_sub, ← hcz, simLag_eval_at_c hP hnP hnodup hbound f hc,
          sub_eq_zero, hpt]
        dsimp only [fp]; rw [Polynomial.eval_map_apply]; simp [hcast]
    · rw [Fintype.card_coe, hpts_card]
      exact (Polynomial.natDegree_sub_le _ _).trans_lt
        (max_lt hdeg_fp (simLag_natDegree_lt hnodup P f))
  exact sub_eq_zero.mp hdiff_zero

private theorem simLagP0_mul_factorial {parties P : ℕ} (hP : Nat.Prime P) (hnP : parties < P)
    {C : List ℕ} (hnodup : C.Nodup) (hbound : ∀ c ∈ C, c < parties) (val0 : ℤ) (i : ℕ) :
    letI : Fact (Nat.Prime P) := ⟨hP⟩
    ((Nat.factorial parties : ℤ) : ZMod P) * (simLagP0 C P val0).eval ((i + 1 : ℕ) : ZMod P) =
      ((simLagrangeInt0 parties C i * val0 : ℤ) : ZMod P) := by
  have : Fact (Nat.Prime P) := ⟨hP⟩
  have hD0 := simLag_denom0_nz hP hnP hnodup hbound
  have hint0 : ((intDivExact (Nat.factorial parties : ℤ) (simLagrangeDenom0 C) : ℤ) : ZMod P) *
      ((simLagrangeDenom0 C : ℤ) : ZMod P) = ((Nat.factorial parties : ℤ) : ZMod P) := by
    have hd := simLagrangeDenom0_dvd_factorial hnodup hbound
    have heq : intDivExact (Nat.factorial parties : ℤ) (simLagrangeDenom0 C) *
        simLagrangeDenom0 C = (Nat.factorial parties : ℤ) := by
      rw [intDivExact_eq_ediv (simLagrangeDenom0_ne_zero C) hd, Int.ediv_mul_cancel hd]
    simpa only [Int.cast_mul] using congrArg (Int.cast (R := ZMod P)) heq
  have hnum0 : ((simLagrangeNum0 C i : ℤ) : ZMod P) =
      ∏ c ∈ C.toFinset, (((c + 1 : ℕ) : ZMod P) - ((i + 1 : ℕ) : ZMod P)) := by
    unfold simLagrangeNum0; rw [← List.prod_toFinset _ hnodup]; push_cast; rfl
  simp only [simLagP0, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
    Polynomial.eval_sub, Polynomial.eval_X, simLagrangeInt0, Int.cast_mul]
  rw [hnum0, ← hint0]; field_simp [hD0]

private theorem simLagPc_mul_factorial {parties P : ℕ} (hP : Nat.Prime P) (hnP : parties < P)
    {C : List ℕ} (hnodup : C.Nodup) (hbound : ∀ c ∈ C, c < parties) (valAt : ℕ → ℤ) (i c : ℕ)
    (hc : c ∈ C.toFinset) :
    letI : Fact (Nat.Prime P) := ⟨hP⟩
    ((Nat.factorial parties : ℤ) : ZMod P) *
        (simLagPc C P valAt c).eval ((i + 1 : ℕ) : ZMod P) =
      ((simLagrangeIntAt parties C i c * valAt c : ℤ) : ZMod P) := by
  have : Fact (Nat.Prime P) := ⟨hP⟩
  have hDc := simLag_denomAt_nz hP hnP hnodup hbound c hc
  have hintc : ((intDivExact (Nat.factorial parties : ℤ) (simLagrangeDenomAt C c) : ℤ) : ZMod P) *
      ((simLagrangeDenomAt C c : ℤ) : ZMod P) = ((Nat.factorial parties : ℤ) : ZMod P) := by
    have hd := simLagrangeDenomAt_dvd_factorial hnodup hbound (List.mem_toFinset.mp hc)
    have heq : intDivExact (Nat.factorial parties : ℤ) (simLagrangeDenomAt C c) *
        simLagrangeDenomAt C c = (Nat.factorial parties : ℤ) := by
      rw [intDivExact_eq_ediv simLagrangeDenomAt_ne_zero hd, Int.ediv_mul_cancel hd]
    simpa only [Int.cast_mul] using congrArg (Int.cast (R := ZMod P)) heq
  have hnumc : ((simLagrangeNumAt C i c : ℤ) : ZMod P) =
      (-((i + 1 : ℕ) : ZMod P)) *
        ∏ c' ∈ C.toFinset.erase c, (((c' + 1 : ℕ) : ZMod P) - ((i + 1 : ℕ) : ZMod P)) := by
    have hprod : ((C.filter fun c' => c' != c).map fun c' : ℕ => (c' : ℤ) - (i : ℤ)).prod =
        ∏ c' ∈ C.toFinset.erase c, ((c' : ℤ) - (i : ℤ)) := by
      rw [← filter_ne_toFinset_eq_erase, List.prod_toFinset _ (hnodup.filter _)]
    unfold simLagrangeNumAt; rw [hprod, Int.cast_mul, Int.cast_neg]; push_cast
    congr 1; exact Finset.prod_congr rfl fun c' _ => by ring
  simp only [simLagPc, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_X, zero_sub, Polynomial.eval_neg, Polynomial.eval_prod, simLagrangeIntAt,
    Int.cast_mul]
  rw [hnumc, ← hintc]; field_simp [hDc]

private theorem simLagrange_eval_zmod_prime {parties P : ℕ} (hP : Nat.Prime P)
    (hnP : parties < P) {C : List ℕ} (hnodup : C.Nodup) (hbound : ∀ c ∈ C, c < parties)
    (f : Polynomial ℤ) (hf : f.degree < (C.length + 1 : ℕ)) (i : ℕ) :
    (((Nat.factorial parties : ℤ) * f.eval ((i : ℤ) + 1) : ℤ) : ZMod P) =
      ((simLagrangeInt0 parties C i * f.eval 0 +
        (C.map fun c => simLagrangeIntAt parties C i c * f.eval ((c : ℤ) + 1)).sum : ℤ) :
        ZMod P) := by
  have : Fact (Nat.Prime P) := ⟨hP⟩
  have hpoly := simLagrange_poly_eq hP hnP hnodup hbound f hf
  have heval_i := congrArg (fun p : Polynomial (ZMod P) => p.eval ((i + 1 : ℕ) : ZMod P)) hpoly
  have hlhs : (f.map (Int.castRingHom (ZMod P))).eval ((i + 1 : ℕ) : ZMod P) =
      ((f.eval ((i : ℤ) + 1) : ℤ) : ZMod P) := by
    rw [Polynomial.eval_map, show ((i + 1 : ℕ) : ZMod P) = Int.castRingHom (ZMod P) ((i : ℤ) + 1)
      from by simp]
    simpa using (Polynomial.hom_eval₂ f (RingHom.id ℤ) (Int.castRingHom (ZMod P))
      ((i : ℤ) + 1)).symm
  rw [hlhs] at heval_i
  have hmul := congrArg (fun z : ZMod P => ((Nat.factorial parties : ℤ) : ZMod P) * z) heval_i
  have hsumc : (∑ c ∈ C.toFinset, ((Nat.factorial parties : ℤ) : ZMod P) *
        (simLagPc C P (fun x => f.eval ((x : ℤ) + 1)) c).eval ((i + 1 : ℕ) : ZMod P)) =
      ((C.map fun c => simLagrangeIntAt parties C i c * f.eval ((c : ℤ) + 1)).sum : ZMod P) := by
    rw [← List.sum_toFinset _ hnodup]
    simpa only [Int.cast_sum, Int.cast_mul] using Finset.sum_congr rfl fun c hc => by
      simpa [Int.cast_mul] using
        simLagPc_mul_factorial hP hnP hnodup hbound (fun x => f.eval ((x : ℤ) + 1)) i c hc
  simpa only [Polynomial.eval_add, Polynomial.eval_finsetSum, mul_add, Finset.mul_sum,
    simLagP0_mul_factorial hP hnP hnodup hbound (f.eval 0) i, hsumc, Int.cast_mul,
    Int.cast_add] using hmul

theorem simLagrange_eval_modEq {parties threshold : ℕ} {desc : RSADesc}
    (w : SafePrimeRSAWitness parties threshold desc) {C : List ℕ} (hnodup : C.Nodup)
    (hbound : ∀ c ∈ C, c < parties) (f : Polynomial ℤ) (hf : f.degree < (C.length + 1 : ℕ))
    (i : ℕ) :
    (Nat.factorial parties : ℤ) * f.eval ((i : ℤ) + 1) ≡
      simLagrangeInt0 parties C i * f.eval 0 +
        (C.map fun c => simLagrangeIntAt parties C i c * f.eval ((c : ℤ) + 1)).sum
      [ZMOD (w.p' * w.q' : ℤ)] := by
  have hp' := simLagrange_eval_zmod_prime w.hp' w.hparties_lt_p' hnodup hbound f hf i
  have hq' := simLagrange_eval_zmod_prime w.hq' w.hparties_lt_q' hnodup hbound f hf i
  rw [ZMod.intCast_eq_intCast_iff] at hp' hq'
  rw [Int.modEq_iff_dvd] at hp' hq' ⊢
  have hnat : w.p' * w.q' ∣ Int.natAbs _ :=
    w.coprime_p'_q'.mul_dvd_of_dvd_of_dvd (Int.natCast_dvd.mp hp') (Int.natCast_dvd.mp hq')
  exact Int.natCast_dvd.mpr (by simpa only [Nat.cast_mul] using hnat)

/-- One accumulation step of `thresholdSimPartialWord`. -/
@[expose] def thresholdSimPartialStep (pk : ThresholdRSAPublicKey) (C : List ℕ)
    (digest i acc : ℕ) (share : ThresholdKeyShare) : ℕ :=
  if pk.rsa.N = 0 then 0
  else acc * zpowMod pk.rsa.N digest
    (2 * share.share * simLagrangeIntAt pk.parties C i share.index) % pk.rsa.N

/-- Shoup's partial-signature simulator: computes party `i`'s simulated partial signature on
`digest` from `shares` (a `t - 1`-element list of corrupted key shares) and an `e`-th root `u` of
`digest` (`u ^ e ≡ digest [MOD N]`). -/
@[expose] def thresholdSimPartialWord (pk : ThresholdRSAPublicKey) (shares : List ThresholdKeyShare)
    (digest u i : ℕ) : ThresholdPartialSig :=
  let C := shares.map ThresholdKeyShare.index
  let base := zpowMod pk.rsa.N u (2 * simLagrangeInt0 pk.parties C i)
  ⟨i, shares.foldl (thresholdSimPartialStep pk C digest i)
    (if pk.rsa.N = 0 then 0 else base % pk.rsa.N)⟩

private theorem foldl_thresholdSimPartialStep_eq {pk : ThresholdRSAPublicKey} [NeZero pk.rsa.N]
    (C : List ℕ) (x : (ZMod pk.rsa.N)ˣ) (i : ℕ) (shares : List ThresholdKeyShare)
    (acc : (ZMod pk.rsa.N)ˣ) :
    shares.foldl (thresholdSimPartialStep pk C (x : ZMod pk.rsa.N).val i)
        (acc : ZMod pk.rsa.N).val =
      ((acc * (shares.map fun s =>
        x ^ (2 * s.share * simLagrangeIntAt pk.parties C i s.index)).prod :
          (ZMod pk.rsa.N)ˣ) : ZMod pk.rsa.N).val := by
  have hN0 : pk.rsa.N ≠ 0 := NeZero.ne pk.rsa.N
  induction shares generalizing acc with
  | nil => simp
  | cons s tl ih =>
    have hstep : thresholdSimPartialStep pk C (x : ZMod pk.rsa.N).val i
          (acc : ZMod pk.rsa.N).val s =
        ((acc * x ^ (2 * s.share * simLagrangeIntAt pk.parties C i s.index) :
          (ZMod pk.rsa.N)ˣ) : ZMod pk.rsa.N).val := by
      unfold thresholdSimPartialStep
      rw [ite_eq_right hN0, zpowMod_unit, Units.val_mul, ← ZMod.val_natCast, Nat.cast_mul,
        ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    simp only [List.foldl_cons, List.map_cons, List.prod_cons, hstep, ih, mul_assoc]

/-- On safe-prime RSA keys, `thresholdSimPartialWord` agrees word-for-word with `partialSigShoup`
whenever `u ^ e = x` in `(ZMod N)ˣ` and `shares` match `f(c + 1) mod m`. -/
private theorem unit_zpow_two_eq_mul_secret {parties threshold : ℕ} {desc : RSADesc}
    (w : SafePrimeRSAWitness parties threshold desc) (u x : (ZMod desc.modulus)ˣ)
    (hu : u ^ desc.e = x) {s : ℤ} (hsec : s ≡ (desc.d : ℤ) [ZMOD (w.p' * w.q')]) :
    u ^ (2 : ℤ) = x ^ (2 * s) := by
  have hu2m : u ^ (2 * (w.p' * w.q')) = 1 := w.units_pow_two_mul_eq_one u
  have hed2 : (2 : ℤ) * (desc.e : ℤ) * s ≡ 2 [ZMOD ((2 * (w.p' * w.q') : ℕ) : ℤ)] := by
    have h1 : (desc.e : ℤ) * (desc.d : ℤ) ≡ 1 [ZMOD (w.p' * w.q' : ℤ)] :=
      Int.natCast_modEq_iff.mpr w.ed_modEq_m
    have h2 : (desc.e : ℤ) * s ≡ 1 [ZMOD (w.p' * w.q' : ℤ)] :=
      (hsec.mul_left (desc.e : ℤ)).trans h1
    rw [Int.modEq_iff_dvd] at h2 ⊢
    rcases h2 with ⟨k, hk⟩
    exact ⟨k, by push_cast; linarith⟩
  have hu_eq : u ^ (2 * (desc.e : ℤ) * s) = x ^ (2 * s) := by
    rw [mul_comm (2 : ℤ) (desc.e : ℤ), mul_assoc, zpow_mul,
      show u ^ (desc.e : ℤ) = x by exact_mod_cast hu]
  rw [← hu_eq]
  exact (zpow_eq_zpow_iff_modEq.mpr
    (hed2.of_dvd (Int.natCast_dvd_natCast.mpr (orderOf_dvd_of_pow_eq_one hu2m)))).symm

private theorem shares_zpow_prod_eq {parties threshold : ℕ} {desc : RSADesc}
    (w : SafePrimeRSAWitness parties threshold desc) (x : (ZMod desc.modulus)ˣ)
    {f : Polynomial ℤ} (shares : List ThresholdKeyShare)
    (hshares : ∀ s ∈ shares, s.share ≡ f.eval ((s.index : ℤ) + 1) [ZMOD (w.p' * w.q')])
    (i : ℕ) :
    let C := shares.map ThresholdKeyShare.index
    (shares.map fun s => x ^ (2 * s.share * simLagrangeIntAt parties C i s.index)).prod =
      (C.map fun c => x ^ (2 * simLagrangeIntAt parties C i c * f.eval ((c : ℤ) + 1))).prod := by
  intro C
  have hx2m : x ^ (2 * (w.p' * w.q')) = 1 := w.units_pow_two_mul_eq_one x
  dsimp only [C]; rw [List.map_map]
  congr 1
  refine List.map_congr_left fun s hs => ?_
  apply zpow_eq_zpow_iff_modEq.mpr
  apply Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr (orderOf_dvd_of_pow_eq_one hx2m))
  have hsh := hshares s hs
  rw [Int.modEq_iff_dvd] at hsh ⊢
  rcases hsh with ⟨k, hk⟩
  refine ⟨simLagrangeIntAt parties (shares.map ThresholdKeyShare.index) i s.index * k, ?_⟩
  push_cast
  linear_combination
    (2 * simLagrangeIntAt parties (shares.map ThresholdKeyShare.index) i s.index) * hk

theorem thresholdSimPartialWord_eq_partialSigShoup {parties threshold eN thrN : ℕ}
    {desc : RSADesc} (w : SafePrimeRSAWitness parties threshold desc)
    (u x : (ZMod desc.modulus)ˣ) (hu : u ^ desc.e = x) {f : Polynomial ℤ}
    (shares : List ThresholdKeyShare) (hnodup : (shares.map ThresholdKeyShare.index).Nodup)
    (hbound : ∀ c ∈ shares.map ThresholdKeyShare.index, c < parties)
    (hf : f.degree < ((shares.map ThresholdKeyShare.index).length + 1 : ℕ))
    (hsec : f.eval 0 ≡ (desc.d : ℤ) [ZMOD (w.p' * w.q')])
    (hshares : ∀ s ∈ shares, s.share ≡ f.eval ((s.index : ℤ) + 1) [ZMOD (w.p' * w.q')])
    (i : ℕ) :
    let pk : ThresholdRSAPublicKey := ⟨⟨desc.modulus, eN⟩, parties, thrN⟩
    (thresholdSimPartialWord pk shares (x : ZMod desc.modulus).val
        (u : ZMod desc.modulus).val i).value =
      ((partialSigShoup parties x (f.eval ((i : ℤ) + 1)) :
        (ZMod desc.modulus)ˣ) : ZMod desc.modulus).val := by
  dsimp only
  have hN0 : desc.modulus ≠ 0 := NeZero.ne desc.modulus
  let pk : ThresholdRSAPublicKey := ⟨⟨desc.modulus, eN⟩, parties, thrN⟩
  set C := shares.map ThresholdKeyShare.index
  have hbase : (if desc.modulus = 0 then 0 else zpowMod desc.modulus (u : ZMod desc.modulus).val
      (2 * simLagrangeInt0 parties C i) % desc.modulus) =
      ((u ^ (2 * simLagrangeInt0 parties C i) : (ZMod desc.modulus)ˣ) :
        ZMod desc.modulus).val := by
    rw [ite_eq_right hN0, zpowMod_unit, Nat.mod_eq_of_lt (ZMod.val_lt _)]
  have hfold : (thresholdSimPartialWord pk shares (x : ZMod desc.modulus).val
        (u : ZMod desc.modulus).val i).value =
      ((u ^ (2 * simLagrangeInt0 parties C i) *
        (shares.map fun s =>
          x ^ (2 * s.share * simLagrangeIntAt parties C i s.index)).prod :
          (ZMod desc.modulus)ˣ) : ZMod desc.modulus).val := by
    unfold thresholdSimPartialWord; dsimp only; rw [hbase, foldl_thresholdSimPartialStep_eq]
  rw [hfold]; congr 1; congr 1
  have hx2m : x ^ (2 * (w.p' * w.q')) = 1 := w.units_pow_two_mul_eq_one x
  have hexp_sum : ∀ (l : List ℤ), (l.map fun e => x ^ e).prod = x ^ l.sum := fun l => by
    induction l with | nil => simp | cons e tl ih => simp [ih, zpow_add]
  have hu_pow : u ^ (2 * simLagrangeInt0 parties C i) =
      x ^ (2 * simLagrangeInt0 parties C i * f.eval 0) := by
    rw [show (2 * simLagrangeInt0 parties C i : ℤ) = 2 * simLagrangeInt0 parties C i by rfl,
      zpow_mul, unit_zpow_two_eq_mul_secret w u x hu hsec, ← zpow_mul]
    congr 1; ring
  have hcomb_pow : (shares.map fun s =>
        x ^ (2 * s.share * simLagrangeIntAt parties C i s.index)).prod =
      x ^ (C.map fun c =>
        2 * simLagrangeIntAt parties C i c * f.eval ((c : ℤ) + 1)).sum := by
    rw [show (shares.map fun s => x ^ (2 * s.share * simLagrangeIntAt parties C i s.index)).prod =
        (C.map fun c => x ^ (2 * simLagrangeIntAt parties C i c * f.eval ((c : ℤ) + 1))).prod from
      shares_zpow_prod_eq w x shares hshares i]
    simpa [List.map_map, Function.comp_def] using
      hexp_sum (C.map fun c => 2 * simLagrangeIntAt parties C i c * f.eval ((c : ℤ) + 1))
  rw [hu_pow, hcomb_pow, ← zpow_add]
  unfold partialSigShoup
  apply zpow_eq_zpow_iff_modEq.mpr
  apply Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr (orderOf_dvd_of_pow_eq_one hx2m))
  have hlag := simLagrange_eval_modEq w hnodup hbound f hf i
  have hsum_eq : (C.map fun c => 2 * simLagrangeIntAt parties C i c * f.eval ((c : ℤ) + 1)).sum =
      2 * (C.map fun c => simLagrangeIntAt parties C i c * f.eval ((c : ℤ) + 1)).sum := by
    have hmul2 : ∀ (l : List ℕ) (g : ℕ → ℤ), (l.map fun c => 2 * g c).sum = 2 * (l.map g).sum :=
      fun l g => by induction l with | nil => simp | cons a tl ih => simp [ih, mul_add]
    simpa [mul_assoc] using hmul2 C (fun c => simLagrangeIntAt parties C i c * f.eval ((c : ℤ) + 1))
  rw [mul_assoc (2 : ℤ), hsum_eq, ← mul_add]
  rw [Int.modEq_iff_dvd] at hlag ⊢
  rcases hlag with ⟨k, hk⟩
  refine ⟨-k, ?_⟩
  push_cast
  linear_combination -2 * hk

@[fun_prop] theorem computableInPolyTime_simLagrangeInt0 {α : Type} {enc : α ↪ List Bool}
    {parties i : α → ℕ} {C : α → List ℕ}
    (hpar : ComputableInPolyTime parties enc encUnary)
    (hC : ComputableInPolyTime C enc (encList encUnary))
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun a => simLagrangeInt0 (parties a) (C a) (i a)) enc encIntBin := by
  unfold simLagrangeInt0 simLagrangeDenom0 simLagrangeNum0
  have hfac : ComputableInPolyTime (fun a => (Nat.factorial (parties a) : ℤ)) enc encIntBin :=
    ComputableInPolyTime.intBin_natCast.comp (ComputableInPolyTime.binary_factorial.comp hpar)
  have hden : ComputableInPolyTime (fun a => ((C a).map fun c : ℕ => (c : ℤ) + 1).prod)
      enc encIntBin := by
    apply ComputableInPolyTime.intBin_prod.comp
    apply ComputableInPolyTime.mapWithInput hC
    exact ComputableInPolyTime.intBin_add'
      (ComputableInPolyTime.intBin_natCast.comp
        (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _)))
      (ComputableInPolyTime.const 1)
  have hnum : ComputableInPolyTime
      (fun a => ((C a).map fun c : ℕ => ((c : ℤ) + 1) - ((i a : ℤ) + 1)).prod)
      enc encIntBin := by
    apply ComputableInPolyTime.intBin_prod.comp
    apply ComputableInPolyTime.mapWithInput hC
    exact ComputableInPolyTime.intBin_sub'
      (ComputableInPolyTime.intBin_add'
        (ComputableInPolyTime.intBin_natCast.comp
          (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _)))
        (ComputableInPolyTime.const 1))
      (ComputableInPolyTime.intBin_add'
        (ComputableInPolyTime.intBin_natCast.comp
          (ComputableInPolyTime.unary_to_binary.comp (hi.comp (ComputableInPolyTime.fst _ _))))
        (ComputableInPolyTime.const 1))
  exact ComputableInPolyTime.intBin_mul' (computableInPolyTime_intDivExact hfac hden) hnum

@[fun_prop] theorem computableInPolyTime_simLagrangeIntAt {α : Type} {enc : α ↪ List Bool}
    {parties i c : α → ℕ} {C : α → List ℕ}
    (hpar : ComputableInPolyTime parties enc encUnary)
    (hC : ComputableInPolyTime C enc (encList encUnary))
    (hi : ComputableInPolyTime i enc encUnary)
    (hc : ComputableInPolyTime c enc encUnary) :
    ComputableInPolyTime (fun a => simLagrangeIntAt (parties a) (C a) (i a) (c a))
      enc encIntBin := by
  have hfac : ComputableInPolyTime (fun a => (Nat.factorial (parties a) : ℤ)) enc encIntBin :=
    ComputableInPolyTime.intBin_natCast.comp (ComputableInPolyTime.binary_factorial.comp hpar)
  have hfilt : ComputableInPolyTime (fun a => (C a).filter fun c' => c' != c a)
      enc (encList encUnary) := by
    apply ComputableInPolyTime.filterWithInput hC
    fun_prop
  have hcZ : ComputableInPolyTime (fun a => (c a : ℤ)) enc encIntBin :=
    ComputableInPolyTime.intBin_natCast.comp (ComputableInPolyTime.unary_to_binary.comp hc)
  have hiZ : ComputableInPolyTime (fun a => (i a : ℤ)) enc encIntBin :=
    ComputableInPolyTime.intBin_natCast.comp (ComputableInPolyTime.unary_to_binary.comp hi)
  have hden_prod : ComputableInPolyTime
      (fun a => (((C a).filter fun c' => c' != c a).map fun c' : ℕ => (c' : ℤ) - (c a : ℤ)).prod)
      enc encIntBin := by
    apply ComputableInPolyTime.intBin_prod.comp
    apply ComputableInPolyTime.mapWithInput hfilt
    exact ComputableInPolyTime.intBin_sub'
      (ComputableInPolyTime.intBin_natCast.comp
        (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _)))
      (hcZ.comp (ComputableInPolyTime.fst _ _))
  have hden := ComputableInPolyTime.intBin_mul'
    (ComputableInPolyTime.intBin_sub' (ComputableInPolyTime.const 0)
      (ComputableInPolyTime.intBin_add' hcZ (ComputableInPolyTime.const 1)))
    hden_prod
  have hnum_prod : ComputableInPolyTime
      (fun a => (((C a).filter fun c' => c' != c a).map fun c' : ℕ => (c' : ℤ) - (i a : ℤ)).prod)
      enc encIntBin := by
    apply ComputableInPolyTime.intBin_prod.comp
    apply ComputableInPolyTime.mapWithInput hfilt
    exact ComputableInPolyTime.intBin_sub'
      (ComputableInPolyTime.intBin_natCast.comp
        (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _)))
      (hiZ.comp (ComputableInPolyTime.fst _ _))
  have hnum := ComputableInPolyTime.intBin_mul'
    (ComputableInPolyTime.intBin_sub' (ComputableInPolyTime.const 0)
      (ComputableInPolyTime.intBin_add' hiZ (ComputableInPolyTime.const 1)))
    hnum_prod
  exact (ComputableInPolyTime.intBin_mul' (computableInPolyTime_intDivExact hfac hden)
    hnum).of_enc_eq fun a => by
    unfold simLagrangeIntAt simLagrangeDenomAt simLagrangeNumAt
    simp only [zero_sub]

/-- `thresholdSimPartialWord` is computable in polynomial time. -/
private theorem computableInPolyTime_thresholdSimPartialStep :
    ComputableInPolyTime
      (fun q : ((ThresholdRSAPublicKey × List ThresholdKeyShare × ℕ × ℕ × ℕ) × ℕ) ×
        ThresholdKeyShare =>
        thresholdSimPartialStep q.1.1.1 (q.1.1.2.1.map ThresholdKeyShare.index)
          q.1.1.2.2.1 q.1.1.2.2.2.2 q.1.2 q.2)
      (encProd (encProd (encProd encThresholdRSAPublicKey
        (encProd (encList encThresholdKeyShare) (encProd encNat (encProd encNat encUnary))))
        encNat) encThresholdKeyShare) encNat := by
  unfold thresholdSimPartialStep
  let E := encProd encThresholdRSAPublicKey
    (encProd (encList encThresholdKeyShare) (encProd encNat (encProd encNat encUnary)))
  let E' := encProd (encProd E encNat) encThresholdKeyShare
  have hqN : ComputableInPolyTime (fun q => q.1.1.1.rsa.N) E' encNat := by fun_prop
  have hqpar : ComputableInPolyTime (fun q => q.1.1.1.parties) E' encUnary := by fun_prop
  have hqsh : ComputableInPolyTime (fun q => q.1.1.2.1) E' (encList encThresholdKeyShare) := by
    fun_prop
  have hqC : ComputableInPolyTime (fun q => q.1.1.2.1.map ThresholdKeyShare.index) E'
      (encList encUnary) := by
    apply ComputableInPolyTime.mapWithInput hqsh
    exact encThresholdKeyShare_index_polyTime (ComputableInPolyTime.snd _ _)
  have hqdig : ComputableInPolyTime (fun q => q.1.1.2.2.1) E' encNat := by fun_prop
  have hqi : ComputableInPolyTime (fun q => q.1.1.2.2.2.2) E' encUnary := by fun_prop
  have hqacc : ComputableInPolyTime (fun q => q.1.2) E' encNat := by fun_prop
  have hqsidx : ComputableInPolyTime (fun q => q.2.index) E' encUnary := by fun_prop
  have hqssh : ComputableInPolyTime (fun q => q.2.share) E' encIntBin := by fun_prop
  have hlag := computableInPolyTime_simLagrangeIntAt hqpar hqC hqi hqsidx
  have hexp := ComputableInPolyTime.intBin_mul'
    (ComputableInPolyTime.intBin_mul' (ComputableInPolyTime.const 2) hqssh) hlag
  have hmod := ComputableInPolyTime.binary_mod'
    (ComputableInPolyTime.binary_mul' hqacc (computableInPolyTime_zpowMod hqN hqdig hexp)) hqN
  exact ComputableInPolyTime.ite_decide (ComputableInPolyTime.decide_eq' hqN (.const 0))
    (.const 0) hmod

@[fun_prop, program_certificate] theorem computableInPolyTime_thresholdSimPartialWord :
    ComputableInPolyTime
      (fun p : ThresholdRSAPublicKey × List ThresholdKeyShare × ℕ × ℕ × ℕ =>
        thresholdSimPartialWord p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (encProd encThresholdRSAPublicKey
        (encProd (encList encThresholdKeyShare) (encProd encNat (encProd encNat encUnary))))
      encThresholdPartialSig := by
  let E := encProd encThresholdRSAPublicKey
    (encProd (encList encThresholdKeyShare) (encProd encNat (encProd encNat encUnary)))
  have hpk : ComputableInPolyTime (fun p => p.1) E encThresholdRSAPublicKey := by fun_prop
  have hsh : ComputableInPolyTime (fun p => p.2.1) E (encList encThresholdKeyShare) := by fun_prop
  have hu : ComputableInPolyTime (fun p => p.2.2.2.1) E encNat := by fun_prop
  have hi : ComputableInPolyTime (fun p => p.2.2.2.2) E encUnary := by fun_prop
  have hN : ComputableInPolyTime (fun p => p.1.rsa.N) E encNat :=
    encRSAPublicKey_N_polyTime (encThresholdRSAPublicKey_rsa_polyTime hpk)
  have hC : ComputableInPolyTime (fun p => p.2.1.map ThresholdKeyShare.index) E
      (encList encUnary) := by
    apply ComputableInPolyTime.mapWithInput hsh
    exact encThresholdKeyShare_index_polyTime (ComputableInPolyTime.snd _ _)
  have hbase_exp : ComputableInPolyTime
      (fun p => 2 * simLagrangeInt0 p.1.parties (p.2.1.map ThresholdKeyShare.index) p.2.2.2.2)
      E encIntBin :=
    ComputableInPolyTime.intBin_mul' (ComputableInPolyTime.const 2)
      (computableInPolyTime_simLagrangeInt0 (encThresholdRSAPublicKey_parties_polyTime hpk) hC hi)
  have hinit_raw := ComputableInPolyTime.binary_mod'
    (computableInPolyTime_zpowMod hN hu hbase_exp) hN
  have hinit : ComputableInPolyTime
      (fun p => if p.1.rsa.N = 0 then 0
        else zpowMod p.1.rsa.N p.2.2.2.1
          (2 * simLagrangeInt0 p.1.parties (p.2.1.map ThresholdKeyShare.index) p.2.2.2.2) %
          p.1.rsa.N) E encNat :=
    ComputableInPolyTime.ite_decide (ComputableInPolyTime.decide_eq' hN (.const 0))
      (.const 0) hinit_raw
  have hfold := ComputableInPolyTime.foldlWith_nat_le (par := id)
    (step := fun p acc s => thresholdSimPartialStep p.1 (p.2.1.map ThresholdKeyShare.index)
      p.2.2.1 p.2.2.2.2 acc s)
    (list := fun p => p.2.1) (bound := fun p => p.1.rsa.N)
    ComputableInPolyTime.id' hsh hinit hN computableInPolyTime_thresholdSimPartialStep
    (fun p => by
      split_ifs with h0
      · exact Nat.zero_le _
      · exact (Nat.mod_lt _ (Nat.pos_of_ne_zero h0)).le)
    (fun p acc s _ _ => by
      unfold thresholdSimPartialStep
      split_ifs with h0
      · exact Nat.zero_le _
      · exact (Nat.mod_lt _ (Nat.pos_of_ne_zero h0)).le)
  exact (encThresholdPartialSig_mk_polyTime hi hfold).of_enc_eq fun _ => rfl

/-! ### 3. Shamir bijection and statistical share/unit sampling bounds -/

/-- Integer Shamir polynomial `d + ∑ j, coeffs_j * X^(j + 1)` over `ZMod m`. -/
@[expose] noncomputable def shamirPoly {k : ℕ} (d : ℕ) {m : ℕ}
    (coeffs : Fin k → ZMod m) : Polynomial ℤ :=
  Polynomial.C (d : ℤ) +
    ∑ j : Fin k, Polynomial.C ((coeffs j).val : ℤ) * Polynomial.X ^ (j.val + 1)

private theorem shamirPoly_degree_lt {k m : ℕ} (d : ℕ) (coeffs : Fin k → ZMod m) :
    (shamirPoly d coeffs).degree < (k + 1 : ℕ) := by
  unfold shamirPoly
  have hsum : (∑ j : Fin k, Polynomial.C ((coeffs j).val : ℤ) *
        Polynomial.X ^ (j.val + 1)).degree ≤ (k : WithBot ℕ) := by
    refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun j _ => ?_)
    exact (Polynomial.degree_C_mul_X_pow_le _ _).trans (by exact_mod_cast Nat.succ_le_of_lt j.isLt)
  have hC : (Polynomial.C (d : ℤ)).degree ≤ 0 := Polynomial.degree_C_le
  exact (Polynomial.degree_add_le _ _).trans_lt
    (max_lt (hC.trans_lt (by norm_cast; omega))
      (lt_of_le_of_lt hsum (by exact_mod_cast Nat.lt_succ_self k)))

private theorem shamirPoly_eval_zero {k m : ℕ} (d : ℕ) (coeffs : Fin k → ZMod m) :
    (shamirPoly d coeffs).eval 0 ≡ (d : ℤ) [ZMOD m] := by
  have hev : (shamirPoly d coeffs).eval 0 = (d : ℤ) := by
    simp [shamirPoly, Polynomial.eval_finsetSum]
  rw [hev]

private noncomputable def shamirEvalMap {parties threshold : ℕ} {desc : RSADesc}
    (w : SafePrimeRSAWitness parties threshold desc) (C : List ℕ)
    (hlen : C.length = threshold - 1)
    (coeffs : Fin (threshold - 1) → ZMod (w.p' * w.q')) :
    Fin (threshold - 1) → ZMod (w.p' * w.q') :=
  fun idx => (((shamirPoly desc.d coeffs).eval ((C[idx.val]'(by omega) : ℤ) + 1) : ℤ) :
    ZMod (w.p' * w.q'))

private theorem shamirEvalMap_vanish_prime {parties threshold P : ℕ} {desc : RSADesc}
    (w : SafePrimeRSAWitness parties threshold desc) {C : List ℕ} (hnodup : C.Nodup)
    (hbound : ∀ c ∈ C, c < parties) (hlen : C.length = threshold - 1)
    {c₁ c₂ : Fin (threshold - 1) → ZMod (w.p' * w.q')}
    (heq : shamirEvalMap w C hlen c₁ = shamirEvalMap w C hlen c₂)
    (hP : Nat.Prime P) (hnP : parties < P) (hPm : P ∣ w.p' * w.q') :
    ∀ j : Fin (threshold - 1), ((c₁ j).val : ZMod P) = ((c₂ j).val : ZMod P) := by
  have : Fact (Nat.Prime P) := ⟨hP⟩
  have : NeZero (w.p' * w.q') := ⟨w.m_pos.ne'⟩
  set g : Polynomial (ZMod P) :=
    (shamirPoly desc.d c₁ - shamirPoly desc.d c₂).map (Int.castRingHom (ZMod P))
  let pts : Finset (ZMod P) := insert 0 (C.toFinset.image fun c : ℕ => ((c + 1 : ℕ) : ZMod P))
  have hpts_card : pts.card = threshold := by
    rw [simLag_pts_card hP hnP hnodup hbound, hlen]; have := w.hthreshold_pos; omega
  have hg0 : g = 0 := by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero g
      (@Subtype.val_injective (ZMod P) (· ∈ pts)) (fun z => ?_) ?_
    · have hz := z.property; simp only [pts, Finset.mem_insert, Finset.mem_image] at hz
      rcases hz with h0 | ⟨c, hc, hcz⟩
      · simp [g, h0, shamirPoly, Polynomial.eval_finsetSum]
      · obtain ⟨idx, hidx, hci⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hc)
        have hcong := congrArg (fun f => f ⟨idx, by omega⟩) heq
        simp only [shamirEvalMap, hci] at hcong
        have hdvd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hcong
        have hmodP := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ P).mpr
          ((Int.natCast_dvd_natCast.mpr hPm).trans hdvd)
        have hcast : ∀ a : ℤ, Int.castRingHom (ZMod P) a = (a : ZMod P) := fun _ => rfl
        have hpt : ((c + 1 : ℕ) : ZMod P) = Int.castRingHom (ZMod P) ((c : ℤ) + 1) := by
          rw [hcast]; push_cast; rfl
        dsimp only [g]; rw [← hcz, hpt, Polynomial.eval_map_apply]
        simpa [hcast, Polynomial.eval_sub, Int.cast_sub, sub_eq_zero] using hmodP
    · rw [Fintype.card_coe, hpts_card]
      have hd1 := shamirPoly_degree_lt desc.d c₁; have hd2 := shamirPoly_degree_lt desc.d c₂
      have hsub : (shamirPoly desc.d c₁ - shamirPoly desc.d c₂).natDegree < threshold := by
        rcases eq_or_ne (shamirPoly desc.d c₁ - shamirPoly desc.d c₂) 0 with h0 | hp
        · simp [h0, w.hthreshold_pos]
        · exact (Polynomial.natDegree_lt_iff_degree_lt hp).mpr
            ((Polynomial.degree_sub_le _ _).trans_lt (max_lt
              (by simpa [Nat.sub_add_cancel w.hthreshold_pos] using hd1)
              (by simpa [Nat.sub_add_cancel w.hthreshold_pos] using hd2)))
      exact (Polynomial.natDegree_map_le).trans_lt hsub
  intro j
  have hcoeff := congrArg (fun p : Polynomial (ZMod P) => p.coeff (j.val + 1)) hg0
  simp only [g, Polynomial.coeff_map, Polynomial.coeff_sub, Polynomial.coeff_zero, shamirPoly,
    add_sub_add_left_eq_sub, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow] at hcoeff
  have heval_sum : ∀ c : Fin (threshold - 1) → ZMod (w.p' * w.q'),
      (∑ x : Fin (threshold - 1), if j.val + 1 = x.val + 1 then ((c x).val : ℤ) else 0) =
        ((c j).val : ℤ) := fun c => by
    rw [Finset.sum_eq_single j (fun x _ hxj => ite_eq_right fun h => hxj (Fin.ext (by omega)))
      (fun hj' => absurd (Finset.mem_univ j) hj')]; simp
  have hcast_apply : ∀ n : ℤ, Int.castRingHom (ZMod P) n = (n : ZMod P) := fun _ => rfl
  simp only [hcast_apply] at hcoeff
  rw [heval_sum c₁, heval_sum c₂, Int.cast_sub, sub_eq_zero] at hcoeff
  exact_mod_cast hcoeff

private theorem shamirEvalMap_bijective {parties threshold : ℕ} {desc : RSADesc}
    (w : SafePrimeRSAWitness parties threshold desc) {C : List ℕ} (hnodup : C.Nodup)
    (hbound : ∀ c ∈ C, c < parties) (hlen : C.length = threshold - 1) :
    Function.Bijective (shamirEvalMap w C hlen) := by
  have : NeZero (w.p' * w.q') := ⟨w.m_pos.ne'⟩
  refine Finite.injective_iff_bijective.mp fun c₁ c₂ heq => ?_
  have hp' := shamirEvalMap_vanish_prime w hnodup hbound hlen heq w.hp' w.hparties_lt_p'
    (dvd_mul_right _ _)
  have hq' := shamirEvalMap_vanish_prime w hnodup hbound hlen heq w.hq' w.hparties_lt_q'
    (dvd_mul_left _ _)
  funext j
  have hpmod : (c₁ j).val ≡ (c₂ j).val [MOD w.p'] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (hp' j)
  have hqmod : (c₁ j).val ≡ (c₂ j).val [MOD w.q'] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (hq' j)
  have hmmod : (c₁ j).val ≡ (c₂ j).val [MOD w.p' * w.q'] :=
    (Nat.modEq_and_modEq_iff_modEq_mul w.coprime_p'_q').mp ⟨hpmod, hqmod⟩
  rw [Nat.ModEq, Nat.mod_eq_of_lt (ZMod.val_lt _), Nat.mod_eq_of_lt (ZMod.val_lt _)] at hmmod
  simpa only [ZMod.natCast_zmod_val] using congrArg (Nat.cast (R := ZMod (w.p' * w.q'))) hmmod

private theorem lt_two_pow_length_encNat (k : ℕ) : k < 2 ^ (encNat k).length := by
  rw [Turing.MultiTapeTM.encNat_apply, Nat.size_eq_bits_len]
  exact Nat.lt_size_self k

private noncomputable def unifFinPos (M : ℕ) (hM : 0 < M) : PMF (Fin M) :=
  @PMF.uniformOfFintype (Fin M) _ ⟨⟨0, hM⟩⟩

private theorem unifFinPos_apply {M : ℕ} (hM : 0 < M) (j : Fin M) :
    unifFinPos M hM j = (M : ℝ≥0∞)⁻¹ := by
  simp [unifFinPos, PMF.uniformOfFintype_apply]

private theorem sampleModNat_fiber_ge_div {W M : ℕ} [NeZero W] (hM : 0 < M) (j : Fin M) :
    ((W / M : ℕ) : ℝ≥0∞) / (W : ℝ≥0∞) ≤
      ((PMF.uniformOfFintype (Fin W)).map fun x : Fin W => x.val % M) j.val := by
  let f : Fin (W / M) → Fin W := fun k => ⟨k.val * M + j.val, by
    have hk1 : k.val + 1 ≤ W / M := k.isLt; have hj := j.isLt
    have h1 : k.val * M + j.val < (k.val + 1) * M := by nlinarith
    exact lt_of_lt_of_le (h1.trans_le (Nat.mul_le_mul_right M hk1)) (Nat.div_mul_le_self W M)⟩
  have hf_inj : Function.Injective f := fun a b h => by
    have hval := congrArg Fin.val h; simp only [f] at hval
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hM (by omega))
  have hcard : W / M ≤ (Finset.univ.filter fun x : Fin W => x.val % M = j.val).card := by
    calc W / M = (Finset.univ : Finset (Fin (W / M))).card := (Finset.card_fin (W / M)).symm
      _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
      _ ≤ (Finset.univ.filter fun x : Fin W => x.val % M = j.val).card := by
        apply Finset.card_le_card; intro x hx
        rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
        rw [mul_comm k.val M, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  rw [PMF.map_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_fin, eq_comm (a := j.val),
    Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  gcongr

private theorem unifFinPos_map_val_apply {M : ℕ} (hM : 0 < M) (a : ℕ) :
    ((unifFinPos M hM).map Fin.val) a = if a < M then (M : ℝ≥0∞)⁻¹ else 0 := by
  rw [PMF.map_apply, tsum_fintype]
  by_cases ha : a < M
  · rw [Finset.sum_eq_single ⟨a, ha⟩ (fun b _ hb => by
      simp [Fin.ext_iff] at hb; simp [show a ≠ b.val by omega])
      (fun hb => absurd (Finset.mem_univ _) hb)]
    simp [unifFinPos_apply, ha]
  · rw [ite_eq_right (fun h => absurd h ha), Finset.sum_eq_zero]
    intro b _; simp [show a ≠ b.val by omega]

private theorem closeTo_sampleModNat_uniformFin (n M : ℕ) (hM : 0 < M) :
    CloseTo (ProbComp.eval (ProbComp.sampleModNat (n + (encNat M).length) M))
      ((unifFinPos M hM).map Fin.val) ((1 : ℝ≥0∞) / 2 ^ n) := by
  set w := n + (encNat M).length; set W := 2 ^ w; set K := W / M
  have hW_pos : 0 < W := pow_pos (by norm_num) w
  have hMW : 2 ^ n * M ≤ W := by
    have hm := lt_two_pow_length_encNat M
    calc 2 ^ n * M ≤ 2 ^ n * 2 ^ (encNat M).length := Nat.mul_le_mul_left _ hm.le
      _ = W := by simp [W, w, pow_add]
  have heval : ProbComp.eval (ProbComp.sampleModNat w M) =
      (PMF.uniformOfFintype (Fin W)).map fun x : Fin W => x.val % M := by
    dsimp only [W]; exact ProbComp.eval_sampleModNat w M
  rw [heval]
  refine CloseTo.symm (closeTo_iff_tsum_tsub_le.mpr ?_)
  let g := fun a : ℕ => ((unifFinPos M hM).map Fin.val) a -
    ((PMF.uniformOfFintype (Fin W)).map fun x : Fin W => x.val % M) a
  change ∑' a : ℕ, g a ≤ _
  have htsum : (∑' a : ℕ, g a) = ∑ j : Fin M, ((M : ℝ≥0∞)⁻¹ -
        ((PMF.uniformOfFintype (Fin W)).map fun x : Fin W => x.val % M) j.val) := by
    rw [tsum_eq_sum (s := Finset.range M) fun a ha => by
      simp only [g, unifFinPos_map_val_apply, show ¬ a < M by simpa using ha, ite_false,
        zero_tsub]]
    exact Finset.sum_bij (fun a ha => ⟨a, Finset.mem_range.mp ha⟩)
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Fin.val h)
      (fun j _ => ⟨j.val, Finset.mem_range.mpr j.isLt, Fin.eta j j.isLt⟩)
      fun a ha => by simp only [g, unifFinPos_map_val_apply, Finset.mem_range.mp ha, ↓reduceIte]
  rw [htsum]
  have hterm : ∀ j : Fin M,
      (M : ℝ≥0∞)⁻¹ - ((PMF.uniformOfFintype (Fin W)).map fun x : Fin W => x.val % M) j.val ≤
        (W : ℝ≥0∞)⁻¹ := by
    intro j
    have : NeZero W := ⟨hW_pos.ne'⟩
    refine (tsub_le_tsub_left (sampleModNat_fiber_ge_div hM j) _).trans ?_
    rw [tsub_le_iff_left, div_eq_mul_inv]
    have hW_lt : W < (K + 1) * M := by rw [add_mul, one_mul]; exact Nat.lt_div_mul_add hM
    have hWW0 : (W : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hW_pos.ne'
    have hMinv : (M : ℝ≥0∞)⁻¹ ≤ ((K + 1 : ℕ) : ℝ≥0∞) * (W : ℝ≥0∞)⁻¹ := by
      rw [← one_div, ENNReal.div_le_iff (Nat.cast_ne_zero.mpr hM.ne') (ENNReal.natCast_ne_top _)]
      calc (1 : ℝ≥0∞) = (W : ℝ≥0∞) * (W : ℝ≥0∞)⁻¹ :=
            (ENNReal.mul_inv_cancel hWW0 (ENNReal.natCast_ne_top _)).symm
        _ ≤ (((K + 1 : ℕ) * M : ℕ) : ℝ≥0∞) * (W : ℝ≥0∞)⁻¹ := by gcongr
        _ = ((K + 1 : ℕ) : ℝ≥0∞) * (W : ℝ≥0∞)⁻¹ * (M : ℝ≥0∞) := by push_cast; ring
    calc (M : ℝ≥0∞)⁻¹ ≤ ((K + 1 : ℕ) : ℝ≥0∞) * (W : ℝ≥0∞)⁻¹ := hMinv
      _ = (K : ℝ≥0∞) * (W : ℝ≥0∞)⁻¹ + (W : ℝ≥0∞)⁻¹ := by push_cast; ring
  calc ∑ j : Fin M, ((M : ℝ≥0∞)⁻¹ -
          ((PMF.uniformOfFintype (Fin W)).map fun x : Fin W => x.val % M) j.val)
      ≤ ∑ _j : Fin M, (W : ℝ≥0∞)⁻¹ := Finset.sum_le_sum fun j _ => hterm j
    _ = (M : ℝ≥0∞) * (W : ℝ≥0∞)⁻¹ := by simp
    _ ≤ (1 : ℝ≥0∞) / 2 ^ n := by
      rw [← div_eq_mul_inv, ENNReal.div_le_iff (Nat.cast_ne_zero.mpr hW_pos.ne')
        (ENNReal.natCast_ne_top _), one_div, mul_comm, ← div_eq_mul_inv,
        ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by simp))]
      exact_mod_cast (by simpa [mul_comm] using hMW : M * 2 ^ n ≤ W)

private theorem unifFinPos_map_coe_int_apply {K : ℕ} (hK : 0 < K) (z : ℤ) :
    ((unifFinPos K hK).map fun x : Fin K => (x.val : ℤ)) z =
      if 0 ≤ z ∧ z < K then (K : ℝ≥0∞)⁻¹ else 0 := by
  rw [PMF.map_apply, tsum_fintype]
  by_cases hz : 0 ≤ z ∧ z < K
  · rw [Finset.sum_eq_single ⟨z.natAbs, by omega⟩ (fun b _ hb => by
      simp [Fin.ext_iff] at hb; simp [show z ≠ (b.val : ℤ) by omega])
      (fun hb => absurd (Finset.mem_univ _) hb)]
    have hzeq : z = ((⟨z.natAbs, by omega⟩ : Fin K).val : ℤ) := by
      dsimp only; exact (Int.natAbs_of_nonneg hz.1).symm
    split_ifs
    exact unifFinPos_apply hK _
  · rw [ite_eq_right hz, Finset.sum_eq_zero]
    intro b _; have := b.isLt; simp [show z ≠ (b.val : ℤ) by omega]

private theorem closeTo_uniformFin_m_div_four {parties threshold n : ℕ} {desc : RSADesc}
    (w : SafePrimeRSAWitness parties threshold desc) (hp' : 2 ^ n ≤ w.p') (hq' : 2 ^ n ≤ w.q')
    (hm_pos : 0 < w.p' * w.q') (hM_pos : 0 < desc.modulus / 4) :
    CloseTo ((unifFinPos (w.p' * w.q') hm_pos).map fun x => (x.val : ℤ))
      ((unifFinPos (desc.modulus / 4) hM_pos).map fun x => (x.val : ℤ))
      ((2 : ℝ≥0∞) / 2 ^ n) := by
  set m := w.p' * w.q'; set M := desc.modulus / 4
  have hN_eq : desc.modulus = 4 * m + (2 * w.p' + 2 * w.q' + 1) := by
    rw [RSADesc.modulus, w.hp_eq, w.hq_eq]; ring
  have hM_eq : M = m + (2 * w.p' + 2 * w.q' + 1) / 4 := by simp only [M, hN_eq]; omega
  have hm_le_M : m ≤ M := by omega
  rw [closeTo_iff_tsum_tsub_le]
  let g := fun z : ℤ => ((unifFinPos m hm_pos).map fun x : Fin m => (x.val : ℤ)) z -
    ((unifFinPos M hM_pos).map fun x : Fin M => (x.val : ℤ)) z
  change ∑' z : ℤ, g z ≤ _
  let rngZ : Finset ℤ := (Finset.range m).map Nat.castEmbedding
  have htsum : (∑' z : ℤ, g z) = ∑ _j : Fin m, ((m : ℝ≥0∞)⁻¹ - (M : ℝ≥0∞)⁻¹) := by
    rw [tsum_eq_sum (s := rngZ) fun z hz => by
      have hz' : ¬ (0 ≤ z ∧ z < m) := fun ⟨h0, hm⟩ =>
        hz (Finset.mem_map.mpr ⟨z.natAbs, Finset.mem_range.mpr (by omega), by
          simp [Nat.castEmbedding]; omega⟩)
      simp only [g, unifFinPos_map_coe_int_apply hm_pos]; rw [ite_eq_right hz', zero_tsub]]
    refine (Finset.sum_bij (fun (j : Fin m) _ => (j.val : ℤ))
      (fun j _ => Finset.mem_map.mpr ⟨j.val, Finset.mem_range.mpr j.isLt, rfl⟩)
      (fun a _ b _ h => Fin.ext (by exact_mod_cast h))
      (fun z hz => by
        rcases Finset.mem_map.mp hz with ⟨a, ha, rfl⟩
        exact ⟨⟨a, Finset.mem_range.mp ha⟩, Finset.mem_univ _, rfl⟩)
      fun j _ => by
        simp only [g, unifFinPos_map_coe_int_apply hm_pos, unifFinPos_map_coe_int_apply hM_pos]
        have hj1 : 0 ≤ (j.val : ℤ) ∧ (j.val : ℤ) < m := ⟨by omega, by exact_mod_cast j.isLt⟩
        have hj2 : 0 ≤ (j.val : ℤ) ∧ (j.val : ℤ) < M :=
          ⟨by omega, by exact_mod_cast lt_of_lt_of_le j.isLt hm_le_M⟩
        split_ifs; rfl).symm
  rw [htsum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hm0 : (m : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  have hM0 : (M : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
  have hdiff : (m : ℝ≥0∞) * ((m : ℝ≥0∞)⁻¹ - (M : ℝ≥0∞)⁻¹) =
      ((M - m : ℕ) : ℝ≥0∞) * (M : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.mul_sub (fun _ _ => ENNReal.natCast_ne_top _),
      ENNReal.mul_inv_cancel hm0 (ENNReal.natCast_ne_top _)]
    have h1 : ((M - m : ℕ) : ℝ≥0∞) * (M : ℝ≥0∞)⁻¹ + (m : ℝ≥0∞) * (M : ℝ≥0∞)⁻¹ = 1 := by
      rw [← add_mul, ← Nat.cast_add, Nat.sub_add_cancel hm_le_M,
        ENNReal.mul_inv_cancel hM0 (ENNReal.natCast_ne_top _)]
    exact ENNReal.sub_eq_of_eq_add (ENNReal.div_ne_top (ENNReal.natCast_ne_top _) hM0)
      (by simpa [add_comm] using h1.symm)
  rw [hdiff, ← div_eq_mul_inv, ENNReal.div_le_iff hM0 (ENNReal.natCast_ne_top _),
    div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv,
    ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by simp))]
  have hbound_nat : (M - m) * 2 ^ n ≤ 2 * M := by
    have hr : M - m = (2 * w.p' + 2 * w.q' + 1) / 4 := by omega
    have hdiv : (2 * w.p' + 2 * w.q' + 1) / 4 ≤ w.p' + w.q' := by omega
    calc (M - m) * 2 ^ n = 2 ^ n * ((2 * w.p' + 2 * w.q' + 1) / 4) := by rw [hr, mul_comm]
      _ ≤ 2 ^ n * (w.p' + w.q') := Nat.mul_le_mul_left _ hdiv
      _ = 2 ^ n * w.p' + 2 ^ n * w.q' := by ring
      _ ≤ w.q' * w.p' + w.p' * w.q' := by gcongr
      _ = 2 * m := by simp [m]; ring
      _ ≤ 2 * M := by gcongr
  have hbm : (2 : ℝ≥0∞) ^ n * ((M - m : ℕ) : ℝ≥0∞) ≤ 2 * (M : ℝ≥0∞) := by
    exact_mod_cast (by simpa [mul_comm] using hbound_nat : 2 ^ n * (M - m) ≤ 2 * M)
  rw [mul_comm]; exact hbm

private noncomputable def sampleModNatList (width modulus : ℕ) : ℕ → ProbComp (List ℕ)
  | 0 => pure []
  | k + 1 => do
    let r ← ProbComp.sampleModNat width modulus
    let rs ← sampleModNatList width modulus k
    return r :: rs

private theorem isPPTOn_sampleModNatList {α : Type} {enc : α ↪ List Bool}
    {width modulus : α → ℕ}
    (hwidth : ComputableInPolyTime width enc encUnary)
    (hmodulus : ComputableInPolyTime modulus enc encNat) (k : ℕ) :
    IsPPTOn enc (encList encNat) (fun a => sampleModNatList (width a) (modulus a) k) := by
  induction k with
  | zero => exact (ComputableInPolyTime.const ([] : List ℕ)).isPPTOn
  | succ k ih =>
    unfold sampleModNatList
    refine (isPPTOn_sampleModNat hwidth hmodulus).bind_with ?_
    refine (ih.preprocess (ComputableInPolyTime.fst enc encNat)).bind_with ?_
    have hcons : ComputableInPolyTime
        (fun p : (α × ℕ) × List ℕ => p.1.2 :: p.2)
        (encProd (encProd enc encNat) (encList encNat)) (encList encNat) := by fun_prop
    exact hcons.isPPTOn

private noncomputable def uniformListZPMF (m : ℕ) [NeZero m] : ℕ → PMF (List ℤ)
  | 0 => PMF.pure []
  | k + 1 => do
    let x ← (PMF.uniformOfFintype (Fin m)).map fun j : Fin m => (j.val : ℤ)
    let xs ← uniformListZPMF m k
    return x :: xs

private theorem map_uniformOfFintype_fun_eq_uniformListZPMF (m k : ℕ) [NeZero m] :
    (PMF.uniformOfFintype (Fin k → ZMod m)).map (List.ofFn ∘ fun f : Fin k → ZMod m =>
        fun j : Fin k => ((f j).val : ℤ)) =
      uniformListZPMF m k := by
  induction k with
  | zero =>
    ext l
    simp only [uniformListZPMF, PMF.map_apply, PMF.uniformOfFintype_apply]
    cases l <;> simp
  | succ k ih =>
    let e : (Fin k.succ → ZMod m) ≃ Fin m × (Fin k → ZMod m) :=
      { toFun := fun f => (⟨(f 0).val, ZMod.val_lt _⟩, Fin.tail f)
        invFun := fun p => Fin.cons (p.1.val : ZMod m) p.2
        left_inv := fun f => by
          ext j
          refine Fin.cases ?_ (fun i => by simp [Fin.tail]) j
          simp
        right_inv := fun p => by
          ext
          · simp [ZMod.val_natCast, Nat.mod_eq_of_lt p.1.isLt]
          · rfl }
    have he_unif : (PMF.uniformOfFintype (Fin k.succ → ZMod m)).map e =
        PMF.uniformOfFintype (Fin m × (Fin k → ZMod m)) := by
      ext ⟨a, b⟩
      rw [PMF.map_apply, tsum_fintype,
        Finset.sum_eq_single (e.symm (a, b))
          (fun x _ hx => by
            split_ifs with h
            · exact absurd ((e.eq_symm_apply).mpr h.symm) hx
            · rfl)
          (fun h => absurd (Finset.mem_univ _) h)]
      simp [PMF.uniformOfFintype_apply, Fintype.card_congr e]
    have hcons : ∀ f : Fin k.succ → ZMod m,
        (List.ofFn fun j => ((f j).val : ℤ)) =
          ((e f).1.val : ℤ) :: List.ofFn fun j => (((e f).2 j).val : ℤ) := fun f => by
      rw [List.ofFn_succ]; simp [e, Fin.tail]
    have hlhs : (PMF.uniformOfFintype (Fin k.succ → ZMod m)).map
          (List.ofFn ∘ fun f : Fin k.succ → ZMod m => fun j : Fin k.succ => ((f j).val : ℤ)) =
        (PMF.uniformOfFintype (Fin m × (Fin k → ZMod m))).map
          fun p => (p.1.val : ℤ) :: List.ofFn fun j => ((p.2 j).val : ℤ) := by
      rw [← he_unif, PMF.map_comp]
      congr 1; funext f; exact hcons f
    have hprod : PMF.uniformOfFintype (Fin m × (Fin k → ZMod m)) =
        (PMF.uniformOfFintype (Fin m)).bind fun x =>
          (PMF.uniformOfFintype (Fin k → ZMod m)).map fun y => (x, y) := by
      ext ⟨a, b⟩
      simp only [PMF.uniformOfFintype_apply, PMF.bind_apply, PMF.map_apply,
        Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, tsum_fintype]
      rw [Finset.sum_eq_single a (fun x _ hx => by simp [hx.symm])
          (fun h => absurd (Finset.mem_univ _) h),
        Finset.sum_eq_single b (fun y _ hy => by simp [hy.symm])
          (fun h => absurd (Finset.mem_univ _) h)]
      simp only [ite_true]
      rw [Nat.cast_mul, ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr (NeZero.ne m)))
        (Or.inl (ENNReal.natCast_ne_top m))]
    rw [hlhs, hprod, PMF.map_bind]
    change _ = ((PMF.uniformOfFintype (Fin m)).map fun j : Fin m => (j.val : ℤ)).bind fun x =>
      (uniformListZPMF m k).map (fun xs => x :: xs)
    rw [← ih, PMF.bind_map]
    congr 1; funext x
    simp only [PMF.map_comp, Function.comp_def]

private theorem closeTo_uniformListZPMF_sampleModNatList {parties threshold n : ℕ}
    {desc : RSADesc} (w : SafePrimeRSAWitness parties threshold desc)
    (hp' : 2 ^ n ≤ w.p') (hq' : 2 ^ n ≤ w.q') (k : ℕ) [NeZero (w.p' * w.q')] :
    CloseTo (uniformListZPMF (w.p' * w.q') k)
      ((ProbComp.eval (sampleModNatList (n + (encNat (desc.modulus / 4)).length)
        (desc.modulus / 4) k)).map fun xs => xs.map Int.ofNat)
      ((k : ℝ≥0∞) * ((3 : ℝ≥0∞) / 2 ^ n)) := by
  have hM_pos : 0 < desc.modulus / 4 := by
    have hN : 4 * (w.p' * w.q') ≤ desc.modulus := by
      rw [RSADesc.modulus, w.hp_eq, w.hq_eq]; nlinarith
    exact lt_of_lt_of_le w.m_pos (by omega)
  have hstep : CloseTo ((PMF.uniformOfFintype (Fin (w.p' * w.q'))).map fun x => (x.val : ℤ))
      ((ProbComp.eval (ProbComp.sampleModNat (n + (encNat (desc.modulus / 4)).length)
        (desc.modulus / 4))).map Int.ofNat)
      ((3 : ℝ≥0∞) / 2 ^ n) := by
    have h1 := closeTo_uniformFin_m_div_four w hp' hq' w.m_pos hM_pos
    have h2 := (closeTo_sampleModNat_uniformFin n (desc.modulus / 4) hM_pos).symm.map Int.ofNat
    have h3 : (PMF.map Fin.val (unifFinPos (desc.modulus / 4) hM_pos)).map Int.ofNat =
        (unifFinPos (desc.modulus / 4) hM_pos).map fun x => (x.val : ℤ) := by
      rw [PMF.map_comp]; rfl
    rw [h3] at h2
    have h1' : unifFinPos (w.p' * w.q') w.m_pos = PMF.uniformOfFintype (Fin (w.p' * w.q')) := rfl
    rw [h1'] at h1
    refine (h1.trans h2).mono ?_
    rw [← ENNReal.add_div, show (2 : ℝ≥0∞) + 1 = 3 by norm_num]
  induction k with
  | zero => simp [uniformListZPMF, sampleModNatList, CloseTo.refl]
  | succ k ih =>
    have hlhs : uniformListZPMF (w.p' * w.q') (k + 1) =
        ((PMF.uniformOfFintype (Fin (w.p' * w.q'))).map fun j : Fin _ => (j.val : ℤ)).bind fun x =>
          (uniformListZPMF (w.p' * w.q') k).map (fun xs => x :: xs) := rfl
    have hrhs : ((ProbComp.eval (sampleModNatList (n + (encNat (desc.modulus / 4)).length)
          (desc.modulus / 4) (k + 1))).map fun xs => xs.map Int.ofNat) =
        ((ProbComp.eval (ProbComp.sampleModNat (n + (encNat (desc.modulus / 4)).length)
            (desc.modulus / 4))).map Int.ofNat).bind fun x =>
          ((ProbComp.eval (sampleModNatList (n + (encNat (desc.modulus / 4)).length)
            (desc.modulus / 4) k)).map fun xs => xs.map Int.ofNat).map (fun xs => x :: xs) := by
      simp only [sampleModNatList, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind,
        PMF.bind_map, PMF.map_comp, Function.comp_def]
      congr 1; funext a
      ext l
      simp only [PMF.bind_apply, PMF.map_apply, PMF.pure_apply]
      refine tsum_congr fun a_1 => ?_
      rw [tsum_eq_single (a :: a_1) fun b hb => by simp [hb]]
      by_cases hl : l = (a : ℤ) :: a_1.map Int.ofNat <;> simp [hl]
    rw [hlhs, hrhs]
    refine (hstep.bind fun x _ => ih.map (fun xs => x :: xs)).mono ?_
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]

/-! ### 4. Static-corruption ROM threshold EUF-CMA game -/

/-- Two-stage adversary against static-corruption threshold RSA in the random-oracle model:
stage 1 selects a corrupted subset `corrupt n pk` of `< threshold` parties, and stage 2 runs
against channel `true` (random oracle) and channel `false` (partial signing oracle) to output a
forged `(message, signature)` pair. -/
structure ThresholdForger where
  /-- Stage 1: statically choose corrupted party indices given `(n, pk)`. -/
  corrupt : ℕ → ThresholdRSAPublicKey → ProbComp ThresholdCoalition
  /-- Stage 2: adaptive signing (`false`) and hashing (`true`) oracle-machine forger. -/
  forge : ℕ → List Bool → FunctionOracleComp Bool (List Bool × ThresholdRSASig)

/-- Uniform PPT / oracle-PPT efficiency requirement on `ThresholdForger`. -/
@[expose] def ThresholdForger.IsPPT (A : ThresholdForger) : Prop :=
  IsPPTOn (encProd encUnary encThresholdRSAPublicKey) encThresholdCoalition
    (fun p => A.corrupt p.1 p.2) ∧
  IsOraclePPT (encProd encBits encThresholdRSASig) A.forge

private def signReqDecoder : Decoder (encProd encUnary encBits) :=
  Decoder.pair Decoder.unary Decoder.bits

/-- Lazy random-oracle lookup on `(ZMod N)ˣ` cached in `cache`. -/
@[expose] noncomputable def realHashLookup {N : ℕ} [NeZero N] (msg : List Bool)
    (cache : List (List Bool × (ZMod N)ˣ)) :
    PMF ((ZMod N)ˣ × List (List Bool × (ZMod N)ˣ)) :=
  match cache.find? fun e => e.1 == msg with
  | some e => PMF.pure (e.2, cache)
  | none => do
    let d ← PMF.uniformOfFintype (ZMod N)ˣ
    return (d, (msg, d) :: cache)

/-- Real static-corruption ROM (`true`) and partial-signing (`false`) oracle handler for
`thresholdRSAEufCmaGame`. -/
@[expose] noncomputable def realThresholdOracle (pk : ThresholdRSAPublicKey) [NeZero pk.rsa.N]
    (rawC : List ℕ) (f : Polynomial ℤ) (m : ℕ) (req : Bool × List Bool)
    (st : List (List Bool × (ZMod pk.rsa.N)ˣ) × List (List Bool)) :
    PMF (List Bool × (List (List Bool × (ZMod pk.rsa.N)ˣ) × List (List Bool))) :=
  match req.1 with
  | true => do
    let (d, cache') ← realHashLookup req.2 st.1
    return (encNat (d : ZMod pk.rsa.N).val, (cache', st.2))
  | false =>
    let (i, msg) := (Decoder.pair Decoder.unary Decoder.bits).decode req.2
    if i < pk.parties then do
      let (d, cache') ← realHashLookup msg st.1
      let sk : ThresholdKeyShare := ⟨i, f.eval ((i : ℤ) + 1) % (m : ℤ)⟩
      let psig := thresholdPartialSignWord pk sk (d : ZMod pk.rsa.N).val
      let signed' := if rawC.contains i then st.2 else msg :: st.2
      return (encThresholdPartialSig psig, (cache', signed'))
    else
      PMF.pure ([], st)

/-- Static-corruption ROM EUF-CMA game for Shoup's `2Δ`-scaled threshold RSA
(`[Shoup2000Threshold]`, EUROCRYPT 2000, §4.1–4.2, Theorem 1): draws `desc ← gen n`, runs
`rawC ← A.corrupt n pk` (`rawC` valid with `< threshold` parties, without auxiliary state passed to
`A.forge`), deals Shamir shares modulo `safePrimeM desc`, runs `A.forge` with adaptive ROM (`true`,
mapping directly into `(ZMod N)ˣ`) and partial-signing (`false`, core protocol without verification
keys or NIZK correctness proofs) oracles, and accepts iff `thresholdVerifyWord pk digest σ = true`
on a message `msg` never submitted to any uncorrupted server (`!signed.contains msg`, matching Shoup
when `|rawC| = threshold - 1` and weaker when `|rawC| < threshold - 1`). -/
@[expose] noncomputable def thresholdRSAEufCmaGame (gen : RSAGen) (parties threshold : ℕ)
    (A : ThresholdForger) (n : ℕ) : Game := do
  let desc ← gen n
  let pk : ThresholdRSAPublicKey := ⟨desc.publicKey, parties, threshold⟩
  let rawC ← ProbComp.eval (A.corrupt n pk)
  if !(rawC.indices.Nodup && rawC.indices.all (· < parties) &&
      rawC.indices.length < threshold) then
    return false
  else
    let m := safePrimeM desc
    if hm0 : m = 0 then
      return false
    else
      have : NeZero m := ⟨hm0⟩
      let coeffs ← PMF.uniformOfFintype (Fin (threshold - 1) → ZMod m)
      let f := shamirPoly desc.d coeffs
      let corruptedShares : List ThresholdKeyShare :=
        rawC.indices.map fun c => ⟨c, f.eval ((c : ℤ) + 1) % (m : ℤ)⟩
      let input := encProd encThresholdRSAPublicKey (encList encThresholdKeyShare)
        (pk, corruptedShares)
      let (out, (cache, signed)) ← ProbOracleComp.runWith
        (fun req st => realThresholdOracle pk rawC.indices f m req st)
        (A.forge n input) ([], [])
      let (digest, _) ← realHashLookup out.1 cache
      return thresholdVerifyWord pk (digest : ZMod desc.modulus).val out.2 &&
        !signed.contains out.1

/-- Static-corruption ROM EUF-CMA security for the core Shoup `2Δ`-scaled threshold RSA scheme
(`[Shoup2000Threshold]`, EUROCRYPT 2000, §4.1–4.2, Theorem 1): every two-stage uniform PPT /
oracle-PPT `ThresholdForger` wins `thresholdRSAEufCmaGame` with negligible probability for fixed
`(parties, threshold)`, `(ZMod N)ˣ`-valued random oracle, and single-uncorrupted-query freshness,
without the robustness verification-key / NIZK layer. -/
@[expose] def ThresholdRSASecure (gen : RSAGen) (parties threshold : ℕ) : Prop :=
  ∀ A : ThresholdForger, A.IsPPT →
    Negligible fun n => Game.succProbability (thresholdRSAEufCmaGame gen parties threshold A n)

/-! ### 5. PPT reduction `thresholdRSAToUnitRSA` to `RSAUnitOneWay` -/

private abbrev SimOracleCtx :=
  ((ThresholdRSAPublicKey × ℕ) × (ℕ × ℕ)) × (List ℕ × (List ThresholdKeyShare × ℕ))

private abbrev SimEntry := List Bool × ((ℕ × ℕ) × ℕ)

private abbrev SimOracleState := Bool × List SimEntry

private def encSimEntry : SimEntry ↪ List Bool :=
  encProd encBits (encProd (encProd encUnary encNat) encNat)

private def encSimOracleState : SimOracleState ↪ List Bool :=
  encProd encBool (encList encSimEntry)

private def encSimOracleCtx : SimOracleCtx ↪ List Bool :=
  encProd (encProd (encProd encThresholdRSAPublicKey encNat) (encProd encUnary encUnary))
    (encProd encUnaryList (encProd (encList encThresholdKeyShare) encUnary))

private def findKeyShareVal (shares : List ThresholdKeyShare) (i : ℕ) : ℤ :=
  ((shares.find? fun s => s.index == i).map ThresholdKeyShare.share).getD 0

private noncomputable def simHashLookup (sampleUnit : ℕ → ℕ → ProbComp ℕ) (n N e y qBound jStar : ℕ)
    (msg : List Bool) (table : List SimEntry) :
    ProbComp (((ℕ × ℕ) × ℕ) × List SimEntry) :=
  match table.find? fun entry => entry.1 == msg with
  | some entry => pure (entry.2, table)
  | none =>
    if qBound ≤ table.length then
      pure (((0, 1 % N), 1 % N), table)
    else do
      let idx := table.length
      let r0 ← sampleUnit n N
      let r := unitOrOne N r0
      let rPow := powMod N r e
      let d := if idx == jStar then rPow * y % N else rPow
      return (((idx, r), d), (msg, ((idx, r), d)) :: table)

private noncomputable def simThresholdHandler (sampleUnit : ℕ → ℕ → ProbComp ℕ)
    (ctx : SimOracleCtx) (req : Bool × List Bool) (st : SimOracleState) :
    ProbComp (List Bool × SimOracleState) :=
  let pk := ctx.1.1.1
  let y := ctx.1.1.2
  let n := ctx.1.2.1
  let qBound := ctx.1.2.2
  let rawC := ctx.2.1
  let simShares := ctx.2.2.1
  let jStar := ctx.2.2.2
  if !(1 < pk.rsa.N) then pure ([], st)
  else match req.1 with
  | true => do
    let (((_, _), d), tbl') ← simHashLookup sampleUnit n pk.rsa.N pk.rsa.e y qBound jStar req.2 st.2
    return (encNat d, (st.1, tbl'))
  | false =>
    let (i, msg) := signReqDecoder.decode req.2
    if i < pk.parties then
      if st.1 then pure ([], st)
      else do
        let (((idx, r), d), tbl') ←
          simHashLookup sampleUnit n pk.rsa.N pk.rsa.e y qBound jStar msg st.2
        if rawC.contains i then
          let sk : ThresholdKeyShare := ⟨i, findKeyShareVal simShares i⟩
          return (encThresholdPartialSig (thresholdPartialSignWord pk sk d), (false, tbl'))
        else if idx == jStar then
          return ([], (true, tbl'))
        else
          let psig := thresholdSimPartialWord pk simShares d r i
          return (encThresholdPartialSig psig, (false, tbl'))
    else pure ([], st)

/-- Strict PPT reduction `thresholdRSAToUnitRSA` from a static-corruption `ThresholdForger` `A` to
an `RSAInverter` solving `rsaUnitInversionGame`: given `(n, rsaPk, y)`, guesses a target random
oracle query `j*`, programs `h_{j*} = r^e * y` and `h_j = r^e`, answers partial-signing queries on
`j ≠ j*` via `thresholdSimPartialWord`, and extracts `σ* * r_{j*}⁻¹ mod N` from `A`'s forgery. -/
noncomputable def thresholdRSAToUnitRSA (parties threshold qC qD : ℕ) (A : ThresholdForger) :
    RSAInverter :=
  fun n rsaPk y => do
    if rsaPk.N ≤ 1 then
      return ⟨0, y.pos⟩
    else
      let pk : ThresholdRSAPublicKey := ⟨rsaPk, parties, threshold⟩
      let rawC ← A.corrupt n pk
      if !(rawC.indices.Nodup && rawC.indices.all (· < parties) &&
          rawC.indices.length < threshold) then
        return ⟨0, y.pos⟩
      else
        let C' := padCoalition parties (threshold - 1) rawC.indices
        let rawShares ← sampleModNatList (n + (encNat (rsaPk.N / 4)).length) (rsaPk.N / 4)
          (threshold - 1)
        let simShares : List ThresholdKeyShare :=
          (C'.zip rawShares).map fun p => ⟨p.1, (p.2 : ℤ)⟩
        let corruptedShares : List ThresholdKeyShare :=
          rawC.indices.map fun c => ⟨c, findKeyShareVal simShares c⟩
        let forgeInput := encProd encThresholdRSAPublicKey (encList encThresholdKeyShare)
          (pk, corruptedShares)
        let qBound := qC * (n + forgeInput.length + 2) ^ qD + 1
        let jStar ← ProbComp.sampleDyadicIndex qBound
        let ctx : SimOracleCtx := (((pk, y.val), (n, qBound)), (rawC.indices, simShares, jStar))
        let ((msgStar, sigStar), (aborted, tbl)) ← (OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
            (simThresholdHandler (fun k N => ProbComp.sampleModNat (k + (encNat N).length) N)
              ctx))
          (A.forge n forgeInput)).run (false, [])
        if aborted then
          return ⟨0, y.pos⟩
        else do
          let (((idx, rStar), dStar), _) ← simHashLookup
            (fun k N => ProbComp.sampleModNat (k + (encNat N).length) N)
            n rsaPk.N rsaPk.e y.val qBound jStar msgStar tbl
          if thresholdVerifyWord pk dStar sigStar && idx == jStar then
            return ⟨sigStar.value * BinaryGcd.modInv rStar rsaPk.N % rsaPk.N,
              Nat.mod_lt _ y.pos⟩
          else
            return ⟨0, y.pos⟩

private theorem computableInPolyTime_unaryPowConst {α : Type} {enc : α ↪ List Bool}
    {f : α → ℕ} (hf : ComputableInPolyTime f enc encUnary) (k : ℕ) :
    ComputableInPolyTime (fun a => f a ^ k) enc encUnary := by
  induction k with
  | zero => simp only [pow_zero]; exact ComputableInPolyTime.const 1
  | succ k ih =>
    have hstep : (fun a => f a ^ (k + 1)) = (fun a => f a ^ k * f a) :=
      funext fun a => pow_succ (f a) k
    rw [hstep]
    exact ComputableInPolyTime.unary_mul.comp (ih.prod hf)

private theorem computableInPolyTime_findKeyShareVal {α : Type} {enc : α ↪ List Bool}
    {shares : α → List ThresholdKeyShare} {i : α → ℕ}
    (hs : ComputableInPolyTime shares enc (encList encThresholdKeyShare))
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun a => findKeyShareVal (shares a) (i a)) enc encIntBin := by
  unfold findKeyShareVal
  have hfind : ComputableInPolyTime (fun a => (shares a).find? fun s => s.index == i a)
      enc (encSilentOption encThresholdKeyShare) := by
    apply ComputableInPolyTime.findWithInput hs
    fun_prop
  have helim := ComputableInPolyTime.optionElimWithInput
    (body := fun _ (s : ThresholdKeyShare) => s.share) hfind (ComputableInPolyTime.const (0 : ℤ))
    (by fun_prop : ComputableInPolyTime (fun q : α × ThresholdKeyShare => q.2.share)
      (encProd enc encThresholdKeyShare) encIntBin)
  refine helim.of_enc_eq fun a => ?_
  cases h : (shares a).find? fun s => s.index == i a <;> rfl

private theorem isPPTOn_simHashLookup {α : Type} {enc : α ↪ List Bool}
    {n N e y qBound jStar : α → ℕ} {msg : α → List Bool} {table : α → List SimEntry}
    (hn : ComputableInPolyTime n enc encUnary)
    (hN : ComputableInPolyTime N enc encNat)
    (he : ComputableInPolyTime e enc encNat)
    (hy : ComputableInPolyTime y enc encNat)
    (hq : ComputableInPolyTime qBound enc encUnary)
    (hj : ComputableInPolyTime jStar enc encUnary)
    (hmsg : ComputableInPolyTime msg enc encBits)
    (htbl : ComputableInPolyTime table enc (encList encSimEntry)) :
    IsPPTOn enc (encProd (encProd (encProd encUnary encNat) encNat) (encList encSimEntry))
      (fun a => simHashLookup (fun k N => ProbComp.sampleModNat (k + (encNat N).length) N)
        (n a) (N a) (e a) (y a) (qBound a) (jStar a) (msg a) (table a)) := by
  have hfind : ComputableInPolyTime (fun a => (table a).find? fun entry => entry.1 == msg a)
      enc (encSilentOption encSimEntry) := by
    apply ComputableInPolyTime.findWithInput htbl
    exact (ComputableInPolyTime.snd _ _).fst'.beq (hmsg.comp (ComputableInPolyTime.fst _ _))
  have hhas : ComputableInPolyTime
      (fun a => ((table a).find? fun entry => entry.1 == msg a).isSome) enc encBool :=
    ComputableInPolyTime.optionIsSome hfind
  have hsome_det : ComputableInPolyTime
      (fun a => (((table a).find? fun entry => entry.1 == msg a).elim ((0, 0), 0)
        (fun e : SimEntry => e.2), table a))
      enc (encProd (encProd (encProd encUnary encNat) encNat) (encList encSimEntry)) := by
    have hval := ComputableInPolyTime.optionElimWithInput (body := fun _ (e : SimEntry) => e.2)
      hfind (.const ((0, 0), 0)) (ComputableInPolyTime.snd _ _).snd'
    exact hval.prod htbl
  have hlen : ComputableInPolyTime (fun a => (table a).length) enc encUnary :=
    (ComputableInPolyTime.length encSimEntry).comp htbl
  have hge : ComputableInPolyTime (fun a => decide (qBound a ≤ (table a).length)) enc encBool :=
    ComputableInPolyTime.unary_le.comp (hq.prod hlen)
  have hover : ComputableInPolyTime (fun a => (((0, 1 % N a), 1 % N a), table a)) enc
      (encProd (encProd (encProd encUnary encNat) encNat) (encList encSimEntry)) := by
    have h1N := ComputableInPolyTime.binary_mod' (ComputableInPolyTime.const 1) hN
    exact ((ComputableInPolyTime.const 0).prod h1N |>.prod h1N).prod htbl
  have hw : ComputableInPolyTime (fun a => n a + (encNat (N a)).length) enc encUnary :=
    ComputableInPolyTime.unary_add.comp
      (hn.prod ((ComputableInPolyTime.encoding_length encNat).comp hN))
  have hsamp := isPPTOn_sampleModNat hw hN
  have hres : ComputableInPolyTime
      (fun p : α × ℕ =>
        let r := unitOrOne (N p.1) p.2
        let rPow := powMod (N p.1) r (e p.1)
        let d := if (table p.1).length == jStar p.1 then rPow * y p.1 % N p.1 else rPow
        ((((table p.1).length, r), d), (msg p.1, (((table p.1).length, r), d)) :: table p.1))
      (encProd enc encNat)
      (encProd (encProd (encProd encUnary encNat) encNat) (encList encSimEntry)) := by
    have hp1 : ComputableInPolyTime (fun p : α × ℕ => p.1) (encProd enc encNat) enc := by
      fun_prop
    have hr0 : ComputableInPolyTime (fun p : α × ℕ => p.2) (encProd enc encNat) encNat := by
      fun_prop
    have hr := computableInPolyTime_unitOrOne (hN.comp hp1) hr0
    have hrPow := computableInPolyTime_powMod (hN.comp hp1) hr (he.comp hp1)
    have hd_then := ComputableInPolyTime.binary_mod'
      (ComputableInPolyTime.binary_mul' hrPow (hy.comp hp1)) (hN.comp hp1)
    have hd := ComputableInPolyTime.ite
      (ComputableInPolyTime.beq (hlen.comp hp1) (hj.comp hp1)) hd_then hrPow
    have hval := ((hlen.comp hp1).prod hr).prod hd
    have hentry := (hmsg.comp hp1).prod hval
    have hcons := (ComputableInPolyTime.cons encSimEntry).comp (hentry.prod (htbl.comp hp1))
    exact hval.prod hcons
  have hnone := IsPPTOn.cond hge hover.isPPTOn (hsamp.map_with (f := fun a r0 =>
      let r := unitOrOne (N a) r0
      let rPow := powMod (N a) r (e a)
      let d := if (table a).length == jStar a then rPow * y a % N a else rPow
      ((((table a).length, r), d), (msg a, (((table a).length, r), d)) :: table a)) hres)
  refine (IsPPTOn.cond hhas hsome_det.isPPTOn hnone).congr fun a => ?_
  unfold simHashLookup
  cases h : (table a).find? fun entry => entry.1 == msg a <;> simp

private theorem computableInPolyTime_simThresholdFalsePost :
    ComputableInPolyTime
      (fun x : (SimOracleCtx × (Bool × List Bool) × SimOracleState) ×
          (((ℕ × ℕ) × ℕ) × List SimEntry) =>
        let i := (signReqDecoder.decode x.1.2.1.2).1
        if x.1.1.2.1.contains i then
          (encThresholdPartialSig (thresholdPartialSignWord x.1.1.1.1.1
            ⟨i, findKeyShareVal x.1.1.2.2.1 i⟩ x.2.1.2), (false, x.2.2))
        else if x.2.1.1.1 == x.1.1.2.2.2 then ([], (true, x.2.2))
        else (encThresholdPartialSig (thresholdSimPartialWord x.1.1.1.1.1 x.1.1.2.2.1
          x.2.1.2 x.2.1.1.2 i), (false, x.2.2)))
      (encProd (encHandlerCall encSimOracleCtx encBool encSimOracleState)
        (encProd (encProd (encProd encUnary encNat) encNat) (encList encSimEntry)))
      (encProd encBits encSimOracleState) := by
  let E := encHandlerCall encSimOracleCtx encBool encSimOracleState
  let E2 := encProd E (encProd (encProd (encProd encUnary encNat) encNat) (encList encSimEntry))
  have hq : ComputableInPolyTime (fun x : _ => x.1) E2 E := by fun_prop
  have hr : ComputableInPolyTime (fun x : _ => x.2) E2
      (encProd (encProd (encProd encUnary encNat) encNat) (encList encSimEntry)) := by fun_prop
  have hpk : ComputableInPolyTime (fun x => x.1.1.1.1.1) E2 encThresholdRSAPublicKey := by fun_prop
  have hrawC : ComputableInPolyTime (fun x => x.1.1.2.1) E2 encUnaryList := by fun_prop
  have hsh : ComputableInPolyTime (fun x => x.1.1.2.2.1) E2 (encList encThresholdKeyShare) := by
    fun_prop
  have hj : ComputableInPolyTime (fun x => x.1.1.2.2.2) E2 encUnary := by fun_prop
  have hi := (signReqDecoder.computableInPolyTime.comp
    (by fun_prop : ComputableInPolyTime (fun x => x.1.2.1.2) E2 encBits)).fst'
  have hcont : ComputableInPolyTime
      (fun x => x.1.1.2.1.contains (signReqDecoder.decode x.1.2.1.2).1) E2 encBool := by
    have heq : (fun x : (SimOracleCtx × (Bool × List Bool) × SimOracleState) ×
          (((ℕ × ℕ) × ℕ) × List SimEntry) =>
        x.1.1.2.1.contains (signReqDecoder.decode x.1.2.1.2).1) =
        (fun x => x.1.1.2.1.any fun a => a == (signReqDecoder.decode x.1.2.1.2).1) := by
      funext x; exact Bool.eq_iff_iff.mpr (by simp)
    rw [heq]
    exact ComputableInPolyTime.anyWithInput hrawC
      ((ComputableInPolyTime.snd _ _).beq (hi.comp (ComputableInPolyTime.fst _ _)))
  have hsk := encThresholdKeyShare_mk_polyTime hi (computableInPolyTime_findKeyShareVal hsh hi)
  have hb_psig := ComputableInPolyTime.encoding_comp
    (computableInPolyTime_thresholdPartialSignWord.comp (hpk.prod (hsk.prod hr.fst'.snd')))
  have hb_spsig := ComputableInPolyTime.encoding_comp
    (computableInPolyTime_thresholdSimPartialWord.comp
      (hpk.prod (hsh.prod (hr.fst'.snd'.prod (hr.fst'.fst'.snd'.prod hi)))))
  have hthen1 : ComputableInPolyTime (fun x =>
      (encThresholdPartialSig (thresholdPartialSignWord x.1.1.1.1.1
        ⟨(signReqDecoder.decode x.1.2.1.2).1,
          findKeyShareVal x.1.1.2.2.1 (signReqDecoder.decode x.1.2.1.2).1⟩ x.2.1.2),
        (false, x.2.2))) E2 (encProd encBits encSimOracleState) :=
    hb_psig.prod ((ComputableInPolyTime.const false).prod hr.snd')
  have hthen2 : ComputableInPolyTime (fun x => (([] : List Bool), (true, x.2.2))) E2
      (encProd encBits encSimOracleState) :=
    (ComputableInPolyTime.const ([] : List Bool)).prod
      ((ComputableInPolyTime.const true).prod hr.snd')
  have helse2 : ComputableInPolyTime (fun x =>
      (encThresholdPartialSig (thresholdSimPartialWord x.1.1.1.1.1 x.1.1.2.2.1
        x.2.1.2 x.2.1.1.2 (signReqDecoder.decode x.1.2.1.2).1), (false, x.2.2))) E2
      (encProd encBits encSimOracleState) :=
    hb_spsig.prod ((ComputableInPolyTime.const false).prod hr.snd')
  exact ComputableInPolyTime.ite hcont hthen1
    (ComputableInPolyTime.ite (ComputableInPolyTime.beq hr.fst'.fst'.fst' hj) hthen2 helse2)

private theorem computableInPolyTime_simTruePost :
    ComputableInPolyTime
      (fun p : (SimOracleCtx × (Bool × List Bool) × SimOracleState) ×
          (((ℕ × ℕ) × ℕ) × List SimEntry) => (encNat p.2.1.2, (p.1.2.2.1, p.2.2)))
      (encProd (encHandlerCall encSimOracleCtx encBool encSimOracleState)
        (encProd (encProd (encProd encUnary encNat) encNat) (encList encSimEntry)))
      (encProd encBits encSimOracleState) := by
  let E := encHandlerCall encSimOracleCtx encBool encSimOracleState
  let EP := encProd E (encProd (encProd (encProd encUnary encNat) encNat) (encList encSimEntry))
  have hencN := ComputableInPolyTime.encoding_comp (by fun_prop :
    ComputableInPolyTime (fun p : (SimOracleCtx × (Bool × List Bool) × SimOracleState) ×
      (((ℕ × ℕ) × ℕ) × List SimEntry) => p.2.1.2) EP encNat)
  have hab : ComputableInPolyTime (fun p : (SimOracleCtx × (Bool × List Bool) × SimOracleState) ×
      (((ℕ × ℕ) × ℕ) × List SimEntry) => p.1.2.2.1) EP encBool := by fun_prop
  exact hencN.prod (hab.prod (by fun_prop))

private theorem isPPTOn_simThresholdHandler :
    IsPPTOn (encHandlerCall encSimOracleCtx encBool encSimOracleState)
      (encProd encBits encSimOracleState)
      (fun ⟨ctx, req, st⟩ =>
        simThresholdHandler (fun k N => ProbComp.sampleModNat (k + (encNat N).length) N)
          ctx req st) := by
  let E := encHandlerCall encSimOracleCtx encBool encSimOracleState
  have hop : ComputableInPolyTime (fun q : SimOracleCtx × (Bool × List Bool) × SimOracleState =>
      q.2.1.1) E encBool := by fun_prop
  have hpay : ComputableInPolyTime (fun q : SimOracleCtx × (Bool × List Bool) × SimOracleState =>
      q.2.1.2) E encBits := by fun_prop
  have hab : ComputableInPolyTime (fun q : SimOracleCtx × (Bool × List Bool) × SimOracleState =>
      q.2.2.1) E encBool := by fun_prop
  have htbl : ComputableInPolyTime (fun q : SimOracleCtx × (Bool × List Bool) × SimOracleState =>
      q.2.2.2) E (encList encSimEntry) := by fun_prop
  have hpk : ComputableInPolyTime (fun q : SimOracleCtx × (Bool × List Bool) × SimOracleState =>
      q.1.1.1.1) E encThresholdRSAPublicKey := by fun_prop
  have hN := encRSAPublicKey_N_polyTime (encThresholdRSAPublicKey_rsa_polyTime hpk)
  have he := encRSAPublicKey_e_polyTime (encThresholdRSAPublicKey_rsa_polyTime hpk)
  have hpar := encThresholdRSAPublicKey_parties_polyTime hpk
  have hy : ComputableInPolyTime (fun q => q.1.1.1.2) E encNat := by fun_prop
  have hn : ComputableInPolyTime (fun q => q.1.1.2.1) E encUnary := by fun_prop
  have hq : ComputableInPolyTime (fun q => q.1.1.2.2) E encUnary := by fun_prop
  have hj : ComputableInPolyTime (fun q => q.1.2.2.2) E encUnary := by fun_prop
  have htrue := (isPPTOn_simHashLookup hn hN he hy hq hj hpay htbl).map_with
      (f := fun q r => (encNat r.1.2, (q.2.2.1, r.2))) computableInPolyTime_simTruePost
  have hdec := signReqDecoder.computableInPolyTime.comp hpay
  have hret_false := (isPPTOn_simHashLookup hn hN he hy hq hj hdec.snd' htbl).map_with
    (f := fun q res =>
      let i := (signReqDecoder.decode q.2.1.2).1
      if q.1.2.1.contains i then
        (encThresholdPartialSig (thresholdPartialSignWord q.1.1.1.1
          ⟨i, findKeyShareVal q.1.2.2.1 i⟩ res.1.2), (false, res.2))
      else if res.1.1.1 == q.1.2.2.2 then ([], (true, res.2))
      else (encThresholdPartialSig (thresholdSimPartialWord q.1.1.1.1 q.1.2.2.1
        res.1.2 res.1.1.2 i), (false, res.2)))
    computableInPolyTime_simThresholdFalsePost
  have hnoop : IsPPTOn E (encProd encBits encSimOracleState)
      (fun q => pure (([], q.2.2) : List Bool × SimOracleState)) :=
    ((ComputableInPolyTime.const ([] : List Bool)).prod (hab.prod htbl)).isPPTOn
  have hfalse := IsPPTOn.cond (ComputableInPolyTime.unary_lt' hdec.fst' hpar)
    (IsPPTOn.cond hab hnoop hret_false) hnoop
  have hN1_ctx : ComputableInPolyTime (fun q : SimOracleCtx × (Bool × List Bool) × SimOracleState =>
      decide (¬ 1 < q.1.1.1.1.rsa.N)) E encBool :=
    ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.binary_lt' (.const 1) hN)
  refine (IsPPTOn.cond hN1_ctx hnoop (IsPPTOn.cond hop htrue hfalse)).congr fun q => ?_
  rcases q with ⟨ctx, ⟨op, pay⟩, st⟩
  apply congrArg ProbComp.eval; dsimp only [Function.comp_apply]
  by_cases hN1 : 1 < ctx.1.1.1.rsa.N
  · unfold simThresholdHandler; dsimp only
    simp only [hN1, not_true_eq_false, decide_false, decide_true, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]
    cases op
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hpar : (signReqDecoder.decode pay).1 < ctx.1.1.1.parties
      · simp only [hpar, ↓reduceIte]
        by_cases hab : st.1
        · simp [hab]
        · simp only [hab, Bool.false_eq_true, ↓reduceIte, ← bind_pure_comp,
            List.contains_iff_mem, beq_iff_eq, decide_eq_true_eq]
          congr 1; funext res; split_ifs <;> rfl
      · simp [hpar]
    · simp [← bind_pure_comp]
  · simp [simThresholdHandler, hN1]

private theorem encSimEntry_length_le {N qB : ℕ} (e : SimEntry)
    (hq : e.2.1.1 ≤ qB) (hr : e.2.1.2 ≤ N) (hd : e.2.2 ≤ N) :
    (encSimEntry e).length ≤ 2 * e.1.length + 4 * qB + 3 * (encNat N).length + 4 := by
  have h1 : (encNat e.2.1.2).length ≤ (encNat N).length := length_encNat_mono hr
  have h2 : (encNat e.2.2).length ≤ (encNat N).length := length_encNat_mono hd
  enc_len [encSimEntry]

private theorem simHashLookup_support_props {n N e y qBound jStar : ℕ} (hN : 1 < N)
    {msg : List Bool} {table : List SimEntry}
    (hinv : table.length ≤ qBound ∧
      ∀ ent ∈ table, ent.2.1.1 ≤ qBound ∧ ent.2.1.2 < N ∧ ent.2.2 < N)
    {res : ((ℕ × ℕ) × ℕ) × List SimEntry}
    (hsupp : res ∈ (ProbComp.eval (simHashLookup (fun k N =>
      ProbComp.sampleModNat (k + (encNat N).length) N) n N e y qBound jStar msg table)).support) :
    res.1.1.1 ≤ qBound ∧ res.1.1.2 < N ∧ res.1.2 < N ∧
      (res.2 = table ∨ (res.2 = (msg, res.1) :: table ∧ res.2.length ≤ qBound ∧
        ∀ ent ∈ res.2, ent.2.1.1 ≤ qBound ∧ ent.2.1.2 < N ∧ ent.2.2 < N)) := by
  unfold simHashLookup at hsupp
  split at hsupp
  · next ent h =>
    simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hsupp
    subst hsupp
    have hs := hinv.2 ent (List.mem_of_find?_eq_some h)
    exact ⟨hs.1, hs.2.1, hs.2.2, Or.inl rfl⟩
  · split_ifs at hsupp with hq
    · simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hsupp
      subst hsupp
      exact ⟨Nat.zero_le _, Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega), Or.inl rfl⟩
    · simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.support_bind, Set.mem_iUnion,
        PMF.support_pure, Set.mem_singleton_iff] at hsupp
      rcases hsupp with ⟨r0, hr0, rfl⟩
      have hr0_lt : r0 < N := by
        simp only [ProbComp.sampleModNat, ProbComp.eval_map, PMF.support_map, Set.mem_image] at hr0
        rcases hr0 with ⟨x, _, rfl⟩
        exact Nat.mod_lt _ (by omega)
      have hr_lt : unitOrOne N r0 < N := by
        unfold unitOrOne; split_ifs <;> omega
      have hd_lt : (if table.length == jStar then powMod N (unitOrOne N r0) e * y % N
          else powMod N (unitOrOne N r0) e) < N := by
        split_ifs
        · exact Nat.mod_lt _ (by omega)
        · rw [powMod_of_ne_zero (by omega)]; exact Nat.mod_lt _ (by omega)
      refine ⟨by dsimp only; omega, hr_lt, hd_lt, Or.inr ⟨rfl, by simp; omega, fun ent hent => ?_⟩⟩
      rcases List.mem_cons.mp hent with rfl | hmem
      · exact ⟨by dsimp only; omega, hr_lt, hd_lt⟩
      · exact hinv.2 ent hmem

private theorem thresholdSimPartialWord_value_lt (pk : ThresholdRSAPublicKey)
    (shares : List ThresholdKeyShare) (digest u i : ℕ) (hN : 0 < pk.rsa.N) :
    (thresholdSimPartialWord pk shares digest u i).value < pk.rsa.N := by
  unfold thresholdSimPartialWord
  dsimp only
  have hstep : ∀ (acc : ℕ) (l : List ThresholdKeyShare), acc < pk.rsa.N →
      (l.foldl (thresholdSimPartialStep pk (shares.map ThresholdKeyShare.index) digest i)
        acc) < pk.rsa.N := by
    intro acc l hacc
    induction l generalizing acc with
    | nil => exact hacc
    | cons s tl ih =>
      apply ih
      unfold thresholdSimPartialStep
      rw [ite_eq_right hN.ne']
      exact Nat.mod_lt _ hN
  apply hstep
  rw [ite_eq_right hN.ne']
  exact Nat.mod_lt _ hN

private theorem encThresholdPartialSig_length_eq (s : ThresholdPartialSig) :
    (encThresholdPartialSig s).length =
      2 * s.index + 1 + (encNat s.value).length := by
  simp only [encThresholdPartialSig_apply, length_encProd, encUnary_apply,
    List.length_replicate, encThresholdPartialSigFields]

private theorem simStateStep_length_le (ctx : SimOracleCtx) (req : Bool × List Bool)
    (st : SimOracleState) {msg : List Bool} {b' : Bool} {v r d : ℕ} {tbl' : List SimEntry}
    (hmsg : msg.length ≤ req.2.length)
    (htbl : tbl' = st.2 ∨ (tbl' = (msg, ((v, r), d)) :: st.2 ∧ tbl'.length ≤ ctx.1.2.2 ∧
      ∀ ent ∈ tbl', ent.2.1.1 ≤ ctx.1.2.2 ∧ ent.2.1.2 < ctx.1.1.1.rsa.N ∧
        ent.2.2 < ctx.1.1.1.rsa.N))
    (hv : v ≤ ctx.1.2.2) (hr : r < ctx.1.1.1.rsa.N) (hd : d < ctx.1.1.1.rsa.N) :
    (encSimOracleState (b', tbl')).length ≤ (encSimOracleState st).length +
      (4 * req.2.length + 8 * ctx.1.2.2 + 6 * (encNat ctx.1.1.1.rsa.N).length +
        2 * ctx.1.1.1.parties + 16) := by
  have hb1 : (encBool b').length = 1 := by cases b' <;> rfl
  have hbs : (encBool st.1).length = 1 := by cases st.1 <;> rfl
  rcases htbl with rfl | ⟨rfl, _, _⟩
  · enc_len [encSimOracleState]
  · have he := encSimEntry_length_le (msg, ((v, r), d)) hv hr.le hd.le
    dsimp only at he
    enc_len [encSimOracleState]

private theorem encThresholdPartialSig_bound_of {N : ℕ} (p : ThresholdPartialSig) (idx : ℕ)
    (hidx : p.index = idx) (hlt : p.value < N) :
    (encThresholdPartialSig p).length ≤ 2 * idx + (encNat N).length + 2 := by
  have h1 := length_encNat_mono hlt.le
  rw [encThresholdPartialSig_length_eq, hidx]
  omega

private theorem simThresholdHandler_preserve (ctx : SimOracleCtx) (req : Bool × List Bool)
    (st : SimOracleState)
    (hinv : st.2.length ≤ ctx.1.2.2 ∧ ∀ ent ∈ st.2, ent.2.1.1 ≤ ctx.1.2.2 ∧
      ent.2.1.2 < ctx.1.1.1.rsa.N ∧ ent.2.2 < ctx.1.1.1.rsa.N)
    {res : List Bool × SimOracleState}
    (hsupp : res ∈ (ProbComp.eval (simThresholdHandler (fun k N =>
      ProbComp.sampleModNat (k + (encNat N).length) N) ctx req st)).support) :
    (res.2.2.length ≤ ctx.1.2.2 ∧ ∀ ent ∈ res.2.2, ent.2.1.1 ≤ ctx.1.2.2 ∧
        ent.2.1.2 < ctx.1.1.1.rsa.N ∧ ent.2.2 < ctx.1.1.1.rsa.N) ∧
      res.1.length ≤ 4 * req.2.length + 8 * ctx.1.2.2 + 6 * (encNat ctx.1.1.1.rsa.N).length +
        2 * ctx.1.1.1.parties + 16 ∧
      (encSimOracleState res.2).length ≤ (encSimOracleState st).length +
        (4 * req.2.length + 8 * ctx.1.2.2 + 6 * (encNat ctx.1.1.1.rsa.N).length +
          2 * ctx.1.1.1.parties + 16) := by
  unfold simThresholdHandler at hsupp; dsimp only at hsupp
  by_cases hN1 : 1 < ctx.1.1.1.rsa.N
  · rw [ite_eq_right (by simp [hN1])] at hsupp
    cases hop : req.1 with
    | true =>
      rw [hop] at hsupp
      simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.support_bind, Set.mem_iUnion,
        PMF.support_pure, Set.mem_singleton_iff] at hsupp
      rcases hsupp with ⟨lk, hlk, rfl⟩
      obtain ⟨hv, hr, hd, htbl⟩ := simHashLookup_support_props hN1 hinv hlk
      refine ⟨?_, (length_encNat_mono hd.le).trans (by omega),
        simStateStep_length_le ctx req st le_rfl htbl hv hr hd⟩
      rcases htbl with heq | ⟨_, hl, ha⟩
      · simpa [heq] using hinv
      · exact ⟨hl, ha⟩
    | false =>
      rw [hop] at hsupp
      by_cases hpar : (signReqDecoder.decode req.2).1 < ctx.1.1.1.parties
      · rw [ite_eq_left hpar] at hsupp
        by_cases hab : st.1
        · rw [ite_eq_left hab] at hsupp
          simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hsupp
          subst hsupp; dsimp only; exact ⟨hinv, by simp, Nat.le_add_right _ _⟩
        · rw [ite_eq_right hab] at hsupp
          simp only [ProbComp.eval_bind, PMF.support_bind, Set.mem_iUnion] at hsupp
          rcases hsupp with ⟨lk, hlk, hres⟩
          obtain ⟨hv, hr, hd, htbl⟩ := simHashLookup_support_props hN1 hinv hlk
          have hmsg : (signReqDecoder.decode req.2).2.length ≤ req.2.length := by
            have := length_undelimit_add_dropDelimited_le req.2
            change (dropDelimited req.2).length ≤ req.2.length; omega
          have hinv' : lk.2.length ≤ ctx.1.2.2 ∧ ∀ ent ∈ lk.2, ent.2.1.1 ≤ ctx.1.2.2 ∧
              ent.2.1.2 < ctx.1.1.1.rsa.N ∧ ent.2.2 < ctx.1.1.1.rsa.N := by
            rcases htbl with heq | ⟨_, hl, ha⟩
            · exact heq ▸ hinv
            · exact ⟨hl, ha⟩
          have hstep (b' : Bool) := simStateStep_length_le (b' := b') ctx req st hmsg htbl hv hr hd
          split_ifs at hres with hcon hij
          · simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hres
            rcases hres with rfl
            exact ⟨hinv', (encThresholdPartialSig_bound_of _ (signReqDecoder.decode req.2).1 rfl
              (by unfold thresholdPartialSignWord; exact zpowMod_lt (by omega) _ _)).trans
              (by omega), hstep false⟩
          · simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hres
            rcases hres with rfl; exact ⟨hinv', by simp, hstep true⟩
          · simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hres
            rcases hres with rfl
            exact ⟨hinv', (encThresholdPartialSig_bound_of _ (signReqDecoder.decode req.2).1 rfl
              (thresholdSimPartialWord_value_lt ctx.1.1.1 ctx.2.2.1 lk.1.2 lk.1.1.2
                (signReqDecoder.decode req.2).1 (by omega))).trans (by omega), hstep false⟩
      · rw [ite_eq_right hpar] at hsupp
        simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hsupp
        subst hsupp; dsimp only; exact ⟨hinv, by simp, Nat.le_add_right _ _⟩
  · rw [ite_eq_left (by simp [hN1])] at hsupp
    simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hsupp
    subst hsupp; dsimp only; exact ⟨hinv, by simp, Nat.le_add_right _ _⟩

private theorem computableInPolyTime_simOraclePrepare :
    ComputableInPolyTime
      (fun ctx : SimOracleCtx =>
        (ctx.1.2.1, encProd encThresholdRSAPublicKey (encList encThresholdKeyShare)
          (ctx.1.1.1, ctx.2.1.map fun c => ⟨c, findKeyShareVal ctx.2.2.1 c⟩)))
      encSimOracleCtx (encProd encUnary encBits) := by
  have hpk : ComputableInPolyTime (fun ctx : SimOracleCtx => ctx.1.1.1) encSimOracleCtx
      encThresholdRSAPublicKey := by fun_prop
  have hrawC : ComputableInPolyTime (fun ctx : SimOracleCtx => ctx.2.1) encSimOracleCtx
      encUnaryList := by fun_prop
  have hsh : ComputableInPolyTime (fun ctx : SimOracleCtx => ctx.2.2.1) encSimOracleCtx
      (encList encThresholdKeyShare) := by fun_prop
  have hcs : ComputableInPolyTime (fun ctx : SimOracleCtx =>
      ctx.2.1.map fun c => ⟨c, findKeyShareVal ctx.2.2.1 c⟩)
      encSimOracleCtx (encList encThresholdKeyShare) := by
    apply ComputableInPolyTime.mapWithInput hrawC
    exact encThresholdKeyShare_mk_polyTime (ComputableInPolyTime.snd _ _)
      (computableInPolyTime_findKeyShareVal (hsh.comp (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.snd _ _))
  exact (by fun_prop : ComputableInPolyTime (fun ctx : SimOracleCtx => ctx.1.2.1)
    encSimOracleCtx encUnary).prod (ComputableInPolyTime.encoding_comp (hpk.prod hcs))

private theorem isPPTOn_simOracle_run
    {forge : ℕ → List Bool → FunctionOracleComp Bool (List Bool × ThresholdRSASig)}
    (hforge : IsOraclePPT (encProd encBits encThresholdRSASig) forge) :
    IsPPTOn encSimOracleCtx
      (encProd (encProd encBits encThresholdRSASig) encSimOracleState)
      (fun ctx =>
        let forgeInput := encProd encThresholdRSAPublicKey (encList encThresholdKeyShare)
          (ctx.1.1.1, ctx.2.1.map fun c => ⟨c, findKeyShareVal ctx.2.2.1 c⟩)
        (OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
            (simThresholdHandler (fun k N => ProbComp.sampleModNat (k + (encNat N).length) N)
              ctx))
          (forge ctx.1.2.1 forgeInput)).run (false, [])) := by
  let prepare : SimOracleCtx → ℕ × List Bool := fun ctx =>
    (ctx.1.2.1, encProd encThresholdRSAPublicKey (encList encThresholdKeyShare)
      (ctx.1.1.1, ctx.2.1.map fun c => ⟨c, findKeyShareVal ctx.2.2.1 c⟩))
  have hprep : ComputableInPolyTime prepare encSimOracleCtx (encProd encUnary encBits) :=
    computableInPolyTime_simOraclePrepare
  let inv : SimOracleCtx → SimOracleState → Prop := fun ctx st =>
    st.2.length ≤ ctx.1.2.2 ∧
      ∀ ent ∈ st.2, ent.2.1.1 ≤ ctx.1.2.2 ∧ ent.2.1.2 < ctx.1.1.1.rsa.N ∧
        ent.2.2 < ctx.1.1.1.rsa.N
  let growth : SimOracleCtx → List Bool → ℕ := fun ctx w =>
    4 * w.length + 8 * ctx.1.2.2 + 6 * (encNat ctx.1.1.1.rsa.N).length +
      2 * ctx.1.1.1.parties + 16
  have hgrowth : ComputableInPolyTime (fun p : SimOracleCtx × List Bool => growth p.1 p.2)
      (encProd encSimOracleCtx encBits) encUnary := by
    have hw := ((ComputableInPolyTime.length encBool).comp
      ComputableInPolyTime.bitsToList).comp (ComputableInPolyTime.snd encSimOracleCtx encBits)
    have hq : ComputableInPolyTime (fun p : SimOracleCtx × List Bool => p.1.1.2.2)
        (encProd encSimOracleCtx encBits) encUnary := by fun_prop
    have hN : ComputableInPolyTime (fun p : SimOracleCtx × List Bool => p.1.1.1.1.rsa.N)
        (encProd encSimOracleCtx encBits) encNat := by fun_prop
    have hNl := (ComputableInPolyTime.encoding_length encNat).comp hN
    have hpar : ComputableInPolyTime (fun p : SimOracleCtx × List Bool => p.1.1.1.1.parties)
        (encProd encSimOracleCtx encBits) encUnary := by fun_prop
    unfold growth
    exact ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_add'
            (ComputableInPolyTime.unary_mul' (.const 4) hw)
            (ComputableInPolyTime.unary_mul' (.const 8) hq))
          (ComputableInPolyTime.unary_mul' (.const 6) hNl))
        (ComputableInPolyTime.unary_mul' (.const 2) hpar))
      (.const 16)
  apply hforge.run_interpret_preprocess_of_bounded_growth
    (operationEncoding := encBool)
    (prepare := prepare)
    (initial := fun _ => (false, ([] : List SimEntry)))
    (growth := growth)
    hprep isPPTOn_simThresholdHandler (ComputableInPolyTime.const (false, [])) inv
    (fun _ => by simp [inv]) hgrowth.polyBounded
  intro ctx req st hinv _ hsupp
  have hp := simThresholdHandler_preserve ctx req st hinv hsupp
  exact ⟨hp.1, hp.2.2⟩

private theorem computableInPolyTime_qBoundHelper {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {w : α → List Bool} (qC qD : ℕ)
    (hn : ComputableInPolyTime n enc encUnary) (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun a => qC * (n a + (w a).length + 2) ^ qD + 1) enc encUnary := by
  have hfl := ((ComputableInPolyTime.length encBool).comp ComputableInPolyTime.bitsToList).comp hw
  have hbase := ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_add' hn hfl) (.const 2)
  exact ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_mul' (.const qC) (computableInPolyTime_unaryPowConst hbase qD))
    (.const 1)

private theorem computableInPolyTime_validCoalition (parties threshold : ℕ) :
    ComputableInPolyTime (fun p : RSAInput × ThresholdCoalition =>
        !(p.2.indices.Nodup && p.2.indices.all (· < parties) &&
          p.2.indices.length < threshold))
      (encProd encRSAInput encThresholdCoalition) encBool := by
  let E1 := encProd encRSAInput encThresholdCoalition
  have hind : ComputableInPolyTime (fun p : RSAInput × ThresholdCoalition => p.2.indices) E1
      encUnaryList := by fun_prop
  have hnodup := ComputableInPolyTime.decide_nodup hind
  have hall : ComputableInPolyTime (fun p : RSAInput × ThresholdCoalition =>
      p.2.indices.all (· < parties)) E1 encBool :=
    ComputableInPolyTime.allWithInput hind
      (ComputableInPolyTime.unary_lt' (ComputableInPolyTime.snd _ _) (.const parties))
  have hlen : ComputableInPolyTime (fun p : RSAInput × ThresholdCoalition =>
      decide (p.2.indices.length < threshold)) E1 encBool :=
    ComputableInPolyTime.unary_lt' ((ComputableInPolyTime.length encUnary).comp hind)
      (.const threshold)
  exact ComputableInPolyTime.bool_not.comp
    (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hnodup hall) hlen)

private theorem computableInPolyTime_reductionSimShares (parties threshold : ℕ) :
    ComputableInPolyTime (fun p : (RSAInput × ThresholdCoalition) × List ℕ =>
        ((padCoalition parties (threshold - 1) p.1.2.indices).zip p.2).map fun q =>
          (⟨q.1, (q.2 : ℤ)⟩ : ThresholdKeyShare))
      (encProd (encProd encRSAInput encThresholdCoalition) (encList encNat))
      (encList encThresholdKeyShare) := by
  let E2 := encProd (encProd encRSAInput encThresholdCoalition) (encList encNat)
  have hC' : ComputableInPolyTime (fun p : (RSAInput × ThresholdCoalition) × List ℕ =>
      padCoalition parties (threshold - 1) p.1.2.indices) E2 encUnaryList :=
    (computableInPolyTime_padCoalition parties (threshold - 1)).comp (by fun_prop)
  have hzip := (ComputableInPolyTime.zip encUnary encNat).comp
    (hC'.prod (by fun_prop : ComputableInPolyTime (fun p : _ => p.2) E2 (encList encNat)))
  apply ComputableInPolyTime.mapWithInput hzip
  exact encThresholdKeyShare_mk_polyTime (ComputableInPolyTime.snd _ _).fst'
    (ComputableInPolyTime.intBin_natCast.comp (ComputableInPolyTime.snd _ _).snd')

private theorem computableInPolyTime_reductionQBound (parties threshold qC qD : ℕ) :
    ComputableInPolyTime (fun p : (RSAInput × ThresholdCoalition) × List ℕ =>
        qC * (p.1.1.secParam + (encProd encThresholdRSAPublicKey (encList encThresholdKeyShare)
          (⟨p.1.1.publicKey, parties, threshold⟩,
            p.1.2.indices.map fun c =>
              ⟨c, findKeyShareVal (((padCoalition parties (threshold - 1)
                p.1.2.indices).zip p.2).map fun q => ⟨q.1, (q.2 : ℤ)⟩) c⟩)).length + 2) ^
          qD + 1)
      (encProd (encProd encRSAInput encThresholdCoalition) (encList encNat)) encUnary := by
  let E2 := encProd (encProd encRSAInput encThresholdCoalition) (encList encNat)
  have hpk : ComputableInPolyTime (fun x : RSAInput =>
      (⟨x.publicKey, parties, threshold⟩ : ThresholdRSAPublicKey))
      encRSAInput encThresholdRSAPublicKey :=
    encThresholdRSAPublicKey_mk_polyTime (by fun_prop) (.const parties) (.const threshold)
  have hcorrSh : ComputableInPolyTime (fun p : (RSAInput × ThresholdCoalition) × List ℕ =>
      p.1.2.indices.map fun c =>
        ⟨c, findKeyShareVal (((padCoalition parties (threshold - 1) p.1.2.indices).zip p.2).map
          fun q => ⟨q.1, (q.2 : ℤ)⟩) c⟩) E2 (encList encThresholdKeyShare) := by
    apply ComputableInPolyTime.mapWithInput (by fun_prop : ComputableInPolyTime
      (fun p => p.1.2.indices) E2 encUnaryList)
    exact encThresholdKeyShare_mk_polyTime (ComputableInPolyTime.snd _ _)
      (computableInPolyTime_findKeyShareVal
        ((computableInPolyTime_reductionSimShares parties threshold).comp
          (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.snd _ _))
  have hforgeIn := ComputableInPolyTime.encoding_comp ((hpk.comp (by fun_prop :
    ComputableInPolyTime (fun p : (RSAInput × ThresholdCoalition) × List ℕ => p.1.1) E2
      encRSAInput)).prod hcorrSh)
  exact computableInPolyTime_qBoundHelper qC qD
    (by fun_prop : ComputableInPolyTime (fun p : (RSAInput × ThresholdCoalition) × List ℕ =>
      p.1.1.secParam) E2 encUnary) hforgeIn

private theorem computableInPolyTime_reductionCtx (parties threshold qC qD : ℕ) :
    ComputableInPolyTime (fun q : ((RSAInput × ThresholdCoalition) × List ℕ) × ℕ =>
        ((((⟨q.1.1.1.publicKey, parties, threshold⟩, (q.1.1.1.challenge : ℕ)),
          (q.1.1.1.secParam, qC * (q.1.1.1.secParam + (encProd encThresholdRSAPublicKey
            (encList encThresholdKeyShare) (⟨q.1.1.1.publicKey, parties, threshold⟩,
              q.1.1.2.indices.map fun c =>
                ⟨c, findKeyShareVal (((padCoalition parties (threshold - 1)
                  q.1.1.2.indices).zip q.1.2).map fun p => ⟨p.1, (p.2 : ℤ)⟩) c⟩)).length + 2) ^
              qD + 1)),
          (q.1.1.2.indices, ((padCoalition parties (threshold - 1) q.1.1.2.indices).zip q.1.2).map
            fun p => ⟨p.1, (p.2 : ℤ)⟩, q.2)) : SimOracleCtx))
      (encProd (encProd (encProd encRSAInput encThresholdCoalition) (encList encNat)) encUnary)
      encSimOracleCtx := by
  let E2 := encProd (encProd encRSAInput encThresholdCoalition) (encList encNat)
  let E3 := encProd E2 encUnary
  have hpk : ComputableInPolyTime (fun x : RSAInput =>
      (⟨x.publicKey, parties, threshold⟩ : ThresholdRSAPublicKey))
      encRSAInput encThresholdRSAPublicKey :=
    encThresholdRSAPublicKey_mk_polyTime (by fun_prop) (.const parties) (.const threshold)
  have hrsa : ComputableInPolyTime (fun q : ((RSAInput × ThresholdCoalition) × List ℕ) × ℕ =>
      q.1.1.1) E3 encRSAInput := by fun_prop
  have hq1 : ComputableInPolyTime (fun q : ((RSAInput × ThresholdCoalition) × List ℕ) × ℕ =>
      q.1) E3 E2 := by fun_prop
  have hch : ComputableInPolyTime (fun q : ((RSAInput × ThresholdCoalition) × List ℕ) × ℕ =>
      (q.1.1.1.challenge : ℕ)) E3 encNat := by fun_prop
  have hn3 : ComputableInPolyTime (fun q : ((RSAInput × ThresholdCoalition) × List ℕ) × ℕ =>
      q.1.1.1.secParam) E3 encUnary := by fun_prop
  have hrawC3 : ComputableInPolyTime (fun q : ((RSAInput × ThresholdCoalition) × List ℕ) × ℕ =>
      q.1.1.2.indices) E3 encUnaryList := by fun_prop
  have hj3 : ComputableInPolyTime (fun q : ((RSAInput × ThresholdCoalition) × List ℕ) × ℕ =>
      q.2) E3 encUnary := by fun_prop
  exact (((hpk.comp hrsa).prod hch).prod
      (hn3.prod ((computableInPolyTime_reductionQBound parties threshold qC qD).comp hq1))).prod
    (hrawC3.prod (((computableInPolyTime_reductionSimShares parties threshold).comp hq1).prod hj3))

private theorem computableInPolyTime_reductionExtract (parties threshold : ℕ) :
    let E4 := encProd (encProd (encProd (encProd encRSAInput encThresholdCoalition)
      (encList encNat)) encUnary) (encProd (encProd encBits encThresholdRSASig) encSimOracleState)
    ComputableInPolyTime
      (fun p : ((((RSAInput × ThresholdCoalition) × List ℕ) × ℕ) ×
          ((List Bool × ThresholdRSASig) × SimOracleState)) ×
          (((ℕ × ℕ) × ℕ) × List SimEntry) =>
        let rsaPk := p.1.1.1.1.1.publicKey
        if thresholdVerifyWord ⟨rsaPk, parties, threshold⟩ p.2.1.2 p.1.2.1.2 &&
            p.2.1.1.1 == p.1.1.2 then
          p.1.2.1.2.value * BinaryGcd.modInv p.2.1.1.2 rsaPk.N % rsaPk.N
        else 0)
      (encProd E4 (encProd (encProd (encProd encUnary encNat) encNat) (encList encSimEntry)))
      encNat := by
  intro E4
  let E5 := encProd E4 (encProd (encProd (encProd encUnary encNat) encNat) (encList encSimEntry))
  have hN5 : ComputableInPolyTime (fun p : _ × (((ℕ × ℕ) × ℕ) × List SimEntry) =>
      p.1.1.1.1.1.publicKey.N) E5 encNat := by fun_prop
  have hpk5 := encThresholdRSAPublicKey_mk_polyTime
    (by fun_prop : ComputableInPolyTime (fun p : _ × (((ℕ × ℕ) × ℕ) × List SimEntry) =>
      p.1.1.1.1.1.publicKey) E5 encRSAPublicKey)
    (.const parties) (.const threshold)
  have hver := computableInPolyTime_thresholdVerifyWord.comp
    (hpk5.prod ((by fun_prop : ComputableInPolyTime (fun p : _ ×
      (((ℕ × ℕ) × ℕ) × List SimEntry) => p.2.1.2) E5 encNat).prod
      (by fun_prop : ComputableInPolyTime (fun p : _ × (((ℕ × ℕ) × ℕ) × List SimEntry) =>
        p.1.2.1.2) E5 encThresholdRSASig)))
  have hcond := ComputableInPolyTime.bool_and' hver
    (ComputableInPolyTime.beq (by fun_prop : ComputableInPolyTime
      (fun p : _ × (((ℕ × ℕ) × ℕ) × List SimEntry) => p.2.1.1.1) E5 encUnary)
      (by fun_prop : ComputableInPolyTime
        (fun p : _ × (((ℕ × ℕ) × ℕ) × List SimEntry) => p.1.1.2) E5 encUnary))
  have hextr := ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_mul'
    (by fun_prop : ComputableInPolyTime (fun p : _ × (((ℕ × ℕ) × ℕ) × List SimEntry) =>
      p.1.2.1.2.value) E5 encNat)
    (ComputableInPolyTime.binary_modInv' (by fun_prop : ComputableInPolyTime
      (fun p : _ × (((ℕ × ℕ) × ℕ) × List SimEntry) => p.2.1.1.2) E5 encNat) hN5)) hN5
  exact ComputableInPolyTime.ite hcond hextr (.const 0)

private theorem isPPTOn_reductionPost (parties threshold qC qD : ℕ) :
    IsPPTOn
      (encProd (encProd (encProd (encProd encRSAInput encThresholdCoalition) (encList encNat))
        encUnary) (encProd (encProd encBits encThresholdRSASig) encSimOracleState))
      encNat
      (fun r =>
        if r.2.2.1 then return 0
        else do
          let (((idx, rStar), dStar), _) ← simHashLookup
            (fun k N => ProbComp.sampleModNat (k + (encNat N).length) N)
            r.1.1.1.1.secParam r.1.1.1.1.publicKey.N r.1.1.1.1.publicKey.e
            r.1.1.1.1.challenge.val
            (qC * (r.1.1.1.1.secParam + (encProd encThresholdRSAPublicKey
              (encList encThresholdKeyShare) (⟨r.1.1.1.1.publicKey, parties, threshold⟩,
                r.1.1.1.2.indices.map fun c =>
                  ⟨c, findKeyShareVal (((padCoalition parties (threshold - 1)
                    r.1.1.1.2.indices).zip r.1.1.2).map fun p => ⟨p.1, (p.2 : ℤ)⟩) c⟩)).length +
              2) ^ qD + 1)
            r.1.2 r.2.1.1 r.2.2.2
          if thresholdVerifyWord ⟨r.1.1.1.1.publicKey, parties, threshold⟩ dStar r.2.1.2 &&
              idx == r.1.2 then
            return r.2.1.2.value * BinaryGcd.modInv rStar r.1.1.1.1.publicKey.N %
              r.1.1.1.1.publicKey.N
          else return 0) := by
  let E2 := encProd (encProd encRSAInput encThresholdCoalition) (encList encNat)
  let E4 := encProd (encProd E2 encUnary)
    (encProd (encProd encBits encThresholdRSASig) encSimOracleState)
  have hn4 : ComputableInPolyTime (fun r : (((RSAInput × ThresholdCoalition) × List ℕ) × ℕ) ×
      ((List Bool × ThresholdRSASig) × SimOracleState) => r.1.1.1.1.secParam) E4 encUnary := by
    fun_prop
  have hN4 : ComputableInPolyTime (fun r : (((RSAInput × ThresholdCoalition) × List ℕ) × ℕ) ×
      ((List Bool × ThresholdRSASig) × SimOracleState) => r.1.1.1.1.publicKey.N) E4 encNat := by
    fun_prop
  have he4 : ComputableInPolyTime (fun r : (((RSAInput × ThresholdCoalition) × List ℕ) × ℕ) ×
      ((List Bool × ThresholdRSASig) × SimOracleState) => r.1.1.1.1.publicKey.e) E4 encNat := by
    fun_prop
  have hy4 : ComputableInPolyTime (fun r : (((RSAInput × ThresholdCoalition) × List ℕ) × ℕ) ×
      ((List Bool × ThresholdRSASig) × SimOracleState) => (r.1.1.1.1.challenge : ℕ)) E4
      encNat := by fun_prop
  have hr12 : ComputableInPolyTime (fun r : (((RSAInput × ThresholdCoalition) × List ℕ) × ℕ) ×
      ((List Bool × ThresholdRSASig) × SimOracleState) => r.1.1) E4 E2 := by fun_prop
  have hj4 : ComputableInPolyTime (fun r : (((RSAInput × ThresholdCoalition) × List ℕ) × ℕ) ×
      ((List Bool × ThresholdRSASig) × SimOracleState) => r.1.2) E4 encUnary := by fun_prop
  have hmsg4 : ComputableInPolyTime (fun r : (((RSAInput × ThresholdCoalition) × List ℕ) × ℕ) ×
      ((List Bool × ThresholdRSASig) × SimOracleState) => r.2.1.1) E4 encBits := by fun_prop
  have htbl4 : ComputableInPolyTime (fun r : (((RSAInput × ThresholdCoalition) × List ℕ) × ℕ) ×
      ((List Bool × ThresholdRSASig) × SimOracleState) => r.2.2.2) E4
      (encList encSimEntry) := by fun_prop
  have hlook := isPPTOn_simHashLookup hn4 hN4 he4 hy4
    ((computableInPolyTime_reductionQBound parties threshold qC qD).comp hr12) hj4 hmsg4 htbl4
  have hfinal := hlook.map_with (right := encNat) (f := fun r lk =>
      let rsaPk := r.1.1.1.1.publicKey
      if thresholdVerifyWord ⟨rsaPk, parties, threshold⟩ lk.1.2 r.2.1.2 && lk.1.1.1 == r.1.2 then
        r.2.1.2.value * BinaryGcd.modInv lk.1.1.2 rsaPk.N % rsaPk.N
      else 0) (computableInPolyTime_reductionExtract parties threshold)
  refine IsPPTOn.cond (by fun_prop : ComputableInPolyTime (fun r => r.2.2.1) E4 encBool)
    (ComputableInPolyTime.const 0).isPPTOn (hfinal.congr fun a => congrArg ProbComp.eval (by
      rw [← bind_pure_comp]; congr 1; funext lk; rcases lk with ⟨⟨⟨idx, rStar⟩, dStar⟩, tbl⟩
      dsimp only; split_ifs <;> rfl))

private theorem thresholdRSAToUnitRSA_eq_main (parties threshold qC qD : ℕ)
    (A : ThresholdForger) (x : RSAInput) :
    let pk : ThresholdRSAPublicKey := ⟨x.publicKey, parties, threshold⟩
    ProbComp.eval (if decide (x.publicKey.N ≤ 1) = true then pure 0
      else do
        let rawC ← A.corrupt x.secParam pk
        if !(rawC.indices.Nodup && rawC.indices.all (· < parties) &&
            rawC.indices.length < threshold) then return 0
        else
          let C' := padCoalition parties (threshold - 1) rawC.indices
          let rawShares ← sampleModNatList (x.secParam + (encNat (x.publicKey.N / 4)).length)
            (x.publicKey.N / 4) (threshold - 1)
          let simShares : List ThresholdKeyShare :=
            (C'.zip rawShares).map fun p => ⟨p.1, (p.2 : ℤ)⟩
          let corruptedShares : List ThresholdKeyShare :=
            rawC.indices.map fun c => ⟨c, findKeyShareVal simShares c⟩
          let qBound := qC * (x.secParam + (encProd encThresholdRSAPublicKey
            (encList encThresholdKeyShare) (pk, corruptedShares)).length + 2) ^ qD + 1
          let jStar ← ProbComp.sampleDyadicIndex qBound
          let ctx : SimOracleCtx :=
            (((pk, x.challenge.val), (x.secParam, qBound)), (rawC.indices, simShares, jStar))
          let ((msgStar, sigStar), (aborted, tbl)) ← (OracleComp.interpret
            (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
              (simThresholdHandler (fun k N => ProbComp.sampleModNat (k + (encNat N).length) N)
                ctx))
            (A.forge x.secParam (encProd encThresholdRSAPublicKey (encList encThresholdKeyShare)
              (pk, corruptedShares)))).run (false, [])
          if aborted then return 0
          else do
            let (((idx, rStar), dStar), _) ← simHashLookup
              (fun k N => ProbComp.sampleModNat (k + (encNat N).length) N)
              x.secParam x.publicKey.N x.publicKey.e x.challenge.val qBound jStar msgStar tbl
            if thresholdVerifyWord pk dStar sigStar && idx == jStar then
              return sigStar.value * BinaryGcd.modInv rStar x.publicKey.N % x.publicKey.N
            else return 0) =
      ProbComp.eval ((fun a : Fin x.publicKey.N => (a : ℕ)) <$>
        thresholdRSAToUnitRSA parties threshold qC qD A x.secParam x.publicKey x.challenge) := by
  apply congrArg ProbComp.eval; unfold thresholdRSAToUnitRSA; dsimp only
  cases hle : decide (x.publicKey.N ≤ 1)
  · have hle' : ¬ x.publicKey.N ≤ 1 := by simpa using hle
    simp only [hle', Bool.false_eq_true, ↓reduceIte, map_bind]; congr 1; funext rawC
    by_cases hval : rawC.indices.Nodup ∧ (∀ x ∈ rawC.indices, x < parties) ∧
        rawC.indices.length < threshold
    · have hcond : (!(rawC.indices.Nodup && rawC.indices.all (· < parties) &&
          rawC.indices.length < threshold)) = false := by
        rw [Bool.not_eq_false', Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true]
        simp only [decide_eq_true_eq]; exact ⟨⟨hval.1, hval.2.1⟩, hval.2.2⟩
      simp only [hcond, Bool.false_eq_true, ↓reduceIte, map_bind]
      congr 1; funext rs; congr 1; funext js; congr 1; funext simOut
      cases simOut.2.1
      · simp only [Bool.false_eq_true, ↓reduceIte, map_bind]; congr 1; funext lk
        split_ifs <;> simp
      · simp
    · have hcond : (!(rawC.indices.Nodup && rawC.indices.all (· < parties) &&
          rawC.indices.length < threshold)) = true := by
        rw [Bool.not_eq_true']
        cases hb : rawC.indices.Nodup && rawC.indices.all (· < parties) &&
            rawC.indices.length < threshold
        · rfl
        · exfalso; rw [Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true] at hb
          simp only [decide_eq_true_eq] at hb; exact hval ⟨hb.1.1, hb.1.2, hb.2⟩
      simp [hcond]
  · simp [show x.publicKey.N ≤ 1 by simpa using hle]

/-- `thresholdRSAToUnitRSA` is a uniform strict PPT `RSAInverter` whenever `A` is PPT. -/
theorem isPPT_thresholdRSAToUnitRSA (parties threshold qC qD : ℕ)
    {A : ThresholdForger} (hA : A.IsPPT) :
    (thresholdRSAToUnitRSA parties threshold qC qD A).IsPPT := by
  have hxN : ComputableInPolyTime (fun x : RSAInput => x.publicKey.N) encRSAInput encNat := by
    fun_prop
  have hxN1 : ComputableInPolyTime (fun x : RSAInput => decide (x.publicKey.N ≤ 1))
      encRSAInput encBool := ComputableInPolyTime.binary_le' hxN (.const 1)
  have hpk : ComputableInPolyTime (fun x : RSAInput =>
      (⟨x.publicKey, parties, threshold⟩ : ThresholdRSAPublicKey))
      encRSAInput encThresholdRSAPublicKey :=
    encThresholdRSAPublicKey_mk_polyTime (by fun_prop) (.const parties) (.const threshold)
  have hcorr : IsPPTOn encRSAInput encThresholdCoalition
      (fun x : RSAInput => A.corrupt x.secParam ⟨x.publicKey, parties, threshold⟩) :=
    hA.1.preprocess ((by fun_prop : ComputableInPolyTime (fun x => x.secParam)
      encRSAInput encUnary).prod hpk)
  let E1 := encProd encRSAInput encThresholdCoalition
  have hN4 : ComputableInPolyTime (fun p : RSAInput × ThresholdCoalition => p.1.publicKey.N / 4)
      E1 encNat := ComputableInPolyTime.binary_div' (by fun_prop) (.const 4)
  have hw4 : ComputableInPolyTime (fun p : RSAInput × ThresholdCoalition =>
      p.1.secParam + (encNat (p.1.publicKey.N / 4)).length) E1 encUnary :=
    ComputableInPolyTime.unary_add' (by fun_prop)
      ((ComputableInPolyTime.encoding_length encNat).comp hN4)
  unfold RSAInverter.IsPPT
  refine IsPPTOn.congr ?_ fun x => thresholdRSAToUnitRSA_eq_main parties threshold qC qD A x
  refine IsPPTOn.cond hxN1 (ComputableInPolyTime.const 0).isPPTOn ?_
  refine hcorr.bind_with ?_
  refine IsPPTOn.cond (computableInPolyTime_validCoalition parties threshold)
    (ComputableInPolyTime.const 0).isPPTOn ?_
  refine (isPPTOn_sampleModNatList hw4 hN4 (threshold - 1)).bind_with ?_
  refine (isPPTOn_sampleDyadicIndex
    (computableInPolyTime_reductionQBound parties threshold qC qD)).bind_with ?_
  refine ((isPPTOn_simOracle_run hA.2).preprocess
    (computableInPolyTime_reductionCtx parties threshold qC qD)).bind_with ?_
  exact isPPTOn_reductionPost parties threshold qC qD

/-! ### 6. Hybrid reductions and asymptotic security theorems -/

private theorem encRSAPublicKey_length_ge (rsa : RSAPublicKey) :
    2 * (encNat rsa.N).length + 1 + (encNat rsa.e).length ≤ (encRSAPublicKey rsa).length := by
  enc_len [encRSAPublicKey_apply, encRSAPublicKeyFields]

private theorem forgeInput_length_le (pk : ThresholdRSAPublicKey) (l : List ThresholdKeyShare)
    (keyBound parties threshold : ℕ)
    (hkey : (encRSAPublicKey pk.rsa).length ≤ keyBound)
    (hpar : pk.parties = parties) (hthr : pk.threshold = threshold)
    (hlen : l.length ≤ threshold)
    (hmem : ∀ s ∈ l, s.index < parties ∧ 0 ≤ s.share ∧ s.share.natAbs ≤ pk.rsa.N) :
    (encProd encThresholdRSAPublicKey (encList encThresholdKeyShare) (pk, l)).length ≤
      2 * (2 * keyBound + 2 * parties + threshold + 6) +
        threshold * (4 * parties + 2 * keyBound + 8) + 8 := by
  have hN_len : (encNat pk.rsa.N).length ≤ keyBound :=
    le_trans (by omega) ((encRSAPublicKey_length_ge pk.rsa).trans hkey)
  have hlist : (encList encThresholdKeyShare l).length ≤
      l.length * (4 * parties + 2 * keyBound + 8) := by
    induction l with
    | nil => simp [Encoding.encList_nil]
    | cons a t ih =>
      simp only [Encoding.encList_cons, List.length_cons, List.length_append]
      have ha := hmem a (by simp)
      have ha_nat : a.share.natAbs.bits.length ≤ keyBound :=
        (length_encNat_mono ha.2.2).trans hN_len
      have h_item : (encThresholdKeyShare a).length ≤ 2 * parties + keyBound + 2 := by
        enc_len [encThresholdKeyShare_apply, encThresholdKeyShareFields, encIntBin_apply]
      have ha_len : (Encoding.delimit (encThresholdKeyShare a)).length ≤
          4 * parties + 2 * keyBound + 8 := by
        rw [Encoding.length_delimit]; omega
      have iht := ih (by simp only [List.length_cons] at hlen; omega)
        (fun s hs => hmem s (by simp [hs]))
      calc (Encoding.delimit (encThresholdKeyShare a)).length +
            (encList encThresholdKeyShare t).length
          ≤ (4 * parties + 2 * keyBound + 8) + t.length * (4 * parties + 2 * keyBound + 8) :=
            Nat.add_le_add ha_len iht
        _ = (t.length + 1) * (4 * parties + 2 * keyBound + 8) := by ring
  have hl_mul : l.length * (4 * parties + 2 * keyBound + 8) ≤
      threshold * (4 * parties + 2 * keyBound + 8) := Nat.mul_le_mul_right _ hlen
  enc_len [encThresholdRSAPublicKey_apply, encThresholdRSAPublicKeyFields]

private theorem pmf_map_true_le_of_closeTo {α : Type} {μ ν : PMF α} {ε : ℝ≥0∞}
    (h : CloseTo μ ν ε) (f : α → Bool) :
    (PMF.map f μ) true ≤ (PMF.map f ν) true + ε := by
  have hadv : ((Game.advantage (PMF.map f μ) (PMF.map f ν) : ℝ≥0) : ℝ≥0∞) ≤ ε :=
    Game.coe_advantage_map_le_of_closeTo h f
  have hnn : Game.succProbability (PMF.map f μ) ≤
      Game.succProbability (PMF.map f ν) + Game.advantage (PMF.map f μ) (PMF.map f ν) := by
    rw [← NNReal.coe_le_coe, NNReal.coe_add]
    have hdist : ((Game.advantage (PMF.map f μ) (PMF.map f ν) : ℝ≥0) : ℝ) =
        dist (Game.succProbability (PMF.map f μ) : ℝ) (Game.succProbability (PMF.map f ν)) := rfl
    rw [hdist, Real.dist_eq]
    linarith [le_abs_self
      ((Game.succProbability (PMF.map f μ) : ℝ) - Game.succProbability (PMF.map f ν))]
  calc (PMF.map f μ) true = ((Game.succProbability (PMF.map f μ) : ℝ≥0∞)) :=
        (Game.coe_succProbability_ennreal _).symm
    _ ≤ ((Game.succProbability (PMF.map f ν) : ℝ≥0∞)) +
        ((Game.advantage (PMF.map f μ) (PMF.map f ν) : ℝ≥0) : ℝ≥0∞) := by
        exact_mod_cast hnn
    _ ≤ (PMF.map f ν) true + ε := by
        rw [Game.coe_succProbability_ennreal]
        exact add_le_add le_rfl hadv

private theorem closeTo_sampleModNat_units {p q n : ℕ} [NeZero (p * q)]
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q)
    (hps : n ≤ p.size) (hqs : n ≤ q.size) :
    CloseTo (ProbComp.eval (ProbComp.sampleModNat (n + (encNat (p * q)).length) (p * q)))
      ((PMF.uniformOfFintype (ZMod (p * q))ˣ).map
        fun u : (ZMod (p * q))ˣ => (u : ZMod (p * q)).val)
      ((5 : ℝ≥0∞) / 2 ^ n) := by
  classical
  have hcoe : ((((5 : ℝ≥0) / (2 : ℝ≥0) ^ n : ℝ≥0) : ℝ≥0∞)) = (5 : ℝ≥0∞) / 2 ^ n := by
    rw [ENNReal.coe_div (pow_ne_zero n (by norm_num))]
    simp
  rw [← hcoe]
  refine Game.closeTo_of_advantage_decide_le fun E => ?_
  have hmap : PMF.map (fun a => decide (a ∈ E))
      ((PMF.uniformOfFintype (ZMod (p * q))ˣ).map
        fun u : (ZMod (p * q))ˣ => (u : ZMod (p * q)).val) =
      (PMF.uniformOfFintype (ZMod (p * q))ˣ).bind
        fun u => PMF.pure (decide ((u : ZMod (p * q)).val ∈ E)) := by
    rw [PMF.map_comp, ← PMF.bind_pure_comp]
    rfl
  rw [← PMF.bind_pure_comp, hmap]
  exact Game.advantage_sampleModNat_units_le hp hq hpq hps hqs
    fun a => PMF.pure (decide (a ∈ E))

private theorem probOracleComp_runWith_sumInl_bind {Operation α β σ : Type}
    {spec : Operation → Type}
    (h : (q : Operation) → σ → PMF (spec q × σ)) (m : ℕ)
    (cont : Fin (m + 1) → ProbOracleComp spec α) (s : σ) (k : α × σ → PMF β) :
    (ProbOracleComp.runWith h (OracleComp.query (Sum.inl m) >>= cont) s).bind k =
      (ProbComp.unifOracle m).bind fun a => (ProbOracleComp.runWith h (cont a) s).bind k := by
  rw [ProbOracleComp.runWith_bind]
  simp only [ProbOracleComp.runWith, OracleComp.runWith_query, pmf_norm]

private theorem probOracleComp_runWith_sumInr_bind {Operation α β σ : Type}
    {spec : Operation → Type}
    (h : (q : Operation) → σ → PMF (spec q × σ)) (req : Operation)
    (cont : spec req → ProbOracleComp spec α) (s : σ) (k : α × σ → PMF β) :
    (ProbOracleComp.runWith h (OracleComp.query (Sum.inr req) >>= cont) s).bind k =
      (h req s).bind fun x => (ProbOracleComp.runWith h (cont x.1) x.2).bind k := by
  rw [ProbOracleComp.runWith_bind]
  simp only [ProbOracleComp.runWith, OracleComp.runWith_query, PMF.bind_bind]

private theorem probOracleComp_runWith_invariant {Operation α σ : Type} {spec : Operation → Type}
    (h : (q : Operation) → σ → PMF (spec q × σ)) (Inv : ℕ → σ → Prop)
    (hmono : ∀ r s, Inv (r + 1) s → Inv r s)
    (hstep : ∀ rem req s, Inv (rem + 1) s →
      ∀ ans s', (ans, s') ∈ (h req s).support → Inv rem s') :
    ∀ {program : ProbOracleComp spec α} {rem : ℕ}, program.IsQueryBounded rem →
      ∀ {s : σ}, Inv rem s →
        ∀ a s', (a, s') ∈ (ProbOracleComp.runWith h program s).support → Inv 0 s' := by
  have hmono_le : ∀ r r' s, r ≤ r' → Inv r' s → Inv r s := by
    intro r r' s hle hr
    induction hle with
    | refl => exact hr
    | step _ ih => exact ih (hmono _ _ hr)
  intro program rem hbound
  induction hbound with
  | pure a m =>
    intro s hs a' s' hmem
    simp only [ProbOracleComp.runWith_pure, PMF.support_pure, Set.mem_singleton_iff,
      Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, rfl⟩
    exact hmono_le 0 m s' (Nat.zero_le m) hs
  | liftBind q cont rem _ ih =>
    intro s hs a' s' hmem
    rcases q with m | req
    · have hmem' : (a', s') ∈ ((ProbOracleComp.runWith h
          (OracleComp.query (Sum.inl m) >>= cont) s).bind PMF.pure).support := by
        simpa [PMF.bind_pure] using hmem
      rw [probOracleComp_runWith_sumInl_bind, PMF.support_bind] at hmem'
      rcases Set.mem_iUnion₂.mp hmem' with ⟨a0, _, hsub⟩
      simp only [PMF.bind_pure] at hsub
      exact ih a0 hs a' s' hsub
    · have hmem' : (a', s') ∈ ((ProbOracleComp.runWith h
          (OracleComp.query (Sum.inr req) >>= cont) s).bind PMF.pure).support := by
        simpa [PMF.bind_pure] using hmem
      rw [probOracleComp_runWith_sumInr_bind, PMF.support_bind] at hmem'
      rcases Set.mem_iUnion₂.mp hmem' with ⟨⟨ans, s1⟩, hsupp, hsub⟩
      simp only [PMF.bind_pure] at hsub
      exact ih ans (hstep rem req s hs ans s1 hsupp) a' s' hsub

private theorem probOracleComp_runWith_bad_const {Operation α β σ : Type} {spec : Operation → Type}
    (h : (q : Operation) → σ → PMF (spec q × σ)) (bad : σ → Bool)
    (hpres : ∀ req s, bad s = true → ∀ x ∈ (h req s).support, bad x.2 = true)
    {k : α × σ → PMF β} {err : PMF β}
    (hk : ∀ a s', bad s' = true → k (a, s') = err) :
    ∀ {program : ProbOracleComp spec α} {rem : ℕ}, program.IsQueryBounded rem →
      ∀ {s : σ}, bad s = true → (ProbOracleComp.runWith h program s).bind k = err := by
  intro program rem hbound
  induction hbound with
  | pure a m =>
    intro s hs
    simp only [ProbOracleComp.runWith_pure, PMF.pure_bind]
    exact hk a s hs
  | liftBind q cont rem _ ih =>
    intro s hs
    rcases q with m | req
    · rw [probOracleComp_runWith_sumInl_bind]
      refine (PMF.bind_congr_on_support _ _ _ fun a _ => ih a hs).trans (PMF.bind_const _ _)
    · rw [probOracleComp_runWith_sumInr_bind]
      refine (PMF.bind_congr_on_support _ _ _ fun x hx => ih x.1 (hpres req s hs x hx)).trans
        (PMF.bind_const _ _)

private theorem probOracleComp_runWith_bisim_bind {Operation α β σ₁ σ₂ : Type}
    {spec : Operation → Type}
    (h₁ : (q : Operation) → σ₁ → PMF (spec q × σ₁))
    (h₂ : (q : Operation) → σ₂ → PMF (spec q × σ₂))
    (R : ℕ → σ₁ → σ₂ → Prop)
    (hmono : ∀ r s₁ s₂, R (r + 1) s₁ s₂ → R r s₁ s₂)
    (bad₁ : σ₁ → Bool) (bad₂ : σ₂ → Bool)
    (hbad_eq : ∀ rem s₁ s₂, R rem s₁ s₂ → bad₁ s₁ = bad₂ s₂)
    (hbad₁_pres : ∀ req s₁, bad₁ s₁ = true → ∀ x ∈ (h₁ req s₁).support, bad₁ x.2 = true)
    (hbad₂_pres : ∀ req s₂, bad₂ s₂ = true → ∀ x ∈ (h₂ req s₂).support, bad₂ x.2 = true)
    (hstep : ∀ rem req s₁ s₂, R (rem + 1) s₁ s₂ → bad₁ s₁ = false → bad₂ s₂ = false →
      ∃ (μ : PMF ((spec req × σ₁) × (spec req × σ₂))),
        PMF.map Prod.fst μ = h₁ req s₁ ∧
        PMF.map Prod.snd μ = h₂ req s₂ ∧
        ∀ x ∈ μ.support, R rem x.1.2 x.2.2 ∧ (bad₁ x.1.2 = false → x.1.1 = x.2.1))
    {k₁ : α × σ₁ → PMF β} {k₂ : α × σ₂ → PMF β} {err : PMF β}
    (hk₁_bad : ∀ a s₁', bad₁ s₁' = true → k₁ (a, s₁') = err)
    (hk₂_bad : ∀ a s₂', bad₂ s₂' = true → k₂ (a, s₂') = err)
    (hk_eq : ∀ a s₁' s₂', R 0 s₁' s₂' → bad₁ s₁' = false → bad₂ s₂' = false →
      k₁ (a, s₁') = k₂ (a, s₂')) :
    ∀ {program : ProbOracleComp spec α} {rem : ℕ}, program.IsQueryBounded rem →
      ∀ {s₁ : σ₁} {s₂ : σ₂}, R rem s₁ s₂ →
        (ProbOracleComp.runWith h₁ program s₁).bind k₁ =
          (ProbOracleComp.runWith h₂ program s₂).bind k₂ := by
  have hmono_le : ∀ r r' s₁ s₂, r ≤ r' → R r' s₁ s₂ → R r s₁ s₂ := fun r r' s₁ s₂ hle hr => by
    induction hle with
    | refl => exact hr
    | step _ ih => exact ih (hmono _ _ _ hr)
  intro program rem hbound
  induction hbound with
  | pure a m =>
    intro s₁ s₂ hs
    have h0 := hmono_le 0 m s₁ s₂ (Nat.zero_le m) hs
    simp only [ProbOracleComp.runWith_pure, PMF.pure_bind]
    cases hb1 : bad₁ s₁
    · exact hk_eq a s₁ s₂ h0 hb1 (by rw [← hbad_eq 0 s₁ s₂ h0, hb1])
    · rw [hk₁_bad a s₁ hb1, hk₂_bad a s₂ (by rw [← hbad_eq 0 s₁ s₂ h0, hb1])]
  | liftBind q cont rem hsub ih =>
    intro s₁ s₂ hs
    rcases q with m | req
    · rw [probOracleComp_runWith_sumInl_bind, probOracleComp_runWith_sumInl_bind]
      exact PMF.bind_congr_on_support _ _ _ fun a _ => ih a hs
    · cases hb1 : bad₁ s₁
      · have hb2 : bad₂ s₂ = false := by rw [← hbad_eq (rem + 1) s₁ s₂ hs, hb1]
        rcases hstep rem req s₁ s₂ hs hb1 hb2 with ⟨μ, hμ1, hμ2, hμR⟩
        rw [probOracleComp_runWith_sumInr_bind, probOracleComp_runWith_sumInr_bind,
          ← hμ1, ← hμ2, PMF.bind_map, PMF.bind_map]
        refine PMF.bind_congr_on_support μ _ _ fun x hx => ?_
        rcases hμR x hx with ⟨hR, hans⟩
        simp only [Function.comp_def]
        cases hbx : bad₁ x.1.2
        · rw [hans hbx]; exact ih x.2.1 hR
        · have hbx2 : bad₂ x.2.2 = true := by rw [← hbad_eq rem x.1.2 x.2.2 hR, hbx]
          rw [@probOracleComp_runWith_bad_const Operation α β σ₁ spec h₁ bad₁ hbad₁_pres k₁ err
              hk₁_bad _ rem (hsub x.1.1) x.1.2 hbx,
            @probOracleComp_runWith_bad_const Operation α β σ₂ spec h₂ bad₂ hbad₂_pres k₂ err
              hk₂_bad _ rem (hsub x.2.1) x.2.2 hbx2]
      · have hb2 : bad₂ s₂ = true := by rw [← hbad_eq (rem + 1) s₁ s₂ hs, hb1]
        have hbd : ProbOracleComp.IsQueryBounded (OracleComp.query (Sum.inr req) >>= cont)
            (rem + 1) :=
          @OracleComp.IsCostBounded.liftBind _ _ _ (Sum.elim (fun _ => 0) (fun _ => 1))
            (Sum.inr req) cont rem hsub
        rw [@probOracleComp_runWith_bad_const Operation α β σ₁ spec h₁ bad₁ hbad₁_pres k₁ err
            hk₁_bad _ (rem + 1) hbd s₁ hb1,
          @probOracleComp_runWith_bad_const Operation α β σ₂ spec h₂ bad₂ hbad₂_pres k₂ err
            hk₂_bad _ (rem + 1) hbd s₂ hb2]

private theorem pmf_bind_true_le_of_support {α : Type} (p : PMF α) {f g : α → Game}
    (h : ∀ a ∈ p.support, f a true ≤ g a true) :
    (p.bind f) true ≤ (p.bind g) true := by
  simp only [PMF.bind_apply]
  refine tsum_le_tsum fun a => ?_
  by_cases ha : a ∈ p.support
  · exact mul_le_mul_of_nonneg_left (h a ha) zero_le
  · simp only [PMF.mem_support_iff, ne_eq, not_not] at ha
    simp [ha]

private theorem pmf_bind_true_le_const_mul_add {α : Type} (p : PMF α) {f g : α → Game}
    {c ε : ℝ≥0∞} (h : ∀ a ∈ p.support, f a true ≤ c * g a true + ε) :
    (p.bind f) true ≤ c * (p.bind g) true + ε := by
  simp only [PMF.bind_apply]
  calc ∑' a, p a * f a true
      ≤ ∑' a, (p a * (c * g a true) + p a * ε) := by
        refine tsum_le_tsum fun a => ?_
        by_cases ha : a ∈ p.support
        · rw [← mul_add]; exact mul_le_mul_of_nonneg_left (h a ha) zero_le
        · simp only [PMF.mem_support_iff, ne_eq, not_not] at ha
          simp [ha]
    _ = c * (∑' a, p a * g a true) + (∑' a, p a) * ε := by
        rw [tsum_add, ENNReal.tsum_mul_right]
        congr 1
        simp only [mul_left_comm (p _), ENNReal.tsum_mul_left]
    _ = c * (∑' a, p a * g a true) + ε := by rw [p.tsum_coe, one_mul]

private theorem dyadic_hit_factor {M : ℕ} [NeZero M] (hM : 0 < M) (p : PMF (Bool × ℕ))
    (hp : ∀ b idx, (b, idx) ∈ p.support → idx < M) :
    (p.map Prod.fst) true =
      (M : ℝ≥0∞) *
        ((PMF.uniformOfFintype (Fin M)).bind fun j : Fin M =>
          p.map fun x => x.1 && decide (x.2 = j.val)) true := by
  have hM0 : (M : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hMtop : (M : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top M
  rw [PMF.bind_apply, PMF.map_apply]
  simp only [Probability.PMF.uniformOfFintype_apply, Fintype.card_fin, PMF.map_apply]
  rw [ENNReal.tsum_mul_left, ← mul_assoc, ENNReal.mul_inv_cancel hM0 hMtop, one_mul,
    tsum_comm]
  refine tsum_congr fun x => ?_
  rw [tsum_fintype]
  by_cases hx : x ∈ p.support
  · have hx_lt : x.2 < M := hp x.1 x.2 hx
    rw [Finset.sum_eq_single ⟨x.2, hx_lt⟩]
    · cases x.1 <;> simp
    · intro j _ hj
      have hne : x.2 ≠ j.val := fun h => hj (Fin.ext h.symm)
      simp [hne]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · simp only [PMF.mem_support_iff, ne_eq, not_not] at hx
    simp [hx]

private theorem powMod_units_val {N e : ℕ} [NeZero N] (x : (ZMod N)ˣ) :
    powMod N (x : ZMod N).val e = ((x ^ e : (ZMod N)ˣ) : ZMod N).val := by
  rw [powMod_of_ne_zero (NeZero.ne N)]
  have hx : ((x : ZMod N).val ^ e) % N = (((x : ZMod N) ^ e : ZMod N).val) := by
    rw [← ZMod.val_natCast N ((x : ZMod N).val ^ e), Nat.cast_pow, ZMod.natCast_zmod_val]
  simpa [Units.val_pow_eq_pow_val] using hx

private theorem unitOrOne_lt {N r : ℕ} (hN : 1 < N) (hr : r < N) : unitOrOne N r < N := by
  unfold unitOrOne
  split_ifs <;> omega

private theorem safePrime_witness_facts {parties threshold n : ℕ} {desc : RSADesc}
    (w : SafePrimeRSAWitness parties threshold desc) (hp' : 2 ^ n ≤ w.p') (hq' : 2 ^ n ≤ w.q') :
    4 * safePrimeM desc ≤ desc.modulus ∧ 1 < desc.modulus ∧ 0 < desc.modulus / 4 ∧
      n ≤ desc.p.size ∧ n ≤ desc.q.size ∧ 0 < desc.e := by
  have hm : 4 * safePrimeM desc ≤ desc.modulus := by
    rw [w.m_eq, RSADesc.modulus, w.hp_eq, w.hq_eq]; nlinarith
  have hmpos := w.m_pos
  have hm_eq := w.m_eq
  have hN1 : 1 < desc.modulus := by omega
  have hM4 : 0 < desc.modulus / 4 := by omega
  have hps : n ≤ desc.p.size := Nat.le_of_lt (Nat.lt_size.mpr (by rw [w.hp_eq]; omega))
  have hqs : n ≤ desc.q.size := Nat.le_of_lt (Nat.lt_size.mpr (by rw [w.hq_eq]; omega))
  have he : 0 < desc.e := by
    by_contra he0
    have hez : desc.e = 0 := by omega
    have hcop := w.he_coprime
    rw [hez, Nat.coprime_zero_left] at hcop
    have hfac : 1 ≤ parties.factorial ^ 2 := Nat.one_le_pow _ _ (Nat.factorial_pos parties)
    omega
  exact ⟨hm, hN1, hM4, hps, hqs, he⟩

private noncomputable def simSharesOf (C' : List ℕ) (rawShares : List ℤ) :
    List ThresholdKeyShare :=
  (C'.zip rawShares).map fun p => ⟨p.1, p.2⟩

private noncomputable def shamirPolyOf {parties threshold : ℕ} {desc : RSADesc}
    (w : SafePrimeRSAWitness parties threshold desc) (C' : List ℕ)
    (hC'_nodup : C'.Nodup) (hC'_lt : ∀ c ∈ C', c < parties) (hlen : C'.length = threshold - 1)
    (rawShares : List ℤ) (hrs : rawShares.length = threshold - 1) : Polynomial ℤ :=
  let coeffs : Fin (threshold - 1) → ZMod (w.p' * w.q') :=
    fun j => (rawShares[j.val]'(by omega) : ZMod (w.p' * w.q'))
  shamirPoly desc.d
    ((Equiv.ofBijective _ (shamirEvalMap_bijective w hC'_nodup hC'_lt hlen)).symm coeffs)

private theorem simSharesOf_map_index (C' : List ℕ) (rawShares : List ℤ)
    (hlen : C'.length = rawShares.length) :
    (simSharesOf C' rawShares).map ThresholdKeyShare.index = C' := by
  simp only [simSharesOf, List.map_map, Function.comp_def]
  induction C' generalizing rawShares with
  | nil => simp
  | cons c cs ih =>
    cases rawShares with
    | nil => simp at hlen
    | cons r rs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp [List.zip_cons_cons, ih rs hlen]

private theorem simSharesOf_mem_modEq {parties threshold : ℕ} {desc : RSADesc}
    (w : SafePrimeRSAWitness parties threshold desc) (C' : List ℕ)
    (hC'_nodup : C'.Nodup) (hC'_lt : ∀ c ∈ C', c < parties) (hlen : C'.length = threshold - 1)
    (rawShares : List ℤ) (hrs : rawShares.length = threshold - 1) :
    ∀ s ∈ simSharesOf C' rawShares,
      s.share ≡ (shamirPolyOf w C' hC'_nodup hC'_lt hlen rawShares hrs).eval ((s.index : ℤ) + 1)
        [ZMOD (w.p' * w.q' : ℕ)] := by
  have : NeZero (w.p' * w.q') := ⟨w.m_pos.ne'⟩
  intro s hs
  simp only [simSharesOf, List.mem_map] at hs
  rcases hs with ⟨⟨c, z⟩, hcz, rfl⟩
  rw [List.mem_iff_getElem] at hcz
  rcases hcz with ⟨j, hj, hzip⟩
  have hj_len : j < rawShares.length := by simp at hj; omega
  simp only [List.getElem_zip, Prod.mk.injEq] at hzip
  rcases hzip with ⟨rfl, rfl⟩
  set f := shamirPolyOf w C' hC'_nodup hC'_lt hlen rawShares hrs
  have heval : (((f.eval ((C'[j]'(by omega) : ℤ) + 1) : ℤ) : ZMod (w.p' * w.q'))) =
      (rawShares[j]'hj_len : ZMod (w.p' * w.q')) := by
    have hmap :=
      (Equiv.ofBijective _ (shamirEvalMap_bijective w hC'_nodup hC'_lt hlen)).apply_symm_apply
        (fun idx : Fin (threshold - 1) => (rawShares[idx.val]'(by omega) : ZMod (w.p' * w.q')))
    exact congrFun hmap ⟨j, by omega⟩
  exact ((ZMod.intCast_eq_intCast_iff _ _ _).mp heval).symm

private theorem findKeyShareVal_mem_simSharesOf {parties threshold : ℕ} {desc : RSADesc}
    (w : SafePrimeRSAWitness parties threshold desc) (C' : List ℕ)
    (hC'_nodup : C'.Nodup) (hC'_lt : ∀ c ∈ C', c < parties) (hlen : C'.length = threshold - 1)
    (rawShares : List ℤ) (hrs : rawShares.length = threshold - 1) {c : ℕ} (hc : c ∈ C') :
    findKeyShareVal (simSharesOf C' rawShares) c ≡
      (shamirPolyOf w C' hC'_nodup hC'_lt hlen rawShares hrs).eval ((c : ℤ) + 1)
        [ZMOD (w.p' * w.q' : ℕ)] := by
  unfold findKeyShareVal
  cases hfind : (simSharesOf C' rawShares).find? fun s => s.index == c with
  | none =>
    exfalso
    have hc_idx : c ∈ (simSharesOf C' rawShares).map ThresholdKeyShare.index := by
      rw [simSharesOf_map_index C' rawShares (by omega)]; exact hc
    rcases List.mem_map.mp hc_idx with ⟨s, hs, hsc⟩
    have := List.find?_eq_none.mp hfind s hs
    simp [hsc] at this
  | some s =>
    have hmem := List.mem_of_find?_eq_some hfind
    have hsc : s.index = c := by simpa using List.find?_some hfind
    simpa [hsc] using simSharesOf_mem_modEq w C' hC'_nodup hC'_lt hlen rawShares hrs s hmem

private theorem findKeyShareVal_simSharesOf_eq_emod {parties threshold : ℕ} {desc : RSADesc}
    (w : SafePrimeRSAWitness parties threshold desc) (C' : List ℕ)
    (hC'_nodup : C'.Nodup) (hC'_lt : ∀ c ∈ C', c < parties) (hlen : C'.length = threshold - 1)
    (rawShares : List ℤ) (hrs : rawShares.length = threshold - 1)
    (hr_bounds : ∀ r ∈ rawShares, 0 ≤ r ∧ r < (w.p' * w.q' : ℤ)) {c : ℕ} (hc : c ∈ C') :
    findKeyShareVal (simSharesOf C' rawShares) c =
      (shamirPolyOf w C' hC'_nodup hC'_lt hlen rawShares hrs).eval ((c : ℤ) + 1) %
        ((w.p' * w.q' : ℕ) : ℤ) := by
  have hmod := findKeyShareVal_mem_simSharesOf w C' hC'_nodup hC'_lt hlen rawShares hrs hc
  have hval : 0 ≤ findKeyShareVal (simSharesOf C' rawShares) c ∧
      findKeyShareVal (simSharesOf C' rawShares) c < (w.p' * w.q' : ℤ) := by
    unfold findKeyShareVal
    cases hfind : (simSharesOf C' rawShares).find? fun s => s.index == c with
    | none =>
      exfalso
      have hc_idx : c ∈ (simSharesOf C' rawShares).map ThresholdKeyShare.index := by
        rw [simSharesOf_map_index C' rawShares (by omega)]; exact hc
      rcases List.mem_map.mp hc_idx with ⟨s, hs, hsc⟩
      have := List.find?_eq_none.mp hfind s hs
      simp [hsc] at this
    | some s =>
      have hmem := List.mem_of_find?_eq_some hfind
      simp only [simSharesOf, List.mem_map] at hmem
      rcases hmem with ⟨⟨a, b⟩, hab, rfl⟩
      exact hr_bounds b (List.of_mem_zip hab).2
  rw [← Int.emod_eq_of_lt hval.1 hval.2]
  exact hmod

private theorem partialSignWord_eq_of_modEq {parties threshold : ℕ} {desc : RSADesc}
    (w : SafePrimeRSAWitness parties threshold desc) [NeZero desc.modulus]
    (pk : ThresholdRSAPublicKey) (hN : pk.rsa.N = desc.modulus) (hpar : pk.parties = parties)
    (i : ℕ) {s s' : ℤ} (hmod : s ≡ s' [ZMOD (w.p' * w.q' : ℕ)]) (d : (ZMod desc.modulus)ˣ) :
    thresholdPartialSignWord pk ⟨i, s⟩ (d : ZMod desc.modulus).val =
      thresholdPartialSignWord pk ⟨i, s'⟩ (d : ZMod desc.modulus).val := by
  have hval : (thresholdPartialSignWord pk ⟨i, s⟩ (d : ZMod desc.modulus).val).value =
      (thresholdPartialSignWord pk ⟨i, s'⟩ (d : ZMod desc.modulus).val).value := by
    rw [thresholdPartialSignWord_eq_partialSigShoup pk hN i s d,
      thresholdPartialSignWord_eq_partialSigShoup pk hN i s' d, hpar]
    congr 2
    exact partialSigShoup_zmod_eq_of_modEq (w.units_pow_two_mul_eq_one d) hmod
  unfold thresholdPartialSignWord at hval ⊢
  exact congrArg (ThresholdPartialSig.mk i) hval

private theorem simPartialWord_eq_partialSignWord {parties threshold : ℕ} {desc : RSADesc}
    (w : SafePrimeRSAWitness parties threshold desc) [NeZero desc.modulus]
    (pk : ThresholdRSAPublicKey) (hN : pk.rsa.N = desc.modulus) (hpar : pk.parties = parties)
    (C' : List ℕ) (hC'_nodup : C'.Nodup) (hC'_lt : ∀ c ∈ C', c < parties)
    (hlen : C'.length = threshold - 1) (rawShares : List ℤ) (hrs : rawShares.length = threshold - 1)
    (r d : (ZMod desc.modulus)ˣ) (hpow : r ^ desc.e = d) (i : ℕ) :
    thresholdSimPartialWord pk (simSharesOf C' rawShares) (d : ZMod desc.modulus).val
        (r : ZMod desc.modulus).val i =
      thresholdPartialSignWord pk
        ⟨i, (shamirPolyOf w C' hC'_nodup hC'_lt hlen rawShares hrs).eval ((i : ℤ) + 1) %
          ((w.p' * w.q' : ℕ) : ℤ)⟩ (d : ZMod desc.modulus).val := by
  set simSh := simSharesOf C' rawShares
  set f := shamirPolyOf w C' hC'_nodup hC'_lt hlen rawShares hrs
  have hC_idx : simSh.map ThresholdKeyShare.index = C' :=
    simSharesOf_map_index C' rawShares (by omega)
  have hdeg : f.degree < ((simSh.map ThresholdKeyShare.index).length + 1 : ℕ) := by
    rw [hC_idx, hlen]; exact shamirPoly_degree_lt desc.d _
  have h0 : f.eval 0 ≡ (desc.d : ℤ) [ZMOD (w.p' * w.q' : ℕ)] := shamirPoly_eval_zero desc.d _
  have hshares := simSharesOf_mem_modEq w C' hC'_nodup hC'_lt hlen rawShares hrs
  have hsim := thresholdSimPartialWord_eq_partialSigShoup (eN := pk.rsa.e) (thrN := pk.threshold)
    w r d hpow simSh (by rw [hC_idx]; exact hC'_nodup) (by rw [hC_idx]; exact hC'_lt)
    hdeg h0 hshares i
  have hpk_eq : pk = ⟨⟨desc.modulus, pk.rsa.e⟩, parties, pk.threshold⟩ := by
    rcases pk with ⟨⟨N0, e0⟩, par, thr⟩
    dsimp only at hN hpar; subst hN hpar; rfl
  have hval : (thresholdSimPartialWord pk simSh (d : ZMod desc.modulus).val
        (r : ZMod desc.modulus).val i).value =
      (thresholdPartialSignWord pk
        ⟨i, f.eval ((i : ℤ) + 1) % ((w.p' * w.q' : ℕ) : ℤ)⟩ (d : ZMod desc.modulus).val).value := by
    rw [hpk_eq, hsim, ← hpk_eq, thresholdPartialSignWord_eq_partialSigShoup pk hN i _ d, hpar]
    congr 2
    exact (partialSigShoup_zmod_eq_of_modEq (w.units_pow_two_mul_eq_one d)
      (by simp [Int.ModEq])).symm
  unfold thresholdSimPartialWord thresholdPartialSignWord at hval ⊢
  exact congrArg (ThresholdPartialSig.mk i) hval

private theorem sampleModNatList_support_props (width M k : ℕ) (hM : 0 < M) :
    ∀ xs ∈ (ProbComp.eval (sampleModNatList width M k)).support,
      xs.length = k ∧ ∀ r ∈ xs, r < M := by
  induction k with
  | zero =>
    intro xs hxs
    simp only [sampleModNatList, ProbComp.eval_pure, PMF.support_pure,
      Set.mem_singleton_iff] at hxs
    subst hxs; simp
  | succ k ih =>
    intro xs hxs
    rw [sampleModNatList, ProbComp.eval_bind] at hxs
    change xs ∈ (PMF.bind _ _).support at hxs
    rw [PMF.support_bind] at hxs
    rcases Set.mem_iUnion₂.mp hxs with ⟨r0, hr0, hxs1⟩
    rw [ProbComp.eval_bind] at hxs1
    change xs ∈ (PMF.bind _ _).support at hxs1
    rw [PMF.support_bind] at hxs1
    rcases Set.mem_iUnion₂.mp hxs1 with ⟨xs', hxs', hxs2⟩
    simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hxs2
    subst hxs2
    have hr0_lt : r0 < M := by
      simp only [ProbComp.sampleModNat, ProbComp.eval_map, PMF.support_map, Set.mem_image] at hr0
      rcases hr0 with ⟨x, _, rfl⟩
      exact Nat.mod_lt _ hM
    have htail := ih xs' hxs'
    refine ⟨by simp [htail.1], fun r hr => ?_⟩
    rcases List.mem_cons.mp hr with rfl | hmem
    · exact hr0_lt
    · exact htail.2 r hmem

private noncomputable def realEufCmaBody (parties threshold : ℕ) (desc : RSADesc)
    [NeZero desc.modulus] (A : ThresholdForger) (n : ℕ) (rawC : List ℕ) (f : Polynomial ℤ)
    (corruptedShares : List ThresholdKeyShare) : Game :=
  let pk : ThresholdRSAPublicKey := ⟨desc.publicKey, parties, threshold⟩
  let m := safePrimeM desc
  let input := encProd encThresholdRSAPublicKey (encList encThresholdKeyShare)
    (pk, corruptedShares)
  (ProbOracleComp.runWith (fun req st => realThresholdOracle pk rawC f m req st)
      (A.forge n input) ([], [])).bind fun x =>
    (realHashLookup x.1.1 x.2.1).bind fun y =>
      PMF.pure (thresholdVerifyWord pk (y.1 : ZMod desc.modulus).val x.1.2 &&
        !x.2.2.contains x.1.1)

private noncomputable def realSubGame (parties threshold : ℕ) (desc : RSADesc)
    (w : SafePrimeRSAWitness parties threshold desc) [NeZero desc.modulus]
    (A : ThresholdForger) (n : ℕ) (rawC : List ℕ) : Game :=
  let m := safePrimeM desc
  have : NeZero m := by rw [show m = w.p' * w.q' from w.m_eq]; exact ⟨w.m_pos.ne'⟩
  (PMF.uniformOfFintype (Fin (threshold - 1) → ZMod m)).bind fun coeffs =>
    let f := shamirPoly desc.d coeffs
    let corruptedShares : List ThresholdKeyShare :=
      rawC.map fun c => ⟨c, f.eval ((c : ℤ) + 1) % (m : ℤ)⟩
    realEufCmaBody parties threshold desc A n rawC f corruptedShares

private noncomputable def rawSharesCont (parties threshold : ℕ) (desc : RSADesc)
    (w : SafePrimeRSAWitness parties threshold desc) [NeZero desc.modulus]
    (A : ThresholdForger) (n : ℕ) (rawC C' : List ℕ)
    (hC'_nodup : C'.Nodup) (hC'_lt : ∀ c ∈ C', c < parties) (hlen : C'.length = threshold - 1)
    (rawShares : List ℤ) : Game :=
  if hrs : rawShares.length = threshold - 1 then
    let f := shamirPolyOf w C' hC'_nodup hC'_lt hlen rawShares hrs
    let simShares := simSharesOf C' rawShares
    let corruptedShares := rawC.map fun c => ⟨c, findKeyShareVal simShares c⟩
    realEufCmaBody parties threshold desc A n rawC f corruptedShares
  else PMF.pure false

private theorem realSubGame_eq_rawSharesCont {parties threshold : ℕ} {desc : RSADesc}
    (w : SafePrimeRSAWitness parties threshold desc) [NeZero desc.modulus]
    [NeZero (w.p' * w.q')]
    (A : ThresholdForger) (n : ℕ) (rawC C' : List ℕ)
    (hC'_nodup : C'.Nodup) (hC'_lt : ∀ c ∈ C', c < parties) (hlen : C'.length = threshold - 1)
    (hsub : ∀ c ∈ rawC, c ∈ C') :
    realSubGame parties threshold desc w A n rawC =
      (uniformListZPMF (w.p' * w.q') (threshold - 1)).bind
        (rawSharesCont parties threshold desc w A n rawC C' hC'_nodup hC'_lt hlen) := by
  let ev := Equiv.ofBijective _ (shamirEvalMap_bijective w hC'_nodup hC'_lt hlen)
  have hbij : (PMF.uniformOfFintype (Fin (threshold - 1) → ZMod (w.p' * w.q'))).map ev.symm =
      PMF.uniformOfFintype (Fin (threshold - 1) → ZMod (w.p' * w.q')) :=
    PMF.uniformOfFintype_map_equiv ev.symm
  have hunif : (uniformListZPMF (w.p' * w.q') (threshold - 1)) =
      (PMF.uniformOfFintype (Fin (threshold - 1) → ZMod (w.p' * w.q'))).map
        (List.ofFn ∘ fun g : Fin (threshold - 1) → ZMod (w.p' * w.q') =>
          fun j => ((g j).val : ℤ)) :=
    (map_uniformOfFintype_fun_eq_uniformListZPMF (w.p' * w.q') (threshold - 1)).symm
  have hm_nz : NeZero (safePrimeM desc) := by rw [w.m_eq]; exact inferInstance
  have hcast : ∀ (m : ℕ) [NeZero m], m = w.p' * w.q' →
      ((PMF.uniformOfFintype (Fin (threshold - 1) → ZMod m)).bind fun coeffs =>
        let f := shamirPoly desc.d coeffs
        realEufCmaBody parties threshold desc A n rawC f
          (rawC.map fun c => ⟨c, f.eval ((c : ℤ) + 1) % (m : ℤ)⟩)) =
      (PMF.uniformOfFintype (Fin (threshold - 1) → ZMod (w.p' * w.q'))).bind fun coeffs =>
        let f := shamirPoly desc.d coeffs
        realEufCmaBody parties threshold desc A n rawC f
          (rawC.map fun c => ⟨c, f.eval ((c : ℤ) + 1) % (w.p' * w.q' : ℕ)⟩) :=
    fun m _ hm => by subst hm; rfl
  have hreal_rw : realSubGame parties threshold desc w A n rawC =
      (PMF.uniformOfFintype (Fin (threshold - 1) → ZMod (w.p' * w.q'))).bind fun coeffs =>
        let f := shamirPoly desc.d coeffs
        realEufCmaBody parties threshold desc A n rawC f
          (rawC.map fun c => ⟨c, f.eval ((c : ℤ) + 1) % (w.p' * w.q' : ℕ)⟩) := by
    unfold realSubGame
    exact hcast (safePrimeM desc) w.m_eq
  rw [hreal_rw, hunif, PMF.bind_map]
  conv_lhs => rw [← hbij, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun g _ => ?_
  dsimp only [Function.comp_def, rawSharesCont]
  have hrs : (List.ofFn fun j => ((g j).val : ℤ)).length = threshold - 1 := List.length_ofFn
  simp only [hrs, ↓reduceDIte]
  have hcoeffs : (fun j : Fin (threshold - 1) =>
      (((List.ofFn fun i => ((g i).val : ℤ))[j.val]'(by omega)) : ZMod (w.p' * w.q'))) = g := by
    funext j; simp
  have hf_eq : shamirPolyOf w C' hC'_nodup hC'_lt hlen
      (List.ofFn fun j => ((g j).val : ℤ)) hrs = shamirPoly desc.d (ev.symm g) := by
    simp only [shamirPolyOf, hcoeffs]; rfl
  have hcorr_eq : (rawC.map fun c =>
      (⟨c, findKeyShareVal (simSharesOf C' (List.ofFn fun j => ((g j).val : ℤ))) c⟩ :
        ThresholdKeyShare)) =
      rawC.map fun c =>
        (⟨c, (shamirPoly desc.d (ev.symm g)).eval ((c : ℤ) + 1) % (w.p' * w.q' : ℕ)⟩ :
          ThresholdKeyShare) := by
    refine List.map_congr_left fun c hc => ?_
    congr 1
    rw [findKeyShareVal_simSharesOf_eq_emod w C' hC'_nodup hC'_lt hlen _ hrs
      (fun r hr => by
        rcases List.mem_ofFn.mp hr with ⟨j, rfl⟩
        exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (ZMod.val_lt _)⟩) (hsub c hc), hf_eq]
  rw [hf_eq, hcorr_eq]

private theorem find?_map_key {α β : Type} (l : List (List Bool × α)) (g : α → β)
    (msg : List Bool) :
    (l.map fun e => (e.1, g e.2)).find? (fun e => e.1 == msg) =
      (l.find? fun e => e.1 == msg).map fun e => (e.1, g e.2) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.find?_cons]
    cases (a.1 == msg) <;> simp [ih]

private theorem find?_map_fst {α β : Type} (l : List (List Bool × α))
    (g : List Bool × α → List Bool × β) (hg : ∀ a, (g a).1 = a.1) (msg : List Bool) :
    (l.map g).find? (fun e => e.1 == msg) = (l.find? fun e => e.1 == msg).map g := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.find?_cons, hg a]
    cases (a.1 == msg) <;> simp [ih]

private noncomputable def realHashLookupIdx (N : ℕ) [NeZero N] (msg : List Bool)
    (tbl : List (List Bool × (ℕ × (ZMod N)ˣ))) :
    PMF ((ℕ × (ZMod N)ˣ) × List (List Bool × (ℕ × (ZMod N)ˣ))) :=
  match tbl.find? fun e => e.1 == msg with
  | some e => PMF.pure (e.2, tbl)
  | none => (PMF.uniformOfFintype (ZMod N)ˣ).bind fun d =>
      PMF.pure ((tbl.length, d), (msg, (tbl.length, d)) :: tbl)

private noncomputable def realThresholdOracleIdx (pk : ThresholdRSAPublicKey) [NeZero pk.rsa.N]
    (rawC : List ℕ) (f : Polynomial ℤ) (m : ℕ) (req : Bool × List Bool)
    (st : List (List Bool × (ℕ × (ZMod pk.rsa.N)ˣ)) × List (List Bool)) :
    PMF (List Bool × (List (List Bool × (ℕ × (ZMod pk.rsa.N)ˣ)) × List (List Bool))) :=
  match req.1 with
  | true => (realHashLookupIdx pk.rsa.N req.2 st.1).bind fun r =>
      PMF.pure (encNat (r.1.2 : ZMod pk.rsa.N).val, (r.2, st.2))
  | false =>
    let (i, msg) := signReqDecoder.decode req.2
    if i < pk.parties then
      (realHashLookupIdx pk.rsa.N msg st.1).bind fun r =>
        let sk : ThresholdKeyShare := ⟨i, f.eval ((i : ℤ) + 1) % (m : ℤ)⟩
        let psig := thresholdPartialSignWord pk sk (r.1.2 : ZMod pk.rsa.N).val
        let signed' := if rawC.contains i then st.2 else msg :: st.2
        PMF.pure (encThresholdPartialSig psig, (r.2, signed'))
    else PMF.pure ([], st)

private noncomputable def realIdxGame (parties threshold : ℕ) (desc : RSADesc)
    [NeZero desc.modulus] (A : ThresholdForger) (n : ℕ) (rawC : List ℕ) (f : Polynomial ℤ)
    (corruptedShares : List ThresholdKeyShare) : PMF (Bool × ℕ) :=
  let pk : ThresholdRSAPublicKey := ⟨desc.publicKey, parties, threshold⟩
  let m := safePrimeM desc
  let input := encProd encThresholdRSAPublicKey (encList encThresholdKeyShare)
    (pk, corruptedShares)
  (ProbOracleComp.runWith (fun req st => realThresholdOracleIdx pk rawC f m req st)
      (A.forge n input) ([], [])).bind fun x =>
    (realHashLookupIdx desc.modulus x.1.1 x.2.1).bind fun y =>
      PMF.pure (thresholdVerifyWord pk (y.1.2 : ZMod desc.modulus).val x.1.2 &&
        !x.2.2.contains x.1.1, y.1.1)

private theorem realHashLookupIdx_to_real {N : ℕ} [NeZero N] (msg : List Bool)
    (tbl : List (List Bool × (ℕ × (ZMod N)ˣ))) :
    (realHashLookupIdx N msg tbl).map
        (fun x => (x.1.2, x.2.map fun e => (e.1, e.2.2))) =
      realHashLookup msg (tbl.map fun e => (e.1, e.2.2)) := by
  unfold realHashLookupIdx realHashLookup
  rw [find?_map_key]
  cases tbl.find? fun e => e.1 == msg with
  | some e => simp
  | none => simp [PMF.map_bind]

private theorem realThresholdOracleIdx_step (parties threshold : ℕ) (desc : RSADesc)
    [NeZero desc.modulus] (rawC : List ℕ) (f : Polynomial ℤ) (req : Bool × List Bool)
    (st₁ : List (List Bool × (ℕ × (ZMod desc.modulus)ˣ)) × List (List Bool)) :
    let pk : ThresholdRSAPublicKey := ⟨desc.publicKey, parties, threshold⟩
    let m := safePrimeM desc
    let rep := fun st : List (List Bool × (ℕ × (ZMod desc.modulus)ˣ)) × List (List Bool) =>
      (st.1.map (fun e => (e.1, e.2.2)), st.2)
    (realThresholdOracleIdx pk rawC f m req st₁).map (fun x => (x.1, rep x.2)) =
      realThresholdOracle pk rawC f m req (rep st₁) := by
  intro pk m rep
  unfold realThresholdOracleIdx realThresholdOracle
  cases req.1 with
  | true =>
    simp only [PMF.map_bind, PMF.pure_map]
    change _ = (realHashLookup req.2 (st₁.1.map fun e => (e.1, e.2.2))).bind _
    rw [← realHashLookupIdx_to_real req.2 st₁.1, PMF.bind_map]; rfl
  | false =>
    dsimp only [signReqDecoder]
    by_cases hi : ((Decoder.pair Decoder.unary Decoder.bits).decode req.2).1 < pk.parties
    · simp only [hi, ↓reduceIte, PMF.map_bind, PMF.pure_map]
      change _ = (realHashLookup ((Decoder.pair Decoder.unary Decoder.bits).decode req.2).2
        (st₁.1.map fun e => (e.1, e.2.2))).bind _
      rw [← realHashLookupIdx_to_real _ st₁.1, PMF.bind_map]; rfl
    · simp [hi, rep, PMF.pure_map]

private theorem realIdxGame_fst_eq_realEufCmaBody (parties threshold qBound : ℕ)
    (desc : RSADesc) [NeZero desc.modulus] (A : ThresholdForger) (n : ℕ)
    (rawC : List ℕ) (f : Polynomial ℤ) (corruptedShares : List ThresholdKeyShare)
    (hb : (A.forge n (encProd encThresholdRSAPublicKey (encList encThresholdKeyShare)
      (⟨desc.publicKey, parties, threshold⟩, corruptedShares))).IsQueryBounded (qBound - 1)) :
    (realIdxGame parties threshold desc A n rawC f corruptedShares).map Prod.fst =
      realEufCmaBody parties threshold desc A n rawC f corruptedShares := by
  let pk : ThresholdRSAPublicKey := ⟨desc.publicKey, parties, threshold⟩
  let m := safePrimeM desc
  let repTbl := List.map fun e : List Bool × (ℕ × (ZMod desc.modulus)ˣ) => (e.1, e.2.2)
  let rep := fun st : List (List Bool × (ℕ × (ZMod desc.modulus)ˣ)) × List (List Bool) =>
    (repTbl st.1, st.2)
  unfold realIdxGame realEufCmaBody
  dsimp only [pk, m]
  rw [PMF.map_bind]
  exact probOracleComp_runWith_bisim_bind
    (fun req st => realThresholdOracleIdx ⟨desc.publicKey, parties, threshold⟩ rawC f
      (safePrimeM desc) req st)
    (fun req st => realThresholdOracle ⟨desc.publicKey, parties, threshold⟩ rawC f
      (safePrimeM desc) req st)
    (fun _ st₁ st₂ => st₂ = rep st₁) (fun _ _ _ h => h)
    (fun _ => false) (fun _ => false) (fun _ _ _ _ => rfl)
    (fun _ _ h => by simp at h) (fun _ _ h => by simp at h)
    (fun rem req st₁ st₂ h _ _ => by
      subst h
      dsimp only [pk, m, rep, repTbl] at st₁ ⊢
      refine ⟨(realThresholdOracleIdx ⟨desc.publicKey, parties, threshold⟩ rawC f
          (safePrimeM desc) req st₁).map (fun x => (x, (x.1, rep x.2))),
        (by rw [PMF.map_comp]; simp only [Function.comp_def]; exact PMF.map_id _),
        (by simpa only [PMF.map_comp, Function.comp_def] using
          realThresholdOracleIdx_step parties threshold desc rawC f req st₁),
        (fun x hx => by
          rw [PMF.support_map] at hx; rcases hx with ⟨y, _, rfl⟩; exact ⟨rfl, fun _ => rfl⟩)⟩)
    (k₁ := fun p => ((realHashLookupIdx desc.modulus p.1.1 p.2.1).bind fun y =>
      PMF.pure (thresholdVerifyWord pk (y.1.2 : ZMod desc.modulus).val p.1.2 &&
        !p.2.2.contains p.1.1, y.1.1)).map Prod.fst)
    (k₂ := fun p => (realHashLookup p.1.1 p.2.1).bind fun y =>
      PMF.pure (thresholdVerifyWord pk (y.1 : ZMod desc.modulus).val p.1.2 &&
        !p.2.2.contains p.1.1))
    (err := PMF.pure false)
    (fun _ _ h => by simp at h) (fun _ _ h => by simp at h)
    (fun out st₁ st₂ h _ _ => by
      subst h
      dsimp only [pk, rep, repTbl] at st₁ ⊢
      rw [PMF.map_bind]
      change _ = (realHashLookup out.1 (repTbl st₁.1)).bind _
      rw [← realHashLookupIdx_to_real out.1 st₁.1, PMF.bind_map]
      simp only [PMF.pure_map]; rfl)
    (s₁ := ([], [])) (s₂ := ([], [])) hb rfl

private theorem realHashLookupIdx_support_inv {N M : ℕ} [NeZero N]
    {msg : List Bool} {tbl : List (List Bool × (ℕ × (ZMod N)ˣ))} {rem : ℕ}
    (hlen : tbl.length + (rem + 1) ≤ M) (hall : ∀ ent ∈ tbl, ent.2.1 < M)
    {res : ℕ × (ZMod N)ˣ} {tbl' : List (List Bool × (ℕ × (ZMod N)ˣ))}
    (hmem : (res, tbl') ∈ (realHashLookupIdx N msg tbl).support) :
    res.1 < M ∧ tbl'.length + rem ≤ M ∧ ∀ ent ∈ tbl', ent.2.1 < M := by
  unfold realHashLookupIdx at hmem
  split at hmem
  · next e he =>
    simp only [PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩
    exact ⟨hall e (List.mem_of_find?_eq_some he), by omega, hall⟩
  · rw [PMF.support_bind] at hmem
    rcases Set.mem_iUnion₂.mp hmem with ⟨d, _, hmem'⟩
    simp only [PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem'
    rcases hmem' with ⟨rfl, rfl⟩
    refine ⟨by dsimp only; omega, by simp; omega, fun ent hent => ?_⟩
    rcases List.mem_cons.mp hent with rfl | h0
    · dsimp only; omega
    · exact hall ent h0

private theorem realIdxGame_idx_lt (parties threshold qBound : ℕ) (hq : 1 ≤ qBound)
    (desc : RSADesc) [NeZero desc.modulus] (A : ThresholdForger) (n : ℕ)
    (rawC : List ℕ) (f : Polynomial ℤ) (corruptedShares : List ThresholdKeyShare)
    (hb : (A.forge n (encProd encThresholdRSAPublicKey (encList encThresholdKeyShare)
      (⟨desc.publicKey, parties, threshold⟩, corruptedShares))).IsQueryBounded (qBound - 1)) :
    ∀ b idx, (b, idx) ∈
      (realIdxGame parties threshold desc A n rawC f corruptedShares).support → idx < qBound := by
  let pk : ThresholdRSAPublicKey := ⟨desc.publicKey, parties, threshold⟩
  let m := safePrimeM desc
  have hinv := probOracleComp_runWith_invariant
    (fun req st => realThresholdOracleIdx pk rawC f m req st)
    (fun rem st => st.1.length + rem ≤ qBound - 1 ∧ ∀ ent ∈ st.1, ent.2.1 < qBound - 1)
    (fun r s hs => ⟨by have := hs.1; omega, hs.2⟩)
    (fun rem req s hs ans s' hsupp => by
      unfold realThresholdOracleIdx at hsupp
      cases hreq : req.1 with
      | true =>
        simp only [hreq, PMF.support_bind] at hsupp
        rcases Set.mem_iUnion₂.mp hsupp with ⟨⟨res, tbl'⟩, hlk, hmem'⟩
        simp only [PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem'
        rcases hmem' with ⟨_, rfl⟩
        exact (realHashLookupIdx_support_inv hs.1 hs.2 hlk).2
      | false =>
        simp only [hreq] at hsupp
        by_cases hi : (signReqDecoder.decode req.2).1 < pk.parties
        · simp only [hi, ↓reduceIte, PMF.support_bind] at hsupp
          rcases Set.mem_iUnion₂.mp hsupp with ⟨⟨res, tbl'⟩, hlk, hmem'⟩
          simp only [PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem'
          rcases hmem' with ⟨_, rfl⟩
          exact (realHashLookupIdx_support_inv hs.1 hs.2 hlk).2
        · simp only [hi, ↓reduceIte] at hsupp
          simp only [PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hsupp
          rcases hsupp with ⟨_, rfl⟩
          exact ⟨by have := hs.1; omega, hs.2⟩)
    hb (s := ([], [])) ⟨by simp, by simp⟩
  intro b idx hmem
  unfold realIdxGame at hmem
  rw [PMF.support_bind] at hmem
  rcases Set.mem_iUnion₂.mp hmem with ⟨⟨out, st'⟩, hrun, hmem1⟩
  have h0 := hinv out st' hrun
  rw [PMF.support_bind] at hmem1
  rcases Set.mem_iUnion₂.mp hmem1 with ⟨⟨res, tbl'⟩, hlk, hmem2⟩
  simp only [PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem2
  rcases hmem2 with ⟨_, rfl⟩
  exact (realHashLookupIdx_support_inv (M := qBound) (rem := 0)
    (by have := h0.1; omega) (fun ent hent => Nat.lt_of_lt_of_le (h0.2 ent hent) (by omega))
    hlk).1

private noncomputable def g1HashLookup (N e qBound jStar : ℕ) [NeZero N] (u : (ZMod N)ˣ)
    (msg : List Bool) (tbl : List (List Bool × (ℕ × (ZMod N)ˣ × (ZMod N)ˣ))) :
    PMF ((ℕ × (ZMod N)ˣ × (ZMod N)ˣ) × List (List Bool × (ℕ × (ZMod N)ˣ × (ZMod N)ˣ))) :=
  match tbl.find? fun e => e.1 == msg with
  | some ent => PMF.pure (ent.2, tbl)
  | none =>
    if qBound ≤ tbl.length then PMF.pure ((0, 1, 1), tbl)
    else (PMF.uniformOfFintype (ZMod N)ˣ).bind fun r =>
      let idx := tbl.length
      let d := (if idx == jStar then r * u else r) ^ e
      PMF.pure ((idx, r, d), (msg, (idx, r, d)) :: tbl)

private noncomputable def g1Oracle (pk : ThresholdRSAPublicKey) [NeZero pk.rsa.N]
    (e qBound jStar : ℕ) (u : (ZMod pk.rsa.N)ˣ) (rawC : List ℕ) (f : Polynomial ℤ) (m : ℕ)
    (req : Bool × List Bool)
    (st : Bool × List (List Bool × (ℕ × (ZMod pk.rsa.N)ˣ × (ZMod pk.rsa.N)ˣ)) × List (List Bool)) :
    PMF (List Bool × (Bool × List (List Bool × (ℕ × (ZMod pk.rsa.N)ˣ × (ZMod pk.rsa.N)ˣ)) ×
      List (List Bool))) :=
  match req.1 with
  | true => (g1HashLookup pk.rsa.N e qBound jStar u req.2 st.2.1).bind fun res =>
      PMF.pure (encNat (res.1.2.2 : ZMod pk.rsa.N).val, (st.1, res.2, st.2.2))
  | false =>
    let (i, msg) := signReqDecoder.decode req.2
    if i < pk.parties then
      (g1HashLookup pk.rsa.N e qBound jStar u msg st.2.1).bind fun res =>
        let sk : ThresholdKeyShare := ⟨i, f.eval ((i : ℤ) + 1) % (m : ℤ)⟩
        let psig := thresholdPartialSignWord pk sk (res.1.2.2 : ZMod pk.rsa.N).val
        let ab' := st.1 || (!rawC.contains i && res.1.1 == jStar)
        let sg' := if rawC.contains i then st.2.2 else msg :: st.2.2
        PMF.pure (encThresholdPartialSig psig, (ab', res.2, sg'))
    else PMF.pure ([], st)

private def G1TblInv (N e jStar qBound : ℕ) (u : (ZMod N)ˣ) (rem : ℕ)
    (tbl : List (List Bool × (ℕ × (ZMod N)ˣ × (ZMod N)ˣ))) : Prop :=
  tbl.length + rem ≤ qBound - 1 ∧
  (∀ ent ∈ tbl, ent.2.1 < tbl.length) ∧
  (∀ e₁ ∈ tbl, ∀ e₂ ∈ tbl, e₁.2.1 = e₂.2.1 → e₁.1 = e₂.1) ∧
  (∀ ent ∈ tbl, ent.2.2.2 = (if ent.2.1 == jStar then ent.2.2.1 * u else ent.2.2.1) ^ e)

private theorem g1HashLookup_support_inv {N e qBound jStar : ℕ} [NeZero N] (u : (ZMod N)ˣ)
    {msg : List Bool} {tbl : List (List Bool × (ℕ × (ZMod N)ˣ × (ZMod N)ˣ))}
    (hlt : tbl.length < qBound)
    (h21 : ∀ ent ∈ tbl, ent.2.1 < tbl.length)
    (h221 : ∀ e₁ ∈ tbl, ∀ e₂ ∈ tbl, e₁.2.1 = e₂.2.1 → e₁.1 = e₂.1)
    (h222 : ∀ ent ∈ tbl,
      ent.2.2.2 = (if ent.2.1 == jStar then ent.2.2.1 * u else ent.2.2.1) ^ e)
    {res : ℕ × (ZMod N)ˣ × (ZMod N)ˣ}
    {tbl' : List (List Bool × (ℕ × (ZMod N)ˣ × (ZMod N)ˣ))}
    (hmem : (res, tbl') ∈ (g1HashLookup N e qBound jStar u msg tbl).support) :
    tbl'.length ≤ tbl.length + 1 ∧
      (∀ ent ∈ tbl', ent.2.1 < tbl'.length) ∧
      (∀ e₁ ∈ tbl', ∀ e₂ ∈ tbl', e₁.2.1 = e₂.2.1 → e₁.1 = e₂.1) ∧
      (∀ ent ∈ tbl',
        ent.2.2.2 = (if ent.2.1 == jStar then ent.2.2.1 * u else ent.2.2.1) ^ e) ∧
      (msg, res) ∈ tbl' ∧ (∀ ent ∈ tbl, ent ∈ tbl') ∧
      res.2.2 = (if res.1 == jStar then res.2.1 * u else res.2.1) ^ e := by
  unfold g1HashLookup at hmem
  split at hmem
  · next ent he =>
    simp only [PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩
    have hme := List.mem_of_find?_eq_some he
    have hke : ent.1 = msg := by simpa using List.find?_some he
    exact ⟨by omega, h21, h221, h222, by rwa [← hke], fun _ h => h, h222 ent hme⟩
  · rw [ite_eq_right (fun h => False.elim ((by omega : ¬ qBound ≤ tbl.length) h))] at hmem
    rw [PMF.support_bind] at hmem
    rcases Set.mem_iUnion₂.mp hmem with ⟨r, _, hmem'⟩
    simp only [PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem'
    rcases hmem' with ⟨rfl, rfl⟩
    refine ⟨by simp, ?_, ?_, ?_, List.mem_cons_self, fun _ h => List.mem_cons_of_mem _ h, rfl⟩
    · intro ent hent
      rcases List.mem_cons.mp hent with rfl | h0
      · simp
      · have := h21 ent h0; simp; omega
    · intro e₁ he₁ e₂ he₂ heq
      rcases List.mem_cons.mp he₁ with rfl | h1 <;> rcases List.mem_cons.mp he₂ with rfl | h2
      · rfl
      · exfalso; have := h21 e₂ h2; dsimp only at heq; omega
      · exfalso; have := h21 e₁ h1; dsimp only at heq; omega
      · exact h221 e₁ h1 e₂ h2 heq
    · intro ent hent
      rcases List.mem_cons.mp hent with rfl | h0
      · rfl
      · exact h222 ent h0

private noncomputable def g1Post (parties threshold qBound jStar : ℕ) (desc : RSADesc)
    [NeZero desc.modulus] (u : (ZMod desc.modulus)ˣ) (unabortedOnly : Bool)
    (out : List Bool × ThresholdRSASig)
    (st : Bool × List (List Bool × (ℕ × (ZMod desc.modulus)ˣ × (ZMod desc.modulus)ˣ)) ×
      List (List Bool)) : Game :=
  let pk : ThresholdRSAPublicKey := ⟨desc.publicKey, parties, threshold⟩
  (g1HashLookup desc.modulus desc.e qBound jStar u out.1 st.2.1).bind fun res =>
    let cond := if unabortedOnly then !st.1 else !st.2.2.contains out.1
    PMF.pure (thresholdVerifyWord pk (res.1.2.2 : ZMod desc.modulus).val out.2 &&
      cond && decide (res.1.1 = jStar))

private noncomputable def g1Game (parties threshold qBound jStar : ℕ) (desc : RSADesc)
    [NeZero desc.modulus] (u : (ZMod desc.modulus)ˣ) (A : ThresholdForger) (n : ℕ)
    (rawC : List ℕ) (f : Polynomial ℤ) (corruptedShares : List ThresholdKeyShare)
    (unabortedOnly : Bool) : Game :=
  let pk : ThresholdRSAPublicKey := ⟨desc.publicKey, parties, threshold⟩
  let m := safePrimeM desc
  let input := encProd encThresholdRSAPublicKey (encList encThresholdKeyShare)
    (pk, corruptedShares)
  (ProbOracleComp.runWith
    (fun req st => g1Oracle pk desc.e qBound jStar u rawC f m req st)
    (A.forge n input) (false, [], [])).bind fun x =>
      g1Post parties threshold qBound jStar desc u unabortedOnly x.1 x.2

private noncomputable def unitHashEquiv (N e : ℕ)
    (hbij : Function.Bijective fun x : (ZMod N)ˣ => x ^ e) (u : (ZMod N)ˣ) (isTarget : Bool) :
    (ZMod N)ˣ ≃ (ZMod N)ˣ :=
  if isTarget then (Equiv.mulRight u).trans (Equiv.ofBijective _ hbij)
  else Equiv.ofBijective _ hbij

private theorem unitHashEquiv_apply (N e : ℕ)
    (hbij : Function.Bijective fun x : (ZMod N)ˣ => x ^ e) (u : (ZMod N)ˣ)
    (isTarget : Bool) (r : (ZMod N)ˣ) :
    unitHashEquiv N e hbij u isTarget r = (if isTarget then r * u else r) ^ e := by
  cases isTarget <;> simp [unitHashEquiv]

private theorem g1HashLookup_to_realIdx {N e qBound jStar : ℕ} [NeZero N]
    (hbij : Function.Bijective fun x : (ZMod N)ˣ => x ^ e) (u : (ZMod N)ˣ)
    (msg : List Bool) (tbl : List (List Bool × (ℕ × (ZMod N)ˣ × (ZMod N)ˣ)))
    (hlt : tbl.length < qBound) :
    (g1HashLookup N e qBound jStar u msg tbl).map
        (fun x => ((x.1.1, x.1.2.2),
          x.2.map fun a => (a.1, (a.2.1, a.2.2.2)))) =
      realHashLookupIdx N msg (tbl.map fun a => (a.1, (a.2.1, a.2.2.2))) := by
  unfold g1HashLookup realHashLookupIdx
  rw [find?_map_fst tbl (fun a => (a.1, (a.2.1, a.2.2.2))) (fun _ => rfl) msg]
  cases tbl.find? fun a => a.1 == msg with
  | some ent => simp
  | none =>
    rw [ite_eq_right (fun h => False.elim ((by omega : ¬ qBound ≤ tbl.length) h))]
    simp only [PMF.map_bind, PMF.pure_map, List.map_cons, List.length_map]
    have hbij' : (PMF.uniformOfFintype (ZMod N)ˣ).map
        (fun r => (if tbl.length == jStar then r * u else r) ^ e) =
        PMF.uniformOfFintype (ZMod N)ˣ := by
      have heq : (fun r => (if tbl.length == jStar then r * u else r) ^ e) =
          unitHashEquiv N e hbij u (tbl.length == jStar) := by
        funext r; exact (unitHashEquiv_apply N e hbij u _ r).symm
      rw [heq]
      exact PMF.uniformOfFintype_map_equiv _
    conv_rhs => rw [← hbij', PMF.bind_map]
    rfl

private theorem g1Oracle_tbl_inv {pk : ThresholdRSAPublicKey} [NeZero pk.rsa.N]
    {e qBound jStar : ℕ} (u : (ZMod pk.rsa.N)ˣ) (rawC : List ℕ) (f : Polynomial ℤ) (m : ℕ)
    {rem : ℕ} {req : Bool × List Bool}
    {st : Bool × List (List Bool × (ℕ × (ZMod pk.rsa.N)ˣ × (ZMod pk.rsa.N)ˣ)) × List (List Bool)}
    (hinv : G1TblInv pk.rsa.N e jStar qBound u (rem + 1) st.2.1)
    {ans : List Bool}
    {st' : Bool × List (List Bool × (ℕ × (ZMod pk.rsa.N)ˣ × (ZMod pk.rsa.N)ˣ)) × List (List Bool)}
    (hsupp : (ans, st') ∈ (g1Oracle pk e qBound jStar u rawC f m req st).support) :
    G1TblInv pk.rsa.N e jStar qBound u rem st'.2.1 := by
  have hlt : st.2.1.length < qBound := by have := hinv.1; omega
  unfold g1Oracle at hsupp
  cases hq1 : req.1 with
  | true =>
    simp only [hq1, PMF.support_bind] at hsupp
    rcases Set.mem_iUnion₂.mp hsupp with ⟨⟨⟨idx, r, d⟩, tbl'⟩, hlk, hmem'⟩
    simp only [PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem'
    rcases hmem' with ⟨_, rfl⟩
    have hres := g1HashLookup_support_inv u hlt hinv.2.1 hinv.2.2.1 hinv.2.2.2 hlk
    exact ⟨by dsimp only; have := hinv.1; have := hres.1; omega,
      hres.2.1, hres.2.2.1, hres.2.2.2.1⟩
  | false =>
    simp only [hq1] at hsupp
    by_cases hi : (signReqDecoder.decode req.2).1 < pk.parties
    · simp only [hi, ↓reduceIte, PMF.support_bind] at hsupp
      rcases Set.mem_iUnion₂.mp hsupp with ⟨⟨⟨idx, r, d⟩, tbl'⟩, hlk, hmem'⟩
      simp only [PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem'
      rcases hmem' with ⟨_, rfl⟩
      have hres := g1HashLookup_support_inv u hlt hinv.2.1 hinv.2.2.1 hinv.2.2.2 hlk
      exact ⟨by dsimp only; have := hinv.1; have := hres.1; omega,
        hres.2.1, hres.2.2.1, hres.2.2.2.1⟩
    · simp only [hi, ↓reduceIte] at hsupp
      simp only [PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hsupp
      rcases hsupp with ⟨_, rfl⟩
      exact ⟨by have := hinv.1; omega, hinv.2.1, hinv.2.2.1, hinv.2.2.2⟩

private theorem g1Oracle_step_inv {pk : ThresholdRSAPublicKey} [NeZero pk.rsa.N]
    {e qBound jStar : ℕ} (u : (ZMod pk.rsa.N)ˣ) (rawC : List ℕ) (f : Polynomial ℤ) (m : ℕ)
    {rem : ℕ} {req : Bool × List Bool}
    {st : Bool × List (List Bool × (ℕ × (ZMod pk.rsa.N)ˣ × (ZMod pk.rsa.N)ˣ)) × List (List Bool)}
    (hinv : G1TblInv pk.rsa.N e jStar qBound u (rem + 1) st.2.1)
    (hab : st.1 = true → ∃ msg ∈ st.2.2, ∃ r d, (msg, (jStar, r, d)) ∈ st.2.1)
    {ans : List Bool}
    {st' : Bool × List (List Bool × (ℕ × (ZMod pk.rsa.N)ˣ × (ZMod pk.rsa.N)ˣ)) × List (List Bool)}
    (hsupp : (ans, st') ∈ (g1Oracle pk e qBound jStar u rawC f m req st).support) :
    G1TblInv pk.rsa.N e jStar qBound u rem st'.2.1 ∧
      (st'.1 = true → ∃ msg ∈ st'.2.2, ∃ r d, (msg, (jStar, r, d)) ∈ st'.2.1) := by
  refine ⟨g1Oracle_tbl_inv u rawC f m hinv hsupp, fun hs' => ?_⟩
  have hlt : st.2.1.length < qBound := by have := hinv.1; omega
  unfold g1Oracle at hsupp
  cases hq1 : req.1 with
  | true =>
    simp only [hq1, PMF.support_bind] at hsupp
    rcases Set.mem_iUnion₂.mp hsupp with ⟨⟨⟨idx, r, d⟩, tbl'⟩, hlk, hmem'⟩
    simp only [PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem'
    rcases hmem' with ⟨_, rfl⟩
    have hres := g1HashLookup_support_inv u hlt hinv.2.1 hinv.2.2.1 hinv.2.2.2 hlk
    rcases hab hs' with ⟨msg, hm1, r0, d0, hm2⟩
    exact ⟨msg, hm1, r0, d0, hres.2.2.2.2.2.1 _ hm2⟩
  | false =>
    simp only [hq1] at hsupp
    by_cases hi : (signReqDecoder.decode req.2).1 < pk.parties
    · simp only [hi, ↓reduceIte, PMF.support_bind] at hsupp
      rcases Set.mem_iUnion₂.mp hsupp with ⟨⟨⟨idx, r, d⟩, tbl'⟩, hlk, hmem'⟩
      simp only [PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem'
      rcases hmem' with ⟨_, rfl⟩
      have hres := g1HashLookup_support_inv u hlt hinv.2.1 hinv.2.2.1 hinv.2.2.2 hlk
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hs'
      rcases hs' with hs | ⟨hnc, rfl⟩
      · rcases hab hs with ⟨msg, hm1, r0, d0, hm2⟩
        refine ⟨msg, ?_, r0, d0, hres.2.2.2.2.2.1 _ hm2⟩
        by_cases hct : (signReqDecoder.decode req.2).1 ∈ rawC <;> simp [hct, hm1]
      · have hnc' : (signReqDecoder.decode req.2).1 ∉ rawC := by
          simpa [List.contains_iff_mem] using hnc
        exact ⟨(signReqDecoder.decode req.2).2, by simp [hnc'], r, d, hres.2.2.2.2.1⟩
    · simp only [hi, ↓reduceIte] at hsupp
      simp only [PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hsupp
      rcases hsupp with ⟨_, rfl⟩
      exact hab hs'

private theorem realIdxGame_hit_step (parties threshold : ℕ) {qBound jStar : ℕ}
    (desc : RSADesc) [NeZero desc.modulus] (u : (ZMod desc.modulus)ˣ)
    (rawC : List ℕ) (f : Polynomial ℤ) {rem : ℕ} (req : Bool × List Bool)
    (st₂ : Bool × List (List Bool × (ℕ × (ZMod desc.modulus)ˣ × (ZMod desc.modulus)ˣ)) ×
      List (List Bool))
    (hinv : G1TblInv desc.modulus desc.e jStar qBound u (rem + 1) st₂.2.1) :
    let pk : ThresholdRSAPublicKey := ⟨desc.publicKey, parties, threshold⟩
    let strip : List Bool × (ℕ × (ZMod desc.modulus)ˣ × (ZMod desc.modulus)ˣ) →
        List Bool × (ℕ × (ZMod desc.modulus)ˣ) := fun a => (a.1, (a.2.1, a.2.2.2))
    let rep := fun s : Bool × List (List Bool × (ℕ × (ZMod desc.modulus)ˣ × (ZMod desc.modulus)ˣ)) ×
        List (List Bool) => (s.2.1.map strip, s.2.2)
    (g1Oracle pk desc.e qBound jStar u rawC f (safePrimeM desc) req st₂).map
        (fun x => (x.1, rep x.2)) =
      realThresholdOracleIdx pk rawC f (safePrimeM desc) req (rep st₂) := by
  intro pk strip rep
  have hlt : st₂.2.1.length < qBound := by have := hinv.1; omega
  unfold g1Oracle realThresholdOracleIdx
  cases req.1 with
  | true =>
    simp only [PMF.map_bind, PMF.pure_map]
    change _ = (realHashLookupIdx desc.modulus req.2 (st₂.2.1.map strip)).bind _
    rw [← g1HashLookup_to_realIdx (rsaEval_bijective_units desc) u (jStar := jStar) req.2
      st₂.2.1 hlt, PMF.bind_map]
    rfl
  | false =>
    dsimp only
    by_cases hi : (signReqDecoder.decode req.2).1 < pk.parties
    · simp only [hi, ↓reduceIte, PMF.map_bind, PMF.pure_map]
      change _ = (realHashLookupIdx desc.modulus (signReqDecoder.decode req.2).2
        (st₂.2.1.map strip)).bind _
      rw [← g1HashLookup_to_realIdx (rsaEval_bijective_units desc) u (jStar := jStar)
        (signReqDecoder.decode req.2).2 st₂.2.1 hlt, PMF.bind_map]
      rfl
    · simp [hi, rep, PMF.pure_map]

private theorem realIdxGame_hit_eq_g1Game (parties threshold qBound jStar : ℕ) (hq : 1 ≤ qBound)
    (desc : RSADesc) [NeZero desc.modulus] (u : (ZMod desc.modulus)ˣ)
    (A : ThresholdForger) (n : ℕ) (rawC : List ℕ) (f : Polynomial ℤ)
    (corruptedShares : List ThresholdKeyShare)
    (hb : (A.forge n (encProd encThresholdRSAPublicKey (encList encThresholdKeyShare)
      (⟨desc.publicKey, parties, threshold⟩, corruptedShares))).IsQueryBounded (qBound - 1)) :
    ((realIdxGame parties threshold desc A n rawC f corruptedShares).map
        fun x => x.1 && decide (x.2 = jStar)) =
      g1Game parties threshold qBound jStar desc u A n rawC f corruptedShares false := by
  let pk : ThresholdRSAPublicKey := ⟨desc.publicKey, parties, threshold⟩
  let m := safePrimeM desc
  let strip : List Bool × (ℕ × (ZMod desc.modulus)ˣ × (ZMod desc.modulus)ˣ) →
      List Bool × (ℕ × (ZMod desc.modulus)ˣ) := fun a => (a.1, (a.2.1, a.2.2.2))
  let rep := fun st : Bool × List (List Bool × (ℕ × (ZMod desc.modulus)ˣ × (ZMod desc.modulus)ˣ)) ×
      List (List Bool) => (st.2.1.map strip, st.2.2)
  unfold realIdxGame g1Game
  dsimp only [pk, m]
  rw [PMF.map_bind]
  exact probOracleComp_runWith_bisim_bind
    (fun req st => realThresholdOracleIdx ⟨desc.publicKey, parties, threshold⟩ rawC f
      (safePrimeM desc) req st)
    (fun req st => g1Oracle ⟨desc.publicKey, parties, threshold⟩ desc.e qBound jStar u rawC f
      (safePrimeM desc) req st)
    (fun rem st₁ st₂ => G1TblInv desc.modulus desc.e jStar qBound u rem st₂.2.1 ∧ st₁ = rep st₂)
    (fun r s₁ s₂ ⟨⟨h1, h2, h3, h4⟩, hrep⟩ => ⟨⟨by omega, h2, h3, h4⟩, hrep⟩)
    (fun _ => false) (fun _ => false) (fun _ _ _ _ => rfl)
    (fun _ _ h => by simp at h) (fun _ _ h => by simp at h)
    (fun rem req st₁ st₂ ⟨hinv, hrep⟩ _ _ => by
      subst hrep
      dsimp only [pk, m, strip, rep] at hinv st₂ ⊢
      refine ⟨(g1Oracle ⟨desc.publicKey, parties, threshold⟩ desc.e qBound jStar u rawC f
          (safePrimeM desc) req st₂).map (fun x => ((x.1, rep x.2), x)),
        (by simpa only [PMF.map_comp, Function.comp_def] using
          realIdxGame_hit_step parties threshold desc u rawC f req st₂ hinv),
        (by rw [PMF.map_comp]; simp only [Function.comp_def]; exact PMF.map_id _),
        (fun x hx => by
          rw [PMF.support_map] at hx
          rcases hx with ⟨y, hy, rfl⟩
          exact ⟨⟨g1Oracle_tbl_inv (pk := ⟨desc.publicKey, parties, threshold⟩) u rawC f
            (safePrimeM desc) hinv hy, rfl⟩,
            fun _ => rfl⟩)⟩)
    (k₁ := fun p => ((realHashLookupIdx desc.modulus p.1.1 p.2.1).bind fun y =>
      PMF.pure (thresholdVerifyWord pk (y.1.2 : ZMod desc.modulus).val p.1.2 &&
        !p.2.2.contains p.1.1, y.1.1)).map fun x => x.1 && decide (x.2 = jStar))
    (k₂ := fun p => g1Post parties threshold qBound jStar desc u false p.1 p.2)
    (err := PMF.pure false)
    (fun _ _ h => by simp at h) (fun _ _ h => by simp at h)
    (fun out st₁ st₂ ⟨hinv, hrep⟩ _ _ => by
      subst hrep
      dsimp only [pk, strip, rep] at hinv st₂ ⊢
      have hlt : st₂.2.1.length < qBound := by have := hinv.1; omega
      rw [PMF.map_bind]
      change (realHashLookupIdx desc.modulus out.1 (st₂.2.1.map strip)).bind _ = _
      rw [← g1HashLookup_to_realIdx (rsaEval_bijective_units desc) u (jStar := jStar) out.1
        st₂.2.1 hlt, PMF.bind_map]
      unfold g1Post
      simp only [Bool.false_eq_true, ↓reduceIte, PMF.pure_map]; rfl)
    (s₁ := ([], [])) (s₂ := (false, [], []))
    hb ⟨⟨by simp, by simp, by simp, by simp⟩, by simp [rep]⟩

private theorem g1Game_false_le_true (parties threshold qBound jStar : ℕ) (hq : 1 ≤ qBound)
    (desc : RSADesc) [NeZero desc.modulus] (u : (ZMod desc.modulus)ˣ)
    (A : ThresholdForger) (n : ℕ) (rawC : List ℕ) (f : Polynomial ℤ)
    (corruptedShares : List ThresholdKeyShare)
    (hb : (A.forge n (encProd encThresholdRSAPublicKey (encList encThresholdKeyShare)
      (⟨desc.publicKey, parties, threshold⟩, corruptedShares))).IsQueryBounded (qBound - 1)) :
    (g1Game parties threshold qBound jStar desc u A n rawC f corruptedShares false) true ≤
      (g1Game parties threshold qBound jStar desc u A n rawC f corruptedShares true) true := by
  let pk : ThresholdRSAPublicKey := ⟨desc.publicKey, parties, threshold⟩
  let m := safePrimeM desc
  have hinv := probOracleComp_runWith_invariant
    (fun req st => g1Oracle pk desc.e qBound jStar u rawC f m req st)
    (fun rem st => G1TblInv desc.modulus desc.e jStar qBound u rem st.2.1 ∧
      (st.1 = true → ∃ msg ∈ st.2.2, ∃ r d, (msg, (jStar, r, d)) ∈ st.2.1))
    (fun r s hs => ⟨⟨by have := hs.1.1; omega, hs.1.2.1, hs.1.2.2.1, hs.1.2.2.2⟩, hs.2⟩)
    (fun rem req s hs ans s' hsupp =>
      g1Oracle_step_inv (pk := pk) u rawC f m hs.1 hs.2 hsupp)
    hb (s := (false, [], [])) ⟨⟨by simp, by simp, by simp, by simp⟩, by simp⟩
  refine pmf_bind_true_le_of_support _ fun ⟨out, st'⟩ hmem => ?_
  rcases hinv out st' hmem with ⟨htbl, hab⟩
  have hlt : st'.2.1.length < qBound := by have := htbl.1; omega
  unfold g1Post
  refine pmf_bind_true_le_of_support _ fun ⟨⟨idx, r, d⟩, tbl'⟩ hlk => ?_
  have hres := g1HashLookup_support_inv u hlt htbl.2.1 htbl.2.2.1 htbl.2.2.2 hlk
  cases hs1 : st'.1
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.and_true, PMF.pure_apply]
    cases thresholdVerifyWord pk (d : ZMod desc.modulus).val out.2 <;>
      cases st'.2.2.contains out.1 <;> cases decide (idx = jStar) <;> simp
  · rcases hab hs1 with ⟨msg, hm1, r0, d0, hm2⟩
    have hm2' := hres.2.2.2.2.2.1 _ hm2
    have hneq : (!st'.2.2.contains out.1 && decide (idx = jStar)) = false := by
      by_contra hc
      rw [Bool.not_eq_false] at hc
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hc
      have heq := hres.2.2.1 _ hres.2.2.2.2.1 _ hm2' (by simpa using hc.2)
      rw [heq] at hc
      simp [hm1] at hc
    simp only [↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.and_false, Bool.false_and]
    rw [Bool.and_assoc, hneq, Bool.and_false]

private noncomputable def simHashLookupPMF (sampleUnit : ℕ → ℕ → PMF ℕ)
    (n N e y qBound jStar : ℕ) (msg : List Bool) (table : List SimEntry) :
    PMF (((ℕ × ℕ) × ℕ) × List SimEntry) :=
  match table.find? fun entry => entry.1 == msg with
  | some entry => PMF.pure (entry.2, table)
  | none =>
    if qBound ≤ table.length then
      PMF.pure (((0, 1 % N), 1 % N), table)
    else (sampleUnit n N).bind fun r0 =>
      let idx := table.length
      let r := unitOrOne N r0
      let rPow := powMod N r e
      let d := if idx == jStar then rPow * y % N else rPow
      PMF.pure (((idx, r), d), (msg, ((idx, r), d)) :: table)

private noncomputable def simThresholdHandlerPMF (sampleUnit : ℕ → ℕ → PMF ℕ)
    (ctx : SimOracleCtx) (req : Bool × List Bool) (st : SimOracleState) :
    PMF (List Bool × SimOracleState) :=
  let pk := ctx.1.1.1
  let y := ctx.1.1.2
  let n := ctx.1.2.1
  let qBound := ctx.1.2.2
  let rawC := ctx.2.1
  let simShares := ctx.2.2.1
  let jStar := ctx.2.2.2
  if !(1 < pk.rsa.N) then PMF.pure ([], st)
  else match req.1 with
  | true => (simHashLookupPMF sampleUnit n pk.rsa.N pk.rsa.e y qBound jStar req.2 st.2).bind
      fun res => PMF.pure (encNat res.1.2, (st.1, res.2))
  | false =>
    let (i, msg) := signReqDecoder.decode req.2
    if i < pk.parties then
      if st.1 then PMF.pure ([], st)
      else (simHashLookupPMF sampleUnit n pk.rsa.N pk.rsa.e y qBound jStar msg st.2).bind
        fun res =>
          if rawC.contains i then
            let sk : ThresholdKeyShare := ⟨i, findKeyShareVal simShares i⟩
            PMF.pure (encThresholdPartialSig (thresholdPartialSignWord pk sk res.1.2),
              (false, res.2))
          else if res.1.1.1 == jStar then
            PMF.pure ([], (true, res.2))
          else
            let psig := thresholdSimPartialWord pk simShares res.1.2 res.1.1.2 i
            PMF.pure (encThresholdPartialSig psig, (false, res.2))
    else PMF.pure ([], st)

private noncomputable def simGamePMF (sampleUnit : ℕ → ℕ → PMF ℕ) (ctx : SimOracleCtx)
    (prog : FunctionOracleComp Bool (List Bool × ThresholdRSASig)) : Game :=
  (ProbOracleComp.runWith (simThresholdHandlerPMF sampleUnit ctx) prog (false, [])).bind fun x =>
    if x.2.1 then PMF.pure false
    else (simHashLookupPMF sampleUnit ctx.1.2.1 ctx.1.1.1.rsa.N ctx.1.1.1.rsa.e ctx.1.1.2
      ctx.1.2.2 ctx.2.2.2 x.1.1 x.2.2).bind fun lk =>
      PMF.pure (thresholdVerifyWord ctx.1.1.1 lk.1.2 x.1.2 && lk.1.1.1 == ctx.2.2.2)

private noncomputable def idealUnitPMF (_ N : ℕ) : PMF ℕ :=
  if hN : 0 < N then
    have : NeZero N := ⟨hN.ne'⟩
    (PMF.uniformOfFintype (ZMod N)ˣ).map fun r : (ZMod N)ˣ => (r : ZMod N).val
  else PMF.pure 0

private noncomputable def realUnitPMF (k N : ℕ) : PMF ℕ :=
  ProbComp.eval (ProbComp.sampleModNat (k + (encNat N).length) N)

private theorem simHashLookup_eval_eq (n N e y qBound jStar : ℕ) (msg : List Bool)
    (table : List SimEntry) :
    ProbComp.eval (simHashLookup (fun k N => ProbComp.sampleModNat (k + (encNat N).length) N)
      n N e y qBound jStar msg table) =
      simHashLookupPMF realUnitPMF n N e y qBound jStar msg table := by
  unfold simHashLookup simHashLookupPMF realUnitPMF
  cases table.find? fun entry => entry.1 == msg with
  | some _ => simp
  | none =>
    dsimp only
    by_cases hlen : qBound ≤ table.length
    · simp [hlen]
    · simp only [hlen, ↓reduceIte]
      rw [ProbComp.eval_bind]
      simp only [ProbComp.eval_pure]

private theorem simThresholdHandler_eval_eq (ctx : SimOracleCtx) (req : Bool × List Bool)
    (st : SimOracleState) :
    ProbComp.eval (simThresholdHandler
      (fun k N => ProbComp.sampleModNat (k + (encNat N).length) N) ctx req st) =
      simThresholdHandlerPMF realUnitPMF ctx req st := by
  unfold simThresholdHandler simThresholdHandlerPMF
  dsimp only
  by_cases hN : (!(1 < ctx.1.1.1.rsa.N)) = true
  · simp [hN]
  · simp only [hN, Bool.false_eq_true, ↓reduceIte]
    cases req.1 with
    | true =>
      rw [ProbComp.eval_bind, simHashLookup_eval_eq]
      simp [ProbComp.eval_pure]
    | false =>
      dsimp only
      by_cases hi : (signReqDecoder.decode req.2).1 < ctx.1.1.1.parties
      · simp only [hi, ↓reduceIte]
        cases hst : st.1
        · simp only [Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind,
            simHashLookup_eval_eq]
          refine PMF.bind_congr_on_support _ _ _ fun res _ => ?_
          by_cases hc : ctx.2.1.contains (signReqDecoder.decode req.2).1
          · simp only [hc, ↓reduceIte, ProbComp.eval_pure]
          · simp only [hc, Bool.false_eq_true, ↓reduceIte]
            cases hidx : res.1.1.1 == ctx.2.2.2 <;> simp [ProbComp.eval_pure]
        · simp
      · simp [hi]

private noncomputable def g1ToSimEntry {N : ℕ}
    (e : List Bool × (ℕ × (ZMod N)ˣ × (ZMod N)ˣ)) : SimEntry :=
  (e.1, ((e.2.1, (e.2.2.1 : ZMod N).val), (e.2.2.2 : ZMod N).val))

private theorem g1HashLookup_to_idealSim {N e qBound jStar n : ℕ} [NeZero N] (hN : 0 < N)
    (u : (ZMod N)ˣ) (msg : List Bool)
    (tbl : List (List Bool × (ℕ × (ZMod N)ˣ × (ZMod N)ˣ))) (hlt : tbl.length < qBound) :
    (g1HashLookup N e qBound jStar u msg tbl).map
        (fun x => (((x.1.1, (x.1.2.1 : ZMod N).val), (x.1.2.2 : ZMod N).val),
          x.2.map g1ToSimEntry)) =
      simHashLookupPMF idealUnitPMF n N e ((u ^ e : (ZMod N)ˣ) : ZMod N).val qBound jStar
        msg (tbl.map g1ToSimEntry) := by
  unfold g1HashLookup simHashLookupPMF
  rw [find?_map_fst tbl g1ToSimEntry (fun _ => rfl) msg]
  cases tbl.find? fun a => a.1 == msg with
  | some ent => simp [g1ToSimEntry]
  | none =>
    simp only [List.length_map,
      ite_eq_right (fun h => False.elim ((by omega : ¬ qBound ≤ tbl.length) h))]
    simp only [idealUnitPMF, hN, ↓reduceDIte, PMF.map_bind, PMF.pure_map, PMF.bind_map,
      Function.comp_def]
    refine PMF.bind_congr_on_support _ _ _ fun r _ => ?_
    have hun : unitOrOne N (r : ZMod N).val = (r : ZMod N).val := unitOrOne_val_coe_unit r
    have hpow : powMod N (r : ZMod N).val e = ((r ^ e : (ZMod N)ˣ) : ZMod N).val :=
      powMod_units_val r
    cases hjd : tbl.length == jStar
    · simp [hun, hpow, g1ToSimEntry]
    · simp only [hun, hpow, ↓reduceIte, mul_pow]
      have hval : (((r ^ e : (ZMod N)ˣ) : ZMod N).val *
          ((u ^ e : (ZMod N)ˣ) : ZMod N).val) % N =
          (((r ^ e * u ^ e : (ZMod N)ˣ) : ZMod N).val) := by
        rw [← ZMod.val_natCast N (((r ^ e : (ZMod N)ˣ) : ZMod N).val *
          ((u ^ e : (ZMod N)ˣ) : ZMod N).val), Nat.cast_mul, ZMod.natCast_zmod_val,
          ZMod.natCast_zmod_val]
        rfl
      rw [hval]
      simp only [List.map_cons, g1ToSimEntry]

private theorem g1Oracle_to_idealSim_step {parties threshold qBound jStar : ℕ}
    {desc : RSADesc} (w : SafePrimeRSAWitness parties threshold desc) [NeZero desc.modulus]
    (hN1 : 1 < desc.modulus) (u : (ZMod desc.modulus)ˣ) (n : ℕ) (rawC C' : List ℕ)
    (hC'_nodup : C'.Nodup) (hC'_lt : ∀ c ∈ C', c < parties) (hlen : C'.length = threshold - 1)
    (hsub : ∀ c ∈ rawC, c ∈ C') (rawShares : List ℤ) (hrs : rawShares.length = threshold - 1)
    {rem : ℕ} (req : Bool × List Bool)
    (st₁ : Bool × List (List Bool × (ℕ × (ZMod desc.modulus)ˣ × (ZMod desc.modulus)ˣ)) ×
      List (List Bool))
    (hinv : G1TblInv desc.modulus desc.e jStar qBound u (rem + 1) st₁.2.1) (hb1 : st₁.1 = false) :
    let pk : ThresholdRSAPublicKey := ⟨desc.publicKey, parties, threshold⟩
    let simShares := simSharesOf C' rawShares
    let ctx : SimOracleCtx := (((pk, ((u ^ desc.e : (ZMod desc.modulus)ˣ) : ZMod desc.modulus).val),
      (n, qBound)), (rawC, simShares, jStar))
    let f := shamirPolyOf w C' hC'_nodup hC'_lt hlen rawShares hrs
    let rep := fun s : Bool × List (List Bool × (ℕ × (ZMod desc.modulus)ˣ × (ZMod desc.modulus)ˣ)) ×
        List (List Bool) => (s.1, s.2.1.map g1ToSimEntry)
    (g1Oracle pk desc.e qBound jStar u rawC f (safePrimeM desc) req st₁).map
        (fun x => (if x.2.1 then [] else x.1, rep x.2)) =
      simThresholdHandlerPMF idealUnitPMF ctx req (rep st₁) := by
  intro pk simShares ctx f rep
  have hN0 : 0 < desc.modulus := by omega
  have hnotN1 : ¬ (!(1 < pk.rsa.N)) := by simp [pk]; omega
  have hlt : st₁.2.1.length < qBound := by have := hinv.1; omega
  unfold g1Oracle simThresholdHandlerPMF
  dsimp only [ctx]
  rw [ite_eq_right (fun h => False.elim (hnotN1 h))]
  cases req.1 with
  | true =>
    dsimp only [pk]
    simp only [PMF.map_bind, PMF.pure_map, hb1, Bool.false_eq_true, ↓reduceIte]
    change _ = (simHashLookupPMF idealUnitPMF n desc.modulus desc.e _ qBound jStar req.2
      (st₁.2.1.map g1ToSimEntry)).bind _
    rw [← g1HashLookup_to_idealSim hN0 u req.2 st₁.2.1 hlt, PMF.bind_map]
    simp only [Function.comp_def, rep, hb1]
  | false =>
    dsimp only
    by_cases hi : (signReqDecoder.decode req.2).1 < pk.parties
    · simp only [hi, ↓reduceIte, rep, hb1, Bool.false_eq_true, PMF.map_bind, PMF.pure_map]
      change _ = (simHashLookupPMF idealUnitPMF n desc.modulus desc.e _ qBound jStar
        (signReqDecoder.decode req.2).2 (st₁.2.1.map g1ToSimEntry)).bind _
      rw [← g1HashLookup_to_idealSim hN0 u (signReqDecoder.decode req.2).2 st₁.2.1 hlt,
        PMF.bind_map]
      refine PMF.bind_congr_on_support _ _ _ fun ⟨⟨idx, r, d⟩, tbl'⟩ hx => ?_
      simp only [Function.comp_def]
      have hd_eq := (g1HashLookup_support_inv u hlt hinv.2.1 hinv.2.2.1 hinv.2.2.2 hx).2.2.2.2.2.2
      dsimp only at hd_eq
      by_cases hc : rawC.contains (signReqDecoder.decode req.2).1
      · simp only [hc, ↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.false_and,
          Bool.false_or]
        congr 2; congr 1; rw [w.m_eq]
        exact partialSignWord_eq_of_modEq w pk rfl rfl (signReqDecoder.decode req.2).1
          ((Int.mod_modEq _ _).trans (findKeyShareVal_mem_simSharesOf w C' hC'_nodup hC'_lt hlen
            rawShares hrs (hsub _ (List.contains_iff_mem.mp hc))).symm) d
      · simp only [hc, Bool.false_eq_true, ↓reduceIte, Bool.false_or, Bool.not_false,
          Bool.true_and]
        by_cases hidx : idx = jStar
        · simp [hidx]
        · have hbeq : (idx == jStar) = false := beq_false_of_ne hidx
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
          congr 2; congr 1; rw [w.m_eq]
          exact (simPartialWord_eq_partialSignWord w pk rfl rfl C' hC'_nodup hC'_lt hlen
            rawShares hrs r d (by simp [hd_eq, hbeq]) _).symm
    · simp [hi, rep, hb1]

private theorem g1Oracle_preserves_bad (pk : ThresholdRSAPublicKey) [NeZero pk.rsa.N]
    (e qBound jStar : ℕ) (u : (ZMod pk.rsa.N)ˣ) (rawC : List ℕ) (f : Polynomial ℤ) (m : ℕ)
    (req : Bool × List Bool)
    (st₁ : Bool × List (List Bool × (ℕ × (ZMod pk.rsa.N)ˣ × (ZMod pk.rsa.N)ˣ)) ×
      List (List Bool))
    (hs : st₁.1 = true)
    (x : List Bool × Bool × List (List Bool × (ℕ × (ZMod pk.rsa.N)ˣ × (ZMod pk.rsa.N)ˣ)) ×
      List (List Bool))
    (hx : x ∈ (g1Oracle pk e qBound jStar u rawC f m req st₁).support) :
    x.2.1 = true := by
  unfold g1Oracle at hx
  cases hq1 : req.1 with
  | true =>
    simp only [hq1, PMF.support_bind] at hx
    rcases Set.mem_iUnion₂.mp hx with ⟨_, _, hx'⟩
    simp only [PMF.support_pure, Set.mem_singleton_iff] at hx'
    rcases hx' with rfl; exact hs
  | false =>
    simp only [hq1] at hx
    by_cases hi : (signReqDecoder.decode req.2).1 < pk.parties
    · simp only [hi, ↓reduceIte, PMF.support_bind] at hx
      rcases Set.mem_iUnion₂.mp hx with ⟨_, _, hx'⟩
      simp only [PMF.support_pure, Set.mem_singleton_iff] at hx'
      rcases hx' with rfl; simp [hs]
    · simp only [hi, ↓reduceIte, PMF.support_pure, Set.mem_singleton_iff] at hx
      rcases hx with rfl; exact hs

private theorem simThresholdHandler_preserves_bad (N : ℕ) (hN1 : 1 < N) (ctx : SimOracleCtx)
    (hN_eq : ctx.1.1.1.rsa.N = N) (req : Bool × List Bool) (st₂ : SimOracleState)
    (hs : st₂.1 = true) (x : List Bool × SimOracleState)
    (hx : x ∈ (simThresholdHandlerPMF idealUnitPMF ctx req st₂).support) :
    x.2.1 = true := by
  have hnotN1 : (!decide (1 < ctx.1.1.1.rsa.N)) = false := by simp [hN_eq, hN1]
  unfold simThresholdHandlerPMF at hx
  dsimp only at hx
  simp only [hnotN1, Bool.false_eq_true, ↓reduceIte] at hx
  cases hq1 : req.1 with
  | true =>
    simp only [hq1, PMF.support_bind] at hx
    rcases Set.mem_iUnion₂.mp hx with ⟨_, _, hx'⟩
    simp only [PMF.support_pure, Set.mem_singleton_iff] at hx'
    rcases hx' with rfl; exact hs
  | false =>
    simp only [hq1] at hx
    by_cases hi : (signReqDecoder.decode req.2).1 < ctx.1.1.1.parties
    · simp only [hi, ↓reduceIte, hs, PMF.support_pure, Set.mem_singleton_iff] at hx
      rcases hx with rfl; exact hs
    · simp only [hi, ↓reduceIte, PMF.support_pure, Set.mem_singleton_iff] at hx
      rcases hx with rfl; exact hs

private theorem g1Game_true_eq_simGame_ideal (parties threshold qBound jStar : ℕ)
    (hq : 1 ≤ qBound) {desc : RSADesc} (w : SafePrimeRSAWitness parties threshold desc)
    [NeZero desc.modulus] (hN1 : 1 < desc.modulus) (u : (ZMod desc.modulus)ˣ)
    (A : ThresholdForger) (n : ℕ) (rawC C' : List ℕ)
    (hC'_nodup : C'.Nodup) (hC'_lt : ∀ c ∈ C', c < parties) (hlen : C'.length = threshold - 1)
    (hsub : ∀ c ∈ rawC, c ∈ C') (rawShares : List ℤ) (hrs : rawShares.length = threshold - 1)
    (hb : (A.forge n (encProd encThresholdRSAPublicKey (encList encThresholdKeyShare)
      (⟨desc.publicKey, parties, threshold⟩,
        rawC.map fun c => ⟨c, findKeyShareVal (simSharesOf C' rawShares) c⟩))).IsQueryBounded
      (qBound - 1)) :
    let pk : ThresholdRSAPublicKey := ⟨desc.publicKey, parties, threshold⟩
    let simShares := simSharesOf C' rawShares
    let ctx : SimOracleCtx := (((pk, ((u ^ desc.e : (ZMod desc.modulus)ˣ) : ZMod desc.modulus).val),
      (n, qBound)), (rawC, simShares, jStar))
    let f := shamirPolyOf w C' hC'_nodup hC'_lt hlen rawShares hrs
    let corruptedShares := rawC.map fun c => ⟨c, findKeyShareVal simShares c⟩
    let input := encProd encThresholdRSAPublicKey (encList encThresholdKeyShare)
      (pk, corruptedShares)
    g1Game parties threshold qBound jStar desc u A n rawC f corruptedShares true =
      simGamePMF idealUnitPMF ctx (A.forge n input) := by
  intro pk simShares ctx f corruptedShares input
  have hN0 : 0 < desc.modulus := by omega
  let rep := fun st : Bool × List (List Bool × (ℕ × (ZMod desc.modulus)ˣ ×
      (ZMod desc.modulus)ˣ)) × List (List Bool) => (st.1, st.2.1.map g1ToSimEntry)
  refine probOracleComp_runWith_bisim_bind
    (fun req st => g1Oracle pk desc.e qBound jStar u rawC f (safePrimeM desc) req st)
    (simThresholdHandlerPMF idealUnitPMF ctx)
    (fun rem st₁ st₂ => st₁.1 = st₂.1 ∧ (st₁.1 = false →
      G1TblInv desc.modulus desc.e jStar qBound u rem st₁.2.1 ∧ st₂.2 = st₁.2.1.map g1ToSimEntry))
    (fun r s₁ s₂ ⟨h1, h2⟩ => ⟨h1, fun hf => ⟨⟨by have := (h2 hf).1.1; omega,
      (h2 hf).1.2.1, (h2 hf).1.2.2.1, (h2 hf).1.2.2.2⟩, (h2 hf).2⟩⟩)
    Prod.fst Prod.fst (fun _ _ _ h => h.1)
    (fun req st₁ hs x hx =>
      g1Oracle_preserves_bad pk desc.e qBound jStar u rawC f _ req st₁ hs x hx)
    (fun req st₂ hs x hx =>
      simThresholdHandler_preserves_bad desc.modulus hN1 ctx rfl req st₂ hs x hx)
    (fun rem req st₁ st₂ ⟨hst12, hinv⟩ hb1 _ => by
      rcases hinv hb1 with ⟨htbl, hrep⟩
      dsimp only [pk, ctx, f, simShares, rep] at htbl hrep st₁ ⊢
      have hst2_eq : st₂ = (st₁.1, List.map g1ToSimEntry st₁.2.1) :=
        Prod.ext hst12.symm hrep
      refine ⟨(g1Oracle ⟨desc.publicKey, parties, threshold⟩ desc.e qBound jStar u rawC
          (shamirPolyOf w C' hC'_nodup hC'_lt hlen rawShares hrs) (safePrimeM desc) req st₁).map
          (fun x => (x, (if x.2.1 then [] else x.1, rep x.2))),
        (by rw [PMF.map_comp]; simp only [Function.comp_def]; exact PMF.map_id _),
        (by
          rw [hst2_eq]
          simpa only [PMF.map_comp, Function.comp_def, rep] using
            (g1Oracle_to_idealSim_step w hN1 u n rawC C' hC'_nodup hC'_lt hlen hsub rawShares hrs
              req st₁ htbl hb1)),
        (fun x hx => by
          rw [PMF.support_map] at hx
          rcases hx with ⟨y, hy, rfl⟩
          have hst := g1Oracle_step_inv (pk := ⟨desc.publicKey, parties, threshold⟩) u rawC
            (shamirPolyOf w C' hC'_nodup hC'_lt hlen rawShares hrs) (safePrimeM desc)
            htbl (fun h => by simp [hb1] at h) hy
          exact ⟨⟨rfl, fun _ => ⟨hst.1, rfl⟩⟩, fun h => by dsimp only at h; simp [h]⟩)⟩)
    (k₁ := fun p => g1Post parties threshold qBound jStar desc u true p.1 p.2)
    (k₂ := fun x => if x.2.1 then PMF.pure false else
      (simHashLookupPMF idealUnitPMF n desc.modulus desc.e
        ((u ^ desc.e : (ZMod desc.modulus)ˣ) : ZMod desc.modulus).val qBound jStar x.1.1
        x.2.2).bind fun lk =>
        PMF.pure (thresholdVerifyWord pk lk.1.2 x.1.2 && lk.1.1.1 == jStar))
    (err := PMF.pure false)
    (fun out st₁ h => by
      unfold g1Post
      simp only [h, ↓reduceIte, Bool.not_true, Bool.and_false, Bool.false_and]
      exact PMF.bind_const _ _)
    (fun out st₂ h => by simp [h])
    (fun out st₁ st₂ ⟨_, hinv⟩ hb1 hb2 => by
      rcases hinv hb1 with ⟨htbl, hrep⟩
      have hlt : st₁.2.1.length < qBound := by have := htbl.1; omega
      dsimp only [pk] at hlt ⊢
      unfold g1Post
      simp only [hb1, ↓reduceIte, Bool.not_false, Bool.and_true, hb2, Bool.false_eq_true]
      rw [hrep, ← g1HashLookup_to_idealSim hN0 u out.1 st₁.2.1 hlt, PMF.bind_map]
      rfl)
    hb ⟨rfl, fun _ => ⟨⟨by simp, by simp, by simp, by simp⟩, rfl⟩⟩

private theorem simHashLookupPMF_closeTo (n N e y qBound jStar : ℕ) (msg : List Bool)
    (tbl : List SimEntry) {ε : ℝ≥0∞} (hs : CloseTo (idealUnitPMF n N) (realUnitPMF n N) ε) :
    CloseTo (simHashLookupPMF idealUnitPMF n N e y qBound jStar msg tbl)
      (simHashLookupPMF realUnitPMF n N e y qBound jStar msg tbl) ε := by
  unfold simHashLookupPMF
  cases tbl.find? fun entry => entry.1 == msg with
  | some entry => exact (CloseTo.refl _).mono bot_le
  | none =>
    split_ifs
    · exact (CloseTo.refl _).mono bot_le
    · exact CloseTo.bind_left hs _

private theorem simThresholdHandlerPMF_closeTo (ctx : SimOracleCtx) (req : Bool × List Bool)
    (st : SimOracleState) {ε : ℝ≥0∞}
    (hs : CloseTo (idealUnitPMF ctx.1.2.1 ctx.1.1.1.rsa.N)
      (realUnitPMF ctx.1.2.1 ctx.1.1.1.rsa.N) ε) :
    CloseTo (simThresholdHandlerPMF idealUnitPMF ctx req st)
      (simThresholdHandlerPMF realUnitPMF ctx req st) ε := by
  unfold simThresholdHandlerPMF
  dsimp only
  by_cases hN : (!(1 < ctx.1.1.1.rsa.N)) = true
  · simp only [hN, ↓reduceIte]; exact (CloseTo.refl _).mono bot_le
  · simp only [hN, Bool.false_eq_true, ↓reduceIte]
    cases req.1 with
    | true =>
      exact CloseTo.bind_left (simHashLookupPMF_closeTo _ _ _ _ _ _ _ _ hs) _
    | false =>
      dsimp only
      by_cases hi : (signReqDecoder.decode req.2).1 < ctx.1.1.1.parties
      · simp only [hi, ↓reduceIte]
        cases hst : st.1
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact CloseTo.bind_left (simHashLookupPMF_closeTo _ _ _ _ _ _ _ _ hs) _
        · simp only [↓reduceIte]; exact (CloseTo.refl _).mono bot_le
      · simp only [hi, ↓reduceIte]; exact (CloseTo.refl _).mono bot_le

private theorem simGame_ideal_le_sample {n qBound : ℕ} (hq : 1 ≤ qBound) {desc : RSADesc}
    (hps : n ≤ desc.p.size) (hqs : n ≤ desc.q.size) (hN : 0 < desc.modulus)
    (ctx : SimOracleCtx) (hctxN : ctx.1.1.1.rsa.N = desc.modulus) (hctxn : ctx.1.2.1 = n)
    (prog : FunctionOracleComp Bool (List Bool × ThresholdRSASig))
    (hb : prog.IsQueryBounded (qBound - 1)) :
    (simGamePMF idealUnitPMF ctx prog) true ≤
      (simGamePMF realUnitPMF ctx prog) true + ((qBound * 5 : ℕ) : ℝ≥0∞) / 2 ^ n := by
  have : NeZero desc.modulus := ⟨hN.ne'⟩
  have hunit : CloseTo (idealUnitPMF ctx.1.2.1 ctx.1.1.1.rsa.N)
      (realUnitPMF ctx.1.2.1 ctx.1.1.1.rsa.N) ((5 : ℝ≥0∞) / 2 ^ n) := by
    rw [hctxn, hctxN]
    unfold idealUnitPMF realUnitPMF
    simp only [hN, ↓reduceDIte]
    exact (closeTo_sampleModNat_units desc.hp desc.hq desc.hpq hps hqs).symm
  have hrun : CloseTo (ProbOracleComp.runWith (simThresholdHandlerPMF idealUnitPMF ctx) prog
        (false, []))
      (ProbOracleComp.runWith (simThresholdHandlerPMF realUnitPMF ctx) prog (false, []))
      (((qBound - 1 : ℕ) : ℝ≥0∞) * ((5 : ℝ≥0∞) / 2 ^ n)) := by
    refine OracleComp.IsCostBounded.closeTo_runWith hb (fun q st => ?_) (false, [])
    rcases q with m | req
    · simp only [Sum.elim_inl, Nat.cast_zero, zero_mul]
      exact CloseTo.refl _
    · simp only [Sum.elim_inr, Nat.cast_one, one_mul]
      exact simThresholdHandlerPMF_closeTo ctx req st hunit
  have hpost : ∀ x ∈ (ProbOracleComp.runWith (simThresholdHandlerPMF realUnitPMF ctx) prog
        (false, [])).support,
      CloseTo
        (if x.2.1 then PMF.pure false else (simHashLookupPMF idealUnitPMF ctx.1.2.1
          ctx.1.1.1.rsa.N ctx.1.1.1.rsa.e ctx.1.1.2 ctx.1.2.2 ctx.2.2.2 x.1.1 x.2.2).bind
          fun lk => PMF.pure (thresholdVerifyWord ctx.1.1.1 lk.1.2 x.1.2 &&
            (lk.1.1.1 == ctx.2.2.2)))
        (if x.2.1 then PMF.pure false else (simHashLookupPMF realUnitPMF ctx.1.2.1
          ctx.1.1.1.rsa.N ctx.1.1.1.rsa.e ctx.1.1.2 ctx.1.2.2 ctx.2.2.2 x.1.1 x.2.2).bind
          fun lk => PMF.pure (thresholdVerifyWord ctx.1.1.1 lk.1.2 x.1.2 &&
            (lk.1.1.1 == ctx.2.2.2)))
        ((5 : ℝ≥0∞) / 2 ^ n) := by
    intro x _
    split_ifs
    · exact (CloseTo.refl _).mono bot_le
    · exact CloseTo.bind_left (simHashLookupPMF_closeTo _ _ _ _ _ _ _ _ hunit) _
  have hgame : CloseTo (simGamePMF idealUnitPMF ctx prog) (simGamePMF realUnitPMF ctx prog)
      ((qBound : ℝ≥0∞) * ((5 : ℝ≥0∞) / 2 ^ n)) := by
    have hq_eq : ((qBound - 1 : ℕ) : ℝ≥0∞) * ((5 : ℝ≥0∞) / 2 ^ n) + (5 : ℝ≥0∞) / 2 ^ n =
        (qBound : ℝ≥0∞) * ((5 : ℝ≥0∞) / 2 ^ n) := by
      have hqb : ((qBound - 1 : ℕ) : ℝ≥0∞) + 1 = qBound := by
        exact_mod_cast Nat.sub_add_cancel hq
      rw [← hqb, add_mul, one_mul]
    rw [← hq_eq]
    exact hrun.bind hpost
  have hle := pmf_map_true_le_of_closeTo hgame id
  simp only [PMF.map_id] at hle
  have hmul : (qBound : ℝ≥0∞) * ((5 : ℝ≥0∞) / 2 ^ n) = ((qBound * 5 : ℕ) : ℝ≥0∞) / 2 ^ n := by
    rw [Nat.cast_mul, mul_div_assoc]; rfl
  rwa [hmul] at hle

private def SimTableInv (N e y qBound jStar : ℕ) (rem : ℕ) (st : SimOracleState) : Prop :=
  st.2.length + rem ≤ qBound - 1 ∧
  ∀ ent ∈ st.2, ent.2.1.1 < qBound ∧ ent.2.1.2 < N ∧ ent.2.1.2.Coprime N ∧
    ent.2.2 = if ent.2.1.1 == jStar then powMod N ent.2.1.2 e * y % N else powMod N ent.2.1.2 e

private theorem simHashLookupPMF_real_inv {n N e y qBound jStar : ℕ} (hN : 1 < N)
    {msg : List Bool} {tbl : List SimEntry} (hlt : tbl.length < qBound)
    (hall : ∀ ent ∈ tbl, ent.2.1.1 < qBound ∧ ent.2.1.2 < N ∧ ent.2.1.2.Coprime N ∧
      ent.2.2 = if ent.2.1.1 == jStar then powMod N ent.2.1.2 e * y % N else powMod N ent.2.1.2 e)
    {res : (ℕ × ℕ) × ℕ} {tbl' : List SimEntry}
    (hsupp : (res, tbl') ∈ (simHashLookupPMF realUnitPMF n N e y qBound jStar msg tbl).support) :
    res.1.1 < qBound ∧ res.1.2 < N ∧ res.1.2.Coprime N ∧
      res.2 = (if res.1.1 == jStar then powMod N res.1.2 e * y % N else powMod N res.1.2 e) ∧
      tbl'.length ≤ tbl.length + 1 ∧
      ∀ ent ∈ tbl', ent.2.1.1 < qBound ∧ ent.2.1.2 < N ∧ ent.2.1.2.Coprime N ∧
        ent.2.2 =
          if ent.2.1.1 == jStar then powMod N ent.2.1.2 e * y % N else powMod N ent.2.1.2 e := by
  unfold simHashLookupPMF realUnitPMF at hsupp
  split at hsupp
  · next ent he =>
    simp only [PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hsupp
    rcases hsupp with ⟨rfl, rfl⟩
    have hs := hall ent (List.mem_of_find?_eq_some he)
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2, by omega, hall⟩
  · rw [ite_eq_right (fun h => False.elim ((by omega : ¬ qBound ≤ tbl.length) h)),
      PMF.support_bind] at hsupp
    rcases Set.mem_iUnion₂.mp hsupp with ⟨r0, hr0, hsupp'⟩
    simp only [PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hsupp'
    rcases hsupp' with ⟨rfl, rfl⟩
    have hr0_lt : r0 < N := by
      simp only [ProbComp.sampleModNat, ProbComp.eval_map, PMF.support_map, Set.mem_image] at hr0
      rcases hr0 with ⟨x, _, rfl⟩
      exact Nat.mod_lt _ (by omega)
    have hr_lt := unitOrOne_lt hN hr0_lt
    have hr_cop := coprime_unitOrOne N r0
    refine ⟨by dsimp only; omega, hr_lt, hr_cop, rfl, by simp, fun ent hent => ?_⟩
    rcases List.mem_cons.mp hent with rfl | h0
    · exact ⟨by dsimp only; omega, hr_lt, hr_cop, rfl⟩
    · exact hall ent h0

private theorem simThresholdHandler_real_inv (ctx : SimOracleCtx) (hN : 1 < ctx.1.1.1.rsa.N) :
    ∀ {program : FunctionOracleComp Bool (List Bool × ThresholdRSASig)} {rem : ℕ},
      rem ≤ ctx.1.2.2 - 1 → program.IsQueryBounded rem →
      ∀ a s', (a, s') ∈ (ProbOracleComp.runWith (simThresholdHandlerPMF realUnitPMF ctx)
          program (false, [])).support →
        SimTableInv ctx.1.1.1.rsa.N ctx.1.1.1.rsa.e ctx.1.1.2 ctx.1.2.2 ctx.2.2.2 0 s' := by
  have hstep : ∀ rem req s,
      SimTableInv ctx.1.1.1.rsa.N ctx.1.1.1.rsa.e ctx.1.1.2 ctx.1.2.2 ctx.2.2.2 (rem + 1) s →
      ∀ ans s', (ans, s') ∈ (simThresholdHandlerPMF realUnitPMF ctx req s).support →
      SimTableInv ctx.1.1.1.rsa.N ctx.1.1.1.rsa.e ctx.1.1.2 ctx.1.2.2 ctx.2.2.2 rem s' := by
    intro rem req s hs ans s' hsupp
    have hnotN1 : (!decide (1 < ctx.1.1.1.rsa.N)) = false := by simp [hN]
    unfold simThresholdHandlerPMF at hsupp
    dsimp only at hsupp
    simp only [hnotN1, Bool.false_eq_true, ↓reduceIte] at hsupp
    cases hq1 : req.1 with
    | true =>
      simp only [hq1, PMF.support_bind] at hsupp
      rcases Set.mem_iUnion₂.mp hsupp with ⟨⟨res, tbl'⟩, hlk, hmem'⟩
      simp only [PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem'
      rcases hmem' with ⟨_, rfl⟩
      have hi := simHashLookupPMF_real_inv hN (by have := hs.1; omega) hs.2 hlk
      exact ⟨by dsimp only; have := hs.1; have := hi.2.2.2.2.1; omega, hi.2.2.2.2.2⟩
    | false =>
      simp only [hq1] at hsupp
      by_cases hi_lt : (signReqDecoder.decode req.2).1 < ctx.1.1.1.parties
      · simp only [hi_lt, ↓reduceIte] at hsupp
        cases hs1 : s.1
        · simp only [hs1, Bool.false_eq_true, ↓reduceIte, PMF.support_bind] at hsupp
          rcases Set.mem_iUnion₂.mp hsupp with ⟨⟨res, tbl'⟩, hlk, hmem'⟩
          have hi := simHashLookupPMF_real_inv hN (by have := hs.1; omega) hs.2 hlk
          by_cases hc : ctx.2.1.contains (signReqDecoder.decode req.2).1
          · simp only [hc, ↓reduceIte, PMF.support_pure, Set.mem_singleton_iff,
              Prod.mk.injEq] at hmem'
            rcases hmem' with ⟨_, rfl⟩
            exact ⟨by dsimp only; have := hs.1; have := hi.2.2.2.2.1; omega, hi.2.2.2.2.2⟩
          · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hmem'
            cases hidx : res.1.1 == ctx.2.2.2 <;>
              (simp only [hidx, ↓reduceIte, Bool.false_eq_true, PMF.support_pure,
                Set.mem_singleton_iff, Prod.mk.injEq] at hmem';
               rcases hmem' with ⟨_, rfl⟩
               exact ⟨by dsimp only; have := hs.1; have := hi.2.2.2.2.1; omega,
                 hi.2.2.2.2.2⟩)
        · simp only [hs1, ↓reduceIte, PMF.support_pure, Set.mem_singleton_iff,
            Prod.mk.injEq] at hsupp
          rcases hsupp with ⟨_, rfl⟩; exact ⟨by have := hs.1; omega, hs.2⟩
      · simp only [hi_lt, ↓reduceIte, PMF.support_pure, Set.mem_singleton_iff,
          Prod.mk.injEq] at hsupp
        rcases hsupp with ⟨_, rfl⟩; exact ⟨by have := hs.1; omega, hs.2⟩
  intro program rem hrem hb
  exact probOracleComp_runWith_invariant (simThresholdHandlerPMF realUnitPMF ctx)
    (SimTableInv ctx.1.1.1.rsa.N ctx.1.1.1.rsa.e ctx.1.1.2 ctx.1.2.2 ctx.2.2.2)
    (fun r s hs => ⟨by have := hs.1; omega, hs.2⟩) hstep hb (s := (false, [])) ⟨by simpa, by simp⟩

private theorem verify_unit_inversion {desc : RSADesc} [NeZero desc.modulus]
    (hN1 : 1 < desc.modulus) (he : 0 < desc.e) (rStar : ℕ) (hr_lt : rStar < desc.modulus)
    (hcop : rStar.Coprime desc.modulus) (u : (ZMod desc.modulus)ˣ)
    {dStar : ℕ} (hd : dStar = powMod desc.modulus rStar desc.e *
      ((u ^ desc.e : (ZMod desc.modulus)ˣ) : ZMod desc.modulus).val % desc.modulus)
    {par thr : ℕ} {sig : ThresholdRSASig}
    (hver : thresholdVerifyWord ⟨desc.publicKey, par, thr⟩ dStar sig = true) :
    (⟨sig.value * BinaryGcd.modInv rStar desc.modulus % desc.modulus,
      Nat.mod_lt _ (by omega)⟩ : Fin desc.modulus) = desc.unitResidue u := by
  have hN0 : desc.modulus ≠ 0 := by omega
  unfold thresholdVerifyWord rsaEval at hver
  simp only [decide_eq_true_eq] at hver
  rcases hver with ⟨_, hsig_lt, hsig_pow⟩
  let u_r : (ZMod desc.modulus)ˣ := ZMod.unitOfCoprime rStar hcop
  have hur_val : (u_r : ZMod desc.modulus).val = rStar := by
    change ((ZMod.unitOfCoprime rStar hcop : (ZMod desc.modulus)ˣ) : ZMod desc.modulus).val = rStar
    rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.mod_eq_of_lt hr_lt]
  have hd_lt : dStar < desc.modulus := by rw [hd]; exact Nat.mod_lt _ (by omega)
  have hd_cast : (dStar : ZMod desc.modulus) =
      (((u_r * u) ^ desc.e : (ZMod desc.modulus)ˣ) : ZMod desc.modulus) := by
    have hpow_r : powMod desc.modulus rStar desc.e =
        ((u_r ^ desc.e : (ZMod desc.modulus)ˣ) : ZMod desc.modulus).val := by
      rw [← hur_val]; exact powMod_units_val u_r
    rw [hd, hpow_r, ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
      ← Units.val_mul, mul_pow]
  have hpow_zmod : (sig.value : ZMod desc.modulus) ^ desc.e =
      (((u_r * u) ^ desc.e : (ZMod desc.modulus)ˣ) : ZMod desc.modulus) := by
    have h1 : ((sig.value ^ desc.e % desc.modulus : ℕ) : ZMod desc.modulus) =
        ((dStar % desc.modulus : ℕ) : ZMod desc.modulus) := congrArg Nat.cast hsig_pow
    simpa [Nat.mod_eq_of_lt hd_lt, hd_cast] using h1
  have hu_sig : IsUnit (sig.value : ZMod desc.modulus) := by
    refine isUnit_iff_exists_inv.mpr ⟨(sig.value : ZMod desc.modulus) ^ (desc.e - 1) *
      ((((u_r * u) ^ desc.e : (ZMod desc.modulus)ˣ)⁻¹ : (ZMod desc.modulus)ˣ) :
        ZMod desc.modulus), ?_⟩
    rw [← mul_assoc, mul_pow_sub_one he.ne' _, hpow_zmod, ← Units.val_mul, mul_inv_cancel,
      Units.val_one]
  let uSig : (ZMod desc.modulus)ˣ := hu_sig.unit
  have huSig_eq : uSig = u_r * u := (rsaEval_bijective_units desc).injective (by
    ext; simpa [uSig, Units.val_pow_eq_pow_val] using hpow_zmod)
  have hinv_r : BinaryGcd.modInv rStar desc.modulus =
      ((u_r⁻¹ : (ZMod desc.modulus)ˣ) : ZMod desc.modulus).val :=
    BinaryGcd.modInv_eq_zmod_inv_val (by omega) hcop
  have huSig_val : (uSig : ZMod desc.modulus).val = sig.value := by
    change (sig.value : ZMod desc.modulus).val = sig.value
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hsig_lt]
  apply Fin.ext
  dsimp only [RSADesc.unitResidue]
  rw [hinv_r, ← huSig_val, ← ZMod.val_natCast desc.modulus, Nat.cast_mul, ZMod.natCast_zmod_val,
    ZMod.natCast_zmod_val, ← Units.val_mul, huSig_eq, mul_right_comm, mul_inv_cancel, one_mul]

private noncomputable def unitInvAfterRawShares (parties threshold qC qD : ℕ) (desc : RSADesc)
    (A : ThresholdForger) (n : ℕ) (rawC C' : List ℕ) (rawShares : List ℕ)
    (u : (ZMod desc.modulus)ˣ) : Game :=
  let pk : ThresholdRSAPublicKey := ⟨desc.publicKey, parties, threshold⟩
  let simShares : List ThresholdKeyShare := (C'.zip rawShares).map fun p => ⟨p.1, (p.2 : ℤ)⟩
  let corruptedShares : List ThresholdKeyShare := rawC.map fun c => ⟨c, findKeyShareVal simShares c⟩
  let forgeInput := encProd encThresholdRSAPublicKey (encList encThresholdKeyShare)
    (pk, corruptedShares)
  let qBound := qC * (n + forgeInput.length + 2) ^ qD + 1
  let yFin := desc.publicKey.eval (desc.unitResidue u)
  (ProbComp.eval (ProbComp.sampleDyadicIndex qBound)).bind fun jStar =>
    let ctx : SimOracleCtx := (((pk, yFin.val), (n, qBound)), (rawC, simShares, jStar))
    ((OracleComp.interpret (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (simThresholdHandler (fun k N => ProbComp.sampleModNat (k + (encNat N).length) N)
          ctx))
      (A.forge n forgeInput)).run (false, [])).eval.bind fun x =>
      if x.2.1 then PMF.pure (decide (⟨0, yFin.pos⟩ = desc.unitResidue u))
      else (ProbComp.eval (simHashLookup
          (fun k N => ProbComp.sampleModNat (k + (encNat N).length) N) n desc.modulus desc.e
          yFin.val qBound jStar x.1.1 x.2.2)).bind fun lk =>
        if thresholdVerifyWord pk lk.1.2 x.1.2 && lk.1.1.1 == jStar then
          PMF.pure (decide (⟨x.1.2.value * BinaryGcd.modInv lk.1.1.2 desc.modulus % desc.modulus,
            Nat.mod_lt _ yFin.pos⟩ = desc.unitResidue u))
        else PMF.pure (decide (⟨0, yFin.pos⟩ = desc.unitResidue u))

private theorem simGamePMF_eval_runWith (ctx : SimOracleCtx)
    (prog : FunctionOracleComp Bool (List Bool × ThresholdRSASig)) :
    ((OracleComp.interpret (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (simThresholdHandler (fun k N => ProbComp.sampleModNat (k + (encNat N).length) N) ctx))
        prog).run (false, [])).eval =
      ProbOracleComp.runWith (simThresholdHandlerPMF realUnitPMF ctx) prog (false, []) := by
  rw [ProbOracleComp.eval_run_interpret_eq_runWith]
  congr 1; funext req st; exact simThresholdHandler_eval_eq ctx req st

private theorem simGame_real_le_unitInversion (parties threshold qC qD : ℕ) (desc : RSADesc)
    [NeZero desc.modulus] (hN1 : 1 < desc.modulus) (he : 0 < desc.e)
    (A : ThresholdForger) (n : ℕ) (rawC C' : List ℕ) (rawShares : List ℕ)
    (u : (ZMod desc.modulus)ˣ)
    (hb : (A.forge n (encProd encThresholdRSAPublicKey (encList encThresholdKeyShare)
      (⟨desc.publicKey, parties, threshold⟩, rawC.map fun c =>
        ⟨c, findKeyShareVal ((C'.zip rawShares).map fun p => ⟨p.1, (p.2 : ℤ)⟩) c⟩))).IsQueryBounded
      (qC * (n + (encProd encThresholdRSAPublicKey (encList encThresholdKeyShare)
        (⟨desc.publicKey, parties, threshold⟩, rawC.map fun c =>
          ⟨c, findKeyShareVal ((C'.zip rawShares).map fun p => ⟨p.1, (p.2 : ℤ)⟩) c⟩)).length +
        2) ^ qD)) :
    let pk : ThresholdRSAPublicKey := ⟨desc.publicKey, parties, threshold⟩
    let simShares : List ThresholdKeyShare := (C'.zip rawShares).map fun p => ⟨p.1, (p.2 : ℤ)⟩
    let corruptedShares : List ThresholdKeyShare :=
      rawC.map fun c => ⟨c, findKeyShareVal simShares c⟩
    let forgeInput := encProd encThresholdRSAPublicKey (encList encThresholdKeyShare)
      (pk, corruptedShares)
    let qBound := qC * (n + forgeInput.length + 2) ^ qD + 1
    let yVal := ((u ^ desc.e : (ZMod desc.modulus)ˣ) : ZMod desc.modulus).val
    ((ProbComp.eval (ProbComp.sampleDyadicIndex qBound)).bind fun jStar =>
      simGamePMF realUnitPMF (((pk, yVal), (n, qBound)), (rawC, simShares, jStar))
        (A.forge n forgeInput)) true ≤
      (unitInvAfterRawShares parties threshold qC qD desc A n rawC C' rawShares u) true := by
  intro pk simShares corruptedShares forgeInput qBound yVal
  have hyFin : (desc.publicKey.eval (desc.unitResidue u)).val = yVal := by
    dsimp only [RSAPublicKey.eval, RSADesc.publicKey, rsaEval, RSADesc.unitResidue, yVal]
    rw [← ZMod.val_natCast desc.modulus _, Nat.cast_pow, ZMod.natCast_zmod_val,
      ← Units.val_pow_eq_pow_val]
  unfold unitInvAfterRawShares
  dsimp only
  rw [hyFin]
  refine pmf_bind_true_le_of_support _ fun jStar _ => ?_
  set ctx : SimOracleCtx := (((pk, yVal), (n, qBound)), (rawC, simShares, jStar))
  have hb' : (A.forge n forgeInput).IsQueryBounded (qBound - 1) := hb
  have hinv := simThresholdHandler_real_inv ctx hN1 (by dsimp only [ctx, qBound]; exact le_rfl) hb'
  unfold simGamePMF
  rw [← simGamePMF_eval_runWith ctx (A.forge n forgeInput)]
  refine pmf_bind_true_le_of_support _ fun ⟨out, st⟩ hmem => ?_
  have hmem' : (out, st) ∈ (ProbOracleComp.runWith (simThresholdHandlerPMF realUnitPMF ctx)
      (A.forge n forgeInput) (false, [])).support := by
    rwa [simGamePMF_eval_runWith ctx (A.forge n forgeInput)] at hmem
  have hst := hinv out st hmem'
  have hq1 : 1 ≤ ctx.1.2.2 := by dsimp only [ctx, qBound]; omega
  cases hst1 : st.1
  · simp only [Bool.false_eq_true, ↓reduceIte, simHashLookup_eval_eq]
    refine pmf_bind_true_le_of_support _ fun ⟨⟨⟨idx, rStar⟩, dStar⟩, tbl'⟩ hlk => ?_
    have hlk' := simHashLookupPMF_real_inv hN1 (by have := hst.1; omega) hst.2 hlk
    dsimp only at hlk'
    cases hvis : thresholdVerifyWord pk dStar out.2 && (idx == jStar)
    · simp
    · simp only [↓reduceIte, PMF.pure_apply]
      have hidx : idx = jStar := by
        simp only [Bool.and_eq_true, beq_iff_eq] at hvis; exact hvis.2
      have hdStar : dStar = powMod desc.modulus rStar desc.e * yVal % desc.modulus := by
        simpa [ctx, hidx] using hlk'.2.2.2.1
      have hva : thresholdVerifyWord ⟨desc.publicKey, parties, threshold⟩ dStar out.2 = true := by
        simp only [Bool.and_eq_true] at hvis; exact hvis.1
      rw [verify_unit_inversion hN1 he rStar hlk'.2.1 hlk'.2.2.1 u hdStar hva]
      simp
  · simp

private theorem forgeInput_len_of_rawShares {parties threshold keyBound : ℕ}
    {desc : RSADesc} (hkey : (encRSAPublicKey desc.publicKey).length ≤ keyBound)
    {rawC C' : List ℕ} (hC_lt : ∀ c ∈ rawC, c < parties) (hC_len : rawC.length < threshold)
    {rawShares : List ℕ} (hrs : ∀ r ∈ rawShares, r < desc.modulus / 4) :
    let pk : ThresholdRSAPublicKey := ⟨desc.publicKey, parties, threshold⟩
    let simShares : List ThresholdKeyShare := (C'.zip rawShares).map fun p => ⟨p.1, (p.2 : ℤ)⟩
    let corruptedShares : List ThresholdKeyShare :=
      rawC.map fun c => ⟨c, findKeyShareVal simShares c⟩
    (encProd encThresholdRSAPublicKey (encList encThresholdKeyShare) (pk, corruptedShares)).length ≤
      2 * (2 * keyBound + 2 * parties + threshold + 6) +
        threshold * (4 * parties + 2 * keyBound + 8) + 8 := by
  intro pk simShares corruptedShares
  refine forgeInput_length_le pk corruptedShares keyBound parties threshold hkey rfl rfl
    (by simp [corruptedShares]; omega) fun s hs => ?_
  simp only [corruptedShares, List.mem_map] at hs
  rcases hs with ⟨c, hc, rfl⟩
  refine ⟨hC_lt c hc, ?_, ?_⟩
  · unfold findKeyShareVal
    cases hfnd : simShares.find? fun x => x.index == c with
    | none => simp
    | some sh =>
      have hm := List.mem_of_find?_eq_some hfnd
      simp only [simShares, List.mem_map] at hm
      rcases hm with ⟨⟨_, _⟩, _, rfl⟩
      exact Int.natCast_nonneg _
  · unfold findKeyShareVal
    cases hfnd : simShares.find? fun x => x.index == c with
    | none => simp
    | some sh =>
      have hm := List.mem_of_find?_eq_some hfnd
      simp only [simShares, List.mem_map] at hm
      rcases hm with ⟨⟨_, b⟩, hab, rfl⟩
      exact le_of_lt (lt_of_lt_of_le (hrs b (List.of_mem_zip hab).2)
        (Nat.div_le_self _ _))

private theorem realIdxGame_le_unitInv_rawShares (parties threshold qC qD n : ℕ)
    (desc : RSADesc) (w : SafePrimeRSAWitness parties threshold desc) [NeZero desc.modulus]
    (hN1 : 1 < desc.modulus) (hps : n ≤ desc.p.size) (hqs : n ≤ desc.q.size) (he : 0 < desc.e)
    (A : ThresholdForger) (rawC C' : List ℕ) (hC'_nodup : C'.Nodup)
    (hC'_lt : ∀ c ∈ C', c < parties) (hC'_len : C'.length = threshold - 1)
    (hsub : ∀ c ∈ rawC, c ∈ C') (rawShares : List ℕ)
    (hrs_len : (rawShares.map Int.ofNat).length = threshold - 1)
    (hb : (A.forge n (encProd encThresholdRSAPublicKey (encList encThresholdKeyShare)
      (⟨desc.publicKey, parties, threshold⟩,
        rawC.map fun c =>
          ⟨c, findKeyShareVal (simSharesOf C' (rawShares.map Int.ofNat)) c⟩))).IsQueryBounded
      (qC * (n + (encProd encThresholdRSAPublicKey (encList encThresholdKeyShare)
        (⟨desc.publicKey, parties, threshold⟩,
          rawC.map fun c =>
            ⟨c, findKeyShareVal (simSharesOf C' (rawShares.map Int.ofNat)) c⟩)).length +
        2) ^ qD)) :
    let pk : ThresholdRSAPublicKey := ⟨desc.publicKey, parties, threshold⟩
    let simShares := simSharesOf C' (rawShares.map Int.ofNat)
    let corruptedShares := rawC.map fun c => ⟨c, findKeyShareVal simShares c⟩
    let qBound := qC * (n + (encProd encThresholdRSAPublicKey (encList encThresholdKeyShare)
      (pk, corruptedShares)).length + 2) ^ qD + 1
    let f := shamirPolyOf w C' hC'_nodup hC'_lt hC'_len (rawShares.map Int.ofNat) hrs_len
    ((PMF.uniformOfFintype (ZMod desc.modulus)ˣ).bind fun _ =>
      (ProbComp.eval (ProbComp.sampleDyadicIndex qBound)).bind fun jStar =>
        (realIdxGame parties threshold desc A n rawC f corruptedShares).map
          fun x => x.1 && decide (x.2 = jStar)) true ≤
      ((PMF.uniformOfFintype (ZMod desc.modulus)ˣ).bind fun u =>
        unitInvAfterRawShares parties threshold qC qD desc A n rawC C' rawShares u) true +
      ((qBound * 5 : ℕ) : ℝ≥0∞) / 2 ^ n := by
  intro pk simShares corruptedShares qBound f
  have hsim_eq : simShares = (C'.zip rawShares).map fun p => ⟨p.1, (p.2 : ℤ)⟩ := by
    simp [simShares, simSharesOf, List.zip_map_right]
  have hqBound1 : 1 ≤ qBound := by omega
  have hq_prog : (A.forge n (encProd encThresholdRSAPublicKey (encList encThresholdKeyShare)
      (pk, corruptedShares))).IsQueryBounded (qBound - 1) := by
    dsimp only [pk, simShares, corruptedShares, qBound]; exact hb
  refine (pmf_bind_true_le_const_mul_add (c := 1) _ fun u _ => ?_).trans_eq (by rw [one_mul])
  rw [one_mul]
  have hj_le : ((ProbComp.eval (ProbComp.sampleDyadicIndex qBound)).bind fun jStar =>
      (realIdxGame parties threshold desc A n rawC f corruptedShares).map
        fun x => x.1 && decide (x.2 = jStar)) true ≤
      ((ProbComp.eval (ProbComp.sampleDyadicIndex qBound)).bind fun jStar =>
        simGamePMF realUnitPMF (((pk, ((u ^ desc.e : (ZMod desc.modulus)ˣ) :
          ZMod desc.modulus).val), (n, qBound)), (rawC, simShares, jStar))
          (A.forge n (encProd encThresholdRSAPublicKey (encList encThresholdKeyShare)
            (pk, corruptedShares)))) true + ((qBound * 5 : ℕ) : ℝ≥0∞) / 2 ^ n := by
    refine (pmf_bind_true_le_const_mul_add (c := 1) _ fun jStar _ => ?_).trans_eq
      (by rw [one_mul])
    rw [one_mul]
    rw [realIdxGame_hit_eq_g1Game parties threshold qBound jStar hqBound1 desc u A n
      rawC f corruptedShares hq_prog]
    refine (g1Game_false_le_true parties threshold qBound jStar hqBound1 desc u A n rawC
      f corruptedShares hq_prog).trans ?_
    rw [g1Game_true_eq_simGame_ideal parties threshold qBound jStar hqBound1 w hN1 u A n
      rawC C' hC'_nodup hC'_lt hC'_len hsub (rawShares.map Int.ofNat) hrs_len hq_prog]
    exact simGame_ideal_le_sample hqBound1 hps hqs (by omega)
      (((pk, ((u ^ desc.e : (ZMod desc.modulus)ˣ) : ZMod desc.modulus).val),
        (n, qBound)), (rawC, simShares, jStar)) rfl rfl _ hq_prog
  have hsimp : ((ProbComp.eval (ProbComp.sampleDyadicIndex qBound)).bind fun jStar =>
      simGamePMF realUnitPMF (((pk, ((u ^ desc.e : (ZMod desc.modulus)ˣ) :
        ZMod desc.modulus).val), (n, qBound)), (rawC, simShares, jStar))
        (A.forge n (encProd encThresholdRSAPublicKey (encList encThresholdKeyShare)
          (pk, corruptedShares)))) true ≤
      (unitInvAfterRawShares parties threshold qC qD desc A n rawC C' rawShares u) true := by
    simpa only [← hsim_eq] using
      simGame_real_le_unitInversion parties threshold qC qD desc hN1 he A n rawC C' rawShares u
        (by dsimp only [simShares] at hsim_eq; simpa only [hsim_eq] using hb)
  exact hj_le.trans (add_le_add hsimp le_rfl)

private theorem rawSharesCont_le_unitInv (parties threshold qC qD : ℕ)
    (desc : RSADesc) (w : SafePrimeRSAWitness parties threshold desc) [NeZero desc.modulus]
    (n keyBound : ℕ) (hp' : 2 ^ n ≤ w.p') (hq' : 2 ^ n ≤ w.q')
    (hkey : (encRSAPublicKey desc.publicKey).length ≤ keyBound) (A : ThresholdForger)
    (hq : ∀ input, (A.forge n input).IsQueryBounded (qC * (n + input.length + 2) ^ qD))
    (rawC : ThresholdCoalition)
    (hval : rawC.indices.Nodup ∧ (∀ c ∈ rawC.indices, c < parties) ∧
      rawC.indices.length < threshold) (rawShares : List ℕ)
    (hrs_supp : rawShares ∈ (ProbComp.eval (sampleModNatList
      (n + (encNat (desc.modulus / 4)).length) (desc.modulus / 4) (threshold - 1))).support) :
    let qMax := qC * (n + (2 * (2 * keyBound + 2 * parties + threshold + 6) +
      threshold * (4 * parties + 2 * keyBound + 8) + 8) + 2) ^ qD + 1
    let C' := padCoalition parties (threshold - 1) rawC.indices
    (rawSharesCont parties threshold desc w A n rawC.indices C'
      (padCoalition_nodup (target := threshold - 1) hval.1)
      (padCoalition_lt (target := threshold - 1) hval.2.1)
      (padCoalition_length (by omega) (by have := w.hthreshold_le; omega))
      (rawShares.map Int.ofNat)) true ≤
      (2 * (qMax + 1) : ℝ≥0∞) *
        ((PMF.uniformOfFintype (ZMod desc.modulus)ˣ).bind fun u =>
          unitInvAfterRawShares parties threshold qC qD desc A n rawC.indices C' rawShares u)
          true + ((2 * (qMax + 1) * qMax * 5 : ℕ) : ℝ≥0∞) / 2 ^ n := by
  intro qMax C'
  have ⟨_, hN1, hM4, hps, hqs, he⟩ := safePrime_witness_facts w hp' hq'
  have hC'_nodup : C'.Nodup := padCoalition_nodup (target := threshold - 1) hval.1
  have hC'_lt : ∀ c ∈ C', c < parties := padCoalition_lt (target := threshold - 1) hval.2.1
  have hC'_len : C'.length = threshold - 1 :=
    padCoalition_length (by omega) (by have := w.hthreshold_le; omega)
  have hsub : ∀ c ∈ rawC.indices, c ∈ C' := fun c hc => subset_padCoalition hc
  have hrs_props := sampleModNatList_support_props _ _ _ hM4 rawShares hrs_supp
  have hrs_len : (rawShares.map Int.ofNat).length = threshold - 1 := by simp [hrs_props.1]
  dsimp only [rawSharesCont]
  simp only [hrs_len, ↓reduceDIte]
  set f := shamirPolyOf w C' hC'_nodup hC'_lt hC'_len (rawShares.map Int.ofNat) hrs_len
  set simShares := simSharesOf C' (rawShares.map Int.ofNat)
  set corruptedShares : List ThresholdKeyShare :=
    rawC.indices.map fun c => ⟨c, findKeyShareVal simShares c⟩
  set forgeInput := encProd encThresholdRSAPublicKey (encList encThresholdKeyShare)
    (⟨desc.publicKey, parties, threshold⟩, corruptedShares)
  set qBound := qC * (n + forgeInput.length + 2) ^ qD + 1
  have hqBound_le : qBound ≤ qMax := by
    have hsim_eq : simShares = (C'.zip rawShares).map fun p => ⟨p.1, (p.2 : ℤ)⟩ := by
      simp [simShares, simSharesOf, List.zip_map_right]
    have hlen_in : forgeInput.length ≤ 2 * (2 * keyBound + 2 * parties + threshold + 6) +
        threshold * (4 * parties + 2 * keyBound + 8) + 8 := by
      simpa [forgeInput, corruptedShares, hsim_eq] using
        forgeInput_len_of_rawShares hkey hval.2.1 hval.2.2 hrs_props.2
    dsimp only [qBound, qMax]; gcongr
  have hdy_le : (dyadicSize qBound : ℝ≥0∞) ≤ 2 * (qMax + 1) := by
    exact_mod_cast le_trans (dyadicSize_le qBound) (by gcongr)
  have hq_prog : (A.forge n forgeInput).IsQueryBounded (qBound - 1) := by
    simpa [qBound] using hq forgeInput
  rw [← realIdxGame_fst_eq_realEufCmaBody parties threshold qBound desc A n rawC.indices f
    corruptedShares hq_prog]
  rw [dyadic_hit_factor (dyadicSize_pos qBound) _ (fun b idx hx =>
    (realIdxGame_idx_lt parties threshold qBound (by omega) desc A n rawC.indices f corruptedShares
      hq_prog b idx hx).trans (lt_dyadicSize qBound))]
  have hdy_eq : ((PMF.uniformOfFintype (Fin (dyadicSize qBound))).bind fun j :
      Fin (dyadicSize qBound) => (realIdxGame parties threshold desc A n rawC.indices f
        corruptedShares).map fun x => x.1 && decide (x.2 = j.val)) true =
      ((PMF.uniformOfFintype (ZMod desc.modulus)ˣ).bind fun _ =>
        (ProbComp.eval (ProbComp.sampleDyadicIndex qBound)).bind fun jStar =>
          (realIdxGame parties threshold desc A n rawC.indices f corruptedShares).map
            fun x => x.1 && decide (x.2 = jStar)) true := by
    rw [ProbComp.eval_sampleDyadicIndex, PMF.bind_map, PMF.bind_const]; rfl
  rw [hdy_eq]
  have hq5 : ((qBound * 5 : ℕ) : ℝ≥0∞) / 2 ^ n ≤ ((qMax * 5 : ℕ) : ℝ≥0∞) / 2 ^ n := by gcongr
  have hu_le := (realIdxGame_le_unitInv_rawShares parties threshold qC qD n desc w hN1 hps hqs he A
    rawC.indices C' hC'_nodup hC'_lt hC'_len hsub rawShares hrs_len (hq forgeInput)).trans
    (add_le_add le_rfl hq5)
  calc (dyadicSize qBound : ℝ≥0∞) * _
      ≤ (2 * (qMax + 1) : ℝ≥0∞) * (((PMF.uniformOfFintype (ZMod desc.modulus)ˣ).bind fun u =>
          unitInvAfterRawShares parties threshold qC qD desc A n rawC.indices C' rawShares u)
            true + ((qMax * 5 : ℕ) : ℝ≥0∞) / 2 ^ n) := mul_le_mul' hdy_le hu_le
    _ = (2 * (qMax + 1) : ℝ≥0∞) * ((PMF.uniformOfFintype (ZMod desc.modulus)ˣ).bind fun u =>
          unitInvAfterRawShares parties threshold qC qD desc A n rawC.indices C' rawShares u)
            true + ((2 * (qMax + 1) * qMax * 5 : ℕ) : ℝ≥0∞) / 2 ^ n := by
        rw [mul_add]; congr 1
        rw [← mul_div_assoc]; congr 1; push_cast; ring

private theorem succProbability_thresholdRSAEufCmaGame_le_rawC (parties threshold qC qD : ℕ)
    (desc : RSADesc) (w : SafePrimeRSAWitness parties threshold desc) [NeZero desc.modulus]
    (n keyBound : ℕ) (hp' : 2 ^ n ≤ w.p') (hq' : 2 ^ n ≤ w.q')
    (hkey : (encRSAPublicKey desc.publicKey).length ≤ keyBound)
    (A : ThresholdForger)
    (hq : ∀ input, (A.forge n input).IsQueryBounded (qC * (n + input.length + 2) ^ qD))
    (rawC : ThresholdCoalition)
    (hval : rawC.indices.Nodup ∧ (∀ c ∈ rawC.indices, c < parties) ∧
      rawC.indices.length < threshold) :
    let qMax := qC * (n + (2 * (2 * keyBound + 2 * parties + threshold + 6) +
      threshold * (4 * parties + 2 * keyBound + 8) + 8) + 2) ^ qD + 1
    let C' := padCoalition parties (threshold - 1) rawC.indices
    (realSubGame parties threshold desc w A n rawC.indices) true ≤
      (2 * (qMax + 1) : ℝ≥0∞) *
        ((PMF.uniformOfFintype (ZMod desc.modulus)ˣ).bind fun u =>
          (ProbComp.eval (sampleModNatList (n + (encNat (desc.modulus / 4)).length)
            (desc.modulus / 4) (threshold - 1))).bind fun rawShares =>
            unitInvAfterRawShares parties threshold qC qD desc A n rawC.indices C' rawShares u)
          true +
      ((2 * (qMax + 1) * qMax * 5 + (threshold - 1) * 3 : ℕ) : ℝ≥0∞) / 2 ^ n := by
  intro qMax C'
  have : NeZero (w.p' * w.q') := ⟨w.m_pos.ne'⟩
  have hC'_nodup : C'.Nodup := padCoalition_nodup (target := threshold - 1) hval.1
  have hC'_lt : ∀ c ∈ C', c < parties := padCoalition_lt (target := threshold - 1) hval.2.1
  have hC'_len : C'.length = threshold - 1 :=
    padCoalition_length (by omega) (by have := w.hthreshold_le; omega)
  rw [realSubGame_eq_rawSharesCont w A n rawC.indices C' hC'_nodup hC'_lt hC'_len
    fun c hc => subset_padCoalition hc]
  have hcl_list := closeTo_uniformListZPMF_sampleModNatList w hp' hq' (threshold - 1)
  have hcl_game := pmf_map_true_le_of_closeTo
    (hcl_list.bind_left (rawSharesCont parties threshold desc w A n rawC.indices C'
      hC'_nodup hC'_lt hC'_len)) id
  simp only [PMF.map_id, PMF.bind_map] at hcl_game
  have hsum_rs := pmf_bind_true_le_const_mul_add (ProbComp.eval (sampleModNatList
      (n + (encNat (desc.modulus / 4)).length) (desc.modulus / 4) (threshold - 1)))
    (fun rawShares hrs => rawSharesCont_le_unitInv parties threshold qC qD desc w n keyBound
      hp' hq' hkey A hq rawC hval rawShares hrs)
  rw [PMF.bind_comm] at hsum_rs
  have herr_eq : ((2 * (qMax + 1) * qMax * 5 : ℕ) : ℝ≥0∞) / 2 ^ n +
      (((threshold - 1 : ℕ) : ℝ≥0∞) * ((3 : ℝ≥0∞) / 2 ^ n)) =
      ((2 * (qMax + 1) * qMax * 5 + (threshold - 1) * 3 : ℕ) : ℝ≥0∞) / 2 ^ n := by
    rw [← mul_div_assoc, ← ENNReal.add_div]
    congr 1
    rw [show (3 : ℝ≥0∞) = ((3 : ℕ) : ℝ≥0∞) from Nat.cast_ofNat.symm,
      ← Nat.cast_mul, ← Nat.cast_add]
  exact hcl_game.trans ((add_le_add hsum_rs le_rfl).trans (by rw [add_assoc, herr_eq]))

private theorem rsaUnitInversionGame_threshold_eq (parties threshold qC qD : ℕ) (desc : RSADesc)
    [NeZero desc.modulus] (hnot_N1 : ¬ desc.publicKey.N ≤ 1) (A : ThresholdForger) (n : ℕ) :
    (do let u ← PMF.uniformOfFintype (ZMod desc.modulus)ˣ
        let x' ← ProbComp.eval (thresholdRSAToUnitRSA parties threshold qC qD A n desc.publicKey
          (desc.publicKey.eval (desc.unitResidue u)))
        pure (decide (x' = desc.unitResidue u))) =
      (ProbComp.eval (A.corrupt n ⟨desc.publicKey, parties, threshold⟩)).bind fun rawC =>
        (PMF.uniformOfFintype (ZMod desc.modulus)ˣ).bind fun u =>
          if !(rawC.indices.Nodup && rawC.indices.all (· < parties) &&
              rawC.indices.length < threshold) then
            PMF.pure (decide (⟨0, (desc.publicKey.eval (desc.unitResidue u)).pos⟩ =
              desc.unitResidue u))
          else (ProbComp.eval (sampleModNatList (n + (encNat (desc.modulus / 4)).length)
              (desc.modulus / 4) (threshold - 1))).bind fun rawShares =>
              unitInvAfterRawShares parties threshold qC qD desc A n rawC.indices
                (padCoalition parties (threshold - 1) rawC.indices) rawShares u := by
  dsimp only [Bind.bind, Pure.pure]
  rw [← PMF.bind_comm]
  refine PMF.bind_congr_on_support _ _ _ fun u _ => ?_
  unfold thresholdRSAToUnitRSA
  rw [ite_eq_right (fun h => False.elim (hnot_N1 h)), ProbComp.eval_bind, PMF.bind_bind]
  refine PMF.bind_congr_on_support _ _ _ fun rawC _ => ?_
  split_ifs
  · simp only [ProbComp.eval_pure, PMF.pure_bind]
  · simp only [unitInvAfterRawShares, ProbComp.eval_bind, PMF.bind_bind]
    refine PMF.bind_congr_on_support _ _ _ fun rawShares _ =>
      PMF.bind_congr_on_support _ _ _ fun jStar _ =>
        PMF.bind_congr_on_support _ _ _ fun x _ => ?_
    cases hx1 : x.2.1
    · simp only [Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind, PMF.bind_bind]
      refine PMF.bind_congr_on_support _ _ _ fun lk _ => ?_
      split_ifs <;> simp only [ProbComp.eval_pure, PMF.pure_bind]
    · simp only [↓reduceIte, ProbComp.eval_pure, PMF.pure_bind]

private theorem thresholdRSAEufCmaGame_true_le (gen : RSAGen) (parties threshold qC qD : ℕ)
    (A : ThresholdForger) (n keyBound : ℕ)
    (hw : ∀ desc ∈ (gen n).support,
      ∃ w : SafePrimeRSAWitness parties threshold desc, 2 ^ n ≤ w.p' ∧ 2 ^ n ≤ w.q')
    (hkey : ∀ desc ∈ (gen n).support, (encRSAPublicKey desc.publicKey).length ≤ keyBound)
    (hq : ∀ input,
      (A.forge n input).IsQueryBounded (qC * (n + input.length + 2) ^ qD)) :
    let qMax := qC * (n + (2 * (2 * keyBound + 2 * parties + threshold + 6) +
      threshold * (4 * parties + 2 * keyBound + 8) + 8) + 2) ^ qD + 1
    (thresholdRSAEufCmaGame gen parties threshold A n) true ≤
      (2 * (qMax + 1) : ℝ≥0∞) * (rsaUnitInversionGame gen
        (thresholdRSAToUnitRSA parties threshold qC qD A) n) true +
      ((2 * (qMax + 1) * qMax * 5 + (threshold - 1) * 3 : ℕ) : ℝ≥0∞) / 2 ^ n := by
  intro qMax
  unfold thresholdRSAEufCmaGame
  rw [rsaUnitInversionGame_eq]
  refine pmf_bind_true_le_const_mul_add (gen n) fun desc hdesc => ?_
  rcases hw desc hdesc with ⟨w, hp', hq'⟩
  have ⟨_, hN1, _, _, _, _⟩ := safePrime_witness_facts w hp' hq'
  have hnot_N1 : ¬ (desc.publicKey.N ≤ 1) := by change ¬ desc.modulus ≤ 1; omega
  have hm0 : safePrimeM desc ≠ 0 := by rw [w.m_eq]; exact w.m_pos.ne'
  rw [rsaUnitInversionGame_threshold_eq parties threshold qC qD desc hnot_N1 A n]
  refine pmf_bind_true_le_const_mul_add _ fun rawC _ => ?_
  by_cases hval : rawC.indices.Nodup ∧ (∀ c ∈ rawC.indices, c < parties) ∧
      rawC.indices.length < threshold
  · have hcond : (!(rawC.indices.Nodup && rawC.indices.all (· < parties) &&
        rawC.indices.length < threshold)) = false := by
      rw [Bool.not_eq_false', Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true]
      simp only [decide_eq_true_eq]
      exact ⟨⟨hval.1, hval.2.1⟩, hval.2.2⟩
    simp only [hcond, Bool.false_eq_true, ↓reduceIte, hm0, ↓reduceDIte]
    exact succProbability_thresholdRSAEufCmaGame_le_rawC parties threshold qC qD desc w n
      keyBound hp' hq' (hkey desc hdesc) A hq rawC hval
  · have hcond : (!(rawC.indices.Nodup && rawC.indices.all (· < parties) &&
        rawC.indices.length < threshold)) = true := by
      rw [Bool.not_eq_true']
      cases hb : rawC.indices.Nodup && rawC.indices.all (· < parties) &&
          rawC.indices.length < threshold
      · rfl
      · exfalso
        rw [Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true] at hb
        simp only [decide_eq_true_eq] at hb
        exact hval ⟨hb.1.1, hb.1.2, hb.2⟩
    simp [hcond]

/-- Pointwise security reduction from `thresholdRSAEufCmaGame` to `rsaUnitInversionGame` of
`thresholdRSAToUnitRSA`. -/
theorem succProbability_thresholdRSAEufCmaGame_le (gen : RSAGen) (parties threshold qC qD : ℕ)
    (A : ThresholdForger) (n keyBound : ℕ)
    (hw : ∀ desc ∈ (gen n).support,
      ∃ w : SafePrimeRSAWitness parties threshold desc, 2 ^ n ≤ w.p' ∧ 2 ^ n ≤ w.q')
    (hkey : ∀ desc ∈ (gen n).support, (encRSAPublicKey desc.publicKey).length ≤ keyBound)
    (hq : ∀ input,
      (A.forge n input).IsQueryBounded (qC * (n + input.length + 2) ^ qD)) :
    let qMax := qC * (n + (2 * (2 * keyBound + 2 * parties + threshold + 6) +
      threshold * (4 * parties + 2 * keyBound + 8) + 8) + 2) ^ qD + 1
    Game.succProbability (thresholdRSAEufCmaGame gen parties threshold A n) ≤
      (2 * (qMax + 1) : ℝ≥0) *
        Game.succProbability (rsaUnitInversionGame gen
          (thresholdRSAToUnitRSA parties threshold qC qD A) n) +
      ((2 * (qMax + 1) * qMax * 5 + (threshold - 1) * 3 : ℕ) : ℝ≥0) / (2 ^ n : ℝ≥0) := by
  intro qMax
  have htrue := thresholdRSAEufCmaGame_true_le gen parties threshold qC qD A n keyBound hw hkey hq
  dsimp only at htrue
  have hcast_mul : (((2 * (qMax + 1) : ℝ≥0) : ℝ≥0∞)) = (2 * (qMax + 1) : ℝ≥0∞) := by
    push_cast; rfl
  have hcast_err : ((((2 * (qMax + 1) * qMax * 5 + (threshold - 1) * 3 : ℕ) : ℝ≥0) /
      (2 ^ n : ℝ≥0) : ℝ≥0) : ℝ≥0∞) =
      ((2 * (qMax + 1) * qMax * 5 + (threshold - 1) * 3 : ℕ) : ℝ≥0∞) / 2 ^ n := by
    rw [ENNReal.coe_div (pow_ne_zero n (by norm_num))]
    simp
  rw [← ENNReal.coe_le_coe, ENNReal.coe_add, ENNReal.coe_mul,
    Game.coe_succProbability_ennreal, Game.coe_succProbability_ennreal, hcast_mul, hcast_err]
  exact htrue

/-- Static-corruption ROM EUF-CMA security for the core Shoup `2Δ`-scaled threshold RSA scheme
(`[Shoup2000Threshold]`, EUROCRYPT 2000, §4.1–4.2, Theorem 1) under `RSAUnitOneWay` whenever `gen`
emits safe-prime RSA moduli with primes `≥ 2 ^ n` and polynomially bounded public-key bit lengths.
Scope matches `thresholdRSAEufCmaGame`: core protocol without robustness verification keys or NIZK
correctness proofs, `(ZMod N)ˣ`-valued random oracle, fixed `(parties, threshold)`, no auxiliary
state passed from `corrupt` to `forge`, and single-uncorrupted-query freshness (matching Shoup when
`|rawC| = threshold - 1` and weaker when `|rawC| < threshold - 1`). -/
theorem RSAUnitOneWay.thresholdRSA_eufCma {gen : RSAGen} {parties threshold : ℕ}
    (hunit : RSAUnitOneWay gen)
    (hw : ∀ n, ∀ desc ∈ (gen n).support,
      ∃ w : SafePrimeRSAWitness parties threshold desc, 2 ^ n ≤ w.p' ∧ 2 ^ n ≤ w.q')
    (hkey : ∃ c d, ∀ n, ∀ desc ∈ (gen n).support,
      (encRSAPublicKey desc.publicKey).length ≤ c * (n + 1) ^ d) :
    ThresholdRSASecure gen parties threshold := by
  intro A hA
  rcases hkey with ⟨cK, dK, hk⟩
  rcases IsOraclePPT.query_bounds hA.2 with ⟨qC, qD, hq⟩
  let keyBound : ℕ → ℕ := fun n => cK * (n + 1) ^ dK
  let qMaxFn : ℕ → ℕ := fun n => qC * (n + (2 * (2 * keyBound n + 2 * parties + threshold + 6) +
    threshold * (4 * parties + 2 * keyBound n + 8) + 8) + 2) ^ qD + 1
  have hkb : PolynomiallyBounded keyBound :=
    (PolynomiallyBounded.const cK).mul
      ((PolynomiallyBounded.id.add (PolynomiallyBounded.const 1)).pow dK)
  have hterm1 : PolynomiallyBounded (fun n => 2 * (2 * keyBound n + 2 * parties + threshold + 6)) :=
    (PolynomiallyBounded.const 2).mul
      (((((PolynomiallyBounded.const 2).mul hkb).add (PolynomiallyBounded.const _)).add
        (PolynomiallyBounded.const _)).add (PolynomiallyBounded.const _))
  have hterm2 : PolynomiallyBounded (fun n => threshold * (4 * parties + 2 * keyBound n + 8)) :=
    (PolynomiallyBounded.const threshold).mul
      (((PolynomiallyBounded.const _).add ((PolynomiallyBounded.const 2).mul hkb)).add
        (PolynomiallyBounded.const _))
  have hqMax : PolynomiallyBounded qMaxFn :=
    ((PolynomiallyBounded.const qC).mul
      (((PolynomiallyBounded.id.add ((hterm1.add hterm2).add (PolynomiallyBounded.const 8))).add
        (PolynomiallyBounded.const 2)).pow qD)).add (PolynomiallyBounded.const 1)
  have hp1 : PolynomiallyBounded (fun n => 2 * (qMaxFn n + 1)) :=
    (PolynomiallyBounded.const 2).mul (hqMax.add (PolynomiallyBounded.const 1))
  have hp2 :
      PolynomiallyBounded (fun n => 2 * (qMaxFn n + 1) * qMaxFn n * 5 + (threshold - 1) * 3) :=
    ((hp1.mul hqMax).mul (PolynomiallyBounded.const 5)).add (PolynomiallyBounded.const _)
  have hR_neg : Negligible (fun n => Game.succProbability
      (rsaUnitInversionGame gen (thresholdRSAToUnitRSA parties threshold qC qD A) n)) :=
    hunit _ (isPPT_thresholdRSAToUnitRSA parties threshold qC qD hA)
  have hpow_neg : Negligible (fun n => ((1 : ℝ≥0) / 2) ^ n) :=
    negligible_geometric (by norm_num)
  have h1 := hR_neg.polynomiallyBounded_mul hp1
  have h2 := hpow_neg.polynomiallyBounded_mul hp2
  have hbound' : (fun n => (2 * (qMaxFn n + 1) : ℝ≥0) * Game.succProbability
        (rsaUnitInversionGame gen (thresholdRSAToUnitRSA parties threshold qC qD A) n) +
      ((2 * (qMaxFn n + 1) * qMaxFn n * 5 + (threshold - 1) * 3 : ℕ) : ℝ≥0) / (2 ^ n : ℝ≥0)) =
      fun n => ((2 * (qMaxFn n + 1) : ℕ) : ℝ≥0) * Game.succProbability
          (rsaUnitInversionGame gen (thresholdRSAToUnitRSA parties threshold qC qD A) n) +
        ((2 * (qMaxFn n + 1) * qMaxFn n * 5 + (threshold - 1) * 3 : ℕ) : ℝ≥0) *
          ((1 : ℝ≥0) / 2) ^ n := by
    funext n
    rw [div_eq_mul_inv, ← inv_pow, ← one_div]
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  have hbound : Negligible fun n => (2 * (qMaxFn n + 1) : ℝ≥0) * Game.succProbability
      (rsaUnitInversionGame gen (thresholdRSAToUnitRSA parties threshold qC qD A) n) +
      ((2 * (qMaxFn n + 1) * qMaxFn n * 5 + (threshold - 1) * 3 : ℕ) : ℝ≥0) / (2 ^ n : ℝ≥0) := by
    rw [hbound']; exact h1.add_fun h2
  refine negligible_of_eventually_le hbound (Filter.Eventually.of_forall fun n => ?_)
  exact succProbability_thresholdRSAEufCmaGame_le gen parties threshold qC qD A n (keyBound n)
    (hw n) (hk n) (fun input => (hq n input).1)

/-- Static-corruption ROM EUF-CMA security for the core Shoup `2Δ`-scaled threshold RSA scheme
(`[Shoup2000Threshold]`, EUROCRYPT 2000, §4.1–4.2, Theorem 1) under the standard `RSAOneWay`
assumption. Scope matches `RSAUnitOneWay.thresholdRSA_eufCma` and `thresholdRSAEufCmaGame`. -/
theorem RSAOneWay.thresholdRSA_eufCma {gen : RSAGen} {parties threshold : ℕ}
    (hrsa : RSAOneWay gen)
    (hw : ∀ n, ∀ desc ∈ (gen n).support,
      ∃ w : SafePrimeRSAWitness parties threshold desc, 2 ^ n ≤ w.p' ∧ 2 ^ n ≤ w.q')
    (hkey : ∃ c d, ∀ n, ∀ desc ∈ (gen n).support,
      (encRSAPublicKey desc.publicKey).length ≤ c * (n + 1) ^ d) :
    ThresholdRSASecure gen parties threshold :=
  RSAUnitOneWay.thresholdRSA_eufCma hrsa.rsaUnitOneWay hw hkey

end Cslib.Crypto.ThresholdRSA
