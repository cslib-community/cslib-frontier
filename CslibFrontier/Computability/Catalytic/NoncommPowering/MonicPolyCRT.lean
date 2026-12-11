/-
Copyright (c) 2026 Abhradeep Thakurta, Daniel M. Roy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhradeep Thakurta, Daniel M. Roy
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Int
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.PowerBasis
import Mathlib.Tactic.Ring

/-!
# Monic Polynomial Coefficient Helpers & Inductive CRT Lifting to `ℤ[X]`

Provides shared low-degree polynomial coefficient and `modByMonic` lemmas together with the
inductive Chinese Remainder Theorem lift `exists_crt_monic_irred_int_poly`: for any duplicate-free
list `ps` of primes and `0 < d`, constructs a monic degree-`d` polynomial `Φ ∈ ℤ[X]` whose
mod-`p` reduction is irreducible over `ZMod p` for every `p ∈ ps`.
-/

public section

noncomputable section
open scoped BigOperators
open Polynomial

namespace Cslib.Catalytic.NoncommPowering

/-! ### 1. Shared Low-Degree Polynomial & `modByMonic` Helpers -/

/-- Coefficient extraction for a degree-`< d` power-basis sum `∑ i, C (f i) * X^i`. -/
lemma coeff_sum_C_mul_X_pow {R : Type*} [Semiring R] {d : ℕ} (f : Fin d → R) (m : ℕ) :
    (∑ i : Fin d, C (f i) * X ^ i.val).coeff m = if hm : m < d then f ⟨m, hm⟩ else 0 := by
  rw [finsetSum_coeff]
  split_ifs with hm
  · let im : Fin d := ⟨m, hm⟩
    rw [Finset.sum_eq_single im]
    · simp [im]
    · intro j _ hj
      have hjne : m ≠ j.val := fun h => hj (Fin.ext h.symm)
      rw [coeff_C_mul, coeff_X_pow, ite_eq_right_iff.mpr fun h => (hjne h).elim, mul_zero]
    · intro hnot
      exact (hnot (Finset.mem_univ im)).elim
  · refine Finset.sum_eq_zero fun j _ => ?_
    have hjne : m ≠ j.val := by omega
    rw [coeff_C_mul, coeff_X_pow, ite_eq_right_iff.mpr fun h => (hjne h).elim, mul_zero]

/-- If all coefficients of `P` at degrees `≥ d` (`0 < d`) vanish, then `P.natDegree < d`. -/
lemma natDegree_lt_of_coeff_eq_zero {R : Type*} [Semiring R] {P : R[X]} {d : ℕ}
    (hd : 0 < d) (h : ∀ m : ℕ, d ≤ m → P.coeff m = 0) : P.natDegree < d := by
  have hle : P.natDegree ≤ d - 1 :=
    natDegree_le_iff_coeff_eq_zero.mpr fun m hm => h m (by omega)
  omega

/-- If all coefficients of `P` at degrees `≥ d` (`0 < d`) vanish, then `P.degree < d`. -/
lemma degree_lt_of_coeff_eq_zero {R : Type*} [Semiring R] {P : R[X]} {d : ℕ}
    (hd : 0 < d) (h : ∀ m : ℕ, d ≤ m → P.coeff m = 0) : P.degree < (d : WithBot ℕ) := by
  by_cases hP : P = 0
  · rw [hP, degree_zero]
    exact WithBot.bot_lt_coe d
  · rw [degree_eq_natDegree hP]
    exact WithBot.coe_lt_coe.mpr (natDegree_lt_of_coeff_eq_zero hd h)

/-- Constant polynomials are fixed under `modByMonic` modulo any monic polynomial of positive
    `natDegree`. -/
lemma C_modByMonic_of_pos {R : Type*} [CommRing R] {Φ : R[X]} (hΦ : Φ.Monic)
    (hd : 0 < Φ.natDegree) (r : R) : (C r : R[X]) %ₘ Φ = C r := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  · rw [modByMonic_eq_self_iff hΦ, degree_eq_natDegree hΦ.ne_zero]
    exact lt_of_le_of_lt degree_C_le (WithBot.coe_lt_coe.mpr hd)

/-- Any polynomial with coefficients vanishing at degrees `≥ d` is fixed modulo a monic degree-`d`
    (`0 < d`) polynomial. -/
lemma modByMonic_eq_self_of_coeff_ge_zero {R : Type*} [CommRing R] {d : ℕ} (hd : 0 < d)
    {Φ P : R[X]} (hΦ : Φ.Monic) (hdeg : Φ.natDegree = d)
    (hP : ∀ m : ℕ, d ≤ m → P.coeff m = 0) : P %ₘ Φ = P := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  · rw [modByMonic_eq_self_iff hΦ, degree_eq_natDegree hΦ.ne_zero, hdeg]
    exact degree_lt_of_coeff_eq_zero hd hP

/-- Any polynomial whose coefficients vanish at degrees `≥ d` expands in the power basis
    `1, X, …, X^{d-1}`. -/
lemma poly_eq_sum_fin_of_natDegree_lt {R : Type*} [CommRing R] {d : ℕ} {P : R[X]}
    (h : ∀ m : ℕ, d ≤ m → P.coeff m = 0) :
    P = ∑ i : Fin d, C (P.coeff i.val) * X ^ i.val := by
  ext m
  rw [coeff_sum_C_mul_X_pow]
  split_ifs with hm
  · rfl
  · exact h m (Nat.le_of_not_lt hm)

/-- Reduction modulo a monic degree-`d` (`0 < d`) polynomial kills all coefficients at degrees
    `≥ d`. -/
lemma modByMonic_coeff_ge_zero {R : Type*} [CommRing R]
    {d : ℕ} (hd : 0 < d) {Φ : R[X]} (hΦ : Φ.Monic) (hdeg : Φ.natDegree = d)
    (P : R[X]) {m : ℕ} (hm : d ≤ m) :
    (P %ₘ Φ).coeff m = 0 := by
  have hΦ_ne1 : Φ ≠ 1 := by
    intro h1
    rw [h1, natDegree_one] at hdeg
    omega
  have hlt := natDegree_modByMonic_lt P hΦ hΦ_ne1
  rw [hdeg] at hlt
  exact coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hlt hm)

/-! ### 2. Monic Irreducible Polynomials over `ZMod p` & Inductive CRT Lift -/

private lemma exists_monic_irred_zmod (p d : ℕ) [Fact p.Prime] (hd : 0 < d) :
    ∃ ψ : (ZMod p)[X], ψ.Monic ∧ Irreducible ψ ∧ ψ.natDegree = d := by
  let pb : PowerBasis (ZMod p) (GaloisField p d) :=
    Field.powerBasisOfFiniteOfSeparable (ZMod p) (GaloisField p d)
  have hint : IsIntegral (ZMod p) pb.gen := Algebra.IsIntegral.isIntegral pb.gen
  refine ⟨minpoly (ZMod p) pb.gen, minpoly.monic hint, minpoly.irreducible hint, ?_⟩
  rw [pb.natDegree_minpoly, ← pb.finrank, GaloisField.finrank p hd.ne']

/-- Lift a monic degree-`d` polynomial `ψ ∈ (ZMod p)[X]` to a monic degree-`d` `ℤ[X]`. -/
private def liftMonicZMod (p d : ℕ) (ψ : (ZMod p)[X]) : ℤ[X] :=
  X ^ d + ∑ i : Fin d, C ((ZMod.val (ψ.coeff i.val) : ℕ) : ℤ) * X ^ i.val

private lemma liftMonicZMod_monic_and_deg {p d : ℕ} [Fact p.Prime] (hd : 0 < d)
    {ψ : (ZMod p)[X]} (hmon : ψ.Monic) (hdeg : ψ.natDegree = d) :
    (liftMonicZMod p d ψ).Monic ∧ (liftMonicZMod p d ψ).natDegree = d ∧
      (liftMonicZMod p d ψ).map (Int.castRingHom (ZMod p)) = ψ := by
  set R_low : ℤ[X] := ∑ i : Fin d, C ((ZMod.val (ψ.coeff i.val) : ℕ) : ℤ) * X ^ i.val
  have hlow_coeff : ∀ m : ℕ, d ≤ m → R_low.coeff m = 0 := fun m hm => by
    rw [coeff_sum_C_mul_X_pow, dite_eq_right_iff.mpr fun h => (by omega : False).elim]
  have hdeg_lt : R_low.degree < (X ^ d : ℤ[X]).degree := by
    rw [degree_X_pow]
    exact degree_lt_of_coeff_eq_zero hd hlow_coeff
  refine ⟨(monic_X_pow d).add_of_left hdeg_lt, ?_, ?_⟩
  · change (X ^ d + R_low).natDegree = d
    rw [natDegree_add_eq_left_of_degree_lt hdeg_lt, natDegree_X_pow]
  · ext m
    rw [coeff_map, liftMonicZMod, coeff_add, coeff_X_pow, coeff_sum_C_mul_X_pow]
    by_cases hmd : m < d
    · simp [hmd, Nat.ne_of_lt hmd]
    · by_cases hmeq : m = d
      · subst m
        simp only [↓reduceIte, lt_self_iff_false, ↓reduceDIte, add_zero, map_one]
        have hlc : ψ.coeff ψ.natDegree = 1 := hmon.leadingCoeff
        rwa [hdeg, eq_comm] at hlc
      · simp only [hmeq, ↓reduceIte, hmd, ↓reduceDIte, add_zero, map_zero]
        exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

private lemma prime_dvd_list_prod_mem {p : ℕ} (hp : Nat.Prime p) :
    ∀ {l : List ℕ}, p ∣ l.prod → ∃ q ∈ l, p ∣ q
  | [], hdvd => (hp.not_dvd_one hdvd).elim
  | q :: qs, hdvd => by
    rw [List.prod_cons] at hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · exact ⟨q, List.mem_cons_self, h1⟩
    · obtain ⟨r, hr, hpr⟩ := prime_dvd_list_prod_mem hp h2
      exact ⟨r, List.mem_cons_of_mem _ hr, hpr⟩

/-- Inductive CRT lift: for any duplicate-free list `ps` of primes and `0 < d`, there exists a
    single monic degree-`d` polynomial `Φ ∈ ℤ[X]` whose mod-`p` reduction is irreducible over
    `ZMod p` for every `p ∈ ps`. -/
lemma exists_crt_monic_irred_int_poly {d : ℕ} (hd : 0 < d) :
    ∀ (ps : List ℕ), ps.Nodup → (∀ p ∈ ps, Nat.Prime p) →
      ∃ Φ : ℤ[X], Φ.Monic ∧ Φ.natDegree = d ∧
        ∀ p ∈ ps, ∀ (_ : Fact p.Prime), Irreducible (Φ.map (Int.castRingHom (ZMod p)))
  | [], _, _ => ⟨X ^ d, monic_X_pow d, natDegree_X_pow d, fun _ h => (List.not_mem_nil h).elim⟩
  | p :: rest, hnodup, hprimes => by
    rw [List.nodup_cons] at hnodup
    have hp : Nat.Prime p := hprimes p List.mem_cons_self
    have hp_fact : Fact p.Prime := ⟨hp⟩
    obtain ⟨Φ₀, hmon₀, hdeg₀, hirr₀⟩ :=
      exists_crt_monic_irred_int_poly hd rest hnodup.2
        (fun q hq => hprimes q (List.mem_cons_of_mem _ hq))
    obtain ⟨ψ, hψ_mon, hψ_irr, hψ_deg⟩ := @exists_monic_irred_zmod p d hp_fact hd
    obtain ⟨hΨ_mon, hΨ_deg, hΨ_map⟩ := @liftMonicZMod_monic_and_deg p d hp_fact hd ψ hψ_mon hψ_deg
    set Ψ := liftMonicZMod p d ψ
    set Q : ℕ := rest.prod
    have hcop : Nat.Coprime Q p := by
      rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
      intro hdvd
      obtain ⟨q, hq_mem, hp_dvd_q⟩ := prime_dvd_list_prod_mem hp hdvd
      have hq_prime : Nat.Prime q := hprimes q (List.mem_cons_of_mem _ hq_mem)
      have hpq : p = q := (Nat.dvd_prime hq_prime).mp hp_dvd_q |>.resolve_left hp.ne_one
      exact hnodup.1 (hpq ▸ hq_mem)
    set u : ℤ := (Q : ℤ) * Nat.gcdA Q p
    have hu_bez : (1 : ℤ) - u = (p : ℤ) * Nat.gcdB Q p := by
      have hbez := Nat.gcd_eq_gcd_ab Q p
      rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
      dsimp [u]
      calc (1 : ℤ) - ↑Q * Nat.gcdA Q p
          = (↑Q * Nat.gcdA Q p + ↑p * Nat.gcdB Q p) - ↑Q * Nat.gcdA Q p := by rw [← hbez]
        _ = ↑p * Nat.gcdB Q p := by ring
    set Φ := Φ₀ + C u * (Ψ - Φ₀)
    have hdiff_coeff : ∀ m : ℕ, d ≤ m → (C u * (Ψ - Φ₀)).coeff m = 0 := by
      intro m hm
      rw [coeff_C_mul, coeff_sub]
      by_cases hmeq : m = d
      · rw [hmeq]
        have hcΨ : Ψ.coeff d = 1 := hΨ_deg ▸ hΨ_mon.leadingCoeff
        have hcΦ : Φ₀.coeff d = 1 := hdeg₀ ▸ hmon₀.leadingCoeff
        rw [hcΨ, hcΦ, sub_self, mul_zero]
      · rw [coeff_eq_zero_of_natDegree_lt (by omega),
          coeff_eq_zero_of_natDegree_lt (by omega), sub_self, mul_zero]
    have hdeg_lt : (C u * (Ψ - Φ₀)).degree < Φ₀.degree := by
      rw [degree_eq_natDegree hmon₀.ne_zero, hdeg₀]
      exact degree_lt_of_coeff_eq_zero hd hdiff_coeff
    refine ⟨Φ, hmon₀.add_of_left hdeg_lt,
      by rw [natDegree_add_eq_left_of_degree_lt hdeg_lt, hdeg₀], fun q hq hq_fact => ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq_rest
    · have hu_mod_p : (Int.castRingHom (ZMod q)) u = 1 := by
        have h1 : (Int.castRingHom (ZMod q)) ((1 : ℤ) - u) = 0 := by
          rw [hu_bez, map_mul]
          simp
        rw [map_sub, map_one, sub_eq_zero] at h1
        exact h1.symm
      have hmap_eq : Φ.map (Int.castRingHom (ZMod q)) = ψ := by
        dsimp [Φ]
        rw [Polynomial.map_add, Polynomial.map_mul, map_C, hu_mod_p, C_1, one_mul,
          Polynomial.map_sub, add_sub_cancel, hΨ_map]
      rwa [hmap_eq]
    · obtain ⟨k_div, hk_div⟩ := Int.ofNat_dvd.mpr (List.dvd_prod hq_rest)
      have hu_mod_q : (Int.castRingHom (ZMod q)) u = 0 := by
        dsimp [u]
        rw [hk_div]
        simp
      have hmap_eq : Φ.map (Int.castRingHom (ZMod q)) = Φ₀.map (Int.castRingHom (ZMod q)) := by
        dsimp [Φ]
        rw [Polynomial.map_add, Polynomial.map_mul, map_C, hu_mod_q, C_0, zero_mul, add_zero]
      rw [hmap_eq]
      exact hirr₀ q hq_rest hq_fact

end Cslib.Catalytic.NoncommPowering

end
