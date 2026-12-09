/-
Copyright (c) 2026 Abhradeep Thakurta, Daniel M. Roy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhradeep Thakurta, Daniel M. Roy
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Catalytic.NoncommPowering.Basic
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Prime.Int
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.PowerBasis
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Section 5a: Gray Code, Adjugate Bézout Inversion, Two-Modulus CRT, & Modular Lagrange Identity

Proves from first principles (`0` custom axioms) all number-theoretic and commutative-algebraic
building blocks for `Theorem 34.5`:
1. Binary Reflected Gray Code (`grayCode d`) of length `2^d` (`grayCode_length`, `grayCode_nodup`,
   `grayCode_zero`, adjacent single-coordinate `±1` step `grayCode_step_diff`, and
   `grayCode_nonzero_at_pos`).
2. Internal CRT lifting of monic degree-`d` irreducible polynomials over `ZMod p` to `ℤ[X]`,
   division-free adjugate Bézout inversion via `Matrix.mul_adjugate`, and modular Lagrange
   interpolation over `ℤ[X]`, packaged into `exists_two_modulus_sylvester_crt` (with
   bit-polynomial encoding `bitPoly` and quotient bridge `modByMonic_eq_iff_mk_eq`).
-/

public section

noncomputable section
open scoped BigOperators
open Polynomial

namespace Cslib.Catalytic.NoncommPowering

/-! ### 1. Binary Reflected Gray Code (`grayCode d`) -/

/-- `d`-bit Binary Reflected Gray Code as an explicit list of `2^d` bit-vectors `Fin d → Bool`. -/
@[expose] def grayCode : (d : ℕ) → List (Fin d → Bool)
  | 0 => [Fin.elim0]
  | d + 1 =>
    (grayCode d).map (Fin.cons (α := fun _ => Bool) false) ++
      (grayCode d).reverse.map (Fin.cons (α := fun _ => Bool) true)

lemma grayCode_length : ∀ d : ℕ, (grayCode d).length = 2 ^ d
  | 0 => rfl
  | d + 1 => by
    simp only [grayCode, List.length_append, List.length_map, List.length_reverse,
      grayCode_length d]
    ring

lemma grayCode_pos (d : ℕ) : 0 < (grayCode d).length := by
  rw [grayCode_length]; exact Nat.two_pow_pos d

private lemma finCons_bool_right_inj {d : ℕ} (b : Bool) :
    Function.Injective
      (Fin.cons (α := fun _ => Bool) b : (Fin d → Bool) → (Fin (d + 1) → Bool)) := by
  intro f g h
  ext i
  have hi := congrFun h i.succ
  simpa using hi

lemma grayCode_nodup : ∀ d : ℕ, (grayCode d).Nodup
  | 0 => List.nodup_singleton _
  | d + 1 => by
    rw [grayCode, List.nodup_append]
    refine ⟨(grayCode_nodup d).map (finCons_bool_right_inj false),
      (List.nodup_reverse.mpr (grayCode_nodup d)).map (finCons_bool_right_inj true), ?_⟩
    intro x hx y hy hxy
    rw [List.mem_map] at hx hy
    rcases hx with ⟨f, _, rfl⟩
    rcases hy with ⟨g, _, rfl⟩
    have h0 := congrFun hxy 0
    simp at h0

lemma grayCode_zero : ∀ d : ℕ, (grayCode d)[0]'(grayCode_pos d) = fun _ => false
  | 0 => by ext i; exact Fin.elim0 i
  | d + 1 => by
    have hpos := grayCode_pos d
    have hlen : 0 < ((grayCode d).map (Fin.cons (α := fun _ => Bool) false)).length := by
      simp [hpos]
    simp only [grayCode]
    rw [List.getElem_append_left hlen, List.getElem_map, grayCode_zero d]
    ext j
    refine Fin.cases ?_ (fun i => ?_) j <;> simp

private lemma grayCode_getElem_inj {d u v : ℕ} (hu : u < (grayCode d).length)
    (hv : v < (grayCode d).length)
    (heq : (grayCode d)[u]'hu = (grayCode d)[v]'hv) : u = v := by
  have hinj := List.nodup_iff_injective_get.mp (grayCode_nodup d)
  have hget : (grayCode d).get ⟨u, hu⟩ = (grayCode d).get ⟨v, hv⟩ := by
    simpa [List.get_eq_getElem] using heq
  exact congrArg Fin.val (hinj hget)

lemma grayCode_step_diff : ∀ (d : ℕ) (u : ℕ) (hu : u + 1 < (grayCode d).length),
    ∃ (j₀ : Fin d) (σ : ℤ), (σ = 1 ∨ σ = -1) ∧
      ∀ j : Fin d,
        ((Bool.toNat (((grayCode d)[u + 1]'hu) j) : ℕ) : ℤ) =
          ((Bool.toNat (((grayCode d)[u]'(Nat.lt_of_succ_lt hu)) j) : ℕ) : ℤ) +
            if j = j₀ then σ else 0
  | 0, u, hu => by
    rw [grayCode_length] at hu; omega
  | d + 1, u, hu => by
    have hLpos : 0 < (grayCode d).length := grayCode_pos d
    have hlen_tot : (grayCode (d + 1)).length = (grayCode d).length + (grayCode d).length := by
      simp [grayCode]
    by_cases hu1 : u + 1 < (grayCode d).length
    · obtain ⟨j₀, σ, hσ, hj⟩ := grayCode_step_diff d u hu1
      refine ⟨j₀.succ, σ, hσ, fun j => ?_⟩
      have hu0 : u < (grayCode d).length := Nat.lt_of_succ_lt hu1
      have ha : (grayCode (d + 1))[u + 1]'hu =
          Fin.cons (α := fun _ => Bool) false ((grayCode d)[u + 1]'hu1) := by
        simp only [grayCode]
        rw [List.getElem_append_left (by simpa using hu1), List.getElem_map]
      have hb : (grayCode (d + 1))[u]'(Nat.lt_of_succ_lt hu) =
          Fin.cons (α := fun _ => Bool) false ((grayCode d)[u]'hu0) := by
        simp only [grayCode]
        rw [List.getElem_append_left (by simpa using hu0), List.getElem_map]
      rw [ha, hb]
      refine Fin.cases ?_ (fun i => ?_) j
      · have hne : (0 : Fin (d + 1)) ≠ j₀.succ := (Fin.succ_ne_zero j₀).symm
        simp [hne]
      · simp only [Fin.cons_succ, Fin.succ_inj]
        exact hj i
    · by_cases hueq : u + 1 = (grayCode d).length
      · have hu_lt : u < (grayCode d).length := by omega
        refine ⟨0, 1, Or.inl rfl, fun j => ?_⟩
        have hb : (grayCode (d + 1))[u]'(Nat.lt_of_succ_lt hu) =
            Fin.cons (α := fun _ => Bool) false ((grayCode d)[u]'hu_lt) := by
          simp only [grayCode]
          rw [List.getElem_append_left (by simpa using hu_lt), List.getElem_map]
        have ha : (grayCode (d + 1))[u + 1]'hu =
            Fin.cons (α := fun _ => Bool) true ((grayCode d)[u]'hu_lt) := by
          simp only [grayCode]
          have hge : ((grayCode d).map (Fin.cons (α := fun _ => Bool) false)).length ≤ u + 1 := by
            simp [hueq]
          rw [List.getElem_append_right hge, List.getElem_map, List.getElem_reverse]
          congr 2
          simp only [List.length_map]
          omega
        rw [ha, hb]
        refine Fin.cases ?_ (fun i => ?_) j
        · simp
        · have hne : i.succ ≠ (0 : Fin (d + 1)) := Fin.succ_ne_zero i
          simp [hne]
      · have hge_u : (grayCode d).length ≤ u := by omega
        let v := (grayCode d).length - 1 - (u + 1 - (grayCode d).length)
        have hv1 : v + 1 < (grayCode d).length := by omega
        have hv0 : v < (grayCode d).length := Nat.lt_of_succ_lt hv1
        obtain ⟨j₀, σ, hσ, hj⟩ := grayCode_step_diff d v hv1
        refine ⟨j₀.succ, -σ, ?_, fun j => ?_⟩
        · rcases hσ with rfl | rfl
          · exact Or.inr rfl
          · exact Or.inl (by decide)
        · have ha : (grayCode (d + 1))[u + 1]'hu =
              Fin.cons (α := fun _ => Bool) true ((grayCode d)[v]'hv0) := by
            simp only [grayCode]
            have hge1 :
                ((grayCode d).map (Fin.cons (α := fun _ => Bool) false)).length ≤ u + 1 := by
              simp; omega
            rw [List.getElem_append_right hge1, List.getElem_map, List.getElem_reverse]
            congr 2
            simp only [List.length_map, v]
          have hb : (grayCode (d + 1))[u]'(Nat.lt_of_succ_lt hu) =
              Fin.cons (α := fun _ => Bool) true ((grayCode d)[v + 1]'hv1) := by
            simp only [grayCode]
            have hge0 : ((grayCode d).map (Fin.cons (α := fun _ => Bool) false)).length ≤ u := by
              simpa using hge_u
            rw [List.getElem_append_right hge0, List.getElem_map, List.getElem_reverse]
            congr 2
            simp only [List.length_map, v]
            omega
          rw [ha, hb]
          refine Fin.cases ?_ (fun i => ?_) j
          · have hne : (0 : Fin (d + 1)) ≠ j₀.succ := (Fin.succ_ne_zero j₀).symm
            simp [hne]
          · simp only [Fin.cons_succ, Fin.succ_inj]
            have hi := hj i
            split_ifs at hi ⊢ <;> omega

lemma grayCode_nonzero_at_pos {d k : ℕ} (hk1 : 1 ≤ k) (hk_lt : k < (grayCode d).length) :
    ∃ j₁ : Fin d, ((grayCode d)[k]'hk_lt) j₁ = true := by
  by_contra hall
  have hall' : ∀ j : Fin d, ((grayCode d)[k]'hk_lt) j ≠ true := fun j hj => hall ⟨j, hj⟩
  have heq : (grayCode d)[k]'hk_lt = (grayCode d)[0]'(grayCode_pos d) := by
    rw [grayCode_zero]
    ext j
    cases hbj : ((grayCode d)[k]'hk_lt) j
    · rfl
    · exact (hall' j hbj).elim
  have hk0 : k = 0 := grayCode_getElem_inj hk_lt (grayCode_pos d) heq
  omega

/-! ### 2. Monic Irreducible Polynomials over `ZMod p` and Inductive CRT Lifting -/

private lemma exists_monic_irred_zmod (p d : ℕ) [Fact p.Prime] (hd : 0 < d) :
    ∃ ψ : (ZMod p)[X], ψ.Monic ∧ Irreducible ψ ∧ ψ.natDegree = d := by
  let pb : PowerBasis (ZMod p) (GaloisField p d) :=
    Field.powerBasisOfFiniteOfSeparable (ZMod p) (GaloisField p d)
  have hint : IsIntegral (ZMod p) pb.gen := Algebra.IsIntegral.isIntegral pb.gen
  refine ⟨minpoly (ZMod p) pb.gen, minpoly.monic hint, minpoly.irreducible hint, ?_⟩
  rw [pb.natDegree_minpoly, ← pb.finrank, GaloisField.finrank p hd.ne']

private lemma natDegree_lt_of_coeff_eq_zero {R : Type*} [Semiring R] {P : R[X]} {d : ℕ}
    (hd : 0 < d) (h : ∀ m : ℕ, d ≤ m → P.coeff m = 0) : P.natDegree < d := by
  have hle : P.natDegree ≤ d - 1 :=
    natDegree_le_iff_coeff_eq_zero.mpr fun m hm => h m (by omega)
  omega

/-- Lift a monic degree-`d` polynomial `ψ ∈ (ZMod p)[X]` (`p ≥ 2`) to a monic degree-`d` `ℤ[X]`. -/
private def liftMonicZMod (p d : ℕ) (ψ : (ZMod p)[X]) : ℤ[X] :=
  X ^ d + ∑ i : Fin d, C ((ZMod.val (ψ.coeff i.val) : ℕ) : ℤ) * X ^ i.val

private lemma liftMonicZMod_monic_and_deg {p d : ℕ} [Fact p.Prime] (hd : 0 < d)
    {ψ : (ZMod p)[X]} (hmon : ψ.Monic) (hdeg : ψ.natDegree = d) :
    (liftMonicZMod p d ψ).Monic ∧ (liftMonicZMod p d ψ).natDegree = d ∧
      (liftMonicZMod p d ψ).map (Int.castRingHom (ZMod p)) = ψ := by
  set R_low : ℤ[X] := ∑ i : Fin d, C ((ZMod.val (ψ.coeff i.val) : ℕ) : ℤ) * X ^ i.val
  have hlow_coeff : ∀ m : ℕ, d ≤ m → R_low.coeff m = 0 := by
    intro m hm
    rw [finsetSum_coeff]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [coeff_C_mul, coeff_X_pow, ite_eq_right_iff.mpr fun h => (by omega : m ≠ i.val) h |>.elim,
      mul_zero]
  have hdeg_lt : R_low.degree < (X ^ d : ℤ[X]).degree := by
    by_cases hR0 : R_low = 0
    · rw [hR0, degree_zero, degree_X_pow]
      exact WithBot.bot_lt_coe d
    · rw [degree_eq_natDegree hR0, degree_X_pow]
      exact WithBot.coe_lt_coe.mpr (natDegree_lt_of_coeff_eq_zero hd hlow_coeff)
  have hL_monic : (liftMonicZMod p d ψ).Monic :=
    (monic_X_pow d).add_of_left hdeg_lt
  have hL_deg : (liftMonicZMod p d ψ).natDegree = d := by
    change (X ^ d + R_low).natDegree = d
    rw [natDegree_add_eq_left_of_degree_lt hdeg_lt, natDegree_X_pow]
  refine ⟨hL_monic, hL_deg, ?_⟩
  ext m
  rw [coeff_map, liftMonicZMod, coeff_add, coeff_X_pow, finsetSum_coeff]
  by_cases hmd : m < d
  · rw [ite_eq_right_iff.mpr fun h => (by omega : m ≠ d) h |>.elim, zero_add]
    let im : Fin d := ⟨m, hmd⟩
    have hsum : (∑ x : Fin d, (C ((ZMod.val (ψ.coeff x.val) : ℕ) : ℤ) * X ^ x.val : ℤ[X]).coeff m) =
        ((ZMod.val (ψ.coeff m) : ℕ) : ℤ) := by
      rw [Finset.sum_eq_single im]
      · dsimp only [im]
        rw [coeff_C_mul, coeff_X_pow, ite_eq_left_iff.mpr fun h => (h rfl).elim, mul_one]
      · intro j _ hj
        have hjne : m ≠ j.val := fun h => hj (Fin.ext h.symm)
        rw [coeff_C_mul, coeff_X_pow, ite_eq_right_iff.mpr fun h => (hjne h).elim, mul_zero]
      · intro hnot; exact (hnot (Finset.mem_univ im)).elim
    rw [hsum]
    simp
  · by_cases hmeq : m = d
    · rw [hmeq, ite_eq_left_iff.mpr fun h => (h rfl).elim,
        show (∑ x : Fin d, _) = R_low.coeff d from (finsetSum_coeff _ _ _).symm,
        hlow_coeff d le_rfl, add_zero, map_one]
      have hlc : ψ.coeff ψ.natDegree = 1 := hmon.leadingCoeff
      rw [hdeg] at hlc
      exact hlc.symm
    · rw [ite_eq_right_iff.mpr fun h => (hmeq h).elim,
        show (∑ x : Fin d, _) = R_low.coeff m from (finsetSum_coeff _ _ _).symm,
        hlow_coeff m (by omega), add_zero, map_zero]
      exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

/-- Inductive CRT lift: for any duplicate-free list `ps` of primes and `0 < d`, there exists a
    single monic degree-`d` polynomial `Φ ∈ ℤ[X]` whose mod-`p` reduction is irreducible over
    `ZMod p` for every `p ∈ ps`. -/
private lemma exists_crt_monic_irred_int_poly {d : ℕ} (hd : 0 < d) :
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
      dsimp only [Q] at hdvd
      have hex_q : ∃ q ∈ rest, p ∣ q := by
        clear * - hp hdvd
        induction rest with
        | nil =>
          exfalso
          exact hp.not_dvd_one hdvd
        | cons q qs ih =>
          rw [List.prod_cons] at hdvd
          rcases hp.dvd_mul.mp hdvd with h1 | h2
          · exact ⟨q, List.mem_cons_self, h1⟩
          · obtain ⟨r, hr, hpr⟩ := ih h2
            exact ⟨r, List.mem_cons_of_mem _ hr, hpr⟩
      obtain ⟨q, hq_mem, hp_dvd_q⟩ := hex_q
      have hq_prime : Nat.Prime q := hprimes q (List.mem_cons_of_mem _ hq_mem)
      have hpq : p = q := (Nat.dvd_prime hq_prime).mp hp_dvd_q |>.resolve_left hp.ne_one
      subst hpq
      exact hnodup.1 hq_mem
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
      · subst hmeq
        have hcΨ : Ψ.coeff Ψ.natDegree = 1 := hΨ_mon.leadingCoeff
        have hcΦ : Φ₀.coeff Φ₀.natDegree = 1 := hmon₀.leadingCoeff
        rw [hΨ_deg] at hcΨ
        rw [hdeg₀] at hcΦ
        rw [hcΨ, hcΦ, sub_self, mul_zero]
      · rw [coeff_eq_zero_of_natDegree_lt (by omega),
          coeff_eq_zero_of_natDegree_lt (by omega), sub_self, mul_zero]
    have hdeg_lt : (C u * (Ψ - Φ₀)).degree < Φ₀.degree := by
      by_cases h0 : C u * (Ψ - Φ₀) = 0
      · rw [h0, degree_zero, degree_eq_natDegree hmon₀.ne_zero]
        exact WithBot.bot_lt_coe _
      · rw [degree_eq_natDegree h0, degree_eq_natDegree hmon₀.ne_zero, hdeg₀]
        exact WithBot.coe_lt_coe.mpr (natDegree_lt_of_coeff_eq_zero hd hdiff_coeff)
    have hΦ_mon : Φ.Monic := hmon₀.add_of_left hdeg_lt
    have hΦ_deg : Φ.natDegree = d := by
      dsimp [Φ]
      rw [natDegree_add_eq_left_of_degree_lt hdeg_lt, hdeg₀]
    refine ⟨Φ, hΦ_mon, hΦ_deg, ?_⟩
    intro q hq hq_fact
    rcases List.mem_cons.mp hq with rfl | hq_rest
    · have hu_mod_p : (Int.castRingHom (ZMod q)) u = 1 := by
        have h1 : (Int.castRingHom (ZMod q)) ((1 : ℤ) - u) = 0 := by
          rw [hu_bez, map_mul]
          have hp0 : (Int.castRingHom (ZMod q)) (q : ℤ) = 0 := by simp
          rw [hp0, zero_mul]
        rw [map_sub, map_one, sub_eq_zero] at h1
        exact h1.symm
      have hmap_eq : Φ.map (Int.castRingHom (ZMod q)) = ψ := by
        dsimp [Φ]
        rw [Polynomial.map_add, Polynomial.map_mul, map_C, hu_mod_p, C_1, one_mul,
          Polynomial.map_sub, add_sub_cancel, hΨ_map]
      rw [hmap_eq]
      exact hψ_irr
    · have hq_dvd_Q : (q : ℤ) ∣ (Q : ℤ) :=
        Int.ofNat_dvd.mpr (List.dvd_prod hq_rest)
      have hu_mod_q : (Int.castRingHom (ZMod q)) u = 0 := by
        rcases hq_dvd_Q with ⟨k_div, hk_div⟩
        dsimp [u]
        rw [hk_div]
        simp
      have hmap_eq : Φ.map (Int.castRingHom (ZMod q)) = Φ₀.map (Int.castRingHom (ZMod q)) := by
        dsimp [Φ]
        rw [Polynomial.map_add, Polynomial.map_mul, map_C, hu_mod_q, C_0, zero_mul, add_zero]
      rw [hmap_eq]
      exact hirr₀ q hq_rest hq_fact

/-! ### 3. Division-Free Adjugate Bézout Inversion Modulo Monic `Φ` -/

/-- Multiplication-by-`δ` matrix mod monic degree-`d` `Φ` in the power basis `1, …, X^{d-1}`. -/
private def mulMat {R : Type*} [CommRing R] (Φ δ : R[X]) (d : ℕ) : Matrix (Fin d) (Fin d) R :=
  Matrix.of fun i j => ((δ * X ^ j.val) %ₘ Φ).coeff i.val

private lemma poly_eq_sum_fin_of_natDegree_lt {R : Type*} [CommRing R] {d : ℕ} {P : R[X]}
    (h : ∀ m : ℕ, d ≤ m → P.coeff m = 0) :
    P = ∑ i : Fin d, C (P.coeff i.val) * X ^ i.val := by
  ext m
  rw [finsetSum_coeff]
  by_cases hmd : m < d
  · let im : Fin d := ⟨m, hmd⟩
    rw [Finset.sum_eq_single im]
    · simp [im]
    · intro j _ hj
      have hjne : m ≠ j.val := fun heq => hj (Fin.ext heq.symm)
      rw [coeff_C_mul, coeff_X_pow, ite_eq_right_iff.mpr fun h => (hjne h).elim, mul_zero]
    · intro hnot; exact (hnot (Finset.mem_univ im)).elim
  · rw [h m (Nat.le_of_not_lt hmd), eq_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hj_lt := j.isLt
    rw [coeff_C_mul, coeff_X_pow, ite_eq_right_iff.mpr fun h => (by omega : m ≠ j.val) h |>.elim,
      mul_zero]

private lemma modByMonic_coeff_ge_zero {R : Type*} [CommRing R]
    {d : ℕ} (hd : 0 < d) {Φ : R[X]} (hΦ : Φ.Monic) (hdeg : Φ.natDegree = d)
    (P : R[X]) {m : ℕ} (hm : d ≤ m) :
    (P %ₘ Φ).coeff m = 0 := by
  have hΦ_ne1 : Φ ≠ 1 := by
    intro h1; rw [h1, natDegree_one] at hdeg; omega
  have hlt := natDegree_modByMonic_lt P hΦ hΦ_ne1
  rw [hdeg] at hlt
  exact coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hlt hm)

lemma modByMonic_eq_iff_mk_eq {R : Type*} [CommRing R] {Φ P Q : R[X]} (hΦ : Φ.Monic) :
    P %ₘ Φ = Q %ₘ Φ ↔ AdjoinRoot.mk Φ P = AdjoinRoot.mk Φ Q := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := congrArg (AdjoinRoot.mk Φ) h
    rwa [← AdjoinRoot.modByMonicHom_mk hΦ, ← AdjoinRoot.modByMonicHom_mk hΦ,
      AdjoinRoot.mk_leftInverse hΦ, AdjoinRoot.mk_leftInverse hΦ] at this
  · exact congrArg (AdjoinRoot.modByMonicHom hΦ) h

/-- Adjugate Bézout polynomial `B` (`degree < d`): `(δ * B) %ₘ Φ = C (det (mulMat Φ δ d))`. -/
private def bezoutInvPoly {R : Type*} [CommRing R] (Φ δ : R[X]) (d : ℕ) (hd : 0 < d) : R[X] :=
  let A := mulMat Φ δ d
  ∑ j : Fin d, C (Matrix.adjugate A j ⟨0, hd⟩) * X ^ j.val

private lemma bezoutInvPoly_modByMonic {R : Type*} [CommRing R] [Nontrivial R]
    {d : ℕ} (hd : 0 < d) {Φ : R[X]} (hΦ : Φ.Monic) (hdeg : Φ.natDegree = d) (δ : R[X]) :
    (δ * bezoutInvPoly Φ δ d hd) %ₘ Φ = C (mulMat Φ δ d).det := by
  set A := mulMat Φ δ d
  have hmk : AdjoinRoot.mk Φ (δ * bezoutInvPoly Φ δ d hd) =
      AdjoinRoot.mk Φ (C A.det) := by
    rw [bezoutInvPoly, Finset.mul_sum, map_sum]
    have hstep : ∀ j : Fin d,
        AdjoinRoot.mk Φ (δ * (C (Matrix.adjugate A j ⟨0, hd⟩) * X ^ j.val)) =
        ∑ i : Fin d, AdjoinRoot.mk Φ
          (C (Matrix.adjugate A j ⟨0, hd⟩) * (C (A i j) * X ^ i.val)) := by
      intro j
      have hcomm : δ * (C (Matrix.adjugate A j ⟨0, hd⟩) * X ^ j.val) =
          C (Matrix.adjugate A j ⟨0, hd⟩) * (δ * X ^ j.val) := by ring
      have hexp_j : (δ * X ^ j.val) %ₘ Φ = ∑ i : Fin d, C (A i j) * X ^ i.val := by
        rw [poly_eq_sum_fin_of_natDegree_lt (fun m hm => modByMonic_coeff_ge_zero hd hΦ hdeg _ hm)]
        refine Finset.sum_congr rfl fun i _ => rfl
      have hmk_j : AdjoinRoot.mk Φ (δ * X ^ j.val) =
          AdjoinRoot.mk Φ (∑ i : Fin d, C (A i j) * X ^ i.val) := by
        rw [← hexp_j, ← AdjoinRoot.modByMonicHom_mk hΦ, AdjoinRoot.mk_leftInverse hΦ]
      rw [hcomm, map_mul, hmk_j, ← map_mul, Finset.mul_sum, map_sum]
    have hsum1 : ∑ j : Fin d, AdjoinRoot.mk Φ (δ * (C (Matrix.adjugate A j ⟨0, hd⟩) * X ^ j.val)) =
        ∑ j : Fin d, ∑ i : Fin d,
          AdjoinRoot.mk Φ (C (Matrix.adjugate A j ⟨0, hd⟩) * (C (A i j) * X ^ i.val)) :=
      Finset.sum_congr rfl fun j _ => hstep j
    rw [hsum1, Finset.sum_comm]
    have hsum_i : ∑ x : Fin d, ∑ y : Fin d,
        (AdjoinRoot.mk Φ) (C (Matrix.adjugate A y ⟨0, hd⟩) * (C (A x y) * X ^ x.val)) =
        ∑ i : Fin d, (AdjoinRoot.mk Φ) (C ((A * Matrix.adjugate A) i ⟨0, hd⟩) * X ^ i.val) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← map_sum]
      congr 1
      rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul]; ring
    rw [hsum_i, Matrix.mul_adjugate]
    rw [Finset.sum_eq_single ⟨0, hd⟩]
    · simp
    · intro i _ hi
      have h0 : (A.det • (1 : Matrix (Fin d) (Fin d) R)) i ⟨0, hd⟩ = 0 := by
        simp [Matrix.one_apply_ne hi]
      rw [h0, C_0, zero_mul, map_zero]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  have hmod := (modByMonic_eq_iff_mk_eq hΦ).mpr hmk
  have hC_mod : (C A.det : R[X]) %ₘ Φ = C A.det := by
    rw [modByMonic_eq_self_iff hΦ, degree_eq_natDegree hΦ.ne_zero, hdeg]
    exact lt_of_le_of_lt degree_C_le (WithBot.coe_lt_coe.mpr hd)
  rwa [hC_mod] at hmod

private lemma mulMat_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {Φ : R[X]} (hΦ : Φ.Monic) (δ : R[X]) (d : ℕ) :
    f.mapMatrix (mulMat Φ δ d) = mulMat (Φ.map f) (δ.map f) d := by
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, mulMat, Matrix.of_apply,
    ← coeff_map, map_modByMonic _ hΦ, Polynomial.map_mul, Polynomial.map_pow, map_X]

private lemma sum_C_mul_C_mul_X_pow {R : Type*} [CommRing R] {d : ℕ}
    (f g : Fin d → R) (n : ℕ) :
    ∑ x : Fin d, C (f x) * (C (g x) * X ^ n) =
      C (∑ j : Fin d, g j * f j) * X ^ n := by
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul]
  ring

private lemma mulMat_det_ne_zero_of_irred {K : Type*} [Field K] {d : ℕ} (hd : 0 < d)
    {ψ δ : K[X]} (hψ_mon : ψ.Monic) (hψ_irr : Irreducible ψ) (hψ_deg : ψ.natDegree = d)
    (hδ_ne : δ ≠ 0) (hδ_deg : δ.natDegree < d) :
    (mulMat ψ δ d).det ≠ 0 := by
  have hnot_dvd : ¬ (ψ ∣ δ) := hψ_mon.not_dvd_of_natDegree_lt hδ_ne (hψ_deg ▸ hδ_deg)
  have hcop : IsCoprime ψ δ := hψ_irr.coprime_iff_not_dvd.mpr hnot_dvd
  rcases hcop with ⟨U, V, hUV⟩
  let M_δ := mulMat ψ δ d
  let M_V := mulMat ψ V d
  have hprod : M_δ * M_V = 1 := by
    ext i k
    rw [Matrix.mul_apply]
    have hmk : AdjoinRoot.mk ψ (∑ j : Fin d, C (M_V j k) * (δ * X ^ j.val)) =
        AdjoinRoot.mk ψ (X ^ k.val) := by
      have hV_exp : V * X ^ k.val %ₘ ψ = ∑ j : Fin d, C (M_V j k) * X ^ j.val := by
        rw [poly_eq_sum_fin_of_natDegree_lt
          (fun m hm => modByMonic_coeff_ge_zero hd hψ_mon hψ_deg _ hm)]
        refine Finset.sum_congr rfl fun j _ => rfl
      have h1 : AdjoinRoot.mk ψ (V * X ^ k.val %ₘ ψ) = AdjoinRoot.mk ψ (V * X ^ k.val) := by
        rw [← AdjoinRoot.modByMonicHom_mk hψ_mon, AdjoinRoot.mk_leftInverse hψ_mon]
      have h2 : ∑ j : Fin d, C (M_V j k) * (δ * X ^ j.val) =
          δ * ∑ j : Fin d, C (M_V j k) * X ^ j.val := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [h2, map_mul, ← hV_exp, h1, ← map_mul]
      have hkey : δ * (V * X ^ k.val) - X ^ k.val = -(ψ * (U * X ^ k.val)) := by
        calc δ * (V * X ^ k.val) - X ^ k.val
            = (U * ψ + V * δ) * X ^ k.val - X ^ k.val - U * ψ * X ^ k.val := by ring
          _ = 1 * X ^ k.val - X ^ k.val - U * ψ * X ^ k.val := by rw [hUV]
          _ = -(ψ * (U * X ^ k.val)) := by ring
      rw [AdjoinRoot.mk_eq_mk]
      exact ⟨-(U * X ^ k.val), by rw [hkey]; ring⟩
    have hstep_sum : AdjoinRoot.mk ψ (∑ j : Fin d, C (M_V j k) * (δ * X ^ j.val)) =
        AdjoinRoot.mk ψ (∑ r : Fin d, C (∑ j : Fin d, M_δ r j * M_V j k) * X ^ r.val) := by
      rw [map_sum]
      have hstep_j : ∀ j : Fin d,
          AdjoinRoot.mk ψ (C (M_V j k) * (δ * X ^ j.val)) =
          ∑ r : Fin d, AdjoinRoot.mk ψ (C (M_V j k) * (C (M_δ r j) * X ^ r.val)) := by
        intro j
        have hexp_j : (δ * X ^ j.val) %ₘ ψ = ∑ r : Fin d, C (M_δ r j) * X ^ r.val := by
          rw [poly_eq_sum_fin_of_natDegree_lt
            (fun m hm => modByMonic_coeff_ge_zero hd hψ_mon hψ_deg _ hm)]
          refine Finset.sum_congr rfl fun r _ => rfl
        have hmk_j : AdjoinRoot.mk ψ (δ * X ^ j.val) =
            AdjoinRoot.mk ψ (∑ r : Fin d, C (M_δ r j) * X ^ r.val) := by
          rw [← hexp_j, ← AdjoinRoot.modByMonicHom_mk hψ_mon, AdjoinRoot.mk_leftInverse hψ_mon]
        rw [map_mul, hmk_j, ← map_mul, Finset.mul_sum, map_sum]
      have hsum1 : ∑ j : Fin d, AdjoinRoot.mk ψ (C (M_V j k) * (δ * X ^ j.val)) =
          ∑ j : Fin d, ∑ r : Fin d, AdjoinRoot.mk ψ (C (M_V j k) * (C (M_δ r j) * X ^ r.val)) :=
        Finset.sum_congr rfl fun j _ => hstep_j j
      rw [hsum1, Finset.sum_comm, map_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← map_sum]
      congr 1
      exact sum_C_mul_C_mul_X_pow (fun j => M_V j k) (fun j => M_δ r j) r.val
    rw [hstep_sum] at hmk
    have hmod_eq := (modByMonic_eq_iff_mk_eq hψ_mon).mpr hmk
    have hlhs_deg : (∑ r : Fin d, C (∑ j : Fin d, M_δ r j * M_V j k) * X ^ r.val) %ₘ ψ =
        ∑ r : Fin d, C (∑ j : Fin d, M_δ r j * M_V j k) * X ^ r.val := by
      rw [modByMonic_eq_self_iff hψ_mon, degree_eq_natDegree hψ_mon.ne_zero, hψ_deg]
      by_cases h0 : (∑ r : Fin d, C (∑ j : Fin d, M_δ r j * M_V j k) * X ^ r.val) = 0
      · rw [h0, degree_zero]; exact WithBot.bot_lt_coe d
      · rw [degree_eq_natDegree h0]
        refine WithBot.coe_lt_coe.mpr (natDegree_lt_of_coeff_eq_zero hd fun m hm => ?_)
        rw [finsetSum_coeff]
        refine Finset.sum_eq_zero fun r _ => ?_
        have hne_mr : m ≠ r.val := Nat.ne_of_gt (lt_of_lt_of_le r.isLt hm)
        rw [coeff_C_mul, coeff_X_pow, ite_eq_right_iff.mpr fun h => (hne_mr h).elim,
          mul_zero]
    have hrhs_deg : (X ^ k.val : K[X]) %ₘ ψ = X ^ k.val := by
      rw [modByMonic_eq_self_iff hψ_mon, degree_eq_natDegree hψ_mon.ne_zero, hψ_deg, degree_X_pow]
      exact WithBot.coe_lt_coe.mpr k.isLt
    rw [hlhs_deg, hrhs_deg] at hmod_eq
    have hcoeff := congrArg (fun P => P.coeff i.val) hmod_eq
    rw [finsetSum_coeff, coeff_X_pow] at hcoeff
    have hsum_i : (∑ x : Fin d, (C (∑ j : Fin d, M_δ x j * M_V j k) * X ^ x.val).coeff i.val) =
        ∑ j : Fin d, M_δ i j * M_V j k := by
      rw [Finset.sum_eq_single i]
      · rw [coeff_C_mul, coeff_X_pow, ite_eq_left_iff.mpr fun h => (h rfl).elim, mul_one]
      · intro r _ hr
        have hne : i.val ≠ r.val := fun h => hr (Fin.ext h.symm)
        rw [coeff_C_mul, coeff_X_pow, ite_eq_right_iff.mpr fun h => (hne h).elim, mul_zero]
      · intro hnot; exact (hnot (Finset.mem_univ i)).elim
    rw [hsum_i] at hcoeff
    have hik : (i.val = k.val) ↔ (i = k) := ⟨Fin.ext, congrArg Fin.val⟩
    simpa [hik, Matrix.one_apply] using hcoeff
  intro hdet0
  have h1 := congrArg Matrix.det hprod
  rw [Matrix.det_mul, hdet0, zero_mul, Matrix.det_one] at h1
  exact zero_ne_one h1

/-! ### 4. Gray-Code Polynomials & Modular Lagrange Interpolation over `AdjoinRoot Φ` -/

/-- Integer polynomial `γ(t) = ∑_{j < d} g_j t^j ∈ ℤ[X]` of a `d`-bit vector `g : Fin d → Bool`. -/
@[expose] def bitPoly {d : ℕ} (g : Fin d → Bool) : ℤ[X] :=
  ∑ j : Fin d, C ((Bool.toNat (g j) : ℕ) : ℤ) * X ^ j.val

private lemma bitPoly_sub_mod_p_ne_zero {d p : ℕ} [Fact p.Prime] {g₁ g₂ : Fin d → Bool}
    (hne : g₁ ≠ g₂) :
    ((bitPoly g₁ - bitPoly g₂).map (Int.castRingHom (ZMod p))) ≠ 0 ∧
      ((bitPoly g₁ - bitPoly g₂).map (Int.castRingHom (ZMod p))).natDegree < d := by
  have hex : ∃ j : Fin d, g₁ j ≠ g₂ j := by
    by_contra hall
    exact hne (funext fun j => Decidable.byContradiction fun hj => hall ⟨j, hj⟩)
  rcases hex with ⟨j₀, hj₀⟩
  have hd : 0 < d := Nat.zero_lt_of_lt j₀.isLt
  have hcoeff_j₀ : ((bitPoly g₁ - bitPoly g₂).map (Int.castRingHom (ZMod p))).coeff j₀.val ≠ 0 := by
    rw [coeff_map, coeff_sub, bitPoly, bitPoly, finsetSum_coeff, finsetSum_coeff]
    have hs : ∀ g : Fin d → Bool,
        (∑ x : Fin d, (C ((Bool.toNat (g x) : ℕ) : ℤ) * X ^ x.val).coeff j₀.val) =
          ((Bool.toNat (g j₀) : ℕ) : ℤ) := by
      intro g
      rw [Finset.sum_eq_single j₀]
      · simp
      · intro j _ hj
        rw [coeff_C_mul, coeff_X_pow,
          ite_eq_right_iff.mpr fun h => (hj (Fin.ext h.symm)).elim, mul_zero]
      · intro hnot; exact (hnot (Finset.mem_univ j₀)).elim
    rw [hs g₁, hs g₂]
    cases hb1 : g₁ j₀ <;> cases hb2 : g₂ j₀
    · exact (hj₀ (hb1.trans hb2.symm)).elim
    · simp
    · simp
    · exact (hj₀ (hb1.trans hb2.symm)).elim
  have hmap_ne : (bitPoly g₁ - bitPoly g₂).map (Int.castRingHom (ZMod p)) ≠ 0 := by
    intro h0; rw [h0, coeff_zero] at hcoeff_j₀; exact hcoeff_j₀ rfl
  refine ⟨hmap_ne, natDegree_lt_of_coeff_eq_zero hd fun m hm => ?_⟩
  rw [coeff_map, coeff_sub, bitPoly, bitPoly, finsetSum_coeff, finsetSum_coeff]
  have hs0 : ∀ g : Fin d → Bool,
      (∑ x : Fin d, (C ((Bool.toNat (g x) : ℕ) : ℤ) * X ^ x.val).coeff m) = 0 := by
    intro g
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [coeff_C_mul, coeff_X_pow,
      ite_eq_right_iff.mpr fun h => (by omega : m ≠ j.val) h |>.elim, mul_zero]
  rw [hs0 g₁, hs0 g₂, sub_self, map_zero]

private lemma adjoinRoot_int_smul_eq_zero {Φ : ℤ[X]} (hΦ : Φ.Monic) {r : ℤ} (hr : r ≠ 0)
    {z : AdjoinRoot Φ} (hz : (r : AdjoinRoot Φ) * z = 0) : z = 0 := by
  have hsmul : r • z = 0 := by rwa [zsmul_eq_mul]
  have hmod := congrArg (AdjoinRoot.modByMonicHom hΦ) hsmul
  rw [LinearMap.map_smul, LinearMap.map_zero] at hmod
  have hmod0 : AdjoinRoot.modByMonicHom hΦ z = 0 := by
    ext m
    have hm := congrArg (fun P => P.coeff m) hmod
    rw [Polynomial.smul_eq_C_mul, coeff_C_mul, coeff_zero] at hm
    exact (mul_eq_zero.mp hm).resolve_left hr
  have := congrArg (AdjoinRoot.mk Φ) hmod0
  rwa [AdjoinRoot.mk_leftInverse hΦ, map_zero] at this

private lemma poly_dvd_prod_X_sub_C_of_roots {A : Type*} [CommRing A]
    {ι : Type*} (s : Finset ι) (x : ι → A)
    (hreg : ∀ u ∈ s, ∀ v ∈ s, u ≠ v → ∀ z : A, (x u - x v) * z = 0 → z = 0)
    {H : A[X]} (hroots : ∀ u ∈ s, H.eval (x u) = 0) :
    (∏ u ∈ s, (X - C (x u))) ∣ H := by
  classical
  induction s using Finset.induction_on generalizing H with
  | empty => simp
  | @insert a s ha ih =>
    have ha_mem : a ∈ insert a s := Finset.mem_insert_self a s
    have hdiv_a : (X - C (x a)) ∣ H := dvd_iff_isRoot.mpr (hroots a ha_mem)
    rcases hdiv_a with ⟨Q, hQ⟩
    rw [Finset.prod_insert ha, hQ]
    refine mul_dvd_mul_left _ (ih ?_ ?_)
    · intro u hu v hv huv
      exact hreg u (Finset.mem_insert_of_mem hu) v (Finset.mem_insert_of_mem hv) huv
    · intro u hu
      have hu_ne : u ≠ a := fun heq => ha (heq ▸ hu)
      have hev0 := hroots u (Finset.mem_insert_of_mem hu)
      rw [hQ, eval_mul, eval_sub, eval_X, eval_C] at hev0
      exact hreg u (Finset.mem_insert_of_mem hu) a ha_mem hu_ne _ hev0

private lemma prod_C_mul_X_sub_C_deg_and_top {A : Type*} [CommRing A]
    {ι : Type*} (s : Finset ι) (b c : ι → A) :
    (∀ m : ℕ, s.card < m → (∏ v ∈ s, (C (b v) * (X - C (c v)))).coeff m = 0) ∧
      (∏ v ∈ s, (C (b v) * (X - C (c v)))).coeff s.card = ∏ v ∈ s, b v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun m hm => ?_, by simp⟩
    rw [Finset.card_empty] at hm
    cases m with
    | zero => omega
    | succ m' => simp [coeff_one]
  | @insert a s ha ih =>
    rcases ih with ⟨hdeg, htop⟩
    rw [Finset.card_insert_of_notMem ha]
    set P := ∏ v ∈ s, (C (b v) * (X - C (c v)))
    have hexp : (∏ v ∈ insert a s, (C (b v) * (X - C (c v)))) =
        C (b a) * (X * P) - C (b a * c a) * P := by
      rw [Finset.prod_insert ha, map_mul]; ring
    refine ⟨fun m hm => ?_, ?_⟩
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, (Nat.sub_add_cancel (by omega)).symm⟩
      rw [hexp, coeff_sub, coeff_C_mul, coeff_X_mul, coeff_C_mul,
        hdeg m' (by omega), hdeg (m' + 1) (by omega), mul_zero, mul_zero, sub_self]
    · rw [hexp, coeff_sub, coeff_C_mul, coeff_C_mul, hdeg (s.card + 1) (Nat.lt_succ_self _),
        mul_zero, sub_zero]
      have hX_mul : (X * P).coeff (s.card + 1) = P.coeff s.card := by
        rw [mul_comm, coeff_mul_X]
      rw [hX_mul, htop, Finset.prod_insert ha]

/-- **Modular Lagrange Interpolation Lemma (`core identity in Theorem 34.5`):**
    Given a monic degree-`d` polynomial `Φ ∈ ℤ[X]` whose mod-`p` reduction is irreducible over
    `ZMod p` for every `p` in a non-empty prime set (or for a single prime `p`), on the `(k + 1)`
    Gray-code nodes `γ_u = bitPoly (grayCode d)[u]`, there exist `M : ℤ` (`M ≠ 0`, `¬ p ∣ M`) and
    weights `Λ̃ : Fin (k + 1) → ℤ[X]` such that for all `0 ≤ q ≤ k`:
    `(∑ u : Fin (k + 1), Λ̃ u * (γ u) ^ q) %ₘ Φ = if q = k then C M else 0`. -/
private theorem modular_lagrange_for_phi {k d : ℕ} (hd : 0 < d)
    (hk_lt : k + 1 ≤ (grayCode d).length)
    {Φ : ℤ[X]} (hΦ_mon : Φ.Monic) (hΦ_deg : Φ.natDegree = d)
    (hIrredExists : ∃ p : ℕ, ∃ (_ : Fact p.Prime), Irreducible (Φ.map (Int.castRingHom (ZMod p)))) :
    let γ : Fin (k + 1) → ℤ[X] :=
      fun u => bitPoly ((grayCode d)[u.val]'(lt_of_lt_of_le u.isLt hk_lt))
    let r_pair : Fin (k + 1) → Fin (k + 1) → ℤ :=
      fun u v => (mulMat Φ (γ u - γ v) d).det
    let D_u : Fin (k + 1) → ℤ := fun u => ∏ v ∈ Finset.univ.erase u, r_pair u v
    let M : ℤ := ∏ u : Fin (k + 1), D_u u
    M ≠ 0 ∧
    (∀ (p : ℕ) [Fact p.Prime], Irreducible (Φ.map (Int.castRingHom (ZMod p))) → ¬ ((p : ℤ) ∣ M)) ∧
    ∃ lamPoly : Fin (k + 1) → ℤ[X],
      (∀ u, (lamPoly u).natDegree < d ∨ lamPoly u = 0) ∧
      ∀ q ≤ k, (∑ u : Fin (k + 1), lamPoly u * (γ u) ^ q) %ₘ Φ = if q = k then C M else 0 := by
  intro γ r_pair D_u M
  have hγ_ne : ∀ {u v : Fin (k + 1)}, u ≠ v →
      ((grayCode d)[u.val]'(lt_of_lt_of_le u.isLt hk_lt)) ≠
        ((grayCode d)[v.val]'(lt_of_lt_of_le v.isLt hk_lt)) := by
    intro u v huv heq
    exact huv (Fin.ext (grayCode_getElem_inj (lt_of_lt_of_le u.isLt hk_lt)
      (lt_of_lt_of_le v.isLt hk_lt) heq))
  have hr_not_dvd : ∀ (p : ℕ) [Fact p.Prime],
      Irreducible (Φ.map (Int.castRingHom (ZMod p))) →
      ∀ {u v : Fin (k + 1)}, u ≠ v → ¬ ((p : ℤ) ∣ r_pair u v) := by
    intro p hp_fact hΦp_irr u v huv hdvd
    obtain ⟨hδ_ne, hδ_deg⟩ := @bitPoly_sub_mod_p_ne_zero d p hp_fact _ _ (hγ_ne huv)
    have hΦp_mon : (Φ.map (Int.castRingHom (ZMod p))).Monic := hΦ_mon.map _
    have hΦp_deg : (Φ.map (Int.castRingHom (ZMod p))).natDegree = d := by
      rw [hΦ_mon.natDegree_map, hΦ_deg]
    have hdet_nz := mulMat_det_ne_zero_of_irred hd hΦp_mon hΦp_irr hΦp_deg hδ_ne hδ_deg
    have hmap_det : (Int.castRingHom (ZMod p)) (r_pair u v) =
        (mulMat (Φ.map (Int.castRingHom (ZMod p)))
          ((γ u - γ v).map (Int.castRingHom (ZMod p))) d).det := by
      change (Int.castRingHom (ZMod p)) (mulMat Φ (γ u - γ v) d).det = _
      rw [RingHom.map_det, mulMat_map _ hΦ_mon]
    rcases hdvd with ⟨c_div, hc_div⟩
    have h0 : (Int.castRingHom (ZMod p)) (r_pair u v) = 0 := by
      rw [hc_div, map_mul]
      have hp0 : (Int.castRingHom (ZMod p)) (p : ℤ) = 0 := by simp
      rw [hp0, zero_mul]
    rw [hmap_det] at h0
    exact hdet_nz h0
  have hM_not_dvd : ∀ (p : ℕ) [Fact p.Prime],
      Irreducible (Φ.map (Int.castRingHom (ZMod p))) → ¬ ((p : ℤ) ∣ M) := by
    intro p hp_fact hΦp_irr hdvd
    have hp_int : _root_.Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp_fact.out
    obtain ⟨u, _, hu_dvd⟩ := hp_int.exists_mem_finset_dvd hdvd
    obtain ⟨v, hv_mem, hv_dvd⟩ := hp_int.exists_mem_finset_dvd hu_dvd
    have huv : u ≠ v := (Finset.ne_of_mem_erase hv_mem).symm
    exact hr_not_dvd p hΦp_irr huv hv_dvd
  have hM_ne : M ≠ 0 := by
    rcases hIrredExists with ⟨p₀, hp₀, hirr₀⟩
    intro hM0
    exact @hM_not_dvd p₀ hp₀ hirr₀ (hM0 ▸ dvd_zero _)
  have hr_ne : ∀ {u v : Fin (k + 1)}, u ≠ v → r_pair u v ≠ 0 := by
    rcases hIrredExists with ⟨p₀, hp₀, hirr₀⟩
    intro u v huv h0
    exact @hr_not_dvd p₀ hp₀ hirr₀ u v huv (h0 ▸ dvd_zero _)
  let B_pair : Fin (k + 1) → Fin (k + 1) → ℤ[X] :=
    fun u v => bezoutInvPoly Φ (γ u - γ v) d hd
  let M_other : Fin (k + 1) → ℤ := fun u => ∏ w ∈ Finset.univ.erase u, D_u w
  let lamPoly : Fin (k + 1) → ℤ[X] :=
    fun u => (C (M_other u) * ∏ v ∈ Finset.univ.erase u, B_pair u v) %ₘ Φ
  refine ⟨hM_ne, hM_not_dvd, lamPoly, ?_, ?_⟩
  · intro u
    by_cases h0 : lamPoly u = 0
    · exact Or.inr h0
    · left
      have hΦ_ne1 : Φ ≠ 1 := by intro h1; rw [h1, natDegree_one] at hΦ_deg; omega
      have hlt := natDegree_modByMonic_lt
        (C (M_other u) * ∏ v ∈ Finset.univ.erase u, B_pair u v) hΦ_mon hΦ_ne1
      rwa [hΦ_deg] at hlt
  · intro q hqk
    let A := AdjoinRoot Φ
    let x_node : Fin (k + 1) → A := fun u => AdjoinRoot.mk Φ (γ u)
    let b_pair : Fin (k + 1) → Fin (k + 1) → A := fun u v => AdjoinRoot.mk Φ (B_pair u v)
    have hbez_A : ∀ {u v : Fin (k + 1)}, u ≠ v →
        (x_node u - x_node v) * b_pair u v = (r_pair u v : A) := by
      intro u v _
      change AdjoinRoot.mk Φ ((γ u - γ v) * B_pair u v) = AdjoinRoot.mk Φ (C (r_pair u v))
      rw [← modByMonic_eq_iff_mk_eq hΦ_mon, bezoutInvPoly_modByMonic hd hΦ_mon hΦ_deg]
      dsimp only [r_pair]
      symm
      rw [modByMonic_eq_self_iff hΦ_mon, degree_eq_natDegree hΦ_mon.ne_zero, hΦ_deg]
      exact lt_of_le_of_lt degree_C_le (WithBot.coe_lt_coe.mpr hd)
    have hreg_A : ∀ u ∈ (Finset.univ : Finset (Fin (k + 1))),
        ∀ v ∈ (Finset.univ : Finset (Fin (k + 1))), u ≠ v →
        ∀ z : A, (x_node u - x_node v) * z = 0 → z = 0 := by
      intro u _ v _ huv z hz
      have hmul : ((x_node u - x_node v) * b_pair u v) * z = 0 := by
        calc ((x_node u - x_node v) * b_pair u v) * z
            = b_pair u v * ((x_node u - x_node v) * z) := by ring
          _ = 0 := by rw [hz, mul_zero]
      rw [hbez_A huv] at hmul
      exact adjoinRoot_int_smul_eq_zero hΦ_mon (hr_ne huv) hmul
    let L_poly : Fin (k + 1) → A[X] := fun u =>
      C (M_other u : A) * ∏ v ∈ Finset.univ.erase u, (C (b_pair u v) * (X - C (x_node v)))
    let H_q : A[X] := (∑ u : Fin (k + 1), L_poly u * C (x_node u ^ q)) - C (M : A) * X ^ q
    have hL_eval : ∀ u w : Fin (k + 1), (L_poly u).eval (x_node w) =
        if w = u then (M : A) else 0 := by
      intro u w
      dsimp [L_poly]
      rw [eval_mul, eval_C, eval_prod]
      by_cases hwu : w = u
      · subst hwu
        rw [ite_eq_left_iff.mpr fun h => (h rfl).elim]
        have hprod_eq : (∏ v ∈ Finset.univ.erase w,
            (C (b_pair w v) * (X - C (x_node v))).eval (x_node w)) = (D_u w : A) := by
          dsimp [D_u]
          rw [Int.cast_prod]
          refine Finset.prod_congr rfl fun v hv => ?_
          have hwv : w ≠ v := (Finset.ne_of_mem_erase hv).symm
          rw [eval_mul, eval_C, eval_sub, eval_X, eval_C, mul_comm, hbez_A hwv]
        rw [hprod_eq, ← Int.cast_mul, mul_comm,
          Finset.mul_prod_erase Finset.univ D_u (Finset.mem_univ w)]
      · rw [ite_eq_right_iff.mpr fun h => (hwu h).elim]
        have hw_mem : w ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨hwu, Finset.mem_univ w⟩
        have hzero : (∏ v ∈ Finset.univ.erase u,
            (C (b_pair u v) * (X - C (x_node v))).eval (x_node w)) = 0 := by
          refine Finset.prod_eq_zero hw_mem ?_
          simp
        rw [hzero, mul_zero]
    have hHq_roots : ∀ w ∈ (Finset.univ : Finset (Fin (k + 1))), H_q.eval (x_node w) = 0 := by
      intro w _
      dsimp [H_q]
      simp only [eval_sub, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, hL_eval]
      simp
    have hdvd := poly_dvd_prod_X_sub_C_of_roots Finset.univ x_node hreg_A hHq_roots
    have hHq_high_zero : ∀ m : ℕ, k < m → H_q.coeff m = 0 := by
      intro m hm
      dsimp [H_q]
      rw [finsetSum_coeff, coeff_C_mul, coeff_X_pow,
        ite_eq_right_iff.mpr fun h => (by omega : m ≠ q) h |>.elim, mul_zero, sub_zero]
      refine Finset.sum_eq_zero fun u _ => ?_
      rw [mul_comm, coeff_C_mul]
      dsimp [L_poly]
      rw [coeff_C_mul]
      have hcard : (Finset.univ.erase u).card = k := by simp
      have h0 := (prod_C_mul_X_sub_C_deg_and_top (Finset.univ.erase u)
        (b_pair u) x_node).1 m (by omega)
      rw [h0, mul_zero, mul_zero]
    have hHq_zero : H_q = 0 := by
      by_contra hne
      rcases hdvd with ⟨Q, hQ⟩
      have h1_ne_0 : (1 : AdjoinRoot Φ) ≠ 0 := by
        intro h10
        have hm := congrArg (AdjoinRoot.modByMonicHom hΦ_mon) h10
        rw [LinearMap.map_zero, show (1 : AdjoinRoot Φ) = AdjoinRoot.mk Φ 1 from rfl,
          AdjoinRoot.modByMonicHom_mk hΦ_mon] at hm
        have hmod1 : (1 : ℤ[X]) %ₘ Φ = 1 := by
          rw [modByMonic_eq_self_iff hΦ_mon, degree_one, degree_eq_natDegree hΦ_mon.ne_zero, hΦ_deg]
          exact WithBot.coe_lt_coe.mpr hd
        rw [hmod1] at hm
        exact one_ne_zero hm
      have hP_mon : (∏ u : Fin (k + 1), (X - C (x_node u))).Monic :=
        monic_prod_of_monic _ _ fun u _ => monic_X_sub_C _
      have hP_deg : (∏ u : Fin (k + 1), (X - C (x_node u))).natDegree = k + 1 := by
        have hX1 : (X : A[X]).natDegree = 1 := @natDegree_X A _ ⟨⟨1, 0, h1_ne_0⟩⟩
        rw [natDegree_prod_of_monic Finset.univ (fun u => X - C (x_node u))
          (fun u _ => monic_X_sub_C _)]
        simp [hX1]
      have hQ_ne : Q ≠ 0 := fun h0 => hne (by rw [hQ, h0, mul_zero])
      have hdeg_Hq : H_q.natDegree = (k + 1) + Q.natDegree := by
        rw [hQ, hP_mon.natDegree_mul' hQ_ne, hP_deg]
      have hlc_ne : H_q.coeff H_q.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hne
      exact hlc_ne (hHq_high_zero H_q.natDegree (by omega))
    have hcoeff_k := congrArg (fun P => P.coeff k) hHq_zero
    rw [coeff_zero] at hcoeff_k
    dsimp [H_q] at hcoeff_k
    rw [finsetSum_coeff, coeff_C_mul, coeff_X_pow, sub_eq_zero] at hcoeff_k
    have hsum_top : (∑ x : Fin (k + 1), (L_poly x * C (x_node x ^ q)).coeff k) =
        AdjoinRoot.mk Φ (∑ u : Fin (k + 1), lamPoly u * (γ u) ^ q) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [mul_comm, coeff_C_mul]
      dsimp [L_poly]
      rw [coeff_C_mul]
      have hcard : (Finset.univ.erase u).card = k := by simp
      have htop := (prod_C_mul_X_sub_C_deg_and_top (Finset.univ.erase u) (b_pair u) x_node).2
      rw [hcard] at htop
      rw [htop, map_mul, map_pow]
      have hΛmk : AdjoinRoot.mk Φ (lamPoly u) =
          (M_other u : A) * ∏ v ∈ Finset.univ.erase u, b_pair u v := by
        dsimp only [lamPoly]
        rw [← AdjoinRoot.modByMonicHom_mk hΦ_mon, AdjoinRoot.mk_leftInverse hΦ_mon,
          map_mul, map_prod]
        simp [b_pair, M_other]
      rw [hΛmk]; ring
    rw [hsum_top] at hcoeff_k
    have hrhs_mk : ((M : A) * if k = q then 1 else 0) =
        AdjoinRoot.mk Φ (if q = k then C M else 0) := by
      by_cases hqk_eq : q = k
      · subst hqk_eq; simp
      · have hne' : k ≠ q := Ne.symm hqk_eq
        simp [hqk_eq, hne']
    rw [hrhs_mk] at hcoeff_k
    have hmod := (modByMonic_eq_iff_mk_eq hΦ_mon).mpr hcoeff_k
    have hrhs_mod : (if q = k then (C M : ℤ[X]) else 0) %ₘ Φ =
        if q = k then C M else 0 := by
      split_ifs with hqk_eq
      · rw [modByMonic_eq_self_iff hΦ_mon, degree_eq_natDegree hΦ_mon.ne_zero, hΦ_deg]
        exact lt_of_le_of_lt degree_C_le (WithBot.coe_lt_coe.mpr hd)
      · simp
    rwa [hrhs_mod] at hmod

/-- **Two-Modulus Sylvester–CRT Package (`Section 5`):**
    For every `k ≥ 2`, setting `d := Nat.clog 2 (k + 1)` (`d ≥ 2`), there exist two monic
    degree-`d` polynomials `Φ₁, Φ₂ ∈ ℤ[X]`, non-zero integers `M₁, M₂, a₁, a₂ ∈ ℤ` with
    `a₁ * M₁ + a₂ * M₂ = 1`, and modular Lagrange polynomials `lamPoly1, lamPoly2`
    satisfying `(∑ u, lamPoly_s u * (γ_u)^q) %ₘ Φ_s = if q = k then C M_s else 0` (`s ∈ {1, 2}`). -/
theorem exists_two_modulus_sylvester_crt {k : ℕ} (hk : 2 ≤ k) :
    let d := Nat.clog 2 (k + 1)
    ∃ (_hd : 0 < d) (hk_lt : k + 1 ≤ (grayCode d).length)
      (Φ₁ Φ₂ : ℤ[X]) (M₁ M₂ a₁ a₂ : ℤ) (lamPoly1 lamPoly2 : Fin (k + 1) → ℤ[X]),
      Φ₁.Monic ∧ Φ₁.natDegree = d ∧
      Φ₂.Monic ∧ Φ₂.natDegree = d ∧
      a₁ * M₁ + a₂ * M₂ = 1 ∧
      (∀ q ≤ k,
        (∑ u : Fin (k + 1), lamPoly1 u *
          (bitPoly ((grayCode d)[u.val]'(lt_of_lt_of_le u.isLt hk_lt))) ^ q) %ₘ Φ₁ =
          if q = k then C M₁ else 0) ∧
      (∀ q ≤ k,
        (∑ u : Fin (k + 1), lamPoly2 u *
          (bitPoly ((grayCode d)[u.val]'(lt_of_lt_of_le u.isLt hk_lt))) ^ q) %ₘ Φ₂ =
          if q = k then C M₂ else 0) := by
  intro d
  have hd : 0 < d := by
    have hpow : k + 1 ≤ 2 ^ d := Nat.le_pow_clog (by decide : 1 < 2) (k + 1)
    by_contra hd0
    have hd_eq : d = 0 := by omega
    rw [hd_eq, pow_zero] at hpow
    omega
  have hk_lt : k + 1 ≤ (grayCode d).length := by
    rw [grayCode_length]
    exact Nat.le_pow_clog (by decide : 1 < 2) (k + 1)
  have h2_prime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨Φ₁, hΦ₁_mon, hΦ₁_deg, hΦ₁_irr⟩ :=
    exists_crt_monic_irred_int_poly hd [2] (List.nodup_singleton 2)
      (fun p hp => (List.mem_singleton.mp hp) ▸ Nat.prime_two)
  have hΦ₁_irr2 : Irreducible (Φ₁.map (Int.castRingHom (ZMod 2))) :=
    hΦ₁_irr 2 (List.mem_singleton.mpr rfl) h2_prime
  obtain ⟨hM₁_ne, hM₁_ndvd, lamPoly1, _, hLam1_lag⟩ :=
    modular_lagrange_for_phi hd hk_lt hΦ₁_mon hΦ₁_deg ⟨2, h2_prime, hΦ₁_irr2⟩
  set M₁ : ℤ := ∏ u : Fin (k + 1), ∏ v ∈ Finset.univ.erase u,
    (mulMat Φ₁ (bitPoly ((grayCode d)[u.val]'(lt_of_lt_of_le u.isLt hk_lt)) -
      bitPoly ((grayCode d)[v.val]'(lt_of_lt_of_le v.isLt hk_lt))) d).det
  by_cases hM₁_abs1 : M₁.natAbs = 1
  · -- Single-branch case (`|M₁| = 1`, i.e. `M₁ = ±1`): set `Φ₂ := Φ₁`, `a₁ := M₁`, `a₂ := 0`!
    have hM₁_sq : M₁ * M₁ + 0 * M₁ = 1 := by
      rcases Int.natAbs_eq M₁ with h | h <;> rw [hM₁_abs1] at h <;> rw [h] <;> decide
    refine ⟨hd, hk_lt, Φ₁, Φ₁, M₁, M₁, M₁, 0, lamPoly1, lamPoly1,
      hΦ₁_mon, hΦ₁_deg, hΦ₁_mon, hΦ₁_deg, hM₁_sq, hLam1_lag, hLam1_lag⟩
  · -- General CRT case (`|M₁| > 1`): lift `Φ₂` across all prime factors of `|M₁|`!
    have hM₁_abs_ne0 : M₁.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hM₁_ne
    let p_head := M₁.natAbs.minFac
    have hp_head_prime : Nat.Prime p_head := Nat.minFac_prime hM₁_abs1
    have hp_head_dvd : p_head ∣ M₁.natAbs := Nat.minFac_dvd M₁.natAbs
    let ps := M₁.natAbs.primeFactorsList.dedup
    have hps_nodup : ps.Nodup := List.nodup_dedup _
    have hps_primes : ∀ p ∈ ps, Nat.Prime p := fun p hp =>
      Nat.prime_of_mem_primeFactorsList (List.mem_dedup.mp hp)
    have hp_head_mem : p_head ∈ ps :=
      List.mem_dedup.mpr ((Nat.mem_primeFactorsList hM₁_abs_ne0).mpr ⟨hp_head_prime, hp_head_dvd⟩)
    have hp_head : Fact p_head.Prime := ⟨hp_head_prime⟩
    obtain ⟨Φ₂, hΦ₂_mon, hΦ₂_deg, hΦ₂_irr⟩ :=
      exists_crt_monic_irred_int_poly hd ps hps_nodup hps_primes
    have hΦ₂_irr_head : Irreducible (Φ₂.map (Int.castRingHom (ZMod p_head))) :=
      hΦ₂_irr p_head hp_head_mem hp_head
    obtain ⟨hM₂_ne, hM₂_ndvd, lamPoly2, _, hLam2_lag⟩ :=
      modular_lagrange_for_phi hd hk_lt hΦ₂_mon hΦ₂_deg ⟨p_head, hp_head, hΦ₂_irr_head⟩
    set M₂ : ℤ := ∏ u : Fin (k + 1), ∏ v ∈ Finset.univ.erase u,
      (mulMat Φ₂ (bitPoly ((grayCode d)[u.val]'(lt_of_lt_of_le u.isLt hk_lt)) -
        bitPoly ((grayCode d)[v.val]'(lt_of_lt_of_le v.isLt hk_lt))) d).det
    have hcop_nat : Nat.Coprime M₁.natAbs M₂.natAbs := by
      refine Nat.coprime_of_dvd fun p hp hdvd1 hdvd2 => ?_
      have hp_mem : p ∈ ps :=
        List.mem_dedup.mpr ((Nat.mem_primeFactorsList hM₁_abs_ne0).mpr ⟨hp, hdvd1⟩)
      have hp_fact : Fact p.Prime := ⟨hp⟩
      have hirr_p := hΦ₂_irr p hp_mem hp_fact
      have hdvd_int : (p : ℤ) ∣ M₂ := Int.ofNat_dvd_left.mpr hdvd2
      exact @hM₂_ndvd p hp_fact hirr_p hdvd_int
    have hbez := Int.gcd_eq_gcd_ab M₁ M₂
    have hgcd1 : Int.gcd M₁ M₂ = 1 := hcop_nat
    rw [hgcd1, Nat.cast_one] at hbez
    have hbez' : Int.gcdA M₁ M₂ * M₁ + Int.gcdB M₁ M₂ * M₂ = 1 := by
      calc Int.gcdA M₁ M₂ * M₁ + Int.gcdB M₁ M₂ * M₂
          = M₁ * Int.gcdA M₁ M₂ + M₂ * Int.gcdB M₁ M₂ := by ring
        _ = 1 := hbez.symm
    refine ⟨hd, hk_lt, Φ₁, Φ₂, M₁, M₂, Int.gcdA M₁ M₂, Int.gcdB M₁ M₂, lamPoly1, lamPoly2,
      hΦ₁_mon, hΦ₁_deg, hΦ₂_mon, hΦ₂_deg, hbez', hLam1_lag, hLam2_lag⟩

end Cslib.Catalytic.NoncommPowering

end
