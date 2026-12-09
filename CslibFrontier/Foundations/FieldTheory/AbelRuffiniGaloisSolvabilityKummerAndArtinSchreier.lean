/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import Mathlib.Algebra.Algebra.ZMod
import Mathlib.FieldTheory.AbelRuffini
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.KummerExtension
import Mathlib.GroupTheory.Perm.Closure
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.TypeStar

/-!
# Hilbert 90, Kummer & Artin–Schreier Extensions, Dedekind Lift, and Zero-`Real` Abel–Ruffini

Strictly zero-`Real` and zero-`Complex` (`assert_not_exists Real`, `assert_not_exists Complex`,
zero complex conjugation) algebraic Galois theory built directly atop Mathlib's zero-`Real`
character independence (`linearIndependent_monoidHom`), fixed-field degree
(`FixedPoints.finrank_eq_card`, `IntermediateField.finrank_fixedField_eq_card`), Kummer
splitting-field API (`Mathlib.FieldTheory.KummerExtension`), forward radical solvability
(`Mathlib.FieldTheory.AbelRuffini`), and permutation solvability (`Equiv.Perm.isSolvable`,
`Equiv.Perm.not_isSolvable_fin_5`, `Equiv.Perm.closure_prime_cycle_swap`):

1. **Cyclic Multiplicative and Additive Hilbert–Noether Theorem 90 (`iff`, all characteristics):**
   * `hilbert_theorem_90_mul_iff`: for any field automorphism `σ : L ≃ₐ[K] L` of exact finite order
     `n ≥ 1` (no finiteness or Galois hypothesis on `L / K`),
     `∏ j < n, (σ ^ j) b = 1 ↔ ∃ c ≠ 0, b = σ c / c`.
   * `hilbert_theorem_90_add_iff`: for any `σ : L ≃ₐ[K] L` of exact order `n ≥ 1` in arbitrary
     characteristic (including `char L = p ∣ n`),
     `∑ j < n, (σ ^ j) b = 0 ↔ ∃ c, b = σ c - c`.
2. **Kummer (`finrank ∣ n` and all-primes incl. `q = 2`) and Artin–Schreier (`char K = p`):**
   * `kummer_cyclic_dvd_iff`: full two-way Kummer cyclic extension equivalence for `finrank K L ∣ n`
     (including reducible `X ^ n - a` and `a = 0`) when `(n : K) ≠ 0` and `ζ ∈ K` is a primitive
     `n`-th root of unity.
   * `kummer_prime_irred_and_cyclic_iff`: prime-degree Kummer irreducibility `iff` (including
     `q = 2`), splitting-field Galois isomorphism `Gal ≃* Multiplicative (ZMod q)`, and two-way
     degree-`q` cyclic classification.
   * `artinSchreierPoly`, `artinSchreierPoly_dichotomy`, `artin_schreier_cyclic_iff`:
     characteristic-`p` separability, complete linear factorization vs. irreducibility dichotomy
     for `X ^ p - X - C a`, splitting-field Galois group `Multiplicative (ZMod p)`, and two-way
     degree-`p` Galois classification via additive Hilbert 90.
3. **Explicit Radical Towers, Galois's Two-Way Solvability `iff`, Dedekind `mod p`, and Zero-`Real`
   Abel–Ruffini:**
   * `IsRadicalIntermediate`, `IsSolvableByRadicals`, `isSolvable_gal_of_radical`: explicit finite
     radical towers and unconditional all-characteristic forward solvability.
   * `galois_solvableByRadicals_iff` and `isSolvableByRadicals_of_natDegree_le_four`: Galois's
     two-way characteristic-`0` radical-solvability criterion and Cardano–Ferrari–Lagrange
     solvability for `natDegree ≤ 4`.
   * `dedekind_mod_prime_cycleType`: Dedekind–van der Waerden's `mod p` Frobenius cycle-type
     theorem for monic integer polynomials unramified at `p` (`¬ (p : ℤ) ∣ f.discr`).
   * `quinticIntPoly`, `quinticPoly`, `abel_ruffini_quinticPoly_unsolvable`: purely algebraic
     unsolvability of `X ^ 5 - X - 1` (`discr = 2869 = 19 * 151`, `Gal ≃* S_5`, `finrank = 120`,
     `¬ IsSolvableByRadicals ℚ quinticPoly`) via `mod 2` and `mod 3` Frobenius lifts.
   * `FrobeniusGroup20`, `solvableQuinticPoly`, `solvableQuinticPoly_solvable_and_f20`: solvable
     non-abelian contrast `X ^ 5 - 2` (`Gal ≃* FrobeniusGroup20`, `finrank = 20`).

## References

(Historical citations; exact paper locators not verified offline.)

* P. Ruffini (1799); N. H. Abel (1824); É. Galois (1830/1846).
* E. E. Kummer, *J. Reine Angew. Math.* (1847); R. Dedekind (1882).
* D. Hilbert, *Jahresber. DMV* 4 (1897), Theorem 90; E. Noether (1933).
* E. Artin & O. Schreier, *Abh. Math. Sem. Univ. Hamburg* 5 (1927).
* B. L. van der Waerden, *Moderne Algebra* (1930); E. Artin, *Galois Theory* (1942).
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.FieldTheory.AbelRuffiniAndGalois

open scoped BigOperators

universe u v

/-! ### 1. Cyclic Multiplicative and Additive Hilbert–Noether Theorem 90 -/

section Hilbert90Helpers

private theorem sum_range_shift_eq {R : Type*} [CommRing R] (f : ℕ → R) {n : ℕ}
    (h : f n = f 0) :
    ∑ m ∈ Finset.range n, f (m + 1) = ∑ m ∈ Finset.range n, f m := by
  have h1 := Finset.sum_range_succ' f n
  have h2 := Finset.sum_range_succ f n
  linear_combination h2 - h1 + h

private theorem algEquiv_pow_ne_of_lt {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (σ : L ≃ₐ[K] L) {n : ℕ} (hord : ∀ k : ℕ, 1 ≤ k → k < n → σ ^ k ≠ 1)
    {i j : ℕ} (hij : i < j) (hj : j < n) : σ ^ i ≠ σ ^ j := by
  intro heq
  have hdiff : σ ^ (j - i) = 1 := by
    apply mul_left_cancel (a := σ ^ i)
    rw [← pow_add, Nat.add_sub_of_le (le_of_lt hij), mul_one, heq]
  exact hord (j - i) (by omega) (by omega) hdiff

private theorem exists_linear_comb_pow_ne_zero {K : Type u} {L : Type v} [Field K] [Field L]
    [Algebra K L] (σ : L ≃ₐ[K] L) {n : ℕ} (hord : ∀ k : ℕ, 1 ≤ k → k < n → σ ^ k ≠ 1)
    (a : ℕ → L) (ha : ∃ m < n, a m ≠ 0) :
    ∃ x : L, ∑ m ∈ Finset.range n, a m * (σ ^ m) x ≠ 0 := by
  by_contra hall
  push Not at hall
  let χ : Fin n → (L →* L) := fun m => ((σ ^ m.val).toRingEquiv : L →* L)
  have hχ_inj : Function.Injective χ := by
    intro m₁ m₂ h
    by_contra hne
    have hpow_eq : σ ^ m₁.val = σ ^ m₂.val := by
      ext x
      exact congrArg (fun f : L →* L => f x) h
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact algEquiv_pow_ne_of_lt σ hord hlt m₂.isLt hpow_eq
    · exact algEquiv_pow_ne_of_lt σ hord hgt m₁.isLt hpow_eq.symm
  have hli : LinearIndependent L (fun (m : Fin n) (x : L) => (σ ^ m.val) x) :=
    (linearIndependent_monoidHom L L).comp χ hχ_inj
  have hsum0 : ∑ m : Fin n, a m.val • (fun x : L => (σ ^ m.val) x) = 0 := by
    ext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have hx := hall x
    rw [← Fin.sum_univ_eq_sum_range (fun m => a m * (σ ^ m) x) n] at hx
    exact hx
  have hzero := Fintype.linearIndependent_iff.mp hli (fun m : Fin n => a m.val) hsum0
  obtain ⟨m, hm, ham⟩ := ha
  exact ham (hzero ⟨m, hm⟩)

private theorem algEquiv_eq_of_eq_on_adjoin_singleton {K : Type u} {L : Type v}
    [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] {α : L}
    (hadj : IntermediateField.adjoin K ({α} : Set L) = ⊤) {σ τ : L ≃ₐ[K] L}
    (hα : σ α = τ α) : σ = τ := by
  have htop : Algebra.adjoin K ({α} : Set L) = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (IsAlgebraic.of_finite K α),
      hadj, IntermediateField.top_toSubalgebra]
  refine AlgEquiv.ext fun x => ?_
  have hx : x ∈ Algebra.adjoin K ({α} : Set L) := htop ▸ Algebra.mem_top
  refine Algebra.adjoin_induction (fun y hy => ?_) (fun r => ?_)
    (fun _ _ _ _ ih1 ih2 => by rw [map_add, map_add, ih1, ih2])
    (fun _ _ _ _ ih1 ih2 => by rw [map_mul, map_mul, ih1, ih2]) hx
  · rw [Set.mem_singleton_iff.mp hy]; exact hα
  · rw [σ.commutes, τ.commutes]

private theorem finrank_eq_natDegree_minpoly_of_adjoin_top {K : Type u} {L : Type v}
    [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] {α : L}
    (hadj : IntermediateField.adjoin K ({α} : Set L) = ⊤) :
    Module.finrank K L = (minpoly K α).natDegree := by
  have h1 : Module.finrank K (⊤ : IntermediateField K L) = Module.finrank K L :=
    IntermediateField.topEquiv.toLinearEquiv.finrank_eq
  rw [← h1, ← hadj, IntermediateField.adjoin.finrank (IsIntegral.of_finite K α)]

private theorem bijective_of_injective_of_natCard_eq {α β : Type*} [Finite α] [Finite β]
    {f : α → β} (hinj : Function.Injective f) (hcard : Nat.card α = Nat.card β) :
    Function.Bijective f := by
  have : Fintype α := Fintype.ofFinite α
  have : Fintype β := Fintype.ofFinite β
  have hc : Fintype.card α = Fintype.card β := by
    simpa only [Nat.card_eq_fintype_card] using hcard
  exact (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hc⟩

private theorem exists_monic_dvd_of_not_irreducible {K : Type u} [Field K]
    {f : Polynomial K} (hmon : f.Monic) (hdeg : 2 ≤ f.natDegree) (hnot : ¬ Irreducible f) :
    ∃ g : Polynomial K, g.Monic ∧ g ∣ f ∧ 1 ≤ g.natDegree ∧ g.natDegree < f.natDegree := by
  have hnu : ¬ IsUnit f := fun hu => by
    have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
  have hred : ∃ g h : Polynomial K, f = g * h ∧ ¬ IsUnit g ∧ ¬ IsUnit h := by
    by_contra hno_fac
    push Not at hno_fac
    refine hnot ⟨hnu, fun g h hgh => ?_⟩
    by_contra hboth
    push Not at hboth
    exact hboth.right (hno_fac g h hgh hboth.left)
  obtain ⟨g, h, hgh, hgn, hhn⟩ := hred
  have hg0 : g ≠ 0 := fun h0 => by rw [h0, zero_mul] at hgh; exact hmon.ne_zero hgh
  have hh0 : h ≠ 0 := fun h0 => by rw [h0, mul_zero] at hgh; exact hmon.ne_zero hgh
  have hg_pos : 1 ≤ g.natDegree := by
    by_contra h0
    have hd0 : g.natDegree = 0 := by omega
    exact hgn (Polynomial.isUnit_iff_degree_eq_zero.mpr
      (by rw [Polynomial.degree_eq_natDegree hg0, hd0]; rfl))
  have hh_pos : 1 ≤ h.natDegree := by
    by_contra h0
    have hd0 : h.natDegree = 0 := by omega
    exact hhn (Polynomial.isUnit_iff_degree_eq_zero.mpr
      (by rw [Polynomial.degree_eq_natDegree hh0, hd0]; rfl))
  have hsum : g.natDegree + h.natDegree = f.natDegree := by
    rw [hgh, Polynomial.natDegree_mul hg0 hh0]
  set g₁ : Polynomial K := Polynomial.C g.leadingCoeff⁻¹ * g
  have hlc_ne : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg0
  have hg₁_mon : g₁.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ hlc_ne]
  have hg₁_deg : g₁.natDegree = g.natDegree :=
    Polynomial.natDegree_C_mul (inv_ne_zero hlc_ne)
  have hg₁_dvd : g₁ ∣ f := by
    refine ⟨Polynomial.C g.leadingCoeff * h, ?_⟩
    dsimp only [g₁]
    rw [hgh]
    calc g * h = 1 * (g * h) := (one_mul _).symm
      _ = (Polynomial.C g.leadingCoeff⁻¹ * Polynomial.C g.leadingCoeff) * (g * h) := by
          rw [← Polynomial.C_mul, inv_mul_cancel₀ hlc_ne, Polynomial.C_1]
      _ = Polynomial.C g.leadingCoeff⁻¹ * g * (Polynomial.C g.leadingCoeff * h) := by ring
  exact ⟨g₁, hg₁_mon, hg₁_dvd, by omega, by omega⟩

private theorem eq_of_monic_dvd_of_natDegree_eq {K : Type*} [Field K] {f g : Polynomial K}
    (hf : f.Monic) (hg : g.Monic) (hdeg : f.natDegree = g.natDegree) (hdvd : g ∣ f) :
    f = g := by
  obtain ⟨c, hc⟩ := hdvd
  have hc_ne : c ≠ 0 := fun h0 => by rw [h0, mul_zero] at hc; exact hf.ne_zero hc
  have hc_deg : c.natDegree = 0 := by
    have := congrArg Polynomial.natDegree hc
    rw [hdeg, Polynomial.natDegree_mul hg.ne_zero hc_ne] at this
    omega
  have hc_lc : c.leadingCoeff = 1 := by
    have := congrArg Polynomial.leadingCoeff hc
    rw [hf.leadingCoeff, Polynomial.leadingCoeff_mul, hg.leadingCoeff, one_mul] at this
    exact this.symm
  have hc1 : c = 1 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hc_deg,
      show c.coeff 0 = c.leadingCoeff by rw [Polynomial.leadingCoeff, hc_deg],
      hc_lc, Polynomial.C_1]
  rw [hc, hc1, mul_one]

private theorem not_isRoot_of_irreducible_of_two_le_natDegree {K : Type*} [Field K]
    {f : Polynomial K} (hirr : Irreducible f) (hdeg : 2 ≤ f.natDegree) (r : K) :
    ¬ f.IsRoot r := by
  intro hroot
  obtain ⟨c, hc⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
  rcases hirr.isUnit_or_isUnit hc with hu | hu
  · exact Polynomial.not_isUnit_X_sub_C r hu
  · have hc_ne : c ≠ 0 := fun h0 => by rw [h0, mul_zero] at hc; exact hirr.ne_zero hc
    have hdeg_add : f.natDegree = 1 + c.natDegree := by
      rw [hc, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) hc_ne,
        Polynomial.natDegree_X_sub_C]
    have hc0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega

private theorem exists_monic_factor_pair_of_not_irreducible {K : Type*} [Field K]
    {f : Polynomial K} (hmon : f.Monic) (hdeg : 2 ≤ f.natDegree) (hnot : ¬ Irreducible f) :
    ∃ g h : Polynomial K, g.Monic ∧ h.Monic ∧ f = g * h ∧
      1 ≤ g.natDegree ∧ g.natDegree < f.natDegree ∧ g.natDegree + h.natDegree = f.natDegree := by
  obtain ⟨g, hg_mon, ⟨h, hh⟩, hg1, hg_lt⟩ := exists_monic_dvd_of_not_irreducible hmon hdeg hnot
  have hh_ne : h ≠ 0 := fun h0 => by rw [h0, mul_zero] at hh; exact hmon.ne_zero hh
  have hsum : g.natDegree + h.natDegree = f.natDegree := by
    rw [hh, Polynomial.natDegree_mul hg_mon.ne_zero hh_ne]
  have hh_mon : h.Monic := by
    have := congrArg Polynomial.leadingCoeff hh
    rw [hmon.leadingCoeff, Polynomial.leadingCoeff_mul, hg_mon.leadingCoeff, one_mul] at this
    exact this.symm
  exact ⟨g, h, hg_mon, hh_mon, hh, hg1, hg_lt, hsum⟩

end Hilbert90Helpers

/-- **Hilbert–Noether Multiplicative Theorem 90 (`iff`):** for any `σ : L ≃ₐ[K] L` of exact order
`n ≥ 1` (without finiteness or Galois assumptions on `L / K`),
`∏ j < n, (σ ^ j) b = 1 ↔ ∃ c ≠ 0, b = σ c / c`. -/
theorem hilbert_theorem_90_mul_iff {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (σ : L ≃ₐ[K] L) {n : ℕ} (hn : 1 ≤ n) (hpow : σ ^ n = 1)
    (hord : ∀ k : ℕ, 1 ≤ k → k < n → σ ^ k ≠ 1) (b : L) :
    (∏ j ∈ Finset.range n, (σ ^ j) b) = 1 ↔ ∃ c : L, c ≠ 0 ∧ b = σ c / c := by
  constructor
  · intro hprod
    have hb_ne : b ≠ 0 := by
      intro hb0
      have h0mem : 0 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
      have hprod0 : (∏ j ∈ Finset.range n, (σ ^ j) b) = 0 :=
        Finset.prod_eq_zero h0mem (by simp [hb0])
      rw [hprod0] at hprod
      exact zero_ne_one hprod
    let a : ℕ → L := fun m => ∏ j ∈ Finset.range m, (σ ^ j) b
    have ha0 : a 0 = 1 := by simp [a]
    have han : a n = 1 := hprod
    have ha_succ : ∀ m : ℕ, a (m + 1) = b * σ (a m) := fun m => by
      dsimp only [a]
      rw [Finset.prod_range_succ', pow_zero, AlgEquiv.one_apply, map_prod, mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [pow_succ', AlgEquiv.mul_apply]
    obtain ⟨x, hx⟩ := exists_linear_comb_pow_ne_zero σ hord a
      ⟨0, by omega, by rw [ha0]; exact one_ne_zero⟩
    set d : L := ∑ m ∈ Finset.range n, a m * (σ ^ m) x
    have hbd : b * σ d = d := by
      dsimp only [d]
      rw [map_sum, Finset.mul_sum]
      have hterm : ∀ m ∈ Finset.range n,
          b * σ (a m * (σ ^ m) x) = a (m + 1) * (σ ^ (m + 1)) x := fun m _ => by
        rw [map_mul, ← mul_assoc, ← ha_succ m, pow_succ', AlgEquiv.mul_apply]
      rw [Finset.sum_congr rfl hterm]
      exact sum_range_shift_eq (fun m => a m * (σ ^ m) x) (by rw [han, ha0, hpow, pow_zero])
    refine ⟨d⁻¹, inv_ne_zero hx, ?_⟩
    have hσd_ne : σ d ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hbd
      exact hx hbd.symm
    rw [map_inv₀, div_inv_eq_mul]
    exact (eq_inv_mul_iff_mul_eq₀ hσd_ne).mpr (by rw [mul_comm, hbd])
  · rintro ⟨c, hc, rfl⟩
    have hstep : ∀ m : ℕ, ∏ j ∈ Finset.range m, (σ ^ j) (σ c / c) = (σ ^ m) c / c := by
      intro m
      induction m with
      | zero => simp [div_self hc]
      | succ m ih =>
        rw [Finset.prod_range_succ, ih, map_div₀]
        have hne : (σ ^ m) c ≠ 0 := by
          intro h0
          exact hc ((σ ^ m).injective (by simpa only [map_zero] using h0))
        rw [← AlgEquiv.mul_apply, ← pow_succ, div_mul_div_cancel₀' hne]
    rw [hstep n, hpow, AlgEquiv.one_apply, div_self hc]

/-- **Hilbert–Noether Additive Theorem 90 (`iff`, all characteristics):** for any `σ : L ≃ₐ[K] L`
of exact order `n ≥ 1` (including `char L = p ∣ n` and without finiteness on `L / K`),
`∑ j < n, (σ ^ j) b = 0 ↔ ∃ c, b = σ c - c`. -/
theorem hilbert_theorem_90_add_iff {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (σ : L ≃ₐ[K] L) {n : ℕ} (hn : 1 ≤ n) (hpow : σ ^ n = 1)
    (hord : ∀ k : ℕ, 1 ≤ k → k < n → σ ^ k ≠ 1) (b : L) :
    (∑ j ∈ Finset.range n, (σ ^ j) b) = 0 ↔ ∃ c : L, b = σ c - c := by
  constructor
  · intro hsum
    obtain ⟨y, hy⟩ := exists_linear_comb_pow_ne_zero σ hord (fun _ => (1 : L))
      ⟨0, by omega, one_ne_zero⟩
    set t : L := ∑ j ∈ Finset.range n, (σ ^ j) y
    have ht_ne : t ≠ 0 := by simpa only [one_mul, t] using hy
    have hσt : σ t = t := by
      dsimp only [t]
      rw [map_sum]
      have hterm : ∀ j ∈ Finset.range n, σ ((σ ^ j) y) = (σ ^ (j + 1)) y := fun j _ => by
        rw [pow_succ', AlgEquiv.mul_apply]
      rw [Finset.sum_congr rfl hterm]
      exact sum_range_shift_eq (fun j => (σ ^ j) y) (by rw [hpow, pow_zero])
    let s : ℕ → L := fun m => ∑ j ∈ Finset.range m, (σ ^ j) b
    have hs0 : s 0 = 0 := by simp [s]
    have hsn : s n = 0 := hsum
    have hs_succ : ∀ m : ℕ, b + σ (s m) = s (m + 1) := fun m => by
      dsimp only [s]
      rw [Finset.sum_range_succ', pow_zero, AlgEquiv.one_apply, map_sum, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_succ', AlgEquiv.mul_apply]
    set u : L := ∑ m ∈ Finset.range n, s m * (σ ^ m) y
    have hσu : σ u = u - b * t := by
      have hadd : σ u + b * σ t = u := by
        dsimp only [u, t]
        rw [map_sum, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        have hterm : ∀ m ∈ Finset.range n,
            σ (s m * (σ ^ m) y) + b * σ ((σ ^ m) y) = s (m + 1) * (σ ^ (m + 1)) y := fun m _ => by
          rw [map_mul, ← add_mul, add_comm (σ (s m)) b, hs_succ m, pow_succ', AlgEquiv.mul_apply]
        rw [Finset.sum_congr rfl hterm]
        exact sum_range_shift_eq (fun m => s m * (σ ^ m) y) (by rw [hsn, hs0, zero_mul, zero_mul])
      rw [hσt] at hadd
      linear_combination hadd
    refine ⟨-t⁻¹ * u, ?_⟩
    rw [map_mul, map_neg, map_inv₀, hσt, hσu]
    have hmul : t⁻¹ * (b * t) = b := by rw [mul_comm b t, inv_mul_cancel_left₀ ht_ne]
    linear_combination -hmul
  · rintro ⟨c, rfl⟩
    have hstep : ∀ m : ℕ, ∑ j ∈ Finset.range m, (σ ^ j) (σ c - c) = (σ ^ m) c - c := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih, map_sub, ← AlgEquiv.mul_apply, ← pow_succ]
        ring
    rw [hstep n, hpow, AlgEquiv.one_apply, sub_self]

/-! ### 2. Kummer Cyclic Extensions (`iff`) and Artin–Schreier Extensions (`iff`) -/

section KummerAndArtinSchreierHelpers

private theorem nat_card_aut_eq_orderOf_gen {K : Type u} {L : Type v} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L] [IsCyclic (L ≃ₐ[K] L)] :
    ∃ σ : L ≃ₐ[K] L,
      (∀ τ : L ≃ₐ[K] L, τ ∈ Subgroup.zpowers σ) ∧
      σ ^ Module.finrank K L = 1 ∧
      (∀ k : ℕ, 1 ≤ k → k < Module.finrank K L → σ ^ k ≠ 1) := by
  obtain ⟨σ, hσ⟩ := ‹IsCyclic (L ≃ₐ[K] L)›
  have hord : orderOf σ = Module.finrank K L := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hσ, IsGalois.card_aut_eq_finrank]
  refine ⟨σ, hσ, hord ▸ pow_orderOf_eq_one σ, fun k hk1 hklt hpow => ?_⟩
  have hdvd : orderOf σ ∣ k := orderOf_dvd_of_pow_eq_one hpow
  have hle : orderOf σ ≤ k := Nat.le_of_dvd (by omega) hdvd
  omega

private theorem irreducible_X_pow_sub_C_of_prime {K : Type u} [Field K]
    {q : ℕ} (hq : q.Prime) {ζ : K} (hζ : IsPrimitiveRoot ζ q) (a : K) :
    Irreducible (Polynomial.X ^ q - Polynomial.C a : Polynomial K) ↔ ∀ r : K, r ^ q ≠ a := by
  have hmon : (Polynomial.X ^ q - Polynomial.C a : Polynomial K).Monic :=
    Polynomial.monic_X_pow_sub_C a hq.ne_zero
  have hdegq : (Polynomial.X ^ q - Polynomial.C a : Polynomial K).natDegree = q := by
    rw [Polynomial.natDegree_X_pow_sub_C]
  constructor
  · intro hirr r hr
    exact not_isRoot_of_irreducible_of_two_le_natDegree hirr (by rw [hdegq]; exact hq.two_le) r
      (by simp [Polynomial.IsRoot, hr])
  · intro hno
    have ha : a ≠ 0 := fun h0 => hno 0 (by rw [zero_pow hq.ne_zero, h0])
    by_contra hnot
    obtain ⟨g₁, hg₁_mon, hg₁_dvd, hk1, hk_lt⟩ :=
      exists_monic_dvd_of_not_irreducible hmon (by rw [hdegq]; exact hq.two_le) hnot
    rw [hdegq] at hk_lt
    set k := g₁.natDegree
    let S := (Polynomial.X ^ q - Polynomial.C a : Polynomial K).SplittingField
    have hsplit : ((Polynomial.X ^ q - Polynomial.C a : Polynomial K).map
        (algebraMap K S)).Splits :=
      Polynomial.SplittingField.splits _
    have hdeg_pos : ((Polynomial.X ^ q - Polynomial.C a : Polynomial K).map
        (algebraMap K S)).degree ≠ 0 := by
      rw [Polynomial.degree_map, Polynomial.degree_eq_natDegree hmon.ne_zero, hdegq]
      exact Nat.cast_ne_zero.mpr hq.ne_zero
    let α : S := Polynomial.rootOfSplits hsplit hdeg_pos
    have hα_pow : α ^ q = algebraMap K S a := by
      have hr : ((Polynomial.X ^ q - Polynomial.C a : Polynomial K).map (algebraMap K S)).eval α =
          0 := Polynomial.eval_rootOfSplits hsplit hdeg_pos
      simpa only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
        Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
        sub_eq_zero] using hr
    have hα_ne : α ≠ 0 := fun h0 => by
      rw [h0, zero_pow hq.ne_zero] at hα_pow
      exact ha ((algebraMap K S).injective (by simpa only [map_zero] using hα_pow.symm))
    have hζS : IsPrimitiveRoot (algebraMap K S ζ) q :=
      hζ.map_of_injective (algebraMap K S).injective
    have hprod_S : (Polynomial.X ^ q - Polynomial.C a : Polynomial K).map (algebraMap K S) =
        ∏ j ∈ Finset.range q, (Polynomial.X - Polynomial.C ((algebraMap K S ζ) ^ j * α)) := by
      rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
      exact X_pow_sub_C_eq_prod hζS hq.pos hα_pow
    have hmap_ne : ((Polynomial.X ^ q - Polynomial.C a : Polynomial K).map (algebraMap K S)) ≠ 0 :=
      (Polynomial.map_ne_zero_iff (algebraMap K S).injective).mpr hmon.ne_zero
    have hg₁_splits : (g₁.map (algebraMap K S)).Splits :=
      hsplit.of_dvd hmap_ne (Polynomial.map_dvd (algebraMap K S) hg₁_dvd)
    have hg₁_mon_S : (g₁.map (algebraMap K S)).Monic := hg₁_mon.map _
    have hg₁_eq_prod : g₁.map (algebraMap K S) =
        ((g₁.map (algebraMap K S)).roots.map (fun r => Polynomial.X - Polynomial.C r)).prod :=
      hg₁_splits.eq_prod_roots_of_monic hg₁_mon_S
    have hroots_card : (g₁.map (algebraMap K S)).roots.card = k := by
      rw [Polynomial.splits_iff_card_roots.mp hg₁_splits, Polynomial.natDegree_map]
    have hroot_form : ∀ r ∈ (g₁.map (algebraMap K S)).roots,
        ∃ j : ℕ, r = (algebraMap K S ζ) ^ j * α := by
      intro r hr
      have hrt : (g₁.map (algebraMap K S)).IsRoot r :=
        (Polynomial.mem_roots hg₁_mon_S.ne_zero).mp hr
      have hrt' : ((Polynomial.X ^ q - Polynomial.C a : Polynomial K).map
          (algebraMap K S)).IsRoot r := by
        obtain ⟨c, hc⟩ := Polynomial.map_dvd (algebraMap K S) hg₁_dvd
        rw [Polynomial.IsRoot, hc, Polynomial.eval_mul, hrt, zero_mul]
      rw [Polynomial.IsRoot, hprod_S, Polynomial.eval_prod] at hrt'
      obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp hrt'
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hj
      exact ⟨j, hj⟩
    have hev0_prod : ∃ s : ℕ,
        algebraMap K S (g₁.coeff 0) = (-1 : S) ^ k * (algebraMap K S ζ) ^ s * α ^ k := by
      have hcoeff0 : algebraMap K S (g₁.coeff 0) = (g₁.map (algebraMap K S)).eval 0 := by
        rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map]
      rw [hcoeff0, hg₁_eq_prod]
      have hms : ∀ m : Multiset S, (∀ r ∈ m, ∃ j : ℕ, r = (algebraMap K S ζ) ^ j * α) →
          ∃ s : ℕ, (m.map (fun r => Polynomial.X - Polynomial.C r)).prod.eval 0 =
            (-1 : S) ^ m.card * (algebraMap K S ζ) ^ s * α ^ m.card := by
        intro m
        induction m using Multiset.induction_on with
        | empty => intro _; exact ⟨0, by simp⟩
        | cons r m ih =>
          intro hmem
          obtain ⟨j, rfl⟩ := hmem r (Multiset.mem_cons_self r m)
          obtain ⟨s, hs⟩ := ih fun x hx => hmem x (Multiset.mem_cons_of_mem hx)
          refine ⟨j + s, ?_⟩
          rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.eval_mul, hs,
            Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub,
            Multiset.card_cons, pow_succ, pow_succ, pow_add]
          ring
      obtain ⟨s, hs⟩ := hms (g₁.map (algebraMap K S)).roots hroot_form
      rw [hroots_card] at hs
      exact ⟨s, hs⟩
    obtain ⟨s, hs⟩ := hev0_prod
    set cK : K := (-1 : K) ^ k * (ζ ^ s)⁻¹ * g₁.coeff 0
    have hαk : α ^ k = algebraMap K S cK := by
      have hζs_ne : (algebraMap K S ζ) ^ s ≠ 0 := pow_ne_zero s (hζS.ne_zero hq.ne_zero)
      have hsign_sq : (-1 : S) ^ k * (-1 : S) ^ k = 1 := by
        rw [← mul_pow]; norm_num
      dsimp only [cK]
      rw [map_mul, map_mul, map_pow, map_neg, map_one, map_inv₀, map_pow, hs]
      calc α ^ k = ((-1 : S) ^ k * (-1 : S) ^ k) *
              (((algebraMap K S ζ) ^ s)⁻¹ * (algebraMap K S ζ) ^ s) * α ^ k := by
            rw [hsign_sq, inv_mul_cancel₀ hζs_ne, one_mul, one_mul]
        _ = (-1 : S) ^ k * ((algebraMap K S ζ) ^ s)⁻¹ *
              ((-1 : S) ^ k * (algebraMap K S ζ) ^ s * α ^ k) := by ring
    have hcop : Nat.Coprime k q :=
      (hq.coprime_iff_not_dvd.mpr fun hdvd => by
        have := Nat.le_of_dvd (by omega) hdvd; omega).symm
    have hbez : (Nat.gcdA k q) * (k : ℤ) + (Nat.gcdB k q) * (q : ℤ) = 1 := by
      have h := Nat.gcd_eq_gcd_ab k q
      rw [hcop] at h
      push_cast at h
      linarith
    set u : ℤ := Nat.gcdA k q
    set v : ℤ := Nat.gcdB k q
    set r : K := cK ^ u * a ^ v
    have hrq : r ^ q = a := by
      apply (algebraMap K S).injective
      dsimp only [r]
      rw [map_pow, map_mul, map_zpow₀, map_zpow₀, ← hαk, ← hα_pow, ← zpow_natCast α k,
        ← zpow_natCast α q, ← zpow_mul, ← zpow_mul, ← zpow_add₀ hα_ne,
        ← zpow_natCast (_ ^ _), ← zpow_mul]
      have hexp : ((k : ℤ) * u + (q : ℤ) * v) * (q : ℤ) = (q : ℤ) := by
        linear_combination (q : ℤ) * hbez
      rw [hexp, zpow_natCast, hα_pow]
    exact hno r hrq

end KummerAndArtinSchreierHelpers

/-- **Kummer's Cyclic Extension Theorem (`finrank ∣ n`, `iff`):** if `(n : K) ≠ 0` and `ζ ∈ K` is
a primitive `n`-th root of unity, then a finite extension `L / K` is cyclic Galois with
`[L : K] ∣ n` iff `L = K(α)` for some `α ∈ L` with `α ^ n ∈ K`. -/
theorem kummer_cyclic_dvd_iff {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] {n : ℕ} (hn : 1 ≤ n) (hnK : (n : K) ≠ 0)
    {ζ : K} (hζ : IsPrimitiveRoot ζ n) :
    (IsGalois K L ∧ IsCyclic (L ≃ₐ[K] L) ∧ Module.finrank K L ∣ n) ↔
      ∃ (a : K) (α : L),
        α ^ n = algebraMap K L a ∧ IntermediateField.adjoin K ({α} : Set L) = ⊤ := by
  constructor
  · rintro ⟨hGal, hCyc, hdvd⟩
    set d := Module.finrank K L
    have hd_pos : 1 ≤ d := Module.finrank_pos
    obtain ⟨m, hm⟩ := hdvd
    have hm_pos : 1 ≤ m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      rw [hm0, mul_zero] at hm; omega
    obtain ⟨σ, hσ_gen, hσ_pow, hσ_ord⟩ := nat_card_aut_eq_orderOf_gen (K := K) (L := L)
    set ξ : K := ζ ^ m
    have hξ : IsPrimitiveRoot ξ d := by
      have h1 : m ≠ 0 := by omega
      have hd_eq : d = n / m := by rw [hm, Nat.mul_div_cancel d hm_pos]
      rw [hd_eq]
      exact hζ.pow_of_dvd h1 ⟨d, by rw [hm, mul_comm]⟩
    have hnorm : ∏ j ∈ Finset.range d, (σ ^ j) (algebraMap K L ξ) = 1 := by
      have hfix : ∀ j ∈ Finset.range d, (σ ^ j) (algebraMap K L ξ) = algebraMap K L ξ :=
        fun j _ => (σ ^ j).commutes ξ
      rw [Finset.prod_congr rfl hfix, Finset.prod_const, Finset.card_range, ← map_pow,
        hξ.pow_eq_one, map_one]
    obtain ⟨α, hα_ne, hα_eq⟩ :=
      (hilbert_theorem_90_mul_iff σ hd_pos hσ_pow hσ_ord (algebraMap K L ξ)).mp hnorm
    have hσα : σ α = algebraMap K L ξ * α := by
      rw [eq_div_iff hα_ne] at hα_eq; exact hα_eq.symm
    have hσ_pow_α : ∀ j : ℕ, (σ ^ j) α = algebraMap K L (ξ ^ j) * α := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, σ.commutes, hσα, pow_succ, map_mul]
        ring
    have hαd_fix : ∀ τ : L ≃ₐ[K] L, τ (α ^ d) = α ^ d := by
      intro τ
      obtain ⟨k, rfl⟩ := mem_powers_iff_mem_zpowers.mpr (hσ_gen τ)
      rw [map_pow, hσ_pow_α k, mul_pow, ← map_pow, ← pow_mul, mul_comm k d, pow_mul,
        hξ.pow_eq_one, one_pow, map_one, one_mul]
    obtain ⟨a₀, ha₀⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := K) (E := L) (α ^ d)).mpr
      hαd_fix
    refine ⟨a₀ ^ m, α, ?_, ?_⟩
    · rw [hm, pow_mul, ← ha₀, map_pow]
    · have hfix_bot :
          IntermediateField.fixingSubgroup (IntermediateField.adjoin K ({α} : Set L)) = ⊥ := by
        rw [eq_bot_iff]
        intro τ hτ
        obtain ⟨k, rfl⟩ := mem_powers_iff_mem_zpowers.mpr (hσ_gen τ)
        have hfixα : (σ ^ k) α = α := hτ ⟨α, IntermediateField.mem_adjoin_simple_self K α⟩
        rw [hσ_pow_α k] at hfixα
        have hξk1 : ξ ^ k = 1 := by
          apply (algebraMap K L).injective
          rw [map_one]
          exact mul_right_cancel₀ hα_ne (by simpa only [one_mul] using hfixα)
        obtain ⟨t, ht⟩ := hξ.dvd_of_pow_eq_one k hξk1
        dsimp only
        rw [Subgroup.mem_bot, ht, pow_mul, hσ_pow, one_pow]
      rw [← IsGalois.fixedField_fixingSubgroup (IntermediateField.adjoin K ({α} : Set L)),
        hfix_bot, IntermediateField.fixedField_bot]
  · rintro ⟨a, α, hαn, hadj⟩
    by_cases ha : a = 0
    · have hα0 : α = 0 := by
        rw [ha, map_zero] at hαn
        exact eq_zero_of_pow_eq_zero hαn
      have htop_bot : (⊤ : IntermediateField K L) = ⊥ := by
        rw [← hadj, hα0, eq_bot_iff]
        exact IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr (zero_mem ⊥))
      let eKL : K ≃ₐ[K] L :=
        (IntermediateField.botEquiv K L).symm.trans
          ((IntermediateField.equivOfEq htop_bot.symm).trans IntermediateField.topEquiv)
      have hfin1 : Module.finrank K L = 1 := by
        rw [← eKL.toLinearEquiv.finrank_eq, Module.finrank_self]
      have hGal : IsGalois K L := IsGalois.of_algEquiv eKL
      have hcard1 : Nat.card (L ≃ₐ[K] L) = 1 := by
        rw [IsGalois.card_aut_eq_finrank, hfin1]
      have : Subsingleton (L ≃ₐ[K] L) := Finite.card_le_one_iff_subsingleton.mp (le_of_eq hcard1)
      exact ⟨hGal, isCyclic_of_subsingleton, hfin1 ▸ one_dvd n⟩
    · have hα_ne : α ≠ 0 := fun h0 => by
        rw [h0, zero_pow (by omega)] at hαn
        exact ha ((algebraMap K L).injective (by simpa only [map_zero] using hαn.symm))
      have hsep : (Polynomial.X ^ n - Polynomial.C a : Polynomial K).Separable :=
        Polynomial.separable_X_pow_sub_C _ hnK ha
      have hζL : IsPrimitiveRoot (algebraMap K L ζ) n :=
        hζ.map_of_injective (algebraMap K L).injective
      have hsplit : ((Polynomial.X ^ n - Polynomial.C a : Polynomial K).map
          (algebraMap K L)).Splits := by
        rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
          X_pow_sub_C_eq_prod hζL (by omega) hαn]
        exact Polynomial.Splits.prod fun _ _ => Polynomial.Splits.X_sub_C _
      have hisSplit : (Polynomial.X ^ n - Polynomial.C a : Polynomial K).IsSplittingField K L := by
        refine ⟨hsplit, ?_⟩
        rw [eq_top_iff, ← IntermediateField.top_toSubalgebra, ← hadj,
          IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (IsAlgebraic.of_finite K α)]
        apply Algebra.adjoin_mono
        rw [Set.singleton_subset_iff,
          Polynomial.mem_rootSet_of_ne (Polynomial.X_pow_sub_C_ne_zero (by omega) a),
          Polynomial.aeval_def, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C,
          hαn, sub_self]
      have hGal : IsGalois K L := IsGalois.of_separable_splitting_field hsep
      have hζu_ne : ζ ≠ 0 := hζ.ne_zero (by omega)
      let ζu : Kˣ := Units.mk0 ζ hζu_ne
      have hmap_val : ∀ σ : L ≃ₐ[K] L, ∃ c : Subgroup.zpowers ζu,
          σ α = algebraMap K L c.val.val * α := by
        intro σ
        have hpow_σ : (σ α) ^ n = α ^ n := by
          rw [← map_pow, hαn, σ.commutes]
        have hdiv_pow : (σ α / α) ^ n = 1 := by
          rw [div_pow, hpow_σ, div_self (pow_ne_zero n hα_ne)]
        have hpoly : (Polynomial.X ^ n - 1 : Polynomial L) =
            ∏ k ∈ Finset.range n, (Polynomial.X - Polynomial.C ((algebraMap K L ζ) ^ k)) := by
          have h1 := X_pow_sub_C_eq_prod hζL (by omega) (one_pow n : (1 : L) ^ n = 1)
          simpa only [map_one, mul_one] using h1
        have hrt : (∏ k ∈ Finset.range n,
            (Polynomial.X - Polynomial.C ((algebraMap K L ζ) ^ k))).eval (σ α / α) = 0 := by
          rw [← hpoly, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
            Polynomial.eval_one, hdiv_pow, sub_self]
        rw [Polynomial.eval_prod] at hrt
        obtain ⟨k, _, hk⟩ := Finset.prod_eq_zero_iff.mp hrt
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hk
        refine ⟨⟨ζu ^ (k : ℤ), Subgroup.mem_zpowers_iff.mpr ⟨k, rfl⟩⟩, ?_⟩
        dsimp only
        rw [zpow_natCast, Units.val_pow_eq_pow_val, Units.val_mk0, map_pow, ← hk,
          div_mul_cancel₀ _ hα_ne]
      let φ_fun : (L ≃ₐ[K] L) → Subgroup.zpowers ζu := fun σ => (hmap_val σ).choose
      have hφ_spec : ∀ σ : L ≃ₐ[K] L, σ α = algebraMap K L (φ_fun σ).val.val * α :=
        fun σ => (hmap_val σ).choose_spec
      let φ : (L ≃ₐ[K] L) →* Subgroup.zpowers ζu :=
        { toFun := φ_fun
          map_one' := by
            apply Subtype.ext; apply Units.ext; apply (algebraMap K L).injective
            have h1 := hφ_spec 1
            rw [AlgEquiv.one_apply] at h1
            exact mul_right_cancel₀ hα_ne
              (by simpa only [Subgroup.coe_one, Units.val_one, map_one, one_mul] using h1.symm)
          map_mul' := fun σ τ => by
            apply Subtype.ext; apply Units.ext; apply (algebraMap K L).injective
            have h1 := hφ_spec (σ * τ)
            have h2 := hφ_spec σ
            have h3 := hφ_spec τ
            rw [AlgEquiv.mul_apply, h3, map_mul, σ.commutes, h2] at h1
            apply mul_right_cancel₀ hα_ne
            rw [Subgroup.coe_mul, Units.val_mul, map_mul, ← h1]; ring }
      have hφ_inj : Function.Injective φ := by
        intro σ τ hst
        have hα_eq : σ α = τ α := by
          rw [hφ_spec σ, hφ_spec τ]
          exact congrArg (fun c : Subgroup.zpowers ζu => algebraMap K L c.val.val * α) hst
        exact algEquiv_eq_of_eq_on_adjoin_singleton hadj hα_eq
      have hord_ζu : orderOf ζu = n := by
        have h1 : IsPrimitiveRoot ζu n := by
          rw [IsPrimitiveRoot.iff_def]
          refine ⟨Units.ext ?_, fun l hl => hζ.dvd_of_pow_eq_one l ?_⟩
          · dsimp only [ζu]
            simpa only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one] using hζ.pow_eq_one
          · have hvl := congrArg Units.val hl
            dsimp only [ζu] at hvl
            simpa only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one] using hvl
        exact h1.eq_orderOf.symm
      have hcard_zp : Nat.card (Subgroup.zpowers ζu) = n := by
        rw [Nat.card_zpowers, hord_ζu]
      have : Finite (Subgroup.zpowers ζu) := Nat.finite_of_card_ne_zero (by omega)
      have eφ : (L ≃ₐ[K] L) ≃* φ.range :=
        MulEquiv.ofBijective φ.rangeRestrict
          ⟨fun a b h => hφ_inj (congrArg Subtype.val h), φ.rangeRestrict_surjective⟩
      have hcyc : IsCyclic (L ≃ₐ[K] L) :=
        isCyclic_of_surjective eφ.symm eφ.symm.surjective
      have hdvd : Module.finrank K L ∣ n := by
        rw [← IsGalois.card_aut_eq_finrank, ← hcard_zp, Nat.card_congr eφ.toEquiv]
        exact Subgroup.card_subgroup_dvd_card φ.range
      exact ⟨hGal, hcyc, hdvd⟩

/-- **Prime-Degree Kummer Theorem (all primes `q`, including `q = 2`):** irreducibility criterion
for `X ^ q - C a`, splitting-field Galois group `Multiplicative (ZMod q)`, and two-way degree-`q`
Galois classification. -/
theorem kummer_prime_irred_and_cyclic_iff {K : Type u} [Field K]
    {q : ℕ} (hq : q.Prime) (hqK : (q : K) ≠ 0) {ζ : K} (hζ : IsPrimitiveRoot ζ q) :
    (∀ a : K, Irreducible (Polynomial.X ^ q - Polynomial.C a : Polynomial K) ↔
      ∀ r : K, r ^ q ≠ a) ∧
    (∀ a : K, Irreducible (Polynomial.X ^ q - Polynomial.C a : Polynomial K) →
      let S := (Polynomial.X ^ q - Polynomial.C a : Polynomial K).SplittingField
      IsGalois K S ∧ Module.finrank K S = q ∧
        Nonempty ((S ≃ₐ[K] S) ≃* Multiplicative (ZMod q))) ∧
    ∀ {L : Type v} [Field L] [Algebra K L] [FiniteDimensional K L],
      ((IsGalois K L ∧ Module.finrank K L = q) ↔
        ∃ (a : K) (α : L),
          Irreducible (Polynomial.X ^ q - Polynomial.C a : Polynomial K) ∧
          α ^ q = algebraMap K L a ∧
          IntermediateField.adjoin K ({α} : Set L) = ⊤) := by
  have : NeZero q := ⟨hq.ne_zero⟩
  have hprim_ne : (primitiveRoots q K).Nonempty := ⟨ζ, (mem_primitiveRoots hq.pos).mpr hζ⟩
  refine ⟨irreducible_X_pow_sub_C_of_prime hq hζ, ?_, ?_⟩
  · intro a hirr
    dsimp only
    let S := (Polynomial.X ^ q - Polynomial.C a : Polynomial K).SplittingField
    exact ⟨isGalois_of_isSplittingField_X_pow_sub_C hprim_ne hirr S,
      finrank_of_isSplittingField_X_pow_sub_C hprim_ne hirr S,
      ⟨autEquivZmod hirr S hζ⟩⟩
  · intro L _ _ _
    constructor
    · rintro ⟨hGal, hfin⟩
      have : Fact q.Prime := ⟨hq⟩
      have hcard : Nat.card (L ≃ₐ[K] L) = q := by rw [IsGalois.card_aut_eq_finrank, hfin]
      have hcyc : IsCyclic (L ≃ₐ[K] L) := isCyclic_of_prime_card hcard
      obtain ⟨a, α, hαq, hadj⟩ :=
        (kummer_cyclic_dvd_iff hq.one_le hqK hζ).mp ⟨hGal, hcyc, hfin ▸ dvd_rfl⟩
      have hirr : Irreducible (Polynomial.X ^ q - Polynomial.C a : Polynomial K) := by
        rw [← hfin]
        exact irreducible_X_pow_sub_C_of_root_adjoin_eq_top (hfin.symm ▸ hαq) hadj
      exact ⟨a, α, hirr, hαq, hadj⟩
    · rintro ⟨a, α, hirr, hαq, hadj⟩
      have hGal_cyc := (kummer_cyclic_dvd_iff hq.one_le hqK hζ).mpr ⟨a, α, hαq, hadj⟩
      have hmin : minpoly K α = Polynomial.X ^ q - Polynomial.C a := by
        symm
        refine minpoly.eq_of_irreducible_of_monic hirr ?_
          (Polynomial.monic_X_pow_sub_C a hq.ne_zero)
        simp only [Polynomial.aeval_def, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow,
          Polynomial.eval₂_C, hαq, sub_self]
      have hfin : Module.finrank K L = q := by
        rw [finrank_eq_natDegree_minpoly_of_adjoin_top hadj, hmin, Polynomial.natDegree_X_pow_sub_C]
      exact ⟨hGal_cyc.left, hfin⟩

/-- The Artin–Schreier polynomial `X ^ p - X - C a ∈ K[X]`. -/
@[expose] noncomputable def artinSchreierPoly {K : Type u} [Field K] (p : ℕ) (a : K) :
    Polynomial K :=
  Polynomial.X ^ p - Polynomial.X - Polynomial.C a

section ArtinSchreierHelpers

private theorem artinSchreierPoly_monic {K : Type u} [Field K] {p : ℕ} (hp : 2 ≤ p) (a : K) :
    (artinSchreierPoly p a).Monic := by
  unfold artinSchreierPoly
  have h1 : (Polynomial.X ^ p - Polynomial.X : Polynomial K).Monic :=
    (Polynomial.monic_X_pow p).sub_of_left (by
      rw [Polynomial.degree_X, Polynomial.degree_X_pow]; exact_mod_cast (by omega : 1 < p))
  refine h1.sub_of_left ?_
  have hdeg : (Polynomial.X ^ p - Polynomial.X : Polynomial K).natDegree = p := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow p
    · rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; omega
  rw [Polynomial.degree_eq_natDegree h1.ne_zero, hdeg]
  exact lt_of_le_of_lt Polynomial.degree_C_le (by exact_mod_cast (by omega : 0 < p))

private theorem artinSchreierPoly_natDegree {K : Type u} [Field K] {p : ℕ} (hp : 2 ≤ p) (a : K) :
    (artinSchreierPoly p a).natDegree = p := by
  unfold artinSchreierPoly
  have h1 : (Polynomial.X ^ p - Polynomial.X : Polynomial K).natDegree = p := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow p
    · rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; omega
  rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
  · exact h1
  · rw [Polynomial.natDegree_C, h1]; omega

private theorem artinSchreierPoly_separable {K : Type u} [Field K] {p : ℕ}
    [CharP K p] (a : K) : (artinSchreierPoly p a).Separable := by
  rw [Polynomial.Separable]
  have hderiv : (artinSchreierPoly p a).derivative = -1 := by
    unfold artinSchreierPoly
    rw [Polynomial.derivative_sub, Polynomial.derivative_sub, Polynomial.derivative_X_pow,
      Polynomial.derivative_X, Polynomial.derivative_C, CharP.cast_eq_zero K p,
      Polynomial.C_0, zero_mul, zero_sub, sub_zero]
  rw [hderiv]
  exact ⟨0, -1, by ring⟩

private theorem artinSchreierPoly_eq_prod {K : Type u} [Field K] {p : ℕ} [Fact p.Prime]
    [CharP K p] {a r : K} (hr : r ^ p - r = a) :
    artinSchreierPoly p a =
      ∏ j ∈ Finset.range p, (Polynomial.X - Polynomial.C (r + (j : K))) := by
  have hp : p.Prime := Fact.out
  have hmon1 : (artinSchreierPoly p a).Monic := artinSchreierPoly_monic hp.two_le a
  have hmon2 : (∏ j ∈ Finset.range p, (Polynomial.X - Polynomial.C (r + (j : K)))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C _
  have hdeg1 : (artinSchreierPoly p a).natDegree = p := artinSchreierPoly_natDegree hp.two_le a
  have hdeg2 :
      (∏ j ∈ Finset.range p, (Polynomial.X - Polynomial.C (r + (j : K)))).natDegree = p := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C _]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul,
      mul_one]
  have hdistinct : ∀ i ∈ Finset.range p, ∀ j ∈ Finset.range p,
      r + (i : K) = r + (j : K) → i = j := by
    intro i hi j hj heq
    have hij : (i : K) = (j : K) := add_left_cancel heq
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    have hdvd : p ∣ (if i ≤ j then j - i else i - j) := by
      split_ifs with hle
      · have hsub : ((j - i : ℕ) : K) = 0 := by
          rw [Nat.cast_sub hle, hij, sub_self]
        exact (CharP.cast_eq_zero_iff K p _).mp hsub
      · have hsub : ((i - j : ℕ) : K) = 0 := by
          rw [Nat.cast_sub (le_of_not_ge hle), hij, sub_self]
        exact (CharP.cast_eq_zero_iff K p _).mp hsub
    split_ifs at hdvd with hle
    · rcases eq_or_lt_of_le hle with rfl | hlt
      · rfl
      · have := Nat.le_of_dvd (by omega) hdvd; omega
    · have := Nat.le_of_dvd (by omega) hdvd; omega
  have hroot : ∀ j ∈ Finset.range p, (artinSchreierPoly p a).IsRoot (r + (j : K)) := by
    intro j _
    rw [Polynomial.IsRoot, artinSchreierPoly, Polynomial.eval_sub, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, add_pow_char, ← hr]
    have hjpow : (j : K) ^ p = (j : K) := by
      have h1 : ((j : ZMod p) ^ p) = (j : ZMod p) := ZMod.pow_card (j : ZMod p)
      have h2 := congrArg (ZMod.castHom (dvd_rfl : p ∣ p) K) h1
      simpa only [map_pow, map_natCast] using h2
    rw [hjpow]; ring
  have hdvd : (∏ j ∈ Finset.range p, (Polynomial.X - Polynomial.C (r + (j : K)))) ∣
      artinSchreierPoly p a := by
    refine Finset.prod_dvd_of_coprime ?_ fun j hj => Polynomial.dvd_iff_isRoot.mpr (hroot j hj)
    intro i hi j hj hne
    refine Polynomial.isCoprime_X_sub_C_of_isUnit_sub (IsUnit.mk0 _ ?_)
    intro h0
    exact hne (hdistinct i hi j hj (sub_eq_zero.mp h0))
  exact eq_of_monic_dvd_of_natDegree_eq hmon1 hmon2 (hdeg1.trans hdeg2.symm) hdvd

end ArtinSchreierHelpers

/-- **Artin–Schreier Dichotomy (`char K = p`):** separability, complete linear factorization
into `p` distinct roots, irreducibility `iff` (`∀ r : K, r ^ p - r ≠ a`), and cyclic degree-`p`
splitting field `Gal ≃* Multiplicative (ZMod p)`. -/
theorem artinSchreierPoly_dichotomy {K : Type u} [Field K] {p : ℕ} [Fact p.Prime]
    [CharP K p] (a : K) :
    (artinSchreierPoly p a).Separable ∧
    (∀ r : K, r ^ p - r = a →
      artinSchreierPoly p a =
        (∏ j ∈ Finset.range p, (Polynomial.X - Polynomial.C (r + (j : K)))) ∧
      ∀ i j : Fin p, r + (i.val : K) = r + (j.val : K) → i = j) ∧
    (Irreducible (artinSchreierPoly p a) ↔ ∀ r : K, r ^ p - r ≠ a) ∧
    (Irreducible (artinSchreierPoly p a) →
      let S := (artinSchreierPoly p a).SplittingField
      IsGalois K S ∧ Module.finrank K S = p ∧
        Nonempty ((S ≃ₐ[K] S) ≃* Multiplicative (ZMod p))) := by
  have hp : p.Prime := Fact.out
  have hsep : (artinSchreierPoly p a).Separable := artinSchreierPoly_separable a
  have hmon : (artinSchreierPoly p a).Monic := artinSchreierPoly_monic hp.two_le a
  have hdeg : (artinSchreierPoly p a).natDegree = p := artinSchreierPoly_natDegree hp.two_le a
  have hdistinct : ∀ r : K, ∀ i j : Fin p, r + (i.val : K) = r + (j.val : K) → i = j := by
    intro r i j heq
    have hij : (i.val : K) = (j.val : K) := add_left_cancel heq
    apply Fin.ext
    have hzm : (i.val : ZMod p) = (j.val : ZMod p) := by
      have hinj : Function.Injective (ZMod.castHom (dvd_rfl : p ∣ p) K) :=
        RingHom.injective _
      exact hinj (by simpa only [map_natCast] using hij)
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at hzm
    exact hzm
  have hroot_S : ∃ α : (artinSchreierPoly p a).SplittingField,
      α ^ p - α = algebraMap K (artinSchreierPoly p a).SplittingField a ∧
      (artinSchreierPoly p a).map (algebraMap K (artinSchreierPoly p a).SplittingField) =
        ∏ j ∈ Finset.range p, (Polynomial.X - Polynomial.C (α + (j : _))) := by
    let S := (artinSchreierPoly p a).SplittingField
    have : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
    have hsplit : ((artinSchreierPoly p a).map (algebraMap K S)).Splits :=
      Polynomial.SplittingField.splits _
    have hdeg_pos : ((artinSchreierPoly p a).map (algebraMap K S)).degree ≠ 0 := by
      rw [Polynomial.degree_map, Polynomial.degree_eq_natDegree hmon.ne_zero, hdeg]
      exact Nat.cast_ne_zero.mpr hp.ne_zero
    let α : S := Polynomial.rootOfSplits hsplit hdeg_pos
    have hα_eq : α ^ p - α = algebraMap K S a := by
      have hr : ((artinSchreierPoly p a).map (algebraMap K S)).eval α = 0 :=
        Polynomial.eval_rootOfSplits hsplit hdeg_pos
      simpa only [artinSchreierPoly, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C, sub_eq_zero] using hr
    have hprod_S : (artinSchreierPoly p a).map (algebraMap K S) =
        ∏ j ∈ Finset.range p, (Polynomial.X - Polynomial.C (α + (j : S))) := by
      have hmap_as : (artinSchreierPoly p a).map (algebraMap K S) =
          artinSchreierPoly p (algebraMap K S a) := by simp [artinSchreierPoly]
      rw [hmap_as]
      exact artinSchreierPoly_eq_prod hα_eq
    exact ⟨α, hα_eq, hprod_S⟩
  have hirr_iff : Irreducible (artinSchreierPoly p a) ↔ ∀ r : K, r ^ p - r ≠ a := by
    constructor
    · intro hirr r hr
      exact not_isRoot_of_irreducible_of_two_le_natDegree hirr (by rw [hdeg]; exact hp.two_le) r
        (by simp [Polynomial.IsRoot, artinSchreierPoly, hr])
    · intro hno
      by_contra hnot
      obtain ⟨g₁, hg₁_mon, hg₁_dvd, hk1, hk_lt⟩ :=
        exists_monic_dvd_of_not_irreducible hmon (by rw [hdeg]; exact hp.two_le) hnot
      rw [hdeg] at hk_lt
      set k := g₁.natDegree
      let S := (artinSchreierPoly p a).SplittingField
      have : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
      have hsplit : ((artinSchreierPoly p a).map (algebraMap K S)).Splits :=
        Polynomial.SplittingField.splits _
      obtain ⟨α, hα_eq, hprod_S⟩ := hroot_S
      have hmap_ne : ((artinSchreierPoly p a).map (algebraMap K S)) ≠ 0 :=
        (Polynomial.map_ne_zero_iff (algebraMap K S).injective).mpr hmon.ne_zero
      have hg₁_splits : (g₁.map (algebraMap K S)).Splits :=
        hsplit.of_dvd hmap_ne (Polynomial.map_dvd (algebraMap K S) hg₁_dvd)
      have hg₁_mon_S : (g₁.map (algebraMap K S)).Monic := hg₁_mon.map _
      have hroots_card : (g₁.map (algebraMap K S)).roots.card = k := by
        rw [Polynomial.splits_iff_card_roots.mp hg₁_splits, Polynomial.natDegree_map]
      have hroot_form : ∀ r ∈ (g₁.map (algebraMap K S)).roots, ∃ j : ℕ, r = α + (j : S) := by
        intro r hr
        have hrt : (g₁.map (algebraMap K S)).IsRoot r :=
          (Polynomial.mem_roots hg₁_mon_S.ne_zero).mp hr
        have hrt' : ((artinSchreierPoly p a).map (algebraMap K S)).IsRoot r := by
          obtain ⟨c, hc⟩ := Polynomial.map_dvd (algebraMap K S) hg₁_dvd
          rw [Polynomial.IsRoot, hc, Polynomial.eval_mul, hrt, zero_mul]
        rw [Polynomial.IsRoot, hprod_S, Polynomial.eval_prod] at hrt'
        obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp hrt'
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hj
        exact ⟨j, hj⟩
      have hsum_roots : (g₁.map (algebraMap K S)).roots.sum =
          algebraMap K S (-g₁.coeff (k - 1)) := by
        have hnext := hg₁_splits.nextCoeff_eq_neg_sum_roots_of_monic hg₁_mon_S
        have hnc : (g₁.map (algebraMap K S)).nextCoeff = algebraMap K S (g₁.coeff (k - 1)) := by
          rw [Polynomial.nextCoeff_of_natDegree_pos (by rw [Polynomial.natDegree_map]; omega),
            Polynomial.natDegree_map, Polynomial.coeff_map]
        rw [hnc] at hnext
        rw [map_neg]; linear_combination hnext
      have hsum_form : ∃ s : ℕ, (g₁.map (algebraMap K S)).roots.sum =
          (k : S) * α + (s : S) := by
        have hms : ∀ m : Multiset S, (∀ r ∈ m, ∃ j : ℕ, r = α + (j : S)) →
            ∃ s : ℕ, m.sum = (m.card : S) * α + (s : S) := by
          intro m
          induction m using Multiset.induction_on with
          | empty => intro _; exact ⟨0, by simp⟩
          | cons r m ih =>
            intro hmem
            obtain ⟨j, rfl⟩ := hmem r (Multiset.mem_cons_self r m)
            obtain ⟨s, hs⟩ := ih fun x hx => hmem x (Multiset.mem_cons_of_mem hx)
            refine ⟨j + s, ?_⟩
            rw [Multiset.sum_cons, hs, Multiset.card_cons]
            push_cast; ring
        obtain ⟨s, hs⟩ := hms (g₁.map (algebraMap K S)).roots hroot_form
        rw [hroots_card] at hs
        exact ⟨s, hs⟩
      obtain ⟨s, hs⟩ := hsum_form
      have hkK_ne : (k : K) ≠ 0 := by
        intro h0
        have hdvd := (CharP.cast_eq_zero_iff K p k).mp h0
        have := Nat.le_of_dvd (by omega) hdvd
        omega
      set rK : K := (k : K)⁻¹ * (-g₁.coeff (k - 1) - (s : K))
      have hα_inK : α = algebraMap K S rK := by
        have hkS_ne : (k : S) ≠ 0 := by
          simpa only [map_natCast] using (map_ne_zero (algebraMap K S)).mpr hkK_ne
        dsimp only [rK]
        rw [map_mul, map_inv₀, map_natCast, map_sub, map_natCast, ← hsum_roots, hs]
        rw [add_sub_cancel_right, inv_mul_cancel_left₀ hkS_ne]
      have hrK : rK ^ p - rK = a := by
        apply (algebraMap K S).injective
        rw [map_sub, map_pow, ← hα_inK, hα_eq]
      exact hno rK hrK
  refine ⟨hsep, fun r hr => ⟨artinSchreierPoly_eq_prod hr, hdistinct r⟩, hirr_iff, ?_⟩
  intro hirr
  dsimp only
  let S := (artinSchreierPoly p a).SplittingField
  have : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  have hGal : IsGalois K S := IsGalois.of_separable_splitting_field hsep
  obtain ⟨α, hα_eq, hprod_S⟩ := hroot_S
  have hmin : minpoly K α = artinSchreierPoly p a := by
    symm
    refine minpoly.eq_of_irreducible_of_monic hirr ?_ hmon
    change Polynomial.aeval α (Polynomial.X ^ p - Polynomial.X - Polynomial.C a) = 0
    rw [map_sub, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    exact sub_eq_zero.mpr hα_eq
  have hadj : IntermediateField.adjoin K ({α} : Set S) = ⊤ := by
    apply IntermediateField.toSubalgebra_injective
    rw [IntermediateField.top_toSubalgebra,
      IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (IsAlgebraic.of_finite K α),
      eq_top_iff, ← Polynomial.SplittingField.adjoin_rootSet (K := K) (f := artinSchreierPoly p a)]
    apply Algebra.adjoin_le
    intro r hr
    rw [Polynomial.mem_rootSet_of_ne hmon.ne_zero] at hr
    have hrt : ((artinSchreierPoly p a).map (algebraMap K S)).IsRoot r := by
      rwa [Polynomial.IsRoot, Polynomial.eval_map]
    rw [Polynomial.IsRoot, hprod_S, Polynomial.eval_prod] at hrt
    obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp hrt
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hj
    rw [hj]
    exact add_mem (Algebra.subset_adjoin (Set.mem_singleton α)) (natCast_mem _ j)
  have hfin : Module.finrank K S = p := by
    rw [finrank_eq_natDegree_minpoly_of_adjoin_top hadj, hmin, hdeg]
  have hshift_ex : ∀ σ : S ≃ₐ[K] S, ∃ j : ZMod p, σ α = α + (j.val : S) := by
    intro σ
    have hrt : ((artinSchreierPoly p a).map (algebraMap K S)).IsRoot (σ α) := by
      have h1 : (σ α) ^ p - σ α = algebraMap K S a := by
        rw [← map_pow, ← map_sub, hα_eq, σ.commutes]
      simp [Polynomial.IsRoot, artinSchreierPoly, h1]
    rw [Polynomial.IsRoot, hprod_S, Polynomial.eval_prod] at hrt
    obtain ⟨j, hj_mem, hj⟩ := Finset.prod_eq_zero_iff.mp hrt
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hj
    refine ⟨(j : ZMod p), ?_⟩
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hj_mem), hj]
  let ψ_fun : (S ≃ₐ[K] S) → ZMod p := fun σ => (hshift_ex σ).choose
  have hψ_spec : ∀ σ : S ≃ₐ[K] S, σ α = α + ZMod.castHom (dvd_rfl : p ∣ p) S (ψ_fun σ) := by
    intro σ
    have h1 := (hshift_ex σ).choose_spec
    simpa only [ZMod.castHom_apply, ZMod.cast_eq_val] using h1
  let ψ : (S ≃ₐ[K] S) →* Multiplicative (ZMod p) :=
    { toFun := fun σ => Multiplicative.ofAdd (ψ_fun σ)
      map_one' := by
        change Multiplicative.ofAdd (ψ_fun 1) = Multiplicative.ofAdd 0
        congr 1
        apply RingHom.injective (ZMod.castHom (dvd_rfl : p ∣ p) S)
        have h1 := hψ_spec 1
        rw [AlgEquiv.one_apply] at h1
        rw [map_zero]; linear_combination -h1
      map_mul' := fun σ τ => by
        change Multiplicative.ofAdd (ψ_fun (σ * τ)) =
          Multiplicative.ofAdd (ψ_fun σ + ψ_fun τ)
        congr 1
        apply RingHom.injective (ZMod.castHom (dvd_rfl : p ∣ p) S)
        have h1 := hψ_spec (σ * τ)
        have h2 := hψ_spec σ
        have h3 := hψ_spec τ
        have hfix : σ (ZMod.castHom (dvd_rfl : p ∣ p) S (ψ_fun τ)) =
            ZMod.castHom (dvd_rfl : p ∣ p) S (ψ_fun τ) := by
          have := map_natCast σ (ψ_fun τ).val
          simpa only [ZMod.castHom_apply, ZMod.cast_eq_val] using this
        rw [AlgEquiv.mul_apply, h3, map_add, h2, hfix] at h1
        rw [map_add]; linear_combination -h1 }
  have hψ_inj : Function.Injective ψ := by
    intro σ τ hst
    have hjeq : ψ_fun σ = ψ_fun τ := Multiplicative.ofAdd.injective hst
    have hα_eq' : σ α = τ α := by rw [hψ_spec σ, hψ_spec τ, hjeq]
    exact algEquiv_eq_of_eq_on_adjoin_singleton hadj hα_eq'
  have hcard_eq : Nat.card (S ≃ₐ[K] S) = Nat.card (Multiplicative (ZMod p)) := by
    rw [IsGalois.card_aut_eq_finrank, hfin, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hψ_bij : Function.Bijective ψ := bijective_of_injective_of_natCard_eq hψ_inj hcard_eq
  exact ⟨hGal, hfin, ⟨MulEquiv.ofBijective ψ hψ_bij⟩⟩

/-- **Artin–Schreier Cyclic Classification (`iff`, `char K = p`):** a finite extension `L / K`
in characteristic `p` is Galois of prime degree `p` iff `L = K(α)` where `α ^ p - α = a ∈ K`
and `artinSchreierPoly p a` is irreducible. -/
theorem artin_schreier_cyclic_iff {K : Type u} {L : Type v} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] {p : ℕ} [Fact p.Prime] [CharP K p] :
    (IsGalois K L ∧ Module.finrank K L = p) ↔
      ∃ (a : K) (α : L),
        Irreducible (artinSchreierPoly p a) ∧
        α ^ p - α = algebraMap K L a ∧
        IntermediateField.adjoin K ({α} : Set L) = ⊤ := by
  have hp : p.Prime := Fact.out
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  constructor
  · rintro ⟨hGal, hfin⟩
    have hcard : Nat.card (L ≃ₐ[K] L) = p := by rw [IsGalois.card_aut_eq_finrank, hfin]
    have : IsCyclic (L ≃ₐ[K] L) := isCyclic_of_prime_card hcard
    obtain ⟨σ, hσ_gen, hσ_pow, hσ_ord⟩ := nat_card_aut_eq_orderOf_gen (K := K) (L := L)
    rw [hfin] at hσ_pow hσ_ord
    have htr : ∑ j ∈ Finset.range p, (σ ^ j) (1 : L) = 0 := by
      have h1 : ∀ j ∈ Finset.range p, (σ ^ j) (1 : L) = 1 := fun j _ => map_one _
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
        CharP.cast_eq_zero L p]
    obtain ⟨α, hα_eq⟩ := (hilbert_theorem_90_add_iff σ hp.one_le hσ_pow hσ_ord 1).mp htr
    have hσα : σ α = α + 1 := by linear_combination -hα_eq
    have hσ_pow_α : ∀ j : ℕ, (σ ^ j) α = α + (j : L) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ', AlgEquiv.mul_apply, ih, map_add, hσα, map_natCast]
        push_cast; ring
    have hfix_as : ∀ τ : L ≃ₐ[K] L, τ (α ^ p - α) = α ^ p - α := by
      intro τ
      obtain ⟨k, rfl⟩ := mem_powers_iff_mem_zpowers.mpr (hσ_gen τ)
      rw [map_sub, map_pow, hσ_pow_α k, add_pow_char]
      have hkpow : (k : L) ^ p = (k : L) := by
        have h1 : ((k : ZMod p) ^ p) = (k : ZMod p) := ZMod.pow_card (k : ZMod p)
        have h2 := congrArg (ZMod.castHom (dvd_rfl : p ∣ p) L) h1
        simpa only [map_pow, map_natCast] using h2
      rw [hkpow]; ring
    obtain ⟨a, ha⟩ :=
      (IsGalois.mem_range_algebraMap_iff_fixed (F := K) (E := L) (α ^ p - α)).mpr hfix_as
    have hadj : IntermediateField.adjoin K ({α} : Set L) = ⊤ := by
      have hfix_bot :
          IntermediateField.fixingSubgroup (IntermediateField.adjoin K ({α} : Set L)) = ⊥ := by
        rw [eq_bot_iff]
        intro τ hτ
        obtain ⟨k, rfl⟩ := mem_powers_iff_mem_zpowers.mpr (hσ_gen τ)
        have hfixα : (σ ^ k) α = α := hτ ⟨α, IntermediateField.mem_adjoin_simple_self K α⟩
        rw [hσ_pow_α k] at hfixα
        have hk0 : (k : L) = 0 := by linear_combination hfixα
        obtain ⟨t, ht⟩ := (CharP.cast_eq_zero_iff L p k).mp hk0
        dsimp only
        rw [Subgroup.mem_bot, ht, pow_mul, hσ_pow, one_pow]
      rw [← IsGalois.fixedField_fixingSubgroup (IntermediateField.adjoin K ({α} : Set L)),
        hfix_bot, IntermediateField.fixedField_bot]
    have hirr : Irreducible (artinSchreierPoly p a) := by
      rw [(artinSchreierPoly_dichotomy a).right.right.left]
      intro r hr
      have hrt : (α - algebraMap K L r) ^ p - (α - algebraMap K L r) = 0 := by
        rw [sub_pow_char, ← map_pow]
        have hr' : algebraMap K L (r ^ p) - algebraMap K L r = algebraMap K L a := by
          rw [← map_sub, hr]
        linear_combination ha.symm - hr'
      have hfix_y : σ (α - algebraMap K L r) = α - algebraMap K L r := by
        have hy_prod : (∏ j ∈ Finset.range p, (Polynomial.X - Polynomial.C (0 + (j : L)))).eval
            (α - algebraMap K L r) = 0 := by
          rw [← artinSchreierPoly_eq_prod (a := (0 : L)) (r := 0) (by simp [zero_pow hp.ne_zero])]
          simp [artinSchreierPoly, hrt]
        rw [Polynomial.eval_prod] at hy_prod
        obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp hy_prod
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_add,
          sub_eq_zero] at hj
        rw [hj, map_natCast]
      rw [map_sub, σ.commutes, hσα] at hfix_y
      have h10 : (1 : L) = 0 := by linear_combination hfix_y
      exact one_ne_zero h10
    exact ⟨a, α, hirr, ha.symm, hadj⟩
  · rintro ⟨a, α, hirr, hα, hadj⟩
    have hmon : (artinSchreierPoly p a).Monic := artinSchreierPoly_monic hp.two_le a
    have hdeg : (artinSchreierPoly p a).natDegree = p := artinSchreierPoly_natDegree hp.two_le a
    have hmin : minpoly K α = artinSchreierPoly p a := by
      symm
      refine minpoly.eq_of_irreducible_of_monic hirr ?_ hmon
      simp only [artinSchreierPoly, Polynomial.aeval_def, Polynomial.eval₂_sub,
        Polynomial.eval₂_X_pow, Polynomial.eval₂_X, Polynomial.eval₂_C, hα, sub_self]
    have hfin : Module.finrank K L = p := by
      rw [finrank_eq_natDegree_minpoly_of_adjoin_top hadj, hmin, hdeg]
    have hsplit : ((artinSchreierPoly p a).map (algebraMap K L)).Splits := by
      have hmap_as : (artinSchreierPoly p a).map (algebraMap K L) =
          artinSchreierPoly p (algebraMap K L a) := by simp [artinSchreierPoly]
      rw [hmap_as, artinSchreierPoly_eq_prod hα]
      exact Polynomial.Splits.prod fun _ _ => Polynomial.Splits.X_sub_C _
    have hisSplit : (artinSchreierPoly p a).IsSplittingField K L := by
      refine ⟨hsplit, ?_⟩
      rw [eq_top_iff, ← IntermediateField.top_toSubalgebra, ← hadj,
        IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (IsAlgebraic.of_finite K α)]
      apply Algebra.adjoin_mono
      rw [Set.singleton_subset_iff, Polynomial.mem_rootSet_of_ne hmon.ne_zero,
        Polynomial.aeval_def, artinSchreierPoly, Polynomial.eval₂_sub, Polynomial.eval₂_sub,
        Polynomial.eval₂_X_pow, Polynomial.eval₂_X, Polynomial.eval₂_C, hα, sub_self]
    exact ⟨IsGalois.of_separable_splitting_field (artinSchreierPoly_separable a), hfin⟩

/-! ### 3. Radical Towers, Galois's Solvability `iff`, Dedekind `mod p`, and Abel–Ruffini -/

/-- Explicit finite radical extension tower `F` over `K` inside an ambient field `E`. -/
inductive IsRadicalIntermediate {K : Type u} {E : Type v} [Field K] [Field E]
    [Algebra K E] : IntermediateField K E → Prop where
  | base : IsRadicalIntermediate ⊥
  | step (F : IntermediateField K E) (α : E) (n : ℕ) :
      IsRadicalIntermediate F → 1 ≤ n → α ^ n ∈ F →
      IsRadicalIntermediate (IntermediateField.adjoin K ((F : Set E) ∪ {α}))

/-- A polynomial `f ∈ K[X]` is solvable by radicals over `K` if it splits in some finite radical
tower `F ≤ E` over `K`. -/
@[expose] def IsSolvableByRadicals (K : Type u) [Field K] (f : Polynomial K) : Prop :=
  ∃ (E : Type u) (_ : Field E) (_ : Algebra K E) (F : IntermediateField K E),
    IsRadicalIntermediate F ∧ (f.map (algebraMap K F)).Splits

section SolvableTowerHelpers

private theorem le_solvableByRad_of_isRadicalIntermediate {K : Type u} {E : Type v}
    [Field K] [Field E] [Algebra K E] {F : IntermediateField K E}
    (hrad : IsRadicalIntermediate F) : F ≤ solvableByRad K E := by
  induction hrad with
  | base => exact bot_le
  | step F α n _ hn hpow ih =>
    rw [IntermediateField.adjoin_le_iff]
    intro x hx
    rcases hx with hxF | hxα
    · exact ih hxF
    · rw [Set.mem_singleton_iff.mp hxα]
      exact solvableByRad.rad_mem (by omega) (ih hpow)

private theorem exists_subgroup_prime_index_of_comm {Q : Type u} [CommGroup Q] [Finite Q]
    [Nontrivial Q] : ∃ (p : ℕ) (M : Subgroup Q), p.Prime ∧ M.index = p := by
  have hstrong : ∀ m : ℕ, ∀ (G : Type u) [CommGroup G] [Finite G] [Nontrivial G],
      Nat.card G = m → ∃ (p : ℕ) (M : Subgroup G), p.Prime ∧ M.index = p := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro G _ _ _ hcard
      obtain ⟨x, hx1⟩ := exists_ne (1 : G)
      have hord_pos : 0 < orderOf x := orderOf_pos_iff.mpr (isOfFinOrder_of_finite x)
      have hord_ne1 : orderOf x ≠ 1 := fun h1 => hx1 (orderOf_eq_one_iff.mp h1)
      obtain ⟨q, hq, hqdvd⟩ := Nat.exists_prime_and_dvd hord_ne1
      let y : G := x ^ (orderOf x / q)
      have hy_ord : orderOf y = q := by
        rw [orderOf_pow' x (Nat.div_ne_zero_iff.mpr ⟨hq.ne_zero, Nat.le_of_dvd hord_pos hqdvd⟩)]
        have hmul : q * (orderOf x / q) = orderOf x := Nat.mul_div_cancel' hqdvd
        have hgcd : Nat.gcd (orderOf x) (orderOf x / q) = orderOf x / q :=
          Nat.gcd_eq_right (Nat.div_dvd_of_dvd hqdvd)
        rw [hgcd, Nat.div_eq_of_eq_mul_left (Nat.div_pos (Nat.le_of_dvd hord_pos hqdvd) hq.pos)
          hmul.symm]
      let S : Subgroup G := Subgroup.zpowers y
      have hS_card : Nat.card S = q := by rw [Nat.card_zpowers, hy_ord]
      by_cases hStop : S = ⊤
      · refine ⟨q, ⊥, hq, ?_⟩
        have hG : Nat.card G = q := by
          rw [← hS_card, hStop]
          exact (Nat.card_congr Subgroup.topEquiv.toEquiv).symm
        rw [Subgroup.index_bot, hG]
      · obtain ⟨g, hg⟩ : ∃ g : G, g ∉ S := by
          by_contra h
          push Not at h
          exact hStop (eq_top_iff.mpr fun z _ => h z)
        have : Nontrivial (G ⧸ S) :=
          ⟨⟨QuotientGroup.mk' S g, 1, fun h1 => hg (QuotientGroup.ker_mk' S ▸ h1)⟩⟩
        have hcard_mul : Nat.card S * Nat.card (G ⧸ S) = Nat.card G := by
          rw [← Subgroup.index_eq_card, Subgroup.card_mul_index]
        have hcard_lt : Nat.card (G ⧸ S) < m := by
          have hposQ : 0 < Nat.card (G ⧸ S) := Nat.card_pos
          have hq2 := hq.two_le
          rw [hS_card, hcard] at hcard_mul
          nlinarith
        obtain ⟨p, M, hp, hMidx⟩ := ih (Nat.card (G ⧸ S)) hcard_lt (G ⧸ S) rfl
        refine ⟨p, M.comap (QuotientGroup.mk' S), hp, ?_⟩
        rw [Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective S), hMidx]
  exact hstrong (Nat.card Q) Q rfl

private theorem exists_normal_subgroup_prime_index_of_isSolvable {G : Type u} [Group G] [Finite G]
    [Group.IsSolvable G] [Nontrivial G] :
    ∃ (p : ℕ) (N : Subgroup G), N.Normal ∧ p.Prime ∧ N.index = p := by
  let H : Subgroup G := _root_.commutator G
  have hH_lt : H < ⊤ := Group.IsSolvable.commutator_lt_top_of_nontrivial (G := G)
  obtain ⟨g, hg⟩ : ∃ g : G, g ∉ H := by
    by_contra h
    push Not at h
    exact ne_of_lt hH_lt (eq_top_iff.mpr fun z _ => h z)
  have : Nontrivial (G ⧸ H) :=
    ⟨⟨QuotientGroup.mk' H g, 1, fun h1 => hg (QuotientGroup.ker_mk' H ▸ h1)⟩⟩
  have hcomm : ∀ a b : G ⧸ H, a * b = b * a := by
    have hmc : IsMulCommutative (G ⧸ H) :=
      Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr le_rfl
    exact hmc.is_comm.comm
  let instCG : CommGroup (G ⧸ H) := { (inferInstance : Group (G ⧸ H)) with mul_comm := hcomm }
  obtain ⟨p, M, hp, hMidx⟩ := @exists_subgroup_prime_index_of_comm (G ⧸ H) instCG _ _
  have : M.Normal := ⟨fun n hn g => by
    rw [mul_comm g n, mul_assoc, mul_inv_cancel, mul_one]; exact hn⟩
  refine ⟨p, M.comap (QuotientGroup.mk' H), inferInstance, hp, ?_⟩
  rw [Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective H), hMidx]

private theorem isRadicalIntermediate_top_of_solvable_gal {K : Type u} [Field K] [CharZero K]
    {E : Type u} [Field E] [Algebra K E] [FiniteDimensional K E] [IsGalois K E]
    {n : ℕ} (hn : 1 ≤ n) {ζ : E} (hζ : IsPrimitiveRoot ζ n) :
    ∀ (m : ℕ) (F : IntermediateField K E),
      IsGalois F E → Group.IsSolvable (E ≃ₐ[F] E) →
      Module.finrank F E = m → m ∣ n → ζ ∈ F → IsRadicalIntermediate F →
      IsRadicalIntermediate (⊤ : IntermediateField K E) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro F hGal hSolv hfin hdiv hζF hrad
    by_cases hm1 : m = 1
    · have hFtop : F = ⊤ := by
        have hmul := Module.finrank_mul_finrank K F E
        rw [hfin, hm1, mul_one] at hmul
        have hsub : F.toSubmodule = ⊤ := Submodule.eq_top_of_finrank_eq hmul
        ext x
        exact ⟨fun _ => IntermediateField.mem_top, fun _ => show x ∈ F.toSubmodule by
          rw [hsub]; trivial⟩
      exact hFtop ▸ hrad
    · have hm_pos : 1 ≤ m := hfin ▸ Module.finrank_pos
      have : Nontrivial (E ≃ₐ[F] E) := by
        have hcard : 1 < Nat.card (E ≃ₐ[F] E) := by
          rw [IsGalois.card_aut_eq_finrank, hfin]; omega
        exact Finite.one_lt_card_iff_nontrivial.mp hcard
      obtain ⟨p, N, hNnorm, hp, hNidx⟩ :=
        exists_normal_subgroup_prime_index_of_isSolvable (G := E ≃ₐ[F] E)
      let F₁' : IntermediateField F E := IntermediateField.fixedField N
      let F₁ : IntermediateField K E := F₁'.restrictScalars K
      have : IsGalois F F₁' := inferInstance
      have hcardN : Nat.card N * p = m := by
        have h := Subgroup.card_mul_index N
        rw [hNidx, IsGalois.card_aut_eq_finrank, hfin] at h
        exact h
      have hfin_F1E : Module.finrank F₁' E = Nat.card N :=
        IntermediateField.finrank_fixedField_eq_card N
      have hfin_FF1 : Module.finrank F F₁' = p := by
        have hmul := Module.finrank_mul_finrank F F₁' E
        rw [hfin_F1E, hfin] at hmul
        have hN_pos : 0 < Nat.card N := Nat.card_pos
        nlinarith
      have hp_dvd_m : p ∣ m := ⟨Nat.card N, by rw [← hcardN, mul_comm]⟩
      have hp_dvd_n : p ∣ n := hp_dvd_m.trans hdiv
      set ζF : F := ⟨ζ, hζF⟩
      have hζF_prim : IsPrimitiveRoot ζF n := by
        have hinj : Function.Injective (algebraMap F E) := (algebraMap F E).injective
        exact (IsPrimitiveRoot.map_iff_of_injective hinj).mp hζ
      set ξF : F := ζF ^ (n / p)
      have hξF_prim : IsPrimitiveRoot ξF p := by
        have hndiv_ne : n / p ≠ 0 := Nat.div_ne_zero_iff.mpr ⟨hp.ne_zero, Nat.le_of_dvd hn hp_dvd_n⟩
        have hp_eq : p = n / (n / p) := by
          rw [Nat.div_eq_of_eq_mul_left (Nat.pos_of_ne_zero hndiv_ne)
            (Nat.mul_div_cancel' hp_dvd_n).symm]
        rw [hp_eq]
        exact hζF_prim.pow_of_dvd hndiv_ne (Nat.div_dvd_of_dvd hp_dvd_n)
      have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
      have hpF_ne : (p : F) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      obtain ⟨a, α, _, hαp, hadj_F⟩ :=
        ((kummer_prime_irred_and_cyclic_iff hp hpF_ne hξF_prim).right.right (L := F₁')).mp
          ⟨inferInstance, hfin_FF1⟩
      have hαp_mem : α.val ^ p ∈ F := by
        have h1 := congrArg (algebraMap F₁' E) hαp
        rw [map_pow] at h1
        change α.val ^ p = a.val at h1
        rw [h1]
        exact a.property
      have hF1_eq : IntermediateField.adjoin K ((F : Set E) ∪ {α.val}) = F₁ := by
        apply le_antisymm
        · rw [IntermediateField.adjoin_le_iff]
          intro x hx
          rcases hx with hxF | hxα
          · exact F₁'.algebraMap_mem ⟨x, hxF⟩
          · rw [Set.mem_singleton_iff.mp hxα]
            exact α.property
        · intro x hx
          have hx_top : (⟨x, hx⟩ : F₁') ∈
              (IntermediateField.adjoin F ({α} : Set F₁')).toSubalgebra :=
            hadj_F ▸ IntermediateField.mem_top
          rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
            (IsAlgebraic.of_finite F α)] at hx_top
          let S : IntermediateField K E := IntermediateField.adjoin K ((F : Set E) ∪ {α.val})
          have hmem : ∀ y : F₁', y ∈ Algebra.adjoin F ({α} : Set F₁') → y.val ∈ S := by
            intro y hy
            refine Algebra.adjoin_induction (fun z hz => ?_) (fun r => ?_)
              (fun _ _ _ _ ih1 ih2 => add_mem ih1 ih2)
              (fun _ _ _ _ ih1 ih2 => mul_mem ih1 ih2) hy
            · rw [Set.mem_singleton_iff.mp hz]
              exact IntermediateField.subset_adjoin K _ (Or.inr rfl)
            · exact IntermediateField.subset_adjoin K _ (Or.inl r.property)
          exact hmem ⟨x, hx⟩ hx_top
      have hrad1 : IsRadicalIntermediate F₁ :=
        hF1_eq ▸ IsRadicalIntermediate.step F α.val p hrad hp.one_le hαp_mem
      have hF1_gal : IsGalois F₁ E := IsGalois.tower_top_of_isGalois K F₁ E
      have heq_gal : (E ≃ₐ[F₁] E) ≃* (E ≃ₐ[F₁'] E) :=
        { toFun := fun σ =>
            AlgEquiv.ofCommutes σ.toRingEquiv fun x => σ.commutes ⟨x.val, x.property⟩
          invFun := fun σ =>
            AlgEquiv.ofCommutes σ.toRingEquiv fun x => σ.commutes ⟨x.val, x.property⟩
          left_inv := fun _ => AlgEquiv.ext fun _ => rfl
          right_inv := fun _ => AlgEquiv.ext fun _ => rfl
          map_mul' := fun _ _ => AlgEquiv.ext fun _ => rfl }
      have hSolvN : Group.IsSolvable N := inferInstance
      have hSolv1 : Group.IsSolvable (E ≃ₐ[F₁] E) :=
        Group.isSolvable_of_isSolvable_injective
          (f := (heq_gal.trans (IntermediateField.subgroupEquivAlgEquiv N).symm).toMonoidHom)
          (heq_gal.trans (IntermediateField.subgroupEquivAlgEquiv N).symm).injective
      have hfin1 : Module.finrank F₁ E = Nat.card N := by
        rw [← IsGalois.card_aut_eq_finrank, Nat.card_congr heq_gal.toEquiv,
          IsGalois.card_aut_eq_finrank, hfin_F1E]
      have hN_lt : Nat.card N < m := by
        have hN_pos : 0 < Nat.card N := Nat.card_pos
        have hp2 := hp.two_le
        nlinarith
      have hN_dvd_m : Nat.card N ∣ m := ⟨p, hcardN.symm⟩
      have hN_dvd : Nat.card N ∣ n := hN_dvd_m.trans hdiv
      have hζF1 : ζ ∈ F₁ := F₁'.algebraMap_mem ζF
      exact ih (Nat.card N) hN_lt F₁ hF1_gal hSolv1 hfin1 hN_dvd hζF1 hrad1

end SolvableTowerHelpers

/-- **Abel–Ruffini Forward Direction (all characteristics, arbitrary polynomials):** if `f ∈ K[X]`
splits in an explicit finite radical tower `F ≤ E` over `K`, then `Gal(f / K)` is solvable. -/
theorem isSolvable_gal_of_radical {K : Type u} {E : Type v} [Field K] [Field E]
    [Algebra K E] {f : Polynomial K} {F : IntermediateField K E}
    (hrad : IsRadicalIntermediate F) (hsplit : (f.map (algebraMap K F)).Splits) :
    Group.IsSolvable (f.SplittingField ≃ₐ[K] f.SplittingField) := by
  by_cases hf0 : f = 0
  · subst hf0; exact gal_zero_isSolvable
  · obtain ⟨s, hs_prime, hs_assoc⟩ := UniqueFactorizationMonoid.exists_prime_factors f hf0
    have hs_solv : ∀ q ∈ s, Group.IsSolvable q.Gal := by
      intro q hq
      have hq_irr : Irreducible q := (hs_prime q hq).irreducible
      have hq_dvd : q ∣ f := (Multiset.dvd_prod hq).trans hs_assoc.dvd
      have hmap_ne : f.map (algebraMap K F) ≠ 0 :=
        (Polynomial.map_ne_zero_iff (algebraMap K F).injective).mpr hf0
      have hq_split : (q.map (algebraMap K F)).Splits :=
        hsplit.of_dvd hmap_ne (Polynomial.map_dvd (algebraMap K F) hq_dvd)
      have hq_deg : (q.map (algebraMap K F)).degree ≠ 0 := by
        rw [Polynomial.degree_map]
        intro hd0
        exact hq_irr.not_isUnit (Polynomial.isUnit_iff_degree_eq_zero.mpr hd0)
      let x : F := Polynomial.rootOfSplits hq_split hq_deg
      have hx_rad : x.val ∈ solvableByRad K E :=
        le_solvableByRad_of_isRadicalIntermediate hrad x.property
      have hx_aeval : Polynomial.aeval x.val q = 0 := by
        have hr : (q.map (algebraMap K F)).eval x = 0 :=
          Polynomial.eval_rootOfSplits hq_split hq_deg
        rw [show x.val = algebraMap F E x from rfl, Polynomial.aeval_algebraMap_apply,
          Polynomial.aeval_def, ← Polynomial.eval_map, hr, map_zero]
      exact isSolvable_gal_of_irreducible hx_rad hq_irr hx_aeval
    have hprod_solv : Group.IsSolvable s.prod.Gal := gal_prod_isSolvable hs_solv
    obtain ⟨u, hu⟩ := hs_assoc
    have hf_splits_prod : (f.map (algebraMap K s.prod.SplittingField)).Splits := by
      rw [← hu, Polynomial.map_mul]
      refine (Polynomial.SplittingField.splits s.prod).mul ?_
      have hdeg0 : (u : Polynomial K).natDegree = 0 :=
        Polynomial.natDegree_eq_zero_of_isUnit u.isUnit
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, Polynomial.map_C]
      exact Polynomial.Splits.C _
    exact gal_isSolvable_of_splits ⟨hf_splits_prod⟩ hprod_solv

/-- **Galois's Radical-Solvability Criterion (`iff`, characteristic `0`):** a polynomial `f ∈ K[X]`
over a characteristic-`0` field `K` is solvable by radicals iff its Galois group is solvable. -/
theorem galois_solvableByRadicals_iff {K : Type u} [Field K] [CharZero K] (f : Polynomial K) :
    IsSolvableByRadicals K f ↔ Group.IsSolvable (f.SplittingField ≃ₐ[K] f.SplittingField) := by
  constructor
  · rintro ⟨E, _, _, F, hrad, hsplit⟩
    exact isSolvable_gal_of_radical hrad hsplit
  · intro hSolv
    by_cases hf0 : f = 0
    · subst hf0
      refine ⟨K, inferInstance, inferInstance, ⊥, IsRadicalIntermediate.base, ?_⟩
      rw [Polynomial.map_zero]
      exact Polynomial.Splits.zero
    · let L := f.SplittingField
      have : IsGalois K L := ⟨⟩
      set n := Module.finrank K L
      have hn : 1 ≤ n := Module.finrank_pos
      have hn0 : 0 < n := by omega
      let E := (Polynomial.X ^ n - 1 : Polynomial L).SplittingField
      have : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
      have : DecidableEq E := Classical.decEq E
      have hsep_xn : (Polynomial.X ^ n - 1 : Polynomial E).Separable := by
        simpa only [map_one] using Polynomial.separable_X_pow_sub_C (1 : E)
          (Nat.cast_ne_zero.mpr (by omega)) one_ne_zero
      have hsplit_xn : ((Polynomial.X ^ n - 1 : Polynomial L).map (algebraMap L E)).Splits :=
        Polynomial.SplittingField.splits _
      have hsplit_E : (Polynomial.X ^ n - 1 : Polynomial E).Splits := by
        simpa only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
          Polynomial.map_one] using hsplit_xn
      have hroots_card : (Polynomial.X ^ n - 1 : Polynomial E).roots.card = n := by
        rw [Polynomial.splits_iff_card_roots.mp hsplit_E]
        have h1 : (Polynomial.X ^ n - 1 : Polynomial E) = Polynomial.X ^ n - Polynomial.C 1 := by
          simp
        rw [h1, Polynomial.natDegree_X_pow_sub_C]
      have hroots_nd : (Polynomial.X ^ n - 1 : Polynomial E).roots.Nodup :=
        Polynomial.nodup_roots hsep_xn
      have hxn_ne : (Polynomial.X ^ n - 1 : Polynomial E) ≠ 0 := by
        simpa only [map_one] using Polynomial.X_pow_sub_C_ne_zero hn0 (1 : E)
      let U : Subgroup Eˣ :=
        { carrier := {u : Eˣ | u ^ n = 1}
          mul_mem' := fun {a b} ha hb => by
            change (a * b) ^ n = 1
            rw [mul_pow, ha, hb, mul_one]
          one_mem' := one_pow n
          inv_mem' := fun {a} ha => by
            change a⁻¹ ^ n = 1
            rw [inv_pow, ha, inv_one] }
      have hU_equiv : U ≃ {r : E // r ∈ (Polynomial.X ^ n - 1 : Polynomial E).roots.toFinset} :=
        { toFun := fun u => ⟨u.val.val, Multiset.mem_toFinset.mpr <|
            (Polynomial.mem_roots hxn_ne).mpr <| by
              simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow,
                Polynomial.eval_X, Polynomial.eval_one, sub_eq_zero]
              simpa only [Units.val_pow_eq_pow_val, Units.val_one] using
                congrArg Units.val u.property⟩
          invFun := fun r =>
            have hr : r.val ^ n = 1 := by
              have h1 := (Polynomial.mem_roots hxn_ne).mp (Multiset.mem_toFinset.mp r.property)
              simpa only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow,
                Polynomial.eval_X, Polynomial.eval_one, sub_eq_zero] using h1
            ⟨Units.mk0 r.val (fun h0 => by
                rw [h0, zero_pow (by omega)] at hr; exact zero_ne_one hr),
              Units.ext (by simpa only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]
                using hr)⟩
          left_inv := fun u => Subtype.ext (Units.ext rfl)
          right_inv := fun r => Subtype.ext rfl }
      have hU_card : Nat.card U = n := by
        rw [Nat.card_congr hU_equiv, Nat.card_eq_fintype_card, Fintype.card_coe,
          Multiset.toFinset_card_of_nodup hroots_nd, hroots_card]
      have : Finite U := Nat.finite_of_card_ne_zero (by omega)
      obtain ⟨ζu, hζu⟩ := (inferInstance : IsCyclic U)
      have hζu_ord : orderOf ζu = n := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hζu, hU_card]
      set ζ : E := ζu.val.val
      have hζ : IsPrimitiveRoot ζ n := by
        rw [IsPrimitiveRoot.iff_def]
        refine ⟨congrArg Units.val ζu.property, fun l hl => ?_⟩
        rw [← hζu_ord]
        apply orderOf_dvd_of_pow_eq_one
        apply Subtype.ext; apply Units.ext
        simpa only [Subgroup.coe_pow, Units.val_pow_eq_pow_val, Subgroup.coe_one, Units.val_one]
          using hl
      let F₀ : IntermediateField K E :=
        IntermediateField.adjoin K (((⊥ : IntermediateField K E) : Set E) ∪ {ζ})
      have hrad0 : IsRadicalIntermediate F₀ :=
        IsRadicalIntermediate.step (⊥ : IntermediateField K E) ζ n
          IsRadicalIntermediate.base hn (by rw [hζ.pow_eq_one]; exact one_mem ⊥)
      have hζF0 : ζ ∈ F₀ := IntermediateField.subset_adjoin K _ (Or.inr rfl)
      have : FiniteDimensional K E := Module.Finite.trans L E
      have : Algebra.IsAlgebraic K E := Algebra.IsAlgebraic.of_finite K E
      have : FiniteDimensional F₀ E := Module.Finite.of_restrictScalars_finite K F₀ E
      have : IsGalois K E := by
        have hsplit_prod : ((f * (Polynomial.X ^ n - 1)).map (algebraMap K E)).Splits := by
          rw [Polynomial.map_mul]
          refine Polynomial.Splits.mul ?_ ?_
          · rw [IsScalarTower.algebraMap_eq K L E, ← Polynomial.map_map]
            exact (Polynomial.SplittingField.splits f).map _
          · simpa only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
              Polynomial.map_one] using hsplit_E
        have hxnK_ne : (Polynomial.X ^ n - 1 : Polynomial K) ≠ 0 := by
          simpa only [map_one] using Polynomial.X_pow_sub_C_ne_zero hn0 (1 : K)
        have hxnL_ne : (Polynomial.X ^ n - 1 : Polynomial L) ≠ 0 := by
          simpa only [map_one] using Polynomial.X_pow_sub_C_ne_zero hn0 (1 : L)
        have hE_split : (f * (Polynomial.X ^ n - 1)).IsSplittingField K E := by
          refine ⟨hsplit_prod, ?_⟩
          rw [eq_top_iff]
          intro x _
          have hx_L : x ∈ Algebra.adjoin L ((Polynomial.X ^ n - 1 : Polynomial L).rootSet E) := by
            rw [Polynomial.SplittingField.adjoin_rootSet]; exact Algebra.mem_top
          refine Algebra.adjoin_induction (fun y hy => ?_) (fun r => ?_)
            (fun _ _ _ _ ih1 ih2 => add_mem ih1 ih2)
            (fun _ _ _ _ ih1 ih2 => mul_mem ih1 ih2) hx_L
          · apply Algebra.subset_adjoin
            rw [Polynomial.mem_rootSet_of_ne (mul_ne_zero hf0 hxnK_ne), Polynomial.aeval_mul]
            have hy' := (Polynomial.mem_rootSet_of_ne hxnL_ne).mp hy
            have hyK : Polynomial.aeval y (Polynomial.X ^ n - 1 : Polynomial K) = 0 := by
              simpa only [map_sub, map_pow, Polynomial.aeval_X, map_one] using hy'
            rw [hyK, mul_zero]
          · have hr_L : r ∈ Algebra.adjoin K (f.rootSet L) := by
              rw [Polynomial.SplittingField.adjoin_rootSet]; exact Algebra.mem_top
            have hmap_mem : ∀ z : L, z ∈ Algebra.adjoin K (f.rootSet L) →
                algebraMap L E z ∈ Algebra.adjoin K ((f * (Polynomial.X ^ n - 1)).rootSet E) := by
              intro z hz
              refine Algebra.adjoin_induction (fun w hw => ?_) (fun c => ?_)
                (fun _ _ _ _ ih1 ih2 => by rw [map_add]; exact add_mem ih1 ih2)
                (fun _ _ _ _ ih1 ih2 => by rw [map_mul]; exact mul_mem ih1 ih2) hz
              · apply Algebra.subset_adjoin
                rw [Polynomial.mem_rootSet_of_ne (mul_ne_zero hf0 hxnK_ne), Polynomial.aeval_mul]
                have hw' := (Polynomial.mem_rootSet_of_ne hf0).mp hw
                rw [Polynomial.aeval_algebraMap_apply, hw', map_zero, zero_mul]
              · rw [← IsScalarTower.algebraMap_apply K L E]
                exact algebraMap_mem _ c
            exact hmap_mem r hr_L
        have : Normal K E := Normal.of_isSplittingField (f * (Polynomial.X ^ n - 1))
        exact ⟨⟩
      have : IsGalois F₀ E := IsGalois.tower_top_of_isGalois K F₀ E
      let res : (E ≃ₐ[F₀] E) →* (L ≃ₐ[K] L) :=
        (AlgEquiv.restrictNormalHom L).comp (AlgEquiv.restrictScalarsHom K)
      have hres_inj : Function.Injective res := by
        intro σ τ hst
        have hL_eq : ∀ r : L, σ (algebraMap L E r) = τ (algebraMap L E r) := fun r => by
          have h1 := congrArg (fun g : L ≃ₐ[K] L => algebraMap L E (g r)) hst
          have hσr := AlgEquiv.restrictNormal_commutes (σ.restrictScalars K) L r
          have hτr := AlgEquiv.restrictNormal_commutes (τ.restrictScalars K) L r
          change algebraMap L E ((σ.restrictScalars K).restrictNormal L r) =
            algebraMap L E ((τ.restrictScalars K).restrictNormal L r) at h1
          rw [hσr, hτr] at h1
          exact h1
        have hζ_eq : σ ζ = τ ζ := by
          have h1 := σ.commutes ⟨ζ, hζF0⟩
          have h2 := τ.commutes ⟨ζ, hζF0⟩
          exact h1.trans h2.symm
        have hxnL_ne : (Polynomial.X ^ n - 1 : Polynomial L) ≠ 0 := by
          simpa only [map_one] using Polynomial.X_pow_sub_C_ne_zero hn0 (1 : L)
        have hroots_eq : ∀ y ∈ (Polynomial.X ^ n - 1 : Polynomial L).rootSet E, σ y = τ y := by
          intro y hy
          have hy' : y ^ n = 1 := by
            have h1 := (Polynomial.mem_rootSet_of_ne hxnL_ne).mp hy
            simpa only [map_sub, map_pow, Polynomial.aeval_X, map_one, sub_eq_zero] using h1
          have hpoly : (Polynomial.X ^ n - 1 : Polynomial E) =
              ∏ k ∈ Finset.range n, (Polynomial.X - Polynomial.C (ζ ^ k)) := by
            simpa only [map_one, mul_one] using X_pow_sub_C_eq_prod hζ hn0 (one_pow n)
          have hrt : (∏ k ∈ Finset.range n, (Polynomial.X - Polynomial.C (ζ ^ k))).eval y = 0 := by
            rw [← hpoly, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
              Polynomial.eval_one, hy', sub_self]
          rw [Polynomial.eval_prod] at hrt
          obtain ⟨k, _, hk⟩ := Finset.prod_eq_zero_iff.mp hrt
          simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hk
          rw [hk, map_pow, map_pow, hζ_eq]
        refine AlgEquiv.ext fun x => ?_
        have hx : x ∈ Algebra.adjoin L ((Polynomial.X ^ n - 1 : Polynomial L).rootSet E) := by
          rw [Polynomial.SplittingField.adjoin_rootSet]; exact Algebra.mem_top
        exact Algebra.adjoin_induction hroots_eq hL_eq
          (fun _ _ _ _ ih1 ih2 => by rw [map_add, map_add, ih1, ih2])
          (fun _ _ _ _ ih1 ih2 => by rw [map_mul, map_mul, ih1, ih2]) hx
      have : Group.IsSolvable (E ≃ₐ[F₀] E) :=
        Group.isSolvable_of_isSolvable_injective hres_inj
      have hdiv : Module.finrank F₀ E ∣ n := by
        have hdvd' : Nat.card (E ≃ₐ[F₀] E) ∣ Nat.card (L ≃ₐ[K] L) := by
          have heq : (E ≃ₐ[F₀] E) ≃* res.range :=
            MulEquiv.ofBijective res.rangeRestrict
              ⟨fun a b h => hres_inj (congrArg Subtype.val h), res.rangeRestrict_surjective⟩
          rw [Nat.card_congr heq.toEquiv]
          exact Subgroup.card_subgroup_dvd_card res.range
        rw [IsGalois.card_aut_eq_finrank F₀ E, IsGalois.card_aut_eq_finrank K L] at hdvd'
        exact hdvd'
      have htop_rad : IsRadicalIntermediate (⊤ : IntermediateField K E) :=
        isRadicalIntermediate_top_of_solvable_gal hn hζ (Module.finrank F₀ E) F₀
          inferInstance inferInstance rfl hdiv hζF0 hrad0
      refine ⟨E, inferInstance, inferInstance, ⊤, htop_rad, ?_⟩
      have hf_E : (f.map (algebraMap K E)).Splits := by
        rw [IsScalarTower.algebraMap_eq K L E, ← Polynomial.map_map]
        exact (Polynomial.SplittingField.splits f).map _
      have heq_map : f.map (algebraMap K (⊤ : IntermediateField K E)) =
          (f.map (algebraMap K E)).map IntermediateField.topEquiv.symm.toRingHom := by
        rw [Polynomial.map_map]
        rfl
      rw [heq_map]
      exact hf_E.map _

/-- **Cardano–Ferrari–Lagrange Solvability (`natDegree ≤ 4`, characteristic `0`):** every
polynomial of degree at most `4` over a characteristic-`0` field is solvable by radicals. -/
theorem isSolvableByRadicals_of_natDegree_le_four {K : Type u} [Field K] [CharZero K]
    (f : Polynomial K) (hdeg : f.natDegree ≤ 4) : IsSolvableByRadicals K f := by
  rw [galois_solvableByRadicals_iff]
  by_cases hf0 : f = 0
  · subst hf0; exact gal_zero_isSolvable
  · have : DecidableEq f.SplittingField := Classical.decEq f.SplittingField
    have : Fact (f.map (algebraMap K f.SplittingField)).Splits :=
      ⟨Polynomial.SplittingField.splits f⟩
    have hcard_roots : Nat.card (f.rootSet f.SplittingField) ≤ 4 := by
      have hsub : f.rootSet f.SplittingField =
          ((f.map (algebraMap K f.SplittingField)).roots.toFinset : Set f.SplittingField) := by
        ext x
        simp only [Polynomial.mem_rootSet_of_ne hf0, Finset.mem_coe, Multiset.mem_toFinset,
          Polynomial.mem_roots ((Polynomial.map_ne_zero_iff (algebraMap K _).injective).mpr hf0),
          Polynomial.IsRoot, Polynomial.aeval_def, Polynomial.eval_map]
      rw [Nat.card_coe_set_eq, hsub, Set.ncard_coe_finset]
      calc (f.map (algebraMap K f.SplittingField)).roots.toFinset.card
          ≤ (f.map (algebraMap K f.SplittingField)).roots.card := Multiset.toFinset_card_le _
        _ ≤ (f.map (algebraMap K f.SplittingField)).natDegree := Polynomial.card_roots' _
        _ = f.natDegree := Polynomial.natDegree_map _
        _ ≤ 4 := hdeg
    have : Group.IsSolvable (Equiv.Perm (f.rootSet f.SplittingField)) :=
      Equiv.Perm.isSolvable hcard_roots
    exact Group.isSolvable_of_isSolvable_injective
      (Polynomial.Gal.galActionHom_injective f f.SplittingField)

/-! ### 4. Dedekind's `mod p` Frobenius Lift and Zero-`Real` Abel–Ruffini on Quintics -/

section DedekindAndQuinticHelpers

private theorem separable_map_of_discr_ne_zero {R K : Type*} [CommRing R] [Nontrivial R]
    [Field K] (φ : R →+* K) {f : Polynomial R} (hf : f.Monic) (hdiscr : φ f.discr ≠ 0) :
    (f.map φ).Separable := by
  by_cases hdeg0 : f.natDegree = 0
  · rw [Polynomial.eq_one_of_monic_natDegree_zero hf hdeg0, Polynomial.map_one]
    exact Polynomial.separable_one
  · have hf_pos : 0 < f.degree := by
      rw [Polynomial.degree_eq_natDegree hf.ne_zero]
      exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero hdeg0)
    have hres_R := Polynomial.resultant_deriv hf_pos
    have hmap_res :
        Polynomial.resultant (f.map φ) (f.map φ).derivative f.natDegree (f.natDegree - 1) =
          (-1 : K) ^ (f.natDegree * (f.natDegree - 1) / 2) * φ f.discr := by
      rw [Polynomial.derivative_map, Polynomial.resultant_map_map, hres_R,
        hf.leadingCoeff, mul_one, map_mul, map_pow, map_neg, map_one]
    have hdeg_map : (f.map φ).natDegree = f.natDegree := hf.natDegree_map φ
    have hderiv_le : (f.map φ).derivative.natDegree ≤ f.natDegree - 1 := by
      rw [← hdeg_map]
      exact Polynomial.natDegree_derivative_le (f.map φ)
    have hres_eq :
        Polynomial.resultant (f.map φ) (f.map φ).derivative f.natDegree (f.natDegree - 1) =
          Polynomial.resultant (f.map φ) (f.map φ).derivative := by
      have hsplit : f.natDegree - 1 =
          (f.map φ).derivative.natDegree + (f.natDegree - 1 - (f.map φ).derivative.natDegree) := by
        omega
      conv_lhs => rw [hsplit]
      rw [Polynomial.resultant_add_right_deg _ _ _ _ _ le_rfl]
      have hcoeff : (f.map φ).coeff f.natDegree = 1 := by
        rw [← hdeg_map, ← Polynomial.leadingCoeff, (hf.map φ).leadingCoeff]
      rw [hcoeff, one_pow, one_mul, hdeg_map]
    have hunit : IsUnit (Polynomial.resultant (f.map φ) (f.map φ).derivative) := by
      refine IsUnit.mk0 _ ?_
      rw [← hres_eq, hmap_res]
      exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hdiscr
    exact (Polynomial.isUnit_resultant_iff_isCoprime (hf.map φ)).mp hunit

private theorem monic_eq_prod_X_sub_C_of_roots {K : Type*} [Field K] {f : Polynomial K}
    (hf : f.Monic) (_hsplit : f.Splits) (_hsep : f.Separable) {n : ℕ} (hdeg : f.natDegree = n)
    (α : Fin n → K) (hinj : Function.Injective α) (hroot : ∀ k : Fin n, f.eval (α k) = 0) :
    f = ∏ k : Fin n, (Polynomial.X - Polynomial.C (α k)) := by
  have hprod_mon : (∏ k : Fin n, (Polynomial.X - Polynomial.C (α k))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
  have hprod_deg : (∏ k : Fin n, (Polynomial.X - Polynomial.C (α k))).natDegree = n := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
  have hdvd : (∏ k : Fin n, (Polynomial.X - Polynomial.C (α k))) ∣ f := by
    refine Finset.prod_dvd_of_coprime ?_ fun k _ => Polynomial.dvd_iff_isRoot.mpr (hroot k)
    intro i _ j _ hne
    exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      (IsUnit.mk0 _ (sub_ne_zero.mpr fun h => hne (hinj h)))
  exact eq_of_monic_dvd_of_natDegree_eq hf hprod_mon (hdeg.trans hprod_deg.symm) hdvd

private theorem eval_pow_char_eq_eval_pow {p : ℕ} [Fact p.Prime] {κ : Type*} [Field κ]
    [CharP κ p] {P : Polynomial κ} (hP : P.map (frobenius κ p) = P) (x : κ) :
    P.eval (x ^ p) = (P.eval x) ^ p := by
  calc P.eval (x ^ p)
      = (P.map (frobenius κ p)).eval (frobenius κ p x) := by rw [hP, frobenius_def]
    _ = P.eval₂ (frobenius κ p) (frobenius κ p x) := Polynomial.eval_map _ _
    _ = frobenius κ p (P.eval x) := by
        exact (Polynomial.hom_eval₂ P (RingHom.id κ) (frobenius κ p) x).symm
    _ = (P.eval x) ^ p := rfl

private theorem exists_frob_cycle_on_block {p : ℕ} [Fact p.Prime] {κ : Type*} [Field κ]
    [CharP κ p] [Algebra (ZMod p) κ] {g : Polynomial (ZMod p)} (hg_mon : g.Monic)
    (hg_irr : Irreducible g) {n : ℕ} {α : Fin n → κ} (_hinj : Function.Injective α)
    {π : Equiv.Perm (Fin n)} (hfrob : ∀ k : Fin n, α (π k) = (α k) ^ p)
    {B : Finset (Fin n)} (hB : ∀ k : Fin n, k ∈ B ↔ Polynomial.aeval (α k) g = 0)
    (hB_card : B.card = g.natDegree) :
    (∀ k ∈ B, π k ∈ B) ∧
    (∃ k₀ ∈ B, ∀ k ∈ B, ∃ j < g.natDegree, (π ^ j) k₀ = k) := by
  have hp : p.Prime := Fact.out
  have hinv : ∀ k ∈ B, π k ∈ B := by
    intro k hk
    rw [hB] at hk ⊢
    rw [hfrob k]
    have hmap_frob : (g.map (algebraMap (ZMod p) κ)).map (frobenius κ p) =
        g.map (algebraMap (ZMod p) κ) := by
      rw [Polynomial.map_map]
      congr 1
      ext a
      simp only [RingHom.comp_apply, frobenius_def, ← map_pow, ZMod.pow_card]
    have hpow_g : Polynomial.aeval ((α k) ^ p) g = (Polynomial.aeval (α k) g) ^ p := by
      simpa only [Polynomial.aeval_def, ← Polynomial.eval_map] using
        eval_pow_char_eq_eval_pow hmap_frob (α k)
    rw [hpow_g, hk, zero_pow hp.ne_zero]
  have hd_pos : 1 ≤ g.natDegree := by
    by_contra h0
    have hd0 : g.natDegree = 0 := by omega
    exact hg_irr.not_isUnit (Polynomial.isUnit_iff_degree_eq_zero.mpr
      (by rw [Polynomial.degree_eq_natDegree hg_mon.ne_zero, hd0]; rfl))
  have hB_ne : B.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨k₀, hk₀⟩ := hB_ne
  refine ⟨hinv, k₀, hk₀, ?_⟩
  have hmin : minpoly (ZMod p) (α k₀) = g := by
    symm
    exact minpoly.eq_of_irreducible_of_monic hg_irr ((hB k₀).mp hk₀) hg_mon
  -- Orbit `{ (π ^ j) k₀ | j : ℕ }` inside `B` has period `e ≥ 1`; show `e = g.natDegree`:
  have horb_mem : ∀ j : ℕ, (π ^ j) k₀ ∈ B := by
    intro j
    induction j with
    | zero => simpa only [pow_zero, Equiv.Perm.coe_one, id_eq] using hk₀
    | succ j ih =>
      rw [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply]
      exact hinv _ ih
  have hfrob_pow : ∀ j : ℕ, α ((π ^ j) k₀) = (α k₀) ^ (p ^ j) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply, hfrob, ih, ← pow_mul, ← pow_succ]
  have hex_ret : ∃ e : ℕ, 1 ≤ e ∧ (π ^ e) k₀ = k₀ := by
    have hord : 0 < orderOf π := orderOf_pos_iff.mpr (isOfFinOrder_of_finite π)
    exact ⟨orderOf π, hord, by rw [pow_orderOf_eq_one, Equiv.Perm.coe_one, id_eq]⟩
  have : DecidablePred (fun e : ℕ => 1 ≤ e ∧ (π ^ e) k₀ = k₀) := Classical.decPred _
  set e := Nat.find hex_ret
  have he_spec : 1 ≤ e ∧ (π ^ e) k₀ = k₀ := Nat.find_spec hex_ret
  have he_min : ∀ m : ℕ, 1 ≤ m → m < e → (π ^ m) k₀ ≠ k₀ := fun m hm1 hmlt hEq =>
    Nat.find_min hex_ret hmlt ⟨hm1, hEq⟩
  have hinj_orb : ∀ i < e, ∀ j < e, (π ^ i) k₀ = (π ^ j) k₀ → i = j := by
    intro i hi j hj heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hdiff : (π ^ (j - i)) k₀ = k₀ := by
        apply (π ^ i).injective
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (le_of_lt hlt), heq]
      exact he_min (j - i) (by omega) (by omega) hdiff
    · have hdiff : (π ^ (i - j)) k₀ = k₀ := by
        apply (π ^ j).injective
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (le_of_lt hgt), heq.symm]
      exact he_min (i - j) (by omega) (by omega) hdiff
  -- `h := ∏ j < e, (X - C (α ((π ^ j) k₀)))` is Frobenius-invariant, hence lies in `(ZMod p)[X]`:
  let h : Polynomial κ := ∏ j ∈ Finset.range e, (Polynomial.X - Polynomial.C (α ((π ^ j) k₀)))
  have hh_frob : h.map (frobenius κ p) = h := by
    dsimp only [h]
    rw [Polynomial.map_prod]
    have hterm : ∀ j ∈ Finset.range e,
        (Polynomial.X - Polynomial.C (α ((π ^ j) k₀))).map (frobenius κ p) =
          Polynomial.X - Polynomial.C (α ((π ^ (j + 1)) k₀)) := fun j _ => by
      rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, frobenius_def,
        hfrob_pow j, hfrob_pow (j + 1), ← pow_mul, ← pow_succ]
    rw [Finset.prod_congr rfl hterm]
    have h1 := Finset.prod_range_succ'
      (fun j => Polynomial.X - Polynomial.C (α ((π ^ j) k₀))) e
    have h2 := Finset.prod_range_succ
      (fun j => Polynomial.X - Polynomial.C (α ((π ^ j) k₀))) e
    have h0e : (Polynomial.X - Polynomial.C (α ((π ^ e) k₀))) =
        Polynomial.X - Polynomial.C (α ((π ^ 0) k₀)) := by
      rw [he_spec.right, pow_zero, Equiv.Perm.coe_one, id_eq]
    rw [h0e] at h2
    exact mul_right_cancel₀ (Polynomial.X_sub_C_ne_zero _) (h1.symm.trans h2)
  have hfixed_mem : ∀ c : κ, c ^ p = c → c ∈ Set.range (algebraMap (ZMod p) κ) := by
    intro c hc
    have hpoly : (Polynomial.X ^ p - Polynomial.X : Polynomial κ) =
        ∏ j ∈ Finset.range p, (Polynomial.X - Polynomial.C (0 + (j : κ))) := by
      have h1 := artinSchreierPoly_eq_prod (K := κ) (p := p) (a := 0) (r := 0)
        (by simp [zero_pow hp.ne_zero])
      simpa only [artinSchreierPoly, map_zero, sub_zero] using h1
    have hrt : (∏ j ∈ Finset.range p, (Polynomial.X - Polynomial.C (0 + (j : κ)))).eval c = 0 := by
      rw [← hpoly, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, hc, sub_self]
    rw [Polynomial.eval_prod] at hrt
    obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp hrt
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_add,
      sub_eq_zero] at hj
    exact ⟨(j : ZMod p), by rw [hj]; simp⟩
  have hcoeff_mem : ∀ m : ℕ, h.coeff m ∈ Set.range (algebraMap (ZMod p) κ) := fun m => by
    apply hfixed_mem
    have h1 := congrArg (fun q : Polynomial κ => q.coeff m) hh_frob
    rw [Polynomial.coeff_map, frobenius_def] at h1
    exact h1
  let h0 : Polynomial (ZMod p) :=
    ∑ m ∈ Finset.range (h.natDegree + 1),
      Polynomial.C (hcoeff_mem m).choose * Polynomial.X ^ m
  have hh0_map : h0.map (algebraMap (ZMod p) κ) = h := by
    ext m
    dsimp only [h0]
    rw [Polynomial.map_sum, ← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.coeff_C_mul_X_pow]
    by_cases hm : m ≤ h.natDegree
    · rw [Finset.sum_eq_single m]
      · simp only [↓reduceIte]
        exact (hcoeff_mem m).choose_spec
      · intro i _ hne; simp [Ne.symm hne]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · rw [Finset.sum_eq_zero fun i hi => by
        have := Finset.mem_range.mp hi
        simp [show m ≠ i by omega]]
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
  have hh_deg : h.natDegree = e := by
    dsimp only [h]
    rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul,
      mul_one]
  have hh0_deg : h0.natDegree = e := by
    rw [← hh_deg, ← hh0_map, Polynomial.natDegree_map]
  have hh0_ne : h0 ≠ 0 := by
    intro hzero
    have hmon : h.Monic := Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
    rw [hzero, Polynomial.map_zero] at hh0_map
    exact hmon.ne_zero hh0_map.symm
  have hh0_root : Polynomial.aeval (α k₀) h0 = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hh0_map]
    dsimp only [h]
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_range.mpr he_spec.left) (by simp)
  have hg_dvd_h0 : g ∣ h0 := hmin ▸ minpoly.dvd (ZMod p) (α k₀) hh0_root
  have hd_le_e : g.natDegree ≤ e := by
    rw [← hh0_deg]
    exact Polynomial.natDegree_le_of_dvd hg_dvd_h0 hh0_ne
  let orbSet : Finset (Fin n) := (Finset.range e).image (fun j => (π ^ j) k₀)
  have horb_sub : orbSet ⊆ B := by
    intro k hk
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hk
    exact horb_mem j
  have horb_card : orbSet.card = e := by
    rw [Finset.card_image_of_injOn (fun i hi j hj heq =>
      hinj_orb i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) heq), Finset.card_range]
  have he_le_d : e ≤ g.natDegree := by
    rw [← horb_card, ← hB_card]
    exact Finset.card_le_card horb_sub
  have he_eq : e = g.natDegree := le_antisymm he_le_d hd_le_e
  have horb_eq : orbSet = B := Finset.eq_of_subset_of_card_le horb_sub (by omega)
  intro k hk
  rw [← horb_eq] at hk
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
  exact ⟨j, he_eq ▸ Finset.mem_range.mp hj, rfl⟩

private theorem perm_cycleType_of_partition_cycles {n r : ℕ} (π : Equiv.Perm (Fin n))
    (B : Fin r → Finset (Fin n)) (hcover : ∀ k : Fin n, ∃ i : Fin r, k ∈ B i)
    (hdisj : ∀ i j : Fin r, i ≠ j → Disjoint (B i) (B j))
    (hinv : ∀ i : Fin r, ∀ k ∈ B i, π k ∈ B i)
    (hcyc : ∀ i : Fin r, (B i).Nonempty →
      ∃ k₀ ∈ B i, ∀ k ∈ B i, ∃ j < (B i).card, (π ^ j) k₀ = k) :
    π.cycleType =
      ((((List.finRange r).map fun i => (B i).card).filter fun d => decide (2 ≤ d)) :
        Multiset ℕ) := by
  -- Define the disjoint restriction `c i : Equiv.Perm (Fin n)` of `π` to each block `B i`:
  have hinv_iff : ∀ (i : Fin r) (k : Fin n), π k ∈ B i ↔ k ∈ B i := by
    intro i k
    constructor
    · intro hpk
      obtain ⟨j, hkj⟩ := hcover k
      by_contra hki
      have hne : i ≠ j := fun h => hki (h ▸ hkj)
      exact Finset.disjoint_left.mp (hdisj i j hne) hpk (hinv j k hkj)
    · exact hinv i k
  have hinv_symm : ∀ (i : Fin r) (k : Fin n), π.symm k ∈ B i ↔ k ∈ B i := fun i k => by
    have := hinv_iff i (π.symm k)
    simpa only [Equiv.apply_symm_apply] using this.symm
  let c : Fin r → Equiv.Perm (Fin n) := fun i =>
    { toFun := fun k => if k ∈ B i then π k else k
      invFun := fun k => if k ∈ B i then π.symm k else k
      left_inv := fun k => by
        by_cases hk : k ∈ B i
        · simp [hk, hinv i k hk]
        · simp [hk]
      right_inv := fun k => by
        by_cases hk : k ∈ B i
        · simp [hk, (hinv_symm i k).mpr hk]
        · simp [hk] }
  have hc_disj : Pairwise fun i j : Fin r => Equiv.Perm.Disjoint (c i) (c j) := by
    intro i j hne k
    by_cases hki : k ∈ B i
    · right
      have hkj : k ∉ B j := Finset.disjoint_left.mp (hdisj i j hne) hki
      simp [c, hkj]
    · left
      simp [c, hki]
  have hcomm : Set.Pairwise (↑(Finset.univ : Finset (Fin r)) : Set (Fin r))
      fun i j => Commute (c i) (c j) :=
    fun i _ j _ hne => (hc_disj hne).commute
  have hprod_eq : Finset.univ.noncommProd c hcomm = π := by
    ext k
    obtain ⟨i₀, hki₀⟩ := hcover k
    have hrest : ∀ j ∈ (Finset.univ : Finset (Fin r)).erase i₀, c j k = k := fun j hj => by
      have hne : j ≠ i₀ := Finset.ne_of_mem_erase hj
      have hnot : k ∉ B j := Finset.disjoint_right.mp (hdisj j i₀ hne) hki₀
      simp [c, hnot]
    have hsplit : Finset.univ.noncommProd c hcomm =
        c i₀ * ((Finset.univ : Finset (Fin r)).erase i₀).noncommProd c
          (hcomm.mono fun _ _ => Finset.mem_univ _) := by
      have hins : insert i₀ ((Finset.univ : Finset (Fin r)).erase i₀) = Finset.univ :=
        Finset.insert_erase (Finset.mem_univ i₀)
      have h1 := Finset.noncommProd_insert_of_notMem ((Finset.univ : Finset (Fin r)).erase i₀) i₀ c
        (by simpa only [hins] using hcomm) (Finset.notMem_erase i₀ _)
      simpa only [hins] using h1
    rw [hsplit, Equiv.Perm.mul_apply]
    have hfix_rest :
        (((Finset.univ : Finset (Fin r)).erase i₀).noncommProd c
          (hcomm.mono fun _ _ => Finset.mem_univ _)) k = k := by
      have hind : ∀ (s : Finset (Fin r)) (hs : Set.Pairwise (s : Set (Fin r))
          fun a b => Commute (c a) (c b)), (∀ j ∈ s, c j k = k) →
          (s.noncommProd c hs) k = k := by
        intro s
        induction s using Finset.cons_induction with
        | empty => intro _ _; simp
        | cons a s hnot ih =>
          intro hs hfix
          rw [Finset.noncommProd_cons, Equiv.Perm.mul_apply,
            ih _ (fun j hj => hfix j (Finset.mem_cons_of_mem hj)),
            hfix a (Finset.mem_cons_self a s)]
      exact hind _ _ hrest
    rw [hfix_rest]
    simp [c, hki₀]
  have hct_each : ∀ i : Fin r,
      (c i).cycleType = if 2 ≤ (B i).card then {(B i).card} else 0 := by
    intro i
    split_ifs with h2
    · obtain ⟨k₀, hk₀, hreach⟩ := hcyc i (Finset.card_pos.mp (by omega))
      have hc_pow : ∀ j : ℕ, ∀ k ∈ B i, ((c i) ^ j) k = (π ^ j) k := by
        intro j
        induction j with
        | zero => intro _ _; simp
        | succ j ih =>
          intro k hk
          rw [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply, ih k hk,
            pow_succ', Equiv.Perm.coe_mul, Function.comp_apply]
          have hmem : (π ^ j) k ∈ B i := by
            clear ih
            induction j with
            | zero => simpa using hk
            | succ t iht =>
              rw [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply]
              exact hinv i _ iht
          simp [c, hmem]
      have hsupp : (c i).support = B i := by
        ext k
        rw [Equiv.Perm.mem_support]
        constructor
        · intro hne
          by_contra hnot
          exact hne (by simp [c, hnot])
        · -- If `c i k = k`, then `π k = k`; transitivity on `B i` forces `B i = {k}`,
          -- contradicting `2 ≤ (B i).card`:
          intro hk hfix
          have hπk : π k = k := by simpa [c, hk] using hfix
          have hπk_pow : ∀ j : ℕ, (π ^ j) k = k := fun j => by
            induction j with
            | zero => simp
            | succ j ih => rw [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply, ih, hπk]
          obtain ⟨j₀, _, hj₀⟩ := hreach k hk
          have hk₀_eq : k₀ = k := by
            obtain ⟨j₁, _, hj₁⟩ := hreach k₀ hk₀
            have h1 : (π ^ (j₀ + 1)) k₀ = k := by
              rw [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply, hj₀, hπk]
            have h2 : π k₀ = k₀ := by
              have hstep : (π ^ j₀) (π k₀) = (π ^ j₀) k₀ := by
                rw [← Equiv.Perm.mul_apply, ← pow_succ, pow_succ', Equiv.Perm.mul_apply, hj₀, hπk]
              exact (π ^ j₀).injective hstep
            have h3 : ∀ t : ℕ, (π ^ t) k₀ = k₀ := fun t => by
              induction t with
              | zero => simp
              | succ t iht => rw [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply, iht, h2]
            rw [h3 j₀] at hj₀
            exact hj₀
          have hsub : B i ⊆ {k} := by
            intro y hy
            obtain ⟨j, _, rfl⟩ := hreach y hy
            rw [hk₀_eq, hπk_pow j, Finset.mem_singleton]
          have := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton k)
          omega
      have hisCyc : (c i).IsCycle := by
        refine ⟨k₀, by rw [← Equiv.Perm.mem_support, hsupp]; exact hk₀, fun y hy => ?_⟩
        rw [← Equiv.Perm.mem_support, hsupp] at hy
        obtain ⟨j, _, rfl⟩ := hreach y hy
        exact ⟨(j : ℤ), by rw [zpow_natCast, hc_pow j k₀ hk₀]⟩
      rw [hisCyc.cycleType, hsupp]
    · have hci1 : c i = 1 := by
        refine Equiv.Perm.ext fun k => ?_
        by_cases hk : k ∈ B i
        · have hcard1 : (B i).card = 1 := by
            have : 1 ≤ (B i).card := Finset.card_pos.mpr ⟨k, hk⟩
            omega
          obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hcard1
          have hky : k = y := Finset.mem_singleton.mp (hy ▸ hk)
          have hπy : π k = y := Finset.mem_singleton.mp (hy ▸ hinv i k hk)
          subst hky
          simp [c, hk, hπy]
        · simp [c, hk]
      rw [hci1, Equiv.Perm.cycleType_one]
  rw [← hprod_eq, Equiv.Perm.Disjoint.cycleType_noncommProd
    (fun i _ j _ hne => hc_disj hne) hcomm]
  simp only [hct_each]
  have hsum_ms : ∀ l : List (Fin r),
      (l.map fun i => if 2 ≤ (B i).card then ({(B i).card} : Multiset ℕ) else 0).sum =
        (((l.map fun i => (B i).card).filter fun d => decide (2 ≤ d)) : Multiset ℕ) := by
    intro l
    induction l with
    | nil => simp
    | cons i l ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      by_cases h2 : 2 ≤ (B i).card
      · simp [h2]
      · simp [h2]
  have hfin_eq : (∑ i : Fin r, if 2 ≤ (B i).card then ({(B i).card} : Multiset ℕ) else 0) =
      ((List.finRange r).map fun i =>
        if 2 ≤ (B i).card then ({(B i).card} : Multiset ℕ) else 0).sum := by
    have hnd : (List.finRange r).Nodup := List.nodup_finRange r
    have hto : (List.finRange r).toFinset = (Finset.univ : Finset (Fin r)) := by
      ext x; simp
    rw [← hto, List.sum_toFinset _ hnd]
  rw [hfin_eq, hsum_ms]

private theorem monic_natDegree_one_eq {K : Type*} [Field K] {u : Polynomial K} (hu : u.Monic)
    (h1 : u.natDegree = 1) : u = Polynomial.X - Polynomial.C (-u.coeff 0) := by
  have hdeg : u.degree ≤ 1 := by rw [Polynomial.degree_eq_natDegree hu.ne_zero, h1]; exact le_rfl
  have hlin := Polynomial.eq_X_add_C_of_degree_le_one hdeg
  have hc1 : u.coeff 1 = 1 := by
    rw [show u.coeff 1 = u.leadingCoeff by rw [Polynomial.leadingCoeff, h1], hu.leadingCoeff]
  rw [hc1, map_one, one_mul] at hlin
  conv_lhs => rw [hlin]
  rw [map_neg, sub_neg_eq_add]

end DedekindAndQuinticHelpers

/-- **Dedekind–van der Waerden `mod p` Frobenius Cycle-Type Theorem:** if `f ∈ ℤ[X]` is monic and
unramified at prime `p` (`¬ (p : ℤ) ∣ f.discr`) and factors `mod p` into monic irreducibles
`g i`, then `Gal(f / ℚ)` contains an automorphism whose root-permutation cycle type equals the
multiset of degrees `≥ 2` of the factors `g i`. -/
theorem dedekind_mod_prime_cycleType (f : Polynomial ℤ) (hf : f.Monic) {p : ℕ} (hp : p.Prime)
    (hdisc : ¬ ((p : ℤ) ∣ f.discr)) {r : ℕ} (g : Fin r → Polynomial (ZMod p))
    (hg_monic : ∀ i : Fin r, (g i).Monic) (hg_irred : ∀ i : Fin r, Irreducible (g i))
    (hfac : f.map (Int.castRingHom (ZMod p)) = ∏ i : Fin r, g i) :
    let fQ : Polynomial ℚ := f.map (Int.castRingHom ℚ)
    let L := fQ.SplittingField
    (∃ α : Fin f.natDegree → L,
      Function.Injective α ∧ ∀ k : Fin f.natDegree, Polynomial.aeval (α k) f = 0) ∧
    ∀ α : Fin f.natDegree → L,
      Function.Injective α → (∀ k : Fin f.natDegree, Polynomial.aeval (α k) f = 0) →
      ∃ (σ : L ≃ₐ[ℚ] L) (π : Equiv.Perm (Fin f.natDegree)),
        (∀ k : Fin f.natDegree, σ (α k) = α (π k)) ∧
        π.cycleType =
          ((((List.finRange r).map fun i => (g i).natDegree).filter
            fun d => decide (2 ≤ d)) : Multiset ℕ) := by
  dsimp only
  have : Fact p.Prime := ⟨hp⟩
  set fQ : Polynomial ℚ := f.map (Int.castRingHom ℚ)
  set L := fQ.SplittingField
  have hdiscr_ne0 : f.discr ≠ 0 := fun h0 => hdisc (h0 ▸ dvd_zero _)
  have hdiscrQ : (Int.castRingHom ℚ) f.discr ≠ 0 := Int.cast_ne_zero.mpr hdiscr_ne0
  have hdiscrP : (Int.castRingHom (ZMod p)) f.discr ≠ 0 := fun h0 =>
    hdisc ((ZMod.intCast_zmod_eq_zero_iff_dvd f.discr p).mp
      (by simpa only [eq_intCast] using h0))
  have hfQ_sep : fQ.Separable := separable_map_of_discr_ne_zero (Int.castRingHom ℚ) hf hdiscrQ
  have hfp_sep : (f.map (Int.castRingHom (ZMod p))).Separable :=
    separable_map_of_discr_ne_zero (Int.castRingHom (ZMod p)) hf hdiscrP
  have hfQ_mon : fQ.Monic := hf.map _
  have hfQ_deg : fQ.natDegree = f.natDegree := hf.natDegree_map _
  have hsplitL : (fQ.map (algebraMap ℚ L)).Splits := Polynomial.SplittingField.splits fQ
  have hsepL : (fQ.map (algebraMap ℚ L)).Separable := hfQ_sep.map
  have hroots_card : (fQ.map (algebraMap ℚ L)).roots.card = f.natDegree := by
    rw [Polynomial.splits_iff_card_roots.mp hsplitL, Polynomial.natDegree_map, hfQ_deg]
  have hroots_nd : (fQ.map (algebraMap ℚ L)).roots.Nodup := Polynomial.nodup_roots hsepL
  have : DecidableEq L := Classical.decEq L
  have hfL_ne : fQ.map (algebraMap ℚ L) ≠ 0 := (hfQ_mon.map _).ne_zero
  -- Part 1: Existence of `f.natDegree` distinct roots of `f` in `L`:
  have hex_roots : ∃ α : Fin f.natDegree → L,
      Function.Injective α ∧ ∀ k : Fin f.natDegree, Polynomial.aeval (α k) f = 0 := by
    have hcard_fs : (fQ.map (algebraMap ℚ L)).roots.toFinset.card = f.natDegree := by
      rw [Multiset.toFinset_card_of_nodup hroots_nd, hroots_card]
    let e := (fQ.map (algebraMap ℚ L)).roots.toFinset.equivFinOfCardEq hcard_fs
    refine ⟨fun k => (e.symm k).val, fun k₁ k₂ heq => e.symm.injective (Subtype.ext heq),
      fun k => ?_⟩
    have hmem := Multiset.mem_toFinset.mp (e.symm k).property
    have hrt : (fQ.map (algebraMap ℚ L)).eval (e.symm k).val = 0 :=
      (Polynomial.mem_roots hfL_ne).mp hmem
    rw [Polynomial.aeval_def]
    have hmap : f.map (algebraMap ℤ L) = fQ.map (algebraMap ℚ L) := by
      rw [Polynomial.map_map]
      congr 1
    rw [← Polynomial.eval_map, hmap, hrt]
  refine ⟨hex_roots, ?_⟩
  -- Part 2: Given any enumeration `α` of the `f.natDegree` roots in `L`, construct Frobenius `σ`:
  intro α hα_inj hα_root
  by_cases hdeg0 : f.natDegree = 0
  · refine ⟨1, 1, fun k => by simp, ?_⟩
    rw [Equiv.Perm.cycleType_one]
    symm
    have hdeg_g : ∀ i : Fin r, (g i).natDegree = 0 := by
      have hsum : ∑ i : Fin r, (g i).natDegree = 0 := by
        rw [← Polynomial.natDegree_prod_of_monic _ _ (fun i _ => hg_monic i), ← hfac,
          hf.natDegree_map, hdeg0]
      exact fun i => Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)).trans_eq hsum)
    have hfilt : ((List.finRange r).map fun i => (g i).natDegree).filter (fun d => decide (2 ≤ d)) =
        [] := by
      rw [List.filter_eq_nil_iff]
      intro d hd
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hd
      rw [hdeg_g i]; decide
    rw [hfilt]; rfl
  · -- Degree ≥ 1: van der Waerden Frobenius lift in `A = ℤ[α_0, …, α_{n-1}]`:
    have : IsGalois ℚ L := IsGalois.of_separable_splitting_field hfQ_sep
    have hmap_L : f.map (algebraMap ℤ L) = fQ.map (algebraMap ℚ L) := by
      rw [Polynomial.map_map]; congr 1
    have hα_evalL : ∀ k : Fin f.natDegree, (fQ.map (algebraMap ℚ L)).eval (α k) = 0 := fun k => by
      have h1 := hα_root k
      rw [Polynomial.aeval_def, ← Polynomial.eval_map, hmap_L] at h1
      exact h1
    have hfac_L : fQ.map (algebraMap ℚ L) =
        ∏ k : Fin f.natDegree, (Polynomial.X - Polynomial.C (α k)) :=
      monic_eq_prod_X_sub_C_of_roots (hfQ_mon.map _) hsplitL hsepL
        (by rw [Polynomial.natDegree_map, hfQ_deg]) α hα_inj hα_evalL
    let A : Subring L := Subring.closure (Set.range α)
    have hA_int : ∀ x : A, IsIntegral ℤ x.val := fun x => by
      refine Subring.closure_induction (fun y hy => ?_) isIntegral_zero isIntegral_one
        (fun _ _ _ _ ih1 ih2 => ih1.add ih2) (fun _ _ ih => ih.neg)
        (fun _ _ _ _ ih1 ih2 => ih1.mul ih2) x.property
      obtain ⟨k, rfl⟩ := hy
      exact ⟨f, hf, hα_root k⟩
    have hA_cap_Q : ∀ q : ℚ, (algebraMap ℚ L q) ∈ A → ∃ z : ℤ, (z : ℚ) = q := by
      intro q hqA
      have hintL : IsIntegral ℤ (algebraMap ℚ L q) := hA_int ⟨algebraMap ℚ L q, hqA⟩
      obtain ⟨P, hP_mon, hP_root⟩ := hintL
      have hP_Q : Polynomial.aeval q P = 0 := by
        apply (algebraMap ℚ L).injective
        rw [map_zero, ← Polynomial.aeval_algebraMap_apply]
        exact hP_root
      exact IsIntegrallyClosed.isIntegral_iff.mp ⟨P, hP_mon, hP_Q⟩
    have hp_not_unit : ¬ IsUnit ((p : ℤ) : A) := by
      intro hu
      obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hu
      have hvL : (p : L) * v.val = 1 := by
        have := congrArg Subtype.val hv
        simpa only [Subring.coe_mul, Subring.coe_one, Int.cast_natCast, Subring.coe_natCast]
          using this
      have hveq : v.val = algebraMap ℚ L ((p : ℚ)⁻¹) := by
        rw [map_inv₀, map_natCast]
        exact eq_inv_of_mul_eq_one_right hvL
      obtain ⟨z, hz⟩ := hA_cap_Q (p : ℚ)⁻¹ (hveq ▸ v.property)
      have hzmul : (z : ℚ) * (p : ℚ) = 1 := by
        rw [hz, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero)]
      have hz_int : z * (p : ℤ) = 1 := by exact_mod_cast hzmul
      have hdvd1 : (p : ℤ) ∣ 1 := ⟨z, by linarith⟩
      have := Int.le_of_dvd (by decide) hdvd1
      have := hp.two_le
      omega
    have hspan_ne_top : Ideal.span {((p : ℤ) : A)} ≠ ⊤ := by
      intro htop
      rw [Ideal.span_singleton_eq_top] at htop
      exact hp_not_unit htop
    obtain ⟨𝔪, h𝔪_max, hp_le⟩ := Ideal.exists_le_maximal _ hspan_ne_top
    have hp_mem : ((p : ℤ) : A) ∈ 𝔪 := hp_le (Ideal.subset_span rfl)
    let κ := A ⧸ 𝔪
    let : Field κ := Ideal.Quotient.field 𝔪
    let πA : A →+* κ := Ideal.Quotient.mk 𝔪
    have hp_zero : (p : κ) = 0 := by
      have h1 : πA ((p : ℤ) : A) = 0 := (Ideal.Quotient.eq_zero_iff_mem).mpr hp_mem
      simpa only [Int.cast_natCast, map_natCast] using h1
    have : CharP κ p := by
      refine ⟨fun n => ⟨fun hn => ?_, fun ⟨k, hk⟩ => by
        rw [hk, Nat.cast_mul, hp_zero, zero_mul]⟩⟩
      by_contra hnd
      have hcop : Nat.Coprime p n := hp.coprime_iff_not_dvd.mpr hnd
      have hbez : (Nat.gcdA p n) * (p : ℤ) + (Nat.gcdB p n) * (n : ℤ) = 1 := by
        have h := Nat.gcd_eq_gcd_ab p n
        rw [hcop] at h; push_cast at h; linarith
      have h10 : (1 : κ) = 0 := by
        have hz := congrArg (Int.castRingHom κ) hbez
        simp only [map_add, map_mul, map_one, eq_intCast, Int.cast_natCast, hp_zero, hn,
          mul_zero, add_zero] at hz
        exact hz.symm
      exact one_ne_zero h10
    let : Algebra (ZMod p) κ := ZMod.algebra κ p
    let αA : Fin f.natDegree → A := fun k => ⟨α k, Subring.subset_closure ⟨k, rfl⟩⟩
    let αbar : Fin f.natDegree → κ := fun k => πA (αA k)
    have hκ_gen : Algebra.adjoin (ZMod p) (Set.range αbar) = ⊤ := by
      rw [eq_top_iff]
      intro x _
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      change πA a ∈ Algebra.adjoin (ZMod p) (Set.range αbar)
      have hmemA : ∀ y : L, y ∈ A →
          ∀ hy : y ∈ A, πA ⟨y, hy⟩ ∈ Algebra.adjoin (ZMod p) (Set.range αbar) := by
        intro y hy
        refine Subring.closure_induction (fun z hz => ?_)
          (fun _ => by change πA 0 ∈ _; rw [map_zero]; exact zero_mem _)
          (fun _ => by change πA 1 ∈ _; rw [map_one]; exact one_mem _)
          (fun z₁ z₂ hz₁ hz₂ ih1 ih2 _ => by
            change πA (⟨z₁, hz₁⟩ + ⟨z₂, hz₂⟩) ∈ _
            rw [map_add]; exact add_mem (ih1 hz₁) (ih2 hz₂))
          (fun z hz ih _ => by
            change πA (-⟨z, hz⟩) ∈ _
            rw [map_neg]; exact neg_mem (ih hz))
          (fun z₁ z₂ hz₁ hz₂ ih1 ih2 _ => by
            change πA (⟨z₁, hz₁⟩ * ⟨z₂, hz₂⟩) ∈ _
            rw [map_mul]; exact mul_mem (ih1 hz₁) (ih2 hz₂)) hy
        intro hzA
        obtain ⟨k, rfl⟩ := hz
        exact Algebra.subset_adjoin ⟨k, rfl⟩
      exact hmemA a.val a.property a.property
    have hκ_int : ∀ y ∈ Set.range αbar, IsIntegral (ZMod p) y := by
      rintro _ ⟨k, rfl⟩
      refine ⟨f.map (Int.castRingHom (ZMod p)), hf.map _, ?_⟩
      change Polynomial.eval₂ (algebraMap (ZMod p) κ) (αbar k)
        (f.map (Int.castRingHom (ZMod p))) = 0
      rw [Polynomial.eval₂_map]
      have hcomp : (algebraMap (ZMod p) κ).comp (Int.castRingHom (ZMod p)) =
          πA.comp (Int.castRingHom A) := RingHom.ext_int _ _
      rw [hcomp, ← Polynomial.hom_eval₂]
      have hrootA : Polynomial.eval₂ (Int.castRingHom A) (αA k) f = 0 := by
        apply Subtype.ext
        have hcomp2 : A.subtype.comp (Int.castRingHom A) = algebraMap ℤ L := RingHom.ext_int _ _
        have h1 : A.subtype (Polynomial.eval₂ (Int.castRingHom A) (αA k) f) =
            Polynomial.eval₂ (algebraMap ℤ L) (α k) f := by
          rw [Polynomial.hom_eval₂, hcomp2]; rfl
        rw [Subring.coe_zero]
        exact h1.trans (hα_root k)
      rw [hrootA, map_zero]
    have : Module.Finite (ZMod p) κ := by
      have hfin_adj : Module.Finite (ZMod p) (Algebra.adjoin (ZMod p) (Set.range αbar)) :=
        Algebra.finite_adjoin_of_finite_of_isIntegral (Set.finite_range αbar) hκ_int
      exact Module.Finite.equiv (Subalgebra.equivOfEq _ _ hκ_gen |>.trans Subalgebra.topEquiv
        |>.toLinearEquiv)
    have : Finite κ := Module.finite_of_finite (ZMod p)
    have hfac_A : f.map (Int.castRingHom A) =
        ∏ k : Fin f.natDegree, (Polynomial.X - Polynomial.C (αA k)) := by
      apply Polynomial.map_injective A.subtype Subtype.val_injective
      rw [Polynomial.map_map, Polynomial.map_prod]
      have hcomp : A.subtype.comp (Int.castRingHom A) = algebraMap ℤ L := RingHom.ext_int _ _
      rw [hcomp, hmap_L, hfac_L]
      refine Finset.prod_congr rfl fun k _ => by simp [αA]
    have hfac_κ : (f.map (Int.castRingHom (ZMod p))).map (algebraMap (ZMod p) κ) =
        ∏ k : Fin f.natDegree, (Polynomial.X - Polynomial.C (αbar k)) := by
      have hcomp : (algebraMap (ZMod p) κ).comp (Int.castRingHom (ZMod p)) =
          πA.comp (Int.castRingHom A) := RingHom.ext_int _ _
      rw [Polynomial.map_map, hcomp, ← Polynomial.map_map, hfac_A, Polynomial.map_prod]
      refine Finset.prod_congr rfl fun k _ => by simp [αbar]
    let : DecidableEq κ := Classical.decEq κ
    have hαbar_inj : Function.Injective αbar := by
      have hsep_κ : ((f.map (Int.castRingHom (ZMod p))).map (algebraMap (ZMod p) κ)).Separable :=
        hfp_sep.map
      rw [hfac_κ] at hsep_κ
      have hnd := Polynomial.nodup_roots hsep_κ
      have hprod_ne : (∏ k : Fin f.natDegree, (Polynomial.X - Polynomial.C (αbar k))) ≠ 0 :=
        (Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _).ne_zero
      have hroots_eq :
          (∏ k : Fin f.natDegree, (Polynomial.X - Polynomial.C (αbar k))).roots =
            (Finset.univ : Finset (Fin f.natDegree)).val.map αbar := by
        rw [Polynomial.roots_prod (f := fun k => Polynomial.X - Polynomial.C (αbar k))
          (s := Finset.univ) hprod_ne]
        have hbind : (Finset.univ : Finset (Fin f.natDegree)).val.bind
            (fun k => (Polynomial.X - Polynomial.C (αbar k)).roots) =
            (Finset.univ : Finset (Fin f.natDegree)).val.map αbar := by
          simp [Polynomial.roots_X_sub_C]
        exact hbind
      rw [hroots_eq] at hnd
      have hinj_on := (Multiset.nodup_map_iff_inj_on (Finset.nodup _)).mp hnd
      intro k₁ k₂ heq
      exact hinj_on k₁ (Finset.mem_univ k₁) k₂ (Finset.mem_univ k₂) heq
    have hperm_ex :
        ∀ (σ : L ≃ₐ[ℚ] L) (k : Fin f.natDegree), ∃ j : Fin f.natDegree, σ (α k) = α j := by
      intro σ k
      have hrt : (fQ.map (algebraMap ℚ L)).eval (σ (α k)) = 0 := by
        have h1 : σ (Polynomial.aeval (α k) fQ) = 0 := by
          rw [Polynomial.aeval_def, ← Polynomial.eval_map, hα_evalL k, map_zero]
        have h2 : Polynomial.aeval (σ (α k)) fQ = 0 := by
          simpa only [Polynomial.aeval_algHom_apply] using h1
        rwa [Polynomial.aeval_def, ← Polynomial.eval_map] at h2
      rw [hfac_L, Polynomial.eval_prod] at hrt
      obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp hrt
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hj
      exact ⟨j, hj⟩
    let πFun : (L ≃ₐ[ℚ] L) → Fin f.natDegree → Fin f.natDegree :=
      fun σ k => (hperm_ex σ k).choose
    have hπFun_spec : ∀ (σ : L ≃ₐ[ℚ] L) (k : Fin f.natDegree), σ (α k) = α (πFun σ k) :=
      fun σ k => (hperm_ex σ k).choose_spec
    let πOf : (L ≃ₐ[ℚ] L) → Equiv.Perm (Fin f.natDegree) := fun σ =>
      { toFun := πFun σ
        invFun := πFun σ⁻¹
        left_inv := fun k => hα_inj (by
          rw [← hπFun_spec, ← hπFun_spec, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply])
        right_inv := fun k => hα_inj (by
          rw [← hπFun_spec, ← hπFun_spec, ← AlgEquiv.mul_apply, mul_inv_cancel,
            AlgEquiv.one_apply]) }
    have hσ_mem_A : ∀ (σ : L ≃ₐ[ℚ] L) (x : A), σ x.val ∈ A := fun σ x => by
      refine Subring.closure_induction (fun y hy => ?_)
        (by rw [map_zero]; exact zero_mem A) (by rw [map_one]; exact one_mem A)
        (fun _ _ _ _ ih1 ih2 => by rw [map_add]; exact add_mem ih1 ih2)
        (fun _ _ ih => by rw [map_neg]; exact neg_mem ih)
        (fun _ _ _ _ ih1 ih2 => by rw [map_mul]; exact mul_mem ih1 ih2) x.property
      obtain ⟨k, rfl⟩ := hy
      rw [hπFun_spec σ k]
      exact Subring.subset_closure ⟨πFun σ k, rfl⟩
    let σA : (L ≃ₐ[ℚ] L) → (A ≃+* A) := fun σ =>
      { toFun := fun x => ⟨σ x.val, hσ_mem_A σ x⟩
        invFun := fun x => ⟨σ⁻¹ x.val, hσ_mem_A σ⁻¹ x⟩
        left_inv := fun x => Subtype.ext (by
          change σ⁻¹ (σ x.val) = x.val
          rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply])
        right_inv := fun x => Subtype.ext (by
          change σ (σ⁻¹ x.val) = x.val
          rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply])
        map_mul' := fun x y => Subtype.ext (map_mul σ x.val y.val)
        map_add' := fun x y => Subtype.ext (map_add σ x.val y.val) }
    have : Fintype (L ≃ₐ[ℚ] L) := Fintype.ofFinite _
    have : DecidableEq (Ideal A) := Classical.decEq (Ideal A)
    let orbIdeal : Finset (Ideal A) :=
      Finset.univ.image fun σ : L ≃ₐ[ℚ] L => Ideal.map (σA σ).toRingHom 𝔪
    let Sother : Finset (Ideal A) := orbIdeal.erase 𝔪
    have hsep_ex : ∀ 𝔫 ∈ Sother, ∃ v : A, v ∈ 𝔫 ∧ 1 - v ∈ 𝔪 := by
      intro 𝔫 h𝔫
      have hne : 𝔫 ≠ 𝔪 := Finset.ne_of_mem_erase h𝔫
      obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase h𝔫)
      have hmax_𝔫 : (Ideal.map (σA σ).toRingHom 𝔪).IsMaximal :=
        Ideal.map_isMaximal_of_equiv (σA σ)
      have hsup : 𝔪 ⊔ Ideal.map (σA σ).toRingHom 𝔪 = ⊤ := by
        by_contra hnt
        have heq := h𝔪_max.eq_of_le hnt le_sup_left
        have hle : Ideal.map (σA σ).toRingHom 𝔪 ≤ 𝔪 := le_sup_right.trans heq.symm.le
        exact hne (hmax_𝔫.eq_of_le h𝔪_max.ne_top hle)
      have h1mem : (1 : A) ∈ 𝔪 ⊔ Ideal.map (σA σ).toRingHom 𝔪 := hsup ▸ Submodule.mem_top
      obtain ⟨m, hm, v, hv, hmv⟩ := Submodule.mem_sup.mp h1mem
      refine ⟨v, hv, ?_⟩
      have : 1 - v = m := by linear_combination -hmv
      rw [this]; exact hm
    have : Finite κˣ := Finite.of_injective Units.val Units.val_injective
    obtain ⟨θu, hθu⟩ := (inferInstance : IsCyclic κˣ)
    obtain ⟨θ, hθ⟩ := Ideal.Quotient.mk_surjective θu.val
    let y : A := θ * ∏ 𝔫 ∈ Sother.attach, (hsep_ex 𝔫.val 𝔫.property).choose
    have hπy : πA y = θu.val := by
      dsimp only [y]
      rw [map_mul, map_prod]
      have h1 : ∀ 𝔫 ∈ Sother.attach, πA (hsep_ex 𝔫.val 𝔫.property).choose = 1 := fun 𝔫 _ => by
        have hm := (hsep_ex 𝔫.val 𝔫.property).choose_spec.right
        have h0 : πA (1 - (hsep_ex 𝔫.val 𝔫.property).choose) = 0 :=
          (Ideal.Quotient.eq_zero_iff_mem).mpr hm
        rw [map_sub, map_one, sub_eq_zero] at h0
        exact h0.symm
      rw [Finset.prod_congr rfl h1, Finset.prod_const_one, mul_one]
      exact hθ
    have hy_in_other : ∀ 𝔫 ∈ Sother, y ∈ 𝔫 := by
      intro 𝔫 h𝔫
      dsimp only [y]
      have hdvd : (hsep_ex 𝔫 h𝔫).choose ∣
          ∏ x ∈ Sother.attach, (hsep_ex x.val x.property).choose :=
        Finset.dvd_prod_of_mem _ (Finset.mem_attach Sother ⟨𝔫, h𝔫⟩)
      obtain ⟨t, ht⟩ := hdvd
      rw [ht, ← mul_assoc, mul_comm θ, mul_assoc]
      exact Ideal.mul_mem_right _ 𝔫 (hsep_ex 𝔫 h𝔫).choose_spec.left
    let QL : Polynomial L := ∏ σ : L ≃ₐ[ℚ] L, (Polynomial.X - Polynomial.C (σ y.val))
    let QA : Polynomial A := ∏ σ : L ≃ₐ[ℚ] L, (Polynomial.X - Polynomial.C (σA σ y))
    have hQA_map : QA.map A.subtype = QL := by
      dsimp only [QA, QL]
      rw [Polynomial.map_prod]
      refine Finset.prod_congr rfl fun σ _ => by simp [σA]
    have hQL_fix : ∀ τ : L ≃ₐ[ℚ] L, QL.map τ.toRingHom = QL := fun τ => by
      dsimp only [QL]
      rw [Polynomial.map_prod]
      have hterm : ∀ σ : L ≃ₐ[ℚ] L,
          (Polynomial.X - Polynomial.C (σ y.val)).map τ.toRingHom =
            Polynomial.X - Polynomial.C ((τ * σ) y.val) := fun σ => by
        simp [AlgEquiv.mul_apply]
      rw [Finset.prod_congr rfl fun σ _ => hterm σ]
      exact Fintype.prod_equiv (Equiv.mulLeft τ) _ _ fun _ => rfl
    have hQ_int : ∀ m : ℕ, ∃ z : ℤ, (z : A) = QA.coeff m := fun m => by
      have hfix_c : ∀ τ : L ≃ₐ[ℚ] L, τ (QL.coeff m) = QL.coeff m := fun τ => by
        have h1 := congrArg (fun P : Polynomial L => P.coeff m) (hQL_fix τ)
        rw [Polynomial.coeff_map] at h1
        exact h1
      obtain ⟨q, hq⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ) (E := L)
        (QL.coeff m)).mpr hfix_c
      have hq_inA : algebraMap ℚ L q ∈ A := by
        rw [hq, ← hQA_map, Polynomial.coeff_map]
        exact (QA.coeff m).property
      obtain ⟨z, hz⟩ := hA_cap_Q q hq_inA
      refine ⟨z, Subtype.ext ?_⟩
      have h1 : (QA.coeff m).val = QL.coeff m := by rw [← hQA_map, Polynomial.coeff_map]; rfl
      rw [h1, ← hq, ← hz]
      simp
    let QZ : Polynomial ℤ :=
      ∑ m ∈ Finset.range (QA.natDegree + 1), Polynomial.C (hQ_int m).choose * Polynomial.X ^ m
    have hQZ_map : QZ.map (Int.castRingHom A) = QA := by
      apply AddMonoidAlgebra.coeff_injective
      refine Finsupp.ext fun m => ?_
      dsimp only [QZ]
      rw [Polynomial.map_sum, ← Polynomial.lcoeff_apply, map_sum]
      simp only [Polynomial.lcoeff_apply, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.coeff_C_mul_X_pow]
      by_cases hm : m ≤ QA.natDegree
      · rw [Finset.sum_eq_single m]
        · simp only [↓reduceIte, eq_intCast]
          exact (hQ_int m).choose_spec
        · intro i _ hne; simp [Ne.symm hne]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · rw [Finset.sum_eq_zero fun i hi => by
          have hi' := Finset.mem_range.mp hi
          simp [show m ≠ i by omega]]
        exact (Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge hm)).symm
    have hQZ_root_y : Polynomial.eval y QA = 0 := by
      dsimp only [QA]
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ (1 : L ≃ₐ[ℚ] L)) (by simp [σA])
    have hQZ_root_θ : Polynomial.eval θu.val (QA.map πA) = 0 := by
      rw [← hπy, Polynomial.eval_map]
      have hhom : Polynomial.eval₂ πA (πA y) QA = πA (Polynomial.eval y QA) :=
        (Polynomial.hom_eval₂ QA (RingHom.id A) πA y).symm
      rw [hhom, hQZ_root_y, map_zero]
    have hQZ_root_θp : Polynomial.eval (θu.val ^ p) (QA.map πA) = 0 := by
      have hmap_frob : (QA.map πA).map (frobenius κ p) = QA.map πA := by
        rw [← hQZ_map, Polynomial.map_map, Polynomial.map_map, Polynomial.map_map]
        congr 1
        exact RingHom.ext_int _ _
      rw [eval_pow_char_eq_eval_pow hmap_frob θu.val, hQZ_root_θ, zero_pow hp.ne_zero]
    have hprod_eval : (∏ σ : L ≃ₐ[ℚ] L, (θu.val ^ p - πA (σA σ y))) = 0 := by
      dsimp only [QA] at hQZ_root_θp
      rw [Polynomial.map_prod, Polynomial.eval_prod] at hQZ_root_θp
      simpa only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C] using hQZ_root_θp
    obtain ⟨σ, _, hσ_eq⟩ := Finset.prod_eq_zero_iff.mp hprod_eval
    have hπ_σy : πA (σA σ y) = θu.val ^ p := (sub_eq_zero.mp hσ_eq).symm
    have hσ_pres : ∀ a ∈ 𝔪, σA σ a ∈ 𝔪 := by
      have hmap_in : ∀ z : A, z ∈ Ideal.map (σA σ⁻¹).toRingHom 𝔪 → σA σ z ∈ 𝔪 := by
        intro z hz
        obtain ⟨m, hm, hmz⟩ := (Ideal.mem_map_iff_of_surjective (σA σ⁻¹).toRingHom
          (σA σ⁻¹).surjective).mp hz
        have heq : σA σ z = m := by
          rw [← hmz]
          apply Subtype.ext
          change σ (σ⁻¹ m.val) = m.val
          rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
        rw [heq]; exact hm
      have hinv_eq : Ideal.map (σA σ⁻¹).toRingHom 𝔪 = 𝔪 := by
        by_contra hne
        have hmem_S : Ideal.map (σA σ⁻¹).toRingHom 𝔪 ∈ Sother :=
          Finset.mem_erase.mpr ⟨hne, Finset.mem_image.mpr ⟨σ⁻¹, Finset.mem_univ _, rfl⟩⟩
        have hσy_in : σA σ y ∈ 𝔪 := hmap_in y (hy_in_other _ hmem_S)
        have h0 : πA (σA σ y) = 0 := (Ideal.Quotient.eq_zero_iff_mem).mpr hσy_in
        rw [hπ_σy] at h0
        exact pow_ne_zero p θu.ne_zero h0
      intro a ha
      exact hmap_in a (hinv_eq.symm ▸ ha)
    let σbar : κ →+* κ :=
      Ideal.Quotient.lift 𝔪 (πA.comp (σA σ).toRingHom)
        (fun a ha => (Ideal.Quotient.eq_zero_iff_mem).mpr (hσ_pres a ha))
    have hσbar_π : ∀ a : A, σbar (πA a) = πA (σA σ a) := fun _ => rfl
    have hσbar_θ : σbar θu.val = θu.val ^ p := by
      conv_lhs => rw [← hπy]
      rw [hσbar_π, hπ_σy]
    have hσbar_frob : ∀ x : κ, σbar x = x ^ p := by
      intro x
      by_cases hx0 : x = 0
      · rw [hx0, map_zero, zero_pow hp.ne_zero]
      · let xu : κˣ := Units.mk0 x hx0
        obtain ⟨k, hk⟩ := mem_powers_iff_mem_zpowers.mpr (hθu xu)
        have hxk : x = θu.val ^ k := by
          have := congrArg Units.val hk
          simpa only [xu, Units.val_mk0, Units.val_pow_eq_pow_val] using this.symm
        rw [hxk, map_pow, hσbar_θ, ← pow_mul, mul_comm p k, pow_mul]
    have hfrob_π : ∀ k : Fin f.natDegree, αbar (πOf σ k) = (αbar k) ^ p := fun k => by
      have h1 : σA σ (αA k) = αA (πOf σ k) := Subtype.ext (hπFun_spec σ k)
      rw [← hσbar_frob (αbar k)]
      change πA (αA (πOf σ k)) = σbar (πA (αA k))
      rw [hσbar_π, h1]
    -- Partition `Fin f.natDegree` by the monic irreducible factors `g i`:
    have : DecidableEq κ := Classical.decEq κ
    let B : Fin r → Finset (Fin f.natDegree) :=
      fun i => Finset.univ.filter fun k => Polynomial.aeval (αbar k) (g i) = 0
    have hfac_gκ : ∏ i : Fin r, (g i).map (algebraMap (ZMod p) κ) =
        ∏ k : Fin f.natDegree, (Polynomial.X - Polynomial.C (αbar k)) := by
      rw [← Polynomial.map_prod, ← hfac, hfac_κ]
    have hcover : ∀ k : Fin f.natDegree, ∃ i : Fin r, k ∈ B i := by
      intro k
      have hrt : (∏ i : Fin r, (g i).map (algebraMap (ZMod p) κ)).eval (αbar k) = 0 := by
        rw [hfac_gκ, Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp)
      rw [Polynomial.eval_prod] at hrt
      obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hrt
      refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ k, ?_⟩⟩
      rwa [Polynomial.aeval_def, ← Polynomial.eval_map]
    have hdisj : ∀ i j : Fin r, i ≠ j → Disjoint (B i) (B j) := by
      intro i j hne
      rw [Finset.disjoint_left]
      intro k hki hkj
      have hri : ((g i).map (algebraMap (ZMod p) κ)).IsRoot (αbar k) := by
        rw [Polynomial.IsRoot, Polynomial.eval_map]
        exact (Finset.mem_filter.mp hki).right
      have hrj : ((g j).map (algebraMap (ZMod p) κ)).IsRoot (αbar k) := by
        rw [Polynomial.IsRoot, Polynomial.eval_map]
        exact (Finset.mem_filter.mp hkj).right
      have hsq : (Polynomial.X - Polynomial.C (αbar k)) ^ 2 ∣
          (f.map (Int.castRingHom (ZMod p))).map (algebraMap (ZMod p) κ) := by
        rw [hfac, Polynomial.map_prod, sq]
        have hpair : (g i).map (algebraMap (ZMod p) κ) * (g j).map (algebraMap (ZMod p) κ) ∣
            ∏ t : Fin r, (g t).map (algebraMap (ZMod p) κ) := by
          have hsub : ({i, j} : Finset (Fin r)) ⊆ Finset.univ := Finset.subset_univ _
          have := Finset.prod_dvd_prod_of_subset {i, j} Finset.univ
            (fun t => (g t).map (algebraMap (ZMod p) κ)) hsub
          rwa [Finset.prod_pair hne] at this
        exact (mul_dvd_mul (Polynomial.dvd_iff_isRoot.mpr hri)
          (Polynomial.dvd_iff_isRoot.mpr hrj)).trans hpair
      have hsep_κ : ((f.map (Int.castRingHom (ZMod p))).map (algebraMap (ZMod p) κ)).Separable :=
        hfp_sep.map
      exact Polynomial.not_isUnit_X_sub_C (αbar k)
        (hsep_κ.squarefree _ (by simpa only [sq] using hsq))
    have hB_card : ∀ i : Fin r, (B i).card = (g i).natDegree := by
      have hle : ∀ i : Fin r, (B i).card ≤ (g i).natDegree := fun i => by
        have hgi_ne : (g i).map (algebraMap (ZMod p) κ) ≠ 0 := ((hg_monic i).map _).ne_zero
        calc (B i).card = ((B i).image αbar).card :=
              (Finset.card_image_of_injective (B i) hαbar_inj).symm
          _ ≤ ((g i).map (algebraMap (ZMod p) κ)).roots.toFinset.card := by
              refine Finset.card_le_card fun x hx => ?_
              obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
              rw [Multiset.mem_toFinset, Polynomial.mem_roots hgi_ne, Polynomial.IsRoot,
                Polynomial.eval_map]
              exact (Finset.mem_filter.mp hk).right
          _ ≤ ((g i).map (algebraMap (ZMod p) κ)).roots.card := Multiset.toFinset_card_le _
          _ ≤ ((g i).map (algebraMap (ZMod p) κ)).natDegree := Polynomial.card_roots' _
          _ = (g i).natDegree := Polynomial.natDegree_map _
      have hsum_eq : ∑ i : Fin r, (B i).card = ∑ i : Fin r, (g i).natDegree := by
        have hbi : (Finset.univ : Finset (Fin r)).biUnion B = Finset.univ := by
          ext k; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
          exact hcover k
        have hsumB : ∑ i : Fin r, (B i).card = f.natDegree := by
          rw [← Finset.card_biUnion (fun i _ j _ hne => hdisj i j hne), hbi, Finset.card_univ,
            Fintype.card_fin]
        have hsumG : ∑ i : Fin r, (g i).natDegree = f.natDegree := by
          rw [← Polynomial.natDegree_prod_of_monic _ _ (fun i _ => hg_monic i), ← hfac,
            hf.natDegree_map]
        rw [hsumB, hsumG]
      intro i
      by_contra hne
      have hlt : (B i).card < (g i).natDegree := lt_of_le_of_ne (hle i) hne
      have hsum_lt : ∑ j : Fin r, (B j).card < ∑ j : Fin r, (g j).natDegree :=
        Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ i, hlt⟩
      omega
    have hblocks : ∀ i : Fin r,
        (∀ k ∈ B i, πOf σ k ∈ B i) ∧
        (∃ k₀ ∈ B i, ∀ k ∈ B i, ∃ j < (g i).natDegree, (πOf σ ^ j) k₀ = k) := fun i =>
      exists_frob_cycle_on_block (hg_monic i) (hg_irred i) hαbar_inj hfrob_π
        (fun k => by simp [B]) (hB_card i)
    refine ⟨σ, πOf σ, fun k => hπFun_spec σ k, ?_⟩
    have hct := perm_cycleType_of_partition_cycles (πOf σ) B hcover hdisj
      (fun i => (hblocks i).left)
      (fun i _ => by rw [hB_card i]; exact (hblocks i).right)
    rw [hct]
    congr 2
    exact List.map_congr_left fun i _ => hB_card i

/-- Integer Selmer–Artin quintic `X ^ 5 - X - 1 ∈ ℤ[X]`. -/
@[expose] noncomputable def quinticIntPoly : Polynomial ℤ :=
  Polynomial.X ^ 5 - Polynomial.X - 1

/-- Rational Selmer–Artin quintic `X ^ 5 - X - 1 ∈ ℚ[X]`. -/
@[expose] noncomputable def quinticPoly : Polynomial ℚ :=
  Polynomial.X ^ 5 - Polynomial.X - 1

section QuinticConcreteHelpers

private theorem quinticIntPoly_monic : quinticIntPoly.Monic := by
  unfold quinticIntPoly; monicity!

private theorem quinticIntPoly_natDegree : quinticIntPoly.natDegree = 5 := by
  unfold quinticIntPoly; compute_degree!

private theorem quinticIntPoly_discr : quinticIntPoly.discr = 2869 := by
  have hf_deg : quinticIntPoly.natDegree = 5 := quinticIntPoly_natDegree
  have hf_pos : 0 < quinticIntPoly.degree := by
    rw [Polynomial.degree_eq_natDegree quinticIntPoly_monic.ne_zero, hf_deg]; decide
  have hderiv : quinticIntPoly.derivative = 5 * Polynomial.X ^ 4 - 1 := by
    unfold quinticIntPoly
    rw [Polynomial.derivative_sub, Polynomial.derivative_sub, Polynomial.derivative_X_pow,
      Polynomial.derivative_X, Polynomial.derivative_one, sub_zero, Nat.cast_ofNat,
      Polynomial.C_ofNat]
  let g : Polynomial ℤ := 5 * Polynomial.X ^ 4 - 1
  let r1 : Polynomial ℤ := -4 * Polynomial.X - 5
  have hres0 : Polynomial.resultant quinticIntPoly g 5 4 = quinticIntPoly.discr := by
    have h := Polynomial.resultant_deriv hf_pos
    rw [hf_deg, hderiv, quinticIntPoly_monic.leadingCoeff] at h
    simpa only [g, show 5 - 1 = 4 by rfl, show 5 * 4 / 2 = 10 by rfl,
      show (-1 : ℤ) ^ 10 = 1 by decide, one_mul] using h
  have hg_deg : g.natDegree ≤ 4 := by dsimp only [g]; compute_degree!
  have hr1_deg : r1.natDegree ≤ 1 := by dsimp only [r1]; compute_degree!
  have hstep1 : 625 * Polynomial.resultant quinticIntPoly g 5 4 =
      625 * Polynomial.resultant r1 g 1 4 := by
    have hC5 : Polynomial.C (5 : ℤ) * quinticIntPoly = r1 + g * Polynomial.X := by
      dsimp only [quinticIntPoly, r1, g]; simp only [Polynomial.C_ofNat]; ring
    have h1 := Polynomial.resultant_C_mul_left (f := quinticIntPoly) (g := g) (m := 5) (n := 4)
      (5 : ℤ)
    rw [hC5] at h1
    have h2 := Polynomial.resultant_add_mul_left r1 g Polynomial.X 5 4
      (by rw [Polynomial.natDegree_X]) hg_deg
    have h3 := Polynomial.resultant_add_left_deg r1 g 1 4 4 hr1_deg
    have hgc4 : g.coeff 4 = 5 := by
      dsimp only [g]
      rw [Polynomial.coeff_sub, Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_pow_self,
        Polynomial.coeff_one]
      norm_num
    rw [h2, show (5 : ℕ) = 1 + 4 by rfl, h3, hgc4] at h1
    simpa only [show (-1 : ℤ) ^ (4 * 4) = 1 by decide, one_mul,
      show (5 : ℤ) ^ 4 = 625 by decide] using h1.symm
  have hred1 : Polynomial.resultant quinticIntPoly g 5 4 = Polynomial.resultant r1 g 1 4 := by
    omega
  let q2 : Polynomial ℤ :=
    -320 * Polynomial.X ^ 3 + 400 * Polynomial.X ^ 2 - 500 * Polynomial.X + 625
  have hq2_deg : q2.natDegree ≤ 3 := by dsimp only [q2]; compute_degree!
  have hstep2 : 256 * Polynomial.resultant r1 g 1 4 = 256 * 2869 := by
    have hC256 : Polynomial.C (256 : ℤ) * g = Polynomial.C 2869 + r1 * q2 := by
      dsimp only [g, r1, q2]; simp only [Polynomial.C_ofNat]; ring
    have h1 := Polynomial.resultant_C_mul_right (f := r1) (g := g) (m := 1) (n := 4) (256 : ℤ)
    rw [hC256] at h1
    have h2 := Polynomial.resultant_add_mul_right r1 (Polynomial.C 2869) q2 1 4
      (by omega) hr1_deg
    have h3 := Polynomial.resultant_add_right_deg r1 (Polynomial.C 2869) 1 0 4
      (by rw [Polynomial.natDegree_C])
    have hr1c1 : r1.coeff 1 = -4 := by
      dsimp only [r1]
      have h5c : (5 : Polynomial ℤ).coeff 1 = 0 := by
        rw [← Polynomial.C_ofNat, Polynomial.coeff_C_of_ne_zero one_ne_zero]
      rw [Polynomial.coeff_sub,
        show (-4 * Polynomial.X : Polynomial ℤ) = -(4 * Polynomial.X) by ring,
        Polynomial.coeff_neg, Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_one, h5c]
      norm_num
    rw [h2, show (4 : ℕ) = 0 + 4 by rfl, h3, hr1c1, Polynomial.resultant_C_zero_right] at h1
    simpa only [pow_one, show (-4 : ℤ) ^ 4 = 256 by decide] using h1.symm
  omega

private theorem irreducible_mod2_quad :
    Irreducible (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2)) := by
  have hno : ∀ x : ZMod 2, x ^ 2 + x + 1 ≠ 0 := by decide
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hmon : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2)).Monic := by monicity!
  have hdeg : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2)).natDegree = 2 := by
    compute_degree!
  by_contra hnot
  obtain ⟨g, hg_mon, hg_dvd, hg1, hg_lt⟩ :=
    exists_monic_dvd_of_not_irreducible hmon (by omega) hnot
  rw [monic_natDegree_one_eq hg_mon (by omega)] at hg_dvd
  exact hno (-g.coeff 0) (by simpa [Polynomial.IsRoot] using Polynomial.dvd_iff_isRoot.mp hg_dvd)

private theorem irreducible_mod2_cubic :
    Irreducible (Polynomial.X ^ 3 + Polynomial.X ^ 2 + 1 : Polynomial (ZMod 2)) := by
  have hno : ∀ x : ZMod 2, x ^ 3 + x ^ 2 + 1 ≠ 0 := by decide
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hmon : (Polynomial.X ^ 3 + Polynomial.X ^ 2 + 1 : Polynomial (ZMod 2)).Monic := by monicity!
  have hdeg : (Polynomial.X ^ 3 + Polynomial.X ^ 2 + 1 : Polynomial (ZMod 2)).natDegree = 3 := by
    compute_degree!
  by_contra hnot
  obtain ⟨g, h, hg_mon, hh_mon, hh, hg1, hg_lt, hsum⟩ :=
    exists_monic_factor_pair_of_not_irreducible hmon (by omega) hnot
  have hex_lin : ∃ u : Polynomial (ZMod 2), u.Monic ∧ u.natDegree = 1 ∧
      u ∣ (Polynomial.X ^ 3 + Polynomial.X ^ 2 + 1 : Polynomial (ZMod 2)) := by
    by_cases hg_eq1 : g.natDegree = 1
    · exact ⟨g, hg_mon, hg_eq1, ⟨h, hh⟩⟩
    · exact ⟨h, hh_mon, by omega, ⟨g, by rw [hh, mul_comm]⟩⟩
  obtain ⟨u, hu_mon, hu1, hu_dvd⟩ := hex_lin
  rw [monic_natDegree_one_eq hu_mon hu1] at hu_dvd
  exact hno (-u.coeff 0) (by simpa [Polynomial.IsRoot] using Polynomial.dvd_iff_isRoot.mp hu_dvd)

private theorem irreducible_mod3_quintic :
    Irreducible (quinticIntPoly.map (Int.castRingHom (ZMod 3))) := by
  have hno3 : ∀ x : ZMod 3, x ^ 5 - x - 1 ≠ 0 := by decide
  have h3zero : (3 : ZMod 3) = 0 := by decide
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  set f3 : Polynomial (ZMod 3) := quinticIntPoly.map (Int.castRingHom (ZMod 3))
  have hf3_eq : f3 = Polynomial.X ^ 5 - Polynomial.X - 1 := by
    simp [f3, quinticIntPoly]
  have hf3_mon : f3.Monic := quinticIntPoly_monic.map _
  have hf3_deg : f3.natDegree = 5 := by
    rw [quinticIntPoly_monic.natDegree_map, quinticIntPoly_natDegree]
  have hno_root : ∀ x : ZMod 3, f3.eval x ≠ 0 := fun x hx => by
    rw [hf3_eq] at hx
    exact hno3 x (by simpa [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one] using hx)
  by_contra hnot
  obtain ⟨g, h, hg_mon, hh_mon, hh, hg1, hg_lt, hsum⟩ :=
    exists_monic_factor_pair_of_not_irreducible hf3_mon (by omega) hnot
  have hex_le2 : ∃ u : Polynomial (ZMod 3),
      u.Monic ∧ 1 ≤ u.natDegree ∧ u.natDegree ≤ 2 ∧ u ∣ f3 := by
    by_cases hle2 : g.natDegree ≤ 2
    · exact ⟨g, hg_mon, hg1, hle2, ⟨h, hh⟩⟩
    · exact ⟨h, hh_mon, by omega, by omega, ⟨g, by rw [hh, mul_comm]⟩⟩
  obtain ⟨u, hu_mon, hu1, hu2, hu_dvd⟩ := hex_le2
  have hu_ne1 : u.natDegree ≠ 1 := by
    intro hd1
    rw [monic_natDegree_one_eq hu_mon hd1] at hu_dvd
    exact hno_root (-u.coeff 0) (Polynomial.dvd_iff_isRoot.mp hu_dvd)
  have hu_deg2 : u.natDegree = 2 := by omega
  have hu_irr : Irreducible u := by
    by_contra hu_not
    obtain ⟨v, hv_mon, hv_dvd, hv1, hv_lt⟩ :=
      exists_monic_dvd_of_not_irreducible hu_mon (by omega) hu_not
    rw [monic_natDegree_one_eq hv_mon (by omega)] at hv_dvd
    exact hno_root (-v.coeff 0) (Polynomial.dvd_iff_isRoot.mp (hv_dvd.trans hu_dvd))
  have : Fact (Irreducible u) := ⟨hu_irr⟩
  let F9 := AdjoinRoot u
  let x : F9 := AdjoinRoot.root u
  have hx_f3 : x ^ 5 = x + 1 := by
    have hr : Polynomial.aeval x f3 = 0 := by
      obtain ⟨c, hc⟩ := hu_dvd
      rw [hc, map_mul, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, zero_mul]
    rw [hf3_eq] at hr
    simp only [map_sub, map_pow, Polynomial.aeval_X, map_one] at hr
    linear_combination hr
  have hx_ne0 : x ≠ 0 := fun h0 => by
    rw [h0, zero_pow (by decide), zero_add] at hx_f3
    exact zero_ne_one hx_f3
  let pb : PowerBasis (ZMod 3) F9 := AdjoinRoot.powerBasis hu_mon.ne_zero
  have hfin9 : Module.finrank (ZMod 3) F9 = 2 := by
    rw [pb.finrank, AdjoinRoot.powerBasis_dim, hu_deg2]
  have : FiniteDimensional (ZMod 3) F9 := pb.finite
  have : Finite F9 := Module.finite_of_finite (ZMod 3)
  have : Fintype F9 := Fintype.ofFinite F9
  have hcard9 : Fintype.card F9 = 9 := by
    have h := Module.card_eq_pow_finrank (K := ZMod 3) (V := F9)
    rw [ZMod.card, hfin9] at h
    exact h
  have hx8 : x ^ 8 = 1 := by
    have h1 := FiniteField.pow_card_sub_one_eq_one x hx_ne0
    rwa [hcard9] at h1
  have hx2 : x ^ 2 = (x + 1) ^ 2 := by
    calc x ^ 2 = x ^ 8 * x ^ 2 := by rw [hx8, one_mul]
      _ = (x ^ 5) ^ 2 := by ring
      _ = (x + 1) ^ 2 := by rw [hx_f3]
  have h2x1 : (2 : F9) * x + 1 = 0 := by linear_combination -hx2
  have hx_eq1 : x = 1 := by
    have h3 : (3 : F9) = 0 := by
      have h1 := congrArg (algebraMap (ZMod 3) F9) h3zero
      simpa only [map_ofNat, map_zero] using h1
    linear_combination -h2x1 + x * h3
  rw [hx_eq1, one_pow] at hx_f3
  have h10 : (1 : F9) = 0 := by linear_combination -hx_f3
  exact one_ne_zero h10

private theorem irreducible_quinticPoly : Irreducible quinticPoly := by
  have hmapQ : quinticIntPoly.map (Int.castRingHom ℚ) = quinticPoly := by
    simp [quinticIntPoly, quinticPoly]
  rw [← hmapQ]
  change Irreducible (quinticIntPoly.map (algebraMap ℤ ℚ))
  rw [← Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map
    quinticIntPoly_monic.isPrimitive]
  have hirr3 := irreducible_mod3_quintic
  have hnu : ¬ IsUnit quinticIntPoly := fun hu => by
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [quinticIntPoly_natDegree] at this; omega
  refine ⟨hnu, fun a b hab => ?_⟩
  have hmap3 := congrArg (Polynomial.map (Int.castRingHom (ZMod 3))) hab
  rw [Polynomial.map_mul] at hmap3
  have hlc : a.leadingCoeff * b.leadingCoeff = 1 := by
    have := congrArg Polynomial.leadingCoeff hab
    rw [quinticIntPoly_monic.leadingCoeff, Polynomial.leadingCoeff_mul] at this
    exact this.symm
  have hlc' : b.leadingCoeff * a.leadingCoeff = 1 := mul_comm a.leadingCoeff b.leadingCoeff ▸ hlc
  have ha_u : IsUnit a.leadingCoeff := ⟨⟨a.leadingCoeff, b.leadingCoeff, hlc, hlc'⟩, rfl⟩
  have hb_u : IsUnit b.leadingCoeff := ⟨⟨b.leadingCoeff, a.leadingCoeff, hlc', hlc⟩, rfl⟩
  have hda : (a.map (Int.castRingHom (ZMod 3))).natDegree = a.natDegree :=
    Polynomial.natDegree_map_eq_of_isUnit_leadingCoeff _ ha_u
  have hdb : (b.map (Int.castRingHom (ZMod 3))).natDegree = b.natDegree :=
    Polynomial.natDegree_map_eq_of_isUnit_leadingCoeff _ hb_u
  rcases hirr3.isUnit_or_isUnit hmap3 with hu | hu
  · left
    have hd0 : a.natDegree = 0 := by rw [← hda]; exact Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd0,
      show a.coeff 0 = a.leadingCoeff by rw [Polynomial.leadingCoeff, hd0]]
    exact ha_u.map Polynomial.C
  · right
    have hd0 : b.natDegree = 0 := by rw [← hdb]; exact Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd0,
      show b.coeff 0 = b.leadingCoeff by rw [Polynomial.leadingCoeff, hd0]]
    exact hb_u.map Polynomial.C

end QuinticConcreteHelpers

/-- **Purely Algebraic Zero-`Real` / Zero-`Complex` Abel–Ruffini Theorem on `X ^ 5 - X - 1`:**
computes `discr = 2869 = 19 * 151`, applies Dedekind's `mod 3` and `mod 2` Frobenius lifts to
obtain a `5`-cycle and a `(2, 3)`-cycle (whose cube is a transposition), proves
`Gal(X ^ 5 - X - 1 / ℚ) ≃* Equiv.Perm (Fin 5)` (`finrank = 120`), and deduces
`¬ IsSolvableByRadicals ℚ quinticPoly` with zero `Real`, zero `Complex`, and zero conjugation. -/
theorem abel_ruffini_quinticPoly_unsolvable :
    quinticIntPoly.map (Int.castRingHom ℚ) = quinticPoly ∧
    quinticIntPoly.discr = 2869 ∧
    2869 = 19 * 151 ∧
    ¬ ((2 : ℤ) ∣ quinticIntPoly.discr) ∧
    ¬ ((3 : ℤ) ∣ quinticIntPoly.discr) ∧
    quinticIntPoly.map (Int.castRingHom (ZMod 2)) =
      (Polynomial.X ^ 2 + Polynomial.X + 1) * (Polynomial.X ^ 3 + Polynomial.X ^ 2 + 1) ∧
    Irreducible (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2)) ∧
    Irreducible (Polynomial.X ^ 3 + Polynomial.X ^ 2 + 1 : Polynomial (ZMod 2)) ∧
    Irreducible (quinticIntPoly.map (Int.castRingHom (ZMod 3))) ∧
    Irreducible quinticPoly ∧
    Nonempty ((quinticPoly.SplittingField ≃ₐ[ℚ] quinticPoly.SplittingField) ≃*
      Equiv.Perm (Fin 5)) ∧
    Module.finrank ℚ quinticPoly.SplittingField = 120 ∧
    ¬ Group.IsSolvable (quinticPoly.SplittingField ≃ₐ[ℚ] quinticPoly.SplittingField) ∧
    ¬ IsSolvableByRadicals ℚ quinticPoly := by
  have hmapQ : quinticIntPoly.map (Int.castRingHom ℚ) = quinticPoly := by
    simp [quinticIntPoly, quinticPoly]
  have hdiscr : quinticIntPoly.discr = 2869 := quinticIntPoly_discr
  have h2869 : (2869 : ℕ) = 19 * 151 := by decide
  have hnd2 : ¬ ((2 : ℤ) ∣ quinticIntPoly.discr) := by rw [hdiscr]; decide
  have hnd3 : ¬ ((3 : ℤ) ∣ quinticIntPoly.discr) := by rw [hdiscr]; decide
  have hfac2 : quinticIntPoly.map (Int.castRingHom (ZMod 2)) =
      (Polynomial.X ^ 2 + Polynomial.X + 1) * (Polynomial.X ^ 3 + Polynomial.X ^ 2 + 1) := by
    simp only [quinticIntPoly, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_one]
    have h2 : (2 : Polynomial (ZMod 2)) = 0 := by
      have h2z : (2 : ZMod 2) = 0 := by decide
      have h1 := congrArg Polynomial.C h2z
      simpa only [map_ofNat, map_zero] using h1
    linear_combination
      -(Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1) * h2
  have hirr2a := irreducible_mod2_quad
  have hirr2b := irreducible_mod2_cubic
  have hirr3 := irreducible_mod3_quintic
  have hirrQ := irreducible_quinticPoly
  have hdeg5 : quinticIntPoly.natDegree = 5 := quinticIntPoly_natDegree
  have hded3 := dedekind_mod_prime_cycleType quinticIntPoly quinticIntPoly_monic
    (by decide : Nat.Prime 3) hnd3 (r := 1)
    (fun _ => quinticIntPoly.map (Int.castRingHom (ZMod 3)))
    (fun _ => quinticIntPoly_monic.map _) (fun _ => hirr3) (by simp)
  have hded2 := dedekind_mod_prime_cycleType quinticIntPoly quinticIntPoly_monic
    (by decide : Nat.Prime 2) hnd2 (r := 2)
    (fun i => if i.val = 0 then Polynomial.X ^ 2 + Polynomial.X + 1
      else Polynomial.X ^ 3 + Polynomial.X ^ 2 + 1)
    (fun i => by
      fin_cases i
      · simp only [↓reduceIte]; monicity!
      · simp only [one_ne_zero, ↓reduceIte]; monicity!)
    (fun i => by fin_cases i <;> simp [hirr2a, hirr2b])
    (by rw [hfac2, Fin.prod_univ_two]; simp)
  dsimp only at hded3 hded2
  obtain ⟨α, hα_inj, hα_root⟩ := hded3.left
  obtain ⟨σ₅, π₅, hσ₅_act, hπ₅_ct⟩ := hded3.right α hα_inj hα_root
  obtain ⟨σ₂₃, π₂₃, hσ₂₃_act, hπ₂₃_ct⟩ := hded2.right α hα_inj hα_root
  let L0 := (quinticIntPoly.map (Int.castRingHom ℚ)).SplittingField
  have hfQ_sep : (quinticIntPoly.map (Int.castRingHom ℚ)).Separable :=
    separable_map_of_discr_ne_zero (Int.castRingHom ℚ) quinticIntPoly_monic
      (by rw [hdiscr]; decide)
  have hmapL : quinticIntPoly.map (algebraMap ℤ L0) =
      (quinticIntPoly.map (Int.castRingHom ℚ)).map (algebraMap ℚ L0) := by
    rw [Polynomial.map_map]; congr 1
  have hfacL := monic_eq_prod_X_sub_C_of_roots ((quinticIntPoly_monic.map _).map _)
    (Polynomial.SplittingField.splits _) hfQ_sep.map
    (by rw [Polynomial.natDegree_map, quinticIntPoly_monic.natDegree_map]) α hα_inj
    (fun t => by
      have h := hα_root t
      rw [Polynomial.aeval_def, ← Polynomial.eval_map, hmapL] at h
      exact h)
  have hact_ex : ∀ (σ : L0 ≃ₐ[ℚ] L0) (k : Fin quinticIntPoly.natDegree),
      ∃ j : Fin quinticIntPoly.natDegree, σ (α k) = α j := by
    intro σ k
    have hrt : ((quinticIntPoly.map (Int.castRingHom ℚ)).map (algebraMap ℚ L0)).eval (σ (α k)) =
        0 := by
      have h1 : σ (Polynomial.aeval (α k) (quinticIntPoly.map (Int.castRingHom ℚ))) = 0 := by
        have h := hα_root k
        rw [Polynomial.aeval_def, ← Polynomial.eval_map, hmapL] at h
        rw [Polynomial.aeval_def, ← Polynomial.eval_map, h, map_zero]
      have h2 : Polynomial.aeval (σ (α k)) (quinticIntPoly.map (Int.castRingHom ℚ)) = 0 := by
        simpa only [Polynomial.aeval_algHom_apply] using h1
      rwa [Polynomial.aeval_def, ← Polynomial.eval_map] at h2
    rw [hfacL, Polynomial.eval_prod] at hrt
    obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp hrt
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hj
    exact ⟨j, hj⟩
  let ρFun : (L0 ≃ₐ[ℚ] L0) → Fin quinticIntPoly.natDegree → Fin quinticIntPoly.natDegree :=
    fun σ k => (hact_ex σ k).choose
  have hρ_spec : ∀ σ k, σ (α k) = α (ρFun σ k) := fun σ k => (hact_ex σ k).choose_spec
  let ρ : (L0 ≃ₐ[ℚ] L0) →* Equiv.Perm (Fin quinticIntPoly.natDegree) :=
    { toFun := fun σ =>
        { toFun := ρFun σ
          invFun := ρFun σ⁻¹
          left_inv := fun k => hα_inj (by
            rw [← hρ_spec, ← hρ_spec, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply])
          right_inv := fun k => hα_inj (by
            rw [← hρ_spec, ← hρ_spec, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]) }
      map_one' := Equiv.Perm.ext fun k => hα_inj (by
        change α (ρFun 1 k) = α k
        rw [← hρ_spec, AlgEquiv.one_apply])
      map_mul' := fun σ τ => Equiv.Perm.ext fun k => hα_inj (by
        change α (ρFun (σ * τ) k) = α (ρFun σ (ρFun τ k))
        rw [← hρ_spec, ← hρ_spec, ← hρ_spec, AlgEquiv.mul_apply]) }
  have hρ_inj : Function.Injective ρ := by
    intro σ τ hst
    have hα_eq : ∀ k, σ (α k) = τ (α k) := fun k => by
      have hk := congrArg (fun π : Equiv.Perm _ => π k) hst
      change ρFun σ k = ρFun τ k at hk
      rw [hρ_spec σ k, hρ_spec τ k, hk]
    have hroot_eq : ∀ x ∈ (quinticIntPoly.map (Int.castRingHom ℚ)).rootSet L0, σ x = τ x := by
      intro x hx
      have hx' := (Polynomial.mem_rootSet_of_ne (quinticIntPoly_monic.map _).ne_zero).mp hx
      rw [Polynomial.aeval_def, ← Polynomial.eval_map, hfacL, Polynomial.eval_prod] at hx'
      obtain ⟨k, _, hk⟩ := Finset.prod_eq_zero_iff.mp hx'
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hk
      rw [hk, hα_eq k]
    refine AlgEquiv.ext fun x => ?_
    have hx : x ∈ Algebra.adjoin ℚ ((quinticIntPoly.map (Int.castRingHom ℚ)).rootSet L0) := by
      rw [Polynomial.SplittingField.adjoin_rootSet]; exact Algebra.mem_top
    exact Algebra.adjoin_induction hroot_eq (fun r => by rw [σ.commutes, τ.commutes])
      (fun _ _ _ _ ih1 ih2 => by rw [map_add, map_add, ih1, ih2])
      (fun _ _ _ _ ih1 ih2 => by rw [map_mul, map_mul, ih1, ih2]) hx
  have hρ_σ5 : ρ σ₅ = π₅ := Equiv.Perm.ext fun k =>
    hα_inj (by change α (ρFun σ₅ k) = α (π₅ k); rw [← hρ_spec, hσ₅_act k])
  have hρ_σ23 : ρ σ₂₃ = π₂₃ := Equiv.Perm.ext fun k =>
    hα_inj (by change α (ρFun σ₂₃ k) = α (π₂₃ k); rw [← hρ_spec, hσ₂₃_act k])
  have hπ5_ct' : π₅.cycleType = {5} := by
    rw [hπ₅_ct]
    have hd : (quinticIntPoly.map (Int.castRingHom (ZMod 3))).natDegree = 5 := by
      rw [quinticIntPoly_monic.natDegree_map, hdeg5]
    have hfr : List.finRange 1 = [0] := by decide
    rw [hfr]; simp [hd]
  have hπ5_cyc : π₅.IsCycle := Equiv.Perm.card_cycleType_eq_one.mp (by rw [hπ5_ct']; rfl)
  have hπ5_supp : π₅.support = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [← Equiv.Perm.sum_cycleType, hπ5_ct', Fintype.card_fin, hdeg5]
    rfl
  have hπ23_ct' : π₂₃.cycleType = {2, 3} := by
    rw [hπ₂₃_ct]
    have hd2 : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2)).natDegree = 2 := by
      compute_degree!
    have hd3 : (Polynomial.X ^ 3 + Polynomial.X ^ 2 + 1 : Polynomial (ZMod 2)).natDegree = 3 := by
      compute_degree!
    have hfr : List.finRange 2 = [0, 1] := by decide
    rw [hfr]; simp [hd2, hd3]; rfl
  have hπ23_cube_swap : (π₂₃ ^ 3).IsSwap := by
    -- `π₂₃` has cycleType `{2, 3}`, so `π₂₃ = c₂ * c₃` with disjoint 2-cycle `c₂` and 3-cycle `c₃`:
    have hcard_fac : π₂₃.cycleFactorsFinset.card = 2 := by
      rw [Equiv.Perm.cycleType_def] at hπ23_ct'
      have := congrArg Multiset.card hπ23_ct'
      rw [Multiset.card_map, Finset.card_val] at this
      exact this
    obtain ⟨c₁, c₂, hne12, hfac_eq⟩ := Finset.card_eq_two.mp hcard_fac
    have hc1_mem : c₁ ∈ π₂₃.cycleFactorsFinset := hfac_eq ▸ Finset.mem_insert_self _ _
    have hc2_mem : c₂ ∈ π₂₃.cycleFactorsFinset :=
      hfac_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hc1_cyc : c₁.IsCycle := Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc1_mem |>.left
    have hc2_cyc : c₂.IsCycle := Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc2_mem |>.left
    have hdisj12 : Equiv.Perm.Disjoint c₁ c₂ :=
      Equiv.Perm.cycleFactorsFinset_pairwise_disjoint π₂₃ hc1_mem hc2_mem hne12
    have hprod12 : c₁ * c₂ = π₂₃ := by
      have h := Equiv.Perm.cycleFactorsFinset_noncommProd π₂₃
      revert h
      generalize_proofs hp
      revert hp
      rw [hfac_eq]
      intro hp h
      rw [Finset.noncommProd_insert_of_notMem _ _ _ _ (Finset.notMem_singleton.mpr hne12),
        Finset.noncommProd_singleton] at h
      exact h
    have hct12 : ({c₁.support.card, c₂.support.card} : Multiset ℕ) = {2, 3} := by
      rw [← hπ23_ct', ← hprod12, hdisj12.cycleType_mul, hc1_cyc.cycleType, hc2_cyc.cycleType]
      rfl
    have hcases : (c₁.support.card = 2 ∧ c₂.support.card = 3) ∨
        (c₁.support.card = 3 ∧ c₂.support.card = 2) := by
      have h2mem : (2 : ℕ) ∈ ({c₁.support.card, c₂.support.card} : Multiset ℕ) := by
        rw [hct12]; exact Multiset.mem_cons_self 2 {3}
      have hsum := congrArg Multiset.sum hct12
      change c₁.support.card + c₂.support.card = 2 + 3 at hsum
      change (2 : ℕ) ∈ c₁.support.card ::ₘ ({c₂.support.card} : Multiset ℕ) at h2mem
      rw [Multiset.mem_cons, Multiset.mem_singleton] at h2mem
      rcases h2mem with h | h
      · exact Or.inl ⟨h.symm, by omega⟩
      · exact Or.inr ⟨by omega, h.symm⟩
    rw [← hprod12, hdisj12.commute.mul_pow]
    have hcube_swap : ∀ a b : Equiv.Perm (Fin quinticIntPoly.natDegree),
        a.IsCycle → b.IsCycle → a.support.card = 2 → b.support.card = 3 →
        (a ^ 3 * b ^ 3).IsSwap := by
      intro a b ha hb ha2 hb3
      have hb_3 : b ^ 3 = 1 := by rw [← hb3, ← hb.orderOf, pow_orderOf_eq_one]
      have ha_2 : a ^ 2 = 1 := by rw [← ha2, ← ha.orderOf, pow_orderOf_eq_one]
      have ha_3 : a ^ 3 = a := by rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, ha_2, one_mul, pow_one]
      rw [hb_3, ha_3, mul_one]
      exact Equiv.Perm.isSwap_iff_cycleType.mpr (by rw [ha.cycleType, ha2])
    rcases hcases with ⟨h2, h3⟩ | ⟨h3, h2⟩
    · exact hcube_swap c₁ c₂ hc1_cyc hc2_cyc h2 h3
    · rw [(hdisj12.commute.pow_pow 3 3).eq]
      exact hcube_swap c₂ c₁ hc2_cyc hc1_cyc h2 h3
  have hρ_surj : Function.Surjective ρ := by
    have htop : Subgroup.closure ({π₅, π₂₃ ^ 3} : Set (Equiv.Perm (Fin quinticIntPoly.natDegree))) =
        ⊤ :=
      Equiv.Perm.closure_prime_cycle_swap
        (by rw [Fintype.card_fin, hdeg5]; decide) hπ5_cyc hπ5_supp hπ23_cube_swap
    have hle : Subgroup.closure ({π₅, π₂₃ ^ 3} : Set _) ≤ ρ.range := by
      rw [Subgroup.closure_le]
      intro π hπ
      rcases hπ with rfl | h2
      · exact ⟨σ₅, hρ_σ5⟩
      · rw [Set.mem_singleton_iff.mp h2]
        exact ⟨σ₂₃ ^ 3, by rw [map_pow, hρ_σ23]⟩
    intro π
    have hmem : π ∈ ρ.range := hle (htop ▸ Subgroup.mem_top π)
    exact hmem
  let ePerm : Equiv.Perm (Fin quinticIntPoly.natDegree) ≃* Equiv.Perm (Fin 5) :=
    { Equiv.permCongr (finCongr hdeg5) with
      map_mul' := fun σ τ => Equiv.permCongr_mul (finCongr hdeg5) σ τ }
  let eGal0 : (L0 ≃ₐ[ℚ] L0) ≃* Equiv.Perm (Fin 5) :=
    (MulEquiv.ofBijective ρ ⟨hρ_inj, hρ_surj⟩).trans ePerm
  have : quinticPoly.IsSplittingField ℚ L0 := by rw [← hmapQ]; infer_instance
  let eSplit : L0 ≃ₐ[ℚ] quinticPoly.SplittingField :=
    Polynomial.IsSplittingField.algEquiv L0 quinticPoly
  let eGal : (quinticPoly.SplittingField ≃ₐ[ℚ] quinticPoly.SplittingField) ≃* Equiv.Perm (Fin 5) :=
    (AlgEquiv.autCongr eSplit.symm).trans eGal0
  have hfin120 : Module.finrank ℚ quinticPoly.SplittingField = 120 := by
    have : IsGalois ℚ quinticPoly.SplittingField :=
      IsGalois.of_separable_splitting_field hirrQ.separable
    rw [← IsGalois.card_aut_eq_finrank, Nat.card_congr eGal.toEquiv, Nat.card_eq_fintype_card,
      Fintype.card_perm, Fintype.card_fin]
    decide
  have hnot_solv : ¬ Group.IsSolvable
      (quinticPoly.SplittingField ≃ₐ[ℚ] quinticPoly.SplittingField) := by
    intro hS
    have hS5 : Group.IsSolvable (Equiv.Perm (Fin 5)) :=
      Group.isSolvable_of_surjective (f := eGal.toMonoidHom) eGal.surjective
    exact Equiv.Perm.not_isSolvable_fin_5 hS5
  have hnot_rad : ¬ IsSolvableByRadicals ℚ quinticPoly := fun h =>
    hnot_solv ((galois_solvableByRadicals_iff quinticPoly).mp h)
  exact ⟨hmapQ, hdiscr, h2869, hnd2, hnd3, hfac2, hirr2a, hirr2b, hirr3, hirrQ, ⟨eGal⟩, hfin120,
    hnot_solv, hnot_rad⟩

/-- The non-abelian order-`20` Frobenius group `AGL(1, 𝔽_5) = (ZMod 5)ˣ ⋉ ZMod 5`. -/
@[ext]
structure FrobeniusGroup20 where
  /-- Multiplicative scaling component in `(ZMod 5)ˣ`. -/
  scale : (ZMod 5)ˣ
  /-- Additive translation component in `ZMod 5`. -/
  shift : ZMod 5
  deriving DecidableEq

/-- Explicit computable `Fintype` instance on `FrobeniusGroup20` (cardinality `20`). -/
instance instFintypeFrobeniusGroup20 : Fintype FrobeniusGroup20 :=
  let u1 : (ZMod 5)ˣ := 1
  let u2 : (ZMod 5)ˣ := ⟨2, 3, by decide, by decide⟩
  let u3 : (ZMod 5)ˣ := ⟨3, 2, by decide, by decide⟩
  let u4 : (ZMod 5)ˣ := ⟨4, 4, by decide, by decide⟩
  let unitFinset : Finset (ZMod 5)ˣ := {u1, u2, u3, u4}
  { elems := (unitFinset ×ˢ (Finset.univ : Finset (ZMod 5))).image fun p => ⟨p.fst, p.snd⟩
    complete := fun g => by
      refine Finset.mem_image.mpr ⟨(g.scale, g.shift),
        Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩, rfl⟩
      have hne0 : (0 : ZMod 5) ≠ 1 := by decide
      have hv : g.scale.val ≠ 0 := fun h0 => hne0 (by
        have := g.scale.val_inv; rw [h0, zero_mul] at this; exact this)
      have hval_all : ∀ x : ZMod 5, x ≠ 0 → x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by decide
      have hval := hval_all g.scale.val hv
      simp only [unitFinset, Finset.mem_insert, Finset.mem_singleton]
      rcases hval with h | h | h | h
      · exact Or.inl (Units.ext h)
      · exact Or.inr (Or.inl (Units.ext h))
      · exact Or.inr (Or.inr (Or.inl (Units.ext h)))
      · exact Or.inr (Or.inr (Or.inr (Units.ext h))) }

/-- Semidirect-product group structure on `FrobeniusGroup20`. -/
instance instGroupFrobeniusGroup20 : Group FrobeniusGroup20 where
  mul g h := ⟨g.scale * h.scale, g.shift + g.scale.val * h.shift⟩
  one := ⟨1, 0⟩
  inv g := ⟨g.scale⁻¹, -(g.scale⁻¹).val * g.shift⟩
  mul_assoc a b c := by
    apply FrobeniusGroup20.ext
    · exact Units.ext (mul_assoc a.scale.val b.scale.val c.scale.val)
    · change (a.shift + a.scale.val * b.shift) + (a.scale.val * b.scale.val) * c.shift =
        a.shift + a.scale.val * (b.shift + b.scale.val * c.shift)
      rw [mul_add, mul_assoc, add_assoc]
  one_mul a := by
    apply FrobeniusGroup20.ext
    · exact Units.ext (one_mul a.scale.val)
    · change (0 : ZMod 5) + (1 : ZMod 5) * a.shift = a.shift
      rw [zero_add, one_mul]
  mul_one a := by
    apply FrobeniusGroup20.ext
    · exact Units.ext (mul_one a.scale.val)
    · change a.shift + a.scale.val * (0 : ZMod 5) = a.shift
      rw [mul_zero, add_zero]
  inv_mul_cancel a := by
    apply FrobeniusGroup20.ext
    · exact Units.ext (Units.inv_mul a.scale)
    · change -(a.scale⁻¹).val * a.shift + (a.scale⁻¹).val * a.shift = 0
      rw [neg_mul, neg_add_cancel]

/-- Solvable non-abelian quintic `X ^ 5 - 2 ∈ ℚ[X]`. -/
@[expose] noncomputable def solvableQuinticPoly : Polynomial ℚ :=
  Polynomial.X ^ 5 - 2

section SolvableQuinticHelpers

private theorem irreducible_X_pow_five_sub_two : Irreducible solvableQuinticPoly := by
  let fZ : Polynomial ℤ := Polynomial.X ^ 5 - 2
  have hmapQ : fZ.map (Int.castRingHom ℚ) = solvableQuinticPoly := by
    simp [fZ, solvableQuinticPoly]
  have hfZ_mon : fZ.Monic := by dsimp only [fZ]; monicity!
  have hfZ_deg : fZ.natDegree = 5 := by dsimp only [fZ]; compute_degree!
  rw [← hmapQ]
  change Irreducible (fZ.map (algebraMap ℤ ℚ))
  rw [← Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map
    hfZ_mon.isPrimitive]
  let P : Ideal ℤ := Ideal.span {(2 : ℤ)}
  have hP_prime : P.IsPrime := (Ideal.span_singleton_prime (by decide)).mpr Int.prime_two
  have heis : fZ.IsEisensteinAt P := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hfZ_mon.leadingCoeff, Ideal.mem_span_singleton]; decide
    · intro k hk
      rw [hfZ_deg] at hk
      dsimp only [fZ]
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Ideal.mem_span_singleton]
      interval_cases k <;> simp
    · dsimp only [fZ]
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_ofNat_zero]
      have hP2 : P ^ 2 = Ideal.span {(4 : ℤ)} := by
        dsimp only [P]; rw [sq, Ideal.span_singleton_mul_span_singleton]; norm_num
      rw [hP2, Ideal.mem_span_singleton]
      decide
  exact heis.irreducible hP_prime hfZ_mon.isPrimitive (by omega)

private theorem irreducible_cyclo5_rat :
    Irreducible (Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1 :
      Polynomial ℚ) := by
  let gZ : Polynomial ℤ := Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1
  let hZ : Polynomial ℤ := gZ.comp (Polynomial.X + 1)
  have hhZ_eq : hZ = Polynomial.X ^ 4 + 5 * Polynomial.X ^ 3 + 10 * Polynomial.X ^ 2 +
      10 * Polynomial.X + 5 := by
    dsimp only [hZ, gZ]
    simp only [Polynomial.add_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.one_comp]
    ring
  have hhZ_mon : hZ.Monic := by rw [hhZ_eq]; monicity!
  have hhZ_deg : hZ.natDegree = 4 := by rw [hhZ_eq]; compute_degree!
  let P : Ideal ℤ := Ideal.span {(5 : ℤ)}
  have hP_prime : P.IsPrime := (Ideal.span_singleton_prime (by decide)).mpr
    (Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 5))
  have hhZ_eis : hZ.IsEisensteinAt P := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hhZ_mon.leadingCoeff, Ideal.mem_span_singleton]; decide
    · intro k hk
      rw [hhZ_deg] at hk
      rw [hhZ_eq, Ideal.mem_span_singleton]
      interval_cases k <;>
        simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_ofNat_mul]
    · rw [hhZ_eq]
      have hP2 : P ^ 2 = Ideal.span {(25 : ℤ)} := by
        dsimp only [P]; rw [sq, Ideal.span_singleton_mul_span_singleton]; norm_num
      rw [hP2, Ideal.mem_span_singleton]
      simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_ofNat_mul]
  have hhZ_irr : Irreducible hZ := hhZ_eis.irreducible hP_prime hhZ_mon.isPrimitive (by omega)
  have hgZ_irr : Irreducible gZ := by
    refine ⟨fun hu => hhZ_irr.not_isUnit (hu.map (Polynomial.compRingHom (Polynomial.X + 1))),
      fun a b hab => ?_⟩
    have hcomp := congrArg (fun q : Polynomial ℤ => q.comp (Polynomial.X + 1)) hab
    rw [Polynomial.mul_comp] at hcomp
    have hunit_back : ∀ {u : Polynomial ℤ}, IsUnit (u.comp (Polynomial.X + 1)) → IsUnit u := by
      intro u hu
      have h1 : IsUnit ((u.comp (Polynomial.X + 1)).comp (Polynomial.X - 1)) :=
        hu.map (Polynomial.compRingHom (Polynomial.X - 1))
      have hba : (u.comp (Polynomial.X + 1)).comp (Polynomial.X - 1) = u := by
        rw [Polynomial.comp_assoc]; simp
      rwa [hba] at h1
    exact (hhZ_irr.isUnit_or_isUnit hcomp).imp hunit_back hunit_back
  have hgZ_mon : gZ.Monic := by dsimp only [gZ]; monicity!
  have hmapQ : gZ.map (Int.castRingHom ℚ) =
      Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1 := by
    simp [gZ]
  rw [← hmapQ]
  exact (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map
    hgZ_mon.isPrimitive).mp hgZ_irr

end SolvableQuinticHelpers

/-- **Solvable Non-Abelian Quintic Contrast (`X ^ 5 - 2`):** irreducible of degree `5`, splitting
field of degree `20`, Galois group isomorphic to the non-abelian solvable group `FrobeniusGroup20`
(`card = 20`), and solvable by radicals over `ℚ`. -/
theorem solvableQuinticPoly_solvable_and_f20 :
    solvableQuinticPoly.natDegree = 5 ∧
    Irreducible solvableQuinticPoly ∧
    Fintype.card FrobeniusGroup20 = 20 ∧
    Nonempty ((solvableQuinticPoly.SplittingField ≃ₐ[ℚ] solvableQuinticPoly.SplittingField) ≃*
      FrobeniusGroup20) ∧
    Module.finrank ℚ solvableQuinticPoly.SplittingField = 20 ∧
    (∃ σ τ : solvableQuinticPoly.SplittingField ≃ₐ[ℚ] solvableQuinticPoly.SplittingField,
      σ * τ ≠ τ * σ) ∧
    Group.IsSolvable
      (solvableQuinticPoly.SplittingField ≃ₐ[ℚ] solvableQuinticPoly.SplittingField) ∧
    IsSolvableByRadicals ℚ solvableQuinticPoly := by
  have hdeg5 : solvableQuinticPoly.natDegree = 5 := by
    unfold solvableQuinticPoly; compute_degree!
  have hirr5 : Irreducible solvableQuinticPoly := irreducible_X_pow_five_sub_two
  have hcard20 : Fintype.card FrobeniusGroup20 = 20 := by decide
  let L := solvableQuinticPoly.SplittingField
  have : IsGalois ℚ L := IsGalois.of_separable_splitting_field hirr5.separable
  have hsplit : (solvableQuinticPoly.map (algebraMap ℚ L)).Splits :=
    Polynomial.SplittingField.splits _
  have hsep : (solvableQuinticPoly.map (algebraMap ℚ L)).Separable := hirr5.separable.map
  have hroots_card : (solvableQuinticPoly.map (algebraMap ℚ L)).roots.card = 5 := by
    rw [Polynomial.splits_iff_card_roots.mp hsplit, Polynomial.natDegree_map, hdeg5]
  have hroots_nd : (solvableQuinticPoly.map (algebraMap ℚ L)).roots.Nodup :=
    Polynomial.nodup_roots hsep
  have hmap_ne : solvableQuinticPoly.map (algebraMap ℚ L) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap ℚ L).injective).mpr hirr5.ne_zero
  -- Pick two distinct roots `α, β` of `X^5 - 2` in `L`; set `ζ := β / α` (primitive 5th root):
  have : DecidableEq L := Classical.decEq L
  have hfs_card : (solvableQuinticPoly.map (algebraMap ℚ L)).roots.toFinset.card = 5 := by
    rw [Multiset.toFinset_card_of_nodup hroots_nd, hroots_card]
  obtain ⟨α, hα_mem, β, hβ_mem, hαβ_ne⟩ :
      ∃ α ∈ (solvableQuinticPoly.map (algebraMap ℚ L)).roots.toFinset,
      ∃ β ∈ (solvableQuinticPoly.map (algebraMap ℚ L)).roots.toFinset, α ≠ β :=
    Finset.one_lt_card.mp (by omega)
  have hα5 : α ^ 5 = 2 := by
    have hr := (Polynomial.mem_roots hmap_ne).mp (Multiset.mem_toFinset.mp hα_mem)
    simpa only [solvableQuinticPoly, Polynomial.IsRoot, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_ofNat, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_ofNat, sub_eq_zero] using hr
  have hβ5 : β ^ 5 = 2 := by
    have hr := (Polynomial.mem_roots hmap_ne).mp (Multiset.mem_toFinset.mp hβ_mem)
    simpa only [solvableQuinticPoly, Polynomial.IsRoot, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_ofNat, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_ofNat, sub_eq_zero] using hr
  have hα_ne : α ≠ 0 := fun h0 => by
    rw [h0, zero_pow (by decide)] at hα5
    exact (by norm_num : (0 : L) ≠ 2) hα5
  set ζ : L := β / α
  have hζ5 : ζ ^ 5 = 1 := by
    dsimp only [ζ]; rw [div_pow, hβ5, hα5, div_self (by norm_num)]
  have hζ_ne1 : ζ ≠ 1 := fun h1 => hαβ_ne (by
    dsimp only [ζ] at h1
    exact ((div_eq_one_iff_eq hα_ne).mp h1).symm)
  have hζ_prim : IsPrimitiveRoot ζ 5 :=
    IsPrimitiveRoot.mk_of_lt ζ (by decide) hζ5 fun k hk1 hk5 hk => by
      have hcop : Nat.Coprime k 5 :=
        ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr fun hd => by
          have := Nat.le_of_dvd hk1 hd; omega).symm
      have hord : orderOf ζ ∣ 5 := orderOf_dvd_of_pow_eq_one hζ5
      have hord_dvd_k : orderOf ζ ∣ k := orderOf_dvd_of_pow_eq_one hk
      have hord1 : orderOf ζ = 1 := by
        have := Nat.dvd_gcd hord_dvd_k hord
        rw [hcop] at this
        exact Nat.dvd_one.mp this
      exact hζ_ne1 (orderOf_eq_one_iff.mp hord1)
  have hζ_cyclo : ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0 := by
    have hmul : (ζ - 1) * (ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1) = 0 := by
      calc (ζ - 1) * (ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1) = ζ ^ 5 - 1 := by ring
        _ = 0 := by rw [hζ5, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hζ_ne1)
  -- `finrank ℚ L = 20`: `5 ∣ finrank` (via `α`), `4 ∣ finrank` (via `ζ`),
  -- and `L = ℚ(ζ, α)` has `finrank ≤ 20`:
  have h5_dvd : 5 ∣ Module.finrank ℚ L := by
    have hminα : minpoly ℚ α = solvableQuinticPoly := by
      symm
      refine minpoly.eq_of_irreducible_of_monic hirr5 ?_ (by unfold solvableQuinticPoly; monicity!)
      simp [solvableQuinticPoly, hα5, map_ofNat]
    have hfinα : Module.finrank ℚ (IntermediateField.adjoin ℚ ({α} : Set L)) = 5 := by
      rw [IntermediateField.adjoin.finrank (IsIntegral.of_finite ℚ α), hminα, hdeg5]
    exact ⟨Module.finrank (IntermediateField.adjoin ℚ ({α} : Set L)) L, by
      rw [← hfinα, Module.finrank_mul_finrank]⟩
  have h4_dvd : 4 ∣ Module.finrank ℚ L := by
    let Φ5 : Polynomial ℚ :=
      Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1
    have hΦ5_mon : Φ5.Monic := by dsimp only [Φ5]; monicity!
    have hΦ5_deg : Φ5.natDegree = 4 := by dsimp only [Φ5]; compute_degree!
    have hminζ : minpoly ℚ ζ = Φ5 := by
      symm
      refine minpoly.eq_of_irreducible_of_monic irreducible_cyclo5_rat ?_ hΦ5_mon
      simp [Φ5, hζ_cyclo]
    have hfinζ : Module.finrank ℚ (IntermediateField.adjoin ℚ ({ζ} : Set L)) = 4 := by
      rw [IntermediateField.adjoin.finrank (IsIntegral.of_finite ℚ ζ), hminζ, hΦ5_deg]
    exact ⟨Module.finrank (IntermediateField.adjoin ℚ ({ζ} : Set L)) L, by
      rw [← hfinζ, Module.finrank_mul_finrank]⟩
  have h20_dvd : 20 ∣ Module.finrank ℚ L :=
    (show Nat.Coprime 4 5 by decide).mul_dvd_of_dvd_of_dvd h4_dvd h5_dvd
  have hgen_L : Algebra.adjoin ℚ ({α, ζ} : Set L) = ⊤ := by
    rw [eq_top_iff, ← Polynomial.SplittingField.adjoin_rootSet (K := ℚ) (f := solvableQuinticPoly)]
    apply Algebra.adjoin_le
    intro r hr
    have hprod_L : solvableQuinticPoly.map (algebraMap ℚ L) =
        ∏ k ∈ Finset.range 5, (Polynomial.X - Polynomial.C (ζ ^ k * α)) := by
      have hsub2 : solvableQuinticPoly.map (algebraMap ℚ L) =
          Polynomial.X ^ 5 - Polynomial.C (2 : L) := by
        simp [solvableQuinticPoly, Polynomial.C_ofNat]
      rw [hsub2]
      exact X_pow_sub_C_eq_prod hζ_prim (by decide) hα5
    have hrt : (solvableQuinticPoly.map (algebraMap ℚ L)).eval r = 0 := by
      have h1 := (Polynomial.mem_rootSet_of_ne hirr5.ne_zero).mp hr
      rwa [Polynomial.aeval_def, ← Polynomial.eval_map] at h1
    rw [hprod_L, Polynomial.eval_prod] at hrt
    obtain ⟨k, _, hk⟩ := Finset.prod_eq_zero_iff.mp hrt
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hk
    rw [hk]
    exact mul_mem (pow_mem (Algebra.subset_adjoin (Or.inr rfl)) k)
      (Algebra.subset_adjoin (Or.inl rfl))
  -- Build injective homomorphism `ψ : Gal(L / ℚ) →* FrobeniusGroup20`:
  have hζ_act : ∀ σ : L ≃ₐ[ℚ] L, ∃ a : (ZMod 5)ˣ, σ ζ = ζ ^ a.val.val := by
    intro σ
    have hpow : (σ ζ) ^ 5 = 1 := by rw [← map_pow, hζ5, map_one]
    have hpoly : (Polynomial.X ^ 5 - 1 : Polynomial L) =
        ∏ k ∈ Finset.range 5, (Polynomial.X - Polynomial.C (ζ ^ k)) := by
      simpa only [map_one, mul_one] using X_pow_sub_C_eq_prod hζ_prim (by decide) (one_pow 5)
    have hrt : (∏ k ∈ Finset.range 5, (Polynomial.X - Polynomial.C (ζ ^ k))).eval (σ ζ) = 0 := by
      rw [← hpoly, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_one, hpow, sub_self]
    rw [Polynomial.eval_prod] at hrt
    obtain ⟨k, hk_mem, hk⟩ := Finset.prod_eq_zero_iff.mp hrt
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hk
    have hk_ne0 : k ≠ 0 := fun h0 => by
      rw [h0, pow_zero] at hk
      exact hζ_ne1 (σ.injective (by rw [hk, map_one]))
    have hk_lt : k < 5 := Finset.mem_range.mp hk_mem
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    have hkz_ne : (k : ZMod 5) ≠ 0 := by
      intro h0
      have hdvd := (ZMod.natCast_eq_zero_iff k 5).mp h0
      have := Nat.le_of_dvd (by omega) hdvd
      omega
    refine ⟨Units.mk0 (k : ZMod 5) hkz_ne, ?_⟩
    simp only [Units.val_mk0, ZMod.val_natCast, Nat.mod_eq_of_lt hk_lt, hk]
  have hα_act : ∀ σ : L ≃ₐ[ℚ] L, ∃ b : ZMod 5, σ α = ζ ^ b.val * α := by
    intro σ
    have hpow : (σ α / α) ^ 5 = 1 := by
      rw [div_pow, ← map_pow, hα5, map_ofNat, div_self (by norm_num)]
    have hpoly : (Polynomial.X ^ 5 - 1 : Polynomial L) =
        ∏ k ∈ Finset.range 5, (Polynomial.X - Polynomial.C (ζ ^ k)) := by
      simpa only [map_one, mul_one] using X_pow_sub_C_eq_prod hζ_prim (by decide) (one_pow 5)
    have hrt : (∏ k ∈ Finset.range 5,
        (Polynomial.X - Polynomial.C (ζ ^ k))).eval (σ α / α) = 0 := by
      rw [← hpoly, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_one, hpow, sub_self]
    rw [Polynomial.eval_prod] at hrt
    obtain ⟨k, hk_mem, hk⟩ := Finset.prod_eq_zero_iff.mp hrt
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hk
    refine ⟨(k : ZMod 5), ?_⟩
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hk_mem), ← hk,
      div_mul_cancel₀ _ hα_ne]
  have hζ_pow_mod : ∀ m : ℕ, ζ ^ m = ζ ^ (m % 5) := fun m => by
    conv_lhs => rw [← Nat.div_add_mod m 5, pow_add, pow_mul, hζ5, one_pow, one_mul]
  have hζ_pow_inj : ∀ a b : ZMod 5, ζ ^ a.val = ζ ^ b.val → a = b := by
    have hlt_absurd : ∀ a b : ZMod 5, a.val < b.val → ζ ^ a.val = ζ ^ b.val → False := by
      intro a b hlt heq
      have hdiff : ζ ^ (b.val - a.val) = 1 := by
        apply mul_left_cancel₀ (pow_ne_zero a.val (hζ_prim.ne_zero (by decide)))
        rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt), mul_one, heq]
      have hdvd := hζ_prim.dvd_of_pow_eq_one _ hdiff
      have := Nat.le_of_dvd (by omega) hdvd
      have := b.val_lt; omega
    intro a b heq
    by_contra hne
    have hval_ne : a.val ≠ b.val := fun h => hne (ZMod.val_injective 5 h)
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · exact hlt_absurd a b hlt heq
    · exact hlt_absurd b a hgt heq.symm
  let ψ : (L ≃ₐ[ℚ] L) →* FrobeniusGroup20 :=
    { toFun := fun σ => ⟨(hζ_act σ).choose, (hα_act σ).choose⟩
      map_one' := by
        apply FrobeniusGroup20.ext
        · apply Units.ext
          apply hζ_pow_inj
          have h1 : ζ = ζ ^ (hζ_act 1).choose.val.val := (AlgEquiv.one_apply ζ).symm.trans
            (hζ_act 1).choose_spec
          change ζ ^ (hζ_act 1).choose.val.val = ζ ^ (1 : ZMod 5).val
          rw [← h1, show (1 : ZMod 5).val = 1 from rfl, pow_one]
        · apply hζ_pow_inj
          have h1 : α = ζ ^ (hα_act 1).choose.val * α := (AlgEquiv.one_apply α).symm.trans
            (hα_act 1).choose_spec
          have h2 : ζ ^ (hα_act 1).choose.val = 1 :=
            mul_right_cancel₀ hα_ne (by simpa only [one_mul] using h1.symm)
          change ζ ^ (hα_act 1).choose.val = ζ ^ (0 : ZMod 5).val
          rw [h2, ZMod.val_zero, pow_zero]
      map_mul' := fun σ τ => by
        have h1 : σ (τ ζ) = ζ ^ (hζ_act (σ * τ)).choose.val.val :=
          (AlgEquiv.mul_apply σ τ ζ).symm.trans (hζ_act (σ * τ)).choose_spec
        have h2 := (hζ_act σ).choose_spec
        have h3 := (hζ_act τ).choose_spec
        have h4 : σ (τ α) = ζ ^ (hα_act (σ * τ)).choose.val * α :=
          (AlgEquiv.mul_apply σ τ α).symm.trans (hα_act (σ * τ)).choose_spec
        have h5 := (hα_act σ).choose_spec
        have h6 := (hα_act τ).choose_spec
        apply FrobeniusGroup20.ext
        · apply Units.ext
          apply hζ_pow_inj
          rw [h3, map_pow, h2, ← pow_mul] at h1
          change ζ ^ (hζ_act (σ * τ)).choose.val.val =
            ζ ^ ((hζ_act σ).choose.val * (hζ_act τ).choose.val).val
          rw [← h1, hζ_pow_mod, ZMod.val_mul]
        · apply hζ_pow_inj
          rw [h6, map_mul, map_pow, h2, h5, ← pow_mul] at h4
          have h4' : ζ ^ (hα_act (σ * τ)).choose.val =
              ζ ^ ((hα_act σ).choose.val + (hζ_act σ).choose.val.val * (hα_act τ).choose.val) := by
            apply mul_right_cancel₀ hα_ne
            rw [← h4, pow_add]; ring
          change ζ ^ (hα_act (σ * τ)).choose.val =
            ζ ^ ((hα_act σ).choose + (hζ_act σ).choose.val * (hα_act τ).choose).val
          rw [h4', hζ_pow_mod, ZMod.val_add, ZMod.val_mul, Nat.add_mod_mod] }
  have hψ_inj : Function.Injective ψ := by
    intro σ τ hst
    have hζ_eq : σ ζ = τ ζ := by
      have ha : (hζ_act σ).choose = (hζ_act τ).choose := congrArg FrobeniusGroup20.scale hst
      rw [(hζ_act σ).choose_spec, (hζ_act τ).choose_spec, ha]
    have hα_eq : σ α = τ α := by
      have hb : (hα_act σ).choose = (hα_act τ).choose := congrArg FrobeniusGroup20.shift hst
      rw [(hα_act σ).choose_spec, (hα_act τ).choose_spec, hb]
    refine AlgEquiv.ext fun x => ?_
    have hx : x ∈ Algebra.adjoin ℚ ({α, ζ} : Set L) := hgen_L ▸ Algebra.mem_top
    refine Algebra.adjoin_induction (fun y hy => ?_) (fun r => by rw [σ.commutes, τ.commutes])
      (fun _ _ _ _ ih1 ih2 => by rw [map_add, map_add, ih1, ih2])
      (fun _ _ _ _ ih1 ih2 => by rw [map_mul, map_mul, ih1, ih2]) hx
    rcases hy with rfl | hy2
    · exact hα_eq
    · rw [Set.mem_singleton_iff.mp hy2]; exact hζ_eq
  have hfin_le20 : Module.finrank ℚ L ≤ 20 := by
    rw [← IsGalois.card_aut_eq_finrank]
    have : Fintype (L ≃ₐ[ℚ] L) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, ← hcard20]
    exact Fintype.card_le_of_injective ψ hψ_inj
  have hfin20 : Module.finrank ℚ L = 20 :=
    le_antisymm hfin_le20 (Nat.le_of_dvd Module.finrank_pos h20_dvd)
  have hcard_eq : Nat.card (L ≃ₐ[ℚ] L) = Nat.card FrobeniusGroup20 := by
    rw [IsGalois.card_aut_eq_finrank, hfin20, Nat.card_eq_fintype_card, hcard20]
  let eF20 : (L ≃ₐ[ℚ] L) ≃* FrobeniusGroup20 :=
    MulEquiv.ofBijective ψ (bijective_of_injective_of_natCard_eq hψ_inj hcard_eq)
  have hnoncomm : ∃ σ τ : L ≃ₐ[ℚ] L, σ * τ ≠ τ * σ := by
    let g₁ : FrobeniusGroup20 := ⟨⟨2, 3, by decide, by decide⟩, 0⟩
    let g₂ : FrobeniusGroup20 := ⟨1, 1⟩
    refine ⟨eF20.symm g₁, eF20.symm g₂, fun heq => ?_⟩
    have h1 := congrArg eF20 heq
    rw [map_mul, map_mul, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply] at h1
    exact absurd h1 (by decide)
  have hsolvF20 : Group.IsSolvable FrobeniusGroup20 := by
    let proj : FrobeniusGroup20 →* (ZMod 5)ˣ :=
      { toFun := FrobeniusGroup20.scale
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    have hker_comm : ∀ a b : proj.ker, a * b = b * a := fun a b => by
      apply Subtype.ext; apply FrobeniusGroup20.ext
      · change a.val.scale * b.val.scale = b.val.scale * a.val.scale
        rw [mul_comm]
      · have ha : a.val.scale = 1 := a.property
        have hb : b.val.scale = 1 := b.property
        change a.val.shift + a.val.scale.val * b.val.shift =
          b.val.shift + b.val.scale.val * a.val.shift
        rw [ha, hb, Units.val_one, one_mul, one_mul, add_comm]
    have : Group.IsSolvable proj.ker := Group.isSolvable_of_comm hker_comm
    have : Group.IsSolvable (ZMod 5)ˣ := Group.isSolvable_of_comm mul_comm
    exact Group.isSolvable_of_ker_le_range proj.ker.subtype proj (le_of_eq (by simp))
  have hsolvGal : Group.IsSolvable (L ≃ₐ[ℚ] L) :=
    Group.isSolvable_of_isSolvable_injective (f := eF20.toMonoidHom) eF20.injective
  have hrad : IsSolvableByRadicals ℚ solvableQuinticPoly :=
    (galois_solvableByRadicals_iff solvableQuinticPoly).mpr hsolvGal
  exact ⟨hdeg5, hirr5, hcard20, ⟨eF20⟩, hfin20, hnoncomm, hsolvGal, hrad⟩

end Cslib.FieldTheory.AbelRuffiniAndGalois
