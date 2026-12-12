/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.NumberTheory.PrimePowerBooleanAxKatz.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Nat.Prime.Defs

import CslibFrontier.Foundations.NumberTheory.PrimePowerBooleanAxKatz.CyclotomicQuotient
import CslibFrontier.Foundations.NumberTheory.PrimePowerBooleanAxKatz.LucasCarry
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Signed Boolean Ax–Katz and Fleck–Weisman Divisibility

This module proves the signed Boolean Ax–Katz `p`-adic divisibility theorem over mixed prime-power
rings `ZMod (p ^ e i)` and specializes it to the Fleck–Weisman congruence for alternating binomial
residue sums, strictly without `Real` or analytic imports.

## Main results

* `Cslib.NumberTheory.BooleanAxKatz.prime_pow_dvd_signedBoolZeroSum`: for any prime `p` and
  polynomials `P i : MvPolynomial (Fin n) (ZMod (p ^ e i))` (`1 ≤ e i`, `(P i).totalDegree ≤ d i`,
  `p ^ (e i - 1) * d i ≤ M`, `1 ≤ M`),
  `(p : ℤ) ^ ((n - ∑ i, (p ^ e i - 1) * d i + (p - 1) * M - 1) / ((p - 1) * M))` divides
  `signedBoolZeroSum P`.
* `Cslib.NumberTheory.BooleanAxKatz.prime_pow_dvd_fleckSum`: Fleck (1913) and Weisman (1977)
  congruence `(p : ℤ) ^ ⌈(m - (p ^ e - 1)) / φ(p ^ e)⌉ ∣ fleckSum (p ^ e) m c`.

## Implementation notes

The proof combines Lucas prime-power carry reduction (`lucas_prime_pow_zero_iff`) with a
character-sum indicator expansion in `CycPow p 1 := ℤ[ζ_p]` (`cycP_indicator_expansion`),
where only full-cube Boolean monomials survive the alternating sign sum
(`sum_sign_boolMonom_eq_zero_of_ne_univ`). Divisibility by `(1 - ζ_p) ^ k` is then lifted to `ℤ`
via `prime_pow_dvd_of_one_sub_cycZeta_pow_dvd_intCast`.

## References

* A. Fleck, *Sitzungsber. Berliner Math. Ges.* **13** (1913), 2–6 (see L. E. Dickson, *History of
  the Theory of Numbers*, Vol. I, p. 274; Z.-W. Sun and D. Wan, 2007).
* C. S. Weisman, *Some congruences for binomial coefficients*, *Michigan Math. J.* **24**(2) (1977),
  141–151.
* Z.-W. Sun and D. Wan, *On Fleck quotients*, *Acta Arith.* **127**(4) (2007), 337–363
  (DOI `10.4064/aa127-4-3`).
-/

assert_not_exists Real

public section

namespace Cslib.NumberTheory.BooleanAxKatz

open Finset MvPolynomial

/-! ### Character-sum indicator expansion in `CycPow p 1` -/

variable {p : ℕ} [hp : Fact p.Prime]

private theorem sum_cycZeta_pow_mul (s : ℕ) :
    ∑ a ∈ range p, cycZeta p 1 ^ (a * s) = if p ∣ s then (p : CycPow p 1) else 0 := by
  by_cases hs : p ∣ s
  · rw [ite_eq_left hs]
    rcases hs with ⟨k, rfl⟩
    have h1 : ∀ a ∈ range p, cycZeta p 1 ^ (a * (p * k)) = 1 := fun a _ => by
      have hexp : a * (p * k) = (p * 1) * (a * k) := by ring
      rw [hexp, pow_mul, cycZeta_pow_mul_eq_one, one_pow]
    rw [sum_congr rfl h1]
    simp
  · rw [ite_eq_right hs]
    have hcop : Nat.Coprime s p := (hp.out.coprime_iff_not_dvd.mpr hs).symm
    obtain ⟨b, -, hsb⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hp.out.one_lt
    have hmod : ∀ a ∈ range p, cycZeta p 1 ^ (a * s) = cycZeta p 1 ^ (a * s % p) := by
      intro a _
      have hdiv := Nat.div_add_mod (a * s) p
      have hmul1 : p * (a * s / p) = (p * 1) * (a * s / p) := by ring
      calc cycZeta p 1 ^ (a * s)
          = cycZeta p 1 ^ (p * (a * s / p) + a * s % p) := by rw [hdiv]
        _ = (cycZeta p 1 ^ (p * 1)) ^ (a * s / p) * cycZeta p 1 ^ (a * s % p) := by
            rw [pow_add, hmul1, pow_mul]
        _ = cycZeta p 1 ^ (a * s % p) := by rw [cycZeta_pow_mul_eq_one, one_pow, one_mul]
    rw [sum_congr rfl hmod]
    have hbij : ∑ a ∈ range p, cycZeta p 1 ^ (a * s % p) = ∑ j ∈ range p, cycZeta p 1 ^ j := by
      refine sum_nbij' (fun a => a * s % p) (fun j => j * b % p) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
      · intro a _
        exact mem_range.mpr (Nat.mod_lt _ hp.out.pos)
      · intro j _
        exact mem_range.mpr (Nat.mod_lt _ hp.out.pos)
      · intro a ha
        have h1 : a * s % p * b % p = a * (s * b % p) % p := by
          rw [Nat.mod_mul_mod, mul_assoc, Nat.mul_mod_mod]
        rw [h1, hsb, mul_one, Nat.mod_eq_of_lt (mem_range.mp ha)]
      · intro j hj
        have h1 : j * b % p * s % p = j * (s * b % p) % p := by
          calc j * b % p * s % p = j * b * s % p := Nat.mod_mul_mod (j * b) s p
            _ = j * (s * b) % p := by ring_nf
            _ = j * (s * b % p) % p := (Nat.mul_mod_mod j (s * b) p).symm
        rw [h1, hsb, mul_one, Nat.mod_eq_of_lt (mem_range.mp hj)]
    rw [hbij]
    simpa only [mul_one] using cycZeta_sum_eq_zero p 1

private theorem cycP_indicator_expansion {n : ℕ}
    (c₀ : ℕ) (supp : Finset (Finset (Fin n))) (b : Finset (Fin n) → ℕ) :
    ∃ Z : Finset (Finset (Fin n)) → ℤ,
      (∀ 𝒯 ∈ supp.powerset,
        (1 - cycZeta p 1) ^ (𝒯.card - (p - 1)) ∣ (Z 𝒯 : CycPow p 1)) ∧
      ∀ x : Fin n → Bool,
        (if p ∣ c₀ + ∑ B ∈ supp, b B * boolMonom B x then (1 : CycPow p 1) else 0) =
          ∑ 𝒯 ∈ supp.powerset, (Z 𝒯 : CycPow p 1) * (boolMonom (𝒯.biUnion id) x : CycPow p 1) := by
  classical
  let ζ := cycZeta p 1
  let Z : Finset (Finset (Fin n)) → ℤ := fun 𝒯 =>
    ∑ J ∈ 𝒯.powerset, (-1 : ℤ) ^ (𝒯.card - J.card) *
      (if p ∣ c₀ + ∑ B ∈ J, b B then 1 else 0)
  -- Express `p * Z 𝒯` as a character sum of `(ζ ^ (a * b B) - 1)` products
  have hPhi : ∀ 𝒯 : Finset (Finset (Fin n)),
      ∑ a ∈ range p, ζ ^ (a * c₀) * ∏ B ∈ 𝒯, (ζ ^ (a * b B) - 1) =
        (p : CycPow p 1) * (Z 𝒯 : CycPow p 1) := by
    intro 𝒯
    have hprod : ∀ a ∈ range p,
        ζ ^ (a * c₀) * ∏ B ∈ 𝒯, (ζ ^ (a * b B) - 1) =
          ∑ J ∈ 𝒯.powerset, (-1 : CycPow p 1) ^ (𝒯.card - J.card) *
            ζ ^ (a * (c₀ + ∑ B ∈ J, b B)) := by
      intro a _
      have hexp : ∏ B ∈ 𝒯, (ζ ^ (a * b B) - 1) =
          ∑ J ∈ 𝒯.powerset, (∏ B ∈ J, ζ ^ (a * b B)) * (-1 : CycPow p 1) ^ (𝒯.card - J.card) := by
        have hpa := Finset.prod_add (fun B => ζ ^ (a * b B)) (fun _ => (-1 : CycPow p 1)) 𝒯
        simp only [← sub_eq_add_neg] at hpa
        rw [hpa]
        refine sum_congr rfl fun J hJ => ?_
        rw [prod_const, card_sdiff_of_subset (mem_powerset.mp hJ)]
      rw [hexp, mul_sum]
      refine sum_congr rfl fun J _ => ?_
      rw [prod_pow_eq_pow_sum, ← mul_sum]
      calc ζ ^ (a * c₀) * (ζ ^ (a * ∑ B ∈ J, b B) * (-1 : CycPow p 1) ^ (𝒯.card - J.card))
          = (-1 : CycPow p 1) ^ (𝒯.card - J.card) * (ζ ^ (a * c₀) * ζ ^ (a * ∑ B ∈ J, b B)) := by
            ring
        _ = (-1 : CycPow p 1) ^ (𝒯.card - J.card) * ζ ^ (a * (c₀ + ∑ B ∈ J, b B)) := by
            rw [← pow_add, ← mul_add]
    rw [sum_congr rfl hprod, sum_comm]
    simp_rw [← mul_sum, ζ, sum_cycZeta_pow_mul]
    have hp_ite (P : Prop) [Decidable P] :
        (if P then (p : CycPow p 1) else 0) = (p : CycPow p 1) * if P then 1 else 0 := by
      split_ifs <;> simp
    sum_ring [Z, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_ite, Int.cast_zero, hp_ite]
  refine ⟨Z, ?_, ?_⟩
  · -- `(1 - ζ) ^ (𝒯.card - (p - 1)) ∣ Z 𝒯` via ramification of `p`
    intro 𝒯 _
    by_cases hlt : 𝒯.card < p - 1
    · rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt hlt), pow_zero]
      exact one_dvd _
    · push Not at hlt
      have hdvd_Phi : (1 - ζ) ^ 𝒯.card ∣ (p : CycPow p 1) * (Z 𝒯 : CycPow p 1) := by
        rw [← hPhi 𝒯]
        refine Finset.dvd_sum fun a _ => dvd_mul_of_dvd_right ?_ _
        have hfac : ∀ B ∈ 𝒯, (1 - ζ) ∣ (ζ ^ (a * b B) - 1) := by
          intro B _
          refine ⟨-(∑ t ∈ range (a * b B), ζ ^ t), ?_⟩
          have h1 := mul_geom_sum ζ (a * b B)
          calc ζ ^ (a * b B) - 1 = (ζ - 1) * ∑ t ∈ range (a * b B), ζ ^ t := h1.symm
            _ = (1 - ζ) * -(∑ t ∈ range (a * b B), ζ ^ t) := by ring
        simpa only [prod_const] using Finset.prod_dvd_prod_of_dvd _ _ hfac
      obtain ⟨u, hu, hpu⟩ := prime_eq_one_sub_cycZeta_one_mul_unit (p := p)
      rcases hdvd_Phi with ⟨w, hw⟩
      have hsplit_pow : (1 - ζ) ^ 𝒯.card = (1 - ζ) ^ (p - 1) * (1 - ζ) ^ (𝒯.card - (p - 1)) := by
        rw [← pow_add, Nat.add_sub_of_le hlt]
      have hpu' : (p : CycPow p 1) = (1 - ζ) ^ (p - 1) * u := hpu
      rw [hpu', mul_assoc, hsplit_pow, mul_assoc] at hw
      have hcancel := one_sub_cycZeta_pow_cancel (p - 1) hw
      obtain ⟨uinv, huinv⟩ := hu.exists_left_inv
      refine ⟨uinv * w, ?_⟩
      calc (Z 𝒯 : CycPow p 1) = uinv * (u * (Z 𝒯 : CycPow p 1)) := by
            rw [← mul_assoc, huinv, one_mul]
        _ = uinv * ((1 - ζ) ^ (𝒯.card - (p - 1)) * w) := by rw [hcancel]
        _ = (1 - ζ) ^ (𝒯.card - (p - 1)) * (uinv * w) := by ring
  · -- Pointwise indicator expansion by multiplying both sides by `p` and cancelling
    intro x
    have hmul : (p : CycPow p 1) *
        (if p ∣ c₀ + ∑ B ∈ supp, b B * boolMonom B x then (1 : CycPow p 1) else 0) =
        (p : CycPow p 1) *
          ∑ 𝒯 ∈ supp.powerset, (Z 𝒯 : CycPow p 1) * (boolMonom (𝒯.biUnion id) x : CycPow p 1) := by
      have hlhs : (p : CycPow p 1) *
          (if p ∣ c₀ + ∑ B ∈ supp, b B * boolMonom B x then (1 : CycPow p 1) else 0) =
          ∑ a ∈ range p, ζ ^ (a * (c₀ + ∑ B ∈ supp, b B * boolMonom B x)) := by
        rw [sum_cycZeta_pow_mul]
        split_ifs <;> simp
      rw [hlhs]
      have hterm : ∀ a ∈ range p,
          ζ ^ (a * (c₀ + ∑ B ∈ supp, b B * boolMonom B x)) =
            ζ ^ (a * c₀) * ∏ B ∈ supp,
              (1 + (ζ ^ (a * b B) - 1) * (boolMonom B x : CycPow p 1)) := by
        intro a _
        rw [mul_add, pow_add, mul_sum, ← prod_pow_eq_pow_sum]
        congr 1
        refine prod_congr rfl fun B _ => ?_
        rcases boolMonom_eq_zero_or_one B x with h0 | h1
        · simp [h0]
        · simp [h1]
      rw [sum_congr rfl hterm]
      have hexp : ∀ a ∈ range p,
          ζ ^ (a * c₀) * ∏ B ∈ supp,
              (1 + (ζ ^ (a * b B) - 1) * (boolMonom B x : CycPow p 1)) =
            ∑ 𝒯 ∈ supp.powerset,
              (ζ ^ (a * c₀) * ∏ B ∈ 𝒯, (ζ ^ (a * b B) - 1)) *
                (boolMonom (𝒯.biUnion id) x : CycPow p 1) := by
        intro a _
        have hpa := Finset.prod_add (fun _ : Finset (Fin n) => (1 : CycPow p 1))
          (fun B => (ζ ^ (a * b B) - 1) * (boolMonom B x : CycPow p 1)) supp
        rw [hpa, mul_sum]
        refine sum_nbij' (fun 𝒯 => supp \ 𝒯) (fun 𝒯 => supp \ 𝒯)
          (fun _ _ => mem_powerset.mpr sdiff_subset)
          (fun _ _ => mem_powerset.mpr sdiff_subset)
          (fun _ h𝒯 => Finset.sdiff_sdiff_eq_self (mem_powerset.mp h𝒯))
          (fun _ h𝒯 => Finset.sdiff_sdiff_eq_self (mem_powerset.mp h𝒯)) ?_
        intro 𝒯 _
        have hbm : ∏ B ∈ supp \ 𝒯, (boolMonom B x : CycPow p 1) =
            (boolMonom ((supp \ 𝒯).biUnion id) x : CycPow p 1) :=
          prod_boolMonom_cast (supp \ 𝒯) id x
        rw [prod_const_one, one_mul, prod_mul_distrib, hbm, mul_assoc]
      rw [sum_congr rfl hexp, sum_comm, mul_sum]
      refine sum_congr rfl fun 𝒯 _ => ?_
      rw [← sum_mul, hPhi 𝒯, mul_assoc]
    have hdiff : ((p : ℤ) : CycPow p 1) *
        ((if p ∣ c₀ + ∑ B ∈ supp, b B * boolMonom B x then (1 : CycPow p 1) else 0) -
          ∑ 𝒯 ∈ supp.powerset,
            (Z 𝒯 : CycPow p 1) * (boolMonom (𝒯.biUnion id) x : CycPow p 1)) = 0 := by
      rw [Int.cast_natCast, mul_sub, hmul, sub_self]
    exact sub_eq_zero.mp (cycPow_intCast_mul_eq_zero p 1 hp.out.two_le le_rfl
      (Nat.cast_ne_zero.mpr hp.out.ne_zero) hdiff)

/-! ### Signed Boolean Ax–Katz and Fleck–Weisman divisibility -/

/-- **Signed Boolean Ax–Katz theorem over mixed prime powers `ZMod (p ^ e i)`** (after Fleck 1913,
Weisman 1977, Sun–Wan 2007): for every prime `p`, `1 ≤ M`, `1 ≤ e i`, `(P i).totalDegree ≤ d i`,
and `p ^ (e i - 1) * d i ≤ M`,
`(p : ℤ) ^ ((n - ∑ i, (p ^ e i - 1) * d i + (p - 1) * M - 1) / ((p - 1) * M))` divides
`signedBoolZeroSum P`. -/
theorem prime_pow_dvd_signedBoolZeroSum {n r M : ℕ} (hM : 1 ≤ M)
    (e d : Fin r → ℕ) (he : ∀ i : Fin r, 1 ≤ e i)
    (P : ∀ i : Fin r, MvPolynomial (Fin n) (ZMod (p ^ e i)))
    (hdeg : ∀ i : Fin r, (P i).totalDegree ≤ d i)
    (hmax : ∀ i : Fin r, p ^ (e i - 1) * d i ≤ M) :
    (p : ℤ) ^ ((n - (∑ i : Fin r, (p ^ e i - 1) * d i) + (p - 1) * M - 1) / ((p - 1) * M)) ∣
      signedBoolZeroSum P := by
  classical
  -- Step 1: Lucas carry reduction to `J := Σ i, Fin (e i)` modulo-`p` conditions
  choose b₀ supp b hsupp hzero using fun i => lucas_prime_pow_zero_iff (P i) (hdeg i)
  let J := Σ i : Fin r, Fin (e i)
  let δ : J → ℕ := fun j => p ^ j.snd.val * d j.fst
  have hδ_le : ∀ j : J, δ j ≤ M := fun j => by
    have hlt : j.snd.val ≤ e j.fst - 1 := by
      have := j.snd.isLt
      have := he j.fst
      omega
    exact (Nat.mul_le_mul_right (d j.fst) (Nat.pow_le_pow_right hp.out.pos hlt)).trans (hmax j.fst)
  have hsum_δ : ∑ j : J, (p - 1) * δ j = ∑ i : Fin r, (p ^ e i - 1) * d i := by
    rw [Fintype.sum_sigma]
    refine sum_congr rfl fun i _ => ?_
    simp only [δ]
    have hgeom : (p - 1) * ∑ k : Fin (e i), p ^ k.val = p ^ e i - 1 := by
      rw [Fin.sum_univ_eq_sum_range]
      have h1 : (p - 1) * ∑ k ∈ range (e i), p ^ k = (p : ℤ).toNat * 0 + (p ^ e i - 1) := by
        zify [hp.out.one_le, Nat.one_le_pow (e i) p hp.out.pos]
        have := mul_geom_sum (p : ℤ) (e i)
        linarith
      simpa using h1
    calc ∑ k : Fin (e i), (p - 1) * (p ^ k.val * d i)
        = ((p - 1) * ∑ k : Fin (e i), p ^ k.val) * d i := by sum_ring
      _ = (p ^ e i - 1) * d i := by rw [hgeom]
  -- Step 2: Expand each modulo-`p` indicator over `CycPow p 1` and swap the sum over `x`
  choose Z hZdvd hZeq using fun j : J =>
    cycP_indicator_expansion (p := p) (b₀ j.fst j.snd) (supp j.fst j.snd) (b j.fst j.snd)
  let kExp := (n - ∑ i : Fin r, (p ^ e i - 1) * d i + M - 1) / M
  have hdvd_cyc : (1 - cycZeta p 1) ^ kExp ∣ (signedBoolZeroSum P : CycPow p 1) := by
    have hcast : (signedBoolZeroSum P : CycPow p 1) =
        ∑ x : Fin n → Bool,
          (if boolCubeWeight x % 2 = 0 then (1 : CycPow p 1) else -1) *
            ∏ j : J, (if p ∣ b₀ j.fst j.snd +
              ∑ B ∈ supp j.fst j.snd, b j.fst j.snd B * boolMonom B x
              then (1 : CycPow p 1) else 0) := by
      simp only [signedBoolZeroSum, Int.cast_sum, Int.cast_mul]
      refine sum_congr rfl fun x _ => ?_
      have hsgn : ((if boolCubeWeight x % 2 = 0 then (1 : ℤ) else -1 : ℤ) : CycPow p 1) =
          if boolCubeWeight x % 2 = 0 then (1 : CycPow p 1) else -1 := by
        split_ifs <;> simp
      rw [hsgn]
      congr 1
      have hind : (∀ i : Fin r, evalOnBool (P i) x = 0) ↔
          ∀ j : J, p ∣ b₀ j.fst j.snd +
            ∑ B ∈ supp j.fst j.snd, b j.fst j.snd B * boolMonom B x := by
        constructor
        · intro h j
          exact (hzero j.fst x).mp (h j.fst) j.snd
        · intro h i
          exact (hzero i x).mpr fun k => h ⟨i, k⟩
      by_cases hall : ∀ i : Fin r, evalOnBool (P i) x = 0
      · rw [ite_eq_left hall, Int.cast_one]
        exact (prod_eq_one fun j _ => ite_eq_left (hind.mp hall j)).symm
      · rw [ite_eq_right hall, Int.cast_zero]
        have hnot : ¬ ∀ j : J, p ∣ b₀ j.fst j.snd +
            ∑ B ∈ supp j.fst j.snd, b j.fst j.snd B * boolMonom B x := mt hind.mpr hall
        push Not at hnot
        obtain ⟨j₀, hj₀⟩ := hnot
        exact (prod_eq_zero (mem_univ j₀) (ite_eq_right hj₀)).symm
    rw [hcast]
    have hexpand : ∀ x : Fin n → Bool,
        (if boolCubeWeight x % 2 = 0 then (1 : CycPow p 1) else -1) *
          ∏ j : J, (if p ∣ b₀ j.fst j.snd +
            ∑ B ∈ supp j.fst j.snd, b j.fst j.snd B * boolMonom B x
            then (1 : CycPow p 1) else 0) =
        ∑ f ∈ Fintype.piFinset (fun j : J => (supp j.fst j.snd).powerset),
          (∏ j : J, (Z j (f j) : CycPow p 1)) *
            ((if boolCubeWeight x % 2 = 0 then (1 : CycPow p 1) else -1) *
              (boolMonom (univ.biUnion fun j : J => (f j).biUnion id) x : CycPow p 1)) := by
      intro x
      simp_rw [hZeq _ x]
      rw [Finset.prod_univ_sum]
      sum_ring [prod_mul_distrib, prod_boolMonom_cast]
    rw [sum_congr rfl fun x _ => hexpand x, sum_comm]
    refine Finset.dvd_sum fun f hf => ?_
    rw [← mul_sum]
    let T := univ.biUnion fun j : J => (f j).biUnion id
    by_cases hT : T = univ
    · -- Only full-cube covers `T = univ` survive; bound their `(1 - ζ_p)`-valuation
      refine dvd_mul_of_dvd_left ?_ _
      have hTcard : n ≤ ∑ j : J, (f j).card * δ j := by
        calc n = (univ : Finset (Fin n)).card := by simp
          _ = T.card := by rw [hT]
          _ ≤ ∑ j : J, ((f j).biUnion id).card := card_biUnion_le
          _ ≤ ∑ j : J, (f j).card * δ j := by
            refine sum_le_sum fun j _ => ?_
            have hfj : f j ⊆ supp j.fst j.snd :=
              mem_powerset.mp (Fintype.mem_piFinset.mp hf j)
            calc ((f j).biUnion id).card ≤ ∑ B ∈ f j, B.card := card_biUnion_le
              _ ≤ ∑ _ ∈ f j, δ j := sum_le_sum fun B hB => (hsupp j.fst j.snd B (hfj hB)).right
              _ = (f j).card * δ j := by simp
      have hval : kExp ≤ ∑ j : J, ((f j).card - (p - 1)) := by
        have hstep : ∀ j : J, (f j).card * δ j ≤
            (p - 1) * δ j + ((f j).card - (p - 1)) * M := by
          intro j
          have hc : (f j).card ≤ (p - 1) + ((f j).card - (p - 1)) := by omega
          calc (f j).card * δ j
              ≤ ((p - 1) + ((f j).card - (p - 1))) * δ j := Nat.mul_le_mul_right _ hc
            _ = (p - 1) * δ j + ((f j).card - (p - 1)) * δ j := by ring
            _ ≤ (p - 1) * δ j + ((f j).card - (p - 1)) * M :=
              Nat.add_le_add_left (Nat.mul_le_mul_left _ (hδ_le j)) _
        have hsum := hTcard.trans (sum_le_sum fun j _ => hstep j)
        rw [sum_add_distrib, hsum_δ, ← sum_mul] at hsum
        have hsub : n - ∑ i : Fin r, (p ^ e i - 1) * d i ≤
            (∑ j : J, ((f j).card - (p - 1))) * M := by omega
        exact (Nat.div_le_iff_le_mul_add_pred (by omega)).mpr (by
          have hcomm : M * (∑ j : J, ((f j).card - (p - 1))) =
              (∑ j : J, ((f j).card - (p - 1))) * M := mul_comm _ _
          omega)
      have hprod_dvd : (1 - cycZeta p 1) ^ (∑ j : J, ((f j).card - (p - 1))) ∣
          ∏ j : J, (Z j (f j) : CycPow p 1) := by
        rw [← prod_pow_eq_pow_sum]
        exact Finset.prod_dvd_prod_of_dvd _ _ fun j _ =>
          hZdvd j (f j) (Fintype.mem_piFinset.mp hf j)
      exact (pow_dvd_pow (1 - cycZeta p 1) hval).trans hprod_dvd
    · rw [sum_sign_boolMonom_eq_zero_of_ne_univ hT, mul_zero]
      exact dvd_zero _
  -- Step 3: Lift `(1 - ζ_p) ^ kExp` divisibility back to `ℤ`
  have href := prime_pow_dvd_of_one_sub_cycZeta_pow_dvd_intCast kExp (signedBoolZeroSum P) hdvd_cyc
  have hp2 : 2 ≤ p := hp.out.two_le
  have hexp_eq : (kExp + p - 2) / (p - 1) =
      (n - (∑ i : Fin r, (p ^ e i - 1) * d i) + (p - 1) * M - 1) / ((p - 1) * M) := by
    have h1 : kExp + p - 2 = kExp + (p - 1) - 1 := by omega
    rw [h1]
    exact ceil_div_ceil_div_eq (n - ∑ i : Fin r, (p ^ e i - 1) * d i) M (p - 1) hM (by omega)
  rwa [hexp_eq] at href

/-- **Fleck (1913) and Weisman (1977) congruence:** for every prime `p`, every `e ≥ 1`, and all
`m c : ℕ`, `(p : ℤ) ^ ((m - (p ^ e - 1) + (p - 1) * p ^ (e - 1) - 1) / ((p - 1) * p ^ (e - 1)))`
divides `fleckSum (p ^ e) m c`. -/
theorem prime_pow_dvd_fleckSum {e : ℕ} (he : 1 ≤ e) (m c : ℕ) :
    (p : ℤ) ^ ((m - (p ^ e - 1) + (p - 1) * p ^ (e - 1) - 1) / ((p - 1) * p ^ (e - 1))) ∣
      fleckSum (p ^ e) m c := by
  have : Fact (1 < p ^ e) := ⟨one_lt_pow₀ hp.out.one_lt (by omega)⟩
  let P : MvPolynomial (Fin m) (ZMod (p ^ e)) := -C (c : ZMod (p ^ e)) + ∑ v : Fin m, X v
  have hdeg : P.totalDegree ≤ 1 := by
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · rw [totalDegree_neg, totalDegree_C]
      exact Nat.zero_le 1
    · refine totalDegree_finsetSum_le fun v _ => ?_
      rw [totalDegree_X]
  have hev : ∀ x : Fin m → Bool,
      evalOnBool P x = 0 ↔ boolCubeWeight x % p ^ e = c % p ^ e := by
    intro x
    have hsum : evalOnBool P x = ((boolCubeWeight x : ℕ) : ZMod (p ^ e)) - (c : ZMod (p ^ e)) := by
      simp only [P, evalOnBool, map_add, map_neg, eval_C, map_sum, eval_X, boolPoint,
        boolCubeWeight, sub_eq_neg_add]
      congr 1
      rw [card_filter, Nat.cast_sum]
      refine sum_congr rfl fun v _ => by cases x v <;> simp
    rw [hsum, sub_eq_zero, ZMod.natCast_eq_natCast_iff']
  have hfleck : signedBoolZeroSum (m := fun _ : Fin 1 => p ^ e) (fun _ => P) =
      fleckSum (p ^ e) m c := by
    rw [signedBoolZeroSum_single_eq P hev]
    exact sum_ite_boolCubeWeight_mod_eq_fleckSum (p ^ e) m c
  rw [← hfleck]
  have hmain := prime_pow_dvd_signedBoolZeroSum (p := p) (n := m) (r := 1)
    (M := p ^ (e - 1)) (pow_pos hp.out.pos (e - 1)) (fun _ => e) (fun _ => 1)
    (fun _ => he) (fun _ => P) (fun _ => hdeg) (fun _ => by simp)
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, one_mul,
    mul_one] using hmain

end Cslib.NumberTheory.BooleanAxKatz
