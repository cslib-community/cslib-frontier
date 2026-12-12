/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.ChebotarevDFT.MeshulamBound
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.ChebotarevDFT.TaoUncertainty
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Meshulam's finite-abelian-group Fourier uncertainty theorem

Purely algebraic formalization (without `Real` or `Complex`) of Meshulam's exact Fourier
uncertainty principle on arbitrary finite abelian product groups `∀ t : Fin r, ZMod (ns t)` of
order `n = ∏ t, ns t` over characteristic-zero fields `K`:

1. **Lower bound (`Matrix.abelianDFT_support_ge_meshulamBound`):** Every nonzero `f` with
   `|supp(f)| ≤ k` satisfies `meshulamBound n k ≤ |supp(abelianDFT ζ f)|`, proved by strong
   induction on `n` via Cooley–Tukey prime-subgroup factorization, Tao's prime uncertainty
   principle, and `Matrix.meshulamBound_step_le`.
2. **Exact attainment (`Matrix.exists_abelianDFT_support_eq_meshulamBound`):** For every
   `1 ≤ k ≤ n`, there exists a nonzero `f` with `|supp(f)| ≤ k` and exact equality
   `|supp(abelianDFT ζ f)| = meshulamBound n k`, constructed by peeling a prime-step minimizer
   across coordinates and tensoring subgroup indicators with a Tao exact-support witness.
3. **Cyclic specialization (`Matrix.zmodDFT_meshulam_pincer`):** Packages the lower bound, exact
   attainment for all `1 ≤ k ≤ n`, and subgroup-coset attainment `(d, n / d)` for every `d ∣ n`
   on `ZMod n` as the `Prop`-valued structure `Matrix.ZModDFTMeshulamPincer`.

## Main definitions

* `Matrix.ZModDFTMeshulamPincer`: `Prop`-valued structure packaging Meshulam's lower bound, exact
  attainment across `1 ≤ k ≤ n`, and divisor-pair attainment `(d, n / d)` on `ZMod n`.

## Main results

* `Matrix.abelianDFT_support_ge_meshulamBound`: Meshulam's uncertainty lower bound on every finite
  abelian product `∀ t : Fin r, ZMod (ns t)`.
* `Matrix.exists_abelianDFT_support_eq_meshulamBound`: exact attainment of `meshulamBound n k` for
  every `1 ≤ k ≤ n`.
* `Matrix.zmodDFT_meshulam_pincer`: cyclic specialization of Meshulam's uncertainty pincer on
  `ZMod n`.

## Implementation notes

* The inductive lower bound factors a prime `p ∣ ns t₀` out of coordinate `t₀` using explicit
  digit-splitting equivalences `zmodProdEquiv` and `piUpdateZModEquiv`, expressing `abelianDFT ζ f`
  as a `ZMod p`-DFT of twisted lower-order abelian DFTs.
* Support-set cardinality rewrites between `{x | P x}.ncard` and `(Finset.univ.filter P).card` are
  standardized via the private helper `ncard_setOf_eq_card_filter` to keep proofs free of repeated
  `Set.ncard_coe_finset` boilerplate.

## References

* R. Meshulam, *An uncertainty inequality for finite abelian groups*, European J. Combin.
  27(1):63–67, 2006 (exact locator not verified offline).
* T. Tao, *An uncertainty principle for cyclic groups of prime order*, Math. Res. Lett.
  12(1):121–127, 2005 (exact locator not verified offline).
-/

assert_not_exists Real

public section

namespace Matrix

open scoped BigOperators

section GroupTransformHelpers

private theorem ncard_setOf_eq_card_filter {α : Type*} [Fintype α] (P : α → Prop)
    [DecidablePred P] :
    {x : α | P x}.ncard = (Finset.univ.filter P).card := by
  have hs : {x : α | P x} = ((Finset.univ.filter P : Finset α) : Set α) := by
    ext x
    simp
  rw [hs, Set.ncard_coe_finset]

private theorem zmod_sum_char_orthog {K : Type*} [Field K] {m : ℕ} [NeZero m] {ω : K}
    (hω : IsPrimitiveRoot ω m) (a b : ZMod m) :
    ∑ x : ZMod m, ω ^ (a.val * x.val) * (ω⁻¹) ^ (b.val * x.val) =
      if a = b then (m : K) else 0 := by
  rw [← Equiv.sum_comp (finEquivZMod m)]
  have hsum : ∑ i : Fin m, ω ^ (a.val * (finEquivZMod m i).val) *
        (ω⁻¹) ^ (b.val * (finEquivZMod m i).val) =
      ∑ i : Fin m, (ω⁻¹) ^ (b.val * i.val) * ω ^ (a.val * i.val) :=
    Finset.sum_congr rfl fun i _ => by
      simp [finEquivZMod, ZMod.val_natCast_of_lt i.isLt, mul_comm]
  rw [hsum, sum_pow_inv_mul_pow_eq hω b.val_lt a.val_lt]
  by_cases hab : a = b
  · subst hab
    simp
  · have hval : b.val ≠ a.val := fun h => hab (ZMod.val_injective m h.symm)
    simp [hab, hval]

private theorem prod_sum_zmod_group {R : Type*} [CommRing R] :
    ∀ (k : ℕ) (ms : Fin k → ℕ) [∀ t, NeZero (ms t)] (g : ∀ t : Fin k, ZMod (ms t) → R),
      (∑ ξ : ∀ t : Fin k, ZMod (ms t), ∏ t : Fin k, g t (ξ t)) =
        ∏ t : Fin k, ∑ z : ZMod (ms t), g t z := by
  intro k
  induction k with
  | zero =>
    intro ms _ g
    let z0 : ∀ t : Fin 0, ZMod (ms t) := fun t => Fin.elim0 t
    have huniq : (Finset.univ : Finset (∀ t : Fin 0, ZMod (ms t))) = {z0} := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact funext fun t => Fin.elim0 t
    rw [huniq, Finset.sum_singleton]
    simp
  | succ k ih =>
    intro ms hms g
    let e_cons : ZMod (ms 0) × (∀ i : Fin k, ZMod (ms i.succ)) ≃
        (∀ t : Fin (k + 1), ZMod (ms t)) :=
      { toFun := fun p => Fin.cons p.fst p.snd
        invFun := fun x => (x 0, fun i => x i.succ)
        left_inv := fun ⟨a, b⟩ => by
          apply Prod.ext
          · simp
          · funext i
            simp
        right_inv := fun x => funext fun t => Fin.cases rfl (fun _ => rfl) t }
    rw [← Equiv.sum_comp e_cons, Fintype.sum_prod_type]
    have hsplit : ∀ a : ZMod (ms 0),
        (∑ b : ∀ i : Fin k, ZMod (ms i.succ), ∏ t : Fin (k + 1), g t (e_cons (a, b) t)) =
          g 0 a * ∏ i : Fin k, ∑ z : ZMod (ms i.succ), g i.succ z := fun a => by
      have hterm : ∀ b : ∀ i : Fin k, ZMod (ms i.succ),
          (∏ t : Fin (k + 1), g t (e_cons (a, b) t)) =
            g 0 a * ∏ i : Fin k, g i.succ (b i) := fun b => by
        rw [Fin.prod_univ_succ]
        rfl
      simp_rw [hterm, ← Finset.mul_sum]
      rw [ih (fun i => ms i.succ) (fun i => g i.succ)]
    simp_rw [hsplit, ← Finset.sum_mul]
    rw [Fin.prod_univ_succ]

private theorem abelianDFT_ne_zero_of_ne_zero {K : Type*} [Field K] [CharZero K]
    {r : ℕ} {ns : Fin r → ℕ} [∀ t, NeZero (ns t)] {ζ : Fin r → K}
    (hζ : ∀ t : Fin r, IsPrimitiveRoot (ζ t) (ns t))
    {f : (∀ t : Fin r, ZMod (ns t)) → K} (hf : f ≠ 0) :
    ∃ ξ : ∀ t : Fin r, ZMod (ns t), abelianDFT ζ f ξ ≠ 0 := by
  classical
  by_contra hall
  push Not at hall
  have hy_ex : ∃ y : ∀ t : Fin r, ZMod (ns t), f y ≠ 0 := by
    by_contra h0
    push Not at h0
    exact hf (funext h0)
  obtain ⟨y, hy⟩ := hy_ex
  have hinv_zero : (∑ ξ : ∀ t : Fin r, ZMod (ns t),
      abelianDFT ζ f ξ * ∏ t : Fin r, ((ζ t)⁻¹) ^ ((y t).val * (ξ t).val)) = 0 :=
    Finset.sum_eq_zero fun ξ _ => by rw [hall ξ, zero_mul]
  -- Evaluate the Fourier inversion sum at `y` via coordinatewise character orthogonality.
  have hinv_eval : (∑ ξ : ∀ t : Fin r, ZMod (ns t),
      abelianDFT ζ f ξ * ∏ t : Fin r, ((ζ t)⁻¹) ^ ((y t).val * (ξ t).val)) =
      f y * ∏ t : Fin r, (ns t : K) := by
    dsimp only [abelianDFT]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have hrow : ∀ x : ∀ t : Fin r, ZMod (ns t),
        (∑ ξ : ∀ t : Fin r, ZMod (ns t),
          f x * (∏ t : Fin r, ζ t ^ ((x t).val * (ξ t).val)) *
            ∏ t : Fin r, ((ζ t)⁻¹) ^ ((y t).val * (ξ t).val)) =
        if x = y then f y * ∏ t : Fin r, (ns t : K) else 0 := fun x => by
      have hmerge : ∀ ξ : ∀ t : Fin r, ZMod (ns t),
          f x * (∏ t : Fin r, ζ t ^ ((x t).val * (ξ t).val)) *
              (∏ t : Fin r, ((ζ t)⁻¹) ^ ((y t).val * (ξ t).val)) =
            f x * ∏ t : Fin r,
              (ζ t ^ ((x t).val * (ξ t).val) * ((ζ t)⁻¹) ^ ((y t).val * (ξ t).val)) := fun ξ => by
        rw [mul_assoc, Finset.prod_mul_distrib]
      simp_rw [hmerge, ← Finset.mul_sum]
      rw [prod_sum_zmod_group r ns
        (fun t z => ζ t ^ ((x t).val * z.val) * ((ζ t)⁻¹) ^ ((y t).val * z.val))]
      simp_rw [zmod_sum_char_orthog (hζ _) _ _]
      by_cases hxy : x = y
      · subst hxy
        simp
      · simp only [hxy, ↓reduceIte]
        obtain ⟨t₀, ht₀⟩ : ∃ t₀ : Fin r, x t₀ ≠ y t₀ := by
          by_contra hall_eq
          push Not at hall_eq
          exact hxy (funext hall_eq)
        rw [Finset.prod_eq_zero (Finset.mem_univ t₀) (by simp [ht₀]), mul_zero]
    simp_rw [hrow]
    rw [Finset.sum_eq_single y (fun x _ hxy => by simp [hxy])
      (fun hy' => absurd (Finset.mem_univ y) hy')]
    simp
  rw [hinv_eval] at hinv_zero
  have hns_ne0 : (∏ t : Fin r, (ns t : K)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun t _ => Nat.cast_ne_zero.mpr (NeZero.ne (ns t))
  exact mul_ne_zero hy hns_ne0 hinv_zero

private def zmodCast {a b : ℕ} (h : a = b) (z : ZMod a) : ZMod b :=
  Eq.mp (congrArg ZMod h) z

@[simp] private theorem zmodCast_val {a b : ℕ} (h : a = b) (z : ZMod a) :
    (zmodCast h z).val = z.val := by
  subst h
  rfl

@[simp] private theorem zmodCast_zmodCast {a b c : ℕ} (h1 : a = b) (h2 : b = c) (z : ZMod a) :
    zmodCast h2 (zmodCast h1 z) = zmodCast (h1.trans h2) z := by
  subst h1
  subst h2
  rfl

@[simp] private theorem zmodCast_rfl {a : ℕ} (z : ZMod a) : zmodCast rfl z = z := rfl

private def zmodProdEquiv (a b N : ℕ) [NeZero a] [NeZero b] [NeZero N] (hab : a * b = N) :
    ZMod a × ZMod b ≃ ZMod N where
  toFun := fun xy => ((b * xy.fst.val + xy.snd.val : ℕ) : ZMod N)
  invFun := fun z => (((z.val / b : ℕ) : ZMod a), ((z.val % b : ℕ) : ZMod b))
  left_inv := fun xy => by
    have hb_pos : 0 < b := NeZero.pos b
    have hx_lt : xy.fst.val < a := xy.fst.val_lt
    have hy_lt : xy.snd.val < b := xy.snd.val_lt
    have hval_lt : b * xy.fst.val + xy.snd.val < N := by
      calc b * xy.fst.val + xy.snd.val < b * (xy.fst.val + 1) := by
            rw [mul_add, mul_one]
            omega
        _ ≤ b * a := Nat.mul_le_mul_left b (by omega)
        _ = N := mul_comm b a ▸ hab
    apply Prod.ext
    · dsimp only
      rw [ZMod.val_natCast_of_lt hval_lt, Nat.mul_add_div hb_pos,
        Nat.div_eq_zero_iff.mpr (Or.inr hy_lt), add_zero, ZMod.natCast_zmod_val]
    · dsimp only
      rw [ZMod.val_natCast_of_lt hval_lt, Nat.mul_add_mod, Nat.mod_eq_of_lt hy_lt,
        ZMod.natCast_zmod_val]
  right_inv := fun z => by
    have hb_pos : 0 < b := NeZero.pos b
    have hlt_a : z.val / b < a := Nat.div_lt_of_lt_mul (mul_comm a b ▸ hab ▸ z.val_lt)
    have hlt_b : z.val % b < b := Nat.mod_lt _ hb_pos
    dsimp only
    rw [ZMod.val_natCast_of_lt hlt_a, ZMod.val_natCast_of_lt hlt_b, Nat.div_add_mod,
      ZMod.natCast_zmod_val]

private theorem zmodProdEquiv_val {a b N : ℕ} [NeZero a] [NeZero b] [NeZero N] (hab : a * b = N)
    (x : ZMod a) (y : ZMod b) :
    (zmodProdEquiv a b N hab (x, y)).val = b * x.val + y.val := by
  have hx_lt : x.val < a := x.val_lt
  have hy_lt : y.val < b := y.val_lt
  have hval_lt : b * x.val + y.val < N := by
    calc b * x.val + y.val < b * (x.val + 1) := by
          rw [mul_add, mul_one]
          omega
      _ ≤ b * a := Nat.mul_le_mul_left b (by omega)
      _ = N := mul_comm b a ▸ hab
  exact ZMod.val_natCast_of_lt hval_lt

private def piUpdateZModEquiv {r : ℕ} (ns : Fin r → ℕ) (t₀ : Fin r) (p q₀ : ℕ)
    (ns' : Fin r → ℕ) (hns'_t₀ : ns' t₀ = q₀) (hns'_ne : ∀ {t : Fin r}, t ≠ t₀ → ns' t = ns t)
    (e₀ : ZMod p × ZMod q₀ ≃ ZMod (ns t₀)) :
    ZMod p × (∀ t : Fin r, ZMod (ns' t)) ≃ (∀ t : Fin r, ZMod (ns t)) where
  toFun := fun uy t =>
    if ht : t = t₀ then
      zmodCast (congrArg ns ht.symm) (e₀ (uy.fst, zmodCast hns'_t₀ (uy.snd t₀)))
    else
      zmodCast (hns'_ne ht) (uy.snd t)
  invFun := fun x =>
    ((e₀.symm (x t₀)).fst,
     fun t => if ht : t = t₀ then
       zmodCast ((congrArg ns' ht).trans hns'_t₀).symm (e₀.symm (x t₀)).snd
     else
       zmodCast (hns'_ne ht).symm (x t))
  left_inv := fun uy => by
    apply Prod.ext
    · simp
    · funext t
      by_cases ht : t = t₀
      · subst ht
        simp
      · simp [ht]
  right_inv := fun x => by
    funext t
    by_cases ht : t = t₀
    · subst ht
      simp
    · simp [ht]

end GroupTransformHelpers

section MeshulamUncertainty

variable {K : Type*} [Field K] [CharZero K]

private theorem abelianDFT_support_ge_meshulamBound_aux (n : ℕ) :
    ∀ (r : ℕ) (ns : Fin r → ℕ) [∀ t, NeZero (ns t)] (ζ : Fin r → K),
      (∀ t : Fin r, IsPrimitiveRoot (ζ t) (ns t)) →
      ∀ (f : (∀ t : Fin r, ZMod (ns t)) → K), f ≠ 0 →
      ∀ (k : ℕ), {x : ∀ t : Fin r, ZMod (ns t) | f x ≠ 0}.ncard ≤ k →
      ∏ t : Fin r, ns t = n →
      meshulamBound n k ≤ {ξ : ∀ t : Fin r, ZMod (ns t) | abelianDFT ζ f ξ ≠ 0}.ncard := by
  classical
  refine Nat.strongRecOn n fun n ih => ?_
  intro r ns hne_ns ζ hζ f hf k hk hn_eq
  have hn_pos : 0 < n := hn_eq ▸ Finset.prod_pos fun t _ => NeZero.pos (ns t)
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · exfalso
    have hemp : {x : ∀ t : Fin r, ZMod (ns t) | f x ≠ 0} = ∅ :=
      (Set.ncard_eq_zero (Set.toFinite _)).mp (Nat.eq_zero_of_le_zero hk)
    refine hf (funext fun x => ?_)
    by_contra hfx
    exact Set.eq_empty_iff_forall_notMem.mp hemp x hfx
  · by_cases hnk : n ≤ k
    · rw [meshulamBound_of_le hn_pos hnk]
      obtain ⟨ξ₀, hξ₀⟩ := abelianDFT_ne_zero_of_ne_zero hζ hf
      exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨ξ₀, hξ₀⟩
    · -- Inductive case `1 ≤ k < n`: peel a prime factor `p ∣ ns t₀` from a nontrivial coordinate.
      push Not at hnk
      have hn2 : 2 ≤ n := by omega
      have ht₀_ex : ∃ t₀ : Fin r, 2 ≤ ns t₀ := by
        by_contra hall1
        push Not at hall1
        have hprod1 : ∏ t : Fin r, ns t = 1 :=
          Finset.prod_eq_one fun t _ => by
            have hpos := NeZero.pos (ns t)
            have hle := hall1 t
            omega
        omega
      obtain ⟨t₀, ht₀⟩ := ht₀_ex
      let p := (ns t₀).minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hp_dvd : p ∣ ns t₀ := Nat.minFac_dvd (ns t₀)
      let q₀ := ns t₀ / p
      have hpq₀ : p * q₀ = ns t₀ := Nat.mul_div_cancel' hp_dvd
      have hq₀_pos : 0 < q₀ := by
        rcases Nat.eq_zero_or_pos q₀ with h0 | hp0
        · exfalso
          change q₀ = 0 at h0
          rw [h0, mul_zero] at hpq₀
          omega
        · exact hp0
      let ns' : Fin r → ℕ := Function.update ns t₀ q₀
      have hns'_ne : ∀ t : Fin r, NeZero (ns' t) := fun t =>
        ⟨by
          by_cases ht : t = t₀
          · subst ht
            simp only [ns', Function.update_self]
            omega
          · simp only [ns', Function.update_of_ne ht]
            exact NeZero.ne (ns t)⟩
      have hprod_ns' : p * (∏ t : Fin r, ns' t) = n := by
        have h1 := Finset.mul_prod_erase Finset.univ ns (Finset.mem_univ t₀)
        have h2 := Finset.mul_prod_erase Finset.univ ns' (Finset.mem_univ t₀)
        have herase : ∏ t ∈ Finset.univ.erase t₀, ns' t =
            ∏ t ∈ Finset.univ.erase t₀, ns t :=
          Finset.prod_congr rfl fun t ht => by
            simp [ns', Function.update_of_ne (Finset.ne_of_mem_erase ht)]
        simp only [ns', Function.update_self] at h2
        calc p * ∏ t : Fin r, ns' t
            = p * (q₀ * ∏ t ∈ Finset.univ.erase t₀, ns' t) := by rw [← h2]
          _ = ns t₀ * ∏ t ∈ Finset.univ.erase t₀, ns t := by rw [herase, ← mul_assoc, hpq₀]
          _ = n := h1.trans hn_eq
      let : ∀ t : Fin r, NeZero (ns' t) := hns'_ne
      let d := ∏ t : Fin r, ns' t
      have hd_pos : 0 < d := Finset.prod_pos fun t _ => NeZero.pos (ns' t)
      have hd_lt : d < n := hprod_ns' ▸ lt_mul_of_one_lt_left hd_pos hp.one_lt
      let ζ' : Fin r → K := Function.update ζ t₀ (ζ t₀ ^ p)
      have hζ' : ∀ t : Fin r, IsPrimitiveRoot (ζ' t) (ns' t) := fun t => by
        by_cases ht : t = t₀
        · subst ht
          simp only [ζ', ns', Function.update_self]
          exact (hζ t).pow (NeZero.pos (ns t)) hpq₀.symm
        · simp only [ζ', ns', Function.update_of_ne ht]
          exact hζ t
      let ω : K := ζ t₀ ^ q₀
      have hω : IsPrimitiveRoot ω p :=
        (hζ t₀).pow (NeZero.pos (ns t₀)) (mul_comm p q₀ ▸ hpq₀.symm)
      have : Fact p.Prime := ⟨hp⟩
      have : NeZero q₀ := ⟨by omega⟩
      have hns'_t₀ : ns' t₀ = q₀ := Function.update_self t₀ q₀ ns
      have hns'_ne_t₀ : ∀ {t : Fin r}, t ≠ t₀ → ns' t = ns t := fun ht =>
        Function.update_of_ne ht q₀ ns
      -- Cooley–Tukey split of `ZMod (ns t₀)` into coset index `ZMod p` and subgroup `ZMod q₀`.
      let e_time : ZMod p × (∀ t : Fin r, ZMod (ns' t)) ≃ (∀ t : Fin r, ZMod (ns t)) :=
        piUpdateZModEquiv ns t₀ p q₀ ns' hns'_t₀ hns'_ne_t₀
          ((Equiv.prodComm (ZMod p) (ZMod q₀)).trans
            (zmodProdEquiv q₀ p (ns t₀) (mul_comm p q₀ ▸ hpq₀)))
      let e_freq : ZMod p × (∀ t : Fin r, ZMod (ns' t)) ≃ (∀ t : Fin r, ZMod (ns t)) :=
        piUpdateZModEquiv ns t₀ p q₀ ns' hns'_t₀ hns'_ne_t₀
          (zmodProdEquiv p q₀ (ns t₀) hpq₀)
      let fu : ZMod p → (∀ t : Fin r, ZMod (ns' t)) → K := fun u y => f (e_time (u, y))
      have hdft_factor : ∀ (v : ZMod p) (ψ : ∀ t : Fin r, ZMod (ns' t)),
          abelianDFT ζ f (e_freq (v, ψ)) =
            zmodDFT ω (fun u => ζ t₀ ^ (u.val * (ψ t₀).val) *
              abelianDFT ζ' (fu u) ψ) v := by
        intro v ψ
        dsimp only [abelianDFT, zmodDFT]
        rw [← Equiv.sum_comp e_time, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ => ?_
        have hinner :
            f (e_time (u, y)) * (∏ t : Fin r,
              ζ t ^ ((e_time (u, y) t).val * (e_freq (v, ψ) t).val)) =
            f (e_time (u, y)) * (∏ t : Fin r, ζ' t ^ ((y t).val * (ψ t).val)) *
              ζ t₀ ^ (u.val * (ψ t₀).val) * ω ^ (u.val * v.val) := by
          rw [mul_assoc, mul_assoc]
          congr 1
          have h1 := (Finset.mul_prod_erase Finset.univ
            (fun t => ζ t ^ ((e_time (u, y) t).val * (e_freq (v, ψ) t).val))
            (Finset.mem_univ t₀)).symm
          have h2 := (Finset.mul_prod_erase Finset.univ
            (fun t => ζ' t ^ ((y t).val * (ψ t).val)) (Finset.mem_univ t₀)).symm
          rw [h1, h2]
          have herase : (∏ t ∈ Finset.univ.erase t₀,
                ζ t ^ ((e_time (u, y) t).val * (e_freq (v, ψ) t).val)) =
              ∏ t ∈ Finset.univ.erase t₀, ζ' t ^ ((y t).val * (ψ t).val) :=
            Finset.prod_congr rfl fun t ht => by
              have hne : t ≠ t₀ := Finset.ne_of_mem_erase ht
              have h1v : (e_time (u, y) t).val = (y t).val := by
                simp [e_time, piUpdateZModEquiv, hne]
              have h2v : (e_freq (v, ψ) t).val = (ψ t).val := by
                simp [e_freq, piUpdateZModEquiv, hne]
              simp [h1v, h2v, ζ', Function.update_of_ne hne]
          rw [herase]
          have hxt0 : (e_time (u, y) t₀).val = p * (y t₀).val + u.val := by
            simp [e_time, piUpdateZModEquiv, zmodProdEquiv_val]
          have hξt0 : (e_freq (v, ψ) t₀).val = q₀ * v.val + (ψ t₀).val := by
            simp [e_freq, piUpdateZModEquiv, zmodProdEquiv_val]
          rw [hxt0, hξt0]
          simp only [ζ', Function.update_self, ω]
          have hexp : (p * (y t₀).val + u.val) * (q₀ * v.val + (ψ t₀).val) =
              (ns t₀) * ((y t₀).val * v.val) + p * ((y t₀).val * (ψ t₀).val) +
                u.val * (ψ t₀).val + q₀ * (u.val * v.val) := by
            rw [← hpq₀]
            ring
          rw [hexp, pow_add, pow_add, pow_add, pow_mul, (hζ t₀).pow_eq_one, one_pow, one_mul,
            pow_mul, pow_mul]
          ring
        dsimp only [fu]
        rw [hinner]
        ring
      -- Pigeonhole across the `m = |M|` active cosets to find a sparse slice `fu u₀`.
      let M : Finset (ZMod p) := Finset.univ.filter fun u => fu u ≠ 0
      have hM_nonempty : M.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        refine hf (funext fun x => ?_)
        obtain ⟨⟨u, y⟩, rfl⟩ := e_time.surjective x
        have hu_zero : fu u = 0 := by
          by_contra hne
          exact Finset.notMem_empty u (hemp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ u, hne⟩)
        exact congrFun hu_zero y
      let m := M.card
      have hm1 : 1 ≤ m := Finset.Nonempty.card_pos hM_nonempty
      have hmp : m ≤ p := (Finset.card_le_univ M).trans_eq (ZMod.card p)
      let supp_u : ZMod p → ℕ := fun u =>
        (Finset.univ.filter fun y : ∀ t : Fin r, ZMod (ns' t) => fu u y ≠ 0).card
      have hsum_supp : ∑ u ∈ M, supp_u u ≤ k := by
        have htot : (∑ u : ZMod p, supp_u u) =
            {x : ∀ t : Fin r, ZMod (ns t) | f x ≠ 0}.ncard := by
          rw [ncard_setOf_eq_card_filter, Finset.card_filter, ← Equiv.sum_comp e_time,
            Fintype.sum_prod_type]
          refine (Finset.sum_congr rfl fun u _ => ?_).symm
          dsimp only [supp_u, fu]
          rw [Finset.card_filter]
        have hsub_M : ∑ u ∈ M, supp_u u ≤ ∑ u : ZMod p, supp_u u :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ M)
        omega
      have hm_pos_u : ∀ u ∈ M, 1 ≤ supp_u u := fun u hu => by
        have hne : fu u ≠ 0 := (Finset.mem_filter.mp hu).right
        have hex : ∃ y, fu u y ≠ 0 := by
          by_contra h0
          push Not at h0
          exact hne (funext h0)
        obtain ⟨y, hy⟩ := hex
        exact Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩⟩
      have hmk : m ≤ k := by
        calc m = ∑ _ ∈ M, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
          _ ≤ ∑ u ∈ M, supp_u u := Finset.sum_le_sum hm_pos_u
          _ ≤ k := hsum_supp
      have hu₀_ex : ∃ u₀ ∈ M, supp_u u₀ ≤ k / m := by
        by_contra hall_gt
        push Not at hall_gt
        have hge : m * (k / m + 1) ≤ ∑ u ∈ M, supp_u u := by
          calc m * (k / m + 1) = ∑ _ ∈ M, (k / m + 1) := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ ∑ u ∈ M, supp_u u := Finset.sum_le_sum fun u hu => hall_gt u hu
        have hlt_div : k < m * (k / m + 1) := by
          rw [mul_add, mul_one]
          linarith only [Nat.div_add_mod k m, Nat.mod_lt k hm1]
        omega
      obtain ⟨u₀, hu₀M, hu₀_le⟩ := hu₀_ex
      have hfu₀_ne : fu u₀ ≠ 0 := (Finset.mem_filter.mp hu₀M).right
      have hu₀_le_d : supp_u u₀ ≤ d := by
        calc supp_u u₀ ≤ Fintype.card (∀ t : Fin r, ZMod (ns' t)) := Finset.card_le_univ _
          _ = d := by simp [d]
      have hncard_u₀ : {y : ∀ t : Fin r, ZMod (ns' t) | fu u₀ y ≠ 0}.ncard ≤ min d (k / m) := by
        rw [ncard_setOf_eq_card_filter]
        exact le_min hu₀_le_d hu₀_le
      -- Apply the induction hypothesis to `fu u₀`, then Tao's bound on each active fiber `ψ ∈ Ψ`.
      have hih := ih d hd_lt r ns' ζ' hζ' (fu u₀) hfu₀_ne (min d (k / m)) hncard_u₀ rfl
      let Ψ : Finset (∀ t : Fin r, ZMod (ns' t)) :=
        Finset.univ.filter fun ψ => abelianDFT ζ' (fu u₀) ψ ≠ 0
      have hΨ_card : meshulamBound d (min d (k / m)) ≤ Ψ.card := by
        rwa [ncard_setOf_eq_card_filter] at hih
      have hfiber_lb : ∀ ψ ∈ Ψ,
          p + 1 - m ≤
            (Finset.univ.filter fun v : ZMod p => abelianDFT ζ f (e_freq (v, ψ)) ≠ 0).card := by
        intro ψ hψ
        let gψ : ZMod p → K := fun u =>
          ζ t₀ ^ (u.val * (ψ t₀).val) * abelianDFT ζ' (fu u) ψ
        have hgψ_ne : gψ ≠ 0 := by
          intro hg0
          have hu0 := congrFun hg0 u₀
          dsimp only [gψ] at hu0
          have hζ_ne0 : ζ t₀ ^ (u₀.val * (ψ t₀).val) ≠ 0 :=
            pow_ne_zero _ ((hζ t₀).ne_zero (NeZero.ne (ns t₀)))
          exact (Finset.mem_filter.mp hψ).right ((mul_eq_zero.mp hu0).resolve_left hζ_ne0)
        have hgψ_supp : {u : ZMod p | gψ u ≠ 0}.ncard ≤ m := by
          have hsub : {u : ZMod p | gψ u ≠ 0} ⊆ (M : Set (ZMod p)) := fun u hu => by
            rw [Finset.mem_coe]
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, fun hfu0 => hu ?_⟩
            simp [gψ, abelianDFT, hfu0]
          exact (Set.ncard_le_ncard hsub M.finite_toSet).trans_eq (Set.ncard_coe_finset M)
        have htao_ψ := tao_prime_uncertainty hω hgψ_ne
        have hdft_eq_card : {v : ZMod p | zmodDFT ω gψ v ≠ 0}.ncard =
            (Finset.univ.filter fun v : ZMod p => abelianDFT ζ f (e_freq (v, ψ)) ≠ 0).card := by
          rw [ncard_setOf_eq_card_filter]
          congr 1
          ext v
          simp [hdft_factor v ψ, gψ]
        omega
      -- Combine fiber lower bounds via `meshulamBound_step_le`.
      have htot_dft :
          Ψ.card * (p + 1 - m) ≤
            {ξ : ∀ t : Fin r, ZMod (ns t) | abelianDFT ζ f ξ ≠ 0}.ncard := by
        have heq_tot : {ξ : ∀ t : Fin r, ZMod (ns t) | abelianDFT ζ f ξ ≠ 0}.ncard =
            ∑ ψ : ∀ t : Fin r, ZMod (ns' t),
              (Finset.univ.filter fun v : ZMod p =>
                abelianDFT ζ f (e_freq (v, ψ)) ≠ 0).card := by
          rw [ncard_setOf_eq_card_filter, Finset.card_filter, ← Equiv.sum_comp e_freq,
            Fintype.sum_prod_type, Finset.sum_comm]
          refine Finset.sum_congr rfl fun ψ _ => ?_
          rw [Finset.card_filter]
        rw [heq_tot]
        calc Ψ.card * (p + 1 - m) = ∑ _ ∈ Ψ, (p + 1 - m) := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ ψ ∈ Ψ, (Finset.univ.filter fun v : ZMod p =>
                abelianDFT ζ f (e_freq (v, ψ)) ≠ 0).card := Finset.sum_le_sum hfiber_lb
          _ ≤ ∑ ψ : ∀ t : Fin r, ZMod (ns' t),
                (Finset.univ.filter fun v : ZMod p =>
                  abelianDFT ζ f (e_freq (v, ψ)) ≠ 0).card :=
              Finset.sum_le_sum_of_subset (Finset.subset_univ Ψ)
      have hstep := meshulamBound_step_le (d := d) hm1 hmp hmk
      rw [hprod_ns'] at hstep
      exact hstep.trans ((Nat.mul_le_mul_right (p + 1 - m) hΨ_card).trans htot_dft)

/-- **Meshulam's uncertainty theorem — lower bound** (Meshulam, 2006; exact locator not verified
offline): for every finite abelian product `G = ∀ t : Fin r, ZMod (ns t)` of order `n = ∏ t, ns t`,
every `[Field K] [CharZero K]` with primitive `ns t`-th roots `ζ t`, and every nonzero `f : G → K`
with `|supp(f)| ≤ k`, `meshulamBound n k ≤ |supp(abelianDFT ζ f)|`. -/
theorem abelianDFT_support_ge_meshulamBound
    {r : ℕ} {ns : Fin r → ℕ} [∀ t, NeZero (ns t)] {ζ : Fin r → K}
    (hζ : ∀ t : Fin r, IsPrimitiveRoot (ζ t) (ns t))
    {f : (∀ t : Fin r, ZMod (ns t)) → K} (hf : f ≠ 0) {k : ℕ}
    (hk : {x : ∀ t : Fin r, ZMod (ns t) | f x ≠ 0}.ncard ≤ k) :
    meshulamBound (∏ t : Fin r, ns t) k ≤
      {ξ : ∀ t : Fin r, ZMod (ns t) | abelianDFT ζ f ξ ≠ 0}.ncard :=
  abelianDFT_support_ge_meshulamBound_aux (∏ t : Fin r, ns t) r ns ζ hζ f hf k hk rfl

private theorem card_image_range_zmod {p m : ℕ} (hm : m ≤ p) :
    ((Finset.range m).image (Nat.cast : ℕ → ZMod p)).card = m := by
  rw [Finset.card_image_of_injOn (fun a ha b hb hab => by
    have ha' : a < p := (Finset.mem_range.mp ha).trans_le hm
    have hb' : b < p := (Finset.mem_range.mp hb).trans_le hm
    simpa only [ZMod.val_natCast_of_lt ha', ZMod.val_natCast_of_lt hb'] using
      congrArg ZMod.val hab), Finset.card_range]

private theorem mem_image_range_zmod_iff {p m : ℕ} [NeZero p] (hm : m ≤ p) (q : ℕ) :
    (q : ZMod p) ∈ (Finset.range m).image (Nat.cast : ℕ → ZMod p) ↔ q % p < m := by
  simp only [Finset.mem_image, Finset.mem_range]
  refine ⟨fun ⟨a, ham, haq⟩ => ?_, fun hlt => ⟨q % p, hlt, ?_⟩⟩
  · have hap : a < p := ham.trans_le hm
    have hv := congrArg ZMod.val haq
    rw [ZMod.val_natCast_of_lt hap, ZMod.val_natCast] at hv
    omega
  · apply ZMod.val_injective p
    rw [ZMod.val_natCast_of_lt (hlt.trans_le hm), ZMod.val_natCast]

private def zmodStepEmb (N s m : ℕ) (q : Fin m) : ZMod N :=
  ((s * q.val : ℕ) : ZMod N)

private theorem zmod_filter_dvd_eq_image {N s m : ℕ} [NeZero N] (hs : 0 < s) (hsm : s * m = N) :
    (∀ q : Fin m, s * q.val < N) ∧
    Function.Injective (zmodStepEmb N s m) ∧
    (Finset.univ.filter fun z : ZMod N => s ∣ z.val) = Finset.univ.image (zmodStepEmb N s m) := by
  have hlt : ∀ q : Fin m, s * q.val < N := fun q =>
    hsm ▸ Nat.mul_lt_mul_of_pos_left q.isLt hs
  have hinj : Function.Injective (zmodStepEmb N s m) := fun q₁ q₂ heq => by
    have hv := congrArg ZMod.val heq
    dsimp only [zmodStepEmb] at hv
    rw [ZMod.val_natCast_of_lt (hlt q₁), ZMod.val_natCast_of_lt (hlt q₂)] at hv
    exact Fin.ext (Nat.mul_left_cancel hs hv)
  refine ⟨hlt, hinj, ?_⟩
  ext z
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  refine ⟨fun ⟨q, hq⟩ => ?_, fun ⟨q, hq⟩ => ?_⟩
  · have hq_lt : q < m := Nat.lt_of_mul_lt_mul_left (by
      rw [← hq, hsm]
      exact z.val_lt)
    refine ⟨⟨q, hq_lt⟩, ?_⟩
    dsimp only [zmodStepEmb]
    rw [← hq, ZMod.natCast_zmod_val]
  · rw [← hq]
    dsimp only [zmodStepEmb]
    rw [ZMod.val_natCast_of_lt (hlt q)]
    exact dvd_mul_right s q.val

private def zmodStepModEmb (N s p u_max v_max : ℕ) (uv : Fin u_max × Fin v_max) : ZMod N :=
  ((s * (p * uv.fst.val + uv.snd.val) : ℕ) : ZMod N)

private theorem zmod_filter_dvd_mod_eq_image {N s p u_max v_max : ℕ} [NeZero N]
    (hs : 0 < s) (hp : 0 < p) (hv : v_max ≤ p) (hN : s * (p * u_max) = N) :
    (∀ uv : Fin u_max × Fin v_max, s * (p * uv.fst.val + uv.snd.val) < N) ∧
    Function.Injective (zmodStepModEmb N s p u_max v_max) ∧
    (Finset.univ.filter fun z : ZMod N => s ∣ z.val ∧ (z.val / s) % p < v_max) =
      Finset.univ.image (zmodStepModEmb N s p u_max v_max) := by
  have hlt : ∀ uv : Fin u_max × Fin v_max, s * (p * uv.fst.val + uv.snd.val) < N := fun uv => by
    have hv_p : uv.snd.val < p := uv.snd.isLt.trans_le hv
    have h1 : p * uv.fst.val + uv.snd.val < p * u_max := by
      calc p * uv.fst.val + uv.snd.val < p * (uv.fst.val + 1) := by
            rw [mul_add, mul_one]
            omega
        _ ≤ p * u_max := Nat.mul_le_mul_left p uv.fst.isLt
    exact hN ▸ Nat.mul_lt_mul_of_pos_left h1 hs
  have hinj : Function.Injective (zmodStepModEmb N s p u_max v_max) := fun uv₁ uv₂ heq => by
    have hv' := congrArg ZMod.val heq
    dsimp only [zmodStepModEmb] at hv'
    rw [ZMod.val_natCast_of_lt (hlt uv₁), ZMod.val_natCast_of_lt (hlt uv₂)] at hv'
    have hp_eq := Nat.mul_left_cancel hs hv'
    have hv1 : uv₁.snd.val < p := uv₁.snd.isLt.trans_le hv
    have hv2 : uv₂.snd.val < p := uv₂.snd.isLt.trans_le hv
    have hdiv := congrArg (· / p) hp_eq
    rw [Nat.mul_add_div hp, Nat.div_eq_zero_iff.mpr (Or.inr hv1), add_zero,
      Nat.mul_add_div hp, Nat.div_eq_zero_iff.mpr (Or.inr hv2), add_zero] at hdiv
    have hmod := congrArg (· % p) hp_eq
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hv1, Nat.mul_add_mod, Nat.mod_eq_of_lt hv2] at hmod
    exact Prod.ext (Fin.ext hdiv) (Fin.ext hmod)
  refine ⟨hlt, hinj, ?_⟩
  ext z
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  refine ⟨fun ⟨⟨q, hq⟩, hmod⟩ => ?_, fun ⟨uv, huv⟩ => ?_⟩
  · have hq_div : z.val / s = q := by rw [hq, Nat.mul_div_right _ hs]
    rw [hq_div] at hmod
    have hq_lt : q < p * u_max := Nat.lt_of_mul_lt_mul_left (by
      rw [← hq, hN]
      exact z.val_lt)
    have hu_lt : q / p < u_max := Nat.div_lt_of_lt_mul (mul_comm p u_max ▸ hq_lt)
    refine ⟨(⟨q / p, hu_lt⟩, ⟨q % p, hmod⟩), ?_⟩
    dsimp only [zmodStepModEmb]
    rw [Nat.div_add_mod, ← hq, ZMod.natCast_zmod_val]
  · rw [← huv]
    dsimp only [zmodStepModEmb]
    rw [ZMod.val_natCast_of_lt (hlt uv)]
    refine ⟨dvd_mul_right s _, ?_⟩
    rw [Nat.mul_div_right _ hs, Nat.mul_add_mod, Nat.mod_eq_of_lt (uv.snd.isLt.trans_le hv)]
    exact uv.snd.isLt

omit [CharZero K] in
private theorem ncard_prod_ne_zero_of_dvd {r : ℕ} {ns : Fin r → ℕ} [∀ t, NeZero (ns t)]
    [DecidableEq K] (t₀ : Fin r) (g : ∀ t : Fin r, ZMod (ns t) → K)
    (s m : Fin r → ℕ)
    (hother : ∀ t ≠ t₀, ∀ z : ZMod (ns t), g t z ≠ 0 ↔ s t ∣ z.val)
    (hs_pos : ∀ t ≠ t₀, 0 < s t) (hsm : ∀ t ≠ t₀, s t * m t = ns t) :
    {x : ∀ t : Fin r, ZMod (ns t) | (∏ t : Fin r, g t (x t)) ≠ 0}.ncard =
      (Finset.univ.filter fun z : ZMod (ns t₀) => g t₀ z ≠ 0).card *
        ∏ t ∈ Finset.univ.erase t₀, m t := by
  rw [ncard_setOf_eq_card_filter]
  have hpi : (Finset.univ.filter fun x : ∀ t : Fin r, ZMod (ns t) =>
        (∏ t : Fin r, g t (x t)) ≠ 0) =
      Fintype.piFinset fun t => Finset.univ.filter fun z : ZMod (ns t) => g t z ≠ 0 := by
    ext x
    simp [Finset.prod_ne_zero_iff]
  rw [hpi, Fintype.card_piFinset, (Finset.mul_prod_erase Finset.univ
    (fun t => (Finset.univ.filter fun z : ZMod (ns t) => g t z ≠ 0).card)
    (Finset.mem_univ t₀)).symm]
  congr 1
  refine Finset.prod_congr rfl fun t ht => ?_
  have hne : t ≠ t₀ := Finset.ne_of_mem_erase ht
  have hiff : (Finset.univ.filter fun z : ZMod (ns t) => g t z ≠ 0) =
      Finset.univ.filter fun z : ZMod (ns t) => s t ∣ z.val := by
    ext z
    simp [hother t hne z]
  obtain ⟨_, hinj, himg⟩ := zmod_filter_dvd_eq_image (N := ns t) (hs_pos t hne) (hsm t hne)
  rw [hiff, himg, Finset.card_image_of_injective _ hinj, Finset.card_fin]

/-- The abelian DFT of a coordinatewise product function factors as the product of the
coordinatewise 1D cyclic DFTs. -/
private theorem abelianDFT_prod {R : Type*} [CommRing R] {r : ℕ} {ns : Fin r → ℕ}
    [∀ t, NeZero (ns t)]
    (ζ : Fin r → R) (g : ∀ t : Fin r, ZMod (ns t) → R) (ξ : ∀ t : Fin r, ZMod (ns t)) :
    abelianDFT ζ (fun x => ∏ t : Fin r, g t (x t)) ξ =
      ∏ t : Fin r, zmodDFT (ζ t) (g t) (ξ t) := by
  dsimp only [abelianDFT, zmodDFT]
  simp_rw [← Finset.prod_mul_distrib]
  exact prod_sum_zmod_group r ns (fun t z => g t z * ζ t ^ (z.val * (ξ t).val))

/-- The cyclic DFT of a subgroup indicator `1_{s ∣ z.val}` (for `s * d = N`) over a
characteristic-zero field is nonzero at `ξ` if and only if `d ∣ ξ.val`. -/
private theorem zmodDFT_indicator_dvd_ne_zero_iff {N s d : ℕ} [NeZero N] {ζ : K}
    (hζ : IsPrimitiveRoot ζ N) (hs : 0 < s) (hd : 0 < d) (hsm : s * d = N) (ξ : ZMod N) :
    zmodDFT ζ (fun z : ZMod N => if s ∣ z.val then (1 : K) else 0) ξ ≠ 0 ↔ d ∣ ξ.val := by
  dsimp only [zmodDFT]
  obtain ⟨hlt_s, hinj_s, himg_s⟩ := zmod_filter_dvd_eq_image (N := N) hs hsm
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun z : ZMod N => s ∣ z.val))
    (fun z _ hz => by
      have hnd : ¬ (s ∣ z.val) := fun h => hz (Finset.mem_filter.mpr ⟨Finset.mem_univ z, h⟩)
      simp [hnd])]
  rw [himg_s, Finset.sum_image fun q₁ _ q₂ _ h => hinj_s h]
  let μ : K := (ζ ^ s) ^ ξ.val
  have hμ_prim : IsPrimitiveRoot (ζ ^ s) d :=
    hζ.pow (NeZero.pos N) (mul_comm s d ▸ hsm.symm)
  have hterm_s : ∀ q : Fin d,
      (if s ∣ (zmodStepEmb N s d q).val then (1 : K) else 0) *
        ζ ^ ((zmodStepEmb N s d q).val * ξ.val) = μ ^ q.val := fun q => by
    simp only [μ, zmodStepEmb, ZMod.val_natCast_of_lt (hlt_s q),
      dvd_mul_right s q.val, ↓reduceIte, one_mul]
    rw [← pow_mul, ← pow_mul, mul_assoc, mul_comm q.val ξ.val]
  simp_rw [hterm_s]
  rw [Fin.sum_univ_eq_sum_range (fun q => μ ^ q) d]
  by_cases hdvd_ξ : d ∣ ξ.val
  · simp only [hdvd_ξ, iff_true]
    have hμ1 : μ = 1 := (hμ_prim.pow_eq_one_iff_dvd ξ.val).mpr hdvd_ξ
    simp only [hμ1, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    exact Nat.cast_ne_zero.mpr (by omega)
  · simp only [hdvd_ξ, iff_false, not_not]
    have hμ_ne1 : μ ≠ 1 := fun h1 => hdvd_ξ ((hμ_prim.pow_eq_one_iff_dvd ξ.val).mp h1)
    have hμ_pow : μ ^ d = 1 := by
      dsimp only [μ]
      rw [← pow_mul, mul_comm, pow_mul, hμ_prim.pow_eq_one, one_pow]
    exact geom_sum_eq_zero_of_pow_eq_one hμ_pow hμ_ne1

omit [CharZero K] in
/-- Poisson subsampling formula for `zmodDFT`: when `a₀ * (p * d₀) = N`, the DFT of the subsampled
function `fun z => if a₀ ∣ z.val then h (z.val / a₀) else 0` vanishes off `d₀ ∣ ξ.val` and equals
`d₀ * zmodDFT (ζ ^ (d₀ * a₀)) h (ξ.val / d₀)` on `d₀ ∣ ξ.val`. -/
private theorem zmodDFT_subsampled_eq {N a₀ p d₀ : ℕ} [NeZero N] [NeZero p] {ζ : K}
    (hζ : IsPrimitiveRoot ζ N) (ha₀ : 0 < a₀) (hp : 0 < p) (hN : a₀ * (p * d₀) = N)
    (h : ZMod p → K) (ξ : ZMod N) :
    zmodDFT ζ (fun z : ZMod N => if a₀ ∣ z.val then h ((z.val / a₀ : ℕ) : ZMod p) else 0) ξ =
      if d₀ ∣ ξ.val then
        (d₀ : K) * zmodDFT (ζ ^ (d₀ * a₀)) h ((ξ.val / d₀ : ℕ) : ZMod p)
      else 0 := by
  dsimp only [zmodDFT]
  obtain ⟨hlt_uv, hinj_uv, himg_uv⟩ :=
    zmod_filter_dvd_mod_eq_image (N := N) ha₀ hp le_rfl hN
  have himg_a₀ : (Finset.univ.filter fun z : ZMod N => a₀ ∣ z.val) =
      Finset.univ.image (zmodStepModEmb N a₀ p d₀ p) :=
    himg_uv ▸ Finset.ext fun z => by simp [Nat.mod_lt _ hp]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun z : ZMod N => a₀ ∣ z.val))
      (fun z _ hz => mul_eq_zero_of_left
        (ite_eq_right fun hd => absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hd⟩) hz) _),
    himg_a₀, Finset.sum_image (fun _ _ _ _ heq => hinj_uv heq), Fintype.sum_prod_type]
  let μ₀ : K := (ζ ^ (a₀ * p)) ^ ξ.val
  have hμ₀_prim : IsPrimitiveRoot (ζ ^ (a₀ * p)) d₀ :=
    hζ.pow (NeZero.pos N) (by linarith [mul_assoc a₀ p d₀])
  have hω_prim : IsPrimitiveRoot (ζ ^ (d₀ * a₀)) p :=
    hζ.pow (NeZero.pos N) (by rw [← hN, mul_comm d₀ a₀, mul_assoc, mul_comm d₀ p])
  have hsplit_uv : ∀ u : Fin d₀,
      (∑ v : Fin p,
        (if a₀ ∣ (zmodStepModEmb N a₀ p d₀ p (u, v)).val then
          h ((((zmodStepModEmb N a₀ p d₀ p (u, v)).val / a₀ : ℕ) : ZMod p))
         else 0) *
          ζ ^ ((zmodStepModEmb N a₀ p d₀ p (u, v)).val * ξ.val)) =
      μ₀ ^ u.val * ∑ v : Fin p, h (v.val : ZMod p) * ζ ^ (a₀ * v.val * ξ.val) := fun u => by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [μ₀, zmodStepModEmb, ZMod.val_natCast_of_lt (hlt_uv (u, v)),
      dvd_mul_right a₀ _, ↓reduceIte, Nat.mul_div_right _ ha₀]
    have hz_mod : (((p * u.val + v.val : ℕ) : ZMod p)) = (v.val : ZMod p) := by simp
    have hexp : a₀ * (p * u.val + v.val) * ξ.val =
        (a₀ * p) * ξ.val * u.val + a₀ * v.val * ξ.val := by ring
    rw [hz_mod, hexp, pow_add, ← pow_mul, ← pow_mul]
    ring
  simp_rw [hsplit_uv, ← Finset.sum_mul]
  rw [Fin.sum_univ_eq_sum_range (fun u => μ₀ ^ u) d₀]
  by_cases hdvd_ξ : d₀ ∣ ξ.val
  · have hμ₀_1 : μ₀ = 1 := (hμ₀_prim.pow_eq_one_iff_dvd ξ.val).mpr hdvd_ξ
    simp only [hdvd_ξ, ↓reduceIte]
    rw [hμ₀_1]
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    congr 1
    let qξ := ξ.val / d₀
    have hqξ : d₀ * qξ = ξ.val := Nat.mul_div_cancel' hdvd_ξ
    rw [← Equiv.sum_comp (finEquivZMod p)]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [finEquivZMod, Equiv.coe_fn_mk, ZMod.val_natCast_of_lt v.isLt]
    congr 1
    have hexp1 : a₀ * v.val * ξ.val = (d₀ * a₀) * (v.val * qξ) := by
      rw [← hqξ, mul_comm d₀ a₀, mul_assoc a₀, mul_left_comm v.val d₀, ← mul_assoc]
    rw [hexp1, pow_mul, pow_eq_pow_mod (v.val * qξ) hω_prim.pow_eq_one,
      pow_eq_pow_mod (v.val * (qξ : ZMod p).val) hω_prim.pow_eq_one,
      ZMod.val_natCast, Nat.mul_mod, Nat.mod_eq_of_lt v.isLt]
  · simp only [hdvd_ξ, ↓reduceIte]
    have hμ₀_ne1 : μ₀ ≠ 1 := fun h1 => hdvd_ξ ((hμ₀_prim.pow_eq_one_iff_dvd ξ.val).mp h1)
    have hμ₀_pow : μ₀ ^ d₀ = 1 := by
      rw [← pow_mul, mul_comm ξ.val d₀, pow_mul, hμ₀_prim.pow_eq_one, one_pow]
    rw [geom_sum_eq_zero_of_pow_eq_one hμ₀_pow hμ₀_ne1, zero_mul]

/-- **Meshulam's uncertainty theorem — exact attainment** (Meshulam, 2006; exact locator not
verified offline): for every finite abelian product `G = ∀ t : Fin r, ZMod (ns t)` of order
`n = ∏ t, ns t` and every `1 ≤ k ≤ n`, there exists a nonzero `f : G → K` with `|supp(f)| ≤ k` and
exact equality `|supp(abelianDFT ζ f)| = meshulamBound n k`. -/
theorem exists_abelianDFT_support_eq_meshulamBound
    {r : ℕ} {ns : Fin r → ℕ} [∀ t, NeZero (ns t)] {ζ : Fin r → K}
    (hζ : ∀ t : Fin r, IsPrimitiveRoot (ζ t) (ns t)) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ ∏ t : Fin r, ns t) :
    ∃ f : (∀ t : Fin r, ZMod (ns t)) → K,
      f ≠ 0 ∧ {x : ∀ t : Fin r, ZMod (ns t) | f x ≠ 0}.ncard ≤ k ∧
      {ξ : ∀ t : Fin r, ZMod (ns t) | abelianDFT ζ f ξ ≠ 0}.ncard =
        meshulamBound (∏ t : Fin r, ns t) k := by
  classical
  let n := ∏ t : Fin r, ns t
  -- Boundary case `k = n`: the constant function `1` has Fourier support `{0}` of size `1`.
  rcases eq_or_lt_of_le hkn with hk_eq | hlt
  · let f : (∀ t : Fin r, ZMod (ns t)) → K := fun _ => 1
    have hsupp_le : {x : ∀ t : Fin r, ZMod (ns t) | f x ≠ 0}.ncard ≤ k :=
      (Set.ncard_le_card _).trans_eq (by simp [Nat.card_eq_fintype_card, ← hk_eq])
    have hdft_f : ∀ ξ : ∀ t : Fin r, ZMod (ns t), abelianDFT ζ f ξ ≠ 0 ↔ ξ = 0 := fun ξ => by
      have hf_eq : f = fun x => ∏ t : Fin r, (if 1 ∣ (x t).val then (1 : K) else 0) :=
        funext fun _ => by simp [f]
      rw [hf_eq, abelianDFT_prod ζ (fun _ z => if 1 ∣ z.val then (1 : K) else 0),
        Finset.prod_ne_zero_iff]
      refine ⟨fun hall => funext fun t => ?_, fun h0 t _ => ?_⟩
      · have hdvd := (zmodDFT_indicator_dvd_ne_zero_iff (hζ t) Nat.one_pos (NeZero.pos (ns t))
          (one_mul (ns t)) (ξ t)).mp (hall t (Finset.mem_univ t))
        exact (ZMod.val_eq_zero (ξ t)).mp (Nat.eq_zero_of_dvd_of_lt hdvd (ξ t).val_lt)
      · exact h0 ▸ (zmodDFT_indicator_dvd_ne_zero_iff (hζ t) Nat.one_pos (NeZero.pos (ns t))
          (one_mul (ns t)) 0).mpr (by simp)
    have hsupp_dft : {ξ : ∀ t : Fin r, ZMod (ns t) | abelianDFT ζ f ξ ≠ 0} = {0} :=
      Set.ext fun ξ => by simp [hdft_f ξ]
    refine ⟨f, fun h0 => one_ne_zero (congrFun h0 0), hsupp_le, ?_⟩
    rw [hsupp_dft, Set.ncard_singleton, ← hk_eq, meshulamBound_of_le hk1 le_rfl]
  · -- Main case `1 ≤ k < n`: peel a prime-step minimizer `(d₁, p * d₁)` across coordinates and
    -- place a Tao exact-support witness `h` on the prime-step coordinate `t₀`.
    obtain ⟨d₁, p, hp, hd₁, hd₁k, hkp_d₁, hpd₁_dvd, hmb_eq⟩ :=
      exists_prime_step_minimizer hk1 hlt
    obtain ⟨t₀, ds, hds, hds_prod, hpt₀_dvd⟩ :=
      peel_prime_step_prod ns hp hd₁ hpd₁_dvd
    have : Fact p.Prime := ⟨hp⟩
    let c := k / d₁
    have hc1 : 1 ≤ c := Nat.div_pos hd₁k hd₁
    have hcp : c < p := Nat.div_lt_of_lt_mul (mul_comm p d₁ ▸ hkp_d₁)
    let A : Finset (ZMod p) := (Finset.range c).image Nat.cast
    let B : Finset (ZMod p) := (Finset.range (p + 1 - c)).image Nat.cast
    have hA_card : A.card = c := card_image_range_zmod hcp.le
    have hB_card : B.card = p + 1 - c := card_image_range_zmod (by omega)
    let a₀ := ns t₀ / (p * ds t₀)
    have ha₀_mul : (p * ds t₀) * a₀ = ns t₀ := Nat.mul_div_cancel' hpt₀_dvd
    have ha₀_pos : 0 < a₀ := Nat.pos_of_ne_zero fun h0 =>
      NeZero.ne (ns t₀) (by rw [← ha₀_mul, h0, mul_zero])
    let ω : K := ζ t₀ ^ (ds t₀ * a₀)
    have hω_prim : IsPrimitiveRoot ω p := (hζ t₀).pow (NeZero.pos (ns t₀)) (by
      rw [← ha₀_mul]
      ring)
    obtain ⟨h, hh⟩ := tao_exists_exact_support_and_unique (A := A) (B := B) hω_prim
      (Finset.card_pos.mp (by omega)) (Finset.card_pos.mp (by omega)) (by omega)
    let step : Fin r → ℕ := fun t => ns t / ds t
    have hstep_mul : ∀ t : Fin r, step t * ds t = ns t := fun t =>
      Nat.div_mul_cancel (hds t).right
    have hstep_pos : ∀ t : Fin r, 0 < step t := fun t => Nat.pos_of_ne_zero fun h0 =>
      NeZero.ne (ns t) (by rw [← hstep_mul t, h0, zero_mul])
    -- Define the product function `f x = ∏ t, factor_t t (x t)` and count its support `c * d₁`.
    let factor_t : ∀ t : Fin r, ZMod (ns t) → K := fun t z =>
      if t = t₀ then
        if a₀ ∣ z.val then h (((z.val / a₀ : ℕ) : ZMod p)) else 0
      else
        if step t ∣ z.val then 1 else 0
    let f : (∀ t : Fin r, ZMod (ns t)) → K := fun x => ∏ t : Fin r, factor_t t (x t)
    have hcard_t₀_supp :
        (Finset.univ.filter fun z : ZMod (ns t₀) => factor_t t₀ z ≠ 0).card = ds t₀ * c := by
      obtain ⟨_, hinj₀, himg₀⟩ := zmod_filter_dvd_mod_eq_image (N := ns t₀) ha₀_pos hp.pos hcp.le
        (mul_comm _ a₀ ▸ ha₀_mul)
      have hfil : (Finset.univ.filter fun z : ZMod (ns t₀) => factor_t t₀ z ≠ 0) =
          Finset.univ.filter fun z : ZMod (ns t₀) => a₀ ∣ z.val ∧ (z.val / a₀) % p < c := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, factor_t, ↓reduceIte]
        by_cases ha : a₀ ∣ z.val <;> simp [ha, hh.supp_iff, A, mem_image_range_zmod_iff hcp.le]
      rw [hfil, himg₀, Finset.card_image_of_injective _ hinj₀, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin]
    have hsupp_f_card : {x : ∀ t : Fin r, ZMod (ns t) | f x ≠ 0}.ncard = c * d₁ := by
      have hother_f : ∀ t ≠ t₀, ∀ z : ZMod (ns t), factor_t t z ≠ 0 ↔ step t ∣ z.val :=
        fun t hne z => by
          simp only [factor_t, hne, ↓reduceIte]
          by_cases hd : step t ∣ z.val <;> simp [hd]
      rw [ncard_prod_ne_zero_of_dvd t₀ factor_t step ds hother_f
          (fun t _ => hstep_pos t) (fun t _ => hstep_mul t), hcard_t₀_supp]
      calc (ds t₀ * c) * ∏ t ∈ Finset.univ.erase t₀, ds t
          = c * (ds t₀ * ∏ t ∈ Finset.univ.erase t₀, ds t) := by ring
        _ = c * d₁ := by rw [Finset.mul_prod_erase Finset.univ ds (Finset.mem_univ t₀), hds_prod]
    have hf_ne : f ≠ 0 := fun hf0 => by
      have hc0 : {x : ∀ t : Fin r, ZMod (ns t) | f x ≠ 0}.ncard = 0 := by simp [hf0]
      have hcd_pos : 0 < c * d₁ := Nat.mul_pos hc1 hd₁
      omega
    -- Factor `abelianDFT ζ f` coordinatewise via `abelianDFT_prod` and count each 1D support.
    let dft_coord : ∀ t : Fin r, ZMod (ns t) → K := fun t => zmodDFT (ζ t) (factor_t t)
    have hdft_other_iff : ∀ t : Fin r, t ≠ t₀ → ∀ ξt : ZMod (ns t),
        dft_coord t ξt ≠ 0 ↔ ds t ∣ ξt.val := fun t hne ξt => by
      have hfac_eq : factor_t t = fun z => if step t ∣ z.val then (1 : K) else 0 :=
        funext fun z => by simp [factor_t, hne]
      dsimp only [dft_coord]
      rw [hfac_eq]
      exact zmodDFT_indicator_dvd_ne_zero_iff (hζ t) (hstep_pos t) (hds t).left (hstep_mul t) ξt
    have hcard_t₀_dft :
        (Finset.univ.filter fun ξt : ZMod (ns t₀) => dft_coord t₀ ξt ≠ 0).card =
          a₀ * (p + 1 - c) := by
      have hfac_t₀ : factor_t t₀ =
          fun z => if a₀ ∣ z.val then h ((z.val / a₀ : ℕ) : ZMod p) else 0 :=
        funext fun z => by simp [factor_t]
      have hdft_t₀_eval : ∀ ξt : ZMod (ns t₀), dft_coord t₀ ξt =
          if ds t₀ ∣ ξt.val then
            (ds t₀ : K) * zmodDFT ω h (((ξt.val / ds t₀ : ℕ) : ZMod p))
          else 0 := fun ξt => by
        dsimp only [dft_coord]
        rw [hfac_t₀]
        exact zmodDFT_subsampled_eq (hζ t₀) ha₀_pos hp.pos (mul_comm _ a₀ ▸ ha₀_mul) h ξt
      obtain ⟨_, hinj_ξ, himg_ξ⟩ := zmod_filter_dvd_mod_eq_image (N := ns t₀) (u_max := a₀)
        (hds t₀).left hp.pos (by omega : p + 1 - c ≤ p) (by
          rw [← ha₀_mul]
          ring)
      have hfil_ξ : (Finset.univ.filter fun ξt : ZMod (ns t₀) => dft_coord t₀ ξt ≠ 0) =
          Finset.univ.filter fun ξt : ZMod (ns t₀) =>
            ds t₀ ∣ ξt.val ∧ (ξt.val / ds t₀) % p < p + 1 - c := by
        have hds0_ne : (ds t₀ : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hds t₀).left)
        ext ξt
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hdft_t₀_eval ξt]
        by_cases hdvd_ξ : ds t₀ ∣ ξt.val <;>
          simp [hdvd_ξ, hds0_ne, hh.dft_supp_iff, B,
            mem_image_range_zmod_iff (by omega : p + 1 - c ≤ p)]
      rw [hfil_ξ, himg_ξ, Finset.card_image_of_injective _ hinj_ξ, Finset.card_univ,
        Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    -- Multiply coordinatewise Fourier support sizes to match `meshulamBound n k`.
    have hsupp_dft_card :
        {ξ : ∀ t : Fin r, ZMod (ns t) | abelianDFT ζ f ξ ≠ 0}.ncard =
          (n / (p * d₁)) * (p + 1 - c) := by
      have hset_eq : {ξ : ∀ t : Fin r, ZMod (ns t) | abelianDFT ζ f ξ ≠ 0} =
          {ξ : ∀ t : Fin r, ZMod (ns t) | (∏ t : Fin r, dft_coord t (ξ t)) ≠ 0} :=
        Set.ext fun ξ => by simp only [Set.mem_ofPred_eq, f, abelianDFT_prod, dft_coord]
      rw [hset_eq, ncard_prod_ne_zero_of_dvd t₀ dft_coord ds step hdft_other_iff
        (fun t _ => (hds t).left) (fun t _ => mul_comm (ds t) (step t) ▸ hstep_mul t), hcard_t₀_dft]
      have hmul_er : (∏ t ∈ Finset.univ.erase t₀, step t) *
            (∏ t ∈ Finset.univ.erase t₀, ds t) = ∏ t ∈ Finset.univ.erase t₀, ns t := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun t _ => hstep_mul t
      have hn_eq_prod : (p * d₁) * (a₀ * ∏ t ∈ Finset.univ.erase t₀, step t) = n := by
        calc (p * d₁) * (a₀ * ∏ t ∈ Finset.univ.erase t₀, step t)
            = (p * (ds t₀ * ∏ t ∈ Finset.univ.erase t₀, ds t)) *
                (a₀ * ∏ t ∈ Finset.univ.erase t₀, step t) := by
                  rw [Finset.mul_prod_erase Finset.univ ds (Finset.mem_univ t₀), hds_prod]
          _ = ((p * ds t₀) * a₀) *
                ((∏ t ∈ Finset.univ.erase t₀, step t) *
                  (∏ t ∈ Finset.univ.erase t₀, ds t)) := by ring
          _ = ns t₀ * ∏ t ∈ Finset.univ.erase t₀, ns t := by rw [ha₀_mul, hmul_er]
          _ = n := Finset.mul_prod_erase Finset.univ ns (Finset.mem_univ t₀)
      have hquot_eq : a₀ * ∏ t ∈ Finset.univ.erase t₀, step t = n / (p * d₁) := by
        rw [← hn_eq_prod, Nat.mul_div_right _ (Nat.mul_pos hp.pos hd₁)]
      calc (a₀ * (p + 1 - c)) * ∏ t ∈ Finset.univ.erase t₀, step t
          = (a₀ * ∏ t ∈ Finset.univ.erase t₀, step t) * (p + 1 - c) := by ring
        _ = (n / (p * d₁)) * (p + 1 - c) := by rw [hquot_eq]
    refine ⟨f, hf_ne, hsupp_f_card ▸ (mul_comm c d₁ ▸ Nat.mul_div_le k d₁),
      hsupp_dft_card.trans hmb_eq.symm⟩

/-- `ZModDFTMeshulamPincer n ζ` packages Meshulam's uncertainty lower bound, exact attainment for
all `1 ≤ k ≤ n`, and divisor-pair subgroup-coset attainment `(d, n / d)` for `zmodDFT ζ` on
`ZMod n`. -/
structure ZModDFTMeshulamPincer {K : Type*} [Field K] (n : ℕ) [NeZero n] (ζ : K) : Prop where
  /-- Every nonzero `f : ZMod n → K` with `|supp(f)| ≤ k` satisfies
  `meshulamBound n k ≤ |supp(zmodDFT ζ f)|`. -/
  lower_bound : ∀ (f : ZMod n → K) (k : ℕ), f ≠ 0 → {i : ZMod n | f i ≠ 0}.ncard ≤ k →
    meshulamBound n k ≤ {j : ZMod n | zmodDFT ζ f j ≠ 0}.ncard
  /-- Every `1 ≤ k ≤ n` admits a nonzero `f` with `|supp(f)| ≤ k` attaining `meshulamBound n k`. -/
  exists_exact : ∀ k : ℕ, 1 ≤ k → k ≤ n → ∃ f : ZMod n → K,
    f ≠ 0 ∧ {i : ZMod n | f i ≠ 0}.ncard ≤ k ∧
    {j : ZMod n | zmodDFT ζ f j ≠ 0}.ncard = meshulamBound n k
  /-- Every divisor `d ∣ n` with `1 ≤ d` admits `f` with support sizes `(d, n / d)`. -/
  exists_dvd : ∀ d : ℕ, 1 ≤ d → d ∣ n → ∃ f : ZMod n → K,
    {i : ZMod n | f i ≠ 0}.ncard = d ∧ {j : ZMod n | zmodDFT ζ f j ≠ 0}.ncard = n / d

/-- Cyclic specialization on `ZMod n`: lower bound, exact attainment for all `1 ≤ k ≤ n`, and
subgroup-coset attainment `(|supp f|, |supp (zmodDFT ζ f)|) = (d, n / d)` for every divisor
`d ∣ n` with `1 ≤ d`. -/
theorem zmodDFT_meshulam_pincer {n : ℕ} [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n) :
    ZModDFTMeshulamPincer n ζ := by
  let e1 : (Fin 1 → ZMod n) ≃ ZMod n := Equiv.funUnique (Fin 1) (ZMod n)
  have hprod1 : (∏ _ : Fin 1, n) = n := by simp
  have hdft_eq : ∀ (f : ZMod n → K) (x : Fin 1 → ZMod n),
      abelianDFT (fun _ : Fin 1 => ζ) (fun y => f (e1 y)) x = zmodDFT ζ f (e1 x) := by
    intro f x
    dsimp only [abelianDFT, zmodDFT, e1]
    rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) (ZMod n))]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp
  have hncard_e1 : ∀ g : ZMod n → K,
      {y : Fin 1 → ZMod n | g (e1 y) ≠ 0}.ncard = {i : ZMod n | g i ≠ 0}.ncard := fun g => by
    have himg : {i : ZMod n | g i ≠ 0} = e1 '' {y : Fin 1 → ZMod n | g (e1 y) ≠ 0} := by
      ext i
      simp only [Set.mem_ofPred_eq, Set.mem_image]
      exact ⟨fun hi => ⟨e1.symm i, by simpa only [e1.apply_symm_apply] using hi,
        e1.apply_symm_apply i⟩, fun ⟨y, hy, hyi⟩ => hyi ▸ hy⟩
    rw [himg, Set.ncard_image_of_injective _ e1.injective]
  -- Transport the 1-factor abelian lower bound to `ZMod n`.
  have hlb : ∀ (f : ZMod n → K) (k : ℕ), f ≠ 0 → {i : ZMod n | f i ≠ 0}.ncard ≤ k →
      meshulamBound n k ≤ {j : ZMod n | zmodDFT ζ f j ≠ 0}.ncard := by
    intro f k hf hk
    have hf' : (fun y : Fin 1 → ZMod n => f (e1 y)) ≠ 0 := fun h0 =>
      hf (funext fun i => by
        have hi := congrFun h0 (e1.symm i)
        simpa only [e1.apply_symm_apply, Pi.zero_apply] using hi)
    have hk' : {y : Fin 1 → ZMod n | f (e1 y) ≠ 0}.ncard ≤ k := (hncard_e1 f).trans_le hk
    have hab := abelianDFT_support_ge_meshulamBound (ns := fun _ : Fin 1 => n)
      (fun _ => hζ) hf' hk'
    rw [hprod1] at hab
    have hdft_ncard : {ξ : Fin 1 → ZMod n |
        abelianDFT (fun _ : Fin 1 => ζ) (fun y => f (e1 y)) ξ ≠ 0}.ncard =
        {j : ZMod n | zmodDFT ζ f j ≠ 0}.ncard := by
      simp_rw [hdft_eq f]
      exact hncard_e1 (zmodDFT ζ f)
    rwa [hdft_ncard] at hab
  -- Transport exact attainment from 1-factor products to `ZMod n`.
  have hatt : ∀ k : ℕ, 1 ≤ k → k ≤ n → ∃ f : ZMod n → K,
      f ≠ 0 ∧ {i : ZMod n | f i ≠ 0}.ncard ≤ k ∧
      {j : ZMod n | zmodDFT ζ f j ≠ 0}.ncard = meshulamBound n k := by
    intro k hk1 hkn
    obtain ⟨F, hF_ne, hF_le, hF_eq⟩ := exists_abelianDFT_support_eq_meshulamBound
      (ns := fun _ : Fin 1 => n) (fun _ => hζ) hk1 (hprod1.symm ▸ hkn)
    rw [hprod1] at hF_eq
    let f : ZMod n → K := fun i => F (e1.symm i)
    have hFe1 : ∀ y : Fin 1 → ZMod n, f (e1 y) = F y := fun y => by
      dsimp only [f]
      rw [e1.symm_apply_apply]
    have hf_ne : f ≠ 0 := fun h0 =>
      hF_ne (funext fun y => by
        rw [← hFe1 y, h0]
        rfl)
    have hf_le : {i : ZMod n | f i ≠ 0}.ncard ≤ k := by
      rw [← hncard_e1 f]
      simpa only [hFe1] using hF_le
    have hf_dft : {j : ZMod n | zmodDFT ζ f j ≠ 0}.ncard = meshulamBound n k := by
      rw [← hncard_e1 (zmodDFT ζ f)]
      simp_rw [← hdft_eq f, hFe1]
      exact hF_eq
    exact ⟨f, hf_ne, hf_le, hf_dft⟩
  -- Deduce exact `(d, n / d)` divisor attainment via Donoho–Stark (`le_mul_meshulamBound`).
  refine ⟨hlb, hatt, fun d hd1 hdn => ?_⟩
  have hn_pos : 0 < n := NeZero.pos n
  have hdn_le : d ≤ n := Nat.le_of_dvd hn_pos hdn
  obtain ⟨f, hf_ne, hf_le, hf_dft⟩ := hatt d hd1 hdn_le
  rw [meshulamBound_dvd hd1 hdn] at hf_dft
  refine ⟨f, le_antisymm hf_le ?_, hf_dft⟩
  let k' := {i : ZMod n | f i ≠ 0}.ncard
  have hk'1 : 1 ≤ k' := by
    have hex : ∃ i : ZMod n, f i ≠ 0 := by
      by_contra h0
      push Not at h0
      exact hf_ne (funext h0)
    exact (Set.ncard_pos (Set.toFinite _)).mpr hex
  have hk'n : k' ≤ n := hf_le.trans hdn_le
  let qd := n / d
  have hmb_le : meshulamBound n k' ≤ qd := (hlb f k' hf_ne le_rfl).trans_eq hf_dft
  have hds := le_mul_meshulamBound hk'1 hk'n
  have hmul_le : n ≤ k' * qd := hds.trans (Nat.mul_le_mul_left k' hmb_le)
  have hd_mul : d * qd = n := Nat.mul_div_cancel' hdn
  have hq_pos : 0 < qd := by
    rcases Nat.eq_zero_or_pos qd with h0 | hp0
    · exfalso
      change qd = 0 at h0
      rw [h0, mul_zero] at hd_mul
      omega
    · exact hp0
  rw [← hd_mul] at hmul_le
  exact Nat.le_of_mul_le_mul_right hmul_le hq_pos

end MeshulamUncertainty

end Matrix
