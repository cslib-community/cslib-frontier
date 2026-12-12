/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.NumberTheory.KloostermanSalieAndCarlitzUchiyama.KloostermanMomentsAndSalie

import CslibFrontier.Foundations.NumberTheory.KloostermanSalieAndCarlitzUchiyama.CarlitzFrobenius
import CslibFrontier.Foundations.NumberTheory.KloostermanSalieAndCarlitzUchiyama.StepanovKloosterman

/-!
# Weil's (1948) Kloosterman Bound via Carlitz–Frobenius Eigenvalues

This module proves Weil's (1948) sharp `2 √|F|` bound for Kloosterman sums over every finite field
`F` (including characteristic `2`), by combining:

* Carlitz's (1969) `L`-function recurrence over `GaloisField p r` (`CarlitzFrobenius`),
* exact vanishing of the degree-`n` monic polynomial sums `M_seq n` for all `n ≥ 3`,
* the coarse Stepanov extension-tower bound (`StepanovKloosterman`), and
* finite geometric-sum pole-blowup amplification (`PoleBlowupAndNewton`).

## Main results

* `Cslib.NumberTheory.exists_kloosterman_frobenius_roots`: for every `a ≠ 0`, exhibits complex
  Frobenius eigenvalues `α, β` satisfying `α + β = -K(1, a; traceAddChar p F)`, `α * β = |F|`,
  and `‖α‖ = ‖β‖ = √|F|`.
* `Cslib.NumberTheory.norm_kloostermanSum_le_two_mul_sqrt`: Weil's sharp bound
  `‖kloostermanSum ψ a b‖ ≤ 2 * √|F|` and `(kloostermanSum ψ a b).re ^ 2 ≤ 4 * |F|` for every
  nontrivial `ψ : AddChar F ℂ` and `(a, b) ≠ (0, 0)`.

## Implementation notes

Every finite field `F : Type u` is transported via `GaloisField.algEquivGaloisFieldOfFintype` to
`F₀ = GaloisField p r : Type 0` so `AlgebraicClosure F₀` lives in `Type 0`. Arbitrary nontrivial
additive characters `ψ` are reduced to `traceAddChar p F` via `exists_mulShift_traceAddChar` and
unit reindexing.

## References

* A. Weil, *On some exponential sums*, Proc. Nat. Acad. Sci. USA 34 (1948), 204–207.
* L. Carlitz, *Kloosterman sums and finite field extensions*, Acta Arith. 16 (1969), 179–194.
-/

public section

namespace Cslib.NumberTheory

open Finset Polynomial
open scoped BigOperators

universe u

section KloostermanWeil

private theorem kloostermanSum_trace_algEquiv {p : ℕ} [Fact p.Prime]
    {F₁ F₂ : Type*} [Field F₁] [Fintype F₁] [DecidableEq F₁] [Algebra (ZMod p) F₁]
    [Field F₂] [Fintype F₂] [DecidableEq F₂] [Algebra (ZMod p) F₂]
    (e : F₁ ≃ₐ[ZMod p] F₂) (a : F₁) :
    kloostermanSum (traceAddChar p F₁) 1 a =
      kloostermanSum (traceAddChar p F₂) 1 (e a) := by
  dsimp only [kloostermanSum, traceAddChar]
  refine Fintype.sum_equiv (Units.mapEquiv e.toMulEquiv) _ _ fun x => ?_
  simp only [AddChar.compAddMonoidHom_apply, LinearMap.toAddMonoidHom_coe]
  congr 1
  rw [trace_algEquiv p e]
  congr 1
  rw [one_mul, one_mul, map_add, map_mul, Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val,
    map_inv₀]
  rfl

variable (F : Type u) [Field F] [Fintype F] [DecidableEq F]

/-- Carlitz–Weil exact Frobenius eigenvalue factorization of Kloosterman sums over extensions:
for every `a ≠ 0`, there exist `α, β : ℂ` with `α + β = -K(1, a; traceAddChar p F)`,
`α * β = |F|`, and `‖α‖ = ‖β‖ = √|F|`. -/
theorem exists_kloosterman_frobenius_roots {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]
    {a : F} (ha : a ≠ 0) :
    ∃ α β : ℂ, α + β = -kloostermanSum (traceAddChar p F) 1 a ∧
      α * β = (Fintype.card F : ℂ) ∧
      ‖α‖ = Real.sqrt (Fintype.card F) ∧ ‖β‖ = Real.sqrt (Fintype.card F) := by
  classical
  -- Phase 1: transport `F` to `F₀ = GaloisField p r` and invoke `carlitz_frobenius_recurrence`.
  have hp_prime : p.Prime := Fact.out
  have hcharF : CharP F p := (Algebra.charP_iff (ZMod p) F p).mp (ZMod.charP p)
  let r := Module.finrank (ZMod p) F
  obtain ⟨hcard_F, hr_pos⟩ := card_eq_pow_finrank_and_pos p F
  let F₀ := GaloisField p r
  let instFinF₀ : Fintype F₀ := Fintype.ofFinite F₀
  let e₀ : F ≃ₐ[ZMod p] F₀ := GaloisField.algEquivGaloisFieldOfFintype p r hcard_F
  let a₀ : F₀ := e₀ a
  have ha₀ : a₀ ≠ 0 := (map_ne_zero_iff e₀ e₀.injective).mpr ha
  have hcard_eq : Fintype.card F = Fintype.card F₀ := Fintype.card_congr e₀.toEquiv
  have hK_eq : kloostermanSum (traceAddChar p F) 1 a =
      kloostermanSum (traceAddChar p F₀) 1 a₀ :=
    kloostermanSum_trace_algEquiv e₀ a
  rw [hK_eq, hcard_eq]
  let K_alg := AlgebraicClosure F₀
  let ι₀ : F₀ →+* K_alg := algebraMap F₀ K_alg
  have : ExpChar K_alg p := expChar_algebraicClosure_galoisField p r
  have hcard_F₀ : Fintype.card F₀ = p ^ r := hcard_eq ▸ hcard_F
  let θ_K (z : K_alg) : K_alg := z + ι₀ a₀ * z⁻¹
  have hθ_frob : ∀ z : K_alg, θ_K (z ^ (p ^ r)) = (θ_K z) ^ (p ^ r) := by
    intro z
    dsimp only [θ_K]
    have ha_pow : (ι₀ a₀) ^ (p ^ r) = ι₀ a₀ := by
      rw [← map_pow, ← hcard_F₀, FiniteField.pow_card]
    rw [add_pow_char_pow _ _ p r, mul_pow, inv_pow, ha_pow]
  obtain ⟨Φ, S_seq, hΦ_one, hΦ_spec, _, hS_ext, hS_rec⟩ :=
    carlitz_frobenius_recurrence hr_pos false θ_K hθ_frob
  -- Phase 2: evaluate `Φ g` via Vieta formulas and compute `M_seq k` for `k = 0, 1, 2` and `k ≥ 3`.
  have hΦ_closed : ∀ {n : ℕ} (_ : 1 ≤ n) {g : F₀[X]}, g.Monic → g.natDegree = n →
      Φ g = if g.coeff 0 = 0 then 0
        else traceAddChar p F₀ (-g.coeff (n - 1) - a₀ * g.coeff 1 * (g.coeff 0)⁻¹) := by
    intro n hn1 g hg_mon hg_deg
    split_ifs with hc0
    · exact (hΦ_spec g hg_mon).1 ⟨rfl, hc0⟩
    · obtain ⟨s_F, hs_F, hΦ_g⟩ := (hΦ_spec g hg_mon).2 (Or.inr hc0)
      rw [hΦ_g]
      congr 1
      apply ι₀.injective
      rw [hs_F]
      let Rg := (g.map ι₀).roots
      have hRg_card : Rg.card = n := by
        rw [IsAlgClosed.card_roots_eq_natDegree,
          natDegree_map_eq_of_injective ι₀.injective, hg_deg]
      have hprod_Rg : (Rg.map fun z => X - C z).prod = g.map ι₀ :=
        prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hg_mon.map ι₀)
          IsAlgClosed.card_roots_eq_natDegree
      have hRg_nz : ∀ z ∈ Rg, z ≠ 0 := by
        intro z hz rfl
        have hroot := isRoot_of_mem_roots hz
        rw [IsRoot.def, ← coeff_zero_eq_eval_zero, coeff_map] at hroot
        exact hc0 (ι₀.injective (hroot.trans (map_zero ι₀).symm))
      obtain ⟨hsum1, hsum_inv⟩ := multiset_prod_roots_sum_and_inv_sum Rg (hRg_card ▸ hn1)
      rw [hprod_Rg, hRg_card] at hsum1
      rw [hprod_Rg] at hsum_inv
      have hmap_sum : (Rg.map θ_K).sum = Rg.sum + ι₀ a₀ * (Rg.map Inv.inv).sum := by
        induction Rg using Multiset.induction_on with
        | empty => simp
        | cons b s ihs =>
          simp only [Multiset.map_cons, Multiset.sum_cons, θ_K]
          rw [ihs]
          ring
      rw [hmap_sum, ← hsum_inv hRg_nz]
      have hsum1' : Rg.sum = -ι₀ (g.coeff (n - 1)) := by
        rw [coeff_map] at hsum1
        linear_combination hsum1
      have hinv1' : -(g.map ι₀).coeff 1 * ((g.map ι₀).coeff 0)⁻¹ =
          -ι₀ (g.coeff 1) * (ι₀ (g.coeff 0))⁻¹ := by
        rw [coeff_map, coeff_map]
      rw [hsum1', hinv1', ι₀.map_sub, ι₀.map_neg, ι₀.map_mul, ι₀.map_mul, map_inv₀]
      ring
  let M_seq (k : ℕ) : ℂ := monicDegSum Φ k
  have hM0 : M_seq 0 = 1 := (monicDegSum_zero Φ).trans hΦ_one
  have hM_eval : ∀ (k : ℕ) (hk : 1 ≤ k),
      M_seq k = ∑ c : Fin k → F₀,
        if c ⟨0, hk⟩ = 0 then (0 : ℂ)
        else traceAddChar p F₀
          (-(monicOfTuple k c).coeff (k - 1) -
            a₀ * (monicOfTuple k c).coeff 1 * (c ⟨0, hk⟩)⁻¹) := by
    intro k hk
    dsimp only [M_seq, monicDegSum, monicDegFinset]
    rw [sum_image (fun _ _ _ _ h => monicOfTuple_injective k h)]
    refine sum_congr rfl fun c _ => ?_
    obtain ⟨hm, hd⟩ := monicOfTuple_monic_and_deg k c
    rw [hΦ_closed hk hm hd, monicOfTuple_coeff_lt c hk]
  have hM1 : M_seq 1 = kloostermanSum (traceAddChar p F₀) 1 a₀ := by
    rw [hM_eval 1 le_rfl]
    have hsum1 :
        (∑ c : Fin 1 → F₀,
            if c ⟨0, (le_rfl : 1 ≤ 1)⟩ = 0 then (0 : ℂ)
            else traceAddChar p F₀
              (-(monicOfTuple 1 c).coeff (1 - 1) -
                a₀ * (monicOfTuple 1 c).coeff 1 * (c ⟨0, (le_rfl : 1 ≤ 1)⟩)⁻¹)) =
          ∑ c : Fin 1 → F₀,
            if c 0 = 0 then (0 : ℂ)
            else traceAddChar p F₀ (-c 0 + a₀ * (-c 0)⁻¹) := by
      refine sum_congr rfl fun c _ => ?_
      obtain ⟨hm, hd⟩ := monicOfTuple_monic_and_deg 1 c
      have hc0 : (monicOfTuple 1 c).coeff 0 = c 0 := monicOfTuple_coeff_lt c (by decide)
      have hc1 : (monicOfTuple 1 c).coeff 1 = 1 := by simpa only [hd] using hm.coeff_natDegree
      change (if c 0 = 0 then (0 : ℂ) else traceAddChar p F₀
        (-(monicOfTuple 1 c).coeff (1 - 1) - a₀ * (monicOfTuple 1 c).coeff 1 * (c 0)⁻¹)) = _
      rw [Nat.sub_self, hc0, hc1]
      split_ifs with hz
      · rfl
      · congr 2
        field_simp [hz]
        ring
    rw [hsum1]
    let e_fin1 : (Fin 1 → F₀) ≃ F₀ :=
      { toFun := fun c => -c 0
        invFun := fun y _ => -y
        left_inv := fun c => by
          funext i
          fin_cases i
          simp
        right_inv := fun y => neg_neg y }
    rw [Fintype.sum_equiv e_fin1 _ (fun y : F₀ =>
      if y = 0 then (0 : ℂ) else traceAddChar p F₀ (y + a₀ * y⁻¹)) (fun c => by
        dsimp only [e_fin1, Equiv.coe_fn_mk]
        have h0_iff : (c 0 = 0) ↔ (-c 0 = 0) := neg_eq_zero.symm
        by_cases hc : c 0 = 0
        · rw [ite_eq_left hc, ite_eq_left (h0_iff.mp hc)]
        · rw [ite_eq_right hc, ite_eq_right (mt h0_iff.mpr hc)]),
      kloostermanSum_one_eq_sum_ite]
  have hM2 : M_seq 2 = (Fintype.card F₀ : ℂ) := by
    rw [hM_eval 2 (by decide)]
    have hsum2 :
        (∑ c : Fin 2 → F₀,
            if c ⟨0, by decide⟩ = 0 then (0 : ℂ)
            else traceAddChar p F₀
              (-(monicOfTuple 2 c).coeff (2 - 1) -
                a₀ * (monicOfTuple 2 c).coeff 1 * (c ⟨0, by decide⟩)⁻¹)) =
          ∑ c : Fin 2 → F₀,
            if c 0 = 0 then (0 : ℂ)
            else traceAddChar p F₀ (-c 1 * (1 + a₀ * (c 0)⁻¹)) := by
      refine sum_congr rfl fun c _ => ?_
      have hc1 : (monicOfTuple 2 c).coeff 1 = c 1 := monicOfTuple_coeff_lt c (by decide)
      change (if c 0 = 0 then (0 : ℂ) else traceAddChar p F₀
        (-(monicOfTuple 2 c).coeff 1 - a₀ * (monicOfTuple 2 c).coeff 1 * (c 0)⁻¹)) = _
      rw [hc1]
      split_ifs with hz
      · rfl
      · congr 2
        ring
    rw [hsum2]
    let e_fin2 : (Fin 2 → F₀) ≃ F₀ × F₀ :=
      { toFun := fun c => (c 0, c 1)
        invFun := fun pq i => if i = 0 then pq.fst else pq.snd
        left_inv := fun c => by
          funext i
          fin_cases i <;> rfl
        right_inv := fun pq => by ext <;> rfl }
    have heq_e2 : (∑ c : Fin 2 → F₀,
        if c 0 = 0 then (0 : ℂ) else traceAddChar p F₀ (-c 1 * (1 + a₀ * (c 0)⁻¹))) =
        ∑ pq : F₀ × F₀,
          if pq.fst = 0 then (0 : ℂ) else traceAddChar p F₀ (-pq.snd * (1 + a₀ * (pq.fst)⁻¹)) :=
      Fintype.sum_equiv e_fin2 _ _ (fun _ => rfl)
    rw [heq_e2, Fintype.sum_prod_type]
    rw [sum_eq_single (-a₀)]
    · have hna_ne : -a₀ ≠ 0 := neg_ne_zero.mpr ha₀
      have hinv_cancel : (1 : F₀) + a₀ * (-a₀)⁻¹ = 0 := by
        rw [inv_neg, mul_neg, mul_inv_cancel₀ ha₀, add_neg_cancel]
      simp_rw [ite_eq_right hna_ne, hinv_cancel, mul_zero, (traceAddChar p F₀).map_zero_eq_one]
      simp
    · intro c₀ _ hc_ne
      by_cases hc0 : c₀ = 0
      · simp [hc0]
      · simp only [hc0, ↓reduceIte]
        have hw_ne : (1 : F₀) + a₀ * c₀⁻¹ ≠ 0 := by
          intro h0
          apply hc_ne
          have h1 : a₀ * c₀⁻¹ = -1 := eq_neg_of_add_eq_zero_right h0
          have h2 := congrArg (· * c₀) h1
          rw [inv_mul_cancel_right₀ hc0, neg_one_mul] at h2
          linear_combination h2
        have hrew : (∑ c₁ : F₀, traceAddChar p F₀ (-c₁ * (1 + a₀ * c₀⁻¹))) =
            ∑ c₁ : F₀, traceAddChar p F₀ ((-(1 + a₀ * c₀⁻¹)) * c₁) :=
          sum_congr rfl fun c₁ _ => by
            congr 1
            ring
        rw [hrew]
        exact sum_addChar_mul_left_eq_zero (traceAddChar_ne_one p F₀) (neg_ne_zero.mpr hw_ne)
    · intro hnot
      exact absurd (mem_univ (-a₀)) hnot
  have hM_ge3 : ∀ n : ℕ, 3 ≤ n → M_seq n = 0 := by
    intro n hn3
    rw [hM_eval n (by omega)]
    have hterm_n : ∀ c : Fin n → F₀,
        (if c ⟨0, by omega⟩ = 0 then (0 : ℂ)
          else traceAddChar p F₀
            (-(monicOfTuple n c).coeff (n - 1) -
              a₀ * (monicOfTuple n c).coeff 1 * (c ⟨0, by omega⟩)⁻¹)) =
          if c ⟨0, by omega⟩ = 0 then 0
          else traceAddChar p F₀ (-c ⟨n - 1, by omega⟩) *
            traceAddChar p F₀ (-a₀ * c ⟨1, by omega⟩ * (c ⟨0, by omega⟩)⁻¹) := by
      intro c
      rw [monicOfTuple_coeff_lt c (by omega : 1 < n),
        monicOfTuple_coeff_lt c (by omega : n - 1 < n)]
      split_ifs with hz
      · rfl
      · rw [← (traceAddChar p F₀).map_add_eq_mul]
        congr 1
        ring
    simp_rw [hterm_n]
    let idx_top : Fin n := ⟨n - 1, by omega⟩
    rw [← (Equiv.piSplitAt idx_top fun _ : Fin n => F₀).symm.sum_comp]
    rw [Fintype.sum_prod_type, sum_comm]
    refine sum_eq_zero fun c_rest _ => ?_
    have h0_ne : (⟨0, by omega⟩ : Fin n) ≠ idx_top := by
      intro h
      have hv := congrArg Fin.val h
      dsimp [idx_top] at hv
      omega
    have h1_ne : (⟨1, by omega⟩ : Fin n) ≠ idx_top := by
      intro h
      have hv := congrArg Fin.val h
      dsimp [idx_top] at hv
      omega
    have hpull :
        (∑ c_top : F₀,
            (fun c : Fin n → F₀ =>
              if c ⟨0, by omega⟩ = 0 then (0 : ℂ)
              else traceAddChar p F₀ (-c idx_top) *
                traceAddChar p F₀ (-a₀ * c ⟨1, by omega⟩ * (c ⟨0, by omega⟩)⁻¹))
            ((Equiv.piSplitAt idx_top fun _ => F₀).symm (c_top, c_rest))) =
          (if c_rest ⟨⟨0, by omega⟩, h0_ne⟩ = 0 then (0 : ℂ)
           else traceAddChar p F₀
             (-a₀ * c_rest ⟨⟨1, by omega⟩, h1_ne⟩ *
              (c_rest ⟨⟨0, by omega⟩, h0_ne⟩)⁻¹)) *
            ∑ c_top : F₀, traceAddChar p F₀ ((-1 : F₀) * c_top) := by
      rw [mul_sum]
      refine sum_congr rfl fun c_top _ => ?_
      dsimp only
      have htop_val :
          ((Equiv.piSplitAt idx_top fun _ => F₀).symm (c_top, c_rest)) idx_top = c_top := by
        simp [Equiv.piSplitAt]
      have h0_val :
          ((Equiv.piSplitAt idx_top fun _ => F₀).symm (c_top, c_rest)) ⟨0, by omega⟩ =
            c_rest ⟨⟨0, by omega⟩, h0_ne⟩ := by
        simp [Equiv.piSplitAt, h0_ne]
      have h1_val :
          ((Equiv.piSplitAt idx_top fun _ => F₀).symm (c_top, c_rest)) ⟨1, by omega⟩ =
            c_rest ⟨⟨1, by omega⟩, h1_ne⟩ := by
        simp [Equiv.piSplitAt, h1_ne]
      rw [htop_val, h0_val, h1_val, neg_one_mul]
      split_ifs <;> ring
    rw [hpull,
      sum_addChar_mul_left_eq_zero (traceAddChar_ne_one p F₀) (neg_ne_zero.mpr one_ne_zero),
      mul_zero]
  -- Phase 3: factor `X ^ 2 + M_seq 1 * X + M_seq 2 = (X - α) * (X - β)` and apply pole blowup.
  let P_quad : ℂ[X] := X ^ 2 + C (M_seq 1) * X + C (M_seq 2)
  have hPq_mon_deg : P_quad.Monic ∧ P_quad.natDegree = 2 := by
    have hrest_lt : (C (M_seq 1) * X + C (M_seq 2)).natDegree < 2 :=
      (natDegree_add_le _ _).trans_lt
        (max_lt ((natDegree_C_mul_le _ _).trans_lt (by simp)) (by simp))
    simpa only [P_quad, add_assoc] using monic_and_natDegree_X_pow_add hrest_lt
  have hPq_mon : P_quad.Monic := hPq_mon_deg.1
  have hPq_deg : P_quad.natDegree = 2 := hPq_mon_deg.2
  obtain ⟨α_vec, hPq_fac, _⟩ := exists_algClosed_linear_factors 2 P_quad hPq_mon hPq_deg
  let α := α_vec 0
  let β := α_vec 1
  have hfac2 : P_quad = (X - C α) * (X - C β) := by
    rw [hPq_fac, Fin.prod_univ_two]
  have hvieta_sum : α + β = -M_seq 1 := by
    have hc1 := congrArg (fun P : ℂ[X] => P.coeff 1) hfac2
    dsimp only [P_quad] at hc1
    rw [coeff_add, coeff_add, coeff_X_pow, ite_eq_right (by decide), zero_add, coeff_C_mul,
      coeff_X_one, mul_one, coeff_C, ite_eq_right (by decide), add_zero] at hc1
    have hrhs : ((X - C α) * (X - C β)).coeff 1 = -(α + β) := by
      have heq : (X - C α) * (X - C β) = X ^ 2 - C (α + β) * X + C (α * β) := by
        rw [map_add, map_mul]
        ring
      rw [heq, coeff_add, coeff_sub, coeff_X_pow, ite_eq_right (by decide), zero_sub,
        coeff_C_mul, coeff_X_one, mul_one, coeff_C, ite_eq_right (by decide), add_zero]
    linear_combination hc1 + hrhs
  have hvieta_prod : α * β = M_seq 2 := by
    have hc0 := congrArg (fun P : ℂ[X] => P.eval 0) hfac2
    dsimp only [P_quad] at hc0
    simp only [eval_add, eval_pow, eval_mul, eval_sub, eval_C, eval_X] at hc0
    linear_combination -hc0
  have hc_match : ∀ k : ℕ, M_seq k = rootProdRevCoeff α_vec k := by
    intro k
    dsimp only [rootProdRevCoeff]
    rw [← hPq_fac]
    by_cases hk2 : k ≤ 2
    · rw [ite_eq_left hk2]
      have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases hk_cases with rfl | rfl | rfl
      · rw [Nat.sub_zero, hM0, ← hPq_deg, hPq_mon.coeff_natDegree]
      · dsimp only [P_quad]
        simp [coeff_X_pow, coeff_C]
      · rw [Nat.sub_self, coeff_zero_eq_eval_zero]
        dsimp only [P_quad]
        simp
    · rw [ite_eq_right hk2]
      exact hM_ge3 k (by omega)
  have hpower_sum : ∀ m : ℕ, 1 ≤ m → S_seq m = -(α_vec 0 ^ m + α_vec 1 ^ m) := by
    intro m hm1
    have h := power_sums_eq_of_recurrence M_seq S_seq α_vec hc_match hS_rec m hm1
    rwa [Fin.sum_univ_two] at h
  let q₀ := Fintype.card F₀
  have hq₀_ge2 : 2 ≤ q₀ := Fintype.one_lt_card
  let m₀ : ℕ := 2 * (32 * p ^ 2 + 1)
  have hpow_bound : ∀ m : ℕ, m₀ ≤ m →
      ‖∑ i : Fin 2, α_vec i ^ m‖ ≤ (62 * (p : ℝ)) * (Real.sqrt q₀) ^ m := by
    intro m hm
    have hm1 : 1 ≤ m := by
      dsimp only [m₀] at hm
      omega
    rw [Fin.sum_univ_two, ← norm_neg, ← hpower_sum m hm1]
    let E_m := GaloisField p (r * m)
    let instFinEm : Fintype E_m := Fintype.ofFinite E_m
    let σ_m : E_m →ₐ[ZMod p] K_alg := galoisFieldLift p r m
    obtain ⟨hcard_Em, hsub_Em⟩ := galoisField_ext_embed_props (p := p) hr_pos hm1
    have ha_in_Em : ι₀ a₀ ∈ Set.range σ_m.toRingHom := hsub_Em a₀
    let a_m : E_m := ha_in_Em.choose
    have ha_m_spec : σ_m a_m = ι₀ a₀ := ha_in_Em.choose_spec
    have ha_m_ne : a_m ≠ 0 := fun h0 => by
      rw [h0, map_zero] at ha_m_spec
      exact ha₀ (ι₀.injective (ha_m_spec.symm.trans (map_zero ι₀).symm))
    have hS_eq_K : S_seq m = kloostermanSum (traceAddChar p E_m) 1 a_m := by
      have hS := hS_ext m hm1 (fun x => x + a_m * x⁻¹) (fun x _ => by
        dsimp only [θ_K]
        change σ_m (x + a_m * x⁻¹) = σ_m x + ι₀ a₀ * (σ_m x)⁻¹
        rw [map_add, map_mul, map_inv₀, ha_m_spec])
      rw [hS]
      simp only [true_and]
      exact kloostermanSum_one_eq_sum_ite (traceAddChar p E_m) a_m
    have hlarge_m : 32 * p ^ 2 ≤ Nat.sqrt (Fintype.card E_m) := by
      rw [hcard_Em]
      exact le_sqrt_pow_of_two_mul_le hq₀_ge2 (by
        dsimp only [m₀] at hm
        omega)
    rw [hS_eq_K]
    have hstep := stepanov_kloosterman_trace_sum_le E_m ha_m_ne hlarge_m
    have hsqrt_pow : Real.sqrt (Fintype.card E_m) = (Real.sqrt q₀) ^ m := by
      rw [hcard_Em, Nat.cast_pow, Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity),
        ← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (Nat.cast_nonneg q₀)]
    rwa [hsqrt_pow] at hstep
  have hsqrt_pos : 0 < Real.sqrt q₀ := Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hall_le := pole_blowup_norm_le α_vec hsqrt_pos hpow_bound
  have hα_le : ‖α‖ ≤ Real.sqrt q₀ := hall_le 0
  have hβ_le : ‖β‖ ≤ Real.sqrt q₀ := hall_le 1
  have hprod_norm : ‖α‖ * ‖β‖ = Real.sqrt q₀ * Real.sqrt q₀ := by
    rw [← norm_mul, hvieta_prod, hM2, Complex.norm_natCast,
      Real.mul_self_sqrt (Nat.cast_nonneg q₀)]
  have hα_eq : ‖α‖ = Real.sqrt q₀ := le_antisymm hα_le (by
    by_contra! hlt
    have hprod_lt : ‖α‖ * ‖β‖ < Real.sqrt q₀ * Real.sqrt q₀ :=
      calc ‖α‖ * ‖β‖ ≤ ‖α‖ * Real.sqrt q₀ := mul_le_mul_of_nonneg_left hβ_le (norm_nonneg α)
        _ < Real.sqrt q₀ * Real.sqrt q₀ := mul_lt_mul_of_pos_right hlt hsqrt_pos
    exact hprod_lt.ne hprod_norm)
  have hβ_eq : ‖β‖ = Real.sqrt q₀ :=
    mul_left_cancel₀ hsqrt_pos.ne' (hα_eq ▸ hprod_norm)
  exact ⟨α, β, hvieta_sum.trans (congrArg Neg.neg hM1), hvieta_prod.trans hM2, hα_eq, hβ_eq⟩

/-- Weil's (1948) sharp Kloosterman sum bound `‖K(a, b; F)‖ ≤ 2 √|F|` and `(re K) ^ 2 ≤ 4 |F|`
over every finite field `F` (including characteristic `2`). -/
theorem norm_kloostermanSum_le_two_mul_sqrt
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {a b : F} (hab : a ≠ 0 ∨ b ≠ 0) :
    ‖kloostermanSum ψ a b‖ ≤ 2 * Real.sqrt (Fintype.card F) ∧
      (kloostermanSum ψ a b).re ^ 2 ≤ 4 * (Fintype.card F : ℝ) := by
  have hq1 : (1 : ℝ) ≤ Real.sqrt (Fintype.card F) :=
    Real.one_le_sqrt.mpr (by exact_mod_cast Fintype.card_pos)
  have hnorm_le : ‖kloostermanSum ψ a b‖ ≤ 2 * Real.sqrt (Fintype.card F) := by
    by_cases ha0 : a = 0
    · have hb : b ≠ 0 := hab.resolve_left (not_not.mpr ha0)
      subst ha0
      rw [kloostermanSum_zero_left F hψ hb, norm_neg, norm_one]
      linarith only [hq1]
    · by_cases hb0 : b = 0
      · subst hb0
        rw [kloostermanSum_comm, kloostermanSum_zero_left F hψ ha0, norm_neg, norm_one]
        linarith only [hq1]
      · let p := ringChar F
        have : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
        have : CharP F p := ringChar.charP F
        let instAlg : Algebra (ZMod p) F := ZMod.algebra F p
        obtain ⟨u, hu_ne, rfl⟩ := exists_mulShift_traceAddChar p F hψ
        let ua : F := u * a
        have hua_ne : ua ≠ 0 := mul_ne_zero hu_ne ha0
        let c_ab : F := u ^ 2 * a * b
        have hc_ne : c_ab ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hu_ne) ha0) hb0
        have hscale : kloostermanSum ((traceAddChar p F).mulShift u) a b =
            kloostermanSum (traceAddChar p F) 1 c_ab := by
          dsimp only [kloostermanSum]
          refine (Fintype.sum_equiv (Equiv.mulLeft (Units.mk0 ua hua_ne)⁻¹) _ _
            fun y => ?_).symm
          change traceAddChar p F (1 * (y : F) + c_ab * ((y⁻¹ : Fˣ) : F)) =
            ((traceAddChar p F).mulShift u)
              (a * ((((Units.mk0 ua hua_ne)⁻¹ * y : Fˣ) : F)) +
                b * (((((Units.mk0 ua hua_ne)⁻¹ * y)⁻¹ : Fˣ) : F)))
          rw [AddChar.mulShift_apply, Units.val_mul, mul_inv_rev, Units.val_mul,
            Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val, inv_inv, Units.val_mk0]
          congr 1
          dsimp only [ua, c_ab]
          field_simp [hu_ne, ha0]
        rw [hscale]
        obtain ⟨α, β, hsum, _, hα, hβ⟩ := exists_kloosterman_frobenius_roots F (p := p) hc_ne
        have heq_neg : kloostermanSum (traceAddChar p F) 1 c_ab = -(α + β) := by
          linear_combination hsum
        rw [heq_neg, norm_neg]
        calc ‖α + β‖ ≤ ‖α‖ + ‖β‖ := norm_add_le α β
          _ = 2 * Real.sqrt (Fintype.card F) := by
              rw [hα, hβ]
              ring
  refine ⟨hnorm_le, ?_⟩
  have hre_le : |(kloostermanSum ψ a b).re| ≤ ‖kloostermanSum ψ a b‖ :=
    Complex.abs_re_le_norm _
  have habs_le : |(kloostermanSum ψ a b).re| ≤ 2 * Real.sqrt (Fintype.card F) :=
    hre_le.trans hnorm_le
  have hsq : |(kloostermanSum ψ a b).re| ^ 2 ≤ (2 * Real.sqrt (Fintype.card F)) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) habs_le 2
  rw [sq_abs, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at hsq
  linarith

end KloostermanWeil

end Cslib.NumberTheory
