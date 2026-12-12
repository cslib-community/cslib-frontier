/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.BipartiteExpanderRankCeiling.CodeDuality
public import CslibFrontier.Computability.PCP.BipartiteExpanderRankCeiling.Mixing
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Universal Bipartite-Expander Rank Ceiling for Linear Codes

This module formalizes the universal bipartite-expander rank ceiling for linear codes
over an arbitrary field `F` (specialized in particular to any finite field `𝔽_q` on `Fin N`).

Let `(S_u)_{u ∈ U}` be a `(Δ, D_R)`-bi-regular family of subsets `S_u ⊆ V` of a finite nonempty
coordinate set `V` of size `N = |V|`, with normalized bipartite averaging operator
`B : (V → ℝ) → (U → ℝ)`, `(B ψ) u = (1 / Δ) ∑_{v ∈ S_u} ψ v`, and second singular value
`σ₂(B) ≤ λ`. If a linear code `C ⊆ (V → F)` satisfies locally on every block `S_u`:
* `dim_F (C|_{S_u}) ≤ r` (`r ≥ 1`), and
* every nonzero `w ∈ C|_{S_u}` has Hamming weight `≥ (1 - δ_loc) Δ`,

with `δ_loc ∈ [0, 1/4)` and `λ ∈ [0, 1/5]`, then:
* **`expander_code_dim_le_of_alpha` (parametric form):** for every
  `α₀ ∈ [max (2 δ_loc) (9 λ²), 1/2]` with `α₀ > 0`,
  `dim_F C ≤ ⌈2 α₀ N / Δ⌉₊ · r + (324 / 25) · (λ⁴ / α₀) · N`.
* **`expander_code_dim_le` (optimized form):** if additionally
  `(9 √2 / 5) · λ² · √(Δ / r) ≤ 1/2`, then
  `dim_F C ≤ r + (4 r δ_loc / Δ + 18 r λ² / Δ + (36 √2 / 5) · λ² · √(r / Δ)) · N`.

## Main definitions

* `Cslib.PCP.BipartiteFamily`: a `(Δ, D_R)`-bi-regular family of block subsets `blocks u ⊆ V`.
* `Cslib.PCP.normInner`, `Cslib.PCP.normL2Sq`, `Cslib.PCP.normL2`: normalized `L₂` inner
  product and norm on a finite nonempty domain.
* `Cslib.PCP.BipartiteFamily.avgOp`, `avgAdj`, `secondSingularValue`: the normalized averaging
  operator `B`, its adjoint `B*`, and its second singular value `σ₂(B)`.
* `Cslib.PCP.codeRestrictMap`, `Cslib.PCP.codeRestrict`, `Cslib.PCP.hammingWeight`: coordinate
  restriction of a linear code `C ≤ (V → F)` to a subset `S : Finset V`.

## Main results

* `Cslib.PCP.BipartiteFamily.expander_code_dim_le_of_alpha`: parametric rank ceiling.
* `Cslib.PCP.BipartiteFamily.expander_code_dim_le`: optimized rank ceiling.
* `Cslib.PCP.BipartiteFamily.expander_code_dim_le_fin`: specialization to `V = Fin N`.
-/

public section

namespace Cslib.PCP

open Finset

namespace BipartiteFamily

theorem finrank_biUnion_blocks_le {U V F : Type*} [Fintype U] [DecidableEq V] [Field F]
    (B : BipartiteFamily U V)
    (C : Submodule F (V → F)) [Module.Finite F C] {t r : ℕ} (u : Fin t → U)
    (hdim : ∀ w : U, Module.finrank F (codeRestrict C (B.blocks w)) ≤ r) :
    Module.finrank F (codeEvalSpan C (univ.biUnion fun i => B.blocks (u i))) ≤ t * r := by
  have hbi := codeEvalSpan_biUnion C (univ : Finset (Fin t)) (fun i => B.blocks (u i))
  have hle_iSup : ∀ s : Finset (Fin t),
      Module.finrank F (⨆ i ∈ s, codeEvalSpan C (B.blocks (u i)) :
        Submodule F (Module.Dual F C)) ≤
        ∑ i ∈ s, Module.finrank F (codeEvalSpan C (B.blocks (u i))) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have hbot : (⨆ i ∈ (∅ : Finset (Fin t)), codeEvalSpan C (B.blocks (u i))) = ⊥ :=
        le_bot_iff.mp (iSup₂_le fun i hi => (Finset.notMem_empty i hi).elim)
      rw [hbot, finrank_bot, Finset.sum_empty]
    | insert a s ha ih =>
      rw [Finset.iSup_insert, Finset.sum_insert ha]
      exact (finrank_sup_le_add _ _).trans (Nat.add_le_add_left ih _)
  have hsum := hle_iSup univ
  rw [← hbi] at hsum
  calc Module.finrank F (codeEvalSpan C (univ.biUnion fun i => B.blocks (u i)))
      ≤ ∑ i : Fin t, Module.finrank F (codeEvalSpan C (B.blocks (u i))) := hsum
    _ ≤ ∑ _ : Fin t, r := Finset.sum_le_sum fun i _ => by
        rw [← finrank_codeRestrict_eq_finrank_evalSpan]; exact hdim (u i)
    _ = t * r := by rw [Finset.sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

section RankCeiling

variable {U V F : Type*} [Fintype U] [Fintype V] [DecidableEq V] [Nonempty U] [Nonempty V] [Field F]

/-- **Universal Bipartite-Expander Rank Ceiling, parametric form.**
For any field `F`, bi-regular subset family `B` with second singular value `σ₂(B) ≤ λ`,
and linear code `C ≤ (V → F)` whose restrictions `C|_{S_u}` all have dimension `≤ r` and minimum
Hamming weight `≥ (1 - δ_loc) Δ`, for every `α₀ ∈ [max (2 δ_loc) (9 λ²), 1/2]` with `α₀ > 0`,
`dim_F C ≤ ⌈2 α₀ |V| / Δ⌉₊ · r + (324 / 25) · (λ⁴ / α₀) · |V|`. -/
theorem expander_code_dim_le_of_alpha [DecidableEq F] (B : BipartiteFamily U V)
    (C : Submodule F (V → F)) (r : ℕ) (δ_loc lam α₀ : ℝ)
    (hlam0 : 0 ≤ lam) (hlam : B.secondSingularValue ≤ lam)
    (hdim : ∀ u : U, Module.finrank F (codeRestrict C (B.blocks u)) ≤ r)
    (hdist : ∀ u : U, ∀ w ∈ codeRestrict C (B.blocks u), w ≠ 0 →
      (1 - δ_loc) * (B.leftDeg : ℝ) ≤ (hammingWeight w : ℝ))
    (hα₀_pos : 0 < α₀) (hδ_le : 2 * δ_loc ≤ α₀) (hlam_le : 9 * lam ^ 2 ≤ α₀)
    (hα₀_le : α₀ ≤ 1 / 2) :
    (Module.finrank F C : ℝ) ≤
      (Nat.ceil (2 * α₀ * (Fintype.card V : ℝ) / (B.leftDeg : ℝ)) : ℝ) * (r : ℝ) +
        (324 / 25 : ℝ) * lam ^ 4 / α₀ * (Fintype.card V : ℝ) := by
  let _ : DecidableEq U := Classical.decEq U
  set t : ℕ := Nat.ceil (2 * α₀ * (Fintype.card V : ℝ) / (B.leftDeg : ℝ))
  have hLpos : (0 : ℝ) < B.leftDeg := Nat.cast_pos.mpr B.leftDeg_pos
  have hVpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have ht_ge : 2 * α₀ * (Fintype.card V : ℝ) ≤ (t : ℝ) * B.leftDeg :=
    (div_le_iff₀ hLpos).mp (Nat.le_ceil _)
  obtain ⟨u, hu⟩ := exists_union_blocks_dense B hα₀_pos.le hα₀_le t ht_ge
  let A₀ : Finset V := (univ : Finset (Fin t)).biUnion fun i => B.blocks (u i)
  let Z : Submodule F (Module.Dual F C) := codeEvalSpan C A₀
  have hZ_dim : Module.finrank F Z ≤ t * r := B.finrank_biUnion_blocks_le C u hdim
  let bad : Finset U := univ.filter fun w : U =>
    ((B.blocks w ∩ A₀).card : ℝ) ≤ δ_loc * B.leftDeg
  have hβ_le : (bad.card : ℝ) / Fintype.card U ≤ 4 * lam ^ 2 / α₀ :=
    B.badBlocks_density_le A₀ hlam hα₀_pos hδ_le hu
  have hβ_49 : (bad.card : ℝ) / Fintype.card U ≤ 4 / 9 :=
    hβ_le.trans ((div_le_iff₀ hα₀_pos).mpr (by linarith))
  let _ : DecidablePred (fun v => codeEval C v ∉ Z) := Classical.decPred _
  let Brem : Finset V := univ.filter fun v : V => codeEval C v ∉ Z
  have hcov : ∀ v ∈ Brem, ∀ w : U, v ∈ B.blocks w → w ∈ bad := fun v hv w hvw => by
    rw [mem_filter] at hv
    by_contra hnot
    have hgt : δ_loc * (B.blocks w).card < ((B.blocks w ∩ A₀).card : ℝ) := by
      rw [B.card_blocks w]
      have : ¬ ((B.blocks w ∩ A₀).card : ℝ) ≤ δ_loc * B.leftDeg := fun h =>
        hnot (mem_filter.mpr ⟨mem_univ w, h⟩)
      linarith
    have hspan_eq := codeEvalSpan_eq_of_localDist C Finset.inter_subset_left
      (by rw [B.card_blocks w]; exact hdist w) hgt
    exact hv.2 (codeEvalSpan_mono C Finset.inter_subset_right
      (hspan_eq ▸ codeEval_mem_span C hvw))
  have hrem_le := B.rem_density_le bad Brem hlam0 hlam hcov hβ_49
  have hrem_bound : (Brem.card : ℝ) ≤ (324 / 25 : ℝ) * lam ^ 4 / α₀ * Fintype.card V := by
    have hprod := hrem_le.trans (mul_le_mul_of_nonneg_left hβ_le (by positivity))
    rw [div_le_iff₀ hVpos] at hprod
    linarith [show (81 / 25 : ℝ) * lam ^ 2 * (4 * lam ^ 2 / α₀) * Fintype.card V =
      (324 / 25 : ℝ) * lam ^ 4 / α₀ * Fintype.card V by ring]
  have htop : codeEvalSpan C univ ≤ Z ⊔ codeEvalSpan C Brem := by
    refine Submodule.span_le.mpr fun _ ⟨v, _, hv_eq⟩ => hv_eq ▸ ?_
    by_cases hv : codeEval C v ∈ Z
    · exact Submodule.mem_sup_left hv
    · exact Submodule.mem_sup_right (codeEval_mem_span C (mem_filter.mpr ⟨mem_univ v, hv⟩))
  have hdim_nat : Module.finrank F C ≤ t * r + Brem.card := by
    rw [← finrank_codeEvalSpan_univ C]
    exact (Submodule.finrank_mono htop).trans
      ((finrank_sup_le_add _ _).trans (Nat.add_le_add hZ_dim (finrank_codeEvalSpan_le_card C Brem)))
  have hdim_real : (Module.finrank F C : ℝ) ≤ (t : ℝ) * r + Brem.card := by exact_mod_cast hdim_nat
  linarith

private theorem expander_tradeoff_bound {Δ r δ_loc lam : ℝ} (hΔ : 0 < Δ) (hr : 0 < r)
    (hδ0 : 0 ≤ δ_loc) (hlam0 : 0 ≤ lam) :
    let α₀ : ℝ := max (2 * δ_loc) (max (9 * lam ^ 2)
      ((9 * Real.sqrt 2 / 5) * lam ^ 2 * Real.sqrt (Δ / r)))
    2 * α₀ * r / Δ + (324 / 25 : ℝ) * lam ^ 4 / α₀ ≤
      4 * r * δ_loc / Δ + 18 * r * lam ^ 2 / Δ +
        (36 * Real.sqrt 2 / 5) * lam ^ 2 * Real.sqrt (r / Δ) := by
  intro α₀
  set c : ℝ := (9 * Real.sqrt 2 / 5) * lam ^ 2 * Real.sqrt (Δ / r)
  have hc0 : 0 ≤ c := by positivity
  have hα_sum : α₀ ≤ 2 * δ_loc + 9 * lam ^ 2 + c := by
    change max (2 * δ_loc) (max (9 * lam ^ 2) c) ≤ _
    exact max_le (by linarith [sq_nonneg lam]) (max_le (by linarith) (by linarith [sq_nonneg lam]))
  have hsqrt_id : Real.sqrt (Δ / r) * (r / Δ) = Real.sqrt (r / Δ) := by
    rw [Real.sqrt_div hΔ.le, Real.sqrt_div hr.le]
    field_simp [hΔ.ne', hr.ne']
    rw [Real.sq_sqrt hΔ.le, Real.sq_sqrt hr.le]; ring
  have hterm1 : 2 * α₀ * r / Δ ≤
      4 * r * δ_loc / Δ + 18 * r * lam ^ 2 / Δ +
        (18 * Real.sqrt 2 / 5) * lam ^ 2 * Real.sqrt (r / Δ) := by
    have h1 : 2 * α₀ * r / Δ ≤ 2 * (2 * δ_loc + 9 * lam ^ 2 + c) * r / Δ :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hα_sum (by norm_num)) hr.le) hΔ.le
    calc 2 * α₀ * r / Δ ≤ 2 * (2 * δ_loc + 9 * lam ^ 2 + c) * r / Δ := h1
      _ = 4 * r * δ_loc / Δ + 18 * r * lam ^ 2 / Δ +
            (18 * Real.sqrt 2 / 5) * lam ^ 2 * (Real.sqrt (Δ / r) * (r / Δ)) := by
          simp only [c]; ring
      _ = _ := by rw [hsqrt_id]
  have hterm2 : (324 / 25 : ℝ) * lam ^ 4 / α₀ ≤
      (18 * Real.sqrt 2 / 5) * lam ^ 2 * Real.sqrt (r / Δ) := by
    by_cases hl0 : lam = 0
    · rw [hl0]; norm_num
    · have hlp : 0 < lam := lt_of_le_of_ne hlam0 (Ne.symm hl0)
      have hcp : 0 < c := by positivity
      have hc_le : c ≤ α₀ := (le_max_right _ _).trans (le_max_right _ _)
      have hstep := div_le_div_of_nonneg_left
        (show 0 ≤ (324 / 25 : ℝ) * lam ^ 4 by positivity) hcp hc_le
      refine hstep.trans_eq ?_
      simp only [c]
      have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hsdr : Real.sqrt (Δ / r) * Real.sqrt (r / Δ) = 1 := by
        rw [← Real.sqrt_mul (by positivity), div_mul_div_comm, mul_comm Δ,
          div_self (mul_pos hr hΔ).ne', Real.sqrt_one]
      field_simp [hlp.ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne',
        (Real.sqrt_pos.mpr (div_pos hΔ hr)).ne']
      nlinarith [hs2, hsdr]
  linarith

/-- **Universal Bipartite-Expander Rank Ceiling, optimized form.**
If `δ_loc ∈ [0, 1/4)`, `λ ∈ [0, 1/5]`, `r ≥ 1`, and `(9 √2 / 5) · λ² · √(Δ / r) ≤ 1/2`, then
`dim_F C ≤ r + (4 r δ_loc / Δ + 18 r λ² / Δ + (36 √2 / 5) · λ² · √(r / Δ)) · |V|`. -/
theorem expander_code_dim_le [DecidableEq F] (B : BipartiteFamily U V)
    (C : Submodule F (V → F)) {r : ℕ} (hr : 1 ≤ r) {δ_loc lam : ℝ}
    (hδ0 : 0 ≤ δ_loc) (hδlt : δ_loc < 1 / 4) (hlam0 : 0 ≤ lam) (hlam_le : lam ≤ 1 / 5)
    (hlam : B.secondSingularValue ≤ lam)
    (hdim : ∀ u : U, Module.finrank F (codeRestrict C (B.blocks u)) ≤ r)
    (hdist : ∀ u : U, ∀ w ∈ codeRestrict C (B.blocks u), w ≠ 0 →
      (1 - δ_loc) * (B.leftDeg : ℝ) ≤ (hammingWeight w : ℝ))
    (htrade : (9 * Real.sqrt 2 / 5) * lam ^ 2 *
      Real.sqrt ((B.leftDeg : ℝ) / (r : ℝ)) ≤ 1 / 2) :
    (Module.finrank F C : ℝ) ≤
      (r : ℝ) + (4 * (r : ℝ) * δ_loc / (B.leftDeg : ℝ) +
        18 * (r : ℝ) * lam ^ 2 / (B.leftDeg : ℝ) +
        (36 * Real.sqrt 2 / 5) * lam ^ 2 * Real.sqrt ((r : ℝ) / (B.leftDeg : ℝ))) *
          (Fintype.card V : ℝ) := by
  have hLpos : (0 : ℝ) < B.leftDeg := Nat.cast_pos.mpr B.leftDeg_pos
  have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hVpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  by_cases htriv : δ_loc = 0 ∧ lam = 0
  · obtain ⟨rfl, rfl⟩ := htriv
    obtain ⟨u₀⟩ := ‹Nonempty U›
    have hfull : B.blocks u₀ = univ := B.blocks_eq_univ_of_secondSingularValue_eq_zero hlam u₀
    have hfin : Module.finrank F C ≤ r := by
      rw [← finrank_codeEvalSpan_univ C, ← hfull, ← finrank_codeRestrict_eq_finrank_evalSpan]
      exact hdim u₀
    have hrc : (Module.finrank F C : ℝ) ≤ r := by exact_mod_cast hfin
    have hnonneg : (0 : ℝ) ≤ (4 * (r : ℝ) * 0 / B.leftDeg + 18 * r * 0 ^ 2 / B.leftDeg +
        36 * Real.sqrt 2 / 5 * 0 ^ 2 * Real.sqrt (r / B.leftDeg)) * Fintype.card V := by positivity
    linarith
  · set c : ℝ := (9 * Real.sqrt 2 / 5) * lam ^ 2 * Real.sqrt ((B.leftDeg : ℝ) / r)
    set α₀ : ℝ := max (2 * δ_loc) (max (9 * lam ^ 2) c)
    have hα₀_pos : 0 < α₀ := by
      by_cases hδp : 0 < δ_loc
      · exact (by linarith : (0 : ℝ) < 2 * δ_loc).trans_le (le_max_left _ _)
      · have hlp : 0 < lam := lt_of_le_of_ne hlam0 fun h =>
          htriv ⟨le_antisymm (not_lt.mp hδp) hδ0, h.symm⟩
        exact (by positivity : (0 : ℝ) < 9 * lam ^ 2).trans_le
          ((le_max_left _ _).trans (le_max_right _ _))
    have hα₀_le : α₀ ≤ 1 / 2 := max_le (by linarith) (max_le (by nlinarith) htrade)
    have hbase := B.expander_code_dim_le_of_alpha C r δ_loc lam α₀ hlam0 hlam hdim hdist
      hα₀_pos (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _)) hα₀_le
    have hceil : (Nat.ceil (2 * α₀ * (Fintype.card V : ℝ) / B.leftDeg) : ℝ) <
        2 * α₀ * (Fintype.card V : ℝ) / B.leftDeg + 1 := Nat.ceil_lt_add_one (by positivity)
    have hpart1 : (Nat.ceil (2 * α₀ * (Fintype.card V : ℝ) / B.leftDeg) : ℝ) * r ≤
        r + (2 * α₀ * r / B.leftDeg) * Fintype.card V := by
      have := mul_le_mul_of_nonneg_right hceil.le hrpos.le
      linarith [show (2 * α₀ * (Fintype.card V : ℝ) / B.leftDeg + 1) * r =
        r + (2 * α₀ * r / B.leftDeg) * Fintype.card V by ring]
    have hcomb := expander_tradeoff_bound hLpos hrpos hδ0 hlam0
    linarith [mul_le_mul_of_nonneg_right hcomb hVpos.le]

/-- Specialization of `expander_code_dim_le_of_alpha` to `V = Fin N` (`N ≥ 1`). -/
theorem expander_code_dim_le_of_alpha_fin [DecidableEq F] {N : ℕ} [NeZero N]
    (B : BipartiteFamily U (Fin N))
    (C : Submodule F (Fin N → F)) (r : ℕ) (δ_loc lam α₀ : ℝ)
    (hlam0 : 0 ≤ lam) (hlam : B.secondSingularValue ≤ lam)
    (hdim : ∀ u : U, Module.finrank F (codeRestrict C (B.blocks u)) ≤ r)
    (hdist : ∀ u : U, ∀ w ∈ codeRestrict C (B.blocks u), w ≠ 0 →
      (1 - δ_loc) * (B.leftDeg : ℝ) ≤ (hammingWeight w : ℝ))
    (hα₀_pos : 0 < α₀) (hδ_le : 2 * δ_loc ≤ α₀) (hlam_le : 9 * lam ^ 2 ≤ α₀)
    (hα₀_le : α₀ ≤ 1 / 2) :
    (Module.finrank F C : ℝ) ≤
      (Nat.ceil (2 * α₀ * (N : ℝ) / (B.leftDeg : ℝ)) : ℝ) * (r : ℝ) +
        (324 / 25 : ℝ) * lam ^ 4 / α₀ * (N : ℝ) := by
  simpa only [Fintype.card_fin] using
    B.expander_code_dim_le_of_alpha C r δ_loc lam α₀ hlam0 hlam hdim hdist
      hα₀_pos hδ_le hlam_le hα₀_le

/-- Specialization of `expander_code_dim_le` to `V = Fin N` (`N ≥ 1`). -/
theorem expander_code_dim_le_fin [DecidableEq F] {N : ℕ} [NeZero N]
    (B : BipartiteFamily U (Fin N))
    (C : Submodule F (Fin N → F)) {r : ℕ} (hr : 1 ≤ r) {δ_loc lam : ℝ}
    (hδ0 : 0 ≤ δ_loc) (hδlt : δ_loc < 1 / 4) (hlam0 : 0 ≤ lam) (hlam_le : lam ≤ 1 / 5)
    (hlam : B.secondSingularValue ≤ lam)
    (hdim : ∀ u : U, Module.finrank F (codeRestrict C (B.blocks u)) ≤ r)
    (hdist : ∀ u : U, ∀ w ∈ codeRestrict C (B.blocks u), w ≠ 0 →
      (1 - δ_loc) * (B.leftDeg : ℝ) ≤ (hammingWeight w : ℝ))
    (htrade : (9 * Real.sqrt 2 / 5) * lam ^ 2 *
      Real.sqrt ((B.leftDeg : ℝ) / (r : ℝ)) ≤ 1 / 2) :
    (Module.finrank F C : ℝ) ≤
      (r : ℝ) + (4 * (r : ℝ) * δ_loc / (B.leftDeg : ℝ) +
        18 * (r : ℝ) * lam ^ 2 / (B.leftDeg : ℝ) +
        (36 * Real.sqrt 2 / 5) * lam ^ 2 * Real.sqrt ((r : ℝ) / (B.leftDeg : ℝ))) * (N : ℝ) := by
  simpa only [Fintype.card_fin] using
    B.expander_code_dim_le C hr hδ0 hδlt hlam0 hlam_le hlam hdim hdist htrade

end RankCeiling

end BipartiteFamily

end Cslib.PCP
