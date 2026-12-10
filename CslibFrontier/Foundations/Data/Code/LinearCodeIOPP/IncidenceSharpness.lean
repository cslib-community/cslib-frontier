/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.Defs
public import Mathlib.Data.Nat.Choose.Basic
import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.CoreEngine
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Disjoint
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Incidence-Code Sharpness of the Degree-`r` Proximity-Gap Phase Transition

Constructs the explicit incidence-code family witnessing the sharpness of the degree-`r`
proximity-gap phase transition `θ_{r + 2}(δ) = 1 - (1 - δ)^(1 / (r + 2))` and the exact
maximal correlated-agreement ceiling `1 - (1 - θ)^(r + 1)` for general linear codes over finite
fields [BenSassonCarmonIshaiKoppartySaraf2020], [MacWilliamsSloane1977].

Given a finite field `F` of size `q ≥ t + r + 2`, the ambient coordinate space consists of pairs
`(T, v)` where `T ⊆ F` has cardinality `t` and `v : T → F`. Mapping each weight function
`μ : F → F` to the linear evaluation `(T, v) ↦ ∑_{x ∈ T} μ(x) v(x)` yields a linear code `C`
obtained as the image of the degree-`r` Reed–Solomon dual `RSperp`. Exact linear-form counting
(`card_linear_form_ne_zero`) determines the Hamming weight of every codeword from its support
size, yielding exact minimum distance, `100%` curve proximity, and a matching correlated-distance
lower bound (`sharpness_incidenceCode_phaseTransition`).

## Main results

* `Cslib.Code.LinearCodeIOPP.card_linear_form_ne_zero`: exact count of functions `v : T → F` on
  which a nonzero linear form over a finite field `F` does not vanish.
* `Cslib.Code.LinearCodeIOPP.sharpness_incidenceCode_phaseTransition`: explicit incidence-code
  witness matching the degree-`r` proximity-gap phase transition and correlated-agreement ceiling.

## References

* [E. Ben-Sasson, D. Carmon, Y. Ishai, S. Kopparty, S. Saraf,
  *Proximity Gaps for Reed–Solomon Codes*][BenSassonCarmonIshaiKoppartySaraf2020]
* [F. J. MacWilliams, N. J. A. Sloane, *The Theory of Error-Correcting Codes*]
  [MacWilliamsSloane1977]
-/

public section

namespace Cslib.Code.LinearCodeIOPP

open Cslib.Code
open scoped BigOperators

/-- For any finite type `T` with a distinguished element `a₀` and nonzero coefficient `c a₀ ≠ 0`,
the number of functions `v : T → F` with `∑ x : T, c x * v x ≠ 0` is exactly
`(Fintype.card F - 1) * (Fintype.card F) ^ (Fintype.card T - 1)`. -/
theorem card_linear_form_ne_zero {F T : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype T] [DecidableEq T] (c : T → F) (a₀ : T) (ha₀ : c a₀ ≠ 0) :
    (Finset.univ.filter (fun v : T → F => ∑ x : T, c x * v x ≠ 0)).card =
      (Fintype.card F - 1) * (Fintype.card F) ^ (Fintype.card T - 1) := by
  classical
  let ZeroSet := Finset.univ.filter (fun v : T → F => ∑ x : T, c x * v x = 0)
  have hZero_card : ZeroSet.card = (Fintype.card F) ^ (Fintype.card T - 1) := by
    let T' := {x : T // x ≠ a₀}
    have hT'_card : Fintype.card T' = Fintype.card T - 1 := by
      have huniq : Fintype.card {x : T // x = a₀} = 1 := Fintype.card_unique
      rw [Fintype.card_subtype_compl, huniq]
    have hbij : ZeroSet.card = (Finset.univ : Finset (T' → F)).card := by
      refine Finset.card_bij (fun v _ (x : T') => v x.val) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro v₁ hv₁ v₂ hv₂ heq
        have h1 : ∑ x : T, c x * v₁ x = 0 := (Finset.mem_filter.mp hv₁).right
        have h2 : ∑ x : T, c x * v₂ x = 0 := (Finset.mem_filter.mp hv₂).right
        ext x
        by_cases hx : x = a₀
        · subst hx
          have hsum1 : ∑ y ∈ Finset.univ.erase x, c y * v₁ y =
              ∑ y ∈ Finset.univ.erase x, c y * v₂ y := by
            refine Finset.sum_congr rfl (fun y hy => ?_)
            have hne : y ≠ x := Finset.ne_of_mem_erase hy
            have hval := congr_fun heq ⟨y, hne⟩
            rw [hval]
          have hs1 : c x * v₁ x + ∑ y ∈ Finset.univ.erase x, c y * v₁ y = 0 := by
            rw [Finset.add_sum_erase Finset.univ (fun y => c y * v₁ y) (Finset.mem_univ x)]
            exact h1
          have hs2 : c x * v₂ x + ∑ y ∈ Finset.univ.erase x, c y * v₂ y = 0 := by
            rw [Finset.add_sum_erase Finset.univ (fun y => c y * v₂ y) (Finset.mem_univ x)]
            exact h2
          have hmul : c x * (v₁ x - v₂ x) = 0 := by linear_combination hs1 - hs2 - hsum1
          rcases mul_eq_zero.mp hmul with hc0 | hsub0
          · exact absurd hc0 ha₀
          · exact sub_eq_zero.mp hsub0
        · exact congr_fun heq ⟨x, hx⟩
      · intro g _
        let v : T → F := fun x =>
          if hx : x = a₀ then -(c a₀)⁻¹ * ∑ y : T', c y.val * g y else g ⟨x, hx⟩
        have hv_mem : v ∈ ZeroSet := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀)]
          have hva0 : v a₀ = -(c a₀)⁻¹ * ∑ y : T', c y.val * g y := dite_eq_left rfl
          have hrest : ∑ y ∈ Finset.univ.erase a₀, c y * v y = ∑ y : T', c y.val * g y := by
            refine Finset.sum_bij (fun y hy => ⟨y, Finset.ne_of_mem_erase hy⟩) ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro _ _ _ _ h; exact Subtype.mk.inj h
            · intro y _
              exact ⟨y.val, Finset.mem_erase.mpr ⟨y.property, Finset.mem_univ _⟩, rfl⟩
            · intro y hy
              have hne : y ≠ a₀ := Finset.ne_of_mem_erase hy
              dsimp only [v]
              rw [dite_eq_right hne]
          rw [hva0, hrest]
          field_simp [ha₀]
          ring
        refine ⟨v, hv_mem, ?_⟩
        ext ⟨y, hy⟩
        exact dite_eq_right hy
    rw [hbij, Finset.card_univ, Fintype.card_fun, hT'_card]
  have hcompl := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (T → F))) (p := fun v => ∑ x : T, c x * v x = 0)
  rw [Finset.card_univ, Fintype.card_fun] at hcompl
  have hT_pos : 1 ≤ Fintype.card T := Fintype.card_pos_iff.mpr ⟨a₀⟩
  have hpow : (Fintype.card F) ^ (Fintype.card T) =
      Fintype.card F * (Fintype.card F) ^ (Fintype.card T - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hT_pos, pow_succ']
  change ZeroSet.card + (Finset.univ.filter (fun v : T → F => ∑ x : T, c x * v x ≠ 0)).card = _
    at hcompl
  rw [hZero_card, hpow] at hcompl
  have hq1 : 1 ≤ Fintype.card F := Fintype.card_pos
  have hmul_sub : (Fintype.card F - 1) * (Fintype.card F) ^ (Fintype.card T - 1) +
      (Fintype.card F) ^ (Fintype.card T - 1) =
      Fintype.card F * (Fintype.card F) ^ (Fintype.card T - 1) := by
    rw [← add_one_mul, Nat.sub_add_cancel hq1]
  omega

/-- **Theorem 8 (Incidence-Code Sharpness of the Degree-`r` Proximity-Gap Phase Transition).**
For every finite field `F` and parameters `r, t ≥ 1` with `t + r + 2 ≤ |F|`, there exists a
finite coordinate space `Ω`, a linear code `C ≤ (Ω → F)`, and a degree-`r` curve `u` whose
relative minimum distance is exactly `(1 - 1/q)(1 - C(q - (r + 2), t) / C(q, t))`, whose every
curve evaluation `curveEval u β` lies within relative distance `(1 - 1/q)(t / q)` of `C`, and
whose joint correlated distance to `C` is at least `(1 - 1/q)(1 - C(q - (r + 1), t) / C(q, t))`. -/
theorem sharpness_incidenceCode_phaseTransition
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    {r t : ℕ} (_hr : 1 ≤ r) (ht : 1 ≤ t) (htq : t + r + 2 ≤ Fintype.card F) :
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : DecidableEq Ω)
      (C : Submodule F (Ω → F)) (u : Fin (r + 1) → Ω → F),
      0 < Fintype.card Ω ∧
      (∀ c ∈ C, c ≠ 0 →
        (1 - 1 / (Fintype.card F : ℝ)) *
          (1 - ((Nat.choose (Fintype.card F - (r + 2)) t : ℝ) /
                (Nat.choose (Fintype.card F) t : ℝ))) ≤
          (hammingDist c 0 : ℝ) / (Fintype.card Ω : ℝ)) ∧
      (∃ c ∈ C, c ≠ 0 ∧
        (hammingDist c 0 : ℝ) / (Fintype.card Ω : ℝ) =
          (1 - 1 / (Fintype.card F : ℝ)) *
            (1 - ((Nat.choose (Fintype.card F - (r + 2)) t : ℝ) /
                  (Nat.choose (Fintype.card F) t : ℝ)))) ∧
      (∀ β : F, ∃ c ∈ C,
        (hammingDist (curveEval u β) c : ℝ) / (Fintype.card Ω : ℝ) ≤
          (1 - 1 / (Fintype.card F : ℝ)) * ((t : ℝ) / (Fintype.card F : ℝ))) ∧
      (∀ v : Fin (r + 1) → Ω → F, (∀ j, v j ∈ C) →
        (1 - 1 / (Fintype.card F : ℝ)) *
          (1 - ((Nat.choose (Fintype.card F - (r + 1)) t : ℝ) /
                (Nat.choose (Fintype.card F) t : ℝ))) ≤
          ((Finset.univ.filter (fun i => ∃ j, u j i ≠ v j i)).card : ℝ) /
            (Fintype.card Ω : ℝ)) := by
  classical
  set q := Fintype.card F
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have ht_le_q : t ≤ q := by omega
  let TSet := {s : Finset F // s.card = t}
  let Ω := Σ (T : TSet), ({x : F // x ∈ T.val} → F)
  have hTSet_card : Fintype.card TSet = Nat.choose q t := by
    have hbij : Fintype.card TSet = ((Finset.univ : Finset F).powersetCard t).card := by
      rw [← Fintype.card_coe]
      refine Fintype.card_of_bijective (f := fun T : TSet =>
        (⟨T.val, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, T.property⟩⟩ :
          {s // s ∈ (Finset.univ : Finset F).powersetCard t})) ?_
      constructor
      · intro a b hab; exact Subtype.ext (Subtype.mk.inj hab)
      · rintro ⟨s, hs⟩; exact ⟨⟨s, (Finset.mem_powersetCard.mp hs).right⟩, rfl⟩
    rw [hbij, Finset.card_powersetCard, Finset.card_univ]
  have hΩ_card : Fintype.card Ω = Nat.choose q t * q ^ t := by
    simp only [Ω, Fintype.card_sigma]
    have hfiber : ∀ T : TSet, Fintype.card ({x : F // x ∈ T.val} → F) = q ^ t := by
      intro T
      rw [Fintype.card_fun, Fintype.card_coe, T.property]
    rw [Finset.sum_congr rfl (fun T _ => hfiber T), Finset.sum_const, Finset.card_univ,
      hTSet_card, smul_eq_mul]
  have hΩ_pos : 0 < Fintype.card Ω := by
    rw [hΩ_card]
    exact mul_pos (Nat.choose_pos ht_le_q) (pow_pos (by omega) t)
  have hΩ_real_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr hΩ_pos
  have hchoose_pos : (0 : ℝ) < (Nat.choose q t : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos ht_le_q)
  have hcard_sigma : ∀ (P : Ω → Prop) [DecidablePred P],
      (Finset.univ.filter P).card =
        ∑ T : TSet,
          (Finset.univ.filter (fun v : {x : F // x ∈ T.val} → F => P ⟨T, v⟩)).card := by
    intro P _
    have hbij : (Finset.univ.filter P).card =
        ((Finset.univ : Finset TSet).sigma (fun T =>
          Finset.univ.filter (fun v : {x : F // x ∈ T.val} → F => P ⟨T, v⟩))).card := by
      refine Finset.card_bij (fun p _ => p) ?_ ?_ ?_
      · rintro ⟨T, v⟩ hp
        exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).right⟩⟩
      · intro _ _ _ _ h; exact h
      · rintro ⟨T, v⟩ h
        exact ⟨⟨T, v⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp (Finset.mem_sigma.mp h).right).right⟩, rfl⟩
    rw [hbij, Finset.card_sigma]
  have hHit_card : ∀ K : Finset F,
      ((Finset.univ : Finset TSet).filter (fun T => ¬ Disjoint T.val K)).card =
        Nat.choose q t - Nat.choose (q - K.card) t := by
    intro K
    let DisjT := (Finset.univ : Finset TSet).filter (fun T => Disjoint T.val K)
    have hDisjT_card : DisjT.card = Nat.choose (q - K.card) t := by
      have hbij : DisjT.card = ((Kᶜ).powersetCard t).card := by
        refine Finset.card_bij (fun T _ => T.val) ?_ ?_ ?_
        · intro T hT
          have hdisj : Disjoint T.val K := (Finset.mem_filter.mp hT).right
          exact Finset.mem_powersetCard.mpr
            ⟨fun x hx => Finset.mem_compl.mpr (Finset.disjoint_left.mp hdisj hx), T.property⟩
        · intro a _ b _ h; exact Subtype.ext h
        · intro s hs
          rcases Finset.mem_powersetCard.mp hs with ⟨hsub, hcard⟩
          refine ⟨⟨s, hcard⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          exact Finset.disjoint_left.mpr (fun x hx => Finset.mem_compl.mp (hsub hx))
      rw [hbij, Finset.card_powersetCard, Finset.card_compl]
    have hcompl := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset TSet)) (p := fun T => Disjoint T.val K)
    rw [Finset.card_univ, hTSet_card] at hcompl
    have h1 : (Finset.univ.filter (fun T : TSet => Disjoint T.val K)).card = DisjT.card := rfl
    rw [h1, hDisjT_card] at hcompl
    omega
  have hratio_id : ∀ s : ℕ, s ≤ q →
      (((Nat.choose q t - Nat.choose (q - s) t) * ((q - 1) * q ^ (t - 1)) : ℕ) : ℝ) /
        (Fintype.card Ω : ℝ) =
      (1 - 1 / (q : ℝ)) * (1 - (Nat.choose (q - s) t : ℝ) / (Nat.choose q t : ℝ)) := by
    intro s hs
    have hch_le : Nat.choose (q - s) t ≤ Nat.choose q t := Nat.choose_le_choose t (Nat.sub_le q s)
    rw [hΩ_card, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hch_le,
      Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one, Nat.cast_pow, Nat.cast_pow]
    have hpow : (q : ℝ) ^ t = (q : ℝ) * (q : ℝ) ^ (t - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel ht, pow_succ']
    rw [hpow]
    have hqt_ne : (q : ℝ) ^ (t - 1) ≠ 0 := (pow_pos hq_pos _).ne'
    field_simp [hq_pos.ne', hchoose_pos.ne', hqt_ne]
  have hratio_mono : ∀ {a b : ℕ}, a ≤ b →
      (1 - 1 / (q : ℝ)) * (1 - (Nat.choose (q - a) t : ℝ) / (Nat.choose q t : ℝ)) ≤
        (1 - 1 / (q : ℝ)) * (1 - (Nat.choose (q - b) t : ℝ) / (Nat.choose q t : ℝ)) := by
    intro a b hab
    refine mul_le_mul_of_nonneg_left ?_ (by
      have : (1 : ℝ) / q ≤ 1 := (div_le_one hq_pos).mpr (by exact_mod_cast (by omega : 1 ≤ q))
      linarith)
    have hch : Nat.choose (q - b) t ≤ Nat.choose (q - a) t := Nat.choose_le_choose t (by omega)
    have hdiv : (Nat.choose (q - b) t : ℝ) / (Nat.choose q t : ℝ) ≤
        (Nat.choose (q - a) t : ℝ) / (Nat.choose q t : ℝ) :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr hch) hchoose_pos.le
    linarith
  have hpascal : Nat.choose q t = Nat.choose (q - 1) (t - 1) + Nat.choose (q - 1) t := by
    have hq_eq : q = (q - 1) + 1 := by omega
    have ht_eq : t = (t - 1) + 1 := by omega
    conv_lhs => rw [hq_eq, ht_eq]
    rw [Nat.choose_succ_succ]
    congr 1
    exact congr_arg (Nat.choose (q - 1)) ht_eq.symm
  -- Linear map Φ : (F → F) →ₗ[F] (Ω → F) sending μ to ⟨T, v⟩ ↦ ∑ x : T, μ x * v x
  let Φ : (F → F) →ₗ[F] (Ω → F) :=
    { toFun := fun μ ⟨T, v⟩ => ∑ x : {x : F // x ∈ T.val}, μ x.val * v x
      map_add' := fun μ₁ μ₂ => by
        ext ⟨T, v⟩
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun a μ => by
        ext ⟨T, v⟩
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun x _ => by ring) }
  have hΦ_weight : ∀ μ : F → F,
      let K := Finset.univ.filter (fun α : F => μ α ≠ 0)
      hammingDist (Φ μ) 0 =
        (Nat.choose q t - Nat.choose (q - K.card) t) * ((q - 1) * q ^ (t - 1)) := by
    intro μ K
    rw [hammingDist, hcard_sigma (fun p : Ω => Φ μ p ≠ (0 : Ω → F) p)]
    let HitT := (Finset.univ : Finset TSet).filter (fun T => ¬ Disjoint T.val K)
    have hT_fiber : ∀ T : TSet,
        (Finset.univ.filter (fun v : {x : F // x ∈ T.val} → F =>
          Φ μ ⟨T, v⟩ ≠ (0 : Ω → F) ⟨T, v⟩)).card =
        if T ∈ HitT then (q - 1) * q ^ (t - 1) else 0 := by
      intro T
      by_cases hhit : T ∈ HitT
      · simp only [hhit, ↓reduceIte, Φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
        have hnd : ¬ Disjoint T.val K := (Finset.mem_filter.mp hhit).right
        rw [Finset.not_disjoint_iff] at hnd
        rcases hnd with ⟨α₀, hα₀T, hα₀K⟩
        have hμα₀ : μ α₀ ≠ 0 := (Finset.mem_filter.mp hα₀K).right
        have hc := card_linear_form_ne_zero (fun x : {x : F // x ∈ T.val} => μ x.val) ⟨α₀, hα₀T⟩
          hμα₀
        rw [Fintype.card_coe, T.property] at hc
        exact hc
      · simp only [hhit, ↓reduceIte, Φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
        have hdisj : Disjoint T.val K := by
          by_contra hnd
          exact hhit (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnd⟩)
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro v _
        push Not
        refine Finset.sum_eq_zero (fun x _ => ?_)
        have hx0 : μ x.val = 0 := by
          by_contra hne
          exact Finset.disjoint_left.mp hdisj x.property
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
        rw [hx0, zero_mul]
    rw [Finset.sum_congr rfl (fun T _ => hT_fiber T), Finset.sum_ite, Finset.sum_const_zero,
      add_zero, Finset.sum_const, smul_eq_mul]
    have hfil_eq : (Finset.univ.filter (fun T : TSet => T ∈ HitT)).card = HitT.card := by
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [hfil_eq, hHit_card K]
  -- Define RSperp ≤ (F → F) and code C = RSperp.map Φ
  let RSperp : Submodule F (F → F) :=
    { carrier := {μ | ∀ j : Fin (r + 1), ∑ α : F, μ α * α ^ (j : ℕ) = 0}
      zero_mem' := fun _ => by simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero]
      add_mem' := fun {a b} ha hb j => by
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, ha j, hb j, add_zero]
      smul_mem' := fun c {a} ha j => by
        simp only [Pi.smul_apply, smul_eq_mul]
        have hsm : ∑ α : F, (c * a α) * α ^ (j : ℕ) = c * ∑ α : F, a α * α ^ (j : ℕ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun α _ => by ring)
        rw [hsm, ha j, mul_zero] }
  let C : Submodule F (Ω → F) := RSperp.map Φ
  have hRSperp_supp : ∀ μ ∈ RSperp, μ ≠ 0 →
      r + 2 ≤ (Finset.univ.filter (fun α : F => μ α ≠ 0)).card := by
    intro μ hμ hne
    set K := Finset.univ.filter (fun α : F => μ α ≠ 0)
    by_contra hlt
    push Not at hlt
    have hKne : K.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      apply hne; ext α
      by_contra hα
      have hmem : α ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα⟩
      rw [hemp] at hmem; exact Finset.notMem_empty _ hmem
    rcases hKne with ⟨α₀, hα₀K⟩
    let P : Polynomial F := ∏ β ∈ K.erase α₀, (Polynomial.X - Polynomial.C β)
    have hP_deg : P.natDegree ≤ r := by
      have hdeg := Polynomial.natDegree_prod_of_monic (K.erase α₀)
        (fun β => Polynomial.X - Polynomial.C β) (fun β _ => Polynomial.monic_X_sub_C β)
      simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one] at hdeg
      rw [show P.natDegree = (K.erase α₀).card from hdeg, Finset.card_erase_of_mem hα₀K]
      omega
    have hsum0 : ∑ α : F, μ α * P.eval α = 0 := by
      have hP_exp : ∀ α : F, P.eval α = ∑ j : Fin (r + 1), P.coeff (j : ℕ) * α ^ (j : ℕ) := by
        intro α
        rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP_deg), ← Fin.sum_univ_eq_sum_range]
      calc ∑ α : F, μ α * P.eval α
          = ∑ α : F, ∑ j : Fin (r + 1), P.coeff (j : ℕ) * (μ α * α ^ (j : ℕ)) := by
            refine Finset.sum_congr rfl (fun α _ => ?_)
            rw [hP_exp α, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun j _ => by ring)
        _ = ∑ j : Fin (r + 1), P.coeff (j : ℕ) * ∑ α : F, μ α * α ^ (j : ℕ) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun j _ => by rw [Finset.mul_sum])
        _ = 0 := Finset.sum_eq_zero (fun j _ => by rw [hμ j, mul_zero])
    have hsum_single : ∑ α : F, μ α * P.eval α = μ α₀ * P.eval α₀ := by
      refine Finset.sum_eq_single α₀ (fun α _ hαne => ?_) (fun h => absurd (Finset.mem_univ _) h)
      by_cases hαK : α ∈ K
      · have hmem : α ∈ K.erase α₀ := Finset.mem_erase.mpr ⟨hαne, hαK⟩
        have hPα : P.eval α = 0 := by
          simp only [P, Polynomial.eval_prod]
          exact Finset.prod_eq_zero hmem
            (by simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self])
        rw [hPα, mul_zero]
      · have hμα : μ α = 0 := by
          by_contra hnz
          exact hαK (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩)
        rw [hμα, zero_mul]
    have hPα₀_ne : P.eval α₀ ≠ 0 := by
      simp only [P, Polynomial.eval_prod]
      rw [Finset.prod_ne_zero_iff]
      intro β hβ
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact sub_ne_zero.mpr (Finset.ne_of_mem_erase hβ).symm
    have hμα₀_ne : μ α₀ ≠ 0 := (Finset.mem_filter.mp hα₀K).right
    exact mul_ne_zero hμα₀_ne hPα₀_ne (hsum_single ▸ hsum0)
  -- Pick subset S₀ ⊆ F of card r + 2, split as αstar ∉ R₀ (card r + 1)
  obtain ⟨S₀, _, hS₀_card⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset F)) (by
    rw [Finset.card_univ]; omega : r + 2 ≤ (Finset.univ : Finset F).card)
  obtain ⟨αstar, hαstar⟩ := Finset.card_pos.mp (by omega : 0 < S₀.card)
  let R₀ := S₀.erase αstar
  have hR₀_card : R₀.card = r + 1 := by rw [Finset.card_erase_of_mem hαstar, hS₀_card]; omega
  have hX_interp : ∀ j : Fin (r + 1),
      (Polynomial.X ^ (j : ℕ) : Polynomial F) =
        Lagrange.interpolate R₀ id (fun α => (Polynomial.X ^ (j : ℕ) : Polynomial F).eval α) := by
    intro j
    have hXj_deg : (Polynomial.X ^ (j : ℕ) : Polynomial F).degree < R₀.card := by
      rw [hR₀_card]
      exact lt_of_le_of_lt (Polynomial.degree_X_pow_le _) (WithBot.coe_lt_coe.mpr j.isLt)
    exact Lagrange.eq_interpolate (s := R₀) (v := id) (Set.injOn_id _) hXj_deg
  -- Construct u : Fin (r + 1) → Ω → F via Lagrange basis coefficients on R₀
  let w_u : Fin (r + 1) → F → F := fun s α =>
    if α ∈ R₀ then (Lagrange.basis R₀ id α).coeff (s : ℕ) else 0
  have hw_orth : ∀ s j : Fin (r + 1),
      ∑ α : F, w_u s α * α ^ (j : ℕ) = if s = j then 1 else 0 := by
    intro s j
    have hcoeff := congr_arg (fun Q : Polynomial F => Q.coeff (s : ℕ)) (hX_interp j)
    rw [Polynomial.coeff_X_pow, Lagrange.interpolate_apply, poly_finset_sum_coeff] at hcoeff
    have hLHS_eq : ∑ α : F, w_u s α * α ^ (j : ℕ) =
        ∑ α ∈ R₀, (Polynomial.C (α ^ (j : ℕ)) * Lagrange.basis R₀ id α).coeff (s : ℕ) := by
      rw [← Finset.sum_subset (Finset.subset_univ R₀)]
      · refine Finset.sum_congr rfl (fun α hα => ?_)
        rw [Polynomial.coeff_C_mul]
        simp only [w_u, ite_eq_left hα, mul_comm]
      · intro α _ hα
        simp only [w_u, ite_eq_right hα, zero_mul]
    rw [hLHS_eq]
    have hsimp_rhs : (∑ α ∈ R₀, (Polynomial.C ((Polynomial.X ^ (j : ℕ) : Polynomial F).eval α) *
        Lagrange.basis R₀ id α).coeff (s : ℕ)) =
        ∑ α ∈ R₀, (Polynomial.C (α ^ (j : ℕ)) * Lagrange.basis R₀ id α).coeff (s : ℕ) := by
      refine Finset.sum_congr rfl (fun α _ => ?_)
      simp only [Polynomial.eval_pow, Polynomial.eval_X]
    rw [← hsimp_rhs, ← hcoeff]
    by_cases hsj : s = j
    · subst hsj; rw [ite_eq_left rfl, ite_eq_left rfl]
    · have hne : (s : ℕ) ≠ (j : ℕ) := Fin.val_ne_of_ne hsj
      rw [ite_eq_right hne, ite_eq_right hsj]
  let u : Fin (r + 1) → Ω → F := fun s => Φ (w_u s)
  refine ⟨Ω, inferInstance, inferInstance, C, u, hΩ_pos, ?_, ?_, ?_, ?_⟩
  · -- (1) Minimum distance lower bound
    intro c hcC hcne
    rcases hcC with ⟨μ, hμ, rfl⟩
    have hμne : μ ≠ 0 := fun h0 => hcne (by rw [h0, map_zero])
    have hK_ge : r + 2 ≤ (Finset.univ.filter (fun α : F => μ α ≠ 0)).card :=
      hRSperp_supp μ hμ hμne
    have hwt := hΦ_weight μ
    dsimp only at hwt
    set K := Finset.univ.filter (fun α : F => μ α ≠ 0)
    rw [hwt, hratio_id K.card (Finset.card_le_univ K)]
    exact hratio_mono hK_ge
  · -- (2) Attainment of exact minimum distance by μ₀ supported on S₀ (card r + 2)
    let μ₀ : F → F := fun α =>
      if α = αstar then -1
      else if α ∈ R₀ then (Lagrange.basis R₀ id α).eval αstar
      else 0
    have hμ₀_mem : μ₀ ∈ RSperp := by
      intro j
      have hev := congr_arg (fun Q : Polynomial F => Q.eval αstar) (hX_interp j)
      rw [Polynomial.eval_pow, Polynomial.eval_X, Lagrange.interpolate_apply,
        poly_eval_finset_sum] at hev
      have hsum_eq : ∑ α : F, μ₀ α * α ^ (j : ℕ) =
          -(αstar ^ (j : ℕ)) +
            ∑ α ∈ R₀, (Lagrange.basis R₀ id α).eval αstar * α ^ (j : ℕ) := by
        rw [← Finset.sum_subset (Finset.subset_univ S₀)]
        · rw [← Finset.add_sum_erase _ _ hαstar]
          rw [show μ₀ αstar = -1 from ite_eq_left rfl, neg_one_mul]
          congr 1
          refine Finset.sum_congr rfl (fun α hα => ?_)
          have hne : α ≠ αstar := Finset.ne_of_mem_erase hα
          have hmem : α ∈ R₀ := hα
          simp only [μ₀, ite_eq_right hne, ite_eq_left hmem]
        · intro α _ hαS
          have hne : α ≠ αstar := fun h => hαS (h ▸ hαstar)
          have hnotR : α ∉ R₀ := fun h => hαS (Finset.mem_of_mem_erase h)
          simp only [μ₀, ite_eq_right hne, ite_eq_right hnotR, zero_mul]
      rw [hsum_eq]
      have hRsum : ∑ α ∈ R₀, (Lagrange.basis R₀ id α).eval αstar * α ^ (j : ℕ) =
          αstar ^ (j : ℕ) := by
        rw [hev]
        refine Finset.sum_congr rfl (fun α _ => ?_)
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
          mul_comm]
      rw [hRsum, neg_add_cancel]
    have hμ₀_supp : Finset.univ.filter (fun α : F => μ₀ α ≠ 0) = S₀ := by
      ext α
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, μ₀]
      by_cases h1 : α = αstar
      · subst h1
        rw [ite_eq_left rfl]
        exact iff_of_true (neg_ne_zero.mpr one_ne_zero) hαstar
      · by_cases h2 : α ∈ R₀
        · rw [ite_eq_right h1, ite_eq_left h2]
          refine iff_of_true ?_ (Finset.mem_of_mem_erase h2)
          simp only [Lagrange.basis, Lagrange.basisDivisor, Polynomial.eval_prod]
          rw [Finset.prod_ne_zero_iff]
          intro β hβ
          have hβα : β ≠ α := Finset.ne_of_mem_erase hβ
          have hβR : β ∈ R₀ := Finset.mem_of_mem_erase hβ
          have hβne_star : αstar ≠ β := fun h => by
            subst h; exact Finset.notMem_erase αstar S₀ hβR
          simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
            Polynomial.eval_X, id_eq]
          exact mul_ne_zero (inv_ne_zero (sub_ne_zero.mpr hβα.symm)) (sub_ne_zero.mpr hβne_star)
        · have hnotS : α ∉ S₀ := fun hS => h2 (Finset.mem_erase.mpr ⟨h1, hS⟩)
          rw [ite_eq_right h1, ite_eq_right h2]
          exact iff_of_false (not_not.mpr rfl) hnotS
    have hwt0 := hΦ_weight μ₀
    dsimp only at hwt0
    rw [hμ₀_supp, hS₀_card] at hwt0
    have hΦμ₀_ne : Φ μ₀ ≠ 0 := by
      intro h0
      rw [h0, hammingDist_self] at hwt0
      have hlt_ch : Nat.choose (q - (r + 2)) t < Nat.choose q t := by
        have hpos : 0 < Nat.choose (q - 1) (t - 1) := Nat.choose_pos (by omega)
        have hstep1 : Nat.choose (q - 1) t < Nat.choose q t := by omega
        exact lt_of_le_of_lt (Nat.choose_le_choose t (by omega)) hstep1
      have hpos_prod :
          0 < (Nat.choose q t - Nat.choose (q - (r + 2)) t) * ((q - 1) * q ^ (t - 1)) :=
        mul_pos (Nat.sub_pos_of_lt hlt_ch) (mul_pos (by omega) (pow_pos (by omega) _))
      omega
    refine ⟨Φ μ₀, Submodule.mem_map_of_mem hμ₀_mem, hΦμ₀_ne, ?_⟩
    rw [hwt0, hratio_id (r + 2) (by omega)]
  · -- (3) 100% curve proximity across all β ∈ F
    intro β
    let δ_β : F → F := fun α => if α = β then 1 else 0
    let μ_β : F → F := fun α => (∑ s : Fin (r + 1), β ^ (s : ℕ) * w_u s α) - δ_β α
    have hμ_β_mem : μ_β ∈ RSperp := by
      intro j
      simp only [μ_β, sub_mul, Finset.sum_sub_distrib]
      have h1 :
          ∑ α : F, (∑ s : Fin (r + 1), β ^ (s : ℕ) * w_u s α) * α ^ (j : ℕ) = β ^ (j : ℕ) := by
        calc ∑ α : F, (∑ s : Fin (r + 1), β ^ (s : ℕ) * w_u s α) * α ^ (j : ℕ)
            = ∑ α : F, ∑ s : Fin (r + 1), β ^ (s : ℕ) * (w_u s α * α ^ (j : ℕ)) := by
              refine Finset.sum_congr rfl (fun α _ => ?_)
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl (fun s _ => by ring)
          _ = ∑ s : Fin (r + 1), β ^ (s : ℕ) * ∑ α : F, w_u s α * α ^ (j : ℕ) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl (fun s _ => by rw [Finset.mul_sum])
          _ = ∑ s : Fin (r + 1), β ^ (s : ℕ) * (if s = j then 1 else 0) :=
              Finset.sum_congr rfl (fun s _ => by rw [hw_orth s j])
          _ = β ^ (j : ℕ) := by
              simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
                ↓reduceIte]
      have h2 : ∑ α : F, δ_β α * α ^ (j : ℕ) = β ^ (j : ℕ) := by
        simp only [δ_β, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte]
      rw [h1, h2, sub_self]
    refine ⟨Φ μ_β, Submodule.mem_map_of_mem hμ_β_mem, ?_⟩
    have hdiff_eq : curveEval u β - Φ μ_β = Φ δ_β := by
      have hcurve_eq : curveEval u β = Φ (fun α => ∑ s : Fin (r + 1), β ^ (s : ℕ) * w_u s α) := by
        ext ⟨T, v⟩
        simp only [curveEval, u, Φ, LinearMap.coe_mk, AddHom.coe_mk]
        calc ∑ s : Fin (r + 1), β ^ (s : ℕ) * ∑ x : {x : F // x ∈ T.val}, w_u s x.val * v x
            = ∑ s : Fin (r + 1), ∑ x : {x : F // x ∈ T.val},
                (β ^ (s : ℕ) * w_u s x.val) * v x := by
              refine Finset.sum_congr rfl (fun s _ => ?_)
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun x _ => by ring)
          _ = ∑ x : {x : F // x ∈ T.val},
                (∑ s : Fin (r + 1), β ^ (s : ℕ) * w_u s x.val) * v x := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl (fun x _ => by rw [Finset.sum_mul])
      rw [hcurve_eq, ← map_sub]
      congr 1
      ext α
      simp only [Pi.sub_apply, μ_β, sub_sub_cancel]
    have hhd : hammingDist (curveEval u β) (Φ μ_β) = hammingDist (Φ δ_β) 0 := by
      rw [← hdiff_eq]
      simp only [hammingDist, Pi.sub_apply, Pi.zero_apply, ne_eq, sub_eq_zero]
    rw [hhd, hΦ_weight δ_β]
    have hsupp_δ : Finset.univ.filter (fun α : F => δ_β α ≠ 0) = {β} := by
      ext α
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, δ_β]
      by_cases h : α = β
      · subst h; rw [ite_eq_left rfl]; exact iff_of_true one_ne_zero rfl
      · rw [ite_eq_right h]; exact iff_of_false (not_not.mpr rfl) h
    rw [hsupp_δ, Finset.card_singleton, hratio_id 1 (by omega)]
    have hch_id : (1 - (Nat.choose (q - 1) t : ℝ) / (Nat.choose q t : ℝ)) = (t : ℝ) / (q : ℝ) := by
      have hnat : q * Nat.choose (q - 1) t = (q - t) * Nat.choose q t := by
        have habs := Nat.add_one_mul_choose_eq (q - 1) (t - 1)
        have hq' : (q - 1) + 1 = q := by omega
        have ht' : (t - 1) + 1 = t := by omega
        rw [hq', ht'] at habs
        have h3 : q * Nat.choose q t =
            q * Nat.choose (q - 1) (t - 1) + q * Nat.choose (q - 1) t := by
          rw [← mul_add, ← hpascal]
        have h4 : (q - t) * Nat.choose q t + t * Nat.choose q t = q * Nat.choose q t := by
          rw [← add_mul, Nat.sub_add_cancel ht_le_q]
        nlinarith
      have hreal : (q : ℝ) * (Nat.choose (q - 1) t : ℝ) =
          ((q : ℝ) - (t : ℝ)) * (Nat.choose q t : ℝ) := by
        have hsub : ((q - t : ℕ) : ℝ) = (q : ℝ) - (t : ℝ) := Nat.cast_sub ht_le_q
        rw [← hsub]; exact_mod_cast hnat
      field_simp [hq_pos.ne', hchoose_pos.ne']
      linarith
    rw [hch_id]
  · -- (4) Maximal correlated-distance lower bound
    intro v hvC
    have hex_μ : ∀ s : Fin (r + 1), ∃ μ ∈ RSperp, Φ μ = v s := hvC
    choose μ_v hμ_v_mem hμ_v_eq using hex_μ
    let w_tilde : Fin (r + 1) → F → F := fun s α => w_u s α - μ_v s α
    have hdiff_s : ∀ s : Fin (r + 1), u s - v s = Φ (w_tilde s) := fun s => by
      rw [← hμ_v_eq s, ← map_sub]; rfl
    have hwt_orth : ∀ s j : Fin (r + 1),
        ∑ α : F, w_tilde s α * α ^ (j : ℕ) = if s = j then 1 else 0 := by
      intro s j
      simp only [w_tilde, sub_mul, Finset.sum_sub_distrib, hw_orth s j, hμ_v_mem s j, sub_zero]
    let K := Finset.univ.filter (fun α : F => ∃ s : Fin (r + 1), w_tilde s α ≠ 0)
    have hK_ge : r + 1 ≤ K.card := by
      by_contra hlt
      push Not at hlt
      let P : Polynomial F := ∏ α ∈ K, (Polynomial.X - Polynomial.C α)
      have hP_monic : P.Monic :=
        Polynomial.monic_prod_of_monic _ _ (fun α _ => Polynomial.monic_X_sub_C α)
      have hP_deg : P.natDegree = K.card := by
        rw [Polynomial.natDegree_prod_of_monic _ _ (fun α _ => Polynomial.monic_X_sub_C α)]
        simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
      have hP_coeff0 : ∀ s : Fin (r + 1), P.coeff (s : ℕ) = 0 := by
        intro s
        have hP_exp : ∀ α : F, P.eval α = ∑ j : Fin (r + 1), P.coeff (j : ℕ) * α ^ (j : ℕ) := by
          intro α
          rw [Polynomial.eval_eq_sum_range' (by omega : P.natDegree < r + 1),
            ← Fin.sum_univ_eq_sum_range]
        have hLHS : ∑ α : F, w_tilde s α * P.eval α = 0 := by
          refine Finset.sum_eq_zero (fun α _ => ?_)
          by_cases hαK : α ∈ K
          · have hPα : P.eval α = 0 := by
              simp only [P, Polynomial.eval_prod]
              exact Finset.prod_eq_zero hαK
                (by simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self])
            rw [hPα, mul_zero]
          · have hws0 : w_tilde s α = 0 := by
              by_contra hne
              exact hαK (Finset.mem_filter.mpr ⟨Finset.mem_univ _, s, hne⟩)
            rw [hws0, zero_mul]
        have hRHS : ∑ α : F, w_tilde s α * P.eval α = P.coeff (s : ℕ) := by
          calc ∑ α : F, w_tilde s α * P.eval α
              = ∑ α : F, ∑ j : Fin (r + 1), P.coeff (j : ℕ) * (w_tilde s α * α ^ (j : ℕ)) := by
                refine Finset.sum_congr rfl (fun α _ => ?_)
                rw [hP_exp α, Finset.mul_sum]
                refine Finset.sum_congr rfl (fun j _ => by ring)
            _ = ∑ j : Fin (r + 1), P.coeff (j : ℕ) * ∑ α : F, w_tilde s α * α ^ (j : ℕ) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl (fun j _ => by rw [Finset.mul_sum])
            _ = ∑ j : Fin (r + 1), P.coeff (j : ℕ) * (if s = j then 1 else 0) :=
                Finset.sum_congr rfl (fun j _ => by rw [hwt_orth s j])
            _ = P.coeff (s : ℕ) := by
                simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
                  ↓reduceIte]
        exact hRHS.symm.trans hLHS
      have hlead : P.coeff P.natDegree = 1 := hP_monic.coeff_natDegree
      have hzero : P.coeff P.natDegree = 0 := hP_coeff0 ⟨P.natDegree, by omega⟩
      exact one_ne_zero (hlead.symm.trans hzero)
    let HitT := (Finset.univ : Finset TSet).filter (fun T => ¬ Disjoint T.val K)
    have hdis_lb_nat : (Nat.choose q t - Nat.choose (q - K.card) t) * ((q - 1) * q ^ (t - 1)) ≤
        (Finset.univ.filter (fun p : Ω => ∃ s : Fin (r + 1), u s p ≠ v s p)).card := by
      rw [hcard_sigma (fun p : Ω => ∃ s : Fin (r + 1), u s p ≠ v s p)]
      calc (Nat.choose q t - Nat.choose (q - K.card) t) * ((q - 1) * q ^ (t - 1))
          = HitT.card * ((q - 1) * q ^ (t - 1)) := by rw [hHit_card K]
        _ = ∑ _T ∈ HitT, ((q - 1) * q ^ (t - 1)) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ T ∈ HitT, (Finset.univ.filter (fun val : {x : F // x ∈ T.val} → F =>
              ∃ s : Fin (r + 1), u s ⟨T, val⟩ ≠ v s ⟨T, val⟩)).card := by
            refine Finset.sum_le_sum (fun T hT => ?_)
            have hnd : ¬ Disjoint T.val K := (Finset.mem_filter.mp hT).right
            rw [Finset.not_disjoint_iff] at hnd
            rcases hnd with ⟨α₀, hα₀T, hα₀K⟩
            rcases (Finset.mem_filter.mp hα₀K).right with ⟨s₀, hs₀⟩
            have hc := card_linear_form_ne_zero (fun x : {x : F // x ∈ T.val} => w_tilde s₀ x.val)
              ⟨α₀, hα₀T⟩ hs₀
            rw [Fintype.card_coe, T.property] at hc
            rw [← hc]
            refine Finset.card_le_card (fun val hval => ?_)
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hval ⊢
            refine ⟨s₀, ?_⟩
            intro heq
            have h0 : (u s₀ - v s₀) ⟨T, val⟩ = 0 := sub_eq_zero.mpr heq
            rw [hdiff_s s₀] at h0
            exact hval h0
        _ ≤ ∑ T : TSet, (Finset.univ.filter (fun val : {x : F // x ∈ T.val} → F =>
              ∃ s : Fin (r + 1), u s ⟨T, val⟩ ≠ v s ⟨T, val⟩)).card :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    have hstep1 :
        (1 - 1 / (q : ℝ)) * (1 - (Nat.choose (q - K.card) t : ℝ) / (Nat.choose q t : ℝ)) ≤
          ((Finset.univ.filter (fun p : Ω => ∃ s : Fin (r + 1), u s p ≠ v s p)).card : ℝ) /
            (Fintype.card Ω : ℝ) := by
      rw [← hratio_id K.card (Finset.card_le_univ K)]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hdis_lb_nat) hΩ_real_pos.le
    exact le_trans (hratio_mono hK_ge) hstep1

end Cslib.Code.LinearCodeIOPP
