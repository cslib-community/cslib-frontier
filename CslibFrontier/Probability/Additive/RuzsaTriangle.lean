/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Probability.MutualInformation
public import Mathlib.Algebra.Group.Subgroup.Defs
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.PMF.Map
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Entropic Ruzsa Distance and the Entropic Ruzsa Triangle Inequality

Formalizes the finite-group entropic Ruzsa distance `d[X; Y] = H(X - Y) - (H(X) + H(Y)) / 2`
(in bits, `Real.logb 2`) for independent random variables over any finite additive group `G`,
its conditional and shared-condition extensions, and the **entropic Ruzsa triangle inequality**
`d[X; Z] ≤ d[X; Y] + d[Y; Z]` ([Tao2010]; [GowersGreenMannersTao2025];
[CoverThomas2006]).

## Main definitions

* `Cslib.Probability.RuzsaTriangle.indepProd`: independent product law on `α × β`.
* `Cslib.Probability.RuzsaTriangle.ruzsaDist`: entropic Ruzsa distance `d[X; Y]`.
* `Cslib.Probability.RuzsaTriangle.condRuzsaDist`: independent-conditioning Ruzsa distance
  `d[X | U; Y | V]`.
* `Cslib.Probability.RuzsaTriangle.sameCondRuzsaDist`: shared-condition Ruzsa distance
  `𝔼_{a}[d[X|_{U=a}; Y|_{U=a}]]`.

## Main results

* `Cslib.Probability.RuzsaTriangle.ruzsaDist_symm`: symmetry `d[X; Y] = d[Y; X]`.
* `Cslib.Probability.RuzsaTriangle.entropy_le_entropy_sub_left`,
  `Cslib.Probability.RuzsaTriangle.entropy_le_entropy_sub_right`,
  `Cslib.Probability.RuzsaTriangle.ruzsaDist_nonneg`,
  `Cslib.Probability.RuzsaTriangle.abs_entropy_sub_le_two_mul_ruzsaDist`: basic
  nonnegativity and entropy comparison bounds.
* `Cslib.Probability.RuzsaTriangle.ruzsaDist_pure_left`,
  `Cslib.Probability.RuzsaTriangle.ruzsaDist_pure_right`,
  `Cslib.Probability.RuzsaTriangle.ruzsaDist_pure_pure`,
  `Cslib.Probability.RuzsaTriangle.ruzsaDist_uniformOfFintype_right`,
  `Cslib.Probability.RuzsaTriangle.ruzsaDist_uniformOfFinset_subgroup`,
  `Cslib.Probability.RuzsaTriangle.ruzsaDist_bitString_add_eq`: exact evaluations on point
  masses, uniform laws, finite subgroups, and `𝔽₂ⁿ` (`BitString n`).
* `Cslib.Probability.RuzsaTriangle.entropy_sub_add_entropy_le`,
  `Cslib.Probability.RuzsaTriangle.ruzsaDist_triangle`: the **entropic Ruzsa triangle
  inequality** `d[X; Z] ≤ d[X; Y] + d[Y; Z]` over any finite additive group
  `[AddGroup G] [Finite G]` ([Tao2010]; [GowersGreenMannersTao2025]).
* `Cslib.Probability.RuzsaTriangle.condRuzsaDist_eq_sum`,
  `Cslib.Probability.RuzsaTriangle.condRuzsaDist_symm`,
  `Cslib.Probability.RuzsaTriangle.condRuzsaDist_nonneg`,
  `Cslib.Probability.RuzsaTriangle.condRuzsaDist_triangle`,
  `Cslib.Probability.RuzsaTriangle.condRuzsaDist_le_ruzsaDist_add_half_mutualInfo`:
  conditional Ruzsa distance properties and triangle inequality.
* `Cslib.Probability.RuzsaTriangle.sameCondRuzsaDist_symm`,
  `Cslib.Probability.RuzsaTriangle.sameCondRuzsaDist_nonneg`,
  `Cslib.Probability.RuzsaTriangle.sameCondRuzsaDist_triangle`: shared-condition metric
  laws.

## References

* [T. M. Cover and J. A. Thomas, *Elements of Information Theory*][CoverThomas2006]
* [W. T. Gowers, B. Green, F. Manners, and T. Tao, *On a conjecture of
  Marton*][GowersGreenMannersTao2025]
* [T. Tao, *Sumset and inverse sumset theory for Shannon entropy*][Tao2010]
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

namespace Cslib.Probability.RuzsaTriangle

open Finset Cslib Cslib.BitString
open Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators ENNReal

section CoreDefs

/-- Independent product distribution `p ⊗ q` on `α × β`. -/
@[expose] noncomputable def indepProd {α β : Type*} (p : PMF α) (q : PMF β) : PMF (α × β) :=
  p.bind fun a => q.map (a, ·)

/-- Point-mass evaluation of `indepProd p q`. -/
@[simp] theorem indepProd_apply {α β : Type*} (p : PMF α) (q : PMF β) (ab : α × β) :
    indepProd p q ab = p ab.1 * q ab.2 :=
  bind_map_prodMk_apply p (fun _ => q) ab

/-- Swapping the coordinates of `indepProd p q` yields `indepProd q p`. -/
theorem indepProd_swap {α β : Type*} (p : PMF α) (q : PMF β) :
    (indepProd p q).map Prod.swap = indepProd q p := by
  ext ⟨b, a⟩
  have h := map_apply_of_injective (indepProd p q) Prod.swap_injective (a, b)
  simpa only [Prod.swap, indepProd_apply, mul_comm] using h

/-- First marginal of `indepProd p q`. -/
@[simp] theorem map_fst_indepProd {α β : Type*} (p : PMF α) (q : PMF β) :
    (indepProd p q).map Prod.fst = p :=
  map_fst_bind_pair p (fun _ => q)

/-- Second marginal of `indepProd p q`. -/
@[simp] theorem map_snd_indepProd {α β : Type*} (p : PMF α) (q : PMF β) :
    (indepProd p q).map Prod.snd = q := by
  have hcomp : (Prod.snd : α × β → β) = Prod.fst ∘ Prod.swap := rfl
  rw [hcomp, ← PMF.map_comp, indepProd_swap, map_fst_indepProd]

/-- Entropic Ruzsa distance between two independent finite group-valued distributions:
`d[X; Y] = H(X - Y) - (H(X) + H(Y)) / 2` in bits. -/
@[expose] noncomputable def ruzsaDist {G : Type*} [Sub G] [Finite G] (p q : PMF G) : ℝ :=
  entropy ((indepProd p q).map fun xy => xy.1 - xy.2) - (entropy p + entropy q) / 2

/-- Independent-conditioning entropic Ruzsa distance `d[X | U; Y | V]` between two finite joint
distributions `j₁ : PMF (α × G)` and `j₂ : PMF (β × G)` sampled independently. -/
@[expose] noncomputable def condRuzsaDist {α β G : Type*} [Finite α] [Finite β]
    [Sub G] [Finite G] (j₁ : PMF (α × G)) (j₂ : PMF (β × G)) : ℝ :=
  conditionalEntropy
      ((indepProd j₁ j₂).map fun ((u, x), (v, y)) => ((u, v), x - y)) -
    (conditionalEntropy j₁ + conditionalEntropy j₂) / 2

/-- Shared-condition entropic Ruzsa distance `𝔼_{a}[d[X|_{U=a}; Y|_{U=a}]]` for two joint laws
`j₁ j₂ : PMF (α × G)` sharing their first marginal. -/
@[expose] noncomputable def sameCondRuzsaDist {α G : Type*} [Fintype α] [Sub G] [Finite G]
    (j₁ j₂ : PMF (α × G)) : ℝ :=
  ∑ a : α, ((j₁.map Prod.fst) a).toReal * ruzsaDist (conditionalSnd j₁ a) (conditionalSnd j₂ a)

end CoreDefs

section BasicRuzsa

variable {G : Type*} [AddGroup G] [Finite G]

/-- Symmetry of the entropic Ruzsa distance over any finite additive group:
`d[X; Y] = d[Y; X]`. -/
theorem ruzsaDist_symm (p q : PMF G) : ruzsaDist p q = ruzsaDist q p := by
  have hsub : entropy ((indepProd p q).map fun xy => xy.1 - xy.2) =
      entropy ((indepProd q p).map fun yx => yx.1 - yx.2) := by
    rw [← entropy_map_of_injective ((indepProd p q).map fun xy => xy.1 - xy.2) neg_injective,
      PMF.map_comp, ← indepProd_swap q p, PMF.map_comp]
    congr 2
    ext ⟨y, x⟩
    dsimp only [Function.comp_apply, Prod.swap]
    rw [neg_sub]
  rw [ruzsaDist, ruzsaDist, hsub, add_comm (entropy p) (entropy q)]

/-- Lower bound `H(X) ≤ H(X - Y)` for independent group-valued random variables. -/
theorem entropy_le_entropy_sub_left (p q : PMF G) :
    entropy p ≤ entropy ((indepProd p q).map fun xy => xy.1 - xy.2) := by
  have h1 : entropy p + entropy q = entropy (indepProd p q) := (entropy_prod p q).symm
  have h2 : entropy (indepProd p q) =
      entropy ((indepProd p q).map fun xy => (xy.2, xy.1 - xy.2)) := by
    refine (entropy_map_of_injective (indepProd p q) (f := fun xy => (xy.2, xy.1 - xy.2)) ?_).symm
    intro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl, hsub⟩
    exact Prod.ext (sub_left_inj.mp hsub) rfl
  have h3 := entropy_le_entropy_map_fst_add_entropy_map_snd
    ((indepProd p q).map fun xy => (xy.2, xy.1 - xy.2))
  simp only [PMF.map_comp, Function.comp_def, map_snd_indepProd] at h3
  linarith

/-- Lower bound `H(Y) ≤ H(X - Y)` for independent group-valued random variables. -/
theorem entropy_le_entropy_sub_right (p q : PMF G) :
    entropy q ≤ entropy ((indepProd p q).map fun xy => xy.1 - xy.2) := by
  have hsym : entropy ((indepProd p q).map fun xy => xy.1 - xy.2) =
      entropy ((indepProd q p).map fun yx => yx.1 - yx.2) := by
    have hr := ruzsaDist_symm p q
    simp only [ruzsaDist] at hr
    linarith
  rw [hsym]
  exact entropy_le_entropy_sub_left q p

/-- Nonnegativity of the entropic Ruzsa distance: `0 ≤ d[X; Y]`. -/
theorem ruzsaDist_nonneg (p q : PMF G) : 0 ≤ ruzsaDist p q := by
  rw [ruzsaDist]
  linarith [entropy_le_entropy_sub_left p q, entropy_le_entropy_sub_right p q]

/-- Entropy difference bound: `|H(X) - H(Y)| ≤ 2 * d[X; Y]`. -/
theorem abs_entropy_sub_le_two_mul_ruzsaDist (p q : PMF G) :
    |entropy p - entropy q| ≤ 2 * ruzsaDist p q := by
  rw [ruzsaDist, abs_le]
  constructor <;> linarith [entropy_le_entropy_sub_left p q, entropy_le_entropy_sub_right p q]

/-- Point-mass Ruzsa distance on the left: `d[g; Y] = H(Y) / 2`. -/
@[simp] theorem ruzsaDist_pure_left (g : G) (q : PMF G) :
    ruzsaDist (PMF.pure g) q = entropy q / 2 := by
  have hmap : (indepProd (PMF.pure g) q).map (fun xy => xy.1 - xy.2) = q.map (g - ·) := by
    simp only [indepProd, PMF.pure_bind, PMF.map_comp]
    rfl
  rw [ruzsaDist, hmap, entropy_pure, zero_add,
    entropy_map_of_injective q (fun y₁ y₂ h => sub_right_inj.mp h)]
  ring

/-- Point-mass Ruzsa distance on the right: `d[X; g] = H(X) / 2`. -/
@[simp] theorem ruzsaDist_pure_right (p : PMF G) (g : G) :
    ruzsaDist p (PMF.pure g) = entropy p / 2 := by
  rw [ruzsaDist_symm, ruzsaDist_pure_left]

/-- Ruzsa distance between two point masses is zero. -/
theorem ruzsaDist_pure_pure (a b : G) :
    ruzsaDist (PMF.pure a) (PMF.pure b) = 0 := by
  simp only [ruzsaDist_pure_left, entropy_pure, zero_div]

/-- In a Boolean-ring vector space (`BitString n`), subtraction equals coordinatewise XOR `+`. -/
theorem ruzsaDist_bitString_add_eq {n : ℕ} (p q : PMF (BitString n)) :
    ruzsaDist p q =
      entropy ((indepProd p q).map fun xy => xy.1 + xy.2) - (entropy p + entropy q) / 2 := by
  have hsub : (fun xy : BitString n × BitString n => xy.1 - xy.2) =
      fun xy => xy.1 + xy.2 := by
    funext ⟨x, y⟩
    funext i
    simp only [Pi.sub_apply, Pi.add_apply]
    cases x i <;> cases y i <;> rfl
  rw [ruzsaDist, hsub]

/-- Ruzsa distance to the full uniform distribution on a nonempty finite additive group equals
`(log₂ |G| - H(X)) / 2`. -/
theorem ruzsaDist_uniformOfFintype_right [Fintype G] [Nonempty G] (p : PMF G) :
    ruzsaDist p (PMF.uniformOfFintype G) = (Real.logb 2 (Fintype.card G) - entropy p) / 2 := by
  have hconv : (indepProd p (PMF.uniformOfFintype G)).map (fun xy => xy.1 - xy.2) =
      PMF.uniformOfFintype G := by
    classical
    ext z
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
    have hrow : ∀ x : G,
        (∑ y : G, if z = x - y then indepProd p (PMF.uniformOfFintype G) (x, y) else 0) =
          p x * (Fintype.card G : ℝ≥0∞)⁻¹ := by
      intro x
      have hxz : x - (-z + x) = z := by
        rw [sub_eq_add_neg, neg_add_rev, neg_neg, add_neg_cancel_left]
      rw [Finset.sum_eq_single (-z + x)]
      · simp only [hxz, ↓reduceIte, indepProd_apply, PMF.uniformOfFintype_apply]
      · intro y _ hy
        rw [ite_eq_right]
        intro hzx
        exact False.elim (hy (by rw [eq_add_of_sub_eq hzx.symm, neg_add_cancel_left]))
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))
    rw [Finset.sum_congr rfl fun x _ => hrow x, ← Finset.sum_mul]
    have hsum : ∑ x : G, p x = 1 := by simpa only [tsum_fintype] using p.tsum_coe
    rw [hsum, one_mul, PMF.uniformOfFintype_apply]
  rw [ruzsaDist, hconv, entropy_uniform]
  ring

/-- Uniform distribution on any finite subgroup has self-Ruzsa distance `0`. -/
theorem ruzsaDist_uniformOfFinset_subgroup (H : AddSubgroup G)
    (s : Finset G) (hs : (s : Set G) = (H : Set G)) (hne : s.Nonempty) :
    ruzsaDist (PMF.uniformOfFinset s hne) (PMF.uniformOfFinset s hne) = 0 := by
  classical
  have hmem_iff : ∀ g : G, g ∈ s ↔ g ∈ H := fun g => by
    rw [← Finset.mem_coe, hs, SetLike.mem_coe]
  have hconv : (indepProd (PMF.uniformOfFinset s hne) (PMF.uniformOfFinset s hne)).map
      (fun xy => xy.1 - xy.2) = PMF.uniformOfFinset s hne := by
    let := Fintype.ofFinite G
    ext z
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
    by_cases hz : z ∈ s
    · have hzH : z ∈ H := (hmem_iff z).mp hz
      have hrow : ∀ x : G,
          (∑ y : G, if z = x - y then
              indepProd (PMF.uniformOfFinset s hne) (PMF.uniformOfFinset s hne) (x, y) else 0) =
            if x ∈ s then (s.card : ℝ≥0∞)⁻¹ * (s.card : ℝ≥0∞)⁻¹ else 0 := by
        intro x
        have hxz_eq : x - (-z + x) = z := by
          rw [sub_eq_add_neg, neg_add_rev, neg_neg, add_neg_cancel_left]
        rw [Finset.sum_eq_single (-z + x)]
        · by_cases hx : x ∈ s
          · have hxz : -z + x ∈ s :=
              (hmem_iff _).mpr (H.add_mem (H.neg_mem hzH) ((hmem_iff x).mp hx))
            simp only [hxz_eq, ↓reduceIte, indepProd_apply, PMF.uniformOfFinset_apply, hx, hxz]
          · simp only [hxz_eq, ↓reduceIte, indepProd_apply, PMF.uniformOfFinset_apply, hx, zero_mul]
        · intro y _ hy
          rw [ite_eq_right]
          intro hzx
          exact False.elim (hy (by rw [eq_add_of_sub_eq hzx.symm, neg_add_cancel_left]))
        · intro hmem
          exact False.elim (hmem (Finset.mem_univ _))
      rw [Finset.sum_congr rfl fun x _ => hrow x]
      simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
        ← mul_assoc]
      rw [ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hne.card_ne_zero) (ENNReal.natCast_ne_top _),
        one_mul, PMF.uniformOfFinset_apply, ite_eq_left hz]
    · have hzH : z ∉ H := fun h => hz ((hmem_iff z).mpr h)
      have hzero : ∀ x y : G, (if z = x - y then
          indepProd (PMF.uniformOfFinset s hne) (PMF.uniformOfFinset s hne) (x, y) else 0) = 0 := by
        intro x y
        split_ifs with hzx
        · simp only [indepProd_apply, PMF.uniformOfFinset_apply]
          by_cases hx : x ∈ s
          · have hy : y ∉ s := fun hy =>
              hzH (hzx ▸ H.sub_mem ((hmem_iff x).mp hx) ((hmem_iff y).mp hy))
            simp only [hy, ↓reduceIte, mul_zero]
          · simp only [hx, ↓reduceIte, zero_mul]
        · rfl
      rw [Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hzero x y]
      simp only [Finset.sum_const_zero, PMF.uniformOfFinset_apply, ite_eq_right hz]
  rw [ruzsaDist, hconv]
  ring

end BasicRuzsa

section TriangleInequality

variable {G : Type*} [AddGroup G] [Finite G]

omit [AddGroup G] [Finite G] in
private theorem indepProd_assoc_marginals (p q r : PMF G) :
    (indepProd p (indepProd q r)).map (fun t => (t.1, t.2.2)) = indepProd p r ∧
      (indepProd p (indepProd q r)).map (fun t => (t.1, t.2.1)) = indepProd p q ∧
      (indepProd p (indepProd q r)).map (fun t => (t.2.1, t.2.2)) = indepProd q r := by
  refine ⟨?_, ?_, map_snd_indepProd p (indepProd q r)⟩
  · simp only [indepProd, PMF.map_bind, PMF.map_comp, Function.comp_def]
    exact congrArg p.bind (funext fun a => PMF.bind_const q (r.map (a, ·)))
  · simp only [indepProd, PMF.map_bind, PMF.map_comp, Function.comp_def]
    refine congrArg p.bind (funext fun a => ?_)
    change (q.bind fun b => r.map (Function.const G (a, b))) = q.map (a, ·)
    simp only [PMF.map_const]
    rfl

/-- Submodularity entropy inequality for independent random variables `X ~ p, Y ~ q, Z ~ r`
over any finite additive group: `H(X - Z) + H(Y) ≤ H(X - Y) + H(Y - Z)`. -/
theorem entropy_sub_add_entropy_le (p q r : PMF G) :
    entropy ((indepProd p r).map fun xz => xz.1 - xz.2) + entropy q ≤
      entropy ((indepProd p q).map fun xy => xy.1 - xy.2) +
        entropy ((indepProd q r).map fun yz => yz.1 - yz.2) := by
  let ν : PMF (G × G × G) := indepProd p (indepProd q r)
  obtain ⟨hmap_pr, hmap_pq, hmap_qr⟩ := indepProd_assoc_marginals p q r
  have hcond := conditionalEntropy_map_fst_ge
    (ν.map fun t => ((t.1, t.2.2), t.1 - t.2.1))
    (fun xz : G × G => xz.1 - xz.2)
  have h1 : entropy (ν.map fun t => (t.1, t.2.2)) = entropy p + entropy r := by
    rw [hmap_pr, indepProd, entropy_prod]
  have h2 : entropy (ν.map fun t => ((t.1, t.2.2), t.1 - t.2.1)) =
      entropy p + entropy r + entropy q := by
    have heinj : Function.Injective (fun t : G × G × G => ((t.1, t.2.2), t.1 - t.2.1)) := by
      intro ⟨x₁, y₁, z₁⟩ ⟨x₂, y₂, z₂⟩ h
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨⟨rfl, rfl⟩, hsub⟩
      exact Prod.ext rfl (Prod.ext (sub_right_inj.mp hsub) rfl)
    have htriple : entropy ν = entropy p + entropy q + entropy r := by
      rw [show ν = indepProd p (indepProd q r) from rfl, indepProd, entropy_prod, indepProd,
        entropy_prod]
      ring
    rw [entropy_map_of_injective ν heinj, htriple]
    ring
  have h3 : entropy (ν.map fun t => (t.1 - t.2.2, t.1 - t.2.1)) ≤
      entropy ((indepProd p q).map fun xy => xy.1 - xy.2) +
        entropy ((indepProd q r).map fun yz => yz.1 - yz.2) := by
    let e : G × G ≃ G × G :=
      { toFun := fun uv => (uv.1 + uv.2, uv.1)
        invFun := fun wu => (wu.2, -wu.2 + wu.1)
        left_inv := fun ⟨u, v⟩ => by simp only [neg_add_cancel_left]
        right_inv := fun ⟨w, u⟩ => by simp only [add_neg_cancel_left] }
    have hmap_eq : (ν.map fun t => (t.1 - t.2.2, t.1 - t.2.1)) =
        (ν.map fun t => (t.1 - t.2.1, t.2.1 - t.2.2)).map e := by
      rw [PMF.map_comp]
      congr 1
      funext ⟨x, y, z⟩
      exact Prod.ext (sub_add_sub_cancel x y z).symm rfl
    have hsubadd := entropy_le_entropy_map_fst_add_entropy_map_snd
      (ν.map fun t => (t.1 - t.2.1, t.2.1 - t.2.2))
    have hfst_pq : (ν.map fun t => (t.1 - t.2.1, t.2.1 - t.2.2)).map Prod.fst =
        (indepProd p q).map fun xy => xy.1 - xy.2 := by
      rw [← hmap_pq, PMF.map_comp, PMF.map_comp]; rfl
    have hsnd_qr : (ν.map fun t => (t.1 - t.2.1, t.2.1 - t.2.2)).map Prod.snd =
        (indepProd q r).map fun yz => yz.1 - yz.2 := by
      rw [← hmap_qr, PMF.map_comp, PMF.map_comp]; rfl
    rw [hmap_eq, entropy_map_of_injective _ e.injective]
    rw [hfst_pq, hsnd_qr] at hsubadd
    exact hsubadd
  have h4 : ν.map (fun t => t.1 - t.2.2) = (indepProd p r).map fun xz => xz.1 - xz.2 := by
    rw [← hmap_pr, PMF.map_comp]; rfl
  simp only [conditionalEntropy, PMF.map_comp, Function.comp_def] at hcond
  rw [h1, h2, h4] at hcond
  linarith

/-- **Entropic Ruzsa triangle inequality:** for any independent distributions `p, q, r : PMF G`
over a finite additive group, `d[X; Z] ≤ d[X; Y] + d[Y; Z]`. -/
theorem ruzsaDist_triangle (p q r : PMF G) :
    ruzsaDist p r ≤ ruzsaDist p q + ruzsaDist q r := by
  simp only [ruzsaDist]
  linarith [entropy_sub_add_entropy_le p q r]

end TriangleInequality

section ConditionalRuzsa

variable {α β γ G : Type*}

private theorem bind_comm_pmf {δ : Type*} (p : PMF α) (q : PMF β) (f : α → β → PMF δ) :
    (p.bind fun a => q.bind fun b => f a b) = q.bind fun b => p.bind fun a => f a b := by
  ext c
  simp only [PMF.bind_apply, ← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  exact tsum_congr fun b => tsum_congr fun a => mul_left_comm (p a) (q b) (f a b c)

private theorem condRuzsaDist_map_eq_bind [Sub G]
    (j₁ : PMF (α × G)) (j₂ : PMF (β × G)) :
    ((indepProd j₁ j₂).map fun ((u, x), (v, y)) => ((u, v), x - y)) =
      (indepProd (j₁.map Prod.fst) (j₂.map Prod.fst)).bind fun uv =>
        ((indepProd (conditionalSnd j₁ uv.1) (conditionalSnd j₂ uv.2)).map
          fun xy => xy.1 - xy.2).map (uv, ·) := by
  conv_lhs => rw [← bind_conditionalSnd j₁, ← bind_conditionalSnd j₂]
  simp only [indepProd, pmf_norm]
  refine congrArg j₁.bind (funext fun a => ?_)
  exact bind_comm_pmf (conditionalSnd j₁ a.1) j₂
    (fun x b => (conditionalSnd j₂ b.1).map fun y => ((a.1, b.1), x - y))

/-- Conditional Ruzsa distance equals the expectation over `(u, v)` of the pairwise Ruzsa
distances of the conditional fibers `(X | U = u)` and `(Y | V = v)`. -/
theorem condRuzsaDist_eq_sum [Fintype α] [Fintype β] [Sub G] [Finite G]
    (j₁ : PMF (α × G)) (j₂ : PMF (β × G)) :
    condRuzsaDist j₁ j₂ =
      ∑ u : α, ((j₁.map Prod.fst) u).toReal *
        ∑ v : β, ((j₂.map Prod.fst) v).toReal *
          ruzsaDist (conditionalSnd j₁ u) (conditionalSnd j₂ v) := by
  rw [condRuzsaDist, condRuzsaDist_map_eq_bind, conditionalEntropy_bind_pair, Fintype.sum_prod_type]
  simp only [indepProd_apply, ENNReal.toReal_mul, mul_assoc]
  rw [conditionalEntropy_eq_sum j₁, conditionalEntropy_eq_sum j₂]
  have hs1 : ∑ u : α, ((j₁.map Prod.fst) u).toReal = 1 := sum_toReal _
  have hs2 : ∑ v : β, ((j₂.map Prod.fst) v).toReal = 1 := sum_toReal _
  simp only [ruzsaDist, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hleft :
      ∑ u : α, ((j₁.map Prod.fst) u).toReal *
          ∑ v : β, ((j₂.map Prod.fst) v).toReal *
            ((entropy (conditionalSnd j₁ u) + entropy (conditionalSnd j₂ v)) / 2) =
        (∑ u : α, ((j₁.map Prod.fst) u).toReal * entropy (conditionalSnd j₁ u) +
          ∑ v : β, ((j₂.map Prod.fst) v).toReal * entropy (conditionalSnd j₂ v)) / 2 := by
    have hsplit : ∀ u : α,
        ∑ v : β, ((j₂.map Prod.fst) v).toReal *
          ((entropy (conditionalSnd j₁ u) + entropy (conditionalSnd j₂ v)) / 2) =
        entropy (conditionalSnd j₁ u) / 2 +
          (∑ v : β, ((j₂.map Prod.fst) v).toReal * entropy (conditionalSnd j₂ v)) / 2 := by
      intro u
      simp only [add_div, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hs2, one_mul,
        ← mul_div_assoc, ← Finset.sum_div]
    simp_rw [hsplit]
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hs1, one_mul,
      ← mul_div_assoc, ← Finset.sum_div]
    ring
  rw [hleft]

/-- Symmetry of conditional Ruzsa distance: `d[X | U; Y | V] = d[Y | V; X | U]`. -/
theorem condRuzsaDist_symm [Finite α] [Finite β] [AddGroup G] [Finite G]
    (j₁ : PMF (α × G)) (j₂ : PMF (β × G)) :
    condRuzsaDist j₁ j₂ = condRuzsaDist j₂ j₁ := by
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  rw [condRuzsaDist_eq_sum, condRuzsaDist_eq_sum]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
  rw [ruzsaDist_symm]
  ring

/-- Nonnegativity of conditional Ruzsa distance. -/
theorem condRuzsaDist_nonneg [Finite α] [Finite β] [AddGroup G] [Finite G]
    (j₁ : PMF (α × G)) (j₂ : PMF (β × G)) :
    0 ≤ condRuzsaDist j₁ j₂ := by
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  rw [condRuzsaDist_eq_sum]
  exact Finset.sum_nonneg fun u _ => mul_nonneg ENNReal.toReal_nonneg
    (Finset.sum_nonneg fun v _ => mul_nonneg ENNReal.toReal_nonneg (ruzsaDist_nonneg _ _))

/-- **Conditional entropic Ruzsa triangle inequality:**
`d[X | U; Z | W] ≤ d[X | U; Y | V] + d[Y | V; Z | W]`. -/
theorem condRuzsaDist_triangle [Finite α] [Finite β] [Finite γ] [AddGroup G] [Finite G]
    (j₁ : PMF (α × G)) (j₂ : PMF (β × G)) (j₃ : PMF (γ × G)) :
    condRuzsaDist j₁ j₃ ≤ condRuzsaDist j₁ j₂ + condRuzsaDist j₂ j₃ := by
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  let := Fintype.ofFinite γ
  rw [condRuzsaDist_eq_sum, condRuzsaDist_eq_sum, condRuzsaDist_eq_sum]
  have hs1 : ∑ u : α, ((j₁.map Prod.fst) u).toReal = 1 := sum_toReal _
  have hs2 : ∑ v : β, ((j₂.map Prod.fst) v).toReal = 1 := sum_toReal _
  have hs3 : ∑ w : γ, ((j₃.map Prod.fst) w).toReal = 1 := sum_toReal _
  have htri :
      ∑ u : α, ((j₁.map Prod.fst) u).toReal *
        ∑ v : β, ((j₂.map Prod.fst) v).toReal *
          ∑ w : γ, ((j₃.map Prod.fst) w).toReal *
            ruzsaDist (conditionalSnd j₁ u) (conditionalSnd j₃ w) ≤
      ∑ u : α, ((j₁.map Prod.fst) u).toReal *
        ∑ v : β, ((j₂.map Prod.fst) v).toReal *
          ∑ w : γ, ((j₃.map Prod.fst) w).toReal *
            (ruzsaDist (conditionalSnd j₁ u) (conditionalSnd j₂ v) +
              ruzsaDist (conditionalSnd j₂ v) (conditionalSnd j₃ w)) := by
    refine Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    exact ruzsaDist_triangle _ _ _
  have hlhs :
      ∑ u : α, ((j₁.map Prod.fst) u).toReal *
        ∑ v : β, ((j₂.map Prod.fst) v).toReal *
          ∑ w : γ, ((j₃.map Prod.fst) w).toReal *
            ruzsaDist (conditionalSnd j₁ u) (conditionalSnd j₃ w) =
      ∑ u : α, ((j₁.map Prod.fst) u).toReal *
        ∑ w : γ, ((j₃.map Prod.fst) w).toReal *
          ruzsaDist (conditionalSnd j₁ u) (conditionalSnd j₃ w) := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_mul, hs2, one_mul]
  have hrhs :
      ∑ u : α, ((j₁.map Prod.fst) u).toReal *
        ∑ v : β, ((j₂.map Prod.fst) v).toReal *
          ∑ w : γ, ((j₃.map Prod.fst) w).toReal *
            (ruzsaDist (conditionalSnd j₁ u) (conditionalSnd j₂ v) +
              ruzsaDist (conditionalSnd j₂ v) (conditionalSnd j₃ w)) =
      (∑ u : α, ((j₁.map Prod.fst) u).toReal *
        ∑ v : β, ((j₂.map Prod.fst) v).toReal *
          ruzsaDist (conditionalSnd j₁ u) (conditionalSnd j₂ v)) +
      (∑ v : β, ((j₂.map Prod.fst) v).toReal *
        ∑ w : γ, ((j₃.map Prod.fst) w).toReal *
          ruzsaDist (conditionalSnd j₂ v) (conditionalSnd j₃ w)) := by
    have hinner (u : α) (v : β) :
        ∑ w : γ, ((j₃.map Prod.fst) w).toReal *
          (ruzsaDist (conditionalSnd j₁ u) (conditionalSnd j₂ v) +
            ruzsaDist (conditionalSnd j₂ v) (conditionalSnd j₃ w)) =
        ruzsaDist (conditionalSnd j₁ u) (conditionalSnd j₂ v) +
          ∑ w : γ, ((j₃.map Prod.fst) w).toReal *
            ruzsaDist (conditionalSnd j₂ v) (conditionalSnd j₃ w) := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hs3, one_mul]
    simp_rw [hinner]
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hs1, one_mul]
  linarith

/-- Conditioning can increase Ruzsa distance by at most half the mutual information revealed
about the two variables: `d[X | U; Y | V] ≤ d[X; Y] + (I(U; X) + I(V; Y)) / 2`. -/
theorem condRuzsaDist_le_ruzsaDist_add_half_mutualInfo [Finite α] [Finite β] [Sub G] [Finite G]
    (j₁ : PMF (α × G)) (j₂ : PMF (β × G)) :
    condRuzsaDist j₁ j₂ ≤
      ruzsaDist (j₁.map Prod.snd) (j₂.map Prod.snd) +
        (mutualInfo j₁ + mutualInfo j₂) / 2 := by
  have hcond_le :
      conditionalEntropy ((indepProd j₁ j₂).map fun ((u, x), (v, y)) => ((u, v), x - y)) ≤
        entropy ((indepProd (j₁.map Prod.snd) (j₂.map Prod.snd)).map fun xy => xy.1 - xy.2) := by
    have h1 := conditionalEntropy_le_entropy_map_snd
      ((indepProd j₁ j₂).map fun ((u, x), (v, y)) => ((u, v), x - y))
    have hmap : ((indepProd j₁ j₂).map fun ((u, x), (v, y)) => ((u, v), x - y)).map Prod.snd =
        (indepProd (j₁.map Prod.snd) (j₂.map Prod.snd)).map fun xy => xy.1 - xy.2 := by
      simp only [indepProd, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
    rwa [hmap] at h1
  rw [condRuzsaDist, ruzsaDist, mutualInfo_eq_entropy_map_snd_sub_conditionalEntropy j₁,
    mutualInfo_eq_entropy_map_snd_sub_conditionalEntropy j₂]
  linarith

/-- Symmetry of shared-condition Ruzsa distance when both joint laws share the first marginal. -/
theorem sameCondRuzsaDist_symm [Fintype α] [AddGroup G] [Finite G]
    {j₁ j₂ : PMF (α × G)} (hmarg : j₁.map Prod.fst = j₂.map Prod.fst) :
    sameCondRuzsaDist j₁ j₂ = sameCondRuzsaDist j₂ j₁ := by
  rw [sameCondRuzsaDist, sameCondRuzsaDist, hmarg]
  exact Finset.sum_congr rfl fun a _ => by rw [ruzsaDist_symm]

/-- Nonnegativity of shared-condition Ruzsa distance. -/
theorem sameCondRuzsaDist_nonneg [Fintype α] [AddGroup G] [Finite G]
    (j₁ j₂ : PMF (α × G)) : 0 ≤ sameCondRuzsaDist j₁ j₂ :=
  Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (ruzsaDist_nonneg _ _)

/-- **Shared-condition entropic Ruzsa triangle inequality:** for any three joint laws sharing their
conditioning marginal `j₁.map Prod.fst = j₂.map Prod.fst`,
`sameCondRuzsaDist j₁ j₃ ≤ sameCondRuzsaDist j₁ j₂ + sameCondRuzsaDist j₂ j₃`. -/
theorem sameCondRuzsaDist_triangle [Fintype α] [AddGroup G] [Finite G]
    {j₁ j₂ j₃ : PMF (α × G)} (hmarg : j₁.map Prod.fst = j₂.map Prod.fst) :
    sameCondRuzsaDist j₁ j₃ ≤ sameCondRuzsaDist j₁ j₂ + sameCondRuzsaDist j₂ j₃ := by
  simp only [sameCondRuzsaDist]
  rw [← hmarg, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (ruzsaDist_triangle _ _ _) ENNReal.toReal_nonneg

end ConditionalRuzsa

end Cslib.Probability.RuzsaTriangle
