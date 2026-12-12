/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.Fourier.Product
public import CslibFrontier.Probability.Fooling.ModCompositePolyPRG.FourierGrowth.ModLowDegree
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-step derivative-graded Fourier growth bound

General harmonic-analysis induction step for level-`k` Fourier `L₁` growth on `ι → ZMod r`
(`levelOneNorm_step_le`), extracted from the clean-room proof after [LeeLovettNareddyViola2026]:
if every restricted multiplicative derivative

```
  x' ↦ F (spliceFinset I z (x' + y)) * star (F (spliceFinset I w x'))
```

on `{i // i ∉ I}` has level-`2t` Fourier `L₁` norm at most `B ^ (2t)` (for `B ≥ 0`), then

```
  levelL1 F k ≤ ((r - 1) + 2 * B) ^ k.
```

## Proof overview

1. **Averaged multiplicative-derivative identity (`zmodFourierCoeff_mul_star_eq_avg_deriv`):**
   `f̂(α) · conj(ĝ(β)) = 𝔼_y [(f(· + y) · conj(g(·)))^(α - β) · conj(χ_α(y))]`.
2. **Disjoint-support bound (`sum_disjoint_norm_mul_le`):** summing over disjoint level-`t`
   frequency pairs `(α, β)` and grouping by `γ = α - β` (whose fiber size is at most
   `C(2t, t) ≤ 2 ^ (2t)`) yields a bound of `C(2t, t) * B ^ (2t)`.
3. **Support-intersection slicing (`sum_inter_norm_mul_le_sq`):** fixing `I = supp(α) ∩ supp(β)`
   and factoring `F̂(α)` by averaging over the coordinates in `I` (`zmodFourierCoeff_eq_avg_splice`)
   reduces each `I`-slice `S I` to the disjoint-support bound on `{i // i ∉ I}`, yielding
   `S I ≤ ((r - 1) ^ #I * (2 * B) ^ (k - #I)) ^ 2`.
4. **Geometric-mean aggregation (`levelOneNorm_step_le`):** combining `S I ≤ T I ^ 2` with the
   `I`-slice bound gives `S I ≤ T I * ((r - 1) ^ #I * (2 * B) ^ (k - #I))`. Summing over all
   `I` of size `j ≤ k` via `∑_{|I| = j} T I = C(k, j) * L_{1,k}(F)` and the binomial theorem
   yields `L_{1,k}(F) ^ 2 ≤ L_{1,k}(F) * ((r - 1) + 2 * B) ^ k`.

## Implementation notes

* The entire module is polynomial-free and works for any function `F : (ι → ZMod r) → ℂ`,
  requiring only `spliceFinset` from `ModLowDegree` and `levelL1` / `zmodPiChar` from
  `CslibFrontier.Foundations.Analysis.Fourier.Product`.
* We bound `(2 * t).choose t ≤ (2 : ℝ) ^ (2 * t)` via Mathlib's `Nat.choose_le_two_pow` so the
  factor `((2 * B) ^ (k - #I)) ^ 2` follows immediately from `mul_pow` and `pow_mul`.

## Main results

* `Cslib.Probability.ModCompositePolyPRG.levelOneNorm_step_le`: one-step derivative-graded
  Fourier `L₁` growth bound.

## References

* [C. H. Lee, S. Lovett, T. Nareddy, E. Viola, *Pseudorandom Bits for Low-Degree Modular
  Polynomials*][LeeLovettNareddyViola2026], ECCC TR26-251 (2026).
-/

public section

namespace Cslib.Probability.ModCompositePolyPRG

open Finset Cslib.Fourier
open scoped BigOperators ComplexConjugate

section DerivativeStep

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### 1. Disjoint-support derivative bound -/

/-- Exact product-of-Fourier-coefficients identity via averaged multiplicative derivatives:
`f̂(α) · conj(ĝ(β)) = 𝔼_y [(f(· + y) · conj(g(·)))^(α - β) · conj(χ_α(y))]`. -/
private theorem zmodFourierCoeff_mul_star_eq_avg_deriv
    (r : ℕ) [NeZero r] (f g : (ι → ZMod r) → ℂ) (α β : ι → ZMod r) :
    fourierCoeff f (zmodPiChar α) * star (fourierCoeff g (zmodPiChar β)) =
      (Fintype.card (ι → ZMod r) : ℂ)⁻¹ *
        ∑ y : ι → ZMod r,
          fourierCoeff (fun x => f (x + y) * star (g x)) (zmodPiChar (α - β)) *
            star (zmodPiChar α y) := by
  have hstar_g : star (fourierCoeff g (zmodPiChar β)) =
      (Fintype.card (ι → ZMod r) : ℂ)⁻¹ *
        ∑ x : ι → ZMod r, star (g x) * zmodPiChar β x := by
    rw [fourierCoeff_eq_inv_mul_sum, star_mul', star_inv₀, Complex.star_def, map_natCast, map_sum]
    congr 1
    exact sum_congr rfl fun x _ => by rw [map_mul, Complex.conj_conj]
  -- Expand the inner Fourier transform and swap the `x` and `y` summations.
  have hrhs : (Fintype.card (ι → ZMod r) : ℂ)⁻¹ *
      ∑ y : ι → ZMod r,
        fourierCoeff (fun x => f (x + y) * star (g x)) (zmodPiChar (α - β)) *
          star (zmodPiChar α y) =
      ((Fintype.card (ι → ZMod r) : ℂ)⁻¹ * (Fintype.card (ι → ZMod r) : ℂ)⁻¹) *
        ∑ x : ι → ZMod r, ∑ y : ι → ZMod r,
          (f (x + y) * conj (zmodPiChar α (x + y))) * (star (g x) * zmodPiChar β x) := by
    simp only [fourierCoeff_eq_inv_mul_sum, Complex.star_def]
    rw [mul_assoc]
    congr 1
    simp_rw [mul_assoc, Finset.sum_mul, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    have hchi : conj (zmodPiChar (α - β) x) * conj (zmodPiChar α y) =
        conj (zmodPiChar α (x + y)) * zmodPiChar β x := by
      rw [zmodPiChar_sub_left, AddChar.map_add_eq_mul, map_mul, map_mul, Complex.conj_conj]
      ring
    linear_combination f (x + y) * conj (g x) * hchi
  rw [hrhs]
  -- Shift `y ↦ x + y` inside the inner sum so the double sum factors into `f̂(α) * conj(ĝ(β))`.
  have hshift (x : ι → ZMod r) :
      ∑ y : ι → ZMod r,
        (f (x + y) * conj (zmodPiChar α (x + y))) * (star (g x) * zmodPiChar β x) =
      (∑ u : ι → ZMod r, f u * conj (zmodPiChar α u)) * (star (g x) * zmodPiChar β x) := by
    rw [Finset.sum_mul]
    exact Fintype.sum_equiv (Equiv.addLeft x) _ _ fun _ => rfl
  simp_rw [hshift, ← Finset.mul_sum]
  rw [hstar_g, fourierCoeff_eq_inv_mul_sum]
  ring

/-- The support of a difference of disjointly supported frequency vectors is the union of their
supports. -/
private theorem freqSupp_sub_of_disjoint {r : ℕ} {α β : ι → ZMod r}
    (hdisj : Disjoint (freqSupp α) (freqSupp β)) :
    freqSupp (α - β) = freqSupp α ∪ freqSupp β := by
  ext i
  simp only [mem_freqSupp, mem_union, Pi.sub_apply]
  refine ⟨fun hne => by_contra fun h => ?_, fun h => h.elim ?_ ?_⟩
  · push Not at h
    exact hne (by rw [h.1, h.2, sub_self])
  · intro ha
    have hb0 : β i = 0 := by_contra fun hbn =>
      Finset.disjoint_left.1 hdisj (mem_freqSupp.2 ha) (mem_freqSupp.2 hbn)
    simpa [hb0] using ha
  · intro hb
    have ha0 : α i = 0 := by_contra fun han =>
      Finset.disjoint_left.1 hdisj (mem_freqSupp.2 han) (mem_freqSupp.2 hb)
    simpa [ha0] using hb

/-- Reindex a nested sum over disjoint level-`t` frequency pairs `(α, β)` as a single sum over the
filtered product finset. -/
private theorem sum_disjointSupport_eq_sum_prod
    {r : ℕ} [NeZero r] (t : ℕ) (h : (ι → ZMod r) → (ι → ZMod r) → ℝ) :
    (∑ α : ι → ZMod r with #(freqSupp α) = t,
      ∑ β : ι → ZMod r with
          #(freqSupp β) = t ∧ Disjoint (freqSupp α) (freqSupp β), h α β) =
      ∑ p ∈ (univ : Finset ((ι → ZMod r) × (ι → ZMod r))).filter (fun p =>
          #(freqSupp p.1) = t ∧ #(freqSupp p.2) = t ∧
            Disjoint (freqSupp p.1) (freqSupp p.2)), h p.1 p.2 := by
  simp_rw [Finset.sum_filter]
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun α _ => ?_
  by_cases hα : #(freqSupp α) = t <;> simp [hα]

/-- Disjoint-support sum of `‖f̂(α)‖ * ‖ĝ(β)‖` bounded by `C(2t, t) * B ^ (2t)` via averaged
multiplicative derivatives. -/
private theorem sum_disjoint_norm_mul_le
    (r : ℕ) [NeZero r] (f g : (ι → ZMod r) → ℂ) {B : ℝ} (t : ℕ)
    (hderiv : ∀ y : ι → ZMod r,
      levelL1 (fun x => f (x + y) * star (g x)) (2 * t) ≤ B ^ (2 * t)) :
    ∑ α : ι → ZMod r with #(freqSupp α) = t,
      ∑ β : ι → ZMod r with
          #(freqSupp β) = t ∧ Disjoint (freqSupp α) (freqSupp β),
        ‖fourierCoeff f (zmodPiChar α)‖ * ‖fourierCoeff g (zmodPiChar β)‖ ≤
      ((2 * t).choose t : ℝ) * B ^ (2 * t) := by
  have hcard_pos : (0 : ℝ) < Fintype.card (ι → ZMod r) := by exact_mod_cast Fintype.card_pos
  have hpt (α β : ι → ZMod r) :
      ‖fourierCoeff f (zmodPiChar α)‖ * ‖fourierCoeff g (zmodPiChar β)‖ ≤
        (Fintype.card (ι → ZMod r) : ℝ)⁻¹ *
          ∑ y : ι → ZMod r,
            ‖fourierCoeff (fun x => f (x + y) * star (g x)) (zmodPiChar (α - β))‖ := by
    rw [← norm_star (fourierCoeff g (zmodPiChar β)), ← norm_mul,
      zmodFourierCoeff_mul_star_eq_avg_deriv r f g α β, norm_mul, norm_inv, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans_eq ?_) (by positivity)
    exact sum_congr rfl fun y _ => by rw [norm_mul, norm_star, AddChar.norm_apply, mul_one]
  let Pset : Finset ((ι → ZMod r) × (ι → ZMod r)) :=
    univ.filter fun p =>
      #(freqSupp p.1) = t ∧ #(freqSupp p.2) = t ∧
        Disjoint (freqSupp p.1) (freqSupp p.2)
  have hmaps : ∀ p ∈ Pset, p.1 - p.2 ∈ univ.filter (fun γ : ι → ZMod r =>
      #(freqSupp γ) = 2 * t) := fun p hp => by
    obtain ⟨h1, h2, hdisj⟩ := (mem_filter.1 hp).2
    rw [mem_filter]
    exact ⟨mem_univ _, by
      rw [freqSupp_sub_of_disjoint hdisj, card_union_of_disjoint hdisj, h1, h2, two_mul]⟩
  -- Apply the pointwise derivative bound, swap sums, and fiber over `γ = α - β` for each shift `y`.
  rw [sum_disjointSupport_eq_sum_prod]
  calc ∑ p ∈ Pset, ‖fourierCoeff f (zmodPiChar p.1)‖ * ‖fourierCoeff g (zmodPiChar p.2)‖
      ≤ ∑ p ∈ Pset, (Fintype.card (ι → ZMod r) : ℝ)⁻¹ *
          ∑ y : ι → ZMod r,
            ‖fourierCoeff (fun x => f (x + y) * star (g x)) (zmodPiChar (p.1 - p.2))‖ :=
        sum_le_sum fun p _ => hpt p.1 p.2
    _ = (Fintype.card (ι → ZMod r) : ℝ)⁻¹ *
          ∑ y : ι → ZMod r, ∑ p ∈ Pset,
            ‖fourierCoeff (fun x => f (x + y) * star (g x)) (zmodPiChar (p.1 - p.2))‖ := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (Fintype.card (ι → ZMod r) : ℝ)⁻¹ *
          ∑ _y : ι → ZMod r, ((2 * t).choose t : ℝ) * B ^ (2 * t) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => ?_) (by positivity)
        let G : (ι → ZMod r) → ℂ := fun x => f (x + y) * star (g x)
        rw [← Finset.sum_fiberwise_of_maps_to hmaps]
        refine (sum_le_sum (g := fun γ => ((2 * t).choose t : ℝ) * ‖fourierCoeff G (zmodPiChar γ)‖)
          fun γ hγ => ?_).trans ?_
        · -- Every `γ` of weight `2t` has at most `C(2t, t)` disjoint decompositions `α - β = γ`.
          rw [sum_congr rfl fun p hp => by rw [(mem_filter.1 hp).2], sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          have hrec (α β : ι → ZMod r) (hdisj : Disjoint (freqSupp α) (freqSupp β))
              (hsub : α - β = γ) (i : ι) :
              α i = (if i ∈ freqSupp α then γ i else 0) ∧
              β i = (if i ∈ freqSupp α then 0 else -γ i) := by
            by_cases hi : i ∈ freqSupp α
            · have hβ0 : β i = 0 := by_contra fun hβn =>
                Finset.disjoint_left.1 hdisj hi (mem_freqSupp.2 hβn)
              simp [hi, hβ0, ← hsub]
            · have hα0 : α i = 0 := by_contra fun hαn => hi (mem_freqSupp.2 hαn)
              simp [hi, hα0, ← hsub]
          have hinj : Set.InjOn (fun p : (ι → ZMod r) × (ι → ZMod r) => freqSupp p.1)
              ↑(Pset.filter fun p => p.1 - p.2 = γ) := fun p₁ hp₁ p₂ hp₂ hEq => by
            obtain ⟨hp₁P, hsub₁⟩ := mem_filter.1 (mem_coe.1 hp₁)
            obtain ⟨hp₂P, hsub₂⟩ := mem_filter.1 (mem_coe.1 hp₂)
            obtain ⟨_, _, hdisj₁⟩ := (mem_filter.1 hp₁P).2
            obtain ⟨_, _, hdisj₂⟩ := (mem_filter.1 hp₂P).2
            have hsuppEq : freqSupp p₁.1 = freqSupp p₂.1 := hEq
            ext i
            · rw [(hrec p₁.1 p₁.2 hdisj₁ hsub₁ i).1, (hrec p₂.1 p₂.2 hdisj₂ hsub₂ i).1, hsuppEq]
            · rw [(hrec p₁.1 p₁.2 hdisj₁ hsub₁ i).2, (hrec p₂.1 p₂.2 hdisj₂ hsub₂ i).2, hsuppEq]
          have hmaps_pow : ∀ p ∈ Pset.filter (fun p => p.1 - p.2 = γ),
              freqSupp p.1 ∈ (freqSupp γ).powersetCard t := fun p hp => by
            obtain ⟨hpP, hsub⟩ := mem_filter.1 hp
            obtain ⟨h1, _, hdisj⟩ := (mem_filter.1 hpP).2
            rw [mem_powersetCard, ← hsub, freqSupp_sub_of_disjoint hdisj]
            exact ⟨subset_union_left, h1⟩
          exact_mod_cast (Finset.card_le_card_of_injOn _ hmaps_pow hinj).trans_eq
            (by rw [card_powersetCard, (mem_filter.1 hγ).2])
        · rw [← Finset.mul_sum, ← levelL1_eq_sum]
          exact mul_le_mul_of_nonneg_left (hderiv y) (by positivity)
    _ = ((2 * t).choose t : ℝ) * B ^ (2 * t) := by
        rw [sum_const, card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hcard_pos.ne']

/-! ### 2. Coordinate splicing and fixed-intersection slice bound -/

omit [Fintype ι] in
/-- Coordinate-splitting equivalence `(I → α) × ({i // i ∉ I} → α) ≃ (ι → α)` via
`spliceFinset`. -/
private def spliceFinsetEquiv (I : Finset ι) (α : Type*) :
    (I → α) × ({i // i ∉ I} → α) ≃ (ι → α) where
  toFun p := spliceFinset I p.1 p.2
  invFun x := (fun i => x i.val, fun j => x j.val)
  left_inv _ := Prod.ext (funext fun i => dite_eq_left i.property)
    (funext fun j => dite_eq_right j.property)
  right_inv _ := funext fun i => if h : i ∈ I then dite_eq_left h else dite_eq_right h

/-- Fourier coefficient of `F` factored through fixing coordinates `I` and taking Fourier
transform on the complement `{i // i ∉ I}`. -/
private theorem zmodFourierCoeff_eq_avg_splice (r : ℕ) [NeZero r] (F : (ι → ZMod r) → ℂ)
    (I : Finset ι) (α : ι → ZMod r) :
    fourierCoeff F (zmodPiChar α) =
      (Fintype.card (I → ZMod r) : ℂ)⁻¹ *
        ∑ z : I → ZMod r,
          fourierCoeff (fun x' : {i // i ∉ I} → ZMod r => F (spliceFinset I z x'))
            (zmodPiChar fun j => α j.val) * star (zmodPiChar (fun i : I => α i.val) z) := by
  let e := spliceFinsetEquiv I (ZMod r)
  have hcard : Fintype.card (ι → ZMod r) =
      Fintype.card (I → ZMod r) * Fintype.card ({i // i ∉ I} → ZMod r) := by
    rw [← Fintype.card_prod, Fintype.card_congr e]
  have hchi (z : I → ZMod r) (x' : {i // i ∉ I} → ZMod r) :
      zmodPiChar α (spliceFinset I z x') =
        zmodPiChar (fun i : I => α i.val) z * zmodPiChar (fun j : {i // i ∉ I} => α j.val) x' := by
    simp only [zmodPiChar_apply, ← AddChar.map_add_eq_mul]
    congr 1
    rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ I) (fun i => α i * spliceFinset I z x' i)]
    congr 1
    · refine Finset.sum_congr ?_ fun (i : {x // x ∈ I}) _ => ?_
      · ext x
        simp
      · simp [spliceFinset, i.property]
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp [spliceFinset, j.property]
  rw [fourierCoeff_eq_inv_mul_sum, hcard, Nat.cast_mul, mul_inv]
  rw [← Fintype.sum_equiv e (fun p => F (spliceFinset I p.1 p.2) *
      conj (zmodPiChar α (spliceFinset I p.1 p.2)))
    (fun x => F x * conj (zmodPiChar α x)) (fun _ => rfl)]
  rw [Fintype.sum_prod_type, mul_assoc, Finset.mul_sum]
  simp_rw [fourierCoeff_eq_inv_mul_sum, Complex.star_def, hchi, map_mul]
  refine congrArg _ (sum_congr rfl fun z _ => ?_)
  rw [Finset.mul_sum]
  conv_rhs => rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
  refine sum_congr rfl fun x' _ => ?_
  ring

/-- When `I ⊆ freqSupp (spliceFinset I vI v')`, the support cardinality of `v'` on the complement
equals `#(freqSupp (spliceFinset I vI v')) - #I`. -/
private theorem card_freqSupp_comp_of_subset {r : ℕ} {I : Finset ι}
    {vI : I → ZMod r} {v' : {i // i ∉ I} → ZMod r}
    (hIsub : I ⊆ freqSupp (spliceFinset I vI v')) :
    #(freqSupp v') = #(freqSupp (spliceFinset I vI v')) - #I := by
  have hval (j : {i // i ∉ I}) : spliceFinset I vI v' j.val = v' j := by
    simp [spliceFinset, j.property]
  rw [← card_sdiff_of_subset hIsub]
  exact Finset.card_bij (fun j _ => j.val)
    (fun j hj => mem_sdiff.2 ⟨mem_freqSupp.2 (hval j ▸ mem_freqSupp.1 hj), j.property⟩)
    (fun _ _ _ _ hEq => Subtype.ext hEq)
    (fun i hi => ⟨⟨i, (mem_sdiff.1 hi).2⟩,
      mem_freqSupp.2 (hval ⟨i, (mem_sdiff.1 hi).2⟩ ▸ mem_freqSupp.1 (mem_sdiff.1 hi).1), rfl⟩)

/-- If two spliced frequencies have support intersection `I`, their restrictions to `{i // i ∉ I}`
have disjoint supports. -/
private theorem disjoint_freqSupp_comp_of_inter {r : ℕ} {I : Finset ι}
    {αI βI : I → ZMod r} {α' β' : {i // i ∉ I} → ZMod r}
    (hinter : freqSupp (spliceFinset I αI α') ∩ freqSupp (spliceFinset I βI β') = I) :
    Disjoint (freqSupp α') (freqSupp β') := by
  have hvalα (j : {i // i ∉ I}) : spliceFinset I αI α' j.val = α' j := by
    simp [spliceFinset, j.property]
  have hvalβ (j : {i // i ∉ I}) : spliceFinset I βI β' j.val = β' j := by
    simp [spliceFinset, j.property]
  exact Finset.disjoint_left.2 fun j hjα hjβ => j.property <| hinter.subset <| mem_inter.2
    ⟨mem_freqSupp.2 (hvalα j ▸ mem_freqSupp.1 hjα),
     mem_freqSupp.2 (hvalβ j ▸ mem_freqSupp.1 hjβ)⟩

/-- Fixed-intersection slice bound for `levelOneNorm_step_le`: for any `I : Finset ι`, the sum of
`‖F̂(α)‖ * ‖F̂(β)‖` over level-`k` pairs with `freqSupp α ∩ freqSupp β = I` is bounded by
`((r - 1) ^ #I * (2 * B) ^ (k - #I)) ^ 2`. -/
private theorem sum_inter_norm_mul_le_sq (r : ℕ) [NeZero r] (F : (ι → ZMod r) → ℂ) {B : ℝ}
    (hB : 0 ≤ B)
    (hderiv : ∀ (I : Finset ι) (z w : I → ZMod r) (y : {i // i ∉ I} → ZMod r) (t : ℕ),
      levelL1 (fun x' => F (spliceFinset I z (x' + y)) * star (F (spliceFinset I w x')))
        (2 * t) ≤ B ^ (2 * t))
    (k : ℕ) (I : Finset ι) :
    (∑ α : ι → ZMod r with #(freqSupp α) = k,
      ∑ β : ι → ZMod r with
          #(freqSupp β) = k ∧ freqSupp α ∩ freqSupp β = I,
        ‖fourierCoeff F (zmodPiChar α)‖ * ‖fourierCoeff F (zmodPiChar β)‖) ≤
      (((r : ℝ) - 1) ^ #I * (2 * B) ^ (k - #I)) ^ 2 := by
  let e_freq := spliceFinsetEquiv I (ZMod r)
  let t := k - #I
  let Fz (z : I → ZMod r) (x' : {i // i ∉ I} → ZMod r) : ℂ := F (spliceFinset I z x')
  let avgNorm (α' : {i // i ∉ I} → ZMod r) : ℝ :=
    (Fintype.card (I → ZMod r) : ℝ)⁻¹ * ∑ z : I → ZMod r, ‖fourierCoeff (Fz z) (zmodPiChar α')‖
  have havg_nonneg (a) : 0 ≤ avgNorm a :=
    mul_nonneg (by positivity) (sum_nonneg fun _ _ => norm_nonneg _)
  -- Step 1: Bound `‖F̂(splice I vI v')‖` by the `z`-averaged complementary norm `avgNorm v'`.
  have havg_norm (vI : I → ZMod r) (v' : {i // i ∉ I} → ZMod r) :
      ‖fourierCoeff F (zmodPiChar (e_freq (vI, v')))‖ ≤ avgNorm v' := by
    have hcomp : (fun j : {i // i ∉ I} => e_freq (vI, v') j.val) = v' :=
      funext fun j => by simp [e_freq, spliceFinsetEquiv, spliceFinset, j.property]
    rw [zmodFourierCoeff_eq_avg_splice r F I (e_freq (vI, v')), hcomp,
      norm_mul, norm_inv, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans_eq
      (sum_congr rfl fun _ _ => by rw [norm_mul, norm_star, AddChar.norm_apply, mul_one]))
      (by positivity)
  let nzI : Finset (I → ZMod r) := Fintype.piFinset fun _ : I => univ.erase (0 : ZMod r)
  have hmem_nzI {vI : I → ZMod r} {v' : {i // i ∉ I} → ZMod r}
      (hsub : I ⊆ freqSupp (e_freq (vI, v'))) : vI ∈ nzI :=
    Fintype.mem_piFinset.2 fun i => mem_erase.2 ⟨by
      simpa [e_freq, spliceFinsetEquiv, spliceFinset, i.property] using
        mem_freqSupp.1 (hsub i.property), mem_univ _⟩
  -- Step 2: Reindex by `e_freq`, restrict `αI, βI` to `nzI`, and apply the disjoint-support bound.
  calc _ ≤ ∑ _αI ∈ nzI, ∑ _βI ∈ nzI, ∑ α' : {i // i ∉ I} → ZMod r with #(freqSupp α') = t,
          ∑ β' : {i // i ∉ I} → ZMod r with
            #(freqSupp β') = t ∧ Disjoint (freqSupp α') (freqSupp β'),
            avgNorm α' * avgNorm β' := by
        simp_rw [Finset.sum_filter, ite_sum_zero]
        rw [← Fintype.sum_equiv e_freq _ _ (fun _ => rfl), Fintype.sum_prod_type]
        simp_rw [← Fintype.sum_equiv e_freq _ _ (fun _ => rfl), Fintype.sum_prod_type]
        rw [← Finset.sum_subset (subset_univ nzI) fun αI _ hαI =>
          sum_eq_zero fun α' _ => sum_eq_zero fun βI _ => sum_eq_zero fun β' _ => by
            split_ifs with h1 h2
            · exact absurd (hmem_nzI (h2.2.symm.subset.trans inter_subset_left)) hαI
            all_goals rfl]
        refine sum_le_sum fun αI _ => ?_
        rw [Finset.sum_comm, ← Finset.sum_subset (subset_univ nzI) fun βI _ hβI =>
          sum_eq_zero fun α' _ => sum_eq_zero fun β' _ => by
            split_ifs with h1 h2
            · exact absurd (hmem_nzI (h2.2.symm.subset.trans inter_subset_right)) hβI
            all_goals rfl]
        refine sum_le_sum fun βI _ => sum_le_sum fun α' _ => sum_le_sum fun β' _ => ?_
        split_ifs with h1 h2 h3 h4
        · exact mul_le_mul (havg_norm αI α') (havg_norm βI β') (norm_nonneg _) (havg_nonneg α')
        · exact absurd ⟨(card_freqSupp_comp_of_subset
              (h2.2.symm.subset.trans inter_subset_right)).trans (congrArg (· - #I) h2.1),
            disjoint_freqSupp_comp_of_inter h2.2⟩ h4
        · exact absurd ((card_freqSupp_comp_of_subset
              (h2.2.symm.subset.trans inter_subset_left)).trans (congrArg (· - #I) h1)) h3
        all_goals first | exact le_rfl | exact mul_nonneg (havg_nonneg α') (havg_nonneg β')
    _ ≤ ∑ _αI ∈ nzI, ∑ _βI ∈ nzI, ((2 * t).choose t : ℝ) * B ^ (2 * t) := by
        refine sum_le_sum fun _ _ => sum_le_sum fun _ _ => ?_
        have hmul (a b : {i // i ∉ I} → ZMod r) : avgNorm a * avgNorm b =
            (Fintype.card ((I → ZMod r) × (I → ZMod r)) : ℝ)⁻¹ *
              ∑ zw : (I → ZMod r) × (I → ZMod r),
                ‖fourierCoeff (Fz zw.1) (zmodPiChar a)‖ *
                  ‖fourierCoeff (Fz zw.2) (zmodPiChar b)‖ := by
          dsimp only [avgNorm]
          rw [Fintype.card_prod, Nat.cast_mul, mul_inv, Fintype.sum_prod_type,
            mul_mul_mul_comm, Finset.sum_mul_sum, Finset.mul_sum]
        rw [sum_disjointSupport_eq_sum_prod]
        simp_rw [hmul, ← Finset.mul_sum]
        rw [Finset.sum_comm]
        calc _ ≤ (Fintype.card ((I → ZMod r) × (I → ZMod r)) : ℝ)⁻¹ *
                ∑ _zw : (I → ZMod r) × (I → ZMod r), ((2 * t).choose t : ℝ) * B ^ (2 * t) :=
              mul_le_mul_of_nonneg_left (sum_le_sum fun zw _ =>
                (sum_disjointSupport_eq_sum_prod t fun a b =>
                  ‖fourierCoeff (Fz zw.1) (zmodPiChar a)‖ *
                    ‖fourierCoeff (Fz zw.2) (zmodPiChar b)‖).symm.trans_le
                  (sum_disjoint_norm_mul_le r (Fz zw.1) (Fz zw.2) t fun y =>
                    hderiv I zw.1 zw.2 y t)) (by positivity)
          _ = ((2 * t).choose t : ℝ) * B ^ (2 * t) := by
              rw [sum_const, card_univ, nsmul_eq_mul,
                inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
    _ ≤ (((r : ℝ) - 1) ^ #I) ^ 2 * ((2 : ℝ) ^ (2 * t) * B ^ (2 * t)) := by
        have hcard_nzI : #nzI = (r - 1) ^ #I := by
          simp [nzI, Fintype.card_piFinset, card_erase_of_mem, ZMod.card]
        rw [sum_const, nsmul_eq_mul, sum_const, nsmul_eq_mul, ← mul_assoc, ← sq,
          hcard_nzI, Nat.cast_pow, Nat.cast_sub (NeZero.pos r), Nat.cast_one]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (by exact_mod_cast Nat.choose_le_two_pow (2 * t) t) (by positivity)) (by positivity)
    _ = (((r : ℝ) - 1) ^ #I * (2 * B) ^ (k - #I)) ^ 2 := by
        rw [← mul_pow (2 : ℝ) B (2 * t), mul_comm 2 t, pow_mul, ← mul_pow]

/-! ### 3. One-step derivative-graded Fourier growth bound -/

/-- **One-step derivative-graded Fourier growth bound**: if every restricted multiplicative
derivative `(x' ↦ F(splice I z (x' + y)) · conj(F(splice I w x')))` on `{i // i ∉ I}` has
level-`2t` `L_1` norm at most `B ^ (2t)` (for `B ≥ 0`), then `F` satisfies
`L_{1,k}(F) ≤ ((r - 1) + 2 * B) ^ k`. -/
theorem levelOneNorm_step_le (r : ℕ) [NeZero r] (F : (ι → ZMod r) → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hderiv : ∀ (I : Finset ι) (z w : I → ZMod r) (y : {i // i ∉ I} → ZMod r) (t : ℕ),
      levelL1 (fun x' => F (spliceFinset I z (x' + y)) * star (F (spliceFinset I w x')))
        (2 * t) ≤ B ^ (2 * t))
    (k : ℕ) :
    levelL1 F k ≤ ((r - 1 : ℝ) + 2 * B) ^ k := by
  have hr1 : (0 : ℝ) ≤ (r : ℝ) - 1 := by cast_linarith only [NeZero.pos r]
  set L : ℝ := levelL1 F k
  have hL_nonneg : 0 ≤ L := levelL1_nonneg F k
  let S (I : Finset ι) : ℝ :=
    ∑ α : ι → ZMod r with #(freqSupp α) = k,
      ∑ β : ι → ZMod r with #(freqSupp β) = k ∧ freqSupp α ∩ freqSupp β = I,
        ‖fourierCoeff F (zmodPiChar α)‖ * ‖fourierCoeff F (zmodPiChar β)‖
  let T (I : Finset ι) : ℝ :=
    ∑ α : ι → ZMod r with #(freqSupp α) = k ∧ I ⊆ freqSupp α, ‖fourierCoeff F (zmodPiChar α)‖
  -- Step 1: Bound each intersection slice `S I` by the geometric mean of `T I ^ 2` and the
  -- restricted disjoint-support derivative bound.
  have hbound1 (I : Finset ι) : S I ≤ T I ^ 2 := by
    have hS_filter : S I =
        ∑ α : ι → ZMod r with #(freqSupp α) = k ∧ I ⊆ freqSupp α,
          ∑ β : ι → ZMod r with #(freqSupp β) = k ∧ freqSupp α ∩ freqSupp β = I,
            ‖fourierCoeff F (zmodPiChar α)‖ * ‖fourierCoeff F (zmodPiChar β)‖ := by
      symm
      refine Finset.sum_subset (fun α hα => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hα).2.1⟩)
        fun α hα hnot => sum_eq_zero fun β hβ =>
          absurd ((mem_filter.1 hβ).2.2 ▸ inter_subset_left) fun hI =>
            hnot (mem_filter.2 ⟨mem_univ _, (mem_filter.1 hα).2, hI⟩)
    rw [hS_filter, sq, Finset.sum_mul_sum]
    exact sum_le_sum fun α _ => sum_le_sum_of_subset_of_nonneg
      (fun β hβ => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hβ).2.1,
        (mem_filter.1 hβ).2.2 ▸ inter_subset_right⟩)
      (fun _ _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hgeom (I : Finset ι) : S I ≤ T I * (((r : ℝ) - 1) ^ #I * (2 * B) ^ (k - #I)) := by
    set U : ℝ := ((r : ℝ) - 1) ^ #I * (2 * B) ^ (k - #I)
    have hS0 : 0 ≤ S I := sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity
    have hTU : 0 ≤ T I * U := mul_nonneg (sum_nonneg fun _ _ => norm_nonneg _) (by positivity)
    have hsq : S I ^ 2 ≤ (T I * U) ^ 2 := by
      rw [sq, mul_pow]
      exact mul_le_mul (hbound1 I) (sum_inter_norm_mul_le_sq r F hB hderiv k I) hS0 (sq_nonneg _)
    nlinarith
  -- Step 2: Decompose `L ^ 2` by `I = freqSupp α ∩ freqSupp β` and double-count `∑_{|I| = j} T I`.
  have hLsq : L ^ 2 = ∑ j ∈ range (k + 1), ∑ I : Finset ι with #I = j, S I := by
    calc L ^ 2
        = ∑ α : ι → ZMod r with #(freqSupp α) = k,
            ∑ β : ι → ZMod r with #(freqSupp β) = k,
              ‖fourierCoeff F (zmodPiChar α)‖ * ‖fourierCoeff F (zmodPiChar β)‖ := by
          dsimp only [L]
          rw [sq, levelL1_eq_sum, Finset.sum_mul_sum]
      _ = ∑ I : Finset ι with #I ≤ k, S I := by
          symm
          simp only [S]
          rw [Finset.sum_comm]
          refine sum_congr rfl fun α hα => ?_
          rw [← Finset.sum_fiberwise_of_maps_to (g := fun β => freqSupp α ∩ freqSupp β)
            (t := univ.filter (fun I : Finset ι => #I ≤ k)) fun _ _ => mem_filter.2
              ⟨mem_univ _, (card_le_card inter_subset_left).trans_eq (mem_filter.1 hα).2⟩]
          refine sum_congr rfl fun I _ => sum_congr ?_ fun _ _ => rfl
          ext β
          simp
      _ = ∑ j ∈ range (k + 1), ∑ I : Finset ι with #I = j, S I := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := range (k + 1)) fun I hI =>
            mem_range.2 (Nat.lt_succ_of_le (mem_filter.1 hI).2)]
          refine sum_congr rfl fun j hj => sum_congr ?_ fun _ _ => rfl
          ext I
          simp only [mem_filter, mem_univ, true_and]
          exact ⟨fun h => h.2, fun h => ⟨h ▸ Nat.le_of_lt_succ (mem_range.1 hj), h⟩⟩
  have hsumT (j : ℕ) : ∑ I : Finset ι with #I = j, T I = (k.choose j : ℝ) * L := by
    have hswap : (∑ I : Finset ι with #I = j, T I) =
        ∑ α : ι → ZMod r with #(freqSupp α) = k,
          ∑ I : Finset ι with #I = j ∧ I ⊆ freqSupp α, ‖fourierCoeff F (zmodPiChar α)‖ := by
      simp_rw [T, Finset.sum_filter, ite_sum_zero]
      rw [Finset.sum_comm]
      exact sum_congr rfl fun α _ => sum_congr rfl fun I _ => by
        by_cases hI : #I = j <;> by_cases hα : #(freqSupp α) = k <;> simp [hI, hα]
    dsimp only [L]
    rw [hswap, levelL1_eq_sum, Finset.mul_sum]
    refine sum_congr rfl fun α hα => ?_
    have hfilt : (univ.filter fun I : Finset ι => #I = j ∧ I ⊆ freqSupp α) =
        (freqSupp α).powersetCard j := by
      ext I
      simp [mem_powersetCard, and_comm]
    rw [hfilt, sum_const, card_powersetCard, (mem_filter.1 hα).2, nsmul_eq_mul]
  -- Step 3: Aggregate via the binomial theorem and cancel `L`.
  have hLsq_le : L ^ 2 ≤ L * ((r - 1 : ℝ) + 2 * B) ^ k := by
    calc L ^ 2
        = ∑ j ∈ range (k + 1), ∑ I : Finset ι with #I = j, S I := hLsq
      _ ≤ ∑ j ∈ range (k + 1), ∑ I : Finset ι with #I = j,
            T I * (((r : ℝ) - 1) ^ j * (2 * B) ^ (k - j)) :=
          sum_le_sum fun j _ => sum_le_sum fun I hI => by
            simpa only [(mem_filter.1 hI).2] using hgeom I
      _ = ∑ j ∈ range (k + 1),
            ((k.choose j : ℝ) * L) * (((r : ℝ) - 1) ^ j * (2 * B) ^ (k - j)) :=
          sum_congr rfl fun j _ => by rw [← Finset.sum_mul, hsumT j]
      _ = L * ∑ j ∈ range (k + 1), ((r : ℝ) - 1) ^ j * (2 * B) ^ (k - j) * (k.choose j : ℝ) := by
          rw [Finset.mul_sum]
          exact sum_congr rfl fun j _ => by ring
      _ = L * ((r - 1 : ℝ) + 2 * B) ^ k := by rw [← add_pow]
  rcases hL_nonneg.eq_or_lt with h0 | hpos
  · rw [← h0]
    positivity
  · nlinarith

end DerivativeStep

end Cslib.Probability.ModCompositePolyPRG
