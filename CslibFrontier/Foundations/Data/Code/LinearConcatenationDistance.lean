/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.ExtendedGeneralizedReedSolomon
public import CslibFrontier.Foundations.Data.Code.GriesmerReedMuller
public import CslibFrontier.Foundations.Data.Code.LinearConcatenation
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Analysis.SpecificLimits.Basic
import CslibFrontier.Foundations.Data.Code.Concatenation
import CslibFrontier.Foundations.Data.Code.Plotkin
import CslibFrontier.Foundations.Data.Code.PlotkinEquality

/-!
# Upper bounds on the distance of linearly concatenated codes

The scalar multiples of one outer codeword of weight `D` give, after inner encoding, a code with
as many words as the extension field whose words agree outside `n * D` coordinates. The Plotkin
bound for this code limits the minimum distance of the concatenated code. The limit is attained
when all nonzero words of the inner code have the same weight, and then the minimum distance is the
product of the outer distance and that weight.

## Main results

* `Cslib.Code.mul_le_of_le_minDist_linearConcatCode`: the upper bound.
* `Cslib.Code.minDist_linearConcatCode_of_hammingNorm_eq`: the exact distance for a constant-weight
  inner code.
* `Cslib.Code.shortenedReedMuller_attains`: the shortened first-order Reed–Muller code attains the
  upper bound.
* `Cslib.Code.extendedReedSolomon_shortenedReedMuller_parameters`,
  `Cslib.Code.tendsto_extendedReedSolomon_shortenedReedMuller`: with doubly extended Reed–Solomon
  outer codes of fixed dimension the relative distance tends to `1 - 1 / q`.
* `Cslib.Code.limsup_div_le_one_sub_one_div`: codes whose sizes tend to infinity have relative
  distance at most `1 - 1 / q` in the limit.

## References

* [R. M. Roth, *Introduction to Coding Theory*, Problem 12.4, pp. 384–385][Roth2006]
-/

public section

namespace Cslib.Code

open Finset

section Concatenation

variable {F E ι κ : Type*} [Field F] [Field E] [Algebra F E] [Fintype ι] [Fintype κ]
  [DecidableEq F] [DecidableEq E]

/-- [Roth2006], Problem 12.4(1), p. 384. Let `q` and `Q` be the cardinalities of `F` and `E`. If the
outer code has a word of weight `D > 0` and the inner code has length `n`, then the minimum
distance `d` of the concatenated code satisfies `q * (Q - 1) * d ≤ (q - 1) * n * D * Q`, that is,
`d ≤ (1 - 1 / q) * n * D / (1 - 1 / Q)`. -/
theorem mul_le_of_le_minDist_linearConcatCode [Fintype F] [Fintype E] {enc : E →ₗ[F] (κ → F)}
    (henc : Function.Injective enc) {C : Submodule E (ι → E)} {z : ι → E} (hz : z ∈ C)
    (hz0 : z ≠ 0) {d : ℕ}
    (hd : (d : ℕ∞) ≤ minDist (linearConcatCode (fun _ : ι => enc) C : Set (ι × κ → F))) :
    Fintype.card F * (Fintype.card E - 1) * d ≤
      (Fintype.card F - 1) * (Fintype.card κ * hammingNorm z) * Fintype.card E := by
  classical
  let f : E → ι × κ → F := fun a => linearConcat (fun _ : ι => enc) (a • z)
  have hf : Function.Injective f := by
    intro a a' h
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hz0
    exact mul_right_cancel₀ hi (henc (funext fun j => congrFun h (i, j)))
  let S : Finset (ι × κ → F) := univ.image f
  have hS : #S = Fintype.card E := by
    rw [card_image_of_injective _ hf, card_univ]
  have hSd : (d : ℕ∞) ≤ minDist (S : Set (ι × κ → F)) := by
    refine hd.trans (minDist_anti fun w hw => ?_)
    obtain ⟨a, -, rfl⟩ := mem_image.mp (mem_coe.mp hw)
    exact ⟨a • z, C.smul_mem a hz, rfl⟩
  have h := card_mul_sub_le_of_le_minDist_of_forall_notMem_eq hSd
    (T := ({i | z i ≠ 0} : Finset ι) ×ˢ (univ : Finset κ)) (by
      intro x hx y hy i hi
      obtain ⟨a, -, rfl⟩ := mem_image.mp hx
      obtain ⟨a', -, rfl⟩ := mem_image.mp hy
      have hzi : z i.1 = 0 := by
        by_contra hne
        exact hi (mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, hne⟩, mem_univ _⟩)
      change enc (a * z i.1) i.2 = enc (a' * z i.1) i.2
      rw [hzi, mul_zero, mul_zero])
  rw [hS, card_product, card_univ, show #{i | z i ≠ 0} = hammingNorm z from rfl, Nat.mul_sub,
    Nat.sub_le_iff_le_add] at h
  have hE : 1 ≤ Fintype.card E := Fintype.card_pos
  obtain ⟨Q, hQ⟩ := Nat.exists_eq_add_of_le hE
  rw [hQ] at h ⊢
  rw [Nat.add_sub_cancel_left]
  nlinarith

omit [DecidableEq E] in
/-- An encoder of positive constant weight is injective. -/
private theorem injective_of_hammingNorm_eq {enc : E →ₗ[F] (κ → F)} {w : ℕ} (hw0 : 0 < w)
    (hw : ∀ x, x ≠ 0 → hammingNorm (enc x) = w) : Function.Injective enc := by
  refine (injective_iff_map_eq_zero enc).mpr fun x hx => ?_
  by_contra hne
  have := hw x hne
  rw [hx, hammingNorm_zero] at this
  omega

/-- If every nonzero inner codeword has weight `w`, then the minimum distance of the concatenated
code is exactly `w` times that of the outer code. With the shortened first-order Reed–Muller code
as the inner code this attains the bound of `mul_le_of_le_minDist_linearConcatCode`, [Roth2006],
Problem 12.4(2), p. 385. -/
theorem minDist_linearConcatCode_of_hammingNorm_eq {enc : E →ₗ[F] (κ → F)} {w D : ℕ} (hw0 : 0 < w)
    (hw : ∀ x, x ≠ 0 → hammingNorm (enc x) = w) {C : Submodule E (ι → E)}
    (hC : minDist (C : Set (ι → E)) = D) :
    minDist (linearConcatCode (fun _ : ι => enc) C : Set (ι × κ → F)) = (D * w : ℕ) := by
  classical
  have hwt (x : ι → E) : hammingNorm (linearConcat (fun _ : ι => enc) x) = hammingNorm x * w := by
    have h := hammingDist_concat enc x 0
    have h0 : concat enc (0 : ι → E) = 0 := funext fun i => by simp [concat]
    rw [h0, hammingDist_zero_right] at h
    refine (show hammingNorm (linearConcat (fun _ : ι => enc) x) = _ from h).trans ?_
    rw [hammingNorm, card_filter, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : x i = 0
    · simp [hi]
    · simp [hi, hw _ hi]
  refine le_antisymm ?_ ((le_minDist_iff_hammingNorm _).mpr ?_)
  · have hnt : (C : Set (ι → E)).Nontrivial := by
      by_contra h
      rw [minDist_eq_top_iff.mpr (Set.not_nontrivial_iff.mp h)] at hC
      exact ENat.top_ne_natCast _ hC
    obtain ⟨x, hx, y, hy, hxy, hd⟩ := exists_hammingDist_eq_minDist hnt
    have hD : hammingNorm (x - y) = D := by
      rw [← neg_add_eq_sub, ← hammingDist_eq_hammingNorm, hammingDist_comm]
      exact_mod_cast hd.trans hC
    rw [← hD, ← hwt]
    refine (le_minDist_iff_hammingNorm _).mp le_rfl _ ⟨x - y, C.sub_mem hx hy, rfl⟩ fun h => ?_
    have h' := hwt (x - y)
    rw [h, hammingNorm_zero] at h'
    have := hammingNorm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    exact absurd h'.symm (Nat.mul_pos this hw0).ne'
  · rintro _ ⟨x, hx, rfl⟩ hx0
    rw [hwt]
    have hx' : x ≠ 0 := fun h => hx0 (by rw [h, map_zero])
    have h := (le_minDist_iff_hammingNorm _).mp hC.ge x hx hx'
    exact_mod_cast Nat.mul_le_mul_right w (Nat.cast_le.mp h)

end Concatenation

section ReedMuller

open Module Filter Topology

variable {F E : Type*} [Field F] [Fintype F] [DecidableEq F] [Field E] [Fintype E] [DecidableEq E]
  [Algebra F E] {m : ℕ} (b : Basis (Fin m) F E)

/-- The inner encoder of [Roth2006], Problem 12.4(2), p. 385: the coordinates of a field element
are the coefficients of a linear form, which is evaluated at all nonzero vectors. Its image is the
shortened first-order Reed–Muller code. -/
@[expose] noncomputable def shortenedReedMullerEncoder :
    E →ₗ[F] ({x : Fin m → F // x ≠ 0} → F) :=
  shortenedFirstOrderEncode F m ∘ₗ b.equivFun.toLinearMap

omit [Fintype E] [DecidableEq E] in
/-- All nonzero words of the inner code have weight `q ^ (m - 1) * (q - 1)`. -/
theorem hammingNorm_shortenedReedMullerEncoder {x : E} (hx : x ≠ 0) :
    hammingNorm (shortenedReedMullerEncoder b x) =
      Fintype.card F ^ (m - 1) * (Fintype.card F - 1) :=
  hammingNorm_shortenedFirstOrderEncode (b.equivFun.map_ne_zero_iff.mpr hx)

omit [DecidableEq F] in
private theorem innerWeight_pos : 0 < Fintype.card F ^ (m - 1) * (Fintype.card F - 1) :=
  Nat.mul_pos (pow_pos Fintype.card_pos _) (Nat.sub_pos_of_lt Fintype.one_lt_card)

omit [DecidableEq E] in
include b in
omit [DecidableEq F] in
private theorem card_eq_pow_and_pos : Fintype.card E = Fintype.card F ^ m ∧ 0 < m := by
  have h := Module.card_fintype b
  rw [Fintype.card_fin] at h
  refine ⟨h, Nat.pos_of_ne_zero fun h0 => ?_⟩
  rw [h0, pow_zero] at h
  exact (Fintype.one_lt_card (α := E)).ne' h

/-- [Roth2006], Problem 12.4(2), p. 385: with the shortened first-order Reed–Muller code as inner
code, the concatenated code has minimum distance `d = D * q ^ (m - 1) * (q - 1)`, and this is the
value for which `mul_le_of_le_minDist_linearConcatCode` holds with equality. -/
theorem shortenedReedMuller_attains {ι : Type*} [Fintype ι] {C : Submodule E (ι → E)} {D : ℕ}
    (hC : minDist (C : Set (ι → E)) = D) :
    let d := D * (Fintype.card F ^ (m - 1) * (Fintype.card F - 1))
    minDist (linearConcatCode (fun _ : ι => shortenedReedMullerEncoder b) C :
        Set (ι × {x : Fin m → F // x ≠ 0} → F)) = d ∧
      Fintype.card F * (Fintype.card E - 1) * d =
        (Fintype.card F - 1) * (Fintype.card {x : Fin m → F // x ≠ 0} * D) * Fintype.card E := by
  intro d
  refine ⟨minDist_linearConcatCode_of_hammingNorm_eq innerWeight_pos
    (fun x hx => hammingNorm_shortenedReedMullerEncoder b hx) hC, ?_⟩
  obtain ⟨hE, hm⟩ := card_eq_pow_and_pos b
  have hpow : Fintype.card F * Fintype.card F ^ (m - 1) = Fintype.card F ^ m := by
    rw [← pow_succ', Nat.sub_add_cancel hm]
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fun, Fintype.card_fin, hE,
    ← hpow]
  ring

omit [DecidableEq E] in
/-- [Roth2006], Problem 12.4(3–5), p. 385: the concatenation of a doubly extended generalized
Reed–Solomon code of dimension `K` over `E`, of length `q ^ m + 1`, with the shortened first-order
Reed–Muller code. Its length is `n = q ^ (2 * m) - 1`, its dimension is `m * K`, so that its size
squared is `(n + 1) ^ K`, and its minimum distance is
`(1 - 1 / q) * (n + 1 - (K - 2) * √(n + 1))`, where `√(n + 1) = q ^ m`. -/
theorem extendedReedSolomon_shortenedReedMuller_parameters {N K : ℕ} (hN : N = Fintype.card E)
    {α : Fin N → E} {v : Option (Fin N) → E} (hα : Function.Injective α) (hv : ∀ i, v i ≠ 0)
    (hK : 1 ≤ K) (hKN : K ≤ N + 1) :
    let C := linearConcatCode (fun _ : Option (Fin N) => shortenedReedMullerEncoder b)
      (parityCheckCode (grsParityCheckAtInfinity α v (N + 1 - K)))
    let n := Fintype.card (Option (Fin N) × {x : Fin m → F // x ≠ 0})
    n = Fintype.card F ^ (2 * m) - 1 ∧ finrank F C = m * K ∧ Nat.card C ^ 2 = (n + 1) ^ K ∧
      ∃ d : ℕ, minDist (C : Set (Option (Fin N) × {x : Fin m → F // x ≠ 0} → F)) = d ∧
        (d : ℝ) = (1 - 1 / (Fintype.card F : ℝ)) *
          ((Fintype.card F : ℝ) ^ (2 * m) - (K - 2) * (Fintype.card F : ℝ) ^ m) := by
  classical
  intro C n
  obtain ⟨hE, hm⟩ := card_eq_pow_and_pos b
  have hn : n = Fintype.card F ^ (2 * m) - 1 := by
    unfold n
    rw [Fintype.card_prod, Fintype.card_option, Fintype.card_fin, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq, Fintype.card_fun, Fintype.card_fin, hN, hE, two_mul, pow_add,
      ← Nat.mul_self_sub_mul_self_eq, mul_one]
  have hinj : Function.Injective (shortenedReedMullerEncoder b) :=
    injective_of_hammingNorm_eq innerWeight_pos
      fun x hx => hammingNorm_shortenedReedMullerEncoder b hx
  have hdim : finrank F C = m * K := by
    rw [finrank_linearConcatCode (fun _ => hinj),
      finrank_parityCheckCode_grsParityCheckAtInfinity hα hv (by omega), finrank_eq_card_basis b,
      Fintype.card_fin]
    congr 1
    omega
  refine ⟨hn, hdim, ?_, (N + 1 - K + 1) * (Fintype.card F ^ (m - 1) * (Fintype.card F - 1)),
    ?_, ?_⟩
  · rw [Module.natCard_eq_pow_finrank (K := F), hdim, Nat.card_eq_fintype_card, hn,
      Nat.sub_add_cancel (Nat.one_le_pow _ _ Fintype.card_pos)]
    ring
  · exact (shortenedReedMuller_attains b
      (minDist_parityCheckCode_grsParityCheckAtInfinity hα hv (by omega))).1
  · have hq : (Fintype.card F : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have hpow : (Fintype.card F : ℝ) ^ m = Fintype.card F * (Fintype.card F : ℝ) ^ (m - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hm]
    have hD : ((N + 1 - K : ℕ) : ℝ) = (Fintype.card F : ℝ) ^ m + 1 - K := by
      rw [Nat.cast_sub hKN, hN, hE]
      push_cast
      rfl
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_pow,
      Nat.cast_sub (show 1 ≤ Fintype.card F from Fintype.card_pos), hD]
    rw [two_mul, pow_add, hpow]
    field_simp
    ring

/-- [Roth2006], Problem 12.4(5), p. 385: for every fixed `K` the formula for the relative distance
of the codes in `extendedReedSolomon_shortenedReedMuller_parameters` tends to `1 - 1 / q` as `m`
grows. -/
theorem tendsto_extendedReedSolomon_shortenedReedMuller {q : ℝ} (hq : 1 < q) (K : ℝ) :
    Tendsto (fun m : ℕ => (1 - 1 / q) * (q ^ (2 * m) - (K - 2) * q ^ m) / (q ^ (2 * m) - 1))
      atTop (𝓝 (1 - 1 / q)) := by
  have hq0 := zero_lt_one.trans hq
  have h0 : Tendsto (fun m : ℕ => (q⁻¹) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hq)
  have h1 : Tendsto (fun m : ℕ => (1 - 1 / q) *
      ((1 - (K - 2) * (q⁻¹) ^ m) / (1 - (q⁻¹) ^ m * (q⁻¹) ^ m))) atTop
      (𝓝 ((1 - 1 / q) * ((1 - (K - 2) * 0) / (1 - 0 * 0)))) :=
    (((h0.const_mul _).const_sub 1).div ((h0.mul h0).const_sub 1) (by norm_num)).const_mul _
  simp only [mul_zero, sub_zero, div_one, mul_one] at h1
  refine h1.congr fun m => ?_
  have hpow : q ^ m ≠ 0 := (pow_pos hq0 m).ne'
  rw [mul_div_assoc, inv_pow, two_mul, pow_add]
  congr 1
  rw [← mul_div_mul_left _ _ (mul_ne_zero hpow hpow)]
  congr 1 <;> field_simp

end ReedMuller

section Plotkin

open Filter Topology

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- [Roth2006], Problem 12.4(6), p. 385: for codes over a fixed alphabet of `q` letters whose
sizes tend to infinity, the limit superior of the relative distance is at most `1 - 1 / q`. -/
theorem limsup_div_le_one_sub_one_div {ι : ℕ → Type*} [∀ i, Fintype (ι i)]
    {C : ∀ i, Finset (ι i → α)} {d : ℕ → ℕ} (hC : Tendsto (fun i => #(C i)) atTop atTop)
    (hd : ∀ i, (d i : ℕ∞) ≤ minDist (C i : Set (ι i → α))) :
    limsup (fun i => (d i : ℝ) / Fintype.card (ι i)) atTop ≤ 1 - 1 / (Fintype.card α : ℝ) := by
  have hM : Tendsto (fun i => (#(C i) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hC
  have hlim : Tendsto (fun i => (1 - 1 / (Fintype.card α : ℝ)) / (1 - 1 / (#(C i) : ℝ))) atTop
      (𝓝 (1 - 1 / (Fintype.card α : ℝ))) := by
    have h := (tendsto_const_nhds (x := 1 - 1 / (Fintype.card α : ℝ))).div
      (((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hM).const_sub 1) (by norm_num)
    simpa only [sub_zero, div_one, Pi.div_def] using h
  refine (limsup_le_limsup ?_ ?_ hlim.isBoundedUnder_le).trans_eq hlim.limsup_eq
  · filter_upwards [hC.eventually_ge_atTop 2] with i hi
    exact relative_distance_le_plotkin hi (hd i)
  · exact isCoboundedUnder_le_of_le atTop (x := 0) fun i => by positivity

end Plotkin

end Cslib.Code
