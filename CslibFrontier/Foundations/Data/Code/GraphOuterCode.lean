/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.BipartiteGraphDecoding
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Foundations.Combinatorics.Expander.BipartiteCorrelation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Positivity

/-!
# Outer codes from codes on bipartite graphs

Let `C` be the linear code on the edges of a regular bipartite multigraph with local codes `CL` on
the left and `CR` on the right. The labels at a left vertex form a word of `CL`. If the words of
`CL` are numbered linearly by an alphabet `Φ`, then a word of `C` becomes a word over `Φ` with one
symbol for each left vertex. The resulting code is the outer code of `C`, viewed as a concatenated
code with inner code `CL`. It is linear over the small field, its rate and distance are close to
those of `CR` if the graph is a good expander and `CL` has rate close to one, and it has an
iterative decoder for errors and erasures. It can be concatenated with other inner codes.

## Main definitions

* `Cslib.BipartiteTanner.blockLabels`: the edge labels encoded by a word over `Φ`.
* `Cslib.BipartiteTanner.outerCode`: the outer code.
* `Cslib.BipartiteTanner.outerDecode`: the decoder of [Roth2006], Figure 13.5, with output over `Φ`.

## Main results

* `Cslib.BipartiteTanner.outerCode` is a submodule, `Cslib.BipartiteTanner.le_rate_outerCode` and
  `Cslib.BipartiteTanner.le_hammingNorm_of_mem_outerCode`: the three parts of [Roth2006],
  Proposition 13.24.
* `Cslib.BipartiteTanner.outerDecode_eq`: [Roth2006], Proposition 13.25.
* `Cslib.BipartiteTanner.exists_erasure_within_radius_of_card_le`: parameters for which [Roth2006],
  Proposition 13.25, prescribes a single iteration although a block may be erased.

## References

* [R. M. Roth, *Introduction to Coding Theory*][Roth2006]
-/

public section

open Finset
open scoped BigOperators

namespace Cslib.BipartiteTanner

variable {L R D F Φ : Type*}

section Code

variable [Semiring F] [AddCommMonoid Φ] [Module F Φ] {CL CR : Submodule F (D → F)}

/-- The edge labels whose block at the left vertex `u` is the encoding of the symbol `φ u`. -/
@[expose] def blockLabels (E : Φ ≃ₗ[F] CL) : (L → Φ) →ₗ[F] (L × D → F) where
  toFun φ p := (E (φ p.1) : D → F) p.2
  map_add' _ _ := by funext; simp
  map_smul' _ _ := by funext; simp

@[simp]
theorem leftWord_blockLabels (E : Φ ≃ₗ[F] CL) (φ : L → Φ) (u : L) :
    leftWord (blockLabels E φ) u = E (φ u) :=
  rfl

theorem blockLabels_injective (E : Φ ≃ₗ[F] CL) :
    Function.Injective (blockLabels (L := L) E) := fun φ ψ h => funext fun u =>
  E.injective (Subtype.ext (by rw [← leftWord_blockLabels, h, leftWord_blockLabels]))

/-- **The outer code of a bipartite graph code** ([Roth2006], equation (13.18)): the words over `Φ`
whose blocks are the left blocks of a word of the graph code. It is a linear space over `F`, which
is part (i) of [Roth2006], Proposition 13.24. -/
@[expose] def outerCode (B : BipartiteRotationMap L R D) (CR : Submodule F (D → F))
    (E : Φ ≃ₗ[F] CL) : Submodule F (L → Φ) :=
  (submodule B CL CR).comap (blockLabels E)

@[simp]
theorem mem_outerCode {B : BipartiteRotationMap L R D} {E : Φ ≃ₗ[F] CL} {φ : L → Φ} :
    φ ∈ outerCode B CR E ↔ blockLabels E φ ∈ submodule B CL CR :=
  Iff.rfl

/-- Reading off the left blocks is a bijection from the graph code to the outer code. -/
theorem exists_blockLabels_eq {B : BipartiteRotationMap L R D} (E : Φ ≃ₗ[F] CL) {x : L × D → F}
    (hx : x ∈ submodule B CL CR) : ∃ φ ∈ outerCode B CR E, blockLabels E φ = x := by
  have h : blockLabels E (fun u => E.symm ⟨leftWord x u, hx.1 u⟩) = x := by
    funext p; simp [blockLabels, leftWord]
  exact ⟨_, by rwa [mem_outerCode, h], h⟩

end Code

/-- **[Roth2006], Proposition 13.24, part (ii)**: with `r` and `R` the rates of the local codes, the
outer code has rate at least `1 - 1 / r + R / r` over the alphabet `Φ`. -/
theorem le_rate_outerCode [CommRing F] [Fintype F] [Nontrivial F] [AddCommMonoid Φ] [Module F Φ]
    [Fintype Φ] [Nontrivial Φ] [Fintype L] [Nonempty L] [Finite R] [Fintype D] [Nonempty D]
    (B : BipartiteRotationMap L R D) {CL : Submodule F (D → F)} (CR : Submodule F (D → F))
    (E : Φ ≃ₗ[F] CL) :
    1 - 1 / Code.rate (CL : Set (D → F)) +
        Code.rate (CR : Set (D → F)) / Code.rate (CL : Set (D → F)) ≤
      Code.rate (outerCode B CR E : Set (L → Φ)) := by
  have hD : (0 : ℝ) < Fintype.card D := mod_cast Fintype.card_pos
  have hL : (0 : ℝ) < Fintype.card L := mod_cast Fintype.card_pos
  have hq : (1 : ℝ) < Fintype.card F := mod_cast Fintype.one_lt_card
  have hΦ : (1 : ℝ) < Fintype.card Φ := mod_cast Fintype.one_lt_card
  have hcardΦ : Nat.card (CL : Set (D → F)) = Fintype.card Φ := by
    rw [← Nat.card_eq_fintype_card]; exact (Nat.card_congr E.toEquiv).symm
  have hcard : Nat.card (outerCode B CR E : Set (L → Φ)) =
      Nat.card (submodule B CL CR : Set (L × D → F)) :=
    Nat.card_congr (Equiv.ofBijective (fun φ => ⟨blockLabels E φ.val, φ.property⟩)
      ⟨fun φ ψ h => Subtype.ext (blockLabels_injective E (congrArg Subtype.val h)),
        fun x => let ⟨φ, hφ, h⟩ := exists_blockLabels_eq E x.property; ⟨⟨φ, hφ⟩, Subtype.ext h⟩⟩)
  have hlog : 0 < Real.logb (Fintype.card F) (Fintype.card Φ) := Real.logb_pos hq hΦ
  have h := rate_submodule_ge B Fintype.card_pos Fintype.card_pos CL CR
  have hrCL : Code.rate (CL : Set (D → F)) =
      Real.logb (Fintype.card F) (Fintype.card Φ) / Fintype.card D := by rw [Code.rate, hcardΦ]
  have hr : 0 < Code.rate (CL : Set (D → F)) := by rw [hrCL]; positivity
  have key : Code.rate (outerCode B CR E : Set (L → Φ)) =
      Code.rate (submodule B CL CR : Set (L × D → F)) / Code.rate (CL : Set (D → F)) := by
    have hF := (Real.log_pos hq).ne'
    have hΦ' := (Real.log_pos hΦ).ne'
    rw [hrCL, Code.rate, Code.rate, hcard, Fintype.card_prod, Nat.cast_mul]
    simp only [Real.logb]
    field_simp
  rw [key, le_div_iff₀ hr]
  have : (1 - 1 / Code.rate (CL : Set (D → F)) +
      Code.rate (CR : Set (D → F)) / Code.rate (CL : Set (D → F))) *
        Code.rate (CL : Set (D → F)) =
      Code.rate (CL : Set (D → F)) + Code.rate (CR : Set (D → F)) - 1 := by
    field_simp; ring
  rwa [this]

/-- **[Roth2006], Proposition 13.24, part (iii)**: if nonzero words of the local codes have weight
at least `θ n` and `δ n`, then every nonzero word of the outer code has at least
`(δ - lam √(δ / θ)) / (1 - lam) * |L|` nonzero symbols. -/
theorem le_hammingNorm_of_mem_outerCode [Semiring F] [DecidableEq F] [AddCommMonoid Φ]
    [Module F Φ] [DecidableEq Φ] [Fintype L] [Fintype R] [Fintype D] [Nonempty D]
    {B : BipartiteRotationMap L R D} {CL CR : Submodule F (D → F)} (E : Φ ≃ₗ[F] CL)
    {lam θ δ : ℝ} (hlam : B.nontrivialSingularValue ≤ lam) (hlam₁ : lam < 1) (hθ : 0 < θ)
    (hδ : 0 < δ) (hCL : ∀ w ∈ CL, w ≠ 0 → θ * Fintype.card D ≤ hammingNorm w)
    (hCR : ∀ w ∈ CR, w ≠ 0 → δ * Fintype.card D ≤ hammingNorm w) {φ : L → Φ}
    (hφ : φ ∈ outerCode B CR E) (hφ₀ : φ ≠ 0) :
    (δ - lam * √(δ / θ)) / (1 - lam) * Fintype.card L ≤ hammingNorm φ := by
  classical
  set x := blockLabels E φ with hx
  have hlam₀ := B.nontrivialSingularValue_nonneg.trans hlam
  let S : Finset L := {u | φ u ≠ 0}
  let T : Finset R := {v | rightWord B x v ≠ 0}
  have hleft (u : L) : leftWord x u = 0 ↔ φ u = 0 := by
    rw [hx, leftWord_blockLabels, ZeroMemClass.coe_eq_zero, map_eq_zero_iff _ E.injective]
  obtain ⟨u₀, hu₀⟩ := Function.ne_iff.1 hφ₀
  have : Nonempty L := ⟨u₀⟩
  have hL : (0 : ℝ) < Fintype.card L := mod_cast Fintype.card_pos
  have hD : (0 : ℝ) < Fintype.card D := mod_cast Fintype.card_pos
  have hS : (0 : ℝ) < #S := mod_cast card_pos.2 ⟨u₀, mem_filter.2 ⟨mem_univ _, hu₀⟩⟩
  have hedges : hammingNorm x ≤ #(B.interedges S T) := card_le_card fun p hp => by
    have hp' := (mem_filter.1 hp).2
    rw [B.mem_interedges]
    refine ⟨mem_filter.2 ⟨mem_univ _, fun h => hp' (congrFun ((hleft _).2 h) p.2)⟩,
      mem_filter.2 ⟨mem_univ _, fun h => hp' ?_⟩⟩
    have := congrFun h (B.toRight p).2
    simpa [rightWord, BipartiteRotationMap.neighborRight] using this
  have h₁ : θ * Fintype.card D * #S ≤ hammingNorm x := by
    rw [hammingNorm_eq_sum_left, Nat.cast_sum, mul_comm, ← nsmul_eq_mul]
    exact (card_nsmul_le_sum S _ _ fun u hu => hCL _ (hφ.1 u) fun h =>
      (mem_filter.1 hu).2 ((hleft u).1 h)).trans
        (sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _)
  have h₂ : δ * Fintype.card D * #T ≤ hammingNorm x := by
    rw [hammingNorm_eq_sum_right B, Nat.cast_sum, mul_comm, ← nsmul_eq_mul]
    exact (card_nsmul_le_sum T _ _ fun v hv => hCR _ (hφ.2 v) (mem_filter.1 hv).2).trans
      (sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _)
  set σ : ℝ := #S / Fintype.card L with hσ
  set τ : ℝ := #T / Fintype.card L with hτ
  have hSσ : (#S : ℝ) = σ * Fintype.card L := by rw [hσ]; field_simp
  have hTτ : (#T : ℝ) = τ * Fintype.card L := by rw [hτ]; field_simp
  have hup := ((Nat.cast_le (α := ℝ)).2 hedges).trans
    (B.card_interedges_le_mul_add_mul_sqrt S T hlam hSσ hTτ)
  have hσ₀ : 0 < σ := by positivity
  have hθσ : θ * σ ≤ (1 - lam) * (σ * τ) + lam * √(σ * τ) := by
    refine le_of_mul_le_mul_right ?_ (mul_pos hD hL)
    rw [hSσ] at h₁; linarith
  have hδτ : δ * τ ≤ (1 - lam) * (σ * τ) + lam * √(σ * τ) := by
    refine le_of_mul_le_mul_right ?_ (mul_pos hD hL)
    rw [hTτ] at h₂; linarith
  have hτ₀ : 0 < τ := by
    refine (show 0 ≤ τ by positivity).lt_of_ne fun h => ?_
    rw [← h] at hθσ
    simp only [mul_zero, Real.sqrt_zero, add_zero] at hθσ
    exact absurd hθσ (not_le.2 (by positivity))
  have hroot (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : √(a * b) = b * √(a / b) := by
    rw [show a * b = b ^ 2 * (a / b) by field_simp, Real.sqrt_mul (by positivity),
      Real.sqrt_sq hb.le]
  have h1lam : 0 < 1 - lam := by linarith
  suffices h : δ ≤ (1 - lam) * σ + lam * √(δ / θ) by
    have hφS : hammingNorm φ = #S := rfl
    rw [hφS, hSσ]
    refine mul_le_mul_of_nonneg_right ?_ hL.le
    rw [div_le_iff₀ h1lam]
    linarith
  rcases le_or_gt (σ / τ) (δ / θ) with hc | hc
  · have h : δ ≤ (1 - lam) * σ + lam * √(σ / τ) := by
      refine le_of_mul_le_mul_right ?_ hτ₀
      rw [hroot σ τ hσ₀ hτ₀] at hδτ
      linarith
    have := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hc) hlam₀
    linarith
  · rw [div_lt_div_iff₀ hθ hτ₀] at hc
    have h : θ ≤ (1 - lam) * τ + lam * √(τ / σ) := by
      refine le_of_mul_le_mul_right ?_ hσ₀
      rw [mul_comm σ τ, hroot τ σ hτ₀ hσ₀] at hθσ
      linarith
    have hc' : τ / σ ≤ θ / δ := by rw [div_le_div_iff₀ hσ₀ hδ]; linarith
    have h' : θ ≤ (1 - lam) * (σ * θ / δ) + lam * √(θ / δ) := by
      refine h.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ h1lam.le)
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hc') hlam₀))
      rw [le_div_iff₀ hδ]; linarith
    have hr : δ / θ * √(θ / δ) = √(δ / θ) := by
      rw [← Real.sqrt_sq (show 0 ≤ δ / θ by positivity), ← Real.sqrt_mul (by positivity),
        Real.sqrt_sq (show 0 ≤ δ / θ by positivity)]
      congr 1
      field_simp
    have := mul_le_mul_of_nonneg_left h' (show 0 ≤ δ / θ by positivity)
    rw [← hr]
    calc δ = δ / θ * θ := by field_simp
      _ ≤ _ := this
      _ = _ := by field_simp

/-! ### Decoding -/

section Decoding

variable [Semiring F] [DecidableEq F] [AddCommMonoid Φ] [Module F Φ]
  {CL CR : Submodule F (D → F)}

open scoped Classical in
/-- **The decoder of [Roth2006], Figure 13.5, for the outer code**: encode the received symbols, run
the iterative decoder up to iteration `ν ≥ 2`, and read off the symbols if the result is a word of
the graph code. The value `none` reports a failure. -/
noncomputable def outerDecode (B : BipartiteRotationMap L R D) (CR : Submodule F (D → F))
    (E : Φ ≃ₗ[F] CL) (Dl : (D → F) → D → F) (Dr : (D → Option F) → D → F) (ν : ℕ)
    (y : L → Option Φ) : Option (L → Φ) :=
  let z := iterativeDecodeErasures B Dl Dr (fun u => (y u).map fun a => (E a : D → F)) (ν - 2)
  if h : z ∈ submodule B CL CR then some fun u => E.symm ⟨leftWord z u, h.1 u⟩ else none

/-- **[Roth2006], Proposition 13.25**: if a word of the outer code is received with `t` wrong and
`ρ` erased symbols, where `t + ρ / 2 ≤ σ |L|` and `0 < σ < β = (δ / 2 - lam √(δ / θ)) / (1 - lam)`,
then the decoder with `ν = 2 ⌊log …⌋ + 3` iterations returns it. The floor is a natural
number, so that `ν ≥ 3`; see `Cslib.BipartiteTanner.iterativeDecodeErasures_eq`. -/
theorem outerDecode_eq [DecidableEq Φ] [Fintype L] [Fintype R] [Fintype D] [Nonempty D]
    {B : BipartiteRotationMap L R D} (E : Φ ≃ₗ[F] CL) {lam θ δ β σ : ℝ}
    (hlam : B.nontrivialSingularValue ≤ lam) (hlam₀ : 0 < lam) (hlam₁ : lam < 1) (hθ : 0 < θ)
    (hδ : 0 < δ) (hθδ : 2 * lam < √(θ * δ)) (hβ : β = (δ / 2 - lam * √(δ / θ)) / (1 - lam))
    (hσ₀ : 0 < σ) (hσ : σ < β) {Dl : (D → F) → D → F}
    (hDl : ∀ c ∈ CL, ∀ w, 2 * (hammingDist w c : ℝ) < θ * Fintype.card D → Dl w = c)
    {Dr : (D → Option F) → D → F}
    (hDr : ∀ c ∈ CR, ∀ w : D → Option F,
      (2 * #{j | w j ≠ none ∧ w j ≠ some (c j)} + #{j | w j = none} : ℝ) < δ * Fintype.card D →
        Dr w = c)
    {φ : L → Φ} (hφ : φ ∈ outerCode B CR E) {y : L → Option Φ}
    (hy : (#{u | y u ≠ none ∧ y u ≠ some (φ u)} + #{u | y u = none} / 2 : ℝ) ≤
      σ * Fintype.card L) {ν : ℕ}
    (hν : ν = 2 * ⌊Real.logb (θ * δ / (4 * lam ^ 2))
      ((β * √(σ * Fintype.card L) - σ) / (β - σ))⌋₊ + 3) :
    outerDecode B CR E Dl Dr ν y = some φ := by
  have hz : iterativeDecodeErasures B Dl Dr (fun u => (y u).map fun a => (E a : D → F)) (ν - 2) =
      blockLabels E φ := by
    refine iterativeDecodeErasures_eq hlam hlam₀ hlam₁ hθ hδ hθδ hβ hσ₀ hσ hDl hDr hφ
      (le_of_eq_of_le ?_ hy) hν
    have hinj : Function.Injective fun a => (E a : D → F) := Subtype.val_injective.comp E.injective
    congr 3
    · refine filter_congr fun u _ => ?_
      rw [leftWord_blockLabels, ne_eq, Option.map_eq_none_iff, ne_eq,
        ← Option.map_some (f := fun a => (E a : D → F)), (Option.map_injective hinj).eq_iff]
    · exact congrArg _ (filter_congr fun u _ => by rw [Option.map_eq_none_iff])
  have hφ' : blockLabels E φ ∈ submodule B CL CR := hφ
  simp only [outerDecode]
  rw [dite_eq_left (hz.symm ▸ hφ')]
  refine congrArg some (funext fun u => ?_)
  rw [LinearEquiv.symm_apply_eq]
  refine Subtype.ext ?_
  change leftWord _ u = _
  exact (congrArg (leftWord · u) hz).trans (leftWord_blockLabels E φ u)

end Decoding

/-- The complete bipartite graph on `9 + 9` vertices without a perfect matching. Port `i` joins the
left vertex `u` to the right vertex `u + i`. -/
private def crown : BipartiteRotationMap (ZMod 9) (ZMod 9) {i : ZMod 9 // i ≠ 0} where
  toRight := ⟨fun p => (p.1 + p.2, p.2), fun p => (p.1 - p.2, p.2), fun p => by simp,
    fun p => by simp⟩

/-- **[Roth2006], Proposition 13.25, with one iteration.** For `|L| ≤ σ / β ^ 2` the proposition
prescribes `ν = 1`, which leaves the received word unchanged. This example has parameters with the
bounds that the proposition assumes for the graph and the local codes, `|L| ≤ σ / β ^ 2`, and `1 / 2
≤ σ |L|`, so that one erased symbol is within the radius. An erased symbol cannot be recovered
without an iteration. The local codes are the binary repetition code (`θ = 1`) and the binary
even-weight code (`δ = 1 / 4`) of length `8`. The statement does not include that the graph is
simple, that the distances are attained, or that the decoder fails. -/
theorem exists_erasure_within_radius_of_card_le :
    ∃ (B : BipartiteRotationMap (ZMod 9) (ZMod 9) {i : ZMod 9 // i ≠ 0})
      (CL CR : Submodule (ZMod 2) ({i : ZMod 9 // i ≠ 0} → ZMod 2)) (lam θ δ β σ : ℝ),
      B.nontrivialSingularValue = lam ∧ 0 < lam ∧ CL ≠ ⊥ ∧
      (∀ w ∈ CL, w ≠ 0 → θ * Fintype.card {i : ZMod 9 // i ≠ 0} ≤ hammingNorm w) ∧
      (∀ w ∈ CR, w ≠ 0 → δ * Fintype.card {i : ZMod 9 // i ≠ 0} ≤ hammingNorm w) ∧
      2 * lam < √(θ * δ) ∧ β = (δ / 2 - lam * √(δ / θ)) / (1 - lam) ∧ 0 < σ ∧ σ < β ∧
      (Fintype.card (ZMod 9) : ℝ) ≤ σ / β ^ 2 ∧ 1 / 2 ≤ σ * Fintype.card (ZMod 9) := by
  have hcard : Fintype.card {i : ZMod 9 // i ≠ 0} = 8 := by decide
  have : Nonempty {i : ZMod 9 // i ≠ 0} := ⟨1, by decide⟩
  have hsqrt : √(1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨crown, Submodule.span (ZMod 2) {1},
    LinearMap.ker (∑ i, LinearMap.proj i : ({i : ZMod 9 // i ≠ 0} → ZMod 2) →ₗ[ZMod 2] ZMod 2),
    1 / 8, 1, 1 / 4, 1 / 14, 3 / 50, ?_, by norm_num, ?_, ?_, ?_, ?_, ?_, by norm_num,
    by norm_num, ?_, ?_⟩
  · have hwalk (g : ZMod 9 → ℝ) (hg : 𝔼 v, g v = 0) :
        𝔼 u, crown.walkLeft g u ^ 2 = (1 / 8) ^ 2 * 𝔼 v, g v ^ 2 := by
      have hsum : ∑ v, g v = 0 := by
        simpa [Fintype.expect_eq_sum_div_card] using hg
      have hw (u : ZMod 9) : crown.walkLeft g u = -g u / 8 := by
        rw [BipartiteRotationMap.walkLeft_apply, Fintype.expect_eq_sum_div_card, hcard]
        have h₁ : ∑ i : {i : ZMod 9 // i ≠ 0}, g (crown.neighborRight u i) = -g u := by
          have h₂ : ∑ i : ZMod 9, g (u + i) = ∑ v, g v := Equiv.sum_comp (Equiv.addLeft u) g
          rw [hsum, ← add_sum_erase _ _ (mem_univ (0 : ZMod 9)), add_zero] at h₂
          have h₃ : ∑ i : {i : ZMod 9 // i ≠ 0}, g (crown.neighborRight u i) =
              ∑ i ∈ univ.erase (0 : ZMod 9), g (u + i) := by
            exact (sum_subtype (p := fun i => i ≠ 0) (univ.erase (0 : ZMod 9)) (by simp)
              fun i => g (u + i)).symm
          rw [h₃]; linarith
        rw [h₁]; norm_num
      simp only [hw]
      rw [mul_expect]
      exact expect_congr rfl fun u _ => by ring
    refine le_antisymm ((BipartiteRotationMap.nontrivialSingularValue_le_iff (by norm_num)).2
      fun g hg => (hwalk g hg).le) ?_
    -- a mean-zero function gives the lower bound
    let g : ZMod 9 → ℝ := Pi.single 0 1 - Pi.single 1 1
    have hg : 𝔼 v, g v = 0 := by
      rw [Fintype.expect_eq_sum_div_card]
      simp [g, sum_sub_distrib]
    have hpos : 0 < 𝔼 v, g v ^ 2 := by
      rw [Fintype.expect_eq_sum_div_card]
      refine div_pos (sum_pos' (fun _ _ => sq_nonneg _) ⟨0, mem_univ _, ?_⟩) (by simp)
      have h01 : (0 : ZMod 9) ≠ 1 := by decide
      simp [g, h01]
    have h := (hwalk g hg).symm.trans_le (BipartiteRotationMap.expect_walkLeft_sq_le hg)
    exact (pow_le_pow_iff_left₀ (by norm_num) crown.nontrivialSingularValue_nonneg
      two_ne_zero).1 (le_of_mul_le_mul_right h hpos)
  · rw [Submodule.ne_bot_iff]
    exact ⟨1, Submodule.mem_span_singleton_self _, by decide⟩
  · intro w hw hw₀
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
    have hc : c ≠ 0 := by rintro rfl; simp at hw₀
    rw [hammingNorm, filter_true_of_mem fun i _ => by simpa using hc, card_univ, one_mul]
  · intro w hw hw₀
    rw [hcard]
    have h2 : 2 ≤ hammingNorm w := by
      have h1 := hammingNorm_pos_iff.2 hw₀
      by_contra! hlt
      have h3 : hammingNorm w = 1 := by omega
      obtain ⟨i, hi⟩ := card_eq_one.1 h3
      have hsum : ∑ j, w j = 0 := by simpa using hw
      have hi' : w i ≠ 0 := by
        have : i ∈ ({j | w j ≠ 0} : Finset _) := by rw [hi]; exact mem_singleton_self i
        exact (mem_filter.1 this).2
      rw [← sum_filter_ne_zero, hi, sum_singleton] at hsum
      exact hi' hsum
    have h2' : (2 : ℝ) ≤ hammingNorm w := mod_cast h2
    push_cast
    linarith
  · rw [one_mul, hsqrt]; norm_num
  · rw [div_one, hsqrt]; norm_num
  · rw [ZMod.card]; norm_num
  · rw [ZMod.card]; norm_num

end Cslib.BipartiteTanner
