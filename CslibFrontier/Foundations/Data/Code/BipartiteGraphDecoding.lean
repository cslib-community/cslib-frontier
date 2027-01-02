/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Expander.BipartiteTanner
import CslibFrontier.Foundations.Combinatorics.Expander.BipartiteCorrelation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Iterative decoding of codes on bipartite graphs

A word of the code `Cslib.BipartiteTanner.code B CL CR` labels the edges of a regular bipartite
multigraph so that the labels at every left vertex form a word of `CL` and the labels at every
right vertex form a word of `CR`. The decoder of this module corrects errors by rounds. A round
applies a decoder of the local code to the labels at each vertex of one side, and the sides
alternate. If the nontrivial singular value `lam` of the graph is small compared with the relative
distances of the local codes, the fraction of wrong vertices decreases geometrically, and after
logarithmically many rounds no error is left.

Two starting points are treated. In `Cslib.BipartiteTanner.iterativeDecode` the input is a word
over the alphabet of the local codes. In `Cslib.BipartiteTanner.iterativeDecodeErasures` the input
is a list of blocks, one for each left vertex, and blocks may be missing; the first round then uses
an error-and-erasure decoder on the right.

The local decoders are arbitrary functions. The only property used is that they recover the
transmitted local word within the stated radius; `θ n` and `δ n` are the minimum distances of the
left and right local codes, and `n = |D|` is the degree. The bound `lam < 1` follows from
`2 lam < √(θ δ)` when the relative distances `θ` and `δ` are at most one.

## Main definitions

* `Cslib.BipartiteTanner.iterativeDecode`: the decoder of [Roth2006], Figure 13.3, with one local
  decoder for each side.
* `Cslib.BipartiteTanner.iterativeDecodeErasures`: the decoder of [Roth2006], Figure 13.5.
* `Cslib.BipartiteTanner.wrongLeft` and `Cslib.BipartiteTanner.wrongRight`: the vertices with an
  incorrect local word.

## Main results

* `Cslib.BipartiteTanner.card_wrong_iterativeDecode_le`: [Roth2006], Lemma 13.22.
* `Cslib.BipartiteTanner.iterativeDecode_eq_of_lt_pow` and
  `Cslib.BipartiteTanner.iterativeDecode_eq`: [Roth2006], Proposition 13.23.
* `Cslib.BipartiteTanner.iterativeDecodeErasures_eq_of_lt_pow` and
  `Cslib.BipartiteTanner.iterativeDecodeErasures_eq`: [Roth2006], Proposition 13.25, for the edge
  labels.

## References

* [R. M. Roth, *Introduction to Coding Theory*][Roth2006]
-/

public section

open Finset
open scoped BigOperators

namespace Cslib.BipartiteTanner

variable {L R D α β : Type*}

/-! ### The decoders -/

/-- Replace the labels at every left vertex by their image under `f`. -/
@[expose] def leftMap (f : (D → α) → D → β) (z : L × D → α) : L × D → β :=
  fun p => f (leftWord z p.1) p.2

/-- Replace the labels at every right vertex by their image under `f`. -/
@[expose] def rightMap (B : BipartiteRotationMap L R D) (f : (D → α) → D → β) (z : L × D → α) :
    L × D → β :=
  fun p => f (rightWord B z (B.toRight p).1) (B.toRight p).2

@[simp]
theorem leftWord_leftMap (f : (D → α) → D → β) (z : L × D → α) (u : L) :
    leftWord (leftMap f z) u = f (leftWord z u) :=
  rfl

@[simp]
theorem rightWord_rightMap (B : BipartiteRotationMap L R D) (f : (D → α) → D → β)
    (z : L × D → α) (v : R) : rightWord B (rightMap B f z) v = f (rightWord B z v) := by
  funext j
  simp [rightWord, rightMap]

/-- **The decoder of [Roth2006], Figure 13.3**: `iterativeDecode B Dl Dr y i` is the word after `i`
rounds. Rounds `1, 3, 5, …` decode at the left vertices with `Dl`, and rounds `2, 4, 6, …` decode at
the right vertices with `Dr`. In the book the two local decoders are equal. The last step of
the figure, which reports a failure if the result is not a codeword, is left out. -/
@[expose] def iterativeDecode (B : BipartiteRotationMap L R D) (Dl Dr : (D → α) → D → α)
    (y : L × D → α) : ℕ → L × D → α
  | 0 => y
  | i + 1 => if Even i then leftMap Dl (iterativeDecode B Dl Dr y i)
      else rightMap B Dr (iterativeDecode B Dl Dr y i)

/-- **The decoder of [Roth2006], Figure 13.5**, on the blocks that encode the received symbols:
`y u = none` marks an erased block. The word `iterativeDecodeErasures B Dl Dr y m` is the one after
iteration `m + 2` in the numbering of the figure, whose iteration `1` is skipped. Iteration `2`
decodes errors and erasures at the right vertices with `Dr`; later iterations alternate between `Dl`
on the left and `Dr` on the right, and have no erasures. -/
@[expose] def iterativeDecodeErasures (B : BipartiteRotationMap L R D) (Dl : (D → α) → D → α)
    (Dr : (D → Option α) → D → α) (y : L → Option (D → α)) (m : ℕ) : L × D → α :=
  iterativeDecode B Dl (fun w => Dr fun j => some (w j))
    (rightMap B Dr fun p => (y p.1).map fun w => w p.2) m

/-! ### Wrong vertices -/

section Wrong

variable [Fintype D] [DecidableEq α]

/-- The left vertices at which the words `x` and `z` differ. -/
@[expose] def wrongLeft [Fintype L] (x z : L × D → α) : Finset L :=
  {u | leftWord z u ≠ leftWord x u}

/-- The right vertices at which the words `x` and `z` differ. -/
@[expose] def wrongRight [Fintype R] (B : BipartiteRotationMap L R D) (x z : L × D → α) :
    Finset R :=
  {v | rightWord B z v ≠ rightWord B x v}

@[simp]
theorem mem_wrongLeft [Fintype L] {x z : L × D → α} {u : L} :
    u ∈ wrongLeft x z ↔ leftWord z u ≠ leftWord x u := by
  simp [wrongLeft]

@[simp]
theorem mem_wrongRight [Fintype R] {B : BipartiteRotationMap L R D} {x z : L × D → α} {v : R} :
    v ∈ wrongRight B x z ↔ rightWord B z v ≠ rightWord B x v := by
  simp [wrongRight]

theorem eq_of_wrongLeft_eq_empty [Fintype L] {x z : L × D → α} (h : wrongLeft x z = ∅) :
    z = x := by
  funext ⟨u, i⟩
  have hu : u ∉ wrongLeft x z := by simp [h]
  rw [mem_wrongLeft, not_not] at hu
  exact congrFun hu i

theorem eq_of_wrongRight_eq_empty [Fintype R] {B : BipartiteRotationMap L R D}
    {x z : L × D → α} (h : wrongRight B x z = ∅) : z = x := by
  funext p
  have hv : (B.toRight p).1 ∉ wrongRight B x z := by simp [h]
  rw [mem_wrongRight, not_not] at hv
  simpa [rightWord] using congrFun hv (B.toRight p).2

end Wrong

/-! ### One round -/

section Round

variable [Fintype L] [Fintype R] [Fintype D] [Nonempty D] [DecidableEq α]
  {B : BipartiteRotationMap L R D} {CL CR : Set (D → α)} {lam θ δ : ℝ} {x : L × D → α}

/-- The densities before and after a round at the left vertices. -/
private theorem left_round (hlam : B.nontrivialSingularValue ≤ lam) {Dl : (D → α) → D → α}
    (hDl : ∀ c ∈ CL, ∀ w, 2 * (hammingDist w c : ℝ) < θ * Fintype.card D → Dl w = c)
    (hx : x ∈ code B CL CR) (z : L × D → α) :
    θ / 2 * (#(wrongLeft x (leftMap Dl z)) / Fintype.card L) ≤
      (1 - lam) * (#(wrongRight B x z) / Fintype.card R *
        (#(wrongLeft x (leftMap Dl z)) / Fintype.card L)) +
      lam * √(#(wrongRight B x z) / Fintype.card R *
        (#(wrongLeft x (leftMap Dl z)) / Fintype.card L)) := by
  classical
  have hD : (0 : ℝ) < Fintype.card D := mod_cast Fintype.card_pos
  have h := B.flip.mul_dens_le_of_forall_le_walkRight (lam := lam) (a := θ / 2)
    (by rwa [BipartiteRotationMap.nontrivialSingularValue_flip])
    (f := fun v => if v ∈ wrongRight B x z then 1 else 0) (fun v => by split_ifs <;> norm_num)
    (fun v => by split_ifs <;> norm_num) (T := wrongLeft x (leftMap Dl z)) fun u hu => by
      rw [BipartiteRotationMap.walkRight_apply, Fintype.expect_eq_sum_div_card, sum_boole,
        le_div_iff₀ hD]
      rw [mem_wrongLeft, leftWord_leftMap] at hu
      have h₁ : θ * Fintype.card D ≤ 2 * (hammingDist (leftWord z u) (leftWord x u) : ℝ) :=
        not_lt.1 fun h => hu (hDl _ (hx.1 u) _ h)
      have h₂ : hammingDist (leftWord z u) (leftWord x u) ≤
          #{j | B.flip.neighborLeft u j ∈ wrongRight B x z} := card_le_card fun i hi => by
        simp only [mem_filter, mem_univ, true_and, mem_wrongRight] at hi ⊢
        refine fun h => hi ?_
        have := congrFun h (B.toRight (u, i)).2
        simpa [rightWord, leftWord, BipartiteRotationMap.neighborLeft, BipartiteRotationMap.flip]
          using this
      have h₂' : (hammingDist (leftWord z u) (leftWord x u) : ℝ) ≤
          #{j | B.flip.neighborLeft u j ∈ wrongRight B x z} := mod_cast h₂
      linarith
  have hs : 𝔼 v, (if v ∈ wrongRight B x z then (1 : ℝ) else 0) =
      #(wrongRight B x z) / Fintype.card R := by
    rw [Fintype.expect_eq_sum_div_card, sum_boole, filter_univ_mem]
  rwa [hs] at h

/-- The densities before and after a round at the right vertices. -/
private theorem right_round (hlam : B.nontrivialSingularValue ≤ lam) {Dr : (D → α) → D → α}
    (hDr : ∀ c ∈ CR, ∀ w, 2 * (hammingDist w c : ℝ) < δ * Fintype.card D → Dr w = c)
    (hx : x ∈ code B CL CR) (z : L × D → α) :
    δ / 2 * (#(wrongRight B x (rightMap B Dr z)) / Fintype.card R) ≤
      (1 - lam) * (#(wrongLeft x z) / Fintype.card L *
        (#(wrongRight B x (rightMap B Dr z)) / Fintype.card R)) +
      lam * √(#(wrongLeft x z) / Fintype.card L *
        (#(wrongRight B x (rightMap B Dr z)) / Fintype.card R)) := by
  classical
  have hD : (0 : ℝ) < Fintype.card D := mod_cast Fintype.card_pos
  have h := B.mul_dens_le_of_forall_le_walkRight (a := δ / 2) hlam
    (f := fun u => if u ∈ wrongLeft x z then 1 else 0) (fun v => by split_ifs <;> norm_num)
    (fun v => by split_ifs <;> norm_num) (T := wrongRight B x (rightMap B Dr z)) fun v hv => by
      rw [BipartiteRotationMap.walkRight_apply, Fintype.expect_eq_sum_div_card, sum_boole,
        le_div_iff₀ hD]
      rw [mem_wrongRight, rightWord_rightMap] at hv
      have h₁ : δ * Fintype.card D ≤ 2 * (hammingDist (rightWord B z v) (rightWord B x v) : ℝ) :=
        not_lt.1 fun h => hv (hDr _ (hx.2 v) _ h)
      have h₂ : hammingDist (rightWord B z v) (rightWord B x v) ≤
          #{j | B.neighborLeft v j ∈ wrongLeft x z} := card_le_card fun i hi => by
        simp only [mem_filter, mem_univ, true_and, mem_wrongLeft] at hi ⊢
        exact fun h => hi (congrFun h (B.toRight.symm (v, i)).2)
      have h₂' : (hammingDist (rightWord B z v) (rightWord B x v) : ℝ) ≤
          #{j | B.neighborLeft v j ∈ wrongLeft x z} := mod_cast h₂
      linarith
  have hs : 𝔼 u, (if u ∈ wrongLeft x z then (1 : ℝ) else 0) =
      #(wrongLeft x z) / Fintype.card L := by
    rw [Fintype.expect_eq_sum_div_card, sum_boole, filter_univ_mem]
  rwa [hs] at h

/-- A round in which the input is a list of blocks with errors and erasures. An erroneous block
counts `1` and an erased block counts `1 / 2`. -/
private theorem erasure_round (hlam : B.nontrivialSingularValue ≤ lam)
    {Dr : (D → Option α) → D → α}
    (hDr : ∀ c ∈ CR, ∀ w : D → Option α,
      (2 * #{j | w j ≠ none ∧ w j ≠ some (c j)} + #{j | w j = none} : ℝ) < δ * Fintype.card D →
        Dr w = c)
    (hx : x ∈ code B CL CR) (y : L → Option (D → α)) {T : Finset R}
    (hT : T = wrongRight B x (rightMap B Dr fun p => (y p.1).map fun w => w p.2)) {s : ℝ}
    (hs : s = (#{u | y u ≠ none ∧ y u ≠ some (leftWord x u)} + #{u | y u = none} / 2 : ℝ) /
      Fintype.card L) :
    δ / 2 * (#T / Fintype.card R) ≤
      (1 - lam) * (s * (#T / Fintype.card R)) + lam * √(s * (#T / Fintype.card R)) := by
  classical
  have hD : (0 : ℝ) < Fintype.card D := mod_cast Fintype.card_pos
  let f : L → ℝ := fun u => (if y u ≠ none ∧ y u ≠ some (leftWord x u) then 1 else 0) +
    (if y u = none then 1 else 0) / 2
  have hf (u : L) : 0 ≤ f u ∧ f u ≤ 1 := by
    simp only [f]
    by_cases h : y u = none
    · simp [h]; norm_num
    · by_cases h' : y u = some (leftWord x u) <;> simp [h, h']
  have hfs : 𝔼 u, f u = s := by
    rw [hs, Fintype.expect_eq_sum_div_card]
    simp only [f, sum_add_distrib, ← sum_div, sum_boole]
  have h := B.mul_dens_le_of_forall_le_walkRight (a := δ / 2) hlam (f := f) (fun u => (hf u).1)
    (fun u => (hf u).2) (T := T) fun v hv => by
      rw [BipartiteRotationMap.walkRight_apply, Fintype.expect_eq_sum_div_card, le_div_iff₀ hD]
      rw [hT, mem_wrongRight, rightWord_rightMap] at hv
      set w : D → Option α := rightWord B (fun p => (y p.1).map fun w => w p.2) v with hw
      have h₁ := not_lt.1 fun h => hv (hDr _ (hx.2 v) w h)
      have h₂ : #{j | w j ≠ none ∧ w j ≠ some (rightWord B x v j)} ≤
          #{j | y (B.neighborLeft v j) ≠ none ∧
            y (B.neighborLeft v j) ≠ some (leftWord x (B.neighborLeft v j))} :=
        card_le_card fun j hj => by
          have hj := (mem_filter.1 hj).2
          simp only [hw, rightWord] at hj
          refine mem_filter.2 ⟨mem_univ _, ?_⟩
          simp only [BipartiteRotationMap.neighborLeft]
          refine ⟨fun h => hj.1 (by simp [h]), fun h => hj.2 ?_⟩
          rw [h]; rfl
      have h₃ : #{j | w j = none} = #{j | y (B.neighborLeft v j) = none} :=
        congrArg card (filter_congr fun j _ => by
          simp [hw, rightWord, BipartiteRotationMap.neighborLeft])
      simp only [f, sum_add_distrib, ← sum_div, sum_boole]
      rw [h₃] at h₁
      have h₂' := (Nat.cast_le (α := ℝ)).2 h₂
      linarith
  rwa [hfs] at h

end Round

/-! ### The recursion -/

section Recursion

/-- A sequence of densities with `b t' ≤ c t t' + √(t t')` for consecutive terms `t`, `t'` decreases
geometrically if it starts below `β = (b - 1) / c`. -/
private theorem sqrt_mul_le {t : ℕ → ℝ} {b c σ β : ℝ} (hb : 1 < b) (hβ : 0 < β)
    (hc : c * β = b - 1) (hσ₀ : 0 ≤ σ) (hσ : σ ≤ β) (ht : ∀ i, 0 ≤ t i) (h₀ : t 0 ≤ σ)
    (hstep : ∀ i, b * t (i + 1) ≤ c * (t i * t (i + 1)) + √(t i * t (i + 1))) (i : ℕ) :
    √(t i) * ((1 - σ / β) * b ^ i + σ / β) ≤ √σ := by
  have hσβ : σ / β ≤ 1 := (div_le_one hβ).2 hσ
  have hσβ₀ : 0 ≤ σ / β := by positivity
  have hc₀ : 0 ≤ c := by
    by_contra! h
    nlinarith
  induction i with
  | zero => simpa using Real.sqrt_le_sqrt h₀
  | succ i ih =>
    have hr := Real.sqrt_nonneg (t (i + 1))
    rcases hr.eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul]; positivity
    have hq : 1 ≤ (1 - σ / β) * b ^ i + σ / β := by
      have := one_le_pow₀ hb.le (n := i)
      nlinarith
    set q := (1 - σ / β) * b ^ i + σ / β with hqdef
    have hti := Real.sq_sqrt (ht i)
    have hti' := Real.sq_sqrt (ht (i + 1))
    have hsi := Real.sqrt_nonneg (t i)
    have hσs := Real.sq_sqrt hσ₀
    have hσn := Real.sqrt_nonneg σ
    have h₁ : √(t (i + 1)) * (b - c * t i) ≤ √(t i) := by
      have h := hstep i
      rw [Real.sqrt_mul (ht i)] at h
      refine le_of_mul_le_mul_right ?_ hpos
      rw [show √(t (i + 1)) * (b - c * t i) * √(t (i + 1)) =
        (b - c * t i) * √(t (i + 1)) ^ 2 by ring, hti']
      linarith
    have h₂ : t i * q ≤ σ := by
      have h₃ : √(t i) ≤ √σ := by nlinarith
      nlinarith
    have h₄ : q * (√(t (i + 1)) * (b - c * t i)) ≤ √σ :=
      (mul_le_mul_of_nonneg_left h₁ (by linarith)).trans (by linarith)
    have h₅ : (1 - σ / β) * b ^ (i + 1) + σ / β = b * q - c * σ := by
      have : c * σ = (b - 1) * (σ / β) := by rw [← hc]; field_simp
      rw [this, hqdef, pow_succ]; ring
    rw [h₅]
    have h₆ : c * (t i * q) ≤ c * σ := mul_le_mul_of_nonneg_left h₂ hc₀
    nlinarith [mul_le_mul_of_nonneg_left h₆ hr]

/-- The two kinds of round give the same recursion after the densities on the right are multiplied
by `δ / θ`. Here `r = √(θ / δ)`. -/
private theorem rescale_left {lam δ r s t : ℝ} (hlam : 0 < lam) (hr : 0 < r)
    (h : δ * r ^ 2 / 2 * t ≤ (1 - lam) * (s * t) + lam * √(s * t)) :
    δ * r / (2 * lam) * t ≤
      (1 - lam) / lam * r * (s * (1 / r ^ 2) * t) + √(s * (1 / r ^ 2) * t) := by
  have : √(s * (1 / r ^ 2) * t) = √(s * t) / r := by
    rw [show s * (1 / r ^ 2) * t = s * t / r ^ 2 by ring, Real.sqrt_div' _ (by positivity),
      Real.sqrt_sq hr.le]
  rw [this]
  have key : (1 - lam) / lam * r * (s * (1 / r ^ 2) * t) + √(s * t) / r -
      δ * r / (2 * lam) * t =
        ((1 - lam) * (s * t) + lam * √(s * t) - δ * r ^ 2 / 2 * t) / (lam * r) := by
    field_simp
  have := div_nonneg (sub_nonneg.2 h) (mul_pos hlam hr).le
  linarith

private theorem rescale_right {lam δ r s t : ℝ} (hlam : 0 < lam) (hr : 0 < r)
    (h : δ / 2 * t ≤ (1 - lam) * (s * t) + lam * √(s * t)) :
    δ * r / (2 * lam) * (t * (1 / r ^ 2)) ≤
      (1 - lam) / lam * r * (s * (t * (1 / r ^ 2))) + √(s * (t * (1 / r ^ 2))) := by
  have : √(s * (t * (1 / r ^ 2))) = √(s * t) / r := by
    rw [show s * (t * (1 / r ^ 2)) = s * t / r ^ 2 by ring, Real.sqrt_div' _ (by positivity),
      Real.sqrt_sq hr.le]
  rw [this]
  have key : (1 - lam) / lam * r * (s * (t * (1 / r ^ 2))) + √(s * t) / r -
      δ * r / (2 * lam) * (t * (1 / r ^ 2)) =
        ((1 - lam) * (s * t) + lam * √(s * t) - δ / 2 * t) / (lam * r) := by
    field_simp
  have := div_nonneg (sub_nonneg.2 h) (mul_pos hlam hr).le
  linarith

private theorem parameters {lam θ δ β : ℝ} (hlam : 0 < lam) (hlam₁ : lam < 1) (hθ : 0 < θ)
    (hδ : 0 < δ) (hθδ : 2 * lam < √(θ * δ)) (hβ : β = (δ / 2 - lam * √(δ / θ)) / (1 - lam)) :
    0 < √(θ / δ) ∧ θ = δ * √(θ / δ) ^ 2 ∧ 1 / √(θ / δ) ^ 2 = δ / θ ∧
      δ * √(θ / δ) / (2 * lam) = √(θ * δ) / (2 * lam) ∧ 1 < √(θ * δ) / (2 * lam) ∧ 0 < β ∧
      (1 - lam) / lam * √(θ / δ) * β = √(θ * δ) / (2 * lam) - 1 := by
  have hr : 0 < √(θ / δ) := Real.sqrt_pos.2 (by positivity)
  have hr2 : √(θ / δ) ^ 2 = θ / δ := Real.sq_sqrt (by positivity)
  have h₁ : √(θ * δ) = δ * √(θ / δ) := by
    rw [show θ * δ = δ ^ 2 * (θ / δ) by field_simp, Real.sqrt_mul (by positivity),
      Real.sqrt_sq hδ.le]
  have h₂ : √(δ / θ) = 1 / √(θ / δ) := by
    rw [← Real.sqrt_one, ← Real.sqrt_div zero_le_one, one_div_div]
  have h₃ : 0 < 1 - lam := by linarith
  rw [h₁] at hθδ
  refine ⟨hr, by rw [hr2]; field_simp, by rw [hr2, one_div_div], by rw [h₁], ?_, ?_, ?_⟩
  · rw [h₁, lt_div_iff₀ (by positivity)]; linarith
  · rw [hβ, h₂]
    refine div_pos ?_ h₃
    rw [sub_pos, mul_one_div, div_lt_div_iff₀ hr two_pos]
    linarith
  · rw [hβ, h₂, h₁]
    field_simp

/-- If the recursion has reached a power of `b` above `(β √(σ N) - σ) / (β - σ)`, then `N t < 1`. -/
private theorem mul_lt_one_of_lt_pow {t b σ β N : ℝ} {k : ℕ} (ht : 0 ≤ t) (hσ₀ : 0 < σ)
    (hσ : σ < β) (hN : 0 ≤ N) (hb : 0 < b)
    (h : √t * ((1 - σ / β) * b ^ k + σ / β) ≤ √σ)
    (hk : (β * √(σ * N) - σ) / (β - σ) < b ^ k) : t * N < 1 := by
  have hβ : 0 < β := hσ₀.trans hσ
  have hq : √(σ * N) < (1 - σ / β) * b ^ k + σ / β := by
    rw [div_lt_iff₀ (by linarith)] at hk
    have : (1 - σ / β) * b ^ k + σ / β = (b ^ k * (β - σ) + σ) / β := by field_simp
    rw [this, lt_div_iff₀ hβ]
    linarith
  have hroot : √(t * N) * √(σ * N) < √(σ * N) ∨ √(σ * N) = 0 := by
    rcases (Real.sqrt_nonneg (σ * N)).eq_or_lt with h0 | h0
    · exact .inr h0.symm
    refine .inl ?_
    have hN' : 0 < √N := Real.sqrt_pos.2 (hN.lt_of_ne fun hn => by
      rw [← hn, mul_zero, Real.sqrt_zero] at h0; exact h0.false)
    rw [Real.sqrt_mul ht]
    rcases (Real.sqrt_nonneg t).eq_or_lt with h1 | h1
    · rw [← h1, zero_mul, zero_mul]; exact h0
    calc √t * √N * √(σ * N) < √t * √N * ((1 - σ / β) * b ^ k + σ / β) := by gcongr
      _ = √t * ((1 - σ / β) * b ^ k + σ / β) * √N := by ring
      _ ≤ √σ * √N := by gcongr
      _ = √(σ * N) := (Real.sqrt_mul hσ₀.le N).symm
  rcases hroot with h1 | h1
  · have h2 : √(t * N) < 1 := by
      by_contra! h3
      nlinarith [Real.sqrt_nonneg (σ * N)]
    rwa [Real.sqrt_lt' one_pos, one_pow] at h2
  · have : N = 0 := by
      rcases mul_eq_zero.1 ((Real.sqrt_eq_zero (by positivity)).1 h1) with h2 | h2
      · exact absurd h2 hσ₀.ne'
      · exact h2
    rw [this, mul_zero]; exact one_pos

end Recursion

/-! ### Convergence -/

section Convergence

variable [Fintype L] [Fintype R] [Fintype D] [Nonempty D] [DecidableEq α]
  {B : BipartiteRotationMap L R D} {CL CR : Set (D → α)} {lam θ δ β σ : ℝ} {x : L × D → α}
  {Dl Dr : (D → α) → D → α}

/-- The density of the vertices, on the side decoded in round `i`, at which `z` is wrong. The
densities on the right are scaled. -/
private noncomputable def density (B : BipartiteRotationMap L R D) (x : L × D → α) (r : ℝ) (i : ℕ)
    (z : L × D → α) : ℝ :=
  if Even i then #(wrongRight B x z) / Fintype.card R * (1 / r ^ 2)
  else #(wrongLeft x z) / Fintype.card L

omit [Nonempty D] in
private theorem density_nonneg (r : ℝ) (i : ℕ) (z : L × D → α) : 0 ≤ density B x r i z := by
  rw [density]; split_ifs <;> positivity

private theorem density_step (hlam : B.nontrivialSingularValue ≤ lam) (hlam₀ : 0 < lam)
    {r : ℝ} (hr : 0 < r)
    (hDl : ∀ c ∈ CL, ∀ w, 2 * (hammingDist w c : ℝ) < δ * r ^ 2 * Fintype.card D → Dl w = c)
    (hDr : ∀ c ∈ CR, ∀ w, 2 * (hammingDist w c : ℝ) < δ * Fintype.card D → Dr w = c)
    (hx : x ∈ code B CL CR) (y : L × D → α) (i : ℕ) :
    δ * r / (2 * lam) * density B x r (i + 1) (iterativeDecode B Dl Dr y (i + 1)) ≤
      (1 - lam) / lam * r * (density B x r i (iterativeDecode B Dl Dr y i) *
        density B x r (i + 1) (iterativeDecode B Dl Dr y (i + 1))) +
      √(density B x r i (iterativeDecode B Dl Dr y i) *
        density B x r (i + 1) (iterativeDecode B Dl Dr y (i + 1))) := by
  by_cases hi : Even i
  · have hi' : ¬Even (i + 1) := by simpa [Nat.even_add_one] using hi
    simp only [density, hi, hi', ite_true, ite_false, iterativeDecode]
    exact rescale_left hlam₀ hr (left_round hlam hDl hx _)
  · have hi' : Even (i + 1) := by simpa [Nat.even_add_one] using hi
    simp only [density, hi, hi', ite_true, ite_false, iterativeDecode]
    exact rescale_right hlam₀ hr (right_round hlam hDr hx _)

/-- A word whose scaled density of wrong vertices is below `1 / |L|` is correct, if round `i` was
on the left or the scaling factor `δ / θ` is at least one. -/
private theorem eq_of_density_mul_lt_one {r : ℝ} {i : ℕ} {z : L × D → α}
    (hi : Odd i ∨ 1 ≤ 1 / r ^ 2) (h : density B x r i z * Fintype.card L < 1) : z = x := by
  rcases isEmpty_or_nonempty L with hL | hL
  · exact funext fun p => isEmptyElim p.1
  have hL' : (0 : ℝ) < Fintype.card L := mod_cast Fintype.card_pos
  rw [density] at h
  split_ifs at h with hev
  · have hr := hi.resolve_left (Nat.not_odd_iff_even.2 hev)
    refine eq_of_wrongRight_eq_empty (B := B) (card_eq_zero.1 (Nat.lt_one_iff.1 ?_))
    rw [← B.card_left_eq_card_right, mul_right_comm, div_mul_cancel₀ _ hL'.ne'] at h
    have : (#(wrongRight B x z) : ℝ) < 1 :=
      (le_mul_of_one_le_right (Nat.cast_nonneg _) hr).trans_lt h
    exact_mod_cast this
  · rw [div_mul_cancel₀ _ hL'.ne'] at h
    exact eq_of_wrongLeft_eq_empty (card_eq_zero.1 (Nat.lt_one_iff.1 (by exact_mod_cast h)))

/-- The first round leaves at most `σ |L|` wrong vertices. -/
private theorem density_one_le (hθ : 0 < θ) (r : ℝ)
    (hDl : ∀ c ∈ CL, ∀ w, 2 * (hammingDist w c : ℝ) < θ * Fintype.card D → Dl w = c)
    (hx : x ∈ code B CL CR) {y : L × D → α} (hσ : 0 ≤ σ)
    (hy : (hammingDist y x : ℝ) ≤ Fintype.card (L × D) * θ / 2 * σ) :
    density B x r 1 (iterativeDecode B Dl Dr y 1) ≤ σ := by
  have hD : (0 : ℝ) < Fintype.card D := mod_cast Fintype.card_pos
  simp only [density, Nat.not_even_one, ite_false, iterativeDecode, Even.zero, ite_true]
  refine div_le_of_le_mul₀ (Nat.cast_nonneg _) hσ ?_
  have h : θ * Fintype.card D / 2 * #(wrongLeft x (leftMap Dl y)) ≤ hammingDist y x := by
    rw [hammingDist_eq_sum_left, Nat.cast_sum, mul_comm, ← nsmul_eq_mul]
    refine (card_nsmul_le_sum _ _ _ fun u hu => ?_).trans
      (sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _)
    rw [mem_wrongLeft, leftWord_leftMap] at hu
    have := not_lt.1 fun h => hu (hDl _ (hx.1 u) _ h)
    linarith
  rw [Fintype.card_prod, Nat.cast_mul] at hy
  refine le_of_mul_le_mul_left ?_ (show 0 < θ * Fintype.card D / 2 by positivity)
  linarith

private theorem sqrt_density_le (hlam : B.nontrivialSingularValue ≤ lam) (hlam₀ : 0 < lam)
    (hlam₁ : lam < 1) (hθ : 0 < θ) (hδ : 0 < δ) (hθδ : 2 * lam < √(θ * δ))
    (hβ : β = (δ / 2 - lam * √(δ / θ)) / (1 - lam)) (hσ₀ : 0 < σ) (hσ : σ ≤ β)
    (hDl : ∀ c ∈ CL, ∀ w, 2 * (hammingDist w c : ℝ) < θ * Fintype.card D → Dl w = c)
    (hDr : ∀ c ∈ CR, ∀ w, 2 * (hammingDist w c : ℝ) < δ * Fintype.card D → Dr w = c)
    (hx : x ∈ code B CL CR) {y : L × D → α}
    (hy : (hammingDist y x : ℝ) ≤ Fintype.card (L × D) * θ / 2 * σ) (i : ℕ) :
    √(density B x √(θ / δ) (i + 1) (iterativeDecode B Dl Dr y (i + 1))) *
      ((1 - σ / β) * (√(θ * δ) / (2 * lam)) ^ i + σ / β) ≤ √σ := by
  obtain ⟨hr, hθr, -, hb, hb₁, hβ₀, hc⟩ := parameters hlam₀ hlam₁ hθ hδ hθδ hβ
  refine sqrt_mul_le (t := fun i =>
    density B x √(θ / δ) (i + 1) (iterativeDecode B Dl Dr y (i + 1))) hb₁ hβ₀ hc hσ₀.le hσ
    (fun _ => density_nonneg _ _ _) (density_one_le hθ _ hDl hx hσ₀.le hy) (fun i => ?_) i
  rw [← hb]
  exact density_step hlam hlam₀ hr (by rwa [← hθr]) hDr hx y (i + 1)

/-- **[Roth2006], Lemma 13.22**: let both local decoders correct fewer than `θ n / 2` errors, and
let `β = (θ / 2 - lam) / (1 - lam)`. If at most `N θ σ / 2` of the `N = n |L|` labels are wrong,
where `0 < σ < β`, then the number of wrong vertices after round `i ≥ 1`, on the side decoded in
that round, decreases exponentially with `i`. -/
theorem card_wrong_iterativeDecode_le (hlam : B.nontrivialSingularValue ≤ lam) (hlam₀ : 0 < lam)
    (hlam₁ : lam < 1) (hθ : 2 * lam < θ) (hβ : β = (θ / 2 - lam) / (1 - lam)) (hσ₀ : 0 < σ)
    (hσ : σ < β)
    (hDl : ∀ c ∈ CL, ∀ w, 2 * (hammingDist w c : ℝ) < θ * Fintype.card D → Dl w = c)
    (hDr : ∀ c ∈ CR, ∀ w, 2 * (hammingDist w c : ℝ) < θ * Fintype.card D → Dr w = c)
    (hx : x ∈ code B CL CR) {y : L × D → α}
    (hy : (hammingDist y x : ℝ) ≤ Fintype.card (L × D) * θ / 2 * σ) {i : ℕ} (hi : 1 ≤ i) :
    ((if Odd i then #(wrongLeft x (iterativeDecode B Dl Dr y i))
        else #(wrongRight B x (iterativeDecode B Dl Dr y i)) : ℕ) : ℝ) ≤
      σ * Fintype.card L / ((1 - σ / β) * (θ / (2 * lam)) ^ (i - 1) + σ / β) ^ 2 ∧
    σ * Fintype.card L / ((1 - σ / β) * (θ / (2 * lam)) ^ (i - 1) + σ / β) ^ 2 ≤
      σ * Fintype.card L / (1 - σ / β) ^ 2 * (2 * lam / θ) ^ (2 * i - 2) := by
  have hθ₀ : 0 < θ := by linarith
  have hβ₀ : 0 < β := hσ₀.trans hσ
  have hσβ : 0 < 1 - σ / β := sub_pos.2 ((div_lt_one hβ₀).2 hσ)
  have hσβ' : 0 < σ / β := by positivity
  have hb : 0 < (θ / (2 * lam)) ^ (i - 1) := by positivity
  refine ⟨?_, ?_⟩
  · have h := sqrt_density_le hlam hlam₀ hlam₁ hθ₀ hθ₀ (by rwa [Real.sqrt_mul_self hθ₀.le])
      (by rw [div_self hθ₀.ne', Real.sqrt_one, mul_one]; exact hβ) hσ₀ hσ.le hDl hDr hx hy (i - 1)
    rw [Nat.sub_add_cancel hi, div_self hθ₀.ne', Real.sqrt_one, Real.sqrt_mul_self hθ₀.le] at h
    have hq : 0 < (1 - σ / β) * (θ / (2 * lam)) ^ (i - 1) + σ / β := by positivity
    have h' := pow_le_pow_left₀ (by positivity) h 2
    rw [mul_pow, Real.sq_sqrt (density_nonneg _ _ _), Real.sq_sqrt hσ₀.le, ← le_div_iff₀
      (by positivity)] at h'
    rcases isEmpty_or_nonempty L with hL | hL
    · have hR : IsEmpty R := Fintype.card_eq_zero_iff.1
        (B.card_left_eq_card_right ▸ Fintype.card_eq_zero)
      simp [Finset.eq_empty_of_isEmpty]
    have hL' : (0 : ℝ) < Fintype.card L := mod_cast Fintype.card_pos
    rw [mul_div_right_comm, ← div_le_iff₀ hL']
    refine le_of_eq_of_le ?_ h'
    rw [density]
    by_cases hev : Even i
    · simp [hev, B.card_left_eq_card_right, Nat.not_odd_iff_even.2 hev]
    · simp [hev, Nat.not_even_iff_odd.1 hev]
  · rw [show 2 * i - 2 = (i - 1) * 2 by omega, pow_mul, ← inv_div θ, inv_pow, inv_pow,
      ← div_eq_mul_inv, div_div, ← mul_pow]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    gcongr
    linarith

/-- **[Roth2006], Proposition 13.23, for two local codes and any sufficient number of rounds**: the
decoder returns the transmitted word after round `ν` as soon as
`(√(θ δ) / (2 lam)) ^ (ν - 1)` exceeds `(β √(σ |L|) - σ) / (β - σ)`. The last round has to be on the
left unless `θ ≤ δ`. For `θ = δ` this is the condition of the book. -/
theorem iterativeDecode_eq_of_lt_pow (hlam : B.nontrivialSingularValue ≤ lam) (hlam₀ : 0 < lam)
    (hlam₁ : lam < 1) (hθ : 0 < θ) (hδ : 0 < δ) (hθδ : 2 * lam < √(θ * δ))
    (hβ : β = (δ / 2 - lam * √(δ / θ)) / (1 - lam)) (hσ₀ : 0 < σ) (hσ : σ < β)
    (hDl : ∀ c ∈ CL, ∀ w, 2 * (hammingDist w c : ℝ) < θ * Fintype.card D → Dl w = c)
    (hDr : ∀ c ∈ CR, ∀ w, 2 * (hammingDist w c : ℝ) < δ * Fintype.card D → Dr w = c)
    (hx : x ∈ code B CL CR) {y : L × D → α}
    (hy : (hammingDist y x : ℝ) ≤ Fintype.card (L × D) * θ / 2 * σ) {ν : ℕ} (hν₁ : 1 ≤ ν)
    (hodd : Odd ν ∨ θ ≤ δ)
    (hν : (β * √(σ * Fintype.card L) - σ) / (β - σ) < (√(θ * δ) / (2 * lam)) ^ (ν - 1)) :
    iterativeDecode B Dl Dr y ν = x := by
  obtain ⟨-, -, hr, -, hb₁, -, -⟩ := parameters hlam₀ hlam₁ hθ hδ hθδ hβ
  have h := sqrt_density_le hlam hlam₀ hlam₁ hθ hδ hθδ hβ hσ₀ hσ.le hDl hDr hx hy (ν - 1)
  rw [Nat.sub_add_cancel hν₁] at h
  refine eq_of_density_mul_lt_one (B := B) (i := ν) (r := √(θ / δ))
    (hodd.imp_right fun h => by rwa [hr, one_le_div hθ]) ?_
  exact mul_lt_one_of_lt_pow (density_nonneg _ _ _) hσ₀ hσ (Nat.cast_nonneg _)
    (by linarith) h hν

private theorem lt_pow_floor_logb {b X : ℝ} (hb : 1 < b) : X < b ^ (⌊Real.logb b X⌋₊ + 1) := by
  rcases le_or_gt X 0 with hX | hX
  · exact hX.trans_lt (by positivity)
  rw [← Real.rpow_natCast, ← Real.logb_lt_iff_lt_rpow hb hX]
  exact_mod_cast Nat.lt_floor_add_one _

/-- **[Roth2006], Proposition 13.23**: with the number of rounds of the book, the decoder corrects
every pattern of at most `N θ σ / 2` errors, for `0 < σ < β = (θ / 2 - lam) / (1 - lam)`.

The book uses the integer floor of a logarithm, which can be negative, and the number of rounds is
then not positive. Here the floor is a natural number, so there are at least two rounds. For a
negative argument `Real.logb` takes the absolute value, and the theorem holds for that number too.
See `iterativeDecode_one_eq` for short codes. -/
theorem iterativeDecode_eq (hlam : B.nontrivialSingularValue ≤ lam) (hlam₀ : 0 < lam)
    (hlam₁ : lam < 1) (hθ : 2 * lam < θ) (hβ : β = (θ / 2 - lam) / (1 - lam)) (hσ₀ : 0 < σ)
    (hσ : σ < β)
    (hDl : ∀ c ∈ CL, ∀ w, 2 * (hammingDist w c : ℝ) < θ * Fintype.card D → Dl w = c)
    (hDr : ∀ c ∈ CR, ∀ w, 2 * (hammingDist w c : ℝ) < θ * Fintype.card D → Dr w = c)
    (hx : x ∈ code B CL CR) {y : L × D → α}
    (hy : (hammingDist y x : ℝ) ≤ Fintype.card (L × D) * θ / 2 * σ) :
    iterativeDecode B Dl Dr y
      (⌊Real.logb (θ / (2 * lam)) ((β * √(σ * Fintype.card L) - σ) / (β - σ))⌋₊ + 2) = x := by
  have hθ₀ : 0 < θ := by linarith
  refine iterativeDecode_eq_of_lt_pow hlam hlam₀ hlam₁ hθ₀ hθ₀ (by rwa [Real.sqrt_mul_self hθ₀.le])
    (by rw [div_self hθ₀.ne', Real.sqrt_one, mul_one]; exact hβ) hσ₀ hσ hDl hDr hx hy (by omega)
    (.inr le_rfl) ?_
  rw [Real.sqrt_mul_self hθ₀.le]
  exact lt_pow_floor_logb ((one_lt_div (by positivity)).2 hθ)

omit [Fintype R] in
/-- **[Roth2006], Proposition 13.23, for short codes**: if `|L| ≤ σ / β ^ 2`, one round suffices.
This round uses the left decoder only, so neither the graph nor the right decoder matters, and `β`
can be any number above `σ`. The source takes `β = (θ / 2 - lam) / (1 - lam)`. -/
theorem iterativeDecode_one_eq (hθ : 0 < θ) (hσ₀ : 0 < σ) (hσ : σ < β)
    (hDl : ∀ c ∈ CL, ∀ w, 2 * (hammingDist w c : ℝ) < θ * Fintype.card D → Dl w = c)
    (hx : x ∈ code B CL CR) {y : L × D → α}
    (hy : (hammingDist y x : ℝ) ≤ Fintype.card (L × D) * θ / 2 * σ)
    (hL : (Fintype.card L : ℝ) ≤ σ / β ^ 2) : iterativeDecode B Dl Dr y 1 = x := by
  have hβ : 0 < β := hσ₀.trans hσ
  have : Finite R := Finite.of_surjective (fun e : L × D => (B.toRight e).1) fun v =>
    ⟨B.toRight.symm (v, Classical.arbitrary D), by simp⟩
  have := Fintype.ofFinite R
  refine eq_of_density_mul_lt_one (B := B) (r := 1) (.inl odd_one) ?_
  calc density B x 1 1 (iterativeDecode B Dl Dr y 1) * Fintype.card L
      ≤ σ * (σ / β ^ 2) := mul_le_mul (density_one_le hθ 1 hDl hx hσ₀.le hy) hL
        (Nat.cast_nonneg _) hσ₀.le
    _ = (σ / β) ^ 2 := by ring
    _ < 1 := pow_lt_one₀ (by positivity) ((div_lt_one hβ).2 hσ) two_ne_zero

/-- **[Roth2006], Proposition 13.25, for any sufficient number of iterations**: the decoder for
errors and erasures returns the transmitted word after iteration `m + 2` as soon as
`(√(θ δ) / (2 lam)) ^ (m + 1)` exceeds `(β √(σ |L|) - σ) / (β - σ)`, if that iteration is on the
left or `θ ≤ δ`. -/
theorem iterativeDecodeErasures_eq_of_lt_pow (hlam : B.nontrivialSingularValue ≤ lam)
    (hlam₀ : 0 < lam) (hlam₁ : lam < 1) (hθ : 0 < θ) (hδ : 0 < δ) (hθδ : 2 * lam < √(θ * δ))
    (hβ : β = (δ / 2 - lam * √(δ / θ)) / (1 - lam)) (hσ₀ : 0 < σ) (hσ : σ < β)
    (hDl : ∀ c ∈ CL, ∀ w, 2 * (hammingDist w c : ℝ) < θ * Fintype.card D → Dl w = c)
    {Dr : (D → Option α) → D → α}
    (hDr : ∀ c ∈ CR, ∀ w : D → Option α,
      (2 * #{j | w j ≠ none ∧ w j ≠ some (c j)} + #{j | w j = none} : ℝ) < δ * Fintype.card D →
        Dr w = c)
    (hx : x ∈ code B CL CR) {y : L → Option (D → α)}
    (hy : (#{u | y u ≠ none ∧ y u ≠ some (leftWord x u)} + #{u | y u = none} / 2 : ℝ) ≤
      σ * Fintype.card L) {m : ℕ} (hodd : Odd m ∨ θ ≤ δ)
    (hm : (β * √(σ * Fintype.card L) - σ) / (β - σ) < (√(θ * δ) / (2 * lam)) ^ (m + 1)) :
    iterativeDecodeErasures B Dl Dr y m = x := by
  obtain ⟨hr, hθr, hr', hb, hb₁, hβ₀, hc⟩ := parameters hlam₀ hlam₁ hθ hδ hθδ hβ
  let D' : (D → α) → D → α := fun w => Dr fun j => some (w j)
  have hD' : ∀ c ∈ CR, ∀ w, 2 * (hammingDist w c : ℝ) < δ * Fintype.card D → D' w = c :=
    fun c hc w hw => hDr c hc _ (by simpa [hammingDist] using hw)
  let z := rightMap B Dr fun p => (y p.1).map fun w => w p.2
  let s : ℝ := (#{u | y u ≠ none ∧ y u ≠ some (leftWord x u)} + #{u | y u = none} / 2 : ℝ) /
    Fintype.card L
  let t : ℕ → ℝ
    | 0 => s
    | i + 1 => density B x √(θ / δ) i (iterativeDecode B Dl D' z i)
  have ht (i : ℕ) : 0 ≤ t i := by
    cases i with
    | zero => positivity
    | succ i => exact density_nonneg _ _ _
  have hstep (i : ℕ) : √(θ * δ) / (2 * lam) * t (i + 1) ≤
      (1 - lam) / lam * √(θ / δ) * (t i * t (i + 1)) + √(t i * t (i + 1)) := by
    rw [← hb]
    cases i with
    | zero =>
      have h := rescale_right hlam₀ hr (erasure_round hlam hDr hx y (T := wrongRight B x z) rfl rfl)
      simpa [t, density, iterativeDecode, s] using h
    | succ i => exact density_step hlam hlam₀ hr (by rwa [← hθr]) hD' hx z i
  have h := sqrt_mul_le hb₁ hβ₀ hc hσ₀.le hσ.le ht
    (div_le_of_le_mul₀ (Nat.cast_nonneg _) hσ₀.le hy) hstep (m + 1)
  exact eq_of_density_mul_lt_one (B := B) (i := m) (r := √(θ / δ))
    (hodd.imp_right fun h => by rwa [hr', one_le_div hθ])
    (mul_lt_one_of_lt_pow (ht (m + 1)) hσ₀ hσ (Nat.cast_nonneg _) (by linarith) h hm)

/-- **[Roth2006], Proposition 13.25**: let `t` of the blocks be wrong and `ρ` be erased, with
`t + ρ / 2 ≤ σ |L|` and `0 < σ < β = (δ / 2 - lam √(δ / θ)) / (1 - lam)`. Then the decoder of
Figure 13.5 returns the transmitted word with the number `ν = 2 ⌊log …⌋ + 3` of iterations in the
book, where the logarithm has base `θ δ / (4 lam ^ 2)`. Iteration `ν` is the word with
index `ν - 2` here.

As in `iterativeDecode_eq`, the floor is a natural number, so that `ν ≥ 3`. The book
also allows `ν = 1` if `|L| ≤ σ / β ^ 2`. Iteration `1` leaves the input as it is, so this is right
only if no block is erased. -/
theorem iterativeDecodeErasures_eq (hlam : B.nontrivialSingularValue ≤ lam)
    (hlam₀ : 0 < lam) (hlam₁ : lam < 1) (hθ : 0 < θ) (hδ : 0 < δ) (hθδ : 2 * lam < √(θ * δ))
    (hβ : β = (δ / 2 - lam * √(δ / θ)) / (1 - lam)) (hσ₀ : 0 < σ) (hσ : σ < β)
    (hDl : ∀ c ∈ CL, ∀ w, 2 * (hammingDist w c : ℝ) < θ * Fintype.card D → Dl w = c)
    {Dr : (D → Option α) → D → α}
    (hDr : ∀ c ∈ CR, ∀ w : D → Option α,
      (2 * #{j | w j ≠ none ∧ w j ≠ some (c j)} + #{j | w j = none} : ℝ) < δ * Fintype.card D →
        Dr w = c)
    (hx : x ∈ code B CL CR) {y : L → Option (D → α)}
    (hy : (#{u | y u ≠ none ∧ y u ≠ some (leftWord x u)} + #{u | y u = none} / 2 : ℝ) ≤
      σ * Fintype.card L) {ν : ℕ}
    (hν : ν = 2 * ⌊Real.logb (θ * δ / (4 * lam ^ 2))
      ((β * √(σ * Fintype.card L) - σ) / (β - σ))⌋₊ + 3) :
    iterativeDecodeErasures B Dl Dr y (ν - 2) = x := by
  have hsq : (√(θ * δ) / (2 * lam)) ^ 2 = θ * δ / (4 * lam ^ 2) := by
    rw [div_pow, Real.sq_sqrt (by positivity)]; ring
  have hb : 1 < √(θ * δ) / (2 * lam) := (one_lt_div (by positivity)).2 hθδ
  refine iterativeDecodeErasures_eq_of_lt_pow hlam hlam₀ hlam₁ hθ hδ hθδ hβ hσ₀ hσ hDl hDr hx hy
    (.inl ⟨⌊Real.logb (θ * δ / (4 * lam ^ 2))
      ((β * √(σ * Fintype.card L) - σ) / (β - σ))⌋₊, by omega⟩) ?_
  rw [hν, show ∀ k : ℕ, 2 * k + 3 - 2 + 1 = 2 * (k + 1) by omega, pow_mul, hsq]
  exact lt_pow_floor_logb (by rw [← hsq]; exact one_lt_pow₀ hb two_ne_zero)

end Convergence

end Cslib.BipartiteTanner
