/-
Copyright (c) 2026 Dan Borkhus, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dan Borkhus, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Polynomial.Modular
public import CslibFrontier.Computability.MCSP.SharpMagnification.ExplicitExpanderWalkHash
public import CslibFrontier.Computability.MCSP.SharpMagnification.HighGirthDetector
public import CslibFrontier.Crypto.Protocols.Cipher.LubyRackoff.Polynomial
import CslibFrontier.Computability.MCSP.SharpMagnification.PolylogPerm
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Probability.StatisticalDistance.UniformMod
import CslibFrontier.Probability.UniformEmbedding
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Expander-Walk Amplification of Polynomial Feistel Permutations

Composing `t` independent 3-round Luby–Rackoff permutations over `ZMod p × ZMod p` consumes
`O(r * t * log p)` random bits (`PolylogPerm.lean`). Following Kaplan–Naor–Reingold (2009) and
Chen–Li–Yang (CCC 2022, ECCC TR22-086, Section 3.4), sampling the `t` round-key tuples along a
random walk on the explicit lazy shear-translation expander `(shearTranslation (2 ^ w₀)).lazy`
reduces the seed length from `O(r * t * log p)` to `O(r * log n + t)` bits while preserving
exponentially small `k`-tuple error.

At `r = 48 * ℓ * L ^ 2` and `t = O(r * L + ℓ)` with `ℓ ≤ L ^ 2 / (1280 * LL)`, this yields total
seed length `O(ℓ * L ^ 3) = o(L ^ 5)`, matching the `o(log ^ 5 n)` seed budget required for the
literal `1 / 5` exponent in CLY22 Theorems 3.9, 4.1, and 4.5.

## Main definitions

* `Cslib.MCSP.SharpMagnification.walkPerm`: composition of a family of permutations at the odd
  vertices `1, 3, …, 2 * t - 1` of a `2 * t`-step walk on a `RotationMap`.
* `Cslib.MCSP.SharpMagnification.feistelWalkVertexWidth`,
  `Cslib.MCSP.SharpMagnification.feistelWalkSeedLen`,
  `Cslib.MCSP.SharpMagnification.feistelWalkPerm`: explicit binary-seeded expander-walk Feistel
  permutation on `ZMod p × ZMod p`.
* `Cslib.MCSP.SharpMagnification.feistelWalkPermEval`: polynomial-time executable evaluator for
  `feistelWalkPerm` reusing `lazyShearWalkVertices` and `Polynomial.evalCoeffListMod`.

## Main results

* `Cslib.MCSP.SharpMagnification.expanderWalkPerm_event_prob_le`: general expander-walk
  amplification bound for any permutation family whose forward and inverse single-step action on
  `V` is `δ`-close to uniform.
* `Cslib.MCSP.SharpMagnification.feistel3_symm_eq_conj`: inverse symmetry of 3-round Feistel over
  any additive group.
* `Cslib.MCSP.SharpMagnification.vertexFeistelPerm_tuple_dist_le`: single-step forward and inverse
  `k`-tuple statistical distance bound for `vertexFeistelPerm`.
* `Cslib.MCSP.SharpMagnification.feistelWalkPerm_eulerian_prob_le`: Eulerian miss bound for
  `feistelWalkPerm` with seed length `6 * rPoly * chunk + 8 * t`.
* `Cslib.MCSP.SharpMagnification.feistelWalkPermEval_cast_eq` and
  `Cslib.MCSP.SharpMagnification.computableInPolyTime_feistelWalkPermEval`: exact pointwise
  agreement and polynomial-time computability of `feistelWalkPermEval`.

## References

* L. Chen, J. Li, and T. Yang, *Extremely Efficient Constructions of Hash Functions, with
  Applications to Hardness Magnification and PRFs*, CCC 2022 (LIPIcs Vol. 234, ECCC TR22-086),
  Section 3.4.
* E. Kaplan, M. Naor, and O. Reingold, *Derandomized Constructions of k-Wise (Almost) Independent
  Permutations*, Algorithmica 55 (2009), 113–133.
-/

public section

namespace Cslib.MCSP.SharpMagnification

open Cslib.BitString Cslib.Crypto.LubyRackoff Cslib.Probability Cslib.RotationMap
open Finset Turing.MultiTapeTM
open scoped BigOperators ENNReal Cslib.Probability.PMF

/-! ### Section 1: Expander-walk amplification of approximately-uniform permutations -/

section ExpanderWalkPermCore

variable {S D V : Type*}

/-- Action of a permutation `σ : Equiv.Perm D` on `k`-tuples of distinct elements `Fin k ↪ D`. -/
@[expose] def embPerm {k : ℕ} {D : Type*} (σ : Equiv.Perm D) : Equiv.Perm (Fin k ↪ D) where
  toFun y := y.trans σ.toEmbedding
  invFun y := y.trans σ.symm.toEmbedding
  left_inv y := by ext i; simp
  right_inv y := by ext i; simp

/-- Applying `embPerm σ` composes the embedding with `σ`. -/
@[simp, scoped grind =]
theorem embPerm_apply {k : ℕ} {D : Type*} (σ : Equiv.Perm D) (y : Fin k ↪ D) :
    embPerm σ y = y.trans σ.toEmbedding := rfl

/-- The inverse of `embPerm σ` is `embPerm σ.symm`. -/
@[simp, scoped grind =]
theorem embPerm_symm {k : ℕ} {D : Type*} (σ : Equiv.Perm D) :
    (embPerm (k := k) σ).symm = embPerm σ.symm := rfl

/-- `embPerm` preserves permutation composition. -/
@[simp, scoped grind =]
theorem embPerm_mul {k : ℕ} {D : Type*} (σ₁ σ₂ : Equiv.Perm D) :
    embPerm (k := k) (σ₁ * σ₂) = embPerm σ₁ * embPerm σ₂ := by
  ext y i
  rfl

/-- `embPerm` sends the identity permutation to the identity. -/
@[simp, scoped grind =]
theorem embPerm_one {k : ℕ} {D : Type*} : embPerm (k := k) (1 : Equiv.Perm D) = 1 := by
  ext y i
  rfl

/-- Composition of `t` permutations sampled at the odd vertices `1, 3, …, 2 * t - 1` of a
`2 * t`-step walk on `G`. -/
@[expose] def walkPerm (G : RotationMap S D) (π : S → Equiv.Perm V) :
    (t : ℕ) → S × (Fin (2 * t) → D) → Equiv.Perm V
  | 0, _ => 1
  | t + 1, (s₀, steps) =>
    let s₁ := G.neighbor s₀ (steps ⟨0, by omega⟩)
    let s₂ := G.neighbor s₁ (steps ⟨1, by omega⟩)
    let rest : Fin (2 * t) → D := fun i => steps ⟨i.val + 2, by omega⟩
    walkPerm G π t (s₂, rest) * π s₁

/-- A length-`0` walk permutation is the identity. -/
@[simp, scoped grind =]
theorem walkPerm_zero (G : RotationMap S D) (π : S → Equiv.Perm V)
    (p : S × (Fin (2 * 0) → D)) : walkPerm G π 0 p = 1 := rfl

/-- Dropping the first two steps of a `2 * (t + 1)`-step walk shifts `walkAt` by `2`. -/
private theorem walkAt_dropTwo (G : RotationMap S D) {t : ℕ} (s₀ : S)
    (steps : Fin (2 * (t + 1)) → D) (i : ℕ) :
    let s₁ := G.neighbor s₀ (steps ⟨0, by omega⟩)
    let s₂ := G.neighbor s₁ (steps ⟨1, by omega⟩)
    let rest : Fin (2 * t) → D := fun j => steps ⟨j.val + 2, by omega⟩
    G.walkAt (s₂, rest) i = G.walkAt (s₀, steps) (i + 2) := by
  intro s₁ s₂ rest
  induction i with
  | zero =>
    have h1 : G.walkAt (s₀, steps) 1 = s₁ :=
      G.walkAt_succ_of_lt (s₀, steps) (i := 0) (by omega)
    have h2 : G.walkAt (s₀, steps) 2 = s₂ := by
      rw [G.walkAt_succ_of_lt (s₀, steps) (i := 1) (by omega), h1]
    exact h2.symm
  | succ i ih =>
    by_cases h : i < 2 * t
    · rw [G.walkAt_succ_of_lt _ h, ih,
        G.walkAt_succ_of_lt (s₀, steps) (by omega : i + 2 < 2 * (t + 1))]
    · rw [G.walkAt_succ_of_le _ (Nat.not_lt.mp h), ih,
        G.walkAt_succ_of_le (s₀, steps) (by omega : 2 * (t + 1) ≤ i + 2)]

/-- `walkPerm G π t p` applies `π (G.walkAt p 1), π (G.walkAt p 3), …, π (G.walkAt p (2*t - 1))`
from left to right. -/
theorem walkPerm_apply_eq_foldl (G : RotationMap S D) (π : S → Equiv.Perm V) (t : ℕ)
    (p : S × (Fin (2 * t) → D)) (x : V) :
    walkPerm G π t p x =
      (List.range t).foldl (fun acc j => π (G.walkAt p (2 * j + 1)) acc) x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    rcases p with ⟨s₀, steps⟩
    let s₁ := G.neighbor s₀ (steps ⟨0, by omega⟩)
    let s₂ := G.neighbor s₁ (steps ⟨1, by omega⟩)
    let rest : Fin (2 * t) → D := fun j => steps ⟨j.val + 2, by omega⟩
    have hs₁ : G.walkAt (s₀, steps) 1 = s₁ :=
      G.walkAt_succ_of_lt (s₀, steps) (i := 0) (by omega)
    rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map, hs₁]
    change walkPerm G π t (s₂, rest) (π s₁ x) = _
    rw [ih (s₂, rest) (π s₁ x)]
    have hfold (l : List ℕ) : ∀ acc : V,
        l.foldl (fun a j => π (G.walkAt (s₂, rest) (2 * j + 1)) a) acc =
          l.foldl (fun a j => π (G.walkAt (s₀, steps) (2 * (j + 1) + 1)) a) acc := by
      induction l with
      | nil => intro _; rfl
      | cons j js ihL =>
        intro acc
        simp only [List.foldl_cons]
        have hshift := walkAt_dropTwo G s₀ steps (2 * j + 1)
        dsimp only at hshift
        rw [hshift, show 2 * j + 1 + 2 = 2 * (j + 1) + 1 by omega]
        exact ihL _
    exact hfold (List.range t) (π s₁ x)

/-- `embPerm` commutes with `walkPerm`. -/
theorem embPerm_walkPerm {k : ℕ} (G : RotationMap S D) (π : S → Equiv.Perm V) (t : ℕ)
    (p : S × (Fin (2 * t) → D)) :
    embPerm (k := k) (walkPerm G π t p) = walkPerm G (fun s => embPerm (π s)) t p := by
  induction t with
  | zero => exact embPerm_one
  | succ t ih =>
    rcases p with ⟨s₀, steps⟩
    simp only [walkPerm, embPerm_mul, ih]

/-- Squared `L²` norm of `F : S → V → ℝ`, averaged over `S` and summed over `V`. -/
@[expose] noncomputable def sqNorm [Fintype S] [Fintype V] (F : S → V → ℝ) : ℝ :=
  ∑ x : V, 𝔼 s : S, (F s x) ^ 2

private theorem sqNorm_nonneg [Fintype S] [Fintype V] (F : S → V → ℝ) : 0 ≤ sqNorm F :=
  sum_nonneg fun _ _ => expect_nonneg fun _ _ => sq_nonneg _

/-- Average of `F` over the seed space `S`, as a function on `V`. -/
private noncomputable def meanS [Fintype S] (F : S → V → ℝ) (x : V) : ℝ :=
  𝔼 s : S, F s x

/-- Component of `F` constant in `S`. -/
private noncomputable def parS [Fintype S] (F : S → V → ℝ) (_ : S) (x : V) : ℝ :=
  meanS F x

/-- Component of `F` orthogonal to constants in `S`. -/
private noncomputable def perpS [Fintype S] (F : S → V → ℝ) (s : S) (x : V) : ℝ :=
  F s x - meanS F x

private theorem sqNorm_parS [Fintype S] [Nonempty S] [Fintype V] (F : S → V → ℝ) :
    sqNorm (parS F) = ∑ x : V, (meanS F x) ^ 2 := by
  simp [sqNorm, parS]

private theorem expect_perpS [Fintype S] [Nonempty S] (F : S → V → ℝ) (x : V) :
    𝔼 s : S, perpS F s x = 0 := by
  simp [perpS, meanS, expect_sub_distrib]

private theorem sqNorm_eq_par_add_perp [Fintype S] [Nonempty S] [Fintype V] (F : S → V → ℝ) :
    sqNorm F = sqNorm (parS F) + sqNorm (perpS F) := by
  rw [sqNorm, sqNorm_parS, sqNorm, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  have h0 : 𝔼 s : S, perpS F s x = 0 := expect_perpS F x
  have hexp : 𝔼 s : S, (F s x) ^ 2 =
      𝔼 s : S, ((meanS F x) ^ 2 + 2 * meanS F x * perpS F s x + (perpS F s x) ^ 2) :=
    expect_congr rfl fun s _ => by simp only [perpS]; ring
  rw [hexp, expect_add_distrib, expect_add_distrib, Fintype.expect_const, ← mul_expect, h0]
  ring

private theorem sqNorm_parS_le [Fintype S] [Nonempty S] [Fintype V] (F : S → V → ℝ) :
    sqNorm (parS F) ≤ sqNorm F := by
  linarith [sqNorm_eq_par_add_perp F, sqNorm_nonneg (perpS F)]

/-- Apply the random-walk operator `G.walk` in the `S` coordinate. -/
@[expose] noncomputable def applyWalk [Fintype D] (G : RotationMap S D) (F : S → V → ℝ)
    (s : S) (x : V) : ℝ :=
  G.walk (fun s' => F s' x) s

/-- Apply the permutation family `π` in the `V` coordinate. -/
@[expose] def applyPerm (π : S → Equiv.Perm V) (F : S → V → ℝ) (s : S) (x : V) : ℝ :=
  F s (π s x)

/-- One symmetric expander-walk amplification step `W ∘ Π ∘ W`. -/
@[expose] noncomputable def stepOp [Fintype D] (G : RotationMap S D) (π : S → Equiv.Perm V)
    (F : S → V → ℝ) : S → V → ℝ :=
  applyWalk G (applyPerm π (applyWalk G F))

private theorem sqNorm_applyPerm [Fintype S] [Fintype V] (π : S → Equiv.Perm V) (F : S → V → ℝ) :
    sqNorm (applyPerm π F) = sqNorm F := by
  simp only [sqNorm, applyPerm]
  rw [← expect_sum_comm, ← expect_sum_comm]
  refine expect_congr rfl fun s _ => Equiv.sum_comp (π s) fun y => (F s y) ^ 2

private theorem sqNorm_applyWalk_le [Fintype S] [Nonempty S] [Fintype D] [Nonempty D] [Fintype V]
    (G : RotationMap S D) (F : S → V → ℝ) :
    sqNorm (applyWalk G F) ≤
      G.spectralExpansion ^ 2 * sqNorm F + (1 - G.spectralExpansion ^ 2) * sqNorm (parS F) := by
  have hwalk_eq (s : S) (x : V) :
      applyWalk G F s x = meanS F x + G.walk (fun s' => perpS F s' x) s := by
    have hsplit : (fun s' => F s' x) = (fun _ => meanS F x) + (fun s' => perpS F s' x) := by
      funext s'; simp [perpS]
    simp only [applyWalk, hsplit, map_add, G.walk_const, Pi.add_apply]
  have hperp0 (x : V) : 𝔼 s : S, G.walk (fun s' => perpS F s' x) s = 0 :=
    G.expect_walk_eq_zero (expect_perpS F x)
  have hpyth : sqNorm (applyWalk G F) =
      sqNorm (parS F) + ∑ x : V, 𝔼 s : S, (G.walk (fun s' => perpS F s' x) s) ^ 2 := by
    rw [sqNorm, sqNorm_parS, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    have hexp : 𝔼 s : S, (applyWalk G F s x) ^ 2 =
        𝔼 s : S, ((meanS F x) ^ 2 + 2 * meanS F x * G.walk (fun s' => perpS F s' x) s +
          (G.walk (fun s' => perpS F s' x) s) ^ 2) :=
      expect_congr rfl fun s _ => by rw [hwalk_eq s x]; ring
    rw [hexp, expect_add_distrib, expect_add_distrib, Fintype.expect_const, ← mul_expect, hperp0]
    ring
  have hspec : ∑ x : V, 𝔼 s : S, (G.walk (fun s' => perpS F s' x) s) ^ 2 ≤
      G.spectralExpansion ^ 2 * sqNorm (perpS F) := by
    rw [sqNorm, mul_sum]
    exact sum_le_sum fun x _ => G.expect_walk_sq_le_spectralExpansion_sq_mul (expect_perpS F x)
  nlinarith [sqNorm_eq_par_add_perp F]

/-- Schur's test for the permutation averaging operator `g ↦ (x ↦ 𝔼 s, g (π s x))`:
when both `π s x` and `(π s).symm x` are within statistical distance `δ` of uniform on `V`,
every zero-sum function `g : V → ℝ` contracts in `ℓ²` by at most `2 * δ`. -/
theorem sum_sq_meanPerm_le_of_dist_le [Fintype S] [Nonempty S] [Fintype V] [Nonempty V]
    (π : S → Equiv.Perm V) {δ : ℝ} (hδ : 0 ≤ δ)
    (hfwd : ∀ x : V,
      dist ((PMF.uniformOfFintype S).map fun s => π s x) (PMF.uniformOfFintype V) ≤ δ)
    (hinv : ∀ x : V,
      dist ((PMF.uniformOfFintype S).map fun s => (π s).symm x) (PMF.uniformOfFintype V) ≤ δ)
    {g : V → ℝ} (hg : ∑ x : V, g x = 0) :
    ∑ x : V, (𝔼 s : S, g (π s x)) ^ 2 ≤ (2 * δ) ^ 2 * ∑ x : V, (g x) ^ 2 := by
  classical
  let K (x y : V) : ℝ := (((PMF.uniformOfFintype S).map fun s => π s x) y).toReal
  let A (x y : V) : ℝ := K x y - (Fintype.card V : ℝ)⁻¹
  have hK_eq (x y : V) :
      K x y = ((Finset.univ.filter fun s : S => π s x = y).card : ℝ) / Fintype.card S := by
    dsimp only [K]
    rw [PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum fun s _ => by split_ifs <;> simp [PMF.uniformOfFintype_apply]]
    rw [← sum_boole, sum_div]
    refine sum_congr rfl fun s _ => ?_
    by_cases h : π s x = y
    · simp [h, PMF.uniformOfFintype_apply, div_eq_mul_inv]
    · simp [h, Ne.symm h]
  have hK_symm (x y : V) :
      K x y = (((PMF.uniformOfFintype S).map fun s => (π s).symm y) x).toReal := by
    rw [hK_eq, PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum fun s _ => by split_ifs <;> simp [PMF.uniformOfFintype_apply]]
    rw [← sum_boole, sum_div]
    refine sum_congr rfl fun s _ => ?_
    have hiff : π s x = y ↔ (π s).symm y = x := by
      constructor
      · intro h; rw [← h, Equiv.symm_apply_apply]
      · intro h; rw [← h, Equiv.apply_symm_apply]
    by_cases h : π s x = y
    · simp [h, hiff.mp h, PMF.uniformOfFintype_apply, div_eq_mul_inv]
    · have h' : (π s).symm y ≠ x := mt hiff.mpr h
      simp [h, Ne.symm h']
  have hrow (x : V) : ∑ y : V, |A x y| ≤ 2 * δ := by
    have hd := hfwd x
    rw [Probability.PMF.dist_eq] at hd
    have heq : ∑ y : V, |A x y| =
        ∑ y : V, |(((PMF.uniformOfFintype S).map fun s => π s x) y).toReal -
          (PMF.uniformOfFintype V y).toReal| :=
      sum_congr rfl fun y _ => by
        simp [A, K, PMF.uniformOfFintype_apply, ENNReal.toReal_inv]
    linarith
  have hcol (y : V) : ∑ x : V, |A x y| ≤ 2 * δ := by
    have hd := hinv y
    rw [Probability.PMF.dist_eq] at hd
    have heq : ∑ x : V, |A x y| =
        ∑ x : V, |(((PMF.uniformOfFintype S).map fun s => (π s).symm y) x).toReal -
          (PMF.uniformOfFintype V x).toReal| :=
      sum_congr rfl fun x _ => by
        simp [A, hK_symm x y, PMF.uniformOfFintype_apply, ENNReal.toReal_inv]
    linarith
  have hmean (x : V) : 𝔼 s : S, g (π s x) = ∑ y : V, A x y * g y := by
    have h1 : 𝔼 s : S, g (π s x) = ∑ y : V, K x y * g y := by
      rw [Fintype.expect_eq_sum_div_card]
      calc (∑ s : S, g (π s x)) / Fintype.card S
          = (∑ y : V, ∑ s ∈ Finset.univ.filter (fun s : S => π s x = y), g (π s x)) /
              Fintype.card S := by
            congr 1
            rw [← sum_fiberwise_of_maps_to (g := fun s : S => π s x) (t := Finset.univ)
              (fun _ _ => mem_univ _)]
        _ = ∑ y : V, K x y * g y := by
            rw [sum_div]
            refine sum_congr rfl fun y _ => ?_
            have hconst : ∑ s ∈ Finset.univ.filter (fun s : S => π s x = y), g (π s x) =
                ((Finset.univ.filter fun s : S => π s x = y).card : ℝ) * g y := by
              rw [sum_congr rfl fun s hs => by rw [(mem_filter.mp hs).2], sum_const, nsmul_eq_mul]
            rw [hconst, hK_eq x y, mul_div_right_comm]
    rw [h1]
    have h0 : ∑ y : V, (Fintype.card V : ℝ)⁻¹ * g y = 0 := by rw [← mul_sum, hg, mul_zero]
    simp only [A, sub_mul, sum_sub_distrib, h0, sub_zero]
  have hpt (x : V) : (𝔼 s : S, g (π s x)) ^ 2 ≤ (2 * δ) * ∑ y : V, |A x y| * (g y) ^ 2 := by
    rw [hmean x]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset V))
      (f := fun y => Real.sqrt |A x y|) (g := fun y => Real.sqrt |A x y| * |g y|)
    have h1 : (∑ y : V, A x y * g y) ^ 2 ≤ (∑ y : V, |A x y| * |g y|) ^ 2 := by
      have habs : |∑ y : V, A x y * g y| ≤ ∑ y : V, |A x y| * |g y| :=
        (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun y _ => abs_mul _ _)
      calc (∑ y : V, A x y * g y) ^ 2 = |∑ y : V, A x y * g y| ^ 2 := (sq_abs _).symm
        _ ≤ (∑ y : V, |A x y| * |g y|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hprod : ∀ y : V, Real.sqrt |A x y| * (Real.sqrt |A x y| * |g y|) = |A x y| * |g y| :=
      fun y => by rw [← mul_assoc, Real.mul_self_sqrt (abs_nonneg _)]
    have hsq1 : ∀ y : V, (Real.sqrt |A x y|) ^ 2 = |A x y| := fun y => Real.sq_sqrt (abs_nonneg _)
    have hsq2 : ∀ y : V, (Real.sqrt |A x y| * |g y|) ^ 2 = |A x y| * (g y) ^ 2 := fun y => by
      rw [mul_pow, Real.sq_sqrt (abs_nonneg _), sq_abs]
    simp only [hprod, hsq1, hsq2] at hcs
    refine h1.trans (hcs.trans ?_)
    exact mul_le_mul_of_nonneg_right (hrow x)
      (sum_nonneg fun y _ => mul_nonneg (abs_nonneg _) (sq_nonneg _))
  calc ∑ x : V, (𝔼 s : S, g (π s x)) ^ 2
      ≤ ∑ x : V, (2 * δ) * ∑ y : V, |A x y| * (g y) ^ 2 := sum_le_sum fun x _ => hpt x
    _ = (2 * δ) * ∑ y : V, (∑ x : V, |A x y|) * (g y) ^ 2 := by
        rw [← mul_sum, sum_comm]
        congr 1
        refine sum_congr rfl fun y _ => (sum_mul _ _ _).symm
    _ ≤ (2 * δ) * ∑ y : V, (2 * δ) * (g y) ^ 2 := by
        gcongr with y
        exact hcol y
    _ = (2 * δ) ^ 2 * ∑ y : V, (g y) ^ 2 := by rw [← mul_sum]; ring

/-- Cauchy–Schwarz triangle inequality for the sum of two functions in `ℓ²(V)`. -/
private theorem sum_sq_add_le_sqrt_sq [Fintype V] (u w : V → ℝ) :
    ∑ x : V, (u x + w x) ^ 2 ≤
      (Real.sqrt (∑ x : V, (u x) ^ 2) + Real.sqrt (∑ x : V, (w x) ^ 2)) ^ 2 := by
  have hu : 0 ≤ ∑ x : V, (u x) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hw : 0 ≤ ∑ x : V, (w x) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V) u w
  have hcross : ∑ x : V, u x * w x ≤
      Real.sqrt (∑ x : V, (u x) ^ 2) * Real.sqrt (∑ x : V, (w x) ^ 2) := by
    rw [← Real.sqrt_mul hu]
    exact (le_abs_self _).trans (by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hcs)
  have hexp : ∑ x : V, (u x + w x) ^ 2 =
      (∑ x : V, (u x) ^ 2) + 2 * (∑ x : V, u x * w x) + ∑ x : V, (w x) ^ 2 := by
    simp only [add_sq, sum_add_distrib, ← mul_sum, mul_assoc]
  rw [hexp, add_sq, Real.sq_sqrt hu, Real.sq_sqrt hw]
  linarith

/-- One step `stepOp G π` preserves the zero-sum-over-`V` subspace. -/
private theorem sum_stepOp_eq_zero [Fintype D] [Fintype V] (G : RotationMap S D)
    (π : S → Equiv.Perm V) {F : S → V → ℝ} (hF : ∀ s : S, ∑ x : V, F s x = 0) (s : S) :
    ∑ x : V, stepOp G π F s x = 0 := by
  have hwalk (H : S → V → ℝ) (hH : ∀ s', ∑ x : V, H s' x = 0) (s' : S) :
      ∑ x : V, applyWalk G H s' x = 0 := by
    simp only [applyWalk, walk_apply]
    rw [← expect_sum_comm]
    simp [hH]
  refine hwalk _ (fun s' => ?_) s
  simp only [applyPerm]
  rw [Equiv.sum_comp (π s') fun y => applyWalk G F s' y]
  exact hwalk F hF s'

/-- Spectral contraction of one step `stepOp G π` on the zero-sum subspace. -/
theorem sqNorm_stepOp_le [Fintype S] [Nonempty S] [Fintype D] [Nonempty D]
    [Fintype V] [Nonempty V] (G : RotationMap S D) (π : S → Equiv.Perm V)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hfwd : ∀ x : V,
      dist ((PMF.uniformOfFintype S).map fun s => π s x) (PMF.uniformOfFintype V) ≤ δ)
    (hinv : ∀ x : V,
      dist ((PMF.uniformOfFintype S).map fun s => (π s).symm x) (PMF.uniformOfFintype V) ≤ δ)
    {F : S → V → ℝ} (hF : ∀ s : S, ∑ x : V, F s x = 0) :
    sqNorm (stepOp G π F) ≤
      (G.spectralExpansion ^ 2 + (1 - G.spectralExpansion ^ 2) * (4 * δ ^ 2 + 2 * δ)) *
        sqNorm F := by
  set lam := G.spectralExpansion
  have hlam0 : 0 ≤ lam := G.spectralExpansion_nonneg
  have hlam1 : lam ≤ 1 := G.spectralExpansion_le_one
  have h1lam : 0 ≤ 1 - lam ^ 2 := by nlinarith
  let a := Real.sqrt (sqNorm (parS F))
  let b := Real.sqrt (sqNorm (perpS F))
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have ha2 : a ^ 2 = sqNorm (parS F) := Real.sq_sqrt (sqNorm_nonneg _)
  have hb2 : b ^ 2 = sqNorm (perpS F) := Real.sq_sqrt (sqNorm_nonneg _)
  have hpyth : sqNorm F = a ^ 2 + b ^ 2 := by rw [ha2, hb2]; exact sqNorm_eq_par_add_perp F
  let H : S → V → ℝ := applyWalk G (perpS F)
  have hWF : applyWalk G F = fun s x => parS F s x + H s x := by
    funext s x
    have hsplit : (fun s' => F s' x) = (fun _ => meanS F x) + (fun s' => perpS F s' x) := by
      funext s'; simp [perpS]
    simp only [applyWalk, H, parS, hsplit, map_add, G.walk_const, Pi.add_apply]
  let U : S → V → ℝ := applyPerm π (parS F)
  let W : S → V → ℝ := applyPerm π H
  have hX : applyPerm π (applyWalk G F) = fun s x => U s x + W s x := by
    funext s x; simp [applyPerm, hWF, U, W]
  have hsqH : sqNorm H ≤ lam ^ 2 * b ^ 2 := by
    rw [hb2, sqNorm, sqNorm, mul_sum]
    exact sum_le_sum fun x _ => G.expect_walk_sq_le_spectralExpansion_sq_mul (expect_perpS F x)
  have hsqX : sqNorm (applyPerm π (applyWalk G F)) ≤ a ^ 2 + lam ^ 2 * b ^ 2 := by
    rw [sqNorm_applyPerm]
    have hw1 := sqNorm_applyWalk_le G F
    rw [hpyth, ← ha2] at hw1
    nlinarith
  have hmean_sum : ∑ x : V, meanS F x = 0 := by
    simp only [meanS]
    rw [← expect_sum_comm]
    simp [hF]
  have hparU : sqNorm (parS U) ≤ (2 * δ * a) ^ 2 := by
    rw [sqNorm_parS]
    have hschur := sum_sq_meanPerm_le_of_dist_le π hδ hfwd hinv hmean_sum
    have hUeq (x : V) : meanS U x = 𝔼 s : S, meanS F (π s x) := rfl
    simp_rw [hUeq]
    calc ∑ x : V, (𝔼 s : S, meanS F (π s x)) ^ 2
        ≤ (2 * δ) ^ 2 * ∑ x : V, (meanS F x) ^ 2 := hschur
      _ = (2 * δ * a) ^ 2 := by rw [← sqNorm_parS, ← ha2]; ring
  have hparW : sqNorm (parS W) ≤ (lam * b) ^ 2 := by
    calc sqNorm (parS W) ≤ sqNorm W := sqNorm_parS_le W
      _ = sqNorm H := sqNorm_applyPerm π H
      _ ≤ lam ^ 2 * b ^ 2 := hsqH
      _ = (lam * b) ^ 2 := by ring
  have hparX : sqNorm (parS (applyPerm π (applyWalk G F))) ≤ (2 * δ * a + lam * b) ^ 2 := by
    rw [sqNorm_parS]
    have hadd : ∀ x : V, meanS (applyPerm π (applyWalk G F)) x = meanS U x + meanS W x :=
      fun x => by simp [meanS, hX, expect_add_distrib]
    simp_rw [hadd]
    refine (sum_sq_add_le_sqrt_sq (meanS U) (meanS W)).trans ?_
    have h1 : Real.sqrt (∑ x : V, (meanS U x) ^ 2) ≤ 2 * δ * a := by
      rw [← sqNorm_parS]
      exact (Real.sqrt_le_sqrt hparU).trans_eq (Real.sqrt_sq (by positivity))
    have h2 : Real.sqrt (∑ x : V, (meanS W x) ^ 2) ≤ lam * b := by
      rw [← sqNorm_parS]
      exact (Real.sqrt_le_sqrt hparW).trans_eq (Real.sqrt_sq (by positivity))
    exact pow_le_pow_left₀ (by positivity) (add_le_add h1 h2) 2
  have hstep := sqNorm_applyWalk_le G (applyPerm π (applyWalk G F))
  change sqNorm (stepOp G π F) ≤ _ at hstep
  have hcomb : sqNorm (stepOp G π F) ≤
      lam ^ 2 * (a ^ 2 + lam ^ 2 * b ^ 2) + (1 - lam ^ 2) * (2 * δ * a + lam * b) ^ 2 :=
    hstep.trans (add_le_add
      (mul_le_mul_of_nonneg_left hsqX (sq_nonneg lam))
      (mul_le_mul_of_nonneg_left hparX h1lam))
  have hab : 2 * a * b ≤ a ^ 2 + b ^ 2 := by nlinarith [sq_nonneg (a - b)]
  have hcross : 4 * δ * lam * (a * b) ≤ 2 * δ * (a ^ 2 + b ^ 2) := by
    have : 0 ≤ 4 * δ * (a * b) := by positivity
    nlinarith
  rw [hpyth]
  have hident : lam ^ 2 * (a ^ 2 + lam ^ 2 * b ^ 2) + (1 - lam ^ 2) * (2 * δ * a + lam * b) ^ 2 =
      lam ^ 2 * (a ^ 2 + b ^ 2) + (1 - lam ^ 2) * (4 * δ ^ 2 * a ^ 2 + 4 * δ * lam * (a * b)) := by
    ring
  have hlast : 4 * δ ^ 2 * a ^ 2 + 4 * δ * lam * (a * b) ≤
      (4 * δ ^ 2 + 2 * δ) * (a ^ 2 + b ^ 2) := by
    nlinarith [sq_nonneg b, sq_nonneg δ]
  nlinarith

/-- Splitting `Fin (2 * (t + 1)) → D` into the first two step labels and the remaining `2 * t`
step labels. -/
private def splitTwoStepsEquiv (D : Type*) (t : ℕ) :
    (Fin (2 * (t + 1)) → D) ≃ (D × D) × (Fin (2 * t) → D) where
  toFun steps := ((steps ⟨0, by omega⟩, steps ⟨1, by omega⟩),
    fun j => steps ⟨j.val + 2, by omega⟩)
  invFun p i :=
    if h0 : i.val = 0 then p.1.1
    else if h1 : i.val = 1 then p.1.2
    else p.2 ⟨i.val - 2, by omega⟩
  left_inv steps := by
    funext i
    by_cases h0 : i.val = 0
    · simp only [dite_eq_left h0]
      congr 1; exact Fin.ext h0.symm
    · simp only [dite_eq_right h0]
      by_cases h1 : i.val = 1
      · simp only [dite_eq_left h1]
        congr 1; exact Fin.ext h1.symm
      · simp only [dite_eq_right h1]
        congr 1; exact Fin.ext (by dsimp; omega)
  right_inv p := by
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · rfl
    · rfl
    · funext j
      simp

/-- Iterating `stepOp G π` `t` times on a seed-independent function `fun _ x => g x` computes the
average of `g (walkPerm G π t (s₀, steps) x)` over all `2 * t`-step walks from `s₀`. -/
private theorem stepOp_iter_const [Fintype D] (G : RotationMap S D) (π : S → Equiv.Perm V)
    (g : V → ℝ) (t : ℕ) (s₀ : S) (x : V) :
    (stepOp G π)^[t] (fun _ => g) s₀ x =
      𝔼 steps : Fin (2 * t) → D, g (walkPerm G π t (s₀, steps) x) := by
  induction t generalizing s₀ x with
  | zero =>
    simp [walkPerm_zero]
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    change 𝔼 d₁ : D, 𝔼 d₂ : D,
      (stepOp G π)^[t] (fun _ => g) (G.neighbor (G.neighbor s₀ d₁) d₂)
        (π (G.neighbor s₀ d₁) x) = _
    simp_rw [ih]
    have hbij := Fintype.expect_bijective (splitTwoStepsEquiv D t)
      (splitTwoStepsEquiv D t).bijective
      (fun steps => g (walkPerm G π (t + 1) (s₀, steps) x))
      (fun q => g (walkPerm G π t (G.neighbor (G.neighbor s₀ q.1.1) q.1.2, q.2)
        (π (G.neighbor s₀ q.1.1) x)))
      (fun steps => rfl)
    rw [hbij]
    rw [← univ_product_univ, expect_product, ← univ_product_univ, expect_product]

/-- **Expander-walk permutation amplification:** let `G` be a regular expander on `S` with
`G.spectralExpansion ≤ lam ≤ 1`, and let `π : S → Equiv.Perm V` be a permutation family whose
forward and inverse actions on `V` are each within statistical distance `δ ≥ 0` of uniform. If
`4 * δ ^ 2 + 2 * δ ≤ 1` and `lam ^ 2 + (1 - lam ^ 2) * (4 * δ ^ 2 + 2 * δ) ≤ ρ ^ 2` (`0 ≤ ρ`),
then for any event `E : Finset V`, starting point `x₀ : V`, and `t : ℕ`, the `2 * t`-step walk
permutation hits `E` with probability at most `|E| / |V| + ρ ^ t * √|V|`. -/
theorem expanderWalkPerm_event_prob_le [Fintype S] [Nonempty S] [Fintype D] [Nonempty D]
    [Fintype V] [Nonempty V] [DecidableEq V]
    (G : RotationMap S D) (π : S → Equiv.Perm V)
    {lam δ ρ : ℝ} (hlam : G.spectralExpansion ≤ lam)
    (hδ : 0 ≤ δ) (hδ1 : 4 * δ ^ 2 + 2 * δ ≤ 1) (hρ0 : 0 ≤ ρ)
    (hρ : lam ^ 2 + (1 - lam ^ 2) * (4 * δ ^ 2 + 2 * δ) ≤ ρ ^ 2)
    (hfwd : ∀ x : V,
      dist ((PMF.uniformOfFintype S).map fun s => π s x) (PMF.uniformOfFintype V) ≤ δ)
    (hinv : ∀ x : V,
      dist ((PMF.uniformOfFintype S).map fun s => (π s).symm x) (PMF.uniformOfFintype V) ≤ δ)
    (E : Finset V) (x₀ : V) (t : ℕ) :
    ((Finset.univ.filter fun p : S × (Fin (2 * t) → D) =>
        walkPerm G π t p x₀ ∈ E).card : ℝ) /
        (Fintype.card (S × (Fin (2 * t) → D)) : ℝ) ≤
      (E.card : ℝ) / Fintype.card V + ρ ^ t * Real.sqrt (Fintype.card V) := by
  let pE : ℝ := (E.card : ℝ) / Fintype.card V
  let g : V → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - pE
  have hVpos : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos (α := V)
  have hg_sum : ∑ x : V, g x = 0 := by
    simp only [g, pE, sum_sub_distrib, sum_boole, filter_mem_eq_inter, univ_inter,
      sum_const, card_univ, nsmul_eq_mul]
    field_simp
    ring
  have hg_sq : ∑ x : V, (g x) ^ 2 ≤ Fintype.card V := by
    have hpt (x : V) : (g x) ^ 2 ≤ 1 := by
      have hp0 : 0 ≤ pE := by positivity
      have hp1 : pE ≤ 1 := (div_le_one hVpos).mpr (by exact_mod_cast E.card_le_univ)
      simp only [g]
      split_ifs <;> nlinarith
    calc ∑ x : V, (g x) ^ 2 ≤ ∑ _x : V, (1 : ℝ) := sum_le_sum fun x _ => hpt x
      _ = Fintype.card V := by simp
  have hmono :
      G.spectralExpansion ^ 2 + (1 - G.spectralExpansion ^ 2) * (4 * δ ^ 2 + 2 * δ) ≤ ρ ^ 2 := by
    have hsq : G.spectralExpansion ^ 2 ≤ lam ^ 2 :=
      pow_le_pow_left₀ G.spectralExpansion_nonneg hlam 2
    nlinarith
  have hiter : ∀ k : ℕ,
      (∀ s : S, ∑ x : V, (stepOp G π)^[k] (fun _ : S => g) s x = 0) ∧
      sqNorm ((stepOp G π)^[k] (fun _ : S => g)) ≤ (ρ ^ 2) ^ k * sqNorm (fun _ : S => g) := by
    intro k
    induction k with
    | zero => exact ⟨fun _ => hg_sum, by simp⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply', pow_succ']
      refine ⟨sum_stepOp_eq_zero G π ih.1, ?_⟩
      calc sqNorm (stepOp G π ((stepOp G π)^[k] (fun _ : S => g)))
          ≤ (G.spectralExpansion ^ 2 +
              (1 - G.spectralExpansion ^ 2) * (4 * δ ^ 2 + 2 * δ)) *
              sqNorm ((stepOp G π)^[k] (fun _ : S => g)) :=
            sqNorm_stepOp_le G π hδ hfwd hinv ih.1
        _ ≤ ρ ^ 2 * ((ρ ^ 2) ^ k * sqNorm (fun _ : S => g)) :=
            mul_le_mul hmono ih.2 (sqNorm_nonneg _) (sq_nonneg ρ)
        _ = ρ ^ 2 * (ρ ^ 2) ^ k * sqNorm (fun _ : S => g) := by ring
  have hnorm_le : sqNorm ((stepOp G π)^[t] (fun _ : S => g)) ≤
      (ρ ^ t * Real.sqrt (Fintype.card V)) ^ 2 := by
    have h0 : sqNorm (fun _ : S => g) ≤ Fintype.card V := by
      simpa only [sqNorm, Fintype.expect_const] using hg_sq
    calc sqNorm ((stepOp G π)^[t] (fun _ : S => g))
        ≤ (ρ ^ 2) ^ t * sqNorm (fun _ : S => g) := (hiter t).2
      _ ≤ (ρ ^ 2) ^ t * Fintype.card V := mul_le_mul_of_nonneg_left h0 (by positivity)
      _ = (ρ ^ t * Real.sqrt (Fintype.card V)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hVpos.le, ← pow_mul, ← pow_mul, mul_comm 2 t]
  have havg_sq : (𝔼 s₀ : S, (stepOp G π)^[t] (fun _ : S => g) s₀ x₀) ^ 2 ≤
      sqNorm ((stepOp G π)^[t] (fun _ : S => g)) := by
    have hjensen : (𝔼 s₀ : S, (stepOp G π)^[t] (fun _ : S => g) s₀ x₀) ^ 2 ≤
        𝔼 s₀ : S, ((stepOp G π)^[t] (fun _ : S => g) s₀ x₀) ^ 2 := by
      simpa using expect_mul_sq_le_sq_mul_sq (Finset.univ : Finset S)
        (fun s₀ => (stepOp G π)^[t] (fun _ : S => g) s₀ x₀) (fun _ => (1 : ℝ))
    exact hjensen.trans (single_le_sum (f := fun x => 𝔼 s₀ : S,
      ((stepOp G π)^[t] (fun _ : S => g) s₀ x) ^ 2)
      (fun _ _ => expect_nonneg fun _ _ => sq_nonneg _) (mem_univ x₀))
  have havg_le : 𝔼 s₀ : S, (stepOp G π)^[t] (fun _ : S => g) s₀ x₀ ≤
      ρ ^ t * Real.sqrt (Fintype.card V) := by
    have hsq := havg_sq.trans hnorm_le
    nlinarith [sq_abs (𝔼 s₀ : S, (stepOp G π)^[t] (fun _ : S => g) s₀ x₀),
      le_abs_self (𝔼 s₀ : S, (stepOp G π)^[t] (fun _ : S => g) s₀ x₀),
      show 0 ≤ ρ ^ t * Real.sqrt (Fintype.card V) by positivity]
  have heq : 𝔼 s₀ : S, (stepOp G π)^[t] (fun _ : S => g) s₀ x₀ =
      ((Finset.univ.filter fun p : S × (Fin (2 * t) → D) =>
          walkPerm G π t p x₀ ∈ E).card : ℝ) /
        (Fintype.card (S × (Fin (2 * t) → D)) : ℝ) - pE := by
    simp_rw [stepOp_iter_const]
    rw [← expect_product', univ_product_univ]
    simp only [g, expect_sub_distrib, Fintype.expect_const]
    congr 1
    rw [Fintype.expect_eq_sum_div_card, sum_boole]
  linarith

end ExpanderWalkPermCore

/-! ### Section 2: 3-round Feistel inverse symmetry & modular chunk decoding -/

section FeistelInverseAndChunks

/-- Pushforward of a uniform PMF along an equivalence is uniform. -/
private theorem map_uniformOfFintype_equiv {α β : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] (e : α ≃ β) :
    (PMF.uniformOfFintype α).map e = PMF.uniformOfFintype β := by
  classical
  ext b
  have hiff (a : α) : b = e a ↔ a = e.symm b := by
    rw [eq_comm, e.eq_symm_apply.symm]
  simp [PMF.map_apply, PMF.uniformOfFintype_apply, tsum_fintype, hiff, Fintype.card_congr e]

/-- **3-round Feistel inverse symmetry:** over any additive group `G`, the inverse of
`feistel3 f₁ f₂ f₃` equals `feistel3 (-f₃) (-f₂) (-f₁)` conjugated by `Equiv.prodComm`. -/
theorem feistel3_symm_eq_conj {G : Type*} [AddGroup G] (f₁ f₂ f₃ : G → G) :
    (feistel3 f₁ f₂ f₃).symm =
      (Equiv.prodComm G G).trans ((feistel3 (-f₃) (-f₂) (-f₁)).trans (Equiv.prodComm G G)) := by
  ext ⟨v, w⟩ <;> simp [feistel3_apply, feistel3_symm_apply, sub_eq_add_neg]

/-- Negating the coefficient vector negates `polynomialHash`. -/
private theorem polynomialHash_neg {R : Type*} [Ring R] {r : ℕ} (c : Fin r → R) :
    polynomialHash (-c) = -polynomialHash c := by
  funext x
  simp [polynomialHash, Finset.sum_neg_distrib]

/-- **Single 3-round Feistel inverse `k`-tuple distance bound:** over `F × F`, the inverse
permutation `(feistel3Cipher polynomialHash keys).symm` satisfies the same `k`-tuple statistical
distance bound as the forward permutation. -/
theorem feistel3_polyHash_symm_tuple_dist_le {F : Type} [Field F] [Fintype F]
    (r k : ℕ) (h3k : 3 * k ≤ r) (x : Fin k ↪ F × F) :
    let _ : Nonempty (Fin k ↪ F × F) := ⟨x⟩
    let round := (polynomialHash : (Fin r → F) → F → F)
    dist ((PMF.uniformOfFintype (Fin 3 → Fin r → F)).map fun keys =>
        x.trans (feistel3Cipher round keys).symm.toEmbedding)
      (PMF.uniformOfFintype (Fin k ↪ F × F)) ≤
      2 * (k.choose 2 : ℝ) / Fintype.card F +
        (k.choose 2 : ℝ) / Fintype.card F ^ 2 := by
  classical
  intro _ round
  let swapEmb : Equiv.Perm (Fin k ↪ F × F) := embPerm (Equiv.prodComm F F)
  let x' : Fin k ↪ F × F := swapEmb x
  let keyInv : Equiv.Perm (Fin 3 → Fin r → F) :=
    { toFun := fun keys i => -keys i.rev
      invFun := fun keys i => -keys i.rev
      left_inv := fun keys => by funext i; simp
      right_inv := fun keys => by funext i; simp }
  have hrel (keys : Fin 3 → Fin r → F) :
      x.trans (feistel3Cipher round keys).symm.toEmbedding =
        swapEmb (x'.trans (feistel3Cipher round (keyInv keys)).toEmbedding) := by
    have hconj := feistel3_symm_eq_conj (round (keys 0)) (round (keys 1)) (round (keys 2))
    have hr0 : -round (keys 2) = round (keyInv keys 0) := (polynomialHash_neg _).symm
    have hr1 : -round (keys 1) = round (keyInv keys 1) := (polynomialHash_neg _).symm
    have hr2 : -round (keys 0) = round (keyInv keys 2) := (polynomialHash_neg _).symm
    refine DFunLike.ext _ _ fun i => ?_
    change (feistel3 (round (keys 0)) (round (keys 1)) (round (keys 2))).symm (x i) = _
    rw [hconj, hr0, hr1, hr2]
    rfl
  have hmap1 :
      ((PMF.uniformOfFintype (Fin 3 → Fin r → F)).map fun keys =>
          x.trans (feistel3Cipher round keys).symm.toEmbedding) =
        ((PMF.uniformOfFintype (Fin 3 → Fin r → F)).map fun keys =>
          x'.trans (feistel3Cipher round keys).toEmbedding).map swapEmb := by
    conv_rhs => rw [← map_uniformOfFintype_equiv keyInv, PMF.map_comp, PMF.map_comp]
    congr 1
    funext keys
    exact hrel keys
  rw [hmap1, ← map_uniformOfFintype_equiv swapEmb]
  exact (Probability.PMF.dist_map_le _ _ swapEmb).trans
    (feistel3_polyHash_tuple_dist_le r k h3k x')

/-- Decode `3 * rPoly` modular coefficients in `ZMod p` from a natural number `a`, taking
contiguous `chunk`-bit slices `(a / 2 ^ ((rnd * rPoly + j) * chunk)) % 2 ^ chunk`. -/
@[expose] def decodeFeistelKeys (p rPoly chunk : ℕ) (a : ℕ) :
    Fin 3 → Fin rPoly → ZMod p :=
  fun rnd j => (((a / 2 ^ ((rnd.val * rPoly + j.val) * chunk)) % 2 ^ chunk : ℕ) : ZMod p)

/-- Equivalence splitting `Fin (2 ^ (m * chunk))` into `m` base-`2 ^ chunk` digits. -/
private def chunkDigitsEquiv (m chunk : ℕ) :
    Fin (2 ^ (m * chunk)) ≃ (Fin m → Fin (2 ^ chunk)) :=
  ((BitString.equivFin (m * chunk)).symm.trans
    ((Equiv.piCongrLeft' (fun _ => Bool) (finCongr (mul_comm m chunk))).trans
      (bitStringBlocksEquiv chunk m))).trans
    (Equiv.piCongrRight fun _ => BitString.equivFin chunk)

private theorem chunkDigitsEquiv_apply_val (m chunk : ℕ) (k : Fin (2 ^ (m * chunk)))
    (j : Fin m) :
    (chunkDigitsEquiv m chunk k j).val = (k.val / 2 ^ (j.val * chunk)) % 2 ^ chunk := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow]
  by_cases hi : i < chunk
  · simp only [decide_eq_true hi, Bool.true_and, ← Nat.shiftRight_eq_div_pow,
      Nat.testBit_shiftRight]
    change (BitString.equivFin chunk _ : ℕ).testBit (⟨i, hi⟩ : Fin chunk) = _
    rw [BitString.testBit_equivFin]
    have hbit :
        ((Equiv.piCongrLeft' (fun _ => Bool) (finCongr (mul_comm m chunk)))
          ((BitString.equivFin (m * chunk)).symm k))
          ⟨chunk * j.val + i, by nlinarith [j.isLt]⟩ =
        k.val.testBit (chunk * j.val + i) := by
      simp only [Equiv.piCongrLeft'_apply, finCongr_symm, finCongr_apply, Fin.cast_mk,
        BitString.equivFin_symm_apply]
    change ((Equiv.piCongrLeft' (fun _ => Bool) (finCongr (mul_comm m chunk)))
        ((BitString.equivFin (m * chunk)).symm k))
        ⟨chunk * j.val + i, by nlinarith [j.isLt]⟩ = _
    rw [hbit]
    congr 1
    ring
  · have hlt : (chunkDigitsEquiv m chunk k j).val < 2 ^ chunk := (chunkDigitsEquiv m chunk k j).isLt
    simp only [decide_eq_false hi, Bool.false_and]
    exact Nat.testBit_lt_two_pow (hlt.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))

/-- Uniform distribution on a finite function space is the independent product of uniform
coordinate distributions. -/
private theorem uniformOfFintype_pi_eq_pi {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [Nonempty α] :
    PMF.uniformOfFintype (ι → α) =
      Probability.PMF.pi (fun _ : ι => PMF.uniformOfFintype α) := by
  ext f
  simp [PMF.uniformOfFintype_apply, Probability.PMF.pi_apply, Fintype.card_pi,
    Finset.prod_const, ENNReal.inv_pow]

/-- Decoding `3 * rPoly` `chunk`-bit coefficients from the first coordinate of a uniform vertex
`(a, b) ∈ ZMod (2 ^ (3 * rPoly * chunk)) × ZMod (2 ^ (3 * rPoly * chunk))` is within statistical
distance `3 * rPoly * p / 2 ^ chunk` of the uniform distribution on `Fin 3 → Fin rPoly → ZMod p`. -/
theorem dist_decodeFeistelKeys_le (p rPoly chunk : ℕ) [NeZero p] :
    let w := 3 * rPoly * chunk
    let _ : NeZero (2 ^ w) := ⟨by positivity⟩
    dist ((PMF.uniformOfFintype (ZMod (2 ^ w) × ZMod (2 ^ w))).map fun v =>
        decodeFeistelKeys p rPoly chunk v.1.val)
      (PMF.uniformOfFintype (Fin 3 → Fin rPoly → ZMod p)) ≤
      (3 * rPoly : ℝ) * p / (2 ^ chunk : ℝ) := by
  classical
  intro w _
  have hfst :
      (PMF.uniformOfFintype (ZMod (2 ^ w) × ZMod (2 ^ w))).map Prod.fst =
        PMF.uniformOfFintype (ZMod (2 ^ w)) := by
    ext a
    have hne0 : ((2 ^ w : ℕ) : ℝ≥0∞) ≠ 0 := by simp
    have hnetop : ((2 ^ w : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    simp only [PMF.map_apply, PMF.uniformOfFintype_apply, tsum_fintype, Fintype.card_prod,
      ZMod.card, Nat.cast_mul, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      ZMod.card, nsmul_eq_mul]
    rw [ENNReal.mul_inv (Or.inl hne0) (Or.inl hnetop), ← mul_assoc,
      ENNReal.mul_inv_cancel hne0 hnetop, one_mul]
  have h1 :
      ((PMF.uniformOfFintype (ZMod (2 ^ w) × ZMod (2 ^ w))).map fun v =>
          decodeFeistelKeys p rPoly chunk v.1.val) =
        (PMF.uniformOfFintype (Fin (2 ^ (3 * rPoly * chunk)))).map fun k =>
          decodeFeistelKeys p rPoly chunk k.val := by
    have hcomp :
        (fun v : ZMod (2 ^ w) × ZMod (2 ^ w) => decodeFeistelKeys p rPoly chunk v.1.val) =
          (fun z : ZMod (2 ^ w) => decodeFeistelKeys p rPoly chunk z.val) ∘ Prod.fst := rfl
    rw [hcomp, ← PMF.map_comp, hfst, ← map_uniformOfFintype_equiv (finToZModEquiv (2 ^ w)),
      PMF.map_comp]
    congr 1
    funext k
    simp [finToZModEquiv, ZMod.val_natCast_of_lt k.isLt]
  rw [h1]
  let eIdx : Fin (3 * rPoly) ≃ Fin 3 × Fin rPoly := finProdFinEquiv.symm
  let eKey : (Fin (3 * rPoly) → ZMod p) ≃ (Fin 3 → Fin rPoly → ZMod p) :=
    { toFun := fun f rnd j => f (finProdFinEquiv (rnd, j))
      invFun := fun g idx => g (eIdx idx).1 (eIdx idx).2
      left_inv := fun f => by
        funext idx
        change f (finProdFinEquiv (finProdFinEquiv.symm idx)) = f idx
        rw [finProdFinEquiv.apply_symm_apply]
      right_inv := fun g => by
        funext rnd j
        change g (finProdFinEquiv.symm (finProdFinEquiv (rnd, j))).1
          (finProdFinEquiv.symm (finProdFinEquiv (rnd, j))).2 = g rnd j
        rw [finProdFinEquiv.symm_apply_apply] }
  have hdecomp :
      (PMF.uniformOfFintype (Fin (2 ^ (3 * rPoly * chunk)))).map
          (fun k => decodeFeistelKeys p rPoly chunk k.val) =
        ((PMF.uniformOfFintype (Fin (3 * rPoly) → Fin (2 ^ chunk))).map
          (fun ds idx => ((ds idx).val : ZMod p))).map eKey := by
    rw [PMF.map_comp, ← map_uniformOfFintype_equiv (chunkDigitsEquiv (3 * rPoly) chunk),
      PMF.map_comp]
    congr 1
    funext k rnd j
    simp only [Function.comp_apply, eKey, Equiv.coe_fn_mk, decodeFeistelKeys,
      chunkDigitsEquiv_apply_val]
    have hval : (finProdFinEquiv (rnd, j)).val = rnd.val * rPoly + j.val := by
      simp [finProdFinEquiv]
      ring
    rw [hval]
  rw [hdecomp, ← map_uniformOfFintype_equiv eKey]
  refine (Probability.PMF.dist_map_le _ _ eKey).trans ?_
  rw [uniformOfFintype_pi_eq_pi, uniformOfFintype_pi_eq_pi,
    ← Probability.PMF.pi_map (f := fun (_ : Fin (3 * rPoly)) (x : Fin (2 ^ chunk)) =>
      (x.val : ZMod p))]
  refine (Probability.PMF.dist_pi_le_sum _ _).trans ?_
  have h2chunk : NeZero (2 ^ chunk) := ⟨by positivity⟩
  calc ∑ _ : Fin (3 * rPoly),
        dist ((PMF.uniformOfFintype (Fin (2 ^ chunk))).map fun x => (x.val : ZMod p))
          (PMF.uniformOfFintype (ZMod p))
      ≤ ∑ _ : Fin (3 * rPoly), (p : ℝ) / (2 ^ chunk : ℝ) := by
        refine sum_le_sum fun _ _ => ?_
        simpa using Probability.PMF.dist_map_natCast_uniformOfFintype_le_div (2 ^ chunk) p
    _ = (3 * rPoly : ℝ) * p / (2 ^ chunk : ℝ) := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_div_assoc]

end FeistelInverseAndChunks

/-! ### Section 3: Binary-seeded `feistelWalkPerm`, `PolyTime` evaluator, & Eulerian bound -/

section FeistelWalkPerm

/-- Vertex bit-width `w₀ = 3 * rPoly * chunk` of the lazy shear-translation expander used for
expander-walk Feistel permutation amplification. -/
@[expose] def feistelWalkVertexWidth (rPoly chunk : ℕ) : ℕ :=
  3 * rPoly * chunk

/-- Binary seed length of `feistelWalkPerm` for `t` walk-amplified 3-round Feistel steps with
degree-`< rPoly` round polynomials and `chunk`-bit coefficient slices. -/
@[expose] def feistelWalkSeedLen (rPoly chunk t : ℕ) : ℕ :=
  2 * feistelWalkVertexWidth rPoly chunk + 4 * (2 * t)

/-- Unfolding equation for `feistelWalkVertexWidth`. -/
@[simp, scoped grind =]
theorem feistelWalkVertexWidth_eq (rPoly chunk : ℕ) :
    feistelWalkVertexWidth rPoly chunk = 3 * rPoly * chunk := rfl

/-- Unfolding equation for `feistelWalkSeedLen`. -/
@[simp, scoped grind =]
theorem feistelWalkSeedLen_eq (rPoly chunk t : ℕ) :
    feistelWalkSeedLen rPoly chunk t = 2 * feistelWalkVertexWidth rPoly chunk + 4 * (2 * t) := rfl

/-- Canonical seed equivalence for `feistelWalkPerm`, typing the domain directly as
`BitString (feistelWalkSeedLen rPoly chunk t)`. -/
@[expose] def feistelWalkSeedEquiv (rPoly chunk t : ℕ) :
    let w := feistelWalkVertexWidth rPoly chunk
    let _ : NeZero (2 ^ w) := ⟨by positivity⟩
    BitString (feistelWalkSeedLen rPoly chunk t) ≃
      (ZMod (2 ^ w) × ZMod (2 ^ w)) × (Fin (2 * t) → (Fin 4 × Bool) ⊕ (Fin 4 × Bool)) :=
  let w := feistelWalkVertexWidth rPoly chunk
  haveI : NeZero (2 ^ w) := ⟨by positivity⟩
  lazyShearSeedEquiv w (2 * t)

/-- Single-vertex 3-round polynomial Feistel permutation decoded from a vertex of
`(shearTranslation (2 ^ w₀)).lazy`. -/
@[expose] def vertexFeistelPerm (p rPoly chunk : ℕ)
    (v : ZMod (2 ^ feistelWalkVertexWidth rPoly chunk) ×
      ZMod (2 ^ feistelWalkVertexWidth rPoly chunk)) : Equiv.Perm (ZMod p × ZMod p) :=
  feistel3Cipher (polynomialHash : (Fin rPoly → ZMod p) → ZMod p → ZMod p)
    (decodeFeistelKeys p rPoly chunk v.1.val)

/-- **Single-step `k`-tuple statistical distance bound for `vertexFeistelPerm`:**
both the forward action `v ↦ embPerm (vertexFeistelPerm p rPoly chunk v) y` and its inverse
`v ↦ (embPerm (vertexFeistelPerm p rPoly chunk v)).symm y` are within statistical distance
`3 * rPoly * p / 2 ^ chunk + 2 * k.choose 2 / p + k.choose 2 / p ^ 2` of uniform on
`Fin k ↪ ZMod p × ZMod p`. -/
theorem vertexFeistelPerm_tuple_dist_le {p : ℕ} [Fact p.Prime] (rPoly chunk k : ℕ)
    (h3k : 3 * k ≤ rPoly) (y : Fin k ↪ ZMod p × ZMod p) :
    let w := feistelWalkVertexWidth rPoly chunk
    let _ : NeZero (2 ^ w) := ⟨by positivity⟩
    let _ : Nonempty (Fin k ↪ ZMod p × ZMod p) := ⟨y⟩
    let δ : ℝ := (3 * rPoly : ℝ) * p / (2 ^ chunk : ℝ) +
      2 * (k.choose 2 : ℝ) / p + (k.choose 2 : ℝ) / p ^ 2
    dist ((PMF.uniformOfFintype (ZMod (2 ^ w) × ZMod (2 ^ w))).map fun v =>
        embPerm (vertexFeistelPerm p rPoly chunk v) y)
      (PMF.uniformOfFintype (Fin k ↪ ZMod p × ZMod p)) ≤ δ ∧
    dist ((PMF.uniformOfFintype (ZMod (2 ^ w) × ZMod (2 ^ w))).map fun v =>
        (embPerm (vertexFeistelPerm p rPoly chunk v)).symm y)
      (PMF.uniformOfFintype (Fin k ↪ ZMod p × ZMod p)) ≤ δ := by
  classical
  intro w _ _ δ
  have hdec := dist_decodeFeistelKeys_le p rPoly chunk
  change dist ((PMF.uniformOfFintype (ZMod (2 ^ w) × ZMod (2 ^ w))).map fun v =>
      decodeFeistelKeys p rPoly chunk v.1.val)
    (PMF.uniformOfFintype (Fin 3 → Fin rPoly → ZMod p)) ≤
    (3 * rPoly : ℝ) * p / (2 ^ chunk : ℝ) at hdec
  have hstep (f : (Fin 3 → Fin rPoly → ZMod p) → Fin k ↪ ZMod p × ZMod p)
      (g : ZMod (2 ^ w) × ZMod (2 ^ w) → Fin k ↪ ZMod p × ZMod p)
      (hfg : ∀ v, g v = f (decodeFeistelKeys p rPoly chunk v.1.val))
      (h2 : dist ((PMF.uniformOfFintype (Fin 3 → Fin rPoly → ZMod p)).map f)
        (PMF.uniformOfFintype (Fin k ↪ ZMod p × ZMod p)) ≤
        2 * (k.choose 2 : ℝ) / p + (k.choose 2 : ℝ) / p ^ 2) :
      dist ((PMF.uniformOfFintype (ZMod (2 ^ w) × ZMod (2 ^ w))).map g)
        (PMF.uniformOfFintype (Fin k ↪ ZMod p × ZMod p)) ≤
        (3 * rPoly : ℝ) * p / (2 ^ chunk : ℝ) +
        2 * (k.choose 2 : ℝ) / p + (k.choose 2 : ℝ) / p ^ 2 := by
    have hcomp :
        ((PMF.uniformOfFintype (ZMod (2 ^ w) × ZMod (2 ^ w))).map g) =
          ((PMF.uniformOfFintype (ZMod (2 ^ w) × ZMod (2 ^ w))).map fun v =>
            decodeFeistelKeys p rPoly chunk v.1.val).map f := by
      rw [PMF.map_comp]; congr 1; funext v; exact hfg v
    rw [hcomp]
    refine (dist_triangle _ ((PMF.uniformOfFintype (Fin 3 → Fin rPoly → ZMod p)).map f) _).trans ?_
    have h1 := (Probability.PMF.dist_map_le _ _ f).trans hdec
    linarith
  refine ⟨hstep (fun keys => y.trans (feistel3Cipher polynomialHash keys).toEmbedding)
      (fun v => embPerm (vertexFeistelPerm p rPoly chunk v) y) (fun _ => rfl) ?_,
    hstep (fun keys => y.trans (feistel3Cipher polynomialHash keys).symm.toEmbedding)
      (fun v => (embPerm (vertexFeistelPerm p rPoly chunk v)).symm y) (fun _ => rfl) ?_⟩
  · simpa only [ZMod.card] using feistel3_polyHash_tuple_dist_le (F := ZMod p) rPoly k h3k y
  · simpa only [ZMod.card] using feistel3_polyHash_symm_tuple_dist_le (F := ZMod p) rPoly k h3k y

/-- **Explicit binary-seeded expander-walk Feistel permutation:** decodes a binary seed of length
`feistelWalkSeedLen rPoly chunk t` into a `2 * t`-step walk on
`(shearTranslation (2 ^ (3 * rPoly * chunk))).lazy` and composes the `t` 3-round polynomial
Feistel permutations at the odd vertices `1, 3, …, 2 * t - 1`. -/
@[expose] def feistelWalkPerm (p rPoly chunk t : ℕ)
    (s : BitString (feistelWalkSeedLen rPoly chunk t)) : Equiv.Perm (ZMod p × ZMod p) :=
  let w := feistelWalkVertexWidth rPoly chunk
  haveI : NeZero (2 ^ w) := ⟨by positivity⟩
  walkPerm (shearTranslation (2 ^ w)).lazy (vertexFeistelPerm p rPoly chunk) t
    (feistelWalkSeedEquiv rPoly chunk t s)

/-- Extract the `rPoly` natural-number polynomial coefficients for round `rnd` from `a`. -/
@[expose] def extractFeistelCoeffs (rPoly chunk rnd a : ℕ) : List ℕ :=
  (List.range rPoly).map fun j => (a >>> ((rnd * rPoly + j) * chunk)) % 2 ^ chunk

/-- Executable modular 3-round Feistel step on `(l, r) : ℕ × ℕ` using `Polynomial.evalCoeffListMod`.
-/
@[expose] def feistel3NatStep (p rPoly chunk a : ℕ) (xy : ℕ × ℕ) : ℕ × ℕ :=
  let m := max p 1
  let c0 := extractFeistelCoeffs rPoly chunk 0 a
  let c1 := extractFeistelCoeffs rPoly chunk 1 a
  let c2 := extractFeistelCoeffs rPoly chunk 2 a
  let u := (xy.1 + Polynomial.evalCoeffListMod p xy.2 c0) % m
  let v := (xy.2 + Polynomial.evalCoeffListMod p u c1) % m
  let w := (u + Polynomial.evalCoeffListMod p v c2) % m
  (v, w)

/-- Both coordinates output by `feistel3NatStep` are strictly below `max p 1`. -/
theorem feistel3NatStep_lt (p rPoly chunk a : ℕ) (xy : ℕ × ℕ) :
    (feistel3NatStep p rPoly chunk a xy).1 < max p 1 ∧
      (feistel3NatStep p rPoly chunk a xy).2 < max p 1 := by
  exact ⟨Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega)⟩

/-- Modular Horner evaluation of `extractFeistelCoeffs` agrees in `ZMod p` with
`polynomialHash (decodeFeistelKeys p rPoly chunk a rnd)`. -/
private theorem natCast_evalCoeffListMod_extractFeistelCoeffs {p : ℕ} [NeZero p]
    (rPoly chunk rnd a x : ℕ) (hrnd : rnd < 3) :
    (Polynomial.evalCoeffListMod p x (extractFeistelCoeffs rPoly chunk rnd a) : ZMod p) =
      polynomialHash (decodeFeistelKeys p rPoly chunk a ⟨rnd, hrnd⟩) (x : ZMod p) := by
  rw [Polynomial.natCast_evalCoeffListMod, Polynomial.ofCoeffList_eq_sum,
    ← Polynomial.coe_evalRingHom, map_sum]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, List.length_map, extractFeistelCoeffs,
    List.length_range]
  rw [← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun j _ => ?_
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp)]
  simp [decodeFeistelKeys, Nat.shiftRight_eq_div_pow]

/-- `feistel3NatStep` agrees modulo `p` with `vertexFeistelPerm`. -/
private theorem feistel3NatStep_cast_eq {p : ℕ} [NeZero p] (rPoly chunk a : ℕ)
    (ha : a < 2 ^ feistelWalkVertexWidth rPoly chunk)
    (b : ZMod (2 ^ feistelWalkVertexWidth rPoly chunk)) (xy : ℕ × ℕ) :
    let out := feistel3NatStep p rPoly chunk a xy
    ((out.1 : ZMod p), (out.2 : ZMod p)) =
      vertexFeistelPerm p rPoly chunk ((a : ZMod (2 ^ feistelWalkVertexWidth rPoly chunk)), b)
        (xy.1, xy.2) := by
  have hm : max p 1 = p := Nat.max_eq_left (NeZero.one_le (n := p))
  have hval : (a : ZMod (2 ^ feistelWalkVertexWidth rPoly chunk)).val = a :=
    ZMod.val_natCast_of_lt ha
  have h0 := natCast_evalCoeffListMod_extractFeistelCoeffs (p := p) rPoly chunk 0 a xy.2 (by decide)
  let u := (xy.1 + Polynomial.evalCoeffListMod p xy.2 (extractFeistelCoeffs rPoly chunk 0 a)) %
    max p 1
  have hu : (u : ZMod p) =
      (xy.1 : ZMod p) + polynomialHash (decodeFeistelKeys p rPoly chunk a 0) (xy.2 : ZMod p) := by
    simp only [u, hm, ZMod.natCast_mod, Nat.cast_add, h0]
    rfl
  have h1 := natCast_evalCoeffListMod_extractFeistelCoeffs (p := p) rPoly chunk 1 a u (by decide)
  let v := (xy.2 + Polynomial.evalCoeffListMod p u (extractFeistelCoeffs rPoly chunk 1 a)) %
    max p 1
  have hv : (v : ZMod p) =
      (xy.2 : ZMod p) + polynomialHash (decodeFeistelKeys p rPoly chunk a 1) (u : ZMod p) := by
    simp only [v, hm, ZMod.natCast_mod, Nat.cast_add, h1]
    rfl
  have h2 := natCast_evalCoeffListMod_extractFeistelCoeffs (p := p) rPoly chunk 2 a v (by decide)
  let w := (u + Polynomial.evalCoeffListMod p v (extractFeistelCoeffs rPoly chunk 2 a)) %
    max p 1
  have hw : (w : ZMod p) =
      (u : ZMod p) + polynomialHash (decodeFeistelKeys p rPoly chunk a 2) (v : ZMod p) := by
    simp only [w, hm, ZMod.natCast_mod, Nat.cast_add, h2]
    rfl
  change ((v : ZMod p), (w : ZMod p)) = _
  simp only [vertexFeistelPerm, feistel3Cipher, feistel3_apply, hval, hv, hw, hu]

/-- Executable evaluator for `feistelWalkPerm` on natural-number coordinates `(x, y) : ℕ × ℕ`. -/
@[expose] def feistelWalkPermEval (p rPoly chunk t : ℕ) (seed : List Bool) (xy : ℕ × ℕ) : ℕ × ℕ :=
  let w := feistelWalkVertexWidth rPoly chunk
  let verts := lazyShearWalkVertices w (2 * w) seed (decodePairNat w seed) (2 * t)
  let m := max p 1
  (List.range t).foldl
    (fun state j => feistel3NatStep p rPoly chunk (verts.getD (2 * j + 1) (0, 0)).1 state)
    (xy.1 % m, xy.2 % m)

/-- Both coordinates output by `feistelWalkPermEval` are strictly below `max p 1`. -/
theorem feistelWalkPermEval_lt (p rPoly chunk t : ℕ) (seed : List Bool) (xy : ℕ × ℕ) :
    (feistelWalkPermEval p rPoly chunk t seed xy).1 < max p 1 ∧
      (feistelWalkPermEval p rPoly chunk t seed xy).2 < max p 1 := by
  unfold feistelWalkPermEval
  dsimp only
  cases t with
  | zero => exact ⟨Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega)⟩
  | succ t =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact feistel3NatStep_lt _ _ _ _ _

/-- Pointwise agreement: `feistelWalkPermEval` on `List.ofFn s` computes `feistelWalkPerm` modulo
`p`. -/
theorem feistelWalkPermEval_cast_eq {p : ℕ} [NeZero p] (rPoly chunk t : ℕ)
    (s : BitString (feistelWalkSeedLen rPoly chunk t)) (xy : ℕ × ℕ) :
    let out := feistelWalkPermEval p rPoly chunk t (List.ofFn s) xy
    ((out.1 : ZMod p), (out.2 : ZMod p)) = feistelWalkPerm p rPoly chunk t s (xy.1, xy.2) := by
  have hnz : NeZero (2 ^ feistelWalkVertexWidth rPoly chunk) := ⟨by positivity⟩
  let w := feistelWalkVertexWidth rPoly chunk
  let verts := lazyShearWalkVertices w (2 * w) (List.ofFn s) (decodePairNat w (List.ofFn s)) (2 * t)
  have haux (k : ℕ) (hk : k ≤ t) :
      let st := (List.range k).foldl
        (fun state j => feistel3NatStep p rPoly chunk (verts.getD (2 * j + 1) (0, 0)).1 state)
        (xy.1 % max p 1, xy.2 % max p 1)
      ((st.1 : ZMod p), (st.2 : ZMod p)) =
        (List.range k).foldl
          (fun acc j => vertexFeistelPerm p rPoly chunk
            ((shearTranslation (2 ^ w)).lazy.walkAt
              (feistelWalkSeedEquiv rPoly chunk t s) (2 * j + 1)) acc)
          ((xy.1 : ZMod p), (xy.2 : ZMod p)) := by
    induction k with
    | zero =>
      simp [Nat.max_eq_left (NeZero.one_le (n := p))]
    | succ k ih =>
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hidx : 2 * k + 1 ≤ 2 * t := by omega
      have hget : verts.getD (2 * k + 1) (0, 0) =
          lazyShearWalkAtNat w (2 * w) (List.ofFn s) (decodePairNat w (List.ofFn s))
            (2 * k + 1) := by
        dsimp only [verts]
        rw [lazyShearWalkVertices_eq_map, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by simp; omega), Option.getD_some,
          List.getElem_map, List.getElem_range]
      have hlt := lazyShearWalkAtNat_lt (decodePairNat_lt w (List.ofFn s)).1
        (decodePairNat_lt w (List.ofFn s)).2 (2 * k + 1) (off := 2 * w) (steps := List.ofFn s)
      have hwalk :
          let v := lazyShearWalkAtNat w (2 * w) (List.ofFn s) (decodePairNat w (List.ofFn s))
            (2 * k + 1)
          ((v.1 : ZMod (2 ^ w)), (v.2 : ZMod (2 ^ w))) =
            (shearTranslation (2 ^ w)).lazy.walkAt
              (feistelWalkSeedEquiv rPoly chunk t s) (2 * k + 1) :=
        lazyShearWalkAtNat_cast_eq (w := w) (t := 2 * t) s hidx
      rw [hget, ← ih (Nat.le_of_succ_le hk), ← hwalk]
      exact feistel3NatStep_cast_eq (p := p) rPoly chunk _ hlt.1 _ _
  rw [feistelWalkPermEval, feistelWalkPerm, walkPerm_apply_eq_foldl]
  exact haux t le_rfl

section FeistelWalkPolyTime

open ComputableInPolyTime

/-- `extractFeistelCoeffs` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_extractFeistelCoeffs :
    ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × ℕ => extractFeistelCoeffs q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encProd (encProd (encProd encUnary encUnary) encUnary) encNat)
      (encList encNat) := by
  let EIn := encProd (encProd (encProd encUnary encUnary) encUnary) encNat
  have hrPoly : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.1.1.1) EIn encUnary := by
    polytime
  have hstep : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ =>
        (p.1.2 >>> ((p.1.1.2 * p.1.1.1.1 + p.2) * p.1.1.1.2)) % 2 ^ p.1.1.1.2)
      (encProd EIn encUnary) encNat := by
    let ES := encProd EIn encUnary
    have ha : ComputableInPolyTime (fun p : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => p.1.2) ES encNat := by
      polytime
    have hshiftU : ComputableInPolyTime
        (fun p : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => (p.1.1.2 * p.1.1.1.1 + p.2) * p.1.1.1.2)
        ES encUnary := by polytime
    have hchunk : ComputableInPolyTime (fun p : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => p.1.1.1.2)
        ES encUnary := by polytime
    exact binary_mod_two_pow (binary_shiftRight' ha (unary_to_binary.comp hshiftU)) hchunk
  unfold extractFeistelCoeffs
  exact mapWith (encP := EIn) (encA := encUnary) (encB := encNat) hstep id' (range.comp hrPoly)

/-- `feistel3NatStep` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_feistel3NatStep :
    ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × ℕ) × ℕ) × (ℕ × ℕ) =>
        feistel3NatStep q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2)
      (encProd (encProd (encProd (encProd encUnary encUnary) encUnary) encNat)
        (encProd encNat encNat))
      (encProd encNat encNat) := by
  let EPar := encProd (encProd (encProd encUnary encUnary) encUnary) encNat
  let EIn := encProd EPar (encProd encNat encNat)
  have hpU : ComputableInPolyTime (fun q : (((ℕ × ℕ) × ℕ) × ℕ) × (ℕ × ℕ) => q.1.1.1.1)
      EIn encUnary := by polytime
  have hpB : ComputableInPolyTime (fun q : (((ℕ × ℕ) × ℕ) × ℕ) × (ℕ × ℕ) => q.1.1.1.1)
      EIn encNat := unary_to_binary.comp hpU
  have hmB : ComputableInPolyTime (fun q : (((ℕ × ℕ) × ℕ) × ℕ) × (ℕ × ℕ) => max q.1.1.1.1 1)
      EIn encNat := binary_max' hpB (const 1)
  have hrPoly : ComputableInPolyTime (fun q : (((ℕ × ℕ) × ℕ) × ℕ) × (ℕ × ℕ) => q.1.1.1.2)
      EIn encUnary := by polytime
  have hchunk : ComputableInPolyTime (fun q : (((ℕ × ℕ) × ℕ) × ℕ) × (ℕ × ℕ) => q.1.1.2)
      EIn encUnary := by polytime
  have ha : ComputableInPolyTime (fun q : (((ℕ × ℕ) × ℕ) × ℕ) × (ℕ × ℕ) => q.1.2)
      EIn encNat := by polytime
  have hx : ComputableInPolyTime (fun q : (((ℕ × ℕ) × ℕ) × ℕ) × (ℕ × ℕ) => q.2.1)
      EIn encNat := by polytime
  have hy : ComputableInPolyTime (fun q : (((ℕ × ℕ) × ℕ) × ℕ) × (ℕ × ℕ) => q.2.2)
      EIn encNat := by polytime
  have hcoeffs (rnd : ℕ) : ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × ℕ) × ℕ) × (ℕ × ℕ) =>
        extractFeistelCoeffs q.1.1.1.2 q.1.1.2 rnd q.1.2) EIn (encList encNat) :=
    computableInPolyTime_extractFeistelCoeffs.comp (((hrPoly.prod hchunk).prod (const rnd)).prod ha)
  have hu : ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × ℕ) × ℕ) × (ℕ × ℕ) =>
        (q.2.1 + Polynomial.evalCoeffListMod q.1.1.1.1 q.2.2
          (extractFeistelCoeffs q.1.1.1.2 q.1.1.2 0 q.1.2)) % max q.1.1.1.1 1)
      EIn encNat :=
    binary_mod' (binary_add' hx (evalCoeffListMod hpB hy (hcoeffs 0))) hmB
  have hv : ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × ℕ) × ℕ) × (ℕ × ℕ) =>
        let u := (q.2.1 + Polynomial.evalCoeffListMod q.1.1.1.1 q.2.2
          (extractFeistelCoeffs q.1.1.1.2 q.1.1.2 0 q.1.2)) % max q.1.1.1.1 1
        (q.2.2 + Polynomial.evalCoeffListMod q.1.1.1.1 u
          (extractFeistelCoeffs q.1.1.1.2 q.1.1.2 1 q.1.2)) % max q.1.1.1.1 1)
      EIn encNat :=
    binary_mod' (binary_add' hy (evalCoeffListMod hpB hu (hcoeffs 1))) hmB
  have hw : ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × ℕ) × ℕ) × (ℕ × ℕ) =>
        let u := (q.2.1 + Polynomial.evalCoeffListMod q.1.1.1.1 q.2.2
          (extractFeistelCoeffs q.1.1.1.2 q.1.1.2 0 q.1.2)) % max q.1.1.1.1 1
        let v := (q.2.2 + Polynomial.evalCoeffListMod q.1.1.1.1 u
          (extractFeistelCoeffs q.1.1.1.2 q.1.1.2 1 q.1.2)) % max q.1.1.1.1 1
        (u + Polynomial.evalCoeffListMod q.1.1.1.1 v
          (extractFeistelCoeffs q.1.1.1.2 q.1.1.2 2 q.1.2)) % max q.1.1.1.1 1)
      EIn encNat :=
    binary_mod' (binary_add' hu (evalCoeffListMod hpB hv (hcoeffs 2))) hmB
  unfold feistel3NatStep
  exact hv.prod hw

private theorem polyTime_feistelWalkStep :
    let EVert := encProd encNat encNat
    let EPar := encProd (encProd (encProd encUnary encUnary) encUnary) (encList EVert)
    ComputableInPolyTime
      (fun s : ((((ℕ × ℕ) × ℕ) × List (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ =>
        feistel3NatStep s.1.1.1.1.1 s.1.1.1.1.2 s.1.1.1.2
          (s.1.1.2.getD (2 * s.2 + 1) (0, 0)).1 s.1.2)
      (encProd (encProd EPar EVert) encUnary) EVert := by
  let EVert := encProd encNat encNat
  let EPar := encProd (encProd (encProd encUnary encUnary) encUnary) (encList EVert)
  let ES := encProd (encProd EPar EVert) encUnary
  have hvertsS : ComputableInPolyTime
      (fun s : ((((ℕ × ℕ) × ℕ) × List (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ => s.1.1.2)
      ES (encList EVert) := by polytime
  have hidxS : ComputableInPolyTime
      (fun s : ((((ℕ × ℕ) × ℕ) × List (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ => 2 * s.2 + 1) ES encUnary := by
    polytime
  have hfstV : ComputableInPolyTime
      (fun s : ((((ℕ × ℕ) × ℕ) × List (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ =>
        (s.1.1.2.getD (2 * s.2 + 1) (0, 0)).1) ES encNat :=
    (fst _ _).comp (listGetDWithInput hvertsS hidxS (0, 0))
  have htrip : ComputableInPolyTime
      (fun s : ((((ℕ × ℕ) × ℕ) × List (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ => s.1.1.1)
      ES (encProd (encProd encUnary encUnary) encUnary) := by polytime
  have hst : ComputableInPolyTime
      (fun s : ((((ℕ × ℕ) × ℕ) × List (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ => s.1.2) ES EVert := by polytime
  exact computableInPolyTime_feistel3NatStep.comp ((htrip.prod hfstV).prod hst)

/-- `feistelWalkPermEval` is computable in uniform polynomial time on unary `(p, rPoly, chunk, t)`,
bit-list `seed`, and binary input coordinates `(x, y)`. -/
@[fun_prop]
theorem computableInPolyTime_feistelWalkPermEval :
    ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × (ℕ × ℕ)) × List Bool) × (ℕ × ℕ) =>
        feistelWalkPermEval q.1.1.1.1 q.1.1.1.2 q.1.1.2.1 q.1.1.2.2 q.1.2 q.2)
      (encProd
        (encProd (encProd (encProd encUnary encUnary) (encProd encUnary encUnary)) encBits)
        (encProd encNat encNat))
      (encProd encNat encNat) := by
  let EIn := encProd
    (encProd (encProd (encProd encUnary encUnary) (encProd encUnary encUnary)) encBits)
    (encProd encNat encNat)
  let EVert := encProd encNat encNat
  let EPar := encProd (encProd (encProd encUnary encUnary) encUnary) (encList EVert)
  have hpU : ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × (ℕ × ℕ)) × List Bool) × (ℕ × ℕ) => q.1.1.1.1) EIn encUnary := by
    polytime
  have hrPoly : ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × (ℕ × ℕ)) × List Bool) × (ℕ × ℕ) => q.1.1.1.2) EIn encUnary := by
    polytime
  have hchunk : ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × (ℕ × ℕ)) × List Bool) × (ℕ × ℕ) => q.1.1.2.1) EIn encUnary := by
    polytime
  have ht : ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × (ℕ × ℕ)) × List Bool) × (ℕ × ℕ) => q.1.1.2.2) EIn encUnary := by
    polytime
  have hseed : ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × (ℕ × ℕ)) × List Bool) × (ℕ × ℕ) => q.1.2) EIn encBits := by polytime
  have hw : ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × (ℕ × ℕ)) × List Bool) × (ℕ × ℕ) =>
        feistelWalkVertexWidth q.1.1.1.2 q.1.1.2.1) EIn encUnary := by
    polytime [feistelWalkVertexWidth]
  have hoff : ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × (ℕ × ℕ)) × List Bool) × (ℕ × ℕ) =>
        2 * feistelWalkVertexWidth q.1.1.1.2 q.1.1.2.1) EIn encUnary := by
    polytime [feistelWalkVertexWidth]
  have hverts : ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × (ℕ × ℕ)) × List Bool) × (ℕ × ℕ) =>
        lazyShearWalkVertices (feistelWalkVertexWidth q.1.1.1.2 q.1.1.2.1)
          (2 * feistelWalkVertexWidth q.1.1.1.2 q.1.1.2.1) q.1.2
          (decodePairNat (feistelWalkVertexWidth q.1.1.1.2 q.1.1.2.1) q.1.2)
          (2 * q.1.1.2.2))
      EIn (encList EVert) :=
    computableInPolyTime_lazyShearWalkVertices hw hoff (by polytime)
      hseed (polyTime_decodePairNat.comp (hw.prod hseed)) fun q => decodePairNat_lt _ _
  let parFn : (((ℕ × ℕ) × (ℕ × ℕ)) × List Bool) × (ℕ × ℕ) →
      (((ℕ × ℕ) × ℕ) × List (ℕ × ℕ)) := fun q =>
    (((q.1.1.1.1, q.1.1.1.2), q.1.1.2.1),
      lazyShearWalkVertices (feistelWalkVertexWidth q.1.1.1.2 q.1.1.2.1)
        (2 * feistelWalkVertexWidth q.1.1.1.2 q.1.1.2.1) q.1.2
        (decodePairNat (feistelWalkVertexWidth q.1.1.1.2 q.1.1.2.1) q.1.2) (2 * q.1.1.2.2))
  have hpar : ComputableInPolyTime parFn EIn EPar :=
    ((hpU.prod hrPoly).prod hchunk).prod hverts
  have hmB : ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × (ℕ × ℕ)) × List Bool) × (ℕ × ℕ) => max q.1.1.1.1 1) EIn encNat :=
    binary_max' (unary_to_binary.comp hpU) (const 1)
  let initFn : (((ℕ × ℕ) × (ℕ × ℕ)) × List Bool) × (ℕ × ℕ) → ℕ × ℕ :=
    fun q => (q.2.1 % max q.1.1.1.1 1, q.2.2 % max q.1.1.1.1 1)
  have hinit : ComputableInPolyTime initFn EIn EVert :=
    (binary_mod' (by polytime) hmB).prod (binary_mod' (by polytime) hmB)
  have hB : PolyBounded
      (fun q : (((ℕ × ℕ) × (ℕ × ℕ)) × List Bool) × (ℕ × ℕ) => (EIn q).length)
      (fun q => 3 * (max q.1.1.1.1 1 + 1) + 2) := by
    have hle (q : (((ℕ × ℕ) × (ℕ × ℕ)) × List Bool) × (ℕ × ℕ)) :
        3 * (max q.1.1.1.1 1 + 1) + 2 ≤ 6 * (EIn q).length + 8 := by
      dsimp only [EIn]
      enc_len
    growth_poly [hle]
  let stepFn : (((ℕ × ℕ) × ℕ) × List (ℕ × ℕ)) → ℕ × ℕ → ℕ → ℕ × ℕ :=
    fun par state j =>
      feistel3NatStep par.1.1.1 par.1.1.2 par.1.2 (par.2.getD (2 * j + 1) (0, 0)).1 state
  exact foldlWith (encA := encUnary) (encB := EVert) (encL := encList encUnary)
    (encP := EPar) (par := parFn) (list := fun q => List.range q.1.1.2.2) (init := initFn)
    (step := stepFn) hpar (range.comp ht) hinit polyTime_feistelWalkStep hB fun q i hi => by
      rw [List.length_range] at hi
      rw [List.take_range, Nat.min_eq_left hi]
      have hst :
          let st := (List.range i).foldl (stepFn (parFn q)) (initFn q)
          st.1 < max q.1.1.1.1 1 ∧ st.2 < max q.1.1.1.1 1 := by
        cases i with
        | zero => exact ⟨Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega)⟩
        | succ i =>
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          exact feistel3NatStep_lt _ _ _ _ _
      have hsz1 := (Nat.size_le_self _).trans_lt hst.1
      have hsz2 := (Nat.size_le_self _).trans_lt hst.2
      dsimp only [EVert]
      enc_len [encNat_apply, Nat.size_eq_bits_len]

end FeistelWalkPolyTime

/-- **Expander-walk Feistel Eulerian miss bound:** for a high-girth 1-detector on `Fin (p ^ 2)`
and any nonempty difference set `S_x` of size at most `r_bound` (`3 * r_bound ≤ rPoly`), whenever
the single-step statistical distance bound
`δ = 3 * rPoly * p / 2 ^ chunk + 2 * r_bound.choose 2 / p + r_bound.choose 2 / p ^ 2`
satisfies `δ ≤ 1 / 16`, the probability over `s : BitString (feistelWalkSeedLen rPoly chunk t)`
that `feistelWalkPerm p rPoly chunk t s` maps `S_x` to an Eulerian edge subset is at most
`1 / (p ^ 2 - r_bound + (g - 1) / 2).choose ((g - 1) / 2) + (1 - 1 / 16384) ^ t * √(p ^ (2 * r))`.
-/
theorem feistelWalkPerm_eulerian_prob_le {p m g r_bound rPoly chunk t : ℕ} [Fact p.Prime]
    (e : Fin (p ^ 2) ≃ ZMod p × ZMod p) {G : SimpleGraph (Fin m)} (hcyc : (g : ℕ∞) ≤ G.egirth)
    {edgeMap : Fin (p ^ 2) → Sym2 (Fin m)} (hinj : Function.Injective edgeMap)
    (hmem : ∀ e', edgeMap e' ∈ G.edgeSet) {S_x : Finset (Fin (p ^ 2))}
    (hSx_ne : S_x.Nonempty) (hkr : S_x.card ≤ r_bound) (h3r : 3 * r_bound ≤ rPoly)
    (hδ : (3 * rPoly : ℝ) * p / (2 ^ chunk : ℝ) +
      2 * (r_bound.choose 2 : ℝ) / p + (r_bound.choose 2 : ℝ) / p ^ 2 ≤ 1 / 16) :
    ((Finset.univ.filter fun s : BitString (feistelWalkSeedLen rPoly chunk t) =>
        IsEulerianEdgeSet edgeMap
          (S_x.image fun i => e.symm (feistelWalkPerm p rPoly chunk t s (e i)))).card : ℝ) /
        (Fintype.card (BitString (feistelWalkSeedLen rPoly chunk t)) : ℝ) ≤
      1 / (((p ^ 2 - r_bound + (g - 1) / 2).choose ((g - 1) / 2) : ℕ) : ℝ) +
        (1 - (1 : ℝ) / 16384) ^ t * Real.sqrt ((p ^ 2 : ℝ) ^ r_bound) := by
  classical
  let w := feistelWalkVertexWidth rPoly chunk
  have hnz : NeZero (2 ^ w) := ⟨by positivity⟩
  let k := S_x.card
  let x₀ : Fin k ↪ ZMod p × ZMod p := (S_x.orderEmbOfFin rfl).toEmbedding.trans e.toEmbedding
  let _ : Nonempty (Fin k ↪ ZMod p × ZMod p) := ⟨x₀⟩
  let E : Finset (Fin k ↪ ZMod p × ZMod p) :=
    Finset.univ.filter fun y =>
      IsEulerianEdgeSet edgeMap (Finset.univ.image fun i : Fin k => e.symm (y i))
  let δ : ℝ := (3 * rPoly : ℝ) * p / (2 ^ chunk : ℝ) +
    2 * (r_bound.choose 2 : ℝ) / p + (r_bound.choose 2 : ℝ) / p ^ 2
  have hδ0 : 0 ≤ δ := by positivity
  have hch : (k.choose 2 : ℝ) ≤ (r_bound.choose 2 : ℝ) := by
    exact_mod_cast Nat.choose_le_choose 2 hkr
  have h3k : 3 * k ≤ rPoly := (Nat.mul_le_mul_left 3 hkr).trans h3r
  let Gwalk := (shearTranslation (2 ^ w)).lazy
  let πV : (ZMod (2 ^ w) × ZMod (2 ^ w)) → Equiv.Perm (Fin k ↪ ZMod p × ZMod p) :=
    fun v => embPerm (vertexFeistelPerm p rPoly chunk v)
  have hstep (y : Fin k ↪ ZMod p × ZMod p) :
      dist ((PMF.uniformOfFintype (ZMod (2 ^ w) × ZMod (2 ^ w))).map fun v => πV v y)
        (PMF.uniformOfFintype (Fin k ↪ ZMod p × ZMod p)) ≤ δ ∧
      dist ((PMF.uniformOfFintype (ZMod (2 ^ w) × ZMod (2 ^ w))).map fun v => (πV v).symm y)
        (PMF.uniformOfFintype (Fin k ↪ ZMod p × ZMod p)) ≤ δ := by
    obtain ⟨h1, h2⟩ := vertexFeistelPerm_tuple_dist_le (p := p) rPoly chunk k h3k y
    have hδ_le : (3 * rPoly : ℝ) * p / (2 ^ chunk : ℝ) +
        2 * (k.choose 2 : ℝ) / p + (k.choose 2 : ℝ) / p ^ 2 ≤ δ := by dsimp only [δ]; gcongr
    exact ⟨h1.trans hδ_le, h2.trans hδ_le⟩
  have hρ : (1 - (1 : ℝ) / 8192) ^ 2 + (1 - (1 - (1 : ℝ) / 8192) ^ 2) * (4 * δ ^ 2 + 2 * δ) ≤
      (1 - (1 : ℝ) / 16384) ^ 2 := by
    have hq : 4 * δ ^ 2 + 2 * δ ≤ 1 / 4 := by nlinarith
    have h1m : 0 ≤ 1 - (1 - (1 : ℝ) / 8192) ^ 2 := by norm_num
    nlinarith
  have hamp := expanderWalkPerm_event_prob_le Gwalk πV
    (spectralExpansion_lazy_shearTranslation_le (2 ^ w)) hδ0 (by nlinarith)
    (by norm_num) hρ (fun y => (hstep y).1) (fun y => (hstep y).2) E x₀ t
  have hcardE : (E.card : ℝ) / Fintype.card (Fin k ↪ ZMod p × ZMod p) ≤
      1 / (((p ^ 2 - r_bound + (g - 1) / 2).choose ((g - 1) / 2) : ℕ) : ℝ) := by
    have hq_eq : ((PMF.uniformOfFintype (Fin k ↪ ZMod p × ZMod p)).toOuterMeasure
        (E : Set _)).toReal = (E.card : ℝ) / Fintype.card (Fin k ↪ ZMod p × ZMod p) := by
      rw [Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]; simp
    rw [← hq_eq, ← uniformPerm_map_embedding_eq_uniform x₀]
    have hset : (E : Set (Fin k ↪ ZMod p × ZMod p)) =
        {y | IsEulerianEdgeSet edgeMap (Finset.univ.image fun i : Fin k => e.symm (y i))} := by
      ext y; simp [E]
    rw [hset]
    refine (tuple_event_prob e S_x (IsEulerianEdgeSet edgeMap) id).trans_le ?_
    refine le_trans (le_of_eq ?_) (perm_eulerian_prob_le hcyc hinj hmem hSx_ne hkr)
    congr 2
    · exact congrArg Nat.cast (card_equiv (Equiv.permCongr e.symm) fun π => by
        simp only [mem_filter, mem_univ, true_and, id_eq]; rfl)
    · simp [Fintype.card_perm, sq]
  have hcardV : (Fintype.card (Fin k ↪ ZMod p × ZMod p) : ℝ) ≤ (p ^ 2 : ℝ) ^ r_bound := by
    have h1 : Fintype.card (Fin k ↪ ZMod p × ZMod p) ≤ (p ^ 2) ^ r_bound := by
      rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_prod, ZMod.card, ← sq]
      exact (Nat.descFactorial_le_pow (p ^ 2) k).trans
        (Nat.pow_le_pow_right (by have := (Fact.out : p.Prime).pos; positivity) hkr)
    exact_mod_cast h1
  have hseed_eq :
      ((Finset.univ.filter fun s : BitString (feistelWalkSeedLen rPoly chunk t) =>
          IsEulerianEdgeSet edgeMap
            (S_x.image fun i => e.symm (feistelWalkPerm p rPoly chunk t s (e i)))).card : ℝ) /
          (Fintype.card (BitString (feistelWalkSeedLen rPoly chunk t)) : ℝ) =
        ((Finset.univ.filter fun q : (ZMod (2 ^ w) × ZMod (2 ^ w)) ×
            (Fin (2 * t) → (Fin 4 × Bool) ⊕ (Fin 4 × Bool)) =>
          walkPerm Gwalk πV t q x₀ ∈ E).card : ℝ) /
          (Fintype.card ((ZMod (2 ^ w) × ZMod (2 ^ w)) ×
            (Fin (2 * t) → (Fin 4 × Bool) ⊕ (Fin 4 × Bool))) : ℝ) := by
    let eqv := feistelWalkSeedEquiv rPoly chunk t
    congr 1
    · exact congrArg Nat.cast (card_equiv eqv fun s => by
        simp only [mem_filter, mem_univ, true_and, E]
        have hperm : walkPerm Gwalk πV t (eqv s) = embPerm (feistelWalkPerm p rPoly chunk t s) :=
          (embPerm_walkPerm Gwalk (vertexFeistelPerm p rPoly chunk) t (eqv s)).symm
        rw [hperm, embPerm_apply]
        have him : Finset.univ.image (fun i : Fin k =>
            e.symm ((x₀.trans (feistelWalkPerm p rPoly chunk t s).toEmbedding) i)) =
            S_x.image fun j => e.symm (feistelWalkPerm p rPoly chunk t s (e j)) := by
          ext a
          simp only [mem_image, mem_univ, true_and]
          refine ⟨fun ⟨i, hi⟩ => ⟨_, S_x.orderEmbOfFin_mem rfl i, hi⟩, ?_⟩
          rintro ⟨j, hj, rfl⟩
          obtain ⟨i, rfl⟩ := (show j ∈ Set.range (S_x.orderEmbOfFin rfl) by
            rw [range_orderEmbOfFin]; exact hj)
          exact ⟨i, rfl⟩
        rw [him])
    · exact congrArg Nat.cast (Fintype.card_congr eqv)
  rw [hseed_eq]
  exact hamp.trans (add_le_add hcardE
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hcardV) (by positivity)))

end FeistelWalkPerm

end Cslib.MCSP.SharpMagnification
