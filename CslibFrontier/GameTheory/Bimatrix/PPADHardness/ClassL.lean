/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.TFNP.Subclasses.GCircuit.Basic
public import CslibFrontier.GameTheory.Bimatrix.PPADHardness.WellSupported
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Class `L` bimatrix games and generalized circuit simulation

This module formalizes Section 6 and Appendix D of Chen, Deng, and Teng [ChenDengTeng2009]
(pp. 22-26 and 52-53): the Generalized Matching Pennies prototype `G* = (A*, -A*)`, Class `L`
(`BimatrixGame.InClassL`, Definition 6.1), Nearly Uniform Capacities (Lemma 6.2), the nine sparse
gate gadget matrices `L[T], R[T]` (Figure 3), and the simulation game `gcircuitGame S` (Lemmas 6.3
and 6.4).

## Coordinates and capacity scale

Strategies live on `Fin K × Bool`, where `(v, false)` corresponds to CDT's odd index `2k - 1`
carrying `x[v] = nodeVal x v` and `(v, true)` corresponds to CDT's even index `2k` carrying
`nodeCap x v - nodeVal x v`. Setting the Generalized Matching Pennies block parameter to
`M = 4 * K ^ 3` (still satisfying `M + 1 ≤ 8 * K ^ 3 = (2 * K) ^ 3 = N ^ 3`, Property A1) tightens
Lemma 6.2's capacity tolerance from `1 / K ^ 3` to `ε₀ = 1 / (2 * K ^ 3)`.

With `4 ≤ K` and `ε₀ = 1 / (2 * K ^ 3)`, every `ε₀`-well-supported Nash equilibrium `(x, y)` of
`gcircuitGame S` satisfies `GCircuit.IsApproxSolutionWith S (3 * ε₀) ε₀` (strengthening the
Boolean input margin to `3 * ε₀` on `or`, `and`, `not` while keeping all outputs at `ε₀`), so
dyadic `1 / (8 * K ^ 3)`-grid rounding (`GCircuit.IsApproxSolutionWith.poly3GCircuit_roundGrid`)
immediately yields a polynomially bounded rational `1 / K ^ 3`-approximate solution of `S`.

## Main definitions

* `Cslib.GameTheory.BimatrixGame.nodeVal`, `Cslib.GameTheory.BimatrixGame.nodeCap`: node value
  `x[v]` and pair capacity `x_C[v]` on `Fin K × Bool`.
* `Cslib.GameTheory.BimatrixGame.gmpMat`: block-diagonal Generalized Matching Pennies prototype
  matrix `A*`.
* `Cslib.GameTheory.BimatrixGame.InClassL`: Class `L` bimatrix games (CDT Definition 6.1).
* `Cslib.GameTheory.BimatrixGame.gateUsesSwap`, `Cslib.GameTheory.BimatrixGame.gateLEntry`,
  `Cslib.GameTheory.BimatrixGame.gateREntry`, `Cslib.GameTheory.BimatrixGame.gcircuitEntryA`,
  `Cslib.GameTheory.BimatrixGame.gcircuitEntryB`, `Cslib.GameTheory.BimatrixGame.gcircuitGame`:
  Figure 3 gadget matrices and the simulation game `G_S`.

## Main results

* `Cslib.GameTheory.BimatrixGame.InClassL.nearlyUniformCapacities_of_bounds`,
  `Cslib.GameTheory.BimatrixGame.InClassL.nearlyUniformCapacities`: CDT Lemma 6.2 (every
  `1`-WSNE of a Class `L` game has capacities within `1 / (2 * K ^ 3)` of `1 / K`).
* `Cslib.GameTheory.BimatrixGame.gcircuitGame_inClassL`,
  `Cslib.GameTheory.BimatrixGame.abs_gcircuitEntry_le`: CDT Lemma 6.3 and Property A1
  (`gcircuitGame S` lies in Class `L` at `M = 4 * K ^ 3` with entries bounded by `(2 * K) ^ 3`).
* `Cslib.GameTheory.BimatrixGame.gcircuitGame_isApproxSolutionWith`: CDT Lemma 6.4 (all nine gate
  gadgets from Section 6.4 and Appendix D, with strengthened `3 / (2 * K ^ 3)` Boolean input
  margin).

## References

* [X. Chen, X. Deng, and S.-H. Teng, *Settling the Complexity of Computing Two-Player Nash
  Equilibria*][ChenDengTeng2009], Section 6 (pp. 22-26, Figure 3, Definition 6.1, Lemmas 6.2-6.4)
  and Appendix D (pp. 52-53).
* Reuses in-repo generalized-circuit definitions and game-theory infrastructure authored by
  Samuel Schlesinger.
-/

public section

namespace Cslib.GameTheory.BimatrixGame

open Finset Matrix
open Cslib.Complexity Cslib.Complexity.GCircuit

/-! ### Node values, capacities, and Class `L` (CDT Section 6.3) -/

/-- Value `x[v] = x (v, false)` encoded by strategy `x : Fin K × Bool → ℝ` at node `v`. -/
@[expose] def nodeVal {K : ℕ} (x : Fin K × Bool → ℝ) (v : Fin K) : ℝ :=
  x (v, false)

/-- Pair capacity `x_C[v] = x (v, false) + x (v, true)` of node `v` under strategy `x`. -/
@[expose] def nodeCap {K : ℕ} (x : Fin K × Bool → ℝ) (v : Fin K) : ℝ :=
  x (v, false) + x (v, true)

@[simp, scoped grind =]
theorem nodeVal_apply {K : ℕ} (x : Fin K × Bool → ℝ) (v : Fin K) :
    nodeVal x v = x (v, false) :=
  rfl

@[simp, scoped grind =]
theorem nodeCap_apply {K : ℕ} (x : Fin K × Bool → ℝ) (v : Fin K) :
    nodeCap x v = x (v, false) + x (v, true) :=
  rfl

theorem sum_nodeCap_eq_one {K : ℕ} {x : Fin K × Bool → ℝ} (hx : IsMixedStrategy x) :
    ∑ v : Fin K, nodeCap x v = 1 := by
  have h := hx.sum_eq_one
  rw [Fintype.sum_prod_type] at h
  simpa only [nodeCap, Fintype.sum_bool, add_comm] using h

theorem nodeVal_nonneg {K : ℕ} {x : Fin K × Bool → ℝ} (hx : IsMixedStrategy x) (v : Fin K) :
    0 ≤ nodeVal x v :=
  hx.nonneg (v, false)

theorem nodeVal_le_nodeCap {K : ℕ} {x : Fin K × Bool → ℝ} (hx : IsMixedStrategy x) (v : Fin K) :
    nodeVal x v ≤ nodeCap x v := by
  simp only [nodeVal, nodeCap, le_add_iff_nonneg_right]
  exact hx.nonneg (v, true)

theorem nodeCap_nonneg {K : ℕ} {x : Fin K × Bool → ℝ} (hx : IsMixedStrategy x) (v : Fin K) :
    0 ≤ nodeCap x v :=
  add_nonneg (hx.nonneg (v, false)) (hx.nonneg (v, true))

/-- Block-diagonal prototype matrix `A*` of Generalized Matching Pennies with parameter `M`: each
diagonal `2 × 2` block `(v, ·) × (v, ·)` has entries `M` and off-diagonal blocks are `0`. -/
@[expose] def gmpMat (K : ℕ) (M : ℝ) : Matrix (Fin K × Bool) (Fin K × Bool) ℝ :=
  fun p q => if p.1 = q.1 then M else 0

@[simp, scoped grind =]
theorem gmpMat_apply (K : ℕ) (M : ℝ) (p q : Fin K × Bool) :
    gmpMat K M p q = if p.1 = q.1 then M else 0 :=
  rfl

/-- **Class `L`** (Definition 6.1 of [ChenDengTeng2009], Section 6.3): `G = (A, B)` belongs to
Class `L` at parameter `M` if all entries of `A - A*` and `B - (-A*)` lie in `[0, 1]`. -/
def InClassL (K : ℕ) (M : ℝ) (G : BimatrixGame (Fin K × Bool) (Fin K × Bool)) : Prop :=
  (∀ p q, G.A p q - gmpMat K M p q ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ p q, G.B p q + gmpMat K M p q ∈ Set.Icc (0 : ℝ) 1)

/-- Unfolding lemma for `InClassL`. -/
theorem inClassL_iff (K : ℕ) (M : ℝ) (G : BimatrixGame (Fin K × Bool) (Fin K × Bool)) :
    InClassL K M G ↔
      (∀ p q, G.A p q - gmpMat K M p q ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ p q, G.B p q + gmpMat K M p q ∈ Set.Icc (0 : ℝ) 1) :=
  Iff.rfl

private lemma gmpMat_mulVec (K : ℕ) (M : ℝ) (y : Fin K × Bool → ℝ) (v : Fin K) (b : Bool) :
    (gmpMat K M *ᵥ y) (v, b) = M * nodeCap y v := by
  simp only [Matrix.mulVec, dotProduct, gmpMat, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, nodeCap]
  ring

private lemma vecMul_gmpMat (K : ℕ) (M : ℝ) (x : Fin K × Bool → ℝ) (v : Fin K) (b : Bool) :
    (x ᵥ* gmpMat K M) (v, b) = M * nodeCap x v := by
  simp only [Matrix.vecMul, dotProduct, gmpMat, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, nodeCap]
  ring

/-- CDT Equation (1): row payoff bounds for a Class `L` game. -/
theorem InClassL.mulVec_bounds {K : ℕ} {M : ℝ} {G : BimatrixGame (Fin K × Bool) (Fin K × Bool)}
    (hL : InClassL K M G) {y : Fin K × Bool → ℝ} (hy : IsMixedStrategy y) (v : Fin K) (b : Bool) :
    M * nodeCap y v ≤ (G.A *ᵥ y) (v, b) ∧ (G.A *ᵥ y) (v, b) ≤ M * nodeCap y v + 1 := by
  have hdecomp : (G.A *ᵥ y) (v, b) - M * nodeCap y v =
      ∑ q : Fin K × Bool, (G.A (v, b) q - gmpMat K M (v, b) q) * y q := by
    rw [← gmpMat_mulVec K M y v b]
    simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib, sub_mul]
  have hlo : 0 ≤ ∑ q : Fin K × Bool, (G.A (v, b) q - gmpMat K M (v, b) q) * y q :=
    Finset.sum_nonneg fun q _ => mul_nonneg (hL.1 (v, b) q).1 (hy.nonneg q)
  have hhi : ∑ q : Fin K × Bool, (G.A (v, b) q - gmpMat K M (v, b) q) * y q ≤ 1 := by
    calc ∑ q : Fin K × Bool, (G.A (v, b) q - gmpMat K M (v, b) q) * y q
        ≤ ∑ q : Fin K × Bool, 1 * y q :=
          Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_right (hL.1 (v, b) q).2 (hy.nonneg q)
      _ = 1 := by simp [hy.sum_eq_one]
  exact ⟨by linarith, by linarith⟩

/-- CDT Equation (2): column payoff bounds for a Class `L` game. -/
theorem InClassL.vecMul_bounds {K : ℕ} {M : ℝ} {G : BimatrixGame (Fin K × Bool) (Fin K × Bool)}
    (hL : InClassL K M G) {x : Fin K × Bool → ℝ} (hx : IsMixedStrategy x) (v : Fin K) (b : Bool) :
    -M * nodeCap x v ≤ (x ᵥ* G.B) (v, b) ∧ (x ᵥ* G.B) (v, b) ≤ -M * nodeCap x v + 1 := by
  have hdecomp : (x ᵥ* G.B) (v, b) - -M * nodeCap x v =
      ∑ p : Fin K × Bool, x p * (G.B p (v, b) + gmpMat K M p (v, b)) := by
    rw [neg_mul, sub_neg_eq_add, ← vecMul_gmpMat K M x v b]
    simp only [Matrix.vecMul, dotProduct, ← Finset.sum_add_distrib, mul_add]
  have hlo : 0 ≤ ∑ p : Fin K × Bool, x p * (G.B p (v, b) + gmpMat K M p (v, b)) :=
    Finset.sum_nonneg fun p _ => mul_nonneg (hx.nonneg p) (hL.2 p (v, b)).1
  have hhi : ∑ p : Fin K × Bool, x p * (G.B p (v, b) + gmpMat K M p (v, b)) ≤ 1 := by
    calc ∑ p : Fin K × Bool, x p * (G.B p (v, b) + gmpMat K M p (v, b))
        ≤ ∑ p : Fin K × Bool, x p * 1 :=
          Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hL.2 p (v, b)).2 (hx.nonneg p)
      _ = 1 := by simp [hx.sum_eq_one]
  exact ⟨by linarith, by linarith⟩

private lemma exists_gap_of_abs_sub_gt {K : ℕ} {f : Fin K → ℝ} {ε : ℝ}
    (hsum : ∑ u : Fin K, f u = 1) {v : Fin K} (hgt : ε < |f v - (1 : ℝ) / (K : ℝ)|) :
    ∃ u₁ u₂ : Fin K, ε < f u₁ - f u₂ := by
  have hK : 0 < K := Nat.pos_of_ne_zero fun h => Fin.elim0 (h ▸ v)
  have havg : ∑ _u : Fin K, ((1 : ℝ) / (K : ℝ)) = 1 := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero (R := ℝ).2 hK.ne')]
  rcases lt_abs.1 hgt with hhi | hlo
  · have hex : ∃ u₂ : Fin K, f u₂ ≤ (1 : ℝ) / (K : ℝ) := by
      by_contra hall
      push Not at hall
      have hlt : ∑ _u : Fin K, ((1 : ℝ) / (K : ℝ)) < ∑ u : Fin K, f u :=
        Finset.sum_lt_sum (fun u _ => (hall u).le) ⟨v, Finset.mem_univ v, hall v⟩
      linarith
    obtain ⟨u₂, hu₂⟩ := hex
    exact ⟨v, u₂, by linarith⟩
  · have hex : ∃ u₁ : Fin K, (1 : ℝ) / (K : ℝ) ≤ f u₁ := by
      by_contra hall
      push Not at hall
      have hlt : ∑ u : Fin K, f u < ∑ _u : Fin K, ((1 : ℝ) / (K : ℝ)) :=
        Finset.sum_lt_sum (fun u _ => (hall u).le) ⟨v, Finset.mem_univ v, hall v⟩
      linarith
    obtain ⟨u₁, hu₁⟩ := hex
    exact ⟨u₁, v, by linarith⟩

/-- **CDT Lemma 6.2 (Nearly Uniform Capacities, general form):** for any `t`-WSNE (`t ≤ 1`) of a
Class `L` game with `2 < M / K`, every node pair has capacity within `2 / M` of `1 / K`. -/
theorem InClassL.nearlyUniformCapacities_of_bounds {K : ℕ} {M t : ℝ}
    {G : BimatrixGame (Fin K × Bool) (Fin K × Bool)} {x y : Fin K × Bool → ℝ}
    (hL : InClassL K M G) (ht : t ≤ 1) (hMK : 2 < M / (K : ℝ))
    (hws : G.IsWellSupportedNash t x y) (v : Fin K) :
    |nodeCap x v - (1 : ℝ) / (K : ℝ)| ≤ 2 / M ∧ |nodeCap y v - (1 : ℝ) / (K : ℝ)| ≤ 2 / M := by
  obtain ⟨hx, hy, hws1, hws2⟩ := isWellSupportedNash_iff.1 hws
  have hKpos : (0 : ℝ) < (K : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero fun h => Fin.elim0 (h ▸ v)
  have hMpos : 0 < M := by
    have := (lt_div_iff₀ hKpos).1 hMK
    linarith
  have h2M_lt : 2 / M < (1 : ℝ) / (K : ℝ) := by
    rw [div_lt_div_iff₀ hMpos hKpos]
    linarith [(lt_div_iff₀ hKpos).1 hMK]
  have hM2 : M * (2 / M) = 2 := mul_div_cancel₀ 2 hMpos.ne'
  have havg : ∑ _w : Fin K, ((1 : ℝ) / (K : ℝ)) = 1 := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ hKpos.ne']
  have hy0_imp_x0 : ∀ u : Fin K, nodeCap y u = 0 → nodeCap x u = 0 := fun u hu => by
    have hex : ∃ u' : Fin K, (1 : ℝ) / (K : ℝ) ≤ nodeCap y u' := by
      by_contra hall
      push Not at hall
      have hlt : ∑ w : Fin K, nodeCap y w < ∑ _w : Fin K, ((1 : ℝ) / (K : ℝ)) :=
        Finset.sum_lt_sum (fun w _ => (hall w).le) ⟨u, Finset.mem_univ u, hall u⟩
      linarith [sum_nodeCap_eq_one hy]
    obtain ⟨u', hu'⟩ := hex
    have hzero (b : Bool) : x (u, b) = 0 := hws1 (u, b) (u', false) (by
      have h2 := (hL.mulVec_bounds hy u b).2
      rw [hu, mul_zero, zero_add] at h2
      have h3 : M / (K : ℝ) ≤ M * nodeCap y u' := by
        rw [div_eq_mul_inv, ← one_div]
        exact mul_le_mul_of_nonneg_left hu' hMpos.le
      linarith [(hL.mulVec_bounds hy u' false).1])
    simp [nodeCap, hzero false, hzero true]
  have hx_bound (u : Fin K) : |nodeCap x u - (1 : ℝ) / (K : ℝ)| ≤ 2 / M := by
    by_contra hnot
    obtain ⟨u₁, u₂, hgap⟩ := exists_gap_of_abs_sub_gt (sum_nodeCap_eq_one hx) (not_le.1 hnot)
    have hmul := mul_lt_mul_of_pos_left hgap hMpos
    have hzero (b : Bool) : y (u₁, b) = 0 := hws2 (u₁, b) (u₂, false)
      (by linarith [(hL.vecMul_bounds hx u₂ false).1, (hL.vecMul_bounds hx u₁ b).2])
    have hxu1 := hy0_imp_x0 u₁ (by simp [nodeCap, hzero false, hzero true])
    linarith [nodeCap_nonneg hx u₂, div_pos (by norm_num : (0 : ℝ) < 2) hMpos]
  have hy_bound (u : Fin K) : |nodeCap y u - (1 : ℝ) / (K : ℝ)| ≤ 2 / M := by
    by_contra hnot
    obtain ⟨u₁, u₂, hgap⟩ := exists_gap_of_abs_sub_gt (sum_nodeCap_eq_one hy) (not_le.1 hnot)
    have hzero (b : Bool) : x (u₂, b) = 0 := hws1 (u₂, b) (u₁, false) (by
      linarith [mul_lt_mul_of_pos_left hgap hMpos,
        (hL.mulVec_bounds hy u₁ false).1, (hL.mulVec_bounds hy u₂ b).2])
    linarith [show nodeCap x u₂ = 0 by simp [nodeCap, hzero false, hzero true],
      (abs_sub_le_iff.1 (hx_bound u₂)).2]
  exact ⟨hx_bound v, hy_bound v⟩

/-- **CDT Lemma 6.2 (specialized to `M = 4 * K ^ 3`, `ε₀ = 1 / (2 * K ^ 3)`):** every `t`-WSNE
(`t ≤ 1`) of a Class `L` game has every node capacity within `1 / (2 * K ^ 3)` of `1 / K`. -/
theorem InClassL.nearlyUniformCapacities {K : ℕ}
    {G : BimatrixGame (Fin K × Bool) (Fin K × Bool)} {x y : Fin K × Bool → ℝ}
    (hL : InClassL K (4 * (K : ℝ) ^ 3) G) {t : ℝ} (ht : t ≤ 1)
    (hws : G.IsWellSupportedNash t x y) (v : Fin K) :
    |nodeCap x v - (1 : ℝ) / (K : ℝ)| ≤ 1 / (2 * (K : ℝ) ^ 3) ∧
      |nodeCap y v - (1 : ℝ) / (K : ℝ)| ≤ 1 / (2 * (K : ℝ) ^ 3) := by
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero fun h => Fin.elim0 (h ▸ v)
  have hKne : (K : ℝ) ≠ 0 := by positivity
  have h := hL.nearlyUniformCapacities_of_bounds ht (by
    rw [show 4 * (K : ℝ) ^ 3 / (K : ℝ) = 4 * (K : ℝ) ^ 2 by field_simp [hKne]]
    nlinarith) hws v
  have heq : (2 : ℝ) / (4 * (K : ℝ) ^ 3) = 1 / (2 * (K : ℝ) ^ 3) := by ring
  rwa [heq] at h

/-! ### CDT Figure 3 sparse gate gadgets and the simulation game `gcircuitGame` -/

/-- Whether gate `g` uses the flipped off-diagonal `2 × 2` block in CDT Figure 3 (`const`, `lt`,
`not` use `L_{2k-1,2k} = L_{2k,2k-1} = 1`; all other gates use `L_{2k-1,2k-1} = L_{2k,2k} = 1`). -/
@[expose] def gateUsesSwap (k : GateKind) : Bool :=
  match k with
  | .const | .lt | .not => true
  | _ => false

/-- Rational entry of CDT Figure 3's left gadget matrix `L[g]` at row `(r, rb)`,
column `(c, cb)`. -/
@[expose] def gateLEntry (g : GCircuitGate) (r : ℕ) (rb : Bool) (c : ℕ) (cb : Bool) : ℚ :=
  if r = g.out ∧ c = g.out then
    if gateUsesSwap g.kind then
      if rb ≠ cb then 1 else 0
    else
      if rb = cb then 1 else 0
  else 0

/-- Rational entry of CDT Figure 3's right gadget matrix `R[g]` at row `(r, rb)`,
column `(c, cb)`. -/
@[expose] def gateREntry (K : ℕ) (g : GCircuitGate) (r : ℕ) (rb : Bool) (c : ℕ) (cb : Bool) : ℚ :=
  if c = g.out then
    match g.kind, cb with
    | .const, false => if r = g.out ∧ rb = false then 1 else 0
    | .const, true => g.alpha
    | .mulConst, false => if r = g.in1 ∧ rb = false then g.alpha else 0
    | .mulConst, true => if r = g.out ∧ rb = false then 1 else 0
    | .copy, false => if r = g.in1 ∧ rb = false then 1 else 0
    | .copy, true => if r = g.out ∧ rb = false then 1 else 0
    | .add, false => if (r = g.in1 ∨ r = g.in2) ∧ rb = false then 1 else 0
    | .add, true => if r = g.out ∧ rb = false then 1 else 0
    | .sub, false => if r = g.in1 ∧ rb = false then 1 else 0
    | .sub, true => if (r = g.in2 ∨ r = g.out) ∧ rb = false then 1 else 0
    | .lt, false => if r = g.in1 ∧ rb = false then 1 else 0
    | .lt, true => if r = g.in2 ∧ rb = false then 1 else 0
    | .or, false => if (r = g.in1 ∨ r = g.in2) ∧ rb = false then 1 else 0
    | .or, true => (1 : ℚ) / (2 * (K : ℚ))
    | .and, false => if (r = g.in1 ∨ r = g.in2) ∧ rb = false then 1 else 0
    | .and, true => (3 : ℚ) / (2 * (K : ℚ))
    | .not, false => if r = g.in1 ∧ rb = false then 1 else 0
    | .not, true => if r = g.in1 ∧ rb = true then 1 else 0
  else 0

/-- Rational payoff entry `A_S((r, rb), (c, cb)) = A* + ∑_{g ∈ S.gates} L[g]` at `M = 4 * K ^ 3`. -/
@[expose] def gcircuitEntryA (S : GCircuitCode) (r : ℕ) (rb : Bool) (c : ℕ) (cb : Bool) : ℚ :=
  (if r = c then 4 * (S.numNodes : ℚ) ^ 3 else 0) +
    (S.gates.map fun g => gateLEntry g r rb c cb).sum

/-- Rational payoff entry `B_S((r, rb), (c, cb)) = -A* + ∑_{g ∈ S.gates} R[g]`
at `M = 4 * K ^ 3`. -/
@[expose] def gcircuitEntryB (S : GCircuitCode) (r : ℕ) (rb : Bool) (c : ℕ) (cb : Bool) : ℚ :=
  (if r = c then -(4 * (S.numNodes : ℚ) ^ 3) else 0) +
    (S.gates.map fun g => gateREntry S.numNodes g r rb c cb).sum

/-- The `2K × 2K` Class `L` bimatrix game `G_S = (A_S, B_S)` simulating generalized circuit `S`
(CDT Section 6.2, Figure 3, with `M = 4 * K ^ 3`). -/
@[expose] noncomputable def gcircuitGame (S : GCircuitCode) :
    BimatrixGame (Fin S.numNodes × Bool) (Fin S.numNodes × Bool) :=
  ⟨fun p q => (gcircuitEntryA S p.1.val p.2 q.1.val q.2 : ℝ),
   fun p q => (gcircuitEntryB S p.1.val p.2 q.1.val q.2 : ℝ)⟩

private lemma gateLEntry_mem_Icc (g : GCircuitGate) (r : ℕ) (rb : Bool) (c : ℕ) (cb : Bool) :
    gateLEntry g r rb c cb ∈ Set.Icc (0 : ℚ) 1 := by
  dsimp only [gateLEntry]
  split_ifs <;> norm_num

private lemma gateREntry_mem_Icc {K : ℕ} (hK : 2 ≤ K) {g : GCircuitGate} (hg : g.WellFormed K)
    (r : ℕ) (rb : Bool) (c : ℕ) (cb : Bool) :
    gateREntry K g r rb c cb ∈ Set.Icc (0 : ℚ) 1 := by
  have hK2 : (2 : ℚ) ≤ (K : ℚ) := by exact_mod_cast hK
  have hKpos : (0 : ℚ) < (K : ℚ) := by linarith
  obtain ⟨-, hkind⟩ := (GCircuitGate.wellFormed_iff K g).1 hg
  by_cases hc : c = g.out
  · simp only [gateREntry, hc, ↓reduceIte]
    cases hk : g.kind <;> cases cb <;> simp only [hk] at hkind ⊢ <;>
      first
      | exact ⟨hkind.1, hkind.2.trans (by
          rw [div_le_one hKpos]
          linarith)⟩
      | exact ⟨by positivity, by
          rw [div_le_one (by positivity)]
          linarith⟩
      | (split_ifs <;> first | exact hkind.2 | norm_num)
  · simp only [gateREntry, hc, ↓reduceIte]
    norm_num

private lemma list_sum_map_eq_of_mem {α : Type*} {l : List α} {k : α → ℕ}
    (hnodup : (l.map k).Nodup) {f : α → ℚ} {a : α} (ha : a ∈ l)
    (hzero : ∀ b ∈ l, k b ≠ k a → f b = 0) :
    (l.map f).sum = f a := by
  induction l with
  | nil => exact nomatch ha
  | cons c t ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnodup
    obtain ⟨hnotmem, hnodup_t⟩ := hnodup
    rcases List.mem_cons.1 ha with rfl | hat
    · have ht0 : (t.map f).sum = 0 := List.sum_eq_zero fun y hy => by
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
        exact hzero b (List.mem_cons_of_mem _ hb) fun hkb => hnotmem ⟨b, hb, hkb⟩
      simp [ht0]
    · have hkc : k c ≠ k a := fun h => hnotmem ⟨a, hat, h.symm⟩
      simp [hzero c List.mem_cons_self hkc,
        ih hnodup_t hat fun b hb => hzero b (List.mem_cons_of_mem c hb)]

private lemma list_sum_map_eq_single_or_zero {α : Type*} {l : List α} {k : α → ℕ}
    (hnodup : (l.map k).Nodup) {f : α → ℚ} {idx : ℕ}
    (hzero : ∀ a ∈ l, k a ≠ idx → f a = 0) :
    (l.map f).sum = 0 ∨ ∃ a ∈ l, k a = idx ∧ (l.map f).sum = f a := by
  by_cases hex : ∃ a ∈ l, k a = idx
  · obtain ⟨a, ha, hka⟩ := hex
    exact Or.inr ⟨a, ha, hka,
      list_sum_map_eq_of_mem hnodup ha fun b hb hne => hzero b hb (hka ▸ hne)⟩
  · push Not at hex
    exact Or.inl (List.sum_eq_zero fun y hy => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy
      exact hzero a ha (hex a ha))

/-- **CDT Lemma 6.3:** for every well-formed generalized circuit `S`, `gcircuitGame S` belongs to
Class `L` at `M = 4 * K ^ 3`. -/
theorem gcircuitGame_inClassL {S : GCircuitCode} (hS : S.WellFormed) :
    InClassL S.numNodes (4 * (S.numNodes : ℝ) ^ 3) (gcircuitGame S) := by
  obtain ⟨hK4, hnodup, hgates⟩ := (GCircuitCode.wellFormed_iff S).1 hS
  have hK2 : 2 ≤ S.numNodes := by omega
  refine ⟨fun p q => ?_, fun p q => ?_⟩
  · have hsub : (gcircuitGame S).A p q - gmpMat S.numNodes (4 * (S.numNodes : ℝ) ^ 3) p q =
        (((S.gates.map fun g => gateLEntry g p.1.val p.2 q.1.val q.2).sum : ℚ) : ℝ) := by
      simp only [gcircuitGame, gcircuitEntryA, gmpMat, Fin.ext_iff, Rat.cast_add]
      split_ifs <;> push_cast <;> ring
    rw [hsub]
    rcases list_sum_map_eq_single_or_zero hnodup (idx := p.1.val)
        (f := fun g => gateLEntry g p.1.val p.2 q.1.val q.2)
        (fun g _ hne => by simp [gateLEntry, hne.symm]) with h0 | ⟨g, -, -, heq⟩
    · rw [h0, Rat.cast_zero]
      exact ⟨le_rfl, zero_le_one⟩
    · rw [heq]
      have hmem := gateLEntry_mem_Icc g p.1.val p.2 q.1.val q.2
      exact ⟨by exact_mod_cast hmem.1, by exact_mod_cast hmem.2⟩
  · have hadd : (gcircuitGame S).B p q + gmpMat S.numNodes (4 * (S.numNodes : ℝ) ^ 3) p q =
        (((S.gates.map fun g => gateREntry S.numNodes g p.1.val p.2 q.1.val q.2).sum : ℚ) : ℝ) := by
      simp only [gcircuitGame, gcircuitEntryB, gmpMat, Fin.ext_iff, Rat.cast_add]
      split_ifs <;> push_cast <;> ring
    rw [hadd]
    rcases list_sum_map_eq_single_or_zero hnodup (idx := q.1.val)
        (f := fun g => gateREntry S.numNodes g p.1.val p.2 q.1.val q.2)
        (fun g _ hne => by simp [gateREntry, hne.symm]) with h0 | ⟨g, hg, -, heq⟩
    · rw [h0, Rat.cast_zero]
      exact ⟨le_rfl, zero_le_one⟩
    · rw [heq]
      have hmem := gateREntry_mem_Icc hK2 (hgates g hg) p.1.val p.2 q.1.val q.2
      exact ⟨by exact_mod_cast hmem.1, by exact_mod_cast hmem.2⟩

/-- **Property A1** (CDT Section 6.1): every rational entry of `G_S` has absolute value at most
`N ^ 3 = (2 * K) ^ 3 = 8 * K ^ 3`. -/
theorem abs_gcircuitEntry_le {S : GCircuitCode} (hS : S.WellFormed)
    (p q : Fin S.numNodes × Bool) :
    |gcircuitEntryA S p.1.val p.2 q.1.val q.2| ≤ (2 * (S.numNodes : ℚ)) ^ 3 ∧
      |gcircuitEntryB S p.1.val p.2 q.1.val q.2| ≤ (2 * (S.numNodes : ℚ)) ^ 3 := by
  obtain ⟨hK4, -, -⟩ := (GCircuitCode.wellFormed_iff S).1 hS
  have hL := gcircuitGame_inClassL hS
  have hK1 : (1 : ℝ) ≤ (S.numNodes : ℝ) := by exact_mod_cast (by omega : 1 ≤ S.numNodes)
  have hK3 : (S.numNodes : ℝ) ^ 3 = (S.numNodes : ℝ) * (S.numNodes : ℝ) ^ 2 := by ring
  have hA := hL.1 p q
  have hB := hL.2 p q
  have hAb : |(gcircuitGame S).A p q| ≤ (2 * (S.numNodes : ℝ)) ^ 3 := by
    dsimp only [gmpMat] at hA
    rw [abs_le]
    split_ifs at hA <;> constructor <;> nlinarith [hA.1, hA.2, sq_nonneg (S.numNodes : ℝ)]
  have hBb : |(gcircuitGame S).B p q| ≤ (2 * (S.numNodes : ℝ)) ^ 3 := by
    dsimp only [gmpMat] at hB
    rw [abs_le]
    split_ifs at hB <;> constructor <;> nlinarith [hB.1, hB.2, sq_nonneg (S.numNodes : ℝ)]
  exact ⟨Rat.cast_le (K := ℝ).1 (by
      simpa only [gcircuitGame, Rat.cast_abs, Rat.cast_pow, Rat.cast_mul, Rat.cast_ofNat,
        Rat.cast_natCast] using hAb),
    Rat.cast_le (K := ℝ).1 (by
      simpa only [gcircuitGame, Rat.cast_abs, Rat.cast_pow, Rat.cast_mul, Rat.cast_ofNat,
        Rat.cast_natCast] using hBb)⟩

/-! ### CDT Lemma 6.4 and Appendix D: All 9 gate constraints with `3 * ε₀` Boolean margin -/

private lemma eps0_props {K : ℕ} (hK : 4 ≤ K) :
    (0 : ℝ) < 1 / (2 * (K : ℝ) ^ 3) ∧
      (1 : ℝ) / (2 * (K : ℝ) ^ 3) ≤ 1 ∧
      20 * (1 / (2 * (K : ℝ) ^ 3)) < (1 : ℝ) / (K : ℝ) := by
  have hK4 : (4 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hKpos : (0 : ℝ) < (K : ℝ) := by linarith
  have hK3 : (K : ℝ) ^ 3 = (K : ℝ) * (K : ℝ) ^ 2 := by ring
  refine ⟨by positivity, ?_, ?_⟩
  · rw [div_le_one (by positivity)]
    nlinarith
  · rw [mul_one_div, div_lt_div_iff₀ (by positivity) hKpos]
    nlinarith

private lemma wsne_nodeCap_bounds {S : GCircuitCode} (hS : S.WellFormed)
    {x y : Fin S.numNodes × Bool → ℝ}
    (hws : (gcircuitGame S).IsWellSupportedNash (1 / (2 * (S.numNodes : ℝ) ^ 3)) x y)
    (u : Fin S.numNodes) :
    ((1 : ℝ) / (S.numNodes : ℝ) - 1 / (2 * (S.numNodes : ℝ) ^ 3) ≤ nodeCap x u ∧
      nodeCap x u ≤ (1 : ℝ) / (S.numNodes : ℝ) + 1 / (2 * (S.numNodes : ℝ) ^ 3)) ∧
    ((1 : ℝ) / (S.numNodes : ℝ) - 1 / (2 * (S.numNodes : ℝ) ^ 3) ≤ nodeCap y u ∧
      nodeCap y u ≤ (1 : ℝ) / (S.numNodes : ℝ) + 1 / (2 * (S.numNodes : ℝ) ^ 3)) := by
  obtain ⟨hK4, -, -⟩ := (GCircuitCode.wellFormed_iff S).1 hS
  have hcap := (gcircuitGame_inClassL hS).nearlyUniformCapacities (eps0_props hK4).2.1 hws u
  have hx := abs_sub_le_iff.1 hcap.1
  have hy := abs_sub_le_iff.1 hcap.2
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma gcircuitGame_rowDiff {S : GCircuitCode} (hS : S.WellFormed)
    {g : GCircuitGate} (hg : g ∈ S.gates) (y : Fin S.numNodes × Bool → ℝ)
    (v : Fin S.numNodes) (hv : v.val = g.out) :
    ((gcircuitGame S).A *ᵥ y) (v, false) - ((gcircuitGame S).A *ᵥ y) (v, true) =
      if gateUsesSwap g.kind then y (v, true) - y (v, false)
      else y (v, false) - y (v, true) := by
  obtain ⟨-, hnodup, -⟩ := (GCircuitCode.wellFormed_iff S).1 hS
  have hentry (q : Fin S.numNodes × Bool) (b : Bool) :
      (gcircuitGame S).A (v, b) q - gmpMat S.numNodes (4 * (S.numNodes : ℝ) ^ 3) (v, b) q =
        (gateLEntry g v.val b q.1.val q.2 : ℝ) := by
    have hsum : (S.gates.map fun g' => gateLEntry g' v.val b q.1.val q.2).sum =
        gateLEntry g v.val b q.1.val q.2 :=
      list_sum_map_eq_of_mem hnodup hg fun g' _ hne => by
        simp [gateLEntry, hv, hne.symm]
    simp only [gcircuitGame, gcircuitEntryA, gmpMat, Fin.ext_iff, Rat.cast_add, hsum]
    split_ifs <;> push_cast <;> ring
  have hdiff : ((gcircuitGame S).A *ᵥ y) (v, false) - ((gcircuitGame S).A *ᵥ y) (v, true) =
      ∑ q : Fin S.numNodes × Bool,
        ((gateLEntry g v.val false q.1.val q.2 : ℝ) - (gateLEntry g v.val true q.1.val q.2 : ℝ)) *
          y q := by
    simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib, ← sub_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hf := hentry q false
    have ht := hentry q true
    have hgmp : gmpMat S.numNodes (4 * (S.numNodes : ℝ) ^ 3) (v, false) q =
        gmpMat S.numNodes (4 * (S.numNodes : ℝ) ^ 3) (v, true) q := rfl
    congr 1
    linarith
  rw [hdiff, Fintype.sum_prod_type]
  have hterm : ∀ u : Fin S.numNodes, u ≠ v →
      ∑ b : Bool, ((gateLEntry g v.val false u.val b : ℝ) -
        (gateLEntry g v.val true u.val b : ℝ)) * y (u, b) = 0 := fun u hu => by
    have hne : u.val ≠ g.out := by
      rw [← hv]
      exact Fin.val_ne_of_ne hu
    simp [gateLEntry, hne]
  rw [Finset.sum_eq_single v (fun u _ hu => hterm u hu) (fun h => absurd (Finset.mem_univ v) h),
    Fintype.sum_bool]
  cases hsw : gateUsesSwap g.kind <;> simp [gateLEntry, hv, hsw] <;> ring

private lemma gcircuitGame_colDiff {S : GCircuitCode} (hS : S.WellFormed)
    {g : GCircuitGate} (hg : g ∈ S.gates) (x : Fin S.numNodes × Bool → ℝ)
    (v : Fin S.numNodes) (hv : v.val = g.out) :
    (x ᵥ* (gcircuitGame S).B) (v, false) - (x ᵥ* (gcircuitGame S).B) (v, true) =
      ∑ p : Fin S.numNodes × Bool,
        x p * ((gateREntry S.numNodes g p.1.val p.2 g.out false : ℝ) -
          (gateREntry S.numNodes g p.1.val p.2 g.out true : ℝ)) := by
  obtain ⟨-, hnodup, -⟩ := (GCircuitCode.wellFormed_iff S).1 hS
  have hentry (p : Fin S.numNodes × Bool) (b : Bool) :
      (gcircuitGame S).B p (v, b) + gmpMat S.numNodes (4 * (S.numNodes : ℝ) ^ 3) p (v, b) =
        (gateREntry S.numNodes g p.1.val p.2 g.out b : ℝ) := by
    have hsum : (S.gates.map fun g' => gateREntry S.numNodes g' p.1.val p.2 v.val b).sum =
        gateREntry S.numNodes g p.1.val p.2 g.out b := by
      rw [hv]
      exact list_sum_map_eq_of_mem hnodup hg fun g' _ hne => by simp [gateREntry, hne.symm]
    simp only [gcircuitGame, gcircuitEntryB, gmpMat, Fin.ext_iff, Rat.cast_add, hsum]
    split_ifs <;> push_cast <;> ring
  simp only [Matrix.vecMul, dotProduct, ← Finset.sum_sub_distrib, ← mul_sub]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hf := hentry p false
  have ht := hentry p true
  have hgmp : gmpMat S.numNodes (4 * (S.numNodes : ℝ) ^ 3) p (v, false) =
      gmpMat S.numNodes (4 * (S.numNodes : ℝ) ^ 3) p (v, true) := rfl
  congr 1
  linarith

private lemma gate_ws_forces {S : GCircuitCode} (hS : S.WellFormed)
    {g : GCircuitGate} (hg : g ∈ S.gates) {x y : Fin S.numNodes × Bool → ℝ}
    (hws : (gcircuitGame S).IsWellSupportedNash (1 / (2 * (S.numNodes : ℝ) ^ 3)) x y)
    (v : Fin S.numNodes) (hv : v.val = g.out) :
    let ε₀ : ℝ := 1 / (2 * (S.numNodes : ℝ) ^ 3)
    let Δ : ℝ := (x ᵥ* (gcircuitGame S).B) (v, false) - (x ᵥ* (gcircuitGame S).B) (v, true)
    (if gateUsesSwap g.kind then
      (ε₀ < Δ → nodeVal x v = 0) ∧ (Δ < -ε₀ → nodeVal x v = nodeCap x v)
    else
      (Δ < -ε₀ → nodeVal x v = 0) ∧ (ε₀ < Δ → nodeVal x v = nodeCap x v)) := by
  obtain ⟨hK4, -, -⟩ := (GCircuitCode.wellFormed_iff S).1 hS
  obtain ⟨-, -, hws1, hws2⟩ := isWellSupportedNash_iff.1 hws
  obtain ⟨hε₀_pos, -, hmargin⟩ := eps0_props hK4
  have hyCap := (wsne_nodeCap_bounds hS hws v).2.1
  have hcap_gt : 2 * (1 / (2 * (S.numNodes : ℝ) ^ 3)) < nodeCap y v := by linarith
  have hrow := gcircuitGame_rowDiff hS hg y v hv
  have hyf_imp_xt (hyf : y (v, false) = 0) :
      (gateUsesSwap g.kind = false → nodeVal x v = 0) ∧
      (gateUsesSwap g.kind = true → nodeVal x v = nodeCap x v) := by
    have hyt : y (v, true) = nodeCap y v := by simp [nodeCap, hyf]
    refine ⟨fun hsw => hws1 (v, false) (v, true) (by
        simp only [hsw, Bool.false_eq_true, ↓reduceIte, hyf, hyt] at hrow; linarith),
      fun hsw => by
        have hxt : x (v, true) = 0 := hws1 (v, true) (v, false) (by
          simp only [hsw, ↓reduceIte, hyf, hyt] at hrow; linarith)
        simp [nodeVal, nodeCap, hxt]⟩
  have hyt_imp_xf (hyt : y (v, true) = 0) :
      (gateUsesSwap g.kind = false → nodeVal x v = nodeCap x v) ∧
      (gateUsesSwap g.kind = true → nodeVal x v = 0) := by
    have hyf : y (v, false) = nodeCap y v := by simp [nodeCap, hyt]
    refine ⟨fun hsw => by
        have hxt : x (v, true) = 0 := hws1 (v, true) (v, false) (by
          simp only [hsw, Bool.false_eq_true, ↓reduceIte, hyf, hyt] at hrow; linarith)
        simp [nodeVal, nodeCap, hxt],
      fun hsw => hws1 (v, false) (v, true) (by
        simp only [hsw, ↓reduceIte, hyf, hyt] at hrow; linarith)⟩
  cases hsw : gateUsesSwap g.kind
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨fun hlt => (hyf_imp_xt (hws2 (v, false) (v, true) (by linarith))).1 hsw,
      fun hgt => (hyt_imp_xf (hws2 (v, true) (v, false) (by linarith))).1 hsw⟩
  · simp only [↓reduceIte]
    exact ⟨fun hgt => (hyt_imp_xf (hws2 (v, true) (v, false) (by linarith))).2 hsw,
      fun hlt => (hyf_imp_xt (hws2 (v, false) (v, true) (by linarith))).2 hsw⟩

private lemma sum_x_single {K : ℕ} (x : Fin K × Bool → ℝ) {u : ℕ} (hu : u < K) (b : Bool)
    (c : ℝ) :
    ∑ p : Fin K × Bool, x p * (if p.1.val = u ∧ p.2 = b then c else 0) =
      c * x (⟨u, hu⟩, b) := by
  rw [Fintype.sum_prod_type]
  have h1 : ∀ w : Fin K, w ≠ ⟨u, hu⟩ →
      ∑ b' : Bool, x (w, b') * (if w.val = u ∧ b' = b then c else 0) = 0 := fun w hw => by
    have hne : w.val ≠ u := fun h => hw (Fin.ext h)
    simp [hne]
  rw [Finset.sum_eq_single ⟨u, hu⟩ (fun w _ hw => h1 w hw)
      (fun h => absurd (Finset.mem_univ _) h), Fintype.sum_bool]
  cases b <;> simp [mul_comm]

private lemma sum_x_false {K : ℕ} (x : Fin K × Bool → ℝ) {u : ℕ} (hu : u < K) :
    ∑ p : Fin K × Bool, x p * (if p.1.val = u ∧ p.2 = false then (1 : ℝ) else 0) =
      nodeVal x ⟨u, hu⟩ := by
  simpa only [one_mul, nodeVal] using sum_x_single x hu false 1

private lemma sum_x_pair_false {K : ℕ} (x : Fin K × Bool → ℝ) {u₁ u₂ : ℕ} (hu₁ : u₁ < K)
    (hu₂ : u₂ < K) (hne : u₁ ≠ u₂) :
    ∑ p : Fin K × Bool,
        x p * (if (p.1.val = u₁ ∨ p.1.val = u₂) ∧ p.2 = false then (1 : ℝ) else 0) =
      nodeVal x ⟨u₁, hu₁⟩ + nodeVal x ⟨u₂, hu₂⟩ := by
  have hsplit : ∀ p : Fin K × Bool,
      x p * (if (p.1.val = u₁ ∨ p.1.val = u₂) ∧ p.2 = false then (1 : ℝ) else 0) =
        x p * (if p.1.val = u₁ ∧ p.2 = false then (1 : ℝ) else 0) +
          x p * (if p.1.val = u₂ ∧ p.2 = false then (1 : ℝ) else 0) := fun p => by
    by_cases h1 : p.1.val = u₁ <;> by_cases h2 : p.1.val = u₂ <;> cases p.2 <;>
      simp_all
  simp_rw [hsplit, Finset.sum_add_distrib, sum_x_single x hu₁ false 1, sum_x_single x hu₂ false 1,
    one_mul, nodeVal]

private lemma sat_minClamp_of_colDiff {K : ℕ} {x : Fin K × Bool → ℝ} {v : Fin K}
    {ε₀ target Δ : ℝ} (hε₀ : 0 < ε₀) (htarget : 0 ≤ target)
    (hx_hi : nodeVal x v ≤ (1 : ℝ) / (K : ℝ) + ε₀)
    (hcap_lo : (1 : ℝ) / (K : ℝ) - ε₀ ≤ nodeCap x v)
    (hΔ : Δ = target - nodeVal x v)
    (hlo : Δ < -ε₀ → nodeVal x v = 0) (hhi : ε₀ < Δ → nodeVal x v = nodeCap x v) :
    min target ((1 : ℝ) / (K : ℝ)) - ε₀ ≤ nodeVal x v ∧
      nodeVal x v ≤ min target ((1 : ℝ) / (K : ℝ)) + ε₀ := by
  refine ⟨?_, ?_⟩
  · by_contra hlt
    push Not at hlt
    have h1 : nodeVal x v < target - ε₀ :=
      lt_of_lt_of_le hlt (by linarith [min_le_left target ((1 : ℝ) / (K : ℝ))])
    have h2 : nodeVal x v < (1 : ℝ) / (K : ℝ) - ε₀ :=
      lt_of_lt_of_le hlt (by linarith [min_le_right target ((1 : ℝ) / (K : ℝ))])
    have heq := hhi (by linarith)
    linarith
  · by_contra hgt
    push Not at hgt
    have h1 : target + ε₀ < nodeVal x v := by
      rcases le_total target ((1 : ℝ) / (K : ℝ)) with h | h
      · rw [min_eq_left h] at hgt
        exact hgt
      · rw [min_eq_right h] at hgt
        linarith
    have heq := hlo (by linarith)
    linarith

private lemma sum_x_mul_const {K : ℕ} {x : Fin K × Bool → ℝ} (hx : IsMixedStrategy x) (c : ℝ) :
    ∑ p : Fin K × Bool, x p * c = c := by
  rw [← Finset.sum_mul, hx.sum_eq_one, one_mul]

private lemma gcircuitGame_satGateWith_arith {S : GCircuitCode} (hS : S.WellFormed)
    {g : GCircuitGate} (hg : g ∈ S.gates) {x y : Fin S.numNodes × Bool → ℝ}
    (hws : (gcircuitGame S).IsWellSupportedNash (1 / (2 * (S.numNodes : ℝ) ^ 3)) x y)
    (hx_eval : ℕ → ℝ) (hx_def : ∀ u (hu : u < S.numNodes), hx_eval u = nodeVal x ⟨u, hu⟩)
    (hkind : g.kind = .const ∨ g.kind = .mulConst ∨ g.kind = .copy ∨ g.kind = .add ∨
      g.kind = .sub) :
    SatGateWith S.numNodes (1 / (5 * (S.numNodes : ℝ))) (1 / (2 * (S.numNodes : ℝ) ^ 3))
      g hx_eval := by
  obtain ⟨hK4, -, hgates⟩ := (GCircuitCode.wellFormed_iff S).1 hS
  obtain ⟨hx, -, -, -⟩ := isWellSupportedNash_iff.1 hws
  obtain ⟨hout, hgk⟩ := (GCircuitGate.wellFormed_iff S.numNodes g).1 (hgates g hg)
  let v : Fin S.numNodes := ⟨g.out, hout⟩
  have hxCap := (wsne_nodeCap_bounds hS hws v).1
  have hxv_hi := (nodeVal_le_nodeCap hx v).trans hxCap.2
  have hcol := gcircuitGame_colDiff hS hg x v rfl
  have hforce := gate_ws_forces hS hg hws v rfl
  rw [satGateWith_iff]
  rcases hkind with hk | hk | hk | hk | hk <;>
    simp only [hk, gateUsesSwap, Bool.false_eq_true, ↓reduceIte] at hgk hforce ⊢ <;>
    simp only [gateREntry, ↓reduceIte, hk, apply_ite (Rat.cast (K := ℝ)), Rat.cast_one,
      Rat.cast_zero, mul_sub, Finset.sum_sub_distrib] at hcol
  · simp only [sum_x_false x hout, sum_x_mul_const hx] at hcol
    have hα0 : (0 : ℝ) ≤ (g.alpha : ℝ) := by exact_mod_cast hgk.1
    have hα1 : (g.alpha : ℝ) ≤ 1 / (S.numNodes : ℝ) := by
      simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_natCast] using Rat.cast_le (K := ℝ).2 hgk.2
    rw [hx_def g.out hout]
    exact ⟨by_contra fun h => by linarith [hforce.2 (by linarith)],
      by_contra fun h => by linarith [hforce.1 (by linarith)]⟩
  · simp only [sum_x_single x hgk.1 false (g.alpha : ℝ), sum_x_false x hout,
      ← nodeVal_apply] at hcol
    rw [hx_def g.out hout, hx_def g.in1 hgk.1]
    exact sat_minClamp_of_colDiff (eps0_props hK4).1
      (mul_nonneg (by exact_mod_cast hgk.2.1) (nodeVal_nonneg hx _))
      hxv_hi hxCap.1 hcol hforce.1 hforce.2
  · simp only [sum_x_false x hgk, sum_x_false x hout] at hcol
    rw [hx_def g.out hout, hx_def g.in1 hgk]
    exact sat_minClamp_of_colDiff (eps0_props hK4).1 (nodeVal_nonneg hx _)
      hxv_hi hxCap.1 hcol hforce.1 hforce.2
  · simp only [sum_x_pair_false x hgk.1 hgk.2.1 hgk.2.2, sum_x_false x hout] at hcol
    rw [hx_def g.out hout, hx_def g.in1 hgk.1, hx_def g.in2 hgk.2.1]
    exact sat_minClamp_of_colDiff (eps0_props hK4).1
      (add_nonneg (nodeVal_nonneg hx _) (nodeVal_nonneg hx _)) hxv_hi hxCap.1 hcol hforce.1 hforce.2
  · simp only [sum_x_false x hgk.1, sum_x_pair_false x hgk.2.1 hout hgk.2.2.2] at hcol
    rw [hx_def g.out hout, hx_def g.in1 hgk.1, hx_def g.in2 hgk.2.1]
    set d := nodeVal x ⟨g.in1, hgk.1⟩ - nodeVal x ⟨g.in2, hgk.2.1⟩
    exact ⟨by_contra fun h => by
        linarith [hforce.2 (by linarith [min_le_left d ((1 : ℝ) / (S.numNodes : ℝ))]),
          min_le_right d ((1 : ℝ) / (S.numNodes : ℝ))],
      by_contra fun h => by linarith [hforce.1 (by linarith [le_max_left d 0]), le_max_right d 0]⟩

private lemma gcircuitGame_satGateWith_logic {S : GCircuitCode} (hS : S.WellFormed)
    {g : GCircuitGate} (hg : g ∈ S.gates) {x y : Fin S.numNodes × Bool → ℝ}
    (hws : (gcircuitGame S).IsWellSupportedNash (1 / (2 * (S.numNodes : ℝ) ^ 3)) x y)
    (hx_eval : ℕ → ℝ) (hx_def : ∀ u (hu : u < S.numNodes), hx_eval u = nodeVal x ⟨u, hu⟩)
    (hkind : g.kind = .lt ∨ g.kind = .or ∨ g.kind = .and ∨ g.kind = .not) :
    SatGateWith S.numNodes (1 / (5 * (S.numNodes : ℝ))) (1 / (2 * (S.numNodes : ℝ) ^ 3))
      g hx_eval := by
  obtain ⟨hK4, -, hgates⟩ := (GCircuitCode.wellFormed_iff S).1 hS
  obtain ⟨hx, -, -, -⟩ := isWellSupportedNash_iff.1 hws
  obtain ⟨hout, hgk⟩ := (GCircuitGate.wellFormed_iff S.numNodes g).1 (hgates g hg)
  let v : Fin S.numNodes := ⟨g.out, hout⟩
  obtain ⟨hε₀_pos, -, hmargin⟩ := eps0_props hK4
  have hcap (u : Fin S.numNodes) := (wsne_nodeCap_bounds hS hws u).1
  have hcol := gcircuitGame_colDiff hS hg x v rfl
  have hforce := gate_ws_forces hS hg hws v rfl
  set ε₀ : ℝ := 1 / (2 * (S.numNodes : ℝ) ^ 3)
  set invK : ℝ := 1 / (S.numNodes : ℝ)
  have hbool0 (h0 : nodeVal x v = 0) : 0 ≤ nodeVal x v ∧ nodeVal x v ≤ ε₀ :=
    ⟨by linarith, by linarith⟩
  have hbool1 (hc : nodeVal x v = nodeCap x v) :
      invK - ε₀ ≤ nodeVal x v ∧ nodeVal x v ≤ invK + ε₀ :=
    ⟨by linarith [(hcap v).1], by linarith [(hcap v).2]⟩
  obtain ⟨h5, h2, h3⟩ : 1 / (5 * (S.numNodes : ℝ)) = invK / 5 ∧
      1 / (2 * (S.numNodes : ℝ)) = invK / 2 ∧ 3 / (2 * (S.numNodes : ℝ)) = 3 * (invK / 2) :=
    ⟨by ring, by ring, by ring⟩
  rw [satGateWith_iff]
  rcases hkind with hk | hk | hk | hk <;>
    simp only [hk, gateUsesSwap, Bool.false_eq_true, ↓reduceIte,
      boolValEps_false_iff, boolValEps_true_iff] at hgk hforce ⊢ <;>
    simp only [gateREntry, ↓reduceIte, hk, apply_ite (Rat.cast (K := ℝ)), Rat.cast_one,
      Rat.cast_zero, Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast,
      mul_sub, Finset.sum_sub_distrib] at hcol
  · simp only [sum_x_false x hgk.1, sum_x_false x hgk.2.1] at hcol
    rw [hx_def g.out hout, hx_def g.in1 hgk.1, hx_def g.in2 hgk.2.1]
    exact ⟨fun hlt => hbool1 (hforce.2 (by linarith)), fun hgt => hbool0 (hforce.1 (by linarith))⟩
  · simp only [sum_x_pair_false x hgk.1 hgk.2.1 hgk.2.2, sum_x_mul_const hx] at hcol
    rw [hx_def g.out hout, hx_def g.in1 hgk.1, hx_def g.in2 hgk.2.1]
    exact ⟨fun hor => hbool1 (hforce.2 (hor.elim
        (fun h1 => by linarith [h1.1, nodeVal_nonneg hx ⟨g.in2, hgk.2.1⟩])
        (fun h2 => by linarith [h2.1, nodeVal_nonneg hx ⟨g.in1, hgk.1⟩]))),
      fun hand => hbool0 (hforce.1 (by linarith))⟩
  · simp only [sum_x_pair_false x hgk.1 hgk.2.1 hgk.2.2, sum_x_mul_const hx] at hcol
    rw [hx_def g.out hout, hx_def g.in1 hgk.1, hx_def g.in2 hgk.2.1]
    exact ⟨fun hor => hbool0 (hforce.1 (hor.elim
        (fun h1 => by linarith [h1.2, (nodeVal_le_nodeCap hx ⟨g.in2, hgk.2.1⟩).trans (hcap _).2])
        (fun h2 => by linarith [h2.2, (nodeVal_le_nodeCap hx ⟨g.in1, hgk.1⟩).trans (hcap _).2]))),
      fun hand => hbool1 (hforce.2 (by linarith))⟩
  · simp only [sum_x_false x hgk, sum_x_single x hgk true 1, one_mul] at hcol
    rw [hx_def g.out hout, hx_def g.in1 hgk]
    have h1c : nodeCap x ⟨g.in1, hgk⟩ = nodeVal x ⟨g.in1, hgk⟩ + x (⟨g.in1, hgk⟩, true) := rfl
    exact ⟨fun ht => hbool0 (hforce.1 (by linarith [ht.1, (hcap ⟨g.in1, hgk⟩).2])),
      fun hf => hbool1 (hforce.2 (by linarith [hf.2, (hcap ⟨g.in1, hgk⟩).1]))⟩

/-- **CDT Lemma 6.4 (wide `1 / (5 * K)` Boolean input margin):** for every well-formed generalized
circuit `S` and every `1 / (2 * K ^ 3)`-WSNE `(x, y)` of `gcircuitGame S`, the extracted node
assignment satisfies `GCircuit.IsApproxSolutionWith S (1 / (5 * K)) (1 / (2 * K ^ 3))`. -/
theorem gcircuitGame_isApproxSolutionWith_wide {S : GCircuitCode} (hS : S.WellFormed)
    {x y : Fin S.numNodes × Bool → ℝ}
    (hws : (gcircuitGame S).IsWellSupportedNash (1 / (2 * (S.numNodes : ℝ) ^ 3)) x y)
    (hx_eval : ℕ → ℝ) (hx_def : ∀ u (hu : u < S.numNodes), hx_eval u = nodeVal x ⟨u, hu⟩) :
    IsApproxSolutionWith S (1 / (5 * (S.numNodes : ℝ))) (1 / (2 * (S.numNodes : ℝ) ^ 3))
      hx_eval := by
  refine (isApproxSolutionWith_iff _ _ _ _).2 ⟨fun u hu => ?_, fun g hg => ?_⟩
  · rw [hx_def u hu]
    exact ⟨nodeVal_nonneg hws.isMixedStrategy₁ ⟨u, hu⟩,
      (nodeVal_le_nodeCap hws.isMixedStrategy₁ ⟨u, hu⟩).trans
        (wsne_nodeCap_bounds hS hws ⟨u, hu⟩).1.2⟩
  · cases hk : g.kind with
    | const | mulConst | copy | add | sub =>
        exact gcircuitGame_satGateWith_arith hS hg hws hx_eval hx_def (by simp [hk])
    | lt | or | and | not =>
        exact gcircuitGame_satGateWith_logic hS hg hws hx_eval hx_def (by simp [hk])

/-- **CDT Lemma 6.4 (with strengthened `3 / (2 * K ^ 3)` Boolean input margin):** specialization
of `gcircuitGame_isApproxSolutionWith_wide` matching
`IsApproxSolutionWith.poly3GCircuit_roundGrid`. -/
theorem gcircuitGame_isApproxSolutionWith {S : GCircuitCode} (hS : S.WellFormed)
    {x y : Fin S.numNodes × Bool → ℝ}
    (hws : (gcircuitGame S).IsWellSupportedNash (1 / (2 * (S.numNodes : ℝ) ^ 3)) x y)
    (hx_eval : ℕ → ℝ) (hx_def : ∀ u (hu : u < S.numNodes), hx_eval u = nodeVal x ⟨u, hu⟩) :
    IsApproxSolutionWith S (3 / (2 * (S.numNodes : ℝ) ^ 3)) (1 / (2 * (S.numNodes : ℝ) ^ 3))
      hx_eval := by
  obtain ⟨hK4, -, -⟩ := (GCircuitCode.wellFormed_iff S).1 hS
  obtain ⟨hpos, -, hmargin⟩ := eps0_props hK4
  have hle : (3 : ℝ) / (2 * (S.numNodes : ℝ) ^ 3) ≤ 1 / (5 * (S.numNodes : ℝ)) := by
    have h1 : (3 : ℝ) / (2 * (S.numNodes : ℝ) ^ 3) = 3 * (1 / (2 * (S.numNodes : ℝ) ^ 3)) := by ring
    have h2 : (1 : ℝ) / (5 * (S.numNodes : ℝ)) = (1 / (S.numNodes : ℝ)) / 5 := by ring
    linarith
  exact (gcircuitGame_isApproxSolutionWith_wide hS hws hx_eval hx_def).mono hle le_rfl

/-! ### Inline boundary and non-vacuity witnesses -/

section Witnesses

-- Non-vacuous 4-node generalized circuit with constant gate `v0 = 1/4` and copy gate `v1 = v0`:
-- its simulation game `gcircuitGame` is in Class `L` at `M = 4 * 4^3 = 256`, whereas perturbing
-- an off-diagonal entry by `2 > 1` exits Class `L`.
private abbrev sampleClassLCircuit : GCircuitCode :=
  ⟨4, [⟨.const, 0, 0, 0, 1 / 4⟩, ⟨.copy, 0, 0, 1, 0⟩]⟩

private example :
    InClassL 4 (4 * (4 : ℝ) ^ 3) (gcircuitGame sampleClassLCircuit) ∧
      ¬ InClassL 4 (4 * (4 : ℝ) ^ 3)
        ⟨(gcircuitGame sampleClassLCircuit).A + Matrix.of fun _ _ => (2 : ℝ),
         (gcircuitGame sampleClassLCircuit).B⟩ := by
  have hwf : sampleClassLCircuit.WellFormed := by
    rw [GCircuitCode.wellFormed_iff]
    refine ⟨by decide, by decide, fun g hg => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> rw [GCircuitGate.wellFormed_iff] <;> norm_num [sampleClassLCircuit]
  have hL : InClassL 4 (4 * (4 : ℝ) ^ 3) (gcircuitGame sampleClassLCircuit) := by
    simpa only [Nat.cast_ofNat] using gcircuitGame_inClassL hwf
  refine ⟨hL, fun hbad => ?_⟩
  have h0 := (hL.1 (⟨0, by decide⟩, false) (⟨1, by decide⟩, false)).1
  have h1 := (hbad.1 (⟨0, by decide⟩, false) (⟨1, by decide⟩, false)).2
  dsimp only [Matrix.add_apply, Matrix.of_apply] at h1
  linarith

end Witnesses

end Cslib.GameTheory.BimatrixGame
