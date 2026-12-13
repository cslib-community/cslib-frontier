/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Aviv Bar Natan
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Trees.ThinTrees
public import CslibFrontier.Foundations.GroupTheory.SLTower.Tower
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Cuts.PlayMoves
import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Interpreter.BaseChange
import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Trees.SLTowers
import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Trees.TreeProgram
import CslibFrontier.Foundations.Data.Nat.Power

/-!
# The existence of thin trees

Theorem H.2 of [AnthropicVPVNP2026] (pp. 45–46): for laws at the vertices of the tower of `U_h`
whose contraction satisfies `1 + 8 C₁ ≤ h / 4`, there is a constant `C` such that every network on
at most `M ≥ 2` nodes, over any algebra, with units of `ℓ ≥ 1` bits and at most `N ≥ 1` units at a
node, is a sum of networks on thin trees (`ThinTrees`), with `Λ = (lg M) ^ C`, `b = 2 ^ e(h)` and
`γ = 1 / log b`.

The proof is the paper's (pp. 46–48). For the least `n` with `M ≤ |G_n|` the tower
`SLTower.tower h n`, with routes and with the laws transferred to it and mapped to the algebra,
satisfies `TowerConstants` with one constant `c` for all `n` and has `|G_n| ≤ c M` (`exists_towers`,
in `SLTowers.lean`). The tower plan (`TowerPlan.towerPlan`) on this tower is the plan of the
theorem, its tree (`treeParent`, `treeUnits`) is the tree, and the bounds of the tower plan and of
its tree (`TowerTree.lean`, `TreeProgram.lean`) are absorbed in the exponent `C`.

## Main results

* `exists_thinTrees`: Theorem H.2.

## References

* [Anthropic, *VP ≠ VNP over every field*, paper and Lean formalization][AnthropicVPVNP2026],
  Proposition H.1 (p. 44) and Theorem H.2 (pp. 45–46), with its proof (pp. 46–48); modules
  `Paper.Tower` and `Paper.Tree`
-/

public section

namespace Cslib.Circuits.Arithmetic.Separation.Trees

open Finset Cslib.CoveringTower Cut TowerPlan Interpreter

/-! ### Numbers -/

/-- A power of a constant times `Z ≥ 2` is a power of `Z`. -/
private theorem mul_pow_le_pow {c Z a C : ℕ} (hZ : 2 ≤ Z) (h : (c + 4) * a ≤ C) :
    ((c + 3) * Z) ^ a ≤ Z ^ C :=
  (Nat.pow_le_pow_left (le_of_eq_of_le (congrArg _ (pow_one Z).symm)
    (Nat.mul_pow_le_pow_of_add_le hZ le_rfl)) a).trans
    ((pow_mul Z (c + 4) a).symm.trans_le (Nat.pow_le_pow_right (by omega) h))

/-- The gain as a power of `M`: `B ^ q X ≤ A ^ q` with `0 < M ≤ X` gives `B ≤ A M ^ (-1 / q)`. -/
private theorem le_mul_rpow_neg {B A M X q : ℕ} (hq : 0 < q) (hM : 0 < M) (hX : M ≤ X)
    (h : B ^ q * X ^ 1 ≤ A ^ q) : (B : ℝ) ≤ A * (M : ℝ) ^ (-(1 / (q : ℝ))) := by
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have h1 : ((B : ℝ) * (M : ℝ) ^ (1 / (q : ℝ))) ^ q ≤ (A : ℝ) ^ q := by
    rw [mul_pow, ← Real.rpow_natCast ((M : ℝ) ^ (1 / (q : ℝ))) q, ← Real.rpow_mul hM0.le,
      one_div_mul_cancel (by exact_mod_cast hq.ne'), Real.rpow_one]
    exact_mod_cast (Nat.mul_le_mul_left _ hX).trans (pow_one X ▸ h)
  rw [Real.rpow_neg hM0.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  exact le_of_pow_le_pow_left₀ hq.ne' (Nat.cast_nonneg A) h1

/-- The factor of `lg M ^ 7 M (N + M ^ 2)` in the bounds for the units of the tree. -/
private def treeFactor (c : ℕ) : ℕ := 2 * c * (c * (c * (c + 1) ^ 7 * c * (1 + 2 * c ^ 2)))

/-- The exponent `C` of the thin trees of the towers with the constant `c`. -/
private def treeExponent (c : ℕ) : ℕ :=
  (c + 4) * 5616 + (c + 1) * treeFactor c + (4 + (2 * c * c + 1 + c) * c) * 8 +
    8 * (c * (c + 1) ^ 7) + 8

private theorem le_treeExponent (c : ℕ) :
    (c + 4) * 5616 ≤ treeExponent c ∧ (c + 1) * treeFactor c + 7 ≤ treeExponent c ∧
      (4 + (2 * c * c + 1 + c) * c) * 8 ≤ treeExponent c ∧
      1 + 8 * (c * (c + 1) ^ 7) + 7 ≤ treeExponent c := by
  simp only [treeExponent]; omega

/-- The bound `(c + 1) 2 c constNormBound` by `lg M ^ C M (N + M ^ 2)`. -/
private theorem succ_mul_constNormBound_le {c m X M N C : ℕ} (hM : 2 ≤ M)
    (hC : treeExponent c ≤ C) (hX : X ≤ c * M) (hm : m ≤ c * (c + 1) ^ 7 * lg M ^ 7) :
    (c + 1) * (2 * c * constNormBound c m X N) ≤ lg M ^ C * (M * (N + M ^ 2)) := by
  have hX2 : 2 * X ^ 2 ≤ 2 * c ^ 2 * M ^ 2 :=
    (Nat.mul_le_mul_left 2 (mul_pow c M 2 ▸ Nat.pow_le_pow_left hX 2)).trans_eq (mul_assoc ..).symm
  have h1 : N + 2 * X ^ 2 ≤ (1 + 2 * c ^ 2) * (N + M ^ 2) := by
    rw [add_mul, one_mul, mul_add]
    omega
  let ⟨_, e2, _, _⟩ := le_treeExponent c
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.mul_le_mul (Nat.mul_le_mul hm hX) h1)))).trans <|
    (by unfold treeFactor; ring :
      _ = (c + 1) * treeFactor c * lg M ^ 7 * (M * (N + M ^ 2))).trans_le
      (Nat.mul_le_mul_right _ (Nat.mul_pow_le_pow_of_add_le (le_lg_of_two_pow_le (k := 1) hM)
        (e2.trans hC)))

/-! ### The thin trees of one tower -/

section Tower

variable {R : Type*} [CommSemiring R] {h b D J m Uu c q M A N ℓ C : ℕ} {T : Tower h b D J 1}
  {FL : VertexLaws R T} {laws : List (Law R)} {ρ : ℝ}

/-- The sizes of a tower under the conditions, for `|X 0| ≤ c M` and `M ≤ Z`: the constant, the
number of stages, the base parties and the chambers of the level `0` are at most `(c + 3) Z`, and
the length of the routes at most its eighth power. -/
private theorem sizes_le (hC : TowerConstants FL laws c ρ 1 q) (hm : m ≤ c * (J + 1) ^ 7)
    (hX : Fintype.card (T.X 0) ≤ c * M) (hA : A ≤ M) {Z : ℕ} (hMZ : M ≤ Z) :
    c ≤ (c + 3) * Z ∧ m ≤ ((c + 3) * Z) ^ 8 ∧ J + 1 ≤ (c + 3) * Z ∧ A ≤ (c + 3) * Z ∧
      Fintype.card (T.X 0) ≤ (c + 3) * Z := by
  have hJX : J + 1 ≤ Fintype.card (T.X 0) := Nat.lt_two_pow_self.trans_le
    ((Nat.pow_le_pow_left hC.two_lt_ratio.le J).trans (T.pow_le_card_X_zero hC.card_X_last_pos))
  have hZ : 1 ≤ Z :=
    (Nat.pos_of_ne_zero fun h0 => absurd (hJX.trans hX) (by simp [h0])).trans_le hMZ
  have hXG : Fintype.card (T.X 0) ≤ (c + 3) * Z := hX.trans (Nat.mul_le_mul (by omega) hMZ)
  have hcZ : c ≤ (c + 3) * Z := (Nat.le_mul_of_pos_right _ hZ).trans' (by omega)
  refine ⟨hcZ, hm.trans ?_, hJX.trans hXG,
    hA.trans (hMZ.trans (Nat.le_mul_of_pos_left Z (by omega))), hXG⟩
  exact (Nat.mul_le_mul hcZ (Nat.pow_le_pow_left (hJX.trans hXG) 7)).trans_eq (pow_succ' _ _).symm

/-- The sizes of a tower under the conditions are at most `V ≥ ((c + 3) Z) ^ 8`, for `M ≤ Z`. -/
private theorem sizeBound_of_le (hC : TowerConstants FL laws c ρ 1 q) (hm : m ≤ c * (J + 1) ^ 7)
    (hX : Fintype.card (T.X 0) ≤ c * M) (hA : A ≤ M) {Z V : ℕ} (hMZ : M ≤ Z)
    (hV : ((c + 3) * Z) ^ 8 ≤ V) : SizeBound FL m A V := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := sizes_le hC hm hX hA hMZ
  have h8 {a : ℕ} (ha : a ≤ (c + 3) * Z) : a ≤ V :=
    (ha.trans (Nat.le_self_pow (by norm_num) _)).trans hV
  exact hC.sizeBound (h8 h1) (h2.trans hV) (h8 (by omega)) (h8 h4) (h8 h5)

/-- **The thin trees of one tower** (the proof of Theorem H.2 of [AnthropicVPVNP2026],
pp. 46–48): the tower plan on a tower with routes, laws and the conditions `TowerConstants` with
`r = 1` and `p = 1`, for `M ≤ |X 0| ≤ c M`. -/
private theorem exists_thinTrees_of_tower (Rt : Routes T m Uu)
    (hC : TowerConstants FL laws c ρ 1 q) (hC0 : treeExponent c ≤ C) (hm1 : 1 ≤ m)
    (hm : m ≤ c * (J + 1) ^ 7) (hUu : Uu ≤ 2 * Fintype.card (T.X 0) * m) (hM : 2 ≤ M)
    (hX1 : M ≤ Fintype.card (T.X 0)) (hX2 : Fintype.card (T.X 0) ≤ c * M) (hA : A ≤ M)
    (hN : 1 ≤ N) (hℓ : 1 ≤ ℓ) :
    Nonempty (ThinTrees laws A N ℓ M b FL.lengthBound C (1 / (q : ℝ))) := by
  obtain ⟨e1, -, e3, e4⟩ := le_treeExponent c
  have hH := hC.toStageRate
  have hl : 2 ≤ lg M := le_lg_of_two_pow_le (k := 1) hM
  have hD : 0 < D := Nat.zero_lt_of_lt hC.two_lt_ratio
  have hAX : A ≤ Fintype.card (T.X 0) := hA.trans hX1
  have hdep := hC.succ_depth_le hX2
  have hq : 0 < q := Nat.zero_lt_of_lt hC.two_mul_le
  obtain ⟨ch⟩ := Function.Embedding.nonempty_of_card_le (α := Fin A) (β := T.X 0)
    ((Fintype.card_fin A).trans_le hAX)
  obtain ⟨Pl⟩ := exists_placement T ch
  -- the sizes, as powers of `G`
  have hMN : M ≤ M * N := Nat.le_mul_of_pos_right _ hN
  obtain ⟨hcG, hmG, -, -, hXG⟩ := sizes_le hC hm hX2 hA hMN
  generalize hG : (c + 3) * (M * N) = G at hcG hmG hXG
  set X := Fintype.card (T.X 0)
  have hG3 : 3 ≤ G := hG ▸ (Nat.le_add_left 3 c).trans (Nat.le_mul_of_pos_right _ (by omega))
  have hNG : N ≤ G :=
    hG ▸ (Nat.le_mul_of_pos_left _ (by omega)).trans (Nat.le_mul_of_pos_left _ (by omega))
  -- the outcomes are below `U1`
  obtain ⟨U1, hU1⟩ : ∃ U1, U1 = constMoveCap c m X N N * (c + c) + 1 := ⟨_, rfl⟩
  have hGp {x a : ℕ} (hx : x ≤ G) (ha : a ≠ 0 := by norm_num) : x ≤ G ^ a :=
    hx.trans (Nat.le_self_pow ha G)
  have hU1G : U1 ≤ G ^ 39 := by
    have h3G {x a : ℕ} (hx : x ≤ 3 * G ^ a) : x ≤ G ^ (a + 1) :=
      hx.trans ((Nat.mul_le_mul_right _ hG3).trans_eq (pow_succ' G a).symm)
    have hN2 : N + 2 * X ^ 2 ≤ G ^ 3 := h3G <| (Nat.add_le_add (hGp (a := 2) hNG)
      (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hXG 2))).trans_eq (by ring)
    have hmc : constMoveCap c m X N N ≤ G ^ 16 := h3G (a := 15) <|
      (Nat.add_le_add (Nat.add_le_add (hGp (a := 15) hNG) (hGp (a := 15) (by omega)))
        ((Nat.mul_le_mul (Nat.mul_le_mul hG3 hcG) (Nat.mul_le_mul hcG (Nat.mul_le_mul
          (Nat.mul_le_mul hmG hXG) hN2))).trans_eq (by ring : _ = G ^ 15))).trans_eq (by ring)
    exact (h3G (a := 17) <| hU1 ▸ (Nat.add_le_add ((Nat.mul_le_mul hmc (Nat.add_le_add hcG
      hcG)).trans_eq (by ring : _ = 2 * G ^ 17)) (Nat.one_le_pow 17 G (by omega))).trans_eq
      (by ring)).trans (Nat.pow_le_pow_right (by omega) (by norm_num))
  -- the sizes of the plan, as powers of `V`
  set V := G ^ 39 with hVG
  have hV : SizeBound FL m A V :=
    sizeBound_of_le hC hm hX2 hA hMN (hG ▸ Nat.pow_le_pow_right (by omega) (by norm_num))
  have hV32 : 32 ≤ V := (show 32 ≤ 3 ^ 39 by norm_num).trans (Nat.pow_le_pow_left hG3 39)
  have vp {a a' : ℕ} (h : a ≤ a') : V ^ a ≤ V ^ a' := Nat.pow_le_pow_right (by omega) h
  have vk {x k e a : ℕ} (hx : x ≤ k * V ^ e) (hk : k ≤ 32 := by norm_num)
      (ha : e < a := by norm_num) : x ≤ V ^ a :=
    hx.trans ((Nat.mul_le_mul_right _ (hk.trans hV32)).trans
      ((pow_succ' V e).symm.le.trans (vp ha)))
  have v1 {x a : ℕ} (hx : x ≤ V) (ha : a ≠ 0 := by norm_num) : x ≤ V ^ a :=
    hx.trans (Nat.le_self_pow ha V)
  have hVC {a : ℕ} (ha : a ≤ 144) : V ^ a ≤ (M * N) ^ C := by
    rw [hVG, ← pow_mul]
    exact (Nat.pow_le_pow_right (by omega) (by omega)).trans
      (hG ▸ mul_pow_le_pow (hM.trans hMN) (e1.trans hC0))
  have hunit := card_planUnit_le (R := Rt) hD hV Pl (hGp hNG) hU1G
  have hpair : Fintype.card (Sym2 T.Fl) ≤ V := hGp (hC.card_pair_le.trans hcG)
  have hB : ProgramBound Rt ch FL N U1 (V ^ 11) := {
    base_mul_base_le :=
      vk (k := 1) (e := 2) ((Nat.mul_le_mul hV.base_le hV.base_le).trans_eq (by ring))
    numUnits_le := vk ((card_planUnit Pl).symm.le.trans hunit)
    card_channel_le := vk (card_moveChannel_le hD hV)
    card_move_le := vk (card_move_le hD hV hH.b_pos)
    card_target_le := vk (card_target_le hD hV hH.b_pos)
    card_node_le := vk (card_node_le hD hV)
    card_pair_le := v1 hpair
    card_kind_le := v1 hV.card_kind_le
    types_le := v1 hV.types_le
    endTime_le := vk (k := 9) (e := 1) <|
      (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 hV.length_le)
        (Nat.mul_le_mul_left 6 hV.stages_le)) hV.one_le).trans_eq (by ring)
    units_le := vk (k := 19) (e := 9) <| (Nat.add_le_add
      ((Nat.mul_le_mul (Nat.mul_le_mul hV.places_le hpair)
        ((card_planUnit Pl).symm.le.trans hunit)).trans_eq
        (by ring : V * V * (18 * V ^ 7) = 18 * V ^ 9))
      ((by decide : 2 ≤ 32).trans (v1 (a := 9) hV32))).trans_eq (by ring) }
  have hsteps : Fintype.card ((Fin A × Fin A) ⊕ (moves Rt FL Pl).Channel) +
      (22 + 8 * V ^ 11) * (V ^ 11) ^ 12 ≤ (M * N) ^ C := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_congr (moveChannelEquiv Rt FL Pl)]
    have h1 : (22 + 8 * V ^ 11) * (V ^ 11) ^ 12 ≤ 9 * V ^ 143 :=
      (Nat.mul_le_mul_right _ (Nat.add_le_add_right
        ((by decide : 22 ≤ 32).trans (v1 (a := 11) hV32)) _)).trans_eq (by ring)
    exact (vk (k := 11) (e := 143) (a := 144) <|
      (Nat.add_le_add (Nat.add_le_add (hB.base_mul_base_le.trans (vp (a' := 143) (by norm_num)))
        (hB.card_channel_le.trans (vp (a' := 143) (by norm_num)))) h1).trans_eq (by ring)).trans
      (hVC le_rfl)
  have hB' : UnitBound Rt FL Pl N U1 (V ^ 11) 0 :=
    ⟨vk (card_moveSlot_le hD hV hH.b_pos), vk hunit, Nat.zero_le _⟩
  obtain ⟨prog⟩ := exists_treeProgram (R := Rt) (FL := FL) (Pl := Pl) hH.h_pos hH.b_pos N
    ⟨hG3.trans (v1 (hGp le_rfl)), (pow_mul V 11 4).symm.trans_le (hVC (by norm_num))⟩ hB hB'
    hsteps
  -- the units of the tree
  have hm_lg : m ≤ c * (c + 1) ^ 7 * lg M ^ 7 :=
    hm.trans ((Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hdep 7).trans_eq (mul_pow ..))).trans_eq
      (mul_assoc ..).symm)
  have hcnb := succ_mul_constNormBound_le (N := N) hM hC0 hX2 hm_lg
  have hedge : (((c + 1) * edgeUnitBound FL Uu A N ρ : ℕ) : ℝ) ≤
      (lg M ^ C : ℕ) * (M : ℝ) ^ (1 - 1 / (q : ℝ)) * (N + (M : ℝ) ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left
      (le_mul_rpow_neg hq (by omega) hX1 (hC.edgeUnitBound_pow_mul_le (lhat := N) hm1 hUu hAX))
      (Nat.cast_nonneg (c + 1))
    rw [← Nat.cast_mul, ← mul_assoc, ← Nat.cast_mul] at h1
    refine (h1.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hcnb) (by positivity))).trans_eq ?_
    rw [sub_eq_add_neg, Real.rpow_add (Nat.cast_pos.2 (by omega)), Real.rpow_one]
    push_cast
    ring
  have htot : treeUnitBound FL Uu A N ρ ≤ lg M ^ C * M * (N + M ^ 2) :=
    (hC.treeUnitBound_le hm1 hUu hAX).trans <| (mul_comm _ _).trans_le <|
      (Nat.mul_le_mul_right _ (Nat.le_succ c)).trans (hcnb.trans_eq (mul_assoc _ _ _).symm)
  -- the units that a party ever holds
  have hK : (4 + (2 * Fintype.card T.Nr * FL.lengthBound + 1 + c) * Fintype.card FL.Kind) * 8 ≤ C :=
    (Nat.mul_le_mul_right 8 (Nat.add_le_add_left (Nat.mul_le_mul (Nat.add_le_add_right
      (Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hC.card_nearPair_le)
        hC.lengthBound_le) 1) c) hC.card_kind_le) 4)).trans (e3.trans hC0)
  have hbase : N + 8 * m * N ≤ lg M ^ C * N :=
    (one_add_mul (8 * m) N).symm.trans_le <| Nat.mul_le_mul_right N <|
      (Nat.add_le_add ((Nat.one_le_pow 7 _ (by omega)).trans_eq (one_mul _).symm)
        ((Nat.mul_le_mul_left 8 hm_lg).trans_eq (mul_assoc ..).symm)).trans <|
        (add_mul 1 _ _).symm.trans_le (Nat.mul_pow_le_pow_of_add_le hl (by omega))
  -- the dead units
  have hdead : Fintype.card (MoveChannel Rt ch FL) ≤ M ^ C :=
    (card_moveChannel_le hD (sizeBound_of_le hC hm hX2 hA le_rfl le_rfl)).trans <| by
      rw [← pow_mul]
      exact (Nat.mul_pow_le_pow_of_add_le (C := 65)
        (hM.trans (Nat.le_mul_of_pos_left M (by omega))) (by norm_num)).trans
        (mul_pow_le_pow hM (by omega))
  -- the moves
  have hlaw (mv : Move Rt ch FL) :
      (mv.isVertex = true → mv.law ∈ laws) ∧ (mv.isVertex = false → mv.law = relayLaw R) := by
    rcases mv with _ | l <;> simp [Move.isVertex, Move.law, hC.law_mem]
  have hlen (mv : Move Rt ch FL) : mv.law.LengthLE c ∧ mv.law.labelLength ≤ c := by
    rcases mv with _ | l
    exacts [⟨fun _ _ => hC.one_le, Nat.zero_le _⟩,
      ⟨hC.lengthLE _ (hC.law_mem _), hC.labelLength_le _ (hC.law_mem _)⟩]
  have hok := towerPlan_ok_moveCap (R := Rt) (Pl := Pl) (lhat := N) (U0 := N) (U1 := U1) hH
    hC.rate_lt_one.le
  have hInit {n : Fin A → Fin A → Fin (N + 1)} (hn : ∀ a, ∑ c, ((n a c : ℕ) + n c a) ≤ N) :
      InitialBound N (initialCounts n) := fun a =>
    (sum_le_sum fun c _ => by split_ifs <;> simp [initialCounts]).trans (hn a)
  have hVC11 : V ^ 11 ≤ (M * N) ^ C := hVC (by norm_num)
  exact ⟨{
    A' := Fintype.card T.Node - A
    E := Fintype.card (Move Rt ch FL)
    U1 := U1
    U1_pos := hU1 ▸ Nat.succ_pos _
    moves := moves Rt FL Pl
    plan := towerPlan Rt FL Pl N N U1
    decidableGood := fun _ _ _ => Classical.propDecidable _
    cap := moveCap FL N Uu A N
    ok := hok
    isLaw := fun x => (moveOrder Rt ch FL x).isVertex
    law_mem := fun x => (hlaw _).1
    law_eq_relay := fun x => (hlaw _).2
    good_iff := fun n o x => by
      let f := outcomeOf Rt FL Pl o
      let mc := moveCount N (initialCounts n) f
      have h (mv : Move Rt ch FL) : GoodOutcome N (initialCounts n) f mv ↔
          if mv.isVertex then b * ∑ ν, f ⟨mv, ν⟩ ^ 2 ≤ FL.lengthBound * mc mv ^ 2 ∧
            ∀ ν, mc mv ≤ f ⟨mv, ν⟩
          else ∀ ν, f ⟨mv, ν⟩ = mc mv := by
        cases mv <;>
          simp only [Move.isVertex, ↓reduceIte, GoodOutcome, VertexMove.OutcomeShort, one_mul] <;>
          rfl
      have := h (moveOrder Rt ch FL x)
      simp only [f, mc, outcomeOf_moveOrder] at this
      exact this
    good_of_possible := fun _ _ _ => towerPlan_good_of_possible hℓ
    value := fun n init hloc hinit => by
      classical
      exact Plan.value_moves hok hℓ (fun _ _ _ => towerPlan_good_of_possible hℓ)
        (m := fun _ => c) (fun x => (hlen _).1) (fun x => hU1 ▸ Nat.add_le_add_right
          (Nat.mul_le_mul (hC.moveCap_le_constMoveCap hm1 hUu hAX)
            (Nat.add_le_add_left (hlen _).2 c)) 1) n init hloc hinit
    stage := fun p => (Pl.party.symm p).stage
    depth := J + 1
    root := Pl.party .root
    parent := treeParent Rt FL Pl hH.h_pos N
    units := treeUnits Rt FL Pl N
    dead := deadUnits N Rt FL Pl
    depth_le := hdep.trans (le_of_eq_of_le (congrArg _ (pow_one (lg M)).symm)
      (Nat.mul_pow_le_pow_of_add_le hl (e := 1) (by omega)))
    stage_le := fun p => Tower.Node.stage_le _
    stage_base := fun a => by rw [← Pl.party_base, Equiv.symm_apply_apply]; rfl
    stage_eq_depth_iff := fun p => Tower.Node.stage_eq_iff.trans Pl.party.symm_apply_eq
    stage_parent := fun n o p hp => by
      rw [treeParent, Equiv.symm_apply_apply]
      exact Tower.Node.stage_parent _ _ fun h0 => hp (by rw [← h0, Equiv.apply_symm_apply])
    card_children_le := fun n o p hp => card_children_le _ hp
    card_children_root_le := fun n o =>
      (card_children_root_le _).trans (hC.card_X_last_le.trans (by omega))
    card_dead_le := fun o => card_image_le.trans ((Fintype.card_congr
      (moveChannelEquiv Rt FL Pl)).le.trans hdead)
    stage_pos := fun r hr => (Equiv.symm_apply_apply Pl.party _).symm ▸
      (by rintro (_ | l) h p; exacts [absurd h Bool.false_ne_true, Nat.succ_pos _] :
        ∀ mv : Move Rt ch FL, mv.isVertex = true → ∀ p : mv.law.Role, 0 < (mv.party p).stage)
        _ hr _
    exists_parent := fun n hn o hg u hu => exists_parent _ (hInit hn) hg hu
    card_between_le := fun n hn o hg p hp => card_between_le _ (hInit hn) hg hp
    units_add_sum_le := fun n o p =>
      (Nat.cast_le.2 (treeUnits_add_sum_le hH _ hC.places_le hC.card_X_last_le p)).trans hedge
    sum_units_le := fun n o => (sum_treeUnits_le hH hC.rate_lt_one).trans htot
    sum_count_le := fun n o hg p => sum_count_le_card_seenAt hg hC.exists_nearPair p
    card_held_add_le := fun n hn o hg p =>
      (card_held_add_le hH.r_pos hH.b_pos hH.h_pos hg hC.exists_nearPair hC.card_slot_le hn
        p).trans (add_le_add (add_le_add (Nat.mul_le_mul_right _ hK)
          (by split_ifs; exacts [hbase, le_rfl])) (Nat.mul_le_mul_right _ (by omega)))
    program := prog
    parties_le := (Placement.card_node Pl).symm.le.trans (hB.card_node_le.trans hVC11)
    moves_le := hB.card_move_le.trans hVC11
    U1_le := (v1 hU1G).trans hVC11
    card_unit_le := hB'.card_unit_le.trans hVC11 }⟩

end Tower

/-- **Thin trees** (Theorem H.2 of [AnthropicVPVNP2026], pp. 45–46): for laws at the vertices of
the tower of `U_h` (Theorem G.2, as `Laws.exists_vertexLaws` gives them) whose contraction
satisfies `1 + 8 C₁ ≤ h / 4`, there is a constant `C` such that for every algebra `R` over their
ring, `M ≥ 2`, `A ≤ M` given nodes, `N ≥ 1` and `ℓ ≥ 1` there are thin trees (`ThinTrees`) with
the laws mapped to `R`, the bound `b = 2 ^ e(h)` of the children, the integer `lengthBound` of the
test of the law moves, the exponent `C` and `γ = 1 / log₂ b`. -/
theorem exists_thinTrees {A₀ : Type*} [CommSemiring A₀] {h : ℕ} [NeZero h] (h3 : 3 ≤ h)
    (FL : VertexLaws A₀ (SLTower.tower h 0 (by omega)))
    (hgain : 1 + 8 * FL.contraction ≤ (h : ℝ) / 4) :
    ∃ C : ℕ, ∀ (R : Type*) [CommSemiring R] [Algebra A₀ R] (M A N ℓ : ℕ), 2 ≤ M → A ≤ M →
      1 ≤ N → 1 ≤ ℓ → Nonempty (ThinTrees
        (((univ : Finset FL.Kind).toList.map FL.law).map fun L => L.map (algebraMap A₀ R))
        A N ℓ M (2 ^ SLTower.ee h) FL.lengthBound C
        (1 / Real.logb 2 ((2 ^ SLTower.ee h : ℕ) : ℝ))) := by
  obtain ⟨c, hc⟩ := exists_towers h3 FL hgain
  refine ⟨treeExponent c, fun R _ _ M A N ℓ hM hA hN hℓ => ?_⟩
  obtain ⟨n, m, Uu, ⟨Rt⟩, hC, hX1, hX2, hm1, hm, hUu⟩ := hc R (algebraMap A₀ R) M (by omega)
  have e : Real.logb 2 ((2 ^ SLTower.ee h : ℕ) : ℝ) = SLTower.ee h := by simp [Real.logb_pow]
  exact e ▸ exists_thinTrees_of_tower Rt hC le_rfl hm1 hm hUu hM hX1 hX2 hA hN hℓ

end Cslib.Circuits.Arithmetic.Separation.Trees
