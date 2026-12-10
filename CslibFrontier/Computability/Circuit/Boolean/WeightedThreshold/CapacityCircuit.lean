/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold
public import CslibFrontier.Computability.Circuit.Frontier.Rectangle
public import CslibFrontier.Foundations.Order.Changes
public import CslibFrontier.Init
import CslibFrontier.Foundations.Data.Finset.Quantile
import CslibFrontier.Foundations.Data.Nat.PowClog
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Int.Interval

/-!
# Capacity, direction runs, activations, cuts, and direction menus for weighted threshold circuits

This module develops semantic block-decomposition capacity bounds, coordinate-split / median-cut
rectangle extraction, and direction-menu bounds for native real-weight threshold programs:

1. **Scalar-block and finite-summary capacity**: `BlockKind`, `BlockDecomposition`, and
   `BlockDecomposition.two_pow_lt_mul_cost` bound `2 ^ n < 4 * K ^ 2 * cost` whenever both Boolean
   fibers are `K`-rectangle-free for every coordinate split.
2. **Native program, direction-run, and multilevel bounds**: revealing a native program in
   topological order (`weightedBlockDecomposition`, `blockDecomposition`, `DirectionRuns`,
   `multilevelDecomposition`) yields the C1 (`4 ^ |inputGates|`), C2 (single-direction),
   C2′ (multilevel), and C3 (`B`-run) lower bounds.
3. **Arbitrary scalar activations**: `ActivationOp`, `activationSignature`, and
   `activationBlockDecomposition` yield the C4 mixed-activation capacity bound
   (`two_pow_lt_of_activations`, `circuit_two_pow_lt_of_activations`).
4. **Median-cut and coordinate-split restrictions**: `inputSupport`, `glue`, `exists_median`, and
   `exists_rectangle_of_cut_with_fixed` prove the cut theorem (`lt_of_split`) and balanced
   cut-weight bound (`le_two_mul_add`).
5. **Direction-menu capacity bounds**: `gateSupport`, `biasMenu`, `MenuTable`, and
   `menuBlockDecomposition` prove Theorem 7.3 (`two_pow_lt_of_directionMenus`) and its corollaries
   for bounded internal fan-in and bounded integer internal weights.

## Main definitions

* `Cslib.Circuits.Boolean.WeightedThreshold.weightedSum`,
  `Cslib.Circuits.Boolean.WeightedThreshold.BlockKind`,
  `Cslib.Circuits.Boolean.WeightedThreshold.BlockDecomposition`: scalar and summary blocks.
* `Cslib.Circuits.Boolean.WeightedThreshold.weightedBlockDecomposition`,
  `Cslib.Circuits.Boolean.WeightedThreshold.blockDecomposition`,
  `Cslib.Circuits.Boolean.WeightedThreshold.evalFrom`,
  `Cslib.Circuits.Boolean.WeightedThreshold.DirectionRuns`,
  `Cslib.Circuits.Boolean.WeightedThreshold.multilevelDecomposition`: native program decompositions.
* `Cslib.Circuits.Boolean.WeightedThreshold.ActivationOp`,
  `Cslib.Circuits.Boolean.WeightedThreshold.activationSignature`,
  `Cslib.Circuits.Boolean.WeightedThreshold.activationInterpretation`,
  `Cslib.Circuits.Boolean.WeightedThreshold.ofWeightedThreshold`,
  `Cslib.Circuits.Boolean.WeightedThreshold.activationInputGates`,
  `Cslib.Circuits.Boolean.WeightedThreshold.activationBlockDecomposition`: scalar-activation basis.
* `Cslib.Circuits.Boolean.WeightedThreshold.inputSupport`,
  `Cslib.Circuits.Boolean.WeightedThreshold.glue`: direct-input supports and split gluing.
* `Cslib.Circuits.Boolean.WeightedThreshold.gateSupport`,
  `Cslib.Circuits.Boolean.WeightedThreshold.biasMenu`,
  `Cslib.Circuits.Boolean.WeightedThreshold.directionGates`,
  `Cslib.Circuits.Boolean.WeightedThreshold.directionMenuSum`,
  `Cslib.Circuits.Boolean.WeightedThreshold.MenuTable`,
  `Cslib.Circuits.Boolean.WeightedThreshold.trueMenuTable`,
  `Cslib.Circuits.Boolean.WeightedThreshold.menuHistory`,
  `Cslib.Circuits.Boolean.WeightedThreshold.menuBlockDecomposition`: bias-menu decompositions.

## Main results

* `Cslib.Circuits.Boolean.WeightedThreshold.BlockDecomposition.two_pow_lt_mul_cost`:
  semantic capacity lower bound.
* `Cslib.Circuits.Boolean.WeightedThreshold.cost_weightedBlockDecomposition`,
  `Cslib.Circuits.Boolean.WeightedThreshold.cost_blockDecomposition`,
  `Cslib.Circuits.Boolean.WeightedThreshold.two_pow_lt_mul_four_pow_inputGates`,
  `Cslib.Circuits.Boolean.WeightedThreshold.lt_two_mul_add_two_mul_inputGates`,
  `Cslib.Circuits.Boolean.WeightedThreshold.piecesAtMost_evalFrom`,
  `Cslib.Circuits.Boolean.WeightedThreshold.changesAtMost_evalFrom`,
  `Cslib.Circuits.Boolean.WeightedThreshold.two_pow_lt_of_direction`,
  `Cslib.Circuits.Boolean.WeightedThreshold.lt_of_direction`,
  `Cslib.Circuits.Boolean.WeightedThreshold.two_pow_lt_of_runs`,
  `Cslib.Circuits.Boolean.WeightedThreshold.lt_of_runs`,
  `Cslib.Circuits.Boolean.WeightedThreshold.two_pow_lt_of_multilevel`,
  `Cslib.Circuits.Boolean.WeightedThreshold.two_pow_sub_lt_of_multilevel`: C1, C2, C2′, C3 bounds.
* `Cslib.Circuits.Boolean.WeightedThreshold.cost_activationBlockDecomposition`,
  `Cslib.Circuits.Boolean.WeightedThreshold.two_pow_lt_of_activations`,
  `Cslib.Circuits.Boolean.WeightedThreshold.circuit_two_pow_lt_of_activations`: C4 activation bound.
* `Cslib.Circuits.Boolean.WeightedThreshold.exists_median`,
  `Cslib.Circuits.Boolean.WeightedThreshold.exists_rectangle_of_cut_with_fixed`,
  `Cslib.Circuits.Boolean.WeightedThreshold.exists_rectangle_of_cut`,
  `Cslib.Circuits.Boolean.WeightedThreshold.exists_rectangle_of_split`,
  `Cslib.Circuits.Boolean.WeightedThreshold.lt_of_split`,
  `Cslib.Circuits.Boolean.WeightedThreshold.circuit_lt_of_split`,
  `Cslib.Circuits.Boolean.WeightedThreshold.le_two_mul_add`,
  `Cslib.Circuits.Boolean.WeightedThreshold.circuit_le_two_mul_add`: cut and split bounds.
* `Cslib.Circuits.Boolean.WeightedThreshold.cost_menuBlockDecomposition`,
  `Cslib.Circuits.Boolean.WeightedThreshold.card_biasMenu_le_two_pow_gateSupport`,
  `Cslib.Circuits.Boolean.WeightedThreshold.card_biasMenu_le_one_add_sum_natAbs`,
  `Cslib.Circuits.Boolean.WeightedThreshold.card_biasMenu_le_one_add_mul`,
  `Cslib.Circuits.Boolean.WeightedThreshold.two_pow_lt_of_directionMenus`,
  `Cslib.Circuits.Boolean.WeightedThreshold.circuit_two_pow_lt_of_directionMenus`,
  `Cslib.Circuits.Boolean.WeightedThreshold.two_pow_lt_of_directionMenus_fanIn`,
  `Cslib.Circuits.Boolean.WeightedThreshold.circuit_two_pow_lt_of_directionMenus_fanIn`,
  `Cslib.Circuits.Boolean.WeightedThreshold.two_pow_lt_of_directionMenus_intWeight`,
  `Cslib.Circuits.Boolean.WeightedThreshold.circuit_two_pow_lt_of_directionMenus_intWeight`,
  `Cslib.Circuits.Boolean.WeightedThreshold.two_pow_lt_of_direction_intWeight`:
  direction-menu bounds.

## References

* [S. Schlesinger, *Algebraic circuit formalizations in Complexitylib*, Threshold/Defs and
  Threshold/Internal/{Capacity,Activation,Cut,Split}][Schlesinger2026Algebraic]
* [*Threshold Circuits as Decision Trees and Finite-State Programs*, Section 7.2]
  [ThresholdCircuitRepresentations2026]
-/

/-! ## Capacity of scalar blocks and finite summaries -/

@[expose] public section

namespace Cslib.Circuits.Boolean.WeightedThreshold

variable {n : ℕ}

local notation "glue" => fun (U : Finset (Fin n)) (p : U → Bool)
  (q : {i : Fin n // i ∉ U} → Bool) =>
    Equiv.symm (Equiv.piEquivPiSubtypeProd (· ∈ U) fun _ => Bool) (p, q)

/-- The weighted sum `∑ i, w i * (x i).toNat` of a Boolean input `x` with real weights `w`. -/
abbrev weightedSum (w : Fin n → ℝ) (x : Fin n → Bool) : ℝ :=
  ∑ i, w i * Bool.toNat (x i)

/-- The kind of a block in a block decomposition. -/
inductive BlockKind
  /-- A one-dimensional block whose value changes at most `T` times along its weighted sum. -/
  | oneDim (T : ℕ)
  /-- A summary block, depending on the first side of every split through at most `V`
  values. -/
  | summary (V : ℕ)

namespace BlockKind

/-- The capacity cost of a block: `4T` for a one-dimensional block with `T ≥ 1` changes, `1`
for one without changes, and `V` for a summary block. -/
def cost : BlockKind → ℕ
  | oneDim T => if T = 0 then 1 else 4 * T
  | summary V => V

/-- A step of kind `κ` from the history `prev` to the history `next`.

* One-dimensional with `T` changes: for some weight vector `w` and some `Φ`,
  `next x = Φ (prev x) ⟨w, x⟩`, where every `Φ η` changes at most `T` times.
* Summary with `V` values: for every split `U`, some `σ` on the first side with `V` values and
  some `Φ` satisfy `next (glue U p q) = Φ (prev (glue U p q)) (σ p) q`. Here `glue`
  denotes the inverse of `Equiv.piEquivPiSubtypeProd` for the split. -/
def Step {H : Type*} : BlockKind → ((Fin n → Bool) → H) → ((Fin n → Bool) → H) → Prop
  | oneDim T, prev, next => ∃ (w : Fin n → ℝ) (Φ : H → ℝ → H),
      (∀ η, ChangesAtMost (Φ η) T) ∧ ∀ x, next x = Φ (prev x) (weightedSum w x)
  | summary V, prev, next => ∀ U : Finset (Fin n), ∃ (σ : (U → Bool) → Fin V)
      (Φ : H → Fin V → (↥(↑U : Set (Fin n))ᶜ → Bool) → H),
      ∀ p q, next (glue U p q) = Φ (prev (glue U p q)) (σ p) q

end BlockKind

/-- A decomposition of `f` into blocks: histories `history 0, …, history length`, the first
constant, each obtained from the previous one by a step of the given kind, and `f` read off the
last history. -/
structure BlockDecomposition (f : Cslib.BooleanFunction n) (H : Type*) where
  /-- The number of blocks. -/
  length : ℕ
  /-- The kind of each block. -/
  kind : ℕ → BlockKind
  /-- The history after the first `i` blocks. -/
  history : ℕ → (Fin n → Bool) → H
  /-- The output read from the final history. -/
  output : H → Bool
  /-- Before any block, the history is constant. -/
  history_zero : ∀ x y, history 0 x = history 0 y
  /-- Each block is a step of its kind. -/
  step : ∀ i < length, (kind i).Step (history i) (history (i + 1))
  /-- The final history determines `f`. -/
  output_history : ∀ x, output (history length x) = f x

/-- The capacity cost of a block decomposition: the product of the costs of its blocks. -/
def BlockDecomposition.cost {f : Cslib.BooleanFunction n} {H : Type*}
    (D : BlockDecomposition f H) : ℕ :=
  ∏ i ∈ Finset.range D.length, (D.kind i).cost

namespace BlockKind

/-- The factor by which a block shrinks the first side. -/
private def pcost : BlockKind → ℕ
  | oneDim T => if T = 0 then 1 else 2 * T
  | summary V => V

/-- The factor by which a block shrinks the second side. -/
private def qcost : BlockKind → ℕ
  | oneDim T => if T = 0 then 1 else 2
  | summary _ => 1

private theorem cost_eq_mul (κ : BlockKind) : κ.cost = κ.pcost * κ.qcost := by
  cases κ with
  | oneDim T =>
    simp only [cost, pcost, qcost]
    split_ifs <;> ring
  | summary V => simp [cost, pcost, qcost]

private theorem qcost_pos (κ : BlockKind) : 0 < κ.qcost := by
  cases κ with
  | oneDim T => by_cases hT : T = 0 <;> simp [qcost, hT]
  | summary V => simp [qcost]

private theorem pcost_pos_of_step {H : Type*} {κ : BlockKind} {prev next : (Fin n → Bool) → H}
    (h : κ.Step prev next) : 0 < κ.pcost := by
  cases κ with
  | oneDim T =>
    simp only [pcost]
    split_ifs <;> omega
  | summary V =>
    obtain ⟨σ, -, -⟩ := h ∅
    exact Fin.pos (σ fun _ => false)

end BlockKind

/-- After the first `i` blocks, some rectangle with sides of at least `NP` and `NQ` elements
has the history determined by the second side. -/
private def Reachable {f : Cslib.BooleanFunction n} {H : Type*} (D : BlockDecomposition f H)
    (U : Finset (Fin n)) (i NP NQ : ℕ) : Prop :=
  ∃ (P : Finset (U → Bool)) (Q : Finset (↥(↑U : Set (Fin n))ᶜ → Bool))
    (η : (↥(↑U : Set (Fin n))ᶜ → Bool) → H),
    NP ≤ P.card ∧ NQ ≤ Q.card ∧ ∀ p ∈ P, ∀ q ∈ Q, D.history i (glue U p q) = η q

variable {f : Cslib.BooleanFunction n} {H : Type*}

private theorem reachable_zero (D : BlockDecomposition f H) (U : Finset (Fin n)) :
    Reachable D U 0 (2 ^ U.card) (2 ^ Uᶜ.card) := by
  refine ⟨Finset.univ, Finset.univ, fun _ => D.history 0 (fun _ => false), ?_, ?_,
    fun _ _ _ _ => D.history_zero _ _⟩
  · simp [Finset.card_univ, Fintype.card_bool]
  · simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool]
    change 2 ^ Uᶜ.card ≤ 2 ^ Fintype.card {i : Fin n // i ∉ U}
    simp [Fintype.card_subtype_compl, Finset.card_compl]

private theorem reachable_succ (D : BlockDecomposition f H) (U : Finset (Fin n)) {i NP NQ : ℕ}
    (hi : i < D.length) (h : Reachable D U i NP NQ) :
    Reachable D U (i + 1) (NP / (D.kind i).pcost) (NQ / (D.kind i).qcost) := by
  classical
  obtain ⟨P, Q, η, hP, hQ, hη⟩ := h
  have hstep := D.step i hi
  have hG := BlockKind.pcost_pos_of_step hstep
  generalize D.kind i = κ at hstep hG ⊢
  cases κ with
  | oneDim T =>
    obtain ⟨w, Φ, hΦ, hnext⟩ := hstep
    let α : (U → Bool) → ℝ := fun p => weightedSum w (glue U p fun _ => false)
    let β : (↥(↑U : Set (Fin n))ᶜ → Bool) → ℝ := fun q => weightedSum w (glue U (fun _ => false) q)
    let Ψ : (↥(↑U : Set (Fin n))ᶜ → Bool) → ℝ → H := fun q t => Φ (η q) (t + β q)
    have hval : ∀ p ∈ P, ∀ q ∈ Q, D.history (i + 1) (glue U p q) = Ψ q (α p) := by
      intro p hp q hq
      rw [hnext, hη p hp q hq]
      congr 1
      dsimp only [α, β, weightedSum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j ∈ U <;> simp [Equiv.piEquivPiSubtypeProd, hj]
    obtain ⟨P', hP', Qbad, hQbad, hcardP, hcardQ, hconst⟩ :=
      ChangesAtMost.exists_sorted_group P Q α Ψ hG
        (fun q _ => (hΦ (η q)).comp_monotone (monotone_id.add_const (β q)))
    refine ⟨P', Q.filter (· ∉ Qbad),
      fun q => if h : P'.Nonempty then Ψ q (α h.choose) else Ψ q 0, ?_, ?_, ?_⟩
    · exact (Nat.div_le_div_right hP).trans hcardP
    · have hsplit := Finset.card_filter_add_card_filter_not (s := Q) (fun q => q ∈ Qbad)
      rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hQbad] at hsplit
      by_cases hT : T = 0
      · simp only [BlockKind.pcost, BlockKind.qcost, hT, ite_true, zero_mul, one_mul] at hcardQ ⊢
        omega
      · simp only [BlockKind.pcost, BlockKind.qcost, hT, ite_false] at hcardQ ⊢
        have h2 : 2 * Qbad.card ≤ Q.card :=
          Nat.le_of_mul_le_mul_left (by linarith) (Nat.pos_of_ne_zero hT)
        omega
    · intro p hp q hq
      obtain ⟨hqQ, hqbad⟩ := Finset.mem_filter.mp hq
      have hne : P'.Nonempty := ⟨p, hp⟩
      simp only [dite_eq_left hne, hval p (hP' hp) q hqQ]
      exact hconst q hqQ hqbad p hp _ hne.choose_spec
  | summary V =>
    obtain ⟨σ, Φ, hΦ⟩ := hstep U
    obtain ⟨v, -, hv⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
      (s := P) (t := Finset.univ) (f := σ) (n := P.card / V) (by simp)
      ⟨σ fun _ => false, Finset.mem_univ _⟩
      (by simpa [Finset.card_univ] using Nat.mul_div_le P.card V)
    refine ⟨P.filter (σ · = v), Q, fun q => Φ (η q) v q, (Nat.div_le_div_right hP).trans hv,
      by simpa [BlockKind.qcost] using hQ, fun p hp q hq => ?_⟩
    obtain ⟨hp, hσ⟩ := Finset.mem_filter.mp hp
    rw [hΦ, hη p hp q hq, hσ]

private theorem reachable_le (D : BlockDecomposition f H) (U : Finset (Fin n)) :
    ∀ i ≤ D.length, Reachable D U i
      (2 ^ U.card / ∏ j ∈ Finset.range i, (D.kind j).pcost)
      (2 ^ Uᶜ.card / ∏ j ∈ Finset.range i, (D.kind j).qcost) := by
  intro i hi
  induction i with
  | zero => simpa using reachable_zero D U
  | succ i ih =>
    have := reachable_succ D U (by omega) (ih (by omega))
    simpa [Finset.prod_range_succ, Nat.div_div_eq_div_mul] using this

private theorem not_reachable {K : ℕ}
    (hf : ∀ b : Bool, Frontier.RectangleFree {x | f x = b} K) (D : BlockDecomposition f H)
    (U : Finset (Fin n)) {NP NQ : ℕ} (h : Reachable D U D.length NP NQ) (hP : K ≤ NP)
    (hQ : 2 * K ≤ NQ) : False := by
  classical
  obtain ⟨P, Q, η, hNP, hNQ, hη⟩ := h
  let o : (↥(↑U : Set (Fin n))ᶜ → Bool) → Bool := fun q => D.output (η q)
  have hf' (p) (hp : p ∈ P) (q) (hq : q ∈ Q) : f (glue U p q) = o q := by
    rw [← D.output_history, hη p hp q hq]
  have hsplit := Finset.card_filter_add_card_filter_not (s := Q) (fun q => o q = true)
  simp only [Bool.not_eq_true] at hsplit
  obtain ⟨b, hb⟩ : ∃ b : Bool, K ≤ (Q.filter fun q => o q = b).card := by
    by_contra! hno
    linarith [hno true, hno false]
  have hrect : Frontier.rectangle (↑U) (↑P)
      (↑(Q.filter fun q => o q = b)) ⊆ {x | f x = b} := by
    intro x hx
    have hx' : glue U ((↑U : Set (Fin n)).domRestrict x)
        ((↑U : Set (Fin n))ᶜ.domRestrict x) = x :=
      (Equiv.piEquivPiSubtypeProd (· ∈ U) fun _ => Bool).symm_apply_apply x
    exact hx' ▸ (hf' _ hx.1 _ (Finset.mem_filter.mp hx.2).1).trans (Finset.mem_filter.mp hx.2).2
  rcases (hf b).ncard_lt_or _ _ _ hrect with h | h <;>
    simp only [Set.ncard_coe_finset] at h <;> omega

/-- **Theorem U (one-dimensional capacity).** If `f` is two-sided `K`-rectangle-free, every
block decomposition of `f` has `2ⁿ < 4 K² · cost`. -/
theorem BlockDecomposition.two_pow_lt_mul_cost {K : ℕ}
    (hf : ∀ b : Bool, Frontier.RectangleFree {x | f x = b} K)
    (D : BlockDecomposition f H) : 2 ^ n < 4 * K ^ 2 * D.cost := by
  by_contra hle
  push Not at hle
  have hK : 0 < K := (hf false).pos
  set Dp := ∏ j ∈ Finset.range D.length, (D.kind j).pcost with hDpdef
  set Dq := ∏ j ∈ Finset.range D.length, (D.kind j).qcost with hDqdef
  have hcost : D.cost = Dp * Dq := by
    simp only [BlockDecomposition.cost, BlockKind.cost_eq_mul, Finset.prod_mul_distrib, Dp, Dq]
  have hDp : 0 < Dp := Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun j hj =>
    (BlockKind.pcost_pos_of_step (D.step j (Finset.mem_range.mp hj))).ne')
  have hDq : 0 < Dq := Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ =>
    (BlockKind.qcost_pos _).ne')
  set a := Nat.clog 2 (K * Dp) with hadef
  have ha1 : K * Dp ≤ 2 ^ a := Nat.le_pow_clog one_lt_two _
  have ha2 : 2 ^ a < 2 * (K * Dp) := Nat.pow_clog_lt_mul one_lt_two (Nat.mul_pos hK hDp).ne'
  have hpos : 0 < 2 * K * Dq := by positivity
  have key : 2 ^ a * (2 * K * Dq) < 2 ^ n := by
    calc 2 ^ a * (2 * K * Dq) < 2 * (K * Dp) * (2 * K * Dq) :=
          Nat.mul_lt_mul_of_pos_right ha2 hpos
      _ = 4 * K ^ 2 * (Dp * Dq) := by ring
      _ ≤ 2 ^ n := by rw [← hcost]; exact hle
  have han : a ≤ n :=
    ((Nat.pow_lt_pow_iff_right one_lt_two).mp ((Nat.le_mul_of_pos_right _ hpos).trans_lt key)).le
  obtain ⟨U, -, hU⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin n))) (n := a) (by simpa using han)
  have hUc : Uᶜ.card = n - a := by rw [Finset.card_compl, hU, Fintype.card_fin]
  have reach := reachable_le D U D.length le_rfl
  rw [hU, hUc, ← hDpdef, ← hDqdef] at reach
  refine not_reachable hf D U reach ((Nat.le_div_iff_mul_le hDp).mpr ha1) ?_
  rw [Nat.le_div_iff_mul_le hDq]
  exact (Nat.lt_of_mul_lt_mul_left (a := 2 ^ a) (by rwa [← pow_add, Nat.add_sub_cancel' han])).le

end Cslib.Circuits.Boolean.WeightedThreshold

end

/-! ## Scalar-block and direction-run capacity of native programs -/

@[expose] public section

namespace Cslib.Circuits.Boolean.WeightedThreshold

open Finset

variable {n g : ℕ}

/-- The capacity cost of `BlockKind.oneDim T` equals `max 1 (4 * T)`. -/
theorem cost_oneDim_eq_max (T : ℕ) : (BlockKind.oneDim T).cost = max 1 (4 * T) := by
  simp only [BlockKind.cost]
  split_ifs with hT
  · simp [hT]
  · omega

/-- Revealing one more gate of a masked valuation: the values of `v` before `gate + 1`, with
later gates reading `false`, are those before `gate` updated at `gate` to `v gate`. -/
private theorem ite_val_lt_succ_eq_update (v : Fin g → Bool) (gate : Fin g) :
    (fun j : Fin g => if j.val < gate.val + 1 then v j else false) =
      Function.update (fun j => if j.val < gate.val then v j else false) gate (v gate) := by
  funext j
  by_cases hj : j = gate
  · subst j
    simp
  · rw [Function.update_of_ne hj]
    have hv : j.val ≠ gate.val := fun h => hj (Fin.ext h)
    have heq : (j.val < gate.val + 1) ↔ j.val < gate.val := by omega
    simp only [heq]

private theorem masked_weighted_succ {σ : Signature} (p : Program σ n g)
    (weight : ∀ op : σ.Op, Fin (σ.Arity op) → ℝ) (activate : σ.Op → ℝ → Bool)
    (gate : Fin g) (x : Fin n → Bool) :
    (fun j : Fin g => if j.val < gate.val + 1 then
        p.eval (weightedInterpretation weight activate) x j else false) =
      Function.update
        (fun j => if j.val < gate.val then
          p.eval (weightedInterpretation weight activate) x j else false)
        gate (activate (p.lines gate).op
          ((∑ i, wireWeight (p.lines gate) weight (.input i) * (x i).toNat) +
          ∑ j, wireWeight (p.lines gate) weight (.gate j) *
            (if j.val < gate.val then
              p.eval (weightedInterpretation weight activate) x j else false).toNat)) := by
  rw [ite_val_lt_succ_eq_update,
    eval_weighted_gate_eq_of_forall_lt p weight activate x gate
      (v := fun j => if j.val < gate.val then
        p.eval (weightedInterpretation weight activate) x j else false)
      fun j hj => by simp [hj]]

private theorem masked_weighted_step {σ : Signature} (p : Program σ n g)
    (weight : ∀ op : σ.Op, Fin (σ.Arity op) → ℝ) (activate : σ.Op → ℝ → Bool)
    (active : Finset (Fin g)) (T : Fin g → ℕ)
    (hzero : ∀ j ∉ active, ∀ i, wireWeight (p.lines j) weight (.input i) = 0)
    (hT : ∀ j ∈ active, ChangesAtMost (activate (p.lines j).op) (T j)) (gate : Fin g) :
    (BlockKind.oneDim (if gate ∈ active then T gate else 0)).Step
      (fun x j => if j.val < gate.val then
        p.eval (weightedInterpretation weight activate) x j else false)
      (fun x j => if j.val < gate.val + 1 then
        p.eval (weightedInterpretation weight activate) x j else false) := by
  classical
  by_cases hgate : gate ∈ active
  · simp only [hgate, ite_true, BlockKind.Step]
    exact ⟨fun i => wireWeight (p.lines gate) weight (.input i),
      fun z t => Function.update z gate (activate (p.lines gate).op
        (t + ∑ j, wireWeight (p.lines gate) weight (.gate j) * (z j).toNat)),
      fun z => ((hT gate hgate).comp_monotone (monotone_id.add_const _)).comp
        (Function.update z gate),
      masked_weighted_succ p weight activate gate⟩
  · simp only [hgate, ite_false, BlockKind.Step]
    exact ⟨fun _ => 0,
      fun z _ => Function.update z gate (activate (p.lines gate).op
        (∑ j, wireWeight (p.lines gate) weight (.gate j) * (z j).toNat)),
      fun _ => ChangesAtMost.const _, fun x => by
        simpa only [hzero gate hgate, zero_mul, sum_const_zero, zero_add] using
          masked_weighted_succ p weight activate gate x⟩

/-- Revealing the gate evaluation of any real-weight scalar-activation program one gate at a time
gives a scalar block decomposition: gates in `active` use change bound `T j`, and every gate
outside `active` has zero aggregated input weights and change bound `0`. -/
noncomputable abbrev weightedBlockDecomposition {σ : Signature} (p : Program σ n g)
    (weight : ∀ op : σ.Op, Fin (σ.Arity op) → ℝ) (activate : σ.Op → ℝ → Bool)
    (readout : (Fin g → Bool) → Bool) (active : Finset (Fin g)) (T : Fin g → ℕ)
    (hzero : ∀ j ∉ active, ∀ i, wireWeight (p.lines j) weight (.input i) = 0)
    (hT : ∀ j ∈ active, ChangesAtMost (activate (p.lines j).op) (T j)) :
    BlockDecomposition (fun x => readout (p.eval (weightedInterpretation weight activate) x))
      (Fin g → Bool) where
  length := g
  kind := fun i => .oneDim (if h : i < g then if ⟨i, h⟩ ∈ active then T ⟨i, h⟩ else 0 else 0)
  history := fun i x j =>
    if j.val < i then p.eval (weightedInterpretation weight activate) x j else false
  output := readout
  history_zero := by simp
  step := fun i hi => by
    simpa only [dite_eq_left hi] using
      masked_weighted_step p weight activate active T hzero hT ⟨i, hi⟩
  output_history := fun x => by simp

/-- Each gate `j ∈ active` costs `max 1 (4 * T j)`, and every other gate costs `1`. -/
theorem cost_weightedBlockDecomposition {σ : Signature} (p : Program σ n g)
    (weight : ∀ op : σ.Op, Fin (σ.Arity op) → ℝ) (activate : σ.Op → ℝ → Bool)
    (readout : (Fin g → Bool) → Bool) (active : Finset (Fin g)) (T : Fin g → ℕ)
    (hzero : ∀ j ∉ active, ∀ i, wireWeight (p.lines j) weight (.input i) = 0)
    (hT : ∀ j ∈ active, ChangesAtMost (activate (p.lines j).op) (T j)) :
    (weightedBlockDecomposition p weight activate readout active T hzero hT).cost =
      ∏ j ∈ active, max 1 (4 * T j) := by
  classical
  simp only [BlockDecomposition.cost, ← Fin.prod_univ_eq_prod_range, dite_eq_left, Fin.isLt]
  have hcost (j : Fin g) :
      (BlockKind.oneDim (if j ∈ active then T j else 0)).cost =
        if j ∈ active then max 1 (4 * T j) else 1 := by
    rw [cost_oneDim_eq_max]
    split_ifs <;> simp
  simp only [hcost, Finset.prod_ite_mem, Finset.univ_inter]

/-- Revealing the existing gate evaluation one gate at a time gives a scalar block decomposition.
The output may be any fixed Boolean readout of the gate values. -/
noncomputable def blockDecomposition (p : Program signature n g)
    (readout : (Fin g → Bool) → Bool) :
    BlockDecomposition (fun x => readout (p.eval interpretation x)) (Fin g → Bool) :=
  weightedBlockDecomposition p Op.weight (fun op t => decide (op.threshold ≤ t)) readout
    (inputGates p) (fun _ => 1) (fun _ hj => inputWeight_eq_zero_of_not_mem p hj)
    fun _ _ => ChangesAtMost.decide_le _

/-- Every effective input-reading gate costs four, and every other gate costs one. -/
theorem cost_blockDecomposition (p : Program signature n g)
    (readout : (Fin g → Bool) → Bool) :
    (blockDecomposition p readout).cost = 4 ^ (inputGates p).card :=
  (cost_weightedBlockDecomposition p Op.weight (fun op t => decide (op.threshold ≤ t)) readout
    (inputGates p) (fun _ => 1) (fun _ hj => inputWeight_eq_zero_of_not_mem p hj)
    fun _ _ => ChangesAtMost.decide_le _).trans (by simp)

/-- **C1 capacity bound.** Any Boolean readout of a weighted program's gate values computing a
function whose two fibers are `K`-rectangle-free satisfies this input-reading-gate bound. -/
theorem two_pow_lt_mul_four_pow_inputGates (p : Program signature n g)
    (readout : (Fin g → Bool) → Bool) {f : Cslib.BooleanFunction n} {K : ℕ}
    (hreadout : ∀ x, readout (p.eval interpretation x) = f x)
    (hf : ∀ b : Bool, Frontier.RectangleFree {x | f x = b} K) :
    2 ^ n < 4 * K ^ 2 * 4 ^ (inputGates p).card := by
  have h := (blockDecomposition p readout).two_pow_lt_mul_cost
    (fun b => by simpa only [hreadout] using hf b)
  simpa only [cost_blockDecomposition] using h

/-- The C1 bound for a single-output circuit whose output selects a gate. -/
theorem circuit_two_pow_lt_mul_four_pow_inputGates (c : Circuit signature n 1)
    (houtput : ∃ gate, c.outputs 0 = .gate gate) {f : Cslib.BooleanFunction n} {K : ℕ}
    (hcomputes : ∀ x, c.eval interpretation x 0 = f x)
    (hf : ∀ b : Bool, Frontier.RectangleFree {x | f x = b} K) :
    2 ^ n < 4 * K ^ 2 * 4 ^ (inputGates c.program).card := by
  obtain ⟨gate, hgate⟩ := houtput
  apply two_pow_lt_mul_four_pow_inputGates c.program (fun z => z gate) ?_ hf
  simpa only [Circuit.eval_of_output_eq_gate hgate] using hcomputes

/-! ### Parametric gate evaluation and piece bounds (Lemma 2) -/

/-- The gate values when every gate in `fixed` takes the value given by `η`, and every other
gate `gate` receives the real input contribution `z gate` in place of its weighted input sum. -/
noncomputable def evalFrom (p : Program signature n g) (fixed : Finset (Fin g))
    (η : Fin g → Bool) (z : Fin g → ℝ) (gate : Fin g) : Bool :=
  if gate ∈ fixed then η gate else
    decide ((p.lines gate).op.threshold ≤ z gate +
      ∑ prior : Fin g, if _h : prior < gate then
        gateWeight p gate prior * (evalFrom p fixed η z prior).toNat else 0)
termination_by gate

/-- Overriding gates by their true values and feeding the other gates their true weighted input
sums recovers the ordinary evaluation, gate by gate. -/
theorem evalFrom_eq_eval (p : Program signature n g) {fixed : Finset (Fin g)} {η : Fin g → Bool}
    {z : Fin g → ℝ} {x : Fin n → Bool} (gate : Fin g)
    (hfix : ∀ prior ≤ gate, prior ∈ fixed → η prior = p.eval interpretation x prior)
    (hz : ∀ prior ≤ gate, prior ∉ fixed → z prior = ∑ i, inputWeight p prior i * (x i).toNat) :
    evalFrom p fixed η z gate = p.eval interpretation x gate := by
  fun_induction evalFrom p fixed η z gate with
  | case1 gate hgate => exact hfix gate le_rfl hgate -- gate ∈ fixed
  | case2 gate hgate ih => -- gate ∉ fixed: threshold on weighted sum
    rw [eval_gate_eq, hz gate le_rfl hgate]
    have hsum : (∑ prior : Fin g, if _h : prior < gate then
          gateWeight p gate prior * (evalFrom p fixed η z prior).toNat else 0) =
        ∑ prior : Fin g, gateWeight p gate prior * (p.eval interpretation x prior).toNat := by
      apply sum_congr rfl
      intro prior _
      by_cases hprior : prior < gate
      · rw [dite_eq_left hprior, ih prior hprior
          (fun k hk => hfix k (hk.trans hprior.le))
          (fun k hk => hz k (hk.trans hprior.le))]
      · rw [dite_eq_right hprior, gateWeight_eq_zero_of_le p gate prior (le_of_not_gt hprior),
          zero_mul]
    rw [hsum]

/-- The values of the first `d` gates under `evalFrom`, as functions of the parameter `t`. -/
private noncomputable def prefixValues (p : Program signature n g) (fixed : Finset (Fin g))
    (η : Fin g → Bool) (slope : Fin g → ℝ) (d : ℕ) (t : ℝ) : Fin g → Bool :=
  fun gate => if gate.val < d then evalFrom p fixed η (fun k => slope k * t) gate else false

open scoped Classical in
/-- The number of unfixed gates with a nonzero slope among the first `d` gates. -/
private noncomputable def activeCount (fixed : Finset (Fin g)) (slope : Fin g → ℝ) (d : ℕ) : ℕ :=
  (Finset.univ.filter fun gate : Fin g => gate.val < d ∧ gate ∉ fixed ∧ slope gate ≠ 0).card

private theorem activeCount_succ (fixed : Finset (Fin g)) (slope : Fin g → ℝ) {d : ℕ}
    (j₀ : Fin g) (hj₀ : j₀.val = d) :
    activeCount fixed slope (d + 1) = activeCount fixed slope d +
      if j₀ ∉ fixed ∧ slope j₀ ≠ 0 then 1 else 0 := by
  classical
  simp only [activeCount, Finset.card_filter]
  have hterm : (if j₀ ∉ fixed ∧ slope j₀ ≠ 0 then 1 else 0) =
      ∑ j : Fin g, if j₀ = j then (if j ∉ fixed ∧ slope j ≠ 0 then 1 else 0) else 0 := by
    simp
  rw [hterm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j = j₀
  · subst hj
    simp [hj₀]
  · have hlt : (j.val < d + 1) ↔ j.val < d := by
      have := Fin.val_ne_of_ne hj
      omega
    simp [Ne.symm hj, hlt]

private theorem evalFrom_next (p : Program signature n g) (fixed : Finset (Fin g))
    (η : Fin g → Bool) (slope : Fin g → ℝ) {d : ℕ} (j₀ : Fin g) (hj₀ : j₀.val = d) (t : ℝ) :
    evalFrom p fixed η (fun k => slope k * t) j₀ =
      if j₀ ∈ fixed then η j₀ else
        decide ((p.lines j₀).op.threshold ≤ slope j₀ * t +
          ∑ k : Fin g, if k < j₀ then
            gateWeight p j₀ k * (prefixValues p fixed η slope d t k).toNat else 0) := by
  rw [evalFrom]
  simp only [dite_eq_ite]
  have hsum : (∑ k : Fin g, if k < j₀ then
        gateWeight p j₀ k * (evalFrom p fixed η (fun k => slope k * t) k).toNat else 0) =
      ∑ k : Fin g, if k < j₀ then
        gateWeight p j₀ k * (prefixValues p fixed η slope d t k).toNat else 0 := by
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with hk
    · have hk' : k.val < d := hj₀ ▸ hk
      simp [prefixValues, hk']
    · rfl
  rw [hsum]

/-- Deciding a weaker proposition gives a larger bit. -/
private theorem toNat_decide_le {P Q : Prop} [Decidable P] [Decidable Q] (h : P → Q) :
    (decide P).toNat ≤ (decide Q).toNat := by
  by_cases hP : P <;> simp [hP, h]

private theorem piecesAtMost_prefixValues (p : Program signature n g) (fixed : Finset (Fin g))
    (η : Fin g → Bool) (slope : Fin g → ℝ) (d : ℕ) (hd : d ≤ g) :
    PiecesAtMost (prefixValues p fixed η slope d) (2 ^ activeCount fixed slope d) := by
  induction d with
  | zero =>
    exact ⟨fun _ => 0, monotone_const, fun _ => by positivity,
      fun _ _ _ => funext fun _ => by simp [prefixValues]⟩
  | succ d ih =>
    obtain ⟨π, mono, lt, fac⟩ := ih (Nat.le_of_succ_le hd)
    let j₀ : Fin g := ⟨d, hd⟩
    have hsucc (t : ℝ) : prefixValues p fixed η slope (d + 1) t =
        Function.update (prefixValues p fixed η slope d t) j₀
          (evalFrom p fixed η (fun m => slope m * t) j₀) :=
      ite_val_lt_succ_eq_update _ j₀
    have hnext := evalFrom_next p fixed η slope (d := d) j₀ rfl
    rw [activeCount_succ fixed slope (d := d) j₀ rfl]
    by_cases hact : j₀ ∉ fixed ∧ slope j₀ ≠ 0
    · rw [ite_eq_left hact]
      let val : ℝ → Bool := fun t => evalFrom p fixed η (fun k => slope k * t) j₀
      let b : ℝ → ℕ := fun t => (if 0 < slope j₀ then val t else !val t).toNat
      have hb1 (t : ℝ) : b t ≤ 1 := Bool.toNat_le _
      have hbmono (t t' : ℝ) (htt' : t ≤ t') (e : π t = π t') : b t ≤ b t' := by
        simp only [b, val, hnext, ite_eq_right hact.1, fac t t' e]
        split_ifs with hpos
        · have := mul_le_mul_of_nonneg_left htt' hpos.le
          exact toNat_decide_le fun h => by linarith
        · have := mul_le_mul_of_nonpos_left htt' (not_lt.mp hpos)
          simp only [← decide_not]
          exact toNat_decide_le fun h h' => h (by linarith)
      refine ⟨fun t => 2 * π t + b t, fun t t' htt' => ?_, fun t => ?_, fun t t' e => ?_⟩
      · dsimp only
        have := hb1 t
        rcases (mono htt').lt_or_eq with h | h
        · omega
        · have := hbmono t t' htt' h
          omega
      · dsimp only
        have := lt t
        have := hb1 t
        rw [pow_succ]
        omega
      · dsimp only at e
        have h1 := hb1 t
        have h2 := hb1 t'
        have hπ : π t = π t' := by omega
        have hbb : b t = b t' := by omega
        have hgg : val t = val t' := by
          by_cases hpos : 0 < slope j₀ <;>
            cases ht : val t <;> cases ht' : val t' <;> simp [b, hpos, ht, ht'] at hbb ⊢
        rw [hsucc t, hsucc t', fac t t' hπ]
        exact congrArg _ hgg
    · rw [ite_eq_right hact, add_zero]
      refine ⟨π, mono, lt, fun t t' e => ?_⟩
      rw [hsucc t, hsucc t', fac t t' e, hnext t, hnext t', fac t t' e]
      by_cases hfix : j₀ ∈ fixed
      · simp [hfix]
      · simp [hfix, show slope j₀ = 0 by tauto]

open scoped Classical in
/-- **Lemma 2 (pieces of a run).** If every gate outside `fixed` receives the input contribution
`slope gate * t`, and the gates in `fixed` are set by `η`, the gate values have at most `2 ^ r`
pieces as functions of `t`, where `r` counts the gates outside `fixed` with a nonzero slope. -/
theorem piecesAtMost_evalFrom (p : Program signature n g) (fixed : Finset (Fin g))
    (η : Fin g → Bool) (slope : Fin g → ℝ) :
    PiecesAtMost (fun t => evalFrom p fixed η (fun gate => slope gate * t))
      (2 ^ (Finset.univ.filter fun gate => gate ∉ fixed ∧ slope gate ≠ 0).card) := by
  have h := piecesAtMost_prefixValues p fixed η slope g le_rfl
  have heq : prefixValues p fixed η slope g =
      fun t => evalFrom p fixed η (fun gate => slope gate * t) := by
    funext t gate
    simp [prefixValues]
  have hcount : activeCount fixed slope g =
      (Finset.univ.filter fun gate => gate ∉ fixed ∧ slope gate ≠ 0).card := by
    unfold activeCount
    congr 1
    ext gate
    simp
  rw [heq, hcount] at h
  exact h

open scoped Classical in
/-- **Lemma 2, change form.** The same run of gates changes at most `2 ^ r - 1` times. -/
theorem changesAtMost_evalFrom (p : Program signature n g) (fixed : Finset (Fin g))
    (η : Fin g → Bool) (slope : Fin g → ℝ) :
    ChangesAtMost (fun t => evalFrom p fixed η (fun gate => slope gate * t))
      (2 ^ (Finset.univ.filter fun gate => gate ∉ fixed ∧ slope gate ≠ 0).card - 1) :=
  (piecesAtMost_evalFrom p fixed η slope).changesAtMost

/-! ### Direction runs and block decompositions -/

/-- A split of the gates into `B` consecutive runs, numbered by the monotone map `run`, such
that every gate of run `i` reads the inputs along the direction `dir i`: its input weight
vector is a real multiple of `dir i`. A gate that reads no input fits every direction. -/
structure DirectionRuns (p : Program signature n g) (B : ℕ) where
  /-- The run of each gate. -/
  run : Fin g → ℕ
  /-- Runs are consecutive in the gate order. -/
  monotone : Monotone run
  /-- There are at most `B` runs. -/
  run_lt : ∀ gate, run gate < B
  /-- The direction of each run. -/
  dir : ℕ → Fin n → ℝ
  /-- Every gate reads the inputs along the direction of its run. -/
  along : ∀ gate, ∃ c : ℝ, inputWeight p gate = c • dir (run gate)

open scoped Classical in
/-- The number of input-reading gates in run `i`. -/
noncomputable def DirectionRuns.size {p : Program signature n g} {B : ℕ}
    (R : DirectionRuns p B) (i : ℕ) : ℕ :=
  ((inputGates p).filter fun gate => R.run gate = i).card

/-- The sizes `R.size i` of the runs partition the input-reading gates of `p`. -/
theorem DirectionRuns.sum_size {p : Program signature n g} {B : ℕ} (R : DirectionRuns p B) :
    ∑ i ∈ Finset.range B, R.size i = (inputGates p).card := by
  classical
  unfold DirectionRuns.size
  exact (Finset.card_eq_sum_card_fiberwise
    (fun gate _ => Finset.mem_range.mpr (R.run_lt gate))).symm

/-- The split of the gates into single-gate runs, each along its own input weight vector. -/
def gateRuns (p : Program signature n g) : DirectionRuns p g where
  run gate := gate.val
  monotone := fun _ _ h => h
  run_lt gate := gate.isLt
  dir i := if h : i < g then inputWeight p ⟨i, h⟩ else 0
  along gate := ⟨1, by simp⟩

/-- The single run of a program whose input weight vectors are all multiples of `w`. -/
def singleRun (p : Program signature n g) (w : Fin n → ℝ)
    (along : ∀ gate, ∃ c : ℝ, inputWeight p gate = c • w) : DirectionRuns p 1 where
  run _ := 0
  monotone := monotone_const
  run_lt _ := Nat.one_pos
  dir _ := w
  along := along

/-- The slope of a gate of run `i` along the direction of the run, and zero elsewhere. -/
private noncomputable def DirectionRuns.slope {p : Program signature n g} {B : ℕ}
    (R : DirectionRuns p B) (i : ℕ) (gate : Fin g) : ℝ :=
  open scoped Classical in
  if R.run gate = i ∧ gate ∈ inputGates p then (R.along gate).choose else 0

private theorem DirectionRuns.weightedSum_eq {p : Program signature n g} {B : ℕ}
    (R : DirectionRuns p B) {i : ℕ} {gate : Fin g} (hgate : R.run gate = i) (x : Fin n → Bool) :
    (∑ input, inputWeight p gate input * (x input).toNat) =
      R.slope i gate * ∑ input, R.dir i input * (x input).toNat := by
  classical
  by_cases hm : gate ∈ inputGates p
  · subst hgate
    have hspec := fun input => congrFun (R.along gate).choose_spec input
    simp only [Pi.smul_apply, smul_eq_mul] at hspec
    simp only [DirectionRuns.slope, hm, and_self, ite_true, Finset.mul_sum]
    refine Finset.sum_congr rfl fun input _ => ?_
    rw [hspec input, mul_assoc]
  · simp [DirectionRuns.slope, hm, inputWeight_eq_zero_of_not_mem p hm]

private theorem DirectionRuns.toBlockDecomposition_step (p : Program signature n g) {B : ℕ}
    (R : DirectionRuns p B) (i : ℕ) :
    BlockKind.Step (.oneDim (2 ^ R.size i - 1))
      (fun x gate => if R.run gate < i then p.eval interpretation x gate else false)
      (fun x gate => if R.run gate < i + 1 then p.eval interpretation x gate else false) := by
  classical
  let fixed : Finset (Fin g) := Finset.univ.filter fun gate => R.run gate < i
  refine ⟨R.dir i, fun η t gate => if R.run gate < i + 1 then
    evalFrom p fixed η (fun k => R.slope i k * t) gate else false, ?_, ?_⟩
  · intro η
    have hp := (piecesAtMost_evalFrom p fixed η (R.slope i)).comp
      (fun v gate => if R.run gate < i + 1 then v gate else false)
    have hcount : (Finset.univ.filter fun gate => gate ∉ fixed ∧ R.slope i gate ≠ 0).card ≤
        R.size i := by
      unfold DirectionRuns.size
      apply Finset.card_le_card
      intro gate hgate
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hgate ⊢
      have hc : R.run gate = i ∧ gate ∈ inputGates p := by
        by_contra hc
        exact hgate.2 (ite_eq_right hc)
      exact ⟨hc.2, hc.1⟩
    exact (hp.mono (Nat.pow_le_pow_right Nat.two_pos hcount)).changesAtMost
  · intro x
    funext gate
    by_cases hgate : R.run gate < i + 1
    · simp only [hgate, ite_true]
      symm
      apply evalFrom_eq_eval
      · intro prior _ hpf
        simp only [fixed, Finset.mem_filter, Finset.mem_univ, true_and] at hpf
        simp [hpf]
      · intro prior hle hpf
        simp only [fixed, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hpf
        have hrun : R.run prior = i := by
          have := R.monotone hle
          omega
        exact (R.weightedSum_eq hrun x).symm
    · simp [hgate]

/-- The block decomposition of a program along a split into direction runs: the history after
`i` blocks holds the values of the gates of the first `i` runs, and the output applies `readout`
to the complete gate valuation. -/
noncomputable def DirectionRuns.toBlockDecomposition (p : Program signature n g)
    (readout : (Fin g → Bool) → Bool) {B : ℕ} (R : DirectionRuns p B) :
    BlockDecomposition (fun x => readout (p.eval interpretation x)) (Fin g → Bool) where
  length := B
  kind i := .oneDim (2 ^ R.size i - 1)
  history i x := fun gate => if R.run gate < i then p.eval interpretation x gate else false
  output := readout
  history_zero x y := by
    funext gate
    simp
  step i _ := by exact R.toBlockDecomposition_step p i
  output_history x := by
    congr 1
    funext gate
    simp [R.run_lt gate]

/-! ### Capacity and logarithmic corollaries (C1, C2, C3, C2′) -/

private theorem two_pow_succ_le (r : ℕ) : 2 ^ (r + 1) ≤ 4 ^ r + 1 := by
  induction r with
  | zero => norm_num
  | succ r ih =>
    have h4 : 1 ≤ 4 ^ r := Nat.one_le_pow _ _ (by norm_num)
    rw [pow_succ 2 (r + 1), pow_succ 4 r]
    omega

private theorem cost_oneDim_le_four_pow (r : ℕ) : (BlockKind.oneDim (2 ^ r - 1)).cost ≤ 4 ^ r := by
  rcases r with _ | r
  · simp [BlockKind.cost]
  · have h1 : 1 < 2 ^ (r + 1) := Nat.one_lt_two_pow (by omega)
    have h2 : 2 ^ (r + 1) - 1 ≠ 0 := by omega
    have h3 := two_pow_succ_le r
    simp only [BlockKind.cost, h2, ite_false]
    rw [pow_succ 4 r]
    omega

private theorem cost_oneDim_le_four_mul (r : ℕ) :
    (BlockKind.oneDim (2 ^ r - 1)).cost ≤ 4 * 2 ^ r := by
  have := Nat.one_le_two_pow (n := r)
  simp only [BlockKind.cost]
  split_ifs <;> omega

/-- The product of the one-dimensional block costs over all runs is at most
`4 ^ (inputGates p).card`. -/
theorem DirectionRuns.prod_cost_le_four_pow {p : Program signature n g} {B : ℕ}
    (R : DirectionRuns p B) :
    ∏ i ∈ Finset.range B, (BlockKind.oneDim (2 ^ R.size i - 1)).cost ≤
      4 ^ (inputGates p).card := by
  calc ∏ i ∈ Finset.range B, (BlockKind.oneDim (2 ^ R.size i - 1)).cost
      ≤ ∏ i ∈ Finset.range B, 4 ^ R.size i :=
        Finset.prod_le_prod fun i _ => cost_oneDim_le_four_pow _
    _ = 4 ^ (inputGates p).card := by rw [Finset.prod_pow_eq_pow_sum, R.sum_size]

private theorem DirectionRuns.prod_cost_le_four_pow_mul {p : Program signature n g} {B : ℕ}
    (R : DirectionRuns p B) :
    ∏ i ∈ Finset.range B, (BlockKind.oneDim (2 ^ R.size i - 1)).cost ≤
      4 ^ B * 2 ^ (inputGates p).card := by
  calc ∏ i ∈ Finset.range B, (BlockKind.oneDim (2 ^ R.size i - 1)).cost
      ≤ ∏ i ∈ Finset.range B, 4 * 2 ^ R.size i :=
        Finset.prod_le_prod fun i _ => cost_oneDim_le_four_mul _
    _ = 4 ^ B * 2 ^ (inputGates p).card := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
        Finset.prod_pow_eq_pow_sum, R.sum_size]

/-- Binary logarithms of a capacity bound with `K ≤ 2 ^ k` and `X ≤ 2 ^ e`. -/
private theorem lt_of_two_pow_lt_mul {n k K X e : ℕ} (hK : K ≤ 2 ^ k) (hX : X ≤ 2 ^ e)
    (h : 2 ^ n < 4 * K ^ 2 * X) : n < 2 * k + 2 + e := by
  have hle : 4 * K ^ 2 * X ≤ 2 ^ (2 * k + 2 + e) := by
    calc 4 * K ^ 2 * X ≤ 4 * (2 ^ k) ^ 2 * 2 ^ e := by gcongr
      _ = 2 ^ (2 * k + 2 + e) := by
          rw [pow_add, pow_add, ← pow_mul, mul_comm k 2]
          ring
  exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp (h.trans_le hle)

/-- **C1, logarithmic form.** With `K ≤ 2 ^ k`, every threshold program computing `f` has
`n < 2 * k + 2 + 2 * |inputGates p|`. -/
theorem lt_two_mul_add_two_mul_inputGates (p : Program signature n g)
    (readout : (Fin g → Bool) → Bool) {f : Cslib.BooleanFunction n} {K k : ℕ}
    (hK : K ≤ 2 ^ k) (hreadout : ∀ x, readout (p.eval interpretation x) = f x)
    (hf : ∀ b : Bool, Frontier.RectangleFree {x | f x = b} K) :
    n < 2 * k + 2 + 2 * (inputGates p).card :=
  lt_of_two_pow_lt_mul hK (by rw [pow_mul]; norm_num)
    (two_pow_lt_mul_four_pow_inputGates p readout hreadout hf)

/-- The logarithmic C1 bound for a single-output circuit whose output selects a gate. -/
theorem circuit_lt_two_mul_add_two_mul_inputGates (c : Circuit signature n 1)
    (houtput : ∃ gate, c.outputs 0 = .gate gate) {f : Cslib.BooleanFunction n} {K k : ℕ}
    (hK : K ≤ 2 ^ k) (hcomputes : ∀ x, c.eval interpretation x 0 = f x)
    (hf : ∀ b : Bool, Frontier.RectangleFree {x | f x = b} K) :
    n < 2 * k + 2 + 2 * (inputGates c.program).card :=
  lt_of_two_pow_lt_mul hK (by rw [pow_mul]; norm_num)
    (circuit_two_pow_lt_mul_four_pow_inputGates c houtput hcomputes hf)

/-- **C3: direction runs.** If the gates of a threshold program computing `f` split into `B`
consecutive runs along single directions, then `2 ^ n < 4 * K ^ 2 * 4 ^ B * 2 ^ |inputGates p|`. -/
theorem two_pow_lt_of_runs (p : Program signature n g)
    (readout : (Fin g → Bool) → Bool) {B : ℕ} (R : DirectionRuns p B)
    {f : Cslib.BooleanFunction n} {K : ℕ}
    (hreadout : ∀ x, readout (p.eval interpretation x) = f x)
    (hf : ∀ b : Bool, Frontier.RectangleFree {x | f x = b} K) :
    2 ^ n < 4 * K ^ 2 * 4 ^ B * 2 ^ (inputGates p).card := by
  have h : 2 ^ n < 4 * K ^ 2 * (4 ^ B * 2 ^ (inputGates p).card) :=
    ((R.toBlockDecomposition p readout).two_pow_lt_mul_cost
      fun b => by simpa only [hreadout] using hf b).trans_le
      (Nat.mul_le_mul_left _ R.prod_cost_le_four_pow_mul)
  exact h.trans_eq (by ring)

/-- **C3, logarithmic form.** With `K ≤ 2 ^ k` and `B` direction runs,
`n < 2 * k + 2 + 2 * B + |inputGates p|`. -/
theorem lt_of_runs (p : Program signature n g)
    (readout : (Fin g → Bool) → Bool) {B : ℕ} (R : DirectionRuns p B)
    {f : Cslib.BooleanFunction n} {K k : ℕ} (hK : K ≤ 2 ^ k)
    (hreadout : ∀ x, readout (p.eval interpretation x) = f x)
    (hf : ∀ b : Bool, Frontier.RectangleFree {x | f x = b} K) :
    n < 2 * k + 2 + 2 * B + (inputGates p).card := by
  have h := two_pow_lt_of_runs p readout R hreadout hf
  have := lt_of_two_pow_lt_mul (n := n) (X := 4 ^ B * 2 ^ (inputGates p).card)
    (e := 2 * B + (inputGates p).card) hK (by rw [pow_add, pow_mul]; norm_num)
    (h.trans_eq (by ring))
  omega

/-- The C3 direction-run bound for a single-output circuit whose output selects a gate. -/
theorem circuit_two_pow_lt_of_runs (c : Circuit signature n 1)
    (houtput : ∃ gate, c.outputs 0 = .gate gate) {B : ℕ} (R : DirectionRuns c.program B)
    {f : Cslib.BooleanFunction n} {K : ℕ}
    (hcomputes : ∀ x, c.eval interpretation x 0 = f x)
    (hf : ∀ b : Bool, Frontier.RectangleFree {x | f x = b} K) :
    2 ^ n < 4 * K ^ 2 * 4 ^ B * 2 ^ (inputGates c.program).card := by
  obtain ⟨gate, hgate⟩ := houtput
  apply two_pow_lt_of_runs c.program (fun z => z gate) R ?_ hf
  simpa only [Circuit.eval_of_output_eq_gate hgate] using hcomputes

/-- The logarithmic C3 direction-run bound for a single-output circuit whose output selects a
gate. -/
theorem circuit_lt_of_runs (c : Circuit signature n 1)
    (houtput : ∃ gate, c.outputs 0 = .gate gate) {B : ℕ} (R : DirectionRuns c.program B)
    {f : Cslib.BooleanFunction n} {K k : ℕ} (hK : K ≤ 2 ^ k)
    (hcomputes : ∀ x, c.eval interpretation x 0 = f x)
    (hf : ∀ b : Bool, Frontier.RectangleFree {x | f x = b} K) :
    n < 2 * k + 2 + 2 * B + (inputGates c.program).card := by
  obtain ⟨gate, hgate⟩ := houtput
  apply lt_of_runs c.program (fun z => z gate) R hK ?_ hf
  simpa only [Circuit.eval_of_output_eq_gate hgate] using hcomputes

/-- **C2: one direction.** If every input weight vector of a threshold program computing `f` is a
real multiple of one vector `w`, then `2 ^ n < 16 * K ^ 2 * 2 ^ |inputGates p|`. -/
theorem two_pow_lt_of_direction (p : Program signature n g)
    (readout : (Fin g → Bool) → Bool) (w : Fin n → ℝ)
    (along : ∀ gate, ∃ c : ℝ, inputWeight p gate = c • w)
    {f : Cslib.BooleanFunction n} {K : ℕ}
    (hreadout : ∀ x, readout (p.eval interpretation x) = f x)
    (hf : ∀ b : Bool, Frontier.RectangleFree {x | f x = b} K) :
    2 ^ n < 16 * K ^ 2 * 2 ^ (inputGates p).card :=
  (two_pow_lt_of_runs p readout (singleRun p w along) hreadout hf).trans_eq (by ring)

/-- **C2, logarithmic form.** With `K ≤ 2 ^ k`, a threshold program computing `f` whose input
weight vectors are all multiples of one vector has `n < 2 * k + 4 + |inputGates p|`. -/
theorem lt_of_direction (p : Program signature n g)
    (readout : (Fin g → Bool) → Bool) (w : Fin n → ℝ)
    (along : ∀ gate, ∃ c : ℝ, inputWeight p gate = c • w)
    {f : Cslib.BooleanFunction n} {K k : ℕ} (hK : K ≤ 2 ^ k)
    (hreadout : ∀ x, readout (p.eval interpretation x) = f x)
    (hf : ∀ b : Bool, Frontier.RectangleFree {x | f x = b} K) :
    n < 2 * k + 4 + (inputGates p).card := by
  have := lt_of_runs p readout (singleRun p w along) hK hreadout hf
  omega

/-- The C2 single-direction bound for a single-output circuit whose output selects a gate. -/
theorem circuit_two_pow_lt_of_direction (c : Circuit signature n 1)
    (houtput : ∃ gate, c.outputs 0 = .gate gate) (w : Fin n → ℝ)
    (along : ∀ gate, ∃ a : ℝ, inputWeight c.program gate = a • w)
    {f : Cslib.BooleanFunction n} {K : ℕ}
    (hcomputes : ∀ x, c.eval interpretation x 0 = f x)
    (hf : ∀ b : Bool, Frontier.RectangleFree {x | f x = b} K) :
    2 ^ n < 16 * K ^ 2 * 2 ^ (inputGates c.program).card := by
  obtain ⟨gate, hgate⟩ := houtput
  apply two_pow_lt_of_direction c.program (fun z => z gate) w along ?_ hf
  simpa only [Circuit.eval_of_output_eq_gate hgate] using hcomputes

/-- The logarithmic C2 single-direction bound for a single-output circuit whose output selects a
gate. -/
theorem circuit_lt_of_direction (c : Circuit signature n 1)
    (houtput : ∃ gate, c.outputs 0 = .gate gate) (w : Fin n → ℝ)
    (along : ∀ gate, ∃ a : ℝ, inputWeight c.program gate = a • w)
    {f : Cslib.BooleanFunction n} {K k : ℕ} (hK : K ≤ 2 ^ k)
    (hcomputes : ∀ x, c.eval interpretation x 0 = f x)
    (hf : ∀ b : Bool, Frontier.RectangleFree {x | f x = b} K) :
    n < 2 * k + 4 + (inputGates c.program).card := by
  obtain ⟨gate, hgate⟩ := houtput
  apply lt_of_direction c.program (fun z => z gate) w along hK ?_ hf
  simpa only [Circuit.eval_of_output_eq_gate hgate] using hcomputes

/-- The one-block decomposition of a multilevel threshold function `F (∑ i, w i * (x i).toNat)`. -/
def multilevelDecomposition {f : Cslib.BooleanFunction n} (w : Fin n → ℝ) (F : ℝ → Bool) {T : ℕ}
    (hF : ChangesAtMost F T) (hfF : ∀ x, f x = F (∑ i, w i * (x i).toNat)) :
    BlockDecomposition f Bool where
  length := 1
  kind _ := .oneDim T
  history i x := if i = 0 then false else F (∑ j, w j * (x j).toNat)
  output := id
  history_zero _ _ := rfl
  step _ _ := ⟨w, fun _ t => F t, fun _ => hF, fun x => by simp⟩
  output_history x := by simp [hfF x]

/-- **C2′: multilevel threshold representations.** If `f x = F (∑ i, w i * (x i).toNat)` for a
function `F` changing at most `T` times, then `2 ^ n < 4 * K ^ 2 * max 1 (4 * T)`. -/
theorem two_pow_lt_of_multilevel {f : Cslib.BooleanFunction n} {K : ℕ}
    (w : Fin n → ℝ) (F : ℝ → Bool) {T : ℕ} (hF : ChangesAtMost F T)
    (hfF : ∀ x, f x = F (∑ i, w i * (x i).toNat))
    (hf : ∀ b : Bool, Frontier.RectangleFree {x | f x = b} K) :
    2 ^ n < 4 * K ^ 2 * max 1 (4 * T) := by
  have h := (multilevelDecomposition w F hF hfF).two_pow_lt_mul_cost hf
  simpa [BlockDecomposition.cost, multilevelDecomposition, cost_oneDim_eq_max] using h

/-- **C2′, logarithmic form.** With `K ≤ 2 ^ k` and `2 * k + 4 ≤ n`, a multilevel threshold
representation `f x = F (∑ i, w i * (x i).toNat)` needs more than `2 ^ (n - (2 * k + 4))`
transitions. -/
theorem two_pow_sub_lt_of_multilevel {f : Cslib.BooleanFunction n} {K k : ℕ}
    (hK : K ≤ 2 ^ k) (w : Fin n → ℝ) (F : ℝ → Bool) {T : ℕ} (hF : ChangesAtMost F T)
    (hfF : ∀ x, f x = F (∑ i, w i * (x i).toNat))
    (hf : ∀ b : Bool, Frontier.RectangleFree {x | f x = b} K) (hn : 2 * k + 4 ≤ n) :
    2 ^ (n - (2 * k + 4)) < T := by
  have h := two_pow_lt_of_multilevel w F hF hfF hf
  by_contra hT
  push Not at hT
  have hX : max 1 (4 * T) ≤ 2 ^ (n - (2 * k + 2)) := by
    have h1 : 1 ≤ 2 ^ (n - (2 * k + 2)) := Nat.one_le_two_pow
    have h2 : 4 * T ≤ 2 ^ (n - (2 * k + 2)) := by
      have : 2 ^ (n - (2 * k + 2)) = 4 * 2 ^ (n - (2 * k + 4)) := by
        rw [show n - (2 * k + 2) = (n - (2 * k + 4)) + 2 by omega, pow_add]
        ring
      omega
    exact max_le h1 h2
  have := lt_of_two_pow_lt_mul hK hX h
  omega

end Cslib.Circuits.Boolean.WeightedThreshold

end

/-! ## Gates with arbitrary scalar activations and mixed capacity costs -/

@[expose] public section

namespace Cslib.Circuits.Boolean.WeightedThreshold

open Finset

variable {n g : ℕ}

/-- A real-weight linear-combination operation with an arbitrary scalar activation. -/
structure ActivationOp where
  /-- The number of argument slots. -/
  arity : ℕ
  /-- The coefficient of each argument slot. -/
  weight : Fin arity → ℝ
  /-- The scalar activation applied to the weighted sum. -/
  activate : ℝ → Bool

/-- The signature of real-weight gates with arbitrary scalar activations. -/
abbrev activationSignature : Signature := ⟨ActivationOp, ActivationOp.arity⟩

/-- A gate applies its scalar activation to its weighted sum. -/
def activationInterpretation : Interpretation activationSignature Bool :=
  fun op x => op.activate (∑ a, op.weight a * (x a).toNat)

/-- A threshold gate is the activation `t ↦ decide (threshold ≤ t)`. -/
noncomputable def ofWeightedThresholdOp (op : Op) : ActivationOp :=
  ⟨op.arity, op.weight, fun t => decide (op.threshold ≤ t)⟩

/-- The weighted threshold basis embeds gate for gate into the activation basis. -/
noncomputable def ofWeightedThreshold : signature.Hom activationSignature :=
  ⟨ofWeightedThresholdOp, fun _ => rfl⟩

/-- Embedding a weighted threshold gate into the activation basis preserves its semantics. -/
instance preserves_ofWeightedThreshold :
    ofWeightedThreshold.Preserves interpretation activationInterpretation :=
  ⟨fun _ _ => rfl⟩

/-- The gates of an activation program with a nonzero aggregated direct-input coefficient. -/
noncomputable def activationInputGates (p : Program activationSignature n g) : Finset (Fin g) :=
  univ.filter fun gate => ∃ i, wireWeight (p.lines gate) ActivationOp.weight (.input i) ≠ 0

/-- Revealing the gate evaluation of an activation program one gate at a time gives a scalar
block decomposition with per-gate change bounds `T`. -/
noncomputable abbrev activationBlockDecomposition (p : Program activationSignature n g)
    (readout : (Fin g → Bool) → Bool) (T : Fin g → ℕ)
    (hT : ∀ j ∈ activationInputGates p, ChangesAtMost (p.lines j).op.activate (T j)) :
    BlockDecomposition
      (fun x => readout (p.eval activationInterpretation x)) (Fin g → Bool) :=
  weightedBlockDecomposition p ActivationOp.weight ActivationOp.activate readout
    (activationInputGates p) T
    (fun _ hj i => by
      classical
      by_contra hi
      exact hj (mem_filter.mpr ⟨mem_univ _, i, hi⟩))
    hT

/-- Each input-reading gate `j` costs `max 1 (4 * T j)`, and every other gate costs `1`. -/
theorem cost_activationBlockDecomposition (p : Program activationSignature n g)
    (readout : (Fin g → Bool) → Bool) (T : Fin g → ℕ)
    (hT : ∀ j ∈ activationInputGates p, ChangesAtMost (p.lines j).op.activate (T j)) :
    (activationBlockDecomposition p readout T hT).cost =
      ∏ j ∈ activationInputGates p, max 1 (4 * T j) :=
  cost_weightedBlockDecomposition ..

/-- **C4: mixed activation gate costs.** If an activation program computes `f` through a Boolean
readout of its gate values, and each input-reading gate `j` has activation changing at most `T j`
times, then `2 ^ n < 4 * K ^ 2 * ∏ j ∈ activationInputGates p, max 1 (4 * T j)`. -/
theorem two_pow_lt_of_activations (p : Program activationSignature n g)
    (readout : (Fin g → Bool) → Bool) {f : Cslib.BooleanFunction n} {K : ℕ}
    (T : Fin g → ℕ)
    (hT : ∀ j ∈ activationInputGates p, ChangesAtMost (p.lines j).op.activate (T j))
    (hreadout : ∀ x, readout (p.eval activationInterpretation x) = f x)
    (hf : ∀ b : Bool, Frontier.RectangleFree {x | f x = b} K) :
    2 ^ n < 4 * K ^ 2 * ∏ j ∈ activationInputGates p, max 1 (4 * T j) := by
  simpa only [cost_activationBlockDecomposition] using
    (activationBlockDecomposition p readout T hT).two_pow_lt_mul_cost
      fun b => by simpa only [hreadout] using hf b

/-- The C4 mixed-activation bound for a single-output circuit whose output selects a gate. -/
theorem circuit_two_pow_lt_of_activations (c : Circuit activationSignature n 1)
    (houtput : ∃ gate, c.outputs 0 = .gate gate) {f : Cslib.BooleanFunction n} {K : ℕ}
    (T : Fin c.size → ℕ)
    (hT : ∀ j ∈ activationInputGates c.program,
      ChangesAtMost (c.program.lines j).op.activate (T j))
    (hcomputes : ∀ x, c.eval activationInterpretation x 0 = f x)
    (hf : ∀ b : Bool, Frontier.RectangleFree {x | f x = b} K) :
    2 ^ n < 4 * K ^ 2 * ∏ j ∈ activationInputGates c.program, max 1 (4 * T j) := by
  obtain ⟨gate, hgate⟩ := houtput
  exact two_pow_lt_of_activations c.program (fun z => z gate) T hT
    (by simpa only [Circuit.eval_of_output_eq_gate hgate] using hcomputes) hf

end Cslib.Circuits.Boolean.WeightedThreshold

end

/-! ## Median-cut and coordinate-split restrictions -/

@[expose] public section

namespace Cslib.Circuits.Boolean.WeightedThreshold

open Finset

variable {n g : ℕ}

/-! ### Aggregated input support -/

/-- The original inputs with nonzero aggregated coefficient at `gate`. -/
noncomputable def inputSupport (p : Program signature n g) (gate : Fin g) : Finset (Fin n) :=
  univ.filter fun i => inputWeight p gate i ≠ 0

/-- An input `i` belongs to `inputSupport p gate` if and only if `inputWeight p gate i ≠ 0`. -/
@[simp]
theorem mem_inputSupport (p : Program signature n g) (gate : Fin g) (i : Fin n) :
    i ∈ inputSupport p gate ↔ inputWeight p gate i ≠ 0 := by
  classical
  simp [inputSupport]

/-- A gate belongs to `inputGates p` iff its aggregated input support is nonempty. -/
theorem mem_inputGates_iff_inputSupport_nonempty (p : Program signature n g) (gate : Fin g) :
    gate ∈ inputGates p ↔ (inputSupport p gate).Nonempty := by
  simp [Finset.Nonempty]

/-- A gate's aggregated input support is nonempty iff it belongs to `inputGates p`. -/
theorem inputSupport_ne_empty_iff (p : Program signature n g) (gate : Fin g) :
    inputSupport p gate ≠ ∅ ↔ gate ∈ inputGates p := by
  rw [ne_empty_iff_nonempty, mem_inputGates_iff_inputSupport_nonempty]

/-! ### Gluing across a coordinate split -/

/-- Combine partial assignments on `U` and `Uᶜ` into a total input on `Fin n`. -/
def glue (U : Finset (Fin n)) (p : U → Bool) (q : ↥Uᶜ → Bool) : Fin n → Bool :=
  fun i => if h : i ∈ U then p ⟨i, h⟩ else q ⟨i, mem_compl.mpr h⟩

/-- If `f` is monochromatic on the rectangle `glue U '' (P × Q)` and two-sided
`K`-rectangle-free, then `P.card < K` or `Q.card < K`. -/
theorem card_lt_or_card_lt_of_rectangleFree {f : Cslib.BooleanFunction n} {K : ℕ}
    (hf : ∀ b : Bool, Frontier.RectangleFree {x | f x = b} K)
    (U : Finset (Fin n)) (P : Finset (U → Bool)) (Q : Finset (↥Uᶜ → Bool)) (b : Bool)
    (hconst : ∀ p ∈ P, ∀ q ∈ Q, f (glue U p q) = b) :
    P.card < K ∨ Q.card < K := by
  let emb : (↥Uᶜ → Bool) ↪ (↥(↑U : Set (Fin n))ᶜ → Bool) :=
    ⟨fun q i => q ⟨i.val, mem_compl.mpr i.property⟩, fun q₁ q₂ h =>
      funext fun i => congrFun h ⟨i.val, mem_compl.mp i.property⟩⟩
  have hrect : Frontier.rectangle (↑U : Set (Fin n)) (↑P : Set (U → Bool))
      (↑(Q.map emb) : Set (↥(↑U : Set (Fin n))ᶜ → Bool)) ⊆ {x | f x = b} := by
    intro x hx
    have hxP : (↑U : Set (Fin n)).domRestrict x ∈ P := hx.1
    have hxQ : (↑U : Set (Fin n))ᶜ.domRestrict x ∈ Q.map emb := hx.2
    rcases mem_map.mp hxQ with ⟨q, hq, hqeq⟩
    have hglue : glue U ((↑U : Set (Fin n)).domRestrict x) q = x := by
      funext i
      by_cases hi : i ∈ U
      · simp [glue, hi]
      · have hqi : q ⟨i, mem_compl.mpr hi⟩ = x i := congrFun hqeq ⟨i, hi⟩
        simpa [glue, hi] using hqi
    change f x = b
    rw [← hglue]
    exact hconst _ hxP q hq
  have hncard := (hf b).ncard_lt_or _ _ _ hrect
  rwa [Set.ncard_coe_finset, Set.ncard_coe_finset, card_map] at hncard

/-! ### Weighted sums and gluing -/

private theorem weightedSum_glue (U : Finset (Fin n)) (w : Fin n → ℝ)
    (p : U → Bool) (q : ↥Uᶜ → Bool) :
    weightedSum w (glue U p q) =
      weightedSum w (glue U p fun _ => false) +
      weightedSum w (glue U (fun _ => false) q) := by
  simp only [weightedSum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ U <;> simp [glue, hi]

private theorem weightedSum_eq_zero_of_zero (w : Fin n → ℝ) (x : Fin n → Bool)
    (h : ∀ i, w i ≠ 0 → x i = false) :
    weightedSum w x = 0 := by
  refine sum_eq_zero fun i _ => ?_
  by_cases hw : w i = 0
  · simp [hw]
  · simp [h i hw]

/-! ### Medians and halving -/

/-- Every finite set `P` equipped with a real-valued function `f` has a threshold `μ` such that
at least half of `P` satisfies `f x ≤ μ` and at least half satisfies `μ ≤ f x`. -/
theorem exists_median {α : Type*} (P : Finset α) (f : α → ℝ) :
    ∃ μ : ℝ, P.card ≤ 2 * (P.filter fun p => f p ≤ μ).card ∧
      P.card ≤ 2 * (P.filter fun p => μ ≤ f p).card := by
  rcases P.eq_empty_or_nonempty with rfl | hP
  · exact ⟨0, by simp⟩
  · obtain ⟨p, _, hlo, hhi⟩ := P.exists_median hP f
    exact ⟨f p, hlo, hhi⟩

private theorem exists_half {α : Type*} (P : Finset α) (f : α → Bool) :
    ∃ b : Bool, P.card ≤ 2 * (P.filter fun p => f p = b).card := by
  have h := card_filter_add_card_filter_not (s := P) (fun p => f p = true)
  simp only [Bool.not_eq_true] at h
  by_contra! hno
  have := hno true
  have := hno false
  omega

private theorem half_step {a b c : ℕ} (hab : a ≤ b * 2 ^ c) {b' : ℕ} (hb : b ≤ 2 * b') :
    a ≤ b' * 2 ^ (c + 1) := by
  calc
    a ≤ b * 2 ^ c := hab
    _ ≤ (2 * b') * 2 ^ c := Nat.mul_le_mul_right _ hb
    _ = b' * 2 ^ (c + 1) := by ring

/-- Convert a multiplicative power-of-two bound `2 ^ m ≤ card * 2 ^ t` with `t + k ≤ m` and
`K ≤ 2 ^ k` into `K ≤ card`. -/
theorem le_card_of_pow_le {m card t k K : ℕ} (hpow : 2 ^ m ≤ card * 2 ^ t)
    (hm : t + k ≤ m) (hK : K ≤ 2 ^ k) : K ≤ card := by
  have h1 : 2 ^ k * 2 ^ t ≤ card * 2 ^ t := by
    calc
      2 ^ k * 2 ^ t = 2 ^ (t + k) := by rw [← pow_add, add_comm]
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
      _ ≤ card * 2 ^ t := hpow
  exact le_trans hK (Nat.le_of_mul_le_mul_right h1 (by positivity))

/-! ### Initial subcubes with fixed coordinates -/

private theorem exists_initial (S A : Finset (Fin n)) :
    ∃ P : Finset (S → Bool),
      2 ^ (S.card - A.card) ≤ P.card ∧
      ∀ p ∈ P, ∀ i : S, (i : Fin n) ∈ A → p i = false := by
  classical
  let ext : (↥(S \ A) → Bool) → (S → Bool) := fun f i =>
    if h : (i : Fin n) ∈ S \ A then f ⟨i, h⟩ else false
  have hinj : Function.Injective ext := by
    intro f f' hff
    funext i
    have := congrFun hff ⟨i.val, (mem_sdiff.mp i.property).1⟩
    simp only [ext] at this
    rwa [dite_eq_left i.property, dite_eq_left i.property] at this
  refine ⟨univ.image ext, ?_, ?_⟩
  · rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_coe]
    exact Nat.pow_le_pow_right (by omega) (le_card_sdiff A S)
  · intro p hp i hi
    obtain ⟨f, -, rfl⟩ := mem_image.mp hp
    simp [ext, hi]

/-! ### Unified median-cut and coordinate-fixing invariant -/

private noncomputable def touchBelow (prog : Program signature n g)
    (S D : Finset (Fin n)) (m : ℕ) : ℕ :=
  (univ.filter fun j : Fin g => j.val < m ∧ ¬ inputSupport prog j ∩ S ⊆ D).card

private theorem touchBelow_zero (prog : Program signature n g) (S D : Finset (Fin n)) :
    touchBelow prog S D 0 = 0 := by
  classical
  rw [touchBelow, card_eq_zero, filter_eq_empty_iff]
  intro j _
  simp

private theorem touchBelow_top (prog : Program signature n g) (S D : Finset (Fin n)) :
    touchBelow prog S D g =
      (univ.filter fun j : Fin g => ¬ inputSupport prog j ∩ S ⊆ D).card := by
  classical
  unfold touchBelow
  congr 1
  ext j
  simp

private theorem touchBelow_succ (prog : Program signature n g) (S D : Finset (Fin n))
    {m : ℕ} (j₀ : Fin g) (hj₀ : j₀.val = m) :
    touchBelow prog S D (m + 1) =
      touchBelow prog S D m + (if ¬ inputSupport prog j₀ ∩ S ⊆ D then 1 else 0) := by
  classical
  unfold touchBelow
  have hlt (j : Fin g) : j.val < m + 1 ↔ j = j₀ ∨ j.val < m := by
    rw [Nat.lt_succ_iff_lt_or_eq, Fin.ext_iff, hj₀, eq_comm, or_comm]
  by_cases h : ¬ inputSupport prog j₀ ∩ S ⊆ D
  · have hnotmem : j₀ ∉ univ.filter fun j : Fin g => j.val < m ∧ ¬ inputSupport prog j ∩ S ⊆ D := by
      simp only [mem_filter, mem_univ, true_and, hj₀, lt_self_iff_false, false_and,
        not_false_eq_true]
    rw [ite_eq_left h, ← card_insert_of_notMem hnotmem]
    congr 1
    ext j
    rcases eq_or_ne j j₀ with rfl | hj
    · simp only [mem_filter, mem_univ, true_and, mem_insert, hlt, h, true_or, not_false_eq_true]
    · simp only [mem_filter, mem_univ, true_and, mem_insert, hlt, hj, false_or]
  · rw [ite_eq_right h, add_zero]
    congr 1
    ext j
    rcases eq_or_ne j j₀ with rfl | hj
    · simp only [mem_filter, mem_univ, hj₀, lt_self_iff_false, h, and_false]
    · simp only [mem_filter, mem_univ, true_and, hlt, hj, false_or]

private def CutInv (prog : Program signature n g) (U A B : Finset (Fin n)) (m : ℕ) : Prop :=
  ∃ (P : Finset (U → Bool)) (Q : Finset (↥Uᶜ → Bool)) (v : Fin g → Bool),
    (∀ p ∈ P, ∀ i : U, (i : Fin n) ∈ A → p i = false) ∧
    (∀ q ∈ Q, ∀ i : ↥Uᶜ, (i : Fin n) ∈ B → q i = false) ∧
    (∀ p ∈ P, ∀ q ∈ Q, ∀ k : Fin g, k.val < m →
      prog.eval interpretation (glue U p q) k = v k) ∧
    2 ^ (U.card - A.card) ≤ P.card * 2 ^ touchBelow prog U A m ∧
    2 ^ (Uᶜ.card - B.card) ≤ Q.card * 2 ^ touchBelow prog Uᶜ B m

private theorem cutInv_zero (prog : Program signature n g) (U A B : Finset (Fin n)) :
    CutInv prog U A B 0 := by
  obtain ⟨P, hPcard, hPzero⟩ := exists_initial U A
  obtain ⟨Q, hQcard, hQzero⟩ := exists_initial Uᶜ B
  refine ⟨P, Q, fun _ => false, hPzero, hQzero,
    fun _ _ _ _ k hk => absurd hk (Nat.not_lt_zero _),
    by simpa [touchBelow_zero] using hPcard,
    by simpa [touchBelow_zero] using hQcard⟩

private theorem cutInv_succ (prog : Program signature n g) (U A B : Finset (Fin n))
    {m : ℕ} (hm : m < g) (h : CutInv prog U A B m) :
    CutInv prog U A B (m + 1) := by
  classical
  obtain ⟨P, Q, v, hPzero, hQzero, hv, hP, hQ⟩ := h
  set j₀ : Fin g := ⟨m, hm⟩
  set c : ℝ :=
    (∑ k : Fin g, gateWeight prog j₀ k * (v k).toNat) -
      (prog.lines j₀).op.threshold
  set α : (U → Bool) → ℝ :=
    fun p => weightedSum (inputWeight prog j₀) (glue U p fun _ => false)
  set β : (↥Uᶜ → Bool) → ℝ :=
    fun q => weightedSum (inputWeight prog j₀) (glue U (fun _ => false) q)
  have hgate : ∀ p ∈ P, ∀ q ∈ Q,
      prog.eval interpretation (glue U p q) j₀ = decide (0 ≤ α p + β q + c) := by
    intro p hp q hq
    rw [eval_gate_eq_of_forall_lt prog (glue U p q) j₀
      fun k hk => hv p hp q hq k (Fin.lt_def.mp hk)]
    change decide (_ ≤ weightedSum (inputWeight prog j₀) (glue U p q) + _) = _
    rw [weightedSum_glue]
    apply decide_eq_decide.mpr
    dsimp only [α, β, c]
    constructor <;> intro <;> linarith
  have htU := touchBelow_succ prog U A j₀ rfl
  have htV := touchBelow_succ prog Uᶜ B j₀ rfl
  have hext : ∀ (b : Bool) (P' : Finset (U → Bool)) (Q' : Finset (↥Uᶜ → Bool)),
      P' ⊆ P → Q' ⊆ Q →
      (∀ p ∈ P', ∀ q ∈ Q', prog.eval interpretation (glue U p q) j₀ = b) →
      ∀ p ∈ P', ∀ q ∈ Q', ∀ k : Fin g, k.val < m + 1 →
        prog.eval interpretation (glue U p q) k = Function.update v j₀ b k := by
    intro b P' Q' hP' hQ' hb p hp q hq k hk
    by_cases hkj : k = j₀
    · subst hkj
      rw [Function.update_self]
      exact hb p hp q hq
    · rw [Function.update_of_ne hkj]
      have hkm : k.val ≠ m := fun h => hkj (Fin.ext h)
      exact hv p (hP' hp) q (hQ' hq) k (by omega)
  have hαzero : ¬ (¬ inputSupport prog j₀ ∩ U ⊆ A) → ∀ p ∈ P, α p = 0 := by
    intro hU p hp
    rw [not_not] at hU
    refine weightedSum_eq_zero_of_zero _ _ fun i hi => ?_
    by_cases hiU : i ∈ U
    · have hiA : i ∈ A := hU (mem_inter.mpr ⟨(mem_inputSupport prog j₀ i).mpr hi, hiU⟩)
      simpa [glue, hiU] using hPzero p hp ⟨i, hiU⟩ hiA
    · simp [glue, hiU]
  have hβzero : ¬ (¬ inputSupport prog j₀ ∩ Uᶜ ⊆ B) → ∀ q ∈ Q, β q = 0 := by
    intro hV q hq
    rw [not_not] at hV
    refine weightedSum_eq_zero_of_zero _ _ fun i hi => ?_
    by_cases hiU : i ∈ U
    · simp [glue, hiU]
    · have hiUc : i ∈ Uᶜ := mem_compl.mpr hiU
      have hiB : i ∈ B := hV (mem_inter.mpr ⟨(mem_inputSupport prog j₀ i).mpr hi, hiUc⟩)
      simpa [glue, hiU] using hQzero q hq ⟨i, hiUc⟩ hiB
  by_cases hU : ¬ inputSupport prog j₀ ∩ U ⊆ A <;>
    by_cases hV : ¬ inputSupport prog j₀ ∩ Uᶜ ⊆ B
  · rw [ite_eq_left hU] at htU
    rw [ite_eq_left hV] at htV
    obtain ⟨μP, hPlo, hPhi⟩ := exists_median P α
    obtain ⟨μQ, hQlo, hQhi⟩ := exists_median Q β
    by_cases hμ : 0 ≤ μP + μQ + c
    · refine ⟨P.filter fun p => μP ≤ α p, Q.filter fun q => μQ ≤ β q, Function.update v j₀ true,
        fun p hp => hPzero p (mem_filter.mp hp).1,
        fun q hq => hQzero q (mem_filter.mp hq).1,
        hext true _ _ (filter_subset _ _) (filter_subset _ _) fun p hp q hq => ?_,
        by rw [htU]; exact half_step hP hPhi,
        by rw [htV]; exact half_step hQ hQhi⟩
      obtain ⟨hp, hpμ⟩ := mem_filter.mp hp
      obtain ⟨hq, hqμ⟩ := mem_filter.mp hq
      rw [hgate p hp q hq, decide_eq_true_eq]
      linarith
    · refine ⟨P.filter fun p => α p ≤ μP, Q.filter fun q => β q ≤ μQ, Function.update v j₀ false,
        fun p hp => hPzero p (mem_filter.mp hp).1,
        fun q hq => hQzero q (mem_filter.mp hq).1,
        hext false _ _ (filter_subset _ _) (filter_subset _ _) fun p hp q hq => ?_,
        by rw [htU]; exact half_step hP hPlo,
        by rw [htV]; exact half_step hQ hQlo⟩
      obtain ⟨hp, hpμ⟩ := mem_filter.mp hp
      obtain ⟨hq, hqμ⟩ := mem_filter.mp hq
      rw [hgate p hp q hq, decide_eq_false_iff_not]
      intro h0
      exact hμ (by linarith)
  · rw [ite_eq_left hU] at htU
    rw [ite_eq_right hV, add_zero] at htV
    obtain ⟨b, hb⟩ := exists_half P fun p => decide (0 ≤ α p + c)
    refine ⟨P.filter fun p => decide (0 ≤ α p + c) = b, Q, Function.update v j₀ b,
      fun p hp => hPzero p (mem_filter.mp hp).1, hQzero,
      hext b _ Q (filter_subset _ _) subset_rfl fun p hp q hq => ?_,
      by rw [htU]; exact half_step hP hb, by rwa [htV]⟩
    obtain ⟨hp, hpb⟩ := mem_filter.mp hp
    rw [hgate p hp q hq, hβzero hV q hq, add_zero]
    exact hpb
  · rw [ite_eq_right hU, add_zero] at htU
    rw [ite_eq_left hV] at htV
    obtain ⟨b, hb⟩ := exists_half Q fun q => decide (0 ≤ β q + c)
    refine ⟨P, Q.filter fun q => decide (0 ≤ β q + c) = b, Function.update v j₀ b,
      hPzero, fun q hq => hQzero q (mem_filter.mp hq).1,
      hext b P _ subset_rfl (filter_subset _ _) fun p hp q hq => ?_,
      by rwa [htU], by rw [htV]; exact half_step hQ hb⟩
    obtain ⟨hq, hqb⟩ := mem_filter.mp hq
    rw [hgate p hp q hq, hαzero hU p hp, zero_add]
    exact hqb
  · rw [ite_eq_right hU, add_zero] at htU
    rw [ite_eq_right hV, add_zero] at htV
    refine ⟨P, Q, Function.update v j₀ (decide (0 ≤ c)), hPzero, hQzero,
      hext _ P Q subset_rfl subset_rfl fun p hp q hq => ?_,
      by rwa [htU], by rwa [htV]⟩
    rw [hgate p hp q hq, hαzero hU p hp, hβzero hV q hq, zero_add, zero_add]

private theorem cutInv_all (prog : Program signature n g) (U A B : Finset (Fin n)) :
    ∀ m ≤ g, CutInv prog U A B m := by
  intro m hm
  induction m with
  | zero => exact cutInv_zero prog U A B
  | succ m ih => exact cutInv_succ prog U A B (by omega) (ih (by omega))

/-! ### Rectangle extraction and cut bounds -/

/-- **Unified median-cut and coordinate-fixing rectangle extraction.** For any split `U` and
sets `A` and `B` of coordinates, there is a combinatorial rectangle `P × Q` on which the entire
gate-evaluation vector `p.eval interpretation` is constant, with `P` losing at most `|A|`
coordinates initially and one factor of `2` per gate whose support on `U` is not contained in `A`
(and symmetrically for `Q`, `Uᶜ` and `B`). The sets `A` and `B` enter only these size bounds: the
conclusion does not assert that the points of `P` and `Q` are `false` on `A` and `B`. -/
theorem exists_rectangle_of_cut_with_fixed (p : Program signature n g)
    (U A B : Finset (Fin n)) :
    ∃ (P : Finset (U → Bool)) (Q : Finset (↥Uᶜ → Bool)) (v : Fin g → Bool),
      (∀ x ∈ P, ∀ y ∈ Q, p.eval interpretation (glue U x y) = v) ∧
      2 ^ (U.card - A.card) ≤
        P.card * 2 ^ (univ.filter fun j => ¬ inputSupport p j ∩ U ⊆ A).card ∧
      2 ^ (Uᶜ.card - B.card) ≤
        Q.card * 2 ^ (univ.filter fun j => ¬ inputSupport p j ∩ Uᶜ ⊆ B).card := by
  obtain ⟨P, Q, v, _, _, hv, hP, hQ⟩ := cutInv_all p U A B g le_rfl
  rw [touchBelow_top] at hP hQ
  refine ⟨P, Q, v, fun x hx y hy => funext fun k => hv x hx y hy k k.isLt, hP, hQ⟩

/-- **The cut lemma.** For every coordinate split `U`, there is a rectangle `P × Q` on which
`f` is constant, with `2 ^ |U| ≤ |P| · 2 ^ #{j : inputSupport p j ∩ U ≠ ∅}` and symmetrically
for `Uᶜ`. -/
theorem exists_rectangle_of_cut (p : Program signature n g)
    (readout : (Fin g → Bool) → Bool) {f : Cslib.BooleanFunction n}
    (hreadout : ∀ x, readout (p.eval interpretation x) = f x) (U : Finset (Fin n)) :
    ∃ (P : Finset (U → Bool)) (Q : Finset (↥Uᶜ → Bool)) (b : Bool),
      (∀ x ∈ P, ∀ y ∈ Q, f (glue U x y) = b) ∧
      2 ^ U.card ≤ P.card * 2 ^ (univ.filter fun j => (inputSupport p j ∩ U).Nonempty).card ∧
      2 ^ Uᶜ.card ≤ Q.card * 2 ^ (univ.filter fun j => (inputSupport p j ∩ Uᶜ).Nonempty).card := by
  obtain ⟨P, Q, v, hv, hP, hQ⟩ :=
    exists_rectangle_of_cut_with_fixed p U ∅ ∅
  refine ⟨P, Q, readout v, fun x hx y hy => ?_, ?_, ?_⟩
  · rw [← hreadout, hv x hx y hy]
  · simpa [subset_empty] using hP
  · simpa [subset_empty] using hQ

/-- **Coordinate-split rectangle extraction.** When every gate's input support is contained in
`U` or in `Uᶜ`, for any sets `A` and `B` of coordinates there is a monochromatic rectangle
`P × Q` with `P` losing at most `|A|` coordinates initially and one factor of `2` per gate with
support contained in `U` but not in `A` (and symmetrically for `Q`, `Uᶜ` and `B`). The conclusion
does not assert that the points of `P` and `Q` are `false` on `A` and `B`. -/
theorem exists_rectangle_of_split (p : Program signature n g)
    (readout : (Fin g → Bool) → Bool) {f : Cslib.BooleanFunction n}
    (hreadout : ∀ x, readout (p.eval interpretation x) = f x)
    (U A B : Finset (Fin n))
    (hsplit : ∀ j, inputSupport p j ⊆ U ∨ inputSupport p j ⊆ Uᶜ) :
    ∃ (P : Finset (U → Bool)) (Q : Finset (↥Uᶜ → Bool)) (b : Bool),
      (∀ x ∈ P, ∀ y ∈ Q, f (glue U x y) = b) ∧
      2 ^ (U.card - A.card) ≤
        P.card * 2 ^ (univ.filter fun j =>
          inputSupport p j ⊆ U ∧ ¬ inputSupport p j ⊆ A).card ∧
      2 ^ (Uᶜ.card - B.card) ≤
        Q.card * 2 ^ (univ.filter fun j =>
          inputSupport p j ⊆ Uᶜ ∧ ¬ inputSupport p j ⊆ B).card := by
  classical
  obtain ⟨P, Q, v, hv, hP, hQ⟩ := exists_rectangle_of_cut_with_fixed p U A B
  have hfilter (S D : Finset (Fin n))
      (hS : ∀ j, inputSupport p j ⊆ S ∨ Disjoint (inputSupport p j) S) :
      (univ.filter fun j => ¬ inputSupport p j ∩ S ⊆ D) =
        univ.filter fun j => inputSupport p j ⊆ S ∧ ¬ inputSupport p j ⊆ D := by
    ext j
    simp only [mem_filter, mem_univ, true_and]
    rcases hS j with hjS | hdisj
    · rw [inter_eq_left.mpr hjS]
      exact ⟨fun h => ⟨hjS, h⟩, And.right⟩
    · have hemp := disjoint_iff_inter_eq_empty.mp hdisj
      rw [hemp]
      exact ⟨fun h => absurd (empty_subset D) h, fun ⟨hjS, h⟩ =>
        (h ((subset_inter Subset.rfl hjS).trans (hemp.symm ▸ empty_subset D))).elim⟩
  refine ⟨P, Q, readout v, fun x hx y hy => by rw [← hreadout, hv x hx y hy], ?_, ?_⟩
  · rwa [← hfilter U A fun j => (hsplit j).imp_right disjoint_compl_left.mono_left]
  · rwa [← hfilter Uᶜ B fun j => (hsplit j).symm.imp_right disjoint_compl_right.mono_left]

/-- Gates whose input support meets `S` belong to `inputGates p`. -/
theorem card_filter_inter_nonempty_le_card_inputGates (p : Program signature n g)
    (S : Finset (Fin n)) :
    (univ.filter fun j => (inputSupport p j ∩ S).Nonempty).card ≤ (inputGates p).card := by
  classical
  exact card_le_card fun j hj =>
    (mem_inputGates_iff_inputSupport_nonempty p j).mpr ((mem_filter.mp hj).2.mono inter_subset_left)

/-- **The cut theorem.** If `p` computes a two-sided `K`-rectangle-free function `f` through
`readout` with `K ≤ 2 ^ k`, then for every coordinate split `U`, one side has fewer than `k`
more coordinates than gates whose input support meets that side. -/
theorem lt_of_split (p : Program signature n g)
    (readout : (Fin g → Bool) → Bool) {f : Cslib.BooleanFunction n} {K : ℕ}
    (hreadout : ∀ x, readout (p.eval interpretation x) = f x)
    (hf : ∀ b : Bool, Frontier.RectangleFree {x | f x = b} K)
    (U : Finset (Fin n)) {k : ℕ} (hK : K ≤ 2 ^ k) :
    U.card < (univ.filter fun j => (inputSupport p j ∩ U).Nonempty).card + k ∨
    Uᶜ.card < (univ.filter fun j => (inputSupport p j ∩ Uᶜ).Nonempty).card + k := by
  obtain ⟨P, Q, b, hb, hP, hQ⟩ := exists_rectangle_of_cut p readout hreadout U
  by_contra hno
  push Not at hno
  obtain ⟨h1, h2⟩ := hno
  have hPK : K ≤ P.card := le_card_of_pow_le hP h1 hK
  have hQK : K ≤ Q.card := le_card_of_pow_le hQ h2 hK
  rcases card_lt_or_card_lt_of_rectangleFree hf U P Q b hb with h | h <;> omega

/-- The cut theorem for a single-output weighted threshold circuit whose output selects a gate. -/
theorem circuit_lt_of_split (c : Circuit signature n 1)
    (houtput : ∃ gate, c.outputs 0 = .gate gate) {f : Cslib.BooleanFunction n} {K : ℕ}
    (hcomputes : ∀ x, c.eval interpretation x 0 = f x)
    (hf : ∀ b : Bool, Frontier.RectangleFree {x | f x = b} K)
    (U : Finset (Fin n)) {k : ℕ} (hK : K ≤ 2 ^ k) :
    U.card < (univ.filter fun j => (inputSupport c.program j ∩ U).Nonempty).card + k ∨
    Uᶜ.card < (univ.filter fun j => (inputSupport c.program j ∩ Uᶜ).Nonempty).card + k := by
  obtain ⟨gate, hgate⟩ := houtput
  apply lt_of_split c.program (fun z => z gate) ?_ hf U hK
  simpa only [Circuit.eval_of_output_eq_gate hgate] using hcomputes

/-- **The balanced cut bound.** If `p` computes a two-sided `K`-rectangle-free function `f`
through `readout` with `K ≤ 2 ^ k`, then `n ≤ 2 * ((inputGates p).card + k)`. -/
theorem le_two_mul_add (p : Program signature n g)
    (readout : (Fin g → Bool) → Bool) {f : Cslib.BooleanFunction n} {K : ℕ}
    (hreadout : ∀ x, readout (p.eval interpretation x) = f x)
    (hf : ∀ b : Bool, Frontier.RectangleFree {x | f x = b} K)
    {k : ℕ} (hK : K ≤ 2 ^ k) :
    n ≤ 2 * ((inputGates p).card + k) := by
  classical
  let U : Finset (Fin n) :=
    (univ : Finset (Fin (n / 2))).map (Fin.castLEEmb (Nat.div_le_self n 2))
  have hU : U.card = n / 2 := by simp [U]
  have hUc : Uᶜ.card = n - n / 2 := by rw [card_compl, Fintype.card_fin, hU]
  have h1 := card_filter_inter_nonempty_le_card_inputGates p U
  have h2 := card_filter_inter_nonempty_le_card_inputGates p Uᶜ
  rcases lt_of_split p readout hreadout hf U hK with h | h <;> omega

/-- The balanced cut bound for a single-output weighted threshold circuit whose output selects a
gate. -/
theorem circuit_le_two_mul_add (c : Circuit signature n 1)
    (houtput : ∃ gate, c.outputs 0 = .gate gate) {f : Cslib.BooleanFunction n} {K : ℕ}
    (hcomputes : ∀ x, c.eval interpretation x 0 = f x)
    (hf : ∀ b : Bool, Frontier.RectangleFree {x | f x = b} K)
    {k : ℕ} (hK : K ≤ 2 ^ k) :
    n ≤ 2 * ((inputGates c.program).card + k) := by
  obtain ⟨gate, hgate⟩ := houtput
  apply le_two_mul_add c.program (fun z => z gate) ?_ hf hK
  simpa only [Circuit.eval_of_output_eq_gate hgate] using hcomputes

end Cslib.Circuits.Boolean.WeightedThreshold

end

/-! ## Direction-menu capacity bounds -/

@[expose] public section

namespace Cslib.Circuits.Boolean.WeightedThreshold

open Finset

variable {n g d : ℕ}

/-! ### Internal gate support and syntactic bias menus -/

/-- Earlier gates with a nonzero aggregated internal weight into `gate`. -/
noncomputable def gateSupport (p : Program signature n g) (gate : Fin g) : Finset (Fin g) :=
  open scoped Classical in
  univ.filter fun prior => gateWeight p gate prior ≠ 0

/-- A gate `prior` belongs to `gateSupport p gate` if and only if `gateWeight p gate prior ≠ 0`. -/
@[simp]
theorem mem_gateSupport (p : Program signature n g) (gate prior : Fin g) :
    prior ∈ gateSupport p gate ↔ gateWeight p gate prior ≠ 0 := by
  classical
  simp [gateSupport]

/-- Every gate in `gateSupport p gate` precedes `gate` in the topological order. -/
theorem gateSupport_subset_Iio (p : Program signature n g) (gate : Fin g) :
    ∀ prior ∈ gateSupport p gate, prior < gate := by
  intro prior h
  by_contra hle
  exact (mem_gateSupport p gate prior).mp h (gateWeight_eq_zero_of_le p gate prior (not_lt.mp hle))

/-- The syntactic menu of all possible internal gate biases at `gate` over Boolean valuations of
internal gates. -/
noncomputable def biasMenu (p : Program signature n g) (gate : Fin g) : Finset ℝ :=
  open scoped Classical in
  univ.image fun u : Fin g → Bool => ∑ j, gateWeight p gate j * (u j).toNat

/-- The internal gate sum of `gate` under any Boolean valuation `u` belongs to
`biasMenu p gate`. -/
theorem gateBias_mem_biasMenu (p : Program signature n g) (gate : Fin g) (u : Fin g → Bool) :
    (∑ j, gateWeight p gate j * (u j).toNat) ∈ biasMenu p gate := by
  classical
  exact mem_image_of_mem _ (mem_univ u)

/-- The syntactic bias menu `biasMenu p gate` is nonempty. -/
theorem card_biasMenu_pos (p : Program signature n g) (gate : Fin g) :
    0 < (biasMenu p gate).card := by
  classical
  exact card_pos.mpr ⟨_, gateBias_mem_biasMenu p gate (fun _ => false)⟩

/-- If `gate` reads at most `k` earlier gates with nonzero weight, its bias menu has size at most
`2 ^ k`. -/
theorem card_biasMenu_le_two_pow_gateSupport (p : Program signature n g) (gate : Fin g) :
    (biasMenu p gate).card ≤ 2 ^ (gateSupport p gate).card := by
  classical
  have hsub : biasMenu p gate ⊆
      univ.image (fun v : gateSupport p gate → Bool =>
        ∑ j : gateSupport p gate, gateWeight p gate j.val * (v j).toNat) := by
    intro β hβ
    obtain ⟨u, -, rfl⟩ := mem_image.mp hβ
    refine mem_image.mpr ⟨fun j => u j.val, mem_univ _, ?_⟩
    rw [sum_coe_sort (gateSupport p gate) (fun j => gateWeight p gate j * (u j).toNat)]
    refine sum_subset (subset_univ _) fun j _ hj => ?_
    have hj0 : gateWeight p gate j = 0 := not_not.mp ((mem_gateSupport p gate j).not.mp hj)
    simp [hj0]
  calc (biasMenu p gate).card
      ≤ (univ.image (fun v : gateSupport p gate → Bool =>
          ∑ j : gateSupport p gate, gateWeight p gate j.val * (v j).toNat)).card :=
        card_le_card hsub
    _ ≤ (univ : Finset (gateSupport p gate → Bool)).card := card_image_le
    _ = 2 ^ (gateSupport p gate).card := by
      rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]

/-- Integer internal weights `w` bound the bias menu of `gate` by `1 + ∑ j, |w j|`. -/
theorem card_biasMenu_le_one_add_sum_natAbs (p : Program signature n g) (gate : Fin g)
    (w : Fin g → ℤ) (hw : ∀ j, gateWeight p gate j = w j) :
    (biasMenu p gate).card ≤ 1 + ∑ j, (w j).natAbs := by
  classical
  let lo : ℤ := ∑ j, min 0 (w j)
  let hi : ℤ := ∑ j, max 0 (w j)
  have hsub : biasMenu p gate ⊆ (Icc lo hi).image (Int.cast : ℤ → ℝ) := by
    intro β hβ
    obtain ⟨u, -, rfl⟩ := mem_image.mp hβ
    refine mem_image.mpr ⟨∑ j, w j * (u j).toNat, mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
    · refine sum_le_sum fun j _ => ?_
      cases u j <;> simp
    · refine sum_le_sum fun j _ => ?_
      cases u j <;> simp
    · push_cast
      refine sum_congr rfl fun j _ => ?_
      rw [hw j]
  have hdiff : hi - lo = ∑ j, ((w j).natAbs : ℤ) := by
    dsimp [hi, lo]
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    omega
  calc (biasMenu p gate).card
      ≤ ((Icc lo hi).image (Int.cast : ℤ → ℝ)).card := card_le_card hsub
    _ ≤ (Icc lo hi).card := card_image_le
    _ = (hi + 1 - lo).toNat := Int.card_Icc lo hi
    _ = 1 + ∑ j, (w j).natAbs := by
      have : hi + 1 - lo = ((1 + ∑ j, (w j).natAbs : ℕ) : ℤ) := by
        rw [Nat.cast_add, Nat.cast_one, Nat.cast_sum]
        linarith
      rw [this, Int.toNat_natCast]

/-- Integer internal weights of magnitude at most `W` on earlier gates bound `|biasMenu p gate|` by
`1 + gate.val * W`. -/
theorem card_biasMenu_le_one_add_mul (p : Program signature n g) (gate : Fin g) (W : ℕ)
    (w : Fin g → ℤ) (hw : ∀ j, gateWeight p gate j = w j)
    (hW : ∀ j < gate, (w j).natAbs ≤ W) :
    (biasMenu p gate).card ≤ 1 + gate.val * W := by
  let w' : Fin g → ℤ := fun j => if j < gate then w j else 0
  have hw' (j : Fin g) : gateWeight p gate j = w' j := by
    dsimp [w']
    split_ifs with hj
    · exact hw j
    · simpa using gateWeight_eq_zero_of_le p gate j (not_lt.mp hj)
  have h1 := card_biasMenu_le_one_add_sum_natAbs p gate w' hw'
  have h2 : ∑ j, (w' j).natAbs ≤ gate.val * W := by
    calc ∑ j : Fin g, (w' j).natAbs
        = ∑ j : Fin g, if j < gate then (w j).natAbs else 0 := by
          refine sum_congr rfl fun j _ => ?_
          dsimp [w']
          split_ifs <;> simp
      _ = ∑ j ∈ Iio gate, (w j).natAbs := by
          rw [← sum_filter]
          congr 1
          ext j
          simp
      _ ≤ ∑ _j ∈ Iio gate, W := sum_le_sum fun j hj => hW j (mem_Iio.mp hj)
      _ = gate.val * W := by simp
  omega

/-! ### Direction partition and menu sums -/

/-- Input-reading gates assigned to direction `a`. -/
noncomputable def directionGates (p : Program signature n g) (dir : Fin g → Fin d)
    (a : Fin d) : Finset (Fin g) :=
  (inputGates p).filter fun gate => dir gate = a

/-- A gate belongs to `directionGates p dir a` if and only if it is an input-reading gate with
`dir gate = a`. -/
@[simp]
theorem mem_directionGates (p : Program signature n g) (dir : Fin g → Fin d)
    (a : Fin d) (gate : Fin g) :
    gate ∈ directionGates p dir a ↔ gate ∈ inputGates p ∧ dir gate = a :=
  mem_filter

/-- Total syntactic bias-menu size of input-reading gates in direction `a`. -/
noncomputable def directionMenuSum (p : Program signature n g) (dir : Fin g → Fin d)
    (a : Fin d) : ℕ :=
  ∑ gate ∈ directionGates p dir a, (biasMenu p gate).card

/-- The sets `directionGates p dir a` partition `inputGates p` across all directions `a`. -/
theorem sum_card_directionGates (p : Program signature n g) (dir : Fin g → Fin d) :
    ∑ a : Fin d, (directionGates p dir a).card = (inputGates p).card := by
  classical
  unfold directionGates
  exact (card_eq_sum_card_fiberwise fun gate _ => mem_univ (dir gate)).symm

/-- If direction `a` has at least one input-reading gate, then `directionMenuSum p dir a` is
positive. -/
theorem directionMenuSum_pos_of_nonempty (p : Program signature n g) (dir : Fin g → Fin d)
    {a : Fin d} (h : (directionGates p dir a).Nonempty) :
    0 < directionMenuSum p dir a := by
  obtain ⟨gate, hgate⟩ := h
  exact lt_of_lt_of_le (card_biasMenu_pos p gate)
    (single_le_sum (f := fun gate => (biasMenu p gate).card) (fun _ _ => Nat.zero_le _) hgate)

/-! ### Static menu precomputation and block decomposition -/

/-- A linear threshold predicate `decide (θ ≤ c * t + β)` changes at most once along `ℝ`. -/
theorem changesAtMost_linear_threshold (θ c β : ℝ) :
    ChangesAtMost (fun t : ℝ => decide (θ ≤ c * t + β)) 1 := by
  rcases le_or_gt 0 c with hc | hc
  · exact (ChangesAtMost.decide_le θ).comp_monotone ((monotone_id.const_mul hc).add_const β)
  · exact (ChangesAtMost.decide_le θ).comp_antitone
      ((monotone_id.const_mul_of_nonpos hc.le).add_const β)

/-- Type of the precomputed comparison table for direction `a`. -/
abbrev MenuTable (p : Program signature n g) (dir : Fin g → Fin d) (a : Fin d) : Type :=
  (gate : directionGates p dir a) → biasMenu p gate.val → Bool

/-- The precomputed comparison table for direction `a` at directional projection `t = w a · x`. -/
noncomputable def trueMenuTable (p : Program signature n g) (dir : Fin g → Fin d)
    (scale : Fin g → ℝ) (a : Fin d) (t : ℝ) : MenuTable p dir a :=
  fun gate β => decide ((p.lines gate.val).op.threshold ≤ scale gate.val * t + β.val)

/-- As a function of the scalar `t`, the menu table for direction `a` changes at most
`directionMenuSum p dir a` times. -/
theorem changesAtMost_trueMenuTable (p : Program signature n g) (dir : Fin g → Fin d)
    (scale : Fin g → ℝ) (a : Fin d) :
    ChangesAtMost (trueMenuTable p dir scale a) (directionMenuSum p dir a) := by
  classical
  have hgate (gate : directionGates p dir a) :
      ChangesAtMost (fun t : ℝ => fun β : biasMenu p gate.val =>
        decide ((p.lines gate.val).op.threshold ≤ scale gate.val * t + β.val))
        (biasMenu p gate.val).card := by
    have hpi := ChangesAtMost.pi (ι := biasMenu p gate.val) (T := fun _ => 1)
      (fun β =>
        changesAtMost_linear_threshold (p.lines gate.val).op.threshold (scale gate.val) β.val)
    simpa [Fintype.card_coe] using hpi
  have hall := ChangesAtMost.pi (ι := directionGates p dir a)
    (T := fun gate => (biasMenu p gate.val).card) hgate
  have hsum : (∑ gate : directionGates p dir a, (biasMenu p gate.val).card) =
      directionMenuSum p dir a := by
    unfold directionMenuSum
    exact sum_coe_sort (directionGates p dir a) (fun gate => (biasMenu p gate).card)
  rw [← hsum]
  exact hall

/-- Intermediate state of the `(d + g)`-step menu block decomposition at step `i`. -/
noncomputable def menuHistory (p : Program signature n g) (dir : Fin g → Fin d)
    (w : Fin d → Fin n → ℝ) (scale : Fin g → ℝ) (S : Finset (Fin d))
    (i : ℕ) (x : Fin n → Bool) :
    ((a : Fin d) → MenuTable p dir a) × (Fin g → Bool) :=
  (fun a => if a.val < i ∧ a ∈ S then
      trueMenuTable p dir scale a (∑ k, w a k * (x k).toNat)
    else fun _ _ => false,
   fun gate => if d + gate.val < i then p.eval interpretation x gate else false)

private theorem menuHistory_snd_eq_false (p : Program signature n g) (dir : Fin g → Fin d)
    (w : Fin d → Fin n → ℝ) (scale : Fin g → ℝ) (S : Finset (Fin d)) {a : Fin d} {i : ℕ}
    (hi : i ≤ a.val + 1) (x : Fin n → Bool) (gate : Fin g) :
    (menuHistory p dir w scale S i x).2 gate = false :=
  ite_eq_right (by omega)

private theorem menuHistory_step_dir (p : Program signature n g) (dir : Fin g → Fin d)
    (w : Fin d → Fin n → ℝ) (scale : Fin g → ℝ) (S : Finset (Fin d)) (a : Fin d) :
    (BlockKind.oneDim (if a ∈ S then directionMenuSum p dir a else 0)).Step
      (menuHistory p dir w scale S a.val)
      (menuHistory p dir w scale S (a.val + 1)) := by
  classical
  by_cases haS : a ∈ S
  · simp only [haS, ite_true, BlockKind.Step]
    refine ⟨w a, fun η t => (Function.update η.1 a (trueMenuTable p dir scale a t), η.2), ?_, ?_⟩
    · intro η
      exact (changesAtMost_trueMenuTable p dir scale a).comp
        (fun tbl => (Function.update η.1 a tbl, η.2))
    · intro x
      refine Prod.ext (funext fun b => ?_) (funext fun gate' => ?_)
      · by_cases hb : b = a
        · subst hb
          simp [menuHistory, haS]
        · have hbv : b.val ≠ a.val := fun h => hb (Fin.ext h)
          have hlt : b.val < a.val + 1 ↔ b.val < a.val := by omega
          dsimp [menuHistory]
          rw [Function.update_of_ne hb]
          simp only [hlt]
      · exact (menuHistory_snd_eq_false p dir w scale S (i := a.val + 1) le_rfl x gate').trans
          (menuHistory_snd_eq_false p dir w scale S (i := a.val) (Nat.le_succ _) x gate').symm
  · simp only [haS, ite_false, BlockKind.Step]
    refine ⟨fun _ => 0, fun η _ => η, fun _ => ChangesAtMost.const _, fun x => ?_⟩
    refine Prod.ext (funext fun b => ?_) (funext fun gate' => ?_)
    · by_cases hb : b = a
      · subst hb
        simp [menuHistory, haS]
      · have hbv : b.val ≠ a.val := fun h => hb (Fin.ext h)
        have hlt : b.val < a.val + 1 ↔ b.val < a.val := by omega
        dsimp [menuHistory]
        simp only [hlt]
    · exact (menuHistory_snd_eq_false p dir w scale S (i := a.val + 1) le_rfl x gate').trans
        (menuHistory_snd_eq_false p dir w scale S (i := a.val) (Nat.le_succ _) x gate').symm

private theorem menuHistory_step_gate (p : Program signature n g) (dir : Fin g → Fin d)
    (w : Fin d → Fin n → ℝ) (scale : Fin g → ℝ)
    (hdir : ∀ gate ∈ inputGates p, inputWeight p gate = scale gate • w (dir gate))
    (S : Finset (Fin d)) (gate : Fin g) :
    (BlockKind.oneDim (if gate ∈ inputGates p ∧ dir gate ∉ S then 1 else 0)).Step
      (menuHistory p dir w scale S (d + gate.val))
      (menuHistory p dir w scale S (d + gate.val + 1)) := by
  classical
  have htables (x : Fin n → Bool) :
      (menuHistory p dir w scale S (d + gate.val + 1) x).1 =
        (menuHistory p dir w scale S (d + gate.val) x).1 := by
    funext a
    have h1 : a.val < d + gate.val + 1 := by omega
    have h2 : a.val < d + gate.val := by omega
    dsimp [menuHistory]
    simp only [h1, h2]
  have hgates (x : Fin n → Bool) :
      (menuHistory p dir w scale S (d + gate.val + 1) x).2 =
        Function.update (menuHistory p dir w scale S (d + gate.val) x).2 gate
          (decide ((p.lines gate).op.threshold ≤
            (∑ k, inputWeight p gate k * (x k).toNat) +
            ∑ j, gateWeight p gate j *
              ((menuHistory p dir w scale S (d + gate.val) x).2 j).toNat)) := by
    have heval := eval_gate_eq_of_forall_lt p x gate
      (v := (menuHistory p dir w scale S (d + gate.val) x).2) fun j hj => by
        have hj' : d + j.val < d + gate.val := by omega
        dsimp only [menuHistory]
        rw [ite_eq_left hj']
    funext j
    by_cases hj : j = gate
    · subst hj
      have hj' : d + j.val < d + j.val + 1 := by omega
      simpa [menuHistory, hj'] using heval
    · rw [Function.update_of_ne hj]
      have hv : j.val ≠ gate.val := fun h => hj (Fin.ext h)
      have heq : (d + j.val < d + gate.val + 1) ↔ d + j.val < d + gate.val := by omega
      simp only [menuHistory, heq]
  by_cases hact : gate ∈ inputGates p ∧ dir gate ∉ S
  · rw [ite_eq_left hact]
    dsimp only [BlockKind.Step]
    refine ⟨inputWeight p gate,
      fun η t => (η.1, Function.update η.2 gate (decide ((p.lines gate).op.threshold ≤
        t + ∑ j, gateWeight p gate j * (η.2 j).toNat))), ?_, ?_⟩
    · intro η
      simpa only [one_mul, Function.comp_def] using
        (changesAtMost_linear_threshold (p.lines gate).op.threshold 1
          (∑ j, gateWeight p gate j * (η.2 j).toNat)).comp
          (fun b => (η.1, Function.update η.2 gate b))
    · intro x
      exact Prod.ext (htables x) (hgates x)
  · rw [ite_eq_right hact]
    dsimp only [BlockKind.Step]
    by_cases hin : gate ∈ inputGates p
    · have haS : dir gate ∈ S := by_contra fun hnot => hact ⟨hin, hnot⟩
      have hdg : gate ∈ directionGates p dir (dir gate) :=
        (mem_directionGates p dir (dir gate) gate).mpr ⟨hin, rfl⟩
      refine ⟨fun _ => 0,
        fun η _ => (η.1, Function.update η.2 gate
          (η.1 (dir gate) ⟨gate, hdg⟩
            ⟨∑ j, gateWeight p gate j * (η.2 j).toNat, gateBias_mem_biasMenu p gate η.2⟩)),
        fun _ => ChangesAtMost.const _, fun x => Prod.ext (htables x) ?_⟩
      rw [hgates x]
      congr 1
      have hlt : (dir gate).val < d + gate.val := by omega
      have hscale_sum : (∑ k, inputWeight p gate k * (x k).toNat) =
          scale gate * ∑ k, w (dir gate) k * (x k).toNat := by
        rw [mul_sum]
        refine sum_congr rfl fun k _ => ?_
        rw [congrFun (hdir gate hin) k, Pi.smul_apply, smul_eq_mul, mul_assoc]
      simp [menuHistory, hlt, haS, trueMenuTable, hscale_sum]
    · refine ⟨fun _ => 0,
        fun η _ => (η.1, Function.update η.2 gate
          (decide ((p.lines gate).op.threshold ≤
            ∑ j, gateWeight p gate j * (η.2 j).toNat))),
        fun _ => ChangesAtMost.const _, fun x => Prod.ext (htables x) ?_⟩
      simpa only [inputWeight_eq_zero_of_not_mem p hin, zero_mul, sum_const_zero,
        zero_add] using hgates x

/-- The `(d + g)`-block decomposition of `p` that precomputes menu tables for directions in `S` and
evaluates remaining input-reading gates individually. -/
noncomputable def menuBlockDecomposition (p : Program signature n g)
    (readout : (Fin g → Bool) → Bool) (dir : Fin g → Fin d)
    (w : Fin d → Fin n → ℝ) (scale : Fin g → ℝ)
    (hdir : ∀ gate ∈ inputGates p, inputWeight p gate = scale gate • w (dir gate))
    (S : Finset (Fin d)) :
    BlockDecomposition (fun x => readout (p.eval interpretation x))
      (((a : Fin d) → MenuTable p dir a) × (Fin g → Bool)) where
  length := d + g
  kind i :=
    if h1 : i < d then
      .oneDim (if ⟨i, h1⟩ ∈ S then directionMenuSum p dir ⟨i, h1⟩ else 0)
    else if h2 : i - d < g then
      .oneDim (if ⟨i - d, h2⟩ ∈ inputGates p ∧ dir ⟨i - d, h2⟩ ∉ S then 1 else 0)
    else .oneDim 0
  history := menuHistory p dir w scale S
  output η := readout η.2
  history_zero x y := by
    refine Prod.ext (funext fun a => ?_) (funext fun gate => ?_) <;> simp [menuHistory]
  step i hi := by
    by_cases h1 : i < d
    · simpa only [dite_eq_left h1] using menuHistory_step_dir p dir w scale S ⟨i, h1⟩
    · have h2 : i - d < g := by omega
      have heq : d + (i - d) = i := by omega
      simp only [dite_eq_right h1, dite_eq_left h2]
      have hstep := menuHistory_step_gate p dir w scale hdir S ⟨i - d, h2⟩
      simpa only [heq] using hstep
  output_history x := by
    dsimp [menuHistory]
    congr 1
    funext gate
    have : d + gate.val < d + g := by omega
    simp [this]

/-- The capacity cost of `menuBlockDecomposition` factors across the `d` directions. -/
theorem cost_menuBlockDecomposition (p : Program signature n g)
    (readout : (Fin g → Bool) → Bool) (dir : Fin g → Fin d)
    (w : Fin d → Fin n → ℝ) (scale : Fin g → ℝ)
    (hdir : ∀ gate ∈ inputGates p, inputWeight p gate = scale gate • w (dir gate))
    (S : Finset (Fin d)) :
    (menuBlockDecomposition p readout dir w scale hdir S).cost =
      ∏ a : Fin d, if a ∈ S then max 1 (4 * directionMenuSum p dir a)
        else 4 ^ (directionGates p dir a).card := by
  classical
  simp only [BlockDecomposition.cost, menuBlockDecomposition]
  rw [prod_range_add]
  have hfirst : (∏ i ∈ range d,
      (if h1 : i < d then
        BlockKind.oneDim (if ⟨i, h1⟩ ∈ S then directionMenuSum p dir ⟨i, h1⟩ else 0)
      else if h2 : i - d < g then
        BlockKind.oneDim (if ⟨i - d, h2⟩ ∈ inputGates p ∧ dir ⟨i - d, h2⟩ ∉ S then 1 else 0)
      else BlockKind.oneDim 0).cost) =
      ∏ a : Fin d, if a ∈ S then max 1 (4 * directionMenuSum p dir a) else 1 := by
    rw [← Fin.prod_univ_eq_prod_range]
    refine prod_congr rfl fun a _ => ?_
    simp only [a.isLt, dite_true]
    by_cases ha : a ∈ S
    · simp [ha, cost_oneDim_eq_max]
    · simp [ha, BlockKind.cost]
  have hsecond : (∏ j ∈ range g,
      (if h1 : d + j < d then
        BlockKind.oneDim (if ⟨d + j, h1⟩ ∈ S then directionMenuSum p dir ⟨d + j, h1⟩ else 0)
      else if h2 : d + j - d < g then
        BlockKind.oneDim
          (if ⟨d + j - d, h2⟩ ∈ inputGates p ∧ dir ⟨d + j - d, h2⟩ ∉ S then 1 else 0)
      else BlockKind.oneDim 0).cost) =
      ∏ a : Fin d, if a ∈ S then 1 else 4 ^ (directionGates p dir a).card := by
    rw [← Fin.prod_univ_eq_prod_range]
    have hgate (gate : Fin g) :
        (if h1 : d + gate.val < d then
          BlockKind.oneDim (if ⟨d + gate.val, h1⟩ ∈ S then
            directionMenuSum p dir ⟨d + gate.val, h1⟩ else 0)
        else if h2 : d + gate.val - d < g then
          BlockKind.oneDim
            (if ⟨d + gate.val - d, h2⟩ ∈ inputGates p ∧ dir ⟨d + gate.val - d, h2⟩ ∉ S
              then 1 else 0)
        else BlockKind.oneDim 0).cost =
        if gate ∈ inputGates p then (if dir gate ∈ S then 1 else 4) else 1 := by
      have h1 : ¬ d + gate.val < d := by omega
      have h2 : d + gate.val - d < g := by omega
      rw [dite_eq_right h1, dite_eq_left h2]
      have h3 : (⟨d + gate.val - d, h2⟩ : Fin g) = gate := Fin.ext (Nat.add_sub_cancel_left d _)
      rw [h3]
      by_cases hin : gate ∈ inputGates p <;> by_cases hdS : dir gate ∈ S <;>
        simp [hin, hdS, BlockKind.cost]
    simp only [hgate]
    rw [prod_ite_mem_eq]
    rw [← prod_fiberwise_of_maps_to (t := univ) (g := dir) (fun _ _ => mem_univ _)]
    refine prod_congr rfl fun a _ => ?_
    change (∏ x ∈ directionGates p dir a, if dir x ∈ S then 1 else 4) = _
    have hconst : (∏ x ∈ directionGates p dir a, if dir x ∈ S then 1 else 4) =
        ∏ _x ∈ directionGates p dir a, (if a ∈ S then 1 else 4) :=
      prod_congr rfl fun x hx => by rw [((mem_directionGates p dir a x).mp hx).2]
    rw [hconst, prod_const]
    by_cases ha : a ∈ S <;> simp [ha]
  rw [hfirst, hsecond, ← prod_mul_distrib]
  refine prod_congr rfl fun a _ => ?_
  by_cases ha : a ∈ S <;> simp [ha]

/-! ### Theorem 7.3 and corollaries -/

/-- **Theorem 7.3 (Direction-menu lower bound).** If the input-reading gates of `p` are partitioned
into `d` directions (`inputWeight p gate = scale gate • w (dir gate)`), then every Boolean readout
computing a two-sided `K`-rectangle-free function `f` satisfies
`2 ^ n < 4 * K ^ 2 * ∏ a : Fin d, min (4 ^ q_a) (max 1 (4 * T_a))`. -/
theorem two_pow_lt_of_directionMenus (p : Program signature n g)
    (readout : (Fin g → Bool) → Bool) (dir : Fin g → Fin d)
    (w : Fin d → Fin n → ℝ) (scale : Fin g → ℝ)
    (hdir : ∀ gate ∈ inputGates p, inputWeight p gate = scale gate • w (dir gate))
    {f : Cslib.BooleanFunction n} {K : ℕ}
    (hreadout : ∀ x, readout (p.eval interpretation x) = f x)
    (hf : ∀ b : Bool, Frontier.RectangleFree {x | f x = b} K) :
    2 ^ n < 4 * K ^ 2 * ∏ a : Fin d,
      min (4 ^ (directionGates p dir a).card) (max 1 (4 * directionMenuSum p dir a)) := by
  classical
  let S : Finset (Fin d) := univ.filter fun a =>
    max 1 (4 * directionMenuSum p dir a) ≤ 4 ^ (directionGates p dir a).card
  have h := (menuBlockDecomposition p readout dir w scale hdir S).two_pow_lt_mul_cost
    (fun b => by simpa only [hreadout] using hf b)
  rw [cost_menuBlockDecomposition] at h
  have hmin (a : Fin d) :
      (if a ∈ S then max 1 (4 * directionMenuSum p dir a)
        else 4 ^ (directionGates p dir a).card) =
      min (4 ^ (directionGates p dir a).card) (max 1 (4 * directionMenuSum p dir a)) := by
    simp only [S, mem_filter, mem_univ, true_and]
    split_ifs with hle
    · exact (min_eq_right hle).symm
    · exact (min_eq_left (le_of_not_ge hle)).symm
  simpa only [hmin] using h

/-- **Theorem 7.3 for circuits.** Direction-menu lower bound for a single-output circuit whose
output wire selects a gate. -/
theorem circuit_two_pow_lt_of_directionMenus (c : Circuit signature n 1)
    (houtput : ∃ gate, c.outputs 0 = .gate gate) (dir : Fin c.size → Fin d)
    (w : Fin d → Fin n → ℝ) (scale : Fin c.size → ℝ)
    (hdir : ∀ gate ∈ inputGates c.program, inputWeight c.program gate = scale gate • w (dir gate))
    {f : Cslib.BooleanFunction n} {K : ℕ}
    (hcomputes : ∀ x, c.eval interpretation x 0 = f x)
    (hf : ∀ b : Bool, Frontier.RectangleFree {x | f x = b} K) :
    2 ^ n < 4 * K ^ 2 * ∏ a : Fin d,
      min (4 ^ (directionGates c.program dir a).card)
        (max 1 (4 * directionMenuSum c.program dir a)) := by
  obtain ⟨gate, hgate⟩ := houtput
  apply two_pow_lt_of_directionMenus c.program (fun z => z gate) dir w scale hdir ?_ hf
  simpa only [Circuit.eval_of_output_eq_gate hgate] using hcomputes

/-- **Corollary 7.4 (Bounded predecessor fan-in).** If each input-reading gate reads at most `k`
earlier gate outputs with nonzero coefficients, then `T_a ≤ q_a * 2 ^ k` in every direction. -/
theorem two_pow_lt_of_directionMenus_fanIn (p : Program signature n g)
    (readout : (Fin g → Bool) → Bool) (dir : Fin g → Fin d)
    (w : Fin d → Fin n → ℝ) (scale : Fin g → ℝ)
    (hdir : ∀ gate ∈ inputGates p, inputWeight p gate = scale gate • w (dir gate))
    (k : ℕ) (hfanIn : ∀ gate ∈ inputGates p, (gateSupport p gate).card ≤ k)
    {f : Cslib.BooleanFunction n} {K : ℕ}
    (hreadout : ∀ x, readout (p.eval interpretation x) = f x)
    (hf : ∀ b : Bool, Frontier.RectangleFree {x | f x = b} K) :
    2 ^ n < 4 * K ^ 2 * ∏ a : Fin d,
      min (4 ^ (directionGates p dir a).card)
        (max 1 (4 * ((directionGates p dir a).card * 2 ^ k))) := by
  refine (two_pow_lt_of_directionMenus p readout dir w scale hdir hreadout hf).trans_le ?_
  refine Nat.mul_le_mul_left _ (prod_le_prod fun a _ => min_le_min_left _ (max_le_max_left 1 ?_))
  refine Nat.mul_le_mul_left 4 ?_
  calc directionMenuSum p dir a
      ≤ ∑ _gate ∈ directionGates p dir a, 2 ^ k := by
        refine sum_le_sum fun gate hgate => ?_
        exact (card_biasMenu_le_two_pow_gateSupport p gate).trans
          (Nat.pow_le_pow_right Nat.two_pos
            (hfanIn gate ((mem_directionGates p dir a gate).mp hgate).1))
    _ = (directionGates p dir a).card * 2 ^ k := by simp

/-- **Corollary 7.4 for circuits.** Bounded internal fan-in direction-menu bound for a single-output
circuit whose output wire selects a gate. -/
theorem circuit_two_pow_lt_of_directionMenus_fanIn (c : Circuit signature n 1)
    (houtput : ∃ gate, c.outputs 0 = .gate gate) (dir : Fin c.size → Fin d)
    (w : Fin d → Fin n → ℝ) (scale : Fin c.size → ℝ)
    (hdir : ∀ gate ∈ inputGates c.program, inputWeight c.program gate = scale gate • w (dir gate))
    (k : ℕ) (hfanIn : ∀ gate ∈ inputGates c.program, (gateSupport c.program gate).card ≤ k)
    {f : Cslib.BooleanFunction n} {K : ℕ}
    (hcomputes : ∀ x, c.eval interpretation x 0 = f x)
    (hf : ∀ b : Bool, Frontier.RectangleFree {x | f x = b} K) :
    2 ^ n < 4 * K ^ 2 * ∏ a : Fin d,
      min (4 ^ (directionGates c.program dir a).card)
        (max 1 (4 * ((directionGates c.program dir a).card * 2 ^ k))) := by
  obtain ⟨gate, hgate⟩ := houtput
  apply two_pow_lt_of_directionMenus_fanIn c.program (fun z => z gate) dir w scale hdir k hfanIn
    ?_ hf
  simpa only [Circuit.eval_of_output_eq_gate hgate] using hcomputes

/-- **Bounded integer internal weights.** If every input-reading gate has integer internal weights
of magnitude at most `W`, then `|biasMenu p gate| ≤ 1 + (g - 1) * W`, yielding
`T_a ≤ q_a * (1 + (g - 1) * W)`. -/
theorem two_pow_lt_of_directionMenus_intWeight (p : Program signature n g)
    (readout : (Fin g → Bool) → Bool) (dir : Fin g → Fin d)
    (w : Fin d → Fin n → ℝ) (scale : Fin g → ℝ)
    (hdir : ∀ gate ∈ inputGates p, inputWeight p gate = scale gate • w (dir gate))
    (W : ℕ) (w_int : Fin g → Fin g → ℤ)
    (hw_int : ∀ gate ∈ inputGates p, ∀ j, gateWeight p gate j = w_int gate j)
    (hW : ∀ gate ∈ inputGates p, ∀ j < gate, (w_int gate j).natAbs ≤ W)
    {f : Cslib.BooleanFunction n} {K : ℕ}
    (hreadout : ∀ x, readout (p.eval interpretation x) = f x)
    (hf : ∀ b : Bool, Frontier.RectangleFree {x | f x = b} K) :
    2 ^ n < 4 * K ^ 2 * ∏ a : Fin d,
      min (4 ^ (directionGates p dir a).card)
        (max 1 (4 * ((directionGates p dir a).card * (1 + (g - 1) * W)))) := by
  refine (two_pow_lt_of_directionMenus p readout dir w scale hdir hreadout hf).trans_le ?_
  refine Nat.mul_le_mul_left _ (prod_le_prod fun a _ => min_le_min_left _ (max_le_max_left 1 ?_))
  refine Nat.mul_le_mul_left 4 ?_
  calc directionMenuSum p dir a
      ≤ ∑ _gate ∈ directionGates p dir a, (1 + (g - 1) * W) := by
        refine sum_le_sum fun gate hgate => ?_
        have hin := ((mem_directionGates p dir a gate).mp hgate).1
        have h1 := card_biasMenu_le_one_add_mul p gate W (w_int gate) (hw_int gate hin)
          (hW gate hin)
        have h2 : gate.val * W ≤ (g - 1) * W :=
          Nat.mul_le_mul_right W (by have := gate.isLt; omega)
        omega
    _ = (directionGates p dir a).card * (1 + (g - 1) * W) := by simp

/-- **Bounded integer internal weights for circuits.** -/
theorem circuit_two_pow_lt_of_directionMenus_intWeight (c : Circuit signature n 1)
    (houtput : ∃ gate, c.outputs 0 = .gate gate) (dir : Fin c.size → Fin d)
    (w : Fin d → Fin n → ℝ) (scale : Fin c.size → ℝ)
    (hdir : ∀ gate ∈ inputGates c.program, inputWeight c.program gate = scale gate • w (dir gate))
    (W : ℕ) (w_int : Fin c.size → Fin c.size → ℤ)
    (hw_int : ∀ gate ∈ inputGates c.program, ∀ j, gateWeight c.program gate j = w_int gate j)
    (hW : ∀ gate ∈ inputGates c.program, ∀ j < gate, (w_int gate j).natAbs ≤ W)
    {f : Cslib.BooleanFunction n} {K : ℕ}
    (hcomputes : ∀ x, c.eval interpretation x 0 = f x)
    (hf : ∀ b : Bool, Frontier.RectangleFree {x | f x = b} K) :
    2 ^ n < 4 * K ^ 2 * ∏ a : Fin d,
      min (4 ^ (directionGates c.program dir a).card)
        (max 1 (4 * ((directionGates c.program dir a).card * (1 + (c.size - 1) * W)))) := by
  obtain ⟨gate, hgate⟩ := houtput
  apply two_pow_lt_of_directionMenus_intWeight c.program (fun z => z gate) dir w scale hdir
    W w_int hw_int hW ?_ hf
  simpa only [Circuit.eval_of_output_eq_gate hgate] using hcomputes

/-- **Single-direction bounded integer internal weights.** When all input-reading gates share one
direction `w` and have integer internal weights of magnitude at most `W`,
`2 ^ n < 4 * K ^ 2 * max 1 (4 * (|inputGates p| * (1 + (g - 1) * W)))`. -/
theorem two_pow_lt_of_direction_intWeight (p : Program signature n g)
    (readout : (Fin g → Bool) → Bool) (w : Fin n → ℝ) (scale : Fin g → ℝ)
    (hdir : ∀ gate ∈ inputGates p, inputWeight p gate = scale gate • w)
    (W : ℕ) (w_int : Fin g → Fin g → ℤ)
    (hw_int : ∀ gate ∈ inputGates p, ∀ j, gateWeight p gate j = w_int gate j)
    (hW : ∀ gate ∈ inputGates p, ∀ j < gate, (w_int gate j).natAbs ≤ W)
    {f : Cslib.BooleanFunction n} {K : ℕ}
    (hreadout : ∀ x, readout (p.eval interpretation x) = f x)
    (hf : ∀ b : Bool, Frontier.RectangleFree {x | f x = b} K) :
    2 ^ n < 4 * K ^ 2 * max 1 (4 * ((inputGates p).card * (1 + (g - 1) * W))) := by
  have h := two_pow_lt_of_directionMenus_intWeight p readout (fun _ => (0 : Fin 1))
    (fun _ => w) scale hdir W w_int hw_int hW hreadout hf
  have hcard : (directionGates p (fun _ => (0 : Fin 1)) 0).card = (inputGates p).card := by
    simp [directionGates]
  rw [Fin.prod_univ_one, hcard] at h
  exact h.trans_le (Nat.mul_le_mul_left _ (min_le_right _ _))

end Cslib.Circuits.Boolean.WeightedThreshold

end
