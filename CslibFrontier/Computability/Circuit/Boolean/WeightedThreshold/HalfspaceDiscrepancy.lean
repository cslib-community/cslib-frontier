/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.MajorityInnerProduct
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.Muroga
import CslibFrontier.Foundations.BooleanAnalysis.HadamardRectangles
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Two-party `MAJ ∘ GT`, `THR_∞ ∘ GT`, and `DL ∘ GT` lower bounds on `IP₂`

Exponential and super-constant lower bounds on the inner product modulo 2 (`IP₂`) built on the
dyadic-prefix Lindsey lemma (`abs_sum_mul_halfspace_le`, `abs_sum_signVal_dotProduct_mul_gt_le`,
`abs_sum_signVal_dotProduct_mul_signVal_gt_le`, and `sqrt_two_pow_le_intLtf_gt_dotProduct{,_approx}`
imported from `MajorityInnerProduct`; lower bounds only, with no matching upper bounds formalized in
this module):

1. **Exponential `√(2 ^ m) / (4 * (m + 2))` and `√(2 ^ m) / (2 * (m + 2))` lower bounds for
   `MAJ ∘ GT`:**
   For arbitrary two-party communication `MAJ ∘ GT` circuits (`MajOfGtGate`) agreeing with
   `x ⬝ᵥ y` on at least a `1 - 1 / (4 * (W_top + 1))` fraction of inputs (`m ≥ 2`, sharp) or
   exactly (`m ≥ 1`, sharp), `√(2 ^ m) / (4 * (m + 2)) ≤ W_top` and
   `√(2 ^ m) / (2 * (m + 2)) ≤ W_top` (`sqrt_two_pow_le_majOfGt_dotProduct_approx`,
   `sqrt_two_pow_le_majOfGt_dotProduct`).

2. **`Ω(m / log m)` gate lower bound for unrestricted `THR_∞ ∘ GT` and `THR ∘ THR` on `IP₂`:**
   Applying Muroga's integer-weight bound to the top threshold gate of an `s`-gate `ThrOfGtGate`
   (in particular arbitrary real-weight `THR ∘ THR`) gives
   `√(2 ^ m) / (2 * (m + 2)) ≤ s * (s + 1)!` for every `m ≥ 1` (sharp,
   `sqrt_two_pow_le_thrOfGt_dotProduct`).

3. **Exponential `2 ^ (m / 2) - 2` bound for `DL ∘ GT`, `DL ∘ THR`, and superincreasing
   `THR ∘ GT`:**
   Sequential top-`k` trimming (`k = ⌊√R⌋ + 1`) proves `(L + 1) * (Nat.sqrt R + 1) > min |X| |Y|`
   for every halfspace decision list computing a function whose monochromatic rectangles have area
   at most `R` (`min_card_lt_of_halfspaceDecisionList_rect_bound`), yielding `2 ^ (m / 2) ≤ L + 2`
   for all `m` on `IP₂`, and the same `2 ^ (m / 2) ≤ s + 2` gate bound for every `THR ∘ GT` (hence
   `THR ∘ THR`) circuit with superincreasing top weights (`∀ r, ∑_{j > r} |c_j| < |c_r|`).

## Main definitions

* `Cslib.Circuits.Boolean.WeightedThreshold.MajOfGtGate`: two-party `MAJ ∘ GT` circuit.
* `Cslib.Circuits.Boolean.WeightedThreshold.ThrOfGtGate`: unrestricted real-weight `THR_∞ ∘ GT`.
* `Cslib.Circuits.Boolean.WeightedThreshold.HalfspaceDecisionList`: decision list over two-party
  comparison tests (`DL ∘ GT`), with rule-prepending constructor `HalfspaceDecisionList.cons`.

## Main results

* `Cslib.Circuits.Boolean.WeightedThreshold.sqrt_two_pow_le_majOfGt_dotProduct_approx`,
  `Cslib.Circuits.Boolean.WeightedThreshold.sqrt_two_pow_le_majOfGt_dotProduct`:
  `√(2 ^ m) / (4 * (m + 2))` (`m ≥ 2`) and `√(2 ^ m) / (2 * (m + 2))` (`m ≥ 1`) lower bounds for
  two-party `MAJ ∘ GT` on `IP₂`.
* `Cslib.Circuits.Boolean.WeightedThreshold.sqrt_two_pow_le_thrOfGt_dotProduct`: `Ω(m / log m)`
  gate lower bound for unrestricted `THR_∞ ∘ GT` (and `THR ∘ THR`) on `IP₂` for every `m ≥ 1`.
* `Cslib.Circuits.Boolean.WeightedThreshold.min_card_lt_of_halfspaceDecisionList_rect_bound`,
  `Cslib.Circuits.Boolean.WeightedThreshold.two_pow_div_two_le_halfspaceDecisionList_dotProduct`,
  `Cslib.Circuits.Boolean.WeightedThreshold.exists_halfspaceDecisionList_of_superincreasing`,
  `Cslib.Circuits.Boolean.WeightedThreshold.two_pow_div_two_le_superincreasing_thrOfGt_dotProduct`:
  exponential `2 ^ (m / 2) - 2` lower bounds for `DL ∘ GT` and superincreasing `THR ∘ GT`.

## References

* [J. Forster, *A linear lower bound on the unbounded error probabilistic communication
  complexity*][Forster2002]
* [A. Hajnal, W. Maass, P. Pudlák, M. Szegedy, G. Turán, *Threshold circuits of bounded
  depth*][HMPST1993]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*][Jukna2012]
-/

public section

namespace Cslib.Circuits.Boolean.WeightedThreshold

open Finset BitString Matrix

/-! ### 1. Circuit models: `MAJ ∘ GT`, `THR_∞ ∘ GT`, and `DL ∘ GT` -/

/-- A two-party communication `MAJ ∘ GT` circuit on `X × Y`: a signed integer-weight top threshold
gate over arbitrary comparison gates `decide (0 ≤ u_j x + v_j y)`. -/
structure MajOfGtGate (X Y : Type*) where
  /-- Number of bottom comparison gates. -/
  gateCount : ℕ
  /-- Signed integer weights of the top threshold gate. -/
  topWeight : Fin gateCount → ℤ
  /-- Integer threshold of the top gate (ties accepted). -/
  topThreshold : ℤ
  /-- Left player's real score for each comparison gate. -/
  leftScore : Fin gateCount → X → ℝ
  /-- Right player's real score for each comparison gate. -/
  rightScore : Fin gateCount → Y → ℝ

/-- Evaluate a `MajOfGtGate` on `(x, y)`. -/
@[expose]
noncomputable def MajOfGtGate.eval {X Y : Type*} (C : MajOfGtGate X Y) (x : X) (y : Y) : Bool :=
  intLtfEval C.topWeight C.topThreshold fun j => decide (0 ≤ C.leftScore j x + C.rightScore j y)

/-- Signed `ℓ₁`-weight `∑ j, |c_j|` of the top threshold gate. -/
@[expose]
def MajOfGtGate.topWeightL1 {X Y : Type*} (C : MajOfGtGate X Y) : ℕ :=
  ∑ j : Fin C.gateCount, (C.topWeight j).natAbs

/-- Embed a `MajOfThrGate (m + m)` into `MajOfGtGate (BitString m) (BitString m)`. -/
@[expose]
def MajOfThrGate.toMajOfGtGate {m : ℕ} (C : MajOfThrGate (m + m)) :
    MajOfGtGate (BitString m) (BitString m) where
  gateCount := C.gateCount
  topWeight := C.topWeight
  topThreshold := C.topThreshold
  leftScore j x := ∑ a : Fin m, C.bottomWeight j (Fin.castAdd m a) * ((x a).toNat : ℝ)
  rightScore j y :=
    (∑ b : Fin m, C.bottomWeight j (Fin.natAdd m b) * ((y b).toNat : ℝ)) - C.bottomThreshold j

@[simp]
theorem MajOfThrGate.eval_toMajOfGtGate {m : ℕ} (C : MajOfThrGate (m + m))
    (x y : BitString m) : C.toMajOfGtGate.eval x y = C.eval (Fin.append x y) := by
  unfold MajOfGtGate.eval MajOfThrGate.eval MajOfThrGate.toMajOfGtGate
  dsimp only
  congr 1; funext j
  rw [ltfEval, Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff, Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  constructor <;> intro h <;> linarith

@[simp]
theorem MajOfThrGate.topWeightL1_toMajOfGtGate {m : ℕ} (C : MajOfThrGate (m + m)) :
    C.toMajOfGtGate.topWeightL1 = C.topWeightL1 :=
  rfl

/-- An unrestricted real-weight two-party `THR_∞ ∘ GT` circuit on `X × Y`. -/
structure ThrOfGtGate (X Y : Type*) where
  /-- Number of bottom comparison gates. -/
  gateCount : ℕ
  /-- Arbitrary real weights of the top threshold gate. -/
  topWeight : Fin gateCount → ℝ
  /-- Arbitrary real threshold of the top gate (ties accepted). -/
  topThreshold : ℝ
  /-- Left player's real score for each comparison gate. -/
  leftScore : Fin gateCount → X → ℝ
  /-- Right player's real score for each comparison gate. -/
  rightScore : Fin gateCount → Y → ℝ

/-- Evaluate a `ThrOfGtGate` on `(x, y)`. -/
@[expose]
noncomputable def ThrOfGtGate.eval {X Y : Type*} (C : ThrOfGtGate X Y) (x : X) (y : Y) : Bool :=
  ltfEval C.topWeight C.topThreshold fun j => decide (0 ≤ C.leftScore j x + C.rightScore j y)

/-- A decision list over two-party halfspace comparisons (`DL ∘ GT`) on `X × Y`. -/
structure HalfspaceDecisionList (X Y : Type*) where
  /-- Number of comparison rules. -/
  length : ℕ
  /-- Left player's score for each rule. -/
  leftScore : Fin length → X → ℝ
  /-- Right player's score for each rule. -/
  rightScore : Fin length → Y → ℝ
  /-- Output returned when rule `r` is the first to fire. -/
  ruleOutput : Fin length → Bool
  /-- Default output when no rule fires. -/
  defaultOutput : Bool

/-- Evaluate a `HalfspaceDecisionList` starting from rule index `i`. -/
@[expose]
noncomputable def HalfspaceDecisionList.evalFrom {X Y : Type*}
    (D : HalfspaceDecisionList X Y) (x : X) (y : Y) : (i : ℕ) → Bool
  | i =>
    if h : i < D.length then
      if 0 ≤ D.leftScore ⟨i, h⟩ x + D.rightScore ⟨i, h⟩ y then
        D.ruleOutput ⟨i, h⟩
      else
        D.evalFrom x y (i + 1)
    else
      D.defaultOutput
termination_by i => D.length - i

/-- Evaluate a `HalfspaceDecisionList` on `(x, y)`. -/
@[expose]
noncomputable def HalfspaceDecisionList.eval {X Y : Type*}
    (D : HalfspaceDecisionList X Y) (x : X) (y : Y) : Bool :=
  D.evalFrom x y 0

/-- Prepend a single comparison rule `(u, v, out)` to a `HalfspaceDecisionList`. -/
@[expose]
def HalfspaceDecisionList.cons {X Y : Type*} (u : X → ℝ) (v : Y → ℝ) (out : Bool)
    (D : HalfspaceDecisionList X Y) : HalfspaceDecisionList X Y where
  length := D.length + 1
  leftScore := Fin.cons u D.leftScore
  rightScore := Fin.cons v D.rightScore
  ruleOutput := Fin.cons out D.ruleOutput
  defaultOutput := D.defaultOutput

@[simp]
theorem HalfspaceDecisionList.length_cons {X Y : Type*} (u : X → ℝ) (v : Y → ℝ) (out : Bool)
    (D : HalfspaceDecisionList X Y) : (D.cons u v out).length = D.length + 1 :=
  rfl

/-- Evaluating `D.cons u v out` fires `out` when `0 ≤ u x + v y` and otherwise evaluates `D`. -/
theorem HalfspaceDecisionList.eval_cons {X Y : Type*} (u : X → ℝ) (v : Y → ℝ) (out : Bool)
    (D : HalfspaceDecisionList X Y) (x : X) (y : Y) :
    (D.cons u v out).eval x y = if 0 ≤ u x + v y then out else D.eval x y := by
  have hshift : ∀ i : ℕ, (D.cons u v out).evalFrom x y (i + 1) = D.evalFrom x y i := by
    intro i
    induction hrem : D.length - i generalizing i with
    | zero =>
      have hge : ¬ i < D.length := by omega
      have hge' : ¬ i + 1 < D.length + 1 := by omega
      conv_lhs => rw [evalFrom]
      conv_rhs => rw [evalFrom]
      change (if h : i + 1 < D.length + 1 then _ else D.defaultOutput) =
        if h : i < D.length then _ else D.defaultOutput
      rw [dite_eq_right hge', dite_eq_right hge]
    | succ k ih =>
      have hlt : i < D.length := by omega
      have hlt' : i + 1 < (D.cons u v out).length := by simp only [length_cons]; omega
      conv_lhs => rw [evalFrom]
      conv_rhs => rw [evalFrom]
      simp only [hlt, hlt', dite_true]
      have hls : (D.cons u v out).leftScore ⟨i + 1, hlt'⟩ = D.leftScore ⟨i, hlt⟩ :=
        Fin.cons_succ (α := fun _ => X → ℝ) u D.leftScore ⟨i, hlt⟩
      have hrs : (D.cons u v out).rightScore ⟨i + 1, hlt'⟩ = D.rightScore ⟨i, hlt⟩ :=
        Fin.cons_succ (α := fun _ => Y → ℝ) v D.rightScore ⟨i, hlt⟩
      have hout : (D.cons u v out).ruleOutput ⟨i + 1, hlt'⟩ = D.ruleOutput ⟨i, hlt⟩ :=
        Fin.cons_succ (α := fun _ => Bool) out D.ruleOutput ⟨i, hlt⟩
      rw [hls, hrs, hout]
      split_ifs
      · rfl
      · exact ih (i + 1) (by omega)
  rw [eval]
  conv_lhs => rw [evalFrom]
  simp only [cons, Nat.zero_lt_succ]
  change (if 0 ≤ u x + v y then out else (D.cons u v out).evalFrom x y 1) =
    if 0 ≤ u x + v y then out else D.evalFrom x y 0
  rw [hshift 0]

/-! ### 2. `√(2 ^ m) / (4 * (m + 2))` lower bounds for `MAJ ∘ GT` and `THR_∞ ∘ GT` -/

/-- **High-agreement `MAJ ∘ GT` lower bound on `IP₂(m)`** (sharp `m ≥ 2`):
any two-party `MajOfGtGate (BitString m) (BitString m)` with top `ℓ₁`-weight `W_top` disagreeing
with `x ⬝ᵥ y` on at most a `1 / (4 * (W_top + 1))` fraction of inputs satisfies
`√(2 ^ m) / (4 * (m + 2)) ≤ W_top`. -/
theorem sqrt_two_pow_le_majOfGt_dotProduct_approx {m : ℕ} (hm : 2 ≤ m)
    (C : MajOfGtGate (BitString m) (BitString m))
    (hE : #(univ.filter fun p : BitString m × BitString m => C.eval p.1 p.2 ≠ p.1 ⬝ᵥ p.2) *
        (4 * (C.topWeightL1 + 1)) ≤ 2 ^ (2 * m)) :
    √((2 : ℝ) ^ m) / (4 * ((m : ℝ) + 2)) ≤ (C.topWeightL1 : ℝ) :=
  sqrt_two_pow_le_intLtf_gt_dotProduct_approx hm C.topWeight C.topThreshold
    C.leftScore C.rightScore hE

/-- **Exact `MAJ ∘ GT` lower bound on `IP₂(m)`** for every `m ≥ 1` (sharp):
`√(2 ^ m) / (2 * (m + 2)) ≤ C.topWeightL1`. -/
theorem sqrt_two_pow_le_majOfGt_dotProduct {m : ℕ} (hm : 1 ≤ m)
    (C : MajOfGtGate (BitString m) (BitString m))
    (h : ∀ x y : BitString m, C.eval x y = x ⬝ᵥ y) :
    √((2 : ℝ) ^ m) / (2 * ((m : ℝ) + 2)) ≤ (C.topWeightL1 : ℝ) :=
  sqrt_two_pow_le_intLtf_gt_dotProduct hm C.topWeight C.topThreshold C.leftScore C.rightScore h

/-- **`Ω(m / log m)` gate lower bound for unrestricted `THR_∞ ∘ GT` (and `THR ∘ THR`) on `IP₂(m)`**:
applying Muroga's integer-weight bound to the top threshold gate gives
`√(2 ^ m) / (2 * (m + 2)) ≤ C.gateCount * (C.gateCount + 1)!` for every `m ≥ 1` (sharp). -/
theorem sqrt_two_pow_le_thrOfGt_dotProduct {m : ℕ} (hm : 1 ≤ m)
    (C : ThrOfGtGate (BitString m) (BitString m))
    (h : ∀ x y : BitString m, C.eval x y = x ⬝ᵥ y) :
    √((2 : ℝ) ^ m) / (2 * ((m : ℝ) + 2)) ≤
      ((C.gateCount * (C.gateCount + 1).factorial : ℕ) : ℝ) := by
  obtain ⟨w_int, θ_int, heq, _, hw_le, _⟩ :=
    exists_intLtfEval_eq_ltfEval C.topWeight C.topThreshold
  let C' : MajOfGtGate (BitString m) (BitString m) := {
    gateCount := C.gateCount
    topWeight := w_int
    topThreshold := θ_int
    leftScore := C.leftScore
    rightScore := C.rightScore
  }
  have hlb := sqrt_two_pow_le_majOfGt_dotProduct hm C' fun x y => by
    simp only [C', MajOfGtGate.eval, heq]
    exact h x y
  have hW_le : C'.topWeightL1 ≤ C.gateCount * (C.gateCount + 1).factorial := by
    calc C'.topWeightL1 = ∑ j : Fin C.gateCount, (w_int j).natAbs := rfl
      _ ≤ ∑ _j : Fin C.gateCount, (C.gateCount + 1).factorial :=
          sum_le_sum fun j _ => hw_le j
      _ = C.gateCount * (C.gateCount + 1).factorial := by
          simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  exact hlb.trans (by exact_mod_cast hW_le)

/-! ### 3. Exponential `2 ^ (m / 2) - 2` bound for `DL ∘ GT` and superincreasing `THR ∘ GT` -/

/-- Extract a `k`-element subset of `S` attaining the largest values of `score`. -/
private theorem exists_top_subset {α : Type*} [DecidableEq α] (S : Finset α) (score : α → ℝ)
    {k : ℕ} (hk : k ≤ S.card) :
    ∃ T ⊆ S, T.card = k ∧ ∀ a ∈ T, ∀ b ∈ S \ T, score b ≤ score a := by
  induction k generalizing S with
  | zero => exact ⟨∅, empty_subset S, card_empty, fun _ ha => absurd ha (notMem_empty _)⟩
  | succ k ih =>
    have hne : S.Nonempty := card_pos.mp (by omega)
    obtain ⟨m, hmS, hmax⟩ := Finset.exists_max_image S score hne
    have hcard : k ≤ (S.erase m).card := by rw [card_erase_of_mem hmS]; omega
    obtain ⟨T₀, hT₀sub, hT₀card, hT₀top⟩ := ih (S.erase m) hcard
    have hm_not : m ∉ T₀ := fun hm => (mem_erase.mp (hT₀sub hm)).1 rfl
    refine ⟨insert m T₀, insert_subset hmS (hT₀sub.trans (erase_subset _ _)),
      by rw [card_insert_of_notMem hm_not, hT₀card], fun a ha b hb => ?_⟩
    obtain ⟨hbS, hbnot⟩ := mem_sdiff.mp hb
    have hbm : b ≠ m := fun h => hbnot (h ▸ mem_insert_self m T₀)
    have hb_er : b ∈ S.erase m \ T₀ :=
      mem_sdiff.mpr ⟨mem_erase.mpr ⟨hbm, hbS⟩, fun h => hbnot (mem_insert_of_mem h)⟩
    rcases mem_insert.mp ha with rfl | haT₀
    · exact hmax b hbS
    · exact hT₀top a haT₀ b hb_er

/-- **Halfspace decision list lower bound from monochromatic rectangle area**:
if every monochromatic rectangle `A × B` of `f : X → Y → Bool` satisfies `#A * #B ≤ R`, then any
`HalfspaceDecisionList X Y` computing `f` obeys
`min |X| |Y| < (D.length + 1) * (Nat.sqrt R + 1)`. -/
theorem min_card_lt_of_halfspaceDecisionList_rect_bound {X Y : Type*} [Fintype X] [Fintype Y]
    {R : ℕ} {f : X → Y → Bool}
    (hrect : ∀ (A : Finset X) (B : Finset Y) (b : Bool),
      (∀ x ∈ A, ∀ y ∈ B, f x y = b) → A.card * B.card ≤ R)
    (D : HalfspaceDecisionList X Y) (hD : ∀ x y, D.eval x y = f x y) :
    min (Fintype.card X) (Fintype.card Y) < (D.length + 1) * (Nat.sqrt R + 1) := by
  classical
  set k : ℕ := Nat.sqrt R + 1
  have hk_sq : R < k * k := Nat.lt_succ_sqrt R
  by_contra hge
  push Not at hge
  have hXge : (D.length + 1) * k ≤ Fintype.card X := hge.trans (min_le_left _ _)
  have hYge : (D.length + 1) * k ≤ Fintype.card Y := hge.trans (min_le_right _ _)
  -- Inductively trim `k` elements from each side per rule, killing all earlier rules.
  have hstep : ∀ t : ℕ, t ≤ D.length →
      ∃ (A : Finset X) (B : Finset Y),
        Fintype.card X - t * k ≤ A.card ∧
        Fintype.card Y - t * k ≤ B.card ∧
        ∀ x ∈ A, ∀ y ∈ B, D.evalFrom x y 0 = D.evalFrom x y t := by
    intro t
    induction t with
    | zero =>
      intro _
      exact ⟨univ, univ, by simp, by simp, fun _ _ _ _ => rfl⟩
    | succ t ih =>
      intro ht
      obtain ⟨A, B, hA, hB, hskip⟩ := ih (by omega)
      have hAk : k ≤ A.card := by
        have : (t + 1) * k ≤ Fintype.card X :=
          (Nat.mul_le_mul_right k (by omega : t + 1 ≤ D.length + 1)).trans hXge
        have : t * k + k = (t + 1) * k := by ring
        omega
      have hBk : k ≤ B.card := by
        have : (t + 1) * k ≤ Fintype.card Y :=
          (Nat.mul_le_mul_right k (by omega : t + 1 ≤ D.length + 1)).trans hYge
        have : t * k + k = (t + 1) * k := by ring
        omega
      obtain ⟨Atop, hAtop_sub, hAtop_card, hAtop_max⟩ :=
        exists_top_subset A (D.leftScore ⟨t, ht⟩) hAk
      obtain ⟨Btop, hBtop_sub, hBtop_card, hBtop_max⟩ :=
        exists_top_subset B (D.rightScore ⟨t, ht⟩) hBk
      refine ⟨A \ Atop, B \ Btop, ?_, ?_, fun x hx y hy => ?_⟩
      · rw [card_sdiff, inter_eq_left.mpr hAtop_sub, hAtop_card]
        have : (t + 1) * k = t * k + k := by ring
        omega
      · rw [card_sdiff, inter_eq_left.mpr hBtop_sub, hBtop_card]
        have : (t + 1) * k = t * k + k := by ring
        omega
      · have hxA : x ∈ A := (mem_sdiff.mp hx).1
        have hyB : y ∈ B := (mem_sdiff.mp hy).1
        rw [hskip x hxA y hyB]
        have hlt : ¬ (0 ≤ D.leftScore ⟨t, ht⟩ x + D.rightScore ⟨t, ht⟩ y) := by
          intro hfire
          have hmono : ∀ x' ∈ Atop, ∀ y' ∈ Btop, f x' y' = D.ruleOutput ⟨t, ht⟩ := by
            intro x' hx' y' hy'
            rw [← hD x' y', HalfspaceDecisionList.eval, hskip x' (hAtop_sub hx') y' (hBtop_sub hy')]
            rw [HalfspaceDecisionList.evalFrom]
            have hge' : 0 ≤ D.leftScore ⟨t, ht⟩ x' + D.rightScore ⟨t, ht⟩ y' := by
              linarith [hAtop_max x' hx' x hx, hBtop_max y' hy' y hy]
            have hlt_len : t < D.length := by omega
            simp only [hlt_len, dite_true, hge', ite_true]
          have harea := hrect Atop Btop (D.ruleOutput ⟨t, ht⟩) hmono
          rw [hAtop_card, hBtop_card] at harea
          omega
        conv_lhs => rw [HalfspaceDecisionList.evalFrom]
        have hlt_len : t < D.length := by omega
        simp only [hlt_len, dite_true, hlt, ite_false]
  obtain ⟨AL, BL, hAL, hBL, hskipL⟩ := hstep D.length le_rfl
  have hAL_ge : k ≤ AL.card := by
    have : D.length * k + k = (D.length + 1) * k := by ring
    omega
  have hBL_ge : k ≤ BL.card := by
    have : D.length * k + k = (D.length + 1) * k := by ring
    omega
  have hmono : ∀ x ∈ AL, ∀ y ∈ BL, f x y = D.defaultOutput := by
    intro x hx y hy
    rw [← hD x y, HalfspaceDecisionList.eval, hskipL x hx y hy, HalfspaceDecisionList.evalFrom]
    simp only [lt_irrefl, dite_false]
  have harea := hrect AL BL D.defaultOutput hmono
  have hkk : k * k ≤ AL.card * BL.card := Nat.mul_le_mul hAL_ge hBL_ge
  omega

/-- **Exponential `2 ^ (m / 2) - 2` lower bound for `DL ∘ GT` (and `DL ∘ THR`) on `IP₂(m)`** for
every `m : ℕ`. -/
theorem two_pow_div_two_le_halfspaceDecisionList_dotProduct {m : ℕ}
    (D : HalfspaceDecisionList (BitString m) (BitString m))
    (hD : ∀ x y : BitString m, D.eval x y = x ⬝ᵥ y) :
    2 ^ (m / 2) ≤ D.length + 2 := by
  have hbound := min_card_lt_of_halfspaceDecisionList_rect_bound (R := 2 ^ m)
    (fun A B b h => by
      simpa only [Fintype.card_fin] using BitString.card_mul_le_two_pow_of_dotProduct_eq A B b h)
    D hD
  have hcard : Fintype.card (BitString m) = 2 ^ m := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [hcard, min_self] at hbound
  by_cases hm : m = 0
  · subst hm; omega
  · have hmul : (2 ^ (m / 2)) * (Nat.sqrt (2 ^ m) + 1) ≤ 2 ^ m + 2 ^ (m / 2) := by
      have hsq : Nat.sqrt (2 ^ m) * Nat.sqrt (2 ^ m) ≤ 2 ^ m := Nat.sqrt_le (2 ^ m)
      have hle_sqrt : 2 ^ (m / 2) ≤ Nat.sqrt (2 ^ m) := by
        rw [Nat.le_sqrt, ← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      have h1 : 2 ^ (m / 2) * Nat.sqrt (2 ^ m) ≤ 2 ^ m := by
        have hsq_le : (2 ^ (m / 2) * Nat.sqrt (2 ^ m)) ^ 2 ≤ (2 ^ m) ^ 2 := by
          calc (2 ^ (m / 2) * Nat.sqrt (2 ^ m)) ^ 2
              = (2 ^ (m / 2) * 2 ^ (m / 2)) * (Nat.sqrt (2 ^ m) * Nat.sqrt (2 ^ m)) := by ring
            _ ≤ 2 ^ m * 2 ^ m := by
                refine Nat.mul_le_mul ?_ hsq
                rw [← pow_add]
                exact Nat.pow_le_pow_right (by decide) (by omega)
            _ = (2 ^ m) ^ 2 := by ring
        nlinarith
      nlinarith
    have hlt2 : 2 ^ (m / 2) < (D.length + 2) * 1 := by
      have hpos : 0 < Nat.sqrt (2 ^ m) + 1 := Nat.succ_pos _
      have hle_sqrt : 2 ^ (m / 2) ≤ Nat.sqrt (2 ^ m) := by
        rw [Nat.le_sqrt, ← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      nlinarith
    omega

/-- Negate a comparison gate `0 ≤ u x + v y` on finite `X × Y` into another comparison gate
`0 ≤ (-u x) + (-v y - δ)` using the smallest strictly positive slack `δ > 0`. -/
private theorem exists_neg_gt_gate {X Y : Type*} [Finite X] [Finite Y] (u : X → ℝ) (v : Y → ℝ) :
    ∃ (u' : X → ℝ) (v' : Y → ℝ),
      ∀ x y, decide (0 ≤ u' x + v' y) = !decide (0 ≤ u x + v y) := by
  classical
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  let negPairs : Finset (X × Y) := univ.filter fun p : X × Y => u p.1 + v p.2 < 0
  by_cases hne : negPairs.Nonempty
  · obtain ⟨p₀, hp₀, hmax⟩ := Finset.exists_max_image negPairs (fun p => u p.1 + v p.2) hne
    have hlt0 : u p₀.1 + v p₀.2 < 0 := (mem_filter.mp hp₀).2
    refine ⟨fun x => -u x, fun y => -v y + (u p₀.1 + v p₀.2), fun x y => ?_⟩
    by_cases h : 0 ≤ u x + v y
    · simp only [h, decide_true, Bool.not_true, decide_eq_false_iff_not]; linarith
    · have hmem : (x, y) ∈ negPairs := mem_filter.mpr ⟨mem_univ _, not_le.mp h⟩
      have hle := hmax (x, y) hmem
      simp only [h, decide_false, Bool.not_false, decide_eq_true_iff]; linarith
  · refine ⟨fun _ => -1, fun _ => 0, fun x y => ?_⟩
    have hge : 0 ≤ u x + v y := by
      by_contra hlt
      exact hne ⟨(x, y), mem_filter.mpr ⟨mem_univ _, not_le.mp hlt⟩⟩
    simp only [hge, decide_true, Bool.not_true]; norm_num

/-- Every `THR_∞ ∘ GT` circuit with strictly superincreasing top weights
(`∀ r, ∑_{j > r} |c_j| < |c_r|`) converts gate-for-gate into a `HalfspaceDecisionList` of length at
most `C.gateCount`. -/
theorem exists_halfspaceDecisionList_of_superincreasing {X Y : Type*} [Finite X] [Finite Y] :
    ∀ (s : ℕ) (w : Fin s → ℝ) (θ : ℝ) (u : Fin s → X → ℝ) (v : Fin s → Y → ℝ),
      (∀ r : Fin s, (∑ j : Fin s with r < j, |w j|) < |w r|) →
      ∃ D : HalfspaceDecisionList X Y, D.length ≤ s ∧
        ∀ x y, D.eval x y =
          ltfEval w θ fun j => decide (0 ≤ u j x + v j y)
  | 0, w, θ, _, _, _ => by
    refine ⟨⟨0, Fin.elim0, Fin.elim0, Fin.elim0, decide (θ ≤ 0)⟩, le_rfl, fun x y => ?_⟩
    rw [HalfspaceDecisionList.eval, HalfspaceDecisionList.evalFrom]
    simp only [Nat.not_lt_zero, dite_false, ltfEval, univ_eq_empty, sum_empty]
  | s + 1, w, θ, u, v, hsup => by
    have htail_sup : ∀ r : Fin s,
        (∑ j : Fin s with r < j, |w j.succ|) < |w r.succ| := fun r => by
      have hr := hsup r.succ
      rw [Finset.sum_filter, Fin.sum_univ_succ] at hr
      simpa only [Fin.not_lt_zero, ite_false, zero_add, Fin.succ_lt_succ_iff,
        ← Finset.sum_filter] using hr
    have hlead :
        ∃ (c0 : ℝ) (θ0 : ℝ) (u0 : X → ℝ) (v0 : Y → ℝ),
          (∑ j : Fin s, |w j.succ|) < c0 ∧
          ∀ x y,
            (θ ≤ ∑ j : Fin (s + 1), w j * ((decide (0 ≤ u j x + v j y)).toNat : ℝ)) ↔
              (θ0 ≤ c0 * ((decide (0 ≤ u0 x + v0 y)).toNat : ℝ) +
                ∑ j : Fin s, w j.succ * ((decide (0 ≤ u j.succ x + v j.succ y)).toNat : ℝ)) := by
      have h0 : (∑ j : Fin s, |w j.succ|) < |w 0| := by
        have hr := hsup 0
        rw [Finset.sum_filter, Fin.sum_univ_succ] at hr
        simpa only [lt_irrefl, ite_false, zero_add, Fin.succ_pos, ite_true] using hr
      by_cases hpos : 0 ≤ w 0
      · refine ⟨w 0, θ, u 0, v 0, by rwa [abs_of_nonneg hpos] at h0, fun x y => ?_⟩
        rw [Fin.sum_univ_succ]
      · obtain ⟨u0, v0, hneg⟩ := exists_neg_gt_gate (u 0) (v 0)
        refine ⟨-w 0, θ - w 0, u0, v0, by rwa [abs_of_neg (not_le.mp hpos)] at h0, fun x y => ?_⟩
        rw [Fin.sum_univ_succ, hneg x y]
        cases decide (0 ≤ u 0 x + v 0 y) <;>
          simp only [Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false,
            Nat.cast_one, Nat.cast_zero] <;> constructor <;> intro h <;> linarith
    obtain ⟨c0, θ0, u0, v0, hc0, hiff⟩ := hlead
    let M : ℝ := ∑ j : Fin s, max (w j.succ) 0
    let m : ℝ := ∑ j : Fin s, min (w j.succ) 0
    have hMm : M - m = ∑ j : Fin s, |w j.succ| := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun j _ => ?_
      rcases le_total 0 (w j.succ) with hj | hj
      · rw [max_eq_left hj, min_eq_right hj, abs_of_nonneg hj, sub_zero]
      · rw [max_eq_right hj, min_eq_left hj, abs_of_nonpos hj, zero_sub]
    have htail_bounds (x : X) (y : Y) :
        m ≤ (∑ j : Fin s, w j.succ * ((decide (0 ≤ u j.succ x + v j.succ y)).toNat : ℝ)) ∧
        (∑ j : Fin s, w j.succ * ((decide (0 ≤ u j.succ x + v j.succ y)).toNat : ℝ)) ≤ M := by
      refine ⟨sum_le_sum fun j _ => ?_, sum_le_sum fun j _ => ?_⟩ <;>
        cases decide (0 ≤ u j.succ x + v j.succ y) <;>
        simp only [Bool.toNat_false, Bool.toNat_true, Nat.cast_zero, Nat.cast_one,
          mul_zero, mul_one]
      · exact min_le_right _ _
      · exact min_le_left _ _
      · exact le_max_right _ _
      · exact le_max_left _ _
    by_cases hM : M < θ0
    · obtain ⟨u0', v0', hneg0⟩ := exists_neg_gt_gate u0 v0
      obtain ⟨D', hD'len, hD'eval⟩ := exists_halfspaceDecisionList_of_superincreasing s
        (fun j => w j.succ) (θ0 - c0) (fun j => u j.succ) (fun j => v j.succ) htail_sup
      refine ⟨D'.cons u0' v0' false, by simp only [HalfspaceDecisionList.length_cons]; omega,
        fun x y => ?_⟩
      rw [HalfspaceDecisionList.eval_cons, ltfEval, Bool.eq_iff_iff, decide_eq_true_iff, hiff x y]
      have hneg_xy := hneg0 x y
      by_cases h0 : 0 ≤ u0 x + v0 y
      · have h0' : ¬ (0 ≤ u0' x + v0' y) := by
          simpa only [h0, decide_true, Bool.not_true, decide_eq_false_iff_not] using hneg_xy
        simp only [h0', ite_false, h0, decide_true, Bool.toNat_true, Nat.cast_one, mul_one,
          hD'eval x y, ltfEval, decide_eq_true_iff]
        constructor <;> intro h <;> linarith
      · have h0' : 0 ≤ u0' x + v0' y := by
          simpa only [h0, decide_false, Bool.not_false, decide_eq_true_iff] using hneg_xy
        simp only [h0', ite_true, h0, decide_false, Bool.toNat_false, Nat.cast_zero, mul_zero,
          zero_add, Bool.false_eq_true, false_iff, not_le]
        exact (htail_bounds x y).2.trans_lt hM
    · obtain ⟨D', hD'len, hD'eval⟩ := exists_halfspaceDecisionList_of_superincreasing s
        (fun j => w j.succ) θ0 (fun j => u j.succ) (fun j => v j.succ) htail_sup
      refine ⟨D'.cons u0 v0 true, by simp only [HalfspaceDecisionList.length_cons]; omega,
        fun x y => ?_⟩
      rw [HalfspaceDecisionList.eval_cons, ltfEval, Bool.eq_iff_iff, decide_eq_true_iff, hiff x y]
      by_cases h0 : 0 ≤ u0 x + v0 y
      · simp only [h0, ite_true, decide_true, Bool.toNat_true, Nat.cast_one, mul_one, true_iff]
        linarith [(htail_bounds x y).1, not_lt.mp hM]
      · simp only [h0, ite_false, decide_false, Bool.toNat_false, Nat.cast_zero, mul_zero,
          zero_add, hD'eval x y, ltfEval, decide_eq_true_iff]

/-- **Exponential `2 ^ (m / 2) - 2` gate lower bound for superincreasing `THR_∞ ∘ GT` (and
`THR ∘ THR`) on `IP₂(m)`**: any `ThrOfGtGate` whose top weights satisfy
`∀ r, ∑_{j > r} |w_j| < |w_r|` computing `x ⬝ᵥ y` requires `2 ^ (m / 2) ≤ C.gateCount + 2`
gates. -/
theorem two_pow_div_two_le_superincreasing_thrOfGt_dotProduct {m : ℕ}
    (C : ThrOfGtGate (BitString m) (BitString m))
    (hsup : ∀ r : Fin C.gateCount, (∑ j : Fin C.gateCount with r < j, |C.topWeight j|) <
      |C.topWeight r|)
    (h : ∀ x y : BitString m, C.eval x y = x ⬝ᵥ y) :
    2 ^ (m / 2) ≤ C.gateCount + 2 := by
  obtain ⟨D, hDlen, hDeval⟩ := exists_halfspaceDecisionList_of_superincreasing
    C.gateCount C.topWeight C.topThreshold C.leftScore C.rightScore hsup
  have hlb := two_pow_div_two_le_halfspaceDecisionList_dotProduct D fun x y =>
    (hDeval x y).trans (h x y)
  omega

end Cslib.Circuits.Boolean.WeightedThreshold
