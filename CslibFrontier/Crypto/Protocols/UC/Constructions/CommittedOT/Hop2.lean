/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.MidMachine
public import CslibFrontier.Crypto.Protocols.UC.MachineCloseness
-- Internal CommittedOT proof modules: reads unexposed definitions and private proof lemmas.
import all CslibFrontier.Crypto.Protocols.UC.Functionality.CommittedOT
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.MajorityCircuit
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Layout
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Protocol
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Simulator
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Steps
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Tape
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.MidMachine
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Invariant
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.InvariantStep
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Hop1Base
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Hop1SenderBase
import CslibFrontier.Crypto.Protocols.UC.ComposeStep
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Tactic.UpdateSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Hop 2 (`midMachine` ↔ `fComOT ∘ comOTSim`): Supermartingale Escape Bound

Bounds the statistical distance between `midMachine cap otCap κ C` and the ideal execution
`execMachine (fComOT cap otCap).toProtocol (comOTSim cap otCap) κ C` by the initial potential
`midBudget otCap κ C (MidState.init cap otCap κ)` (which is `0` when `C = ∅` and at most
`3 * otCap κ * 2⁻¹ ^ κ` for every static corruption set `C ⊆ Fin 2`):

* `supermartingale_coinOpen_recv`: one-step supermartingale for honest sender's `.coinOpen` against
  a corrupt receiver (`sender ∉ C, 1 - sender ∈ C`).
* `supermartingale_coinSend_send`: one-step supermartingale for honest receiver's `.coinSend`
  against a corrupt sender (`sender ∈ C, 1 - sender ∉ C`).
* `closeTo_mid_ideal_budget`: exact initial-budget `CloseTo` theorem via `Machine.closeTo_eval_run`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability
open scoped ENNReal NNReal

/-! ### Generic `ℝ≥0∞` expectation and `CloseTo` helpers -/

private theorem closeTo_le_one {α : Type*} (μ ν : PMF α) : CloseTo μ ν 1 := fun event =>
  (Probability.PMF.toOuterMeasure_le_one μ event).trans le_add_self

private theorem closeTo_bind_expect {α β : Type*} (μ : PMF α)
    {f g : α → PMF β} {δ : α → ℝ≥0∞} {B : ℝ≥0∞}
    (h : ∀ a ∈ μ.support, CloseTo (f a) (g a) (δ a))
    (hExp : ∑' a, μ a * δ a ≤ B) :
    CloseTo (μ.bind f) (μ.bind g) B := fun event => by
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
  calc ∑' a, μ a * (f a).toOuterMeasure event
      ≤ ∑' a, (μ a * (g a).toOuterMeasure event + μ a * δ a) := by
        refine tsum_le_tsum fun a => ?_
        by_cases h0 : μ a = 0
        · simp [h0]
        · calc μ a * (f a).toOuterMeasure event
              ≤ μ a * ((g a).toOuterMeasure event + δ a) :=
                mul_le_mul_of_nonneg_left (h a h0 event) zero_le
            _ = μ a * (g a).toOuterMeasure event + μ a * δ a := mul_add _ _ _
    _ = (∑' a, μ a * (g a).toOuterMeasure event) + ∑' a, μ a * δ a := tsum_add
    _ ≤ (∑' a, μ a * (g a).toOuterMeasure event) + B := add_le_add le_rfl hExp

private theorem tsum_unifBool (f : Bool → ℝ≥0∞) :
    ∑' b : Bool, unifBool.eval b * f b = (2 : ℝ≥0∞)⁻¹ * (f false + f true) := by
  rw [tsum_fintype, Fintype.sum_bool]
  simp only [eval_unifBool_apply, ← mul_add, add_comm]

/-! ### Elementary `ℝ≥0∞` arithmetic for `recvSlotBudget` and `sendSlotBudget` -/

private theorem inv_two_pow_sub_succ_le (m n : ℕ) :
    (2 : ℝ≥0∞)⁻¹ ^ (m - (n + 1)) ≤ 2 * (2 : ℝ≥0∞)⁻¹ ^ (m - n) := by
  by_cases h : n < m
  · have hEq : m - n = (m - (n + 1)) + 1 := by omega
    rw [hEq, pow_succ, mul_comm ((2 : ℝ≥0∞)⁻¹ ^ (m - (n + 1))) (2 : ℝ≥0∞)⁻¹, ← mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  · have h1 : m - (n + 1) = 0 := by omega
    have h2 : m - n = 0 := by omega
    rw [h1, h2, pow_zero, mul_one]
    exact one_le_two

private theorem inv_two_pow_sub_one_eq {r : ℕ} (hr : 1 ≤ r) :
    (2 : ℝ≥0∞)⁻¹ ^ (r - 1) = 2 * (2 : ℝ≥0∞)⁻¹ ^ r := by
  have hEq : r = (r - 1) + 1 := by omega
  conv_rhs => rw [hEq, pow_succ]
  rw [mul_comm ((2 : ℝ≥0∞)⁻¹ ^ (r - 1)) (2 : ℝ≥0∞)⁻¹, ← mul_assoc,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

private theorem filter_card_update_true_le {m j : ℕ} (f : ℕ → Bool) :
    ((Finset.range m).filter fun i => Function.update f j true i = true).card ≤
      ((Finset.range m).filter fun i => f i = true).card + 1 := by
  have hSub : ((Finset.range m).filter fun i => Function.update f j true i = true) ⊆
      insert j ((Finset.range m).filter fun i => f i = true) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert] at hi ⊢
    by_cases hij : i = j
    · exact Or.inl hij
    · rw [Function.update_of_ne hij] at hi; exact Or.inr hi
  exact (Finset.card_le_card hSub).trans (Finset.card_insert_le _ _)

private theorem remFlip_step_ne {κ j k j' : ℕ} (hk : k < privRep κ) (hne : j' ≠ j) :
    min (privRep κ) ((j' + 1) * privRep κ - (pairIdx κ j k + 1)) =
      min (privRep κ) ((j' + 1) * privRep κ - pairIdx κ j k) := by
  unfold pairIdx
  by_cases hlt : j' < j
  · have h1 : (j' + 1) * privRep κ ≤ j * privRep κ := Nat.mul_le_mul_right _ (by omega)
    have h2 : (j' + 1) * privRep κ - (j * privRep κ + k + 1) = 0 := by omega
    have h3 : (j' + 1) * privRep κ - (j * privRep κ + k) = 0 := by omega
    rw [h2, h3]
  · have hge : j + 2 ≤ j' + 1 := by omega
    have h1 : (j + 2) * privRep κ ≤ (j' + 1) * privRep κ := Nat.mul_le_mul_right _ hge
    have h2 : (j + 2) * privRep κ = j * privRep κ + privRep κ + privRep κ := by ring
    have h3 : privRep κ ≤ (j' + 1) * privRep κ - (j * privRep κ + k + 1) := by omega
    have h4 : privRep κ ≤ (j' + 1) * privRep κ - (j * privRep κ + k) := by omega
    rw [min_eq_left h3, min_eq_left h4]

private theorem remFlip_step_self {κ j k : ℕ} (hk : k < privRep κ) :
    min (privRep κ) ((j + 1) * privRep κ - pairIdx κ j k) = privRep κ - k ∧
    min (privRep κ) ((j + 1) * privRep κ - (pairIdx κ j k + 1)) = (privRep κ - k) - 1 := by
  unfold pairIdx
  have h1 : (j + 1) * privRep κ = j * privRep κ + privRep κ := by ring
  constructor
  · rw [h1, show j * privRep κ + privRep κ - (j * privRep κ + k) = privRep κ - k by omega]
    exact min_eq_right (by omega)
  · rw [h1, show j * privRep κ + privRep κ - (j * privRep κ + k + 1) = (privRep κ - k) - 1 by omega]
    exact min_eq_right (by omega)

private theorem midBudget_set_eq {otCap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sim' : ComOTSimState} {ideal' : ComOTState} {track : MidTrack}
    {sender : Fin 2} {otId : ℕ} (hot : otId < otCap κ) (tr' : SlotTrack) :
    midBudget otCap κ C (.good sim' ideal' (track.set sender otId tr')) =
      (∑ s ∈ Finset.univ.erase sender, ∑ ot ∈ Finset.range (otCap κ),
        slotBudget C κ s (track s ot)) +
      (∑ ot ∈ (Finset.range (otCap κ)).erase otId, slotBudget C κ sender (track sender ot)) +
      slotBudget C κ sender tr' := by
  dsimp only [midBudget]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ sender)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hot)]
  have h1 : ∑ s ∈ Finset.univ.erase sender, ∑ ot ∈ Finset.range (otCap κ),
      slotBudget C κ s (track.set sender otId tr' s ot) =
      ∑ s ∈ Finset.univ.erase sender, ∑ ot ∈ Finset.range (otCap κ),
        slotBudget C κ s (track s ot) :=
    Finset.sum_congr rfl fun s hs => Finset.sum_congr rfl fun ot _ => by
      rw [MidTrack.set_ne track sender s otId ot tr' (Or.inl (Finset.ne_of_mem_erase hs))]
  have h2 : ∑ ot ∈ (Finset.range (otCap κ)).erase otId,
      slotBudget C κ sender (track.set sender otId tr' sender ot) =
      ∑ ot ∈ (Finset.range (otCap κ)).erase otId, slotBudget C κ sender (track sender ot) :=
    Finset.sum_congr rfl fun ot hot' => by
      rw [MidTrack.set_ne track sender sender otId ot tr' (Or.inr (Finset.ne_of_mem_erase hot'))]
  rw [h1, h2]
  simp only [MidTrack.set, Function.update_self]
  ring

/-! ### Supermartingale 1: corrupt receiver at `coinOpen` -/

private theorem recvSlotBudget_coinOpen_bound {κ j k : ℕ} {tr : SlotTrack}
    (hj : j < majWidth κ) (hk : k < privRep κ) (hOpen : tr.sOpenedCoin = pairIdx κ j k)
    (hNF : tr.rFailedAny = false) (audBad survBad safeSurv : Bool) (cS : Bool) :
    let tr1 : SlotTrack :=
      { tr with sCS := Function.update tr.sCS (pairIdx κ j k) cS, sOpenedCoin := pairIdx κ j k + 1 }
    let tr' : SlotTrack :=
      { tr1 with
        rFailedAny := tr1.rFailedAny || audBad
        rBadBlock := if survBad then Function.update tr1.rBadBlock j true else tr1.rBadBlock
        pivot := if (tr1.pivot j).isNone && safeSurv then Function.update tr1.pivot j (some k)
          else tr1.pivot }
    let phiB : ℝ≥0∞ := (2 : ℝ≥0∞)⁻¹ ^ (majThreshold κ - rBadCount κ tr)
    let phiJ : ℝ≥0∞ := if (tr.pivot j).isSome then 0 else (2 : ℝ≥0∞)⁻¹ ^ (remFlip κ tr j)
    let phiO : ℝ≥0∞ := ∑ j' ∈ (Finset.range (majWidth κ)).erase j,
      if (tr.pivot j').isSome then 0 else (2 : ℝ≥0∞)⁻¹ ^ (remFlip κ tr j')
    recvSlotBudget κ tr' ≤
      if audBad then 0
      else (if survBad then 2 * phiB else phiB) +
        (if safeSurv then 0 else 2 * phiJ) + phiO := by
  intro tr1 tr' phiB phiJ phiO
  cases audBad
  · have hNF' : tr'.rFailedAny = false := by simp [tr', tr1, hNF]
    simp only [Bool.false_eq_true, ↓reduceIte, recvSlotBudget, hNF']
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hj)]
    have hBadLe : (2 : ℝ≥0∞)⁻¹ ^ (majThreshold κ - rBadCount κ tr') ≤
        if survBad then 2 * phiB else phiB := by
      cases survBad
      · simp [tr', tr1, rBadCount, phiB]
      · simp only [↓reduceIte, tr', tr1, rBadCount, phiB]
        have hCard := filter_card_update_true_le (m := majWidth κ) (j := j) tr.rBadBlock
        have hSub : majThreshold κ - (rBadCount κ tr + 1) ≤
            majThreshold κ - ((Finset.range (majWidth κ)).filter
              fun i => Function.update tr.rBadBlock j true i = true).card := by
          unfold rBadCount; omega
        have hBase : (2 : ℝ≥0∞)⁻¹ ≤ 1 := by rw [ENNReal.inv_le_one]; norm_num
        exact (pow_le_pow_of_le_one zero_le hBase hSub).trans
          (inv_two_pow_sub_succ_le (majThreshold κ) (rBadCount κ tr))
    have hJLe : (if (tr'.pivot j).isSome then 0 else (2 : ℝ≥0∞)⁻¹ ^ (remFlip κ tr' j)) ≤
        if safeSurv then 0 else 2 * phiJ := by
      cases safeSurv
      · simp only [Bool.false_eq_true, Bool.and_false, ↓reduceIte, tr', tr1, phiJ]
        cases hp : tr.pivot j
        · simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
          have hR := remFlip_step_self (j := j) hk
          simp only [remFlip, hOpen, hR.1, hR.2]
          exact (inv_two_pow_sub_one_eq (r := privRep κ - k) (by omega)).le
        · simp
      · simp only [Bool.and_true, ↓reduceIte, tr', tr1]
        cases hp : tr.pivot j <;> simp [hp]
    have hOEq : ∑ j' ∈ (Finset.range (majWidth κ)).erase j,
        (if (tr'.pivot j').isSome then 0 else (2 : ℝ≥0∞)⁻¹ ^ (remFlip κ tr' j')) = phiO := by
      refine Finset.sum_congr rfl fun j' hj' => ?_
      have hne : j' ≠ j := Finset.ne_of_mem_erase hj'
      have hPiv : tr'.pivot j' = tr.pivot j' := by
        dsimp only [tr', tr1]; update_simp
      have hRem : remFlip κ tr' j' = remFlip κ tr j' := by
        unfold remFlip; dsimp only [tr', tr1]; rw [hOpen]; exact remFlip_step_ne hk hne
      rw [hPiv, hRem]
    rw [hOEq]
    calc (2 : ℝ≥0∞)⁻¹ ^ (majThreshold κ - rBadCount κ tr') +
          ((if (tr'.pivot j).isSome then 0 else (2 : ℝ≥0∞)⁻¹ ^ remFlip κ tr' j) + phiO)
        = ((2 : ℝ≥0∞)⁻¹ ^ (majThreshold κ - rBadCount κ tr') +
            (if (tr'.pivot j).isSome then 0 else (2 : ℝ≥0∞)⁻¹ ^ remFlip κ tr' j)) + phiO := by
          rw [add_assoc]
      _ ≤ ((if survBad then 2 * phiB else phiB) + (if safeSurv then 0 else 2 * phiJ)) + phiO :=
          add_le_add (add_le_add hBadLe hJLe) le_rfl
  · simp [recvSlotBudget, tr', tr1]

private theorem recvSlotBudget_decomp {κ j : ℕ} {tr : SlotTrack} (hj : j < majWidth κ)
    (hNF : tr.rFailedAny = false) :
    recvSlotBudget κ tr =
      (2 : ℝ≥0∞)⁻¹ ^ (majThreshold κ - rBadCount κ tr) +
      (if (tr.pivot j).isSome then 0 else (2 : ℝ≥0∞)⁻¹ ^ (remFlip κ tr j)) +
      ∑ j' ∈ (Finset.range (majWidth κ)).erase j,
        (if (tr.pivot j').isSome then 0 else (2 : ℝ≥0∞)⁻¹ ^ (remFlip κ tr j')) := by
  simp only [recvSlotBudget, hNF, Bool.false_eq_true, ↓reduceIte]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hj), add_assoc]

private theorem inv_two_mul_two : (2 : ℝ≥0∞)⁻¹ * 2 = 1 :=
  ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private theorem inv_two_sq_mul_four : (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹ * 4) = 1 := by
  calc (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹ * 4)
      = ((2 : ℝ≥0∞)⁻¹ * 2) * ((2 : ℝ≥0∞)⁻¹ * 2) := by ring
    _ = 1 := by rw [inv_two_mul_two, one_mul]

private theorem inv_two_sq_mul_le {n : ℝ≥0∞} (hn : n ≤ 4) :
    (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹ * n) ≤ 1 := by
  calc (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹ * n)
      ≤ (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹ * 4) := by gcongr
    _ = 1 := inv_two_sq_mul_four

private theorem inv_two_sq_lin_le {a b c : ℝ≥0∞} (ha : a ≤ 4) (hb : b ≤ 4) (hc : c ≤ 4)
    (x y z : ℝ≥0∞) :
    ((2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹ * a)) * x +
      ((2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹ * b)) * y +
      ((2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹ * c)) * z ≤ x + y + z := by
  calc ((2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹ * a)) * x +
        ((2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹ * b)) * y +
        ((2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹ * c)) * z
      ≤ 1 * x + 1 * y + 1 * z :=
        add_le_add (add_le_add
          (mul_le_mul_of_nonneg_right (inv_two_sq_mul_le ha) zero_le)
          (mul_le_mul_of_nonneg_right (inv_two_sq_mul_le hb) zero_le))
          (mul_le_mul_of_nonneg_right (inv_two_sq_mul_le hc) zero_le)
    _ = x + y + z := by simp

private theorem recv_avg_term_two (phiB phiJ phiO : ℝ≥0∞) (badF badT : Bool) :
    let term (audBad survBad safeSurv : Bool) : ℝ≥0∞ :=
      if audBad then 0
      else (if survBad then 2 * phiB else phiB) + (if safeSurv then 0 else 2 * phiJ) + phiO
    (2 : ℝ≥0∞)⁻¹ * (term badF badT true + term badT badF true) ≤ phiB + phiJ + phiO := by
  intro term
  have hhalf : ∀ x : ℝ≥0∞, (2 : ℝ≥0∞)⁻¹ * x ≤ x := fun x => by
    calc (2 : ℝ≥0∞)⁻¹ * x ≤ 1 * x :=
          mul_le_mul_of_nonneg_right (by rw [ENNReal.inv_le_one]; norm_num) zero_le
      _ = x := one_mul x
  have hOneBad : (2 : ℝ≥0∞)⁻¹ * (2 * phiB + phiO) ≤ phiB + phiJ + phiO := by
    calc (2 : ℝ≥0∞)⁻¹ * (2 * phiB + phiO)
        = ((2 : ℝ≥0∞)⁻¹ * 2) * phiB + (2 : ℝ≥0∞)⁻¹ * phiO := by ring
      _ = phiB + (2 : ℝ≥0∞)⁻¹ * phiO := by rw [inv_two_mul_two, one_mul]
      _ ≤ phiB + phiO := add_le_add le_rfl (hhalf phiO)
      _ ≤ phiB + phiJ + phiO := by
          rw [add_assoc, add_comm phiJ phiO, ← add_assoc]; exact le_self_add
  cases badF <;> cases badT
  · simp only [term, Bool.false_eq_true, ↓reduceIte, add_zero]
    calc (2 : ℝ≥0∞)⁻¹ * ((phiB + phiO) + (phiB + phiO))
        = ((2 : ℝ≥0∞)⁻¹ * 2) * (phiB + phiO) := by ring
      _ = phiB + phiO := by rw [inv_two_mul_two, one_mul]
      _ ≤ phiB + phiJ + phiO := by
          rw [add_assoc, add_comm phiJ phiO, ← add_assoc]; exact le_self_add
  · simpa only [term, Bool.false_eq_true, ↓reduceIte, add_zero] using hOneBad
  · simpa only [term, Bool.false_eq_true, ↓reduceIte, add_zero, zero_add] using hOneBad
  · simp [term]

private theorem recv_avg_term_four (phiB phiJ phiO : ℝ≥0∞) (badFixed : Bool) :
    let term (audBad survBad safeSurv : Bool) : ℝ≥0∞ :=
      if audBad then 0
      else (if survBad then 2 * phiB else phiB) + (if safeSurv then 0 else 2 * phiJ) + phiO
    (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹ * (term badFixed false false + term badFixed true false) +
      (2 : ℝ≥0∞)⁻¹ * (term false badFixed true + term true badFixed true)) ≤
        phiB + phiJ + phiO := by
  intro term
  have h14 : (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ ≤ 1 := by
    simpa only [mul_one] using inv_two_sq_mul_le (n := 1) (by norm_num)
  cases badFixed
  · simp only [term, Bool.false_eq_true, ↓reduceIte, add_zero]
    exact le_trans (le_of_eq (by ring))
      (inv_two_sq_lin_le (a := 4) (b := 4) (c := 3) (by norm_num) (by norm_num) (by norm_num)
        phiB phiJ phiO)
  · simp only [term, Bool.false_eq_true, ↓reduceIte, add_zero, mul_zero, zero_add]
    calc (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹ * (2 * phiB + phiO))
        = ((2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹ * 2)) * phiB +
          ((2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹) * phiO := by ring
      _ ≤ 1 * phiB + 1 * phiO :=
          add_le_add (mul_le_mul_of_nonneg_right (inv_two_sq_mul_le (by norm_num)) zero_le)
            (mul_le_mul_of_nonneg_right h14 zero_le)
      _ = phiB + phiO := by simp
      _ ≤ phiB + phiJ + phiO := by
          rw [add_assoc, add_comm phiJ phiO, ← add_assoc]; exact le_self_add

private theorem recv_avg_term_eight (phiB phiJ phiO : ℝ≥0∞) :
    let term (audBad survBad : Bool) : ℝ≥0∞ :=
      if audBad then 0
      else (if survBad then 2 * phiB else phiB) + 2 * phiJ + phiO
    (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹ * (term false false + term false true) +
      (2 : ℝ≥0∞)⁻¹ * (term true false + term true true))) +
    (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹ * (term false false + term false true) +
      (2 : ℝ≥0∞)⁻¹ * (term true false + term true true))) ≤ phiB + phiJ + phiO := by
  intro term
  simp only [term, Bool.false_eq_true, ↓reduceIte, add_zero, mul_zero]
  calc (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹ *
          ((phiB + 2 * phiJ + phiO) + (2 * phiB + 2 * phiJ + phiO)))) +
        (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹ *
          ((phiB + 2 * phiJ + phiO) + (2 * phiB + 2 * phiJ + phiO))))
      = ((2 : ℝ≥0∞)⁻¹ * 2) * ((2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹ *
          ((phiB + 2 * phiJ + phiO) + (2 * phiB + 2 * phiJ + phiO)))) := by ring
    _ = (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹ *
          ((phiB + 2 * phiJ + phiO) + (2 * phiB + 2 * phiJ + phiO))) := by
        rw [inv_two_mul_two, one_mul]
    _ ≤ phiB + phiJ + phiO := le_trans (le_of_eq (by ring))
        (inv_two_sq_lin_le (a := 3) (b := 4) (c := 2) (by norm_num) (by norm_num) (by norm_num)
          phiB phiJ phiO)

private theorem recv_avg_one_unsafe (phiB phiJ phiO : ℝ≥0∞) (pFixed : PMF Bool)
    (yFixed yRand : Bool) :
    let term (audBad survBad safeSurv : Bool) : ℝ≥0∞ :=
      if audBad then 0
      else (if survBad then 2 * phiB else phiB) + (if safeSurv then 0 else 2 * phiJ) + phiO
    (2 : ℝ≥0∞)⁻¹ * (∑' aF, pFixed aF * ∑' aR, unifBool.eval aR *
        term (yFixed != aF) (yRand != aR) false) +
      (2 : ℝ≥0∞)⁻¹ * (∑' aR, unifBool.eval aR * ∑' aF, pFixed aF *
        term (yRand != aR) (yFixed != aF) true) ≤ phiB + phiJ + phiO := by
  intro term
  have hSwap : ∀ g : Bool → ℝ≥0∞,
      ∑' aR, unifBool.eval aR * g (yRand != aR) = (2 : ℝ≥0∞)⁻¹ * (g false + g true) := fun g => by
    rw [tsum_unifBool]; cases yRand <;> simp [add_comm]
  have hComm : (∑' aR, unifBool.eval aR * ∑' aF, pFixed aF *
        term (yRand != aR) (yFixed != aF) true) =
      ∑' aF, pFixed aF * ∑' aR, unifBool.eval aR *
        term (yRand != aR) (yFixed != aF) true := by
    simp_rw [← ENNReal.tsum_mul_left]; rw [tsum_comm]
    congr 1; funext aF; congr 1; funext aR; ring
  rw [hComm, ← mul_add, ← tsum_add, ← ENNReal.tsum_mul_left]
  have hPull : (∑' aF, (2 : ℝ≥0∞)⁻¹ *
      (pFixed aF * ∑' aR, unifBool.eval aR * term (yFixed != aF) (yRand != aR) false +
       pFixed aF * ∑' aR, unifBool.eval aR * term (yRand != aR) (yFixed != aF) true)) =
      ∑' aF, pFixed aF * ((2 : ℝ≥0∞)⁻¹ *
        ((∑' aR, unifBool.eval aR * term (yFixed != aF) (yRand != aR) false) +
         (∑' aR, unifBool.eval aR * term (yRand != aR) (yFixed != aF) true))) := by
    congr 1; funext aF; ring
  rw [hPull]
  refine PMF.tsum_mul_le_of_support pFixed fun aF _ => ?_
  rw [hSwap (fun b => term (yFixed != aF) b false), hSwap (fun b => term b (yFixed != aF) true)]
  exact recv_avg_term_four phiB phiJ phiO (yFixed != aF)

private theorem runWith_ensureABit_val {C : Finset (Fin 2)} (sender : Fin 2) (otId rIdx : ℕ)
    (which : Bool) (sim : ComOTSimState) (ideal : ComOTState) :
    ProbOracleComp.runWith (idealPureOracle C) (ensureABit sender otId rIdx which sim) ideal =
      match sim.simABits sender otId rIdx which with
      | some v => PMF.pure ((v, sim), ideal)
      | none => unifBool.eval.map fun v => ((v, sim.setABit sender otId rIdx which v), ideal) := by
  unfold ensureABit
  cases h : sim.simABits sender otId rIdx which
  · rw [ProbOracleComp.runWith_sample_bind]
    simp only [ProbOracleComp.runWith_pure]
    exact PMF.bind_pure_comp _ _
  · simp [ProbOracleComp.runWith_pure]

private theorem supermartingale_coinOpen_recv {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hs : sender ∉ C)
    (hr : (1 - sender) ∈ C) {otId : ℕ} (hot : otId < otCap κ) {d : SimSenderData} {idx : ℕ}
    (hph : sim.simSender sender otId = .coinOpen d idx) :
    let j := (decodePair κ idx).1
    let k := (decodePair κ idx).2
    let r := 1 - sender
    let rBank := sim.simHCom.hcom.bank r
    let simComp : ProbOracleComp FComOTRoutedSpec (ComOTNetR × ComOTSimState) := do
      let cS ← ProbOracleComp.sample unifBool
      let cBit := cS ^^ d.cRBits idx
      let (a0, s1) ← ensureABit sender otId (rotIdx κ j k cBit) false sim
      let (a1, s2) ← ensureABit sender otId (rotIdx κ j k cBit) true s1
      let s3 ← if r ∈ C then
          (do
            let bSurv := (rBank.bits (bSlot (cap κ) κ otId j k (!cBit))).getD false
            let (_, s') ← ensureABit sender otId (rotIdx κ j k (!cBit)) bSurv s2
            pure s')
        else pure s2
      let s4 := ((s3.openSlot sender [cSSlot (cap κ) κ otId j k] cS).openSlot
        sender [a0Slot (cap κ) κ otId j k cBit] a0).openSlot
        sender [a1Slot (cap κ) κ otId j k cBit] a1
      let d' : SimSenderData := { d with cSBits := Function.update d.cSBits idx cS }
      let next := if idx + 1 < numPairs κ then SimSenderPhase.coinOpen d' (idx + 1)
        else .auditVerify d' 0
      return (.ack, s4.setSender sender otId next)
    ∑' x, (ProbOracleComp.runWith (idealPureOracle C) simComp ideal) x *
      recvSlotBudget κ
        (updateTrackSenderStep C (cap κ) κ sender otId sim x.1.2 (track sender otId)) ≤
      recvSlotBudget κ (track sender otId) := by
  intro j k r rBank simComp
  have hS0 := hInv.senderSlot sender hs otId hot
  have hidx : idx < numPairs κ := by simpa [hph] using hS0.idxBounds
  have hdec := decodePair_lt hidx
  have hOpen : (track sender otId).sOpenedCoin = idx := by simpa [hph] using hS0.sOpenedCoinEq
  have hIdxEq : pairIdx κ j k = idx := pairIdx_decodePair κ idx
  by_cases hFail : (track sender otId).rFailedAny = true
  · refine PMF.tsum_mul_le_of_support _ fun x _ => ?_
    simp [updateTrackSenderStep, hph, hr, recvSlotBudget, hFail]
  · have hNF : (track sender otId).rFailedAny = false := Bool.eq_false_iff.mpr hFail
    let bSide : Bool → Bool := fun side => (rBank.bits (bSlot (cap κ) κ otId j k side)).getD false
    let ySide : Bool → Bool := fun side => (rBank.bits (ySlot (cap κ) κ otId j k side)).getD false
    let safe : Bool → Bool := fun side => recvSideSafe sim (cap κ) κ sender otId j k side
    let phiB : ℝ≥0∞ := (2 : ℝ≥0∞)⁻¹ ^ (majThreshold κ - rBadCount κ (track sender otId))
    let phiJ : ℝ≥0∞ := if ((track sender otId).pivot j).isSome then 0
      else (2 : ℝ≥0∞)⁻¹ ^ (remFlip κ (track sender otId) j)
    let phiO : ℝ≥0∞ := ∑ j' ∈ (Finset.range (majWidth κ)).erase j,
      if ((track sender otId).pivot j').isSome then 0
      else (2 : ℝ≥0∞)⁻¹ ^ (remFlip κ (track sender otId) j')
    let term (audBad survBad safeSurv : Bool) : ℝ≥0∞ :=
      if audBad then 0
      else (if survBad then 2 * phiB else phiB) + (if safeSurv then 0 else 2 * phiJ) + phiO
    have hNoneIfUnsafe : ∀ side, safe side = false →
        sim.simABits sender otId (rotIdx κ j k side) (bSide side) = none := by
      intro side hU
      cases h : sim.simABits sender otId (rotIdx κ j k side) (bSide side) with
      | none => rfl
      | some v =>
        exfalso
        have hK := hInv.fotRel.simABitsKnown sender hs otId hot j hdec.1 k hdec.2 side (bSide side)
          (by simp [h])
        rcases hK with ⟨_, _, hRC⟩ | ⟨hlt, _⟩
        · have hS : safe side = true := by
            simp [safe, recvSideSafe, bSide, rBank, r, hRC]
          rw [hS] at hU; cases hU
        · rw [hIdxEq, hOpen] at hlt; omega
    have hNeRot : ∀ side : Bool, rotIdx κ j k (!side) ≠ rotIdx κ j k side := fun side h => by
      have h1 := congrArg (fun x => (decodeRot κ x).side) h
      rw [decodeRot_rotIdx hdec.2, decodeRot_rotIdx hdec.2] at h1
      cases side <;> cases h1
    have hNeSideSlots : [cSSlot (cap κ) κ otId j k] ≠ [a0Slot (cap κ) κ otId j k false] ∧
        [cSSlot (cap κ) κ otId j k] ≠ [a0Slot (cap κ) κ otId j k true] ∧
        [cSSlot (cap κ) κ otId j k] ≠ [a1Slot (cap κ) κ otId j k false] ∧
        [cSSlot (cap κ) κ otId j k] ≠ [a1Slot (cap κ) κ otId j k true] := by
      have hrot : ∀ side, rotIdx κ j k side < 2 * numPairs κ := fun side => by
        simpa [numRots] using rotIdx_lt hdec.1 hdec.2 side
      have hf := hrot false
      have ht := hrot true
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro h; have h1 := (List.cons.inj h).1; unfold cSSlot a0Slot at h1; omega
      · intro h; have h1 := (List.cons.inj h).1; unfold cSSlot a0Slot at h1; omega
      · intro h; have h1 := (List.cons.inj h).1; unfold cSSlot a1Slot at h1; omega
      · intro h; have h1 := (List.cons.inj h).1; unfold cSSlot a1Slot at h1; omega
    let evalSide : Bool → PMF Bool := fun side =>
      match sim.simABits sender otId (rotIdx κ j k side) (bSide side) with
      | some v => PMF.pure v
      | none => unifBool.eval
    have hExpBound : ∀ cS : Bool,
        let cBit := cS ^^ d.cRBits idx
        ∑' x, (ProbOracleComp.runWith (idealPureOracle C) (do
          let (a0, s1) ← ensureABit sender otId (rotIdx κ j k cBit) false sim
          let (a1, s2) ← ensureABit sender otId (rotIdx κ j k cBit) true s1
          let s3 ← if r ∈ C then
              (do
                let bSurv := (rBank.bits (bSlot (cap κ) κ otId j k (!cBit))).getD false
                let (_, s') ← ensureABit sender otId (rotIdx κ j k (!cBit)) bSurv s2
                pure s')
            else pure s2
          let s4 := ((s3.openSlot sender [cSSlot (cap κ) κ otId j k] cS).openSlot
            sender [a0Slot (cap κ) κ otId j k cBit] a0).openSlot
            sender [a1Slot (cap κ) κ otId j k cBit] a1
          let d' : SimSenderData := { d with cSBits := Function.update d.cSBits idx cS }
          let next := if idx + 1 < numPairs κ then SimSenderPhase.coinOpen d' (idx + 1)
            else .auditVerify d' 0
          return (ComOTNetR.ack, s4.setSender sender otId next)) ideal) x *
          recvSlotBudget κ
            (updateTrackSenderStep C (cap κ) κ sender otId sim x.1.2 (track sender otId)) ≤
        ∑' aAud, evalSide cBit aAud * ∑' aSurv, evalSide (!cBit) aSurv *
          term (ySide cBit != aAud) (ySide (!cBit) != aSurv) (safe (!cBit)) := by
      intro cS cBit
      have hr' : r ∈ C := hr
      simp only [hr', ↓reduceIte]
      have hStep1 : ∀ (a0 a1 : Bool) (s2 : ComOTSimState),
          s2.simABits sender otId (rotIdx κ j k cBit) (bSide cBit) =
            some (if bSide cBit then a1 else a0) →
          s2.simABits sender otId (rotIdx κ j k (!cBit)) (bSide (!cBit)) =
            sim.simABits sender otId (rotIdx κ j k (!cBit)) (bSide (!cBit)) →
          ∑' x, (ProbOracleComp.runWith (idealPureOracle C) (do
            let s3 ←
              (do
                let bSurv := (rBank.bits (bSlot (cap κ) κ otId j k (!cBit))).getD false
                let (_, s') ← ensureABit sender otId (rotIdx κ j k (!cBit)) bSurv s2
                pure s')
            let s4 := ((s3.openSlot sender [cSSlot (cap κ) κ otId j k] cS).openSlot
              sender [a0Slot (cap κ) κ otId j k cBit] a0).openSlot
              sender [a1Slot (cap κ) κ otId j k cBit] a1
            let d' : SimSenderData := { d with cSBits := Function.update d.cSBits idx cS }
            let next := if idx + 1 < numPairs κ then SimSenderPhase.coinOpen d' (idx + 1)
              else .auditVerify d' 0
            return (ComOTNetR.ack, s4.setSender sender otId next)) ideal) x *
            recvSlotBudget κ
              (updateTrackSenderStep C (cap κ) κ sender otId sim x.1.2 (track sender otId)) ≤
          ∑' aSurv, evalSide (!cBit) aSurv *
            term (ySide cBit != if bSide cBit then a1 else a0) (ySide (!cBit) != aSurv)
              (safe (!cBit)) := by
        intro a0 a1 s2 hAudS2 hSurvS2
        have hInner : ∀ (aSurv : Bool) (s3 : ComOTSimState),
            s3.simABits sender otId (rotIdx κ j k cBit) (bSide cBit) =
              some (if bSide cBit then a1 else a0) →
            s3.simABits sender otId (rotIdx κ j k (!cBit)) (bSide (!cBit)) = some aSurv →
            let s4 := ((s3.openSlot sender [cSSlot (cap κ) κ otId j k] cS).openSlot
              sender [a0Slot (cap κ) κ otId j k cBit] a0).openSlot
              sender [a1Slot (cap κ) κ otId j k cBit] a1
            let d' : SimSenderData := { d with cSBits := Function.update d.cSBits idx cS }
            let next := if idx + 1 < numPairs κ then SimSenderPhase.coinOpen d' (idx + 1)
              else .auditVerify d' 0
            recvSlotBudget κ (updateTrackSenderStep C (cap κ) κ sender otId sim
                (s4.setSender sender otId next) (track sender otId)) ≤
              term (ySide cBit != if bSide cBit then a1 else a0) (ySide (!cBit) != aSurv)
                (safe (!cBit)) := by
          intro aSurv s3 hA3 hS3 s4 d' next
          have hOpenCS : ((s4.setSender sender otId next).simHCom.hcom.bank sender).opened
              [cSSlot (cap κ) κ otId j k] = some cS := by
            have hne1 : [cSSlot (cap κ) κ otId j k] ≠ [a1Slot (cap κ) κ otId j k cBit] := by
              cases cBit with
              | false => exact hNeSideSlots.2.2.1
              | true => exact hNeSideSlots.2.2.2
            have hne0 : [cSSlot (cap κ) κ otId j k] ≠ [a0Slot (cap κ) κ otId j k cBit] := by
              cases cBit with
              | false => exact hNeSideSlots.1
              | true => exact hNeSideSlots.2.1
            simp [s4, ComOTSimState.setSender, ComOTSimState.openSlot, ComOTSimState.setBank,
              Function.update_of_ne hne1, Function.update_of_ne hne0]
          have hAB4 : (s4.setSender sender otId next).simABits = s3.simABits := rfl
          have hUpd : updateTrackSenderStep C (cap κ) κ sender otId sim
              (s4.setSender sender otId next) (track sender otId) =
              let tr1 : SlotTrack :=
                { track sender otId with
                  sCS := Function.update (track sender otId).sCS idx cS, sOpenedCoin := idx + 1 }
              { tr1 with
                rFailedAny := tr1.rFailedAny || (ySide cBit != if bSide cBit then a1 else a0)
                rBadBlock := if ySide (!cBit) != aSurv then Function.update tr1.rBadBlock j true
                  else tr1.rBadBlock
                pivot := if (tr1.pivot j).isNone && safe (!cBit) then
                    Function.update tr1.pivot j (some k)
                  else tr1.pivot } := by
            simp only [updateTrackSenderStep, hph, hOpenCS, Option.getD_some, hr, ↓reduceIte,
              hAB4, hA3, hS3, cBit, bSide, ySide, safe, rBank, r, j, k]
          rw [hUpd, ← hIdxEq]
          exact recvSlotBudget_coinOpen_bound hdec.1 hdec.2 (hIdxEq.symm ▸ hOpen) hNF
            (ySide cBit != if bSide cBit then a1 else a0) (ySide (!cBit) != aSurv) (safe (!cBit)) cS
        have hSurvS2' : s2.simABits sender otId (rotIdx κ j k (!cBit))
            ((rBank.bits (bSlot (cap κ) κ otId j k (!cBit))).getD false) =
            sim.simABits sender otId (rotIdx κ j k (!cBit)) (bSide (!cBit)) := hSurvS2
        simp only [ProbOracleComp.runWith_bind, runWith_ensureABit_val, hSurvS2']
        cases hS : sim.simABits sender otId (rotIdx κ j k (!cBit)) (bSide (!cBit)) with
        | some aSurv =>
          simp only [evalSide, hS, PMF.pure_bind, ProbOracleComp.runWith_pure, PMF.tsum_pure_mul]
          exact hInner aSurv s2 hAudS2 (hSurvS2.trans hS)
        | none =>
          simp only [evalSide, hS, PMF.bind_map, ProbOracleComp.runWith_pure,
            PMF.tsum_bind_mul, Function.comp_apply, PMF.tsum_pure_mul]
          refine tsum_le_tsum fun aSurv => mul_le_mul_of_nonneg_left ?_ zero_le
          exact hInner aSurv
            (s2.setABit sender otId (rotIdx κ j k (!cBit)) (bSide (!cBit)) aSurv)
            (by simp [ComOTSimState.setABit, Function.update_of_ne (hNeRot cBit).symm, hAudS2])
            (by simp [ComOTSimState.setABit])
      rw [ProbOracleComp.runWith_bind, runWith_ensureABit_val]
      have hBoth : ∀ (s1 : ComOTSimState) (a0 : Bool),
          s1.simABits sender otId (rotIdx κ j k cBit) false = some a0 →
          s1.simABits sender otId (rotIdx κ j k cBit) true =
            sim.simABits sender otId (rotIdx κ j k cBit) true →
          s1.simABits sender otId (rotIdx κ j k (!cBit)) (bSide (!cBit)) =
            sim.simABits sender otId (rotIdx κ j k (!cBit)) (bSide (!cBit)) →
          ∑' x, (ProbOracleComp.runWith (idealPureOracle C) (do
            let (a1, s2) ← ensureABit sender otId (rotIdx κ j k cBit) true s1
            let s3 ←
              (do
                let bSurv := (rBank.bits (bSlot (cap κ) κ otId j k (!cBit))).getD false
                let (_, s') ← ensureABit sender otId (rotIdx κ j k (!cBit)) bSurv s2
                pure s')
            let s4 := ((s3.openSlot sender [cSSlot (cap κ) κ otId j k] cS).openSlot
              sender [a0Slot (cap κ) κ otId j k cBit] a0).openSlot
              sender [a1Slot (cap κ) κ otId j k cBit] a1
            let d' : SimSenderData := { d with cSBits := Function.update d.cSBits idx cS }
            let next := if idx + 1 < numPairs κ then SimSenderPhase.coinOpen d' (idx + 1)
              else .auditVerify d' 0
            return (ComOTNetR.ack, s4.setSender sender otId next)) ideal) x *
            recvSlotBudget κ
              (updateTrackSenderStep C (cap κ) κ sender otId sim x.1.2 (track sender otId)) ≤
          if bSide cBit then
            ∑' a1, evalSide cBit a1 * ∑' aSurv, evalSide (!cBit) aSurv *
              term (ySide cBit != a1) (ySide (!cBit) != aSurv) (safe (!cBit))
          else
            ∑' aSurv, evalSide (!cBit) aSurv *
              term (ySide cBit != a0) (ySide (!cBit) != aSurv) (safe (!cBit)) := by
        intro s1 a0 h0 h1 hSurv1
        rw [ProbOracleComp.runWith_bind, runWith_ensureABit_val, h1]
        cases hT : sim.simABits sender otId (rotIdx κ j k cBit) true with
        | some a1 =>
          simp only [PMF.pure_bind]
          have hStep := hStep1 a0 a1 s1 (by cases hb : bSide cBit <;> simp [h0, h1, hT]) hSurv1
          cases hb : bSide cBit
          · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hStep ⊢; exact hStep
          · simp only [hb, ↓reduceIte, evalSide, hT, PMF.tsum_pure_mul] at hStep ⊢; exact hStep
        | none =>
          simp only [PMF.bind_map, PMF.tsum_bind_mul]
          cases hb : bSide cBit
          · simp only [Bool.false_eq_true, ↓reduceIte]
            refine PMF.tsum_mul_le_of_support _ fun a1 _ => ?_
            have hStep := hStep1 a0 a1 (s1.setABit sender otId (rotIdx κ j k cBit) true a1)
              (by simp [hb, ComOTSimState.setABit, h0])
              (by simp [ComOTSimState.setABit, Function.update_of_ne (hNeRot cBit), hSurv1])
            simp only [hb, Bool.false_eq_true, ↓reduceIte] at hStep ⊢; exact hStep
          · simp only [↓reduceIte, evalSide, hb, hT]
            refine tsum_le_tsum fun a1 => mul_le_mul_of_nonneg_left ?_ zero_le
            have hStep := hStep1 a0 a1 (s1.setABit sender otId (rotIdx κ j k cBit) true a1)
              (by simp [hb, ComOTSimState.setABit])
              (by simp [ComOTSimState.setABit, Function.update_of_ne (hNeRot cBit), hSurv1])
            simp only [hb, ↓reduceIte] at hStep ⊢; exact hStep
      cases hF : sim.simABits sender otId (rotIdx κ j k cBit) false with
      | some a0 =>
        simp only [PMF.pure_bind]
        have hB := hBoth sim a0 hF rfl rfl
        cases hb : bSide cBit
        · simp only [hb, Bool.false_eq_true, ↓reduceIte, evalSide, hF, PMF.tsum_pure_mul] at hB ⊢
          exact hB
        · simp only [hb, ↓reduceIte] at hB ⊢; exact hB
      | none =>
        simp only [PMF.bind_map, PMF.tsum_bind_mul]
        cases hb : bSide cBit
        · simp only [evalSide, hb, hF]
          refine tsum_le_tsum fun a0 => mul_le_mul_of_nonneg_left ?_ zero_le
          have hB := hBoth (sim.setABit sender otId (rotIdx κ j k cBit) false a0) a0
            (by simp [ComOTSimState.setABit])
            (by simp [ComOTSimState.setABit])
            (by simp [ComOTSimState.setABit, Function.update_of_ne (hNeRot cBit)])
          simp only [hb, Bool.false_eq_true, ↓reduceIte] at hB ⊢; exact hB
        · refine PMF.tsum_mul_le_of_support _ fun a0 _ => ?_
          have hB := hBoth (sim.setABit sender otId (rotIdx κ j k cBit) false a0) a0
            (by simp [ComOTSimState.setABit])
            (by simp [ComOTSimState.setABit])
            (by simp [ComOTSimState.setABit, Function.update_of_ne (hNeRot cBit)])
          simp only [hb, ↓reduceIte] at hB ⊢; exact hB
    have hSwapC : ∀ f : Bool → ℝ≥0∞,
        ∑' cS, unifBool.eval cS * f (cS ^^ d.cRBits idx) =
          (2 : ℝ≥0∞)⁻¹ * (f false + f true) := fun f => by
      rw [tsum_unifBool]; cases d.cRBits idx <;> simp [add_comm]
    rw [recvSlotBudget_decomp hdec.1 hNF]
    simp only [simComp, ProbOracleComp.runWith_sample_bind, PMF.tsum_bind_mul]
    calc ∑' cS, unifBool.eval cS * _
        ≤ ∑' cS, unifBool.eval cS *
            (∑' aAud, evalSide (cS ^^ d.cRBits idx) aAud *
              ∑' aSurv, evalSide (!(cS ^^ d.cRBits idx)) aSurv *
                term (ySide (cS ^^ d.cRBits idx) != aAud)
                  (ySide (!(cS ^^ d.cRBits idx)) != aSurv) (safe (!(cS ^^ d.cRBits idx)))) :=
          tsum_le_tsum fun cS => mul_le_mul_of_nonneg_left (hExpBound cS) zero_le
      _ = (2 : ℝ≥0∞)⁻¹ *
            ((∑' aF, evalSide false aF * ∑' aT, evalSide true aT *
                term (ySide false != aF) (ySide true != aT) (safe true)) +
             (∑' aT, evalSide true aT * ∑' aF, evalSide false aF *
                term (ySide true != aT) (ySide false != aF) (safe false))) :=
          hSwapC (fun cBit =>
            ∑' aAud, evalSide cBit aAud *
              ∑' aSurv, evalSide (!cBit) aSurv *
                term (ySide cBit != aAud) (ySide (!cBit) != aSurv) (safe (!cBit)))
      _ ≤ phiB + phiJ + phiO := by
        cases hSF : safe false with
        | true =>
          cases hST : safe true with
          | true =>
            have hComm : (∑' aT, evalSide true aT * ∑' aF, evalSide false aF *
                  term (ySide true != aT) (ySide false != aF) true) =
                ∑' aF, evalSide false aF * ∑' aT, evalSide true aT *
                  term (ySide true != aT) (ySide false != aF) true := by
              simp_rw [← ENNReal.tsum_mul_left]; rw [tsum_comm]
              congr 1; funext aF; congr 1; funext aT; ring
            rw [hComm, ← tsum_add, ← ENNReal.tsum_mul_left]
            have hPull : (∑' aF, (2 : ℝ≥0∞)⁻¹ *
                (evalSide false aF * ∑' aT, evalSide true aT *
                  term (ySide false != aF) (ySide true != aT) true +
                 evalSide false aF * ∑' aT, evalSide true aT *
                  term (ySide true != aT) (ySide false != aF) true)) =
                ∑' aF, evalSide false aF * ((2 : ℝ≥0∞)⁻¹ *
                  ((∑' aT, evalSide true aT *
                    term (ySide false != aF) (ySide true != aT) true) +
                   (∑' aT, evalSide true aT *
                    term (ySide true != aT) (ySide false != aF) true))) := by
              congr 1; funext aF; ring
            rw [hPull]
            refine PMF.tsum_mul_le_of_support (evalSide false) fun aF _ => ?_
            rw [← tsum_add, ← ENNReal.tsum_mul_left]
            have hPull2 : (∑' aT, (2 : ℝ≥0∞)⁻¹ *
                (evalSide true aT * term (ySide false != aF) (ySide true != aT) true +
                 evalSide true aT * term (ySide true != aT) (ySide false != aF) true)) =
                ∑' aT, evalSide true aT * ((2 : ℝ≥0∞)⁻¹ *
                  (term (ySide false != aF) (ySide true != aT) true +
                   term (ySide true != aT) (ySide false != aF) true)) := by
              congr 1; funext aT; ring
            rw [hPull2]
            refine PMF.tsum_mul_le_of_support (evalSide true) fun aT _ => ?_
            exact recv_avg_term_two phiB phiJ phiO (ySide false != aF) (ySide true != aT)
          | false =>
            have hET : evalSide true = unifBool.eval := by
              simp [evalSide, hNoneIfUnsafe true hST]
            rw [hET]
            simpa only [term, mul_add] using
              recv_avg_one_unsafe phiB phiJ phiO (evalSide false) (ySide false) (ySide true)
        | false =>
          cases hST : safe true with
          | true =>
            have hEF : evalSide false = unifBool.eval := by
              simp [evalSide, hNoneIfUnsafe false hSF]
            rw [hEF, add_comm]
            simpa only [term, mul_add] using
              recv_avg_one_unsafe phiB phiJ phiO (evalSide true) (ySide true) (ySide false)
          | false =>
            have hEF : evalSide false = unifBool.eval := by
              simp [evalSide, hNoneIfUnsafe false hSF]
            have hET : evalSide true = unifBool.eval := by
              simp [evalSide, hNoneIfUnsafe true hST]
            have hSwapB : ∀ (y : Bool) (g : Bool → ℝ≥0∞),
                ∑' a, unifBool.eval a * g (y != a) = (2 : ℝ≥0∞)⁻¹ * (g false + g true) := fun y g =>
                  by
              rw [tsum_unifBool]; cases y <;> simp [add_comm]
            have hIn : ∀ (y₁ y₂ a : Bool), ∑' b, unifBool.eval b *
                term (y₁ != a) (y₂ != b) false =
                (2 : ℝ≥0∞)⁻¹ * (term (y₁ != a) false false + term (y₁ != a) true false) :=
              fun y₁ y₂ a => hSwapB y₂ (fun b => term (y₁ != a) b false)
            rw [hEF, hET, mul_add]
            simp_rw [hIn]
            rw [hSwapB (ySide false) (fun b =>
              (2 : ℝ≥0∞)⁻¹ * (term b false false + term b true false)),
              hSwapB (ySide true) (fun b =>
                (2 : ℝ≥0∞)⁻¹ * (term b false false + term b true false))]
            exact recv_avg_term_eight phiB phiJ phiO

/-! ### Supermartingale 2: corrupt sender at `coinSend` -/

private theorem send_avg_nat_bound (d00 d01 d10 d11 : Bool) :
    let w (audDis survInc : Bool) : ℕ := if audDis then 0 else if survInc then 4 else 3
    w d00 (d10 || d11) + w d01 (d10 || d11) + w d10 (d00 || d01) + w d11 (d00 || d01) ≤ 12 := by
  cases d00 <;> cases d01 <;> cases d10 <;> cases d11 <;> decide

private theorem supermartingale_coinSend_send {C : Finset (Fin 2)} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    (_hInv : GoodInv C cap otCap κ sim ideal track) {sender : Fin 2} (hs : sender ∈ C)
    (_hr : (1 - sender) ∉ C) {otId : ℕ} (_hot : otId < otCap κ) {d : SimRecvData} {idx : ℕ}
    (hph : sim.simRecv sender otId = .coinSend d idx) :
    let simComp : ProbOracleComp FComOTRoutedSpec (ComOTNetR × ComOTSimState) := do
      let cR ← ProbOracleComp.sample unifBool
      let bAud ← if sender ∈ C then ProbOracleComp.sample unifBool else pure false
      let d' : SimRecvData :=
        { d with cRBits := Function.update d.cRBits idx cR,
                 audBBits := Function.update d.audBBits idx bAud }
      let next := if idx + 1 < numPairs κ then SimRecvPhase.coinSend d' (idx + 1)
        else .auditStep d' 0
      return (.coinR (some cR), (sim.setCoinR sender otId idx cR).setRecv sender otId next)
    ∑' x, (ProbOracleComp.runWith (idealPureOracle C) simComp ideal) x *
      sendSlotBudget κ
        (updateTrackRecvStep C (cap κ) κ sender otId sim x.1.2 (track sender otId)) ≤
      sendSlotBudget κ (track sender otId) := by
  intro simComp
  let j := (decodePair κ idx).1
  let k := (decodePair κ idx).2
  let cSCom := ((sim.simHCom.hcom.bank sender).bits (cSSlot (cap κ) κ otId j k)).getD false
  by_cases hFail : (track sender otId).sFailedAny = true
  · refine PMF.tsum_mul_le_of_support _ fun x _ => ?_
    simp [updateTrackRecvStep, hph, hs, sendSlotBudget, hFail]
  · have hNF : (track sender otId).sFailedAny = false := Bool.eq_false_iff.mpr hFail
    let dDis (side β : Bool) : Bool := sideDisagree sim (cap κ) κ sender otId j k side β
    have hCons : ∀ side, (!sideConsistent sim (cap κ) κ sender otId j k side) =
        (dDis side false || dDis side true) := fun side => by
      unfold sideConsistent dDis; cases sideDisagree sim (cap κ) κ sender otId j k side false <;>
        cases sideDisagree sim (cap κ) κ sender otId j k side true <;> rfl
    have hTrackOf : ∀ (cR bAud : Bool),
        let d' : SimRecvData :=
          { d with cRBits := Function.update d.cRBits idx cR,
                   audBBits := Function.update d.audBBits idx bAud }
        let next := if idx + 1 < numPairs κ then SimRecvPhase.coinSend d' (idx + 1)
          else .auditStep d' 0
        let sim' := (sim.setCoinR sender otId idx cR).setRecv sender otId next
        let cBit := cSCom ^^ cR
        updateTrackRecvStep C (cap κ) κ sender otId sim sim' (track sender otId) =
          { track sender otId with
            rCoinSent := idx + 1
            rAudSide := Function.update (track sender otId).rAudSide idx cBit
            rAudB := Function.update (track sender otId).rAudB idx bAud
            sFailedAny := dDis cBit bAud
            sBadBlock := if dDis (!cBit) false || dDis (!cBit) true then
                Function.update (track sender otId).sBadBlock j true
              else (track sender otId).sBadBlock } := fun cR bAud => by
      intro d' next sim' cBit
      have hD_j : idx / privRep κ = j := rfl
      have hD_k : idx % privRep κ = k := rfl
      simp only [updateTrackRecvStep, hph, hs, ↓reduceIte, hD_j, hD_k, sim',
        ComOTSimState.setRecv, ComOTSimState.setCoinR, Function.update_self, Option.getD_some,
        hNF, Bool.false_or, hCons, dDis, cSCom, cBit]
      dsimp only [next]; split_ifs <;> simp only [d', Function.update_self]
    dsimp only [simComp]
    rw [ProbOracleComp.runWith_sample_bind, PMF.tsum_bind_mul]
    simp only [hs, ↓reduceIte, ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_pure,
      PMF.tsum_bind_mul, PMF.tsum_pure_mul, hTrackOf]
    cases hRem : majThreshold κ - sBadCount κ (track sender otId) with
    | zero =>
      simp only [sendSlotBudget, hNF, Bool.false_eq_true, ↓reduceIte, hRem, pow_zero]
      refine PMF.tsum_mul_le_of_support _ fun cR _ => PMF.tsum_mul_le_of_support _ fun bAud _ => ?_
      split_ifs <;>
        first | exact zero_le | exact pow_le_one' (ENNReal.div_le_of_le_mul (by norm_num)) _
    | succ m =>
      have hStepLe : ∀ (cBit bAud : Bool),
          sendSlotBudget κ
            { track sender otId with
              rCoinSent := idx + 1
              rAudSide := Function.update (track sender otId).rAudSide idx cBit
              rAudB := Function.update (track sender otId).rAudB idx bAud
              sFailedAny := dDis cBit bAud
              sBadBlock := if dDis (!cBit) false || dDis (!cBit) true then
                  Function.update (track sender otId).sBadBlock j true
                else (track sender otId).sBadBlock } ≤
            (((if dDis cBit bAud then 0
               else if dDis (!cBit) false || dDis (!cBit) true then 4 else 3 : ℕ) : ℝ≥0∞) / 4) *
              ((3 : ℝ≥0∞) / 4) ^ m := by
        intro cBit bAud
        cases hD : dDis cBit bAud
        · cases hI : (dDis (!cBit) false || dDis (!cBit) true)
          · simp only [sendSlotBudget, Bool.false_eq_true, ↓reduceIte, Nat.cast_ofNat]
            change ((3 : ℝ≥0∞) / 4) ^ (majThreshold κ - sBadCount κ (track sender otId)) ≤ _
            rw [hRem, pow_succ']
          · simp only [sendSlotBudget, Bool.false_eq_true, ↓reduceIte, Nat.cast_ofNat,
              ENNReal.div_self (by norm_num : (4 : ℝ≥0∞) ≠ 0) (by norm_num), one_mul]
            have hCard := filter_card_update_true_le (m := majWidth κ) (j := j)
              (track sender otId).sBadBlock
            have hSub : m ≤ majThreshold κ - ((Finset.range (majWidth κ)).filter
                fun i => Function.update (track sender otId).sBadBlock j true i = true).card := by
              unfold sBadCount at hRem; omega
            exact pow_le_pow_of_le_one zero_le
              (by rw [ENNReal.div_le_iff (by norm_num) (by norm_num)]; norm_num) hSub
        · simp [sendSlotBudget]
      have hSwapC : ∀ f : Bool → ℝ≥0∞,
          ∑' cR, unifBool.eval cR * f (cSCom ^^ cR) = (2 : ℝ≥0∞)⁻¹ * (f false + f true) := fun f =>
            by
        rw [tsum_unifBool]; cases cSCom <;> simp [add_comm]
      let w (audDis survInc : Bool) : ℕ := if audDis then 0 else if survInc then 4 else 3
      calc ∑' cR, unifBool.eval cR * ∑' bAud, unifBool.eval bAud * _
          ≤ ∑' cR, unifBool.eval cR * ∑' bAud, unifBool.eval bAud *
              (((w (dDis (cSCom ^^ cR) bAud)
                (dDis (!(cSCom ^^ cR)) false || dDis (!(cSCom ^^ cR)) true) : ℕ) : ℝ≥0∞) / 4 *
                ((3 : ℝ≥0∞) / 4) ^ m) :=
            tsum_le_tsum fun cR => mul_le_mul_of_nonneg_left
              (tsum_le_tsum fun bAud => mul_le_mul_of_nonneg_left
                (hStepLe (cSCom ^^ cR) bAud) zero_le) zero_le
        _ = (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹ *
              (((((w (dDis false false) (dDis true false || dDis true true) +
                  w (dDis false true) (dDis true false || dDis true true) +
                  w (dDis true false) (dDis false false || dDis false true) +
                  w (dDis true true) (dDis false false || dDis false true) : ℕ) : ℝ≥0∞) / 4) *
                ((3 : ℝ≥0∞) / 4) ^ m))) := by
            have hIn : ∀ cR, ∑' bAud, unifBool.eval bAud *
                (((w (dDis (cSCom ^^ cR) bAud)
                  (dDis (!(cSCom ^^ cR)) false || dDis (!(cSCom ^^ cR)) true) : ℕ) : ℝ≥0∞) / 4 *
                  ((3 : ℝ≥0∞) / 4) ^ m) =
                (2 : ℝ≥0∞)⁻¹ *
                  ((((w (dDis (cSCom ^^ cR) false)
                    (dDis (!(cSCom ^^ cR)) false || dDis (!(cSCom ^^ cR)) true) : ℕ) : ℝ≥0∞) / 4 *
                    ((3 : ℝ≥0∞) / 4) ^ m) +
                   (((w (dDis (cSCom ^^ cR) true)
                    (dDis (!(cSCom ^^ cR)) false || dDis (!(cSCom ^^ cR)) true) : ℕ) : ℝ≥0∞) / 4 *
                    ((3 : ℝ≥0∞) / 4) ^ m)) := fun cR => tsum_unifBool _
            simp_rw [hIn]
            rw [hSwapC (fun cBit => (2 : ℝ≥0∞)⁻¹ *
              (((w (dDis cBit false) (dDis (!cBit) false || dDis (!cBit) true) : ℕ) : ℝ≥0∞) / 4 *
                ((3 : ℝ≥0∞) / 4) ^ m +
               ((w (dDis cBit true) (dDis (!cBit) false || dDis (!cBit) true) : ℕ) : ℝ≥0∞) / 4 *
                ((3 : ℝ≥0∞) / 4) ^ m))]
            simp only [Bool.not_false, Bool.not_true, Nat.cast_add, div_eq_mul_inv]
            ring
        _ ≤ (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹ * (((12 : ℝ≥0∞) / 4) * ((3 : ℝ≥0∞) / 4) ^ m)) := by
            gcongr
            exact_mod_cast send_avg_nat_bound (dDis false false) (dDis false true)
              (dDis true false) (dDis true true)
        _ = ((3 : ℝ≥0∞) / 4) ^ (m + 1) := by
            have hC : (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹ * ((12 : ℝ≥0∞) / 4)) = (3 : ℝ≥0∞) / 4 := by
              rw [div_eq_mul_inv, div_eq_mul_inv, show (12 : ℝ≥0∞) = 3 * 4 by norm_num,
                mul_assoc (3 : ℝ≥0∞), ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one,
                show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
                ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
              ring
            rw [show (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹ * ((12 : ℝ≥0∞) / 4 * ((3 : ℝ≥0∞) / 4) ^ m)) =
                  (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹ * ((12 : ℝ≥0∞) / 4)) * ((3 : ℝ≥0∞) / 4) ^ m by ring,
              hC, pow_succ']
        _ = sendSlotBudget κ (track sender otId) := by
            simp [sendSlotBudget, hNF, hRem]

/-! ### Non-flip track invariance and global 1-step expectation bound -/

private theorem slotBudget_eq_of_fields {C : Finset (Fin 2)} {κ : ℕ} {sender : Fin 2}
    {tr₁ tr₂ : SlotTrack}
    (h1 : tr₁.rFailedAny = tr₂.rFailedAny) (h2 : tr₁.rBadBlock = tr₂.rBadBlock)
    (h3 : tr₁.pivot = tr₂.pivot) (h4 : tr₁.sOpenedCoin = tr₂.sOpenedCoin)
    (h5 : tr₁.sFailedAny = tr₂.sFailedAny) (h6 : tr₁.sBadBlock = tr₂.sBadBlock) :
    slotBudget C κ sender tr₁ = slotBudget C κ sender tr₂ := by
  simp only [slotBudget, recvSlotBudget, sendSlotBudget, rBadCount, sBadCount, remFlip,
    h1, h2, h3, h4, h5, h6]

private theorem midBudget_step_outer_slot {cap otCap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sim : ComOTSimState} {ideal : ComOTState} {track : MidTrack}
    {nq : ComOTNetQ} {sender : Fin 2} {otId : ℕ} (hot : otId < otCap κ)
    {body : ProbOracleComp FComOTRoutedSpec (ComOTNetR × ComOTSimState)}
    (hSimMap : (((comOTSim cap otCap κ C).handle (.inr (.outer nq))).run sim) =
      (fun p : ComOTNetR × ComOTSimState => (Sum.inr (Sum.inl p.1), p.2)) <$> body)
    {slotF : ComOTSimState → SlotTrack}
    (hTr : ∀ s', updateTrack C (cap κ) (otCap κ) κ (.inr (.outer nq)) sim s' track =
      track.set sender otId (slotF s'))
    (hSlot : ∑' x, (ProbOracleComp.runWith (idealPureOracle C) body ideal) x *
        slotBudget C κ sender (slotF x.1.2) ≤ slotBudget C κ sender (track sender otId)) :
    ∑' x, (ProbOracleComp.runWith (idealPureOracle C)
        (((comOTSim cap otCap κ C).handle (.inr (.outer nq))).run sim) ideal) x *
      midBudget otCap κ C
        (.good x.1.2 x.2 (updateTrack C (cap κ) (otCap κ) κ (.inr (.outer nq)) sim x.1.2 track)) ≤
      midBudget otCap κ C (.good sim ideal track) := by
  have hRunEq : ProbOracleComp.runWith (idealPureOracle C)
      (((comOTSim cap otCap κ C).handle (.inr (.outer nq))).run sim) ideal =
      (ProbOracleComp.runWith (idealPureOracle C) body ideal).map
        (fun x => ((Sum.inr (Sum.inl x.1.1), x.1.2), x.2)) := by
    erw [hSimMap, ProbOracleComp.runWith_map]; rfl
  erw [hRunEq, PMF.tsum_map_mul]
  have hB : ∀ x : (ComOTNetR × ComOTSimState) × ComOTState,
      midBudget otCap κ C (.good x.1.2 x.2
        (updateTrack C (cap κ) (otCap κ) κ (.inr (.outer nq)) sim x.1.2 track)) =
      (∑ s ∈ Finset.univ.erase sender, ∑ ot ∈ Finset.range (otCap κ),
        slotBudget C κ s (track s ot)) +
      (∑ ot ∈ (Finset.range (otCap κ)).erase otId,
        slotBudget C κ sender (track sender ot)) +
      slotBudget C κ sender (slotF x.1.2) := fun x => by
    rw [hTr x.1.2, midBudget_set_eq hot]
  have hMul : ∀ (p a b c : ℝ≥0∞), p * (a + b + c) = p * a + p * b + p * c := fun p a b c => by
    rw [mul_add, mul_add]
  simp_rw [hB, hMul]
  rw [tsum_add, tsum_add, PMF.tsum_mul_const, PMF.tsum_mul_const]
  have hCur := midBudget_set_eq (C := C) (sim' := sim) (ideal' := ideal) (track := track)
    (sender := sender) (otId := otId) hot (track sender otId)
  rw [MidTrack.set_self_eq] at hCur
  rw [hCur]
  exact add_le_add le_rfl hSlot

private theorem midBudget_step_expect_le (cap otCap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (nq : RoutedNetQ 2 ComOTInput ComOTFullNetQ) (sim : ComOTSimState) (ideal : ComOTState)
    (track : MidTrack) (hInv : GoodInv C cap otCap κ sim ideal track) :
    ∑' x, (ProbOracleComp.runWith (idealPureOracle C)
        (((comOTSim cap otCap κ C).handle nq).run sim) ideal) x *
      midBudget otCap κ C
        (.good x.1.2 x.2 (updateTrack C (cap κ) (otCap κ) κ nq sim x.1.2 track)) ≤
      midBudget otCap κ C (.good sim ideal track) := by
  have hConstTr : ∀ (hEq : ∀ x : (RoutedNetR ComOTOutput ComOTFullNetR × ComOTSimState) ×
      ComOTState,
      midBudget otCap κ C
        (.good x.1.2 x.2 (updateTrack C (cap κ) (otCap κ) κ nq sim x.1.2 track)) =
      midBudget otCap κ C (.good sim ideal track)),
      ∑' x, (ProbOracleComp.runWith (idealPureOracle C)
          (((comOTSim cap otCap κ C).handle nq).run sim) ideal) x *
        midBudget otCap κ C
          (.good x.1.2 x.2 (updateTrack C (cap κ) (otCap κ) κ nq sim x.1.2 track)) ≤
        midBudget otCap κ C (.good sim ideal track) := fun hEq =>
    PMF.tsum_mul_le_of_support _ fun x _ => (hEq x).le
  rcases nq with ⟨i, x⟩ | nq
  · exact hConstTr fun _ => rfl
  · rcases nq with nq | sq
    · cases nq with
      | senderStep sender otId =>
        by_cases hActive : sender ∉ C ∧ (1 - sender) ∈ C ∧ otId < otCap κ
        · rcases hActive with ⟨hs, hr, hot⟩
          obtain ⟨s1, hSyncRun, hInv1, _, _, _⟩ := runWith_simSyncOT_realOf hInv sender otId
          have hTrSync : ∀ s', updateTrack C (cap κ) (otCap κ) κ
              (.inr (.outer (.senderStep sender otId))) sim s' track =
              track.set sender otId
                (updateTrackSenderStep C (cap κ) κ sender otId s1 s' (track sender otId)) :=
            fun s' => by
              rw [updateTrack_simSyncOT_eq hInv hSyncRun (.senderStep sender otId) (Or.inl rfl)]
              simp [updateTrack, hs, hot]
          refine midBudget_step_outer_slot hot
            (body := simHandleSenderStep C (cap κ) (otCap κ) κ sender otId sim)
            (by change (fun p : ComOTNetR × ComOTSimState => (Sum.inr (Sum.inl p.1), p.2)) <$>
                  (if sender ∈ C then pure (.ack, sim)
                   else simHandleSenderStep C (cap κ) (otCap κ) κ sender otId sim) = _
                simp [hs])
            hTrSync ?_
          simp only [simHandleSenderStep, ProbOracleComp.runWith_bind, hSyncRun, PMF.pure_bind]
          cases hph : s1.simSender sender otId with
          | coinOpen d idx =>
            simp only [slotBudget, hs, hr, not_false_eq_true, and_self, ↓reduceIte]
            have hSup := supermartingale_coinOpen_recv hInv1 hs hr hot hph
            dsimp only [decodePair] at hSup
            simpa only [hr, ↓reduceIte] using hSup
          | _ =>
            refine PMF.tsum_mul_le_of_support _ fun x _ => le_of_eq ?_
            refine slotBudget_eq_of_fields ?_ ?_ ?_ ?_ ?_ ?_ <;>
              (simp only [updateTrackSenderStep, hph]; repeat (first | rfl | split))
        · refine hConstTr fun x => ?_
          by_cases hSO : sender ∉ C ∧ otId < otCap κ
          · have hrNC : (1 - sender) ∉ C := fun h => hActive ⟨hSO.1, h, hSO.2⟩
            simp only [updateTrack, hSO.1, not_false_eq_true, hSO.2, and_self, ↓reduceIte]
            rw [midBudget_set_eq hSO.2]
            have hCur := midBudget_set_eq (C := C) (sim' := sim) (ideal' := ideal) (track := track)
              (sender := sender) (otId := otId) hSO.2 (track sender otId)
            rw [MidTrack.set_self_eq] at hCur; rw [hCur]
            congr 1; simp [slotBudget, hSO.1, hrNC]
          · simp only [updateTrack, hSO, ↓reduceIte]; rfl
      | deliverCoinR sender otId bit =>
        refine hConstTr fun x => ?_
        by_cases hSO : sender ∉ C ∧ otId < otCap κ
        · simp only [updateTrack, hSO.1, not_false_eq_true, hSO.2, and_self, ↓reduceIte]
          cases sim.simSender sender otId <;> try rfl
          dsimp only; split_ifs <;> first
            | rfl
            | (rw [midBudget_set_eq hSO.2]
               have hCur := midBudget_set_eq (C := C) (sim' := sim) (ideal' := ideal)
                 (track := track) (sender := sender) (otId := otId) hSO.2 (track sender otId)
               rw [MidTrack.set_self_eq] at hCur; rw [hCur]; rfl)
        · simp only [updateTrack, hSO, ↓reduceIte]; rfl
      | deliverD sender otId slotC =>
        refine hConstTr fun x => ?_
        by_cases hSO : sender ∉ C ∧ otId < otCap κ
        · simp only [updateTrack, hSO.1, not_false_eq_true, hSO.2, and_self, ↓reduceIte]
          cases sim.simSender sender otId <;> try rfl
          cases x.1.2.simSender sender otId <;> try rfl
          rw [midBudget_set_eq hSO.2]
          have hCur := midBudget_set_eq (C := C) (sim' := sim) (ideal' := ideal) (track := track)
            (sender := sender) (otId := otId) hSO.2 (track sender otId)
          rw [MidTrack.set_self_eq] at hCur; rw [hCur]; rfl
        · simp only [updateTrack, hSO, ↓reduceIte]; rfl
      | recvStep sender otId =>
        by_cases hActive : sender ∈ C ∧ (1 - sender) ∉ C ∧ otId < otCap κ
        · rcases hActive with ⟨hs, hr, hot⟩
          obtain ⟨s1, hSyncRun, hInv1, _, _, _⟩ := runWith_simSyncOT_realOf hInv sender otId
          have hTrSync : ∀ s', updateTrack C (cap κ) (otCap κ) κ
              (.inr (.outer (.recvStep sender otId))) sim s' track =
              track.set sender otId
                (updateTrackRecvStep C (cap κ) κ sender otId s1 s' (track sender otId)) :=
            fun s' => by
              rw [updateTrack_simSyncOT_eq hInv hSyncRun (.recvStep sender otId)
                (Or.inr (Or.inr (Or.inr (Or.inl rfl))))]
              simp [updateTrack, hr, hot]
          refine midBudget_step_outer_slot hot
            (body := simHandleRecvStep C (cap κ) (otCap κ) κ sender otId sim)
            (by change (fun p : ComOTNetR × ComOTSimState => (Sum.inr (Sum.inl p.1), p.2)) <$>
                  (if (1 - sender) ∈ C then pure (.ack, sim)
                   else simHandleRecvStep C (cap κ) (otCap κ) κ sender otId sim) = _
                simp [hr])
            hTrSync ?_
          simp only [simHandleRecvStep, ProbOracleComp.runWith_bind, hSyncRun, PMF.pure_bind]
          cases hph : s1.simRecv sender otId with
          | coinSend d idx =>
            simp only [slotBudget, hs, hr, not_true_eq_false, not_false_eq_true, and_self,
              ↓reduceIte]
            have hSup := supermartingale_coinSend_send hInv1 hs hr hot hph
            dsimp only at hSup
            simpa only [hs, ↓reduceIte] using hSup
          | _ =>
            refine PMF.tsum_mul_le_of_support _ fun x _ => le_of_eq ?_
            refine slotBudget_eq_of_fields ?_ ?_ ?_ ?_ ?_ ?_ <;>
              (simp only [updateTrackRecvStep, hph, hs, not_true_eq_false, ↓reduceIte]
               repeat (first | rfl | split))
        · refine hConstTr fun x => ?_
          by_cases hRO : (1 - sender) ∉ C ∧ otId < otCap κ
          · have hsNC : sender ∉ C := fun h => hActive ⟨h, hRO.1, hRO.2⟩
            simp only [updateTrack, hRO.1, not_false_eq_true, hRO.2, and_self, ↓reduceIte]
            rw [midBudget_set_eq hRO.2]
            have hCur := midBudget_set_eq (C := C) (sim' := sim) (ideal' := ideal) (track := track)
              (sender := sender) (otId := otId) hRO.2 (track sender otId)
            rw [MidTrack.set_self_eq] at hCur; rw [hCur]
            congr 1; simp [slotBudget, hsNC, hRO.1]
          · simp only [updateTrack, hRO, ↓reduceIte]; rfl
      | recvFinish _ _ _ _ => exact hConstTr fun _ => rfl
    · exact hConstTr fun _ => rfl

/-! ### Hop 2 master closeness theorem (`closeTo_mid_ideal_budget`) -/

private def Hop2Rel (C : Finset (Fin 2)) (cap otCap : ℕ → ℕ) (κ : ℕ) :
    MidState → (ComOTSimState × ComOTState) → Prop
  | .escaped _, _ => True
  | .good sim ideal track, (sim₂, ideal₂) =>
    sim = sim₂ ∧ ideal = ideal₂ ∧ GoodInv C cap otCap κ sim ideal track

private theorem one_le_midBudget_of_shouldEscape {C : Finset (Fin 2)} {otCap : ℕ → ℕ} {κ : ℕ}
    {nq : RoutedNetQ 2 ComOTInput ComOTFullNetQ} {sim sim' : ComOTSimState} {ideal' : ComOTState}
    {track' : MidTrack} (hEsc : shouldEscape C (otCap κ) κ nq sim track' = true) :
    1 ≤ midBudget otCap κ C (.good sim' ideal' track') := by
  have hSingle : ∀ (sender : Fin 2) (otId : ℕ), otId < otCap κ →
      1 ≤ slotBudget C κ sender (track' sender otId) →
      1 ≤ midBudget otCap κ C (.good sim' ideal' track') := fun sender otId hot h1 => by
    dsimp only [midBudget]
    have hIn : slotBudget C κ sender (track' sender otId) ≤
        ∑ ot ∈ Finset.range (otCap κ), slotBudget C κ sender (track' sender ot) :=
      Finset.single_le_sum (f := fun ot => slotBudget C κ sender (track' sender ot))
        (fun _ _ => zero_le) (Finset.mem_range.mpr hot)
    have hOut : (∑ ot ∈ Finset.range (otCap κ), slotBudget C κ sender (track' sender ot)) ≤
        ∑ s : Fin 2, ∑ ot ∈ Finset.range (otCap κ), slotBudget C κ s (track' s ot) :=
      Finset.single_le_sum
        (f := fun s => ∑ ot ∈ Finset.range (otCap κ), slotBudget C κ s (track' s ot))
        (fun _ _ => zero_le) (Finset.mem_univ sender)
    exact h1.trans (hIn.trans hOut)
  rcases nq with _ | nq
  · simp [shouldEscape] at hEsc
  · rcases nq with nq | _
    · cases nq with
      | senderStep sender otId =>
        simp only [shouldEscape] at hEsc
        split_ifs at hEsc with hCond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
        cases hph : sim.simSender sender otId with
        | coinOpen d idx =>
          simp only [hph] at hEsc
          refine hSingle sender otId hCond.2 ?_
          simp only [slotBudget, hCond.1.1, hCond.1.2, not_false_eq_true, and_self, ↓reduceIte]
          exact one_le_recvSlotBudget_of_escape hEsc
        | _ => simp [hph] at hEsc
      | recvStep sender otId =>
        simp only [shouldEscape] at hEsc
        split_ifs at hEsc with hCond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
        cases hph : sim.simRecv sender otId with
        | coinSend d idx =>
          simp only [hph] at hEsc
          refine hSingle sender otId hCond.2 ?_
          simp only [slotBudget, hCond.1.1, hCond.1.2, not_true_eq_false, ↓reduceIte,
            not_false_eq_true, and_self]
          exact one_le_sendSlotBudget_of_escape hEsc
        | _ => simp [hph] at hEsc
      | deliverCoinR _ _ _ | deliverD _ _ _ | recvFinish _ _ _ _ => simp [shouldEscape] at hEsc
    · simp [shouldEscape] at hEsc

/-- **Hop 2 (`closeTo_mid_ideal_budget`):** for every static corruption set `C ⊆ Fin 2`, security
parameter `κ`, and arbitrary environment program `prog`, `midMachine cap otCap κ C` is within
`midBudget otCap κ C (MidState.init cap otCap κ)` statistical distance of the ideal execution
`fComOT ∘ comOTSim`. -/
private theorem closeTo_mid_ideal_budget {α : Type} (cap otCap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (prog : ProbOracleComp
      (execSpec 2 ComOTInput ComOTOutput
        (RoutedNetQ 2 ComOTInput ComOTFullNetQ) (RoutedNetR ComOTOutput ComOTFullNetR)) α) :
    CloseTo ((midMachine cap otCap κ C).run prog).eval
      ((execMachine (fComOT cap otCap).toProtocol (comOTSim cap otCap) κ C).run prog).eval
      (midBudget otCap κ C (MidState.init cap otCap κ)) := by
  refine Machine.closeTo_eval_run (midMachine cap otCap κ C)
    (execMachine (fComOT cap otCap).toProtocol (comOTSim cap otCap) κ C)
    (Hop2Rel C cap otCap κ) (midBudget otCap κ C)
    (midBudget otCap κ C (MidState.init cap otCap κ)) prog ?_ ?_
  · intro k₁ k₂ hk
    have hInit1 : (midMachine cap otCap κ C).init.eval = PMF.pure (MidState.init cap otCap κ) := by
      simp [midMachine, ProbComp.eval_pure]
    have hInit2 : (execMachine (fComOT cap otCap).toProtocol (comOTSim cap otCap) κ C).init.eval =
        PMF.pure ({ simHCom := HComAndState.init (comOTExtCap cap otCap κ) },
          ComOTState.init (cap κ) (otCap κ)) := by
      simp [execMachine, Machine.comp, liftAdversary, Machine.liftRight, comOTSim, corruptRouter,
        fComOT, IdealFunctionality.toProtocol, ProbComp.eval_pure]
    erw [hInit1, hInit2, PMF.pure_bind, PMF.pure_bind]
    exact hk _ _ ⟨rfl, rfl, midInv_init cap otCap κ C⟩
  · intro q st₁ st₂ k₁ k₂ hR hk
    cases st₁ with
    | escaped real =>
      exact closeTo_le_one _ _
    | good sim ideal track =>
      rcases st₂ with ⟨sim₂, ideal₂⟩
      rcases hR with ⟨rfl, rfl, hInv⟩
      rcases q with ⟨i, x⟩ | nq
      · erw [closeEval_execMachine_ideal_inl]
        by_cases hi : i ∈ C
        · simp only [midMachine, hi, ↓reduceIte, StateT.run, Machine.closeEval_pure]
          erw [PMF.pure_bind, PMF.pure_bind]
          exact hk none (.good sim ideal track) (sim, ideal) ⟨rfl, rfl, hInv⟩
        · simp only [midMachine, hi, ↓reduceIte, StateT.run, Machine.closeEval_pure, fComOT,
            ProbComp.eval_pure, PMF.pure_map]
          erw [PMF.pure_bind, PMF.pure_bind]
          have hInv' : GoodInv C cap otCap κ sim (ideal.stepInput i x).2 track := by
            have hM := midInv_step cap otCap κ C (.inl (i, x)) (.good sim ideal track) hInv
              ((ideal.stepInput i x).1, .good sim (ideal.stepInput i x).2 track)
              (by simp only [midMachine, hi, ↓reduceIte, StateT.run, Machine.closeEval_pure,
                    PMF.support_pure]; exact Set.mem_singleton _)
            exact hM
          exact hk _ (.good sim (ideal.stepInput i x).2 track) (sim, (ideal.stepInput i x).2)
            ⟨rfl, rfl, hInv'⟩
      · erw [closeEval_execMachine_ideal_inr]
        rw [idealNetOracle_fComOT]
        erw [PMF.bind_map]
        have hMid : Machine.closeEval (((midMachine cap otCap κ C).handle (.inr nq)).run
            (.good sim ideal track)) =
            (ProbOracleComp.runWith (idealPureOracle C)
              (((comOTSim cap otCap κ C).handle nq).run sim) ideal).bind
              (fun (x : (RoutedNetR ComOTOutput ComOTFullNetR × ComOTSimState) × ComOTState) =>
                let track' := updateTrack C (cap κ) (otCap κ) κ nq sim x.1.2 track
                if shouldEscape C (otCap κ) κ nq sim track' then
                  (PMF.uniformOfFintype (FullTape (otCap κ) κ)).map fun τ =>
                    (x.1.1, MidState.escaped (realOf C (cap κ) (otCap κ) κ x.1.2 x.2 track' τ))
                else PMF.pure (x.1.1, MidState.good x.1.2 x.2 track')) := by
          erw [Machine.closeEval_sample, ProbComp.eval_bind, eval_runWithIdealPure]
          congr 1; funext ⟨⟨r, (sim' : ComOTSimState)⟩, ideal'⟩
          dsimp only; split_ifs
          · erw [ProbComp.eval_bind, ProbComp.eval_uniform]
            erw [← PMF.bind_pure_comp]
            exact congrArg _ (funext fun τ => ProbComp.eval_pure _)
          · exact ProbComp.eval_pure _
        erw [hMid, PMF.bind_bind]
        refine closeTo_bind_expect _
          (δ := fun (x : (RoutedNetR ComOTOutput ComOTFullNetR × ComOTSimState) × ComOTState) =>
            midBudget otCap κ C
              (.good x.1.2 x.2 (updateTrack C (cap κ) (otCap κ) κ nq sim x.1.2 track)))
          (fun x hx => ?_) (midBudget_step_expect_le cap otCap κ C nq sim ideal track hInv)
        dsimp only
        cases hEsc : shouldEscape C (otCap κ) κ nq sim
            (updateTrack C (cap κ) (otCap κ) κ nq sim x.1.2 track) with
        | true =>
          simp only [↓reduceIte]
          exact (closeTo_le_one _ _).mono (one_le_midBudget_of_shouldEscape hEsc)
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          erw [PMF.pure_bind]
          have hMem : (x.1.1, MidState.good x.1.2 x.2
              (updateTrack C (cap κ) (otCap κ) κ nq sim x.1.2 track)) ∈
              (Machine.closeEval (((midMachine cap otCap κ C).handle (.inr nq)).run
                (.good sim ideal track))).support := by
            erw [hMid, PMF.mem_support_bind_iff]
            exact ⟨x, hx, by simp [hEsc]⟩
          have hInv' := midInv_step cap otCap κ C (.inr nq) (.good sim ideal track) hInv _ hMem
          exact hk x.1.1 _ (x.1.2, x.2) ⟨rfl, rfl, hInv'⟩

/-- **Hop 2 (`closeTo_mid_ideal`):** unconditional `3 * otCap κ * 2⁻¹ ^ κ` statistical closeness
between `midMachine` and the ideal execution `fComOT ∘ comOTSim`. -/
theorem closeTo_mid_ideal {α : Type} (cap otCap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (prog : ProbOracleComp
      (execSpec 2 ComOTInput ComOTOutput
        (RoutedNetQ 2 ComOTInput ComOTFullNetQ) (RoutedNetR ComOTOutput ComOTFullNetR)) α) :
    CloseTo ((midMachine cap otCap κ C).run prog).eval
      ((execMachine (fComOT cap otCap).toProtocol (comOTSim cap otCap) κ C).run prog).eval
      (3 * (otCap κ : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ κ) :=
  (closeTo_mid_ideal_budget cap otCap κ C prog).mono (midBudget_init_le cap otCap κ C)

end Cslib.Crypto.Protocols.UC
