/-
Copyright (c) 2026 Sam Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Monotone.DepthHierarchy
public import CslibFrontier.Computability.Complexity.Classes.P.Slices
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Search
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-time witness languages for the Raz–McKenzie monotone depth hierarchy

This module proves that the Raz–McKenzie separating languages of
`CslibFrontier/Computability/Circuit/Monotone/DepthHierarchy.lean` lie in canonical polynomial time
`Cslib.Complexity.P encBits` (decided by explicit multi-tape Turing machines with zero smuggled
witnesses) [RazMcKenzie1999], [GoosPitassiWatson2018], [ChattopadhyayFilmusKorothMeirPitassi2021]:

1. **Polynomial-time bottom-up pyramid evaluator (`pyramidListEval`):** given unary parameters
   `(h, M)` (with `M = 2 ^ b`) and a bit string `w : List Bool` of length `pyramidInputSize h b`,
   bottom-up dynamic programming across the `h + 1` levels of `pyramid h` evaluates
   `pyramidPebbleFn h b` directly on the explicit computable indexing `pyramidInputEquiv h b` in
   polynomial time on multi-tape Turing machines.
2. **Strict hierarchy inside `P` (`monotoneHierarchyLang_mem_P`,
   `P_inter_MonotoneNC_ssubset_succ`):** for every `i : ℕ`, the witness language
   `monotoneHierarchyLang i` lies in `P encBits ∩ MonotoneNC (i + 1)` and outside `MonotoneNC i`,
   yielding `(P encBits ∩ MonotoneNC i) ⊂ (P encBits ∩ MonotoneNC (i + 1))`.
3. **Strict separation `P ∩ mNC ⊊ P ∩ mP/poly` (`monotonePolyLang_mem_P`,
   `P_inter_MonotoneNCAll_ssubset_MonotonePPoly`):** the witness language `monotonePolyLang` lies
   in `P encBits ∩ MonotonePPoly` (with `≤ 3 * n + 1`-gate monotone circuits) yet outside
   `MonotoneNCAll`, yielding `(P encBits ∩ MonotoneNCAll) ⊂ (P encBits ∩ MonotonePPoly)`.

**Scope note.** The circuit classes `MonotoneNC i`, `MonotoneNCAll`, and `MonotonePPoly` are
non-uniform (matching `Cslib.Circuits.Monotone.DepthHierarchy`); this module proves polynomial-time
decidability of the separating languages in `P encBits`, not uniform generation of the witness
monotone circuits.

## Main results

* `Cslib.Circuits.Monotone.monotoneHierarchyLang_mem_P`:
  `(monotoneHierarchyLang i : Set (List Bool)) ∈ P encBits` for every `i : ℕ`.
* `Cslib.Circuits.Monotone.monotonePolyLang_mem_P`:
  `(monotonePolyLang : Set (List Bool)) ∈ P encBits`.
* `Cslib.Circuits.Monotone.P_inter_MonotoneNC_ssubset_succ`:
  `(P encBits ∩ MonotoneNC i) ⊂ (P encBits ∩ MonotoneNC (i + 1))` for every `i : ℕ`.
* `Cslib.Circuits.Monotone.P_inter_MonotoneNCAll_ssubset_MonotonePPoly`:
  `(P encBits ∩ MonotoneNCAll) ⊂ (P encBits ∩ MonotonePPoly)`.

## References

* [R. Raz and P. McKenzie, *Separation of the Monotone NC Hierarchy*][RazMcKenzie1999]
* [M. Göös, T. Pitassi, and T. Watson, *Deterministic Communication vs. Partition
  Number*][GoosPitassiWatson2018]
* [A. Chattopadhyay, Y. Filmus, S. Koroth, O. Meir, and T. Pitassi, *Query-to-Communication Lifting
  Using Low-Discrepancy Gadgets*][ChattopadhyayFilmusKorothMeirPitassi2021]
-/

public section

namespace Cslib.Circuits.Monotone

open Cslib.BitString Cslib.Complexity Cslib.Pebbling Turing.MultiTapeTM

/-! ## Bottom-up list evaluator for `pyramidPebbleFn` -/

/-- Level-`0` reachability table of `pyramid h` stored as a flat `List Bool` of length
`(h + 1) * M` (where `M = 2 ^ b`), indexed at `j * M + a`. -/
private def pyramidInitLevel (h M : ℕ) (w : List Bool) : List Bool :=
  let M3 := M * (M * M)
  let base := h * (h + 1) / 2
  (List.range ((h + 1) * M)).map fun p =>
    let j := p / M
    let a := p % M
    (w[(base + j) * M3 + a]?).getD false

/-- One bottom-up dynamic-programming layer step from level `k` (`cur` of length `(h + 1 - k) * M`)
to level `k + 1` (`next` of length `(h - k) * M`). -/
private def pyramidNextLevel (h M : ℕ) (w : List Bool) (state : ℕ × List Bool) : ℕ × List Bool :=
  let k := state.1
  let cur := state.2
  let M2 := M * M
  let M3 := M * M2
  let base := (h - (k + 1)) * (h - (k + 1) + 1) / 2
  let next := (List.range ((h - k) * M)).map fun p =>
    let j := p / M
    let a := p % M
    (List.range M2).any fun q =>
      let a₁ := q / M
      let a₂ := q % M
      ((cur[j * M + a₁]?).getD false && (cur[(j + 1) * M + a₂]?).getD false) &&
        (w[(base + j) * M3 + q * M + a]?).getD false
  (k + 1, next)

/-- Complete bottom-up evaluator for `pyramidPebbleFn h b` on a raw bit list `w` with unary
parameters `h` and `M = 2 ^ b`. -/
private def pyramidListEval (h M : ℕ) (w : List Bool) : Bool :=
  let M3 := M * (M * M)
  let top := ((pyramidNextLevel h M w)^[h] (0, pyramidInitLevel h M w)).2
  let sinkBase := pyramidVertexCount h * M3
  (List.range M).any fun a =>
    (top[a]?).getD false && (w[sinkBase + a]?).getD false

private theorem fst_iterate_pyramidNextLevel (h M : ℕ) (w : List Bool) (r : ℕ) :
    ((pyramidNextLevel h M w)^[r] (0, pyramidInitLevel h M w)).1 = r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    change ((pyramidNextLevel h M w)^[r] (0, pyramidInitLevel h M w)).1 + 1 = r + 1
    rw [ih]

private theorem length_snd_iterate_pyramidNextLevel (h M : ℕ) (w : List Bool) (r : ℕ) :
    ((pyramidNextLevel h M w)^[r] (0, pyramidInitLevel h M w)).2.length = (h + 1 - r) * M := by
  induction r with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Nat.sub_zero, pyramidInitLevel, List.length_map,
      List.length_range]
  | succ r _ =>
    rw [Function.iterate_succ_apply']
    have hfst := fst_iterate_pyramidNextLevel h M w r
    simp only [pyramidNextLevel, hfst, List.length_map, List.length_range, Nat.succ_sub_succ]

private theorem eight_pow_eq_mul_mul (b : ℕ) : 8 ^ b = 2 ^ b * (2 ^ b * 2 ^ b) := by
  rw [show (8 : ℕ) = 2 * (2 * 2) by norm_num, mul_pow, mul_pow]

private theorem mul_add_div_right {j M a : ℕ} (ha : a < M) : (j * M + a) / M = j := by
  have hM : 0 < M := lt_of_le_of_lt (Nat.zero_le a) ha
  rw [mul_comm j M, Nat.mul_add_div hM, Nat.div_eq_of_lt ha, add_zero]

private theorem mul_add_mod_right {j M a : ℕ} (ha : a < M) : (j * M + a) % M = a := by
  rw [mul_comm j M, Nat.mul_add_mod, Nat.mod_eq_of_lt ha]

private theorem getElem?_getD_eq_getD (w : List Bool) (i : ℕ) :
    (w[i]?).getD false = w.getD i false :=
  rfl

private theorem iterate_pyramidNextLevel_spec (h b : ℕ) (w : List Bool) :
    ∀ (k : ℕ), k ≤ h →
      ∀ (j : ℕ) (hj : k + j ≤ h) (a : BitString b),
        (((pyramidNextLevel h (2 ^ b) w)^[k] (0, pyramidInitLevel h (2 ^ b) w)).2[
          j * 2 ^ b + (BitString.equivFin b a).val]?).getD false =
          pyramidReachable h b (ofList (pyramidInputSize h b) w ∘ pyramidInputEquiv h b) k j hj a
  | 0, _, j, hj, a => by
    have ha_lt : (BitString.equivFin b a).val < 2 ^ b := (BitString.equivFin b a).isLt
    have hp_lt : j * 2 ^ b + (BitString.equivFin b a).val < (h + 1) * 2 ^ b := by
      have h1 : j * 2 ^ b + 2 ^ b ≤ (h + 1) * 2 ^ b := by
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right (2 ^ b) (by omega)
      omega
    have hdiv := mul_add_div_right (j := j) ha_lt
    have hmod := mul_add_mod_right (j := j) ha_lt
    have hidx : (h * (h + 1) / 2 + j) * (2 ^ b * (2 ^ b * 2 ^ b)) +
          (BitString.equivFin b a).val =
        (pyramidInputEquiv h b (.node ⟨0, j, hj⟩ (fun _ => false) (fun _ => false) a)).val := by
      rw [val_pyramidInputEquiv_node]
      simp only [pyramidVertexIndex, Nat.sub_zero, val_equivFin_false, zero_mul, zero_add,
        eight_pow_eq_mul_mul]
    simp only [Function.iterate_zero, id_eq, pyramidInitLevel, List.getElem?_map,
      List.getElem?_range hp_lt, Option.map_some, Option.getD_some, hdiv, hmod,
      pyramidReachable, Function.comp_apply, ofList, getElem?_getD_eq_getD, hidx]
  | k + 1, hk, j, hj, a => by
    have hMpos : 0 < 2 ^ b := Nat.two_pow_pos b
    have ha_lt : (BitString.equivFin b a).val < 2 ^ b := (BitString.equivFin b a).isLt
    have hp_lt : j * 2 ^ b + (BitString.equivFin b a).val < (h - k) * 2 ^ b := by
      have h1 : j * 2 ^ b + 2 ^ b ≤ (h - k) * 2 ^ b := by
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right (2 ^ b) (by omega)
      omega
    have hdiv := mul_add_div_right (j := j) ha_lt
    have hmod := mul_add_mod_right (j := j) ha_lt
    have hfst := fst_iterate_pyramidNextLevel h (2 ^ b) w k
    rw [Function.iterate_succ_apply']
    simp only [pyramidNextLevel, hfst, List.getElem?_map, List.getElem?_range hp_lt,
      Option.map_some, Option.getD_some, hdiv, hmod]
    rw [pyramidReachable, Bool.eq_iff_iff]
    simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq, Bool.and_eq_true]
    have ih := iterate_pyramidNextLevel_spec h b w k (by omega)
    constructor
    · rintro ⟨q, hq_lt, ⟨h1, h2⟩, h3⟩
      have hq1_lt : q / 2 ^ b < 2 ^ b := (Nat.div_lt_iff_lt_mul hMpos).2 hq_lt
      have hq2_lt : q % 2 ^ b < 2 ^ b := Nat.mod_lt q hMpos
      let a₁ : BitString b := (BitString.equivFin b).symm ⟨q / 2 ^ b, hq1_lt⟩
      let a₂ : BitString b := (BitString.equivFin b).symm ⟨q % 2 ^ b, hq2_lt⟩
      have ha₁ : (BitString.equivFin b a₁).val = q / 2 ^ b := by
        simp only [a₁, Equiv.apply_symm_apply]
      have ha₂ : (BitString.equivFin b a₂).val = q % 2 ^ b := by
        simp only [a₂, Equiv.apply_symm_apply]
      have hq_eq : q = (BitString.equivFin b a₁).val * 2 ^ b + (BitString.equivFin b a₂).val := by
        rw [ha₁, ha₂, mul_comm]
        exact (Nat.div_add_mod q (2 ^ b)).symm
      have hidx : ((h - (k + 1)) * (h - (k + 1) + 1) / 2 + j) * (2 ^ b * (2 ^ b * 2 ^ b)) +
            q * 2 ^ b + (BitString.equivFin b a).val =
          (pyramidInputEquiv h b (.node ⟨k + 1, j, hj⟩ a₁ a₂ a)).val := by
        rw [val_pyramidInputEquiv_node, hq_eq]
        simp only [pyramidVertexIndex, eight_pow_eq_mul_mul]
        ring
      refine ⟨a₁, a₂, ?_, ?_, ?_⟩
      · rw [← ih j (by omega) a₁, ha₁]; exact h1
      · rw [← ih (j + 1) (by omega) a₂, ha₂]; exact h2
      · simp only [Function.comp_apply, ofList, ← getElem?_getD_eq_getD, ← hidx]
        exact h3
    · rintro ⟨a₁, a₂, h₁, h₂, hnode⟩
      set i₁ := (BitString.equivFin b a₁).val
      set i₂ := (BitString.equivFin b a₂).val
      have hi₁_lt : i₁ < 2 ^ b := (BitString.equivFin b a₁).isLt
      have hi₂_lt : i₂ < 2 ^ b := (BitString.equivFin b a₂).isLt
      let q := i₁ * 2 ^ b + i₂
      have hq_lt : q < 2 ^ b * 2 ^ b := by
        have h1 : i₁ * 2 ^ b + 2 ^ b ≤ 2 ^ b * 2 ^ b := by
          rw [← Nat.succ_mul]
          exact Nat.mul_le_mul_right (2 ^ b) (by omega)
        omega
      have hqdiv : q / 2 ^ b = i₁ := mul_add_div_right (j := i₁) hi₂_lt
      have hqmod : q % 2 ^ b = i₂ := mul_add_mod_right (j := i₁) hi₂_lt
      have hidx : ((h - (k + 1)) * (h - (k + 1) + 1) / 2 + j) * (2 ^ b * (2 ^ b * 2 ^ b)) +
            q * 2 ^ b + (BitString.equivFin b a).val =
          (pyramidInputEquiv h b (.node ⟨k + 1, j, hj⟩ a₁ a₂ a)).val := by
        rw [val_pyramidInputEquiv_node]
        simp only [pyramidVertexIndex, eight_pow_eq_mul_mul, q, i₁, i₂]
        ring
      refine ⟨q, hq_lt, ⟨?_, ?_⟩, ?_⟩
      · rw [hqdiv, ih j (by omega) a₁]; exact h₁
      · rw [hqmod, ih (j + 1) (by omega) a₂]; exact h₂
      · simp only [Function.comp_apply, ofList, ← getElem?_getD_eq_getD] at hnode
        rw [hidx]
        exact hnode

private theorem pyramidListEval_eq_pyramidPebbleFn (h b : ℕ) (w : List Bool) :
    pyramidListEval h (2 ^ b) w =
      pyramidPebbleFn h b (ofList (pyramidInputSize h b) w) := by
  rw [pyramidListEval, pyramidPebbleFn_apply, pyramidEval, Bool.eq_iff_iff]
  simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq, Bool.and_eq_true]
  have htop := iterate_pyramidNextLevel_spec h b w h le_rfl 0 (by omega)
  constructor
  · rintro ⟨ia, hia, hr, hs⟩
    let a : BitString b := (BitString.equivFin b).symm ⟨ia, hia⟩
    have ha : (BitString.equivFin b a).val = ia := by simp only [a, Equiv.apply_symm_apply]
    have hidx : pyramidVertexCount h * (2 ^ b * (2 ^ b * 2 ^ b)) + ia =
        (pyramidInputEquiv h b (.sink a)).val := by
      rw [val_pyramidInputEquiv_sink, ha, eight_pow_eq_mul_mul]
    refine ⟨a, ?_, ?_⟩
    · have h0 := htop a
      simp only [zero_mul, zero_add, ha] at h0
      rw [← h0]
      exact hr
    · simp only [Function.comp_apply, ofList, ← getElem?_getD_eq_getD, ← hidx]
      exact hs
  · rintro ⟨a, hr, hs⟩
    set ia := (BitString.equivFin b a).val
    have hia : ia < 2 ^ b := (BitString.equivFin b a).isLt
    have hidx : pyramidVertexCount h * (2 ^ b * (2 ^ b * 2 ^ b)) + ia =
        (pyramidInputEquiv h b (.sink a)).val := by
      rw [val_pyramidInputEquiv_sink, eight_pow_eq_mul_mul]
    refine ⟨ia, hia, ?_, ?_⟩
    · have h0 := htop a
      simp only [zero_mul, zero_add] at h0
      rw [h0]
      exact hr
    · simp only [Function.comp_apply, ofList, ← getElem?_getD_eq_getD] at hs
      rw [hidx]
      exact hs

/-! ## Polynomial-time certificates for `pyramidListEval` and scheduled pyramid languages -/

private theorem computableInPolyTime_boolAnd' {α : Type} {input : α ↪ List Bool}
    {f g : α → Bool}
    (hf : ComputableInPolyTime f input encBool)
    (hg : ComputableInPolyTime g input encBool) :
    ComputableInPolyTime (fun a => f a && g a) input encBool :=
  (ComputableInPolyTime.of_finite (fun p : Bool × Bool => p.1 && p.2)).comp (hf.prod hg)

private theorem computableInPolyTime_pyramidVertexCount {α : Type} {input : α ↪ List Bool}
    {hFn : α → ℕ} (hh : ComputableInPolyTime hFn input encUnary) :
    ComputableInPolyTime (fun a => pyramidVertexCount (hFn a)) input encUnary := by
  unfold pyramidVertexCount
  exact ComputableInPolyTime.unary_div'
    (ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.unary_add' hh (.const 1))
      (ComputableInPolyTime.unary_add' hh (.const 2)))
    (.const 2)

private theorem computableInPolyTime_pyramidInitLevel :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List Bool => (0, pyramidInitLevel p.1.1 p.1.2 p.2))
      (encPair (encPair encUnary encUnary) encBits) (encPair encUnary encBits) := by
  have hh : ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool => p.1.1)
      (encPair (encPair encUnary encUnary) encBits) encUnary :=
    (ComputableInPolyTime.fst encUnary encUnary).comp (ComputableInPolyTime.fst _ _)
  have hM : ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool => p.1.2)
      (encPair (encPair encUnary encUnary) encBits) encUnary :=
    (ComputableInPolyTime.snd encUnary encUnary).comp (ComputableInPolyTime.fst _ _)
  have hw : ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool => p.2)
      (encPair (encPair encUnary encUnary) encBits) encBits :=
    ComputableInPolyTime.snd _ _
  refine (ComputableInPolyTime.const 0).prod ?_
  unfold pyramidInitLevel
  refine ComputableInPolyTime.mapToBitsWithInput
    (ComputableInPolyTime.range.comp
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.unary_add' hh (.const 1)) hM)) ?_
  have hp1 : ComputableInPolyTime (fun q : ((ℕ × ℕ) × List Bool) × ℕ => q.1)
      (encPair (encPair (encPair encUnary encUnary) encBits) encUnary)
      (encPair (encPair encUnary encUnary) encBits) := ComputableInPolyTime.fst _ _
  have hq_h := hh.comp hp1
  have hq_M := hM.comp hp1
  have hq_w := hw.comp hp1
  have hq_p : ComputableInPolyTime (fun q : ((ℕ × ℕ) × List Bool) × ℕ => q.2)
      (encPair (encPair (encPair encUnary encUnary) encBits) encUnary) encUnary :=
    ComputableInPolyTime.snd _ _
  have hbase := ComputableInPolyTime.unary_div'
    (ComputableInPolyTime.unary_mul' hq_h (ComputableInPolyTime.unary_add' hq_h (.const 1)))
    (.const 2)
  have hM3 := ComputableInPolyTime.unary_mul' hq_M (ComputableInPolyTime.unary_mul' hq_M hq_M)
  have hidx := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.unary_add' hbase (ComputableInPolyTime.unary_div' hq_p hq_M)) hM3)
    (ComputableInPolyTime.unary_mod' hq_p hq_M)
  exact ComputableInPolyTime.optionGetDWithInput
    (ComputableInPolyTime.bitsGetElem? hq_w hidx) (.const false)

private theorem computableInPolyTime_pyramidNextEntry :
    ComputableInPolyTime
      (fun s : ((((ℕ × ℕ) × List Bool) × (ℕ × List Bool)) × ℕ) × ℕ =>
        let h := s.1.1.1.1.1
        let M := s.1.1.1.1.2
        let w := s.1.1.1.2
        let k := s.1.1.2.1
        let cur := s.1.1.2.2
        let p := s.1.2
        let q := s.2
        let j := p / M
        let a := p % M
        let a₁ := q / M
        let a₂ := q % M
        let base := (h - (k + 1)) * (h - (k + 1) + 1) / 2
        let M3 := M * (M * M)
        ((cur[j * M + a₁]?).getD false && (cur[(j + 1) * M + a₂]?).getD false) &&
          (w[(base + j) * M3 + q * M + a]?).getD false)
      (encPair
        (encPair
          (encPair (encPair (encPair encUnary encUnary) encBits) (encPair encUnary encBits))
          encUnary)
        encUnary)
      encBool := by
  have hr1 := ComputableInPolyTime.fst
    (encPair
      (encPair (encPair (encPair encUnary encUnary) encBits) (encPair encUnary encBits))
      encUnary)
    encUnary
  have hs1 := (ComputableInPolyTime.fst
    (encPair (encPair (encPair encUnary encUnary) encBits) (encPair encUnary encBits))
    encUnary).comp hr1
  have hq1 := (ComputableInPolyTime.fst
    (encPair (encPair encUnary encUnary) encBits) (encPair encUnary encBits)).comp hs1
  have hq2 := (ComputableInPolyTime.snd
    (encPair (encPair encUnary encUnary) encBits) (encPair encUnary encBits)).comp hs1
  have h_h := ((ComputableInPolyTime.fst encUnary encUnary).comp
    (ComputableInPolyTime.fst (encPair encUnary encUnary) encBits)).comp hq1
  have h_M := ((ComputableInPolyTime.snd encUnary encUnary).comp
    (ComputableInPolyTime.fst (encPair encUnary encUnary) encBits)).comp hq1
  have h_w := (ComputableInPolyTime.snd (encPair encUnary encUnary) encBits).comp hq1
  have h_k := (ComputableInPolyTime.fst encUnary encBits).comp hq2
  have h_cur := (ComputableInPolyTime.snd encUnary encBits).comp hq2
  have h_p := (ComputableInPolyTime.snd
    (encPair (encPair (encPair encUnary encUnary) encBits) (encPair encUnary encBits))
    encUnary).comp hr1
  have h_q := ComputableInPolyTime.snd
    (encPair
      (encPair (encPair (encPair encUnary encUnary) encBits) (encPair encUnary encBits))
      encUnary)
    encUnary
  have h_j := ComputableInPolyTime.unary_div' h_p h_M
  have h_a := ComputableInPolyTime.unary_mod' h_p h_M
  have h_a1 := ComputableInPolyTime.unary_div' h_q h_M
  have h_a2 := ComputableInPolyTime.unary_mod' h_q h_M
  have h_cur1 := ComputableInPolyTime.optionGetDWithInput
    (ComputableInPolyTime.bitsGetElem? h_cur
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' h_j h_M) h_a1))
    (.const false)
  have h_cur2 := ComputableInPolyTime.optionGetDWithInput
    (ComputableInPolyTime.bitsGetElem? h_cur
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.unary_add' h_j (.const 1)) h_M)
        h_a2))
    (.const false)
  have h_rem := ComputableInPolyTime.unary_sub' h_h
    (ComputableInPolyTime.unary_add' h_k (.const 1))
  have h_base := ComputableInPolyTime.unary_div'
    (ComputableInPolyTime.unary_mul' h_rem (ComputableInPolyTime.unary_add' h_rem (.const 1)))
    (.const 2)
  have h_M3 := ComputableInPolyTime.unary_mul' h_M (ComputableInPolyTime.unary_mul' h_M h_M)
  have h_widx := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.unary_add' h_base h_j) h_M3)
      (ComputableInPolyTime.unary_mul' h_q h_M))
    h_a
  have h_wbit := ComputableInPolyTime.optionGetDWithInput
    (ComputableInPolyTime.bitsGetElem? h_w h_widx) (.const false)
  exact computableInPolyTime_boolAnd' (computableInPolyTime_boolAnd' h_cur1 h_cur2) h_wbit

private theorem computableInPolyTime_pyramidNextLevel :
    ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × List Bool) × (ℕ × List Bool) =>
        pyramidNextLevel q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encUnary encUnary) encBits) (encPair encUnary encBits))
      (encPair encUnary encBits) := by
  have hq1 := ComputableInPolyTime.fst
    (encPair (encPair encUnary encUnary) encBits) (encPair encUnary encBits)
  have hq2 := ComputableInPolyTime.snd
    (encPair (encPair encUnary encUnary) encBits) (encPair encUnary encBits)
  have hs_h := ((ComputableInPolyTime.fst encUnary encUnary).comp
    (ComputableInPolyTime.fst (encPair encUnary encUnary) encBits)).comp hq1
  have hs_M := ((ComputableInPolyTime.snd encUnary encUnary).comp
    (ComputableInPolyTime.fst (encPair encUnary encUnary) encBits)).comp hq1
  have hs_k := (ComputableInPolyTime.fst encUnary encBits).comp hq2
  unfold pyramidNextLevel
  refine (ComputableInPolyTime.unary_add' hs_k (.const 1)).prod ?_
  refine ComputableInPolyTime.mapToBitsWithInput
    (ComputableInPolyTime.range.comp
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.unary_sub' hs_h hs_k) hs_M)) ?_
  have hp_M := hs_M.comp (ComputableInPolyTime.fst
    (encPair (encPair (encPair encUnary encUnary) encBits) (encPair encUnary encBits)) encUnary)
  have hlistQ := ComputableInPolyTime.range.comp (ComputableInPolyTime.unary_mul' hp_M hp_M)
  exact ComputableInPolyTime.anyWithEncoding (encA := encUnary) (encL := encList encUnary)
    computableInPolyTime_pyramidNextEntry .id' hlistQ

private theorem computableInPolyTime_pyramidListEval :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool => pyramidListEval p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encBits) encBool := by
  have hh := (ComputableInPolyTime.fst encUnary encUnary).comp
    (ComputableInPolyTime.fst (encPair encUnary encUnary) encBits)
  have hM := (ComputableInPolyTime.snd encUnary encUnary).comp
    (ComputableInPolyTime.fst (encPair encUnary encUnary) encBits)
  have hw := ComputableInPolyTime.snd (encPair encUnary encUnary) encBits
  have hiter : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List Bool =>
        (pyramidNextLevel p.1.1 p.1.2 p.2)^[p.1.1] (0, pyramidInitLevel p.1.1 p.1.2 p.2))
      (encPair (encPair encUnary encUnary) encBits) (encPair encUnary encBits) := by
    refine ComputableInPolyTime.iterateWith
      (encIn := encPair (encPair encUnary encUnary) encBits)
      (encPar := encPair (encPair encUnary encUnary) encBits)
      (encState := encPair encUnary encBits)
      (par := id)
      (count := fun p => p.1.1)
      (init := fun p => (0, pyramidInitLevel p.1.1 p.1.2 p.2))
      (step := fun p st => pyramidNextLevel p.1.1 p.1.2 p.2 st)
      .id' hh computableInPolyTime_pyramidInitLevel computableInPolyTime_pyramidNextLevel
      (bound := fun p => 2 * p.1.1 + 1 + (p.1.1 + 1) * p.1.2) ?_ ?_
    · have hbd : ComputableInPolyTime
          (fun p : (ℕ × ℕ) × List Bool => 2 * p.1.1 + 1 + (p.1.1 + 1) * p.1.2)
          (encPair (encPair encUnary encUnary) encBits) encUnary :=
        ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_add'
            (ComputableInPolyTime.unary_mul' (.const 2) hh) (.const 1))
          (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.unary_add' hh (.const 1)) hM)
      simpa only [encUnary_apply, List.length_replicate] using hbd.polyBounded_length
    · intro p r hr
      simp only [length_encPair, encUnary_apply, encBits_apply, List.length_replicate, id_eq,
        fst_iterate_pyramidNextLevel, length_snd_iterate_pyramidNextLevel]
      have hsub : (p.1.1 + 1 - r) * p.1.2 ≤ (p.1.1 + 1) * p.1.2 :=
        Nat.mul_le_mul_right p.1.2 (Nat.sub_le _ _)
      omega
  have htop := (ComputableInPolyTime.snd encUnary encBits).comp hiter
  have hrangeM : ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool => List.range p.1.2)
      (encPair (encPair encUnary encUnary) encBits) (encList encUnary) :=
    ComputableInPolyTime.range.comp hM
  dsimp only [pyramidListEval]
  refine ComputableInPolyTime.anyWithEncoding (encA := encUnary) (encL := encList encUnary)
    (test := fun q : ((ℕ × ℕ) × List Bool) × ℕ =>
      (((pyramidNextLevel q.1.1.1 q.1.1.2 q.1.2)^[q.1.1.1]
        (0, pyramidInitLevel q.1.1.1 q.1.1.2 q.1.2)).2[q.2]?).getD false &&
        (q.1.2[pyramidVertexCount q.1.1.1 * (q.1.1.2 * (q.1.1.2 * q.1.1.2)) + q.2]?).getD false)
    ?_ .id' hrangeM
  have hf1 := ComputableInPolyTime.fst (encPair (encPair encUnary encUnary) encBits) encUnary
  have hf_h := hh.comp hf1
  have hf_M := hM.comp hf1
  have hf_w := hw.comp hf1
  have hf_top := htop.comp hf1
  have hf_a := ComputableInPolyTime.snd (encPair (encPair encUnary encUnary) encBits) encUnary
  have hf_v := computableInPolyTime_pyramidVertexCount hf_h
  have hf_M3 := ComputableInPolyTime.unary_mul' hf_M (ComputableInPolyTime.unary_mul' hf_M hf_M)
  have hf_sink := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_mul' hf_v hf_M3) hf_a
  exact computableInPolyTime_boolAnd'
    (ComputableInPolyTime.optionGetDWithInput
      (ComputableInPolyTime.bitsGetElem? hf_top hf_a) (.const false))
    (ComputableInPolyTime.optionGetDWithInput
      (ComputableInPolyTime.bitsGetElem? hf_w hf_sink) (.const false))

private theorem computableInPolyTime_unary_pow_const (k : ℕ) :
    ComputableInPolyTime (fun x : ℕ => x ^ k) encUnary encUnary := by
  induction k with
  | zero =>
    simpa only [pow_zero] using
      (ComputableInPolyTime.const (encIn := encUnary) (encOut := encUnary) 1)
  | succ k ih =>
    simpa only [pow_succ] using ComputableInPolyTime.unary_mul' ih .id'

private theorem computableInPolyTime_binary_eq' {α : Type} {input : α ↪ List Bool}
    {left right : α → ℕ}
    (hleft : ComputableInPolyTime left input encNat)
    (hright : ComputableInPolyTime right input encNat) :
    ComputableInPolyTime (fun a => decide (left a = right a)) input encBool := by
  have hle1 := ComputableInPolyTime.binary_le' hleft hright
  have hle2 := ComputableInPolyTime.binary_le' hright hleft
  convert computableInPolyTime_boolAnd' hle1 hle2 using 1
  funext a
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

private theorem computableInPolyTime_pyramidInputSize_binary {α : Type} {input : α ↪ List Bool}
    {hFn bFn : α → ℕ}
    (hh : ComputableInPolyTime hFn input encUnary)
    (hb : ComputableInPolyTime bFn input encUnary) :
    ComputableInPolyTime (fun a => pyramidInputSize (hFn a) (bFn a)) input encNat := by
  have hv_b :=
    ComputableInPolyTime.unary_to_binary.comp (computableInPolyTime_pyramidVertexCount hh)
  have h8 := ComputableInPolyTime.binary_pow' (.const 8) hb
  have h2 := ComputableInPolyTime.binary_two_pow.comp hb
  unfold pyramidInputSize
  exact ComputableInPolyTime.binary_add' (ComputableInPolyTime.binary_mul' hv_b h8) h2

private theorem findGreatest_eq_unique {L : ℕ → ℕ} (hmono : StrictMono L) {n B r : ℕ}
    (hr : L r = n) (hrB : r ≤ B) :
    Nat.findGreatest (fun k => L k = n) B = r := by
  have hspec : L (Nat.findGreatest (fun k => L k = n) B) = n :=
    Nat.findGreatest_spec (P := fun k => L k = n) hrB hr
  exact hmono.injective (hspec.trans hr.symm)

private theorem computableInPolyTime_pyramidScheduleDecider
    {hFn bFn : ℕ → ℕ} {boundFn : ℕ → ℕ}
    (hh_r : ComputableInPolyTime hFn encUnary encUnary)
    (hb_r : ComputableInPolyTime bFn encUnary encUnary)
    (hbound : ComputableInPolyTime (fun w : List Bool => boundFn w.length) encBits encUnary) :
    ComputableInPolyTime
      (fun w : List Bool =>
        let r₀ := Nat.findGreatest (fun r => pyramidInputSize (hFn r) (bFn r) = w.length)
          (boundFn w.length)
        decide (pyramidInputSize (hFn r₀) (bFn r₀) = w.length) &&
          pyramidListEval (hFn r₀) (min w.length (2 ^ bFn r₀)) w)
      encBits encBool := by
  have hlen := ComputableInPolyTime.length_bits
  have hpred : ComputableInPolyTime
      (fun p : List Bool × ℕ => decide (pyramidInputSize (hFn p.2) (bFn p.2) = p.1.length))
      (encPair encBits encUnary) encBool := by
    have hL := computableInPolyTime_pyramidInputSize_binary
      (hh_r.comp (ComputableInPolyTime.snd encBits encUnary))
      (hb_r.comp (ComputableInPolyTime.snd encBits encUnary))
    have hN := ComputableInPolyTime.unary_to_binary.comp
      (hlen.comp (ComputableInPolyTime.fst encBits encUnary))
    exact computableInPolyTime_binary_eq' hL hN
  have hr0 := ComputableInPolyTime.findGreatest
    (predicate := fun w r => pyramidInputSize (hFn r) (bFn r) = w.length) hbound hpred
  have hmatch := hpred.comp ((ComputableInPolyTime.id' (encIn := encBits)).prod hr0)
  have hh_w := hh_r.comp hr0
  have hM_w := ComputableInPolyTime.binary_min_unary' hlen
    (ComputableInPolyTime.binary_two_pow.comp (hb_r.comp hr0))
  exact computableInPolyTime_boolAnd' hmatch
    (computableInPolyTime_pyramidListEval.comp
      ((hh_w.prod hM_w).prod (ComputableInPolyTime.id' (encIn := encBits))))

open Classical in
private theorem pyramidScheduleLang_mem_P
    {hFn bFn : ℕ → ℕ} {boundFn : ℕ → ℕ}
    (hmono : StrictMono fun r => pyramidInputSize (hFn r) (bFn r))
    (hle : ∀ {r n : ℕ}, pyramidInputSize (hFn r) (bFn r) = n → r ≤ boundFn n)
    (hh_r : ComputableInPolyTime hFn encUnary encUnary)
    (hb_r : ComputableInPolyTime bFn encUnary encUnary)
    (hbound : ComputableInPolyTime (fun w : List Bool => boundFn w.length) encBits encUnary)
    {L : Language Bool}
    (hmem : ∀ w : List Bool, w ∈ L ↔
      (if h : ∃ r : ℕ, pyramidInputSize (hFn r) (bFn r) = w.length then
        fun x => pyramidPebbleFn (hFn (Classical.choose h)) (bFn (Classical.choose h))
          (x ∘ Fin.cast (Classical.choose_spec h))
      else fun _ => false) (ofList w.length w) = true) :
    (L : Set (List Bool)) ∈ P encBits := by
  refine ⟨_, computableInPolyTime_pyramidScheduleDecider hh_r hb_r hbound, fun w => ?_⟩
  change w ∈ L ↔ _
  rw [hmem w]
  set r₀ := Nat.findGreatest (fun r => pyramidInputSize (hFn r) (bFn r) = w.length)
    (boundFn w.length)
  by_cases hex : ∃ r : ℕ, pyramidInputSize (hFn r) (bFn r) = w.length
  · obtain ⟨r, hr⟩ := hex
    have hr0_eq : r₀ = r := findGreatest_eq_unique hmono hr (hle hr)
    have hmin_eq : min w.length (2 ^ bFn r) = 2 ^ bFn r := by
      apply Nat.min_eq_right
      rw [← hr]
      simp only [pyramidInputSize]
      omega
    have hchoose :
        Classical.choose (⟨r, hr⟩ : ∃ r', pyramidInputSize (hFn r') (bFn r') = w.length) = r :=
      hmono.injective
        ((Classical.choose_spec
          (⟨r, hr⟩ : ∃ r', pyramidInputSize (hFn r') (bFn r') = w.length)).trans hr.symm)
    simp only [show ∃ r' : ℕ, pyramidInputSize (hFn r') (bFn r') = w.length from ⟨r, hr⟩,
      ↓reduceDIte]
    have hcast : ∀ {a : ℕ} (ha : pyramidInputSize (hFn a) (bFn a) = w.length), a = r →
        pyramidPebbleFn (hFn a) (bFn a) (ofList w.length w ∘ Fin.cast ha) =
          pyramidPebbleFn (hFn r) (bFn r) (ofList (pyramidInputSize (hFn r) (bFn r)) w) := by
      rintro _ ha rfl
      congr 1
    have hdec : decide (pyramidInputSize (hFn r) (bFn r) = w.length) = true := decide_eq_true hr
    rw [hcast _ hchoose, hr0_eq, hdec, hmin_eq, pyramidListEval_eq_pyramidPebbleFn, Bool.true_and]
  · have hno : pyramidInputSize (hFn r₀) (bFn r₀) ≠ w.length := fun h => hex ⟨r₀, h⟩
    simp only [hex, ↓reduceDIte, hno, decide_false, Bool.false_and]

/-! ## `P`-membership of `monotoneHierarchyLang i` and `monotonePolyLang` -/

private theorem le_log_of_hierInputLen_eq {i r n : ℕ} (h : hierInputLen i r = n) :
    r ≤ Nat.log 2 n := by
  have hpow : 2 ^ (r + 1) ≤ n := by
    calc 2 ^ (r + 1) ≤ 2 ^ hierBits i r :=
          Nat.pow_le_pow_right (by decide) (by simp only [hierBits]; omega)
      _ ≤ hierInputLen i r := by simp only [hierInputLen, pyramidInputSize]; omega
      _ = n := h
  have hlog : r + 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) hpow
  omega

/-- **Polynomial-time decidability of `monotoneHierarchyLang i`**: for every `i : ℕ`, the monotone
hierarchy witness language `monotoneHierarchyLang i` belongs to `Cslib.Complexity.P encBits` on
canonical multi-tape Turing machines. -/
theorem monotoneHierarchyLang_mem_P (i : ℕ) :
    (monotoneHierarchyLang i : Set (List Bool)) ∈ P encBits := by
  have hh_r : ComputableInPolyTime (fun r : ℕ => hierHeight i r) encUnary encUnary := by
    unfold hierHeight
    exact (computableInPolyTime_unary_pow_const i).comp
      (ComputableInPolyTime.unary_add' .id' (.const 1))
  have hb_r : ComputableInPolyTime (fun r : ℕ => hierBits i r) encUnary encUnary := by
    unfold hierBits
    exact ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' .id' (.const 1))
      (ComputableInPolyTime.unary_mul' (.const 2048)
        ((ComputableInPolyTime.unary_clog_const 2).comp
          (computableInPolyTime_pyramidVertexCount hh_r)))
  refine pyramidScheduleLang_mem_P (hFn := hierHeight i) (bFn := hierBits i)
    (boundFn := Nat.log 2) (hierInputLen_strictMono i) le_log_of_hierInputLen_eq hh_r hb_r
    (ComputableInPolyTime.unary_log_two.comp ComputableInPolyTime.length_bits) fun w => ?_
  rw [monotoneHierarchyLang, mem_ofSlices_iff]
  exact Iff.rfl

private theorem le_of_polyInputLen_eq {r n : ℕ} (h : polyInputLen r = n) : r ≤ n := by
  rw [← h]
  have hv : r + 1 ≤ pyramidVertexCount (r + 1) := by
    simp only [pyramidVertexCount]
    have hmul : 2 * (r + 1) ≤ (r + 1 + 1) * (r + 1 + 2) := by nlinarith
    omega
  have h8 : 1 ≤ 8 ^ polyBits r := Nat.one_le_pow _ _ (by decide)
  have hle : pyramidVertexCount (r + 1) ≤ polyInputLen r := by
    simp only [polyInputLen, pyramidInputSize]
    have h1 : pyramidVertexCount (r + 1) * 1 ≤ pyramidVertexCount (r + 1) * 8 ^ polyBits r :=
      Nat.mul_le_mul_left _ h8
    calc pyramidVertexCount (r + 1) = pyramidVertexCount (r + 1) * 1 := (Nat.mul_one _).symm
      _ ≤ pyramidVertexCount (r + 1) * 8 ^ polyBits r := h1
      _ ≤ pyramidVertexCount (r + 1) * 8 ^ polyBits r + 2 ^ polyBits r := Nat.le_add_right _ _
  exact (Nat.le_succ r).trans (hv.trans hle)

/-- **Polynomial-time decidability of `monotonePolyLang`**: the linear-size monotone-circuit
witness language `monotonePolyLang` (separating `MonotoneNCAll` from `MonotonePPoly`) belongs to
`Cslib.Complexity.P encBits` on canonical multi-tape Turing machines. -/
theorem monotonePolyLang_mem_P :
    (monotonePolyLang : Set (List Bool)) ∈ P encBits := by
  have hh_r := ComputableInPolyTime.unary_add' (ComputableInPolyTime.id' (encIn := encUnary))
    (.const 1)
  have hb_r : ComputableInPolyTime polyBits encUnary encUnary := by
    unfold polyBits
    exact ComputableInPolyTime.unary_mul' (.const 2048)
      ((ComputableInPolyTime.unary_clog_const 2).comp
        (computableInPolyTime_pyramidVertexCount hh_r))
  refine pyramidScheduleLang_mem_P (hFn := fun r => r + 1) (bFn := polyBits) (boundFn := id)
    polyInputLen_strictMono le_of_polyInputLen_eq hh_r hb_r ComputableInPolyTime.length_bits
    fun w => ?_
  rw [monotonePolyLang, mem_ofSlices_iff]
  exact Iff.rfl

/-! ## Strict separations `P ∩ mNCⁱ ⊊ P ∩ mNCⁱ⁺¹` and `P ∩ mNC ⊊ P ∩ mP/poly` -/

/-- **Raz–McKenzie monotone NC hierarchy witnessed inside `P`** [RazMcKenzie1999]: for every
`i : ℕ`, `(P encBits ∩ MonotoneNC i) ⊂ (P encBits ∩ MonotoneNC (i + 1))`, witnessed by the
polynomial-time decidable language `monotoneHierarchyLang i` (with non-uniform `MonotoneNC (i + 1)`
circuits). -/
theorem P_inter_MonotoneNC_ssubset_succ (i : ℕ) :
    ((P encBits : Set (Language Bool)) ∩ MonotoneNC i) ⊂
      ((P encBits : Set (Language Bool)) ∩ MonotoneNC (i + 1)) := by
  refine Set.ssubset_iff_subset_ne.2
    ⟨Set.inter_subset_inter_right _ (MonotoneNC_mono (Nat.le_succ i)), fun heq => ?_⟩
  have hmem : monotoneHierarchyLang i ∈
      ((P encBits : Set (Language Bool)) ∩ MonotoneNC (i + 1)) :=
    ⟨monotoneHierarchyLang_mem_P i, monotoneHierarchyLang_mem_succ i⟩
  rw [← heq] at hmem
  exact monotoneHierarchyLang_notMem i hmem.2

/-- **Strict separation `P ∩ mNC ⊊ P ∩ mP/poly`** [RazMcKenzie1999]:
`(P encBits ∩ MonotoneNCAll) ⊂ (P encBits ∩ MonotonePPoly)`, witnessed by the polynomial-time
decidable language `monotonePolyLang` (which has non-uniform `≤ 3 * n + 1`-gate monotone circuits
yet lies outside `MonotoneNCAll`). -/
theorem P_inter_MonotoneNCAll_ssubset_MonotonePPoly :
    ((P encBits : Set (Language Bool)) ∩ MonotoneNCAll) ⊂
      ((P encBits : Set (Language Bool)) ∩ MonotonePPoly) := by
  refine Set.ssubset_iff_subset_ne.2
    ⟨Set.inter_subset_inter_right _ MonotoneNCAll_subset_MonotonePPoly, fun heq => ?_⟩
  have hmem : monotonePolyLang ∈ ((P encBits : Set (Language Bool)) ∩ MonotonePPoly) :=
    ⟨monotonePolyLang_mem_P, monotonePolyLang_mem_MonotonePPoly⟩
  rw [← heq] at hmem
  exact monotonePolyLang_notMem_MonotoneNCAll hmem.2

end Cslib.Circuits.Monotone
