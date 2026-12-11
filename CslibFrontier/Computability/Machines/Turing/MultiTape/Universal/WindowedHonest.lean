/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WindowedStepCost
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Bit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.BitLength
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.List.GetD

/-!
# Honest windowed states stay small

A verifier that guesses the states `(stepS d b r)^[j]` of the windowed simulation from the initial
windows must check that they stay within `O(n + s)` bits, for an input of length `n` and a
simulated machine of space `s`. This file shows it, for a trimming radius `r` at least the length
of the input plus the bits of a configuration:

* `blankBeyond_of_rep`: windows that represent a configuration are blank beyond any radius that
  covers the input and the work tapes, so the trim always succeeds on honest states;
* `honest_winv`: every honest state satisfies the size invariant `WInv` with at most `2r + 1` cells
  per window, so (`length_eWin_le`) it is encoded within `O(r)` bits;
* `honest_step_cost`, `honest_init_cost`: on honest states, a step costs `O(b log b + r)` and the
  initial windows `O(n log n)`, with constants that depend only on the length of the description.
-/

public section

namespace Turing.MultiTapeTM.Universal.Windowed

/-! ### Honest trims succeed -/

/-- A work tape is no longer than its configuration. -/
private lemma length_tape_le_eCfg {c : SCfg} {t : Tape} (ht : t ∈ c.workTapes) :
    t.left.length + t.right.length ≤ (eCfg c).length := by
  have h₁ := length_encList_sublist eTape (List.singleton_sublist.mpr ht)
  have h₂ := length_le_length_encList eSym t.left
  have h₃ := length_le_length_encList eSym t.right
  enc_len [List.append_nil, eTape_apply, eCfg_apply] at h₁ ⊢

/-- **Windows that represent a configuration are blank beyond a radius** that covers the input
and the work tapes. -/
theorem blankBeyond_of_rep {x : List ℕ} {w : Win} {c : SCfg} {r : ℕ} (h : Represents x w c)
    (hpos : c.inputPos ≤ r) (hx : x.length ≤ r)
    (ht : ∀ t ∈ c.workTapes, t.left.length + t.right.length ≤ r) :
    ∀ W ∈ w.tapes, blankBeyond r W = true := by
  intro W hW
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hW
  obtain ⟨-, hlen, hagr⟩ := h
  have hkl : k < (view x c).length := by
    rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hk).1
  have hF := List.getElem?_eq_getElem hkl
  have hcell (i : ℤ) : cellAt W i = ((view x c)[k]).1 (i + ((view x c)[k]).2) := by
    have := hagr k W _ hk hF (i + ((view x c)[k]).2)
    rwa [add_sub_cancel_right] at this
  refine blankBeyond_iff.mpr fun i hi => ?_
  rw [hcell]
  rcases k with _ | j
  · simp only [view, List.getElem_cons_zero]
    unfold inCell
    split_ifs with h0 h1
    · exfalso; omega
    · have hle : x.length ≤ (i + (c.inputPos : ℤ) - 1).toNat := by omega
      simp
      omega
    · rfl
  · have hj : j < c.workTapes.length := by
      simp only [view, List.length_cons, List.length_map] at hkl; omega
    simp only [view, List.getElem_cons_succ, List.getElem_map, realView, add_sub_cancel_right]
    have hb := ht _ (List.getElem_mem hj)
    rcases lt_or_ge i 0 with hneg | hnn
    · rw [cellAt_of_neg _ hneg]
      exact List.getD_eq_default _ _ (by omega)
    · rw [cellAt_of_nonneg _ hnn]
      exact List.getD_eq_default _ _ (by omega)

/-! ### Honest states satisfy the size invariant -/

/-- Raising the bound on the cells. -/
private lemma winv_monoB {D B B' h L : ℕ} {w : Win} (hw : WInv D B h L w) (hB : B ≤ B') :
    WInv D B' h L w :=
  ⟨hw.state, hw.tapes, hw.head, hw.cells, fun t ht o ho => (hw.val t ht o ho).trans hB⟩

/-- **Honest states satisfy the size invariant**: when every configuration of the run is encoded
within `E` bits with its input head on the input, every state reached from the initial windows
by steps that trim to a radius `r ≥ |x| + 1 + E` has at most `2r + 1` cells per window. -/
theorem honest_winv (d : Desc) (x : List ℕ) (bl : ℕ) {r E : ℕ} (hx : listMax id x ≤ 1)
    (hcfg : ∀ J, (eCfg (run d x J (init d)).1).length ≤ E ∧
      (run d x J (init d)).1.inputPos ≤ x.length + 1)
    (hr : x.length + 1 + E ≤ r) :
    ∀ j, WInv (descLen d) (descLen d + 2) 0 (2 * r + 1)
      ((stepS d bl r)^[j] ⟨initWin d x, []⟩).win := by
  have hDB : descLen d ≤ descLen d + 2 := by omega
  intro j
  induction j with
  | zero =>
    refine (winv_monoB (winv_initWin d x) (by omega)).mono le_rfl (by omega)
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨hrep, -⟩ := stepS_iterate_initWin d x bl r j
    have hw' := ih.restore_sim hDB bl bl
    obtain ⟨hrep', -⟩ := block_spec d x bl hrep
    have hc' : (run d x (j * bl + bl) (init d)).1 =
        (run d x bl (run d x (j * bl) (init d)).1).1 := by
      rw [run_add]
    obtain ⟨hE, hpos⟩ := hcfg (j * bl + bl)
    rw [hc'] at hE hpos
    have hblank := blankBeyond_of_rep (r := r) hrep' (by omega) (by omega)
      fun t ht => (length_tape_le_eCfg ht).trans (by omega)
    change WInv _ _ _ _ (trimWin r (block d bl _).win)
    rw [trimWin_eq_extract hblank]
    exact (hw'.extract r).mono le_rfl (min_le_right _ _)

/-! ### The costs of honest steps -/

/-- The size of a window satisfying the honest invariant. -/
private lemma winBound_le (D r : ℕ) :
    winBound D (D + 2) 0 (2 * r + 1) ≤ 96 * (D + 1) ^ 2 * (r + 1) := by
  simp only [winBound]
  nlinarith [Nat.zero_le (r * D ^ 2), Nat.zero_le (r * D), Nat.zero_le (D ^ 2)]

private lemma length_eStepIn (a : StepIn) :
    (eStepIn a).length =
      2 * (eProb a.prob).length + 1 + (2 * a.radius + 1 + (encList encUnary a.out).length) := by
  simp only [eStepIn_apply, length_encProd, encUnary_apply, List.length_replicate]

private lemma length_eSol' (s : Sol) :
    (eSol s).length = 2 * (eWin s.win).length + 1 + (encList encUnary s.out).length := by
  simp only [eSol_apply, eSolFields, length_encProd]

private lemma length_eUW (q : ℕ × Win) :
    (encProd encUnary eWin q).length = 2 * q.1 + 1 + (eWin q.2).length := by
  simp only [length_encProd, encUnary_apply, List.length_replicate]

/-- The size of an honest state. -/
lemma length_eSol_le {D r : ℕ} {s : Sol} (hw : WInv D (D + 2) 0 (2 * r + 1) s.win)
    (ho : (encList encUnary s.out).length ≤ 3) :
    (eSol s).length ≤ 200 * (D + 1) ^ 2 * (r + 1) := by
  have h₁ := (length_eWin_le hw).trans (winBound_le D r)
  have h₂ : 1 ≤ (D + 1) ^ 2 * (r + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  rw [length_eSol']
  nlinarith

/-- The constant of honest steps, for a description of length `D`. -/
@[expose] def stepK (D : ℕ) : ℕ :=
  (4 * D + 2 * (96 * (D + 1) ^ 2) + 14) +
    (D + 2) ^ 2 * (2 * D + 96 * (D + 1) ^ 2 + 4 * costA D (D + 2) + 5) +
    (2 * (96 * (D + 1) ^ 2) + 2 * D + 2) + (D + 2) * (96 * (D + 1) ^ 2 + 2)

/-- **An honest step costs `O(b log b + r)`**: a block of `b ≥ 1` steps from windows of at most
`2r + 1` cells, then the trim to radius `r`. -/
theorem honest_step_cost (d : Desc) {b r : ℕ} {s : Sol} (hb : 1 ≤ b)
    (hw : WInv (descLen d) (descLen d + 2) 0 (2 * r + 1) s.win)
    (ho : (encList encUnary s.out).length ≤ 3) :
    Tstep ⟨⟨d, b, s.win⟩, r, s.out⟩ ≤ stepK (descLen d) * (b * (Nat.log 2 b + 2) + r + 1) := by
  obtain ⟨w, o⟩ := s
  dsimp only at hw ho ⊢
  have hDB : descLen d ≤ descLen d + 2 := by omega
  obtain ⟨X, hX⟩ : ∃ X, X = b * (Nat.log 2 b + 2) + r + 1 := ⟨_, rfl⟩
  rw [← hX]
  have hbl : b ≤ b * (Nat.log 2 b + 2) := Nat.le_mul_of_pos_right _ (by omega)
  have hX1 : 1 ≤ X := by omega
  have hbX : b ≤ X := by omega
  have hrX : r + 1 ≤ X := by omega
  have hrbX : r + b + 1 ≤ X := by omega
  have hDX : descLen d ≤ descLen d * X := Nat.le_mul_of_pos_right _ hX1
  -- the windows before and after the block
  have hLw : (eWin w).length ≤ 96 * (descLen d + 1) ^ 2 * X :=
    ((length_eWin_le hw).trans (winBound_le (descLen d) r)).trans (Nat.mul_le_mul_left _ hrX)
  have hblk := hw.restore_sim hDB b b
  have hLw' : (eWin (block d b w).win).length ≤ 96 * (descLen d + 1) ^ 2 * X := by
    have h := winBound_le (descLen d) (r + b)
    rw [show 2 * (r + b) + 1 = 2 * r + 1 + 2 * b by ring] at h
    exact ((length_eWin_le hblk).trans h).trans (Nat.mul_le_mul_left _ hrbX)
  have ht₁ : w.tapes.length ≤ descLen d + 1 := hw.tapes
  have ht₂ : (block d b w).win.tapes.length ≤ descLen d + 1 := hblk.tapes
  have hLo' : (encList encUnary (block d b w).out).length ≤ (2 * descLen d + 1) * X := by
    have h := length_encList_sim_out_le d b (extract b w)
    rw [mul_comm] at h
    exact h.trans (Nat.mul_le_mul_left _ hbX)
  -- the evaluation of the recursion
  have hBC : blockCost ⟨d, b, w⟩ ≤ 4 * costA (descLen d) (descLen d + 2) * X := by
    have hcost := blockCost_le (a := ⟨d, b, w⟩) hDB
      ((hw.extract b).mono le_rfl (min_le_right _ _))
    have hpow : 2 ^ (Nat.log 2 b + 1 + 1) ≤ 4 * b := by
      have := Nat.pow_log_le_self 2 (show b ≠ 0 by omega)
      rw [pow_succ, pow_succ]; omega
    calc blockCost ⟨d, b, w⟩
        ≤ 2 ^ (Nat.log 2 b + 1 + 1) * (Nat.log 2 b + 1 + 1) *
            costA (descLen d) (descLen d + 2) := hcost
      _ ≤ 4 * b * (Nat.log 2 b + 1 + 1) * costA (descLen d) (descLen d + 2) := by gcongr
      _ = 4 * costA (descLen d) (descLen d + 2) * (b * (Nat.log 2 b + 2)) := by ring
      _ ≤ 4 * costA (descLen d) (descLen d + 2) * X := Nat.mul_le_mul_left _ (by omega)
  -- the four parts of the cost
  have p₁ : 2 * (2 * descLen d + 1 + (2 * b + 1 + (eWin w).length)) + 1 +
      (2 * r + 1 + (encList encUnary o).length) ≤
        (4 * descLen d + 2 * (96 * (descLen d + 1) ^ 2) + 14) * X := by
    linarith
  have p₂ : (w.tapes.length + 1) ^ 2 * (2 * descLen d + 1 + (2 * b + 1 + (eWin w).length) + 1 +
      blockCost ⟨d, b, w⟩) ≤ (descLen d + 2) ^ 2 * ((2 * descLen d + 96 * (descLen d + 1) ^ 2 +
        4 * costA (descLen d) (descLen d + 2) + 5) * X) :=
    Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2) (by linarith)
  have p₃ : 2 * (eWin (block d b w).win).length + 1 + (encList encUnary (block d b w).out).length ≤
      (2 * (96 * (descLen d + 1) ^ 2) + 2 * descLen d + 2) * X := by
    linarith
  have p₄ : ((block d b w).win.tapes.length + 1) *
        (2 * r + 1 + (eWin (block d b w).win).length + 1) ≤
      (descLen d + 2) * ((96 * (descLen d + 1) ^ 2 + 2) * X) :=
    Nat.mul_le_mul (by omega) (by linarith)
  simp only [Tstep, Tblk, Ttr, length_eStepIn, length_eProb, length_eSol', length_eUW]
  unfold stepK
  linarith

/-- The constant of the initial windows, for a description of length `D`. -/
@[expose] def initK (D : ℕ) : ℕ := (D + 1) ^ 3 + 2 * D + 30

/-- A number at most `3n + 1` has at most two more binary digits than `n`. -/
private lemma length_encNat_le_size {L n : ℕ} (h : L ≤ 3 * n) :
    (encNat (L + 1)).length ≤ n.size + 2 := by
  rw [length_encNat_eq_size]
  refine Nat.size_le.mpr ?_
  have := Nat.lt_size_self n
  rw [pow_succ, pow_succ]
  omega

/-- **The initial windows of an input of `n` bits cost `O(n log n)`.** -/
theorem honest_init_cost (d : Desc) (y : List Bool) :
    Tini d (y.map eBit) ≤ initK (descLen d) * ((y.length + 1) * (y.length.size + 1)) := by
  have hL := length_encList_map_eBit_le y
  obtain ⟨L, hLdef⟩ : ∃ L, L = (encList encUnary (y.map eBit)).length := ⟨_, rfl⟩
  rw [← hLdef] at hL
  have hsz := length_encNat_le_size hL
  have he : (eIn (d, y.map eBit, L + 1)).length =
      2 * descLen d + 1 + (2 * L + 1 + (encNat (L + 1)).length) := by
    change _ = 2 * (eDesc d).length + 1 + _
    rw [hLdef]
    simp only [length_encProd]
  simp only [Tini]
  rw [← hLdef, he]
  have hP1 : 1 ≤ (y.length + 1) * (y.length.size + 1) :=
    Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hDP : (descLen d + 1) ^ 3 + 2 * descLen d ≤
      ((descLen d + 1) ^ 3 + 2 * descLen d) * ((y.length + 1) * (y.length.size + 1)) :=
    Nat.le_mul_of_pos_right _ hP1
  have hprod : (L + 2) * ((encNat (L + 1)).length + 1) ≤
      (3 * y.length + 2) * (y.length.size + 3) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hnz := Nat.zero_le (y.length * y.length.size)
  unfold initK
  linarith

end Turing.MultiTapeTM.Universal.Windowed
