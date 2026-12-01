/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WindowedBlock
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WindowedComplexity
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WindowedParts

/-!
# The cost of a block of windowed steps

A block (`Turing.MultiTapeTM.Universal.Windowed.block`) cuts the windows of radius `b`, runs the
windowed simulation of `b` steps on them, and pastes them back. This file bounds its cost:

* `block_inO`: the block is computable within `(m + 1)² · (N + 1 + E)`, where `m` is the number of
  windows, `N` the length of the encoded problem and `E` the cost of evaluating the simulation's
  divide-and-conquer recursion (`blockCost`);
* `blockCost_le`: when the cut windows satisfy the size invariant `WInv` (at most `D + 1` windows
  of at most `2b + 1` cells below `B`, for a description of length `D ≤ B`), the evaluation costs
  at most `2 ^ (k + 1) (k + 1) · costA D B` with `k = log₂ b + 1`, which is
  `O((D + B + 2)⁶ · (b + 1) log (b + 1))`.

So for a fixed machine, a block of `b` steps costs `O(N + b log b)`, against `O(b · N)` for
stepping the universal machine `b` times. The recursion `simDC` and its cost recurrence
`eval_le` are those of `Turing.MultiTapeTM.Universal.computableInO_universal_nlogn`; new here are
the existence and uniqueness of evaluations on all windows, and the composition of cutting,
simulating and pasting.
-/

public section

namespace Turing.MultiTapeTM.Universal.Windowed

open ComputableInO

/-! ### Evaluations of the recursion -/

/-- The recursion has an evaluation on every problem of at most `2 ^ k` steps. -/
private lemma eval_exists (d : Desc) (k : ℕ) :
    ∀ n w, n ≤ 2 ^ k → ∃ c, simDC.Eval baseCost nodeCost (d, n, w) (sim d n w) c := by
  induction k with
  | zero =>
    intro n w hn
    have hn1 : n ≤ 1 := by simpa using hn
    exact ⟨baseCost (d, n, w), simDC_base_eq hn1 w ▸ .base (by simp [simDC, hn1])⟩
  | succ k ih =>
    intro n w hn
    by_cases hn1 : n ≤ 1
    · exact ⟨baseCost (d, n, w), simDC_base_eq hn1 w ▸ .base (by simp [simDC, hn1])⟩
    obtain ⟨c₁, h₁⟩ := ih (firstHalf n) (extract (firstHalf n) w) (by unfold firstHalf; omega)
    obtain ⟨c₂, h₂⟩ := ih (n / 2)
      (extract (n / 2) (restore (firstHalf n) w (sim d (firstHalf n) (extract (firstHalf n) w)).1))
      (by omega)
    have hnode := DivConq.Eval.node (D := simDC) (a := (d, n, w))
      (by simp only [simDC, decide_eq_false_iff_not]; omega) h₁ h₂
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rw [sim_add_two]
    exact ⟨_, hnode⟩

/-- **Evaluations are unique**: the solution and the cost of an evaluation are determined by the
problem. -/
private lemma eval_unique {a : Prob} {s₁ s₂ : Sol} {c₁ c₂ : ℕ}
    (h₁ : simDC.Eval baseCost nodeCost a s₁ c₁) (h₂ : simDC.Eval baseCost nodeCost a s₂ c₂) :
    s₁ = s₂ ∧ c₁ = c₂ := by
  induction h₁ generalizing s₂ c₂ with
  | base hb =>
    cases h₂ with
    | base _ => exact ⟨rfl, rfl⟩
    | node hb' _ _ => simp [hb] at hb'
  | node hb e₁ e₂ ih₁ ih₂ =>
    cases h₂ with
    | base hb' => simp [hb] at hb'
    | node _ f₁ f₂ =>
      obtain ⟨rfl, rfl⟩ := ih₁ f₁
      obtain ⟨rfl, rfl⟩ := ih₂ f₂
      exact ⟨rfl, rfl⟩

/-- The cost of evaluating the windowed simulation of a block. -/
noncomputable def blockCost (a : Prob) : ℕ :=
  Classical.choose (eval_exists a.desc (Nat.log 2 a.steps + 1) a.steps (extract a.steps a.win)
    (Nat.lt_pow_succ_log_self (by norm_num) _).le)

private lemma blockCost_spec (a : Prob) :
    simDC.Eval baseCost nodeCost (a.desc, a.steps, extract a.steps a.win)
      (sim a.desc a.steps (extract a.steps a.win)) (blockCost a) :=
  Classical.choose_spec (eval_exists a.desc (Nat.log 2 a.steps + 1) a.steps
    (extract a.steps a.win) (Nat.lt_pow_succ_log_self (by norm_num) _).le)

/-- **The cost of a block, on windows within the size invariant**: `O((b + 1) log (b + 1))` for a
fixed description and cell bound. -/
theorem blockCost_le {a : Prob} {B : ℕ} (hDB : descLen a.desc ≤ B)
    (hw : WInv (descLen a.desc) B 0 (2 * a.steps + 1) (extract a.steps a.win)) :
    blockCost a ≤ 2 ^ (Nat.log 2 a.steps + 1 + 1) * (Nat.log 2 a.steps + 1 + 1) *
      costA (descLen a.desc) B := by
  obtain ⟨c, hc, hle⟩ := eval_le a.desc hDB (Nat.log 2 a.steps + 1) a.steps
    (extract a.steps a.win) (Nat.lt_pow_succ_log_self (by norm_num) _).le hw
  rw [(eval_unique (blockCost_spec a) hc).2]
  exact hle

/-! ### The parts of a block -/

/-- The time of cutting the windows of radius `b`. -/
private def Tc (a : Prob) : ℕ := (a.win.2.length + 1) * ((eProb a).length + 1)

/-- Cutting the windows of radius `b`, keeping the description and `b`. -/
private lemma cutProb_inO :
    ComputableInO (fun a : Prob => ((a.1, a.2.1, extract a.2.1 a.2.2) : Prob))
    eProb eProb Tc Tc := by
  have hex := extract_inO.comp (prob_n.prod prob_w)
  refine ((prob_d.prod (prob_n.prod hex)).mono 8 (fun a => ?_) (fun a => ?_)).of_enc_eq
    fun a => rfl
  all_goals
    have h₁ : (encProd encUnary eWin (a.2.1, a.2.2)).length ≤ (eProb a).length := by
      rw [length_eProb]
      simp only [length_encProd, encUnary_apply, List.length_replicate, Prob.desc, Prob.steps,
        Prob.win]
      omega
    have h₂ := Nat.mul_le_mul_left (a.2.2.2.length + 1) (Nat.add_le_add_right h₁ 1)
    have h₃ : (eProb a).length + 1 ≤ (a.2.2.2.length + 1) * ((eProb a).length + 1) :=
      Nat.le_mul_of_pos_left _ (by omega)
    simp only [Tc, Prob.win] at *
    omega

/-- The windowed simulation of a block, by the divide-and-conquer recursion. -/
private lemma sim_inO :
    ComputableInO (fun a : Prob => sim a.1 a.2.1 (extract a.2.1 a.2.2)) eProb eSol
    (fun a => (eProb a).length + Tc a + Tc a + blockCost a)
    (fun a => (eProb a).length + Tc a + Tc a + blockCost a) :=
  ComputableInO.divConq simDC cutProb_inO isBase_inO base_inO left_inO mid_inO join_inO
    (cb := baseCost) (cn := nodeCost) (fun _ _ => le_rfl) (fun _ _ _ _ => le_rfl) blockCost_spec

/-- The saved data of a block: its length and the outer windows. -/
private lemma saved_inO :
    ComputableInO (fun a : Prob => ((a.2.1, a.2.2, []) : Saved)) eProb eSaved
    (fun a => (eProb a).length + ((eProb a).length + (eProb a).length))
    (fun a => (eProb a).length + ((eProb a).length + (eProb a).length)) :=
  prob_n.prod (prob_w.prod (const (encMid := encList encUnary) []))

/-- The cost of a block: cutting, the recursion, and pasting back. -/
@[expose] noncomputable def Tblk (a : Prob) : ℕ :=
  (a.win.2.length + 1) ^ 2 * ((eProb a).length + 1 + blockCost a)

/-- **A block is computable within `(m + 1)² · (N + 1 + E)`**, for `m` windows, an encoded problem
of length `N` and the evaluation cost `E = blockCost`. -/
theorem block_inO : ComputableInO (fun a : Prob => block a.1 a.2.1 a.2.2) eProb eSol Tblk Tblk := by
  have hpair := saved_inO.prod sim_inO
  obtain ⟨cs, hcs⟩ := sim_inO.length_le_time
  have h := join_inO.comp hpair
  have hblk : ∀ a : Prob, eSol (block a.1 a.2.1 a.2.2) =
      eSol (simDC.join ((a.2.1, a.2.2, []), sim a.1 a.2.1 (extract a.2.1 a.2.2))) := fun a => by
    simp [block, simDC]
  refine (h.of_enc_eq (g := fun a : Prob => block a.1 a.2.1 a.2.2) hblk).weaken ?_ ?_ <;>
  · refine ⟨3 * cs + 20, fun a => ?_⟩
    have hsol := hcs a
    have hsav : (eSaved (a.2.1, a.2.2, [])).length ≤ 2 * (eProb a).length + 2 := by
      rw [length_eProb]
      simp only [length_encProd, encUnary_apply, List.length_replicate, encList_nil,
        List.length_nil, Prob.desc, Prob.steps, Prob.win]
      omega
    have hq : (encProd eSaved eSol ((a.2.1, a.2.2, []),
        sim a.1 a.2.1 (extract a.2.1 a.2.2))).length ≤
        4 * (eProb a).length + 5 + cs * ((eProb a).length + Tc a + Tc a + blockCost a + 1) := by
      rw [length_encProd]
      dsimp only
      omega
    simp only [Tblk, Tj, Prob.win]
    set N := (eProb a).length
    set E := blockCost a
    set m1 := a.2.2.2.length + 1
    set Q := (encProd eSaved eSol ((a.2.1, a.2.2, []),
      sim a.1 a.2.1 (extract a.2.1 a.2.2))).length
    have hTc : Tc a = m1 * (N + 1) := rfl
    rw [hTc] at hq ⊢
    have hm1 : 1 ≤ m1 := by omega
    set X := m1 ^ 2 * (N + 1 + E) with hX
    have e1 : m1 * (N + 1 + E) ≤ X := by
      rw [hX, sq, mul_assoc]; exact Nat.le_mul_of_pos_left _ hm1
    have e3 : N + 1 + E ≤ X := (Nat.le_mul_of_pos_left _ hm1).trans e1
    have e2 : m1 * m1 * (N + 1) ≤ X := by
      rw [hX, sq]; exact Nat.mul_le_mul_left _ (by omega)
    have e4 : m1 * (N + 1) ≤ X := (Nat.mul_le_mul_left _ (by omega)).trans e1
    have key : m1 * (Q + 1) ≤ 6 * X + cs * (3 * X) := by
      calc m1 * (Q + 1) ≤ m1 * (4 * N + 6 + cs * (N + m1 * (N + 1) + m1 * (N + 1) + E + 1)) :=
            Nat.mul_le_mul_left _ (by omega)
        _ = m1 * (4 * N + 6) + cs * (m1 * (N + 1 + E) + 2 * (m1 * m1 * (N + 1))) := by ring
        _ ≤ 6 * X + cs * (3 * X) := by
          have h6 : m1 * (4 * N + 6) ≤ 6 * X :=
            (Nat.mul_le_mul_left m1 (show 4 * N + 6 ≤ 6 * (N + 1 + E) by omega)).trans
              (by rw [mul_left_comm]; exact Nat.mul_le_mul_left 6 e1)
          have h3 := Nat.mul_le_mul_left cs
            (show m1 * (N + 1 + E) + 2 * (m1 * m1 * (N + 1)) ≤ 3 * X by omega)
          omega
    nlinarith [key, e3, e4]

end Turing.MultiTapeTM.Universal.Windowed
