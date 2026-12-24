/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsTourVisit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsForms

/-!
# A visit that stops before a step out of its budget

The tour `0 → 1 → 2` on the counter in global register `1`, with the stop test accepting `1`.
The legal states are `0` and `1`, and the step out of the accepted state `1` needs the budget `1`,
more than the budget `0` of the calls of the visit (`spec_step_out`). The visit never steps out
of an accepted state, so its hypotheses (`Turing.CounterProgram.WithCalls.Tour.VisitHyp`) hold
within the budget `0` (`hyp`), and `Turing.CounterProgram.WithCalls.Tour.visit_triple` runs it:
it acts at `1`, returns `1`, and restores the counter.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.WithCallsTourVisit

open Turing CounterProgram WithCalls Tour

/-- The tour `0 → 1 → 2`, each state the only predecessor of the next. -/
private def line : Tour Unit ℕ where
  step z := if z.2 < 2 then some ((), z.2 + 1) else none
  pre y _ := if 0 < y.2 ∧ y.2 ≤ 2 then some ((), y.2 - 1) else none
  nc _ := 1
  idx _ := 0
  mark _ := false
  final _ := false

/-- The edge procedure on `[kind, i]`: the step (kind `0`) adds one to global register `1`, the
predecessor (kind `1`) subtracts one, and the index (kind `3`) is `0`. -/
private def edgeBody : Stmt :=
  .ite (.const 0) (.reg 0)
    (.ite (.const 1) (.reg 0) (.assign 0 (.const 0))
      (.seq (.load 2 1) (.seq (.store 1 (.sub (.reg 2) (.const 1))) (.assign 0 (.const 1)))))
    (.seq (.load 2 1) (.seq (.store 1 (.add (.reg 2) (.const 1))) (.assign 0 (.const 1))))

/-- The edge procedure `0`, the stop test `1` (the counter itself, which is `1` exactly at the
accepted legal state) and the action `2` (the constant `0`). -/
private def prog : WithCalls := ⟨[edgeBody, .load 0 1, .assign 0 (.const 0)], []⟩

/-- The specification: the step out of the counter `1` needs the budget `1`, every other call
`0`. -/
private def spec : Spec where
  pre _ _ _ := True
  post p g args g' v :=
    if p = 0 then
      if args.getD 0 0 = 0 then g' = write g 1 (g.getD 1 0 + 1) ∧ v = 1
      else if args.getD 0 0 = 1 then g' = write g 1 (g.getD 1 0 - 1) ∧ v = 1
      else g' = g ∧ v = 0
    else g' = g ∧ v = if p = 1 then g.getD 1 0 else 0
  need p g args := if p = 0 ∧ args.getD 0 0 = 0 ∧ g.getD 1 0 = 1 then 1 else 0

/-- The step out of the accepted state does not fit the budget `0` of the visit. -/
theorem spec_step_out (s : ℕ) (Q : List ℕ → ℕ → Prop) :
    ¬ spec.Call prog [] 100 20 0 [s, 1] [0, 0] 0 Q :=
  fun h => absurd h.2.2.1 (by simp [spec])

private theorem encNat_eight : (Cslib.Encoding.encNat 8).length = 4 := by decide

/-- The edge procedure meets its specification at the counters `k ≤ 2` and the stacks `s < 8`,
on the kinds `0`, `1` and `3`. -/
private theorem edge_holdsAt {s k c : ℕ} (hs : s < 8) (hk : k ≤ 2) (hc : c = 0 ∨ c = 1 ∨ c = 3) :
    spec.HoldsAt prog [] 100 20 0 [s, k] [c, 0] := by
  intro _
  change prog.Triple _ _ _ _ _ edgeBody _
  rcases hc with rfl | rfl | rfl
  · refine .ite (fun x ⟨hx, hlt⟩ => absurd hlt (by subst hx; simp)) ?_
    refine .seq (mid := (· = ([s, k], [0, 0, k]))) (.load fun g r ⟨h, _⟩ => ?_)
      (.seq (mid := (· = ([s, k + 1], [0, 0, k]))) (.store fun g r h => ?_)
        (.assign fun g r h => ?_))
    all_goals obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    · exact ⟨by cp_fits 8 [encNat_eight], by cp_fits 8 [encNat_eight], by simp [write]⟩
    · exact ⟨by cp_fits 8 [encNat_eight], by cp_fits 8 [encNat_eight], by simp [write]⟩
    · exact ⟨by cp_fits 8 [encNat_eight], by cp_fits 8 [encNat_eight], by simp [spec, write]⟩
  · refine .ite (.ite (fun x ⟨⟨hx, _⟩, hlt⟩ => absurd hlt (by subst hx; simp)) ?_)
      (fun x ⟨hx, hle⟩ => absurd hle (by subst hx; simp))
    refine .seq (mid := (· = ([s, k], [1, 0, k]))) (.load fun g r ⟨⟨h, _⟩, _⟩ => ?_)
      (.seq (mid := (· = ([s, k - 1], [1, 0, k]))) (.store fun g r h => ?_)
        (.assign fun g r h => ?_))
    all_goals obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    · exact ⟨by cp_fits 8 [encNat_eight], by cp_fits 8 [encNat_eight], by simp [write]⟩
    · exact ⟨by cp_fits 8 [encNat_eight], by cp_fits 8 [encNat_eight], by simp [write]⟩
    · exact ⟨by cp_fits 8 [encNat_eight], by cp_fits 8 [encNat_eight], by simp [spec, write]⟩
  · refine .ite (.ite (.assign fun g r ⟨⟨h, _⟩, _⟩ => ?_)
      (fun x ⟨⟨hx, _⟩, hle⟩ => absurd hle (by subst hx; simp)))
      (fun x ⟨hx, hle⟩ => absurd hle (by subst hx; simp))
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨by cp_fits 8 [encNat_eight], by cp_fits 8 [encNat_eight], by simp [spec, write]⟩

/-- The stop test and the action meet their specifications. -/
private theorem load_holdsAt {s k : ℕ} (hs : s < 8) (hk : k ≤ 2) :
    spec.HoldsAt prog [] 100 20 1 [s, k] [0] := by
  intro _
  refine .load fun g r h => ?_
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  exact ⟨by cp_fits 8 [encNat_eight], by cp_fits 8 [encNat_eight], by simp [spec, write]⟩

private theorem act_holdsAt {s k : ℕ} (hs : s < 8) (hk : k ≤ 2) :
    spec.HoldsAt prog [] 100 20 2 [s, k] [0, 0] := by
  intro _
  refine .assign fun g r h => ?_
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  exact ⟨by cp_fits 8 [encNat_eight], by cp_fits 8 [encNat_eight], by simp [spec, write]⟩

/-- The registers: the stack in global register `0`, the counter in global register `1`. -/
private def R (s : ℕ) (_ : Unit) (g : List ℕ) (z : Unit × ℕ) : Prop := g = [s, z.2]

/-- **The hypotheses of the visit hold within the budget `0`**, at the legal states `0` and `1`,
although the step out of the accepted state `1` needs the budget `1` (`spec_step_out`). -/
private theorem hyp : VisitHyp spec prog [] 100 20 line (fun z => z.2 ≤ 1) R 0 1 2 0 2 8 0 0 0 0
    (fun z => z.2 == 1) (fun θ _ => θ) (fun _ _ => 0) where
  step_legal {x y} hx hs hy := by
    simp only [line, beq_eq_false_iff_ne] at hx hs hy
    split_ifs at hy
    cases hy
    change _ + 1 ≤ 1
    omega
  pre_eq {x y} hx hs hy := by
    obtain ⟨⟨⟩, k⟩ := x
    simp only [line, beq_eq_false_iff_ne] at hx hs hy ⊢
    split_ifs at hy
    cases hy
    simpa using hx
  base_pos := by decide
  idx_lt _ _ := by simp [line]
  vis_eq h := by
    simp only [R] at h
    subst h
    rfl
  write s' h := by
    simp only [R] at h ⊢
    subst h
    rfl
  fits {s θ g z} h hz hs := by
    subst h
    cp_fits 8 [encNat_eight]
  step {s θ g z} h hz hst hs := by
    obtain ⟨⟨⟩, k⟩ := z
    simp only [R, beq_eq_false_iff_ne] at h hz hst
    obtain rfl : k = 0 := by omega
    subst h
    exact ⟨edge_holdsAt hs (by omega) (.inl rfl), trivial, by simp [spec], fun g' v h => by
      simpa [spec, line, R, write] using h⟩
  pre {s θ g x y} h hx hst hy hs := by
    obtain ⟨⟨⟩, k⟩ := x
    simp only [beq_eq_false_iff_ne] at hx hst
    obtain rfl : k = 0 := by omega
    obtain rfl : y = ((), 1) := by simpa [line] using hy.symm
    simp only [R] at h
    subst h
    exact ⟨edge_holdsAt hs (by omega) (.inr (.inl rfl)), trivial, by simp [spec],
      fun g' v h => by simpa [spec, line, R, write] using h⟩
  idx {s θ g z} h hz hst hs := by
    subst h
    exact ⟨edge_holdsAt hs (by omega) (.inr (.inr rfl)), trivial, by simp [spec],
      fun g' v h => by simpa [spec, line] using h⟩
  stop_call {s θ g z} h hz hs := by
    subst h
    refine ⟨load_holdsAt hs (by omega), trivial, by simp [spec], fun g' v h => ?_⟩
    simp only [spec] at h
    refine ⟨h.1, ?_⟩
    rw [h.2]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    obtain h0 | h1 : z.2 = 0 ∨ z.2 = 1 := by omega
    · simp [h0]
    · simp [h1]
  act_call {s θ g z} h hz hs _ := by
    subst h
    exact ⟨act_holdsAt hs (by omega), trivial, by simp [spec], fun g' v h => by
      simpa [spec, R] using h⟩

/-- **The visit runs**: from the counter `0` with the empty stack it acts at the accepted state `1`
(by the constant `0`), returns `1`, and restores the registers. -/
example : prog.Triple [] 100 20 57 (· = ([0, 0], [0, 0, 0])) (visitBody 0 1 2 0 2) fun x =>
    x.1 = [0, 0] ∧ x.2.getD 0 0 = 1 := by
  refine (visit_triple (z₀ := ((), 0)) (θ := ()) (s := 0) (sL := 3) (sV := 3) (N := 1)
    (ye := ((), 1)) hyp (by decide) le_rfl (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (fun _ _ _ => by decide) rfl (by decide) rfl (.inl rfl)
    (by decide)).conseq (fun _ h => h) ?_
  rintro x (⟨k, y, -, -, -, hR, hv⟩ | ⟨hno, -, -⟩)
  · exact ⟨hR, hv⟩
  · exact absurd (hno 1 ((), 1) rfl) (by decide)

end CslibFrontierTests.WithCallsTourVisit
