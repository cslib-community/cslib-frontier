/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.CappedRowTests
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Boolean

/-!
# The value procedures of the pop bounds in a frame

The pop test of the capped descent runs inside the frame of the row of the held node and asks a
procedure for the pop bounds of that row from its stored budget (`popOkData`). This file gives
that procedure: it loads the budget, computes the bound of the counts of the group with a
primitive of the budget and the group code (`popBound`), and compares the count with it.

## Main definitions

* `popBound`: the bound of the counts of a group, from the budget and the group code.
* `popOkValBody`: the procedure of the pop bounds in a frame.
* `popOkValSpec`: its specification.

## Main results

* `popOkData_eq_lt`: the pop bounds are a comparison with `popBound`.
* `popOkVal_call`: a call of the procedure answers the pop bounds of the row of the frame.
-/

@[expose] public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Turing.CounterProgram Turing.CounterProgram.WithCalls
open Cslib.LogSpaceDerandomization.FourthRootHierarchyParams Cslib.RowCompression NormalizedMoments
open PositionDescent

variable {P : ℕ} (p : EstimatorParams) (N tokens : ℕ)

/-- **The bound of the counts of a group** at a row of budget `M`, for the group code `ℓ`: two
more than the bound in `popOkData`, and `0` past the groups. -/
noncomputable def popBound (M ℓ : ℕ) : ℕ :=
  if ℓ < groups M then Nat.pair (descCount concreteParams.m p.walk N
    (dyadicSlack (groups M) (groups M - 1 - ℓ))) tokens + 2 else 0

/-- **The pop bounds are a comparison** of the count with `popBound`. -/
theorem popOkData_eq_lt (M ℓ n : ℕ) :
    popOkData p N tokens M ℓ n = decide (n < popBound p N tokens M ℓ) := by
  unfold popOkData popBound
  split_ifs with h
  · simp only [h, true_and, decide_eq_decide]
    omega
  · simp [h]

/-- **The procedure of the pop bounds in a frame** on `[ℓ, n]`: load the budget from the register
`bu`, compute `popBound` of the budget and `ℓ` with the primitive `pb`, and answer whether `n` is
below it. -/
def popOkValBody (bu pb : ℕ) : Stmt :=
  .seq (.load 2 bu) (.seq (.prim 3 pb [.reg 2, .reg 0]) (.assign 0 (.ltB (.reg 1) (.reg 3))))

/-- **The specification of the pop bounds in a frame** on `[ℓ, n]` in registers that hold the
frame of a row: the registers stay, and the value is `popOkData` of every row whose frame they
hold, within the budget `nb`. -/
def popOkValSpec (A : RowArgIdx) (Y : RowCallIdx) (s G nb : ℕ) : Spec where
  pre _ g args := ∃ (u v : ℕ) (r : DescentRow P), args = [u, v] ∧ FrameAt A Y r g ∧
    width g ≤ G ∧ u < 2 ^ s ∧ v < 2 ^ s
  post _ g args g' z := g' = g ∧ ∀ r : DescentRow P, FrameAt A Y r g →
    z = (popOkData p N tokens r.budget (args.getD 0 0) (args.getD 1 0)).toNat
  need _ _ _ := nb

variable {p N tokens}

/-- **A call of the pop bounds in a frame**: if the procedure `dp` has the body `popOkValBody`
with the primitive `pb` of `popBound` and the specification `popOkValSpec` under the selection
`sel`, then on registers that hold the frame of a row whose budget and bound at the group code `u`
fit the registers (`hfit`), it keeps them and answers the pop bounds of that row. At the rows of
the descent, the field `popOkVal` of `CapRowContracts` asks for exactly this call; its row guard
lets the caller derive the fit from that of the root. -/
theorem popOkVal_call {Q : WithCalls} {w : List Bool} {W G s : ℕ} {sel : ℕ → Spec}
    {A : RowArgIdx} {Y : RowCallIdx} {dp pb nb : ℕ}
    (hS : sel dp = popOkValSpec (P := P) p N tokens A Y s G nb)
    (hbody : Q.body dp = popOkValBody A.budget pb)
    (hpb : PrimComputes Q pb (popBound p N tokens))
    (hW : 4 * (2 * s + 1) ≤ W)
    (r : DescentRow P) (g₁ : List ℕ) (u v : ℕ) (hfa : FrameAt A Y r g₁) (hg : width g₁ ≤ G)
    (hu : u < 2 ^ s) (hv : v < 2 ^ s)
    (hfit : r.budget < 2 ^ s ∧ popBound p N tokens r.budget u < 2 ^ s) :
    (Spec.pick sel).Call Q w W G dp g₁ [u, v] nb fun g' z =>
      g' = g₁ ∧ z = (popOkData p N tokens r.budget u v).toNat ∧ z < 2 ^ s := by
  obtain ⟨hM, hb⟩ := hfit
  have hM' : g₁.getD A.budget 0 = r.budget := hfa.2.1
  have h1 : (popOkData p N tokens r.budget u v).toNat < 2 ^ s := by
    rw [popOkData_eq_lt]
    by_cases h : v < popBound p N tokens r.budget u <;> simp only [h, decide_true,
      decide_false, Bool.toNat_true, Bool.toNat_false] <;> omega
  rw [Spec.pick_call, hS]
  refine ⟨fun _ => ?_, ⟨u, v, r, rfl, hfa, hg, hu, hv⟩, le_rfl,
    fun g' z ⟨h₁, h₂⟩ => ⟨h₁, h₂ r hfa, h₂ r hfa ▸ h1⟩⟩
  rw [hbody]
  refine Triple.loadPrim_seq_of_small hpb hW hg ⟨by simp, by simp [hu, hv]⟩ (by omega)
    (by omega) (by omega) hM' (y := u) rfl hM hb fun hr₂ => ?_
  have e : (Expr.ltB (.reg 1) (.reg 3)).eval (write (write [u, v] 2 r.budget) 3
      (popBound p N tokens r.budget u)) = (popOkData p N tokens r.budget u v).toNat := by
    rw [Expr.eval_ltB, popOkData_eq_lt]
    simp only [Expr.eval, getD_write_self, getD_write_ne (show 1 ≠ 3 by omega),
      getD_write_ne (show 1 ≠ 2 by omega)]
    rfl
  refine Triple.assign_of_small (i := 0) hW hg hr₂ (by omega) (e ▸ h1) fun _ => ?_
  refine ⟨rfl, fun r' hfa' => ?_⟩
  rw [getD_write_self, e, ← hM', hfa'.2.1]
  rfl

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
