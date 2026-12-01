/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ProcSystem
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp

/-!
# Tests for procedures

The sum of the first `n` answers, as a procedure with a loop. A saved frame holds the partial sum
and the index.
-/

public section

namespace CslibFrontierTests.Procedures

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace

/-- The encoding of the requests: an index, or no request. -/
noncomputable abbrev encQ : Option ℕ ↪ List Bool := encOption encNat

/-- A round: ask for a number, and add it. -/
noncomputable def round : Proc (encPair encNat (encPair encNat encNat)) encQ encNat encNat :=
  Proc.ask (fun (_, _, i) => some i) (fun ((_, r, _), v) => r + v)
    (budget_optionSome (snd encNat (encPair encNat encNat)).snd')
    (budget_natAdd (fst (encPair encNat (encPair encNat encNat)) encNat).snd'.fst' (snd _ _))

/-- The sum of the first `n` answers. -/
noncomputable def sum : Proc encNat encQ encNat encNat :=
  round.forRange none (fun _ => 0) (fun _ => 0) (fun n => n) (budget_const 0) (budget_const 0)
    (budget_id (.refl _)) (fun _ _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ _ _ _ => trivial)

/-- The run of the procedure. -/
theorem run_sum (x : ℕ → ℕ) (n : ℕ) :
    ((sum.script n).run (fun q s => (q.elim 0 x, s)) ()).1 = ∑ i ∈ Finset.range n, x i := by
  rw [sum, Proc.run_forRange (g := fun r i => r + x i) rfl n fun r i => rfl]
  have h (k : ℕ) : (List.range' 0 k).foldl (fun r i => r + x i) 0 =
      ∑ i ∈ Finset.range k, x i := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.range'_concat, List.foldl_append, ih, Finset.sum_range_succ]
      simp
  simpa using h n

/-- A frame that is saved at a request holds the index and a partial sum. -/
theorem length_sum {n i : ℕ} {z : sum.Z} (h : sum.Saves n z (some i)) :
    ∃ r, i < n ∧ (sum.enc z).length = 4 * (encNat r).length + 2 * (encNat i).length + 5 := by
  obtain ⟨r, j, z', -, hj, -, h, hz⟩ := Proc.saves_forRange h (by simp)
  obtain rfl : i = j := by
    have h' : some i = some j := h
    simpa using h'
  exact ⟨r, hj, hz⟩

end CslibFrontierTests.Procedures
