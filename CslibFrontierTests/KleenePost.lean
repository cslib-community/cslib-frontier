/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Foundations.Computability.KleenePost
import CslibFrontier.Foundations.Computability.KleenePostJump

/-! Concrete boundary tests for stage-bounded oracle evaluation (`evaln`), diagonal halting
membership/non-membership, and positive/negative witness-search cases in `KleenePost`. -/

namespace CslibFrontierTests.KleenePost

open Nat.RecursiveIn Nat.RecursiveIn.Code

private def succOracle : Code := comp succ oracle

/-! ### Stage-bounded evaluation boundaries -/

example : evaln [7, 3] 2 oracle 1 = some 3 := by simp [evaln]
example : evaln [7] 2 oracle 1 = none := by simp [evaln]
example : evaln [7, 3] 1 oracle 1 = none := by simp [evaln]

/-- Intermediate values are also bounded by the stage: `3` is too large at stage `2`, while stage
`4` suffices. -/
example : evaln [7, 3] 2 succOracle 1 = none ∧ evaln [7, 3] 4 succOracle 1 = some 4 := by
  simp [evaln, succOracle]

/-! ### Diagonal halting set and witness search -/

example : Encodable.encode Nat.Partrec.Code.zero ∈ KleenePost.halting := by
  simp [KleenePost.halting, Nat.Partrec.Code.eval, pure, PFun.pure]

example :
    Encodable.encode (Nat.Partrec.Code.rfind' Nat.Partrec.Code.succ) ∉ KleenePost.halting := by
  intro h
  have hdom : (Nat.rfind fun _ => Part.some false).Dom := by
    simpa [KleenePost.halting, Nat.Partrec.Code.eval] using h
  obtain ⟨_, hn, _⟩ := Nat.rfind_dom.mp hdom
  simp at hn

private theorem haltsPred_succOracle_pos :
    KleenePost.haltsPred succOracle [false] 1
      (Encodable.encode (([false, true] : List Bool), 3, 2)) :=
  ⟨([false, true], 3, 2), Encodable.encodek _, ⟨[true], rfl⟩, by
    simp [KleenePost.bits, evaln, succOracle]⟩

/-- Negative witness-search case: `[false]` is too short for `succOracle` on input `1`. -/
example :
    ¬KleenePost.haltsPred succOracle [false] 1
      (Encodable.encode (([false] : List Bool), 2, 1)) := by
  rintro ⟨p, hp, _, heval⟩
  rw [Encodable.encodek] at hp
  injection hp with h_eq
  subst h_eq
  simp [KleenePost.bits, evaln, succOracle] at heval

private theorem evaln_rfind_succ_eq_none (σ : List ℕ) :
    ∀ k x, evaln σ k (Code.rfind' Code.succ) x = none
  | 0, _ => by simp [evaln]
  | k + 1, x => by
    simp only [evaln, Nat.unpaired, Nat.pair_unpair, Option.bind_eq_bind]
    by_cases hx : x ≤ k
    · simp [hx, evaln_rfind_succ_eq_none σ k]
    · simp [hx]

private theorem not_halts_rfind_succ (τ : List Bool) (x : ℕ) :
    ¬KleenePost.Halts (Code.rfind' Code.succ) τ x := by
  rintro ⟨p, _, heval⟩
  rw [evaln_rfind_succ_eq_none] at heval
  exact Option.not_mem_none _ heval

/-- The reduction `halts_reducibleTo_halting` separates a halting instance from a non-halting one.
-/
example :
    ∃ K : (Code × List Bool × ℕ) → ℕ,
      Primrec K ∧
      K (succOracle, [false], 1) ∈ KleenePost.halting ∧
      K (Code.rfind' Code.succ, [], 0) ∉ KleenePost.halting := by
  obtain ⟨K, hK, hred⟩ := KleenePost.halts_reducibleTo_halting
  refine ⟨K, hK, (hred succOracle [false] 1).mp ?_,
    fun hmem => not_halts_rfind_succ [] 0 ((hred (Code.rfind' Code.succ) [] 0).mpr hmem)⟩
  exact (KleenePost.Halts_iff_exists_haltsPred succOracle [false] 1).mpr
    ⟨_, haltsPred_succOracle_pos⟩

end CslibFrontierTests.KleenePost
