/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.BranchingProgram.TimeSpaceBNS

/-!
# Tests for Babai–Nisan–Szegedy oblivious branching program time–space tradeoffs

Strict-`module` client checks covering `ObliviousBP` evaluation and bridges
(`toBranchingProgram`, `ofMonoidProgram`), `labeledGIPSlice`, `labeledGIPLang_mem_P`, and
non-vacuous concrete instances of `bns_obliviousBP_timeSpace_tradeoff`,
`bns_branchingProgram_timeSpace_tradeoff`, and `bns_randomizedObliviousBP_timeSpace_tradeoff`.
-/

public section

namespace CslibFrontierTests.Computability.BranchingProgram.TimeSpaceBNS

open Cslib.BranchingPrograms Cslib.Communication

/-- Concrete width-2, length-2 `ObliviousBP` computing XOR on `Fin 2 → Bool`, together with its
`BranchingProgram` size and semantic bridge checks. -/
theorem xor_obliviousBP_bridge_check :
    let P : ObliviousBP (Fin 2) Bool 2 2 :=
      { var := id
        step := fun _ b s => if b then ⟨(s.val + 1) % 2, Nat.mod_lt _ (by decide)⟩ else s
        start := ⟨0, by decide⟩
        accept := fun s => s.val == 1 }
    P.eval ![false, false] = false ∧
      P.eval ![true, false] = true ∧
      P.eval ![true, true] = false ∧
      P.toBranchingProgram.size = 6 ∧
      ∀ x, P.toBranchingProgram.eval x = P.eval x := by
  intro P
  refine ⟨by decide, by decide, by decide, ?_, P.eval_toBranchingProgram⟩
  exact P.size_toBranchingProgram

/-- Concrete 2-instruction `MonoidProgram` computing XOR over `Function.End (Fin 2)` and its bridge
check via `ObliviousBP.ofMonoidProgram`. -/
theorem ofMonoidProgram_check :
    let flip : Function.End (Fin 2) := fun s => ⟨(s.val + 1) % 2, Nat.mod_lt _ (by decide)⟩
    let M : MonoidProgram (Fin 2) Bool (Function.End (Fin 2)) :=
      FreeMonoid.of (Instruction.cond 0 flip 1) * FreeMonoid.of (Instruction.cond 1 flip 1)
    let P := ObliviousBP.ofMonoidProgram M (0 : Fin 2) (fun s => s.val == 1)
    P.eval ![false, false] = false ∧
      P.eval ![true, false] = true ∧
      P.eval ![true, true] = false ∧
      ∀ x, P.eval x = ((M.eval x (0 : Fin 2)).val == 1) := by
  intro flip M P
  refine ⟨?_, ?_, ?_, ObliviousBP.eval_ofMonoidProgram M 0 _⟩
  · rw [ObliviousBP.eval_ofMonoidProgram]
    decide
  · rw [ObliviousBP.eval_ofMonoidProgram]
    decide
  · rw [ObliviousBP.eval_ofMonoidProgram]
    decide

/-- Boundary and non-degeneracy checks for `labeledGIPSlice` and `labeledGIPLang_mem_P`:
small slices (`n = 4`) always reject, while `n = 50` embeds `2`-party `NOF.gip` on `1`-bit blocks
with both accepting and rejecting inputs. -/
theorem labeledGIPSlice_and_mem_P_check :
    (labeledGIPLang : Set (List Bool)) ∈ Cslib.Complexity.P Turing.MultiTapeTM.encBits ∧
      (∀ z : Cslib.BitString 4, labeledGIPSlice 4 z = false) ∧
      ∃ z₁ z₀ : Cslib.BitString 50,
        labeledGIPSlice 50 z₁ = true ∧ labeledGIPSlice 50 z₀ = false := by
  refine ⟨labeledGIPLang_mem_P, fun z => ?_, ?_⟩
  · have hbw : labeledGIPBitWidth 4 = 3 := by decide
    simp only [labeledGIPSlice, hbw]
    split_ifs with h
    · omega
    · rfl
  · let X : Fin 2 → Finset (Fin 50) := fun j => {⟨j.val, by omega⟩}
    let β (j : Fin 2) : Fin 1 ≃ X j :=
      { toFun := fun _ => ⟨⟨j.val, by omega⟩, Finset.mem_singleton_self _⟩
        invFun := fun _ => 0
        left_inv := fun r => Fin.ext (by omega)
        right_inv := fun a => Subtype.ext (Finset.mem_singleton.mp a.property).symm }
    have hdisj : Pairwise fun j₁ j₂ : Fin 2 => Disjoint (X j₁) (X j₂) := by
      intro j₁ j₂ hne
      simp only [X, Finset.disjoint_singleton]
      intro heq
      exact hne (Fin.ext (congrArg (Fin.val : Fin 50 → ℕ) heq))
    have hX_half : ∀ (j : Fin 2), ∀ i ∈ X j, i.val < 50 / 2 := by
      intro j i hi
      rw [Finset.mem_singleton.mp hi]
      dsimp only
      omega
    have hbw50 : labeledGIPBitWidth 50 = 6 := by decide
    obtain ⟨z, hz⟩ := exists_bg_labeledGIPSlice_eq_gip (k := 2) (n := 50) (m := 1)
      (by decide) X β hdisj hX_half (by decide) (by decide) (by decide) (by rw [hbw50]; decide)
    refine ⟨embedPartyBlocks X β z (fun _ _ => true),
      embedPartyBlocks X β z (fun _ _ => false), ?_, ?_⟩
    · rw [hz, NOF.gip_fin_two]
      decide
    · rw [hz, NOF.gip_fin_two]
      decide

/-- Non-vacuous concrete application of `bns_obliviousBP_timeSpace_tradeoff` at `n = 64, T = 16`:
no width-1 oblivious branching program of length `16` computes `labeledGIPSlice 64`. -/
theorem bns_obliviousBP_rules_out_width_one (P : ObliviousBP (Fin 64) Bool 1 16) :
    ¬ ∀ x : Cslib.BitString 64, P.eval x = labeledGIPSlice 64 x := by
  intro hP
  have h := bns_obliviousBP_timeSpace_tradeoff (by decide) P hP (by decide)
  have hbw : labeledGIPBitWidth 64 = 7 := by decide
  simp only [hbw, Nat.clog_one_right, mul_zero] at h
  norm_num at h

/-- Non-vacuous concrete application of `bns_branchingProgram_timeSpace_tradeoff` at
`n = 64, T = 16`: no size-1 oblivious `BranchingProgram` of time `16` computes
`labeledGIPSlice 64`. -/
theorem bns_branchingProgram_rules_out_size_one (P : BranchingProgram (Fin 64) Bool)
    (hsize : P.size = 1) (hrun : P.RunsInTime 16) (hobl : P.IsOblivious 16) :
    ¬ ∀ x : Cslib.BitString 64, P.eval x = labeledGIPSlice 64 x := by
  intro hP
  have h := bns_branchingProgram_timeSpace_tradeoff P hrun hobl hP (by decide)
  have hbw : labeledGIPBitWidth 64 = 7 := by decide
  simp only [hbw, hsize, Nat.clog_one_right, mul_zero] at h
  norm_num at h

/-- Non-vacuous concrete application of `bns_randomizedObliviousBP_timeSpace_tradeoff` at
`n = 2048, T = 512`: no width-1 fixed-schedule randomized oblivious BP of length `512` solves
`labeledGIPSlice 2048` with error at most `1 / 3`. -/
theorem bns_randomizedObliviousBP_rules_out_width_one
    (R : RandomizedObliviousBP (Fin 2048) Bool 1 512) :
    ¬ R.Solves (1 / 3) (labeledGIPSlice 2048) := by
  intro hR
  have h := bns_randomizedObliviousBP_timeSpace_tradeoff (by decide) R hR (by decide)
  have hbw : labeledGIPBitWidth 2048 = 12 := by decide
  simp only [hbw, Nat.clog_one_right, mul_zero] at h
  norm_num at h

end CslibFrontierTests.Computability.BranchingProgram.TimeSpaceBNS
