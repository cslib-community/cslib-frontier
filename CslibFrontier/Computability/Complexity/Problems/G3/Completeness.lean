/-
Copyright (c) 2027 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.LogSpace
public import CslibFrontier.Computability.Complexity.Problems.G3
public import CslibFrontier.Init
-- Uses the private writer, its acceptance equivalence, and its framed-length bound.
import all CslibFrontier.Computability.Complexity.Problems.G3.Writer
import CslibFrontier.Computability.Complexity.Classes.Alternation.TimeInSpace

/-!
# Logspace completeness of the Boolean formula game for E

A deterministic exponential-time decider gives an alternating linear-space decider. The logspace
writer turns its bounded-space configurations into a Boolean formula game. This is a native result
for `encG3Binary`, not a claim about malformed binary strings or the sharper decision-time bound
in the paper.

## Main results

`G3.reduces_with_length` bounds the length of the reduction, and `G3.logSpaceComplete` proves
completeness for the framed binary encoding.

## References

* [Stockmeyer and Chandra, *Provably Difficult Combinatorial Games*][StockmeyerChandra1979]
-/

/-!
## The native many-one reduction to G₃

An exponentially time-bounded decider gives an alternating decider using
linear work space. The writer copies the supplied input encoding, builds
the game for that alternating machine, and outputs a framed G₃ instance.
-/

namespace Cslib.Complexity.G3

open Turing.MultiTapeTM
open Cslib.Encoding
open Turing.MultiTapeATM.G3GameEmitter (emitGame emitGame_logSpace)
open Turing.MultiTapeATM.G3GameEmitterCorrect (emitGame_eq emitGame_mem_iff)
open Turing.MultiTapeATM.G3GameSize (instanceFromView_length_le)

/-- The native logspace reduction to G₃ has framed length at most
`C * (n + 1) * Nat.log2 (n + 2)` for input length `n`, for a constant `C`
depending on the source problem [Stockmeyer and Chandra, Lemma 3.2][StockmeyerChandra1979]. -/
public theorem reduces_with_length {α : Type} {enc : α ↪ List Bool} {A : Set α} (hA : A ∈ E enc) :
    ∃ (f : α → G3Instance) (C : ℕ),
      ComputableInLogSpace f enc encG3Binary ∧
      (∀ a, a ∈ A ↔ f a ∈ G3) ∧
      ∀ a, (encG3Binary (f a)).length ≤
        C * ((enc a).length + 1) * Nat.log2 ((enc a).length + 2) := by
  obtain ⟨clock, hclock⟩ := mem_E_iff.mp hA
  have hspace : A ∈ ASPACE enc id :=
    DTIME_two_pow_mul_subset_ASPACE_of_spaceConstructible spaceConstructible_id
      Nat.log2_le_self clock hclock
  obtain ⟨k, State, hfinite, atm, c, d, h⟩ := hspace
  let _ : Fintype State := Fintype.ofFinite State
  classical
  have hcopy : ComputableInLogSpace (fun a => enc a) enc encBits := .of_eq fun _ => rfl
  obtain ⟨C, hlength⟩ := instanceFromView_length_le atm c d
  refine ⟨fun a => emitGame atm c d (enc a), C, (emitGame_logSpace atm c d).comp' hcopy, ?_, ?_⟩
  · intro a
    obtain ⟨hbound, haccept⟩ := h.recognizesInSpace a
    exact haccept.trans (emitGame_mem_iff atm c d (enc a) hbound).symm
  · intro a
    change (encG3Binary (emitGame atm c d (enc a))).length ≤ _
    rw [emitGame_eq]
    exact hlength (enc a)

/-- Every problem in `E` reduces to `G3` in native logarithmic space. -/
public theorem logSpaceHard : LogSpaceHard @E encG3Binary G3 := by
  intro α enc A hA
  obtain ⟨f, _, hf, hcorrect, _⟩ := reduces_with_length hA
  exact ⟨f, hf, hcorrect⟩

/-- The framed Boolean formula game is `E`-complete under native logspace many-one
reductions [Stockmeyer and Chandra, Theorem 3.1][StockmeyerChandra1979]. -/
public theorem logSpaceComplete : LogSpaceComplete @E encG3Binary G3 :=
  ⟨G3_mem_E, logSpaceHard⟩

end Cslib.Complexity.G3

/-! A two-branch machine checks both turn conventions on the empty word. -/

namespace Turing.MultiTapeATM.G3GameWitness

open Cslib.Complexity MultiTapeTM
open G3GameEmitter (emitGame)
open G3GameEmitterCorrect (emitGame_mem_iff)

private def firstChoice (univ : Bool) : MultiTapeATM 0 Bool Unit where
  toPTM := {
    initial := ()
    tr _ _ _ _ b := MultiTapeMachine.Action.emptyOracleEquiv.symm {
      inputTape := 0
      workTapes := Fin.elim0
      output := some b
      state := none } }
  universal _ := univ

private theorem firstChoice_space (univ : Bool) :
    (firstChoice univ).toPTM.toNTM.RunsInSpace [] 0 := by
  intro p
  simp only [MultiTapeNTM.ComputationPath.space, MultiTapeNTM.RunPath.space,
    Fin.sum_univ_zero, le_refl]

private theorem accepts_firstChoice_iff (univ : Bool) :
    (firstChoice univ).Accepts [] ↔ univ = false := by
  let atm := firstChoice univ
  let start := atm.toPTM.toNTM.initCfg []
  have hs : start.state = some () := rfl
  have hnext (b : Bool) : (atm.next b start).state = none ∧ (atm.next b start).output = [b] := by
    rw [atm.next_of_state hs]
    exact ⟨rfl, rfl⟩
  have hbranch (b : Bool) (n : ℕ) : atm.AcceptsWithin n (atm.next b start) ↔ b = true := by
    rw [atm.acceptsWithin_of_halted (hnext b).1, (hnext b).2]
    simp only [List.cons.injEq, and_true]
  change (∃ n, atm.AcceptsWithin n start) ↔ univ = false
  constructor
  · rintro ⟨n, hn⟩
    cases n with
    | zero => exact (atm.not_acceptsWithin_zero hs hn).elim
    | succ n =>
      by_contra hb
      have hu : atm.universal () = true := Bool.eq_true_of_not_eq_false hb
      have hn' := (atm.acceptsWithin_succ_of_universal hs hu).mp hn false
      exact Bool.false_ne_true ((hbranch false n).mp hn')
  · intro hb
    have hu : atm.universal () = false := hb
    exact ⟨1, (atm.acceptsWithin_succ_of_existential hs hu).mpr
      ⟨true, (hbranch true 0).mpr rfl⟩⟩

private example : emitGame (firstChoice false) 0 0 [] ∈ G3 :=
  (emitGame_mem_iff _ _ _ _ (firstChoice_space false)).mpr ((accepts_firstChoice_iff false).mpr rfl)

private example : emitGame (firstChoice true) 0 0 [] ∉ G3 :=
  fun hw => Bool.false_ne_true ((accepts_firstChoice_iff true).mp
    ((emitGame_mem_iff _ _ _ _ (firstChoice_space true)).mp hw)).symm

end Turing.MultiTapeATM.G3GameWitness
