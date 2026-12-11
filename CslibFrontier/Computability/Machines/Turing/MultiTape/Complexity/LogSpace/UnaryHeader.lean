/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.DecoderWordMachines

/-!
# Peeling unary headers in logarithmic space

A bit word prefixed by a zero-terminated unary count `1^m 0` can be split into the unary number `m`
and the remaining bit suffix using two finite-state transducers: one emitting the leading run of
`true` bits (`takeTruesT`) and one dropping leading `false` bits after negating (`dropFalsesT`),
followed by dropping the delimiter and restoring the suffix bits.

## Main results

* `Turing.MultiTapeTM.computableInLogSpace_splitUnary`: peeling one `1^m 0` unary header from a
  logspace-computed bit word gives both the unary count and the remaining suffix in logarithmic
  space.
-/

public section

namespace Turing.MultiTapeTM

/-- Emits the leading run of `true` bits of a word and ignores everything from the first `false`
onward. -/
private def takeTruesT : Transducer Bool Bool where
  q₀ := true
  step q b := (q && b, if q && b then [true] else [])
  final _ := []
  length_step_le q b := by cases q <;> cases b <;> simp
  length_final_le _ := by simp

private theorem takeTruesT_run_false (w : List Bool) : takeTruesT.run false w = [] := by
  induction w with
  | nil => rfl
  | cons b w ih => simpa [takeTruesT] using ih

private theorem takeTruesT_run (w : List Bool) :
    takeTruesT.run true w = List.replicate (w.takeWhile id).length true := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b
    · simpa [takeTruesT] using takeTruesT_run_false w
    · simpa [takeTruesT, List.replicate_succ] using ih

/-- **Peeling a `1^m 0` unary header in logarithmic space**: if a logspace-computed bit word `w a`
has the form `List.replicate (f a) true ++ false :: rest a`, then both the header count `f` (in
unary) and the suffix `rest` are computable in logarithmic space. -/
theorem computableInLogSpace_splitUnary {γ : Type} {encIn : γ ↪ List Bool}
    {w rest : γ → List Bool} {f : γ → ℕ}
    (hw : ComputableInLogSpace w encIn encBits)
    (hsplit : ∀ a, w a = List.replicate (f a) true ++ false :: rest a) :
    ComputableInLogSpace f encIn encUnary ∧ ComputableInLogSpace rest encIn encBits := by
  have htake : ComputableInLogSpace (fun u : List Bool => (u.takeWhile id).length)
      encBits encUnary :=
    takeTruesT.computableInLogSpace fun u => (takeTruesT_run u).symm
  have hdrop : ComputableInLogSpace (List.dropWhile (!·)) encBits encBits :=
    dropFalsesT.computableInLogSpace fun u => (dropFalsesT_run u).symm
  have htail : ComputableInLogSpace (List.tail : List Bool → List Bool) encBits encBits :=
    .of_tail fun _ => rfl
  have hf : ComputableInLogSpace f encIn encUnary :=
    (htake.comp' hw).congr_fun fun a => by
      rw [hsplit a, List.takeWhile_append_of_pos (by simp)]
      simp
  have hrest : ComputableInLogSpace rest encIn encBits :=
    ((ComputableInLogSpace.bitsMap (!·)).comp' (htail.comp' (hdrop.comp'
      ((ComputableInLogSpace.bitsMap (!·)).comp' hw)))).congr_fun fun a => by
      rw [hsplit a, List.map_append, List.map_replicate, List.map_cons,
        List.dropWhile_append_of_pos (by simp)]
      simp [List.map_map, Function.comp_def]
  exact ⟨hf, hrest⟩

end Turing.MultiTapeTM
