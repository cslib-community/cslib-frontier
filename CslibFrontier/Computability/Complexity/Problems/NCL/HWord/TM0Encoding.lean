/-
Copyright (c) 2026 Xuyang Peng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuyang Peng
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.NCL.HWord.TM0Equivalence
public import CslibFrontier.Computability.Machines.Turing.SingleTape.TM0WindowEncoding
public import CslibFrontier.Computability.Complexity.Problems.NCL.HWord.Problem
import CslibFrontier.Tactic.PolyTime

/-!
# Standard encodings of finite-window configurations and tape words

A configuration uses the standard structural encoding of its control, scanned symbol, and
two lists. Its configuration word is built by finite letter maps, reversal and concatenation.

## Main results

* `TM0Window.computableInPolyTime_numberedWord`: fixed finite numbering of the same word.
-/

public section

noncomputable section

namespace Cslib.Complexity.NCL.TM0Window
open Turing.TM0Window Turing.MultiTapeTM Cslib.PostCorrespondence.OfTM0.Letter
variable {Γ Q : Type} [Finite Γ] [Finite Q] [Fintype (Symbol Γ Q)]

/-- Number the actual stable tape word in its fixed finite alphabet. -/
@[expose] noncomputable def numberedWord (c : Cfg Γ Q) :
    List (Fin (Fintype.card (Symbol Γ Q))) :=
  (Rules.word (.stable c)).map (Fintype.equivFin (Symbol Γ Q))

/-- Fixed finite letter numbering preserves the polynomial-time word algorithm. -/
@[fun_prop]
theorem computableInPolyTime_numberedWord :
    ComputableInPolyTime (numberedWord (Γ := Γ) (Q := Q)) (encCfg (Γ := Γ) (Q := Q))
      (HWord.encWord (Fintype.card (Symbol Γ Q))) := by
  refine (ComputableInPolyTime.of_finite (encIn := encFinite (Symbol Γ Q))
      (Fintype.equivFin (Symbol Γ Q) : Symbol Γ Q → _)).map.comp
    (g := fun c : Cfg Γ Q => Rules.word (.stable c)) ?_
  have : ComputableInPolyTime (fun a : Γ => (sym (a, false) : Symbol Γ Q))
      (encFinite Γ) (encFinite (Symbol Γ Q)) := .of_finite _
  have : ComputableInPolyTime (fun a : Γ => (sym (a, true) : Symbol Γ Q))
      (encFinite Γ) (encFinite (Symbol Γ Q)) := .of_finite _
  have : ComputableInPolyTime (fun p : Q × Γ => (cell (.running p.1) (p.2, false) : Symbol Γ Q))
      (encProd (encFinite Q) (encFinite Γ)) (encFinite (Symbol Γ Q)) := .of_finite _
  dsimp only [Rules.word, Rules.frame]
  polytime

end Cslib.Complexity.NCL.TM0Window

end
