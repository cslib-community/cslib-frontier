/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (re-exports `Cslib.Encoding`)

public import CslibFrontier.Init
public import Cslib.Computability.Encoding.Delimit

/-! # Delimited words for the encoding machines

The encoding machines use `Cslib.Encoding.delimit` and its readers `Cslib.Encoding.undelimit` and
`Cslib.Encoding.dropDelimited`. They are re-exported to `Turing.MultiTapeTM`, next to the machines
that compute them, where a delimited word is also called a *frame*.
-/

namespace Turing.MultiTapeTM

export Cslib.Encoding (delimit undelimit dropDelimited delimit_nil delimit_cons length_delimit
  delimit_ne_nil undelimit_true_cons_cons dropDelimited_true_cons_cons undelimit_delimit
  undelimit_delimit_append dropDelimited_delimit_append delimit_append_inj delimit_injective)

public lemma delimit_eq (w : List Bool) : delimit w = w.flatMap (fun b => [true, b]) ++ [false] :=
  rfl

/-- Delimiting a unary block doubles its run of `true` bits before the delimiter. -/
public lemma delimit_replicate_true (n : ℕ) :
    delimit (List.replicate n true) = List.replicate (2 * n) true ++ [false] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih, Nat.mul_succ]

/-! Former names, here and as `alias`es in the modules of the machines. Nothing here uses them; they
are kept for changes in preparation that use only these, and removed by the next part of #7738. -/

/-- The former name of `Cslib.Encoding.delimit`. -/
public abbrev frame : List Bool → List Bool := Cslib.Encoding.delimit

public lemma length_frame (w : List Bool) : (frame w).length = 2 * w.length + 1 :=
  Cslib.Encoding.length_delimit w

public lemma frame_nil : frame [] = [false] := rfl

public lemma frame_cons (b : Bool) (w : List Bool) : frame (b :: w) = true :: b :: frame w := rfl

public lemma frame_ne_nil (w : List Bool) : frame w ≠ [] := Cslib.Encoding.delimit_ne_nil w

public lemma frame_append_inj {w w' u u' : List Bool} (h : frame w ++ u = frame w' ++ u') :
    w = w' ∧ u = u' :=
  Cslib.Encoding.delimit_append_inj h

end Turing.MultiTapeTM
