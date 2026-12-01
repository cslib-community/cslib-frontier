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

end Turing.MultiTapeTM
