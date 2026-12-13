/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.MPC.Basic

/-!
# Rabin Oblivious Transfer

Defines Rabin's erasure oblivious transfer ("Rabin-OT", motivated by [Rabin1981]) as a two-party
ideal oracle and ideal functionality in the `MultiOracleSpec` framework of
`Cslib.Crypto.Protocols.MPC` (relates to #1212): the sender (slot `0`) submits a bit `b`, the
receiver (slot `1`) submits `()`, and the receiver obtains `some b` with probability `1 / 2` and
`none` (an erasure) otherwise, while the sender learns nothing.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.rabinOTSpec`: the oracle specification.
* `Cslib.Crypto.Protocols.MPC.rabinOTAnswer`: the answer tuple for a fixed erasure coin.
* `Cslib.Crypto.Protocols.MPC.rabinOTWorld`,
  `Cslib.Crypto.Protocols.MPC.rabinOTFunctionality`: the ideal memoryless world and the ideal
  randomized functionality.

## Main results

* `Cslib.Crypto.Protocols.MPC.eval_rabinOTWorld`: the world draws a fair erasure coin.

## References

* [M. O. Rabin, *How to Exchange Secrets with Oblivious Transfer*][Rabin1981].
* [C. Crépeau, *Equivalence Between Two Flavours of Oblivious Transfers*][Crepeau1988].
-/

public section

namespace Cslib.Crypto.Protocols.MPC

open Cslib Cslib.Probability

/-- Two-party Rabin oblivious transfer oracle specification: slot `0` (sender) submits a bit and
receives `Unit`; slot `1` (receiver) submits `Unit` and receives an optional bit (`none` is an
erasure). -/
@[expose, reducible] def rabinOTSpec : MultiOracleSpec where
  Op := Unit
  arity _ := 2
  Query _ := Fin.cases Bool (fun _ => Unit)
  Answer _ := Fin.cases Unit (fun _ => Option Bool)

/-- The answer tuple of `rabinOTSpec` for the erasure coin `u`: `()` to the sender, and to the
receiver `some (q 0)` if `u` and `none` otherwise. -/
@[expose] def rabinOTAnswer (q : (s : Fin 2) → rabinOTSpec.Query () s) (u : Bool) :
    (s : Fin 2) → rabinOTSpec.Answer () s :=
  fun s => Fin.cases (motive := fun s => rabinOTSpec.Answer () s) ()
    (fun _ => if u then some (q 0) else none) s

/-- The ideal memoryless world of `rabinOTSpec`: it draws a fair erasure coin `u` and answers
`rabinOTAnswer q u`. -/
noncomputable def rabinOTWorld : MultiOracleWorld rabinOTSpec :=
  fun _ q => do
    let u ← ProbComp.uniform Bool
    return rabinOTAnswer q u

/-- The ideal two-party Rabin oblivious transfer functionality. -/
@[expose] noncomputable def rabinOTFunctionality :
    Functionality 2 (rabinOTSpec.Query ()) (rabinOTSpec.Answer ()) :=
  rabinOTWorld ()

/-- The Rabin world draws a fair erasure coin. -/
theorem eval_rabinOTWorld (q : (s : Fin 2) → rabinOTSpec.Query () s) :
    ProbComp.eval (rabinOTWorld () q) = (PMF.uniformOfFintype Bool).map (rabinOTAnswer q) := by
  simp [rabinOTWorld]

/-- The receiver's answer of `rabinOTAnswer`. -/
@[simp] theorem rabinOTAnswer_one (q : (s : Fin 2) → rabinOTSpec.Query () s) (u : Bool) :
    rabinOTAnswer q u 1 = if u then some (q 0) else none := rfl

end Cslib.Crypto.Protocols.MPC
