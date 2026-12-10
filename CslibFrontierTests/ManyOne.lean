/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.LogSpace.USTCON
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Reduction.ManyOne

/-! # Many-one reduction regression tests and restricted-axiom guards -/

set_option linter.privateModule false
-- Restricted-axiom `#print axioms` guards in this test module.
set_option linter.hashCommand false

namespace CslibFrontierTests.ManyOne

open Cslib Cslib.Complexity Turing.MultiTapeTM

/-- Regression test: the admissibility goal of an anonymous constructor is
`ComputableInPolyTime f encA encB` itself, not a beta-redex, so `fun_prop` proves it with no
`beta_reduce`. -/
example : PolyTimeReducible encBits encBits {w : List Bool | w.tail.headD false = true}
    {w | w.headD false = true} :=
  ⟨List.tail, by guard_target =ₛ ComputableInPolyTime List.tail encBits encBits; fun_prop,
    fun _ => Iff.rfl⟩

/-- Regression test: the admissibility goal of an anonymous constructor is
`ComputableInLogSpace f encA encA` itself, not a beta-redex. -/
example {α : Type} {encA : α ↪ List Bool} {A : Set α} : LogSpaceReducible encA encA A A :=
  ⟨fun a => a, by guard_target =ₛ ComputableInLogSpace (fun a => a) encA encA; exact .id,
    fun _ => Iff.rfl⟩

-- Concrete Bool flip reduction composed with its complement.
private theorem flip : ManyOneReducibleBy (fun _ => True)
    {b : Bool | b = false} {b : Bool | b = true} :=
  ⟨Bool.not, trivial, fun b => by cases b <;> simp⟩

example : ManyOneReducibleBy (fun _ => True) {b : Bool | b = false} {b : Bool | b = false} := by
  have back : ManyOneReducibleBy (fun _ => True)
      {b : Bool | b = true} {b : Bool | b = false} := by
    have hfalse : ({b : Bool | b = false}ᶜ : Set Bool) = {b : Bool | b = true} := by
      ext b; cases b <;> simp
    have htrue : ({b : Bool | b = true}ᶜ : Set Bool) = {b : Bool | b = false} := by
      ext b; cases b <;> simp
    simpa only [hfalse, htrue] using flip.compl
  exact flip.trans (fun _ _ _ _ => trivial) back

/-! ### Restricted-axiom guards -/

/--
info: 'Cslib.Complexity.ManyOneReducibleBy.refl' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Complexity.ManyOneReducibleBy.refl

/--
info: 'Cslib.Complexity.ManyOneReducibleBy.trans' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Complexity.ManyOneReducibleBy.trans

/--
info: 'Cslib.Complexity.ManyOneReducibleBy.mono' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Complexity.ManyOneReducibleBy.mono

/--
info: 'Cslib.Complexity.ManyOneReducibleBy.compl' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Complexity.ManyOneReducibleBy.compl

/--
info: 'Cslib.Complexity.ManyOneReducibleBy.lift' depends on axioms:
  [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Complexity.ManyOneReducibleBy.lift

/--
info: 'Cslib.Complexity.HardUnder.mono' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Complexity.HardUnder.mono

/--
info: 'Cslib.Complexity.HardUnder.trans' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Complexity.HardUnder.trans

/--
info: 'Cslib.Complexity.CompleteUnder.mono' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Complexity.CompleteUnder.mono

end CslibFrontierTests.ManyOne
