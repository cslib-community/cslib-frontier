/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.CSP.Declared
public import CslibFrontier.Logics.Propositional.CSP.ToBoolean
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option

/-!
# Polynomial-time compilation of finite-domain CSPs to Boolean CSPs

These certificates are extracted unchanged from the fine-grained counting endpoint so that decision
and reduction modules can compile finite-domain CSPs via `CSP.toBoolean` without importing
fine-grained counting machinery.

## Main results

* `Cslib.Complexity.CSP.computableInPolyTime_bitScope`: native polynomial-time expansion of a
  variable index into its `b`-bit variable block.
* `Cslib.Complexity.CSP.computableInPolyTime_toBoolean`: native polynomial-time compilation from
  `DeclaredCSP Rel` to Boolean `CSP (Option Rel) ℕ`.
-/

public section

namespace Cslib.Complexity.CSP

open Cslib.Logic.PL Cslib.Logic.PL.CSP Turing.MultiTapeTM

variable {Rel : Type}

/-- Expanding a variable index `v` into its `b`-bit variable block `CSP.bitScope b v` is
computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_bitScope (b : ℕ) :
    ComputableInPolyTime (CSP.bitScope b) encNat (encList encNat) := by
  unfold CSP.bitScope
  exact ComputableInPolyTime.mapWithInput (ComputableInPolyTime.const (List.range b))
    (ComputableInPolyTime.binary_add.comp
      ((ComputableInPolyTime.binary_mul' (ComputableInPolyTime.fst encNat encNat)
          (ComputableInPolyTime.const b)).prod
        (ComputableInPolyTime.snd encNat encNat)))

/-- Compiling a finite-domain CSP on declared variables `0, …, N - 1` into its equivalent Boolean
CSP `x.formula.toBoolean q x.numVars` is computable in polynomial time from the native encoding
`encDeclaredCSP encRel`. -/
@[fun_prop]
theorem computableInPolyTime_toBoolean (encRel : Rel ↪ List Bool) (q : ℕ) :
    ComputableInPolyTime (fun x : DeclaredCSP Rel => x.formula.toBoolean q x.numVars)
      (encDeclaredCSP encRel)
      (encCSP (encSilentOption encRel) encNat) := by
  let b := CSP.bitWidth q
  let encIn := encDeclaredCSP encRel
  let encOutElem := encConstraint (encSilentOption encRel) encNat
  have hnone : ComputableInPolyTime
      (fun x : DeclaredCSP Rel =>
        (List.range x.numVars).map fun v =>
          (⟨none, CSP.bitScope b v⟩ : Constraint (Option Rel) ℕ))
      encIn (encList encOutElem) := by fun_prop
  have hsome : ComputableInPolyTime
      (fun x : DeclaredCSP Rel => x.formula.map fun c =>
        (⟨some c.rel, c.scope.flatMap (CSP.bitScope b)⟩ : Constraint (Option Rel) ℕ))
      encIn (encList encOutElem) := by fun_prop
  exact ComputableInPolyTime.listAppend' hnone hsome

end Cslib.Complexity.CSP
