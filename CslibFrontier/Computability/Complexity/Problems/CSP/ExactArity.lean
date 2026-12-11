/-
Copyright (c) 2026 Samuel Schlesinger, Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PolyTime.CSP.Boolean
public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
import CslibFrontier.Computability.Complexity.Reduction.Guard

/-!
# Exact-arity satisfiability for fixed constraint languages

`Cslib.Complexity.ExactCSPSAT D arity sem` contains exactly the well-formed satisfiable instances
of a fixed constraint language over an arbitrary domain `D`, with variables numbered by arbitrary
natural numbers and encoded via `encCSP encRel encNat` (framed lists/pairs and binary variable
indices). The relation alphabet, its encoding, arities and semantics are fixed independently of
the instance ([Chen2006CSP], Definitions 3.1–3.3, arXiv v1, p. 6). Repeated variables, empty
scopes, nullary relations (`arity r = 0`) and empty relations are allowed; constraints with
incorrect scope lengths are rejected via `CSP.WellFormed`.

Boolean `Cslib.Complexity.CSPSAT` in `Computability.Complexity.Problems.CSP.Basic` is the
`D = Bool` specialization of `ExactCSPSAT`.

## Main definitions

* `Cslib.Complexity.ExactCSPSAT`: exact-arity satisfiability problem `CSP(Γ)` over domain `D`.

## Main results

* `Cslib.Complexity.ExactCSPSAT.polyTimeReducible_of_guard`: guarded polynomial-time compilation
  from `ExactCSPSAT` to any target decision problem.
-/

public section

namespace Cslib.Complexity

open Cslib.Logic.PL Turing.MultiTapeTM

/-- Exact-arity satisfiability problem `CSP(Γ)` over a domain `D` for a fixed constraint language
given by relation symbols `Rel`, arities `arity`, and list semantics `sem`. -/
@[expose] def ExactCSPSAT (D : Type*) {Rel : Type} (arity : Rel → ℕ)
    (sem : Rel → List D → Bool) : Set (CSP Rel ℕ) :=
  {F | F.WellFormed arity ∧ F.Satisfiable sem}

namespace ExactCSPSAT

variable {D : Type*} {Rel : Type}

/-- Membership separates exact-arity syntax from satisfiability. -/
theorem mem_iff (arity : Rel → ℕ) (sem : Rel → List D → Bool) (F : CSP Rel ℕ) :
    F ∈ ExactCSPSAT D arity sem ↔ F.WellFormed arity ∧ F.Satisfiable sem :=
  Iff.rfl

/-- **Guarded compilation.** A polynomial-time compiler that is faithful on well-formed
instances, followed by an exact-arity guard sending every malformed instance to a fixed instance
outside the target, reduces `ExactCSPSAT` to the target. -/
theorem polyTimeReducible_of_guard [Finite Rel] {β : Type} {encB : β ↪ List Bool}
    {B : Set β} (encRel : Rel ↪ List Bool) (arity : Rel → ℕ) (sem : Rel → List D → Bool)
    {compile : CSP Rel ℕ → β} (reject : β)
    (hcompile : ComputableInPolyTime compile (encCSP encRel encNat) encB)
    (hcorrect : ∀ F, F.WellFormed arity → (F.Satisfiable sem ↔ compile F ∈ B))
    (hreject : reject ∉ B) :
    PolyTimeReducible (encCSP encRel encNat) encB (ExactCSPSAT D arity sem) B :=
  .of_guard reject (CSP.computableInPolyTime_validArity encRel arity) hcompile hreject fun F => by
    rw [mem_iff, CSP.validArity_eq_true_iff]
    exact and_congr_right (hcorrect F)

end ExactCSPSAT

end Cslib.Complexity
