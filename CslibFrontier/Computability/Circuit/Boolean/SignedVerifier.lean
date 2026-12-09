/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Circuit.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Data.Fintype.Pi
import CslibFrontier.Computability.Circuit.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod

/-!
# Signed counts of Boolean verifiers

A guess can mark a positive output, a negative output or both. Its contribution is the
difference of the two indicators. This is the two-output convention of OpenAI's released
`BooleanChoice.pathCoefficient` for [OpenAI2026HamiltonianPermanent, §12.1], with the
integer coefficient evaluated in a commutative ring. A three-gate circuit selects the
requested sign from a single copy of the verifier. Summing over the sign bit recovers the
signed count, including when both outputs fire.

## Main results

* `map_signedPathCount` transports the signed integer coefficients to the target field.
* `size_requestedSignCircuit` and `signedPathCount_eq_sum_requestedSign` give the cost and
  signed semantics of the one-output circuit.
-/

namespace Cslib.Circuits.Boolean

open Finset

variable {ℓ g n : ℕ}

/-- The positive-output count minus the negative-output count over all private guesses.
The public bits come first and the guess follows. -/
@[expose] public noncomputable def signedPathCount (R : Type*) [CommRing R]
    (c : Circuit (fullSignature 2 Bool) (ℓ + g) 2) (x : Fin ℓ → Bool) : R :=
  ∑ y : Fin g → Bool, let out := c.eval fullInterpretation (Fin.append x y)
    (if out 0 then 1 else 0) - (if out 1 then 1 else 0)

/-- Specializing the coefficients preserves the signed count. In particular the unique
map from the integers gives the count over every field, including characteristic two. -/
@[simp] public theorem map_signedPathCount {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (c : Circuit (fullSignature 2 Bool) (ℓ + g) 2) (x : Fin ℓ → Bool) :
    f (signedPathCount R c x) = signedPathCount S c x := by
  simp only [signedPathCount, map_sum, map_sub, apply_ite f, map_one, map_zero]

/-- Append a sign bit to the circuit inputs. A clear bit requests the positive output
at index zero and a set bit the negative output at index one. -/
public def requestedSignCircuit (c : Circuit (fullSignature 2 Bool) n 2) :
    Circuit (fullSignature 2 Bool) (n + 1) 1 :=
  let gate (f : Bool → Bool → Bool) (a b : Fin 3) : Circuit (fullSignature 2 Bool) 3 1 :=
    Circuit.oneGate (.fn fun z => f (z 0) (z 1)) ![a, b]
  let either : Circuit (fullSignature 2 Bool) 2 1 :=
    Circuit.oneGate (.fn fun z => z 0 || z 1) id
  let selected := (gate (fun pos neg => pos && !neg) 0 2).append (gate (· && ·) 1 2)
  (either.comp selected).comp
    ((c.mapInputs Fin.castSucc).append (Circuit.wiring _ fun _ : Fin 1 => Fin.last n))

/-- All verifier gates are shared. The selector adds three full binary gates. -/
@[simp] public theorem size_requestedSignCircuit (c : Circuit (fullSignature 2 Bool) n 2) :
    (requestedSignCircuit c).size = c.size + 3 := by
  rfl

/-- The last bit selects which of the two outputs contributes. -/
@[simp] public theorem eval_requestedSignCircuit (c : Circuit (fullSignature 2 Bool) n 2)
    (x : Fin n → Bool) (neg : Bool) :
    (requestedSignCircuit c).eval fullInterpretation (Fin.snoc x neg) 0 =
      if neg then c.eval fullInterpretation x 1 else c.eval fullInterpretation x 0 := by
  simp only [requestedSignCircuit, Circuit.eval_comp, Circuit.eval_append, Circuit.eval_mapInputs,
    Circuit.eval_wiring, Fin.snoc_comp_castSucc]
  change ((c.eval fullInterpretation x 0 && !(Fin.snoc (α := fun _ => Bool) x neg (Fin.last n))) ||
    (c.eval fullInterpretation x 1 && Fin.snoc (α := fun _ => Bool) x neg (Fin.last n))) = _
  rw [Fin.snoc_last]
  cases neg <;> simp

/-- Capping a requested-sign circuit by the weight `+1` or `-1` of its last input gives
the signed count on the original public input. -/
public theorem signedPathCount_eq_sum_requestedSign (R : Type*) [CommRing R]
    (c : Circuit (fullSignature 2 Bool) (ℓ + g) 2) (x : Fin ℓ → Bool) :
    signedPathCount R c x = ∑ y : Fin (g + 1) → Bool,
      (if y (Fin.last g) then -1 else 1) *
        (if (requestedSignCircuit c).eval fullInterpretation
          (Fin.append (m := ℓ) (n := g + 1) x y) 0 then 1 else 0) := by
  rw [← (Fin.snocEquiv fun _ : Fin (g + 1) => Bool).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.snocEquiv_apply, Fin.snoc_last, Fin.append_snoc, eval_requestedSignCircuit,
    Fintype.sum_bool, Bool.false_eq_true, ite_false, ite_true, one_mul, neg_one_mul]
  simp [signedPathCount, sub_eq_add_neg, Finset.sum_add_distrib, add_comm]

end Cslib.Circuits.Boolean
