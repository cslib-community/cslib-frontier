/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Encoding.Certificate
public import Cslib.Computability.Circuit.Boolean.Complexity
public import CslibFrontier.Foundations.Data.BitString.Enumeration
import CslibFrontier.Computability.Circuit.Complexity
import Mathlib.Data.Nat.Find

/-!
# Executable Boolean circuit minimization

`synthesize? f s` enumerates the fixed-length certificates for De Morgan circuits with at most
`s` gates. It decodes every candidate and tests it on all inputs. It returns a circuit exactly
when the circuit complexity of `f` is at most `s`.

`minimize f` searches the gate budgets in increasing order and returns a smallest circuit.
The completeness of the De Morgan basis proves termination; the search itself is executable.
The output counts every constant, NOT, AND, and OR gate, and agrees with the existing
`complexity interpretation (single f)` measure. No running-time bound is asserted for synthesis.

## Main definitions

* `Cslib.Circuits.Boolean.synthesize?`: bounded exhaustive circuit synthesis.
* `Cslib.Circuits.Boolean.minimize`: exhaustive synthesis of a smallest circuit.

## Main results

* `Cslib.Circuits.Boolean.synthesize?_sound`: every returned circuit computes its target and
  meets the gate budget.
* `Cslib.Circuits.Boolean.isSome_synthesize?_iff`: synthesis succeeds exactly at gate budgets
  at least the circuit complexity of its target.
* `Cslib.Circuits.Boolean.minimize_computes`,
  `Cslib.Circuits.Boolean.size_minimize_eq_complexity`: correctness and optimal gate count.
-/

public section

namespace Cslib.Circuits.Boolean

variable {n s : ℕ}

/-- Exhaustively search the fixed-length encodings of circuits with at most `s` gates,
returning the first decoded circuit that agrees with `f` on every input. -/
@[expose]
def synthesize? (f : BooleanFunction n) (s : ℕ) : Option (Circuit signature n 1) :=
  (BitString.enumList (certLength n s)).findSome? fun word => do
    let code := readCertificate n s word
    let c ← Circuit.ofCode n 1 (code.1, [code.2])
    if (BitString.enum n).all (fun x => c.eval interpretation x 0 == f x) then
      some c
    else none

/-- Every circuit returned by bounded synthesis computes the target and has at most the
requested number of gates. -/
theorem synthesize?_sound {f : BooleanFunction n} {c : Circuit signature n 1}
    (h : synthesize? f s = some c) : c.Computes interpretation (single f) ∧ c.size ≤ s := by
  obtain ⟨word, -, hw⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨d, hdecode, hcheck⟩ := Option.bind_eq_some_iff.mp hw
  split_ifs at hcheck with heval
  · cases hcheck
    refine ⟨Circuit.computes_single_iff.mpr (fun x => ?_), ?_⟩
    · exact beq_iff_eq.mp (List.all_eq_true.mp heval x (BitString.mem_enum n x))
    · have hcode := Circuit.code_of_ofCode_eq_some hdecode
      calc d.size = (readCertificate n s word).1.length := by
             rw [← Circuit.length_code_fst, hcode]
           _ ≤ s := length_readCertificate_le n s word
  · cases hcheck

private theorem synthesize?_complete {f : BooleanFunction n} {c : Circuit signature n 1}
    (hc : c.Computes interpretation (single f)) (hs : c.size ≤ s) :
    (synthesize? f s).isSome := by
  rw [synthesize?, List.findSome?_isSome_iff]
  refine ⟨certificate n s c.code.1 (c.outputs 0).toNat,
    BitString.mem_enumList.mpr (length_certificate_code c hs), ?_⟩
  have hread := readCertificate_certificate_code_append c hs []
  rw [List.append_nil] at hread
  have hcode : (c.code.1, [(c.outputs 0).toNat]) = c.code := by
    simp [Circuit.code, List.ofFn_succ]
  have heval : (BitString.enum n).all (fun x => c.eval interpretation x 0 == f x) = true :=
    List.all_eq_true.mpr fun x _ => beq_iff_eq.mpr (congrFun (hc x) 0)
  simp [hread, hcode, heval]

/-- Bounded exhaustive synthesis succeeds exactly when its budget is at least the target's
De Morgan circuit complexity. -/
theorem isSome_synthesize?_iff (f : BooleanFunction n) (s : ℕ) :
    (synthesize? f s).isSome ↔ complexity interpretation (single f) ≤ s := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp h
    exact complexity_le_iff.mpr ⟨c, synthesize?_sound hc⟩
  · intro h
    obtain ⟨c, hc, hs⟩ := complexity_le_iff.mp h
    exact synthesize?_complete hc hs

private theorem exists_synthesize (f : BooleanFunction n) :
    ∃ s, (synthesize? f s).isSome :=
  ⟨complexity interpretation (single f), (isSome_synthesize?_iff f _).mpr le_rfl⟩

/-- Synthesize a smallest De Morgan circuit by exhaustive search over increasing gate budgets.
This is executable preprocessing; its running time is not bounded here. -/
def minimize (f : BooleanFunction n) : Circuit signature n 1 :=
  (synthesize? f (Nat.find (exists_synthesize f))).get (Nat.find_spec (exists_synthesize f))

/-- The circuit synthesized by minimization computes the requested Boolean function. -/
theorem minimize_computes (f : BooleanFunction n) :
    (minimize f).Computes interpretation (single f) :=
  (synthesize?_sound (f := f) (s := Nat.find (exists_synthesize f))
    (c := minimize f) (Option.some_get _).symm).1

/-- Exhaustive circuit minimization attains the existing De Morgan gate-complexity measure. -/
@[simp]
theorem size_minimize_eq_complexity (f : BooleanFunction n) :
    (minimize f).size = complexity interpretation (single f) := by
  apply Nat.le_antisymm
  · exact (synthesize?_sound (f := f) (s := Nat.find (exists_synthesize f))
      (c := minimize f) (Option.some_get _).symm).2.trans
      (Nat.find_min' (exists_synthesize f) ((isSome_synthesize?_iff f _).mpr le_rfl))
  · exact complexity_le_iff.mpr ⟨minimize f, minimize_computes f, le_rfl⟩

end Cslib.Circuits.Boolean
