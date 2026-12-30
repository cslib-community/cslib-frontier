/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Computability.Primrec.List

/-!
# Circuits over sets of natural numbers

A circuit over sets of natural numbers [McKenzie and Wagner][McKenzieWagner2007] is a finite
directed acyclic graph whose input gates carry single natural numbers and whose inner gates compute
union, intersection, complement, and the elementwise sum `X + Y = {x + y | x ∈ X, y ∈ Y}` and
product `X * Y = {x * y | x ∈ X, y ∈ Y}` of sets of natural numbers. The membership problem asks,
given a circuit `C` and a number `b`, whether `b` belongs to the set computed by `C`.

We represent a circuit as the list of its gates in topological order (`Circuit`). Gate `k`
names its predecessors by their positions in the list, which must be smaller than `k`
(`Circuit.WellFormed`), and the last gate is the output gate. Both predecessors of a binary gate may
be the same gate, which gives the parallel edges of [McKenzie and Wagner][McKenzieWagner2007],
as in the sum `ℙ + ℙ` of the Goldbach circuit. Evaluation (`Circuit.values`, `Circuit.eval`) is
total: a reference to a position that is not an earlier gate denotes the empty set, and the empty
circuit computes the empty set. Membership (`MC`) only admits well-formed circuits.

An addition or multiplication gate is *complex* when neither predecessor is an input gate
(`Circuit.complexAddCount`, `Circuit.complexMulCount`). Translations `X + n` and dilations
`n * X` by an input gate are not complex; `MCRestricted k ℓ` bounds the numbers of complex
multiplications and additions by `k` and `ℓ`.

We use a flat list of gates rather than the dependently typed straight-line programs of
`Cslib.Circuits.Circuit`, because instances of the membership problem have to be inputs of
computable reductions (`Primcodable`), and because counting complex gates inspects the kind of a
gate's predecessors.

## Main definitions

* `Cslib.SetCircuit.Gate`, `Cslib.SetCircuit.Circuit`: gates and circuits.
* `Cslib.SetCircuit.Circuit.values`, `Cslib.SetCircuit.Circuit.eval`: the sets computed by all
  gates and by the output gate.
* `Cslib.SetCircuit.Circuit.WellFormed`: references point to earlier gates and there is a gate.
* `Cslib.SetCircuit.Circuit.complexAddCount`, `Cslib.SetCircuit.Circuit.complexMulCount`.
* `Cslib.SetCircuit.Instance`, `Cslib.SetCircuit.MC`, `Cslib.SetCircuit.MCRestricted`: the
  membership problem and its restriction by numbers of complex gates.

## Main results

* `Cslib.SetCircuit.Circuit.values_append`: appending gates does not change earlier values.
* `Cslib.SetCircuit.Circuit.mem_values_snoc`: the value of a newly appended gate.

## References

* [P. McKenzie and K. W. Wagner, *The complexity of membership problems for circuits over sets of
  natural numbers*][McKenzieWagner2007]
-/

public section

namespace Cslib.SetCircuit

open scoped Pointwise

/-- A gate of a circuit over sets of natural numbers. Predecessors are named by their positions in
the list of gates of the circuit. -/
inductive Gate
  /-- An input gate carrying the number `n`; it computes `{n}`. -/
  | const (n : ℕ)
  /-- The union of the sets computed by gates `i` and `j`. -/
  | union (i j : ℕ)
  /-- The intersection of the sets computed by gates `i` and `j`. -/
  | inter (i j : ℕ)
  /-- The complement in `ℕ` of the set computed by gate `i`. -/
  | compl (i : ℕ)
  /-- The elementwise sum of the sets computed by gates `i` and `j`. -/
  | add (i j : ℕ)
  /-- The elementwise product of the sets computed by gates `i` and `j`. -/
  | mul (i j : ℕ)
  deriving DecidableEq

namespace Gate

/-- The positions of the predecessors of a gate. -/
@[expose] def preds : Gate → List ℕ
  | const _ => []
  | union i j | inter i j | add i j | mul i j => [i, j]
  | compl i => [i]

/-- The set computed by a gate, given the sets `vals` computed by the gates before it. A position
outside `vals` denotes the empty set. -/
@[expose] def eval (vals : List (Set ℕ)) : Gate → Set ℕ
  | const n => {n}
  | union i j => vals.getD i ∅ ∪ vals.getD j ∅
  | inter i j => vals.getD i ∅ ∩ vals.getD j ∅
  | compl i => (vals.getD i ∅)ᶜ
  | add i j => vals.getD i ∅ + vals.getD j ∅
  | mul i j => vals.getD i ∅ * vals.getD j ∅

/-- `Gate` as a sum of its constructor payloads, used for its `Primcodable` instance. -/
@[expose] def equivSum : Gate ≃ ℕ ⊕ (ℕ × ℕ) ⊕ (ℕ × ℕ) ⊕ ℕ ⊕ (ℕ × ℕ) ⊕ (ℕ × ℕ) where
  toFun
    | const n => .inl n
    | union i j => .inr (.inl (i, j))
    | inter i j => .inr (.inr (.inl (i, j)))
    | compl i => .inr (.inr (.inr (.inl i)))
    | add i j => .inr (.inr (.inr (.inr (.inl (i, j)))))
    | mul i j => .inr (.inr (.inr (.inr (.inr (i, j)))))
  invFun
    | .inl n => const n
    | .inr (.inl (i, j)) => union i j
    | .inr (.inr (.inl (i, j))) => inter i j
    | .inr (.inr (.inr (.inl i))) => compl i
    | .inr (.inr (.inr (.inr (.inl (i, j))))) => add i j
    | .inr (.inr (.inr (.inr (.inr (i, j))))) => mul i j
  left_inv g := by cases g <;> rfl
  right_inv x := by rcases x with _ | ⟨_, _⟩ | ⟨_, _⟩ | _ | ⟨_, _⟩ | ⟨_, _⟩ <;> rfl

instance : Primcodable Gate := Primcodable.ofEquiv _ equivSum

end Gate

/-- A circuit over sets of natural numbers: its gates in topological order. The last gate is the
output gate. -/
structure Circuit where
  /-- The gates; gate `k` may only use gates at positions below `k`. -/
  gates : List Gate
  deriving DecidableEq

namespace Circuit

/-- The values of the gates `gs` appended to gates with values `vals`. -/
@[expose] def valuesFrom (vals : List (Set ℕ)) (gs : List Gate) : List (Set ℕ) :=
  gs.foldl (fun vals g => vals ++ [g.eval vals]) vals

/-- The sets computed by all gates of a circuit, in order. -/
@[expose] def values (C : Circuit) : List (Set ℕ) := valuesFrom [] C.gates

/-- The set computed by a circuit: the value of its last gate, or `∅` for the empty circuit. -/
@[expose] def eval (C : Circuit) : Set ℕ := C.values.getLastD ∅

/-- A circuit is well formed when it has a gate and every gate only uses earlier gates. -/
@[expose] def WellFormed (C : Circuit) : Prop :=
  C.gates ≠ [] ∧ ∀ k (h : k < C.gates.length), ∀ i ∈ (C.gates[k]'h).preds, i < k

instance (C : Circuit) : Decidable C.WellFormed :=
  inferInstanceAs (Decidable (C.gates ≠ [] ∧
    ∀ k (h : k < C.gates.length), ∀ i ∈ (C.gates[k]'h).preds, i < k))

/-- Whether position `i` holds an input gate. -/
@[expose] def IsInputAt (C : Circuit) (i : ℕ) : Bool :=
  match C.gates[i]? with
  | some (.const _) => true
  | _ => false

/-- Whether a gate is a complex addition of `C`: an addition with no input-gate predecessor. -/
@[expose] def isComplexAdd (C : Circuit) : Gate → Bool
  | .add i j => !C.IsInputAt i && !C.IsInputAt j
  | _ => false

/-- Whether a gate is a complex multiplication of `C`: a product with no input-gate predecessor. -/
@[expose] def isComplexMul (C : Circuit) : Gate → Bool
  | .mul i j => !C.IsInputAt i && !C.IsInputAt j
  | _ => false

/-- The number of complex addition gates. -/
@[expose] def complexAddCount (C : Circuit) : ℕ := C.gates.countP C.isComplexAdd

/-- The number of complex multiplication gates. -/
@[expose] def complexMulCount (C : Circuit) : ℕ := C.gates.countP C.isComplexMul

theorem valuesFrom_append (vals : List (Set ℕ)) (gs hs : List Gate) :
    valuesFrom vals (gs ++ hs) = valuesFrom (valuesFrom vals gs) hs := by
  simp [valuesFrom, List.foldl_append]

theorem length_valuesFrom (vals : List (Set ℕ)) (gs : List Gate) :
    (valuesFrom vals gs).length = vals.length + gs.length := by
  induction gs generalizing vals with
  | nil => simp [valuesFrom]
  | cons g gs ih =>
    simp only [valuesFrom, List.foldl_cons] at ih ⊢
    rw [ih]; simp; omega

theorem valuesFrom_prefix (vals : List (Set ℕ)) (gs : List Gate) :
    vals <+: valuesFrom vals gs := by
  induction gs generalizing vals with
  | nil => simp [valuesFrom]
  | cons g gs ih =>
    exact (List.prefix_append vals [g.eval vals]).trans (ih _)

@[simp] theorem length_values (C : Circuit) : C.values.length = C.gates.length := by
  simp [values, length_valuesFrom]

/-- Appending gates does not change the values of the earlier gates. -/
theorem values_append (gs hs : List Gate) :
    (⟨gs ++ hs⟩ : Circuit).values = valuesFrom (⟨gs⟩ : Circuit).values hs := by
  simp [values, valuesFrom_append]

/-- The value of an appended gate is computed from the values of the gates before it. -/
theorem values_snoc (gs : List Gate) (g : Gate) :
    (⟨gs ++ [g]⟩ : Circuit).values =
      (⟨gs⟩ : Circuit).values ++ [g.eval (⟨gs⟩ : Circuit).values] := by
  simp [values_append, valuesFrom]

/-- The circuit `⟨gs ++ [g]⟩` computes the value of its last gate `g`. -/
theorem eval_snoc (gs : List Gate) (g : Gate) :
    (⟨gs ++ [g]⟩ : Circuit).eval = g.eval (⟨gs⟩ : Circuit).values := by
  simp [eval, values_snoc]

/-- Membership in the value of a newly appended gate. -/
theorem mem_values_snoc (gs : List Gate) (g : Gate) (n : ℕ) :
    n ∈ (⟨gs ++ [g]⟩ : Circuit).values.getD gs.length ∅ ↔
      n ∈ g.eval (⟨gs⟩ : Circuit).values := by
  rw [values_snoc, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
  simp

/-- Values of earlier gates survive appending gates. -/
theorem getD_values_append (gs hs : List Gate) {i : ℕ} (hi : i < gs.length) :
    (⟨gs ++ hs⟩ : Circuit).values.getD i ∅ = (⟨gs⟩ : Circuit).values.getD i ∅ := by
  rw [values_append]
  obtain ⟨t, ht⟩ := valuesFrom_prefix (⟨gs⟩ : Circuit).values hs
  rw [← ht, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by simpa using hi)]

end Circuit

/-- An instance of the membership problem: a circuit and a queried number. -/
structure Instance where
  /-- The circuit. -/
  circuit : Circuit
  /-- The number whose membership in the output set is asked. -/
  query : ℕ

/-- Circuits as lists of gates. -/
@[expose] def Circuit.equivList : Circuit ≃ List Gate where
  toFun C := C.gates
  invFun gs := ⟨gs⟩

instance : Primcodable Circuit := Primcodable.ofEquiv _ Circuit.equivList

/-- Instances as pairs of a circuit and a number. -/
@[expose] def Instance.equivProd : Instance ≃ Circuit × ℕ where
  toFun x := (x.circuit, x.query)
  invFun p := ⟨p.1, p.2⟩

instance : Primcodable Instance := Primcodable.ofEquiv _ Instance.equivProd

/-- The membership problem `MC(∪, ∩, ‾, +, ×)` for circuits over sets of natural numbers
[McKenzie and Wagner][McKenzieWagner2007]: is the queried number in the set computed by the
well-formed circuit? -/
@[expose] def MC : Set Instance := {x | x.circuit.WellFormed ∧ x.query ∈ x.circuit.eval}

/-- The membership problem restricted to circuits with at most `k` complex multiplications and at
most `ℓ` complex additions. -/
@[expose] def MCRestricted (k ℓ : ℕ) : Set Instance :=
  {x | x ∈ MC ∧ x.circuit.complexMulCount ≤ k ∧ x.circuit.complexAddCount ≤ ℓ}

theorem mem_MC_iff {x : Instance} : x ∈ MC ↔ x.circuit.WellFormed ∧ x.query ∈ x.circuit.eval :=
  Iff.rfl

theorem mem_MCRestricted_iff {k ℓ : ℕ} {x : Instance} : x ∈ MCRestricted k ℓ ↔
    x ∈ MC ∧ x.circuit.complexMulCount ≤ k ∧ x.circuit.complexAddCount ≤ ℓ :=
  Iff.rfl

theorem MCRestricted_subset_MC (k ℓ : ℕ) : MCRestricted k ℓ ⊆ MC := fun _ h => h.1

end Cslib.SetCircuit
