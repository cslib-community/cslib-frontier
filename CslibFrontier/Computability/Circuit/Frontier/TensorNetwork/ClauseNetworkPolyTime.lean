/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ClauseNetwork
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ExplicitTablesPolyTime
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.DirectContraction
public import CslibFrontier.Computability.Complexity.Problems.SAT
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
public import CslibFrontier.Logics.Propositional.CNF.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Tactic.PolyTime

/-!
# The clause network in polynomial time

The clause network of a formula (`Cslib.Circuits.Frontier.ClauseNetwork.clauseNetwork`) is
computable in polynomial time from the encoded formula, with its number of rows in binary and the
network in the encoding of the contraction algorithm (`ExplicitTensorNetwork.encExplicitNetwork`).
It is computed from the literal occurrences (`Cslib.Logic.PL.computableInPolyTime_occurrences`):
every port, previous occurrence and falsifying word is a search or a map over the occurrences, and
every table is a map over the first `2 ^ max k 4` numbers, a constant list. The network of an
occurrence list is polynomial-time for any row tables whose entries are
(`Cslib.Circuits.Frontier.ClauseNetwork.computableInPolyTime_network`).

## Main results

* `Cslib.Circuits.Frontier.ClauseNetwork.computableInPolyTime_network`: the network of an
  occurrence list with polynomial-time row tables is polynomial-time.
* `Cslib.Circuits.Frontier.ClauseNetwork.computableInPolyTime_clauseNetwork`: the clause network
  is polynomial-time.
-/

public section

namespace Cslib.Circuits.Frontier.ClauseNetwork

open Turing.MultiTapeTM ComputableInPolyTime Cslib.Logic.PL
open Cslib.Complexity (encCNF)
open ExplicitTensorNetwork (computableInPolyTime_boundedTable encVertex)

variable {α : Type} {inp : α ↪ List Bool}

/-- The encoding of occurrence lists: unary clause and position indices and a binary literal. -/
abbrev encOccurrences : List (Occurrence ℕ) ↪ List Bool := encList (encOccurrence encNat)

section Data

variable {os : α → List (Occurrence ℕ)} (hos : ComputableInPolyTime os inp encOccurrences)
include hos

theorem computableInPolyTime_occ {u : α → ℕ} (hu : ComputableInPolyTime u inp encUnary) :
    ComputableInPolyTime (fun a => occ (os a) (u a)) inp (encOccurrence encNat) :=
  listGetDWithInput hos hu _

theorem computableInPolyTime_var {u : α → ℕ} (hu : ComputableInPolyTime u inp encUnary) :
    ComputableInPolyTime (fun a => var (os a) (u a)) inp encNat :=
  (fst _ _).comp (encOccurrence_lit_polyTime encNat (computableInPolyTime_occ hos hu))

theorem computableInPolyTime_pol {u : α → ℕ} (hu : ComputableInPolyTime u inp encUnary) :
    ComputableInPolyTime (fun a => pol (os a) (u a)) inp encBool :=
  (snd _ _).comp (encOccurrence_lit_polyTime encNat (computableInPolyTime_occ hos hu))

theorem computableInPolyTime_clauseOf {u : α → ℕ} (hu : ComputableInPolyTime u inp encUnary) :
    ComputableInPolyTime (fun a => clauseOf (os a) (u a)) inp encUnary :=
  encOccurrence_clause_polyTime encNat (computableInPolyTime_occ hos hu)

attribute [local fun_prop] computableInPolyTime_occ computableInPolyTime_var
  computableInPolyTime_pol computableInPolyTime_clauseOf

theorem computableInPolyTime_prev {u : α → ℕ} (hu : ComputableInPolyTime u inp encUnary) :
    ComputableInPolyTime (fun a => prev (os a) (u a)) inp encUnary := by
  polytime [prev]

attribute [local fun_prop] computableInPolyTime_prev

theorem computableInPolyTime_length : ComputableInPolyTime (fun a => (os a).length) inp encUnary :=
  (length_list _).comp hos

/-- The ports of a clause, in unary. -/
theorem computableInPolyTime_clausePorts {i : α → ℕ} (hi : ComputableInPolyTime i inp encUnary) :
    ComputableInPolyTime (fun a => clausePorts (os a) (i a)) inp (encList encUnary) := by
  polytime [clausePorts]

/-- The ports of an equality vertex, in unary. -/
theorem computableInPolyTime_qPorts {w : α → ℕ} (hw : ComputableInPolyTime w inp encUnary) :
    ComputableInPolyTime (fun a => qPorts (os a) (w a)) inp (encList encUnary) := by
  polytime [qPorts]

end Data

attribute [local fun_prop] computableInPolyTime_occ computableInPolyTime_var
  computableInPolyTime_pol computableInPolyTime_clauseOf computableInPolyTime_prev
  computableInPolyTime_clausePorts computableInPolyTime_qPorts

/-- The falsifying word of a list of unary ports. -/
theorem computableInPolyTime_falsifier {os : α → List (Occurrence ℕ)}
    (hos : ComputableInPolyTime os inp encOccurrences) {ps : α → List ℕ}
    (hps : ComputableInPolyTime ps inp (encList encUnary)) :
    ComputableInPolyTime (fun a => falsifier (os a) (ps a)) inp encNat := by
  have hbits := (bits_encList_polyTime encBool).2.comp
    (by polytime : ComputableInPolyTime (fun a => (ps a).map fun j => !pol (os a) (j / 3)) inp
      (encList encBool))
  simpa only [falsifier, ← ofBits_eq_lsbValue, Function.comp_def] using
    ComputableInPolyTime.bitsToNat.comp hbits

attribute [local fun_prop] computableInPolyTime_falsifier

/-- **Row vertices are polynomial-time** when every entry of the row tables, at a fixed word
value, is polynomial-time in the input and the unary row number. -/
theorem computableInPolyTime_rowVertex (B : ℕ) {os : α → List (Occurrence ℕ)}
    (hos : ComputableInPolyTime os inp encOccurrences) {row : α → ℕ → ℕ → ℕ}
    (hrow : ∀ idx, ComputableInPolyTime (fun p : α × ℕ => row p.1 p.2 idx)
      (encProd inp encUnary) encNat)
    {i : α → ℕ} (hi : ComputableInPolyTime i inp encUnary) :
    ComputableInPolyTime (fun a => rowVertex (os a) B (row a) (i a)) inp encVertex := by
  have hps := computableInPolyTime_clausePorts hos hi
  unfold rowVertex
  exact (hps.reencodeList unary_to_binary).prod
    (computableInPolyTime_boundedTable B ((length_list _).comp hps)
      fun idx => (hrow idx).comp (id'.prod hi))

/-- The entries of the clause tables are polynomial-time at every fixed word value. -/
theorem computableInPolyTime_clauseRow {os : α → List (Occurrence ℕ)}
    (hos : ComputableInPolyTime os inp encOccurrences) (idx : ℕ) :
    ComputableInPolyTime (fun p : α × ℕ => clauseRow (os p.1) p.2 idx)
      (encProd inp encUnary) encNat := by
  unfold clauseRow clauseEntry
  exact ite_decide (decide_eq' (const idx) (by polytime)) (const 0) (const 1)

/-- **Equality vertices are polynomial-time.** -/
theorem computableInPolyTime_qVertex (B : ℕ) {os : α → List (Occurrence ℕ)}
    (hos : ComputableInPolyTime os inp encOccurrences) {w : α → ℕ}
    (hw : ComputableInPolyTime w inp encUnary) :
    ComputableInPolyTime (fun a => qVertex (os a) B (w a)) inp encVertex := by
  have hps := computableInPolyTime_qPorts hos hw
  unfold qVertex
  exact (hps.reencodeList unary_to_binary).prod
    (computableInPolyTime_boundedTable B ((length_list _).comp hps) fun _ => by polytime [eqEntry])

/-- **Link vertices are polynomial-time.** -/
theorem computableInPolyTime_linkVertex {u : α → ℕ} (hu : ComputableInPolyTime u inp encUnary) :
    ComputableInPolyTime (fun a => linkVertex (u a)) inp encVertex := by
  polytime [linkVertex]

attribute [local fun_prop] computableInPolyTime_qVertex computableInPolyTime_linkVertex

/-- **The network of an occurrence list is polynomial-time**, with its number of rows in binary,
when the entries of its row tables are. -/
theorem computableInPolyTime_network (B : ℕ) {os : α → List (Occurrence ℕ)}
    (hos : ComputableInPolyTime os inp encOccurrences) {m : α → ℕ}
    (hm : ComputableInPolyTime m inp encUnary) {row : α → ℕ → ℕ → ℕ}
    (hrow : ∀ idx, ComputableInPolyTime (fun p : α × ℕ => row p.1 p.2 idx)
      (encProd inp encUnary) encNat) :
    ComputableInPolyTime (fun a => network (os a) B (m a) (row a)) inp
      (encProd encNat ExplicitTensorNetwork.encExplicitNetwork) := by
  have _ : ComputableInPolyTime (fun p : α × ℕ => rowVertex (os p.1) B (row p.1) p.2)
      (encProd inp encUnary) encVertex :=
    computableInPolyTime_rowVertex B (hos.comp (fst _ _))
      (fun idx => (hrow idx).comp ((fst _ _).comp (fst _ _) |>.prod (snd _ _))) (snd _ _)
  exact (by polytime [network] : ComputableInPolyTime
    (fun a => ((network (os a) B (m a) (row a)).1,
      ((network (os a) B (m a) (row a)).2.numEdges, (network (os a) B (m a) (row a)).2.vertices)))
    inp (encProd encNat (encProd encUnary (encList encVertex)))).of_enc_eq fun _ => rfl

/-- **The clause network is polynomial-time** from the encoded formula, with its number of rows in
binary. -/
theorem computableInPolyTime_clauseNetwork (k : ℕ) :
    ComputableInPolyTime (clauseNetwork k) encCNF
      (encProd encNat ExplicitTensorNetwork.encExplicitNetwork) :=
  computableInPolyTime_network (max k 4) Complexity.SAT.computableInPolyTime_occurrences
    (Complexity.SAT.computableInPolyTime_length (ComputableInPolyTime.id' (encIn := encCNF)))
    (computableInPolyTime_clauseRow Complexity.SAT.computableInPolyTime_occurrences)

end Cslib.Circuits.Frontier.ClauseNetwork
