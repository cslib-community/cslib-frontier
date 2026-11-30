/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module

public import CslibFrontier.Computability.PolyTime.CSP.OccurrenceInitialization
import CslibFrontier.Logics.Propositional.CSP.Planar.Embedding.Crossover
import CslibFrontier.Foundations.Data.List.FlatMapPositions

/-!
# Occurrence initialization and closure tests

Repeated source variables receive distinct names during initialization. After closure, source
recovery uses the representative of each equal-variable run.
-/

public section

namespace CslibFrontierTests.CSPOccurrenceInitialization

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Logic.PL.CSP.Crossover
open Cslib.Complexity Cslib.Complexity.CSP OrderedBoundary CrossInsertion
open Cslib.AdjacentSortTrace Turing.MultiTapeTM Cslib.BitString

private def sample : CSP Bool ℕ := [⟨false, [9, 9]⟩, ⟨true, []⟩, ⟨false, [2 ^ 300, 9]⟩]

example : (initializeOccurrences sample).body =
    [⟨false, [0, 1]⟩, ⟨true, []⟩, ⟨false, [2, 3]⟩] ∧
    (initializeOccurrences sample).ports = [0, 1, 2, 3] ∧ sample.vars = [9, 9, 2 ^ 300, 9] := by
  decide +kernel
example : (initializeOccurrences sample).body.length = 3 ∧
    (initializeOccurrences sample).body.occurrences.length = 4 ∧
    (initializeOccurrences sample).rotation.successor.length = 16 := by decide +kernel
-- Both the actual original-body and reversed-probe incidence checks are exercised.
example : OrderedBoundary.verify (initializeOccurrences sample).body
    (initializeOccurrences sample).ports (initializeOccurrences sample).rotation = true := by
  obtain ⟨_, _, _, _, haccepted, _, _, _⟩ := fields_initializeOccurrences sample
  exact haccepted.2

example : (incidenceGraph (initializeOccurrences sample).body).vertices.length = 7 ∧
    (incidenceGraph (probeBody (initializeOccurrences sample).body
      (initializeOccurrences sample).ports)).vertices.length = 8 := by
  rw [length_vertices_incidenceGraph, length_vertices_incidenceGraph]
  decide +kernel

example : initializeOccurrences ([] : CSP Empty ℕ) = ⟨[], [], ⟨[]⟩⟩ := rfl
example : (initializeOccurrences ([] : CSP Empty ℕ)).Accepted := by
  obtain ⟨_, _, _, _, haccepted, _, _, _⟩ := fields_initializeOccurrences ([] : CSP Empty ℕ)
  exact haccepted

private def closed : CSP Unit ℕ := [⟨(), []⟩, ⟨(), []⟩]
example : (initializeOccurrences closed).body = closed ∧
    (initializeOccurrences closed).ports = [] ∧
    (initializeOccurrences closed).rotation.successor = [] := by decide +kernel
example : (initializeOccurrences closed).Accepted := by
  obtain ⟨_, _, _, _, haccepted, _, _, _⟩ := fields_initializeOccurrences closed
  exact haccepted
example : (initializeOccurrences closed).body.eval (fun _ _ => false) (fun _ => false) = false := by
  decide +kernel
example : (initializeOccurrences closed).body.eval (fun _ _ => true) (fun _ => false) = true ∧
    ¬(initializeOccurrences closed).body.WellFormed (fun _ => 1) := by decide +kernel

private def repeated : CSP Unit ℕ := [⟨(), [9, 9]⟩]
private def asymmetric (_ : Unit) (bs : List Bool) : Bool := bs == [false, true]
private def independent (k : ℕ) : Bool := decide (k = 1)

-- Fresh occurrence truth alone is insufficient: the original repeated variable cannot
-- simultaneously supply false and true to the same ordered relation row.
example : (initializeOccurrences repeated).body.eval asymmetric independent = true ∧
    ¬repeated.Satisfiable asymmetric := by
  constructor
  · decide +kernel
  · rintro ⟨σ, hs⟩
    cases h : σ 9 <;> simp [repeated, CSP.eval, Constraint.eval, asymmetric, h] at hs

example : (initializeOccurrences repeated).body.WellFormed (fun _ => 2) ↔
    repeated.WellFormed (fun _ => 2) := wellFormed_initializeOccurrences_iff _ _

-- Indexed occurrences, not values, supply offsets/injectivity/exhaustion.
example {Rel : Type} (F : CSP Rel ℕ) {i j k q : ℕ}
    (hi : i < F.length) (hj : j < F[i].scope.length)
    (hk : k < F.length) (hq : q < F[k].scope.length)
    (he : (CSP.vars (F.take i)).length + j = (CSP.vars (F.take k)).length + q) : i = k ∧ j = q :=
  List.flatMap_prefix_add_injective F Constraint.scope hi hj hk hq he

example {Rel : Type} (F : CSP Rel ℕ) {k : ℕ} (hk : k < F.vars.length) :
    ∃ (i : ℕ) (hi : i < F.length) (j : ℕ), j < F[i].scope.length ∧
      k = (CSP.vars (F.take i)).length + j :=
  List.exists_flatMap_prefix_add F Constraint.scope hk

private abbrev g := figureOneB
private abbrev w := figureOneBBoundary
private def source : CSP Unit ℕ := [⟨(), [9, 4, 9, 4]⟩]
private def sigma (v : ℕ) : Bool := decide (v = 4 ∨ v = 123456)

private theorem computed_source_keys : compute source.vars = ⟨[4, 4, 9, 9], [2, 0, 1]⟩ := by
  simp [source, CSP.vars, compute, Cslib.AdjacentSortTrace.insert, List.range_succ]

example : (initializeOccurrences source).ports = [0, 1, 2, 3] ∧
    (compute source.vars).requests = [2, 0, 1] := by
  rw [computed_source_keys]
  decide +kernel
example : (sortAndCloseInitializedOccurrences g w source).body.length = 7 ∧
    (sortAndCloseInitializedOccurrences g w source).body.occurrences.length = 28 ∧
    (sortAndCloseInitializedOccurrences g w source).ports = [] ∧
    (sortAndCloseInitializedOccurrences g w source).rotation.successor.length = 56 := by
  rw [sortAndCloseInitializedOccurrences, sortAndCloseMetadataRuns, computed_source_keys,
    closeMetadataRuns]
  decide +kernel
example : (sortAndCloseInitializedOccurrences g w source).Accepted :=
  (accepted_sortAndCloseInitializedOccurrences g w source).1
example (F : CSP Unit ℕ) :
    (sortAndCloseInitializedOccurrences g w F).body.length ≤
      F.length + F.vars.length.choose 2 * g.body.length := by
  obtain ⟨hswap, hrows, _⟩ := components_sortAndCloseInitializedOccurrences g w F
  rw [hrows]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hswap) _

example : verifyRotationCertificate (sortAndCloseInitializedOccurrences g w source).body
    (sortAndCloseInitializedOccurrences g w source).rotation = true :=
  (accepted_sortAndCloseInitializedOccurrences g w source).2.2
example : (sortAndCloseInitializedOccurrences g w source).body.Satisfiable nearSem ↔
    source.Satisfiable nearSem := satisfiable_sortAndCloseInitializedOccurrences_iff g w source

example : ∃ τ : ℕ → Bool,
    (sortAndCloseInitializedOccurrences g w source).body.eval nearSem τ = true ∧
      (∀ k, τ (8 * k) = if k < 4 then sigma (source.vars.getD k 0) else false) ∧
      τ (8 * 123456) = false ∧ sigma 123456 = true := by
  obtain ⟨τ, ht, ha⟩ :=
    forward_sortAndCloseInitializedOccurrences g w source sigma (by decide +kernel)
  have hc : (compute source.vars).requests.length = 3 := by rw [computed_source_keys]; rfl
  rw [hc] at ha
  change ∀ k, τ (8 * k) = if k < 4 then sigma (source.vars.getD k 0) else false at ha
  have hlarge : ¬ (123456 : ℕ) < 4 := by decide
  exact ⟨τ, ht, ha, by simpa only [ite_eq_right hlarge] using ha 123456, by decide +kernel⟩

private def freshRecovered (τ : ℕ → Bool) (k : ℕ) : Bool :=
  let I := initializeOccurrences source
  let R := compute source.vars
  let J := sortBoundaryMetadata g w I source.vars
  let sorted := R.sortedKeys
  let states := fun s => (fun K : State Unit => closeFirstMetadataRun K
    (sorted.drop (sorted.length - K.ports.length)))^[s] J
  let Phi := (List.range sorted.length).foldl (fun f s => fun z =>
    let remaining := sorted.drop (sorted.length - (states s).ports.length)
    if f z ∈ (states s).ports.take (remaining.takeWhile
      (fun b => decide (b = remaining.headD 0))).length
    then (states s).ports.headD 0 else f z) id
  τ (Phi (2 ^ R.requests.length * k))

private def originalRecovered (τ : ℕ → Bool) (v : ℕ) : Bool :=
  if v ∈ source.vars then freshRecovered τ (source.vars.idxOf v) else false

private theorem direct_recovery (τ : ℕ → Bool)
    (ht : (sortAndCloseInitializedOccurrences g w source).body.eval nearSem τ = true) :
    source.eval nearSem (originalRecovered τ) = true ∧
      freshRecovered τ 0 = freshRecovered τ 2 ∧ freshRecovered τ 1 = freshRecovered τ 3 ∧
      originalRecovered τ 123456 = false := by
  have hs := recover_sortAndCloseInitializedOccurrences g w source τ ht
  change source.eval nearSem (originalRecovered τ) = true at hs
  have hl : source.vars.length = (initializeOccurrences source).ports.length := by decide +kernel
  have h := recover_sortAndCloseMetadataRuns g w (initializeOccurrences source) source.vars hl τ ht
  change (initializeOccurrences source).body.eval nearSem (freshRecovered τ) = true ∧ _ at h
  have h02 := h.2.2 0 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h13 := h.2.2 1 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [(fields_initializeOccurrences source).2.1] at h02 h13
  have hunused : (123456 : ℕ) ∉ source.vars := by decide +kernel
  exact ⟨hs, h02, h13, by rw [originalRecovered, ite_eq_right hunused]⟩

example (τ : ℕ → Bool)
    (ht : (sortAndCloseInitializedOccurrences g w source).body.eval nearSem τ = true) :
    source.eval nearSem (originalRecovered τ) = true ∧ originalRecovered τ 123456 = false := by
  obtain ⟨hs, _, _, hunused⟩ := direct_recovery τ ht
  exact ⟨hs, hunused⟩
example : ¬∃ τ : ℕ → Bool,
    (sortAndCloseInitializedOccurrences g w source).body.eval nearSem τ = true ∧
      freshRecovered τ 0 ≠ freshRecovered τ 2 := by
  rintro ⟨τ, ht, hne⟩
  exact hne (direct_recovery τ ht).2.1

example (F : CSP Unit ℕ) :
    (sortAndCloseInitializedOccurrences g w F).body.WellFormed (fun _ : Unit => 4) ↔
      F.WellFormed (fun _ : Unit => 4) :=
  wellFormed_sortAndCloseInitializedOccurrences_iff g w F

example {Rel : Type} (encRel : Rel ↪ List Bool) (c : Constraint Rel ℕ) :
    encConstraint encRel encNat c = encPair encRel (encList encNat) (c.rel, c.scope) := rfl

/-- Arbitrary encoded alphabets need no arity, validity or growth provider. -/
theorem arbitrary_initializer_runtime {Rel : Type} (encRel : Rel ↪ List Bool) :
    ComputableInPolyTime initializeOccurrences (encCSP encRel encNat) (encState encRel) :=
  computableInPolyTime_initializeOccurrences encRel

/-- The actual fixed gadget is static; the source instance is arbitrary raw data. -/
theorem arbitrary_closed_runtime {Rel : Type} {ar : Rel → ℕ} {sem : Rel → List Bool → Bool}
    (g : PPGadget ar sem cross) (w : GadgetWitness g) (encRel : Rel ↪ List Bool) :
    ComputableInPolyTime (sortAndCloseInitializedOccurrences g w)
      (encCSP encRel encNat) (encState encRel) :=
  computableInPolyTime_sortAndCloseInitializedOccurrences g w encRel

example {Rel : Type} (encRel : Rel ↪ List Bool) :
    ComputableInPolyTime (fun F : CSP Rel ℕ => (initializeOccurrences F).ports)
      (encCSP encRel encNat) (encList encNat) :=
  encState_ports_polyTime encRel (computableInPolyTime_initializeOccurrences encRel)

end CslibFrontierTests.CSPOccurrenceInitialization
