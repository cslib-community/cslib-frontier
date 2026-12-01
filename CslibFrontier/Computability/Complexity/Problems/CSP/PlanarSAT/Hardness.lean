/-
Copyright (c) 2026 Erik Demaine, OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.CSP.PlanarSAT
import CslibFrontier.Computability.Complexity.Problems.CSP.Hardness
import CslibFrontier.Computability.Complexity.Problems.CSP.RotationHardness
import CslibFrontier.Computability.PolyTime.CSP.OccurrenceInitialization
import CslibFrontier.Logics.Propositional.CSP.Planar.Embedding.CrossoverOriginal

/-!
# Ordered polygonal CSP hardness and classification

The supplied-rotation hardness reduction transfers to bare CSP instances. Erasing a valid
certificate preserves membership. An invalid certificate maps to a fixed malformed scope,
so a bad supplied certificate for a satisfiable instance cannot turn a no into a yes.
This bridge supplies the branch outside the six Schaefer cases and common complement.
For a language with common complement and a nonempty relation with a bad cyclic
difference, the native CROSS compiler constructs a planar instance from an ordinary CSP.
-/

public section

namespace Cslib.Complexity.OrderedPolygonalCSPSAT

open Cslib.Logic.PL Cslib.Logic.PL.CSP Turing.MultiTapeTM
open Cslib.BitString CSP.CrossInsertion

variable {Rel : Type}

private theorem guardedConstraints_polyTime (encRel : Rel ↪ List Bool) (bad : CSP Rel ℕ) :
    ComputableInPolyTime (fun I : CSP.RotationInstance Rel =>
      if CSP.verifyRotationCertificate I.constraints I.rotation then I.constraints else bad)
      (CSP.encRotationInstance encRel) (encCSP encRel encNat) := by
  have hid := ComputableInPolyTime.id' (encIn := CSP.encRotationInstance encRel)
  have hconstraints := CSP.encRotationInstance_constraints_polyTime encRel hid
  have hpair : ComputableInPolyTime
      (fun I : CSP.RotationInstance Rel => (I.constraints, I.rotation))
      (CSP.encRotationInstance encRel) (CSP.encCSPRotationCertificate encRel encNat) :=
    hconstraints.prod (CSP.encRotationInstance_rotation_polyTime encRel hid)
  have hcheck := (CSP.computableInPolyTime_verifyRotationCertificate encRel encNat).comp hpair
  exact ComputableInPolyTime.ite' (encC := encBool) hcheck hconstraints
    (ComputableInPolyTime.const bad)

private theorem rotation_reduces (encRel : Rel ↪ List Bool) (arity : Rel → ℕ)
    (sem : Rel → List Bool → Bool) (r₀ : Rel) :
    PolyTimeReducible (CSP.encRotationInstance encRel) (encCSP encRel encNat)
      (RotationCSPSAT arity sem) (OrderedPolygonalCSPSAT arity sem) := by
  let bad : CSP Rel ℕ := [⟨r₀, List.replicate (arity r₀ + 1) 0⟩]
  have hbad : ¬ bad.WellFormed arity := by
    intro hw
    have hlen := hw ⟨r₀, List.replicate (arity r₀ + 1) 0⟩ (List.mem_singleton_self _)
    change (List.replicate (arity r₀ + 1) (0 : ℕ)).length = arity r₀ at hlen
    rw [List.length_replicate] at hlen
    omega
  let check (I : CSP.RotationInstance Rel) := CSP.verifyRotationCertificate I.constraints I.rotation
  refine ⟨fun I => if check I then I.constraints else bad,
    guardedConstraints_polyTime encRel bad, fun I => ?_⟩
  change I ∈ RotationCSPSAT arity sem ↔
    (if check I then I.constraints else bad) ∈ OrderedPolygonalCSPSAT arity sem
  by_cases hc : check I = true
  · rw [ite_eq_left hc]
    exact mem_rotationCSPSAT_iff_of_verified I hc
  · rw [ite_eq_right hc]
    exact ⟨fun ⟨_, h, _⟩ => (hc h).elim, fun ⟨_, h, _⟩ => (hbad h).elim⟩

/-- For a fixed finite language outside the six Schaefer cases and common complement,
ordered polygonal CSP is NP-complete on the ordinary encoding with binary variable names. -/
theorem npComplete_of_not_hasSchaeferPolymorphism_of_not_hasComplement [Finite Rel]
    (encRel : Rel ↪ List Bool) (arity : Rel → ℕ) (sem : Rel → List Bool → Bool)
    (h : ¬ HasSchaeferPolymorphism arity sem)
    (hn : ¬ HasPolymorphism arity sem (fun a : Fin 1 → Bool => !(a 0))) :
    NPComplete (encCSP encRel encNat) (OrderedPolygonalCSPSAT arity sem) := by
  classical
  have hRel : Nonempty Rel := by
    by_contra he
    exact h (Or.inl (fun r => (he ⟨r⟩).elim))
  obtain ⟨r₀⟩ := hRel
  exact ⟨mem_NP encRel arity sem,
    (RotationCSPSAT.npHard_of_not_hasSchaeferPolymorphism_of_not_hasComplement
      encRel arity sem h hn).trans (rotation_reduces encRel arity sem r₀)⟩

/-- Outside the six Schaefer cases, a common complement and a nonempty relation with
non-even-delta-matroid cyclic differences imply native NP-completeness on the ordinary
encoding. The CROSS program builds the certificate internally and outputs only the
constraint list. Malformed input scopes stay malformed. -/
theorem npComplete_of_hasComplement_of_badCyclicDifference [Finite Rel]
    (encRel : Rel ↪ List Bool) (arity : Rel → ℕ) (sem : Rel → List Bool → Bool)
    (h : ¬HasSchaeferPolymorphism arity sem)
    (hnot : HasPolymorphism arity sem (fun a : Fin 1 → Bool => !(a 0)))
    (r : Rel) (hne : (booleanRelation arity sem r).Nonempty)
    (hbad : ¬IsEvenDeltaMatroid (cyclicDifferenceRelation (booleanRelation arity sem r))) :
    NPComplete (encCSP encRel encNat) (OrderedPolygonalCSPSAT arity sem) := by
  obtain ⟨g, ⟨w⟩⟩ := Crossover.exists_orderedCrossGadget h hnot r hne hbad
  refine ⟨mem_NP encRel arity sem,
    (CSPSAT.npComplete_of_not_hasSchaeferPolymorphism encRel arity sem h).2.trans
      ⟨fun F => (sortAndCloseInitializedOccurrences g w F).body, ?_, ?_⟩⟩
  · exact encState_body_polyTime encRel
      (computableInPolyTime_sortAndCloseInitializedOccurrences g w encRel)
  · intro F
    let K := sortAndCloseInitializedOccurrences g w F
    have hc : CSP.verifyRotationCertificate K.body K.rotation = true :=
      (accepted_sortAndCloseInitializedOccurrences g w F).2.2
    change F ∈ CSPSAT arity sem ↔ K.body ∈ OrderedPolygonalCSPSAT arity sem
    rw [← mem_rotationCSPSAT_iff_of_verified ⟨K.body, K.rotation⟩ hc, CSPSAT.mem_iff]
    have hw := wellFormed_sortAndCloseInitializedOccurrences_iff g w F
    have hs := satisfiable_sortAndCloseInitializedOccurrences_iff g w F
    exact ⟨fun ⟨hwell, hsat⟩ => ⟨hw.mpr hwell, hc, hs.mpr hsat⟩,
      fun ⟨hwell, _, hsat⟩ => ⟨hw.mp hwell, hs.mp hsat⟩⟩

/-- The dichotomy for fixed finite Boolean languages with ordered polygonal incidence.

The six Schaefer polymorphisms state the ordinary tractable cases. The planar case requires
that each nonempty relation is self-complementary and has an even-delta-matroid cyclic difference.

The framed input contains binary names without a drawing or certificate. A scope retains
its indexed argument positions, including repeats, and a nullary constraint needs no
face. Exact arities and constraint satisfaction are checked on input, including rejection
of any constraint whose relation is empty. -/
theorem dichotomy [Finite Rel] (encRel : Rel ↪ List Bool)
    (arity : Rel → ℕ) (sem : Rel → List Bool → Bool) :
    let tractable := HasSchaeferPolymorphism arity sem ∨
      ∀ r, (booleanRelation arity sem r).Nonempty →
        IsSelfComplementary (booleanRelation arity sem r) ∧
          IsEvenDeltaMatroid (cyclicDifferenceRelation (booleanRelation arity sem r))
    (tractable → OrderedPolygonalCSPSAT arity sem ∈ P (encCSP encRel encNat)) ∧
      (¬tractable → NPComplete (encCSP encRel encNat) (OrderedPolygonalCSPSAT arity sem)) := by
  constructor
  · rintro (h | h)
    · exact mem_P_of_hasSchaeferPolymorphism encRel arity sem h
    · exact mem_P_of_cyclicDifference encRel arity sem
        (fun r hr => (h r hr).1) (fun r hr => (h r hr).2)
  · intro hn
    classical
    have hSch : ¬HasSchaeferPolymorphism arity sem := fun h => hn (.inl h)
    by_cases hnot : HasPolymorphism arity sem (fun a : Fin 1 → Bool => !(a 0))
    · have hbad : ¬∀ r, (booleanRelation arity sem r).Nonempty →
          IsEvenDeltaMatroid (cyclicDifferenceRelation (booleanRelation arity sem r)) := by
        intro h
        exact hn (.inr fun r hr => ⟨Crossover.isSelfComplementary_of_hasComplement hnot r, h r hr⟩)
      obtain ⟨r, hr⟩ := not_forall.mp hbad
      obtain ⟨hne, hdelta⟩ := not_imp.mp hr
      exact npComplete_of_hasComplement_of_badCyclicDifference
        encRel arity sem hSch hnot r hne hdelta
    · exact npComplete_of_not_hasSchaeferPolymorphism_of_not_hasComplement
        encRel arity sem hSch hnot

end Cslib.Complexity.OrderedPolygonalCSPSAT
