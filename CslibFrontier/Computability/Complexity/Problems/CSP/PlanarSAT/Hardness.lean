/-
Copyright (c) 2026 Erik Demaine, OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.CSP.PlanarSAT
import CslibFrontier.Computability.Complexity.Classes.NP.Closure
import CslibFrontier.Computability.Complexity.Classes.P.Closure
import CslibFrontier.Computability.Complexity.Problems.CSP.Hardness
import CslibFrontier.Computability.Complexity.Problems.CSP.RotationHardness
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Recognition.CSPCorrectness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.PolyTime.CSP.OccurrenceInitialization
import CslibFrontier.Computability.PolyTime.Graph.RotationSystem.Recognition.Recovery
import CslibFrontier.Foundations.Data.List.EraseDupsBy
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

open Cslib.Logic.PL Cslib.Logic.PL.CSP Turing.MultiTapeTM Graph.RotationRecognition
open Cslib.BitString CSP.CrossInsertion

variable {Rel : Type}

private theorem guardedConstraints_polyTime (encRel : Rel ↪ List Bool) (bad : CSP Rel ℕ) :
    ComputableInPolyTime (fun I : CSP.RotationInstance Rel =>
      if CSP.verifyRotationCertificate I.constraints I.rotation then I.constraints else bad)
      (CSP.encRotationInstance encRel) (encCSP encRel encNat) :=
  ComputableInPolyTime.ite' (CSP.verifyRotationInstance_polyTime encRel)
    (CSP.encRotationInstance_constraints_polyTime encRel .id') (ComputableInPolyTime.const bad)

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
The algebraic criterion is that of [KazdaKolmogorovRolinek2018], arXiv:1602.03124v6,
§3, Definitions 13–14 and Theorem 16, pp. 6–7. The six Schaefer polymorphisms
state the ordinary tractable cases. The planar case requires that each nonempty
relation is self-complementary and has an even-delta-matroid cyclic difference.

The geometric restriction uses the injective constraint-to-face assignment of
[DvorakKupec2015], p. 434, for the face convention of Definition 12. Faces without
a constraint are allowed.
`mem_iff_continuousScopeFaceDrawing` gives this interpretation using continuous
complement components and marked boundary sides on the occurring variables.
`CSP.admitsContinuousScopeFaceDrawing_iff_declared` allows unused declared variables.
The drawing is connected whenever this declaration is nonempty. The clockwise boundary
convention of [DvorakKupec2015], p. 434 gives the reversed order around the incidence
star. `CSP.admitsContinuousScopeFaceDrawing_iff_reverse_turns` reflects the drawing to
use the counterclockwise face convention of Definition 12 with the same scope order.

The native input is a framed list of constraint records with binary variable names.
A scope retains each argument position, including repeated variables. Each list row
is a separate constraint, including duplicate records. Nullary constraints require
no designated face and still contribute to satisfaction. Exact arities are checked,
and any constraint whose relation is empty causes rejection. -/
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

open scoped Classical in
private noncomputable def eraseRepeatedRows (F : CSP Rel ℕ) : CSP Rel ℕ :=
  F.eraseDupsBy fun a b => decide (a = b)

private theorem eraseRepeatedRows_polyTime (encRel : Rel ↪ List Bool) :
    ComputableInPolyTime (eraseRepeatedRows (Rel := Rel)) (encCSP encRel encNat)
      (encCSP encRel encNat) := by
  classical
  exact ComputableInPolyTime.eraseDupsByWithInput
    (encA := encConstraint encRel encNat)
    (ComputableInPolyTime.id' (encIn := encCSP encRel encNat))
    (ComputableInPolyTime.decide_eq' (ComputableInPolyTime.fst _ _).snd'
      (ComputableInPolyTime.snd _ _))

private theorem eraseRepeatedRows_mem_cspsat (arity : Rel → ℕ) (sem : Rel → List Bool → Bool)
    (F : CSP Rel ℕ) : eraseRepeatedRows F ∈ CSPSAT arity sem ↔ F ∈ CSPSAT arity sem := by
  classical
  simp only [CSPSAT.mem_iff, CSP.WellFormed, CSP.Satisfiable, CSP.eval, List.all_eq_true,
    eraseRepeatedRows, List.mem_eraseDupsBy_eq]

private theorem reduces_distinctRows (encRel : Rel ↪ List Bool) (arity : Rel → ℕ)
    (sem : Rel → List Bool → Bool) :
    PolyTimeReducible (encCSP encRel encNat) (encCSP encRel encNat)
      (OrderedPolygonalCSPSAT arity sem)
      (OrderedPolygonalCSPSAT arity sem ∩ {F | F.Nodup}) := by
  classical
  let check (F : CSP Rel ℕ) := (recoverCSP F).isSome
  refine ⟨fun F => if check F then eraseRepeatedRows F else F,
    ComputableInPolyTime.ite' (encC := encBool) (recoverCSP_polyTime encRel encNat).optionIsSome
      (eraseRepeatedRows_polyTime encRel) ComputableInPolyTime.id', fun F => ?_⟩
  change F ∈ OrderedPolygonalCSPSAT arity sem ↔
    (if check F then eraseRepeatedRows F else F) ∈ OrderedPolygonalCSPSAT arity sem ∩ {F | F.Nodup}
  by_cases h : check F = true
  · have hplan : CSP.AdmitsScopeFaceDrawing F :=
      (CSP.admitsScopeFaceDrawing_iff_ordered_incidence F).mpr
      ((recoverCSP_exists_iff F).mp (Option.isSome_iff_exists.mp h))
    have hretained : CSP.AdmitsScopeFaceDrawing (eraseRepeatedRows F) :=
      hplan.of_sublist (List.eraseDupsBy_sublist F)
    have hnodup : (eraseRepeatedRows F).Nodup := List.nodup_eraseDupsBy_eq F
    rw [ite_eq_left h, Set.mem_inter_iff, mem_iff_scopeFaceDrawing arity sem F,
      mem_iff_scopeFaceDrawing arity sem (eraseRepeatedRows F), eraseRepeatedRows_mem_cspsat]
    exact ⟨fun ⟨_, hs⟩ => ⟨⟨hretained, hs⟩, hnodup⟩, fun ⟨⟨_, hs⟩, _⟩ => ⟨hplan, hs⟩⟩
  · rw [ite_eq_right h, Set.mem_inter_iff]
    have hn : F ∉ OrderedPolygonalCSPSAT arity sem :=
      fun hm => h ((mem_iff_recover arity sem F).mp hm).1
    exact ⟨fun hm => (hn hm).elim, fun hm => hm.1⟩

/-- The dichotomy for planar CSPs given as enumerations of the constraint sets in
[DvorakKupec2015], pp. 432 and 434. The encoded reduction checks planarity before
erasing duplicate rows.
Each retained row keeps its cyclic argument order, including repeated argument positions.
Nullary constraints still contribute to satisfaction and require no designated face. -/
theorem dichotomy_distinctRows [Finite Rel] (encRel : Rel ↪ List Bool)
    (arity : Rel → ℕ) (sem : Rel → List Bool → Bool) :
    let tractable := HasSchaeferPolymorphism arity sem ∨
      ∀ r, (booleanRelation arity sem r).Nonempty →
        IsSelfComplementary (booleanRelation arity sem r) ∧
          IsEvenDeltaMatroid (cyclicDifferenceRelation (booleanRelation arity sem r))
    let language := OrderedPolygonalCSPSAT arity sem ∩ {F | F.Nodup}
    (tractable → language ∈ P (encCSP encRel encNat)) ∧
      (¬tractable → NPComplete (encCSP encRel encNat) language) := by
  classical
  have hdistinct : {F : CSP Rel ℕ | F.Nodup} ∈ P (encCSP encRel encNat) := by
    refine ⟨fun F => decide F.Nodup, ?_, fun _ => decide_eq_true_iff.symm⟩
    exact ComputableInPolyTime.decide_nodup (encA := encConstraint encRel encNat)
      (ComputableInPolyTime.id' (encIn := encCSP encRel encNat))
  obtain ⟨hp, hn⟩ := dichotomy encRel arity sem
  exact ⟨fun ht => inter_mem_P (hp ht) hdistinct, fun ht =>
    ⟨inter_mem_NP (hn ht).1 (P_subset_NP hdistinct),
      (hn ht).2.trans (reduces_distinctRows encRel arity sem)⟩⟩

end Cslib.Complexity.OrderedPolygonalCSPSAT
