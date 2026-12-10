/-
Copyright (c) 2026 Erik Demaine, OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, OpenAI
-/

module

import CslibFrontier.Computability.PolyTime.CSP.CyclicDifference.Size
import CslibFrontier.Computability.Complexity.Problems.CSP.PlanarSAT.Hardness
import Mathlib.Data.Fin.VecNotation

/-!
# Complete cyclic-difference compiler regressions

Kernel computations execute the actual compiler. Supplied rotations include long white faces,
repeated arguments/records, disconnected components, nullaries, huge binary names and malformed
indices. Semantic clients apply the combined theorem to both satisfiable and unsatisfiable inputs.

The concrete language fixtures stay private without granting private access to tested endpoints.
-/

-- This regression module intentionally exports only private, shared test fixtures.
set_option linter.privateModule false

open Cslib Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Logic.PL.CSP.Table Cslib.BitString
open Cslib.Complexity Cslib.Complexity.CSP Cslib.Complexity.CSP.CyclicCompiler
open Graph.RotationCertificate Turing.MultiTapeTM

namespace CSPCyclicCompilerTests

private def fullArity (_ : Unit) : ℕ := 5
private def fullSem (_ : Unit) (_ : List Bool) : Bool := true

private abbrev longInput : CSP Unit ℕ := [⟨(), [2 ^ 250, 9, 2 ^ 100, 31, 0]⟩]
private abbrev longCert : Graph.RotationCertificate := ⟨[0, 3, 2, 5, 4, 7, 6, 9, 8, 1]⟩
private abbrev longOutput := compile fullArity fullSem (longInput, longCert)

private theorem longOutput_eq :
    longOutput =
      [⟨differenceTable fullArity fullSem (), [0, 1, 2, 3, 4]⟩,
       ⟨evenTable 3, [0, 1, 5]⟩, ⟨evenTable 3, [5, 2, 6]⟩, ⟨evenTable 3, [6, 3, 4]⟩] := by
  have hcert : verifyRotationCertificate longInput longCert = true := by
    rw [verifyRotationCertificate, show incidenceGraph longInput =
      ⟨[0, 1, 2, 3, 4, 5], [(0, 5), (1, 5), (2, 5), (3, 5), (4, 5)]⟩ by decide]
    decide +kernel
  rw [longOutput, compile, ite_eq_left (by
    simp only [Bool.and_eq_true, hcert, and_true]
    exact ⟨by decide, by decide +kernel⟩)]
  rw [body, show whiteScopes longInput longCert = [[0, 1, 2, 3, 4]] by decide +kernel]
  rfl

example :
    longOutput.map (fun c => c.scope) = [[0, 1, 2, 3, 4], [0, 1, 5], [5, 2, 6], [6, 3, 4]] ∧
    longOutput.map (fun c => (c.rel.arity, c.rel.rows.length)) =
      [(5, 32), (3, 4), (3, 4), (3, 4)] ∧
    EdgeInstance longOutput := by
  rw [longOutput_eq]
  have hlen : (differenceTable fullArity fullSem ()).rows.length = 32 := by decide +kernel
  refine ⟨rfl, ?_, by unfold EdgeInstance; decide⟩
  simp only [List.map_cons, List.map_nil, arity_differenceTable, fullArity, hlen]
  rfl

-- No exponential white-face table: twelve ports use ten EVEN3 constraints and nine auxiliaries.
example : (parityChain 12 (List.range 12)).length = 10 ∧
    (parityChain 12 (List.range 12)).vars.toFinset = Finset.range 21 ∧
    (parityChain 12 (List.range 12)).all (fun c => decide (c.rel.rows.length = 4)) = true ∧
    (parityChain 4 [0, 1, 2, 3]).eval Table.sem
      (fun n => decide (n = 0 ∨ n = 3 ∨ n = 4)) = true := by decide

example : ¬ ∃ σ : ℕ → Bool, (∀ v < 4, σ v = decide (v = 0)) ∧
    (parityChain 4 [0, 1, 2, 3]).eval Table.sem σ = true := by
  rintro ⟨σ, hs, he⟩
  have hp := parityChain_sound 4 [0, 1, 2, 3] σ he
  simp only [List.map_cons, List.map_nil, hs 0 (by decide), hs 1 (by decide),
    hs 2 (by decide), hs 3 (by decide)] at hp
  contradiction

-- Raw invalid guards execute the fixed nonempty even-delta-matroid rejection gadget.
example : compile fullArity fullSem ([⟨(), [2 ^ 250]⟩], ⟨[0, 1]⟩) = rejectEdge := by
  rw [compile, ite_eq_right (by decide)]
example : compile fullArity fullSem (longInput, ⟨[0, 3, 2, 5, 4, 7, 6, 9, 8, 2 ^ 250]⟩) =
    rejectEdge := by
  rw [compile, ite_eq_right (by decide)]
example : ¬ (compile fullArity fullSem (longInput, ⟨[]⟩)).Satisfiable Table.sem := by
  rw [compile, ite_eq_right (by decide)]
  exact not_satisfiable_rejectEdge

-- Both nullary truth values, empty body and empty alphabet are actual program cases.
example : compile (fun _ : Bool => 0) (fun b _ => b) ([⟨true, []⟩, ⟨true, []⟩], ⟨[]⟩) = [] := by
  rw [compile, ite_eq_left (by decide)]; rfl
example : compile (fun _ : Bool => 0) (fun b _ => b) ([⟨true, []⟩, ⟨false, []⟩], ⟨[]⟩) =
    rejectEdge := by
  rw [compile, ite_eq_right (by decide)]
example : compile (fun _ : Unit => 1) (fun _ _ => false) ([⟨(), [2 ^ 100]⟩], ⟨[0, 1]⟩) =
    rejectEdge := by
  rw [compile, ite_eq_right (by decide)]
example : compile (fun e : Empty => nomatch e) (fun e _ => nomatch e) ([], ⟨[]⟩) = [] := by
  rw [compile, ite_eq_left (by decide)]; rfl

-- True nullaries interleaved with identical unary records preserve the supplied original indices.
example :
    (compile (fun b : Bool => if b then 0 else 1) (fun _ _ => true)
      ([⟨true, []⟩, ⟨false, [2 ^ 100]⟩, ⟨true, []⟩, ⟨false, [2 ^ 100]⟩],
        ⟨[2, 1, 0, 3]⟩)).map Constraint.scope = [[0], [1], [0, 1]] := by
  rw [compile, ite_eq_left (by decide)]
  rw [body, show whiteScopes ([⟨true, []⟩, ⟨false, [2 ^ 100]⟩, ⟨true, []⟩,
      ⟨false, [2 ^ 100]⟩] : CSP Bool ℕ) ⟨[2, 1, 0, 3]⟩ = [[0, 1]] by decide]
  rfl

-- Ternary NAE is a nontrivial self-complementary difference-even-delta-matroid language.
private def naeArity (_ : Unit) : ℕ := 3
private def naeSem (_ : Unit) (row : List Bool) : Bool := row.any id && !row.all id
private theorem naeSelf (r : Unit) : IsSelfComplementary (booleanRelation naeArity naeSem r) := by
  unfold IsSelfComplementary booleanRelation relation naeArity naeSem
  decide
private theorem naeDelta (r : Unit) :
    IsEvenDeltaMatroid (cyclicDifferenceRelation (booleanRelation naeArity naeSem r)) := by
  cases r
  rw [← booleanRelation_differenceTable]
  unfold booleanRelation relation
  exact ⟨⟨⟨![true, true, false], by decide⟩, by decide +kernel⟩, by decide +kernel⟩
private abbrev naeInput : CSP Unit ℕ := [⟨(), [0, 1, 2]⟩]
private abbrev naeCert : Graph.RotationCertificate := ⟨[0, 3, 2, 5, 4, 1]⟩
private abbrev naeRepeated : CSP Unit ℕ := [⟨(), [7, 7, 7]⟩]
private abbrev naeRepeatedCert : Graph.RotationCertificate := ⟨[4, 3, 0, 5, 2, 1]⟩

example : (compile naeArity naeSem (naeInput, naeCert)).eval Table.sem
    (fun n => decide (n ≠ 2)) = true := by decide +kernel
example : (compile naeArity naeSem (naeRepeated, naeRepeatedCert)).map Constraint.scope =
    [[0, 1, 2], [0], [1], [2]] := by
  rw [compile, ite_eq_left (by decide +kernel)]
  rw [body, show whiteScopes naeRepeated naeRepeatedCert = [[0], [1], [2]] by decide]
  rfl
example : ¬ (compile naeArity naeSem (naeRepeated, naeRepeatedCert)).Satisfiable Table.sem := by
  rw [satisfiable_compile_iff naeArity naeSem naeSelf]
  rintro ⟨_, _, σ, hσ⟩
  cases h : σ 7 <;> simp [naeRepeated, CSP.eval, Constraint.eval, naeSem, h] at hσ

-- Mirrored and toroidal certificates reject at the numerical input guard.
example : compile naeArity naeSem (naeInput, ⟨[0, 5, 2, 1, 4, 3]⟩) = rejectEdge := by
  rw [compile, ite_eq_right (by decide)]

private abbrev naeSameOrder : CSP Unit ℕ := naeInput ++ naeInput
private abbrev naeOppositeOrder : CSP Unit ℕ := naeInput ++ [⟨(), [0, 2, 1]⟩]
private abbrev naeOppositeCert : Graph.RotationCertificate :=
  ⟨[6, 3, 10, 5, 8, 1, 0, 9, 4, 11, 2, 7]⟩

private theorem naeSameOrder_toroidal_false :
    verifyRotationCertificate naeSameOrder ⟨[6, 3, 8, 5, 10, 1, 0, 9, 2, 11, 4, 7]⟩ = false := by
  rw [verifyRotationCertificate,
    show incidenceGraph naeSameOrder =
      ⟨[0, 1, 2, 3, 4], [(0, 3), (1, 3), (2, 3), (0, 4), (1, 4), (2, 4)]⟩ by decide]
  decide +kernel

example : compile naeArity naeSem
    (naeSameOrder, ⟨[6, 3, 8, 5, 10, 1, 0, 9, 2, 11, 4, 7]⟩) = rejectEdge := by
  simp only [compile, naeSameOrder_toroidal_false, Bool.and_false, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte]

private theorem naeSameOrder_not_mem : naeSameOrder ∉ OrderedPolygonalCSPSAT naeArity naeSem := by
  intro hmem
  obtain ⟨r, hz, ho⟩ := (CSP.admitsScopeFaceDrawing_iff_ordered_incidence naeSameOrder).mp
    ((OrderedPolygonalCSPSAT.mem_iff_scopeFaceDrawing naeArity naeSem naeSameOrder).mp hmem).1
  have hc : verifyRotationCertificate naeSameOrder (Graph.RotationCertificate.ofRotation r) =
      true :=
    verifyRotationCertificate_ofRotation r hz ho
  set c := Graph.RotationCertificate.ofRotation r
  have hlen : c.successor.length = 12 := Graph.RotationCertificate.length_ofRotation r
  have harg : verifyArgumentOrder naeSameOrder c = true :=
    (Bool.and_eq_true _ _).mp hc |>.2
  simp only [verifyArgumentOrder, List.all_eq_true, decide_eq_true_eq] at harg
  have harg_at : ∀ a a₁ b idx, ((a, a₁, b), idx) ∈ (CSP.occurrences naeSameOrder).zipIdx →
      c.successor.getD (2 * idx + 1) 0 =
        2 * argumentNextIndex naeSameOrder a a₁ + 1 := fun a a₁ b idx h => by
    simpa only [List.getD_eq_getElem?_getD] using harg _ h
  have h1 : c.successor.getD 1 0 = 3 := harg_at 0 0 0 0 (by decide)
  have h3 : c.successor.getD 3 0 = 5 := harg_at 0 1 1 1 (by decide)
  have h5 : c.successor.getD 5 0 = 1 := harg_at 0 2 2 2 (by decide)
  have h7 : c.successor.getD 7 0 = 9 := harg_at 1 0 0 3 (by decide)
  have h9 : c.successor.getD 9 0 = 11 := harg_at 1 1 1 4 (by decide)
  have h11 : c.successor.getD 11 0 = 7 := harg_at 1 2 2 5 (by decide)
  have hdeg2 (i j : Fin (2 * (incidenceGraph naeSameOrder).edges.length))
      (hne : i ≠ j)
      (hvert : ((Graph.Dart.indexEquiv _).symm i).vertex =
        ((Graph.Dart.indexEquiv _).symm j).vertex)
      (honly : ∀ k : Fin (2 * (incidenceGraph naeSameOrder).edges.length),
        ((Graph.Dart.indexEquiv _).symm k).vertex = ((Graph.Dart.indexEquiv _).symm i).vertex →
          k = i ∨ k = j) :
      c.successor.getD i.val 0 = j.val := by
    let di := (Graph.Dart.indexEquiv _).symm i
    let dj := (Graph.Dart.indexEquiv _).symm j
    have hdi_idx : di.index = i.val :=
      congrArg Fin.val ((Graph.Dart.indexEquiv _).apply_symm_apply i)
    have hidx : c.successor.getD i.val 0 = (r.rotate di).index := by
      rw [← hdi_idx]
      exact Graph.RotationCertificate.getD_ofRotation r di
    rw [hidx]
    let k := Graph.Dart.indexEquiv _ (r.rotate di)
    have hkv : ((Graph.Dart.indexEquiv _).symm k).vertex = di.vertex := by
      simpa only [k, Equiv.symm_apply_apply] using r.vertex_rotate di
    rcases honly k hkv with hki | hkj
    · exfalso
      have hfix : r.rotate di = di :=
        (Graph.Dart.indexEquiv _).injective
          (hki.trans ((Graph.Dart.indexEquiv _).apply_symm_apply i).symm)
      have hfix' : r.rotate⁻¹ di = di := r.rotate.symm_apply_eq.mpr hfix.symm
      obtain ⟨m, hm⟩ := (r.sameCycle_iff di dj).mpr hvert
      have hiter : ∀ z : ℤ, (r.rotate ^ z) di = di := fun z => by
        induction z with
        | zero => rfl
        | succ n ih => rw [zpow_add_one, Equiv.Perm.mul_apply, hfix, ih]
        | pred n ih => rw [zpow_sub_one, Equiv.Perm.mul_apply, hfix', ih]
      exact hne ((Graph.Dart.indexEquiv _).symm.injective ((hiter m).symm.trans hm))
    · exact congrArg Fin.val hkj
  have h0 := hdeg2 ⟨0, by decide⟩ ⟨6, by decide⟩ (by decide) (by decide) (by decide)
  have h6 := hdeg2 ⟨6, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide) (by decide)
  have h2 := hdeg2 ⟨2, by decide⟩ ⟨8, by decide⟩ (by decide) (by decide) (by decide)
  have h8 := hdeg2 ⟨8, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide) (by decide)
  have h4 := hdeg2 ⟨4, by decide⟩ ⟨10, by decide⟩ (by decide) (by decide) (by decide)
  have h10 := hdeg2 ⟨10, by decide⟩ ⟨4, by decide⟩ (by decide) (by decide) (by decide)
  have hseq : c.successor = [6, 3, 8, 5, 10, 1, 0, 9, 2, 11, 4, 7] := by
    refine List.ext_getElem (by rw [hlen]; rfl) fun idx hidx _ => ?_
    trans c.successor.getD idx 0
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
    · have hlt : idx < 12 := hlen ▸ hidx
      interval_cases idx
      · exact h0
      · exact h1
      · exact h2
      · exact h3
      · exact h4
      · exact h5
      · exact h6
      · exact h7
      · exact h8
      · exact h9
      · exact h10
      · exact h11
  have hceq : c = ⟨[6, 3, 8, 5, 10, 1, 0, 9, 2, 11, 4, 7]⟩ :=
    congrArg Graph.RotationCertificate.mk hseq
  rw [hceq, naeSameOrder_toroidal_false] at hc
  exact Bool.false_ne_true hc

-- The three shared variables force opposite cyclic orders at the two constraint sites.
-- The duplicate rows force equal orders. Erasing one before testing planarity would accept.
example : (incidenceGraph naeSameOrder).edges.toFinset =
      (incidenceGraph naeOppositeOrder).edges.toFinset ∧
    naeSameOrder ∈ CSPSAT naeArity naeSem ∧
    naeSameOrder ∉ OrderedPolygonalCSPSAT naeArity naeSem ∧
    (naeSameOrder.eraseDupsBy fun a b => decide (a = b)) ∈
      OrderedPolygonalCSPSAT naeArity naeSem ∧
    naeOppositeOrder ∈ OrderedPolygonalCSPSAT naeArity naeSem := by
  refine ⟨by decide, ⟨by decide, fun n => decide (n ≠ 2), by decide⟩, naeSameOrder_not_mem, ?_, ?_⟩
  · rw [show (naeSameOrder.eraseDupsBy fun a b => decide (a = b)) = naeInput by decide]
    apply (OrderedPolygonalCSPSAT.mem_rotationCSPSAT_iff_of_verified
      ⟨naeInput, naeCert⟩ (by decide)).mp
    exact ⟨by decide, by decide, fun n => decide (n ≠ 2), by decide⟩
  · apply (OrderedPolygonalCSPSAT.mem_rotationCSPSAT_iff_of_verified
      ⟨naeOppositeOrder, naeOppositeCert⟩ (by decide)).mp
    exact ⟨by decide, by decide, fun n => decide (n ≠ 2), by decide⟩

-- Real native clients under the original encodings, with no machine/runtime premise supplied.
example : ComputableInPolyTime (compile naeArity naeSem)
    (encCSPRotationCertificate encUnit encNat) (encCSP encTable encNat) :=
  (compile_spec encUnit naeArity naeSem naeSelf (fun r _ => naeDelta r)).1

example : OrderedPolygonalCSPSAT naeArity naeSem ∈ P (encCSP encUnit encNat) :=
  OrderedPolygonalCSPSAT.mem_P_of_cyclicDifference encUnit naeArity naeSem
    (fun r _ => naeSelf r) (fun r _ => naeDelta r)

-- The empty alphabet accepts its empty instance through native recovery and the Schaefer branch.
example (encEmpty : Empty ↪ List Bool) :
    let problem := OrderedPolygonalCSPSAT (Empty.elim : Empty → ℕ) (fun r => r.elim)
    [] ∈ problem ∧ problem ∈ P (encCSP encEmpty encNat) := by
  constructor
  · rw [OrderedPolygonalCSPSAT.mem_iff_recover]
    exact ⟨by decide +kernel, by decide, fun _ => false, by decide⟩
  · exact OrderedPolygonalCSPSAT.mem_P_of_hasSchaeferPolymorphism encEmpty _ _
      (.inl fun r => r.elim)

-- A planar ordered incidence tree with wrong arity is still rejected.
private abbrev naeShortScope : CSP Unit ℕ := [⟨(), [0, 1]⟩]
private abbrev naeShortCert : Graph.RotationCertificate := ⟨[0, 3, 2, 1]⟩

example : verifyRotationCertificate naeShortScope naeShortCert = true ∧
    compile naeArity naeSem (naeShortScope, naeShortCert) = rejectEdge ∧
    naeShortScope.eval naeSem (fun n => decide (n ≠ 0)) = true ∧
    naeShortScope ∉ OrderedPolygonalCSPSAT naeArity naeSem := by
  refine ⟨by decide, by rw [compile, ite_eq_right (by decide)], by decide, ?_⟩
  rw [OrderedPolygonalCSPSAT.mem_iff_recover]
  exact fun h => (by decide : ¬ naeShortScope.WellFormed naeArity) h.2.1

-- NAE fails the ordinary Schaefer criterion. CROSS supplies a bad cyclic difference
-- while preserving the common complement shared with NAE.
private def naeCrossArity (crossSymbol : Bool) : ℕ := if crossSymbol then 4 else 3
private def naeCrossSem (crossSymbol : Bool) (row : List Bool) : Bool :=
  if crossSymbol then
    (row.getD 0 false == row.getD 2 false) && (row.getD 1 false == row.getD 3 false)
  else naeSem () row

private theorem naeCross_not_schaefer :
    ¬HasSchaeferPolymorphism naeCrossArity naeCrossSem := by
  unfold HasSchaeferPolymorphism HasPolymorphism Cslib.Logic.IsPolymorphism relation
  rintro (h | h | h | h | h | h)
  · exact absurd (h false (fun _ => ![true, false, false]) (by decide)) (by decide)
  · exact absurd (h false (fun _ => ![true, false, false]) (by decide)) (by decide)
  · exact absurd (h false ![![true, false, false], ![false, true, false]] (by decide)) (by decide)
  · exact absurd (h false ![![true, true, false], ![false, true, true]] (by decide)) (by decide)
  · exact absurd (h false ![![true, false, false], ![false, true, false], ![false, false, true]]
      (by decide)) (by decide)
  · exact absurd (h false ![![true, false, false], ![false, true, false], ![false, false, true]]
      (by decide)) (by decide)

private theorem cross_not_evenDelta :
    ¬IsEvenDeltaMatroid (cyclicDifferenceRelation
      (booleanRelation naeCrossArity naeCrossSem true)) := by
  intro h
  have hx : (fun _ : Fin (naeCrossArity true) => false) ∈
      cyclicDifferenceRelation (booleanRelation naeCrossArity naeCrossSem true) :=
    ⟨fun _ => false, rfl, by ext i; rfl⟩
  have hy : (fun _ : Fin (naeCrossArity true) => true) ∈
      cyclicDifferenceRelation (booleanRelation naeCrossArity naeCrossSem true) :=
    ⟨![true, false, true, false], rfl, by ext i; fin_cases i <;> rfl⟩
  obtain ⟨j, _, x, hxmem, hxdiff⟩ :=
    h.isDeltaMatroid.exchange hx hy (i := (0 : Fin 4)) (by decide)
  change Fin 4 → Bool at x; change Fin 4 at j
  have hx02 : x 0 = x 2 ∧ x 1 = x 3 := by
    have hm : naeCrossSem true (List.ofFn x) = true := hxmem
    simpa [naeCrossSem] using hm
  have hconst : ∀ k : Fin 4, cyclicDifference x k = (x 0 ^^ x 1) := fun k => by
    fin_cases k <;> simp [cyclicDifference, hx02.1, hx02.2, Bool.xor_comm]
  have hmem : ∀ k : Fin 4, (x 0 ^^ x 1) = flipOn {(0 : Fin 4), j} (fun _ => false) k := fun k =>
    (hconst k).symm.trans (congrFun hxdiff k)
  cases hxor : x 0 ^^ x 1
  · have h0 := hmem 0; rw [hxor] at h0; revert h0; fin_cases j <;> decide
  · have h1 := hmem 1; have h2 := hmem 2; rw [hxor] at h1 h2; revert h1 h2; fin_cases j <;> decide

example : NPComplete (encCSP encBool encNat)
    (OrderedPolygonalCSPSAT naeCrossArity naeCrossSem ∩ {F | F.Nodup}) := by
  apply (OrderedPolygonalCSPSAT.dichotomy_distinctRows encBool naeCrossArity naeCrossSem).2
  rintro (hs | hp)
  · exact naeCross_not_schaefer hs
  · exact cross_not_evenDelta
      (hp true ⟨fun _ => false, by unfold booleanRelation relation; decide⟩).2

-- Empty symbols are allowed by the static criterion and are rejected only when they occur.
private def nullaryArity (_ : Bool) : ℕ := 0
private def nullarySem (b : Bool) (_ : List Bool) : Bool := b
private theorem nullarySelf (b : Bool) :
    IsSelfComplementary (booleanRelation nullaryArity nullarySem b) := fun _ => Iff.rfl
private theorem nullaryDelta (b : Bool)
    (hne : (booleanRelation nullaryArity nullarySem b).Nonempty) :
    IsEvenDeltaMatroid (cyclicDifferenceRelation (booleanRelation nullaryArity nullarySem b)) := by
  cases b
  · obtain ⟨_, hx⟩ := hne; contradiction
  · rw [← booleanRelation_differenceTable]; unfold booleanRelation relation
    exact ⟨⟨⟨fun _ => false, by decide⟩, by decide⟩, by decide⟩

example : EdgeInstance.EvenConstraints Table.sem
    (compile nullaryArity nullarySem ([⟨false, []⟩], ⟨[]⟩)) ∧
    (compile nullaryArity nullarySem ([⟨true, []⟩], ⟨[]⟩)).Satisfiable Table.sem :=
  ⟨(compile_correct nullaryArity nullarySem nullarySelf nullaryDelta ([⟨false, []⟩], ⟨[]⟩)).2.2.1,
    (compile_correct nullaryArity nullarySem nullarySelf nullaryDelta ([⟨true, []⟩], ⟨[]⟩)).2.2.2.mp
      ⟨by decide, by decide, fun _ => false, by decide⟩⟩

-- Recovery accepts either truth value. The false nullary row fails satisfiability.
example : [⟨true, []⟩, ⟨true, []⟩] ∈ OrderedPolygonalCSPSAT nullaryArity nullarySem ∧
    (Graph.RotationRecognition.recoverCSP ([⟨true, []⟩, ⟨false, []⟩] : CSP Bool ℕ)).isSome =
      true ∧ [⟨true, []⟩, ⟨false, []⟩] ∉ OrderedPolygonalCSPSAT nullaryArity nullarySem := by
  rw [OrderedPolygonalCSPSAT.mem_iff_recover, OrderedPolygonalCSPSAT.mem_iff_recover]
  refine ⟨⟨by decide +kernel, by decide, fun _ => false, by decide⟩, by decide +kernel, ?_⟩
  rintro ⟨_, _, σ, hσ⟩
  simp [CSP.eval, Constraint.eval, nullarySem] at hσ

end CSPCyclicCompilerTests
