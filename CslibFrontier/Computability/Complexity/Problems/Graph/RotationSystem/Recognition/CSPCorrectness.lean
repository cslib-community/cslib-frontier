/-
Copyright (c) 2026 Erik Demaine, OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Recognition.Correctness
import CslibFrontier.Computability.Complexity.Problems.CSP.IncidencePrefix
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Recognition.Split
import CslibFrontier.Tactic.FinIndex
import Mathlib.Data.List.GetD

/-!
# Fixed-rotation recognition on CSP incidence graphs

The fixed word at a constraint lists its argument ends in literal scope order, even for
repeated variables. A nullary constraint has an empty word. Thus the existing CSP recovery
program produces a certificate exactly when the incidence graph admits an ordered rotation
of numerical genus zero.
-/

public section

namespace Cslib.Complexity.Graph.RotationRecognition

variable {Rel V : Type} [DecidableEq V]

private def constraintWord (F : Cslib.Logic.PL.CSP Rel V) (i : Fin F.length) : List ℕ :=
  List.ofFn fun j : Fin F[i.val].scope.length => (CSP.incidenceDart ⟨i, j⟩ true).index

private theorem fiber_constraint (F : Cslib.Logic.PL.CSP Rel V) (i : Fin F.length) :
    fiber (CSP.incidenceGraph F) (F.numVars + i.val) = constraintWord F i := by
  let G := CSP.incidenceGraph F
  let v := F.numVars + i.val
  have hsorted : (fiber G v).Pairwise (· < ·) :=
    List.pairwise_lt_range.filter _
  have hword : (constraintWord F i).Pairwise (· < ·) := by
    apply List.pairwise_iff_getElem.mpr
    intro a b ha hb hab
    simp only [constraintWord, List.getElem_ofFn, Dart.index, CSP.incidenceDart, Bool.toNat_true]
    rw [CSP.incidenceEdgeIndex_eq_prefix, CSP.incidenceEdgeIndex_eq_prefix]
    change 2 * ((Cslib.Logic.PL.CSP.vars (F.take i.val)).length + a) + 1 <
      2 * ((Cslib.Logic.PL.CSP.vars (F.take i.val)).length + b) + 1
    omega
  apply List.Perm.eq_of_pairwise (fun _ _ _ _ hab hba => (Nat.lt_asymm hab hba).elim)
    hsorted hword
  refine (List.perm_ext_iff_of_nodup (nodup_fiber G v) (hword.imp Nat.ne_of_lt)).mpr ?_
  intro a
  constructor
  · intro ha
    let d : Dart G := (Dart.indexEquiv G).symm ⟨a, (mem_fiber.mp ha).1⟩
    have hd : d.index = a := congrArg Fin.val ((Dart.indexEquiv G).apply_symm_apply _)
    have hv : d.vertex = v := by rw [← Dart.vertex_index, hd]; exact (mem_fiber.mp ha).2
    obtain ⟨o, ho⟩ := CSP.exists_incidenceDart d
    have hord := (congrArg Dart.vertex ho).trans hv
    rw [CSP.vertex_incidenceDart] at hord
    have hside : d.2 = true := by
      cases hs : d.2 with
      | true => rfl
      | false =>
        simp only [hs, Bool.false_eq_true, ite_false, v] at hord
        have hlt := List.idxOf_lt_length_of_mem
          (Cslib.Logic.PL.CSP.mem_distinctVars.mpr o.var_mem)
        rw [F.length_distinctVars] at hlt
        omega
    rw [hside, ite_eq_left rfl] at hord
    rcases o with ⟨k, j⟩
    have hki : k = i := Fin.ext (Nat.add_left_cancel hord)
    subst k
    exact List.mem_ofFn.mpr ⟨j, (congrArg Dart.index (by simpa only [hside] using ho)).trans hd⟩
  · intro ha
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
    simpa only [CSP.vertex_incidenceDart, ite_true, G, v] using
      index_mem_fiber (CSP.incidenceDart (F := F) ⟨i, j⟩ true)

private theorem getD_ofCSP_constraint (F : Cslib.Logic.PL.CSP Rel V) (i : Fin F.length) :
    (ofCSP F).orders.getD (F.numVars + i.val) none = some (constraintWord F i) := by
  have hv : F.numVars + i.val < (CSP.incidenceGraph F).vertices.length := by
    rw [CSP.length_vertices_incidenceGraph]
    exact Nat.add_lt_add_left i.isLt _
  change (freePrefix (CSP.incidenceGraph F) F.numVars).orders.getD _ _ = _
  have hd : (CSP.incidenceGraph F).vertices = List.range
      (CSP.incidenceGraph F).vertices.length := (valid_ofCSP F).1
  rw [getD_freePrefix _ _ _ hd hv, ite_eq_right (by omega), fiber_constraint]

private theorem constraintWord_step (F : Cslib.Logic.PL.CSP Rel V) (i : Fin F.length)
    (j : Fin F[i.val].scope.length) :
    nextInWord (constraintWord F i) j.val =
      (CSP.incidenceDart (CSP.argumentSuccessor ⟨i, j⟩) true).index := by
  have hnext {n : ℕ} (k : Fin n) :
      (if k.val + 1 < n then k.val + 1 else 0) = (finRotate n k).val := by
    cases n with
    | zero => exact k.elim0
    | succ n => fin_index [coe_finRotate]
  simp only [nextInWord, constraintWord, List.length_ofFn, hnext]
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn]; exact (finRotate _ j).isLt),
    List.getElem_ofFn]
  rfl

/-- Fixing exactly the constraint-side words of the dense incidence graph is equivalent to
preserving every original cyclic argument successor. No relation semantics is inspected. -/
private theorem realizes_ofCSP_iff {F : Cslib.Logic.PL.CSP Rel V}
    (r : RotationSystem (CSP.incidenceGraph F)) :
    Realizes (ofCSP F) r ↔ CSP.RespectsArgumentOrder r := by
  constructor
  · intro hr o
    rcases o with ⟨i, j⟩
    have hj : j.val < (constraintWord F i).length := by
      simpa only [constraintWord, List.length_ofFn] using j.isLt
    have hd : (CSP.incidenceDart ⟨i, j⟩ true).index = (constraintWord F i).getD j.val 0 := by
      rw [List.getD_eq_getElem _ _ hj]
      simp only [constraintWord, List.getElem_ofFn]
    apply (Dart.indexEquiv _).injective
    apply Fin.ext
    exact (hr _ _ (getD_ofCSP_constraint F i) _ hj _ hd).trans
      (constraintWord_step F i j)
  · intro hr v word hv k hk d hd
    have hbound : v < (CSP.incidenceGraph F).vertices.length := by
      by_contra! h
      have h' : (ofCSP F).orders.length ≤ v := (valid_ofCSP F).2.2.1.symm ▸ h
      rw [List.getD_eq_default _ _ h'] at hv
      contradiction
    have hle : F.numVars ≤ v := by
      by_contra! h
      change (freePrefix (CSP.incidenceGraph F) F.numVars).orders.getD _ _ = _ at hv
      have hd : (CSP.incidenceGraph F).vertices = List.range
          (CSP.incidenceGraph F).vertices.length := (valid_ofCSP F).1
      rw [getD_freePrefix _ _ _ hd hbound, ite_eq_left h] at hv
      contradiction
    let i : Fin F.length := ⟨v - F.numVars, by
      rw [CSP.length_vertices_incidenceGraph] at hbound
      omega⟩
    have hiv : F.numVars + i.val = v := by
      dsimp only [i]
      omega
    have hword := getD_ofCSP_constraint F i
    rw [hiv, hv] at hword
    have hw := Option.some.inj hword
    have hk' : k < (constraintWord F i).length := hw ▸ hk
    let j : Fin F[i.val].scope.length :=
      ⟨k, by simpa only [constraintWord, List.length_ofFn] using hk'⟩
    have hde : d = CSP.incidenceDart ⟨i, j⟩ true := by
      apply (Dart.indexEquiv _).injective
      apply Fin.ext
      change d.index = (CSP.incidenceDart ⟨i, j⟩ true).index
      exact hd.trans (by
        rw [hw, List.getD_eq_getElem _ _ hk']
        simp only [constraintWord, List.getElem_ofFn, j])
    calc
      (r.rotate d).index = (r.rotate (CSP.incidenceDart ⟨i, j⟩ true)).index :=
        congrArg (fun e => (r.rotate e).index) hde
      _ = nextInWord (constraintWord F i) k :=
        (congrArg Dart.index (hr ⟨i, j⟩)).trans (constraintWord_step F i j).symm
      _ = nextInWord word k := congrArg (fun w => nextInWord w k) hw.symm

/-- The existing incidence recovery program returns a certificate exactly for CSPs admitting
a numerical genus-zero incidence rotation that preserves the literal cyclic argument order.
All argument positions, including repeated variables, use their own indexed occurrence. -/
theorem recoverCSP_exists_iff (F : Cslib.Logic.PL.CSP Rel V) :
    (∃ c, recoverCSP F = some c) ↔
      ∃ r : RotationSystem (CSP.incidenceGraph F), r.NumericalGenusZero ∧
        CSP.RespectsArgumentOrder r := by
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨h, hz, ho⟩ := (CSP.verifyRotationCertificate_eq_true_iff F c).mp (recoverCSP_sound hc)
    exact ⟨RotationCertificate.decode _ _ h, hz, ho⟩
  · rintro ⟨r, hz, ho⟩
    obtain ⟨c, hc⟩ := (recover_exists_iff (ofCSP F)).mpr
      ⟨valid_ofCSP F, r, hz, (realizes_ofCSP_iff r).mpr ho⟩
    obtain ⟨hg, hf⟩ := recover_sound hc
    obtain ⟨hrot, hrz⟩ := (RotationCertificate.verifyGenusZero_eq_true_iff _ _).mp hg
    have hcheck : CSP.verifyRotationCertificate F c = true :=
      (CSP.verifyRotationCertificate_eq_true_iff F c).mpr
        ⟨hrot, hrz, (realizes_ofCSP_iff _).mp (verifyFixed_realizes hrot hf)⟩
    exact ⟨c, by rw [recoverCSP, hc, Option.elim_some, ite_eq_left hcheck]⟩

end Cslib.Complexity.Graph.RotationRecognition
