/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.MPC.PSM
import CslibFrontier.Crypto.Protocols.MPC.CDS
import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Additive
import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Privacy
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation
import Mathlib.GroupTheory.Perm.Cycle.Concrete

/-!
# Witnesses for Private Simultaneous Messages (PSM) and Conditional Disclosure of Secrets (CDS)

External non-vacuity and execution witnesses for `Cslib.Crypto.Protocols.MPC.PSM` and
`Cslib.Crypto.Protocols.MPC.CDS`:
* `fknAddPSM` over `ZMod 5` and `fknEqPSM` over finite fields `ZMod 5` and `ZMod 7`;
* `fknTruthTablePSM` concrete decoder and privacy witness on `Bool × Fin 3`;
* `kilianMonoidPSM` 2-party `S₅` AND witness and `L = 0` empty-program privacy boundary witness;
* Bidirectional `cdsOfPSM` / `cdsOfPSMBool` and `additiveUniformAccessScheme 1 (ZMod 2)` round-trip.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.PSM

open Cslib.BranchingPrograms
open Cslib.Crypto.Protocols.MPC Cslib.Crypto.Protocols.SecretSharing
open Cslib.Probability

/-- Concrete execution and indistinguishability witness for `fknAddPSM (ZMod 5)`. -/
theorem witness_fknAdd_mod5 :
    (fknAddPSM (ZMod 5)).dec ((fknAddPSM (ZMod 5)).msg ![2, 4] 3) = 1 ∧
      (fknAddPSM (ZMod 5)).msgDist ![2, 4] = (fknAddPSM (ZMod 5)).msgDist ![1, 0] := by
  refine ⟨?_, (fknAddPSM (ZMod 5)).msgDist_eq_of_isPerfectlyPrivate (fknAddPSM_private _)
    (by decide)⟩
  change (2 + 3 : ZMod 5) + (4 - 3 : ZMod 5) = 1
  decide

/-- Concrete execution and privacy witness for `fknEqPSM` instantiated on two distinct finite
fields (`ZMod 5` and `ZMod 7`), including nonzero unit multiplier checks. -/
theorem witness_fknEq_fields :
    haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
    haveI : Fact (Nat.Prime 7) := ⟨by decide⟩
    let c5 : (ZMod 5)ˣ := Units.mk0 2 (by decide +revert)
    let c7 : (ZMod 7)ˣ := Units.mk0 3 (by decide +revert)
    (fknEqPSM (ZMod 5)).dec ((fknEqPSM (ZMod 5)).msg ![2, 2] (c5, 1)) = true ∧
      (fknEqPSM (ZMod 5)).dec ((fknEqPSM (ZMod 5)).msg ![1, 3] (c5, 1)) = false ∧
      (fknEqPSM (ZMod 5)).msgDist ![2, 2] = (fknEqPSM (ZMod 5)).msgDist ![4, 4] ∧
      (fknEqPSM (ZMod 5)).msgDist ![1, 3] = (fknEqPSM (ZMod 5)).msgDist ![0, 4] ∧
      (fknEqPSM (ZMod 7)).dec ((fknEqPSM (ZMod 7)).msg ![6, 6] (c7, 4)) = true ∧
      (fknEqPSM (ZMod 7)).dec ((fknEqPSM (ZMod 7)).msg ![6, 1] (c7, 4)) = false := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hpriv5 := fknEqPSM_private (ZMod 5)
  refine ⟨by decide, by decide,
    (fknEqPSM (ZMod 5)).msgDist_eq_of_isPerfectlyPrivate hpriv5 (by decide),
    (fknEqPSM (ZMod 5)).msgDist_eq_of_isPerfectlyPrivate hpriv5 (by decide),
    by decide, by decide⟩

/-- Concrete execution and privacy witness for `fknTruthTablePSM` on `Bool × Fin 3 → Bool`. -/
theorem witness_fknTruthTable_fin3 :
    let f : Bool × Fin 3 → Bool := fun p => p.1 && decide (p.2 = 2)
    (fknTruthTablePSM f).dec
        ((fknTruthTablePSM f).msg (psmPair true (2 : Fin 3)) (1, fun _ => false)) = true ∧
      (fknTruthTablePSM f).dec
        ((fknTruthTablePSM f).msg (psmPair false (2 : Fin 3)) (1, fun _ => true)) = false ∧
      (fknTruthTablePSM f).msgDist (psmPair false (2 : Fin 3)) =
        (fknTruthTablePSM f).msgDist (psmPair true (0 : Fin 3)) := by
  let f : Bool × Fin 3 → Bool := fun p => p.1 && decide (p.2 = 2)
  exact ⟨by decide, by decide,
    (fknTruthTablePSM f).msgDist_eq_of_isPerfectlyPrivate (fknTruthTablePSM_private f) rfl⟩

private def kilianS5CycleA : Equiv.Perm (Fin 5) :=
  List.formPerm ([0, 1, 2, 3, 4] : List (Fin 5))

private def kilianS5CycleB : Equiv.Perm (Fin 5) :=
  List.formPerm ([0, 2, 4, 3, 1] : List (Fin 5))

private def kilianS5Comm : Equiv.Perm (Fin 5) :=
  kilianS5CycleA * kilianS5CycleB * kilianS5CycleA⁻¹ * kilianS5CycleB⁻¹

private def kilianS5AndProg : MonoidProgram (Fin 2) Bool (Equiv.Perm (Fin 5)) :=
  let P₀ : MonoidProgram (Fin 2) Bool (Equiv.Perm (Fin 5)) :=
    FreeMonoid.of (Instruction.cond 0 kilianS5CycleA 1)
  let P₁ : MonoidProgram (Fin 2) Bool (Equiv.Perm (Fin 5)) :=
    FreeMonoid.of (Instruction.cond 1 kilianS5CycleB 1)
  P₀ * P₁ * P₀.inv * P₁.inv

/-- Concrete execution and privacy witness for 2-party AND via `kilianMonoidPSM` over
`Equiv.Perm (Fin 5)`, checking all 4 Boolean pairs and equality of the 3 `false`-output laws. -/
theorem witness_kilian_S5_and :
    let psm := kilianMonoidPSM kilianS5AndProg kilianS5Comm
    psm.dec (psm.msg ![false, false] (fun _ => 1)) = false ∧
      psm.dec (psm.msg ![false, true] (fun _ => Equiv.swap 0 1)) = false ∧
      psm.dec (psm.msg ![true, false] (fun _ => Equiv.swap 1 2)) = false ∧
      psm.dec (psm.msg ![true, true] (fun _ => Equiv.swap 0 2)) = true ∧
      psm.msgDist ![false, false] = psm.msgDist ![false, true] ∧
      psm.msgDist ![false, true] = psm.msgDist ![true, false] := by
  have hP0 : MonoidProgram.Computes
      (FreeMonoid.of (Instruction.cond (0 : Fin 2) kilianS5CycleA 1))
      kilianS5CycleA (fun x : Fin 2 → Bool => x 0) := fun x => by
    cases hx : x 0 <;> simp [hx]
  have hP1 : MonoidProgram.Computes
      (FreeMonoid.of (Instruction.cond (1 : Fin 2) kilianS5CycleB 1))
      kilianS5CycleB (fun x : Fin 2 → Bool => x 1) := fun x => by
    cases hx : x 1 <;> simp [hx]
  have hcomp : kilianS5AndProg.Computes kilianS5Comm (fun x : Fin 2 → Bool => x 0 && x 1) :=
    MonoidProgram.Computes.and hP0 hP1
  have hpriv := kilianMonoidPSM_private hcomp
  refine ⟨by decide, by decide, by decide, by decide,
    (kilianMonoidPSM kilianS5AndProg kilianS5Comm).msgDist_eq_of_isPerfectlyPrivate hpriv rfl,
    (kilianMonoidPSM kilianS5AndProg kilianS5Comm).msgDist_eq_of_isPerfectlyPrivate hpriv rfl⟩

/-- Boundary witness for `kilianMonoidPSM_private` at `P.toList.length = 0`: the empty
monoid program `(1 : MonoidProgram ...)` computes `fun _ => false` correctly and privately. -/
theorem witness_kilian_empty_program :
    let P : MonoidProgram (Fin 2) Bool (Equiv.Perm (Fin 5)) := 1
    P.toList.length = 0 ∧
      (kilianMonoidPSM P kilianS5Comm).IsCorrect (fun _ => false) ∧
      (kilianMonoidPSM P kilianS5Comm).IsPerfectlyPrivate (fun _ => false) := by
  let P : MonoidProgram (Fin 2) Bool (Equiv.Perm (Fin 5)) := 1
  have hcomp : P.Computes kilianS5Comm (fun _ : Fin 2 → Bool => false) := fun _ => by simp [P]
  have hne : kilianS5Comm ≠ 1 := by decide
  exact ⟨rfl, kilianMonoidPSM_correct hne hcomp, kilianMonoidPSM_private hcomp⟩

/-- Concrete round-trip non-vacuity witness for `cds_of_accessScheme` and `accessSchemeOfCDS`
over `(2, 2)` additive secret sharing (`additiveUniformAccessScheme 1 (ZMod 2)`). -/
theorem witness_cds_additive_roundtrip :
    let base := additiveUniformAccessScheme 1 (ZMod 2)
    let cds := cdsOfAccessScheme base (PMF.uniformOfFintype (Fin 1 → ZMod 2))
    let scheme := accessSchemeOfCDS (additiveAccessStructure 1) cds (fun _ => none)
      (fun _ _ _ => rfl)
      (cds_of_accessScheme base (Set.mem_singleton _)).1
      (cds_of_accessScheme base (Set.mem_singleton _)).2.1
    cds.dec ![true, true] (cds.msg ![true, true] (1 : ZMod 2) (fun _ => 0)) = 1 ∧
      cds.enc 0 false (1 : ZMod 2) (fun _ => 0) = none ∧
      ¬ (additiveAccessStructure 1).authorized {0} ∧
      scheme.access = additiveAccessStructure 1 ∧
      scheme.PerfectlyPrivate := by
  let base := additiveUniformAccessScheme 1 (ZMod 2)
  have hbridge := cds_of_accessScheme base (Set.mem_singleton _)
  let cds := cdsOfAccessScheme base (PMF.uniformOfFintype (Fin 1 → ZMod 2))
  let scheme := accessSchemeOfCDS (additiveAccessStructure 1) cds (fun _ => none)
    hbridge.2.2 hbridge.1 hbridge.2.1
  have hauth : accessPred base.access ![true, true] := by
    simp only [accessPred, base, additiveUniformAccessScheme_access,
      additiveAccessStructure_authorized_iff]
    ext i
    fin_cases i <;> simp [cdsActiveCoalition]
  have hdec : cds.dec ![true, true] (cds.msg ![true, true] (1 : ZMod 2) (fun _ => 0)) = 1 :=
    (CDSScheme.isCorrect_iff_forall_support cds (accessPred base.access)).mp hbridge.1
      ![true, true] hauth 1 (fun _ => 0) (PMF.mem_support_uniformOfFintype _)
  have hunauth : ¬ (additiveAccessStructure 1).authorized {0} := by
    rw [additiveAccessStructure_authorized_iff]
    exact ne_of_apply_ne Finset.card (by decide)
  exact ⟨hdec, rfl, hunauth, accessSchemeOfCDS_access _ _ _ _ _ _, scheme.perfectlyPrivate⟩

/-- Concrete `cds_of_psm_bool` execution and privacy witness instantiating a 1-bit `PSMScheme`
via `kilianMonoidPSM` over `Equiv.Perm (Fin 5)`. -/
theorem witness_cds_of_psm_bool :
    let P : (∀ _ : Fin 2, Bool) → Bool := fun x => x 0 && x 1
    let P₀ : MonoidProgram (Fin 2) (Bool × Bool) (Equiv.Perm (Fin 5)) :=
      FreeMonoid.of ⟨0, fun xs => if xs.1 && xs.2 then kilianS5CycleA else 1⟩
    let P₁ : MonoidProgram (Fin 2) (Bool × Bool) (Equiv.Perm (Fin 5)) :=
      FreeMonoid.of ⟨1, fun xs => if xs.1 then kilianS5CycleB else 1⟩
    let Pand := P₀ * P₁ * P₀.inv * P₁.inv
    let cds := cdsOfPSMBool (kilianMonoidPSM Pand kilianS5Comm)
    cds.dec ![true, true] (cds.msg ![true, true] true (fun _ => 1)) = true ∧
      cds.IsCorrect (fun x => P x = true) ∧
      cds.IsPrivate (fun x => P x = true) := by
  let P : (∀ _ : Fin 2, Bool) → Bool := fun x => x 0 && x 1
  let P₀ : MonoidProgram (Fin 2) (Bool × Bool) (Equiv.Perm (Fin 5)) :=
    FreeMonoid.of ⟨0, fun xs => if xs.1 && xs.2 then kilianS5CycleA else 1⟩
  let P₁ : MonoidProgram (Fin 2) (Bool × Bool) (Equiv.Perm (Fin 5)) :=
    FreeMonoid.of ⟨1, fun xs => if xs.1 then kilianS5CycleB else 1⟩
  let Pand := P₀ * P₁ * P₀.inv * P₁.inv
  have hP0 : P₀.Computes kilianS5CycleA (fun xs : Fin 2 → Bool × Bool => (xs 0).1 && (xs 0).2) :=
    fun _ => rfl
  have hP1 : P₁.Computes kilianS5CycleB (fun xs : Fin 2 → Bool × Bool => (xs 1).1) :=
    fun _ => rfl
  have hand := MonoidProgram.Computes.and hP0 hP1
  have hcomp : Pand.Computes kilianS5Comm (fun xs => P (fun i => (xs i).1) && (xs 0).2) := by
    intro xs
    rw [hand xs]
    cases h01 : (xs 0).1 <;> cases h11 : (xs 1).1 <;> cases h02 : (xs 0).2 <;>
      simp [P, h01, h11, h02, kilianS5Comm]
  have hne : kilianS5Comm ≠ 1 := by decide
  have hcds := cds_of_psm_bool (kilianMonoidPSM Pand kilianS5Comm) P 0
    (kilianMonoidPSM_correct hne hcomp) (kilianMonoidPSM_private hcomp)
  exact ⟨by decide, hcds.1, hcds.2⟩

/-- Concrete `cds_of_psm` execution and privacy witness for conditional release (`Option Bool`). -/
theorem witness_cds_of_psm_opt :
    let P : (Unit → Bool) → Bool := fun x => x ()
    let psm : PSMScheme Unit (fun _ => Bool × Bool) (fun _ => Option Bool) Unit (Option Bool) :=
      { randDist := PMF.pure ()
        enc := fun _ xs _ => if xs.1 then some xs.2 else none
        dec := fun m => m () }
    (cdsOfPSM psm false).dec (fun _ => true) ((cdsOfPSM psm false).msg (fun _ => true) true ()) =
        true ∧
      (cdsOfPSM psm false).msgDist (fun _ => false) true =
        (cdsOfPSM psm false).msgDist (fun _ => false) false ∧
      (cdsOfPSM psm false).IsCorrect (fun x => P x = true) := by
  let P : (Unit → Bool) → Bool := fun x => x ()
  let psm : PSMScheme Unit (fun _ => Bool × Bool) (fun _ => Option Bool) Unit (Option Bool) :=
    { randDist := PMF.pure ()
      enc := fun _ xs _ => if xs.1 then some xs.2 else none
      dec := fun m => m () }
  have hcorr : psm.IsCorrect fun xs => if P (fun i => (xs i).1) then some (xs ()).2 else none := by
    refine psm.isCorrect_of_forall _ fun xs _ => ?_
    change (if (xs ()).1 then some (xs ()).2 else none) =
      if (xs ()).1 then some (xs ()).2 else none
    rfl
  have hpriv : psm.IsPerfectlyPrivate
      fun xs => if P (fun i => (xs i).1) then some (xs ()).2 else none := by
    refine ⟨fun y => _root_.PMF.pure (fun _ => y), fun xs => ?_⟩
    simp only [PSMScheme.msgDist, psm, P, _root_.PMF.pure_map]
    rfl
  have hcds := cds_of_psm psm P () false hcorr hpriv
  exact ⟨rfl, hcds.2 (fun _ => false) true false (by decide), hcds.1⟩

end CslibFrontierTests.Crypto.PSM
