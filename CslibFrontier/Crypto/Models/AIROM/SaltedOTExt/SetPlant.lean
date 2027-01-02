/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedOTExt.Defs

/-!
# Internal Coordinate-Set Planting Helpers

Internal helper module (not re-exported by `CslibFrontier.Crypto.Models.AIROM.SaltedOTExt`).
Provides coordinate-set planting (`plantShift`), the partial offset projection (`shiftProj`), and
its equivalence with `shiftCoordSet` (`mem_shiftCoordSet_iff_shiftProj`) for use with
`Cslib.ProbOracleComp.predHitProb`, `Cslib.ProbOracleComp.abs_run_agree_sub_le`, and
`Cslib.ProbOracleComp.sum_predHitProb_le` from
`CslibFrontier.Languages.Probabilistic.Oracle.Latch`.
-/

namespace Cslib.Crypto.AIROM.SaltedOTExt.Internal

open Cslib.Probability Cslib.ProbOracleComp
open scoped Probability

section SetPlant

variable {Salt R : Type} {k m : ℕ}

/-- The `m` oracle coordinates `{(a, t j + s, j) | j : Fin m}` queried with offset `s`. -/
@[expose] public def shiftCoordSet [DecidableEq Salt] (a : Salt) (t : Fin m → BitString k)
    (s : BitString k) : Finset (SaltedOTExtDomain Salt k m) :=
  Finset.univ.image fun j : Fin m => (a, t j + s, j)

/-- Replace `H` on the shifted coordinates `(a, t j + s, j)` by `v j`. -/
@[expose] public noncomputable def plantShift (a : Salt)
    (t : Fin m → BitString k)
    (s : BitString k) (H : SaltedOTExtDomain Salt k m → R) (v : Fin m → R) :
    SaltedOTExtDomain Salt k m → R :=
  Function.extend (fun j : Fin m => (a, t j + s, j)) v H

/-- `j |-> (a, t j + s, j)` is injective because its third component is `j`. -/
public theorem shiftEmb_injective (a : Salt) (t : Fin m → BitString k) (s : BitString k) :
    Function.Injective (fun j : Fin m => (a, t j + s, j)) := by
  intro j₁ j₂ h
  exact (Prod.mk.inj (Prod.mk.inj h).2).2

/-- Evaluating `plantShift` at `(a, t j + s, j)` returns `v j`. -/
public theorem plantShift_apply_eq (a : Salt) (t : Fin m → BitString k)
    (s : BitString k) (H : SaltedOTExtDomain Salt k m → R) (v : Fin m → R) (j : Fin m) :
    plantShift a t s H v (a, t j + s, j) = v j :=
  (shiftEmb_injective a t s).extend_apply v H j

/-- Outside `shiftCoordSet a t s`, `plantShift` agrees with `H`. -/
public theorem plantShift_apply_of_notMem [DecidableEq Salt] (a : Salt)
    (t : Fin m → BitString k) (s : BitString k) (H : SaltedOTExtDomain Salt k m → R)
    (v : Fin m → R) {q : SaltedOTExtDomain Salt k m} (hq : q ∉ shiftCoordSet a t s) :
    plantShift a t s H v q = H q := by
  have hnot : ¬ ∃ j : Fin m, (a, t j + s, j) = q := fun ⟨j, hj⟩ =>
    hq (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩)
  exact Function.extend_apply' v H q hnot

/-- When `s != 0`, `(a, t j, j)` never lies in `shiftCoordSet a t s`. -/
public theorem keep_notMem_shiftCoordSet [DecidableEq Salt] (a : Salt)
    (t : Fin m → BitString k) {s : BitString k} (hs : s ≠ 0) (j : Fin m) :
    (a, t j, j) ∉ shiftCoordSet a t s := by
  intro hmem
  obtain ⟨j', _, hj'⟩ := Finset.mem_image.mp hmem
  have hpair := Prod.mk.inj (Prod.mk.inj hj').2
  cases hpair.2
  have hs0 : s = 0 := by
    have h1 : t j + s = t j + 0 := by simpa using hpair.1
    exact add_left_cancel h1
  exact hs hs0

/-- Number of offsets `s` for which `shiftCoordSet a t s` intersects a fixed set `F`. -/
public theorem card_s_hit_finset_le [DecidableEq Salt] (a : Salt) (t : Fin m → BitString k)
    (F : Finset (SaltedOTExtDomain Salt k m)) :
    (Finset.univ.filter fun s : BitString k => ¬ Disjoint (shiftCoordSet a t s) F).card ≤
      (F.filter fun q => q.1 = a).card := by
  let key : SaltedOTExtDomain Salt k m → BitString k := fun (_, qx, qj) => qx + t qj
  refine (Finset.card_le_card (t := (F.filter fun q => q.1 = a).image key) ?_).trans
    Finset.card_image_le
  intro s hs
  have hnot := (Finset.mem_filter.mp hs).2
  rw [Finset.not_disjoint_iff] at hnot
  obtain ⟨q, hqS, hqF⟩ := hnot
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hqS
  refine Finset.mem_image.mpr ⟨(a, t j + s, j), Finset.mem_filter.mpr ⟨hqF, rfl⟩, ?_⟩
  simp only [key]
  rw [add_comm (t j) s, BitString.add_cancel_right]

/-- Partial projection sending `(a, qx, qj)` to `some (qx + t qj)` and other salts to `none`. -/
@[expose] public def shiftProj [DecidableEq Salt] (a : Salt) (t : Fin m → BitString k) :
    SaltedOTExtDomain Salt k m → Option (BitString k) :=
  fun (qa, qx, qj) => if qa = a then some (qx + t qj) else none

/-- Membership in `shiftCoordSet a t s` is equivalent to `shiftProj a t q = some s`. -/
public theorem mem_shiftCoordSet_iff_shiftProj [DecidableEq Salt] (a : Salt)
    (t : Fin m → BitString k) (s : BitString k) (q : SaltedOTExtDomain Salt k m) :
    q ∈ shiftCoordSet a t s ↔ shiftProj a t q = some s := by
  rcases q with ⟨qa, qx, qj⟩
  constructor
  · intro hmem
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
    have ha : qa = a := (Prod.mk.inj hj).1.symm
    have hx : qx = t j + s := (Prod.mk.inj (Prod.mk.inj hj).2).1.symm
    have hj' : qj = j := (Prod.mk.inj (Prod.mk.inj hj).2).2.symm
    subst ha hx hj'
    simp [shiftProj, add_comm (t qj) s, BitString.add_cancel_right]
  · intro hproj
    by_cases ha : qa = a
    · subst ha
      simp only [shiftProj, ↓reduceIte, Option.some.injEq] at hproj
      refine Finset.mem_image.mpr ⟨qj, Finset.mem_univ qj, ?_⟩
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      rw [← hproj, add_comm qx (t qj), BitString.add_cancel_left]
    · simp [shiftProj, ha] at hproj

end SetPlant

end Cslib.Crypto.AIROM.SaltedOTExt.Internal
