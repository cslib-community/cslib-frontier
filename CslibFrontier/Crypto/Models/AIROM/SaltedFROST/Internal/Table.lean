/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedFROST.Defs

/-!
# Partial Random-Oracle Tables for the Salted FROST Simulator

Provides the partial salt-`a` random-oracle table (`FrostTable`), its completion by a fallback
oracle (`mergeFrostTable`), the session collision check (`sessionBad`), the session programmer
(`writeSession`), and table-cardinality growth bounds.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedFROST.Internal.FrostTable`, `mergeFrostTable`, `tableCard`,
  `sessionBad`, `writeSession`.

## Main results

* `Cslib.Crypto.AIROM.SaltedFROST.Internal.writeSession_of_msg_ne`: sessions for other messages
  leave the table unchanged.
* `Cslib.Crypto.AIROM.SaltedFROST.Internal.tableCard_writeSession_le`, `tableCard_update_le`:
  table size growth bounds.
-/

namespace Cslib.Crypto.AIROM.SaltedFROST.Internal

/-! ### Table Operations -/

/-- Partial table recording cached or programmed salt-`a` random-oracle entries. -/
public abbrev FrostTable (Party G M F : Type) : Type :=
  FrostROInput Party G M → Option F

/-- Extend a partial table `tbl` with a total fallback oracle `h`. -/
@[expose] public def mergeFrostTable {Party G M F : Type} (tbl : FrostTable Party G M F)
    (h : FrostROInput Party G M → F) : FrostROInput Party G M → F :=
  fun x => (tbl x).getD (h x)

/-- Count the number of defined entries in a partial table. -/
@[expose] public noncomputable def tableCard {Party G M F : Type}
    [Fintype Party] [DecidableEq Party] [Fintype G] [Fintype M]
    (tbl : FrostTable Party G M F) : ℕ :=
  open scoped Classical in (Finset.univ.filter fun x => (tbl x).isSome).card

/-- Check whether any binding-factor or challenge input for a session is already in `tbl`. -/
@[expose] public def sessionBad {Party G M F : Type}
    (tbl : FrostTable Party G M F) (quorum : Finset Party) (pk : G) (m : M)
    (B : CommitList Party G) (R : G) : Bool :=
  (decide (∃ i ∈ quorum, (tbl (.rho i m B)).isSome)) || (tbl (.sig pk R m)).isSome

/-- Program all binding factors `rho` (for `i in quorum`) and signature challenge `c` into `tbl`. -/
@[expose] public def writeSession {Party G M F : Type}
    [Fintype Party] [DecidableEq Party] [DecidableEq G] [DecidableEq M]
    (tbl : FrostTable Party G M F) (quorum : Finset Party) (pk : G) (m : M)
    (B : CommitList Party G) (R : G) (rho : Party → F) (c : F) : FrostTable Party G M F :=
  fun x => match x with
    | .rho i m' B' => if i ∈ quorum ∧ m' = m ∧ B' = B then some (rho i) else tbl x
    | .sig pk' R' m' => if pk' = pk ∧ R' = R ∧ m' = m then some c else tbl x

/-- `writeSession` leaves every entry for a different message unchanged. -/
public theorem writeSession_of_msg_ne {Party G M F : Type}
    [Fintype Party] [DecidableEq Party] [DecidableEq G] [DecidableEq M]
    (tbl : FrostTable Party G M F) (quorum : Finset Party) (pk : G) {m : M}
    (B : CommitList Party G) (R : G) (rho : Party → F) (c : F) {x : FrostROInput Party G M}
    (hx : x.msg ≠ m) :
    writeSession tbl quorum pk m B R rho c x = tbl x := by
  cases x with
  | rho i m' B' =>
    have hne : ¬(i ∈ quorum ∧ m' = m ∧ B' = B) := fun ⟨_, hm, _⟩ => hx hm
    simp only [writeSession, hne, ↓reduceIte]
  | sig pk' R' m' =>
    have hne : ¬(pk' = pk ∧ R' = R ∧ m' = m) := fun ⟨_, _, hm⟩ => hx hm
    simp only [writeSession, hne, ↓reduceIte]

/-- Writing a signing session increases `tableCard` by at most `|Party| + 1`. -/
public theorem tableCard_writeSession_le {Party G M F : Type}
    [Fintype Party] [DecidableEq Party] [Fintype G] [DecidableEq G] [Fintype M] [DecidableEq M]
    (tbl : FrostTable Party G M F) (quorum : Finset Party) (pk : G) (m : M)
    (B : CommitList Party G) (R : G) (rho : Party → F) (c : F) :
    tableCard (writeSession tbl quorum pk m B R rho c) ≤
      tableCard tbl + Fintype.card Party + 1 := by
  classical
  unfold tableCard
  let s0 := Finset.univ.filter fun x => (tbl x).isSome
  let sRho := Finset.univ.image fun i : Party => FrostROInput.rho i m B
  let sSig : Finset (FrostROInput Party G M) := {.sig pk R m}
  have hsub : (Finset.univ.filter fun x => (writeSession tbl quorum pk m B R rho c x).isSome) ⊆
      s0 ∪ sRho ∪ sSig := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    cases x with
    | rho i m' B' =>
      by_cases h : i ∈ quorum ∧ m' = m ∧ B' = B
      · rcases h with ⟨_, rfl, rfl⟩
        exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))
      · simp only [writeSession, h, ↓reduceIte] at hx
        exact Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨by simp, hx⟩))
    | sig pk' R' m' =>
      by_cases h : pk' = pk ∧ R' = R ∧ m' = m
      · rcases h with ⟨rfl, rfl, rfl⟩
        exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
      · simp only [writeSession, h, ↓reduceIte] at hx
        exact Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨by simp, hx⟩))
  have hc1 := (Finset.card_union_le (s0 ∪ sRho) sSig).trans
    (Nat.add_le_add_right (Finset.card_union_le s0 sRho) _)
  have hc2 : sRho.card ≤ Fintype.card Party := Finset.card_image_le
  have hc3 : sSig.card = 1 := Finset.card_singleton _
  have hc0 : s0.card = (Finset.univ.filter fun x => (tbl x).isSome).card := rfl
  exact (Finset.card_le_card hsub).trans (by omega)

/-- Updating one table entry increases `tableCard` by at most `1`. -/
public theorem tableCard_update_le {Party G M F : Type}
    [Fintype Party] [DecidableEq Party] [Fintype G] [DecidableEq G] [Fintype M] [DecidableEq M]
    (tbl : FrostTable Party G M F) (x : FrostROInput Party G M) (v : F) :
    tableCard (Function.update tbl x (some v)) ≤ tableCard tbl + 1 := by
  classical
  unfold tableCard
  have hsub : (Finset.univ.filter fun y => (Function.update tbl x (some v) y).isSome) ⊆
      insert x (Finset.univ.filter fun y => (tbl y).isSome) := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    by_cases heq : y = x
    · exact heq ▸ Finset.mem_insert_self _ _
    · rw [Function.update_of_ne heq] at hy
      exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨by simp, hy⟩)
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

end Cslib.Crypto.AIROM.SaltedFROST.Internal
