/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.ClampedTable
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.DescriptorTerms
public import CslibFrontier.Computability.LogSpaceDerandomization.RowCompression.CandidateRow

/-!
# Candidates for an estimator row from numbered terms

`descriptorCandidateRow` uses the endpoints of the numbered descriptors to enumerate the
candidates added by each group of the compressed row. The rank mask contains every endpoint,
and the increment vanishes wherever no descriptor ends. The retention bits are supplied
separately. If they pass the retention tests, every nonzero estimator entry has a unique port
among the final retained positions, and a port system extends by these positions to the
current budget.

## Main definitions

* `descriptorCandidateRow`: the candidate row of a task from the numbered descriptors.

## Main results

* `descriptorCandidateRow_final_posList`: the final retained positions list the clamped state.
* `PortSystem.exists_at_of_retained`: a port system covering below a budget extends by the final
  retained positions to cover the budget.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
open Matrix

open Finset Cslib Cslib.Probability Cslib.RowCompression NormalizedMoments

variable {HP : FourthRootHierarchyParams 16 1 16 32 8} {P : ℕ} [Fact P.Prime]
  {B : HierarchyBase HP} {E : ℕ → Estimates P HP} {N : ℕ} [NeZero N]

open Classical in
/-- **The candidates of a row from the numbered descriptors**: group `j` enumerates the
endpoints `descPos` of its descriptors, which use port coverage at strictly smaller budgets, with
the supplied retention bits. -/
@[expose] noncomputable def descriptorCandidateRow (Q : PortSystem P B N) (p : EstimatorParams)
    (τ : RowTask P HP) (M : ℕ) (hcover : ∀ {m}, m < M → Q.CoversRowsAt E m)
    (σ : Environment P 3) (x : ZMod P) (keep : ℕ → ℕ → Bool) :
    CandidateRow {y | τ.frame.Y (copyBase P HP) τ.frame.a σ y}
      (rowIncrement τ.frame (copyBase P HP) p.walk p.ζ (lineSet p.roof p.pad τ)
        (lineOf B p.roof E τ) (prepEst E τ) M σ x) where
  terms j := descCount HP.m p.walk N (dyadicSlack (groups M) j)
  term j := descPos Q p τ M σ x j
  keep := keep
  mem j e y _ h := mem_filter.mpr ⟨mem_univ _, retained_of_descPos (j := j) h⟩
  cover j y h := by
    by_cases hj : j < groups M
    · exact rowIncrement_eq_zero Q p τ σ x hcover hj y h
    · have hpos : 0 < groups M := Nat.succ_pos _
      have hj₀ : j ≠ 0 := by omega
      have hnow : dyadicSlack (groups M) j = 1 := by
        rw [dyadicSlack, show groups M - (j + 1) = 0 by omega, pow_zero]
      have hprev : dyadicSlack (groups M) (j - 1) = 1 := by
        rw [dyadicSlack, show groups M - ((j - 1) + 1) = 0 by omega, pow_zero]
      funext ν
      simp only [rowIncrement, prefixIncrement, hj₀, ↓reduceIte, hnow, hprev, sub_self,
        Pi.zero_apply]

/-- A candidate row at the current budget reads only the first matrix and the earlier ports, so
it agrees for two port systems that agree below the budget. -/
theorem descriptorCandidateRow_congr_below (Q Q' : PortSystem P B N) (p : EstimatorParams)
    (τ : RowTask P HP) {M : ℕ} (hcover : ∀ {m}, m < M → Q.CoversRowsAt E m)
    (hcover' : ∀ {m}, m < M → Q'.CoversRowsAt E m)
    (hbase : Q.base = Q'.base) (hpos : ∀ m < M, ∀ task, Q.pos task m = Q'.pos task m)
    (σ : Environment P 3) (x : ZMod P) (keep : ℕ → ℕ → Bool) :
    descriptorCandidateRow Q p τ M hcover σ x keep =
      descriptorCandidateRow Q' p τ M hcover' σ x keep := by
  refine CandidateRow.eq_of_data rfl (funext fun j => funext fun c => ?_) rfl
  exact Desc.pos_congr_below _ Q p τ M _ σ x Q' hbase hpos

open Classical in
/-- **The final retained positions list the clamped state** when the retention bits pass the
tests of every group. The capacity does not depend on the budget, since the final group has
slack one. -/
theorem descriptorCandidateRow_final_posList (Q : PortSystem P B N) (p : EstimatorParams)
    (τ : RowTask P HP) {M : ℕ} (hcover : ∀ {m}, m < M → Q.CoversRowsAt E m)
    (σ : Environment P 3) (x : ZMod P) (keep : ℕ → ℕ → Bool) (b : ℕ)
    (hkeep : ∀ j < groups M, (descriptorCandidateRow Q p τ M hcover σ x keep).Tests
      (compatibleCapacity HP.K (groups M)) (fun _ => HP.K) (dyadicFloor p.η (groups M))
      (clampRange b M) j) :
    let a := taskClampedState p B E M b τ σ x
    PosList {y | τ.frame.Y (copyBase P HP) τ.frame.a σ y} a.defaultValue a.row
      (compatibleCapacity HP.K 1 0) ((descriptorCandidateRow Q p τ M hcover σ x keep).pos
        (compatibleCapacity HP.K (groups M)) (groups M)) := by
  let n := compatibleCapacity HP.K (groups M)
  let X := descriptorCandidateRow Q p τ M hcover σ x keep
  have hn (j : ℕ) : 0 < n j := by
    change 0 < (HP.K + 1) * 2 ^ (64 * dyadicSlack (groups M) j)
    positivity
  have hlist := X.posList (K := fun _ => HP.K) (ρ := dyadicFloor p.η (groups M))
    (R := clampRange b M) hn (fun j => by unfold clampRange; positivity) (groups M) hkeep
  have hcap : CandidateRow.oldLen n (groups M) = compatibleCapacity HP.K 1 0 := by
    change compatibleCapacity HP.K (Nat.log 2 M + 1) (Nat.log 2 M) =
      compatibleCapacity HP.K 1 0
    rw [compatibleCapacity, compatibleCapacity, dyadicSlack_last, dyadicSlack_last]
  rw [hcap] at hlist
  exact hlist

open Classical in
/-- Every nonzero estimator entry has exactly one final retained port when the retention bits
pass the tests and the table is the clamped table. The usage mask and the column operations
can only remove entries. -/
theorem rowEst_existsUnique_port (Q : PortSystem P B N) (p : EstimatorParams)
    (τ : RowTask P HP) {M : ℕ} (hcover : ∀ {m}, m < M → Q.CoversRowsAt E m)
    (σ : Environment P 3) (x : ZMod P) (keep : ℕ → ℕ → Bool) (b : ℕ)
    (hζ : 0 < p.ζ)
    (htable : ∀ y, taskTable p B E M τ (taskFn p τ) σ x y =
      taskClamped p B E M b τ (taskFn p τ) σ x y)
    (hkeep : ∀ j < groups M, (descriptorCandidateRow Q p τ M hcover σ x keep).Tests
      (compatibleCapacity HP.K (groups M)) (fun _ => HP.K) (dyadicFloor p.η (groups M))
      (clampRange b M) j) :
    let port (i : Fin (compatibleCapacity HP.K 1 0)) :=
      (descriptorCandidateRow Q p τ M hcover σ x keep).pos
        (compatibleCapacity HP.K (groups M)) (groups M) i.val
    ∀ y, rowEst p B E M τ σ x y ≠ 0 → ∃! i, port i = some y := by
  intro port y hne
  let state := taskClampedState p B E M b τ σ x
  obtain ⟨_, _, _, _, hH, -⟩ := exists_taskFn_rowFunction p hζ τ
  have hlist := descriptorCandidateRow_final_posList Q p τ hcover σ x keep b hkeep
  apply hlist.existsUnique_of_ne_default
  intro hrow
  apply hne
  have hz : taskClamped p B E M b τ (taskFn p τ) σ x y = 0 := by
    change taskFn p τ (state.row y 0) (state.row y 1)
      (firstRank {z | τ.frame.Y (copyBase P HP) τ.frame.a σ z} HP.K
        state.defaultValue state.row) = 0
    rw [hrow]
    exact hH.default_eq_zero default_le_firstRank
  have hpre : preTable p B E M τ σ x y = 0 := by
    rw [preTable_eq, htable y, hz, ite_self]
  unfold rowEst
  split_ifs <;> simp [hpre]

open Classical in
/-- To cover the rows of the current budget, it suffices that the retention bits pass the tests
and the ports at the budget are the final retained positions. -/
theorem PortSystem.coversRowsAt_of_retained (p : EstimatorParams) (e₀ : ZMod P → ℝ)
    (Q : PortSystem P B N)
    {M : ℕ} (hcover : ∀ {m}, m < M → Q.CoversRowsAt (estimates p B e₀) m)
    (hcap : compatibleCapacity HP.K 1 0 ≤ N)
    (b : ℕ) (hζ : 0 < p.ζ)
    (keep : RowTask P HP → Environment P 3 → ZMod P → ℕ → ℕ → Bool) :
    let E := estimates p B e₀
    (∀ τ σ x y, taskTable p B E M τ (taskFn p τ) σ x y =
      taskClamped p B E M b τ (taskFn p τ) σ x y) →
    (∀ τ σ x, τ.frame.X (copyBase P HP) σ x → ∀ j < groups M,
      (descriptorCandidateRow Q p τ M hcover σ x (keep τ σ x)).Tests
        (compatibleCapacity HP.K (groups M)) (fun _ => HP.K) (dyadicFloor p.η (groups M))
        (clampRange b M) j) →
    (∀ τ σ x, τ.frame.X (copyBase P HP) σ x → ∀ i : Fin (compatibleCapacity HP.K 1 0),
      Q.pos τ M σ x (Fin.castLE hcap i) =
        (descriptorCandidateRow Q p τ M hcover σ x (keep τ σ x)).pos
          (compatibleCapacity HP.K (groups M)) (groups M) i.val) → Q.CoversRowsAt
          (estimates p B e₀) M := by
  intro E htable hkeep hports τ σ x y hy
  rw [estimates_row_eq] at hy
  have hx : τ.frame.X (copyBase P HP) σ x := by
    by_contra hn
    exact hy (rowEst_zero_off_source hζ τ σ x y hn)
  obtain ⟨i, hi, -⟩ := rowEst_existsUnique_port Q p τ hcover σ x (keep τ σ x) b hζ
    (htable τ σ x) (hkeep τ σ x hx) y hy
  exact ⟨Fin.castLE hcap i, (hports τ σ x hx i).trans hi⟩

open Classical in
/-- **A port system extends by the retained candidates.** A port system covering below `M`
extends to `M` by the final retained positions of each row, cut at the capacity and the source
mask, when the retention bits pass the tests. The new ports are injective, and the extension
covers the rows of budget `M`. -/
theorem PortSystem.exists_at_of_retained (p : EstimatorParams) (e₀ : ZMod P → ℝ)
    (Q : PortSystem P B N) {M : ℕ}
    (hcover : ∀ {m}, m < M → Q.CoversRowsAt (estimates p B e₀) m)
    (hcap : compatibleCapacity HP.K 1 0 ≤ N)
    (b : ℕ) (hζ : 0 < p.ζ)
    (keep : RowTask P HP → Environment P 3 → ZMod P → ℕ → ℕ → Bool) :
    let E := estimates p B e₀
    let X τ σ x := descriptorCandidateRow Q p τ M hcover σ x (keep τ σ x)
    (∀ τ σ x y, taskTable p B E M τ (taskFn p τ) σ x y =
      taskClamped p B E M b τ (taskFn p τ) σ x y) →
    (∀ τ σ x, τ.frame.X (copyBase P HP) σ x → ∀ j < groups M,
      (X τ σ x).Tests (compatibleCapacity HP.K (groups M)) (fun _ => HP.K)
        (dyadicFloor p.η (groups M)) (clampRange b M) j) →
    ∃ Q' : PortSystem P B N, Q'.base = Q.base ∧
      (∀ m < M, ∀ τ, Q'.pos τ m = Q.pos τ m) ∧ Q'.CoversRowsAt (estimates p B e₀) M ∧
      ∀ τ σ x (i : Fin N), Q'.pos τ M σ x i =
        if τ.frame.X (copyBase P HP) σ x ∧ i.val < compatibleCapacity HP.K 1 0 then
          (X τ σ x).pos (compatibleCapacity HP.K (groups M)) (groups M) i.val
        else none := by
  intro E X htable hkeep
  let atM (τ : RowTask P HP) (σ : Environment P 3) (x : ZMod P) (i : Fin N) :=
    if τ.frame.X (copyBase P HP) σ x ∧ i.val < compatibleCapacity HP.K 1 0 then
      (X τ σ x).pos (compatibleCapacity HP.K (groups M)) (groups M) i.val
    else none
  have hinj (τ σ x i i' y) (hi : atM τ σ x i = some y) (hi' : atM τ σ x i' = some y) :
      i = i' := by
    unfold atM at hi hi'
    split_ifs at hi hi' with h h'
    · have hlist := descriptorCandidateRow_final_posList Q p τ hcover σ x (keep τ σ x) b
        (hkeep τ σ x h.1)
      exact Fin.ext (hlist.inj i.val h.2 i'.val h'.2 y hi hi')
  let Q' : PortSystem P B N :=
    { Q with
      pos := fun τ m σ x i => if m = M then atM τ σ x i else Q.pos τ m σ x i
      pos_inj := by
        intro τ m σ x i i' y hi hi'
        by_cases hm : m = M
        · exact hinj τ σ x i i' y
            (by simpa only [hm, ↓reduceIte] using hi) (by simpa only [hm, ↓reduceIte] using hi')
        · exact Q.pos_inj τ m σ x i i' y
            (by simpa only [hm, ↓reduceIte] using hi) (by simpa only [hm, ↓reduceIte] using hi') }
  have hsame (m : ℕ) (hm : m < M) (τ : RowTask P HP) : Q'.pos τ m = Q.pos τ m := by
    funext σ x i
    exact ite_eq_right hm.ne
  have hprior {m : ℕ} (hm : m < M) : Q'.CoversRowsAt (estimates p B e₀) m := by
    intro τ σ x y hy
    obtain ⟨i, hi⟩ := hcover hm τ σ x y hy
    exact ⟨i, by rwa [hsame m hm τ]⟩
  have hx (τ : RowTask P HP) (σ : Environment P 3) (x : ZMod P) :
      descriptorCandidateRow Q' p τ M hprior σ x (keep τ σ x) = X τ σ x :=
    descriptorCandidateRow_congr_below Q' Q p τ hprior hcover rfl hsame σ x (keep τ σ x)
  have hout (τ σ x) (hsrc : τ.frame.X (copyBase P HP) σ x)
      (i : Fin (compatibleCapacity HP.K 1 0)) :
      Q'.pos τ M σ x (Fin.castLE hcap i) =
        (X τ σ x).pos (compatibleCapacity HP.K (groups M)) (groups M) i.val := by
    change (if M = M then atM τ σ x (Fin.castLE hcap i) else _) = _
    rw [ite_eq_left rfl]
    exact ite_eq_left ⟨hsrc, i.isLt⟩
  refine ⟨Q', rfl, hsame, ?_, fun τ σ x i => ite_eq_left rfl⟩
  refine PortSystem.coversRowsAt_of_retained p e₀ Q' hprior hcap b hζ keep htable ?_ ?_
  · intro τ σ x hsrc j hj
    rw [hx τ σ x]
    exact hkeep τ σ x hsrc j hj
  · intro τ σ x hsrc i
    rw [hx τ σ x]
    exact hout τ σ x hsrc i

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
