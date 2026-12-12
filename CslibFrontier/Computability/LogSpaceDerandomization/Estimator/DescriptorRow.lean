/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.DescriptorSpace
public import CslibFrontier.Computability.LogSpaceDerandomization.RowCompression.CandidateRow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength

/-!
# Candidates for an estimator row from numbered terms

`descriptorCandidateRow` uses the endpoints of numbered descriptors to enumerate the candidates
added by each group of the compressed row. The rank mask contains every endpoint, and the
increment vanishes wherever no descriptor ends. The candidate test is supplied separately.
Every nonzero clamped output has a unique port among the final retained ordinals.
`budget_descriptorCandidateCount` computes the candidate count within space linear in slack.
The binary lengths of the count and all candidate indices satisfy the same bound, even though
the number of candidates can be exponential in the slack.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment

open Finset Cslib Cslib.Probability Cslib.RowCompression NormalizedMoments
  Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace

variable {HP : FourthRootHierarchyParams 16 1 16 32 8} {P : ℕ} [Fact P.Prime]
  {B : HierarchyBase HP} {E : ℕ → Estimates P HP} {N : ℕ} [NeZero N]

open Classical in
/-- Numbered terms give the candidates of a row using port coverage at strictly smaller
table budgets and the supplied retention test. -/
@[expose] noncomputable def descriptorCandidateRow (Q : PortSystem B E N) (p : EstimatorParams)
    (τ : RowTask P HP) (M : ℕ) (hcover : ∀ {m}, m < M → Q.CoversRowsAt m)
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

/-- A candidate row at the current budget uses only the first matrix and the earlier
table ports. Its retained positions therefore agree across two completions of those ports
when the supplied retention bits agree. -/
theorem descriptorCandidateRow_congr_below (Q Q' : PortSystem B E N) (p : EstimatorParams)
    (τ : RowTask P HP) {M : ℕ} (hcover : ∀ {m}, m < M → Q.CoversRowsAt m)
    (hcover' : ∀ {m}, m < M → Q'.CoversRowsAt m)
    (hbase : Q.base = Q'.base) (hpos : ∀ m < M, ∀ task, Q.pos task m = Q'.pos task m)
    (σ : Environment P 3) (x : ZMod P) (keep : ℕ → ℕ → Bool) :
    descriptorCandidateRow Q p τ M hcover σ x keep =
      descriptorCandidateRow Q' p τ M hcover' σ x keep := by
  refine CandidateRow.eq_of_data rfl (funext fun j => funext fun c => ?_) rfl
  exact Desc.pos_congr_below _ Q p τ M _ σ x Q' (dyadicSlack_pos _ _) hbase hpos

/-- The number of candidates in group `j`, including the preceding row's list and the new
descriptors. The first group has no preceding list. -/
@[expose] def descriptorCandidateCount (m l K N g j : ℕ) : ℕ :=
  CandidateRow.oldLen (compatibleCapacity K g) j + descCount m l N (dyadicSlack g j)

/-- Split a candidate into a preceding-list ordinal or a descriptor of the current group.
The preceding list is empty in group zero. -/
@[expose] def descriptorCandidateRoute (K g j i : ℕ) : ℕ ⊕ ℕ :=
  let old := CandidateRow.oldLen (compatibleCapacity K g) j
  if i < old then .inl i else .inr (i - old)

/-- The computed count includes exactly the positions enumerated by the candidate row. -/
theorem descriptorCandidateRow_count (Q : PortSystem B E N) (p : EstimatorParams)
    (τ : RowTask P HP) (M : ℕ) (hcover : ∀ {m}, m < M → Q.CoversRowsAt m)
    (σ : Environment P 3) (x : ZMod P) (keep : ℕ → ℕ → Bool)
    (K j : ℕ) :
    (descriptorCandidateRow Q p τ M hcover σ x keep).count (compatibleCapacity K (groups M)) j =
      descriptorCandidateCount HP.m p.walk K N (groups M) j :=
  CandidateRow.count_eq _ _ _

open Classical in
/-- The retained ordinals of the final group list the common clamped state.
The capacity is independent of budget because the final group has slack one. -/
theorem descriptorCandidateRow_final_posList (Q : PortSystem B E N) (p : EstimatorParams)
    (τ : RowTask P HP) {M : ℕ} (hcover : ∀ {m}, m < M → Q.CoversRowsAt m)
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
/-- Every nonzero output of the clamped row has exactly one final retained port. The port
alphabet is independent of the table budget, since the final group has slack one. -/
theorem taskClamped_existsUnique_port (Q : PortSystem B E N) (p : EstimatorParams)
    (τ : RowTask P HP) {M : ℕ} (hcover : ∀ {m}, m < M → Q.CoversRowsAt m)
    (σ : Environment P 3) (x : ZMod P) (keep : ℕ → ℕ → Bool) (b : ℕ)
    {H : ℝ → ℝ → ℝ → ℝ} {e g η₀ T R₀ Lip : ℝ} (hH : RowFunction H e g η₀ T R₀ Lip)
    (hkeep : ∀ j < groups M, (descriptorCandidateRow Q p τ M hcover σ x keep).Tests
      (compatibleCapacity HP.K (groups M)) (fun _ => HP.K) (dyadicFloor p.η (groups M))
      (clampRange b M) j) :
    let port (i : Fin (compatibleCapacity HP.K 1 0)) :=
      (descriptorCandidateRow Q p τ M hcover σ x keep).pos
        (compatibleCapacity HP.K (groups M)) (groups M) i.val
    ∀ y, taskClamped p B E M b τ H σ x y ≠ 0 → ∃! i, port i = some y := by
  let state := taskClampedState p B E M b τ σ x
  have hlist := descriptorCandidateRow_final_posList Q p τ hcover σ x keep b hkeep
  intro port y hy
  apply hlist.existsUnique_of_ne_default
  intro hrow
  apply hy
  change H (state.row y 0) (state.row y 1)
    (firstRank {z | τ.frame.Y (copyBase P HP) τ.frame.a σ z} HP.K
      state.defaultValue state.row) = 0
  rw [hrow]
  exact hH.default_eq_zero default_le_firstRank

open Classical in
/-- The final retained ordinals cover every nonzero estimator entry. The usage mask and
incoming column factors can remove entries, and any surviving entry has a unique port
before those column operations. -/
theorem rowEst_existsUnique_port (Q : PortSystem B E N) (p : EstimatorParams)
    (τ : RowTask P HP) {M : ℕ} (hcover : ∀ {m}, m < M → Q.CoversRowsAt m)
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
  obtain ⟨_, _, _, _, hH, _, _⟩ := exists_taskFn_rowFunction p hζ τ
  apply taskClamped_existsUnique_port Q p τ hcover σ x keep b hH hkeep y
  intro hz
  apply hne
  unfold rowEst preTable
  rw [htable y, hz]
  split_ifs <;> simp

open Classical in
/-- To extend port coverage to the current budget, it suffices to realize its retained
ordinals and verify the retention tests on its numbered candidates. The clamping equality
uses the same decoder and exponent as those tests. -/
theorem PortSystem.coversRowsAt_of_retained (p : EstimatorParams) (e₀ : ZMod P → ℝ)
    (Q : PortSystem B (estimates p B e₀) N)
    {M : ℕ} (hcover : ∀ {m}, m < M → Q.CoversRowsAt m)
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
          (compatibleCapacity HP.K (groups M)) (groups M) i.val) → Q.CoversRowsAt M := by
  intro E htable hkeep hports τ σ x y hy
  rw [estimates_row_eq] at hy
  have hx : τ.frame.X (copyBase P HP) σ x := by
    by_contra hn
    exact hy (rowEst_zero_off_source hζ τ σ x y hn)
  obtain ⟨i, hi, -⟩ := rowEst_existsUnique_port Q p τ hcover σ x (keep τ σ x) b hζ
    (htable τ σ x) (hkeep τ σ x hx) y hy
  exact ⟨Fin.castLE hcap i, (hports τ σ x hx i).trans hi⟩

open Classical in
/-- Extend a port system at a single budget using the retained candidates computed from
earlier ports. Every new row port has a distinct endpoint, and the extension covers the
current estimator rows when the current retention tests hold. A row's ports at the current
budget are its final retained candidates, cut at the capacity and the source mask. -/
theorem PortSystem.exists_at_of_retained (p : EstimatorParams) (e₀ : ZMod P → ℝ)
    (Q : PortSystem B (estimates p B e₀) N) {M : ℕ}
    (hcover : ∀ {m}, m < M → Q.CoversRowsAt m) (hcap : compatibleCapacity HP.K 1 0 ≤ N)
    (b : ℕ) (hζ : 0 < p.ζ)
    (keep : RowTask P HP → Environment P 3 → ZMod P → ℕ → ℕ → Bool) :
    let E := estimates p B e₀
    let X τ σ x := descriptorCandidateRow Q p τ M hcover σ x (keep τ σ x)
    (∀ τ σ x y, taskTable p B E M τ (taskFn p τ) σ x y =
      taskClamped p B E M b τ (taskFn p τ) σ x y) →
    (∀ τ σ x, τ.frame.X (copyBase P HP) σ x → ∀ j < groups M,
      (X τ σ x).Tests (compatibleCapacity HP.K (groups M)) (fun _ => HP.K)
        (dyadicFloor p.η (groups M)) (clampRange b M) j) →
    ∃ Q' : PortSystem B E N, Q'.base = Q.base ∧
      (∀ m < M, ∀ τ, Q'.pos τ m = Q.pos τ m) ∧ Q'.CoversRowsAt M ∧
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
  let Q' : PortSystem B E N :=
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
  have hprior {m : ℕ} (hm : m < M) : Q'.CoversRowsAt m := by
    intro τ σ x y hy
    obtain ⟨i, hi⟩ := hcover hm τ σ x y hy
    exact ⟨i, by rwa [hsame m hm τ]⟩
  have hx (τ : RowTask P HP) (σ : Environment P 3) (x : ZMod P) :
      descriptorCandidateRow Q' p τ M hprior σ x (keep τ σ x) = X τ σ x :=
    descriptorCandidateRow_congr_below Q' Q p τ hprior hcover rfl hsame σ x (keep τ σ x)
  have hout (τ σ x) (hsrc : τ.frame.X (copyBase P HP) σ x) (i : Fin (compatibleCapacity HP.K 1 0)) :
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

/-- Candidate indices and the scan's upper counter each take binary space linear in the group's
slack, with a constant depending on the fixed descriptor parameters. -/
theorem length_encNat_le_of_le_descriptorCandidateCount (m l K N : ℕ) :
    ∃ C : ℕ, ∀ {g j i}, j < g → i ≤ descriptorCandidateCount m l K N g j →
      (encNat i).length ≤ C * dyadicSlack g j := by
  let a := K + 1 + 128
  let b := 80 * l + 2 * N + kindCount m + 2
  let c := max a (2 * b)
  refine ⟨c + 2, fun {g j i} hj hi => ?_⟩
  let d := dyadicSlack g j
  have hd : 0 < d := dyadicSlack_pos _ _
  have hold : CandidateRow.oldLen (compatibleCapacity K g) j ≤ 2 ^ (a * d) := by
    cases j with
    | zero => exact Nat.zero_le _
    | succ k =>
      have hprev : dyadicSlack g k = 2 * d := dyadicSlack_succ hj
      calc
        compatibleCapacity K g k ≤ 2 ^ (K + 1) * 2 ^ (64 * dyadicSlack g k) :=
          Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := K + 1)).le
        _ ≤ 2 ^ (a * d) := by
          rw [← pow_add, hprev]
          apply Nat.pow_le_pow_right (by decide)
          have hk := Nat.le_mul_of_pos_right (K + 1) hd
          dsimp only [a]
          rw [Nat.add_mul]
          omega
  have hnew : descCount m l N d ≤ 2 ^ (2 * b * d) := by
    refine (descCount_le m l N d).trans (Nat.pow_le_pow_right (by decide) ?_)
    change b * d + b ≤ 2 * b * d
    calc
      b * d + b ≤ b * d + b * d := Nat.add_le_add_left (Nat.le_mul_of_pos_right b hd) _
      _ = 2 * b * d := by rw [← two_mul, Nat.mul_assoc]
  have hbound : i ≤ 2 ^ (c * d + 1) := by
    refine hi.trans ?_
    rw [descriptorCandidateCount, pow_succ', two_mul]
    exact Nat.add_le_add (hold.trans (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right _ (le_max_left _ _))))
      (hnew.trans (Nat.pow_le_pow_right (by decide)
        (Nat.mul_le_mul_right _ (le_max_right _ _))))
  apply length_encNat_le_of_lt_two_pow
  refine (lt_of_le_of_lt hbound (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))).trans_le ?_
  apply Nat.pow_le_pow_right (by decide)
  change c * d + 1 + 1 ≤ (c + 2) * d
  rw [Nat.add_mul]
  omega

/-- Compute the boundary between the preceding list and the numbered descriptors in the
current group. -/
theorem budget_descriptorOldLen (K : ℕ) {α : Type} {enc : α ↪ List Bool}
    {S g j : α → ℕ} (hg : ComputableInSpace g enc encNat S)
    (hj : ComputableInSpace j enc encNat S) (hS : (fun x => dyadicSlack (g x) (j x)) ≼ S) :
    ComputableInSpace (fun x => CandidateRow.oldLen (compatibleCapacity K (g x)) (j x))
      enc encNat S := by
  have hprev : (fun x => (2 : ℕ) ^ (g x - j x)) ≼ S := by
    refine (BigOLe.of_le fun x => ?_).trans (.const_mul 2 hS)
    rw [dyadicSlack, ← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hp := budget_twoPow (budget_natSub hg hj)
    ((BigOLe.of_le fun x => Nat.lt_two_pow_self.le).trans hprev)
  have hcap := budget_natMul (budget_const (K + 1))
    (budget_twoPow (budget_natMul (budget_const 64) hp) (.const_mul 64 hprev))
  refine (budget_ite (budget_natEq hj (budget_const 0)) (budget_const 0) hcap).of_enc_eq
    fun x => ?_
  cases j x <;>
    simp [CandidateRow.oldLen, compatibleCapacity, dyadicSlack]

/-- Compute the number of candidates within a common budget that covers the current slack. -/
theorem budget_descriptorCandidateCount (m l K N : ℕ) {α : Type} {enc : α ↪ List Bool}
    {S g j : α → ℕ} (hg : ComputableInSpace g enc encNat S)
    (hj : ComputableInSpace j enc encNat S) (hS : (fun x => dyadicSlack (g x) (j x)) ≼ S) :
    ComputableInSpace (fun x => descriptorCandidateCount m l K N (g x) (j x)) enc encNat S := by
  have hd : ComputableInSpace (fun x => dyadicSlack (g x) (j x)) enc encNat S :=
    budget_twoPow (budget_natSub hg (budget_natSucc hj))
      ((BigOLe.of_le fun x => Nat.lt_two_pow_self.le).trans hS)
  exact budget_natAdd (budget_descriptorOldLen K hg hj hS) (budget_descCount m l N hd hS)

/-- The routing decision uses the same workspace bound as the candidate enumeration. -/
theorem budget_descriptorCandidateRoute (K : ℕ) {α : Type} {enc : α ↪ List Bool}
    {S g j i : α → ℕ} (hg : ComputableInSpace g enc encNat S)
    (hj : ComputableInSpace j enc encNat S) (hi : ComputableInSpace i enc encNat S)
    (hS : (fun x => dyadicSlack (g x) (j x)) ≼ S) :
    ComputableInSpace (fun x => descriptorCandidateRoute K (g x) (j x) (i x))
      enc (encSum encNat encNat) S := by
  have hold := budget_descriptorOldLen K hg hj hS
  exact (budget_ite (budget_natLt hi hold) (budget_sumInl hi)
    (budget_sumInr (budget_natSub hi hold))).of_enc_eq fun x => by
      simp [descriptorCandidateRoute]

end Matrix.HierarchyParams.H4RankEnvironment
