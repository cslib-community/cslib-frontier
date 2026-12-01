/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Tasks
import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.MatrixFacts
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.Linarith

/-!
# The rewards of the stages

The rewards of the stages that fit into the field are those of the exact hierarchy. They are in the
unit interval, and along primary copies they approach the solution.

The bounds of the hierarchy assume channels at every stage. Beyond the stages that fit into the
field, channels over larger fields are used, which change nothing at the stages that fit.

## Main results

* `rewardVec_mem_Icc`: the rewards are in the unit interval.
* `sub_rewardVec_mem_Icc`: the rewards approach the solution.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment

open Finset Cslib Cslib.Probability

variable {HP : FourthRootHierarchyParams 16 1 16 32 8}

section Sequence

variable (B : HierarchyBase HP) (F : ℕ → ℕ) [hF : ∀ l, Fact (F l).Prime]

/-- The channels of the stages over the fields `F`. -/
def seqMask (l : ℕ) (A : FrameChannel (F l) 4 1) (v : Fin (B.n * (HP.m + 1) ^ l)) : Prop :=
  frameMask (F l) l A ((v.val : ℕ) : ZMod (F l))

open Classical in
/-- The hierarchy with the fields `F`. -/
noncomputable def seqStage (l : ℕ) :
    Matrix (Fin (B.size l)) (Fin (B.size l)) ℝ :=
  hierarchy HP.toHierarchyParams (radixCopyEquiv B.n HP.m) (seqMask B F) (seqMask B F) B.matrix l

open Classical in
/-- The projections of the hierarchy with the fields `F`. -/
noncomputable def seqProj (l : ℕ) :
    Matrix (Fin (B.size (l + 1))) (Fin (B.size l)) ℝ :=
  hierarchyProj HP.toHierarchyParams (radixCopyEquiv B.n HP.m) (seqMask B F) (seqMask B F)
    B.matrix l

open Classical in
/-- The corrections of the hierarchy with the fields `F`. -/
noncomputable def seqCorr (l : ℕ) :
    Matrix (Fin (B.size l)) (Fin (B.size l)) ℝ :=
  hierarchyCorrection HP.toHierarchyParams (radixCopyEquiv B.n HP.m) (seqMask B F) (seqMask B F)
    B.matrix l

/-- The rewards of the hierarchy with the fields `F`. -/
noncomputable def seqReward (e : Fin (B.size 0) → ℝ) (l : ℕ) :
    Fin (B.size l) → ℝ :=
  rewardTransport (V := fun l => Fin (B.size l)) (seqProj B F) (seqCorr B F) l *ᵥ e

end Sequence

section Agree

variable {B : HierarchyBase HP} {F : ℕ → ℕ} [hF : ∀ l, Fact (F l).Prime] {P : ℕ}
  [Fact P.Prime]

/-- The stages depend on the fields of the earlier stages only. -/
theorem seqStage_eq {l : ℕ} (h : ∀ l' < l, F l' = P) : seqStage B F l = B.exact P l := by
  classical
  induction l with
  | zero => rw [seqStage, hierarchy_zero, HierarchyBase.exact, hierarchy_zero]
  | succ l ih =>
    have hl := h l (Nat.lt_succ_self l)
    have ih' := ih fun l' hl' => h l' (Nat.lt_succ_of_lt hl')
    have key : ∀ (Q : ℕ) [Fact Q.Prime], Q = P → ∀ C,
        HP.next (fun (A : FrameChannel Q 4 1) (v : Fin (B.n * (HP.m + 1) ^ l)) =>
          frameMask Q l A ((v.val : ℕ) : ZMod Q))
          (fun (A : FrameChannel Q 4 1) (v : Fin (B.n * (HP.m + 1) ^ l)) =>
            frameMask Q l A ((v.val : ℕ) : ZMod Q)) ((16 : ℝ)⁻¹ ^ l) C =
        HP.next (fun (A : FrameChannel P 4 1) (v : Fin (B.n * (HP.m + 1) ^ l)) =>
          frameMask P l A ((v.val : ℕ) : ZMod P))
          (fun (A : FrameChannel P 4 1) (v : Fin (B.n * (HP.m + 1) ^ l)) =>
            frameMask P l A ((v.val : ℕ) : ZMod P)) ((16 : ℝ)⁻¹ ^ l) C := by
      rintro Q _ rfl C
      rfl
    rw [seqStage, hierarchy_succ, HierarchyBase.exact, hierarchy_succ]
    have hk := key (F l) hl (seqStage B F l)
    rw [ih'] at hk
    congr 1
    refine Eq.trans ?_ hk
    rw [← ih']
    rfl

open Classical in
/-- The weights at a stage whose field is `P`. -/
theorem seq_weight_eq {l : ℕ} (h : ∀ l' ≤ l, F l' = P) (j : Fin (HP.m + 1))
    (v : Fin (B.n * (HP.m + 1) ^ l)) :
    HP.weight (seqMask B F l) (seqMask B F l) ((16 : ℝ)⁻¹ ^ l) (seqStage B F l) j v =
      HP.weight (fun (A : FrameChannel P 4 1) (v : Fin (B.n * (HP.m + 1) ^ l)) =>
        frameMask P l A ((v.val : ℕ) : ZMod P))
        (fun (A : FrameChannel P 4 1) (v : Fin (B.n * (HP.m + 1) ^ l)) =>
          frameMask P l A ((v.val : ℕ) : ZMod P)) ((16 : ℝ)⁻¹ ^ l) (B.exact P l) j v := by
  have key : ∀ (Q : ℕ) [Fact Q.Prime], Q = P → ∀ C,
      HP.weight (fun (A : FrameChannel Q 4 1) (v : Fin (B.n * (HP.m + 1) ^ l)) =>
        frameMask Q l A ((v.val : ℕ) : ZMod Q))
        (fun (A : FrameChannel Q 4 1) (v : Fin (B.n * (HP.m + 1) ^ l)) =>
          frameMask Q l A ((v.val : ℕ) : ZMod Q)) ((16 : ℝ)⁻¹ ^ l) C j v =
      HP.weight (fun (A : FrameChannel P 4 1) (v : Fin (B.n * (HP.m + 1) ^ l)) =>
        frameMask P l A ((v.val : ℕ) : ZMod P))
        (fun (A : FrameChannel P 4 1) (v : Fin (B.n * (HP.m + 1) ^ l)) =>
          frameMask P l A ((v.val : ℕ) : ZMod P)) ((16 : ℝ)⁻¹ ^ l) C j v := by
    rintro Q _ rfl C
    rfl
  rw [seqStage_eq fun l' hl' => h l' hl'.le]
  exact key (F l) (h l le_rfl) _

open Classical in
/-- The corrections at a stage whose field is `P`. -/
theorem seqCorr_eq {l : ℕ} (h : ∀ l' ≤ l, F l' = P) : seqCorr B F l =
    HP.correction (fun (A : FrameChannel P 4 1) (v : Fin (B.n * (HP.m + 1) ^ l)) =>
      frameMask P l A ((v.val : ℕ) : ZMod P))
      (fun (A : FrameChannel P 4 1) (v : Fin (B.n * (HP.m + 1) ^ l)) =>
        frameMask P l A ((v.val : ℕ) : ZMod P)) ((16 : ℝ)⁻¹ ^ l) (B.exact P l) := by
  have key : ∀ (Q : ℕ) [Fact Q.Prime], Q = P → ∀ C,
      HP.correction (fun (A : FrameChannel Q 4 1) (v : Fin (B.n * (HP.m + 1) ^ l)) =>
        frameMask Q l A ((v.val : ℕ) : ZMod Q))
        (fun (A : FrameChannel Q 4 1) (v : Fin (B.n * (HP.m + 1) ^ l)) =>
          frameMask Q l A ((v.val : ℕ) : ZMod Q)) ((16 : ℝ)⁻¹ ^ l) C =
      HP.correction (fun (A : FrameChannel P 4 1) (v : Fin (B.n * (HP.m + 1) ^ l)) =>
        frameMask P l A ((v.val : ℕ) : ZMod P))
        (fun (A : FrameChannel P 4 1) (v : Fin (B.n * (HP.m + 1) ^ l)) =>
          frameMask P l A ((v.val : ℕ) : ZMod P)) ((16 : ℝ)⁻¹ ^ l) C := by
    rintro Q _ rfl C
    rfl
  have hc : seqCorr B F l = HP.correction (seqMask B F l) (seqMask B F l) ((16 : ℝ)⁻¹ ^ l)
      (seqStage B F l) := hierarchyCorrection_eq _ _ _ _ _ _
  rw [hc, seqStage_eq fun l' hl' => h l' hl'.le]
  exact key (F l) (h l le_rfl) _

/-- The parent of a vertex of a stage. -/
theorem parent_embed {l : ℕ} (h : B.size (l + 1) ≤ P) (h' : B.size l ≤ P)
    (c : Fin (B.size (l + 1))) : HierarchyBase.parent HP (B.embed P (l + 1) h c) =
      B.embed P l h' (ofLex (radixCopyEquiv B.n HP.m l c)).1 := by
  have hv := radixCopyEquiv_val B.n HP.m l c
  have hd := (ofLex (radixCopyEquiv B.n HP.m l c)).2.isLt
  unfold HierarchyBase.parent
  rw [HierarchyBase.embed_val]
  change _ = (((ofLex (radixCopyEquiv B.n HP.m l c)).1.val : ℕ) : ZMod P)
  congr 1
  rw [hv, Nat.add_mul_div_left _ _ (Nat.succ_pos _), Nat.div_eq_of_lt hd, zero_add]

/-- The symbol of a vertex of a stage. -/
theorem symbol_embed {l : ℕ} (h : B.size (l + 1) ≤ P) (c : Fin (B.size (l + 1))) :
    HierarchyBase.symbol HP (B.embed P (l + 1) h c) =
      (ofLex (radixCopyEquiv B.n HP.m l c)).2 := by
  have hv := radixCopyEquiv_val B.n HP.m l c
  have hd := (ofLex (radixCopyEquiv B.n HP.m l c)).2.isLt
  refine Fin.ext ?_
  simp only [HierarchyBase.symbol]
  rw [HierarchyBase.embed_val, hv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd]

/-- The corrections of a stage, by those on its vertices. -/
theorem corrE_eq_extend {l : ℕ} (h' : B.size l ≤ P) (h : ∀ l' ≤ l, F l' = P) :
    B.corrE P l HP.k = extendZero (B.embed P l h') (seqCorr B F l) := by
  classical
  rw [seqCorr_eq h, HierarchyBase.corrE, correctionIter_last, HierarchyBase.stage_eq h',
    HP.correction_extendZero _ _ _ _ HierarchyBase.K_pos, rate_eq_source_grid]
  rfl

/-- **The rewards of the stages that fit** are those of the hierarchy, extended by zero. -/
theorem rewardVec_eq_extend (e : Fin (B.size 0) → ℝ) (h0 : B.size 0 ≤ P) {l : ℕ}
    (hl : B.size l ≤ P) (h : ∀ l' < l, F l' = P) :
    rewardVec B (extendVec (B.embed P 0 h0) e) l =
      extendVec (B.embed P l hl) (seqReward B F e l) := by
  classical
  induction l with
  | zero =>
    have h1 : seqReward B F e 0 = e := by
      rw [seqReward, rewardTransport]
      exact one_mulVec e
    rw [h1]
    rfl
  | succ l ih =>
    have hl' : B.size l ≤ P := le_trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ l))) hl
    have ih' := ih hl' fun l' hl'' => h l' (by omega)
    have hF : ∀ l' ≤ l, F l' = P := fun l' hl'' => h l' (by omega)
    have hE := corrE_eq_extend (F := F) hl' hF
    funext x
    rw [rewardVec, ih', hE]
    by_cases hx : ∃ a, B.embed P (l + 1) hl a = x
    · obtain ⟨a, rfl⟩ := hx
      let c : Fin (B.size l) := (ofLex (radixCopyEquiv B.n HP.m l a)).1
      have hc : HierarchyBase.parent HP (B.embed P (l + 1) hl a) = B.embed P l hl' c :=
        parent_embed hl hl' a
      rw [extendVec_apply, hc, symbol_embed hl, extendVec_apply]
      have hsum : ∑ z, extendZero (B.embed P l hl') (seqCorr B F l) (B.embed P l hl' c) z *
            extendVec (B.embed P l hl') (seqReward B F e l) z =
          (seqCorr B F l *ᵥ seqReward B F e l) c := by
        rw [sum_eq_sum_image (e := B.embed P l hl') _ fun z hz => by
          rw [extendVec_of_not _ hz, mul_zero]]
        simp only [extendZero_apply, extendVec_apply]
        rfl
      rw [hsum]
      have hstep : seqReward B F e (l + 1) =
          seqProj B F l *ᵥ (seqReward B F e l + seqCorr B F l *ᵥ seqReward B F e l) :=
        rewardTransport_succ_mulVec (V := fun l => Fin (B.size l)) (P := seqProj B F)
          (E := seqCorr B F) e l
      have hproj : (seqProj B F l *ᵥ (seqReward B F e l + seqCorr B F l *ᵥ seqReward B F e l)) a =
          HP.weight (seqMask B F l) (seqMask B F l) ((16 : ℝ)⁻¹ ^ l) (seqStage B F l)
            (ofLex (radixCopyEquiv B.n HP.m l a)).2 (ofLex (radixCopyEquiv B.n HP.m l a)).1 *
          (seqReward B F e l + seqCorr B F l *ᵥ seqReward B F e l)
            (ofLex (radixCopyEquiv B.n HP.m l a)).1 := hierarchyProj_mulVec _ _ _ _ _ _ _ _
      rw [hstep, hproj, seq_weight_eq hF]
      refine congrArg₂ (· * ·) ?_ rfl
      have hp : HP.pilot (frameMask P l) (frameMask P l) (rate l) (B.stage P l)
          (B.embed P l hl' c) = HP.pilot
            (fun (A : FrameChannel P 4 1) (v : Fin (B.size l)) =>
              frameMask P l A ((v.val : ℕ) : ZMod P))
            (fun (A : FrameChannel P 4 1) (v : Fin (B.size l)) =>
              frameMask P l A ((v.val : ℕ) : ZMod P)) ((16 : ℝ)⁻¹ ^ l) (B.exact P l) c := by
        rw [HierarchyBase.stage_eq hl', HP.pilot_extendZero _ _ _ _ HierarchyBase.K_pos,
          rate_eq_source_grid]
        rfl
      let j := (ofLex (radixCopyEquiv B.n HP.m l a)).2
      have hw : HP.weight (fun (A : FrameChannel P 4 1) (v : Fin (B.size l)) =>
          frameMask P l A ((v.val : ℕ) : ZMod P))
          (fun (A : FrameChannel P 4 1) (v : Fin (B.size l)) =>
            frameMask P l A ((v.val : ℕ) : ZMod P)) ((16 : ℝ)⁻¹ ^ l) (B.exact P l) j c =
          detectorWeight HP.κ (HP.pilot (fun (A : FrameChannel P 4 1) (v : Fin (B.size l)) =>
            frameMask P l A ((v.val : ℕ) : ZMod P))
            (fun (A : FrameChannel P 4 1) (v : Fin (B.size l)) =>
              frameMask P l A ((v.val : ℕ) : ZMod P)) ((16 : ℝ)⁻¹ ^ l) (B.exact P l)) j c := by
        rw [weight_eq]
      refine Eq.trans ?_ hw.symm
      rw [detectorWeight, detectorWeight, detMax_last, HierarchyBase.pilotVec, hp]
    · have hx' : ¬∃ a, B.embed P l hl' a = HierarchyBase.parent HP x := by
        rw [B.exists_embed_iff hl']
        rw [B.exists_embed_iff hl, not_lt] at hx
        have hp : (HierarchyBase.parent HP x).val = x.val / (HP.m + 1) := by
          unfold HierarchyBase.parent
          exact ZMod.val_natCast_of_lt ((Nat.div_le_self _ _).trans_lt (ZMod.val_lt x))
        rw [not_lt, hp, Nat.le_div_iff_mul_le (Nat.succ_pos _)]
        refine le_trans (le_of_eq ?_) hx
        simp only [HierarchyBase.size, pow_succ, Nat.succ_eq_add_one]
        ring
      rw [extendVec_of_not _ hx, extendVec_of_not _ hx', sum_eq_zero fun z _ => by
        rw [extendZero_of_not_left _ _ hx', zero_mul]]
      simp

end Agree

/-! ### The bounds -/

/-- The fields of the stages: `P` up to a stage, and larger fields beyond. -/
noncomputable def seqField (B : HierarchyBase HP) (P L l : ℕ) : ℕ :=
  if l ≤ L then P else (Nat.exists_infinite_primes (max (2 ^ l) (B.size l) + 1)).choose

theorem seqField_prime (B : HierarchyBase HP) (P L : ℕ) [hP : Fact P.Prime] (l : ℕ) :
    Fact (seqField B P L l).Prime := by
  unfold seqField
  split_ifs
  · exact hP
  · exact ⟨(Nat.exists_infinite_primes _).choose_spec.2⟩

open Classical in
/-- The channels of all stages. -/
theorem seq_channels {B : HierarchyBase HP} {P L : ℕ} {Hz : Horizon P}
    (hL : B.Fits Hz L) [∀ l, Fact (seqField B P L l).Prime] (l : ℕ) :
    RetentionChannels (seqMask B (seqField B P L) l) (seqMask B (seqField B P L) l)
      ((16 : ℝ)⁻¹ ^ l) (((side (seqField B P L l) l : ℕ) / (seqField B P L l) : ℝ) ^ 4)
      1 16 32 8 := by
  have hfit : 2 ^ l ≤ seqField B P L l ∧ B.size l ≤ seqField B P L l := by
    unfold seqField
    split_ifs with h
    · have h' := hL.mono h
      exact ⟨(Nat.pow_le_pow_right (by norm_num) h'.le_exponent).trans Hz.side_admissible,
        h'.size_le⟩
    · have hc := (Nat.exists_infinite_primes (max (2 ^ l) (B.size l) + 1)).choose_spec.1
      exact ⟨by omega, by omega⟩
  let Hz' : Horizon (seqField B P L l) := ⟨l, 0, hfit.1,
    (Fact.out : (seqField B P L l).Prime).pos⟩
  have h := retentionChannels_comp (HierarchyBase.frameChannels (P := seqField B P L l)
    (Hz := Hz') (l := l) le_rfl) (B.embed (seqField B P L l) l hfit.2)
  rw [rate_eq_source_grid] at h
  exact h

section Final

variable {B : HierarchyBase HP} {P L : ℕ} [Fact P.Prime] {Hz : Horizon P}

/-- **The rewards are in the unit interval**, at every stage that fits, if `e` is nonnegative and
the solution `p` of `(1 - S) p = e` is in the unit interval. -/
theorem rewardVec_mem_Icc (hL : B.Fits Hz L) (h0 : B.size 0 ≤ P) {p e : Fin (B.size 0) → ℝ}
    (hp : (1 - B.matrix) *ᵥ p = e) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (he : 0 ≤ e) (x : ZMod P) :
    rewardVec B (extendVec (B.embed P 0 h0) e) L x ∈ Set.Icc 0 1 := by
  classical
  have := fun l => seqField_prime B P L l
  rw [rewardVec_eq_extend (F := seqField B P L) e h0 hL.size_le fun l' hl' => by
    rw [seqField, ite_eq_left hl'.le]]
  by_cases hx : ∃ a, B.embed P L hL.size_le a = x
  · obtain ⟨a, rfl⟩ := hx
    rw [extendVec_apply]
    exact hierarchyReward_mem_Icc (P := HP.toHierarchyParams) (e := radixCopyEquiv B.n HP.m)
      (X := seqMask B (seqField B P L)) (Y := seqMask B (seqField B P L)) (S := B.matrix)
      (fun l a b => radixCopyEquiv_lt B.n HP.m l) (by norm_num) (seq_channels hL) (by norm_num)
      B.upper B.nonneg B.row hp hp0 hp1 he L a
  · rw [extendVec_of_not _ hx]
    exact ⟨le_rfl, zero_le_one⟩

variable (B) in
/-- The primary copy of a vertex. -/
noncomputable def primary (x : Fin (B.size 0)) (l : ℕ) : Fin (B.size l) :=
  primaryCopy HP.toHierarchyParams (V := fun l => Fin (B.n * (HP.m + 1) ^ l))
    (radixCopyEquiv B.n HP.m) x l

/-- **The rewards approach the solution** along primary copies. -/
theorem sub_rewardVec_mem_Icc (hL : B.Fits Hz L) (h0 : B.size 0 ≤ P) {p e : Fin (B.size 0) → ℝ}
    (hp : (1 - B.matrix) *ᵥ p = e) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : Fin (B.size 0)) :
    p x - rewardVec B (extendVec (B.embed P 0 h0) e) L (B.embed P L hL.size_le
      (primary B x L)) ∈ Set.Icc 0 (B.n * ((2 : ℝ) ^ 3)⁻¹ ^ L) := by
  classical
  have := fun l => seqField_prime B P L l
  rw [rewardVec_eq_extend (F := seqField B P L) e h0 hL.size_le fun l' hl' => by
    rw [seqField, ite_eq_left hl'.le], extendVec_apply]
  have h := sub_hierarchyReward_le (P := HP.toHierarchyParams) (e := radixCopyEquiv B.n HP.m)
    (X := seqMask B (seqField B P L)) (Y := seqMask B (seqField B P L)) (S := B.matrix) (c := 3)
    (fun l a b => radixCopyEquiv_lt B.n HP.m l) (by norm_num) (seq_channels hL) (by norm_num)
    B.upper B.nonneg B.row hp hp0 hp1 x L
  rw [Fintype.card_fin] at h
  have hn : ((B.n * (HP.m + 1) ^ 0 : ℕ) : ℝ) = B.n := by rw [pow_zero, mul_one]
  rw [hn] at h
  exact ⟨h.1, h.2⟩

end Final

end Matrix.HierarchyParams.H4RankEnvironment
