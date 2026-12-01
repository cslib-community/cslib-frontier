/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Extend
public import CslibFrontier.Computability.LogSpaceDerandomization.HierarchyRankEnvironment
public import CslibFrontier.Computability.LogSpaceDerandomization.DetectedHierarchy
import CslibFrontier.Computability.LogSpaceDerandomization.NormalizedAtomRows.Output

/-!
# The exact hierarchy over a prime field

The stages of the correction-and-copy hierarchy, with their vertices in an initial segment of the
prime field of the environments. The matrix of stage `l` is zero outside the segment. Its detectors
use one frame of the environment, without roles or suffixes.

## Main definitions

* `HierarchyBase`: the number of vertices and the matrix of the first stage.
* `HierarchyBase.stage`: the matrix of a stage.
* `HierarchyBase.resid`, `HierarchyBase.pilotVec`: its residual and the maxima of its detectors.

## Main results

* `HierarchyBase.exact_channels`: the channels of a stage.
* `HierarchyBase.stage_bounds`: the entries and the rows of a stage.
* `HierarchyBase.stage_succ`: the next stage, by the last digits of the vertices.

## References

* [OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*][OpenAI2026LogSpace],
  Sections 4.4–4.5 (preprint, not peer reviewed), for the stages and their copies.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment

open Finset Cslib Cslib.Probability Matrix.FourthRootHierarchyParams.NormalizedRow
open scoped BigOperators

/-- Retention channels on fewer vertices. -/
theorem retentionChannels_comp {V W ι κ : Type*} [Fintype ι] [Fintype κ] {X : ι → V → Prop}
    {Y : κ → V → Prop} [∀ s v, Decidable (X s v)] [∀ t v, Decidable (Y t v)]
    {f π cπ Cπ Cpair Cvar : ℝ} (h : RetentionChannels X Y f π cπ Cπ Cpair Cvar) (e : W ↪ V) :
    RetentionChannels (fun s w => X s (e w)) (fun t w => Y t (e w)) f π cπ Cπ Cpair Cvar where
  dens_X w := h.dens_X (e w)
  dens_Y w := h.dens_Y (e w)
  lower := h.lower
  upper := h.upper
  pair w y hwy := h.pair _ _ fun he => hwy (e.injective he)
  tail A hA := by
    classical
    have ht := h.tail (A.map e) (hA.map)
    simpa only [card_map, filter_map, Function.comp_def] using ht

/-- The mask of exponent `k` of one frame. -/
@[expose] def frameMask (P k : ℕ) [NeZero P] (A : FrameChannel P 4 1) (v : ZMod P) : Prop :=
  frameRetains P 4 (side P k) A v

variable {P : ℕ} [Fact P.Prime]

/-- The first stage of a hierarchy: a substochastic matrix that is strictly upper triangular. -/
structure HierarchyBase (HP : FourthRootHierarchyParams 16 1 16 32 8) where
  /-- The number of vertices. -/
  n : ℕ
  /-- The matrix. -/
  matrix : Matrix (Fin (n * (HP.m + 1) ^ 0)) (Fin (n * (HP.m + 1) ^ 0)) ℝ
  upper : matrix.IsStrictUpperTriangular
  nonneg : ∀ x y, 0 ≤ matrix x y
  row : matrix *ᵥ 1 ≤ 1

namespace HierarchyBase

variable {HP : FourthRootHierarchyParams 16 1 16 32 8} (B : HierarchyBase HP)

/-- The number of vertices of a stage. -/
@[expose] def size (l : ℕ) : ℕ := B.n * (HP.m + 1) ^ l

variable (P) in
/-- The embedding of the vertices of a stage. -/
@[expose] def embed (l : ℕ) (h : B.size l ≤ P) : Fin (B.size l) ↪ ZMod P where
  toFun v := (v.val : ZMod P)
  inj' a b hab := by
    have ha : a.val < P := a.isLt.trans_le h
    have hb : b.val < P := b.isLt.trans_le h
    have := congrArg ZMod.val hab
    rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at this
    exact Fin.ext this

theorem embed_val {l : ℕ} (h : B.size l ≤ P) (v : Fin (B.size l)) :
    (B.embed P l h v).val = v.val := ZMod.val_natCast_of_lt (v.isLt.trans_le h)

theorem exists_embed_iff {l : ℕ} (h : B.size l ≤ P) (x : ZMod P) :
    (∃ v, B.embed P l h v = x) ↔ x.val < B.size l := by
  constructor
  · rintro ⟨v, rfl⟩
    rw [embed_val]
    exact v.isLt
  · intro hx
    exact ⟨⟨x.val, hx⟩, ZMod.natCast_zmod_val x⟩

open Classical in
variable (P) in
/-- The hierarchy on the vertices of the stages. -/
@[expose] noncomputable def exact (l : ℕ) : Matrix (Fin (B.size l)) (Fin (B.size l)) ℝ :=
  hierarchy HP.toHierarchyParams (radixCopyEquiv B.n HP.m)
    (fun l (A : FrameChannel P 4 1) (v : Fin (B.n * (HP.m + 1) ^ l)) =>
      frameMask P l A ((v.val : ℕ) : ZMod P))
    (fun l (A : FrameChannel P 4 1) (v : Fin (B.n * (HP.m + 1) ^ l)) =>
      frameMask P l A ((v.val : ℕ) : ZMod P)) B.matrix l

variable (P) in
/-- The matrix of a stage, extended by zero. -/
@[expose] noncomputable def stage (l : ℕ) : Matrix (ZMod P) (ZMod P) ℝ :=
  if h : B.size l ≤ P then extendZero (B.embed P l h) (B.exact P l) else 0

open Classical in
variable (P) in
/-- The residual of a stage. -/
@[expose] noncomputable def resid (l : ℕ) : Matrix (ZMod P) (ZMod P) ℝ :=
  HP.residual (frameMask P l) (frameMask P l) (rate l) (B.stage P l)

open Classical in
variable (P) in
/-- The maximum of the detectors of a stage. -/
@[expose] noncomputable def pilotVec (l : ℕ) : ZMod P → ℝ :=
  HP.pilot (frameMask P l) (frameMask P l) (rate l) (B.stage P l)

/-- The stages up to `l` fit into the field, and their masks are not degenerate. -/
structure Fits (Hz : Horizon P) (l : ℕ) : Prop where
  size_le : B.size l ≤ P
  le_exponent : l ≤ Hz.maxExponent

variable {B}

omit [Fact P.Prime] in
theorem Fits.mono {Hz : Horizon P} {l l' : ℕ} (h : B.Fits Hz l) (hl : l' ≤ l) : B.Fits Hz l' where
  size_le := (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) hl)).trans h.size_le
  le_exponent := hl.trans h.le_exponent

open Classical in
/-- One frame, as a pair of channels. -/
theorem frameChannels {Hz : Horizon P} {l : ℕ} (hl : l ≤ Hz.maxExponent) :
    RetentionChannels (frameMask P l) (frameMask P l) (rate l) (((side P l : ℕ) / P : ℝ) ^ 4)
      1 16 32 8 := by
  have hr := retention (P := P) (D := 1) one_ne_zero [] Hz hl
  convert hr <;> exact Iff.rfl

open Classical in
/-- The channels of a stage, on its vertices. -/
theorem exact_channels {Hz : Horizon P} {l : ℕ} (h : B.Fits Hz l) :
    RetentionChannels
      (fun (A : FrameChannel P 4 1) (v : Fin (B.size l)) => frameMask P l A ((v.val : ℕ) : ZMod P))
      (fun (A : FrameChannel P 4 1) (v : Fin (B.size l)) => frameMask P l A ((v.val : ℕ) : ZMod P))
      ((16 : ℝ)⁻¹ ^ l) (((side P l : ℕ) / P : ℝ) ^ 4) 1 16 32 8 := by
  have hc := retentionChannels_comp (frameChannels (P := P) (Hz := Hz) h.le_exponent)
    (B.embed P l h.size_le)
  rw [rate_eq_source_grid] at hc
  exact hc

open Classical in
/-- The rows and the entries of the hierarchy. -/
private theorem exact_bounds {Hz : Horizon P} {l : ℕ} (h : B.Fits Hz l) :
    (∀ x y, 0 ≤ B.exact P l x y) ∧ B.exact P l *ᵥ 1 ≤ 1 ∧ ∀ x y, B.exact P l x y ≤ rate l := by
  have hinv := hierarchy_invariant (P := HP.toHierarchyParams) (e := radixCopyEquiv B.n HP.m)
    (X := fun l (A : FrameChannel P 4 1) (v : Fin (B.n * (HP.m + 1) ^ l)) =>
      frameMask P l A ((v.val : ℕ) : ZMod P))
    (Y := fun l (A : FrameChannel P 4 1) (v : Fin (B.n * (HP.m + 1) ^ l)) =>
      frameMask P l A ((v.val : ℕ) : ZMod P)) (S := B.matrix)
    (fun l a b => radixCopyEquiv_lt B.n HP.m l) (π := fun l => ((side P l : ℕ) / P : ℝ) ^ 4)
    (by norm_num) (by norm_num) B.upper B.nonneg B.row l fun l' hl' =>
      exact_channels (h.mono hl'.le)
  refine ⟨hinv.2.1, hinv.2.2.1, fun x y => ?_⟩
  rw [rate_eq_source_grid]
  exact hinv.2.2.2 x y

theorem stage_eq {l : ℕ} (h : B.size l ≤ P) :
    B.stage P l = extendZero (B.embed P l h) (B.exact P l) := by rw [stage, dite_eq_left h]

theorem stage_zero_left {l : ℕ} {x : ZMod P} (y : ZMod P) (hx : B.size l ≤ x.val) :
    B.stage P l x y = 0 := by
  unfold stage
  split_ifs with h
  · exact extendZero_of_not_left _ _ fun he =>
      hx.not_gt ((B.exists_embed_iff h x).1 he)
  · rfl

theorem stage_zero_right {l : ℕ} (x : ZMod P) {y : ZMod P} (hy : B.size l ≤ y.val) :
    B.stage P l x y = 0 := by
  unfold stage
  split_ifs with h
  · exact extendZero_of_not_right _ _ fun he =>
      hy.not_gt ((B.exists_embed_iff h y).1 he)
  · rfl

/-- The rows and the entries of a stage. -/
theorem stage_bounds {Hz : Horizon P} {l : ℕ} (h : B.Fits Hz l) :
    (∀ x y, 0 ≤ B.stage P l x y) ∧ B.stage P l *ᵥ 1 ≤ 1 ∧ ∀ x y, B.stage P l x y ≤ rate l := by
  obtain ⟨h0, h1, h2⟩ := exact_bounds h
  have key (p : ℝ → Prop) (hp0 : p 0) (hp : ∀ x y, p (B.exact P l x y)) (x y : ZMod P) :
      p (B.stage P l x y) := by
    by_cases hx : x.val < B.size l
    · by_cases hy : y.val < B.size l
      · obtain ⟨a, rfl⟩ := (B.exists_embed_iff h.size_le x).2 hx
        obtain ⟨b, rfl⟩ := (B.exists_embed_iff h.size_le y).2 hy
        rw [stage_eq h.size_le, extendZero_apply]
        exact hp a b
      · rw [stage_zero_right x (not_lt.1 hy)]
        exact hp0
    · rw [stage_zero_left y (not_lt.1 hx)]
      exact hp0
  refine ⟨key (0 ≤ ·) le_rfl h0, fun x => ?_, key (· ≤ rate l) (rate_pos l).le h2⟩
  by_cases hx : ∃ a, B.embed P l h.size_le a = x
  · obtain ⟨a, rfl⟩ := hx
    have := h1 a
    simp only [mulVec, dotProduct, Pi.one_apply, mul_one] at this ⊢
    rwa [← Fintype.sum_of_injective (B.embed P l h.size_le) (B.embed P l h.size_le).injective
      (B.exact P l a) _ (fun y hy => by rw [stage_eq h.size_le, extendZero_of_not_right _ _ hy])
      fun b => by rw [stage_eq h.size_le, extendZero_apply]]
  · simp only [mulVec, dotProduct, Pi.one_apply, mul_one]
    rw [sum_eq_zero fun y _ => by rw [stage_eq h.size_le, extendZero_of_not_left _ _ hx]]
    exact zero_le_one

/-! ### The next stage -/

variable (HP) in
/-- The parent of a vertex of the next stage. -/
@[expose] def parent (x : ZMod P) : ZMod P := ((x.val / (HP.m + 1) : ℕ) : ZMod P)

variable (HP) in
/-- The symbol of a vertex of the next stage. -/
@[expose] def symbol (x : ZMod P) : Fin (HP.m + 1) :=
  ⟨x.val % (HP.m + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩

/-- The parent of a vertex of the next stage, in the field. -/
theorem parent_embed {l : ℕ} (h : B.size (l + 1) ≤ P) (h' : B.size l ≤ P)
    (c : Fin (B.size (l + 1))) : parent HP (B.embed P (l + 1) h c) =
      B.embed P l h' (ofLex (radixCopyEquiv B.n HP.m l c)).1 := by
  have hv := radixCopyEquiv_val B.n HP.m l c
  have hd := (ofLex (radixCopyEquiv B.n HP.m l c)).2.isLt
  unfold parent
  rw [embed_val]
  change _ = (((ofLex (radixCopyEquiv B.n HP.m l c)).1.val : ℕ) : ZMod P)
  congr 1
  rw [hv, Nat.add_mul_div_left _ _ (Nat.succ_pos _), Nat.div_eq_of_lt hd, zero_add]

/-- The symbol of a vertex of the next stage, in the field. -/
theorem symbol_embed {l : ℕ} (h : B.size (l + 1) ≤ P) (c : Fin (B.size (l + 1))) :
    symbol HP (B.embed P (l + 1) h c) = (ofLex (radixCopyEquiv B.n HP.m l c)).2 := by
  have hv := radixCopyEquiv_val B.n HP.m l c
  have hd := (ofLex (radixCopyEquiv B.n HP.m l c)).2.isLt
  refine Fin.ext ?_
  simp only [symbol]
  rw [embed_val, hv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd]

open Classical in
/-- The maxima of the detectors at the vertices of a stage. -/
theorem pilotVec_embed {l : ℕ} (h : B.size l ≤ P) (c : Fin (B.size l)) :
    B.pilotVec P l (B.embed P l h c) = HP.pilot
      (fun (A : FrameChannel P 4 1) (v : Fin (B.size l)) => frameMask P l A (v.val : ZMod P))
      (fun (A : FrameChannel P 4 1) (v : Fin (B.size l)) => frameMask P l A (v.val : ZMod P))
      (rate l) (B.exact P l) c := by
  rw [pilotVec, stage_eq h, HP.pilot_extendZero _ _ _ _ (rank_pos HP)]
  rfl

open Classical in
/-- **The next stage**, by the symbols of its vertices. -/
theorem stage_succ {Hz : Horizon P} {l : ℕ} (h : B.Fits Hz (l + 1)) {x y : ZMod P}
    (hx : x.val < B.size (l + 1)) (hy : y.val < B.size (l + 1)) :
    B.stage P (l + 1) x y =
      detectorWeight HP.κ (B.pilotVec P l) (symbol HP x) (parent HP x) *
        B.resid P l (parent HP x) (parent HP y) *
        copyFraction (HP.copyCutoff (rate l)) HP.m (B.resid P l (parent HP x) (parent HP y))
          (symbol HP y) := by
  have h' := h.mono (Nat.le_succ l)
  obtain ⟨a, rfl⟩ := (B.exists_embed_iff h.size_le x).2 hx
  obtain ⟨b, rfl⟩ := (B.exists_embed_iff h.size_le y).2 hy
  rw [stage_eq h.size_le, extendZero_apply, parent_embed h.size_le h'.size_le,
    parent_embed h.size_le h'.size_le, symbol_embed, symbol_embed]
  have hres (c d : Fin (B.size l)) : B.resid P l (B.embed P l h'.size_le c)
      (B.embed P l h'.size_le d) = HP.residual
        (fun (A : FrameChannel P 4 1) (v : Fin (B.size l)) => frameMask P l A (v.val : ZMod P))
        (fun (A : FrameChannel P 4 1) (v : Fin (B.size l)) => frameMask P l A (v.val : ZMod P))
        (rate l) (B.exact P l) c d := by
    rw [resid, stage_eq h'.size_le, HP.residual_extendZero _ _ _ _ (rank_pos HP), extendZero_apply]
    rfl
  rw [hres (ofLex (radixCopyEquiv B.n HP.m l a)).1 (ofLex (radixCopyEquiv B.n HP.m l b)).1,
    detectorWeight,
    pilotVec_embed h'.size_le (ofLex (radixCopyEquiv B.n HP.m l a)).1, exact, hierarchy_succ]
  change HP.next _ _ _ _ (radixCopyEquiv B.n HP.m l a) (radixCopyEquiv B.n HP.m l b) = _
  rw [next_eq]
  change HP.weight _ _ _ _ _ _ * HP.residual _ _ _ _ _ _ * copyFraction _ _ _ _ = _
  rw [weight_eq, ← rate_eq_source_grid]
  rfl

end HierarchyBase

end Matrix.HierarchyParams.H4RankEnvironment
