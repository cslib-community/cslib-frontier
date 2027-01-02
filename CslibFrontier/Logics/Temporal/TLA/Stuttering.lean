/-
Copyright (c) 2027 Evelyn Mitchell, Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Evelyn Mitchell, Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Temporal.TLA.Basic
public import Mathlib.Order.Monotone.Basic

import Mathlib.Data.Nat.Find

/-!
# Stuttering equivalence and stuttering invariance for TLA

Formalizes stuttering equivalence of infinite state sequences (`StutterEquiv`), Lamport's
stutter-free reduction `#σ` (`stutterFree`, Lamport 1994, §8.2 eq. (48)), and stuttering
invariance (`StutterInvariant`) for Simple TLA formulas (`IsSimpleTLA`, Lamport 1994, Fig. 4,
§5.1, §8.2).

## Main definitions

* `Cslib.Logic.TLA.StutterEquiv`: symmetric block-matching stuttering equivalence between infinite
  behaviors over any state type `σ`.
* `Cslib.Logic.TLA.stutterFree`: Lamport's `#σ` stutter-free reduction removing finite consecutive
  stuttering runs while keeping an infinite constant tail.
* `Cslib.Logic.TLA.StutterInvariant`: invariance of a temporal formula under `StutterEquiv`.
* `Cslib.Logic.TLA.IsSimpleTLA`: inductive semantic characterization of Simple TLA formulas built
  from state predicates, `□[A]_f`, negation, conjunction, and `□` (Lamport 1994, Fig. 4).

## Main results

* `Cslib.Logic.TLA.stutterEquiv_iff_stutterFree_eq`: equivalence between block-matching
  `StutterEquiv` and equality of Lamport's stutter-free reductions `stutterFree`.
* `Cslib.Logic.TLA.stutterEquiv_equivalence`: `StutterEquiv` is an equivalence relation.
* `Cslib.Logic.TLA.stutterInvariant_alwaysStep`, `Cslib.Logic.TLA.stutterInvariant_weakFair`,
  `Cslib.Logic.TLA.stutterInvariant_strongFair`: stuttering invariance of `□[A]_f`, `WF_f(A)`, and
  `SF_f(A)`.
* `Cslib.Logic.TLA.IsSimpleTLA.stutterInvariant`: every Simple TLA formula is invariant under
  stuttering (Lamport 1994, §5.1, §8.2).

## References

* L. Lamport, *The Temporal Logic of Actions*, ACM TOPLAS 16(3):872–923, 1994 (`Lamport1994`).
-/

public section

namespace Cslib.Logic.TLA

universe u v

/-! ### Block-matching stuttering equivalence -/

/-- Symmetric block-matching stuttering equivalence between infinite behaviors `w₁` and `w₂`. -/
@[expose] def StutterEquiv {σ : Type u} (w₁ w₂ : ωSequence σ) : Prop :=
  ∃ g₁ g₂ : ℕ → ℕ, StrictMono g₁ ∧ StrictMono g₂ ∧ g₁ 0 = 0 ∧ g₂ 0 = 0 ∧
    ∀ m k₁ k₂, g₁ m ≤ k₁ → k₁ < g₁ (m + 1) → g₂ m ≤ k₂ → k₂ < g₂ (m + 1) → w₁ k₁ = w₂ k₂

private theorem strictMono_block_of_zero {g : ℕ → ℕ} (hg : StrictMono g) (hg0 : g 0 = 0)
    (k : ℕ) : ∃ m : ℕ, g m ≤ k ∧ k < g (m + 1) := by
  classical
  have hge : ∀ m, m ≤ g m := fun m => Nat.rec (Nat.zero_le _)
    (fun m ih => by have := hg (Nat.lt_succ_self m); omega) m
  have hex : ∃ m, k < g (m + 1) := ⟨k, lt_of_lt_of_le (Nat.lt_succ_self k) (hge (k + 1))⟩
  have hm : k < g (Nat.find hex + 1) := Nat.find_spec hex
  cases hm_eq : Nat.find hex with
  | zero =>
    rw [hm_eq] at hm
    exact ⟨0, by omega, hm⟩
  | succ m =>
    rw [hm_eq] at hm
    have hnot : ¬ k < g (m + 1) := Nat.find_min hex (by rw [hm_eq]; exact Nat.lt_succ_self m)
    exact ⟨m + 1, not_lt.mp hnot, hm⟩

/-- Reflexivity of `StutterEquiv`. -/
theorem stutterEquiv_refl {σ : Type u} (w : ωSequence σ) : StutterEquiv w w :=
  ⟨id, id, strictMono_id, strictMono_id, rfl, rfl, fun _ k₁ k₂ h1a h1b h2a h2b =>
    congrArg w (show k₁ = k₂ by simp only [id_eq] at h1a h1b h2a h2b; omega)⟩

/-- Symmetry of `StutterEquiv`. -/
theorem stutterEquiv_symm {σ : Type u} {w₁ w₂ : ωSequence σ} (h : StutterEquiv w₁ w₂) :
    StutterEquiv w₂ w₁ := by
  obtain ⟨g₁, g₂, hg₁, hg₂, hg₁0, hg₂0, hmatch⟩ := h
  exact ⟨g₂, g₁, hg₂, hg₁, hg₂0, hg₁0, fun m k₂ k₁ h2a h2b h1a h1b =>
    (hmatch m k₁ k₂ h1a h1b h2a h2b).symm⟩

/-- Stuttering-equivalent behaviors share the same initial state. -/
theorem StutterEquiv.head_eq {σ : Type u} {w₁ w₂ : ωSequence σ} (h : StutterEquiv w₁ w₂) :
    w₁ 0 = w₂ 0 := by
  obtain ⟨g₁, g₂, hg₁, hg₂, hg₁0, hg₂0, hmatch⟩ := h
  have h1 : 0 < g₁ 1 := by have := hg₁ Nat.zero_lt_one; omega
  have h2 : 0 < g₂ 1 := by have := hg₂ Nat.zero_lt_one; omega
  exact hmatch 0 0 0 (by omega) h1 (by omega) h2

private theorem shift_strictMono {g : ℕ → ℕ} (hg : StrictMono g) {m k : ℕ}
    (hk : k < g (m + 1)) :
    StrictMono fun r => if r = 0 then 0 else g (m + r) - k := by
  intro a b hab
  cases a with
  | zero =>
    have hb : b ≠ 0 := by omega
    simp only [ite_true, hb, ite_false]
    have : g (m + 1) ≤ g (m + b) := hg.monotone (by omega)
    omega
  | succ a =>
    have hb : b ≠ 0 := by omega
    simp only [Nat.succ_ne_zero, ite_false, hb]
    have hlt : g (m + (a + 1)) < g (m + b) := hg (by omega)
    have hle : k < g (m + (a + 1)) := lt_of_lt_of_le hk (hg.monotone (by omega))
    omega

/-- Any suffix of `w₁` matches some suffix of `w₂` under `StutterEquiv`. -/
theorem StutterEquiv.exists_drop {σ : Type u} {w₁ w₂ : ωSequence σ}
    (h : StutterEquiv w₁ w₂) (k₁ : ℕ) :
    ∃ k₂, StutterEquiv (w₁.drop k₁) (w₂.drop k₂) := by
  obtain ⟨g₁, g₂, hg₁, hg₂, hg₁0, hg₂0, hmatch⟩ := h
  obtain ⟨m, hma, hmb⟩ := strictMono_block_of_zero hg₁ hg₁0 k₁
  refine ⟨g₂ m, fun r => if r = 0 then 0 else g₁ (m + r) - k₁,
    fun r => if r = 0 then 0 else g₂ (m + r) - g₂ m,
    shift_strictMono hg₁ hmb, shift_strictMono hg₂ (hg₂ (Nat.lt_succ_self m)), rfl, rfl, ?_⟩
  intro r j₁ j₂ h1a h1b h2a h2b
  simp only [ωSequence.get_drop]
  cases r with
  | zero =>
    simp only [Nat.zero_add, ite_true, one_ne_zero, ite_false] at h1a h1b h2a h2b
    have h2lt : g₂ m < g₂ (m + 1) := hg₂ (Nat.lt_succ_self m)
    exact hmatch m (k₁ + j₁) (g₂ m + j₂) (by omega) (by omega) (by omega) (by omega)
  | succ r =>
    simp only [Nat.succ_ne_zero, ite_false] at h1a h1b h2a h2b
    have hidx : m + (r + 1 + 1) = m + (r + 1) + 1 := by omega
    rw [hidx] at h1b h2b
    have hle1 : k₁ < g₁ (m + (r + 1)) := lt_of_lt_of_le hmb (hg₁.monotone (by omega))
    have hle1' : k₁ < g₁ (m + (r + 1) + 1) := lt_of_lt_of_le hmb (hg₁.monotone (by omega))
    have hle2 : g₂ m ≤ g₂ (m + (r + 1)) := hg₂.monotone (by omega)
    have hle2' : g₂ m ≤ g₂ (m + (r + 1) + 1) := hg₂.monotone (by omega)
    exact hmatch (m + (r + 1)) (k₁ + j₁) (g₂ m + j₂) (by omega) (by omega) (by omega) (by omega)

/-- Applying a state function preserves stuttering equivalence. -/
theorem StutterEquiv.map {σ : Type u} {τ : Type v} (f : σ → τ) {w₁ w₂ : ωSequence σ}
    (h : StutterEquiv w₁ w₂) : StutterEquiv (w₁.map f) (w₂.map f) := by
  obtain ⟨g₁, g₂, hg₁, hg₂, hg₁0, hg₂0, hmatch⟩ := h
  exact ⟨g₁, g₂, hg₁, hg₂, hg₁0, hg₂0, fun m k₁ k₂ h1a h1b h2a h2b =>
    congrArg f (hmatch m k₁ k₂ h1a h1b h2a h2b)⟩

/-! ### Lamport's stutter-free reduction `#σ` and transitivity -/

private noncomputable def nextBlockStart {σ : Type u} (w : ωSequence σ) (k : ℕ) : ℕ := by
  classical
  exact if h : ∃ j, k < j ∧ w j ≠ w k then Nat.find h else k + 1

private theorem lt_nextBlockStart {σ : Type u} (w : ωSequence σ) (k : ℕ) :
    k < nextBlockStart w k := by
  classical
  unfold nextBlockStart
  split_ifs with h
  · exact (Nat.find_spec h).1
  · exact Nat.lt_succ_self k

private theorem eq_of_le_lt_nextBlockStart {σ : Type u} (w : ωSequence σ) {k j : ℕ}
    (hkj : k ≤ j) (hj : j < nextBlockStart w k) : w j = w k := by
  classical
  unfold nextBlockStart at hj
  split_ifs at hj with h
  · by_cases heq : j = k
    · exact congrArg w heq
    · by_contra hne
      exact Nat.find_min h hj ⟨by omega, hne⟩
  · have : j = k := by omega
    exact congrArg w this

private theorem nextBlockStart_spec_of_exists {σ : Type u} (w : ωSequence σ) {k : ℕ}
    (h : ∃ j, k < j ∧ w j ≠ w k) : w (nextBlockStart w k) ≠ w k := by
  classical
  unfold nextBlockStart
  simp only [h, ↓reduceDIte]
  exact (Nat.find_spec h).2

private theorem const_of_not_exists_change {σ : Type u} (w : ωSequence σ) {k : ℕ}
    (h : ¬ ∃ j, k < j ∧ w j ≠ w k) (j : ℕ) (hkj : k ≤ j) : w j = w k := by
  by_cases heq : j = k
  · exact congrArg w heq
  · by_contra hne
    exact h ⟨j, by omega, hne⟩

private noncomputable def blockIdx {σ : Type u} (w : ωSequence σ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => nextBlockStart w (blockIdx w m)

private theorem blockIdx_strictMono {σ : Type u} (w : ωSequence σ) :
    StrictMono (blockIdx w) :=
  strictMono_nat_of_lt_succ fun m => lt_nextBlockStart w (blockIdx w m)

/-- Lamport's stutter-free reduction `#σ` (Lamport 1994, §8.2 eq. (48)): compresses every maximal
finite constant run to a single state, keeping an infinite constant tail constant. -/
noncomputable def stutterFree {σ : Type u} (w : ωSequence σ) : ωSequence σ :=
  ⟨fun m => w (blockIdx w m)⟩

private theorem stutterFree_apply {σ : Type u} (w : ωSequence σ) (m : ℕ) :
    stutterFree w m = w (blockIdx w m) :=
  rfl

/-- Every behavior is stuttering-equivalent to its stutter-free reduction `stutterFree w`. -/
theorem stutterEquiv_stutterFree {σ : Type u} (w : ωSequence σ) :
    StutterEquiv w (stutterFree w) :=
  ⟨blockIdx w, id, blockIdx_strictMono w, strictMono_id, rfl, rfl,
    fun m k₁ k₂ h1a h1b h2a h2b => by
      have hk2 : k₂ = m := by simp only [id_eq] at h2a h2b; omega
      subst hk2
      exact eq_of_le_lt_nextBlockStart w h1a h1b⟩

private theorem nextBlockStart_of_expansion {σ : Type u} {w u : ωSequence σ} {g : ℕ → ℕ}
    (hg : StrictMono g) (hg0 : g 0 = 0)
    (hconst : ∀ m k, g m ≤ k → k < g (m + 1) → w k = u m)
    {k bw bu : ℕ} (hbw : bw = g bu + k) (hlt : g bu + k < g (bu + 1))
    (hexU : ∃ r, bu < r ∧ u r ≠ u bu) :
    nextBlockStart w bw = g (nextBlockStart u bu) := by
  classical
  have hwu : w bw = u bu := by
    rw [hbw]
    exact hconst bu (g bu + k) (Nat.le_add_right _ _) hlt
  have hbu_lt : bu < nextBlockStart u bu := lt_nextBlockStart u bu
  have hwg_ne : w (g (nextBlockStart u bu)) ≠ w bw := by
    rw [hconst _ _ le_rfl (hg (Nat.lt_succ_self _)), hwu]
    exact nextBlockStart_spec_of_exists u hexU
  have hbw_lt : bw < g (nextBlockStart u bu) := by
    have : g (bu + 1) ≤ g (nextBlockStart u bu) := hg.monotone hbu_lt
    omega
  have hexW : ∃ t, bw < t ∧ w t ≠ w bw := ⟨g (nextBlockStart u bu), hbw_lt, hwg_ne⟩
  unfold nextBlockStart
  simp only [hexW, ↓reduceDIte]
  apply le_antisymm
  · exact Nat.find_min' hexW ⟨hbw_lt, hwg_ne⟩
  · by_contra hlt'
    have hlt' : Nat.find hexW < g (nextBlockStart u bu) := Nat.lt_of_not_ge hlt'
    have ⟨ht1, ht2⟩ := Nat.find_spec hexW
    obtain ⟨m, hma, hmb⟩ := strictMono_block_of_zero hg hg0 (Nat.find hexW)
    have hm_ge : bu ≤ m := by
      by_contra hltm
      have : g (m + 1) ≤ g bu := hg.monotone (by omega)
      omega
    have hm_lt : m < nextBlockStart u bu := by
      by_contra hgem
      have : g (nextBlockStart u bu) ≤ g m := hg.monotone (by omega)
      omega
    exact ht2 (by rw [hconst m _ hma hmb, eq_of_le_lt_nextBlockStart u hm_ge hm_lt, hwu])

private theorem stutterFree_of_expansion {σ : Type u} {w u : ωSequence σ} {g : ℕ → ℕ}
    (hg : StrictMono g) (hg0 : g 0 = 0)
    (hconst : ∀ m k, g m ≤ k → k < g (m + 1) → w k = u m) :
    stutterFree w = stutterFree u := by
  classical
  have hconst_step : ∀ n, stutterFree w n = stutterFree u n →
      (∀ j, blockIdx w n ≤ j → w j = w (blockIdx w n)) →
      (∀ j, blockIdx u n ≤ j → u j = u (blockIdx u n)) →
      stutterFree w (n + 1) = stutterFree u (n + 1) ∧
        (∀ j, blockIdx w (n + 1) ≤ j → w j = w (blockIdx w (n + 1))) ∧
        (∀ j, blockIdx u (n + 1) ≤ j → u j = u (blockIdx u (n + 1))) := by
    intro n heq hcW hcU
    have hW1 : blockIdx w n ≤ blockIdx w (n + 1) := le_of_lt (lt_nextBlockStart w _)
    have hU1 : blockIdx u n ≤ blockIdx u (n + 1) := le_of_lt (lt_nextBlockStart u _)
    have heqW : w (blockIdx w (n + 1)) = w (blockIdx w n) := hcW _ hW1
    have heqU : u (blockIdx u (n + 1)) = u (blockIdx u n) := hcU _ hU1
    exact ⟨by simpa only [stutterFree_apply, heqW, heqU] using heq,
      fun j hj => by rw [hcW j (le_trans hW1 hj), heqW],
      fun j hj => by rw [hcU j (le_trans hU1 hj), heqU]⟩
  have hinv : ∀ n, stutterFree w n = stutterFree u n ∧
      (((∀ j, blockIdx w n ≤ j → w j = w (blockIdx w n)) ∧
        (∀ j, blockIdx u n ≤ j → u j = u (blockIdx u n))) ∨
       ∃ k, blockIdx w n = g (blockIdx u n) + k ∧ g (blockIdx u n) + k < g (blockIdx u n + 1)) := by
    intro n
    induction n with
    | zero =>
      have hg1 : 0 < g 1 := by have := hg Nat.zero_lt_one; omega
      refine ⟨?_, Or.inr ⟨0, by simp only [blockIdx, hg0, Nat.add_zero],
        by simp only [blockIdx, hg0, Nat.add_zero]; exact hg1⟩⟩
      simpa only [stutterFree_apply, blockIdx] using hconst 0 0 (by omega) hg1
    | succ n ih =>
      obtain ⟨heq, hcase⟩ := ih
      rcases hcase with ⟨hcW, hcU⟩ | ⟨k, hbw, hlt⟩
      · obtain ⟨h1, h2, h3⟩ := hconst_step n heq hcW hcU
        exact ⟨h1, Or.inl ⟨h2, h3⟩⟩
      · by_cases hexU : ∃ r, blockIdx u n < r ∧ u r ≠ u (blockIdx u n)
        · have hnext : blockIdx w (n + 1) = g (blockIdx u (n + 1)) :=
            nextBlockStart_of_expansion hg hg0 hconst hbw hlt hexU
          refine ⟨?_, Or.inr ⟨0, by simp only [hnext, Nat.add_zero],
            by rw [Nat.add_zero]; exact hg (Nat.lt_succ_self _)⟩⟩
          simpa only [stutterFree_apply, hnext] using
            hconst (blockIdx u (n + 1)) _ le_rfl (hg (Nat.lt_succ_self _))
        · have hcU : ∀ j, blockIdx u n ≤ j → u j = u (blockIdx u n) :=
            const_of_not_exists_change u hexU
          have hcW : ∀ j, blockIdx w n ≤ j → w j = w (blockIdx w n) := by
            intro j hj
            obtain ⟨m, hma, hmb⟩ := strictMono_block_of_zero hg hg0 j
            have hm_ge : blockIdx u n ≤ m := by
              by_contra hltm
              have : g (m + 1) ≤ g (blockIdx u n) := hg.monotone (by omega)
              omega
            rw [hconst m j hma hmb, hcU m hm_ge]
            exact heq.symm
          obtain ⟨h1, h2, h3⟩ := hconst_step n heq hcW hcU
          exact ⟨h1, Or.inl ⟨h2, h3⟩⟩
  exact ωSequence.ext fun n => (hinv n).1

/-- Block-matching `StutterEquiv` coincides with equality of Lamport's stutter-free reductions
`#w₁ = #w₂` (Lamport 1994, §8.2 eq. (48)). -/
theorem stutterEquiv_iff_stutterFree_eq {σ : Type u} {w₁ w₂ : ωSequence σ} :
    StutterEquiv w₁ w₂ ↔ stutterFree w₁ = stutterFree w₂ := by
  constructor
  · rintro ⟨g₁, g₂, hg₁, hg₂, hg₁0, hg₂0, hmatch⟩
    let u : ωSequence σ := fun m => w₁ (g₁ m)
    have h1 : stutterFree w₁ = stutterFree u :=
      stutterFree_of_expansion hg₁ hg₁0 fun m k h1a h1b =>
        (hmatch m k (g₂ m) h1a h1b le_rfl (hg₂ (Nat.lt_succ_self m))).trans
          (hmatch m (g₁ m) (g₂ m) le_rfl (hg₁ (Nat.lt_succ_self m)) le_rfl
            (hg₂ (Nat.lt_succ_self m))).symm
    have h2 : stutterFree w₂ = stutterFree u :=
      stutterFree_of_expansion hg₂ hg₂0 fun m k h2a h2b =>
        (hmatch m (g₁ m) k le_rfl (hg₁ (Nat.lt_succ_self m)) h2a h2b).symm
    exact h1.trans h2.symm
  · intro heq
    refine ⟨blockIdx w₁, blockIdx w₂, blockIdx_strictMono w₁, blockIdx_strictMono w₂, rfl, rfl,
      fun m k₁ k₂ h1a h1b h2a h2b => ?_⟩
    rw [eq_of_le_lt_nextBlockStart w₁ h1a h1b, eq_of_le_lt_nextBlockStart w₂ h2a h2b]
    exact congrArg (fun s => s m) heq

/-- Idempotence of `stutterFree`. -/
theorem stutterFree_stutterFree {σ : Type u} (w : ωSequence σ) :
    stutterFree (stutterFree w) = stutterFree w :=
  (stutterEquiv_iff_stutterFree_eq.mp (stutterEquiv_stutterFree w)).symm

/-- Transitivity of `StutterEquiv`. -/
theorem stutterEquiv_trans {σ : Type u} {w₁ w₂ w₃ : ωSequence σ}
    (h₁₂ : StutterEquiv w₁ w₂) (h₂₃ : StutterEquiv w₂ w₃) : StutterEquiv w₁ w₃ :=
  stutterEquiv_iff_stutterFree_eq.mpr
    ((stutterEquiv_iff_stutterFree_eq.mp h₁₂).trans (stutterEquiv_iff_stutterFree_eq.mp h₂₃))

/-- `StutterEquiv` is an equivalence relation on behaviors. -/
theorem stutterEquiv_equivalence (σ : Type u) : Equivalence (@StutterEquiv σ) :=
  ⟨stutterEquiv_refl, fun h => stutterEquiv_symm h, fun h₁ h₂ => stutterEquiv_trans h₁ h₂⟩

/-! ### Stuttering invariance of TLA formulas -/

/-- A temporal formula `F` is stuttering invariant iff stuttering-equivalent behaviors agree on `F`
(Lamport 1994, §5.1, §8.2). -/
@[expose] def StutterInvariant {σ : Type u} (F : TempFormula σ) : Prop :=
  ∀ ⦃w₁ w₂ : ωSequence σ⦄, StutterEquiv w₁ w₂ → (F w₁ ↔ F w₂)

/-- State predicates are stuttering invariant. -/
theorem stutterInvariant_ofPred {σ : Type u} (P : StatePred σ) :
    StutterInvariant (ofPred P) :=
  fun _ _ h => by simp only [ofPred, h.head_eq]

private theorem alwaysStep_of_stutterEquiv {σ : Type u} {τ : Type v} {A : Action σ} {f : σ → τ}
    {w₁ w₂ : ωSequence σ} (h : StutterEquiv w₁ w₂) (hA : alwaysStep A f w₁) :
    alwaysStep A f w₂ := by
  obtain ⟨g₁, g₂, hg₁, hg₂, hg₁0, hg₂0, hmatch⟩ := h
  rw [alwaysStep_iff] at hA ⊢
  intro k₂
  obtain ⟨m, hma, hmb⟩ := strictMono_block_of_zero hg₂ hg₂0 k₂
  by_cases hsame : k₂ + 1 < g₂ (m + 1)
  · right
    have heq₁ : w₁ (g₁ m) = w₂ k₂ :=
      hmatch m (g₁ m) k₂ le_rfl (hg₁ (Nat.lt_succ_self m)) hma hmb
    have heq₂ : w₁ (g₁ m) = w₂ (k₂ + 1) :=
      hmatch m (g₁ m) (k₂ + 1) le_rfl (hg₁ (Nat.lt_succ_self m)) (by omega) hsame
    exact congrArg f (heq₂.symm.trans heq₁)
  · have hk₂_end : k₂ + 1 = g₂ (m + 1) := by omega
    have hg1_pos : g₁ m < g₁ (m + 1) := hg₁ (Nat.lt_succ_self m)
    have hprev : w₁ (g₁ (m + 1) - 1) = w₂ k₂ :=
      hmatch m (g₁ (m + 1) - 1) k₂ (by omega) (by omega) hma hmb
    have hnext : w₁ (g₁ (m + 1)) = w₂ (k₂ + 1) := by
      rw [hk₂_end]
      exact hmatch (m + 1) (g₁ (m + 1)) (g₂ (m + 1)) le_rfl (hg₁ (Nat.lt_succ_self (m + 1)))
        le_rfl (hg₂ (Nat.lt_succ_self (m + 1)))
    have hstep := hA (g₁ (m + 1) - 1)
    have hadd : g₁ (m + 1) - 1 + 1 = g₁ (m + 1) := by omega
    rw [hadd, hprev, hnext] at hstep
    exact hstep

/-- `□[A]_f` is stuttering invariant (Lamport 1994, §5.1). -/
theorem stutterInvariant_alwaysStep {σ : Type u} {τ : Type v} (A : Action σ) (f : σ → τ) :
    StutterInvariant (alwaysStep A f) :=
  fun _ _ h => ⟨alwaysStep_of_stutterEquiv h, alwaysStep_of_stutterEquiv (stutterEquiv_symm h)⟩

/-- Negation preserves stuttering invariance. -/
theorem stutterInvariant_not {σ : Type u} {F : TempFormula σ} (hF : StutterInvariant F) :
    StutterInvariant (fun w => ¬ F w) :=
  fun _ _ h => not_congr (hF h)

/-- Conjunction preserves stuttering invariance. -/
theorem stutterInvariant_and {σ : Type u} {F G : TempFormula σ}
    (hF : StutterInvariant F) (hG : StutterInvariant G) :
    StutterInvariant (fun w => F w ∧ G w) :=
  fun _ _ h => and_congr (hF h) (hG h)

/-- Disjunction preserves stuttering invariance. -/
theorem stutterInvariant_or {σ : Type u} {F G : TempFormula σ}
    (hF : StutterInvariant F) (hG : StutterInvariant G) :
    StutterInvariant (fun w => F w ∨ G w) :=
  fun _ _ h => or_congr (hF h) (hG h)

/-- Implication preserves stuttering invariance. -/
theorem stutterInvariant_imp {σ : Type u} {F G : TempFormula σ}
    (hF : StutterInvariant F) (hG : StutterInvariant G) :
    StutterInvariant (fun w => F w → G w) :=
  fun _ _ h => imp_congr (hF h) (hG h)

/-- `□` preserves stuttering invariance. -/
theorem stutterInvariant_always {σ : Type u} {F : TempFormula σ} (hF : StutterInvariant F) :
    StutterInvariant (always F) := by
  intro w₁ w₂ h
  constructor
  · intro h1 k₂
    obtain ⟨k₁, hk⟩ := (stutterEquiv_symm h).exists_drop k₂
    exact (hF (stutterEquiv_symm hk)).mp (h1 k₁)
  · intro h2 k₁
    obtain ⟨k₂, hk⟩ := h.exists_drop k₁
    exact (hF hk).mpr (h2 k₂)

/-- `◇` preserves stuttering invariance. -/
theorem stutterInvariant_eventually {σ : Type u} {F : TempFormula σ} (hF : StutterInvariant F) :
    StutterInvariant (eventually F) := by
  intro w₁ w₂ h
  rw [eventually_iff_not_always_not, eventually_iff_not_always_not]
  exact stutterInvariant_not (stutterInvariant_always (stutterInvariant_not hF)) h

/-- `⇝` preserves stuttering invariance. -/
theorem stutterInvariant_leadsTo {σ : Type u} {F G : TempFormula σ}
    (hF : StutterInvariant F) (hG : StutterInvariant G) :
    StutterInvariant (leadsTo F G) :=
  stutterInvariant_always (stutterInvariant_imp hF (stutterInvariant_eventually hG))

/-- `◇⟨A⟩_f` is stuttering invariant (Lamport 1994, §5.2). -/
theorem stutterInvariant_eventually_angleAct {σ : Type u} {τ : Type v}
    (A : Action σ) (f : σ → τ) :
    StutterInvariant (eventually (ofAction (angleAct A f))) := by
  intro w₁ w₂ h
  rw [← not_alwaysStep_not_iff_eventually_angleAct, ← not_alwaysStep_not_iff_eventually_angleAct]
  exact stutterInvariant_not (stutterInvariant_alwaysStep (fun s t => ¬ A s t) f) h

/-- Weak fairness `WF_f(A)` is stuttering invariant (Lamport 1994, §5.3). -/
theorem stutterInvariant_weakFair {σ : Type u} {τ : Type v} (f : σ → τ) (A : Action σ) :
    StutterInvariant (weakFair f A) :=
  stutterInvariant_or
    (stutterInvariant_always (stutterInvariant_eventually_angleAct A f))
    (stutterInvariant_always (stutterInvariant_eventually (stutterInvariant_ofPred _)))

/-- Strong fairness `SF_f(A)` is stuttering invariant (Lamport 1994, §5.3). -/
theorem stutterInvariant_strongFair {σ : Type u} {τ : Type v} (f : σ → τ) (A : Action σ) :
    StutterInvariant (strongFair f A) :=
  stutterInvariant_or
    (stutterInvariant_always (stutterInvariant_eventually_angleAct A f))
    (stutterInvariant_eventually (stutterInvariant_always (stutterInvariant_ofPred _)))

/-- Simple TLA formulas built from state predicates, `□[A]_f`, negation, conjunction, and `□`
(Lamport 1994, Fig. 4). -/
inductive IsSimpleTLA {σ : Type u} : TempFormula σ → Prop where
  /-- Every state predicate is a Simple TLA formula. -/
  | pred (P : StatePred σ) : IsSimpleTLA (ofPred P)
  /-- Every `□[A]_f` (for `f` into `Type u`) is a Simple TLA formula; see `of_alwaysStep` for
  arbitrary codomain universes. -/
  | alwaysStep {τ : Type u} (A : Action σ) (f : σ → τ) : IsSimpleTLA (alwaysStep A f)
  /-- Closure under negation. -/
  | not {F : TempFormula σ} : IsSimpleTLA F → IsSimpleTLA (fun w => ¬ F w)
  /-- Closure under conjunction. -/
  | and {F G : TempFormula σ} : IsSimpleTLA F → IsSimpleTLA G →
      IsSimpleTLA (fun w => F w ∧ G w)
  /-- Closure under `□`. -/
  | always {F : TempFormula σ} : IsSimpleTLA F → IsSimpleTLA (always F)

namespace IsSimpleTLA

/-- `□[A]_f` is a Simple TLA formula for any codomain universe `τ : Type v`. -/
theorem of_alwaysStep {σ : Type u} {τ : Type v} (A : Action σ) (f : σ → τ) :
    IsSimpleTLA (TLA.alwaysStep A f) := by
  let g : σ → σ → Prop := fun s x => f x = f s
  have heq : TLA.alwaysStep A f = TLA.alwaysStep A g := by
    funext w
    apply propext
    simp only [alwaysStep_iff]
    refine forall_congr' fun n => or_congr_right ⟨fun h => ?_, fun h => ?_⟩
    · funext x; exact propext ⟨fun hx => hx.trans h, fun hx => hx.trans h.symm⟩
    · exact Eq.mp (congrFun h (w (n + 1))) rfl
  rw [heq]
  exact .alwaysStep A g

/-- Closure of Simple TLA formulas under disjunction. -/
theorem or {σ : Type u} {F G : TempFormula σ} (hF : IsSimpleTLA F) (hG : IsSimpleTLA G) :
    IsSimpleTLA (fun w => F w ∨ G w) := by
  have heq : (fun w => F w ∨ G w) = fun w => ¬ (¬ F w ∧ ¬ G w) := by
    funext w; exact propext or_iff_not_and_not
  rw [heq]
  exact .not (.and (.not hF) (.not hG))

/-- Closure of Simple TLA formulas under implication. -/
theorem imp {σ : Type u} {F G : TempFormula σ} (hF : IsSimpleTLA F) (hG : IsSimpleTLA G) :
    IsSimpleTLA (fun w => F w → G w) := by
  have heq : (fun w => F w → G w) = fun w => ¬ F w ∨ G w := by
    funext w; exact propext imp_iff_not_or
  rw [heq]
  exact .or (.not hF) hG

/-- Closure of Simple TLA formulas under `◇`. -/
theorem eventually {σ : Type u} {F : TempFormula σ} (hF : IsSimpleTLA F) :
    IsSimpleTLA (TLA.eventually F) := by
  have heq : TLA.eventually F = fun w => ¬ TLA.always (fun w' => ¬ F w') w := by
    funext w; exact propext (eventually_iff_not_always_not F w)
  rw [heq]
  exact .not (.always (.not hF))

/-- Closure of Simple TLA formulas under `⇝`. -/
theorem leadsTo {σ : Type u} {F G : TempFormula σ} (hF : IsSimpleTLA F) (hG : IsSimpleTLA G) :
    IsSimpleTLA (TLA.leadsTo F G) :=
  .always (.imp hF (.eventually hG))

/-- `◇⟨A⟩_f` is a Simple TLA formula (Lamport 1994, §5.2). -/
theorem eventually_angleAct {σ : Type u} {τ : Type v} (A : Action σ) (f : σ → τ) :
    IsSimpleTLA (TLA.eventually (ofAction (angleAct A f))) := by
  have heq : TLA.eventually (ofAction (angleAct A f)) =
      fun w => ¬ TLA.alwaysStep (fun s t => ¬ A s t) f w := by
    funext w; exact propext (not_alwaysStep_not_iff_eventually_angleAct A f w).symm
  rw [heq]
  exact .not (.of_alwaysStep (fun s t => ¬ A s t) f)

/-- `WF_f(A)` is a Simple TLA formula (Lamport 1994, §5.3). -/
theorem weakFair {σ : Type u} {τ : Type v} (f : σ → τ) (A : Action σ) :
    IsSimpleTLA (TLA.weakFair f A) :=
  .or (.always (.eventually_angleAct A f)) (.always (.eventually (.pred _)))

/-- `SF_f(A)` is a Simple TLA formula (Lamport 1994, §5.3). -/
theorem strongFair {σ : Type u} {τ : Type v} (f : σ → τ) (A : Action σ) :
    IsSimpleTLA (TLA.strongFair f A) :=
  .or (.always (.eventually_angleAct A f)) (.eventually (.always (.pred _)))

/-- Every Simple TLA formula is invariant under stuttering (Lamport 1994, §5.1, §8.2). -/
theorem stutterInvariant {σ : Type u} {F : TempFormula σ} (h : IsSimpleTLA F) :
    StutterInvariant F := by
  induction h with
  | pred P => exact stutterInvariant_ofPred P
  | alwaysStep A f => exact stutterInvariant_alwaysStep A f
  | not _ ih => exact stutterInvariant_not ih
  | and _ _ ih₁ ih₂ => exact stutterInvariant_and ih₁ ih₂
  | always _ ih => exact stutterInvariant_always ih

end IsSimpleTLA

/-! ### Boundary witness: RTLA is not stuttering invariant -/

-- A raw RTLA action formula `ofAction (fun s t => s = false ∧ t = true)` distinguishes
-- `false, true, true, ...` from the stuttering-equivalent `false, false, true, true, ...`.
private example :
    ¬ StutterInvariant (ofAction fun (s t : Bool) => s = false ∧ t = true) := by
  intro hinv
  let w₁ : ωSequence Bool := ⟨fun n => if n = 0 then false else true⟩
  let w₂ : ωSequence Bool := ⟨fun n => if n < 2 then false else true⟩
  have heq : StutterEquiv w₁ w₂ := by
    refine ⟨id, fun m => if m = 0 then 0 else m + 1, strictMono_id, ?_, rfl, rfl, ?_⟩
    · intro a b hab
      cases a <;> cases b <;> simp only [ite_true, Nat.succ_ne_zero, ite_false] <;> omega
    · intro m k₁ k₂ h1a h1b h2a h2b
      cases m with
      | zero =>
        simp only [id_eq, Nat.zero_add, ite_true, one_ne_zero, ite_false] at h1a h1b h2a h2b
        have hk1 : k₁ = 0 := by omega
        have hk2 : k₂ < 2 := by omega
        change (if k₁ = 0 then false else true) = (if k₂ < 2 then false else true)
        simp only [hk1, hk2, ite_true]
      | succ m =>
        simp only [id_eq, Nat.succ_ne_zero, ite_false] at h1a h1b h2a h2b
        have hk1 : k₁ ≠ 0 := by omega
        have hk2 : ¬ k₂ < 2 := by omega
        change (if k₁ = 0 then false else true) = (if k₂ < 2 then false else true)
        simp only [hk1, hk2, ite_false]
  have h1 : ofAction (fun (s t : Bool) => s = false ∧ t = true) w₁ := ⟨rfl, rfl⟩
  have h2 := (hinv heq).mp h1
  exact Bool.noConfusion h2.2

end Cslib.Logic.TLA
