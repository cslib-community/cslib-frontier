/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.CircularWindow
public import CslibFrontier.DataStructure.WordRAM.Resizable.IncrementalRebuild

/-!
# Incremental Background Rebuild and Circular Window Tests

Concrete tests for `CslibFrontier.DataStructure.CircularWindow` and
`CslibFrontier.DataStructure.WordRAM.Resizable.IncrementalRebuild`.
-/

@[expose] public section

namespace CslibFrontierTests.DataStructure.ResizableIncrementalRebuild

open Cslib.DataStructure
open Cslib.DataStructure.WordRAM.Resizable

theorem circularWindow_concrete :
    circOffset 8 13 2 = 5 ∧
    denseOfCirc 8 13 2 = 18 ∧
    circOffset 8 13 6 = 1 ∧
    denseOfCirc 8 13 6 = 14 ∧
    circOffset 0 13 2 = 0 ∧
    denseOfCirc 0 13 2 = 13 := by
  decide

theorem circularWindow_wrap_and_shift :
    (13 + circOffset 8 13 2) % 8 = 2 ∧
    denseOfCirc 8 13 (18 % 8) = 18 ∧
    circOffset 8 13 (18 % 8) = 18 - 13 ∧
    denseOfCirc 8 (13 + 1) 2 = denseOfCirc 8 13 2 ∧
    denseOfCirc 8 13 2 = denseOfCirc 8 (13 + 1) 2 ∧
    (∀ a b, 13 ≤ a → a < 21 → 13 ≤ b → b < 21 → a % 8 = b % 8 → a = b) :=
  ⟨add_circOffset_mod (by decide),
   denseOfCirc_mod_self (by decide) (by decide),
   circOffset_mod_self (by decide) (by decide),
   denseOfCirc_succ_of_ne_mod (by decide) (by decide),
   (denseOfCirc_pred_of_lt (by decide) (by decide)).1,
   fun _ _ ha₁ ha₂ hb₁ hb₂ heq => mod_inj_of_range ha₁ ha₂ hb₁ hb₂ heq⟩

def sampleArr (i : ℕ) : ℕ := 100 + i
def sampleSwaps₁ : List PhysSwap := [⟨0, 3⟩, ⟨3, 5⟩]
def sampleSwaps₂ : List PhysSwap := [⟨1, 4⟩]

theorem physSwap_and_applySwaps_concrete :
    (PhysSwap.mk 1 4).apply sampleArr 1 = 104 ∧
    (PhysSwap.mk 1 4).apply sampleArr 4 = 101 ∧
    (PhysSwap.mk 1 4).apply sampleArr 2 = 102 ∧
    (PhysSwap.mk 3 3).apply sampleArr 3 = 103 ∧
    applySwaps [] sampleArr 2 = 102 ∧
    applySwaps (sampleSwaps₁ ++ sampleSwaps₂) sampleArr 0 = 103 ∧
    applySwaps (sampleSwaps₁ ++ sampleSwaps₂) sampleArr 3 = 105 ∧
    applySwaps (sampleSwaps₁ ++ sampleSwaps₂) sampleArr 5 = 100 ∧
    applySwaps (sampleSwaps₁ ++ sampleSwaps₂) sampleArr 1 = 104 ∧
    applySwaps (sampleSwaps₁ ++ sampleSwaps₂) sampleArr 4 = 101 ∧
    applySwaps (sampleSwaps₁ ++ sampleSwaps₂) sampleArr 2 = 102 := by
  decide

def mkLinearTailArena (B q₀ q₁ r₀ r₁ h₀ h₁ : ℕ)
    (pageOf : Bool → ℕ → ℕ) (ownerSide : ℕ → Bool) (ownerVp : ℕ → ℕ)
    (job : PageJob) : PagePairState where
  pageSize := B
  fullPages := fun | false => q₀ | true => q₁
  tailCount := fun | false => r₀ | true => r₁
  tailHead := fun | false => h₀ | true => h₁
  pageOf := pageOf
  ownerSide := ownerSide
  ownerVp := ownerVp
  tailRes := fun
    | false, k => ((q₀ + q₁) * B + circOffset (4 * B) h₀ k) % (8 * B)
    | true, k => ((q₀ + q₁) * B + r₀ + circOffset (4 * B) h₁ k) % (8 * B)
  tailOwnerSide := fun res => r₀ ≤ circOffset (8 * B) ((q₀ + q₁) * B) res
  tailOwnerRing := fun res =>
    let off := circOffset (8 * B) ((q₀ + q₁) * B) res
    if r₀ ≤ off then (h₁ + (off - r₀)) % (4 * B) else (h₀ + off) % (4 * B)
  job := job

private theorem mkLinearTailArena_tailPhys_false {B q₀ q₁ r₀ r₁ h₀ h₁ : ℕ}
    {pageOf : Bool → ℕ → ℕ} {ownerSide : ℕ → Bool} {ownerVp : ℕ → ℕ} {job : PageJob}
    (hr₀ : r₀ < 4 * B) {t : ℕ} (ht : t < r₀) :
    (mkLinearTailArena B q₀ q₁ r₀ r₁ h₀ h₁ pageOf ownerSide ownerVp job).tailPhys false t =
      (q₀ + q₁) * B + t := by
  unfold PagePairState.tailPhys PagePairState.ringSlot PagePairState.totalPages mkLinearTailArena
  dsimp only
  rw [circOffset_add_mod (ht.trans hr₀)]
  exact denseOfCirc_mod_self (Nat.le_add_right _ _) (by omega)

private theorem mkLinearTailArena_tailPhys_true {B q₀ q₁ r₀ r₁ h₀ h₁ : ℕ}
    {pageOf : Bool → ℕ → ℕ} {ownerSide : ℕ → Bool} {ownerVp : ℕ → ℕ} {job : PageJob}
    (hr₀ : r₀ < 4 * B) (hr₁ : r₁ < 4 * B) {t : ℕ} (ht : t < r₁) :
    (mkLinearTailArena B q₀ q₁ r₀ r₁ h₀ h₁ pageOf ownerSide ownerVp job).tailPhys true t =
      (q₀ + q₁) * B + r₀ + t := by
  unfold PagePairState.tailPhys PagePairState.ringSlot PagePairState.totalPages mkLinearTailArena
  dsimp only
  rw [circOffset_add_mod (ht.trans hr₁)]
  exact denseOfCirc_mod_self (by omega) (by omega)

private theorem mkLinearTailArena_valid {B q₀ q₁ r₀ r₁ h₀ h₁ : ℕ}
    {pageOf : Bool → ℕ → ℕ} {ownerSide : ℕ → Bool} {ownerVp : ℕ → ℕ} {job : PageJob}
    (hB : 0 < B) (hr₀ : r₀ < 4 * B) (hr₁ : r₁ < 4 * B) (hh₀ : h₀ < 4 * B) (hh₁ : h₁ < 4 * B)
    (hpage_lt : ∀ s vp, vp < (if s then q₁ else q₀) → pageOf s vp < q₀ + q₁)
    (howner_pageOf : ∀ s vp, vp < (if s then q₁ else q₀) →
      ownerSide (pageOf s vp) = s ∧ ownerVp (pageOf s vp) = vp)
    (hpageOf_owner : ∀ P, P < q₀ + q₁ →
      ownerVp P < (if ownerSide P then q₁ else q₀) ∧ pageOf (ownerSide P) (ownerVp P) = P) :
    (mkLinearTailArena B q₀ q₁ r₀ r₁ h₀ h₁ pageOf ownerSide ownerVp job).Valid where
  pageSize_pos := hB
  tailCount_lt := fun s => by cases s <;> assumption
  tailHead_lt := fun s => by cases s <;> assumption
  page_lt := fun s vp hvp => hpage_lt s vp (by cases s <;> exact hvp)
  owner_pageOf := fun s vp hvp => howner_pageOf s vp (by cases s <;> exact hvp)
  pageOf_owner := fun P hP => by
    obtain ⟨hvp, hpo⟩ := hpageOf_owner P hP
    exact ⟨by cases h : ownerSide P <;> simpa [mkLinearTailArena, h] using hvp, hpo⟩
  tailRes_lt := fun s _ _ => by cases s <;> exact Nat.mod_lt _ (by omega)
  tail_lt := fun s t ht => by
    rw [PagePairState.totalItems_eq]
    cases s
    · rw [mkLinearTailArena_tailPhys_false hr₀ ht]
      change (q₀ + q₁) * B + t < (q₀ + q₁) * B + r₀ + r₁
      dsimp only [mkLinearTailArena] at ht
      omega
    · rw [mkLinearTailArena_tailPhys_true hr₀ hr₁ ht]
      change (q₀ + q₁) * B + r₀ + t < (q₀ + q₁) * B + r₀ + r₁
      dsimp only [mkLinearTailArena] at ht
      omega
  owner_tail := fun s t ht => by
    cases s <;> dsimp only [mkLinearTailArena, PagePairState.ringSlot] at ht ⊢
    · rw [circOffset_add_mod (ht.trans hr₀), circOffset_add_mod (by omega : t < 8 * B)]
      have hge : ¬(r₀ ≤ t) := by omega
      simp [hge]
    · rw [circOffset_add_mod (ht.trans hr₁), Nat.add_assoc,
        circOffset_add_mod (by omega : r₀ + t < 8 * B)]
      have hge : r₀ ≤ r₀ + t := Nat.le_add_right r₀ t
      simp [hge]
  tail_owner := fun p hlo hhi => by
    rw [PagePairState.totalItems_eq] at hhi
    change (q₀ + q₁) * B ≤ p at hlo
    change p < (q₀ + q₁) * B + r₀ + r₁ at hhi
    have hoff : circOffset (8 * B) ((q₀ + q₁) * B) (p % (8 * B)) = p - (q₀ + q₁) * B :=
      circOffset_mod_self hlo (by omega)
    by_cases hge : r₀ ≤ p - (q₀ + q₁) * B
    · have hk : p - (q₀ + q₁) * B - r₀ < r₁ := by omega
      dsimp only [mkLinearTailArena]
      simp only [hoff, hge, decide_true, ↓reduceIte, circOffset_add_mod (hk.trans hr₁)]
      refine ⟨Nat.mod_lt _ (by omega), hk, ?_⟩
      exact (mkLinearTailArena_tailPhys_true hr₀ hr₁ hk).trans (by omega)
    · have hk : p - (q₀ + q₁) * B < r₀ := by omega
      dsimp only [mkLinearTailArena]
      simp only [hoff, hge, decide_false, ↓reduceIte, circOffset_add_mod (hk.trans hr₀)]
      refine ⟨Nat.mod_lt _ (by omega), hk, ?_⟩
      exact (mkLinearTailArena_tailPhys_false hr₀ hk).trans (by omega)

def overlayDemoteBuild (st : PagePairState) (s : Bool) (cur : ℕ) : PagePairState :=
  let B := st.pageSize
  let Q := st.totalPages
  { st with
    tailRes := fun side k =>
      let u := circOffset (4 * B) (st.tailHead s + 3 * B) k
      if side = s ∧ u < cur then ((Q - 1) * B + u) % (8 * B) else st.tailRes side k
    tailOwnerSide := fun res =>
      if circOffset (8 * B) ((Q - 1) * B) res < cur then s else st.tailOwnerSide res
    tailOwnerRing := fun res =>
      let u := circOffset (8 * B) ((Q - 1) * B) res
      if u < cur then (st.tailHead s + 3 * B + u) % (4 * B) else st.tailOwnerRing res
    job := .demoteBuild s cur }

private theorem overlayDemoteBuild_valid {st : PagePairState} (hv : st.Valid)
    {s : Bool} {cur : ℕ} (hcur : cur ≤ st.pageSize) (hQ : 0 < st.totalPages)
    (htc : st.tailCount s ≤ 3 * st.pageSize)
    (hts : st.tailCount false + st.tailCount true ≤ 7 * st.pageSize) :
    (overlayDemoteBuild st s cur).Valid := by
  set st' := overlayDemoteBuild st s cur
  set B := st.pageSize
  set Q := st.totalPages
  have hB := hv.pageSize_pos
  have hQ_eq : (Q - 1) * B + B = Q * B := by
    rw [← Nat.add_one_mul, Nat.sub_add_cancel hQ]
  have hnot_ring : ∀ t < st.tailCount s,
      ¬(circOffset (4 * B) (st.tailHead s + 3 * B) (st.ringSlot s t) < cur) := fun t ht => by
    have hmod : st.ringSlot s t = (st.tailHead s + 3 * B + (B + t)) % (4 * B) := by
      unfold PagePairState.ringSlot
      rw [show st.tailHead s + 3 * B + (B + t) = st.tailHead s + t + 4 * B by omega,
        Nat.add_mod_right]
    rw [hmod, circOffset_add_mod (by omega : B + t < 4 * B)]
    omega
  have hnot_res : ∀ p, Q * B ≤ p → p < st.totalItems →
      ¬(circOffset (8 * B) ((Q - 1) * B) (p % (8 * B)) < cur) := fun p hlo hhi => by
    have hti : st.totalItems = Q * B + st.tailCount false + st.tailCount true := st.totalItems_eq
    rw [circOffset_mod_self (by omega) (by omega)]
    omega
  have hres_eq : ∀ side t, t < st.tailCount side →
      st'.tailRes side (st'.ringSlot side t) = st.tailRes side (st.ringSlot side t) :=
    fun side t ht => by
      change (if side = s ∧ circOffset (4 * B) (st.tailHead s + 3 * B) (st.ringSlot side t) < cur
        then _ else st.tailRes side (st.ringSlot side t)) = _
      by_cases hs : side = s
      · subst hs
        exact ite_eq_right fun h => hnot_ring t ht h.2
      · exact ite_eq_right fun h => hs h.1
  have htp_eq : ∀ side t, t < st.tailCount side → st'.tailPhys side t = st.tailPhys side t :=
    fun side t ht => by
      unfold PagePairState.tailPhys
      rw [hres_eq side t ht]
      rfl
  exact
    { pageSize_pos := hv.pageSize_pos
      tailCount_lt := hv.tailCount_lt
      tailHead_lt := hv.tailHead_lt
      page_lt := hv.page_lt
      owner_pageOf := hv.owner_pageOf
      pageOf_owner := hv.pageOf_owner
      tailRes_lt := fun side t ht => by
        rw [hres_eq side t ht]
        exact hv.tailRes_lt side t ht
      tail_lt := fun side t ht => by
        rw [htp_eq side t ht]
        exact hv.tail_lt side t ht
      owner_tail := fun side t ht => by
        dsimp only
        rw [hres_eq side t ht]
        have hmod : st.tailRes side (st.ringSlot side t) = st.tailPhys side t % (8 * B) := by
          unfold PagePairState.tailPhys
          exact (denseOfCirc_mod (hv.tailRes_lt side t ht)).symm
        have hnr := hnot_res (st.tailPhys side t) (denseOfCirc_ge _ _ _) (hv.tail_lt side t ht)
        dsimp only [st', overlayDemoteBuild]
        rw [hmod, ite_eq_right hnr, ite_eq_right hnr, ← hmod]
        exact hv.owner_tail side t ht
      tail_owner := fun p hlo hhi => by
        have hnr := hnot_res p hlo hhi
        dsimp only [st', overlayDemoteBuild]
        rw [ite_eq_right hnr, ite_eq_right hnr]
        obtain ⟨hk, ht, htp⟩ := hv.tail_owner p hlo hhi
        exact ⟨hk, ht, (htp_eq _ _ ht).trans htp⟩ }

private theorem overlayDemoteBuild_staged {st : PagePairState} (hv : st.Valid)
    {s : Bool} {cur : ℕ} (hcur : cur ≤ st.pageSize) :
    ∀ u < cur,
      let st' := overlayDemoteBuild st s cur
      let k := (st'.tailHead s + 3 * st'.pageSize + u) % (4 * st'.pageSize)
      let res := ((st'.totalPages - 1) * st'.pageSize + u) % (8 * st'.pageSize)
      st'.tailRes s k = res ∧ st'.tailOwnerSide res = s ∧ st'.tailOwnerRing res = k := by
  intro u hu
  have hB := hv.pageSize_pos
  have hQ : (overlayDemoteBuild st s cur).totalPages = st.totalPages := rfl
  have h1 : circOffset (4 * st.pageSize) (st.tailHead s + 3 * st.pageSize)
      ((st.tailHead s + 3 * st.pageSize + u) % (4 * st.pageSize)) = u :=
    circOffset_add_mod (by omega)
  have h2 : circOffset (8 * st.pageSize) ((st.totalPages - 1) * st.pageSize)
      (((st.totalPages - 1) * st.pageSize + u) % (8 * st.pageSize)) = u :=
    circOffset_add_mod (by omega)
  dsimp only
  rw [hQ]
  simp [overlayDemoteBuild, h1, h2, hu]

private theorem stepAppend_step_summary {st : PagePairState} {side : Bool} {a b : ℕ}
    (hw : st.WellBalanced) (hf : st.virtLen false = a) (ht : st.virtLen true = b)
    (arr : ℕ → ℕ) :
    let res := st.stepAppend side
    let arr' := applySwaps res.2 arr
    res.1.WellBalanced ∧
    res.1.virtLen false = (if side then a else a + 1) ∧
    res.1.virtLen true = (if side then b + 1 else b) ∧
    res.2.length ≤ 16 ∧
    (∀ s idx, idx < (if s then b else a) →
      res.1.virtAt arr' s idx = st.virtAt arr s idx) ∧
    res.1.virtAt arr' side (if side then b else a) = arr st.totalItems := by
  dsimp only
  obtain ⟨hw', _, hvl_s, hvl_o, _, hlen, _, hvirt⟩ := PagePairState.stepAppend_spec hw side
  have hlen_side : st.virtLen side = if side then b else a := by cases side <;> simp [hf, ht]
  have hvl_all : ∀ s, (st.stepAppend side).1.virtLen s =
      if s = side then (if s then b else a) + 1 else if s then b else a := fun s => by
    by_cases hs : s = side
    · subst hs
      rw [ite_eq_left rfl, hvl_s, hlen_side]
    · rw [ite_eq_right hs, hvl_o s hs]
      cases s <;> simp [hf, ht]
  refine ⟨hw', by cases side <;> simpa using hvl_all false,
    by cases side <;> simpa using hvl_all true, hlen, fun s idx hidx => ?_, ?_⟩
  · have hlt : idx < (st.stepAppend side).1.virtLen s := by
      rw [hvl_all s]
      by_cases hs : s = side
      · subst hs
        simp only [↓reduceIte]
        omega
      · simp only [hs, ↓reduceIte]
        exact hidx
    have hne : ¬(s = side ∧ idx = st.virtLen side) := by
      rintro ⟨rfl, rfl⟩
      rw [hlen_side] at hidx
      exact Nat.lt_irrefl _ hidx
    simpa only [hne, ↓reduceIte] using hvirt arr s idx hlt
  · have hlt : (if side then b else a) < (st.stepAppend side).1.virtLen side := by
      rw [hvl_all side, ite_eq_left rfl]
      omega
    simpa only [hlen_side, and_self, ↓reduceIte] using hvirt arr side _ hlt

private theorem stepPopBack_step_summary {st : PagePairState} {side : Bool} {a b : ℕ}
    (hw : st.WellBalanced) (hf : st.virtLen false = a) (ht : st.virtLen true = b)
    (hpos : 0 < if side then b else a) (arr : ℕ → ℕ) :
    let res := st.stepPopBack side
    let arr' := applySwaps res.2 arr
    res.1.WellBalanced ∧
    res.1.virtLen false = (if side then a else a - 1) ∧
    res.1.virtLen true = (if side then b - 1 else b) ∧
    res.2.length ≤ 17 ∧
    (∀ s idx, idx < (if s = side then (if s then b else a) - 1 else if s then b else a) →
      res.1.virtAt arr' s idx = st.virtAt arr s idx) := by
  dsimp only
  have hlen_side : st.virtLen side = if side then b else a := by cases side <;> simp [hf, ht]
  obtain ⟨hw', _, hvl_s, hvl_o, _, hlen, _, hvirt⟩ :=
    PagePairState.stepPopBack_spec hw (hlen_side.symm ▸ hpos)
  have hvl_all : ∀ s, (st.stepPopBack side).1.virtLen s =
      if s = side then (if s then b else a) - 1 else if s then b else a := fun s => by
    by_cases hs : s = side
    · subst hs
      rw [ite_eq_left rfl, hvl_s, hlen_side]
    · rw [ite_eq_right hs, hvl_o s hs]
      cases s <;> simp [hf, ht]
  exact ⟨hw', by cases side <;> simpa using hvl_all false,
    by cases side <;> simpa using hvl_all true, hlen,
    fun s idx hidx => hvirt arr s idx ((hvl_all s).symm ▸ hidx)⟩

private theorem stepAppendFalse_then_stepPopBackTrue {st : PagePairState} {a b : ℕ}
    (hw : st.WellBalanced) (hf : st.virtLen false = a) (ht : st.virtLen true = b)
    (hb : 0 < b) (arr : ℕ → ℕ) :
    let r₁ := st.stepAppend false
    let r₂ := r₁.1.stepPopBack true
    let arr₁ := applySwaps r₁.2 arr
    let arr₂ := applySwaps r₂.2 arr₁
    r₂.1.WellBalanced ∧
    r₂.1.virtLen false = a + 1 ∧
    r₂.1.virtLen true = b - 1 ∧
    r₂.1.virtLen false + r₂.1.virtLen true = r₂.1.totalItems ∧
    r₁.2.length ≤ 16 ∧ r₂.2.length ≤ 17 ∧
    r₂.1.virtAt arr₂ false a = arr st.totalItems ∧
    (∀ idx < a, r₂.1.virtAt arr₂ false idx = st.virtAt arr false idx) ∧
    (∀ idx < b - 1, r₂.1.virtAt arr₂ true idx = st.virtAt arr true idx) := by
  intro r₁ r₂ arr₁ arr₂
  obtain ⟨hw1, h1f, h1t, hlen1, hv1, hv1new⟩ :=
    stepAppend_step_summary (side := false) hw hf ht arr
  have h1f' : r₁.1.virtLen false = a + 1 := h1f
  have h1t' : r₁.1.virtLen true = b := h1t
  obtain ⟨hw2, h2f, h2t, hlen2, hv2⟩ :=
    stepPopBack_step_summary (side := true) hw1 h1f' h1t' hb arr₁
  exact ⟨hw2, h2f, h2t, rfl, hlen1, hlen2,
    (hv2 false a (Nat.lt_succ_self a)).trans hv1new,
    fun idx hidx => (hv2 false idx (hidx.trans (Nat.lt_succ_self a))).trans (hv1 false idx hidx),
    fun idx hidx => (hv2 true idx hidx).trans
      (hv1 true idx (by simpa only [↓reduceIte] using Nat.lt_of_lt_of_le hidx (Nat.sub_le b 1)))⟩

def emptyArena : PagePairState :=
  mkLinearTailArena 32 0 0 0 0 0 0 (fun _ _ => 0) (fun _ => false) (fun _ => 0) .idle

theorem emptyArena_wellBalanced : emptyArena.WellBalanced where
  valid := mkLinearTailArena_valid (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun s _ h => by cases s <;> simp at h)
    (fun s _ h => by cases s <;> simp at h)
    (fun _ h => by omega)
  pageSize_ge := by decide
  jobValid := trivial
  slack_le := Nat.zero_le 16
  pot_bound := by
    rw [ite_eq_left (show emptyArena.job = .idle from rfl)]
    unfold PagePairState.phi PagePairState.dev emptyArena mkLinearTailArena
    decide
  side_bound := trivial

theorem emptyArena_append_pop_roundtrip (arr : ℕ → ℕ) :
    let r₁ := emptyArena.stepAppend false
    let r₂ := r₁.1.stepAppend true
    let r₃ := r₂.1.stepPopBack false
    let r₄ := r₃.1.stepPopBack true
    let arr₁ := applySwaps r₁.2 arr
    let arr₂ := applySwaps r₂.2 arr₁
    let arr₃ := applySwaps r₃.2 arr₂
    r₄.1.WellBalanced ∧
    r₄.1.virtLen false = 0 ∧
    r₄.1.virtLen true = 0 ∧
    r₄.1.totalItems = 0 ∧
    r₁.2.length ≤ 16 ∧ r₂.2.length ≤ 16 ∧ r₃.2.length ≤ 17 ∧ r₄.2.length ≤ 17 ∧
    r₁.1.virtAt arr₁ false 0 = arr 0 ∧
    r₂.1.virtAt arr₂ false 0 = arr 0 ∧
    r₂.1.virtAt arr₂ true 0 = arr 1 ∧
    r₃.1.virtAt arr₃ true 0 = arr 1 := by
  intro r₁ r₂ r₃ r₄ arr₁ arr₂ arr₃
  obtain ⟨hw1, h1f, h1t, hlen1, _, hv1new⟩ :=
    stepAppend_step_summary (side := false) emptyArena_wellBalanced rfl rfl arr
  have h1f' : r₁.1.virtLen false = 1 := h1f
  have h1t' : r₁.1.virtLen true = 0 := h1t
  have h1ti : r₁.1.totalItems = 1 := by
    unfold PagePairState.totalItems
    rw [h1f', h1t']
  obtain ⟨hw2, h2f, h2t, hlen2, hv2, hv2new⟩ :=
    stepAppend_step_summary (side := true) hw1 h1f' h1t' arr₁
  have h2f' : r₂.1.virtLen false = 1 := h2f
  have h2t' : r₂.1.virtLen true = 1 := h2t
  obtain ⟨hw3, h3f, h3t, hlen3, hv3⟩ :=
    stepPopBack_step_summary (side := false) hw2 h2f' h2t' (by decide) arr₂
  have h3f' : r₃.1.virtLen false = 0 := h3f
  have h3t' : r₃.1.virtLen true = 1 := h3t
  obtain ⟨hw4, h4f, h4t, hlen4, _⟩ :=
    stepPopBack_step_summary (side := true) hw3 h3f' h3t' (by decide) arr₃
  have h4f' : r₄.1.virtLen false = 0 := h4f
  have h4t' : r₄.1.virtLen true = 0 := h4t
  have h4ti : r₄.1.totalItems = 0 := by
    unfold PagePairState.totalItems
    rw [h4f', h4t']
  have hv2_f0 : r₂.1.virtAt arr₂ false 0 = arr 0 := (hv2 false 0 (by decide)).trans hv1new
  have hv2_t0 : r₂.1.virtAt arr₂ true 0 = arr₁ 1 := hv2new.trans (congrArg arr₁ h1ti)
  obtain ⟨_, _, _, _, _, _, hsw1_lt, _⟩ :=
    PagePairState.stepAppend_spec.{0} emptyArena_wellBalanced false
  have harr₁_1 : arr₁ 1 = arr 1 := by
    have aux : ∀ (sws : List PhysSwap) (f : ℕ → ℕ), (∀ sw ∈ sws, sw.p₁ < 1 ∧ sw.p₂ < 1) →
        applySwaps sws f 1 = f 1 := by
      intro sws
      induction sws with
      | nil => exact fun _ _ => rfl
      | cons sw tl ih =>
        intro f hall
        have h0 := hall sw List.mem_cons_self
        rw [applySwaps_cons, ih (sw.apply f) (fun x hx => hall x (List.mem_cons_of_mem sw hx))]
        exact PhysSwap.apply_of_ne sw f (by omega) (by omega)
    exact aux r₁.2 arr hsw1_lt
  have hv2_t0' : r₂.1.virtAt arr₂ true 0 = arr 1 := hv2_t0.trans harr₁_1
  exact ⟨hw4, h4f', h4t', h4ti, hlen1, hlen2, hlen3, hlen4,
    hv1new, hv2_f0, hv2_t0', (hv3 true 0 (by decide)).trans hv2_t0'⟩

def wrapArena : PagePairState :=
  mkLinearTailArena 32 6 3 87 41 100 110
    (fun | false, vp => vp | true, vp => 6 + vp)
    (fun P => 6 ≤ P)
    (fun P => if 6 ≤ P then P - 6 else P)
    .idle

theorem wrapArena_wrapped_coords :
    wrapArena.ringSlot false 50 = 22 ∧
    wrapArena.ringSlot true 30 = 12 ∧
    wrapArena.tailPhys false 50 = 338 ∧
    wrapArena.tailPhys true 30 = 405 ∧
    wrapArena.toPhys false 242 = 338 ∧
    wrapArena.toPhys true 126 = 405 ∧
    wrapArena.totalItems = 416 := by
  decide

theorem wrapArena_wellBalanced : wrapArena.WellBalanced where
  valid := mkLinearTailArena_valid (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun s vp hvp => by cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] at hvp ⊢ <;> omega)
    (fun s vp hvp => by
      cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] at hvp ⊢
      · have h6 : ¬(6 ≤ vp) := by omega
        simp [h6]
      · have h6 : 6 ≤ 6 + vp := by omega
        simp [h6])
    (fun P hP => by
      by_cases h6 : 6 ≤ P
      · simp [h6]
        omega
      · simp [h6]
        omega)
  pageSize_ge := by decide
  jobValid := trivial
  slack_le := Nat.zero_le 16
  pot_bound := by
    rw [ite_eq_left (show wrapArena.job = .idle from rfl)]
    unfold PagePairState.phi PagePairState.dev wrapArena mkLinearTailArena
    decide
  side_bound := trivial

theorem wrapArena_append_pop_spec (arr : ℕ → ℕ) :
    let r₁ := wrapArena.stepAppend false
    let r₂ := r₁.1.stepPopBack true
    let arr₁ := applySwaps r₁.2 arr
    let arr₂ := applySwaps r₂.2 arr₁
    r₂.1.WellBalanced ∧
    r₂.1.virtLen false = 280 ∧
    r₂.1.virtLen true = 136 ∧
    r₂.1.virtLen false + r₂.1.virtLen true = r₂.1.totalItems ∧
    r₁.2.length ≤ 16 ∧ r₂.2.length ≤ 17 ∧
    r₂.1.virtAt arr₂ false 279 = arr 416 ∧
    r₂.1.virtAt arr₂ false 242 = wrapArena.virtAt arr false 242 ∧
    r₂.1.virtAt arr₂ true 126 = wrapArena.virtAt arr true 126 := by
  obtain ⟨hw2, h2f, h2t, htot, hlen1, hlen2, hnew, hvf, hvt⟩ :=
    stepAppendFalse_then_stepPopBackTrue wrapArena_wellBalanced rfl rfl (by decide) arr
  exact ⟨hw2, h2f, h2t, htot, hlen1, hlen2, hnew, hvf 242 (by decide), hvt 126 (by decide)⟩

def threePageOf (pFalse1 pTrue0 : ℕ) : Bool → ℕ → ℕ
  | false, 0 => 0
  | false, _ => pFalse1
  | true, _ => pTrue0

private theorem threePage_valid {r₀ r₁ : ℕ} {job : PageJob} {pFalse1 pTrue0 : ℕ}
    (hswap : (pFalse1 = 2 ∧ pTrue0 = 1) ∨ (pFalse1 = 1 ∧ pTrue0 = 2))
    (hr₀ : r₀ < 128) (hr₁ : r₁ < 128) :
    (mkLinearTailArena 32 2 1 r₀ r₁ 0 0 (threePageOf pFalse1 pTrue0)
      (fun P => P = pTrue0) (fun P => if P = pFalse1 then 1 else 0) job).Valid :=
  mkLinearTailArena_valid (by decide) hr₀ hr₁ (by decide) (by decide)
    (fun s vp hvp => by
      rcases hswap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] at hvp
      · have : vp = 0 ∨ vp = 1 := by omega
        rcases this with rfl | rfl <;> decide
      · exact (by decide : 1 < 2 + 1)
      · have : vp = 0 ∨ vp = 1 := by omega
        rcases this with rfl | rfl <;> decide
      · exact (by decide : 2 < 2 + 1))
    (fun s vp hvp => by
      rcases hswap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] at hvp
      · have : vp = 0 ∨ vp = 1 := by omega
        rcases this with rfl | rfl <;> decide
      · have : vp = 0 := by omega
        subst this
        decide
      · have : vp = 0 ∨ vp = 1 := by omega
        rcases this with rfl | rfl <;> decide
      · have : vp = 0 := by omega
        subst this
        decide)
    (fun P hP => by
      rcases hswap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        (have : P = 0 ∨ P = 1 ∨ P = 2 := by omega) <;>
        (rcases this with rfl | rfl | rfl <;> decide))

def initArena : PagePairState :=
  mkLinearTailArena 32 2 1 87 41 0 0 (threePageOf 2 1)
    (fun P => P = 1) (fun P => if P = 2 then 1 else 0) .idle

theorem initArena_wellBalanced : initArena.WellBalanced where
  valid := threePage_valid (Or.inl ⟨rfl, rfl⟩) (by decide) (by decide)
  pageSize_ge := by decide
  jobValid := trivial
  slack_le := Nat.zero_le 16
  pot_bound := by
    rw [ite_eq_left (show initArena.job = .idle from rfl)]
    unfold PagePairState.phi PagePairState.dev initArena mkLinearTailArena
    decide
  side_bound := trivial

def promMidArena : PagePairState :=
  { initArena with job := .promote false 12 }

theorem promMidArena_wellBalanced : promMidArena.WellBalanced where
  valid := threePage_valid (Or.inl ⟨rfl, rfl⟩) (by decide) (by decide)
  pageSize_ge := by decide
  jobValid := ⟨by decide, by decide, fun u hu =>
    mkLinearTailArena_tailPhys_false (by decide) (by omega)⟩
  slack_le := Nat.zero_le 16
  pot_bound := by
    rw [ite_eq_right (by rintro ⟨⟩)]
    unfold PagePairState.phi PagePairState.dev PagePairState.remTicks promMidArena initArena
      mkLinearTailArena
    decide
  side_bound := by
    unfold PagePairState.ActiveSideBound PagePairState.remTicks promMidArena initArena
      mkLinearTailArena
    decide

theorem promMidArena_step_spec (arr : ℕ → ℕ) :
    let r₁ := promMidArena.stepAppend false
    let r₂ := r₁.1.stepPopBack true
    let arr₁ := applySwaps r₁.2 arr
    let arr₂ := applySwaps r₂.2 arr₁
    r₂.1.WellBalanced ∧
    r₂.1.virtLen false = 152 ∧
    r₂.1.virtLen true = 72 ∧
    r₁.2.length ≤ 16 ∧ r₂.2.length ≤ 17 ∧
    r₂.1.virtAt arr₂ false 151 = arr 224 ∧
    r₂.1.virtAt arr₂ false 64 = promMidArena.virtAt arr false 64 ∧
    r₂.1.virtAt arr₂ true 32 = promMidArena.virtAt arr true 32 := by
  obtain ⟨hw2, h2f, h2t, _, hlen1, hlen2, hnew, hvf, hvt⟩ :=
    stepAppendFalse_then_stepPopBackTrue promMidArena_wellBalanced rfl rfl (by decide) arr
  exact ⟨hw2, h2f, h2t, hlen1, hlen2, hnew, hvf 64 (by decide), hvt 32 (by decide)⟩

def demSwapMidArena : PagePairState :=
  mkLinearTailArena 32 2 1 87 40 0 0 (threePageOf 2 1)
    (fun P => P = 1) (fun P => if P = 2 then 1 else 0) (.demoteSwap true 1)

theorem demSwapMidArena_wellBalanced : demSwapMidArena.WellBalanced where
  valid := threePage_valid (Or.inl ⟨rfl, rfl⟩) (by decide) (by decide)
  pageSize_ge := by decide
  jobValid := ⟨by decide, by decide, by decide⟩
  slack_le := Nat.zero_le 16
  pot_bound := by
    rw [ite_eq_right (by rintro ⟨⟩)]
    unfold PagePairState.phi PagePairState.dev PagePairState.remTicks demSwapMidArena
      mkLinearTailArena
    decide
  side_bound := by
    unfold PagePairState.ActiveSideBound PagePairState.remTicks demSwapMidArena mkLinearTailArena
    decide

theorem demSwapMidArena_effPage_and_stepPopBack (arr : ℕ → ℕ) :
    let res := demSwapMidArena.stepPopBack true
    demSwapMidArena.effPage 1 0 = 2 ∧
    demSwapMidArena.effPage 2 0 = 1 ∧
    demSwapMidArena.effPage 1 1 = 1 ∧
    demSwapMidArena.effPage (demSwapMidArena.effPage 1 0) 0 = 1 ∧
    res.1.WellBalanced ∧
    res.1.virtLen false = 151 ∧
    res.1.virtLen true = 71 ∧
    res.2.length ≤ 17 ∧
    res.1.virtAt (applySwaps res.2 arr) true 0 = demSwapMidArena.virtAt arr true 0 ∧
    res.1.virtAt (applySwaps res.2 arr) false 40 = demSwapMidArena.virtAt arr false 40 := by
  dsimp only
  obtain ⟨hw', hf', ht', hlen, hv⟩ :=
    stepPopBack_step_summary (side := true) demSwapMidArena_wellBalanced rfl rfl (by decide) arr
  exact ⟨by decide, by decide, by decide, PagePairState.effPage_involutive _ 1 0,
    hw', hf', ht', hlen, hv true 0 (by decide), hv false 40 (by decide)⟩

def demBuildBase : PagePairState :=
  mkLinearTailArena 32 2 1 87 40 0 0 (threePageOf 1 2)
    (fun P => P = 2) (fun P => if P = 1 then 1 else 0) .idle

private theorem demBuildBase_valid : demBuildBase.Valid :=
  threePage_valid (Or.inr ⟨rfl, rfl⟩) (by decide) (by decide)

def demBuildMidArena : PagePairState :=
  overlayDemoteBuild demBuildBase true 12

theorem demBuildMidArena_wellBalanced : demBuildMidArena.WellBalanced where
  valid := overlayDemoteBuild_valid demBuildBase_valid (by decide) (by decide) (by decide)
    (by decide)
  pageSize_ge := by decide
  jobValid := ⟨by decide, by decide, rfl, by decide, by decide,
    overlayDemoteBuild_staged demBuildBase_valid (by decide)⟩
  slack_le := Nat.zero_le 16
  pot_bound := by
    rw [ite_eq_right (by rintro ⟨⟩)]
    unfold PagePairState.phi PagePairState.dev PagePairState.remTicks demBuildMidArena
      overlayDemoteBuild demBuildBase mkLinearTailArena
    decide
  side_bound := by
    unfold PagePairState.ActiveSideBound PagePairState.remTicks demBuildMidArena overlayDemoteBuild
      demBuildBase mkLinearTailArena
    decide

theorem demBuildMidArena_step_spec (arr : ℕ → ℕ) :
    let r₁ := demBuildMidArena.stepAppend false
    let r₂ := r₁.1.stepPopBack true
    let arr₁ := applySwaps r₁.2 arr
    let arr₂ := applySwaps r₂.2 arr₁
    r₂.1.WellBalanced ∧
    r₂.1.virtLen false = 152 ∧
    r₂.1.virtLen true = 71 ∧
    r₁.2.length ≤ 16 ∧ r₂.2.length ≤ 17 ∧
    r₂.1.virtAt arr₂ false 151 = arr 223 ∧
    r₂.1.virtAt arr₂ false 40 = demBuildMidArena.virtAt arr false 40 ∧
    r₂.1.virtAt arr₂ true 5 = demBuildMidArena.virtAt arr true 5 := by
  obtain ⟨hw2, h2f, h2t, _, hlen1, hlen2, hnew, hvf, hvt⟩ :=
    stepAppendFalse_then_stepPopBackTrue demBuildMidArena_wellBalanced rfl rfl (by decide) arr
  exact ⟨hw2, h2f, h2t, hlen1, hlen2, hnew, hvf 40 (by decide), hvt 5 (by decide)⟩

theorem chained_stepAppend_stepPopBack_spec (arr : ℕ → ℕ) :
    let r₁ := initArena.stepAppend false
    let r₂ := r₁.1.stepPopBack true
    let r₃ := r₂.1.stepAppend true
    let r₄ := r₃.1.stepPopBack false
    let arr₁ := applySwaps r₁.2 arr
    let arr₂ := applySwaps r₂.2 arr₁
    let arr₃ := applySwaps r₃.2 arr₂
    let arr₄ := applySwaps r₄.2 arr₃
    r₄.1.WellBalanced ∧
    r₄.1.virtLen false = 151 ∧
    r₄.1.virtLen true = 73 ∧
    r₄.1.virtLen false + r₄.1.virtLen true = r₄.1.totalItems ∧
    r₁.2.length ≤ 16 ∧ r₂.2.length ≤ 17 ∧ r₃.2.length ≤ 16 ∧ r₄.2.length ≤ 17 ∧
    r₁.1.virtAt arr₁ false 151 = arr 224 ∧
    r₂.1.virtAt arr₂ false 151 = arr 224 ∧
    r₃.1.virtAt arr₃ false 151 = arr 224 ∧
    r₄.1.virtAt arr₄ false 64 = initArena.virtAt arr false 64 ∧
    r₄.1.virtAt arr₄ true 32 = initArena.virtAt arr true 32 := by
  intro r₁ r₂ r₃ r₄ arr₁ arr₂ arr₃ arr₄
  obtain ⟨hw1, h1f, h1t, hlen1, hv1, hv1new⟩ :=
    stepAppend_step_summary (side := false) initArena_wellBalanced rfl rfl arr
  have h1f' : r₁.1.virtLen false = 152 := h1f
  have h1t' : r₁.1.virtLen true = 73 := h1t
  obtain ⟨hw2, h2f, h2t, hlen2, hv2⟩ :=
    stepPopBack_step_summary (side := true) hw1 h1f' h1t' (by decide) arr₁
  have h2f' : r₂.1.virtLen false = 152 := h2f
  have h2t' : r₂.1.virtLen true = 72 := h2t
  obtain ⟨hw3, h3f, h3t, hlen3, hv3, _⟩ :=
    stepAppend_step_summary (side := true) hw2 h2f' h2t' arr₂
  have h3f' : r₃.1.virtLen false = 152 := h3f
  have h3t' : r₃.1.virtLen true = 73 := h3t
  obtain ⟨hw4, h4f, h4t, hlen4, hv4⟩ :=
    stepPopBack_step_summary (side := false) hw3 h3f' h3t' (by decide) arr₃
  have h151_1 : r₁.1.virtAt arr₁ false 151 = arr 224 := hv1new
  have h151_2 : r₂.1.virtAt arr₂ false 151 = arr 224 :=
    (hv2 false 151 (by decide)).trans h151_1
  have h151_3 : r₃.1.virtAt arr₃ false 151 = arr 224 :=
    (hv3 false 151 (by decide)).trans h151_2
  exact ⟨hw4, h4f, h4t, rfl, hlen1, hlen2, hlen3, hlen4,
    h151_1, h151_2, h151_3,
    (hv4 false 64 (by decide)).trans
      ((hv3 false 64 (by decide)).trans
        ((hv2 false 64 (by decide)).trans (hv1 false 64 (by decide)))),
    (hv4 true 32 (by decide)).trans
      ((hv3 true 32 (by decide)).trans
        ((hv2 true 32 (by decide)).trans (hv1 true 32 (by decide))))⟩

end CslibFrontierTests.DataStructure.ResizableIncrementalRebuild
