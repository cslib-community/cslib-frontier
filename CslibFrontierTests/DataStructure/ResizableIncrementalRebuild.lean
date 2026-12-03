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

Concrete `decide` boundary tests, non-vacuity `WellBalanced` state witnesses across idle, wrapped,
and active `PageJob` regimes, and a plain-import specification smoke check for
`CslibFrontier.DataStructure.CircularWindow` and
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

def promMidArena : PagePairState :=
  mkLinearTailArena 32 2 1 87 41 0 0 (threePageOf 2 1)
    (fun P => P = 1) (fun P => if P = 2 then 1 else 0) (.promote false 12)

theorem promMidArena_wellBalanced : promMidArena.WellBalanced where
  valid := threePage_valid (Or.inl ⟨rfl, rfl⟩) (by decide) (by decide)
  pageSize_ge := by decide
  jobValid := ⟨by decide, by decide, fun u hu =>
    mkLinearTailArena_tailPhys_false (by decide) (by omega)⟩
  slack_le := Nat.zero_le 16
  pot_bound := by
    rw [ite_eq_right (by rintro ⟨⟩)]
    unfold PagePairState.phi PagePairState.dev PagePairState.remTicks promMidArena mkLinearTailArena
    decide
  side_bound := by
    unfold PagePairState.ActiveSideBound PagePairState.remTicks promMidArena mkLinearTailArena
    decide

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

theorem demSwapMidArena_effPage_concrete :
    demSwapMidArena.effPage 1 0 = 2 ∧
    demSwapMidArena.effPage 2 0 = 1 ∧
    demSwapMidArena.effPage 1 1 = 1 := by
  decide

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

theorem stepAppend_stepPopBack_smoke (arr : ℕ → ℕ) :
    let r₁ := wrapArena.stepAppend false
    let r₂ := r₁.1.stepPopBack true
    r₂.1.WellBalanced ∧ r₁.2.length ≤ 16 ∧ r₂.2.length ≤ 17 ∧
      r₂.1.virtAt (applySwaps r₂.2 (applySwaps r₁.2 arr)) false 279 = arr 416 := by
  obtain ⟨hw₁, _, hvl₁_f, hvl₁_o, _, hlen₁, _, hv₁⟩ :=
    PagePairState.stepAppend_spec wrapArena_wellBalanced false
  have hpos₁ : 0 < (wrapArena.stepAppend false).1.virtLen true := by
    rw [hvl₁_o true (by decide)]; decide
  obtain ⟨hw₂, _, _, hvl₂_o, _, hlen₂, _, hv₂⟩ := PagePairState.stepPopBack_spec hw₁ hpos₁
  have h279 : 279 < (wrapArena.stepAppend false).1.virtLen false := by rw [hvl₁_f]; decide
  refine ⟨hw₂, hlen₁, hlen₂, ?_⟩
  rw [hv₂ _ false 279 ((hvl₂_o false (by decide)).symm ▸ h279)]
  exact (hv₁ arr false 279 h279).trans (by rw [ite_eq_left ⟨rfl, rfl⟩]; rfl)

end CslibFrontierTests.DataStructure.ResizableIncrementalRebuild
