/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.WordRAM.Resizable.PageUnperm

/-!
# Deamortized 4-Stage Page-Arena Unpermutation Tests

Concrete witnesses, negative/edge-case tests, concurrent update and slack-recovery tests, and
plain-import specification smoke tests for
`CslibFrontier.DataStructure.WordRAM.Resizable.PageUnperm`.
-/

@[expose] public section

namespace CslibFrontierTests.DataStructure.ResizablePageUnperm

open Cslib.DataStructure
open Cslib.DataStructure.WordRAM.Resizable
open PageUnpermState

/-! ## Parameterized Arena and State Witnesses -/

def swap01 (n : ℕ) : ℕ :=
  if n = 0 then 1 else if n = 1 then 0 else n

private theorem swap01_involutive : ∀ n, swap01 (swap01 n) = n
  | 0 | 1 | _ + 2 => rfl

def mkTrueArena (q r head : ℕ) (swapPages : Bool)
    (tailFn invTail : ℕ → ℕ) (job : PageJob) : PagePairState where
  pageSize := 32
  fullPages := fun | false => 0 | true => q
  tailCount := fun | false => 0 | true => r
  tailHead := fun | false => 0 | true => head
  pageOf := fun | false, _ => 0 | true, vp => if swapPages then swap01 vp else vp
  ownerSide := fun _ => true
  ownerVp := fun P => if swapPages then swap01 P else P
  tailRes := fun _ k => tailFn (circOffset 128 head k) % 256
  tailOwnerSide := fun _ => true
  tailOwnerRing := fun res => (head + invTail (denseOfCirc 256 (q * 32) res)) % 128
  job := job

private theorem mkTrueArena_tailPhys {q r head : ℕ} {swapPages : Bool}
    {tailFn invTail : ℕ → ℕ} {job : PageJob}
    (hr : r < 128) (htail_range : ∀ t < r, q * 32 ≤ tailFn t ∧ tailFn t < q * 32 + r)
    {t : ℕ} (ht : t < r) :
    (mkTrueArena q r head swapPages tailFn invTail job).tailPhys true t = tailFn t := by
  have htr := htail_range t ht
  unfold PagePairState.tailPhys PagePairState.ringSlot PagePairState.totalPages mkTrueArena
  dsimp only
  rw [Nat.zero_add, show 4 * 32 = 128 by rfl, show 8 * 32 = 256 by rfl,
    circOffset_add_mod (M := 128) (base := head) (t := t) (by omega)]
  exact denseOfCirc_mod_self (M := 256) (base := q * 32) (d := tailFn t) htr.1 (by omega)

private theorem mkTrueArena_valid {q r head : ℕ} {swapPages : Bool}
    {tailFn invTail : ℕ → ℕ} {job : PageJob}
    (hr : r < 128) (hhead : head < 128) (hswap : swapPages = true → 2 ≤ q)
    (htail_range : ∀ t < r, q * 32 ≤ tailFn t ∧ tailFn t < q * 32 + r)
    (hleft : ∀ t < r, invTail (tailFn t) = t)
    (hright : ∀ p, q * 32 ≤ p → p < q * 32 + r → invTail p < r ∧ tailFn (invTail p) = p) :
    (mkTrueArena q r head swapPages tailFn invTail job).Valid where
  pageSize_pos := show 0 < 32 by decide
  tailCount_lt := fun s => by
    cases s
    · exact show 0 < 4 * 32 by decide
    · exact hr
  tailHead_lt := fun s => by
    cases s
    · exact show 0 < 4 * 32 by decide
    · exact hhead
  page_lt := fun s vp hvp => by
    cases s
    · exact absurd hvp (Nat.not_lt_zero _)
    · dsimp only [mkTrueArena, PagePairState.totalPages, swap01] at hvp ⊢
      cases swapPages
      · simpa only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] using hvp
      · have hq := hswap rfl
        simp only [↓reduceIte, Nat.zero_add]
        split_ifs <;> omega
  owner_pageOf := fun s vp hvp => by
    cases s
    · exact absurd hvp (Nat.not_lt_zero _)
    · dsimp only [mkTrueArena] at hvp ⊢
      refine ⟨rfl, ?_⟩
      cases swapPages
      · simp
      · simpa only [↓reduceIte] using swap01_involutive vp
  pageOf_owner := fun P hP => by
    dsimp only [mkTrueArena, PagePairState.totalPages] at hP ⊢
    rw [Nat.zero_add] at hP
    cases swapPages
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨hP, trivial⟩
    · have hq := hswap rfl
      simp only [↓reduceIte]
      refine ⟨?_, swap01_involutive P⟩
      unfold swap01
      split_ifs <;> omega
  tailRes_lt := fun s t ht => by
    cases s
    · exact absurd ht (Nat.not_lt_zero _)
    · exact Nat.mod_lt _ (by decide)
  tail_lt := fun s t ht => by
    cases s
    · exact absurd ht (Nat.not_lt_zero _)
    · dsimp only [mkTrueArena] at ht
      change (mkTrueArena q r head swapPages tailFn invTail job).tailPhys true t <
        0 * 32 + 0 + (q * 32 + r)
      rw [mkTrueArena_tailPhys hr htail_range ht]
      have := (htail_range t ht).2
      omega
  owner_tail := fun s t ht => by
    cases s
    · exact absurd ht (Nat.not_lt_zero _)
    · dsimp only [mkTrueArena, PagePairState.ringSlot] at ht ⊢
      have htr := htail_range t ht
      rw [show 4 * 32 = 128 by rfl,
        circOffset_add_mod (M := 128) (base := head) (t := t) (by omega),
        denseOfCirc_mod_self (M := 256) (base := q * 32) (d := tailFn t) htr.1 (by omega),
        hleft t ht]
      exact ⟨rfl, rfl⟩
  tail_owner := fun p hlo hhi => by
    dsimp only [mkTrueArena, PagePairState.totalPages, PagePairState.totalItems,
      PagePairState.virtLen] at hlo hhi ⊢
    have hp_lo : q * 32 ≤ p := by omega
    have hp_hi : p < q * 32 + r := by omega
    obtain ⟨hinv_lt, hinv_eq⟩ := hright p hp_lo hp_hi
    rw [show 8 * 32 = 256 by rfl, show 4 * 32 = 128 by rfl,
      denseOfCirc_mod_self (M := 256) (base := q * 32) (d := p) hp_lo (by omega),
      circOffset_add_mod (M := 128) (base := head) (t := invTail p) (by omega)]
    refine ⟨Nat.mod_lt _ (by decide), hinv_lt, ?_⟩
    simpa only [mkTrueArena] using
      (mkTrueArena_tailPhys (q := q) (r := r) (head := head) (swapPages := swapPages)
        (tailFn := tailFn) (invTail := invTail) (job := job) hr htail_range hinv_lt).trans hinv_eq

private theorem mkTrueArena_idle_wb {q r head : ℕ} {swapPages : Bool}
    {tailFn invTail : ℕ → ℕ}
    (hv : (mkTrueArena q r head swapPages tailFn invTail .idle).Valid)
    (hpot : 16 * PagePairState.dev 32 q r ≤ 760) :
    (mkTrueArena q r head swapPages tailFn invTail .idle).WellBalanced where
  valid := hv
  pageSize_ge := show 32 ≤ 32 by decide
  jobValid := trivial
  slack_le := Nat.zero_le 16
  pot_bound := by
    unfold PagePairState.phi mkTrueArena
    simp only [↓reduceIte]
    have h0 : PagePairState.dev 32 0 0 = 0 := by decide
    rw [h0]
    omega
  side_bound := trivial

def emptyArena : PagePairState :=
  mkTrueArena 0 0 0 false id id .idle

theorem emptyArena_wellBalanced : emptyArena.WellBalanced :=
  mkTrueArena_idle_wb
    (mkTrueArena_valid (by decide) (by decide) (by decide)
      (fun _ h => absurd h (Nat.not_lt_zero _)) (fun _ h => absurd h (Nat.not_lt_zero _))
      (fun _ hlo hhi => by omega))
    (by decide)

def startArena : PagePairState :=
  mkTrueArena 2 88 0 true
    (fun t => if t < 32 then 64 + t else 151 - (t - 32))
    (fun p => if p < 96 then p - 64 else 32 + (151 - p))
    (.promote true 32)

theorem startArena_valid : startArena.Valid :=
  mkTrueArena_valid (by decide) (by decide) (fun _ => by decide)
    (fun t ht => by split_ifs <;> omega)
    (fun t ht => by split_ifs <;> omega)
    (fun p hlo hhi => by split_ifs <;> omega)

theorem startArena_wellBalanced : startArena.WellBalanced where
  valid := startArena_valid
  pageSize_ge := by decide
  jobValid := ⟨le_rfl, by decide, fun u hu => by
    rw [startArena,
      mkTrueArena_tailPhys (by decide) (fun t ht => by split_ifs <;> omega) (by omega),
      ite_eq_left hu]
    rfl⟩
  slack_le := Nat.zero_le 16
  pot_bound := by
    rw [ite_eq_right (by rintro ⟨⟩)]
    unfold PagePairState.phi PagePairState.dev PagePairState.remTicks startArena mkTrueArena
    decide
  side_bound := by
    unfold PagePairState.ActiveSideBound PagePairState.remTicks startArena mkTrueArena
    decide

def idleArena : PagePairState :=
  mkTrueArena 3 56 32 true (fun t => 151 - t) (fun p => 151 - p) .idle

theorem idleArena_valid : idleArena.Valid :=
  mkTrueArena_valid (by decide) (by decide) (fun _ => by decide)
    (fun _ ht => by omega) (fun _ ht => by omega) (fun _ hlo hhi => by omega)

theorem idleArena_wellBalanced : idleArena.WellBalanced :=
  mkTrueArena_idle_wb idleArena_valid (by decide)

def idPagesArena : PagePairState :=
  mkTrueArena 3 56 32 false (fun t => 151 - t) (fun p => 151 - p) .idle

theorem idPagesArena_valid : idPagesArena.Valid :=
  mkTrueArena_valid (by decide) (by decide) (by decide)
    (fun _ ht => by omega) (fun _ ht => by omega) (fun _ hlo hhi => by omega)

theorem idPagesArena_wellBalanced : idPagesArena.WellBalanced :=
  mkTrueArena_idle_wb idPagesArena_valid (by decide)

def idFullArena : PagePairState :=
  mkTrueArena 3 56 32 false (fun t => 96 + t) (fun p => p - 96) .idle

theorem idFullArena_valid : idFullArena.Valid :=
  mkTrueArena_valid (by decide) (by decide) (by decide)
    (fun _ ht => by omega) (fun _ ht => by omega) (fun _ hlo hhi => by omega)

theorem idFullArena_wellBalanced : idFullArena.WellBalanced :=
  mkTrueArena_idle_wb idFullArena_valid (by decide)

def wrapArena : PagePairState :=
  mkTrueArena 7 48 100 true (fun t => 271 - t) (fun p => 271 - p) .idle

theorem wrapArena_valid : wrapArena.Valid :=
  mkTrueArena_valid (by decide) (by decide) (fun _ => by decide)
    (fun _ ht => by omega) (fun _ ht => by omega) (fun _ hlo hhi => by omega)

theorem wrapArena_wellBalanced : wrapArena.WellBalanced :=
  mkTrueArena_idle_wb wrapArena_valid (by decide)

def activeMigArena : PagePairState where
  pageSize := 32
  fullPages := fun _ => 0
  tailCount := fun _ => 1
  tailHead := fun _ => 0
  pageOf := fun _ _ => 0
  ownerSide := fun _ => true
  ownerVp := fun _ => 0
  tailRes := fun s _ => if s then 1 else 0
  tailOwnerSide := fun res => res = 1
  tailOwnerRing := fun _ => 0
  job := .idle

theorem activeMigArena_valid : activeMigArena.Valid where
  pageSize_pos := by decide
  tailCount_lt := fun s => by cases s <;> decide
  tailHead_lt := fun s => by cases s <;> decide
  page_lt := fun _ _ h => absurd h (Nat.not_lt_zero _)
  owner_pageOf := fun _ _ h => absurd h (Nat.not_lt_zero _)
  pageOf_owner := fun _ h => absurd h (Nat.not_lt_zero _)
  tailRes_lt := fun s _ _ => by
    dsimp only [activeMigArena]
    cases s <;> decide
  tail_lt := fun s t ht => by
    cases s <;> dsimp only [activeMigArena] at ht <;>
      cases (show t = 0 by omega) <;> decide
  owner_tail := fun s t ht => by
    cases s <;> dsimp only [activeMigArena] at ht <;>
      cases (show t = 0 by omega) <;> decide
  tail_owner := fun p hlo hhi => by
    change 0 ≤ p at hlo
    change p < 2 at hhi
    rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;> decide

theorem activeMigArena_wellBalanced : activeMigArena.WellBalanced where
  valid := activeMigArena_valid
  pageSize_ge := by decide
  jobValid := trivial
  slack_le := Nat.zero_le 16
  pot_bound := by
    unfold PagePairState.phi PagePairState.dev activeMigArena
    simp only [↓reduceIte]
    decide
  side_bound := trivial

private theorem mkActiveValid {u : PageUnpermState}
    (hwb : u.st.WellBalanced) (hph : 0 < u.cleanPhase ∧ u.cleanPhase ≤ 4)
    (hoff0 : u.cleanPhase ≠ 2 → u.cleanOff = 0)
    (hf0 : u.st.fullPages false = 0) (ht0 : u.st.tailCount false = 0)
    (hj : 2 ≤ u.cleanPhase → u.st.job = .idle)
    (hpref : ∀ vp < (if u.cleanPhase ≤ 2 then u.cleanVp else u.st.fullPages true),
      u.st.pageOf true vp = vp)
    (hvp12 : 0 < u.cleanPhase → u.cleanPhase ≤ 2 → u.cleanVp ≤ u.st.fullPages true)
    (hp2p : u.cleanPhase = 2 → 0 < u.cleanOff →
      u.cleanVp < u.st.fullPages true ∧ u.cleanOff ≤ u.st.pageSize ∧
      u.st.pageOf true u.cleanVp ≠ u.cleanVp)
    (hp3 : u.cleanPhase = 3 →
      u.cleanVp ≤ u.st.tailCount true ∧
      ∀ t < u.cleanVp, u.st.tailPhys true t = u.st.fullPages true * u.st.pageSize + t)
    (hp4 : u.cleanPhase = 4 →
      ∀ idx < u.st.virtLen true, u.toPhys true idx = idx) :
    u.Valid where
  valid := hwb.valid
  pageSize_ge := hwb.pageSize_ge
  phase_le := hph.2
  slack_le := Nat.zero_le 24
  cleanOff_zero := hoff0
  wb_boundary := fun _ => hwb
  src_empty := fun _ => ⟨hf0, ht0⟩
  job_idle := hj
  prefix_fixed := fun _ => hpref
  phase12_vp := hvp12
  phase2_pos := fun h2 ho => by
    obtain ⟨a, b, c⟩ := hp2p h2 ho
    have hpot : 16 * u.st.phi ≤ 24 * u.st.pageSize - 8 := by
      simpa [hj (by omega)] using hwb.pot_bound
    exact ⟨a, b, c, by omega⟩
  phase3_tail := fun h3 => by
    obtain ⟨a, b⟩ := hp3 h3
    have htc := hwb.valid.tailCount_lt true
    have hpot : 16 * u.st.phi ≤ 24 * u.st.pageSize - 8 := by
      simpa [hj (by omega)] using hwb.pot_bound
    exact ⟨a, b, by omega⟩
  phase4_id := hp4

private theorem mkPhase2MidValid {st : PagePairState} (hwb : st.WellBalanced)
    (hf0 : st.fullPages false = 0) (ht0 : st.tailCount false = 0)
    (hj : st.job = .idle) (hq : 0 < st.fullPages true) (hP : st.pageOf true 0 ≠ 0) :
    (⟨st, 2, 0, 1⟩ : PageUnpermState).Valid :=
  mkActiveValid hwb ⟨show 0 < 2 by decide, show 2 ≤ 4 by decide⟩ (fun h => absurd rfl h)
    hf0 ht0 (fun _ => hj) (fun _ h => absurd h (Nat.not_lt_zero _)) (fun _ _ => Nat.zero_le _)
    (fun _ _ => ⟨hq, Nat.le_trans (show 1 ≤ 32 by decide) hwb.pageSize_ge, hP⟩)
    (fun h => by cases h) (fun h => by cases h)

def uActiveMig : PageUnpermState := ofPagePair activeMigArena
def uPhase0 : PageUnpermState := ofPagePair startArena
def uPhase1 : PageUnpermState := ⟨startArena, 1, 0, 0⟩
def uPhase2Zero : PageUnpermState := ⟨idleArena, 2, 0, 0⟩
def uPhase2Mid : PageUnpermState := ⟨idleArena, 2, 0, 1⟩
def uPhase3 : PageUnpermState := ⟨idPagesArena, 3, 0, 0⟩
def uPhase4 : PageUnpermState := ⟨idFullArena, 4, 56, 0⟩
def uWrapMid : PageUnpermState := ⟨wrapArena, 2, 0, 1⟩

theorem uActiveMig_valid : uActiveMig.Valid := valid_ofPagePair activeMigArena_wellBalanced
theorem uPhase0_valid : uPhase0.Valid := valid_ofPagePair startArena_wellBalanced

theorem uPhase1_valid : uPhase1.Valid :=
  mkActiveValid startArena_wellBalanced ⟨by decide, by decide⟩ (fun _ => rfl) rfl rfl
    (fun h => absurd h (by decide)) (fun _ h => absurd h (Nat.not_lt_zero _))
    (fun _ _ => Nat.zero_le _) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)

theorem uPhase2Zero_valid : uPhase2Zero.Valid :=
  mkActiveValid idleArena_wellBalanced ⟨by decide, by decide⟩ (fun h => absurd rfl h) rfl rfl
    (fun _ => rfl) (fun _ h => absurd h (Nat.not_lt_zero _)) (fun _ _ => Nat.zero_le _)
    (fun _ h => absurd h (Nat.lt_irrefl 0)) (fun h => by cases h) (fun h => by cases h)

theorem uPhase2Mid_valid : uPhase2Mid.Valid :=
  mkPhase2MidValid idleArena_wellBalanced rfl rfl rfl (by decide) (by decide)

theorem uPhase3_valid : uPhase3.Valid :=
  mkActiveValid idPagesArena_wellBalanced ⟨by decide, by decide⟩ (fun _ => rfl) rfl rfl
    (fun _ => rfl) (fun _ _ => rfl) (fun _ h => absurd h (by decide)) (fun h => by cases h)
    (fun _ => ⟨Nat.zero_le _, fun _ ht => absurd ht (Nat.not_lt_zero _)⟩) (fun h => by cases h)

theorem uPhase4_valid : uPhase4.Valid :=
  mkActiveValid idFullArena_wellBalanced ⟨by decide, le_rfl⟩ (fun _ => rfl) rfl rfl
    (fun _ => rfl) (fun _ _ => rfl) (fun _ h => absurd h (by decide)) (fun h => by cases h)
    (fun h => by cases h)
    (fun _ idx hidx => by
      change idx < 152 at hidx
      unfold toPhys PagePairState.toPhysWith effCleanPage PagePairState.effPage uPhase4
      dsimp only [idFullArena, mkTrueArena]
      by_cases hlt : idx < 3 * 32
      · rw [ite_eq_left hlt, ite_eq_right (by decide : ¬(4 = 2 ∧ 0 < 0))]
        simp only [Bool.false_eq_true, ↓reduceIte]
        omega
      · rw [ite_eq_right hlt]
        change idFullArena.tailPhys true (idx - 3 * 32) = idx
        rw [idFullArena, mkTrueArena_tailPhys (by decide) (fun _ ht => by omega) (by omega)]
        omega)

theorem uWrapMid_valid : uWrapMid.Valid :=
  mkPhase2MidValid wrapArena_wellBalanced rfl rfl rfl (by decide) (by decide)

/-! ## Concrete Coordinate, Potential, and Rank Checks -/

theorem stage_witness_checks :
    uPhase0.toPhys true 0 = 32 ∧ uPhase0.toPhys true 32 = 0 ∧ uPhase0.toPhys true 96 = 151 ∧
    uPhase2Mid.effCleanPage 1 0 = 0 ∧ uPhase2Mid.effCleanPage 0 0 = 1 ∧
    uPhase2Mid.effCleanPage 1 1 = 1 ∧
    uPhase2Mid.toPhys true 0 = 0 ∧ uPhase2Mid.toPhys true 1 = 33 ∧
    uPhase2Mid.toPhys true 32 = 32 ∧
    uWrapMid.toPhys true 224 = 271 ∧ uWrapMid.toPhys true 252 = 243 ∧
    uWrapMid.toPhys true 271 = 224 ∧
    startArena.jobPot = 385 ∧
    uPhase0.unpermRank = 0 ∧ uPhase1.unpermRank = 969 ∧
    uPhase2Zero.unpermRank = 620 ∧ uPhase2Mid.unpermRank = 619 ∧
    uPhase3.unpermRank = 57 ∧ uPhase4.unpermRank = 0 := by
  simp only [uPhase0, uPhase1, uPhase2Zero, uPhase2Mid, uPhase3, uPhase4, uWrapMid, ofPagePair,
    toPhys, effCleanPage, unpermRank, PagePairState.jobPot, PagePairState.toPhysWith,
    PagePairState.effPage, PagePairState.tailPhys, PagePairState.ringSlot, PagePairState.totalPages,
    PagePairState.phi, PagePairState.dev, PagePairState.remTicks, startArena, idleArena,
    idPagesArena, idFullArena, wrapArena, mkTrueArena, swap01, reduceCtorEq, ↓reduceIte]
  decide

/-! ## Edge, Negative, Stage-Step, and End-to-End Unpermutation Tests -/

theorem edge_and_negative_cases :
    let uEmpty := (ofPagePair emptyArena).beginUnperm
    let rEmpty := iterSwaps unpermStep uEmpty.unpermRank uEmpty
    uActiveMig.beginUnperm = uActiveMig ∧
    uPhase1.beginUnperm = uPhase1 ∧
    uPhase4.beginUnperm = uPhase4 ∧
    uEmpty.Valid ∧ uEmpty.cleanPhase = 2 ∧ uEmpty.cleanVp = 0 ∧ uEmpty.cleanOff = 0 ∧
    uEmpty.unpermRank = 262 ∧ rEmpty.1.cleanPhase = 4 ∧
    uEmpty.unpermStep.1.unpermRank + 1 ≤ uEmpty.unpermRank ∧
    uActiveMig.unpermStep = (uActiveMig, []) ∧
    uPhase4.unpermStep = (uPhase4, []) ∧
    uPhase2Mid.toPhys true 0 < uPhase2Mid.st.totalItems ∧
    uPhase2Mid.toPhys true 0 ≠ uPhase2Mid.toPhys true 1 ∧
    uPhase1.unpermStep.1.unpermRank + 1 ≤ uPhase1.unpermRank ∧
    uPhase2Zero.unpermStep.1.unpermRank + 1 ≤ uPhase2Zero.unpermRank ∧
    uPhase2Mid.unpermStep.1.unpermRank + 1 ≤ uPhase2Mid.unpermRank ∧
    uWrapMid.unpermStep.1.unpermRank + 1 ≤ uWrapMid.unpermRank ∧
    uPhase3.unpermStep.1.unpermRank + 1 ≤ uPhase3.unpermRank := by
  dsimp only
  obtain ⟨_, hvE, heqE, _, _⟩ := beginUnperm_spec (valid_ofPagePair emptyArena_wellBalanced)
  have hEmptyEq : (ofPagePair emptyArena).beginUnperm = ⟨emptyArena, 2, 0, 0⟩ := by
    rw [heqE ⟨rfl, by decide⟩]
    simp [ofPagePair, emptyArena, mkTrueArena]
  have hphE : (ofPagePair emptyArena).beginUnperm.cleanPhase = 2 := by
    rw [hEmptyEq]
  have hrkE : (ofPagePair emptyArena).beginUnperm.unpermRank = 262 := by
    rw [hEmptyEq]
    simp only [unpermRank, PagePairState.jobPot, PagePairState.phi, PagePairState.dev,
      emptyArena, mkTrueArena, Nat.reduceEqDiff, Nat.reduceLeDiff, or_self, ↓reduceIte]
    decide
  obtain ⟨_, _, hreachE⟩ := runUnpermSteps_rank_le _ hvE (by omega)
  obtain ⟨_, _, _, hnoopMig, _⟩ := beginUnperm_spec uActiveMig_valid
  obtain ⟨_, _, _, hnoopP1, _⟩ := beginUnperm_spec uPhase1_valid
  obtain ⟨_, _, _, hnoopP4, _⟩ := beginUnperm_spec uPhase4_valid
  obtain ⟨_, _, _, _, _, _, _, _, hnoopMigStep⟩ := unpermStep_spec.{0} uActiveMig_valid
  obtain ⟨_, _, _, _, _, _, _, _, hnoopP4Step⟩ := unpermStep_spec.{0} uPhase4_valid
  refine ⟨hnoopMig (fun h => by
      have h1 : uActiveMig.st.virtLen false = 1 := by decide
      omega),
    hnoopP1 (by decide), hnoopP4 (by decide),
    hvE, hphE, by rw [hEmptyEq], by rw [hEmptyEq], hrkE, (hreachE le_rfl).1,
    unpermRank_lt_of_unpermStep hvE (by omega) (by omega),
    Prod.ext (hnoopMigStep (Or.inl rfl)).1 (hnoopMigStep (Or.inl rfl)).2,
    Prod.ext (hnoopP4Step (Or.inr rfl)).1 (hnoopP4Step (Or.inr rfl)).2,
    uPhase2Mid_valid.toPhys_lt (by decide),
    fun heq => by
      have h01 := (uPhase2Mid_valid.toPhys_inj (by decide) (by decide) heq).2
      omega,
    unpermRank_lt_of_unpermStep uPhase1_valid (by decide) (by decide),
    unpermRank_lt_of_unpermStep uPhase2Zero_valid (by decide) (by decide),
    unpermRank_lt_of_unpermStep uPhase2Mid_valid (by decide) (by decide),
    unpermRank_lt_of_unpermStep uWrapMid_valid (by decide) (by decide),
    unpermRank_lt_of_unpermStep uPhase3_valid (by decide) (by decide)⟩

theorem end_to_end_unpermutation (arr : ℕ → ℕ) :
    let uBeg := uPhase0.beginUnperm
    let rFin := iterSwaps unpermStep 969 uBeg
    let rP1 := uPhase1.unpermStep
    let rP2z := uPhase2Zero.unpermStep
    let rP2m := uPhase2Mid.unpermStep
    let rWrap := uWrapMid.unpermStep
    let rP3 := uPhase3.unpermStep
    uBeg = uPhase1 ∧ uBeg.unpermRank = 969 ∧
    rFin.1.Valid ∧ rFin.1.cleanPhase = 4 ∧ rFin.2.length ≤ 969 ∧
    (∀ idx < 152, rFin.1.toPhys true idx = idx) ∧
    (∀ idx < 152, rFin.1.virtAt (applySwaps rFin.2 arr) true idx =
      uPhase0.virtAt arr true idx) ∧
    rP1.1.Valid ∧ 0 < rP1.1.cleanPhase ∧ rP1.2.length ≤ 1 ∧
    rP1.1.virtAt (applySwaps rP1.2 arr) true 0 = uPhase1.virtAt arr true 0 ∧
    rP2z.1.Valid ∧ rP2z.2.length ≤ 1 ∧
    rP2z.1.virtAt (applySwaps rP2z.2 arr) true 0 = uPhase2Zero.virtAt arr true 0 ∧
    rP2m.1.Valid ∧ rP2m.2.length ≤ 1 ∧
    rP2m.1.virtAt (applySwaps rP2m.2 arr) true 1 = uPhase2Mid.virtAt arr true 1 ∧
    rWrap.1.Valid ∧ rWrap.2.length ≤ 1 ∧
    rWrap.1.virtAt (applySwaps rWrap.2 arr) true 252 = uWrapMid.virtAt arr true 252 ∧
    rP3.1.Valid ∧ rP3.2.length ≤ 1 ∧
    rP3.1.virtAt (applySwaps rP3.2 arr) true 96 = uPhase3.virtAt arr true 96 := by
  dsimp only
  obtain ⟨_, hvBeg, heqBeg, _, htpBeg⟩ := beginUnperm_spec uPhase0_valid
  have hBegEq : uPhase0.beginUnperm = uPhase1 := by
    rw [heqBeg ⟨rfl, by decide⟩]
    simp [uPhase0, uPhase1, ofPagePair, startArena, mkTrueArena]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hrkP1, _⟩ := stage_witness_checks
  have hrkBeg : uPhase0.beginUnperm.unpermRank = 969 := hBegEq.symm ▸ hrkP1
  obtain ⟨hv_f, _, _, _, hlen_f, _, hvirt_f⟩ := iterSwaps_spec unpermStep
    (fun w (_ : Unit) => w.Valid) id
    (fun w => w.st.pageSize) (fun w => w.st.virtLen) (fun w => w.st.totalItems)
    (fun w arr side idx => w.virtAt arr side idx)
    (fun h =>
      let ⟨a, _, b, c, d, e, f, g, _⟩ := unpermStep_spec h
      ⟨a, b, c, d, e, f, g⟩) 969 (i := ()) hvBeg
  have hposBeg : 0 < uPhase0.beginUnperm.cleanPhase := by
    rw [hBegEq]
    decide
  obtain ⟨_, _, hreach⟩ := runUnpermSteps_rank_le 969 hvBeg hposBeg
  obtain ⟨hph4, hid⟩ := hreach hrkBeg.le
  have hvlBeg : uPhase0.beginUnperm.st.virtLen true = 152 := by
    rw [hBegEq]
    decide
  obtain ⟨hv1, hpos1, _, _, _, hlen1, _, hvirt1, _⟩ := unpermStep_spec uPhase1_valid
  obtain ⟨hv2z, _, _, _, _, hlen2z, _, hvirt2z, _⟩ := unpermStep_spec uPhase2Zero_valid
  obtain ⟨hv2m, _, _, _, _, hlen2m, _, hvirt2m, _⟩ := unpermStep_spec uPhase2Mid_valid
  obtain ⟨hvw, _, _, _, _, hlenw, _, hvirtw, _⟩ := unpermStep_spec uWrapMid_valid
  obtain ⟨hv3, _, _, _, _, hlen3, _, hvirt3, _⟩ := unpermStep_spec uPhase3_valid
  refine ⟨hBegEq, hrkBeg, hv_f, hph4, hlen_f, fun idx hidx => hid idx (by omega),
    fun idx hidx => ?_,
    hv1, hpos1 (by decide), hlen1, hvirt1 arr true 0 (by decide),
    hv2z, hlen2z, hvirt2z arr true 0 (by decide),
    hv2m, hlen2m, hvirt2m arr true 1 (by decide),
    hvw, hlenw, hvirtw arr true 252 (by decide),
    hv3, hlen3, hvirt3 arr true 96 (by decide)⟩
  rw [hvirt_f arr true idx (by omega)]
  unfold virtAt
  rw [htpBeg true idx]

/-! ## Concurrent Update, Slack Recovery, and Post-Update Convergence Tests -/

theorem concurrent_boundary_and_drain_cases :
    let uEmpty := (ofPagePair emptyArena).beginUnperm
    let uDrain := (uActiveMig.popBackSlot false).1
    let uDrainBeg := uDrain.beginUnperm
    let uAppEmpty := ((ofPagePair emptyArena).appendSlot true).1
    (uEmpty.appendSlot true).1.InvWithSlack 24 ∧
    (iterSwaps unpermStep 512 (uEmpty.appendSlot true).1).1.Valid ∧
    uAppEmpty.Valid ∧ uAppEmpty.cleanPhase = 0 ∧
    uDrain.Valid ∧ uDrain.cleanPhase = 0 ∧
    0 < uDrainBeg.cleanPhase ∧ uDrainBeg.cleanPhase ≤ 2 ∧
    (uDrainBeg.appendSlot true).1.InvWithSlack 24 ∧
    (uDrainBeg.popBackSlot true).1.InvWithSlack 24 ∧
    uDrainBeg.unpermStep.1.unpermRank + 1 ≤ uDrainBeg.unpermRank := by
  dsimp only
  obtain ⟨_, hvE, heqE, _, _⟩ := beginUnperm_spec (valid_ofPagePair emptyArena_wellBalanced)
  have hEmptyEq : (ofPagePair emptyArena).beginUnperm = ⟨emptyArena, 2, 0, 0⟩ := by
    rw [heqE ⟨rfl, by decide⟩]
    simp [ofPagePair, emptyArena, mkTrueArena]
  have hphE : (ofPagePair emptyArena).beginUnperm.cleanPhase = 2 := by
    rw [hEmptyEq]
  have haE := (appendSlot_spec.{0} hvE (side := true) (fun _ => rfl) (by omega)).1
  have hrestE := runUnpermSteps_restores_valid haE
  rw [ite_eq_right (by omega : (ofPagePair emptyArena).beginUnperm.cleanPhase ≠ 0)] at haE
  obtain ⟨hvAppE, hph0AppE, _, _, _, _, _, _, _, _, _⟩ :=
    appendSlot_spec.{0} (valid_ofPagePair emptyArena_wellBalanced) (side := true)
      (fun _ => rfl) (by decide)
  have hph0E : (ofPagePair emptyArena).cleanPhase = 0 := rfl
  rw [ite_eq_left hph0E] at hvAppE
  obtain ⟨hvDrain, hph0Drain, _, _, _, hvlDrain, hvlDrainO, _, _, _, _⟩ :=
    popBackSlot_spec.{0} uActiveMig_valid (side := false) (by decide) (by decide)
  have hph0M : uActiveMig.cleanPhase = 0 := rfl
  rw [ite_eq_left hph0M] at hvDrain
  have hphDrain0 : (uActiveMig.popBackSlot false).1.cleanPhase = 0 := hph0Drain rfl
  have hvlDrain0 : (uActiveMig.popBackSlot false).1.st.virtLen false = 0 := by
    rw [hvlDrain]
    decide
  obtain ⟨hstDrainBeg, hvDrainBeg, heqDrainBeg, _, _⟩ := beginUnperm_spec hvDrain
  have hEqDB := heqDrainBeg ⟨hphDrain0, hvlDrain0⟩
  have hphDB : 0 < (uActiveMig.popBackSlot false).1.beginUnperm.cleanPhase ∧
      (uActiveMig.popBackSlot false).1.beginUnperm.cleanPhase ≤ 2 := by
    rw [hEqDB]
    dsimp only
    split_ifs <;> decide
  have haDB := (appendSlot_spec.{0} hvDrainBeg (side := true) (fun _ => rfl) (by omega)).1
  rw [ite_eq_right (by omega : (uActiveMig.popBackSlot false).1.beginUnperm.cleanPhase ≠ 0)] at haDB
  have hvlDBTrue : 0 < (uActiveMig.popBackSlot false).1.beginUnperm.st.virtLen true := by
    rw [hstDrainBeg, hvlDrainO true (by decide)]
    decide
  have hpDB := (popBackSlot_spec.{0} hvDrainBeg hvlDBTrue (by omega)).1
  rw [ite_eq_right (by omega : (uActiveMig.popBackSlot false).1.beginUnperm.cleanPhase ≠ 0)] at hpDB
  exact ⟨haE, hrestE, hvAppE, hph0AppE rfl, hvDrain, hphDrain0, hphDB.1, hphDB.2, haDB, hpDB,
    unpermRank_lt_of_unpermStep hvDrainBeg hphDB.1 (by omega)⟩

theorem concurrent_ops_and_slack_recovery (arr : ℕ → ℕ) :
    let rApp := uWrapMid.appendSlot true
    let rPop := uWrapMid.popBackSlot true
    let uRec := (iterSwaps unpermStep 512 rApp.1).1
    let rConv := iterSwaps unpermStep uRec.unpermRank uRec
    (uActiveMig.appendSlot false).1.Valid ∧
    (uPhase1.appendSlot true).1.InvWithSlack 24 ∧ (uPhase1.popBackSlot true).1.InvWithSlack 24 ∧
    (uPhase2Zero.appendSlot true).1.InvWithSlack 24 ∧
    (uPhase2Zero.popBackSlot true).1.InvWithSlack 24 ∧
    (uPhase3.appendSlot true).1.InvWithSlack 24 ∧ (uPhase3.popBackSlot true).1.InvWithSlack 24 ∧
    rApp.1.InvWithSlack 24 ∧ rApp.2.length ≤ 16 ∧ uRec.Valid ∧
    rApp.1.virtAt (applySwaps rApp.2 arr) true 272 = arr 272 ∧
    rConv.1.cleanPhase = 4 ∧ (∀ idx < uRec.st.virtLen true, rConv.1.toPhys true idx = idx) ∧
    rPop.1.InvWithSlack 24 ∧ rPop.2.length ≤ 17 ∧ (iterSwaps unpermStep 512 rPop.1).1.Valid ∧
    rPop.1.virtAt (applySwaps rPop.2 arr) true 224 = uWrapMid.virtAt arr true 224 := by
  dsimp only
  have hvlW : uWrapMid.st.virtLen true = 272 := by decide
  have htiW : uWrapMid.st.totalItems = 272 := by decide
  have ha0 := (appendSlot_spec.{0} uActiveMig_valid (side := false)
    (fun h => absurd h (Nat.lt_irrefl 0)) (by decide)).1
  have ha1 := (appendSlot_spec.{0} uPhase1_valid (side := true) (fun _ => rfl) (by decide)).1
  have hp1 := (popBackSlot_spec.{0} uPhase1_valid (side := true) (by decide) (by decide)).1
  have ha2z := (appendSlot_spec.{0} uPhase2Zero_valid (side := true) (fun _ => rfl) (by decide)).1
  have hp2z := (popBackSlot_spec.{0} uPhase2Zero_valid (side := true) (by decide) (by decide)).1
  have ha3 := (appendSlot_spec.{0} uPhase3_valid (side := true) (fun _ => rfl) (by decide)).1
  have hp3 := (popBackSlot_spec.{0} uPhase3_valid (side := true) (by decide) (by decide)).1
  obtain ⟨hva, _, hposa, _, _, hvla, _, _, hlena, _, hvirta⟩ :=
    appendSlot_spec uWrapMid_valid (side := true) (fun _ => rfl) (by decide)
  obtain ⟨hvp, _, _, _, _, hvlp, _, _, hlenp, _, hvirtp⟩ :=
    popBackSlot_spec uWrapMid_valid (side := true) (by omega) (by decide)
  have hph0 : uActiveMig.cleanPhase = 0 := rfl
  rw [ite_eq_left hph0] at ha0
  rw [ite_eq_right (by decide : uPhase1.cleanPhase ≠ 0)] at ha1 hp1
  rw [ite_eq_right (by decide : uPhase2Zero.cleanPhase ≠ 0)] at ha2z hp2z
  rw [ite_eq_right (by decide : uPhase3.cleanPhase ≠ 0)] at ha3 hp3
  rw [ite_eq_right (by decide : uWrapMid.cleanPhase ≠ 0)] at hva hvp
  have hRecV := runUnpermSteps_restores_valid hva
  have hRecPos := (runUnpermSteps_rank_le 512 hva (hposa (by decide))).1
  obtain ⟨_, _, hConv⟩ := runUnpermSteps_rank_le _ hRecV hRecPos
  obtain ⟨hConv4, hConvId⟩ := hConv le_rfl
  refine ⟨ha0, ha1, hp1, ha2z, hp2z, ha3, hp3, hva, hlena, hRecV, ?_, hConv4, hConvId,
    hvp, hlenp, runUnpermSteps_restores_valid hvp, ?_⟩
  · simpa [hvlW, htiW] using hvirta arr true 272 (by omega)
  · exact hvirtp arr true 224 (by omega)

end CslibFrontierTests.DataStructure.ResizablePageUnperm

end
