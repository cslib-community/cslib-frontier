/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.CircularWindow
import CslibFrontier.Foundations.Data.Nat.Div
import Mathlib.Order.SuccPred.Nat

/-!
# Deamortized Shared Paged Pair Arena for Incremental Background Rebuild

All definitions and theorems in this module are **original**. They develop the combinatorial
deamortized shared paged pair arena (`PagePairState`, `PagePairState.stepAppend_spec`,
`PagePairState.stepPopBack_spec`) providing exact payload-slot packing
(`totalItems = virtLen false + virtLen true`, zero extra payload slots) as a building block
supporting `1 · OPT` dual-epoch incremental background rebuilding on the word-granular
**Resizable Word RAM** (`Cslib.WordRAM.Resizable`, [KuszmaulLiangZhou2026], Section 5.1, motivated
by resizable succinct dynamic dictionaries as in [BenderFarachColtonKuszmaulKuszmaul2024], `#3167`,
`#5356`).

## Scope

This module exposes the abstract combinatorial paged-arena state machine: `PagePairState`
accessors, bijection and hysteresis invariants (`Valid`, `DriftInv`, `WellBalanced`), the
top-level deamortized operations `stepAppend` and `stepPopBack` with their exact payload-slot
packing (`totalItems = virtLen false + virtLen true`), virtual-array, invariant-preservation, and
worst-case physical-swap-count contracts (`≤ 16` swaps per `stepAppend`, `≤ 17` swaps per
`stepPopBack`), the exposed physical-page-directory transposition helper `swapPhysPages`, and the
five encapsulated transition primitives (`swapTailSlots`, `maybeStartJob`, `tick`, `rawAppend`,
`rawPopBack`) together with their reusable specification lemmas. No `OPT` or metadata-space theorem
is proved here; Word-RAM program realizations, epoch-capacity schedules, and resizable dictionary
endpoints live in downstream modules tracked by `#3167` and `#5356`.

## Why naive Overmars global rebuilding exceeds `1 · OPT`

Standard Overmars global rebuilding maintains both an old table and a shadow table simultaneously,
duplicating the payload array and reaching `2 · OPT` space during migration. Storing both epochs at
opposite ends of a fixed-capacity buffer likewise exceeds `1 · OPT` whenever deletions shrink the
live item count mid-rebuild.

## Shared two-array paged arena (`PagePairState`)

During background migration, `PagePairState` exposes two independent `0`-based dense virtual arrays
`V_false[0 .. virtLen false)` and `V_true[0 .. virtLen true)` backed by **exact**
`virtLen false + virtLen true = totalItems` physical slots (`0` extra item slots, independent of
slot width), reusing `Cslib.DataStructure.denseOfCirc` and `Cslib.DataStructure.circOffset` for
circular tail indexing so internal page promotion and demotion commit via a fixed number of
metadata updates without bulk array shifts. `stepAppend` and `stepPopBack` preserve `Valid` and
`WellBalanced` using at most `16` and `17` elementary `PhysSwap` operations per call.

## Main definitions

* `Cslib.DataStructure.WordRAM.Resizable.PhysSwap`, `PhysSwap.apply`, `applySwaps`, `iterSwaps`:
  elementary physical slot swaps, sequential swap application, and `k`-step swap-accumulating
  iteration.
* `Cslib.DataStructure.WordRAM.Resizable.PageJob`, `PagePairState`, `PagePairState.totalPages`,
  `PagePairState.virtLen`, `PagePairState.totalItems`, `PagePairState.effPage`,
  `PagePairState.ringSlot`, `PagePairState.tailPhys`, `PagePairState.toPhysWith`,
  `PagePairState.toPhys`, `PagePairState.virtAt`: shared physical arena exposing two virtual dense
  arrays over `totalItems` slots.
* `Cslib.DataStructure.WordRAM.Resizable.PagePairState.Valid`, `PagePairState.JobValid`,
  `PagePairState.dev`, `PagePairState.phi`, `PagePairState.remTicks`, `PagePairState.jobPot`,
  `PagePairState.ActiveSideBound`, `PagePairState.DriftInv`, `PagePairState.WellBalanced`:
  bijection, active-job, potential, hysteresis, and bounded-slack deamortization invariants
  (`WellBalanced st := DriftInv st 0`).
* `Cslib.DataStructure.WordRAM.Resizable.PagePairState.swapPhysPages`: exposed
  physical-page-directory transposition helper.
* `Cslib.DataStructure.WordRAM.Resizable.PagePairState.swapTailSlots`,
  `PagePairState.maybeStartJob`, `PagePairState.tick`, `PagePairState.rawAppend`,
  `PagePairState.stepAppend`, `PagePairState.rawPopBack`, `PagePairState.stepPopBack`:
  deamortized virtual append/popBack operations and the five encapsulated background transition
  primitives.

## Main results

* `iterSwaps_spec`, `iterSwaps_add_fst`: generic `k`-step invariant, swap-bound, virtual-array
  preservation, and additive state composition for swap-emitting transitions.
* `PagePairState.totalItems_eq`, `PagePairState.Valid.pageOf_inj`,
  `PagePairState.Valid.tailPhys_inj`, `PagePairState.Valid.toPhysWith_fullSlot_lt`,
  `PagePairState.Valid.toPhysWith_lt`, `PagePairState.Valid.toPhys_lt`,
  `PagePairState.Valid.toPhysWith_inj`, `PagePairState.Valid.toPhys_inj`,
  `PagePairState.Valid.swapPhysPages_spec`, `PagePairState.pageSwapSlot_virtAt`,
  `PagePairState.effPage_involutive`: exact slot accounting, page, tail, and cross-array
  injectivity, range bounds, physical-page-directory transposition, single-slot page-swap
  preservation, and effective-page involution.
* `PagePairState.WellBalanced.tailCount_le`,
  `PagePairState.WellBalanced.tailCount_pos_of_virtLen`: tail-occupancy consequences of
  `WellBalanced`.
* `PagePairState.swapTailSlots_spec`, `PagePairState.maybeStartJob_toPhys`,
  `PagePairState.maybeStartJob_wellBalanced`, `PagePairState.tick_driftInv`,
  `PagePairState.rawAppend_valid_spec`, `PagePairState.Valid.rawAppend_toPhysWith`,
  `PagePairState.rawPopBack_valid_spec`:
  specifications for the encapsulated arena transition primitives.
* `PagePairState.stepAppend_spec`, `PagePairState.stepPopBack_spec`: virtual-array preservation,
  `WellBalanced` maintenance, and bounded `PhysSwap` counts (`≤ 16` per append, `≤ 17` per pop).
* `PagePairState.swapTailSlots_phi`, `PagePairState.tick_prefix_fixed`,
  `PagePairState.stepAppend_prefix_fixed`, `PagePairState.stepPopBack_prefix_fixed`,
  `PagePairState.maybeStartJob_jobPot_le`, `PagePairState.tick_job_progress`: tail-swap potential
  invariance, identity-prefix preservation on side `true` once side `false` drains, and `jobPot`
  descent lemmas for in-place unpermutation.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, and W. Kuszmaul, *Modern Hashing Made Simple*
  ][BenderFarachColtonKuszmaulKuszmaul2024]
* [W. Kuszmaul, J. Liang, and R. Zhou, *Succinct Dynamic Rank/Select: Bypassing the Tree-Structure
  Bottleneck*, Section 5.1][KuszmaulLiangZhou2026]
-/

public section

namespace Cslib.DataStructure.WordRAM.Resizable

open Cslib.DataStructure

/-- Elementary physical swap between slots `p₁` and `p₂` in the shared `[0, totalItems)` arena. -/
structure PhysSwap where
  /-- First physical slot index in `[0, totalItems)`. -/
  p₁ : ℕ
  /-- Second physical slot index in `[0, totalItems)`. -/
  p₂ : ℕ
  deriving DecidableEq, Repr

namespace PhysSwap

/-- Apply a single physical swap `(p₁ ↔ p₂)` to an arbitrary slot array `arr : ℕ → α`. -/
@[expose] def apply {α : Type*} (sw : PhysSwap) (arr : ℕ → α) : ℕ → α :=
  if sw.p₁ = sw.p₂ then
    arr
  else
    Function.update (Function.update arr sw.p₁ (arr sw.p₂)) sw.p₂ (arr sw.p₁)

/-- Reading `sw.p₁` after `sw.apply arr` returns `arr sw.p₂`. -/
@[simp] theorem apply_p₁ {α : Type*} (sw : PhysSwap) (arr : ℕ → α) :
    sw.apply arr sw.p₁ = arr sw.p₂ := by
  unfold apply
  split_ifs with h
  · rw [h]
  · rw [Function.update_of_ne h, Function.update_self]

/-- Reading `sw.p₂` after `sw.apply arr` returns `arr sw.p₁`. -/
@[simp] theorem apply_p₂ {α : Type*} (sw : PhysSwap) (arr : ℕ → α) :
    sw.apply arr sw.p₂ = arr sw.p₁ := by
  unfold apply
  split_ifs with h
  · rw [h]
  · rw [Function.update_self]

/-- Reading any slot distinct from both `sw.p₁` and `sw.p₂` is unchanged by `sw.apply`. -/
theorem apply_of_ne {α : Type*} (sw : PhysSwap) (arr : ℕ → α) {p : ℕ}
    (h₁ : p ≠ sw.p₁) (h₂ : p ≠ sw.p₂) :
    sw.apply arr p = arr p := by
  unfold apply
  split_ifs
  · rfl
  · rw [Function.update_of_ne h₂, Function.update_of_ne h₁]

end PhysSwap

/-- Apply a list of physical swaps left-to-right to `arr : ℕ → α`. -/
@[expose] def applySwaps {α : Type*} (sws : List PhysSwap) (arr : ℕ → α) : ℕ → α :=
  sws.foldl (fun a sw => sw.apply a) arr

/-- Applying the empty swap list leaves `arr` unchanged. -/
@[simp] theorem applySwaps_nil {α : Type*} (arr : ℕ → α) :
    applySwaps [] arr = arr := rfl

/-- Applying `sw :: sws` applies `sw` first and then `sws`. -/
@[simp] theorem applySwaps_cons {α : Type*} (sw : PhysSwap) (sws : List PhysSwap) (arr : ℕ → α) :
    applySwaps (sw :: sws) arr = applySwaps sws (sw.apply arr) := rfl

/-- Applying concatenated swap lists composes left-to-right. -/
theorem applySwaps_append {α : Type*} (sws₁ sws₂ : List PhysSwap) (arr : ℕ → α) :
    applySwaps (sws₁ ++ sws₂) arr = applySwaps sws₂ (applySwaps sws₁ arr) :=
  List.foldl_append

/-- Iterate a single-step swap-emitting transition `step` left-to-right `k` times, accumulating
emitted `PhysSwap`s in execution order. -/
@[expose] def iterSwaps {σ : Type*} (step : σ → σ × List PhysSwap) : ℕ → σ → σ × List PhysSwap
  | 0, s => (s, [])
  | k + 1, s =>
    let (s₁, sws₁) := step s
    let (s₂, sws₂) := iterSwaps step k s₁
    (s₂, sws₁ ++ sws₂)

/-- Generic `k`-step invariant, metadata, swap-bound, and `virtAt` preservation for `iterSwaps`. -/
theorem iterSwaps_spec.{u, v, w} {σ : Type v} {ι : Type w} (step : σ → σ × List PhysSwap)
    (Inv : σ → ι → Prop) (nextIdx : ι → ι)
    (ps : σ → ℕ) (vl : σ → Bool → ℕ) (ti : σ → ℕ)
    (vAt : ∀ {α : Type u}, σ → (ℕ → α) → Bool → ℕ → α)
    (hstep : ∀ {s : σ} {i : ι}, Inv s i →
      let res := step s
      Inv res.1 (nextIdx i) ∧
      ps res.1 = ps s ∧
      vl res.1 = vl s ∧
      ti res.1 = ti s ∧
      res.2.length ≤ 1 ∧
      (∀ sw ∈ res.2, sw.p₁ < ti s ∧ sw.p₂ < ti s) ∧
      (∀ {α : Type u} (arr : ℕ → α) (side : Bool) (idx : ℕ), idx < vl s side →
        vAt res.1 (applySwaps res.2 arr) side idx = vAt s arr side idx)) :
    ∀ (k : ℕ) {s : σ} {i : ι}, Inv s i →
      let res := iterSwaps step k s
      Inv res.1 (nextIdx^[k] i) ∧
      ps res.1 = ps s ∧
      vl res.1 = vl s ∧
      ti res.1 = ti s ∧
      res.2.length ≤ k ∧
      (∀ sw ∈ res.2, sw.p₁ < ti s ∧ sw.p₂ < ti s) ∧
      (∀ {α : Type u} (arr : ℕ → α) (side : Bool) (idx : ℕ), idx < vl s side →
        vAt res.1 (applySwaps res.2 arr) side idx = vAt s arr side idx) := by
  intro k
  induction k with
  | zero =>
    intro s i hi
    exact ⟨hi, rfl, rfl, rfl, le_rfl, by simp [iterSwaps], fun _ _ _ _ => rfl⟩
  | succ k ih =>
    intro s i hi
    dsimp only [iterSwaps]
    obtain ⟨hi₁, hps₁, hvl₁, hti₁, hlen₁, hsw₁, hvirt₁⟩ := hstep hi
    obtain ⟨hi₂, hps₂, hvl₂, hti₂, hlen₂, hsw₂, hvirt₂⟩ := ih hi₁
    refine ⟨?_, hps₂.trans hps₁, hvl₂.trans hvl₁, hti₂.trans hti₁, ?_, ?_,
      fun arr side idx hidx => ?_⟩
    · rwa [Function.iterate_succ_apply]
    · rw [List.length_append]
      omega
    · intro sw hsw
      rcases List.mem_append.mp hsw with h1 | h2
      · exact hsw₁ sw h1
      · rw [hti₁] at hsw₂
        exact hsw₂ sw h2
    · rw [applySwaps_append, hvirt₂ _ side idx (hvl₁ ▸ hidx), hvirt₁ arr side idx hidx]

/-- Background page-promotion / page-demotion cursor state for `PagePairState`. -/
inductive PageJob : Type where
  /-- No page transition in flight. -/
  | idle
  /-- Promoting `B` tail entries `0 .. B - 1` of `side` into physical page `Q` (`cur ≤ B`). -/
  | promote (side : Bool) (cur : ℕ)
  /-- Swapping physical page `pageOf side (q_side - 1)` with `Q - 1` (`cur ≤ B`). -/
  | demoteSwap (side : Bool) (cur : ℕ)
  /-- Staging `B` tail directory entries for physical page `Q - 1` before decrementing `Q`
  (`cur ≤ B`). -/
  | demoteBuild (side : Bool) (cur : ℕ)
  deriving DecidableEq, Repr

/-- Pure metadata state of the shared two-array paged arena with exact payload-slot packing.
Exposes two independent `0`-based virtual arrays `V_false[0 .. virtLen false)` and
`V_true[0 .. virtLen true)` backed by exact `virtLen false + virtLen true = totalItems` physical
slots `[0, totalItems)` (zero extra payload slots, supporting `1 · OPT` incremental rebuilding; no
`OPT` or metadata-space theorem is proved here), with circular `4 * B` per-side tail rings and
`8 * B` physical residue indexing (`Cslib.DataStructure.denseOfCirc`,
`Cslib.DataStructure.circOffset`). -/
structure PagePairState where
  /-- Page size `B` (`32 ≤ B` under `WellBalanced`). -/
  pageSize : ℕ
  /-- Virtual full-page count `q_side` for `side ∈ {false, true}`. -/
  fullPages : Bool → ℕ
  /-- Tail item count `r_side < 4 * B` (`virtLen side = fullPages side * pageSize + tailCount
  side`). -/
  tailCount : Bool → ℕ
  /-- Circular ring head `< 4 * B` for `side`'s tail directory. -/
  tailHead : Bool → ℕ
  /-- Physical page index `P < totalPages` assigned to `(side, vp)`. -/
  pageOf : Bool → ℕ → ℕ
  /-- Inverse side of physical page `P < totalPages`. -/
  ownerSide : ℕ → Bool
  /-- Inverse virtual page index of physical page `P < totalPages`. -/
  ownerVp : ℕ → ℕ
  /-- Residue `p % (8 * B)` of tail ring slot `k < 4 * B` of `side`. -/
  tailRes : Bool → ℕ → ℕ
  /-- Inverse side of physical tail residue `res = p % (8 * B) < 8 * B`. -/
  tailOwnerSide : ℕ → Bool
  /-- Inverse ring slot `< 4 * B` of physical tail residue `res = p % (8 * B) < 8 * B`. -/
  tailOwnerRing : ℕ → ℕ
  /-- Active incremental page promotion/demotion job. -/
  job : PageJob

private def set2 {ι₁ ι₂ α : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
    (f : ι₁ → ι₂ → α) (i : ι₁) (j : ι₂) (v : α) (i' : ι₁) (j' : ι₂) : α :=
  if i' = i ∧ j' = j then v else f i' j'

@[simp] private theorem set2_self {ι₁ ι₂ α : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
    (f : ι₁ → ι₂ → α) (i : ι₁) (j : ι₂) (v : α) :
    set2 f i j v i j = v := by simp [set2]

private theorem set2_of_ne {ι₁ ι₂ α : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
    (f : ι₁ → ι₂ → α) (i : ι₁) (j : ι₂) (v : α) (i' : ι₁) (j' : ι₂)
    (hne : ¬(i' = i ∧ j' = j)) :
    set2 f i j v i' j' = f i' j' := by simp [set2, hne]

private theorem set2_swap_apply {ι₁ ι₂ α : Type*}
    [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq α]
    {f : ι₁ → ι₂ → α} {a₁ a₂ : ι₁} {b₁ b₂ : ι₂} {v₁ v₂ : α}
    (hne_k : ¬(a₁ = a₂ ∧ b₁ = b₂)) {i : ι₁} {j : ι₂}
    (hf₁ : f i j = v₁ ↔ i = a₁ ∧ j = b₁) (hf₂ : f i j = v₂ ↔ i = a₂ ∧ j = b₂) :
    set2 (set2 f a₁ b₁ v₂) a₂ b₂ v₁ i j =
      if f i j = v₁ then v₂ else if f i j = v₂ then v₁ else f i j := by
  by_cases h1 : f i j = v₁
  · obtain ⟨rfl, rfl⟩ := hf₁.mp h1
    simp [set2, hne_k, h1]
  · by_cases h2 : f i j = v₂
    · obtain ⟨rfl, rfl⟩ := hf₂.mp h2
      have h21 : v₂ ≠ v₁ := h2 ▸ h1
      simp [set2, h2, h21]
    · simp [set2, mt hf₁.mpr h1, mt hf₂.mpr h2, h1, h2]

private theorem set2_swap_inv {ι₁ ι₂ α : Type*}
    [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq α]
    {f : ι₁ → ι₂ → α} {g₁ : α → ι₁} {g₂ : α → ι₂}
    {a₁ a₂ : ι₁} {b₁ b₂ : ι₂} {v₁ v₂ : α}
    (hne_v : v₁ ≠ v₂) (hne_k : ¬(a₁ = a₂ ∧ b₁ = b₂)) {i : ι₁} {j : ι₂}
    (hinv : g₁ (f i j) = i ∧ g₂ (f i j) = j)
    (hf₁ : f i j = v₁ ↔ i = a₁ ∧ j = b₁) (hf₂ : f i j = v₂ ↔ i = a₂ ∧ j = b₂) :
    let f' := set2 (set2 f a₁ b₁ v₂) a₂ b₂ v₁
    Function.update (Function.update g₁ v₁ a₂) v₂ a₁ (f' i j) = i ∧
      Function.update (Function.update g₂ v₁ b₂) v₂ b₁ (f' i j) = j := by
  dsimp only
  rw [set2_swap_apply hne_k hf₁ hf₂]
  by_cases h1 : f i j = v₁
  · obtain ⟨rfl, rfl⟩ := hf₁.mp h1
    simp [h1]
  · by_cases h2 : f i j = v₂
    · obtain ⟨rfl, rfl⟩ := hf₂.mp h2
      simp [h2, hne_v, hne_v.symm]
    · simp [h1, h2, hinv]

private theorem ringSlot_inj_of_lt {M head t₁ t₂ : ℕ}
    (ht₁ : t₁ < M) (ht₂ : t₂ < M)
    (heq : (head + t₁) % M = (head + t₂) % M) : t₁ = t₂ := by
  have h1 := circOffset_add_mod (base := head) ht₁
  have h2 := circOffset_add_mod (base := head) ht₂
  rw [heq] at h1
  exact h1.symm.trans h2

namespace PagePairState

/-- Total committed physical pages `Q = fullPages false + fullPages true`. -/
@[expose] def totalPages (st : PagePairState) : ℕ :=
  st.fullPages false + st.fullPages true

/-- Virtual length `n_side = fullPages side * pageSize + tailCount side` of array `side`. -/
@[expose] def virtLen (st : PagePairState) (side : Bool) : ℕ :=
  st.fullPages side * st.pageSize + st.tailCount side

/-- Total physical slot count `n_t = virtLen false + virtLen true` (`0` extra item slots). -/
@[expose] def totalItems (st : PagePairState) : ℕ :=
  st.virtLen false + st.virtLen true

/-- Total physical items equals `totalPages * pageSize + tailCount false + tailCount true`. -/
theorem totalItems_eq (st : PagePairState) :
    st.totalItems =
      st.totalPages * st.pageSize + st.tailCount false + st.tailCount true := by
  unfold totalItems virtLen totalPages
  rw [Nat.add_mul]
  omega

/-- Effective physical page for `(P, u)` accounting for an in-flight `demoteSwap` on `0 .. cur - 1`.
Acts as an involution on `[0, totalPages)` for each fixed intra-page offset `u`. -/
@[expose] def effPage (st : PagePairState) (P u : ℕ) : ℕ :=
  match st.job with
  | .demoteSwap s cur =>
    if u < cur ∧ 0 < st.fullPages s then
      let P_dem := st.pageOf s (st.fullPages s - 1)
      let P_last := st.totalPages - 1
      if P = P_dem then P_last
      else if P = P_last then P_dem
      else P
    else P
  | _ => P

/-- Circular ring index `(tailHead side + t) % (4 * pageSize)` of tail offset `t`. -/
@[expose] def ringSlot (st : PagePairState) (side : Bool) (t : ℕ) : ℕ :=
  (st.tailHead side + t) % (4 * st.pageSize)

/-- Physical slot `p ∈ [totalPages * pageSize, totalItems)` of tail entry `(side, t)`. -/
@[expose] def tailPhys (st : PagePairState) (side : Bool) (t : ℕ) : ℕ :=
  denseOfCirc (8 * st.pageSize) (st.totalPages * st.pageSize)
    (st.tailRes side (st.ringSlot side t))

/-- Virtual-to-physical slot translation parameterized by an active per-offset physical page map
`eff`. -/
@[expose] def toPhysWith (st : PagePairState) (eff : ℕ → ℕ → ℕ) (side : Bool) (idx : ℕ) : ℕ :=
  let fullLim := st.fullPages side * st.pageSize
  if idx < fullLim then
    eff (st.pageOf side (idx / st.pageSize)) (idx % st.pageSize) * st.pageSize +
      idx % st.pageSize
  else
    st.tailPhys side (idx - fullLim)

/-- Translation from virtual coordinate `(side, idx)` (`idx < virtLen side`) to physical slot
`p < totalItems`. -/
@[expose] def toPhys (st : PagePairState) (side : Bool) (idx : ℕ) : ℕ :=
  st.toPhysWith st.effPage side idx

/-- Logical read at virtual coordinate `(side, idx)` from any physical slot array `arr : ℕ → α`. -/
@[expose] def virtAt {α : Type*} (st : PagePairState) (arr : ℕ → α) (side : Bool) (idx : ℕ) : α :=
  arr (st.toPhys side idx)

/-- Structural bijection invariant certifying that `toPhys` maps `(false, [0, virtLen false)) ⊔
(true, [0, virtLen true))` **bijectively** onto `[0, totalItems)`. -/
structure Valid (st : PagePairState) : Prop where
  /-- Positive page size `0 < st.pageSize`. -/
  pageSize_pos : 0 < st.pageSize
  /-- Each side holds strictly fewer than `4 * st.pageSize` tail items, fitting inside its circular
  tail ring. -/
  tailCount_lt : ∀ side, st.tailCount side < 4 * st.pageSize
  /-- Circular ring head index for each side lies strictly below `4 * st.pageSize`. -/
  tailHead_lt : ∀ side, st.tailHead side < 4 * st.pageSize
  /-- Every committed virtual page `(side, vp)` maps to a physical page strictly below
  `st.totalPages`. -/
  page_lt : ∀ side vp, vp < st.fullPages side → st.pageOf side vp < st.totalPages
  /-- `(ownerSide, ownerVp)` is a left inverse to `pageOf` on committed virtual pages. -/
  owner_pageOf : ∀ side vp, vp < st.fullPages side →
    st.ownerSide (st.pageOf side vp) = side ∧ st.ownerVp (st.pageOf side vp) = vp
  /-- `(ownerSide, ownerVp)` maps every physical page `P < st.totalPages` to a valid committed
  virtual page inverting `pageOf`. -/
  pageOf_owner : ∀ P, P < st.totalPages →
    st.ownerVp P < st.fullPages (st.ownerSide P) ∧
      st.pageOf (st.ownerSide P) (st.ownerVp P) = P
  /-- Every active tail entry stores a residue strictly below `8 * st.pageSize`. -/
  tailRes_lt : ∀ side t, t < st.tailCount side →
    st.tailRes side (st.ringSlot side t) < 8 * st.pageSize
  /-- Every active tail entry maps via `tailPhys` into the live physical range `[0, totalItems)`. -/
  tail_lt : ∀ side t, t < st.tailCount side →
    st.tailPhys side t < st.totalItems
  /-- `(tailOwnerSide, tailOwnerRing)` is a left inverse to `tailRes` on active tail ring slots. -/
  owner_tail : ∀ side t, t < st.tailCount side →
    let res := st.tailRes side (st.ringSlot side t)
    st.tailOwnerSide res = side ∧ st.tailOwnerRing res = st.ringSlot side t
  /-- Every physical tail slot `p ∈ [totalPages * pageSize, totalItems)` is inverted via
  `(tailOwnerSide, tailOwnerRing)` and `circOffset` to an active tail entry with `tailPhys = p`. -/
  tail_owner : ∀ p, st.totalPages * st.pageSize ≤ p → p < st.totalItems →
    let res := p % (8 * st.pageSize)
    let side := st.tailOwnerSide res
    let k := st.tailOwnerRing res
    let t := circOffset (4 * st.pageSize) (st.tailHead side) k
    k < 4 * st.pageSize ∧ t < st.tailCount side ∧ st.tailPhys side t = p

private theorem Valid.tailSum_lt {st : PagePairState} (hv : st.Valid) :
    st.tailCount false + st.tailCount true < 8 * st.pageSize := by
  have := hv.tailCount_lt false
  have := hv.tailCount_lt true
  omega

private theorem Valid.effPage_lt {st : PagePairState} (hv : st.Valid) {P : ℕ}
    (hP : P < st.totalPages) (u : ℕ) : st.effPage P u < st.totalPages := by
  unfold effPage
  cases st.job with
  | demoteSwap s cur =>
    dsimp only
    split_ifs with hc h1 h2
    · omega
    · exact hv.page_lt s (st.fullPages s - 1) (by omega)
    · exact hP
    · exact hP
  | _ => exact hP

/-- Every full-page virtual index maps via `eff` strictly below `st.totalPages * st.pageSize`. -/
theorem Valid.toPhysWith_fullSlot_lt {st : PagePairState} (hv : st.Valid) (eff : ℕ → ℕ → ℕ)
    (heff_lt : ∀ P < st.totalPages, ∀ off < st.pageSize, eff P off < st.totalPages)
    {s : Bool} {i : ℕ} (hi : i < st.fullPages s * st.pageSize) :
    eff (st.pageOf s (i / st.pageSize)) (i % st.pageSize) * st.pageSize +
      i % st.pageSize < st.totalPages * st.pageSize := by
  have hP := hv.page_lt s (i / st.pageSize) ((Nat.div_lt_iff_lt_mul hv.pageSize_pos).mpr hi)
  simpa only [Nat.mul_comm] using
    Nat.mul_add_lt_mul_of_lt_of_lt (heff_lt _ hP _ (Nat.mod_lt i hv.pageSize_pos))
      (Nat.mod_lt i hv.pageSize_pos)

/-- Distinct full-page coordinates `(s₁, vp₁) ≠ (s₂, vp₂)` map to distinct physical pages under
`Valid`. -/
theorem Valid.pageOf_inj {st : PagePairState} (hv : st.Valid)
    {s₁ s₂ : Bool} {vp₁ vp₂ : ℕ}
    (h₁ : vp₁ < st.fullPages s₁) (h₂ : vp₂ < st.fullPages s₂)
    (heq : st.pageOf s₁ vp₁ = st.pageOf s₂ vp₂) :
    s₁ = s₂ ∧ vp₁ = vp₂ := by
  have ho₁ := hv.owner_pageOf s₁ vp₁ h₁
  have ho₂ := hv.owner_pageOf s₂ vp₂ h₂
  rw [heq] at ho₁
  exact ⟨ho₁.1.symm.trans ho₂.1, ho₁.2.symm.trans ho₂.2⟩

private theorem Valid.tailPhys_mod {st : PagePairState} (hv : st.Valid)
    {s : Bool} {t : ℕ} (ht : t < st.tailCount s) :
    st.tailPhys s t % (8 * st.pageSize) = st.tailRes s (st.ringSlot s t) :=
  denseOfCirc_mod (hv.tailRes_lt s t ht)

private theorem tailPhys_eq_of_mod {st : PagePairState} {s : Bool} {t p : ℕ}
    (hres : st.tailRes s (st.ringSlot s t) = p % (8 * st.pageSize))
    (hlo : st.totalPages * st.pageSize ≤ p)
    (hhi : p < st.totalPages * st.pageSize + 8 * st.pageSize) :
    st.tailPhys s t = p := by
  unfold tailPhys
  rw [hres]
  exact denseOfCirc_mod_self hlo hhi

private theorem Valid.tailPhys_transfer {st st' : PagePairState} (hv : st.Valid)
    {s : Bool} {t t' : ℕ} (ht : t < st.tailCount s)
    (hps : st'.pageSize = st.pageSize)
    (hres : st'.tailRes s (st'.ringSlot s t') = st.tailRes s (st.ringSlot s t))
    (hlo : st'.totalPages * st.pageSize ≤ st.tailPhys s t)
    (hhi : st.tailPhys s t < st'.totalPages * st.pageSize + 8 * st.pageSize) :
    st'.tailPhys s t' = st.tailPhys s t :=
  tailPhys_eq_of_mod (by rw [hps, hres, ← hv.tailPhys_mod ht]) (hps ▸ hlo) (hps ▸ hhi)

private theorem Valid.of_surj {st : PagePairState}
    (hB : 0 < st.pageSize)
    (htc : ∀ s, st.tailCount s < 4 * st.pageSize)
    (hth : ∀ s, st.tailHead s < 4 * st.pageSize)
    (hpl : ∀ s vp, vp < st.fullPages s → st.pageOf s vp < st.totalPages)
    (hop : ∀ s vp, vp < st.fullPages s →
      st.ownerSide (st.pageOf s vp) = s ∧ st.ownerVp (st.pageOf s vp) = vp)
    (hsp : ∀ P, P < st.totalPages → ∃ s vp, vp < st.fullPages s ∧ st.pageOf s vp = P)
    (htr : ∀ s t, t < st.tailCount s → st.tailRes s (st.ringSlot s t) < 8 * st.pageSize)
    (htl : ∀ s t, t < st.tailCount s → st.tailPhys s t < st.totalItems)
    (hot : ∀ s t, t < st.tailCount s →
      let res := st.tailRes s (st.ringSlot s t)
      st.tailOwnerSide res = s ∧ st.tailOwnerRing res = st.ringSlot s t)
    (hst : ∀ p, st.totalPages * st.pageSize ≤ p → p < st.totalItems →
      ∃ s t, t < st.tailCount s ∧ st.tailPhys s t = p) :
    st.Valid := by
  refine ⟨hB, htc, hth, hpl, hop, ?_, htr, htl, hot, ?_⟩
  · intro P hP
    obtain ⟨s, vp, hvp, rfl⟩ := hsp P hP
    obtain ⟨hs, hv⟩ := hop s vp hvp
    rw [hs, hv]
    exact ⟨hvp, rfl⟩
  · intro p hlo hhi
    obtain ⟨s, t, ht, rfl⟩ := hst p hlo hhi
    have hmod : st.tailPhys s t % (8 * st.pageSize) = st.tailRes s (st.ringSlot s t) :=
      denseOfCirc_mod (htr s t ht)
    obtain ⟨hos, hor⟩ := hot s t ht
    dsimp only
    rw [hmod, hos, hor]
    have hco : circOffset (4 * st.pageSize) (st.tailHead s) (st.ringSlot s t) = t :=
      circOffset_add_mod (ht.trans (htc s))
    rw [hco]
    exact ⟨Nat.mod_lt _ (by omega), ht, rfl⟩

private theorem Valid.tailPhys_surj {st : PagePairState} (hv : st.Valid) {p : ℕ}
    (hlo : st.totalPages * st.pageSize ≤ p) (hhi : p < st.totalItems) :
    ∃ side t, t < st.tailCount side ∧ st.tailPhys side t = p := by
  obtain ⟨_, ht, htp⟩ := hv.tail_owner p hlo hhi
  exact ⟨_, _, ht, htp⟩

private theorem Valid.tail_of_owner {st : PagePairState} (hv : st.Valid) {p : ℕ}
    {s : Bool} {k : ℕ} (hlo : st.totalPages * st.pageSize ≤ p) (hhi : p < st.totalItems)
    (hs : s = st.tailOwnerSide (p % (8 * st.pageSize)))
    (hk : k = st.tailOwnerRing (p % (8 * st.pageSize))) :
    ∃ t < st.tailCount s, st.ringSlot s t = k ∧ st.tailPhys s t = p ∧
      st.tailRes s k = p % (8 * st.pageSize) := by
  obtain ⟨hkp, htp, htpp⟩ := hv.tail_owner p hlo hhi
  subst hs
  subst hk
  set s₀ := st.tailOwnerSide (p % (8 * st.pageSize))
  set k₀ := st.tailOwnerRing (p % (8 * st.pageSize))
  have hrs : st.ringSlot s₀ (circOffset (4 * st.pageSize) (st.tailHead s₀) k₀) = k₀ :=
    add_circOffset_mod hkp
  exact ⟨_, htp, hrs, htpp, by rw [← hrs, ← hv.tailPhys_mod htp, htpp]⟩

private theorem Valid.of_tail_partition {st st' : PagePairState} (hv : st.Valid) {s₀ : Bool}
    (hps : st'.pageSize = st.pageSize)
    (htc_s : st'.tailCount s₀ < 4 * st.pageSize)
    (htc_o : ∀ s ≠ s₀, st'.tailCount s = st.tailCount s)
    (hth_s : st'.tailHead s₀ < 4 * st.pageSize)
    (hth_o : ∀ s ≠ s₀, st'.tailHead s = st.tailHead s)
    (hpl : ∀ s vp, vp < st'.fullPages s → st'.pageOf s vp < st'.totalPages)
    (hop : ∀ s vp, vp < st'.fullPages s →
      st'.ownerSide (st'.pageOf s vp) = s ∧ st'.ownerVp (st'.pageOf s vp) = vp)
    (hsp : ∀ P, P < st'.totalPages → ∃ s vp, vp < st'.fullPages s ∧ st'.pageOf s vp = P)
    (hpart : ∀ s t', t' < st'.tailCount s →
      (∃ t, t < st.tailCount s ∧
        st'.tailRes s (st'.ringSlot s t') = st.tailRes s (st.ringSlot s t) ∧
        st'.tailOwnerSide (st.tailRes s (st.ringSlot s t)) = s ∧
        st'.tailOwnerRing (st.tailRes s (st.ringSlot s t)) = st'.ringSlot s t' ∧
        st'.tailPhys s t' < st'.totalItems) ∨
      (∃ p, p < st'.totalItems ∧
        st'.tailRes s (st'.ringSlot s t') = p % (8 * st.pageSize) ∧
        st'.tailOwnerSide (p % (8 * st.pageSize)) = s ∧
        st'.tailOwnerRing (p % (8 * st.pageSize)) = st'.ringSlot s t' ∧
        st'.tailPhys s t' = p))
    (hst : ∀ p, st'.totalPages * st'.pageSize ≤ p → p < st'.totalItems →
      ∃ s t', t' < st'.tailCount s ∧ st'.tailPhys s t' = p) :
    st'.Valid := by
  have hB : 0 < st'.pageSize := hps ▸ hv.pageSize_pos
  have htc : ∀ s, st'.tailCount s < 4 * st'.pageSize := fun s => by
    rw [hps]
    by_cases hs : s = s₀
    · exact hs ▸ htc_s
    · exact (htc_o s hs).symm ▸ hv.tailCount_lt s
  have hth : ∀ s, st'.tailHead s < 4 * st'.pageSize := fun s => by
    rw [hps]
    by_cases hs : s = s₀
    · exact hs ▸ hth_s
    · exact (hth_o s hs).symm ▸ hv.tailHead_lt s
  exact Valid.of_surj hB htc hth hpl hop hsp
    (fun s t' ht' => by
      rcases hpart s t' ht' with ⟨t, ht, hres, _⟩ | ⟨p, _, hres, _⟩
      · rw [hres, hps]
        exact hv.tailRes_lt s t ht
      · rw [hres, hps]
        exact Nat.mod_lt _ (by omega))
    (fun s t' ht' => by
      rcases hpart s t' ht' with ⟨_, _, _, _, _, hlt⟩ | ⟨p, hp, _, _, _, heq⟩
      · exact hlt
      · exact heq ▸ hp)
    (fun s t' ht' => by
      rcases hpart s t' ht' with ⟨t, _, hres, hos, hor, _⟩ | ⟨p, _, hres, hos, hor, _⟩
      · dsimp only
        rw [hres]
        exact ⟨hos, hor⟩
      · dsimp only
        rw [hres]
        exact ⟨hos, hor⟩)
    hst

private theorem Valid.of_same_pages_partition {st st' : PagePairState} (hv : st.Valid) {s₀ : Bool}
    (hps : st'.pageSize = st.pageSize) (hfp : st'.fullPages = st.fullPages)
    (hpo : st'.pageOf = st.pageOf) (hos : st'.ownerSide = st.ownerSide)
    (hov : st'.ownerVp = st.ownerVp)
    (htc_s : st'.tailCount s₀ < 4 * st.pageSize)
    (htc_o : ∀ s ≠ s₀, st'.tailCount s = st.tailCount s)
    (hth_s : st'.tailHead s₀ < 4 * st.pageSize)
    (hth_o : ∀ s ≠ s₀, st'.tailHead s = st.tailHead s)
    (hpart : ∀ s t', t' < st'.tailCount s →
      (∃ t, t < st.tailCount s ∧
        st'.tailRes s (st'.ringSlot s t') = st.tailRes s (st.ringSlot s t) ∧
        st'.tailOwnerSide (st.tailRes s (st.ringSlot s t)) = s ∧
        st'.tailOwnerRing (st.tailRes s (st.ringSlot s t)) = st'.ringSlot s t' ∧
        st'.tailPhys s t' < st'.totalItems) ∨
      (∃ p, p < st'.totalItems ∧
        st'.tailRes s (st'.ringSlot s t') = p % (8 * st.pageSize) ∧
        st'.tailOwnerSide (p % (8 * st.pageSize)) = s ∧
        st'.tailOwnerRing (p % (8 * st.pageSize)) = st'.ringSlot s t' ∧
        st'.tailPhys s t' = p))
    (hst : ∀ p, st'.totalPages * st'.pageSize ≤ p → p < st'.totalItems →
      ∃ s t', t' < st'.tailCount s ∧ st'.tailPhys s t' = p) :
    st'.Valid := by
  have htp : st'.totalPages = st.totalPages := by
    unfold totalPages
    rw [hfp]
  exact hv.of_tail_partition hps htc_s htc_o hth_s hth_o
    (fun s vp hvp => by
      rw [htp, hpo]
      exact hv.page_lt s vp (hfp ▸ hvp))
    (fun s vp hvp => by
      rw [hos, hov, hpo]
      exact hv.owner_pageOf s vp (hfp ▸ hvp))
    (fun P hP => by
      obtain ⟨hvp, hpe⟩ := hv.pageOf_owner P (htp ▸ hP)
      exact ⟨st.ownerSide P, st.ownerVp P, hfp.symm ▸ hvp, hpo.symm ▸ hpe⟩)
    hpart hst

/-- Distinct tail coordinates `(s₁, t₁) ≠ (s₂, t₂)` map to distinct physical slots under `Valid`. -/
theorem Valid.tailPhys_inj {st : PagePairState} (hv : st.Valid)
    {s₁ s₂ : Bool} {t₁ t₂ : ℕ} (ht₁ : t₁ < st.tailCount s₁) (ht₂ : t₂ < st.tailCount s₂)
    (heq : st.tailPhys s₁ t₁ = st.tailPhys s₂ t₂) :
    s₁ = s₂ ∧ t₁ = t₂ := by
  have hmod_eq : st.tailRes s₁ (st.ringSlot s₁ t₁) = st.tailRes s₂ (st.ringSlot s₂ t₂) := by
    rw [← hv.tailPhys_mod ht₁, ← hv.tailPhys_mod ht₂, heq]
  have ho₁ := hv.owner_tail s₁ t₁ ht₁
  have ho₂ := hv.owner_tail s₂ t₂ ht₂
  dsimp only at ho₁ ho₂
  rw [hmod_eq] at ho₁
  obtain rfl : s₁ = s₂ := ho₁.1.symm.trans ho₂.1
  exact ⟨rfl, ringSlot_inj_of_lt (ht₁.trans (hv.tailCount_lt s₁))
    (ht₂.trans (hv.tailCount_lt s₁)) (ho₁.2.symm.trans ho₂.2)⟩

private theorem Valid.staged_disjoint {st : PagePairState} (hv : st.Valid)
    {s : Bool} {u : ℕ} (hq : 0 < st.fullPages s) (hu : u < st.pageSize) :
    (∀ t < 3 * st.pageSize,
      st.ringSlot s t ≠ (st.tailHead s + 3 * st.pageSize + u) % (4 * st.pageSize)) ∧
    (∀ p, st.totalPages * st.pageSize ≤ p → p < st.totalPages * st.pageSize + 7 * st.pageSize →
      p % (8 * st.pageSize) ≠ ((st.totalPages - 1) * st.pageSize + u) % (8 * st.pageSize)) := by
  have hB := hv.pageSize_pos
  have hQ_pos : 0 < st.totalPages := by
    unfold totalPages
    cases s <;> omega
  have hQB : (st.totalPages - 1) * st.pageSize + st.pageSize = st.totalPages * st.pageSize := by
    rw [← Nat.add_one_mul, Nat.sub_add_cancel hQ_pos]
  refine ⟨fun t ht heq => ?_, fun p hplo hphi_p heq => ?_⟩
  · have := ringSlot_inj_of_lt (by omega : t < 4 * st.pageSize)
      (by omega : 3 * st.pageSize + u < 4 * st.pageSize)
      (by simpa only [ringSlot, Nat.add_assoc] using heq)
    omega
  · have := mod_inj_of_range (M := 8 * st.pageSize) (L := (st.totalPages - 1) * st.pageSize)
      (by omega) (by omega) (Nat.le_add_right _ _) (by omega) heq
    omega

/-- `effPage` is an involution in `P` for every intra-page offset `u`. -/
theorem effPage_involutive (st : PagePairState) (P u : ℕ) :
    st.effPage (st.effPage P u) u = P := by
  unfold effPage
  cases st.job with
  | demoteSwap s cur =>
    dsimp only
    by_cases hc : u < cur ∧ 0 < st.fullPages s
    · simp only [hc, and_self, ↓reduceIte, ← Equiv.swap_apply_def, Equiv.swap_apply_self]
    · simp [hc]
  | _ => rfl

/-- Generic range bound `toPhysWith eff side idx < st.totalItems` for any per-offset physical page
map `eff` sending `[0, st.totalPages)` into `[0, st.totalPages)`. -/
theorem Valid.toPhysWith_lt {st : PagePairState} (hv : st.Valid) (eff : ℕ → ℕ → ℕ)
    (heff_lt : ∀ P < st.totalPages, ∀ off < st.pageSize, eff P off < st.totalPages)
    {side : Bool} {idx : ℕ} (hidx : idx < st.virtLen side) :
    st.toPhysWith eff side idx < st.totalItems := by
  unfold toPhysWith
  dsimp only
  split_ifs with hlt
  · have hslot := hv.toPhysWith_fullSlot_lt eff heff_lt hlt
    rw [st.totalItems_eq]
    omega
  · unfold virtLen at hidx
    exact hv.tail_lt side _ (by omega)

/-- Every valid virtual coordinate `(side, idx)` (`idx < st.virtLen side`) maps to a physical slot
strictly below `st.totalItems`. -/
theorem Valid.toPhys_lt {st : PagePairState} (hv : st.Valid) {side : Bool} {idx : ℕ}
    (hidx : idx < st.virtLen side) :
    st.toPhys side idx < st.totalItems :=
  hv.toPhysWith_lt st.effPage (fun _ hP off _ => hv.effPage_lt hP off) hidx

/-- Generic cross-array injectivity of `toPhysWith` for any per-offset physical page map `eff`
mapping `[0, st.totalPages)` injectively into `[0, st.totalPages)`. -/
theorem Valid.toPhysWith_inj {st : PagePairState} (hv : st.Valid) (eff : ℕ → ℕ → ℕ)
    (heff_lt : ∀ P < st.totalPages, ∀ off < st.pageSize, eff P off < st.totalPages)
    (heff_inj : ∀ P₁ < st.totalPages, ∀ P₂ < st.totalPages, ∀ off < st.pageSize,
      eff P₁ off = eff P₂ off → P₁ = P₂)
    {side₁ side₂ : Bool} {idx₁ idx₂ : ℕ}
    (h₁ : idx₁ < st.virtLen side₁) (h₂ : idx₂ < st.virtLen side₂)
    (heq : st.toPhysWith eff side₁ idx₁ = st.toPhysWith eff side₂ idx₂) :
    side₁ = side₂ ∧ idx₁ = idx₂ := by
  have hB := hv.pageSize_pos
  unfold toPhysWith at heq
  dsimp only at heq
  split_ifs at heq with hf₁ hf₂ hf₂
  · obtain ⟨hrem_eq, heff_eq⟩ := Nat.eq_of_add_mul_eq
      (Nat.mod_lt idx₁ hB) (Nat.mod_lt idx₂ hB) (by simpa only [Nat.add_comm] using heq)
    rw [hrem_eq] at heff_eq
    have hP₁ := hv.page_lt side₁ (idx₁ / st.pageSize) ((Nat.div_lt_iff_lt_mul hB).mpr hf₁)
    have hP₂ := hv.page_lt side₂ (idx₂ / st.pageSize) ((Nat.div_lt_iff_lt_mul hB).mpr hf₂)
    have hpo_eq := heff_inj _ hP₁ _ hP₂ _ (Nat.mod_lt idx₂ hB) heff_eq
    obtain ⟨rfl, hvp_eq⟩ := hv.pageOf_inj ((Nat.div_lt_iff_lt_mul hB).mpr hf₁)
      ((Nat.div_lt_iff_lt_mul hB).mpr hf₂) hpo_eq
    have hd₁ := Nat.div_add_mod idx₁ st.pageSize
    have hd₂ := Nat.div_add_mod idx₂ st.pageSize
    rw [hvp_eq, hrem_eq] at hd₁
    exact ⟨rfl, by omega⟩
  · have := hv.toPhysWith_fullSlot_lt eff heff_lt hf₁
    have := denseOfCirc_ge (8 * st.pageSize) (st.totalPages * st.pageSize)
      (st.tailRes side₂ (st.ringSlot side₂ (idx₂ - st.fullPages side₂ * st.pageSize)))
    unfold tailPhys at heq
    omega
  · have := hv.toPhysWith_fullSlot_lt eff heff_lt hf₂
    have := denseOfCirc_ge (8 * st.pageSize) (st.totalPages * st.pageSize)
      (st.tailRes side₁ (st.ringSlot side₁ (idx₁ - st.fullPages side₁ * st.pageSize)))
    unfold tailPhys at heq
    omega
  · unfold virtLen at h₁ h₂
    obtain ⟨rfl, ht_eq⟩ := hv.tailPhys_inj (by omega) (by omega) heq
    exact ⟨rfl, by omega⟩

/-- **Injectivity of `toPhys` across both virtual arrays (`Valid.toPhys_inj`).**
Distinct virtual coordinates `(side₁, idx₁) ≠ (side₂, idx₂)` never alias to the same physical slot
in `[0, st.totalItems)`. -/
theorem Valid.toPhys_inj {st : PagePairState} (hv : st.Valid)
    {side₁ side₂ : Bool} {idx₁ idx₂ : ℕ}
    (h₁ : idx₁ < st.virtLen side₁) (h₂ : idx₂ < st.virtLen side₂)
    (heq : st.toPhys side₁ idx₁ = st.toPhys side₂ idx₂) :
    side₁ = side₂ ∧ idx₁ = idx₂ :=
  hv.toPhysWith_inj st.effPage (fun _ hP off _ => hv.effPage_lt hP off)
    (fun _ _ _ _ off _ h => by
      simpa only [effPage_involutive] using congrArg (fun P => st.effPage P off) h)
    h₁ h₂ heq

/-- Swapping physical slots `P₁ * B + cur` and `P₂ * B + cur` between full pages `P₁, P₂ < Q`
at intra-page offset `cur < B` preserves logical reads under `toPhysWith` when `eff₀` is the
identity at offset `cur`, `eff₁` transposes `P₁ ↔ P₂` at offset `cur`, and `eff₁` agrees with
`eff₀` at all other offsets. -/
theorem pageSwapSlot_virtAt (st : PagePairState)
    {P₁ P₂ cur : ℕ} (eff₀ eff₁ : ℕ → ℕ → ℕ)
    (hP₁ : P₁ < st.totalPages) (hP₂ : P₂ < st.totalPages) (hcur : cur < st.pageSize)
    (heff₀_cur : ∀ P, eff₀ P cur = P)
    (heff₁_cur : ∀ P, eff₁ P cur = if P = P₁ then P₂ else if P = P₂ then P₁ else P)
    (heff_ne : ∀ P off, off ≠ cur → eff₁ P off = eff₀ P off) :
    let sw : PhysSwap := ⟨P₁ * st.pageSize + cur, P₂ * st.pageSize + cur⟩
    (sw.p₁ < st.totalItems ∧ sw.p₂ < st.totalItems) ∧
    ∀ {α : Type*} (arr : ℕ → α) (side : Bool) (idx : ℕ),
      sw.apply arr (st.toPhysWith eff₁ side idx) = arr (st.toPhysWith eff₀ side idx) := by
  intro sw
  have hB : 0 < st.pageSize := Nat.zero_lt_of_lt hcur
  have h1_lt : P₁ * st.pageSize + cur < st.totalPages * st.pageSize := by
    simpa only [Nat.mul_comm] using Nat.mul_add_lt_mul_of_lt_of_lt hP₁ hcur
  have h2_lt : P₂ * st.pageSize + cur < st.totalPages * st.pageSize := by
    simpa only [Nat.mul_comm] using Nat.mul_add_lt_mul_of_lt_of_lt hP₂ hcur
  have htot_ge : st.totalPages * st.pageSize ≤ st.totalItems := by
    rw [st.totalItems_eq]
    omega
  refine ⟨⟨h1_lt.trans_le htot_ge, h2_lt.trans_le htot_ge⟩, fun arr side idx => ?_⟩
  unfold toPhysWith
  dsimp only
  split_ifs with hlt
  · set P := st.pageOf side (idx / st.pageSize)
    set off := idx % st.pageSize
    by_cases ho_eq : off = cur
    · rw [ho_eq, heff₁_cur, heff₀_cur]
      split_ifs with h1 h2
      · exact h1 ▸ PhysSwap.apply_p₂ sw arr
      · exact h2 ▸ PhysSwap.apply_p₁ sw arr
      · exact PhysSwap.apply_of_ne sw arr
          (fun h => h1 (Nat.eq_of_mul_eq_mul_right hB (Nat.add_right_cancel h)))
          (fun h => h2 (Nat.eq_of_mul_eq_mul_right hB (Nat.add_right_cancel h)))
    · rw [heff_ne P off ho_eq]
      have hne_mod (Q : ℕ) (h : eff₀ P off * st.pageSize + off = Q * st.pageSize + cur) : False :=
        ho_eq (Nat.eq_of_add_mul_eq (Nat.mod_lt idx hB) hcur
          (by simpa only [Nat.add_comm] using h)).1
      exact PhysSwap.apply_of_ne sw arr (hne_mod P₁) (hne_mod P₂)
  · have hge : st.totalPages * st.pageSize ≤
        st.tailPhys side (idx - st.fullPages side * st.pageSize) := denseOfCirc_ge _ _ _
    exact PhysSwap.apply_of_ne sw arr
      (Nat.ne_of_gt (h1_lt.trans_le hge)) (Nat.ne_of_gt (h2_lt.trans_le hge))

/-- Active-job structural invariant for `promote`, `demoteSwap`, and `demoteBuild`. -/
@[expose] def JobValid (st : PagePairState) : Prop :=
  match st.job with
  | .idle => True
  | .promote s cur =>
    cur ≤ st.pageSize ∧ st.pageSize < st.tailCount s ∧
      ∀ u < cur, st.tailPhys s u = st.totalPages * st.pageSize + u
  | .demoteSwap s cur =>
    cur ≤ st.pageSize ∧ 0 < st.fullPages s ∧
      st.pageOf s (st.fullPages s - 1) < st.totalPages - 1
  | .demoteBuild s cur =>
    cur ≤ st.pageSize ∧ 0 < st.fullPages s ∧
      st.pageOf s (st.fullPages s - 1) = st.totalPages - 1 ∧
      st.tailCount s < 3 * st.pageSize ∧
      st.tailCount false + st.tailCount true ≤ 7 * st.pageSize ∧
      ∀ u < cur,
        let k := (st.tailHead s + 3 * st.pageSize + u) % (4 * st.pageSize)
        let res := ((st.totalPages - 1) * st.pageSize + u) % (8 * st.pageSize)
        st.tailRes s k = res ∧ st.tailOwnerSide res = s ∧ st.tailOwnerRing res = k

/-- Tail deviation from the interior target `2 * B`. -/
@[expose] def dev (B q r : ℕ) : ℕ :=
  max (r - 2 * B) (if 0 < q then 2 * B - r else 0)

/-- Summed tail deviation across `false` and `true`. -/
@[expose] def phi (st : PagePairState) : ℕ :=
  dev st.pageSize (st.fullPages false) (st.tailCount false) +
    dev st.pageSize (st.fullPages true) (st.tailCount true)

/-- Remaining ticks (`≤ 2 * B + 2`) until `st.job` commits to `.idle`. -/
@[expose] def remTicks (st : PagePairState) : ℕ :=
  match st.job with
  | .idle => 0
  | .promote _ cur => st.pageSize + 1 - cur
  | .demoteSwap _ cur => 2 * st.pageSize + 2 - cur
  | .demoteBuild _ cur => st.pageSize + 1 - cur

/-- Drift bound on the active job's own side with slack `K_side` (`6 * B + 2` at rest). -/
@[expose] def ActiveSideBound (st : PagePairState) (K_side : ℕ) : Prop :=
  match st.job with
  | .idle => True
  | .promote s _ =>
    16 * (3 * st.pageSize - st.tailCount s) + st.remTicks ≤ K_side
  | .demoteSwap s _ | .demoteBuild s _ =>
    16 * (st.tailCount s - st.pageSize) + st.remTicks ≤ K_side

/-- Parametrized rebalance and hysteresis invariant with at most `slack ≤ 16` pending background
ticks remaining before restoring the resting potential and side-drift bounds (`WellBalanced`). -/
structure DriftInv (st : PagePairState) (slack : ℕ) : Prop where
  /-- Underlying structural bijection invariant (`toPhys` maps virtual slots bijectively onto
  `[0, totalItems)`). -/
  valid : st.Valid
  /-- Minimum page size `32 ≤ st.pageSize`, keeping hysteresis and slack arithmetic bounded. -/
  pageSize_ge : 32 ≤ st.pageSize
  /-- Structural invariant for the currently active `PageJob` (`promote`, `demoteSwap`, or
  `demoteBuild`). -/
  jobValid : st.JobValid
  /-- Pending tick slack `slack ≤ 16` accumulated since the last `WellBalanced` state. -/
  slack_le : slack ≤ 16
  /-- Global tail-deviation potential bound (`16 * phi ≤ 24 * B - 8` when idle, and
  `16 * phi + remTicks ≤ 28 * B + slack` while a page job is active). -/
  pot_bound : if st.job = .idle then
      16 * st.phi ≤ 24 * st.pageSize - 8
    else
      16 * st.phi + st.remTicks ≤ 28 * st.pageSize + slack
  /-- Active-side tail-drift bound `ActiveSideBound (6 * B + 2 + slack)` protecting the active
  job's side from crossing its opposite threshold before commit. -/
  side_bound : st.ActiveSideBound (6 * st.pageSize + 2 + slack)

/-- **Hysteresis & Deamortization Invariant (`WellBalanced`).**
Zero-slack specialization `st.DriftInv 0` preserved by `stepAppend` (`≤ 16` physical swaps) and
`stepPopBack` (`≤ 17` physical swaps), guaranteeing `32 ≤ pageSize`, `Valid`, `JobValid`,
`4 * tailCount s ≤ 15 * B`, `4 * (tailCount false + tailCount true) ≤ 23 * B`, and
`0 < tailCount s` whenever `0 < virtLen s`. -/
abbrev WellBalanced (st : PagePairState) : Prop :=
  st.DriftInv 0

private theorem DriftInv.phi_le {st : PagePairState} {slack : ℕ} (hd : DriftInv st slack) :
    16 * st.phi ≤ 28 * st.pageSize + slack := by
  have hp := hd.pot_bound
  have hB := hd.pageSize_ge
  split_ifs at hp <;> omega

/-- Per-side tail-count bound `4 * st.tailCount side ≤ 15 * st.pageSize` under `WellBalanced`. -/
theorem WellBalanced.tailCount_le {st : PagePairState} (hw : st.WellBalanced) (side : Bool) :
    4 * st.tailCount side ≤ 15 * st.pageSize := by
  have hp := hw.phi_le
  unfold phi dev at hp
  cases side <;> omega

private theorem WellBalanced.tailSum_le {st : PagePairState} (hw : st.WellBalanced) :
    4 * (st.tailCount false + st.tailCount true) ≤ 23 * st.pageSize := by
  have hp := hw.phi_le
  unfold phi dev at hp
  omega

/-- Any side with positive virtual length (`0 < st.virtLen side`) has a nonempty tail under
`WellBalanced`. -/
theorem WellBalanced.tailCount_pos_of_virtLen {st : PagePairState} (hw : st.WellBalanced)
    {side : Bool} (hv : 0 < st.virtLen side) :
    0 < st.tailCount side := by
  by_cases hq : 0 < st.fullPages side
  · have hp := hw.phi_le
    have hB := hw.pageSize_ge
    unfold phi dev at hp
    cases side <;> simp only [hq, ↓reduceIte] at hp <;> omega
  · have hq0 : st.fullPages side = 0 := by omega
    unfold virtLen at hv
    rw [hq0, Nat.zero_mul, Nat.zero_add] at hv
    exact hv

private def swapTailSlotsState (st : PagePairState) (p₁ p₂ : ℕ) : PagePairState :=
  let M := 8 * st.pageSize
  let r₁ := p₁ % M
  let r₂ := p₂ % M
  let s₁ := st.tailOwnerSide r₁
  let k₁ := st.tailOwnerRing r₁
  let s₂ := st.tailOwnerSide r₂
  let k₂ := st.tailOwnerRing r₂
  { st with
    tailRes := set2 (set2 st.tailRes s₁ k₁ r₂) s₂ k₂ r₁
    tailOwnerSide := Function.update (Function.update st.tailOwnerSide r₁ s₂) r₂ s₁
    tailOwnerRing := Function.update (Function.update st.tailOwnerRing r₁ k₂) r₂ k₁ }

/-- Swap physical tail slots `p₁` and `p₂` in the tail directory (emitting `[]` if `p₁ = p₂`,
otherwise `[⟨p₁, p₂⟩]`). -/
def swapTailSlots (st : PagePairState) (p₁ p₂ : ℕ) : PagePairState × List PhysSwap :=
  if p₁ = p₂ then (st, []) else (st.swapTailSlotsState p₁ p₂, [⟨p₁, p₂⟩])

private def startSideJob (st : PagePairState) (s : Bool) : Option PageJob :=
  if 11 * st.pageSize ≤ 4 * st.tailCount s then
    some (.promote s 0)
  else if 0 < st.fullPages s ∧ 4 * st.tailCount s ≤ 5 * st.pageSize then
    if st.pageOf s (st.fullPages s - 1) = st.totalPages - 1 then
      some (.demoteBuild s 0)
    else
      some (.demoteSwap s 0)
  else
    none

/-- Launch a background promotion or demotion job if `st.job = .idle` and either side has crossed
its hysteresis threshold (`4 * r ≥ 11 * B` or `0 < q ∧ 4 * r ≤ 5 * B`). -/
def maybeStartJob (st : PagePairState) : PagePairState :=
  match st.job with
  | .idle =>
    match st.startSideJob false with
    | some j => { st with job := j }
    | none =>
      match st.startSideJob true with
      | some j => { st with job := j }
      | none => st
  | _ => st

private def commitPromoteState (st : PagePairState) (s : Bool) : PagePairState :=
  let B := st.pageSize
  let Q := st.totalPages
  let q_s := st.fullPages s
  { st with
    fullPages := Function.update st.fullPages s (q_s + 1)
    tailCount := Function.update st.tailCount s (st.tailCount s - B)
    tailHead := Function.update st.tailHead s ((st.tailHead s + B) % (4 * B))
    pageOf := set2 st.pageOf s q_s Q
    ownerSide := Function.update st.ownerSide Q s
    ownerVp := Function.update st.ownerVp Q q_s
    job := .idle }

/-- Transpose two physical pages `p₁` and `p₂` in the page directory (`pageOf`, `ownerSide`,
`ownerVp`), leaving all other fields unchanged. -/
@[expose] def swapPhysPages (st : PagePairState) (p₁ p₂ : ℕ) : PagePairState :=
  let s₁ := st.ownerSide p₁
  let vp₁ := st.ownerVp p₁
  let s₂ := st.ownerSide p₂
  let vp₂ := st.ownerVp p₂
  { st with
    pageOf := fun s vp =>
      if s = s₂ ∧ vp = vp₂ then p₁ else if s = s₁ ∧ vp = vp₁ then p₂ else st.pageOf s vp
    ownerSide := Function.update (Function.update st.ownerSide p₁ s₂) p₂ s₁
    ownerVp := Function.update (Function.update st.ownerVp p₁ vp₂) p₂ vp₁ }

private def commitDemoteSwapState (st : PagePairState) (s : Bool) : PagePairState :=
  { st.swapPhysPages (st.pageOf s (st.fullPages s - 1)) (st.totalPages - 1) with
    job := .demoteBuild s 0 }

private def commitDemoteBuildState (st : PagePairState) (s : Bool) : PagePairState :=
  let B := st.pageSize
  { st with
    fullPages := Function.update st.fullPages s (st.fullPages s - 1)
    tailCount := Function.update st.tailCount s (st.tailCount s + B)
    tailHead := Function.update st.tailHead s ((st.tailHead s + 3 * B) % (4 * B))
    job := .idle }

private def tickOne (st : PagePairState) : PagePairState × List PhysSwap :=
  let B := st.pageSize
  let Q := st.totalPages
  match st.job with
  | .idle => (st, [])
  | .promote s cur =>
    if cur < B then
      let (st₁, sws) := st.swapTailSlots (st.tailPhys s cur) (Q * B + cur)
      ({ st₁ with job := .promote s (cur + 1) }, sws)
    else
      (st.commitPromoteState s, [])
  | .demoteSwap s cur =>
    let P_dem := st.pageOf s (st.fullPages s - 1)
    let P_last := Q - 1
    if cur < B then
      ({ st with job := .demoteSwap s (cur + 1) }, [⟨P_dem * B + cur, P_last * B + cur⟩])
    else
      (st.commitDemoteSwapState s, [])
  | .demoteBuild s cur =>
    if cur < B then
      let k_cur := (st.tailHead s + 3 * B + cur) % (4 * B)
      let res_cur := ((Q - 1) * B + cur) % (8 * B)
      ({ st with
          tailRes := set2 st.tailRes s k_cur res_cur
          tailOwnerSide := Function.update st.tailOwnerSide res_cur s
          tailOwnerRing := Function.update st.tailOwnerRing res_cur k_cur
          job := .demoteBuild s (cur + 1) }, [])
    else
      (st.commitDemoteBuildState s, [])

/-- Advance one step of the active background promotion/demotion job (emitting at most `1`
`PhysSwap`) and immediately launch the next pending job if `.idle` is reached. -/
def tick (st : PagePairState) : PagePairState × List PhysSwap :=
  let (st₁, sws) := st.tickOne
  (st₁.maybeStartJob, sws)

/-- Raw tail append allocating physical slot `st.totalItems` to `(side, st.virtLen side)` via a
fixed number of tail-directory updates (`0` physical swaps). -/
def rawAppend (st : PagePairState) (side : Bool) : PagePairState :=
  let B := st.pageSize
  let r_s := st.tailCount side
  let k_new := st.ringSlot side r_s
  let res_new := st.totalItems % (8 * B)
  { st with
    tailCount := Function.update st.tailCount side (r_s + 1)
    tailRes := set2 st.tailRes side k_new res_new
    tailOwnerSide := Function.update st.tailOwnerSide res_new side
    tailOwnerRing := Function.update st.tailOwnerRing res_new k_new }

/-- Deamortized virtual append: allocates physical slot `st.totalItems` at `(side, st.virtLen side)`
and runs `16` background rebalance ticks (`≤ 16` physical swaps). -/
def stepAppend (st : PagePairState) (side : Bool) : PagePairState × List PhysSwap :=
  iterSwaps tick 16 ((st.rawAppend side).maybeStartJob)

/-- Raw tail pop removing `(side, st.virtLen side - 1)` and freeing physical slot
`st.totalItems - 1` via at most `1` physical swap. -/
def rawPopBack (st : PagePairState) (side : Bool) : PagePairState × List PhysSwap :=
  let r_s := st.tailCount side
  let res := st.swapTailSlots (st.tailPhys side (r_s - 1)) (st.totalItems - 1)
  ({ res.1 with tailCount := Function.update res.1.tailCount side (r_s - 1) }, res.2)

/-- Deamortized virtual popBack: removes `(side, st.virtLen side - 1)`, frees physical slot
`st.totalItems - 1`, and runs `16` background rebalance ticks (`≤ 17` physical swaps total). -/
def stepPopBack (st : PagePairState) (side : Bool) : PagePairState × List PhysSwap :=
  let res₀ := st.rawPopBack side
  let res₁ := iterSwaps tick 16 res₀.1.maybeStartJob
  (res₁.1, res₀.2 ++ res₁.2)

private theorem Valid.with_job {st : PagePairState} (hv : st.Valid) (j : PageJob) :
    ({ st with job := j } : PagePairState).Valid :=
  ⟨hv.pageSize_pos, hv.tailCount_lt, hv.tailHead_lt, hv.page_lt, hv.owner_pageOf,
    hv.pageOf_owner, hv.tailRes_lt, hv.tail_lt, hv.owner_tail, hv.tail_owner⟩

private theorem phi_eq_add_other {st st' : PagePairState} {s : Bool}
    (hps : st'.pageSize = st.pageSize)
    (hfp : ∀ side ≠ s, st'.fullPages side = st.fullPages side)
    (htc : ∀ side ≠ s, st'.tailCount side = st.tailCount side) :
    st'.phi + dev st.pageSize (st.fullPages s) (st.tailCount s) =
      st.phi + dev st.pageSize (st'.fullPages s) (st'.tailCount s) := by
  unfold phi
  rw [hps]
  cases s
  · rw [hfp true (by decide), htc true (by decide)]
    omega
  · rw [hfp false (by decide), htc false (by decide)]
    omega

private theorem commit_phi_le {st st₁ : PagePairState} {slack : ℕ} {s : Bool}
    (hd : DriftInv st slack) (hne : st.job ≠ .idle) (hrem : st.remTicks = 1)
    (hps : st₁.pageSize = st.pageSize)
    (hfp_o : ∀ side ≠ s, st₁.fullPages side = st.fullPages side)
    (htc_o : ∀ side ≠ s, st₁.tailCount side = st.tailCount side)
    (hdev : 16 * dev st.pageSize (st₁.fullPages s) (st₁.tailCount s) + 4 * st.pageSize ≤
      16 * dev st.pageSize (st.fullPages s) (st.tailCount s) + 2 + 2 * slack) :
    16 * st₁.phi ≤ 24 * st.pageSize + 49 := by
  have hp_b := hd.pot_bound
  have hsl := hd.slack_le
  rw [ite_eq_right hne, hrem] at hp_b
  have := phi_eq_add_other hps hfp_o htc_o
  omega

private theorem ringSlot_of_shift_head {st st' : PagePairState} {s : Bool} {d : ℕ}
    (hps : st'.pageSize = st.pageSize)
    (hth : st'.tailHead = Function.update st.tailHead s ((st.tailHead s + d) % (4 * st.pageSize)))
    (side : Bool) (t : ℕ) :
    st'.ringSlot side t =
      if side = s then (st.tailHead s + (d + t)) % (4 * st.pageSize) else st.ringSlot side t := by
  unfold ringSlot
  rw [hps, hth, Function.update_apply]
  split_ifs with hs
  · rw [Nat.mod_add_mod, Nat.add_assoc]
  · rfl

private theorem toPhys_eq_of_page_transfer {st₀ st₁ : PagePairState} {s : Bool} {P_new : ℕ}
    (hB : 0 < st₀.pageSize) (hps : st₁.pageSize = st₀.pageSize)
    (heff₀ : ∀ P u, st₀.effPage P u = P) (heff₁ : ∀ P u, st₁.effPage P u = P)
    (hfp_s : st₁.fullPages s = st₀.fullPages s + 1)
    (hfp_o : ∀ side ≠ s, st₁.fullPages side = st₀.fullPages side)
    (htc_le : st₀.pageSize ≤ st₀.tailCount s)
    (htc_s : st₁.tailCount s = st₀.tailCount s - st₀.pageSize)
    (htc_o : ∀ side ≠ s, st₁.tailCount side = st₀.tailCount side)
    (hpo_new : st₁.pageOf s (st₀.fullPages s) = P_new)
    (hpo_old : ∀ side vp, vp < st₀.fullPages side → st₁.pageOf side vp = st₀.pageOf side vp)
    (hbridge : ∀ u < st₀.pageSize, st₀.tailPhys s u = P_new * st₀.pageSize + u)
    (htp : ∀ side t', t' < st₁.tailCount side →
      st₁.tailPhys side t' = st₀.tailPhys side (if side = s then st₀.pageSize + t' else t')) :
    st₁.virtLen = st₀.virtLen ∧
    st₁.totalItems = st₀.totalItems ∧
    ∀ side idx, idx < st₀.virtLen side → st₁.toPhys side idx = st₀.toPhys side idx := by
  have hvirt : st₁.virtLen = st₀.virtLen := by
    ext side
    unfold virtLen
    rw [hps]
    by_cases hs : side = s
    · subst hs
      rw [hfp_s, htc_s, Nat.add_mul, Nat.one_mul]
      omega
    · rw [hfp_o side hs, htc_o side hs]
  refine ⟨hvirt, by simp [totalItems, hvirt], fun side idx hidx => ?_⟩
  unfold toPhys toPhysWith
  dsimp only
  rw [hps]
  by_cases hs : side = s
  · subst hs
    rw [hfp_s]
    by_cases hlt0 : idx < st₀.fullPages side * st₀.pageSize
    · have hlt1 : idx < (st₀.fullPages side + 1) * st₀.pageSize := by
        rw [Nat.add_mul, Nat.one_mul]
        omega
      rw [ite_eq_left hlt1, ite_eq_left hlt0, heff₁, heff₀,
        hpo_old side _ ((Nat.div_lt_iff_lt_mul hB).mpr hlt0)]
    · by_cases hlt1 : idx < (st₀.fullPages side + 1) * st₀.pageSize
      · rw [ite_eq_left hlt1, ite_eq_right hlt0, heff₁]
        have h1 := (Nat.le_div_iff_mul_le hB).mpr (Nat.le_of_not_lt hlt0)
        have h2 := (Nat.div_lt_iff_lt_mul hB).mpr hlt1
        have hvp : idx / st₀.pageSize = st₀.fullPages side := by omega
        have hdm := Nat.div_add_mod idx st₀.pageSize
        rw [hvp, Nat.mul_comm st₀.pageSize (st₀.fullPages side)] at hdm
        have hu : idx % st₀.pageSize = idx - st₀.fullPages side * st₀.pageSize := by omega
        rw [hvp, hpo_new, ← hu, hbridge _ (Nat.mod_lt idx hB)]
      · rw [ite_eq_right hlt1, ite_eq_right hlt0]
        have ht'_lt : idx - (st₀.fullPages side + 1) * st₀.pageSize < st₁.tailCount side := by
          unfold virtLen at hidx
          rw [htc_s]
          rw [Nat.add_mul, Nat.one_mul] at hlt1 ⊢
          omega
        rw [htp side _ ht'_lt, ite_eq_left rfl]
        congr 1
        rw [Nat.add_mul, Nat.one_mul] at *
        omega
  · rw [hfp_o side hs]
    split_ifs with hlt
    · rw [heff₁, heff₀, hpo_old side _ ((Nat.div_lt_iff_lt_mul hB).mpr hlt)]
    · have ht_lt : idx - st₀.fullPages side * st₀.pageSize < st₁.tailCount side := by
        rw [htc_o side hs]
        unfold virtLen at hidx
        omega
      simpa only [hs, ↓reduceIte] using htp side _ ht_lt

/-- Specification of `swapTailSlots`: preserves `Valid` and all non-tail metadata, emits at most
`1` swap in `[0, st.totalItems)`, exchanges `p₁` and `p₂` in `tailPhys`, and preserves `virtAt`
across both virtual arrays. -/
theorem swapTailSlots_spec {st : PagePairState} (hv : st.Valid) {p₁ p₂ : ℕ}
    (hp₁_lo : st.totalPages * st.pageSize ≤ p₁) (hp₁_hi : p₁ < st.totalItems)
    (hp₂_lo : st.totalPages * st.pageSize ≤ p₂) (hp₂_hi : p₂ < st.totalItems) :
    let res := st.swapTailSlots p₁ p₂
    let st' := res.1
    let sws := res.2
    st'.Valid ∧
    st'.pageSize = st.pageSize ∧
    st'.fullPages = st.fullPages ∧
    st'.tailCount = st.tailCount ∧
    st'.tailHead = st.tailHead ∧
    st'.pageOf = st.pageOf ∧
    st'.ownerSide = st.ownerSide ∧
    st'.ownerVp = st.ownerVp ∧
    st'.job = st.job ∧
    sws.length ≤ 1 ∧
    (∀ sw ∈ sws, sw.p₁ < st.totalItems ∧ sw.p₂ < st.totalItems) ∧
    (∀ s t, t < st.tailCount s →
      st'.tailPhys s t =
        if st.tailPhys s t = p₁ then p₂
        else if st.tailPhys s t = p₂ then p₁
        else st.tailPhys s t) ∧
    (∀ {α : Type*} (arr : ℕ → α) (s : Bool) (idx : ℕ), idx < st.virtLen s →
      st'.virtAt (applySwaps sws arr) s idx = st.virtAt arr s idx) := by
  unfold swapTailSlots
  by_cases hp_eq : p₁ = p₂
  · rw [ite_eq_left hp_eq]
    refine ⟨hv, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.zero_le 1, by simp, fun s t _ => ?_,
      fun _ _ _ _ => rfl⟩
    subst hp_eq
    split_ifs with h <;> simp [h]
  · rw [ite_eq_right hp_eq]
    set st' := st.swapTailSlotsState p₁ p₂
    set M := 8 * st.pageSize
    have htot_hi : st.totalItems < st.totalPages * st.pageSize + M := by
      rw [st.totalItems_eq]
      have := hv.tailSum_lt
      omega
    have hr_ne : p₁ % M ≠ p₂ % M := fun h =>
      hp_eq (mod_inj_of_range hp₁_lo (hp₁_hi.trans htot_hi) hp₂_lo (hp₂_hi.trans htot_hi) h)
    obtain ⟨_, ht₁_lt, _, htp₁, htr₁⟩ := hv.tail_of_owner hp₁_lo hp₁_hi rfl rfl
    obtain ⟨_, ht₂_lt, _, htp₂, _⟩ := hv.tail_of_owner hp₂_lo hp₂_hi rfl rfl
    have hmatch {p s t} (hplo : st.totalPages * st.pageSize ≤ p) (hphi : p < st.totalItems)
        (ht : t < st.tailCount s) :
        st.tailRes s (st.ringSlot s t) = p % M ↔
          s = st.tailOwnerSide (p % M) ∧ st.ringSlot s t = st.tailOwnerRing (p % M) :=
      ⟨fun hr => by
        obtain ⟨hos, hor⟩ := hv.owner_tail s t ht
        exact ⟨(hr ▸ hos).symm, (hr ▸ hor).symm⟩,
       fun ⟨hs, hrk⟩ => let ⟨_, _, _, _, hr⟩ := hv.tail_of_owner hplo hphi hs hrk; hr⟩
    have hsk_ne : ¬(st.tailOwnerSide (p₁ % M) = st.tailOwnerSide (p₂ % M) ∧
        st.tailOwnerRing (p₁ % M) = st.tailOwnerRing (p₂ % M)) := fun ⟨hs, hk⟩ =>
      hr_ne (htr₁.symm.trans (let ⟨_, _, _, _, h⟩ := hv.tail_of_owner hp₂_lo hp₂_hi hs hk; h))
    have htp_iff : ∀ {p s t}, st.totalPages * st.pageSize ≤ p → p < st.totalItems →
        t < st.tailCount s → (st.tailPhys s t = p ↔ st.tailRes s (st.ringSlot s t) = p % M) :=
      fun hplo hphi ht => ⟨fun h => (hv.tailPhys_mod ht).symm.trans (congrArg (· % M) h),
        fun h => mod_inj_of_range (denseOfCirc_ge _ _ _) ((hv.tail_lt _ _ ht).trans htot_hi)
          hplo (hphi.trans htot_hi) ((hv.tailPhys_mod ht).trans h)⟩
    have hres_eq (s : Bool) (t : ℕ) (ht : t < st.tailCount s) :
        st'.tailRes s (st'.ringSlot s t) =
          if st.tailRes s (st.ringSlot s t) = p₁ % M then p₂ % M
          else if st.tailRes s (st.ringSlot s t) = p₂ % M then p₁ % M
          else st.tailRes s (st.ringSlot s t) :=
      set2_swap_apply (f := st.tailRes) (v₁ := p₁ % M) (v₂ := p₂ % M) hsk_ne
        (hmatch hp₁_lo hp₁_hi ht) (hmatch hp₂_lo hp₂_hi ht)
    have htp_formula : ∀ s t, t < st.tailCount s →
        st'.tailPhys s t =
          if st.tailPhys s t = p₁ then p₂
          else if st.tailPhys s t = p₂ then p₁
          else st.tailPhys s t := fun s t ht => by
      have hres := hres_eq s t ht
      simp only [htp_iff hp₁_lo hp₁_hi ht, htp_iff hp₂_lo hp₂_hi ht]
      split_ifs with h1 h2
      · exact tailPhys_eq_of_mod (hres.trans (ite_eq_left h1)) hp₂_lo (hp₂_hi.trans htot_hi)
      · exact tailPhys_eq_of_mod (hres.trans ((ite_eq_right h1).trans (ite_eq_left h2)))
          hp₁_lo (hp₁_hi.trans htot_hi)
      · exact hv.tailPhys_transfer ht rfl (hres.trans ((ite_eq_right h1).trans (ite_eq_right h2)))
          (denseOfCirc_ge _ _ _) ((hv.tail_lt s t ht).trans htot_hi)
    have hv' : st'.Valid :=
      hv.of_same_pages_partition (s₀ := false) rfl rfl rfl rfl rfl (hv.tailCount_lt false)
        (fun _ _ => rfl) (hv.tailHead_lt false) (fun _ _ => rfl)
        (fun s t ht => by
          have hres := hres_eq s t ht
          have hinv := set2_swap_inv hr_ne hsk_ne (hv.owner_tail s t ht)
            (hmatch hp₁_lo hp₁_hi ht) (hmatch hp₂_lo hp₂_hi ht)
          have htp' := htp_formula s t ht
          simp only [htp_iff hp₁_lo hp₁_hi ht, htp_iff hp₂_lo hp₂_hi ht] at htp'
          dsimp only at hinv
          rw [show set2 (set2 st.tailRes _ _ _) _ _ _ s (st.ringSlot s t) = _ from hres] at hinv
          split_ifs at hres hinv htp' with h1 h2
          · exact Or.inr ⟨p₂, hp₂_hi, hres, hinv.1, hinv.2, htp'⟩
          · exact Or.inr ⟨p₁, hp₁_hi, hres, hinv.1, hinv.2, htp'⟩
          · exact Or.inl ⟨t, ht, hres, hinv.1, hinv.2, htp' ▸ hv.tail_lt s t ht⟩)
        (fun p hplo hphi => by
          by_cases hp1 : p = p₁
          · exact ⟨_, _, ht₂_lt, by
              rw [htp_formula _ _ ht₂_lt, htp₂, ite_eq_right (Ne.symm hp_eq), ite_eq_left rfl, hp1]⟩
          · by_cases hp2 : p = p₂
            · exact ⟨_, _, ht₁_lt, by rw [htp_formula _ _ ht₁_lt, htp₁, ite_eq_left rfl, hp2]⟩
            · obtain ⟨_, htp, htpp⟩ := hv.tail_owner p hplo hphi
              exact ⟨_, _, htp,
                by rw [htp_formula _ _ htp, htpp, ite_eq_right hp1, ite_eq_right hp2]⟩)
    refine ⟨hv', rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, le_rfl,
      fun sw hsw => (List.mem_singleton.mp hsw) ▸ ⟨hp₁_hi, hp₂_hi⟩,
      htp_formula, fun arr s idx hidx => ?_⟩
    unfold virtAt toPhys toPhysWith
    dsimp only [st', swapTailSlotsState]
    split_ifs with hlt
    · have hlt_tot := hv.toPhysWith_fullSlot_lt st.effPage (fun _ hP off _ => hv.effPage_lt hP off)
        hlt
      exact PhysSwap.apply_of_ne ⟨p₁, p₂⟩ arr
        (Nat.ne_of_lt (hlt_tot.trans_le hp₁_lo)) (Nat.ne_of_lt (hlt_tot.trans_le hp₂_lo))
    · change applySwaps [⟨p₁, p₂⟩] arr (st'.tailPhys s _) = _
      rw [htp_formula s _ (Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hlt) hidx)]
      split_ifs with h1 h2
      · exact h1 ▸ PhysSwap.apply_p₂ ⟨p₁, p₂⟩ arr
      · exact h2 ▸ PhysSwap.apply_p₁ ⟨p₁, p₂⟩ arr
      · exact PhysSwap.apply_of_ne ⟨p₁, p₂⟩ arr h1 h2

private theorem swapTailSlots_preserves_staged {st : PagePairState} (hv : st.Valid)
    {p₁ p₂ : ℕ}
    (hsw_b : ∀ sw ∈ (st.swapTailSlots p₁ p₂).2,
      st.totalPages * st.pageSize ≤ sw.p₁ ∧ sw.p₁ < st.totalItems ∧
      st.totalPages * st.pageSize ≤ sw.p₂ ∧ sw.p₂ < st.totalItems)
    {s : Bool} {k res : ℕ}
    (hk_ne : ∀ t < st.tailCount s, st.ringSlot s t ≠ k)
    (hres_ne : ∀ p, st.totalPages * st.pageSize ≤ p → p < st.totalItems →
      p % (8 * st.pageSize) ≠ res) :
    let st' := (st.swapTailSlots p₁ p₂).1
    st'.tailRes s k = st.tailRes s k ∧
    st'.tailOwnerSide res = st.tailOwnerSide res ∧
    st'.tailOwnerRing res = st.tailOwnerRing res := by
  dsimp only
  unfold swapTailSlots swapTailSlotsState
  split_ifs with hp_eq
  · exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨hp₁_lo, hp₁_hi, hp₂_lo, hp₂_hi⟩ :=
      hsw_b ⟨p₁, p₂⟩ (by simp [swapTailSlots, hp_eq])
    have hc_of_tail {p} (hlo : st.totalPages * st.pageSize ≤ p) (hhi : p < st.totalItems)
        (h : s = st.tailOwnerSide (p % (8 * st.pageSize)) ∧
          k = st.tailOwnerRing (p % (8 * st.pageSize))) : False :=
      let ⟨t, ht, hrs, _, _⟩ := hv.tail_of_owner hlo hhi h.1 h.2
      hk_ne t ht hrs
    have hc₁ := hc_of_tail hp₁_lo hp₁_hi
    have hc₂ := hc_of_tail hp₂_lo hp₂_hi
    have hnr₁ : res ≠ p₁ % (8 * st.pageSize) := (hres_ne p₁ hp₁_lo hp₁_hi).symm
    have hnr₂ : res ≠ p₂ % (8 * st.pageSize) := (hres_ne p₂ hp₂_lo hp₂_hi).symm
    refine ⟨?_, ?_, ?_⟩
    · change set2 (set2 st.tailRes _ _ _) _ _ _ s k = _
      rw [set2_of_ne _ _ _ _ _ _ hc₂, set2_of_ne _ _ _ _ _ _ hc₁]
    · change Function.update (Function.update st.tailOwnerSide _ _) _ _ res = _
      rw [Function.update_of_ne hnr₂, Function.update_of_ne hnr₁]
    · change Function.update (Function.update st.tailOwnerRing _ _) _ _ res = _
      rw [Function.update_of_ne hnr₂, Function.update_of_ne hnr₁]

/-- Launching a fresh background job leaves every virtual-to-physical coordinate `toPhys`
unchanged. -/
theorem maybeStartJob_toPhys (st : PagePairState) (side : Bool) (idx : ℕ) :
    (maybeStartJob st).toPhys side idx = st.toPhys side idx := by
  unfold maybeStartJob
  cases hj : st.job <;> try rfl
  dsimp only
  have hside : ∀ (s : Bool) (j : PageJob), st.startSideJob s = some j →
      ({ st with job := j } : PagePairState).toPhys side idx = st.toPhys side idx := by
    intro s j hs
    unfold startSideJob at hs
    have hcases : j = .promote s 0 ∨ j = .demoteBuild s 0 ∨ j = .demoteSwap s 0 := by
      split_ifs at hs <;> simp only [Option.some.injEq] at hs <;> simp [hs]
    unfold toPhys toPhysWith tailPhys ringSlot effPage totalPages
    rw [hj]
    rcases hcases with rfl | rfl | rfl <;> simp
  split
  · rename_i j h0
    exact hside false j h0
  · split
    · rename_i j h1
      exact hside true j h1
    · rfl

private theorem ActiveSideBound.mono {st : PagePairState} {K₁ K₂ : ℕ}
    (ha : st.ActiveSideBound K₁) (hle : K₁ ≤ K₂) : st.ActiveSideBound K₂ := by
  unfold ActiveSideBound at ha ⊢
  cases hj : st.job <;> simp only [hj] at ha ⊢ <;> omega

private theorem DriftInv.mono {st : PagePairState} {s₁ s₂ : ℕ}
    (hd : DriftInv st s₁) (hle : s₁ ≤ s₂) (hs₂ : s₂ ≤ 16) : DriftInv st s₂ where
  valid := hd.valid
  pageSize_ge := hd.pageSize_ge
  jobValid := hd.jobValid
  slack_le := hs₂
  pot_bound := by
    have hp := hd.pot_bound
    split_ifs at hp ⊢ <;> omega
  side_bound := hd.side_bound.mono (by omega)

/-- Launching a pending job from an idle `Valid` state with `32 ≤ st.pageSize` and
`16 * st.phi ≤ 26 * st.pageSize - 2` immediately yields a `WellBalanced` state. -/
theorem maybeStartJob_wellBalanced {st : PagePairState}
    (hv : st.Valid) (hB : 32 ≤ st.pageSize) (hj : st.job = .idle)
    (hphi : 16 * st.phi ≤ 26 * st.pageSize - 2) :
    st.maybeStartJob.WellBalanced := by
  have hside_some : ∀ (s : Bool) (j : PageJob), st.startSideJob s = some j →
      DriftInv { st with job := j } 0 := by
    intro s j hs
    unfold startSideJob at hs
    split_ifs at hs with h11 h5 hlast <;> simp only [Option.some.injEq] at hs <;> subst hs
    · refine ⟨hv.with_job _, hB,
        ⟨Nat.zero_le _, show st.pageSize < st.tailCount s by omega,
          fun _ hu => absurd hu (Nat.not_lt_zero _)⟩,
        Nat.zero_le 16, ?_, ?_⟩
      · rw [ite_eq_right (by rintro ⟨⟩)]
        change 16 * st.phi + (st.pageSize + 1 - 0) ≤ 28 * st.pageSize + 0
        omega
      · dsimp only [ActiveSideBound, remTicks]
        omega
    · refine ⟨hv.with_job _, hB,
        ⟨Nat.zero_le _, h5.1, hlast, show st.tailCount s < 3 * st.pageSize by omega,
          by
            dsimp only
            unfold phi dev at hphi
            cases s <;> split_ifs at hphi <;> omega,
          fun _ hu => absurd hu (Nat.not_lt_zero _)⟩,
        Nat.zero_le 16, ?_, ?_⟩
      · rw [ite_eq_right (by rintro ⟨⟩)]
        change 16 * st.phi + (st.pageSize + 1 - 0) ≤ 28 * st.pageSize + 0
        omega
      · dsimp only [ActiveSideBound, remTicks]
        omega
    · have hp_lt := hv.page_lt s (st.fullPages s - 1) (by omega)
      refine ⟨hv.with_job _, hB,
        ⟨Nat.zero_le _, h5.1, show st.pageOf s (st.fullPages s - 1) < st.totalPages - 1 by omega⟩,
        Nat.zero_le 16, ?_, ?_⟩
      · rw [ite_eq_right (by rintro ⟨⟩)]
        change 16 * st.phi + (2 * st.pageSize + 2 - 0) ≤ 28 * st.pageSize + 0
        omega
      · dsimp only [ActiveSideBound, remTicks]
        omega
  have hside_none : ∀ s : Bool, st.startSideJob s = none →
      4 * dev st.pageSize (st.fullPages s) (st.tailCount s) ≤ 3 * st.pageSize - 1 := by
    intro s hs
    unfold startSideJob at hs
    split_ifs at hs with h11 h5 hlast
    unfold dev
    by_cases hq : 0 < st.fullPages s
    · have : ¬(4 * st.tailCount s ≤ 5 * st.pageSize) := fun h => h5 ⟨hq, h⟩
      simp only [hq, ↓reduceIte]
      omega
    · simp only [hq, ↓reduceIte]
      omega
  unfold maybeStartJob
  rw [hj]
  dsimp only
  split
  · rename_i j h0
    exact hside_some false j h0
  · rename_i h0
    split
    · rename_i j h1
      exact hside_some true j h1
    · rename_i h1
      have hdev_f := hside_none false h0
      have hdev_t := hside_none true h1
      refine ⟨hv, hB, by simp [JobValid, hj], Nat.zero_le 16, ?_, by simp [ActiveSideBound, hj]⟩
      simp only [hj, ↓reduceIte]
      unfold phi
      omega

/-- `maybeStartJob` preserves `pageSize`, `fullPages`, `tailCount`, `pageOf`, `virtLen`, and
`totalItems`. -/
theorem maybeStartJob_meta (st : PagePairState) :
    (maybeStartJob st).pageSize = st.pageSize ∧
    (maybeStartJob st).fullPages = st.fullPages ∧
    (maybeStartJob st).tailCount = st.tailCount ∧
    (maybeStartJob st).pageOf = st.pageOf ∧
    (maybeStartJob st).virtLen = st.virtLen ∧
    (maybeStartJob st).totalItems = st.totalItems := by
  unfold maybeStartJob
  cases st.job <;> try exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  dsimp only
  split
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem tickOne_promote_commit {st : PagePairState} {slack : ℕ} {s : Bool} {cur : ℕ}
    (hd : DriftInv st slack) (hj : st.job = .promote s cur) (hcur : ¬(cur < st.pageSize)) :
    let st₁ := st.commitPromoteState s
    st₁.Valid ∧
    16 * st₁.phi ≤ 24 * st.pageSize + 49 ∧
    st₁.virtLen = st.virtLen ∧
    st₁.totalItems = st.totalItems ∧
    ∀ side idx, idx < st.virtLen side → st₁.toPhys side idx = st.toPhys side idx := by
  intro st₁
  have hv := hd.valid
  have hB := hv.pageSize_pos
  obtain ⟨_, hB_lt_r, hstaged⟩ := by simpa only [JobValid, hj] using hd.jobValid
  obtain rfl : cur = st.pageSize := by omega
  have hfp_s : st₁.fullPages s = st.fullPages s + 1 := Function.update_self ..
  have hfp_o {u} (h : u ≠ s) : st₁.fullPages u = st.fullPages u := Function.update_of_ne h ..
  have htc_s : st₁.tailCount s = st.tailCount s - st.pageSize := Function.update_self ..
  have htc_o {u} (h : u ≠ s) : st₁.tailCount u = st.tailCount u := Function.update_of_ne h ..
  have htotP₁ : st₁.totalPages = st.totalPages + 1 := by
    cases s <;> simp [st₁, commitPromoteState, totalPages] <;> omega
  have hring (u : Bool) (t' : ℕ) (ht' : t' < st₁.tailCount u) :
      (if u = s then st.pageSize + t' else t') < st.tailCount u ∧
      st₁.ringSlot u t' = st.ringSlot u (if u = s then st.pageSize + t' else t') := by
    have hrs := ringSlot_of_shift_head (st := st) (st' := st₁) (s := s) (d := st.pageSize)
      rfl rfl u t'
    by_cases hs : u = s
    · subst hs
      exact ⟨by simpa only [↓reduceIte] using Nat.add_lt_of_lt_sub' (htc_s ▸ ht'),
        by simpa only [↓reduceIte, ringSlot] using hrs⟩
    · exact ⟨by simpa only [hs, ↓reduceIte] using htc_o hs ▸ ht',
        by simpa only [hs, ↓reduceIte] using hrs⟩
  have htp₁_eq (side : Bool) (t' : ℕ) (ht' : t' < st₁.tailCount side) :
      st₁.tailPhys side t' = st.tailPhys side (if side = s then st.pageSize + t' else t') := by
    obtain ⟨ht_lt, hrs⟩ := hring side t' ht'
    set p := st.tailPhys side (if side = s then st.pageSize + t' else t')
    have hp_ge : (st.totalPages + 1) * st.pageSize ≤ p := by
      have hlo : st.totalPages * st.pageSize ≤ p := denseOfCirc_ge _ _ _
      by_contra hlt_Q1
      rw [Nat.add_mul, Nat.one_mul] at hlt_Q1
      obtain ⟨rfl, hte⟩ := hv.tailPhys_inj (s₁ := s) (t₁ := p - st.totalPages * st.pageSize)
        (by omega) ht_lt ((hstaged _ (by omega)).trans (Nat.add_sub_of_le hlo))
      simp only [↓reduceIte] at hte
      omega
    exact hv.tailPhys_transfer ht_lt rfl (hrs ▸ rfl) (htotP₁.symm ▸ hp_ge)
      (htotP₁.symm ▸ (hv.tail_lt side _ ht_lt).trans (by
        have := hv.tailSum_lt
        rw [st.totalItems_eq, Nat.add_mul, Nat.one_mul]
        omega))
  obtain ⟨hvirt₁, htotI₁, htoPhys⟩ := toPhys_eq_of_page_transfer (st₀ := st) (st₁ := st₁)
    (P_new := st.totalPages) hB rfl (fun _ _ => by simp [effPage, hj]) (fun _ _ => rfl)
    hfp_s (fun _ => hfp_o) (by omega) htc_s (fun _ => htc_o) (set2_self ..)
    (fun side vp hvp => set2_of_ne _ _ _ _ _ _ fun ⟨h1, h2⟩ => Nat.ne_of_lt (h1 ▸ hvp) h2)
    hstaged htp₁_eq
  have hvp_old {u vp} (hvp : vp < st₁.fullPages u) (hc : ¬(u = s ∧ vp = st.fullPages s)) :
      vp < st.fullPages u := by
    by_cases hs : u = s
    · subst hs
      exact Nat.lt_of_le_of_ne (Nat.lt_add_one_iff.mp (hfp_s ▸ hvp)) fun h => hc ⟨rfl, h⟩
    · exact hfp_o hs ▸ hvp
  have hv₁ : st₁.Valid :=
    hv.of_tail_partition (s₀ := s) rfl (htc_s.symm ▸ (Nat.sub_le ..).trans_lt (hv.tailCount_lt s))
      (fun _ => htc_o)
      (by simpa only [st₁, commitPromoteState, Function.update_self] using Nat.mod_lt _ (by omega))
      (fun _ h => Function.update_of_ne h ..)
      (fun side vp hvp => by
        by_cases hc : side = s ∧ vp = st.fullPages s
        · obtain ⟨rfl, rfl⟩ := hc
          exact htotP₁.symm ▸ (set2_self .. : st₁.pageOf _ _ = _).symm ▸ Nat.lt_succ_self _
        · rw [htotP₁, show st₁.pageOf side vp = st.pageOf side vp from set2_of_ne _ _ _ _ _ _ hc]
          exact (hv.page_lt side vp (hvp_old hvp hc)).trans (Nat.lt_succ_self _))
      (fun side vp hvp => by
        by_cases hc : side = s ∧ vp = st.fullPages s
        · obtain ⟨rfl, rfl⟩ := hc
          simp [st₁, commitPromoteState, set2]
        · have hne := Nat.ne_of_lt (hv.page_lt side vp (hvp_old hvp hc))
          simp [st₁, commitPromoteState, set2, hc, Function.update_of_ne hne,
            hv.owner_pageOf side vp (hvp_old hvp hc)])
      (fun P hP => by
        by_cases hPQ : P = st.totalPages
        · exact ⟨s, st.fullPages s, hfp_s.symm ▸ Nat.lt_succ_self _, hPQ ▸ set2_self ..⟩
        · obtain ⟨hvp_lt, hpo⟩ := hv.pageOf_owner P (by omega)
          exact ⟨st.ownerSide P, st.ownerVp P,
            if hs : st.ownerSide P = s then
              hs ▸ hfp_s.symm ▸ (hs ▸ hvp_lt).trans (Nat.lt_succ_self _)
            else (hfp_o hs).symm ▸ hvp_lt,
            (set2_of_ne _ _ _ _ _ _ fun ⟨hs, hveq⟩ => Nat.ne_of_lt (hs ▸ hvp_lt) hveq).trans hpo⟩)
      (fun side t' ht' => by
        obtain ⟨ht_lt, hrs⟩ := hring side t' ht'
        obtain ⟨hos, hor⟩ := hv.owner_tail side _ ht_lt
        exact Or.inl ⟨_, ht_lt, hrs ▸ rfl, hos, hor.trans hrs.symm,
          by simpa only [htotI₁, htp₁_eq side t' ht'] using hv.tail_lt side _ ht_lt⟩)
      (fun p hplo hphi_p => by
        rw [htotP₁, show st₁.pageSize = st.pageSize from rfl, Nat.add_mul, Nat.one_mul] at hplo
        obtain ⟨side, t₀, htp, htpp⟩ := hv.tailPhys_surj (by omega) (htotI₁ ▸ hphi_p)
        by_cases hs : side = s
        · subst hs
          have hge : st.pageSize ≤ t₀ := Nat.le_of_not_lt fun hlt =>
            Nat.ne_of_lt (by omega) ((hstaged t₀ hlt).symm.trans htpp)
          exact ⟨side, t₀ - st.pageSize, htc_s.symm ▸ by omega,
            by rw [htp₁_eq side _ (htc_s.symm ▸ by omega), ite_eq_left rfl, Nat.add_sub_of_le hge,
              htpp]⟩
        · exact ⟨side, t₀, (htc_o hs).symm ▸ htp,
            by rw [htp₁_eq side t₀ ((htc_o hs).symm ▸ htp), ite_eq_right hs, htpp]⟩)
  refine ⟨hv₁, commit_phi_le hd (by simp [hj]) (by simp [remTicks, hj]) rfl
      (fun _ => hfp_o) (fun _ => htc_o) ?_, hvirt₁, htotI₁, htoPhys⟩
  have hs_b := by simpa only [ActiveSideBound, hj, remTicks] using hd.side_bound
  rw [hfp_s, htc_s, dev, dev]
  split_ifs <;> omega

/-- Transposing two valid physical pages `p₁, p₂ < st.totalPages` via `swapPhysPages` preserves
`Valid`, swaps `p₁ ↔ p₂` in `pageOf`, `ownerSide`, and `ownerVp`, and matches `toPhysWith`
under any per-offset page map `eff₂` transposing `p₁ ↔ p₂` on offsets `< st.pageSize`. -/
theorem Valid.swapPhysPages_spec {st : PagePairState} (hv : st.Valid) {p₁ p₂ : ℕ}
    (hp₁ : p₁ < st.totalPages) (hp₂ : p₂ < st.totalPages) :
    let st' := st.swapPhysPages p₁ p₂
    st'.Valid ∧
    (∀ s vp, vp < st.fullPages s →
      st'.pageOf s vp =
        if st.pageOf s vp = p₁ then p₂ else if st.pageOf s vp = p₂ then p₁ else st.pageOf s vp) ∧
    st'.ownerSide p₁ = st.ownerSide p₂ ∧ st'.ownerSide p₂ = st.ownerSide p₁ ∧
    (∀ P, P ≠ p₁ → P ≠ p₂ → st'.ownerSide P = st.ownerSide P) ∧
    st'.ownerVp p₁ = st.ownerVp p₂ ∧ st'.ownerVp p₂ = st.ownerVp p₁ ∧
    (∀ P, P ≠ p₁ → P ≠ p₂ → st'.ownerVp P = st.ownerVp P) ∧
    (∀ (eff₁ eff₂ : ℕ → ℕ → ℕ),
      (∀ P < st.totalPages, ∀ off < st.pageSize, eff₁ P off = P) →
      (∀ P < st.totalPages, ∀ off < st.pageSize,
        eff₂ P off = if P = p₁ then p₂ else if P = p₂ then p₁ else P) →
      ∀ side idx, st'.toPhysWith eff₁ side idx = st.toPhysWith eff₂ side idx) := by
  intro st'
  have hB := hv.pageSize_pos
  obtain ⟨hvp₁, hpo₁⟩ := hv.pageOf_owner p₁ hp₁
  obtain ⟨hvp₂, hpo₂⟩ := hv.pageOf_owner p₂ hp₂
  suffices hmain : st'.Valid ∧
      (∀ s vp, vp < st.fullPages s →
        st'.pageOf s vp =
          if st.pageOf s vp = p₁ then p₂ else if st.pageOf s vp = p₂ then p₁ else st.pageOf s vp) ∧
      st'.ownerSide p₁ = st.ownerSide p₂ ∧ st'.ownerSide p₂ = st.ownerSide p₁ ∧
      (∀ P, P ≠ p₁ → P ≠ p₂ → st'.ownerSide P = st.ownerSide P) ∧
      st'.ownerVp p₁ = st.ownerVp p₂ ∧ st'.ownerVp p₂ = st.ownerVp p₁ ∧
      (∀ P, P ≠ p₁ → P ≠ p₂ → st'.ownerVp P = st.ownerVp P) by
    obtain ⟨hv', hpo_sw, hrest⟩ := hmain
    refine ⟨hv', hpo_sw, hrest.1, hrest.2.1, hrest.2.2.1, hrest.2.2.2.1, hrest.2.2.2.2.1,
      hrest.2.2.2.2.2, fun eff₁ eff₂ he₁ he₂ side idx => ?_⟩
    unfold toPhysWith
    dsimp only
    rw [show st'.pageSize = st.pageSize from rfl, show st'.fullPages = st.fullPages from rfl]
    split_ifs with hlt
    · have hvp := (Nat.div_lt_iff_lt_mul hB).mpr hlt
      rw [he₁ _ (hv'.page_lt side _ hvp) _ (Nat.mod_lt idx hB), hpo_sw side _ hvp,
        he₂ _ (hv.page_lt side _ hvp) _ (Nat.mod_lt idx hB)]
    · rfl
  by_cases hp_eq : p₁ = p₂
  · subst hp_eq
    have hself : st' = st := by
      dsimp only [st', swapPhysPages]
      cases st with
      | mk _ _ _ _ po os ov _ _ _ _ =>
        dsimp only at hpo₁ ⊢
        congr 1
        · funext s vp
          by_cases h : s = os p₁ ∧ vp = ov p₁
          · exact (ite_eq_left h).trans (h.1 ▸ h.2 ▸ hpo₁.symm)
          · rw [ite_eq_right h, ite_eq_right h]
        · rw [Function.update_eq_self, Function.update_eq_self]
        · rw [Function.update_eq_self, Function.update_eq_self]
    rw [hself]
    exact ⟨hv, fun _ _ _ => by split_ifs with h <;> first | exact h | rfl,
      rfl, rfl, fun _ _ _ => rfl, rfl, rfl, fun _ _ _ => rfl⟩
  · have hsk_ne : ¬(st.ownerSide p₁ = st.ownerSide p₂ ∧ st.ownerVp p₁ = st.ownerVp p₂) :=
      fun ⟨h1, h2⟩ => hp_eq (hpo₁.symm.trans (h1 ▸ h2 ▸ hpo₂))
    have hiff {p} (hp : p < st.totalPages) {s vp} (hvp : vp < st.fullPages s) :
        st.pageOf s vp = p ↔ s = st.ownerSide p ∧ vp = st.ownerVp p :=
      let ⟨hvp_p, hpo_p⟩ := hv.pageOf_owner p hp
      ⟨fun h => hv.pageOf_inj hvp hvp_p (h.trans hpo_p.symm), fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ hpo_p⟩
    have hpo_sw (s : Bool) (vp : ℕ) (hvp : vp < st.fullPages s) :
        st'.pageOf s vp =
          if st.pageOf s vp = p₁ then p₂ else if st.pageOf s vp = p₂ then p₁ else st.pageOf s vp :=
      set2_swap_apply hsk_ne (hiff hp₁ hvp) (hiff hp₂ hvp)
    refine ⟨Valid.of_surj hB hv.tailCount_lt hv.tailHead_lt
        (fun s vp hvp => by
          change st'.pageOf s vp < st.totalPages
          rw [hpo_sw s vp hvp]
          split_ifs <;> first | exact hp₁ | exact hp₂ | exact hv.page_lt s vp hvp)
        (fun s vp hvp =>
          set2_swap_inv hp_eq hsk_ne (hv.owner_pageOf s vp hvp) (hiff hp₁ hvp) (hiff hp₂ hvp))
        (fun P hP => by
          set Q := if P = p₁ then p₂ else if P = p₂ then p₁ else P
          have hQ : Q < st.totalPages := by
            dsimp only [Q]
            split_ifs <;> assumption
          obtain ⟨hvpQ, hpoQ⟩ := hv.pageOf_owner Q hQ
          refine ⟨_, _, hvpQ, ?_⟩
          rw [hpo_sw _ _ hvpQ, hpoQ]
          dsimp only [Q]
          rw [← Equiv.swap_apply_def, ← Equiv.swap_apply_def, Equiv.swap_apply_self])
        hv.tailRes_lt hv.tail_lt hv.owner_tail
        (fun p hlo hhi =>
          let ⟨_, htp, htpp⟩ := hv.tail_owner p hlo hhi
          ⟨_, _, htp, htpp⟩),
      hpo_sw, ?_, ?_, fun _ h1 h2 => by simp [st', swapPhysPages, h1, h2],
      ?_, ?_, fun _ h1 h2 => by simp [st', swapPhysPages, h1, h2]⟩ <;>
      simp [st', swapPhysPages, hp_eq]

private theorem tickOne_demoteSwap_commit {st : PagePairState} {slack : ℕ} {s : Bool} {cur : ℕ}
    (hd : DriftInv st slack) (hj : st.job = .demoteSwap s cur) (hcur : ¬(cur < st.pageSize)) :
    let st₁ := st.commitDemoteSwapState s
    DriftInv st₁ (slack - 1) ∧
    st₁.virtLen = st.virtLen ∧
    st₁.totalItems = st.totalItems ∧
    ∀ side idx, idx < st.virtLen side → st₁.toPhys side idx = st.toPhys side idx := by
  intro st₁
  have hv := hd.valid
  have hB32 := hd.pageSize_ge
  obtain ⟨hcur_le, hq_pos, hP_lt⟩ := by simpa only [JobValid, hj] using hd.jobValid
  obtain rfl : cur = st.pageSize := by omega
  have hQ_pos : 0 < st.totalPages := by
    unfold totalPages
    cases s <;> omega
  obtain ⟨hv_sw, hpo_sw, _, _, _, _, _, _, htp_sw⟩ :=
    hv.swapPhysPages_spec (p₂ := st.totalPages - 1)
      (hv.page_lt s (st.fullPages s - 1) (by omega)) (by omega)
  have hv₁ : st₁.Valid :=
    ⟨hv_sw.pageSize_pos, hv_sw.tailCount_lt, hv_sw.tailHead_lt, hv_sw.page_lt, hv_sw.owner_pageOf,
      hv_sw.pageOf_owner, hv_sw.tailRes_lt, hv_sw.tail_lt, hv_sw.owner_tail, hv_sw.tail_owner⟩
  have hp_b := hd.pot_bound
  have hs_b := hd.side_bound
  have hsl := hd.slack_le
  simp only [hj, reduceCtorEq, ↓reduceIte, remTicks, ActiveSideBound] at hp_b hs_b
  have hjv₁ : st₁.JobValid := by
    unfold JobValid
    dsimp only [st₁, commitDemoteSwapState]
    refine ⟨Nat.zero_le _, hq_pos, ?_, ?_, ?_, fun _ hu => absurd hu (Nat.not_lt_zero _)⟩
    · change (st.swapPhysPages (st.pageOf s (st.fullPages s - 1)) (st.totalPages - 1)).pageOf s
        (st.fullPages s - 1) = st.totalPages - 1
      rw [hpo_sw s (st.fullPages s - 1) (by omega), ite_eq_left rfl]
    · dsimp only [swapPhysPages]
      omega
    · have hphi_le := hd.phi_le
      unfold phi dev at hphi_le
      dsimp only [swapPhysPages]
      cases s <;> omega
  refine ⟨⟨hv₁, hd.pageSize_ge, hjv₁, by omega, ?_, ?_⟩, rfl, rfl, fun side idx _ => ?_⟩
  · rw [ite_eq_right (by rintro ⟨⟩)]
    change 16 * st.phi + (st.pageSize + 1 - 0) ≤ 28 * st.pageSize + (slack - 1)
    omega
  · unfold ActiveSideBound remTicks
    dsimp only [st₁, commitDemoteSwapState, swapPhysPages]
    omega
  · exact htp_sw st₁.effPage st.effPage
      (fun _ _ _ _ => rfl)
      (fun P _ off hoff => by
        unfold effPage
        rw [hj]
        simp only [hoff, hq_pos, and_self, ↓reduceIte])
      side idx

private theorem tickOne_demoteBuild_commit {st : PagePairState} {slack : ℕ} {s : Bool} {cur : ℕ}
    (hd : DriftInv st slack) (hj : st.job = .demoteBuild s cur) (hcur : ¬(cur < st.pageSize)) :
    let st₁ := st.commitDemoteBuildState s
    st₁.Valid ∧
    16 * st₁.phi ≤ 24 * st.pageSize + 49 ∧
    st₁.virtLen = st.virtLen ∧
    st₁.totalItems = st.totalItems ∧
    ∀ side idx, idx < st.virtLen side → st₁.toPhys side idx = st.toPhys side idx := by
  intro st₁
  have hv := hd.valid
  obtain ⟨_, hq_pos, hp_last, htc_3B, _, hstaged⟩ := by simpa only [JobValid, hj] using hd.jobValid
  obtain rfl : cur = st.pageSize := by omega
  have hfp_s : st₁.fullPages s = st.fullPages s - 1 := Function.update_self ..
  have hfp_o {u} (h : u ≠ s) : st₁.fullPages u = st.fullPages u := Function.update_of_ne h ..
  have htc_s : st₁.tailCount s = st.tailCount s + st.pageSize := Function.update_self ..
  have htc_o {u} (h : u ≠ s) : st₁.tailCount u = st.tailCount u := Function.update_of_ne h ..
  have hti_eq := st.totalItems_eq
  have hs_b := by simpa only [ActiveSideBound, hj, remTicks] using hd.side_bound
  have hQ_pos : 0 < st.totalPages := by cases s <;> simp [totalPages] <;> omega
  have htotP₁ : st₁.totalPages = st.totalPages - 1 := by
    cases s <;> simp [st₁, commitDemoteBuildState, totalPages] <;> omega
  have hQB : (st.totalPages - 1) * st.pageSize + st.pageSize = st.totalPages * st.pageSize :=
    (Nat.add_one_mul ..).symm.trans (congrArg (· * st.pageSize) (Nat.sub_add_cancel hQ_pos))
  have htot_hi : st.totalItems < (st.totalPages - 1) * st.pageSize + 8 * st.pageSize := by
    have hphi_le := by simpa only [phi, dev] using hd.phi_le
    have := hd.slack_le
    cases s <;> split_ifs at hphi_le <;> omega
  have hshift := ringSlot_of_shift_head (st := st) (st' := st₁) (d := 3 * st.pageSize) rfl rfl
  have hring_s_lt (u : ℕ) :=
    (hshift s u).trans ((ite_eq_left rfl).trans (congrArg (· % _) (Nat.add_assoc ..).symm))
  have htp₁_s_ltB (u : ℕ) (hu : u < st.pageSize) :
      st₁.tailPhys s u = (st.totalPages - 1) * st.pageSize + u :=
    tailPhys_eq_of_mod ((congrArg (st.tailRes s) (hring_s_lt u)).trans (hstaged u hu).1)
      (htotP₁.symm ▸ Nat.le_add_right _ _)
      (htotP₁.symm ▸ Nat.add_lt_add_left (show u < 8 * st.pageSize by omega) _)
  have hring_old (u : Bool) (t : ℕ) :
      st₁.ringSlot u (if u = s then st.pageSize + t else t) = st.ringSlot u t := by
    rw [hshift]
    split_ifs with hs
    · subst hs
      rw [show 3 * st.pageSize + (st.pageSize + t) = t + 4 * st.pageSize by omega,
        ← Nat.add_assoc, Nat.add_mod_right]
      rfl
    · rfl
  have htp₁_old (u : Bool) (t : ℕ) (ht : t < st.tailCount u) :
      st₁.tailPhys u (if u = s then st.pageSize + t else t) = st.tailPhys u t :=
    hv.tailPhys_transfer ht rfl (hring_old u t ▸ rfl)
      (htotP₁.symm ▸ (Nat.mul_le_mul_right _ (Nat.sub_le _ 1)).trans (denseOfCirc_ge _ _ _))
      (htotP₁.symm ▸ (hv.tail_lt u t ht).trans htot_hi)
  obtain ⟨hvirt_rev, htotI_rev, htoPhys_rev⟩ := toPhys_eq_of_page_transfer (st₀ := st₁) (st₁ := st)
    hv.pageSize_pos rfl (fun _ _ => rfl) (fun _ _ => by simp [effPage, hj])
    (hfp_s.symm ▸ (Nat.sub_add_cancel hq_pos).symm) (fun _ hs => (hfp_o hs).symm)
    (htc_s.symm ▸ Nat.le_add_left ..) (htc_s.symm ▸ (Nat.add_sub_cancel ..).symm)
    (fun _ hs => (htc_o hs).symm) (hfp_s ▸ hp_last) (fun _ _ _ => rfl) htp₁_s_ltB
    (fun u t ht => (htp₁_old u t ht).symm)
  have hvp_old {u vp} (hvp : vp < st₁.fullPages u) : vp < st.fullPages u :=
    if hs : u = s then hs.symm ▸ (hfp_s ▸ (hs ▸ hvp)).trans_le (Nat.sub_le _ 1)
    else hfp_o hs ▸ hvp
  have hv₁ : st₁.Valid :=
    hv.of_tail_partition (s₀ := s) rfl (htc_s.symm ▸ by omega) (fun _ => htc_o)
      (by simpa only [st₁, commitDemoteBuildState, Function.update_self] using
        Nat.mod_lt _ (Nat.mul_pos (by decide) hv.pageSize_pos))
      (fun _ h => Function.update_of_ne h ..)
      (fun u vp hvp => htotP₁.symm ▸ Nat.lt_of_le_of_ne
        (Nat.le_sub_one_of_lt (hv.page_lt u vp (hvp_old hvp))) fun heq => by
          obtain ⟨rfl, heq'⟩ := hv.pageOf_inj (hvp_old hvp) (by omega) (heq.trans hp_last.symm)
          exact Nat.ne_of_lt (hfp_s ▸ hvp) heq')
      (fun _ _ hvp => hv.owner_pageOf _ _ (hvp_old hvp))
      (fun P hP => by
        obtain ⟨hvpP, hpoP⟩ := hv.pageOf_owner P (by omega)
        exact ⟨_, _, if hs : st.ownerSide P = s then
            hs ▸ hfp_s.symm ▸ Nat.lt_of_le_of_ne (Nat.le_sub_one_of_lt (hs ▸ hvpP)) fun h =>
              Nat.ne_of_lt (htotP₁ ▸ hP) ((hs ▸ h ▸ hpoP).symm.trans hp_last)
          else (hfp_o hs).symm ▸ hvpP, hpoP⟩)
      (fun u t' ht' => by
        by_cases hc : u = s ∧ t' < st.pageSize
        · obtain ⟨rfl, hlt⟩ := hc
          exact Or.inr ⟨(st.totalPages - 1) * st.pageSize + t', htotI_rev.symm ▸ by omega,
            (congrArg (st.tailRes u) (hring_s_lt t')).trans (hstaged t' hlt).1,
            (hstaged t' hlt).2.1, (hstaged t' hlt).2.2.trans (hring_s_lt t').symm,
            htp₁_s_ltB t' hlt⟩
        · obtain ⟨t, ht, hteq⟩ : ∃ t < st.tailCount u,
              (if u = s then st.pageSize + t else t) = t' := by
            by_cases hs : u = s
            · subst hs
              have hge := Nat.le_of_not_lt fun h => hc ⟨rfl, h⟩
              exact ⟨t' - st.pageSize, Nat.sub_lt_right_of_lt_add hge (htc_s ▸ ht'),
                by simpa only [↓reduceIte] using Nat.add_sub_of_le hge⟩
            · exact ⟨t', htc_o hs ▸ ht', by simp [hs]⟩
          obtain ⟨hos, hor⟩ := hv.owner_tail u t ht
          exact Or.inl ⟨t, ht, (hteq ▸ hring_old u t) ▸ rfl, hos,
            hor.trans (hteq ▸ hring_old u t).symm,
            by simpa only [← htotI_rev, ← hteq, htp₁_old u t ht] using hv.tail_lt u t ht⟩)
      (fun p hplo hphi_p => by
        rw [htotP₁, show st₁.pageSize = st.pageSize from rfl] at hplo
        by_cases hp_ltQ : p < st.totalPages * st.pageSize
        · exact ⟨s, p - (st.totalPages - 1) * st.pageSize, htc_s.symm ▸ by omega,
            (htp₁_s_ltB _ (by omega)).trans (Nat.add_sub_of_le hplo)⟩
        · obtain ⟨u, t₀, htp, htpp⟩ := hv.tailPhys_surj (by omega) (htotI_rev ▸ hphi_p)
          refine ⟨u, if u = s then st.pageSize + t₀ else t₀, ?_, (htp₁_old u t₀ htp).trans htpp⟩
          split_ifs with hs
          · exact hs ▸ htc_s.symm ▸ Nat.add_comm st.pageSize t₀ ▸ Nat.add_lt_add_right (hs ▸ htp) _
          · exact (htc_o hs).symm ▸ htp)
  refine ⟨hv₁, commit_phi_le hd (by simp [hj]) (by simp [remTicks, hj]) rfl
      (fun _ => hfp_o) (fun _ => htc_o) ?_, hvirt_rev.symm, htotI_rev.symm,
    fun side idx hidx => (htoPhys_rev side idx (hvirt_rev ▸ hidx)).symm⟩
  rw [hfp_s, htc_s, dev, dev]
  split_ifs <;> omega

private theorem tick_commit_to_driftInv {st st₁ : PagePairState} {slack : ℕ}
    (hslack : slack ≤ 16) (hB32 : 32 ≤ st.pageSize) (hps₁ : st₁.pageSize = st.pageSize)
    (hj₁ : st₁.job = .idle) (hv₁ : st₁.Valid) (hphi₁ : 16 * st₁.phi ≤ 24 * st.pageSize + 49)
    (hvl₁ : st₁.virtLen = st.virtLen) (hti₁ : st₁.totalItems = st.totalItems)
    (htp₁ : ∀ side idx, idx < st.virtLen side → st₁.toPhys side idx = st.toPhys side idx) :
    DriftInv st₁.maybeStartJob (slack - 1) ∧
    st₁.maybeStartJob.pageSize = st.pageSize ∧
    st₁.maybeStartJob.virtLen = st.virtLen ∧
    st₁.maybeStartJob.totalItems = st.totalItems ∧
    ([] : List PhysSwap).length ≤ 1 ∧
    (∀ sw ∈ ([] : List PhysSwap), sw.p₁ < st.totalItems ∧ sw.p₂ < st.totalItems) ∧
    (∀ {α : Type*} (arr : ℕ → α) (side : Bool) (idx : ℕ), idx < st.virtLen side →
      st₁.maybeStartJob.virtAt (applySwaps [] arr) side idx = st.virtAt arr side idx) := by
  have hd_ms := maybeStartJob_wellBalanced hv₁ (hps₁ ▸ hB32) hj₁ (hps₁.symm ▸ by omega)
  obtain ⟨hps_m, _, _, _, hvl_m, hti_m⟩ := maybeStartJob_meta st₁
  refine ⟨hd_ms.mono (Nat.zero_le _) (by omega), hps_m.trans hps₁, hvl_m.trans hvl₁,
    hti_m.trans hti₁, Nat.zero_le 1, by simp, fun arr side idx hidx => ?_⟩
  simp only [applySwaps_nil, virtAt, maybeStartJob_toPhys, htp₁ side idx hidx]

private theorem tickOne_promote_step {st : PagePairState} {slack : ℕ} {s : Bool} {cur : ℕ}
    (hd : DriftInv st slack) (hj : st.job = .promote s cur) (hcur : cur < st.pageSize) :
    let res := st.swapTailSlots (st.tailPhys s cur) (st.totalPages * st.pageSize + cur)
    let st₂ : PagePairState := { res.1 with job := .promote s (cur + 1) }
    DriftInv st₂ (slack - 1) ∧
    st₂.pageSize = st.pageSize ∧
    st₂.virtLen = st.virtLen ∧
    st₂.totalItems = st.totalItems ∧
    res.2.length ≤ 1 ∧
    (∀ sw ∈ res.2, sw.p₁ < st.totalItems ∧ sw.p₂ < st.totalItems) ∧
    (∀ {α : Type*} (arr : ℕ → α) (side : Bool) (idx : ℕ), idx < st.virtLen side →
      st₂.virtAt (applySwaps res.2 arr) side idx = st.virtAt arr side idx) := by
  intro res st₂
  have hv := hd.valid
  obtain ⟨_, hB_lt_r, hstaged⟩ := by simpa only [JobValid, hj] using hd.jobValid
  have hp2_hi : st.totalPages * st.pageSize + cur < st.totalItems := by
    rw [st.totalItems_eq]
    cases s <;> omega
  obtain ⟨hv1, hps1, hfp1, htc1, _, _, _, _, hj1, hsw_len, hsw_lt, htp_f, hvirt_sw⟩ :=
    swapTailSlots_spec hv (p₁ := st.tailPhys s cur) (denseOfCirc_ge _ _ _)
      (hv.tail_lt s cur (by omega)) (Nat.le_add_right _ _) hp2_hi
  have htotP1 : res.1.totalPages = st.totalPages := by
    unfold totalPages
    rw [hfp1]
  have hjv₂ : st₂.JobValid := by
    unfold JobValid
    change cur + 1 ≤ res.1.pageSize ∧ res.1.pageSize < res.1.tailCount s ∧
      ∀ u < cur + 1, res.1.tailPhys s u = res.1.totalPages * res.1.pageSize + u
    rw [hps1, htc1, htotP1]
    refine ⟨by omega, hB_lt_r, fun u hu => ?_⟩
    rw [htp_f s u (by omega)]
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hu) with rfl | hlt
    · simp
    · have hu_eq := hstaged u hlt
      have hne1 : st.tailPhys s u ≠ st.tailPhys s cur := fun heq => by
        obtain ⟨_, h⟩ := hv.tailPhys_inj (by omega) (by omega) heq
        omega
      rw [ite_eq_right hne1, ite_eq_right (by omega : st.tailPhys s u ≠ _), hu_eq]
  have hp_b := hd.pot_bound
  have hs_b := hd.side_bound
  have hsl := hd.slack_le
  simp only [hj, reduceCtorEq, ↓reduceIte, remTicks, ActiveSideBound] at hp_b hs_b
  have hphi₂ : st₂.phi = st.phi := by
    unfold phi
    dsimp only [st₂]
    rw [hps1, hfp1, htc1]
  have hvl₂ : st₂.virtLen = st.virtLen := by
    ext side
    unfold virtLen
    dsimp only [st₂]
    rw [hps1, hfp1, htc1]
  refine ⟨⟨hv1.with_job _, hps1 ▸ hd.pageSize_ge, hjv₂, by omega, ?_, ?_⟩,
    hps1, hvl₂, ?_, hsw_len, hsw_lt, fun arr side idx hidx => ?_⟩
  · rw [ite_eq_right (by rintro ⟨⟩)]
    change 16 * st₂.phi + (res.1.pageSize + 1 - (cur + 1)) ≤ 28 * res.1.pageSize + (slack - 1)
    rw [hphi₂, hps1]
    omega
  · unfold ActiveSideBound remTicks
    dsimp only [st₂]
    rw [hps1, htc1]
    omega
  · unfold totalItems
    rw [hvl₂]
  · have htp_eq : st₂.toPhys side idx = res.1.toPhys side idx := by
      unfold toPhys toPhysWith effPage
      dsimp only [st₂]
      rw [hj1, hj]
      rfl
    unfold virtAt
    rw [htp_eq]
    exact hvirt_sw arr side idx hidx

private theorem tickOne_demoteSwap_step {st : PagePairState} {slack : ℕ} {s : Bool} {cur : ℕ}
    (hd : DriftInv st slack) (hj : st.job = .demoteSwap s cur) (hcur : cur < st.pageSize) :
    let P_dem := st.pageOf s (st.fullPages s - 1)
    let P_last := st.totalPages - 1
    let st₂ : PagePairState := { st with job := .demoteSwap s (cur + 1) }
    let sws : List PhysSwap := [⟨P_dem * st.pageSize + cur, P_last * st.pageSize + cur⟩]
    DriftInv st₂ (slack - 1) ∧
    sws.length ≤ 1 ∧
    (∀ sw ∈ sws, sw.p₁ < st.totalItems ∧ sw.p₂ < st.totalItems) ∧
    (∀ {α : Type*} (arr : ℕ → α) (side : Bool) (idx : ℕ), idx < st.virtLen side →
      st₂.virtAt (applySwaps sws arr) side idx = st.virtAt arr side idx) := by
  intro P_dem P_last st₂ sws
  have hv := hd.valid
  obtain ⟨_, hq_pos, hP_lt⟩ := by simpa only [JobValid, hj] using hd.jobValid
  have hp_b := hd.pot_bound
  have hs_b := hd.side_bound
  have hsl := hd.slack_le
  simp only [hj, reduceCtorEq, ↓reduceIte, remTicks, ActiveSideBound] at hp_b hs_b
  have hQ_pos : 0 < st.totalPages := by
    unfold totalPages
    cases s <;> omega
  obtain ⟨hsw_lt, hvirt⟩ := st.pageSwapSlot_virtAt st.effPage st₂.effPage
    (by omega : P_dem < st.totalPages) (by omega : P_last < st.totalPages) hcur
    (fun P => by simp only [effPage, hj, Nat.lt_irrefl, false_and, ↓reduceIte])
    (fun P => by
      simp only [st₂, effPage, Nat.lt_succ_self, hq_pos, and_self, ↓reduceIte,
        P_dem, P_last, totalPages]
      rfl)
    (fun P off hoff => by
      have hlt_iff : off < cur + 1 ↔ off < cur := by omega
      simp only [st₂, effPage, hj, hlt_iff, totalPages]
      rfl)
  refine ⟨⟨hv.with_job _, hd.pageSize_ge,
      by
        unfold JobValid
        dsimp only [st₂]
        exact ⟨by omega, hq_pos, hP_lt⟩,
      by omega,
      by
        rw [ite_eq_right (by rintro ⟨⟩)]
        change 16 * st.phi + (2 * st.pageSize + 2 - (cur + 1)) ≤ 28 * st.pageSize + (slack - 1)
        omega,
      by
        unfold ActiveSideBound remTicks
        dsimp only [st₂]
        omega⟩,
    le_rfl,
    fun sw hsw => by
      simp only [sws, List.mem_singleton] at hsw
      exact hsw ▸ hsw_lt,
    fun arr side idx _ => by
      simp only [sws, applySwaps_cons, applySwaps_nil]
      exact hvirt arr side idx⟩

private theorem tickOne_demoteBuild_step {st : PagePairState} {slack : ℕ} {s : Bool} {cur : ℕ}
    (hd : DriftInv st slack) (hj : st.job = .demoteBuild s cur) (hcur : cur < st.pageSize) :
    let k_cur := (st.tailHead s + 3 * st.pageSize + cur) % (4 * st.pageSize)
    let res_cur := ((st.totalPages - 1) * st.pageSize + cur) % (8 * st.pageSize)
    let st₁ : PagePairState :=
      { st with
        tailRes := set2 st.tailRes s k_cur res_cur
        tailOwnerSide := Function.update st.tailOwnerSide res_cur s
        tailOwnerRing := Function.update st.tailOwnerRing res_cur k_cur
        job := .demoteBuild s (cur + 1) }
    DriftInv st₁ (slack - 1) ∧
    ∀ side idx, idx < st.virtLen side → st₁.toPhys side idx = st.toPhys side idx := by
  intro k_cur res_cur st₁
  have hv := hd.valid
  have hB := hv.pageSize_pos
  obtain ⟨_, hq_pos, hp_last, htc_3B, hts_7B, hstaged⟩ := by
    simpa only [JobValid, hj] using hd.jobValid
  obtain ⟨hk_ne_live, hres_ne_live⟩ := hv.staged_disjoint hq_pos hcur
  have hhc : ∀ {side t}, t < st.tailCount side → ¬(side = s ∧ st.ringSlot side t = k_cur) := by
    intro side t ht ⟨hse, hr⟩
    subst hse
    exact hk_ne_live t (ht.trans htc_3B) hr
  have htot_hi : st.totalItems < st.totalPages * st.pageSize + 8 * st.pageSize := by
    rw [st.totalItems_eq]
    have := hv.tailSum_lt
    omega
  have htp₁_eq : ∀ side t, t < st.tailCount side → st₁.tailPhys side t = st.tailPhys side t :=
    fun side t ht =>
      hv.tailPhys_transfer ht rfl (set2_of_ne _ _ _ _ _ _ (hhc ht))
        (denseOfCirc_ge _ _ _) ((hv.tail_lt side t ht).trans htot_hi)
  have hv₁ : st₁.Valid :=
    hv.of_same_pages_partition (s₀ := s) rfl rfl rfl rfl rfl
      (hv.tailCount_lt s) (fun _ _ => rfl) (hv.tailHead_lt s) (fun _ _ => rfl)
      (fun side t ht => by
        have hnr : st.tailRes side (st.ringSlot side t) ≠ res_cur := by
          rw [← hv.tailPhys_mod ht]
          have hti := st.totalItems_eq
          exact hres_ne_live _ (denseOfCirc_ge _ _ _) ((hv.tail_lt side t ht).trans_le (by omega))
        obtain ⟨hos, hor⟩ := hv.owner_tail side t ht
        exact Or.inl ⟨t, ht, set2_of_ne _ _ _ _ _ _ (hhc ht),
          (Function.update_of_ne hnr ..).trans hos, (Function.update_of_ne hnr ..).trans hor,
          (htp₁_eq side t ht).symm ▸ hv.tail_lt side t ht⟩)
      (fun p hplo hphi_p => by
        obtain ⟨side, t, htp, htpp⟩ := hv.tailPhys_surj hplo hphi_p
        exact ⟨side, t, htp, (htp₁_eq side t htp).trans htpp⟩)
  have hjv₁ : st₁.JobValid := by
    unfold JobValid
    rw [show st₁.totalPages = st.totalPages from rfl]
    dsimp only [st₁]
    refine ⟨by omega, hq_pos, hp_last, htc_3B, hts_7B, fun u hu => ?_⟩
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hu) with rfl | hlt
    · exact ⟨set2_self .., Function.update_self .., Function.update_self ..⟩
    · obtain ⟨h1, h2, h3⟩ := hstaged u hlt
      have hku_ne : (st.tailHead s + 3 * st.pageSize + u) % (4 * st.pageSize) ≠ k_cur :=
        fun heq => by
          have := ringSlot_inj_of_lt (by omega : 3 * st.pageSize + u < 4 * st.pageSize)
            (by omega : 3 * st.pageSize + cur < 4 * st.pageSize)
            (by simpa only [k_cur, Nat.add_assoc] using heq)
          omega
      have hru_ne : ((st.totalPages - 1) * st.pageSize + u) % (8 * st.pageSize) ≠ res_cur :=
        fun heq => by
          have := mod_inj_of_range (M := 8 * st.pageSize) (L := (st.totalPages - 1) * st.pageSize)
            (Nat.le_add_right _ _) (by omega) (Nat.le_add_right _ _) (by omega) heq
          omega
      exact ⟨(set2_of_ne _ _ _ _ _ _ (fun h => hku_ne h.2)).trans h1,
        (Function.update_of_ne hru_ne ..).trans h2, (Function.update_of_ne hru_ne ..).trans h3⟩
  have hp_b := hd.pot_bound
  have hs_b := hd.side_bound
  have hsl := hd.slack_le
  simp only [hj, reduceCtorEq, ↓reduceIte, remTicks, ActiveSideBound] at hp_b hs_b
  refine ⟨⟨hv₁, hd.pageSize_ge, hjv₁, by omega, ?_, ?_⟩, fun side idx hidx => ?_⟩
  · rw [ite_eq_right (by rintro ⟨⟩)]
    change 16 * st.phi + (st.pageSize + 1 - (cur + 1)) ≤ 28 * st.pageSize + (slack - 1)
    omega
  · unfold ActiveSideBound remTicks
    dsimp only [st₁]
    omega
  · unfold toPhys toPhysWith
    dsimp only
    rw [show st₁.pageSize = st.pageSize from rfl, show st₁.fullPages = st.fullPages from rfl]
    split_ifs with hlt
    · have heff0 : st.effPage (st.pageOf side (idx / st.pageSize)) (idx % st.pageSize) =
          st.pageOf side (idx / st.pageSize) := by simp [effPage, hj]
      change st.pageOf side (idx / st.pageSize) * st.pageSize + idx % st.pageSize = _
      rw [heff0]
    · unfold virtLen at hidx
      exact htp₁_eq side _ (by omega)

/-- Single background `tick` decreases `DriftInv` slack by `1` (preserving `WellBalanced` at
`slack = 0`), emits at most `1` physical swap in `[0, st.totalItems)`, and preserves `pageSize`,
`virtLen`, `totalItems`, and `virtAt`. -/
theorem tick_driftInv {st : PagePairState} {slack : ℕ} (hd : DriftInv st slack) :
    let res := st.tick
    let st' := res.1
    let sws := res.2
    DriftInv st' (slack - 1) ∧
    st'.pageSize = st.pageSize ∧
    st'.virtLen = st.virtLen ∧
    st'.totalItems = st.totalItems ∧
    sws.length ≤ 1 ∧
    (∀ sw ∈ sws, sw.p₁ < st.totalItems ∧ sw.p₂ < st.totalItems) ∧
    (∀ {α : Type*} (arr : ℕ → α) (side : Bool) (idx : ℕ), idx < st.virtLen side →
      st'.virtAt (applySwaps sws arr) side idx = st.virtAt arr side idx) := by
  dsimp only
  unfold tick tickOne
  cases hj : st.job with
  | idle =>
    dsimp only
    have hp := hd.pot_bound
    have hsl := hd.slack_le
    have hB32 := hd.pageSize_ge
    simp only [hj, ↓reduceIte] at hp
    have hd0 := maybeStartJob_wellBalanced hd.valid hB32 hj (by omega)
    obtain ⟨hps, _, _, _, hvl, hti⟩ := maybeStartJob_meta st
    exact ⟨hd0.mono (Nat.zero_le _) (by omega), hps, hvl, hti,
      Nat.zero_le 1, by simp, fun arr side idx _ => by
        rw [applySwaps_nil, virtAt, maybeStartJob_toPhys]
        rfl⟩
  | promote s cur =>
    dsimp only
    by_cases hcur : cur < st.pageSize
    · rw [ite_eq_left hcur]
      exact tickOne_promote_step hd hj hcur
    · rw [ite_eq_right hcur]
      obtain ⟨hv1, hphi1, hvl1, hti1, htp1⟩ := tickOne_promote_commit hd hj hcur
      exact tick_commit_to_driftInv hd.slack_le hd.pageSize_ge rfl rfl hv1 hphi1 hvl1 hti1 htp1
  | demoteSwap s cur =>
    dsimp only
    by_cases hcur : cur < st.pageSize
    · rw [ite_eq_left hcur]
      obtain ⟨hd2, hlen, hsw, hvirt⟩ := tickOne_demoteSwap_step hd hj hcur
      exact ⟨hd2, rfl, rfl, rfl, hlen, hsw, hvirt⟩
    · rw [ite_eq_right hcur]
      obtain ⟨hd1, hvl1, hti1, htp1⟩ := tickOne_demoteSwap_commit hd hj hcur
      exact ⟨hd1, rfl, hvl1, hti1, Nat.zero_le 1, by simp, fun arr side idx hidx => by
        simp only [applySwaps_nil, virtAt, maybeStartJob_toPhys, htp1 side idx hidx]⟩
  | demoteBuild s cur =>
    dsimp only
    by_cases hcur : cur < st.pageSize
    · rw [ite_eq_left hcur]
      obtain ⟨hd1, htp1⟩ := tickOne_demoteBuild_step hd hj hcur
      exact ⟨hd1, rfl, rfl, rfl, Nat.zero_le 1, by simp, fun arr side idx hidx => by
        simp only [applySwaps_nil, virtAt, maybeStartJob_toPhys, htp1 side idx hidx]⟩
    · rw [ite_eq_right hcur]
      obtain ⟨hv1, hphi1, hvl1, hti1, htp1⟩ := tickOne_demoteBuild_commit hd hj hcur
      exact tick_commit_to_driftInv hd.slack_le hd.pageSize_ge rfl rfl hv1 hphi1 hvl1 hti1 htp1

private theorem iterTicks_driftInv (k : ℕ) {st : PagePairState} {slack : ℕ}
    (hd : DriftInv st slack) :
    let res := iterSwaps tick k st
    let st' := res.1
    let sws := res.2
    DriftInv st' (slack - k) ∧
    st'.pageSize = st.pageSize ∧
    st'.virtLen = st.virtLen ∧
    st'.totalItems = st.totalItems ∧
    sws.length ≤ k ∧
    (∀ sw ∈ sws, sw.p₁ < st.totalItems ∧ sw.p₂ < st.totalItems) ∧
    (∀ {α : Type*} (arr : ℕ → α) (side : Bool) (idx : ℕ), idx < st.virtLen side →
      st'.virtAt (applySwaps sws arr) side idx = st.virtAt arr side idx) := by
  simpa only [Nat.pred_iterate] using iterSwaps_spec tick DriftInv Nat.pred
    PagePairState.pageSize PagePairState.virtLen PagePairState.totalItems
    (fun s arr side idx => s.virtAt arr side idx) (fun h => tick_driftInv h) k hd

private theorem phi_le_succ_of_tailCount_step {st st' : PagePairState} {side : Bool}
    (hps : st'.pageSize = st.pageSize) (hfp : st'.fullPages = st.fullPages)
    (htc_s : st'.tailCount side ≤ st.tailCount side + 1 ∧
      st.tailCount side ≤ st'.tailCount side + 1)
    (htc_o : ∀ s ≠ side, st'.tailCount s = st.tailCount s) :
    st'.phi ≤ st.phi + 1 := by
  have hp_eq := phi_eq_add_other hps (fun _ _ => congrFun hfp _) htc_o
  rw [hfp] at hp_eq
  unfold dev at hp_eq
  split_ifs at hp_eq <;> omega

private theorem driftInv_of_single_side_tail_step {st st_r : PagePairState} {side : Bool}
    (hw : st.WellBalanced) (hv_r : st_r.Valid)
    (hps : st_r.pageSize = st.pageSize) (hfp : st_r.fullPages = st.fullPages)
    (hth : st_r.tailHead = st.tailHead) (hpo : st_r.pageOf = st.pageOf) (hj : st_r.job = st.job)
    (htc_side : st_r.tailCount side ≤ st.tailCount side + 1 ∧
      st.tailCount side ≤ st_r.tailCount side + 1)
    (htc_other : ∀ s ≠ side, st_r.tailCount s = st.tailCount s)
    (hprom : ∀ s cur, st.job = .promote s cur → ∀ u < cur, st_r.tailPhys s u = st.tailPhys s u)
    (hdemB : ∀ s cur, st.job = .demoteBuild s cur → ∀ u < cur,
      let k := (st.tailHead s + 3 * st.pageSize + u) % (4 * st.pageSize)
      let res := ((st.totalPages - 1) * st.pageSize + u) % (8 * st.pageSize)
      st_r.tailRes s k = st.tailRes s k ∧
      st_r.tailOwnerSide res = st.tailOwnerSide res ∧
      st_r.tailOwnerRing res = st.tailOwnerRing res) :
    DriftInv st_r.maybeStartJob 16 := by
  have htotP : st_r.totalPages = st.totalPages := by
    unfold totalPages
    rw [hfp]
  have hphi_r := phi_le_succ_of_tailCount_step hps hfp htc_side htc_other
  have htc_delta : ∀ s, st_r.tailCount s ≤ st.tailCount s + 1 ∧
      st.tailCount s ≤ st_r.tailCount s + 1 := fun s => by
    by_cases hs : s = side
    · subst hs
      exact htc_side
    · rw [htc_other s hs]
      omega
  by_cases hne : st.job = .idle
  · have hp := hw.pot_bound
    have hB32 := hw.pageSize_ge
    simp only [hne, ↓reduceIte] at hp
    exact (maybeStartJob_wellBalanced hv_r (hps ▸ hB32) (hj.trans hne) (hps.symm ▸ by omega)).mono
      (Nat.zero_le 16) le_rfl
  · have hms : st_r.maybeStartJob = st_r := by
      unfold maybeStartJob
      rw [hj]
      cases hj0 : st.job <;> simp [hj0] at hne ⊢
    rw [hms]
    have hrem : st_r.remTicks = st.remTicks := by
      unfold remTicks
      rw [hj, hps]
    have hp := hw.pot_bound
    rw [ite_eq_right hne] at hp
    have hs_b := hw.side_bound
    have hB32 := hw.pageSize_ge
    have hjv := hw.jobValid
    have hjv_r : st_r.JobValid := by
      unfold JobValid at hjv ⊢
      rw [hj]
      cases hj0 : st.job with
      | idle => exact absurd hj0 hne
      | promote s cur =>
        rw [hj0] at hjv
        obtain ⟨hc_le, _, hst_u⟩ := hjv
        simp only [ActiveSideBound, hj0, remTicks] at hs_b
        have := (htc_delta s).2
        refine ⟨by omega, by omega, fun u hu => ?_⟩
        rw [hprom s cur hj0 u hu, htotP, hps]
        exact hst_u u hu
      | demoteSwap s cur =>
        rw [hj0] at hjv
        simpa only [hps, hfp, hpo, htotP] using hjv
      | demoteBuild s cur =>
        rw [hj0] at hjv
        obtain ⟨hc_le, hq_pos, hp_last, _, _, hst_u⟩ := hjv
        simp only [ActiveSideBound, hj0, remTicks] at hs_b
        have hts_le := hw.tailSum_le
        have := (htc_delta s).1
        have := (htc_delta false).1
        have := (htc_delta true).1
        refine ⟨by omega, hfp ▸ hq_pos, by simpa only [hfp, hpo, htotP] using hp_last, by omega,
          by omega, fun u hu => ?_⟩
        obtain ⟨h1, h2, h3⟩ := hst_u u hu
        obtain ⟨hp1, hp2, hp3⟩ := hdemB s cur hj0 u hu
        rw [hth, hps, htotP]
        exact ⟨hp1.trans h1, hp2.trans h2, hp3.trans h3⟩
    refine ⟨hv_r, hps ▸ hB32, hjv_r, le_rfl, ?_, ?_⟩
    · rw [ite_eq_right (hj.symm ▸ hne), hrem, hps]
      omega
    unfold ActiveSideBound at hs_b ⊢
    rw [hj, hrem, hps]
    cases hj0 : st.job with
    | idle => exact absurd hj0 hne
    | promote s _ | demoteSwap s _ | demoteBuild s _ =>
      simp only [hj0] at hs_b
      have := htc_delta s
      omega

private theorem virtLen_totalItems_of_tailCount_step {st st' : PagePairState} {side : Bool}
    (hps : st'.pageSize = st.pageSize) (hfp : st'.fullPages = st.fullPages)
    (htc_o : ∀ s ≠ side, st'.tailCount s = st.tailCount s) :
    (∀ s ≠ side, st'.virtLen s = st.virtLen s) ∧
    st'.virtLen side + st.tailCount side = st.virtLen side + st'.tailCount side ∧
    st'.totalItems + st.tailCount side = st.totalItems + st'.tailCount side := by
  have hvl_o : ∀ s ≠ side, st'.virtLen s = st.virtLen s := fun s hs => by
    unfold virtLen
    rw [hps, hfp, htc_o s hs]
  have hvl_s : st'.virtLen side + st.tailCount side = st.virtLen side + st'.tailCount side := by
    unfold virtLen
    rw [hps, hfp]
    omega
  refine ⟨hvl_o, hvl_s, ?_⟩
  unfold totalItems
  cases side
  · rw [hvl_o true (by decide)]
    omega
  · rw [hvl_o false (by decide)]
    omega

/-- `rawAppend` on a `Valid` state with room in `side`'s tail (`st.tailCount side + 1 < 4 * B`)
preserves `Valid` and non-tail metadata (`pageSize`, `fullPages`, `pageOf`, `job`), increments
`tailCount side`, `virtLen side`, and `totalItems` by `1`, raises `phi` by at most `1`, maps the
new tail slot to `st.totalItems`, and preserves all earlier tail slots. -/
theorem rawAppend_valid_spec {st : PagePairState} (hv : st.Valid) {side : Bool}
    (htc : st.tailCount side + 1 < 4 * st.pageSize) :
    let st_r := st.rawAppend side
    st_r.Valid ∧
    st_r.phi ≤ st.phi + 1 ∧
    st_r.pageSize = st.pageSize ∧
    st_r.fullPages = st.fullPages ∧
    st_r.tailCount side = st.tailCount side + 1 ∧
    (∀ s ≠ side, st_r.tailCount s = st.tailCount s) ∧
    st_r.pageOf = st.pageOf ∧
    st_r.job = st.job ∧
    st_r.virtLen side = st.virtLen side + 1 ∧
    (∀ s ≠ side, st_r.virtLen s = st.virtLen s) ∧
    st_r.totalItems = st.totalItems + 1 ∧
    st_r.tailPhys side (st.tailCount side) = st.totalItems ∧
    (∀ s t, t < st.tailCount s → st_r.tailPhys s t = st.tailPhys s t) := by
  intro st_r
  have hB := hv.pageSize_pos
  have hts_lt := hv.tailSum_lt
  have hti_eq := st.totalItems_eq
  have htc_r_side : st_r.tailCount side = st.tailCount side + 1 := Function.update_self ..
  have htc_r_other (s : Bool) (hs : s ≠ side) : st_r.tailCount s = st.tailCount s :=
    Function.update_of_ne hs ..
  obtain ⟨hvl_r_other, hvl_s_eq, hti_s_eq⟩ :=
    virtLen_totalItems_of_tailCount_step (st := st) (st' := st_r) rfl rfl htc_r_other
  have hvl_r_side : st_r.virtLen side = st.virtLen side + 1 := by omega
  have hti_r : st_r.totalItems = st.totalItems + 1 := by omega
  have hk_ne_old : ∀ t < st.tailCount side,
      st.ringSlot side t ≠ st.ringSlot side (st.tailCount side) := fun t ht heq =>
    Nat.ne_of_lt ht (ringSlot_inj_of_lt (by omega : t < 4 * st.pageSize) (by omega) heq)
  have htot_lo : st.totalPages * st.pageSize ≤ st.totalItems := by omega
  have htot_hi8 : st.totalItems < st.totalPages * st.pageSize + 8 * st.pageSize := by omega
  have htp_r_old : ∀ s t, t < st.tailCount s → st_r.tailPhys s t = st.tailPhys s t :=
    fun s t ht =>
      hv.tailPhys_transfer ht rfl
        (set2_of_ne _ _ _ _ _ _ fun ⟨hse, hr⟩ => hk_ne_old t (hse ▸ ht) (hse ▸ hr))
        (denseOfCirc_ge _ _ _) ((hv.tail_lt s t ht).trans htot_hi8)
  have htp_r_new : st_r.tailPhys side (st.tailCount side) = st.totalItems :=
    tailPhys_eq_of_mod (set2_self ..) htot_lo htot_hi8
  have hv_r : st_r.Valid :=
    hv.of_same_pages_partition (s₀ := side) rfl rfl rfl rfl rfl
      (htc_r_side.symm ▸ htc) htc_r_other (hv.tailHead_lt side) (fun _ _ => rfl)
      (fun s t ht => by
        by_cases hc : s = side ∧ t = st.tailCount side
        · obtain ⟨rfl, rfl⟩ := hc
          exact Or.inr ⟨st.totalItems, hti_r.symm ▸ Nat.lt_succ_self _, set2_self ..,
            Function.update_self .., Function.update_self .., htp_r_new⟩
        · have ht' : t < st.tailCount s := by
            simp only [st_r, rawAppend, Function.update_apply] at ht
            split_ifs at ht with hs
            · subst hs
              exact lt_of_le_of_ne (Nat.lt_succ_iff.mp ht) fun h => hc ⟨rfl, h⟩
            · exact ht
          have hnr : st.tailRes s (st.ringSlot s t) ≠ st.totalItems % (8 * st.pageSize) := by
            rw [← hv.tailPhys_mod ht']
            exact fun heq => Nat.ne_of_lt (hv.tail_lt s t ht')
              (mod_inj_of_range (denseOfCirc_ge _ _ _) ((hv.tail_lt s t ht').trans htot_hi8)
                htot_lo htot_hi8 heq)
          obtain ⟨hos, hor⟩ := hv.owner_tail s t ht'
          exact Or.inl ⟨t, ht',
            set2_of_ne _ _ _ _ _ _ fun ⟨hse, hr⟩ => hk_ne_old t (hse ▸ ht') (hse ▸ hr),
            (Function.update_of_ne hnr ..).trans hos, (Function.update_of_ne hnr ..).trans hor,
            by simpa only [hti_r, htp_r_old s t ht'] using
              (hv.tail_lt s t ht').trans (Nat.lt_succ_self _)⟩)
      (fun p hplo hphi_p => by
        rw [hti_r] at hphi_p
        by_cases hp_eq : p = st.totalItems
        · exact ⟨side, st.tailCount side, by simp [st_r, rawAppend], hp_eq ▸ htp_r_new⟩
        · obtain ⟨s, t, htp, htpp⟩ := hv.tailPhys_surj hplo (by omega)
          exact ⟨s, t, if hs : s = side then hs ▸ htc_r_side.symm ▸ Nat.lt_succ_of_lt (hs ▸ htp)
            else (htc_r_other s hs).symm ▸ htp, (htp_r_old s t htp).trans htpp⟩)
  exact ⟨hv_r, phi_le_succ_of_tailCount_step rfl rfl (by omega) htc_r_other, rfl, rfl,
    htc_r_side, htc_r_other, rfl, rfl, hvl_r_side, hvl_r_other, hti_r, htp_r_new, htp_r_old⟩

/-- `rawAppend side` preserves `toPhysWith` on all existing virtual coordinates and maps the newly
appended coordinate `(side, st.virtLen side)` to physical slot `st.totalItems`. -/
theorem Valid.rawAppend_toPhysWith {st : PagePairState} (hv : st.Valid) {side : Bool}
    (hr_lt : st.tailCount side + 1 < 4 * st.pageSize)
    (eff₁ eff₂ : ℕ → ℕ → ℕ)
    (heff : ∀ P < st.totalPages, ∀ off < st.pageSize, eff₁ P off = eff₂ P off)
    (s : Bool) (idx : ℕ) (hidx : idx < (st.rawAppend side).virtLen s) :
    (st.rawAppend side).toPhysWith eff₁ s idx =
      if s = side ∧ idx = st.virtLen side then st.totalItems
      else st.toPhysWith eff₂ s idx := by
  obtain ⟨_, _, hps_r, hfp_r, _, _, hpo_r, _, hvl_s, hvl_o, _, htp_new, htp_old⟩ :=
    rawAppend_valid_spec hv hr_lt
  by_cases hc : s = side ∧ idx = st.virtLen side
  · obtain ⟨rfl, rfl⟩ := hc
    rw [ite_eq_left ⟨rfl, rfl⟩]
    unfold toPhysWith
    dsimp only
    have hlt_f : ¬(st.virtLen s < st.fullPages s * st.pageSize) := by
      unfold virtLen
      omega
    have hsub : st.virtLen s - st.fullPages s * st.pageSize = st.tailCount s := by
      unfold virtLen
      omega
    rw [hfp_r, hps_r, ite_eq_right hlt_f, hsub, htp_new]
  · rw [ite_eq_right hc]
    have hidx_old : idx < st.virtLen s := by
      by_cases hs : s = side
      · subst hs
        rw [hvl_s] at hidx
        have hne : idx ≠ st.virtLen s := fun h => hc ⟨rfl, h⟩
        omega
      · rwa [hvl_o s hs] at hidx
    unfold toPhysWith
    dsimp only
    rw [hfp_r, hps_r]
    split_ifs with hlt
    · have hB := hv.pageSize_pos
      have hP := hv.page_lt s (idx / st.pageSize) ((Nat.div_lt_iff_lt_mul hB).mpr hlt)
      rw [hpo_r, heff _ hP _ (Nat.mod_lt idx hB)]
    · have ht_lt : idx - st.fullPages s * st.pageSize < st.tailCount s := by
        unfold virtLen at hidx_old
        omega
      exact htp_old s _ ht_lt

private theorem rawAppend_driftInv {st : PagePairState} (hw : st.WellBalanced) (side : Bool) :
    let st_r := st.rawAppend side
    DriftInv st_r.maybeStartJob 16 ∧
    st_r.virtLen side = st.virtLen side + 1 ∧
    (∀ s ≠ side, st_r.virtLen s = st.virtLen s) ∧
    st_r.totalItems = st.totalItems + 1 := by
  intro st_r
  have hv := hw.valid
  have hB32 := hw.pageSize_ge
  have htc_le := hw.tailCount_le side
  have hts_le := hw.tailSum_le
  have hti_eq := st.totalItems_eq
  obtain ⟨hv_r, _, _, _, htc_r_side, htc_r_other, _, _, hvl_r_side, hvl_r_other, hti_r, _,
      htp_r_old⟩ := rawAppend_valid_spec hv (side := side) (by omega)
  have hd_ms := driftInv_of_single_side_tail_step (side := side) hw hv_r rfl rfl rfl rfl rfl
    (by omega) htc_r_other
    (fun s cur hj u hu => by
      obtain ⟨_, _, _⟩ := by simpa only [JobValid, hj] using hw.jobValid
      exact htp_r_old s u (by omega))
    (fun s cur hj u hu => by
      obtain ⟨_, hq_pos, _, _, _, _⟩ := by simpa only [JobValid, hj] using hw.jobValid
      have hs_b := by simpa only [ActiveSideBound, hj, remTicks] using hw.side_bound
      obtain ⟨hk_ne, hres_ne⟩ := hv.staged_disjoint hq_pos (u := u) (by omega)
      have hc_ne : ¬(s = side ∧ (st.tailHead s + 3 * st.pageSize + u) % (4 * st.pageSize) =
          st.ringSlot side (st.tailCount side)) := fun ⟨hse, hr⟩ =>
        hk_ne (st.tailCount s) (by omega) (hse ▸ hr.symm)
      have hru_ne : ((st.totalPages - 1) * st.pageSize + u) % (8 * st.pageSize) ≠
          st.totalItems % (8 * st.pageSize) :=
        (hres_ne st.totalItems (by omega) (by omega)).symm
      exact ⟨set2_of_ne _ _ _ _ _ _ hc_ne, Function.update_of_ne hru_ne _ _,
        Function.update_of_ne hru_ne _ _⟩)
  exact ⟨hd_ms, hvl_r_side, hvl_r_other, hti_r⟩

/-- **`stepAppend` Preservation & Virtual-Array Specification (`stepAppend_spec`).**
Appending at `(side, st.virtLen side)` on a `WellBalanced` state preserves `WellBalanced`, emits at
most `16` swaps strictly inside `[0, st.totalItems + 1)`, maps `(side, st.virtLen side)` to the new
item originally placed at physical slot `st.totalItems`, and leaves every existing entry `(s, idx)`
unchanged across both virtual arrays. -/
theorem stepAppend_spec {st : PagePairState} (hw : st.WellBalanced) (side : Bool) :
    let res := st.stepAppend side
    let st' := res.1
    let sws := res.2
    st'.WellBalanced ∧
    st'.pageSize = st.pageSize ∧
    st'.virtLen side = st.virtLen side + 1 ∧
    (∀ s ≠ side, st'.virtLen s = st.virtLen s) ∧
    st'.totalItems = st.totalItems + 1 ∧
    sws.length ≤ 16 ∧
    (∀ sw ∈ sws, sw.p₁ < st.totalItems + 1 ∧ sw.p₂ < st.totalItems + 1) ∧
    (∀ {α : Type*} (arr : ℕ → α) (s : Bool) (idx : ℕ), idx < st'.virtLen s →
      st'.virtAt (applySwaps sws arr) s idx =
        if s = side ∧ idx = st.virtLen side then arr st.totalItems
        else st.virtAt arr s idx) := by
  set st_r := st.rawAppend side
  obtain ⟨hd_ms, hvl_r_side, hvl_r_other, hti_r⟩ := rawAppend_driftInv hw side
  dsimp only [stepAppend]
  obtain ⟨hps_m, _, _, _, hvl_m, hti_m⟩ := maybeStartJob_meta st_r
  obtain ⟨hd', hps', hvl', hti', hlen', hsw', hvirt'⟩ := iterTicks_driftInv 16 hd_ms
  rw [Nat.sub_self] at hd'
  have hvl_fin : (iterSwaps tick 16 st_r.maybeStartJob).1.virtLen = st_r.virtLen := hvl'.trans hvl_m
  have hti_fin : (iterSwaps tick 16 st_r.maybeStartJob).1.totalItems = st.totalItems + 1 :=
    (hti'.trans hti_m).trans hti_r
  refine ⟨hd', hps'.trans hps_m, ?_, ?_, hti_fin, hlen', ?_, fun arr s idx hidx => ?_⟩
  · rw [hvl_fin]
    exact hvl_r_side
  · intro s hs
    rw [hvl_fin]
    exact hvl_r_other s hs
  · intro sw hsw
    rw [hti_m, hti_r] at hsw'
    exact hsw' sw hsw
  · rw [hvl_fin] at hidx
    rw [hvirt' arr s idx (hvl_m.symm ▸ hidx)]
    unfold virtAt
    rw [maybeStartJob_toPhys]
    have hB32 := hw.pageSize_ge
    have htc_le := hw.tailCount_le side
    rw [toPhys, hw.valid.rawAppend_toPhysWith (by omega) st_r.effPage st.effPage
      (fun _ _ _ _ => rfl) s idx hidx]
    split_ifs <;> rfl

private theorem Valid.popLastTail {st₁ : PagePairState} {side : Bool}
    (hv1 : st₁.Valid) (hpos : 0 < st₁.tailCount side)
    (hlast : st₁.tailPhys side (st₁.tailCount side - 1) = st₁.totalItems - 1) :
    ({ st₁ with tailCount := Function.update st₁.tailCount side (st₁.tailCount side - 1) } :
      PagePairState).Valid := by
  set st_r : PagePairState :=
    { st₁ with tailCount := Function.update st₁.tailCount side (st₁.tailCount side - 1) }
  have htc_r_side : st_r.tailCount side = st₁.tailCount side - 1 := Function.update_self ..
  have htc_r_other (s : Bool) (hs : s ≠ side) : st_r.tailCount s = st₁.tailCount s :=
    Function.update_of_ne hs ..
  obtain ⟨_, _, hti_s_eq⟩ :=
    virtLen_totalItems_of_tailCount_step (st := st₁) (st' := st_r) rfl rfl htc_r_other
  have hti_r : st_r.totalItems = st₁.totalItems - 1 := by omega
  have hlt1_of_r : ∀ {s t}, t < st_r.tailCount s → t < st₁.tailCount s := fun {s t} ht => by
    simp only [st_r, Function.update_apply] at ht
    split_ifs at ht with hs
    · subst hs
      omega
    · exact ht
  exact hv1.of_same_pages_partition (s₀ := side) rfl rfl rfl rfl rfl
    (htc_r_side.symm ▸ (Nat.sub_le ..).trans_lt (hv1.tailCount_lt side))
    htc_r_other (hv1.tailHead_lt side) (fun _ _ => rfl)
    (fun s t ht => by
      have ht1 := hlt1_of_r ht
      have hp_lt := hv1.tail_lt s t ht1
      have hp_ne : st₁.tailPhys s t ≠ st₁.totalItems - 1 := fun heq => by
        obtain ⟨rfl, _⟩ := hv1.tailPhys_inj ht1 (by omega) (heq.trans hlast.symm)
        rw [htc_r_side] at ht
        omega
      obtain ⟨hos, hor⟩ := hv1.owner_tail s t ht1
      exact Or.inl ⟨t, ht1, rfl, hos, hor, by
        change st₁.tailPhys s t < st_r.totalItems
        omega⟩)
    (fun p hplo hphi_p => by
      rw [hti_r] at hphi_p
      obtain ⟨s, t, htp, htpp⟩ := hv1.tailPhys_surj hplo (by omega)
      refine ⟨s, t, ?_, htpp⟩
      simp only [st_r, Function.update_apply]
      split_ifs with hs
      · subst hs
        have : t ≠ st₁.tailCount s - 1 := fun heq => by
          rw [heq, hlast] at htpp
          omega
        omega
      · exact htp)

/-- `rawPopBack` on a `Valid` state with nonempty tail (`0 < st.tailCount side`) preserves `Valid`
and non-tail metadata (`pageSize`, `fullPages`, `tailHead`, `pageOf`, `job`), decrements
`tailCount side`, `virtLen side`, and `totalItems` by `1`, raises `phi` by at most `1`, emits at
most `1` swap in the tail region `[st.totalPages * st.pageSize, st.totalItems)`, tracks how
`tailPhys` permutes, and preserves every remaining virtual entry. -/
theorem rawPopBack_valid_spec {st : PagePairState} (hv : st.Valid) {side : Bool}
    (hr_pos : 0 < st.tailCount side) :
    let res := st.rawPopBack side
    let st_r := res.1
    let sws₀ := res.2
    st_r.Valid ∧
    st_r.phi ≤ st.phi + 1 ∧
    st_r.pageSize = st.pageSize ∧
    st_r.fullPages = st.fullPages ∧
    st_r.tailCount side = st.tailCount side - 1 ∧
    (∀ s ≠ side, st_r.tailCount s = st.tailCount s) ∧
    st_r.tailHead = st.tailHead ∧
    st_r.pageOf = st.pageOf ∧
    st_r.job = st.job ∧
    st_r.virtLen side = st.virtLen side - 1 ∧
    (∀ s ≠ side, st_r.virtLen s = st.virtLen s) ∧
    st_r.totalItems = st.totalItems - 1 ∧
    sws₀.length ≤ 1 ∧
    (∀ sw ∈ sws₀, st.totalPages * st.pageSize ≤ sw.p₁ ∧ sw.p₁ < st.totalItems ∧
      st.totalPages * st.pageSize ≤ sw.p₂ ∧ sw.p₂ < st.totalItems) ∧
    (∀ s t, t < st_r.tailCount s →
      st_r.tailPhys s t =
        if st.tailPhys s t = st.tailPhys side (st.tailCount side - 1) then st.totalItems - 1
        else if st.tailPhys s t = st.totalItems - 1 then st.tailPhys side (st.tailCount side - 1)
        else st.tailPhys s t) ∧
    (∀ {α : Type*} (arr : ℕ → α) (s : Bool) (idx : ℕ), idx < st_r.virtLen s →
      st_r.virtAt (applySwaps sws₀ arr) s idx = st.virtAt arr s idx) := by
  dsimp only [rawPopBack]
  have hti_eq := st.totalItems_eq
  have hvl_pos : 0 < st.virtLen side := by
    unfold virtLen
    omega
  have hp2_lo : st.totalPages * st.pageSize ≤ st.totalItems - 1 := by
    cases side <;> omega
  set p₁ := st.tailPhys side (st.tailCount side - 1)
  have hp₁_lo : st.totalPages * st.pageSize ≤ p₁ := denseOfCirc_ge _ _ _
  have hp₁_hi : p₁ < st.totalItems := hv.tail_lt side (st.tailCount side - 1) (by omega)
  obtain ⟨hv1, hps1, hfp1, htc1, hth1, hpo1, _, _, hj1, hsw0_len, _, htp_f, hvirt0⟩ :=
    swapTailSlots_spec hv hp₁_lo hp₁_hi hp2_lo (by omega)
  set st₁ := (st.swapTailSlots p₁ (st.totalItems - 1)).1
  set sws₀ := (st.swapTailSlots p₁ (st.totalItems - 1)).2
  set st_r : PagePairState :=
    { st₁ with tailCount := Function.update st₁.tailCount side (st.tailCount side - 1) }
  have hsw0_b : ∀ sw ∈ sws₀, st.totalPages * st.pageSize ≤ sw.p₁ ∧ sw.p₁ < st.totalItems ∧
      st.totalPages * st.pageSize ≤ sw.p₂ ∧ sw.p₂ < st.totalItems := fun sw hsw => by
    dsimp only [sws₀, swapTailSlots] at hsw
    split_ifs at hsw with heq
    · cases hsw
    · simp only [List.mem_singleton] at hsw
      subst hsw
      exact ⟨hp₁_lo, hp₁_hi, hp2_lo, Nat.sub_lt (by omega) Nat.zero_lt_one⟩
  have hti1 : st₁.totalItems = st.totalItems := by
    unfold totalItems virtLen
    rw [hps1, hfp1, htc1]
  have htp_last : st₁.tailPhys side (st₁.tailCount side - 1) = st₁.totalItems - 1 := by
    rw [hti1, htc1, htp_f side (st.tailCount side - 1) (by omega), ite_eq_left rfl]
  have htc_r_side : st_r.tailCount side = st.tailCount side - 1 := Function.update_self ..
  have htc_r_other (s : Bool) (hs : s ≠ side) : st_r.tailCount s = st.tailCount s :=
    (Function.update_of_ne hs ..).trans (congrFun htc1 s)
  obtain ⟨hvl_r_other, hvl_s_eq, hti_s_eq⟩ :=
    virtLen_totalItems_of_tailCount_step (st' := st_r) hps1 hfp1 htc_r_other
  have hvl_r_side : st_r.virtLen side = st.virtLen side - 1 := by omega
  have hti_r : st_r.totalItems = st.totalItems - 1 := by omega
  have hv_r : st_r.Valid := by
    have heq : st_r =
        { st₁ with tailCount := Function.update st₁.tailCount side (st₁.tailCount side - 1) } := by
      simp [st_r, htc1]
    exact heq ▸ hv1.popLastTail (htc1.symm ▸ hr_pos) htp_last
  have hphi_r := phi_le_succ_of_tailCount_step (st' := st_r) hps1 hfp1 (by omega) htc_r_other
  refine ⟨hv_r, hphi_r, hps1, hfp1, htc_r_side, htc_r_other, hth1, hpo1, hj1, hvl_r_side,
    hvl_r_other, hti_r, hsw0_len, hsw0_b, fun s t ht => htp_f s t ?_,
    fun arr s idx hidx => hvirt0 arr s idx ?_⟩
  · change t < st_r.tailCount s at ht
    by_cases hs : s = side
    · subst hs
      omega
    · rwa [htc_r_other s hs] at ht
  · by_cases hs : s = side
    · subst hs
      omega
    · rwa [hvl_r_other s hs] at hidx

private theorem rawPopBack_driftInv {st : PagePairState} (hw : st.WellBalanced) {side : Bool}
    (hpos : 0 < st.virtLen side) :
    let res := st.rawPopBack side
    let st_r := res.1
    let sws₀ := res.2
    DriftInv st_r.maybeStartJob 16 ∧
    st_r.pageSize = st.pageSize ∧
    st_r.virtLen side = st.virtLen side - 1 ∧
    (∀ s ≠ side, st_r.virtLen s = st.virtLen s) ∧
    st_r.totalItems = st.totalItems - 1 ∧
    sws₀.length ≤ 1 ∧
    (∀ sw ∈ sws₀, sw.p₁ < st.totalItems ∧ sw.p₂ < st.totalItems) ∧
    (∀ {α : Type*} (arr : ℕ → α) (s : Bool) (idx : ℕ), idx < st_r.virtLen s →
      st_r.virtAt (applySwaps sws₀ arr) s idx = st.virtAt arr s idx) := by
  have hv := hw.valid
  have hr_pos : 0 < st.tailCount side := hw.tailCount_pos_of_virtLen hpos
  have hti_eq := st.totalItems_eq
  obtain ⟨hv_r, _, hps1, hfp1, htc_r_side, htc_r_other, hth1, hpo1, hj1, hvl_r_side, hvl_r_other,
      hti_r, hsw0_len, hsw0_b, htp_r, hvirt0⟩ := rawPopBack_valid_spec hv hr_pos
  have hd_ms := driftInv_of_single_side_tail_step (side := side) hw hv_r hps1 hfp1 hth1 hpo1 hj1
    (by omega) htc_r_other
    (fun s cur hj u hu => by
      obtain ⟨_, _, hst_u⟩ := by simpa only [JobValid, hj] using hw.jobValid
      have hs_b := by simpa only [ActiveSideBound, hj, remTicks] using hw.side_bound
      have hB32 := hw.pageSize_ge
      have htot_gt : st.totalPages * st.pageSize + st.pageSize < st.totalItems - 1 := by
        cases s <;> omega
      have hne1 : st.tailPhys s u ≠ st.tailPhys side (st.tailCount side - 1) := fun heq => by
        obtain ⟨rfl, _⟩ := hv.tailPhys_inj (by omega) (by omega) heq
        omega
      have hu_lt : u < (st.rawPopBack side).1.tailCount s := by
        by_cases hs : s = side
        · subst hs
          omega
        · rw [htc_r_other s hs]
          omega
      have hu_eq := hst_u u hu
      rw [htp_r s u hu_lt, ite_eq_right hne1, ite_eq_right (by omega : st.tailPhys s u ≠ _)])
    (fun s cur hj u hu => by
      obtain ⟨_, hq_pos, _, htc_3B, hts_7B, _⟩ := by simpa only [JobValid, hj] using hw.jobValid
      obtain ⟨hk_ne, hres_ne⟩ := hv.staged_disjoint hq_pos (u := u) (by omega)
      exact swapTailSlots_preserves_staged hv hsw0_b
        (fun t ht => hk_ne t (by omega))
        (fun p hlo hhi => hres_ne p hlo (hhi.trans_le (by omega))))
  refine ⟨hd_ms, hps1, hvl_r_side, hvl_r_other, hti_r, hsw0_len, fun sw hsw => ?_, hvirt0⟩
  obtain ⟨_, h1, _, h2⟩ := hsw0_b sw hsw
  exact ⟨h1, h2⟩

/-- **`stepPopBack` Preservation & Virtual-Array Specification (`stepPopBack_spec`).**
Popping `(side, st.virtLen side - 1)` on a `WellBalanced` state (`0 < st.virtLen side`) preserves
`WellBalanced`, emits at most `17` swaps strictly inside `[0, st.totalItems)`, and preserves every
remaining virtual coordinate `idx < st'.virtLen s` across both arrays. -/
theorem stepPopBack_spec {st : PagePairState} (hw : st.WellBalanced) {side : Bool}
    (hpos : 0 < st.virtLen side) :
    let res := st.stepPopBack side
    let st' := res.1
    let sws := res.2
    st'.WellBalanced ∧
    st'.pageSize = st.pageSize ∧
    st'.virtLen side = st.virtLen side - 1 ∧
    (∀ s ≠ side, st'.virtLen s = st.virtLen s) ∧
    st'.totalItems = st.totalItems - 1 ∧
    sws.length ≤ 17 ∧
    (∀ sw ∈ sws, sw.p₁ < st.totalItems ∧ sw.p₂ < st.totalItems) ∧
    (∀ {α : Type*} (arr : ℕ → α) (s : Bool) (idx : ℕ), idx < st'.virtLen s →
      st'.virtAt (applySwaps sws arr) s idx = st.virtAt arr s idx) := by
  have hstep : st.stepPopBack side =
      ((iterSwaps tick 16 (st.rawPopBack side).1.maybeStartJob).1,
        (st.rawPopBack side).2 ++ (iterSwaps tick 16 (st.rawPopBack side).1.maybeStartJob).2) := rfl
  dsimp only
  rw [hstep]
  dsimp only
  obtain ⟨hd_ms, hps1, hvl_r_side, hvl_r_other, hti_r, hsw0_len, hsw0_lt, hvirt0⟩ :=
    rawPopBack_driftInv hw hpos
  obtain ⟨hps_m, _, _, _, hvl_m, hti_m⟩ := maybeStartJob_meta (st.rawPopBack side).1
  obtain ⟨hd', hps', hvl', hti', hlen', hsw', hvirt'⟩ := iterTicks_driftInv 16 hd_ms
  rw [Nat.sub_self] at hd'
  have hvl_fin : (iterSwaps tick 16 (st.rawPopBack side).1.maybeStartJob).1.virtLen =
      (st.rawPopBack side).1.virtLen := hvl'.trans hvl_m
  have hti_fin : (iterSwaps tick 16 (st.rawPopBack side).1.maybeStartJob).1.totalItems =
      st.totalItems - 1 := (hti'.trans hti_m).trans hti_r
  refine ⟨hd', (hps'.trans hps_m).trans hps1, ?_, ?_, hti_fin, ?_, ?_, fun arr s idx hidx => ?_⟩
  · rw [hvl_fin]
    exact hvl_r_side
  · intro s hs
    rw [hvl_fin]
    exact hvl_r_other s hs
  · rw [List.length_append]
    omega
  · intro sw hsw
    rcases List.mem_append.mp hsw with h1 | h2
    · exact hsw0_lt sw h1
    · rw [hti_m, hti_r] at hsw'
      obtain ⟨h1', h2'⟩ := hsw' sw h2
      exact ⟨by omega, by omega⟩
  · rw [hvl_fin] at hidx
    rw [applySwaps_append, hvirt' _ s idx (hvl_m.symm ▸ hidx)]
    unfold virtAt
    rw [maybeStartJob_toPhys]
    exact hvirt0 arr s idx hidx

/-! ## Identity-Prefix Preservation, Tail-Swap Metadata, and Job Potential -/

/-- `swapTailSlots` preserves all page-directory, size, tail-count, tail-head, and job metadata. -/
theorem swapTailSlots_meta_eq (st : PagePairState) (p₁ p₂ : ℕ) :
    let st' := (st.swapTailSlots p₁ p₂).1
    st'.pageSize = st.pageSize ∧ st'.fullPages = st.fullPages ∧
    st'.tailCount = st.tailCount ∧ st'.tailHead = st.tailHead ∧
    st'.pageOf = st.pageOf ∧ st'.ownerSide = st.ownerSide ∧
    st'.ownerVp = st.ownerVp ∧ st'.job = st.job := by
  dsimp only
  unfold swapTailSlots swapTailSlotsState
  split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `swapTailSlots` preserves the drift potential `phi`. -/
theorem swapTailSlots_phi (st : PagePairState) (p₁ p₂ : ℕ) :
    (st.swapTailSlots p₁ p₂).1.phi = st.phi := by
  obtain ⟨hps, hfp, htc, _, _, _, _, _⟩ := swapTailSlots_meta_eq st p₁ p₂
  unfold phi
  rw [hps, hfp, htc]

private def jobNotFalse : PageJob → Prop
  | .promote false _ | .demoteSwap false _ | .demoteBuild false _ => False
  | _ => True

private structure PrefixFixed (st : PagePairState) (k : ℕ) : Prop where
  pageSize_pos : 0 < st.pageSize
  fp_false : st.fullPages false = 0
  tc_false : st.tailCount false = 0
  job_true : jobNotFalse st.job
  k_le : k ≤ st.fullPages true
  fixed_lt : ∀ vp < k, st.pageOf true vp = vp ∧ st.ownerSide vp = true ∧ st.ownerVp vp = vp
  ge_of_ge : ∀ vp, k ≤ vp → vp < st.fullPages true → k ≤ st.pageOf true vp
  own_ge_of_ge : ∀ P, k ≤ P → P < st.fullPages true → k ≤ st.ownerVp P
  own_ge_of_ge_vp : ∀ vp, k ≤ vp → vp < st.fullPages true → k ≤ st.ownerVp (st.pageOf true vp)

private theorem PrefixFixed.of_valid {st : PagePairState} (hv : st.Valid) (hjv : st.JobValid)
    (hf0 : st.fullPages false = 0) (ht0 : st.tailCount false = 0)
    {k : ℕ} (hk : k ≤ st.fullPages true) (hpref : ∀ vp < k, st.pageOf true vp = vp) :
    PrefixFixed st k where
  pageSize_pos := hv.pageSize_pos
  fp_false := hf0
  tc_false := ht0
  job_true := by
    have := hv.pageSize_pos
    unfold JobValid at hjv
    cases hj : st.job with
    | idle => trivial
    | promote s cur | demoteSwap s cur | demoteBuild s cur =>
      rw [hj] at hjv
      cases s
      · omega
      · trivial
  k_le := hk
  fixed_lt := fun vp hvp => by
    have hpo := hpref vp hvp
    obtain ⟨hos, hov⟩ := hv.owner_pageOf true vp (hvp.trans_le hk)
    rw [hpo] at hos hov
    exact ⟨hpo, hos, hov⟩
  ge_of_ge := fun vp hlo hhi => by
    by_contra hlt
    have hpo := hpref (st.pageOf true vp) (Nat.lt_of_not_ge hlt)
    obtain ⟨_, hov⟩ := hv.owner_pageOf true vp hhi
    obtain ⟨_, hov2⟩ := hv.owner_pageOf true (st.pageOf true vp)
      ((Nat.lt_of_not_ge hlt).trans_le hk)
    rw [hpo] at hov2
    omega
  own_ge_of_ge := fun P hlo hhi => by
    have htot : st.totalPages = st.fullPages true := by
      unfold totalPages
      rw [hf0, Nat.zero_add]
    obtain ⟨hvpP, hpo⟩ := hv.pageOf_owner P (htot ▸ hhi)
    have hos : st.ownerSide P = true := by
      cases hs : st.ownerSide P
      · rw [hs, hf0] at hvpP
        exact absurd hvpP (Nat.not_lt_zero _)
      · rfl
    rw [hos] at hpo
    by_contra hlt
    have hp := hpref (st.ownerVp P) (Nat.lt_of_not_ge hlt)
    omega
  own_ge_of_ge_vp := fun vp hlo hhi => by
    rw [(hv.owner_pageOf true vp hhi).2]
    exact hlo

private theorem PrefixFixed.of_same {st st' : PagePairState} {k : ℕ} (hp : PrefixFixed st k)
    (hps : st'.pageSize = st.pageSize) (hfp : st'.fullPages = st.fullPages)
    (htc : st'.tailCount false = 0) (hjob : jobNotFalse st'.job)
    (hpo : st'.pageOf = st.pageOf) (hos : st'.ownerSide = st.ownerSide)
    (hov : st'.ownerVp = st.ownerVp) : PrefixFixed st' k where
  pageSize_pos := hps ▸ hp.pageSize_pos
  fp_false := hfp.symm ▸ hp.fp_false
  tc_false := htc
  job_true := hjob
  k_le := hfp.symm ▸ hp.k_le
  fixed_lt := fun vp hv => by
    rw [hpo, hos, hov]
    exact hp.fixed_lt vp hv
  ge_of_ge := fun vp h1 h2 => by
    rw [hfp] at h2
    rw [hpo]
    exact hp.ge_of_ge vp h1 h2
  own_ge_of_ge := fun P h1 h2 => by
    rw [hfp] at h2
    rw [hov]
    exact hp.own_ge_of_ge P h1 h2
  own_ge_of_ge_vp := fun vp h1 h2 => by
    rw [hfp] at h2
    rw [hpo, hov]
    exact hp.own_ge_of_ge_vp vp h1 h2

private theorem PrefixFixed.maybeStartJob {st : PagePairState} {k : ℕ}
    (hp : PrefixFixed st k) : PrefixFixed st.maybeStartJob k := by
  unfold PagePairState.maybeStartJob
  cases hj : st.job with
  | promote _ _ | demoteSwap _ _ | demoteBuild _ _ => exact hp
  | idle =>
    dsimp only
    have hf_none : st.startSideJob false = none := by
      unfold startSideJob
      rw [hp.tc_false, hp.fp_false]
      have := hp.pageSize_pos
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [hf_none]
    dsimp only
    split
    · rename_i j ht
      unfold startSideJob at ht
      have hj_true : jobNotFalse j := by
        split_ifs at ht <;> simp only [Option.some.injEq] at ht <;> subst ht <;> trivial
      exact hp.of_same rfl rfl hp.tc_false hj_true rfl rfl rfl
    · exact hp

private theorem PrefixFixed.commitPromote {st : PagePairState} {k : ℕ} (hp : PrefixFixed st k) :
    PrefixFixed (st.commitPromoteState true)
      (if k = st.fullPages true then (st.commitPromoteState true).fullPages true else k) := by
  have htotP : st.totalPages = st.fullPages true := by
    simp [totalPages, hp.fp_false]
  have hk_le := hp.k_le
  dsimp only [commitPromoteState]
  refine ⟨hp.pageSize_pos, by simp [hp.fp_false], by simp [hp.tc_false], trivial, ?_,
    fun vp hvp => ?_, fun vp hlo hhi => ?_, fun P hlo hhi => ?_, fun vp hlo hhi => ?_⟩
  · simp only [Function.update_self]
    split_ifs <;> omega
  · by_cases heq : vp = st.fullPages true
    · simp [heq, set2, htotP]
    · simp only [Function.update_self] at hvp
      simp [set2, heq, show vp ≠ st.totalPages by omega,
        hp.fixed_lt vp (by split_ifs at hvp <;> omega)]
  · simp only [Function.update_self] at hlo hhi
    split_ifs at hlo ⊢
    · omega
    · by_cases heq : vp = st.fullPages true
      · simpa [heq, set2, htotP] using hk_le
      · simpa [set2, heq] using hp.ge_of_ge vp hlo (by omega)
  · simp only [Function.update_self] at hlo hhi
    split_ifs at hlo ⊢
    · omega
    · by_cases heq : P = st.totalPages
      · simpa [heq] using hk_le
      · simpa [heq] using hp.own_ge_of_ge P hlo (by omega)
  · simp only [Function.update_self] at hlo hhi
    split_ifs at hlo ⊢
    · omega
    · by_cases heq : vp = st.fullPages true
      · simpa [heq, set2, htotP] using hk_le
      · simp only [set2, heq, and_false, ↓reduceIte, Function.update_apply]
        split_ifs
        · exact hk_le
        · exact hp.own_ge_of_ge_vp vp hlo (by omega)

private theorem PrefixFixed.commitDemoteSwap {st : PagePairState} {k : ℕ} (hp : PrefixFixed st k) :
    PrefixFixed (st.commitDemoteSwapState true) k := by
  have htotP : st.totalPages = st.fullPages true := by
    simp [totalPages, hp.fp_false]
  have hk_le := hp.k_le
  dsimp only [commitDemoteSwapState, swapPhysPages]
  have hlast_ge : k < st.fullPages true →
      k ≤ st.pageOf true (st.fullPages true - 1) ∧
      k ≤ st.ownerVp (st.pageOf true (st.fullPages true - 1)) ∧
      k ≤ st.ownerVp (st.totalPages - 1) :=
    fun _ => ⟨hp.ge_of_ge _ (by omega) (by omega), hp.own_ge_of_ge_vp _ (by omega) (by omega),
      htotP.symm ▸ hp.own_ge_of_ge _ (by omega) (by omega)⟩
  refine ⟨hp.pageSize_pos, hp.fp_false, hp.tc_false, trivial, hk_le,
    fun vp hvp => ?_, fun vp hlo hhi => ?_, fun P hlo hhi => ?_, fun vp hlo hhi => ?_⟩
  · by_cases hk_eq : k = st.fullPages true
    · subst hk_eq
      obtain ⟨hpo_l, hos_l, hov_l⟩ := hp.fixed_lt (st.fullPages true - 1) (by omega)
      rw [htotP, hpo_l, hos_l, hov_l]
      by_cases hv : vp = st.fullPages true - 1
      · simp [hv]
      · simp [hv, hp.fixed_lt vp hvp]
    · have := hlast_ge (lt_of_le_of_ne hk_le hk_eq)
      simp [show vp ≠ st.ownerVp (st.pageOf true (st.fullPages true - 1)) by omega,
        show vp ≠ st.ownerVp (st.totalPages - 1) by omega, show vp ≠ st.totalPages - 1 by omega,
        show vp ≠ st.pageOf true (st.fullPages true - 1) by omega, hp.fixed_lt vp hvp]
  · dsimp only at hhi ⊢
    obtain ⟨hPd_ge, _, _⟩ := hlast_ge (lt_of_le_of_lt hlo hhi)
    have hge := hp.ge_of_ge vp hlo hhi
    split_ifs <;> omega
  · dsimp only at hhi ⊢
    obtain ⟨_, hvpd_ge, hvpl_ge⟩ := hlast_ge (lt_of_le_of_lt hlo hhi)
    have hge := hp.own_ge_of_ge P hlo hhi
    simp only [Function.update_apply]
    split_ifs <;> omega
  · dsimp only at hhi ⊢
    obtain ⟨_, hvpd_ge, hvpl_ge⟩ := hlast_ge (lt_of_le_of_lt hlo hhi)
    have hge := hp.own_ge_of_ge_vp vp hlo hhi
    simp only [Function.update_apply]
    split_ifs <;> omega

private theorem PrefixFixed.commitDemoteBuild {st : PagePairState} {k : ℕ} (hp : PrefixFixed st k) :
    PrefixFixed (st.commitDemoteBuildState true)
      (if k = st.fullPages true then (st.commitDemoteBuildState true).fullPages true else k) := by
  have hk_le := hp.k_le
  have hfp_d : (st.commitDemoteBuildState true).fullPages true = st.fullPages true - 1 := by
    simp [commitDemoteBuildState]
  have hsub {x} (h : x < (st.commitDemoteBuildState true).fullPages true) :
      x < st.fullPages true := lt_of_lt_of_le (hfp_d ▸ h) (Nat.sub_le _ _)
  have h0 : (st.commitDemoteBuildState true).fullPages false = 0 ∧
      (st.commitDemoteBuildState true).tailCount false = 0 := by
    simp [commitDemoteBuildState, hp.fp_false, hp.tc_false]
  by_cases hk : k = st.fullPages true
  · simp only [hk, ↓reduceIte]
    exact ⟨hp.pageSize_pos, h0.1, h0.2, trivial, le_rfl,
      fun _ h => hp.fixed_lt _ (hk ▸ hsub h), fun _ h1 h2 => (Nat.not_lt_of_ge h1 h2).elim,
      fun _ h1 h2 => (Nat.not_lt_of_ge h1 h2).elim, fun _ h1 h2 => (Nat.not_lt_of_ge h1 h2).elim⟩
  · simp only [hk, ↓reduceIte]
    exact ⟨hp.pageSize_pos, h0.1, h0.2, trivial,
      hfp_d.symm ▸ Nat.le_sub_one_of_lt (lt_of_le_of_ne hk_le hk), hp.fixed_lt,
      fun _ h1 h2 => hp.ge_of_ge _ h1 (hsub h2), fun _ h1 h2 => hp.own_ge_of_ge _ h1 (hsub h2),
      fun _ h1 h2 => hp.own_ge_of_ge_vp _ h1 (hsub h2)⟩

private theorem PrefixFixed.tick {st : PagePairState} {k : ℕ} (hp : PrefixFixed st k) :
    PrefixFixed st.tick.1 (if k = st.fullPages true then st.tick.1.fullPages true else k) := by
  obtain ⟨_, hms_fp, _, _, _, _⟩ := maybeStartJob_meta st.tickOne.1
  have hiff : ∀ (st₁ : PagePairState), st₁.fullPages = st.fullPages → PrefixFixed st₁ k →
      PrefixFixed st₁ (if k = st.fullPages true then st₁.fullPages true else k) := fun _ hfp h => by
    rw [hfp]
    split_ifs <;> subst_vars <;> exact h
  unfold PagePairState.tick
  rw [hms_fp]
  refine PrefixFixed.maybeStartJob ?_
  unfold tickOne
  match hj : st.job with
  | .idle => exact hiff st rfl hp
  | .promote false _ | .demoteSwap false _ | .demoteBuild false _ =>
    exact (hj ▸ hp.job_true).elim
  | .promote true cur =>
    dsimp only
    by_cases hcur : cur < st.pageSize
    · rw [ite_eq_left hcur]
      obtain ⟨hps, hfp, htc, _, hpo, hos, hov, _⟩ :=
        swapTailSlots_meta_eq st (st.tailPhys true cur) (st.totalPages * st.pageSize + cur)
      exact hiff _ hfp (hp.of_same hps hfp (htc.symm ▸ hp.tc_false) trivial hpo hos hov)
    · rw [ite_eq_right hcur]
      exact hp.commitPromote
  | .demoteSwap true cur =>
    dsimp only
    by_cases hcur : cur < st.pageSize
    · rw [ite_eq_left hcur]
      exact hiff _ rfl (hp.of_same rfl rfl hp.tc_false trivial rfl rfl rfl)
    · rw [ite_eq_right hcur]
      exact hiff _ rfl hp.commitDemoteSwap
  | .demoteBuild true cur =>
    dsimp only
    by_cases hcur : cur < st.pageSize
    · rw [ite_eq_left hcur]
      exact hiff _ rfl (hp.of_same rfl rfl hp.tc_false trivial rfl rfl rfl)
    · rw [ite_eq_right hcur]
      exact hp.commitDemoteBuild

private theorem PrefixFixed.iterTicks : ∀ (n : ℕ) {st : PagePairState} {k : ℕ},
    PrefixFixed st k →
    PrefixFixed (iterSwaps PagePairState.tick n st).1
      (if k = st.fullPages true then (iterSwaps PagePairState.tick n st).1.fullPages true
       else min k ((iterSwaps PagePairState.tick n st).1.fullPages true))
  | 0, st, k, hp => by
    dsimp only [iterSwaps]
    split_ifs with hk
    · exact hk ▸ hp
    · rw [Nat.min_eq_left hp.k_le]
      exact hp
  | n + 1, st, k, hp => by
    dsimp only [iterSwaps]
    have hp1 := hp.tick
    by_cases hk : k = st.fullPages true
    · rw [ite_eq_left hk] at hp1 ⊢
      have hr := PrefixFixed.iterTicks n hp1
      rwa [ite_eq_left rfl] at hr
    · rw [ite_eq_right hk] at hp1 ⊢
      have hr := PrefixFixed.iterTicks n hp1
      by_cases hk1 : k = st.tick.1.fullPages true
      · rw [ite_eq_left hk1] at hr
        refine ⟨hr.pageSize_pos, hr.fp_false, hr.tc_false, hr.job_true, min_le_right _ _,
          fun vp hvp => hr.fixed_lt vp (lt_of_lt_of_le hvp (min_le_right _ _)),
          fun vp hlo hhi => by
            rw [(hr.fixed_lt vp hhi).1]
            exact hlo,
          fun P hlo hhi => by
            obtain ⟨_, _, hov⟩ := hr.fixed_lt P hhi
            rw [hov]
            exact hlo,
          fun vp hlo hhi => by
            obtain ⟨hpo, _, hov⟩ := hr.fixed_lt vp hhi
            rw [hpo, hov]
            exact hlo⟩
      · rwa [ite_eq_right hk1] at hr

private theorem PrefixFixed.iterTicks_summary {st : PagePairState} {k : ℕ} (n : ℕ)
    (hp : PrefixFixed st (min k (st.fullPages true))) :
    let st' := (iterSwaps PagePairState.tick n st).1
    st'.fullPages false = 0 ∧ st'.tailCount false = 0 ∧
    ∀ vp < min k (st'.fullPages true), st'.pageOf true vp = vp := by
  have hp' := PrefixFixed.iterTicks n hp
  refine ⟨hp'.fp_false, hp'.tc_false, fun vp hvp => (hp'.fixed_lt vp ?_).1⟩
  split_ifs with h
  · exact lt_of_lt_of_le hvp (min_le_right _ _)
  · have hlt : k < st.fullPages true := by omega
    rwa [Nat.min_eq_left hlt.le]

/-- Once side `false` is empty, a single `tick` keeps side `false` empty and preserves any
identity-mapped full-page prefix `[0, min k (fullPages true))` on side `true`. -/
theorem tick_prefix_fixed {st : PagePairState} {k : ℕ} (hv : st.Valid) (hj : st.JobValid)
    (hf0 : st.fullPages false = 0) (ht0 : st.tailCount false = 0)
    (hpref : ∀ vp < min k (st.fullPages true), st.pageOf true vp = vp) :
    let st' := st.tick.1
    st'.fullPages false = 0 ∧ st'.tailCount false = 0 ∧
    ∀ vp < min k (st'.fullPages true), st'.pageOf true vp = vp :=
  (PrefixFixed.of_valid hv hj hf0 ht0 (min_le_right _ _) hpref).iterTicks_summary 1

/-- Once side `false` is empty, `stepAppend true` keeps side `false` empty and preserves any
identity-mapped full-page prefix `[0, min k (fullPages true))` on side `true`. -/
theorem stepAppend_prefix_fixed {st : PagePairState} {k : ℕ} (hv : st.Valid) (hj : st.JobValid)
    (hf0 : st.fullPages false = 0) (ht0 : st.tailCount false = 0)
    (hpref : ∀ vp < min k (st.fullPages true), st.pageOf true vp = vp) :
    let st' := (st.stepAppend true).1
    st'.fullPages false = 0 ∧ st'.tailCount false = 0 ∧
    ∀ vp < min k (st'.fullPages true), st'.pageOf true vp = vp := by
  have hp0 := PrefixFixed.of_valid hv hj hf0 ht0 (min_le_right k (st.fullPages true)) hpref
  have hpa : PrefixFixed (st.rawAppend true) (min k (st.fullPages true)) :=
    hp0.of_same rfl rfl (by simp [rawAppend, ht0]) hp0.job_true rfl rfl rfl
  obtain ⟨_, hms_fp, _, _, _, _⟩ := maybeStartJob_meta (st.rawAppend true)
  have hpms : PrefixFixed (st.rawAppend true).maybeStartJob
      (min k ((st.rawAppend true).maybeStartJob.fullPages true)) := by
    rw [hms_fp]
    exact hpa.maybeStartJob
  exact hpms.iterTicks_summary 16

/-- Once side `false` is empty, `stepPopBack true` keeps side `false` empty and preserves any
identity-mapped full-page prefix `[0, min k (fullPages true))` on side `true`. -/
theorem stepPopBack_prefix_fixed {st : PagePairState} {k : ℕ} (hv : st.Valid) (hj : st.JobValid)
    (hf0 : st.fullPages false = 0) (ht0 : st.tailCount false = 0)
    (hpref : ∀ vp < min k (st.fullPages true), st.pageOf true vp = vp) :
    let st' := (st.stepPopBack true).1
    st'.fullPages false = 0 ∧ st'.tailCount false = 0 ∧
    ∀ vp < min k (st'.fullPages true), st'.pageOf true vp = vp := by
  have hp0 := PrefixFixed.of_valid hv hj hf0 ht0 (min_le_right k (st.fullPages true)) hpref
  obtain ⟨hps, hfp, htc, _, hpo, hos, hov, hj'⟩ :=
    swapTailSlots_meta_eq st (st.tailPhys true (st.tailCount true - 1)) (st.totalItems - 1)
  have htc_f : (st.rawPopBack true).1.tailCount false = 0 := by
    dsimp only [rawPopBack]
    rw [Function.update_of_ne (by decide), htc]
    exact ht0
  have hpp : PrefixFixed (st.rawPopBack true).1 (min k (st.fullPages true)) :=
    hp0.of_same hps hfp htc_f (hj'.symm ▸ hp0.job_true) hpo hos hov
  obtain ⟨_, hms_fp, _, _, _, _⟩ := maybeStartJob_meta (st.rawPopBack true).1
  have hpms : PrefixFixed (st.rawPopBack true).1.maybeStartJob
      (min k ((st.rawPopBack true).1.maybeStartJob.fullPages true)) := by
    rw [hms_fp, show (st.rawPopBack true).1.fullPages = st.fullPages from hfp]
    exact hpp.maybeStartJob
  exact hpms.iterTicks_summary 16

/-- Background-job potential `16 * st.phi + (if st.job = .idle then 2 * B + 2 else st.remTicks)`,
measuring remaining background rebalance work. -/
@[expose] def jobPot (st : PagePairState) : ℕ :=
  16 * st.phi + if st.job = .idle then 2 * st.pageSize + 2 else st.remTicks

/-- `maybeStartJob` never increases `jobPot`. -/
theorem maybeStartJob_jobPot_le (st : PagePairState) :
    st.maybeStartJob.jobPot ≤ st.jobPot := by
  unfold maybeStartJob
  cases hj : st.job with
  | promote _ _ | demoteSwap _ _ | demoteBuild _ _ => exact le_rfl
  | idle =>
    dsimp only
    have hside : ∀ (s : Bool) (j : PageJob), st.startSideJob s = some j →
        ({ st with job := j } : PagePairState).jobPot ≤ st.jobPot := by
      intro s j hs
      unfold startSideJob at hs
      unfold jobPot remTicks phi
      rw [hj]
      split_ifs at hs <;> simp only [Option.some.injEq] at hs <;> subst hs <;> simp <;> omega
    split
    · rename_i j h0
      exact hside false j h0
    · split
      · rename_i j h1
        exact hside true j h1
      · exact le_rfl

private theorem tickOne_noncommit_pot {st s' : PagePairState} {K : ℕ}
    (hj : st.job ≠ .idle) (hps : s'.pageSize = st.pageSize)
    (hfp : s'.fullPages = st.fullPages) (htc : s'.tailCount = st.tailCount)
    (hj' : s'.job ≠ .idle) (hrem : s'.remTicks + 1 ≤ st.remTicks) :
    s'.pageSize = st.pageSize ∧
      (s'.fullPages true ≤ st.fullPages true ∧ s'.maybeStartJob.jobPot + 1 ≤ st.jobPot ∨
        s'.fullPages true = st.fullPages true + 1 ∧
          s'.maybeStartJob.jobPot + (14 * st.pageSize + 1 - 2 * K) ≤ st.jobPot) := by
  have h1 : s'.jobPot + 1 ≤ st.jobPot := by
    unfold jobPot phi
    rw [hps, hfp, htc, ite_eq_right hj', ite_eq_right hj]
    omega
  exact ⟨hps, Or.inl ⟨hfp ▸ le_rfl,
    Nat.le_trans (Nat.add_le_add_right (maybeStartJob_jobPot_le s') 1) h1⟩⟩

private theorem commitPromote_pot_drop {st : PagePairState} {s : Bool} {K : ℕ}
    (hsb : st.ActiveSideBound K) (hK : K ≤ 7 * st.pageSize)
    (hjob : st.job = .promote s st.pageSize) :
    (st.commitPromoteState s).fullPages s = st.fullPages s + 1 ∧
    (∀ s' ≠ s, (st.commitPromoteState s).fullPages s' = st.fullPages s') ∧
    (st.commitPromoteState s).maybeStartJob.jobPot + (14 * st.pageSize + 1 - 2 * K) ≤
      st.jobPot := by
  unfold ActiveSideBound at hsb
  rw [hjob] at hsb
  simp only [remTicks, hjob] at hsb
  refine ⟨by simp [commitPromoteState], fun s' hs' => by simp [commitPromoteState, hs'],
    Nat.le_trans (Nat.add_le_add_right (maybeStartJob_jobPot_le _) _) ?_⟩
  have hphi := phi_eq_add_other (st := st) (st' := st.commitPromoteState s) (s := s) rfl
    (fun s' hs' => by simp [commitPromoteState, hs'])
    (fun s' hs' => by simp [commitPromoteState, hs'])
  dsimp only [commitPromoteState] at hphi ⊢
  unfold dev at hphi
  unfold jobPot remTicks
  rw [hjob]
  simp only [Function.update_self, Nat.succ_pos, ↓reduceIte, reduceCtorEq] at hphi ⊢
  split_ifs at hphi <;> omega

private theorem commitDemoteBuild_pot_drop {st : PagePairState} {s : Bool} {K : ℕ}
    (hjv : st.JobValid) (hsb : st.ActiveSideBound K) (hK : K ≤ 7 * st.pageSize)
    (hjob : st.job = .demoteBuild s st.pageSize) :
    (st.commitDemoteBuildState s).fullPages true ≤ st.fullPages true ∧
    (st.commitDemoteBuildState s).maybeStartJob.jobPot + 1 ≤ st.jobPot := by
  unfold JobValid at hjv
  unfold ActiveSideBound at hsb
  rw [hjob] at hjv hsb
  simp only [remTicks, hjob] at hsb
  have hq_pos : 0 < st.fullPages s := hjv.2.1
  refine ⟨by cases s <;> simp [commitDemoteBuildState],
    Nat.le_trans (Nat.add_le_add_right (maybeStartJob_jobPot_le _) 1) ?_⟩
  have hphi := phi_eq_add_other (st := st) (st' := st.commitDemoteBuildState s) (s := s) rfl
    (fun s' hs' => by simp [commitDemoteBuildState, hs'])
    (fun s' hs' => by simp [commitDemoteBuildState, hs'])
  dsimp only [commitDemoteBuildState] at hphi ⊢
  unfold dev at hphi
  unfold jobPot remTicks
  rw [hjob]
  simp only [Function.update_self, hq_pos, ↓reduceIte, reduceCtorEq] at hphi ⊢
  split_ifs at hphi <;> omega

/-- Each `tick` on an active job (`st.job ≠ .idle`) with valid job metadata and active-side drift
bound `K ≤ 7 * st.pageSize` either decreases `jobPot` by at least `1` without adding a full page on
side `true`, or commits a side-`true` promotion increasing `fullPages true` by `1` while dropping
`jobPot` by at least `14 * st.pageSize + 1 - 2 * K`. -/
theorem tick_job_progress {st : PagePairState} {K : ℕ}
    (hjv : st.JobValid) (hsb : st.ActiveSideBound K)
    (hK : K ≤ 7 * st.pageSize) (hj : st.job ≠ .idle) :
    let st' := st.tick.1
    st'.pageSize = st.pageSize ∧
    (st'.fullPages true ≤ st.fullPages true ∧ st'.jobPot + 1 ≤ st.jobPot ∨
     st'.fullPages true = st.fullPages true + 1 ∧
       st'.jobPot + (14 * st.pageSize + 1 - 2 * K) ≤ st.jobPot) := by
  intro st'
  obtain ⟨hms_ps, hms_fp, _, _, _, _⟩ := maybeStartJob_meta st.tickOne.1
  rw [show st' = st.tickOne.1.maybeStartJob from rfl, hms_ps, hms_fp]
  have hjv' := hjv
  unfold JobValid at hjv'
  unfold tickOne
  cases hjob : st.job with
  | idle => exact absurd hjob hj
  | promote s cur =>
    rw [hjob] at hjv'
    dsimp only
    by_cases hcur : cur < st.pageSize
    · rw [ite_eq_left hcur]
      obtain ⟨hps1, hfp1, htc1, _, _, _, _, _⟩ :=
        swapTailSlots_meta_eq st (st.tailPhys s cur) (st.totalPages * st.pageSize + cur)
      refine tickOne_noncommit_pot hj hps1 hfp1 htc1 (by rintro ⟨⟩) ?_
      simp only [remTicks, hjob, hps1]
      omega
    · rw [ite_eq_right hcur]
      have hcur_eq : cur = st.pageSize := Nat.le_antisymm hjv'.1 (Nat.not_lt.mp hcur)
      obtain ⟨hfp_s, hfp_o, hdrop⟩ := commitPromote_pot_drop hsb hK (hcur_eq ▸ hjob)
      cases s
      · dsimp only
        exact ⟨rfl, Or.inl ⟨(hfp_o true (by decide)).le, by omega⟩⟩
      · exact ⟨rfl, Or.inr ⟨hfp_s, hdrop⟩⟩
  | demoteSwap s cur =>
    rw [hjob] at hjv'
    dsimp only at hjv' ⊢
    by_cases hcur : cur < st.pageSize
    · rw [ite_eq_left hcur]
      refine tickOne_noncommit_pot hj rfl rfl rfl (by rintro ⟨⟩) ?_
      simp only [remTicks, hjob]
      omega
    · rw [ite_eq_right hcur]
      have hcur_eq : cur = st.pageSize := Nat.le_antisymm hjv'.1 (Nat.not_lt.mp hcur)
      refine tickOne_noncommit_pot hj rfl rfl rfl (by simp [commitDemoteSwapState]) ?_
      simp only [remTicks, commitDemoteSwapState, swapPhysPages, hjob]
      omega
  | demoteBuild s cur =>
    rw [hjob] at hjv'
    dsimp only
    by_cases hcur : cur < st.pageSize
    · rw [ite_eq_left hcur]
      refine tickOne_noncommit_pot hj rfl rfl rfl (by rintro ⟨⟩) ?_
      simp only [remTicks, hjob]
      omega
    · rw [ite_eq_right hcur]
      have hcur_eq : cur = st.pageSize := Nat.le_antisymm hjv'.1 (Nat.not_lt.mp hcur)
      exact ⟨rfl, Or.inl (commitDemoteBuild_pot_drop hjv hsb hK (hcur_eq ▸ hjob))⟩

end PagePairState

/-- Splitting `a + b` iterations of `iterSwaps` composes the resulting states sequentially. -/
theorem iterSwaps_add_fst {σ : Type*} (step : σ → σ × List PhysSwap) :
    ∀ (a b : ℕ) (s : σ),
      (iterSwaps step (a + b) s).1 = (iterSwaps step b (iterSwaps step a s).1).1
  | 0, b, s => by
    rw [Nat.zero_add]
    rfl
  | a + 1, b, s => by
    rw [Nat.succ_add]
    exact iterSwaps_add_fst step a b (step s).1

end Cslib.DataStructure.WordRAM.Resizable
