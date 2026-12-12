/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeBlockPoolState

/-!
# Shared Specification Frames and Retagging Lemmas for `BlockPoolState` Steps

All definitions and theorems in this module are **original**. They define the named specification
structures shared across the single-tick rebalancing proofs of `BlockPoolState` (`StepPreserves`,
`PureStepPreserves`) and factor the single-block retagging and circular-ring shift lemmas reused by
both `ActStep` and `MaybeStart`.

## Main definitions

* `BlockPoolState.PureStepPreserves`: zero-swap transition specification preserving `CoreValid`,
  `nSide`, `bktCount`, and every live `toPhys` coordinate.
* `BlockPoolState.StepPreserves`: single-tick transition specification preserving `CoreValid`,
  `nSide`, `bktCount`, swap bounds `< nSide`, and every live lookup across `applySwaps osw.toList`.

## Main results

* `BlockPoolState.PureStepPreserves.refl`, `BlockPoolState.PureStepPreserves.toStepPreserves`,
  `BlockPoolState.StepPreserves.refl`: identity and zero-swap lifting constructors.
* `BlockPoolState.circOffset_add_shift`: circular-window offset invariance under a base shift.
* `BlockPoolState.retag_dom_remove`, `BlockPoolState.retag_dom_add`: predicate-domain updates when
  a single physical block changes tag.
* `BlockPoolState.CoreValid.blkTag_lt_top_of_retag`,
  `BlockPoolState.CoreValid.bkt_bounds_of_single_bkt`,
  `BlockPoolState.CoreValid.retag_preserves_unres`,
  `BlockPoolState.CoreValid.retag_preserves_slab`,
  `BlockPoolState.CoreValid.retag_preserves_topSwap`: single-block retagging preservation lemmas
  for `CoreValid` sub-invariants.

## Implementation notes

Packaging single-tick transition guarantees as `Prop`-valued `structure`s (`PureStepPreserves` and
`StepPreserves`) eliminates `let`-bindings from theorem statements and replaces positional
conjunction projection chains with named field access across downstream callers. Single-file
retagging helpers used by only one step module stay `private` in that module rather than widening
this interface.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, and W. Kuszmaul, *Modern Hashing Made Simple*,
  Sections 4–6][BenderFarachColtonKuszmaulKuszmaul2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

open Cslib.DataStructure
open Cslib.DataStructure.WordRAM.Resizable

namespace BlockPoolState

/-- Zero-swap state transition specification from `bp` to `bp'`: `bp'` preserves `CoreValid`,
`nSide`, `bktCount`, and every live logical-to-physical coordinate `toPhys`. -/
structure PureStepPreserves (bp bp' : BlockPoolState) : Prop where
  /-- Structural validity invariant is preserved. -/
  coreValid : bp'.CoreValid
  /-- Total live slot count `nSide` is preserved. -/
  nSide : bp'.nSide = bp.nSide
  /-- Per-bucket item counts are preserved. -/
  bktCount : ∀ b', bp'.bktCount b' = bp.bktCount b'
  /-- Every live logical-to-physical coordinate is preserved verbatim. -/
  toPhys : ∀ b' < bp.M, ∀ loc' < bp.bktCount b', bp'.toPhys b' loc' = bp.toPhys b' loc'

/-- Single-tick state transition specification from `bp` to `(bp', osw)`: `bp'` preserves
`CoreValid`, `nSide`, and `bktCount`, any emitted physical swap touches only live slots
`< bp.nSide`, and every live logical-coordinate lookup is preserved across
`applySwaps osw.toList`. -/
structure StepPreserves.{u} (bp bp' : BlockPoolState) (osw : Option PhysSwap) : Prop where
  /-- Structural validity invariant is preserved. -/
  coreValid : bp'.CoreValid
  /-- Total live slot count `nSide` is preserved. -/
  nSide : bp'.nSide = bp.nSide
  /-- Per-bucket item counts are preserved. -/
  bktCount : ∀ b', bp'.bktCount b' = bp.bktCount b'
  /-- Any emitted swap touches only live slots `< bp.nSide`. -/
  swap_lt : ∀ sw, osw = some sw → sw.p₁ < bp.nSide ∧ sw.p₂ < bp.nSide
  /-- Live logical lookups are preserved across `applySwaps osw.toList`. -/
  toPhys_applySwaps : ∀ {α : Type u} (arr : ℕ → α) (b' loc' : ℕ),
    b' < bp.M → loc' < bp.bktCount b' →
    applySwaps osw.toList arr (bp'.toPhys b' loc') = arr (bp.toPhys b' loc')

section SpecConstructors

variable {bp bp' : BlockPoolState}

/-- A no-op transition trivially satisfies `PureStepPreserves`. -/
theorem PureStepPreserves.refl (hv : bp.CoreValid) : PureStepPreserves bp bp where
  coreValid := hv
  nSide := rfl
  bktCount _ := rfl
  toPhys _ _ _ _ := rfl

/-- Any zero-swap `PureStepPreserves` transition lifts to `StepPreserves` with `osw = none`. -/
theorem PureStepPreserves.toStepPreserves.{u} (h : PureStepPreserves bp bp') :
    StepPreserves.{u} bp bp' none where
  coreValid := h.coreValid
  nSide := h.nSide
  bktCount := h.bktCount
  swap_lt _ hsome := by simp at hsome
  toPhys_applySwaps arr b' loc' hb' hloc' := congrArg arr (h.toPhys b' hb' loc' hloc')

/-- A no-op transition with `osw = none` trivially satisfies `StepPreserves`. -/
theorem StepPreserves.refl.{u} (hv : bp.CoreValid) : StepPreserves.{u} bp bp none :=
  (PureStepPreserves.refl hv).toStepPreserves

end SpecConstructors

/-- Shifting the circular-window base `hd` by `shift` replaces offset `k` with `k'` whenever
`hd + shift + k' ≡ hd + k (mod M)`. -/
theorem circOffset_add_shift {M hd shift rk k k' : ℕ}
    (hrk : rk < M) (hk' : k' < M) (hmod : (hd + shift + k') % M = (hd + k) % M)
    (heq : circOffset M hd rk = k) :
    circOffset M ((hd + shift) % M) rk = k' := by
  have hrew : ((hd + shift) % M + k') % M = rk := by
    rw [Nat.mod_add_mod, hmod, ← heq, add_circOffset_mod hrk]
  exact hrew ▸ circOffset_add_mod hk'

section Retagging

variable {bp bp' : BlockPoolState}

/-- Removing `P₀` from the domain `{P | bnd P ∧ pred (blkTag P)}` when only `P₀` changes tag and
`¬pred (bp'.blkTag P₀)`. -/
theorem retag_dom_remove {P₀ : ℕ} {bnd : BlockPoolState → ℕ → Prop} {pred : ℕ → Prop}
    (hbnd : ∀ P, bnd bp' P ↔ bnd bp P) (hnot : ¬pred (bp'.blkTag P₀))
    (htag_ne : ∀ P ≠ P₀, bp'.blkTag P = bp.blkTag P) (P : ℕ) :
    (bnd bp' P ∧ pred (bp'.blkTag P)) ↔ (bnd bp P ∧ pred (bp.blkTag P) ∧ P ≠ P₀) := by
  by_cases hPe : P = P₀
  · subst hPe
    exact ⟨fun ⟨_, hp⟩ => absurd hp hnot, fun ⟨_, _, hne⟩ => absurd rfl hne⟩
  · rw [hbnd P, htag_ne P hPe]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2, hPe⟩, fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩⟩

/-- Adding `P₀` to the domain `{P | bnd P ∧ pred (blkTag P)}` when only `P₀` changes tag and
`P₀` satisfies both `bnd` and `pred` in `bp'`. -/
theorem retag_dom_add {P₀ : ℕ} {bnd : BlockPoolState → ℕ → Prop} {pred : ℕ → Prop}
    (hbnd : ∀ P, bnd bp' P ↔ bnd bp P) (hP₀ : bnd bp' P₀ ∧ pred (bp'.blkTag P₀))
    (htag_ne : ∀ P ≠ P₀, bp'.blkTag P = bp.blkTag P) (P : ℕ) :
    (bnd bp' P ∧ pred (bp'.blkTag P)) ↔ ((bnd bp P ∧ pred (bp.blkTag P)) ∨ P = P₀) := by
  by_cases hPe : P = P₀
  · subst hPe
    exact ⟨fun _ => Or.inr rfl, fun _ => hP₀⟩
  · simp only [hbnd P, htag_ne P hPe, hPe, or_false]

/-- Retagging a single full block `P₀ < bp.bFull` to a valid tag `< 3` preserves both `blkTag_lt`
and `blkTag_top`. -/
theorem CoreValid.blkTag_lt_top_of_retag (hv : bp.CoreValid) (bp' : BlockPoolState) {P₀ : ℕ}
    (hP₀_lt : P₀ < bp.bFull) (htP₀ : bp'.blkTag P₀ < 3)
    (htag_ne : ∀ P ≠ P₀, bp'.blkTag P = bp.blkTag P) (hBf : bp'.bFull = bp.bFull := by rfl) :
    (∀ P < bp'.bFull, bp'.blkTag P < 3) ∧ bp'.blkTag bp'.bFull = 0 := by
  refine ⟨fun P hP => ?_, ?_⟩
  · rw [hBf] at hP
    by_cases hPe : P = P₀
    · exact hPe ▸ htP₀
    · rw [htag_ne P hPe]
      exact hv.blkTag_lt P hP
  · rw [hBf, htag_ne bp.bFull (ne_of_lt hP₀_lt).symm]
    exact hv.blkTag_top

/-- Updating per-bucket metadata at a single bucket `b` preserves `bkt_bounds` for every bucket
`b' < bp'.M`. -/
theorem CoreValid.bkt_bounds_of_single_bkt (hv : bp.CoreValid) (bp' : BlockPoolState) {b : ℕ}
    (hb_ok : bp'.q b ≤ bp'.maxSlabs ∧ bp'.r b < 6 * bp'.K ∧ bp'.head b < 6 * bp'.K ∧
      bp'.actCode b ≤ 2 * bp'.K ∧ bp'.actCur b ≤ bp'.r b)
    (hac_ne : ∀ b' ≠ b, bp'.actCode b' = bp.actCode b')
    (hM : bp'.M = bp.M := by rfl) (hK : bp'.K = bp.K := by rfl)
    (hms : bp'.maxSlabs = bp.maxSlabs := by rfl)
    (hq_ne : ∀ b' ≠ b, bp'.q b' = bp.q b' := by exact fun _ _ => rfl)
    (hr_ne : ∀ b' ≠ b, bp'.r b' = bp.r b' := by exact fun _ _ => rfl)
    (hhd_ne : ∀ b' ≠ b, bp'.head b' = bp.head b' := by exact fun _ _ => rfl) :
    ∀ b' < bp'.M, bp'.q b' ≤ bp'.maxSlabs ∧ bp'.r b' < 6 * bp'.K ∧ bp'.head b' < 6 * bp'.K ∧
      bp'.actCode b' ≤ 2 * bp'.K ∧ bp'.actCur b' ≤ bp'.r b' := by
  intro b' hb'
  by_cases he : b' = b
  · exact he ▸ hb_ok
  · rw [hM] at hb'
    rw [hq_ne b' he, hr_ne b' he, hhd_ne b' he, hac_ne b' he, actCur_of_eq hK (hac_ne b' he),
      hK, hms]
    exact hv.bkt_bounds b' hb'

/-- Retagging a single non-unreserved block `P₀` (`blkTag P₀ ≠ 0` before and after) preserves both
`unres_fwd` and `unres_bwd`. -/
theorem CoreValid.retag_preserves_unres (hv : bp.CoreValid) (bp' : BlockPoolState) {P₀ : ℕ}
    (hP₀_ne0 : bp.blkTag P₀ ≠ 0) (hP₀_ne0' : bp'.blkTag P₀ ≠ 0)
    (hBf : bp'.bFull = bp.bFull) (huL : bp'.unresLen = bp.unresLen)
    (huS : bp'.unresStack = bp.unresStack)
    (htag : ∀ P ≠ P₀, bp'.blkTag P = bp.blkTag P)
    (hm1 : ∀ P ≠ P₀, bp'.blkMeta1 P = bp.blkMeta1 P) :
    (∀ i < bp'.unresLen, bp'.unresStack i < bp'.bFull ∧
      bp'.blkTag (bp'.unresStack i) = 0 ∧ bp'.blkMeta1 (bp'.unresStack i) = i) ∧
    (∀ P < bp'.bFull, bp'.blkTag P = 0 →
      bp'.blkMeta1 P < bp'.unresLen ∧ bp'.unresStack (bp'.blkMeta1 P) = P) := by
  refine ⟨fun i hi => ?_, fun P hP ht0 => ?_⟩
  · rw [huL] at hi
    obtain ⟨hP_lt, ht0, hm1_i⟩ := hv.unres_fwd i hi
    have hne : bp.unresStack i ≠ P₀ := fun h => hP₀_ne0 (h ▸ ht0)
    rw [huS, hBf, htag _ hne, hm1 _ hne]
    exact ⟨hP_lt, ht0, hm1_i⟩
  · have hne : P ≠ P₀ := fun h => hP₀_ne0' (h ▸ ht0)
    rw [hBf] at hP
    rw [htag P hne] at ht0
    rw [huL, huS, hm1 P hne]
    exact hv.unres_bwd P hP ht0

/-- Retagging a single non-slab block `P₀` (`blkTag P₀ ≠ 1` before and after) preserves both
`slab_fwd` and `slab_bwd`. -/
theorem CoreValid.retag_preserves_slab (hv : bp.CoreValid) (bp' : BlockPoolState) {P₀ : ℕ}
    (hP₀_ne1 : bp.blkTag P₀ ≠ 1) (hP₀_ne1' : bp'.blkTag P₀ ≠ 1)
    (htag : ∀ P ≠ P₀, bp'.blkTag P = bp.blkTag P)
    (hm1 : ∀ P < bp.bFull, bp.blkTag P = 1 → bp'.blkMeta1 P = bp.blkMeta1 P)
    (hM : bp'.M = bp.M := by rfl) (hBf : bp'.bFull = bp.bFull := by rfl)
    (hq : bp'.q = bp.q := by rfl) (hsl : bp'.slabOf = bp.slabOf := by rfl)
    (hm2 : bp'.blkMeta2 = bp.blkMeta2 := by rfl) :
    (∀ b < bp'.M, ∀ vp < bp'.q b, bp'.slabOf b vp < bp'.bFull ∧
      bp'.blkTag (bp'.slabOf b vp) = 1 ∧ bp'.blkMeta1 (bp'.slabOf b vp) = b ∧
      bp'.blkMeta2 (bp'.slabOf b vp) = vp) ∧
    (∀ P < bp'.bFull, bp'.blkTag P = 1 → bp'.blkMeta1 P < bp'.M ∧
      bp'.blkMeta2 P < bp'.q (bp'.blkMeta1 P) ∧
      bp'.slabOf (bp'.blkMeta1 P) (bp'.blkMeta2 P) = P) := by
  refine ⟨fun b hb vp hvp => ?_, fun P hP ht1 => ?_⟩
  · rw [hM] at hb
    rw [hq] at hvp
    obtain ⟨hP_lt, ht1, hm1_b, hm2_vp⟩ := hv.slab_fwd b hb vp hvp
    have hne : bp.slabOf b vp ≠ P₀ := fun h => hP₀_ne1 (h ▸ ht1)
    rw [hsl, hBf, htag _ hne, hm1 _ hP_lt ht1, hm2]
    exact ⟨hP_lt, ht1, hm1_b, hm2_vp⟩
  · have hne : P ≠ P₀ := fun h => hP₀_ne1' (h ▸ ht1)
    rw [hBf] at hP
    rw [htag P hne] at ht1
    rw [hM, hq, hsl, hm1 P hP ht1, hm2]
    exact hv.slab_bwd P hP ht1

/-- Retagging a single block `P₀` with `bp.blkTag P₀ ≠ 0` preserves `topSwap_valid`, because an
active top swap always targets an unreserved block `blkTag topSwapDst = 0`. -/
theorem CoreValid.retag_preserves_topSwap (hv : bp.CoreValid) (bp' : BlockPoolState) {P₀ : ℕ}
    (hP₀_ne0 : bp.blkTag P₀ ≠ 0) (htag : ∀ P ≠ P₀, bp'.blkTag P = bp.blkTag P)
    (hK : bp'.K = bp.K := by rfl) (hBf : bp'.bFull = bp.bFull := by rfl)
    (htsa : bp'.topSwapAct = bp.topSwapAct := by rfl)
    (htss : bp'.topSwapSrc = bp.topSwapSrc := by rfl)
    (htsd : bp'.topSwapDst = bp.topSwapDst := by rfl)
    (htsc : bp'.topSwapCur = bp.topSwapCur := by rfl) :
    bp'.topSwapAct = 1 → bp'.topSwapCur < bp'.K ∧ bp'.topSwapSrc < bp'.bFull ∧
      bp'.topSwapDst < bp'.bFull ∧ bp'.blkTag bp'.topSwapDst = 0 ∧
      bp'.topSwapSrc ≠ bp'.topSwapDst := by
  intro ha
  rw [htsa] at ha
  obtain ⟨hcur, hsrc, hdst, hdst0, hne_sd⟩ := hv.topSwap_valid ha
  have hne : bp.topSwapDst ≠ P₀ := fun h => hP₀_ne0 (h ▸ hdst0)
  rw [hK, hBf, htss, htsd, htsc, htag _ hne]
  exact ⟨hcur, hsrc, hdst, hdst0, hne_sd⟩

end Retagging

end BlockPoolState

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp
