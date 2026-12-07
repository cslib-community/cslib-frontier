/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinct.Migration.Exec
public import CslibFrontier.DataStructure.WordRAM.Resizable.Randomized.ObliviousSequence
public import Mathlib.Data.Nat.Dist
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.SupportTsum
import Mathlib.Tactic.Ring

/-!
# Single-Tape `1 · OPT` Capacity Migration and Trajectory-Relative Dispatcher

This module formalizes single-tape capacity migration and trajectory-relative operational dispatch
for the resizable succinct dynamic dictionary on the word-granular **Resizable Word RAM**
(`Cslib.WordRAM.Resizable`), combining the in-epoch dispatcher `inEpochOpCode` (`Dispatch`) with the
single-tape `1 · OPT` streaming rebuild `migrateActiveCode`, empty-to-active initializer
`initFirstEpochCode`, and singleton collapse `deleteLastOneCode` (`Migration.Exec`) into the unified
parameter-free operational dispatcher `resizableOpCode : RCode .exact rResize`
(`¬resizableOpCode.ReadsWidth`).

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct.resizableOpCode`: unified parameter-free
  `RCode .exact rResize` dispatcher across `query`, `insert`, and `delete` at all capacities.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct.EpochAnchorInv`, `EpochState`,
  `ReachedEpochsFit`: deterministic epoch-capacity trajectory `(dict, cap, initCount)` and
  trajectory-relative peak-frontier admissibility predicate.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct.stepExactPeakWords`,
  `resizablePotential`, `resizableBaseCharge`, `resizableCharge`: exact stepwise peak word bound,
  combined hysteresis + migration potential, and parameter-free $O(1)$ expected amortized charge.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct.LatentSeed`, `EpochRep`,
  `EpochSeqInv`: latent quotient-hash seed bundle and uniform-marginal sequence invariant.

## Main results

* `not_readsWidth_resizableOpCode`: `resizableOpCode` does not inspect the ambient word width `w`.
* `stepExactPeakWords_inEpoch_le_succinctWords`, `stepExactPeakWords_le_succinctWords`,
  `w_mul_stepExactPeakWords_le_bits`: strict `1 · OPT` peak hardware-frontier bounds (`1355, 441`
  in-epoch and `2699, 888` across capacity-doubling/halving migrations; never `2 · OPT`).
* `resizableOpCode_step_pointwise`: per-state `ExecRCodeDist` step specification with pointwise
  potential-amortized cost bound and uniform-seed preservation/resampling.
* `resizableOpCode_step_expected_amortized`, `resizableOpCode_steps_expected_amortized`:
  single-step and multi-step trajectory-relative expected amortized $O(1)$ execution bounds under
  `ReachedEpochsFit`.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, and W. Kuszmaul, *Modern Hashing Made Simple*,
  Sections 3–4 and 6][BenderFarachColtonKuszmaulKuszmaul2024]
* [W. Kuszmaul, J. Liang, and R. Zhou, *Succinct Dynamic Rank/Select: Bypassing the Tree-Structure
  Bottleneck*, Section 5.1][KuszmaulLiangZhou2026]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.WordRAM.Resizable
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.WordRAM.Resizable
open Cslib.DataStructure.WordRAM.Resizable.Randomized
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.Dynamic
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctBucket
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.Succinct
open Cslib.DataStructure.HashFamily.WordRAM
open Cslib.Probability
open scoped BigOperators ENNReal

/-! ## Section 1: ABI Register Wrappers and `RCode.rename epochEmb` Bridge -/

/-- Caller-overwritable input mask on `Fin rResize`: `false` on persistent `mBase` (`0`), `true`
on all other registers `1 .. rResize - 1`. -/
@[expose]
def resizableInput (i : Fin rResize) : Bool :=
  decide (0 < i.val)

@[simp]
theorem resizableInput_mBase : resizableInput mBase = false := by
  simp [resizableInput, mBase]

/-- Standalone register encoding for `Dynamic.Op U` on `Fin rResize`. -/
@[expose]
noncomputable def resizableEncode {U : ℕ} : Dynamic.Op U → Fin rResize → ℕ
  | .query u, r => if r = mTag then 0 else if r = mArgU then u.val else 0
  | .insert u v, r =>
    if r = mTag then 1 else if r = mArgU then u.val else if r = mArgV then v else 0
  | .delete u, r => if r = mTag then 2 else if r = mArgU then u.val else 0

/-- Entry argument-agreement predicate on `Fin rResize` (`mTag`, `mArgU`, `mArgV`). -/
@[expose]
noncomputable def resizableArgMatch {U : ℕ} : Dynamic.Op U → (Fin rResize → ℕ) → Prop
  | .query u, regs => regs mTag = 0 ∧ regs mArgU = u.val
  | .insert u v, regs => regs mTag = 1 ∧ regs mArgU = u.val ∧ regs mArgV = v
  | .delete u, regs => regs mTag = 2 ∧ regs mArgU = u.val

/-- `resizableArgMatch` reads only `mTag`, `mArgU` and `mArgV`. -/
private theorem resizableArgMatch.congr {U : ℕ} {o : Dynamic.Op U} {regs regs' : Fin rResize → ℕ}
    (h : resizableArgMatch o regs) (ht : regs' mTag = regs mTag) (hu : regs' mArgU = regs mArgU)
    (hv : regs' mArgV = regs mArgV) : resizableArgMatch o regs' := by
  cases o <;> simp_all only [resizableArgMatch, and_self]

private theorem argMatch_comp_epochEmb {U : ℕ} (o : Dynamic.Op U) (regs : Fin rResize → ℕ)
    (h : resizableArgMatch o regs) : argMatch o (regs ∘ epochEmb) := by
  cases o <;> simpa [argMatch, resizableArgMatch] using h

/-- Output decoder on `Fin rResize`, delegating to `decode` along `epochEmb`. -/
@[expose]
noncomputable def resizableDecode {U : ℕ} (o : Dynamic.Op U) (regs : Fin rResize → ℕ) :
    Option o.Result :=
  decode o (regs ∘ epochEmb)

theorem resizableArgMatch_prepare {U : ℕ} (o : Dynamic.Op U) (regs : Fin rResize → ℕ) :
    resizableArgMatch o (fun i => if resizableInput i then resizableEncode o i else regs i) := by
  cases o <;> simp [resizableArgMatch, resizableEncode, resizableInput]

theorem fits_resizableEncode {U V w : ℕ} {s_abs : Dictionary.State U} {o : Dynamic.Op U}
    (hw2 : Fits w 2) (hU : Fits w U) (hV : V ≤ 2 ^ w)
    (hval : (Dynamic.spec U V U).valid s_abs o) :
    ∀ i, resizableInput i = true → Fits w (resizableEncode o i) := by
  intro i _
  cases o with
  | query u =>
    dsimp only [resizableEncode]
    split_ifs <;> [exact fits_zero w; exact u.isLt.trans hU; exact fits_zero w]
  | insert u v =>
    dsimp only [resizableEncode]
    split_ifs <;> [exact hw2.of_le (by decide); exact u.isLt.trans hU;
      exact lt_of_lt_of_le hval.2 hV; exact fits_zero w]
  | delete u =>
    dsimp only [resizableEncode]
    split_ifs <;> [exact hw2; exact u.isLt.trans hU; exact fits_zero w]

/-- Lift `inEpochOpCode_active_demonicExec` from `Fin rEpoch` to `Fin rResize` along `epochEmb`. -/
private theorem inEpochOpCode_rename_active_demonicExec {U V w N n n_init base : ℕ}
    {θ : QuotHashSeed U N} {s_abs : Dictionary.State U} (o : Dynamic.Op U) {x : RData rResize}
    (hx : x.Bounded w) (hn : 0 < n) (hev : EpochValid U n N)
    (hval : InEpochValid V N s_abs o)
    (hfr : x.frontier = base + compactedEpochWords U V w N n)
    (hsplit : CompactedSplitRep base (base + offCompItems U w N) U V w N n n_init θ s_abs
      ⟨x.mem, x.frontier⟩)
    (hbase : x.regs mBase = base) (harg : resizableArgMatch o x.regs)
    (hfit : Fits w (base + inEpochPeakWords V w N n s_abs o)) :
    ∃ (z : RData rResize) (steps : ℕ),
      RDemonicExec w (base + inEpochPeakWords V w N n s_abs o)
        (inEpochOpCode.rename epochEmb) x steps (· = z) ∧
      resizableDecode o z.regs = some ((Dynamic.spec U V U).stepFn s_abs o).2 ∧
      z.Bounded w ∧
      z.frontier = base + compactedEpochWords U V w N
        (Dictionary.dom ((Dynamic.spec U V U).stepFn s_abs o).1).card ∧
      CompactedSplitRep base (base + offCompItems U w N) U V w N
        (Dictionary.dom ((Dynamic.spec U V U).stepFn s_abs o).1).card n_init θ
        ((Dynamic.spec U V U).stepFn s_abs o).1 ⟨z.mem, z.frontier⟩ ∧
      z.regs mBase = base ∧
      (∀ addr < base, z.mem addr = x.mem addr) ∧
      steps + inEpochPotential U w N base z ≤
        inEpochPotential U w N base x + inEpochBaseCharge +
          (12 * inEpochFactor) *
            probeExcess N (qStage1 U N θ.1) (polyStage2 U N) θ.2
              (Dictionary.dom s_abs) (opKey o) := by
  obtain ⟨y, steps, hex, hdec, hyb, hyf, hsplit_y, hy_base, hbelow, hcost⟩ :=
    inEpochOpCode_active_demonicExec o (hx.comap epochEmb) hn hev hval hfr hsplit
      (by simpa [RData.comap] using hbase) (argMatch_comp_epochEmb o x.regs harg) hfit
  refine ⟨y.extend epochEmb x, steps, hex.rename_eq epochEmb_injective, ?_,
    hyb.extend epochEmb_injective hx, hyf, hsplit_y, ?_, hbelow, hcost⟩
  · dsimp only [resizableDecode]
    have hregs : (y.extend epochEmb x).regs ∘ epochEmb = y.regs :=
      congrArg RData.regs (RData.comap_extend epochEmb_injective y x)
    rwa [hregs]
  · rwa [← epochEmb_rBase, RData.extend_regs_apply epochEmb_injective]

/-! ## Section 2: Unified Parameter-Free Operational Dispatcher (`resizableOpCode`) -/

private noncomputable abbrev mNNew : Fin rResize := mReg 149
private noncomputable abbrev mTmpA : Fin rResize := mReg 156
private noncomputable abbrev mTmpB : Fin rResize := mReg 157

private noncomputable def resizableInsertActiveCode : RCode .exact rResize :=
  .seq (loadAtOffCode mBase mNNew mCur 5) <|
  .seq (loadAtOffCode mBase mTmpA mCur 0) <|
  .branch (.eq mCnt mNNew)
    (.branch (.lt mTmpA mNNew)
      (inEpochOpCode.rename epochEmb)
      (.seq migrateActiveCode (inEpochOpCode.rename epochEmb)))
    (inEpochOpCode.rename epochEmb)

private noncomputable def resizableDeleteGeTwoCode : RCode .exact rResize :=
  .seq (loadAtOffCode mBase mNNew mCur 5) <|
  .seq (.op (.exactBin .sub mTmpA mCnt mOne)) <|
  .seq (.op (.exactBin .sub mTmpB mNNew mOne)) <|
  .seq (.op (.const mCur 2)) <|
  .seq (.op (.exactBin .shiftRight mTmpB mTmpB mCur)) <|
  .branch (.lt mTmpB mTmpA)
    (inEpochOpCode.rename epochEmb)
    (.seq migrateActiveCode (inEpochOpCode.rename epochEmb))

/-- Unified parameter-free operational dispatcher (`RCode .exact rResize`) for `query`, `insert`,
and `delete` across empty, in-epoch, `0 → 1`, `1 → 0`, and capacity-doubling/halving states. -/
noncomputable def resizableOpCode : RCode .exact rResize :=
  .seq (loadAtOffCode mBase mCnt mCur 6) <|
  .seq (.op (.const mZero 0)) <|
  .seq (.op (.const mOne 1)) <|
  .branch (.eq mCnt mZero)
    (.branch (.eq mTag mZero)
      (.seq (.op (.const mOutTag 0)) (.op (.const mOutVal 0)))
      (.branch (.eq mTag mOne)
        initFirstEpochCode
        (.op (.copy mZero mZero))))
    (.branch (.eq mTag mZero)
      (inEpochOpCode.rename epochEmb)
      (.branch (.eq mTag mOne)
        resizableInsertActiveCode
        (.branch (.eq mCnt mOne)
          deleteLastOneCode
          resizableDeleteGeTwoCode)))

/-- `resizableOpCode` does not inspect the ambient word width `w` (`¬resizableOpCode.ReadsWidth`).
-/
theorem not_readsWidth_resizableOpCode : ¬resizableOpCode.ReadsWidth := by
  have hin : ¬(inEpochOpCode.rename epochEmb).ReadsWidth := by
    rw [RCode.readsWidth_rename]; exact not_readsWidth_inEpochOpCode
  simp [resizableOpCode, resizableInsertActiveCode, resizableDeleteGeTwoCode,
    RCode.ReadsWidth, Op.ReadsWidth, Op.exactBin,
    not_readsWidth_loadAtOffCode, not_readsWidth_initFirstEpochCode,
    not_readsWidth_deleteLastOneCode, not_readsWidth_migrateActiveCode, hin]

/-! ## Section 3: Epoch Trajectory, `1 · OPT` Peak Space, Potential, and Charges -/

/-- Epoch capacity and anchor-count invariant (`N = targetCap U n_init`):
`EpochValid U n N`, `N = targetCap U n_init`, `n = 0 ↔ n_init = 0`, and `n_init ≤ U`. -/
@[expose]
def EpochAnchorInv (U n N n_init : ℕ) : Prop :=
  EpochValid U n N ∧ N = targetCap U n_init ∧ (n = 0 ↔ n_init = 0) ∧ n_init ≤ U

/-- Deterministic post-step epoch capacity `N'` on `o : Dynamic.Op U`. -/
@[expose]
def nextEpochCap {U : ℕ} (N : ℕ) (s_abs : Dictionary.State U) (o : Dynamic.Op U) : ℕ :=
  let n := (Dictionary.dom s_abs).card
  match o with
  | .query _ => N
  | .insert _ _ =>
    if n = 0 then targetCap U 1
    else if n = N ∧ N < U then targetCap U n
    else N
  | .delete u =>
    if n = 0 then 0
    else if n = 1 then if (s_abs u).isSome then 0 else N
    else if 4 * (n - 1) < N then targetCap U n
    else N

/-- Deterministic post-step epoch anchor count `n_init'` on `o : Dynamic.Op U`. -/
@[expose]
def nextEpochInit {U : ℕ} (N n_init : ℕ) (s_abs : Dictionary.State U) (o : Dynamic.Op U) : ℕ :=
  let n := (Dictionary.dom s_abs).card
  match o with
  | .query _ => n_init
  | .insert _ _ =>
    if n = 0 then 1
    else if n = N ∧ N < U then n
    else n_init
  | .delete u =>
    if n = 0 then 0
    else if n = 1 then if (s_abs u).isSome then 0 else n_init
    else if 4 * (n - 1) < N then n
    else n_init

/-- Deterministic epoch-trajectory state `(dict, cap, initCount)`. -/
structure EpochState (U : ℕ) where
  /-- Current abstract dictionary `Fin U → Option ℕ`. -/
  dict : Dictionary.State U
  /-- Current epoch capacity (`0` when empty, `targetCap U initCount` when active). -/
  cap : ℕ
  /-- Live key count when the current epoch was initialized (`0` when empty). -/
  initCount : ℕ

/-- Initial empty `EpochState`. -/
@[expose]
def EpochState.empty (U : ℕ) : EpochState U where
  dict := Dictionary.empty U
  cap := 0
  initCount := 0

/-- Single-operation transition of `EpochState U`. -/
@[expose]
def EpochState.step {U : ℕ} (V : ℕ) (st : EpochState U) (o : Dynamic.Op U) : EpochState U where
  dict := ((Dynamic.spec U V U).stepFn st.dict o).1
  cap := nextEpochCap st.cap st.dict o
  initCount := nextEpochInit st.cap st.initCount st.dict o

/-- Epoch state reached after executing `ops : List (Dynamic.Op U)` from `st`. -/
@[expose]
def EpochState.run {U : ℕ} (V : ℕ) (st : EpochState U) : List (Dynamic.Op U) → EpochState U
  | [] => st
  | o :: os => EpochState.run V (st.step V o) os

@[simp]
theorem EpochState.run_nil {U : ℕ} (V : ℕ) (st : EpochState U) :
    EpochState.run V st [] = st := rfl

@[simp]
theorem EpochState.run_cons {U : ℕ} (V : ℕ) (st : EpochState U) (o : Dynamic.Op U)
    (os : List (Dynamic.Op U)) :
    EpochState.run V st (o :: os) = EpochState.run V (st.step V o) os := rfl

theorem EpochState.run_append {U : ℕ} (V : ℕ) (st : EpochState U)
    (xs ys : List (Dynamic.Op U)) :
    EpochState.run V st (xs ++ ys) = EpochState.run V (EpochState.run V st xs) ys := by
  induction xs generalizing st with
  | nil => rfl
  | cons o os ih => exact ih (st.step V o)

theorem EpochState.dict_run {U : ℕ} (V : ℕ) (st : EpochState U) (ops : List (Dynamic.Op U)) :
    (EpochState.run V st ops).dict = ((Dynamic.spec U V U).run st.dict ops).1 := by
  induction ops generalizing st with
  | nil => rfl
  | cons o os ih =>
    rw [EpochState.run_cons, ih]
    rfl

theorem epochAnchorInv_empty (U : ℕ) :
    EpochAnchorInv U (Dictionary.dom (EpochState.empty U).dict).card
      (EpochState.empty U).cap (EpochState.empty U).initCount := by
  simp [EpochAnchorInv, EpochValid, EpochState.empty, Dictionary.dom_empty, targetCap]

private theorem dict_eq_empty_of_card_zero {U : ℕ} {s_abs : Dictionary.State U}
    (h0 : (Dictionary.dom s_abs).card = 0) :
    s_abs = Dictionary.empty U := by
  funext u
  by_contra hne
  exact Finset.card_ne_zero_of_mem
    (Dictionary.mem_dom_iff_isSome.mpr (Option.ne_none_iff_isSome.mp hne)) h0

private theorem card_dom_insert_bounds {U : ℕ} (s_abs : Dictionary.State U) (u : Fin U) (v : ℕ) :
    (Dictionary.dom s_abs).card ≤ (Dictionary.dom (Function.update s_abs u (some v))).card ∧
    (Dictionary.dom (Function.update s_abs u (some v))).card ≤ (Dictionary.dom s_abs).card + 1 := by
  rw [Dictionary.dom_insert]
  exact ⟨Finset.card_le_card (Finset.subset_insert u _), Finset.card_insert_le u _⟩

private theorem card_dom_insert_eq_of_card_eq_U {U : ℕ} {s_abs : Dictionary.State U}
    (hU : (Dictionary.dom s_abs).card = U) (u : Fin U) (v : ℕ) :
    (Dictionary.dom (Function.update s_abs u (some v))).card = U := by
  have huniv : Dictionary.dom s_abs = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [hU])
  rw [Dictionary.dom_insert, huniv, Finset.insert_eq_of_mem (Finset.mem_univ u)]
  simp

private theorem card_dom_delete_bounds {U : ℕ} (s_abs : Dictionary.State U) (u : Fin U) :
    (Dictionary.dom s_abs).card - 1 ≤ (Dictionary.dom (Function.update s_abs u none)).card ∧
    (Dictionary.dom (Function.update s_abs u none)).card ≤ (Dictionary.dom s_abs).card := by
  by_cases hu : (s_abs u).isSome
  · rw [Dynamic.card_dom_delete_eq_of_isSome hu]
    exact ⟨le_rfl, Nat.sub_le _ _⟩
  · have hnone : s_abs u = none := Option.not_isSome_iff_eq_none.mp hu
    rw [Dynamic.card_dom_delete_eq_of_eq_none hnone]
    exact ⟨Nat.sub_le _ _, le_rfl⟩

private theorem card_dom_insert_of_card_zero {U : ℕ} {s_abs : Dictionary.State U}
    (h0 : (Dictionary.dom s_abs).card = 0) (u : Fin U) (v : ℕ) :
    (Dictionary.dom (Function.update s_abs u (some v))).card = 1 := by
  rw [dict_eq_empty_of_card_zero h0, Dictionary.dom_insert, Dictionary.dom_empty]; rfl

private theorem card_dom_step_dist_le_one {U : ℕ} (V : ℕ) (s_abs : Dictionary.State U)
    (o : Dynamic.Op U) :
    Nat.dist (Dictionary.dom s_abs).card
      (Dictionary.dom ((Dynamic.spec U V U).stepFn s_abs o).1).card ≤ 1 := by
  cases o with
  | query u => simp
  | insert u v =>
    have := card_dom_insert_bounds s_abs u v
    dsimp only [Dynamic.spec, StateTransitionSpec.stepFn, Dynamic.step]; unfold Nat.dist; omega
  | delete u =>
    have := card_dom_delete_bounds s_abs u
    dsimp only [Dynamic.spec, StateTransitionSpec.stepFn, Dynamic.step]; unfold Nat.dist; omega

/-- Epoch validity after an active insert that keeps the epoch capacity. -/
private theorem epochValid_insert_keep {U N : ℕ} {s_abs : Dictionary.State U} {u : Fin U}
    {v : ℕ} (hev : EpochValid U (Dictionary.dom s_abs).card N)
    (hmig : ¬((Dictionary.dom s_abs).card = N ∧ N < U)) :
    EpochValid U (Dictionary.dom (Function.update s_abs u (some v))).card N := by
  obtain ⟨hle, h4, hNU⟩ := epochValid_iff_capacity_bounds.mp hev
  obtain ⟨h₁, h₂⟩ := card_dom_insert_bounds s_abs u v
  refine epochValid_iff_capacity_bounds.mpr ⟨?_, by lia, hNU⟩
  rcases hle.lt_or_eq with hlt | heq
  · lia
  · have hNU' : N = U := by lia
    rw [card_dom_insert_eq_of_card_eq_U (heq.trans hNU'), hNU']

/-- Epoch validity at the new capacity after a capacity-doubling insert. -/
private theorem epochValid_insert_mig {U N : ℕ} {s_abs : Dictionary.State U} {u : Fin U}
    {v : ℕ} (hn0 : (Dictionary.dom s_abs).card ≠ 0)
    (hmig : (Dictionary.dom s_abs).card = N ∧ N < U) :
    EpochValid U (Dictionary.dom (Function.update s_abs u (some v))).card
      (targetCap U (Dictionary.dom s_abs).card) := by
  obtain ⟨h₁, h₂⟩ := card_dom_insert_bounds s_abs u v
  rw [epochValid_iff_capacity_bounds, targetCap_eq_min]
  exact ⟨by lia, by lia, min_le_right _ _⟩

/-- Epoch validity after a delete that keeps the epoch capacity. -/
private theorem epochValid_delete_keep {U N : ℕ} {s_abs : Dictionary.State U} {u : Fin U}
    (hev : EpochValid U (Dictionary.dom s_abs).card N)
    (hmig : ¬4 * ((Dictionary.dom s_abs).card - 1) < N) :
    EpochValid U (Dictionary.dom (Function.update s_abs u none)).card N := by
  obtain ⟨hle, _, hNU⟩ := epochValid_iff_capacity_bounds.mp hev
  obtain ⟨h₁, h₂⟩ := card_dom_delete_bounds s_abs u
  exact epochValid_iff_capacity_bounds.mpr ⟨h₂.trans hle, by lia, hNU⟩

/-- Epoch validity at the new capacity after a delete from at least two keys. -/
private theorem epochValid_delete_mig {U N : ℕ} {s_abs : Dictionary.State U} {u : Fin U}
    (hev : EpochValid U (Dictionary.dom s_abs).card N) (hn2 : 2 ≤ (Dictionary.dom s_abs).card) :
    EpochValid U (Dictionary.dom (Function.update s_abs u none)).card
      (targetCap U (Dictionary.dom s_abs).card) := by
  obtain ⟨hle, _, hNU⟩ := epochValid_iff_capacity_bounds.mp hev
  obtain ⟨h₁, h₂⟩ := card_dom_delete_bounds s_abs u
  rw [epochValid_iff_capacity_bounds, targetCap_eq_min]
  exact ⟨by lia, by lia, min_le_right _ _⟩

theorem epochAnchorInv_step {U V : ℕ} {st : EpochState U} {o : Dynamic.Op U}
    (hU_pos : 0 < U)
    (hinv : EpochAnchorInv U (Dictionary.dom st.dict).card st.cap st.initCount)
    (hval : (Dynamic.spec U V U).valid st.dict o) :
    let st' := st.step V o
    EpochAnchorInv U (Dictionary.dom st'.dict).card st'.cap st'.initCount := by
  intro st'
  obtain ⟨hev, hcap_eq, hzero_iff, hinit_le⟩ := hinv
  set n := (Dictionary.dom st.dict).card with hn_def
  have hempty : EpochAnchorInv U 0 0 0 :=
    ⟨Or.inl ⟨rfl, rfl⟩, by simp [targetCap], Iff.rfl, Nat.zero_le U⟩
  cases o with
  | query u => exact ⟨hev, hcap_eq, hzero_iff, hinit_le⟩
  | insert u v =>
    dsimp only [st', EpochState.step, nextEpochCap, nextEpochInit]
    rw [← hn_def]
    by_cases hn0 : n = 0
    · simp only [hn0, ↓reduceIte, card_dom_insert_of_card_zero hn0]
      exact ⟨epochValid_targetCap hU_pos, rfl, by decide, hU_pos⟩
    have hn' := (card_dom_insert_bounds st.dict u v).1
    by_cases hmig : n = st.cap ∧ st.cap < U
    · rw [ite_eq_right hn0, ite_eq_left hmig, ite_eq_right hn0, ite_eq_left hmig]
      exact ⟨epochValid_insert_mig hn0 hmig, rfl, ⟨by omega, by omega⟩, by omega⟩
    · rw [ite_eq_right hn0, ite_eq_right hmig, ite_eq_right hn0, ite_eq_right hmig]
      exact ⟨epochValid_insert_keep hev hmig, hcap_eq,
        ⟨by omega, fun h => absurd (hzero_iff.mpr h) hn0⟩, hinit_le⟩
  | delete u =>
    dsimp only [st', EpochState.step, nextEpochCap, nextEpochInit]
    rw [← hn_def]
    by_cases hn0 : n = 0
    · simp only [hn0, ↓reduceIte, dict_eq_empty_of_card_zero hn0, Dynamic.dom_delete,
        Dictionary.dom_empty]
      exact hempty
    by_cases hn1 : n = 1
    · rw [ite_eq_right hn0, ite_eq_left hn1, ite_eq_right hn0, ite_eq_left hn1]
      by_cases hsome : (st.dict u).isSome
      · simp only [hsome, ↓reduceIte, Dynamic.card_dom_delete_eq_of_isSome hsome, ← hn_def, hn1,
          Nat.sub_self]
        exact hempty
      · rw [ite_eq_right hsome, ite_eq_right hsome,
          Dynamic.card_dom_delete_eq_of_eq_none (Option.not_isSome_iff_eq_none.mp hsome), ← hn_def]
        exact ⟨hev, hcap_eq, hzero_iff, hinit_le⟩
    obtain ⟨-, hn_le_cap, -, hcap_le_U⟩ := hev.resolve_left fun h => hn0 h.1
    have hn' := (card_dom_delete_bounds st.dict u).1
    by_cases hmig : 4 * (n - 1) < st.cap
    · rw [ite_eq_right hn0, ite_eq_right hn1, ite_eq_left hmig,
        ite_eq_right hn0, ite_eq_right hn1, ite_eq_left hmig]
      exact ⟨epochValid_delete_mig hev (by omega), rfl, ⟨by omega, by omega⟩, by omega⟩
    · rw [ite_eq_right hn0, ite_eq_right hn1, ite_eq_right hmig,
        ite_eq_right hn0, ite_eq_right hn1, ite_eq_right hmig]
      exact ⟨epochValid_delete_keep hev hmig, hcap_eq,
        ⟨by omega, fun h => absurd (hzero_iff.mpr h) hn0⟩, hinit_le⟩

/-- Exact peak hardware word footprint above `base` during `resizableOpCode` on `o`. -/
@[expose]
def stepExactPeakWords {U : ℕ} (V w N : ℕ) (s_abs : Dictionary.State U)
    (o : Dynamic.Op U) : ℕ :=
  let n := (Dictionary.dom s_abs).card
  match o with
  | .query u => inEpochPeakWords V w N n s_abs (.query u)
  | .insert u v =>
    if n = 0 then compactedEpochWords U V w (targetCap U 1) 1
    else if n = N ∧ N < U then
      max (migratePeakWords U V w N n)
          (inEpochPeakWords V w (targetCap U n) n s_abs (.insert u v))
    else inEpochPeakWords V w N n s_abs (.insert u v)
  | .delete u =>
    if n = 0 then compactedEpochWords U V w 0 0
    else if n = 1 then compactedEpochWords U V w N 1
    else if 4 * (n - 1) < N then
      max (migratePeakWords U V w N n)
          (inEpochPeakWords V w (targetCap U n) n s_abs (.delete u))
    else inEpochPeakWords V w N n s_abs (.delete u)

private theorem succinctWords_mono_const {C₁ C₂ C₀₁ C₀₂ U V w m : ℕ}
    (hC : C₁ ≤ C₂) (hC₀ : C₀₁ ≤ C₀₂) :
    Dynamic.succinctWords C₁ C₀₁ U V w m ≤ Dynamic.succinctWords C₂ C₀₂ U V w m := by
  unfold Dynamic.succinctWords
  have hmul : C₁ * m * Dynamic.logLogFactor m ≤ C₂ * m * Dynamic.logLogFactor m :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hC)
  exact Nat.add_le_add (Nat.div_le_div_right (by omega)) hC₀

private theorem quotientBits_le_succ_add_one (U : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    quotientBits U n ≤ quotientBits U (n + 1) + 1 := by
  have hlog_n1 : Nat.log 2 (n + 1) ≤ Nat.log 2 n + 1 :=
    (Nat.log_mono_right (by omega : n + 1 ≤ n * 2)).trans_eq
      (Nat.log_mul_base Nat.one_lt_two (by omega))
  have hll := Dynamic.logLogFactor_mono (Nat.le_add_right n 1)
  unfold quotientBits bucketBits; omega

private theorem migratePeakWords_le_succinctWords_succ {U V w N_old n : ℕ}
    (hw : 0 < w) (hU : Fits w U) (hn : 1 ≤ n) (hn_eq : n = N_old) (hN_lt : N_old < U) :
    migratePeakWords U V w N_old n ≤ Dynamic.succinctWords 2699 888 U V w (n + 1) := by
  subst hn_eq
  set N_new := targetCap U n
  have hN_eq : N_new = min (2 * n) U := targetCap_eq_min _ _
  have hN_new_ge : n + 1 ≤ N_new := hN_eq ▸ le_min (by omega) hN_lt
  have hN_new_2n : N_new ≤ 2 * n := hN_eq ▸ min_le_left _ _
  have hN_new_U : N_new ≤ U := hN_eq ▸ min_le_right _ _
  have hqv_opt := quotient_val_bits_le_optBits (U := U) (V := V) (n := n + 1)
  have hll_n1 := Dynamic.one_le_logLogFactor (n + 1)
  have h_ibits : ∀ N_k, quotientBits U N_k ≤ quotientBits U (n + 1) + 6 →
      compactedItemWords U V w N_k n ≤
        (Dynamic.optBits U V (n + 1) + 11 * (n + 1) * Dynamic.logLogFactor (n + 1) + w - 1) / w +
          2 := by
    intro N_k hqk
    have hm1 : n * (quotientBits U N_k + valBits V) ≤
        (n + 1) * (quotientBits U (n + 1) + valBits V) + 6 * (n + 1) :=
      (Nat.mul_le_mul (Nat.le_add_right n 1) (by omega :
        quotientBits U N_k + valBits V ≤ quotientBits U (n + 1) + valBits V + 6)).trans_eq (by ring)
    have h6 : 6 * (n + 1) ≤ 6 * (n + 1) * Dynamic.logLogFactor (n + 1) :=
      Nat.le_mul_of_pos_right _ hll_n1
    have h11 : 5 * (n + 1) * Dynamic.logLogFactor (n + 1) +
        6 * (n + 1) * Dynamic.logLogFactor (n + 1) =
        11 * (n + 1) * Dynamic.logLogFactor (n + 1) := by ring
    exact Nat.add_le_add_right (Nat.div_le_div_right (by omega)) 2
  have har : migrateArenaWords U V w n N_new n ≤
      (Dynamic.optBits U V (n + 1) + 11 * (n + 1) * Dynamic.logLogFactor (n + 1) + w - 1) / w +
        8 :=
    Nat.add_le_add_right (max_le
      (h_ibits n ((quotientBits_le_succ_add_one U hn).trans (by omega)))
      (h_ibits N_new (quotientBits_le_add_six_of_le_four_mul U hN_new_ge (by omega)))) 6
  have hm_old := offCompItems_le_div_metaBits hw hN_lt.le hU.le (by omega : n ≤ 4 * (n + 1))
  have hm_new := offCompItems_le_div_metaBits hw hN_new_U hU.le (by omega : N_new ≤ 4 * (n + 1))
  set M := 1344 * (n + 1) * Dynamic.logLogFactor (n + 1)
  set I := Dynamic.optBits U V (n + 1) + 11 * (n + 1) * Dynamic.logLogFactor (n + 1)
  have hc1 := BitPackedArray.ceil_div_add_le M M w
  have hc2 := BitPackedArray.ceil_div_add_le (M + M) I w
  have htot : M + M + I =
      Dynamic.optBits U V (n + 1) + 2699 * (n + 1) * Dynamic.logLogFactor (n + 1) := by
    dsimp only [M, I]
    ring
  rw [htot] at hc2
  unfold migratePeakWords Dynamic.succinctWords
  dsimp only [N_new] at hm_new har
  omega

/-- **In-Epoch Tight `1 · OPT` Peak Word-Space Bound
(`stepExactPeakWords_inEpoch_le_succinctWords`):**
Whenever `(Dynamic.spec U V U).valid s_abs o` holds and `o` does not trigger active capacity
migration, `stepExactPeakWords V w N s_abs o ≤ Dynamic.succinctWords 1355 441 U V w (max n n')`. -/
theorem stepExactPeakWords_inEpoch_le_succinctWords {U V w N : ℕ}
    {s_abs : Dictionary.State U} {o : Dynamic.Op U}
    (hw : 0 < w) (hU : Fits w U) (hU_pos : 0 < U) (hV_pos : 0 < V)
    (hev : EpochValid U (Dictionary.dom s_abs).card N)
    (hval : (Dynamic.spec U V U).valid s_abs o)
    (hno_mig :
      (∀ u v, o = .insert u v → (Dictionary.dom s_abs).card ≠ 0 →
        ¬((Dictionary.dom s_abs).card = N ∧ N < U)) ∧
      (∀ u, o = .delete u → 2 ≤ (Dictionary.dom s_abs).card →
        ¬(4 * ((Dictionary.dom s_abs).card - 1) < N))) :
    let n := (Dictionary.dom s_abs).card
    let n' := (Dictionary.dom ((Dynamic.spec U V U).stepFn s_abs o).1).card
    stepExactPeakWords V w N s_abs o ≤ Dynamic.succinctWords 1355 441 U V w (max n n') := by
  intro n n'
  cases o with
  | query u =>
    exact inEpochPeakWords_le_succinctWords hw hU hU_pos hV_pos hev ⟨hval, hev⟩
  | insert u v =>
    dsimp only [stepExactPeakWords]
    by_cases hn0 : n = 0
    · rw [ite_eq_left hn0,
        show max n n' = 1 by rw [hn0, show n' = 1 from card_dom_insert_of_card_zero hn0 u v]; rfl]
      exact compactedEpochWords_le_succinctWords hw hU hU_pos hV_pos (epochValid_targetCap hU_pos)
    have hnot := hno_mig.1 u v rfl hn0
    rw [ite_eq_right hn0, ite_eq_right hnot]
    exact inEpochPeakWords_le_succinctWords hw hU hU_pos hV_pos hev
      ⟨hval, epochValid_insert_keep hev hnot⟩
  | delete u =>
    dsimp only [stepExactPeakWords]
    have hmax : max n n' = n := Nat.max_eq_left (card_dom_delete_bounds s_abs u).2
    by_cases hn0 : n = 0
    · rw [ite_eq_left hn0, hmax, hn0]
      exact compactedEpochWords_le_succinctWords hw hU hU_pos hV_pos (Or.inl ⟨rfl, rfl⟩)
    by_cases hn1 : n = 1
    · rw [ite_eq_right hn0, ite_eq_left hn1, hmax, hn1]
      exact compactedEpochWords_le_succinctWords hw hU hU_pos hV_pos (hn1 ▸ hev)
    have hnot := hno_mig.2 u rfl (by omega)
    rw [ite_eq_right hn0, ite_eq_right hn1, ite_eq_right hnot]
    exact inEpochPeakWords_le_succinctWords hw hU hU_pos hV_pos hev
      ⟨hval, epochValid_delete_keep hev hnot⟩

/-- **`1 · OPT` Stepwise Peak Word-Space Bound (`stepExactPeakWords_le_succinctWords`):**
Across **every** admissible operation `o` (in-epoch, `0 → 1`, `1 → 0`, capacity-doubling, and
capacity-halving migrations), `stepExactPeakWords V w N s_abs o` never exceeds
`Dynamic.succinctWords 2699 888 U V w (max n n')` — strictly `1 · OPT(U, V, max n n')` plus
`O((max n n') log log (max n n'))` bits, never `2 · OPT`. -/
theorem stepExactPeakWords_le_succinctWords {U V w N : ℕ}
    {s_abs : Dictionary.State U} {o : Dynamic.Op U}
    (hw : 0 < w) (hU : Fits w U) (hU_pos : 0 < U) (hV_pos : 0 < V)
    (hev : EpochValid U (Dictionary.dom s_abs).card N)
    (hval : (Dynamic.spec U V U).valid s_abs o) :
    let n := (Dictionary.dom s_abs).card
    let n' := (Dictionary.dom ((Dynamic.spec U V U).stepFn s_abs o).1).card
    stepExactPeakWords V w N s_abs o ≤ Dynamic.succinctWords 2699 888 U V w (max n n') := by
  intro n n'
  have hlift : ∀ m, Dynamic.succinctWords 1355 441 U V w m ≤
      Dynamic.succinctWords 2699 888 U V w m :=
    fun _ => succinctWords_mono_const (by decide) (by decide)
  by_cases hmig : (∃ u v, o = .insert u v ∧ n ≠ 0 ∧ n = N ∧ N < U) ∨
      (∃ u, o = .delete u ∧ 2 ≤ n ∧ 4 * (n - 1) < N)
  swap
  · exact (stepExactPeakWords_inEpoch_le_succinctWords hw hU hU_pos hV_pos hev hval
      ⟨fun u v ho hn0 hm => hmig (.inl ⟨u, v, ho, hn0, hm⟩),
        fun u ho hn2 hm => hmig (.inr ⟨u, ho, hn2, hm⟩)⟩).trans (hlift _)
  obtain ⟨-, hn_le_N, -, hN_le_U⟩ := hev.resolve_left fun h => by
    rcases hmig with ⟨-, -, -, hn0, -⟩ | ⟨-, -, hn2, -⟩ <;> omega
  rcases hmig with ⟨u, v, rfl, hn0, hm⟩ | ⟨u, rfl, hn2, hm⟩
  · dsimp only [stepExactPeakWords]
    rw [ite_eq_right hn0, ite_eq_left hm]
    obtain ⟨hn_le_n', hn'_le_n1⟩ : n ≤ n' ∧ n' ≤ n + 1 := card_dom_insert_bounds s_abs u v
    refine max_le ?_ ((inEpochPeakWords_le_succinctWords hw hU hU_pos hV_pos
      (epochValid_targetCap (by omega)) ⟨hval, epochValid_insert_mig hn0 hm⟩).trans (hlift _))
    rw [Nat.max_eq_right hn_le_n']
    rcases eq_or_lt_of_le hn_le_n' with hn'_eq | hn'_gt
    · rw [← hn'_eq]; exact migratePeakWords_le_succinctWords hw hU (by omega) hev
    · rw [show n' = n + 1 by omega]
      exact migratePeakWords_le_succinctWords_succ hw hU (by omega) hm.1 hm.2
  · dsimp only [stepExactPeakWords]
    rw [ite_eq_right (by omega : n ≠ 0), ite_eq_right (by omega : n ≠ 1), ite_eq_left hm]
    refine max_le ?_ ((inEpochPeakWords_le_succinctWords hw hU hU_pos hV_pos
      (epochValid_targetCap (by omega)) ⟨hval, epochValid_delete_mig hev hn2⟩).trans (hlift _))
    rw [Nat.max_eq_left (card_dom_delete_bounds s_abs u).2]
    exact migratePeakWords_le_succinctWords hw hU (by omega) hev

/-- **`1 · OPT` Stepwise Peak Bit-Space Bound (`w_mul_stepExactPeakWords_le_bits`):**
Multiplying `stepExactPeakWords V w N s_abs o` by `w` never exceeds
`Dynamic.optBits U V (max n n') + 2699 * (max n n') * Dynamic.logLogFactor (max n n') + 889 * w`
bits across all dynamic operations and capacity migrations. -/
theorem w_mul_stepExactPeakWords_le_bits {U V w N : ℕ}
    {s_abs : Dictionary.State U} {o : Dynamic.Op U}
    (hw : 0 < w) (hU : Fits w U) (hU_pos : 0 < U) (hV_pos : 0 < V)
    (hev : EpochValid U (Dictionary.dom s_abs).card N)
    (hval : (Dynamic.spec U V U).valid s_abs o) :
    let m := max (Dictionary.dom s_abs).card
      (Dictionary.dom ((Dynamic.spec U V U).stepFn s_abs o).1).card
    w * stepExactPeakWords V w N s_abs o ≤
      Dynamic.optBits U V m + 2699 * m * Dynamic.logLogFactor m + 889 * w := by
  intro m
  calc w * stepExactPeakWords V w N s_abs o
      ≤ w * Dynamic.succinctWords 2699 888 U V w m :=
        Nat.mul_le_mul_left w (stepExactPeakWords_le_succinctWords hw hU hU_pos hV_pos hev hval)
    _ ≤ Dynamic.optBits U V m + 2699 * m * Dynamic.logLogFactor m + (888 + 1) * w :=
        succinctWords_mul_w_le_bits 2699 888 U V w m

/-- Trajectory-relative address-space fit predicate (`ReachedEpochsFit`): requires
`Fits w (base + stepExactPeakWords V w st_t.cap st_t.dict o_t)` only at epoch states `st_t`
reached along `ops`, never globally across `U`. -/
@[expose]
def ReachedEpochsFit {U : ℕ} (V w base : ℕ) (st : EpochState U) :
    List (Dynamic.Op U) → Prop
  | [] => True
  | o :: os =>
    Fits w (base + stepExactPeakWords V w st.cap st.dict o) ∧
      ReachedEpochsFit V w base (st.step V o) os

@[simp]
theorem reachedEpochsFit_nil {U : ℕ} (V w base : ℕ) (st : EpochState U) :
    ReachedEpochsFit V w base st [] ↔ True := Iff.rfl

@[simp]
theorem reachedEpochsFit_cons {U : ℕ} (V w base : ℕ) (st : EpochState U)
    (o : Dynamic.Op U) (os : List (Dynamic.Op U)) :
    ReachedEpochsFit V w base st (o :: os) ↔
      Fits w (base + stepExactPeakWords V w st.cap st.dict o) ∧
        ReachedEpochsFit V w base (st.step V o) os := Iff.rfl

/-- Combined potential function for the resizable succinct dictionary:
`inEpochPotential` (slab/tail hysteresis) plus `(2 * migLinearFactor) * Nat.dist n n_init`
(epoch-migration potential, zero at epoch creation `n = n_init` and when empty `n = n_init = 0`). -/
@[expose]
noncomputable def resizablePotential (U w N n n_init base : ℕ) {r : ℕ} (x : RData r) : ℕ :=
  inEpochPotential U w N base x + (2 * migLinearFactor) * Nat.dist n n_init

@[simp]
theorem resizablePotential_zero (U w base : ℕ) {r : ℕ} (x : RData r) :
    resizablePotential U w 0 0 0 base x = 0 := by
  unfold resizablePotential inEpochPotential slotPotential numBuckets bucketBits
  simp

/-- Parameter-free base charge before adding `(12 * inEpochFactor) * probeExcess`. -/
noncomputable def resizableBaseCharge : ℕ :=
  max initFirstCharge (max deleteLastOneCharge (inEpochCharge + 2 * migLinearFactor)) + 50

/-- Parameter-free $O(1)$ expected amortized instruction charge per operation across all
`query`, `insert`, and `delete` steps (including capacity-doubling and capacity-halving rebuilds).
-/
noncomputable def resizableCharge : ℕ :=
  resizableBaseCharge + 60 * inEpochFactor

/-! ## Section 4: Latent Seed Bundle, Pointwise Step Execution, and Expected Amortized Bounds -/

/-- Latent quotient-hash seed coupled with its active epoch capacity `cap`. -/
structure LatentSeed (U : ℕ) where
  /-- Current epoch capacity (`0` when the dictionary is empty). -/
  cap : ℕ
  /-- Quotient-hash seed for capacity `cap`. -/
  seed : QuotHashSeed U cap

/-- Extract a `QuotHashSeed U N` from `ls : LatentSeed U` without dependent casts in callers. -/
noncomputable def LatentSeed.seedAt {U : ℕ} (N : ℕ) (ls : LatentSeed U) : QuotHashSeed U N :=
  if h : ls.cap = N then h ▸ ls.seed else Classical.arbitrary (QuotHashSeed U N)

@[simp]
theorem LatentSeed.seedAt_mk {U : ℕ} (N : ℕ) (θ : QuotHashSeed U N) :
    (LatentSeed.mk N θ).seedAt N = θ :=
  dite_eq_left rfl

/-- Canonical empty latent seed (`cap = 0`). -/
noncomputable def LatentSeed.empty (U : ℕ) : LatentSeed U :=
  ⟨0, Classical.arbitrary (QuotHashSeed U 0)⟩

@[simp]
theorem LatentSeed.empty_cap (U : ℕ) : (LatentSeed.empty U).cap = 0 := by rfl

/-- Per-state representation coupling `st : EpochState U`, `ls : LatentSeed U`, and
`x : RData rResize`. -/
structure EpochRep (U V w base : ℕ) (st : EpochState U)
    (ls : LatentSeed U) (x : RData rResize) : Prop where
  cap_eq : ls.cap = st.cap
  compacted_rep : CompactedRep U V w st.cap (Dictionary.dom st.dict).card st.initCount base
    st.dict x
  base_reg_eq : x.regs mBase = base
  active_split : 0 < (Dictionary.dom st.dict).card →
    CompactedSplitRep base (base + offCompItems U w st.cap) U V w st.cap
      (Dictionary.dom st.dict).card st.initCount (ls.seedAt st.cap) st.dict ⟨x.mem, x.frontier⟩

theorem EpochRep.prepare {U V w base : ℕ} {st : EpochState U} {ls : LatentSeed U}
    {x : RData rResize} {o : Dynamic.Op U}
    (hrep : EpochRep U V w base st ls x)
    (hbdd : (⟨fun i => if resizableInput i then resizableEncode o i else x.regs i,
      x.mem, x.frontier⟩ : RData rResize).Bounded w) :
    EpochRep U V w base st ls
      ⟨fun i => if resizableInput i then resizableEncode o i else x.regs i, x.mem, x.frontier⟩ :=
  ⟨hrep.cap_eq,
    ⟨hbdd, hrep.compacted_rep.frontier_eq, hrep.compacted_rep.root_hdr,
      hrep.compacted_rep.fits_U, hrep.compacted_rep.pos_U, hrep.compacted_rep.pos_V,
      hrep.compacted_rep.card_eq, hrep.compacted_rep.vals_lt, hrep.compacted_rep.epoch_inv,
      hrep.compacted_rep.active_inv⟩,
    by simp [resizableInput_mBase, hrep.base_reg_eq],
    hrep.active_split⟩

/-- Expectation of a pointwise bound `f ≤ g + (B + c * p)` on the support of `μ`. -/
private theorem tsum_mul_le_of_le {α : Type*} (μ : PMF α) {f g p : α → ℝ≥0∞} {B c P : ℝ≥0∞}
    (h : ∀ a ∈ μ.support, f a ≤ g a + (B + c * p a)) (hp : ∑' a, μ a * p a ≤ P) :
    ∑' a, μ a * f a ≤ ∑' a, μ a * g a + (B + c * P) :=
  calc ∑' a, μ a * f a ≤ ∑' a, μ a * (g a + (B + c * p a)) :=
        Cslib.Probability.PMF.tsum_mul_mono_support μ h
    _ = ∑' a, μ a * g a + (B + c * ∑' a, μ a * p a) := by
        simp only [mul_add _ (g _), tsum_add]
        congr 1
        simpa only [add_comm B] using Cslib.Probability.PMF.tsum_mul_affine μ p c B
    _ ≤ _ := by gcongr

/-- The conclusion of `resizableOpCode_step_pointwise` for a remainder `c` of `resizableOpCode`:
run from `x`, after `k` instructions spent since the entry state `x₀`, `c` re-establishes
`EpochRep` for `st.step V o` with the right seed distribution, and `k` plus its expected cost
is paid for by the potential and the charges at `x₀`. The rules `StepCert.seq`, `const`,
`exactBin`, `loadAtOff`, `branch_pos` and `branch_neg` walk down the dispatcher, adding each
instruction to `k`. -/
private def StepCert (U V w base : ℕ) (st : EpochState U) (ls : LatentSeed U) (o : Dynamic.Op U)
    (x₀ : RData rResize) (k : ℕ) (c : RCode .exact rResize) (x : RData rResize) : Prop :=
  let n := (Dictionary.dom st.dict).card
  let st' := st.step V o
  let n' := (Dictionary.dom st'.dict).card
  let L_peak := base + stepExactPeakWords V w st.cap st.dict o
  let θ := ls.seedAt st.cap
  ∃ (μ_out : PMF (StepROutcome (LatentSeed U) o.Result rResize)) (T_out : ℝ≥0∞),
    ExecRCodeDist w c x (μ_out.map StepROutcome.data) T_out L_peak ∧
    (∀ q ∈ μ_out.support,
      EpochRep U V w base st' q.latent q.data ∧
      q.result = ((Dynamic.spec U V U).stepFn st.dict o).2 ∧
      resizableDecode o q.data.regs = some q.result ∧
      (∀ addr < base, q.data.mem addr = x₀.mem addr)) ∧
    (0 < n' →
      if st'.cap = st.cap then
        0 < n ∧ μ_out.map (fun q => q.latent.seedAt st.cap) = PMF.pure θ
      else
        μ_out.map (fun q => q.latent.seedAt st'.cap) =
          PMF.uniformOfFintype (QuotHashSeed U st'.cap)) ∧
    ((k : ℝ≥0∞) + T_out) + (∑' q, μ_out q *
        (resizablePotential U w st'.cap n' st'.initCount base q.data : ℝ≥0∞)) ≤
      (resizablePotential U w st.cap n st.initCount base x₀ : ℝ≥0∞) +
        ((resizableBaseCharge : ℝ≥0∞) +
          if 0 < n then
            (12 * inEpochFactor : ℝ≥0∞) *
              (probeExcess st.cap (qStage1 U st.cap θ.1) (polyStage2 U st.cap) θ.2
                (Dictionary.dom st.dict) (opKey o) : ℝ≥0∞)
          else 0)

namespace StepCert

variable {U V w base : ℕ} {st : EpochState U} {ls : LatentSeed U} {o : Dynamic.Op U}
  {x₀ x : RData rResize} {k : ℕ}

private theorem seq {c₁ c₂ : RCode .exact rResize} {y : RData rResize} {T₁ : ℕ}
    (h₁ : RDemonicExec w (base + stepExactPeakWords V w st.cap st.dict o) c₁ x T₁ (· = y))
    (h₂ : StepCert U V w base st ls o x₀ (k + T₁) c₂ y) :
    StepCert U V w base st ls o x₀ k (.seq c₁ c₂) x := by
  obtain ⟨μ, T, hex, hout, hseed, hcost⟩ := h₂
  exact ⟨μ, T₁ + T, (ExecRCodeDist.of_demonicExec h₁).seq_pure hex, hout, hseed,
    by simpa only [Nat.cast_add, add_assoc] using hcost⟩

private theorem set_regs_mReg {x : RData rResize} {i j : Fin 160} {v : ℕ} :
    (x.set (mReg j) v).regs (mReg i) = if i = j then v else x.regs (mReg i) := by
  simp only [RData.set_regs, Function.update_apply, mReg_inj]

/-- Register-only prefix agreement with entry state `x₀`: same memory, frontier, `mBase`, and
`resizableArgMatch o`, while staying `w`-bounded. -/
private def RegAgree (w : ℕ) {U : ℕ} (o : Dynamic.Op U) (base : ℕ) (x₀ x : RData rResize) : Prop :=
  x.Bounded w ∧ x.mem = x₀.mem ∧ x.frontier = x₀.frontier ∧
    x.regs mBase = base ∧ resizableArgMatch o x.regs

private theorem RegAgree.set {w U base : ℕ} {o : Dynamic.Op U} {x₀ x : RData rResize}
    (h : RegAgree w o base x₀ x) {i : Fin 160} {v : ℕ} (hv : Fits w v) (hi : 4 < i.val) :
    RegAgree w o base x₀ (x.set (mReg i) v) := by
  have hne (j : Fin 160) (hj : j.val ≤ 4) : (x.set (mReg i) v).regs (mReg j) = x.regs (mReg j) :=
    Function.update_of_ne (mReg_ne fun e => by have := congrArg Fin.val e; omega) _ _
  exact ⟨h.1.set hv, h.2.1, h.2.2.1, (hne 0 (by decide)).trans h.2.2.2.1,
    h.2.2.2.2.congr (hne 2 (by decide)) (hne 3 (by decide)) (hne 4 (by decide))⟩

private theorem const {i : Fin 160} {v : ℕ} {c : RCode .exact rResize}
    (ha : RegAgree w o base x₀ x)
    (hL : x₀.frontier ≤ base + stepExactPeakWords V w st.cap st.dict o)
    (hv : Fits w v) (hi : 4 < i.val)
    (h : RegAgree w o base x₀ (x.set (mReg i) v) →
      StepCert U V w base st ls o x₀ (k + 1) c (x.set (mReg i) v)) :
    StepCert U V w base st ls o x₀ k (.seq (.op (.const (mReg i) v)) c) x :=
  .seq (RDemonicExec.const (ha.2.2.1.symm ▸ hL) hv) (h (ha.set hv hi))

private theorem exactBin {f : BinOp} {d : Fin 160} {i j : Fin rResize} {v : ℕ}
    {c : RCode .exact rResize}
    (ha : RegAgree w o base x₀ x)
    (hL : x₀.frontier ≤ base + stepExactPeakWords V w st.cap st.dict o)
    (heval : f.evalExact (x.regs i) (x.regs j) = some v) (hv : Fits w v) (hd : 4 < d.val)
    (h : RegAgree w o base x₀ (x.set (mReg d) v) →
      StepCert U V w base st ls o x₀ (k + 1) c (x.set (mReg d) v)) :
    StepCert U V w base st ls o x₀ k (.seq (.op (.exactBin f (mReg d) i j)) c) x :=
  .seq (RDemonicExec.exactBin (ha.2.2.1.symm ▸ hL) heval hv) (h (ha.set hv hd))

private theorem loadAtOff {rDst : Fin 160} {off v : ℕ} {c : RCode .exact rResize}
    (ha : RegAgree w o base x₀ x)
    (hL : x₀.frontier ≤ base + stepExactPeakWords V w st.cap st.dict o)
    (hoff : Fits w off) (hlt : base + off < x₀.frontier) (hv : x₀.mem (base + off) = v)
    (hr : 4 < rDst.val)
    (h : RegAgree w o base x₀ ((x.set mCur (base + off)).set (mReg rDst) v) →
      StepCert U V w base st ls o x₀ (k + 3) c ((x.set mCur (base + off)).set (mReg rDst) v)) :
    StepCert U V w base st ls o x₀ k (.seq (loadAtOffCode mBase (mReg rDst) mCur off) c) x :=
  let ⟨hex, _⟩ := loadAtOffCode_exec (rDst := mReg rDst) ha.1 (ha.2.2.1.symm ▸ hL)
    (mReg_ne (by decide)) ha.2.2.2.1 hoff (ha.2.2.1.symm ▸ hlt)
  have hvx : x.mem (base + off) = v := (congrFun ha.2.1 _).trans hv
  .seq (hvx ▸ hex) (h ((ha.set (ha.1.frontier_fits.of_le (ha.2.2.1.symm ▸ hlt).le)
    (by decide)).set (hvx ▸ ha.1.mem_fits _) hr))

private theorem branch_pos {cond : Cond rResize} {pos neg : RCode .exact rResize}
    (hc : cond.Holds x.toData) (h : StepCert U V w base st ls o x₀ (k + 1) pos x) :
    StepCert U V w base st ls o x₀ k (.branch cond pos neg) x := by
  obtain ⟨μ, T, hex, hout, hseed, hcost⟩ := h
  exact ⟨μ, T + 1, hex.branch_pos hc, hout, hseed, by
    simpa only [Nat.cast_add, Nat.cast_one, add_assoc, add_comm (1 : ℝ≥0∞)] using hcost⟩

private theorem branch_neg {cond : Cond rResize} {pos neg : RCode .exact rResize}
    (hc : ¬cond.Holds x.toData) (h : StepCert U V w base st ls o x₀ (k + 2) neg x) :
    StepCert U V w base st ls o x₀ k (.branch cond pos neg) x := by
  obtain ⟨μ, T, hex, hout, hseed, hcost⟩ := h
  exact ⟨μ, T + 2, hex.branch_neg hc, hout, hseed, by
    simpa only [Nat.cast_add, Nat.cast_ofNat, add_assoc, add_comm (2 : ℝ≥0∞)] using hcost⟩

/-- Dispatch on `mTag` (`0` = query, `1` = insert, else delete) given `mZero = 0`, `mOne = 1`. -/
private theorem dispatchOp {cQ cI cD : RCode .exact rResize}
    (harg : resizableArgMatch o x.regs) (hz : x.regs mZero = 0) (ho : x.regs mOne = 1)
    (hQ : ∀ u, o = .query u → StepCert U V w base st ls (.query u) x₀ (k + 1) cQ x)
    (hI : ∀ u v, o = .insert u v → StepCert U V w base st ls (.insert u v) x₀ (k + 3) cI x)
    (hD : ∀ u, o = .delete u → StepCert U V w base st ls (.delete u) x₀ (k + 4) cD x) :
    StepCert U V w base st ls o x₀ k
      (.branch (.eq mTag mZero) cQ (.branch (.eq mTag mOne) cI cD)) x := by
  cases o with
  | query u =>
    exact .branch_pos (by simp only [Cond.holds_eq, RData.toData_regs, harg.1, hz]) (hQ u rfl)
  | insert u v =>
    exact .branch_neg (by simp only [Cond.holds_eq, RData.toData_regs, harg.1, hz]; decide) <|
      .branch_pos (by simp only [Cond.holds_eq, RData.toData_regs, harg.1, ho]) (hI u v rfl)
  | delete u =>
    exact .branch_neg (by simp only [Cond.holds_eq, RData.toData_regs, harg.1, hz]; decide) <|
      .branch_neg (by simp only [Cond.holds_eq, RData.toData_regs, harg.1, ho]; decide) (hD u rfl)

/-- A deterministic remainder ending in the single outcome `q`. -/
private theorem of_pure {c : RCode .exact rResize} {T : ℕ}
    (q : StepROutcome (LatentSeed U) o.Result rResize)
    (hex : RDemonicExec w (base + stepExactPeakWords V w st.cap st.dict o) c x T (· = q.data))
    (hrep : EpochRep U V w base (st.step V o) q.latent q.data)
    (hres : q.result = ((Dynamic.spec U V U).stepFn st.dict o).2)
    (hdec : resizableDecode o q.data.regs = some q.result)
    (hbel : ∀ addr < base, q.data.mem addr = x₀.mem addr)
    (hseed : 0 < (Dictionary.dom (st.step V o).dict).card →
      (st.step V o).cap = st.cap ∧ 0 < (Dictionary.dom st.dict).card ∧ q.latent = ls)
    (hcost : k + T + resizablePotential U w (st.step V o).cap
        (Dictionary.dom (st.step V o).dict).card (st.step V o).initCount base q.data ≤
      resizablePotential U w st.cap (Dictionary.dom st.dict).card st.initCount base x₀ +
        resizableBaseCharge +
          if 0 < (Dictionary.dom st.dict).card then
            12 * inEpochFactor * probeExcess st.cap (qStage1 U st.cap (ls.seedAt st.cap).1)
              (polyStage2 U st.cap) (ls.seedAt st.cap).2 (Dictionary.dom st.dict) (opKey o)
          else 0) :
    StepCert U V w base st ls o x₀ k c x := by
  refine ⟨PMF.pure q, T, (ExecRCodeDist.of_demonicExec hex).congr_dist (by simp) le_rfl,
    fun q' hq' => ?_, fun hn' => ?_, ?_⟩
  · obtain rfl := Set.mem_singleton_iff.mp (PMF.support_pure q ▸ hq')
    exact ⟨hrep, hres, hdec, hbel⟩
  · obtain ⟨hcap, hn, hl⟩ := hseed hn'
    rw [ite_eq_left hcap]; exact ⟨hn, by simp [hl]⟩
  · rw [Probability.PMF.tsum_pure_mul, ← add_assoc]
    have hc := (Nat.cast_le (α := ℝ≥0∞)).mpr hcost
    push_cast [Nat.cast_ite] at hc
    exact hc

/-- A deterministic remainder that leaves the dictionary empty. -/
private theorem of_empty {c : RCode .exact rResize} {T : ℕ}
    (q : StepROutcome (LatentSeed U) o.Result rResize)
    (hex : RDemonicExec w (base + stepExactPeakWords V w st.cap st.dict o) c x T (· = q.data))
    (hdict : (st.step V o).dict = Dictionary.empty U) (hcap : (st.step V o).cap = 0)
    (hinit : (st.step V o).initCount = 0) (hl : q.latent.cap = 0)
    (hrep : CompactedRep U V w 0 0 0 base (Dictionary.empty U) q.data)
    (hbase : q.data.regs mBase = base)
    (hres : q.result = ((Dynamic.spec U V U).stepFn st.dict o).2)
    (hdec : resizableDecode o q.data.regs = some q.result)
    (hbel : ∀ addr < base, q.data.mem addr = x₀.mem addr)
    (hsteps : k + T ≤ resizableBaseCharge) :
    StepCert U V w base st ls o x₀ k c x := by
  have hn' : (Dictionary.dom (st.step V o).dict).card = 0 := by
    rw [hdict, Dictionary.dom_empty]; rfl
  refine of_pure q hex ⟨hl.trans hcap.symm, by rwa [hcap, hinit, hdict, Dictionary.dom_empty],
    hbase, fun hpos => absurd hn' hpos.ne'⟩ hres hdec hbel (fun hpos => absurd hn' hpos.ne') ?_
  rw [hcap, hn', hinit, resizablePotential_zero]; omega

/-- A randomized remainder that transitions to a fresh epoch of capacity `N_new ≠ st.cap` with a
uniformly resampled `QuotHashSeed U N_new`, producing state `zOf θ'` for each seed `θ'`. -/
private theorem of_uniform {N_new : ℕ} {c : RCode .exact rResize}
    {zOf : QuotHashSeed U N_new → RData rResize} {T : ℝ≥0∞}
    (hcap : (st.step V o).cap = N_new) (hcap_ne : (st.step V o).cap ≠ st.cap)
    (hev' : EpochValid U (Dictionary.dom (st.step V o).dict).card N_new)
    (hex : ExecRCodeDist w c x ((PMF.uniformOfFintype (QuotHashSeed U N_new)).map zOf) T
      (base + stepExactPeakWords V w st.cap st.dict o))
    (hout : ∀ θ',
      (zOf θ').Bounded w ∧
      (zOf θ').frontier = base + compactedEpochWords U V w N_new
        (Dictionary.dom (st.step V o).dict).card ∧
      CompactedSplitRep base (base + offCompItems U w N_new) U V w N_new
        (Dictionary.dom (st.step V o).dict).card (st.step V o).initCount θ' (st.step V o).dict
        ⟨(zOf θ').mem, (zOf θ').frontier⟩ ∧
      (zOf θ').regs mBase = base ∧
      resizableDecode o (zOf θ').regs = some ((Dynamic.spec U V U).stepFn st.dict o).2 ∧
      (∀ addr < base, (zOf θ').mem addr = x₀.mem addr))
    (hcost : ((k : ℝ≥0∞) + T) +
        ((∑' θ', PMF.uniformOfFintype (QuotHashSeed U N_new) θ' *
          (inEpochPotential U w N_new base (zOf θ') : ℝ≥0∞)) +
          (((2 * migLinearFactor) *
            Nat.dist (Dictionary.dom (st.step V o).dict).card (st.step V o).initCount : ℕ) :
              ℝ≥0∞)) ≤
      (resizablePotential U w st.cap (Dictionary.dom st.dict).card st.initCount base x₀ : ℝ≥0∞) +
        (resizableBaseCharge : ℝ≥0∞)) :
    StepCert U V w base st ls o x₀ k c x := by
  subst hcap
  let μ_u := PMF.uniformOfFintype (QuotHashSeed U (st.step V o).cap)
  let mkOut (θ' : QuotHashSeed U (st.step V o).cap) :
      StepROutcome (LatentSeed U) o.Result rResize :=
    ⟨⟨(st.step V o).cap, θ'⟩, zOf θ', ((Dynamic.spec U V U).stepFn st.dict o).2⟩
  refine ⟨μ_u.map mkOut, T, hex.congr_dist (by rw [PMF.map_comp]; rfl) le_rfl,
    fun q hq => ?_, fun _ => ?_, ?_⟩
  · rw [PMF.mem_support_map_iff] at hq
    obtain ⟨θ', _, rfl⟩ := hq
    obtain ⟨hzb, hzf, hsp, hzb_reg, hdec, hbel⟩ := hout θ'
    exact ⟨⟨rfl, compactedRep_of_split hzb hzf hev' hsp, hzb_reg,
      fun _ => by simpa only [mkOut, LatentSeed.seedAt_mk] using hsp⟩, rfl, hdec, hbel⟩
  · rw [ite_eq_right hcap_ne, PMF.map_comp,
      show (fun q => q.latent.seedAt (st.step V o).cap) ∘ mkOut = id from
        funext fun _ => by simp only [Function.comp_apply, mkOut, LatentSeed.seedAt_mk, id_eq],
      PMF.map_id]
  · refine le_trans ?_ (add_le_add le_rfl le_self_add)
    rw [Cslib.Probability.PMF.tsum_map_mul]
    have hpot := Cslib.Probability.PMF.tsum_mul_affine μ_u
      (fun θ' => (inEpochPotential U w (st.step V o).cap base (zOf θ') : ℝ≥0∞)) 1
      (((2 * migLinearFactor) *
        Nat.dist (Dictionary.dom (st.step V o).dict).card (st.step V o).initCount : ℕ) : ℝ≥0∞)
    simp only [one_mul] at hpot
    simpa only [mkOut, resizablePotential, Nat.cast_add, hpot] using hcost

end StepCert

/-- An active step on `o` that migrates the epoch to capacity `targetCap U n`. -/
private structure MigratingStep {U : ℕ} (V w : ℕ) (st : EpochState U) (o : Dynamic.Op U) :
    Prop where
  peak_eq : stepExactPeakWords V w st.cap st.dict o =
    max (migratePeakWords U V w st.cap (Dictionary.dom st.dict).card)
      (inEpochPeakWords V w (targetCap U (Dictionary.dom st.dict).card)
        (Dictionary.dom st.dict).card st.dict o)
  cap_eq : (st.step V o).cap = targetCap U (Dictionary.dom st.dict).card
  init_eq : (st.step V o).initCount = (Dictionary.dom st.dict).card
  cap_ne : (st.step V o).cap ≠ st.cap
  dist_le : EpochAnchorInv U (Dictionary.dom st.dict).card st.cap st.initCount →
    (Dictionary.dom st.dict).card ≤ 2 * Nat.dist (Dictionary.dom st.dict).card st.initCount

/-- An active step on `o` that keeps the epoch. -/
private structure KeepingStep {U : ℕ} (V w : ℕ) (st : EpochState U) (o : Dynamic.Op U) : Prop where
  peak_eq : stepExactPeakWords V w st.cap st.dict o =
    inEpochPeakWords V w st.cap (Dictionary.dom st.dict).card st.dict o
  cap_eq : (st.step V o).cap = st.cap
  init_eq : (st.step V o).initCount = st.initCount

private theorem MigratingStep.insert {U V w : ℕ} {st : EpochState U} {u : Fin U} {v : ℕ}
    (hn0 : (Dictionary.dom st.dict).card ≠ 0)
    (hmig : (Dictionary.dom st.dict).card = st.cap ∧ st.cap < U) :
    MigratingStep V w st (.insert u v) := by
  refine ⟨?_, ?_, ?_, ?_, fun hanc => ?_⟩
  on_goal 5 => have hcap := hanc.2.1.trans (targetCap_eq_min U st.initCount); unfold Nat.dist; lia
  all_goals dsimp only [stepExactPeakWords, EpochState.step, nextEpochCap, nextEpochInit]
  all_goals rw [ite_eq_right hn0, ite_eq_left hmig]
  rw [targetCap_eq_min]; lia

private theorem MigratingStep.delete {U V w : ℕ} {st : EpochState U} {u : Fin U}
    (hn0 : (Dictionary.dom st.dict).card ≠ 0) (hn1 : (Dictionary.dom st.dict).card ≠ 1)
    (hmig : 4 * ((Dictionary.dom st.dict).card - 1) < st.cap) :
    MigratingStep V w st (.delete u) := by
  refine ⟨?_, ?_, ?_, ?_, fun hanc => ?_⟩
  on_goal 5 =>
    have hN_2ni : st.cap ≤ 2 * st.initCount :=
      (hanc.2.1.trans (targetCap_eq_min U st.initCount)).le.trans (min_le_left _ _)
    unfold Nat.dist; omega
  all_goals dsimp only [stepExactPeakWords, EpochState.step, nextEpochCap, nextEpochInit]
  all_goals rw [ite_eq_right hn0, ite_eq_right hn1, ite_eq_left hmig]
  rw [targetCap_eq_min]; lia

private theorem KeepingStep.insert {U V w : ℕ} {st : EpochState U} {u : Fin U} {v : ℕ}
    (hn0 : (Dictionary.dom st.dict).card ≠ 0)
    (hmig : ¬((Dictionary.dom st.dict).card = st.cap ∧ st.cap < U)) :
    KeepingStep V w st (.insert u v) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [stepExactPeakWords, EpochState.step, nextEpochCap, nextEpochInit, hn0, hmig,
      ↓reduceIte]

private theorem KeepingStep.delete {U V w : ℕ} {st : EpochState U} {u : Fin U}
    (hn0 : (Dictionary.dom st.dict).card ≠ 0) (hn1 : (Dictionary.dom st.dict).card ≠ 1)
    (hmig : ¬4 * ((Dictionary.dom st.dict).card - 1) < st.cap) :
    KeepingStep V w st (.delete u) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [stepExactPeakWords, EpochState.step, nextEpochCap, nextEpochInit, hn0, hn1, hmig,
      ↓reduceIte]

/-- Execute `migrateActiveCode` followed by `inEpochOpCode.rename epochEmb` when an active insert
or delete triggers single-tape `1 · OPT` capacity migration. -/
private theorem exec_migrate_then_inEpoch {U V w base overhead : ℕ}
    {st : EpochState U} {ls : LatentSeed U} (o : Dynamic.Op U) {x₀ x : RData rResize}
    (hmig : MigratingStep V w st o) (hrep : EpochRep U V w base st ls x₀)
    (hanc : EpochAnchorInv U (Dictionary.dom st.dict).card st.cap st.initCount)
    (hval : (Dynamic.spec U V U).valid st.dict o) (hn : 1 ≤ (Dictionary.dom st.dict).card)
    (ha : StepCert.RegAgree w o base x₀ x)
    (hfit_peak : Fits w (base + stepExactPeakWords V w st.cap st.dict o))
    (h_ov : overhead ≤ 25) :
    StepCert U V w base st ls o x₀ overhead (.seq migrateActiveCode (inEpochOpCode.rename epochEmb))
      x := by
  obtain ⟨hx, hmem, hfr_eq, hbase, harg⟩ := ha
  obtain ⟨hpeak_eq, hst'_cap, hst'_init, hcap_ne, hdist_rel⟩ := hmig
  set n := (Dictionary.dom st.dict).card
  set N_new := targetCap U n
  have hfr : x.frontier = base + compactedEpochWords U V w st.cap n :=
    hfr_eq.trans hrep.compacted_rep.frontier_eq
  have hsplit := hmem ▸ hfr_eq ▸ hrep.active_split hn
  have hle_m : base + migratePeakWords U V w st.cap n ≤
      base + stepExactPeakWords V w st.cap st.dict o :=
    hpeak_eq ▸ Nat.add_le_add_left (le_max_left _ _) base
  have hle_in : base + inEpochPeakWords V w N_new n st.dict o ≤
      base + stepExactPeakWords V w st.cap st.dict o :=
    hpeak_eq ▸ Nat.add_le_add_left (le_max_right _ _) base
  have hev' : EpochValid U (Dictionary.dom (st.step V o).dict).card N_new :=
    hst'_cap ▸ (epochAnchorInv_step hrep.compacted_rep.pos_U hanc hval).1
  obtain ⟨zMid, T_mig, hex_mig, hmid_all, hcost_mig⟩ :=
    migrateActiveCode_execRCodeDist hx hn hanc.1 hfr (hfit_peak.of_le hle_m) hsplit hbase
  obtain ⟨hn_le, _, hNU⟩ := epochValid_iff_capacity_bounds.mp hanc.1
  have hev_tc : EpochValid U n N_new := epochValid_targetCap (hn_le.trans hNU)
  choose zFin stepsOp hop_spec using fun θ_new : QuotHashSeed U N_new => by
    obtain ⟨hb, hzf, hsp, hb_reg, ht_eq, hu_eq, hv_eq, _⟩ := hmid_all θ_new
    exact inEpochOpCode_rename_active_demonicExec o hb hn hev_tc ⟨hval, hev'⟩ hzf hsp hb_reg
      (harg.congr ht_eq hu_eq hv_eq) (hfit_peak.of_le hle_in)
  set μ_u := PMF.uniformOfFintype (QuotHashSeed U N_new)
  let extMid (y : RData rResize) : QuotHashSeed U N_new :=
    ReducedKWise.extractSeed (base + epochHdrWords) (qBits U N_new) (hashB N_new)
      (totalMicroBits N_new) 3 y.mem
  have hext_id (θ_new : QuotHashSeed U N_new) : extMid (zMid θ_new) = θ_new :=
    ReducedKWise.extractSeed_of_seedRep (hmid_all θ_new).2.2.1.hash_rep.2
  have hex_seq : ExecRCodeDist w (.seq migrateActiveCode (inEpochOpCode.rename epochEmb)) x
      (μ_u.map zFin) (T_mig + ∑' θ_new, μ_u θ_new * ((stepsOp θ_new : ℕ) : ℝ≥0∞))
      (base + stepExactPeakWords V w st.cap st.dict o) := by
    have hseq := (hex_mig.mono_peak hle_m).seq (μ₂ := fun y => PMF.pure (zFin (extMid y)))
      (T₂ := fun y => ((stepsOp (extMid y) : ℕ) : ℝ≥0∞)) fun y hy => by
        rw [PMF.mem_support_map_iff] at hy; obtain ⟨θ_new, _, rfl⟩ := hy
        rw [hext_id θ_new]
        exact (ExecRCodeDist.of_demonicExec (hop_spec θ_new).1).mono_peak hle_in
    refine hseq.congr_dist ?_ (le_of_eq ?_)
    · change (μ_u.map zMid).map (zFin ∘ extMid) = _
      rw [PMF.map_comp]
      exact congrArg (μ_u.map ·) (funext fun θ_new => congrArg zFin (hext_id θ_new))
    · rw [Cslib.Probability.PMF.tsum_map_mul]
      exact congrArg (T_mig + ·) (tsum_congr fun θ_new => by rw [hext_id θ_new])
  obtain ⟨hn_N_new, _, hN_new_U⟩ := epochValid_iff_capacity_bounds.mp hev_tc
  have hop_expect :
      (∑' θ_new, μ_u θ_new * ((stepsOp θ_new : ℕ) : ℝ≥0∞)) +
        (∑' θ_new, μ_u θ_new * (inEpochPotential U w N_new base (zFin θ_new) : ℝ≥0∞)) ≤
      (∑' θ_new, μ_u θ_new * (inEpochPotential U w N_new base (zMid θ_new) : ℝ≥0∞)) +
        (inEpochCharge : ℝ≥0∞) := by
    rw [← tsum_add]; simp_rw [← mul_add]
    refine (tsum_mul_le_of_le μ_u (B := inEpochBaseCharge) (c := 12 * inEpochFactor)
      (g := fun θ_new => inEpochPotential U w N_new base (zMid θ_new)) (fun θ_new _ => ?_)
      (tsum_uniform_probeExcess_reducedPolyHash_le_five hN_new_U (Dictionary.dom st.dict) (opKey o)
        (Finset.card_erase_le.trans hn_N_new))).trans_eq (by unfold inEpochCharge; push_cast; ring)
    have hc := (Nat.cast_le (α := ℝ≥0∞)).mpr (hop_spec θ_new).2.2.2.2.2.2.2
    push_cast at hc; exact hc.trans_eq (add_assoc _ _ _)
  refine .of_uniform hst'_cap hcap_ne hev' hex_seq (fun θ_new => ?_) ?_
  · obtain ⟨_, hdec, hzb, hzf, hsp_fin, hzb_reg, hbel_fin, _⟩ := hop_spec θ_new
    exact ⟨hzb, hzf, hst'_init ▸ hsp_fin, hzb_reg, hdec, fun addr haddr =>
      (hbel_fin addr haddr).trans (((hmid_all θ_new).2.2.2.2.2.2.2 addr haddr).trans
        (congrFun hmem addr))⟩
  · have hmig_le_pot : ((migLinearFactor * n : ℕ) : ℝ≥0∞) ≤
        (resizablePotential U w st.cap n st.initCount base x₀ : ℝ≥0∞) :=
      Nat.cast_le.mpr <| ((Nat.mul_le_mul_left _ (hdist_rel hanc)).trans_eq (by ring)).trans
        (Nat.le_add_left _ _)
    set d := Nat.dist (Dictionary.dom (st.step V o).dict).card (st.step V o).initCount
    have hrem_le : (overhead : ℝ≥0∞) + (inEpochCharge : ℝ≥0∞) +
        (((2 * migLinearFactor) * d : ℕ) : ℝ≥0∞) ≤ (resizableBaseCharge : ℝ≥0∞) := by
      have hd : d ≤ 1 := by
        dsimp only [d]; rw [hst'_init, Nat.dist_comm]; exact card_dom_step_dist_le_one V st.dict o
      have hmul : (2 * migLinearFactor) * d ≤ 2 * migLinearFactor := by
        simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2 * migLinearFactor) hd
      exact_mod_cast (by unfold resizableBaseCharge; omega :
        overhead + inEpochCharge + (2 * migLinearFactor) * d ≤ resizableBaseCharge)
    set E_mid := ∑' θ_new, μ_u θ_new * (inEpochPotential U w N_new base (zMid θ_new) : ℝ≥0∞)
    set E_op := ∑' θ_new, μ_u θ_new * ((stepsOp θ_new : ℕ) : ℝ≥0∞)
    set E_fin := ∑' θ_new, μ_u θ_new * (inEpochPotential U w N_new base (zFin θ_new) : ℝ≥0∞)
    set D : ℝ≥0∞ := (((2 * migLinearFactor) * d : ℕ) : ℝ≥0∞)
    calc ((overhead : ℝ≥0∞) + (T_mig + E_op)) + (E_fin + D)
        = T_mig + (E_op + E_fin) + ((overhead : ℝ≥0∞) + D) := by ring
      _ ≤ T_mig + (E_mid + (inEpochCharge : ℝ≥0∞)) + ((overhead : ℝ≥0∞) + D) := by
          gcongr T_mig + ?_ + _
      _ = (T_mig + E_mid) + ((overhead : ℝ≥0∞) + (inEpochCharge : ℝ≥0∞) + D) := by ring
      _ ≤ _ := add_le_add (hcost_mig.trans hmig_le_pot) hrem_le

/-- An active step that keeps the epoch runs `inEpochOpCode.rename epochEmb` from a state `x` that
differs from the entry state `x₀` only in its registers. -/
private theorem StepCert.inEpoch {U V w base overhead : ℕ}
    {st : EpochState U} {ls : LatentSeed U} (o : Dynamic.Op U) {x₀ x : RData rResize}
    (hkeep : KeepingStep V w st o) (hrep : EpochRep U V w base st ls x₀)
    (hanc : EpochAnchorInv U (Dictionary.dom st.dict).card st.cap st.initCount)
    (hval : (Dynamic.spec U V U).valid st.dict o) (hn : 0 < (Dictionary.dom st.dict).card)
    (ha : StepCert.RegAgree w o base x₀ x)
    (hfit_peak : Fits w (base + stepExactPeakWords V w st.cap st.dict o))
    (h_ov : overhead ≤ 25) :
    StepCert U V w base st ls o x₀ overhead (inEpochOpCode.rename epochEmb) x := by
  obtain ⟨hx, hmem, hfr_eq, hbase, harg⟩ := ha
  obtain ⟨hpeak_eq, hcap_same, hinit_same⟩ := hkeep
  have hev' : EpochValid U (Dictionary.dom (st.step V o).dict).card st.cap :=
    hcap_same ▸ (epochAnchorInv_step hrep.compacted_rep.pos_U hanc hval).1
  obtain ⟨z, stepsOp, hex, hdec, hzb, hzf, hsplit_z, hz_base, hbel_z, hcost⟩ :=
    inEpochOpCode_rename_active_demonicExec o hx hn hanc.1 ⟨hval, hev'⟩
      (hfr_eq.trans hrep.compacted_rep.frontier_eq) (hmem ▸ hfr_eq ▸ hrep.active_split hn)
      hbase harg (hpeak_eq ▸ hfit_peak)
  refine .of_pure ⟨ls, z, ((Dynamic.spec U V U).stepFn st.dict o).2⟩ (by rwa [hpeak_eq])
    ⟨hrep.cap_eq.trans hcap_same.symm,
      by rw [hcap_same, hinit_same]; exact compactedRep_of_split hzb hzf hev' hsplit_z,
      hz_base, fun _ => by rw [hcap_same, hinit_same]; exact hsplit_z⟩
    rfl hdec (fun addr haddr => (hbel_z addr haddr).trans (congrFun hmem addr))
    (fun _ => ⟨hcap_same, hn, rfl⟩) ?_
  rw [hcap_same, hinit_same, ite_eq_left hn]
  dsimp only
  have hd_step : Nat.dist (Dictionary.dom (st.step V o).dict).card st.initCount ≤
      Nat.dist (Dictionary.dom st.dict).card st.initCount + 1 :=
    (Nat.dist.triangle_inequality _ (Dictionary.dom st.dict).card st.initCount).trans (by
      rw [Nat.dist_comm _ (Dictionary.dom st.dict).card, Nat.add_comm _ 1]
      exact Nat.add_le_add_right (card_dom_step_dist_le_one V st.dict o) _)
  have hd_mul : (2 * migLinearFactor) *
      Nat.dist (Dictionary.dom (st.step V o).dict).card st.initCount ≤
      (2 * migLinearFactor) * Nat.dist (Dictionary.dom st.dict).card st.initCount +
        2 * migLinearFactor :=
    (Nat.mul_le_mul_left _ hd_step).trans_eq (by ring)
  unfold resizablePotential
  have hpot_x : inEpochPotential U w st.cap base x = inEpochPotential U w st.cap base x₀ := by
    unfold inEpochPotential; rw [hmem]
  rw [← hpot_x]
  unfold resizableBaseCharge inEpochCharge
  omega

/-- **Pointwise Distributional Step Certificate (`resizableOpCode_step_pointwise`):**
From any state `(ls, x)` satisfying `EpochRep U V w base st ls x` and `resizableArgMatch o x.regs`,
`resizableOpCode` executes under `ExecRCodeDist` within `base + stepExactPeakWords`, establishes
`EpochRep` for `st' = st.step V o`, either resamples a uniform `QuotHashSeed U st'.cap` or preserves
`ls` identically, and satisfies the potential-amortized bound with `probeExcess`. -/
theorem resizableOpCode_step_pointwise {U V w base : ℕ}
    {st : EpochState U} {ls : LatentSeed U} (o : Dynamic.Op U) {x : RData rResize}
    (hanc : EpochAnchorInv U (Dictionary.dom st.dict).card st.cap st.initCount)
    (hrep : EpochRep U V w base st ls x)
    (hval : (Dynamic.spec U V U).valid st.dict o)
    (harg : resizableArgMatch o x.regs)
    (hfit_peak : Fits w (base + stepExactPeakWords V w st.cap st.dict o)) :
    let n := (Dictionary.dom st.dict).card
    let st' := st.step V o
    let n' := (Dictionary.dom st'.dict).card
    let L_peak := base + stepExactPeakWords V w st.cap st.dict o
    let θ := ls.seedAt st.cap
    ∃ (μ_out : PMF (StepROutcome (LatentSeed U) o.Result rResize)) (T_out : ℝ≥0∞),
      ExecRCodeDist w resizableOpCode x (μ_out.map StepROutcome.data) T_out L_peak ∧
      (∀ q ∈ μ_out.support,
        EpochRep U V w base st' q.latent q.data ∧
        q.result = ((Dynamic.spec U V U).stepFn st.dict o).2 ∧
        resizableDecode o q.data.regs = some q.result ∧
        (∀ addr < base, q.data.mem addr = x.mem addr)) ∧
      (0 < n' →
        if st'.cap = st.cap then
          0 < n ∧ μ_out.map (fun q => q.latent.seedAt st.cap) = PMF.pure θ
        else
          μ_out.map (fun q => q.latent.seedAt st'.cap) =
            PMF.uniformOfFintype (QuotHashSeed U st'.cap)) ∧
      T_out + (∑' q, μ_out q *
          (resizablePotential U w st'.cap n' st'.initCount base q.data : ℝ≥0∞)) ≤
        (resizablePotential U w st.cap n st.initCount base x : ℝ≥0∞) +
          ((resizableBaseCharge : ℝ≥0∞) +
            if 0 < n then
              (12 * inEpochFactor : ℝ≥0∞) *
                (probeExcess st.cap (qStage1 U st.cap θ.1) (polyStage2 U st.cap) θ.2
                  (Dictionary.dom st.dict) (opKey o) : ℝ≥0∞)
            else 0) := by
  suffices h : StepCert U V w base st ls o x 0 resizableOpCode x by
    obtain ⟨μ, T, hex, hout, hseed, hcost⟩ := h
    exact ⟨μ, T, hex, hout, hseed, by simpa only [Nat.cast_zero, zero_add] using hcost⟩
  set n := (Dictionary.dom st.dict).card with hn_def
  set L_peak := base + stepExactPeakWords V w st.cap st.dict o
  have hx : x.Bounded w := hrep.compacted_rep.bounded
  have hfr : x.frontier = base + compactedEpochWords U V w st.cap n :=
    hrep.compacted_rep.frontier_eq
  have hhdr : RootHeaderValid U V w st.cap n st.initCount base x.mem :=
    hrep.compacted_rep.root_hdr
  have h8 := eight_le_compactedEpochWords U V w st.cap n
  have hfit6 : Fits w 6 := hx.frontier_fits.of_le (by rw [hfr]; omega)
  have hN0_of : n = 0 → st.cap = 0 := fun hn0 => (hanc.1.resolve_right (by omega)).2
  have hL_x : x.frontier ≤ L_peak := by
    have hmig (hn0 : n ≠ 0) :
        compactedEpochWords U V w st.cap n ≤ migratePeakWords U V w st.cap n := by
      have := le_max_left (compactedItemWords U V w st.cap n)
        (compactedItemWords U V w (targetCap U n) n)
      unfold compactedEpochWords migratePeakWords migrateArenaWords
      rw [ite_eq_right hn0]
      omega
    rw [hfr]
    refine Nat.add_le_add_left ?_ base
    cases o <;> dsimp only [stepExactPeakWords]
    · exact compactedEpochWords_mono (le_max_left _ _)
    · split_ifs with hn0 hm
      · rw [hN0_of hn0, show n = 0 from hn0]; exact eight_le_compactedEpochWords U V w _ 1
      · exact (hmig hn0).trans (le_max_left _ _)
      · exact compactedEpochWords_mono (le_max_left _ _)
    · split_ifs with hn0 hn1 hm
      · rw [hN0_of hn0, show n = 0 from hn0]
      · rw [show n = 1 from hn1]
      · exact (hmig hn0).trans (le_max_left _ _)
      · exact compactedEpochWords_mono (le_max_left _ _)
  -- Prefix: `loadAtOffCode mBase mCnt mCur 6; mZero := 0; mOne := 1` (5 steps)
  have ha₀ : StepCert.RegAgree w o base x x := ⟨hx, rfl, rfl, hrep.base_reg_eq, harg⟩
  refine .loadAtOff ha₀ hL_x hfit6 (by rw [hfr]; omega) hhdr.hdr_n (by decide) fun ha₁ =>
    .const ha₁ hL_x (fits_zero w) (by decide) fun ha₁' =>
    .const ha₁' hL_x (hfit6.of_le (by decide)) (by decide) fun ha₂ => ?_
  set x₂ := (((x.set mCur (base + 6)).set mCnt n).set mZero 0).set mOne 1
  obtain ⟨hx₂_cnt, hx₂_z, hx₂_o⟩ : x₂.regs mCnt = n ∧ x₂.regs mZero = 0 ∧ x₂.regs mOne = 1 := by
    simp only [x₂, StepCert.set_regs_mReg, Fin.reduceEq, ↓reduceIte, and_self]
  by_cases hn0 : n = 0
  · refine .branch_pos (by simp only [Cond.holds_eq, RData.toData_regs, hx₂_cnt, hx₂_z, hn0]) ?_
    have hN0 := hN0_of hn0
    have hinit0 : st.initCount = 0 := hanc.2.2.1.mp hn0
    have hs_emp : st.dict = Dictionary.empty U := dict_eq_empty_of_card_zero hn0
    have hfr8 : x.frontier = base + 8 := by
      rw [hfr, hN0, hn0]; unfold compactedEpochWords rootHdrWords; simp only [ite_true]
    have hhdr0 : RootHeaderValid U V w 0 0 0 base x.mem := by
      simpa only [hN0, hn0, hinit0] using hhdr
    refine .dispatchOp ha₂.2.2.2.2 hx₂_z hx₂_o ?_ ?_ ?_
    · rintro u rfl
      refine .const ha₂ hL_x (fits_zero w) (by decide) fun ha₃ =>
        .of_empty ⟨ls, _, none⟩ (RDemonicExec.const hL_x (fits_zero w)) hs_emp hN0 hinit0
          (hrep.cap_eq.trans hN0) (compactedRep_empty (ha₃.1.set (fits_zero w)) hfr8 hhdr0)
          ((ha₃.set (fits_zero w) (by decide)).2.2.2.1)
          (by change none = st.dict u; rw [hs_emp]; rfl)
          (by simp only [resizableDecode, decode, Function.comp_apply, RData.set_regs,
                Function.update_apply, epochEmb_rOutTag, mReg_inj, Fin.reduceEq, ↓reduceIte])
          (fun _ _ => rfl) (by unfold resizableBaseCharge; omega)
    · rintro u v rfl
      have hle_ins : base + compactedEpochWords U V w (targetCap U 1) 1 ≤ L_peak := by
        simp only [L_peak, stepExactPeakWords, ← hn_def, hn0, ↓reduceIte, le_rfl]
      obtain ⟨zOf, T_init, hex_init, hinit_all, hcost_init⟩ :=
        initFirstEpochCode_execRCodeDist u v ha₂.1 hfr8 hhdr0 hval.2
          (hfit_peak.of_le hle_ins) ha₂.2.2.2.1 ha₂.2.2.2.2.2.1 ha₂.2.2.2.2.2.2
      obtain ⟨hst'_cap, hst'_init⟩ : (st.step V (.insert u v)).cap = targetCap U 1 ∧
          (st.step V (.insert u v)).initCount = 1 := by
        simp only [EpochState.step, nextEpochCap, nextEpochInit, ← hn_def, hn0, ↓reduceIte,
          and_self]
      have hn'1 : (Dictionary.dom (st.step V (.insert u v)).dict).card = 1 :=
        card_dom_insert_of_card_zero hn0 u v
      refine .of_uniform hst'_cap
        (by rw [hst'_cap, hN0, targetCap_eq_min]; have := hhdr.pos_U; omega)
        (by rw [hn'1]; exact epochValid_targetCap hhdr.pos_U) (hex_init.mono_peak hle_ins)
        (fun θ' => by
          obtain ⟨hzb, hzf, hsp, hzb_reg, hbel⟩ := hinit_all θ'
          exact ⟨hzb, hn'1.symm ▸ hzf,
            by rw [hst'_init, hn'1]
               dsimp only [EpochState.step, Dynamic.spec, StateTransitionSpec.stepFn, Dynamic.step]
               rw [hs_emp]; exact hsp, hzb_reg, rfl, hbel⟩) ?_
      rw [hn'1, hst'_init, Nat.dist_self, Nat.mul_zero, Nat.cast_zero, add_zero, hN0, ← hn_def, hn0,
        hinit0, resizablePotential_zero, Nat.cast_zero, zero_add (resizableBaseCharge : ℝ≥0∞)]
      have hk : ((0 + 3 + 1 + 1 + 1 + 3 : ℕ) : ℝ≥0∞) ≤ 10 := by norm_num
      exact le_of_eq_of_le (by ring) ((add_le_add hcost_init hk).trans
        (by exact_mod_cast (by unfold resizableBaseCharge; omega :
          initFirstCharge + 10 ≤ resizableBaseCharge)))
    · rintro u rfl
      exact .of_empty ⟨ls, _, ()⟩ (RDemonicExec.copy (d := mZero) (s := mZero) hL_x)
        (by dsimp only [EpochState.step, Dynamic.spec, StateTransitionSpec.stepFn, Dynamic.step]
            rw [hs_emp]; exact Function.update_eq_self_iff.mpr rfl)
        (by simp only [EpochState.step, nextEpochCap, ← hn_def, hn0, ↓reduceIte])
        (by simp only [EpochState.step, nextEpochInit, ← hn_def, hn0, ↓reduceIte])
        (hrep.cap_eq.trans hN0) (compactedRep_empty (ha₂.1.set (ha₂.1.regs_fits mZero)) hfr8 hhdr0)
        ((ha₂.set (ha₂.1.regs_fits mZero) (by decide)).2.2.2.1)
        rfl rfl (fun _ _ => rfl) (by unfold resizableBaseCharge; omega)
  · have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero hn0
    refine .branch_neg
        (mt Cond.holds_eq.mp (by rw [RData.toData_regs, hx₂_cnt, hx₂_z]; exact hn0)) <|
      .dispatchOp ha₂.2.2.2.2 hx₂_z hx₂_o ?_ ?_ ?_
    · rintro u rfl
      exact .inEpoch (.query u) ⟨rfl, rfl, rfl⟩ hrep hanc hval hn_pos ha₂ hfit_peak (by decide)
    · rintro u v rfl
      refine .loadAtOff ha₂ hL_x (hfit6.of_le (by decide)) (by rw [hfr]; omega) hhdr.hdr_N
          (by decide) fun ha₃ =>
        .loadAtOff ha₃ hL_x (fits_zero w) (by rw [hfr]; omega) hhdr.hdr_U (by decide) fun ha₄ => ?_
      set x₄ := (((x₂.set mCur (base + 5)).set mNNew st.cap).set mCur (base + 0)).set mTmpA (U - 1)
      obtain ⟨hcnt4, hnn4, hu14⟩ :
          x₄.regs mCnt = n ∧ x₄.regs mNNew = st.cap ∧ x₄.regs mTmpA = U - 1 := by
        simp only [x₄, StepCert.set_regs_mReg, Fin.reduceEq, ↓reduceIte, hx₂_cnt, and_self]
      by_cases hmig : n = st.cap ∧ st.cap < U
      · exact .branch_pos (Cond.holds_eq.mpr (by rw [RData.toData_regs, hcnt4, hnn4, hmig.1])) <|
          .branch_neg (mt Cond.holds_lt.mp (by rw [RData.toData_regs, hu14, hnn4]; omega)) <|
          exec_migrate_then_inEpoch (.insert u v) (.insert hn0 hmig) hrep hanc hval hn_pos ha₄
            hfit_peak (by decide)
      · have hleaf (k : ℕ) (hk : k ≤ 25) :=
          StepCert.inEpoch (overhead := k) (.insert u v) (.insert hn0 hmig) hrep hanc hval hn_pos
            ha₄ hfit_peak hk
        by_cases hn_eq : n = st.cap
        · exact .branch_pos (Cond.holds_eq.mpr (by rw [RData.toData_regs, hcnt4, hnn4, hn_eq])) <|
            .branch_pos (Cond.holds_lt.mpr (by rw [RData.toData_regs, hu14, hnn4]; omega)) <|
            hleaf _ (by decide)
        · exact .branch_neg
              (mt Cond.holds_eq.mp (by rw [RData.toData_regs, hcnt4, hnn4]; exact hn_eq)) <|
            hleaf _ (by decide)
    · rintro u rfl
      by_cases hn1 : n = 1
      · refine .branch_pos (Cond.holds_eq.mpr (by rw [RData.toData_regs, hx₂_cnt, hx₂_o, hn1])) ?_
        have hpeak_d1 : base + stepExactPeakWords V w st.cap st.dict (.delete u) = x.frontier := by
          dsimp only [stepExactPeakWords]
          rw [← hn_def, ite_eq_right hn0, ite_eq_left hn1, hfr, hn1]
        obtain ⟨z, steps_d1, hex_d1, hzb, hz_base, hbel_z, hd1_cases⟩ :=
          deleteLastOneCode_demonicExec u ha₂.1 (hn1 ▸ hanc.1)
            (by change x.frontier = _; rw [hfr, hn1])
            (by rw [← hn1]; exact hrep.active_split hn_pos)
            ha₂.2.2.2.1 ha₂.2.2.2.2.2
        replace hex_d1 := hpeak_d1.symm ▸ hex_d1
        have hle_b_nat : 12 + steps_d1 ≤ resizableBaseCharge := by
          have : steps_d1 ≤ deleteLastOneCharge := by
            split_ifs at hd1_cases <;> [exact hd1_cases.2.2; exact hd1_cases.2.2.2.2]
          unfold resizableBaseCharge; omega
        by_cases hsome : (st.dict u).isSome
        · rw [ite_eq_left hsome] at hd1_cases
          have hst0 : (st.step V (.delete u)).cap = 0 ∧ (st.step V (.delete u)).initCount = 0 := by
            simp only [EpochState.step, nextEpochCap, nextEpochInit, ← hn_def, hn1, hsome,
              ↓reduceIte, ite_self, and_self]
          exact .of_empty ⟨LatentSeed.empty U, z, ()⟩ hex_d1 hd1_cases.1 hst0.1 hst0.2
            rfl hd1_cases.2.1 hz_base rfl rfl hbel_z hle_b_nat
        · rw [ite_eq_right hsome] at hd1_cases
          obtain ⟨hs_same, hzf_same, hsplit_z, hpot_eq, _⟩ := hd1_cases
          have hst'_eq : st.step V (.delete u) = st := by
            cases st; dsimp only [EpochState.step, nextEpochCap, nextEpochInit]
            rw [← hn_def, ite_eq_right hn0, ite_eq_left hn1, ite_eq_right hsome,
              ite_eq_right hn0, ite_eq_left hn1, ite_eq_right hsome]
            exact congrArg (EpochState.mk · _ _) hs_same
          refine .of_pure ⟨ls, z, ()⟩ hex_d1 (by
              rw [hst'_eq]
              exact ⟨hrep.cap_eq,
                by rw [← hn_def, hn1]
                   exact compactedRep_of_split hzb hzf_same (hn1 ▸ hanc.1) hsplit_z,
                hz_base, fun _ => by rw [← hn_def, hn1]; exact hsplit_z⟩) rfl rfl hbel_z
            (fun _ => ⟨congrArg EpochState.cap hst'_eq, hn_pos, rfl⟩) ?_
          rw [hst'_eq]; unfold resizablePotential; dsimp only
          have hpot_x2 : inEpochPotential U w st.cap base x₂ =
              inEpochPotential U w st.cap base x := rfl
          rw [hpot_eq, hpot_x2]; omega
      · refine .branch_neg
            (mt Cond.holds_eq.mp (by rw [RData.toData_regs, hx₂_cnt, hx₂_o]; exact hn1)) ?_
        obtain ⟨-, hn_le_cap, -, hcap_le_U⟩ := hanc.1.resolve_left fun h => hn0 h.1
        refine .loadAtOff ha₂ hL_x (hfit6.of_le (by decide)) (by rw [hfr]; omega) hhdr.hdr_N
            (by decide) fun ha₃ =>
          .exactBin ha₃ hL_x (v := n - 1)
            (by simp only [BinOp.evalExact, StepCert.set_regs_mReg, Fin.reduceEq, ↓reduceIte,
                  hx₂_cnt, hx₂_o, show 1 ≤ n by omega])
            (hhdr.fits_U.of_le (by omega)) (by decide) fun ha₄ =>
          .exactBin ha₄ hL_x (v := st.cap - 1)
            (by simp only [BinOp.evalExact, StepCert.set_regs_mReg, Fin.reduceEq, ↓reduceIte,
                  hx₂_o, show 1 ≤ st.cap by omega])
            (hhdr.fits_U.of_le (by omega)) (by decide) fun ha₅ =>
          .const ha₅ hL_x (hfit6.of_le (by decide)) (by decide) fun ha₆ =>
          .exactBin ha₆ hL_x (v := (st.cap - 1) / 4)
            (by change some (_ >>> _) = some _
                simp only [StepCert.set_regs_mReg, Fin.reduceEq, ↓reduceIte,
                  Nat.shiftRight_eq_div_pow, Nat.reducePow])
            (hhdr.fits_U.of_le (by omega)) (by decide) fun ha₇ => ?_
        set x₇ := (((((x₂.set mCur (base + 5)).set mNNew st.cap).set
          mTmpA (n - 1)).set mTmpB (st.cap - 1)).set mCur 2).set mTmpB ((st.cap - 1) / 4)
        obtain ⟨hta7, htb7⟩ : x₇.regs mTmpA = n - 1 ∧ x₇.regs mTmpB = (st.cap - 1) / 4 := by
          simp only [x₇, StepCert.set_regs_mReg, Fin.reduceEq, ↓reduceIte, and_self]
        by_cases hmig : 4 * (n - 1) < st.cap
        · exact .branch_neg
              (mt Cond.holds_lt.mp (by rw [RData.toData_regs, htb7, hta7]; omega)) <|
            exec_migrate_then_inEpoch (.delete u) (.delete hn0 hn1 hmig) hrep hanc hval hn_pos
              ha₇ hfit_peak (by decide)
        · exact .branch_pos (Cond.holds_lt.mpr (by rw [RData.toData_regs, htb7, hta7]; omega)) <|
            .inEpoch (.delete u) (.delete hn0 hn1 hmig) hrep hanc hval hn_pos
              ha₇ hfit_peak (by decide)

/-! ## Section 5: Multi-Step Trajectory-Relative Expected Amortized Execution -/

/-- Exact resting word footprint above `base` after executing `prefOps` from `EpochState.empty U`.
-/
@[expose]
def epochSpaceBound (U V w : ℕ) (prefOps : List (Dynamic.Op U)) : ℕ :=
  let st := EpochState.run V (EpochState.empty U) prefOps
  compactedEpochWords U V w st.cap (Dictionary.dom st.dict).card

/-- Exact stepwise peak word footprint above `base` on `o` after executing `prefOps` from
`EpochState.empty U`. -/
@[expose]
def epochPeakSpaceBound (U V w : ℕ) (prefOps : List (Dynamic.Op U)) (o : Dynamic.Op U) : ℕ :=
  let st := EpochState.run V (EpochState.empty U) prefOps
  stepExactPeakWords V w st.cap st.dict o

@[simp]
theorem epochSpaceBound_nil (U V w : ℕ) :
    epochSpaceBound U V w [] = 8 := by
  simp [epochSpaceBound, EpochState.run, EpochState.empty, compactedEpochWords, rootHdrWords]

/-- `ObliviousPeakFits` with `epochPeakSpaceBound` is equivalent to `ReachedEpochsFit`. -/
theorem obliviousPeakFits_iff_reachedEpochsFit {U V w base : ℕ}
    (prefOps remOps : List (Dynamic.Op U)) :
    ObliviousPeakFits w base (epochPeakSpaceBound U V w) prefOps remOps ↔
      ReachedEpochsFit V w base (EpochState.run V (EpochState.empty U) prefOps) remOps := by
  induction remOps generalizing prefOps with
  | nil => simp
  | cons o os ih =>
    rw [obliviousPeakFits_cons, reachedEpochsFit_cons, ih (prefOps ++ [o]),
      EpochState.run_append, EpochState.run_cons, EpochState.run_nil]
    rfl

theorem epochAnchorInv_run {U V : ℕ} (hU_pos : 0 < U) {st : EpochState U}
    {ops : List (Dynamic.Op U)}
    (hanc : EpochAnchorInv U (Dictionary.dom st.dict).card st.cap st.initCount)
    (hvh : (Dynamic.spec U V U).ValidHistory st.dict ops) :
    let st' := EpochState.run V st ops
    EpochAnchorInv U (Dictionary.dom st'.dict).card st'.cap st'.initCount := by
  induction ops generalizing st with
  | nil => exact hanc
  | cons o os ih =>
    exact ih (epochAnchorInv_step hU_pos hanc hvh.1) hvh.2

/-- Distributional sequence invariant on `ν : PMF (SeqROutcome (LatentSeed U) Dynamic.Op.Result
rResize)` after executing a prefix reaching `st : EpochState U` with canonical output trace
`out_pref` and initial caller memory `mem₀`:
1. Every `t ∈ ν.support` satisfies `EpochRep U V w base st t.latent t.data`, `t.transcript =
   out_pref`, and `∀ addr < base, t.data.mem addr = mem₀ addr`;
2. Whenever `0 < (Dictionary.dom st.dict).card`, the marginal of `t.latent.seedAt st.cap` under `ν`
   is uniform (`PMF.uniformOfFintype (QuotHashSeed U st.cap)`). -/
@[expose]
def EpochSeqInv {U : ℕ} (V w base : ℕ) (st : EpochState U)
    (out_pref : List (Sigma (Dynamic.Op.Result (U := U)))) (mem₀ : ℕ → ℕ)
    (ν : PMF (SeqROutcome (LatentSeed U) (Dynamic.Op.Result (U := U)) rResize)) : Prop :=
  (∀ t ∈ ν.support,
    EpochRep U V w base st t.latent t.data ∧
    t.transcript = out_pref ∧
    (∀ addr < base, t.data.mem addr = mem₀ addr)) ∧
  (0 < (Dictionary.dom st.dict).card →
    ν.map (fun t => t.latent.seedAt st.cap) = PMF.uniformOfFintype (QuotHashSeed U st.cap))

/-- **Single-Step Expected Amortized Bound (`resizableOpCode_step_expected_amortized`):**
From any sequence distribution `ν` satisfying `EpochSeqInv V w base st out_pref mem₀ ν`, executing
one admissible operation `o` via `P.code = resizableOpCode` preserves `EpochSeqInv` at
`st' = st.step V o` and pays expected instruction cost plus expected potential change at most
`resizableCharge = O(1)`. -/
theorem resizableOpCode_step_expected_amortized {U V w base k_init : ℕ}
    (P : Cslib.DataStructure.WordRAM.Resizable.SubroutineCode .exact rResize k_init)
    (hP_base : P.baseReg = mBase) (hP_in : P.input = resizableInput)
    (hP_code : P.code = resizableOpCode)
    {st : EpochState U} {out_pref : List (Sigma (Dynamic.Op.Result (U := U)))}
    {mem₀ : ℕ → ℕ}
    {ν : PMF (SeqROutcome (LatentSeed U) (Dynamic.Op.Result (U := U)) rResize)}
    (o : Dynamic.Op U)
    (hw2 : Fits w 2) (hU : Fits w U) (hV : V ≤ 2 ^ w)
    (hanc : EpochAnchorInv U (Dictionary.dom st.dict).card st.cap st.initCount)
    (hval : (Dynamic.spec U V U).valid st.dict o)
    (hfit_peak : Fits w (base + stepExactPeakWords V w st.cap st.dict o))
    (hinv : EpochSeqInv V w base st out_pref mem₀ ν) :
    let n := (Dictionary.dom st.dict).card
    let st' := st.step V o
    let n' := (Dictionary.dom st'.dict).card
    let a := ((Dynamic.spec U V U).stepFn st.dict o).2
    ∃ (μ_step : SeqROutcome (LatentSeed U) (Dynamic.Op.Result (U := U)) rResize →
        PMF (StepROutcome (LatentSeed U) o.Result rResize))
      (T_step : SeqROutcome (LatentSeed U) (Dynamic.Op.Result (U := U)) rResize → ℝ≥0∞),
      (∀ t ∈ ν.support,
        t.data.Bounded w ∧
        (∀ i, P.input i = true → Fits w (resizableEncode o i)) ∧
        (P.prepare resizableEncode o t.data).Bounded w ∧
        ExecRCodeDist w P.code (P.prepare resizableEncode o t.data)
          ((μ_step t).map StepROutcome.data) (T_step t)
          (base + stepExactPeakWords V w st.cap st.dict o) ∧
        ∀ q ∈ (μ_step t).support,
          q.data.Bounded w ∧
          (base ≤ q.data.frontier ∧
            q.data.frontier = base + compactedEpochWords U V w st'.cap n' ∧
            q.data.regs P.baseReg = base) ∧
          resizableDecode o q.data.regs = some q.result ∧
          (∀ addr < base, q.data.mem addr = t.data.mem addr)) ∧
      EpochSeqInv V w base st' (out_pref ++ [⟨o, a⟩]) mem₀
        (ν.bind fun t => (μ_step t).map (t.appendStep o)) ∧
      (∑' t, ν t * T_step t) +
          (∑' q_seq, (ν.bind fun t => (μ_step t).map (t.appendStep o)) q_seq *
            (resizablePotential U w st'.cap n' st'.initCount base q_seq.data : ℝ≥0∞)) ≤
        (∑' t, ν t * (resizablePotential U w st.cap n st.initCount base t.data : ℝ≥0∞)) +
          (resizableCharge : ℝ≥0∞) := by
  classical
  intro n st' n' a
  have hfit_in : ∀ i, P.input i = true → Fits w (resizableEncode o i) := by
    rw [hP_in]; exact fits_resizableEncode hw2 hU hV hval
  have hprep_eq (t : SeqROutcome (LatentSeed U) (Dynamic.Op.Result (U := U)) rResize) :
      P.prepare resizableEncode o t.data =
        ⟨fun i => if resizableInput i then resizableEncode o i else t.data.regs i,
          t.data.mem, t.data.frontier⟩ := by
    unfold Cslib.DataStructure.WordRAM.Resizable.SubroutineCode.prepare
      Cslib.DataStructure.WordRAM.Resizable.SubroutineCode.prepareRegs
    rw [hP_in]
  have hpt_all (t : SeqROutcome (LatentSeed U) (Dynamic.Op.Result (U := U)) rResize)
      (ht : t ∈ ν.support) := by
    have hrep_t := (hinv.1 t ht).1
    have hbdd_prep := P.prepare_bounded hrep_t.compacted_rep.bounded hfit_in
    simpa only [] using resizableOpCode_step_pointwise o hanc
      (hprep_eq t ▸ hrep_t.prepare (hprep_eq t ▸ hbdd_prep)) hval
      (hprep_eq t ▸ resizableArgMatch_prepare o t.data.regs) hfit_peak
  have : Nonempty (PMF (StepROutcome (LatentSeed U) o.Result rResize)) :=
    ⟨PMF.pure ⟨LatentSeed.empty U, { regs := fun _ => 0, mem := fun _ => 0, frontier := 0 }, a⟩⟩
  choose! μ_step T_step hstep_spec using hpt_all
  refine ⟨μ_step, T_step, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro t ht
    have hbdd_t := (hinv.1 t ht).1.compacted_rep.bounded
    obtain ⟨hex, hout_all, _, _⟩ := hstep_spec t ht
    refine ⟨hbdd_t, hfit_in, P.prepare_bounded hbdd_t hfit_in, hP_code.symm ▸ hex, fun q hq => ?_⟩
    obtain ⟨hrep_q, _, hdec_q, hbel_q⟩ := hout_all q hq
    have hfr_q := hrep_q.compacted_rep.frontier_eq
    exact ⟨hrep_q.compacted_rep.bounded,
      ⟨hfr_q.symm ▸ Nat.le_add_right _ _, hfr_q, hP_base ▸ hrep_q.base_reg_eq⟩, hdec_q, hbel_q⟩
  · intro q_seq hq_seq
    rw [PMF.mem_support_bind_iff] at hq_seq; obtain ⟨t, ht, hq_map⟩ := hq_seq
    rw [PMF.mem_support_map_iff] at hq_map; obtain ⟨q, hq, rfl⟩ := hq_map
    obtain ⟨_, htr_t, hbel_t⟩ := hinv.1 t ht
    obtain ⟨hrep_q, hres_q, _, hbel_q⟩ := (hstep_spec t ht).2.1 q hq
    exact ⟨hrep_q, by simp only [SeqROutcome.appendStep, htr_t, hres_q]; rfl,
      fun addr hlt => (hbel_q addr hlt).trans (hbel_t addr hlt)⟩
  · intro hn'_pos
    rw [PMF.map_bind]
    simp_rw [PMF.map_comp]
    by_cases hcap : st'.cap = st.cap
    · obtain ⟨t₀, ht₀⟩ := ν.support_nonempty
      have hs₀ := (hstep_spec t₀ ht₀).2.2.1 hn'_pos
      rw [ite_eq_left hcap] at hs₀
      have htr : ∀ C, C = st.cap →
          (ν.bind fun t => (μ_step t).map fun q => q.latent.seedAt C) =
            PMF.uniformOfFintype (QuotHashSeed U C) := by
        rintro _ rfl
        rw [Cslib.Probability.PMF.bind_congr_on_support ν _
          (fun t => PMF.pure (t.latent.seedAt st.cap)) fun t ht => by
            have hst := (hstep_spec t ht).2.2.1 hn'_pos; rw [ite_eq_left hcap] at hst; exact hst.2]
        exact hinv.2 hs₀.1
      exact htr st'.cap hcap
    · rw [Cslib.Probability.PMF.bind_congr_on_support ν _
        (fun _ => PMF.uniformOfFintype (QuotHashSeed U st'.cap)) fun t ht => by
          have hst := (hstep_spec t ht).2.2.1 hn'_pos; rwa [ite_eq_right hcap] at hst,
        PMF.bind_const]
  · rw [Cslib.Probability.PMF.tsum_bind_mul]
    simp_rw [Cslib.Probability.PMF.tsum_map_mul]
    rw [← tsum_add]; simp_rw [← mul_add]
    let prFn (θ₀ : QuotHashSeed U st.cap) : ℝ≥0∞ :=
      (probeExcess st.cap (qStage1 U st.cap θ₀.1) (polyStage2 U st.cap) θ₀.2
        (Dictionary.dom st.dict) (opKey o) : ℝ≥0∞)
    have hpot_prep (t : SeqROutcome (LatentSeed U) (Dynamic.Op.Result (U := U)) rResize) :
        resizablePotential U w st.cap n st.initCount base (P.prepare resizableEncode o t.data) =
          resizablePotential U w st.cap n st.initCount base t.data := by
      simp only [resizablePotential, inEpochPotential, hprep_eq]
    refine (tsum_mul_le_of_le ν (B := resizableBaseCharge) (c := 12 * inEpochFactor) (P := 5)
      (g := fun t => (resizablePotential U w st.cap n st.initCount base t.data : ℝ≥0∞))
      (p := fun t => if 0 < n then prFn (t.latent.seedAt st.cap) else 0)
      (fun t ht => by
        rw [← hpot_prep t, mul_ite, mul_zero]
        exact (hstep_spec t ht).2.2.2) ?_).trans_eq
      (by unfold resizableCharge; push_cast; ring)
    by_cases hn_pos : 0 < n
    · obtain ⟨hn_le_cap, _, hcap_U⟩ := epochValid_iff_capacity_bounds.mp hanc.1
      simp only [hn_pos, ↓reduceIte]
      rw [← Cslib.Probability.PMF.tsum_map_mul ν (fun t => t.latent.seedAt st.cap) prFn,
        hinv.2 hn_pos]
      exact tsum_uniform_probeExcess_reducedPolyHash_le_five hcap_U (Dictionary.dom st.dict)
        (opKey o) (Finset.card_erase_le.trans hn_le_cap)
    · simp [hn_pos]

/-- **Multi-Step Trajectory-Relative Expected Amortized Execution
(`resizableOpCode_steps_expected_amortized`):**
Across any admissible operation sequence `remOps` from prefix `prefOps` whose trajectory peaks fit
in `w`-bit words (`ReachedEpochsFit V w base st remOps`), `resizableOpCode` executes under
`Resizable.Randomized.ExecSteps`, produces the exact canonical dictionary transcript, preserves
`EpochSeqInv`, and executes in at most `E[Φ_init] + remOps.length * resizableCharge` expected
instructions. -/
theorem resizableOpCode_steps_expected_amortized {U V w base k_init : ℕ}
    (P : Cslib.DataStructure.WordRAM.Resizable.SubroutineCode .exact rResize k_init)
    (hP_base : P.baseReg = mBase) (hP_in : P.input = resizableInput)
    (hP_code : P.code = resizableOpCode)
    (prefOps remOps : List (Dynamic.Op U))
    {out_pref : List (Sigma (Dynamic.Op.Result (U := U)))} {mem₀ : ℕ → ℕ}
    (ν : PMF (SeqROutcome (LatentSeed U) (Dynamic.Op.Result (U := U)) rResize))
    (hw2 : Fits w 2) (hU_pos : 0 < U) (hU : Fits w U) (hV : V ≤ 2 ^ w)
    (hvh : (Dynamic.spec U V U).ValidHistory
      (EpochState.run V (EpochState.empty U) prefOps).dict remOps)
    (hfit : ReachedEpochsFit V w base (EpochState.run V (EpochState.empty U) prefOps) remOps)
    (hanc : EpochAnchorInv U
      (Dictionary.dom (EpochState.run V (EpochState.empty U) prefOps).dict).card
      (EpochState.run V (EpochState.empty U) prefOps).cap
      (EpochState.run V (EpochState.empty U) prefOps).initCount)
    (hinv : EpochSeqInv V w base (EpochState.run V (EpochState.empty U) prefOps)
      out_pref mem₀ ν) :
    let st := EpochState.run V (EpochState.empty U) prefOps
    let st_fin := EpochState.run V st remOps
    ∃ (ν_final : PMF (SeqROutcome (LatentSeed U) (Dynamic.Op.Result (U := U)) rResize))
      (T_ops : ℝ≥0∞),
      ExecSteps P ((Dynamic.spec U V U).toObliviousSequenceSpec (Dictionary.empty U))
        (LatentSeed U) w base (epochSpaceBound U V w) (epochPeakSpaceBound U V w)
        resizableEncode resizableDecode prefOps remOps ν ν_final T_ops ∧
      EpochSeqInv V w base st_fin (out_pref ++ ((Dynamic.spec U V U).run st.dict remOps).2)
        mem₀ ν_final ∧
      T_ops + (∑' q_seq, ν_final q_seq *
          (resizablePotential U w st_fin.cap (Dictionary.dom st_fin.dict).card st_fin.initCount
            base q_seq.data : ℝ≥0∞)) ≤
        (∑' t, ν t * (resizablePotential U w st.cap (Dictionary.dom st.dict).card st.initCount
            base t.data : ℝ≥0∞)) + ((remOps.length * resizableCharge : ℕ) : ℝ≥0∞) := by
  induction remOps generalizing prefOps out_pref ν with
  | nil =>
    exact ⟨ν, 0, ExecSteps.nil (P := P)
        (S := (Dynamic.spec U V U).toObliviousSequenceSpec (Dictionary.empty U)) prefOps ν,
      by simpa only [EpochState.run_nil, StateTransitionSpec.run_nil, List.append_nil] using hinv,
      by simp⟩
  | cons o os ih =>
    set st := EpochState.run V (EpochState.empty U) prefOps
    obtain ⟨μ_step, T_step, hstep_exec, hinv_next, hcost_step⟩ :=
      resizableOpCode_step_expected_amortized P hP_base hP_in hP_code o hw2 hU hV hanc hvh.1
        hfit.1 hinv
    have hrun_next : EpochState.run V (EpochState.empty U) (prefOps ++ [o]) = st.step V o := by
      rw [EpochState.run_append, EpochState.run_cons, EpochState.run_nil]
    obtain ⟨ν_final, T_rest, hex_rest, hinv_fin, hcost_rest⟩ :=
      ih (prefOps ++ [o]) (ν.bind fun t => (μ_step t).map (t.appendStep o))
        (hrun_next.symm ▸ hvh.2) (hrun_next.symm ▸ hfit.2)
        (by rw [hrun_next]; exact epochAnchorInv_step hU_pos hanc hvh.1)
        (hrun_next.symm ▸ hinv_next)
    refine ⟨ν_final, (∑' t, ν t * T_step t) + T_rest, .cons (fun t ht => ?_) hex_rest,
      by rwa [hrun_next, List.append_assoc, List.singleton_append] at hinv_fin, ?_⟩
    · obtain ⟨hbdd_t, hfit_in, hbdd_prep, hex_t, hq_all⟩ := hstep_exec t ht
      exact ⟨hbdd_t, hfit_in, hbdd_prep, hex_t, fun q hq => by
        obtain ⟨hbdd_q, ⟨hlo_q, hfr_q, hreg_q⟩, hdec_q, hbel_q⟩ := hq_all q hq
        exact ⟨hbdd_q, ⟨hlo_q, by unfold epochSpaceBound; rw [hrun_next]; exact hfr_q.le, hreg_q⟩,
          hdec_q, hbel_q⟩⟩
    · rw [hrun_next] at hcost_rest
      set E_fin := ∑' q_seq, ν_final q_seq *
        (resizablePotential U w (EpochState.run V (st.step V o) os).cap
          (Dictionary.dom (EpochState.run V (st.step V o) os).dict).card
          (EpochState.run V (st.step V o) os).initCount base q_seq.data : ℝ≥0∞)
      calc ((∑' t, ν t * T_step t) + T_rest) + E_fin
          = (∑' t, ν t * T_step t) + (T_rest + E_fin) := by ac_rfl
        _ ≤ ((∑' t, ν t * T_step t) + _) + ((os.length * resizableCharge : ℕ) : ℝ≥0∞) := by
            rw [add_assoc]; exact add_le_add le_rfl hcost_rest
        _ ≤ _ := by
            rw [List.length_cons, Nat.add_mul, Nat.one_mul, Nat.cast_add]
            exact (add_le_add hcost_step le_rfl).trans_eq (by ac_rfl)

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct
