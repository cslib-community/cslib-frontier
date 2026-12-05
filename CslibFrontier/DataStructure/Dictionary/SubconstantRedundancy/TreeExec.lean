/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.Dynamic.Spec
public import CslibFrontier.DataStructure.Dictionary.SubconstantRedundancy.Canonical
public import CslibFrontier.DataStructure.Dictionary.SubconstantRedundancy.SeedTruncExec
public import CslibFrontier.DataStructure.Dictionary.SubconstantRedundancy.TreeModel
import CslibFrontier.DataStructure.Dictionary.SubconstantRedundancy.RehashExec
import CslibFrontier.Languages.Probabilistic.SupportEval
import CslibFrontier.Probability.Option
import CslibFrontier.Probability.PMF.Option
import CslibFrontier.Probability.PMF.SupportTsum
import Mathlib.Tactic.NormNum

/-!
# Fuel-Bounded Randomized Tree-History Model and Weighted Seed-Draw Query Bounds

Intermediate `noncomputable` fuel-bounded randomized multi-level dictionary-history model and
`nFloor`-weighted expected seed-draw oracle-query bounds toward `#5349`, motivated by
[LiLiangYuZhou2024, Section 5.5, Algorithm 4 & Lemma 5.3]
([arXiv:2310.20536v1](https://arxiv.org/abs/2310.20536v1), PDF pp. 34–35 / printed pp. 33–34).
This module is **not** `Algorithm 4` and **not** `Lemma 5.3`: it models seed-draw query histories
over `OracleComp P.seedDrawSpec` under the repository's regime-switched `P.NodeSeed` adaptation
(`trinomialPolyHash` below `FeistelPerm.childRouterThreshold`), clamped redundancy
(`effRedundancy`) under `ValidRegime`, and `P.ConcentrationReady`.

Material deviations from [LiLiangYuZhou2024, Section 5.5]:
* Every execution operator is `noncomputable`, relying on classical decidability of
  `IsGoodNodeSeed`, `AllGoodSeeds`, and `WellFormedPadded`, `Nat.find`, and whole-domain
  canonical `buildTreeFromSeeds`.
* Source `Algorithm 4` resamples unboundedly (Las Vegas); here per-node rejection loops stop after
  `fuel : ℕ` trials and return `none`, with failure probability at most
  `(1 + 2 * M) * sumNumNodes (depth + 1) * 2⁻¹ ^ fuel` on `ValidHistory` sequences.
* `execRehashSubtreeSeeds` samples replacement seeds breadth-first before deterministic subtree
  splicing via `rehashSubtreeInsert` and the original post-deletion splice `rehashSubtreeDelete`
  (through `rehashSubtreeOfPre`), pulling spliced components from whole-domain canonical
  `buildTreeFromSeeds` and potentially rebuilding strict ancestors at `1 ≤ j < ℓ₀` when `2 ≤ ℓ₀`
  (accordingly, `LocalizedSubtreeRepair` excludes strict ancestors along the modified key's path).
* Every `OracleComp.expectedCost` bound measures a synthetic `P.nFloor ℓ`-weighted seed-draw query
  count (`TreeSchedule.seedDrawLevelWeight`) over candidate seed draws only (including rejected
  retries): local deterministic tree operations carry zero cost, no Word-RAM running-time theorem
  is claimed, and `Lemma 5.3` plus Word-RAM compilation remain open under `#5349`.

## Main definitions

* `TreeSchedule.seedDrawLevelWeight`: synthetic `P.nFloor ℓ` per-query weight on level-`ℓ` draws.
* `TreeSchedule.execInit`, `TreeState.execRawInsertFresh`, `TreeState.execRawDeleteMem`,
  `TreeState.execInsert`, `TreeState.execDelete`, `TreeState.execOp`, `TreeSchedule.execSteps`,
  `TreeSchedule.execHistory`: `noncomputable` fuel-bounded `OracleComp` history model.

## Main results

* `TreeSchedule.execInit_fuel_zero`, `TreeSchedule.execHistory_fuel_zero`,
  `TreeState.execRawInsertFresh_of_invalid`, `TreeState.execRawDeleteMem_of_invalid`,
  `TreeState.execInsert_of_full_no_sentinels`.
* `TreeState.mem_support_execRawInsertFresh_untouched`,
  `TreeState.mem_support_execRawDeleteMem_untouched`,
  `TreeState.evalWith_execRawInsertFresh_none_le`, `TreeState.evalWith_execRawDeleteMem_none_le`.
* `TreeSchedule.mem_support_execInit`, `TreeState.mem_support_execInsert`,
  `TreeState.mem_support_execDelete`, `TreeState.mem_support_execOp`,
  `TreeSchedule.mem_support_execSteps`, `TreeSchedule.mem_support_execHistory`.
* `TreeSchedule.evalWith_execInit_none_le`, `TreeState.evalWith_execOp_none_le`,
  `TreeSchedule.evalWith_execHistory_none_le`, `TreeSchedule.exists_some_mem_support_execHistory`.
* `TreeSchedule.expectedCost_execInit_le`, `TreeSchedule.expectedCost_execHistory_le`,
  `canonicalSchedule_expectedCost_execHistory_le`: synthetic `nFloor`-weighted expected seed-draw
  query bounds across arbitrary operation lists (no `ValidHistory` hypothesis required).

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

open scoped ENNReal

namespace Cslib.DataStructure.Dictionary.SubconstantRedundancy

open Cslib.DataStructure Cslib.DataStructure.Dictionary Cslib.OracleComp Cslib.Probability Finset

namespace TreeSchedule

/-! ## Section 1: Weighted Seed-Draw Query Cost and Randomized Tree Operations -/

/-- Synthetic per-query weight charging `P.nFloor ℓ` per level-`ℓ` candidate seed draw (query
weight only; local tree operations have zero cost and no Word-RAM running time is modeled). -/
@[expose] def seedDrawLevelWeight (P : TreeSchedule) (ℓ : ℕ) : ℝ≥0∞ := (P.nFloor ℓ : ℝ≥0∞)

private def idealLevelWeight (P : TreeSchedule) (q : P.GoodSeedQuery) : ℝ≥0∞ :=
  P.seedDrawLevelWeight q.lvl

open scoped Classical in
private theorem find_badSeed_spec {P : TreeSchedule} {seeds : P.SeedAssignment}
    {S_cur S' : Finset (Fin P.paddedUniv)} {key : Fin P.paddedUniv}
    (hgood : seeds.AllGoodSeeds S_cur) (hdiff : ∀ y, (y ∈ S' ↔ y ∈ S_cur) ∨ y = key)
    (h_bad : ∃ ℓ, TreeState.hasBadSeedOn seeds S' ℓ) :
    let ℓ₀ := Nat.find h_bad
    let hℓ₀ : ℓ₀ ≤ P.depth := (Nat.find_spec h_bad).1
    let u₀ := seeds.nodeAt ℓ₀ hℓ₀ key
    (¬ P.IsGoodNodeSeed ℓ₀ (seeds.seed ℓ₀ hℓ₀ u₀) (seeds.primSetAt S' ℓ₀ hℓ₀ u₀)) ∧
      (∀ (j : ℕ) (hj : j ≤ P.depth) (w : Fin (P.numNodes j)),
        ¬ P.InSubtree ℓ₀ u₀ j w →
          P.IsGoodNodeSeed j (seeds.seed j hj w) (seeds.primSetAt S' j hj w)) := by
  intro ℓ₀ hℓ₀ u₀
  obtain ⟨w_bad, hw_bad⟩ := (Nat.find_spec h_bad).2
  have hbad_at := TreeState.not_isGoodNodeSeed_at_changed hgood hdiff hℓ₀ hw_bad
  have hdiff_node : ∀ y, (y ∈ S' ↔ y ∈ S_cur) ∨ seeds.nodeAt ℓ₀ hℓ₀ y = u₀ :=
    fun y => (hdiff y).elim Or.inl fun hy => Or.inr (congrArg (seeds.nodeAt ℓ₀ hℓ₀) hy)
  refine ⟨hbad_at, fun j hj w hnot => ?_⟩
  by_cases hjlt : j < ℓ₀
  · by_contra hnb
    exact Nat.find_min h_bad hjlt ⟨hj, w, hnb⟩
  · have hact_eq := seeds.activeAt_eq_of_off_subtree_diff hℓ₀ hdiff_node hj w hnot
      (fun hlt => absurd hlt hjlt)
    simpa only [SeedAssignment.primSetAt, hact_eq] using hgood.2 j hj w

open scoped Classical in
private noncomputable def execSplice {P : TreeSchedule} (fuel : ℕ)
    (seeds : P.SeedAssignment) (S' : Finset (Fin P.paddedUniv)) (key : Fin P.paddedUniv)
    (hcard' : P.nLow 0 ≤ #S' ∧ #S' ≤ P.nHigh 0) (hnot_good : ¬ seeds.AllGoodSeeds S')
    (splice : ∀ {ℓ₀ : ℕ} (hℓ₀ : ℓ₀ ≤ P.depth) (seeds' : P.SeedAssignment),
      (∀ (j : ℕ) (hj : j ≤ P.depth) (w : Fin (P.numNodes j)),
        ¬ P.InSubtree ℓ₀ (seeds.nodeAt ℓ₀ hℓ₀ key) j w →
          seeds'.seed j hj w = seeds.seed j hj w) →
      seeds'.AllGoodSeeds S' → P.TreeState) :
    OracleComp P.seedDrawSpec (Option P.TreeState) := do
  have h_bad := TreeState.exists_hasBadSeedOn_of_not_allGoodSeeds hcard' hnot_good
  let ℓ₀ := Nat.find h_bad
  have hℓ₀ : ℓ₀ ≤ P.depth := (Nat.find_spec h_bad).1
  let u₀ := seeds.nodeAt ℓ₀ hℓ₀ key
  let oseeds ← P.execRehashSubtreeSeeds fuel S' ℓ₀ u₀ seeds
  oseeds.elim (pure none) fun seeds' =>
    if hres : seeds'.AllGoodSeeds S' ∧
        ∀ (j : ℕ) (hj : j ≤ P.depth) (w : Fin (P.numNodes j)),
          ¬ P.InSubtree ℓ₀ u₀ j w → seeds'.seed j hj w = seeds.seed j hj w then
      pure (some (splice hℓ₀ seeds' hres.2 hres.1))
    else
      pure none

open scoped Classical in
/-- `noncomputable` fuel-bounded randomized initialization of an empty sentinel-padded tree via
`execInitSeeds` and `buildTreeFromSeeds` (returns `none` on retry-fuel exhaustion). -/
noncomputable def execInit (P : TreeSchedule) (fuel : ℕ)
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)) :
    OracleComp P.seedDrawSpec (Option P.TreeState) := do
  let oseeds ← P.execInitSeeds fuel (P.paddedDom P.initPaddedDict)
  oseeds.elim (pure none) fun seeds =>
    if hgood : seeds.AllGoodSeeds (P.paddedDom P.initPaddedDict) then
      pure (some (P.buildTreeFromSeeds scheme P.initPaddedDict P.cap seeds hgood))
    else
      pure none

namespace TreeState

variable {P : TreeSchedule}

open scoped Classical in
/-- `noncomputable` fuel-bounded randomized fresh-key insertion: runs `normalInsertFresh` if seeds
stay good, else resamples the highest failing subtree via breadth-first `execRehashSubtreeSeeds`
and splices via `rehashSubtreeInsert` (which pulls spliced components from canonical
`buildTreeFromSeeds` and may rebuild strict ancestors at `1 ≤ j < ℓ₀` when `2 ≤ ℓ₀`; returns `none`
on fuel exhaustion or invalid preconditions). -/
noncomputable def execRawInsertFresh (fuel : ℕ)
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (st : P.TreeState) (x : Fin P.paddedUniv) (v : Fin P.valBound) :
    OracleComp P.seedDrawSpec (Option P.TreeState) :=
  (fun d_cur : P.PaddedDict =>
    let S_cur := P.paddedDom d_cur
    let S' := Insert.insert x S_cur
    if h_wf : ∃ storeLvl, st.WellFormedPadded scheme d_cur storeLvl ∧
        x ∉ S_cur ∧ (P.nLow 0 ≤ #S' ∧ #S' ≤ P.nHigh 0) then
      have ⟨hwf, hx_fresh, hcard'⟩ := Classical.choose_spec h_wf
      if hgood' : st.seeds.AllGoodSeeds S' then
        pure (some (st.normalInsertFresh hwf x v hx_fresh hgood'))
      else
        execSplice fuel st.seeds S' x hcard' hgood' fun {ℓ₀} hℓ₀ seeds' hout hgood_new =>
          st.rehashSubtreeInsert hwf x hx_fresh v hℓ₀ (st.seeds.nodeAt ℓ₀ hℓ₀ x) rfl
            seeds' hout hgood_new
    else pure none) (st.rawQuery scheme)

open scoped Classical in
/-- `noncomputable` fuel-bounded randomized member-only deletion: runs `normalDeleteMem` if seeds
stay good, else resamples the highest failing subtree via breadth-first `execRehashSubtreeSeeds`
and splices via the original post-deletion splice `rehashSubtreeDelete` (which pulls spliced
components from canonical `buildTreeFromSeeds` and may rebuild strict ancestors at `1 ≤ j < ℓ₀`
when `2 ≤ ℓ₀`; returns `none` on fuel exhaustion or invalid preconditions). -/
noncomputable def execRawDeleteMem (fuel : ℕ)
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (st : P.TreeState) (z : Fin P.paddedUniv) :
    OracleComp P.seedDrawSpec (Option P.TreeState) :=
  (fun d_cur : P.PaddedDict =>
    let S_cur := P.paddedDom d_cur
    let S' := S_cur.erase z
    if h_wf : ∃ storeLvl, st.WellFormedPadded scheme d_cur storeLvl ∧
        z ∈ S_cur ∧ (P.nLow 0 ≤ #S' ∧ #S' ≤ P.nHigh 0) then
      have ⟨hwf, hz, hcard'⟩ := Classical.choose_spec h_wf
      if hgood' : st.seeds.AllGoodSeeds S' then
        pure (some (st.normalDeleteMem scheme z))
      else
        execSplice fuel st.seeds S' z hcard' hgood' fun {ℓ₀} hℓ₀ seeds' hout hgood_new =>
          st.rehashSubtreeDelete hwf z hz hℓ₀ (st.seeds.nodeAt ℓ₀ hℓ₀ z) rfl
            seeds' hout hgood_new
    else pure none) (st.rawQuery scheme)

open scoped Classical in
/-- `noncomputable` fuel-bounded randomized external insertion/overwrite of `u` with bounded value
`v`, maintaining sentinel padding in `{cap - 1, cap}` (`pure (some st)` on full-capacity fresh
insert with `sentCount = 0`, `none` on fuel exhaustion). -/
noncomputable def execInsert (fuel : ℕ)
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (st : P.TreeState) (u : Fin P.univ) (v : Fin P.valBound) :
    OracleComp P.seedDrawSpec (Option P.TreeState) :=
  (fun d_cur sc_cur =>
    let x := P.embedReal u
    if (d_cur x).isSome then pure (some (st.rawOverwrite scheme x v))
    else if #(P.paddedDom d_cur) < P.cap then st.execRawInsertFresh fuel scheme x v
    else if hsc : 0 < sc_cur ∧ sc_cur ≤ P.cap then do
      let ost₁ ← st.execRawDeleteMem fuel scheme (P.sentinelKey ⟨sc_cur - 1, by omega⟩)
      ost₁.elim (pure none) fun st₁ =>
        ({ st₁ with sentCount := sc_cur - 1 } : P.TreeState).execRawInsertFresh fuel scheme x v
    else pure (some st)) (st.rawQuery scheme) st.sentCount

open scoped Classical in
/-- `noncomputable` fuel-bounded randomized external deletion of `u`, maintaining sentinel padding
in `{cap - 1, cap}` (`pure (some st)` if absent, `none` on fuel exhaustion). -/
noncomputable def execDelete (fuel : ℕ)
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (st : P.TreeState) (u : Fin P.univ) :
    OracleComp P.seedDrawSpec (Option P.TreeState) :=
  (fun d_cur sc_cur =>
    let x := P.embedReal u
    if !(d_cur x).isSome then pure (some st)
    else if P.cap ≤ #(P.paddedDom d_cur) then st.execRawDeleteMem fuel scheme x
    else if hsc : sc_cur < P.cap then do
      let ost₁ ← st.execRawInsertFresh fuel scheme (P.sentinelKey ⟨sc_cur, hsc⟩) ⟨0, P.val_pos⟩
      ost₁.elim (pure none) fun st₁ =>
        ({ st₁ with sentCount := sc_cur + 1 } : P.TreeState).execRawDeleteMem fuel scheme x
    else pure (some st)) (st.rawQuery scheme) st.sentCount

/-- `noncomputable` single-operation execution for `Dynamic.Op P.univ` (`none` on fuel exhaustion
or out-of-range `v ≥ P.valBound`). -/
@[expose] noncomputable def execOp (fuel : ℕ)
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (st : P.TreeState) :
    (o : Dynamic.Op P.univ) → OracleComp P.seedDrawSpec (Option (P.TreeState × o.Result))
  | .query u => pure (some (st, st.query scheme u))
  | .insert u v =>
      if hv : v < P.valBound then Option.map (·, ()) <$> st.execInsert fuel scheme u ⟨v, hv⟩
      else pure none
  | .delete u => Option.map (·, ()) <$> st.execDelete fuel scheme u

/-- On invalid preconditions, `execRawInsertFresh` immediately returns `pure none`. -/
theorem execRawInsertFresh_of_invalid (fuel : ℕ)
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (st : P.TreeState) (x : Fin P.paddedUniv) (v : Fin P.valBound)
    (hinv : ¬ ∃ storeLvl, st.WellFormedPadded scheme (st.rawQuery scheme) storeLvl ∧
      x ∉ P.paddedDom (st.rawQuery scheme) ∧
      (P.nLow 0 ≤ #(Insert.insert x (P.paddedDom (st.rawQuery scheme))) ∧
        #(Insert.insert x (P.paddedDom (st.rawQuery scheme))) ≤ P.nHigh 0)) :
    st.execRawInsertFresh fuel scheme x v = pure none := by
  classical
  unfold TreeState.execRawInsertFresh
  exact dite_eq_right hinv

/-- On invalid preconditions, `execRawDeleteMem` immediately returns `pure none`. -/
theorem execRawDeleteMem_of_invalid (fuel : ℕ)
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (st : P.TreeState) (z : Fin P.paddedUniv)
    (hinv : ¬ ∃ storeLvl, st.WellFormedPadded scheme (st.rawQuery scheme) storeLvl ∧
      z ∈ P.paddedDom (st.rawQuery scheme) ∧
      (P.nLow 0 ≤ #((P.paddedDom (st.rawQuery scheme)).erase z) ∧
        #((P.paddedDom (st.rawQuery scheme)).erase z) ≤ P.nHigh 0)) :
    st.execRawDeleteMem fuel scheme z = pure none := by
  classical
  unfold TreeState.execRawDeleteMem
  exact dite_eq_right hinv

/-- On a full-capacity `WellFormed` state (`sentCount = 0`), a fresh external `execInsert` is a
zero-query no-op returning `pure (some st)`. -/
theorem execInsert_of_full_no_sentinels (fuel : ℕ)
    {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
    {st : P.TreeState} {dict : Dictionary.State P.univ} (hwf : st.WellFormed scheme dict)
    {u : Fin P.univ} (hu : u ∉ Dictionary.dom dict) (hfull : P.cap ≤ (Dictionary.dom dict).card)
    (v : Fin P.valBound) :
    st.execInsert fuel scheme u v = pure (some st) := by
  obtain ⟨d, sl, hm, hwfp⟩ := hwf
  have hmem : ¬ (d (P.embedReal u)).isSome := by
    intro h
    have hsome : (dict u).isSome := by
      rw [← hm.real_eq u, Option.isSome_map]
      exact h
    exact hu (Dictionary.mem_dom_iff_isSome.mpr hsome)
  have hcard_eq := P.card_paddedDom_eq hm
  have hhi := hm.card_hi
  have hnot_lt : ¬ #(P.paddedDom d) < P.cap := by omega
  have hsc0 : ¬ (0 < st.sentCount ∧ st.sentCount ≤ P.cap) := by omega
  unfold TreeState.execInsert
  rw [show st.rawQuery scheme = d from funext (st.rawQuery_eq hwfp)]
  dsimp only
  rw [ite_eq_right hmem, ite_eq_right hnot_lt, dite_eq_right hsc0]

end TreeState

/-- `noncomputable` sequential randomized execution of external `Dynamic.Op`s from `st`. -/
@[expose] noncomputable def execSteps (P : TreeSchedule) (fuel : ℕ)
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)) :
    List (Dynamic.Op P.univ) → P.TreeState →
      OracleComp P.seedDrawSpec (Option (P.TreeState × List (Sigma (@Dynamic.Op.Result P.univ))))
  | [], st => pure (some (st, []))
  | o :: ops, st => do
      let o₁ ← st.execOp fuel scheme o
      o₁.elim (pure none) fun p₁ =>
        Option.map (fun p₂ => (p₂.1, ⟨o, p₁.2⟩ :: p₂.2)) <$> P.execSteps fuel scheme ops p₁.1

/-- `noncomputable` end-to-end randomized execution: `execInit` followed by `execSteps`. -/
@[expose] noncomputable def execHistory (P : TreeSchedule) (fuel : ℕ)
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (ops : List (Dynamic.Op P.univ)) :
    OracleComp P.seedDrawSpec
      (Option (P.TreeState × List (Sigma (@Dynamic.Op.Result P.univ)))) := do
  let ost₀ ← P.execInit fuel scheme
  ost₀.elim (pure none) (P.execSteps fuel scheme ops)

/-- With zero retry fuel, `execInit` immediately aborts with `pure none`. -/
theorem execInit_fuel_zero (P : TreeSchedule)
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)) :
    P.execInit 0 scheme = pure none := by
  dsimp only [execInit]
  rw [P.execInitSeeds_fuel_zero, pure_bind, Option.elim_none]

/-- With zero retry fuel, `execHistory` immediately aborts with `pure none`. -/
theorem execHistory_fuel_zero (P : TreeSchedule)
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (ops : List (Dynamic.Op P.univ)) :
    P.execHistory 0 scheme ops = pure none := by
  dsimp only [execHistory]
  rw [P.execInit_fuel_zero, pure_bind, Option.elim_none]

/-! ## Section 2: Unified Coupling (`CostCoupled` / `DomCoupled`) to Idealized Envelopes -/

section Coupling

variable {P : TreeSchedule}

private abbrev fullTrunc (st : P.TreeState) : P.TruncSeeds (P.depth + 1) :=
  P.truncOfSeeds (P.depth + 1) st.seeds

private abbrev fullTrunc₁ {α : Type} (p : P.TreeState × α) : P.TruncSeeds (P.depth + 1) :=
  fullTrunc p.1

private noncomputable abbrev idealRun (sts : List P.PaddedStep) (ts : P.TruncSeeds (P.depth + 1)) :
    OracleComp P.goodSeedSpec (P.TruncSeeds (P.depth + 1)) :=
  P.runIdealTruncSteps (P.depth + 1) le_rfl sts ts

private theorem idealRun_append (sts₁ sts₂ : List P.PaddedStep)
    (ts : P.TruncSeeds (P.depth + 1)) :
    idealRun (sts₁ ++ sts₂) ts = (idealRun sts₁ ts >>= idealRun sts₂) :=
  List.foldlM_append

private theorem initPaddedDict_rootBounds (P : TreeSchedule) :
    P.nLow 0 ≤ #(P.paddedDom P.initPaddedDict) ∧ #(P.paddedDom P.initPaddedDict) ≤ P.nHigh 0 := by
  rw [P.nLow_zero_eq, P.nHigh_zero_eq]
  exact ⟨P.matchesExternal_initPaddedDict.card_lo, P.matchesExternal_initPaddedDict.card_hi⟩

private theorem mem_support_dite_none {α : Type} {p : Prop} [Decidable p]
    {f : p → OracleComp P.seedDrawSpec (Option α)} {a : α}
    (ha : some a ∈ (if h : p then f h else Pure.pure none).support) :
    ∃ h : p, some a ∈ (f h).support := by
  by_cases h : p
  · exact ⟨h, by rwa [dite_eq_left h] at ha⟩
  · rw [dite_eq_right h] at ha
    simp at ha

private theorem truncOfSeeds_toFull (ts : P.TruncSeeds (P.depth + 1)) :
    P.truncOfSeeds (P.depth + 1) ts.toFull = ts := by
  ext j hj hjd u
  exact ts.toFull_seed hj hjd u

private theorem pi_pure {ι : Type*} {spec : OracleSpec ι} :
    ∀ {m : ℕ} {β : Fin m → Type} (f : (i : Fin m) → β i),
      pi (spec := spec) (fun i => pure (f i)) = pure f
  | 0, _, _ => congrArg pure (Subsingleton.elim _ _)
  | _ + 1, _, f => by
    rw [pi_succ, pure_bind, pi_pure (fun j => f j.succ), map_pure]
    exact congrArg pure (Fin.cons_self_tail f)

private theorem stepIdealTrunc_of_allGoodSeeds {seeds : P.SeedAssignment}
    {S' : Finset (Fin P.paddedUniv)} (hgood : seeds.AllGoodSeeds S') :
    ∀ (ℓ : ℕ) (hℓ : ℓ ≤ P.depth + 1),
      P.stepIdealTrunc ℓ hℓ S' (P.truncOfSeeds ℓ seeds) =
        pure ⟨P.truncOfSeeds ℓ seeds, fun _ _ => false⟩
  | 0, _ => by
    dsimp only [stepIdealTrunc]
    refine congrArg pure (StepTruncResult.ext ?_ (funext fun h => absurd h (Nat.not_lt_zero _)))
    ext j hj
    exact absurd hj (Nat.not_lt_zero _)
  | ℓ + 1, hℓ1 => by
    classical
    have hℓ : ℓ ≤ P.depth := Nat.le_of_succ_le_succ hℓ1
    dsimp only [stepIdealTrunc]
    change (P.stepIdealTrunc ℓ (Nat.le_of_succ_le hℓ1) S' (P.truncOfSeeds ℓ seeds) >>= _) = _
    rw [stepIdealTrunc_of_allGoodSeeds hgood ℓ (Nat.le_of_succ_le hℓ1), pure_bind]
    have hneed (v : Fin (P.numNodes ℓ)) :
        ((⟨P.truncOfSeeds ℓ seeds, fun _ _ => false⟩ : P.StepTruncResult ℓ).parentRehashed v ||
          !decide (P.IsGoodNodeSeed ℓ ((P.truncOfSeeds (ℓ + 1) seeds).lastRow hℓ v)
            ((P.truncOfSeeds ℓ seeds).toFull.primSetAt S' ℓ hℓ v))) = false := by
      have hp : (⟨P.truncOfSeeds ℓ seeds, fun _ _ => false⟩ :
          P.StepTruncResult ℓ).parentRehashed v = false := by cases ℓ <;> rfl
      have hprim : (P.truncOfSeeds ℓ seeds).toFull.primSetAt S' ℓ hℓ v =
          seeds.primSetAt S' ℓ hℓ v :=
        SeedAssignment.primSetAt_congr_ancestors S' hℓ v fun i hi =>
          (P.truncOfSeeds ℓ seeds).toFull_seed hi (hi.le.trans hℓ) _
      have hgv : P.IsGoodNodeSeed ℓ ((P.truncOfSeeds (ℓ + 1) seeds).lastRow hℓ v)
          (seeds.primSetAt S' ℓ hℓ v) := hgood.2 ℓ hℓ v
      rw [hp, Bool.false_or, hprim, decide_eq_true_iff.mpr hgv, Bool.not_true]
    simp only [hneed, Bool.false_eq_true, ↓reduceIte]
    rw [pi_pure, map_pure]
    refine congrArg pure (StepTruncResult.ext ?_ rfl)
    ext j hj hjd u
    by_cases hjℓ : j < ℓ
    · exact (P.truncOfSeeds ℓ seeds).extend_seed_lt _ hjℓ hjd u
    · obtain rfl : j = ℓ := by omega
      exact (P.truncOfSeeds j seeds).extend_seed_eq hjd _ u

private theorem ChainSteps.append {S : Finset (Fin P.paddedUniv)} {sts₁ sts₂ : List P.PaddedStep}
    (h₁ : ChainSteps S sts₁)
    (h₂ : ChainSteps ((sts₁.map PaddedStep.postSet).getLastD S) sts₂) :
    ChainSteps S (sts₁ ++ sts₂) := by
  induction sts₁ generalizing S with
  | nil => exact h₂
  | cons _ _ ih =>
    exact ⟨h₁.1, ih h₁.2 (by simpa only [List.map_cons, List.getLastD_cons] using h₂)⟩

private structure CostCoupled {β : Type} (post : β → Prop)
    (tsOf : β → P.TruncSeeds (P.depth + 1))
    (pt : OracleComp P.seedDrawSpec (Option β))
    (ps : OracleComp P.goodSeedSpec (P.TruncSeeds (P.depth + 1))) : Prop where
  support : ∀ b, some b ∈ pt.support → post b
  dom : ∀ hcr : P.ConcentrationReady,
    DomPartial P.seedDrawLaw P.seedDrawLevelWeight (P.goodSeedLaw hcr) P.idealLevelWeight 2
      (Option.map tsOf <$> pt) ps

private structure DomCoupled {β : Type} (post : β → Prop)
    (tsOf : β → P.TruncSeeds (P.depth + 1)) (fuel K : ℕ)
    (pt : OracleComp P.seedDrawSpec (Option β))
    (ps : OracleComp P.goodSeedSpec (P.TruncSeeds (P.depth + 1))) : Prop where
  toCost : CostCoupled post tsOf pt ps
  none_le : P.ConcentrationReady →
    evalWith P.seedDrawLaw pt none ≤
      ((K * P.sumNumNodes (P.depth + 1) : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ fuel

section CouplingOps

variable {β γ : Type} {post post₁ : β → Prop} {post₂ : γ → Prop}
  {tsOf tsOf₁ : β → P.TruncSeeds (P.depth + 1)} {tsOf₂ : γ → P.TruncSeeds (P.depth + 1)}
  {fuel K K₁ K₂ : ℕ} {pt pt₁ : OracleComp P.seedDrawSpec (Option β)}
  {ps ps₁ : OracleComp P.goodSeedSpec (P.TruncSeeds (P.depth + 1))}

private theorem CostCoupled.mono_post {post' : β → Prop} (h : CostCoupled post tsOf pt ps)
    (himp : ∀ b, post b → post' b) : CostCoupled post' tsOf pt ps :=
  ⟨fun b hb => himp b (h.support b hb), h.dom⟩

private theorem CostCoupled.pure_none (post : β → Prop) (tsOf : β → P.TruncSeeds (P.depth + 1))
    (ps : OracleComp P.goodSeedSpec (P.TruncSeeds (P.depth + 1))) :
    CostCoupled post tsOf (Pure.pure none) ps where
  support _ h := False.elim (by simp at h)
  dom _ := ⟨fun _ => by simp, by simp⟩

private theorem CostCoupled.pure (tsOf : β → P.TruncSeeds (P.depth + 1)) {b : β} (hb : post b) :
    CostCoupled post tsOf (Pure.pure (some b)) (Pure.pure (tsOf b)) where
  support _ hmem := Option.some.inj (eq_of_mem_supportWith_pure hmem) ▸ hb
  dom _ := by
    rw [map_pure]
    exact DomPartial.pure _ _ _ _ 2 (tsOf b)

private theorem CostCoupled.map (f : β → γ) (h : CostCoupled post₁ tsOf₁ pt ps)
    (hpost : ∀ b, post₁ b → post₂ (f b)) (hts : ∀ b, tsOf₂ (f b) = tsOf₁ b) :
    CostCoupled post₂ tsOf₂ (Option.map f <$> pt) ps where
  support c hc := by
    obtain ⟨o, ho, hmap⟩ := mem_supportWith_map_iff.mp hc
    cases o with
    | none => simp at hmap
    | some b => exact Option.some.inj hmap ▸ hpost b (h.support b ho)
  dom hcr := by
    rw [Functor.map_map]
    have hcomp : (fun a => Option.map tsOf₂ (Option.map f a)) = Option.map tsOf₁ := funext fun
      | none => rfl
      | some b => congrArg some (hts b)
    exact hcomp.symm ▸ h.dom hcr

private theorem CostCoupled.tsum_some_mul_le (h : CostCoupled post tsOf pt ps)
    (hcr : P.ConcentrationReady) (f : β → ℝ≥0∞) (g : P.TruncSeeds (P.depth + 1) → ℝ≥0∞)
    (hfg : ∀ b, post b → f b ≤ g (tsOf b)) :
    ∑' b, evalWith P.seedDrawLaw pt (some b) * f b ≤
      ∑' ts, evalWith (P.goodSeedLaw hcr) ps ts * g ts := by
  calc ∑' b, evalWith P.seedDrawLaw pt (some b) * f b
      ≤ ∑' b, evalWith P.seedDrawLaw pt (some b) * g (tsOf b) :=
        tsum_le_tsum fun b => by
          rcases eq_or_ne (evalWith P.seedDrawLaw pt (some b)) 0 with h0 | h0
          · rw [h0, zero_mul]
            exact zero_le
          · exact mul_le_mul_of_nonneg_left (hfg b (h.support b
              (mem_support_of_mem_support_evalWith ((PMF.mem_support_iff _ _).mpr h0)))) zero_le
    _ = ∑' ts, evalWith P.seedDrawLaw (Option.map tsOf <$> pt) (some ts) * g ts := by
        rw [evalWith_map]
        exact PMF.tsum_some_mul_eq_map _ tsOf g
    _ ≤ ∑' ts, evalWith (P.goodSeedLaw hcr) ps ts * g ts :=
        tsum_le_tsum fun ts => mul_le_mul_of_nonneg_right ((h.dom hcr).eval_some_le ts) zero_le

private theorem CostCoupled.bind {kt : β → OracleComp P.seedDrawSpec (Option γ)}
    {ks : P.TruncSeeds (P.depth + 1) → OracleComp P.goodSeedSpec (P.TruncSeeds (P.depth + 1))}
    (h₁ : CostCoupled post₁ tsOf₁ pt₁ ps₁)
    (h₂ : ∀ b, post₁ b → CostCoupled post₂ tsOf₂ (kt b) (ks (tsOf₁ b))) :
    CostCoupled post₂ tsOf₂ (pt₁ >>= fun o => o.elim (Pure.pure none) kt) (ps₁ >>= ks) where
  support c hc := by
    obtain ⟨o, ho, hcont⟩ := mem_supportWith_bind_iff.mp hc
    cases o with
    | none => simp at hcont
    | some b => exact (h₂ b (h₁.support b ho)).support c hcont
  dom hcr :=
    { eval_some_le := fun ts₂ => by
        rw [map_bind, evalWith_bind, evalWith_bind, PMF.bind_apply, PMF.bind_apply, tsum_option_eq]
        simp only [Option.elim_none, Option.elim_some, map_pure, Option.map_none, evalWith_pure,
          PMF.pure_apply, reduceCtorEq, ↓reduceIte, mul_zero, zero_add]
        exact h₁.tsum_some_mul_le hcr _ _ fun b hb => ((h₂ b hb).dom hcr).eval_some_le ts₂
      cost_le := by
        rw [expectedCost_map, expectedCost_bind, expectedCost_bind, mul_add, tsum_option_eq]
        simp only [Option.elim_none, Option.elim_some, expectedCost_pure, mul_zero, zero_add]
        refine add_le_add (by simpa only [expectedCost_map] using (h₁.dom hcr).cost_le) ?_
        rw [← ENNReal.tsum_mul_left]
        refine (h₁.tsum_some_mul_le hcr _ (fun ts =>
          2 * expectedCost (P.goodSeedLaw hcr) P.idealLevelWeight (ks ts)) fun b hb => by
          simpa only [expectedCost_map] using ((h₂ b hb).dom hcr).cost_le).trans_eq ?_
        exact tsum_congr fun ts => by rw [mul_left_comm] }

private theorem DomCoupled.mono_K (h : DomCoupled post tsOf fuel K₁ pt ps) (hK : K₁ ≤ K₂) :
    DomCoupled post tsOf fuel K₂ pt ps where
  toCost := h.toCost
  none_le hcr := (h.none_le hcr).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.mul_le_mul_right _ hK) zero_le)

private theorem DomCoupled.mono_post {post' : β → Prop} (h : DomCoupled post tsOf fuel K pt ps)
    (himp : ∀ b, post b → post' b) : DomCoupled post' tsOf fuel K pt ps :=
  ⟨h.toCost.mono_post himp, h.none_le⟩

private theorem DomCoupled.pure (tsOf : β → P.TruncSeeds (P.depth + 1)) (fuel : ℕ)
    {b : β} (hb : post b) :
    DomCoupled post tsOf fuel 0 (Pure.pure (some b)) (Pure.pure (tsOf b)) :=
  ⟨CostCoupled.pure tsOf hb, fun _ => by simp⟩

private theorem DomCoupled.map (f : β → γ) (h : DomCoupled post₁ tsOf₁ fuel K pt ps)
    (hpost : ∀ b, post₁ b → post₂ (f b)) (hts : ∀ b, tsOf₂ (f b) = tsOf₁ b) :
    DomCoupled post₂ tsOf₂ fuel K (Option.map f <$> pt) ps :=
  ⟨h.toCost.map f hpost hts, fun hcr => (evalWith_map_option_none _ f pt).symm ▸ h.none_le hcr⟩

private theorem DomCoupled.bind {kt : β → OracleComp P.seedDrawSpec (Option γ)}
    {ks : P.TruncSeeds (P.depth + 1) → OracleComp P.goodSeedSpec (P.TruncSeeds (P.depth + 1))}
    (h₁ : DomCoupled post₁ tsOf₁ fuel K₁ pt₁ ps₁)
    (h₂ : ∀ b, post₁ b → DomCoupled post₂ tsOf₂ fuel K₂ (kt b) (ks (tsOf₁ b))) :
    DomCoupled post₂ tsOf₂ fuel (K₁ + K₂)
      (pt₁ >>= fun o => o.elim (Pure.pure none) kt) (ps₁ >>= ks) where
  toCost := h₁.toCost.bind fun b hb => (h₂ b hb).toCost
  none_le hcr := by
    refine (evalWith_bind_elim_none_le P.seedDrawLaw pt₁ kt fun b hb =>
      (h₂ b (h₁.toCost.support b (mem_support_of_mem_support_evalWith hb))).none_le hcr).trans ?_
    refine (add_le_add (h₁.none_le hcr) le_rfl).trans_eq ?_
    rw [← add_mul, ← Nat.cast_add, ← Nat.add_mul]

end CouplingOps

private theorem domCoupled_of_seedBuild {post : P.TreeState → Prop} {fuel : ℕ}
    {pSeeds : OracleComp P.seedDrawSpec (Option P.SeedAssignment)}
    {ps : OracleComp P.goodSeedSpec (P.TruncSeeds (P.depth + 1))}
    (good : P.SeedAssignment → Prop) [DecidablePred good]
    (build : (s : P.SeedAssignment) → good s → P.TreeState)
    (hbuild_seeds : ∀ s hg, (build s hg).seeds = s) (hbuild_post : ∀ s hg, post (build s hg))
    (hsupp : ∀ s, some s ∈ pSeeds.support → good s)
    (hnone : P.ConcentrationReady →
      evalWith P.seedDrawLaw pSeeds none ≤
        (P.sumNumNodes (P.depth + 1) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ fuel)
    (hdom : ∀ hcr : P.ConcentrationReady,
      DomPartial P.seedDrawLaw P.seedDrawLevelWeight (P.goodSeedLaw hcr) P.idealLevelWeight 2
        (Option.map (P.truncOfSeeds (P.depth + 1)) <$> pSeeds) ps) :
    DomCoupled post fullTrunc fuel 1
      (pSeeds >>= fun os => os.elim (Pure.pure none) fun s =>
        if hg : good s then Pure.pure (some (build s hg)) else Pure.pure none) ps := by
  let k : Option P.SeedAssignment → OracleComp P.seedDrawSpec (Option P.TreeState) := fun os =>
    os.elim (Pure.pure none) fun s =>
      if hg : good s then Pure.pure (some (build s hg)) else Pure.pure none
  have heval_eq (o : Option (P.TruncSeeds (P.depth + 1))) :
      evalWith P.seedDrawLaw (Option.map fullTrunc <$> (pSeeds >>= k)) o =
        evalWith P.seedDrawLaw (Option.map (P.truncOfSeeds (P.depth + 1)) <$> pSeeds) o := by
    rw [map_bind, evalWith_bind, PMF.bind_apply, evalWith_map, PMF.map, PMF.bind_apply]
    refine PMF.tsum_mul_congr_support (evalWith P.seedDrawLaw pSeeds) fun os hos => ?_
    cases os with
    | none => simp [k, PMF.pure_apply]
    | some s =>
      have hg := hsupp s (mem_support_of_mem_support_evalWith hos)
      simp [k, fullTrunc, dite_eq_left hg, hbuild_seeds s hg, PMF.pure_apply]
  have hcost_eq : expectedCost P.seedDrawLaw P.seedDrawLevelWeight (pSeeds >>= k) =
      expectedCost P.seedDrawLaw P.seedDrawLevelWeight pSeeds := by
    rw [expectedCost_bind]
    have hz : ∀ os, expectedCost P.seedDrawLaw P.seedDrawLevelWeight (k os) = 0 := by
      rintro (_ | s)
      · simp [k]
      · dsimp only [k, Option.elim_some]
        split_ifs <;> simp
    simp only [hz, mul_zero, tsum_zero, add_zero]
  exact
    { toCost :=
        { support := fun st hst => by
            obtain ⟨os, _, hcont⟩ := mem_supportWith_bind_iff.mp hst
            cases os with
            | none => simp at hcont
            | some s =>
              dsimp only [k, Option.elim_some] at hcont
              split_ifs at hcont with hg
              · exact Option.some.inj (eq_of_mem_supportWith_pure hcont) ▸ hbuild_post s hg
              · simp at hcont
          dom := fun hcr =>
            { eval_some_le := fun ts => heval_eq (some ts) ▸ (hdom hcr).eval_some_le ts
              cost_le := by
                rw [expectedCost_map, hcost_eq]
                simpa only [expectedCost_map] using (hdom hcr).cost_le } }
      none_le := fun hcr => by
        have h := heval_eq none
        rw [evalWith_map_option_none, evalWith_map_option_none] at h
        rw [h, one_mul]
        exact hnone hcr }

private theorem domPartial_map_truncOfSeeds {hcr : P.ConcentrationReady}
    {p : OracleComp P.seedDrawSpec (Option P.SeedAssignment)} {α : Type}
    {q : OracleComp P.goodSeedSpec α} {f : α → P.TruncSeeds (P.depth + 1)}
    (h : DomPartial P.seedDrawLaw P.seedDrawLevelWeight (P.goodSeedLaw hcr)
      (fun q => P.seedDrawLevelWeight q.lvl) 2 p ((fun a => (f a).toFull) <$> q)) :
    DomPartial P.seedDrawLaw P.seedDrawLevelWeight (P.goodSeedLaw hcr) P.idealLevelWeight 2
      (Option.map (P.truncOfSeeds (P.depth + 1)) <$> p) (f <$> q) := by
  have hm := h.map (P.truncOfSeeds (P.depth + 1))
  rw [Functor.map_map] at hm
  have hcomp : (fun a => P.truncOfSeeds (P.depth + 1) (f a).toFull) = f :=
    funext fun a => truncOfSeeds_toFull (f a)
  exact hcomp ▸ hm

variable (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))

private def PaddedStateOk (d : P.PaddedDict) (sc : ℕ) (st : P.TreeState) : Prop :=
  st.sentCount = sc ∧ ∃ storeLvl, st.WellFormedPadded scheme d storeLvl

private def RawStepPost (st : P.TreeState) (d' : P.PaddedDict) (S' : Finset (Fin P.paddedUniv))
    (key : Fin P.paddedUniv) (sc : ℕ) (st' : P.TreeState) : Prop :=
  PaddedStateOk scheme d' sc st' ∧
    (st'.seeds = st.seeds ∨
      ∃ (ℓ₀ : ℕ) (hℓ₀ : ℓ₀ ≤ P.depth), st.LocalizedSubtreeRepair st' S' key ℓ₀ hℓ₀)

private def CouplesSteps (fuel : ℕ) (d d' : P.PaddedDict) (sc sc' : ℕ)
    (sts : List P.PaddedStep)
    (stepProg : P.TreeState → OracleComp P.seedDrawSpec (Option P.TreeState)) : Prop :=
  ChainSteps (P.paddedDom d) sts ∧
    (sts.map PaddedStep.postSet).getLastD (P.paddedDom d) = P.paddedDom d' ∧
    ∀ st, PaddedStateOk scheme d sc st →
      DomCoupled (PaddedStateOk scheme d' sc') fullTrunc fuel sts.length (stepProg st)
        (idealRun sts (fullTrunc st))

private theorem domCoupled_execInit (fuel : ℕ) :
    DomCoupled (PaddedStateOk scheme P.initPaddedDict P.cap) fullTrunc fuel 1
      (P.execInit fuel scheme)
      (P.initIdealTrunc (P.depth + 1) le_rfl (P.paddedDom P.initPaddedDict)) := by
  classical
  have hS₀ := P.initPaddedDict_rootBounds
  refine domCoupled_of_seedBuild
    (fun s => s.AllGoodSeeds (P.paddedDom P.initPaddedDict))
    (fun s hg => P.buildTreeFromSeeds scheme P.initPaddedDict P.cap s hg)
    (fun s hg => P.seeds_buildTreeFromSeeds scheme P.initPaddedDict P.cap s hg)
    (fun s hg => ⟨P.sentCount_buildTreeFromSeeds .., _, P.wellFormedPadded_buildTreeFromSeeds ..⟩)
    (fun _ hs => P.mem_support_execInitSeeds hS₀ hs)
    (fun hcr => P.evalWith_execInitSeeds_none_le hcr fuel hS₀)
    (fun hcr => by
      simpa only [id_map] using
        domPartial_map_truncOfSeeds (f := id)
          (P.domPartial_execInitSeeds hcr fuel P.seedDrawLevelWeight hS₀))

open scoped Classical in
private theorem domCoupled_rawBranch {scheme} {fuel : ℕ}
    {st : P.TreeState} {d d' : P.PaddedDict} {S' : Finset (Fin P.paddedUniv)} {sc : ℕ}
    {key : Fin P.paddedUniv} (hst : PaddedStateOk scheme d sc st)
    (hcard' : P.nLow 0 ≤ #S' ∧ #S' ≤ P.nHigh 0)
    (hdiff : ∀ y, (y ∈ S' ↔ y ∈ P.paddedDom d) ∨ y = key)
    (normalSt : st.seeds.AllGoodSeeds S' → P.TreeState)
    (hnorm : ∀ hgood', PaddedStateOk scheme d' sc (normalSt hgood') ∧
      (normalSt hgood').seeds = st.seeds)
    (splice : ∀ {ℓ₀ : ℕ} (hℓ₀ : ℓ₀ ≤ P.depth) (seeds' : P.SeedAssignment),
      (∀ (j : ℕ) (hj : j ≤ P.depth) (w : Fin (P.numNodes j)),
        ¬ P.InSubtree ℓ₀ (st.seeds.nodeAt ℓ₀ hℓ₀ key) j w →
          seeds'.seed j hj w = st.seeds.seed j hj w) →
      seeds'.AllGoodSeeds S' → P.TreeState)
    (hsp_fn : ∀ {ℓ₀ : ℕ} (hℓ₀ : ℓ₀ ≤ P.depth) (seeds' : P.SeedAssignment) hout hgood',
      TreeState.SplicePost scheme st (splice hℓ₀ seeds' hout hgood') d' ℓ₀
        (st.seeds.nodeAt ℓ₀ hℓ₀ key) seeds') :
    let step : P.PaddedStep :=
      { preSet := P.paddedDom d, postSet := S', key := key, diff_key := hdiff
        post_bounds := hcard' }
    DomCoupled (RawStepPost scheme st d' S' key sc) fullTrunc fuel 1
      (if hgood' : st.seeds.AllGoodSeeds S' then Pure.pure (some (normalSt hgood'))
       else execSplice fuel st.seeds S' key hcard' hgood' splice)
      (idealRun [step] (fullTrunc st)) := by
  intro step
  simp only [idealRun, runIdealTruncSteps, List.foldlM_cons, List.foldlM_nil, bind_pure, step]
  by_cases hgood' : st.seeds.AllGoodSeeds S'
  · rw [dite_eq_left hgood', stepIdealTrunc_of_allGoodSeeds hgood', map_pure]
    have ⟨hok, hsd⟩ := hnorm hgood'
    have hpure := DomCoupled.pure (P := P) (post := RawStepPost scheme st d' S' key sc)
      fullTrunc fuel ⟨hok, Or.inl hsd⟩
    dsimp only [fullTrunc] at hpure ⊢
    rw [hsd] at hpure
    exact hpure.mono_K (Nat.zero_le 1)
  · rw [dite_eq_right hgood']
    dsimp only [execSplice]
    have h_bad := TreeState.exists_hasBadSeedOn_of_not_allGoodSeeds hcard' hgood'
    obtain ⟨hbad_at, hoff⟩ := find_badSeed_spec hst.2.choose_spec.goodSeeds hdiff h_bad
    have hℓ₀ : Nat.find h_bad ≤ P.depth := (Nat.find_spec h_bad).1
    let u₀ := st.seeds.nodeAt (Nat.find h_bad) hℓ₀ key
    refine domCoupled_of_seedBuild
      (fun s => s.AllGoodSeeds S' ∧
        ∀ (j : ℕ) (hj : j ≤ P.depth) (w : Fin (P.numNodes j)),
          ¬ P.InSubtree (Nat.find h_bad) u₀ j w → s.seed j hj w = st.seeds.seed j hj w)
      (fun s hres => splice hℓ₀ s hres.2 hres.1)
      (fun s hres => (hsp_fn hℓ₀ s hres.2 hres.1).seeds)
      (fun s hres => by
        have hsp := hsp_fn hℓ₀ s hres.2 hres.1
        refine ⟨⟨hsp.sentCount.trans hst.1, hsp.wellFormedPadded⟩,
          Or.inr ⟨Nat.find h_bad, hℓ₀, ?_⟩⟩
        exact
          { bad_at_key := hbad_at
            outside_seeds := fun j hj w hnot => by
              rw [hsp.seeds]
              exact hres.2 j hj w hnot
            untouched_roots := hsp.untouched_roots
            untouched_inner := hsp.untouched_inner
            untouched_leaves := hsp.untouched_leaves })
      (fun _ hs => P.mem_support_execRehashSubtreeSeeds hcard' hoff hs)
      (fun hcr => P.evalWith_execRehashSubtreeSeeds_none_le hcr fuel hcard' hℓ₀ fun j hj =>
        hoff j (hj.le.trans hℓ₀) (P.ancestorAt hj.le u₀) fun ⟨hge, _⟩ => by omega)
      (fun hcr => domPartial_map_truncOfSeeds (f := StepTruncResult.seeds)
        (P.domPartial_execRehashSubtreeSeeds_stepIdealTrunc hcr fuel P.seedDrawLevelWeight
          hcard' hℓ₀ hbad_at hoff))

private theorem domCoupled_execRawInsertFresh {scheme} {fuel : ℕ}
    {st : P.TreeState} {d : P.PaddedDict} {sc : ℕ} (hst : PaddedStateOk scheme d sc st)
    {x : Fin P.paddedUniv} (hx_fresh : x ∉ P.paddedDom d) (v : Fin P.valBound)
    (hcard' : P.nLow 0 ≤ #(Insert.insert x (P.paddedDom d)) ∧
      #(Insert.insert x (P.paddedDom d)) ≤ P.nHigh 0) :
    DomCoupled (RawStepPost scheme st (Function.update d x (some v))
        (Insert.insert x (P.paddedDom d)) x sc) fullTrunc fuel 1
      (st.execRawInsertFresh fuel scheme x v)
      (idealRun [P.mkInsertStep (P.paddedDom d) x hcard'] (fullTrunc st)) := by
  have h_wf : ∃ sl, st.WellFormedPadded scheme d sl ∧ x ∉ P.paddedDom d ∧
      (P.nLow 0 ≤ #(Insert.insert x (P.paddedDom d)) ∧
        #(Insert.insert x (P.paddedDom d)) ≤ P.nHigh 0) :=
    ⟨hst.2.choose, hst.2.choose_spec, hx_fresh, hcard'⟩
  unfold TreeState.execRawInsertFresh
  rw [show st.rawQuery scheme = d from funext (st.rawQuery_eq hst.2.choose_spec)]
  dsimp only
  rw [dite_eq_left h_wf]
  have ⟨hwf₀, hx₀, _⟩ := Classical.choose_spec h_wf
  exact domCoupled_rawBranch (fuel := fuel) hst hcard'
    (fun y => if hyx : y = x then Or.inr hyx else Or.inl (by simp [Finset.mem_insert, hyx]))
    (fun hg => st.normalInsertFresh hwf₀ x v hx₀ hg)
    (fun hg => ⟨⟨(st.sentCount_normalInsertFresh hwf₀ x v hx₀ hg).trans hst.1,
        _, st.wellFormedPadded_normalInsertFresh hwf₀ x v hx₀ hg⟩,
      st.seeds_normalInsertFresh hwf₀ x v hx₀ hg⟩)
    _ (fun hℓ₀ s hout hg' => st.rehashSubtreeInsert_spec hwf₀ x hx₀ v hℓ₀ _ rfl s hout hg')

private theorem domCoupled_execRawDeleteMem {scheme} {fuel : ℕ}
    {st : P.TreeState} {d : P.PaddedDict} {sc : ℕ} (hst : PaddedStateOk scheme d sc st)
    {z : Fin P.paddedUniv} (hz : z ∈ P.paddedDom d)
    (hcard' : P.nLow 0 ≤ #((P.paddedDom d).erase z) ∧
      #((P.paddedDom d).erase z) ≤ P.nHigh 0) :
    DomCoupled (RawStepPost scheme st (Function.update d z none)
        ((P.paddedDom d).erase z) z sc) fullTrunc fuel 1
      (st.execRawDeleteMem fuel scheme z)
      (idealRun [P.mkDeleteStep (P.paddedDom d) z hcard'] (fullTrunc st)) := by
  have h_wf : ∃ sl, st.WellFormedPadded scheme d sl ∧ z ∈ P.paddedDom d ∧
      (P.nLow 0 ≤ #((P.paddedDom d).erase z) ∧ #((P.paddedDom d).erase z) ≤ P.nHigh 0) :=
    ⟨hst.2.choose, hst.2.choose_spec, hz, hcard'⟩
  unfold TreeState.execRawDeleteMem
  rw [show st.rawQuery scheme = d from funext (st.rawQuery_eq hst.2.choose_spec)]
  dsimp only
  rw [dite_eq_left h_wf]
  have ⟨hwf₀, hz₀, _⟩ := Classical.choose_spec h_wf
  exact domCoupled_rawBranch (fuel := fuel) hst hcard'
    (fun y => if hyz : y = z then Or.inr hyz else Or.inl (by simp [Finset.mem_erase, hyz]))
    (fun _ => st.normalDeleteMem scheme z)
    (fun hg => by
      obtain ⟨hsc, hsd, sl', hwf'⟩ := TreeState.wellFormedPadded_normalDeleteMem hwf₀ hz₀ hg
      exact ⟨⟨hsc.trans hst.1, sl', hwf'⟩, hsd⟩)
    _ (fun hℓ₀ s hout hg' => st.rehashSubtreeDelete_spec hwf₀ z hz₀ hℓ₀ _ rfl s hout hg')

private theorem exists_domCoupled_insertFull (fuel : ℕ) {d : P.PaddedDict} {sc : ℕ}
    {dict : Dictionary.State P.univ} (hm : P.MatchesExternal d sc dict) (u : Fin P.univ)
    (v : Fin P.valBound) (hmem : ¬ (d (P.embedReal u)).isSome)
    (hlt_cap : (Dictionary.dom dict).card < P.cap) (hlt_pad : ¬ #(P.paddedDom d) < P.cap) :
    ∃ (d' : P.PaddedDict) (sc' : ℕ) (sts : List P.PaddedStep),
      P.MatchesExternal d' sc' (Function.update dict u (some v.val)) ∧ sts.length ≤ 2 ∧
      CouplesSteps scheme fuel d d' sc sc' sts (fun st => st.execInsert fuel scheme u v) := by
  let x := P.embedReal u
  have hx_fresh : x ∉ P.paddedDom d := mt (P.mem_paddedDom_iff d x).mp hmem
  have hcard_d : #(P.paddedDom d) = P.cap := by
    have hhi := hm.card_hi
    omega
  have hsc_pos : 0 < sc := by
    have hcard_eq := P.card_paddedDom_eq hm
    omega
  have hsc_ok : 0 < sc ∧ sc ≤ P.cap := ⟨hsc_pos, hm.sentCount_le⟩
  let s_last := P.sentinelKey ⟨sc - 1, by omega⟩
  have hs_mem : s_last ∈ P.paddedDom d :=
    (hm.sentinelKey_mem_paddedDom_iff ⟨sc - 1, by omega⟩).mpr (Nat.sub_lt hsc_pos Nat.one_pos)
  have hcard₁ := card_erase_bounds_of_eq_cap hs_mem hcard_d
  let d₁ := Function.update d s_last none
  have hdom₁ : P.paddedDom d₁ = (P.paddedDom d).erase s_last := P.paddedDom_update_none d s_last
  have hx_fresh₁ : x ∉ P.paddedDom d₁ := hdom₁ ▸ Finset.notMem_mono (erase_subset _ _) hx_fresh
  have hcard₂ := card_insert_bounds_of_eq_pred_cap hx_fresh₁
    (by rw [hdom₁, card_erase_of_mem hs_mem, hcard_d])
  let st₁ := P.mkDeleteStep (P.paddedDom d) s_last hcard₁
  let st₂ := P.mkInsertStep (P.paddedDom d₁) x hcard₂
  refine ⟨Function.update d₁ x (some v), sc - 1, [st₁, st₂],
    hm.insert_fresh_full hx_fresh hlt_pad hsc_ok v, by simp,
    ⟨rfl, hdom₁, trivial⟩, (P.paddedDom_update_some d₁ x v).symm, fun st hst => ?_⟩
  dsimp only
  unfold TreeState.execInsert
  rw [show st.rawQuery scheme = d from funext (st.rawQuery_eq hst.2.choose_spec), hst.1]
  dsimp only
  rw [ite_eq_right hmem, ite_eq_right hlt_pad, dite_eq_left hsc_ok,
    show [st₁, st₂] = [st₁] ++ [st₂] from rfl, idealRun_append]
  exact ((domCoupled_execRawDeleteMem hst hs_mem hcard₁).mono_post fun _ h => h.1).bind
    fun st_mid hmid => by
      simpa only [fullTrunc, st_mid.seeds_withSentCount (sc - 1)] using
        (domCoupled_execRawInsertFresh
          ⟨rfl, hmid.2.choose, hmid.2.choose_spec.withSentCount (sc - 1)⟩ hx_fresh₁ v
          hcard₂).mono_post fun _ h => h.1

private theorem exists_domCoupled_execInsert (fuel : ℕ) {d : P.PaddedDict} {sc : ℕ}
    {dict : Dictionary.State P.univ} (hm : P.MatchesExternal d sc dict) (u : Fin P.univ)
    (v : Fin P.valBound) (hcap : u ∈ Dictionary.dom dict ∨ (Dictionary.dom dict).card < P.cap) :
    ∃ (d' : P.PaddedDict) (sc' : ℕ) (sts : List P.PaddedStep),
      P.MatchesExternal d' sc' (Function.update dict u (some v.val)) ∧ sts.length ≤ 2 ∧
      CouplesSteps scheme fuel d d' sc sc' sts (fun st => st.execInsert fuel scheme u v) := by
  let x := P.embedReal u
  have hreal_iff : (d x).isSome ↔ u ∈ Dictionary.dom dict := by
    simp only [Dictionary.dom, mem_filter, Finset.mem_univ, true_and, ← hm.real_eq u,
      Option.isSome_map, x]
  by_cases hmem : (d x).isSome
  · refine ⟨Function.update d x (some v), sc, [], hm.overwrite hmem v, by simp, trivial, ?_,
      fun st hst => ?_⟩
    · rw [List.map_nil, List.getLastD_nil, P.paddedDom_update_some,
        insert_eq_of_mem ((P.mem_paddedDom_iff d x).mpr hmem)]
    · dsimp only
      unfold TreeState.execInsert
      rw [show st.rawQuery scheme = d from funext (st.rawQuery_eq hst.2.choose_spec)]
      dsimp only
      rw [ite_eq_left hmem]
      have hok : PaddedStateOk scheme (Function.update d x (some v)) sc
          (st.rawOverwrite scheme x v) :=
        ⟨(st.sentCount_rawOverwrite scheme x v).trans hst.1, _,
          st.wellFormedPadded_rawOverwrite hst.2.choose_spec ((P.mem_paddedDom_iff d x).mpr hmem) v⟩
      simpa only [List.length_nil, fullTrunc, st.seeds_rawOverwrite scheme x v, idealRun,
        runIdealTruncSteps, List.foldlM_nil] using
        DomCoupled.pure (P := P) (post := PaddedStateOk scheme (Function.update d x (some v)) sc)
          fullTrunc fuel hok
  · have hlt_cap : (Dictionary.dom dict).card < P.cap :=
      hcap.resolve_left (mt hreal_iff.mpr hmem)
    have hx_fresh : x ∉ P.paddedDom d := mt (P.mem_paddedDom_iff d x).mp hmem
    by_cases hlt_pad : #(P.paddedDom d) < P.cap
    · have hcard_lo := hm.card_lo
      have hcard' := card_insert_bounds_of_eq_pred_cap hx_fresh (by omega)
      refine ⟨Function.update d x (some v), sc, [P.mkInsertStep (P.paddedDom d) x hcard'],
        hm.insert_fresh_lt hx_fresh hlt_pad v, by simp, ⟨rfl, trivial⟩,
        (P.paddedDom_update_some d x v).symm, fun st hst => ?_⟩
      dsimp only
      unfold TreeState.execInsert
      rw [show st.rawQuery scheme = d from funext (st.rawQuery_eq hst.2.choose_spec)]
      dsimp only
      rw [ite_eq_right hmem, ite_eq_left hlt_pad]
      exact (domCoupled_execRawInsertFresh hst hx_fresh v hcard').mono_post fun _ h => h.1
    · exact exists_domCoupled_insertFull scheme fuel hm u v hmem hlt_cap hlt_pad

private theorem exists_domCoupled_deleteLt (fuel : ℕ) {d : P.PaddedDict} {sc : ℕ}
    {dict : Dictionary.State P.univ} (hm : P.MatchesExternal d sc dict) (u : Fin P.univ)
    (hmem : (d (P.embedReal u)).isSome) (hge_cap : ¬ P.cap ≤ #(P.paddedDom d)) :
    ∃ (d' : P.PaddedDict) (sc' : ℕ) (sts : List P.PaddedStep),
      P.MatchesExternal d' sc' (Function.update dict u none) ∧ sts.length ≤ 2 ∧
      CouplesSteps scheme fuel d d' sc sc' sts (fun st => st.execDelete fuel scheme u) := by
  let x := P.embedReal u
  have hx_dom : x ∈ P.paddedDom d := (P.mem_paddedDom_iff d x).mpr hmem
  have hdom_pos : 1 ≤ (Dictionary.dom dict).card := Finset.card_pos.mpr ⟨u, by
    simpa [Dictionary.dom, ← hm.real_eq u] using hmem⟩
  have hcard_d : #(P.paddedDom d) = P.cap - 1 := by
    have hlo := hm.card_lo
    omega
  have hsc_lt : sc < P.cap := by
    have hcard_eq := P.card_paddedDom_eq hm
    omega
  let s_new := P.sentinelKey ⟨sc, hsc_lt⟩
  have hs_fresh : s_new ∉ P.paddedDom d :=
    mt (hm.sentinelKey_mem_paddedDom_iff ⟨sc, hsc_lt⟩).mp (Nat.lt_irrefl sc)
  have hcard₁ := card_insert_bounds_of_eq_pred_cap hs_fresh hcard_d
  let d₁ := Function.update d s_new (some ⟨0, P.val_pos⟩)
  have hdom₁ : P.paddedDom d₁ = Insert.insert s_new (P.paddedDom d) :=
    P.paddedDom_update_some d s_new _
  have hx_dom₁ : x ∈ P.paddedDom d₁ := hdom₁ ▸ mem_insert_of_mem hx_dom
  have hcard₁' : #(P.paddedDom d₁) = P.cap := by
    rw [hdom₁, card_insert_of_notMem hs_fresh, hcard_d]
    have h2 := P.two_le_cap
    omega
  have hcard₂ := card_erase_bounds_of_eq_cap hx_dom₁ hcard₁'
  let st₁ := P.mkInsertStep (P.paddedDom d) s_new hcard₁
  let st₂ := P.mkDeleteStep (P.paddedDom d₁) x hcard₂
  refine ⟨Function.update d₁ x none, sc + 1, [st₁, st₂],
    hm.delete_lt hx_dom hge_cap hsc_lt, by simp,
    ⟨rfl, hdom₁, trivial⟩, (P.paddedDom_update_none d₁ x).symm, fun st hst => ?_⟩
  dsimp only
  unfold TreeState.execDelete
  rw [show st.rawQuery scheme = d from funext (st.rawQuery_eq hst.2.choose_spec), hst.1]
  dsimp only
  rw [ite_eq_right (by simp [hmem]), ite_eq_right hge_cap, dite_eq_left hsc_lt,
    show [st₁, st₂] = [st₁] ++ [st₂] from rfl, idealRun_append]
  exact ((domCoupled_execRawInsertFresh hst hs_fresh ⟨0, P.val_pos⟩ hcard₁).mono_post
    fun _ h => h.1).bind fun st_mid hmid => by
      simpa only [fullTrunc, st_mid.seeds_withSentCount (sc + 1)] using
        (domCoupled_execRawDeleteMem
          ⟨rfl, hmid.2.choose, hmid.2.choose_spec.withSentCount (sc + 1)⟩ hx_dom₁
          hcard₂).mono_post fun _ h => h.1

private theorem exists_domCoupled_execDelete (fuel : ℕ) {d : P.PaddedDict} {sc : ℕ}
    {dict : Dictionary.State P.univ} (hm : P.MatchesExternal d sc dict) (u : Fin P.univ) :
    ∃ (d' : P.PaddedDict) (sc' : ℕ) (sts : List P.PaddedStep),
      P.MatchesExternal d' sc' (Function.update dict u none) ∧ sts.length ≤ 2 ∧
      CouplesSteps scheme fuel d d' sc sc' sts (fun st => st.execDelete fuel scheme u) := by
  by_cases hmem : (d (P.embedReal u)).isSome
  · have hx_dom : P.embedReal u ∈ P.paddedDom d := (P.mem_paddedDom_iff d _).mpr hmem
    by_cases hge_cap : P.cap ≤ #(P.paddedDom d)
    · have hhi := hm.card_hi
      have hcard' := card_erase_bounds_of_eq_cap hx_dom (by omega)
      refine ⟨Function.update d (P.embedReal u) none, sc,
        [P.mkDeleteStep (P.paddedDom d) (P.embedReal u) hcard'],
        hm.delete_ge hx_dom hge_cap, by simp, ⟨rfl, trivial⟩,
        (P.paddedDom_update_none d _).symm, fun st hst => ?_⟩
      dsimp only
      unfold TreeState.execDelete
      rw [show st.rawQuery scheme = d from funext (st.rawQuery_eq hst.2.choose_spec)]
      dsimp only
      rw [ite_eq_right (by simp [hmem]), ite_eq_left hge_cap]
      exact (domCoupled_execRawDeleteMem hst hx_dom hcard').mono_post fun _ h => h.1
    · exact exists_domCoupled_deleteLt scheme fuel hm u hmem hge_cap
  · have hdict_eq : Function.update dict u none = dict :=
      Function.update_eq_self_iff.mpr
        (by rw [← hm.real_eq u, Option.not_isSome_iff_eq_none.mp hmem, Option.map_none])
    refine ⟨d, sc, [], hdict_eq.symm ▸ hm, by simp, trivial, rfl, fun st hst => ?_⟩
    dsimp only
    unfold TreeState.execDelete
    rw [show st.rawQuery scheme = d from funext (st.rawQuery_eq hst.2.choose_spec)]
    dsimp only
    rw [ite_eq_left (by simp [hmem])]
    simpa only [List.length_nil, idealRun, runIdealTruncSteps, List.foldlM_nil] using
      DomCoupled.pure (P := P) (post := PaddedStateOk scheme d sc) fullTrunc fuel hst

private theorem exists_domCoupled_execOp (fuel : ℕ) {d : P.PaddedDict} {sc : ℕ}
    {dict : Dictionary.State P.univ} (hm : P.MatchesExternal d sc dict) (o : Dynamic.Op P.univ)
    (hval : (Dynamic.spec P.univ P.valBound P.cap).valid dict o) :
    let res := (Dynamic.spec P.univ P.valBound P.cap).stepFn dict o
    ∃ (d' : P.PaddedDict) (sc' : ℕ) (sts : List P.PaddedStep),
      P.MatchesExternal d' sc' res.1 ∧
      sts.length ≤ (if o.isUpdate then 2 else 0) ∧
      ChainSteps (P.paddedDom d) sts ∧
      (sts.map PaddedStep.postSet).getLastD (P.paddedDom d) = P.paddedDom d' ∧
      ∀ st, PaddedStateOk scheme d sc st →
        DomCoupled (fun p : P.TreeState × o.Result => PaddedStateOk scheme d' sc' p.1 ∧ p.2 = res.2)
          fullTrunc₁ fuel sts.length (st.execOp fuel scheme o) (idealRun sts (fullTrunc st)) := by
  cases o with
  | query u =>
    refine ⟨d, sc, [], hm, by simp, trivial, rfl, fun st hst => ?_⟩
    have hq : st.query scheme u = dict u :=
      TreeState.query_eq_apply ⟨d, hst.2.choose, hst.1 ▸ hm, hst.2.choose_spec⟩ u
    simpa only [List.length_nil, TreeState.execOp, idealRun, runIdealTruncSteps,
      List.foldlM_nil] using
      DomCoupled.pure (P := P)
        (post := fun p : P.TreeState × Option ℕ => PaddedStateOk scheme d sc p.1 ∧ p.2 = dict u)
        fullTrunc₁ fuel ⟨hst, hq⟩
  | insert u v =>
    obtain ⟨hcap_raw, hv⟩ := hval
    have hcap : u ∈ Dictionary.dom dict ∨ (Dictionary.dom dict).card < P.cap :=
      hcap_raw.symm.imp Dictionary.mem_dom_iff_isSome.mpr id
    obtain ⟨d', sc', sts, hm', hlen, hch, hlast, hc⟩ :=
      exists_domCoupled_execInsert scheme fuel hm u ⟨v, hv⟩ hcap
    refine ⟨d', sc', sts, hm', hlen, hch, hlast, fun st hst => ?_⟩
    dsimp only [TreeState.execOp]
    rw [dite_eq_left hv]
    exact (hc st hst).map (·, ()) (fun _ h => ⟨h, rfl⟩) (fun _ => rfl)
  | delete u =>
    obtain ⟨d', sc', sts, hm', hlen, hch, hlast, hc⟩ :=
      exists_domCoupled_execDelete scheme fuel hm u
    refine ⟨d', sc', sts, hm', hlen, hch, hlast, fun st hst => ?_⟩
    exact (hc st hst).map (·, ()) (fun _ h => ⟨h, rfl⟩) (fun _ => rfl)

private theorem exists_domCoupled_execSteps (fuel : ℕ) :
    ∀ (ops : List (Dynamic.Op P.univ)) {d : P.PaddedDict} {sc : ℕ}
      {dict : Dictionary.State P.univ},
      P.MatchesExternal d sc dict →
      (Dynamic.spec P.univ P.valBound P.cap).ValidHistory dict ops →
      let res := (Dynamic.spec P.univ P.valBound P.cap).run dict ops
      ∃ (d' : P.PaddedDict) (sc' : ℕ) (sts : List P.PaddedStep),
        P.MatchesExternal d' sc' res.1 ∧
        sts.length ≤ 2 * ops.countP Dynamic.Op.isUpdate ∧
        ChainSteps (P.paddedDom d) sts ∧
        ∀ st, PaddedStateOk scheme d sc st →
          DomCoupled
            (fun p : P.TreeState × List (Sigma (@Dynamic.Op.Result P.univ)) =>
              PaddedStateOk scheme d' sc' p.1 ∧ p.2 = res.2)
            fullTrunc₁ fuel sts.length (P.execSteps fuel scheme ops st)
            (idealRun sts (fullTrunc st))
  | [], d, sc, _, hm, _ =>
    ⟨d, sc, [], hm, by simp, trivial, fun _ hst =>
      DomCoupled.pure (P := P)
        (post := fun p : P.TreeState × List (Sigma (@Dynamic.Op.Result P.univ)) =>
          PaddedStateOk scheme d sc p.1 ∧ p.2 = [])
        fullTrunc₁ fuel ⟨hst, rfl⟩⟩
  | o :: ops, d, sc, dict, hm, ⟨hval, hvh_rest⟩ => by
    obtain ⟨d₁, sc₁, sts₁, hm₁, hlen₁, hch₁, hlast₁, hc₁⟩ :=
      exists_domCoupled_execOp scheme fuel hm o hval
    obtain ⟨d₂, sc₂, sts₂, hm₂, hlen₂, hch₂, hc₂⟩ :=
      exists_domCoupled_execSteps fuel ops hm₁ hvh_rest
    refine ⟨d₂, sc₂, sts₁ ++ sts₂, hm₂, ?_, hch₁.append (hlast₁.symm ▸ hch₂), fun st hst => ?_⟩
    · rw [List.length_append, List.countP_cons]
      cases o <;> simp only [Dynamic.Op.isUpdate, ↓reduceIte, Bool.false_eq_true,
        Nat.add_zero] at hlen₁ ⊢ <;> omega
    · rw [List.length_append, idealRun_append]
      exact (hc₁ st hst).bind fun p₁ ⟨hp₁, hr₁⟩ =>
        (hc₂ p₁.1 hp₁).map (fun p₂ => (p₂.1, ⟨o, p₁.2⟩ :: p₂.2))
          (fun _ ⟨h2, htr2⟩ => ⟨h2, by simp [StateTransitionSpec.run, hr₁, htr2]⟩)
          (fun _ => rfl)

private theorem exists_domCoupled_execHistory (fuel : ℕ) {ops : List (Dynamic.Op P.univ)}
    (hvh : (Dynamic.spec P.univ P.valBound P.cap).ValidHistory (Dictionary.empty P.univ) ops) :
    let res := (Dynamic.spec P.univ P.valBound P.cap).run (Dictionary.empty P.univ) ops
    ∃ (d' : P.PaddedDict) (sc' : ℕ) (sts : List P.PaddedStep),
      P.MatchesExternal d' sc' res.1 ∧
      sts.length ≤ 2 * ops.countP Dynamic.Op.isUpdate ∧
      ChainSteps (P.paddedDom P.initPaddedDict) sts ∧
      DomCoupled
        (fun p : P.TreeState × List (Sigma (@Dynamic.Op.Result P.univ)) =>
          PaddedStateOk scheme d' sc' p.1 ∧ p.2 = res.2)
        fullTrunc₁ fuel (1 + sts.length) (P.execHistory fuel scheme ops)
        (P.execIdealTruncHistory (P.depth + 1) le_rfl (P.paddedDom P.initPaddedDict) sts) := by
  obtain ⟨d', sc', sts, hm', hlen, hch, hc_steps⟩ :=
    exists_domCoupled_execSteps scheme fuel ops P.matchesExternal_initPaddedDict hvh
  exact ⟨d', sc', sts, hm', hlen, hch, (domCoupled_execInit scheme fuel).bind hc_steps⟩

private theorem exists_costCoupled_execSteps_uncond (fuel : ℕ) :
    ∀ (ops : List (Dynamic.Op P.univ)) {d : P.PaddedDict} {sc : ℕ}
      {dict : Dictionary.State P.univ},
      P.MatchesExternal d sc dict →
      ∃ sts : List P.PaddedStep,
        sts.length ≤ 2 * ops.countP Dynamic.Op.isUpdate ∧
        ChainSteps (P.paddedDom d) sts ∧
        ∀ st, PaddedStateOk scheme d sc st →
          CostCoupled (fun _ : P.TreeState × List (Sigma (@Dynamic.Op.Result P.univ)) => True)
            fullTrunc₁ (P.execSteps fuel scheme ops st) (idealRun sts (fullTrunc st))
  | [], _, _, _, _ =>
    ⟨[], by simp, trivial, fun _ _ => CostCoupled.pure fullTrunc₁ trivial⟩
  | o :: ops, d, sc, dict, hm => by
    have hstep_cost :
        (∃ (d₁ : P.PaddedDict) (sc₁ : ℕ) (dict₁ : Dictionary.State P.univ)
            (sts₁ : List P.PaddedStep),
          P.MatchesExternal d₁ sc₁ dict₁ ∧
          sts₁.length ≤ (if o.isUpdate then 2 else 0) ∧
          ChainSteps (P.paddedDom d) sts₁ ∧
          (sts₁.map PaddedStep.postSet).getLastD (P.paddedDom d) = P.paddedDom d₁ ∧
          ∀ st, PaddedStateOk scheme d sc st →
            CostCoupled (fun p : P.TreeState × o.Result => PaddedStateOk scheme d₁ sc₁ p.1)
              fullTrunc₁ (st.execOp fuel scheme o) (idealRun sts₁ (fullTrunc st))) ∨
        (∀ st, PaddedStateOk scheme d sc st → st.execOp fuel scheme o = pure none) := by
      cases o with
      | query u =>
        obtain ⟨d₁, sc₁, sts₁, hm₁, hlen₁, hch₁, hlast₁, hc₁⟩ :=
          exists_domCoupled_execOp scheme fuel hm (.query u) trivial
        exact Or.inl ⟨d₁, sc₁, _, sts₁, hm₁, hlen₁, hch₁, hlast₁, fun st hst =>
          (hc₁ st hst).toCost.mono_post fun _ h => h.1⟩
      | delete u =>
        obtain ⟨d₁, sc₁, sts₁, hm₁, hlen₁, hch₁, hlast₁, hc₁⟩ :=
          exists_domCoupled_execOp scheme fuel hm (.delete u) trivial
        exact Or.inl ⟨d₁, sc₁, _, sts₁, hm₁, hlen₁, hch₁, hlast₁, fun st hst =>
          (hc₁ st hst).toCost.mono_post fun _ h => h.1⟩
      | insert u v =>
        by_cases hv : v < P.valBound
        · by_cases hcap : u ∈ Dictionary.dom dict ∨ (Dictionary.dom dict).card < P.cap
          · obtain ⟨d₁, sc₁, sts₁, hm₁, hlen₁, hch₁, hlast₁, hc₁⟩ :=
              exists_domCoupled_execInsert scheme fuel hm u ⟨v, hv⟩ hcap
            refine Or.inl ⟨d₁, sc₁, _, sts₁, hm₁, hlen₁, hch₁, hlast₁, fun st hst => ?_⟩
            dsimp only [TreeState.execOp]
            rw [dite_eq_left hv]
            exact (hc₁ st hst).toCost.map (·, ()) (fun _ h => h) (fun _ => rfl)
          · push Not at hcap
            refine Or.inl ⟨d, sc, dict, [], hm, by simp, trivial, rfl, fun st hst => ?_⟩
            have hwf : st.WellFormed scheme dict := ⟨d, hst.2.choose, hst.1 ▸ hm, hst.2.choose_spec⟩
            dsimp only [TreeState.execOp]
            rw [dite_eq_left hv, st.execInsert_of_full_no_sentinels fuel hwf hcap.1 hcap.2,
              map_pure, Option.map_some]
            simpa only [idealRun, runIdealTruncSteps, List.foldlM_nil] using
              CostCoupled.pure (P := P) (post := fun p : P.TreeState × Unit =>
                PaddedStateOk scheme d sc p.1) fullTrunc₁ hst
        · exact Or.inr fun _ _ => dite_eq_right hv
    rcases hstep_cost with ⟨d₁, sc₁, dict₁, sts₁, hm₁, hlen₁, hch₁, hlast₁, hc₁⟩ | hnone
    · obtain ⟨sts₂, hlen₂, hch₂, hc₂⟩ := exists_costCoupled_execSteps_uncond fuel ops hm₁
      refine ⟨sts₁ ++ sts₂, ?_, hch₁.append (hlast₁.symm ▸ hch₂), fun st hst => ?_⟩
      · rw [List.length_append, List.countP_cons]
        cases o <;> simp only [Dynamic.Op.isUpdate, ↓reduceIte, Bool.false_eq_true,
          Nat.add_zero] at hlen₁ ⊢ <;> omega
      · rw [idealRun_append]
        exact (hc₁ st hst).bind fun p₁ hp₁ =>
          (hc₂ p₁.1 hp₁).map (fun p₂ => (p₂.1, ⟨o, p₁.2⟩ :: p₂.2))
            (fun _ _ => trivial) (fun _ => rfl)
    · refine ⟨[], Nat.zero_le _, trivial, fun st hst => ?_⟩
      dsimp only [execSteps]
      rw [hnone st hst, pure_bind, Option.elim_none]
      exact CostCoupled.pure_none _ _ _

end Coupling

/-! ## Section 3: Localized Subtree Splicing, Functional Refinement, and Failure Decay -/

section RefinementImplicit

variable {P : TreeSchedule}
  {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}

/-- Supported `some st'` outputs of `execRawInsertFresh` preserve `sentCount`, establish
`WellFormedPadded` on `Function.update d x (some v)`, and either keep all seeds or witness
`LocalizedSubtreeRepair` for a failing subtree `(ℓ₀, nodeAt ℓ₀ x)` (note that
`rehashSubtreeInsert` pulls spliced components from canonical `buildTreeFromSeeds` and may rebuild
strict ancestors at `1 ≤ j < ℓ₀` when `2 ≤ ℓ₀`, so `LocalizedSubtreeRepair` excludes strict
ancestors along `x`'s path). -/
theorem TreeState.mem_support_execRawInsertFresh_untouched {fuel : ℕ}
    {st st' : P.TreeState} {d : P.PaddedDict} {storeLvl : Fin P.paddedUniv → ℕ}
    (hwf : st.WellFormedPadded scheme d storeLvl) (x : Fin P.paddedUniv) (v : Fin P.valBound)
    (hst' : some st' ∈ (st.execRawInsertFresh fuel scheme x v).support) :
    st'.sentCount = st.sentCount ∧
      (st'.seeds = st.seeds ∨
        ∃ (ℓ₀ : ℕ) (hℓ₀ : ℓ₀ ≤ P.depth),
          st.LocalizedSubtreeRepair st' (Insert.insert x (P.paddedDom d)) x ℓ₀ hℓ₀) ∧
      ∃ storeLvl' : Fin P.paddedUniv → ℕ,
        st'.WellFormedPadded scheme (Function.update d x (some v)) storeLvl' := by
  classical
  have hd : st.rawQuery scheme = d := funext (st.rawQuery_eq hwf)
  obtain ⟨⟨_, _, hx, hcard⟩, _⟩ :=
    mem_support_dite_none (by simpa only [TreeState.execRawInsertFresh, hd] using hst')
  obtain ⟨⟨hsc, hwf'⟩, hloc⟩ :=
    (domCoupled_execRawInsertFresh ⟨rfl, storeLvl, hwf⟩ hx v hcard).toCost.support st' hst'
  exact ⟨hsc, hloc, hwf'⟩

/-- Supported `some st'` outputs of `execRawDeleteMem` preserve `sentCount`, establish
`WellFormedPadded` on `Function.update d z none`, and either keep all seeds or witness
`LocalizedSubtreeRepair` for a failing subtree `(ℓ₀, nodeAt ℓ₀ z)` (note that the original
post-deletion splice `rehashSubtreeDelete` pulls spliced components from canonical
`buildTreeFromSeeds` and may rebuild strict ancestors at `1 ≤ j < ℓ₀` when `2 ≤ ℓ₀`, so
`LocalizedSubtreeRepair` excludes strict ancestors along `z`'s path). -/
theorem TreeState.mem_support_execRawDeleteMem_untouched {fuel : ℕ}
    {st st' : P.TreeState} {d : P.PaddedDict} {storeLvl : Fin P.paddedUniv → ℕ}
    (hwf : st.WellFormedPadded scheme d storeLvl) (z : Fin P.paddedUniv)
    (hst' : some st' ∈ (st.execRawDeleteMem fuel scheme z).support) :
    st'.sentCount = st.sentCount ∧
      (st'.seeds = st.seeds ∨
        ∃ (ℓ₀ : ℕ) (hℓ₀ : ℓ₀ ≤ P.depth),
          st.LocalizedSubtreeRepair st' ((P.paddedDom d).erase z) z ℓ₀ hℓ₀) ∧
      ∃ storeLvl' : Fin P.paddedUniv → ℕ,
        st'.WellFormedPadded scheme (Function.update d z none) storeLvl' := by
  classical
  have hd : st.rawQuery scheme = d := funext (st.rawQuery_eq hwf)
  obtain ⟨⟨_, _, hz, hcard⟩, _⟩ :=
    mem_support_dite_none (by simpa only [TreeState.execRawDeleteMem, hd] using hst')
  obtain ⟨⟨hsc, hwf'⟩, hloc⟩ :=
    (domCoupled_execRawDeleteMem ⟨rfl, storeLvl, hwf⟩ hz hcard).toCost.support st' hst'
  exact ⟨hsc, hloc, hwf'⟩

/-- Geometric failure decay for `execRawInsertFresh` under valid preconditions: at most
`sumNumNodes (depth + 1) * 2⁻¹ ^ fuel`. -/
theorem TreeState.evalWith_execRawInsertFresh_none_le (hcr : P.ConcentrationReady) (fuel : ℕ)
    {st : P.TreeState} {d : P.PaddedDict} {storeLvl : Fin P.paddedUniv → ℕ}
    (hwf : st.WellFormedPadded scheme d storeLvl) {x : Fin P.paddedUniv}
    (hx_fresh : x ∉ P.paddedDom d) (v : Fin P.valBound)
    (hcard' : P.nLow 0 ≤ #(Insert.insert x (P.paddedDom d)) ∧
      #(Insert.insert x (P.paddedDom d)) ≤ P.nHigh 0) :
    evalWith P.seedDrawLaw (st.execRawInsertFresh fuel scheme x v) none ≤
      (P.sumNumNodes (P.depth + 1) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ fuel := by
  simpa only [one_mul] using
    (domCoupled_execRawInsertFresh ⟨rfl, storeLvl, hwf⟩ hx_fresh v hcard').none_le hcr

/-- Geometric failure decay for `execRawDeleteMem` under valid preconditions: at most
`sumNumNodes (depth + 1) * 2⁻¹ ^ fuel`. -/
theorem TreeState.evalWith_execRawDeleteMem_none_le (hcr : P.ConcentrationReady) (fuel : ℕ)
    {st : P.TreeState} {d : P.PaddedDict} {storeLvl : Fin P.paddedUniv → ℕ}
    (hwf : st.WellFormedPadded scheme d storeLvl) {z : Fin P.paddedUniv}
    (hz : z ∈ P.paddedDom d)
    (hcard' : P.nLow 0 ≤ #((P.paddedDom d).erase z) ∧
      #((P.paddedDom d).erase z) ≤ P.nHigh 0) :
    evalWith P.seedDrawLaw (st.execRawDeleteMem fuel scheme z) none ≤
      (P.sumNumNodes (P.depth + 1) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ fuel := by
  simpa only [one_mul] using
    (domCoupled_execRawDeleteMem ⟨rfl, storeLvl, hwf⟩ hz hcard').none_le hcr

/-- Every supported `some st₀` output of `execInit` is `WellFormed` for `Dictionary.empty`. -/
theorem mem_support_execInit {fuel : ℕ} {st₀ : P.TreeState}
    (hst₀ : some st₀ ∈ (P.execInit fuel scheme).support) :
    st₀.WellFormed scheme (Dictionary.empty P.univ) := by
  have ⟨hsc, sl, hwfp⟩ := (domCoupled_execInit scheme fuel).toCost.support st₀ hst₀
  exact ⟨P.initPaddedDict, sl, hsc ▸ P.matchesExternal_initPaddedDict, hwfp⟩

/-- Every supported `some st'` output of `execInsert` is `WellFormed` for `Function.update`. -/
theorem TreeState.mem_support_execInsert {fuel : ℕ} {st st' : P.TreeState}
    {dict : Dictionary.State P.univ} (hwf : st.WellFormed scheme dict) (u : Fin P.univ)
    (v : Fin P.valBound) (hcap : u ∈ Dictionary.dom dict ∨ (Dictionary.dom dict).card < P.cap)
    (hst' : some st' ∈ (st.execInsert fuel scheme u v).support) :
    st'.WellFormed scheme (Function.update dict u (some v.val)) := by
  obtain ⟨d, sl, hm, hwfp⟩ := hwf
  obtain ⟨d', _, _, hm', _, _, _, hc⟩ := exists_domCoupled_execInsert scheme fuel hm u v hcap
  have ⟨hsc', sl', hwfp'⟩ := (hc st ⟨rfl, sl, hwfp⟩).toCost.support st' hst'
  exact ⟨d', sl', hsc' ▸ hm', hwfp'⟩

/-- Every supported `some st'` output of `execDelete` is `WellFormed` for `Function.update`. -/
theorem TreeState.mem_support_execDelete {fuel : ℕ} {st st' : P.TreeState}
    {dict : Dictionary.State P.univ} (hwf : st.WellFormed scheme dict) (u : Fin P.univ)
    (hst' : some st' ∈ (st.execDelete fuel scheme u).support) :
    st'.WellFormed scheme (Function.update dict u none) := by
  obtain ⟨d, sl, hm, hwfp⟩ := hwf
  obtain ⟨d', _, _, hm', _, _, _, hc⟩ := exists_domCoupled_execDelete scheme fuel hm u
  have ⟨hsc', sl', hwfp'⟩ := (hc st ⟨rfl, sl, hwfp⟩).toCost.support st' hst'
  exact ⟨d', sl', hsc' ▸ hm', hwfp'⟩

/-- Every supported `some (st', res)` output of `execOp` refines `StateTransitionSpec.stepFn` on
`Dynamic.spec`. -/
theorem TreeState.mem_support_execOp {fuel : ℕ} {st st' : P.TreeState}
    {dict : Dictionary.State P.univ} (hwf : st.WellFormed scheme dict) {o : Dynamic.Op P.univ}
    (hval : (Dynamic.spec P.univ P.valBound P.cap).valid dict o) {res : o.Result}
    (hout : some (st', res) ∈ (st.execOp fuel scheme o).support) :
    st'.WellFormed scheme ((Dynamic.spec P.univ P.valBound P.cap).stepFn dict o).1 ∧
      res = ((Dynamic.spec P.univ P.valBound P.cap).stepFn dict o).2 := by
  obtain ⟨d, sl, hm, hwfp⟩ := hwf
  obtain ⟨d', _, _, hm', _, _, _, hc⟩ := exists_domCoupled_execOp scheme fuel hm o hval
  have ⟨⟨hsc', sl', hwfp'⟩, hres⟩ := (hc st ⟨rfl, sl, hwfp⟩).toCost.support (st', res) hout
  exact ⟨⟨d', sl', hsc' ▸ hm', hwfp'⟩, hres⟩

/-- Every supported `some (st', trace)` output of `execSteps` refines `StateTransitionSpec.run` on
`Dynamic.spec`. -/
theorem mem_support_execSteps {fuel : ℕ} {st st' : P.TreeState} {dict : Dictionary.State P.univ}
    (hwf : st.WellFormed scheme dict) {ops : List (Dynamic.Op P.univ)}
    (hvh : (Dynamic.spec P.univ P.valBound P.cap).ValidHistory dict ops)
    {trace : List (Sigma (@Dynamic.Op.Result P.univ))}
    (hout : some (st', trace) ∈ (P.execSteps fuel scheme ops st).support) :
    st'.WellFormed scheme ((Dynamic.spec P.univ P.valBound P.cap).run dict ops).1 ∧
      trace = ((Dynamic.spec P.univ P.valBound P.cap).run dict ops).2 := by
  obtain ⟨d, sl, hm, hwfp⟩ := hwf
  obtain ⟨d', _, _, hm', _, _, hc⟩ := exists_domCoupled_execSteps scheme fuel ops hm hvh
  have ⟨⟨hsc', sl', hwfp'⟩, htr⟩ := (hc st ⟨rfl, sl, hwfp⟩).toCost.support (st', trace) hout
  exact ⟨⟨d', sl', hsc' ▸ hm', hwfp'⟩, htr⟩

/-- Every supported `some (st', trace)` output of `execHistory` refines `StateTransitionSpec.run`
on `Dynamic.spec` from `Dictionary.empty`. -/
theorem mem_support_execHistory {fuel : ℕ} {ops : List (Dynamic.Op P.univ)}
    (hvh : (Dynamic.spec P.univ P.valBound P.cap).ValidHistory (Dictionary.empty P.univ) ops)
    {st' : P.TreeState} {trace : List (Sigma (@Dynamic.Op.Result P.univ))}
    (hout : some (st', trace) ∈ (P.execHistory fuel scheme ops).support) :
    st'.WellFormed scheme
        ((Dynamic.spec P.univ P.valBound P.cap).run (Dictionary.empty P.univ) ops).1 ∧
      trace = ((Dynamic.spec P.univ P.valBound P.cap).run (Dictionary.empty P.univ) ops).2 := by
  obtain ⟨d', _, _, hm', _, _, hc⟩ := exists_domCoupled_execHistory scheme fuel hvh
  have ⟨⟨hsc', sl', hwfp'⟩, htr⟩ := hc.toCost.support (st', trace) hout
  exact ⟨⟨d', sl', hsc' ▸ hm', hwfp'⟩, htr⟩

/-- Geometric failure decay for `execOp`: `0` on `query`, at most `2 * sumNumNodes (depth + 1) *
2⁻¹ ^ fuel` on `insert` / `delete`. -/
theorem TreeState.evalWith_execOp_none_le (hcr : P.ConcentrationReady) (fuel : ℕ)
    {st : P.TreeState} {dict : Dictionary.State P.univ} (hwf : st.WellFormed scheme dict)
    {o : Dynamic.Op P.univ} (hval : (Dynamic.spec P.univ P.valBound P.cap).valid dict o) :
    evalWith P.seedDrawLaw (st.execOp fuel scheme o) none ≤
      (((if o.isUpdate then 2 else 0) * P.sumNumNodes (P.depth + 1) : ℕ) : ℝ≥0∞) *
        (2⁻¹ : ℝ≥0∞) ^ fuel := by
  obtain ⟨d, sl, hm, hwfp⟩ := hwf
  obtain ⟨_, _, _, _, hlen, _, _, hc⟩ := exists_domCoupled_execOp scheme fuel hm o hval
  exact ((hc st ⟨rfl, sl, hwfp⟩).mono_K hlen).none_le hcr

end RefinementImplicit

section RefinementExplicit

variable {P : TreeSchedule}

/-- Geometric failure decay for `execInit`: at most `sumNumNodes (depth + 1) * 2⁻¹ ^ fuel`. -/
theorem evalWith_execInit_none_le (hcr : P.ConcentrationReady) (fuel : ℕ)
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)) :
    evalWith P.seedDrawLaw (P.execInit fuel scheme) none ≤
      (P.sumNumNodes (P.depth + 1) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ fuel := by
  simpa only [one_mul] using (domCoupled_execInit scheme fuel).none_le hcr

/-- Geometric failure decay for `execHistory`: at most
`(1 + 2 * M) * sumNumNodes (depth + 1) * 2⁻¹ ^ fuel` where `M` counts non-`query` updates in
`ops`. -/
theorem evalWith_execHistory_none_le (hcr : P.ConcentrationReady) (fuel : ℕ)
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    {ops : List (Dynamic.Op P.univ)}
    (hvh : (Dynamic.spec P.univ P.valBound P.cap).ValidHistory (Dictionary.empty P.univ) ops) :
    evalWith P.seedDrawLaw (P.execHistory fuel scheme ops) none ≤
      (((1 + 2 * ops.countP Dynamic.Op.isUpdate) *
        P.sumNumNodes (P.depth + 1) : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ fuel := by
  obtain ⟨_, _, _, _, hlen, _, hc⟩ := exists_domCoupled_execHistory scheme fuel hvh
  exact (hc.mono_K (Nat.add_le_add_left hlen 1)).none_le hcr

/-- Non-vacuity of `execHistory`: whenever the geometric failure bound is `< 1`, there exists a
supported `some (st', trace)` outcome refining `StateTransitionSpec.run` on `Dynamic.spec`. -/
theorem exists_some_mem_support_execHistory (hcr : P.ConcentrationReady) (fuel : ℕ)
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    {ops : List (Dynamic.Op P.univ)}
    (hvh : (Dynamic.spec P.univ P.valBound P.cap).ValidHistory (Dictionary.empty P.univ) ops)
    (hlt : (((1 + 2 * ops.countP Dynamic.Op.isUpdate) *
      P.sumNumNodes (P.depth + 1) : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ fuel < 1) :
    ∃ (st' : P.TreeState) (trace : List (Sigma (@Dynamic.Op.Result P.univ))),
      some (st', trace) ∈ (P.execHistory fuel scheme ops).support ∧
      st'.WellFormed scheme
        ((Dynamic.spec P.univ P.valBound P.cap).run (Dictionary.empty P.univ) ops).1 ∧
      trace = ((Dynamic.spec P.univ P.valBound P.cap).run (Dictionary.empty P.univ) ops).2 := by
  have hnone_lt : evalWith P.seedDrawLaw (P.execHistory fuel scheme ops) none < 1 :=
    (P.evalWith_execHistory_none_le hcr fuel scheme hvh).trans_lt hlt
  have hex : ∃ p, evalWith P.seedDrawLaw (P.execHistory fuel scheme ops) (some p) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hsum : ∑' o, evalWith P.seedDrawLaw (P.execHistory fuel scheme ops) o = 1 :=
      PMF.tsum_coe _
    rw [tsum_option_eq] at hsum
    simp only [hall, tsum_zero, add_zero] at hsum
    exact hnone_lt.ne hsum
  obtain ⟨⟨st', trace⟩, hne⟩ := hex
  have hmem := mem_support_of_mem_support_evalWith ((PMF.mem_support_iff _ _).mpr hne)
  exact ⟨st', trace, hmem, P.mem_support_execHistory hvh hmem⟩

end RefinementExplicit

/-! ## Section 4: Synthetic `nFloor`-Weighted Expected Seed-Draw Query Bounds -/

section QueryWeightBounds

variable {P : TreeSchedule}

private theorem sum_inv_nFloor_le_two_div_ennreal :
    ∀ {k : ℕ}, k ≤ P.depth →
      ∑ j ∈ Finset.range (k + 1), (P.nFloor j : ℝ≥0∞)⁻¹ ≤ 2 / (P.nFloor k : ℝ≥0∞)
  | 0, _ => by
    rw [Nat.zero_add, Finset.range_one, Finset.sum_singleton, div_eq_mul_inv]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ≥0∞) ≤ 2) zero_le
  | m + 1, hk => by
    have hm : m < P.depth := Nat.lt_of_succ_le hk
    have h2 : 2 * P.nFloor (m + 1) ≤ P.nFloor m :=
      (Nat.mul_le_mul_right _ ((show 2 = 2 ^ 1 by decide) ▸
        Nat.pow_le_pow_right Nat.two_pos (P.branchBits_pos m hm))).trans (P.nFloor_step_le m hm)
    have h2e : (2 : ℝ≥0∞) * (P.nFloor (m + 1) : ℝ≥0∞) ≤ (P.nFloor m : ℝ≥0∞) := by
      exact_mod_cast h2
    have hdiv : 2 / (P.nFloor m : ℝ≥0∞) ≤ (P.nFloor (m + 1) : ℝ≥0∞)⁻¹ := by
      rw [ENNReal.div_le_iff (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (P.nFloor_pos m hm.le)))
        (ENNReal.natCast_ne_top _)]
      have hne0 : (P.nFloor (m + 1) : ℝ≥0∞) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.ne_of_gt (P.nFloor_pos (m + 1) hk))
      calc (2 : ℝ≥0∞)
          = (P.nFloor (m + 1) : ℝ≥0∞)⁻¹ * (2 * (P.nFloor (m + 1) : ℝ≥0∞)) := by
            rw [mul_left_comm, ENNReal.inv_mul_cancel hne0 (ENNReal.natCast_ne_top _), mul_one]
        _ ≤ (P.nFloor (m + 1) : ℝ≥0∞)⁻¹ * (P.nFloor m : ℝ≥0∞) :=
            mul_le_mul_of_nonneg_left h2e zero_le
    rw [Finset.sum_range_succ]
    calc ∑ j ∈ Finset.range (m + 1), (P.nFloor j : ℝ≥0∞)⁻¹ + (P.nFloor (m + 1) : ℝ≥0∞)⁻¹
        ≤ 2 / (P.nFloor m : ℝ≥0∞) + (P.nFloor (m + 1) : ℝ≥0∞)⁻¹ :=
          add_le_add (sum_inv_nFloor_le_two_div_ennreal hm.le) le_rfl
      _ ≤ (P.nFloor (m + 1) : ℝ≥0∞)⁻¹ + (P.nFloor (m + 1) : ℝ≥0∞)⁻¹ := add_le_add hdiv le_rfl
      _ = 2 / (P.nFloor (m + 1) : ℝ≥0∞) := by rw [← two_mul, div_eq_mul_inv]

private theorem expectedCost_execIdealSeedSteps_weighted_le (hcr : P.ConcentrationReady)
    {S₀ : Finset (Fin P.paddedUniv)} (hS₀ : P.nLow 0 ≤ #S₀ ∧ #S₀ ≤ P.nHigh 0)
    {sts : List P.PaddedStep} (hchain : ChainSteps S₀ sts) :
    expectedCost (P.goodSeedLaw hcr) P.idealLevelWeight (P.execIdealSeedSteps S₀ sts) ≤
      ((P.depth + 1 : ℕ) : ℝ≥0∞) * (P.cap : ℝ≥0∞) +
        80 * (sts.length : ℝ≥0∞) / (P.nFloor P.depth : ℝ≥0∞) := by
  have hcost_eq : P.idealLevelWeight =
      ∑ ℓ ∈ Finset.range (P.depth + 1), fun q => (P.nFloor ℓ : ℝ≥0∞) * P.levelQueryCost ℓ q := by
    funext q
    rw [Finset.sum_apply, Finset.sum_eq_single q.lvl]
    · simp [idealLevelWeight, seedDrawLevelWeight, levelQueryCost, seedDrawLevelCost]
    · intro ℓ _ hne
      simp [levelQueryCost, seedDrawLevelCost, hne.symm]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le q.lvl_le)) hnot
  rw [hcost_eq, expectedCost_sum]
  calc ∑ ℓ ∈ Finset.range (P.depth + 1),
        expectedCost (P.goodSeedLaw hcr)
          (fun q => (P.nFloor ℓ : ℝ≥0∞) * P.levelQueryCost ℓ q) (P.execIdealSeedSteps S₀ sts)
      = ∑ ℓ ∈ Finset.range (P.depth + 1),
          (P.nFloor ℓ : ℝ≥0∞) *
            expectedCost (P.goodSeedLaw hcr) (P.levelQueryCost ℓ) (P.execIdealSeedSteps S₀ sts) :=
        Finset.sum_congr rfl fun ℓ _ => expectedCost_const_mul _ _ _ _
    _ ≤ ∑ ℓ ∈ Finset.range (P.depth + 1),
          ((P.cap : ℝ≥0∞) + 40 * (sts.length : ℝ≥0∞) / (P.nFloor ℓ : ℝ≥0∞)) :=
        Finset.sum_le_sum fun ℓ hℓ =>
          P.expectedCost_execIdealSeedSteps_le hcr (Nat.le_of_lt_succ (Finset.mem_range.mp hℓ))
            hS₀ hchain
    _ = ((P.depth + 1 : ℕ) : ℝ≥0∞) * (P.cap : ℝ≥0∞) +
          40 * (sts.length : ℝ≥0∞) * ∑ ℓ ∈ Finset.range (P.depth + 1), (P.nFloor ℓ : ℝ≥0∞)⁻¹ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          Finset.mul_sum]
        simp only [div_eq_mul_inv]
    _ ≤ ((P.depth + 1 : ℕ) : ℝ≥0∞) * (P.cap : ℝ≥0∞) +
          40 * (sts.length : ℝ≥0∞) * (2 / (P.nFloor P.depth : ℝ≥0∞)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (sum_inv_nFloor_le_two_div_ennreal (P := P) le_rfl) zero_le)
    _ = ((P.depth + 1 : ℕ) : ℝ≥0∞) * (P.cap : ℝ≥0∞) +
          80 * (sts.length : ℝ≥0∞) / (P.nFloor P.depth : ℝ≥0∞) := by
        rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_assoc, mul_right_comm _ _ (2 : ℝ≥0∞),
          show (40 : ℝ≥0∞) * 2 = 80 by norm_num]

private theorem expectedCost_execHistory_le_execIdealSeedSteps (hcr : P.ConcentrationReady)
    (fuel : ℕ) (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (ops : List (Dynamic.Op P.univ)) :
    ∃ sts : List P.PaddedStep,
      sts.length ≤ 2 * ops.countP Dynamic.Op.isUpdate ∧
      ChainSteps (P.paddedDom P.initPaddedDict) sts ∧
      expectedCost P.seedDrawLaw P.seedDrawLevelWeight (P.execHistory fuel scheme ops) ≤
        2 * expectedCost (P.goodSeedLaw hcr) P.idealLevelWeight
          (P.execIdealSeedSteps (P.paddedDom P.initPaddedDict) sts) := by
  obtain ⟨sts, hlen, hch, hc_steps⟩ :=
    exists_costCoupled_execSteps_uncond scheme fuel ops P.matchesExternal_initPaddedDict
  have hc := (domCoupled_execInit scheme fuel).toCost.bind hc_steps
  refine ⟨sts, hlen, hch, ?_⟩
  have hcost := (hc.dom hcr).cost_le
  rw [expectedCost_map] at hcost
  simpa only [execHistory, execIdealSeedSteps, execIdealTruncHistory, expectedCost_map] using hcost

/-- Intermediate synthetic `nFloor`-weighted expected seed-draw query bound toward `#5349` (not
`Lemma 5.3` and not a Word-RAM running-time bound; local tree operations carry zero cost and
`Lemma 5.3` remains open under `#5349`): under `P.ConcentrationReady`, for every operation list
`ops` (without requiring `ValidHistory`) with `M = ops.countP Dynamic.Op.isUpdate` updates, the
expected `seedDrawLevelWeight`-weighted seed-draw query count of `execHistory` is at most
`2 * (P.depth + 1) * P.cap + 320 * M / P.nFloor P.depth`. -/
theorem expectedCost_execHistory_le (hcr : P.ConcentrationReady) (fuel : ℕ)
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (ops : List (Dynamic.Op P.univ)) :
    expectedCost P.seedDrawLaw P.seedDrawLevelWeight (P.execHistory fuel scheme ops) ≤
      2 * ((P.depth + 1 : ℕ) : ℝ≥0∞) * (P.cap : ℝ≥0∞) +
        320 * (ops.countP Dynamic.Op.isUpdate : ℝ≥0∞) / (P.nFloor P.depth : ℝ≥0∞) := by
  obtain ⟨sts, hlen, hch, hdom⟩ :=
    P.expectedCost_execHistory_le_execIdealSeedSteps hcr fuel scheme ops
  have hwork := P.expectedCost_execIdealSeedSteps_weighted_le hcr P.initPaddedDict_rootBounds hch
  refine hdom.trans ((mul_le_mul_of_nonneg_left hwork zero_le).trans ?_)
  rw [mul_add, ← mul_assoc]
  refine add_le_add le_rfl ?_
  rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_assoc, ← mul_assoc,
    show (2 : ℝ≥0∞) * 80 = 160 by norm_num]
  refine mul_le_mul_of_nonneg_right ?_ zero_le
  have hnat : 160 * sts.length ≤ 320 * ops.countP Dynamic.Op.isUpdate := by omega
  exact_mod_cast hnat

/-- Intermediate synthetic `nFloor`-weighted expected seed-draw query bound for `execInit` toward
`#5349` (query weight only; no Word-RAM running-time claim): at most
`2 * (P.depth + 1) * P.cap`. -/
theorem expectedCost_execInit_le (hcr : P.ConcentrationReady) (fuel : ℕ)
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)) :
    expectedCost P.seedDrawLaw P.seedDrawLevelWeight (P.execInit fuel scheme) ≤
      2 * ((P.depth + 1 : ℕ) : ℝ≥0∞) * (P.cap : ℝ≥0∞) := by
  have hdom := ((domCoupled_execInit scheme fuel).toCost.dom hcr).cost_le
  rw [expectedCost_map] at hdom
  have hwork := P.expectedCost_execIdealSeedSteps_weighted_le hcr
    P.initPaddedDict_rootBounds (sts := []) trivial
  have hrun0 : P.runIdealTruncSteps (P.depth + 1) le_rfl [] = pure := funext fun _ => rfl
  simp only [execIdealSeedSteps, execIdealTruncHistory, hrun0, bind_pure, expectedCost_map,
    List.length_nil, Nat.cast_zero, mul_zero, ENNReal.zero_div, add_zero] at hwork
  rw [mul_assoc]
  exact hdom.trans (mul_le_mul_of_nonneg_left hwork zero_le)

end QueryWeightBounds

end TreeSchedule

/-- Intermediate synthetic `nFloor`-weighted expected seed-draw query bound across `ValidRegime`
toward `#5349` (not `Lemma 5.3` and not a Word-RAM running-time bound; local tree operations carry
zero cost, `ValidRegime` clamps redundancy via `effRedundancy`, and `Lemma 5.3` remains open under
`#5349`): for every operation list `ops` (without requiring `ValidHistory`) with `M` non-`query`
updates, the expected `seedDrawLevelWeight`-weighted seed-draw query count of
`(canonicalSchedule h).execHistory fuel scheme ops` is at most
`6 * n * Nat.logStar n + 54 * M`. -/
theorem canonicalSchedule_expectedCost_execHistory_le
    {U V n R p_min q_min p_max q_max : ℕ} (h : ValidRegime U V n R p_min q_min p_max q_max)
    (fuel : ℕ)
    (scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth))
    (ops : List (Dynamic.Op (canonicalSchedule h).univ)) :
    expectedCost (canonicalSchedule h).seedDrawLaw (canonicalSchedule h).seedDrawLevelWeight
        ((canonicalSchedule h).execHistory fuel scheme ops) ≤
      6 * (n : ℝ≥0∞) * (Nat.logStar n : ℝ≥0∞) +
        54 * (ops.countP Dynamic.Op.isUpdate : ℝ≥0∞) := by
  have hcr := canonicalSchedule_concentrationReady h
  have hgen := (canonicalSchedule h).expectedCost_execHistory_le hcr fuel scheme ops
  refine hgen.trans (add_le_add ?_ ?_)
  · rw [canonicalSchedule_depth h, canonicalSchedule_cap h]
    have hnat : 2 * (treeDepth U (redundancyRatio n R) + 1) * n ≤ 6 * n * Nat.logStar n := by
      have hd := h.treeDepth_add_one_le_three_mul_logStar
      calc 2 * (treeDepth U (redundancyRatio n R) + 1) * n
          ≤ 2 * (3 * Nat.logStar n) * n :=
            Nat.mul_le_mul_right n (Nat.mul_le_mul_left 2 hd)
        _ = 6 * n * Nat.logStar n := by
            rw [Nat.mul_right_comm, ← Nat.mul_assoc, Nat.mul_right_comm 2 3]
    have hcast : ((2 * (treeDepth U (redundancyRatio n R) + 1) * n : ℕ) : ℝ≥0∞) ≤
        ((6 * n * Nat.logStar n : ℕ) : ℝ≥0∞) := by exact_mod_cast hnat
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] using hcast
  · have h6 : 6 ≤ (canonicalSchedule h).nFloor (canonicalSchedule h).depth :=
      hcr.six_le_nFloor (canonicalSchedule h).depth le_rfl
    have hne0 : ((canonicalSchedule h).nFloor (canonicalSchedule h).depth : ℝ≥0∞) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by omega)
    rw [ENNReal.div_le_iff hne0 (ENNReal.natCast_ne_top _)]
    let M := ops.countP Dynamic.Op.isUpdate
    have hnat : 320 * M ≤ 54 * M * (canonicalSchedule h).nFloor (canonicalSchedule h).depth := by
      calc 320 * M
          ≤ 324 * M := Nat.mul_le_mul_right _ (by decide)
        _ = 54 * M * 6 := by rw [Nat.mul_right_comm 54 M 6]
        _ ≤ 54 * M * (canonicalSchedule h).nFloor (canonicalSchedule h).depth :=
            Nat.mul_le_mul_left _ h6
    have hcast : ((320 * M : ℕ) : ℝ≥0∞) ≤
        ((54 * M * (canonicalSchedule h).nFloor (canonicalSchedule h).depth : ℕ) : ℝ≥0∞) := by
      exact_mod_cast hnat
    simpa only [Nat.cast_mul, Nat.cast_ofNat, M] using hcast

end Cslib.DataStructure.Dictionary.SubconstantRedundancy
