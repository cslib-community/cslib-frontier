/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.KMPSTour

/-!
# Macro-step reachability for KMPS on-the-fly matrix entry oracle (`modes 18..24`)

Formalizes `reaches_queryEntry`: on any small tree `|treeFinset σ| < K`, the KMPS step machine
(`kmpsStepQuery` / `kmpsStepQueryTail`, `modes 18..24`) computes
`query.val = ptmTreeMatrix M eS w s c σ K u v` via `reaches_findRank`, bounded backward unwind
(`reaches_unwindBounded`), and `reaches_tourWalkN`, returning to `mode = 27` while restoring the
entire catalytic tape `cat` bit-for-bit.
-/

public section

namespace Cslib.Complexity.CatalyticStep

open Cslib.Complexity
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeMachine

/-! ### Query-phase aligned-step helpers (`modes 18..24`) -/

private theorem kmpsStep_aligned_query {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) (x : StepInput KMPSState)
    (h1 : 18 ≤ x.state.head.mode) (h2 : x.state.head.mode ≤ 24)
    (hi : x.state.head.inPos = x.state.head.tgtIn)
    (hc : x.state.head.catPos = x.state.head.tgtCat) :
    kmpsStep M eS dM pM x = kmpsStepQuery M eS x := by
  unfold kmpsStep
  have h0 : ¬ x.state.head.mode = 0 := by omega
  have h4 : ¬ x.state.head.mode ≤ 4 := by omega
  have h13 : ¬ x.state.head.mode ≤ 13 := by omega
  have h17 : ¬ x.state.head.mode ≤ 17 := by omega
  simp only [h0, hi, hc, lt_irrefl, h4, h13, h17, h2, ↓reduceIte]

private theorem kmpsStep_aligned_queryTail {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) (x : StepInput KMPSState)
    (h1 : 21 ≤ x.state.head.mode) (h2 : x.state.head.mode ≤ 24)
    (hi : x.state.head.inPos = x.state.head.tgtIn)
    (hc : x.state.head.catPos = x.state.head.tgtCat) :
    kmpsStep M eS dM pM x = kmpsStepQueryTail M eS x := by
  rw [kmpsStep_aligned_query M eS dM pM x (by omega) h2 hi hc]
  unfold kmpsStepQuery
  have h18 : ¬ x.state.head.mode = 18 := by omega
  have h19 : ¬ x.state.head.mode = 19 := by omega
  have h20 : ¬ x.state.head.mode = 20 := by omega
  simp only [h18, h19, h20, ↓reduceIte]

private theorem reaches_align_query_noflip {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {B cTot : ℕ}
    {st st' : KMPSState} {hin : st.head.inPos < w.length + 2}
    {htgtIn : st.head.tgtIn < w.length + 2} {cat : List Bool}
    (h1 : 18 ≤ st.head.mode) (h2 : st.head.mode ≤ 24) (hB : st.Bounded B)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot)
    (hstep : kmpsStepQuery M eS
        ⟨{ st with head := { st.head with inPos := st.head.tgtIn, catPos := st.head.tgtCat } },
          inputSymAt w ⟨st.head.tgtIn, htgtIn⟩, catalyticTape cat (st.head.tgtCat : ℤ)⟩ =
      .cont st' .stay false .stay)
    (hin' : st'.head.inPos = st.head.tgtIn) (hcat' : st'.head.catPos = st.head.tgtCat) :
    KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' (hin' ▸ htgtIn) cat) :=
  reaches_align_noflip M eS dM pM (by omega) hB hcat htgtCat
    ((kmpsStep_aligned_query M eS dM pM _ h1 h2 rfl rfl).trans hstep) hin' hcat'

private theorem kmpsSingle_query_noflip {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {B cTot : ℕ}
    {st st' : KMPSState} {hin : st.head.inPos < w.length + 2} {cat : List Bool}
    (h1 : 18 ≤ st.head.mode) (h2 : st.head.mode ≤ 24)
    (hi : st.head.inPos = st.head.tgtIn) (hc : st.head.catPos = st.head.tgtCat)
    (hstep : kmpsStepQuery M eS
        ⟨st, inputSymAt w ⟨st.head.inPos, hin⟩, catalyticTape cat (st.head.catPos : ℤ)⟩ =
      .cont st' .stay false .stay)
    (hB : st.Bounded B) (hcat : st.head.catPos ≤ cTot)
    (hin' : st'.head.inPos = st.head.inPos) (hcat' : st'.head.catPos = st.head.catPos) :
    KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' (hin' ▸ hin) cat) :=
  kmpsSingle_noflip M eS dM pM
    ((kmpsStep_aligned_query M eS dM pM _ h1 h2 hi hc).trans hstep) hB hcat hin' hcat'

private theorem kmpsSingle_queryTail {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {B cTot : ℕ}
    {st st' : KMPSState} {hin : st.head.inPos < w.length + 2} {cat : List Bool} {fl : Bool}
    (h1 : 21 ≤ st.head.mode) (h2 : st.head.mode ≤ 24)
    (hi : st.head.inPos = st.head.tgtIn) (hc : st.head.catPos = st.head.tgtCat)
    (hstep : kmpsStepQueryTail M eS
        ⟨st, inputSymAt w ⟨st.head.inPos, hin⟩, catalyticTape cat (st.head.catPos : ℤ)⟩ =
      .cont st' .stay fl .stay)
    (hB : st.Bounded B) (hcat : st.head.catPos ≤ cTot)
    (hin' : st'.head.inPos = st.head.inPos) (hcat' : st'.head.catPos = st.head.catPos) :
    KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat)
      (kmpsCfg w st' (hin' ▸ hin) (if fl then flipBitList cat st.head.catPos else cat)) :=
  kmpsSingle_aligned M eS dM pM
    ((kmpsStep_aligned_queryTail M eS dM pM _ h1 h2 hi hc).trans hstep) hB hcat hin' hcat'

private theorem kmpsSingle_queryTail_noflip {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {B cTot : ℕ}
    {st st' : KMPSState} {hin : st.head.inPos < w.length + 2} {cat : List Bool}
    (h1 : 21 ≤ st.head.mode) (h2 : st.head.mode ≤ 24)
    (hi : st.head.inPos = st.head.tgtIn) (hc : st.head.catPos = st.head.tgtCat)
    (hstep : kmpsStepQueryTail M eS
        ⟨st, inputSymAt w ⟨st.head.inPos, hin⟩, catalyticTape cat (st.head.catPos : ℤ)⟩ =
      .cont st' .stay false .stay)
    (hB : st.Bounded B) (hcat : st.head.catPos ≤ cTot)
    (hin' : st'.head.inPos = st.head.inPos) (hcat' : st'.head.catPos = st.head.catPos) :
    KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' (hin' ▸ hin) cat) :=
  kmpsSingle_queryTail M eS dM pM h1 h2 hi hc hstep hB hcat hin' hcat'

/-! ### Phase 4: On-the-fly bounded-unwind matrix entry oracle (`modes 18..24`) -/

private theorem ptmStepCode_flip_implies_onCell {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (n s c pow3Val wCode nx : ℕ) (bit : Bool) (inSym catSym : Option Bool)
    (hsc : ptmStepCode M eS n s c pow3Val false bit wCode inSym catSym = some (some nx, true)) :
    decide (wState (Fintype.card State) wCode ≠ 0 ∧
      1 ≤ wCatPos (Fintype.card State) n c wCode ∧
      wCatPos (Fintype.card State) n c wCode ≤ c) = true := by
  by_contra hon
  simp only [Bool.not_eq_true, decide_eq_false_iff_not] at hon
  unfold ptmStepCode at hsc
  dsimp only at hsc
  by_cases hst0 : wState (Fintype.card State) wCode = 0
  · simp [hst0] at hsc
  · simp only [hst0, ↓reduceIte] at hsc
    by_cases hltS : wState (Fintype.card State) wCode - 1 < Fintype.card State
    · simp only [hltS, ↓reduceDIte] at hsc
      have honf : decide (1 ≤ wCatPos (Fintype.card State) n c wCode ∧
          wCatPos (Fintype.card State) n c wCode ≤ c) = false :=
        decide_eq_false fun h => hon ⟨hst0, h⟩
      simp only [catFlipOpt, honf, Bool.false_eq_true, ↓reduceIte] at hsc
      generalize ((Action.emptyOracleEquiv (M.tr
          (eS.symm ⟨wState (Fintype.card State) wCode - 1, hltS⟩) inSym
          (Fin.lastCases catSym _) Empty.elim bit)).workTapes (Fin.last k)).1 = act at hsc
      generalize shiftBounded (wCatPos (Fintype.card State) n c wCode) (c + 1) _ = sh at hsc
      generalize stepCleanTapes s pow3Val.size ((2 * s + 1) * pow3Val) k
        (wTapes (Fintype.card State) n c wCode) _ = tp at hsc
      rcases act with _ | (_ | _) <;> cases sh <;> cases tp <;> simp at hsc
    · simp only [hltS, ↓reduceDIte] at hsc
      cases hsc

private theorem reaches_queryCoin_miss {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {cTot : ℕ}
    (st21b : KMPSState) (cat : List Bool)
    (hmode : st21b.head.mode = 21) (hinEq : st21b.head.inPos = st21b.head.tgtIn)
    (hcatEq : st21b.head.catPos = st21b.head.tgtCat)
    (hB21b : st21b.Bounded (kmpsRegBound k (Fintype.card State) dM pM w.length))
    (hip : st21b.head.inPos < w.length + 2) (hcellC : st21b.head.catPos ≤ cTot)
    (hcondFalse :
      let p := st21b.params
      let w0 := st21b.query.savedNode - 1
      let cp := wCatPos (Fintype.card State) p.n p.c w0
      let onCell := decide (wState (Fintype.card State) w0 ≠ 0 ∧ 1 ≤ cp ∧ cp ≤ p.c)
      let simCat := if onCell then catalyticTape cat (st21b.head.catPos : ℤ) else none
      let res := ptmStepFlat M eS p.n p.s p.c p.pow3 false st21b.query.coin w0
        (inputSymAt w ⟨st21b.head.inPos, hip⟩) simCat
      (res.1 && decide (0 < res.2.1) && decide (res.2.1 ≤ p.wCard)) = false) :
    let B := kmpsRegBound k (Fintype.card State) dM pM w.length
    let st' : KMPSState :=
      if !st21b.query.coin then
        { st21b with
          head := { st21b.head with mode := 20 },
          query := { st21b.query with coin := true } }
      else
        { st21b with
          head := { st21b.head with mode := 9 },
          tour := { st21b.tour with
            fwd := false, node := st21b.query.savedNode, dir := true,
            goal := st21b.query.savedSteps, steps := 0, loopRet := 27 } }
    have hip' : st'.head.inPos < w.length + 2 := by
      dsimp only [st']
      split_ifs <;> exact hip
    KMPSReaches M eS dM pM w B cTot (kmpsCfg w st21b hip cat) (kmpsCfg w st' hip' cat) ∧
      st'.Bounded B := by
  intro B st' hip'
  obtain ⟨_, _, _, _, h64⟩ := kmpsParams_bounds M eS dM pM w
  obtain ⟨_, htsiB, htrB, _, htc2B, _, _⟩ := hB21b.tour_le
  obtain ⟨hquB, hqvB, hqvalB, hqsnB, hqssB, hqscB⟩ := hB21b.query_le
  have hr21 : KMPSReaches M eS dM pM w B cTot (kmpsCfg w st21b hip cat) (kmpsCfg w st' hip' cat) :=
    kmpsSingle_queryTail_noflip M eS dM pM (st' := st') (by omega) (by omega) hinEq hcatEq
      (by
        dsimp only at hcondFalse
        unfold kmpsStepQueryTail
        cases hc : st21b.query.coin <;>
          (rw [hc] at hcondFalse
           simp only [st', hmode, hc, ↓reduceIte, ptmFlatNext, ptmFlatFlip,
             Bool.not_false, Bool.not_true, Bool.false_eq_true]
           rw [hcondFalse]
           simp))
      hB21b hcellC
      (by dsimp only [st']; split_ifs <;> rfl) (by dsimp only [st']; split_ifs <;> rfl)
  have hB' : st'.Bounded B := by
    dsimp only [st']
    cases st21b.query.coin
    · exact (hB21b.with_head_mode ((by decide : 20 ≤ 64).trans h64)).with_query hquB hqvB hqvalB
        hqsnB hqssB hqscB
    · exact (hB21b.with_head_mode ((by decide : 9 ≤ 64).trans h64)).with_tour hqsnB htsiB htrB
        (Nat.zero_le _) htc2B hqssB ((by decide : 27 ≤ 64).trans h64)
  exact ⟨hr21, hB'⟩

private theorem reaches_queryCoin_hit {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {cTot : ℕ}
    (hcTot : kmpsCNeed k (Fintype.card State) dM pM w.length ≤ cTot)
    (st st21b : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hp : st.params = kmpsParams M eS dM pM w)
    (hpos : 0 < st.query.savedNode) (hnode : st.query.savedNode ≤ st.params.wCard)
    (hval_le : st.query.val ≤ 1)
    (hoff : st.comp.actOff + st.params.c ≤ kmpsCNeed k (Fintype.card State) dM pM w.length)
    (hB21b : st21b.Bounded (kmpsRegBound k (Fintype.card State) dM pM w.length))
    (hip : wInPos (Fintype.card State) (kmpsParams M eS dM pM w).n (st.query.savedNode - 1) <
      w.length + 2)
    (hcellB : (if decide (wState (Fintype.card State) (st.query.savedNode - 1) ≠ 0 ∧
        1 ≤ wCatPos (Fintype.card State) (kmpsParams M eS dM pM w).n
          (kmpsParams M eS dM pM w).c (st.query.savedNode - 1) ∧
        wCatPos (Fintype.card State) (kmpsParams M eS dM pM w).n
          (kmpsParams M eS dM pM w).c (st.query.savedNode - 1) ≤ (kmpsParams M eS dM pM w).c) then
        st.comp.actOff + (wCatPos (Fintype.card State) (kmpsParams M eS dM pM w).n
          (kmpsParams M eS dM pM w).c (st.query.savedNode - 1) - 1)
      else st.head.tgtCat) ≤ kmpsRegBound k (Fintype.card State) dM pM w.length)
    (hcellC : (if decide (wState (Fintype.card State) (st.query.savedNode - 1) ≠ 0 ∧
        1 ≤ wCatPos (Fintype.card State) (kmpsParams M eS dM pM w).n
          (kmpsParams M eS dM pM w).c (st.query.savedNode - 1) ∧
        wCatPos (Fintype.card State) (kmpsParams M eS dM pM w).n
          (kmpsParams M eS dM pM w).c (st.query.savedNode - 1) ≤ (kmpsParams M eS dM pM w).c) then
        st.comp.actOff + (wCatPos (Fintype.card State) (kmpsParams M eS dM pM w).n
          (kmpsParams M eS dM pM w).c (st.query.savedNode - 1) - 1)
      else st.head.tgtCat) ≤ cTot)
    (hst21b : st21b =
      let p := kmpsParams M eS dM pM w
      let ip := wInPos (Fintype.card State) p.n (st.query.savedNode - 1)
      let cp := wCatPos (Fintype.card State) p.n p.c (st.query.savedNode - 1)
      let onCell := decide (wState (Fintype.card State) (st.query.savedNode - 1) ≠ 0 ∧
        1 ≤ cp ∧ cp ≤ p.c)
      let cell := if onCell then st.comp.actOff + (cp - 1) else st.head.tgtCat
      { st with
        head := { st.head with
          mode := 21, inPos := ip, tgtIn := ip, catPos := cell, tgtCat := cell },
        query := { st.query with savedCell := cell } })
    {nx : ℕ} {fl : Bool}
    (hlt : nx < ptmWCard k (Fintype.card State) w.length
      (kmpsParams M eS dM pM w).s (kmpsParams M eS dM pM w).c)
    (hsc : ptmStepCode M eS w.length (kmpsParams M eS dM pM w).s (kmpsParams M eS dM pM w).c
      (pow3Window (kmpsParams M eS dM pM w).s) false st.query.coin (st.query.savedNode - 1)
      (Turing.inputAt w
        (wInPos (Fintype.card State) (kmpsParams M eS dM pM w).n (st.query.savedNode - 1)))
      (((ptmForest M eS w (kmpsParams M eS dM pM w).s (kmpsParams M eS dM pM w).c).catCell
        ⟨st.query.savedNode - 1, Nat.sub_one_lt_of_le hpos
          (le_of_le_of_eq hnode (congrArg KMPSParams.wCard hp))⟩).map
        (catSlice cat st.comp.actOff (kmpsParams M eS dM pM w).c)) =
      some (some nx, fl)) :
    let p := kmpsParams M eS dM pM w
    let B := kmpsRegBound k (Fintype.card State) dM pM w.length
    let W := ptmWCard k (Fintype.card State) w.length p.s p.c
    let wCode : Fin W := ⟨st.query.savedNode - 1, Nat.sub_one_lt_of_le hpos
      (le_of_le_of_eq hnode (congrArg KMPSParams.wCard hp))⟩
    let x : LocalCatForest.Vertex W p.c := (some wCode, catSlice cat st.comp.actOff p.c)
    let hit := ptmStepHitsRank M eS w p.s p.c p.kThr st.query.coin x st.query.v
    ∃ (inP' catP' : ℕ) (q' : KMPSQuery) (tr' : KMPSTour) (hin' : inP' < w.length + 2),
      catP' ≤ cTot ∧
      q'.u = st.query.u ∧ q'.v = st.query.v ∧ q'.val = st.query.val + hit.toNat ∧
      q'.savedNode = st.query.savedNode ∧ q'.savedSteps = st.query.savedSteps ∧
      let st' : KMPSState :=
        if !st.query.coin then
          { st with
            head := { st.head with
              mode := 20, inPos := inP', tgtIn := inP', catPos := catP', tgtCat := catP' },
            query := { q' with coin := true }, tour := tr' }
        else
          { st with
            head := { st.head with
              mode := 9, inPos := inP', tgtIn := inP', catPos := catP', tgtCat := catP' },
            query := q',
            tour := { tr' with
              fwd := false, node := st.query.savedNode, dir := true,
              goal := st.query.savedSteps, steps := 0, loopRet := 27 } }
      have hin'' : st'.head.inPos < w.length + 2 := by
        dsimp only [st']
        split_ifs <;> exact hin'
      KMPSReaches M eS dM pM w B cTot (kmpsCfg w st21b (hst21b.symm ▸ hip) cat)
        (kmpsCfg w st' hin'' cat) ∧ st'.Bounded B := by
  intro p B W wCode x hit
  subst hst21b
  obtain ⟨_, h2WB, h2kB, _, h64⟩ := kmpsParams_bounds M eS dM pM w
  obtain ⟨hquB, hqvB, _, hqsnB, hqssB, _⟩ := hB21b.query_le
  obtain ⟨_, htsiB, htrB, _, _, _, _⟩ := hB21b.tour_le
  let F := ptmForest M eS w p.s p.c
  let ip := wInPos (Fintype.card State) p.n wCode.val
  let cp := wCatPos (Fintype.card State) p.n p.c wCode.val
  let onCell := decide (wState (Fintype.card State) wCode.val ≠ 0 ∧ 1 ≤ cp ∧ cp ≤ p.c)
  let cell := if onCell then st.comp.actOff + (cp - 1) else st.head.tgtCat
  have hoff' : st.comp.actOff + p.c ≤ kmpsCNeed k (Fintype.card State) dM pM w.length :=
    congrArg KMPSParams.c hp ▸ hoff
  have hsimCat : (if onCell then catalyticTape cat (cell : ℤ) else none) =
      (F.catCell wCode).map x.2 :=
    simCat_eq_catCell_map M eS w p.s p.c st.comp.actOff cTot cat hlenCat (by omega) wCode
      st.head.tgtCat
  let st21b : KMPSState :=
    { st with
      head := { st.head with mode := 21, inPos := ip, tgtIn := ip, catPos := cell, tgtCat := cell },
      query := { st.query with savedCell := cell } }
  let cat1 := if fl then flipBitList cat cell else cat
  let st13 : KMPSState :=
    { st21b with
      head := { st21b.head with mode := 13 },
      query := { st21b.query with savedFlip := fl },
      tour := { st.tour with
        fwd := false, node := nx + 1, dir := true, steps := 0, cnt := 0,
        goal := 2 * p.kThr, loopRet := 22 } }
  have hst_w : st.params.wCard = W := congrArg KMPSParams.wCard hp
  have hres : ptmStepFlat M eS p.n p.s p.c p.pow3 false st.query.coin wCode.val
      (Turing.inputAt w ip) ((F.catCell wCode).map x.2) = (true, nx + 1, fl) := by
    dsimp only [ptmStepFlat]
    rw [show p.n = w.length from rfl, show p.pow3 = pow3Window p.s from rfl, hsc]
  have hr21 := kmpsSingle_queryTail M eS dM pM (w := w) (st := st21b) (st' := st13)
    (hin := hip) (cat := cat) (fl := fl) (show 21 ≤ 21 by decide) (show 21 ≤ 24 by decide) rfl rfl
    (by
      unfold kmpsStepQueryTail
      simp only [st21b, st13, ↓reduceIte, hp, inputSymAt_eq_inputAt, ptmFlatNext, ptmFlatFlip]
      dsimp only [onCell, cp, wCode, ip, cell, p, F, x] at hsimCat hres ⊢
      rw [hsimCat, hres]
      simp [show nx + 1 ≤ (kmpsParams M eS dM pM w).wCard from Nat.succ_le_of_lt hlt])
    hB21b hcellC rfl rfl
  have hB13 : st13.Bounded B :=
    (hB21b.with_head_mode ((by decide : 13 ≤ 64).trans h64)).with_tour
      ((Nat.succ_le_of_lt hlt).trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans h2WB))
      htsiB htrB (Nat.zero_le _) (Nat.zero_le _) h2kB ((by decide : 22 ≤ 64).trans h64)
  have hfl_on : fl = true → onCell = true := fun hfl =>
    ptmStepCode_flip_implies_onCell M eS w.length p.s p.c (pow3Window p.s) wCode.val nx
      st.query.coin _ _ (hfl ▸ hsc)
  obtain ⟨hslice1, _⟩ := flipBitList_active_slice M eS w p.s p.c st.comp.actOff cTot cat
    hlenCat (by omega) wCode st.head.tgtCat fl hfl_on
  obtain ⟨s, cnt', cat2, in2, cat2Pos, scanI2, ret2, fwd2, scanU2, hin2, hs_le, hlen2,
    hcat2, hslice2, hout2, hbr2, hreach13, hB2⟩ :=
    reaches_unwindBounded M eS dM pM hcTot st13 cat1
      (by rw [length_ite_flipBitList, hlenCat]) hp rfl
      (hst_w.symm ▸ Nat.succ_le_of_lt hlt) (Nat.zero_le _)
      (by simpa only [st13, Nat.zero_add, Nat.sub_zero] using h2kB)
      hoff hB13 hip hip hcellC hcellC
  set x1 : LocalCatForest.Vertex W p.c × Bool :=
    ((some ⟨nx, hlt⟩, catSlice cat1 st.comp.actOff p.c), true)
  set x2 := F.tourPrev^[s] x1
  have hnode13 : nodeOf (ptmWCard k (Fintype.card State) w.length (kmpsParams M eS dM pM w).s
      (kmpsParams M eS dM pM w).c) (nx + 1) (Nat.succ_le_of_lt hlt) = some ⟨nx, hlt⟩ := by
    simp [nodeOf]
  have hhit_eq : (decide (valOf (LocalCatForest.tourCode x2) = 0) && x2.2 &&
      decide (cnt' = st.query.v)) = hit := by
    have hbr_eq : boundedRank F p.kThr x1.1 =
        if (LocalCatForest.tourCode x2).isNone && x2.2 then some cnt' else none := by
      simpa only [boundedRank, st13, st21b, Nat.sub_zero, hnode13, x2] using hbr2.symm
    have hhit_def : hit = decide (boundedRank F p.kThr x1.1 = some st.query.v) := by
      dsimp only [hit, ptmStepHitsRank, x]
      rw [show wInPos (Fintype.card State) w.length wCode.val = ip from rfl, hsc]
      dsimp only
      rw [dite_eq_left hlt, ← hslice1]
      rfl
    rw [hhit_def, hbr_eq]
    cases LocalCatForest.tourCode x2 <;> cases x2.2 <;> simp [valOf]
  let st22 : KMPSState :=
    { st13 with
      head := { st13.head with
        mode := 22, inPos := in2, tgtIn := in2, catPos := cat2Pos, tgtCat := cat2Pos },
      tour := { st13.tour with
        fwd := fwd2, node := valOf (LocalCatForest.tourCode x2), dir := x2.2, scanUp := scanU2,
        scanIdx := scanI2, ret := ret2, steps := s, cnt := cnt' } }
  let st9 : KMPSState :=
    { st22 with
      head := { st22.head with mode := 9 },
      query := { st22.query with val := st.query.val + hit.toNat },
      tour := { st22.tour with fwd := true, goal := s, steps := 0, loopRet := 23 } }
  have hB22 : st22.Bounded B := by simpa only [st13, st21b, Nat.zero_add, hnode13] using hB2
  have hr22 := kmpsSingle_queryTail_noflip M eS dM pM (w := w) (st := st22) (st' := st9)
    (hin := hin2) (cat := cat2) (show 21 ≤ 22 by decide) (show 22 ≤ 24 by decide)
    rfl rfl (by simp [kmpsStepQueryTail, st22, st9, st13, st21b, hhit_eq]) hB22 hcat2 rfl rfl
  obtain ⟨htn22, htsi22, htr22, _, htc22, _, _⟩ := hB22.tour_le
  have hB9 : st9.Bounded B :=
    ((hB22.with_head_mode ((by decide : 9 ≤ 64).trans h64)).with_query hquB hqvB
      (by cases hit <;> (simp only [Bool.toNat_false, Bool.toNat_true]; omega))
      hqsnB hqssB hcellB).with_tour htn22 htsi22 htr22 (Nat.zero_le _) htc22
      (hs_le.trans (by simpa only [st13, Nat.sub_zero] using h2kB))
      ((by decide : 23 ≤ 64).trans h64)
  obtain ⟨cat3, in3, cat3Pos, scanI3, ret3, scanU3, hin3, hlen3, hcat3, hslice3, hout3,
    hreach9, hB3⟩ :=
    reaches_tourWalkN M eS dM pM hcTot st9 cat2 hlen2 hp rfl (hst_w.symm ▸ valOf_le _)
      (Nat.zero_le _) hoff hB9 hin2 hin2 hcat2 hcat2
  have hback : F.tourNext^[s] x2 = x1 := F.tourNext_iterate_tourPrev s x1
  have hst9x : ((nodeOf W (valOf (LocalCatForest.tourCode x2)) (valOf_le _),
      catSlice cat2 st.comp.actOff p.c), x2.2) = x2 := by
    have hslice2' : catSlice cat2 st.comp.actOff p.c = LocalCatForest.tourTape x2 := by
      simpa only [st13, st21b, hnode13] using hslice2
    rcases x2 with ⟨⟨c2, τ2⟩, d2⟩
    simp only [LocalCatForest.tourCode_mk, LocalCatForest.tourTape_mk] at hslice2' ⊢
    exact Prod.ext (Prod.ext (nodeOf_valOf c2) hslice2') rfl
  have hcat3_eq : cat3 = cat1 := list_eq_of_slice_and_outside
    (by rw [length_ite_flipBitList, hlenCat]) hlen3
    (by
      simp only [st9, st22, st13, st21b, Nat.sub_zero, ↓reduceIte] at hslice3
      rwa [hst9x, hback] at hslice3)
    (fun j hj hout => (hout3 j hj hout).trans (hout2 j hj hout))
  let st23 : KMPSState :=
    { st9 with
      head := { st9.head with
        mode := 23, inPos := in3, tgtIn := in3, catPos := cat3Pos, tgtCat := cat3Pos },
      tour := { st9.tour with
        node := nx + 1, dir := true, scanUp := scanU3, scanIdx := scanI3, ret := ret3,
        steps := s } }
  have hB23 : st23.Bounded B := by
    simp only [st9, st22, st13, st21b, Nat.sub_zero, ↓reduceIte] at hB3
    rw [hst9x, hback] at hB3
    simpa only [st23, st9, st22, st13, st21b, x1, LocalCatForest.tourCode_mk, valOf] using hB3
  obtain ⟨_, hi23, hti23, hc23, _⟩ := hB23.head_le
  let st24b : KMPSState :=
    { st23 with head := { st23.head with mode := 24, catPos := cell, tgtCat := cell } }
  have hr23_24 := (kmpsSingle_queryTail_noflip M eS dM pM (w := w) (st := st23)
    (st' := { st23 with head := { st23.head with mode := 24, tgtCat := cell } })
    (hin := hin3) (cat := cat1) (show 21 ≤ 23 by decide) (show 23 ≤ 24 by decide)
    rfl rfl (by simp [kmpsStepQueryTail, st23, st9, st22, st13, st21b]) hB23 hcat3 rfl rfl).trans
    (reaches_align M eS dM pM
      { st23 with head := { st23.head with mode := 24, tgtCat := cell } } cat1
      (show 24 ≠ 0 by decide)
      (hB23.with_head ((by decide : 24 ≤ 64).trans h64) hi23 hti23 hc23 hcellB)
      hin3 hin3 hcat3 hcellC)
  have hB24b : st24b.Bounded B :=
    hB23.with_head ((by decide : 24 ≤ 64).trans h64) hi23 hti23 hcellB hcellB
  have hcat_unflip : (if fl then flipBitList cat1 cell else cat1) = cat := by
    cases hfl : fl
    · simp [cat1, hfl]
    · have hon := hfl_on hfl
      have hcell_lt : cell < cat.length := by
        simp only [cell, hon, ↓reduceIte]
        simp only [onCell, decide_eq_true_eq] at hon
        omega
      simpa only [cat1, hfl, ↓reduceIte] using flipBitList_flipBitList hcell_lt
  let stOut : KMPSState :=
    if !st.query.coin then
      { st24b with
        head := { st24b.head with mode := 20 }, query := { st24b.query with coin := true } }
    else
      { st24b with
        head := { st24b.head with mode := 9 },
        tour := { st24b.tour with
          fwd := false, node := st.query.savedNode, dir := true,
          goal := st.query.savedSteps, steps := 0, loopRet := 27 } }
  have hr24 : KMPSReaches M eS dM pM w B cTot (kmpsCfg w st24b hin3 cat1)
      (kmpsCfg w stOut (by dsimp only [stOut]; split_ifs <;> exact hin3) cat) := by
    simpa only [st24b, hcat_unflip] using
      kmpsSingle_queryTail M eS dM pM (w := w) (st := st24b) (st' := stOut)
        (hin := hin3) (cat := cat1) (fl := fl) (show 21 ≤ 24 by decide) (show 24 ≤ 24 by decide)
        rfl rfl
        (by
          unfold kmpsStepQueryTail
          cases hc : st.query.coin <;> simp [stOut, st24b, st23, st9, st22, st13, st21b, hc])
        hB24b hcellC
        (by dsimp only [stOut]; split_ifs <;> rfl) (by dsimp only [stOut]; split_ifs <;> rfl)
  have hBOut : stOut.Bounded B := by
    dsimp only [stOut]
    cases st.query.coin
    · exact hB24b.with_head_mode ((by decide : 20 ≤ 64).trans h64)
    · obtain ⟨_, htsi24, htr24, _, htc24, _, _⟩ := hB24b.tour_le
      exact (hB24b.with_head_mode ((by decide : 9 ≤ 64).trans h64)).with_tour hqsnB htsi24 htr24
        (Nat.zero_le _) htc24 hqssB ((by decide : 27 ≤ 64).trans h64)
  have hr9' : KMPSReaches M eS dM pM w B cTot (kmpsCfg w st9 hin2 cat2)
      (kmpsCfg w st23 hin3 cat1) := by
    dsimp only [p, W, F] at hst9x hback
    simp only [st9, st22, st13, st21b, Nat.sub_zero, ↓reduceIte, hst9x, hback, hcat3_eq] at hreach9
    simpa only [st23, st9, st22, st13, st21b, x1, LocalCatForest.tourCode_mk, valOf] using hreach9
  have htot :=
    ((((hr21.trans (by simpa only [st13, st21b, Nat.zero_add, hnode13] using hreach13)).trans
      hr22).trans hr9').trans hr23_24).trans hr24
  refine ⟨in3, cell, st24b.query, st24b.tour, hin3, hcellC, rfl, rfl, rfl, rfl, rfl, ?_⟩
  cases hc : st.query.coin <;>
    (simp only [stOut, st24b, st23, st9, st22, st13, st21b, hc, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte] at htot hBOut ⊢
     exact ⟨htot, hBOut⟩)

private theorem reaches_queryCoin {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {cTot : ℕ}
    (hcTot : kmpsCNeed k (Fintype.card State) dM pM w.length ≤ cTot)
    (st : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hp : st.params = kmpsParams M eS dM pM w)
    (hmode : st.head.mode = 20) (hpos : 0 < st.query.savedNode)
    (hnode : st.query.savedNode ≤ st.params.wCard) (hval_le : st.query.val ≤ 1)
    (hoff : st.comp.actOff + st.params.c ≤ kmpsCNeed k (Fintype.card State) dM pM w.length)
    (hB : st.Bounded (kmpsRegBound k (Fintype.card State) dM pM w.length))
    (hin : st.head.inPos < w.length + 2) (htgtIn : st.head.tgtIn < w.length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot) :
    let p := kmpsParams M eS dM pM w
    let B := kmpsRegBound k (Fintype.card State) dM pM w.length
    let W := ptmWCard k (Fintype.card State) w.length p.s p.c
    let wCode : Fin W := ⟨st.query.savedNode - 1, by
      rw [show st.params.wCard = W by rw [hp]; rfl] at hnode
      omega⟩
    let x : LocalCatForest.Vertex W p.c := (some wCode, catSlice cat st.comp.actOff p.c)
    let hit := ptmStepHitsRank M eS w p.s p.c p.kThr st.query.coin x st.query.v
    ∃ (inP' catP' : ℕ) (q' : KMPSQuery) (tr' : KMPSTour) (hin' : inP' < w.length + 2),
      catP' ≤ cTot ∧
      q'.u = st.query.u ∧ q'.v = st.query.v ∧ q'.val = st.query.val + hit.toNat ∧
      q'.savedNode = st.query.savedNode ∧ q'.savedSteps = st.query.savedSteps ∧
      let st' : KMPSState :=
        if !st.query.coin then
          { st with
            head := { st.head with
              mode := 20, inPos := inP', tgtIn := inP', catPos := catP', tgtCat := catP' },
            query := { q' with coin := true }, tour := tr' }
        else
          { st with
            head := { st.head with
              mode := 9, inPos := inP', tgtIn := inP', catPos := catP', tgtCat := catP' },
            query := q',
            tour := { tr' with
              fwd := false, node := st.query.savedNode, dir := true,
              goal := st.query.savedSteps, steps := 0, loopRet := 27 } }
      have hin'' : st'.head.inPos < w.length + 2 := by
        dsimp only [st']
        split_ifs <;> exact hin'
      KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' hin'' cat) ∧
        st'.Bounded B := by
  intro p B W wCode x hit
  obtain ⟨hn2B, _, _, hcNeed_B, h64⟩ := kmpsParams_bounds M eS dM pM w
  have hpn : p.n = w.length := rfl
  obtain ⟨_, _, htiB, _, htcB⟩ := hB.head_le
  obtain ⟨hquB, hqvB, _, hqsnB, hqssB, _⟩ := hB.query_le
  let F := ptmForest M eS w p.s p.c
  let ip := wInPos (Fintype.card State) p.n wCode.val
  let cp := wCatPos (Fintype.card State) p.n p.c wCode.val
  let onCell := decide (wState (Fintype.card State) wCode.val ≠ 0 ∧ 1 ≤ cp ∧ cp ≤ p.c)
  let cell := if onCell then st.comp.actOff + (cp - 1) else st.head.tgtCat
  have hoff' : st.comp.actOff + p.c ≤ kmpsCNeed k (Fintype.card State) dM pM w.length := by
    rw [show p = st.params from hp.symm]
    exact hoff
  obtain ⟨hip, hipB, hcellB, hcellC⟩ :=
    tourCell_bounds (cardS := Fintype.card State) (n := w.length) (c := p.c)
      (actOff := st.comp.actOff) (cNeed := kmpsCNeed k (Fintype.card State) dM pM w.length)
      (cTot := cTot) (B := B) (wVal := wCode.val) (fallback := st.head.tgtCat)
      hn2B hoff' hcNeed_B hcTot htcB htgtCat
  let st21a : KMPSState :=
    { st with
      head := { st.head with
        mode := 21, inPos := st.head.tgtIn, tgtIn := ip, catPos := st.head.tgtCat, tgtCat := cell },
      query := { st.query with savedCell := cell } }
  have hB21a : st21a.Bounded B :=
    (hB.with_head ((by decide : 21 ≤ 64).trans h64) htiB hipB htcB hcellB).with_query hquB hqvB
      (by omega) hqsnB hqssB hcellB
  let st21b : KMPSState := { st21a with head := { st21a.head with inPos := ip, catPos := cell } }
  have hB21b : st21b.Bounded B := hB21a.with_head_align
  have hr_to_21b :=
    (reaches_align_query_noflip M eS dM pM (w := w) (st := st) (st' := st21a)
      (hin := hin) (htgtIn := htgtIn) (cat := cat) (by omega) (by omega) hB hcat htgtCat
      (by simp [kmpsStepQuery, st21a, hmode, hp, wCode, ip, cp, onCell, cell, p])
      rfl rfl).trans
      (reaches_align M eS dM pM st21a cat (by dsimp only [st21a]; decide) hB21a htgtIn hip
        htgtCat hcellC)
  have hsimCat : (if onCell then catalyticTape cat (cell : ℤ) else none) =
      (F.catCell wCode).map x.2 :=
    simCat_eq_catCell_map M eS w p.s p.c st.comp.actOff cTot cat hlenCat (by omega) wCode
      st.head.tgtCat
  by_cases hvalid : ∃ (nx : ℕ) (fl : Bool),
      nx < W ∧
      ptmStepCode M eS w.length p.s p.c (pow3Window p.s) false st.query.coin wCode.val
        (Turing.inputAt w ip) ((F.catCell wCode).map x.2) = some (some nx, fl)
  · rcases hvalid with ⟨nx, fl, hlt, hsc⟩
    obtain ⟨inP', catP', q', tr', hin', hcatP', hqu', hqv', hqval', hqsn', hqss', hreach', hB'⟩ :=
      reaches_queryCoin_hit M eS dM pM hcTot st st21b cat hlenCat hp hpos hnode hval_le hoff
        hB21b hip hcellB hcellC rfl hlt hsc
    exact ⟨inP', catP', q', tr', hin', hcatP', hqu', hqv', hqval', hqsn', hqss',
      hr_to_21b.trans hreach', hB'⟩
  · have hhit0 : hit = false := by
      dsimp only [hit, ptmStepHitsRank, x, F]
      rw [show wInPos (Fintype.card State) w.length wCode.val = ip by dsimp only [ip]; rw [hpn]]
      cases hsc : ptmStepCode M eS w.length p.s p.c (pow3Window p.s) false st.query.coin wCode.val
          (Turing.inputAt w ip) ((F.catCell wCode).map x.2) with
      | none => rfl
      | some q0 =>
        rcases q0 with ⟨_ | nx, fl⟩
        · rfl
        · have hge : ¬ nx < W := fun hlt => hvalid ⟨nx, fl, hlt, hsc⟩
          dsimp only [W] at hge
          simp [hge]
    have hcondF :
        let p0 := st21b.params
        let w0 := st21b.query.savedNode - 1
        let cp0 := wCatPos (Fintype.card State) p0.n p0.c w0
        let onCell0 := decide (wState (Fintype.card State) w0 ≠ 0 ∧ 1 ≤ cp0 ∧ cp0 ≤ p0.c)
        let simCat0 := if onCell0 then catalyticTape cat (st21b.head.catPos : ℤ) else none
        let res0 := ptmStepFlat M eS p0.n p0.s p0.c p0.pow3 false st21b.query.coin w0
          (inputSymAt w ⟨st21b.head.inPos, hip⟩) simCat0
        (res0.1 && decide (0 < res0.2.1) && decide (res0.2.1 ≤ p0.wCard)) = false := by
      dsimp only [st21b, st21a]
      simp only [hp, inputSymAt_eq_inputAt]
      dsimp only [onCell, cp, wCode, ip, cell, p] at hsimCat ⊢
      rw [hsimCat]
      change
        (let res0 := ptmStepFlat M eS w.length p.s p.c (pow3Window p.s) false st.query.coin
            wCode.val (Turing.inputAt w ip) ((F.catCell wCode).map x.2)
         res0.1 && decide (0 < res0.2.1) && decide (res0.2.1 ≤ W)) = false
      dsimp only [ptmStepFlat]
      cases hsc : ptmStepCode M eS w.length p.s p.c (pow3Window p.s) false st.query.coin wCode.val
          (Turing.inputAt w ip) ((F.catCell wCode).map x.2) with
      | none => rfl
      | some q0 =>
        rcases q0 with ⟨_ | nx, fl⟩
        · rfl
        · have hge : ¬ nx < W := fun hlt => hvalid ⟨nx, fl, hlt, hsc⟩
          simp [show ¬ nx + 1 ≤ W by omega]
    obtain ⟨hmiss, hBmiss⟩ := reaches_queryCoin_miss M eS dM pM st21b cat rfl rfl rfl hB21b
      hip hcellC hcondF
    have htot := KMPSReaches.trans (B := B) hr_to_21b hmiss
    refine ⟨ip, cell, st21b.query, st.tour, hip, hcellC, rfl, rfl,
      by dsimp only [st21b, st21a]; rw [hhit0]; rfl, rfl, rfl, ?_⟩
    cases hc : st.query.coin <;>
      (simp only [st21b, st21a, hc, Bool.not_false, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte] at htot hBmiss ⊢
       exact ⟨htot, hBmiss⟩)

/-- Shared backward walk returning from `x1 = tourNext^[T] ((none, σ), true)` back to the root
and mode 27 (used by both the accepting-sink and general-entry branches of `reaches_queryEntry`). -/
private theorem reaches_queryWalkBack {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {cTot T : ℕ}
    (hcTot : kmpsCNeed k (Fintype.card State) dM pM w.length ≤ cTot)
    (st : KMPSState) (cat cat1 : List Bool)
    (hlenCat : cat.length = cTot) (hlen1 : cat1.length = cTot)
    (hp : st.params = kmpsParams M eS dM pM w)
    (hoff : st.comp.actOff + st.params.c ≤ kmpsCNeed k (Fintype.card State) dM pM w.length)
    (wCode : Fin (ptmWCard k (Fintype.card State) w.length (kmpsParams M eS dM pM w).s
      (kmpsParams M eS dM pM w).c))
    (hxCode : LocalCatForest.tourCode ((ptmForest M eS w (kmpsParams M eS dM pM w).s
      (kmpsParams M eS dM pM w).c).tourNext^[T]
      ((none, catSlice cat st.comp.actOff (kmpsParams M eS dM pM w).c), true)) = some wCode)
    (hd1 : ((ptmForest M eS w (kmpsParams M eS dM pM w).s
      (kmpsParams M eS dM pM w).c).tourNext^[T]
      ((none, catSlice cat st.comp.actOff (kmpsParams M eS dM pM w).c), true)).2 = true)
    (hslice1 : catSlice cat1 st.comp.actOff (kmpsParams M eS dM pM w).c =
      LocalCatForest.tourTape ((ptmForest M eS w (kmpsParams M eS dM pM w).s
        (kmpsParams M eS dM pM w).c).tourNext^[T]
        ((none, catSlice cat st.comp.actOff (kmpsParams M eS dM pM w).c), true)))
    (hout1 : ∀ j < cTot, (j < st.comp.actOff ∨ st.comp.actOff + (kmpsParams M eS dM pM w).c ≤ j) →
      cat1.getD j false = cat.getD j false)
    (inW catW : ℕ) (qW : KMPSQuery) (trW : KMPSTour)
    (hinW : inW < w.length + 2) (hcatW : catW ≤ cTot)
    (hB9 : { st with
        head := { st.head with
          mode := 9, inPos := inW, tgtIn := inW, catPos := catW, tgtCat := catW },
        query := qW,
        tour := { trW with
          fwd := false, node := wCode.val + 1, dir := true,
          goal := T, steps := 0, loopRet := 27 } }.Bounded
      (kmpsRegBound k (Fintype.card State) dM pM w.length)) :
    let B := kmpsRegBound k (Fintype.card State) dM pM w.length
    let st9 : KMPSState :=
      { st with
        head := { st.head with
          mode := 9, inPos := inW, tgtIn := inW, catPos := catW, tgtCat := catW },
        query := qW,
        tour := { trW with
          fwd := false, node := wCode.val + 1, dir := true,
          goal := T, steps := 0, loopRet := 27 } }
    ∃ (inP' catP' : ℕ) (tr' : KMPSTour) (hin' : inP' < w.length + 2),
      catP' ≤ cTot ∧
      let st' : KMPSState :=
        { st with
          head := { st.head with
            mode := 27, inPos := inP', tgtIn := inP', catPos := catP', tgtCat := catP' },
          query := qW, tour := tr' }
      KMPSReaches M eS dM pM w B cTot (kmpsCfg w st9 hinW cat1) (kmpsCfg w st' hin' cat) ∧
        st'.Bounded B := by
  intro B st9
  let p := kmpsParams M eS dM pM w
  let W := ptmWCard k (Fintype.card State) w.length p.s p.c
  let F := ptmForest M eS w p.s p.c
  let σ := catSlice cat st.comp.actOff p.c
  set x1 := F.tourNext^[T] ((none, σ), true)
  obtain ⟨cat2, in2, cat2Pos, scanI2, ret2, scanU2, hin2, hlen2, hcat2, hslice2, hout2,
    hreach9, hB2⟩ :=
    reaches_tourWalkN M eS dM pM hcTot st9 cat1 hlen1 hp rfl
      (le_of_le_of_eq (Nat.succ_le_of_lt wCode.isLt) (congrArg KMPSParams.wCard hp).symm)
      (Nat.zero_le _) hoff hB9 hinW hinW hcatW hcatW
  have hx1_eq : ((nodeOf W (wCode.val + 1) wCode.isLt,
      catSlice cat1 st.comp.actOff p.c), true) = x1 := by
    rcases x1 with ⟨⟨c1, τ1⟩, d1⟩
    simp only [LocalCatForest.tourCode_mk, LocalCatForest.tourTape_mk] at hxCode hslice1
    exact Prod.ext (Prod.ext (by simp [hxCode, nodeOf]) hslice1) hd1.symm
  have hback : F.tourPrev^[T] x1 = ((none, σ), true) := F.tourPrev_iterate_tourNext T _
  have hcat2_eq : cat2 = cat := list_eq_of_slice_and_outside hlenCat hlen2
    (by
      simp only [st9, Nat.sub_zero, Bool.false_eq_true, ↓reduceIte] at hslice2
      rw [hx1_eq, hback] at hslice2
      exact hslice2)
    (fun j hj hout => (hout2 j hj hout).trans (hout1 j hj hout))
  exact ⟨in2, cat2Pos, _, hin2, hcat2, by simpa only [hcat2_eq] using hreach9, hB2⟩

/-- **On-the-fly matrix entry oracle (`modes 18..24`)**: on any small tree `|treeFinset σ| < K`,
computes `query.val = ptmTreeMatrix M eS w s c σ K u v`, returns to `mode = 27`, and restores
the entire catalytic tape `cat` bit-for-bit. -/
theorem reaches_queryEntry {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (dM : ℕ) (pM : Polynomial ℕ) {w : List Bool} {cTot : ℕ}
    (hcTot : kmpsCNeed k (Fintype.card State) dM pM w.length ≤ cTot)
    (st : KMPSState) (cat : List Bool) (hlenCat : cat.length = cTot)
    (hp : st.params = kmpsParams M eS dM pM w)
    (hmode : st.head.mode = 18)
    (hu : st.query.u ≤ st.params.kThr) (hv : st.query.v ≤ st.params.kThr)
    (hsmall : ((ptmForest M eS w st.params.s st.params.c).treeFinset
      (catSlice cat st.comp.actOff st.params.c)).card < st.params.kThr)
    (hoff : st.comp.actOff + st.params.c ≤ kmpsCNeed k (Fintype.card State) dM pM w.length)
    (hB : st.Bounded (kmpsRegBound k (Fintype.card State) dM pM w.length))
    (hin : st.head.inPos < w.length + 2) (htgtIn : st.head.tgtIn < w.length + 2)
    (hcat : st.head.catPos ≤ cTot) (htgtCat : st.head.tgtCat ≤ cTot) :
    let p := kmpsParams M eS dM pM w
    let B := kmpsRegBound k (Fintype.card State) dM pM w.length
    let σ := catSlice cat st.comp.actOff p.c
    let entry := ptmTreeMatrix M eS w p.s p.c σ p.kThr
      ⟨st.query.u, Nat.lt_succ_of_le (le_of_le_of_eq hu (congrArg KMPSParams.kThr hp))⟩
      ⟨st.query.v, Nat.lt_succ_of_le (le_of_le_of_eq hv (congrArg KMPSParams.kThr hp))⟩
    ∃ (inP' catP' : ℕ) (q' : KMPSQuery) (tr' : KMPSTour) (hin' : inP' < w.length + 2),
      catP' ≤ cTot ∧ q'.val = entry ∧
      let st' : KMPSState :=
        { st with
          head := { st.head with
            mode := 27, inPos := inP', tgtIn := inP', catPos := catP', tgtCat := catP' },
          query := q', tour := tr' }
      KMPSReaches M eS dM pM w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st' hin' cat) ∧
        st'.Bounded B := by
  intro p B σ entry
  obtain ⟨_, _, _, _, h64⟩ := kmpsParams_bounds M eS dM pM w
  obtain ⟨hquB, hqvB, _, hqsnB, hqssB, hqscB⟩ := hB.query_le
  obtain ⟨_, htsiB, htrB, _, _, _, _⟩ := hB.tour_le
  let F := ptmForest M eS w p.s p.c
  by_cases huK : st.query.u = p.kThr
  · let stOut : KMPSState :=
      { st with
        head := { st.head with
          mode := 27, inPos := st.head.tgtIn, tgtIn := st.head.tgtIn,
          catPos := st.head.tgtCat, tgtCat := st.head.tgtCat },
        query := { st.query with val := 0, coin := false } }
    have hr18 := reaches_align_query_noflip M eS dM pM (w := w) (st := st) (st' := stOut)
      (hin := hin) (htgtIn := htgtIn) (cat := cat) (by omega) (by omega) hB hcat htgtCat
      (by simp [kmpsStepQuery, stOut, hmode, hp, huK, p]) rfl rfl
    refine ⟨st.head.tgtIn, st.head.tgtCat, stOut.query, st.tour, htgtIn, htgtCat,
      by simp [stOut, entry, ptmTreeMatrix, Matrix.of_apply, huK], hr18,
      (hB.with_head_align.with_head_mode ((by decide : 27 ≤ 64).trans h64)).with_query hquB hqvB
        (Nat.zero_le _) hqsnB hqssB hqscB⟩
  · have huLt : st.query.u < p.kThr := by
      rw [hp] at hu
      dsimp only [p] at huK ⊢
      omega
    let st11 : KMPSState :=
      { st with
        head := { st.head with
          mode := 11, inPos := st.head.tgtIn, tgtIn := st.head.tgtIn,
          catPos := st.head.tgtCat, tgtCat := st.head.tgtCat },
        query := { st.query with val := 0, coin := false },
        tour := { st.tour with
          fwd := true, node := 0, dir := true, steps := 0, cnt := 0,
          goal := st.query.u, loopRet := 19 } }
    have hr18 := reaches_align_query_noflip M eS dM pM (w := w) (st := st) (st' := st11)
      (hin := hin) (htgtIn := htgtIn) (cat := cat) (by omega) (by omega) hB hcat htgtCat
      (by simp [kmpsStepQuery, st11, hmode, hp, huK, p]) rfl rfl
    have hB11 : st11.Bounded B :=
      ((hB.with_head_align.with_head_mode ((by decide : 11 ≤ 64).trans h64)).with_query hquB hqvB
        (Nat.zero_le _) hqsnB hqssB hqscB).with_tour (Nat.zero_le _) htsiB htrB (Nat.zero_le _)
        (Nat.zero_le _) hquB ((by decide : 19 ≤ 64).trans h64)
    obtain ⟨T, cnt1, cat1, in1, cat1Pos, scanI1, ret1, scanU1, hin1, _, hlen1, hcat1,
      hslice1, hout1, hltSpec, hgeSpec, hreach11, hB1⟩ :=
      reaches_findRank M eS dM pM hcTot st11 cat hlenCat hp rfl rfl rfl rfl rfl rfl hu
        (Or.inr hsmall) hoff hB11 htgtIn htgtIn htgtCat htgtCat
    set x1 := F.tourNext^[T] ((none, σ), true)
    let st19 : KMPSState :=
      { st11 with
        head := { st11.head with
          mode := 19, inPos := in1, tgtIn := in1, catPos := cat1Pos, tgtCat := cat1Pos },
        tour := { st11.tour with
          node := valOf (LocalCatForest.tourCode x1), dir := x1.2, scanUp := scanU1,
          scanIdx := scanI1, ret := ret1, steps := T, cnt := cnt1 } }
    have hr_to_19 := hr18.trans hreach11
    by_cases huIn : st.query.u < (F.treeFinset σ).card
    · obtain ⟨hTlt, hd1, hcnt1, hcntEq⟩ := hltSpec huIn
      have hrv : rankVertex F σ st.query.u = some x1.1 :=
        rankVertex_eq_some_of_tourStep F huIn hTlt hd1 hcnt1
      cases hxCode : LocalCatForest.tourCode x1 with
      | none =>
        let stOut : KMPSState := { st19 with head := { st19.head with mode := 27 } }
        have hr19 := kmpsSingle_query_noflip M eS dM pM (w := w) (st := st19) (st' := stOut)
          (hin := hin1) (cat := cat1) (show 18 ≤ 19 by decide) (show 19 ≤ 24 by decide)
          rfl rfl (by simp [kmpsStepQuery, st19, stOut, st11, hcntEq, hxCode, valOf])
          hB1 hcat1 rfl rfl
        have hT0 : T = 0 := by
          by_contra hne
          exact F.tourNext_ne_root_true (by omega) hTlt ⟨hxCode, hd1⟩
        have hcat1_eq : cat1 = cat := list_eq_of_slice_and_outside hlenCat hlen1
          (by simpa only [x1, hT0, Function.iterate_zero_apply, LocalCatForest.tourTape_mk] using
            hslice1) hout1
        refine ⟨in1, cat1Pos, st19.query, st19.tour, hin1, hcat1, ?_,
          by simpa only [hcat1_eq] using hr_to_19.trans hr19,
          hB1.with_head_mode ((by decide : 27 ≤ 64).trans h64)⟩
        have hx1_eq : x1.1 = (none, LocalCatForest.tourTape x1) := Prod.ext hxCode rfl
        simp only [st19, st11, entry, ptmTreeMatrix, Matrix.of_apply, huLt, ↓reduceIte,
          show rankVertex (ptmForest M eS w p.s p.c) σ st.query.u = some x1.1 from hrv, hx1_eq]
        by_cases hvLt : st.query.v < p.kThr <;> simp [hvLt, ptmStepHitsRank]
      | some wCode =>
        let W := ptmWCard k (Fintype.card State) w.length p.s p.c
        obtain ⟨htn1, htsi1, htr1, hts1, htc1, _, _⟩ := hB1.tour_le
        by_cases hvK : st.query.v = p.kThr
        · let accVal := if wState (Fintype.card State) wCode.val = 0 ∧
              wOut (Fintype.card State) wCode.val = 1 then 1 else 0
          let st9 : KMPSState :=
            { st19 with
              head := { st19.head with mode := 9 },
              query := { st19.query with val := accVal },
              tour := { st19.tour with
                fwd := false, node := wCode.val + 1, dir := true,
                goal := T, steps := 0, loopRet := 27 } }
          have hr19 := kmpsSingle_query_noflip M eS dM pM (w := w) (st := st19) (st' := st9)
            (hin := hin1) (cat := cat1) (show 18 ≤ 19 by decide) (show 19 ≤ 24 by decide) rfl rfl
            (by simp [kmpsStepQuery, st19, st9, st11, hp, p, hcntEq, hxCode, hd1, valOf, hvK,
              accVal]) hB1 hcat1 rfl rfl
          have hB9 : st9.Bounded B :=
            ((hB1.with_head_mode ((by decide : 9 ≤ 64).trans h64)).with_query hquB hqvB
              (by dsimp only [accVal]; split_ifs <;> omega) hqsnB hqssB hqscB).with_tour
              (by simpa only [st19, hxCode, valOf] using htn1) htsi1 htr1 (Nat.zero_le _) htc1 hts1
              ((by decide : 27 ≤ 64).trans h64)
          obtain ⟨in2, cat2Pos, tr2, hin2, hcat2, hreach9, hB2⟩ :=
            reaches_queryWalkBack M eS dM pM hcTot st cat cat1 hlenCat hlen1 hp hoff wCode hxCode
              hd1 hslice1 hout1 in1 cat1Pos st9.query st19.tour hin1 hcat1 hB9
          have hx1_eq : x1.1 = (some wCode, LocalCatForest.tourTape x1) := Prod.ext hxCode rfl
          exact ⟨in2, cat2Pos, st9.query, tr2, hin2, hcat2,
            by simp [st9, entry, ptmTreeMatrix, Matrix.of_apply, huLt,
              show rankVertex (ptmForest M eS w p.s p.c) σ st.query.u = some x1.1 from hrv,
              hx1_eq, hvK, accVal],
            (hr_to_19.trans hr19).trans hreach9, hB2⟩
        · have hvLt : st.query.v < p.kThr :=
            Nat.lt_of_le_of_ne (le_of_le_of_eq hv (congrArg KMPSParams.kThr hp)) hvK
          let st20 : KMPSState :=
            { st19 with
              head := { st19.head with mode := 20 },
              query := { st19.query with
                savedNode := wCode.val + 1, savedSteps := T, coin := false } }
          have hr19 := kmpsSingle_query_noflip M eS dM pM (w := w) (st := st19) (st' := st20)
            (hin := hin1) (cat := cat1) (show 18 ≤ 19 by decide) (show 19 ≤ 24 by decide) rfl rfl
            (by simp [kmpsStepQuery, st19, st20, st11, hp, p, hcntEq, hxCode, valOf, hvK])
            hB1 hcat1 rfl rfl
          have hB20 : st20.Bounded B :=
            (hB1.with_head_mode ((by decide : 20 ≤ 64).trans h64)).with_query hquB hqvB
              (Nat.zero_le _)
              (by simpa only [st19, hxCode, valOf] using htn1) hts1 hqscB
          have hwCardEq : st.params.wCard = W := congrArg KMPSParams.wCard hp
          obtain ⟨in2, cat2Pos, q2, tr2, hin2, hcat2, _, hqv2, hqval2, hqsn2, hqss2,
            hreachC0, hBC0⟩ :=
            reaches_queryCoin M eS dM pM hcTot st20 cat1 hlen1 hp rfl (Nat.succ_pos _)
              (hwCardEq.symm ▸ wCode.isLt) (Nat.zero_le _) hoff hB20 hin1 hin1 hcat1 hcat1
          let st20b : KMPSState :=
            { st20 with
              head := { st20.head with
                mode := 20, inPos := in2, tgtIn := in2, catPos := cat2Pos, tgtCat := cat2Pos },
              query := { q2 with coin := true }, tour := tr2 }
          have hval2_le : q2.val ≤ 1 := by
            rw [hqval2]
            dsimp only [st20, st19, st11]
            rw [Nat.zero_add]
            cases ptmStepHitsRank M eS w p.s p.c p.kThr false _ _ <;> decide
          have hqsn2_eq : q2.savedNode = wCode.val + 1 := hqsn2
          obtain ⟨in3, cat3Pos, q3, tr3, hin3, hcat3, _, _, hqval3, _, _, hreachC1, hBC1⟩ :=
            reaches_queryCoin M eS dM pM hcTot st20b cat1 hlen1 hp rfl
              (hqsn2_eq.symm ▸ Nat.succ_pos _)
              (by simpa only [st20b, st20, st19, st11, hqsn2_eq, hwCardEq] using
                Nat.succ_le_of_lt wCode.isLt)
              hval2_le hoff
              (by simpa only [st20, Bool.not_false, ↓reduceIte] using hBC0)
              hin2 hin2 hcat2 hcat2
          obtain ⟨in4, cat4Pos, tr4, hin4, hcat4, hreach9, hB4⟩ :=
            reaches_queryWalkBack M eS dM pM hcTot st cat cat1 hlenCat hlen1 hp hoff wCode hxCode
              hd1 hslice1 hout1 in3 cat3Pos q3 tr3 hin3 hcat3
              (by simpa only [st20b, hqsn2, hqss2, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                using hBC1)
          have hq3_eq : q3.val = entry := by
            have hx1v : (some wCode, catSlice cat1 st.comp.actOff p.c) = x1.1 :=
              Prod.ext hxCode.symm hslice1
            have hfinEq : (⟨q2.savedNode - 1, hqsn2_eq.symm ▸ wCode.isLt⟩ : Fin W) = wCode :=
              Fin.ext (by simp [hqsn2_eq])
            have hfinEq0 :
                (⟨wCode.val + 1 - 1, Nat.add_sub_cancel wCode.val 1 ▸ wCode.isLt⟩ : Fin W) =
                  wCode := Fin.ext (by simp)
            rw [hqval3]
            dsimp only [st20b]
            rw [hqv2, hqval2]
            simp only [st20, st19, st11, entry, ptmTreeMatrix, Matrix.of_apply, Nat.zero_add,
              huLt, ↓reduceIte,
              show rankVertex (ptmForest M eS w p.s p.c) σ st.query.u = some x1.1 from hrv, hvLt]
            dsimp only [p, W] at hfinEq hfinEq0 hx1v
            rw [hfinEq, hfinEq0, hx1v]
          exact ⟨in4, cat4Pos, q3, tr4, hin4, hcat4, hq3_eq,
            (((hr_to_19.trans hr19).trans
              (by simpa only [st20, Bool.not_false, ↓reduceIte] using hreachC0)).trans
              (by simpa only [st20b, hqsn2, hqss2, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                using hreachC1)).trans hreach9, hB4⟩
    · have huGe : (F.treeFinset σ).card ≤ st.query.u := by omega
      obtain ⟨hx1_eq, hcat1_eq⟩ := hgeSpec huGe
      have hrv : rankVertex F σ st.query.u = none := by simp [rankVertex, huIn]
      let stOut : KMPSState := { st19 with head := { st19.head with mode := 27 } }
      have hr19 := kmpsSingle_query_noflip M eS dM pM (w := w) (st := st19) (st' := stOut)
        (hin := hin1) (cat := cat1) (show 18 ≤ 19 by decide) (show 19 ≤ 24 by decide) rfl rfl
        (by
          by_cases hne : cnt1 ≠ st.query.u
          · simp [kmpsStepQuery, st19, stOut, st11, hne]
          · simp only [not_ne_iff] at hne
            simp [kmpsStepQuery, st19, stOut, st11, hne, hx1_eq, valOf])
        hB1 hcat1 rfl rfl
      exact ⟨in1, cat1Pos, st19.query, st19.tour, hin1, hcat1,
        by simp [st19, st11, entry, ptmTreeMatrix, Matrix.of_apply, huLt,
          show rankVertex (ptmForest M eS w p.s p.c) σ st.query.u = none from hrv],
        by simpa only [hcat1_eq] using hr_to_19.trans hr19,
        hB1.with_head_mode ((by decide : 27 ≤ 64).trans h64)⟩

end Cslib.Complexity.CatalyticStep
