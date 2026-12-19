/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.CNL
import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.KMPSExt
import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.TreeReach
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Space
import Mathlib.Tactic.Linarith

/-!
# Catalytic Savitch Theorem (`CNSPACE(s, c) ⊆ CSPACE(O(s^2), O(c))`, KMPS Theorem 3)

Formalizes Theorem 3 of Koucký–Mertz–Pyne–Sami ([KouckyMertzPyneSami2025], arXiv:2504.08444v1,
§1.3 & §3.1): for all `s, c : ℕ → ℕ` with `log n ≤ s(n) ≤ c(n) ≤ 2 ^ s(n)` (without any
space-constructibility assumption on `s` or `c`),

`CNSPACE(s, c) ⊆ CSPACE(O(s^2), O(c))`.

## Proof architecture

1. **Stack-based Savitch solver (`SavitchFrame`, `SavitchExtra`, `savitchSolveStep`)**:
   Plugs into the lifted `KMPSExt` general-loop harness (`modes 26..30, 36`) using the `O(s)`-space,
   `O(c)`-catalytic-space, bit-for-bit `cat`-restoring on-the-fly matrix-entry oracle
   (`reaches_ext_queryEntry`, `mode 18 → 27`) on `ptmTreeSub` and `ptmTreeAcceptVec`.
   - Recursion depth is `dPow = Nat.clog 2 (K + 1) = O(s)` and every frame stores `O(s)`-bit vertex
     indices `≤ K`, yielding `O(s^2)` total clean space and zero extra catalytic space.
   - **Phase A (`outerPhase = false`)**: for every `u < K` reachable from `iStart` in `≤ 2 ^ dPow`
     steps, sums row `u` of `ptmTreeSub` (`mode 30`). If any reachable vertex has row sum `≠ 2`,
     sets `tBit := false` and jumps to `mode 51` to unwind `cat` and try `s' + 1`.
   - **Phase B (`outerPhase = true`)**: once every reachable vertex has row sum `2` (certifying
     full stay count `2 ^ K` by `stayCount_eq_full_iff_no_escape`), tests whether any reachable
     `u < K` satisfies `ptmTreeAcceptVec u > 0` (`A[u, K] = 1`), sets `tBit := true` and
     `comp.ans := decide (∃ u, ...)`, and jumps to `mode 51` to unwind `cat` and halt.
2. **Compilation into `CSPACE`**:
   Combines `reaches_ext_genSLoop`, `ptmTreeMatrix_cnspace_iff`, `rowSum_eq_two_of_valid`,
   `kmpsExtMachine_mem_CSPACE`, and `CSPACE_mono_space` to obtain `CNSPACE_subset_CSPACE_sq`.

## Main results

* `Cslib.Complexity.CNSPACE_subset_CSPACE_sq`:
  **`CNSPACE(s, c) ⊆ CSPACE(O(s^2), O(c))`** for all `log n ≤ s ≤ c ≤ 2 ^ s`.

## References

* [M. Koucký, I. Mertz, E. Pyne, S. Sami, *Collapsing Catalytic Classes*, arXiv:2504.08444v1,
  §1.3 & §3.1, Theorem 3, 2025][KouckyMertzPyneSami2025]
* [W. J. Savitch, *Relationships between nondeterministic and deterministic tape complexities*,
  J. Comput. Syst. Sci. 4(2):177–192, 1970][Savitch1970]
-/

public section

namespace Cslib.Complexity.CatalyticStep

open Cslib.Complexity Cslib.Catalytic Matrix
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeMachine

/-! ### Stack frames, extra clean state, and encoding length bounds -/

/-- One stack frame of the iterative Savitch reachability evaluator. -/
private structure SavitchFrame where
  lvl : ℕ
  u : ℕ
  v : ℕ
  mid : ℕ
  phase : Bool

private enc_structure eSavitchFrame : SavitchFrame where
  lvl : encNat, u : encNat, v : encNat, mid : encNat, phase : encBool

/-- Default dummy frame returned by `List.headD` on empty stacks. -/
private def savitchDefaultFrame : SavitchFrame :=
  { lvl := 0, u := 0, v := 0, mid := 0, phase := false }

/-- Extra clean-tape state for the catalytic Savitch solver (`O(s^2)` bits). -/
private structure SavitchExtra where
  stack : List SavitchFrame
  callLvl : ℕ
  callU : ℕ
  callV : ℕ
  ret : Bool
  outerPhase : Bool
  curU : ℕ
  curV : ℕ
  rowSum : ℕ
  qryTag : ℕ

private enc_structure eSavitchExtra : SavitchExtra where
  stack : (encList eSavitchFrame), callLvl : encNat, callU : encNat, callV : encNat,
  ret : encBool, outerPhase : encBool, curU : encNat, curV : encNat, rowSum : encNat,
  qryTag : encNat

/-- Initial (and reset) extra clean state. -/
private def savitchInitExtra : SavitchExtra :=
  { stack := [], callLvl := 0, callU := 0, callV := 0, ret := false, outerPhase := false,
    curU := 0, curV := 0, rowSum := 0, qryTag := 0 }

/-- All natural fields of a `SavitchFrame` lie at most `B`. -/
private def SavitchFrame.Bounded (fr : SavitchFrame) (B : ℕ) : Prop :=
  fr.lvl ≤ B ∧ fr.u ≤ B ∧ fr.v ≤ B ∧ fr.mid ≤ B

/-- Register and stack-depth bound on `SavitchExtra`. -/
private structure SavitchExtra.Bounded (ex : SavitchExtra) (B Dmax : ℕ) : Prop where
  len : ex.stack.length ≤ Dmax
  mem : ∀ fr ∈ ex.stack, fr.Bounded B
  callLvl : ex.callLvl ≤ B
  callU : ex.callU ≤ B
  callV : ex.callV ≤ B
  curU : ex.curU ≤ B
  curV : ex.curV ≤ B
  rowSum : ex.rowSum ≤ B
  qryTag : ex.qryTag ≤ B

private theorem savitchInitExtra_bounded (B Dmax : ℕ) : savitchInitExtra.Bounded B Dmax :=
  ⟨Nat.zero_le _, fun _ h => by simp [savitchInitExtra] at h,
    Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
    Nat.zero_le _, Nat.zero_le _⟩

private theorem SavitchExtra.Bounded.push {ex : SavitchExtra} {B Dmax : ℕ}
    (hEx : ex.Bounded B Dmax) {fr : SavitchFrame} {rest : List SavitchFrame}
    (hlen : rest.length + 1 ≤ Dmax) (hfr : fr.Bounded B) (hrest : ∀ f ∈ rest, f.Bounded B)
    {cl cu cv : ℕ} (hcl : cl ≤ B) (hcu : cu ≤ B) (hcv : cv ≤ B) :
    ({ ex with stack := fr :: rest, callLvl := cl, callU := cu, callV := cv } :
      SavitchExtra).Bounded B Dmax :=
  { hEx with
    len := by simpa using hlen
    mem := fun f hf => by
      rcases List.mem_cons.mp hf with rfl | hm
      · exact hfr
      · exact hrest f hm
    callLvl := hcl, callU := hcu, callV := hcv }

private theorem SavitchExtra.Bounded.pop {ex : SavitchExtra} {B Dmax : ℕ}
    (hEx : ex.Bounded B Dmax) {rest : List SavitchFrame} (hlen : rest.length ≤ Dmax)
    (hrest : ∀ f ∈ rest, f.Bounded B) (r : Bool) :
    ({ ex with stack := rest, ret := r } : SavitchExtra).Bounded B Dmax :=
  { hEx with len := hlen, mem := hrest }

private theorem length_eSavitchFrame_le {fr : SavitchFrame} {B : ℕ} (hB : fr.Bounded B) :
    (eSavitchFrame fr).length ≤ 64 * ((encNat B).length + 1) := by
  rcases hB with ⟨h1, h2, h3, h4⟩
  have l1 := length_encNat_mono h1
  have l2 := length_encNat_mono h2
  have l3 := length_encNat_mono h3
  have l4 := length_encNat_mono h4
  enc_len [eSavitchFrame_apply]

private theorem length_encList_savitchFrame_le {l : List SavitchFrame} {B : ℕ}
    (hl : ∀ fr ∈ l, fr.Bounded B) :
    (encList eSavitchFrame l).length ≤ l.length * (128 * ((encNat B).length + 1) + 2) + 1 := by
  induction l with
  | nil => simp [encList_nil]
  | cons fr rest ih =>
    have hfr := length_eSavitchFrame_le (hl fr (List.mem_cons_self ..))
    have hrest := ih fun x hx => hl x (List.mem_cons_of_mem fr hx)
    simp only [encList_cons, List.length_append, List.length_cons, length_delimit]
    nlinarith

private theorem length_savitchState_le {st : KMPSState} {ex : SavitchExtra} {B Dmax : ℕ}
    (hB : st.Bounded B) (hEx : ex.Bounded B Dmax) :
    (encProd eKMPSState eSavitchExtra (st, ex)).length ≤
      1024 * (Dmax + 1) * ((encNat B).length + 1) + 512 := by
  rcases hEx with ⟨hlen, hstk, h1, h2, h3, h4, h5, h6, h7⟩
  have hk := length_eKMPSState_le hB
  have hs := length_encList_savitchFrame_le hstk
  have hs' : (encList eSavitchFrame ex.stack).length ≤
      Dmax * (128 * ((encNat B).length + 1) + 2) + 1 :=
    hs.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hlen) 1)
  have l1 := length_encNat_mono h1
  have l2 := length_encNat_mono h2
  have l3 := length_encNat_mono h3
  have l4 := length_encNat_mono h4
  have l5 := length_encNat_mono h5
  have l6 := length_encNat_mono h6
  have l7 := length_encNat_mono h7
  have hexLen : (eSavitchExtra ex).length ≤
      2 * (encList eSavitchFrame ex.stack).length + 128 * ((encNat B).length + 1) + 200 := by
    enc_len [eSavitchExtra_apply]
  have hprod : (encProd eKMPSState eSavitchExtra (st, ex)).length =
      2 * (eKMPSState st).length + 1 + (eSavitchExtra ex).length :=
    length_encProd eKMPSState eSavitchExtra (st, ex)
  nlinarith

/-! ### Iterative Savitch solver transition (`modes 26..30, 36`) -/

/-- One solver transition of the iterative Savitch evaluator on aligned `modes 26..30, 36`:
- `mode 36`: initialize `SavitchExtra` and jump to `mode 26`.
- `mode 26`: outer loop over `curU < K` in Phase A (no-escape) and Phase B (accept).
- `mode 28`: Savitch call entry (`callLvl = 0` queries `C[callU, callV]` via `mode 18`;
  `callLvl = l + 1` pushes frame and recurses on `(l, callU, 0)`).
- `mode 27`: receives `st.query.val` from `reaches_ext_queryEntry` (dispatched by `qryTag`).
- `mode 29`: Savitch return handler (pops frame or advances `phase`/`mid`, or finishes top call).
- `mode 30`: row-sum accumulator `∑_{v < K} C[curU, v]` verifying no escape at `curU`. -/
private def savitchSolveStep (x : StepInput (KMPSState × SavitchExtra)) :
    StepAction (KMPSState × SavitchExtra) :=
  let st := x.state.1
  let ex := x.state.2
  let K := st.params.kThr
  let go (st' : KMPSState) (ex' : SavitchExtra) : StepAction (KMPSState × SavitchExtra) :=
    .cont (st', ex') .stay false .stay
  if st.head.mode = 36 then
    go { st with head := { st.head with mode := 26 } } savitchInitExtra
  else if st.head.mode = 26 then
    if ex.curU < K then
      go { st with head := { st.head with mode := 28 } }
        { ex with
          stack := [], callLvl := st.params.dPow, callU := st.stream.iStart,
          callV := ex.curU, ret := false }
    else if !ex.outerPhase then
      go st { ex with outerPhase := true, curU := 0 }
    else
      go { st with
        head := { st.head with mode := 51 },
        comp := { st.comp with ans := false },
        stream := { st.stream with tBit := true } } savitchInitExtra
  else if st.head.mode = 28 then
    if ex.callLvl = 0 then
      if ex.callU = ex.callV then
        go { st with head := { st.head with mode := 29 } } { ex with ret := true }
      else
        go { st with
          head := { st.head with mode := 18 },
          query := { st.query with u := ex.callU, v := ex.callV } } { ex with qryTag := 0 }
    else
      let l := ex.callLvl - 1
      let fr : SavitchFrame :=
        { lvl := l, u := ex.callU, v := ex.callV, mid := 0, phase := false }
      go st { ex with stack := fr :: ex.stack, callLvl := l, callV := 0 }
  else if st.head.mode = 27 then
    if ex.qryTag = 0 then
      go { st with head := { st.head with mode := 29 } }
        { ex with ret := decide (0 < st.query.val) }
    else if ex.qryTag = 1 then
      go { st with head := { st.head with mode := 30 } }
        { ex with rowSum := ex.rowSum + st.query.val, curV := ex.curV + 1 }
    else
      if 0 < st.query.val then
        go { st with
          head := { st.head with mode := 51 },
          comp := { st.comp with ans := true },
          stream := { st.stream with tBit := true } } savitchInitExtra
      else
        go { st with head := { st.head with mode := 26 } } { ex with curU := ex.curU + 1 }
  else if st.head.mode = 29 then
    if ex.stack.isEmpty then
      if !ex.outerPhase then
        if ex.ret then
          go { st with head := { st.head with mode := 30 } } { ex with curV := 0, rowSum := 0 }
        else
          go { st with head := { st.head with mode := 26 } } { ex with curU := ex.curU + 1 }
      else
        if ex.ret then
          go { st with
            head := { st.head with mode := 18 },
            query := { st.query with u := ex.curU, v := K } } { ex with qryTag := 2 }
        else
          go { st with head := { st.head with mode := 26 } } { ex with curU := ex.curU + 1 }
    else
      let fr := ex.stack.headD savitchDefaultFrame
      let rest := ex.stack.tail
      if !fr.phase then
        if ex.ret then
          go { st with head := { st.head with mode := 28 } }
            { ex with
              stack := { fr with phase := true } :: rest,
              callLvl := fr.lvl, callU := fr.mid, callV := fr.v }
        else if fr.mid + 1 < K then
          go { st with head := { st.head with mode := 28 } }
            { ex with
              stack := { fr with mid := fr.mid + 1 } :: rest,
              callLvl := fr.lvl, callU := fr.u, callV := fr.mid + 1 }
        else
          go st { ex with stack := rest, ret := false }
      else
        if ex.ret then
          go st { ex with stack := rest, ret := true }
        else if fr.mid + 1 < K then
          go { st with head := { st.head with mode := 28 } }
            { ex with
              stack := { fr with mid := fr.mid + 1, phase := false } :: rest,
              callLvl := fr.lvl, callU := fr.u, callV := fr.mid + 1 }
        else
          go st { ex with stack := rest, ret := false }
  else
    if ex.curV < K then
      go { st with
        head := { st.head with mode := 18 },
        query := { st.query with u := ex.curU, v := ex.curV } } { ex with qryTag := 1 }
    else if ex.rowSum = 2 then
      go { st with head := { st.head with mode := 26 } } { ex with curU := ex.curU + 1 }
    else
      go { st with
        head := { st.head with mode := 51 },
        comp := { st.comp with ans := false },
        stream := { st.stream with tBit := false } } savitchInitExtra

/-- Linear-space transition certificate for `savitchSolveStep`. -/
private theorem savitchSolveStep_inSpace :
    ComputableInSpaceWithOutput savitchSolveStep
      (encStepInput (encProd eKMPSState eSavitchExtra))
      (encStepAction (encProd eKMPSState eSavitchExtra))
      fun x => (encStepInput (encProd eKMPSState eSavitchExtra) x).length := by
  have h1 := computableInSpace_kmpsExt_fst eSavitchExtra
  have h2 := computableInSpace_kmpsExt_snd eSavitchExtra
  have hcont := @computableInSpace_kmpsExt_cont _ eSavitchExtra
  space [savitchSolveStep, savitchInitExtra, savitchDefaultFrame]

/-! ### Reachability proofs for `savitchReach` evaluation and Phases A & B -/

/-- Shared context for Savitch solver proofs on a fixed small tree at candidate window `s'`. -/
private structure SavitchCtx {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (w cat : List Bool) (s' c B L Dmax cTot : ℕ) (p : KMPSParams) (actOff : ℕ) : Prop where
  hlenCat : cat.length = cTot
  hp : KMPSCoreParamsOk M eS w s' c p B
  hsmall : ((ptmForest M eS w s' c).treeFinset (catSlice cat actOff c)).card < p.kThr
  hoffB : actOff + c ≤ B
  hoffC : actOff + c ≤ cTot
  hDmax : p.dPow ≤ Dmax
  hL : 1024 * (Dmax + 1) * ((encNat B).length + 1) + 512 ≤ L

private theorem SavitchCtx.enc_le {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {w cat : List Bool} {s' c B L Dmax cTot : ℕ} {p : KMPSParams} {actOff : ℕ}
    (ctx : SavitchCtx M eS w cat s' c B L Dmax cTot p actOff)
    {st : KMPSState} {ex : SavitchExtra} (hB : st.Bounded B) (hEx : ex.Bounded B Dmax) :
    (encProd eKMPSState eSavitchExtra (st, ex)).length ≤ L :=
  (length_savitchState_le hB hEx).trans ctx.hL

/-- Single-step helper for `savitchSolveStep` when heads are aligned in a solver mode. -/
private theorem savitch_step {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {w cat : List Bool} {s' c B L Dmax cTot : ℕ} {p : KMPSParams} {actOff : ℕ}
    (ctx : SavitchCtx M eS w cat s' c B L Dmax cTot p actOff)
    {st : KMPSState} (st' : KMPSState) {ex : SavitchExtra} (ex' : SavitchExtra)
    {hin : st.head.inPos < w.length + 2}
    (hsol : isKMPSExtSolverMode st = true)
    (hstep : savitchSolveStep ⟨(st, ex), inputSymAt w ⟨st.head.inPos, hin⟩,
      catalyticTape cat (st.head.catPos : ℤ)⟩ = .cont (st', ex') .stay false .stay)
    (hB : st.Bounded B) (hEx : ex.Bounded B Dmax) (hcat : st.head.catPos ≤ cTot)
    (hin' : st'.head.inPos = st.head.inPos := by rfl)
    (hcat' : st'.head.catPos = st.head.catPos := by rfl) :
    KMPSExtReaches eSavitchExtra
      (kmpsExtMachine M eS (kmpsGenCatFactor k (Fintype.card State))
        savitchInitExtra savitchSolveStep)
      w L cTot (extCfg w st ex hin cat) (extCfg w st' ex' (hin' ▸ hin) cat) :=
  KMPSExtReaches.singleSolver hsol hstep (ctx.enc_le hB hEx) hcat hin' hcat'

/-- Target `mode 51` unwinding state with output answer `ansB` and termination flag `tB`. -/
private def savitchExit51 (st : KMPSState) (inP catP : ℕ) (q : KMPSQuery) (tr : KMPSTour)
    (ansB tB : Bool) : KMPSState :=
  { st.atMode 51 inP catP q tr with
    comp := { st.comp with ans := ansB },
    stream := { st.stream with tBit := tB } }

/-- Postcondition for returning from a Savitch reachability call at `mode 29`. -/
private def SavitchEvalRes {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {w cat : List Bool} {s' c B L Dmax cTot : ℕ} {p : KMPSParams} {actOff : ℕ}
    (_ : SavitchCtx M eS w cat s' c B L Dmax cTot p actOff)
    (st : KMPSState) (ex : SavitchExtra) (hin : st.head.inPos < w.length + 2)
    (stk : List SavitchFrame) (retVal : Bool) : Prop :=
  ∃ (in' cat' : ℕ) (q' : KMPSQuery) (tr' : KMPSTour) (ex' : SavitchExtra)
    (hin' : in' < w.length + 2),
    cat' ≤ cTot ∧
    ex'.stack = stk ∧ ex'.outerPhase = ex.outerPhase ∧
    ex'.curU = ex.curU ∧ ex'.curV = ex.curV ∧ ex'.rowSum = ex.rowSum ∧
    ex'.ret = retVal ∧ ex'.Bounded B Dmax ∧
    let st' := st.atMode 29 in' cat' q' tr'
    KMPSExtReaches eSavitchExtra
      (kmpsExtMachine M eS (kmpsGenCatFactor k (Fintype.card State))
        savitchInitExtra savitchSolveStep)
      w L cTot (extCfg w st ex hin cat) (extCfg w st' ex' hin' cat) ∧ st'.Bounded B

/-- Prepend a trace prefix that preserves `(params, comp, bits, stream, pow, rip)` and outer
registers onto a `SavitchEvalRes` postcondition. -/
private theorem SavitchEvalRes.prepend {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {w cat : List Bool} {s' c B L Dmax cTot : ℕ} {p : KMPSParams} {actOff : ℕ}
    {ctx : SavitchCtx M eS w cat s' c B L Dmax cTot p actOff}
    {st₀ st₁ : KMPSState} {ex₀ ex₁ : SavitchExtra}
    {hin₀ : st₀.head.inPos < w.length + 2} {hin₁ : st₁.head.inPos < w.length + 2}
    {stk : List SavitchFrame} {r r' : Bool}
    (hres : SavitchEvalRes ctx st₁ ex₁ hin₁ stk r)
    (hr0 : KMPSExtReaches eSavitchExtra
      (kmpsExtMachine M eS (kmpsGenCatFactor k (Fintype.card State))
        savitchInitExtra savitchSolveStep)
      w L cTot (extCfg w st₀ ex₀ hin₀ cat) (extCfg w st₁ ex₁ hin₁ cat))
    (hsameSt : ∀ in' cat' q' tr',
      st₁.atMode 29 in' cat' q' tr' = st₀.atMode 29 in' cat' q' tr')
    (hop : ex₁.outerPhase = ex₀.outerPhase) (hcu : ex₁.curU = ex₀.curU)
    (hcv : ex₁.curV = ex₀.curV) (hrs : ex₁.rowSum = ex₀.rowSum) (hret : r = r') :
    SavitchEvalRes ctx st₀ ex₀ hin₀ stk r' := by
  obtain ⟨in', cat', q', tr', ex', hin', hcat', hstk', hop', hcu', hcv', hrs', hret',
    hEx', hr', hB'⟩ := hres
  have hstEq := hsameSt in' cat' q' tr'
  refine ⟨in', cat', q', tr', ex', hin', hcat', hstk', hop'.trans hop, hcu'.trans hcu,
    hcv'.trans hcv, hrs'.trans hrs, hret'.trans hret, hEx', ?_, by rw [← hstEq]; exact hB'⟩
  rw [← extCfg_congr_state hstEq ex' hin' hin' cat]
  exact hr0.trans hr'

/-- Advance the `mid` loop at `mode 29` when `exA.ret = false` (reused on both the left-branch
and right-branch failure exits of `reaches_savitchEval`). -/
private theorem savitchEval_advance {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {w cat : List Bool} {s' c B L Dmax cTot : ℕ} {p : KMPSParams} {actOff : ℕ}
    (ctx : SavitchCtx M eS w cat s' c B L Dmax cTot p actOff)
    {lvl m : ℕ} {u v : Fin p.kThr} {stk : List SavitchFrame} {ph : Bool}
    (hlvlB : lvl ≤ B) (hstkLen : stk.length + 1 ≤ Dmax) (hstkMem : ∀ f ∈ stk, f.Bounded B)
    (stA : KMPSState) (exA : SavitchExtra) (hinA : stA.head.inPos < w.length + 2)
    (hmodeA : stA.head.mode = 29) (hiA : stA.head.inPos = stA.head.tgtIn)
    (hcA : stA.head.catPos = stA.head.tgtCat) (hcpA : stA.head.catPos ≤ cTot)
    (hBA : stA.Bounded B) (hExA : exA.Bounded B Dmax)
    (hpA : stA.params = p)
    (hstkA : exA.stack = { lvl := lvl, u := u.val, v := v.val, mid := m, phase := ph } :: stk)
    (hretA : exA.ret = false)
    (hnext : ∀ (_ : m + 1 < p.kThr),
      let frN : SavitchFrame :=
        { lvl := lvl, u := u.val, v := v.val, mid := m + 1, phase := false }
      let exN : SavitchExtra :=
        { exA with stack := frN :: stk, callLvl := lvl, callU := u.val, callV := m + 1 }
      let stN : KMPSState := { stA with head := { stA.head with mode := 28 } }
      exN.Bounded B Dmax →
      SavitchEvalRes ctx stN exN hinA stk
        (((List.finRange p.kThr).drop (m + 1)).any fun mid =>
          savitchReach (ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr) lvl u mid &&
            savitchReach (ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr) lvl mid v)) :
    SavitchEvalRes ctx stA exA hinA stk
      (((List.finRange p.kThr).drop (m + 1)).any fun mid =>
        savitchReach (ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr) lvl u mid &&
          savitchReach (ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr) lvl mid v) := by
  have hKB : p.kThr ≤ B := by have := ctx.hp.two_kThr_le_B; omega
  have hKA : stA.params.kThr = p.kThr := congrArg KMPSParams.kThr hpA
  by_cases hm1 : m + 1 < p.kThr
  · let frN : SavitchFrame :=
      { lvl := lvl, u := u.val, v := v.val, mid := m + 1, phase := false }
    let exN : SavitchExtra :=
      { exA with stack := frN :: stk, callLvl := lvl, callU := u.val, callV := m + 1 }
    let stN : KMPSState := { stA with head := { stA.head with mode := 28 } }
    have hExN : exN.Bounded B Dmax :=
      hExA.push hstkLen ⟨hlvlB, u.isLt.le.trans hKB, v.isLt.le.trans hKB, hm1.le.trans hKB⟩
        hstkMem hlvlB (u.isLt.le.trans hKB) (hm1.le.trans hKB)
    have hrN := savitch_step ctx (st := stA) stN (ex := exA) exN (hin := hinA)
      (by simp [isKMPSExtSolverMode, hiA, hcA, hmodeA])
      (by cases ph <;> simp [savitchSolveStep, hmodeA, hstkA, hretA, hKA, hm1, stN, exN, frN])
      hBA hExA hcpA
    exact (hnext hm1 hExN).prepend hrN (fun _ _ _ _ => rfl) rfl rfl rfl rfl rfl
  · let exPop : SavitchExtra := { exA with stack := stk, ret := false }
    have hrPop := savitch_step ctx (st := stA) stA (ex := exA) exPop (hin := hinA)
      (by simp [isKMPSExtSolverMode, hiA, hcA, hmodeA])
      (by cases ph <;> simp [savitchSolveStep, hmodeA, hstkA, hretA, hKA, hm1, exPop])
      hBA hExA hcpA
    have hstEq := stA.with_head_eq_self hmodeA hiA hcA
    have hdropNil : (List.finRange p.kThr).drop (m + 1) = [] :=
      List.drop_eq_nil_of_le (by simp; omega)
    refine ⟨stA.head.inPos, stA.head.catPos, stA.query, stA.tour, exPop, hinA, hcpA,
      rfl, rfl, rfl, rfl, rfl, by simp [exPop, hdropNil],
      hExA.pop (by omega) hstkMem false, ?_, by rw [hstEq]; exact hBA⟩
    rw [extCfg_congr_state hstEq exPop hinA hinA cat]; exact hrPop

/-- Reusable submatrix entry query (`st → mode 18 → reaches_ext_querySub → mode 27`), shared by
the Savitch base case (`lvl = 0`) and the row-sum accumulator (`mode 30`). -/
private theorem reaches_savitchQuerySub {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {w cat : List Bool} {s' c B L Dmax cTot : ℕ} {p : KMPSParams} {actOff : ℕ}
    (ctx : SavitchCtx M eS w cat s' c B L Dmax cTot p actOff)
    (u v : Fin p.kThr) (tag : ℕ) (htag : tag ≤ B)
    (st : KMPSState) (ex : SavitchExtra) (hin : st.head.inPos < w.length + 2)
    (hp : st.params = p) (hoff : st.comp.actOff = actOff)
    (hi : st.head.inPos = st.head.tgtIn) (hc : st.head.catPos = st.head.tgtCat)
    (hcp : st.head.catPos ≤ cTot) (hB : st.Bounded B) (hEx : ex.Bounded B Dmax)
    (hsol : isKMPSExtSolverMode st = true)
    (hstep : savitchSolveStep ⟨(st, ex), inputSymAt w ⟨st.head.inPos, hin⟩,
      catalyticTape cat (st.head.catPos : ℤ)⟩ =
      .cont ({ st with
          head := { st.head with mode := 18 },
          query := { st.query with u := u.val, v := v.val } },
        { ex with qryTag := tag }) .stay false .stay) :
    ∃ (in27 cat27 : ℕ) (q27 : KMPSQuery) (tr27 : KMPSTour) (hin27 : in27 < w.length + 2),
      cat27 ≤ cTot ∧
      q27.val = ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr u v ∧
      let ex18 : SavitchExtra := { ex with qryTag := tag }
      let st27 := st.atMode 27 in27 cat27 q27 tr27
      ex18.Bounded B Dmax ∧
      KMPSExtReaches eSavitchExtra
        (kmpsExtMachine M eS (kmpsGenCatFactor k (Fintype.card State))
          savitchInitExtra savitchSolveStep)
        w L cTot (extCfg w st ex hin cat) (extCfg w st27 ex18 hin27 cat) ∧ st27.Bounded B := by
  have h64 : 64 ≤ B := ctx.hp.sixtyfour_le_B
  have hKB : p.kThr ≤ B := by have := ctx.hp.two_kThr_le_B; omega
  let st18 : KMPSState :=
    { st with
      head := { st.head with mode := 18 },
      query := { st.query with u := u.val, v := v.val } }
  let ex18 : SavitchExtra := { ex with qryTag := tag }
  have hEx18 : ex18.Bounded B Dmax := { hEx with qryTag := htag }
  obtain ⟨_, _, hq3, hq4, hq5, hq6⟩ := hB.query_le
  have hB18 : st18.Bounded B :=
    (hB.with_head_mode (by omega)).with_query (u.isLt.le.trans hKB) (v.isLt.le.trans hKB)
      hq3 hq4 hq5 hq6
  have hr1 := savitch_step ctx (st := st) st18 (ex := ex) ex18 (hin := hin) hsol hstep hB hEx hcp
  obtain ⟨in27, cat27, q27, tr27, hin27, hcat27, hval27, hrQ, hB27⟩ :=
    reaches_ext_querySub (D_c := kmpsGenCatFactor k (Fintype.card State))
      (initEx := savitchInitExtra) (encEx := eSavitchExtra) (solveStep := savitchSolveStep)
      st18 ex18 u v ctx.hlenCat ctx.hp hp hoff rfl rfl rfl ctx.hsmall ctx.hoffB ctx.hoffC
      hB18 (fun _ hB' => ctx.enc_le hB' hEx18) hin (hi ▸ hin) hcp (hc ▸ hcp)
  exact ⟨in27, cat27, q27, tr27, hin27, hcat27, hval27, hEx18, hr1.trans hrQ, hB27⟩

/-- Skip an unreachable vertex `u` at `mode 29` (`stack = []`, `ret = false`) and advance `curU`
to `u + 1` at `mode 26` (shared by Phase A and Phase B). -/
private theorem reaches_savitchSkipUnreach {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {w cat : List Bool} {s' c B L Dmax cTot : ℕ} {p : KMPSParams} {actOff : ℕ}
    (ctx : SavitchCtx M eS w cat s' c B L Dmax cTot p actOff)
    {uIdx : ℕ} (hu : uIdx < p.kThr) (st2 : KMPSState) (ex2 : SavitchExtra)
    (hin2 : st2.head.inPos < w.length + 2) (hm29 : st2.head.mode = 29)
    (hi2 : st2.head.inPos = st2.head.tgtIn) (hc2 : st2.head.catPos = st2.head.tgtCat)
    (hcp2 : st2.head.catPos ≤ cTot) (hB2 : st2.Bounded B) (hstk2 : ex2.stack = [])
    (hcu2 : ex2.curU = uIdx) (hret2 : ex2.ret = false) (hEx2 : ex2.Bounded B Dmax) :
    let exNext : SavitchExtra := { ex2 with curU := uIdx + 1 }
    let stNext : KMPSState := { st2 with head := { st2.head with mode := 26 } }
    exNext.Bounded B Dmax ∧
    KMPSExtReaches eSavitchExtra
      (kmpsExtMachine M eS (kmpsGenCatFactor k (Fintype.card State))
        savitchInitExtra savitchSolveStep)
      w L cTot (extCfg w st2 ex2 hin2 cat) (extCfg w stNext exNext hin2 cat) ∧
    stNext.Bounded B := by
  have h64 : 64 ≤ B := ctx.hp.sixtyfour_le_B
  have hKB : p.kThr ≤ B := by have := ctx.hp.two_kThr_le_B; omega
  let exNext : SavitchExtra := { ex2 with curU := uIdx + 1 }
  let stNext : KMPSState := { st2 with head := { st2.head with mode := 26 } }
  have hstep : savitchSolveStep ⟨(st2, ex2), inputSymAt w ⟨st2.head.inPos, hin2⟩,
      catalyticTape cat (st2.head.catPos : ℤ)⟩ = .cont (stNext, exNext) .stay false .stay := by
    cases hop : ex2.outerPhase <;>
      simp [savitchSolveStep, hm29, hstk2, hop, hcu2, hret2, stNext, exNext]
  exact ⟨{ hEx2 with curU := (Nat.succ_le_of_lt hu).trans hKB },
    savitch_step ctx (st := st2) stNext (ex := ex2) exNext (hin := hin2)
      (by simp [isKMPSExtSolverMode, hi2, hc2, hm29]) hstep hB2 hEx2 hcp2,
    hB2.with_head_mode (by omega)⟩

/-- Correctness of recursive `savitchReach` evaluation (`mode 28 → mode 29`) by induction on
`lvl`: preserves `stack`, `outerPhase`, `curU`, `curV`, `rowSum`, and restores `cat` bit-for-bit. -/
private theorem reaches_savitchEval {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {w cat : List Bool} {s' c B L Dmax cTot : ℕ} {p : KMPSParams} {actOff : ℕ}
    (ctx : SavitchCtx M eS w cat s' c B L Dmax cTot p actOff) :
    ∀ (lvl : ℕ) (u v : Fin p.kThr) (st : KMPSState) (ex : SavitchExtra)
      (hin : st.head.inPos < w.length + 2),
      st.params = p → st.comp.actOff = actOff →
      st.head.mode = 28 → st.head.inPos = st.head.tgtIn → st.head.catPos = st.head.tgtCat →
      st.head.catPos ≤ cTot → st.Bounded B →
      ex.callLvl = lvl → ex.callU = u.val → ex.callV = v.val →
      lvl + ex.stack.length ≤ Dmax → ex.Bounded B Dmax →
      SavitchEvalRes ctx st ex hin ex.stack
        (savitchReach (ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr) lvl u v)
  | 0, u, v, st, ex, hin, hp, hoff, hm28, hi, hc, hcp, hB, hlvl, hu, hv, _, hEx => by
    have h64 := ctx.hp.sixtyfour_le_B
    have hsol28 : isKMPSExtSolverMode st = true := by simp [isKMPSExtSolverMode, hi, hc, hm28]
    by_cases huv : u = v
    · subst huv
      have hstEq := st.with_head_same 29 hi hc
      refine ⟨_, _, _, _, { ex with ret := true }, hin, hcp, rfl, rfl, rfl, rfl, rfl, by simp,
        { hEx with }, ?_, hstEq.symm ▸ hB.with_head_mode (by omega)⟩
      rw [extCfg_congr_state hstEq ({ ex with ret := true } : SavitchExtra) hin hin cat]
      exact savitch_step ctx (st := st) { st with head := { st.head with mode := 29 } } (ex := ex)
        { ex with ret := true } hsol28 (by simp [savitchSolveStep, hm28, hlvl, hu, hv]) hB hEx hcp
    · obtain ⟨in27, cat27, q27, tr27, hin27, hcat27, hval27, hEx18, hrQ, hB27⟩ :=
        reaches_savitchQuerySub ctx u v 0 (Nat.zero_le _) st ex hin hp hoff hi hc hcp hB hEx hsol28
          (by simp [savitchSolveStep, hm28, hlvl, hu, hv, Fin.val_ne_of_ne huv])
      let st27 := st.atMode 27 in27 cat27 q27 tr27
      exact ⟨in27, cat27, q27, tr27, { ex with qryTag := 0, ret := decide (0 < q27.val) }, hin27,
        hcat27, rfl, rfl, rfl, rfl, rfl, by simp [hval27, huv], { hEx18 with },
        hrQ.trans (savitch_step ctx (st := st27) { st27 with head := { st27.head with mode := 29 } }
          (ex := { ex with qryTag := 0 }) { ex with qryTag := 0, ret := decide (0 < q27.val) }
          (hin := hin27) (by simp [isKMPSExtSolverMode, st27])
          (by simp [savitchSolveStep, st27, KMPSState.atMode]) hB27 hEx18 hcat27),
        hB27.with_head_mode (by omega)⟩
  | lvl + 1, u, v, st, ex, hin, hp, hoff, hm28, hi, hc, hcp, hB, hlvl, hu, hv, hdepth, hEx => by
    let C := ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr
    have hKB := (Nat.le_mul_of_pos_left p.kThr (by decide)).trans ctx.hp.two_kThr_le_B
    have h64 := ctx.hp.sixtyfour_le_B
    have hlvlB : lvl ≤ B := (Nat.le_succ lvl).trans (show lvl + 1 ≤ B from hlvl ▸ hEx.callLvl)
    let fr0 : SavitchFrame := { lvl := lvl, u := u.val, v := v.val, mid := 0, phase := false }
    let exPush : SavitchExtra := { ex with stack := fr0 :: ex.stack, callLvl := lvl, callV := 0 }
    have hloop : ∀ (rem m : ℕ), m < p.kThr → p.kThr - m = rem → ∀ inM catM qM trM
        (exM : SavitchExtra) (hinM : inM < w.length + 2), catM ≤ cTot →
        (st.atMode 28 inM catM qM trM).Bounded B → exM.stack = { fr0 with mid := m } :: ex.stack →
        exM.callLvl = lvl → exM.callU = u.val → exM.callV = m → exM.Bounded B Dmax →
        SavitchEvalRes ctx (st.atMode 28 inM catM qM trM) exM hinM ex.stack
          (((List.finRange p.kThr).drop m).any fun mid =>
            savitchReach C lvl u mid && savitchReach C lvl mid v) := fun rem => by
      induction rem with
      | zero => exact fun m hm hrem => by omega
      | succ rem ih =>
        intro m hm hrem inM catM qM trM exM hinM hcpM hBM hstkM hclM hcuM hcvM hExM
        let mFin : Fin p.kThr := ⟨m, hm⟩
        obtain ⟨in1, cat1, q1, tr1, ex1, hin1, hcat1, hstk1, hop1, hcu1, hcv1, hrs1, hret1,
          hEx1, hr1, hB1⟩ := reaches_savitchEval ctx lvl u mFin (st.atMode 28 inM catM qM trM) exM
            hinM hp hoff rfl rfl rfl hcpM hBM hclM hcuM hcvM
            ((show lvl + exM.stack.length = lvl + 1 + ex.stack.length by
              rw [hstkM, List.length_cons, ← Nat.add_assoc, Nat.add_right_comm]) ▸ hdepth) hExM
        let st1 := st.atMode 29 in1 cat1 q1 tr1
        have hdrop : (List.finRange p.kThr).drop m = mFin :: (List.finRange p.kThr).drop (m + 1) :=
          (List.drop_eq_getElem_cons (by simp [hm])).trans (by simp [mFin])
        cases hL1 : savitchReach C lvl u mFin with
        | false =>
          exact (savitchEval_advance ctx hlvlB (by omega) hEx.mem st1 ex1 hin1 rfl rfl rfl hcat1
            hB1 hEx1 hp (hstk1.trans hstkM) (hret1.trans hL1) fun hm1 hExN =>
              ih (m + 1) hm1 (by omega) in1 cat1 q1 tr1 _ hin1 hcat1 (hB1.with_head_mode (by omega))
                rfl rfl rfl rfl hExN).prepend
            hr1 (fun _ _ _ _ => rfl) hop1 hcu1 hcv1 hrs1
            (by rw [hdrop, List.any_cons, hL1, Bool.false_and, Bool.false_or])
        | true =>
          let exR : SavitchExtra :=
            { ex1 with stack := { fr0 with mid := m, phase := true } :: ex.stack,
                       callLvl := lvl, callU := m, callV := v.val }
          have hrToR := savitch_step ctx (st := st1) (st.atMode 28 in1 cat1 q1 tr1) (ex := ex1) exR
            (hin := hin1) (by simp [isKMPSExtSolverMode, st1])
            (by simp [savitchSolveStep, st1, hstk1.trans hstkM, hret1.trans hL1, exR, fr0,
              KMPSState.atMode]) hB1 hEx1 hcat1
          obtain ⟨in2, cat2, q2, tr2, ex2, hin2, hcat2, hstk2, hop2, hcu2, hcv2, hrs2, hret2,
            hEx2, hr2, hB2⟩ := reaches_savitchEval ctx lvl mFin v (st.atMode 28 in1 cat1 q1 tr1)
              exR hin1 hp hoff rfl rfl rfl hcat1 (hB1.with_head_mode (by omega)) rfl rfl rfl
              ((show lvl + exR.stack.length = lvl + 1 + ex.stack.length by
                simp only [exR, List.length_cons, ← Nat.add_assoc, Nat.add_right_comm]) ▸ hdepth)
              (hEx1.push (by omega) ⟨hlvlB, u.isLt.le.trans hKB, v.isLt.le.trans hKB,
                hm.le.trans hKB⟩ hEx.mem hlvlB (hm.le.trans hKB) (v.isLt.le.trans hKB))
          let st2 := st.atMode 29 in2 cat2 q2 tr2
          cases hR1 : savitchReach C lvl mFin v with
          | true =>
            exact ⟨in2, cat2, q2, tr2, { ex2 with stack := ex.stack, ret := true }, hin2, hcat2,
              rfl, hop2.trans hop1, hcu2.trans hcu1, hcv2.trans hcv1, hrs2.trans hrs1,
              by simp [hdrop, hL1, hR1], hEx2.pop hEx.len hEx.mem true,
              ((hr1.trans hrToR).trans hr2).trans (savitch_step ctx (st := st2) st2 (ex := ex2)
                { ex2 with stack := ex.stack, ret := true } (hin := hin2)
                (by simp [isKMPSExtSolverMode, st2])
                (by simp [savitchSolveStep, st2, hstk2, exR, hret2.trans hR1]) hB2 hEx2 hcat2), hB2⟩
          | false =>
            exact (savitchEval_advance ctx hlvlB (by omega) hEx.mem st2 ex2 hin2 rfl rfl rfl hcat2
              hB2 hEx2 hp (by simpa [exR] using hstk2) (hret2.trans hR1) fun hm1 hExN =>
                ih (m + 1) hm1 (by omega) in2 cat2 q2 tr2 _ hin2 hcat2
                  (hB2.with_head_mode (by omega)) rfl rfl rfl rfl hExN).prepend
              ((hr1.trans hrToR).trans hr2) (fun _ _ _ _ => rfl) (hop2.trans hop1) (hcu2.trans hcu1)
              (hcv2.trans hcv1) (hrs2.trans hrs1)
              (by rw [hdrop, List.any_cons, hL1, hR1, Bool.and_false, Bool.false_or])
    have hstEq := st.with_head_eq_self hm28 hi hc
    exact (hloop p.kThr 0 (lt_of_lt_of_le (Nat.two_pow_pos p.b) ctx.hp.two_pow_b_le)
        (Nat.sub_zero _) st.head.inPos st.head.catPos st.query st.tour exPush hin hcp
        (hstEq.symm ▸ hB) rfl rfl hu rfl
        (hEx.push (by omega) ⟨hlvlB, u.isLt.le.trans hKB, v.isLt.le.trans hKB, Nat.zero_le _⟩
          hEx.mem hlvlB hEx.callU (Nat.zero_le _))).prepend
      (savitch_step ctx (st := st) (st.atMode 28 st.head.inPos st.head.catPos st.query st.tour)
        (ex := ex) exPush (hin := hin) (by simp [isKMPSExtSolverMode, hi, hc, hm28])
        (by simp [savitchSolveStep, hm28, hlvl, hu, hv, exPush, fr0, hstEq]) hB hEx hcp)
      (fun _ _ _ _ => rfl) rfl rfl rfl rfl (by simp [savitchReach_succ, C])

/-- Top-level Savitch call launcher (`mode 26 → 28 → reaches_savitchEval → 29`), reused across
both Phase A and Phase B loops and early exits. -/
private theorem reaches_savitchLaunch {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {w cat : List Bool} {s' c B L Dmax cTot : ℕ} {p : KMPSParams} {actOff : ℕ}
    (ctx : SavitchCtx M eS w cat s' c B L Dmax cTot p actOff)
    (iStart u : Fin p.kThr) (st : KMPSState) (ex : SavitchExtra)
    (hin : st.head.inPos < w.length + 2) (hp : st.params = p) (hoff : st.comp.actOff = actOff)
    (his : st.stream.iStart = iStart.val) (hm26 : st.head.mode = 26)
    (hi : st.head.inPos = st.head.tgtIn) (hc : st.head.catPos = st.head.tgtCat)
    (hcp : st.head.catPos ≤ cTot) (hB : st.Bounded B) (hcur : ex.curU = u.val)
    (hEx : ex.Bounded B Dmax) :
    SavitchEvalRes ctx st ex hin []
      (savitchReach (ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr) p.dPow iStart u) := by
  have h64 : 64 ≤ B := ctx.hp.sixtyfour_le_B
  have hKB : p.kThr ≤ B := by have := ctx.hp.two_kThr_le_B; omega
  have hdB : p.dPow ≤ B := hp ▸ hB.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let st28 : KMPSState := { st with head := { st.head with mode := 28 } }
  let ex28 : SavitchExtra :=
    { ex with stack := [], callLvl := p.dPow, callU := iStart.val, callV := u.val, ret := false }
  have hEx28 : ex28.Bounded B Dmax :=
    { hEx with
      len := Nat.zero_le _, mem := fun _ h => by simp [ex28] at h,
      callLvl := hdB, callU := iStart.isLt.le.trans hKB, callV := u.isLt.le.trans hKB }
  have hr28 := savitch_step ctx (st := st) st28 (ex := ex) ex28 (hin := hin)
    (by simp [isKMPSExtSolverMode, hi, hc, hm26])
    (by simp [savitchSolveStep, hm26, congrArg KMPSParams.kThr hp, congrArg KMPSParams.dPow hp,
      his, hcur, u.isLt, st28, ex28]) hB hEx hcp
  exact (reaches_savitchEval ctx p.dPow iStart u st28 ex28 hin hp hoff rfl hi hc hcp
    (hB.with_head_mode (by omega)) rfl rfl rfl (by simp [ex28, ctx.hDmax]) hEx28).prepend
    hr28 (fun _ _ _ _ => rfl) rfl rfl rfl rfl rfl

/-- Row-sum accumulation loop (`mode 30`, `curV = 0..K`): computes `∑ v : Fin K, C curU v` and
either returns to `mode 26` with `curU + 1` (if sum = `2`) or exits to `mode 51` with
`tBit = false` (if sum ≠ `2`). -/
private theorem reaches_savitchRowSum {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {w cat : List Bool} {s' c B L Dmax cTot : ℕ} {p : KMPSParams} {actOff : ℕ}
    (ctx : SavitchCtx M eS w cat s' c B L Dmax cTot p actOff)
    (u : Fin p.kThr) (st : KMPSState) (ex : SavitchExtra)
    (hin : st.head.inPos < w.length + 2)
    (hp : st.params = p) (hoff : st.comp.actOff = actOff)
    (hm30 : st.head.mode = 30) (hi : st.head.inPos = st.head.tgtIn)
    (hc : st.head.catPos = st.head.tgtCat) (hcp : st.head.catPos ≤ cTot) (hB : st.Bounded B)
    (hstk : ex.stack = []) (hop : ex.outerPhase = false)
    (hcurU : ex.curU = u.val) (hcurV : ex.curV = 0) (hrow0 : ex.rowSum = 0)
    (hEx : ex.Bounded B Dmax) :
    let C := ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr
    (∑ v : Fin p.kThr, C u v = 2 →
      ∃ (in' cat' : ℕ) (q' : KMPSQuery) (tr' : KMPSTour) (ex' : SavitchExtra)
        (hin' : in' < w.length + 2),
        cat' ≤ cTot ∧ ex'.stack = [] ∧ ex'.outerPhase = false ∧ ex'.curU = u.val + 1 ∧
        ex'.Bounded B Dmax ∧
        let st' := st.atMode 26 in' cat' q' tr'
        KMPSExtReaches eSavitchExtra
          (kmpsExtMachine M eS (kmpsGenCatFactor k (Fintype.card State))
            savitchInitExtra savitchSolveStep)
          w L cTot (extCfg w st ex hin cat) (extCfg w st' ex' hin' cat) ∧ st'.Bounded B) ∧
    (∑ v : Fin p.kThr, C u v ≠ 2 →
      ∃ (in' cat' : ℕ) (q' : KMPSQuery) (tr' : KMPSTour) (hin' : in' < w.length + 2),
        cat' ≤ cTot ∧
        let st51 : KMPSState :=
          { st.atMode 51 in' cat' q' tr' with
            comp := { st.comp with ans := false },
            stream := { st.stream with tBit := false } }
        KMPSExtReaches eSavitchExtra
          (kmpsExtMachine M eS (kmpsGenCatFactor k (Fintype.card State))
            savitchInitExtra savitchSolveStep)
          w L cTot (extCfg w st ex hin cat) (extCfg w st51 savitchInitExtra hin' cat) ∧
        st51.Bounded B) := by
  let C := ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr
  have h64 : 64 ≤ B := ctx.hp.sixtyfour_le_B
  have hKB : p.kThr ≤ B := by have := ctx.hp.two_kThr_le_B; omega
  have hrowLe := ptmTreeSub_rowSum_le_two M eS w s' c (catSlice cat actOff c) p.kThr u
  have hkEq : st.params.kThr = p.kThr := congrArg KMPSParams.kThr hp
  have hpref : ∀ (vIdx : ℕ) (hv : vIdx ≤ p.kThr),
      ∃ (in1 cat1 : ℕ) (q1 : KMPSQuery) (tr1 : KMPSTour) (ex1 : SavitchExtra)
        (hin1 : in1 < w.length + 2),
        cat1 ≤ cTot ∧ ex1.stack = [] ∧ ex1.outerPhase = false ∧
        ex1.curU = u.val ∧ ex1.curV = vIdx ∧
        ex1.rowSum = ∑ v : Fin p.kThr, (if v.val < vIdx then C u v else 0) ∧
        ex1.Bounded B Dmax ∧
        let st1 := st.atMode 30 in1 cat1 q1 tr1
        KMPSExtReaches eSavitchExtra
          (kmpsExtMachine M eS (kmpsGenCatFactor k (Fintype.card State))
            savitchInitExtra savitchSolveStep)
          w L cTot (extCfg w st ex hin cat) (extCfg w st1 ex1 hin1 cat) ∧ st1.Bounded B := by
    intro vIdx
    induction vIdx with
    | zero =>
      intro _
      have hstEq := st.with_head_eq_self hm30 hi hc
      refine ⟨st.head.inPos, st.head.catPos, st.query, st.tour, ex, hin, hcp,
        hstk, hop, hcurU, hcurV, by simp [hrow0], hEx, ?_, by rw [hstEq]; exact hB⟩
      rw [extCfg_congr_state hstEq ex hin hin cat]
      exact KMPSExtReaches.refl (Nat.cast_nonneg _) (Int.ofNat_le.mpr hcp)
    | succ vIdx ih =>
      intro hv
      obtain ⟨in1, cat1, q1, tr1, ex1, hin1, hcat1, hstk1, hop1, hcu1, hcv1, hrs1, hEx1,
        hr1, hB1⟩ := ih (by omega)
      let st1 := st.atMode 30 in1 cat1 q1 tr1
      obtain ⟨in27, cat27, q27, tr27, hin27, hcat27, hmat, hEx18, hrQ, hB27⟩ :=
        reaches_savitchQuerySub ctx u ⟨vIdx, hv⟩ 1 (by omega) st1 ex1 hin1 hp hoff rfl rfl hcat1
          hB1 hEx1 (by simp [isKMPSExtSolverMode, st1])
          (by simp [savitchSolveStep, st1, hkEq, hcu1, hcv1, show vIdx < p.kThr by omega])
      have hsumNext : ex1.rowSum + q27.val =
          ∑ v : Fin p.kThr, (if v.val < vIdx + 1 then C u v else 0) := by
        rw [hrs1, hmat]; exact sum_fin_ite_lt_succ (C u) hv
      have hsumLe2 : ex1.rowSum + q27.val ≤ 2 := by
        rw [hsumNext]
        exact (Finset.sum_le_sum fun v _ => by
          split_ifs <;> [exact le_rfl; exact Nat.zero_le _]).trans hrowLe
      let ex18 : SavitchExtra := { ex1 with qryTag := 1 }
      let ex2 : SavitchExtra := { ex18 with rowSum := ex1.rowSum + q27.val, curV := vIdx + 1 }
      let st27 := st1.atMode 27 in27 cat27 q27 tr27
      let st2 : KMPSState := { st27 with head := { st27.head with mode := 30 } }
      have hrBack := savitch_step ctx (st := st27) st2 (ex := ex18) ex2 (hin := hin27)
        (by simp [isKMPSExtSolverMode, st27])
        (by simp [savitchSolveStep, st27, ex18, hcv1, st2, ex2]) hB27 hEx18 hcat27
      exact ⟨in27, cat27, q27, tr27, ex2, hin27, hcat27, hstk1, hop1, hcu1, rfl, hsumNext,
        { hEx18 with curV := hv.trans hKB, rowSum := hsumLe2.trans (by omega) },
        (hr1.trans hrQ).trans hrBack, hB27.with_head_mode (by omega)⟩
  obtain ⟨inK, catK, qK, trK, exK, hinK, hcatK, hstkK, hopK, hcuK, hcvK, hrsK, hExK, hrK, hBK⟩ :=
    hpref p.kThr le_rfl
  have hrsFull : exK.rowSum = ∑ v : Fin p.kThr, C u v := by simpa [Fin.is_lt] using hrsK
  let stK := st.atMode 30 inK catK qK trK
  constructor
  · intro h2
    let ex26 : SavitchExtra := { exK with curU := u.val + 1 }
    let st26 : KMPSState := { stK with head := { stK.head with mode := 26 } }
    have hrEnd := savitch_step ctx (st := stK) st26 (ex := exK) ex26 (hin := hinK)
      (by simp [isKMPSExtSolverMode, stK])
      (by simp [savitchSolveStep, stK, hkEq, hcvK, hrsFull.trans h2, hcuK, st26, ex26])
      hBK hExK hcatK
    exact ⟨inK, catK, qK, trK, ex26, hinK, hcatK, hstkK, hopK, rfl,
      { hExK with curU := (Nat.succ_le_of_lt u.isLt).trans hKB },
      hrK.trans hrEnd, hBK.with_head_mode (by omega)⟩
  · intro hne2
    let st51 : KMPSState :=
      { stK with
        head := { stK.head with mode := 51 },
        comp := { stK.comp with ans := false },
        stream := { stK.stream with tBit := false } }
    have hrEnd := savitch_step ctx (st := stK) st51 (ex := exK) savitchInitExtra (hin := hinK)
      (by simp [isKMPSExtSolverMode, stK])
      (by simp [savitchSolveStep, stK, hkEq, hcvK, hrsFull.symm ▸ hne2, st51]) hBK hExK hcatK
    exact ⟨inK, catK, qK, trK, hinK, hcatK, hrK.trans hrEnd, hBK.with_head_mode (by omega)⟩

/-- Transition from a reachable Phase A return (`mode 29`, `ret = true`) into
`reaches_savitchRowSum` (reused in both the Phase A loop body and the escaping-vertex exit). -/
private theorem reaches_savitchRowCheck {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {w cat : List Bool} {s' c B L Dmax cTot : ℕ} {p : KMPSParams} {actOff : ℕ}
    (ctx : SavitchCtx M eS w cat s' c B L Dmax cTot p actOff)
    (u : Fin p.kThr) (st2 : KMPSState) (ex2 : SavitchExtra) (hin2 : st2.head.inPos < w.length + 2)
    (hp : st2.params = p) (hoff : st2.comp.actOff = actOff) (hm29 : st2.head.mode = 29)
    (hi2 : st2.head.inPos = st2.head.tgtIn) (hc2 : st2.head.catPos = st2.head.tgtCat)
    (hcp2 : st2.head.catPos ≤ cTot) (hB2 : st2.Bounded B) (hstk2 : ex2.stack = [])
    (hop2 : ex2.outerPhase = false) (hcu2 : ex2.curU = u.val) (hret2 : ex2.ret = true)
    (hEx2 : ex2.Bounded B Dmax) :
    let C := ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr
    (∑ v : Fin p.kThr, C u v = 2 →
      ∃ (in' cat' : ℕ) (q' : KMPSQuery) (tr' : KMPSTour) (ex' : SavitchExtra)
        (hin' : in' < w.length + 2),
        cat' ≤ cTot ∧ ex'.stack = [] ∧ ex'.outerPhase = false ∧ ex'.curU = u.val + 1 ∧
        ex'.Bounded B Dmax ∧
        let st' := st2.atMode 26 in' cat' q' tr'
        KMPSExtReaches eSavitchExtra
          (kmpsExtMachine M eS (kmpsGenCatFactor k (Fintype.card State))
            savitchInitExtra savitchSolveStep)
          w L cTot (extCfg w st2 ex2 hin2 cat) (extCfg w st' ex' hin' cat) ∧ st'.Bounded B) ∧
    (∑ v : Fin p.kThr, C u v ≠ 2 →
      ∃ (in' cat' : ℕ) (q' : KMPSQuery) (tr' : KMPSTour) (hin' : in' < w.length + 2),
        cat' ≤ cTot ∧
        let st51 : KMPSState :=
          { st2.atMode 51 in' cat' q' tr' with
            comp := { st2.comp with ans := false },
            stream := { st2.stream with tBit := false } }
        KMPSExtReaches eSavitchExtra
          (kmpsExtMachine M eS (kmpsGenCatFactor k (Fintype.card State))
            savitchInitExtra savitchSolveStep)
          w L cTot (extCfg w st2 ex2 hin2 cat) (extCfg w st51 savitchInitExtra hin' cat) ∧
        st51.Bounded B) := by
  have h64 : 64 ≤ B := ctx.hp.sixtyfour_le_B
  let ex30 : SavitchExtra := { ex2 with curV := 0, rowSum := 0 }
  let st30 : KMPSState := { st2 with head := { st2.head with mode := 30 } }
  have hr30 := savitch_step ctx (st := st2) st30 (ex := ex2) ex30 (hin := hin2)
    (by simp [isKMPSExtSolverMode, hi2, hc2, hm29])
    (by simp [savitchSolveStep, hm29, hstk2, hop2, hret2, st30, ex30]) hB2 hEx2 hcp2
  have hrs := reaches_savitchRowSum ctx u st30 ex30 hin2 hp hoff rfl hi2 hc2 hcp2
    (hB2.with_head_mode (by omega)) hstk2 hop2 hcu2 rfl rfl
    { hEx2 with curV := Nat.zero_le _, rowSum := Nat.zero_le _ }
  exact ⟨(fun h2 =>
      let ⟨in3, cat3, q3, tr3, ex3, hin3, hcat3, hstk3, hop3, hcu3, hEx3, hr, hB3⟩ := hrs.1 h2
      ⟨in3, cat3, q3, tr3, ex3, hin3, hcat3, hstk3, hop3, hcu3, hEx3, hr30.trans hr, hB3⟩),
    (fun hne =>
      let ⟨in3, cat3, q3, tr3, hin3, hcat3, hr, hB3⟩ := hrs.2 hne
      ⟨in3, cat3, q3, tr3, hin3, hcat3, hr30.trans hr, hB3⟩)⟩

/-- Shared outer `curU = 0..uIdx` prefix scan for Phases A and B at aligned `mode 26`: launches
`reaches_savitchLaunch` at each `u < uIdx`, skips unreachable vertices via
`reaches_savitchSkipUnreach`, and invokes `hStep` on reachable vertices. -/
private theorem reaches_savitchOuterPrefix {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {w cat : List Bool} {s' c B L Dmax cTot : ℕ} {p : KMPSParams} {actOff : ℕ}
    (ctx : SavitchCtx M eS w cat s' c B L Dmax cTot p actOff)
    (iStart : Fin p.kThr) (phase : Bool) (st : KMPSState) (ex : SavitchExtra)
    (hin : st.head.inPos < w.length + 2)
    (hp : st.params = p) (hoff : st.comp.actOff = actOff) (his : st.stream.iStart = iStart.val)
    (hm26 : st.head.mode = 26) (hi : st.head.inPos = st.head.tgtIn)
    (hc : st.head.catPos = st.head.tgtCat) (hcp : st.head.catPos ≤ cTot) (hB : st.Bounded B)
    (hstk : ex.stack = []) (hop : ex.outerPhase = phase) (hcur0 : ex.curU = 0)
    (hEx : ex.Bounded B Dmax)
    (uIdx : ℕ) (hu : uIdx ≤ p.kThr)
    (hStep : ∀ (u : Fin p.kThr) (in2 cat2 : ℕ) (q2 : KMPSQuery) (tr2 : KMPSTour)
        (ex2 : SavitchExtra) (hin2 : in2 < w.length + 2),
        let st2 := st.atMode 29 in2 cat2 q2 tr2
        u.val < uIdx → cat2 ≤ cTot → st2.Bounded B → ex2.stack = [] → ex2.outerPhase = phase →
        ex2.curU = u.val → ex2.ret = true → ex2.Bounded B Dmax →
        savitchReach (ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr) p.dPow iStart u =
          true →
        ∃ (in3 cat3 : ℕ) (q3 : KMPSQuery) (tr3 : KMPSTour) (ex3 : SavitchExtra)
          (hin3 : in3 < w.length + 2),
          cat3 ≤ cTot ∧ ex3.stack = [] ∧ ex3.outerPhase = phase ∧ ex3.curU = u.val + 1 ∧
          ex3.Bounded B Dmax ∧
          let st3 := st.atMode 26 in3 cat3 q3 tr3
          KMPSExtReaches eSavitchExtra
            (kmpsExtMachine M eS (kmpsGenCatFactor k (Fintype.card State))
              savitchInitExtra savitchSolveStep)
            w L cTot (extCfg w st2 ex2 hin2 cat) (extCfg w st3 ex3 hin3 cat) ∧ st3.Bounded B) :
    ∃ (in1 cat1 : ℕ) (q1 : KMPSQuery) (tr1 : KMPSTour) (ex1 : SavitchExtra)
      (hin1 : in1 < w.length + 2),
      cat1 ≤ cTot ∧ ex1.stack = [] ∧ ex1.outerPhase = phase ∧ ex1.curU = uIdx ∧
      ex1.Bounded B Dmax ∧
      let st1 := st.atMode 26 in1 cat1 q1 tr1
      KMPSExtReaches eSavitchExtra
        (kmpsExtMachine M eS (kmpsGenCatFactor k (Fintype.card State))
          savitchInitExtra savitchSolveStep)
        w L cTot (extCfg w st ex hin cat) (extCfg w st1 ex1 hin1 cat) ∧ st1.Bounded B := by
  induction uIdx with
  | zero =>
    have hstEq := st.with_head_eq_self hm26 hi hc
    refine ⟨st.head.inPos, st.head.catPos, st.query, st.tour, ex, hin, hcp,
      hstk, hop, hcur0, hEx, ?_, by rw [hstEq]; exact hB⟩
    rw [extCfg_congr_state hstEq ex hin hin cat]
    exact KMPSExtReaches.refl (Nat.cast_nonneg _) (Int.ofNat_le.mpr hcp)
  | succ uIdx ih =>
    obtain ⟨in1, cat1, q1, tr1, ex1, hin1, hcat1, _, hop1, hcu1, hEx1, hr1, hB1⟩ :=
      ih (by omega) fun u in2 cat2 q2 tr2 ex2 hin2 hlt =>
        hStep u in2 cat2 q2 tr2 ex2 hin2 (by omega)
    let uFin : Fin p.kThr := ⟨uIdx, hu⟩
    let st1 := st.atMode 26 in1 cat1 q1 tr1
    obtain ⟨in2, cat2, q2, tr2, ex2, hin2, hcat2, hstk2, hop2, hcu2, _, _, hret2, hEx2,
      hrEval, hB2⟩ :=
      reaches_savitchLaunch ctx iStart uFin st1 ex1 hin1 hp hoff his rfl rfl rfl hcat1 hB1
        hcu1 hEx1
    let st2 := st1.atMode 29 in2 cat2 q2 tr2
    cases hreach : savitchReach (ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr)
        p.dPow iStart uFin with
    | false =>
      obtain ⟨hExN, hrNext, hBN⟩ := reaches_savitchSkipUnreach ctx hu st2 ex2 hin2 rfl rfl rfl
        hcat2 hB2 hstk2 (hcu2.trans hcu1) (hret2.trans hreach) hEx2
      exact ⟨in2, cat2, q2, tr2, { ex2 with curU := uIdx + 1 }, hin2, hcat2, hstk2,
        hop2.trans hop1, rfl, hExN, (hr1.trans hrEval).trans hrNext, hBN⟩
    | true =>
      obtain ⟨in3, cat3, q3, tr3, ex3, hin3, hcat3, hstk3, hop3, hcu3, hEx3, hrS, hB3⟩ :=
        hStep uFin in2 cat2 q2 tr2 ex2 hin2 (Nat.lt_succ_self _) hcat2 hB2 hstk2
          (hop2.trans hop1) (hcu2.trans hcu1) (hret2.trans hreach) hEx2 hreach
      exact ⟨in3, cat3, q3, tr3, ex3, hin3, hcat3, hstk3, hop3, hcu3, hEx3,
        (hr1.trans hrEval).trans hrS, hB3⟩

/-- Phase A loop (`mode 26`, `outerPhase = false`, `curU = 0..K`): either verifies that every
reachable vertex has row sum `2` and enters Phase B (`outerPhase = true, curU = 0`), or finds a
reachable escaping vertex and jumps to `mode 51` with `tBit = false`. -/
private theorem reaches_savitchPhaseA {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {w cat : List Bool} {s' c B L Dmax cTot : ℕ} {p : KMPSParams} {actOff : ℕ}
    (ctx : SavitchCtx M eS w cat s' c B L Dmax cTot p actOff)
    (iStart : Fin p.kThr) (st : KMPSState) (ex : SavitchExtra)
    (hin : st.head.inPos < w.length + 2)
    (hp : st.params = p) (hoff : st.comp.actOff = actOff) (his : st.stream.iStart = iStart.val)
    (hm26 : st.head.mode = 26) (hi : st.head.inPos = st.head.tgtIn)
    (hc : st.head.catPos = st.head.tgtCat) (hcp : st.head.catPos ≤ cTot) (hB : st.Bounded B)
    (hstk : ex.stack = []) (hop : ex.outerPhase = false) (hcur0 : ex.curU = 0)
    (hEx : ex.Bounded B Dmax) :
    let C := ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr
    ((∀ u : Fin p.kThr, savitchReach C p.dPow iStart u = true → ∑ v : Fin p.kThr, C u v = 2) →
      ∃ (in' cat' : ℕ) (q' : KMPSQuery) (tr' : KMPSTour) (ex' : SavitchExtra)
        (hin' : in' < w.length + 2),
        cat' ≤ cTot ∧ ex'.stack = [] ∧ ex'.outerPhase = true ∧ ex'.curU = 0 ∧
        ex'.Bounded B Dmax ∧
        let st' := st.atMode 26 in' cat' q' tr'
        KMPSExtReaches eSavitchExtra
          (kmpsExtMachine M eS (kmpsGenCatFactor k (Fintype.card State))
            savitchInitExtra savitchSolveStep)
          w L cTot (extCfg w st ex hin cat) (extCfg w st' ex' hin' cat) ∧ st'.Bounded B) ∧
    ((∃ u : Fin p.kThr, savitchReach C p.dPow iStart u = true ∧ ∑ v : Fin p.kThr, C u v ≠ 2) →
      ∃ (in' cat' : ℕ) (q' : KMPSQuery) (tr' : KMPSTour) (hin' : in' < w.length + 2),
        cat' ≤ cTot ∧
        let st51 : KMPSState :=
          { st.atMode 51 in' cat' q' tr' with
            comp := { st.comp with ans := false },
            stream := { st.stream with tBit := false } }
        KMPSExtReaches eSavitchExtra
          (kmpsExtMachine M eS (kmpsGenCatFactor k (Fintype.card State))
            savitchInitExtra savitchSolveStep)
          w L cTot (extCfg w st ex hin cat) (extCfg w st51 savitchInitExtra hin' cat) ∧
        st51.Bounded B) := by
  let C := ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr
  have hkEq : st.params.kThr = p.kThr := congrArg KMPSParams.kThr hp
  have hrun (uIdx : ℕ) (hu : uIdx ≤ p.kThr)
      (hall : ∀ u : Fin p.kThr, u.val < uIdx → savitchReach C p.dPow iStart u = true →
        ∑ v : Fin p.kThr, C u v = 2) :=
    reaches_savitchOuterPrefix ctx iStart false st ex hin hp hoff his hm26 hi hc hcp hB hstk hop
      hcur0 hEx uIdx hu
      fun u in2 cat2 q2 tr2 ex2 hin2 hlt hcat2 hB2 hstk2 hop2 hcu2 hret2 hEx2 hr =>
        (reaches_savitchRowCheck ctx u (st.atMode 29 in2 cat2 q2 tr2) ex2 hin2 hp hoff rfl rfl rfl
          hcat2 hB2 hstk2 hop2 hcu2 hret2 hEx2).1 (hall u hlt hr)
  constructor
  · intro hall
    obtain ⟨inK, catK, qK, trK, exK, hinK, hcatK, hstkK, hopK, hcuK, hExK, hrK, hBK⟩ :=
      hrun p.kThr le_rfl (fun u _ => hall u)
    let stK := st.atMode 26 inK catK qK trK
    let exB : SavitchExtra := { exK with outerPhase := true, curU := 0 }
    have hrB := savitch_step ctx (st := stK) stK (ex := exK) exB (hin := hinK)
      (by simp [isKMPSExtSolverMode, stK])
      (by simp [savitchSolveStep, stK, hkEq, hcuK, hopK, exB]) hBK hExK hcatK
    exact ⟨inK, catK, qK, trK, exB, hinK, hcatK, hstkK, rfl, rfl,
      { hExK with curU := Nat.zero_le _ }, hrK.trans hrB, hBK⟩
  · intro hex
    classical
    let P : ℕ → Prop := fun j => ∃ hj : j < p.kThr,
      savitchReach C p.dPow iStart ⟨j, hj⟩ = true ∧ ∑ v : Fin p.kThr, C ⟨j, hj⟩ v ≠ 2
    have hP : ∃ j, P j := by
      obtain ⟨u, hr, hne⟩ := hex
      exact ⟨u.val, u.isLt, hr, hne⟩
    let j₀ := Nat.find hP
    obtain ⟨hj₀, hrj₀, hnej₀⟩ := Nat.find_spec hP
    obtain ⟨in1, cat1, q1, tr1, ex1, hin1, hcat1, _, hop1, hcu1, hEx1, hr1, hB1⟩ :=
      hrun j₀ hj₀.le fun u hlt hr => by
        by_contra hne
        exact Nat.find_min hP hlt ⟨u.isLt, hr, hne⟩
    let st1 := st.atMode 26 in1 cat1 q1 tr1
    obtain ⟨in2, cat2, q2, tr2, ex2, hin2, hcat2, hstk2, hop2, hcu2, _, _, hret2, hEx2,
      hrEval, hB2⟩ :=
      reaches_savitchLaunch ctx iStart ⟨j₀, hj₀⟩ st1 ex1 hin1 hp hoff his rfl rfl rfl hcat1 hB1
        hcu1 hEx1
    let st2 := st1.atMode 29 in2 cat2 q2 tr2
    obtain ⟨in3, cat3, q3, tr3, hin3, hcat3, hrRC, hB3⟩ :=
      (reaches_savitchRowCheck ctx ⟨j₀, hj₀⟩ st2 ex2 hin2 hp hoff rfl rfl rfl hcat2 hB2 hstk2
        (hop2.trans hop1) (hcu2.trans hcu1) (hret2.trans hrj₀) hEx2).2 hnej₀
    exact ⟨in3, cat3, q3, tr3, hin3, hcat3, (hr1.trans hrEval).trans hrRC, hB3⟩

/-- Query `ptmTreeAcceptVec u` from a reachable Phase B return (`mode 29 → 18 → 27`), reused in
both the Phase B loop body and the accepting-witness exit. -/
private theorem reaches_savitchAcceptQuery {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {w cat : List Bool} {s' c B L Dmax cTot : ℕ} {p : KMPSParams} {actOff : ℕ}
    (ctx : SavitchCtx M eS w cat s' c B L Dmax cTot p actOff)
    (u : Fin p.kThr) (st2 : KMPSState) (ex2 : SavitchExtra) (hin2 : st2.head.inPos < w.length + 2)
    (hp : st2.params = p) (hoff : st2.comp.actOff = actOff) (hm29 : st2.head.mode = 29)
    (hi2 : st2.head.inPos = st2.head.tgtIn) (hc2 : st2.head.catPos = st2.head.tgtCat)
    (hcp2 : st2.head.catPos ≤ cTot) (hB2 : st2.Bounded B) (hstk2 : ex2.stack = [])
    (hop2 : ex2.outerPhase = true) (hcu2 : ex2.curU = u.val) (hret2 : ex2.ret = true)
    (hEx2 : ex2.Bounded B Dmax) :
    ∃ (in27 cat27 : ℕ) (q27 : KMPSQuery) (tr27 : KMPSTour) (hin27 : in27 < w.length + 2),
      cat27 ≤ cTot ∧
      q27.val = ptmTreeAcceptVec M eS w s' c (catSlice cat actOff c) p.kThr u ∧
      let ex18 : SavitchExtra := { ex2 with qryTag := 2 }
      let st27 := st2.atMode 27 in27 cat27 q27 tr27
      ex18.Bounded B Dmax ∧
      KMPSExtReaches eSavitchExtra
        (kmpsExtMachine M eS (kmpsGenCatFactor k (Fintype.card State))
          savitchInitExtra savitchSolveStep)
        w L cTot (extCfg w st2 ex2 hin2 cat) (extCfg w st27 ex18 hin27 cat) ∧ st27.Bounded B := by
  have h64 : 64 ≤ B := ctx.hp.sixtyfour_le_B
  have hKB : p.kThr ≤ B := by have := ctx.hp.two_kThr_le_B; omega
  let st18 : KMPSState :=
    { st2 with
      head := { st2.head with mode := 18 },
      query := { st2.query with u := u.val, v := p.kThr } }
  let ex18 : SavitchExtra := { ex2 with qryTag := 2 }
  have hEx18 : ex18.Bounded B Dmax := { hEx2 with qryTag := show 2 ≤ B by omega }
  obtain ⟨_, _, hq3, hq4, hq5, hq6⟩ := hB2.query_le
  have hB18 : st18.Bounded B :=
    (hB2.with_head_mode (by omega)).with_query (u.isLt.le.trans hKB) hKB
      hq3 hq4 hq5 hq6
  have hrTo18 := savitch_step ctx (st := st2) st18 (ex := ex2) ex18 (hin := hin2)
    (by simp [isKMPSExtSolverMode, hi2, hc2, hm29])
    (by simp [savitchSolveStep, hm29, congrArg KMPSParams.kThr hp, hstk2, hop2, hcu2, hret2,
      st18, ex18]) hB2 hEx2 hcp2
  obtain ⟨in27, cat27, q27, tr27, hin27, hcat27, hval27, hrQ, hB27⟩ :=
    reaches_ext_queryAccept (D_c := kmpsGenCatFactor k (Fintype.card State))
      (initEx := savitchInitExtra) (encEx := eSavitchExtra) (solveStep := savitchSolveStep)
      st18 ex18 u ctx.hlenCat ctx.hp hp hoff rfl rfl rfl ctx.hsmall ctx.hoffB ctx.hoffC
      hB18 (fun _ hB' => ctx.enc_le hB' hEx18) hin2 (hi2 ▸ hin2) hcp2 (hc2 ▸ hcp2)
  exact ⟨in27, cat27, q27, tr27, hin27, hcat27, hval27, hEx18, hrTo18.trans hrQ, hB27⟩

/-- Phase B loop (`mode 26`, `outerPhase = true`, `curU = 0..K`): jumps to `mode 51` with
`tBit = true` and `comp.ans = decide (∃ u, savitchReach C dPow iStart u = true ∧ 0 < e u)`. -/
private theorem reaches_savitchPhaseB {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {w cat : List Bool} {s' c B L Dmax cTot : ℕ} {p : KMPSParams} {actOff : ℕ}
    (ctx : SavitchCtx M eS w cat s' c B L Dmax cTot p actOff)
    (iStart : Fin p.kThr) (st : KMPSState) (ex : SavitchExtra)
    (hin : st.head.inPos < w.length + 2)
    (hp : st.params = p) (hoff : st.comp.actOff = actOff) (his : st.stream.iStart = iStart.val)
    (hm26 : st.head.mode = 26) (hi : st.head.inPos = st.head.tgtIn)
    (hc : st.head.catPos = st.head.tgtCat) (hcp : st.head.catPos ≤ cTot) (hB : st.Bounded B)
    (hstk : ex.stack = []) (hop : ex.outerPhase = true) (hcur0 : ex.curU = 0)
    (hEx : ex.Bounded B Dmax) :
    let C := ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr
    let e := ptmTreeAcceptVec M eS w s' c (catSlice cat actOff c) p.kThr
    ∃ (in' cat' : ℕ) (q' : KMPSQuery) (tr' : KMPSTour) (hin' : in' < w.length + 2),
      cat' ≤ cTot ∧
      let ansB := open scoped Classical in
        decide (∃ u : Fin p.kThr, savitchReach C p.dPow iStart u = true ∧ 0 < e u)
      let st51 : KMPSState :=
        { st.atMode 51 in' cat' q' tr' with
          comp := { st.comp with ans := ansB },
          stream := { st.stream with tBit := true } }
      KMPSExtReaches eSavitchExtra
        (kmpsExtMachine M eS (kmpsGenCatFactor k (Fintype.card State))
          savitchInitExtra savitchSolveStep)
        w L cTot (extCfg w st ex hin cat) (extCfg w st51 savitchInitExtra hin' cat) ∧
      st51.Bounded B := by
  classical
  let C := ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr
  let e := ptmTreeAcceptVec M eS w s' c (catSlice cat actOff c) p.kThr
  have h64 : 64 ≤ B := ctx.hp.sixtyfour_le_B
  have hKB : p.kThr ≤ B := (Nat.le_mul_of_pos_left p.kThr (by decide)).trans ctx.hp.two_kThr_le_B
  have hkEq : st.params.kThr = p.kThr := congrArg KMPSParams.kThr hp
  have hrun (uIdx : ℕ) (hu : uIdx ≤ p.kThr)
      (hnone : ∀ u : Fin p.kThr, u.val < uIdx → savitchReach C p.dPow iStart u = true → e u = 0) :=
    reaches_savitchOuterPrefix ctx iStart true st ex hin hp hoff his hm26 hi hc hcp hB hstk hop
      hcur0 hEx uIdx hu fun u in2 cat2 q2 tr2 ex2 hin2 hlt hcat2 hB2 hstk2 hop2 hcu2 hret2
        hEx2 hr => by
        let st2 := st.atMode 29 in2 cat2 q2 tr2
        obtain ⟨in27, cat27, q27, tr27, hin27, hcat27, hval27, hEx18, hrAQ, hB27⟩ :=
          reaches_savitchAcceptQuery ctx u st2 ex2 hin2 hp hoff rfl rfl rfl hcat2 hB2 hstk2
            hop2 hcu2 hret2 hEx2
        let st27 := st2.atMode 27 in27 cat27 q27 tr27
        let ex18 : SavitchExtra := { ex2 with qryTag := 2 }
        have hrNext := savitch_step ctx (st := st27)
          { st27 with head := { st27.head with mode := 26 } } (ex := ex18)
          { ex18 with curU := u.val + 1 } (hin := hin27) (by simp [isKMPSExtSolverMode, st27])
          (by simp [savitchSolveStep, st27, ex18, hcu2, hval27.trans (hnone u hlt hr)])
          hB27 hEx18 hcat27
        exact ⟨in27, cat27, q27, tr27, { ex18 with curU := u.val + 1 }, hin27, hcat27, hstk2,
          hop2, rfl, { hEx18 with curU := (Nat.succ_le_of_lt u.isLt).trans hKB },
          hrAQ.trans hrNext, hB27.with_head_mode (by omega)⟩
  by_cases hex : ∃ u : Fin p.kThr, savitchReach C p.dPow iStart u = true ∧ 0 < e u
  · have hP : ∃ j, ∃ hj : j < p.kThr,
        savitchReach C p.dPow iStart ⟨j, hj⟩ = true ∧ 0 < e ⟨j, hj⟩ := by
      obtain ⟨u, hr, hpos⟩ := hex
      exact ⟨u.val, u.isLt, hr, hpos⟩
    let j₀ := Nat.find hP
    obtain ⟨hj₀, hrj₀, hposj₀⟩ := Nat.find_spec hP
    obtain ⟨in1, cat1, q1, tr1, ex1, hin1, hcat1, _, hop1, hcu1, hEx1, hr1, hB1⟩ :=
      hrun j₀ hj₀.le fun u hlt hr => by
        by_contra hne
        exact Nat.find_min hP hlt ⟨u.isLt, hr, Nat.pos_of_ne_zero hne⟩
    let st1 := st.atMode 26 in1 cat1 q1 tr1
    obtain ⟨in2, cat2, q2, tr2, ex2, hin2, hcat2, hstk2, hop2, hcu2, _, _, hret2, hEx2,
      hrEval, hB2⟩ :=
      reaches_savitchLaunch ctx iStart ⟨j₀, hj₀⟩ st1 ex1 hin1 hp hoff his rfl rfl rfl hcat1 hB1
        hcu1 hEx1
    let st2 := st1.atMode 29 in2 cat2 q2 tr2
    obtain ⟨in27, cat27, q27, tr27, hin27, hcat27, hval27, hEx18, hrAQ, hB27⟩ :=
      reaches_savitchAcceptQuery ctx ⟨j₀, hj₀⟩ st2 ex2 hin2 hp hoff rfl rfl rfl hcat2 hB2 hstk2
        (hop2.trans hop1) (hcu2.trans hcu1) (hret2.trans hrj₀) hEx2
    let st27 := st2.atMode 27 in27 cat27 q27 tr27
    let ex18 : SavitchExtra := { ex2 with qryTag := 2 }
    let st51 := savitchExit51 st27 in27 cat27 q27 tr27 true true
    have hrEnd := savitch_step ctx (st := st27) st51 (ex := ex18) savitchInitExtra (hin := hin27)
      (by simp [isKMPSExtSolverMode, st27])
      (by simp [savitchSolveStep, st27, ex18, show 0 < q27.val by rw [hval27]; exact hposj₀,
        st51, savitchExit51, KMPSState.atMode]) hB27 hEx18 hcat27
    exact ⟨in27, cat27, q27, tr27, hin27, hcat27,
      by dsimp only [C, e] at hex; simpa only [decide_eq_true hex, st51, savitchExit51, st27, st2,
        st1, KMPSState.atMode] using ((hr1.trans hrEval).trans hrAQ).trans hrEnd,
      hB27.with_head_mode (by omega)⟩
  · obtain ⟨inK, catK, qK, trK, exK, hinK, hcatK, _, hopK, hcuK, hExK, hrK, hBK⟩ :=
      hrun p.kThr le_rfl fun u _ hr => by
        by_contra hne
        exact hex ⟨u, hr, Nat.pos_of_ne_zero hne⟩
    let stK := st.atMode 26 inK catK qK trK
    let st51 := savitchExit51 stK inK catK qK trK false true
    have hrEnd := savitch_step ctx (st := stK) st51 (ex := exK) savitchInitExtra (hin := hinK)
      (by simp [isKMPSExtSolverMode, stK])
      (by simp [savitchSolveStep, stK, hkEq, hcuK, hopK, st51, savitchExit51, KMPSState.atMode])
      hBK hExK hcatK
    exact ⟨inK, catK, qK, trK, hinK, hcatK,
      by dsimp only [C, e] at hex; simpa only [decide_eq_false hex, st51, savitchExit51, stK,
        KMPSState.atMode] using hrK.trans hrEnd,
      hBK.with_head_mode (by omega)⟩

end Cslib.Complexity.CatalyticStep

namespace Cslib.Complexity

open CatalyticStep Matrix
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeMachine

/-- **KMPS Theorem 3 (Catalytic Savitch Theorem)**
([KouckyMertzPyneSami2025], arXiv:2504.08444v1, §1.3 & §3.1, Theorem 3):
for all `s, c : ℕ → ℕ` with `log n ≤ s(n) ≤ c(n)` (with `c(n) ≤ 2 ^ s(n)` supplied by `CNSPACE`
and no space-constructibility assumption on `s` or `c`),
`CNSPACE(s, c) ⊆ CSPACE(O(s^2), O(c))`. -/
theorem CNSPACE_subset_CSPACE_sq {α : Type} {enc : α ↪ List Bool} {s c : ℕ → ℕ}
    (hlog : ∀ n, Nat.log2 n ≤ s n) (hsc : ∀ n, s n ≤ c n)
    {A : Set α} (hA : A ∈ CNSPACE enc s c) :
    ∃ D D_c : ℕ, A ∈ CSPACE enc (fun n => D * (s n + 1) ^ 2) (fun n => D_c * (c n + 1)) := by
  classical
  rcases hA with ⟨haddr, k, State, hFin, ntm, hdec⟩
  let _ : Fintype (MultiTapeNTM.ChoiceTable.ScanState (k + 1) State) := Fintype.ofFinite _
  let M := ntm.choiceTable
  let eS := Fintype.equivFin (MultiTapeNTM.ChoiceTable.ScanState (k + 1) State)
  let cardS := Fintype.card (MultiTapeNTM.ChoiceTable.ScanState (k + 1) State)
  let D_c := kmpsGenCatFactor k cardS
  let mach := kmpsExtMachine M eS D_c savitchInitExtra savitchSolveStep
  obtain ⟨C_B, hB_enc⟩ := kmpsGen_encNat_regBound_le k cardS hlog hsc haddr
  let DmaxFn (n : ℕ) : ℕ := 2 * (kmpsGenBConst k cardS * (s n + 1)) + 4
  let BFn (n : ℕ) : ℕ := D_c * (c n + 1) + kmpsGenRegBound k cardS n (s n) (c n)
  let LFn (n : ℕ) : ℕ := 1024 * (DmaxFn n + 1) * (C_B * (s n + 1) + 2) + 512
  have hL_bound (n : ℕ) : 1024 * (DmaxFn n + 1) * ((encNat (BFn n)).length + 1) + 512 ≤ LFn n := by
    have := hB_enc n
    dsimp only [BFn, LFn, D_c]
    nlinarith
  let A_L := 1024 * (2 * kmpsGenBConst k cardS + 5) * (C_B + 2) + 513
  have hLFn_le (n : ℕ) : LFn n + 1 ≤ A_L * (s n + 1) ^ 2 := by
    have hm := Nat.mul_le_mul
      (show DmaxFn n + 1 ≤ (2 * kmpsGenBConst k cardS + 5) * (s n + 1) by
        dsimp only [DmaxFn]
        nlinarith)
      (show C_B * (s n + 1) + 2 ≤ (C_B + 2) * (s n + 1) by nlinarith)
    have hsq : 1 ≤ (s n + 1) ^ 2 := by nlinarith
    dsimp only [LFn, A_L]
    nlinarith
  obtain ⟨D, hD⟩ := kmpsExtMachine_mem_CSPACE_sq (enc := enc) (A := A) (s := s) (c := c) (L := LFn)
    (D_c := D_c) (A_L := A_L) eSavitchExtra mach haddr hLFn_le
    (kmpsExtMachine_inSpace M eS D_c savitchInitExtra eSavitchExtra savitchSolveStep_inSpace)
    (fun a τ hlen => by
      let n := (enc a).length
      exact reaches_ext_genSLoop (M := M) (eS := eS) (initEx := savitchInitExtra)
        (encEx := eSavitchExtra) (solveStep := savitchSolveStep) (outBit := decide (a ∈ A))
        hlen (hlog n) (hsc n) (haddr n) le_rfl
        (fun st hBst => (length_savitchState_le hBst (savitchInitExtra_bounded _ _)).trans
          (hL_bound n))
        (fun τAct hτ => let ⟨T, hV, _⟩ := DecidesCatalyticallyNTM.choiceTable_spec hdec a τAct hτ
          ⟨T, hV⟩)
        (fun s' hs' st36 hin36 catMid T hvalMid iStart tStart hlenM hm36 hi36 hc36 hcp36 hp36
            hex36 his36 _ hB36 hsmM htStart heqStart hcntStart => by
          have hpComp := kmpsGenParams_compOk M eS (hlog n) hs' (hsc n) (haddr n)
            (kmpsGenRegBound_le_uniform (hlog n) hs' (hsc n) (haddr n)) le_rfl
          have hctx : SavitchCtx M eS (enc a) catMid s' (c n) (BFn n) (LFn n) (DmaxFn n)
              (D_c * (c n + 1)) st36.params st36.comp.actOff :=
            { hlenCat := hlenM, hp := hp36.symm ▸ hpComp.toKMPSCoreParamsOk,
              hsmall := hsmM, hoffB := hex36.trans (hp36.symm ▸ hpComp.extraBase_le_B),
              hoffC := hex36.trans (hp36.symm ▸ hpComp.extraBase_le_cTot),
              hDmax := hp36.symm ▸ kmpsGenParams_dPow_le (hlog n) hs' (haddr n), hL := hL_bound n }
          have h64 : 64 ≤ BFn n := hctx.hp.sixtyfour_le_B
          have hB36' : st36.Bounded (BFn n) := hB36
          let st26 : KMPSState := { st36 with head := { st36.head with mode := 26 } }
          have hr36 := savitch_step hctx (st := st36) st26 (ex := savitchInitExtra)
            savitchInitExtra (hin := hin36) (by simp [isKMPSExtSolverMode, hi36, hc36, hm36])
            (by simp [savitchSolveStep, hm36, st26]) hB36' (savitchInitExtra_bounded _ _) hcp36
          let τAct := List.ofFn (catSlice catMid st36.comp.actOff (c n))
          have hτEnc : encodeCatTape (c n) (catalyticTape τAct) =
              catSlice catMid st36.comp.actOff (c n) :=
            funext fun i => by simp [encodeCatTape, catalyticTape, τAct]
          let C := ptmTreeSub M eS (enc a) s' (c n) (catSlice catMid st36.comp.actOff (c n))
            st36.params.kThr
          have hK_le : st36.params.kThr ≤ 2 ^ st36.params.dPow :=
            hp36.symm ▸ kmpsGenParams_kThr_le_two_pow_dPow k cardS n s' (c n) _
          have hPhA := reaches_savitchPhaseA hctx iStart st26 savitchInitExtra hin36 rfl rfl his36
            rfl hi36 hc36 hcp36 (hB36'.with_head_mode (by omega)) rfl rfl rfl
            (savitchInitExtra_bounded _ _)
          by_cases hnoEsc : ∀ u : Fin st36.params.kThr,
              savitchReach C st36.params.dPow iStart u = true →
                ∑ v : Fin st36.params.kThr, C u v = 2
          · obtain ⟨inB, catB, qB, trB, exB, hinB, hcatB, hstkB, hopB, hcuB, hExB, hrA, hBB⟩ :=
              hPhA.1 hnoEsc
            obtain ⟨in51, cat51, q51, tr51, hin51, hcat51, hrB, hB51⟩ :=
              reaches_savitchPhaseB hctx iStart (st26.atMode 26 inB catB qB trB) exB hinB rfl rfl
                his36 rfl rfl rfl hcatB hBB hstkB hopB hcuB hExB
            have hfull := stayCount_eq_full_of_savitch M eS (enc a) s' (c n)
              (catSlice catMid st36.comp.actOff (c n)) hK_le iStart le_rfl hnoEsc
            have h1 := ptmTreeMatrix_cnspace_iff ntm eS hdec a τAct (by simp [τAct, n])
              (by rwa [hτEnc]) le_rfl (by rwa [hτEnc]) (by rwa [hτEnc]) (by rwa [hτEnc])
              (by rwa [hτEnc])
            have h2 := ptmTreeSub_accept_pos_iff_exists_reach M eS (enc a) s' (c n)
              (catSlice catMid st36.comp.actOff (c n)) hsmM le_rfl iStart
            have hiff : a ∈ A ↔
                ∃ u : Fin st36.params.kThr, savitchReach C st36.params.dPow iStart u = true ∧
                  0 < ptmTreeAcceptVec M eS (enc a) s' (c n)
                    (catSlice catMid st36.comp.actOff (c n)) st36.params.kThr u := by
              dsimp only at h1 h2
              rw [hτEnc] at h1
              rw [h1, h2]
              exact exists_congr fun u =>
                and_congr_left fun _ => (savitchReach_iff_exists_lt C hK_le iStart u).symm
            exact ⟨in51, cat51, _, tr51, q51, { st36.stream with tBit := true }, st36.pow,
              st36.rip, hin51, hcat51, (fun _ => decide_eq_decide.mpr hiff.symm), (fun _ => rfl),
              (hr36.trans hrA).trans hrB, hB51⟩
          · push Not at hnoEsc
            obtain ⟨in51, cat51, q51, tr51, hin51, hcat51, hrA, hB51⟩ := hPhA.2 hnoEsc
            have hneS := ne_of_savitch_escape hvalMid hτEnc hsmM hK_le htStart heqStart hcntStart
              hnoEsc
            exact ⟨in51, cat51, false, tr51, q51, { st36.stream with tBit := false }, st36.pow,
              st36.rip, hin51, hcat51, (fun h => by cases h), (fun h => absurd h hneS),
              hr36.trans hrA, hB51⟩))
  exact ⟨D, D_c, hD⟩

-- Concrete non-vacuity check: `CNSPACE_subset_CSPACE_sq` applies to `s(n) = n + 1`, `c(n) = 2 ^ n`.
private example {α : Type} {enc : α ↪ List Bool} {A : Set α}
    (hA : A ∈ CNSPACE enc (fun n => n + 1) (fun n => 2 ^ n)) :
    ∃ D D_c : ℕ, A ∈ CSPACE enc (fun n => D * (n + 2) ^ 2) (fun n => D_c * (2 ^ n + 1)) :=
  CNSPACE_subset_CSPACE_sq (s := fun n => n + 1) (c := fun n => 2 ^ n)
    (fun n => (Nat.log2_le_self n).trans (Nat.le_succ n))
    (fun _ => Nat.lt_two_pow_self) hA

end Cslib.Complexity
