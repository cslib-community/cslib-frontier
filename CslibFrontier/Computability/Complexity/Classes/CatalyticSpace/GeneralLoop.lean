/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.GeneralCompress
import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.KMPSTour
import CslibFrontier.Tactic.Space

/-!
# General `s'`-enumeration driver for KMPS catalytic collapses

Implements the space-constructibility-free `s'`-enumeration outer loop (`modes 0..4`, `33..35`,
and `54` at `compT = 0`) on top of `GeneralCompress.lean` for arbitrary
`log n ≤ s(n) ≤ c(n) ≤ 2 ^ s(n)` ([KouckyMertzPyneSami2025], arXiv:2504.08444v1, §3,
Theorems 3–7):

- `kmpsGenStepInit` (`modes 0..4`): measures `n = w.length` (`mode 0`) and `cTot = cat.length`
  (`mode 1`), recovers exact `c = cTot / D_c - 1`, and iteratively loads `kmpsGenParams` for each
  candidate window `s' = 0, 1, ..., s` (`modes 2..4`) in linear clean space.
- `kmpsGenStepLocate` (`modes 33..35`): reversibly locates `initCleanCode` inside the active small
  tree, flagging `stream.tBit = false` and restoring `cat` bit-for-bit whenever `s'` is too small.
- `kmpsGenStepComp` (`modes 40..56`): agrees with `kmpsStepComp` everywhere except
  `mode 54 ∧ compT = 0`, where `tBit = true` halts with `comp.ans` and `tBit = false` increments
  `s' := s' + 1` and re-enters `mode 2`.
- `reaches_genSLoop`: generic end-to-end induction from `mach.initCfg w τ` to halting, parameterized
  by an abstract cost-tracked reachability relation `R` (instantiated by `OracleKMPSReaches` in
  `Theorem7.lean`, deterministic extra-state reachability in `Savitch.lean` / `BCP.lean` /
  `PyneTradeoff.lean`, and nondeterministic catalytic reachability in `ImmermanSzelepcsenyi.lean`).

## Main definitions

* `Cslib.Complexity.CatalyticStep.kmpsGenStepInit`,
  `Cslib.Complexity.CatalyticStep.kmpsGenStepLocate`,
  `Cslib.Complexity.CatalyticStep.kmpsGenStepComp`
* `Cslib.Complexity.CatalyticStep.IsKMPSGenLoopMachine`

## Main results

* `Cslib.Complexity.CatalyticStep.kmpsGenStepInit_inSpace`,
  `Cslib.Complexity.CatalyticStep.kmpsGenStepLocate_inSpace`,
  `Cslib.Complexity.CatalyticStep.kmpsGenStepComp_inSpace`
* `Cslib.Complexity.CatalyticStep.reaches_genInit_measure`,
  `Cslib.Complexity.CatalyticStep.reaches_genInit_params`,
  `Cslib.Complexity.CatalyticStep.reaches_genLocateInit`,
  `Cslib.Complexity.CatalyticStep.reaches_genSLoop`

## References

* [M. Koucký, I. Mertz, E. Pyne, S. Sami, *Collapsing Catalytic Classes*, arXiv:2504.08444v1,
  §3, Theorems 3–7, 2025][KouckyMertzPyneSami2025]
-/

public section

namespace Cslib.Complexity.CatalyticStep

open Cslib.Complexity Cslib.Catalytic
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeMachine

/-! ### General `s'`-enumeration transitions (`modes 0..4, 33..35, 54(compT=0)`) -/

/-- General Phase 0 startup (`modes 0..4`): measures `n` on input tape (`mode 0`), measures
`cTot` on catalytic tape and recovers `c = cTot / D_c - 1` (`mode 1`), then iteratively computes
`kmpsGenParams` for the current candidate `s'` (`modes 2..4`, re-entered on `s' := s' + 1`). -/
@[expose] def kmpsGenStepInit {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (D_c : ℕ) (x : StepInput KMPSState) : StepAction KMPSState :=
  let st := x.state
  let p := st.params
  if st.head.mode = 0 then
    if x.inSym.isSome then
      .cont { st with
        head := { st.head with inPos := st.head.inPos + 1 },
        params := { p with n := p.n + 1 } } .right false .stay
    else
      .cont { st with
        head := { st.head with mode := 1, tgtIn := 1, tgtCat := 0 },
        params := { p with c := 0 } } .stay false .stay
  else if st.head.mode = 1 then
    if x.catSym.isSome then
      .cont { st with
        head := { st.head with catPos := st.head.catPos + 1, tgtCat := st.head.catPos + 1 },
        params := { p with c := p.c + 1 } } .stay false .right
    else
      .cont { st with
        head := { st.head with mode := 2, tgtIn := 1, tgtCat := 0 },
        params := { p with s := 0, c := p.c / D_c - 1, pow3 := 1 },
        tour := { st.tour with steps := 0 } } .stay false .stay
  else if st.head.mode = 2 then
    if st.tour.steps < 2 * p.s + 1 then
      .cont { st with
        params := { p with pow3 := 3 * p.pow3 },
        tour := { st.tour with steps := st.tour.steps + 1 } } .stay false .stay
    else
      let tapeB := (2 * p.s + 1) * p.pow3
      let wc := (Fintype.card State + 1) * 3 * (p.n + 2) * (p.c + 2) * tapeB ^ k
      let ic := packW (Fintype.card State) p.n p.c ((eS M.initial).val + 1) 0 1 1
        (Nat.ofDigits tapeB (List.replicate k (packCleanTape p.s p.s 0)))
      .cont { st with
        head := { st.head with mode := 3 },
        params := { p with wCard := wc, b := 1, kThr := 1, initCode := ic } } .stay false .stay
  else if st.head.mode = 3 then
    if p.kThr < p.wCard + 1 then
      .cont { st with params := { p with b := p.b + 1, kThr := 2 * p.kThr } } .stay false .stay
    else
      let twoB := 2 * p.kThr
      let kt := twoB * twoB
      let ms := p.c / p.b + 2
      .cont { st with
        head := { st.head with mode := 4 },
        params := { p with
          kThr := kt, mSteps := ms, extraBase := p.c + ms * p.b,
          dPow := 0, lPow := 1 } } .stay false .stay
  else
    if p.lPow < p.kThr + 1 then
      .cont { st with params := { p with dPow := p.dPow + 1, lPow := 2 * p.lPow } }
        .stay false .stay
    else
      .cont { st with
        head := { st.head with mode := 40 },
        params := { p with bitW := 0 },
        comp := { st.comp with compT := 0, actOff := 0, inBrute := false } } .stay false .stay

/-- Reversible initial-configuration location (`modes 33..35`): unwinds `initCode + 1` up to
`2 * kThr` steps; if root `(0, true)` is reached, enters `mode 36` with `stream.iStart = tour.cnt`
and `stream.tBit = true`; otherwise walks `tour.steps` forward via `mode 9 → 35` to restore `cat`
and returns to `mode 51` with `stream.tBit = false`. -/
@[expose] def kmpsGenStepLocate (x : StepInput KMPSState) : StepAction KMPSState :=
  let st := x.state
  let p := st.params
  let t := st.tour
  if st.head.mode = 33 then
    .cont { st with
      head := { st.head with mode := 13 },
      tour := { t with
        fwd := false, node := p.initCode + 1, dir := true,
        steps := 0, cnt := 0, goal := 2 * p.kThr, loopRet := 34 } } .stay false .stay
  else if st.head.mode = 34 then
    if decide (t.node = 0) && t.dir then
      .cont { st with
        head := { st.head with mode := 36 },
        stream := { st.stream with iStart := t.cnt, tBit := true } } .stay false .stay
    else
      .cont { st with
        head := { st.head with mode := 9 },
        tour := { t with fwd := true, goal := t.steps, steps := 0, loopRet := 35 } }
        .stay false .stay
  else
    .cont { st with
      head := { st.head with mode := 51 },
      stream := { st.stream with tBit := false },
      comp := { st.comp with ans := false } } .stay false .stay

/-- General `s'`-enumerating compress-or-compute transition (`modes 40..56`): agrees with
`kmpsStepComp` everywhere except `mode 54 ∧ compT = 0`, where `tBit = true` halts with `comp.ans`
and `tBit = false` increments `s' := s' + 1` and jumps back to `mode 2`. -/
@[expose] def kmpsGenStepComp (x : StepInput KMPSState) : StepAction KMPSState :=
  let st := x.state
  if st.head.mode = 54 && decide (st.comp.compT = 0) then
    if st.stream.tBit then .halt st.comp.ans
    else
      .cont { st with
        head := { st.head with mode := 2 },
        params := { st.params with s := st.params.s + 1, pow3 := 1 },
        tour := { st.tour with steps := 0 } } .stay false .stay
  else kmpsStepComp x

/-- Specification that a `CatalyticStepMachine KMPSState` implements the full general `s'`-loop
shell (`modes 0..24, 33..35, 40..56`), leaving only `modes 25..32` and `36..39` for the consumer
small-tree solver. -/
structure IsKMPSGenLoopMachine {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (D_c : ℕ) (mach : CatalyticStepMachine KMPSState) : Prop
    extends IsKMPSCompMachine M eS mach where
  /-- Initial state equals `kmpsInitState`. -/
  init_eq : mach.init = kmpsInitState
  /-- Execute `kmpsGenStepInit` on `mode 0` (regardless of alignment). -/
  init_mode0_eq (x : StepInput KMPSState) :
    x.state.head.mode = 0 → mach.step x = kmpsGenStepInit M eS D_c x
  /-- Execute `kmpsGenStepInit` on aligned states in `modes 1..4`. -/
  init_aligned_eq (x : StepInput KMPSState) :
    1 ≤ x.state.head.mode → x.state.head.mode ≤ 4 →
    x.state.head.inPos = x.state.head.tgtIn → x.state.head.catPos = x.state.head.tgtCat →
    mach.step x = kmpsGenStepInit M eS D_c x
  /-- Execute `kmpsGenStepLocate` on aligned states in `modes 33..35`. -/
  locate_eq (x : StepInput KMPSState) :
    33 ≤ x.state.head.mode → x.state.head.mode ≤ 35 →
    x.state.head.inPos = x.state.head.tgtIn → x.state.head.catPos = x.state.head.tgtCat →
    mach.step x = kmpsGenStepLocate x
  /-- Execute `kmpsGenStepComp` on aligned `mode 54 ∧ compT = 0`. -/
  comp54_zero_eq (x : StepInput KMPSState) :
    x.state.head.mode = 54 → x.state.comp.compT = 0 →
    x.state.head.inPos = x.state.head.tgtIn → x.state.head.catPos = x.state.head.tgtCat →
    mach.step x = kmpsGenStepComp x

/-! ### Linear-space transition certificates -/

/-- Linear-space certificate for `kmpsGenStepInit`. -/
theorem kmpsGenStepInit_inSpace {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State)) (D_c : ℕ) :
    ComputableInSpaceWithOutput (kmpsGenStepInit M eS D_c) (encStepInput eKMPSState)
      (encStepAction eKMPSState) fun x => (encStepInput eKMPSState x).length := by
  let Bs : StepInput KMPSState → ℕ := fun x => (encStepInput eKMPSState x).length
  have hst := computableInSpace_stepInput_state eKMPSState
  have hin := computableInSpace_stepInput_inSym eKMPSState
  have hcat := computableInSpace_stepInput_catSym eKMPSState
  have htp := budget_ofDigits_replicate
    (by space : ComputableInSpaceWithOutput (fun x : StepInput KMPSState =>
      (2 * x.state.params.s + 1) * x.state.params.pow3) (encStepInput eKMPSState) encNat Bs)
    k (by space [packCleanTape] : ComputableInSpaceWithOutput (fun x : StepInput KMPSState =>
      packCleanTape x.state.params.s x.state.params.s 0) (encStepInput eKMPSState) encNat Bs)
  have hcont (id cd : StepDir) {f : StepInput KMPSState → KMPSState}
      (hf : ComputableInSpaceWithOutput f (encStepInput eKMPSState) eKMPSState Bs) :
      ComputableInSpaceWithOutput (fun x => StepAction.cont (f x) id false cd)
        (encStepInput eKMPSState) (encStepAction eKMPSState) Bs :=
    computableInSpace_stepAction_cont_const eKMPSState hf id false cd
  space [kmpsGenStepInit, packW, packCleanTape]

/-- Linear-space certificate for `kmpsGenStepLocate`. -/
theorem kmpsGenStepLocate_inSpace :
    ComputableInSpaceWithOutput kmpsGenStepLocate (encStepInput eKMPSState)
      (encStepAction eKMPSState) fun x => (encStepInput eKMPSState x).length := by
  let Bs : StepInput KMPSState → ℕ := fun x => (encStepInput eKMPSState x).length
  have hst := computableInSpace_stepInput_state eKMPSState
  have hcont {f : StepInput KMPSState → KMPSState}
      (hf : ComputableInSpaceWithOutput f (encStepInput eKMPSState) eKMPSState Bs) :
      ComputableInSpaceWithOutput (fun x => StepAction.cont (f x) .stay false .stay)
        (encStepInput eKMPSState) (encStepAction eKMPSState) Bs :=
    computableInSpace_stepAction_cont_const eKMPSState hf .stay false .stay
  space [kmpsGenStepLocate]

/-- Linear-space certificate for `kmpsGenStepComp`. -/
theorem kmpsGenStepComp_inSpace :
    ComputableInSpaceWithOutput kmpsGenStepComp (encStepInput eKMPSState)
      (encStepAction eKMPSState) fun x => (encStepInput eKMPSState x).length := by
  let Bs : StepInput KMPSState → ℕ := fun x => (encStepInput eKMPSState x).length
  have hst := computableInSpace_stepInput_state eKMPSState
  have hcomp := kmpsStepComp_inSpace
  have hhalt := computableInSpace_stepAction_halt eKMPSState
    (by space : ComputableInSpaceWithOutput (fun x : StepInput KMPSState => x.state.comp.ans)
      (encStepInput eKMPSState) encBool Bs)
  have hcont {f : StepInput KMPSState → KMPSState}
      (hf : ComputableInSpaceWithOutput f (encStepInput eKMPSState) eKMPSState Bs) :
      ComputableInSpaceWithOutput (fun x => StepAction.cont (f x) .stay false .stay)
        (encStepInput eKMPSState) (encStepAction eKMPSState) Bs :=
    computableInSpace_stepAction_cont_const eKMPSState hf .stay false .stay
  space [kmpsGenStepComp]

/-! ### Startup measurement (`mode 0 → 1 → 2`), parameter loader (`mode 2 → 40`), and locate -/

/-- The initial clean configuration code fits strictly below `ptmWCard`. -/
theorem initCleanCode_lt_ptmWCard {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (w : List Bool) (s' c : ℕ) :
    initCleanCode (k := k) eS w.length s' c M.initial <
      ptmWCard k (Fintype.card State) w.length s' c := by
  rw [show initCleanCode (k := k) eS w.length s' c M.initial =
    encodeCleanCfg eS s' c (catalyticInitNTM M.toNTM w (List.replicate c false)) from
      (encodeCleanCfg_init eS M.toNTM w (List.replicate c false) s' c).symm]
  have hcat : IsBinaryCatalytic c (catalyticTape (List.replicate c false)) 0 := by
    refine ⟨by decide, Nat.cast_nonneg c, fun z => ?_⟩
    split_ifs with hz
    · simp [catalyticTape, hz.1, show z.toNat < c by omega]
    · simp only [catalyticTape]
      split_ifs with h1
      · exact List.getElem?_eq_none (by rw [List.length_replicate]; omega)
      · rfl
  exact encodeCleanCfg_lt eS (cleanInWindow_init M.toNTM w (List.replicate c false) s')
    (by simpa [catalyticInitNTM] using hcat)

private theorem bounded_with_params {st : KMPSState} {B : ℕ} (hB : st.Bounded B)
    (p : KMPSParams) (h1 : p.n ≤ B) (h2 : p.s ≤ B) (h3 : p.c ≤ B) (h4 : p.pow3 ≤ B)
    (h5 : p.wCard ≤ B) (h6 : p.b ≤ B) (h7 : p.kThr ≤ B) (h8 : p.mSteps ≤ B) (h9 : p.dPow ≤ B)
    (h10 : p.lPow ≤ B) (h11 : p.bitW ≤ B) (h12 : p.extraBase ≤ B) (h13 : p.initCode ≤ B) :
    ({ st with params := p } : KMPSState).Bounded B := by
  rcases hB with ⟨a1, a2, a3, a4, a5, _, _, _, _, _, _, _, _, _, _, _, _, _, rest⟩
  exact ⟨a1, a2, a3, a4, a5, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, rest⟩

private theorem bounded_params_le {st : KMPSState} {B : ℕ} (hB : st.Bounded B) :
    st.params.n ≤ B ∧ st.params.s ≤ B ∧ st.params.c ≤ B ∧ st.params.pow3 ≤ B ∧
    st.params.wCard ≤ B ∧ st.params.b ≤ B ∧ st.params.kThr ≤ B ∧ st.params.mSteps ≤ B ∧
    st.params.dPow ≤ B ∧ st.params.lPow ≤ B ∧ st.params.bitW ≤ B ∧ st.params.extraBase ≤ B ∧
    st.params.initCode ≤ B := by
  rcases hB with ⟨_, _, _, _, _, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, _⟩
  exact ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13⟩

private theorem reaches_genLoop_stay {mach : CatalyticStepMachine KMPSState}
    {w cat : List Bool} {B cTot inP catP : ℕ} (hin : inP < w.length + 2) (hcat : catP ≤ cTot)
    (N : ℕ) (f : ℕ → KMPSState) (stOut : KMPSState)
    (hfHead : ∀ r ≤ N, (f r).head.inPos = inP ∧ (f r).head.catPos = catP)
    (houtHead : stOut.head.inPos = inP ∧ stOut.head.catPos = catP)
    (hstep : ∀ r < N,
      mach.step ⟨f r, inputSymAt w ⟨inP, hin⟩, catalyticTape cat (catP : ℤ)⟩ =
        .cont (f (r + 1)) .stay false .stay ∧ (f r).Bounded B)
    (hexit :
      mach.step ⟨f N, inputSymAt w ⟨inP, hin⟩, catalyticTape cat (catP : ℤ)⟩ =
        .cont stOut .stay false .stay ∧ (f N).Bounded B) :
    KMPSGenReaches mach w B cTot
      (kmpsCfg w (f 0) ((hfHead 0 (Nat.zero_le N)).1 ▸ hin) cat)
      (kmpsCfg w stOut (houtHead.1 ▸ hin) cat) := by
  have hloop : ∀ r (hr : r ≤ N), KMPSGenReaches mach w B cTot
      (kmpsCfg w (f 0) ((hfHead 0 (Nat.zero_le N)).1 ▸ hin) cat)
      (kmpsCfg w (f r) ((hfHead r hr).1 ▸ hin) cat) := fun r => by
    induction r with
    | zero =>
      intro _
      exact KMPSGenReaches.refl (Nat.cast_nonneg _) (by simp [kmpsCfg, (hfHead 0 _).2, hcat])
    | succ r ih =>
      intro hr
      obtain ⟨hst, hBr⟩ := hstep r hr
      have hhd := hfHead r (by omega)
      have hhd' := hfHead (r + 1) hr
      have h1 : KMPSGenReaches mach w B cTot (kmpsCfg w (f r) (hhd.1 ▸ hin) cat)
          (kmpsCfg w (f (r + 1)) (hhd'.1 ▸ hin) cat) :=
        kmpsSingle_noflip_gen mach (by simpa [hhd.1, hhd.2] using hst) hBr (hhd.2 ▸ hcat)
          (hhd'.1.trans hhd.1.symm) (hhd'.2.trans hhd.2.symm)
      exact (ih (by omega)).trans h1
  have hN := hfHead N le_rfl
  exact (hloop N le_rfl).trans (kmpsSingle_noflip_gen mach (by simpa [hN.1, hN.2] using hexit.1)
    hexit.2 (hN.2 ▸ hcat) (houtHead.1.trans hN.1.symm) (houtHead.2.trans hN.2.symm))

/-- Phase 0a input scan (`mode 0 → 1`): from `mach.initCfg w cat`, counts `n = w.length` and
aligns the input head back to `1`, arriving at `mode = 1` with `c = 0`, `inPos = tgtIn = 1`,
`catPos = tgtCat = 0`. -/
theorem reaches_genInit_scanIn {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {D_c : ℕ} {mach : CatalyticStepMachine KMPSState} (hgen : IsKMPSGenLoopMachine M eS D_c mach)
    {w cat : List Bool} {B cTot : ℕ} (hnB : w.length + 2 ≤ B) (h64 : 64 ≤ B) :
    let st1 : KMPSState :=
      { kmpsInitState with
        head := { kmpsInitState.head with
          mode := 1, inPos := 1, tgtIn := 1, catPos := 0, tgtCat := 0 },
        params := { kmpsInitState.params with n := w.length, c := 0 } }
    KMPSGenReaches mach w B cTot (mach.initCfg w cat)
      (kmpsCfg w st1 (by dsimp only [st1]; omega) cat) ∧ st1.Bounded B := by
  intro st1
  let f0 (r : ℕ) : KMPSState :=
    { kmpsInitState with
      head := { kmpsInitState.head with inPos := r + 1 },
      params := { kmpsInitState.params with n := r } }
  have hB0 (r : ℕ) (hr : r ≤ w.length) : (f0 r).Bounded B := by
    simp only [KMPSState.Bounded, f0, kmpsInitState]
    omega
  have hreach0 : ∀ r (hr : r ≤ w.length), KMPSGenReaches mach w B cTot (mach.initCfg w cat)
      (kmpsCfg w (f0 r) (by dsimp only [f0]; omega) cat) := fun r => by
    induction r with
    | zero =>
      intro _
      have hinit : mach.initCfg w cat = kmpsCfg w (f0 0) (by dsimp only [f0]; omega) cat := by
        simp [CatalyticStepMachine.initCfg, hgen.init_eq, kmpsCfg, f0, kmpsInitState]
      rw [hinit]
      exact KMPSGenReaches.refl (by simp [kmpsCfg]) (by simp [kmpsCfg, f0, kmpsInitState])
    | succ r ih =>
      intro hr
      have hrLt : r < w.length := by omega
      have hsym : (inputSymAt w ⟨r + 1, by omega⟩).isSome = true := by
        simp [inputSymAt, hrLt]
      have hstep : mach.macroStep w (kmpsCfg w (f0 r) (by dsimp only [f0]; omega) cat) =
          kmpsCfg w (f0 (r + 1)) (by dsimp only [f0]; omega) cat := by
        have hm := hgen.init_mode0_eq
          ⟨f0 r, inputSymAt w ⟨(f0 r).head.inPos, by dsimp only [f0]; omega⟩,
            catalyticTape cat ((f0 r).head.catPos : ℤ)⟩ (by simp [f0, kmpsInitState])
        simp only [CatalyticStepMachine.macroStep, kmpsCfg]
        rw [hm]
        simp only [kmpsGenStepInit, f0, kmpsInitState, hsym, ↓reduceIte, Bool.false_eq_true,
          StepDir.toInt, Nat.cast_zero, add_zero]
        congr 1
        exact Fin.ext (by
          simp only [StepDir.toSign, MultiTapeTM.val_moveInputPos_pos]
          omega)
      exact (ih (by omega)).trans
        (KMPSGenReaches.single hstep rfl rfl (hB0 r (by omega))
          (by simp [kmpsCfg, f0, kmpsInitState]) (by simp [kmpsCfg, f0, kmpsInitState])
          (by simp [kmpsCfg, f0, kmpsInitState]) (by simp [kmpsCfg, f0, kmpsInitState]))
  let st1a : KMPSState :=
    { f0 w.length with
      head := { (f0 w.length).head with mode := 1, tgtIn := 1, tgtCat := 0 },
      params := { (f0 w.length).params with c := 0 } }
  have hdone0 : (inputSymAt w ⟨w.length + 1, by omega⟩).isSome = false := by
    simp [inputSymAt]
  have hr01 : KMPSGenReaches mach w B cTot (kmpsCfg w (f0 w.length) (by dsimp only [f0]; omega) cat)
      (kmpsCfg w st1a (by dsimp only [st1a, f0]; omega) cat) :=
    kmpsSingle_noflip_gen mach (w := w) (st := f0 w.length) (st' := st1a)
      (hin := by dsimp only [f0]; omega) (cat := cat)
      ((hgen.init_mode0_eq _ (by simp [f0, kmpsInitState])).trans
        (by simp [kmpsGenStepInit, f0, st1a, kmpsInitState, hdone0]))
      (hB0 w.length le_rfl) (by simp [f0, kmpsInitState]) rfl rfl
  have hB1a : st1a.Bounded B := by
    simp only [KMPSState.Bounded, st1a, f0, kmpsInitState]
    omega
  have hrAlign1 := reaches_align_gen hgen.toIsKMPSCoreMachine (w := w) (B := B) (cTot := cTot)
    st1a cat (by simp [st1a]) hB1a (by dsimp only [st1a, f0]; omega) (by dsimp only [st1a]; omega)
    (by simp [st1a, f0, kmpsInitState]) (by simp [st1a])
  have hst1Eq : { st1a with
      head := { st1a.head with inPos := st1a.head.tgtIn, catPos := st1a.head.tgtCat } } =
      st1 := rfl
  have hcfg1 : kmpsCfg w
      { st1a with
        head := { st1a.head with inPos := st1a.head.tgtIn, catPos := st1a.head.tgtCat } }
      (by dsimp only [st1a]; omega) cat = kmpsCfg w st1 (by dsimp only [st1]; omega) cat := rfl
  exact ⟨((hreach0 w.length le_rfl).trans hr01).trans (hcfg1 ▸ hrAlign1),
    hst1Eq ▸ hB1a.with_head_align⟩

/-- Phase 0 measurement (`mode 0 → 1 → 2`): from `mach.initCfg w cat`, measures `n = w.length` and
`cTot = cat.length`, recovering `c = cTot / D_c - 1`, and arrives aligned at `mode = 2` with
`s = 0`, `pow3 = 1`, `tour.steps = 0`, `inPos = tgtIn = 1`, `catPos = tgtCat = 0`. -/
theorem reaches_genInit_measure {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {D_c : ℕ} {mach : CatalyticStepMachine KMPSState} (hgen : IsKMPSGenLoopMachine M eS D_c mach)
    {w cat : List Bool} {c B cTot : ℕ} (hlenCat : cat.length = cTot)
    (hrec : cTot / D_c - 1 = c) (hnB : w.length + 2 ≤ B) (hcTotB : cTot ≤ B) (h64 : 64 ≤ B) :
    let st2 : KMPSState :=
      { kmpsInitState with
        head := { kmpsInitState.head with
          mode := 2, inPos := 1, tgtIn := 1, catPos := 0, tgtCat := 0 },
        params := { kmpsInitState.params with n := w.length, s := 0, c := c, pow3 := 1 },
        tour := { kmpsInitState.tour with steps := 0 } }
    KMPSGenReaches mach w B cTot (mach.initCfg w cat)
      (kmpsCfg w st2 (by dsimp only [st2]; omega) cat) ∧ st2.Bounded B := by
  intro st2
  obtain ⟨hrScanIn, _⟩ := reaches_genInit_scanIn hgen (cat := cat) (cTot := cTot) hnB h64
  let st1 : KMPSState :=
    { kmpsInitState with
      head := { kmpsInitState.head with
        mode := 1, inPos := 1, tgtIn := 1, catPos := 0, tgtCat := 0 },
      params := { kmpsInitState.params with n := w.length, c := 0 } }
  let f1 (r : ℕ) : KMPSState :=
    { st1 with
      head := { st1.head with catPos := r, tgtCat := r },
      params := { st1.params with c := r } }
  have hB1 (r : ℕ) (hr : r ≤ cTot) : (f1 r).Bounded B := by
    simp only [KMPSState.Bounded, f1, st1, kmpsInitState]
    omega
  have hreach1 : ∀ r (hr : r ≤ cTot), KMPSGenReaches mach w B cTot
      (kmpsCfg w (f1 0) (by dsimp only [f1, st1]; omega) cat)
      (kmpsCfg w (f1 r) (by dsimp only [f1, st1]; omega) cat) := fun r => by
    induction r with
    | zero => intro _; exact KMPSGenReaches.refl (by simp [kmpsCfg]) (by simp [kmpsCfg, f1])
    | succ r ih =>
      intro hr
      have hcsym : (catalyticTape cat (r : ℤ)).isSome = true := by
        rw [catalyticTape_at_nat (by omega)]
        rfl
      have hstep : mach.macroStep w (kmpsCfg w (f1 r) (by dsimp only [f1, st1]; omega) cat) =
          kmpsCfg w (f1 (r + 1)) (by dsimp only [f1, st1]; omega) cat := by
        have hm := hgen.init_aligned_eq
          ⟨f1 r, inputSymAt w ⟨(f1 r).head.inPos, by dsimp only [f1, st1]; omega⟩,
            catalyticTape cat ((f1 r).head.catPos : ℤ)⟩
          (by simp [f1, st1]) (by simp [f1, st1]) rfl rfl
        simp only [CatalyticStepMachine.macroStep, kmpsCfg]
        rw [hm]
        simp only [kmpsGenStepInit, f1, st1, show ¬ (1 = 0) by decide, hcsym, ↓reduceIte,
          Bool.false_eq_true, StepDir.toInt]
        congr 1
      exact (ih (by omega)).trans
        (KMPSGenReaches.single hstep rfl rfl (hB1 r (by omega))
          (by simp [kmpsCfg, f1]) (by simp [kmpsCfg, f1]; omega)
          (by simp [kmpsCfg, f1]; omega) (by simp [kmpsCfg, f1]; omega))
  let st2a : KMPSState := { st2 with head := { st2.head with catPos := cTot } }
  have hdone1 : (catalyticTape cat (cTot : ℤ)).isSome = false := by
    simp [catalyticTape, hlenCat]
  have hr12 : KMPSGenReaches mach w B cTot
      (kmpsCfg w (f1 cTot) (by dsimp only [f1, st1]; omega) cat)
      (kmpsCfg w st2a (by dsimp only [st2a, st2]; omega) cat) :=
    kmpsSingle_noflip_gen mach (w := w) (st := f1 cTot) (st' := st2a)
      (hin := by dsimp only [f1, st1]; omega) (cat := cat)
      ((hgen.init_aligned_eq _ (by simp [f1, st1]) (by simp [f1, st1]) rfl rfl).trans
        (by simp [kmpsGenStepInit, f1, st1, st2a, st2, kmpsInitState, hdone1, hrec]))
      (hB1 cTot le_rfl) (by simp [f1]) rfl rfl
  have hB2a : st2a.Bounded B := by
    have hcB : c ≤ B := by
      rw [← hrec]
      exact (Nat.sub_le _ _).trans ((Nat.div_le_self _ _).trans hcTotB)
    simp only [KMPSState.Bounded, st2a, st2, kmpsInitState]
    omega
  have hrAlign2 := reaches_align_gen hgen.toIsKMPSCoreMachine (w := w) (B := B) (cTot := cTot)
    st2a cat (by simp [st2a, st2]) hB2a (by dsimp only [st2a, st2]; omega)
    (by dsimp only [st2a, st2]; omega) (by simp [st2a]) (by simp [st2a, st2])
  have hst2Eq : { st2a with
      head := { st2a.head with inPos := st2a.head.tgtIn, catPos := st2a.head.tgtCat } } =
      st2 := rfl
  have hcfg2 : kmpsCfg w
      { st2a with
        head := { st2a.head with inPos := st2a.head.tgtIn, catPos := st2a.head.tgtCat } }
      (by dsimp only [st2a, st2]; omega) cat = kmpsCfg w st2 (by dsimp only [st2]; omega) cat := rfl
  exact ⟨(hrScanIn.trans (hreach1 cTot le_rfl)).trans (hr12.trans (hcfg2 ▸ hrAlign2)),
    hst2Eq ▸ hB2a.with_head_align⟩

/-- Phase 0b power-of-3 loop (`mode 2 → 3`): computes `pow3 = 3 ^ (2 * s' + 1)`, `wCard`, and
`initCode` for the current candidate window `s'`. -/
theorem reaches_genInit_pow3 {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {D_c : ℕ} {mach : CatalyticStepMachine KMPSState} (hgen : IsKMPSGenLoopMachine M eS D_c mach)
    {w cat : List Bool} {s' c B cTot : ℕ}
    (st : KMPSState) (hmode : st.head.mode = 2)
    (hi : st.head.inPos = st.head.tgtIn) (hc : st.head.catPos = st.head.tgtCat)
    (hn : st.params.n = w.length) (hs : st.params.s = s') (hcc : st.params.c = c)
    (hp3 : st.params.pow3 = 1) (hsteps0 : st.tour.steps = 0)
    (hBreg : kmpsGenRegBound k (Fintype.card State) w.length s' c ≤ B)
    (hB : st.Bounded B) (hin : st.head.inPos < w.length + 2) (hcat : st.head.catPos ≤ cTot) :
    let p := kmpsGenParams k (Fintype.card State) w.length s' c
      (initCleanCode (k := k) eS w.length s' c M.initial)
    let st3 : KMPSState :=
      { st with
        head := { st.head with mode := 3 },
        params := { st.params with
          pow3 := p.pow3, wCard := p.wCard, b := 1, kThr := 1, initCode := p.initCode },
        tour := { st.tour with steps := 2 * s' + 1 } }
    KMPSGenReaches mach w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st3 hin cat) ∧
      st3.Bounded B := by
  intro p st3
  have hcore := kmpsGenParams_coreOk M eS w s' c B hBreg
  have h64 : 64 ≤ B := hcore.sixtyfour_le_B
  have hp3B : p.pow3 ≤ B := hcore.pow3_le_B
  have h2s : 2 * s' + 1 ≤ p.pow3 :=
    (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by decide) _)).le
  have hwB : p.wCard ≤ B := by
    have := hcore.two_wCard_le_B
    dsimp only [p] at this ⊢
    omega
  have hicB : p.initCode ≤ B := (initCleanCode_lt_ptmWCard M eS w s' c).le.trans hwB
  have hBp := bounded_params_le hB
  have hBt := hB.tour_le
  let f2 (r : ℕ) : KMPSState :=
    { st with params := { st.params with pow3 := 3 ^ r }, tour := { st.tour with steps := r } }
  have hB2 (r : ℕ) (hr : r ≤ 2 * s' + 1) : (f2 r).Bounded B := by
    have hr3 : 3 ^ r ≤ B := (Nat.pow_le_pow_right (by decide) hr).trans hp3B
    have hrB : r ≤ B := hr.trans (h2s.trans hp3B)
    exact (bounded_with_params hB { st.params with pow3 := 3 ^ r } hBp.1 hBp.2.1 hBp.2.2.1 hr3
      hBp.2.2.2.2.1 hBp.2.2.2.2.2.1 hBp.2.2.2.2.2.2.1 hBp.2.2.2.2.2.2.2.1 hBp.2.2.2.2.2.2.2.2.1
      hBp.2.2.2.2.2.2.2.2.2.1 hBp.2.2.2.2.2.2.2.2.2.2.1 hBp.2.2.2.2.2.2.2.2.2.2.2.1
      hBp.2.2.2.2.2.2.2.2.2.2.2.2).with_tour hBt.1 hBt.2.1 hBt.2.2.1 hrB hBt.2.2.2.2.1
      hBt.2.2.2.2.2.1 hBt.2.2.2.2.2.2
  have hr23 := reaches_genLoop_stay (mach := mach) (w := w) (cat := cat) (B := B) (cTot := cTot)
    hin hcat (2 * s' + 1) f2 st3 (fun _ _ => ⟨rfl, rfl⟩) ⟨rfl, rfl⟩
    (fun r hr => ⟨(hgen.init_aligned_eq _ (by simp [f2, hmode]) (by simp [f2, hmode]) hi hc).trans
      (by simp [kmpsGenStepInit, f2, hmode, hs, hr, pow_succ, mul_comm 3]), hB2 r hr.le⟩)
    ⟨(hgen.init_aligned_eq _ (by simp [f2, hmode]) (by simp [f2, hmode]) hi hc).trans
      (by simp [kmpsGenStepInit, f2, st3, hmode, hn, hs, hcc, p, kmpsGenParams, pow3Window,
        cleanTapeBase, ptmWCard, initCleanCode]), hB2 (2 * s' + 1) le_rfl⟩
  have hf2_0 : f2 0 = st := by
    rcases st with ⟨hd, ⟨n0, s0, c0, p3, wc, b0, kt, ms, dp, lp, bw, ex, ic⟩, cp,
      ⟨fw, nd, dr, su, si, rt, sp, cn, gl, lr⟩, bs, q, sr, pw, rp⟩
    dsimp only [f2] at hp3 hsteps0 ⊢
    subst hp3
    subst hsteps0
    rfl
  have hB3 : st3.Bounded B :=
    (bounded_with_params (hB.with_head_mode ((by decide : 3 ≤ 64).trans h64)) st3.params
      hBp.1 hBp.2.1 hBp.2.2.1 hp3B hwB ((by decide : 1 ≤ 64).trans h64)
      ((by decide : 1 ≤ 64).trans h64) hBp.2.2.2.2.2.2.2.1 hBp.2.2.2.2.2.2.2.2.1
      hBp.2.2.2.2.2.2.2.2.2.1 hBp.2.2.2.2.2.2.2.2.2.2.1 hBp.2.2.2.2.2.2.2.2.2.2.2.1
      hicB).with_tour hBt.1 hBt.2.1 hBt.2.2.1 (h2s.trans hp3B) hBt.2.2.2.2.1 hBt.2.2.2.2.2.1
      hBt.2.2.2.2.2.2
  have hcfg0 : kmpsCfg w (f2 0) hin cat = kmpsCfg w st hin cat := by simp [kmpsCfg, hf2_0]
  exact ⟨hcfg0 ▸ hr23, hB3⟩

/-- Phase 0c threshold loop (`mode 3 → 4`): computes `b = Nat.clog 2 (wCard + 1) + 1`,
`kThr = 2 ^ (2 * b)`, `mSteps`, and `extraBase` for the current candidate window `s'`. -/
theorem reaches_genInit_kThr {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {D_c : ℕ} {mach : CatalyticStepMachine KMPSState} (hgen : IsKMPSGenLoopMachine M eS D_c mach)
    {w cat : List Bool} {s' c B cTot : ℕ}
    (st3 : KMPSState) (hmode : st3.head.mode = 3)
    (hi : st3.head.inPos = st3.head.tgtIn) (hc : st3.head.catPos = st3.head.tgtCat)
    (hcc : st3.params.c = c)
    (hw : st3.params.wCard = ptmWCard k (Fintype.card State) w.length s' c)
    (hb1 : st3.params.b = 1) (hkt1 : st3.params.kThr = 1)
    (hBreg : kmpsGenRegBound k (Fintype.card State) w.length s' c ≤ B)
    (hB3_0 : st3.Bounded B) (hin : st3.head.inPos < w.length + 2)
    (hcat : st3.head.catPos ≤ cTot) :
    let p := kmpsGenParams k (Fintype.card State) w.length s' c
      (initCleanCode (k := k) eS w.length s' c M.initial)
    let st4 : KMPSState :=
      { st3 with
        head := { st3.head with mode := 4 },
        params := { st3.params with
          b := p.b, kThr := p.kThr, mSteps := p.mSteps,
          extraBase := p.extraBase, dPow := 0, lPow := 1 } }
    KMPSGenReaches mach w B cTot (kmpsCfg w st3 hin cat) (kmpsCfg w st4 hin cat) ∧
      st4.Bounded B := by
  intro p st4
  have hcore := kmpsGenParams_coreOk M eS w s' c B hBreg
  have h64 : 64 ≤ B := hcore.sixtyfour_le_B
  have hexB : p.extraBase ≤ B := by
    dsimp only [kmpsGenRegBound, kmpsGenParams] at hBreg
    dsimp only [p, kmpsGenParams]
    omega
  have hkThrB : p.kThr ≤ B := by
    have := hcore.two_kThr_le_B
    dsimp only [p] at this ⊢
    omega
  have hbB : p.b ≤ B := ((Nat.lt_two_pow_self (n := p.b)).le.trans hcore.two_pow_b_le).trans hkThrB
  have hmsB : p.mSteps ≤ B :=
    ((Nat.le_mul_of_pos_right _ hcore.b_pos).trans (Nat.le_add_left _ _)).trans hexB
  have hBp3 := bounded_params_le hB3_0
  set clogW := Nat.clog 2 (p.wCard + 1)
  let f3 (r : ℕ) : KMPSState :=
    { st3 with params := { st3.params with b := r + 1, kThr := 2 ^ r } }
  have hB3 (r : ℕ) (hr : r ≤ clogW) : (f3 r).Bounded B := by
    have hr1 : r + 1 ≤ B := (Nat.add_le_add_right hr 1).trans hbB
    have h2r : 2 ^ r ≤ B :=
      ((Nat.pow_le_pow_right (by decide) (hr.trans (Nat.le_succ _))).trans hcore.two_pow_b_le).trans
        hkThrB
    exact bounded_with_params hB3_0 (f3 r).params hBp3.1 hBp3.2.1 hBp3.2.2.1 hBp3.2.2.2.1
      hBp3.2.2.2.2.1 hr1 h2r hBp3.2.2.2.2.2.2.2.1 hBp3.2.2.2.2.2.2.2.2.1 hBp3.2.2.2.2.2.2.2.2.2.1
      hBp3.2.2.2.2.2.2.2.2.2.2.1 hBp3.2.2.2.2.2.2.2.2.2.2.2.1 hBp3.2.2.2.2.2.2.2.2.2.2.2.2
  have hr34 := reaches_genLoop_stay (mach := mach) (w := w) (cat := cat) (B := B) (cTot := cTot)
    hin hcat clogW f3 st4 (fun _ _ => ⟨rfl, rfl⟩) ⟨rfl, rfl⟩
    (fun r hr => by
      have hlt : 2 ^ r < st3.params.wCard + 1 := by
        rw [hw]
        by_contra hge
        have hle := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (not_lt.mp hge)
        dsimp only [clogW, p, kmpsGenParams] at hr
        omega
      exact ⟨(hgen.init_aligned_eq _ (by simp [f3, hmode]) (by simp [f3, hmode]) hi hc).trans
        (by simp [kmpsGenStepInit, f3, hmode, hlt, pow_succ, mul_comm 2]),
        hB3 r hr.le⟩)
    ⟨(hgen.init_aligned_eq _ (by simp [f3, hmode]) (by simp [f3, hmode]) hi hc).trans (by
      have hge : ¬ 2 ^ clogW < st3.params.wCard + 1 := by
        rw [hw]
        exact not_lt.mpr (Nat.le_pow_clog (by decide) _)
      have hkt : (2 * 2 ^ clogW) * (2 * 2 ^ clogW) = p.kThr := by
        have h1 : 2 * 2 ^ clogW = 2 ^ p.b := by
          change 2 * 2 ^ clogW = 2 ^ (clogW + 1)
          rw [pow_succ, mul_comm]
        rw [h1, ← sq, ← pow_mul, mul_comm p.b 2]
        rfl
      have hbEq : clogW + 1 = p.b := rfl
      simp only [kmpsGenStepInit, f3, st4, hmode, show ¬(3 = 0) by decide,
        show ¬(3 = 1) by decide, show ¬(3 = 2) by decide, hge, ↓reduceIte, hkt, hbEq, hcc]
      rfl), hB3 clogW le_rfl⟩
  have hf3_0 : f3 0 = st3 := by
    rcases st3 with ⟨hd, ⟨n0, s0, c0, p3, wc, b0, kt, ms, dp, lp, bw, ex, ic⟩,
      cp, tr, bs, q, sr, pw, rp⟩
    dsimp only [f3] at hb1 hkt1 ⊢
    subst hb1
    subst hkt1
    rfl
  have hcfg0 : kmpsCfg w (f3 0) hin cat = kmpsCfg w st3 hin cat := by simp [kmpsCfg, hf3_0]
  have hB4 : st4.Bounded B :=
    bounded_with_params (hB3_0.with_head_mode ((by decide : 4 ≤ 64).trans h64)) st4.params
      hBp3.1 hBp3.2.1 hBp3.2.2.1 hBp3.2.2.2.1 hBp3.2.2.2.2.1 hbB hkThrB hmsB (Nat.zero_le _)
      ((by decide : 1 ≤ 64).trans h64) hBp3.2.2.2.2.2.2.2.2.2.2.1 hexB hBp3.2.2.2.2.2.2.2.2.2.2.2.2
  exact ⟨hcfg0 ▸ hr34, hB4⟩

/-- General parameter loader (`mode 2 → 3 → 4 → 40`): from any aligned `mode = 2` state with
`n = w.length`, `c = c`, `s = s'`, `pow3 = 1`, `tour.steps = 0`, computes `kmpsGenParams` for `s'`
and arrives at `mode = 40` with `compT = 0`, `actOff = 0`, `inBrute = false`. -/
theorem reaches_genInit_params {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {D_c : ℕ} {mach : CatalyticStepMachine KMPSState} (hgen : IsKMPSGenLoopMachine M eS D_c mach)
    {w cat : List Bool} {s' c B cTot : ℕ}
    (st : KMPSState) (hmode : st.head.mode = 2)
    (hi : st.head.inPos = st.head.tgtIn) (hc : st.head.catPos = st.head.tgtCat)
    (hn : st.params.n = w.length) (hs : st.params.s = s') (hcc : st.params.c = c)
    (hp3 : st.params.pow3 = 1) (hsteps0 : st.tour.steps = 0)
    (hBreg : kmpsGenRegBound k (Fintype.card State) w.length s' c ≤ B)
    (hB : st.Bounded B) (hin : st.head.inPos < w.length + 2) (hcat : st.head.catPos ≤ cTot) :
    let p := kmpsGenParams k (Fintype.card State) w.length s' c
      (initCleanCode (k := k) eS w.length s' c M.initial)
    let st40 : KMPSState :=
      { st with
        head := { st.head with mode := 40 },
        params := p,
        comp := { st.comp with compT := 0, actOff := 0, inBrute := false },
        tour := { st.tour with steps := 2 * s' + 1 } }
    KMPSGenReaches mach w B cTot (kmpsCfg w st hin cat) (kmpsCfg w st40 hin cat) ∧
      st40.Bounded B := by
  intro p st40
  have hcore := kmpsGenParams_coreOk M eS w s' c B hBreg
  have h64 : 64 ≤ B := hcore.sixtyfour_le_B
  have hlPowB : p.lPow ≤ B := by
    dsimp only [kmpsGenRegBound, kmpsGenParams] at hBreg
    dsimp only [p, kmpsGenParams]
    omega
  have hdpB : p.dPow ≤ B := (Nat.lt_two_pow_self (n := p.dPow)).le.trans hlPowB
  obtain ⟨hr23, hB3_0⟩ := reaches_genInit_pow3 hgen (cat := cat) (cTot := cTot) st hmode hi hc hn
    hs hcc hp3 hsteps0 hBreg hB hin hcat
  let st3 : KMPSState :=
    { st with
      head := { st.head with mode := 3 },
      params := { st.params with
        pow3 := p.pow3, wCard := p.wCard, b := 1, kThr := 1, initCode := p.initCode },
      tour := { st.tour with steps := 2 * s' + 1 } }
  obtain ⟨hr34, hB4_0⟩ := reaches_genInit_kThr hgen (cat := cat) (cTot := cTot) st3 rfl hi hc hcc
    rfl rfl rfl hBreg hB3_0 hin hcat
  let st4 : KMPSState :=
    { st3 with
      head := { st3.head with mode := 4 },
      params := { st3.params with
        b := p.b, kThr := p.kThr, mSteps := p.mSteps,
        extraBase := p.extraBase, dPow := 0, lPow := 1 } }
  have hBp4 := bounded_params_le hB4_0
  have hBc := hB4_0.comp_le
  let f4 (r : ℕ) : KMPSState :=
    { st4 with params := { st4.params with dPow := r, lPow := 2 ^ r } }
  have hB4 (r : ℕ) (hr : r ≤ p.dPow) : (f4 r).Bounded B :=
    bounded_with_params hB4_0 (f4 r).params
      hBp4.1 hBp4.2.1 hBp4.2.2.1 hBp4.2.2.2.1 hBp4.2.2.2.2.1 hBp4.2.2.2.2.2.1 hBp4.2.2.2.2.2.2.1
      hBp4.2.2.2.2.2.2.2.1 (hr.trans hdpB) ((Nat.pow_le_pow_right (by decide) hr).trans hlPowB)
      hBp4.2.2.2.2.2.2.2.2.2.2.1 hBp4.2.2.2.2.2.2.2.2.2.2.2.1 hBp4.2.2.2.2.2.2.2.2.2.2.2.2
  have hst40_eq : { st4 with
      head := { st4.head with mode := 40 },
      params := { st4.params with dPow := p.dPow, lPow := 2 ^ p.dPow, bitW := 0 },
      comp := { st4.comp with compT := 0, actOff := 0, inBrute := false } } = st40 := by
    rcases st with ⟨hd, ⟨n0, s0, c0, p3, wc, b0, kt, ms, dp, lp, bw, ex, ic⟩,
      cp, tr, bs, q, sr, pw, rp⟩
    dsimp only [st4, st3, st40, p, kmpsGenParams] at hn hs hcc ⊢
    subst hn
    subst hs
    subst hcc
    rfl
  have hr440 := reaches_genLoop_stay (mach := mach) (w := w) (cat := cat) (B := B) (cTot := cTot)
    hin hcat p.dPow f4 st40 (fun _ _ => ⟨rfl, rfl⟩) ⟨rfl, rfl⟩
    (fun r hr => by
      have hlt : 2 ^ r < p.kThr + 1 := by
        by_contra hge
        have hle := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (not_lt.mp hge)
        dsimp only [p, kmpsGenParams] at hr hle
        omega
      exact ⟨(hgen.init_aligned_eq _ (by simp [f4, st4]) (by simp [f4, st4]) hi hc).trans
        (by simp [kmpsGenStepInit, f4, st4, hlt, pow_succ, mul_comm 2]), hB4 r hr.le⟩)
    ⟨(hgen.init_aligned_eq _ (by simp [f4, st4]) (by simp [f4, st4]) hi hc).trans (by
      have hge : ¬ 2 ^ p.dPow < p.kThr + 1 := not_lt.mpr (Nat.le_pow_clog (by decide) _)
      simp only [kmpsGenStepInit, f4, st4, hge, ↓reduceIte]
      exact congrArg (fun s => StepAction.cont s .stay false .stay) hst40_eq), hB4 p.dPow le_rfl⟩
  have hB40 : st40.Bounded B := by
    rw [← hst40_eq]
    exact (bounded_with_params (hB4_0.with_head_mode ((by decide : 40 ≤ 64).trans h64))
      { st4.params with dPow := p.dPow, lPow := 2 ^ p.dPow, bitW := 0 }
      hBp4.1 hBp4.2.1 hBp4.2.2.1 hBp4.2.2.2.1 hBp4.2.2.2.2.1 hBp4.2.2.2.2.2.1 hBp4.2.2.2.2.2.2.1
      hBp4.2.2.2.2.2.2.2.1 hdpB hlPowB (Nat.zero_le _) hBp4.2.2.2.2.2.2.2.2.2.2.2.1
      hBp4.2.2.2.2.2.2.2.2.2.2.2.2).with_comp (Nat.zero_le _) (Nat.zero_le _) hBc.2.2
  exact ⟨(hr23.trans hr34).trans hr440, hB40⟩

/-- Phase 1 of initial-configuration location (`modes 33 → 13 → 34`): starts at `v0` (encoded
initial configuration on `τAct = List.ofFn σ`) and runs backward unwinding for up to `2 * kThr`
steps, landing at `mode = 34` with exact Euler-tour endpoint `x1 = F'.tourPrev^[sp] (v0, true)`. -/
theorem reaches_genLocateUnwind {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {D_c : ℕ} {mach : CatalyticStepMachine KMPSState} (hgen : IsKMPSGenLoopMachine M eS D_c mach)
    {w cat : List Bool} {s s' c T B cTot : ℕ}
    (st33 : KMPSState) (hlenCat : cat.length = cTot)
    (hp : KMPSCoreParamsOk M eS w s' c st33.params B) (hmode : st33.head.mode = 33)
    (hoffB : st33.comp.actOff + c ≤ B) (hoffC : st33.comp.actOff + c ≤ cTot)
    (hval : CatalyticPTMValid M w (List.ofFn (catSlice cat st33.comp.actOff c)) s c T)
    (hB : st33.Bounded B) (hin : st33.head.inPos < w.length + 2)
    (hi : st33.head.inPos = st33.head.tgtIn) (hcat : st33.head.catPos ≤ cTot)
    (hc : st33.head.catPos = st33.head.tgtCat) :
    let F' := ptmForest M eS w s' c
    let σ := catSlice cat st33.comp.actOff c
    let τAct := List.ofFn σ
    let v0 := encodeVertex eS (catalyticInitNTM M.toNTM w τAct)
      (cleanInWindow_init M.toNTM w τAct s') (hval.1 []).2
    ∃ (sp cnt1 : ℕ) (cat1 : List Bool) (in1 cat1Pos scanI1 ret1 : ℕ) (fwd1 scanU1 : Bool)
      (hin1 : in1 < w.length + 2),
      let x1 := F'.tourPrev^[sp] (v0, true)
      sp ≤ 2 * st33.params.kThr ∧ cat1.length = cTot ∧ cat1Pos ≤ cTot ∧
      catSlice cat1 st33.comp.actOff c = LocalCatForest.tourTape x1 ∧
      (∀ j < cTot, (j < st33.comp.actOff ∨ st33.comp.actOff + c ≤ j) →
        cat1.getD j false = cat.getD j false) ∧
      (if (LocalCatForest.tourCode x1).isNone && x1.2 then some cnt1 else none) =
        boundedRankAux F' (2 * st33.params.kThr) (v0, true) 0 ∧
      let st34 : KMPSState :=
        { st33 with
          head := { st33.head with
            mode := 34, inPos := in1, tgtIn := in1, catPos := cat1Pos, tgtCat := cat1Pos },
          tour := { st33.tour with
            fwd := fwd1, node := valOf (LocalCatForest.tourCode x1), dir := x1.2,
            scanUp := scanU1, scanIdx := scanI1, ret := ret1, steps := sp, cnt := cnt1,
            goal := 2 * st33.params.kThr, loopRet := 34 } }
      KMPSGenReaches mach w B cTot (kmpsCfg w st33 hin cat) (kmpsCfg w st34 hin1 cat1) ∧
        st34.Bounded B := by
  intro F' σ τAct v0
  have h64 := hp.sixtyfour_le_B
  let W := ptmWCard k (Fintype.card State) w.length s' c
  let st13 : KMPSState :=
    { st33 with
      head := { st33.head with mode := 13 },
      tour := { st33.tour with
        fwd := false, node := st33.params.initCode + 1, dir := true,
        steps := 0, cnt := 0, goal := 2 * st33.params.kThr, loopRet := 34 } }
  have hr33 := kmpsSingle_noflip_gen mach (w := w) (st := st33) (st' := st13) (hin := hin)
    (cat := cat) ((hgen.locate_eq _ (by dsimp only; omega) (by dsimp only; omega) hi hc).trans
      (by simp [kmpsGenStepLocate, hmode, st13])) hB hcat rfl rfl
  have hinit_lt : st33.params.initCode < W := by
    rw [hp.initCode_eq]
    exact initCleanCode_lt_ptmWCard M eS w s' c
  have hnode13 : st13.tour.node ≤ st13.params.wCard := by
    dsimp only [st13]
    rw [hp.wCard_eq]
    omega
  obtain ⟨_, htsi, htr, _, _, _, _⟩ := hB.tour_le
  have hB13 : st13.Bounded B :=
    (hB.with_head_mode ((by decide : 13 ≤ 64).trans h64)).with_tour
      (by have := hp.two_wCard_le_B; rw [hp.wCard_eq] at this; omega)
      htsi htr (Nat.zero_le _) (Nat.zero_le _) hp.two_kThr_le_B ((by decide : 34 ≤ 64).trans h64)
  obtain ⟨sp, cnt1, cat1, in1, cat1Pos, scanI1, ret1, fwd1, scanU1, hin1, hsp_le, hlen1, hcat1,
    hslice1, hout1, hbr1, hreach13, hB1⟩ :=
    reaches_unwindBounded_gen hgen.toIsKMPSCoreMachine st13 cat hlenCat hp rfl hnode13
      (Nat.zero_le _) (by simpa only [st13, Nat.zero_add, Nat.sub_zero] using hp.two_kThr_le_B)
      hoffB hoffC hB13 hin (hi ▸ hin) hcat (hc ▸ hcat)
  have hv0_eq : (nodeOf W st13.tour.node (le_of_le_of_eq hnode13 hp.wCard_eq), σ) = v0 := by
    refine Prod.ext ?_ ?_
    · simp only [st13, nodeOf, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel, v0, encodeVertex,
        encodeCleanCfg_init, hp.initCode_eq]
      rfl
    · simp only [v0, encodeVertex, catalyticInitNTM, ↓reduceIte, τAct,
        encodeCatTape_catalyticTape_ofFn]
  let st34Raw : KMPSState :=
    { st13 with
      head := { st13.head with
        mode := 34, inPos := in1, tgtIn := in1, catPos := cat1Pos, tgtCat := cat1Pos },
      tour := { st13.tour with
        fwd := fwd1,
        node := valOf (LocalCatForest.tourCode
          (F'.tourPrev^[sp] ((nodeOf W st13.tour.node (le_of_le_of_eq hnode13 hp.wCard_eq), σ),
            true))),
        dir := (F'.tourPrev^[sp] ((nodeOf W st13.tour.node (le_of_le_of_eq hnode13 hp.wCard_eq),
            σ), true)).2,
        scanUp := scanU1, scanIdx := scanI1, ret := ret1, steps := 0 + sp, cnt := cnt1 } }
  let st34Out : KMPSState :=
    { st33 with
      head := { st33.head with
        mode := 34, inPos := in1, tgtIn := in1, catPos := cat1Pos, tgtCat := cat1Pos },
      tour := { st33.tour with
        fwd := fwd1, node := valOf (LocalCatForest.tourCode (F'.tourPrev^[sp] (v0, true))),
        dir := (F'.tourPrev^[sp] (v0, true)).2, scanUp := scanU1, scanIdx := scanI1,
        ret := ret1, steps := sp, cnt := cnt1, goal := 2 * st33.params.kThr, loopRet := 34 } }
  have h13_st : st34Raw = st34Out := by
    dsimp only [st34Raw, st34Out]
    rw [hv0_eq]
    simp [st13]
  refine ⟨sp, cnt1, cat1, in1, cat1Pos, scanI1, ret1, fwd1, scanU1, hin1,
    by simpa only [st13, Nat.sub_zero] using hsp_le, hlen1, hcat1,
    by rw [← hv0_eq]; exact hslice1, hout1,
    by rw [← hv0_eq]; simpa only [st13, Nat.sub_zero] using hbr1, ?_,
    by change st34Out.Bounded B; rw [← h13_st]; exact hB1⟩
  have hcfg34 : kmpsCfg w st34Raw hin1 cat1 = kmpsCfg w st34Out hin1 cat1 := by
    simp only [kmpsCfg, h13_st]
  exact hr33.trans (hcfg34 ▸ hreach13)

/-- Phase 2b of initial-configuration location (`modes 34 → 9 → 35 → 51`): when backward unwinding
from `v0` did not reach root `(0, true)`, walks forward `sp` steps to restore `cat` bit-for-bit
and transitions to `mode = 51` with `stream.tBit = false`. -/
theorem reaches_genLocateEscape {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {D_c : ℕ} {mach : CatalyticStepMachine KMPSState} (hgen : IsKMPSGenLoopMachine M eS D_c mach)
    {w cat cat1 : List Bool} {s s' c T B cTot sp cnt1 in1 cat1Pos scanI1 ret1 : ℕ}
    {fwd1 scanU1 : Bool} (st33 : KMPSState) (hlenCat : cat.length = cTot)
    (hlen1 : cat1.length = cTot) (hp : KMPSCoreParamsOk M eS w s' c st33.params B)
    (hoffB : st33.comp.actOff + c ≤ B) (hoffC : st33.comp.actOff + c ≤ cTot)
    (hval : CatalyticPTMValid M w (List.ofFn (catSlice cat st33.comp.actOff c)) s c T)
    (hin1 : in1 < w.length + 2) (hcat1 : cat1Pos ≤ cTot)
    (hslice1 : catSlice cat1 st33.comp.actOff c = LocalCatForest.tourTape
      ((ptmForest M eS w s' c).tourPrev^[sp]
        (encodeVertex eS (catalyticInitNTM M.toNTM w (List.ofFn (catSlice cat st33.comp.actOff c)))
          (cleanInWindow_init M.toNTM w (List.ofFn (catSlice cat st33.comp.actOff c)) s')
          (hval.1 []).2, true)))
    (hout1 : ∀ j < cTot, (j < st33.comp.actOff ∨ st33.comp.actOff + c ≤ j) →
      cat1.getD j false = cat.getD j false)
    (hrt : ¬ (valOf (LocalCatForest.tourCode ((ptmForest M eS w s' c).tourPrev^[sp]
        (encodeVertex eS (catalyticInitNTM M.toNTM w (List.ofFn (catSlice cat st33.comp.actOff c)))
          (cleanInWindow_init M.toNTM w (List.ofFn (catSlice cat st33.comp.actOff c)) s')
          (hval.1 []).2, true))) = 0 ∧
      ((ptmForest M eS w s' c).tourPrev^[sp]
        (encodeVertex eS (catalyticInitNTM M.toNTM w (List.ofFn (catSlice cat st33.comp.actOff c)))
          (cleanInWindow_init M.toNTM w (List.ofFn (catSlice cat st33.comp.actOff c)) s')
          (hval.1 []).2, true)).2 = true))
    (hB34 : ({ st33 with
      head := { st33.head with
        mode := 34, inPos := in1, tgtIn := in1, catPos := cat1Pos, tgtCat := cat1Pos },
      tour := { st33.tour with
        fwd := fwd1,
        node := valOf (LocalCatForest.tourCode ((ptmForest M eS w s' c).tourPrev^[sp]
          (encodeVertex eS
            (catalyticInitNTM M.toNTM w (List.ofFn (catSlice cat st33.comp.actOff c)))
            (cleanInWindow_init M.toNTM w (List.ofFn (catSlice cat st33.comp.actOff c)) s')
            (hval.1 []).2, true))),
        dir := ((ptmForest M eS w s' c).tourPrev^[sp]
          (encodeVertex eS
            (catalyticInitNTM M.toNTM w (List.ofFn (catSlice cat st33.comp.actOff c)))
            (cleanInWindow_init M.toNTM w (List.ofFn (catSlice cat st33.comp.actOff c)) s')
            (hval.1 []).2, true)).2,
        scanUp := scanU1, scanIdx := scanI1, ret := ret1, steps := sp, cnt := cnt1,
        goal := 2 * st33.params.kThr, loopRet := 34 } } : KMPSState).Bounded B) :
    let F' := ptmForest M eS w s' c
    let v0 := encodeVertex eS
      (catalyticInitNTM M.toNTM w (List.ofFn (catSlice cat st33.comp.actOff c)))
      (cleanInWindow_init M.toNTM w (List.ofFn (catSlice cat st33.comp.actOff c)) s') (hval.1 []).2
    let x1 := F'.tourPrev^[sp] (v0, true)
    let st34 : KMPSState :=
      { st33 with
        head := { st33.head with
          mode := 34, inPos := in1, tgtIn := in1, catPos := cat1Pos, tgtCat := cat1Pos },
        tour := { st33.tour with
          fwd := fwd1, node := valOf (LocalCatForest.tourCode x1), dir := x1.2,
          scanUp := scanU1, scanIdx := scanI1, ret := ret1, steps := sp, cnt := cnt1,
          goal := 2 * st33.params.kThr, loopRet := 34 } }
    ∃ (inP' catP' : ℕ) (tr' : KMPSTour) (hin' : inP' < w.length + 2),
      catP' ≤ cTot ∧
      let st51 : KMPSState :=
        { st33 with
          head := { st33.head with
            mode := 51, inPos := inP', tgtIn := inP', catPos := catP', tgtCat := catP' },
          comp := { st33.comp with ans := false }, tour := tr',
          stream := { st33.stream with tBit := false } }
      KMPSGenReaches mach w B cTot (kmpsCfg w st34 hin1 cat1) (kmpsCfg w st51 hin' cat) ∧
        st51.Bounded B := by
  intro F' v0 x1 st34
  have h64 := hp.sixtyfour_le_B
  let W := ptmWCard k (Fintype.card State) w.length s' c
  let st9 : KMPSState :=
    { st34 with
      head := { st34.head with mode := 9 },
      tour := { st34.tour with fwd := true, goal := sp, steps := 0, loopRet := 35 } }
  have hr34 := kmpsSingle_noflip_gen mach (w := w) (st := st34) (st' := st9) (hin := hin1)
    (cat := cat1) ((hgen.locate_eq _ (by simp [st34]) (by simp [st34]) rfl rfl).trans (by
      have hcond : (decide (valOf (LocalCatForest.tourCode x1) = 0) && x1.2) = false :=
        Bool.eq_false_iff.mpr fun h => by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          exact hrt h
      simp [kmpsGenStepLocate, st34, st9, hcond])) hB34 hcat1 rfl rfl
  obtain ⟨htn, htsi1, htr1, hspB, htc1, _, _⟩ := hB34.tour_le
  have hB9 : st9.Bounded B :=
    (hB34.with_head_mode ((by decide : 9 ≤ 64).trans h64)).with_tour htn htsi1 htr1
      (Nat.zero_le _) htc1 hspB ((by decide : 35 ≤ 64).trans h64)
  have hnode9 : st9.tour.node ≤ st9.params.wCard :=
    hp.wCard_eq.symm ▸ valOf_le (LocalCatForest.tourCode x1)
  obtain ⟨cat2, in2, cat2Pos, scanI2, ret2, scanU2, hin2, hlen2, hcat2, hslice2, hout2,
    hreach9, hB2⟩ :=
    reaches_tourWalkN_gen hgen.toIsKMPSCoreMachine st9 cat1 hlen1 hp rfl hnode9 (Nat.zero_le _)
      hoffB hoffC hB9 hin1 hin1 hcat1 hcat1
  have hst9x : ((nodeOf W st34.tour.node (le_of_le_of_eq hnode9 hp.wCard_eq),
      catSlice cat1 st34.comp.actOff c), st34.tour.dir) = x1 :=
    Prod.ext (Prod.ext (by simp only [st34, LocalCatForest.tourCode, nodeOf_valOf]) hslice1) rfl
  have hcat2_eq : cat2 = cat := list_eq_of_slice_and_outside hlenCat hlen2
    (by
      dsimp only [st9] at hslice2
      simp only [Nat.sub_zero, ↓reduceIte] at hslice2
      rw [hst9x, F'.tourNext_iterate_tourPrev] at hslice2
      simpa only [LocalCatForest.tourTape, v0, encodeVertex, catalyticInitNTM, ↓reduceIte,
        encodeCatTape_catalyticTape_ofFn] using hslice2)
    (fun j hj hout => (hout2 j hj hout).trans (hout1 j hj hout))
  let st35 : KMPSState :=
    { st9 with
      head := { st9.head with
        mode := 35, inPos := in2, tgtIn := in2, catPos := cat2Pos, tgtCat := cat2Pos },
      tour := { st9.tour with
        node := valOf (LocalCatForest.tourCode (F'.tourNext^[sp] x1)),
        dir := (F'.tourNext^[sp] x1).2, scanUp := scanU2, scanIdx := scanI2,
        ret := ret2, steps := sp } }
  let st51 : KMPSState :=
    { st35 with
      head := { st35.head with mode := 51 },
      comp := { st35.comp with ans := false },
      stream := { st35.stream with tBit := false } }
  let st35Raw : KMPSState :=
    { st9 with
      head := { st9.head with
        mode := 35, inPos := in2, tgtIn := in2, catPos := cat2Pos, tgtCat := cat2Pos },
      tour := { st9.tour with
        node := valOf (LocalCatForest.tourCode
          (F'.tourNext^[sp] ((nodeOf W st34.tour.node (le_of_le_of_eq hnode9 hp.wCard_eq),
            catSlice cat1 st34.comp.actOff c), st34.tour.dir))),
        dir := (F'.tourNext^[sp] ((nodeOf W st34.tour.node (le_of_le_of_eq hnode9 hp.wCard_eq),
            catSlice cat1 st34.comp.actOff c), st34.tour.dir)).2,
        scanUp := scanU2, scanIdx := scanI2, ret := ret2, steps := sp } }
  have hst35_eq : st35Raw = st35 := by
    dsimp only [st35Raw]
    rw [hst9x]
  have hB35 : st35.Bounded B := by
    rw [← hst35_eq]
    simpa only [st9, Nat.sub_zero, ↓reduceIte] using hB2
  have hr35 := kmpsSingle_noflip_gen mach (w := w) (st := st35) (st' := st51) (hin := hin2)
    (cat := cat2) ((hgen.locate_eq _ (by simp [st35]) (by simp [st35]) rfl rfl).trans (by
      simp [kmpsGenStepLocate, st35, st51])) hB35 hcat2 rfl rfl
  have hcfg35 : kmpsCfg w st35Raw hin2 cat2 = kmpsCfg w st35 hin2 cat2 := by
    simp only [kmpsCfg, hst35_eq]
  have hr9' : KMPSGenReaches mach w B cTot (kmpsCfg w st9 hin1 cat1) (kmpsCfg w st35 hin2 cat2) :=
    hcfg35 ▸ (by simpa only [st9, Nat.sub_zero, ↓reduceIte] using hreach9)
  have hcfg51 : kmpsCfg w st51 hin2 cat2 = kmpsCfg w st51 hin2 cat := by
    simp only [kmpsCfg, hcat2_eq]
  exact ⟨in2, cat2Pos, st35.tour, hin2, hcat2,
    hcfg51 ▸ (hr34.trans hr9').trans hr35,
    hB35.with_head_mode ((by decide : 51 ≤ 64).trans h64)⟩

/-- **Reversible initial-configuration location (`modes 33..35`)**: on any small tree
`|(ptmForest ... s' c).treeFinset σ| < K` under `CatalyticPTMValid M w (List.ofFn σ) s c T`:
- Either backward unwinding reaches root `((none, σ), true)` and transitions to `mode 36` with
  `cat` intact, `stream.iStart = iStart < K`, `stream.tBit = true`, and exact pre-order rank
  witness `(tStart, htStart, heqStart, hcntStart)`.
- Or backward unwinding fails to reach a root (impossible when `s' = s`), walks forward to restore
  `cat` bit-for-bit, and transitions to `mode 51` with `stream.tBit = false`. -/
theorem reaches_genLocateInit {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {D_c : ℕ} {mach : CatalyticStepMachine KMPSState} (hgen : IsKMPSGenLoopMachine M eS D_c mach)
    {w cat : List Bool} {s s' c T B cTot : ℕ}
    (st33 : KMPSState) (hlenCat : cat.length = cTot)
    (hp : KMPSCoreParamsOk M eS w s' c st33.params B) (hmode : st33.head.mode = 33)
    (hoffB : st33.comp.actOff + c ≤ B) (hoffC : st33.comp.actOff + c ≤ cTot)
    (hsmall : ((ptmForest M eS w s' c).treeFinset (catSlice cat st33.comp.actOff c)).card <
      st33.params.kThr)
    (hval : CatalyticPTMValid M w (List.ofFn (catSlice cat st33.comp.actOff c)) s c T)
    (hB : st33.Bounded B) (hin : st33.head.inPos < w.length + 2)
    (hi : st33.head.inPos = st33.head.tgtIn) (hcat : st33.head.catPos ≤ cTot)
    (hc : st33.head.catPos = st33.head.tgtCat) :
    let F' := ptmForest M eS w s' c
    let σ := catSlice cat st33.comp.actOff c
    let τAct := List.ofFn σ
    (∃ (iStart : Fin st33.params.kThr) (tStart : ℕ) (inP' catP' : ℕ) (tr' : KMPSTour)
        (hin' : inP' < w.length + 2),
      catP' ≤ cTot ∧ tStart < 2 * (F'.treeFinset σ).card ∧
      F'.tourNext^[tStart] ((none, σ), true) =
        (encodeVertex eS (catalyticInitNTM M.toNTM w τAct) (cleanInWindow_init M.toNTM w τAct s')
          (hval.1 []).2, true) ∧
      F'.enterCount ((none, σ), true) tStart = iStart.val ∧
      let st36 : KMPSState :=
        { st33 with
          head := { st33.head with
            mode := 36, inPos := inP', tgtIn := inP', catPos := catP', tgtCat := catP' },
          tour := tr', stream := { st33.stream with iStart := iStart.val, tBit := true } }
      KMPSGenReaches mach w B cTot (kmpsCfg w st33 hin cat) (kmpsCfg w st36 hin' cat) ∧
        st36.Bounded B) ∨
    (s' ≠ s ∧
      ∃ (inP' catP' : ℕ) (tr' : KMPSTour) (hin' : inP' < w.length + 2),
        catP' ≤ cTot ∧
        let st51 : KMPSState :=
          { st33 with
            head := { st33.head with
              mode := 51, inPos := inP', tgtIn := inP', catPos := catP', tgtCat := catP' },
            comp := { st33.comp with ans := false }, tour := tr',
            stream := { st33.stream with tBit := false } }
        KMPSGenReaches mach w B cTot (kmpsCfg w st33 hin cat) (kmpsCfg w st51 hin' cat) ∧
          st51.Bounded B) := by
  intro F' σ τAct
  have h64 := hp.sixtyfour_le_B
  let W := ptmWCard k (Fintype.card State) w.length s' c
  let v0 : LocalCatForest.Vertex W c :=
    encodeVertex eS (catalyticInitNTM M.toNTM w τAct) (cleanInWindow_init M.toNTM w τAct s')
      (hval.1 []).2
  obtain ⟨sp, cnt1, cat1, in1, cat1Pos, scanI1, ret1, fwd1, scanU1, hin1, _, hlen1, hcat1,
    hslice1, hout1, hbr1, hrUnw, hB34⟩ :=
    reaches_genLocateUnwind hgen st33 hlenCat hp hmode hoffB hoffC hval hB hin hi hcat hc
  let x1 := F'.tourPrev^[sp] (v0, true)
  let st34 : KMPSState :=
    { st33 with
      head := { st33.head with
        mode := 34, inPos := in1, tgtIn := in1, catPos := cat1Pos, tgtCat := cat1Pos },
      tour := { st33.tour with
        fwd := fwd1, node := valOf (LocalCatForest.tourCode x1), dir := x1.2,
        scanUp := scanU1, scanIdx := scanI1, ret := ret1, steps := sp, cnt := cnt1,
        goal := 2 * st33.params.kThr, loopRet := 34 } }
  by_cases hrt : valOf (LocalCatForest.tourCode x1) = 0 ∧ x1.2 = true
  · left
    have hnone : LocalCatForest.tourCode x1 = none := by
      cases h : LocalCatForest.tourCode x1 with
      | none => rfl
      | some v => simp [valOf, h] at hrt
    have hprev : F'.tourPrev^[sp] (v0, true) = ((none, x1.1.2), true) :=
      Prod.ext (Prod.ext hnone rfl) hrt.2
    obtain ⟨hτ', hmem0⟩ := init_mem_treeFinset_of_tourPrev_root M eS hval hprev
    rw [encodeCatTape_catalyticTape_ofFn] at hτ' hmem0
    obtain ⟨iStart, hiStart, tStart, htStart, heqStart, hcntStart⟩ :=
      F'.exists_rank_of_mem_treeFinset hmem0
    obtain ⟨_, _, hcnt1_eq, hx1_eq⟩ := unwindBounded_of_rank F' heqStart rfl
      (boundedRank_eq_some_of_mem (K := st33.params.kThr) F' htStart
        (by dsimp only [F', σ] at htStart hsmall; omega) heqStart hcntStart) hbr1
    have hcat1_eq : cat1 = cat := list_eq_of_slice_and_outside hlenCat hlen1
      (by rw [hx1_eq] at hslice1; exact hslice1) hout1
    let st36 : KMPSState :=
      { st34 with
        head := { st34.head with mode := 36 },
        stream := { st34.stream with iStart := iStart, tBit := true } }
    have hr34 := kmpsSingle_noflip_gen mach (w := w) (st := st34) (st' := st36) (hin := hin1)
      (cat := cat1) ((hgen.locate_eq _ (by simp [st34]) (by simp [st34]) rfl rfl).trans (by
        simp [kmpsGenStepLocate, st34, st36, hrt.1, hrt.2, hcnt1_eq])) hB34 hcat1 rfl rfl
    obtain ⟨_, hjB⟩ := hB34.stream_le
    have hcfg36 : kmpsCfg w st36 hin1 cat1 = kmpsCfg w st36 hin1 cat := by
      simp only [kmpsCfg, hcat1_eq]
    exact ⟨⟨iStart, hiStart.trans hsmall⟩, tStart, in1, cat1Pos, st34.tour, hin1, hcat1, htStart,
      heqStart, hcntStart, hcfg36 ▸ hrUnw.trans hr34,
      (hB34.with_head_mode ((by decide : 36 ≤ 64).trans h64)).with_stream
        (by have := hp.two_kThr_le_B; omega) hjB⟩
  · right
    have hne : s' ≠ s := by
      intro hss
      subst hss
      have hmem0 : v0 ∈ F'.treeFinset σ := by
        simpa [v0, σ, τAct, F', encodeCatTape_catalyticTape_ofFn] using
          encodeVertex_mem_treeFinset M eS hval []
      obtain ⟨_, _, t0, ht0, hteq0, hcnt0⟩ := F'.exists_rank_of_mem_treeFinset hmem0
      obtain ⟨hnone, hdir, _, _⟩ := unwindBounded_of_rank F' hteq0 rfl
        (boundedRank_eq_some_of_mem (K := st33.params.kThr) F' ht0
          (by dsimp only [F', σ] at ht0 hsmall; omega) hteq0 hcnt0) hbr1
      exact hrt ⟨by dsimp only [x1]; rw [hnone]; rfl, hdir⟩
    obtain ⟨in2, cat2Pos, tr2, hin2, hcat2, hrEsc, hB51⟩ :=
      reaches_genLocateEscape hgen st33 hlenCat hlen1 hp hoffB hoffC hval hin1 hcat1
        hslice1 hout1 hrt hB34
    exact ⟨hne, in2, cat2Pos, tr2, hin2, hcat2, hrUnw.trans hrEsc, hB51⟩

/-! ### Generic outer `s'`-enumeration driver (`reaches_genSLoop`) -/

/-- Post-solve unwinding and stage exit (`mode 51 → 54 → halt / mode 2`): applies the
compression-unwinding continuation `hcont` to restore `τ` bit-for-bit, then either halts with
`outBit` when `sr51.tBit = true` or increments `s' → s' + 1` at `mode = 2` when `sr51.tBit = false`.
-/
theorem reaches_genSStage_finish {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {mach : CatalyticStepMachine KMPSState}
    (hgen : IsKMPSGenLoopMachine M eS (kmpsGenCatFactor k (Fintype.card State)) mach)
    {w τ catMid : List Bool} {s s' c B qStep q in51 cat51 : ℕ} {outBit ans' : Bool}
    {tr51 : KMPSTour} {q51 : KMPSQuery} {sr51 : KMPSStream} {pw51 : KMPSPow} {rp51 : KMPSRip}
    (hlog : Nat.log2 w.length ≤ s) (hs' : s' ≤ s) (hsc : s ≤ c) (hc : c ≤ 2 ^ s)
    (hB : kmpsGenCatFactor k (Fintype.card State) * (c + 1) +
      kmpsGenRegBound k (Fintype.card State) w.length s c ≤ B)
    (R : ℕ → CatalyticStepCfg KMPSState w → CatalyticStepCfg KMPSState w → Prop)
    (hLift : ∀ {c₁ c₂},
      KMPSGenReaches mach w B (kmpsGenCatFactor k (Fintype.card State) * (c + 1)) c₁ c₂ →
        R 0 c₁ c₂)
    (hTrans : ∀ {q₁ q₂ c₁ c₂ c₃}, R q₁ c₁ c₂ → R q₂ c₂ c₃ → R (q₁ + q₂) c₁ c₃)
    (st2 st33 : KMPSState) (hin2 : st2.head.inPos < w.length + 2) (hin51 : in51 < w.length + 2)
    (hcont : KMPSUnwindCont mach w B (kmpsGenCatFactor k (Fintype.card State) * (c + 1))
      { st2 with
        head := { st2.head with mode := 40 },
        params := kmpsGenParams k (Fintype.card State) w.length s' c
          (initCleanCode (k := k) eS w.length s' c M.initial),
        comp := { st2.comp with compT := 0, actOff := 0, inBrute := false },
        tour := { st2.tour with steps := 2 * s' + 1 } }
      st33 τ catMid)
    (hqLe : q ≤ qStep) (hcat51 : cat51 ≤ kmpsGenCatFactor k (Fintype.card State) * (c + 1))
    (hans : sr51.tBit = true → ans' = outBit) (hsTrue : s' = s → sr51.tBit = true)
    (hrTo51 : R q (kmpsCfg w st2 hin2 τ) (kmpsCfg w
      { st33 with
        head := { st33.head with
          mode := 51, inPos := in51, tgtIn := in51, catPos := cat51, tgtCat := cat51 },
        comp := { st33.comp with ans := ans' },
        tour := tr51, query := q51, stream := sr51, pow := pw51, rip := rp51 } hin51 catMid))
    (hB51 : ({ st33 with
        head := { st33.head with
          mode := 51, inPos := in51, tgtIn := in51, catPos := cat51, tgtCat := cat51 },
        comp := { st33.comp with ans := ans' },
        tour := tr51, query := q51, stream := sr51, pow := pw51, rip := rp51 } :
        KMPSState).Bounded B) :
    let cTot := kmpsGenCatFactor k (Fintype.card State) * (c + 1)
    (∃ (q' : ℕ) (inP : Fin (w.length + 2)) (catP : ℕ),
      q' ≤ qStep ∧ catP ≤ cTot ∧
      R q' (kmpsCfg w st2 hin2 τ)
        { state := none, out := some outBit, inPos := inP,
          catTape := catalyticTape τ, catPos := (catP : ℤ) }) ∨
    (s' < s ∧ ∃ (q' : ℕ) (st2' : KMPSState) (hin2' : st2'.head.inPos < w.length + 2),
      q' ≤ qStep ∧ st2'.head.mode = 2 ∧ st2'.head.inPos = st2'.head.tgtIn ∧
      st2'.head.catPos = st2'.head.tgtCat ∧ st2'.head.catPos ≤ cTot ∧
      st2'.params.n = w.length ∧ st2'.params.s = s' + 1 ∧ st2'.params.c = c ∧
      st2'.params.pow3 = 1 ∧ st2'.tour.steps = 0 ∧ st2'.Bounded B ∧
      R q' (kmpsCfg w st2 hin2 τ) (kmpsCfg w st2' hin2' τ)) := by
  intro cTot
  have hBreg (r : ℕ) (hr : r ≤ s) :
      kmpsGenRegBound k (Fintype.card State) w.length r c ≤ B :=
    (kmpsGenRegBound_le_uniform hlog hr hsc hc).trans hB
  obtain ⟨in54, cat54, br54, tr54, bs54, hin54, hcat54, hrUnw, hB54⟩ :=
    hcont in51 cat51 ans' tr51 q51 sr51 pw51 rp51 hin51 hcat51 hB51
  let st54 : KMPSState :=
    { st2 with
      head := { st2.head with
        mode := 54, inPos := in54, tgtIn := in54, catPos := cat54, tgtCat := cat54 },
      params := kmpsGenParams k (Fintype.card State) w.length s' c
        (initCleanCode (k := k) eS w.length s' c M.initial),
      comp := { st2.comp with
        compT := 0, actOff := 0, brIdx := br54, inBrute := false, ans := ans' },
      tour := tr54, bits := bs54, query := q51, stream := sr51, pow := pw51, rip := rp51 }
  by_cases ht : sr51.tBit = true
  · left
    have hstepHalt : mach.macroStep w (kmpsCfg w st54 hin54 τ) =
        { state := none, out := some outBit, inPos := ⟨in54, hin54⟩,
          catTape := catalyticTape τ, catPos := (cat54 : ℤ) } := by
      simp only [CatalyticStepMachine.macroStep, kmpsCfg]
      rw [hgen.comp54_zero_eq _ rfl rfl rfl rfl]
      simp [kmpsGenStepComp, st54, ht, hans ht]
    have hrHalt : KMPSGenReaches mach w B cTot (kmpsCfg w st54 hin54 τ)
        { state := none, out := some outBit, inPos := ⟨in54, hin54⟩,
          catTape := catalyticTape τ, catPos := (cat54 : ℤ) } :=
      KMPSGenReaches.single hstepHalt rfl rfl hB54 (Nat.cast_nonneg _)
        (Int.ofNat_le.mpr hcat54) (Nat.cast_nonneg _) (Int.ofNat_le.mpr hcat54)
    exact ⟨q + 0, ⟨in54, hin54⟩, cat54, by omega, hcat54,
      hTrans hrTo51 (hLift (hrUnw.trans hrHalt))⟩
  · right
    have hsLt : s' < s := by
      by_contra hge
      exact ht (hsTrue (by omega))
    have htf : sr51.tBit = false := Bool.eq_false_iff.mpr ht
    let st2Next : KMPSState :=
      { st54 with
        head := { st54.head with mode := 2 },
        params := { st54.params with s := s' + 1, pow3 := 1 },
        tour := { tr54 with steps := 0 } }
    have hrNext := kmpsSingle_noflip_gen mach (w := w) (st := st54) (st' := st2Next)
      (hin := hin54) (cat := τ) ((hgen.comp54_zero_eq _ rfl rfl rfl rfl).trans (by
        simp [kmpsGenStepComp, htf, st54, st2Next, kmpsGenParams])) hB54 hcat54 rfl rfl
    have hBp54 := bounded_params_le hB54
    have hBt54 := hB54.tour_le
    have h64 := (kmpsGenParams_coreOk M eS w s' c B (hBreg s' hs')).sixtyfour_le_B
    have hs1B : s' + 1 ≤ B := by
      have h3 := (kmpsGenParams_coreOk M eS w (s' + 1) c B (hBreg (s' + 1) hsLt)).pow3_le_B
      have h1 : s' + 1 ≤ 3 ^ (2 * (s' + 1) + 1) :=
        (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by decide) _)).le.trans
          (Nat.pow_le_pow_right (by decide) (by omega))
      exact h1.trans h3
    have hB2Next : st2Next.Bounded B :=
      (bounded_with_params (hB54.with_head_mode ((by decide : 2 ≤ 64).trans h64)) st2Next.params
        hBp54.1 hs1B hBp54.2.2.1 ((by decide : 1 ≤ 64).trans h64)
        hBp54.2.2.2.2.1 hBp54.2.2.2.2.2.1 hBp54.2.2.2.2.2.2.1 hBp54.2.2.2.2.2.2.2.1
        hBp54.2.2.2.2.2.2.2.2.1 hBp54.2.2.2.2.2.2.2.2.2.1 hBp54.2.2.2.2.2.2.2.2.2.2.1
        hBp54.2.2.2.2.2.2.2.2.2.2.2.1 hBp54.2.2.2.2.2.2.2.2.2.2.2.2).with_tour
        hBt54.1 hBt54.2.1 hBt54.2.2.1 (Nat.zero_le _) hBt54.2.2.2.2.1 hBt54.2.2.2.2.2.1
        hBt54.2.2.2.2.2.2
    exact ⟨hsLt, q + 0, st2Next, hin54, by omega, rfl, rfl, rfl, hcat54, rfl, rfl, rfl, rfl, rfl,
      hB2Next, hTrans hrTo51 (hLift (hrUnw.trans hrNext))⟩

/-- One stage `s' ≤ s` of the outer `s'`-enumeration loop: from aligned `mode = 2` with
`params.s = s'`, runs `reaches_genInit_params`, `reaches_compress_to_solve`,
`reaches_genLocateInit`, `hSolve`, and `KMPSUnwindCont`, producing either a halted configuration
with `out = some outBit` and `τ` restored (guaranteed when `s' = s`), or `s' < s` and an aligned
`mode = 2` state with `params.s = s' + 1`, `τ` restored, and cost `q ≤ qStep`. -/
theorem reaches_genSStage {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {mach : CatalyticStepMachine KMPSState}
    (hgen : IsKMPSGenLoopMachine M eS (kmpsGenCatFactor k (Fintype.card State)) mach)
    {w τ : List Bool} {s s' c B qStep : ℕ} {outBit : Bool}
    (hlenτ : τ.length = kmpsGenCatFactor k (Fintype.card State) * (c + 1))
    (hlog : Nat.log2 w.length ≤ s) (hs' : s' ≤ s) (hsc : s ≤ c) (hc : c ≤ 2 ^ s)
    (hB : kmpsGenCatFactor k (Fintype.card State) * (c + 1) +
      kmpsGenRegBound k (Fintype.card State) w.length s c ≤ B)
    (hval : ∀ τAct : List Bool, τAct.length = c → ∃ T, CatalyticPTMValid M w τAct s c T)
    (R : ℕ → CatalyticStepCfg KMPSState w → CatalyticStepCfg KMPSState w → Prop)
    (hLift : ∀ {c₁ c₂},
      KMPSGenReaches mach w B (kmpsGenCatFactor k (Fintype.card State) * (c + 1)) c₁ c₂ →
        R 0 c₁ c₂)
    (hTrans : ∀ {q₁ q₂ c₁ c₂ c₃}, R q₁ c₁ c₂ → R q₂ c₂ c₃ → R (q₁ + q₂) c₁ c₃)
    (st2 : KMPSState) (hin2 : st2.head.inPos < w.length + 2)
    (hm2 : st2.head.mode = 2) (hi2 : st2.head.inPos = st2.head.tgtIn)
    (hc2 : st2.head.catPos = st2.head.tgtCat)
    (hcp2 : st2.head.catPos ≤ kmpsGenCatFactor k (Fintype.card State) * (c + 1))
    (hn2 : st2.params.n = w.length) (hs2 : st2.params.s = s') (hcc2 : st2.params.c = c)
    (hp3 : st2.params.pow3 = 1) (hst0 : st2.tour.steps = 0) (hB2 : st2.Bounded B)
    (hSolve : ∀ (st36 : KMPSState) (hin36 : st36.head.inPos < w.length + 2) (catMid : List Bool)
        (T : ℕ)
        (hvalMid : CatalyticPTMValid M w (List.ofFn (catSlice catMid st36.comp.actOff c)) s c T)
        (iStart : Fin st36.params.kThr) (tStart : ℕ),
        catMid.length = kmpsGenCatFactor k (Fintype.card State) * (c + 1) → st36.head.mode = 36 →
        st36.head.inPos = st36.head.tgtIn → st36.head.catPos = st36.head.tgtCat →
        st36.head.catPos ≤ kmpsGenCatFactor k (Fintype.card State) * (c + 1) →
        st36.params = kmpsGenParams k (Fintype.card State) w.length s' c
          (initCleanCode (k := k) eS w.length s' c M.initial) →
        st36.comp.actOff + c ≤ st36.params.extraBase →
        st36.stream.iStart = iStart.val → st36.stream.tBit = true → st36.Bounded B →
        ((ptmForest M eS w s' c).treeFinset (catSlice catMid st36.comp.actOff c)).card <
          st36.params.kThr →
        tStart < 2 * ((ptmForest M eS w s' c).treeFinset
          (catSlice catMid st36.comp.actOff c)).card →
        (ptmForest M eS w s' c).tourNext^[tStart]
            ((none, catSlice catMid st36.comp.actOff c), true) =
          (encodeVertex eS
            (catalyticInitNTM M.toNTM w (List.ofFn (catSlice catMid st36.comp.actOff c)))
            (cleanInWindow_init M.toNTM w (List.ofFn (catSlice catMid st36.comp.actOff c)) s')
            (hvalMid.1 []).2, true) →
        (ptmForest M eS w s' c).enterCount
            ((none, catSlice catMid st36.comp.actOff c), true) tStart = iStart.val →
        ∃ (q : ℕ) (in2 cat2Pos : ℕ) (ans' : Bool) (tr2 : KMPSTour) (q2 : KMPSQuery)
          (sr2 : KMPSStream) (pw2 : KMPSPow) (rp2 : KMPSRip) (hin2 : in2 < w.length + 2),
          q ≤ qStep ∧ cat2Pos ≤ kmpsGenCatFactor k (Fintype.card State) * (c + 1) ∧
          (sr2.tBit = true → ans' = outBit) ∧ (s' = s → sr2.tBit = true) ∧
          let st51 : KMPSState :=
            { st36 with
              head := { st36.head with
                mode := 51, inPos := in2, tgtIn := in2, catPos := cat2Pos, tgtCat := cat2Pos },
              comp := { st36.comp with ans := ans' },
              tour := tr2, query := q2, stream := sr2, pow := pw2, rip := rp2 }
          R q (kmpsCfg w st36 hin36 catMid) (kmpsCfg w st51 hin2 catMid) ∧ st51.Bounded B) :
    let cTot := kmpsGenCatFactor k (Fintype.card State) * (c + 1)
    (∃ (q : ℕ) (inP : Fin (w.length + 2)) (catP : ℕ),
      q ≤ qStep ∧ catP ≤ cTot ∧
      R q (kmpsCfg w st2 hin2 τ)
        { state := none, out := some outBit, inPos := inP,
          catTape := catalyticTape τ, catPos := (catP : ℤ) }) ∨
    (s' < s ∧ ∃ (q : ℕ) (st2' : KMPSState) (hin2' : st2'.head.inPos < w.length + 2),
      q ≤ qStep ∧ st2'.head.mode = 2 ∧ st2'.head.inPos = st2'.head.tgtIn ∧
      st2'.head.catPos = st2'.head.tgtCat ∧ st2'.head.catPos ≤ cTot ∧
      st2'.params.n = w.length ∧ st2'.params.s = s' + 1 ∧ st2'.params.c = c ∧
      st2'.params.pow3 = 1 ∧ st2'.tour.steps = 0 ∧ st2'.Bounded B ∧
      R q (kmpsCfg w st2 hin2 τ) (kmpsCfg w st2' hin2' τ)) := by
  intro cTot
  have hBreg : kmpsGenRegBound k (Fintype.card State) w.length s' c ≤ B :=
    (kmpsGenRegBound_le_uniform hlog hs' hsc hc).trans hB
  obtain ⟨hrPar, hB40⟩ := reaches_genInit_params hgen st2 hm2 hi2 hc2 hn2 hs2 hcc2 hp3 hst0
    hBreg hB2 hin2 hcp2
  have hpOk := kmpsGenParams_compOk M eS hlog hs' hsc hc hBreg le_rfl
  obtain ⟨st33, hin33, catMid, hm33, hi33, hc33, hcp33, hp33, hex33, hB33, hlenM, hsmM,
    hrComp, hcont⟩ :=
    reaches_compress_to_solve hgen.toIsKMPSCompMachine _ τ hlenτ hpOk rfl rfl rfl
      hpOk.derived.1 (fun _ hj => by simp at hj) hB40 hin2 (hi2 ▸ hin2) hcp2 (hc2 ▸ hcp2)
  obtain ⟨T, hvalMid⟩ := hval (List.ofFn (catSlice catMid st33.comp.actOff c)) (by simp)
  have hp33' : st33.params = kmpsGenParams k (Fintype.card State) w.length s' c
      (initCleanCode (k := k) eS w.length s' c M.initial) := hp33
  rcases reaches_genLocateInit hgen st33 hlenM (hp33'.symm ▸ hpOk.toKMPSCoreParamsOk) hm33
      (hex33.trans (hp33'.symm ▸ hpOk.extraBase_le_B))
      (hex33.trans (hp33'.symm ▸ hpOk.extraBase_le_cTot)) (hp33'.symm ▸ hsmM) hvalMid hB33 hin33
      hi33 hcp33 hc33 with
    ⟨iStart, tStart, in36, cat36, tr36, hin36, hcat36, htStart, heqStart, hcntStart, hrLoc,
      hB36⟩ | ⟨hne, in51, cat51, tr51, hin51, hcat51, hrEsc, hB51⟩
  · let st36 : KMPSState :=
      { st33 with
        head := { st33.head with
          mode := 36, inPos := in36, tgtIn := in36, catPos := cat36, tgtCat := cat36 },
        tour := tr36, stream := { st33.stream with iStart := iStart.val, tBit := true } }
    obtain ⟨q, in51, cat51, ans', tr51, q51, sr51, pw51, rp51, hin51, hqLe, hcat51, hans, hsTrue,
      hrSol, hB51⟩ :=
      hSolve st36 hin36 catMid T hvalMid iStart tStart hlenM rfl rfl rfl hcat36 hp33'
        (hp33'.symm ▸ hex33) rfl rfl hB36 (hp33'.symm ▸ hsmM) htStart heqStart hcntStart
    exact reaches_genSStage_finish hgen hlog hs' hsc hc hB R hLift hTrans st2 st33 hin2 hin51
      hcont (by omega : 0 + q ≤ qStep) hcat51 hans hsTrue
      (hTrans (hLift ((hrPar.trans hrComp).trans hrLoc)) hrSol) hB51
  · exact reaches_genSStage_finish hgen hlog hs' hsc hc hB R hLift hTrans st2 st33 hin2 hin51
      hcont (Nat.zero_le _) hcat51 (fun h => by cases h) (fun h => absurd h hne)
      (hLift ((hrPar.trans hrComp).trans hrEsc)) hB51

/-- **Generic end-to-end `s'`-enumeration theorem**: lifts any small-tree solver (`mode 36 → 51`)
in an abstract cost-tracked reachability relation `R` into a complete halting, catalyst-restoring
simulation starting from `mach.initCfg w τ` with total cost `≤ (s + 1) * qStep`. -/
theorem reaches_genSLoop {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {mach : CatalyticStepMachine KMPSState}
    (hgen : IsKMPSGenLoopMachine M eS (kmpsGenCatFactor k (Fintype.card State)) mach)
    {w τ : List Bool} {s c B qStep : ℕ} {outBit : Bool}
    (hlenτ : τ.length = kmpsGenCatFactor k (Fintype.card State) * (c + 1))
    (hlog : Nat.log2 w.length ≤ s) (hsc : s ≤ c) (hc : c ≤ 2 ^ s)
    (hB : kmpsGenCatFactor k (Fintype.card State) * (c + 1) +
      kmpsGenRegBound k (Fintype.card State) w.length s c ≤ B)
    (hval : ∀ τAct : List Bool, τAct.length = c → ∃ T, CatalyticPTMValid M w τAct s c T)
    (R : ℕ → CatalyticStepCfg KMPSState w → CatalyticStepCfg KMPSState w → Prop)
    (hLift : ∀ {c₁ c₂},
      KMPSGenReaches mach w B (kmpsGenCatFactor k (Fintype.card State) * (c + 1)) c₁ c₂ →
        R 0 c₁ c₂)
    (hTrans : ∀ {q₁ q₂ c₁ c₂ c₃}, R q₁ c₁ c₂ → R q₂ c₂ c₃ → R (q₁ + q₂) c₁ c₃)
    (hSolve : ∀ (s' : ℕ), s' ≤ s →
      ∀ (st36 : KMPSState) (hin36 : st36.head.inPos < w.length + 2) (catMid : List Bool)
        (T : ℕ)
        (hvalMid : CatalyticPTMValid M w (List.ofFn (catSlice catMid st36.comp.actOff c)) s c T)
        (iStart : Fin st36.params.kThr) (tStart : ℕ),
        catMid.length = kmpsGenCatFactor k (Fintype.card State) * (c + 1) → st36.head.mode = 36 →
        st36.head.inPos = st36.head.tgtIn → st36.head.catPos = st36.head.tgtCat →
        st36.head.catPos ≤ kmpsGenCatFactor k (Fintype.card State) * (c + 1) →
        st36.params = kmpsGenParams k (Fintype.card State) w.length s' c
          (initCleanCode (k := k) eS w.length s' c M.initial) →
        st36.comp.actOff + c ≤ st36.params.extraBase →
        st36.stream.iStart = iStart.val → st36.stream.tBit = true → st36.Bounded B →
        ((ptmForest M eS w s' c).treeFinset (catSlice catMid st36.comp.actOff c)).card <
          st36.params.kThr →
        tStart < 2 * ((ptmForest M eS w s' c).treeFinset
          (catSlice catMid st36.comp.actOff c)).card →
        (ptmForest M eS w s' c).tourNext^[tStart]
            ((none, catSlice catMid st36.comp.actOff c), true) =
          (encodeVertex eS
            (catalyticInitNTM M.toNTM w (List.ofFn (catSlice catMid st36.comp.actOff c)))
            (cleanInWindow_init M.toNTM w (List.ofFn (catSlice catMid st36.comp.actOff c)) s')
            (hvalMid.1 []).2, true) →
        (ptmForest M eS w s' c).enterCount
            ((none, catSlice catMid st36.comp.actOff c), true) tStart = iStart.val →
        ∃ (q : ℕ) (in2 cat2Pos : ℕ) (ans' : Bool) (tr2 : KMPSTour) (q2 : KMPSQuery)
          (sr2 : KMPSStream) (pw2 : KMPSPow) (rp2 : KMPSRip) (hin2 : in2 < w.length + 2),
          q ≤ qStep ∧ cat2Pos ≤ kmpsGenCatFactor k (Fintype.card State) * (c + 1) ∧
          (sr2.tBit = true → ans' = outBit) ∧ (s' = s → sr2.tBit = true) ∧
          let st51 : KMPSState :=
            { st36 with
              head := { st36.head with
                mode := 51, inPos := in2, tgtIn := in2, catPos := cat2Pos, tgtCat := cat2Pos },
              comp := { st36.comp with ans := ans' },
              tour := tr2, query := q2, stream := sr2, pow := pw2, rip := rp2 }
          R q (kmpsCfg w st36 hin36 catMid) (kmpsCfg w st51 hin2 catMid) ∧ st51.Bounded B) :
    let cTot := kmpsGenCatFactor k (Fintype.card State) * (c + 1)
    ∃ (qTotal : ℕ) (inP : Fin (w.length + 2)) (catP : ℕ),
      qTotal ≤ (s + 1) * qStep ∧ catP ≤ cTot ∧
      R qTotal (mach.initCfg w τ)
        { state := none, out := some outBit, inPos := inP,
          catTape := catalyticTape τ, catPos := (catP : ℤ) } := by
  intro cTot
  have hcore0 := kmpsGenParams_coreOk M eS w 0 c B
    ((kmpsGenRegBound_le_uniform hlog (Nat.zero_le _) hsc hc).trans hB)
  obtain ⟨hreachMeas, hB2_0⟩ := reaches_genInit_measure hgen hlenτ
    (kmpsGenCatFactor_recover k (Fintype.card State) c) hcore0.n_add_two_le_B
    (Nat.le_trans (Nat.le_add_right _ _) hB) hcore0.sixtyfour_le_B
  have hiter : ∀ (rem s' : ℕ), s' ≤ s → s - s' = rem →
      ∀ (st2 : KMPSState) (hin2 : st2.head.inPos < w.length + 2),
        st2.head.mode = 2 → st2.head.inPos = st2.head.tgtIn →
        st2.head.catPos = st2.head.tgtCat → st2.head.catPos ≤ cTot →
        st2.params.n = w.length → st2.params.s = s' → st2.params.c = c →
        st2.params.pow3 = 1 → st2.tour.steps = 0 → st2.Bounded B →
        ∃ (q : ℕ) (inP : Fin (w.length + 2)) (catP : ℕ),
          q ≤ (rem + 1) * qStep ∧ catP ≤ cTot ∧
          R q (kmpsCfg w st2 hin2 τ)
            { state := none, out := some outBit, inPos := inP,
              catTape := catalyticTape τ, catPos := (catP : ℤ) } := by
    intro rem
    induction rem with
    | zero =>
      intro s' hs' hrem st2 hin2 hm2 hi2 hc2 hcp2 hn2 hs2 hcc2 hp3 hst0 hB2
      rcases reaches_genSStage hgen hlenτ hlog hs' hsc hc hB hval R hLift hTrans st2 hin2
          hm2 hi2 hc2 hcp2 hn2 hs2 hcc2 hp3 hst0 hB2 (hSolve s' hs') with
        ⟨q, inP, catP, hq, hcp, hr⟩ | ⟨hsLt, _⟩
      · exact ⟨q, inP, catP, by simpa using hq, hcp, hr⟩
      · omega
    | succ rem ih =>
      intro s' hs' hrem st2 hin2 hm2 hi2 hc2 hcp2 hn2 hs2 hcc2 hp3 hst0 hB2
      rcases reaches_genSStage hgen hlenτ hlog hs' hsc hc hB hval R hLift hTrans st2 hin2
          hm2 hi2 hc2 hcp2 hn2 hs2 hcc2 hp3 hst0 hB2 (hSolve s' hs') with
        ⟨q, inP, catP, hq, hcp, hr⟩ |
        ⟨hsLt, q, st2', hin2', hq, hm', hi', hc', hcp', hn', hs', hcc', hp3', hst0', hB', hr⟩
      · exact ⟨q, inP, catP, hq.trans (Nat.le_mul_of_pos_left _ (by omega)), hcp, hr⟩
      · obtain ⟨qRest, inP, catP, hqRest, hcatP, hrRest⟩ :=
          ih (s' + 1) hsLt (by omega) st2' hin2' hm' hi' hc' hcp' hn' hs' hcc' hp3' hst0' hB'
        exact ⟨q + qRest, inP, catP, by nlinarith, hcatP, hTrans hr hrRest⟩
  obtain ⟨qTotal, inP, catP, hqTot, hcatP, hrIter⟩ :=
    hiter s 0 (Nat.zero_le _) (Nat.sub_zero s) _ (by dsimp only; omega) rfl rfl rfl
      (Nat.zero_le _) rfl rfl rfl rfl rfl hB2_0
  exact ⟨0 + qTotal, inP, catP, by simpa using hqTot, hcatP, hTrans (hLift hreachMeas) hrIter⟩

end Cslib.Complexity.CatalyticStep
