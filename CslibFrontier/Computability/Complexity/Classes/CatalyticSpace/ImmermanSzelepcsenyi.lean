/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.CNL
import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.ImmermanSzelepcsenyiCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Catalytic Immerman–Szelepcsényi Theorem (`coCNSPACE(s, c) ⊆ CNSPACE(O(s), O(c))`, KMPS Theorem 4)

Formalizes Theorem 4 of Koucký–Mertz–Pyne–Sami ([KouckyMertzPyneSami2025], arXiv:2504.08444v1,
§1.3 & §3.1): for all `s, c : ℕ → ℕ` with `log n ≤ s(n) ≤ c(n) ≤ 2 ^ s(n)` (without any
space-constructibility assumption on `s` or `c`),

`coCNSPACE(s, c) ⊆ CNSPACE(O(s), O(c))` and `CNSPACE(s, c) ⊆ coCNSPACE(O(s), O(c))`.

## Proof architecture

Building on the nondeterministic extended KMPS harness and path/row-sum/escape subroutines in
`ImmermanSzelepcsenyiCore.lean`, this file proves:

1. **Inductive counting loops (`is_inner_sound`, `is_inner_complete`, `is_vLoop`)**:
   Given `rCur = |reachFinset C iStart t|`, universally soundly and existentially completely
   computes `rNext = |reachFinset C iStart (t + 1)|` in `O(1)` scalar registers (`O(s)` clean
   space, `O(c)` catalytic space).
2. **Final verification (`is_final_sound`, `is_final_complete`) & full solver (`is_solve_mode36`)**:
   Given `rCur = |reachFinset C iStart K|`, verifies for every reachable vertex `u` that
   `∑ v, C u v = 2` (no escape from the `s'`-window) and `ptmTreeAcceptVec u = 0` (`a ∉ Aᶜ`).
3. **Outer `s'`-enumeration driver (`is_genSLoop`) & compilation (`coCNSPACE_subset_CNSPACE`)**:
   Iterates `s' = 0 .. s` via `reaches_genInit_params`, `reaches_compress_to_solve`,
   `reaches_genLocateInit`, and `reaches_genSStage_finish` (restoring `τ` bit-for-bit on every
   nondeterministic branch), and compiles via `CatalyticNondetStepMachine.mem_CNSPACE`.

## Main results

* `Cslib.Complexity.coCNSPACE_subset_CNSPACE`:
  **`coCNSPACE(s, c) ⊆ CNSPACE(O(s), O(c))`** for all `log n ≤ s ≤ c ≤ 2 ^ s`.
* `Cslib.Complexity.CNSPACE_subset_coCNSPACE`:
  **`CNSPACE(s, c) ⊆ coCNSPACE(O(s), O(c))`** for all `log n ≤ s ≤ c ≤ 2 ^ s`.

## References

* [M. Koucký, I. Mertz, E. Pyne, S. Sami, *Collapsing Catalytic Classes*, arXiv:2504.08444v1,
  §1.3 & §3.1, Theorem 4, 2025][KouckyMertzPyneSami2025]
* [N. Immerman, *Nondeterministic space is closed under complementation*,
  SIAM J. Comput. 17(5):935–938, 1988][Immerman1988]
* [R. Szelepcsényi, *The method of forcing for nondeterministic automata*,
  Bulletin of the EATCS 33:96–100, 1987][Szelepcsenyi1987]
-/

public section

namespace Cslib.Complexity.CatalyticStep

open Cslib.Complexity Cslib.Catalytic Matrix
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeMachine

/-! ### Immerman–Szelepcsényi inner `u`-loop (`mode 26`) and outer `(t, v)`-loop (`mode 25`) -/

private theorem seen_succ_le_filter {K : ℕ} (R : Finset (Fin K)) {u seen : ℕ}
    (hu : u < K) (huR : (⟨u, hu⟩ : Fin K) ∈ R)
    (hle : seen ≤ (R.filter fun x : Fin K => x.val < u).card) :
    seen + 1 ≤ (R.filter fun x : Fin K => x.val < u + 1).card := by
  rw [card_filter_lt_succ R hu]
  simp only [huR, ↓reduceIte]
  omega

private theorem seen_eq_filter_of_succ {K : ℕ} (R : Finset (Fin K)) {u seen : ℕ}
    (hu : u < K) (huR : (⟨u, hu⟩ : Fin K) ∈ R)
    (heq : seen + 1 = (R.filter fun x : Fin K => x.val < u + 1).card) :
    seen = (R.filter fun x : Fin K => x.val < u).card := by
  rw [card_filter_lt_succ R hu] at heq
  simp only [huR, ↓reduceIte] at heq
  omega

/-- Shared nondeterministic `u`-loop branch for `mode 26` and `mode 32`: skips `u` on `false`,
runs `is_path_sound` on `true`, aborts on path-abort or `cur ≠ u`, and passes `cur = u ∈ R_t`
to the caller's continuation `hMatch`. -/
private theorem is_uLoop_branch_sound {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {w cat : List Bool} {s' c B L : ℕ} {p : KMPSParams} {actOff : ℕ}
    (ctx : ISCtx M eS w cat s' c B L (kmpsGenCatFactor k (Fintype.card State) * (c + 1)) p actOff)
    (st36 : KMPSState) (iStart : Fin p.kThr) (t : ℕ) (ht : t ≤ p.kThr) {u : ℕ} (huLt : u < p.kThr)
    (st : KMPSState) (ex : ISExtra) (hin : st.head.inPos < w.length + 2)
    (hsb : SameBase st36 st) (hp : st.params = p) (hoff : st.comp.actOff = actOff)
    (hi : st.head.inPos = st.head.tgtIn) (hc : st.head.catPos = st.head.tgtCat)
    (hcat : st.head.catPos ≤ kmpsGenCatFactor k (Fintype.card State) * (c + 1))
    (hB : st.Bounded B) (hEx : ex.Bounded B) (htEx : ex.t = t) (huEx : ex.u = u)
    (hph : ex.phase = 1 ∨ ex.phase = 2)
    (hseLe : ex.seen ≤ ((reachFinset (ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr)
      iStart t).filter fun x : Fin p.kThr => x.val < u).card)
    {Q : CatalyticStepCfg (KMPSState × ISExtra) w → Prop}
    (hAbQ : ∀ cfg, Exit51 ctx st36 (fun tb a => tb = true ∧ a = false) cfg → Q cfg)
    (hsol : isKMPSExtSolverMode st = true)
    (hstepF : isSolveStep ⟨(st, ex), inputSymAt w ⟨st.head.inPos, hin⟩,
        catalyticTape cat (st.head.catPos : ℤ)⟩ false =
      .cont (st, { ex with u := u + 1 }) .stay false .stay)
    (hstepT : isSolveStep ⟨(st, ex), inputSymAt w ⟨st.head.inPos, hin⟩,
        catalyticTape cat (st.head.catPos : ℤ)⟩ true =
      .cont ({ st with head := { st.head with mode := 28 } },
        { ex with wCur := iStart.val, wStep := 0 }) .stay false .stay)
    (hSkip : NondetReaches (encProd eKMPSState eISExtra) (isMach M eS) w L
      (kmpsGenCatFactor k (Fintype.card State) * (c + 1)) Q
      (extCfg w st { ex with u := u + 1 } hin cat))
    (hMatch : ∀ (in1 cat1 gv1 gb1 qt1 : ℕ) (q1 : KMPSQuery) (tr1 : KMPSTour)
      (hin1 : in1 < w.length + 2),
      let st1 := st.atMode 28 in1 cat1 q1 tr1
      let ex1 : ISExtra :=
        { ex with wCur := u, wStep := t, guessVal := gv1, guessBit := gb1, qryTag := qt1 }
      let R := reachFinset (ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr) iStart t
      cat1 ≤ kmpsGenCatFactor k (Fintype.card State) * (c + 1) →
      st1.Bounded B → ex1.Bounded B → (⟨u, huLt⟩ : Fin p.kThr) ∈ R →
      ex.seen + 1 ≤ (R.filter fun x : Fin p.kThr => x.val < u + 1).card → ex.seen + 1 ≤ B →
      NondetReaches (encProd eKMPSState eISExtra) (isMach M eS) w L
        (kmpsGenCatFactor k (Fintype.card State) * (c + 1)) Q (extCfg w st1 ex1 hin1 cat)) :
    NondetReaches (encProd eKMPSState eISExtra) (isMach M eS) w L
      (kmpsGenCatFactor k (Fintype.card State) * (c + 1)) Q (extCfg w st ex hin cat) := by
  have hKB : p.kThr ≤ B := le_trans (Nat.le_mul_of_pos_left _ (by decide)) ctx.hp.two_kThr_le_B
  have h64 := ctx.hp.sixtyfour_le_B
  let st28 := { st with head := { st.head with mode := 28 } }
  let exT : ISExtra := { ex with wCur := iStart.val, wStep := 0 }
  refine is_step_branch ctx (stF := st) (stT := st28) (exF := { ex with u := u + 1 }) (exT := exT)
    hsol hstepF hstepT hB hEx hcat rfl rfl rfl rfl hSkip
    ((is_path_sound ctx st36 iStart t ht st28 exT hin hsb hp hoff rfl hi hc hcat
      (hB.with_head_mode (by omega))
      { hEx with wCur := iStart.isLt.le.trans hKB, wStep := Nat.zero_le _ } htEx rfl rfl).bind
      fun cfg hres => ?_)
  rcases hres with hAb | ⟨cur, in1, cat1, q1, tr1, gv1, gb1, qt1, hin1, hcat1, hcurR,
    rfl, hB1, hEx1⟩
  · exact .done (hAbQ _ hAb)
  · let st1 := st28.atMode 28 in1 cat1 q1 tr1
    let ex1 : ISExtra :=
      { exT with wCur := cur.val, wStep := t, guessVal := gv1, guessBit := gb1, qryTag := qt1 }
    by_cases hcu : cur.val = u
    · have huR : (⟨u, huLt⟩ : Fin p.kThr) ∈
          reachFinset (ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr) iStart t :=
        (Fin.ext hcu : cur = ⟨u, huLt⟩) ▸ hcurR
      have hseNext := seen_succ_le_filter _ huLt huR hseLe
      have hseB : ex.seen + 1 ≤ B :=
        hseNext.trans ((Finset.card_le_univ _).trans (by simpa using hKB))
      dsimp only [st28, exT, KMPSState.atMode]
      rw [hcu]
      exact hMatch in1 cat1 gv1 gb1 qt1 q1 tr1 hin1 hcat1 hB1 (by simpa [exT, hcu] using hEx1)
        huR hseNext hseB
    · exact (exit51_of_step ctx (st := st1) (ex := ex1) false true hsb rfl rfl hcat1 hB1 hEx1
        (by simp [isKMPSExtSolverMode, st1]) (P := fun tb a => tb = true ∧ a = false) ⟨rfl, rfl⟩
        (fun b => by
          rw [isSolveStep_mode28_done rfl (by simp [ex1, exT, htEx])
            (by rcases hph with h1 | h1 <;> simp [ex1, exT, h1])]
          simp [st1, ex1, exT, huEx, hcu])).1.weaken hAbQ

/-- Universal soundness and termination of the `mode 26` inner `u`-loop from position `u` with
`u + rem = K`: given `rCur = |R_t|`, every branch either aborts (`tBit = true, ans = false`) or
returns to `mode 25` with `v + 1` and `rNext + (if v ∈ R_{t+1} then 1 else 0)`. -/
private theorem is_inner_sound {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {w cat : List Bool} {s' c B L : ℕ} {p : KMPSParams} {actOff : ℕ}
    (ctx : ISCtx M eS w cat s' c B L (kmpsGenCatFactor k (Fintype.card State) * (c + 1)) p actOff)
    (st36 : KMPSState) (iStart v : Fin p.kThr) (t : ℕ) (ht : t < p.kThr)
    (rN : ℕ) (hrN : rN ≤ v.val) (rem u : ℕ) (hu : u + rem = p.kThr)
    (st : KMPSState) (ex : ISExtra) (hin : st.head.inPos < w.length + 2)
    (hsb : SameBase st36 st) (hp : st.params = p) (hoff : st.comp.actOff = actOff)
    (his : st.stream.iStart = iStart.val) (hm26 : st.head.mode = 26)
    (hi : st.head.inPos = st.head.tgtIn) (hc : st.head.catPos = st.head.tgtCat)
    (hcat : st.head.catPos ≤ kmpsGenCatFactor k (Fintype.card State) * (c + 1))
    (hB : st.Bounded B) (hEx : ex.Bounded B) (hph : ex.phase = 1) (htEx : ex.t = t)
    (hrCur : ex.rCur = (reachFinset (ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr)
      iStart t).card)
    (hrNext : ex.rNext = rN) (hv : ex.v = v.val) (huEx : ex.u = u)
    (hseLe : ex.seen ≤ ((reachFinset (ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr)
      iStart t).filter fun x : Fin p.kThr => x.val < u).card)
    (hfSound : ex.found = true →
      ∃ x ∈ reachFinset (ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr) iStart t,
        x.val < u ∧ (x = v ∨ 0 < ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr x v))
    (hfComp : ex.seen = ((reachFinset (ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr)
        iStart t).filter fun x : Fin p.kThr => x.val < u).card →
      (∃ x ∈ reachFinset (ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr) iStart t,
        x.val < u ∧ (x = v ∨ 0 < ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr x v)) →
      ex.found = true) :
    let cTot := kmpsGenCatFactor k (Fintype.card State) * (c + 1)
    let C := ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr
    NondetReaches (encProd eKMPSState eISExtra) (isMach M eS) w L cTot
      (fun cfg => Exit51 ctx st36 (fun tb a => tb = true ∧ a = false) cfg ∨
        ∃ (in2 cat2 : ℕ) (q2 : KMPSQuery) (tr2 : KMPSTour) (ex2 : ISExtra)
          (hin2 : in2 < w.length + 2),
          cat2 ≤ cTot ∧
          let st' := st.atMode 25 in2 cat2 q2 tr2
          cfg = extCfg w st' ex2 hin2 cat ∧ st'.Bounded B ∧ ex2.Bounded B ∧
          ex2.phase = 1 ∧ ex2.t = t ∧ ex2.rCur = (reachFinset C iStart t).card ∧
          ex2.rNext = rN + (if v ∈ reachFinset C iStart (t + 1) then 1 else 0) ∧
          ex2.v = v.val + 1)
      (extCfg w st ex hin cat) := by
  intro cTot C
  let R := reachFinset C iStart t
  have hKB : p.kThr ≤ B := le_trans (Nat.le_mul_of_pos_left _ (by decide)) ctx.hp.two_kThr_le_B
  have h64 := ctx.hp.sixtyfour_le_B
  induction rem generalizing u st ex with
  | zero =>
    have huK : u = p.kThr := by omega
    have hsol : isKMPSExtSolverMode st = true := by simp [isKMPSExtSolverMode, hi, hc, hm26]
    by_cases hseEq : ex.seen = ex.rCur
    · have hfilt : R.filter (fun x : Fin p.kThr => x.val < u) = R :=
        Finset.filter_true_of_mem fun x _ => huK ▸ x.isLt
      have hfIff : ex.found = true ↔ v ∈ reachFinset C iStart (t + 1) := by
        rw [mem_reachFinset_succ_iff]
        exact ⟨fun h => (hfSound h).imp fun _ hx => ⟨hx.1, hx.2.2⟩,
          fun ⟨x, hxR, hxv⟩ => hfComp (by rw [hfilt, hseEq, hrCur]) ⟨x, hxR, huK ▸ x.isLt, hxv⟩⟩
      let ex25 : ISExtra :=
        { ex with rNext := ex.rNext + (if ex.found then 1 else 0), v := ex.v + 1 }
      have hst25 := st.with_head_same 25 hi hc
      exact is_step_det ctx (st' := st.atMode 25 st.head.inPos st.head.catPos st.query st.tour)
        (ex' := ex25) hsol
        (fun b => by simp [hst25, isSolveStep_mode26, hm26, hp, huEx, huK, hseEq, ex25])
        hB hEx hcat rfl rfl (.done (Or.inr ⟨st.head.inPos, st.head.catPos, st.query, st.tour,
          ex25, hin, hcat, rfl, hst25.symm ▸ hB.with_head_mode (by omega),
          { hEx with
            rNext := (Nat.add_le_add (hrNext ▸ hrN)
              (by split_ifs <;> decide : (if ex.found = true then 1 else 0) ≤ 1)).trans
              ((Nat.succ_le_of_lt v.isLt).trans hKB),
            v := show ex.v + 1 ≤ B from hv.symm ▸ (Nat.succ_le_of_lt v.isLt).trans hKB },
          hph, htEx, hrCur, by simp [ex25, hrNext, hfIff], by simp [ex25, hv]⟩))
    · exact (exit51_of_step ctx false true hsb hi hc hcat hB hEx hsol ⟨rfl, rfl⟩
        (fun b => by simp [isSolveStep_mode26, hm26, hp, huEx, huK, hseEq])).1.weaken fun _ => .inl
  | succ rem ih =>
    have huLt : u < p.kThr := by omega
    let uFin : Fin p.kThr := ⟨u, huLt⟩
    refine is_uLoop_branch_sound ctx st36 iStart t ht.le huLt st ex hin hsb hp hoff hi hc hcat
      hB hEx htEx huEx (.inl hph) hseLe (fun _ => .inl)
      (by simp [isKMPSExtSolverMode, hi, hc, hm26])
      (by simp [isSolveStep_mode26, hm26, hp, huEx, huLt])
      (by simp [isSolveStep_mode26, hm26, hp, huEx, huLt, his])
      (ih (u + 1) (by omega) st _ hin hsb hp hoff his hm26 hi hc hcat hB
        { hEx with u := (Nat.succ_le_of_lt huLt).trans hKB } hph htEx hrCur hrNext hv rfl
        (hseLe.trans ((card_filter_lt_succ R huLt) ▸ Nat.le_add_right _ _))
        (fun hf => (hfSound hf).imp fun _ hx => ⟨hx.1, Nat.lt_succ_of_lt hx.2.1, hx.2.2⟩)
        (fun hseEq ⟨x, hxR, hxu, hxv⟩ =>
          let hsp := skip_seen_eq_prefix R huLt hseLe hseEq
          hfComp hsp.2.1 ⟨x, hxR, hsp.2.2 x hxR hxu, hxv⟩))
      fun in1 cat1 gv1 gb1 qt1 q1 tr1 hin1 hcat1 hB1 hEx1 huR hseNext hseB => ?_
    let st1 := st.atMode 28 in1 cat1 q1 tr1
    let ex1 : ISExtra :=
      { ex with wCur := u, wStep := t, guessVal := gv1, guessBit := gb1, qryTag := qt1 }
    by_cases huv : u = v.val
    · let ex26' : ISExtra := { ex1 with seen := ex.seen + 1, found := true, u := u + 1 }
      exact is_step_det ctx (st := st1) (st' := st1.atMode 26 in1 cat1 q1 tr1) (ex := ex1)
        (ex' := ex26') (by simp [isKMPSExtSolverMode, st1])
        (fun b => by
          rw [isSolveStep_mode28_done rfl (by simp [ex1, htEx]) (by simp [ex1, hph])]
          simp [st1, ex1, ex26', hph, huEx, hv, huv, KMPSState.atMode])
        hB1 hEx1 hcat1 rfl rfl
        (ih (u + 1) (by omega) (st1.atMode 26 in1 cat1 q1 tr1) ex26' hin1 hsb hp hoff his rfl rfl
          rfl hcat1 (hB1.with_head_mode (by omega))
          { hEx1 with seen := hseB, u := (Nat.succ_le_of_lt huLt).trans hKB } hph htEx
          hrCur hrNext hv rfl hseNext
          (fun _ => ⟨uFin, huR, by simp [uFin], .inl (Fin.ext huv)⟩) (fun _ _ => rfl))
    · let ex18 : ISExtra := { ex1 with seen := ex.seen + 1, qryTag := 2 }
      have hEx18 : ex18.Bounded B :=
        { hEx1 with seen := hseB, qryTag := (by decide : 2 ≤ 64).trans h64 }
      obtain ⟨in27, cat27, q27, tr27, hin27, hcat27, hval27, hrQ, _, hB27⟩ :=
        is_querySub ctx uFin v st1 ex1 ex18 hin1 hp hoff rfl rfl hcat1 hB1 hEx1 hEx18
          (by simp [isKMPSExtSolverMode, st1])
          (fun b => by
            rw [isSolveStep_mode28_done rfl (by simp [ex1, htEx]) (by simp [ex1, hph])]
            simp [st1, ex1, ex18, hph, huEx, hv, huv, uFin])
      refine hrQ.bind fun _ hEq => hEq ▸ ?_
      let ex26' : ISExtra := { ex18 with found := ex.found || decide (0 < q27.val), u := u + 1 }
      exact is_step_det ctx (st := st1.atMode 27 in27 cat27 q27 tr27)
        (st' := st1.atMode 26 in27 cat27 q27 tr27) (ex := ex18) (ex' := ex26')
        (by simp [isKMPSExtSolverMode, st1])
        (fun b => by
          simp [isSolveStep_mode27_tag2, st1, ex18, ex1, ex26', huEx, KMPSState.atMode])
        hB27 hEx18 hcat27 rfl rfl
        (ih (u + 1) (by omega) (st1.atMode 26 in27 cat27 q27 tr27) ex26' hin27 hsb hp hoff his
          rfl rfl rfl hcat27 (hB27.with_head_mode (by omega))
          { hEx18 with u := (Nat.succ_le_of_lt huLt).trans hKB } hph htEx hrCur hrNext
          hv rfl hseNext
          (fun hf => (Bool.or_eq_true_iff.mp hf).elim
            (fun hf' => (hfSound hf').imp fun _ hx => ⟨hx.1, Nat.lt_succ_of_lt hx.2.1, hx.2.2⟩)
            (fun hq => ⟨uFin, huR, by simp [uFin], .inr (hval27 ▸ of_decide_eq_true hq)⟩))
          (fun hseEq ⟨x, hxR, hxu, hxv⟩ => by
            by_cases hxu' : x.val < u
            · simp [ex26', hfComp (seen_eq_filter_of_succ R huLt huR hseEq) ⟨x, hxR, hxu', hxv⟩]
            · exact ((Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp hxu) (Nat.not_lt.mp hxu')) :
                  x = uFin) ▸ hxv).elim
                (fun hEqV => absurd (congrArg Fin.val hEqV) huv)
                (fun hpos => by simp [ex26', hval27, hpos])))

/-- Existential completeness of the `mode 26` inner `u`-loop up to cutoff `u ≤ K`: guessing
`b = decide (j ∈ R_t)` and feeding valid paths reaches `mode 26` with exact prefix count `seen` and
`found = decide (∃ x ∈ R_t, x < u ∧ (x = v ∨ 0 < C x v))`. -/
private theorem is_inner_complete {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {w cat : List Bool} {s' c B L : ℕ} {p : KMPSParams} {actOff : ℕ}
    (ctx : ISCtx M eS w cat s' c B L (kmpsGenCatFactor k (Fintype.card State) * (c + 1)) p actOff)
    (iStart v : Fin p.kThr) (t : ℕ) (ht : t < p.kThr)
    (st : KMPSState) (ex : ISExtra) (hin : st.head.inPos < w.length + 2)
    (hp : st.params = p) (hoff : st.comp.actOff = actOff) (his : st.stream.iStart = iStart.val)
    (hm26 : st.head.mode = 26) (hi : st.head.inPos = st.head.tgtIn)
    (hc : st.head.catPos = st.head.tgtCat)
    (hcat : st.head.catPos ≤ kmpsGenCatFactor k (Fintype.card State) * (c + 1))
    (hB : st.Bounded B) (hEx : ex.Bounded B) (hph : ex.phase = 1) (htEx : ex.t = t)
    (hrCur : ex.rCur = (reachFinset (ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr)
      iStart t).card)
    (hv : ex.v = v.val) (hu0 : ex.u = 0) (hse0 : ex.seen = 0) (hf0 : ex.found = false)
    (u : ℕ) (hu : u ≤ p.kThr) :
    let cTot := kmpsGenCatFactor k (Fintype.card State) * (c + 1)
    let C := ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr
    let R := reachFinset C iStart t
    ∃ (in1 cat1 : ℕ) (q1 : KMPSQuery) (tr1 : KMPSTour) (ex1 : ISExtra)
      (hin1 : in1 < w.length + 2),
      cat1 ≤ cTot ∧
      let st1 := st.atMode 26 in1 cat1 q1 tr1
      NondetExists (isMach M eS) w (extCfg w st ex hin cat) (extCfg w st1 ex1 hin1 cat) ∧
      st1.Bounded B ∧ ex1.Bounded B ∧ ex1.phase = 1 ∧ ex1.t = t ∧ ex1.rCur = R.card ∧
      ex1.rNext = ex.rNext ∧ ex1.v = v.val ∧ ex1.u = u ∧
      ex1.seen = (R.filter fun x : Fin p.kThr => x.val < u).card ∧
      ex1.found = decide (∃ x ∈ R, x.val < u ∧ (x = v ∨ 0 < C x v)) := by
  classical
  intro cTot C R
  have hKB : p.kThr ≤ B := le_trans (Nat.le_mul_of_pos_left _ (by decide)) ctx.hp.two_kThr_le_B
  have h64 := ctx.hp.sixtyfour_le_B
  induction u with
  | zero =>
    have hstEq := st.with_head_eq_self hm26 hi hc
    refine ⟨st.head.inPos, st.head.catPos, st.query, st.tour, ex, hin, hcat, ?_,
      hstEq.symm ▸ hB, hEx, hph, htEx, hrCur, rfl, hv, hu0, by simp [hse0], by simp [hf0]⟩
    rw [extCfg_congr_state hstEq ex hin hin cat]
    exact .refl _
  | succ u ih =>
    obtain ⟨in1, cat1, q1, tr1, ex1, hin1, hcat1, hr1, hB1, hEx1, hph1, ht1, hrC1, hrN1, hv1,
      hu1, hse1, hf1⟩ := ih (by omega)
    let st1 := st.atMode 26 in1 cat1 q1 tr1
    have huLt : u < p.kThr := hu
    let uFin : Fin p.kThr := ⟨u, huLt⟩
    have hcard := card_filter_lt_succ R huLt
    by_cases huR : uFin ∈ R
    · let st28 := { st1 with head := { st1.head with mode := 28 } }
      let ex28 : ISExtra := { ex1 with wCur := iStart.val, wStep := 0 }
      have hrTo28 : NondetExists (isMach M eS) w (extCfg w st1 ex1 hin1 cat)
          (extCfg w st28 ex28 hin1 cat) :=
        .single true (is_step_eq true (by simp [isKMPSExtSolverMode, st1])
          (by simp [isSolveStep_mode26, st1, hp, hu1, huLt, st28, ex28, his, KMPSState.atMode]))
      obtain ⟨in2, cat2, q2, tr2, gv2, gb2, qt2, hin2, hcat2, hrP, hB2, hEx2⟩ :=
        is_path_complete ctx iStart uFin t ht.le huR st28 ex28 hin1 hp hoff rfl rfl rfl hcat1
          (hB1.with_head_mode (by omega))
          { hEx1 with wCur := iStart.isLt.le.trans hKB, wStep := Nat.zero_le _ } ht1 rfl rfl
      let st2 := st28.atMode 28 in2 cat2 q2 tr2
      let ex2 : ISExtra :=
        { ex28 with wCur := u, wStep := t, guessVal := gv2, guessBit := gb2, qryTag := qt2 }
      have hseNext : ex1.seen + 1 = (R.filter fun x : Fin p.kThr => x.val < u + 1).card := by
        rw [hcard, hse1]
        simp [uFin, huR]
      have hseB : ex1.seen + 1 ≤ B :=
        hseNext ▸ (Finset.card_le_univ _).trans (by simpa using hKB)
      by_cases huv : u = v.val
      · let ex26' : ISExtra := { ex2 with seen := ex1.seen + 1, found := true, u := u + 1 }
        refine ⟨in2, cat2, q2, tr2, ex26', hin2, hcat2, ((hr1.trans hrTo28).trans hrP).trans
          (.single false (is_step_eq false (by simp [isKMPSExtSolverMode]) (by
            rw [isSolveStep_mode28_done rfl (by simp [ex28, ht1]) (by simp [ex28, hph1])]
            simp [st28, st1, ex2, ex28, ex26', hph1, hu1, hv1, huv, uFin, KMPSState.atMode]))),
          hB2.with_head_mode (by omega),
          { hEx2 with seen := hseB, u := hu.trans hKB }, hph1, ht1, hrC1, hrN1, hv1, rfl, hseNext,
          (decide_eq_true ⟨uFin, huR, by simp [uFin], .inl (Fin.ext huv)⟩).symm⟩
      · let ex18 : ISExtra := { ex2 with seen := ex1.seen + 1, qryTag := 2 }
        have hEx18 : ex18.Bounded B :=
          { hEx2 with seen := hseB, qryTag := (by decide : 2 ≤ 64).trans h64 }
        obtain ⟨in27, cat27, q27, tr27, hin27, hcat27, hval27, _, hrQ, hB27⟩ :=
          is_querySub ctx uFin v st2 ex2 ex18 hin2 hp hoff rfl rfl hcat2 hB2 hEx2 hEx18
            (by simp [isKMPSExtSolverMode, st2])
            (fun b => by
              rw [isSolveStep_mode28_done rfl (by simp [ex2, ex28, ht1])
                (by simp [ex2, ex28, hph1])]
              simp [st2, ex2, ex28, ex18, hph1, hu1, hv1, huv, uFin])
        let st27 := st2.atMode 27 in27 cat27 q27 tr27
        let ex26' : ISExtra :=
          { ex18 with found := ex1.found || decide (0 < q27.val), u := u + 1 }
        have hfEq : ex26'.found = decide (∃ x ∈ R, x.val < u + 1 ∧ (x = v ∨ 0 < C x v)) := by
          apply Bool.eq_iff_iff.mpr
          simp only [ex26', hf1, hval27, Bool.or_eq_true, decide_eq_true_eq]
          refine ⟨fun h => h.elim (fun ⟨x, hxR, hxu, hxv⟩ => ⟨x, hxR, by omega, hxv⟩)
            (fun hpos => ⟨uFin, huR, by simp [uFin], .inr hpos⟩), fun ⟨x, hxR, hxu, hxv⟩ => ?_⟩
          by_cases hlt : x.val < u
          · exact .inl ⟨x, hxR, hlt, hxv⟩
          · exact ((Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp hxu) (Nat.not_lt.mp hlt)) :
                x = uFin) ▸ hxv).elim
              (fun hEqV => absurd (congrArg Fin.val hEqV) huv) .inr
        exact ⟨in27, cat27, q27, tr27, ex26', hin27, hcat27,
          (((hr1.trans hrTo28).trans hrP).trans hrQ).trans
            (.single false (is_step_eq false (by simp [isKMPSExtSolverMode])
              (by simp [isSolveStep_mode27_tag2, st2, st28, st1, ex18, ex2, ex28,
                ex26', hu1, KMPSState.atMode]))),
          hB27.with_head_mode (by omega), { hEx18 with u := hu.trans hKB },
          hph1, ht1, hrC1, hrN1, hv1, rfl, hseNext, hfEq⟩
    · let ex2 : ISExtra := { ex1 with u := u + 1 }
      have hfEq : ex1.found = decide (∃ x ∈ R, x.val < u + 1 ∧ (x = v ∨ 0 < C x v)) := by
        rw [hf1]
        refine decide_eq_decide.mpr ⟨fun ⟨x, hxR, hxu, hxv⟩ => ⟨x, hxR, by omega, hxv⟩,
          fun ⟨x, hxR, hxu, hxv⟩ => ⟨x, hxR, ?_, hxv⟩⟩
        by_contra hge
        exact huR ((Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp hxu) (Nat.not_lt.mp hge)) :
          x = uFin) ▸ hxR)
      exact ⟨in1, cat1, q1, tr1, ex2, hin1, hcat1, hr1.trans (.single false
        (is_step_eq false (by simp [isKMPSExtSolverMode])
          (by simp [isSolveStep_mode26, ex2, hp, hu1, huLt, KMPSState.atMode]))),
        hB1, { hEx1 with u := hu.trans hKB }, hph1, ht1, hrC1, hrN1, hv1, rfl,
        by
          dsimp only [ex2]
          rw [hcard, hse1]
          simp [uFin, huR], hfEq⟩

/-- Universal soundness and existential completeness of one outer `t`-stage (`v` to `K` at
`mode 25` with `v + rem = K`), computing `|R_{t+1}|` from `|R_t|`. -/
private theorem is_vLoop {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {w cat : List Bool} {s' c B L : ℕ} {p : KMPSParams} {actOff : ℕ}
    (ctx : ISCtx M eS w cat s' c B L (kmpsGenCatFactor k (Fintype.card State) * (c + 1)) p actOff)
    (st36 : KMPSState) (iStart : Fin p.kThr) (t : ℕ) (ht : t < p.kThr)
    (rem v : ℕ) (hv : v + rem = p.kThr)
    (st : KMPSState) (ex : ISExtra) (hin : st.head.inPos < w.length + 2)
    (hsb : SameBase st36 st) (hp : st.params = p) (hoff : st.comp.actOff = actOff)
    (his : st.stream.iStart = iStart.val) (hm25 : st.head.mode = 25)
    (hi : st.head.inPos = st.head.tgtIn) (hc : st.head.catPos = st.head.tgtCat)
    (hcat : st.head.catPos ≤ kmpsGenCatFactor k (Fintype.card State) * (c + 1))
    (hB : st.Bounded B) (hEx : ex.Bounded B) (hph : ex.phase = 1) (htEx : ex.t = t)
    (hrCur : ex.rCur = (reachFinset (ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr)
      iStart t).card)
    (hrN : ex.rNext = ((reachFinset (ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr)
      iStart (t + 1)).filter fun x : Fin p.kThr => x.val < v).card)
    (hvEx : ex.v = v) :
    let cTot := kmpsGenCatFactor k (Fintype.card State) * (c + 1)
    let C := ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr
    let Post (cfg : CatalyticStepCfg (KMPSState × ISExtra) w) : Prop :=
      ∃ (in2 cat2 : ℕ) (q2 : KMPSQuery) (tr2 : KMPSTour) (ex2 : ISExtra)
        (hin2 : in2 < w.length + 2),
        cat2 ≤ cTot ∧
        let st' := st.atMode 25 in2 cat2 q2 tr2
        cfg = extCfg w st' ex2 hin2 cat ∧ st'.Bounded B ∧ ex2.Bounded B ∧
        ex2.phase = 1 ∧ ex2.t = t + 1 ∧ ex2.rCur = (reachFinset C iStart (t + 1)).card ∧
        ex2.rNext = 0 ∧ ex2.v = 0
    NondetReaches (encProd eKMPSState eISExtra) (isMach M eS) w L cTot
      (fun cfg => Exit51 ctx st36 (fun tb a => tb = true ∧ a = false) cfg ∨ Post cfg)
      (extCfg w st ex hin cat) ∧
    ∃ c2, Post c2 ∧ NondetExists (isMach M eS) w (extCfg w st ex hin cat) c2 := by
  intro cTot C Post
  let R := reachFinset C iStart t
  let R1 := reachFinset C iStart (t + 1)
  have hKB : p.kThr ≤ B := le_trans (Nat.le_mul_of_pos_left _ (by decide)) ctx.hp.two_kThr_le_B
  have h64 := ctx.hp.sixtyfour_le_B
  induction rem generalizing v st ex with
  | zero =>
    have hvK : v = p.kThr := by omega
    have hfilt : R1.filter (fun x : Fin p.kThr => x.val < v) = R1 :=
      Finset.filter_true_of_mem fun x _ => hvK ▸ x.isLt
    let exN : ISExtra := { ex with t := t + 1, rCur := ex.rNext, rNext := 0, v := 0 }
    have hstEq := st.with_head_eq_self hm25 hi hc
    have hPost : Post (extCfg w st exN hin cat) :=
      ⟨st.head.inPos, st.head.catPos, st.query, st.tour, exN, hin, hcat,
        (extCfg_congr_state hstEq exN hin hin cat).symm, hstEq.symm ▸ hB,
        { hEx with
          t := (Nat.succ_le_of_lt ht).trans hKB,
          rCur := hEx.rNext, rNext := Nat.zero_le _, v := Nat.zero_le _ },
        hph, rfl, hrN.trans (congrArg Finset.card hfilt), rfl, rfl⟩
    have hsol : isKMPSExtSolverMode st = true := by simp [isKMPSExtSolverMode, hi, hc, hm25]
    have hstep : ∀ b, isSolveStep ⟨(st, ex), inputSymAt w ⟨st.head.inPos, hin⟩,
        catalyticTape cat (st.head.catPos : ℤ)⟩ b = .cont (st, exN) .stay false .stay :=
      fun b => by simp [isSolveStep_mode25, hm25, hp, htEx, ht, hvEx, hvK, exN]
    exact ⟨is_step_det ctx hsol hstep hB hEx hcat rfl rfl (.done (.inr hPost)),
      _, hPost, .single false (is_step_eq false hsol (hstep false))⟩
  | succ rem ih =>
    have hvLt : v < p.kThr := by omega
    let vFin : Fin p.kThr := ⟨v, hvLt⟩
    have hcard := card_filter_lt_succ R1 hvLt
    have hrNle : ex.rNext ≤ v := hrN ▸ card_filter_lt_le R1 v
    let st26 := { st with head := { st.head with mode := 26 } }
    let ex26 : ISExtra := { ex with u := 0, seen := 0, found := false }
    have hEx26 : ex26.Bounded B := { hEx with u := Nat.zero_le _, seen := Nat.zero_le _ }
    have hsol : isKMPSExtSolverMode st = true := by simp [isKMPSExtSolverMode, hi, hc, hm25]
    have hstep : ∀ b, isSolveStep ⟨(st, ex), inputSymAt w ⟨st.head.inPos, hin⟩,
        catalyticTape cat (st.head.catPos : ℤ)⟩ b = .cont (st26, ex26) .stay false .stay :=
      fun b => by simp [isSolveStep_mode25, hm25, hp, htEx, ht, hvEx, hvLt, st26, ex26]
    have hfiltR : R.filter (fun x : Fin p.kThr => x.val < p.kThr) = R :=
      Finset.filter_true_of_mem fun x _ => x.isLt
    constructor
    · refine is_step_det ctx hsol hstep hB hEx hcat rfl rfl ?_
      refine (is_inner_sound ctx st36 iStart vFin t ht ex.rNext hrNle p.kThr 0 (Nat.zero_add _)
        st26 ex26 hin hsb hp hoff his rfl hi hc hcat (hB.with_head_mode (by omega)) hEx26
        hph htEx hrCur rfl hvEx rfl (by simp [ex26]) (by simp [ex26])
        (fun _ ⟨x, _, hx, _⟩ => by omega)).bind fun cfg hres => ?_
      rcases hres with hAb | ⟨in2, cat2, q2, tr2, ex2, hin2, hcat2, hcfg, hB2, hEx2, hph2, ht2,
        hrC2, hrN2, hv2⟩
      · exact .done (.inl hAb)
      · rw [hcfg]
        exact (ih (v + 1) (by omega) (st26.atMode 25 in2 cat2 q2 tr2) ex2 hin2 hsb hp hoff his
          rfl rfl rfl hcat2 hB2 hEx2 hph2 ht2 hrC2 (by rw [hrN2, hrN, ← hcard]) hv2).1
    · obtain ⟨in1, cat1, q1, tr1, ex1, hin1, hcat1, hrIn, hB1, hEx1, hph1, ht1, hrC1, hrN1, hv1,
        hu1, hse1, hf1⟩ := is_inner_complete ctx iStart vFin t ht st26 ex26 hin hp hoff his rfl
          hi hc hcat (hB.with_head_mode (by omega)) hEx26 hph htEx hrCur hvEx rfl rfl rfl
          p.kThr le_rfl
      let st1 := st26.atMode 26 in1 cat1 q1 tr1
      let st25' := st.atMode 25 in1 cat1 q1 tr1
      let ex25' : ISExtra :=
        { ex1 with rNext := ex1.rNext + (if ex1.found then 1 else 0), v := ex1.v + 1 }
      have hseEq : ex1.seen = ex1.rCur := by rw [hse1, hfiltR, hrC1]
      have hfEq : (if ex1.found = true then 1 else 0) = if vFin ∈ R1 then 1 else 0 := by
        have hiff : (∃ x ∈ R, x.val < p.kThr ∧ (x = vFin ∨ 0 < C x vFin)) ↔ vFin ∈ R1 := by
          rw [mem_reachFinset_succ_iff]
          exact ⟨fun ⟨x, hx, _, h⟩ => ⟨x, hx, h⟩, fun ⟨x, hx, h⟩ => ⟨x, hx, x.isLt, h⟩⟩
        rw [hf1]
        exact if_congr (decide_eq_true_iff.trans hiff) rfl rfl
      have hrFinish : NondetExists (isMach M eS) w (extCfg w st1 ex1 hin1 cat)
          (extCfg w st25' ex25' hin1 cat) :=
        .single false (is_step_eq false (by simp [isKMPSExtSolverMode, st1])
          (by simp [isSolveStep_mode26, st1, st25', st26, ex25', hp, hu1, hseEq,
            KMPSState.atMode]))
      obtain ⟨c2, hPost2, hrRest⟩ := (ih (v + 1) (by omega) st25' ex25' hin1 hsb hp hoff his rfl
        rfl rfl hcat1 (hB1.with_head_mode (by omega))
        { hEx1 with
          rNext := (Nat.add_le_add (hrN1.trans_le hrNle)
            (by split_ifs <;> decide : (if ex1.found = true then 1 else 0) ≤ 1)).trans
            ((Nat.succ_le_of_lt hvLt).trans hKB),
          v := show ex1.v + 1 ≤ B from hv1.symm ▸ (Nat.succ_le_of_lt hvLt).trans hKB }
        hph1 ht1 hrC1 (by
          dsimp only [ex25']
          rw [hrN1, hrN, hfEq, ← hcard])
        (by simp [ex25', hv1, vFin])).2
      exact ⟨c2, hPost2,
        (((NondetExists.single false (is_step_eq false hsol (hstep false))).trans hrIn).trans
          hrFinish).trans hrRest⟩

/-! ### Final verification loop (`mode 32`) -/

/-- Universal soundness and termination of the final verification loop (`mode 32`) from cutoff `u`
with `u + rem = K`: exits via `Exit51` with `tBit = true`, and `ans = true` implies every
`u ∈ reachFinset C iStart K` has full row sum `2` and `e u = 0`. -/
private theorem is_final_sound {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {w cat : List Bool} {s' c B L : ℕ} {p : KMPSParams} {actOff : ℕ}
    (ctx : ISCtx M eS w cat s' c B L (kmpsGenCatFactor k (Fintype.card State) * (c + 1)) p actOff)
    (st36 : KMPSState) (iStart : Fin p.kThr) (rem u : ℕ) (hu : u + rem = p.kThr)
    (st : KMPSState) (ex : ISExtra) (hin : st.head.inPos < w.length + 2)
    (hsb : SameBase st36 st) (hp : st.params = p) (hoff : st.comp.actOff = actOff)
    (his : st.stream.iStart = iStart.val) (hm32 : st.head.mode = 32)
    (hi : st.head.inPos = st.head.tgtIn) (hc : st.head.catPos = st.head.tgtCat)
    (hcat : st.head.catPos ≤ kmpsGenCatFactor k (Fintype.card State) * (c + 1))
    (hB : st.Bounded B) (hEx : ex.Bounded B) (hph : ex.phase = 2) (htEx : ex.t = p.kThr)
    (hrCur : ex.rCur = (reachFinset (ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr)
      iStart p.kThr).card)
    (huEx : ex.u = u)
    (hseLe : ex.seen ≤ ((reachFinset (ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr)
      iStart p.kThr).filter fun x : Fin p.kThr => x.val < u).card)
    (hok : ex.seen = ((reachFinset (ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr)
        iStart p.kThr).filter fun x : Fin p.kThr => x.val < u).card →
      ∀ x ∈ reachFinset (ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr) iStart p.kThr,
        x.val < u →
          (∑ v : Fin p.kThr, ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr x v = 2) ∧
          ptmTreeAcceptVec M eS w s' c (catSlice cat actOff c) p.kThr x = 0) :
    let cTot := kmpsGenCatFactor k (Fintype.card State) * (c + 1)
    let C := ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr
    let e := ptmTreeAcceptVec M eS w s' c (catSlice cat actOff c) p.kThr
    NondetReaches (encProd eKMPSState eISExtra) (isMach M eS) w L cTot
      (Exit51 ctx st36 fun tb a => tb = true ∧
        (a = true → ∀ x ∈ reachFinset C iStart p.kThr, (∑ v : Fin p.kThr, C x v = 2) ∧ e x = 0))
      (extCfg w st ex hin cat) := by
  intro cTot C e
  let R := reachFinset C iStart p.kThr
  have hAbort {stA : KMPSState} {exA : ISExtra} {hinA : stA.head.inPos < w.length + 2}
      (hsbA : SameBase st36 stA) (hiA : stA.head.inPos = stA.head.tgtIn)
      (hcA : stA.head.catPos = stA.head.tgtCat) (hcatA : stA.head.catPos ≤ cTot)
      (hBA : stA.Bounded B) (hExA : exA.Bounded B) (hsolA : isKMPSExtSolverMode stA = true)
      (hstepA : ∀ b, isSolveStep ⟨(stA, exA), inputSymAt w ⟨stA.head.inPos, hinA⟩,
          catalyticTape cat (stA.head.catPos : ℤ)⟩ b = .cont ({ stA with
            head := { stA.head with mode := 51 }, comp := { stA.comp with ans := false },
            stream := { stA.stream with tBit := true } }, isInitExtra) .stay false .stay) :=
    (exit51_of_step ctx false true hsbA hiA hcA hcatA hBA hExA hsolA
      (P := fun tb a => tb = true ∧ (a = true → ∀ x ∈ R, (∑ v : Fin p.kThr, C x v = 2) ∧ e x = 0))
      ⟨rfl, fun h => by cases h⟩ hstepA).1
  have hKB : p.kThr ≤ B := le_trans (Nat.le_mul_of_pos_left _ (by decide)) ctx.hp.two_kThr_le_B
  have h64 := ctx.hp.sixtyfour_le_B
  induction rem generalizing u st ex with
  | zero =>
    have huK : u = p.kThr := by omega
    have hfilt : R.filter (fun x : Fin p.kThr => x.val < u) = R :=
      Finset.filter_true_of_mem fun x _ => huK ▸ x.isLt
    have hsol : isKMPSExtSolverMode st = true := by simp [isKMPSExtSolverMode, hi, hc, hm32]
    by_cases hseEq : ex.seen = ex.rCur
    · exact (exit51_of_step ctx true true hsb hi hc hcat hB hEx hsol
        ⟨rfl, fun _ x hx => hok (by rw [hfilt, hseEq, hrCur]) x hx (huK ▸ x.isLt)⟩
        (fun b => by simp [isSolveStep_mode32, hm32, hp, huEx, huK, hseEq])).1
    · exact hAbort hsb hi hc hcat hB hEx hsol
        (fun b => by simp [isSolveStep_mode32, hm32, hp, huEx, huK, hseEq])
  | succ rem ih =>
    have huLt : u < p.kThr := by omega
    let uFin : Fin p.kThr := ⟨u, huLt⟩
    refine is_uLoop_branch_sound ctx st36 iStart p.kThr le_rfl huLt st ex hin hsb hp hoff hi hc
      hcat hB hEx htEx huEx (.inr hph) hseLe
      (fun _ ⟨in2, cat2, a, tb, tr2, q2, hin2, hc2, ⟨htb, ha⟩, h1, h2⟩ =>
        ⟨in2, cat2, a, tb, tr2, q2, hin2, hc2, ⟨htb, fun h => by cases ha ▸ h⟩, h1, h2⟩)
      (by simp [isKMPSExtSolverMode, hi, hc, hm32])
      (by simp [isSolveStep_mode32, hm32, hp, huEx, huLt])
      (by simp [isSolveStep_mode32, hm32, hp, huEx, huLt, his])
      (ih (u + 1) (by omega) st _ hin hsb hp hoff his hm32 hi hc hcat hB
        { hEx with u := (Nat.succ_le_of_lt huLt).trans hKB } hph htEx hrCur rfl
        (hseLe.trans ((card_filter_lt_succ R huLt) ▸ Nat.le_add_right _ _))
        (fun hseEq x hxR hxu =>
          let hsp := skip_seen_eq_prefix R huLt hseLe hseEq
          hok hsp.2.1 x hxR (hsp.2.2 x hxR hxu)))
      fun in1 cat1 gv1 gb1 qt1 q1 tr1 hin1 hcat1 hB1 hEx1 huR hseNext hseB => ?_
    let st1 := st.atMode 28 in1 cat1 q1 tr1
    let ex1 : ISExtra :=
      { ex with wCur := u, wStep := p.kThr, guessVal := gv1, guessBit := gb1, qryTag := qt1 }
    let st31 := { st1 with head := { st1.head with mode := 31 } }
    let ex31 : ISExtra := { ex1 with seen := ex.seen + 1, v := 0, rowSum := 0 }
    obtain ⟨in2, cat2, q2, tr2, hin2, hcat2, hrSum, _, hB2, hEx2⟩ :=
      is_rowSum ctx uFin st31 ex31 hin1 hp hoff rfl rfl rfl hcat1
        (hB1.with_head_mode (by omega))
        { hEx1 with seen := hseB, v := Nat.zero_le _, rowSum := Nat.zero_le _ } huEx rfl rfl
    refine is_step_det ctx (st := st1) (st' := st31) (ex := ex1) (ex' := ex31)
      (by simp [isKMPSExtSolverMode, st1])
      (fun b => by
        rw [isSolveStep_mode28_done rfl (by simp [ex1, htEx]) (by simp [ex1, hph])]
        simp [st1, st31, ex1, ex31, hph, huEx])
      hB1 hEx1 hcat1 rfl rfl (hrSum.bind fun _ hEq => hEq ▸ ?_)
    let st2 := st31.atMode 31 in2 cat2 q2 tr2
    let ex2 : ISExtra :=
      { ex31 with v := p.kThr, rowSum := ∑ v : Fin p.kThr, C uFin v, qryTag := 1 }
    by_cases hrs2 : ∑ v : Fin p.kThr, C uFin v = 2
    · let ex18 : ISExtra := { ex2 with qryTag := 3 }
      have hEx18 : ex18.Bounded B := { hEx2 with qryTag := (by decide : 3 ≤ 64).trans h64 }
      obtain ⟨in27, cat27, q27, tr27, hin27, hcat27, hval27, hrAcc, _, hB27⟩ :=
        is_queryAccept ctx uFin st2 ex2 ex18 hin2 hp hoff rfl rfl hcat2 hB2 hEx2 hEx18
          (by simp [isKMPSExtSolverMode, st2])
          (fun b => by
            rw [isSolveStep_mode31_done rfl (by simp [st2, st31, st1, ex2, hp])
              (by simp [ex2, ex31, ex1, hph])]
            simp [st2, st31, st1, ex2, ex31, ex1, ex18, hp, huEx, hrs2, uFin])
      refine hrAcc.bind fun _ hEqA => hEqA ▸ ?_
      let st27 := st2.atMode 27 in27 cat27 q27 tr27
      by_cases hacc0 : q27.val = 0
      · exact is_step_det ctx (st := st27) (st' := st2.atMode 32 in27 cat27 q27 tr27)
          (ex := ex18) (ex' := { ex18 with u := u + 1 }) (by simp [isKMPSExtSolverMode, st27])
          (fun b => by
            simp [isSolveStep_mode27_tag3, st27, st2, ex18, ex2, ex31, ex1,
              huEx, hacc0, KMPSState.atMode])
          hB27 hEx18 hcat27 rfl rfl
          (ih (u + 1) (by omega) (st2.atMode 32 in27 cat27 q27 tr27) { ex18 with u := u + 1 }
            hin27 hsb hp hoff his rfl rfl rfl hcat27 (hB27.with_head_mode (by omega))
            { hEx18 with u := (Nat.succ_le_of_lt huLt).trans hKB } hph htEx hrCur rfl hseNext
            (fun hseEq x hxR hxu => by
              by_cases hlt : x.val < u
              · exact hok (seen_eq_filter_of_succ R huLt huR hseEq) x hxR hlt
              · exact (Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp hxu) (Nat.not_lt.mp hlt)) :
                  x = uFin) ▸ ⟨hrs2, hval27 ▸ hacc0⟩))
      · exact hAbort hsb rfl rfl hcat27 hB27 hEx18 (by simp [isKMPSExtSolverMode])
          (fun b => by simp [isSolveStep_mode27_tag3, ex18, hacc0, KMPSState.atMode])
    · exact hAbort hsb rfl rfl hcat2 hB2 hEx2 (by simp [isKMPSExtSolverMode])
        (fun b => by
          rw [isSolveStep_mode31_done rfl (by simp [st31, st1, hp])
            (by simp [ex31, ex1, hph])]
          simp [hrs2, C])

/-- Existential completeness of the final verification loop (`mode 32`) from cutoff `u` with
`u + rem = K`: whenever every `x ∈ reachFinset C iStart K` has full row sum `2` and `e x = 0`,
there exists a nondeterministic path reaching `Exit51 (tBit = true ∧ ans = true)`. -/
private theorem is_final_complete {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {w cat : List Bool} {s' c B L : ℕ} {p : KMPSParams} {actOff : ℕ}
    (ctx : ISCtx M eS w cat s' c B L (kmpsGenCatFactor k (Fintype.card State) * (c + 1)) p actOff)
    (st36 : KMPSState) (iStart : Fin p.kThr)
    (hGood : ∀ x ∈ reachFinset (ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr)
        iStart p.kThr,
      (∑ v : Fin p.kThr, ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr x v = 2) ∧
      ptmTreeAcceptVec M eS w s' c (catSlice cat actOff c) p.kThr x = 0)
    (rem u : ℕ) (hu : u + rem = p.kThr)
    (st : KMPSState) (ex : ISExtra) (hin : st.head.inPos < w.length + 2)
    (hsb : SameBase st36 st) (hp : st.params = p) (hoff : st.comp.actOff = actOff)
    (his : st.stream.iStart = iStart.val) (hm32 : st.head.mode = 32)
    (hi : st.head.inPos = st.head.tgtIn) (hc : st.head.catPos = st.head.tgtCat)
    (hcat : st.head.catPos ≤ kmpsGenCatFactor k (Fintype.card State) * (c + 1))
    (hB : st.Bounded B) (hEx : ex.Bounded B) (hph : ex.phase = 2) (htEx : ex.t = p.kThr)
    (hrCur : ex.rCur = (reachFinset (ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr)
      iStart p.kThr).card)
    (huEx : ex.u = u)
    (hseEq : ex.seen = ((reachFinset (ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr)
      iStart p.kThr).filter fun x : Fin p.kThr => x.val < u).card) :
    ∃ c51, Exit51 ctx st36 (fun tb a => tb = true ∧ a = true) c51 ∧
      NondetExists (isMach M eS) w (extCfg w st ex hin cat) c51 := by
  let C := ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr
  let R := reachFinset C iStart p.kThr
  have hKB : p.kThr ≤ B := by have := ctx.hp.two_kThr_le_B; omega
  have h64 : 64 ≤ B := ctx.hp.sixtyfour_le_B
  induction rem generalizing u st ex with
  | zero =>
    have huK : u = p.kThr := by omega
    have hfilt : R.filter (fun x : Fin p.kThr => x.val < u) = R :=
      Finset.filter_true_of_mem fun x _ => by omega
    have hseEq' : ex.seen = ex.rCur := by rw [hseEq, hfilt, hrCur]
    exact (exit51_of_step ctx true true hsb hi hc hcat hB hEx
      (by simp [isKMPSExtSolverMode, hi, hc, hm32]) ⟨rfl, rfl⟩
      (fun b => by rw [isSolveStep_mode32 hm32]; simp [hp, huEx, huK, hseEq'])).2
  | succ rem ih =>
    have huLt : u < p.kThr := by omega
    let uFin : Fin p.kThr := ⟨u, huLt⟩
    have hcard := card_filter_lt_succ R huLt
    have hsol : isKMPSExtSolverMode st = true := by simp [isKMPSExtSolverMode, hi, hc, hm32]
    by_cases huR : uFin ∈ R
    · obtain ⟨hrs2, hacc0⟩ := hGood uFin huR
      let st28 := { st with head := { st.head with mode := 28 } }
      let exT : ISExtra := { ex with wCur := iStart.val, wStep := 0 }
      have hrTo28 : NondetExists (isMach M eS) w (extCfg w st ex hin cat)
          (extCfg w st28 exT hin cat) :=
        .single true (is_step_eq true hsol
          (by rw [isSolveStep_mode32 hm32]; simp [hp, huEx, huLt, st28, exT, his]))
      obtain ⟨in1, cat1, q1, tr1, gv1, gb1, qt1, hin1, hcat1, hrP, hB1, hEx1⟩ :=
        is_path_complete ctx iStart uFin p.kThr le_rfl huR st28 exT hin hp hoff rfl hi hc
          hcat (hB.with_head_mode (by omega))
          { hEx with wCur := iStart.isLt.le.trans hKB, wStep := Nat.zero_le _ } htEx rfl rfl
      let st1 := st28.atMode 28 in1 cat1 q1 tr1
      let ex1 : ISExtra :=
        { exT with wCur := u, wStep := p.kThr, guessVal := gv1, guessBit := gb1, qryTag := qt1 }
      have hseNext : ex.seen + 1 = (R.filter fun x : Fin p.kThr => x.val < u + 1).card := by
        rw [hcard]; change _ = _ + if uFin ∈ R then 1 else 0
        simp only [huR, hseEq, ↓reduceIte, R, C]
      have hseB : ex.seen + 1 ≤ B :=
        hseNext ▸ (Finset.card_le_univ _).trans (by simpa using hKB)
      let st31 := { st1 with head := { st1.head with mode := 31 } }
      let ex31 : ISExtra := { ex1 with seen := ex.seen + 1, v := 0, rowSum := 0 }
      have hrTo31 : NondetExists (isMach M eS) w (extCfg w st1 ex1 hin1 cat)
          (extCfg w st31 ex31 hin1 cat) :=
        .single false (is_step_eq false (by simp [isKMPSExtSolverMode, st1])
          (by
            rw [isSolveStep_mode28_done rfl (by simp [ex1, exT, htEx]) (by simp [ex1, exT, hph])]
            simp [st1, st31, ex1, exT, ex31, hph, huEx]))
      obtain ⟨in2, cat2, q2, tr2, hin2, hcat2, _, hrSum, hB2, hEx2⟩ :=
        is_rowSum ctx uFin st31 ex31 hin1 hp hoff rfl rfl rfl hcat1
          (hB1.with_head_mode (by omega))
          { hEx1 with seen := hseB, v := Nat.zero_le _, rowSum := Nat.zero_le _ } huEx rfl rfl
      let st2 := st31.atMode 31 in2 cat2 q2 tr2
      let ex2 : ISExtra :=
        { ex31 with v := p.kThr, rowSum := ∑ v : Fin p.kThr, C uFin v, qryTag := 1 }
      let ex18 : ISExtra := { ex2 with qryTag := 3 }
      obtain ⟨in27, cat27, q27, tr27, hin27, hcat27, hval27, _, hrAcc, hB27⟩ :=
        is_queryAccept ctx uFin st2 ex2 ex18 hin2 hp hoff rfl rfl hcat2 hB2 hEx2
          { hEx2 with qryTag := by dsimp only [ex18]; omega }
          (by simp [isKMPSExtSolverMode, st2])
          (fun b => by
            rw [isSolveStep_mode31_done rfl (by simp [st2, st31, st1, st28, ex2, hp])
              (by simp [ex2, ex31, ex1, exT, hph])]
            simp [st2, st31, st1, st28, ex2, ex31, ex1, exT, ex18, hp, huEx, hrs2, uFin, C])
      let st27 := st2.atMode 27 in27 cat27 q27 tr27
      let st32' := st2.atMode 32 in27 cat27 q27 tr27
      let ex32' : ISExtra := { ex18 with u := u + 1 }
      have hrBack : NondetExists (isMach M eS) w (extCfg w st27 ex18 hin27 cat)
          (extCfg w st32' ex32' hin27 cat) :=
        .single false (is_step_eq false (by simp [isKMPSExtSolverMode, st27])
          (by
            rw [isSolveStep_mode27_tag3 rfl rfl]
            simp [st27, st32', st2, ex18, ex2, ex31, ex1, exT, ex32', huEx,
              hval27.trans hacc0, KMPSState.atMode]))
      obtain ⟨c51, h51, hrRest⟩ := ih (u + 1) (by omega) st32' ex32' hin27 hsb hp hoff his
        rfl rfl rfl hcat27 (hB27.with_head_mode (by omega))
        { hEx2 with
          u := by dsimp only [ex32']; omega,
          qryTag := by dsimp only [ex32', ex18]; omega } hph htEx hrCur rfl hseNext
      exact ⟨c51, h51, (((((hrTo28.trans hrP).trans hrTo31).trans hrSum).trans hrAcc).trans
        hrBack).trans hrRest⟩
    · let exF : ISExtra := { ex with u := u + 1 }
      have hrSkip : NondetExists (isMach M eS) w (extCfg w st ex hin cat)
          (extCfg w st exF hin cat) :=
        .single false (is_step_eq false hsol
          (by rw [isSolveStep_mode32 hm32]; simp [hp, huEx, huLt, exF]))
      have hseNext : ex.seen = (R.filter fun x : Fin p.kThr => x.val < u + 1).card := by
        rw [hcard]; change _ = _ + if uFin ∈ R then 1 else 0
        simp only [huR, hseEq, ↓reduceIte, add_zero, R, C]
      obtain ⟨c51, h51, hrRest⟩ := ih (u + 1) (by omega) st exF hin hsb hp hoff his hm32 hi hc hcat
        hB { hEx with u := by dsimp only [exF]; omega } hph htEx hrCur rfl hseNext
      exact ⟨c51, h51, hrSkip.trans hrRest⟩

/-! ### Complete small-tree solver (`mode 36 → 51`) -/

/-- Complete two-branch Immerman–Szelepcsényi small-tree solver from aligned `mode 36`:
universally terminates in `Exit51`, sets `tBit = false` only on a verified escape vertex, sets
`ans = true` only when every reachable vertex has row sum `2` and `e u = 0`, and has witnessing
nondeterministic paths for both the escape and good-certificate cases. -/
private theorem is_solve_mode36 {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {w cat : List Bool} {s' c B L : ℕ} {p : KMPSParams} {actOff : ℕ}
    (ctx : ISCtx M eS w cat s' c B L (kmpsGenCatFactor k (Fintype.card State) * (c + 1)) p actOff)
    (iStart : Fin p.kThr) (st36 : KMPSState) (hin36 : st36.head.inPos < w.length + 2)
    (hp : st36.params = p) (hoff : st36.comp.actOff = actOff)
    (his : st36.stream.iStart = iStart.val)
    (hm36 : st36.head.mode = 36) (hi : st36.head.inPos = st36.head.tgtIn)
    (hc : st36.head.catPos = st36.head.tgtCat)
    (hcat : st36.head.catPos ≤ kmpsGenCatFactor k (Fintype.card State) * (c + 1))
    (hB : st36.Bounded B) :
    let cTot := kmpsGenCatFactor k (Fintype.card State) * (c + 1)
    let C := ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr
    let e := ptmTreeAcceptVec M eS w s' c (catSlice cat actOff c) p.kThr
    let Good : Prop := ∀ u ∈ reachFinset C iStart p.kThr, (∑ v : Fin p.kThr, C u v = 2) ∧ e u = 0
    let Esc : Prop := ∃ u ∈ reachFinset C iStart p.kThr, ∑ v : Fin p.kThr, C u v < 2
    NondetReaches (encProd eKMPSState eISExtra) (isMach M eS) w L cTot
      (Exit51 ctx st36 fun tb a => (tb = false → Esc ∧ a = false) ∧ (a = true → tb = true ∧ Good))
      (extCfg w st36 isInitExtra hin36 cat) ∧
    (Esc → ∃ c51, Exit51 ctx st36 (fun tb a => tb = false ∧ a = false) c51 ∧
      NondetExists (isMach M eS) w (extCfg w st36 isInitExtra hin36 cat) c51) ∧
    (Good → ∃ c51, Exit51 ctx st36 (fun tb a => tb = true ∧ a = true) c51 ∧
      NondetExists (isMach M eS) w (extCfg w st36 isInitExtra hin36 cat) c51) := by
  intro cTot C e Good Esc
  have hKB : p.kThr ≤ B := by have := ctx.hp.two_kThr_le_B; omega
  have h64 : 64 ≤ B := ctx.hp.sixtyfour_le_B
  have hsol : isKMPSExtSolverMode st36 = true := by simp [isKMPSExtSolverMode, hi, hc, hm36]
  let st28 := { st36 with head := { st36.head with mode := 28 } }
  let exF : ISExtra := { isInitExtra with phase := 0, t := p.kThr, wCur := iStart.val, wStep := 0 }
  let st25 := { st36 with head := { st36.head with mode := 25 } }
  let exT : ISExtra :=
    { isInitExtra with
      phase := 1, t := 0, rCur := 1, rNext := 0, v := 0, u := 0, seen := 0, found := false }
  have hstepF : isSolveStep ⟨(st36, isInitExtra), inputSymAt w ⟨st36.head.inPos, hin36⟩,
      catalyticTape cat (st36.head.catPos : ℤ)⟩ false = .cont (st28, exF) .stay false .stay := by
    rw [isSolveStep_mode36 hm36]; simp [hp, his, st28, exF]
  have hstepT : isSolveStep ⟨(st36, isInitExtra), inputSymAt w ⟨st36.head.inPos, hin36⟩,
      catalyticTape cat (st36.head.catPos : ℤ)⟩ true = .cont (st25, exT) .stay false .stay := by
    rw [isSolveStep_mode36 hm36]; simp [st25, exT]
  obtain ⟨hEscTo, hEscEx⟩ := is_escape_branch ctx iStart st36 hin36 hp hoff hi hc hcat hB
  have htLoop : ∀ (rem t : ℕ), t + rem = p.kThr →
      ∀ (stM : KMPSState) (exM : ISExtra) (hinM : stM.head.inPos < w.length + 2),
        SameBase st36 stM → stM.params = p → stM.comp.actOff = actOff →
        stM.stream.iStart = iStart.val → stM.head.mode = 25 →
        stM.head.inPos = stM.head.tgtIn → stM.head.catPos = stM.head.tgtCat →
        stM.head.catPos ≤ cTot → stM.Bounded B → exM.Bounded B →
        exM.phase = 1 → exM.t = t → exM.rCur = (reachFinset C iStart t).card →
        exM.rNext = 0 → exM.v = 0 →
        NondetReaches (encProd eKMPSState eISExtra) (isMach M eS) w L cTot
          (Exit51 ctx st36 fun tb a => tb = true ∧ (a = true → Good))
          (extCfg w stM exM hinM cat) ∧
        (Good → ∃ c51, Exit51 ctx st36 (fun tb a => tb = true ∧ a = true) c51 ∧
          NondetExists (isMach M eS) w (extCfg w stM exM hinM cat) c51) := by
    intro rem
    induction rem with
    | zero =>
      intro t ht stM exM hinM hsbM hpM hoffM hisM hmM hiM hcM hcatM hBM hExM _ htM hrCM _ _
      have htK : t = p.kThr := by omega
      let st32 := { stM with head := { stM.head with mode := 32 } }
      let ex32 : ISExtra := { exM with phase := 2, u := 0, seen := 0 }
      have hEx32 : ex32.Bounded B :=
        { hExM with
          phase := by dsimp only [ex32]; omega, u := Nat.zero_le _, seen := Nat.zero_le _ }
      have hsolM : isKMPSExtSolverMode stM = true := by simp [isKMPSExtSolverMode, hiM, hcM, hmM]
      have hst : ∀ b, isSolveStep ⟨(stM, exM), inputSymAt w ⟨stM.head.inPos, hinM⟩,
          catalyticTape cat (stM.head.catPos : ℤ)⟩ b = .cont (st32, ex32) .stay false .stay :=
        fun b => by rw [isSolveStep_mode25 hmM]; simp [hpM, htM, htK, st32, ex32]
      have hrCM' : ex32.rCur = (reachFinset C iStart p.kThr).card := by
        dsimp only [ex32]
        exact hrCM.trans (congrArg (fun m => (reachFinset C iStart m).card) htK)
      have hFinTo := is_final_sound ctx st36 iStart p.kThr 0 (Nat.zero_add _) st32 ex32 hinM hsbM
        hpM hoffM hisM rfl hiM hcM hcatM (hBM.with_head_mode (by omega)) hEx32 rfl
        (htM.trans htK) hrCM' rfl (by simp [ex32]) (fun _ x _ hx => by omega)
      exact ⟨is_step_det ctx hsolM hst hBM hExM hcatM rfl rfl hFinTo, fun hG =>
        let ⟨c51, h51, hr51⟩ := is_final_complete ctx st36 iStart hG p.kThr 0 (Nat.zero_add _)
          st32 ex32 hinM hsbM hpM hoffM hisM rfl hiM hcM hcatM (hBM.with_head_mode (by omega))
          hEx32 rfl (htM.trans htK) hrCM' rfl (by simp [ex32])
        ⟨c51, h51,
          (NondetExists.single false (is_step_eq false hsolM (hst false))).trans hr51⟩⟩
    | succ rem ih =>
      intro t ht stM exM hinM hsbM hpM hoffM hisM hmM hiM hcM hcatM hBM hExM hphM htM hrCM hrNM hvM
      obtain ⟨hVTo, cV, hVPost, hrVEx⟩ := is_vLoop ctx st36 iStart t (by omega) p.kThr 0
        (Nat.zero_add _) stM exM hinM hsbM hpM hoffM hisM hmM hiM hcM hcatM hBM hExM hphM htM hrCM
        (by simp [hrNM]) hvM
      refine ⟨hVTo.bind fun cfg hres => ?_, fun hG => ?_⟩
      · rcases hres with hAb | ⟨in2, cat2, q2, tr2, ex2, hin2, hcat2, hcfg, hB2, hEx2, hph2, ht2,
          hrC2, hrN2, hv2⟩
        · exact .done (let ⟨in2, cat2, a, tb, tr2, q2, hin2, hc2, ⟨htb, ha⟩, h1, h2⟩ := hAb
            ⟨in2, cat2, a, tb, tr2, q2, hin2, hc2, ⟨htb, fun h => by rw [ha] at h; cases h⟩,
              h1, h2⟩)
        · rw [hcfg]
          exact (ih (t + 1) (by omega) (stM.atMode 25 in2 cat2 q2 tr2) ex2 hin2 hsbM hpM hoffM
            hisM rfl rfl rfl hcat2 hB2 hEx2 hph2 ht2 hrC2 hrN2 hv2).1
      · obtain ⟨in2, cat2, q2, tr2, ex2, hin2, hcat2, hcfg, hB2, hEx2, hph2, ht2, hrC2, hrN2,
          hv2⟩ := hVPost
        obtain ⟨c51, h51, hrRest⟩ := (ih (t + 1) (by omega) (stM.atMode 25 in2 cat2 q2 tr2) ex2
          hin2 hsbM hpM hoffM hisM rfl rfl rfl hcat2 hB2 hEx2 hph2 ht2 hrC2 hrN2 hv2).2 hG
        exact ⟨c51, h51, (hcfg ▸ hrVEx).trans hrRest⟩
  obtain ⟨hISTo, hISEx⟩ := htLoop p.kThr 0 (Nat.zero_add _) st25 exT hin36
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hp hoff his rfl hi hc hcat (hB.with_head_mode (by omega))
    { isInitExtra_bounded B with
      phase := by dsimp only [exT]; omega, rCur := by dsimp only [exT]; omega }
    rfl rfl (by simp [exT, reachFinset_zero]) rfl rfl
  refine ⟨is_step_branch ctx hsol hstepF hstepT hB (isInitExtra_bounded B) hcat rfl rfl rfl rfl
      (hEscTo.weaken fun _ ⟨in2, cat2, a, tb, tr2, q2, hin2, hc2, ⟨ha, htb⟩, h1, h2⟩ =>
        ⟨in2, cat2, a, tb, tr2, q2, hin2, hc2,
          ⟨fun hf => ⟨htb hf, ha⟩, (fun ht => by rw [ha] at ht; cases ht)⟩, h1, h2⟩)
      (hISTo.weaken fun _ ⟨in2, cat2, a, tb, tr2, q2, hin2, hc2, ⟨htb, ha⟩, h1, h2⟩ =>
        ⟨in2, cat2, a, tb, tr2, q2, hin2, hc2,
          ⟨(fun hf => by rw [htb] at hf; cases hf), fun ht => ⟨htb, ha ht⟩⟩, h1, h2⟩),
    fun hEsc => let ⟨c51, h51, hr51⟩ := hEscEx hEsc
      ⟨c51, h51, (NondetExists.single false (is_step_eq false hsol hstepF)).trans hr51⟩,
    fun hGood => let ⟨c51, h51, hr51⟩ := hISEx hGood
      ⟨c51, h51, (NondetExists.single true (is_step_eq true hsol hstepT)).trans hr51⟩⟩

/-! ### Nondeterministic outer `s'`-enumeration driver and KMPS Theorem 4 -/

private theorem two_pow_dPow_le_two_kThr {k cardS n s' c ic : ℕ} :
    let p := kmpsGenParams k cardS n s' c ic
    2 ^ p.dPow ≤ 2 * p.kThr := by
  intro p
  have hge1 : 1 < p.kThr + 1 := by
    have : 0 < p.kThr := by dsimp only [p, kmpsGenParams]; exact Nat.two_pow_pos _
    omega
  have hpos : 0 < Nat.clog 2 (p.kThr + 1) := Nat.clog_pos (by decide) hge1
  have hlt : 2 ^ (Nat.clog 2 (p.kThr + 1) - 1) < p.kThr + 1 :=
    (Nat.lt_clog_iff_pow_lt (by decide)).mp (by omega)
  change 2 ^ Nat.clog 2 (p.kThr + 1) ≤ 2 * p.kThr
  rw [show Nat.clog 2 (p.kThr + 1) = (Nat.clog 2 (p.kThr + 1) - 1) + 1 by omega, pow_succ']
  omega

/-- Semantic bridge between no-escape reachability on `ptmTreeSub` and membership in `A` for a
`coCNSPACE` machine deciding `Aᶜ`. -/
private theorem coCNSPACE_good_iff {α : Type} {enc : α ↪ List Bool} {k : ℕ} {State : Type}
    [Fintype State] (ntm : MultiTapeNTM (k + 1) Bool State)
    (eS : MultiTapeNTM.ChoiceTable.ScanState (k + 1) State ≃
      Fin (Fintype.card (MultiTapeNTM.ChoiceTable.ScanState (k + 1) State)))
    {A : Set α} {s c : ℕ → ℕ}
    (hdec : DecidesCatalyticallyNTM ntm enc Aᶜ (fun a => s (enc a).length)
      (fun a => c (enc a).length))
    (a : α) {s' K : ℕ} {cat : List Bool} {actOff : ℕ}
    (hsm : ((ptmForest ntm.choiceTable eS (enc a) s' (c (enc a).length)).treeFinset
      (catSlice cat actOff (c (enc a).length))).card < K)
    {iStart : Fin K} {tStart : ℕ}
    (htStart : tStart < 2 * ((ptmForest ntm.choiceTable eS (enc a) s' (c (enc a).length)).treeFinset
      (catSlice cat actOff (c (enc a).length))).card)
    (heqStart : (ptmForest ntm.choiceTable eS (enc a) s' (c (enc a).length)).tourNext^[tStart]
        ((none, catSlice cat actOff (c (enc a).length)), true) =
      (encodeVertex eS (catalyticInitNTM ntm.choiceTable.toNTM (enc a)
        (List.ofFn (catSlice cat actOff (c (enc a).length))))
        (cleanInWindow_init _ _ _ _)
        ((DecidesCatalyticallyNTM.choiceTable_spec hdec a
          (List.ofFn (catSlice cat actOff (c (enc a).length))) (by simp)).choose_spec.1.1 []).2,
        true))
    (hcntStart : (ptmForest ntm.choiceTable eS (enc a) s' (c (enc a).length)).enterCount
        ((none, catSlice cat actOff (c (enc a).length)), true) tStart = iStart.val)
    (hnoEsc : ∀ u ∈ reachFinset (ptmTreeSub ntm.choiceTable eS (enc a) s' (c (enc a).length)
        (catSlice cat actOff (c (enc a).length)) K) iStart K,
      ∑ v : Fin K, ptmTreeSub ntm.choiceTable eS (enc a) s' (c (enc a).length)
        (catSlice cat actOff (c (enc a).length)) K u v = 2) :
    a ∈ A ↔ ∀ u ∈ reachFinset (ptmTreeSub ntm.choiceTable eS (enc a) s' (c (enc a).length)
        (catSlice cat actOff (c (enc a).length)) K) iStart K,
      ptmTreeAcceptVec ntm.choiceTable eS (enc a) s' (c (enc a).length)
        (catSlice cat actOff (c (enc a).length)) K u = 0 := by
  let C := ptmTreeSub ntm.choiceTable eS (enc a) s' (c (enc a).length)
    (catSlice cat actOff (c (enc a).length)) K
  let τAct := List.ofFn (catSlice cat actOff (c (enc a).length))
  have hτEnc : encodeCatTape (c (enc a).length) (catalyticTape τAct) =
      catSlice cat actOff (c (enc a).length) := by
    funext i; simp [encodeCatTape, catalyticTape, τAct]
  have hfull : ((C ^ K) *ᵥ fun _ => 1) iStart = 2 ^ K :=
    (stayCount_eq_full_iff_no_escape C
      (ptmTreeSub_rowSum_le_two ntm.choiceTable eS (enc a) s' (c (enc a).length)
        (catSlice cat actOff (c (enc a).length)) K) iStart le_rfl).mpr
      fun u hu => hnoEsc u ((mem_reachFinset_of_ge_iff C iStart (by omega) u).mpr hu)
  have h1 := ptmTreeMatrix_cnspace_iff ntm eS hdec a τAct (by simp [τAct])
    (by rwa [hτEnc]) le_rfl (by rwa [hτEnc]) (by rwa [hτEnc]) (by rwa [hτEnc]) (by rwa [hτEnc])
  have h2 := ptmTreeSub_accept_pos_iff_exists_reach ntm.choiceTable eS (enc a) s' (c (enc a).length)
    (catSlice cat actOff (c (enc a).length)) hsm le_rfl iStart
  dsimp only at h1 h2; rw [hτEnc] at h1
  have hnot : a ∈ A ↔ ¬ a ∈ Aᶜ := by simp
  rw [hnot, h1, h2]
  exact ⟨fun h u hu => Nat.eq_zero_of_not_pos fun hp =>
      h ⟨u, (mem_reachFinset_of_ge_iff C iStart (by omega) u).mp hu, hp⟩,
    fun h ⟨u, hu, hp⟩ => by
      have := h u ((mem_reachFinset_of_ge_iff C iStart (by omega) u).mpr hu); omega⟩

/-- Post-solver unwinding and stage exit (`mode 51 → 54 → halt / mode 2`) for `isMach`:
lifts `reaches_genSStage_finish` into both universal `NondetReaches` and existential
`NondetExists`, invoking continuation `hNext` whenever the stage advances `s' → s' + 1`. -/
private theorem is_genSStage_finish {α : Type} {enc : α ↪ List Bool} {k : ℕ} {State : Type}
    [Fintype State] (ntm : MultiTapeNTM (k + 1) Bool State)
    (eS : MultiTapeNTM.ChoiceTable.ScanState (k + 1) State ≃
      Fin (Fintype.card (MultiTapeNTM.ChoiceTable.ScanState (k + 1) State)))
    {A : Set α} {s c : ℕ → ℕ} (a : α) (τ catMid : List Bool) {s' B L in51 cat51 : ℕ}
    {ans' : Bool} {tr51 : KMPSTour} {q51 : KMPSQuery} {sr51 : KMPSStream}
    {pw51 : KMPSPow} {rp51 : KMPSRip} (st2 st33 : KMPSState) (hin51 : in51 < (enc a).length + 2)
    (hlog : Nat.log2 (enc a).length ≤ s (enc a).length) (hs' : s' ≤ s (enc a).length)
    (hsc : s (enc a).length ≤ c (enc a).length) (hc : c (enc a).length ≤ 2 ^ s (enc a).length)
    (hB : kmpsGenCatFactor k
        (Fintype.card (MultiTapeNTM.ChoiceTable.ScanState (k + 1) State)) * (c (enc a).length + 1) +
      kmpsGenRegBound k (Fintype.card (MultiTapeNTM.ChoiceTable.ScanState (k + 1) State))
        (enc a).length (s (enc a).length) (c (enc a).length) ≤ B)
    (hL : 2048 * ((encNat B).length + 1) + 1024 ≤ L)
    (hcont : KMPSUnwindCont (kmpsGenBaseMachine ntm.choiceTable eS
        (kmpsGenCatFactor k (Fintype.card (MultiTapeNTM.ChoiceTable.ScanState (k + 1) State))))
      (enc a) B (kmpsGenCatFactor k
        (Fintype.card (MultiTapeNTM.ChoiceTable.ScanState (k + 1) State)) * (c (enc a).length + 1))
      { st2 with
        head := { st2.head with mode := 40 },
        params := kmpsGenParams k
          (Fintype.card (MultiTapeNTM.ChoiceTable.ScanState (k + 1) State)) (enc a).length s'
          (c (enc a).length) (initCleanCode (k := k) eS (enc a).length s' (c (enc a).length)
            ntm.choiceTable.initial),
        comp := { st2.comp with compT := 0, actOff := 0, inBrute := false },
        tour := { st2.tour with steps := 2 * s' + 1 } }
      st33 τ catMid)
    (hcat51 : cat51 ≤ kmpsGenCatFactor k
      (Fintype.card (MultiTapeNTM.ChoiceTable.ScanState (k + 1) State)) * (c (enc a).length + 1))
    (hsTrue : s' = s (enc a).length → sr51.tBit = true)
    (hB51 : ({ st33 with
      head := { st33.head with
        mode := 51, inPos := in51, tgtIn := in51, catPos := cat51, tgtCat := cat51 },
      comp := { st33.comp with ans := ans' },
      tour := tr51, query := q51, stream := sr51, pow := pw51, rip := rp51 } : KMPSState).Bounded B)
    (hansA : ans' = true → a ∈ A)
    (hNext : s' < s (enc a).length →
      ∀ (st2' : KMPSState) (hin2' : st2'.head.inPos < (enc a).length + 2),
        st2'.head.mode = 2 → st2'.head.inPos = st2'.head.tgtIn →
        st2'.head.catPos = st2'.head.tgtCat →
        st2'.head.catPos ≤ kmpsGenCatFactor k
          (Fintype.card (MultiTapeNTM.ChoiceTable.ScanState (k + 1) State)) *
          (c (enc a).length + 1) →
        st2'.params.n = (enc a).length → st2'.params.s = s' + 1 →
        st2'.params.c = c (enc a).length → st2'.params.pow3 = 1 → st2'.tour.steps = 0 →
        st2'.Bounded B →
        let cTot := kmpsGenCatFactor k
          (Fintype.card (MultiTapeNTM.ChoiceTable.ScanState (k + 1) State)) * (c (enc a).length + 1)
        let Done (cfg : CatalyticStepCfg (KMPSState × ISExtra) (enc a)) : Prop :=
          cfg.state = none ∧ (0 ≤ cfg.catPos ∧ cfg.catPos ≤ (cTot : ℤ)) ∧
          cfg.catTape = catalyticTape τ ∧ (cfg.out = some true → a ∈ A)
        NondetReaches (encProd eKMPSState eISExtra) (isMach ntm.choiceTable eS) (enc a) L cTot
          Done (extCfg (enc a) st2' isInitExtra hin2' τ) ∧
        (a ∈ A → ∃ cEnd, cEnd.state = none ∧ cEnd.out = some true ∧
          NondetExists (isMach ntm.choiceTable eS) (enc a)
            (extCfg (enc a) st2' isInitExtra hin2' τ) cEnd)) :
    let M := ntm.choiceTable
    let cTot := kmpsGenCatFactor k
      (Fintype.card (MultiTapeNTM.ChoiceTable.ScanState (k + 1) State)) * (c (enc a).length + 1)
    let Done (cfg : CatalyticStepCfg (KMPSState × ISExtra) (enc a)) : Prop :=
      cfg.state = none ∧ (0 ≤ cfg.catPos ∧ cfg.catPos ≤ (cTot : ℤ)) ∧
      cfg.catTape = catalyticTape τ ∧ (cfg.out = some true → a ∈ A)
    let st51 : KMPSState :=
      { st33 with
        head := { st33.head with
          mode := 51, inPos := in51, tgtIn := in51, catPos := cat51, tgtCat := cat51 },
        comp := { st33.comp with ans := ans' },
        tour := tr51, query := q51, stream := sr51, pow := pw51, rip := rp51 }
    NondetReaches (encProd eKMPSState eISExtra) (isMach M eS) (enc a) L cTot Done
      (extCfg (enc a) st51 isInitExtra hin51 catMid) ∧
    ((sr51.tBit = true → ans' = true) → a ∈ A →
      ∃ cEnd, cEnd.state = none ∧ cEnd.out = some true ∧
        NondetExists (isMach M eS) (enc a)
          (extCfg (enc a) st51 isInitExtra hin51 catMid) cEnd) := by
  intro M cTot Done st51
  let cardS := Fintype.card (MultiTapeNTM.ChoiceTable.ScanState (k + 1) State)
  let base := kmpsGenBaseMachine M eS (kmpsGenCatFactor k cardS)
  let hgen := isKMPSGenLoopMachine_kmpsGenBaseMachine M eS (kmpsGenCatFactor k cardS)
  have hLift : ∀ {c₁ c₂}, KMPSGenReaches base (enc a) B cTot c₁ c₂ →
      NondetReaches (encProd eKMPSState eISExtra) (isMach M eS) (enc a) L cTot
        (· = liftExtCfg isInitExtra c₂) (liftExtCfg isInitExtra c₁) ∧
      NondetExists (isMach M eS) (enc a) (liftExtCfg isInitExtra c₁)
        (liftExtCfg isInitExtra c₂) :=
    fun h => kmpsNondetExt_ofGen isInitExtra
      (fun st hBst => (length_isState_le hBst (isInitExtra_bounded B)).trans hL) h
  constructor
  · rcases reaches_genUnwind_finish hgen hlog hs' hsc hc hB st2 st33 hin51 hcont hcat51
        (outBit := ans') (fun _ => rfl) hsTrue hB51 with
      ⟨inP, catP, hcatP, hr⟩ |
      ⟨hsLt, st2', hin2', hm2', hi2', hc2', hcp2', hn2', hs2', hcc2', hp3', hst0', hB2', hr⟩
    · exact (hLift hr).1.weaken fun _ hEq =>
        hEq ▸ ⟨rfl, ⟨Nat.cast_nonneg _, Int.ofNat_le.mpr hcatP⟩, rfl,
          fun hT => hansA (Option.some.inj hT)⟩
    · exact (hLift hr).1.bind fun _ hEq =>
        hEq ▸ (hNext hsLt st2' hin2' hm2' hi2' hc2' hcp2' hn2' hs2' hcc2' hp3' hst0' hB2').1
  · intro hok haA
    rcases reaches_genUnwind_finish hgen hlog hs' hsc hc hB st2 st33 hin51 hcont hcat51
        (outBit := true) hok hsTrue hB51 with
      ⟨_, _, _, hr⟩ |
      ⟨hsLt, st2', hin2', hm2', hi2', hc2', hcp2', hn2', hs2', hcc2', hp3', hst0', hB2', hr⟩
    · exact ⟨_, rfl, rfl, (hLift hr).2⟩
    · obtain ⟨cE, h1, h2, hrE⟩ :=
        (hNext hsLt st2' hin2' hm2' hi2' hc2' hcp2' hn2' hs2' hcc2' hp3' hst0' hB2').2 haA
      exact ⟨cE, h1, h2, (hLift hr).2.trans hrE⟩

/-- One nondeterministic `s'`-enumeration stage (`mode 2` with `params.s = s' ≤ s`) for
`isMach`: compresses, locates `iStart`, runs `is_solve_mode36`, and finishes via
`is_genSStage_finish`. -/
private theorem is_genSStage {α : Type} {enc : α ↪ List Bool} {k : ℕ} {State : Type}
    [Fintype State] (ntm : MultiTapeNTM (k + 1) Bool State)
    (eS : MultiTapeNTM.ChoiceTable.ScanState (k + 1) State ≃
      Fin (Fintype.card (MultiTapeNTM.ChoiceTable.ScanState (k + 1) State)))
    {A : Set α} {s c : ℕ → ℕ}
    (hdec : DecidesCatalyticallyNTM ntm enc Aᶜ (fun a => s (enc a).length)
      (fun a => c (enc a).length))
    (a : α) (τ : List Bool) {s' B L : ℕ}
    (hlenτ : τ.length = kmpsGenCatFactor k
      (Fintype.card (MultiTapeNTM.ChoiceTable.ScanState (k + 1) State)) * (c (enc a).length + 1))
    (hlog : Nat.log2 (enc a).length ≤ s (enc a).length) (hs' : s' ≤ s (enc a).length)
    (hsc : s (enc a).length ≤ c (enc a).length) (hc : c (enc a).length ≤ 2 ^ s (enc a).length)
    (hB : kmpsGenCatFactor k
        (Fintype.card (MultiTapeNTM.ChoiceTable.ScanState (k + 1) State)) * (c (enc a).length + 1) +
      kmpsGenRegBound k (Fintype.card (MultiTapeNTM.ChoiceTable.ScanState (k + 1) State))
        (enc a).length (s (enc a).length) (c (enc a).length) ≤ B)
    (hL : 2048 * ((encNat B).length + 1) + 1024 ≤ L)
    (hNext : s' < s (enc a).length →
      ∀ (st2' : KMPSState) (hin2' : st2'.head.inPos < (enc a).length + 2),
        st2'.head.mode = 2 → st2'.head.inPos = st2'.head.tgtIn →
        st2'.head.catPos = st2'.head.tgtCat →
        st2'.head.catPos ≤ kmpsGenCatFactor k
          (Fintype.card (MultiTapeNTM.ChoiceTable.ScanState (k + 1) State)) *
          (c (enc a).length + 1) →
        st2'.params.n = (enc a).length → st2'.params.s = s' + 1 →
        st2'.params.c = c (enc a).length → st2'.params.pow3 = 1 → st2'.tour.steps = 0 →
        st2'.Bounded B →
        let cTot := kmpsGenCatFactor k
          (Fintype.card (MultiTapeNTM.ChoiceTable.ScanState (k + 1) State)) * (c (enc a).length + 1)
        let Done (cfg : CatalyticStepCfg (KMPSState × ISExtra) (enc a)) : Prop :=
          cfg.state = none ∧ (0 ≤ cfg.catPos ∧ cfg.catPos ≤ (cTot : ℤ)) ∧
          cfg.catTape = catalyticTape τ ∧ (cfg.out = some true → a ∈ A)
        NondetReaches (encProd eKMPSState eISExtra) (isMach ntm.choiceTable eS) (enc a) L cTot
          Done (extCfg (enc a) st2' isInitExtra hin2' τ) ∧
        (a ∈ A → ∃ cEnd, cEnd.state = none ∧ cEnd.out = some true ∧
          NondetExists (isMach ntm.choiceTable eS) (enc a)
            (extCfg (enc a) st2' isInitExtra hin2' τ) cEnd))
    (st2 : KMPSState) (hin2 : st2.head.inPos < (enc a).length + 2)
    (hm2 : st2.head.mode = 2) (hi2 : st2.head.inPos = st2.head.tgtIn)
    (hc2 : st2.head.catPos = st2.head.tgtCat)
    (hcp2 : st2.head.catPos ≤ kmpsGenCatFactor k
      (Fintype.card (MultiTapeNTM.ChoiceTable.ScanState (k + 1) State)) * (c (enc a).length + 1))
    (hn2 : st2.params.n = (enc a).length) (hs2 : st2.params.s = s')
    (hcc2 : st2.params.c = c (enc a).length) (hp3 : st2.params.pow3 = 1)
    (hst0 : st2.tour.steps = 0) (hB2 : st2.Bounded B) :
    let M := ntm.choiceTable
    let cTot := kmpsGenCatFactor k
      (Fintype.card (MultiTapeNTM.ChoiceTable.ScanState (k + 1) State)) * (c (enc a).length + 1)
    let Done (cfg : CatalyticStepCfg (KMPSState × ISExtra) (enc a)) : Prop :=
      cfg.state = none ∧ (0 ≤ cfg.catPos ∧ cfg.catPos ≤ (cTot : ℤ)) ∧
      cfg.catTape = catalyticTape τ ∧ (cfg.out = some true → a ∈ A)
    NondetReaches (encProd eKMPSState eISExtra) (isMach M eS) (enc a) L cTot Done
      (extCfg (enc a) st2 isInitExtra hin2 τ) ∧
    (a ∈ A → ∃ cEnd, cEnd.state = none ∧ cEnd.out = some true ∧
      NondetExists (isMach M eS) (enc a) (extCfg (enc a) st2 isInitExtra hin2 τ) cEnd) := by
  intro M cTot Done
  let w := enc a
  let cn := c w.length
  let cardS := Fintype.card (MultiTapeNTM.ChoiceTable.ScanState (k + 1) State)
  let hgen := isKMPSGenLoopMachine_kmpsGenBaseMachine M eS (kmpsGenCatFactor k cardS)
  have hLift : ∀ {c₁ c₂},
      KMPSGenReaches (kmpsGenBaseMachine M eS (kmpsGenCatFactor k cardS)) w B cTot c₁ c₂ →
      NondetReaches (encProd eKMPSState eISExtra) (isMach M eS) w L cTot
        (· = liftExtCfg isInitExtra c₂) (liftExtCfg isInitExtra c₁) ∧
      NondetExists (isMach M eS) w (liftExtCfg isInitExtra c₁) (liftExtCfg isInitExtra c₂) :=
    fun h => kmpsNondetExt_ofGen isInitExtra
      (fun st hBst => (length_isState_le hBst (isInitExtra_bounded B)).trans hL) h
  have hBreg := (kmpsGenRegBound_le_uniform (k := k) (cardS := cardS) hlog hs' hsc hc).trans hB
  obtain ⟨hrPar, hB40⟩ := reaches_genInit_params hgen st2 hm2 hi2 hc2 hn2 hs2 hcc2 hp3 hst0
    hBreg hB2 hin2 hcp2
  have hpOk := kmpsGenParams_compOk M eS hlog hs' hsc hc hBreg le_rfl
  obtain ⟨st33, hin33, catMid, hm33, hi33, hc33, hcp33, hp33, hex33, hB33, hlenM, hsmM,
    hrComp, hcont⟩ :=
    reaches_compress_to_solve hgen.toIsKMPSCompMachine _ τ hlenτ hpOk rfl rfl rfl
      hpOk.derived.1 (fun _ hj => by simp at hj) hB40 hin2 (hi2 ▸ hin2) hcp2 (hc2 ▸ hcp2)
  have hsm33 : ((ptmForest M eS w s' cn).treeFinset
      (catSlice catMid st33.comp.actOff cn)).card < st33.params.kThr := hp33.symm ▸ hsmM
  let τAct := List.ofFn (catSlice catMid st33.comp.actOff cn)
  have hvalMid :=
    (DecidesCatalyticallyNTM.choiceTable_spec hdec a τAct (by simp [τAct, cn, w])).choose_spec.1
  have hτEnc : encodeCatTape cn (catalyticTape τAct) = catSlice catMid st33.comp.actOff cn :=
    funext fun i => by simp [encodeCatTape, catalyticTape, τAct]
  have hoffB33 := hex33.trans (by simpa only [← hp33] using hpOk.extraBase_le_B)
  have hoffC33 := hex33.trans (by simpa only [← hp33] using hpOk.extraBase_le_cTot)
  rcases reaches_genLocateInit hgen st33 hlenM (hp33.symm ▸ hpOk.toKMPSCoreParamsOk) hm33
      hoffB33 hoffC33 hsm33 hvalMid hB33 hin33 hi33 hcp33 hc33 with
    ⟨iStart, tStart, in36, cat36, tr36, hin36, hcat36, htStart, heqStart, hcntStart, hrLoc,
      hB36⟩ | ⟨hne, in51, cat51, tr51, hin51, hcat51, hrEsc, hB51⟩
  · let st36 : KMPSState :=
      { st33 with
        head := { st33.head with
          mode := 36, inPos := in36, tgtIn := in36, catPos := cat36, tgtCat := cat36 },
        tour := tr36, stream := { st33.stream with iStart := iStart.val, tBit := true } }
    have hctx : ISCtx M eS w catMid s' cn B L cTot st36.params st36.comp.actOff :=
      { hlenCat := hlenM, hp := hp33.symm ▸ hpOk.toKMPSCoreParamsOk, hsmall := hsm33,
        hoffB := hoffB33, hoffC := hoffC33,
        hdPow := hp33.symm ▸ two_pow_dPow_le_two_kThr,
        hK_le := hp33.symm ▸ kmpsGenParams_kThr_le_two_pow_dPow k cardS w.length s' cn _, hL := hL }
    let C := ptmTreeSub M eS w s' cn (catSlice catMid st36.comp.actOff cn) st36.params.kThr
    have hnoEscAtSn (hsEq : s' = s w.length) {u : Fin st36.params.kThr}
        (hu : u ∈ reachFinset C iStart st36.params.kThr) :
        ∑ v : Fin st36.params.kThr, C u v = 2 :=
      rowSum_eq_two_of_valid_reach M eS hsEq hτEnc hvalMid hsm33 htStart heqStart hcntStart hu
    obtain ⟨hrPreTo, hrPreEx⟩ := hLift ((hrPar.trans hrComp).trans hrLoc)
    obtain ⟨hSolTo, hSolEsc, hSolGood⟩ :=
      is_solve_mode36 hctx iStart st36 hin36 rfl rfl rfl rfl rfl rfl hcat36 hB36
    refine ⟨hrPreTo.bind fun _ hEq => hEq ▸ hSolTo.bind fun cfg h51 => ?_, fun haA => ?_⟩
    · obtain ⟨in51, cat51, ans', tb', tr51, q51, hin51, hcat51, ⟨hEsc, hAns⟩, hcfg, hB51⟩ := h51
      rw [hcfg]
      exact (is_genSStage_finish ntm eS a τ catMid st2 st33 hin51 hlog hs' hsc hc hB hL hcont
        hcat51 (fun hsEq => by
          cases tb' with
          | true => rfl
          | false =>
            obtain ⟨⟨u, huR, hlt2⟩, _⟩ := hEsc rfl
            have h2 := hnoEscAtSn hsEq huR
            dsimp only [C] at h2
            omega)
        hB51 (fun haT => (coCNSPACE_good_iff ntm eS hdec a hsm33 htStart heqStart hcntStart
          (fun u hu => ((hAns haT).2 u hu).1)).mpr (fun u hu => ((hAns haT).2 u hu).2)) hNext).1
    · have hExDone : ∀ {tb' a' : Bool} {c51} {P : Bool → Bool → Prop},
          Exit51 hctx st36 P c51 → (∀ tb a, P tb a → tb = tb' ∧ a = a') →
          NondetExists (isMach M eS) w (extCfg w st36 isInitExtra hin36 catMid) c51 →
          (s' = s w.length → tb' = true) → (tb' = true → a' = true) →
          ∃ cEnd, cEnd.state = none ∧ cEnd.out = some true ∧
            NondetExists (isMach M eS) w (extCfg w st2 isInitExtra hin2 τ) cEnd := by
        rintro tb' a' c51 P ⟨in51, cat51, a1, tb1, tr51, q51, hin51, hcat51, hP, rfl, hB51⟩ hEq
          hrSol htbSn haOk
        obtain ⟨rfl, rfl⟩ := hEq tb1 a1 hP
        obtain ⟨cE, h1, h2, hrF⟩ :=
          (is_genSStage_finish ntm eS a τ catMid st2 st33 hin51 hlog hs' hsc hc hB hL hcont
            hcat51 htbSn hB51 (fun _ => haA) hNext).2 haOk haA
        exact ⟨cE, h1, h2, (hrPreEx.trans hrSol).trans hrF⟩
      by_cases hnoEsc : ∀ u ∈ reachFinset C iStart st36.params.kThr,
          ∑ v : Fin st36.params.kThr, C u v = 2
      · obtain ⟨c51, h51, hrSol⟩ := hSolGood fun u hu => ⟨hnoEsc u hu,
          (coCNSPACE_good_iff ntm eS hdec a hsm33 htStart heqStart hcntStart hnoEsc).mp haA u hu⟩
        exact hExDone h51 (fun _ _ h => h) hrSol (fun _ => rfl) (fun _ => rfl)
      · push Not at hnoEsc
        obtain ⟨u, huR, hne2⟩ := hnoEsc
        have hle := ptmTreeSub_rowSum_le_two M eS w s' cn (catSlice catMid st36.comp.actOff cn)
          st36.params.kThr u
        obtain ⟨c51, h51, hrSol⟩ := hSolEsc ⟨u, huR, lt_of_le_of_ne hle hne2⟩
        exact hExDone h51 (fun _ _ h => h) hrSol
          (fun hsEq => absurd (hnoEscAtSn hsEq huR) hne2) (fun h => by cases h)
  · obtain ⟨hrPreTo, hrPreEx⟩ := hLift ((hrPar.trans hrComp).trans hrEsc)
    obtain ⟨hFTo, hFEx⟩ :=
      is_genSStage_finish ntm eS a τ catMid st2 st33 hin51 hlog hs' hsc hc hB hL hcont
        hcat51 (fun hsEq => absurd hsEq hne) hB51 (fun h => by cases h) hNext
    exact ⟨hrPreTo.bind fun _ hEq => hEq ▸ hFTo,
      fun haA => let ⟨cE, h1, h2, hrF⟩ := hFEx (fun h => by cases h) haA
        ⟨cE, h1, h2, hrPreEx.trans hrF⟩⟩

/-- End-to-end nondeterministic `s'`-enumeration driver for `isMach M eS`: universally halts
within bounded macro-steps restoring `τ` bit-for-bit on every branch, accepts only when `a ∈ A`,
and has an accepting branch whenever `a ∈ A`. -/
private theorem is_genSLoop {α : Type} {enc : α ↪ List Bool} {k : ℕ} {State : Type}
    [Fintype State] (ntm : MultiTapeNTM (k + 1) Bool State)
    (eS : MultiTapeNTM.ChoiceTable.ScanState (k + 1) State ≃
      Fin (Fintype.card (MultiTapeNTM.ChoiceTable.ScanState (k + 1) State)))
    {A : Set α} {s c : ℕ → ℕ}
    (hdec : DecidesCatalyticallyNTM ntm enc Aᶜ (fun a => s (enc a).length)
      (fun a => c (enc a).length))
    (a : α) (τ : List Bool) {B L : ℕ}
    (hlenτ : τ.length = kmpsGenCatFactor k
      (Fintype.card (MultiTapeNTM.ChoiceTable.ScanState (k + 1) State)) * (c (enc a).length + 1))
    (hlog : Nat.log2 (enc a).length ≤ s (enc a).length)
    (hsc : s (enc a).length ≤ c (enc a).length) (hc : c (enc a).length ≤ 2 ^ s (enc a).length)
    (hB : kmpsGenCatFactor k
        (Fintype.card (MultiTapeNTM.ChoiceTable.ScanState (k + 1) State)) * (c (enc a).length + 1) +
      kmpsGenRegBound k (Fintype.card (MultiTapeNTM.ChoiceTable.ScanState (k + 1) State))
        (enc a).length (s (enc a).length) (c (enc a).length) ≤ B)
    (hL : 2048 * ((encNat B).length + 1) + 1024 ≤ L) :
    let M := ntm.choiceTable
    let cTot := kmpsGenCatFactor k
      (Fintype.card (MultiTapeNTM.ChoiceTable.ScanState (k + 1) State)) * (c (enc a).length + 1)
    let Done (cfg : CatalyticStepCfg (KMPSState × ISExtra) (enc a)) : Prop :=
      cfg.state = none ∧ (0 ≤ cfg.catPos ∧ cfg.catPos ≤ (cTot : ℤ)) ∧
      cfg.catTape = catalyticTape τ ∧ (cfg.out = some true → a ∈ A)
    NondetReaches (encProd eKMPSState eISExtra) (isMach M eS) (enc a) L cTot Done
      ((isMach M eS).initCfg (enc a) τ) ∧
    (a ∈ A → ∃ cEnd, cEnd.state = none ∧ cEnd.out = some true ∧
      NondetExists (isMach M eS) (enc a) ((isMach M eS).initCfg (enc a) τ) cEnd) := by
  intro M cTot Done
  let w := enc a
  let sn := s w.length
  let cn := c w.length
  let cardS := Fintype.card (MultiTapeNTM.ChoiceTable.ScanState (k + 1) State)
  let hgen := isKMPSGenLoopMachine_kmpsGenBaseMachine M eS (kmpsGenCatFactor k cardS)
  have hiter : ∀ (rem s' : ℕ), s' ≤ sn → sn - s' = rem →
      ∀ (st2 : KMPSState) (hin2 : st2.head.inPos < w.length + 2),
        st2.head.mode = 2 → st2.head.inPos = st2.head.tgtIn → st2.head.catPos = st2.head.tgtCat →
        st2.head.catPos ≤ cTot → st2.params.n = w.length → st2.params.s = s' → st2.params.c = cn →
        st2.params.pow3 = 1 → st2.tour.steps = 0 → st2.Bounded B →
        NondetReaches (encProd eKMPSState eISExtra) (isMach M eS) w L cTot Done
          (extCfg w st2 isInitExtra hin2 τ) ∧
        (a ∈ A → ∃ cEnd, cEnd.state = none ∧ cEnd.out = some true ∧
          NondetExists (isMach M eS) w (extCfg w st2 isInitExtra hin2 τ) cEnd) := by
    intro rem
    induction rem with
    | zero =>
      intro s' hs' hrem
      exact is_genSStage ntm eS hdec a τ hlenτ hlog hs' hsc hc hB hL
        (fun hlt => by dsimp only [sn, w] at hs' hrem; omega)
    | succ rem ih =>
      intro s' hs' hrem
      exact is_genSStage ntm eS hdec a τ hlenτ hlog hs' hsc hc hB hL
        (fun hlt => ih (s' + 1) hlt (by omega))
  have hcore0 := kmpsGenParams_coreOk M eS w 0 cn B
    ((kmpsGenRegBound_le_uniform hlog (Nat.zero_le _) hsc hc).trans hB)
  obtain ⟨hrMeas, hB2_0⟩ := reaches_genInit_measure hgen hlenτ (kmpsGenCatFactor_recover k cardS cn)
    hcore0.n_add_two_le_B (Nat.le_trans (Nat.le_add_right _ _) hB) (Nat.zero_le _)
    hcore0.sixtyfour_le_B
  obtain ⟨hrMTo, hrMEx⟩ := kmpsNondetExt_ofGen (initEx := isInitExtra) (encEx := eISExtra)
    (solveStep := isSolveStep) isInitExtra
    (fun st hBst => (length_isState_le hBst (isInitExtra_bounded B)).trans hL) hrMeas
  obtain ⟨hItTo, hItEx⟩ := hiter sn 0 (Nat.zero_le _) (Nat.sub_zero _) _ (by simp) rfl rfl rfl
    (by simp) rfl rfl rfl rfl rfl hB2_0
  exact ⟨hrMTo.bind fun _ hEq => hEq ▸ hItTo,
    fun haA => let ⟨cEnd, h1, h2, hrE⟩ := hItEx haA; ⟨cEnd, h1, h2, hrMEx.trans hrE⟩⟩

end Cslib.Complexity.CatalyticStep

namespace Cslib.Complexity

open Cslib.Complexity.CatalyticStep
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeMachine

/-- **Catalytic Immerman–Szelepcsényi Theorem (KMPS Theorem 4)**:
for all `s, c : ℕ → ℕ` with `log n ≤ s(n) ≤ c(n)` (with `c(n) ≤ 2 ^ s(n)` supplied by `coCNSPACE`
and no space-constructibility assumption on `s` or `c`),
`coCNSPACE(s, c) ⊆ CNSPACE(O(s), O(c))`. -/
theorem coCNSPACE_subset_CNSPACE {α : Type} {enc : α ↪ List Bool} {s c : ℕ → ℕ}
    (hlog : ∀ n, Nat.log2 n ≤ s n) (hsc : ∀ n, s n ≤ c n)
    {A : Set α} (hA : A ∈ coCNSPACE enc s c) :
    ∃ D D_c : ℕ, A ∈ CNSPACE enc (fun n => D * (s n + 1)) (fun n => D_c * (c n + 1)) := by
  classical
  rcases hA with ⟨haddr, k, State, hFin, ntm, hdec⟩
  let _ : Fintype State := Fintype.ofFinite State
  let M := ntm.choiceTable
  let eS := Fintype.equivFin (MultiTapeNTM.ChoiceTable.ScanState (k + 1) State)
  let cardS := Fintype.card (MultiTapeNTM.ChoiceTable.ScanState (k + 1) State)
  let D_c := kmpsGenCatFactor k cardS
  let mach := isMach M eS
  obtain ⟨C_B, hB_enc⟩ := kmpsGen_encNat_regBound_le k cardS hlog hsc haddr
  let BFn (n : ℕ) : ℕ := D_c * (c n + 1) + kmpsGenRegBound k cardS n (s n) (c n)
  let LFn (n : ℕ) : ℕ := 2048 * ((C_B + 1) * (s n + 1) + 2) + 1024
  have hL_bound (n : ℕ) : 2048 * ((encNat (BFn n)).length + 1) + 1024 ≤ LFn n := by
    have := hB_enc n
    dsimp only [BFn, LFn, D_c]
    nlinarith
  have hF : ComputableInSpaceWithOutput (fun x => mach.step x false)
      (encStepInput (encProd eKMPSState eISExtra))
      (encStepAction (encProd eKMPSState eISExtra))
      fun x => (encStepInput (encProd eKMPSState eISExtra) x).length :=
    kmpsExtMachine_inSpace M eS D_c isInitExtra eISExtra (isSolveStep_inSpace false)
  have hT : ComputableInSpaceWithOutput (fun x => mach.step x true)
      (encStepInput (encProd eKMPSState eISExtra))
      (encStepAction (encProd eKMPSState eISExtra))
      fun x => (encStepInput (encProd eKMPSState eISExtra) x).length :=
    kmpsExtMachine_inSpace M eS D_c isInitExtra eISExtra (isSolveStep_inSpace true)
  obtain ⟨D0, hD0⟩ := mach.mem_CNSPACE (enc := enc) (encS := encProd eKMPSState eISExtra) (A := A)
    hF hT LFn (fun n => D_c * (c n + 1)) (D_c + 2)
    (fun n => (kmpsGenCatFactor_addr D_c haddr n).trans
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by dsimp only [LFn]; nlinarith))))
    (fun a τ hlen => by
      let n := (enc a).length
      obtain ⟨⟨T, hTo⟩, hEx⟩ := is_genSLoop ntm eS hdec a τ hlen (hlog n) (hsc n) (haddr n)
        le_rfl (hL_bound n)
      obtain ⟨hpre, hterm⟩ := hTo.to_runBits fun _ h => ⟨h.1, h.2.1⟩
      refine ⟨T, fun bs hbs =>
          ⟨(hpre bs hbs).1, (hpre bs hbs).2.1, fun hnone => ((hpre bs hbs).2.2 hnone).2.2.1⟩,
        hterm, ⟨fun haA => ?_, fun ⟨bs, hbs, hnone, hout⟩ =>
          ((hpre bs hbs).2.2 hnone).2.2.2 hout⟩⟩
      obtain ⟨cEnd, hnone, hout, bs, hbs⟩ := hEx haA
      by_cases hle : bs.length ≤ T
      · exact ⟨bs, hle, hbs.symm ▸ hnone, hbs.symm ▸ hout⟩
      · have htake : (bs.take T).length = T := by rw [List.length_take]; omega
        have hstT : (mach.runBits (enc a) (mach.initCfg (enc a) τ) (bs.take T)).state = none :=
          hterm (bs.take T) htake
        have heq : mach.runBits (enc a) (mach.initCfg (enc a) τ) (bs.take T) = cEnd :=
          calc mach.runBits (enc a) (mach.initCfg (enc a) τ) (bs.take T)
              = mach.runBits (enc a) (mach.initCfg (enc a) τ) (bs.take T ++ bs.drop T) := by
                  rw [mach.runBits_append, mach.runBits_of_none _ hstT]
            _ = cEnd := by rw [List.take_append_drop, hbs]
        exact ⟨bs.take T, htake.le, heq.symm ▸ hnone, heq.symm ▸ hout⟩)
  let A_L := 2048 * (C_B + 3) + 1025
  let D := D0 * A_L + D_c + 2
  rcases hD0 with ⟨_, K, S, hFinS, ntm', hdec'⟩
  refine ⟨D, D_c, fun n => (kmpsGenCatFactor_addr D_c haddr n).trans
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by dsimp only [D]; omega))),
    K, S, hFinS, ntm', fun a τ hlen => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hdec' a τ hlen
  have hdom : D0 * (LFn (enc a).length + 1) ≤ D * (s (enc a).length + 1) := by
    have hLle : LFn (enc a).length + 1 ≤ A_L * (s (enc a).length + 1) := by
      dsimp only [LFn, A_L]
      nlinarith
    calc D0 * (LFn (enc a).length + 1)
      _ ≤ D0 * (A_L * (s (enc a).length + 1)) := Nat.mul_le_mul_left D0 hLle
      _ = (D0 * A_L) * (s (enc a).length + 1) := by ring
      _ ≤ D * (s (enc a).length + 1) := Nat.mul_le_mul_right _ (by dsimp only [D]; omega)
  exact ⟨fun p hp cfg hcfg =>
      ⟨fun i => (h1 p hp cfg hcfg).1 i |>.trans (by exact_mod_cast hdom), (h1 p hp cfg hcfg).2⟩,
    h2, h3, h4, h5⟩

/-- **Complement symmetry of `CNSPACE` (KMPS Theorem 4 corollary)**:
`CNSPACE(s, c) ⊆ coCNSPACE(O(s), O(c))` for all `log n ≤ s ≤ c` (with `c ≤ 2 ^ s` supplied by
`CNSPACE`). -/
theorem CNSPACE_subset_coCNSPACE {α : Type} {enc : α ↪ List Bool} {s c : ℕ → ℕ}
    (hlog : ∀ n, Nat.log2 n ≤ s n) (hsc : ∀ n, s n ≤ c n)
    {A : Set α} (hA : A ∈ CNSPACE enc s c) :
    ∃ D D_c : ℕ, A ∈ coCNSPACE enc (fun n => D * (s n + 1)) (fun n => D_c * (c n + 1)) :=
  coCNSPACE_subset_CNSPACE hlog hsc (A := Aᶜ) (by simpa [coCNSPACE] using hA)

-- Concrete non-vacuity checks: KMPS Theorem 4 applies to `s(n) = n + 1`, `c(n) = 2 ^ n`.
private example {α : Type} {enc : α ↪ List Bool} {A : Set α}
    (hA : A ∈ coCNSPACE enc (fun n => n + 1) (fun n => 2 ^ n)) :
    ∃ D D_c : ℕ, A ∈ CNSPACE enc (fun n => D * (n + 2)) (fun n => D_c * (2 ^ n + 1)) :=
  coCNSPACE_subset_CNSPACE (s := fun n => n + 1) (c := fun n => 2 ^ n)
    (fun n => (Nat.log2_le_self n).trans (Nat.le_succ n))
    (fun _ => Nat.lt_two_pow_self) hA

private example {α : Type} {enc : α ↪ List Bool} {A : Set α}
    (hA : A ∈ CNSPACE enc (fun n => n + 1) (fun n => 2 ^ n)) :
    ∃ D D_c : ℕ, A ∈ coCNSPACE enc (fun n => D * (n + 2)) (fun n => D_c * (2 ^ n + 1)) :=
  CNSPACE_subset_coCNSPACE (s := fun n => n + 1) (c := fun n => 2 ^ n)
    (fun n => (Nat.log2_le_self n).trans (Nat.le_succ n))
    (fun _ => Nat.lt_two_pow_self) hA

end Cslib.Complexity
