/-
Copyright (c) 2026 Samuel Schlesinger, Nick L. Leppelmeier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Nick L. Leppelmeier
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.UniformAC0Converse.Machine
public import Mathlib.Data.Nat.Size

/-!
# Setup, width initialization, and register primitives for `UniformAC0Converse`

This module verifies Phases 1–3 of `ac0Machine`:

1. **Length discovery & `tW`/`tN` construction** (`init_prefix_run`): invokes the shared
   `AlternatingLogTime.findMax_prefix` via `ac0Machine_findMaxSpec` to discover `|w| - 1` on `tSc`,
   then builds `tapeBits W 0` on `tW` and `tapeBits W |w|` on `tN`.
2. **Register primitives** (`eval_cmp_run`, `eval_sub_run`, `eval_guess*`, `eval_erase*`,
   `eval_moveU'ToU_run`, `eval_copyIdx_readIdx_run`).
-/

public section

open Cslib Cslib.BitString Cslib.Complexity Cslib.Complexity.RandomAccessAltMachine
open _root_.Turing _root_.Turing.MultiTapeTM

namespace Cslib.Circuits.Boolean.UniformAC0Converse

/-! ### Phase 2: Building `tW` and `tN` from `n - 1` -/

private def initWNZeroSt (Kw Cw : ℕ) (Kwpos : 0 < Kw)
    (isConst : Bool) (k : ℕ) : InitWNSt Kw Cw :=
  if isConst then
    if hk : k < Cw then .const ⟨k, hk⟩ else .rewSc0
  else
    if hk : k < Kw then .mul ⟨k, hk⟩ else .mul ⟨0, Kwpos⟩

private theorem initWN_zero_loop {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {L v st0 : ℕ} (isConst : Bool) (i : ℕ) (hi : isConst = false → i < L) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let K := if isConst then Cw else Kw
    let base := if isConst then Kw * L else Kw * i
    let q0 : InitWNSt Kw Cw := if isConst then .const ⟨0, Cwpos⟩ else .mul ⟨0, Kwpos⟩
    let qEnd : InitWNSt Kw Cw := if isConst then .rewSc0 else .mul ⟨0, Kwpos⟩
    let pSc0 : ℤ := if isConst then (L : ℤ) else (i : ℤ)
    let pScEnd : ℤ := if isConst then (L : ℤ) else ((i + 1 : ℕ) : ℤ)
    DetExRun M w K
      (({ tW := tapeBits base 0, pW := (base : ℕ), tSc := tapeBits L v, pSc := pSc0 } :
        TapeState kTM).toCfg (.inr (.inl q0)) st0)
      (({ tW := tapeBits (base + K) 0, pW := (base + K : ℕ),
          tSc := tapeBits L v, pSc := pScEnd } :
        TapeState kTM).toCfg (.inr (.inl qEnd)) (st0 + K)) := by
  intro M K base q0 qEnd pSc0 pScEnd
  have hK : 0 < K := by
    cases isConst
    · exact Kwpos
    · exact Cwpos
  let tsOf (k : ℕ) : TapeState kTM :=
    { tW := tapeBits (base + k) 0, pW := (base + k : ℕ), tSc := tapeBits L v, pSc := pSc0 }
  have hq0 : initWNZeroSt Kw Cw Kwpos isConst 0 = q0 := by
    cases isConst
    · simp only [initWNZeroSt, Bool.false_eq_true, ↓reduceIte, Kwpos, ↓reduceDIte, q0]
    · simp only [initWNZeroSt, ↓reduceIte, Cwpos, ↓reduceDIte, q0]
  have hrun := detRun_fwd_up false M w (.inr (.inl q0)) (.inr (.inl qEnd))
    tsOf
    (fun k => .inr (.inl (initWNZeroSt Kw Cw Kwpos isConst k)))
    ({ tW := tapeBits (base + K) 0, pW := (base + K : ℕ), tSc := tapeBits L v, pSc := pScEnd })
    (K - 1) st0 (by simp only [hq0])
    (fun _ _ => rfl)
    (fun k hk b => by
      have hupd : Function.update (tapeBits (base + k) 0) (base + k : ℕ) (some false) =
          tapeBits (base + (k + 1)) 0 := by
        rw [← Nat.add_assoc]
        simpa only [Nat.zero_testBit] using tapeBits_update_bit (i := base + k) (v := 0)
      cases isConst
      · dsimp only [K, base, pSc0, tsOf] at hk hupd ⊢
        simp only [Bool.false_eq_true, ↓reduceIte] at hk hupd ⊢
        have hk1 : k + 1 < Kw := by omega
        have hk0 : k < Kw := by omega
        have hiL : i < L := hi rfl
        rw [next_toCfg_of_action M w b _ _ (st0 + k)
          { next := .inr (.inl (.mul ⟨k + 1, hk1⟩)), wW := some (some false), dW := 1 }
          (Or.inl rfl) (by
            simp only [M, ac0Machine, initWNZeroSt, Bool.false_eq_true, ↓reduceIte, hk0,
              ↓reduceDIte, initWNAct, mkWork_tSc, tapeBits_at hiL, hk1])]
        simp only [TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_zero,
          add_zero, hupd, initWNZeroSt, Bool.false_eq_true, ↓reduceIte, hk1, ↓reduceDIte]
        simp only [Nat.cast_add, Nat.cast_one, add_assoc]
      · dsimp only [K, base, pSc0, tsOf] at hk hupd ⊢
        simp only [↓reduceIte] at hk hupd ⊢
        have hk1 : k + 1 < Cw := by omega
        have hk0 : k < Cw := by omega
        rw [next_toCfg_of_action M w b _ _ (st0 + k)
          { next := .inr (.inl (.const ⟨k + 1, hk1⟩)), wW := some (some false), dW := 1 }
          (Or.inl rfl) (by
            simp only [M, ac0Machine, initWNZeroSt, ↓reduceIte, hk0, ↓reduceDIte, initWNAct,
              hk1])]
        simp only [TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_zero,
          add_zero, hupd, initWNZeroSt, ↓reduceIte, hk1, ↓reduceDIte]
        simp only [Nat.cast_add, Nat.cast_one, add_assoc])
    (fun b => by
      have hupd : Function.update (tapeBits (base + (K - 1)) 0) (base + (K - 1) : ℕ) (some false) =
          tapeBits (base + K) 0 := by
        rw [show base + K = base + (K - 1) + 1 by omega]
        simpa only [Nat.zero_testBit] using tapeBits_update_bit (i := base + (K - 1)) (v := 0)
      cases isConst
      · dsimp only [K, base, pSc0, pScEnd, qEnd, tsOf] at hupd hK ⊢
        simp only [Bool.false_eq_true, ↓reduceIte] at hupd hK ⊢
        have hlt : ¬ ((Kw - 1) + 1 < Kw) := by omega
        have hk0 : Kw - 1 < Kw := by omega
        have hiL : i < L := hi rfl
        rw [next_toCfg_of_action M w b _ _ (st0 + (Kw - 1))
          { next := .inr (.inl (.mul ⟨0, Kwpos⟩)), wW := some (some false), dW := 1, dSc := 1 }
          (Or.inl rfl) (by
            simp only [M, ac0Machine, initWNZeroSt, Bool.false_eq_true, ↓reduceIte, hk0,
              ↓reduceDIte, initWNAct, mkWork_tSc, tapeBits_at hiL, hlt])]
        have hKw : ((Kw - 1 : ℕ) : ℤ) = (Kw : ℤ) - 1 := Int.ofNat_sub Kwpos
        simp only [TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_zero, add_zero, hupd]
        simp only [Nat.cast_add, hKw, Nat.cast_one]
        congr 1
        apply TapeState.ext
        all_goals try dsimp only
        all_goals first | rfl | omega
      · dsimp only [K, base, pSc0, pScEnd, qEnd, tsOf] at hupd hK ⊢
        simp only [↓reduceIte] at hupd hK ⊢
        have hlt : ¬ ((Cw - 1) + 1 < Cw) := by omega
        have hk0 : Cw - 1 < Cw := by omega
        rw [next_toCfg_of_action M w b _ _ (st0 + (Cw - 1))
          { next := .inr (.inl .rewSc0), wW := some (some false), dW := 1 }
          (Or.inl rfl) (by
            simp only [M, ac0Machine, initWNZeroSt, ↓reduceIte, hk0, ↓reduceDIte, initWNAct, hlt])]
        have hCw : ((Cw - 1 : ℕ) : ℤ) = (Cw : ℤ) - 1 := Int.ofNat_sub Cwpos
        simp only [TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_zero, add_zero, hupd]
        simp only [Nat.cast_add, hCw]
        congr 1
        apply TapeState.ext
        all_goals try dsimp only
        all_goals first | rfl | omega)
  simpa only [tsOf, Nat.sub_add_cancel hK, Nat.add_zero] using hrun

private theorem initWN_rewNW_end {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {W st0 v : ℕ} (isEnd : Bool) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let q : AC0State Kw Cw d kTM StateTM := .inr (.inl (if isEnd then .rewEnd else .rewNW))
    let qNext : AC0State Kw Cw d kTM StateTM :=
      if isEnd then .inr (.inr (.inl .guessOutFwd)) else .inr (.inl (.incN true))
    DetExRun M w (W + 1)
      (({ tN := tapeBits W v, pN := (W : ℕ) - 1, tW := tapeBits W 0, pW := (W : ℕ) - 1 } :
        TapeState kTM).toCfg q st0)
      (({ tN := tapeBits W v, tW := tapeBits W 0 } : TapeState kTM).toCfg qNext
        (st0 + (W + 1))) := by
  intro M q qNext
  exact detRun_rew_down false M w q qNext
    (fun p => { tN := tapeBits W v, pN := p, tW := tapeBits W 0, pW := p })
    ({ tN := tapeBits W v, tW := tapeBits W 0 }) W st0 rfl
    (fun k hk b => by
      rw [next_toCfg_of_action M w b _ q _ { next := q, dN := -1, dW := -1 } (Or.inl rfl)
        (by
          cases isEnd
          · simp only [M, ac0Machine, q, Bool.false_eq_true, ↓reduceIte, initWNAct, mkWork_tW,
              tapeBits_at hk]
          · simp only [M, ac0Machine, q, ↓reduceIte, initWNAct, mkWork_tW, tapeBits_at hk])]
      simp only [TapeState.applyAct, updTape, SignType.coe_neg_one, SignType.coe_zero, add_zero,
        sub_eq_add_neg]
      congr 1
      omega)
    (fun b => by
      rw [next_toCfg_of_action M w b _ q _ { next := qNext, dN := 1, dW := 1 } (Or.inl rfl) (by
        cases isEnd
        · simp only [M, ac0Machine, q, qNext, Bool.false_eq_true, ↓reduceIte, initWNAct, mkWork_tW,
            tapeBits_none (by omega : ¬ (0 ≤ (-1 : ℤ) ∧ (-1 : ℤ) < W))]
        · simp only [M, ac0Machine, q, qNext, ↓reduceIte, initWNAct, mkWork_tW,
            tapeBits_none (by omega : ¬ (0 ≤ (-1 : ℤ) ∧ (-1 : ℤ) < W))])]
      simp only [TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_zero, add_zero,
        neg_add_cancel]
      congr 1)

private theorem initWN_rewSc_rewW {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {L st0 : ℕ} (v : ℕ) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let W := Kw * L + Cw
    DetExRun M w ((1 + L + 1) + (1 + W + 1))
      (({ tW := tapeBits W 0, pW := (W : ℕ), tSc := tapeBits L v, pSc := (L : ℤ) } :
        TapeState kTM).toCfg (.inr (.inl .rewSc0)) st0)
      (({ tW := tapeBits W 0, tSc := tapeBits L v } : TapeState kTM).toCfg
        (.inr (.inl .copyN)) (st0 + ((1 + L + 1) + (1 + W + 1)))) := by
  intro M W
  have hr1 : DetExRun M w 1
      (({ tW := tapeBits W 0, pW := (W : ℕ), tSc := tapeBits L v, pSc := (L : ℤ) } :
        TapeState kTM).toCfg (.inr (.inl .rewSc0)) st0)
      (({ tW := tapeBits W 0, pW := (W : ℕ), tSc := tapeBits L v, pSc := (L : ℤ) - 1 } :
        TapeState kTM).toCfg (.inr (.inl .rewSc)) (st0 + 1)) :=
    DetRun.single false M w rfl fun b => by
      rw [next_toCfg_of_action M w b _ (.inr (.inl .rewSc0)) st0
        { next := .inr (.inl .rewSc), dSc := -1 } (Or.inl rfl) rfl]
      rfl
  have hr23 := detRun_rew_down false M w (.inr (.inl .rewSc)) (.inr (.inl .rewW0))
    (fun p => { tW := tapeBits W 0, pW := (W : ℕ), tSc := tapeBits L v, pSc := p })
    ({ tW := tapeBits W 0, pW := (W : ℕ), tSc := tapeBits L v, pSc := 0 }) L (st0 + 1) rfl
    (fun k hk b => by
      rw [next_toCfg_of_action M w b _ (.inr (.inl .rewSc)) _
        { next := .inr (.inl .rewSc), dSc := -1 } (Or.inl rfl)
        (by simp only [M, ac0Machine, initWNAct, mkWork_tSc, tapeBits_at hk])]
      simp only [TapeState.applyAct, updTape, SignType.coe_neg_one, SignType.coe_zero, add_zero,
        sub_eq_add_neg]
      congr 1
      omega)
    (fun b => by
      rw [next_toCfg_of_action M w b _ (.inr (.inl .rewSc)) (st0 + 1 + L)
        { next := .inr (.inl .rewW0), dSc := 1 } (Or.inl rfl) (by
          simp only [M, ac0Machine, initWNAct, mkWork_tSc,
            tapeBits_none (by omega : ¬ (0 ≤ (-1 : ℤ) ∧ (-1 : ℤ) < L))])]
      simp only [TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_zero, add_zero,
        neg_add_cancel, Nat.add_assoc])
  have hw1 : DetExRun M w 1
      (({ tW := tapeBits W 0, pW := (W : ℕ), tSc := tapeBits L v, pSc := 0 } :
        TapeState kTM).toCfg (.inr (.inl .rewW0)) (st0 + 1 + (L + 1)))
      (({ tW := tapeBits W 0, pW := (W : ℕ) - 1, tSc := tapeBits L v, pSc := 0 } :
        TapeState kTM).toCfg (.inr (.inl .rewW)) (st0 + 1 + (L + 1) + 1)) :=
    DetRun.single false M w rfl fun b => by
      rw [next_toCfg_of_action M w b _ (.inr (.inl .rewW0)) _
        { next := .inr (.inl .rewW), dW := -1 } (Or.inl rfl) rfl]
      rfl
  have hw23 := detRun_rew_down false M w (.inr (.inl .rewW)) (.inr (.inl .copyN))
    (fun p => { tW := tapeBits W 0, pW := p, tSc := tapeBits L v })
    ({ tW := tapeBits W 0, tSc := tapeBits L v }) W (st0 + 1 + (L + 1) + 1) rfl
    (fun k hk b => by
      rw [next_toCfg_of_action M w b _ (.inr (.inl .rewW)) _
        { next := .inr (.inl .rewW), dW := -1 } (Or.inl rfl)
        (by simp only [M, ac0Machine, initWNAct, mkWork_tW, tapeBits_at hk])]
      simp only [TapeState.applyAct, updTape, SignType.coe_neg_one, SignType.coe_zero, add_zero,
        sub_eq_add_neg]
      congr 1
      omega)
    (fun b => by
      rw [next_toCfg_of_action M w b _ (.inr (.inl .rewW)) _
        { next := .inr (.inl .copyN), dW := 1 } (Or.inl rfl) (by
          simp only [M, ac0Machine, initWNAct, mkWork_tW,
            tapeBits_none (by omega : ¬ (0 ≤ (-1 : ℤ) ∧ (-1 : ℤ) < W))])]
      simp only [TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_zero, add_zero,
        neg_add_cancel, Nat.add_assoc])
  simpa only [Nat.add_assoc] using (((hr1.trans hr23 rfl).trans hw1 rfl).trans hw23 rfl)

private theorem initWN_buildW {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {L st : ℕ} (v : ℕ) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let W := Kw * L + Cw
    DetExRun M w (W + 1 + (1 + L + 1) + (1 + W + 1))
      (({ tSc := tapeBits L v } : TapeState kTM).toCfg (.inr (.inl (.mul ⟨0, Kwpos⟩))) st)
      (({ tW := tapeBits W 0, tSc := tapeBits L v } : TapeState kTM).toCfg
        (.inr (.inl .copyN)) (st + (W + 1 + (1 + L + 1) + (1 + W + 1)))) := by
  intro M W
  have hmul_all := DetRun.iterate false M w Kw
    (fun i =>
      ({ tW := tapeBits (Kw * i) 0, pW := (Kw * i : ℕ),
         tSc := tapeBits L v, pSc := (i : ℤ) } : TapeState kTM).toCfg
        (.inr (.inl (.mul ⟨0, Kwpos⟩))) (st + Kw * i))
    L (fun _ _ => rfl) fun i hi => by
      simpa only [Bool.false_eq_true, ↓reduceIte,
        show Kw * i + Kw = Kw * (i + 1) by rw [Nat.mul_succ], Nat.add_assoc] using
        initWN_zero_loop tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w) (L := L) (v := v)
          (st0 := st + Kw * i) false i (fun _ => hi)
  have hmul0 : ({ tSc := tapeBits L v } : TapeState kTM).toCfg
      (.inr (.inl (.mul ⟨0, Kwpos⟩)) : AC0State Kw Cw d kTM StateTM) st =
      ({ tW := tapeBits (Kw * 0) 0, pW := (Kw * 0 : ℕ), tSc := tapeBits L v, pSc := (0 : ℤ) } :
        TapeState kTM).toCfg (.inr (.inl (.mul ⟨0, Kwpos⟩))) (st + Kw * 0) := by
    simp only [Nat.mul_zero, tapeBits_zero, Nat.cast_zero, add_zero]
  have hmul_end : DetExRun M w 1
      (({ tW := tapeBits (Kw * L) 0, pW := (Kw * L : ℕ), tSc := tapeBits L v, pSc := (L : ℤ) } :
        TapeState kTM).toCfg (.inr (.inl (.mul ⟨0, Kwpos⟩))) (st + Kw * L))
      (({ tW := tapeBits (Kw * L) 0, pW := (Kw * L : ℕ), tSc := tapeBits L v, pSc := (L : ℤ) } :
        TapeState kTM).toCfg (.inr (.inl (.const ⟨0, Cwpos⟩))) (st + Kw * L + 1)) :=
    DetRun.single false M w rfl fun b => by
      rw [next_toCfg_of_action M w b _ (.inr (.inl (.mul ⟨0, Kwpos⟩))) (st + Kw * L)
        { next := .inr (.inl (.const ⟨0, Cwpos⟩)) } (Or.inl rfl) (by
          simp only [M, ac0Machine, initWNAct, mkWork_tSc,
            tapeBits_none (by omega : ¬ (0 ≤ (L : ℤ) ∧ (L : ℤ) < L))])]
      simp only [TapeState.applyAct, updTape, SignType.coe_zero, add_zero]
  have hconst := initWN_zero_loop tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w) (L := L) (v := v)
    (st0 := st + Kw * L + 1) true 0 (fun h => by cases h)
  simp only [↓reduceIte] at hconst
  rw [hmul0]
  have h1 := ((hmul_all.trans hmul_end rfl).trans hconst rfl).trans
    (initWN_rewSc_rewW tm b0 b10 b11 Kw Cw d Kwpos Cwpos v) rfl
  have heq1 : Kw * L + 1 + Cw + (1 + L + 1 + (1 + (Kw * L + Cw) + 1)) =
      W + 1 + (1 + L + 1) + (1 + W + 1) := by
    dsimp only [W]
    omega
  have heq2 : st + Kw * L + 1 + Cw + (1 + L + 1 + (1 + (Kw * L + Cw) + 1)) =
      st + (W + 1 + (1 + L + 1) + (1 + W + 1)) := by
    dsimp only [W]
    omega
  rw [heq1, heq2] at h1
  simpa only [Nat.cast_zero] using h1

private theorem initWN_copy_pad {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {L st0 : ℕ} (v : ℕ) (hv : v < 2 ^ L) (hLW : L ≤ Kw * L + Cw) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let W := Kw * L + Cw
    DetExRun M w (L + 1 + (W - L) + 1)
      (({ tW := tapeBits W 0, tSc := tapeBits L v } : TapeState kTM).toCfg (.inr (.inl .copyN)) st0)
      (({ tN := tapeBits W v, pN := (W : ℕ) - 1, tW := tapeBits W 0, pW := (W : ℕ) - 1,
          tSc := tapeBits L v, pSc := (L : ℤ) - 1 } : TapeState kTM).toCfg
        (.inr (.inl .eraseSc0)) (st0 + (L + 1 + (W - L) + 1))) := by
  intro M W
  have hcopy := detRun_fwd_up false M w (.inr (.inl .copyN)) (.inr (.inl .padN))
    (fun i =>
      { tN := tapeBits i v, pN := (i : ℤ), tW := tapeBits W 0, pW := (i : ℤ),
        tSc := tapeBits L v, pSc := (i : ℤ) })
    (fun _ => .inr (.inl .copyN))
    ({ tN := tapeBits L v, pN := (L : ℤ), tW := tapeBits W 0, pW := (L : ℤ),
       tSc := tapeBits L v, pSc := (L : ℤ) })
    L st0 rfl (fun _ _ => rfl)
    (fun i hi b => by
      rw [next_toCfg_of_action M w b _ (.inr (.inl .copyN)) (st0 + i)
        { next := .inr (.inl .copyN), wN := some (some (v.testBit i)), dN := 1, dW := 1, dSc := 1 }
        (Or.inl rfl) (by simp only [M, ac0Machine, initWNAct, mkWork_tSc, tapeBits_at hi])]
      simp only [TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_zero, add_zero,
        tapeBits_update_bit, Nat.cast_add, Nat.cast_one, add_assoc])
    (fun b => by
      rw [next_toCfg_of_action M w b _ (.inr (.inl .copyN)) (st0 + L) { next := .inr (.inl .padN) }
        (Or.inl rfl) (by
          simp only [M, ac0Machine, initWNAct, mkWork_tSc,
            tapeBits_none (by omega : ¬ (0 ≤ (L : ℤ) ∧ (L : ℤ) < L))])]
      simp only [TapeState.applyAct, updTape, SignType.coe_zero, add_zero, Nat.add_assoc])
  rw [tapeBits_zero, Nat.cast_zero] at hcopy
  have hW_eq : L + (W - L) = W := by omega
  have hpad := detRun_fwd_up false M w (.inr (.inl .padN)) (.inr (.inl .eraseSc0))
    (fun j =>
      { tN := tapeBits (L + j) v, pN := (L + j : ℕ), tW := tapeBits W 0,
        pW := (L + j : ℕ), tSc := tapeBits L v, pSc := (L : ℤ) })
    (fun _ => .inr (.inl .padN))
    ({ tN := tapeBits W v, pN := (W : ℕ) - 1, tW := tapeBits W 0, pW := (W : ℕ) - 1,
       tSc := tapeBits L v, pSc := (L : ℤ) - 1 })
    (W - L) (st0 + (L + 1)) rfl (fun _ _ => rfl)
    (fun j hj b => by
      have hbit : v.testBit (L + j) = false := Nat.testBit_lt_two_pow
        (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [next_toCfg_of_action M w b _ (.inr (.inl .padN)) (st0 + (L + 1) + j)
        { next := .inr (.inl .padN), wN := some (some false), dN := 1, dW := 1 } (Or.inl rfl)
        (by simp only [M, ac0Machine, initWNAct, mkWork_tW, tapeBits_at (by omega : L + j < W)])]
      simp only [TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_zero, add_zero, ← hbit,
        tapeBits_update_bit, Nat.add_assoc]
      simp only [Nat.cast_add, Nat.cast_one, add_assoc])
    (fun b => by
      rw [next_toCfg_of_action M w b _ (.inr (.inl .padN)) (st0 + (L + 1) + (W - L))
        { next := .inr (.inl .eraseSc0), dN := -1, dW := -1, dSc := -1 } (Or.inl rfl) (by
          simp only [M, ac0Machine, hW_eq, initWNAct, mkWork_tW,
            tapeBits_none (by omega : ¬ (0 ≤ (W : ℤ) ∧ (W : ℤ) < W))])]
      simp only [TapeState.applyAct, updTape, SignType.coe_neg_one, SignType.coe_zero, add_zero,
        hW_eq, sub_eq_add_neg]
      congr 1)
  rw [Nat.add_zero, Nat.add_assoc] at hpad
  exact (show L + 1 + (W - L + 1) = L + 1 + (W - L) + 1 by omega) ▸ hcopy.trans hpad rfl

private theorem initWN_eraseSc_rewNW {kTM : ℕ} {StateTM : Type}
    (tm : MultiTapeTM kTM Bool StateTM) (b0 b10 b11 : Bool) (Kw Cw d : ℕ)
    (Kwpos : 0 < Kw) (Cwpos : 0 < Cw) {w : List Bool} {L st0 : ℕ} (v : ℕ) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let W := Kw * L + Cw
    DetExRun M w ((1 + L + 1) + (W + 1))
      (({ tN := tapeBits W v, pN := (W : ℕ) - 1, tW := tapeBits W 0, pW := (W : ℕ) - 1,
          tSc := tapeBits L v, pSc := (L : ℤ) - 1 } : TapeState kTM).toCfg
        (.inr (.inl .eraseSc0)) st0)
      (({ tN := tapeBits W v, tW := tapeBits W 0 } : TapeState kTM).toCfg
        (.inr (.inl (.incN true))) (st0 + ((1 + L + 1) + (W + 1)))) := by
  intro M W
  have he1 : DetExRun M w 1
      (({ tN := tapeBits W v, pN := (W : ℕ) - 1, tW := tapeBits W 0, pW := (W : ℕ) - 1,
          tSc := tapeBits L v, pSc := (L : ℤ) - 1 } : TapeState kTM).toCfg
        (.inr (.inl .eraseSc0)) st0)
      (({ tN := tapeBits W v, pN := (W : ℕ) - 1, tW := tapeBits W 0, pW := (W : ℕ) - 1,
          tSc := tapeBits L v, pSc := (L : ℤ) - 1 } : TapeState kTM).toCfg
        (.inr (.inl .eraseSc)) (st0 + 1)) :=
    DetRun.single false M w rfl fun b => by
      rw [next_toCfg_of_action M w b _ (.inr (.inl .eraseSc0)) st0
        { next := .inr (.inl .eraseSc) } (Or.inl rfl) rfl]
      simp only [TapeState.applyAct, updTape, SignType.coe_zero, add_zero]
  have he23 := detRun_rew_down false M w (.inr (.inl .eraseSc)) (.inr (.inl .rewNW))
    (fun p =>
      { tN := tapeBits W v, pN := (W : ℕ) - 1, tW := tapeBits W 0, pW := (W : ℕ) - 1,
        tSc := tapeBits (p + 1).toNat v, pSc := p })
    ({ tN := tapeBits W v, pN := (W : ℕ) - 1, tW := tapeBits W 0, pW := (W : ℕ) - 1 } :
      TapeState kTM) L (st0 + 1) rfl
    (fun k hk b => by
      have hk1 : (((k : ℤ) + 1).toNat) = k + 1 := by omega
      have hk0 : (((k : ℤ) + -1) + 1).toNat = k := by omega
      rw [next_toCfg_of_action M w b _ (.inr (.inl .eraseSc)) _
        { next := .inr (.inl .eraseSc), wSc := some none, dSc := -1 } (Or.inl rfl) (by
          simp only [M, ac0Machine, hk1, initWNAct, mkWork_tSc,
            tapeBits_at (by omega : k < k + 1)])]
      simp only [TapeState.applyAct, updTape, SignType.coe_neg_one, SignType.coe_zero, add_zero,
        hk1, sub_eq_add_neg, hk0, tapeBits_update_none]
      rw [show st0 + 1 + (L - (k + 1)) + 1 = st0 + 1 + (L - k) by omega])
    (fun b => by
      rw [next_toCfg_of_action M w b _ (.inr (.inl .eraseSc)) (st0 + 1 + L)
        { next := .inr (.inl .rewNW), dSc := 1 } (Or.inl rfl) (by
          simp only [M, ac0Machine, show ((-1 : ℤ) + 1).toNat = 0 from rfl, initWNAct, mkWork_tSc,
            tapeBits_none (by omega : ¬ (0 ≤ (-1 : ℤ) ∧ (-1 : ℤ) < 0))])]
      simp only [TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_zero, add_zero,
        Int.toNat_zero, tapeBits_zero, neg_add_cancel]
      congr 1)
  rw [show (((L : ℤ) - 1) + 1).toNat = L by omega] at he23
  have hrw := initWN_rewNW_end tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w) (W := W)
    (st0 := st0 + 1 + (L + 1)) (v := v) false
  have htot := (he1.trans he23 rfl).trans hrw rfl
  rw [show 1 + (L + 1) + (W + 1) = (1 + L + 1) + (W + 1) by omega,
    show st0 + 1 + (L + 1) + (W + 1) = st0 + ((1 + L + 1) + (W + 1)) by omega] at htot
  exact htot

private def incPrefixTape (v W k : ℕ) (z : ℤ) : Option Bool :=
  if 0 ≤ z ∧ z < W then
    some (if z.toNat < k then (incAcc v W).1.testBit z.toNat else v.testBit z.toNat)
  else none

private theorem incPrefixTape_zero (v W : ℕ) : incPrefixTape v W 0 = tapeBits W v := by
  funext z
  simp only [tapeBits, incPrefixTape, Nat.not_lt_zero, ↓reduceIte]

private theorem incPrefixTape_eq {v W : ℕ} (hv : v + 1 < 2 ^ W) :
    incPrefixTape v W W = tapeBits W (v + 1) := by
  funext z
  simp only [incPrefixTape, tapeBits]
  split_ifs with hz hlt
  · rw [incAcc_eq_succ hv]
  · exact absurd (by omega) hlt
  · rfl

private theorem incPrefixTape_update (v W : ℕ) {k : ℕ} (hk : k < W) :
    Function.update (incPrefixTape v W k) (k : ℤ)
      (some (v.testBit k ^^ (incAcc v k).2)) = incPrefixTape v W (k + 1) := by
  funext z
  by_cases hz : z = (k : ℤ)
  · subst hz
    simp only [Function.update_self, incPrefixTape, Nat.cast_nonneg, Nat.cast_lt.mpr hk,
      and_self, ↓reduceIte, Int.toNat_natCast, Nat.lt_succ_self, incAcc_testBit hk]
  · rw [Function.update_of_ne hz, incPrefixTape, incPrefixTape]
    split_ifs with h1 h2 h3 <;> first | rfl | omega

private theorem initWN_inc_rew {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {L st0 : ℕ} (v : ℕ) (hv : v + 1 < 2 ^ (Kw * L + Cw)) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let W := Kw * L + Cw
    DetExRun M w (W + 1 + (W + 1))
      (({ tN := tapeBits W v, tW := tapeBits W 0 } : TapeState kTM).toCfg
        (.inr (.inl (.incN true))) st0)
      (({ tN := tapeBits W (v + 1), tW := tapeBits W 0 } : TapeState kTM).toCfg
        (.inr (.inr (.inl .guessOutFwd))) (st0 + (W + 1 + (W + 1)))) := by
  intro M W
  have hfwd := detRun_fwd_up false M w (.inr (.inl (.incN true))) (.inr (.inl .rewEnd))
    (fun k => { tN := incPrefixTape v W k, pN := (k : ℤ), tW := tapeBits W 0, pW := (k : ℤ) })
    (fun k => .inr (.inl (.incN (incAcc v k).2)))
    ({ tN := tapeBits W (v + 1), pN := (W : ℤ) - 1, tW := tapeBits W 0, pW := (W : ℤ) - 1 })
    W st0 (by simp only [incAcc_zero]) (fun _ _ => rfl)
    (fun k hk b => by
      have hread : incPrefixTape v W k (k : ℤ) = some (v.testBit k) := by
        simp only [incPrefixTape, Nat.cast_nonneg, Nat.cast_lt.mpr hk, and_self, ↓reduceIte,
          Int.toNat_natCast, lt_irrefl]
      rw [next_toCfg_of_action M w b _ (.inr (.inl (.incN (incAcc v k).2))) (st0 + k)
        { next := .inr (.inl (.incN (v.testBit k && (incAcc v k).2))),
          wN := some (some (v.testBit k ^^ (incAcc v k).2)), dN := 1, dW := 1 }
        (Or.inl rfl) (by
          simp only [M, ac0Machine, initWNAct, mkWork_tW, mkWork_tN, tapeBits_at hk, hread,
            Option.getD_some])]
      simp only [TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_zero, add_zero,
        incPrefixTape_update v W hk, incAcc_succ, Nat.cast_add, Nat.cast_one, add_assoc])
    (fun b => by
      rw [next_toCfg_of_action M w b _ _ (st0 + W)
        { next := .inr (.inl .rewEnd), dN := -1, dW := -1 } (Or.inl rfl) (by
          simp only [M, ac0Machine, initWNAct, mkWork_tW,
            tapeBits_none (by omega : ¬ (0 ≤ (W : ℤ) ∧ (W : ℤ) < W))])]
      simp only [TapeState.applyAct, updTape, SignType.coe_neg_one, SignType.coe_zero, add_zero,
        sub_eq_add_neg, incPrefixTape_eq (W := W) hv]
      congr 1)
  rw [incPrefixTape_zero, Nat.cast_zero] at hfwd
  have hrew := initWN_rewNW_end tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w) (W := W)
    (st0 := st0 + (W + 1)) (v := v + 1) true
  rw [show ((W : ℕ) : ℤ) - 1 = (W : ℤ) - 1 from rfl] at hrew
  exact (Nat.add_assoc st0 (W + 1) (W + 1)) ▸ (hfwd.trans hrew rfl)

/-- Deterministic Phase 1–2 prefix computing `n = |w|` and ruler width `W` on `tN` and `tW`. -/
theorem init_prefix_run {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} (hw : 2 ≤ w.length)
    (hW : w.length < 2 ^ (Kw * Nat.size (w.length - 1) + Cw)) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let L := Nat.size (w.length - 1)
    let W := Kw * L + Cw
    let Tinit := (6 * L + 4) + ((W + 1 + (1 + L + 1) + (1 + W + 1)) +
      (L + 1 + (W - L) + 1) + ((1 + L + 1) + (W + 1)) + (W + 1 + (W + 1)))
    DetExRun M w Tinit M.initCfg
      (({ tN := tapeBits W w.length, tW := tapeBits W 0 } : TapeState kTM).toCfg
        (.inr (.inr (.inl .guessOutFwd))) Tinit) := by
  intro M L W Tinit
  have hfm : DetExRun M w (6 * L + 4) M.initCfg
      (({ tSc := tapeBits L (w.length - 1) } : TapeState kTM).toCfg
        (.inr (.inl (.mul ⟨0, Kwpos⟩))) (6 * L + 4)) := by
    have hpre := findMax_prefix (ac0Machine_findMaxSpec tm b0 b10 b11 Kw Cw d Kwpos Cwpos) hw
    dsimp only at hpre
    rwa [findMaxExitCfg_eq_tapeState (kTM := kTM) Kwpos] at hpre
  have hLW : L ≤ W := by
    have h1 : L ≤ Kw * L := Nat.le_mul_of_pos_left L Kwpos
    omega
  have hlt : w.length - 1 < 2 ^ L := Nat.lt_size_self _
  have hinc_lt : w.length - 1 + 1 < 2 ^ W := by
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ w.length)] using hW
  have hi1 := initWN_buildW tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w) (L := L)
    (st := 6 * L + 4) (w.length - 1)
  have hi2 := initWN_copy_pad tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w)
    (st0 := 6 * L + 4 + (W + 1 + (1 + L + 1) + (1 + W + 1))) (w.length - 1) hlt hLW
  have hi3 := initWN_eraseSc_rewNW tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w) (L := L)
    (st0 := 6 * L + 4 + (W + 1 + (1 + L + 1) + (1 + W + 1)) + (L + 1 + (W - L) + 1))
    (w.length - 1)
  have hi4 := initWN_inc_rew tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w)
    (st0 := 6 * L + 4 + (W + 1 + (1 + L + 1) + (1 + W + 1)) + (L + 1 + (W - L) + 1) +
      ((1 + L + 1) + (W + 1)))
    (w.length - 1) hinc_lt
  have hfin := (((hfm.trans hi1 rfl).trans hi2 rfl).trans hi3 rfl).trans hi4 rfl
  have hlen : w.length - 1 + 1 = w.length := Nat.sub_add_cancel (by omega)
  have hT : (6 * L + 4) + (W + 1 + (1 + L + 1) + (1 + W + 1)) + (L + 1 + (W - L) + 1) +
      ((1 + L + 1) + (W + 1)) + (W + 1 + (W + 1)) = Tinit := by
    dsimp only [Tinit]
    omega
  rw [hlen, hT] at hfin
  exact hfin

/-! ### Phase 3: Register primitives (`cmp`, `sub`, `guess`, `erase`, `moveU'ToU`, `copyIdx`) -/

private theorem foldCmp_lt_iff {u n W : ℕ} (hu : u < 2 ^ W) (hn : n < 2 ^ W) :
    foldCmp u n W = .lt ↔ u < n := by
  rw [foldCmp_eq_compare, Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hn]
  simp only [Ord.compare, compareOfLessAndEq]
  split_ifs with h1 h2
  · exact ⟨fun _ => h1, fun _ => rfl⟩
  · exact ⟨fun hc => (by cases hc), fun hn => absurd hn h1⟩
  · exact ⟨fun hc => (by cases hc), fun hn => absurd hn h1⟩

private theorem eval_cmp_rew {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {W st0 u n : ℕ} (hu : u < 2 ^ W) (hn : n < 2 ^ W)
    (r : Fin (d + 1)) (neg : Bool) (ts : TapeState kTM)
    (htW : ts.tW = tapeBits W 0) (hpW : ts.pW = 0) (hpN : ts.pN = 0) (hpU : ts.pU = 0) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let nextQ : EvalSt d :=
      if u < n then .copyIdx r neg
      else if hr : r.val = 0 then .rej
      else .subFwd ⟨r.val - 1, by omega⟩ neg false
    DetExRun M w (W + 1)
      (({ ts with pW := (W : ℤ) - 1, pU := (W : ℤ) - 1, pN := (W : ℤ) - 1 } : TapeState kTM).toCfg
        (.inr (.inr (.inl (.cmpRew r neg (foldCmp u n W))))) st0)
      (ts.toCfg (.inr (.inr (.inl nextQ))) (st0 + (W + 1))) := by
  intro M nextQ
  have hts1 : ({ ts with pW := -1 + 1, pU := -1 + 1, pN := -1 + 1 } : TapeState kTM) = ts := by
    apply TapeState.ext <;> simp only [neg_add_cancel, hpW, hpU, hpN]
  exact detRun_rew_down false M w (.inr (.inr (.inl (.cmpRew r neg (foldCmp u n W)))))
    (.inr (.inr (.inl nextQ))) (fun p => { ts with pW := p, pU := p, pN := p }) ts W st0 rfl
    (fun k hk b => by
      rw [next_toCfg_of_action M w b _ _ _
        { next := .inr (.inr (.inl (.cmpRew r neg (foldCmp u n W)))), dW := -1, dU := -1, dN := -1 }
        (Or.inl rfl) (by simp only [M, ac0Machine, evalAct, mkWork_tW, htW, tapeBits_at hk])]
      simp only [TapeState.applyAct, updTape, SignType.coe_neg_one, SignType.coe_zero, add_zero,
        sub_eq_add_neg]
      congr 1
      omega)
    (fun b => by
      rw [next_toCfg_of_action M w b _ _ (st0 + W)
        { next := .inr (.inr (.inl nextQ)), dW := 1, dU := 1, dN := 1 } (Or.inl rfl) (by
          simp only [M, ac0Machine, evalAct, mkWork_tW, htW,
            tapeBits_none (by omega : ¬ (0 ≤ (-1 : ℤ) ∧ (-1 : ℤ) < W))]
          cases hcmp : foldCmp u n W
          · have hlt : u < n := (foldCmp_lt_iff hu hn).mp hcmp
            simp only [nextQ, hlt, ↓reduceIte]
          · have hlt : ¬ u < n := by
              rw [← foldCmp_lt_iff hu hn, hcmp]
              decide
            simp only [nextQ, hlt, reduceCtorEq, ↓reduceIte]
            split_ifs <;> rfl
          · have hlt : ¬ u < n := by
              rw [← foldCmp_lt_iff hu hn, hcmp]
              decide
            simp only [nextQ, hlt, reduceCtorEq, ↓reduceIte]
            split_ifs <;> rfl)]
      simp only [TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_zero, add_zero, hts1,
        Nat.add_assoc])

/-- Phase 3 comparison primitive branching to `copyIdx`, `rej`, or `subFwd`. -/
theorem eval_cmp_run {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {W st0 u n : ℕ} (hu : u < 2 ^ W) (hn : n < 2 ^ W)
    (r : Fin (d + 1)) (neg : Bool) (ts : TapeState kTM)
    (htW : ts.tW = tapeBits W 0) (hpW : ts.pW = 0)
    (htN : ts.tN = tapeBits W n) (hpN : ts.pN = 0)
    (htU : ts.tU = tapeBits W u) (hpU : ts.pU = 0) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let nextQ : EvalSt d :=
      if u < n then .copyIdx r neg
      else if hr : r.val = 0 then .rej
      else .subFwd ⟨r.val - 1, by omega⟩ neg false
    DetExRun M w (1 + W + 1 + W + 1) (ts.toCfg (.inr (.inr (.inl (.checkInput r neg)))) st0)
      (ts.toCfg (.inr (.inr (.inl nextQ))) (st0 + (1 + W + 1 + W + 1))) := by
  intro M nextQ
  have hts0 : ({ ts with pW := (0 : ℤ), pU := (0 : ℤ), pN := (0 : ℤ) } : TapeState kTM) = ts := by
    apply TapeState.ext <;> simp only [hpW, hpU, hpN]
  have hfwd := detRun_fwd_up false M w (.inr (.inr (.inl (.cmpFwd r neg .eq))))
    (.inr (.inr (.inl (.cmpRew r neg (foldCmp u n W)))))
    (fun k => { ts with pW := (k : ℤ), pU := (k : ℤ), pN := (k : ℤ) })
    (fun k => .inr (.inr (.inl (.cmpFwd r neg (foldCmp u n k)))))
    ({ ts with pW := (W : ℤ) - 1, pU := (W : ℤ) - 1, pN := (W : ℤ) - 1 })
    W (st0 + 1) rfl (fun _ _ => rfl)
    (fun k hk b => by
      rw [next_toCfg_of_action M w b _ _ (st0 + 1 + k)
        { next := .inr (.inr (.inl (.cmpFwd r neg (updateCmp (foldCmp u n k) (u.testBit k)
            (n.testBit k))))), dW := 1, dU := 1, dN := 1 } (Or.inl rfl)
        (by simp only [M, ac0Machine, evalAct, mkWork_tW, mkWork_tU, mkWork_tN,
          htW, htU, htN, tapeBits_at hk, Option.getD_some])]
      simp only [TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_zero, add_zero,
        Nat.cast_add, Nat.cast_one, add_assoc]
      rfl)
    (fun b => by
      rw [next_toCfg_of_action M w b _ _ (st0 + 1 + W)
        { next := .inr (.inr (.inl (.cmpRew r neg (foldCmp u n W)))), dW := -1, dU := -1, dN := -1 }
        (Or.inl rfl) (by simp only [M, ac0Machine, evalAct, mkWork_tW, htW,
          tapeBits_none (by omega : ¬ (0 ≤ (W : ℤ) ∧ (W : ℤ) < W))])]
      simp only [TapeState.applyAct, updTape, SignType.coe_neg_one, SignType.coe_zero, add_zero,
        sub_eq_add_neg]
      congr 1)
  rw [Nat.cast_zero, hts0] at hfwd
  have hrew := eval_cmp_rew tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w) (st0 := st0 + 1 + (W + 1))
    hu hn r neg ts htW hpW hpN hpU
  have hres := ((DetRun.single false M w rfl fun b => by
    rw [next_toCfg_of_action M w b ts (.inr (.inr (.inl (.checkInput r neg)))) st0
      { next := .inr (.inr (.inl (.cmpFwd r neg .eq))) } (Or.inl rfl) rfl]
    simp only [TapeState.applyAct, updTape, SignType.coe_zero, add_zero]).trans
    hfwd rfl).trans hrew rfl
  rw [show 1 + (W + 1) + (W + 1) = 1 + W + 1 + W + 1 by omega,
    show st0 + 1 + (W + 1) + (W + 1) = st0 + (1 + W + 1 + W + 1) by omega] at hres
  exact hres

private def subPrefixTape (u n _W k : ℕ) (z : ℤ) : Option Bool :=
  if 0 ≤ z ∧ z < k then some ((subAcc u n k).1.testBit z.toNat) else none

private theorem subPrefixTape_zero (u n W : ℕ) : subPrefixTape u n W 0 = fun _ => none := by
  funext z
  simp only [subPrefixTape]
  rw [ite_eq_right_iff]
  intro h
  omega

private theorem subPrefixTape_update {u n W k : ℕ} :
    Function.update (subPrefixTape u n W k) (k : ℤ)
      (some (subBit (u.testBit k) (n.testBit k) (subAcc u n k).2)) =
    subPrefixTape u n W (k + 1) := by
  funext z
  by_cases hz : z = (k : ℤ)
  · subst hz
    rw [Function.update_self]
    simp only [subPrefixTape, Nat.cast_nonneg, Nat.cast_lt.mpr (Nat.lt_succ_self k), and_self,
      ↓reduceIte, Int.toNat_natCast, (subAcc_spec u n (k + 1)).2.2 k (Nat.lt_succ_self k)]
  · rw [Function.update_of_ne hz, subPrefixTape, subPrefixTape]
    split_ifs with h1 h2
    · have hk : z.toNat < k := by omega
      simp only [subAcc_testBit_lt hk, subAcc_testBit_lt (Nat.lt_succ_of_lt hk)]
    · omega
    · omega
    · rfl

private theorem subPrefixTape_eq {u n W : ℕ} (hu : u < 2 ^ W) (hn : n ≤ u) :
    subPrefixTape u n W W = tapeBits W (u - n) := by
  funext z
  simp only [subPrefixTape, tapeBits]
  split_ifs with hz
  · rw [subAcc_eq_sub hu hn]
  · rfl

private theorem eval_sub_fwd {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {W st0 u n : ℕ} (hu : u < 2 ^ W) (hn : n ≤ u)
    (r' : Fin d) (neg : Bool) (ts : TapeState kTM)
    (htN : ts.tN = tapeBits W n) (hpN : ts.pN = 0)
    (htW : ts.tW = tapeBits W 0) (hpW : ts.pW = 0)
    (htU : ts.tU = tapeBits W u) (hpU : ts.pU = 0)
    (htG : ts.tG = fun _ => none) (hpG : ts.pG = 0) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    DetExRun M w (W + 1)
      (ts.toCfg (.inr (.inr (.inl (.subFwd r' neg false)))) st0)
      (({ ts with
          pW := (W : ℤ) - 1, pU := (W : ℤ) - 1, pN := (W : ℤ) - 1,
          tG := tapeBits W (u - n), pG := (W : ℤ) - 1 } : TapeState kTM).toCfg
        (.inr (.inr (.inl (.subRew r' neg)))) (st0 + (W + 1))) := by
  intro M
  have hts0 : ({ ts with
      pW := (0 : ℤ), pU := (0 : ℤ), pN := (0 : ℤ),
      tG := subPrefixTape u n W 0, pG := (0 : ℤ) } : TapeState kTM) = ts := by
    apply TapeState.ext <;> simp only [hpW, hpU, hpN, htG, hpG, subPrefixTape_zero]
  have hfwd := detRun_fwd_up false M w (.inr (.inr (.inl (.subFwd r' neg false))))
    (.inr (.inr (.inl (.subRew r' neg))))
    (fun k =>
      ({ ts with
          pW := (k : ℤ), pU := (k : ℤ), pN := (k : ℤ),
          tG := subPrefixTape u n W k, pG := (k : ℤ) } : TapeState kTM))
    (fun k => .inr (.inr (.inl (.subFwd r' neg (subAcc u n k).2))))
    ({ ts with
        pW := (W : ℤ) - 1, pU := (W : ℤ) - 1, pN := (W : ℤ) - 1,
        tG := tapeBits W (u - n), pG := (W : ℤ) - 1 })
    W st0 (by simp only [subAcc_zero]) (fun _ _ => rfl)
    (fun k hk b => by
      rw [next_toCfg_of_action M w b _ (.inr (.inr (.inl (.subFwd r' neg (subAcc u n k).2))))
        (st0 + k)
        { next := .inr (.inr (.inl (.subFwd r' neg
          (subBorrow (u.testBit k) (n.testBit k) (subAcc u n k).2)))),
          wG := some (some (subBit (u.testBit k) (n.testBit k) (subAcc u n k).2)),
          dW := 1, dU := 1, dN := 1, dG := 1 }
        (Or.inl rfl) (by simp only [M, ac0Machine, evalAct, mkWork_tW, mkWork_tU, mkWork_tN,
          htW, htU, htN, tapeBits_at hk, Option.getD_some])]
      simp only [TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_zero, add_zero,
        subPrefixTape_update, subAcc_succ, Nat.cast_add, Nat.cast_one, add_assoc])
    (fun b => by
      rw [next_toCfg_of_action M w b _ _ (st0 + W)
        { next := .inr (.inr (.inl (.subRew r' neg))), dW := -1, dU := -1, dN := -1, dG := -1 }
        (Or.inl rfl) (by simp only [M, ac0Machine, evalAct, mkWork_tW, htW,
          tapeBits_none (by omega : ¬ (0 ≤ (W : ℤ) ∧ (W : ℤ) < W))])]
      simp only [TapeState.applyAct, updTape, SignType.coe_neg_one, SignType.coe_zero, add_zero,
        subPrefixTape_eq hu hn, sub_eq_add_neg, Nat.add_assoc])
  rwa [Nat.cast_zero, hts0] at hfwd

/-- Phase 3 subtraction primitive writing `tapeBits W (u - n)` onto `tG`. -/
theorem eval_sub_run {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {W st0 u n : ℕ} (hu : u < 2 ^ W) (hn : n ≤ u)
    (r' : Fin d) (neg : Bool) (ts : TapeState kTM)
    (htN : ts.tN = tapeBits W n) (hpN : ts.pN = 0)
    (htW : ts.tW = tapeBits W 0) (hpW : ts.pW = 0)
    (htU : ts.tU = tapeBits W u) (hpU : ts.pU = 0)
    (htG : ts.tG = fun _ => none) (hpG : ts.pG = 0) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    DetExRun M w (W + 1 + W + 1)
      (ts.toCfg (.inr (.inr (.inl (.subFwd r' neg false)))) st0)
      (({ ts with tG := tapeBits W (u - n) } : TapeState kTM).toCfg
        (.inr (.inr (.inr (⟨false, 1, .tapeG, .const0, .const0, .afterKind r' neg 0⟩, .initBnd))))
        (st0 + (W + 1 + W + 1))) := by
  intro M
  have hts1 : ({ ts with tG := tapeBits W (u - n), pW := 0, pU := 0, pN := 0, pG := 0 } :
      TapeState kTM) = { ts with tG := tapeBits W (u - n) } := by
    apply TapeState.ext <;> simp only [hpW, hpU, hpN, hpG]
  have hfwd := eval_sub_fwd tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w) (st0 := st0)
    hu hn r' neg ts htN hpN htW hpW htU hpU htG hpG
  have hrew := detRun_rew_down false M w (.inr (.inr (.inl (.subRew r' neg))))
    (.inr (.inr (.inr (⟨false, 1, .tapeG, .const0, .const0, .afterKind r' neg 0⟩, .initBnd))))
    (fun p => { ts with pW := p, pU := p, pN := p, tG := tapeBits W (u - n), pG := p })
    ({ ts with tG := tapeBits W (u - n) }) W (st0 + (W + 1)) rfl
    (fun k hk b => by
      rw [next_toCfg_of_action M w b _ _ _
        { next := .inr (.inr (.inl (.subRew r' neg))), dW := -1, dU := -1, dN := -1, dG := -1 }
        (Or.inl rfl) (by simp only [M, ac0Machine, evalAct, mkWork_tW, htW, tapeBits_at hk])]
      simp only [TapeState.applyAct, updTape, SignType.coe_neg_one, SignType.coe_zero, add_zero,
        sub_eq_add_neg]
      congr 1
      omega)
    (fun b => by
      rw [next_toCfg_of_action M w b _ _ (st0 + (W + 1) + W)
        { next := .inr (.inr (.inr (⟨false, 1, .tapeG, .const0, .const0, .afterKind r' neg 0⟩,
            .initBnd))), dW := 1, dU := 1, dN := 1, dG := 1 }
        (Or.inl rfl) (by simp only [M, ac0Machine, evalAct, mkWork_tW, htW,
          tapeBits_none (by omega : ¬ (0 ≤ (-1 : ℤ) ∧ (-1 : ℤ) < W))])]
      simp only [TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_zero, add_zero,
        neg_add_cancel, Nat.add_assoc, hts1])
  rw [Nat.add_assoc] at hrew
  exact hfwd.trans hrew rfl

private theorem tapeBits_lsbValue_snoc (bs : List Bool) (b : Bool) :
    Function.update (tapeBits bs.length (lsbValue bs)) (bs.length : ℤ) (some b) =
      tapeBits (bs ++ [b]).length (lsbValue (bs ++ [b])) := by
  have hlen : (bs ++ [b]).length = bs.length + 1 := by
    simp only [List.length_append, List.length_singleton]
  have hlt_snoc : bs.length < (bs ++ [b]).length := by
    rw [hlen]
    omega
  rw [hlen]
  funext z
  by_cases hz : z = (bs.length : ℤ)
  · subst hz
    simp only [Function.update_self, tapeBits, Nat.cast_nonneg, Nat.cast_add, Nat.cast_one,
      lt_add_one, and_self, ↓reduceIte, Int.toNat_natCast, testBit_lsbValue,
      List.getD_eq_getElem _ _ hlt_snoc,
      List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton]
  · rw [Function.update_of_ne hz, tapeBits, tapeBits]
    by_cases h1 : 0 ≤ z ∧ z < (bs.length : ℤ)
    · have h2 : 0 ≤ z ∧ z < ((bs.length + 1 : ℕ) : ℤ) := ⟨h1.1, by omega⟩
      have hz_lt : z.toNat < bs.length := by omega
      have hzt : z.toNat < (bs ++ [b]).length := lt_trans hz_lt hlt_snoc
      simp only [h1, h2, and_self, ↓reduceIte, testBit_lsbValue,
        List.getD_eq_getElem _ _ hz_lt,
        List.getD_eq_getElem _ _ hzt,
        List.getElem_append_left hz_lt]
    · have h2 : ¬ (0 ≤ z ∧ z < ((bs.length + 1 : ℕ) : ℤ)) := by omega
      simp only [h1, h2, ↓reduceIte]

private def setReg {kTM : ℕ} (ts : TapeState kTM) (isJ : Bool)
    (t : ℤ → Option Bool) (p : ℤ) : TapeState kTM :=
  if isJ then { ts with tJ := t, pJ := p } else { ts with tU' := t, pU' := p }

private def regActFwd {kTM : ℕ} {State : Type} (q : State) (isJ b : Bool) : TapeAct kTM State :=
  if isJ then { next := q, wJ := some (some b), dW := 1, dJ := 1 }
  else { next := q, wU' := some (some b), dW := 1, dU' := 1 }

private def regActDir {kTM : ℕ} {State : Type} (q : State) (isJ : Bool) (dir : SignType) :
    TapeAct kTM State :=
  if isJ then { next := q, dW := dir, dJ := dir }
  else { next := q, dW := dir, dU' := dir }

private theorem setReg_apply_fwd {kTM : ℕ} {State : Type} (ts : TapeState kTM) (isJ : Bool)
    (t : ℤ → Option Bool) (p pW : ℤ) (b : Bool) (q : State) :
    ({ setReg ts isJ t p with pW := pW } : TapeState kTM).applyAct (regActFwd q isJ b) =
      { setReg ts isJ (Function.update t p (some b)) (p + 1) with pW := pW + 1 } := by
  cases isJ
  · simp only [setReg, regActFwd, Bool.false_eq_true, ↓reduceIte, TapeState.applyAct, updTape,
      SignType.coe_one, SignType.coe_zero, add_zero]
  · simp only [setReg, regActFwd, ↓reduceIte, TapeState.applyAct, updTape, SignType.coe_one,
      SignType.coe_zero, add_zero]

private theorem setReg_apply_dir {kTM : ℕ} {State : Type} (ts : TapeState kTM) (isJ : Bool)
    (t : ℤ → Option Bool) (p pW : ℤ) (dir : SignType) (q : State) :
    ({ setReg ts isJ t p with pW := pW } : TapeState kTM).applyAct (regActDir q isJ dir) =
      { setReg ts isJ t (p + (dir : ℤ)) with pW := pW + (dir : ℤ) } := by
  cases isJ
  · simp only [setReg, regActDir, Bool.false_eq_true, ↓reduceIte, TapeState.applyAct, updTape,
      SignType.coe_zero, add_zero]
  · simp only [setReg, regActDir, ↓reduceIte, TapeState.applyAct, updTape, SignType.coe_zero,
      add_zero]

private theorem regActDir_next {kTM : ℕ} {State : Type} (q : State) (isJ : Bool)
    (dir : SignType) : (regActDir (kTM := kTM) q isJ dir).next = q := by
  cases isJ <;> rfl

private theorem regActFwd_next {kTM : ℕ} {State : Type} (q : State) (isJ b : Bool) :
    (regActFwd (kTM := kTM) q isJ b).next = q := by
  cases isJ <;> rfl

private theorem eval_guessReg_post {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {W st0 : ℕ} (isUniv isJ : Bool)
    (qFwd qRew : EvalSt d) (qEnd : AC0State Kw Cw d kTM StateTM)
    (hkFwd : ac0Kind (Kw := Kw) (Cw := Cw) (kTM := kTM) (StateTM := StateTM)
      (.inr (.inr (.inl qFwd))) = if isUniv then .universal else .existential)
    (hkRew : ac0Kind (Kw := Kw) (Cw := Cw) (kTM := kTM) (StateTM := StateTM)
      (.inr (.inr (.inl qRew))) = if isUniv then .universal else .existential)
    (hactFwd : ∀ ib wN wW wU wU' b,
      evalAct (Kw := Kw) (Cw := Cw) (d := d) (kTM := kTM) (StateTM := StateTM)
        qFwd ib wN wW wU wU' b =
      match wW with
      | some _ => regActFwd (.inr (.inr (.inl qFwd))) isJ b
      | none => regActDir (.inr (.inr (.inl qRew))) isJ (-1))
    (hactRew : ∀ ib wN wW wU wU' b,
      evalAct (Kw := Kw) (Cw := Cw) (d := d) (kTM := kTM) (StateTM := StateTM)
        qRew ib wN wW wU wU' b =
      match wW with
      | some _ => regActDir (.inr (.inr (.inl qRew))) isJ (-1)
      | none => regActDir qEnd isJ 1)
    (ts : TapeState kTM) (htW : ts.tW = tapeBits W 0) (hpW : ts.pW = 0)
    (hpR : (if isJ then ts.pJ else ts.pU') = 0)
    (bs : List Bool) (hbs : bs.length = W) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    DetRun isUniv M w (W + 2)
      (({ setReg ts isJ (tapeBits bs.length (lsbValue bs)) (bs.length : ℤ) with
          pW := (bs.length : ℤ) } : TapeState kTM).toCfg
        (.inr (.inr (.inl qFwd))) (st0 + bs.length))
      ((setReg ts isJ (tapeBits W (lsbValue bs)) 0).toCfg qEnd (st0 + (2 * W + 2))) := by
  intro M
  have hts1 : ({ setReg ts isJ (tapeBits W (lsbValue bs)) (-1 + 1) with pW := -1 + 1 } :
      TapeState kTM) = setReg ts isJ (tapeBits W (lsbValue bs)) 0 := by
    cases isJ
    · apply TapeState.ext <;>
        simp only [setReg, Bool.false_eq_true, ↓reduceIte, neg_add_cancel, hpW]
    · apply TapeState.ext <;> simp only [setReg, ↓reduceIte, neg_add_cancel, hpW]
  have hsw : DetRun isUniv M w 1
      (({ setReg ts isJ (tapeBits bs.length (lsbValue bs)) (bs.length : ℤ) with
          pW := (bs.length : ℤ) } : TapeState kTM).toCfg
        (.inr (.inr (.inl qFwd))) (st0 + bs.length))
      (({ setReg ts isJ (tapeBits W (lsbValue bs)) ((W : ℤ) - 1) with
          pW := (W : ℤ) - 1 } : TapeState kTM).toCfg
        (.inr (.inr (.inl qRew))) (st0 + W + 1)) := by
    refine DetRun.single isUniv M w hkFwd fun b => ?_
    rw [next_toCfg_of_action M w b _ (.inr (.inr (.inl qFwd))) (st0 + bs.length)
      (regActDir (.inr (.inr (.inl qRew))) isJ (-1)) (alt_or_of_eq hkFwd)
      (by
        have htW' : (setReg ts isJ (tapeBits W (lsbValue bs)) (W : ℤ)).tW = tapeBits W 0 := by
          cases isJ <;> exact htW
        simp only [M, ac0Machine, mkWork_tW, hbs, htW',
          tapeBits_none (by omega : ¬ (0 ≤ (W : ℤ) ∧ (W : ℤ) < W)), hactFwd])]
    rw [setReg_apply_dir]
    simp only [regActDir_next, hbs, SignType.coe_neg_one, sub_eq_add_neg]
  have hrew := detRun_rew_down isUniv M w (.inr (.inr (.inl qRew))) qEnd
    (fun p => { setReg ts isJ (tapeBits W (lsbValue bs)) p with pW := p })
    (setReg ts isJ (tapeBits W (lsbValue bs)) 0) W (st0 + W + 1) hkRew
    (fun k hk b => by
      rw [next_toCfg_of_action M w b _ (.inr (.inr (.inl qRew))) _
        (regActDir (.inr (.inr (.inl qRew))) isJ (-1)) (alt_or_of_eq hkRew)
        (by
          have htW' : (setReg ts isJ (tapeBits W (lsbValue bs)) (k : ℤ)).tW = tapeBits W 0 := by
            cases isJ <;> exact htW
          simp only [M, ac0Machine, mkWork_tW, htW', tapeBits_at hk, hactRew])]
      rw [setReg_apply_dir]
      simp only [regActDir_next, SignType.coe_neg_one, sub_eq_add_neg]
      congr 1
      omega)
    (fun b => by
      rw [next_toCfg_of_action M w b _ (.inr (.inr (.inl qRew))) _
        (regActDir qEnd isJ 1) (alt_or_of_eq hkRew)
        (by
          have htW' : (setReg ts isJ (tapeBits W (lsbValue bs)) (-1)).tW = tapeBits W 0 := by
            cases isJ <;> exact htW
          simp only [M, ac0Machine, mkWork_tW, htW',
            tapeBits_none (by omega : ¬ (0 ≤ (-1 : ℤ) ∧ (-1 : ℤ) < W)), hactRew])]
      rw [setReg_apply_dir]
      simp only [regActDir_next, SignType.coe_one, hts1, Nat.add_assoc])
  rw [show st0 + W + 1 + (W + 1) = st0 + (2 * W + 2) by omega] at hrew
  exact (show 1 + (W + 1) = W + 2 by omega) ▸ hsw.trans hrew hkRew

private theorem eval_guessReg_spec {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {W st0 : ℕ} (isUniv isJ : Bool)
    (qFwd qRew : EvalSt d) (qEnd : AC0State Kw Cw d kTM StateTM)
    (hkFwd : ac0Kind (Kw := Kw) (Cw := Cw) (kTM := kTM) (StateTM := StateTM)
      (.inr (.inr (.inl qFwd))) = if isUniv then .universal else .existential)
    (hkRew : ac0Kind (Kw := Kw) (Cw := Cw) (kTM := kTM) (StateTM := StateTM)
      (.inr (.inr (.inl qRew))) = if isUniv then .universal else .existential)
    (hkEnd : ac0Kind (Kw := Kw) (Cw := Cw) (kTM := kTM) (StateTM := StateTM) qEnd ≠
      if isUniv then .existential else .universal)
    (hactFwd : ∀ ib wN wW wU wU' b,
      evalAct (Kw := Kw) (Cw := Cw) (d := d) (kTM := kTM) (StateTM := StateTM)
        qFwd ib wN wW wU wU' b =
      match wW with
      | some _ => regActFwd (.inr (.inr (.inl qFwd))) isJ b
      | none => regActDir (.inr (.inr (.inl qRew))) isJ (-1))
    (hactRew : ∀ ib wN wW wU wU' b,
      evalAct (Kw := Kw) (Cw := Cw) (d := d) (kTM := kTM) (StateTM := StateTM)
        qRew ib wN wW wU wU' b =
      match wW with
      | some _ => regActDir (.inr (.inr (.inl qRew))) isJ (-1)
      | none => regActDir qEnd isJ 1)
    (ts : TapeState kTM) (htW : ts.tW = tapeBits W 0) (hpW : ts.pW = 0)
    (htR : (if isJ then ts.tJ else ts.tU') = fun _ => none)
    (hpR : (if isJ then ts.pJ else ts.pU') = 0) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    GuessRun isUniv M w W (2 * W + 2) (ts.toCfg (.inr (.inr (.inl qFwd))) st0)
      (fun v => (setReg ts isJ (tapeBits W v) 0).toCfg qEnd (st0 + (2 * W + 2))) := by
  intro M
  let cfgFwd (bs : List Bool) :=
    ({ setReg ts isJ (tapeBits bs.length (lsbValue bs)) (bs.length : ℤ) with
        pW := (bs.length : ℤ) } : TapeState kTM).toCfg
      (.inr (.inr (.inl qFwd)) : AC0State Kw Cw d kTM StateTM) (st0 + bs.length)
  have hc0 : cfgFwd [] = ts.toCfg (.inr (.inr (.inl qFwd))) st0 := by
    simp only [cfgFwd, List.length_nil, tapeBits_zero, Nat.cast_zero, add_zero]
    congr 1
    cases isJ
    · simp only [Bool.false_eq_true, ↓reduceIte] at htR hpR
      apply TapeState.ext <;>
        simp only [setReg, Bool.false_eq_true, ↓reduceIte, htR, hpR, hpW]
    · simp only [↓reduceIte] at htR hpR
      apply TapeState.ext <;> simp only [setReg, ↓reduceIte, htR, hpR, hpW]
  have hspec := GuessRun.of_spec isUniv M w W (W + 2) cfgFwd
    (fun v => (setReg ts isJ (tapeBits W v) 0).toCfg qEnd (st0 + (2 * W + 2)))
    (fun _ _ => hkFwd)
    (fun bs b hlen => by
      rw [next_toCfg_of_action M w b _ (.inr (.inr (.inl qFwd))) (st0 + bs.length)
        (regActFwd (.inr (.inr (.inl qFwd))) isJ b) (alt_or_of_eq hkFwd)
        (by
          have htW' : (setReg ts isJ (tapeBits bs.length (lsbValue bs)) (bs.length : ℤ)).tW =
              tapeBits W 0 := by
            cases isJ <;> exact htW
          simp only [M, ac0Machine, mkWork_tW, htW', tapeBits_at hlen, hactFwd])]
      rw [setReg_apply_fwd]
      simp only [cfgFwd, regActFwd_next, tapeBits_lsbValue_snoc, List.length_append,
        List.length_singleton, Nat.cast_add, Nat.cast_one, Nat.add_assoc])
    (fun bs hbs => eval_guessReg_post tm b0 b10 b11 Kw Cw d Kwpos Cwpos isUniv isJ
      qFwd qRew qEnd hkFwd hkRew hactFwd hactRew ts htW hpW hpR bs hbs)
    (fun _ _ => hkEnd)
  rw [hc0, show W + (W + 2) = 2 * W + 2 by omega] at hspec
  exact hspec

/-- Existentially guess the `W`-bit output wire `u` onto `tU'`. -/
theorem eval_guessOut_spec {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {W st0 : ℕ} (ts : TapeState kTM) (htW : ts.tW = tapeBits W 0) (hpW : ts.pW = 0)
    (htU' : ts.tU' = fun _ => none) (hpU' : ts.pU' = 0) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let qEnd : AC0State Kw Cw d kTM StateTM :=
      .inr (.inr (.inr (⟨false, 0, .tapeU', .const0, .const0, .afterOutput⟩, .initBnd)))
    GuessRun false M w W (2 * W + 2)
      (ts.toCfg (.inr (.inr (.inl .guessOutFwd))) st0)
      (fun v => ({ ts with tU' := tapeBits W v } : TapeState kTM).toCfg qEnd
        (st0 + (2 * W + 2))) := by
  intro M qEnd
  have hkEnd : ac0Kind (Kw := Kw) (Cw := Cw) (kTM := kTM) (StateTM := StateTM) qEnd ≠
      AltStateKind.universal := by
    simp only [qEnd, ac0Kind, Bool.false_eq_true, ↓reduceIte]
    decide
  have hts (v : ℕ) :
      (setReg ts false (tapeBits W v) 0 : TapeState kTM) = { ts with tU' := tapeBits W v } := by
    apply TapeState.ext <;> simp only [setReg, Bool.false_eq_true, ↓reduceIte, hpU']
  have h := eval_guessReg_spec tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w) (W := W) (st0 := st0)
    false false .guessOutFwd .guessOutRew qEnd rfl rfl hkEnd
    (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl) ts htW hpW htU' hpU'
  simpa only [hts] using h

/-- Deterministically flip evaluation polarity `neg` while keeping `u` on `tU'`. -/
theorem eval_guessNot_spec {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {W st0 : ℕ} (r' : Fin d) (neg : Bool) (ts : TapeState kTM)
    (htW : ts.tW = tapeBits W 0) (hpW : ts.pW = 0)
    (htU' : ts.tU' = fun _ => none) (hpU' : ts.pU' = 0) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let qEnd : AC0State Kw Cw d kTM StateTM :=
      .inr (.inr (.inr (⟨false, 2, .tapeG, .const0, .tapeU', .afterEdge false r' (!neg)⟩,
        .initBnd)))
    GuessRun false M w W (2 * W + 2)
      (ts.toCfg (.inr (.inr (.inl (.guessNotFwd r' neg)))) st0)
      (fun v => ({ ts with tU' := tapeBits W v } : TapeState kTM).toCfg qEnd
        (st0 + (2 * W + 2))) := by
  intro M qEnd
  have hkEnd : ac0Kind (Kw := Kw) (Cw := Cw) (kTM := kTM) (StateTM := StateTM) qEnd ≠
      AltStateKind.universal := by
    simp only [qEnd, ac0Kind, Bool.false_eq_true, ↓reduceIte]
    decide
  have hts (v : ℕ) :
      (setReg ts false (tapeBits W v) 0 : TapeState kTM) = { ts with tU' := tapeBits W v } := by
    apply TapeState.ext <;> simp only [setReg, Bool.false_eq_true, ↓reduceIte, hpU']
  have h := eval_guessReg_spec tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w) (W := W) (st0 := st0)
    false false (.guessNotFwd r' neg) (.guessNotRew r' neg) qEnd rfl rfl hkEnd
    (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl) ts htW hpW htU' hpU'
  simpa only [hts] using h

/-- Guess the `W`-bit child wire `u'` onto `tU'` and dispatch edge DCL verification. -/
theorem eval_guessU'_spec {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {W st0 : ℕ} (isUniv : Bool) (r' : Fin d) (neg : Bool) (ts : TapeState kTM)
    (htW : ts.tW = tapeBits W 0) (hpW : ts.pW = 0)
    (htU' : ts.tU' = fun _ => none) (hpU' : ts.pU' = 0) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let qEnd : AC0State Kw Cw d kTM StateTM :=
      .inr (.inr (.inr
        (⟨isUniv, 2, .tapeG, .tapeJ, .tapeU', .afterEdge isUniv r' neg⟩, .initBnd)))
    GuessRun isUniv M w W (2 * W + 2)
      (ts.toCfg (.inr (.inr (.inl (.guessU'Fwd isUniv r' neg)))) st0)
      (fun v => ({ ts with tU' := tapeBits W v } : TapeState kTM).toCfg qEnd
        (st0 + (2 * W + 2))) := by
  intro M qEnd
  have hkEnd : ac0Kind (Kw := Kw) (Cw := Cw) (kTM := kTM) (StateTM := StateTM) qEnd ≠
      if isUniv then .existential else .universal := by
    cases isUniv
    · simp only [qEnd, ac0Kind, Bool.false_eq_true, ↓reduceIte]
      decide
    · simp only [qEnd, ac0Kind, ↓reduceIte]
      decide
  have hts (v : ℕ) :
      (setReg ts false (tapeBits W v) 0 : TapeState kTM) = { ts with tU' := tapeBits W v } := by
    apply TapeState.ext <;> simp only [setReg, Bool.false_eq_true, ↓reduceIte, hpU']
  have h := eval_guessReg_spec tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w) (W := W) (st0 := st0)
    isUniv false (.guessU'Fwd isUniv r' neg) (.guessU'Rew isUniv r' neg) qEnd
    (by cases isUniv <;> rfl) (by cases isUniv <;> rfl) hkEnd
    (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl) ts htW hpW htU' hpU'
  simpa only [hts] using h

/-- Guess the `W`-bit child edge index `j` onto `tJ`. -/
theorem eval_guessJ_spec {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {W st0 : ℕ} (isUniv : Bool) (r' : Fin d) (neg : Bool) (ts : TapeState kTM)
    (htW : ts.tW = tapeBits W 0) (hpW : ts.pW = 0) (htJ : ts.tJ = fun _ => none) (hpJ : ts.pJ = 0) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let qEnd : AC0State Kw Cw d kTM StateTM := .inr (.inr (.inl (.guessU'Fwd isUniv r' neg)))
    GuessRun isUniv M w W (2 * W + 2)
      (ts.toCfg (.inr (.inr (.inl (.guessJFwd isUniv r' neg)))) st0)
      (fun j => ({ ts with tJ := tapeBits W j } : TapeState kTM).toCfg qEnd
        (st0 + (2 * W + 2))) := by
  intro M qEnd
  have hkEnd : ac0Kind (Kw := Kw) (Cw := Cw) (kTM := kTM) (StateTM := StateTM) qEnd ≠
      if isUniv then .existential else .universal := by
    cases isUniv
    · simp only [qEnd, ac0Kind, Bool.false_eq_true, ↓reduceIte]
      decide
    · simp only [qEnd, ac0Kind, ↓reduceIte]
      decide
  have hts (j : ℕ) :
      (setReg ts true (tapeBits W j) 0 : TapeState kTM) = { ts with tJ := tapeBits W j } := by
    apply TapeState.ext <;> simp only [setReg, ↓reduceIte, hpJ]
  have h := eval_guessReg_spec tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w) (W := W) (st0 := st0)
    isUniv true (.guessJFwd isUniv r' neg) (.guessJRew isUniv r' neg) qEnd
    (by cases isUniv <;> rfl) (by cases isUniv <;> rfl) hkEnd
    (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl) ts htW hpW htJ hpJ
  simpa only [hts] using h

private def clearPrefix (t0 : ℤ → Option Bool) (k : ℕ) (z : ℤ) : Option Bool :=
  if 0 ≤ z ∧ z < k then none else t0 z

private theorem clearPrefix_zero (t0 : ℤ → Option Bool) : clearPrefix t0 0 = t0 := by
  funext z
  simp only [clearPrefix, Nat.cast_zero]
  rw [ite_eq_right_iff]
  intro h
  omega

private theorem clearPrefix_eq {t0 : ℤ → Option Bool} {W : ℕ}
    (ht0 : ∀ z : ℤ, ¬ (0 ≤ z ∧ z < W) → t0 z = none) :
    clearPrefix t0 W = fun _ => none := by
  funext z
  simp only [clearPrefix]
  split_ifs with h
  · rfl
  · exact ht0 z h

private theorem clearPrefix_update (t0 : ℤ → Option Bool) (k : ℕ) :
    Function.update (clearPrefix t0 k) (k : ℤ) none = clearPrefix t0 (k + 1) := by
  funext z
  by_cases hz : z = (k : ℤ)
  · subst hz
    rw [Function.update_self, clearPrefix]
    simp only [Nat.cast_nonneg, Nat.cast_add, Nat.cast_one, lt_add_one, and_self, ↓reduceIte]
  · rw [Function.update_of_ne hz, clearPrefix, clearPrefix]
    split_ifs with h1 h2 <;> first | rfl | omega

private def setGJ {kTM : ℕ} (ts : TapeState kTM) (isJ : Bool)
    (t : ℤ → Option Bool) (p : ℤ) : TapeState kTM :=
  if isJ then { ts with tJ := t, pJ := p } else { ts with tG := t, pG := p }

private theorem eval_eraseGJ_run {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {W st0 : ℕ} (r' : Fin d) (neg isJ : Bool) (ts : TapeState kTM)
    (htW : ts.tW = tapeBits W 0) (hpW : ts.pW = 0)
    (htR : ∀ z : ℤ, ¬ (0 ≤ z ∧ z < W) → (if isJ then ts.tJ else ts.tG) z = none)
    (hpR : (if isJ then ts.pJ else ts.pG) = 0) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let qFwd : EvalSt d := if isJ then .eraseGJ2Fwd r' neg else .eraseGJ1Fwd r' neg
    let qNext : EvalSt d := if isJ then .moveU'ToUFwd r'.castSucc neg else .eraseGJ2Fwd r' neg
    DetExRun M w (W + 1 + (W + 1)) (ts.toCfg (.inr (.inr (.inl qFwd))) st0)
      ((setGJ ts isJ (fun _ => none) 0).toCfg (.inr (.inr (.inl qNext)))
        (st0 + (W + 1 + (W + 1)))) := by
  intro M qFwd qNext
  let qRew : EvalSt d := if isJ then .eraseGJ2Rew r' neg else .eraseGJ1Rew r' neg
  let t0 := if isJ then ts.tJ else ts.tG
  have hts0 : ({ setGJ ts isJ (clearPrefix t0 0) (0 : ℤ) with pW := (0 : ℤ) } :
      TapeState kTM) = ts := by
    cases isJ
    · simp only [Bool.false_eq_true, ↓reduceIte] at hpR
      apply TapeState.ext <;>
        simp only [setGJ, t0, Bool.false_eq_true, ↓reduceIte, hpW, hpR, clearPrefix_zero]
    · simp only [↓reduceIte] at hpR
      apply TapeState.ext <;> simp only [setGJ, t0, ↓reduceIte, hpW, hpR, clearPrefix_zero]
  let actFwd : TapeAct kTM (AC0State Kw Cw d kTM StateTM) :=
    if isJ then { next := .inr (.inr (.inl qFwd)), wJ := some none, dW := 1, dJ := 1 }
    else { next := .inr (.inr (.inl qFwd)), wG := some none, dW := 1, dG := 1 }
  let actRew (q : EvalSt d) (dir : SignType) : TapeAct kTM (AC0State Kw Cw d kTM StateTM) :=
    if isJ then { next := .inr (.inr (.inl q)), dW := dir, dJ := dir }
    else { next := .inr (.inr (.inl q)), dW := dir, dG := dir }
  have hkFwdEq : M.kind (.inr (.inr (.inl qFwd))) =
      if false then .universal else .existential := by
    cases isJ
    · simp only [M, ac0Machine, ac0Kind, qFwd, Bool.false_eq_true, ↓reduceIte]
    · simp only [M, ac0Machine, ac0Kind, qFwd, Bool.false_eq_true, ↓reduceIte]
  have hkFwd : M.kind (.inr (.inr (.inl qFwd))) = .existential ∨
      M.kind (.inr (.inr (.inl qFwd))) = .universal := alt_or_of_eq hkFwdEq
  have hkRewEq : M.kind (.inr (.inr (.inl qRew))) =
      if false then .universal else .existential := by
    cases isJ
    · simp only [M, ac0Machine, ac0Kind, qRew, Bool.false_eq_true, ↓reduceIte]
    · simp only [M, ac0Machine, ac0Kind, qRew, Bool.false_eq_true, ↓reduceIte]
  have hkRew : M.kind (.inr (.inr (.inl qRew))) = .existential ∨
      M.kind (.inr (.inr (.inl qRew))) = .universal := alt_or_of_eq hkRewEq
  have hfwd := detRun_fwd_up false M w (.inr (.inr (.inl qFwd))) (.inr (.inr (.inl qRew)))
    (fun k => { setGJ ts isJ (clearPrefix t0 k) (k : ℤ) with pW := (k : ℤ) })
    (fun _ => .inr (.inr (.inl qFwd)))
    ({ setGJ ts isJ (fun _ => none) ((W : ℤ) - 1) with pW := (W : ℤ) - 1 })
    W st0 rfl (fun _ _ => hkFwdEq)
    (fun k hk b => by
      rw [next_toCfg_of_action M w b _ _ (st0 + k) actFwd hkFwd (by
        cases isJ
        · simp only [M, ac0Machine, qFwd, actFwd, setGJ, Bool.false_eq_true, ↓reduceIte, evalAct,
            mkWork_tW, htW, tapeBits_at hk]
        · simp only [M, ac0Machine, qFwd, actFwd, setGJ, ↓reduceIte, evalAct, mkWork_tW, htW,
            tapeBits_at hk])]
      cases isJ
      · simp only [setGJ, actFwd, Bool.false_eq_true, ↓reduceIte, TapeState.applyAct, updTape,
          SignType.coe_one, SignType.coe_zero, add_zero, clearPrefix_update, Nat.cast_add,
          Nat.cast_one, add_assoc]
      · simp only [setGJ, actFwd, ↓reduceIte, TapeState.applyAct, updTape, SignType.coe_one,
          SignType.coe_zero, add_zero, clearPrefix_update, Nat.cast_add, Nat.cast_one, add_assoc])
    (fun b => by
      rw [next_toCfg_of_action M w b _ _ (st0 + W) (actRew qRew (-1)) hkFwd (by
        cases isJ
        · simp only [M, ac0Machine, qFwd, qRew, actRew, setGJ, Bool.false_eq_true, ↓reduceIte,
            evalAct, mkWork_tW, htW,
            tapeBits_none (by omega : ¬ (0 ≤ (W : ℤ) ∧ (W : ℤ) < W))]
        · simp only [M, ac0Machine, qFwd, qRew, actRew, setGJ, ↓reduceIte, evalAct, mkWork_tW,
            htW, tapeBits_none (by omega : ¬ (0 ≤ (W : ℤ) ∧ (W : ℤ) < W))])]
      cases isJ
      · simp only [Bool.false_eq_true, ↓reduceIte] at htR
        simp only [setGJ, actRew, Bool.false_eq_true, ↓reduceIte, t0, TapeState.applyAct, updTape,
          SignType.coe_neg_one, SignType.coe_zero, add_zero, clearPrefix_eq (ht0 := htR),
          sub_eq_add_neg]
        congr 1
      · simp only [↓reduceIte] at htR
        simp only [setGJ, actRew, ↓reduceIte, t0, TapeState.applyAct, updTape,
          SignType.coe_neg_one, SignType.coe_zero, add_zero, clearPrefix_eq (ht0 := htR),
          sub_eq_add_neg]
        congr 1)
  rw [Nat.cast_zero, hts0] at hfwd
  have hrew := detRun_rew_down false M w (.inr (.inr (.inl qRew))) (.inr (.inr (.inl qNext)))
    (fun p => { setGJ ts isJ (fun _ => none) p with pW := p })
    (setGJ ts isJ (fun _ => none) 0) W (st0 + (W + 1)) hkRewEq
    (fun k hk b => by
      rw [next_toCfg_of_action M w b _ _ _ (actRew qRew (-1)) hkRew (by
        cases isJ
        · simp only [M, ac0Machine, qRew, actRew, setGJ, Bool.false_eq_true, ↓reduceIte, evalAct,
            mkWork_tW, htW, tapeBits_at hk]
        · simp only [M, ac0Machine, qRew, actRew, setGJ, ↓reduceIte, evalAct, mkWork_tW, htW,
            tapeBits_at hk])]
      cases isJ
      · simp only [setGJ, actRew, Bool.false_eq_true, ↓reduceIte, TapeState.applyAct, updTape,
          SignType.coe_neg_one, SignType.coe_zero, add_zero, sub_eq_add_neg]
        congr 1
        omega
      · simp only [setGJ, actRew, ↓reduceIte, TapeState.applyAct, updTape, SignType.coe_neg_one,
          SignType.coe_zero, add_zero, sub_eq_add_neg]
        congr 1
        omega)
    (fun b => by
      rw [next_toCfg_of_action M w b _ _ (st0 + (W + 1) + W) (actRew qNext 1) hkRew (by
        cases isJ
        · simp only [M, ac0Machine, qRew, qNext, actRew, setGJ, Bool.false_eq_true, ↓reduceIte,
            evalAct, mkWork_tW, htW,
            tapeBits_none (by omega : ¬ (0 ≤ (-1 : ℤ) ∧ (-1 : ℤ) < W))]
        · simp only [M, ac0Machine, qRew, qNext, actRew, setGJ, ↓reduceIte, evalAct, mkWork_tW,
            htW, tapeBits_none (by omega : ¬ (0 ≤ (-1 : ℤ) ∧ (-1 : ℤ) < W))])]
      cases isJ
      · simp only [setGJ, actRew, Bool.false_eq_true, ↓reduceIte, TapeState.applyAct, updTape,
          SignType.coe_one, SignType.coe_zero, add_zero, neg_add_cancel, Nat.add_assoc]
        congr 1
        apply TapeState.ext <;> simp only [hpW]
      · simp only [setGJ, actRew, ↓reduceIte, TapeState.applyAct, updTape, SignType.coe_one,
          SignType.coe_zero, add_zero, neg_add_cancel, Nat.add_assoc]
        congr 1
        apply TapeState.ext <;> simp only [hpW])
  rw [Nat.add_assoc] at hrew
  exact hfwd.trans hrew hkRewEq

/-- Erase `tG` back to all blanks before returning to the output or gate loop. -/
theorem eval_eraseG_run {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {W st0 : ℕ} (r' : Fin d) (neg : Bool) (ts : TapeState kTM)
    (htW : ts.tW = tapeBits W 0) (hpW : ts.pW = 0)
    (htG : ∀ z : ℤ, ¬ (0 ≤ z ∧ z < W) → ts.tG z = none) (hpG : ts.pG = 0) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    DetExRun M w (W + 1 + (W + 1))
      (ts.toCfg (.inr (.inr (.inl (.eraseGJ1Fwd r' neg)))) st0)
      (({ ts with tG := fun _ => none } : TapeState kTM).toCfg
        (.inr (.inr (.inl (.eraseGJ2Fwd r' neg)))) (st0 + (W + 1 + (W + 1)))) := by
  have h := eval_eraseGJ_run tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w) (W := W) (st0 := st0)
    r' neg false ts htW hpW htG hpG
  simpa only [setGJ, Bool.false_eq_true, ↓reduceIte,
    show ({ ts with tG := fun _ => none, pG := 0 } : TapeState kTM) =
        { ts with tG := fun _ => none } from by
      apply TapeState.ext <;> simp only [hpG]] using h

/-- Erase `tJ` back to all blanks while advancing to `moveU'ToUFwd`. -/
theorem eval_eraseJ_run {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {W st0 : ℕ} (r' : Fin d) (neg : Bool) (ts : TapeState kTM)
    (htW : ts.tW = tapeBits W 0) (hpW : ts.pW = 0)
    (htJ : ∀ z : ℤ, ¬ (0 ≤ z ∧ z < W) → ts.tJ z = none) (hpJ : ts.pJ = 0) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    DetExRun M w (W + 1 + (W + 1))
      (ts.toCfg (.inr (.inr (.inl (.eraseGJ2Fwd r' neg)))) st0)
      (({ ts with tJ := fun _ => none } : TapeState kTM).toCfg
        (.inr (.inr (.inl (.moveU'ToUFwd r'.castSucc neg)))) (st0 + (W + 1 + (W + 1)))) := by
  have h := eval_eraseGJ_run tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w) (W := W) (st0 := st0)
    r' neg true ts htW hpW htJ hpJ
  simpa only [setGJ, ↓reduceIte,
    show ({ ts with tJ := fun _ => none, pJ := 0 } : TapeState kTM) =
        { ts with tJ := fun _ => none } from by
      apply TapeState.ext <;> simp only [hpJ]] using h

private def movePrefix (t0 : ℤ → Option Bool) (v k : ℕ) (z : ℤ) : Option Bool :=
  if 0 ≤ z ∧ z < k then some (v.testBit z.toNat) else t0 z

private theorem movePrefix_zero (t0 : ℤ → Option Bool) (v : ℕ) : movePrefix t0 v 0 = t0 := by
  funext z
  simp only [movePrefix, Nat.cast_zero]
  rw [ite_eq_right_iff]
  intro h
  omega

private theorem movePrefix_eq {t0 : ℤ → Option Bool} {v W : ℕ}
    (ht0 : ∀ z : ℤ, ¬ (0 ≤ z ∧ z < W) → t0 z = none) :
    movePrefix t0 v W = tapeBits W v := by
  funext z
  simp only [movePrefix, tapeBits]
  split_ifs with h
  · rfl
  · exact ht0 z h

private theorem movePrefix_update (t0 : ℤ → Option Bool) (v k : ℕ) :
    Function.update (movePrefix t0 v k) (k : ℤ) (some (v.testBit k)) = movePrefix t0 v (k + 1) := by
  funext z
  by_cases hz : z = (k : ℤ)
  · subst hz
    rw [Function.update_self, movePrefix]
    simp only [Nat.cast_nonneg, Nat.cast_add, Nat.cast_one, lt_add_one, and_self, ↓reduceIte,
      Int.toNat_natCast]
  · rw [Function.update_of_ne hz, movePrefix, movePrefix]
    split_ifs with h1 h2 <;> first | rfl | omega

private theorem eval_moveU'ToU_rew {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {W st0 v : ℕ} (r : Fin (d + 1)) (neg : Bool) (ts : TapeState kTM)
    (htW : ts.tW = tapeBits W 0) (hpW : ts.pW = 0) (hpU : ts.pU = 0) (hpU' : ts.pU' = 0) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    DetExRun M w (W + 1)
      (({ ts with
          pW := (W : ℤ) - 1, tU := tapeBits W v, pU := (W : ℤ) - 1,
          tU' := fun _ => none, pU' := (W : ℤ) - 1 } : TapeState kTM).toCfg
        (.inr (.inr (.inl (.moveU'ToURew r neg)))) st0)
      (({ ts with tU := tapeBits W v, tU' := fun _ => none } : TapeState kTM).toCfg
        (.inr (.inr (.inl (.checkInput r neg)))) (st0 + (W + 1))) := by
  intro M
  have hts1 : ({ ts with tU := tapeBits W v, tU' := fun _ => none, pW := 0, pU := 0, pU' := 0 } :
      TapeState kTM) = { ts with tU := tapeBits W v, tU' := fun _ => none } := by
    apply TapeState.ext <;> simp only [hpW, hpU, hpU']
  exact detRun_rew_down false M w (.inr (.inr (.inl (.moveU'ToURew r neg))))
    (.inr (.inr (.inl (.checkInput r neg))))
    (fun p => { ts with pW := p, tU := tapeBits W v, pU := p, tU' := fun _ => none, pU' := p })
    ({ ts with tU := tapeBits W v, tU' := fun _ => none }) W st0 rfl
    (fun k hk b => by
      rw [next_toCfg_of_action M w b _ _ _
        { next := .inr (.inr (.inl (.moveU'ToURew r neg))), dW := -1, dU := -1, dU' := -1 }
        (Or.inl rfl) (by simp only [M, ac0Machine, evalAct, mkWork_tW, htW, tapeBits_at hk])]
      simp only [TapeState.applyAct, updTape, SignType.coe_neg_one, SignType.coe_zero, add_zero,
        sub_eq_add_neg]
      congr 1
      omega)
    (fun b => by
      rw [next_toCfg_of_action M w b _ _ (st0 + W)
        { next := .inr (.inr (.inl (.checkInput r neg))), dW := 1, dU := 1, dU' := 1 }
        (Or.inl rfl) (by simp only [M, ac0Machine, evalAct, mkWork_tW, htW,
          tapeBits_none (by omega : ¬ (0 ≤ (-1 : ℤ) ∧ (-1 : ℤ) < W))])]
      simp only [TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_zero, add_zero,
        neg_add_cancel, hts1, Nat.add_assoc])

/-- Move the `W`-bit value on `tU'` onto `tU` and erase `tU'`. -/
theorem eval_moveU'ToU_run {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {W st0 v : ℕ} (r : Fin (d + 1)) (neg : Bool) (ts : TapeState kTM)
    (htW : ts.tW = tapeBits W 0) (hpW : ts.pW = 0)
    (htU : ∀ z : ℤ, ¬ (0 ≤ z ∧ z < W) → ts.tU z = none) (hpU : ts.pU = 0)
    (htU' : ts.tU' = tapeBits W v) (hpU' : ts.pU' = 0) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    DetExRun M w (W + 1 + (W + 1))
      (ts.toCfg (.inr (.inr (.inl (.moveU'ToUFwd r neg)))) st0)
      (({ ts with tU := tapeBits W v, tU' := fun _ => none } : TapeState kTM).toCfg
        (.inr (.inr (.inl (.checkInput r neg)))) (st0 + (W + 1 + (W + 1)))) := by
  intro M
  have hts0 : ({ ts with
      pW := (0 : ℤ), tU := movePrefix ts.tU v 0, pU := (0 : ℤ),
      tU' := clearPrefix (tapeBits W v) 0, pU' := (0 : ℤ) } : TapeState kTM) = ts := by
    apply TapeState.ext <;>
      simp only [hpW, hpU, hpU', htU', movePrefix_zero, clearPrefix_zero]
  have hfwd := detRun_fwd_up false M w (.inr (.inr (.inl (.moveU'ToUFwd r neg))))
    (.inr (.inr (.inl (.moveU'ToURew r neg))))
    (fun k =>
      ({ ts with
          pW := (k : ℤ), tU := movePrefix ts.tU v k, pU := (k : ℤ),
          tU' := clearPrefix (tapeBits W v) k, pU' := (k : ℤ) } : TapeState kTM))
    (fun _ => .inr (.inr (.inl (.moveU'ToUFwd r neg))))
    ({ ts with
        pW := (W : ℤ) - 1, tU := tapeBits W v, pU := (W : ℤ) - 1,
        tU' := fun _ => none, pU' := (W : ℤ) - 1 })
    W st0 rfl (fun _ _ => rfl)
    (fun k hk b => by
      have hread : clearPrefix (tapeBits W v) k (k : ℤ) = some (v.testBit k) := by
        simp only [clearPrefix, lt_self_iff_false, and_false, ↓reduceIte, tapeBits_at hk]
      rw [next_toCfg_of_action M w b _ _ (st0 + k)
        { next := .inr (.inr (.inl (.moveU'ToUFwd r neg))), wU := some (some (v.testBit k)),
          wU' := some none, dW := 1, dU := 1, dU' := 1 }
        (Or.inl rfl) (by
          simp only [M, ac0Machine, evalAct, mkWork_tW, mkWork_tU', htW, tapeBits_at hk, hread])]
      simp only [TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_zero, add_zero,
        movePrefix_update, clearPrefix_update, Nat.cast_add, Nat.cast_one, add_assoc])
    (fun b => by
      rw [next_toCfg_of_action M w b _ _ (st0 + W)
        { next := .inr (.inr (.inl (.moveU'ToURew r neg))), dW := -1, dU := -1, dU' := -1 }
        (Or.inl rfl) (by simp only [M, ac0Machine, evalAct, mkWork_tW, htW,
          tapeBits_none (by omega : ¬ (0 ≤ (W : ℤ) ∧ (W : ℤ) < W))])]
      simp only [TapeState.applyAct, updTape, SignType.coe_neg_one, SignType.coe_zero, add_zero,
        movePrefix_eq htU, clearPrefix_eq (fun z hz => tapeBits_none hz), sub_eq_add_neg]
      congr 1)
  rw [Nat.cast_zero, hts0] at hfwd
  have hrew := eval_moveU'ToU_rew tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w) (W := W)
    (st0 := st0 + (W + 1)) (v := v) r neg ts htW hpW hpU hpU'
  rw [Nat.add_assoc] at hrew
  exact hfwd.trans hrew rfl

/-- Copy `u < n` from `tU` to the index tape and read `w[u]`. -/
theorem eval_copyIdx_readIdx_run {kTM : ℕ} {StateTM : Type}
    (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {W st0 u : ℕ} (hu : u < 2 ^ W) (huw : u < w.length)
    (r : Fin (d + 1)) (neg : Bool) (ts : TapeState kTM)
    (htW : ts.tW = tapeBits W 0) (hpW : ts.pW = 0)
    (htU : ts.tU = tapeBits W u) (hpU : ts.pU = 0)
    (htIdx : ts.idxT = fun _ => none) (hpIdx : ts.idxP = 0) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    DetExRun M w (W + 2)
      (ts.toCfg (.inr (.inr (.inl (.copyIdx r neg)))) st0)
      (({ ts with idxT := tapeBits W u, idxP := (W : ℤ), pW := (W : ℤ), pU := (W : ℤ) } :
        TapeState kTM).toCfg (.inr (.inr (.inl (if w[u] == !neg then .acc else .rej))))
        (st0 + (W + 2))) := by
  intro M
  have hts0 : ({ ts with idxT := tapeBits 0 u, idxP := (0 : ℤ), pW := (0 : ℤ), pU := (0 : ℤ) } :
      TapeState kTM) = ts := by
    apply TapeState.ext <;> simp only [htIdx, hpIdx, hpW, hpU, tapeBits_zero]
  have hfwd := detRun_fwd_up false M w (.inr (.inr (.inl (.copyIdx r neg))))
    (.inr (.inr (.inl (.readIdx neg))))
    (fun k => { ts with idxT := tapeBits k u, idxP := (k : ℤ), pW := (k : ℤ), pU := (k : ℤ) })
    (fun _ => .inr (.inr (.inl (.copyIdx r neg))))
    ({ ts with idxT := tapeBits W u, idxP := (W : ℤ), pW := (W : ℤ), pU := (W : ℤ) })
    W st0 rfl (fun _ _ => rfl)
    (fun k hk b => by
      rw [next_toCfg_of_action M w b _ _ (st0 + k)
        { next := .inr (.inr (.inl (.copyIdx r neg))), iWrite := some (some (u.testBit k)),
          iDir := 1, dW := 1, dU := 1 } (Or.inl rfl)
        (by simp only [M, ac0Machine, evalAct, mkWork_tW, mkWork_tU, htW, htU, tapeBits_at hk])]
      simp only [TapeState.applyAct, updTape, SignType.coe_one, SignType.coe_zero, add_zero,
        tapeBits_update_bit, Nat.cast_add, Nat.cast_one, add_assoc])
    (fun b => by
      rw [next_toCfg_of_action M w b _ _ (st0 + W)
        { next := .inr (.inr (.inl (.readIdx neg))) } (Or.inl rfl) (by
          simp only [M, ac0Machine, evalAct, mkWork_tW, htW,
            tapeBits_none (by omega : ¬ (0 ≤ (W : ℤ) ∧ (W : ℤ) < W))])]
      simp only [TapeState.applyAct, updTape, SignType.coe_zero, add_zero, Nat.add_assoc])
  rw [Nat.cast_zero, hts0] at hfwd
  have hread : DetExRun M w 1
      (({ ts with idxT := tapeBits W u, idxP := (W : ℤ), pW := (W : ℤ), pU := (W : ℤ) } :
          TapeState kTM).toCfg (.inr (.inr (.inl (.readIdx neg)))) (st0 + (W + 1)))
      (({ ts with idxT := tapeBits W u, idxP := (W : ℤ), pW := (W : ℤ), pU := (W : ℤ) } :
          TapeState kTM).toCfg
        (.inr (.inr (.inl (if w[u] == !neg then .acc else .rej)))) (st0 + (W + 1) + 1)) :=
    DetRun.single false M w rfl fun b => by
      have haddr :
          (({ ts with idxT := tapeBits W u, idxP := (W : ℤ), pW := (W : ℤ), pU := (W : ℤ) } :
              TapeState kTM).toCfg
            (.inr (.inr (.inl (.readIdx neg))) : AC0State Kw Cw d kTM StateTM)
            (st0 + (W + 1))).indexAddr = u :=
        lsbValue_readIndexBits_tapeBits (by
          dsimp only [TapeState.toCfg]
          omega) hu
      rw [next_toCfg_of_action M w b
        ({ ts with idxT := tapeBits W u, idxP := (W : ℤ), pW := (W : ℤ), pU := (W : ℤ) } :
          TapeState kTM)
        (.inr (.inr (.inl (.readIdx neg)))) (st0 + (W + 1))
        { next := .inr (.inr (.inl (if w[u] == !neg then .acc else .rej))) } (Or.inl rfl)
        (by simp only [M, ac0Machine, evalAct, haddr, List.getElem?_eq_getElem huw])]
      simp only [TapeState.applyAct, updTape, SignType.coe_zero, add_zero]
  rw [Nat.add_assoc] at hread
  exact (show W + 1 + 1 = W + 2 by omega) ▸ hfwd.trans hread rfl

end Cslib.Circuits.Boolean.UniformAC0Converse
