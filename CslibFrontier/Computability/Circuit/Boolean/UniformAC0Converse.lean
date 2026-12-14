/-
Copyright (c) 2026 Nick L. Leppelmeier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nick L. Leppelmeier
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.UniformAC0

import Cslib.Computability.Circuit.Depth
import Cslib.Foundations.Data.Nat.PolynomialBound
import CslibFrontier.Computability.Circuit.Boolean.UniformAC0Converse.Machine
import CslibFrontier.Computability.Circuit.Boolean.UniformAC0Converse.Setup
import CslibFrontier.Computability.Circuit.Boolean.UniformAC0Converse.DCL
import CslibFrontier.Computability.Complexity.Classes.LogarithmicTimeHierarchy.AlternatingLogTime
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `DLOGTIME`-uniform `AC⁰ = LH`: converse inclusion

This module proves the converse inclusion `DLOGTIMEUniformAC0 ⊆ Complexity.LH encBits`
(`Cslib.Circuits.Boolean.DLOGTIMEUniformAC0_subset_LH`) of the Barrington–Immerman–Straubing
characterization and concludes `DLOGTIMEUniformAC0 = Complexity.LH encBits`
(`Cslib.Circuits.Boolean.DLOGTIMEUniformAC0_eq_LH`), completing Issue #15177 alongside
`Cslib.Circuits.Boolean.LH_subset_DLOGTIMEUniformAC0` in
`CslibFrontier.Computability.Circuit.Boolean.UniformAC0`.

## Module organization

The construction and verification of `ac0Machine` are split across three helper modules imported
privately so that only `DLOGTIMEUniformAC0_subset_LH` and `DLOGTIMEUniformAC0_eq_LH` are
re-exported:

* `CslibFrontier.Computability.Circuit.Boolean.UniformAC0Converse.Machine`: `9 + 2 * kTM`-tape
  `RandomAccessAltMachine` (`ac0Machine`), binary accumulators, and single-step equations.
* `CslibFrontier.Computability.Circuit.Boolean.UniformAC0Converse.Setup`: Phases 1–3
  (`ac0Machine_short`, `FindMax` length discovery, width/length initialization, and register
  primitives).
* `CslibFrontier.Computability.Circuit.Boolean.UniformAC0Converse.DCL`: Phase 4 binary DCL
  query serialization, linear-time TM simulation, and origin-bracketed tape cleanup.

## References

* [D. A. M. Barrington, N. Immerman, H. Straubing, *On Uniformity within NC¹*]
  [BarringtonImmermanStraubing1990]
* [H. Vollmer, *Introduction to Circuit Complexity*, Definition 4.28][Vollmer1999]
* [N. Immerman, *Descriptive Complexity*, Theorem 5.30][Immerman1999]
-/

public section

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity
open Cslib.Complexity.RandomAccessAltMachine _root_.Turing _root_.Turing.MultiTapeTM

namespace Cslib.Circuits.Boolean

/-! ### Phase 5: Alternating circuit evaluation and `DLOGTIMEUniformAC0 = Complexity.LH encBits` -/

private theorem indicator_edge_eq_true {C : ∀ n, Circuit Unbounded.signature n 1}
    {n : ℕ} (g : Fin (C n).size) (j u' : ℕ) :
    MultiTapeTM.indicator (ac0DirectConnectionLanguage C) ⟨2, n, g.val, j, u'⟩ = true ↔
      ∃ hj : j < ((C n).program.lines g).op.arity,
        (((C n).program.lines g).wires ⟨j, hj⟩).toNat = u' := by
  rw [MultiTapeTM.indicator]
  split_ifs with h
  · exact ⟨fun _ => h.2, fun _ => rfl⟩
  · exact ⟨fun _ => by contradiction, fun he => False.elim (h ⟨g.isLt, he⟩)⟩

private theorem indicator_kind_eq_true {C : ∀ n, Circuit Unbounded.signature n 1}
    {n : ℕ} (g : Fin (C n).size) (k : ℕ)
    (hk : (AC0GateKind.ofOp ((C n).program.lines g).op).toNat = k) :
    MultiTapeTM.indicator (ac0DirectConnectionLanguage C) ⟨1, n, g.val, k, 0⟩ = true := by
  rw [MultiTapeTM.indicator]
  split_ifs with h
  · rfl
  · exact False.elim (h ⟨g.isLt, hk, rfl⟩)

private theorem indicator_kind_eq_false {C : ∀ n, Circuit Unbounded.signature n 1}
    {n : ℕ} (g : Fin (C n).size) (k : ℕ)
    (hk : (AC0GateKind.ofOp ((C n).program.lines g).op).toNat ≠ k) :
    MultiTapeTM.indicator (ac0DirectConnectionLanguage C) ⟨1, n, g.val, k, 0⟩ = false := by
  simp only [MultiTapeTM.indicator, ite_eq_right_iff, Bool.true_eq_false, imp_false]
  intro ⟨_, h, _⟩
  exact hk h

private theorem eval_edge_argJ {kTM : ℕ} {W n u g j0 u' : ℕ} (argJ : ArgSrc) (ts : TapeState kTM)
    (tJ : ℤ → Option Bool) (htJ_eq : ts.tJ = tJ) (hpJ : ts.pJ = 0)
    (ha1 : match argJ.constFin with
      | some c => j0 = c.val | none => argJ = .tapeJ ∧ tJ = tapeBits W j0) :
    argJ.eval n u g j0 u' = j0 ∧
    (match argJ.constFin with
      | some _ => True | none => ts.HasSrc argJ W (argJ.eval n u g j0 u')) := by
  cases hcf : argJ.constFin with
  | some c =>
    rw [hcf] at ha1
    refine ⟨?_, trivial⟩
    cases argJ <;> simp only [Option.some.injEq, reduceCtorEq] at hcf
    · exact (congrArg Fin.val hcf).trans ha1.symm
    · exact (congrArg Fin.val hcf).trans ha1.symm
    · exact (congrArg Fin.val hcf).trans ha1.symm
  | none =>
    rw [hcf] at ha1
    rcases ha1 with ⟨rfl, rfl⟩
    exact ⟨rfl, htJ_eq, hpJ⟩

private theorem eval_edge_none {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    {w : List Bool} {st0 S T : ℕ} (r' : Fin d) (neg' isUniv : Bool)
    (argJ : ArgSrc) (ts : TapeState kTM)
    (hdr : DetRun isUniv (ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos) w S
      (ts.toCfg (.inr (.inr (.inr
        (⟨isUniv, 2, .tapeG, argJ, .tapeU', .afterEdge isUniv r' neg'⟩, .initBnd)))) st0)
      (ts.toCfg (ac0ReturnCont false (.afterEdge isUniv r' neg')) (st0 + S)))
    (hST : S ≤ T) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let call : DCLCall d := ⟨isUniv, 2, .tapeG, argJ, .tapeU', .afterEdge isUniv r' neg'⟩
    (∀ coins : List Bool, coins.length = T →
      M.IsHalted (M.stepCoins w coins (ts.toCfg (.inr (.inr (.inr (call, .initBnd)))) st0)).state ∧
      M.altCount w coins (ts.toCfg (.inr (.inr (.inr (call, .initBnd)))) st0) ≤
        (if isUniv then 1 else 0) + 2 * r'.val) ∧
    (M.AcceptsWithin w T (ts.toCfg (.inr (.inr (.inr (call, .initBnd)))) st0) ↔
      isUniv = true) := by
  intro M call
  have hf := DetRun.finish_halt (T := T) (P := isUniv = true) hdr hST
    (by
      cases isUniv
      · exact Or.inr (by dsimp only [M, ac0Machine, ac0Kind, ac0ReturnCont]; rfl)
      · exact Or.inl (by dsimp only [M, ac0Machine, ac0Kind, ac0ReturnCont]; rfl))
    (by
      cases isUniv
      · dsimp only [M, ac0Machine, ac0Kind, ac0ReturnCont]
        exact ⟨(fun h => by cases h), fun h => by cases h⟩
      · dsimp only [M, ac0Machine, ac0Kind, ac0ReturnCont]
        exact ⟨fun _ => rfl, fun _ => rfl⟩)
  exact ⟨fun coins hc => ⟨(hf.1 coins hc).1, le_trans (hf.1 coins hc).2 (Nat.zero_le _)⟩, hf.2⟩

private theorem eval_edge_spec {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d c₁ c₂ : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    (C : ∀ n, Circuit Unbounded.signature n 1) (sTM : ℕ → ℕ)
    (htm : ∀ q, tm.ComputesInTimeAndSpace (encTC0DCLQuery q)
      [MultiTapeTM.indicator (ac0DirectConnectionLanguage C) q]
      (c₁ * (encTC0DCLQuery q).length + c₂) (sTM (encTC0DCLQuery q).length))
    {w : List Bool} {W st0 u j0 u' Tchild : ℕ} (hW : 2 ≤ W)
    (hn : w.length < 2 ^ W) (hu : u < 2 ^ W) (hj0 : j0 < 2 ^ W) (hu' : u' < 2 ^ W)
    (r' : Fin d) (neg' isUniv : Bool) (argJ : ArgSrc) (g : Fin (C w.length).size)
    (hgW : g.val < 2 ^ W) (tJ : ℤ → Option Bool) (htJ : ∀ z : ℤ, ¬ (0 ≤ z ∧ z < W) → tJ z = none)
    (ha1 : match argJ.constFin with
      | some c => j0 = c.val | none => argJ = .tapeJ ∧ tJ = tapeBits W j0)
    (ih : ∀ (hj : j0 < ((C w.length).program.lines g).op.arity)
      (_hu_eq : (((C w.length).program.lines g).wires ⟨j0, hj⟩).toNat = u') (st1 : ℕ),
      let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
      let ts1 : TapeState kTM :=
        { tN := tapeBits W w.length, tW := tapeBits W 0, tU := tapeBits W u' }
      (∀ coins : List Bool, coins.length = Tchild →
        M.IsHalted (M.stepCoins w coins
          (ts1.toCfg (.inr (.inr (.inl (.checkInput r'.castSucc neg')))) st1)).state ∧
        M.altCount w coins
          (ts1.toCfg (.inr (.inr (.inl (.checkInput r'.castSucc neg')))) st1) ≤ 2 * r'.val) ∧
      (M.AcceptsWithin w Tchild
          (ts1.toCfg (.inr (.inr (.inl (.checkInput r'.castSucc neg')))) st1) ↔
        (C w.length).program.trace Unbounded.interpretation (fun i => w[i.val])
          (((C w.length).program.lines g).wires ⟨j0, hj⟩) = !neg')) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let Ddcl := (46 + 7 * c₁ + kTM * (35 * c₁)) * W +
      (62 + 8 * c₁ + c₂ + kTM * (40 * c₁ + 5 * c₂ + 10))
    let call : DCLCall d := ⟨isUniv, 2, .tapeG, argJ, .tapeU', .afterEdge isUniv r' neg'⟩
    let ts : TapeState kTM :=
      { tN := tapeBits W w.length, tW := tapeBits W 0, tU := tapeBits W u,
        tG := tapeBits W g.val, tJ := tJ, tU' := tapeBits W u' }
    let T := Ddcl + (6 * W + 6) + Tchild
    (∀ coins : List Bool, coins.length = T →
      M.IsHalted (M.stepCoins w coins (ts.toCfg (.inr (.inr (.inr (call, .initBnd)))) st0)).state ∧
      M.altCount w coins (ts.toCfg (.inr (.inr (.inr (call, .initBnd)))) st0) ≤
        (if isUniv then 1 else 0) + 2 * r'.val) ∧
    (M.AcceptsWithin w T (ts.toCfg (.inr (.inr (.inr (call, .initBnd)))) st0) ↔
      match (MultiTapeTM.indicator (ac0DirectConnectionLanguage C)
          ⟨2, w.length, g.val, j0, u'⟩) with
      | true => ∃ hj : j0 < ((C w.length).program.lines g).op.arity,
          (C w.length).program.trace Unbounded.interpretation (fun i => w[i.val])
            (((C w.length).program.lines g).wires ⟨j0, hj⟩) = !neg'
      | false => isUniv = true) := by
  intro M Ddcl call ts T
  have hargJ := eval_edge_argJ (W := W) (n := w.length) (u := u) (g := g.val) (j0 := j0) (u' := u')
    argJ ts tJ rfl rfl ha1
  obtain ⟨S, hS, hdr⟩ := dcl_run_bnd tm b0 b10 b11 Kw Cw d c₁ c₂ Kwpos Cwpos C sTM htm
    (st0 := st0) hW hn hu hgW hj0 hu' call ts rfl rfl rfl rfl rfl rfl rfl rfl
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) rfl rfl ⟨rfl, rfl⟩
    (by dsimp only [call]; exact hargJ.2) ⟨rfl, rfl⟩
  dsimp only [call] at hdr
  rw [hargJ.1] at hdr
  simp only [Fin.val_two] at hdr
  cases hout : MultiTapeTM.indicator (ac0DirectConnectionLanguage C) ⟨2, w.length, g.val, j0, u'⟩
  · rw [hout] at hdr
    exact eval_edge_none tm b0 b10 b11 Kw Cw d Kwpos Cwpos r' neg' isUniv argJ ts hdr (by omega)
  · rw [hout] at hdr
    obtain ⟨hj, hw⟩ := (indicator_edge_eq_true g j0 u').mp hout
    have h1 := eval_eraseG_run tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w) (W := W)
      (st0 := st0 + S) r' neg' ts rfl rfl (fun _ hz => tapeBits_none hz) rfl
    have h2 := eval_eraseJ_run tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w) (W := W)
      (st0 := st0 + S + (W + 1 + (W + 1))) r' neg'
      ({ tN := tapeBits W w.length, tW := tapeBits W 0, tU := tapeBits W u,
         tJ := tJ, tU' := tapeBits W u' } : TapeState kTM) rfl rfl htJ rfl
    have h3 := eval_moveU'ToU_run tm b0 b10 b11 Kw Cw d Kwpos Cwpos
      (w := w) (W := W) (st0 := st0 + S + (W + 1 + (W + 1)) + (W + 1 + (W + 1)))
      r'.castSucc neg'
      ({ tN := tapeBits W w.length, tW := tapeBits W 0, tU := tapeBits W u,
         tU' := tapeBits W u' } : TapeState kTM) rfl rfl (fun _ hz => tapeBits_none hz) rfl rfl rfl
    have hclean : DetExRun M w (6 * W + 6)
        (ts.toCfg (.inr (.inr (.inl (.eraseGJ1Fwd r' neg')))) (st0 + S))
        (({ tN := tapeBits W w.length, tW := tapeBits W 0, tU := tapeBits W u' } :
          TapeState kTM).toCfg (.inr (.inr (.inl (.checkInput r'.castSucc neg'))))
          (st0 + S + (6 * W + 6))) := by
      have hc := (h1.trans h2 rfl).trans h3 rfl
      have h6 : W + (1 + (W + (1 + (W + (1 + (W + (1 + (W + (1 + (W + 1)))))))))) =
          6 * W + 6 := by omega
      simpa only [h6, Nat.add_assoc] using hc
    have hseq1 := DetRun.seq_spec hclean (by omega : 6 * W + 6 + Tchild ≤ T - S)
      (ih hj hw (st0 + S + (6 * W + 6)))
    have hseq0 := DetRun.seq_spec hdr (by omega : S + (T - S) ≤ T) hseq1
    refine ⟨fun coins hc => ⟨(hseq0.1 coins hc).1, by
      have ha := (hseq0.1 coins hc).2
      dsimp only [M, ts, ac0Machine, TapeState.toCfg] at ha ⊢
      dsimp only [ac0Kind, ac0ReturnCont] at ha
      cases isUniv <;>
        simp only [Bool.false_eq_true, reduceCtorEq, ↓reduceIte, zero_add] at ha ⊢ <;> omega⟩, ?_⟩
    rw [hseq0.2]
    exact ⟨fun h => ⟨hj, h⟩, fun ⟨_, h'⟩ => h'⟩

private theorem eval_not_guess {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d c₁ c₂ : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    (C : ∀ n, Circuit Unbounded.signature n 1) (sTM : ℕ → ℕ)
    (htm : ∀ q, tm.ComputesInTimeAndSpace (encTC0DCLQuery q)
      [MultiTapeTM.indicator (ac0DirectConnectionLanguage C) q]
      (c₁ * (encTC0DCLQuery q).length + c₂) (sTM (encTC0DCLQuery q).length))
    {w : List Bool} {W st1 Tchild Trem : ℕ} (hW : 2 ≤ W)
    (hn : w.length < 2 ^ W) (hsz : w.length + (C w.length).size < 2 ^ W)
    (r' : Fin d) (neg : Bool) (g : Fin (C w.length).size)
    (hop : ((C w.length).program.lines g).op = .not)
    (ih : ∀ (w' : Wire w.length (C w.length).size) (neg' : Bool) (st2 : ℕ),
      (C w.length).program.wireDepths w' ≤ r'.val →
      let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
      let ts1 : TapeState kTM :=
        { tN := tapeBits W w.length, tW := tapeBits W 0, tU := tapeBits W w'.toNat }
      (∀ coins : List Bool, coins.length = Tchild →
        M.IsHalted (M.stepCoins w coins
          (ts1.toCfg (.inr (.inr (.inl (.checkInput r'.castSucc neg')))) st2)).state ∧
        M.altCount w coins
          (ts1.toCfg (.inr (.inr (.inl (.checkInput r'.castSucc neg')))) st2) ≤ 2 * r'.val) ∧
      (M.AcceptsWithin w Tchild
          (ts1.toCfg (.inr (.inr (.inl (.checkInput r'.castSucc neg')))) st2) ↔
        (C w.length).program.trace Unbounded.interpretation (fun i => w[i.val]) w' = !neg'))
    (hdep : (C w.length).program.wireDepths
      (((C w.length).program.lines g).wires ⟨0, by simp [hop]⟩) ≤ r'.val)
    (hrem : (2 * W + 2) + ((46 + 7 * c₁ + kTM * (35 * c₁)) * W +
      (62 + 8 * c₁ + c₂ + kTM * (40 * c₁ + 5 * c₂ + 10)) + (6 * W + 6) + Tchild) ≤ Trem) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let ts : TapeState kTM :=
      { tN := tapeBits W w.length, tW := tapeBits W 0,
        tU := tapeBits W (w.length + g.val), tG := tapeBits W g.val }
    (∀ coins : List Bool, coins.length = Trem →
      M.IsHalted (M.stepCoins w coins
        (ts.toCfg (.inr (.inr (.inl (.guessNotFwd r' neg)))) st1)).state ∧
      M.altCount w coins
        (ts.toCfg (.inr (.inr (.inl (.guessNotFwd r' neg)))) st1) ≤ 2 * r'.val) ∧
    (M.AcceptsWithin w Trem (ts.toCfg (.inr (.inr (.inl (.guessNotFwd r' neg)))) st1) ↔
      ∃ u' < 2 ^ W,
        (((C w.length).program.lines g).wires ⟨0, by simp [hop]⟩).toNat = u' ∧
        (C w.length).program.trace Unbounded.interpretation (fun i => w[i.val])
          (((C w.length).program.lines g).wires ⟨0, by simp [hop]⟩) = neg) := by
  intro M ts
  have hguess := eval_guessNot_spec tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w) (W := W)
    (st0 := st1) r' neg ts rfl rfl rfl rfl
  have hgs := GuessRun.seq_spec (isUniv := false)
    (P := fun u' =>
      (((C w.length).program.lines g).wires ⟨0, by simp [hop]⟩).toNat = u' ∧
      (C w.length).program.trace Unbounded.interpretation (fun i => w[i.val])
        (((C w.length).program.lines g).wires ⟨0, by simp [hop]⟩) = neg)
    hguess.1 hguess.2 hrem fun u' hu' => by
    have hedge := eval_edge_spec tm b0 b10 b11 Kw Cw d c₁ c₂ Kwpos Cwpos C sTM htm
      (w := w) (W := W) (st0 := st1 + (2 * W + 2)) (u := w.length + g.val) (j0 := 0)
      (u' := u') (Tchild := Tchild) hW hn (by omega) (Nat.two_pow_pos W) hu' r' (!neg) false
      .const0 g (by omega) (fun _ => none) (fun _ _ => rfl) rfl fun hj hw st2 =>
        by simpa only [hw] using ih (((C w.length).program.lines g).wires ⟨0, hj⟩) (!neg) st2 hdep
    refine ⟨fun coins hc => ⟨(hedge.1 coins hc).1,
      by simpa only [Bool.false_eq_true, ↓reduceIte, zero_add] using (hedge.1 coins hc).2⟩, ?_⟩
    rw [hedge.2]
    cases he : MultiTapeTM.indicator (ac0DirectConnectionLanguage C) ⟨2, w.length, g.val, 0, u'⟩
    · have hne : u' ≠ (((C w.length).program.lines g).wires ⟨0, by simp [hop]⟩).toNat :=
          fun heq => by
        have ht := (indicator_edge_eq_true g 0 u').mpr ⟨by simp [hop], heq.symm⟩
        rw [he] at ht
        cases ht
      simp [hne.symm]
    · obtain ⟨hj, hw⟩ := (indicator_edge_eq_true g 0 u').mp he
      exact ⟨fun ⟨_, h'⟩ => ⟨hw, by simpa only [Bool.not_not] using h'⟩,
        fun ⟨_, h'⟩ => ⟨hj, by simpa only [Bool.not_not] using h'⟩⟩
  simpa only [Bool.false_eq_true, ↓reduceIte] using hgs

private theorem eval_not_spec {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d c₁ c₂ : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    (C : ∀ n, Circuit Unbounded.signature n 1) (sTM : ℕ → ℕ)
    (htm : ∀ q, tm.ComputesInTimeAndSpace (encTC0DCLQuery q)
      [MultiTapeTM.indicator (ac0DirectConnectionLanguage C) q]
      (c₁ * (encTC0DCLQuery q).length + c₂) (sTM (encTC0DCLQuery q).length))
    {w : List Bool} {W st0 Tchild : ℕ} (hW : 2 ≤ W)
    (hn : w.length < 2 ^ W) (hsz : w.length + (C w.length).size < 2 ^ W)
    (r' : Fin d) (neg : Bool) (g : Fin (C w.length).size)
    (hop : ((C w.length).program.lines g).op = .not)
    (ih : ∀ (w' : Wire w.length (C w.length).size) (neg' : Bool) (st1 : ℕ),
      (C w.length).program.wireDepths w' ≤ r'.val →
      let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
      let ts1 : TapeState kTM :=
        { tN := tapeBits W w.length, tW := tapeBits W 0, tU := tapeBits W w'.toNat }
      (∀ coins : List Bool, coins.length = Tchild →
        M.IsHalted (M.stepCoins w coins
          (ts1.toCfg (.inr (.inr (.inl (.checkInput r'.castSucc neg')))) st1)).state ∧
        M.altCount w coins
          (ts1.toCfg (.inr (.inr (.inl (.checkInput r'.castSucc neg')))) st1) ≤ 2 * r'.val) ∧
      (M.AcceptsWithin w Tchild
          (ts1.toCfg (.inr (.inr (.inl (.checkInput r'.castSucc neg')))) st1) ↔
        (C w.length).program.trace Unbounded.interpretation (fun i => w[i.val]) w' = !neg'))
    (hdep : (C w.length).program.wireDepths
      (((C w.length).program.lines g).wires ⟨0, by simp [hop]⟩) ≤ r'.val) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let Ddcl := (46 + 7 * c₁ + kTM * (35 * c₁)) * W +
      (62 + 8 * c₁ + c₂ + kTM * (40 * c₁ + 5 * c₂ + 10))
    let call : DCLCall d := ⟨false, 1, .tapeG, .const0, .const0, .afterKind r' neg 0⟩
    let ts : TapeState kTM :=
      { tN := tapeBits W w.length, tW := tapeBits W 0,
        tU := tapeBits W (w.length + g.val), tG := tapeBits W g.val }
    let T := 2 * Ddcl + (8 * W + 8) + Tchild
    (∀ coins : List Bool, coins.length = T →
      M.IsHalted (M.stepCoins w coins (ts.toCfg (.inr (.inr (.inr (call, .initBnd)))) st0)).state ∧
      M.altCount w coins (ts.toCfg (.inr (.inr (.inr (call, .initBnd)))) st0) ≤ 2 * (r'.val + 1)) ∧
    (M.AcceptsWithin w T (ts.toCfg (.inr (.inr (.inr (call, .initBnd)))) st0) ↔
      (C w.length).program.trace Unbounded.interpretation
        (fun i => w[i.val]) (.gate g) = !neg) := by
  intro M Ddcl call ts T
  obtain ⟨S, hS, hdr⟩ := dcl_run_bnd tm b0 b10 b11 Kw Cw d c₁ c₂ Kwpos Cwpos C sTM htm
    (w := w) (st0 := st0) hW hn (by omega) (by omega) (Nat.two_pow_pos W) (Nat.two_pow_pos W)
    call ts rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) rfl rfl ⟨rfl, rfl⟩ trivial trivial
  have hk_true := indicator_kind_eq_true g 0
    (by simp [hop, AC0GateKind.ofOp, AC0GateKind.toNat] :
      (AC0GateKind.ofOp ((C w.length).program.lines g).op).toNat = 0)
  dsimp only [call] at hdr
  simp only [Fin.val_one] at hdr
  rw [hk_true] at hdr
  have hgs := eval_not_guess tm b0 b10 b11 Kw Cw d c₁ c₂ Kwpos Cwpos C sTM htm
    (w := w) (W := W) (st1 := st0 + S) (Tchild := Tchild) (Trem := T - S)
    hW hn hsz r' neg g hop ih hdep (by dsimp only [T, Ddcl]; omega)
  have hseq := DetRun.seq_spec hdr (by dsimp only [T]; omega : S + (T - S) ≤ T) hgs
  refine ⟨fun coins hc => ⟨(hseq.1 coins hc).1, ?_⟩, ?_⟩
  · have ha := (hseq.1 coins hc).2
    dsimp only [M, ts, call, ac0Machine, TapeState.toCfg] at ha ⊢
    dsimp only [ac0Kind, ac0ReturnCont] at ha
    simp only [Bool.false_eq_true, reduceCtorEq, ↓reduceIte] at ha
    omega
  · rw [hseq.2]
    have htr : (C w.length).program.trace Unbounded.interpretation (fun i => w[i.val]) (.gate g) =
        !((C w.length).program.trace Unbounded.interpretation (fun i => w[i.val])
          (((C w.length).program.lines g).wires ⟨0, by simp [hop]⟩)) := by
      change (C w.length).program.eval Unbounded.interpretation (fun i => w[i.val]) g = _
      rw [← Program.lines_eval]
      exact Unbounded.interpretation_of_op_eq_not hop _
    rw [htr]
    exact ⟨fun ⟨u', _, _, hu_tr⟩ => by simp [hu_tr],
      fun h => ⟨_, lt_trans (Wire.toNat_lt _) hsz, rfl, by
        cases htr' : (C w.length).program.trace Unbounded.interpretation (fun i => w[i.val])
            (((C w.length).program.lines g).wires ⟨0, by simp [hop]⟩) <;> simp_all⟩⟩

private theorem eval_branch_post {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d c₁ c₂ : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    (C : ∀ n, Circuit Unbounded.signature n 1) (sTM : ℕ → ℕ)
    (htm : ∀ q, tm.ComputesInTimeAndSpace (encTC0DCLQuery q)
      [MultiTapeTM.indicator (ac0DirectConnectionLanguage C) q]
      (c₁ * (encTC0DCLQuery q).length + c₂) (sTM (encTC0DCLQuery q).length))
    {w : List Bool} {W st0 Tchild : ℕ} (hW : 2 ≤ W)
    (hn : w.length < 2 ^ W) (hsz : w.length + (C w.length).size < 2 ^ W)
    (isUniv : Bool) (r' : Fin d) (neg : Bool) (g : Fin (C w.length).size)
    (ih : ∀ (w' : Wire w.length (C w.length).size) (neg' : Bool) (st1 : ℕ),
      (C w.length).program.wireDepths w' ≤ r'.val →
      let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
      let ts1 : TapeState kTM :=
        { tN := tapeBits W w.length, tW := tapeBits W 0, tU := tapeBits W w'.toNat }
      (∀ coins : List Bool, coins.length = Tchild →
        M.IsHalted (M.stepCoins w coins
          (ts1.toCfg (.inr (.inr (.inl (.checkInput r'.castSucc neg')))) st1)).state ∧
        M.altCount w coins
          (ts1.toCfg (.inr (.inr (.inl (.checkInput r'.castSucc neg')))) st1) ≤ 2 * r'.val) ∧
      (M.AcceptsWithin w Tchild
          (ts1.toCfg (.inr (.inr (.inl (.checkInput r'.castSucc neg')))) st1) ↔
        (C w.length).program.trace Unbounded.interpretation (fun i => w[i.val]) w' = !neg'))
    (hdep : ∀ j : Fin ((C w.length).program.lines g).op.arity,
      (C w.length).program.wireDepths (((C w.length).program.lines g).wires j) ≤ r'.val)
    (j : ℕ) (hjW : j < 2 ^ W) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let Ddcl := (46 + 7 * c₁ + kTM * (35 * c₁)) * W +
      (62 + 8 * c₁ + c₂ + kTM * (40 * c₁ + 5 * c₂ + 10))
    let ts : TapeState kTM :=
      { tN := tapeBits W w.length, tW := tapeBits W 0,
        tU := tapeBits W (w.length + g.val), tG := tapeBits W g.val, tJ := tapeBits W j }
    let P u' := match MultiTapeTM.indicator (ac0DirectConnectionLanguage C)
        ⟨2, w.length, g.val, j, u'⟩ with
      | true => ∃ hj, (C w.length).program.trace Unbounded.interpretation (fun i => w[i.val])
          (((C w.length).program.lines g).wires ⟨j, hj⟩) = !neg
      | false => isUniv = true
    (∀ coins : List Bool, coins.length = (2 * W + 2) + (Ddcl + (6 * W + 6) + Tchild) →
      M.IsHalted (M.stepCoins w coins
        (ts.toCfg (.inr (.inr (.inl (.guessU'Fwd isUniv r' neg)))) (st0 + (2 * W + 2)))).state ∧
      M.altCount w coins
        (ts.toCfg (.inr (.inr (.inl (.guessU'Fwd isUniv r' neg)))) (st0 + (2 * W + 2))) ≤
        (if isUniv then 1 else 0) + 2 * r'.val) ∧
    (M.AcceptsWithin w ((2 * W + 2) + (Ddcl + (6 * W + 6) + Tchild))
        (ts.toCfg (.inr (.inr (.inl (.guessU'Fwd isUniv r' neg)))) (st0 + (2 * W + 2))) ↔
      if isUniv then ∀ u' < 2 ^ W, P u' else ∃ u' < 2 ^ W, P u') := by
  have huW : w.length + g.val < 2 ^ W := by omega
  have hgW : g.val < 2 ^ W := by omega
  have hgu := eval_guessU'_spec tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w) (W := W)
    (st0 := st0 + (2 * W + 2)) isUniv r' neg
    ({ tN := tapeBits W w.length, tW := tapeBits W 0, tU := tapeBits W (w.length + g.val),
       tG := tapeBits W g.val, tJ := tapeBits W j })
    rfl rfl rfl rfl
  exact GuessRun.seq_spec hgu.1 hgu.2 le_rfl fun u' hu'W =>
    eval_edge_spec tm b0 b10 b11 Kw Cw d c₁ c₂ Kwpos Cwpos C sTM htm
      (w := w) (W := W) (st0 := st0 + (2 * W + 2) + (2 * W + 2)) (u := w.length + g.val)
      (j0 := j) (u' := u') (Tchild := Tchild) hW hn huW hjW hu'W r' neg isUniv .tapeJ g hgW
      (tapeBits W j) (fun _ hz => tapeBits_none hz) ⟨rfl, rfl⟩
      fun hjl hw st1 => by
        simpa only [hw] using
          ih (((C w.length).program.lines g).wires ⟨j, hjl⟩) neg st1 (hdep ⟨j, hjl⟩)

private theorem eval_branch_spec {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d c₁ c₂ : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    (C : ∀ n, Circuit Unbounded.signature n 1) (sTM : ℕ → ℕ)
    (htm : ∀ q, tm.ComputesInTimeAndSpace (encTC0DCLQuery q)
      [MultiTapeTM.indicator (ac0DirectConnectionLanguage C) q]
      (c₁ * (encTC0DCLQuery q).length + c₂) (sTM (encTC0DCLQuery q).length))
    {w : List Bool} {W st0 Tchild : ℕ} (hW : 2 ≤ W)
    (hn : w.length < 2 ^ W) (hsz : w.length + (C w.length).size < 2 ^ W)
    (g : Fin (C w.length).size) (harW : ((C w.length).program.lines g).op.arity < 2 ^ W)
    (isUniv : Bool) (r' : Fin d) (neg : Bool)
    (ih : ∀ (w' : Wire w.length (C w.length).size) (neg' : Bool) (st1 : ℕ),
      (C w.length).program.wireDepths w' ≤ r'.val →
      let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
      let ts1 : TapeState kTM :=
        { tN := tapeBits W w.length, tW := tapeBits W 0, tU := tapeBits W w'.toNat }
      (∀ coins : List Bool, coins.length = Tchild →
        M.IsHalted (M.stepCoins w coins
          (ts1.toCfg (.inr (.inr (.inl (.checkInput r'.castSucc neg')))) st1)).state ∧
        M.altCount w coins
          (ts1.toCfg (.inr (.inr (.inl (.checkInput r'.castSucc neg')))) st1) ≤ 2 * r'.val) ∧
      (M.AcceptsWithin w Tchild
          (ts1.toCfg (.inr (.inr (.inl (.checkInput r'.castSucc neg')))) st1) ↔
        (C w.length).program.trace Unbounded.interpretation (fun i => w[i.val]) w' = !neg'))
    (hdep : ∀ j : Fin ((C w.length).program.lines g).op.arity,
      (C w.length).program.wireDepths (((C w.length).program.lines g).wires j) ≤ r'.val) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let Ddcl := (46 + 7 * c₁ + kTM * (35 * c₁)) * W +
      (62 + 8 * c₁ + c₂ + kTM * (40 * c₁ + 5 * c₂ + 10))
    let ts : TapeState kTM :=
      { tN := tapeBits W w.length, tW := tapeBits W 0,
        tU := tapeBits W (w.length + g.val), tG := tapeBits W g.val }
    let T := Ddcl + (10 * W + 10) + Tchild
    (∀ coins : List Bool, coins.length = T →
      M.IsHalted (M.stepCoins w coins
        (ts.toCfg (.inr (.inr (.inl (.guessJFwd isUniv r' neg)))) st0)).state ∧
      M.altCount w coins
        (ts.toCfg (.inr (.inr (.inl (.guessJFwd isUniv r' neg)))) st0) ≤
        (if isUniv then 1 else 0) + 2 * r'.val) ∧
    (M.AcceptsWithin w T (ts.toCfg (.inr (.inr (.inl (.guessJFwd isUniv r' neg)))) st0) ↔
      if isUniv then ∀ a, (C w.length).program.trace Unbounded.interpretation (fun i => w[i.val])
        (((C w.length).program.lines g).wires a) = !neg
      else ∃ a, (C w.length).program.trace Unbounded.interpretation (fun i => w[i.val])
        (((C w.length).program.lines g).wires a) = !neg) := by
  intro M Ddcl ts T
  have hgj := eval_guessJ_spec tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w) (W := W) (st0 := st0)
    isUniv r' neg ts rfl rfl rfl rfl
  have hgs := GuessRun.seq_spec hgj.1 hgj.2
    (by omega : (2 * W + 2) + ((2 * W + 2) + (Ddcl + (6 * W + 6) + Tchild)) ≤ T)
    (fun j hjW => eval_branch_post tm b0 b10 b11 Kw Cw d c₁ c₂ Kwpos Cwpos C sTM htm
      (st0 := st0) hW hn hsz isUniv r' neg g ih hdep j hjW)
  refine ⟨hgs.1, ?_⟩
  rw [hgs.2]
  cases isUniv <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · constructor
    · rintro ⟨j, _, u', _, h⟩
      cases he : MultiTapeTM.indicator (ac0DirectConnectionLanguage C)
          ⟨2, w.length, g.val, j, u'⟩ <;> rw [he] at h
      · cases h
      · obtain ⟨hj, htr⟩ := h
        exact ⟨⟨j, hj⟩, htr⟩
    · rintro ⟨a, htr⟩
      refine ⟨a.val, lt_trans a.isLt harW, (((C w.length).program.lines g).wires a).toNat,
        lt_trans (Wire.toNat_lt _) hsz, ?_⟩
      rw [(indicator_edge_eq_true g a.val
        (((C w.length).program.lines g).wires a).toNat).mpr ⟨a.isLt, rfl⟩]
      exact ⟨a.isLt, by simpa only [Fin.eta] using htr⟩
  · constructor
    · intro h a
      have h' := h a.val (lt_trans a.isLt harW) (((C w.length).program.lines g).wires a).toNat
        (lt_trans (Wire.toNat_lt _) hsz)
      rw [(indicator_edge_eq_true g a.val
        (((C w.length).program.lines g).wires a).toNat).mpr ⟨a.isLt, rfl⟩] at h'
      obtain ⟨hj, htr⟩ := h'
      simpa only [Fin.eta] using htr
    · intro h j hjW u' hu'W
      cases he : MultiTapeTM.indicator (ac0DirectConnectionLanguage C) ⟨2, w.length, g.val, j, u'⟩
      · simp
      · obtain ⟨hj, _⟩ := (indicator_edge_eq_true g j u').mp he
        exact ⟨hj, h ⟨j, hj⟩⟩

private theorem eval_kind_dcl {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d c₁ c₂ : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    (C : ∀ n, Circuit Unbounded.signature n 1) (sTM : ℕ → ℕ)
    (htm : ∀ q, tm.ComputesInTimeAndSpace (encTC0DCLQuery q)
      [MultiTapeTM.indicator (ac0DirectConnectionLanguage C) q]
      (c₁ * (encTC0DCLQuery q).length + c₂) (sTM (encTC0DCLQuery q).length))
    {w : List Bool} {W st : ℕ} (hW : 2 ≤ W)
    (hn : w.length < 2 ^ W) (hsz : w.length + (C w.length).size < 2 ^ W)
    (g : Fin (C w.length).size) (k : Fin 3) (cont : DCLCont d) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let Ddcl := (46 + 7 * c₁ + kTM * (35 * c₁)) * W +
      (62 + 8 * c₁ + c₂ + kTM * (40 * c₁ + 5 * c₂ + 10))
    let ts : TapeState kTM :=
      { tN := tapeBits W w.length, tW := tapeBits W 0,
        tU := tapeBits W (w.length + g.val), tG := tapeBits W g.val }
    let argK : ArgSrc := match k with | 0 => .const0 | 1 => .const1 | 2 => .const2
    ∃ S ≤ Ddcl, DetExRun M w S
      (ts.toCfg (.inr (.inr (.inr (⟨false, 1, .tapeG, argK, .const0, cont⟩, .initBnd)))) st)
      (ts.toCfg (ac0ReturnCont (MultiTapeTM.indicator (ac0DirectConnectionLanguage C)
        ⟨1, w.length, g.val, k.val, 0⟩) cont) (st + S)) := by
  intro M Ddcl ts argK
  have haux : ∀ (a : ArgSrc) (kv : ℕ), kv < 2 ^ W →
      a.eval w.length (w.length + g.val) g.val kv 0 = kv →
      (match a.constFin with | some _ => True | none => False) →
      ∃ S ≤ Ddcl, DetExRun M w S
        (ts.toCfg (.inr (.inr (.inr (⟨false, 1, .tapeG, a, .const0, cont⟩, .initBnd)))) st)
        (ts.toCfg (ac0ReturnCont (MultiTapeTM.indicator (ac0DirectConnectionLanguage C)
          ⟨1, w.length, g.val, kv, 0⟩) cont) (st + S)) := by
    intro a kv hkv hev ha
    have ha' : match a.constFin with
        | some _ => True
        | none => ts.HasSrc a W (a.eval w.length (w.length + g.val) g.val kv 0) := by
      cases hc : a.constFin with
      | some _ => trivial
      | none => simp [hc] at ha
    have hrun := dcl_run_bnd tm b0 b10 b11 Kw Cw d c₁ c₂ Kwpos Cwpos C sTM htm
      (w := w) (st0 := st) (u := w.length + g.val)
      hW hn (by omega) (by omega) hkv (Nat.two_pow_pos W)
      ⟨false, 1, .tapeG, a, .const0, cont⟩
      ts rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) rfl rfl ⟨rfl, rfl⟩ ha' trivial
    rw [hev] at hrun
    simpa only [ArgSrc.eval, Fin.val_one] using hrun
  have h2lt : 2 < 2 ^ W :=
    lt_of_lt_of_le (by decide : 2 < 2 ^ 2) (Nat.pow_le_pow_right (by decide) hW)
  fin_cases k
  · exact haux .const0 0 (Nat.two_pow_pos W) rfl trivial
  · exact haux .const1 1 (by omega) rfl trivial
  · exact haux .const2 2 h2lt rfl trivial

private theorem eval_and_neg_iff {n s m : ℕ} (l : Line Unbounded.signature n s)
    (hop : l.op = .and m) (v : Wire n s → Bool) (neg : Bool) :
    (if (!neg) = true then ∀ a, v (l.wires a) = !neg else ∃ a, v (l.wires a) = !neg) ↔
      Unbounded.interpretation l.op (fun a => v (l.wires a)) = !neg := by
  have hint := Unbounded.interpretation_of_op_eq_and hop v
  cases neg
  · simp only [Bool.not_false, ↓reduceIte, hint]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun ⟨a, ha⟩ => ?_, fun hfalse => ?_⟩
    · cases htr : Unbounded.interpretation l.op (fun a => v (l.wires a))
      · rfl
      · have hall := hint.mp htr a
        rw [ha] at hall
        cases hall
    · by_contra hnone
      have hall : ∀ a, v (l.wires a) = true := fun a => by
        cases htr : v (l.wires a)
        · exact False.elim (hnone ⟨a, htr⟩)
        · rfl
      rw [hint.mpr hall] at hfalse
      cases hfalse

private theorem eval_or_neg_iff {n s m : ℕ} (l : Line Unbounded.signature n s)
    (hop : l.op = .or m) (v : Wire n s → Bool) (neg : Bool) :
    (if neg = true then ∀ a, v (l.wires a) = !neg else ∃ a, v (l.wires a) = !neg) ↔
      Unbounded.interpretation l.op (fun a => v (l.wires a)) = !neg := by
  have hint := Unbounded.interpretation_of_op_eq_or hop v
  cases neg
  · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, hint]
  · simp only [Bool.not_true, ↓reduceIte]
    refine ⟨fun hall => ?_, fun hfalse a => ?_⟩
    · cases htr : Unbounded.interpretation l.op (fun a => v (l.wires a))
      · rfl
      · obtain ⟨a, ha⟩ := hint.mp htr
        rw [hall a] at ha
        cases ha
    · cases htr : v (l.wires a)
      · rfl
      · have htrue : Unbounded.interpretation l.op (fun a => v (l.wires a)) = true :=
          hint.mpr ⟨a, htr⟩
        rw [hfalse] at htrue
        cases htrue

private theorem eval_and_spec {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d c₁ c₂ : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    (C : ∀ n, Circuit Unbounded.signature n 1) (sTM : ℕ → ℕ)
    (htm : ∀ q, tm.ComputesInTimeAndSpace (encTC0DCLQuery q)
      [MultiTapeTM.indicator (ac0DirectConnectionLanguage C) q]
      (c₁ * (encTC0DCLQuery q).length + c₂) (sTM (encTC0DCLQuery q).length))
    {w : List Bool} {W st0 S0 S1 Tchild m : ℕ} (hW : 2 ≤ W)
    (hn : w.length < 2 ^ W) (hsz : w.length + (C w.length).size < 2 ^ W)
    (g : Fin (C w.length).size) (harW : ((C w.length).program.lines g).op.arity < 2 ^ W)
    (r' : Fin d) (neg : Bool) (hop : ((C w.length).program.lines g).op = .and m)
    (ih : ∀ (w' : Wire w.length (C w.length).size) (neg' : Bool) (st1 : ℕ),
      (C w.length).program.wireDepths w' ≤ r'.val →
      let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
      let ts1 : TapeState kTM :=
        { tN := tapeBits W w.length, tW := tapeBits W 0, tU := tapeBits W w'.toNat }
      (∀ coins : List Bool, coins.length = Tchild →
        M.IsHalted (M.stepCoins w coins
          (ts1.toCfg (.inr (.inr (.inl (.checkInput r'.castSucc neg')))) st1)).state ∧
        M.altCount w coins
          (ts1.toCfg (.inr (.inr (.inl (.checkInput r'.castSucc neg')))) st1) ≤ 2 * r'.val) ∧
      (M.AcceptsWithin w Tchild
          (ts1.toCfg (.inr (.inr (.inl (.checkInput r'.castSucc neg')))) st1) ↔
        (C w.length).program.trace Unbounded.interpretation (fun i => w[i.val]) w' = !neg'))
    (hdep : ∀ j : Fin ((C w.length).program.lines g).op.arity,
      (C w.length).program.wireDepths (((C w.length).program.lines g).wires j) ≤ r'.val)
    (hS0 : S0 ≤ (46 + 7 * c₁ + kTM * (35 * c₁)) * W +
      (62 + 8 * c₁ + c₂ + kTM * (40 * c₁ + 5 * c₂ + 10)))
    (hS1 : S1 ≤ (46 + 7 * c₁ + kTM * (35 * c₁)) * W +
      (62 + 8 * c₁ + c₂ + kTM * (40 * c₁ + 5 * c₂ + 10)))
    (hdr0 : DetExRun (ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos) w S0
      (({ tN := tapeBits W w.length, tW := tapeBits W 0,
          tU := tapeBits W (w.length + g.val), tG := tapeBits W g.val } : TapeState kTM).toCfg
        (.inr (.inr (.inr (⟨false, 1, .tapeG, .const0, .const0, .afterKind r' neg 0⟩, .initBnd))))
        st0)
      (({ tN := tapeBits W w.length, tW := tapeBits W 0,
          tU := tapeBits W (w.length + g.val), tG := tapeBits W g.val } : TapeState kTM).toCfg
        (ac0ReturnCont false (.afterKind r' neg 0)) (st0 + S0)))
    (hdr1 : DetExRun (ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos) w S1
      (({ tN := tapeBits W w.length, tW := tapeBits W 0,
          tU := tapeBits W (w.length + g.val), tG := tapeBits W g.val } : TapeState kTM).toCfg
        (.inr (.inr (.inr (⟨false, 1, .tapeG, .const1, .const0, .afterKind r' neg 1⟩, .initBnd))))
        (st0 + S0))
      (({ tN := tapeBits W w.length, tW := tapeBits W 0,
          tU := tapeBits W (w.length + g.val), tG := tapeBits W g.val } : TapeState kTM).toCfg
        (ac0ReturnCont (MultiTapeTM.indicator (ac0DirectConnectionLanguage C)
          ⟨1, w.length, g.val, 1, 0⟩) (.afterKind r' neg 1)) (st0 + S0 + S1))) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let Ddcl := (46 + 7 * c₁ + kTM * (35 * c₁)) * W +
      (62 + 8 * c₁ + c₂ + kTM * (40 * c₁ + 5 * c₂ + 10))
    let call : DCLCall d := ⟨false, 1, .tapeG, .const0, .const0, .afterKind r' neg 0⟩
    let ts : TapeState kTM :=
      { tN := tapeBits W w.length, tW := tapeBits W 0,
        tU := tapeBits W (w.length + g.val), tG := tapeBits W g.val }
    let T := 4 * Ddcl + (10 * W + 10) + Tchild
    (∀ coins : List Bool, coins.length = T →
      M.IsHalted (M.stepCoins w coins (ts.toCfg (.inr (.inr (.inr (call, .initBnd)))) st0)).state ∧
      M.altCount w coins (ts.toCfg (.inr (.inr (.inr (call, .initBnd)))) st0) ≤ 2 * (r'.val + 1)) ∧
    (M.AcceptsWithin w T (ts.toCfg (.inr (.inr (.inr (call, .initBnd)))) st0) ↔
      (C w.length).program.trace Unbounded.interpretation
        (fun i => w[i.val]) (.gate g) = !neg) := by
  intro M Ddcl call ts T
  rw [indicator_kind_eq_true g 1 (by simp [hop, AC0GateKind.ofOp, AC0GateKind.toNat])] at hdr1
  have hbr := eval_branch_spec tm b0 b10 b11 Kw Cw d c₁ c₂ Kwpos Cwpos C sTM htm
    (w := w) (W := W) (st0 := st0 + S0 + S1) (Tchild := Tchild)
    hW hn hsz g harW (!neg) r' neg ih hdep
  have hrem1 : S1 + (Ddcl + (10 * W + 10) + Tchild) ≤ T - S0 := by dsimp only [T]; omega
  have hrem0 : S0 + (T - S0) ≤ T := by dsimp only [T]; omega
  have hseq0 := DetRun.seq_spec hdr0 hrem0 (DetRun.seq_spec hdr1 hrem1 hbr)
  refine ⟨fun coins hc => ⟨(hseq0.1 coins hc).1, ?_⟩, ?_⟩
  · have ha := (hseq0.1 coins hc).2
    dsimp only [M, ts, call, ac0Machine, TapeState.toCfg] at ha ⊢
    dsimp only [ac0Kind, ac0ReturnCont] at ha
    cases neg <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, reduceCtorEq,
      ↓reduceIte] at ha <;> omega
  · rw [hseq0.2]
    change _ ↔ (C w.length).program.eval Unbounded.interpretation (fun i => w[i.val]) g = !neg
    rw [← Program.lines_eval]
    exact eval_and_neg_iff _ hop _ neg

private theorem eval_or_spec {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d c₁ c₂ : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    (C : ∀ n, Circuit Unbounded.signature n 1) (sTM : ℕ → ℕ)
    (htm : ∀ q, tm.ComputesInTimeAndSpace (encTC0DCLQuery q)
      [MultiTapeTM.indicator (ac0DirectConnectionLanguage C) q]
      (c₁ * (encTC0DCLQuery q).length + c₂) (sTM (encTC0DCLQuery q).length))
    {w : List Bool} {W st0 S0 S1 Tchild m : ℕ} (hW : 2 ≤ W)
    (hn : w.length < 2 ^ W) (hsz : w.length + (C w.length).size < 2 ^ W)
    (g : Fin (C w.length).size) (harW : ((C w.length).program.lines g).op.arity < 2 ^ W)
    (r' : Fin d) (neg : Bool) (hop : ((C w.length).program.lines g).op = .or m)
    (ih : ∀ (w' : Wire w.length (C w.length).size) (neg' : Bool) (st1 : ℕ),
      (C w.length).program.wireDepths w' ≤ r'.val →
      let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
      let ts1 : TapeState kTM :=
        { tN := tapeBits W w.length, tW := tapeBits W 0, tU := tapeBits W w'.toNat }
      (∀ coins : List Bool, coins.length = Tchild →
        M.IsHalted (M.stepCoins w coins
          (ts1.toCfg (.inr (.inr (.inl (.checkInput r'.castSucc neg')))) st1)).state ∧
        M.altCount w coins
          (ts1.toCfg (.inr (.inr (.inl (.checkInput r'.castSucc neg')))) st1) ≤ 2 * r'.val) ∧
      (M.AcceptsWithin w Tchild
          (ts1.toCfg (.inr (.inr (.inl (.checkInput r'.castSucc neg')))) st1) ↔
        (C w.length).program.trace Unbounded.interpretation (fun i => w[i.val]) w' = !neg'))
    (hdep : ∀ j : Fin ((C w.length).program.lines g).op.arity,
      (C w.length).program.wireDepths (((C w.length).program.lines g).wires j) ≤ r'.val)
    (hS0 : S0 ≤ (46 + 7 * c₁ + kTM * (35 * c₁)) * W +
      (62 + 8 * c₁ + c₂ + kTM * (40 * c₁ + 5 * c₂ + 10)))
    (hS1 : S1 ≤ (46 + 7 * c₁ + kTM * (35 * c₁)) * W +
      (62 + 8 * c₁ + c₂ + kTM * (40 * c₁ + 5 * c₂ + 10)))
    (hdr0 : DetExRun (ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos) w S0
      (({ tN := tapeBits W w.length, tW := tapeBits W 0,
          tU := tapeBits W (w.length + g.val), tG := tapeBits W g.val } : TapeState kTM).toCfg
        (.inr (.inr (.inr (⟨false, 1, .tapeG, .const0, .const0, .afterKind r' neg 0⟩, .initBnd))))
        st0)
      (({ tN := tapeBits W w.length, tW := tapeBits W 0,
          tU := tapeBits W (w.length + g.val), tG := tapeBits W g.val } : TapeState kTM).toCfg
        (ac0ReturnCont false (.afterKind r' neg 0)) (st0 + S0)))
    (hdr1 : DetExRun (ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos) w S1
      (({ tN := tapeBits W w.length, tW := tapeBits W 0,
          tU := tapeBits W (w.length + g.val), tG := tapeBits W g.val } : TapeState kTM).toCfg
        (.inr (.inr (.inr (⟨false, 1, .tapeG, .const1, .const0, .afterKind r' neg 1⟩, .initBnd))))
        (st0 + S0))
      (({ tN := tapeBits W w.length, tW := tapeBits W 0,
          tU := tapeBits W (w.length + g.val), tG := tapeBits W g.val } : TapeState kTM).toCfg
        (ac0ReturnCont (MultiTapeTM.indicator (ac0DirectConnectionLanguage C)
          ⟨1, w.length, g.val, 1, 0⟩) (.afterKind r' neg 1)) (st0 + S0 + S1))) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let Ddcl := (46 + 7 * c₁ + kTM * (35 * c₁)) * W +
      (62 + 8 * c₁ + c₂ + kTM * (40 * c₁ + 5 * c₂ + 10))
    let call : DCLCall d := ⟨false, 1, .tapeG, .const0, .const0, .afterKind r' neg 0⟩
    let ts : TapeState kTM :=
      { tN := tapeBits W w.length, tW := tapeBits W 0,
        tU := tapeBits W (w.length + g.val), tG := tapeBits W g.val }
    let T := 4 * Ddcl + (10 * W + 10) + Tchild
    (∀ coins : List Bool, coins.length = T →
      M.IsHalted (M.stepCoins w coins (ts.toCfg (.inr (.inr (.inr (call, .initBnd)))) st0)).state ∧
      M.altCount w coins (ts.toCfg (.inr (.inr (.inr (call, .initBnd)))) st0) ≤ 2 * (r'.val + 1)) ∧
    (M.AcceptsWithin w T (ts.toCfg (.inr (.inr (.inr (call, .initBnd)))) st0) ↔
      (C w.length).program.trace Unbounded.interpretation
        (fun i => w[i.val]) (.gate g) = !neg) := by
  intro M Ddcl call ts T
  rw [indicator_kind_eq_false g 1 (by simp [hop, AC0GateKind.ofOp, AC0GateKind.toNat])] at hdr1
  obtain ⟨S2, hS2, hdr2⟩ := eval_kind_dcl tm b0 b10 b11 Kw Cw d c₁ c₂ Kwpos Cwpos C sTM htm
    (w := w) (st := st0 + S0 + S1) hW hn hsz g 2 (.afterKind r' neg 2)
  simp only [Fin.val_two] at hdr2
  rw [indicator_kind_eq_true g 2 (by simp [hop, AC0GateKind.ofOp, AC0GateKind.toNat])] at hdr2
  have hbr := eval_branch_spec tm b0 b10 b11 Kw Cw d c₁ c₂ Kwpos Cwpos C sTM htm
    (w := w) (W := W) (st0 := st0 + S0 + S1 + S2) (Tchild := Tchild)
    hW hn hsz g harW neg r' neg ih hdep
  have hrem2 : S2 + (Ddcl + (10 * W + 10) + Tchild) ≤ T - S0 - S1 := by dsimp only [T]; omega
  have hrem1 : S1 + (T - S0 - S1) ≤ T - S0 := by dsimp only [T]; omega
  have hrem0 : S0 + (T - S0) ≤ T := by dsimp only [T]; omega
  have hseq0 := DetRun.seq_spec hdr0 hrem0 (DetRun.seq_spec hdr1 hrem1
    (DetRun.seq_spec hdr2 hrem2 hbr))
  refine ⟨fun coins hc => ⟨(hseq0.1 coins hc).1, ?_⟩, ?_⟩
  · have ha := (hseq0.1 coins hc).2
    dsimp only [M, ts, call, ac0Machine, TapeState.toCfg] at ha ⊢
    dsimp only [ac0Kind, ac0ReturnCont] at ha
    cases neg <;> simp only [Bool.false_eq_true, reduceCtorEq, ↓reduceIte] at ha <;> omega
  · rw [hseq0.2]
    change _ ↔ (C w.length).program.eval Unbounded.interpretation (fun i => w[i.val]) g = !neg
    rw [← Program.lines_eval]
    exact eval_or_neg_iff _ hop _ neg

private theorem eval_andOr_spec {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d c₁ c₂ : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    (C : ∀ n, Circuit Unbounded.signature n 1) (sTM : ℕ → ℕ)
    (htm : ∀ q, tm.ComputesInTimeAndSpace (encTC0DCLQuery q)
      [MultiTapeTM.indicator (ac0DirectConnectionLanguage C) q]
      (c₁ * (encTC0DCLQuery q).length + c₂) (sTM (encTC0DCLQuery q).length))
    {w : List Bool} {W st0 Tchild : ℕ} (hW : 2 ≤ W)
    (hn : w.length < 2 ^ W) (hsz : w.length + (C w.length).size < 2 ^ W)
    (g : Fin (C w.length).size) (harW : ((C w.length).program.lines g).op.arity < 2 ^ W)
    (r' : Fin d) (neg : Bool)
    (hnot : AC0GateKind.ofOp ((C w.length).program.lines g).op ≠ .not)
    (ih : ∀ (w' : Wire w.length (C w.length).size) (neg' : Bool) (st1 : ℕ),
      (C w.length).program.wireDepths w' ≤ r'.val →
      let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
      let ts1 : TapeState kTM :=
        { tN := tapeBits W w.length, tW := tapeBits W 0, tU := tapeBits W w'.toNat }
      (∀ coins : List Bool, coins.length = Tchild →
        M.IsHalted (M.stepCoins w coins
          (ts1.toCfg (.inr (.inr (.inl (.checkInput r'.castSucc neg')))) st1)).state ∧
        M.altCount w coins
          (ts1.toCfg (.inr (.inr (.inl (.checkInput r'.castSucc neg')))) st1) ≤ 2 * r'.val) ∧
      (M.AcceptsWithin w Tchild
          (ts1.toCfg (.inr (.inr (.inl (.checkInput r'.castSucc neg')))) st1) ↔
        (C w.length).program.trace Unbounded.interpretation (fun i => w[i.val]) w' = !neg'))
    (hdep : ∀ j : Fin ((C w.length).program.lines g).op.arity,
      (C w.length).program.wireDepths (((C w.length).program.lines g).wires j) ≤ r'.val) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let Ddcl := (46 + 7 * c₁ + kTM * (35 * c₁)) * W +
      (62 + 8 * c₁ + c₂ + kTM * (40 * c₁ + 5 * c₂ + 10))
    let call : DCLCall d := ⟨false, 1, .tapeG, .const0, .const0, .afterKind r' neg 0⟩
    let ts : TapeState kTM :=
      { tN := tapeBits W w.length, tW := tapeBits W 0,
        tU := tapeBits W (w.length + g.val), tG := tapeBits W g.val }
    let T := 4 * Ddcl + (10 * W + 10) + Tchild
    (∀ coins : List Bool, coins.length = T →
      M.IsHalted (M.stepCoins w coins (ts.toCfg (.inr (.inr (.inr (call, .initBnd)))) st0)).state ∧
      M.altCount w coins (ts.toCfg (.inr (.inr (.inr (call, .initBnd)))) st0) ≤ 2 * (r'.val + 1)) ∧
    (M.AcceptsWithin w T (ts.toCfg (.inr (.inr (.inr (call, .initBnd)))) st0) ↔
      (C w.length).program.trace Unbounded.interpretation
        (fun i => w[i.val]) (.gate g) = !neg) := by
  intro M Ddcl call ts T
  obtain ⟨S0, hS0, hdr0⟩ := eval_kind_dcl tm b0 b10 b11 Kw Cw d c₁ c₂ Kwpos Cwpos C sTM htm
    (w := w) (st := st0) hW hn hsz g 0 (.afterKind r' neg 0)
  have h0_f := indicator_kind_eq_false g 0 fun hk0 => hnot (by
    cases hkind : AC0GateKind.ofOp ((C w.length).program.lines g).op
    · rfl
    · simp [hkind, AC0GateKind.toNat] at hk0
    · simp [hkind, AC0GateKind.toNat] at hk0)
  simp only [Fin.val_zero] at hdr0
  rw [h0_f] at hdr0
  obtain ⟨S1, hS1, hdr1⟩ := eval_kind_dcl tm b0 b10 b11 Kw Cw d c₁ c₂ Kwpos Cwpos C sTM htm
    (w := w) (st := st0 + S0) hW hn hsz g 1 (.afterKind r' neg 1)
  simp only [Fin.val_one] at hdr1
  have hdisj : (∃ m, ((C w.length).program.lines g).op = .and m) ∨
      (∃ m, ((C w.length).program.lines g).op = .or m) := by
    cases h' : ((C w.length).program.lines g).op with
    | not => exact absurd (by simp [h', AC0GateKind.ofOp]) hnot
    | and m => exact Or.inl ⟨m, rfl⟩
    | or m => exact Or.inr ⟨m, rfl⟩
  rcases hdisj with ⟨m, hop⟩ | ⟨m, hop⟩
  · exact eval_and_spec tm b0 b10 b11 Kw Cw d c₁ c₂ Kwpos Cwpos C sTM htm hW hn hsz g harW r' neg
      hop ih hdep hS0 hS1 hdr0 hdr1
  · exact eval_or_spec tm b0 b10 b11 Kw Cw d c₁ c₂ Kwpos Cwpos C sTM htm hW hn hsz g harW r' neg
      hop ih hdep hS0 hS1 hdr0 hdr1

private theorem eval_input_spec {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    (C : ∀ n, Circuit Unbounded.signature n 1)
    {w : List Bool} {W st0 T : ℕ} (hn : w.length < 2 ^ W)
    (hT : 3 * W + 5 ≤ T) (r : Fin (d + 1)) (i : Fin w.length) (neg : Bool) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let ts : TapeState kTM :=
      { tN := tapeBits W w.length, tW := tapeBits W 0,
        tU := tapeBits W (Wire.input i : Wire w.length (C w.length).size).toNat }
    (∀ coins : List Bool, coins.length = T →
      M.IsHalted
        (M.stepCoins w coins (ts.toCfg (.inr (.inr (.inl (.checkInput r neg)))) st0)).state ∧
      M.altCount w coins (ts.toCfg (.inr (.inr (.inl (.checkInput r neg)))) st0) ≤ 0) ∧
    (M.AcceptsWithin w T (ts.toCfg (.inr (.inr (.inl (.checkInput r neg)))) st0) ↔
      (C w.length).program.trace Unbounded.interpretation (fun j => w[j.val])
        (.input i) = !neg) := by
  intro M ts
  have hu : (Wire.input i : Wire w.length (C w.length).size).toNat < 2 ^ W := by
    simpa only [Wire.toNat_input] using lt_trans i.isLt hn
  have hcmp := eval_cmp_run tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w) (st0 := st0)
    hu hn r neg ts rfl rfl rfl rfl rfl rfl
  simp only [Wire.toNat_input, i.isLt, ↓reduceIte] at hcmp
  have hread := eval_copyIdx_readIdx_run tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w)
    (st0 := st0 + (1 + W + 1 + W + 1)) (u := i.val) (lt_trans i.isLt hn) i.isLt r neg ts
    rfl rfl rfl rfl rfl rfl
  have hdr := hcmp.trans hread rfl
  cases hbe : (w[i.val] == !neg)
  · have hsub_if :
        (if (w[i.val] == !neg) = true then (EvalSt.acc : EvalSt d) else .rej) = .rej := by
      rw [hbe]
      rfl
    rw [hsub_if] at hdr
    refine DetRun.finish_halt hdr (by omega) (Or.inr rfl) ?_
    dsimp only [M, ac0Machine, ac0Kind, TapeState.toCfg]
    have hne : w[i.val] ≠ !neg := fun h => by simp [h] at hbe
    simp only [Program.trace_input]
    exact ⟨(fun h => by cases h), fun h => absurd h hne⟩
  · have hsub_if :
        (if (w[i.val] == !neg) = true then (EvalSt.acc : EvalSt d) else .rej) = .acc := by
      rw [hbe]
      rfl
    rw [hsub_if] at hdr
    refine DetRun.finish_halt hdr (by omega) (Or.inl rfl) ?_
    dsimp only [M, ac0Machine, ac0Kind, TapeState.toCfg]
    have heq : w[i.val] = !neg := beq_iff_eq.mp hbe
    simp only [Program.trace_input, heq]

private theorem le_Tlevel (W D r : ℕ) : 3 * W + 5 ≤ (r + 1) * (14 * W + 17 + 4 * D) := by
  nlinarith

private theorem eval_circuit_level_gate_step {kTM : ℕ} {StateTM : Type}
    (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d c₁ c₂ : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    (C : ∀ n, Circuit Unbounded.signature n 1) (s : ℕ → ℕ) (sTM : ℕ → ℕ)
    (htm : ∀ q, tm.ComputesInTimeAndSpace (encTC0DCLQuery q)
      [MultiTapeTM.indicator (ac0DirectConnectionLanguage C) q]
      (c₁ * (encTC0DCLQuery q).length + c₂) (sTM (encTC0DCLQuery q).length))
    {w : List Bool} {W : ℕ} (hW : 2 ≤ W) (hsz : w.length + (C w.length).size < 2 ^ W)
    (hFan : (C w.length).FanInAtMost (s w.length)) (hsW : s w.length < 2 ^ W)
    {r : ℕ} (hr : r + 1 ≤ d) (g : Fin (C w.length).size) (neg : Bool) (st0 : ℕ)
    (hdep : (C w.length).program.wireDepths (.gate g) ≤ r + 1)
    (ih : ∀ (wire' : Wire w.length (C w.length).size) (neg' : Bool) (st1 : ℕ),
      (C w.length).program.wireDepths wire' ≤ r →
      let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
      let Ddcl := (46 + 7 * c₁ + kTM * (35 * c₁)) * W +
        (62 + 8 * c₁ + c₂ + kTM * (40 * c₁ + 5 * c₂ + 10))
      let Tchild := (r + 1) * (14 * W + 17 + 4 * Ddcl)
      let ts1 : TapeState kTM :=
        { tN := tapeBits W w.length, tW := tapeBits W 0, tU := tapeBits W wire'.toNat }
      (∀ coins : List Bool, coins.length = Tchild →
        M.IsHalted (M.stepCoins w coins (ts1.toCfg (.inr (.inr (.inl
          (.checkInput ⟨r, Nat.lt_succ_of_le (Nat.le_of_lt hr)⟩ neg')))) st1)).state ∧
        M.altCount w coins (ts1.toCfg (.inr (.inr (.inl
          (.checkInput ⟨r, Nat.lt_succ_of_le (Nat.le_of_lt hr)⟩ neg')))) st1) ≤ 2 * r) ∧
      (M.AcceptsWithin w Tchild (ts1.toCfg (.inr (.inr (.inl
          (.checkInput ⟨r, Nat.lt_succ_of_le (Nat.le_of_lt hr)⟩ neg')))) st1) ↔
        (C w.length).program.trace Unbounded.interpretation (fun i => w[i.val]) wire' = !neg')) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let Ddcl := (46 + 7 * c₁ + kTM * (35 * c₁)) * W +
      (62 + 8 * c₁ + c₂ + kTM * (40 * c₁ + 5 * c₂ + 10))
    let T := (r + 1 + 1) * (14 * W + 17 + 4 * Ddcl)
    let ts : TapeState kTM :=
      { tN := tapeBits W w.length, tW := tapeBits W 0,
        tU := tapeBits W (Wire.gate g : Wire w.length (C w.length).size).toNat }
    (∀ coins : List Bool, coins.length = T →
      M.IsHalted (M.stepCoins w coins
        (ts.toCfg (.inr (.inr (.inl (.checkInput ⟨r + 1, Nat.lt_succ_of_le hr⟩ neg))))
          st0)).state ∧
      M.altCount w coins
        (ts.toCfg (.inr (.inr (.inl (.checkInput ⟨r + 1, Nat.lt_succ_of_le hr⟩ neg))))
          st0) ≤ 2 * (r + 1)) ∧
    (M.AcceptsWithin w T
        (ts.toCfg (.inr (.inr (.inl (.checkInput ⟨r + 1, Nat.lt_succ_of_le hr⟩ neg)))) st0) ↔
      (C w.length).program.trace Unbounded.interpretation (fun i => w[i.val])
        (.gate g) = !neg) := by
  intro M Ddcl T ts
  have hn : w.length < 2 ^ W := lt_of_le_of_lt (Nat.le_add_right _ _) hsz
  have hu : (Wire.gate g : Wire w.length (C w.length).size).toNat < 2 ^ W :=
    lt_trans (Wire.toNat_lt _) hsz
  have hcmp := eval_cmp_run tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w) (st0 := st0)
    hu hn ⟨r + 1, Nat.lt_succ_of_le hr⟩ neg ts rfl rfl rfl rfl rfl rfl
  simp only [Wire.toNat_gate, show ¬ (w.length + g.val < w.length) by omega, ↓reduceIte,
    Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte] at hcmp
  have hsub := eval_sub_run tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w)
    (st0 := st0 + (1 + W + 1 + W + 1)) hu (Nat.le_add_right w.length g.val) ⟨r, hr⟩ neg ts
    rfl rfl rfl rfl rfl rfl rfl rfl
  simp only [Wire.toNat_gate, Nat.add_sub_cancel_left] at hsub
  have hdr := hcmp.trans hsub rfl
  have hdep_child : ∀ j : Fin ((C w.length).program.lines g).op.arity,
      (C w.length).program.wireDepths (((C w.length).program.lines g).wires j) ≤ r := fun j => by
    have hp := Program.wireDepths_lines_lt (C w.length).program g j
    simp only [Program.wireDepths_gateWire] at hdep
    omega
  have hT_eq : T = (14 * W + 17 + 4 * Ddcl) + (r + 1) * (14 * W + 17 + 4 * Ddcl) := by
    dsimp only [T]
    ring
  have hop_cases : ((C w.length).program.lines g).op = .not ∨
      AC0GateKind.ofOp ((C w.length).program.lines g).op ≠ .not := by
    cases h' : ((C w.length).program.lines g).op <;> simp [AC0GateKind.ofOp]
  rcases hop_cases with hop | hnot_kind
  · have hrem_not : (1 + W + 1 + W + 1 + (W + 1 + W + 1)) +
        (2 * Ddcl + (8 * W + 8) + (r + 1) * (14 * W + 17 + 4 * Ddcl)) ≤ T := by
      rw [hT_eq]
      omega
    have hseq := DetRun.seq_spec hdr hrem_not
      (eval_not_spec tm b0 b10 b11 Kw Cw d c₁ c₂ Kwpos Cwpos C sTM htm (w := w) (W := W)
        (st0 := st0 + (1 + W + 1 + W + 1) + (W + 1 + W + 1))
        (Tchild := (r + 1) * (14 * W + 17 + 4 * Ddcl))
        hW hn hsz ⟨r, hr⟩ neg g hop ih (hdep_child ⟨0, by simp [hop]⟩))
    exact ⟨fun coins hc => ⟨(hseq.1 coins hc).1, by
      have ha := (hseq.1 coins hc).2
      dsimp only [ac0Machine, ac0Kind, TapeState.toCfg] at ha
      dsimp only [M] at ha ⊢
      simp only [reduceCtorEq, ↓reduceIte, zero_add] at ha
      exact ha⟩, hseq.2⟩
  · have hrem_andOr : (1 + W + 1 + W + 1 + (W + 1 + W + 1)) +
        (4 * Ddcl + (10 * W + 10) + (r + 1) * (14 * W + 17 + 4 * Ddcl)) ≤ T := by
      rw [hT_eq]
      omega
    have hseq := DetRun.seq_spec hdr hrem_andOr
      (eval_andOr_spec tm b0 b10 b11 Kw Cw d c₁ c₂ Kwpos Cwpos C sTM htm (w := w) (W := W)
        (st0 := st0 + (1 + W + 1 + W + 1) + (W + 1 + W + 1))
        (Tchild := (r + 1) * (14 * W + 17 + 4 * Ddcl))
        hW hn hsz g (lt_of_le_of_lt (Program.fanInAtMost_iff.mp hFan g) hsW)
        ⟨r, hr⟩ neg hnot_kind ih hdep_child)
    exact ⟨fun coins hc => ⟨(hseq.1 coins hc).1, by
      have ha := (hseq.1 coins hc).2
      dsimp only [ac0Machine, ac0Kind, TapeState.toCfg] at ha
      dsimp only [M] at ha ⊢
      simp only [reduceCtorEq, ↓reduceIte, zero_add] at ha
      exact ha⟩, hseq.2⟩

private theorem eval_circuit_level_spec {kTM : ℕ} {StateTM : Type}
    (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d c₁ c₂ : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    (C : ∀ n, Circuit Unbounded.signature n 1) (s : ℕ → ℕ) (sTM : ℕ → ℕ)
    (htm : ∀ q, tm.ComputesInTimeAndSpace (encTC0DCLQuery q)
      [MultiTapeTM.indicator (ac0DirectConnectionLanguage C) q]
      (c₁ * (encTC0DCLQuery q).length + c₂) (sTM (encTC0DCLQuery q).length))
    {w : List Bool} {W : ℕ} (hW : 2 ≤ W) (hsz : w.length + (C w.length).size < 2 ^ W)
    (hFan : (C w.length).FanInAtMost (s w.length)) (hsW : s w.length < 2 ^ W) :
    ∀ (r : ℕ) (hr : r ≤ d) (wire : Wire w.length (C w.length).size) (neg : Bool) (st0 : ℕ),
      (C w.length).program.wireDepths wire ≤ r →
      let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
      let Ddcl := (46 + 7 * c₁ + kTM * (35 * c₁)) * W +
        (62 + 8 * c₁ + c₂ + kTM * (40 * c₁ + 5 * c₂ + 10))
      let T := (r + 1) * (14 * W + 17 + 4 * Ddcl)
      let ts : TapeState kTM :=
        { tN := tapeBits W w.length, tW := tapeBits W 0, tU := tapeBits W wire.toNat }
      (∀ coins : List Bool, coins.length = T →
        M.IsHalted (M.stepCoins w coins
          (ts.toCfg (.inr (.inr (.inl (.checkInput ⟨r, Nat.lt_succ_of_le hr⟩ neg)))) st0)).state ∧
        M.altCount w coins
          (ts.toCfg (.inr (.inr (.inl (.checkInput ⟨r, Nat.lt_succ_of_le hr⟩ neg)))) st0) ≤
          2 * r) ∧
      (M.AcceptsWithin w T
          (ts.toCfg (.inr (.inr (.inl (.checkInput ⟨r, Nat.lt_succ_of_le hr⟩ neg)))) st0) ↔
        (C w.length).program.trace Unbounded.interpretation (fun i => w[i.val]) wire = !neg) := by
  intro r
  induction r with
  | zero =>
    intro hr wire neg st0 hdep M Ddcl T ts
    cases wire with
    | input i =>
      exact (fun hin => ⟨fun coins hc =>
        ⟨(hin.1 coins hc).1, Nat.le_trans (hin.1 coins hc).2 (Nat.zero_le _)⟩, hin.2⟩)
        (eval_input_spec tm b0 b10 b11 Kw Cw d Kwpos Cwpos C (st0 := st0)
          (lt_of_le_of_lt (Nat.le_add_right _ _) hsz) (le_Tlevel W Ddcl 0)
          ⟨0, Nat.lt_succ_of_le hr⟩ i neg)
    | gate g =>
      exfalso
      simp only [Program.wireDepths_gateWire] at hdep
      have := Program.depths_pos (C w.length).program g
      omega
  | succ r ih =>
    intro hr wire neg st0 hdep M Ddcl T ts
    have hn : w.length < 2 ^ W := lt_of_le_of_lt (Nat.le_add_right _ _) hsz
    cases wire with
    | input i =>
      exact (fun hin => ⟨fun coins hc =>
        ⟨(hin.1 coins hc).1, Nat.le_trans (hin.1 coins hc).2 (Nat.zero_le _)⟩, hin.2⟩)
        (eval_input_spec tm b0 b10 b11 Kw Cw d Kwpos Cwpos C (st0 := st0) hn
          (le_Tlevel W Ddcl (r + 1)) ⟨r + 1, Nat.lt_succ_of_le hr⟩ i neg)
    | gate g =>
      exact eval_circuit_level_gate_step tm b0 b10 b11 Kw Cw d c₁ c₂ Kwpos Cwpos C s sTM htm
        hW hsz hFan hsW hr g neg st0 hdep
        (fun w' neg' st1 hw' => ih (Nat.le_of_lt hr) w' neg' st1 hw')

private theorem eval_root_post {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d c₁ c₂ : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    (C : ∀ n, Circuit Unbounded.signature n 1) (s : ℕ → ℕ) (sTM : ℕ → ℕ)
    (htm : ∀ q, tm.ComputesInTimeAndSpace (encTC0DCLQuery q)
      [MultiTapeTM.indicator (ac0DirectConnectionLanguage C) q]
      (c₁ * (encTC0DCLQuery q).length + c₂) (sTM (encTC0DCLQuery q).length))
    {w : List Bool} {W st0 : ℕ} (hW : 2 ≤ W) (hsz : w.length + (C w.length).size < 2 ^ W)
    (hDepth : (C w.length).depth ≤ d) (hFan : (C w.length).FanInAtMost (s w.length))
    (hsW : s w.length < 2 ^ W) (u' : ℕ) (hu' : u' < 2 ^ W) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let Ddcl := (46 + 7 * c₁ + kTM * (35 * c₁)) * W +
      (62 + 8 * c₁ + c₂ + kTM * (40 * c₁ + 5 * c₂ + 10))
    let ts : TapeState kTM :=
      { tN := tapeBits W w.length, tW := tapeBits W 0, tU' := tapeBits W u' }
    (∀ coins : List Bool, coins.length = Ddcl + (2 * W + 2) + (d + 1) * (14 * W + 17 + 4 * Ddcl) →
      M.IsHalted (M.stepCoins w coins (ts.toCfg (.inr (.inr (.inr
        (⟨false, 0, .tapeU', .const0, .const0, .afterOutput⟩, .initBnd))))
        (st0 + (2 * W + 2)))).state ∧
      M.altCount w coins (ts.toCfg (.inr (.inr (.inr
        (⟨false, 0, .tapeU', .const0, .const0, .afterOutput⟩, .initBnd))))
        (st0 + (2 * W + 2))) ≤ 2 * d) ∧
    (M.AcceptsWithin w (Ddcl + (2 * W + 2) + (d + 1) * (14 * W + 17 + 4 * Ddcl))
        (ts.toCfg (.inr (.inr (.inr
          (⟨false, 0, .tapeU', .const0, .const0, .afterOutput⟩, .initBnd))))
          (st0 + (2 * W + 2))) ↔
      u' = ((C w.length).outputs 0).toNat ∧
      (C w.length).program.trace Unbounded.interpretation (fun i => w[i.val])
        ((C w.length).outputs 0) = true) := by
  intro M Ddcl ts
  have hn : w.length < 2 ^ W := lt_of_le_of_lt (Nat.le_add_right _ _) hsz
  obtain ⟨S, hS, hdr⟩ := dcl_run_bnd tm b0 b10 b11 Kw Cw d c₁ c₂ Kwpos Cwpos C sTM htm
    (w := w) (st0 := st0 + (2 * W + 2)) hW hn (Nat.two_pow_pos W) (Nat.two_pow_pos W)
    (Nat.two_pow_pos W) hu' ⟨false, 0, .tapeU', .const0, .const0, .afterOutput⟩ ts
    rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    rfl rfl ⟨rfl, rfl⟩ trivial trivial
  cases hout : MultiTapeTM.indicator (ac0DirectConnectionLanguage C) ⟨0, w.length, u', 0, 0⟩
  · simp only [Fin.val_zero, hout] at hdr
    have hne : u' ≠ ((C w.length).outputs 0).toNat := fun heq => by
      have ht : MultiTapeTM.indicator (ac0DirectConnectionLanguage C)
          ⟨0, w.length, u', 0, 0⟩ = true := by
        rw [MultiTapeTM.indicator]
        split_ifs with h
        · rfl
        · exact False.elim (h ⟨heq, rfl, rfl⟩)
      rw [hout] at ht
      cases ht
    have hf := DetRun.finish_halt (T := Ddcl + (2 * W + 2) + (d + 1) * (14 * W + 17 + 4 * Ddcl)) hdr
      (le_trans hS (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
      (Or.inr (by dsimp only [M, ac0Machine, ac0Kind, ac0ReturnCont]; rfl))
      (by
        dsimp only [M, ac0Machine, ac0Kind, ac0ReturnCont]
        exact ⟨(fun h => by cases h), False.elim⟩)
    exact ⟨fun coins hc => ⟨(hf.1 coins hc).1, Nat.le_trans (hf.1 coins hc).2 (Nat.zero_le _)⟩,
      by dsimp only [M]; exact ⟨fun h => False.elim (hf.2.mp h), fun ⟨h, _⟩ => False.elim (hne h)⟩⟩
  · simp only [Fin.val_zero, hout] at hdr
    have heq : u' = ((C w.length).outputs 0).toNat := by
      rw [MultiTapeTM.indicator] at hout
      split_ifs at hout with h
      exact h.1
    subst heq
    have hmove := eval_moveU'ToU_run tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w) (W := W)
      (st0 := st0 + (2 * W + 2) + S) ⟨d, Nat.lt_succ_self d⟩ false ts
      rfl rfl (fun _ _ => rfl) rfl rfl rfl
    have hev := eval_circuit_level_spec tm b0 b10 b11 Kw Cw d c₁ c₂ Kwpos Cwpos C s sTM htm
      hW hsz hFan hsW d le_rfl ((C w.length).outputs 0) false
      (st0 + (2 * W + 2) + S + (W + 1 + (W + 1)))
      (le_trans ((C w.length).outputDepths_le_depth 0) hDepth)
    have hrem1 : W + 1 + (W + 1) + (d + 1) * (14 * W + 17 + 4 * Ddcl) ≤
        Ddcl + (2 * W + 2) + (d + 1) * (14 * W + 17 + 4 * Ddcl) - S := by omega
    have hrem0 : S + (Ddcl + (2 * W + 2) + (d + 1) * (14 * W + 17 + 4 * Ddcl) - S) ≤
        Ddcl + (2 * W + 2) + (d + 1) * (14 * W + 17 + 4 * Ddcl) := by omega
    have hseq0 := DetRun.seq_spec hdr hrem0 (DetRun.seq_spec hmove hrem1 hev)
    refine ⟨fun coins hc => ⟨(hseq0.1 coins hc).1, ?_⟩, ?_⟩
    · have ha := (hseq0.1 coins hc).2
      dsimp only [M, ac0Machine, TapeState.toCfg] at ha ⊢
      dsimp only [ac0Kind, ac0ReturnCont] at ha
      simpa only [Bool.false_eq_true, reduceCtorEq, ↓reduceIte, zero_add] using ha
    · simpa only [eq_self_iff_true, true_and, Bool.not_false] using hseq0.2

private theorem eval_root_spec {kTM : ℕ} {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (b0 b10 b11 : Bool) (Kw Cw d c₁ c₂ : ℕ) (Kwpos : 0 < Kw) (Cwpos : 0 < Cw)
    (C : ∀ n, Circuit Unbounded.signature n 1) (s : ℕ → ℕ) (sTM : ℕ → ℕ)
    (htm : ∀ q, tm.ComputesInTimeAndSpace (encTC0DCLQuery q)
      [MultiTapeTM.indicator (ac0DirectConnectionLanguage C) q]
      (c₁ * (encTC0DCLQuery q).length + c₂) (sTM (encTC0DCLQuery q).length))
    {w : List Bool} {W st0 : ℕ} (hW : 2 ≤ W) (hsz : w.length + (C w.length).size < 2 ^ W)
    (hDepth : (C w.length).depth ≤ d) (hFan : (C w.length).FanInAtMost (s w.length))
    (hsW : s w.length < 2 ^ W) :
    let M := ac0Machine tm b0 b10 b11 Kw Cw d Kwpos Cwpos
    let Ddcl := (46 + 7 * c₁ + kTM * (35 * c₁)) * W +
      (62 + 8 * c₁ + c₂ + kTM * (40 * c₁ + 5 * c₂ + 10))
    let Troot := (4 * W + 4 + Ddcl) + (d + 1) * (14 * W + 17 + 4 * Ddcl)
    let ts : TapeState kTM := { tN := tapeBits W w.length, tW := tapeBits W 0 }
    (∀ coins : List Bool, coins.length = Troot →
      M.IsHalted (M.stepCoins w coins (ts.toCfg (.inr (.inr (.inl .guessOutFwd))) st0)).state ∧
      M.altCount w coins (ts.toCfg (.inr (.inr (.inl .guessOutFwd))) st0) ≤ 2 * d) ∧
    (M.AcceptsWithin w Troot (ts.toCfg (.inr (.inr (.inl .guessOutFwd))) st0) ↔
      (C w.length).program.trace Unbounded.interpretation (fun i => w[i.val])
        ((C w.length).outputs 0) = true) := by
  intro M Ddcl Troot ts
  have hout_lt : ((C w.length).outputs 0).toNat < 2 ^ W := lt_trans (Wire.toNat_lt _) hsz
  have hg := eval_guessOut_spec tm b0 b10 b11 Kw Cw d Kwpos Cwpos (w := w) (W := W) (st0 := st0)
    ts rfl rfl rfl rfl
  have hpost := eval_root_post tm b0 b10 b11 Kw Cw d c₁ c₂ Kwpos Cwpos C s sTM htm (st0 := st0)
    hW hsz hDepth hFan hsW
  have hrem : (2 * W + 2) + (Ddcl + (2 * W + 2) + (d + 1) * (14 * W + 17 + 4 * Ddcl)) ≤
      Troot := by
    dsimp only [Troot]
    omega
  have hgs := GuessRun.seq_spec (isUniv := false) hg.1 hg.2 hrem hpost
  refine ⟨hgs.1, ?_⟩
  rw [hgs.2]
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact ⟨fun ⟨_, _, _, h⟩ => h, fun h => ⟨_, hout_lt, rfl, h⟩⟩

private theorem ac0_width_bound {n cs ds s_n c_n : ℕ} (hn : 2 ≤ n)
    (hcs : s_n ≤ cs * (n + 1) ^ ds) (hc : c_n ≤ s_n) :
    let L := Nat.size (n - 1)
    let W := (ds + 1) * L + (ds + Nat.size cs + 3)
    2 ≤ W ∧ s_n < 2 ^ W ∧ n + c_n < 2 ^ W ∧ L ≤ Nat.log2 n + 1 ∧ L ≤ W := by
  intro L W
  have h1 : n + 1 ≤ 2 ^ (L + 1) := by
    have hlt : n - 1 < 2 ^ L := Nat.lt_size_self (n - 1)
    rw [pow_succ']
    have := Nat.two_pow_pos L
    omega
  have hpow : (n + 1) ^ ds ≤ 2 ^ (ds * L + ds) := by
    refine (Nat.pow_le_pow_left h1 ds).trans_eq ?_
    rw [← pow_mul]
    ring_nf
  have hs_lt : cs * (n + 1) ^ ds < 2 ^ (ds * L + ds + Nat.size cs) := by
    have hmul : cs * 2 ^ (ds * L + ds) < 2 ^ Nat.size cs * 2 ^ (ds * L + ds) :=
      Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self cs) (Nat.two_pow_pos _)
    rw [← pow_add, Nat.add_comm (Nat.size cs)] at hmul
    exact lt_of_le_of_lt (Nat.mul_le_mul_left cs hpow) hmul
  have hW_sub : ds * L + ds + Nat.size cs ≤ W - 1 := by
    dsimp only [W]
    have hmul : (ds + 1) * L = ds * L + L := by ring
    omega
  have hL_sub : L ≤ W - 1 := by
    dsimp only [W]
    have hmul : (ds + 1) * L = ds * L + L := by ring
    omega
  have hsW1 : s_n < 2 ^ (W - 1) :=
    lt_of_lt_of_le (lt_of_le_of_lt hcs hs_lt) (Nat.pow_le_pow_right (by decide) hW_sub)
  have hnW1 : n < 2 ^ (W - 1) := by
    have hlt : n < 2 ^ (L + 1) := by
      have hsz1 : n - 1 < 2 ^ L := Nat.lt_size_self (n - 1)
      rw [pow_succ']
      have := Nat.two_pow_pos L
      omega
    have hL1 : L + 1 ≤ W - 1 := by
      dsimp only [W]
      have hmul : (ds + 1) * L = ds * L + L := by ring
      omega
    exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) hL1)
  have hsz : n + c_n < 2 ^ W := by
    rw [show W = W - 1 + 1 by
      dsimp only [W]
      omega, pow_succ]
    omega
  have hW2 : 2 ≤ W := by
    dsimp only [W]
    omega
  exact ⟨hW2, lt_of_lt_of_le hsW1 (Nat.pow_le_pow_right (by decide) (by omega)),
    hsz, Nat.size_le.mpr (lt_of_le_of_lt (Nat.sub_le _ _) Nat.lt_log2_self),
    by
      dsimp only [W]
      have hmul : (ds + 1) * L = ds * L + L := by ring
      omega⟩

private theorem ac0_step_sum_le (Lsz W d Cdcl1 Cdcl0 Kw Cw Llog : ℕ)
    (hW : W = Kw * Lsz + Cw) (hlog : Lsz ≤ Llog + 1) (hLW : Lsz ≤ W) :
    let A := 19 + Cdcl1 + (d + 1) * (14 + 4 * Cdcl1)
    let B := 20 + Cdcl0 + (d + 1) * (17 + 4 * Cdcl0)
    (6 * Lsz + 4) + ((W + 1 + (1 + Lsz + 1) + (1 + W + 1)) +
        (Lsz + 1 + (W - Lsz) + 1) + ((1 + Lsz + 1) + (W + 1)) + (W + 1 + (W + 1))) +
        ((4 * W + 4 + (Cdcl1 * W + Cdcl0)) +
          (d + 1) * (14 * W + 17 + 4 * (Cdcl1 * W + Cdcl0))) ≤
      (A * Kw) * (Llog + 1) + (A * Cw + B) := by
  intro A B
  have h1 : (6 * Lsz + 4) + ((W + 1 + (1 + Lsz + 1) + (1 + W + 1)) +
      (Lsz + 1 + (W - Lsz) + 1) + ((1 + Lsz + 1) + (W + 1)) + (W + 1 + (W + 1))) ≤
      15 * W + 16 := by omega
  have h2 : 15 * W + 16 + ((4 * W + 4 + (Cdcl1 * W + Cdcl0)) +
      (d + 1) * (14 * W + 17 + 4 * (Cdcl1 * W + Cdcl0))) = A * W + B := by
    dsimp only [A, B]
    ring
  have h3 : A * W + B ≤ (A * Kw) * (Llog + 1) + (A * Cw + B) := by
    rw [hW]
    calc A * (Kw * Lsz + Cw) + B
        = (A * Kw) * Lsz + (A * Cw + B) := by ring
      _ ≤ (A * Kw) * (Llog + 1) + (A * Cw + B) :=
          Nat.add_le_add_right (Nat.mul_le_mul_left (A * Kw) hlog) (A * Cw + B)
  calc (6 * Lsz + 4) + ((W + 1 + (1 + Lsz + 1) + (1 + W + 1)) +
          (Lsz + 1 + (W - Lsz) + 1) + ((1 + Lsz + 1) + (W + 1)) + (W + 1 + (W + 1))) +
          ((4 * W + 4 + (Cdcl1 * W + Cdcl0)) +
            (d + 1) * (14 * W + 17 + 4 * (Cdcl1 * W + Cdcl0)))
      ≤ 15 * W + 16 + ((4 * W + 4 + (Cdcl1 * W + Cdcl0)) +
          (d + 1) * (14 * W + 17 + 4 * (Cdcl1 * W + Cdcl0))) :=
          Nat.add_le_add_right h1 _
    _ = A * W + B := h2
    _ ≤ (A * Kw) * (Llog + 1) + (A * Cw + B) := h3

private theorem ac0Machine_decides_word {L : Set (List Bool)} [DecidablePred (· ∈ L)]
    (C : ∀ n, Circuit Unbounded.signature n 1) (d : ℕ) (s sTM : ℕ → ℕ)
    (cs ds c₁ c₂ kTM : ℕ) {StateTM : Type} (tm : MultiTapeTM kTM Bool StateTM)
    (htm : ∀ q, tm.ComputesInTimeAndSpace (encTC0DCLQuery q)
      [MultiTapeTM.indicator (ac0DirectConnectionLanguage C) q]
      (c₁ * (encTC0DCLQuery q).length + c₂) (sTM (encTC0DCLQuery q).length))
    (hcs : ∀ n, s n ≤ cs * (n + 1) ^ ds)
    (hC : ∀ n, (C n).Computes Unbounded.interpretation
        (single (Language.slice (L : Language Bool) n)) ∧
      (C n).depth ≤ d ∧ (C n).size ≤ s n ∧ (C n).FanInAtMost (s n))
    {w : List Bool} (hw2 : 2 ≤ w.length) :
    let Kw := ds + 1
    let Cw := ds + Nat.size cs + 3
    let M := ac0Machine tm (decide ([] ∈ L)) (decide ([false] ∈ L)) (decide ([true] ∈ L)) Kw Cw d
      (Nat.succ_pos ds) (Nat.succ_pos _)
    let Cdcl1 := 46 + 7 * c₁ + kTM * (35 * c₁)
    let Cdcl0 := 62 + 8 * c₁ + c₂ + kTM * (40 * c₁ + 5 * c₂ + 10)
    let A := 19 + Cdcl1 + (d + 1) * (14 + 4 * Cdcl1)
    let B := 20 + Cdcl0 + (d + 1) * (17 + 4 * Cdcl0)
    let Ttot := (A * Kw) * (Nat.log2 w.length + 1) + (A * Cw + B)
    (∀ coins : List Bool, coins.length = Ttot →
      M.IsHalted (M.stepCoins w coins M.initCfg).state ∧
      M.altCount w coins M.initCfg ≤ 2 * d) ∧
    (w ∈ L ↔ M.AcceptsWithin w Ttot M.initCfg) := by
  intro Kw Cw M Cdcl1 Cdcl0 A B Ttot
  let Lsz := Nat.size (w.length - 1)
  let W := Kw * Lsz + Cw
  obtain ⟨hW2, hsW, hsz, hL_log, hL_le_W⟩ :=
    ac0_width_bound hw2 (hcs w.length) (hC w.length).2.2.1
  have hinit := init_prefix_run tm (decide ([] ∈ L)) (decide ([false] ∈ L)) (decide ([true] ∈ L))
    Kw Cw d (Nat.succ_pos ds) (Nat.succ_pos _) hw2 (lt_of_le_of_lt (Nat.le_add_right _ _) hsz)
  have hroot := eval_root_spec tm (decide ([] ∈ L)) (decide ([false] ∈ L)) (decide ([true] ∈ L))
    Kw Cw d c₁ c₂ (Nat.succ_pos ds) (Nat.succ_pos _) C s sTM htm (w := w) (W := W)
    (st0 := (6 * Lsz + 4) + ((W + 1 + (1 + Lsz + 1) + (1 + W + 1)) +
      (Lsz + 1 + (W - Lsz) + 1) + ((1 + Lsz + 1) + (W + 1)) + (W + 1 + (W + 1))))
    hW2 hsz (hC w.length).2.1 (hC w.length).2.2.2 hsW
  have hT_bnd :=
    ac0_step_sum_le Lsz W d Cdcl1 Cdcl0 Kw Cw (Nat.log2 w.length) rfl hL_log hL_le_W
  have hseq := DetRun.seq_spec hinit hT_bnd hroot
  refine ⟨fun coins hc => ⟨(hseq.1 coins hc).1, ?_⟩, ?_⟩
  · have ha := (hseq.1 coins hc).2
    dsimp only [M, ac0Machine, TapeState.toCfg] at ha ⊢
    dsimp only [ac0Kind] at ha
    simpa only [reduceCtorEq, ↓reduceIte, zero_add] using ha
  · rw [hseq.2]
    have hof : List.ofFn (fun i : Fin w.length => w[i.val]) = w :=
      List.ext_getElem (by simp) (fun i _ _ => by simp)
    have hcomp := congrFun ((hC w.length).1 (fun i => w[i.val])) 0
    simp only [Circuit.eval, Function.comp_apply, single_apply] at hcomp
    have hslice :
        w ∈ L ↔
          Language.slice (L : Language Bool) w.length (fun i : Fin w.length => w[i.val]) =
            true :=
      ⟨fun hw => Language.slice_eq_true_iff.mpr (by
          have hw' : List.ofFn (fun i : Fin w.length => w[i.val]) ∈ L := by
            rwa [hof]
          exact hw'),
        fun hs => by
          have hm : List.ofFn (fun i : Fin w.length => w[i.val]) ∈ L :=
            Language.slice_eq_true_iff.mp hs
          rwa [hof] at hm⟩
    rw [hcomp]
    exact hslice

private theorem ac0Machine_decides {L : Set (List Bool)} (hL : L ∈ DLOGTIMEUniformAC0) :
    L ∈ BoundedAltLogTime Encoding.encBits := by
  classical
  obtain ⟨C, d, s, hs, hDCL, hC⟩ := hL
  obtain ⟨cs, ds, hcs⟩ := polynomiallyBounded_iff_le.mp hs
  obtain ⟨c₁, c₂, sTM, kTM, StateTM, hFin, tm, htm⟩ := hDCL
  let Kw := ds + 1
  let Cw := ds + Nat.size cs + 3
  let M := ac0Machine tm (decide ([] ∈ L)) (decide ([false] ∈ L)) (decide ([true] ∈ L)) Kw Cw d
    (Nat.succ_pos ds) (Nat.succ_pos _)
  let Cdcl1 := 46 + 7 * c₁ + kTM * (35 * c₁)
  let Cdcl0 := 62 + 8 * c₁ + c₂ + kTM * (40 * c₁ + 5 * c₂ + 10)
  let A := 19 + Cdcl1 + (d + 1) * (14 + 4 * Cdcl1)
  let B := 20 + Cdcl0 + (d + 1) * (17 + 4 * Cdcl0)
  refine ⟨9 + 2 * kTM, AC0State Kw Cw d kTM StateTM, inferInstance,
    M, A * Kw, A * Cw + B, 2 * d, fun w => ?_⟩
  dsimp only [Encoding.encBits, id_eq]
  let Ttot := (A * Kw) * (Nat.log2 w.length + 1) + (A * Cw + B)
  have hT2 : 2 ≤ Ttot := by
    have hB : 20 ≤ B := by
      dsimp only [B]
      exact le_trans (Nat.le_add_right 20 Cdcl0) (Nat.le_add_right _ _)
    dsimp only [Ttot]
    exact le_trans (by omega : 2 ≤ 20)
      (le_trans hB (le_trans (Nat.le_add_left _ _) (Nat.le_add_left _ _)))
  change (∀ coins : List Bool, coins.length = Ttot →
      M.IsHalted (M.stepCoins w coins M.initCfg).state ∧
      M.altCount w coins M.initCfg ≤ 2 * d) ∧
    (w ∈ L ↔ M.AcceptsWithin w Ttot M.initCfg)
  by_cases hw : w.length < 2
  · have hsh := ac0Machine_short tm (decide ([] ∈ L)) (decide ([false] ∈ L)) (decide ([true] ∈ L))
      Kw Cw d Ttot (Nat.succ_pos ds) (Nat.succ_pos _) hT2 hw
    refine ⟨fun coins hc => ⟨(hsh.1 coins hc).1, le_trans (hsh.1 coins hc).2 (Nat.zero_le _)⟩, ?_⟩
    rw [hsh.2]
    rcases w with _ | ⟨b, _ | ⟨c, t⟩⟩
    · simp
    · cases b <;> simp
    · simp only [List.length_cons] at hw
      omega
  · exact ac0Machine_decides_word C d s sTM cs ds c₁ c₂ kTM tm htm hcs hC (by omega)

/-- **`DLOGTIME`-uniform `AC⁰ ⊆ LH`**: every language decided by a `DLOGTIME`-uniform
constant-depth polynomial-size Boolean circuit family lies in `Complexity.LH encBits`.

Matches the binary input-length DCL variant of [BarringtonImmermanStraubing1990] (author copy,
p. 7; circuit-to-FO/LH simulation on pp. 19–20) alongside [Immerman1999, Theorem 5.30]
(identifying `LH` with first-order expressibility): `DLOGTIMEUniformAC0` encodes every
`TC0DCLQuery` field—including `inputLen`—in binary via `encTC0DCLQuery` with tags `0` (output
wire), `1` (gate kind), and `2` (indexed child wire), and requires `DTIME encTC0DCLQuery id`,
whose linear bound in `|encTC0DCLQuery q|` is `O(log n)` for polynomial-size circuits. -/
theorem DLOGTIMEUniformAC0_subset_LH :
    DLOGTIMEUniformAC0 ⊆ Complexity.LH Encoding.encBits := by
  intro L hL
  rw [← BoundedAltLogTime_eq_LH Encoding.encBits]
  exact ac0Machine_decides hL

/-- **Barrington–Immerman–Straubing characterization (`DLOGTIME`-uniform `AC⁰ = LH`)**
([BarringtonImmermanStraubing1990], author copy pp. 7, 19–20; [Immerman1999, Theorem 5.30]):
a binary language is decided by a `DLOGTIME`-uniform constant-depth polynomial-size unbounded-fan-in
Boolean circuit family (under the binary-`inputLen` 5-tuple query encoding `encTC0DCLQuery` with
tags `0..2` and `DTIME encTC0DCLQuery id` uniformity, i.e., `O(log n)` DCL time) if and only if
it lies in the logarithmic-time hierarchy `Complexity.LH encBits`. -/
theorem DLOGTIMEUniformAC0_eq_LH : DLOGTIMEUniformAC0 = Complexity.LH Encoding.encBits :=
  Set.Subset.antisymm DLOGTIMEUniformAC0_subset_LH LH_subset_DLOGTIMEUniformAC0

end Cslib.Circuits.Boolean
