/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.WordRAM.FourRussians.DualTableCursorCore
import CslibFrontier.Computability.WordRAM.BoundedExecRename
import CslibFrontier.Tactic.FinIndex
import CslibFrontier.Tactic.UpdateSimp

/-!
# Phase 0 and Phase 1 Stepping for `DualTableCursor` (`DualTableCursorPhase`)

Implements `CursorCtx` and the phase-0 and phase-1 bounded execution invariants on top of
`CslibFrontier.DataStructure.WordRAM.FourRussians.DualTableCursorCore`.

## Main definitions

* `CursorCtx`: bundled execution context and static invariants for cursor stepping proofs.
* `CursorCtx.inv`: shorthand for `CursorInv` instantiated with the context's inputs and layout.

## Main results

* `cursorPhase0Code_execBounded`: phase-0 scratchpad initialization and clearing preserves
  `CursorInv` within `B.buildScr + 12` instructions.
* `cursorPhase1Aux_execBounded`: one phase-1 evaluation tick preserves `CursorInv` within
  `6 * (B.prog t).length + 3 * m + 31` instructions.
-/

public section

namespace Cslib.DataStructure.WordRAM.FourRussians

open Cslib.WordRAM
open Cslib.WordRAM.FourRussians

/-! ## §5. Phase 0 and Phase 1 Execution Proofs -/

/-- Bundled cursor execution context and static invariants for `cursorTickCode` proofs. -/
structure CursorCtx {qTab r : ℕ} (B : BankSpec qTab) (C : CursorRegs B r)
    (w L shadowBase Lc Lf : ℕ) : Type where
  /-- Input register holding `shadowBase`. -/
  rShadowBase : Fin r
  /-- Input register holding `Lc`. -/
  rLc : Fin r
  /-- Input register holding `Lf`. -/
  rLf : Fin r
  /-- Input register holding `w`. -/
  rW : Fin r
  /-- Word width is at least `B.w₀`. -/
  hw0 : B.w₀ ≤ w
  /-- Shadow bank and scratch slice fit below memory limit `L`. -/
  hle : shadowBase + B.extraWords Lc Lf ≤ L
  /-- End of shadow bank and scratch fits in word width `w`. -/
  hfit : Fits w (shadowBase + B.extraWords Lc Lf)
  /-- Every sub-table's maximum evaluation width fits strictly below `w`. -/
  hcap : ∀ s, B.cMax * (B.cap Lc Lf s + 1) < w
  /-- Every sub-table program length is bounded by `2 ^ w`. -/
  hprog : ∀ s, (B.prog s).length ≤ 2 ^ w
  /-- Input registers are disjoint from all cursor registers. -/
  hdis : C.DisjointInputs rShadowBase rLc rLf rW

/-- Number of sub-tables fits in word width `w`. -/
theorem CursorCtx.hq {qTab r w L shadowBase Lc Lf : ℕ} {B : BankSpec qTab}
    {C : CursorRegs B r} (ctx : CursorCtx B C w L shadowBase Lc Lf) : Fits w qTab := by
  have hle : qTab ≤ B.tableWords Lc Lf := by
    calc qTab = ∑ _ : Fin qTab, 1 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      _ ≤ ∑ s : Fin qTab, 2 ^ (B.cap Lc Lf s + 1) :=
        Finset.sum_le_sum fun s _ => Nat.one_le_pow _ 2 two_pos
  have hfit := ctx.hfit
  dsimp only [BankSpec.extraWords] at hfit
  fits

/-- Word width in a `CursorCtx` is at least `1`. -/
theorem CursorCtx.hw1 {qTab r w L shadowBase Lc Lf : ℕ} {B : BankSpec qTab}
    {C : CursorRegs B r} (ctx : CursorCtx B C w L shadowBase Lc Lf) : 1 ≤ w := by
  have := B.hrw
  have := B.hr1
  have := ctx.hw0
  omega

private theorem CursorCtx.hw2 {qTab r w L shadowBase Lc Lf : ℕ} {B : BankSpec qTab}
    {C : CursorRegs B r} (ctx : CursorCtx B C w L shadowBase Lc Lf) (t : Fin qTab) : 2 < w := by
  have := B.hc2
  have := ctx.hcap t
  nlinarith

/-- Shorthand for `CursorInv` using the context's input registers and layout. -/
abbrev CursorCtx.inv {qTab r w L shadowBase Lc Lf : ℕ} {B : BankSpec qTab}
    {C : CursorRegs B r} (ctx : CursorCtx B C w L shadowBase Lc Lf) (initMem : ℕ → ℕ)
    (ticksLeft : ℕ) (x : Data r) : Prop :=
  CursorInv B C ctx.rShadowBase ctx.rLc ctx.rLf ctx.rW ⟨shadowBase, w, Lc, Lf⟩ initMem ticksLeft x

private theorem cursorPrev_of_write_tab {qTab : ℕ} (B : BankSpec qTab) (shadowBase Lc Lf : ℕ)
    {t : Fin qTab} {k xVal : ℕ} (_hk : k ≤ B.cap Lc Lf t) (hx_lt : xVal < 2 ^ k)
    {m₁ m₂ : ℕ → ℕ}
    (hm : ∀ a, a ≠ shadowBase + B.tableOffset Lc Lf t + prefixIndex k xVal → m₂ a = m₁ a)
    (hprev1 : ∀ s : Fin qTab, s.val < t.val → ∀ k' (x' : Fin (2 ^ k')), k' ≤ B.cap Lc Lf s →
      m₁ (shadowBase + B.tableOffset Lc Lf s + prefixIndex k' x'.val) = B.subOps s k' x')
    (hprev2 : ∀ k' (x' : Fin (2 ^ k')), k' < k →
      m₁ (shadowBase + B.tableOffset Lc Lf t + prefixIndex k' x'.val) = B.subOps t k' x')
    (hprev3 : ∀ x' (hx' : x' < xVal),
      m₁ (shadowBase + B.tableOffset Lc Lf t + prefixIndex k x') =
        B.subOps t k ⟨x', hx'.trans hx_lt⟩) :
    (∀ s : Fin qTab, s.val < t.val → ∀ k' (x' : Fin (2 ^ k')), k' ≤ B.cap Lc Lf s →
      m₂ (shadowBase + B.tableOffset Lc Lf s + prefixIndex k' x'.val) = B.subOps s k' x') ∧
    (∀ k' (x' : Fin (2 ^ k')), k' < k →
      m₂ (shadowBase + B.tableOffset Lc Lf t + prefixIndex k' x'.val) = B.subOps t k' x') ∧
    (∀ x' (hx' : x' < xVal),
      m₂ (shadowBase + B.tableOffset Lc Lf t + prefixIndex k x') =
        B.subOps t k ⟨x', hx'.trans hx_lt⟩) := by
  have hp : 2 ^ k ≤ prefixIndex k xVal := Nat.le_add_right _ _
  refine ⟨fun s hs k' x' hk' => ?_, fun k' x' hk' => ?_, fun x' hx' => ?_⟩
  · have h1 := prefixIndex_lt hk' x'.isLt
    have h2 : B.tableOffset Lc Lf s + 2 ^ (B.cap Lc Lf s + 1) ≤ B.tableOffset Lc Lf t := by
      simpa only [BankSpec.tableOffset, Fin.eta] using
        BankSpec.prefixSum_add_le (fun u => 2 ^ (B.cap Lc Lf u + 1)) hs t.isLt.le
    exact (hm _ (by omega)).trans (hprev1 s hs k' x' hk')
  · have := x'.isLt
    have : 2 ^ (k' + 1) ≤ 2 ^ k := Nat.pow_le_pow_right two_pos hk'
    rw [Nat.pow_succ'] at this
    dsimp only [prefixIndex] at *
    exact (hm _ (by omega)).trans (hprev2 k' x' hk')
  · dsimp only [prefixIndex] at hm ⊢
    exact (hm _ (by omega)).trans (hprev3 x' hx')

/-- Preserving the table region preserves all previously written table entries. -/
theorem cursorPrev_of_mem_tab {qTab : ℕ} (B : BankSpec qTab) (shadowBase Lc Lf : ℕ)
    {t : Fin qTab} {k xVal : ℕ} (hk : k ≤ B.cap Lc Lf t) (hx_lt : xVal < 2 ^ k)
    {m₁ m₂ : ℕ → ℕ}
    (hm : ∀ a < shadowBase + B.tableWords Lc Lf, m₂ a = m₁ a)
    (hprev1 : ∀ s : Fin qTab, s.val < t.val → ∀ k' (x' : Fin (2 ^ k')), k' ≤ B.cap Lc Lf s →
      m₁ (shadowBase + B.tableOffset Lc Lf s + prefixIndex k' x'.val) = B.subOps s k' x')
    (hprev2 : ∀ k' (x' : Fin (2 ^ k')), k' < k →
      m₁ (shadowBase + B.tableOffset Lc Lf t + prefixIndex k' x'.val) = B.subOps t k' x')
    (hprev3 : ∀ x' (hx' : x' < xVal),
      m₁ (shadowBase + B.tableOffset Lc Lf t + prefixIndex k x') =
        B.subOps t k ⟨x', hx'.trans hx_lt⟩) :
    (∀ s : Fin qTab, s.val < t.val → ∀ k' (x' : Fin (2 ^ k')), k' ≤ B.cap Lc Lf s →
      m₂ (shadowBase + B.tableOffset Lc Lf s + prefixIndex k' x'.val) = B.subOps s k' x') ∧
    (∀ k' (x' : Fin (2 ^ k')), k' < k →
      m₂ (shadowBase + B.tableOffset Lc Lf t + prefixIndex k' x'.val) = B.subOps t k' x') ∧
    (∀ x' (hx' : x' < xVal),
      m₂ (shadowBase + B.tableOffset Lc Lf t + prefixIndex k x') =
        B.subOps t k ⟨x', hx'.trans hx_lt⟩) := by
  refine ⟨fun s hs k' x' hk' => ?_, fun k' x' hk' => ?_, fun x' hx' => ?_⟩
  · have := prefixIndex_lt hk' x'.isLt
    have := B.tableOffset_add_le Lc Lf s
    exact (hm _ (by omega)).trans (hprev1 s hs k' x' hk')
  · have := prefixIndex_lt (hk'.le.trans hk) x'.isLt
    have := B.tableOffset_add_le Lc Lf t
    exact (hm _ (by omega)).trans (hprev2 k' x' hk')
  · have := prefixIndex_lt hk (hx'.trans hx_lt)
    have := B.tableOffset_add_le Lc Lf t
    exact (hm _ (by omega)).trans (hprev3 x' hx')

/-- Preserving non-scalar, non-scratch registers preserves cursor input registers and `env`. -/
theorem cursorPres_inputs {qTab r w shadowBase Lc Lf : ℕ} (B : BankSpec qTab)
    (C : CursorRegs B r) (rShadowBase rLc rLf rW : Fin r)
    (hdis : C.DisjointInputs rShadowBase rLc rLf rW) {x y : Data r}
    (hsb : x.regs rShadowBase = shadowBase) (hlc : x.regs rLc = Lc) (hlf : x.regs rLf = Lf)
    (hw : x.regs rW = w) (henv : x.regs ∘ C.env = (B.bank shadowBase w Lc Lf).env)
    (hpres : ∀ reg, (∀ j : Fin 11, C.scalar j ≠ reg) → (∀ j : Fin B.buildScr, C.scr j ≠ reg) →
      y.regs reg = x.regs reg) :
    y.regs rShadowBase = shadowBase ∧ y.regs rLc = Lc ∧ y.regs rLf = Lf ∧ y.regs rW = w ∧
      y.regs ∘ C.env = (B.bank shadowBase w Lc Lf).env :=
  have hsb_d : ∀ i, C.emb i ≠ rShadowBase := fun i => match hdis i with | ⟨h, _, _, _⟩ => h
  have hlc_d : ∀ i, C.emb i ≠ rLc := fun i => match hdis i with | ⟨_, h, _, _⟩ => h
  have hlf_d : ∀ i, C.emb i ≠ rLf := fun i => match hdis i with | ⟨_, _, h, _⟩ => h
  have hw_d : ∀ i, C.emb i ≠ rW := fun i => match hdis i with | ⟨_, _, _, h⟩ => h
  ⟨(hpres _ (fun _ => hsb_d _) (fun _ => hsb_d _)).trans hsb,
   (hpres _ (fun _ => hlc_d _) (fun _ => hlc_d _)).trans hlc,
   (hpres _ (fun _ => hlf_d _) (fun _ => hlf_d _)).trans hlf,
   (hpres _ (fun _ => hw_d _) (fun _ => hw_d _)).trans hw,
   funext fun u => (hpres _ (C.scalar_ne_env · u)
     fun j => (C.env_ne_scr u j).symm).trans (congrFun henv u)⟩

/-- Scratch slice size at prefix `k` is bounded by `B.scrWords` and `B.extraWords`. -/
theorem scrSlice_le_extraWords {qTab : ℕ} (B : BankSpec qTab) (Lc Lf : ℕ)
    {t : Fin qTab} {k : ℕ} (hk : k ≤ B.cap Lc Lf t) :
    2 ^ (B.cMax * (k + 1)) ≤ B.scrWords Lc Lf ∧
      B.tableWords Lc Lf + 2 ^ (B.cMax * (k + 1)) ≤ B.extraWords Lc Lf := by
  have hle : 2 ^ (B.cMax * (k + 1)) ≤ B.scrWords Lc Lf :=
    (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ (by omega))).trans
      (Finset.le_sup (f := fun s : Fin qTab => 2 ^ (B.cMax * (B.cap Lc Lf s + 1)))
        (Finset.mem_univ t))
  refine ⟨hle, ?_⟩
  dsimp only [BankSpec.extraWords]
  omega

/-- Addresses outside `[sb, sb + extraWords)` lie outside the active scratch slice. -/
theorem cursor_outside_of_scr_outside {qTab : ℕ} (B : BankSpec qTab)
    (sb Lc Lf a : ℕ) (ha : a < sb ∨ sb + B.extraWords Lc Lf ≤ a) :
    a < sb + B.tableWords Lc Lf ∨ sb + B.extraWords Lc Lf ≤ a := by
  rcases ha with h | h
  · exact Or.inl (by omega)
  · exact Or.inr h

/-- Environment end register `C.env ⟨4 * qTab, _⟩` holds `shadowBase + B.tableWords Lc Lf`. -/
theorem CursorCtx.end_reg {qTab r w L shadowBase Lc Lf : ℕ} {B : BankSpec qTab}
    {C : CursorRegs B r} (_ : CursorCtx B C w L shadowBase Lc Lf) {x : Data r}
    (henv : x.regs ∘ C.env = (B.bank shadowBase w Lc Lf).env) :
    x.regs (C.env ⟨4 * qTab, by omega⟩) = shadowBase + B.tableWords Lc Lf := by
  have h : x.regs (C.env ⟨4 * qTab, by omega⟩) =
      (B.bank shadowBase w Lc Lf).env (Fin.natAdd (4 * qTab) 0) :=
    congrFun henv (Fin.natAdd (4 * qTab) 0)
  exact h.trans (B.bank shadowBase w Lc Lf).env_end

private theorem CursorCtx.scrBase_bound {qTab r w L shadowBase Lc Lf : ℕ} {B : BankSpec qTab}
    {C : CursorRegs B r} (ctx : CursorCtx B C w L shadowBase Lc Lf)
    {t : Fin qTab} {k : ℕ} (hk : k ≤ B.cap Lc Lf t) :
    shadowBase + B.tableWords Lc Lf + 2 ^ (B.cMax * (k + 1)) ≤ L ∧
      Fits w (shadowBase + B.tableWords Lc Lf + 2 ^ (B.cMax * (k + 1))) := by
  have h1 := (scrSlice_le_extraWords B Lc Lf hk).2
  have h2 := ctx.hle
  have h3 := ctx.hfit
  dsimp only [BankSpec.extraWords] at h1 h2 h3
  exact ⟨by omega, by fits⟩

private theorem cursorPhase0_d0_bdd {qTab : ℕ} (B : BankSpec qTab)
    {t : Fin qTab} {k xVal : ℕ} (hx_lt : xVal < 2 ^ k) :
    (Data.init (r := B.nRegs t) [k, xVal]).Bounded (B.cMax * (k + 1)) := by
  have hc2 := B.hc2
  refine Data.Bounded.init ⟨(by decide : 2 < 2 ^ 2).trans_le
    (Nat.pow_le_pow_right two_pos (by nlinarith)), fun v hv => ?_⟩
  rcases List.mem_cons.mp hv with rfl | hv'
  · exact Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right two_pos (by nlinarith))
  · rw [List.mem_singleton.mp hv']
    exact hx_lt.trans_le (Nat.pow_le_pow_right two_pos (by nlinarith))

/-- Convenience constructor for active (`rDone = 0`) states of `CursorInv`. -/
theorem cursorInv_active_mk {qTab r w L shadowBase Lc Lf : ℕ} {B : BankSpec qTab}
    {C : CursorRegs B r} (ctx : CursorCtx B C w L shadowBase Lc Lf) {initMem : ℕ → ℕ}
    {x y : Data r} (hb : y.Bounded w)
    (hsb : x.regs ctx.rShadowBase = shadowBase) (hlc : x.regs ctx.rLc = Lc)
    (hlf : x.regs ctx.rLf = Lf) (hw : x.regs ctx.rW = w)
    (henv : x.regs ∘ C.env = (B.bank shadowBase w Lc Lf).env)
    (hout : ∀ a, a < shadowBase ∨ shadowBase + B.extraWords Lc Lf ≤ a → y.mem a = initMem a)
    (hpres : ∀ reg, (∀ j : Fin 11, C.scalar j ≠ reg) → (∀ j : Fin B.buildScr, C.scr j ≠ reg) →
      y.regs reg = x.regs reg)
    {t : Fin qTab} {k xVal phase remEval clearCur : ℕ}
    (hd0 : y.regs C.rDone = 0) (ht : y.regs C.rT = t.val) (hk_eq : y.regs C.rK = k)
    (hx_eq : y.regs C.rX = xVal) (hpk : y.regs C.rPowK = 2 ^ k)
    (hsl : y.regs C.rScrLen = 2 ^ (B.cMax * (k + 1)))
    (hph : y.regs C.rPhase = phase) (hcc : y.regs C.rClearCur = clearCur)
    (hk : k ≤ B.cap Lc Lf t) (hx_lt : xVal < 2 ^ k)
    (hp1 : ∀ s : Fin qTab, s.val < t.val → ∀ k' (x' : Fin (2 ^ k')), k' ≤ B.cap Lc Lf s →
      y.mem (shadowBase + B.tableOffset Lc Lf s + prefixIndex k' x'.val) = B.subOps s k' x')
    (hp2 : ∀ k' (x' : Fin (2 ^ k')), k' < k →
      y.mem (shadowBase + B.tableOffset Lc Lf t + prefixIndex k' x'.val) = B.subOps t k' x')
    (hp3 : ∀ x' (hx' : x' < xVal),
      y.mem (shadowBase + B.tableOffset Lc Lf t + prefixIndex k x') =
        B.subOps t k ⟨x', hx'.trans hx_lt⟩)
    (hbody : (phase = 0 ∧ ∀ a, shadowBase + B.tableWords Lc Lf ≤ a →
        a < shadowBase + B.extraWords Lc Lf → y.mem a = 0) ∨
      (phase = 1 ∧ ∃ (evalD : Data (B.nRegs t)) (pc : ℕ),
        let emb := C.scr ∘ bankEmb B t
        evalD.Bounded (B.cMax * (k + 1)) ∧ pc < (B.prog t).length ∧
        remEval ≤ 2 ^ (B.cMax * (k + 1)) ∧
        y.regs (emb (Fin.natAdd (B.nRegs t) 0)) = pc ∧
        y.regs (emb (Fin.natAdd (B.nRegs t) 1)) = 0 ∧
        (∀ j : Fin (B.nRegs t), y.regs (emb (Fin.castAdd 16 j)) = evalD.regs j) ∧
        (∀ a < 2 ^ (B.cMax * (k + 1)),
          y.mem (shadowBase + B.tableWords Lc Lf + a) = evalD.mem a) ∧
        (∀ a, shadowBase + B.tableWords Lc Lf + 2 ^ (B.cMax * (k + 1)) ≤ a →
          a < shadowBase + B.extraWords Lc Lf → y.mem a = 0) ∧
        ∃ finalS, Runs (B.cMax * (k + 1)) (B.prog t) ⟨pc, evalD⟩ finalS remEval ∧
          step (B.cMax * (k + 1)) (B.prog t) finalS = .halt (B.subOps t k ⟨xVal, hx_lt⟩)) ∨
      (phase = 2 ∧ clearCur < 2 ^ (B.cMax * (k + 1)) ∧
        y.mem (shadowBase + B.tableOffset Lc Lf t + prefixIndex k xVal) =
          B.subOps t k ⟨xVal, hx_lt⟩ ∧
        (∀ a < clearCur, y.mem (shadowBase + B.tableWords Lc Lf + a) = 0) ∧
        ∀ a, shadowBase + B.tableWords Lc Lf + 2 ^ (B.cMax * (k + 1)) ≤ a →
          a < shadowBase + B.extraWords Lc Lf → y.mem a = 0)) :
    ctx.inv initMem (cursorTicksLeft B Lc Lf t.val k xVal phase remEval clearCur) y :=
  let ⟨ysb, ylc, ylf, yw, yenv⟩ := cursorPres_inputs B C ctx.rShadowBase ctx.rLc ctx.rLf ctx.rW
    ctx.hdis hsb hlc hlf hw henv hpres
  ⟨hb, ysb, ylc, ylf, yw, yenv, hout, Or.inr ⟨hd0, t, k, xVal, phase, remEval, clearCur, ht,
    hk_eq, hx_eq, hpk, hsl, hph, hcc, hk, hx_lt, rfl, hp1, hp2, hp3, hbody⟩⟩

private theorem writePhase0Mem_execBounded {qTab r w L : ℕ} (B : BankSpec qTab) (C : CursorRegs B r)
    (scrBase k xVal : ℕ) (hbound : scrBase + 3 ≤ L) (hfit : Fits w (scrBase + 3)) (hw2 : 2 < w)
    {x : Data r} (hb : x.Bounded w) (hx_end : x.regs (C.env ⟨4 * qTab, by omega⟩) = scrBase)
    (hx_k : x.regs C.rK = k) (hx_x : x.regs C.rX = xVal)
    (tail : Code .standard r) {mTail : ℕ} {P : Data r → Prop}
    (htail : ∀ y, y.Bounded w →
      y.mem = Function.update (Function.update (Function.update x.mem scrBase 2)
        (scrBase + 1) k) (scrBase + 2) xVal →
      (∀ reg, reg ≠ C.rTmp0 → reg ≠ C.rTmp1 → reg ≠ C.rTmp2 → y.regs reg = x.regs reg) →
      ∃ z, ExecBounded w L tail y z mTail ∧ P z) :
    ∃ z, ExecBounded w L (.seq (.op (.copy C.rTmp0 (C.env ⟨4 * qTab, by omega⟩)))
          (.seq (.op (.const C.rTmp2 2)) (.seq (.op (.store C.rTmp0 C.rTmp2))
            (.seq (.op (.const C.rTmp2 1)) (.seq (.op (.bin .add C.rTmp1 C.rTmp0 C.rTmp2))
              (.seq (.op (.store C.rTmp1 C.rK))
                (.seq (.op (.bin .add C.rTmp1 C.rTmp1 C.rTmp2))
                  (.seq (.op (.store C.rTmp1 C.rX)) (.seq (.op (.const C.rTmp1 0))
                    (.seq (.op (.const C.rTmp2 0))
                      (.seq (.op (.const C.rTmp0 0)) tail))))))))))) x z (11 + mTail) ∧ P z := by
  have hd (a b : Fin 11) (h : a ≠ b := by decide) : C.scalar a ≠ C.scalar b := C.scalar_inj h
  let s1 := x.set C.rTmp0 (x.regs (C.env ⟨4 * qTab, by omega⟩))
  let s2 := s1.set C.rTmp2 2
  let s3 := s2.write (s2.regs C.rTmp0) (s2.regs C.rTmp2)
  let s4 := s3.set C.rTmp2 1
  let s5 := s4.set C.rTmp1 (BinOp.add.eval (s4.regs C.rTmp0) (s4.regs C.rTmp2))
  let s6 := s5.write (s5.regs C.rTmp1) (s5.regs C.rK)
  let s7 := s6.set C.rTmp1 (BinOp.add.eval (s6.regs C.rTmp1) (s6.regs C.rTmp2))
  let s8 := s7.write (s7.regs C.rTmp1) (s7.regs C.rX)
  let y := ((s8.set C.rTmp1 0).set C.rTmp2 0).set C.rTmp0 0
  have hf2 : Fits w 2 := (by decide : 2 < 2 ^ 2).trans (Nat.pow_lt_pow_right one_lt_two hw2)
  have hf1 : Fits w 1 := fits_one (by omega)
  obtain ⟨hs2_0, hs2_2, hs4_0, hs4_2, hs5_1, hs5_k, hs6_1, hs6_2, hs7_1, hs7_x, hym⟩ :
      s2.regs C.rTmp0 = scrBase ∧ s2.regs C.rTmp2 = 2 ∧ s4.regs C.rTmp0 = scrBase ∧
      s4.regs C.rTmp2 = 1 ∧ s5.regs C.rTmp1 = scrBase + 1 ∧ s5.regs C.rK = k ∧
      s6.regs C.rTmp1 = scrBase + 1 ∧ s6.regs C.rTmp2 = 1 ∧ s7.regs C.rTmp1 = scrBase + 2 ∧
      s7.regs C.rX = xVal ∧ y.mem = Function.update (Function.update
        (Function.update x.mem scrBase 2) (scrBase + 1) k) (scrBase + 2) xVal := by
    have h02 : C.rTmp0 ≠ C.rTmp2 := hd 8 10
    have h21 : C.rTmp2 ≠ C.rTmp1 := hd 10 9
    have hk0 : C.rK ≠ C.rTmp0 := hd 1 8
    have hk1 : C.rK ≠ C.rTmp1 := hd 1 9
    have hk2 : C.rK ≠ C.rTmp2 := hd 1 10
    have hx0 : C.rX ≠ C.rTmp0 := hd 2 8
    have hx1 : C.rX ≠ C.rTmp1 := hd 2 9
    have hx2 : C.rX ≠ C.rTmp2 := hd 2 10
    simp only [y, s8, s7, s6, s5, s4, s3, s2, s1, hx_end, hx_k, hx_x, Data.set_regs,
      Data.set_mem, Data.write_regs, Data.write_mem, BinOp.eval, Function.update_of_ne h02,
      Function.update_of_ne h21, Function.update_of_ne hk0, Function.update_of_ne hk1,
      Function.update_of_ne hk2, Function.update_of_ne hx0, Function.update_of_ne hx1,
      Function.update_of_ne hx2, Function.update_self, and_self]
  have hba1 : Fits w (BinOp.add.eval (s4.regs C.rTmp0) (s4.regs C.rTmp2)) := by
    rw [BinOp.eval, hs4_0, hs4_2]
    exact hfit.of_le (by omega)
  have hba2 : Fits w (BinOp.add.eval (s6.regs C.rTmp1) (s6.regs C.rTmp2)) := by
    rw [BinOp.eval, hs6_1, hs6_2]
    exact hfit.of_le (by omega)
  have hm1 : s2.regs C.rTmp0 < L := hs2_0.symm ▸ (by omega : scrBase < L)
  have hm2 : s5.regs C.rTmp1 < L := hs5_1.symm ▸ (by omega : scrBase + 1 < L)
  have hm3 : s7.regs C.rTmp1 < L := hs7_1.symm ▸ (by omega : scrBase + 2 < L)
  have hy_bdd : y.Bounded w := (((((((((hb.set (hx_end ▸ hb.1 _)).set hf2).write
    (hs2_2.symm ▸ hf2)).set hf1).set hba1).write (hs5_k.symm ▸ hx_k ▸ hb.1 C.rK)).set
    hba2).write (hs7_x.symm ▸ hx_x ▸ hb.1 C.rX)).set (fits_zero w)).set
    (fits_zero w) |>.set (fits_zero w)
  obtain ⟨z, hz, hp⟩ := htail y hy_bdd hym fun reg h0 h1 h2 => by
    simp only [y, s8, s7, s6, s5, s4, s3, s2, s1, Data.set_regs, Data.write_regs,
      Function.update_of_ne h0, Function.update_of_ne h1, Function.update_of_ne h2]
  refine ⟨z, (ExecBounded.copy.seq ((ExecBounded.const hf2).seq ((ExecBounded.store hm1).seq
    ((ExecBounded.const hf1).seq ((ExecBounded.bin hba1).seq ((ExecBounded.store hm2).seq
      ((ExecBounded.bin hba2).seq ((ExecBounded.store hm3).seq
        ((ExecBounded.const (fits_zero w)).seq ((ExecBounded.const (fits_zero w)).seq
          ((ExecBounded.const (fits_zero w)).seq hz))))))))))).mono (by omega), hp⟩

private theorem cursorPhase0_scr_mem {qTab r : ℕ} (B : BankSpec qTab) (_ : CursorRegs B r)
    {t : Fin qTab} (scrBase k xVal : ℕ) {x z1 y : Data r}
    (hz1_mem : z1.mem = Function.update (Function.update (Function.update x.mem scrBase 2)
      (scrBase + 1) k) (scrBase + 2) xVal)
    (hy_mem : y.mem = z1.mem)
    {hi : ℕ} (hx_zero : ∀ a, scrBase ≤ a → a < hi → x.mem a = 0)
    {n : ℕ} (_hn1 : 4 ≤ n) (hn2 : scrBase + n ≤ hi) :
    ∀ a < n, y.mem (scrBase + a) = (Data.init (r := B.nRegs t) [k, xVal]).mem a := by
  intro a ha
  rw [hy_mem, hz1_mem]
  rcases a with _ | _ | _ | a'
  · update_simp
  · update_simp
  · update_simp
  · update_simp
    rw [hx_zero (scrBase + (a' + 3)) (by omega) (by omega)]
    simp only [Data.init_mem_succ, List.getD_cons_succ, List.getD_nil]

private theorem cursorPhase0_clear {qTab r w L : ℕ} (B : BankSpec qTab) (C : CursorRegs B r)
    (hw1 : 1 ≤ w) (scrBase k xVal hi : ℕ) {x z1 : Data r}
    (hz1_mem : z1.mem = Function.update (Function.update
      (Function.update x.mem scrBase 2) (scrBase + 1) k) (scrBase + 2) xVal)
    (hz1_pres : ∀ reg, reg ≠ C.rTmp0 → reg ≠ C.rTmp1 → reg ≠ C.rTmp2 → z1.regs reg = x.regs reg) :
    ∃ y, ExecBounded w L (.seq ((clearRangeCode (B := .standard) (N := B.buildScr) 0 B.buildScr
          (Nat.zero_add _).le).rename C.scr) (.op (.const C.rPhase 1)))
        z1 y (B.buildScr + 1) ∧
      y.mem = z1.mem ∧ y.regs C.rPhase = 1 ∧
      (∀ reg, (∀ j : Fin B.buildScr, C.scr j ≠ reg) →
        reg ≠ C.rTmp0 → reg ≠ C.rTmp1 → reg ≠ C.rTmp2 → reg ≠ C.rPhase →
        y.regs reg = x.regs reg) ∧
      (∀ j : Fin B.buildScr, y.regs (C.scr j) = 0) ∧
      (∀ a, a < scrBase ∨ hi ≤ a → scrBase + 3 ≤ hi → y.mem a = x.mem a) := by
  obtain ⟨z2, hz2, hz2_mem, hz2_zero, hz2_pres⟩ := clearScrRegs_execBounded B C z1
  let y := z2.set C.rPhase 1
  refine ⟨y, hz2.seq (ExecBounded.const (B := .standard) (fits_one (by omega))),
    by rw [Data.set_mem, hz2_mem], by rw [Data.set_regs, Function.update_self],
    fun reg hrs h0 h1 h2 hp => by
      rw [Data.set_regs, Function.update_of_ne hp, hz2_pres reg hrs, hz1_pres reg h0 h1 h2],
    fun j => by
      dsimp only [y, CursorRegs.rPhase]
      rw [Data.set_regs, Function.update_of_ne (C.scalar_ne_scr _ _).symm]
      exact hz2_zero j,
    fun a ha hhi => by
      rw [Data.set_mem, hz2_mem, hz1_mem]
      update_simp⟩

/-- Bounded execution and `CursorInv` step for `cursorPhase0Code`. -/
theorem cursorPhase0Code_execBounded {qTab r w L shadowBase Lc Lf : ℕ}
    {B : BankSpec qTab} {C : CursorRegs B r} (ctx : CursorCtx B C w L shadowBase Lc Lf)
    {t : Fin qTab} {k xVal : ℕ} (hk : k ≤ B.cap Lc Lf t) (hx_lt : xVal < 2 ^ k)
    {initMem : ℕ → ℕ} {x : Data r}
    (hx : ctx.inv initMem (cursorTicksLeft B Lc Lf t.val k xVal 0 0 0) x)
    (hx_done : x.regs C.rDone = 0) (hx_t : x.regs C.rT = t.val) (hx_k : x.regs C.rK = k)
    (hx_x : x.regs C.rX = xVal)
    (hx_zero : ∀ a, shadowBase + B.tableWords Lc Lf ≤ a → a < shadowBase + B.extraWords Lc Lf →
      x.mem a = 0) :
    ∃ y ticksLeft',
      ExecBounded w L (cursorPhase0Code B C) x y (B.buildScr + 12) ∧
      ticksLeft' + 1 ≤ cursorTicksLeft B Lc Lf t.val k xVal 0 0 0 ∧
      ctx.inv initMem ticksLeft' y := by
  rcases hx with ⟨hb, hsb, hlc, hlf, hw_eq, henv, hout, h | ⟨_, t', k', xv', _, _, cc', ht', hk',
    hxv', hpk, hsl, _, hcc, _, _, _, hp1, hp2, hp3, _⟩⟩
  · exact absurd h.1 (by omega)
  obtain rfl : t = t' := Fin.ext (hx_t.symm.trans ht')
  obtain rfl : k = k' := by omega
  obtain rfl : xVal = xv' := by omega
  let scrBase := shadowBase + B.tableWords Lc Lf
  have hc2 := B.hc2
  have hscr_hi := (scrSlice_le_extraWords B Lc Lf hk).2
  have hscr_ge : 4 ≤ 2 ^ (B.cMax * (k + 1)) :=
    (by decide : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right two_pos (by nlinarith))
  have ⟨hbound, hfit_scr⟩ := ctx.scrBase_bound hk
  obtain ⟨tTot, htTot_le, finalS, nRuns, hruns, hhalt, htTot_eq⟩ := B.hrun t k ⟨xVal, hx_lt⟩
  obtain ⟨y, hy_ex, ticksLeft', htl, hy_inv⟩ := writePhase0Mem_execBounded (L := L)
      (mTail := B.buildScr + 1)
      (P := fun y => ∃ tl', tl' + 1 ≤ cursorTicksLeft B Lc Lf t.val k xVal 0 0 0 ∧
        ctx.inv initMem tl' y) B C scrBase k xVal (by omega) (by fits) (ctx.hw2 t) hb
      (ctx.end_reg henv) hx_k hx_x (.seq ((clearRangeCode (B := .standard) (N := B.buildScr) 0
        B.buildScr (Nat.zero_add _).le).rename C.scr) (.op (.const C.rPhase 1)))
      fun z1 hz1_bdd hz1_mem hz1_pres => by
    obtain ⟨y, hy_ex, hy_mem, hy_ph, hy_pres, hy_scr0, hy_tab⟩ :=
      cursorPhase0_clear B C ctx.hw1 scrBase k xVal (shadowBase + B.extraWords Lc Lf)
        hz1_mem hz1_pres
    obtain ⟨hp1', hp2', hp3'⟩ := cursorPrev_of_mem_tab B shadowBase Lc Lf hk hx_lt
      (fun a ha => hy_tab a (Or.inl ha) (by omega)) hp1 hp2 hp3
    have hd_sc (j : Fin 11) (hj : j.val < 8 := by decide) (h5 : j.val ≠ 5 := by decide) :
        y.regs (C.scalar j) = x.regs (C.scalar j) :=
      hy_pres _ (fun k' => (C.scalar_ne_scr _ k').symm) (C.scalar_inj (Fin.ne_of_val_ne (by omega)))
        (C.scalar_inj (Fin.ne_of_val_ne (by omega))) (C.scalar_inj (Fin.ne_of_val_ne (by omega)))
        (C.scalar_inj (Fin.ne_of_val_ne (by omega)))
    refine ⟨y, hy_ex, cursorTicksLeft B Lc Lf t.val k xVal 1 nRuns cc',
      by simpa only [cursorTicksLeft, Nat.not_le_of_gt t.isLt, ↓reduceDIte, ↓reduceIte,
        Nat.one_ne_zero] using by omega,
      cursorInv_active_mk ctx (hy_ex.bounded hz1_bdd) hsb hlc hlf hw_eq henv
        (fun a ha => (hy_tab a (cursor_outside_of_scr_outside B shadowBase Lc Lf a ha)
          (by omega)).trans (hout a ha))
        (fun reg hs hr => hy_pres reg hr (hs 8).symm (hs 9).symm (hs 10).symm (hs 5).symm)
        ((hd_sc 7).trans hx_done) ((hd_sc 0).trans hx_t) ((hd_sc 1).trans hx_k)
        ((hd_sc 2).trans hx_x) (show y.regs C.rPowK = 2 ^ k from (hd_sc 3).trans hpk)
        (show y.regs C.rScrLen = 2 ^ (B.cMax * (k + 1)) from (hd_sc 4).trans hsl)
        hy_ph ((hd_sc 6).trans hcc) hk hx_lt
        hp1' hp2' hp3' (Or.inr (Or.inl ⟨rfl, Data.init [k, xVal], 0,
          cursorPhase0_d0_bdd B hx_lt, pc_lt_of_exec hruns hhalt, by omega,
          hy_scr0 _, hy_scr0 _, fun _ => hy_scr0 _,
          cursorPhase0_scr_mem B C scrBase k xVal hz1_mem hy_mem hx_zero hscr_ge
            (by omega : scrBase + 2 ^ (B.cMax * (k + 1)) ≤ shadowBase + B.extraWords Lc Lf),
          fun a ha1 ha2 => by
            rw [hy_mem, hz1_mem]
            update_simp
            exact hx_zero a (by omega) ha2,
          finalS, hruns, hhalt⟩))⟩
  exact ⟨y, ticksLeft', hy_ex.mono (by omega), htl, hy_inv⟩

private theorem bankEmb_inj {qTab : ℕ} (B : BankSpec qTab) (t : Fin qTab) :
    Function.Injective (bankEmb B t) := fun _ _ h =>
  Fin.ext (congrArg (fun z : Fin B.buildScr => z.val) h)

private theorem cursorPhase1_lift_inj {qTab r : ℕ} (B : BankSpec qTab) (C : CursorRegs B r)
    (t : Fin qTab) :
    Function.Injective ((C.scr ∘ bankEmb B t) ∘ Fin.castAdd 11) := fun _ _ h =>
  Fin.ext (by
    have hv := congrArg Fin.val ((bankEmb_inj B t) (C.scr_inj h))
    simp only [Fin.val_castAdd] at hv
    exact hv)

private theorem cursorPhase1_emb_init {qTab r : ℕ} (B : BankSpec qTab) (C : CursorRegs B r)
    (t : Fin qTab) (scrBase pc : ℕ) (evalD : Data (B.nRegs t)) (x : Data r)
    (hpc : x.regs ((C.scr ∘ bankEmb B t) (Fin.natAdd (B.nRegs t) 0)) = pc)
    (hhalt : x.regs ((C.scr ∘ bankEmb B t) (Fin.natAdd (B.nRegs t) 1)) = 0)
    (hregs : ∀ j : Fin (B.nRegs t),
      x.regs ((C.scr ∘ bankEmb B t) (Fin.castAdd 16 j)) = evalD.regs j) :
    let emb := C.scr ∘ bankEmb B t
    let z := (x.set (emb (Fin.natAdd (B.nRegs t) 3)) scrBase).set
      (emb (Fin.natAdd (B.nRegs t) 4)) 0
    z.comap (emb ∘ Fin.castAdd 11) =
      { embedData ![scrBase, 0] (embedData ![pc, 0,
        x.regs (emb (Fin.natAdd (B.nRegs t) 2))] evalD) with mem := x.mem } := by
  refine Data.ext (funext fun u => ?_) rfl
  let emb := C.scr ∘ bankEmb B t
  have hne : ∀ {a b : Fin (B.nRegs t + 16)}, a.val ≠ b.val → emb a ≠ emb b :=
    fun hab h => hab (congrArg Fin.val ((bankEmb_inj B t) (C.scr_inj h)))
  have hna {a : Fin (B.nRegs t + 16)} (ha : a.val < B.nRegs t + 3) {m : Fin 16} (hm : 3 ≤ m.val) :
      emb a ≠ emb (Fin.natAdd (B.nRegs t) m) := hne (by
    simp only [Fin.val_natAdd]
    omega)
  have hpres : ∀ {a : Fin (B.nRegs t + 16)}, a.val < B.nRegs t + 3 →
      ((x.set (emb (Fin.natAdd (B.nRegs t) 3)) scrBase).set
        (emb (Fin.natAdd (B.nRegs t) 4)) 0).regs (emb a) = x.regs (emb a) := fun ha => by
    simp only [Data.set_regs]
    rw [Function.update_of_ne (hna ha (by decide)), Function.update_of_ne (hna ha (by decide))]
  dsimp only [emb, Function.comp_apply] at hpc hhalt hregs hpres hne
  refine Fin.addCases (m := B.nRegs t + 3) (n := 2) (fun i => ?_) (fun j => ?_) u
  · refine Fin.addCases (m := B.nRegs t) (n := 3) (fun d => ?_) (fun c => ?_) i
    · simp only [Data.comap_regs, Function.comp_apply, embedData_regs_castAdd]
      rw [show C.scr (bankEmb B t (Fin.castAdd 11 (Fin.castAdd 2 (Fin.castAdd 3 d)))) =
          C.scr (bankEmb B t (Fin.castAdd 16 d)) from congrArg emb (Fin.ext rfl),
        hpres (Nat.lt_of_lt_of_le d.isLt (Nat.le_add_right _ 3)), hregs d]
    · simp only [Data.comap_regs, Function.comp_apply, embedData_regs_castAdd,
        embedData_regs_natAdd]
      rw [show C.scr (bankEmb B t (Fin.castAdd 11 (Fin.castAdd 2 (Fin.natAdd (B.nRegs t) c)))) =
          C.scr (bankEmb B t (Fin.natAdd (B.nRegs t) (Fin.castAdd 13 c))) from
          congrArg emb (Fin.ext rfl),
        hpres (Nat.add_lt_add_left c.isLt _)]
      fin_cases c <;> first | exact hpc | exact hhalt | rfl
  · simp only [Data.comap_regs, Function.comp_apply, embedData_regs_natAdd, Data.set_regs]
    rcases j with ⟨_ | j', hj⟩
    · rw [show C.scr (bankEmb B t (Fin.castAdd 11 (Fin.natAdd (B.nRegs t + 3) ⟨0, hj⟩))) =
          C.scr (bankEmb B t (Fin.natAdd (B.nRegs t) 3)) from congrArg emb (Fin.ext rfl),
        Function.update_of_ne (hne (by
          simp only [Fin.val_natAdd]
          omega)), Function.update_self]
      rfl
    · obtain rfl : j' = 0 := by omega
      rw [show C.scr (bankEmb B t (Fin.castAdd 11 (Fin.natAdd (B.nRegs t + 3) ⟨1, hj⟩))) =
          C.scr (bankEmb B t (Fin.natAdd (B.nRegs t) 4)) from congrArg emb (Fin.ext (by
            simp only [Fin.val_castAdd, Fin.val_natAdd]
            omega)),
        Function.update_self]
      rfl

private theorem cursorPhase1Sub_one_ne {qTab r : ℕ} (B : BankSpec qTab) (C : CursorRegs B r)
    (t : Fin qTab) (u : Fin (B.nRegs t + 5)) :
    (C.scr ∘ bankEmb B t) (Fin.castAdd 11 u) ≠
      (C.scr ∘ bankEmb B t) (Fin.natAdd (B.nRegs t) 5) := fun h => by
  have hne := (bankEmb_inj B t) (C.scr_inj h)
  fin_index

private theorem cursorPhase1Sub_lift {qTab r w L shadowBase Lc Lf : ℕ}
    {B : BankSpec qTab} {C : CursorRegs B r} (ctx : CursorCtx B C w L shadowBase Lc Lf)
    (t : Fin qTab) (pc : ℕ) (evalD : Data (B.nRegs t)) (x : Data r) (hb : x.Bounded w)
    (hx_env : x.regs ∘ C.env = (B.bank shadowBase w Lc Lf).env)
    (hx_pc : x.regs ((C.scr ∘ bankEmb B t) (Fin.natAdd (B.nRegs t) 0)) = pc)
    (hx_h0 : x.regs ((C.scr ∘ bankEmb B t) (Fin.natAdd (B.nRegs t) 1)) = 0)
    (hx_regs : ∀ j : Fin (B.nRegs t),
      x.regs ((C.scr ∘ bankEmb B t) (Fin.castAdd 16 j)) = evalD.regs j)
    {pc' haltFlag outVal : ℕ} {outD' : Data (B.nRegs t)} {outMem : ℕ → ℕ} {m : ℕ}
    (hstep_ex : ExecBounded w L
      (expandCode (relocateEvalOp (B.nRegs t)) (Fin.castAdd 2) (dispatchList 0 (B.prog t)))
      ({ embedData ![shadowBase + B.tableWords Lc Lf, 0]
          (embedData ![pc, 0, x.regs ((C.scr ∘ bankEmb B t) (Fin.natAdd (B.nRegs t) 2))] evalD)
        with mem := x.mem })
      ({ embedData ![shadowBase + B.tableWords Lc Lf, 0]
          (embedData ![pc', haltFlag, outVal] outD') with mem := outMem }) m)
    (tail : Code .standard r) {mTail : ℕ} {P : Data r → Prop}
    (htail : ∀ z3 : Data r, z3.Bounded w → z3.mem = outMem →
      z3.regs ((C.scr ∘ bankEmb B t) (Fin.natAdd (B.nRegs t) 0)) = pc' →
      z3.regs ((C.scr ∘ bankEmb B t) (Fin.natAdd (B.nRegs t) 1)) = haltFlag →
      z3.regs ((C.scr ∘ bankEmb B t) (Fin.natAdd (B.nRegs t) 2)) = outVal →
      z3.regs ((C.scr ∘ bankEmb B t) (Fin.natAdd (B.nRegs t) 5)) = 1 →
      (∀ j : Fin (B.nRegs t),
        z3.regs ((C.scr ∘ bankEmb B t) (Fin.castAdd 16 j)) = outD'.regs j) →
      (∀ reg, (∀ j : Fin B.buildScr, C.scr j ≠ reg) → z3.regs reg = x.regs reg) →
      ∃ y, ExecBounded w L tail z3 y mTail ∧ P y) :
    let emb := C.scr ∘ bankEmb B t
    ∃ y, ExecBounded w L
      (.seq (.op (.copy (emb (Fin.natAdd (B.nRegs t) 3)) (C.env ⟨4 * qTab, by omega⟩)))
        (.seq (.op (.const (emb (Fin.natAdd (B.nRegs t) 4)) 0))
          (.seq ((expandCode (relocateEvalOp (B.nRegs t)) (Fin.castAdd 2)
              (dispatchList 0 (B.prog t))).rename (emb ∘ Fin.castAdd 11))
            (.seq (.op (.const (emb (Fin.natAdd (B.nRegs t) 5)) 1)) tail))))
      x y (m + 3 + mTail) ∧ P y := by
  let emb := C.scr ∘ bankEmb B t
  let lift := emb ∘ Fin.castAdd 11
  let x₁ := (x.set (emb (Fin.natAdd (B.nRegs t) 3)) (shadowBase + B.tableWords Lc Lf)).set
    (emb (Fin.natAdd (B.nRegs t) 4)) 0
  let outFull : Data (B.nRegs t + 5) :=
    { embedData ![shadowBase + B.tableWords Lc Lf, 0]
        (embedData ![pc', haltFlag, outVal] outD') with mem := outMem }
  have hz2_ex : ExecBounded w L ((expandCode (relocateEvalOp (B.nRegs t)) (Fin.castAdd 2)
      (dispatchList 0 (B.prog t))).rename lift) x₁ (outFull.extend lift x₁) m :=
    (cursorPhase1_emb_init B C t (shadowBase + B.tableWords Lc Lf) pc evalD x hx_pc hx_h0 hx_regs ▸
      hstep_ex).rename (cursorPhase1_lift_inj B C t)
  let z2 := outFull.extend lift x₁
  let z3 := z2.set (emb (Fin.natAdd (B.nRegs t) 5)) 1
  have hf1 : Fits w 1 := fits_one (Nat.one_le_iff_ne_zero.mp ctx.hw1)
  have hfit_sb : Fits w (shadowBase + B.tableWords Lc Lf) := by
    have := ctx.hfit
    dsimp only [BankSpec.extraWords] at this
    fits
  have hz3_bdd : z3.Bounded w := (hz2_ex.bounded ((hb.set hfit_sb).set (fits_zero w))).set hf1
  have hz3_cast (u : Fin (B.nRegs t + 5)) (v : Fin (B.nRegs t + 16)) (h : u.val = v.val) :
      z3.regs (emb v) = outFull.regs u := by
    have hne : ((C.scr ∘ bankEmb B t) ∘ Fin.castAdd 11) u ≠
        (C.scr ∘ bankEmb B t) (Fin.natAdd (B.nRegs t) 5) := cursorPhase1Sub_one_ne B C t u
    rw [show emb v = lift u from congrArg emb (Fin.ext h.symm)]
    dsimp only [z3, emb, lift]
    rw [Data.set_regs, Function.update_of_ne hne]
    exact congrArg (fun d => d.regs u) (Data.comap_extend (cursorPhase1_lift_inj B C t) outFull x₁)
  have hz3_pres : ∀ reg, (∀ j : Fin B.buildScr, C.scr j ≠ reg) → z3.regs reg = x.regs reg :=
    fun reg hr => by
      have hne_lift : ∀ u, ((C.scr ∘ bankEmb B t) ∘ Fin.castAdd 11) u ≠ reg := fun u => hr _
      have hne_s (k : Fin 16) : reg ≠ (C.scr ∘ bankEmb B t) (Fin.natAdd (B.nRegs t) k) :=
        (hr _).symm
      dsimp only [z3, z2, emb, lift, x₁]
      rw [Data.set_regs, Function.update_of_ne (hne_s 5),
        Data.extend_regs_of_forall_ne outFull _ reg hne_lift]
      have h4 := hne_s 4
      have h3 := hne_s 3
      simp only [Data.set_regs]
      update_simp
  obtain ⟨y, hy_tail, hy_P⟩ := htail z3 hz3_bdd (Data.extend_mem lift outFull x₁)
    ((hz3_cast (Fin.castAdd 2 (Fin.natAdd (B.nRegs t) 0)) (Fin.natAdd (B.nRegs t) 0) rfl).trans
      ((embedData_regs_castAdd _ _ _).trans (embedData_regs_natAdd _ _ 0)))
    ((hz3_cast (Fin.castAdd 2 (Fin.natAdd (B.nRegs t) 1)) (Fin.natAdd (B.nRegs t) 1) rfl).trans
      ((embedData_regs_castAdd _ _ _).trans (embedData_regs_natAdd _ _ 1)))
    ((hz3_cast (Fin.castAdd 2 (Fin.natAdd (B.nRegs t) 2)) (Fin.natAdd (B.nRegs t) 2) rfl).trans
      ((embedData_regs_castAdd _ _ _).trans (embedData_regs_natAdd _ _ 2)))
    (by
      dsimp only [z3]
      rw [Data.set_regs, Function.update_self])
    (fun j => (hz3_cast (Fin.castAdd 2 (Fin.castAdd 3 j)) (Fin.castAdd 16 j) rfl).trans
      ((embedData_regs_castAdd _ _ _).trans (embedData_regs_castAdd _ _ j)))
    hz3_pres
  exact ⟨y, ((ctx.end_reg hx_env ▸ ExecBounded.copy).seq <| (ExecBounded.const (B := .standard)
    (fits_zero w)).seq <| hz2_ex.seq <| (ExecBounded.const (B := .standard) hf1).seq hy_tail).mono
    (by omega), hy_P⟩

private def cursorPhase1Tail {qTab r : ℕ} (B : BankSpec qTab) (C : CursorRegs B r)
    (t : Fin qTab) : Code .standard r :=
  let emb := C.scr ∘ bankEmb B t
  .branch (.eq (emb (Fin.natAdd (B.nRegs t) 1)) (emb (Fin.natAdd (B.nRegs t) 5)))
    (.seq (.op (.bin .add (emb (Fin.natAdd (B.nRegs t) 4)) (C.env ⟨4 * t.val + 0, by omega⟩)
        C.rPowK))
      (.seq (.op (.bin .add (emb (Fin.natAdd (B.nRegs t) 4)) (emb (Fin.natAdd (B.nRegs t) 4))
          C.rX))
        (.seq (.op (.store (emb (Fin.natAdd (B.nRegs t) 4)) (emb (Fin.natAdd (B.nRegs t) 2))))
          (.seq (.op (.const C.rClearCur 0)) (.op (.const C.rPhase 2))))))
    .skip

private theorem cursorPhase1Sub_unpack {qTab r w L shadowBase Lc Lf : ℕ}
    {B : BankSpec qTab} {C : CursorRegs B r} (ctx : CursorCtx B C w L shadowBase Lc Lf)
    {t : Fin qTab} {k xVal remEval : ℕ} (hx_lt : xVal < 2 ^ k)
    {initMem : ℕ → ℕ} {x : Data r}
    (hx : ctx.inv initMem (cursorTicksLeft B Lc Lf t.val k xVal 1 remEval 0) x)
    (hx_t : x.regs C.rT = t.val) (hx_k : x.regs C.rK = k) (hx_x : x.regs C.rX = xVal) :
    x.Bounded w ∧ x.regs ∘ C.env = (B.bank shadowBase w Lc Lf).env ∧ x.regs C.rDone = 0 ∧
      x.regs C.rPowK = 2 ^ k ∧ x.regs C.rScrLen = 2 ^ (B.cMax * (k + 1)) ∧
      (∃ cc', x.regs C.rClearCur = cc') ∧
      (∀ s : Fin qTab, s.val < t.val → ∀ k' (x' : Fin (2 ^ k')), k' ≤ B.cap Lc Lf s →
        x.mem (shadowBase + B.tableOffset Lc Lf s + prefixIndex k' x'.val) = B.subOps s k' x') ∧
      (∀ k' (x' : Fin (2 ^ k')), k' < k →
        x.mem (shadowBase + B.tableOffset Lc Lf t + prefixIndex k' x'.val) = B.subOps t k' x') ∧
      (∀ x' (hx' : x' < xVal),
        x.mem (shadowBase + B.tableOffset Lc Lf t + prefixIndex k x') =
          B.subOps t k ⟨x', hx'.trans hx_lt⟩) := by
  rcases hx with ⟨hb, _, _, _, _, henv, _, ⟨_, h0, _⟩ | ⟨hd0, t', k', xv', _, _, cc', ht', hk',
    hxv', hpk, hsl, _, hcc, _, _, _, hp1, hp2, hp3, _⟩⟩
  · dsimp only [cursorTicksLeft] at h0
    simp only [Nat.not_le_of_gt t.isLt, ↓reduceDIte, ↓reduceIte, Nat.one_ne_zero] at h0
    have := Nat.two_pow_pos (B.cMax * (k + 1))
    omega
  obtain ⟨rfl, rfl, rfl⟩ : t = t' ∧ k = k' ∧ xVal = xv' :=
    ⟨Fin.ext (hx_t.symm.trans ht'), by omega, by omega⟩
  exact ⟨hb, henv, hd0, hpk, hsl, ⟨cc', hcc⟩, hp1, hp2, hp3⟩

private theorem cursorPhase1Sub_finish {qTab r w L shadowBase Lc Lf : ℕ}
    {B : BankSpec qTab} {C : CursorRegs B r} (ctx : CursorCtx B C w L shadowBase Lc Lf)
    {t : Fin qTab} {k xVal remIn remEval phase' clearCur' : ℕ}
    (hk : k ≤ B.cap Lc Lf t) (hx_lt : xVal < 2 ^ k)
    {initMem : ℕ → ℕ} {x z : Data r}
    (hx : ctx.inv initMem (cursorTicksLeft B Lc Lf t.val k xVal 1 remIn 0) x)
    (hx_done : x.regs C.rDone = 0) (hx_t : x.regs C.rT = t.val) (hx_k : x.regs C.rK = k)
    (hx_x : x.regs C.rX = xVal) (hx_pk : x.regs C.rPowK = 2 ^ k)
    (hx_sl : x.regs C.rScrLen = 2 ^ (B.cMax * (k + 1)))
    (hz_bdd : z.Bounded w)
    (hout : ∀ a, a < shadowBase ∨ shadowBase + B.extraWords Lc Lf ≤ a → z.mem a = x.mem a)
    (hpres : ∀ reg, (∀ j : Fin 11, C.scalar j ≠ reg) → (∀ j : Fin B.buildScr, C.scr j ≠ reg) →
      z.regs reg = x.regs reg)
    (hsc_keep : ∀ j : Fin 11, j.val < 5 ∨ j.val = 7 → z.regs (C.scalar j) = x.regs (C.scalar j))
    (hph : z.regs C.rPhase = phase') (hcc : z.regs C.rClearCur = clearCur')
    (hp1 : ∀ s : Fin qTab, s.val < t.val → ∀ k' (x' : Fin (2 ^ k')), k' ≤ B.cap Lc Lf s →
      z.mem (shadowBase + B.tableOffset Lc Lf s + prefixIndex k' x'.val) = B.subOps s k' x')
    (hp2 : ∀ k' (x' : Fin (2 ^ k')), k' < k →
      z.mem (shadowBase + B.tableOffset Lc Lf t + prefixIndex k' x'.val) = B.subOps t k' x')
    (hp3 : ∀ x' (hx' : x' < xVal),
      z.mem (shadowBase + B.tableOffset Lc Lf t + prefixIndex k x') =
        B.subOps t k ⟨x', hx'.trans hx_lt⟩)
    (hbody : (phase' = 0 ∧ ∀ a, shadowBase + B.tableWords Lc Lf ≤ a →
        a < shadowBase + B.extraWords Lc Lf → z.mem a = 0) ∨
      (phase' = 1 ∧ ∃ (evalD : Data (B.nRegs t)) (pc : ℕ),
        let emb := C.scr ∘ bankEmb B t
        evalD.Bounded (B.cMax * (k + 1)) ∧ pc < (B.prog t).length ∧
        remEval ≤ 2 ^ (B.cMax * (k + 1)) ∧
        z.regs (emb (Fin.natAdd (B.nRegs t) 0)) = pc ∧
        z.regs (emb (Fin.natAdd (B.nRegs t) 1)) = 0 ∧
        (∀ j : Fin (B.nRegs t), z.regs (emb (Fin.castAdd 16 j)) = evalD.regs j) ∧
        (∀ a < 2 ^ (B.cMax * (k + 1)),
          z.mem (shadowBase + B.tableWords Lc Lf + a) = evalD.mem a) ∧
        (∀ a, shadowBase + B.tableWords Lc Lf + 2 ^ (B.cMax * (k + 1)) ≤ a →
          a < shadowBase + B.extraWords Lc Lf → z.mem a = 0) ∧
        ∃ finalS, Runs (B.cMax * (k + 1)) (B.prog t) ⟨pc, evalD⟩ finalS remEval ∧
          step (B.cMax * (k + 1)) (B.prog t) finalS = .halt (B.subOps t k ⟨xVal, hx_lt⟩)) ∨
      (phase' = 2 ∧ clearCur' < 2 ^ (B.cMax * (k + 1)) ∧
        z.mem (shadowBase + B.tableOffset Lc Lf t + prefixIndex k xVal) =
          B.subOps t k ⟨xVal, hx_lt⟩ ∧
        (∀ a < clearCur', z.mem (shadowBase + B.tableWords Lc Lf + a) = 0) ∧
        ∀ a, shadowBase + B.tableWords Lc Lf + 2 ^ (B.cMax * (k + 1)) ≤ a →
          a < shadowBase + B.extraWords Lc Lf → z.mem a = 0)) :
    ctx.inv initMem (cursorTicksLeft B Lc Lf t.val k xVal phase' remEval clearCur') z := by
  rcases hx with ⟨_, hx_sb, hx_lc, hx_lf, hx_w, hx_env, hx_out, _⟩
  exact cursorInv_active_mk ctx hz_bdd hx_sb hx_lc hx_lf hx_w hx_env
    (fun a ha => (hout a ha).trans (hx_out a ha)) hpres
    ((hsc_keep 7 (Or.inr rfl)).trans hx_done) ((hsc_keep 0 (Or.inl (by decide))).trans hx_t)
    ((hsc_keep 1 (Or.inl (by decide))).trans hx_k) ((hsc_keep 2 (Or.inl (by decide))).trans hx_x)
    ((hsc_keep 3 (Or.inl (by decide))).trans hx_pk)
    ((hsc_keep 4 (Or.inl (by decide))).trans hx_sl) hph hcc hk hx_lt hp1 hp2 hp3 hbody

private theorem cursorPhase1_haltStore {qTab r w L shadowBase Lc Lf : ℕ}
    {B : BankSpec qTab} {C : CursorRegs B r} (ctx : CursorCtx B C w L shadowBase Lc Lf)
    {t : Fin qTab} {k xVal : ℕ} (hx_lt : xVal < 2 ^ k)
    (hex : shadowBase + B.tableOffset Lc Lf t + prefixIndex k xVal <
      shadowBase + B.extraWords Lc Lf) {z3 : Data r}
    (hz3_tab : z3.regs (C.env ⟨4 * t.val + 0, by omega⟩) = shadowBase + B.tableOffset Lc Lf t)
    (hz3_pk : z3.regs C.rPowK = 2 ^ k) (hz3_x : z3.regs C.rX = xVal)
    (hz3_out : z3.regs ((C.scr ∘ bankEmb B t) (Fin.natAdd (B.nRegs t) 2)) =
      B.subOps t k ⟨xVal, hx_lt⟩) :
    ∃ y, ExecBounded w L
        (.seq (.op (.bin .add ((C.scr ∘ bankEmb B t) (Fin.natAdd (B.nRegs t) 4))
            (C.env ⟨4 * t.val + 0, by omega⟩) C.rPowK))
          (.seq (.op (.bin .add ((C.scr ∘ bankEmb B t) (Fin.natAdd (B.nRegs t) 4))
              ((C.scr ∘ bankEmb B t) (Fin.natAdd (B.nRegs t) 4)) C.rX))
            (.seq (.op (.store ((C.scr ∘ bankEmb B t) (Fin.natAdd (B.nRegs t) 4))
                ((C.scr ∘ bankEmb B t) (Fin.natAdd (B.nRegs t) 2))))
              (.seq (.op (.const C.rClearCur 0)) (.op (.const C.rPhase 2))))))
        z3 y 5 ∧
      y.regs C.rClearCur = 0 ∧ y.regs C.rPhase = 2 ∧
      y.mem = Function.update z3.mem (shadowBase + B.tableOffset Lc Lf t + prefixIndex k xVal)
        (B.subOps t k ⟨xVal, hx_lt⟩) ∧
      ∀ reg, reg ≠ (C.scr ∘ bankEmb B t) (Fin.natAdd (B.nRegs t) 4) →
        reg ≠ C.rClearCur → reg ≠ C.rPhase → y.regs reg = z3.regs reg := by
  let rA := (C.scr ∘ bankEmb B t) (Fin.natAdd (B.nRegs t) 4)
  let rO := (C.scr ∘ bankEmb B t) (Fin.natAdd (B.nRegs t) 2)
  let rE := C.env ⟨4 * t.val + 0, by omega⟩
  let s1 := z3.set rA (z3.regs rE + z3.regs C.rPowK)
  let s2 := s1.set rA (s1.regs rA + s1.regs C.rX)
  let s3 := s2.write (s2.regs rA) (s2.regs rO)
  let y := (s3.set C.rClearCur 0).set C.rPhase 2
  have hro : rO ≠ rA := fun h => by
    have := (bankEmb_inj B t) (C.scr_inj h)
    fin_index
  obtain ⟨hs1_a, hs1_x, hs2_a, hs2_o⟩ :
      s1.regs rA = shadowBase + B.tableOffset Lc Lf t + 2 ^ k ∧ s1.regs C.rX = xVal ∧
      s2.regs rA = shadowBase + B.tableOffset Lc Lf t + prefixIndex k xVal ∧
      s2.regs rO = B.subOps t k ⟨xVal, hx_lt⟩ := by
    have hx_ne : C.rX ≠ rA := C.scalar_ne_scr 2 _
    have hro_u : (C.scr ∘ bankEmb B t) (Fin.natAdd (B.nRegs t) 2) ≠ rA := hro
    simp only [s2, s1, rO, rE, Data.set_regs, hz3_tab, hz3_pk, Function.update_self,
      Function.update_of_ne hx_ne, hz3_x, Function.update_of_ne hro_u, hz3_out, prefixIndex,
      Nat.add_assoc, and_self]
  have hcc : C.rClearCur ≠ C.rPhase := C.scalar_inj (by decide : (6 : Fin 11) ≠ 5)
  refine ⟨y, (ExecBounded.bin (f := .add) (d := rA) (i := rE) (j := C.rPowK) (x := z3)
        (ctx.hfit.of_le (by
          rw [BinOp.eval, hz3_tab, hz3_pk]
          dsimp only [prefixIndex] at hex
          omega))).seq ((ExecBounded.bin (f := .add) (d := rA) (i := rA) (j := C.rX) (x := s1)
        (ctx.hfit.of_le (by
          rw [BinOp.eval, hs1_a, hs1_x, Nat.add_assoc]
          exact hex.le))).seq ((ExecBounded.store (a := rA) (s := rO) (x := s2)
        (hs2_a.symm ▸ hex.trans_le ctx.hle)).seq
      ((ExecBounded.const (fits_zero w)).seq (ExecBounded.const
        ((by decide : 2 < 2 ^ 2).trans (Nat.pow_lt_pow_right one_lt_two (ctx.hw2 t))))))),
    by simp only [y, Data.set_regs, Function.update_of_ne hcc, Function.update_self],
    by simp only [y, Data.set_regs, Function.update_self],
    by simp only [y, s3, s2, s1, Data.set_mem, Data.write_mem, hs2_a, hs2_o],
    fun reg ha hcc' hph => by
      simp only [y, s3, s2, s1, rA, Data.set_regs, Data.write_regs, Function.update_of_ne hph,
        Function.update_of_ne hcc']
      rw [Function.update_of_ne ha, Function.update_of_ne ha]⟩

private theorem cursorPhase1_haltDisp {qTab r w L shadowBase Lc Lf : ℕ}
    {B : BankSpec qTab} {C : CursorRegs B r} (ctx : CursorCtx B C w L shadowBase Lc Lf)
    {t : Fin qTab} {k xVal : ℕ} (hk : k ≤ B.cap Lc Lf t) (hx_lt : xVal < 2 ^ k)
    {evalD : Data (B.nRegs t)} {pc : ℕ} {finalS : State (B.nRegs t)}
    (hd0 : evalD.Bounded (B.cMax * (k + 1))) (hpc : pc < (B.prog t).length)
    (hruns : Runs (B.cMax * (k + 1)) (B.prog t) ⟨pc, evalD⟩ finalS 0)
    (hhalt : step (B.cMax * (k + 1)) (B.prog t) finalS = .halt (B.subOps t k ⟨xVal, hx_lt⟩))
    (hbound : shadowBase + B.tableWords Lc Lf + 2 ^ (B.cMax * (k + 1)) ≤ L)
    (hfit_scr : Fits w (shadowBase + B.tableWords Lc Lf + 2 ^ (B.cMax * (k + 1))))
    {initMem : ℕ → ℕ} {x : Data r}
    (hx : ctx.inv initMem (cursorTicksLeft B Lc Lf t.val k xVal 1 0 0) x)
    (hx_bdd : x.Bounded w) (hx_env : x.regs ∘ C.env = (B.bank shadowBase w Lc Lf).env)
    (hx_done : x.regs C.rDone = 0) (hx_t : x.regs C.rT = t.val) (hx_k : x.regs C.rK = k)
    (hx_x : x.regs C.rX = xVal) (hx_pk : x.regs C.rPowK = 2 ^ k)
    (hx_sl : x.regs C.rScrLen = 2 ^ (B.cMax * (k + 1)))
    (hx_pc : x.regs ((C.scr ∘ bankEmb B t) (Fin.natAdd (B.nRegs t) 0)) = pc)
    (hx_h0 : x.regs ((C.scr ∘ bankEmb B t) (Fin.natAdd (B.nRegs t) 1)) = 0)
    (hx_regs : ∀ j : Fin (B.nRegs t),
      x.regs ((C.scr ∘ bankEmb B t) (Fin.castAdd 16 j)) = evalD.regs j)
    (hx_scr : ∀ a < 2 ^ (B.cMax * (k + 1)),
      x.mem (shadowBase + B.tableWords Lc Lf + a) = evalD.mem a)
    (hx_above : ∀ a, shadowBase + B.tableWords Lc Lf + 2 ^ (B.cMax * (k + 1)) ≤ a →
      a < shadowBase + B.extraWords Lc Lf → x.mem a = 0)
    (hprev1 : ∀ s : Fin qTab, s.val < t.val → ∀ k' (x' : Fin (2 ^ k')), k' ≤ B.cap Lc Lf s →
      x.mem (shadowBase + B.tableOffset Lc Lf s + prefixIndex k' x'.val) = B.subOps s k' x')
    (hprev2 : ∀ k' (x' : Fin (2 ^ k')), k' < k →
      x.mem (shadowBase + B.tableOffset Lc Lf t + prefixIndex k' x'.val) = B.subOps t k' x')
    (hprev3 : ∀ x' (hx' : x' < xVal),
      x.mem (shadowBase + B.tableOffset Lc Lf t + prefixIndex k x') =
        B.subOps t k ⟨x', hx'.trans hx_lt⟩) :
    ∃ y ticksLeft',
      ExecBounded w L (cursorPhase1SubCode B C t) x y (6 * (B.prog t).length + 31) ∧
      ticksLeft' + 1 ≤ cursorTicksLeft B Lc Lf t.val k xVal 1 0 0 ∧
      ctx.inv initMem ticksLeft' y := by
  have hx_tab : x.regs (C.env ⟨4 * t.val + 0, by omega⟩) = shadowBase + B.tableOffset Lc Lf t :=
    (congrFun hx_env _).trans ((B.bank shadowBase w Lc Lf).env_layout t 0)
  obtain ⟨hstep_ex, _⟩ := relocateDispatchStep_halt_execBounded
    (out := x.regs ((C.scr ∘ bankEmb B t) (Fin.natAdd (B.nRegs t) 2))) ctx.hw1 (ctx.hprog t)
    hbound hfit_scr.le hd0 (List.getElem?_eq_some_iff.mpr ⟨hpc, rfl⟩)
    (by cases hruns with | refl => exact hhalt) x.mem hx_scr
  obtain ⟨y, hy_ex, hy_inv⟩ := cursorPhase1Sub_lift ctx t pc evalD x hx_bdd hx_env hx_pc hx_h0
    hx_regs hstep_ex (cursorPhase1Tail B C t) (mTail := 6)
    (P := fun y => ctx.inv initMem (cursorTicksLeft B Lc Lf t.val k xVal 2 0 0) y)
    fun z3 hz3_bdd hz3_mem _ hz3_halt hz3_out hz3_one _ hz3_pres => by
      have htab_le := B.tableOffset_add_le Lc Lf t
      have hpfx_lt := prefixIndex_lt hk hx_lt
      have hex : shadowBase + B.tableOffset Lc Lf t + prefixIndex k xVal <
          shadowBase + B.extraWords Lc Lf := by
        have := Nat.pow_le_pow_right two_pos hk
        dsimp only [BankSpec.extraWords]
        omega
      obtain ⟨y, hy_tail, hy_cc, hy_ph, hy_mem, hy_pres⟩ := cursorPhase1_haltStore ctx hx_lt hex
        ((hz3_pres _ fun j => (C.env_ne_scr _ j).symm).trans hx_tab)
        ((hz3_pres _ fun j => (C.scalar_ne_scr _ j).symm).trans hx_pk)
        ((hz3_pres _ fun j => (C.scalar_ne_scr _ j).symm).trans hx_x) hz3_out
      have hne_tab (a : ℕ) (ha : a ≠ shadowBase + B.tableOffset Lc Lf t + prefixIndex k xVal) :
          y.mem a = x.mem a := by rw [hy_mem, hz3_mem, Function.update_of_ne ha]
      obtain ⟨hp1', hp2', hp3'⟩ := cursorPrev_of_write_tab B shadowBase Lc Lf hk hx_lt hne_tab
        hprev1 hprev2 hprev3
      refine ⟨y, .branch_pos (hz3_halt.trans hz3_one.symm) hy_tail,
        cursorPhase1Sub_finish ctx hk hx_lt hx hx_done hx_t hx_k hx_x hx_pk hx_sl
          (hy_tail.bounded hz3_bdd) (fun a ha => hne_tab a (by
            dsimp only [BankSpec.extraWords] at ha
            rcases ha with h | h <;> omega))
          (fun reg hs hr => (hy_pres reg (hr _).symm (hs 6).symm (hs 5).symm).trans
            (hz3_pres reg hr))
          (fun j hj => (hy_pres _ (C.scalar_ne_scr j _)
            (C.scalar_inj (Fin.ne_of_val_ne (by omega)))
            (C.scalar_inj (Fin.ne_of_val_ne (by omega)))).trans
            (hz3_pres _ fun k => (C.scalar_ne_scr j k).symm))
          hy_ph hy_cc hp1' hp2' hp3' (Or.inr (Or.inr ⟨rfl, Nat.two_pow_pos _,
            by rw [hy_mem, Function.update_self], fun a ha => absurd ha (Nat.not_lt_zero _),
            fun a ha1 ha2 => (hne_tab a (by
              have := Nat.two_pow_pos (B.cMax * (k + 1))
              omega)).trans (hx_above a ha1 ha2)⟩))⟩
  exact ⟨y, cursorTicksLeft B Lc Lf t.val k xVal 2 0 0, hy_ex.mono (by omega),
    by simpa only [cursorTicksLeft, Nat.not_le_of_gt t.isLt, ↓reduceDIte, ↓reduceIte,
      Nat.one_ne_zero, (by decide : (2 : ℕ) ≠ 0), (by decide : (2 : ℕ) ≠ 1)] using by omega,
    hy_inv⟩

private theorem cursorPhase1_nextDisp {qTab r w L shadowBase Lc Lf : ℕ}
    {B : BankSpec qTab} {C : CursorRegs B r} (ctx : CursorCtx B C w L shadowBase Lc Lf)
    {t : Fin qTab} {k xVal rem' : ℕ} (hk : k ≤ B.cap Lc Lf t) (hx_lt : xVal < 2 ^ k)
    {evalD : Data (B.nRegs t)} {pc : ℕ} {finalS : State (B.nRegs t)}
    (hd0 : evalD.Bounded (B.cMax * (k + 1))) (hpc : pc < (B.prog t).length)
    (hrem : rem' + 1 ≤ 2 ^ (B.cMax * (k + 1)))
    (hruns : Runs (B.cMax * (k + 1)) (B.prog t) ⟨pc, evalD⟩ finalS (rem' + 1))
    (hhalt : step (B.cMax * (k + 1)) (B.prog t) finalS = .halt (B.subOps t k ⟨xVal, hx_lt⟩))
    (hbound : shadowBase + B.tableWords Lc Lf + 2 ^ (B.cMax * (k + 1)) ≤ L)
    (hfit_scr : Fits w (shadowBase + B.tableWords Lc Lf + 2 ^ (B.cMax * (k + 1))))
    {initMem : ℕ → ℕ} {x : Data r}
    (hx : ctx.inv initMem (cursorTicksLeft B Lc Lf t.val k xVal 1 (rem' + 1) 0) x)
    (hx_bdd : x.Bounded w) (hx_env : x.regs ∘ C.env = (B.bank shadowBase w Lc Lf).env)
    (hx_done : x.regs C.rDone = 0) (hx_ph : x.regs C.rPhase = 1) (hx_t : x.regs C.rT = t.val)
    (hx_k : x.regs C.rK = k) (hx_x : x.regs C.rX = xVal) (hx_pk : x.regs C.rPowK = 2 ^ k)
    (hx_sl : x.regs C.rScrLen = 2 ^ (B.cMax * (k + 1))) (cc' : ℕ) (hx_cc : x.regs C.rClearCur = cc')
    (hx_pc : x.regs ((C.scr ∘ bankEmb B t) (Fin.natAdd (B.nRegs t) 0)) = pc)
    (hx_h0 : x.regs ((C.scr ∘ bankEmb B t) (Fin.natAdd (B.nRegs t) 1)) = 0)
    (hx_regs : ∀ j : Fin (B.nRegs t),
      x.regs ((C.scr ∘ bankEmb B t) (Fin.castAdd 16 j)) = evalD.regs j)
    (hx_scr : ∀ a < 2 ^ (B.cMax * (k + 1)),
      x.mem (shadowBase + B.tableWords Lc Lf + a) = evalD.mem a)
    (hx_above : ∀ a, shadowBase + B.tableWords Lc Lf + 2 ^ (B.cMax * (k + 1)) ≤ a →
      a < shadowBase + B.extraWords Lc Lf → x.mem a = 0)
    (hprev1 : ∀ s : Fin qTab, s.val < t.val → ∀ k' (x' : Fin (2 ^ k')), k' ≤ B.cap Lc Lf s →
      x.mem (shadowBase + B.tableOffset Lc Lf s + prefixIndex k' x'.val) = B.subOps s k' x')
    (hprev2 : ∀ k' (x' : Fin (2 ^ k')), k' < k →
      x.mem (shadowBase + B.tableOffset Lc Lf t + prefixIndex k' x'.val) = B.subOps t k' x')
    (hprev3 : ∀ x' (hx' : x' < xVal),
      x.mem (shadowBase + B.tableOffset Lc Lf t + prefixIndex k x') =
        B.subOps t k ⟨x', hx'.trans hx_lt⟩) :
    ∃ y ticksLeft',
      ExecBounded w L (cursorPhase1SubCode B C t) x y (6 * (B.prog t).length + 31) ∧
      ticksLeft' + 1 ≤ cursorTicksLeft B Lc Lf t.val k xVal 1 (rem' + 1) 0 ∧
      ctx.inv initMem ticksLeft' y := by
  have hp : (B.prog t)[pc]? = some (B.prog t)[pc] := List.getElem?_eq_some_iff.mpr ⟨hpc, rfl⟩
  obtain ⟨s', hstep, hrest⟩ := hruns.succ'
  obtain ⟨_, _, hstep_ex, hs'_bdd, hmem_scr, hmem_out⟩ := relocateDispatchStep_next_execBounded
    (out := x.regs ((C.scr ∘ bankEmb B t) (Fin.natAdd (B.nRegs t) 2))) ctx.hw1 (ctx.hprog t)
    hbound hfit_scr.le hd0 hp (fun hrw => B.hnw t ⟨_, List.mem_of_getElem? hp, hrw⟩)
    hstep (pc_lt_of_exec hrest hhalt) x.mem hx_scr
  obtain ⟨y, hy_ex, hy_inv⟩ := cursorPhase1Sub_lift ctx t pc evalD x hx_bdd hx_env hx_pc hx_h0
    hx_regs hstep_ex (cursorPhase1Tail B C t) (mTail := 2)
    (P := fun y => ctx.inv initMem (cursorTicksLeft B Lc Lf t.val k xVal 1 rem' cc') y)
    fun z3 hz3_bdd hy_mem hy_pc hy_h0 _ hy_one hy_regs hy_pres => by
      obtain ⟨hp1', hp2', hp3'⟩ := cursorPrev_of_mem_tab B shadowBase Lc Lf hk hx_lt
        (fun a ha => hy_mem ▸ hmem_out a (Or.inl ha)) hprev1 hprev2 hprev3
      have hy_sc (j : Fin 11) : z3.regs (C.scalar j) = x.regs (C.scalar j) :=
        hy_pres _ fun k => (C.scalar_ne_scr j k).symm
      refine ⟨z3, .branch_neg (fun h => Nat.zero_ne_one (hy_h0.symm.trans (h.trans hy_one)))
          ExecBoundedExact.skip.within,
        cursorPhase1Sub_finish ctx hk hx_lt hx hx_done hx_t hx_k hx_x hx_pk hx_sl hz3_bdd
          (fun a ha => hy_mem ▸ hmem_out a ((cursor_outside_of_scr_outside B shadowBase Lc Lf a
            ha).elim Or.inl fun h => Or.inr (by
              have := (scrSlice_le_extraWords B Lc Lf hk).1
              dsimp only [BankSpec.extraWords] at h ⊢
              omega)))
          (fun reg _ hr => hy_pres reg hr) (fun j _ => hy_sc j) ((hy_sc 5).trans hx_ph)
          ((hy_sc 6).trans hx_cc) hp1' hp2' hp3' (Or.inr (Or.inl ⟨rfl, s'.data, s'.pc, hs'_bdd,
            pc_lt_of_exec hrest hhalt, by omega, hy_pc, hy_h0, hy_regs,
            fun a ha => hy_mem ▸ hmem_scr a ha, fun a ha1 ha2 =>
              (hy_mem ▸ hmem_out a (Or.inr ha1)).trans (hx_above a ha1 ha2),
            finalS, hrest, hhalt⟩))⟩
  exact ⟨y, cursorTicksLeft B Lc Lf t.val k xVal 1 rem' 0, hy_ex.mono (by omega),
    by simpa only [cursorTicksLeft, Nat.not_le_of_gt t.isLt, ↓reduceDIte, ↓reduceIte,
      Nat.one_ne_zero] using by omega,
    by simpa only [cursorTicksLeft, Nat.not_le_of_gt t.isLt, ↓reduceDIte, ↓reduceIte,
      Nat.one_ne_zero] using hy_inv⟩

private theorem cursorPhase1Sub_execBounded {qTab r w L shadowBase Lc Lf : ℕ}
    {B : BankSpec qTab} {C : CursorRegs B r} (ctx : CursorCtx B C w L shadowBase Lc Lf)
    {t : Fin qTab} {k xVal remEval : ℕ} (hk : k ≤ B.cap Lc Lf t) (hx_lt : xVal < 2 ^ k)
    {evalD : Data (B.nRegs t)} {pc : ℕ} {finalS : State (B.nRegs t)}
    (hd0 : evalD.Bounded (B.cMax * (k + 1))) (hpc : pc < (B.prog t).length)
    (hrem : remEval ≤ 2 ^ (B.cMax * (k + 1)))
    (hruns : Runs (B.cMax * (k + 1)) (B.prog t) ⟨pc, evalD⟩ finalS remEval)
    (hhalt : step (B.cMax * (k + 1)) (B.prog t) finalS = .halt (B.subOps t k ⟨xVal, hx_lt⟩))
    {initMem : ℕ → ℕ} {x : Data r}
    (hx : ctx.inv initMem (cursorTicksLeft B Lc Lf t.val k xVal 1 remEval 0) x)
    (hx_ph : x.regs C.rPhase = 1) (hx_t : x.regs C.rT = t.val) (hx_k : x.regs C.rK = k)
    (hx_x : x.regs C.rX = xVal)
    (hx_pc : x.regs ((C.scr ∘ bankEmb B t) (Fin.natAdd (B.nRegs t) 0)) = pc)
    (hx_h0 : x.regs ((C.scr ∘ bankEmb B t) (Fin.natAdd (B.nRegs t) 1)) = 0)
    (hx_regs : ∀ j : Fin (B.nRegs t),
      x.regs ((C.scr ∘ bankEmb B t) (Fin.castAdd 16 j)) = evalD.regs j)
    (hx_scr : ∀ a < 2 ^ (B.cMax * (k + 1)),
      x.mem (shadowBase + B.tableWords Lc Lf + a) = evalD.mem a)
    (hx_above : ∀ a, shadowBase + B.tableWords Lc Lf + 2 ^ (B.cMax * (k + 1)) ≤ a →
      a < shadowBase + B.extraWords Lc Lf → x.mem a = 0) :
    ∃ y ticksLeft',
      ExecBounded w L (cursorPhase1SubCode B C t) x y (6 * (B.prog t).length + 31) ∧
      ticksLeft' + 1 ≤ cursorTicksLeft B Lc Lf t.val k xVal 1 remEval 0 ∧
      ctx.inv initMem ticksLeft' y := by
  obtain ⟨hx_bdd, hx_env, hx_done, hx_pk, hx_sl, ⟨cc', hx_cc⟩, hprev1, hprev2, hprev3⟩ :=
    cursorPhase1Sub_unpack ctx hx_lt hx hx_t hx_k hx_x
  have ⟨hbound, hfit_scr⟩ := ctx.scrBase_bound hk
  rcases remEval with _ | rem'
  · exact cursorPhase1_haltDisp ctx hk hx_lt hd0 hpc hruns hhalt hbound hfit_scr hx hx_bdd hx_env
      hx_done hx_t hx_k hx_x hx_pk hx_sl hx_pc hx_h0 hx_regs hx_scr hx_above hprev1 hprev2 hprev3
  · exact cursorPhase1_nextDisp ctx hk hx_lt hd0 hpc hrem hruns hhalt hbound hfit_scr hx hx_bdd
      hx_env hx_done hx_ph hx_t hx_k hx_x hx_pk hx_sl cc' hx_cc hx_pc hx_h0 hx_regs hx_scr hx_above
      hprev1 hprev2 hprev3

/-- Updating a register outside the cursor state preserves `CursorInv`. -/
theorem cursorInv_set_reg {qTab r : ℕ} (B : BankSpec qTab) (C : CursorRegs B r)
    (rShadowBase rLc rLf rW : Fin r) (L : CursorLayout) (initMem : ℕ → ℕ)
    (ticksLeft : ℕ) {rAux : Fin r} (hr_in : rAux ≠ rShadowBase ∧ rAux ≠ rLc ∧ rAux ≠ rLf ∧
      rAux ≠ rW) (hr_sc : ∀ j : Fin 11, j.val < 8 → C.scalar j ≠ rAux)
    (hr_env : ∀ u, C.env u ≠ rAux)
    (hr_scr : ∀ j : Fin B.buildScr, C.scr j ≠ rAux) {v : ℕ} (hv : Fits L.wordWidth v)
    {x : Data r} (hx : CursorInv B C rShadowBase rLc rLf rW L initMem ticksLeft x) :
    CursorInv B C rShadowBase rLc rLf rW L initMem ticksLeft (x.set rAux v) := by
  have hr : ∀ reg, reg ≠ rAux → (x.set rAux v).regs reg = x.regs reg := fun _ h => by
    rw [Data.set_regs, Function.update_of_ne h]
  rcases hr_in with ⟨hr_sb, hr_lc, hr_lf, hr_w⟩
  rcases hx with ⟨hb, hsb, hlc, hlf, hw, henv, hout, hdone | ⟨h0, t, k, xv, ph, rem, cc,
    ht, hk, hxv, hpk, hsl, hph, hcc, hkcap, hxlt, htl, hp1, hp2, hp3, hbody⟩⟩
  · exact ⟨hb.set hv, (hr _ hr_sb.symm).trans hsb, (hr _ hr_lc.symm).trans hlc,
      (hr _ hr_lf.symm).trans hlf, (hr _ hr_w.symm).trans hw,
      funext fun u => (hr _ (hr_env u)).trans (congrFun henv u), hout,
      Or.inl ⟨(hr _ (hr_sc 7 (by decide))).trans hdone.1, hdone.2⟩⟩
  · refine ⟨hb.set hv, (hr _ hr_sb.symm).trans hsb, (hr _ hr_lc.symm).trans hlc,
      (hr _ hr_lf.symm).trans hlf, (hr _ hr_w.symm).trans hw,
      funext fun u => (hr _ (hr_env u)).trans (congrFun henv u), hout,
      Or.inr ⟨(hr _ (hr_sc 7 (by decide))).trans h0, t, k, xv, ph, rem, cc,
        (hr _ (hr_sc 0 (by decide))).trans ht, (hr _ (hr_sc 1 (by decide))).trans hk,
        (hr _ (hr_sc 2 (by decide))).trans hxv, (hr _ (hr_sc 3 (by decide))).trans hpk,
        (hr _ (hr_sc 4 (by decide))).trans hsl, (hr _ (hr_sc 5 (by decide))).trans hph,
        (hr _ (hr_sc 6 (by decide))).trans hcc, hkcap, hxlt, htl, hp1, hp2, hp3, ?_⟩⟩
    rcases hbody with h | ⟨hph1, evalD, pc, hbd, hpc, hrem, hreg0, hreg1, hregs, hscr, hab, finS,
        hrun, hhalt⟩ | h
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨hph1, evalD, pc, hbd, hpc, hrem, by
          dsimp only [Function.comp_apply]
          exact (hr _ (hr_scr _)).trans hreg0,
        by
          dsimp only [Function.comp_apply]
          exact (hr _ (hr_scr _)).trans hreg1,
        fun j => by
          dsimp only [Function.comp_apply]
          exact (hr _ (hr_scr _)).trans (hregs j),
        hscr, hab, finS, hrun, hhalt⟩)
    · exact Or.inr (Or.inr h)

/-- Updating `C.rTmp0` preserves `CursorInv`. -/
theorem cursorInv_set_tmp0 {qTab r : ℕ} (B : BankSpec qTab) (C : CursorRegs B r)
    (rShadowBase rLc rLf rW : Fin r) (L : CursorLayout) (initMem : ℕ → ℕ)
    (ticksLeft v : ℕ) {x : Data r} (hdis : C.DisjointInputs rShadowBase rLc rLf rW)
    (hv : Fits L.wordWidth v)
    (hx : CursorInv B C rShadowBase rLc rLf rW L initMem ticksLeft x) :
    CursorInv B C rShadowBase rLc rLf rW L initMem ticksLeft (x.set C.rTmp0 v) :=
  cursorInv_set_reg B C rShadowBase rLc rLf rW L initMem ticksLeft (C.scalar_disjoint hdis 8)
    (fun j hj => C.scalar_inj (Fin.ne_of_val_ne (by omega)))
    (fun u => (C.scalar_ne_env 8 u).symm) (fun j => (C.scalar_ne_scr 8 j).symm) hv hx

/-- Bounded execution and `CursorInv` step for `cursorPhase1Aux`. -/
theorem cursorPhase1Aux_execBounded {qTab r w L shadowBase Lc Lf : ℕ}
    {B : BankSpec qTab} {C : CursorRegs B r} (ctx : CursorCtx B C w L shadowBase Lc Lf)
    {t : Fin qTab} {k xVal remEval : ℕ} (hk : k ≤ B.cap Lc Lf t) (hx_lt : xVal < 2 ^ k)
    {initMem : ℕ → ℕ} :
    ∀ (m : ℕ) (hm : m ≤ qTab) (_ : t.val < m) {x : Data r},
      ctx.inv initMem (cursorTicksLeft B Lc Lf t.val k xVal 1 remEval 0) x →
      x.regs C.rPhase = 1 → x.regs C.rT = t.val → x.regs C.rK = k →
      x.regs C.rX = xVal → remEval ≤ 2 ^ (B.cMax * (k + 1)) →
      ∀ {evalD : Data (B.nRegs t)} {pc : ℕ} {finalS : State (B.nRegs t)},
      evalD.Bounded (B.cMax * (k + 1)) → pc < (B.prog t).length →
      x.regs ((C.scr ∘ bankEmb B t) (Fin.natAdd (B.nRegs t) 0)) = pc →
      x.regs ((C.scr ∘ bankEmb B t) (Fin.natAdd (B.nRegs t) 1)) = 0 →
      (∀ j : Fin (B.nRegs t), x.regs ((C.scr ∘ bankEmb B t) (Fin.castAdd 16 j)) = evalD.regs j) →
      (∀ a < 2 ^ (B.cMax * (k + 1)), x.mem (shadowBase + B.tableWords Lc Lf + a) = evalD.mem a) →
      (∀ a, shadowBase + B.tableWords Lc Lf + 2 ^ (B.cMax * (k + 1)) ≤ a →
        a < shadowBase + B.extraWords Lc Lf → x.mem a = 0) →
      Runs (B.cMax * (k + 1)) (B.prog t) ⟨pc, evalD⟩ finalS remEval →
      step (B.cMax * (k + 1)) (B.prog t) finalS = .halt (B.subOps t k ⟨xVal, hx_lt⟩) →
      ∃ y ticksLeft',
        ExecBounded w L (cursorPhase1Aux B C m hm) x y (6 * (B.prog t).length + 3 * m + 31) ∧
        ticksLeft' + 1 ≤ cursorTicksLeft B Lc Lf t.val k xVal 1 remEval 0 ∧
        ctx.inv initMem ticksLeft' y
  | 0, _, hlt, _ => fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => absurd hlt (Nat.not_lt_zero _)
  | m + 1, hm, hlt, x => fun hx hph1 ht_eq hk_eq hx_eq hrem_le {evalD pc finalS}
      hbd hpc hreg0 hreg1 hregs hscr hab hruns hhalt => by
    have hm_fit : Fits w m := (by omega : m < qTab).trans ctx.hq
    let x' := x.set C.rTmp0 m
    have hc : ExecBounded (B := .standard) w L (.op (.const C.rTmp0 m)) x x' 1 := .const hm_fit
    have hx' := cursorInv_set_tmp0 B C ctx.rShadowBase ctx.rLc ctx.rLf ctx.rW
      ⟨shadowBase, w, Lc, Lf⟩ initMem _ m ctx.hdis hm_fit hx
    have hx'_s : ∀ j : Fin 11, j.val ≠ 8 → x'.regs (C.scalar j) = x.regs (C.scalar j) :=
      fun j hj => by
        dsimp only [x', CursorRegs.rTmp0]
        rw [Data.set_regs, Function.update_of_ne (C.scalar_inj (Fin.ne_of_val_ne hj))]
    have hd_scr (j) : x'.regs ((C.scr ∘ bankEmb B t) j) = x.regs ((C.scr ∘ bankEmb B t) j) := by
      dsimp only [x', CursorRegs.rTmp0, Function.comp_apply]
      rw [Data.set_regs, Function.update_of_ne (C.scalar_ne_scr _ _).symm]
    by_cases hmeq : m = t.val
    · have hcond : (Cond.eq C.rT C.rTmp0).Holds x' := by
        dsimp only [Cond.Holds, CursorRegs.rT]
        rw [(hx'_s 0 (by decide)).trans ht_eq, Data.set_regs, Function.update_self, hmeq]
      have ht_fin : (⟨m, hm⟩ : Fin qTab) = t := Fin.ext hmeq
      obtain ⟨y, ticksLeft', hy_ex, hdec, hy_inv⟩ := cursorPhase1Sub_execBounded ctx hk hx_lt hbd
        hpc hrem_le hruns hhalt hx' ((hx'_s 5 (by decide)).trans hph1)
        ((hx'_s 0 (by decide)).trans ht_eq) ((hx'_s 1 (by decide)).trans hk_eq)
        ((hx'_s 2 (by decide)).trans hx_eq) (hd_scr _ ▸ hreg0) (hd_scr _ ▸ hreg1)
        (fun j => hd_scr _ ▸ hregs j) hscr hab
      have hsub : cursorPhase1SubCode B C t = cursorPhase1SubCode B C ⟨m, hm⟩ := by rw [ht_fin]
      exact ⟨y, ticksLeft', (hc.seq (.branch_pos hcond (hsub ▸ hy_ex))).mono (by omega), hdec,
        hy_inv⟩
    · obtain ⟨y, ticksLeft', hy_ex, hdec, hy_inv⟩ := cursorPhase1Aux_execBounded ctx hk hx_lt m
        (by omega) (by omega) hx' ((hx'_s 5 (by decide)).trans hph1)
        ((hx'_s 0 (by decide)).trans ht_eq) ((hx'_s 1 (by decide)).trans hk_eq)
        ((hx'_s 2 (by decide)).trans hx_eq) hrem_le hbd hpc
        (hd_scr _ ▸ hreg0) (hd_scr _ ▸ hreg1) (fun j => hd_scr _ ▸ hregs j)
        hscr hab hruns hhalt
      have hcond : ¬(Cond.eq C.rT C.rTmp0).Holds x' := by
        dsimp only [Cond.Holds, CursorRegs.rT]
        rw [(hx'_s 0 (by decide)).trans ht_eq, Data.set_regs, Function.update_self]
        exact Ne.symm hmeq
      exact ⟨y, ticksLeft', (hc.seq (.branch_neg hcond hy_ex)).mono (by omega), hdec, hy_inv⟩

/-! ## Inline Non-Vacuous Sanity Checks -/

private def dcpProg : Program .standard 1 :=
  [.op (.const 0 3), .halt 0]

private def dcpBank : BankSpec 1 where
  cMax := 2
  hc2 := by decide
  rSplit := 1
  w₀ := 2
  hr1 := by decide
  hrw := by decide
  isCompat := ![true]
  slack := ![0]
  hsl := by decide
  subOps := fun _ _ _ => 3
  nRegs := fun _ => 1
  prog := fun _ => dcpProg
  hnw := fun _ ⟨_, hi, hrw⟩ => by
    rcases List.mem_cons.mp hi with rfl | hi'
    · exact hrw
    · rcases List.mem_singleton.mp hi' with rfl
      exact hrw
  hrun := fun _ k _ => by
    have h4 : 4 ≤ 2 ^ (2 * (k + 1)) :=
      (by decide : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right two_pos (by omega))
    have hf3 : Fits (2 * (k + 1)) 3 := lt_of_lt_of_le (by decide) h4
    refine ⟨2, by omega, Executes.of_run (fuel := 2) ?_⟩
    simp only [run, step, State.init, dcpProg, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Op.eval, Data.put, hf3, ↓reduceIte, Data.set_regs,
      Function.update_self]
    rfl

private def dcpRegs : CursorRegs dcpBank 37 where
  emb := Fin.castLEEmb (by decide)

private def dcpCtx : CursorCtx dcpBank dcpRegs 8 30 10 0 0 where
  rShadowBase := ⟨33, by decide⟩
  rLc := ⟨34, by decide⟩
  rLf := ⟨35, by decide⟩
  rW := ⟨36, by decide⟩
  hw0 := by decide
  hle := by decide
  hfit := by decide
  hcap := fun s => by
    fin_cases s
    decide
  hprog := fun s => by
    fin_cases s
    decide
  hdis := fun i => by
    have hi : i.val < 33 := i.isLt
    exact ⟨Fin.ne_of_val_ne (show i.val ≠ 33 by omega), Fin.ne_of_val_ne (show i.val ≠ 34 by omega),
      Fin.ne_of_val_ne (show i.val ≠ 35 by omega), Fin.ne_of_val_ne (show i.val ≠ 36 by omega)⟩

private def dcpState (phase pc r0 m12 : ℕ) : Data 37 where
  regs r :=
    if r = dcpRegs.rPhase then phase
    else if r = (dcpRegs.scr ∘ bankEmb dcpBank ⟨0, by decide⟩) (Fin.natAdd 1 0) then pc
    else if r = (dcpRegs.scr ∘ bankEmb dcpBank ⟨0, by decide⟩) (Fin.castAdd 16 ⟨0, by decide⟩)
      then r0
    else if r = dcpRegs.env 0 then 10
    else if r = dcpRegs.env 1 then 2
    else if r = dcpRegs.env 2 then 2
    else if r = dcpRegs.env 3 then 8
    else if r = dcpRegs.env 4 then 12
    else if r = ⟨33, by decide⟩ then 10
    else if r = ⟨36, by decide⟩ then 8
    else if r = dcpRegs.rPowK then 1
    else if r = dcpRegs.rScrLen then 4
    else 0
  mem a := if a = 12 then m12 else if a = 25 then 7 else 0

private example :
    let initM : ℕ → ℕ := fun a => if a = 25 then 7 else 0
    ∃ z₁ tl₁, ExecBounded 8 30 (cursorPhase0Code dcpBank dcpRegs) (dcpState 0 0 0 0) z₁
        (dcpBank.buildScr + 12) ∧ tl₁ + 1 ≤ 10 ∧ z₁.mem 25 = 7 ∧ dcpCtx.inv initM tl₁ z₁ := by
  intro initM
  have hb : (dcpState 0 0 0 0).Bounded 8 :=
    ⟨fun i => by fin_cases i <;> decide, fun a => by
      dsimp only [dcpState]
      split_ifs <;> decide⟩
  have hzero : ∀ a, 10 + dcpBank.tableWords 0 0 ≤ a → a < 10 + dcpBank.extraWords 0 0 →
      (dcpState 0 0 0 0).mem a = 0 := fun a _ ha => by
    have : dcpBank.extraWords 0 0 = 6 := by decide
    dsimp only [dcpState]
    split_ifs <;> omega
  have hinv := cursorInv_active_mk (initMem := initM) (t := 0) (k := 0) (xVal := 0) (phase := 0)
    (remEval := 0) (clearCur := 0) dcpCtx hb rfl rfl rfl rfl
    (funext fun u => by fin_cases u <;> rfl)
    (fun a ha => by
      have : a < 10 ∨ 16 ≤ a := ha
      dsimp only [dcpState, initM]
      split_ifs <;> omega)
    (fun _ _ _ => rfl) rfl rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide)
    (fun _ h => absurd h (Nat.not_lt_zero _)) (fun _ _ h => absurd h (Nat.not_lt_zero _))
    (fun _ h => absurd h (Nat.not_lt_zero _)) (Or.inl ⟨rfl, hzero⟩)
  obtain ⟨z₁, tl₁, hz₁, htl₁, hi₁⟩ := cursorPhase0Code_execBounded dcpCtx (t := 0) (k := 0)
    (xVal := 0) (by decide) (by decide) hinv rfl rfl rfl rfl hzero
  have ⟨_, _, _, _, _, _, hout, _⟩ := hi₁
  exact ⟨z₁, tl₁, hz₁, htl₁, hout 25 (Or.inr (by decide)), hi₁⟩

private example :
    let initM : ℕ → ℕ := fun a => if a = 25 then 7 else 0
    (∃ z₂ tl₂, ExecBounded 8 30 (cursorPhase1Aux dcpBank dcpRegs 1 le_rfl) (dcpState 1 0 0 2) z₂
        46 ∧ tl₂ + 1 ≤ 6 ∧ z₂.mem 25 = 7 ∧ dcpCtx.inv initM tl₂ z₂) ∧
    (∃ z₃ tl₃, ExecBounded 8 30 (cursorPhase1Aux dcpBank dcpRegs 1 le_rfl) (dcpState 1 1 3 2) z₃
        46 ∧ tl₃ + 1 ≤ 5 ∧ z₃.mem 11 = 3 ∧ z₃.mem 25 = 7 ∧ z₃.mem ≠ (dcpState 1 1 3 2).mem) := by
  intro initM
  let d0 : Data 1 := Data.init [0, 0]
  let d1 : Data 1 := d0.set 0 3
  have hd0 : d0.Bounded 2 := Data.Bounded.init ⟨by decide, fun v hv => by
    rcases List.mem_cons.mp hv with rfl | hv'
    · decide
    · exact List.mem_singleton.mp hv' ▸ by decide⟩
  have hstep : Next 2 dcpProg ⟨0, d0⟩ ⟨1, d1⟩ := by
    simp only [Next, step, dcpProg, List.getElem?_cons_zero, Op.eval, Data.put,
      show Fits 2 3 by decide, ↓reduceIte, d1]
  have hm0 : ∀ a < 4, (dcpState 1 0 0 2).mem (12 + a) = d0.mem a := fun a ha => by
    rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3) with rfl | rfl | rfl | rfl <;> rfl
  have hrun (pc r0 rem : ℕ) (ev : Data 1) (hev : ev.Bounded 2) (hpc : pc < 2) (hrem : rem ≤ 4)
      (hrr0 : (dcpState 1 pc r0 2).regs ((dcpRegs.scr ∘ bankEmb dcpBank 0)
        (Fin.castAdd 16 (0 : Fin 1))) = ev.regs 0) (hem : ev.mem = d0.mem)
      (hr : Runs 2 dcpProg ⟨pc, ev⟩ ⟨1, d1⟩ rem) (hrpc : (dcpState 1 pc r0 2).regs
        ((dcpRegs.scr ∘ bankEmb dcpBank 0) (Fin.natAdd 1 0)) = pc) (hr08 : r0 < 256) :
      ∃ z tl, ExecBounded 8 30 (cursorPhase1Aux dcpBank dcpRegs 1 le_rfl)
          (dcpState 1 pc r0 2) z 46 ∧
        tl + 1 ≤ cursorTicksLeft dcpBank 0 0 0 0 0 1 rem 0 ∧ dcpCtx.inv initM tl z := by
    have hif {p : Prop} [Decidable p] {a b : ℕ} (hb : b < 2 ^ 8) (ha : a < 2 ^ 8 := by decide) :
        (if p then a else b) < 2 ^ 8 := by split_ifs <;> assumption
    have hb : (dcpState 1 pc r0 2).Bounded 8 :=
      ⟨fun _ => hif (hif (hif (hif (hif (hif (hif (hif (hif (hif (hif (hif
        (by decide)))))))))) hr08) (by omega)), fun _ => hif (hif (by decide))⟩
    have hinv := cursorInv_active_mk (initMem := initM) (t := 0) (k := 0) (xVal := 0) (phase := 1)
      (remEval := rem) (clearCur := 0) dcpCtx hb rfl rfl rfl rfl
      (funext fun u => by fin_cases u <;> rfl)
      (fun a (ha : a < 10 ∨ 16 ≤ a) => by
        dsimp only [dcpState, initM]
        split_ifs <;> omega)
      (fun _ _ _ => rfl) rfl rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide)
      (fun _ _ => by omega) (fun _ _ _ => by omega) (fun _ _ => by omega)
      (Or.inr (Or.inl ⟨rfl, ev, pc, hev, hpc, hrem, hrpc, rfl, Fin.forall_fin_one.mpr hrr0,
        hem ▸ hm0, fun _ (h1 : 16 ≤ _) (h2 : _ < 16) => by omega, ⟨1, d1⟩, hr, rfl⟩))
    exact (cursorPhase1Aux_execBounded dcpCtx (t := 0) (k := 0) (xVal := 0) (by decide) (by decide)
      1 le_rfl (by decide) hinv rfl rfl rfl rfl hrem hev hpc hrpc rfl (Fin.forall_fin_one.mpr hrr0)
      (hem ▸ hm0) (fun _ (h1 : 16 ≤ _) (h2 : _ < 16) => by omega) hr rfl).imp
        fun _ ⟨tl, hz, htl, hi⟩ => ⟨tl, hz.mono (by decide), htl, hi⟩
  obtain ⟨z₂, tl₂, hz₂, htl₂, hi₂⟩ :=
    hrun 0 0 1 d0 hd0 (by decide) (by decide) rfl rfl (.single hstep) rfl (by decide)
  obtain ⟨z₃, tl₃, hz₃, htl₃, hi₃⟩ :=
    hrun 1 3 0 d1 (hd0.set (by decide)) (by decide) (by decide) rfl rfl (.refl _) rfl (by decide)
  have ⟨_, _, _, _, _, _, hout₂, _⟩ := hi₂
  have ⟨_, _, _, _, _, _, hout₃, hd₃⟩ := hi₃
  have h11 : z₃.mem 11 = 3 := by
    rcases hd₃ with ⟨_, _, hrep, _⟩ | ⟨_, t, k, xv, _, r', _, _, _, _, _, _, _, _, hk, hx, hte,
        _, _, _, hbd⟩
    · exact (StorageBackend.wordAligned_read _ _ _).symm.trans (hrep 0 0 0 (by decide))
    · have h0 := Nat.le_zero.mp ((by decide : dcpBank.cap 0 0 0 = 0) ▸ Fin.eq_zero t ▸ hk)
      obtain ⟨rfl, rfl, rfl⟩ : _ ∧ _ ∧ _ := ⟨Fin.eq_zero t, h0, Nat.lt_one_iff.mp (h0 ▸ hx)⟩
      have : cursorTicksLeft dcpBank 0 0 0 0 0 1 0 0 = 5 := by decide
      have hlt (n : ℕ) : 5 ≤ n → n ≤ tl₃ → z₃.mem 11 = 3 := fun _ _ => by omega
      rcases hbd with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _, hm11, _⟩
      · exact hlt 10 (by decide) (hte ▸ (Nat.le_add_right 10 _).trans (Nat.le_add_right _ _))
      · exact hlt (r' + 5) (by omega) (hte ▸ (Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
      · exact hm11
  exact ⟨⟨z₂, tl₂, hz₂, htl₂, hout₂ 25 (Or.inr (by decide)), hi₂⟩, ⟨z₃, tl₃, hz₃, htl₃, h11,
    hout₃ 25 (Or.inr (by decide)),
    fun h => absurd (h11.symm.trans (congrFun h 11)) (show (3 : ℕ) ≠ 0 by decide)⟩⟩

end Cslib.DataStructure.WordRAM.FourRussians
