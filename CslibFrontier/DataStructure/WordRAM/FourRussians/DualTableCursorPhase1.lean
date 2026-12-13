/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.WordRAM.FourRussians.DualTableCursorPhase
import CslibFrontier.Computability.WordRAM.BoundedExecRename
import CslibFrontier.Tactic.FinIndex
import CslibFrontier.Tactic.UpdateSimp

/-!
# Phase 1 Stepping for `DualTableCursor` (`DualTableCursorPhase1`)

Implements the phase-1 relocated evaluation and halting writeback proofs on top of
`CslibFrontier.DataStructure.WordRAM.FourRussians.DualTableCursorPhase`, supporting follow-up
tick assembly under `#12928`.

## Main results

* `cursorPhase1Aux_execBounded`: one phase-1 evaluation tick preserves `CursorInv` and strictly
  decreases `ticksLeft` within `6 * (B.prog t).length + 3 * m + 31` instructions.
-/

public section

namespace Cslib.DataStructure.WordRAM.FourRussians

open Cslib.WordRAM
open Cslib.WordRAM.FourRussians

/-! ## §5b. Phase 1 Execution Proofs -/

private theorem cursorPhase1_scrBase_bound {qTab r w L shadowBase Lc Lf : ℕ} {B : BankSpec qTab}
    {C : CursorRegs B r} (ctx : CursorCtx B C w L shadowBase Lc Lf)
    {t : Fin qTab} {k : ℕ} (hk : k ≤ B.cap Lc Lf t) :
    shadowBase + B.tableWords Lc Lf + 2 ^ (B.cMax * (k + 1)) ≤ L ∧
      Fits w (shadowBase + B.tableWords Lc Lf + 2 ^ (B.cMax * (k + 1))) := by
  have h1 := (B.scrSlice_le_extraWords Lc Lf hk).2
  have h2 := ctx.hle
  have h3 := ctx.hfit
  dsimp only [BankSpec.extraWords] at h1 h2 h3
  exact ⟨by omega, by fits⟩

private theorem cursorPrev_of_write_tab {qTab : ℕ} (B : BankSpec qTab) (shadowBase Lc Lf : ℕ)
    {t : Fin qTab} {k xVal : ℕ} (hx_lt : xVal < 2 ^ k)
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
    have h2 := B.tableOffset_add_le_of_lt Lc Lf hs
    exact (hm _ (by omega)).trans (hprev1 s hs k' x' hk')
  · have := x'.isLt
    have : 2 ^ (k' + 1) ≤ 2 ^ k := Nat.pow_le_pow_right two_pos hk'
    rw [Nat.pow_succ'] at this
    dsimp only [prefixIndex] at *
    exact (hm _ (by omega)).trans (hprev2 k' x' hk')
  · dsimp only [prefixIndex] at hm ⊢
    exact (hm _ (by omega)).trans (hprev3 x' hx')

private theorem cursorPhase1_lift_inj {qTab r : ℕ} (B : BankSpec qTab) (C : CursorRegs B r)
    (t : Fin qTab) :
    Function.Injective ((C.scr ∘ bankEmb B t) ∘ Fin.castAdd 11) :=
  C.scr_inj.comp ((bankEmb_injective B t).comp fun _ _ h =>
    Fin.ext (congrArg (Fin.val : Fin (B.nRegs t + 16) → ℕ) h))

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
  intro emb z
  have hinj : Function.Injective emb := C.scr_inj.comp (bankEmb_injective B t)
  have hpres {a : Fin (B.nRegs t + 16)} (ha : a.val < B.nRegs t + 3) :
      z.regs (emb a) = x.regs (emb a) := by
    have hne (k : Fin 16) (hk : 3 ≤ k.val) : emb a ≠ emb (Fin.natAdd (B.nRegs t) k) :=
      hinj.ne (Fin.ne_of_val_ne (by
        simp only [Fin.val_natAdd]
        omega))
    have := hne 4 (by decide)
    have := hne 3 (by decide)
    update_simp [z]
  refine Data.ext (funext fun u => ?_) rfl
  refine Fin.addCases (m := B.nRegs t + 3) (n := 2) (fun i => ?_) (fun j => ?_) u
  · simp only [Data.comap_regs, Function.comp_apply, embedData_regs_castAdd]
    rw [show emb (Fin.castAdd 11 (Fin.castAdd 2 i)) = emb (Fin.castAdd 13 i) from rfl,
      hpres i.isLt]
    refine Fin.addCases (m := B.nRegs t) (n := 3) (fun d => ?_) (fun c => ?_) i
    · simp only [embedData_regs_castAdd]
      exact hregs d
    · simp only [embedData_regs_natAdd]
      fin_cases c <;> first | exact hpc | exact hhalt | rfl
  · simp only [Data.comap_regs, Function.comp_apply, embedData_regs_natAdd, z, Data.set_regs]
    fin_cases j <;> dsimp only
    · rw [show emb (Fin.castAdd 11 (Fin.natAdd (B.nRegs t + 3) (⟨0, by decide⟩ : Fin 2))) =
          emb (Fin.natAdd (B.nRegs t) 3) from rfl]
      have := hinj.ne (by fin_index : Fin.natAdd (B.nRegs t) 3 ≠ Fin.natAdd (B.nRegs t) 4)
      update_simp
    · rw [show emb (Fin.castAdd 11 (Fin.natAdd (B.nRegs t + 3) (⟨1, by decide⟩ : Fin 2))) =
          emb (Fin.natAdd (B.nRegs t) 4) from congrArg emb (Fin.ext (by fin_index))]
      update_simp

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

private theorem cursorPhase1Sub_lift {qTab r w L shadowBase Lc Lf : ℕ}
    {B : BankSpec qTab} {C : CursorRegs B r} (ctx : CursorCtx B C w L shadowBase Lc Lf)
    (t : Fin qTab) (pc : ℕ) (evalD : Data (B.nRegs t)) (x : Data r)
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
          (embedData ![pc', haltFlag, outVal] outD') with mem := outMem }) m) :
    let emb := C.scr ∘ bankEmb B t
    ∃ z3, (∀ {y : Data r} {mTail : ℕ}, ExecBounded w L (cursorPhase1Tail B C t) z3 y mTail →
        ExecBounded w L (cursorPhase1SubCode B C t) x y (m + 3 + mTail)) ∧
      z3.mem = outMem ∧
      z3.regs (emb (Fin.natAdd (B.nRegs t) 0)) = pc' ∧
      z3.regs (emb (Fin.natAdd (B.nRegs t) 1)) = haltFlag ∧
      z3.regs (emb (Fin.natAdd (B.nRegs t) 2)) = outVal ∧
      z3.regs (emb (Fin.natAdd (B.nRegs t) 5)) = 1 ∧
      (∀ j : Fin (B.nRegs t), z3.regs (emb (Fin.castAdd 16 j)) = outD'.regs j) ∧
      ∀ reg, (∀ j : Fin B.buildScr, C.scr j ≠ reg) → z3.regs reg = x.regs reg := by
  intro emb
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
  let z3 := (outFull.extend lift x₁).set (emb (Fin.natAdd (B.nRegs t) 5)) 1
  have hf1 : Fits w 1 := fits_one (Nat.one_le_iff_ne_zero.mp ctx.hw1)
  have hz3_cast (u : Fin (B.nRegs t + 5)) (v : Fin (B.nRegs t + 16)) (h : u.val = v.val) :
      z3.regs (emb v) = outFull.regs u := by
    have hne : lift u ≠ emb (Fin.natAdd (B.nRegs t) 5) := fun h => by
      have := bankEmb_injective B t (C.scr_inj h)
      fin_index
    rw [show emb v = lift u from congrArg emb (Fin.ext h.symm)]
    dsimp only [z3]
    rw [Data.set_regs, Function.update_of_ne hne]
    exact congrArg (fun d => d.regs u) (Data.comap_extend (cursorPhase1_lift_inj B C t) outFull x₁)
  have hc (c : Fin 3) :
      z3.regs (emb (Fin.natAdd (B.nRegs t) (Fin.castAdd 13 c))) = ![pc', haltFlag, outVal] c :=
    (hz3_cast (Fin.castAdd 2 (Fin.natAdd (B.nRegs t) c))
      (Fin.natAdd (B.nRegs t) (Fin.castAdd 13 c)) rfl).trans
      ((embedData_regs_castAdd _ _ _).trans (embedData_regs_natAdd _ _ c))
  refine ⟨z3, fun {y mTail} hy_tail => ?_, Data.extend_mem lift outFull x₁,
    hc 0, hc 1, hc 2, by update_simp [z3],
    fun j => (hz3_cast (Fin.castAdd 2 (Fin.castAdd 3 j)) (Fin.castAdd 16 j) rfl).trans
      ((embedData_regs_castAdd _ _ _).trans (embedData_regs_castAdd _ _ j)),
    fun reg hr => ?_⟩
  · exact ((cursor_end_reg hx_env ▸ ExecBounded.copy).seq <| (ExecBounded.const (B := .standard)
      (fits_zero w)).seq <| hz2_ex.seq <| (ExecBounded.const (B := .standard) hf1).seq
      hy_tail).mono (by omega)
  · have hne_lift : ∀ u, lift u ≠ reg := fun u => hr _
    have hne_s (k : Fin 16) : reg ≠ emb (Fin.natAdd (B.nRegs t) k) := (hr _).symm
    dsimp only [z3, x₁]
    rw [Data.set_regs, Function.update_of_ne (hne_s 5),
      Data.extend_regs_of_forall_ne outFull _ reg hne_lift]
    have h4 := hne_s 4
    have h3 := hne_s 3
    simp only [Data.set_regs]
    update_simp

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
  have hx_ne : C.rX ≠ rA := C.scalar_ne_scr 2 _
  have hro : rO ≠ rA := fun h => by
    have := bankEmb_injective B t (C.scr_inj h)
    fin_index
  have hcc : C.rClearCur ≠ C.rPhase := C.scalar_inj (by decide : (6 : Fin 11) ≠ 5)
  have hw2 : 2 < w :=
    (B.hc2.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))).trans_lt (ctx.hcap t)
  have hf2 : Fits w 2 := (by decide : 2 < 2 ^ 2).trans (Nat.pow_lt_pow_right one_lt_two hw2)
  have hfit_mem : Fits w (shadowBase + B.tableOffset Lc Lf t + prefixIndex k xVal) := by
    fits [ctx.hfit]
  have hbin {d a b : Fin r} {s : Data r} {v : ℕ} (he : BinOp.add.eval (s.regs a) (s.regs b) = v)
      (hf : Fits w v) : ExecBounded (B := .standard) w L (.op (.bin .add d a b)) s (s.set d v) 1 :=
    he ▸ ExecBounded.bin (he ▸ hf)
  refine ⟨_, (hbin (v := shadowBase + B.tableOffset Lc Lf t + 2 ^ k)
      (by rw [BinOp.eval, hz3_tab, hz3_pk]) (by
        dsimp only [prefixIndex] at hfit_mem
        fits)).seq <|
      (hbin (v := shadowBase + B.tableOffset Lc Lf t + prefixIndex k xVal)
        (by
          update_simp [BinOp.eval]
          rw [hz3_x, prefixIndex, Nat.add_assoc]) hfit_mem).seq <|
      (ExecBounded.store (by
        update_simp
        exact hex.trans_le ctx.hle)).seq <|
      (ExecBounded.const (fits_zero w)).seq (.const hf2),
    by update_simp, by update_simp, by
      simp only [Data.set_mem, Data.write_mem]
      update_simp
      rw [hz3_out],
    fun reg ha hcc' hph => by update_simp⟩

private theorem cursorPhase1_haltDisp {qTab r w L shadowBase Lc Lf : ℕ}
    {B : BankSpec qTab} {C : CursorRegs B r} (ctx : CursorCtx B C w L shadowBase Lc Lf)
    (t : Fin qTab) (k xVal : ℕ) (hk : k ≤ B.cap Lc Lf t) (hx_lt : xVal < 2 ^ k)
    {evalD : Data (B.nRegs t)} {pc : ℕ} {finalS : State (B.nRegs t)}
    (hd0 : evalD.Bounded (B.cMax * (k + 1)))
    (hruns : Runs (B.cMax * (k + 1)) (B.prog t) ⟨pc, evalD⟩ finalS 0)
    (hhalt : step (B.cMax * (k + 1)) (B.prog t) finalS = .halt (B.subOps t k ⟨xVal, hx_lt⟩))
    {x : Data r} (hx_env : x.regs ∘ C.env = (B.bank shadowBase w Lc Lf).env)
    (hx_pk : x.regs C.rPowK = 2 ^ k) (hx_x : x.regs C.rX = xVal)
    (hx_pc : x.regs ((C.scr ∘ bankEmb B t) (Fin.natAdd (B.nRegs t) 0)) = pc)
    (hx_h0 : x.regs ((C.scr ∘ bankEmb B t) (Fin.natAdd (B.nRegs t) 1)) = 0)
    (hx_regs : ∀ j : Fin (B.nRegs t),
      x.regs ((C.scr ∘ bankEmb B t) (Fin.castAdd 16 j)) = evalD.regs j) :
    ∃ y, ExecBounded w L (cursorPhase1SubCode B C t) x y (6 * (B.prog t).length + 31) ∧
      y.regs C.rClearCur = 0 ∧ y.regs C.rPhase = 2 ∧
      y.mem = Function.update x.mem (shadowBase + B.tableOffset Lc Lf t + prefixIndex k xVal)
        (B.subOps t k ⟨xVal, hx_lt⟩) ∧
      (∀ reg, (∀ j : Fin 11, C.scalar j ≠ reg) → (∀ j : Fin B.buildScr, C.scr j ≠ reg) →
        y.regs reg = x.regs reg) ∧
      (∀ (j : Fin 11), j.val < 5 ∨ j.val = 7 →
        y.regs (C.scalar j) = x.regs (C.scalar j)) ∧
      shadowBase + B.tableOffset Lc Lf t + prefixIndex k xVal <
        shadowBase + B.extraWords Lc Lf := by
  have hx_tab : x.regs (C.env ⟨4 * t.val + 0, by omega⟩) = shadowBase + B.tableOffset Lc Lf t :=
    (congrFun hx_env _).trans ((B.bank shadowBase w Lc Lf).env_layout t 0)
  have hw0 : B.cMax * (k + 1) ≤ w :=
    (Nat.mul_le_mul_left _ (Nat.succ_le_succ hk)).trans (ctx.hcap t).le
  obtain ⟨hstep_ex, _⟩ := relocateDispatchStep_halt_execBounded
    (out := x.regs ((C.scr ∘ bankEmb B t) (Fin.natAdd (B.nRegs t) 2))) ctx.hw1 hw0 (ctx.hprog t)
    hd0 (by cases hruns with | refl => exact hhalt) x.mem
  obtain ⟨z3, hz3_ex, hz3_mem, _, hz3_halt, hz3_out, hz3_one, _, hz3_pres⟩ :=
    cursorPhase1Sub_lift ctx t pc evalD x hx_env hx_pc hx_h0 hx_regs hstep_ex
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
  refine ⟨y, (hz3_ex (.branch_pos (hz3_halt.trans hz3_one.symm) hy_tail)).mono (by omega),
    hy_cc, hy_ph, hz3_mem ▸ hy_mem,
    fun reg hs hr => (hy_pres reg (hr _).symm (hs 6).symm (hs 5).symm).trans (hz3_pres reg hr),
    fun j hj => (hy_pres _ (C.scalar_ne_scr j _)
      (C.scalar_inj (Fin.ne_of_val_ne (by omega)))
      (C.scalar_inj (Fin.ne_of_val_ne (by omega)))).trans
      (hz3_pres _ fun k => (C.scalar_ne_scr j k).symm), hex⟩

private theorem cursorPhase1_nextDisp {qTab r w L shadowBase Lc Lf : ℕ}
    {B : BankSpec qTab} {C : CursorRegs B r} (ctx : CursorCtx B C w L shadowBase Lc Lf)
    (t : Fin qTab) (k xVal rem' : ℕ) (hx_lt : xVal < 2 ^ k)
    {evalD : Data (B.nRegs t)} {pc : ℕ} {finalS : State (B.nRegs t)}
    (hd0 : evalD.Bounded (B.cMax * (k + 1))) (hpc : pc < (B.prog t).length)
    (hruns : Runs (B.cMax * (k + 1)) (B.prog t) ⟨pc, evalD⟩ finalS (rem' + 1))
    (hhalt : step (B.cMax * (k + 1)) (B.prog t) finalS = .halt (B.subOps t k ⟨xVal, hx_lt⟩))
    (hbound : shadowBase + B.tableWords Lc Lf + 2 ^ (B.cMax * (k + 1)) ≤ L)
    (hfit_scr : Fits w (shadowBase + B.tableWords Lc Lf + 2 ^ (B.cMax * (k + 1))))
    {x : Data r} (hx_env : x.regs ∘ C.env = (B.bank shadowBase w Lc Lf).env)
    (hx_pc : x.regs ((C.scr ∘ bankEmb B t) (Fin.natAdd (B.nRegs t) 0)) = pc)
    (hx_h0 : x.regs ((C.scr ∘ bankEmb B t) (Fin.natAdd (B.nRegs t) 1)) = 0)
    (hx_regs : ∀ j : Fin (B.nRegs t),
      x.regs ((C.scr ∘ bankEmb B t) (Fin.castAdd 16 j)) = evalD.regs j)
    (hx_scr : ∀ a < 2 ^ (B.cMax * (k + 1)),
      x.mem (shadowBase + B.tableWords Lc Lf + a) = evalD.mem a) :
    ∃ (s' : State (B.nRegs t)) (y : Data r),
      ExecBounded w L (cursorPhase1SubCode B C t) x y (6 * (B.prog t).length + 31) ∧
      s'.data.Bounded (B.cMax * (k + 1)) ∧ s'.pc < (B.prog t).length ∧
      Runs (B.cMax * (k + 1)) (B.prog t) s' finalS rem' ∧
      (∀ a < 2 ^ (B.cMax * (k + 1)), y.mem (shadowBase + B.tableWords Lc Lf + a) = s'.data.mem a) ∧
      (∀ a, a < shadowBase + B.tableWords Lc Lf ∨
        shadowBase + B.tableWords Lc Lf + 2 ^ (B.cMax * (k + 1)) ≤ a → y.mem a = x.mem a) ∧
      y.regs ((C.scr ∘ bankEmb B t) (Fin.natAdd (B.nRegs t) 0)) = s'.pc ∧
      y.regs ((C.scr ∘ bankEmb B t) (Fin.natAdd (B.nRegs t) 1)) = 0 ∧
      (∀ j : Fin (B.nRegs t),
        y.regs ((C.scr ∘ bankEmb B t) (Fin.castAdd 16 j)) = s'.data.regs j) ∧
      ∀ reg, (∀ j : Fin B.buildScr, C.scr j ≠ reg) → y.regs reg = x.regs reg := by
  have hp : (B.prog t)[pc]? = some (B.prog t)[pc] := List.getElem?_eq_some_iff.mpr ⟨hpc, rfl⟩
  obtain ⟨s', hstep, hrest⟩ := hruns.succ'
  obtain ⟨_, _, hstep_ex, hs'_bdd, hmem_scr, hmem_out⟩ := relocateDispatchStep_next_execBounded
    (out := x.regs ((C.scr ∘ bankEmb B t) (Fin.natAdd (B.nRegs t) 2))) ctx.hw1 (ctx.hprog t)
    hbound hfit_scr.le hd0 hp (fun hrw => B.hnw t ⟨_, List.mem_of_getElem? hp, hrw⟩)
    hstep (pc_lt_of_exec hrest hhalt) x.mem hx_scr
  obtain ⟨z3, hz3_ex, hy_mem, hy_pc, hy_h0, _, hy_one, hy_regs, hy_pres⟩ :=
    cursorPhase1Sub_lift ctx t pc evalD x hx_env hx_pc hx_h0 hx_regs hstep_ex
  have htail : ExecBounded w L (cursorPhase1Tail B C t) z3 z3 2 :=
    .branch_neg (fun h => Nat.zero_ne_one (hy_h0.symm.trans (h.trans hy_one)))
      ExecBoundedExact.skip.within
  refine ⟨s', z3, (hz3_ex htail).mono (by omega), hs'_bdd, pc_lt_of_exec hrest hhalt, hrest,
    fun a ha => hy_mem ▸ hmem_scr a ha, fun a ha => hy_mem ▸ hmem_out a ha,
    hy_pc, hy_h0, hy_regs, hy_pres⟩

private theorem cursorPhase1Sub_execBounded {qTab r w L shadowBase Lc Lf ticksLeft : ℕ}
    {B : BankSpec qTab} {C : CursorRegs B r} (ctx : CursorCtx B C w L shadowBase Lc Lf)
    {t : Fin qTab} {initMem : ℕ → ℕ} {x : Data r}
    (hx : ctx.inv initMem ticksLeft x)
    (hx_done : x.regs C.rDone = 0) (hx_ph : x.regs C.rPhase = 1) (hx_t : x.regs C.rT = t.val) :
    ∃ y ticksLeft',
      ExecBounded w L (cursorPhase1SubCode B C t) x y (6 * (B.prog t).length + 31) ∧
      ticksLeft' + 1 ≤ ticksLeft ∧
      ctx.inv initMem ticksLeft' y := by
  dsimp only [CursorCtx.inv, CursorInv] at hx
  rcases hx with ⟨hb, hsb, hlc, hlf, hw, henv, hx_out, ⟨hd1, _⟩ | ⟨hd0, t', k, xVal, ph', rem',
    cc', ht', hx_k, hx_x, hx_pk, hx_sl, hph', hx_cc, hk, hx_lt, rfl, hprev1, hprev2, hprev3,
    hbody⟩⟩
  · omega
  obtain ⟨rfl, rfl⟩ : t = t' ∧ ph' = 1 := ⟨Fin.ext (hx_t.symm.trans ht'), hph'.symm.trans hx_ph⟩
  rcases hbody with ⟨h0, _⟩ | ⟨_, evalD, pc, hbd, hpc, hrem', hx_pc, hx_h0, hx_regs, hx_scr,
      hx_above, finalS, hruns, hhalt⟩ | ⟨h2, _⟩
  · exact absurd h0 (by decide)
  · rcases rem' with _ | rem''
    · obtain ⟨y, hy_ex, hy_cc, hy_ph, hy_mem, hy_pres, hy_sc, hex⟩ :=
        cursorPhase1_haltDisp ctx t k xVal hk hx_lt hbd hruns hhalt henv hx_pk hx_x hx_pc
          hx_h0 hx_regs
      have hne_tab (a : ℕ) (ha : a ≠ shadowBase + B.tableOffset Lc Lf t + prefixIndex k xVal) :
          y.mem a = x.mem a := by update_simp [hy_mem]
      have ⟨hp1', hp2', hp3'⟩ := cursorPrev_of_write_tab B shadowBase Lc Lf hx_lt hne_tab
        hprev1 hprev2 hprev3
      refine ⟨y, cursorTicksLeft B Lc Lf t.val k xVal 2 0 0, hy_ex,
        by
          simp only [cursorTicksLeft, Nat.not_le_of_gt t.isLt, ↓reduceDIte, ↓reduceIte,
            Nat.one_ne_zero, (by decide : (2 : ℕ) ≠ 0), (by decide : (2 : ℕ) ≠ 1)]
          omega,
        cursorInv_active_mk ctx (hy_ex.bounded hb) hsb hlc hlf hw henv
          (fun a ha => (hne_tab a (by rcases ha with h | h <;> omega)).trans (hx_out a ha))
          hy_pres ((hy_sc 7 (by decide)).trans hd0) ((hy_sc 0 (by decide)).trans ht')
          ((hy_sc 1 (by decide)).trans hx_k) ((hy_sc 2 (by decide)).trans hx_x)
          ((hy_sc 3 (by decide)).trans hx_pk) ((hy_sc 4 (by decide)).trans hx_sl) hy_ph hy_cc
          hk hx_lt hp1' hp2' hp3' (Or.inr (Or.inr ⟨rfl, Nat.two_pow_pos _,
            by rw [hy_mem, Function.update_self], fun a ha => absurd ha (Nat.not_lt_zero _),
            fun a ha1 ha2 => (hne_tab a (by
              have := B.tableOffset_add_le Lc Lf t
              have := prefixIndex_lt hk hx_lt
              have := Nat.pow_le_pow_right two_pos (Nat.succ_le_succ hk)
              omega)).trans (hx_above a ha1 ha2)⟩))⟩
    · have ⟨hbound, hfit_scr⟩ := cursorPhase1_scrBase_bound ctx hk
      obtain ⟨s', y, hy_ex, hs'_bdd, hs'_pc, hs'_runs, hy_scr, hy_out, hy_pc, hy_h0,
          hy_regs, hy_pres⟩ := cursorPhase1_nextDisp ctx t k xVal rem'' hx_lt hbd hpc
        hruns hhalt hbound hfit_scr henv hx_pc hx_h0 hx_regs hx_scr
      have ⟨hp1', hp2', hp3'⟩ := cursorPrev_of_mem_tab B shadowBase Lc Lf hk hx_lt
        (fun a ha => hy_out a (Or.inl ha)) hprev1 hprev2 hprev3
      let hs (j : Fin 11) := hy_pres _ fun k => (C.scalar_ne_scr j k).symm
      refine ⟨y, cursorTicksLeft B Lc Lf t.val k xVal 1 rem'' cc', hy_ex,
        by
          simp only [cursorTicksLeft, Nat.not_le_of_gt t.isLt, ↓reduceDIte, ↓reduceIte,
            Nat.one_ne_zero]
          omega,
        cursorInv_active_mk ctx (hy_ex.bounded hb) hsb hlc hlf hw henv
          (fun a ha => (hy_out a (ha.elim (fun h => Or.inl (by omega)) fun h => Or.inr (by
            have := (B.scrSlice_le_extraWords Lc Lf hk).1
            dsimp only [BankSpec.extraWords] at h ⊢
            omega))).trans (hx_out a ha))
          (fun reg _ hr => hy_pres reg hr) ((hs 7).trans hd0) ((hs 0).trans ht')
          ((hs 1).trans hx_k) ((hs 2).trans hx_x) ((hs 3).trans hx_pk) ((hs 4).trans hx_sl)
          ((hs 5).trans hph') ((hs 6).trans hx_cc) hk hx_lt hp1' hp2' hp3'
          (Or.inr (Or.inl ⟨rfl, s'.data, s'.pc, hs'_bdd, hs'_pc, by omega, hy_pc, hy_h0, hy_regs,
            hy_scr, fun a ha1 ha2 => (hy_out a (Or.inr ha1)).trans (hx_above a ha1 ha2),
            finalS, hs'_runs, hhalt⟩))⟩
  · exact absurd h2 (by decide)

private theorem cursorInv_set_reg {qTab r : ℕ} (B : BankSpec qTab) (C : CursorRegs B r)
    (rShadowBase rLc rLf rW : Fin r) (L : CursorLayout) (initMem : ℕ → ℕ)
    (ticksLeft : ℕ) {rAux : Fin r} (hr_in : rAux ≠ rShadowBase ∧ rAux ≠ rLc ∧ rAux ≠ rLf ∧
      rAux ≠ rW) (hr_sc : ∀ j : Fin 11, j.val < 8 → C.scalar j ≠ rAux)
    (hr_env : ∀ u, C.env u ≠ rAux)
    (hr_scr : ∀ j : Fin B.buildScr, C.scr j ≠ rAux) {v : ℕ} (hv : Fits L.wordWidth v)
    {x : Data r} (hx : CursorInv B C rShadowBase rLc rLf rW L initMem ticksLeft x) :
    CursorInv B C rShadowBase rLc rLf rW L initMem ticksLeft (x.set rAux v) := by
  have hr : ∀ reg, reg ≠ rAux → (x.set rAux v).regs reg = x.regs reg := fun _ _ => by update_simp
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
    · exact Or.inr (Or.inl ⟨hph1, evalD, pc, hbd, hpc, hrem,
        (hr _ (hr_scr _)).trans hreg0, (hr _ (hr_scr _)).trans hreg1,
        fun j => (hr _ (hr_scr _)).trans (hregs j), hscr, hab, finS, hrun, hhalt⟩)
    · exact Or.inr (Or.inr h)

private theorem cursorInv_set_tmp0 {qTab r : ℕ} (B : BankSpec qTab) (C : CursorRegs B r)
    (rShadowBase rLc rLf rW : Fin r) (L : CursorLayout) (initMem : ℕ → ℕ)
    (ticksLeft : ℕ) {v : ℕ} {x : Data r} (hdis : C.DisjointInputs rShadowBase rLc rLf rW)
    (hv : Fits L.wordWidth v)
    (hx : CursorInv B C rShadowBase rLc rLf rW L initMem ticksLeft x) :
    CursorInv B C rShadowBase rLc rLf rW L initMem ticksLeft (x.set C.rTmp0 v) :=
  cursorInv_set_reg B C rShadowBase rLc rLf rW L initMem ticksLeft (C.scalar_disjoint hdis 8)
    (fun j hj => C.scalar_inj (Fin.ne_of_val_ne (by omega)))
    (fun u => (C.scalar_ne_env 8 u).symm) (fun j => (C.scalar_ne_scr 8 j).symm) hv hx

/-- Bounded execution and `CursorInv` step for `cursorPhase1Aux`. -/
theorem cursorPhase1Aux_execBounded {qTab r w L shadowBase Lc Lf ticksLeft : ℕ}
    {B : BankSpec qTab} {C : CursorRegs B r} (ctx : CursorCtx B C w L shadowBase Lc Lf)
    {t : Fin qTab} {initMem : ℕ → ℕ} :
    ∀ (m : ℕ) (hm : m ≤ qTab) (_ : t.val < m) {x : Data r},
      ctx.inv initMem ticksLeft x →
      x.regs C.rDone = 0 → x.regs C.rPhase = 1 → x.regs C.rT = t.val →
      ∃ y ticksLeft',
        ExecBounded w L (cursorPhase1Aux B C m hm) x y (6 * (B.prog t).length + 3 * m + 31) ∧
        ticksLeft' + 1 ≤ ticksLeft ∧
        ctx.inv initMem ticksLeft' y
  | 0, _, hlt, _ => fun _ _ _ _ => absurd hlt (Nat.not_lt_zero _)
  | m + 1, hm, hlt, x => fun hx hdone hph1 ht_eq => by
    have hm_fit : Fits w m := (by omega : m < qTab).trans ctx.hq
    let x' := x.set C.rTmp0 m
    have hc : ExecBounded (B := .standard) w L (.op (.const C.rTmp0 m)) x x' 1 := .const hm_fit
    have hx' := cursorInv_set_tmp0 B C ctx.rShadowBase ctx.rLc ctx.rLf ctx.rW
      ⟨shadowBase, w, Lc, Lf⟩ initMem _ ctx.hdis hm_fit hx
    have hx'_s (j : Fin 11) (hj : j.val ≠ 8 := by decide) :
        x'.regs (C.scalar j) = x.regs (C.scalar j) := by
      have := C.scalar_inj (Fin.ne_of_val_ne (i := j) (j := 8) hj)
      update_simp [x', CursorRegs.rTmp0]
    have hd' : x'.regs C.rDone = 0 := (hx'_s 7).trans hdone
    have hph' : x'.regs C.rPhase = 1 := (hx'_s 5).trans hph1
    have ht' : x'.regs C.rT = t.val := (hx'_s 0).trans ht_eq
    have hcond_eq : (Cond.eq C.rT C.rTmp0).Holds x' ↔ m = t.val := by
      dsimp only [Cond.Holds]
      rw [ht']
      update_simp [x']
      exact eq_comm
    by_cases hmeq : m = t.val
    · have ht_fin : (⟨m, hm⟩ : Fin qTab) = t := Fin.ext hmeq
      obtain ⟨y, ticksLeft', hy_ex, hdec, hy_inv⟩ :=
        cursorPhase1Sub_execBounded ctx hx' hd' hph' ht'
      have hsub : cursorPhase1SubCode B C t = cursorPhase1SubCode B C ⟨m, hm⟩ := by rw [ht_fin]
      exact ⟨y, ticksLeft', (hc.seq (.branch_pos (hcond_eq.mpr hmeq) (hsub ▸ hy_ex))).mono
        (by omega), hdec, hy_inv⟩
    · obtain ⟨y, ticksLeft', hy_ex, hdec, hy_inv⟩ :=
        cursorPhase1Aux_execBounded ctx m (by omega) (by omega) hx' hd' hph' ht'
      exact ⟨y, ticksLeft', (hc.seq (.branch_neg (mt hcond_eq.mp hmeq) hy_ex)).mono (by omega),
        hdec, hy_inv⟩

/-! ## Inline Non-Vacuous Sanity Checks -/

private def dcp1Prog : Program .standard 1 :=
  [.op (.const 0 3), .halt 0]

private theorem dcp1Bank_hnw (_ : Fin 1) : ¬dcp1Prog.ReadsWidth := fun ⟨_, hi, hrw⟩ => by
  rcases List.mem_cons.mp hi with rfl | hi'
  · exact hrw
  · rcases List.mem_singleton.mp hi' with rfl
    exact hrw

private theorem dcp1Bank_hrun (_ : Fin 1) (k : ℕ) (x : Fin (2 ^ k)) :
    ∃ time ≤ 2 ^ (2 * (k + 1)),
      WordRAM.Executes (2 * (k + 1)) dcp1Prog (State.init [k, x.val]) 3 time := by
  have h4 : 4 ≤ 2 ^ (2 * (k + 1)) :=
    (by decide : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right two_pos (by omega))
  have hf3 : Fits (2 * (k + 1)) 3 := lt_of_lt_of_le (by decide) h4
  refine ⟨2, by omega, WordRAM.Executes.of_run (fuel := 2) ?_⟩
  simp only [run, step, State.init, dcp1Prog, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Op.eval, Data.put, hf3, ↓reduceIte, Data.set_regs,
    Function.update_self]
  rfl

private def dcp1Bank : BankSpec 1 where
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
  prog := fun _ => dcp1Prog
  hnw := dcp1Bank_hnw
  hrun := dcp1Bank_hrun

private def dcp1Regs : CursorRegs dcp1Bank 37 where
  emb := Fin.castLEEmb (by decide)

private theorem dcp1Ctx_hdis :
    dcp1Regs.DisjointInputs ⟨33, by decide⟩ ⟨34, by decide⟩ ⟨35, by decide⟩ ⟨36, by decide⟩ :=
  fun i =>
    have hi : i.val < 33 := i.isLt
    ⟨Fin.ne_of_val_ne (show i.val ≠ 33 by omega), Fin.ne_of_val_ne (show i.val ≠ 34 by omega),
      Fin.ne_of_val_ne (show i.val ≠ 35 by omega), Fin.ne_of_val_ne (show i.val ≠ 36 by omega)⟩

private def dcp1Ctx : CursorCtx dcp1Bank dcp1Regs 8 30 10 0 0 where
  rShadowBase := ⟨33, by decide⟩
  rLc := ⟨34, by decide⟩
  rLf := ⟨35, by decide⟩
  rW := ⟨36, by decide⟩
  hw0 := by decide
  hle := by decide
  hfit := by decide
  hprog := fun s => (Fin.eq_zero s).symm ▸ by decide
  hdis := dcp1Ctx_hdis

private def dcp1State (pc r0 : ℕ) : Data 37 where
  regs r :=
    if r = dcp1Regs.rPhase then 1
    else if r = (dcp1Regs.scr ∘ bankEmb dcp1Bank ⟨0, by decide⟩) (Fin.natAdd 1 0) then pc
    else if r = (dcp1Regs.scr ∘ bankEmb dcp1Bank ⟨0, by decide⟩) (Fin.castAdd 16 ⟨0, by decide⟩)
      then r0
    else if r = dcp1Regs.env 0 then 10
    else if r = dcp1Regs.env 1 then 2
    else if r = dcp1Regs.env 2 then 2
    else if r = dcp1Regs.env 3 then 8
    else if r = dcp1Regs.env 4 then 12
    else if r = ⟨33, by decide⟩ then 10
    else if r = ⟨36, by decide⟩ then 8
    else if r = dcp1Regs.rPowK then 1
    else if r = dcp1Regs.rScrLen then 4
    else 0
  mem a := if a = 12 then 2 else if a = 25 then 7 else 0

private theorem dcp1Phase1Run (initM : ℕ → ℕ) (pc r0 rem : ℕ) (ev : Data 1) (hev : ev.Bounded 2)
    (hpc : pc < 2) (hrem : rem ≤ 4)
    (hrr0 : (dcp1State pc r0).regs ((dcp1Regs.scr ∘ bankEmb dcp1Bank 0)
      (Fin.castAdd 16 (0 : Fin 1))) = ev.regs 0) (hem : ev.mem = (Data.init (r := 1) [0, 0]).mem)
    (hr : Runs 2 dcp1Prog ⟨pc, ev⟩ ⟨1, (Data.init (r := 1) [0, 0]).set 0 3⟩ rem)
    (hrpc : (dcp1State pc r0).regs
      ((dcp1Regs.scr ∘ bankEmb dcp1Bank 0) (Fin.natAdd 1 0)) = pc) (hr08 : r0 < 256)
    (hinit : ∀ a, a < 10 ∨ 16 ≤ a → (dcp1State pc r0).mem a = initM a) :
    ∃ z tl, ExecBounded 8 30 (cursorPhase1Aux dcp1Bank dcp1Regs 1 le_rfl)
        (dcp1State pc r0) z 46 ∧
      tl + 1 ≤ cursorTicksLeft dcp1Bank 0 0 0 0 0 1 rem 0 ∧ dcp1Ctx.inv initM tl z := by
  have hif {p : Prop} [Decidable p] {a b : ℕ} (hb : b < 2 ^ 8) (ha : a < 2 ^ 8 := by decide) :
      (if p then a else b) < 2 ^ 8 := by split_ifs <;> assumption
  have hb : (dcp1State pc r0).Bounded 8 :=
    ⟨fun _ => hif (hif (hif (hif (hif (hif (hif (hif (hif (hif (hif (hif
      (by decide)))))))))) hr08) (by omega)), fun _ => hif (hif (by decide))⟩
  have hm0 : ∀ a < 4, (dcp1State pc r0).mem (12 + a) = ev.mem a := fun a ha => by
    rw [hem]
    rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3) with rfl | rfl | rfl | rfl <;> rfl
  have hinv := cursorInv_active_mk (initMem := initM) (t := 0) (k := 0) (xVal := 0) (phase := 1)
    (remEval := rem) (clearCur := 0) dcp1Ctx hb rfl rfl rfl rfl
    (funext fun u => by fin_cases u <;> rfl) hinit (fun _ _ _ => rfl)
    rfl rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide)
    (fun _ _ => by omega) (fun _ _ _ => by omega) (fun _ _ => by omega)
    (Or.inr (Or.inl ⟨rfl, ev, pc, hev, hpc, hrem, hrpc, rfl, Fin.forall_fin_one.mpr hrr0,
      hm0, fun _ (h1 : 16 ≤ _) (h2 : _ < 16) => by omega, ⟨_, _⟩, hr, rfl⟩))
  exact (cursorPhase1Aux_execBounded dcp1Ctx (t := 0) 1 le_rfl (by decide) hinv rfl rfl rfl).imp
    fun _ ⟨tl, hz, htl, hi⟩ => ⟨tl, hz.mono (by decide), htl, hi⟩

private example :
    let initM : ℕ → ℕ := fun a => if a = 25 then 7 else 0
    (∃ z₂ tl₂, ExecBounded 8 30 (cursorPhase1Aux dcp1Bank dcp1Regs 1 le_rfl) (dcp1State 0 0) z₂
        46 ∧ tl₂ + 1 ≤ 6 ∧ z₂.mem 25 = 7 ∧ dcp1Ctx.inv initM tl₂ z₂) ∧
    (∃ z₃ tl₃, ExecBounded 8 30 (cursorPhase1Aux dcp1Bank dcp1Regs 1 le_rfl) (dcp1State 1 3) z₃
        46 ∧ tl₃ + 1 ≤ 5 ∧ z₃.mem 11 = 3 ∧ z₃.mem 25 = 7 ∧ z₃.mem ≠ (dcp1State 1 3).mem) := by
  intro initM
  let d0 : Data 1 := Data.init [0, 0]
  let d1 : Data 1 := d0.set 0 3
  have hd0 : d0.Bounded 2 := initPair_bounded (cMax := 2) (k := 0) (by decide) (by decide)
  have hstep : Next 2 dcp1Prog ⟨0, d0⟩ ⟨1, d1⟩ := by
    simp only [Next, step, dcp1Prog, List.getElem?_cons_zero, Op.eval, Data.put,
      show Fits 2 3 by decide, ↓reduceIte, d1]
  have hinit (pc r0 : ℕ) a (ha : a < 10 ∨ 16 ≤ a) : (dcp1State pc r0).mem a = initM a := by
    dsimp only [dcp1State, initM]
    split_ifs <;> omega
  obtain ⟨z₂, tl₂, hz₂, htl₂, hi₂⟩ := dcp1Phase1Run initM 0 0 1 d0 hd0 (by decide) (by decide)
    rfl rfl (.single hstep) rfl (by decide) (hinit 0 0)
  obtain ⟨z₃, tl₃, hz₃, htl₃, hi₃⟩ := dcp1Phase1Run initM 1 3 0 d1 (hd0.set (by decide))
    (by decide) (by decide) rfl rfl (.refl _) rfl (by decide) (hinit 1 3)
  have ⟨_, _, _, _, _, _, hout₂, _⟩ := hi₂
  have ⟨_, _, _, _, _, _, hout₃, hd₃⟩ := hi₃
  have h11 : z₃.mem 11 = 3 := by
    rcases hd₃ with ⟨_, _, hrep, _⟩ | ⟨_, t, k, xv, _, r', _, _, _, _, _, _, _, _, hk, hx, hte,
        _, _, _, hbd⟩
    · exact (StorageBackend.wordAligned_read _ _ _).symm.trans (hrep 0 0 0 (by decide))
    · have h0 := Nat.le_zero.mp ((by decide : dcp1Bank.cap 0 0 0 = 0) ▸ Fin.eq_zero t ▸ hk)
      obtain ⟨rfl, rfl, rfl⟩ : _ ∧ _ ∧ _ := ⟨Fin.eq_zero t, h0, Nat.lt_one_iff.mp (h0 ▸ hx)⟩
      have : cursorTicksLeft dcp1Bank 0 0 0 0 0 1 0 0 = 5 := by decide
      have hlt (n : ℕ) : 5 ≤ n → n ≤ tl₃ → z₃.mem 11 = 3 := fun _ _ => by omega
      rcases hbd with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _, hm11, _⟩
      · exact hlt 10 (by decide) (hte ▸ (Nat.le_add_right 10 _).trans (Nat.le_add_right _ _))
      · exact hlt (r' + 5) (by omega) (hte ▸ (Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
      · exact hm11
  exact ⟨⟨z₂, tl₂, hz₂, htl₂, hout₂ 25 (Or.inr (by decide)), hi₂⟩, ⟨z₃, tl₃, hz₃, htl₃, h11,
    hout₃ 25 (Or.inr (by decide)),
    fun h => absurd (h11.symm.trans (congrFun h 11)) (show (3 : ℕ) ≠ 0 by decide)⟩⟩

end Cslib.DataStructure.WordRAM.FourRussians
