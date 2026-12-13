/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.FourRussians.Expand.Embed
import CslibFrontier.Computability.WordRAM.BoundedExecRename

/-!
# Fixed-`p` PC-dispatch interpreter for flat Word-RAM programs

Compiles a flat `Cslib.WordRAM.Program .standard r_p` into a structured `Code .standard (r_p + 3)`
loop (`Cslib.WordRAM.FourRussians.ofProgramCode`) backed by a balanced index-tree PC dispatcher
(`Cslib.WordRAM.FourRussians.dispatchList`), preserving width-blindness and simulating bounded
executions with `(2 * p.length + 6)` dilation.

## Main definitions

* `Cslib.WordRAM.FourRussians.dispatchList`, `Cslib.WordRAM.FourRussians.ofProgramCode`:
  PC-dispatch tree and fixed-`p` flat-program interpreter.

## Main results

* `Cslib.WordRAM.FourRussians.ofProgramCode_not_readsWidth`,
  `Cslib.WordRAM.FourRussians.dispatchList_not_readsWidth`: preservation of `¬ReadsWidth`.
* `Cslib.WordRAM.FourRussians.pc_lt_of_exec`,
  `Cslib.WordRAM.FourRussians.ofProgramCode_execBounded`: PC-bounds and bounded simulation.
-/

public section

namespace Cslib.WordRAM.FourRussians

open Cslib.WordRAM

/-- Compile one flat `Instr .standard r_p` into a structured `Code .standard (r_p + 3)`
step on `(r_p + 0 = pc, r_p + 1 = haltedFlag, r_p + 2 = outVal)`, advancing `pc` by `1` for
`.op`, `.rand`, and fallthrough `.branch` steps. -/
private def dispatchInstr {r_p : ℕ} (i : Instr .standard r_p) : Code .standard (r_p + 3) :=
  let rPc : Fin (r_p + 3) := Fin.natAdd r_p 0
  let rHalt : Fin (r_p + 3) := Fin.natAdd r_p 1
  let rOut : Fin (r_p + 3) := Fin.natAdd r_p 2
  match i with
  | .op o => .seq (.op (o.rename (Fin.castAdd 3)))
      (.seq (.op (.const rOut 1)) (.op (Op.bin .add rPc rPc rOut)))
  | .jump t => .op (.const rPc t)
  | .branch c t => .branch (c.rename (Fin.castAdd 3)) (.op (.const rPc t))
      (.seq (.op (.const rOut 1)) (.op (Op.bin .add rPc rPc rOut)))
  | .halt out =>
    .seq (.op (.copy rOut (Fin.castAdd 3 out))) (.seq (.op (.const rPc 0)) (.op (.const rHalt 1)))
  | .rand dst src => .seq (.rand (Fin.castAdd 3 dst) (Fin.castAdd 3 src))
      (.seq (.op (.const rOut 1)) (.op (Op.bin .add rPc rPc rOut)))

/-- Dispatch on `rPc` across `p.drop k` (`k ≤ pc < p.length`), costing `2 * (pc - k)` skipped
instructions before entering the matching `dispatchInstr`. -/
def dispatchList {r_p : ℕ} (k : ℕ) : List (Instr .standard r_p) → Code .standard (r_p + 3)
  | [] => .skip
  | [i] => dispatchInstr i
  | i :: rest =>
    let rPc : Fin (r_p + 3) := Fin.natAdd r_p 0
    let rOut : Fin (r_p + 3) := Fin.natAdd r_p 2
    .seq (.op (.const rOut k))
      (.branch (.lt rOut rPc) (dispatchList (k + 1) rest) (dispatchInstr i))

/-- Fixed-`p` structured PC-dispatch interpreter for flat `Program .standard r_p` using 3 extra
registers: `pc`, `haltedFlag`, `outVal`. Preserves `¬ReadsWidth`. -/
def ofProgramCode {r_p : ℕ} (p : Program .standard r_p) : Code .standard (r_p + 3) :=
  .loopUntil (.lt (Fin.natAdd r_p 0) (Fin.natAdd r_p 1)) (dispatchList 0 p)

private theorem dispatchList_all {r_p : ℕ} (P : Code .standard (r_p + 3) → Prop)
    (hskip : P .skip) (hconst : ∀ dst k, P (.op (.const dst k)))
    (hseq : ∀ c₁ c₂, P c₁ → P c₂ → P (.seq c₁ c₂))
    (hbranch : ∀ t c₁ c₂, P c₁ → P c₂ → P (.branch t c₁ c₂)) :
    ∀ k (q : List (Instr .standard r_p)), (∀ i ∈ q, P (dispatchInstr i)) → P (dispatchList k q)
  | _, [], _ => hskip
  | _, [i], hq => hq i List.mem_cons_self
  | k, i :: j :: rest, hq => hseq _ _ (hconst _ _) (hbranch _ _ _
      (dispatchList_all P hskip hconst hseq hbranch (k + 1) (j :: rest) fun x hx =>
        hq x (List.mem_cons_of_mem _ hx)) (hq i List.mem_cons_self))

theorem ofProgramCode_not_readsWidth {r_p : ℕ} {p : Program .standard r_p} (h : ¬p.ReadsWidth) :
    ¬(ofProgramCode p).ReadsWidth := by
  refine dispatchList_all (fun c => ¬c.ReadsWidth) id (fun _ _ => id) (fun _ _ h1 h2 =>
    not_or.mpr ⟨h1, h2⟩) (fun _ _ _ h1 h2 => not_or.mpr ⟨h1, h2⟩) 0 p fun i hi hrw => ?_
  cases i with
  | op o => exact h ⟨.op o, hi, by cases o <;> simp_all [dispatchInstr, Code.ReadsWidth,
      Instr.ReadsWidth, Op.ReadsWidth, Op.rename, Op.bin]⟩
  | _ => simp [dispatchInstr, Code.ReadsWidth, Op.ReadsWidth, Op.bin] at hrw

/-- `dispatchList 0 p` does not read the machine word width when `p` does not. -/
theorem dispatchList_not_readsWidth {r_p : ℕ} {p : Program .standard r_p} (h : ¬p.ReadsWidth) :
    ¬(dispatchList 0 p).ReadsWidth :=
  ofProgramCode_not_readsWidth h

private theorem embedData_set_slot {r_p : ℕ} (a b c a' b' c' : ℕ) (d : Data r_p) :
    (embedData ![a, b, c] d).set (Fin.natAdd r_p 0) a' = embedData ![a', b, c] d ∧
    (embedData ![a, b, c] d).set (Fin.natAdd r_p 1) b' = embedData ![a, b', c] d ∧
    (embedData ![a, b, c] d).set (Fin.natAdd r_p 2) c' = embedData ![a, b, c'] d := by
  refine ⟨?_, ?_, ?_⟩ <;>
    · refine Data.ext (funext (Fin.addCases (fun i => ?_) (fun j => ?_))) rfl
      · dsimp only [embedData, Data.set]
        rw [Function.update_of_ne]
        · simp
        · exact fun h => Nat.ne_of_lt (Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right r_p _))
            (congrArg Fin.val h)
      · fin_cases j <;> simp [embedData, Data.set, Fin.ext_iff]

private theorem Data.extend_embedData {r s : ℕ} (extra : Fin s → ℕ) (d d' : Data r) :
    d'.extend (Fin.castAdd s) (embedData extra d) = embedData extra d' := by
  refine Data.ext (funext (Fin.addCases (fun i => ?_) (fun j => ?_))) rfl
  · simpa [Data.extend, embedData] using
      (Fin.castAdd_injective r s).extend_apply d'.regs (Fin.append d.regs extra) i
  · refine (Function.extend_apply' d'.regs (Fin.append d.regs extra) (Fin.natAdd r j)
      fun ⟨i, hi⟩ => Nat.ne_of_lt (Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right r j.val))
        (congrArg Fin.val hi)).trans (by simp [embedData])

private theorem const_pc_step {r_p w L pc out t : ℕ} (d : Data r_p) (ht : Fits w t) :
    ExecBounded w L (.op (.const (B := .standard) (Fin.natAdd r_p 0) t))
      (embedData ![pc, 0, out] d) (embedData ![t, 0, out] d) 1 :=
  (embedData_set_slot pc 0 out t 0 out d).1 ▸ ExecBounded.const ht

private theorem step_pc_add_one {r_p w L pc out : ℕ} (d : Data r_p) (h1 : Fits w (1 : ℕ))
    (ht : Fits w (pc + 1)) :
    ExecBounded w L (.seq (.op (.const (B := .standard) (Fin.natAdd r_p 2) 1))
        (.op (Op.bin .add (Fin.natAdd r_p 0) (Fin.natAdd r_p 0) (Fin.natAdd r_p 2))))
      (embedData ![pc, 0, out] d) (embedData ![pc + 1, 0, 1] d) 2 := by
  have h1s : ExecBounded w L (.op (.const (B := .standard) (Fin.natAdd r_p 2) 1))
      (embedData ![pc, 0, out] d) (embedData ![pc, 0, 1] d) 1 :=
    (embedData_set_slot pc 0 out pc 0 1 d).2.2 ▸ ExecBounded.const h1
  have h2s := ExecBounded.bin (w := w) (L := L) (f := .add) (d := Fin.natAdd r_p 0)
    (i := Fin.natAdd r_p 0) (j := Fin.natAdd r_p 2) (x := embedData ![pc, 0, 1] d)
    (by simpa [embedData] using ht)
  rw [show BinOp.eval .add ((embedData ![pc, 0, 1] d).regs (Fin.natAdd r_p 0))
      ((embedData ![pc, 0, 1] d).regs (Fin.natAdd r_p 2)) = pc + 1 by simp [BinOp.eval, embedData],
    (embedData_set_slot pc 0 1 (pc + 1) 0 1 d).1] at h2s
  exact h1s.seq h2s

private theorem dispatchInstr_exec_next {r_p w₀ w : ℕ} {p : Program .standard r_p} (hw : 1 ≤ w)
    (hw0 : w₀ ≤ w) (hlen : p.length ≤ 2 ^ w) {pc out : ℕ} {d : Data r_p} {s' : State r_p}
    {i : Instr .standard r_p} (hd : d.Bounded w₀) (hp : p[pc]? = some i)
    (hi_nw : ¬i.ReadsWidth) (hs' : step w₀ p ⟨pc, d⟩ = .next s') (hpc' : s'.pc < p.length) :
    ∃ out', ExecBounded w (2 ^ w₀) (dispatchInstr i) (embedData ![pc, 0, out] d)
      (embedData ![s'.pc, 0, out'] s'.data) 4 ∧ s'.data.Bounded w₀ := by
  have h1fit : Fits w (1 : ℕ) := fits_one (by omega)
  have htfit : Fits w s'.pc := hpc'.trans_le hlen
  cases i with
  | op o =>
    simp only [step, hp] at hs'
    obtain ⟨d', ho, rfl⟩ : ∃ d', o.eval w₀ d = some d' ∧ State.mk (pc + 1) d' = s' := by
      cases ho : o.eval w₀ d <;> simp_all
    have hb : o.BoundedAccess (2 ^ w₀) d := by
      cases o with
      | load _ a | store a _ => exact hd.1 a
      | const | copy | alu => trivial
    have hoW : o.eval w d = some d' := Op.eval_mono_width hi_nw ho hw0
    have hren : ExecBounded w (2 ^ w₀) (.op (o.rename (Fin.castAdd 3))) (embedData ![pc, 0, out] d)
        (embedData ![pc, 0, out] d') 1 :=
      Data.extend_embedData ![pc, 0, out] d d' ▸ ExecBounded.rename (Fin.castAdd_injective r_p 3)
        (x' := embedData ![pc, 0, out] d)
        (by simpa [comap_embedData] using ExecBounded.op hb hoW)
    exact ⟨1, .mono (hren.seq (step_pc_add_one d' h1fit htfit)) (by omega),
      (Exec.op ho).bounded hd⟩
  | jump t =>
    obtain rfl : State.mk t d = s' := by simpa [step, hp] using hs'
    exact ⟨out, .mono (const_pc_step d htfit) (by omega), hd⟩
  | branch c t =>
    obtain rfl : State.mk (if c.Holds d then t else pc + 1) d = s' := by simpa [step, hp] using hs'
    have hcond : (c.rename (Fin.castAdd 3)).Holds (embedData ![pc, 0, out] d) ↔ c.Holds d := by
      rw [Cond.holds_rename, comap_embedData]
    by_cases hc : c.Holds d
    · simp only [hc, ↓reduceIte] at htfit ⊢
      exact ⟨out, .mono (.branch_pos (hcond.mpr hc) (const_pc_step d htfit)) (by omega), hd⟩
    · simp only [hc, ↓reduceIte] at htfit ⊢
      exact ⟨1, .mono (.branch_neg (mt hcond.mp hc) (step_pc_add_one d h1fit htfit)) (by omega),
        hd⟩
  | halt _ | rand _ _ => simp [step, hp] at hs'

private theorem dispatchInstr_exec_halt {r_p w₀ w L : ℕ} {p : Program .standard r_p} (hw : 1 ≤ w)
    (hw0 : w₀ ≤ w) {pc out v : ℕ} {d : Data r_p} {i : Instr .standard r_p} (hd : d.Bounded w₀)
    (hp : p[pc]? = some i) (hs' : step w₀ p ⟨pc, d⟩ = .halt v) :
    ExecBounded w L (dispatchInstr i) (embedData ![pc, 0, out] d) (embedData ![0, 1, v] d) 4 ∧
      Fits w v := by
  have h1fit : Fits w (1 : ℕ) := fits_one (by omega)
  cases i with
  | halt outReg =>
    obtain rfl : d.regs outReg = v := by simpa [step, hp] using hs'
    refine ⟨?_, (hd.1 outReg).mono hw0⟩
    have hc : ExecBounded w L
        (.op (.copy (B := .standard) (Fin.natAdd r_p 2) (Fin.castAdd 3 outReg)))
        (embedData ![pc, 0, out] d) (embedData ![pc, 0, d.regs outReg] d) 1 :=
      (embedData_set_slot pc 0 out pc 0 (d.regs outReg) d).2.2 ▸ by
        simpa [embedData] using ExecBounded.copy (B := .standard) (w := w) (L := L)
          (d := Fin.natAdd r_p 2) (s := Fin.castAdd 3 outReg) (x := embedData ![pc, 0, out] d)
    have h1 : ExecBounded w L (.op (.const (B := .standard) (Fin.natAdd r_p 1) 1))
        (embedData ![0, 0, d.regs outReg] d) (embedData ![0, 1, d.regs outReg] d) 1 :=
      (embedData_set_slot 0 0 (d.regs outReg) 0 1 (d.regs outReg) d).2.1 ▸
        ExecBounded.const h1fit
    exact .mono (hc.seq ((const_pc_step d (fits_zero w)).seq h1)) (by omega)
  | op o =>
    simp only [step, hp] at hs'
    cases ho : o.eval w₀ d <;> simp [ho] at hs'
  | jump _ | branch _ _ | rand _ _ => simp [step, hp] at hs'

private theorem dispatchList_exec {r_p w L : ℕ} {p : Program .standard r_p}
    (hlen : p.length ≤ 2 ^ w)
    (k : ℕ) (q : List (Instr .standard r_p)) (hkq : k + q.length ≤ p.length) :
    ∀ {pc out pc' halt' : ℕ} {d d' : Data r_p} {P : ℕ → Prop}, k ≤ pc → pc < k + q.length →
      (∀ out' i, q[pc - k]? = some i → ∃ out'', P out'' ∧
        ExecBounded w L (dispatchInstr i) (embedData ![pc, 0, out'] d)
          (embedData ![pc', halt', out''] d') 4) →
      ∃ out'', P out'' ∧ ExecBounded w L (dispatchList k q) (embedData ![pc, 0, out] d)
        (embedData ![pc', halt', out''] d') (2 * q.length + 3) := by
  induction q generalizing k with
  | nil => exact fun hk hlt _ => absurd hk (by simpa using hlt)
  | cons i rest ih =>
    intro pc out pc' halt' d d' P hk hlt hbody
    cases rest with
    | nil =>
      have hpc : pc = k := Nat.le_antisymm (Nat.le_of_lt_succ (by simpa using hlt)) hk
      obtain ⟨out'', hP, hex⟩ := hbody out i (by simp [hpc])
      exact ⟨out'', hP, .mono hex (by simp)⟩
    | cons j tail =>
      have hconst : ExecBounded w L (.op (.const (B := .standard) (Fin.natAdd r_p 2) k))
          (embedData ![pc, 0, out] d) (embedData ![pc, 0, k] d) 1 :=
        (embedData_set_slot pc 0 out pc 0 k d).2.2 ▸
          ExecBounded.const ((hk.trans_lt hlt |>.trans_le hkq).trans_le hlen)
      by_cases hlt' : k < pc
      · have hcond : (Cond.lt (Fin.natAdd r_p 2) (Fin.natAdd r_p 0)).Holds
            (embedData ![pc, 0, k] d) := by simpa [Cond.Holds, embedData] using hlt'
        obtain ⟨out'', hP, hih⟩ := ih (k + 1) (by
            simp only [List.length_cons] at hkq ⊢
            omega)
          (out := k) hlt' (by
            simp only [List.length_cons] at hlt ⊢
            omega) fun out' x hx =>
            hbody out' x (by rwa [show pc - k = (pc - (k + 1)) + 1 by omega,
              List.getElem?_cons_succ])
        exact ⟨out'', hP, .mono (hconst.seq (.branch_pos hcond hih)) (by
          simp only [List.length_cons]
          omega)⟩
      · have hpc : pc = k := by omega
        subst hpc
        have hcond : ¬(Cond.lt (Fin.natAdd r_p 2) (Fin.natAdd r_p 0)).Holds
            (embedData ![pc, 0, pc] d) := by simp [Cond.Holds, embedData]
        obtain ⟨out'', hP, hstep⟩ := hbody pc i (by simp)
        exact ⟨out'', hP, .mono (hconst.seq (.branch_neg hcond hstep)) (by
          simp only [List.length_cons]
          omega)⟩

/-- Any execution state along a bounded run halting with `.halt v` satisfies `s.pc < p.length`. -/
theorem pc_lt_of_exec {B : Basis} {r_p w v : ℕ} {p : Program B r_p} :
    ∀ {m : ℕ} {s u : State r_p}, Runs w p s u m → step w p u = .halt v → s.pc < p.length
  | 0, s, _, .refl _, hhalt => by
    simp only [step] at hhalt
    cases hp : p[s.pc]? with
    | none => simp [hp] at hhalt
    | some _ => exact (List.getElem?_eq_some_iff.mp hp).1
  | _ + 1, s, _, hr, _ => by
    obtain ⟨_, hstep, _⟩ := hr.succ'
    simp only [Next, step] at hstep
    cases hp : p[s.pc]? with
    | none => simp [hp] at hstep
    | some _ => exact (List.getElem?_eq_some_iff.mp hp).1

private theorem ofProgramCode_loop_aux {r_p w₀ w v : ℕ} {p : Program .standard r_p}
    (hnw : ¬p.ReadsWidth) (hw : 1 ≤ w) (hw0 : w₀ ≤ w) (hlen : p.length ≤ 2 ^ w) :
    ∀ m (s u : State r_p) (out : ℕ), s.data.Bounded w₀ → s.pc < p.length →
      Runs w₀ p s u m → step w₀ p u = .halt v →
      ∃ y, ExecBounded w (2 ^ w₀) (ofProgramCode p) (embedData ![s.pc, 0, out] s.data) y
        ((2 * p.length + 6) * (m + 1)) ∧ y.regs ⟨r_p + 2, by omega⟩ = v ∧
        ∀ j : Fin 3, Fits w (y.regs ⟨r_p + j.val, by omega⟩)
  | m, s, u, out, hd, hpc, hr, hhalt => by
    have hnot : ¬(Cond.lt (Fin.natAdd r_p 0) (Fin.natAdd r_p 1)).Holds
        (embedData ![s.pc, 0, out] s.data) := by simp [Cond.Holds, embedData]
    have hp : p[s.pc]? = some p[s.pc] := List.getElem?_eq_getElem hpc
    have hpc' : s.pc < 0 + p.length := by simpa using hpc
    cases m with
    | zero =>
      cases hr
      obtain ⟨out'', hv_eq, hbody⟩ := dispatchList_exec hlen 0 p (by simp) (pc := s.pc) (out := out)
        (pc' := 0) (halt' := 1) (d := s.data) (d' := s.data) (P := (· = v)) (Nat.zero_le _) hpc'
        fun _ x hx => by
          have hx' : x = p[s.pc] := by simpa [hp] using hx.symm
          subst hx'
          exact ⟨v, rfl, (dispatchInstr_exec_halt (L := 2 ^ w₀) hw hw0 hd hp hhalt).1⟩
      rw [hv_eq] at hbody
      refine ⟨embedData ![0, 1, v] s.data, .mono (Cslib.Program.ExecWithin.loopUntil_iter hnot
          hbody (Cslib.Program.ExecWithin.loopUntil_exit (by simp [Cond.Holds, embedData])))
          (by omega), embedData_regs_natAdd ![0, 1, v] s.data 2, fun j => ?_⟩
      change Fits w ((embedData ![0, 1, v] s.data).regs (Fin.natAdd r_p j))
      fin_cases j
      · simp [embedData]
      · simpa [embedData] using fits_one (w := w) (by omega)
      · simpa [embedData] using
          (dispatchInstr_exec_halt (L := 2 ^ w₀) (out := out) hw hw0 hd hp hhalt).2
    | succ m =>
      obtain ⟨s', hstep, hrest⟩ := hr.succ'
      have hs'_pc : s'.pc < p.length := pc_lt_of_exec hrest hhalt
      have hi_nw : ¬p[s.pc].ReadsWidth := fun hrw => hnw ⟨p[s.pc], List.mem_of_getElem? hp, hrw⟩
      obtain ⟨out'', hbd', hbody⟩ := dispatchList_exec hlen 0 p (by simp) (pc := s.pc) (out := out)
        (pc' := s'.pc) (halt' := 0) (d := s.data) (d' := s'.data)
        (P := fun _ => s'.data.Bounded w₀) (Nat.zero_le _) hpc' fun _ x hx => by
          have hx' : x = p[s.pc] := by simpa [hp] using hx.symm
          subst hx'
          obtain ⟨_, hex, hbd'⟩ := dispatchInstr_exec_next hw hw0 hlen hd hp hi_nw hstep hs'_pc
          exact ⟨_, hbd', hex⟩
      obtain ⟨y, hy, hv, hfy⟩ := ofProgramCode_loop_aux hnw hw hw0 hlen m s' u out'' hbd'
        hs'_pc hrest hhalt
      exact ⟨y, .mono (Cslib.Program.ExecWithin.loopUntil_iter hnot hbody hy) (by nlinarith),
        hv, hfy⟩

/-- Frontier-bounded execution of `ofProgramCode p` with address bound `2 ^ w₀` within
`(2 * p.length + 6) * t` instructions when `p` runs at width `w₀ ≤ w` without reading `w`
(`1 ≤ w` and `p.length ≤ 2 ^ w`). -/
theorem ofProgramCode_execBounded {r_p w w₀ v t : ℕ} {p : Program .standard r_p}
    (hnw : ¬p.ReadsWidth) (hw : 1 ≤ w) (hw0 : w₀ ≤ w) (hlen : p.length ≤ 2 ^ w) {d : Data r_p}
    (hd0 : d.Bounded w₀) (he : Executes w₀ p ⟨0, d⟩ v t) :
    ∃ y, ExecBounded w (2 ^ w₀) (ofProgramCode p) (embedData ![0, 0, 0] d) y
        ((2 * p.length + 6) * t) ∧
      (∀ a, 2 ^ w₀ ≤ a → y.mem a = d.mem a) ∧ y.regs ⟨r_p + 2, by omega⟩ = v ∧
      ∀ j : Fin 3, Fits w (y.regs ⟨r_p + j.val, by omega⟩) := by
  obtain ⟨u, m, hr, hhalt, rfl⟩ := he
  have hpc0 : 0 < p.length := pc_lt_of_exec hr hhalt
  obtain ⟨y, hy, hv, hf⟩ := ofProgramCode_loop_aux hnw hw hw0 hlen m ⟨0, d⟩ u 0 hd0 hpc0 hr hhalt
  refine ⟨y, hy, fun a ha => ?_, hv, hf⟩
  obtain ⟨_, _, hex⟩ := hy
  exact hex.mem_eq_of_ge ha

end Cslib.WordRAM.FourRussians
