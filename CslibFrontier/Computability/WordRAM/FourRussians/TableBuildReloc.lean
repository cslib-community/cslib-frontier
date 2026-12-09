/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module

-- upstream: candidate
public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.FourRussians.Expand
import CslibFrontier.Tactic.UpdateSimp

/-!
# Frontier-Bounded Compilation, Scratch Relocation, & Zero-Fill

Implements the foundational runtime primitives shared across Four-Russians table construction:

## Main definitions

* `Cslib.WordRAM.FourRussians.relocateEvalOp`: single-op relocation of `.load`/`.store` by
  `rScrBase` using `rAddr`.
* `Cslib.WordRAM.FourRussians.relocateEvalCode`: relocates all loads and stores of
  `Cslib.WordRAM.FourRussians.ofProgramCode p` by a runtime scratch base register `rScrBase`,
  leaving all memory outside `[scrBase, scrBase + 2 ^ w₀)` unchanged.
* `Cslib.WordRAM.FourRussians.zeroFillSliceCode`: zeros `[base, base + len)` in `6 * len + 5`
  steps without reading `w`.

## Main results

* `Cslib.WordRAM.FourRussians.ofProgramCode_execBounded`: frontier-bounded execution of
  `Cslib.WordRAM.FourRussians.ofProgramCode p` with address bound `2 ^ w₀` whenever `p` runs at
  width `w₀ ≤ w` without reading `w`.
* `Cslib.WordRAM.FourRussians.expandCode_not_readsWidth_of`: preserves `¬ReadsWidth` across
  `Cslib.WordRAM.FourRussians.expandCode`.
* `Cslib.WordRAM.FourRussians.relocateEvalCode_not_readsWidth`,
  `Cslib.WordRAM.FourRussians.relocateEvalCode_execBounded`: width-independence and bounded
  relocated execution of `relocateEvalCode p`.
* `Cslib.WordRAM.FourRussians.zeroFillSliceCode_not_readsWidth`,
  `Cslib.WordRAM.FourRussians.zeroFillSliceCode_execBounded`: width-independence and exact
  memory-zeroing specification for `zeroFillSliceCode`.
-/

public section

namespace Cslib.WordRAM.FourRussians

/-! ## §1. Frontier-Bounded `ofProgramCode` -/

private theorem embedData_set_castAdd {r s : ℕ} (extra : Fin s → ℕ) (d : Data r)
    (i : Fin r) (v : ℕ) :
    (embedData extra d).set (Fin.castAdd s i) v = embedData extra (d.set i v) := by
  refine Data.ext (funext fun u => ?_) rfl
  refine Fin.addCases (fun a => ?_) (fun b => ?_) u
  · by_cases ha : a = i
    · subst ha
      simp [embedData, Data.set]
    · have hne : Fin.castAdd s a ≠ Fin.castAdd s i := fun h =>
        ha (Fin.ext (by simpa using congrArg Fin.val h))
      simp [embedData, Data.set, ha, hne]
  · have hne : Fin.natAdd r b ≠ Fin.castAdd s i := fun h => by
      have hv := congrArg Fin.val h
      simp at hv
      omega
    simp [embedData, Data.set, hne]

private theorem embedData_write_local {r s : ℕ} (extra : Fin s → ℕ) (d : Data r) (a v : ℕ) :
    (embedData extra d).write a v = embedData extra (d.write a v) := rfl

private theorem exec_seq_inv {r w L : ℕ} {c₁ c₂ : Code .standard r} {x z : Data r} {m : ℕ}
    (h : ExecBoundedExact w L (.seq c₁ c₂) x z m) :
    ∃ y n₁ n₂, m = n₁ + n₂ ∧ ExecBoundedExact w L c₁ x y n₁ ∧
      ExecBoundedExact w L c₂ y z n₂ := by
  generalize hc : Code.seq c₁ c₂ = d at h
  induction h using ExecBoundedExact.induct with
  | seq h1 h2 =>
    cases hc
    exact ⟨_, _, _, rfl, h1, h2⟩
  | skip => cases hc
  | op => cases hc
  | branch_pos => cases hc
  | branch_neg => cases hc
  | loop_exit => cases hc
  | loop_iter => cases hc
  | loopUntil_exit => cases hc
  | loopUntil_iter => cases hc

private theorem exec_seq_assoc {r w L T : ℕ} {a b c : Code .standard r} {x z : Data r}
    (h : ExecBounded w L ((a.seq b).seq c) x z T) :
    ExecBounded w L (a.seq (b.seq c)) x z T := by
  obtain ⟨m, hm, hex⟩ := h
  obtain ⟨y₂, m₁₂, m₃, rfl, h12, h3⟩ := exec_seq_inv hex
  obtain ⟨y₁, m₁, m₂, rfl, h1, h2⟩ := exec_seq_inv h12
  exact ⟨_, by omega, h1.seq (h2.seq h3)⟩

private theorem exec_seq_right {r w L T : ℕ} {a b b' : Code .standard r} {x z : Data r}
    (hf : ∀ {y T'}, ExecBounded w L b y z T' → ExecBounded w L b' y z T')
    (h : ExecBounded w L (a.seq b) x z T) : ExecBounded w L (a.seq b') x z T := by
  obtain ⟨m, hm, hex⟩ := h
  obtain ⟨y, m₁, m₂, rfl, ha, hb⟩ := exec_seq_inv hex
  obtain ⟨n, hn, hex'⟩ := hf ⟨m₂, le_rfl, hb⟩
  exact ⟨_, by omega, ha.seq hex'⟩

private theorem bin_eq {r w L : ℕ} {op : BinOp} {dst a b : Fin r} {s : Data r} {v : ℕ}
    (hev : BinOp.eval op (s.regs a) (s.regs b) = v) (hfit : Fits w v) :
    ExecBounded (B := .standard) w L (.op (.bin op dst a b)) s (s.set dst v) 1 := by
  have hb : ExecBounded (B := .standard) w L (.op (.bin op dst a b)) s
      (s.set dst (BinOp.eval op (s.regs a) (s.regs b))) 1 :=
    .bin (by
      rw [hev]
      exact hfit)
  rwa [hev] at hb

private theorem embedData_set_slot_local {r : ℕ} (a₀ b₀ c₀ a₁ b₁ c₁ : ℕ) (d : Data r) :
    ((embedData ![a₀, b₀, c₀] d).set (Fin.natAdd r 0) a₁ = embedData ![a₁, b₀, c₀] d) ∧
    ((embedData ![a₀, b₀, c₀] d).set (Fin.natAdd r 1) b₁ = embedData ![a₀, b₁, c₀] d) ∧
    ((embedData ![a₀, b₀, c₀] d).set (Fin.natAdd r 2) c₁ = embedData ![a₀, b₀, c₁] d) := by
  refine ⟨Data.ext (funext fun u => ?_) rfl, Data.ext (funext fun u => ?_) rfl,
    Data.ext (funext fun u => ?_) rfl⟩ <;>
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) u
    · have hne : ∀ k : Fin 3, Fin.castAdd 3 i ≠ Fin.natAdd r k := fun k h => by
        have hv := congrArg Fin.val h
        simp at hv
        omega
      simp [embedData, Data.set, hne]
    · fin_cases j <;> simp [embedData, Data.set, Fin.ext_iff]

private theorem op_rename_execBounded {r s w L : ℕ} {o : Op .standard r} {d d' : Data r}
    (extra : Fin s → ℕ) (hb : o.BoundedAccess L d) (he : o.eval w d = some d') :
    ExecBounded w L (.op (o.rename (Fin.castAdd s)))
      (embedData extra d) (embedData extra d') 1 := by
  have hb' : (o.rename (Fin.castAdd s)).BoundedAccess L (embedData extra d) := by
    cases o with
    | const | copy | alu => trivial
    | load _ a | store a _ => simpa [Op.rename, Op.BoundedAccess, embedData] using hb
  have he' :
      (o.rename (Fin.castAdd s)).eval w (embedData extra d) = some (embedData extra d') := by
    cases o with
    | const rD v =>
      obtain ⟨hv, rfl⟩ := Data.put_eq_some.mp he
      simp only [Op.rename, Op.eval, Data.put, hv, ↓reduceIte, embedData_set_castAdd]
    | copy rD rS =>
      obtain rfl := Option.some.inj he
      rw [Op.rename, Op.eval, embedData_regs_castAdd, embedData_set_castAdd]
    | alu f rD args =>
      obtain ⟨v, hf, hv, rfl⟩ := Op.eval_alu_eq_some.mp he
      have hcomp : (embedData extra d).regs ∘ (Fin.castAdd s ∘ args) = d.regs ∘ args := by
        ext j
        exact embedData_regs_castAdd extra d (args j)
      rw [Op.rename, Op.eval_alu, hcomp]
      change (Basis.standard.interp w f (d.regs ∘ args)).bind
        (Data.put w (embedData extra d) (Fin.castAdd s rD)) =
        some (embedData extra (d.set rD v))
      rw [hf]
      simp only [Option.bind_some, Data.put, hv, ↓reduceIte, embedData_set_castAdd]
    | load rD rA =>
      obtain rfl := Option.some.inj he
      rw [Op.rename, Op.eval, embedData_regs_castAdd, embedData_set_castAdd]
      rfl
    | store rA rS =>
      obtain rfl := Option.some.inj he
      simp only [Op.rename, Op.eval, embedData_regs_castAdd, embedData_write_local]
  exact .op hb' he'

private theorem step_pc_add_one_bounded {r_p w L pc out : ℕ} (d : Data r_p)
    (h1 : Fits w (1 : ℕ)) (ht : Fits w (pc + 1)) :
    ExecBounded w L (.seq (.op (.const (B := .standard) (Fin.natAdd r_p 2) 1))
        (.op (Op.bin .add (Fin.natAdd r_p 0) (Fin.natAdd r_p 0) (Fin.natAdd r_p 2))))
      (embedData ![pc, 0, out] d) (embedData ![pc + 1, 0, 1] d) 2 := by
  let rPc : Fin (r_p + 3) := Fin.natAdd r_p 0
  let rOut : Fin (r_p + 3) := Fin.natAdd r_p 2
  have h1s : ExecBounded (B := .standard) w L (.op (.const rOut 1))
      (embedData ![pc, 0, out] d) (embedData ![pc, 0, 1] d) 1 := by
    rw [← (embedData_set_slot_local pc 0 out pc 0 1 d).2.2]
    exact .const h1
  have h2s : ExecBounded (B := .standard) w L (.op (Op.bin .add rPc rPc rOut))
      (embedData ![pc, 0, 1] d) (embedData ![pc + 1, 0, 1] d) 1 := by
    have hev : BinOp.eval .add ((embedData ![pc, 0, 1] d).regs rPc)
        ((embedData ![pc, 0, 1] d).regs rOut) = pc + 1 := by
      simp [BinOp.eval, rPc, rOut, embedData]
    rw [← (embedData_set_slot_local pc 0 1 (pc + 1) 0 1 d).1]
    have hfit : Fits w (BinOp.eval .add ((embedData ![pc, 0, 1] d).regs rPc)
        ((embedData ![pc, 0, 1] d).regs rOut)) := hev ▸ ht
    simpa only [hev] using ExecBounded.bin (w := w) (L := L) hfit
  exact h1s.seq h2s

private theorem cond_rename_embedData {r s : ℕ} (extra : Fin s → ℕ) (c : Cond r) (d : Data r) :
    (c.rename (Fin.castAdd s)).Holds (embedData extra d) ↔ c.Holds d := by
  cases c <;> simp [Cond.rename, Cond.Holds, embedData_regs_castAdd]

private theorem dispatchInstr_next_execBounded {r_p w₀ w : ℕ} {p : Program .standard r_p}
    (hw0 : w₀ ≤ w) (hw : 1 ≤ w) (hlen : Fits w p.length) {pc out : ℕ} {d : Data r_p}
    {s' : State r_p} {i : Instr .standard r_p} (hd0 : d.Bounded w₀) (hp : p[pc]? = some i)
    (hnw : ¬i.ReadsWidth) (hs' : step w₀ p ⟨pc, d⟩ = .next s') (hpc' : s'.pc < p.length) :
    ∃ out', ExecBounded w (2 ^ w₀) (dispatchInstr i) (embedData ![pc, 0, out] d)
      (embedData ![s'.pc, 0, out'] s'.data) 4 ∧ s'.data.Bounded w₀ := by
  have h1 : Fits w (1 : ℕ) := Nat.one_lt_two_pow_iff.mpr (by omega)
  have ht : Fits w s'.pc := hpc'.trans hlen
  cases i with
  | op o =>
    simp only [step, hp] at hs'
    cases ho : o.eval w₀ d with
    | none => simp [ho] at hs'
    | some d' =>
      simp only [ho, Outcome.next.injEq] at hs'
      subst hs'
      have hba : o.BoundedAccess (2 ^ w₀) d := by
        cases o with
        | const | copy | alu => trivial
        | load _ a | store a _ => exact hd0.1 a
      have hoW : o.eval w d = some d' := Op.eval_mono_width hnw ho hw0
      have hstep := (op_rename_execBounded ![pc, 0, out] hba hoW).seq
        (step_pc_add_one_bounded d' h1 ht)
      exact ⟨1, ExecBounded.mono hstep (by omega), hd0.op ho⟩
  | jump t =>
    simp only [step, hp, Outcome.next.injEq] at hs'
    subst hs'
    have hconst : ExecBounded (B := .standard) w (2 ^ w₀)
        (.op (.const (Fin.natAdd r_p 0) t))
        (embedData ![pc, 0, out] d) (embedData ![t, 0, out] d) 1 := by
      rw [← (embedData_set_slot_local pc 0 out t 0 out d).1]
      exact .const ht
    exact ⟨out, ExecBounded.mono hconst (by omega), hd0⟩
  | branch c t =>
    simp only [step, hp, Outcome.next.injEq] at hs'
    by_cases hc : c.Holds d
    · simp only [hc, ↓reduceIte] at hs'
      subst hs'
      have hpos : ExecBounded (B := .standard) w (2 ^ w₀) (.op (.const (Fin.natAdd r_p 0) t))
          (embedData ![pc, 0, out] d) (embedData ![t, 0, out] d) 1 := by
        rw [← (embedData_set_slot_local pc 0 out t 0 out d).1]
        exact .const ht
      exact ⟨out, ExecBounded.mono (.branch_pos ((cond_rename_embedData _ c d).mpr hc) hpos)
        (by omega), hd0⟩
    · simp only [hc, ↓reduceIte] at hs'
      subst hs'
      have hneg := step_pc_add_one_bounded (L := 2 ^ w₀) (out := out) d h1 ht
      exact ⟨1, ExecBounded.mono (.branch_neg (mt (cond_rename_embedData _ c d).mp hc) hneg)
        (by omega), hd0⟩
  | halt | rand => simp [step, hp] at hs'

private theorem dispatchInstr_halt_execBounded {r_p w₀ w : ℕ} {p : Program .standard r_p}
    (hw : 1 ≤ w) (hw0 : w₀ ≤ w) {pc out : ℕ} {d : Data r_p} {v : ℕ} {i : Instr .standard r_p}
    (hd0 : d.Bounded w₀) (hp : p[pc]? = some i) (hhalt : step w₀ p ⟨pc, d⟩ = .halt v) :
    ExecBounded w (2 ^ w₀) (dispatchInstr i) (embedData ![pc, 0, out] d)
      (embedData ![0, 1, v] d) 4 ∧ Fits w v := by
  have h1 : Fits w (1 : ℕ) := Nat.one_lt_two_pow_iff.mpr (by omega)
  cases i with
  | op o =>
    simp only [step, hp] at hhalt
    cases ho : o.eval w₀ d <;> simp [ho] at hhalt
  | jump | branch | rand => simp [step, hp] at hhalt
  | halt rOut =>
    simp only [step, hp, Outcome.halt.injEq] at hhalt
    subst hhalt
    have hcopy : ExecBounded (B := .standard) w (2 ^ w₀)
        (.op (.copy (Fin.natAdd r_p 2) (Fin.castAdd 3 rOut)))
        (embedData ![pc, 0, out] d) (embedData ![pc, 0, d.regs rOut] d) 1 := by
      have hc : ExecBounded (B := .standard) w (2 ^ w₀)
          (.op (.copy (Fin.natAdd r_p 2) (Fin.castAdd 3 rOut)))
          (embedData ![pc, 0, out] d)
          ((embedData ![pc, 0, out] d).set (Fin.natAdd r_p 2)
            ((embedData ![pc, 0, out] d).regs (Fin.castAdd 3 rOut))) 1 := .copy
      rw [embedData_regs_castAdd, (embedData_set_slot_local pc 0 out pc 0 (d.regs rOut) d).2.2]
        at hc
      exact hc
    have hpc0 : ExecBounded (B := .standard) w (2 ^ w₀)
        (.op (.const (Fin.natAdd r_p 0) 0))
        (embedData ![pc, 0, d.regs rOut] d) (embedData ![0, 0, d.regs rOut] d) 1 := by
      rw [← (embedData_set_slot_local pc 0 (d.regs rOut) 0 0 (d.regs rOut) d).1]
      exact .const (fits_zero w)
    have hh1 : ExecBounded (B := .standard) w (2 ^ w₀)
        (.op (.const (Fin.natAdd r_p 1) 1))
        (embedData ![0, 0, d.regs rOut] d) (embedData ![0, 1, d.regs rOut] d) 1 := by
      rw [← (embedData_set_slot_local 0 0 (d.regs rOut) 0 1 (d.regs rOut) d).2.1]
      exact .const h1
    exact ⟨ExecBounded.mono (hcopy.seq (hpc0.seq hh1)) (by omega), (hd0.1 rOut).mono hw0⟩

private theorem dispatchList_execBounded {r_p w L : ℕ} {P : ℕ → Prop} {p : Program .standard r_p}
    (hlen : Fits w p.length)
    (k : ℕ) (l : List (Instr .standard r_p)) (hl : p.drop k = l)
    {pc out pc' halt' : ℕ} {d d' : Data r_p} (hk : k ≤ pc) (hpc : pc < k + l.length)
    (hstep : ∀ i, l[pc - k]? = some i → ∀ out₀,
      ∃ out', P out' ∧
        ExecBounded w L (dispatchInstr i) (embedData ![pc, 0, out₀] d)
          (embedData ![pc', halt', out'] d') 4) :
    ∃ out', P out' ∧
      ExecBounded w L (dispatchList k l) (embedData ![pc, 0, out] d)
        (embedData ![pc', halt', out'] d') (2 * (pc - k) + 7) := by
  induction l generalizing k out with
  | nil =>
    simp at hpc
    omega
  | cons i rest ih =>
    cases rest with
    | nil =>
      have heq : pc = k := by
        simp at hpc
        omega
      subst heq
      obtain ⟨out', hP, hbody⟩ := hstep i (by simp) out
      exact ⟨out', hP, ExecBounded.mono hbody (by omega)⟩
    | cons j tail =>
      have hkfit : Fits w k := by
        have hdrop : (i :: j :: tail).length = p.length - k := by
          rw [← hl, List.length_drop]
        have hpos : 0 < (i :: j :: tail).length := by simp
        exact (by omega : k < p.length).trans hlen
      have hconst : ExecBounded (B := .standard) w L (.op (.const (Fin.natAdd r_p 2) k))
          (embedData ![pc, 0, out] d) (embedData ![pc, 0, k] d) 1 := by
        rw [← (embedData_set_slot_local pc 0 out pc 0 k d).2.2]
        exact .const hkfit
      by_cases hlt : k < pc
      · have hcond : (Cond.lt (Fin.natAdd r_p 2) (Fin.natAdd r_p 0)).Holds
            (embedData ![pc, 0, k] d) := by
          simp [Cond.Holds, embedData, hlt]
        have hl' : p.drop (k + 1) = j :: tail := by
          have := congrArg (List.drop 1) hl
          simpa [List.drop_drop, Nat.add_comm] using this
        obtain ⟨out', hP, hrec⟩ := ih (k + 1) hl' (out := k) (by omega)
          (by
            simp only [List.length_cons] at hpc ⊢
            omega) fun instr hi out₀ =>
            hstep instr (by
              have hsub : pc - k = (pc - (k + 1)) + 1 := by omega
              simpa [hsub] using hi) out₀
        refine ⟨out', hP, ExecBounded.mono (hconst.seq (.branch_pos hcond hrec)) ?_⟩
        omega
      · have heq : pc = k := by omega
        subst heq
        have hcond : ¬(Cond.lt (Fin.natAdd r_p 2) (Fin.natAdd r_p 0)).Holds
            (embedData ![pc, 0, pc] d) := by
          simp [Cond.Holds, embedData]
        obtain ⟨out', hP, hbody⟩ := hstep i (by simp) pc
        exact ⟨out', hP, ExecBounded.mono (hconst.seq (.branch_neg hcond hbody)) (by omega)⟩

private theorem runs_succ_exists {B : Basis} {r_p w m : ℕ} {p : Program B r_p} {s u : State r_p}
    (hr : Runs w p s u (m + 1)) : ∃ s', Next w p s s' ∧ Runs w p s' u m := by
  generalize hn : m + 1 = n at hr
  induction hr using Relation.RelatesInSteps.head_induction_on with
  | hrefl => cases hn
  | @hhead s₀ s₁ n₀ h1 h2 _ =>
    cases hn
    exact ⟨s₁, h1, h2⟩

private theorem dispatch_cond_false {r_p : ℕ} (pc out : ℕ) (d : Data r_p) :
    ¬(Cond.lt (Fin.natAdd r_p 0) (Fin.natAdd r_p 1)).Holds (embedData ![pc, 0, out] d) := by
  simp [Cond.Holds, embedData]

private theorem ofProgramCode_loop_bounded {r_p w₀ w v : ℕ} {p : Program .standard r_p}
    (hnw : ¬p.ReadsWidth) (hw0 : w₀ ≤ w) (hw : 1 ≤ w) (hlen : Fits w p.length) :
    ∀ m (s u : State r_p) (out : ℕ), s.data.Bounded w₀ → s.pc < p.length →
      Runs w₀ p s u m → step w₀ p u = .halt v →
      ∃ y, ExecBounded w (2 ^ w₀) (ofProgramCode p) (embedData ![s.pc, 0, out] s.data) y
        ((2 * p.length + 7) * (m + 1) + 2) ∧ y.regs ⟨r_p + 2, by omega⟩ = v ∧
        ∀ j : Fin 3, Fits w (y.regs ⟨r_p + j.val, by omega⟩)
  | 0, s, u, out, hd0, hpc, hr, hhalt => by
    cases hr
    have hp : p[s.pc]? = some p[s.pc] := List.getElem?_eq_some_iff.mpr ⟨hpc, rfl⟩
    have hhalt_bd := dispatchInstr_halt_execBounded (out := out) hw hw0 hd0 hp hhalt
    obtain ⟨out'', hv_eq, hbody⟩ := dispatchList_execBounded (P := (· = v)) hlen 0 p (by simp)
      (pc := s.pc) (out := out) (pc' := 0) (halt' := 1) (d := s.data) (d' := s.data)
      (Nat.zero_le _) (by simpa using hpc) fun x hx out₀ => by
      rw [Nat.sub_zero, hp, Option.some.injEq] at hx
      subst hx
      exact ⟨v, rfl, (dispatchInstr_halt_execBounded (out := out₀) hw hw0 hd0 hp hhalt).1⟩
    have hlt : (Cond.lt (Fin.natAdd r_p 0) (Fin.natAdd r_p 1)).Holds
        (embedData ![0, 1, out''] s.data) := by simp [Cond.Holds, embedData]
    have h1 : Fits w (1 : ℕ) := Nat.one_lt_two_pow_iff.mpr (by omega)
    refine ⟨embedData ![0, 1, out''] s.data,
      ExecBounded.mono (Program.ExecWithin.loopUntil_iter (dispatch_cond_false s.pc out s.data)
        hbody (Program.ExecWithin.loopUntil_exit hlt)) (by omega),
      by
        change (embedData ![0, 1, out''] s.data).regs (Fin.natAdd r_p 2) = v
        simp [embedData, hv_eq],
      fun j => ?_⟩
    change Fits w ((embedData ![0, 1, out''] s.data).regs (Fin.natAdd r_p j))
    fin_cases j
    · simp [embedData]
    · simpa [embedData] using h1
    · rw [hv_eq]
      simpa [embedData] using hhalt_bd.2
  | m + 1, s, u, out, hd0, hpc, hr, hhalt => by
    obtain ⟨s', hstep, hrest⟩ := runs_succ_exists hr
    have hpc' : s'.pc < p.length := pc_lt_of_exec hrest hhalt
    have hp : p[s.pc]? = some p[s.pc] := List.getElem?_eq_some_iff.mpr ⟨hpc, rfl⟩
    have hi_nw : ¬p[s.pc].ReadsWidth := fun hrw => hnw ⟨p[s.pc], List.mem_of_getElem? hp, hrw⟩
    obtain ⟨out0, hex0, hd0'⟩ :=
      dispatchInstr_next_execBounded (out := out) hw0 hw hlen hd0 hp hi_nw hstep hpc'
    obtain ⟨out'', -, hbody⟩ := dispatchList_execBounded (P := fun _ => True) hlen 0 p (by simp)
      (pc := s.pc) (out := out) (pc' := s'.pc) (halt' := 0) (d := s.data) (d' := s'.data)
      (Nat.zero_le _) (by simpa using hpc) fun x hx out₀ => by
      rw [Nat.sub_zero, hp, Option.some.injEq] at hx
      subst hx
      obtain ⟨out', hex', _⟩ :=
        dispatchInstr_next_execBounded (out := out₀) hw0 hw hlen hd0 hp hi_nw hstep hpc'
      exact ⟨out', trivial, hex'⟩
    obtain ⟨y, hy, hv, hfit⟩ := ofProgramCode_loop_bounded hnw hw0 hw hlen m s' u out''
      hd0' hpc' hrest hhalt
    refine ⟨y, ExecBounded.mono (Program.ExecWithin.loopUntil_iter
      (dispatch_cond_false s.pc out s.data) hbody hy) ?_, hv, hfit⟩
    have hle : 2 * (s.pc - 0) + 7 ≤ 2 * p.length + 5 := by omega
    nlinarith

/-- Frontier-bounded execution of `ofProgramCode p` with address bound `2 ^ w₀` when `p` runs at
word width `w₀ ≤ w` without reading the word size. -/
theorem ofProgramCode_execBounded {r_p w₀ w v t : ℕ} {p : Program .standard r_p}
    (hnw : ¬p.ReadsWidth) (hw0 : w₀ ≤ w) (hlen : Fits w p.length)
    {d : Data r_p} (hd0 : d.Bounded w₀) (he : Executes w₀ p ⟨0, d⟩ v t) :
    ∃ y, ExecBounded w (2 ^ w₀) (ofProgramCode p) (embedData ![0, 0, 0] d) y
        ((2 * p.length + 7) * t + 2) ∧
      (∀ a, 2 ^ w₀ ≤ a → y.mem a = d.mem a) ∧
      y.regs ⟨r_p + 2, by omega⟩ = v ∧ ∀ j : Fin 3, Fits w (y.regs ⟨r_p + j.val, by omega⟩) := by
  obtain ⟨u, m, hr, hhalt, rfl⟩ := he
  have hpc0 : (0 : ℕ) < p.length := pc_lt_of_exec hr hhalt
  have hw : 1 ≤ w := by
    rcases Nat.eq_zero_or_pos w with rfl | hw
    · exfalso
      have : p.length < 2 ^ 0 := hlen
      omega
    · exact hw
  obtain ⟨y, hy, hv, hfit⟩ := ofProgramCode_loop_bounded hnw hw0 hw hlen m ⟨0, d⟩ u 0
    hd0 hpc0 hr hhalt
  refine ⟨y, hy, fun a ha => ?_, hv, hfit⟩
  obtain ⟨_, _, hex⟩ := hy
  exact hex.mem_eq_of_ge ha

/-! ## §2. Scratch-Relocated Evaluation (`relocateEvalCode`) -/

/-- Relocate `.load` and `.store` operations of `ofProgramCode p` by adding register `rScrBase`
(`r_p + 3`), using `rAddr` (`r_p + 4`, kept `0` on entry and exit) as scratch address register. -/
@[expose] def relocateEvalOp (r_p : ℕ) : Op .standard (r_p + 3) → Code .standard (r_p + 5)
  | .load d a =>
    let lift := Fin.castAdd 2
    let rScrBase : Fin (r_p + 5) := ⟨r_p + 3, by omega⟩
    let rAddr : Fin (r_p + 5) := ⟨r_p + 4, by omega⟩
    .seq (.op (.bin .add rAddr rScrBase (lift a)))
      (.seq (.op (.load (lift d) rAddr)) (.op (.const rAddr 0)))
  | .store a s =>
    let lift := Fin.castAdd 2
    let rScrBase : Fin (r_p + 5) := ⟨r_p + 3, by omega⟩
    let rAddr : Fin (r_p + 5) := ⟨r_p + 4, by omega⟩
    .seq (.op (.bin .add rAddr rScrBase (lift a)))
      (.seq (.op (.store rAddr (lift s))) (.op (.const rAddr 0)))
  | o => .op (o.rename (Fin.castAdd 2))

/-- Structured Word-RAM evaluation wrapper that runs `ofProgramCode p` inside caller memory
slice `[rScrBase, rScrBase + 2 ^ w₀)` without modifying memory outside that slice. -/
def relocateEvalCode {r_p : ℕ} (p : Program .standard r_p) : Code .standard (r_p + 5) :=
  expandCode (relocateEvalOp r_p) (Fin.castAdd 2) (ofProgramCode p)

private theorem relocateEvalOp_not_readsWidth {r_p : ℕ} {o : Op .standard (r_p + 3)}
    (ho : ¬o.ReadsWidth) : ¬(relocateEvalOp r_p o).ReadsWidth := by
  cases o with
  | load | store => simp [relocateEvalOp, Code.ReadsWidth, Op.ReadsWidth, Op.bin]
  | const | copy => simp [relocateEvalOp, Code.ReadsWidth, Op.ReadsWidth, Op.rename]
  | alu => exact ho

/-- Preserve `¬ReadsWidth` across `expandCode` whenever `compileOp` preserves it. -/
theorem expandCode_not_readsWidth_of {B B' : Basis} {r r' : ℕ}
    {compileOp : Op B r → Code B' r'} {liftReg : Fin r → Fin r'} {c : Code B r}
    (hc : ¬c.ReadsWidth) (hOp : ∀ o, ¬o.ReadsWidth → ¬(compileOp o).ReadsWidth) :
    ¬(expandCode compileOp liftReg c).ReadsWidth := by
  induction c with
  | skip | rand => exact id
  | op o => exact hOp o hc
  | seq _ _ ih1 ih2 => exact not_or.mpr ⟨ih1 (fun h => hc (Or.inl h)), ih2 (fun h => hc (Or.inr h))⟩
  | branch _ _ _ ih1 ih2 =>
    exact not_or.mpr ⟨ih1 (fun h => hc (Or.inl h)), ih2 (fun h => hc (Or.inr h))⟩
  | loop _ _ ih | loopUntil _ _ ih => exact ih hc

theorem relocateEvalCode_not_readsWidth {r_p : ℕ} {p : Program .standard r_p}
    (hp : ¬p.ReadsWidth) : ¬(relocateEvalCode p).ReadsWidth :=
  expandCode_not_readsWidth_of (ofProgramCode_not_readsWidth hp) fun _ =>
    relocateEvalOp_not_readsWidth

private def relocEvalEmb {r_p : ℕ} (scrBase len : ℕ) (baseMem : ℕ → ℕ)
    (u : Data (r_p + 3)) : Data (r_p + 5) :=
  { embedData ![scrBase, 0] u with
    mem := fun a => if scrBase ≤ a ∧ a < scrBase + len then u.mem (a - scrBase) else baseMem a }

private theorem relocEvalEmb_set_regs {r_p : ℕ} (scrBase len : ℕ) (baseMem : ℕ → ℕ)
    (u : Data (r_p + 3)) (d : Fin (r_p + 3)) (v : ℕ) :
    (relocEvalEmb scrBase len baseMem u).set (Fin.castAdd 2 d) v =
      relocEvalEmb scrBase len baseMem (u.set d v) := by
  refine Data.ext (funext fun x => ?_) rfl
  by_cases hx : x.val < r_p + 3
  · have hcast : x = Fin.castAdd 2 ⟨x.val, hx⟩ := Fin.ext rfl
    rw [hcast]
    by_cases hi : (⟨x.val, hx⟩ : Fin (r_p + 3)) = d
    · have hxd : Fin.castAdd 2 (⟨x.val, hx⟩ : Fin (r_p + 3)) = Fin.castAdd 2 d :=
        congrArg (Fin.castAdd 2) hi
      rw [hxd, Data.set_regs, Function.update_self]
      dsimp only [relocEvalEmb]
      rw [embedData_regs_castAdd, Data.set_regs, Function.update_self]
    · have hne : Fin.castAdd 2 (⟨x.val, hx⟩ : Fin (r_p + 3)) ≠ Fin.castAdd 2 d := fun h =>
        hi (Fin.ext (by simpa using congrArg Fin.val h))
      rw [Data.set_regs, Function.update_of_ne hne]
      dsimp only [relocEvalEmb]
      rw [embedData_regs_castAdd, embedData_regs_castAdd, Data.set_regs, Function.update_of_ne hi]
  · have hne : x ≠ Fin.castAdd 2 d := fun h => by
      have hv := congrArg Fin.val h
      simp at hv
      omega
    rw [Data.set_regs, Function.update_of_ne hne]
    have hx' : x = Fin.natAdd (r_p + 3) (⟨x.val - (r_p + 3), by omega⟩ : Fin 2) :=
      Fin.ext (by
        simp
        omega)
    rw [hx']
    dsimp only [relocEvalEmb]
    rw [embedData_regs_natAdd, embedData_regs_natAdd]

private theorem relocEval_addr_step {r_p w L scrBase len : ℕ} (baseMem : ℕ → ℕ)
    (u : Data (r_p + 3)) (a : Fin (r_p + 3)) (hfit : Fits w (scrBase + u.regs a)) :
    let lift := Fin.castAdd 2
    let rScrBase : Fin (r_p + 5) := ⟨r_p + 3, by omega⟩
    let rAddr : Fin (r_p + 5) := ⟨r_p + 4, by omega⟩
    ExecBounded (B := .standard) w L (.op (.bin .add rAddr rScrBase (lift a)))
      (relocEvalEmb scrBase len baseMem u)
      ((relocEvalEmb scrBase len baseMem u).set rAddr (scrBase + u.regs a)) 1 := by
  have hev : BinOp.eval .add ((relocEvalEmb scrBase len baseMem u).regs ⟨r_p + 3, by omega⟩)
      ((relocEvalEmb scrBase len baseMem u).regs (Fin.castAdd 2 a)) = scrBase + u.regs a := by
    have h0 : (⟨r_p + 3, by omega⟩ : Fin (r_p + 5)) = Fin.natAdd (r_p + 3) (0 : Fin 2) :=
      Fin.ext rfl
    rw [h0]
    simp [BinOp.eval, relocEvalEmb, embedData]
  exact bin_eq hev hfit

private theorem relocEval_load_execBounded {r_p w L scrBase len : ℕ} (baseMem : ℕ → ℕ)
    (u : Data (r_p + 3)) (d a : Fin (r_p + 3)) (ha : u.regs a < len)
    (hbound : scrBase + len ≤ L) (hfit : Fits w (scrBase + u.regs a)) :
    ExecBounded w L (relocateEvalOp r_p (.load d a)) (relocEvalEmb scrBase len baseMem u)
      (relocEvalEmb scrBase len baseMem (u.set d (u.mem (u.regs a)))) 3 := by
  let lift : Fin (r_p + 3) → Fin (r_p + 5) := Fin.castAdd 2
  let rAddr : Fin (r_p + 5) := ⟨r_p + 4, by omega⟩
  let s1 := (relocEvalEmb scrBase len baseMem u).set rAddr (scrBase + u.regs a)
  have h1 := relocEval_addr_step (L := L) (len := len) baseMem u a hfit
  have hs1_addr : s1.regs rAddr = scrBase + u.regs a := by simp [s1, Data.set]
  have hlt : s1.regs rAddr < L := by
    rw [hs1_addr]
    omega
  have hmem : s1.mem (s1.regs rAddr) = u.mem (u.regs a) := by
    rw [hs1_addr]
    simp [s1, relocEvalEmb, ha]
  have h2 : ExecBounded (B := .standard) w L (.op (.load (lift d) rAddr)) s1
      (s1.set (lift d) (u.mem (u.regs a))) 1 := by
    rw [← hmem]
    exact .load hlt
  have hne : lift d ≠ rAddr := fun h => by
    have hv := congrArg Fin.val h
    simp [lift, rAddr] at hv
    omega
  have h3 : ExecBounded (B := .standard) w L (.op (.const rAddr 0))
      (s1.set (lift d) (u.mem (u.regs a)))
      (relocEvalEmb scrBase len baseMem (u.set d (u.mem (u.regs a)))) 1 := by
    have heq : ((s1.set (lift d) (u.mem (u.regs a))).set rAddr 0) =
        relocEvalEmb scrBase len baseMem (u.set d (u.mem (u.regs a))) := by
      rw [← relocEvalEmb_set_regs, Data.set, Data.set, Function.update_comm hne]
      refine Data.ext (funext fun reg => ?_) rfl
      have hrAddr : rAddr = Fin.natAdd (r_p + 3) (1 : Fin 2) := Fin.ext (by simp [rAddr])
      dsimp only [s1, Data.set]
      by_cases hr : reg = rAddr
      · subst hr
        rw [Function.update_of_ne hne.symm, Function.update_of_ne hne.symm, Function.update_self]
        dsimp only [relocEvalEmb]
        rw [hrAddr, embedData_regs_natAdd]
        rfl
      · dsimp only [lift]
        by_cases hd : reg = Fin.castAdd 2 d
        · subst hd
          simp [Function.update_self]
        · update_simp [lift]
    rw [← heq]
    exact .const (fits_zero w)
  exact h1.seq (h2.seq h3)

private theorem relocEval_store_execBounded {r_p w L scrBase len : ℕ} (baseMem : ℕ → ℕ)
    (u : Data (r_p + 3)) (a s : Fin (r_p + 3)) (ha : u.regs a < len)
    (hbound : scrBase + len ≤ L) (hfit : Fits w (scrBase + u.regs a)) :
    ExecBounded w L (relocateEvalOp r_p (.store a s)) (relocEvalEmb scrBase len baseMem u)
      (relocEvalEmb scrBase len baseMem (u.write (u.regs a) (u.regs s))) 3 := by
  let lift : Fin (r_p + 3) → Fin (r_p + 5) := Fin.castAdd 2
  let rAddr : Fin (r_p + 5) := ⟨r_p + 4, by omega⟩
  let s1 := (relocEvalEmb scrBase len baseMem u).set rAddr (scrBase + u.regs a)
  have h1 := relocEval_addr_step (L := L) (len := len) baseMem u a hfit
  have hs1_addr : s1.regs rAddr = scrBase + u.regs a := by simp [s1, Data.set]
  have hs1_s : s1.regs (lift s) = u.regs s := by
    have hne : lift s ≠ rAddr := fun h => by
      have hv := congrArg Fin.val h
      simp [lift, rAddr] at hv
      omega
    rw [Data.set_regs, Function.update_of_ne hne]
    dsimp only [relocEvalEmb, lift]
    rw [embedData_regs_castAdd]
  have h2 : ExecBounded (B := .standard) w L (.op (.store rAddr (lift s))) s1
      (s1.write (scrBase + u.regs a) (u.regs s)) 1 := by
    rw [← hs1_addr, ← hs1_s]
    exact .store (by
      rw [hs1_addr]
      omega)
  have h3 : ExecBounded (B := .standard) w L (.op (.const rAddr 0))
      (s1.write (scrBase + u.regs a) (u.regs s))
      (relocEvalEmb scrBase len baseMem (u.write (u.regs a) (u.regs s))) 1 := by
    have heq : ((s1.write (scrBase + u.regs a) (u.regs s)).set rAddr 0) =
        relocEvalEmb scrBase len baseMem (u.write (u.regs a) (u.regs s)) := by
      refine Data.ext (funext fun reg => ?_) ?_
      · have hrAddr : rAddr = Fin.natAdd (r_p + 3) (1 : Fin 2) := Fin.ext (by simp [rAddr])
        dsimp only [s1, Data.write, Data.set]
        by_cases hr : reg = rAddr
        · subst hr
          rw [Function.update_self]
          dsimp only [relocEvalEmb]
          rw [hrAddr, embedData_regs_natAdd]
          rfl
        · rw [Function.update_of_ne hr, Function.update_of_ne hr]
          rfl
      · ext b
        by_cases hb : b = scrBase + u.regs a
        · subst hb
          simp [s1, Data.write, relocEvalEmb, ha]
        · simp only [Data.write, Data.set, s1, relocEvalEmb]
          rw [Function.update_of_ne hb]
          split_ifs with h1
          · have hne : b - scrBase ≠ u.regs a := fun h => hb (by omega)
            simp [Function.update_of_ne hne]
          · rfl
    rw [← heq]
    exact .const (fits_zero w)
  exact h1.seq (h2.seq h3)

private theorem relocEvalOp_execBounded {r_p w L scrBase len : ℕ} (baseMem : ℕ → ℕ)
    (hbound : scrBase + len ≤ L) (hfit : Fits w (scrBase + len))
    (o : Op .standard (r_p + 3)) (u u' : Data (r_p + 3))
    (hb : o.BoundedAccess len u) (ho : o.eval w u = some u') :
    ExecBounded w L (relocateEvalOp r_p o)
      (relocEvalEmb scrBase len baseMem u) (relocEvalEmb scrBase len baseMem u') 3 := by
  cases o with
  | load d a =>
    obtain rfl := Option.some.inj ho
    have ha : u.regs a < len := hb
    exact relocEval_load_execBounded baseMem u d a ha hbound
      ((Nat.add_lt_add_left ha _).trans hfit)
  | store a s =>
    obtain rfl := Option.some.inj ho
    have ha : u.regs a < len := hb
    exact relocEval_store_execBounded baseMem u a s ha hbound
      ((Nat.add_lt_add_left ha _).trans hfit)
  | const d v =>
    obtain ⟨hv, rfl⟩ := Data.put_eq_some.mp ho
    have hc : ExecBounded (B := .standard) w L (.op (.const (Fin.castAdd 2 d) v))
        (relocEvalEmb scrBase len baseMem u)
        (relocEvalEmb scrBase len baseMem (u.set d v)) 1 := by
      rw [← relocEvalEmb_set_regs]
      exact .const hv
    exact hc.mono (by omega)
  | copy d s =>
    obtain rfl := Option.some.inj ho
    have hc : ExecBounded (B := .standard) w L (.op (.copy (Fin.castAdd 2 d) (Fin.castAdd 2 s)))
        (relocEvalEmb scrBase len baseMem u)
        (relocEvalEmb scrBase len baseMem (u.set d (u.regs s))) 1 := by
      have hcp : ExecBounded (B := .standard) w L
          (.op (.copy (Fin.castAdd 2 d) (Fin.castAdd 2 s)))
          (relocEvalEmb scrBase len baseMem u)
          ((relocEvalEmb scrBase len baseMem u).set (Fin.castAdd 2 d)
            ((relocEvalEmb scrBase len baseMem u).regs (Fin.castAdd 2 s))) 1 := .copy
      have hreg : (relocEvalEmb scrBase len baseMem u).regs (Fin.castAdd 2 s) = u.regs s := by
        simp [relocEvalEmb, embedData]
      rw [hreg, relocEvalEmb_set_regs] at hcp
      exact hcp
    exact hc.mono (by omega)
  | alu f d args =>
    obtain ⟨v, hf, hv, rfl⟩ := Op.eval_alu_eq_some.mp ho
    have hcomp : (relocEvalEmb scrBase len baseMem u).regs ∘ (Fin.castAdd 2 ∘ args) =
        u.regs ∘ args := by
      ext j
      dsimp only [Function.comp_apply]
      simp [relocEvalEmb, embedData]
    have ha : ExecBounded (B := .standard) w L
        (.op (.alu f (Fin.castAdd 2 d) (Fin.castAdd 2 ∘ args)))
        (relocEvalEmb scrBase len baseMem u)
        (relocEvalEmb scrBase len baseMem (u.set d v)) 1 := by
      rw [← relocEvalEmb_set_regs]
      exact .alu (by
        rw [hcomp]
        exact hf) hv
    exact ha.mono (by omega)

/-- Run `relocateEvalCode p` on caller memory `baseMem` with `[scrBase, scrBase + 2 ^ w₀)`
initialized to `d.mem`. Only addresses inside `[scrBase, scrBase + 2 ^ w₀)` may be modified. -/
theorem relocateEvalCode_execBounded {r_p w₀ w L scrBase v t : ℕ} {p : Program .standard r_p}
    (hnw : ¬p.ReadsWidth) (hw0 : w₀ ≤ w) (hlen : Fits w p.length)
    (hbound : scrBase + 2 ^ w₀ ≤ L) (hfit : Fits w (scrBase + 2 ^ w₀))
    {d : Data r_p} (hd0 : d.Bounded w₀) (baseMem : ℕ → ℕ)
    (hmem : ∀ a < 2 ^ w₀, baseMem (scrBase + a) = d.mem a)
    (he : Executes w₀ p ⟨0, d⟩ v t) :
    ∃ y, ExecBounded w L (relocateEvalCode p)
        { embedData ![scrBase, 0] (embedData ![0, 0, 0] d) with mem := baseMem } y
        (3 * ((2 * p.length + 7) * t + 2)) ∧
      (∀ a, a < scrBase ∨ scrBase + 2 ^ w₀ ≤ a → y.mem a = baseMem a) ∧
      y.regs ⟨r_p + 2, by omega⟩ = v ∧ y.regs ⟨r_p + 3, by omega⟩ = scrBase ∧
      y.regs ⟨r_p + 4, by omega⟩ = 0 ∧ ∀ j : Fin 5, Fits w (y.regs ⟨r_p + j.val, by omega⟩) := by
  obtain ⟨u, hex, _, hv, hufit⟩ := ofProgramCode_execBounded hnw hw0 hlen hd0 he
  have hcond : ∀ (c : Cond (r_p + 3)) (z : Data (r_p + 3)),
      (c.rename (Fin.castAdd 2)).Holds (relocEvalEmb scrBase (2 ^ w₀) baseMem z) ↔ c.Holds z :=
    fun c z => by cases c <;> simp [Cond.rename, Cond.Holds, relocEvalEmb, embedData]
  have hy := expandCode_execBounded (relocEvalEmb scrBase (2 ^ w₀) baseMem)
    (by omega : 1 ≤ 3) hcond (relocEvalOp_execBounded baseMem hbound hfit) hex
  have hinit : relocEvalEmb scrBase (2 ^ w₀) baseMem (embedData ![0, 0, 0] d) =
      { embedData ![scrBase, 0] (embedData ![0, 0, 0] d) with mem := baseMem } := by
    refine Data.ext rfl (funext fun a => ?_)
    dsimp only [relocEvalEmb]
    split_ifs with ha
    · have := hmem (a - scrBase) (by omega)
      simpa [embedData, Nat.add_sub_cancel' ha.1] using this.symm
    · rfl
  rw [hinit] at hy
  refine ⟨relocEvalEmb scrBase (2 ^ w₀) baseMem u, hy, fun a ha => ?_, ?_, ?_, ?_, fun j => ?_⟩
  · have hna : ¬(scrBase ≤ a ∧ a < scrBase + 2 ^ w₀) := by omega
    simp [relocEvalEmb, hna]
  · change (relocEvalEmb scrBase (2 ^ w₀) baseMem u).regs (Fin.castAdd 2 ⟨r_p + 2, by omega⟩) = v
    dsimp only [relocEvalEmb]
    rw [embedData_regs_castAdd]
    exact hv
  · change (relocEvalEmb scrBase (2 ^ w₀) baseMem u).regs
      (Fin.natAdd (r_p + 3) (0 : Fin 2)) = scrBase
    simp [relocEvalEmb]
  · change (relocEvalEmb scrBase (2 ^ w₀) baseMem u).regs
      (Fin.natAdd (r_p + 3) (1 : Fin 2)) = 0
    simp [relocEvalEmb]
  · rcases j with ⟨j, hj⟩
    have hsplit : j < 3 ∨ j = 3 ∨ j = 4 := by omega
    rcases hsplit with h | rfl | rfl
    · change Fits w ((relocEvalEmb scrBase (2 ^ w₀) baseMem u).regs
        (Fin.castAdd 2 ⟨r_p + j, by omega⟩))
      dsimp only [relocEvalEmb]
      rw [embedData_regs_castAdd]
      exact hufit ⟨j, h⟩
    · change Fits w ((relocEvalEmb scrBase (2 ^ w₀) baseMem u).regs
        (Fin.natAdd (r_p + 3) (0 : Fin 2)))
      simpa [relocEvalEmb, Fits] using lt_of_le_of_lt (Nat.le_add_right scrBase (2 ^ w₀)) hfit
    · change Fits w ((relocEvalEmb scrBase (2 ^ w₀) baseMem u).regs
        (Fin.natAdd (r_p + 3) (1 : Fin 2)))
      simp [relocEvalEmb, fits_zero]

/-! ## §3. Memory Slice Zero-Fill (`zeroFillSliceCode`) -/

private def zeroFillStep {r : ℕ} (rBase rCur rZero rOne : Fin r) : Code .standard r :=
  .seq (.op (.bin .add rBase rBase rCur))
    (.seq (.op (.store rBase rZero))
      (.seq (.op (.bin .sub rBase rBase rCur))
        (.op (.bin .add rCur rCur rOne))))

/-- Zero `mem[rBase, rBase + rLen)` in `6 * rLen + 5` instructions without reading word width,
preserving `rBase`, `rLen`, and all registers outside `{rBase, rLen, rCur, rZero, rOne}`. -/
def zeroFillSliceCode {r : ℕ} (rBase rLen rCur rZero rOne : Fin r) : Code .standard r :=
  .seq (.op (.const rZero 0))
    (.seq (.op (.const rOne 1))
      (.seq (.op (.const rCur 0))
        (.loop (.lt rCur rLen) (zeroFillStep rBase rCur rZero rOne))))

theorem zeroFillSliceCode_not_readsWidth {r : ℕ} (rBase rLen rCur rZero rOne : Fin r) :
    ¬(zeroFillSliceCode rBase rLen rCur rZero rOne).ReadsWidth := by
  simp [zeroFillSliceCode, zeroFillStep, Code.ReadsWidth, Op.ReadsWidth, Op.bin]

private def zeroFillState {r : ℕ} (_rBase _rLen rCur rZero rOne : Fin r)
    (base _len i : ℕ) (x : Data r) : Data r where
  regs :=
    Function.update (Function.update (Function.update x.regs rZero 0) rOne 1) rCur i
  mem a := if base ≤ a ∧ a < base + i then 0 else x.mem a

private theorem ne_of_inj5 {α : Type*} {v : Fin 5 → α} (hv : Function.Injective v)
    {i j : Fin 5} (hij : i ≠ j) : v i ≠ v j :=
  fun h => hij (hv h)

private theorem zeroFillStep_inc {r w L base len i : ℕ}
    (rBase rLen rCur rZero rOne : Fin r)
    (hne01 : rBase ≠ rOne) (hne02 : rBase ≠ rCur) (hne03 : rBase ≠ rZero) (hne24 : rCur ≠ rOne)
    (hfit : Fits w (base + len)) (hi : i < len) {x : Data r}
    (hb : x.regs rBase = base)
    {s3 : Data r} (hs3_eq : s3 = ((zeroFillState rBase rLen rCur rZero rOne base len i x).set
      rBase (base + i) |>.write (base + i) 0).set rBase base) :
    ExecBounded w L (.op (.bin .add rCur rCur rOne)) s3
      (zeroFillState rBase rLen rCur rZero rOne base len (i + 1) x) 1 := by
  let s0 := zeroFillState rBase rLen rCur rZero rOne base len i x
  have hrC : s3.regs rCur = i := by
    rw [hs3_eq, Data.set_regs, Function.update_of_ne hne02.symm, Data.write_regs,
      Data.set_regs, Function.update_of_ne hne02.symm]
    simp [zeroFillState]
  have hrO : s3.regs rOne = 1 := by
    rw [hs3_eq]
    dsimp only [s0, zeroFillState]
    update_simp
  have hev : BinOp.eval .add (s3.regs rCur) (s3.regs rOne) = i + 1 := by
    simp [BinOp.eval, hrC, hrO]
  have hstep := bin_eq (L := L) (dst := rCur) hev
    (((Nat.succ_le_of_lt hi).trans (Nat.le_add_left len base)).trans_lt hfit)
  have heq : s3.set rCur (i + 1) =
      zeroFillState rBase rLen rCur rZero rOne base len (i + 1) x := by
    refine Data.ext (funext fun reg => ?_) (funext fun a => ?_)
    · by_cases hrc : reg = rCur
      · subst hrc
        rw [hs3_eq, Data.set_regs, Function.update_self]
        simp [zeroFillState]
      · by_cases hrb : reg = rBase
        · subst hrb
          rw [hs3_eq]
          dsimp only [zeroFillState]
          update_simp using hb.symm
        · simp [hs3_eq, Data.set, Data.write, Function.update_of_ne hrc,
            Function.update_of_ne hrb, zeroFillState]
    · simp only [hs3_eq, Data.set, Data.write, zeroFillState]
      by_cases ha : a = base + i
      · subst ha
        simp
      · rw [Function.update_of_ne ha]
        split_ifs <;> first | rfl | omega
  rwa [heq] at hstep

private theorem zeroFillStep_execBounded {r w L base len i : ℕ}
    (rBase rLen rCur rZero rOne : Fin r)
    (hinj : Function.Injective ![rBase, rLen, rCur, rZero, rOne])
    (hfit : Fits w (base + len)) (hle : base + len ≤ L)
    {x : Data r} (hxb : x.regs rBase = base) (hxl : x.regs rLen = len) (hi : i < len) :
    ExecBounded w L (zeroFillStep rBase rCur rZero rOne)
      (zeroFillState rBase rLen rCur rZero rOne base len i x)
      (zeroFillState rBase rLen rCur rZero rOne base len (i + 1) x) 4 := by
  have hne01 : rBase ≠ rOne := ne_of_inj5 hinj (by decide : (0 : Fin 5) ≠ 4)
  have hne02 : rBase ≠ rCur := ne_of_inj5 hinj (by decide : (0 : Fin 5) ≠ 2)
  have hne03 : rBase ≠ rZero := ne_of_inj5 hinj (by decide : (0 : Fin 5) ≠ 3)
  have hne23 : rCur ≠ rZero := ne_of_inj5 hinj (by decide : (2 : Fin 5) ≠ 3)
  have hne24 : rCur ≠ rOne := ne_of_inj5 hinj (by decide : (2 : Fin 5) ≠ 4)
  have hne34 : rZero ≠ rOne := ne_of_inj5 hinj (by decide : (3 : Fin 5) ≠ 4)
  let s0 := zeroFillState rBase rLen rCur rZero rOne base len i x
  have hs0_base : s0.regs rBase = base := by
    dsimp only [s0, zeroFillState]
    update_simp using hxb
  have hs0_cur : s0.regs rCur = i := by simp [s0, zeroFillState]
  have hs0_zero : s0.regs rZero = 0 := by
    dsimp only [s0, zeroFillState]
    update_simp
  have hs0_one : s0.regs rOne = 1 := by
    dsimp only [s0, zeroFillState]
    update_simp
  have h1 : ExecBounded (B := .standard) w L (.op (.bin .add rBase rBase rCur))
      s0 (s0.set rBase (base + i)) 1 :=
    bin_eq (by simp only [BinOp.eval, hs0_base, hs0_cur])
      ((Nat.add_lt_add_left hi base).trans hfit)
  let s1 := s0.set rBase (base + i)
  have h2 : ExecBounded (B := .standard) w L (.op (.store rBase rZero))
      s1 (s1.write (base + i) 0) 1 := by
    have hrB : s1.regs rBase = base + i := by simp [s1, Data.set]
    have hrZ : s1.regs rZero = 0 := by
      simp [s1, Data.set, Function.update_of_ne hne03.symm, hs0_zero]
    rw [← hrB, ← hrZ]
    exact .store (by
      rw [hrB]
      omega)
  let s2 := s1.write (base + i) 0
  have h3 : ExecBounded (B := .standard) w L (.op (.bin .sub rBase rBase rCur))
      s2 (s2.set rBase base) 1 := by
    have hrB : s2.regs rBase = base + i := by simp [s2, s1, Data.write, Data.set]
    have hrC : s2.regs rCur = i := by
      simp [s2, s1, Data.write, Data.set, Function.update_of_ne hne02.symm, hs0_cur]
    have hev : BinOp.eval .sub (s2.regs rBase) (s2.regs rCur) = base := by
      simp [BinOp.eval, hrB, hrC]
    exact bin_eq hev ((Nat.le_add_right base len).trans_lt hfit)
  have h4 := zeroFillStep_inc (L := L) (x := x) rBase rLen rCur rZero rOne hne01 hne02 hne03 hne24
    hfit hi hxb rfl
  exact h1.seq (h2.seq (h3.seq h4))

/-- Execute `zeroFillSliceCode` to zero `[base, base + len)` in `6 * len + 5` instructions. -/
theorem zeroFillSliceCode_execBounded {r w L : ℕ} (rBase rLen rCur rZero rOne : Fin r)
    (hw : 1 ≤ w) (hinj : Function.Injective ![rBase, rLen, rCur, rZero, rOne])
    {x : Data r} (hfit : Fits w (x.regs rBase + x.regs rLen))
    (hle : x.regs rBase + x.regs rLen ≤ L) :
    ∃ y, ExecBounded w L (zeroFillSliceCode rBase rLen rCur rZero rOne) x y (6 * x.regs rLen + 5) ∧
      (∀ a, a < x.regs rBase ∨ x.regs rBase + x.regs rLen ≤ a → y.mem a = x.mem a) ∧
      (∀ a, x.regs rBase ≤ a → a < x.regs rBase + x.regs rLen → y.mem a = 0) ∧
      y.regs rBase = x.regs rBase ∧ y.regs rLen = x.regs rLen ∧ y.regs rOne = 1 ∧
      ∀ reg, reg ≠ rBase → reg ≠ rLen → reg ≠ rCur → reg ≠ rZero → reg ≠ rOne →
        y.regs reg = x.regs reg := by
  have h1 : Fits w (1 : ℕ) := Nat.one_lt_two_pow_iff.mpr (by omega)
  have hp1 : ExecBounded (B := .standard) w L (.op (.const rZero 0)) x (x.set rZero 0) 1 :=
    .const (fits_zero w)
  have hp2 : ExecBounded (B := .standard) w L (.op (.const rOne 1))
      (x.set rZero 0) ((x.set rZero 0).set rOne 1) 1 := .const h1
  have hp3 : ExecBounded (B := .standard) w L (.op (.const rCur 0))
      ((x.set rZero 0).set rOne 1)
      (zeroFillState rBase rLen rCur rZero rOne (x.regs rBase) (x.regs rLen) 0 x) 1 := by
    have heq : (((x.set rZero 0).set rOne 1).set rCur 0) =
        zeroFillState rBase rLen rCur rZero rOne (x.regs rBase) (x.regs rLen) 0 x := by
      refine Data.ext rfl (funext fun a => by simp [zeroFillState])
    rw [← heq]
    exact .const (fits_zero w)
  have hne12 : rLen ≠ rCur := ne_of_inj5 hinj (by decide : (1 : Fin 5) ≠ 2)
  have hne13 : rLen ≠ rZero := ne_of_inj5 hinj (by decide : (1 : Fin 5) ≠ 3)
  have hne14 : rLen ≠ rOne := ne_of_inj5 hinj (by decide : (1 : Fin 5) ≠ 4)
  have hloop := ExecBounded.loop
    (xs := fun i => zeroFillState rBase rLen rCur rZero rOne (x.regs rBase) (x.regs rLen) i x)
    (k := x.regs rLen) (T := 4) (cond := .lt rCur rLen)
    (fun i hi => by
      dsimp only [Cond.Holds, zeroFillState]
      update_simp using hi)
    (by
      dsimp only [Cond.Holds, zeroFillState]
      update_simp using Nat.lt_irrefl _)
    (fun i hi => zeroFillStep_execBounded rBase rLen rCur rZero rOne hinj hfit hle rfl rfl hi)
  have hne02 : rBase ≠ rCur := ne_of_inj5 hinj (by decide : (0 : Fin 5) ≠ 2)
  have hne03 : rBase ≠ rZero := ne_of_inj5 hinj (by decide : (0 : Fin 5) ≠ 3)
  have hne04 : rBase ≠ rOne := ne_of_inj5 hinj (by decide : (0 : Fin 5) ≠ 4)
  have hne24 : rCur ≠ rOne := ne_of_inj5 hinj (by decide : (2 : Fin 5) ≠ 4)
  have hflat := exec_seq_right exec_seq_assoc (exec_seq_assoc ((hp1.seq (hp2.seq hp3)).seq hloop))
  refine ⟨_, hflat.mono (by omega),
    fun a ha => by
      dsimp only [zeroFillState]
      split_ifs with h <;> first | rfl | omega,
    fun a hlo hhi => by simp [zeroFillState, hlo, hhi], ?_, ?_, ?_,
    fun reg h0 h1' h2 h3 h4 => ?_⟩
  · dsimp only [zeroFillState]
    update_simp
  · dsimp only [zeroFillState]
    update_simp
  · dsimp only [zeroFillState]
    update_simp
  · dsimp only [zeroFillState]
    update_simp

end Cslib.WordRAM.FourRussians
