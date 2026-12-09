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
# Scratch Relocation and Memory Slice Zero-Fill

Implements the foundational runtime primitives shared across Four-Russians table construction:

## Main definitions

* `Cslib.WordRAM.FourRussians.relocateEvalOp`: single-op relocation of `.load`/`.store` by
  `rScrBase` using `rAddr`.
* `Cslib.WordRAM.FourRussians.relocateEvalCode`: relocates all loads and stores of
  `Cslib.WordRAM.FourRussians.ofProgramCode p` by a runtime scratch base register `rScrBase`,
  leaving all memory outside `[scrBase, scrBase + 2 ^ w₀)` unchanged.
* `Cslib.WordRAM.FourRussians.zeroFillSliceCode`: zeros `[base, base + len)` within `6 * len + 5`
  instructions without reading `w`.

## Main results

* `Cslib.WordRAM.FourRussians.expandCode_not_readsWidth_of`: preserves `¬ReadsWidth` across
  `Cslib.WordRAM.FourRussians.expandCode`.
* `Cslib.WordRAM.FourRussians.relocateEvalCode_not_readsWidth`,
  `Cslib.WordRAM.FourRussians.relocateEvalCode_execBounded`: width-independence and bounded
  relocated execution of `relocateEvalCode p` within `3 * ((2 * p.length + 6) * t)` instructions,
  admitting slices reaching `scrBase + 2 ^ w₀ ≤ 2 ^ w`.
* `Cslib.WordRAM.FourRussians.zeroFillSliceCode_not_readsWidth`,
  `Cslib.WordRAM.FourRussians.zeroFillSliceCode_execBounded`: width-independence and
  memory-zeroing specification for `zeroFillSliceCode` within `6 * len + 5` instructions,
  admitting slices reaching `base + len ≤ 2 ^ w`.
-/

public section

namespace Cslib.WordRAM.FourRussians

private theorem bin_eq {r w L : ℕ} {op : BinOp} {dst a b : Fin r} {s : Data r} {v : ℕ}
    (hev : BinOp.eval op (s.regs a) (s.regs b) = v) (hfit : Fits w v) :
    ExecBounded (B := .standard) w L (.op (.bin op dst a b)) s (s.set dst v) 1 := by
  have hb : ExecBounded (B := .standard) w L (.op (.bin op dst a b)) s
      (s.set dst (BinOp.eval op (s.regs a) (s.regs b))) 1 :=
    .bin (by
      rw [hev]
      exact hfit)
  rwa [hev] at hb

/-! ## §1. Scratch-Relocated Evaluation (`relocateEvalCode`) -/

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
      relocEvalEmb scrBase len baseMem (u.set d v) :=
  Data.ext (congrArg Data.regs (embedData_set ![scrBase, 0] u d v)).symm rfl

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
    (hbound : scrBase + len ≤ L) (htop : scrBase + len ≤ 2 ^ w)
    (o : Op .standard (r_p + 3)) (u u' : Data (r_p + 3))
    (hb : o.BoundedAccess len u) (ho : o.eval w u = some u') :
    ExecBounded w L (relocateEvalOp r_p o)
      (relocEvalEmb scrBase len baseMem u) (relocEvalEmb scrBase len baseMem u') 3 := by
  cases o with
  | load d a =>
    obtain rfl := Option.some.inj ho
    have ha : u.regs a < len := hb
    exact relocEval_load_execBounded baseMem u d a ha hbound
      ((Nat.add_lt_add_left ha scrBase).trans_le htop)
  | store a s =>
    obtain rfl := Option.some.inj ho
    have ha : u.regs a < len := hb
    exact relocEval_store_execBounded baseMem u a s ha hbound
      ((Nat.add_lt_add_left ha scrBase).trans_le htop)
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
initialized to `d.mem` within `3 * ((2 * p.length + 6) * t)` instructions. Only addresses inside
`[scrBase, scrBase + 2 ^ w₀)` may be modified; the slice may reach the top of `w`-bit memory
(`scrBase + 2 ^ w₀ ≤ 2 ^ w`). -/
theorem relocateEvalCode_execBounded {r_p w₀ w L scrBase v t : ℕ} {p : Program .standard r_p}
    (hnw : ¬p.ReadsWidth) (hlen : Fits w p.length)
    (hbound : scrBase + 2 ^ w₀ ≤ L) (hfitBase : Fits w scrBase) (htop : scrBase + 2 ^ w₀ ≤ 2 ^ w)
    {d : Data r_p} (hd0 : d.Bounded w₀) (baseMem : ℕ → ℕ)
    (hmem : ∀ a < 2 ^ w₀, baseMem (scrBase + a) = d.mem a)
    (he : Executes w₀ p ⟨0, d⟩ v t) :
    ∃ y, ExecBounded w L (relocateEvalCode p)
        { embedData ![scrBase, 0] (embedData ![0, 0, 0] d) with mem := baseMem } y
        (3 * ((2 * p.length + 6) * t)) ∧
      (∀ a, a < scrBase ∨ scrBase + 2 ^ w₀ ≤ a → y.mem a = baseMem a) ∧
      y.regs ⟨r_p + 2, by omega⟩ = v ∧ y.regs ⟨r_p + 3, by omega⟩ = scrBase ∧
      y.regs ⟨r_p + 4, by omega⟩ = 0 ∧ ∀ j : Fin 5, Fits w (y.regs ⟨r_p + j.val, by omega⟩) := by
  have hw0 : w₀ ≤ w := (Nat.pow_le_pow_iff_right one_lt_two).mp ((Nat.le_add_left _ _).trans htop)
  obtain ⟨u, hex, _, hv, hufit⟩ := ofProgramCode_execBounded hnw hw0 hlen hd0 he
  have hcond : ∀ (c : Cond (r_p + 3)) (z : Data (r_p + 3)),
      (c.rename (Fin.castAdd 2)).Holds (relocEvalEmb scrBase (2 ^ w₀) baseMem z) ↔ c.Holds z :=
    fun c z => by
      rw [Cond.holds_rename]
      cases c <;> simp [Cond.Holds, Data.comap, relocEvalEmb, embedData]
  have hy := expandCode_execBounded (relocEvalEmb scrBase (2 ^ w₀) baseMem)
    (by omega : 1 ≤ 3) hcond (relocEvalOp_execBounded baseMem hbound htop) hex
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
      simpa [relocEvalEmb] using hfitBase
    · change Fits w ((relocEvalEmb scrBase (2 ^ w₀) baseMem u).regs
        (Fin.natAdd (r_p + 3) (1 : Fin 2)))
      simp [relocEvalEmb, fits_zero]

/-! ## §2. Memory Slice Zero-Fill (`zeroFillSliceCode`) -/

private def zeroFillStep {r : ℕ} (rBase rCur rZero rOne : Fin r) : Code .standard r :=
  .seq (.op (.bin .add rBase rBase rCur))
    (.seq (.op (.store rBase rZero))
      (.seq (.op (.bin .sub rBase rBase rCur))
        (.op (.bin .add rCur rCur rOne))))

/-- Zero `mem[rBase, rBase + rLen)` within `6 * rLen + 5` instructions without reading word
width, preserving `rBase`, `rLen`, and all registers outside `{rBase, rLen, rCur, rZero, rOne}`. -/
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
  mem := clear x.mem base i

private theorem ne_of_inj5 {α : Type*} {v : Fin 5 → α} (hv : Function.Injective v)
    {i j : Fin 5} (hij : i ≠ j) : v i ≠ v j :=
  fun h => hij (hv h)

private theorem zeroFillStep_inc {r w L base len i : ℕ}
    (rBase rLen rCur rZero rOne : Fin r)
    (hne01 : rBase ≠ rOne) (hne02 : rBase ≠ rCur) (hne03 : rBase ≠ rZero) (hne24 : rCur ≠ rOne)
    (hfitLen : Fits w len) (hi : i < len) {x : Data r}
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
  have hstep := bin_eq (L := L) (dst := rCur) hev ((Nat.succ_le_of_lt hi).trans_lt hfitLen)
  have heq : s3.set rCur (i + 1) =
      zeroFillState rBase rLen rCur rZero rOne base len (i + 1) x := by
    refine Data.ext (funext fun reg => ?_) ?_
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
    · simp only [hs3_eq, Data.set_mem, Data.write_mem, zeroFillState]
      exact (clear_succ x.mem base i).symm
  rwa [heq] at hstep

private theorem zeroFillStep_execBounded {r w L base len i : ℕ}
    (rBase rLen rCur rZero rOne : Fin r)
    (hinj : Function.Injective ![rBase, rLen, rCur, rZero, rOne])
    (hfitLen : Fits w len) (htop : base + len ≤ 2 ^ w) (hle : base + len ≤ L)
    {x : Data r} (hxb : x.regs rBase = base) (hi : i < len) :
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
  have hfit_bi : Fits w (base + i) := (Nat.add_lt_add_left hi base).trans_le htop
  have h1 : ExecBounded (B := .standard) w L (.op (.bin .add rBase rBase rCur))
      s0 (s0.set rBase (base + i)) 1 :=
    bin_eq (by simp only [BinOp.eval, hs0_base, hs0_cur]) hfit_bi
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
    exact bin_eq hev (lt_of_le_of_lt (Nat.le_add_right base i) hfit_bi)
  have h4 := zeroFillStep_inc (L := L) (x := x) rBase rLen rCur rZero rOne hne01 hne02 hne03 hne24
    hfitLen hi hxb rfl
  exact h1.seq (h2.seq (h3.seq h4))

/-- Execute `zeroFillSliceCode` to zero `[base, base + len)` within `6 * len + 5` instructions,
admitting slices reaching the top of `w`-bit memory (`base + len ≤ 2 ^ w`). -/
theorem zeroFillSliceCode_execBounded {r w L : ℕ} (rBase rLen rCur rZero rOne : Fin r)
    (hw : 1 ≤ w) (hinj : Function.Injective ![rBase, rLen, rCur, rZero, rOne])
    {x : Data r} (hfitLen : Fits w (x.regs rLen)) (htop : x.regs rBase + x.regs rLen ≤ 2 ^ w)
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
        zeroFillState rBase rLen rCur rZero rOne (x.regs rBase) (x.regs rLen) 0 x :=
      Data.ext rfl (clear_zero x.mem (x.regs rBase)).symm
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
    (fun i hi => zeroFillStep_execBounded rBase rLen rCur rZero rOne hinj hfitLen htop hle rfl hi)
  have hne02 : rBase ≠ rCur := ne_of_inj5 hinj (by decide : (0 : Fin 5) ≠ 2)
  have hne03 : rBase ≠ rZero := ne_of_inj5 hinj (by decide : (0 : Fin 5) ≠ 3)
  have hne04 : rBase ≠ rOne := ne_of_inj5 hinj (by decide : (0 : Fin 5) ≠ 4)
  have hne24 : rCur ≠ rOne := ne_of_inj5 hinj (by decide : (2 : Fin 5) ≠ 4)
  refine ⟨_, (hp1.seq (hp2.seq (hp3.seq hloop))).mono (by omega),
    fun a ha => clear_of_not_owns fun hown => by
      dsimp only [Block.Owns] at hown
      omega,
    fun a hlo hhi => clear_of_owns ⟨hlo, hhi⟩, ?_, ?_, ?_, fun reg h0 h1' h2 h3 h4 => ?_⟩
  · dsimp only [zeroFillState]
    update_simp
  · dsimp only [zeroFillState]
    update_simp
  · dsimp only [zeroFillState]
    update_simp
  · dsimp only [zeroFillState]
    update_simp

end Cslib.WordRAM.FourRussians
