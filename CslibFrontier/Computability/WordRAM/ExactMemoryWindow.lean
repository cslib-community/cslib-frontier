/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.MemoryWindow

/-!
# Scratch windows for exact WordRAM programs

Every load and store gains an address addition. The physical memory needs to
represent the virtual memory only inside the window. The program preserves all
outside words and uses at most twice its virtual instruction count. The standard-basis
compiler in `MemoryWindow` normalizes modular operations. Here the source uses exact,
nonwrapping operations and cannot inspect the ambient width.

## Main definitions

* `compile` adds the window base before each virtual memory access.
* `Matches` relates the virtual registers and memory to their physical representation.

## Main results

* `execWithin` relocates a bounded execution and preserves memory outside the window.
-/

public section

namespace Cslib.WordRAM.ExactMemoryWindow

variable {r : ℕ}

/-- Register storing the runtime start of the scratch region. -/
abbrev base : Fin (r + 2) := ⟨r, by omega⟩

/-- Register used to compute each relocated address. -/
abbrev address : Fin (r + 2) := ⟨r + 1, by omega⟩

/-- Relocate memory operations and keep every non-memory operation in the original bank. -/
@[expose] def compileOp : Op .exact r → Code .exact (r + 2)
  | .load d a =>
      .seq (.op (.exactBin .add address base (a.castAdd 2))) (.op (.load (d.castAdd 2) address))
  | .store a s =>
      .seq (.op (.exactBin .add address base (a.castAdd 2))) (.op (.store address (s.castAdd 2)))
  | o => .op (o.rename (Fin.castAdd 2))

/-- Run the structured code in a runtime scratch window. -/
@[expose] def compile : Code .exact r → Code .exact (r + 2) :=
  MemoryWindow.compileWith (Fin.castAdd 2) compileOp

/-- The source memory is represented only at addresses below the virtual word bound. -/
structure Matches (w b : ℕ) (src : Data r) (dst : Data (r + 2)) : Prop where
  /-- The register bank represents every virtual register. -/
  regs (i : Fin r) : dst.regs (i.castAdd 2) = src.regs i
  /-- The base register holds the first physical address. -/
  base_eq : dst.regs base = b
  /-- Inside the window, the two memories agree. -/
  mem (a : ℕ) : Fits w a → dst.mem (b + a) = src.mem a

private theorem Matches.set {w b : ℕ} {x : Data r} {y : Data (r + 2)}
    (h : Matches w b x y) (i : Fin r) (z : ℕ) :
    Matches w b (x.set i z) (y.set (i.castAdd 2) z) := by
  refine ⟨fun j => ?_, ?_, h.mem⟩
  · by_cases he : j = i
    · subst j
      simp
    · have hne : j.castAdd 2 ≠ i.castAdd 2 := fun h => he
        (Fin.ext (congrArg (fun t : Fin (r + 2) => t.val) h))
      simp only [Data.set_regs, Function.update_of_ne hne, Function.update_of_ne he, h.regs]
  · have hne : (base : Fin (r + 2)) ≠ i.castAdd 2 := by
      intro he
      have hval : r = i.val := congrArg Fin.val he
      exact (Nat.ne_of_lt i.isLt) hval.symm
    simp only [Data.set_regs, Function.update_of_ne hne, h.base_eq]

private theorem Matches.setAddress {w b : ℕ} {x : Data r} {y : Data (r + 2)}
    (h : Matches w b x y) (z : ℕ) : Matches w b x (y.set address z) := by
  refine ⟨fun j => ?_, ?_, h.mem⟩
  · have hne : j.castAdd 2 ≠ (address : Fin (r + 2)) := by
      intro he
      have hval : j.val = r + 1 := congrArg Fin.val he
      exact (Nat.ne_of_lt (j.isLt.trans (Nat.lt_succ_self _))) hval
    simp only [Data.set_regs, Function.update_of_ne hne, h.regs]
  · have hne : (base : Fin (r + 2)) ≠ address :=
      fun he => (Nat.ne_of_lt (Nat.lt_succ_self r)) (congrArg Fin.val he)
    simp only [Data.set_regs, Function.update_of_ne hne, h.base_eq]

private theorem Matches.write {w b a : ℕ} {x : Data r} {y : Data (r + 2)}
    (h : Matches w b x y) (z : ℕ) :
    Matches w b (x.write a z) (y.write (b + a) z) := by
  refine ⟨h.regs, h.base_eq, fun j hj => ?_⟩
  by_cases he : j = a
  · subst j
    simp
  · have hne : b + j ≠ b + a := fun h => he (Nat.add_left_cancel h)
    simp only [Data.write, Function.update_of_ne hne, Function.update_of_ne he, h.mem _ hj]

private theorem Matches.holds {w b : ℕ} {x : Data r} {y : Data (r + 2)}
    (h : Matches w b x y) (c : Cond r) : (c.rename (Fin.castAdd 2)).Holds y ↔ c.Holds x := by
  cases c <;> simp only [Cond.rename, Cond.Holds, h.regs]

private theorem exec_address {w W b : ℕ} {x : Data r} {y : Data (r + 2)}
    (hxy : Matches w b x y) (a : Fin r) (ha : Fits W (b + x.regs a)) :
    ExecWithin W (.op (.exactBin .add address base (a.castAdd 2)))
      y (y.set address (b + x.regs a)) 1 := by
  apply ExecWithin.op
  rw [Op.eval_exactBin, hxy.base_eq, hxy.regs]
  exact Data.put_of_fits ha

private theorem exec_compileOp {w W b : ℕ} {o : Op .exact r} {x x' : Data r}
    {y : Data (r + 2)} (ho : ¬o.ReadsWidth) (he : o.eval w x = some x')
    (hx : x.Bounded w) (hxy : Matches w b x y) (hw : w ≤ W)
    (hfit : b + 2 ^ w ≤ 2 ^ W) :
    ∃ y', ExecWithin W (compileOp o) y y' 2 ∧ Matches w b x' y' ∧
      ∀ a, a < b ∨ b + 2 ^ w ≤ a → y'.mem a = y.mem a := by
  cases o with
  | const d v =>
    obtain ⟨hv, rfl⟩ := Data.put_eq_some.1 he
    exact ⟨y.set (d.castAdd 2) v, (ExecWithin.const (hv.mono hw)).mono (by decide),
      hxy.set d v, fun _ _ => rfl⟩
  | copy d s =>
    obtain rfl := Option.some.inj he
    refine ⟨y.set (d.castAdd 2) (x.regs s), ?_, hxy.set d _, fun _ _ => rfl⟩
    simpa only [compileOp, Op.rename, hxy.regs s] using
      (ExecWithin.copy (B := .exact) (w := W) (d := d.castAdd 2)
        (s := s.castAdd 2) (x := y)).mono (by decide)
  | alu f d args =>
    obtain ⟨v, hf, hv, rfl⟩ := Op.eval_alu_eq_some.1 he
    have hargs : y.regs ∘ (Fin.castAdd 2 ∘ args) = x.regs ∘ args :=
      funext fun i => hxy.regs (args i)
    have hf' := Basis.exact.interp_mono_of_not_readsWidth f ho hw hf hv
    exact ⟨y.set (d.castAdd 2) v, (ExecWithin.alu (hargs ▸ hf') (hv.mono hw)).mono (by decide),
      hxy.set d v, fun _ _ => rfl⟩
  | load d a =>
    obtain rfl := Option.some.inj he
    have ha : Fits W (b + x.regs a) := (Nat.add_lt_add_left (hx.1 a) b).trans_le hfit
    let z := y.set address (b + x.regs a)
    have hz := hxy.setAddress (b + x.regs a)
    have hm : z.mem (z.regs address) = x.mem (x.regs a) := by
      simpa only [z, Data.set_regs, Data.set_mem, Function.update_self] using hxy.mem _ (hx.1 a)
    refine ⟨z.set (d.castAdd 2) (x.mem (x.regs a)), ?_, hz.set d _, fun _ _ => rfl⟩
    simpa only [compileOp, hm] using
      (exec_address hxy a ha).seq (ExecWithin.load (d := d.castAdd 2) (a := address) (x := z))
  | store a s =>
    obtain rfl := Option.some.inj he
    have ha : Fits W (b + x.regs a) := (Nat.add_lt_add_left (hx.1 a) b).trans_le hfit
    let z := y.set address (b + x.regs a)
    have hz := hxy.setAddress (b + x.regs a)
    have haddr : z.regs address = b + x.regs a := by simp [z]
    have hs : z.regs (s.castAdd 2) = x.regs s := hz.regs s
    refine ⟨z.write (b + x.regs a) (x.regs s), ?_, hz.write _, ?_⟩
    · simpa only [compileOp, haddr, hs] using
        (exec_address hxy a ha).seq (ExecWithin.store (s := s.castAdd 2) (a := address) (x := z))
    · intro j hj
      have hin : x.regs a < 2 ^ w := hx.1 a
      have hne : j ≠ b + x.regs a := by omega
      exact Function.update_of_ne hne _ _

/-- Start the callee at a virtual width, run it at a fitting physical width, and preserve
every physical memory address outside the reserved interval. -/
theorem execWithin {w W b T : ℕ} {c : Code .exact r} {x x' : Data r}
    (he : ExecWithin w c x x' T) (hc : ¬c.ReadsWidth) (hx : x.Bounded w)
    {y : Data (r + 2)} (hxy : Matches w b x y)
    (hfit : b + 2 ^ w ≤ 2 ^ W) :
    ∃ y', ExecWithin W (compile c) y y' (2 * T) ∧ Matches w b x' y' ∧
      ∀ a, a < b ∨ b + 2 ^ w ≤ a → y'.mem a = y.mem a := by
  have hw : w ≤ W := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.le_add_left _ _).trans hfit)
  obtain ⟨n, hn, he⟩ := he
  obtain ⟨z, hz, hzm, hzf⟩ := MemoryWindow.exec_compileWith (Fin.castAdd 2) compileOp
    (Matches w b) (b := b) (factor := 2) (W := W) (by decide) (fun h => h.holds)
    (fun ho ho' hx hxy => exec_compileOp ho ho' hx hxy hw hfit) he hc hx hxy
  exact ⟨z, hz.mono (by omega), hzm, hzf⟩

end Cslib.WordRAM.ExactMemoryWindow
