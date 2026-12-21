/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Multiword.Mul
public import CslibFrontier.Computability.WordRAM.Multiword.Sub
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call

/-!
# Framed checked multiword arithmetic

The arithmetic programs reserve registers zero through three for workspace. Their frame
preserves memory and every other register outside the destination list, including registers
that are not source operands. Register lists are fixed when constructing the code.

## Main definitions

* `Arithmetic.Frame`: preservation of all digit registers outside a destination list.
* `Difference.truncatingProgram`: subtraction with a branch that clears an underflowed result.

## Main results

* `Schoolbook.exec_framed`: full multiplication with the digit-register frame.
* `Schoolbook.exec_eighteen_framed`: arbitrary layouts of eighteen-digit operands and a
  thirty-six-digit product, in exactly 2465 instructions.
* `Difference.exec_framed`: nonnegative subtraction with the digit-register frame.
* `Difference.exec_eighteen_framed`: eighteen-digit nonnegative subtraction in exactly
  112 instructions.
* `Difference.exec_eighteen_truncating`: general eighteen-digit natural-number subtraction
  in at most 132 instructions, with the full digit-register frame.

## References

* [Cormen, Leiserson, Rivest and Stein, *Introduction to Algorithms*][CLRS2009].
-/

public section

namespace Cslib.WordRAM.Multiword

variable {r : ℕ}

namespace Arithmetic

/-- Arithmetic preserves memory and all registers outside the destinations and the four
reserved workspace registers. -/
@[expose] def Frame (x y : Data (r + 4)) (ds : List (Fin (r + 4))) : Prop :=
  y.mem = x.mem ∧ ∀ i, 4 ≤ i.val → i ∉ ds → y.regs i = x.regs i

end Arithmetic

namespace Schoolbook

/-- Full multiplication preserves every non-destination digit register. The destination lists
and operands have arbitrary fixed lengths and arbitrary disjoint register layouts. -/
theorem exec_framed {w : ℕ} (hw : 2 ≤ w) (as bs ds os : List (Fin (r + 4)))
    (hlen : bs.length = ds.length) (hos : os.length = as.length)
    (hin : ∀ i ∈ as ++ bs, Workspace.IsDigit i) (hout : ∀ i ∈ ds ++ os, Workspace.IsDigit i)
    (hnd : (ds ++ os).Nodup) (hdis : List.Disjoint (ds ++ os) (as ++ bs))
    (x : Data (r + 4))
    (ha : Multiword.Bounded (radix w) x as) (hb : Multiword.Bounded (radix w) x bs) :
    ∃ y, Exec w (program as bs ds os) x y
        (7 + bs.length + rowCost as.length bs.length) ∧
      Multiword.Bounded (radix w) y (ds ++ os) ∧
      Multiword.value (radix w) y (ds ++ os) =
        Multiword.value (radix w) x as * Multiword.value (radix w) x bs ∧
      Arithmetic.Frame x y (ds ++ os) := by
  obtain ⟨y, he, hy, hv, hm, _⟩ := exec hw as bs ds os hlen hos hin hout hnd hdis x ha hb
  exact ⟨y, he, hy, hv, hm, fun i hi hid =>
    he.regs_eq (preserves_program as bs ds os i hi hid)⟩

/-- An arbitrary eighteen-digit layout computes all thirty-six product digits in 2465
instructions while preserving every other digit register and memory. -/
theorem exec_eighteen_framed {w : ℕ} (hw : 2 ≤ w)
    (as bs ds os : List (Fin (r + 4)))
    (has : as.length = 18) (hbs : bs.length = 18)
    (hds : ds.length = 18) (hos : os.length = 18)
    (hin : ∀ i ∈ as ++ bs, Workspace.IsDigit i) (hout : ∀ i ∈ ds ++ os, Workspace.IsDigit i)
    (hnd : (ds ++ os).Nodup) (hdis : List.Disjoint (ds ++ os) (as ++ bs))
    (x : Data (r + 4))
    (ha : Multiword.Bounded (radix w) x as) (hb : Multiword.Bounded (radix w) x bs) :
    ∃ y, Exec w (program as bs ds os) x y 2465 ∧
      Multiword.Bounded (radix w) y (ds ++ os) ∧
      Multiword.value (radix w) y (ds ++ os) =
        Multiword.value (radix w) x as * Multiword.value (radix w) x bs ∧
      Arithmetic.Frame x y (ds ++ os) := by
  simpa only [has, hbs, rowCost] using
    exec_framed hw as bs ds os (hbs.trans hds.symm) (hos.trans has.symm)
      hin hout hnd hdis x ha hb

end Schoolbook

namespace Difference

open Workspace

/-- Subtraction followed by clearing its output exactly when the final borrow is one.
The second alternative is a self-copy, so both branches are executable for empty lists. -/
def truncatingProgram (w : ℕ) (bs ds : List (Fin (r + 4))) : Code .standard (r + 4) :=
  .seq (program w bs ds)
    (.branch (.eq borrow one) (Schoolbook.clear ds) (.op (.copy borrow borrow)))

/-- Truncating subtraction writes only its destinations and reserved workspace. -/
theorem preserves_truncatingProgram (w : ℕ) (bs ds : List (Fin (r + 4)))
    (i : Fin (r + 4)) (hi : IsDigit i) (hid : i ∉ ds) :
    (truncatingProgram w bs ds).Preserves i := by
  refine ⟨preserves_program w bs ds i hi hid, Schoolbook.preserves_clear ds i hi hid, ?_⟩
  simpa only [Code.Preserves, Op.dest, ne_eq, Option.some.injEq] using Ne.symm (digit_ne hi).2.1

/-- Exact static size of truncating subtraction, including both branch bodies. -/
theorem size_truncatingProgram (w : ℕ) (bs ds : List (Fin (r + 4)))
    (hlen : bs.length = ds.length) :
    (truncatingProgram w bs ds).size = 7 * ds.length + 8 := by
  simp only [truncatingProgram, Program.Code.size, size_program w bs ds hlen, Schoolbook.size_clear]
  omega

/-- General natural-number subtraction, including underflow. The result is `Nat.sub`,
with bounded digits and preservation of every non-destination digit register and memory.
The clear branch costs `ds.length + 2`; the other branch costs three instructions. -/
theorem exec_truncating {w : ℕ} (hw : 2 ≤ w) (bs ds : List (Fin (r + 4)))
    (hlen : bs.length = ds.length) (hbs : ∀ b ∈ bs, IsDigit b)
    (hds : ∀ d ∈ ds, IsDigit d) (hnd : ds.Nodup) (hdis : List.Disjoint bs ds)
    (x : Data (r + 4))
    (hb : Multiword.Bounded (radix w) x bs) (hd : Multiword.Bounded (radix w) x ds) :
    ∃ y, ExecWithin w (truncatingProgram w bs ds) x y
        (6 * ds.length + 4 + max (ds.length + 2) 3) ∧
      Multiword.Bounded (radix w) y ds ∧
      Multiword.value (radix w) y ds =
        Multiword.value (radix w) x ds - Multiword.value (radix w) x bs ∧
      Arithmetic.Frame x y ds := by
  refine WP.exists_execWithin ?_
  unfold truncatingProgram
  wram_call (let ⟨z, hez, hrest⟩ := exec_borrow hw bs ds hlen hbs hds hnd hdis x hb hd
      ⟨z, hez.within, hrest⟩) with z ⟨hzd, hzc, hzo, hzeq, hzm, hzp⟩
  wram_exec * [hzo]
  case pos =>
    have hlt : Multiword.value (radix w) x ds < Multiword.value (radix w) x bs := by
      have hyv := Multiword.value_lt_pow hzd
      rw [hc, Nat.mul_one] at hzeq
      omega
    obtain ⟨y, hey, hy, hyf⟩ := Schoolbook.exec_clear (w := w) ds hds hnd z
    exact WP.of_execWithin hey.within ⟨by omega,
      fun i hi => hy i hi ▸ Nat.zero_lt_of_lt (one_lt_radix hw),
      (Multiword.value_eq_zero_of_forall hy).trans (Nat.sub_eq_zero_of_le hlt.le).symm,
      hyf.1.trans hzm, fun i hi hid => (hyf.digit_regs hi hid).trans (hzp i hi hid)⟩
  case neg =>
    have hc0 : z.regs borrow = 0 := by omega
    have hyi (i : Fin (r + 4)) : (z.set borrow (z.regs borrow)).regs i = z.regs i := by
      rw [Data.set_eq_self]
    refine ⟨fun i hi => hyi i ▸ hzd i hi, ?_, hzm,
      fun i hi hid => (hyi i).trans (hzp i hi hid)⟩
    rw [Multiword.value_congr fun i _ => hyi i]
    simp only [hc0, Nat.mul_zero, Nat.add_zero] at hzeq
    omega

/-- General eighteen-digit natural-number subtraction takes at most 132 instructions. -/
theorem exec_eighteen_truncating {w : ℕ} (hw : 2 ≤ w) (bs ds : List (Fin (r + 4)))
    (hbslen : bs.length = 18) (hdslen : ds.length = 18)
    (hbs : ∀ b ∈ bs, IsDigit b) (hds : ∀ d ∈ ds, IsDigit d)
    (hnd : ds.Nodup) (hdis : List.Disjoint bs ds)
    (x : Data (r + 4))
    (hb : Multiword.Bounded (radix w) x bs) (hd : Multiword.Bounded (radix w) x ds) :
    ∃ y, ExecWithin w (truncatingProgram w bs ds) x y 132 ∧
      Multiword.Bounded (radix w) y ds ∧
      Multiword.value (radix w) y ds =
        Multiword.value (radix w) x ds - Multiword.value (radix w) x bs ∧
      Arithmetic.Frame x y ds := by
  simpa [hdslen, max_def] using
    exec_truncating hw bs ds (hbslen.trans hdslen.symm) hbs hds hnd hdis x hb hd

/-- Nonnegative subtraction preserves every digit register outside its in-place output. -/
theorem exec_framed {w : ℕ} (hw : 2 ≤ w) (bs ds : List (Fin (r + 4)))
    (hlen : bs.length = ds.length) (hbs : ∀ b ∈ bs, IsDigit b)
    (hds : ∀ d ∈ ds, IsDigit d) (hnd : ds.Nodup) (hdis : List.Disjoint bs ds)
    (x : Data (r + 4))
    (hb : Multiword.Bounded (radix w) x bs) (hd : Multiword.Bounded (radix w) x ds)
    (hle : Multiword.value (radix w) x bs ≤ Multiword.value (radix w) x ds) :
    ∃ y, Exec w (program w bs ds) x y (6 * ds.length + 4) ∧
      Multiword.Bounded (radix w) y ds ∧ y.regs borrow = 0 ∧
      Multiword.value (radix w) y ds =
        Multiword.value (radix w) x ds - Multiword.value (radix w) x bs ∧
      Arithmetic.Frame x y ds := by
  obtain ⟨y, he, hy, hc, hv, hm, _⟩ := exec hw bs ds hlen hbs hds hnd hdis x hb hd hle
  exact ⟨y, he, hy, hc, hv, hm, fun i hi hid =>
    he.regs_eq (preserves_program w bs ds i hi hid)⟩

/-- Eighteen-digit nonnegative subtraction has an exact 112-instruction execution and
preserves memory and every digit register outside the in-place destination list. -/
theorem exec_eighteen_framed {w : ℕ} (hw : 2 ≤ w) (bs ds : List (Fin (r + 4)))
    (hbslen : bs.length = 18) (hdslen : ds.length = 18)
    (hbs : ∀ b ∈ bs, IsDigit b) (hds : ∀ d ∈ ds, IsDigit d)
    (hnd : ds.Nodup) (hdis : List.Disjoint bs ds)
    (x : Data (r + 4))
    (hb : Multiword.Bounded (radix w) x bs) (hd : Multiword.Bounded (radix w) x ds)
    (hle : Multiword.value (radix w) x bs ≤ Multiword.value (radix w) x ds) :
    ∃ y, Exec w (program w bs ds) x y 112 ∧
      Multiword.Bounded (radix w) y ds ∧ y.regs borrow = 0 ∧
      Multiword.value (radix w) y ds =
        Multiword.value (radix w) x ds - Multiword.value (radix w) x bs ∧
      Arithmetic.Frame x y ds := by
  simpa only [hdslen, Nat.reduceMul, Nat.reduceAdd] using
    exec_framed hw bs ds (hbslen.trans hdslen.symm) hbs hds hnd hdis x hb hd hle

end Difference

end Cslib.WordRAM.Multiword
