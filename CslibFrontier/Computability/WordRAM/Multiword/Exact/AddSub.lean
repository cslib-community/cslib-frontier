/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Multiword.Exact.Core
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Tactic.StrideOmega

/-!
# Runtime-width exact multiword addition and subtraction

Uniform, register-only `Code .exact` routines for `d`-limb addition with outgoing carry,
subtraction with outgoing borrow, and truncating subtraction.

## Main definitions

* `Cslib.WordRAM.Multiword.Exact.binFlagLeft`, `binFlagRight`, `binFlagOut`, `binFlagBit`:
  register layout for `d`-limb binary operations with an outgoing carry/borrow bit.
* `Cslib.WordRAM.Multiword.Exact.addCode`, `subCode`, `truncSubCode`: runtime-width addition,
  subtraction with borrow, and truncating subtraction.

## Main results

* `addCode_isRegOnlyCode`, `subCode_isRegOnlyCode`, `truncSubCode_isRegOnlyCode`,
  `addCode_exec`, `subCode_exec`, `truncSubCode_exec`.
-/

public section

namespace Cslib.WordRAM.Multiword.Exact

open Workspace

attribute [local simp] total_ne_carry carry_ne_total total_ne_base base_ne_total
  total_ne_zero zero_ne_total carry_ne_base base_ne_carry carry_ne_zero zero_ne_carry base_ne_zero

section AddSub

variable {r : ℕ}

/-! ### Addition -/

/-- Single-limb exact addition with carry propagation. -/
@[expose] def addCell (a b dst : Fin (r + 4)) : Code .exact (r + 4) := ram_exact[
  total ← a + b;
  total ← total + carry;
  dst ← total % base;
  carry ← total / base ]

private theorem exec_addCell {w : ℕ} (hw : 2 ≤ w) (x : Data (r + 4)) (a b dst : Fin (r + 4))
    (hd : IsDigit dst) (hbase : x.regs base = radix w)
    (ha : x.regs a < radix w) (hb : x.regs b < radix w) (hc : x.regs carry ≤ 1) :
    ∃ y, ExecWithin w (addCell a b dst) x y 4 ∧
      y.regs dst < radix w ∧ y.regs carry ≤ 1 ∧
      y.regs dst + radix w * y.regs carry = x.regs a + x.regs b + x.regs carry ∧
      Frame x y [dst] := by
  obtain ⟨hdt, hdc, hdb, _⟩ := digit_ne hd
  have hβ : 2 ≤ radix w := one_lt_radix hw
  have hsum := two_mul_pred_add_one_fits hw ha hb hc
  have hsum1 : Fits w (x.regs a + x.regs b) := hsum.of_le (Nat.le_add_right _ _)
  wram_exec [addCell, hbase, hsum, hsum1]
  refine ⟨?_, ?_, ?_, rfl, fun i hi _ _ => ?_⟩
  · wram_simp
    exact Nat.mod_lt _ (by omega)
  · wram_simp
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega))
  · wram_simp
    exact Nat.mod_add_div _ _
  · simp only [List.mem_singleton] at hi
    wram_simp

/-- Unrolled little-endian exact multiword addition across digit slices. -/
@[expose] def addDigits :
    List (Fin (r + 4)) → List (Fin (r + 4)) → List (Fin (r + 4)) → Code .exact (r + 4)
  | a :: as, b :: bs, d :: ds => .seq (addCell a b d) (addDigits as bs ds)
  | _, _, _ => .skip

private theorem isRegOnly_addDigits (as bs ds : List (Fin (r + 4))) :
    IsRegOnlyCode (addDigits as bs ds) := by
  induction as generalizing bs ds with
  | nil => trivial
  | cons _ _ ih =>
    cases bs <;> cases ds <;> first
      | trivial
      | exact ⟨by simp [addCell, IsRegOnlyCode, IsRegOnlyOp, Op.exactBin], ih _ _⟩

private theorem exec_addDigits {w : ℕ} (hw : 2 ≤ w) (as bs ds : List (Fin (r + 4)))
    (hab : as.length = ds.length) (hbb : bs.length = ds.length)
    (hin : ∀ i ∈ as ++ bs, IsDigit i) (hds : ∀ i ∈ ds, IsDigit i)
    (hnd : ds.Nodup) (hdis : List.Disjoint ds (as ++ bs))
    (x : Data (r + 4)) (hbase : x.regs base = radix w)
    (ha : Bounded (radix w) x as) (hb : Bounded (radix w) x bs) (hc : x.regs carry ≤ 1) :
    ∃ y, ExecWithin w (addDigits as bs ds) x y (4 * ds.length) ∧
      Bounded (radix w) y ds ∧ y.regs carry ≤ 1 ∧
      value (radix w) y ds + y.regs carry * radix w ^ ds.length =
        value (radix w) x as + value (radix w) x bs + x.regs carry ∧
      Frame x y ds := by
  induction ds generalizing as bs x with
  | nil =>
    obtain rfl := List.eq_nil_of_length_eq_zero hab
    obtain rfl := List.eq_nil_of_length_eq_zero hbb
    exact ⟨x, Cslib.Program.ExecWithin.skip, by simp [Bounded], hc, by simp [value],
      ⟨rfl, fun _ _ _ _ => rfl⟩⟩
  | cons d ds ih =>
    obtain ⟨a, as, rfl⟩ := List.exists_cons_of_length_eq_add_one hab
    obtain ⟨b, bs, rfl⟩ := List.exists_cons_of_length_eq_add_one hbb
    obtain ⟨hdnot, hnd'⟩ := List.nodup_cons.mp hnd
    have hd0 : IsDigit d := hds d List.mem_cons_self
    have hds' : ∀ i ∈ ds, IsDigit i := fun i hi => hds i (List.mem_cons_of_mem d hi)
    have hsub {i : Fin (r + 4)} (hi : i ∈ as ++ bs) : i ∈ a :: as ++ b :: bs := by
      simp only [List.mem_append, List.mem_cons] at hi ⊢
      tauto
    have hdis_d : ∀ i ∈ as ++ bs, i ∉ [d] := fun i hi hm =>
      hdis (List.mem_singleton.mp hm ▸ List.mem_cons_self) (hsub hi)
    obtain ⟨z, hz, hzd, hzc, hzeq, hzf⟩ := exec_addCell hw x a b d hd0 hbase
      (ha a List.mem_cons_self) (hb b List.mem_cons_self) hc
    have hza : ∀ i ∈ as, z.regs i = x.regs i := fun i hi =>
      hzf.digit_regs (hin i (hsub (List.mem_append_left _ hi)))
        (hdis_d i (List.mem_append_left _ hi))
    have hzb : ∀ i ∈ bs, z.regs i = x.regs i := fun i hi =>
      hzf.digit_regs (hin i (hsub (List.mem_append_right _ hi)))
        (hdis_d i (List.mem_append_right _ hi))
    obtain ⟨y, hy, hyb, hyc, hyeq, hyf⟩ := ih as bs (by simpa using hab) (by simpa using hbb)
      (fun i hi => hin i (hsub hi)) hds' hnd'
      (fun i hi hj => hdis (List.mem_cons_of_mem d hi) (hsub hj)) z
      ((hzf.base_regs (by simpa using hd0)).trans hbase)
      (fun i hi => hza i hi ▸ ha i (List.mem_cons_of_mem a hi))
      (fun i hi => hzb i hi ▸ hb i (List.mem_cons_of_mem b hi)) hzc
    obtain ⟨hyd0, _, hybd, hyframe⟩ := hzf.cons_step hyf hd0 hds' hdnot hzd hyb
    rw [value_congr hza, value_congr hzb] at hyeq
    refine ⟨y, (hz.seq hy).mono (by simp; omega), hybd, hyc, ?_, hyframe⟩
    rw [value_cons, value_cons, value_cons, hyd0, List.length_cons, pow_succ]
    linarith [congrArg (radix w * ·) hyeq]

/-! ### Subtraction (supports both disjoint and in-place minuend) -/

/-- Single-limb exact subtraction with borrow propagation. -/
@[expose] def subCell (a b dst : Fin (r + 4)) : Code .exact (r + 4) := ram_exact[
  total ← base + a;
  total ← total - b;
  total ← total - carry;
  dst ← total % base;
  carry ← total / base;
  carry ← zero - carry ]

private theorem exec_subCell {w : ℕ} (hw : 2 ≤ w) (x : Data (r + 4)) (a b dst : Fin (r + 4))
    (hb_d : IsDigit b) (hd : IsDigit dst) (hbase : x.regs base = radix w) (hone : x.regs zero = 1)
    (ha : x.regs a < radix w) (hb : x.regs b < radix w) (hc : x.regs carry ≤ 1) :
    ∃ y, ExecWithin w (subCell a b dst) x y 6 ∧
      y.regs dst < radix w ∧ y.regs carry ≤ 1 ∧
      y.regs dst + x.regs b + x.regs carry = x.regs a + radix w * y.regs carry ∧
      Frame x y [dst] := by
  obtain ⟨hbt, _, _, _⟩ := digit_ne hb_d
  obtain ⟨hdt, hdc, hdb, hdz⟩ := digit_ne hd
  have hβ : 2 ≤ radix w := one_lt_radix hw
  have h1 : Fits w 1 := fits_one (by omega)
  have hsum := radix_add_digit_fits hw ha
  set t := radix w + x.regs a - x.regs b - x.regs carry
  have hq : t / radix w ≤ 1 :=
    Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by dsimp only [t]; omega))
  have hsub1 : x.regs b ≤ radix w + x.regs a := by omega
  have hsub2 : x.regs carry ≤ radix w + x.regs a - x.regs b := by omega
  have hfit1 : Fits w (radix w + x.regs a - x.regs b) := hsum.of_le (Nat.sub_le _ _)
  have hfitt : Fits w t := hfit1.of_le (Nat.sub_le _ _)
  have hfitq : Fits w (t / radix w) := h1.of_le hq
  have hfitb : Fits w (1 - t / radix w) := h1.of_le (Nat.sub_le _ _)
  wram_exec [subCell, hbase, hone, hsum, hsub1, hsub2, hfit1, hfitt, hfitq, hfitb, hq]
  refine ⟨?_, ?_, ?_, rfl, fun i hi _ _ => ?_⟩
  · wram_simp
    exact Nat.mod_lt t (by omega)
  · wram_simp
    exact Nat.sub_le 1 _
  · wram_simp
    change t % radix w + x.regs b + x.regs carry = x.regs a + radix w * (1 - t / radix w)
    rw [Nat.mul_sub, mul_one]
    stride_omega
  · simp only [List.mem_singleton] at hi
    wram_simp

/-- Unrolled little-endian exact multiword subtraction across digit slices. -/
@[expose] def subDigits :
    List (Fin (r + 4)) → List (Fin (r + 4)) → List (Fin (r + 4)) → Code .exact (r + 4)
  | a :: as, b :: bs, d :: ds => .seq (subCell a b d) (subDigits as bs ds)
  | _, _, _ => .skip

/-- `subDigits` uses only register instructions. -/
theorem isRegOnly_subDigits (as bs ds : List (Fin (r + 4))) :
    IsRegOnlyCode (subDigits as bs ds) := by
  induction as generalizing bs ds with
  | nil => trivial
  | cons _ _ ih =>
    cases bs <;> cases ds <;> first
      | trivial
      | exact ⟨by simp [subCell, IsRegOnlyCode, IsRegOnlyOp, Op.exactBin], ih _ _⟩

/-- Execute `subDigits` with borrow propagation, exact value identity, and framing. -/
theorem exec_subDigits {w : ℕ} (hw : 2 ≤ w) (as bs ds : List (Fin (r + 4)))
    (hab : as.length = ds.length) (hbb : bs.length = ds.length)
    (has : ∀ i ∈ as, IsDigit i) (hbs : ∀ i ∈ bs, IsDigit i) (hds : ∀ i ∈ ds, IsDigit i)
    (hnd : ds.Nodup) (hdisb : List.Disjoint ds bs) (hself : as = ds ∨ List.Disjoint ds as)
    (x : Data (r + 4)) (hbase : x.regs base = radix w) (hone : x.regs zero = 1)
    (ha : Bounded (radix w) x as) (hb : Bounded (radix w) x bs) (hc : x.regs carry ≤ 1) :
    ∃ y, ExecWithin w (subDigits as bs ds) x y (6 * ds.length) ∧
      Bounded (radix w) y ds ∧ y.regs carry ≤ 1 ∧
      value (radix w) y ds + value (radix w) x bs + x.regs carry =
        value (radix w) x as + y.regs carry * radix w ^ ds.length ∧
      Frame x y ds := by
  induction ds generalizing as bs x with
  | nil =>
    obtain rfl := List.eq_nil_of_length_eq_zero hab
    obtain rfl := List.eq_nil_of_length_eq_zero hbb
    exact ⟨x, Cslib.Program.ExecWithin.skip, by simp [Bounded], hc, by simp [value],
      ⟨rfl, fun _ _ _ _ => rfl⟩⟩
  | cons d ds ih =>
    obtain ⟨a, as, rfl⟩ := List.exists_cons_of_length_eq_add_one hab
    obtain ⟨b, bs, rfl⟩ := List.exists_cons_of_length_eq_add_one hbb
    obtain ⟨hdnot, hnd'⟩ := List.nodup_cons.mp hnd
    have hd0 : IsDigit d := hds d List.mem_cons_self
    have hds' : ∀ i ∈ ds, IsDigit i := fun i hi => hds i (List.mem_cons_of_mem d hi)
    have hself' : as = ds ∨ List.Disjoint ds as := hself.imp (fun h => (List.cons.inj h).2)
      fun h i hi hj => h (List.mem_cons_of_mem d hi) (List.mem_cons_of_mem a hj)
    have hd_not_as : ∀ i ∈ as, i ∉ [d] := fun i hi hm => by
      obtain rfl := List.mem_singleton.mp hm
      rcases hself with h | h
      · exact hdnot ((List.cons.inj h).2 ▸ hi)
      · exact h List.mem_cons_self (List.mem_cons_of_mem a hi)
    have hd_not_bs : ∀ i ∈ bs, i ∉ [d] := fun i hi hm =>
      hdisb (List.mem_singleton.mp hm ▸ List.mem_cons_self) (List.mem_cons_of_mem b hi)
    obtain ⟨z, hz, hzd, hzc, hzeq, hzf⟩ := exec_subCell hw x a b d
      (hbs b List.mem_cons_self) hd0 hbase hone
      (ha a List.mem_cons_self) (hb b List.mem_cons_self) hc
    have hza : ∀ i ∈ as, z.regs i = x.regs i := fun i hi =>
      hzf.digit_regs (has i (List.mem_cons_of_mem a hi)) (hd_not_as i hi)
    have hzb : ∀ i ∈ bs, z.regs i = x.regs i := fun i hi =>
      hzf.digit_regs (hbs i (List.mem_cons_of_mem b hi)) (hd_not_bs i hi)
    obtain ⟨y, hy, hyb, hyc, hyeq, hyf⟩ := ih as bs (by simpa using hab) (by simpa using hbb)
      (fun i hi => has i (List.mem_cons_of_mem a hi))
      (fun i hi => hbs i (List.mem_cons_of_mem b hi)) hds' hnd'
      (fun i hi hj => hdisb (List.mem_cons_of_mem d hi) (List.mem_cons_of_mem b hj)) hself' z
      ((hzf.base_regs (by simpa using hd0)).trans hbase)
      ((hzf.zero_regs (by simpa using hd0)).trans hone)
      (fun i hi => hza i hi ▸ ha i (List.mem_cons_of_mem a hi))
      (fun i hi => hzb i hi ▸ hb i (List.mem_cons_of_mem b hi)) hzc
    obtain ⟨hyd0, _, hybd, hyframe⟩ := hzf.cons_step hyf hd0 hds' hdnot hzd hyb
    rw [value_congr hza, value_congr hzb] at hyeq
    refine ⟨y, (hz.seq hy).mono (by simp; omega), hybd, hyc, ?_, hyframe⟩
    rw [value_cons, value_cons, value_cons, hyd0, List.length_cons, pow_succ]
    linarith [congrArg (radix w * ·) hyeq]

/-- Relate the final subtraction borrow bit to the order of the two operands. -/
theorem borrow_eq_zero_iff {B a b out borrow : ℕ} (hout : out < B)
    (hb : borrow ≤ 1) (heq : out + b = a + borrow * B) : borrow = 0 ↔ b ≤ a := by
  constructor
  · intro h0
    rw [h0, zero_mul, add_zero] at heq
    omega
  · intro hle
    by_contra hne
    have h1 : borrow = 1 := by omega
    rw [h1, one_mul] at heq
    omega


/-! ### Addition and subtraction (`3 * d + 5` registers) -/

/-- First `d`-limb operand of `addCode`, `subCode`, and `truncSubCode` (preserved). -/
abbrev binFlagLeft (d : ℕ) : List (Fin (3 * d + 5)) :=
  Schoolbook.registers (r := 3 * d + 1) 0 d (by omega)

/-- Second `d`-limb operand of `addCode`, `subCode`, and `truncSubCode` (preserved). -/
abbrev binFlagRight (d : ℕ) : List (Fin (3 * d + 5)) :=
  Schoolbook.registers (r := 3 * d + 1) d d (by omega)

/-- `d`-limb output slice of `addCode`, `subCode`, and `truncSubCode`. -/
abbrev binFlagOut (d : ℕ) : List (Fin (3 * d + 5)) :=
  Schoolbook.registers (r := 3 * d + 1) (2 * d) d (by omega)

/-- Carry/borrow output register (`0` or `1`) of `addCode`, `subCode`, and `truncSubCode`. -/
abbrev binFlagBit (d : ℕ) : Fin (3 * d + 5) := ⟨4 + 3 * d, by omega⟩

private theorem binFlagBit_not_mem_out (d : ℕ) : binFlagBit d ∉ binFlagOut d :=
  slice_not_mem_slot (Or.inr (by omega))

private theorem binFlagBit_not_mem_in (d : ℕ) :
    binFlagBit d ∉ binFlagLeft d ++ binFlagRight d := fun h => by
  rcases List.mem_append.mp h with h | h <;>
    exact slice_not_mem_slot (Or.inr (by omega)) h

/-- Uniform runtime-width `d`-limb addition with outgoing carry bit. -/
@[expose] def addCode (d : ℕ) : Code .exact (3 * d + 5) :=
  .seq setupCode
    (.seq (.op (.const carry 0))
      (.seq (addDigits (binFlagLeft d) (binFlagRight d) (binFlagOut d))
        (.op (.copy (binFlagBit d) carry))))

/-- `addCode d` uses only register instructions. -/
theorem addCode_isRegOnlyCode (d : ℕ) : IsRegOnlyCode (addCode d) :=
  ⟨isRegOnly_setupCode, trivial, isRegOnly_addDigits _ _ _, trivial⟩

/-- Execute `d`-limb addition with carry in at most `4 * d + 7` exact instructions (`2 ≤ w`). -/
theorem addCode_exec {w : ℕ} (hw : 2 ≤ w) (d : ℕ) (x : Data (3 * d + 5))
    (ha : Bounded (radix w) x (binFlagLeft d)) (hb : Bounded (radix w) x (binFlagRight d)) :
    ∃ y, ExecWithin w (addCode d) x y (4 * d + 7) ∧
      Bounded (radix w) y (binFlagOut d) ∧ y.regs (binFlagBit d) ≤ 1 ∧
      value (radix w) y (binFlagOut d) + y.regs (binFlagBit d) * radix w ^ d =
        value (radix w) x (binFlagLeft d) + value (radix w) x (binFlagRight d) ∧
      y.mem = x.mem ∧ ∀ i ∈ binFlagLeft d ++ binFlagRight d, y.regs i = x.regs i := by
  obtain ⟨u, hu, hub, _, _, hum, huf⟩ := exec_setupCode hw x
  have hdis : List.Disjoint (binFlagOut d) (binFlagLeft d ++ binFlagRight d) :=
    List.disjoint_append_right.mpr
      ⟨slice_disjoint (Or.inr (by omega)), slice_disjoint (Or.inr (by omega))⟩
  have hin : ∀ i ∈ binFlagLeft d ++ binFlagRight d, IsDigit i := fun i hi => by
    rcases List.mem_append.mp hi with hi | hi <;> exact slice_isDigit _ i hi
  obtain ⟨z, hz, hzb, hzc, hzeq, hzf⟩ := exec_addDigits hw (binFlagLeft d) (binFlagRight d)
    (binFlagOut d) (by simp [Schoolbook.registers]) (by simp [Schoolbook.registers])
    hin (slice_isDigit _) (Schoolbook.nodup_registers _ _ _) hdis (u.set carry 0)
    (by simp [hub])
    (fun i hi => by
      rw [Data.set_regs, Function.update_of_ne (digit_ne (slice_isDigit _ i hi)).2.1,
        huf i (slice_isDigit _ i hi)]
      exact ha i hi)
    (fun i hi => by
      rw [Data.set_regs, Function.update_of_ne (digit_ne (slice_isDigit _ i hi)).2.1,
        huf i (slice_isDigit _ i hi)]
      exact hb i hi)
    (by simp)
  let y := z.set (binFlagBit d) (z.regs carry)
  have hyo : ∀ i ∈ binFlagOut d, y.regs i = z.regs i := fun i hi => by
    simp [y, show i ≠ binFlagBit d from fun h => binFlagBit_not_mem_out d (h ▸ hi)]
  have huc_d {i : Fin (3 * d + 5)} (hi : IsDigit i) : (u.set carry 0).regs i = x.regs i := by
    rw [Data.set_regs, Function.update_of_ne (digit_ne hi).2.1, huf i hi]
  rw [value_congr fun i hi => huc_d (slice_isDigit _ i hi),
    value_congr fun i hi => huc_d (slice_isDigit _ i hi)] at hzeq
  have huc0 : (u.set carry 0).regs carry = 0 := rfl
  rw [huc0, add_zero] at hzeq
  refine ⟨y, (hu.seq ((ExecWithin.const (fits_zero w)).seq (hz.seq ExecWithin.copy))).mono
      (by simp [Schoolbook.registers]; omega),
    fun i hi => hyo i hi ▸ hzb i hi, by simpa [y] using hzc, ?_, hzf.1.trans hum, fun i hi => ?_⟩
  · rw [value_congr hyo]
    simp only [y, Data.set_regs, Function.update_self]
    have hlen_o : (binFlagOut d).length = d := by simp [binFlagOut, Schoolbook.registers]
    rwa [hlen_o] at hzeq
  · have hne : i ≠ binFlagBit d := fun h => binFlagBit_not_mem_in d (h ▸ hi)
    simp only [y, Data.set_regs, Function.update_of_ne hne]
    rw [hzf.digit_regs (hin i hi) fun hm => hdis hm hi]
    exact huc_d (hin i hi)

/-- Uniform runtime-width `d`-limb subtraction with outgoing borrow bit (`0` iff `b ≤ a`). -/
@[expose] def subCode (d : ℕ) : Code .exact (3 * d + 5) :=
  .seq setupCode
    (.seq (ram_exact[ zero ← #1; carry ← #0 ])
      (.seq (subDigits (binFlagLeft d) (binFlagRight d) (binFlagOut d))
        (.op (.copy (binFlagBit d) carry))))

/-- `subCode d` uses only register instructions. -/
theorem subCode_isRegOnlyCode (d : ℕ) : IsRegOnlyCode (subCode d) :=
  ⟨isRegOnly_setupCode, ⟨trivial, trivial⟩, isRegOnly_subDigits _ _ _, trivial⟩

private theorem subCode_exec_aux {w : ℕ} (hw : 2 ≤ w) (d : ℕ) (x : Data (3 * d + 5))
    (ha : Bounded (radix w) x (binFlagLeft d)) (hb : Bounded (radix w) x (binFlagRight d)) :
    ∃ y, ExecWithin w (subCode d) x y (6 * d + 8) ∧
      Bounded (radix w) y (binFlagOut d) ∧ y.regs (binFlagBit d) ≤ 1 ∧ y.regs zero = 1 ∧
      (y.regs (binFlagBit d) = 0 ↔
        value (radix w) x (binFlagRight d) ≤ value (radix w) x (binFlagLeft d)) ∧
      value (radix w) y (binFlagOut d) + value (radix w) x (binFlagRight d) =
        value (radix w) x (binFlagLeft d) + y.regs (binFlagBit d) * radix w ^ d ∧
      y.mem = x.mem ∧ ∀ i ∈ binFlagLeft d ++ binFlagRight d, y.regs i = x.regs i := by
  obtain ⟨u, hu, hub, _, _, hum, huf⟩ := exec_setupCode hw x
  let u₁ := (u.set zero 1).set carry 0
  have hu₁ : ExecWithin (B := .exact) w (ram_exact[ zero ← #1; carry ← #0 ]) u u₁ 2 :=
    (ExecWithin.const (fits_one (by omega))).seq (ExecWithin.const (fits_zero w))
  have hda : List.Disjoint (binFlagOut d) (binFlagLeft d) := slice_disjoint (Or.inr (by omega))
  have hdb : List.Disjoint (binFlagOut d) (binFlagRight d) := slice_disjoint (Or.inr (by omega))
  have hu₁d : ∀ i, IsDigit i → u₁.regs i = x.regs i := fun i hi => by
    rw [Data.set_regs, Function.update_of_ne (digit_ne hi).2.1, Data.set_regs,
      Function.update_of_ne (digit_ne hi).2.2.2, huf i hi]
  obtain ⟨z, hz, hzb, hzc, hzeq, hzf⟩ := exec_subDigits hw (binFlagLeft d) (binFlagRight d)
    (binFlagOut d) (by simp [Schoolbook.registers]) (by simp [Schoolbook.registers])
    (slice_isDigit _) (slice_isDigit _) (slice_isDigit _) (Schoolbook.nodup_registers _ _ _)
    hdb (Or.inr hda) u₁ (by simp [u₁, hub]) (by simp [u₁])
    (fun i hi => hu₁d i (slice_isDigit _ i hi) ▸ ha i hi)
    (fun i hi => hu₁d i (slice_isDigit _ i hi) ▸ hb i hi) (by simp [u₁])
  let y := z.set (binFlagBit d) (z.regs carry)
  have hyo : ∀ i ∈ binFlagOut d, y.regs i = z.regs i := fun i hi => by
    simp [y, show i ≠ binFlagBit d from fun h => binFlagBit_not_mem_out d (h ▸ hi)]
  rw [value_congr fun i hi => hu₁d i (slice_isDigit _ i hi),
    value_congr fun i hi => hu₁d i (slice_isDigit _ i hi)] at hzeq
  have hzb_lt : value (radix w) z (binFlagOut d) < radix w ^ d := by
    have hlt := value_lt_pow hzb
    rwa [show (binFlagOut d).length = d by simp [binFlagOut, Schoolbook.registers]] at hlt
  have hu₁c0 : u₁.regs carry = 0 := rfl
  have hzeq' : value (radix w) z (binFlagOut d) + value (radix w) x (binFlagRight d) =
      value (radix w) x (binFlagLeft d) + z.regs carry * radix w ^ d := by
    have hlen_o : (binFlagOut d).length = d := by simp [binFlagOut, Schoolbook.registers]
    rw [hu₁c0, add_zero, hlen_o] at hzeq
    exact hzeq
  have hiff := borrow_eq_zero_iff hzb_lt hzc hzeq'
  refine ⟨y, (hu.seq (hu₁.seq (hz.seq ExecWithin.copy))).mono
      (by simp [Schoolbook.registers]; omega),
    fun i hi => hyo i hi ▸ hzb i hi, by simpa [y] using hzc,
    by
      rw [Data.set_regs,
        Function.update_of_ne (digit_ne (by dsimp [IsDigit, binFlagBit]; omega)).2.2.2.symm,
      hzf.zero_regs (slice_isDigit _), Data.set_regs, Function.update_of_ne zero_ne_carry,
      Data.set_regs, Function.update_self],
    by simpa [y] using hiff,
    by
      rw [value_congr hyo]
      simpa [y] using hzeq',
    hzf.1.trans hum, fun i hi => ?_⟩
  · have hd : IsDigit i := by
      rcases List.mem_append.mp hi with hi | hi <;> exact slice_isDigit _ i hi
    have hne : i ≠ binFlagBit d := fun h => binFlagBit_not_mem_in d (h ▸ hi)
    have hno : i ∉ binFlagOut d := fun h => by
      rcases List.mem_append.mp hi with hi | hi
      exacts [hda h hi, hdb h hi]
    simp only [y, Data.set_regs, Function.update_of_ne hne]
    exact (hzf.digit_regs hd hno).trans (hu₁d i hd)

/-- Execute `d`-limb subtraction with borrow in at most `6 * d + 8` instructions (`2 ≤ w`),
returning both the borrow-bit equivalence (`0` iff `right ≤ left`) and the unconditional
radix-borrow identity `out + right = left + borrow * radix w ^ d`. -/
theorem subCode_exec {w : ℕ} (hw : 2 ≤ w) (d : ℕ) (x : Data (3 * d + 5))
    (ha : Bounded (radix w) x (binFlagLeft d)) (hb : Bounded (radix w) x (binFlagRight d)) :
    ∃ y, ExecWithin w (subCode d) x y (6 * d + 8) ∧
      Bounded (radix w) y (binFlagOut d) ∧ y.regs (binFlagBit d) ≤ 1 ∧
      (y.regs (binFlagBit d) = 0 ↔
        value (radix w) x (binFlagRight d) ≤ value (radix w) x (binFlagLeft d)) ∧
      value (radix w) y (binFlagOut d) + value (radix w) x (binFlagRight d) =
        value (radix w) x (binFlagLeft d) + y.regs (binFlagBit d) * radix w ^ d ∧
      y.mem = x.mem ∧ ∀ i ∈ binFlagLeft d ++ binFlagRight d, y.regs i = x.regs i := by
  obtain ⟨y, hy, hyb, hyc, _, hiff, hval, hym, hyf⟩ := subCode_exec_aux hw d x ha hb
  exact ⟨y, hy, hyb, hyc, hiff, hval, hym, hyf⟩

/-- Uniform runtime-width `d`-limb truncating subtraction (zeroing the output on borrow). -/
@[expose] def truncSubCode (d : ℕ) : Code .exact (3 * d + 5) :=
  .seq (subCode d) (.branch (.eq (binFlagBit d) zero) (clearCode (binFlagOut d)) .skip)

/-- `truncSubCode d` uses only register instructions. -/
theorem truncSubCode_isRegOnlyCode (d : ℕ) : IsRegOnlyCode (truncSubCode d) :=
  ⟨subCode_isRegOnlyCode d, isRegOnly_clearCode _, trivial⟩

/-- Execute `d`-limb truncating subtraction in at most `7 * d + 10` instructions (`2 ≤ w`). -/
theorem truncSubCode_exec {w : ℕ} (hw : 2 ≤ w) (d : ℕ) (x : Data (3 * d + 5))
    (ha : Bounded (radix w) x (binFlagLeft d)) (hb : Bounded (radix w) x (binFlagRight d)) :
    ∃ y, ExecWithin w (truncSubCode d) x y (7 * d + 10) ∧
      Bounded (radix w) y (binFlagOut d) ∧ y.regs (binFlagBit d) ≤ 1 ∧
      (y.regs (binFlagBit d) = 0 ↔
        value (radix w) x (binFlagRight d) ≤ value (radix w) x (binFlagLeft d)) ∧
      value (radix w) y (binFlagOut d) =
        value (radix w) x (binFlagLeft d) - value (radix w) x (binFlagRight d) ∧
      y.mem = x.mem ∧ ∀ i ∈ binFlagLeft d ++ binFlagRight d, y.regs i = x.regs i := by
  obtain ⟨z, hz, hzb, hzc, hz1, hiff, hval, hzm, hzf⟩ := subCode_exec_aux hw d x ha hb
  by_cases hb0 : z.regs (binFlagBit d) = 0
  · exact ⟨z, (hz.seq (ExecWithin.branch_neg (by simp [hb0, hz1])
        (Cslib.Program.ExecWithin.skip (T := 0)))).mono (by omega),
      hzb, hzc, hiff,
      by
        rw [hb0, zero_mul, add_zero] at hval
        omega,
      hzm, hzf⟩
  · have hb1 : z.regs (binFlagBit d) = 1 := by omega
    obtain ⟨y, hy, hy0, hym, hyf⟩ := exec_clearCode (w := w) (binFlagOut d) z
    have hbit : y.regs (binFlagBit d) = 1 :=
      (hyf _ (slice_not_mem_slot (r := 3 * d + 1) (s := 2 * d) (l := d) (p := 3 * d)
        (Or.inr (by omega)))).trans hb1
    have hgt : value (radix w) x (binFlagLeft d) < value (radix w) x (binFlagRight d) := by
      have := mt hiff.mpr hb0
      omega
    refine ⟨y, (hz.seq (ExecWithin.branch_pos (by simp [hb1, hz1]) hy)).mono
        (by simp [Schoolbook.registers]; omega),
      bounded_zero_of_forall (β := radix w) (Nat.two_pow_pos _) hy0, by omega,
      by simpa [hbit] using hgt,
      (value_eq_zero_of_forall hy0).trans (Nat.sub_eq_zero_of_le hgt.le).symm,
      hym.trans hzm, fun i hi => ?_⟩
    have hno : i ∉ binFlagOut d := fun h => by
      rcases List.mem_append.mp hi with hi | hi
      exacts [slice_disjoint (Or.inr (by omega)) h hi, slice_disjoint (Or.inr (by omega)) h hi]
    exact (hyf i hno).trans (hzf i hi)


end AddSub

end Cslib.WordRAM.Multiword.Exact
