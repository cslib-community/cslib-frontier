/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.BoundedExec
public import CslibFrontier.Computability.WordRAM.Multiword.Bitwise
public import CslibFrontier.Computability.WordRAM.Multiword.Mul
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call

/-!
# Runtime-width multiword arithmetic over the exact basis

Uniform, register-only `Cslib.WordRAM.Code .exact` routines for fixed-width multiword unsigned
arithmetic using the half-word little-endian digit radix `β = Multiword.radix w = 2 ^ (w / 2)`
(`2 ≤ w`). Unlike `WordRAM.Multiword.Difference` and `WordRAM.Multiword.Shift`, which target
`Basis.standard` and bake a static physical width into constants, every routine here discovers the
word width at runtime via `Op.exactWidth` and faults on no admitted input.

Each program satisfies `Cslib.WordRAM.IsRegOnlyCode`, so callers lift executions to any memory
frontier with `ExecBounded.of_execWithin_regOnly`, rename into larger register files via
`ExecWithin.rename_post` or `ExecBounded.rename`, and transport to `Basis.standard` via
`Basis.Simulates.exactStandard`.

All routines reserve `Multiword.Workspace` registers `0..3` as arithmetic scratch and lay out
little-endian operand and output digit slices contiguously from register `4` via
`Schoolbook.registers`. Worst-case instruction bounds depend only on the fixed limb counts.

## Main definitions

* `Cslib.WordRAM.Multiword.Exact.binFlagLeft`, `binFlagRight`, `binFlagOut`, `binFlagBit`,
  `addCode`, `subCode`, `truncSubCode`: `d`-limb addition with carry, subtraction with borrow, and
  truncating subtraction.
* `Cslib.WordRAM.Multiword.Exact.isZeroIn`, `isZeroOut`, `isZeroCode`, `cmpLeft`, `cmpRight`,
  `cmpOut`, `eqCode`, `ltCode`: `d`-limb zero test, equality, and strict order comparisons.
* `Cslib.WordRAM.Multiword.Exact.mulCode`: schoolbook `m`-by-`n`-limb multiplication reusing
  `Schoolbook.leftRegs`, `Schoolbook.rightRegs`, and `Schoolbook.outputRegs`.
* `Cslib.WordRAM.Multiword.Exact.bitwiseLeft`, `bitwiseRight`, `bitwiseOut`, `bitwiseCode`:
  limbwise `and`, `or`, and `xor` for `Bitwise.Supported`.
* `Cslib.WordRAM.Multiword.Exact.shrIn`, `shrAmt`, `shrOut`, `shiftRightCode`, `shlIn`, `shlAmt`,
  `shlOut`, `shlOverflow`, `shiftLeftCode`: variable right shift and overflow-checked variable left
  shift by a single physical-word shift amount without multiplying limb count by `w / 2`.
* `Cslib.WordRAM.Multiword.Exact.pow2Exp`, `pow2Out`, `pow2Code`: `(d + 1)`-limb encoding of
  `2 ^ k` for runtime `k ≤ d * (w / 2)`.
* `Cslib.WordRAM.Multiword.Exact.divModRegs`, `divModDividend`, `divModDivisor`, `divModQuot`,
  `divModRem`, `divModSteps`, `divModCode`: normalized multiword long division and remainder
  (Algorithm D with scalar scale factor `β / (v[k - 1] + 1)` and at most two guarded trial-quotient
  decrements) for arbitrary limb counts `(m, n)` and any nonzero divisor.

## Main results

* `addCode_isRegOnlyCode`, `subCode_isRegOnlyCode`, `truncSubCode_isRegOnlyCode`,
  `isZeroCode_isRegOnlyCode`, `eqCode_isRegOnlyCode`, `ltCode_isRegOnlyCode`,
  `mulCode_isRegOnlyCode`, `bitwiseCode_isRegOnlyCode`, `shiftRightCode_isRegOnlyCode`,
  `shiftLeftCode_isRegOnlyCode`, `pow2Code_isRegOnlyCode`, `divModCode_isRegOnlyCode`:
  every routine executes strictly on registers with no memory access or random sampling.
* `addCode_exec`, `subCode_exec`, `truncSubCode_exec`, `isZeroCode_exec`, `eqCode_exec`,
  `ltCode_exec`, `mulCode_exec`, `bitwiseCode_exec`, `shiftRightCode_exec`, `shiftLeftCode_exec`,
  `pow2Code_exec`, `divModCode_exec`: width-uniform `ExecWithin` bounds, half-word output digit
  bounds, exact radix-value postconditions, memory preservation, and input-register framing.

## References

* [Hagerup1998] Torben Hagerup, *Sorting and Searching on the Word RAM*, STACS 1998.
-/

public section

namespace Cslib.WordRAM.Multiword.Exact

open Workspace

section Helpers

variable {r : ℕ}

private theorem fits_two {w : ℕ} (hw : 2 ≤ w) : Fits w 2 :=
  lt_of_lt_of_le (by decide : 2 < 2 ^ 2) (Nat.pow_le_pow_right (by decide) hw)

private theorem fits_pred_radix {w : ℕ} (hw : 2 ≤ w) : Fits w (radix w - 1) :=
  (radix_fits hw).of_le (Nat.sub_le _ _)

private theorem two_mul_pred_add_one_fits {w : ℕ} (hw : 2 ≤ w) {a b c : ℕ}
    (ha : a < radix w) (hb : b < radix w) (hc : c ≤ 1) : Fits w (a + b + c) := by
  have hβ : 2 ≤ radix w := one_lt_radix hw
  have hsq : radix w ^ 2 ≤ 2 ^ w := radix_sq_le w
  change a + b + c < 2 ^ w
  nlinarith

private theorem radix_add_digit_fits {w : ℕ} (hw : 2 ≤ w) {a : ℕ}
    (ha : a < radix w) : Fits w (radix w + a) := by
  have hβ : 2 ≤ radix w := one_lt_radix hw
  have hsq : radix w ^ 2 ≤ 2 ^ w := radix_sq_le w
  change radix w + a < 2 ^ w
  nlinarith

private theorem value_lt_pow {β : ℕ} (hβ : 0 < β) {x : Data r} {ds : List (Fin r)}
    (hd : Bounded β x ds) : value β x ds < β ^ ds.length := by
  simpa only [value, List.length_map] using
    Nat.ofDigits_lt_base_pow_length_of_pos hβ (ds.map x.regs) (List.forall_mem_map.mpr hd)

private theorem value_append (β : ℕ) (x : Data r) (as bs : List (Fin r)) :
    value β x (as ++ bs) = value β x as + β ^ as.length * value β x bs := by
  simp only [value, List.map_append, Nat.ofDigits_append, List.length_map]

private theorem value_singleton (β : ℕ) (x : Data r) (d : Fin r) :
    value β x [d] = x.regs d := by
  simp only [value, List.map_singleton, Nat.ofDigits_singleton]

private theorem value_eq_zero_iff {β : ℕ} (hβ : 0 < β) {x : Data r} {ds : List (Fin r)} :
    value β x ds = 0 ↔ ∀ d ∈ ds, x.regs d = 0 := by
  induction ds with
  | nil => simp [value]
  | cons d ds ih =>
    rw [value_cons, Nat.add_eq_zero_iff, mul_eq_zero, ih]
    simp [hβ.ne']

private theorem bounded_zero_of_forall {β : ℕ} (hβ : 0 < β) {x : Data r} {ds : List (Fin r)}
    (h : ∀ d ∈ ds, x.regs d = 0) : Bounded β x ds :=
  fun d hd => (h d hd).symm ▸ hβ

private theorem bounded_mono {β : ℕ} {x : Data r} {as bs : List (Fin r)}
    (h : Bounded β x bs) (hsub : as ⊆ bs) : Bounded β x as :=
  fun i hi => h i (hsub hi)

private theorem value_take_eq_of_getLast_zero {β : ℕ} {x : Data r} {ds : List (Fin r)} {k : ℕ}
    (hlen : ds.length = k + 1) (hz : x.regs ds[k] = 0) :
    value β x (ds.take k) = value β x ds := by
  have hsplit : ds.take k ++ [ds[k]] = ds := by
    have h := List.take_succ_eq_append_getElem (l := ds) (i := k) (by omega)
    rw [← h, ← hlen, List.take_length]
  conv_rhs => rw [← hsplit]
  rw [value_append, value_singleton, hz, mul_zero, add_zero]

private theorem slice_isDigit {start len : ℕ} (h : start + len ≤ r) :
    ∀ i ∈ Schoolbook.registers start len h, IsDigit i :=
  fun _ hi => Nat.le_trans (Nat.le_add_right 4 start) (Schoolbook.registers_bounds hi).1

private theorem slice_disjoint {s₁ l₁ s₂ l₂ : ℕ} {h₁ : s₁ + l₁ ≤ r} {h₂ : s₂ + l₂ ≤ r}
    (hsep : s₁ + l₁ ≤ s₂ ∨ s₂ + l₂ ≤ s₁) :
    List.Disjoint (Schoolbook.registers s₁ l₁ h₁) (Schoolbook.registers s₂ l₂ h₂) := by
  refine List.disjoint_left.mpr fun i hi₁ hi₂ => ?_
  have b₁ := Schoolbook.registers_bounds hi₁
  have b₂ := Schoolbook.registers_bounds hi₂
  omega

private theorem slice_not_mem_slot {s l p : ℕ} {hs : s + l ≤ r} {hp : 4 + p < r + 4}
    (hsep : p < s ∨ s + l ≤ p) :
    (⟨4 + p, hp⟩ : Fin (r + 4)) ∉ Schoolbook.registers s l hs := by
  intro hi
  have b := Schoolbook.registers_bounds hi
  dsimp only at b
  omega

/-! ### Shared private exact-basis building blocks -/

@[local simp] private theorem total_ne_carry : (total : Fin (r + 4)) ≠ carry := by simp
@[local simp] private theorem carry_ne_total : (carry : Fin (r + 4)) ≠ total := total_ne_carry.symm
@[local simp] private theorem total_ne_base : (total : Fin (r + 4)) ≠ base := by simp
@[local simp] private theorem base_ne_total : (base : Fin (r + 4)) ≠ total := total_ne_base.symm
@[local simp] private theorem total_ne_zero : (total : Fin (r + 4)) ≠ zero := by simp
@[local simp] private theorem zero_ne_total : (zero : Fin (r + 4)) ≠ total := total_ne_zero.symm
@[local simp] private theorem carry_ne_base : (carry : Fin (r + 4)) ≠ base := by simp
@[local simp] private theorem base_ne_carry : (base : Fin (r + 4)) ≠ carry := carry_ne_base.symm
@[local simp] private theorem carry_ne_zero : (carry : Fin (r + 4)) ≠ zero := by simp
@[local simp] private theorem zero_ne_carry : (zero : Fin (r + 4)) ≠ carry := carry_ne_zero.symm
@[local simp] private theorem base_ne_zero : (base : Fin (r + 4)) ≠ zero := by simp
@[local simp] private theorem zero_ne_base : (zero : Fin (r + 4)) ≠ base := base_ne_zero.symm

private theorem execSkip {w : ℕ} {x : Data (r + 4)} : ExecWithin (B := .exact) w .skip x x 0 :=
  ⟨0, le_rfl, Program.Exec.skip⟩

private def setupCode : Code .exact (r + 4) := ram_exact[
  total ← width%;
  carry ← #2;
  zero ← total / carry;
  carry ← #1;
  base ← carry <<< zero ]

private theorem isRegOnly_setupCode : IsRegOnlyCode (setupCode (r := r)) := by
  simp [setupCode, IsRegOnlyCode, IsRegOnlyOp, Op.exactWidth, Op.exactBin]

private theorem exec_setupCode {w : ℕ} (hw : 2 ≤ w) (x : Data (r + 4)) :
    ∃ y, ExecWithin w setupCode x y 5 ∧
      y.regs base = radix w ∧ y.regs zero = w / 2 ∧ y.regs carry = 1 ∧
      y.mem = x.mem ∧ ∀ i, IsDigit i → y.regs i = x.regs i := by
  have h2 := fits_two hw
  have h1 : Fits w 1 := fits_one (by omega)
  have hh : Fits w (w / 2) := (fits_self w).of_le (Nat.div_le_self w 2)
  have hsh : 1 <<< (w / 2) = radix w := by
    rw [Nat.shiftLeft_eq, one_mul]
    rfl
  wram_exec [setupCode, fits_self w, h2, h1, hh, radix_fits hw, hsh]
  refine ⟨by wram_simp, by wram_simp, by wram_simp, rfl, fun i hi => ?_⟩
  obtain ⟨ht, hc, hb, hz⟩ := digit_ne hi
  wram_simp

/-- Zero a list of registers with no workspace writes. -/
private def clearCode : List (Fin (r + 4)) → Code .exact (r + 4)
  | [] => .skip
  | d :: ds => .seq (.op (.const d 0)) (clearCode ds)

private theorem isRegOnly_clearCode (ds : List (Fin (r + 4))) : IsRegOnlyCode (clearCode ds) := by
  induction ds with
  | nil => trivial
  | cons _ _ ih => exact ⟨trivial, ih⟩

private theorem exec_clearCode {w : ℕ} (ds : List (Fin (r + 4))) (hnd : ds.Nodup)
    (x : Data (r + 4)) :
    ∃ y, ExecWithin w (clearCode ds) x y ds.length ∧
      (∀ d ∈ ds, y.regs d = 0) ∧ y.mem = x.mem ∧ ∀ i ∉ ds, y.regs i = x.regs i := by
  induction ds generalizing x with
  | nil => exact ⟨x, execSkip, by simp, rfl, fun _ _ => rfl⟩
  | cons d ds ih =>
    obtain ⟨hdnot, hnd'⟩ := List.nodup_cons.mp hnd
    obtain ⟨y, hy, hy0, hym, hyf⟩ := ih hnd' (x.set d 0)
    refine ⟨y, ?_, fun i hi => ?_, hym, fun i hi => ?_⟩
    · simpa [clearCode, Nat.add_comm] using
        (ExecWithin.const (B := .exact) (fits_zero w)).seq hy
    · rcases List.mem_cons.mp hi with rfl | hi
      · rw [hyf i hdnot]
        simp
      · exact hy0 i hi
    · rw [hyf i (List.not_mem_of_not_mem_cons hi)]
      simp [List.ne_of_not_mem_cons hi]

/-- Copy equal-length disjoint register lists with no workspace writes. -/
private def copyCode :
    List (Fin (r + 4)) → List (Fin (r + 4)) → Code .exact (r + 4)
  | a :: as, d :: ds => .seq (.op (.copy d a)) (copyCode as ds)
  | _, _ => .skip

private theorem isRegOnly_copyCode (as ds : List (Fin (r + 4))) :
    IsRegOnlyCode (copyCode as ds) := by
  induction as generalizing ds with
  | nil => trivial
  | cons _ _ ih =>
    cases ds with
    | nil => trivial
    | cons _ ds => exact ⟨trivial, ih ds⟩

private theorem exec_copyCode {w : ℕ} (as ds : List (Fin (r + 4)))
    (hlen : as.length = ds.length) (hnd : ds.Nodup) (hdis : List.Disjoint ds as)
    (x : Data (r + 4)) :
    ∃ y, ExecWithin w (copyCode as ds) x y ds.length ∧
      ds.map y.regs = as.map x.regs ∧ y.mem = x.mem ∧ ∀ i ∉ ds, y.regs i = x.regs i := by
  induction as generalizing ds x with
  | nil =>
    obtain rfl : ds = [] := List.eq_nil_of_length_eq_zero hlen.symm
    exact ⟨x, execSkip, rfl, rfl, fun _ _ => rfl⟩
  | cons a as ih =>
    obtain ⟨d, ds, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen.symm
    obtain ⟨hdnot, hnd'⟩ := List.nodup_cons.mp hnd
    have hdis' : List.Disjoint ds as :=
      fun i hi hj => hdis (List.mem_cons_of_mem d hi) (List.mem_cons_of_mem a hj)
    obtain ⟨y, hy, hymap, hym, hyf⟩ := ih ds (by simpa using hlen) hnd' hdis' (x.set d (x.regs a))
    refine ⟨y, ?_, ?_, hym, fun i hi => ?_⟩
    · simpa [copyCode, Nat.add_comm] using (ExecWithin.copy (B := .exact)).seq hy
    · refine congrArg₂ List.cons (by rw [hyf d hdnot]; simp) (hymap.trans ?_)
      refine List.map_congr_left fun i hi => ?_
      have hne : i ≠ d := fun h => hdis (h ▸ List.mem_cons_self) (List.mem_cons_of_mem a hi)
      simp [hne]
    · rw [hyf i (List.not_mem_of_not_mem_cons hi)]
      simp [List.ne_of_not_mem_cons hi]

/-- Copy `src` into `dst.take src.length` and zero `dst.drop src.length`. -/
private def copyPadCode (src dst : List (Fin (r + 4))) : Code .exact (r + 4) :=
  .seq (copyCode src (dst.take src.length)) (clearCode (dst.drop src.length))

private theorem isRegOnly_copyPadCode (src dst : List (Fin (r + 4))) :
    IsRegOnlyCode (copyPadCode src dst) :=
  ⟨isRegOnly_copyCode _ _, isRegOnly_clearCode _⟩

private theorem exec_copyPadCode {w : ℕ} (src dst : List (Fin (r + 4)))
    (hlen : src.length ≤ dst.length) (hnd : dst.Nodup) (hdis : List.Disjoint dst src)
    (x : Data (r + 4)) (hsrc : Bounded (radix w) x src) :
    ∃ y, ExecWithin w (copyPadCode src dst) x y dst.length ∧
      Bounded (radix w) y dst ∧ value (radix w) y dst = value (radix w) x src ∧
      y.mem = x.mem ∧ ∀ i ∉ dst, y.regs i = x.regs i := by
  have hsplit : dst.take src.length ++ dst.drop src.length = dst := List.take_append_drop _ _
  have hnd' := List.nodup_append.mp (hsplit ▸ hnd)
  have hlt : (dst.take src.length).length = src.length := List.length_take_of_le hlen
  obtain ⟨z, hz, hzmap, hzm, hzf⟩ := exec_copyCode (w := w) src (dst.take src.length) hlt.symm
    hnd'.1 (fun i hi hj => hdis (List.mem_of_mem_take hi) hj) x
  obtain ⟨y, hy, hy0, hym, hyf⟩ := exec_clearCode (w := w) (dst.drop src.length) hnd'.2.1 z
  have hlo : (dst.take src.length).map y.regs = src.map x.regs := by
    rw [← hzmap]
    exact List.map_congr_left fun i hi => hyf i fun hd => hnd'.2.2 i hi i hd rfl
  refine ⟨y, (hz.seq hy).mono (by simp; omega), fun i hi => ?_, ?_, hym.trans hzm, fun i hi => ?_⟩
  · rw [← hsplit, List.mem_append] at hi
    rcases hi with hi | hi
    · obtain ⟨j, hj, hjeq⟩ := List.mem_map.mp (hlo ▸ List.mem_map_of_mem (f := y.regs) hi)
      exact hjeq ▸ hsrc j hj
    · rw [hy0 i hi]
      exact Nat.two_pow_pos _
  · conv_lhs => rw [← hsplit]
    rw [value_append, value, hlo, value_eq_zero_of_forall hy0, mul_zero, add_zero]
    rfl
  · rw [hyf i (fun hm => hi (List.mem_of_mem_drop hm)),
      hzf i (fun hm => hi (List.mem_of_mem_take hm))]

/-! ### Addition -/

private def addCell (a b dst : Fin (r + 4)) : Code .exact (r + 4) := ram_exact[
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

private def addDigits :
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
    exact ⟨x, execSkip, by simp [Bounded], hc, by simp [value], ⟨rfl, fun _ _ _ _ => rfl⟩⟩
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

private def subCell (a b dst : Fin (r + 4)) : Code .exact (r + 4) := ram_exact[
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
    have hmd := Nat.mod_add_div t (radix w)
    have hmul : radix w * (1 - t / radix w) + radix w * (t / radix w) = radix w := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hq, mul_one]
    change t % radix w + x.regs b + x.regs carry = x.regs a + radix w * (1 - t / radix w)
    omega
  · simp only [List.mem_singleton] at hi
    wram_simp

private def subDigits :
    List (Fin (r + 4)) → List (Fin (r + 4)) → List (Fin (r + 4)) → Code .exact (r + 4)
  | a :: as, b :: bs, d :: ds => .seq (subCell a b d) (subDigits as bs ds)
  | _, _, _ => .skip

private theorem isRegOnly_subDigits (as bs ds : List (Fin (r + 4))) :
    IsRegOnlyCode (subDigits as bs ds) := by
  induction as generalizing bs ds with
  | nil => trivial
  | cons _ _ ih =>
    cases bs <;> cases ds <;> first
      | trivial
      | exact ⟨by simp [subCell, IsRegOnlyCode, IsRegOnlyOp, Op.exactBin], ih _ _⟩

private theorem exec_subDigits {w : ℕ} (hw : 2 ≤ w) (as bs ds : List (Fin (r + 4)))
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
    exact ⟨x, execSkip, by simp [Bounded], hc, by simp [value], ⟨rfl, fun _ _ _ _ => rfl⟩⟩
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

private theorem borrow_eq_zero_iff {B a b out borrow : ℕ} (hout : out < B)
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

/-! ### Comparisons -/

private def isZeroAux (out : Fin (r + 4)) : List (Fin (r + 4)) → Code .exact (r + 4)
  | [] => .skip
  | a :: as => .seq (.branch (.eq a zero) .skip (.op (.const out 0))) (isZeroAux out as)

private theorem isRegOnly_isZeroAux (out : Fin (r + 4)) (as : List (Fin (r + 4))) :
    IsRegOnlyCode (isZeroAux out as) := by
  induction as with
  | nil => trivial
  | cons _ _ ih => exact ⟨⟨trivial, trivial⟩, ih⟩

private theorem exec_isZeroAux {w : ℕ} (out : Fin (r + 4)) (as : List (Fin (r + 4)))
    (hdis : out ∉ as) (ho_z : out ≠ zero) (x : Data (r + 4))
    (hz : x.regs zero = 0) (ho : x.regs out ≤ 1) :
    ∃ y, ExecWithin w (isZeroAux out as) x y (3 * as.length) ∧
      y.regs out ≤ 1 ∧ (y.regs out = 1 ↔ x.regs out = 1 ∧ ∀ a ∈ as, x.regs a = 0) ∧
      y.mem = x.mem ∧ ∀ i, i ≠ out → y.regs i = x.regs i := by
  induction as generalizing x with
  | nil => exact ⟨x, execSkip, ho, by simp, rfl, fun _ _ => rfl⟩
  | cons a as ih =>
    have hne : a ≠ out := fun h => hdis (h ▸ List.mem_cons_self)
    have hnot : out ∉ as := fun h => hdis (List.mem_cons_of_mem a h)
    let x₁ := if x.regs a = 0 then x else x.set out 0
    have hstep : ExecWithin (B := .exact) w
        (.branch (.eq a zero) .skip (.op (.const out 0))) x x₁ 3 := by
      by_cases ha0 : x.regs a = 0
      · simpa [x₁, ha0] using
          (ExecWithin.branch_pos (B := .exact) (by simp [hz, ha0]) execSkip).mono (by omega)
      · simpa [x₁, ha0] using
          ExecWithin.branch_neg (B := .exact) (by simp [hz, ha0])
            (ExecWithin.const (fits_zero w))
    have hx₁z : x₁.regs zero = 0 := by
      by_cases ha0 : x.regs a = 0 <;> simp [x₁, ha0, hz, ho_z.symm]
    have hx₁o : x₁.regs out ≤ 1 := by
      by_cases ha0 : x.regs a = 0 <;> simp [x₁, ha0, ho]
    have hx₁f : ∀ i, i ≠ out → x₁.regs i = x.regs i := fun i hi => by
      by_cases ha0 : x.regs a = 0 <;> simp [x₁, ha0, hi]
    obtain ⟨y, hy, hyo, hyiff, hym, hyf⟩ := ih hnot x₁ hx₁z hx₁o
    refine ⟨y, (hstep.seq hy).mono (by simp; omega), hyo, ?_, ?_,
      fun i hi => (hyf i hi).trans (hx₁f i hi)⟩
    · rw [hyiff, List.forall_mem_cons]
      by_cases ha0 : x.regs a = 0 <;> simp [x₁, ha0]
    · by_cases ha0 : x.regs a = 0
      · simpa [x₁, ha0] using hym
      · simpa [x₁, ha0] using hym

private def eqAux (out : Fin (r + 4)) :
    List (Fin (r + 4)) → List (Fin (r + 4)) → Code .exact (r + 4)
  | a :: as, b :: bs => .seq (.branch (.eq a b) .skip (.op (.const out 0))) (eqAux out as bs)
  | _, _ => .skip

private theorem isRegOnly_eqAux (out : Fin (r + 4)) (as bs : List (Fin (r + 4))) :
    IsRegOnlyCode (eqAux out as bs) := by
  induction as generalizing bs with
  | nil => trivial
  | cons _ _ ih =>
    cases bs with
    | nil => trivial
    | cons _ bs => exact ⟨⟨trivial, trivial⟩, ih bs⟩

private theorem exec_eqAux {w : ℕ} (out : Fin (r + 4)) (as bs : List (Fin (r + 4)))
    (hlen : as.length = bs.length) (hdis : out ∉ as ++ bs)
    (x : Data (r + 4)) (ho : x.regs out ≤ 1) :
    ∃ y, ExecWithin w (eqAux out as bs) x y (3 * as.length) ∧
      y.regs out ≤ 1 ∧ (y.regs out = 1 ↔ x.regs out = 1 ∧ as.map x.regs = bs.map x.regs) ∧
      y.mem = x.mem ∧ ∀ i, i ≠ out → y.regs i = x.regs i := by
  induction as generalizing bs x with
  | nil =>
    obtain rfl := List.eq_nil_of_length_eq_zero hlen.symm
    exact ⟨x, execSkip, ho, by simp, rfl, fun _ _ => rfl⟩
  | cons a as ih =>
    obtain ⟨b, bs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen.symm
    have hnot : out ∉ as ++ bs := fun h =>
      hdis (by simp only [List.mem_append, List.mem_cons] at h ⊢; tauto)
    let x₁ := if x.regs a = x.regs b then x else x.set out 0
    have hstep : ExecWithin (B := .exact) w
        (.branch (.eq a b) .skip (.op (.const out 0))) x x₁ 3 := by
      by_cases hab : x.regs a = x.regs b
      · simpa [x₁, hab] using
          (ExecWithin.branch_pos (B := .exact) (by simp [hab]) execSkip).mono (by omega)
      · simpa [x₁, hab] using
          ExecWithin.branch_neg (B := .exact) (by simp [hab]) (ExecWithin.const (fits_zero w))
    have hx₁f : ∀ i, i ≠ out → x₁.regs i = x.regs i := fun i hi => by
      by_cases hab : x.regs a = x.regs b <;> simp [x₁, hab, hi]
    obtain ⟨y, hy, hyo, hyiff, hym, hyf⟩ := ih bs (by simpa using hlen) hnot x₁
      (by by_cases hab : x.regs a = x.regs b <;> simp [x₁, hab, ho])
    have hma : as.map x₁.regs = as.map x.regs :=
      List.map_congr_left fun i hi => hx₁f i (fun h => hnot (h ▸ List.mem_append_left _ hi))
    have hmb : bs.map x₁.regs = bs.map x.regs :=
      List.map_congr_left fun i hi => hx₁f i (fun h => hnot (h ▸ List.mem_append_right _ hi))
    refine ⟨y, (hstep.seq hy).mono (by simp; omega), hyo, ?_, ?_,
      fun i hi => (hyf i hi).trans (hx₁f i hi)⟩
    · rw [hyiff, hma, hmb]
      by_cases hab : x.regs a = x.regs b <;> simp [x₁, hab]
    · by_cases hab : x.regs a = x.regs b
      · simpa [x₁, hab] using hym
      · simpa [x₁, hab] using hym

/-- Low-to-high strict comparison updating `out` with the tie-breaking state from lower limbs. -/
private def ltAux (out : Fin (r + 4)) :
    List (Fin (r + 4)) → List (Fin (r + 4)) → Code .exact (r + 4)
  | a :: as, b :: bs =>
    .seq (.branch (.lt a b) (.op (.const out 1))
      (.branch (.lt b a) (.op (.const out 0)) .skip))
      (ltAux out as bs)
  | _, _ => .skip

private theorem isRegOnly_ltAux (out : Fin (r + 4)) (as bs : List (Fin (r + 4))) :
    IsRegOnlyCode (ltAux out as bs) := by
  induction as generalizing bs with
  | nil => trivial
  | cons _ _ ih =>
    cases bs with
    | nil => trivial
    | cons _ bs => exact ⟨⟨trivial, ⟨trivial, trivial⟩⟩, ih bs⟩

private theorem exec_ltAux {w : ℕ} (hw : 1 ≤ w) (out : Fin (r + 4))
    (as bs : List (Fin (r + 4))) (hlen : as.length = bs.length) (hdis : out ∉ as ++ bs)
    (x : Data (r + 4)) (ha : Bounded (radix w) x as) (hb : Bounded (radix w) x bs)
    (ho : x.regs out ≤ 1) :
    ∃ y, ExecWithin w (ltAux out as bs) x y (4 * as.length) ∧
      y.regs out ≤ 1 ∧
      (y.regs out = 1 ↔ value (radix w) x as < value (radix w) x bs ∨
        (value (radix w) x as = value (radix w) x bs ∧ x.regs out = 1)) ∧
      y.mem = x.mem ∧ ∀ i, i ≠ out → y.regs i = x.regs i := by
  induction as generalizing bs x with
  | nil =>
    obtain rfl := List.eq_nil_of_length_eq_zero hlen.symm
    exact ⟨x, execSkip, ho, by simp [value], rfl, fun _ _ => rfl⟩
  | cons a as ih =>
    obtain ⟨b, bs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen.symm
    have hnot : out ∉ as ++ bs := fun h =>
      hdis (by simp only [List.mem_append, List.mem_cons] at h ⊢; tauto)
    have ha0 := ha a List.mem_cons_self
    have hb0 := hb b List.mem_cons_self
    let x₁ := if x.regs a < x.regs b then x.set out 1
      else if x.regs b < x.regs a then x.set out 0 else x
    have hstep : ExecWithin (B := .exact) w (.branch (.lt a b) (.op (.const out 1))
        (.branch (.lt b a) (.op (.const out 0)) .skip)) x x₁ 4 := by
      dsimp only [x₁]
      split_ifs with h1 h2
      · exact (ExecWithin.branch_pos (by simp [h1])
          (ExecWithin.const (fits_one (by omega)))).mono (by omega)
      · exact ExecWithin.branch_neg (by simp [h1])
          (ExecWithin.branch_pos (by simp [h2]) (ExecWithin.const (fits_zero w)))
      · exact ExecWithin.branch_neg (by simp [h1])
          (ExecWithin.branch_neg (by simp [h2]) execSkip)
    have hx₁f : ∀ i, i ≠ out → x₁.regs i = x.regs i := fun i hi => by
      dsimp only [x₁]
      split_ifs <;> simp [hi]
    have hx₁a : ∀ i ∈ as, x₁.regs i = x.regs i := fun i hi =>
      hx₁f i (fun h => hnot (h ▸ List.mem_append_left _ hi))
    have hx₁b : ∀ i ∈ bs, x₁.regs i = x.regs i := fun i hi =>
      hx₁f i (fun h => hnot (h ▸ List.mem_append_right _ hi))
    obtain ⟨y, hy, hyo, hyiff, hym, hyf⟩ := ih bs (by simpa using hlen) hnot x₁
      (fun i hi => hx₁a i hi ▸ ha i (List.mem_cons_of_mem a hi))
      (fun i hi => hx₁b i hi ▸ hb i (List.mem_cons_of_mem b hi))
      (by dsimp only [x₁]; split_ifs <;> simp [ho])
    refine ⟨y, (hstep.seq hy).mono (by simp; omega), hyo, ?_, ?_,
      fun i hi => (hyf i hi).trans (hx₁f i hi)⟩
    · rw [hyiff, value_congr hx₁a, value_congr hx₁b, value_cons, value_cons]
      have hβ : 0 < radix w := Nat.two_pow_pos (w / 2)
      dsimp only [x₁]
      rcases lt_trichotomy (value (radix w) x as) (value (radix w) x bs) with hlt | heq | hgt
      · have hlt_val : x.regs a + radix w * value (radix w) x as <
            x.regs b + radix w * value (radix w) x bs := by
          have hmul : (value (radix w) x as + 1) * radix w ≤ value (radix w) x bs * radix w :=
            Nat.mul_le_mul_right _ hlt
          rw [Nat.add_mul, one_mul] at hmul
          nlinarith
        split_ifs <;> simp [hlt, hlt_val]
      · rw [heq]
        split_ifs with h1 h2
        · simp [h1]
        · simp
          omega
        · simp [show x.regs a = x.regs b by omega]
      · have hgt_val : x.regs b + radix w * value (radix w) x bs <
            x.regs a + radix w * value (radix w) x as := by
          have hmul : (value (radix w) x bs + 1) * radix w ≤ value (radix w) x as * radix w :=
            Nat.mul_le_mul_right _ hgt
          rw [Nat.add_mul, one_mul] at hmul
          nlinarith
        split_ifs <;> simp [hgt.not_gt, hgt.ne', hgt_val.not_gt, hgt_val.ne']
    · dsimp only [x₁] at hym
      split_ifs at hym <;> exact hym

private def cmpLtCode (as bs : List (Fin (r + 4))) (out : Fin (r + 4)) :
    Code .exact (r + 4) :=
  .seq (.op (.const out 0)) (ltAux out as bs)

private theorem exec_cmpLtCode {w : ℕ} (hw : 1 ≤ w) (as bs : List (Fin (r + 4)))
    (out : Fin (r + 4)) (hlen : as.length = bs.length) (hdis : out ∉ as ++ bs)
    (x : Data (r + 4)) (ha : Bounded (radix w) x as) (hb : Bounded (radix w) x bs) :
    ∃ y, ExecWithin w (cmpLtCode as bs out) x y (4 * as.length + 1) ∧
      y.regs out ≤ 1 ∧ (y.regs out = 1 ↔ value (radix w) x as < value (radix w) x bs) ∧
      y.mem = x.mem ∧ ∀ i, i ≠ out → y.regs i = x.regs i := by
  have hxa : ∀ i ∈ as, (x.set out 0).regs i = x.regs i := fun i hi => by
    have : i ≠ out := fun h => hdis (h ▸ List.mem_append_left _ hi)
    simp [this]
  have hxb : ∀ i ∈ bs, (x.set out 0).regs i = x.regs i := fun i hi => by
    have : i ≠ out := fun h => hdis (h ▸ List.mem_append_right _ hi)
    simp [this]
  obtain ⟨y, hy, hyo, hyiff, hym, hyf⟩ := exec_ltAux hw out as bs hlen hdis (x.set out 0)
    (fun i hi => hxa i hi ▸ ha i hi) (fun i hi => hxb i hi ▸ hb i hi) (by simp)
  rw [value_congr hxa, value_congr hxb] at hyiff
  refine ⟨y, ((ExecWithin.const (fits_zero w)).seq hy).mono (by omega), hyo,
    by simpa using hyiff, hym, fun i hi => (hyf i hi).trans (by simp [hi])⟩

/-! ### Multiply-add row and schoolbook rows -/

private def mulAddCell (a b dst : Fin (r + 4)) : Code .exact (r + 4) := ram_exact[
  total ← a * b;
  total ← total + dst;
  total ← total + carry;
  dst ← total % base;
  carry ← total / base ]

private theorem exec_mulAddCell {w : ℕ} (x : Data (r + 4)) (a b dst : Fin (r + 4))
    (hd : IsDigit dst) (hbase : x.regs base = radix w)
    (ha : x.regs a < radix w) (hb : x.regs b < radix w)
    (hx : x.regs dst < radix w) (hc : x.regs carry < radix w) :
    ∃ y, ExecWithin w (mulAddCell a b dst) x y 5 ∧
      y.regs dst < radix w ∧ y.regs carry < radix w ∧
      y.regs dst + radix w * y.regs carry = x.regs a * x.regs b + x.regs dst + x.regs carry ∧
      Frame x y [dst] := by
  obtain ⟨hdt, hdc, hdb, _⟩ := digit_ne hd
  have hβ : 0 < radix w := Nat.two_pow_pos _
  have hs := limb_update_fits ha hb hx hc
  have h1 : Fits w (x.regs a * x.regs b) := hs.of_le (by omega)
  have h2 : Fits w (x.regs a * x.regs b + x.regs dst) := hs.of_le (by omega)
  wram_exec [mulAddCell, hbase, hs, h1, h2]
  refine ⟨?_, ?_, ?_, rfl, fun i hi _ _ => ?_⟩
  · wram_simp
    exact Nat.mod_lt _ hβ
  · wram_simp
    exact (Nat.div_lt_iff_lt_mul hβ).mpr
      (by simpa only [pow_two] using limb_update_lt_sq ha hb hx hc)
  · wram_simp
    exact Nat.mod_add_div _ _
  · simp only [List.mem_singleton] at hi
    wram_simp

private def mulAddRow (a : Fin (r + 4)) :
    List (Fin (r + 4)) → List (Fin (r + 4)) → Code .exact (r + 4)
  | b :: bs, d :: ds => .seq (mulAddCell a b d) (mulAddRow a bs ds)
  | _, _ => .skip

private theorem isRegOnly_mulAddRow (a : Fin (r + 4)) (bs ds : List (Fin (r + 4))) :
    IsRegOnlyCode (mulAddRow a bs ds) := by
  induction bs generalizing ds with
  | nil => trivial
  | cons _ _ ih =>
    cases ds with
    | nil => trivial
    | cons _ ds =>
      exact ⟨by simp [mulAddCell, IsRegOnlyCode, IsRegOnlyOp, Op.exactBin], ih ds⟩

private theorem exec_mulAddRow {w : ℕ} (a : Fin (r + 4)) (bs ds : List (Fin (r + 4)))
    (hlen : bs.length = ds.length) (ha_d : IsDigit a) (hbs : ∀ b ∈ bs, IsDigit b)
    (hds : ∀ d ∈ ds, IsDigit d) (hnd : ds.Nodup) (ha_not : a ∉ ds)
    (hdis : List.Disjoint ds bs) (x : Data (r + 4)) (hbase : x.regs base = radix w)
    (ha : x.regs a < radix w) (hb : Bounded (radix w) x bs)
    (hd : Bounded (radix w) x ds) (hc : x.regs carry < radix w) :
    ∃ y, ExecWithin w (mulAddRow a bs ds) x y (5 * ds.length) ∧
      Bounded (radix w) y ds ∧ y.regs carry < radix w ∧
      value (radix w) y ds + radix w ^ ds.length * y.regs carry =
        x.regs a * value (radix w) x bs + value (radix w) x ds + x.regs carry ∧
      Frame x y ds := by
  induction bs generalizing ds x with
  | nil =>
    obtain rfl := List.eq_nil_of_length_eq_zero hlen.symm
    exact ⟨x, execSkip, by simp [Bounded], hc, by simp [value], ⟨rfl, fun _ _ _ _ => rfl⟩⟩
  | cons b bs ih =>
    obtain ⟨d, ds, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen.symm
    obtain ⟨hdnot, hnd'⟩ := List.nodup_cons.mp hnd
    have hd0 : IsDigit d := hds d List.mem_cons_self
    have hds' : ∀ i ∈ ds, IsDigit i := fun i hi => hds i (List.mem_cons_of_mem d hi)
    have hdis_b : ∀ i ∈ bs, i ∉ [d] := fun i hi hm =>
      hdis (List.mem_singleton.mp hm ▸ List.mem_cons_self) (List.mem_cons_of_mem b hi)
    obtain ⟨z, hz, hzd, hzc, hzeq, hzf⟩ := exec_mulAddCell x a b d hd0 hbase ha
      (hb b List.mem_cons_self) (hd d List.mem_cons_self) hc
    have hza : z.regs a = x.regs a := hzf.digit_regs ha_d (by simp [List.ne_of_not_mem_cons ha_not])
    have hzb : ∀ i ∈ bs, z.regs i = x.regs i := fun i hi =>
      hzf.digit_regs (hbs i (List.mem_cons_of_mem b hi)) (hdis_b i hi)
    obtain ⟨y, hy, hyd, hyc, hyeq, hyf⟩ := ih ds (by simpa using hlen)
      (fun i hi => hbs i (List.mem_cons_of_mem b hi)) hds' hnd'
      (List.not_mem_of_not_mem_cons ha_not)
      (fun i hi hj => hdis (List.mem_cons_of_mem d hi) (List.mem_cons_of_mem b hj)) z
      ((hzf.base_regs (by simpa using hd0)).trans hbase) (hza ▸ ha)
      (fun i hi => hzb i hi ▸ hb i (List.mem_cons_of_mem b hi))
      (hzf.bounded_of_digits hds' (fun i hi hm => hdnot (List.mem_singleton.mp hm ▸ hi))
        fun i hi => hd i (List.mem_cons_of_mem d hi))
      hzc
    obtain ⟨hyd0, hvalds, hyb, hyframe⟩ := hzf.cons_step hyf hd0 hds' hdnot hzd hyd
    rw [hza, value_congr hzb, hvalds] at hyeq
    refine ⟨y, (hz.seq hy).mono (by simp; omega), hyb, hyc, ?_, hyframe⟩
    rw [value_cons, value_cons, value_cons, hyd0, List.length_cons, pow_succ]
    linarith [congrArg (radix w * ·) hyeq]

/-- Compute `dst = s * src` into a destination one limb wider than `src`. -/
private def mulScalarCode (s : Fin (r + 4)) (src dstLo : List (Fin (r + 4)))
    (dstHi : Fin (r + 4)) : Code .exact (r + 4) :=
  .seq (clearCode dstLo)
    (.seq (.op (.const carry 0))
      (.seq (mulAddRow s src dstLo) (.op (.copy dstHi carry))))

private theorem isRegOnly_mulScalarCode (s : Fin (r + 4)) (src dstLo : List (Fin (r + 4)))
    (dstHi : Fin (r + 4)) : IsRegOnlyCode (mulScalarCode s src dstLo dstHi) :=
  ⟨isRegOnly_clearCode _, trivial, isRegOnly_mulAddRow _ _ _, trivial⟩

private theorem exec_mulScalarCode {w : ℕ} (s : Fin (r + 4)) (src dstLo : List (Fin (r + 4)))
    (dstHi : Fin (r + 4)) (hlen : src.length = dstLo.length) (hs_d : IsDigit s)
    (hsrc_d : ∀ i ∈ src, IsDigit i) (hdst_d : ∀ i ∈ dstLo ++ [dstHi], IsDigit i)
    (hnd : (dstLo ++ [dstHi]).Nodup) (hs_not : s ∉ dstLo ++ [dstHi])
    (hdis : List.Disjoint (dstLo ++ [dstHi]) src)
    (x : Data (r + 4)) (hbase : x.regs base = radix w)
    (hs : x.regs s < radix w) (hsrc : Bounded (radix w) x src) :
    ∃ y, ExecWithin w (mulScalarCode s src dstLo dstHi) x y (6 * dstLo.length + 2) ∧
      Bounded (radix w) y (dstLo ++ [dstHi]) ∧
      value (radix w) y (dstLo ++ [dstHi]) = x.regs s * value (radix w) x src ∧
      Frame x y (dstLo ++ [dstHi]) := by
  have hnd' := List.nodup_append.mp hnd
  have hlo_d : ∀ i ∈ dstLo, IsDigit i := fun i hi => hdst_d i (List.mem_append_left _ hi)
  have hhi_not : dstHi ∉ dstLo := fun hi => hnd'.2.2 dstHi hi dstHi List.mem_cons_self rfl
  obtain ⟨u, hu, hu0, hum, huf⟩ := exec_clearCode (w := w) dstLo hnd'.1 x
  have hfu : Frame x u dstLo := ⟨hum, fun i hi _ _ => huf i hi⟩
  have huc : Frame u (u.set carry 0) [] := frame_set_carry u 0 []
  have hs_lo : s ∉ dstLo := fun h => hs_not (List.mem_append_left _ h)
  have hdis_lo : List.Disjoint dstLo src := fun i hi hj => hdis (List.mem_append_left _ hi) hj
  have huc_d {i : Fin (r + 4)} (hi : IsDigit i) : (u.set carry 0).regs i = u.regs i :=
    Function.update_of_ne (digit_ne hi).2.1 0 u.regs
  obtain ⟨z, hz, hzb, hzc, hzeq, hzf⟩ := exec_mulAddRow (w := w) s src dstLo hlen
    hs_d hsrc_d hlo_d hnd'.1 hs_lo hdis_lo (u.set carry 0)
    (by
      rw [Data.set_regs, Function.update_of_ne base_ne_carry]
      exact (hfu.base_regs hlo_d).trans hbase)
    (by rw [huc_d hs_d, hfu.digit_regs hs_d hs_lo]; exact hs)
    (fun i hi => by
      rw [huc_d (hsrc_d i hi), hfu.digit_regs (hsrc_d i hi) (fun hm => hdis_lo hm hi)]
      exact hsrc i hi)
    (fun i hi => by rw [huc_d (hlo_d i hi), hu0 i hi]; exact Nat.two_pow_pos _)
    (Nat.two_pow_pos _)
  let y := z.set dstHi (z.regs carry)
  have hfy : Frame z y [dstHi] := frame_set_mem z _
  have hframe : Frame x y (dstLo ++ [dstHi]) :=
    frame_trans (frame_mono (frame_trans hfu (frame_trans (frame_mono huc (List.nil_subset _)) hzf))
      (List.subset_append_left _ _)) (frame_mono hfy (List.subset_append_right _ _))
  have hlo_val : value (radix w) y dstLo = value (radix w) z dstLo :=
    hfy.value_eq_of_digits hlo_d (fun i hi hm => hhi_not (List.mem_singleton.mp hm ▸ hi))
  have husrc : value (radix w) (u.set carry 0) src = value (radix w) x src :=
    value_congr fun i hi =>
      (huc_d (hsrc_d i hi)).trans (hfu.digit_regs (hsrc_d i hi) (fun hm => hdis_lo hm hi))
  refine ⟨y, (hu.seq ((ExecWithin.const (fits_zero w)).seq
      (hz.seq ExecWithin.copy))).mono (by omega),
    fun i hi => ?_, ?_, hframe⟩
  · rcases List.mem_append.mp hi with hi | hi
    · exact hfy.bounded_of_digits hlo_d
        (fun i hi hm => hhi_not (List.mem_singleton.mp hm ▸ hi)) hzb i hi
    · rw [List.mem_singleton.mp hi]
      simpa [y] using hzc
  · rw [value_append, value_singleton, hlo_val]
    simp only [y, Data.set_regs, Function.update_self]
    rw [hzeq, husrc,
      value_eq_zero_of_forall (ds := dstLo) (fun i hi => (huc_d (hlo_d i hi)).trans (hu0 i hi)),
      huc_d hs_d, hfu.digit_regs hs_d hs_lo]
    simp

private def mulRows :
    List (Fin (r + 4)) → List (Fin (r + 4)) → List (Fin (r + 4)) → List (Fin (r + 4)) →
      Code .exact (r + 4)
  | a :: as, bs, ds, hi :: os =>
    .seq (.op (.const carry 0))
      (.seq (mulAddRow a bs ds)
        (.seq (.op (.copy hi carry))
          (match ds with
           | [] => mulRows as bs [] os
           | _ :: ds' => mulRows as bs (ds' ++ [hi]) os)))
  | _, _, _, _ => .skip

private theorem isRegOnly_mulRows (as bs ds os : List (Fin (r + 4))) :
    IsRegOnlyCode (mulRows as bs ds os) := by
  induction as generalizing ds os with
  | nil => trivial
  | cons _ _ ih =>
    cases os with
    | nil => trivial
    | cons _ _ =>
      cases ds <;> exact ⟨trivial, isRegOnly_mulAddRow _ _ _, trivial, ih _ _⟩

private theorem mulRows_cons_nil {w : ℕ} (a hi : Fin (r + 4)) (as os : List (Fin (r + 4)))
    (hout : ∀ i ∈ hi :: os, IsDigit i) (hnd : (hi :: os).Nodup)
    (x u y : Data (r + 4)) (hfxu : Frame x u [hi]) (hu_hi : u.regs hi = 0)
    (hyb : Bounded (radix w) y os) (hyv : value (radix w) y os = 0) (hyf : Frame u y os) :
    Bounded (radix w) y (hi :: os) ∧
      value (radix w) y (hi :: os) = value (radix w) x [] + value (radix w) x (a :: as) * 0 ∧
      Frame x y (hi :: os) := by
  have hyhi : y.regs hi = 0 :=
    (hyf.digit_regs (hout hi List.mem_cons_self) (List.nodup_cons.mp hnd).1).trans hu_hi
  refine ⟨fun i hm => (List.mem_cons.mp hm).elim (fun h => h ▸ hyhi ▸ Nat.two_pow_pos _) (hyb i),
    by rw [value_cons, hyhi, hyv]; simp [value],
    frame_trans (frame_mono hfxu (fun _ h => List.mem_singleton.mp h ▸ List.mem_cons_self))
      (frame_mono hyf fun _ h => List.mem_cons_of_mem hi h)⟩

private theorem exec_mulRows {w : ℕ} (as bs ds os : List (Fin (r + 4)))
    (hlen : bs.length = ds.length) (hos : os.length = as.length)
    (has : ∀ i ∈ as, IsDigit i) (hbs : ∀ i ∈ bs, IsDigit i)
    (hout : ∀ i ∈ ds ++ os, IsDigit i) (hnd : (ds ++ os).Nodup)
    (hdis : List.Disjoint (ds ++ os) (as ++ bs))
    (x : Data (r + 4)) (hbase : x.regs base = radix w)
    (ha : Bounded (radix w) x as) (hb : Bounded (radix w) x bs) (hd : Bounded (radix w) x ds) :
    ∃ y, ExecWithin w (mulRows as bs ds os) x y (as.length * (5 * bs.length + 2)) ∧
      Bounded (radix w) y (ds ++ os) ∧
      value (radix w) y (ds ++ os) =
        value (radix w) x ds + value (radix w) x as * value (radix w) x bs ∧
      Frame x y (ds ++ os) := by
  induction as generalizing ds os x with
  | nil =>
    obtain rfl := List.eq_nil_of_length_eq_zero hos
    exact ⟨x, by simpa [mulRows] using execSkip (w := w) (x := x), by simpa using hd,
      by simp [value], ⟨rfl, fun _ _ _ _ => rfl⟩⟩
  | cons a as ih =>
    obtain ⟨hi, os, rfl⟩ := List.exists_cons_of_length_eq_add_one hos
    have hnd' := List.nodup_append.mp hnd
    have hds_d : ∀ i ∈ ds, IsDigit i := fun i hm => hout i (List.mem_append_left _ hm)
    have hhi_not : hi ∉ ds := fun hm => hnd'.2.2 hi hm hi List.mem_cons_self rfl
    have ha0_not : a ∉ ds := fun hm => hdis (List.mem_append_left _ hm) List.mem_cons_self
    have hdis_b : List.Disjoint ds bs := fun i hm hmb =>
      hdis (List.mem_append_left _ hm) (List.mem_append_right _ hmb)
    have hxc_d {i : Fin (r + 4)} (hi : IsDigit i) : (x.set carry 0).regs i = x.regs i :=
      Function.update_of_ne (digit_ne hi).2.1 0 x.regs
    obtain ⟨z, hz, hzb, hzc, hzeq, hzf⟩ := exec_mulAddRow (w := w) a bs ds hlen
      (has a List.mem_cons_self) hbs hds_d hnd'.1 ha0_not hdis_b (x.set carry 0)
      (by rw [Data.set_regs, Function.update_of_ne base_ne_carry]; exact hbase)
      (by rw [hxc_d (has a List.mem_cons_self)]; exact ha a List.mem_cons_self)
      (fun i hm => by rw [hxc_d (hbs i hm)]; exact hb i hm)
      (fun i hm => by rw [hxc_d (hds_d i hm)]; exact hd i hm) (Nat.two_pow_pos _)
    let u := z.set hi (z.regs carry)
    have hfz : Frame z u [hi] := frame_set_mem z (z.regs carry) List.mem_cons_self
    have hfxu : Frame x u (ds ++ [hi]) :=
      frame_trans
        (frame_mono (frame_trans (frame_set_carry x 0 ds) hzf) (List.subset_append_left _ _))
        (frame_mono hfz (List.subset_append_right _ _))
    have hu_in : ∀ i ∈ as ++ bs, u.regs i = x.regs i := by
      intro i hm
      have hid : IsDigit i := by
        rcases List.mem_append.mp hm with hm | hm
        · exact has i (List.mem_cons_of_mem a hm)
        · exact hbs i hm
      refine hfxu.digit_regs hid fun hmo => @hdis i ?_ ?_
      · simp only [List.mem_append, List.mem_cons] at hmo ⊢
        rcases hmo with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl (by simpa using h))
      · simp only [List.mem_append, List.mem_cons] at hm ⊢
        rcases hm with h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
    have hdis_hi : ∀ i ∈ ds, i ∉ [hi] := fun i hm hme => hhi_not (List.mem_singleton.mp hme ▸ hm)
    have hu_ds_hi_b : Bounded (radix w) u (ds ++ [hi]) := fun i hm => by
      rcases List.mem_append.mp hm with hm | hm
      · exact hfz.bounded_of_digits hds_d hdis_hi hzb i hm
      · rw [List.mem_singleton.mp hm]
        simpa [u] using hzc
    have hu_ds_hi_v : value (radix w) u (ds ++ [hi]) =
        value (radix w) x ds + x.regs a * value (radix w) x bs := by
      rw [value_append, value_singleton, hfz.value_eq_of_digits hds_d hdis_hi]
      simp only [u, Data.set_regs, Function.update_self]
      rw [hzeq, hxc_d (has a List.mem_cons_self),
        value_congr fun i hm => hxc_d (hbs i hm),
        value_congr fun i hm => hxc_d (hds_d i hm)]
      simp [Nat.add_comm]
    cases ds with
    | nil =>
      obtain rfl := List.eq_nil_of_length_eq_zero hlen
      have hnd_os : ([] ++ os).Nodup := by
        simpa using (List.nodup_cons.mp hnd'.2.1).2
      obtain ⟨y, hy, hyb, hyv, hyf⟩ := ih [] os rfl (by simpa using hos)
        (fun i hm => has i (List.mem_cons_of_mem a hm))
        (fun i hm => hout i (List.mem_cons_of_mem hi (by simpa using hm))) hnd_os
        (fun i hm hmi => hdis (List.mem_cons_of_mem hi (by simpa using hm))
          (by simp only [List.mem_append, List.mem_cons] at hmi ⊢
              rcases hmi with h | h <;> simp [h])) u
        ((hfxu.base_regs (by simpa using hout hi List.mem_cons_self)).trans hbase)
        (fun i hm => hu_in i (List.mem_append_left _ hm) ▸ ha i (List.mem_cons_of_mem a hm))
        (by simp [Bounded]) (by simp [Bounded])
      have hres := mulRows_cons_nil a hi as os (by simpa using hout) (by simpa using hnd)
        x u y (by simpa using hfxu) (by simpa [value] using hu_ds_hi_v)
        (by simpa using hyb) (by simpa [value] using hyv) (by simpa using hyf)
      refine ⟨y, ?_, hres.1, by simpa [value] using hres.2.1, by simpa using hres.2.2⟩
      dsimp only [mulRows]
      refine ExecWithin.mono
        ((ExecWithin.const (fits_zero w)).seq (hz.seq (ExecWithin.copy.seq hy))) ?_
      simp only [List.length_nil, List.length_cons, Nat.succ_mul]
      omega
    | cons d₀ ds' =>
      have hreassoc : (ds' ++ [hi]) ++ os = ds' ++ hi :: os := by simp
      have hnd_tail := List.nodup_cons.mp (show (d₀ :: (ds' ++ hi :: os)).Nodup from hnd)
      obtain ⟨y, hy, hyb, hyv, hyf⟩ := ih (ds' ++ [hi]) os (by simpa using hlen)
        (by simpa using hos) (fun i hm => has i (List.mem_cons_of_mem a hm))
        (fun i hm => hout i
          (List.mem_cons_of_mem d₀ (show i ∈ ds' ++ hi :: os by rwa [← hreassoc])))
        (hreassoc ▸ hnd_tail.2)
        (fun i hm hmi => hdis (List.mem_cons_of_mem d₀
          (show i ∈ ds' ++ hi :: os by rwa [← hreassoc]))
          (by simp only [List.mem_append, List.mem_cons] at hmi ⊢; tauto)) u
        ((hfxu.base_regs (fun i hm => hout i (by
          simp only [List.mem_append, List.mem_cons] at hm ⊢; tauto))).trans hbase)
        (fun i hm => hu_in i (List.mem_append_left _ hm) ▸ ha i (List.mem_cons_of_mem a hm))
        (fun i hm => hu_in i (List.mem_append_right _ hm) ▸ hb i hm)
        (fun i hm => hu_ds_hi_b i (List.mem_cons_of_mem d₀ hm))
      have hyd0 : y.regs d₀ = u.regs d₀ :=
        hyf.digit_regs (hout d₀ List.mem_cons_self) (hreassoc ▸ hnd_tail.1)
      rw [hreassoc] at hyb hyv hyf
      rw [value_congr fun i hm => hu_in i (List.mem_append_left _ hm),
        value_congr fun i hm => hu_in i (List.mem_append_right _ hm)] at hyv
      refine ⟨y, ?_, fun i hm => ?_, ?_,
        frame_trans (frame_mono hfxu (by
          intro i hm
          simp only [List.mem_append, List.mem_cons] at hm ⊢
          tauto))
          (frame_mono hyf (fun i hm => List.mem_cons_of_mem d₀ hm))⟩
      · dsimp only [mulRows]
        refine ExecWithin.mono
          ((ExecWithin.const (fits_zero w)).seq (hz.seq (ExecWithin.copy.seq hy))) ?_
        exact Nat.le_of_eq (by simp only [List.length_cons, hlen]; ring)
      · rcases List.mem_cons.mp hm with rfl | hm
        · rw [hyd0]
          exact hu_ds_hi_b i List.mem_cons_self
        · exact hyb i hm
      · change y.regs d₀ + radix w * value (radix w) y (ds' ++ hi :: os) = _
        rw [hyd0, hyv, value_cons, value_cons]
        have hu_split : u.regs d₀ + radix w * value (radix w) u (ds' ++ [hi]) =
            x.regs d₀ + radix w * value (radix w) x ds' + x.regs a * value (radix w) x bs := by
          simpa [value_cons] using hu_ds_hi_v
        ring_nf at hu_split ⊢
        linarith

/-! ### High-to-low scalar division (shared by `shiftRightCode` and `divModCode`) -/

private def divScalarCell (a dst : Fin (r + 4)) : Code .exact (r + 4) := ram_exact[
  carry ← carry * base;
  carry ← carry + a;
  dst ← carry / zero;
  carry ← carry % zero ]

private theorem exec_divScalarCell {w : ℕ} (x : Data (r + 4)) (a dst : Fin (r + 4))
    (ha_d : IsDigit a) (hd_d : IsDigit dst) (hbase : x.regs base = radix w)
    (hs_pos : 0 < x.regs zero) (hs_le : x.regs zero ≤ radix w)
    (ha : x.regs a < radix w) (hc : x.regs carry < x.regs zero) :
    ∃ y, ExecWithin w (divScalarCell a dst) x y 4 ∧
      y.regs dst < radix w ∧ y.regs carry < x.regs zero ∧
      y.regs dst * x.regs zero + y.regs carry = x.regs carry * radix w + x.regs a ∧
      Frame x y [dst] := by
  obtain ⟨_, hac, _, _⟩ := digit_ne ha_d
  obtain ⟨hdt, hdc, hdb, hdz⟩ := digit_ne hd_d
  set s := x.regs zero
  have hβ : 0 < radix w := Nat.two_pow_pos _
  have hlt : x.regs carry * radix w + x.regs a < s * radix w := by nlinarith
  have hfit : Fits w (x.regs carry * radix w + x.regs a) :=
    (hlt.trans_le (Nat.mul_le_mul_right _ hs_le)).trans_le
      (by simpa only [pow_two] using radix_sq_le w)
  have hfit1 : Fits w (x.regs carry * radix w) := hfit.of_le (Nat.le_add_right _ _)
  have hq : (x.regs carry * radix w + x.regs a) / s < radix w :=
    (Nat.div_lt_iff_lt_mul hs_pos).mpr (by linarith)
  have hm : (x.regs carry * radix w + x.regs a) % s < s := Nat.mod_lt _ hs_pos
  have hfitq : Fits w ((x.regs carry * radix w + x.regs a) / s) := hfit.of_le (Nat.div_le_self _ _)
  have hfitm : Fits w ((x.regs carry * radix w + x.regs a) % s) := hfit.of_le (Nat.mod_le _ _)
  wram_exec [divScalarCell, hbase, hs_pos.ne', hfit, hfit1, hfitq, hfitm]
  refine ⟨?_, ?_, ?_, rfl, fun i hi _ _ => ?_⟩
  · wram_simp
    exact hq
  · wram_simp
    exact hm
  · wram_simp
    rw [Nat.mul_comm, Nat.add_comm]
    exact Nat.mod_add_div _ _
  · simp only [List.mem_singleton] at hi
    wram_simp

private def divScalarDigits :
    List (Fin (r + 4)) → List (Fin (r + 4)) → Code .exact (r + 4)
  | a :: as, d :: ds => .seq (divScalarDigits as ds) (divScalarCell a d)
  | [], d :: ds => .seq (divScalarDigits [] ds) (.op (.const d 0))
  | _, [] => .op (.const carry 0)

private theorem isRegOnly_divScalarDigits (as ds : List (Fin (r + 4))) :
    IsRegOnlyCode (divScalarDigits as ds) := by
  induction ds generalizing as with
  | nil => cases as <;> trivial
  | cons _ _ ih =>
    cases as with
    | nil => exact ⟨ih [], trivial⟩
    | cons _ as =>
      exact ⟨ih as, by simp [divScalarCell, IsRegOnlyCode, IsRegOnlyOp, Op.exactBin]⟩

private theorem exec_divScalarDigits {w : ℕ} (as ds : List (Fin (r + 4)))
    (hlen : as.length ≤ ds.length) (hin : ∀ i ∈ as, IsDigit i) (hout : ∀ i ∈ ds, IsDigit i)
    (hnd : ds.Nodup) (hdis : List.Disjoint ds as)
    (x : Data (r + 4)) (hbase : x.regs base = radix w)
    (hs_pos : 0 < x.regs zero) (hs_le : x.regs zero ≤ radix w)
    (ha : Bounded (radix w) x as) :
    ∃ y, ExecWithin w (divScalarDigits as ds) x y (ds.length + 3 * as.length + 1) ∧
      Bounded (radix w) y ds ∧ y.regs carry < x.regs zero ∧
      value (radix w) y ds * x.regs zero + y.regs carry = value (radix w) x as ∧
      Frame x y ds := by
  induction ds generalizing as x with
  | nil =>
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
    exact ⟨x.set carry 0, ExecWithin.const (fits_zero w), by simp [Bounded], by simp [hs_pos],
      by simp [value], frame_set_carry x 0 []⟩
  | cons d ds ih =>
    obtain ⟨hdnot, hnd'⟩ := List.nodup_cons.mp hnd
    have hds : ∀ i ∈ ds, IsDigit i := fun i hi => hout i (List.mem_cons_of_mem d hi)
    cases as with
    | nil =>
      obtain ⟨z, hz, hzb, hzc, hzv, hzf⟩ := ih [] (Nat.zero_le _) (by simp) hds hnd' (by simp)
        x hbase hs_pos hs_le (by simp [Bounded])
      obtain ⟨hyb, hyv, hyframe⟩ := hzf.step_cons (frame_set_mem (d := d) z 0) hds hdnot hzb
        (by wram_simp [radix, Nat.two_pow_pos])
      have hne_c : carry ≠ d := (digit_ne (hout d List.mem_cons_self)).2.1.symm
      refine ⟨z.set d 0, (hz.seq (ExecWithin.const (fits_zero w))).mono
          (by simp only [List.length_cons, List.length_nil]; omega),
        hyb, by rw [Data.set_regs, Function.update_of_ne hne_c]; exact hzc, ?_, hyframe⟩
      rw [value_cons, hyv]
      have hz0 : value (radix w) z ds = 0 ∧ z.regs carry = 0 := by
        simpa [value, hs_pos.ne'] using hzv
      rw [Data.set_regs, Function.update_self, Function.update_of_ne hne_c, hz0.1, hz0.2]
      simp [value]
    | cons a as =>
      have hdis' : List.Disjoint ds as := fun i hi hj =>
        hdis (List.mem_cons_of_mem d hi) (List.mem_cons_of_mem a hj)
      obtain ⟨z, hz, hzb, hzc, hzv, hzf⟩ := ih as (by simpa using hlen)
        (fun i hi => hin i (List.mem_cons_of_mem a hi)) hds hnd' hdis' x hbase hs_pos hs_le
        (fun i hi => ha i (List.mem_cons_of_mem a hi))
      have hza : z.regs a = x.regs a := hzf.digit_regs (hin a List.mem_cons_self)
        (fun hi => hdis (List.mem_cons_of_mem d hi) List.mem_cons_self)
      have hzz : z.regs zero = x.regs zero := hzf.zero_regs hds
      obtain ⟨y, hy, hyd, hyc, hyv, hyf⟩ := exec_divScalarCell z a d
        (hin a List.mem_cons_self) (hout d List.mem_cons_self)
        ((hzf.base_regs hds).trans hbase) (hzz ▸ hs_pos) (hzz ▸ hs_le)
        (hza ▸ ha a List.mem_cons_self) (hzz ▸ hzc)
      obtain ⟨hyb, hyval, hyframe⟩ := hzf.step_cons hyf hds hdnot hzb hyd
      rw [hzz] at hyc
      rw [hzz, hza] at hyv
      refine ⟨y, (hz.seq hy).mono (by simp; omega), hyb, hyc, ?_, hyframe⟩
      rw [value_cons, value_cons, hyval]
      nlinarith [congrArg (radix w * ·) hzv]

/-! ### Variable right shift -/

private def shrFinish (as ds : List (Fin (r + 4))) : Code .exact (r + 4) :=
  .seq (ram_exact[ zero ← #1; zero ← zero <<< total ]) (divScalarDigits as ds)

private def shrDispatch :
    List (Fin (r + 4)) → List (Fin (r + 4)) → Code .exact (r + 4)
  | [], ds => clearCode ds
  | a :: as, ds => .branch (.lt total zero) (shrFinish (a :: as) ds)
      (.seq (.op (.exactBin .sub total total zero)) (shrDispatch as ds))

private theorem isRegOnly_shrDispatch (as ds : List (Fin (r + 4))) :
    IsRegOnlyCode (shrDispatch as ds) := by
  induction as with
  | nil => exact isRegOnly_clearCode ds
  | cons _ _ ih => exact ⟨⟨⟨trivial, trivial⟩, isRegOnly_divScalarDigits _ _⟩, ⟨trivial, ih⟩⟩

private theorem exec_shrFinish {w : ℕ} (hw : 2 ≤ w) (as ds : List (Fin (r + 4)))
    (hlen : as.length ≤ ds.length) (hin : ∀ i ∈ as, IsDigit i) (hout : ∀ i ∈ ds, IsDigit i)
    (hnd : ds.Nodup) (hdis : List.Disjoint ds as) (x : Data (r + 4))
    (hbase : x.regs base = radix w) (hs : x.regs total < w / 2) (ha : Bounded (radix w) x as) :
    ∃ y, ExecWithin w (shrFinish as ds) x y (ds.length + 3 * as.length + 3) ∧
      Bounded (radix w) y ds ∧ value (radix w) y ds = value (radix w) x as >>> x.regs total ∧
      y.mem = x.mem ∧ ∀ i, IsDigit i → i ∉ ds → y.regs i = x.regs i := by
  have hple : 2 ^ x.regs total ≤ radix w := Nat.pow_le_pow_right (by decide) hs.le
  have hpow : Fits w (2 ^ x.regs total) := (radix_fits hw).of_le hple
  have hsh : 1 <<< x.regs total = 2 ^ x.regs total := by rw [Nat.shiftLeft_eq, one_mul]
  let z := (x.set zero 1).set zero (2 ^ x.regs total)
  have hz : ExecWithin w (ram_exact[ zero ← #1; zero ← zero <<< total ]) x z 2 := by
    wram_exec [fits_one (by omega : w ≠ 0), hpow, hsh]
  have hzd : ∀ i, IsDigit i → z.regs i = x.regs i := fun i hi => by
    simp [z, (digit_ne hi).2.2.2]
  obtain ⟨y, hy, hyb, hyc, hyv, hyf⟩ := exec_divScalarDigits (w := w) as ds hlen hin hout hnd hdis z
    (by wram_simp [z, hbase]) (by wram_simp [z, Nat.two_pow_pos]) (by wram_simp [z]; exact hple)
    (fun i hi => hzd i (hin i hi) ▸ ha i hi)
  simp only [z, Data.set_regs, Function.update_self] at hyc hyv
  rw [value_congr fun i hi => hzd i (hin i hi)] at hyv
  refine ⟨y, (hz.seq hy).mono (by omega), hyb, ?_, hyf.1,
    fun i hi hni => (hyf.digit_regs hi hni).trans (hzd i hi)⟩
  rw [Nat.shiftRight_eq_div_pow]
  exact (Nat.div_eq_of_lt_le (by omega) (by nlinarith)).symm

private theorem exec_shrDispatch {w : ℕ} (hw : 2 ≤ w) (as ds : List (Fin (r + 4)))
    (hlen : as.length ≤ ds.length) (hin : ∀ i ∈ as, IsDigit i) (hout : ∀ i ∈ ds, IsDigit i)
    (hnd : ds.Nodup) (hdis : List.Disjoint ds as) (x : Data (r + 4))
    (hbase : x.regs base = radix w) (hz : x.regs zero = w / 2)
    (hfit : Fits w (x.regs total)) (ha : Bounded (radix w) x as) :
    ∃ y, ExecWithin w (shrDispatch as ds) x y (ds.length + 3 * as.length + 4) ∧
      Bounded (radix w) y ds ∧ value (radix w) y ds = value (radix w) x as >>> x.regs total ∧
      y.mem = x.mem ∧ ∀ i, IsDigit i → i ∉ ds → y.regs i = x.regs i := by
  induction as generalizing x with
  | nil =>
    obtain ⟨y, hy, hy0, hym, hyf⟩ := exec_clearCode (w := w) ds hnd x
    refine ⟨y, hy.mono (by omega), bounded_zero_of_forall (β := radix w) (Nat.two_pow_pos _) hy0,
      by rw [value_eq_zero_of_forall hy0]; simp [value], hym, fun i _ hni => hyf i hni⟩
  | cons a as ih =>
    by_cases hlt : x.regs total < w / 2
    · obtain ⟨y, hy, hyb, hyv, hym, hyf⟩ := exec_shrFinish hw (a :: as) ds hlen hin hout hnd hdis
        x hbase hlt ha
      exact ⟨y, (ExecWithin.branch_pos (by simp only [Cond.holds_lt, hz, hlt]) hy).mono
        (by simp only [List.length_cons]; omega), hyb, hyv, hym, hyf⟩
    · have hsub_fit : Fits w (x.regs total - w / 2) := hfit.of_le (Nat.sub_le _ _)
      let x₁ := x.set total (x.regs total - w / 2)
      have hx₁ : ExecWithin w (.op (.exactBin .sub total total zero)) x x₁ 1 := by
        wram_exec [hz, show w / 2 ≤ x.regs total by omega, hsub_fit]
      have hd_eq : ∀ i, IsDigit i → x₁.regs i = x.regs i := fun i hi => by
        wram_simp [x₁, (digit_ne hi).1]
      obtain ⟨y, hy, hyb, hyv, hym, hyf⟩ := ih (by simp only [List.length_cons] at hlen; omega)
        (fun i hi => hin i (List.mem_cons_of_mem a hi))
        (fun i hi hj => hdis hi (List.mem_cons_of_mem a hj)) x₁
        (by wram_simp [x₁, hbase]) (by wram_simp [x₁, hz]) (by wram_simp [x₁]; exact hsub_fit)
        (fun i hi => hd_eq i (hin i (List.mem_cons_of_mem a hi)) ▸ ha i (List.mem_cons_of_mem a hi))
      have hdrop : value (radix w) x (a :: as) >>> (w / 2) = value (radix w) x as := by
        rw [Nat.shiftRight_eq_div_pow, value_cons]
        change (x.regs a + radix w * value (radix w) x as) / radix w = _
        rw [Nat.add_mul_div_left _ _ (show 0 < radix w from Nat.two_pow_pos _),
          Nat.div_eq_of_lt (ha a List.mem_cons_self), zero_add]
      refine ⟨y,
        (ExecWithin.branch_neg (by simp only [Cond.holds_lt, hz]; exact hlt) (hx₁.seq hy)).mono
          (by simp only [List.length_cons]; omega),
        hyb, ?_, hym, fun i hi hni => (hyf i hi hni).trans (hd_eq i hi)⟩
      rw [show x.regs total = w / 2 + (x.regs total - w / 2) by omega, Nat.shiftRight_add, hdrop,
        ← value_congr fun i hi => hd_eq i (hin i (List.mem_cons_of_mem a hi))]
      rw [show x₁.regs total = x.regs total - w / 2 by wram_simp [x₁]] at hyv
      exact hyv

/-! ### Variable left shift with overflow detection -/

private def shlCell (a dst : Fin (r + 4)) : Code .exact (r + 4) := ram_exact[
  zero ← a <<< total;
  zero ← zero + carry;
  dst ← zero % base;
  carry ← zero / base ]

private theorem exec_shlCell {w : ℕ} (x : Data (r + 4)) (a dst : Fin (r + 4))
    (ha_d : IsDigit a) (hd_d : IsDigit dst) (hbase : x.regs base = radix w)
    (hs : x.regs total < w / 2) (ha : x.regs a < radix w) (hc : x.regs carry < 2 ^ x.regs total) :
    ∃ y, ExecWithin w (shlCell a dst) x y 4 ∧
      y.regs dst < radix w ∧ y.regs carry < 2 ^ x.regs total ∧
      y.regs dst + radix w * y.regs carry = x.regs a * 2 ^ x.regs total + x.regs carry ∧
      y.regs total = x.regs total ∧ y.mem = x.mem ∧
      ∀ i, IsDigit i → i ≠ dst → y.regs i = x.regs i := by
  obtain ⟨hat, hac, _, haz⟩ := digit_ne ha_d
  obtain ⟨hdt, hdc, hdb, hdz⟩ := digit_ne hd_d
  have hβ : 0 < radix w := Nat.two_pow_pos _
  have hp : 2 ^ x.regs total ≤ radix w := Nat.pow_le_pow_right (by decide) hs.le
  have hlt : x.regs a * 2 ^ x.regs total + x.regs carry < radix w * 2 ^ x.regs total := by nlinarith
  have hfit : Fits w (x.regs a * 2 ^ x.regs total + x.regs carry) :=
    (hlt.trans_le (Nat.mul_le_mul_left _ hp)).trans_le (by simpa only [pow_two] using radix_sq_le w)
  have hsh : x.regs a <<< x.regs total = x.regs a * 2 ^ x.regs total := Nat.shiftLeft_eq _ _
  have hfit1 : Fits w (x.regs a * 2 ^ x.regs total) := hfit.of_le (Nat.le_add_right _ _)
  wram_exec [shlCell, hbase, hsh, hfit, hfit1]
  refine ⟨?_, ?_, ?_, by wram_simp, rfl, fun i hi hne => ?_⟩
  · wram_simp
    exact Nat.mod_lt _ hβ
  · wram_simp
    exact (Nat.div_lt_iff_lt_mul hβ).mpr (by linarith)
  · wram_simp
    exact Nat.mod_add_div _ _
  · obtain ⟨_, hic, _, hiz⟩ := digit_ne hi
    wram_simp

private def shlDigits :
    List (Fin (r + 4)) → List (Fin (r + 4)) → Code .exact (r + 4)
  | a :: as, d :: ds => .seq (shlCell a d) (shlDigits as ds)
  | _, _ => .skip

private theorem isRegOnly_shlDigits (as ds : List (Fin (r + 4))) :
    IsRegOnlyCode (shlDigits as ds) := by
  induction as generalizing ds with
  | nil => trivial
  | cons _ _ ih =>
    cases ds with
    | nil => trivial
    | cons _ ds =>
      exact ⟨by simp [shlCell, IsRegOnlyCode, IsRegOnlyOp, Op.exactBin], ih ds⟩

private theorem exec_shlDigits {w : ℕ} (as ds : List (Fin (r + 4)))
    (hlen : as.length = ds.length) (hin : ∀ i ∈ as, IsDigit i) (hout : ∀ i ∈ ds, IsDigit i)
    (hnd : ds.Nodup) (hdis : List.Disjoint ds as) (x : Data (r + 4))
    (hbase : x.regs base = radix w) (hs : x.regs total < w / 2)
    (ha : Bounded (radix w) x as) (hc : x.regs carry < 2 ^ x.regs total) :
    ∃ y, ExecWithin w (shlDigits as ds) x y (4 * ds.length) ∧
      Bounded (radix w) y ds ∧ y.regs carry < 2 ^ x.regs total ∧
      value (radix w) y ds + y.regs carry * radix w ^ ds.length =
        value (radix w) x as * 2 ^ x.regs total + x.regs carry ∧
      y.mem = x.mem ∧ ∀ i, IsDigit i → i ∉ ds → y.regs i = x.regs i := by
  induction ds generalizing as x with
  | nil =>
    obtain rfl := List.eq_nil_of_length_eq_zero hlen
    exact ⟨x, execSkip, by simp [Bounded], hc, by simp [value], rfl, fun _ _ _ => rfl⟩
  | cons d ds ih =>
    obtain ⟨a, as, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    obtain ⟨hdnot, hnd'⟩ := List.nodup_cons.mp hnd
    have hd0 := hout d List.mem_cons_self
    have hds : ∀ i ∈ ds, IsDigit i := fun i hi => hout i (List.mem_cons_of_mem d hi)
    have hzbase : ∀ u : Data (r + 4), u = x → u.regs base = radix w := fun _ h => h ▸ hbase
    obtain ⟨z, hz, hzd, hzc, hzeq, hzt, hzm, hzf⟩ := exec_shlCell x a d (hin a List.mem_cons_self)
      hd0 hbase hs (ha a List.mem_cons_self) hc
    have hzb_reg : z.regs base = radix w := by
      have hpres : (shlCell a d).Preserves base := by
        obtain ⟨_, _, hdb, _⟩ := digit_ne hd0
        simp [shlCell, Code.Preserves, Op.dest, Op.exactBin, hdb]
      exact (hz.regs_eq hpres).trans hbase
    have hza : ∀ i ∈ as, z.regs i = x.regs i := fun i hi =>
      hzf i (hin i (List.mem_cons_of_mem a hi))
        (fun he => hdis (he ▸ List.mem_cons_self) (List.mem_cons_of_mem a hi))
    obtain ⟨y, hy, hyb, hyc, hyeq, hym, hyf⟩ := ih as (by simpa using hlen)
      (fun i hi => hin i (List.mem_cons_of_mem a hi)) hds hnd'
      (fun i hi hj => hdis (List.mem_cons_of_mem d hi) (List.mem_cons_of_mem a hj)) z hzb_reg
      (hzt ▸ hs) (fun i hi => hza i hi ▸ ha i (List.mem_cons_of_mem a hi)) (hzt ▸ hzc)
    have hyd0 : y.regs d = z.regs d := hyf d hd0 hdnot
    rw [hzt] at hyc hyeq
    rw [value_congr hza] at hyeq
    refine ⟨y, (hz.seq hy).mono (by simp; omega), fun i hi => ?_, hyc, ?_, hym.trans hzm,
      fun i hi hni => (hyf i hi (List.not_mem_of_not_mem_cons hni)).trans
        (hzf i hi (List.ne_of_not_mem_cons hni))⟩
    · rcases List.mem_cons.mp hi with rfl | hi
      · exact hyd0 ▸ hzd
      · exact hyb i hi
    · rw [value_cons, value_cons, hyd0, List.length_cons, pow_succ]
      nlinarith [congrArg (radix w * ·) hyeq]

private def shlFinish (inLo zeros outHi : List (Fin (r + 4))) (ov : Fin (r + 4)) :
    Code .exact (r + 4) :=
  .seq (clearCode zeros)
    (.seq (.op (.const carry 0))
      (.seq (shlDigits inLo outHi)
        (.seq (.op (.const zero 0))
          (.branch (.eq carry zero) .skip (.op (.const ov 1))))))

private def shlDispatch (ov : Fin (r + 4)) :
    List (Fin (r + 4)) → List (Fin (r + 4)) → List (Fin (r + 4)) → Code .exact (r + 4)
  | [], zeros, [] => clearCode zeros.reverse
  | hi :: inLoRev, zeros, z :: outHi =>
    .branch (.lt total zero)
      (shlFinish (hi :: inLoRev).reverse zeros.reverse (z :: outHi) ov)
      (.seq (ram_exact[ total ← total - zero; carry ← #0 ])
        (.seq (.branch (.eq hi carry) .skip (.op (.const ov 1)))
          (shlDispatch ov inLoRev (z :: zeros) outHi)))
  | _, _, _ => .skip

private theorem isRegOnly_shlDispatch (ov : Fin (r + 4))
    (inLoRev zeros outHi : List (Fin (r + 4))) :
    IsRegOnlyCode (shlDispatch ov inLoRev zeros outHi) := by
  induction inLoRev generalizing zeros outHi with
  | nil =>
    cases outHi with
    | nil => exact isRegOnly_clearCode _
    | cons _ _ => trivial
  | cons _ _ ih =>
    cases outHi with
    | nil => trivial
    | cons _ _ =>
      exact ⟨⟨isRegOnly_clearCode _, trivial, isRegOnly_shlDigits _ _, trivial, trivial, trivial⟩,
        ⟨trivial, trivial⟩, ⟨trivial, trivial⟩, ih _ _⟩

private theorem exec_shlFinish {w : ℕ} (hw : 2 ≤ w) (inLo zeros outHi : List (Fin (r + 4)))
    (ov : Fin (r + 4)) (hlen : inLo.length = outHi.length)
    (hin : ∀ i ∈ inLo, IsDigit i) (hout : ∀ i ∈ zeros ++ outHi, IsDigit i) (hov_d : IsDigit ov)
    (hnd : (zeros ++ outHi).Nodup) (hov_not : ov ∉ zeros ++ outHi)
    (hdis : List.Disjoint (zeros ++ outHi) inLo) (x : Data (r + 4))
    (hbase : x.regs base = radix w) (hs : x.regs total < w / 2)
    (ha : Bounded (radix w) x inLo) (hov : x.regs ov ≤ 1) :
    ∃ y, ExecWithin w (shlFinish inLo zeros outHi ov) x y (zeros.length + 4 * outHi.length + 5) ∧
      Bounded (radix w) y (zeros ++ outHi) ∧ y.regs ov ≤ 1 ∧
      (y.regs ov = 0 ↔
        x.regs ov = 0 ∧ value (radix w) x inLo <<< x.regs total < radix w ^ outHi.length) ∧
      (y.regs ov = 0 → value (radix w) y (zeros ++ outHi) =
        radix w ^ zeros.length * (value (radix w) x inLo <<< x.regs total)) ∧
      y.mem = x.mem ∧ ∀ i, IsDigit i → i ∉ zeros ++ outHi → i ≠ ov → y.regs i = x.regs i := by
  have hnd' := List.nodup_append.mp hnd
  have hz_d : ∀ i ∈ zeros, IsDigit i := fun i hi => hout i (List.mem_append_left _ hi)
  have hhi_d : ∀ i ∈ outHi, IsDigit i := fun i hi => hout i (List.mem_append_right _ hi)
  obtain ⟨u, hu, hu0, hum, huf⟩ := exec_clearCode (w := w) zeros hnd'.1 x
  have hfu : Frame x u zeros := ⟨hum, fun i hi _ _ => huf i hi⟩
  have hu_in : ∀ i ∈ inLo, u.regs i = x.regs i := fun i hi =>
    hfu.digit_regs (hin i hi) (fun hm => hdis (List.mem_append_left _ hm) hi)
  have huc_d {i : Fin (r + 4)} (hi : IsDigit i) : (u.set carry 0).regs i = u.regs i :=
    Function.update_of_ne (digit_ne hi).2.1 0 u.regs
  have hut : u.regs total = x.regs total :=
    huf total (fun hm => (digit_ne (hz_d total hm)).1 rfl)
  obtain ⟨z, hz, hzb, _, hzeq, hzm, hzf⟩ := exec_shlDigits (w := w) inLo outHi hlen
    hin hhi_d hnd'.2.1 (fun i hi hj => hdis (List.mem_append_right _ hi) hj) (u.set carry 0)
    (by
      rw [Data.set_regs, Function.update_of_ne base_ne_carry]
      exact (hfu.base_regs hz_d).trans hbase)
    (by rw [Data.set_regs, Function.update_of_ne total_ne_carry, hut]; exact hs)
    (fun i hi => by rw [huc_d (hin i hi), hu_in i hi]; exact ha i hi)
    (by rw [Data.set_regs, Function.update_self]; exact Nat.two_pow_pos _)
  rw [value_congr fun i hi => (huc_d (hin i hi)).trans (hu_in i hi),
    show (u.set carry 0).regs total = x.regs total by
      rw [Data.set_regs, Function.update_of_ne total_ne_carry, hut],
    show (u.set carry 0).regs carry = 0 from rfl, add_zero] at hzeq
  have hzov : z.regs ov = x.regs ov :=
    (hzf ov hov_d (fun hm => hov_not (List.mem_append_right _ hm))).trans
      ((huc_d hov_d).trans (huf ov (fun hm => hov_not (List.mem_append_left _ hm))))
  let z₀ := z.set zero 0
  let y := if z.regs carry = 0 then z₀ else z₀.set ov 1
  have htail : ExecWithin (B := .exact) w (.seq (.op (.const zero 0))
      (.branch (.eq carry zero) .skip (.op (.const ov 1)))) z y 4 := by
    have hbr : ExecWithin (B := .exact) w
        (.branch (.eq carry zero) .skip (.op (.const ov 1))) z₀ y 3 := by
      have hz₀c : z₀.regs carry = z.regs carry := Function.update_of_ne carry_ne_zero 0 z.regs
      by_cases hc0 : z.regs carry = 0
      · have hy_eq : y = z₀ := by simp only [y, hc0, ↓reduceIte]
        rw [hy_eq]
        exact (ExecWithin.branch_pos (B := .exact)
          (by change z₀.regs carry = z₀.regs zero; rw [hz₀c, hc0]; rfl) execSkip).mono (by omega)
      · have hy_eq : y = z₀.set ov 1 := by simp only [y, hc0, ↓reduceIte]
        rw [hy_eq]
        exact ExecWithin.branch_neg (B := .exact)
          (by change z₀.regs carry ≠ z₀.regs zero; rw [hz₀c]; exact hc0)
          (ExecWithin.const (fits_one (by omega)))
    exact (ExecWithin.const (fits_zero w)).seq hbr
  have hy_d : ∀ i, IsDigit i → i ≠ ov → y.regs i = z.regs i := fun i hi hne => by
    dsimp only [y, z₀]
    split_ifs <;> simp [(digit_ne hi).2.2.2, hne]
  have hy_out_lt : value (radix w) z outHi < radix w ^ outHi.length :=
    value_lt_pow (Nat.two_pow_pos (w / 2)) hzb
  have hc_iff : z.regs carry = 0 ↔
      value (radix w) x inLo <<< x.regs total < radix w ^ outHi.length := by
    rw [Nat.shiftLeft_eq]
    constructor
    · intro h0
      rw [h0, zero_mul, add_zero] at hzeq
      rw [← hzeq]
      exact hy_out_lt
    · intro hlt
      by_contra hne
      have := Nat.le_mul_of_pos_left (radix w ^ outHi.length) (Nat.pos_of_ne_zero hne)
      omega
  have hyov_eq : y.regs ov = if z.regs carry = 0 then x.regs ov else 1 := by
    dsimp only [y, z₀]
    split_ifs <;> simp [(digit_ne hov_d).2.2.2, hzov]
  refine ⟨y, (hu.seq ((ExecWithin.const (fits_zero w)).seq (hz.seq htail))).mono (by omega),
    fun i hi => ?_, by rw [hyov_eq]; split_ifs <;> omega,
    by rw [hyov_eq, ← hc_iff]; split_ifs <;> simp_all, fun h0 => ?_, ?_, fun i hi hni hne => ?_⟩
  · rw [hy_d i (hout i hi) (fun h => hov_not (h ▸ hi))]
    rcases List.mem_append.mp hi with hi | hi
    · rw [hzf i (hz_d i hi) (fun hm => hnd'.2.2 i hi i hm rfl), huc_d (hz_d i hi), hu0 i hi]
      exact Nat.two_pow_pos _
    · exact hzb i hi
  · have hc0 : z.regs carry = 0 := by
      rw [hyov_eq] at h0
      by_cases hc : z.regs carry = 0
      · exact hc
      · change (if z.regs carry = 0 then x.regs ov else 1) = 0 at h0
        simp only [hc, ↓reduceIte, one_ne_zero] at h0
    have hzeros0 : ∀ i ∈ zeros, y.regs i = 0 := fun i hi => by
      rw [hy_d i (hz_d i hi) (fun h => hov_not (h ▸ List.mem_append_left _ hi)),
        hzf i (hz_d i hi) (fun hm => hnd'.2.2 i hi i hm rfl), huc_d (hz_d i hi), hu0 i hi]
    rw [value_append, value_eq_zero_of_forall hzeros0, zero_add,
      value_congr fun i hi =>
        hy_d i (hhi_d i hi) (fun h => hov_not (h ▸ List.mem_append_right _ hi)),
      Nat.shiftLeft_eq, ← hzeq, hc0, zero_mul, add_zero]
  · dsimp only [y, z₀]
    split_ifs <;> exact hzm.trans hum
  · rw [hy_d i hi hne, hzf i hi (fun hm => hni (List.mem_append_right _ hm)), huc_d hi,
      huf i (fun hm => hni (List.mem_append_left _ hm))]

private theorem shl_limb_drop_arith {w len lo hi sh ov : ℕ} (hsh : w / 2 ≤ sh) :
    let full := lo + radix w ^ len * hi
    full <<< sh = (lo <<< (sh - w / 2) + radix w ^ len * (hi <<< (sh - w / 2))) * radix w ∧
      (((if hi = 0 then ov else 1) = 0 ∧ lo <<< (sh - w / 2) < radix w ^ len) ↔
        ov = 0 ∧ full <<< sh < radix w ^ (len + 1)) := by
  intro full
  have hsh_eq : sh = sh - w / 2 + w / 2 := by omega
  have hsplit :
      full <<< sh = (lo <<< (sh - w / 2) + radix w ^ len * (hi <<< (sh - w / 2))) * radix w := by
    simp only [full, Nat.shiftLeft_eq]
    conv_lhs => rw [hsh_eq]
    rw [pow_add]
    simp only [radix]
    ring
  refine ⟨hsplit, ?_⟩
  rw [hsplit, pow_succ]
  have hβ : 0 < radix w := Nat.two_pow_pos (w / 2)
  by_cases hhi0 : hi = 0
  · simp only [hhi0, ↓reduceIte, Nat.zero_shiftLeft, mul_zero, add_zero, Nat.mul_lt_mul_right hβ]
  · have hge : radix w ^ len ≤ radix w ^ len * (hi <<< (sh - w / 2)) := by
      rw [Nat.shiftLeft_eq]
      exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.pos_of_ne_zero hhi0) (Nat.two_pow_pos _))
    simp only [hhi0, ↓reduceIte, one_ne_zero, false_and, false_iff]
    exact not_and.mpr fun _ => not_lt.mpr
      (Nat.mul_le_mul_right _ ((Nat.le_add_left _ _).trans' hge))

private theorem exec_shlDispatch {w : ℕ} (hw : 2 ≤ w) (ov : Fin (r + 4))
    (inLoRev zeros outHi : List (Fin (r + 4))) (hlen : inLoRev.length = outHi.length)
    (hin : ∀ i ∈ inLoRev, IsDigit i) (hout : ∀ i ∈ zeros.reverse ++ outHi, IsDigit i)
    (hov_d : IsDigit ov) (hnd : (zeros.reverse ++ outHi).Nodup)
    (hov_not : ov ∉ zeros.reverse ++ outHi) (hov_in : ov ∉ inLoRev)
    (hdis : List.Disjoint (zeros.reverse ++ outHi) inLoRev) (x : Data (r + 4))
    (hbase : x.regs base = radix w) (hz : x.regs zero = w / 2)
    (hfit : Fits w (x.regs total)) (ha : Bounded (radix w) x inLoRev) (hov : x.regs ov ≤ 1) :
    ∃ y, ExecWithin w (shlDispatch ov inLoRev zeros outHi) x y
        (zeros.length + 8 * outHi.length + 6) ∧
      Bounded (radix w) y (zeros.reverse ++ outHi) ∧ y.regs ov ≤ 1 ∧
      (y.regs ov = 0 ↔ x.regs ov = 0 ∧
        value (radix w) x inLoRev.reverse <<< x.regs total < radix w ^ outHi.length) ∧
      (y.regs ov = 0 → value (radix w) y (zeros.reverse ++ outHi) =
        radix w ^ zeros.length * (value (radix w) x inLoRev.reverse <<< x.regs total)) ∧
      y.mem = x.mem ∧ ∀ i, IsDigit i → i ∉ zeros.reverse ++ outHi → i ≠ ov →
        y.regs i = x.regs i := by
  induction inLoRev generalizing zeros outHi x with
  | nil =>
    obtain rfl := List.eq_nil_of_length_eq_zero hlen.symm
    obtain ⟨y, hy, hy0, hym, hyf⟩ := exec_clearCode (w := w) zeros.reverse (by simpa using hnd) x
    refine ⟨y, hy.mono (by simp only [List.length_reverse, List.length_nil]; omega),
      by simpa using bounded_zero_of_forall (β := radix w) (Nat.two_pow_pos _) hy0,
      (hyf ov (by simpa using hov_not)).symm ▸ hov,
      by rw [hyf ov (by simpa using hov_not)]; simp [value],
      fun _ => by simpa [value] using value_eq_zero_of_forall hy0, hym,
      fun i _ hni _ => hyf i (by simpa using hni)⟩
  | cons hi inLoRev ih =>
    obtain ⟨z, outHi, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen.symm
    by_cases hlt : x.regs total < w / 2
    · obtain ⟨y, hy, hyb, hyov, hyiff, hyval, hym, hyf⟩ := exec_shlFinish hw
        (hi :: inLoRev).reverse zeros.reverse (z :: outHi) ov
        (by simp only [List.length_reverse]; exact hlen)
        (fun i hm => hin i (List.mem_reverse.mp hm)) hout hov_d hnd hov_not
        (fun i hm hmj => hdis hm (List.mem_reverse.mp hmj)) x hbase hlt
        (fun i hm => ha i (List.mem_reverse.mp hm)) hov
      have hlen_bound : zeros.reverse.length + 4 * (z :: outHi).length + 5 + 1 ≤
          zeros.length + 8 * (z :: outHi).length + 6 := by
        simp only [List.length_reverse, List.length_cons]
        omega
      exact ⟨y, (ExecWithin.branch_pos (by simp only [Cond.holds_lt, hz, hlt]) hy).mono hlen_bound,
        hyb, hyov, hyiff, by simpa only [List.length_reverse] using hyval, hym, hyf⟩
    · have hsub_fit : Fits w (x.regs total - w / 2) := hfit.of_le (Nat.sub_le _ _)
      let x₁ := (x.set total (x.regs total - w / 2)).set carry 0
      let x₂ := if x.regs hi = 0 then x₁ else x₁.set ov 1
      have hi_d : IsDigit hi := hin hi List.mem_cons_self
      have h12 : ExecWithin (B := .exact) w
          (ram_exact[ total ← total - zero; carry ← #0 ]) x x₁ 2 := by
        wram_exec [hz, show w / 2 ≤ x.regs total by omega, hsub_fit]
      have hhi : x₁.regs hi = x.regs hi :=
        (Function.update_of_ne (digit_ne hi_d).2.1 _ _).trans
          (Function.update_of_ne (digit_ne hi_d).1 _ _)
      have h3 : ExecWithin (B := .exact) w
          (.branch (.eq hi carry) .skip (.op (.const ov 1))) x₁ x₂ 3 := by
        by_cases hhi0 : x.regs hi = 0
        · simpa [x₂, hhi0] using
            (ExecWithin.branch_pos (B := .exact) (by simp only [Cond.holds_eq, hhi, hhi0]; rfl)
              execSkip).mono (by omega)
        · simpa [x₂, hhi0] using
            ExecWithin.branch_neg (B := .exact)
              (by simp only [Cond.holds_eq, hhi]; exact hhi0)
              (ExecWithin.const (fits_one (by omega)))
      have hreassoc : (z :: zeros).reverse ++ outHi = zeros.reverse ++ z :: outHi := by simp
      have hx₂_d : ∀ i, IsDigit i → i ≠ ov → x₂.regs i = x.regs i := fun i hid hne => by
        dsimp only [x₂, x₁]
        split_ifs <;> wram_simp [(digit_ne hid).1, (digit_ne hid).2.1, hne]
      have hx₂_in : ∀ i ∈ inLoRev, x₂.regs i = x.regs i := fun i hm =>
        hx₂_d i (hin i (List.mem_cons_of_mem hi hm))
          (fun h => hov_in (List.mem_cons_of_mem hi (h ▸ hm)))
      have hov_x₂ : x₂.regs ov = if x.regs hi = 0 then x.regs ov else 1 := by
        dsimp only [x₂, x₁]
        split_ifs <;> wram_simp [(digit_ne hov_d).1, (digit_ne hov_d).2.1]
      obtain ⟨hbt, hbc, hbb, hbz⟩ := digit_ne hov_d
      have hx₂_tot : x₂.regs total = x.regs total - w / 2 := by
        dsimp only [x₂, x₁]
        split_ifs <;> wram_simp [hbt.symm]
      obtain ⟨y, hy, hyb, hyov, hyiff, hyval, hym, hyf⟩ := ih (z :: zeros) outHi
        (by simpa using hlen) (fun i hm => hin i (List.mem_cons_of_mem hi hm))
        (hreassoc.symm ▸ hout) (hreassoc.symm ▸ hnd) (hreassoc.symm ▸ hov_not)
        (List.not_mem_of_not_mem_cons hov_in)
        (fun i hm hmi => hdis (hreassoc ▸ hm) (List.mem_cons_of_mem hi hmi)) x₂
        (by dsimp only [x₂, x₁]; split_ifs <;> wram_simp [hbase, hbb.symm])
        (by dsimp only [x₂, x₁]; split_ifs <;> wram_simp [hz, hbz.symm])
        (hx₂_tot ▸ hsub_fit)
        (fun i hm => hx₂_in i hm ▸ ha i (List.mem_cons_of_mem hi hm))
        (by rw [hov_x₂]; split_ifs <;> omega)
      have hval_rev : value (radix w) x (hi :: inLoRev).reverse =
          value (radix w) x inLoRev.reverse + radix w ^ outHi.length * x.regs hi := by
        have hlen' : inLoRev.length = outHi.length := by simpa using hlen
        rw [List.reverse_cons, value_append, value_singleton, List.length_reverse, hlen']
      obtain ⟨hshift_split, hshift_iff⟩ := shl_limb_drop_arith (w := w) (len := outHi.length)
        (lo := value (radix w) x inLoRev.reverse) (hi := x.regs hi) (sh := x.regs total)
        (ov := x.regs ov) (by omega)
      rw [← hval_rev] at hshift_split hshift_iff
      rw [hreassoc] at hyb hyval hyf
      rw [hov_x₂] at hyiff
      rw [hx₂_tot] at hyiff hyval
      rw [value_congr fun i hm => hx₂_in i (List.mem_reverse.mp hm)] at hyiff hyval
      refine ⟨y, ?_, hyb, hyov, hyiff.trans hshift_iff, fun h0 => ?_, ?_,
        fun i hid hni hne => (hyf i hid hni hne).trans (hx₂_d i hid hne)⟩
      · dsimp only [shlDispatch]
        refine ExecWithin.mono (ExecWithin.branch_neg ?_ (h12.seq (h3.seq hy))) ?_
        · simp only [Cond.holds_lt, hz]
          exact hlt
        · simp only [List.length_cons]
          omega
      · have hhi0 : x.regs hi = 0 := by
          rw [hyiff] at h0
          by_contra hne
          simp [hne] at h0
        rw [hyval h0, hshift_split, hhi0, Nat.zero_shiftLeft, mul_zero, add_zero,
          List.length_cons, pow_succ]
        ring
      · dsimp only [x₂, x₁] at hym
        split_ifs at hym <;> exact hym

/-! ### Runtime power of two -/

private def pow2Aux : List (Fin (r + 4)) → Code .exact (r + 4)
  | [] => .skip
  | dst :: ds =>
    .seq
      (.branch (.eq base carry)
        (.op (.const dst 0))
        (.branch (.lt total zero)
          (ram_exact[ dst ← carry <<< total; base ← #1 ])
          (ram_exact[ dst ← #0; total ← total - zero ])))
      (pow2Aux ds)

private theorem isRegOnly_pow2Aux (ds : List (Fin (r + 4))) : IsRegOnlyCode (pow2Aux ds) := by
  induction ds with
  | nil => trivial
  | cons _ _ ih => exact ⟨⟨trivial, ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩⟩, ih⟩

private theorem exec_pow2Aux {w : ℕ} (hw : 2 ≤ w) (ds : List (Fin (r + 4)))
    (hds : ∀ i ∈ ds, IsDigit i) (hnd : ds.Nodup) (x : Data (r + 4))
    (hc : x.regs carry = 1) (hz : x.regs zero = w / 2)
    (hb : x.regs base = 0 ∨ x.regs base = 1)
    (hk : x.regs base = 0 → x.regs total < ds.length * (w / 2) ∧ Fits w (x.regs total)) :
    ∃ y, ExecWithin w (pow2Aux ds) x y (6 * ds.length) ∧
      Bounded (radix w) y ds ∧
      value (radix w) y ds = (if x.regs base = 1 then 0 else 2 ^ x.regs total) ∧
      y.mem = x.mem ∧ ∀ i, IsDigit i → i ∉ ds → y.regs i = x.regs i := by
  induction ds generalizing x with
  | nil =>
    have hb1 : x.regs base = 1 := by
      rcases hb with h0 | h1
      · have := (hk h0).1
        simp at this
      · exact h1
    exact ⟨x, execSkip, by simp [Bounded], by simp [value, hb1], rfl, fun _ _ _ => rfl⟩
  | cons dst ds ih =>
    obtain ⟨hdnot, hnd'⟩ := List.nodup_cons.mp hnd
    have hd0 := hds dst List.mem_cons_self
    have hds' : ∀ i ∈ ds, IsDigit i := fun i hi => hds i (List.mem_cons_of_mem dst hi)
    obtain ⟨hdt, hdc, hdb, hdz⟩ := digit_ne hd0
    rcases hb with hb0 | hb1
    · obtain ⟨hklt, hkfit⟩ := hk hb0
      by_cases hlt : x.regs total < w / 2
      · have hsh : 1 <<< x.regs total = 2 ^ x.regs total := by rw [Nat.shiftLeft_eq, one_mul]
        have hlt_β : 2 ^ x.regs total < radix w := Nat.pow_lt_pow_right (by decide) hlt
        let x₁ := (x.set dst (2 ^ x.regs total)).set base 1
        have hstep : ExecWithin w (ram_exact[ dst ← carry <<< total; base ← #1 ]) x x₁ 2 := by
          wram_exec [hc, hsh, hlt_β.trans (radix_fits hw), fits_one (by omega : w ≠ 0)]
        have hbr : ExecWithin w
            (.branch (.eq base carry) (.op (.const dst 0))
              (.branch (.lt total zero)
                (ram_exact[ dst ← carry <<< total; base ← #1 ])
                (ram_exact[ dst ← #0; total ← total - zero ]))) x x₁ 5 :=
          (ExecWithin.branch_neg (by simp only [Cond.holds_eq, hb0, hc]; decide)
            (ExecWithin.branch_pos (by simp only [Cond.holds_lt, hz, hlt]) hstep)).mono (by omega)
        obtain ⟨y, hy, hyb, hyv, hym, hyf⟩ := ih hds' hnd' x₁
          (by wram_simp [x₁, hdc.symm, hc]) (by wram_simp [x₁, hdz.symm, hz])
          (Or.inr (by wram_simp [x₁])) (by
            intro h
            rw [show x₁.regs base = 1 by wram_simp [x₁]] at h
            cases h)
        have hyd : y.regs dst = 2 ^ x.regs total :=
          (hyf dst hd0 hdnot).trans (by wram_simp [x₁, hdb])
        refine ⟨y, (hbr.seq hy).mono (by simp only [List.length_cons]; omega),
          fun i hi => by
            rcases List.mem_cons.mp hi with rfl | hi
            · exact hyd ▸ hlt_β
            · exact hyb i hi,
          (by
            rw [show x₁.regs base = 1 by wram_simp [x₁]] at hyv
            have hne1 : x.regs base ≠ 1 := by omega
            simp only [value_cons, hyd, hyv, ↓reduceIte, hne1, mul_zero, add_zero]),
          hym, fun i hi hni => (hyf i hi (List.not_mem_of_not_mem_cons hni)).trans
            ((Function.update_of_ne (digit_ne hi).2.2.1 _ _).trans
              (Function.update_of_ne (List.ne_of_not_mem_cons hni) _ _))⟩
      · have hsub_fit : Fits w (x.regs total - w / 2) := hkfit.of_le (Nat.sub_le _ _)
        let x₁ := (x.set dst 0).set total (x.regs total - w / 2)
        have hstep : ExecWithin w (ram_exact[ dst ← #0; total ← total - zero ]) x x₁ 2 := by
          wram_exec [hz, show w / 2 ≤ x.regs total by omega, hsub_fit]
        have hbr : ExecWithin w
            (.branch (.eq base carry) (.op (.const dst 0))
              (.branch (.lt total zero)
                (ram_exact[ dst ← carry <<< total; base ← #1 ])
                (ram_exact[ dst ← #0; total ← total - zero ]))) x x₁ 6 :=
          ExecWithin.branch_neg (by simp only [Cond.holds_eq, hb0, hc]; decide)
            (ExecWithin.branch_neg (by simp only [Cond.holds_lt, hz]; exact hlt) hstep)
        have hx₁t : x₁.regs total = x.regs total - w / 2 := by wram_simp [x₁]
        have hx₁b : x₁.regs base = 0 := by wram_simp [x₁, hdb.symm, hb0]
        obtain ⟨y, hy, hyb, hyv, hym, hyf⟩ := ih hds' hnd' x₁
          (by wram_simp [x₁, hdc.symm, hc]) (by wram_simp [x₁, hdz.symm, hz]) (Or.inl hx₁b)
          (fun _ => ⟨by
            rw [hx₁t]
            rw [List.length_cons, Nat.add_mul, one_mul] at hklt
            omega, hx₁t ▸ hsub_fit⟩)
        have hyd : y.regs dst = 0 := (hyf dst hd0 hdnot).trans (by wram_simp [x₁, hdt])
        refine ⟨y, (hbr.seq hy).mono (by simp only [List.length_cons]; omega),
          fun i hi => by
            rcases List.mem_cons.mp hi with rfl | hi
            · exact hyd ▸ Nat.two_pow_pos _
            · exact hyb i hi,
          ?_, hym, fun i hi hni => (hyf i hi (List.not_mem_of_not_mem_cons hni)).trans
            ((Function.update_of_ne (digit_ne hi).1 _ _).trans
              (Function.update_of_ne (List.ne_of_not_mem_cons hni) _ _))⟩
        have hne1 : x.regs base ≠ 1 := by omega
        simp only [hx₁b, hx₁t, zero_ne_one, ↓reduceIte] at hyv
        rw [value_cons, hyd, zero_add, hyv]
        simp only [hne1, ↓reduceIte, radix]
        rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    · let x₁ := x.set dst 0
      have hbr : ExecWithin w
          (.branch (.eq base carry) (.op (.const dst 0))
            (.branch (.lt total zero)
              (ram_exact[ dst ← carry <<< total; base ← #1 ])
              (ram_exact[ dst ← #0; total ← total - zero ]))) x x₁ 6 :=
        (ExecWithin.branch_pos (by simp only [Cond.holds_eq, hb1, hc])
          (ExecWithin.const (fits_zero w))).mono (by omega)
      have hx₁b : x₁.regs base = 1 := by wram_simp [x₁, hdb.symm, hb1]
      obtain ⟨y, hy, hyb, hyv, hym, hyf⟩ := ih hds' hnd' x₁
        (by wram_simp [x₁, hdc.symm, hc]) (by wram_simp [x₁, hdz.symm, hz]) (Or.inr hx₁b)
        (fun h => absurd (h.symm.trans hx₁b) zero_ne_one)
      have hyd : y.regs dst = 0 := (hyf dst hd0 hdnot).trans (by wram_simp [x₁])
      refine ⟨y, (hbr.seq hy).mono (by simp only [List.length_cons]; omega),
        fun i hi => by
          rcases List.mem_cons.mp hi with rfl | hi
          · exact hyd ▸ Nat.two_pow_pos _
          · exact hyb i hi,
        by
          simp only [hx₁b, ↓reduceIte] at hyv
          simp only [value_cons, hyd, hyv, hb1, ↓reduceIte, mul_zero, add_zero], hym,
        fun i hi hni => (hyf i hi (List.not_mem_of_not_mem_cons hni)).trans
          (by simp [x₁, List.ne_of_not_mem_cons hni])⟩

/-! ### Bitwise -/

private def bitwiseAux (f : BinOp) :
    List (Fin (r + 4)) → List (Fin (r + 4)) → List (Fin (r + 4)) → Code .exact (r + 4)
  | a :: as, b :: bs, d :: ds => .seq (.op (.exactBin f d a b)) (bitwiseAux f as bs ds)
  | _, _, _ => .skip

private theorem isRegOnly_bitwiseAux (f : BinOp) (as bs ds : List (Fin (r + 4))) :
    IsRegOnlyCode (bitwiseAux f as bs ds) := by
  induction as generalizing bs ds with
  | nil => trivial
  | cons _ _ ih =>
    cases bs <;> cases ds <;> first | trivial | exact ⟨trivial, ih _ _⟩

private theorem evalExact_of_supported {f : BinOp} (hf : Bitwise.Supported f) (a b : ℕ) :
    f.evalExact a b = some (f.eval a b) := by
  rcases hf with rfl | rfl | rfl <;> rfl

private theorem exec_bitwiseAux {w : ℕ} {f : BinOp} (hf : Bitwise.Supported f)
    (as bs ds : List (Fin (r + 4))) (hab : as.length = ds.length) (hbb : bs.length = ds.length)
    (hnd : ds.Nodup) (hdis : List.Disjoint ds (as ++ bs))
    (x : Data (r + 4)) (ha : Bounded (radix w) x as) (hb : Bounded (radix w) x bs) :
    ∃ y, ExecWithin w (bitwiseAux f as bs ds) x y ds.length ∧
      Bounded (radix w) y ds ∧
      value (radix w) y ds = f.eval (value (radix w) x as) (value (radix w) x bs) ∧
      y.mem = x.mem ∧ ∀ i ∉ ds, y.regs i = x.regs i := by
  induction ds generalizing as bs x with
  | nil =>
    obtain rfl := List.eq_nil_of_length_eq_zero hab
    obtain rfl := List.eq_nil_of_length_eq_zero hbb
    rcases hf with rfl | rfl | rfl <;>
      exact ⟨x, execSkip, by simp [Bounded], by simp [value, BinOp.eval], rfl, fun _ _ => rfl⟩
  | cons d ds ih =>
    obtain ⟨a, as, rfl⟩ := List.exists_cons_of_length_eq_add_one hab
    obtain ⟨b, bs, rfl⟩ := List.exists_cons_of_length_eq_add_one hbb
    obtain ⟨hdnot, hnd'⟩ := List.nodup_cons.mp hnd
    have hlt := Bitwise.eval_lt hf (ha a List.mem_cons_self) (hb b List.mem_cons_self)
    have hfit : Fits w (f.eval (x.regs a) (x.regs b)) :=
      hlt.trans_le (Nat.pow_le_pow_right (by decide) (Nat.div_le_self w 2))
    let z := x.set d (f.eval (x.regs a) (x.regs b))
    have hz : ExecWithin w (.op (.exactBin f d a b)) x z 1 :=
      ExecWithin.op (by
        rw [Op.eval_exactBin, evalExact_of_supported hf]
        exact Data.put_of_fits hfit)
    have hza : ∀ i ∈ as, z.regs i = x.regs i := fun i hi => by
      have hne : i ≠ d := fun h => hdis (h ▸ List.mem_cons_self)
        (List.mem_append_left _ (List.mem_cons_of_mem a hi))
      simp [z, hne]
    have hzb : ∀ i ∈ bs, z.regs i = x.regs i := fun i hi => by
      have hne : i ≠ d := fun h => hdis (h ▸ List.mem_cons_self)
        (List.mem_append_right _ (List.mem_cons_of_mem b hi))
      simp [z, hne]
    have hdis' : List.Disjoint ds (as ++ bs) := fun i hi hj =>
      hdis (List.mem_cons_of_mem d hi)
        (by simp only [List.mem_append, List.mem_cons] at hj ⊢; tauto)
    obtain ⟨y, hy, hyb, hyv, hym, hyf⟩ := ih as bs (by simpa using hab) (by simpa using hbb)
      hnd' hdis' z (fun i hi => hza i hi ▸ ha i (List.mem_cons_of_mem a hi))
      (fun i hi => hzb i hi ▸ hb i (List.mem_cons_of_mem b hi))
    have hyd : y.regs d = f.eval (x.regs a) (x.regs b) := (hyf d hdnot).trans (by simp [z])
    refine ⟨y, (hz.seq hy).mono (by simp only [List.length_cons]; omega),
      fun i hi => by rcases List.mem_cons.mp hi with rfl | hi; exacts [hyd ▸ hlt, hyb i hi],
      ?_, hym, fun i hi => (hyf i (List.not_mem_of_not_mem_cons hi)).trans
        (by simp [z, List.ne_of_not_mem_cons hi])⟩
    rw [value_cons, value_cons, value_cons, hyd, hyv, value_congr hza, value_congr hzb]
    exact (Bitwise.eval_cons hf (ha a List.mem_cons_self) (hb b List.mem_cons_self) _ _).symm

/-! ### Normalized multiword division (Algorithm D) -/

private theorem norm_scale_bounds {w vTop : ℕ} (hw : 2 ≤ w) (hv_pos : 1 ≤ vTop)
    (hv_lt : vTop < radix w) :
    let s := radix w / (vTop + 1)
    1 ≤ s ∧ s < radix w ∧ s * (vTop + 1) ≤ radix w ∧ radix w ≤ 2 * (s * vTop) := by
  intro s
  have hβ : 2 ≤ radix w := one_lt_radix hw
  have heven : 2 ∣ radix w := dvd_pow_self 2 (by omega)
  have hs_pos : 1 ≤ s := Nat.div_pos hv_lt (by omega)
  have hs_le : s * (vTop + 1) ≤ radix w := Nat.div_mul_le_self _ _
  have hs_lt : s < radix w := by nlinarith
  have htop : radix w < (s + 1) * (vTop + 1) := by
    have := Nat.lt_div_mul_add (a := radix w) (show 0 < vTop + 1 by omega)
    dsimp only [s]
    linarith
  refine ⟨hs_pos, hs_lt, hs_le, ?_⟩
  rcases eq_or_lt_of_le hs_pos with hs1 | hs2
  · obtain ⟨t, ht⟩ := heven
    rw [← hs1] at htop ⊢
    omega
  · rcases eq_or_lt_of_le hv_pos with hv1 | hv2
    · obtain ⟨t, ht⟩ := heven
      have : s = t := by
        dsimp only [s]
        rw [ht, ← hv1]
        omega
      nlinarith
    · nlinarith

private theorem trial_quot_bounds {β k U V wHi wMid vHi : ℕ} (hβ : 2 ≤ β)
    (hv_norm : β ≤ 2 * vHi) (hU_lt : U < β * V)
    (hU_lo : (wHi * β + wMid) * β ^ (k - 1) ≤ U)
    (hU_hi : U < (wHi * β + wMid + 1) * β ^ (k - 1))
    (hV_lo : vHi * β ^ (k - 1) ≤ V)
    (hV_hi : V < (vHi + 1) * β ^ (k - 1)) :
    let qStar := U / V
    let qHat := min (β - 1) ((wHi * β + wMid) / vHi)
    qStar < β ∧ qStar ≤ qHat ∧ qHat ≤ qStar + 2 := by
  intro qStar qHat
  have hv_pos : 0 < vHi := by omega
  have hpow_pos : 0 < β ^ (k - 1) := Nat.pow_pos (by omega)
  have hV_pos : 0 < V := lt_of_lt_of_le (Nat.mul_pos hv_pos hpow_pos) hV_lo
  have hq_lt : qStar < β := (Nat.div_lt_iff_lt_mul hV_pos).mpr (by linarith)
  have hq_le_div : qStar ≤ (wHi * β + wMid) / vHi := by
    refine (Nat.le_div_iff_mul_le hv_pos).mpr ?_
    have hmul : qStar * V ≤ U := Nat.div_mul_le_self U V
    have h1 : qStar * vHi * β ^ (k - 1) < (wHi * β + wMid + 1) * β ^ (k - 1) := by nlinarith
    have h2 : qStar * vHi < wHi * β + wMid + 1 := Nat.lt_of_mul_lt_mul_right h1
    omega
  have hq_le : qStar ≤ qHat := le_min (by omega) hq_le_div
  have hq_upper : qHat ≤ qStar + 2 := by
    by_contra hgt
    have hq_ge : qStar + 3 ≤ qHat := by omega
    have hq_le_b : qHat ≤ β - 1 := min_le_left _ _
    have hq_mul : qHat * vHi ≤ wHi * β + wMid :=
      (Nat.le_div_iff_mul_le hv_pos).mp (min_le_right _ _)
    have hrem : U < (qStar + 1) * V := by
      have := Nat.lt_div_mul_add (a := U) hV_pos
      dsimp only [qStar]
      linarith
    have hstep1 : (qStar + 1) * V < (qHat - 2) * (vHi + 1) * β ^ (k - 1) := by
      have ha : (qStar + 1) * V < (qStar + 1) * ((vHi + 1) * β ^ (k - 1)) :=
        Nat.mul_lt_mul_of_pos_left hV_hi (Nat.succ_pos qStar)
      have hle_q : qStar + 1 ≤ qHat - 2 := Nat.le_sub_of_add_le hq_ge
      have hb : (qStar + 1) * ((vHi + 1) * β ^ (k - 1)) ≤ (qHat - 2) * ((vHi + 1) * β ^ (k - 1)) :=
        Nat.mul_le_mul_right ((vHi + 1) * β ^ (k - 1)) hle_q
      linarith
    have hstep2 : (qHat - 2) * (vHi + 1) ≤ qHat * vHi := by
      have h2 : 2 ≤ qHat := by
        have : 3 ≤ qHat := Nat.le_trans (Nat.le_add_left 3 qStar) hq_ge
        exact Nat.le_of_succ_le this
      have hcancel : qHat - 2 + 2 = qHat := Nat.sub_add_cancel h2
      have hle_sub : qHat + 1 ≤ β :=
        Nat.succ_le_of_lt (Nat.lt_of_le_of_lt hq_le_b (Nat.sub_lt (by omega) Nat.one_pos))
      nlinarith
    have hstep3 : (qHat - 2) * (vHi + 1) * β ^ (k - 1) ≤ U :=
      (Nat.mul_le_mul_right (β ^ (k - 1)) (hstep2.trans hq_mul)).trans hU_lo
    exact not_lt_of_ge hstep3 (hrem.trans hstep1)
  exact ⟨hq_lt, hq_le, hq_upper⟩

private theorem div_mod_unique_of_eq {u v q rem : ℕ} (hrem : rem < v) (heq : rem + q * v = u) :
    q = u / v ∧ rem = u % v := by
  have hv : 0 < v := Nat.zero_lt_of_lt hrem
  refine ⟨?_, ?_⟩
  · rw [← heq, Nat.add_mul_div_right _ _ hv, Nat.div_eq_of_lt hrem, zero_add]
  · rw [← heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrem]

private def divAdjustCode (win v' prodLo : List (Fin (r + 4)))
    (prodHi qHat flag oneR : Fin (r + 4)) : Code .exact (r + 4) :=
  .seq (cmpLtCode win (prodLo ++ [prodHi]) flag)
    (.branch (.eq flag oneR)
      (.seq (.op (.exactBin .sub qHat qHat oneR)) (mulScalarCode qHat v' prodLo prodHi))
      .skip)

private def divDigitStepCode (win v' prodLo : List (Fin (r + 4)))
    (prodHi wMid wHi vHi qDst qHat flag oneR : Fin (r + 4)) : Code .exact (r + 4) :=
  let trial : Code .exact (r + 4) := ram_exact[
    total ← wHi * base;
    total ← total + wMid;
    qHat ← total / vHi;
    if qHat < base then [ total ← total ] else [ qHat ← base - oneR ] ]
  let adj := divAdjustCode win v' prodLo prodHi qHat flag oneR
  .seq trial
    (.seq (mulScalarCode qHat v' prodLo prodHi)
      (.seq adj
        (.seq adj
          (.seq (.op (.copy zero oneR))
            (.seq (.op (.const carry 0))
              (.seq (subDigits win (prodLo ++ [prodHi]) win)
                (.op (.copy qDst qHat))))))))

private theorem isRegOnly_divDigitStepCode (win v' prodLo : List (Fin (r + 4)))
    (prodHi wMid wHi vHi qDst qHat flag oneR : Fin (r + 4)) :
    IsRegOnlyCode (divDigitStepCode win v' prodLo prodHi wMid wHi vHi qDst qHat flag oneR) := by
  have hadj : IsRegOnlyCode (divAdjustCode win v' prodLo prodHi qHat flag oneR) :=
    ⟨⟨trivial, isRegOnly_ltAux _ _ _⟩, ⟨trivial, isRegOnly_mulScalarCode _ _ _ _⟩, trivial⟩
  exact ⟨by simp [IsRegOnlyCode, IsRegOnlyOp, Op.exactBin], isRegOnly_mulScalarCode _ _ _ _,
    hadj, hadj, trivial, trivial, isRegOnly_subDigits _ _ _, trivial⟩

/-- Bundled disjointness constraints shared across `divAdjustCode` and `divDigitStepCode`. -/
private structure DivStepLayout (r k : ℕ) where
  win : List (Fin (r + 4))
  v' : List (Fin (r + 4))
  prodLo : List (Fin (r + 4))
  prodHi : Fin (r + 4)
  qHat : Fin (r + 4)
  flag : Fin (r + 4)
  oneR : Fin (r + 4)
  hwin_len : win.length = k + 1
  hv_len : v'.length = k
  hp_len : prodLo.length = k
  hall_digit : ∀ i ∈ win ++ v' ++ (prodLo ++ [prodHi]) ++ [qHat, flag, oneR], IsDigit i
  hall_nodup : (win ++ v' ++ (prodLo ++ [prodHi]) ++ [qHat, flag, oneR]).Nodup

private theorem DivStepLayout.written_disj {k : ℕ} (L : DivStepLayout r k) :
    let prod := L.prodLo ++ [L.prodHi]
    L.win.Nodup ∧ prod.Nodup ∧ List.Disjoint prod L.v' ∧ List.Disjoint L.win prod ∧
      L.qHat ∉ prod ∧ L.qHat ∉ L.win ∧ L.qHat ∉ L.v' ∧
      L.flag ∉ L.win ++ prod ∧ L.oneR ∉ L.win ++ prod ∧
      L.qHat ≠ L.flag ∧ L.qHat ≠ L.oneR ∧ L.flag ≠ L.oneR := by
  have h1 := List.nodup_append.mp L.hall_nodup
  have h2 := List.nodup_append.mp h1.1
  have h3 := List.nodup_append.mp h2.1
  have h4 := h1.2.1
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h4
  refine ⟨h3.1, h2.2.1, fun i hi hj => h2.2.2 i (List.mem_append_right _ hj) i hi rfl,
    fun i hi hj => h2.2.2 i (List.mem_append_left _ hi) i hj rfl,
    fun hm => h1.2.2 _ (List.mem_append_right _ hm) _ (by simp) rfl,
    fun hm => h1.2.2 _ (List.mem_append_left _ (List.mem_append_left _ hm)) _ (by simp) rfl,
    fun hm => h1.2.2 _ (List.mem_append_left _ (List.mem_append_right _ hm)) _ (by simp) rfl,
    fun hm => by
      rcases List.mem_append.mp hm with hm | hm
      · exact h1.2.2 _ (List.mem_append_left _ (List.mem_append_left _ hm)) _ (by simp) rfl
      · exact h1.2.2 _ (List.mem_append_right _ hm) _ (by simp) rfl,
    fun hm => by
      rcases List.mem_append.mp hm with hm | hm
      · exact h1.2.2 _ (List.mem_append_left _ (List.mem_append_left _ hm)) _ (by simp) rfl
      · exact h1.2.2 _ (List.mem_append_right _ hm) _ (by simp) rfl,
    h4.1.1, h4.1.2, h4.2.1⟩

private theorem exec_divAdjust {w k : ℕ} (hw : 2 ≤ w) (L : DivStepLayout r k) (x : Data (r + 4))
    (hbase : x.regs base = radix w) (hone : x.regs L.oneR = 1)
    (hwin : Bounded (radix w) x L.win) (hv : Bounded (radix w) x L.v')
    (hprod : Bounded (radix w) x (L.prodLo ++ [L.prodHi]))
    (hq_lt : x.regs L.qHat < radix w)
    (hpeq : value (radix w) x (L.prodLo ++ [L.prodHi]) = x.regs L.qHat * value (radix w) x L.v') :
    let q' := if value (radix w) x L.win < x.regs L.qHat * value (radix w) x L.v'
      then x.regs L.qHat - 1 else x.regs L.qHat
    ∃ y, ExecWithin w (divAdjustCode L.win L.v' L.prodLo L.prodHi L.qHat L.flag L.oneR) x y
        (10 * k + 9) ∧
      y.regs L.qHat = q' ∧ y.regs L.qHat < radix w ∧
      Bounded (radix w) y (L.prodLo ++ [L.prodHi]) ∧
      value (radix w) y (L.prodLo ++ [L.prodHi]) = q' * value (radix w) x L.v' ∧
      Frame x y (L.qHat :: L.flag :: (L.prodLo ++ [L.prodHi])) := by
  intro q'
  set prod := L.prodLo ++ [L.prodHi]
  obtain ⟨_, hp_nd, hdis_pv, _, hq_p, _, hq_v, hf_wp, ho_wp, hqf, hqo, hfo⟩ := L.written_disj
  have hlen_p : prod.length = k + 1 := by simp [prod, L.hp_len]
  have hdig : ∀ i ∈ L.win ++ L.v' ++ prod ++ [L.qHat, L.flag, L.oneR], IsDigit i := L.hall_digit
  obtain ⟨u, hu, _, huiff, hum, huf⟩ := exec_cmpLtCode (w := w) (by omega) L.win prod L.flag
    (by rw [L.hwin_len, hlen_p]) hf_wp x hwin hprod
  have hfu : Frame x u [L.flag] := ⟨hum, fun i hi _ _ => huf i (by simpa using hi)⟩
  rw [hpeq] at huiff
  by_cases hlt : value (radix w) x L.win < x.regs L.qHat * value (radix w) x L.v'
  · have hq_pos : 1 ≤ x.regs L.qHat := by
      by_contra h0
      simp [show x.regs L.qHat = 0 by omega] at hlt
    have hu_flag : u.regs L.flag = 1 := huiff.mpr hlt
    have hu_one : u.regs L.oneR = 1 := (huf L.oneR hfo.symm).trans hone
    have hu_q : u.regs L.qHat = x.regs L.qHat := huf L.qHat hqf
    have hq_sub_fit : Fits w (x.regs L.qHat - 1) :=
      Nat.lt_of_le_of_lt (Nat.sub_le _ _) (hq_lt.trans (radix_fits hw))
    let u₁ := u.set L.qHat (x.regs L.qHat - 1)
    have hdec : ExecWithin w (.op (.exactBin .sub L.qHat L.qHat L.oneR)) u u₁ 1 := by
      wram_exec [hu_q, hu_one, hq_pos, hq_sub_fit]
    have hfu₁ : Frame u u₁ [L.qHat] := frame_set_mem u _
    have hv_u₁ : ∀ i ∈ L.v', u₁.regs i = x.regs i := fun i hi => by
      have hne1 : i ≠ L.qHat := fun h => hq_v (h ▸ hi)
      have hne2 : i ≠ L.flag := by
        intro h
        exact (List.nodup_append.mp L.hall_nodup).2.2 L.flag
          (by simp [h ▸ hi]) L.flag (by simp) rfl
      simp [u₁, hne1, huf i hne2]
    have hq_d : IsDigit L.qHat := hdig L.qHat (by simp)
    have hp_d : ∀ i ∈ prod, IsDigit i := fun i hi =>
    hdig i (List.mem_append_left _ (List.mem_append_right _ hi))
    have hv_d : ∀ i ∈ L.v', IsDigit i := fun i hi => hdig i (by simp [hi])
    obtain ⟨y, hy, hyb, hyv, hyf⟩ := exec_mulScalarCode (w := w) L.qHat L.v' L.prodLo L.prodHi
      (L.hv_len.trans L.hp_len.symm) hq_d hv_d hp_d hp_nd hq_p hdis_pv u₁
      (by
        rw [Data.set_regs, Function.update_of_ne (digit_ne hq_d).2.2.1.symm]
        exact (hfu.base_regs (by simp [hdig L.flag])).trans hbase)
      (by simp [u₁]; omega) (fun i hi => hv_u₁ i hi ▸ hv i hi)
    have hyq : y.regs L.qHat = x.regs L.qHat - 1 :=
      (hyf.digit_regs hq_d hq_p).trans (by simp [u₁])
    rw [value_congr hv_u₁] at hyv
    refine ⟨y,
      (hu.seq (ExecWithin.branch_pos (by simp [hu_flag, hu_one]) (hdec.seq hy))).mono
        (by rw [L.hwin_len, L.hp_len]; omega),
      by simpa [q', hlt] using hyq, by omega, hyb, by simpa [q', hlt, u₁] using hyv,
      frame_trans (frame_mono hfu fun _ h =>
          List.mem_singleton.mp h ▸ List.mem_cons_of_mem _ List.mem_cons_self)
        (frame_trans (frame_mono hfu₁ fun _ h => List.mem_singleton.mp h ▸ List.mem_cons_self)
          (frame_mono hyf fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))⟩
  · have hu_flag : u.regs L.flag ≠ 1 := mt huiff.mp hlt
    have hu_one : u.regs L.oneR = 1 := (huf L.oneR hfo.symm).trans hone
    refine ⟨u,
      (hu.seq (ExecWithin.branch_neg (by simp [hu_flag, hu_one]) execSkip)).mono
        (by rw [L.hwin_len]; omega),
      by simp [q', hlt, huf L.qHat hqf], by rw [huf L.qHat hqf]; exact hq_lt,
      fun i hi => by
        rw [huf i (fun h => hf_wp (List.mem_append_right _ (h ▸ hi)))]
        exact hprod i hi,
      by rw [value_congr fun i hi => huf i (fun h => hf_wp (List.mem_append_right _ (h ▸ hi))),
        hpeq]; simp [q', hlt],
      frame_mono hfu (fun i hi => by
        obtain rfl := List.mem_singleton.mp hi
        exact List.mem_cons_of_mem _ List.mem_cons_self)⟩

private theorem value_split_top2 {β k : ℕ} (hk : 2 ≤ k) (hβ : 0 < β) {x : Data (r + 4)}
    {win : List (Fin (r + 4))} (hlen : win.length = k + 1) (hb : Bounded β x win) :
    let wHi := x.regs win[k]
    let wMid := x.regs win[k - 1]
    (wHi * β + wMid) * β ^ (k - 1) ≤ value β x win ∧
      value β x win < (wHi * β + wMid + 1) * β ^ (k - 1) := by
  intro wHi wMid
  have h1 : win.take (k - 1) ++ [win[k - 1], win[k]] = win := by
    refine List.ext_getElem (by simp [hlen]; omega) fun i hi1 hi2 => ?_
    have htlen : (win.take (k - 1)).length = k - 1 := List.length_take_of_le (by omega)
    by_cases hlt : i < k - 1
    · rw [List.getElem_append_left (by omega)]
      exact List.getElem_take
    · rw [List.getElem_append_right (by omega)]
      simp only [htlen]
      have hidx : i - (k - 1) = 0 ∨ i - (k - 1) = 1 := by omega
      rcases hidx with h0 | h1
      · simp only [h0, List.getElem_cons_zero]
        congr 1
        omega
      · simp only [h1, List.getElem_cons_succ, List.getElem_cons_zero]
        congr 1
        omega
  have hlo : value β x (win.take (k - 1)) < β ^ (k - 1) := by
    have := value_lt_pow hβ (bounded_mono hb (List.take_subset (k - 1) win))
    rwa [List.length_take_of_le (by omega)] at this
  have hval : value β x win = value β x (win.take (k - 1)) + (wHi * β + wMid) * β ^ (k - 1) := by
    conv_lhs => rw [← h1]
    rw [value_append, List.length_take_of_le (by omega), value_cons, value_singleton]
    ring
  rw [hval]
  constructor
  · exact Nat.le_add_left _ _
  · linarith

private theorem value_split_top1 {β k : ℕ} (hk : 1 ≤ k) (hβ : 0 < β) {x : Data (r + 4)}
    {vs : List (Fin (r + 4))} (hlen : vs.length = k) (hb : Bounded β x vs) :
    x.regs vs[k - 1] * β ^ (k - 1) ≤ value β x vs ∧
      value β x vs < (x.regs vs[k - 1] + 1) * β ^ (k - 1) := by
  have h1 : vs.take (k - 1) ++ [vs[k - 1]] = vs := by
    have h := List.take_succ_eq_append_getElem (l := vs) (i := k - 1) (by omega)
    have hlen' : k - 1 + 1 = vs.length := by omega
    rw [← h, hlen', List.take_length]
  have hlo : value β x (vs.take (k - 1)) < β ^ (k - 1) := by
    have := value_lt_pow hβ (bounded_mono hb (List.take_subset (k - 1) vs))
    rwa [List.length_take_of_le (by omega)] at this
  have hval : value β x vs = value β x (vs.take (k - 1)) + x.regs vs[k - 1] * β ^ (k - 1) := by
    conv_lhs => rw [← h1]
    rw [value_append, List.length_take_of_le (by omega), value_singleton, Nat.mul_comm]
  rw [hval, Nat.add_mul, one_mul]
  exact ⟨Nat.le_add_left _ _, by linarith⟩

private theorem exec_trialQuot {w k : ℕ} (hw : 2 ≤ w) (hk : 2 ≤ k) (L : DivStepLayout r k)
    (x : Data (r + 4)) (hbase : x.regs base = radix w) (hone : x.regs L.oneR = 1)
    (hwin : Bounded (radix w) x L.win)
    (hv_norm : radix w ≤ 2 * x.regs (L.v'[k - 1]'(by rw [L.hv_len]; omega))) :
    let wHi := L.win[k]'(by rw [L.hwin_len]; omega)
    let wMid := L.win[k - 1]'(by rw [L.hwin_len]; omega)
    let vHi := L.v'[k - 1]'(by rw [L.hv_len]; omega)
    let qHat0 := min (radix w - 1) ((x.regs wHi * radix w + x.regs wMid) / x.regs vHi)
    ∃ y, ExecWithin w (ram_exact[
        total ← wHi * base;
        total ← total + wMid;
        L.qHat ← total / vHi;
        if L.qHat < base then [ total ← total ] else [ L.qHat ← base - L.oneR ] ]) x y 6 ∧
      y.regs L.qHat = qHat0 ∧ Frame x y [L.qHat] := by
  intro wHi wMid vHi qHat0
  have hβ : 2 ≤ radix w := one_lt_radix hw
  have hwhi : x.regs wHi < radix w := hwin wHi (List.getElem_mem _)
  have hwmid : x.regs wMid < radix w := hwin wMid (List.getElem_mem _)
  have hvpos : 0 < x.regs vHi := by
    dsimp only [vHi]
    omega
  have hnum_lt : x.regs wHi * radix w + x.regs wMid < radix w ^ 2 := by nlinarith
  have hnum_fit : Fits w (x.regs wHi * radix w + x.regs wMid) := hnum_lt.trans_le (radix_sq_le w)
  have hmul_fit : Fits w (x.regs wHi * radix w) := hnum_fit.of_le (Nat.le_add_right _ _)
  set t := (x.regs wHi * radix w + x.regs wMid) / x.regs vHi
  have ht_fit : Fits w t := hnum_fit.of_le (Nat.div_le_self _ _)
  have hhi_t : wHi ≠ total := (digit_ne (L.hall_digit wHi (by simp [wHi]))).1
  have hmid_t : wMid ≠ total := (digit_ne (L.hall_digit wMid (by simp [wMid]))).1
  have hv_t : vHi ≠ total := (digit_ne (L.hall_digit vHi (by simp [vHi]))).1
  have hq_d : IsDigit L.qHat := L.hall_digit L.qHat (by simp)
  have hqo : L.oneR ≠ L.qHat := L.written_disj.2.2.2.2.2.2.2.2.2.2.1.symm
  have hpred := fits_pred_radix hw
  by_cases hlt : t < radix w
  · wram_exec [hbase, hmul_fit, hnum_fit, ht_fit, hvpos.ne', hhi_t, hmid_t, hv_t, hlt,
      (digit_ne hq_d).2.2.1.symm]
    refine ⟨?_, rfl, fun i hi _ _ => ?_⟩
    · wram_simp [t]
      exact (Nat.min_eq_right (Nat.le_sub_one_of_lt hlt)).symm
    · simp only [List.mem_singleton] at hi
      wram_simp
  · have hb_one : 1 ≤ radix w := by omega
    wram_exec [hbase, hone, hmul_fit, hnum_fit, ht_fit, hvpos.ne', hhi_t, hmid_t, hv_t, hlt,
      hb_one, hpred, (digit_ne hq_d).2.2.1.symm, hqo,
      (digit_ne (L.hall_digit L.oneR (by simp))).1]
    · refine ⟨?_, rfl, fun i hi _ _ => ?_⟩
      · simp only [Data.set_regs, Function.update_self,
          Function.update_of_ne (digit_ne (L.hall_digit L.oneR (by simp))).1, hone]
        exact (Nat.min_eq_left (Nat.le_trans (Nat.sub_le _ _) (Nat.not_lt.mp hlt))).symm
      · simp only [List.mem_singleton] at hi
        wram_simp
    · rw [Data.set_regs, Function.update_of_ne (digit_ne (L.hall_digit L.oneR (by simp))).1,
        Data.set_regs, Function.update_of_ne (digit_ne (L.hall_digit L.oneR (by simp))).1, hone]
      exact hb_one

private theorem two_adjust_eq_div {U V q0 : ℕ} (hV : 0 < V)
    (hlo : U / V ≤ q0) (hhi : q0 ≤ U / V + 2) :
    let step (q : ℕ) := if U < q * V then q - 1 else q
    step (step q0) = U / V := by
  intro step
  have hle : U / V * V ≤ U := Nat.div_mul_le_self U V
  have hgt : U < (U / V + 1) * V := by
    have := Nat.lt_div_mul_add (a := U) hV
    linarith
  have hcases : q0 = U / V ∨ q0 = U / V + 1 ∨ q0 = U / V + 2 := by omega
  rcases hcases with rfl | rfl | rfl
  · simp [step, not_lt.mpr hle]
  · simp [step, hgt, not_lt.mpr hle]
  · have hgt2 : U < (U / V + 2) * V := by nlinarith
    simp [step, hgt2, hgt]

private theorem DivStepLayout.frame_keep {w k : ℕ} (L : DivStepLayout r k)
    {x s : Data (r + 4)} (hf : Frame x s (L.qHat :: L.flag :: (L.prodLo ++ [L.prodHi])))
    (hbase : x.regs base = radix w) (hone : x.regs L.oneR = 1)
    (hwin : Bounded (radix w) x L.win) (hv : Bounded (radix w) x L.v') :
    s.regs base = radix w ∧ s.regs L.oneR = 1 ∧
      Bounded (radix w) s L.win ∧ Bounded (radix w) s L.v' ∧
      value (radix w) s L.win = value (radix w) x L.win ∧
      value (radix w) s L.v' = value (radix w) x L.v' := by
  set prod := L.prodLo ++ [L.prodHi]
  obtain ⟨_, _, hdis_pv, hdis_wp, _, hq_w, hq_v, hf_wp, ho_wp, _, hqo, hfo⟩ := L.written_disj
  have hdig := L.hall_digit
  have hw_d : ∀ i ∈ L.win, IsDigit i := fun i hi => hdig i (by simp [hi])
  have hv_d : ∀ i ∈ L.v', IsDigit i := fun i hi => hdig i (by simp [hi])
  have hd_all : ∀ i ∈ L.qHat :: L.flag :: prod, IsDigit i := fun i hi => by
    simp only [List.mem_cons] at hi
    rcases hi with rfl | rfl | hi
    · exact hdig L.qHat (by simp)
    · exact hdig L.flag (by simp)
    · exact hdig i (List.mem_append_left _ (List.mem_append_right _ hi))
  have hnw : ∀ i ∈ L.win, i ∉ L.qHat :: L.flag :: prod := fun i hi hm => by
    simp only [List.mem_cons] at hm
    rcases hm with rfl | rfl | hm
    · exact hq_w hi
    · exact hf_wp (List.mem_append_left _ hi)
    · exact hdis_wp hi hm
  have hnv : ∀ i ∈ L.v', i ∉ L.qHat :: L.flag :: prod := fun i hi hm => by
    simp only [List.mem_cons] at hm
    rcases hm with rfl | rfl | hm
    · exact hq_v hi
    · exact (List.nodup_append.mp L.hall_nodup).2.2 L.flag (by simp [hi]) L.flag (by simp) rfl
    · exact hdis_pv hm hi
  have hno : L.oneR ∉ L.qHat :: L.flag :: prod := fun hm => by
    simp only [List.mem_cons] at hm
    rcases hm with h | h | h
    · exact hqo h.symm
    · exact hfo h.symm
    · exact ho_wp (List.mem_append_right _ h)
  have ho_d : IsDigit L.oneR := hdig L.oneR (by simp)
  exact ⟨(hf.base_regs hd_all).trans hbase, (hf.digit_regs ho_d hno).trans hone,
    hf.bounded_of_digits hw_d hnw hwin, hf.bounded_of_digits hv_d hnv hv,
    hf.value_eq_of_digits hw_d hnw, hf.value_eq_of_digits hv_d hnv⟩

private theorem preserves_base_clearCode (ds : List (Fin (r + 4))) (hd : base ∉ ds) :
    (clearCode ds).Preserves base := by
  induction ds with
  | nil => trivial
  | cons _ _ ih =>
    exact ⟨by simp [Code.Preserves, Op.dest, (List.ne_of_not_mem_cons hd).symm],
      ih (List.not_mem_of_not_mem_cons hd)⟩

private theorem preserves_base_mulAddRow (a : Fin (r + 4)) (bs ds : List (Fin (r + 4)))
    (hd : base ∉ ds) : (mulAddRow a bs ds).Preserves base := by
  induction bs generalizing ds with
  | nil => trivial
  | cons _ _ ih =>
    cases ds with
    | nil => trivial
    | cons _ _ =>
      exact ⟨by
        simp [mulAddCell, Code.Preserves, Op.dest, Op.exactBin, (List.ne_of_not_mem_cons hd).symm],
        ih _ (List.not_mem_of_not_mem_cons hd)⟩

private theorem preserves_base_subDigits (as bs ds : List (Fin (r + 4))) (hd : base ∉ ds) :
    (subDigits as bs ds).Preserves base := by
  induction as generalizing bs ds with
  | nil => trivial
  | cons _ _ ih =>
    cases bs <;> cases ds <;> try trivial
    exact ⟨by
      simp [subCell, Code.Preserves, Op.dest, Op.exactBin, (List.ne_of_not_mem_cons hd).symm],
      ih _ _ (List.not_mem_of_not_mem_cons hd)⟩

private theorem preserves_base_ltAux (flag : Fin (r + 4)) (hf : flag ≠ base)
    (as bs : List (Fin (r + 4))) : (ltAux flag as bs).Preserves base := by
  induction as generalizing bs with
  | nil => trivial
  | cons _ _ ih =>
    cases bs with
    | nil => trivial
    | cons _ _ =>
      exact ⟨⟨by simp [Code.Preserves, Op.dest, hf],
        ⟨by simp [Code.Preserves, Op.dest, hf], trivial⟩⟩, ih _⟩

private theorem preserves_base_divDigitStep (win v' prodLo : List (Fin (r + 4)))
    (prodHi wMid wHi vHi qDst qHat flag oneR : Fin (r + 4))
    (hd : ∀ i ∈ qDst :: qHat :: flag :: prodHi :: (win ++ prodLo), IsDigit i) :
    (divDigitStepCode win v' prodLo prodHi wMid wHi vHi qDst qHat flag oneR).Preserves base := by
  have hne (i : Fin (r + 4)) (hi : i ∈ qDst :: qHat :: flag :: prodHi :: (win ++ prodLo)) :
      i ≠ base := (digit_ne (hd i hi)).2.2.1
  have hpd : base ∉ prodLo := fun h => hne base (by simp [h]) rfl
  have hwd : base ∉ win := fun h => hne base (by simp [h]) rfl
  have hq : qHat ≠ base := hne qHat (by simp)
  have hf : flag ≠ base := hne flag (by simp)
  have hms : (mulScalarCode qHat v' prodLo prodHi).Preserves base :=
    ⟨preserves_base_clearCode _ hpd, by simp [Code.Preserves, Op.dest],
      preserves_base_mulAddRow _ _ _ hpd, by simp [Code.Preserves, Op.dest, hne prodHi (by simp)]⟩
  have hadj : (divAdjustCode win v' prodLo prodHi qHat flag oneR).Preserves base :=
    ⟨⟨by simp [Code.Preserves, Op.dest, hf], preserves_base_ltAux flag hf _ _⟩,
      ⟨by simp [Code.Preserves, Op.dest, Op.exactBin, hq], hms⟩, trivial⟩
  exact ⟨by simp [Code.Preserves, Op.dest, Op.exactBin, hq], hms, hadj, hadj,
    by simp [Code.Preserves, Op.dest], by simp [Code.Preserves, Op.dest],
    preserves_base_subDigits _ _ _ hwd, by simp [Code.Preserves, Op.dest, hne qDst (by simp)]⟩

private theorem top_limb_zero_of_lt {β k : ℕ} {ds : List (Fin (r + 4))} {x : Data (r + 4)}
    (hβ : 0 < β) (hlen : ds.length = k + 1) (hb : Bounded β x ds) (hlt : value β x ds < β ^ k) :
    x.regs (ds[k]'(by omega)) = 0 := by
  by_contra hne
  have hsp := value_split_top1 (by omega : 1 ≤ k + 1) hβ hlen hb
  have hge : β ^ k ≤ value β x ds := by
    simpa using (Nat.le_mul_of_pos_left (β ^ k) (Nat.pos_of_ne_zero hne)).trans hsp.1
  omega

private theorem exec_divDigitStep {w k : ℕ} (hw : 2 ≤ w) (hk : 2 ≤ k) (L : DivStepLayout r k)
    (qDst : Fin (r + 4)) (_hqd_d : IsDigit qDst)
    (hqd_not : qDst ∉ L.win ++ L.v' ++ (L.prodLo ++ [L.prodHi]) ++ [L.qHat, L.flag, L.oneR])
    (x : Data (r + 4)) (hbase : x.regs base = radix w) (hone : x.regs L.oneR = 1)
    (hwin : Bounded (radix w) x L.win) (hv : Bounded (radix w) x L.v')
    (hv_norm : radix w ≤ 2 * x.regs (L.v'[k - 1]'(by rw [L.hv_len]; omega)))
    (hU_lt : value (radix w) x L.win < radix w * value (radix w) x L.v') :
    let wHi := L.win[k]'(by rw [L.hwin_len]; omega)
    let wMid := L.win[k - 1]'(by rw [L.hwin_len]; omega)
    let vHi := L.v'[k - 1]'(by rw [L.hv_len]; omega)
    ∃ y, ExecWithin w
        (divDigitStepCode L.win L.v' L.prodLo L.prodHi wMid wHi vHi qDst L.qHat L.flag L.oneR)
        x y (32 * k + 35) ∧
      Bounded (radix w) y L.win ∧ y.regs qDst < radix w ∧
      y.regs qDst = value (radix w) x L.win / value (radix w) x L.v' ∧
      value (radix w) y (L.win.take k) = value (radix w) x L.win % value (radix w) x L.v' ∧
      y.mem = x.mem ∧
      ∀ i, IsDigit i → i ∉ qDst :: L.qHat :: L.flag :: (L.win ++ (L.prodLo ++ [L.prodHi])) →
        y.regs i = x.regs i := by
  intro wHi wMid vHi
  set U := value (radix w) x L.win
  set V := value (radix w) x L.v'
  set prod := L.prodLo ++ [L.prodHi]
  have hβ : 2 ≤ radix w := one_lt_radix hw
  obtain ⟨hw_nd, hp_nd, hdis_pv, hdis_wp, hq_p, hq_w, hq_v, _, _, _, _, _⟩ := L.written_disj
  have hU2 := value_split_top2 hk (by omega) L.hwin_len hwin
  have hV1 := value_split_top1 (by omega) (by omega) L.hv_len hv
  obtain ⟨hq_lt, hq_le, hq_up⟩ := trial_quot_bounds hβ hv_norm hU_lt hU2.1 hU2.2 hV1.1 hV1.2
  have hV_pos : 0 < V := lt_of_lt_of_le (Nat.mul_pos (by omega) (Nat.pow_pos (by omega))) hV1.1
  have hdig := L.hall_digit
  have hw_d : ∀ i ∈ L.win, IsDigit i := fun i hi => hdig i (by simp [hi])
  have hv_d : ∀ i ∈ L.v', IsDigit i := fun i hi => hdig i (by simp [hi])
  have hp_d : ∀ i ∈ prod, IsDigit i := fun i hi =>
    hdig i (List.mem_append_left _ (List.mem_append_right _ hi))
  have hq_d : IsDigit L.qHat := hdig L.qHat (by simp)
  obtain ⟨s₁, hs₁, hs₁q, hf₁⟩ := exec_trialQuot hw hk L x hbase hone hwin hv_norm
  have hq0_lt : s₁.regs L.qHat < radix w := by
    rw [hs₁q]
    exact (min_le_left _ _).trans_lt (by omega)
  have hs₁_v : ∀ i ∈ L.v', s₁.regs i = x.regs i := fun i hi =>
    hf₁.digit_regs (hv_d i hi) (fun hm => hq_v (List.mem_singleton.mp hm ▸ hi))
  obtain ⟨s₂, hs₂, hs₂p, hs₂peq, hf₂⟩ := exec_mulScalarCode (w := w) L.qHat L.v' L.prodLo L.prodHi
    (L.hv_len.trans L.hp_len.symm) hq_d hv_d hp_d hp_nd hq_p hdis_pv s₁
    ((hf₁.base_regs (by simp [hq_d])).trans hbase) hq0_lt (fun i hi => hs₁_v i hi ▸ hv i hi)
  have hf₁₂ : Frame x s₂ (L.qHat :: L.flag :: prod) :=
    frame_trans (frame_mono hf₁ (fun i hi => by simp only [List.mem_singleton] at hi; simp [hi]))
      (frame_mono hf₂ (fun i hi => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hi)))
  obtain ⟨sb2, so2, sw2, sv2, su2, svv2⟩ := L.frame_keep hf₁₂ hbase hone hwin hv
  have hs₂q : s₂.regs L.qHat = s₁.regs L.qHat := hf₂.digit_regs hq_d hq_p
  rw [value_congr hs₁_v, ← hs₂q, ← svv2] at hs₂peq
  obtain ⟨s₃, hs₃, hs₃q, hs₃qlt, hs₃p, hs₃peq, hf₃⟩ := exec_divAdjust hw L s₂ sb2 so2 sw2 sv2 hs₂p
    (hs₂q ▸ hq0_lt) hs₂peq
  have hf₁₃ := frame_trans hf₁₂ hf₃
  obtain ⟨sb3, so3, sw3, sv3, su3, svv3⟩ := L.frame_keep hf₁₃ hbase hone hwin hv
  have hs₃peq' : value (radix w) s₃ (L.prodLo ++ [L.prodHi]) =
      s₃.regs L.qHat * value (radix w) s₃ L.v' := by
    rw [svv3, ← svv2, hs₃q]
    exact hs₃peq
  obtain ⟨s₄, hs₄, hs₄q, _, hs₄p, hs₄peq, hf₄⟩ := exec_divAdjust hw L s₃ sb3 so3 sw3 sv3 hs₃p
    hs₃qlt hs₃peq'
  have hf₁₄ := frame_trans hf₁₃ hf₄
  obtain ⟨sb4, so4, sw4, _, su4, _⟩ := L.frame_keep hf₁₄ hbase hone hwin hv
  have hs₄_exact : s₄.regs L.qHat = U / V := by
    rw [hs₄q, hs₃q, hs₂q, hs₁q, su3, svv3, su2, svv2]
    exact two_adjust_eq_div hV_pos hq_le hq_up
  have hs₄peq' : value (radix w) s₄ prod = U / V * V := by
    change value (radix w) s₄ prod = _ at hs₄peq
    rw [hs₄peq, ← hs₄q, svv3, hs₄_exact]
  let s₅ := (s₄.set zero (s₄.regs L.oneR)).set carry 0
  have hs₅_d {i : Fin (r + 4)} (hi : IsDigit i) : s₅.regs i = s₄.regs i :=
    (Function.update_of_ne (digit_ne hi).2.1 _ _).trans
      (Function.update_of_ne (digit_ne hi).2.2.2 _ _)
  obtain ⟨s₆, hs₆, hs₆w, hs₆c, hs₆eq, hf₆⟩ := exec_subDigits hw L.win prod L.win rfl
    (by simp [prod, L.hp_len, L.hwin_len]) hw_d hp_d hw_d hw_nd hdis_wp (Or.inl rfl) s₅
    (by rw [Data.set_regs, Function.update_of_ne base_ne_carry, Data.set_regs,
      Function.update_of_ne base_ne_zero, sb4])
    (by rw [Data.set_regs, Function.update_of_ne zero_ne_carry, Data.set_regs,
      Function.update_self, so4])
    (fun i hi => hs₅_d (hw_d i hi) ▸ sw4 i hi)
    (fun i hi => hs₅_d (hp_d i hi) ▸ hs₄p i hi) (by simp [s₅])
  have hs₅_w : value (radix w) s₅ L.win = U := by
    dsimp only [U]
    rw [← su4]
    exact value_congr fun i hi => hs₅_d (hw_d i hi)
  have hs₅_p : value (radix w) s₅ prod = U / V * V := by
    rw [← hs₄peq']
    exact value_congr fun i hi => hs₅_d (hp_d i hi)
  have hs₅_c : s₅.regs carry = 0 := rfl
  rw [hs₅_c, add_zero, hs₅_w, hs₅_p] at hs₆eq
  have hrem_eq : value (radix w) s₆ L.win = U % V := by
    have hb0 : s₆.regs carry = 0 :=
      (borrow_eq_zero_iff (value_lt_pow (by omega) hs₆w) hs₆c hs₆eq).mpr (Nat.div_mul_le_self U V)
    rw [hb0, zero_mul, add_zero] at hs₆eq
    have hmd := Nat.mod_add_div U V
    linarith
  have hV_lt : V < radix w ^ k := by
    simpa [L.hv_len] using value_lt_pow (by omega) hv
  have htop_zero : s₆.regs wHi = 0 :=
    top_limb_zero_of_lt (by omega) L.hwin_len hs₆w (hrem_eq ▸ (Nat.mod_lt U hV_pos).trans hV_lt)
  let y := s₆.set qDst (s₆.regs L.qHat)
  have hqd_w : qDst ∉ L.win := fun h => hqd_not (by simp [h])
  have hyq : y.regs qDst = U / V := by
    simp only [y, Data.set_regs, Function.update_self]
    rw [hf₆.digit_regs hq_d hq_w, hs₅_d hq_d, hs₄_exact]
  have hyw : ∀ i ∈ L.win, y.regs i = s₆.regs i := fun i hi => by
    simp [y, show i ≠ qDst from fun h => hqd_w (h ▸ hi)]
  refine ⟨y, ?_, fun i hi => hyw i hi ▸ hs₆w i hi, hyq ▸ hq_lt, hyq, ?_, hf₆.1.trans hf₁₄.1,
    fun i hid hni => ?_⟩
  · refine ExecWithin.mono
      (hs₁.seq (hs₂.seq (hs₃.seq (hs₄.seq (ExecWithin.copy.seq
        ((ExecWithin.const (fits_zero w)).seq (hs₆.seq ExecWithin.copy))))))) ?_
    rw [L.hp_len, L.hwin_len]
    omega
  · rw [value_congr fun i hi => hyw i (List.mem_of_mem_take hi),
      value_take_eq_of_getLast_zero L.hwin_len htop_zero, hrem_eq]
  · simp only [List.mem_cons, List.mem_append, not_or] at hni
    obtain ⟨hn1, hn2, hn3, hn4, hn5⟩ := hni
    simp only [y, Data.set_regs, Function.update_of_ne hn1]
    rw [hf₆.digit_regs hid hn4]
    simp only [s₅, Data.set_regs, Function.update_of_ne (digit_ne hid).2.1,
      Function.update_of_ne (digit_ne hid).2.2.2]
    exact hf₁₄.digit_regs hid (by simp [hn2, hn3, hn5])

private def divLoopCode (v' prodLo : List (Fin (r + 4)))
    (prodHi vHi qHat flag oneR : Fin (r + 4)) (k : ℕ) :
    Nat → List (Fin (r + 4)) → List (Fin (r + 4)) → Code .exact (r + 4)
  | 0, _, _ => .skip
  | j + 1, uCur, qCur =>
    let win := uCur.drop j
    if h : k < win.length ∧ j < qCur.length then
      .seq (divDigitStepCode win v' prodLo prodHi win[k - 1] win[k] vHi qCur[j] qHat flag oneR)
        (divLoopCode v' prodLo prodHi vHi qHat flag oneR k j (uCur.take (j + k)) (qCur.take j))
    else
      .skip

private theorem isRegOnly_divLoopCode (v' prodLo : List (Fin (r + 4)))
    (prodHi vHi qHat flag oneR : Fin (r + 4)) (k count : ℕ)
    (uCur qCur : List (Fin (r + 4))) :
    IsRegOnlyCode (divLoopCode v' prodLo prodHi vHi qHat flag oneR k count uCur qCur) := by
  induction count generalizing uCur qCur with
  | zero => trivial
  | succ j ih =>
    dsimp only [divLoopCode]
    split_ifs
    · exact ⟨isRegOnly_divDigitStepCode _ _ _ _ _ _ _ _ _ _ _, ih _ _⟩
    · trivial

private theorem divLoop_step_arith {β j lo win V rem qNext : ℕ}
    (hrec : rem + qNext * V = lo + β ^ j * (win % V)) :
    rem + (qNext + β ^ j * (win / V)) * V = lo + β ^ j * win := by
  have h1 : rem + (qNext + β ^ j * (win / V)) * V =
      (rem + qNext * V) + β ^ j * (win / V * V) := by ring
  have h2 : β ^ j * (win % V) + β ^ j * (win / V * V) = β ^ j * win := by
    rw [← Nat.mul_add, Nat.mul_comm _ V, Nat.mod_add_div]
  rw [h1, hrec]
  omega

private theorem divLoop_rest_disj {k j : ℕ} (L : DivStepLayout r k)
    {uCur qCur : List (Fin (r + 4))} (_hu_len : uCur.length = j + 1 + k)
    (hq_len : qCur.length = j + 1) (hwin : L.win = uCur.drop j)
    (hall_d : ∀ i ∈ uCur ++ qCur ++ L.v' ++ (L.prodLo ++ [L.prodHi]) ++ [L.qHat, L.flag, L.oneR],
      IsDigit i)
    (hnd_u : (uCur ++ qCur).Nodup ∧
      List.Disjoint (uCur ++ qCur) (L.v' ++ (L.prodLo ++ [L.prodHi]) ++ [L.qHat, L.flag, L.oneR]))
    (hqt_not : qCur[j]'(by omega) ∉
      L.win ++ L.v' ++ (L.prodLo ++ [L.prodHi]) ++ [L.qHat, L.flag, L.oneR]) :
    ∀ i, i ∈ uCur.take j ∨ i ∈ qCur.take j ∨ i ∈ L.v' ∨ i = L.oneR →
      IsDigit i ∧
        i ∉ qCur[j]'(by omega) :: L.qHat :: L.flag :: (L.win ++ (L.prodLo ++ [L.prodHi])) := by
  set qTop := qCur[j]'(by omega)
  set prod := L.prodLo ++ [L.prodHi]
  have hqt_mem : qTop ∈ qCur := List.getElem_mem _
  have hsub_u : List.Sublist L.win uCur := hwin ▸ List.drop_sublist j uCur
  have hq_split : qCur.take j ++ [qTop] = qCur := by
    have h := List.take_succ_eq_append_getElem (l := qCur) (i := j) (by omega)
    rw [← h, ← hq_len, List.take_length]
  intro i hi
  refine ⟨hall_d i ?_, ?_⟩
  · rcases hi with h | h | h | rfl
    · simp [List.mem_of_mem_take h]
    · simp [List.mem_of_mem_take h]
    · simp [h]
    · simp
  simp only [List.mem_cons, List.mem_append, not_or]
  have hsplit_u := List.nodup_append.mp
    ((List.take_append_drop j uCur).symm ▸ (List.nodup_append.mp hnd_u.1).1)
  have hsplit_q := List.nodup_append.mp (hq_split.symm ▸ (List.nodup_append.mp hnd_u.1).2.1)
  rcases hi with h | h | h | rfl
  · have hmu := List.mem_of_mem_take h
    exact ⟨fun he => (List.nodup_append.mp hnd_u.1).2.2 i hmu qTop hqt_mem he,
      fun he => hnd_u.2 (List.mem_append_left _ hmu) (by simp [he]),
      fun he => hnd_u.2 (List.mem_append_left _ hmu) (by simp [he]),
      fun hw => hsplit_u.2.2 i h i (hwin ▸ hw) rfl,
      fun hp => hnd_u.2 (List.mem_append_left _ hmu) (by simp [hp])⟩
  · have hmq := List.mem_of_mem_take h
    exact ⟨fun he => hsplit_q.2.2 i h qTop List.mem_cons_self he,
      fun he => hnd_u.2 (List.mem_append_right _ hmq) (by simp [he]),
      fun he => hnd_u.2 (List.mem_append_right _ hmq) (by simp [he]),
      fun hw => (List.nodup_append.mp hnd_u.1).2.2 i (hsub_u.subset hw) i hmq rfl,
      fun hp => hnd_u.2 (List.mem_append_right _ hmq) (by simp [hp])⟩
  · have hvf : L.flag ∉ L.v' := fun hf =>
      (List.nodup_append.mp L.hall_nodup).2.2 L.flag
        (List.mem_append_left _ (List.mem_append_right _ hf)) L.flag
        (List.mem_cons_of_mem _ List.mem_cons_self) rfl
    have hwv := List.nodup_append.mp
      (List.nodup_append.mp (List.nodup_append.mp L.hall_nodup).1).1
    exact ⟨fun he => hqt_not (by simp [he ▸ h]),
      fun he => L.written_disj.2.2.2.2.2.2.1 (by subst he; exact h),
      fun he => hvf (by subst he; exact h),
      fun hw => hwv.2.2 i hw i h rfl,
      fun hp => L.written_disj.2.2.1 hp h⟩
  · exact ⟨fun he => hqt_not (by simp [he]),
      L.written_disj.2.2.2.2.2.2.2.2.2.2.1.symm,
      L.written_disj.2.2.2.2.2.2.2.2.2.2.2.symm,
      fun hw => L.written_disj.2.2.2.2.2.2.2.2.1 (List.mem_append_left _ hw),
      fun hp => L.written_disj.2.2.2.2.2.2.2.2.1 (List.mem_append_right _ hp)⟩

private theorem exec_divLoop {w k count : ℕ} (hw : 2 ≤ w) (hk : 2 ≤ k)
    (v' prodLo : List (Fin (r + 4))) (prodHi qHat flag oneR : Fin (r + 4))
    (uCur qCur : List (Fin (r + 4)))
    (hu_len : uCur.length = count + k) (hq_len : qCur.length = count)
    (hv_len : v'.length = k) (hp_len : prodLo.length = k)
    (hall_d : ∀ i ∈ uCur ++ qCur ++ v' ++ (prodLo ++ [prodHi]) ++ [qHat, flag, oneR], IsDigit i)
    (hall_nd : (uCur ++ qCur ++ v' ++ (prodLo ++ [prodHi]) ++ [qHat, flag, oneR]).Nodup)
    (x : Data (r + 4)) (hbase : x.regs base = radix w) (hone : x.regs oneR = 1)
    (hu : Bounded (radix w) x uCur) (hv : Bounded (radix w) x v')
    (hv_norm : radix w ≤ 2 * x.regs (v'[k - 1]'(by omega)))
    (htop_lt : value (radix w) x (uCur.drop count) < value (radix w) x v') :
    let vHi := v'[k - 1]'(by omega)
    ∃ y, ExecWithin w (divLoopCode v' prodLo prodHi vHi qHat flag oneR k count uCur qCur)
        x y (count * (32 * k + 35)) ∧
      Bounded (radix w) y (uCur.take k) ∧ Bounded (radix w) y qCur ∧
      value (radix w) y (uCur.take k) < value (radix w) x v' ∧
      value (radix w) y (uCur.take k) + value (radix w) y qCur * value (radix w) x v' =
        value (radix w) x uCur ∧
      y.mem = x.mem ∧
      ∀ i, IsDigit i → i ∉ qHat :: flag :: (uCur ++ qCur ++ (prodLo ++ [prodHi])) →
        y.regs i = x.regs i := by
  intro vHi
  induction count generalizing uCur qCur x with
  | zero =>
    obtain rfl := List.eq_nil_of_length_eq_zero hq_len
    have hu0_take : uCur.take k = uCur := List.take_of_length_le (by omega)
    refine ⟨x, by simpa [divLoopCode] using execSkip (w := w) (x := x),
      bounded_mono hu (List.take_subset _ _), by simp [Bounded],
      by rw [hu0_take]; simpa [List.drop_zero] using htop_lt,
      by rw [hu0_take]; simp [value], rfl, fun _ _ _ => rfl⟩
  | succ j ih =>
    set win := uCur.drop j
    set prod := prodLo ++ [prodHi]
    have hwin_len : win.length = k + 1 := by simp [win, hu_len]; omega
    have hcond : k < win.length ∧ j < qCur.length := ⟨by omega, by omega⟩
    have hsub_u : List.Sublist win uCur := List.drop_sublist j uCur
    have hstep_sub : List.Sublist (win ++ v' ++ prod ++ [qHat, flag, oneR])
        (uCur ++ qCur ++ v' ++ prod ++ [qHat, flag, oneR]) := by
      refine List.Sublist.append_right
        (List.Sublist.append_right (List.Sublist.append_right ?_ _) _) _
      exact hsub_u.trans (List.sublist_append_left uCur qCur)
    let L : DivStepLayout r k :=
      ⟨win, v', prodLo, prodHi, qHat, flag, oneR, hwin_len, hv_len, hp_len,
        fun i hi => hall_d i (hstep_sub.subset hi), hall_nd.sublist hstep_sub⟩
    set qTop := qCur[j]
    have hqt_mem : qTop ∈ qCur := List.getElem_mem _
    have hnd_u : (uCur ++ qCur).Nodup ∧
        List.Disjoint (uCur ++ qCur) (v' ++ prod ++ [qHat, flag, oneR]) := by
      have ha1 := List.nodup_append.mp hall_nd
      have ha2 := List.nodup_append.mp ha1.1
      have ha3 := List.nodup_append.mp ha2.1
      refine ⟨ha3.1, fun i hi hj => ?_⟩
      simp only [List.mem_append] at hj
      rcases hj with (hj | hj) | hj
      · exact ha3.2.2 i hi i hj rfl
      · exact ha2.2.2 i (List.mem_append_left _ hi) i hj rfl
      · exact ha1.2.2 i (List.mem_append_left _ (List.mem_append_left _ hi)) i hj rfl
    have hqt_not : qTop ∉ win ++ v' ++ prod ++ [qHat, flag, oneR] := by
      simp only [List.mem_append, not_or]
      refine ⟨⟨⟨fun hw =>
          (List.nodup_append.mp hnd_u.1).2.2 qTop (hsub_u.subset hw) qTop hqt_mem rfl,
        fun hv => hnd_u.2 (List.mem_append_right _ hqt_mem)
          (List.mem_append_left _ (List.mem_append_left _ hv))⟩,
        fun hp => hnd_u.2 (List.mem_append_right _ hqt_mem)
          (List.mem_append_left _ (List.mem_append_right _ hp))⟩,
        fun hs => hnd_u.2 (List.mem_append_right _ hqt_mem) (List.mem_append_right _ hs)⟩
    have hwin_cons : win = uCur[j] :: uCur.drop (j + 1) := List.drop_eq_getElem_cons (by omega)
    have hU_lt : value (radix w) x win < radix w * value (radix w) x v' := by
      rw [hwin_cons, value_cons]
      have h0 : x.regs uCur[j] < radix w := hu _ (List.getElem_mem _)
      nlinarith
    have hq_split : qCur.take j ++ [qTop] = qCur := by
      have h := List.take_succ_eq_append_getElem (l := qCur) (i := j) (by omega)
      rw [← h, ← hq_len, List.take_length]
    have hbase_d : (divDigitStepCode win v' prodLo prodHi win[k - 1] win[k] vHi
        qTop qHat flag oneR).Preserves base :=
      preserves_base_divDigitStep _ _ _ _ _ _ _ _ _ _ _ fun i hm => by
        simp only [List.mem_cons, List.mem_append] at hm
        rcases hm with rfl | rfl | rfl | rfl | hm | hm
        · exact hall_d _ (by simp [hqt_mem])
        · exact hall_d _ (by simp)
        · exact hall_d _ (by simp)
        · exact hall_d _ (List.mem_append_left _ (List.mem_append_right _ (by simp [prod])))
        · exact hall_d _ (by simp [hsub_u.subset hm])
        · exact hall_d _ (List.mem_append_left _ (List.mem_append_right _ (by simp [prod, hm])))
    obtain ⟨z, hz, hzw, hzq_lt, hzq_eq, hzrem, hzm, hzf⟩ := exec_divDigitStep hw hk L qTop
      (hall_d qTop (by simp [hqt_mem])) hqt_not x hbase hone (bounded_mono hu hsub_u.subset) hv
      hv_norm hU_lt
    set uNext := uCur.take (j + k)
    set qNext := qCur.take j
    have hdis_rest := divLoop_rest_disj L hu_len hq_len rfl hall_d hnd_u hqt_not
    have hz_eq {i : Fin (r + 4)} (hi : i ∈ uCur.take j ∨ i ∈ qNext ∨ i ∈ v' ∨ i = oneR) :
        z.regs i = x.regs i :=
      hzf i (hdis_rest i hi).1 (hdis_rest i hi).2
    have hunext_eq : uNext = uCur.take j ++ win.take k := by
      have htlen : (uCur.take j).length = j := List.length_take_of_le (by omega)
      refine List.ext_getElem (by simp [uNext, win, hu_len]; omega) fun i hi1 hi2 => ?_
      by_cases hlt : i < j
      · rw [List.getElem_append_left (by omega)]
        simp [uNext]
      · rw [List.getElem_append_right (by omega)]
        simp [uNext, win, htlen, show j + (i - j) = i by omega]
    have hdrop_next : uNext.drop j = win.take k := by
      rw [hunext_eq, List.drop_append_of_le_length (by simp [hu_len]; omega)]
      simp
    have hsub_next : List.Sublist (uNext ++ qNext ++ v' ++ prod ++ [qHat, flag, oneR])
        (uCur ++ qCur ++ v' ++ prod ++ [qHat, flag, oneR]) :=
      List.Sublist.append_right (List.Sublist.append_right (List.Sublist.append_right
        ((List.take_sublist _ _).append (List.take_sublist _ _)) _) _) _
    have hV_pos : 0 < value (radix w) x v' :=
      lt_of_lt_of_le (Nat.mul_pos (by omega) (Nat.pow_pos (Nat.two_pow_pos _)))
        (value_split_top1 (by omega) (Nat.two_pow_pos _) hv_len hv).1
    have hzv_val : value (radix w) z v' = value (radix w) x v' :=
      value_congr fun i hi => hz_eq (Or.inr (Or.inr (Or.inl hi)))
    obtain ⟨y, hy, hyu, hyq, hyrem_lt, hyeq, hym, hyf⟩ := ih uNext qNext
      (List.length_take_of_le (by omega)) (List.length_take_of_le (by omega))
      (fun i hi => hall_d i (hsub_next.subset hi)) (hall_nd.sublist hsub_next) z
      ((hz.regs_eq hbase_d).trans hbase) ((hz_eq (Or.inr (Or.inr (Or.inr rfl)))).trans hone)
      (fun i hi => by
        rw [hunext_eq, List.mem_append] at hi
        rcases hi with hi | hi
        · exact (hz_eq (Or.inl hi)).symm ▸ hu i (List.mem_of_mem_take hi)
        · exact hzw i (List.mem_of_mem_take hi))
      (fun i hi => (hz_eq (Or.inr (Or.inr (Or.inl hi)))).symm ▸ hv i hi)
      (by rw [hz_eq (Or.inr (Or.inr (Or.inl (List.getElem_mem _))))]; exact hv_norm)
      (by rw [hdrop_next, hzrem, hzv_val]; exact Nat.mod_lt _ hV_pos)
    have ht_take : uNext.take k = uCur.take k := by simp [uNext, List.take_take]
    have hqt_fresh : qTop ∉ qHat :: flag :: (uNext ++ qNext ++ prod) := by
      have hsplit_q := List.nodup_append.mp (hq_split.symm ▸ (List.nodup_append.mp hnd_u.1).2.1)
      simp only [List.mem_cons, List.mem_append, not_or]
      exact ⟨fun h => hqt_not (by simp [h]), fun h => hqt_not (by simp [h]),
        ⟨⟨fun h =>
            (List.nodup_append.mp hnd_u.1).2.2 qTop (List.mem_of_mem_take h) qTop hqt_mem rfl,
          fun h => hsplit_q.2.2 qTop h qTop List.mem_cons_self rfl⟩,
          fun h => hqt_not (by simp [h])⟩⟩
    have hyqt : y.regs qTop = value (radix w) x win / value (radix w) x v' :=
      (hyf qTop (hall_d qTop (by simp [hqt_mem])) hqt_fresh).trans hzq_eq
    rw [ht_take] at hyu hyrem_lt hyeq
    rw [hzv_val] at hyrem_lt hyeq
    refine ⟨y, ?_, hyu, fun i hi => ?_, hyrem_lt, ?_, hym.trans hzm, fun i hid hni => ?_⟩
    · dsimp only [divLoopCode]
      split_ifs with hif
      · refine ExecWithin.mono (hz.seq hy) ?_
        exact Nat.le_of_eq (by ring)
      · exact absurd ⟨by simp [hu_len]; omega, by omega⟩ hif
    · rw [← hq_split, List.mem_append] at hi
      rcases hi with hi | hi
      · exact hyq i hi
      · rw [List.mem_singleton.mp hi, hyqt]
        exact hzq_eq ▸ hzq_lt
    · have hu_split_x : value (radix w) x uCur =
          value (radix w) x (uCur.take j) + radix w ^ j * value (radix w) x win := by
        conv_lhs => rw [← List.take_append_drop j uCur]
        rw [value_append, List.length_take_of_le (by omega)]
      have hu_next_z : value (radix w) z uNext =
          value (radix w) x (uCur.take j) +
            radix w ^ j * (value (radix w) x win % value (radix w) x v') := by
        rw [hunext_eq, value_append, List.length_take_of_le (by omega),
          value_congr fun i hi => hz_eq (Or.inl hi), hzrem]
      rw [← hq_split, value_append, value_singleton, List.length_take_of_le (by omega), hyqt,
        hu_split_x]
      exact divLoop_step_arith (hu_next_z ▸ hyeq)
    · simp only [List.mem_cons, List.mem_append, not_or] at hni
      obtain ⟨h1, h2, ⟨h3, h4⟩, h5⟩ := hni
      have hni1 : i ∉ qHat :: flag :: (uNext ++ qNext ++ prod) := by
        simp only [List.mem_cons, List.mem_append, not_or]
        exact ⟨h1, h2, ⟨fun h => h3 (List.mem_of_mem_take h),
          fun h => h4 (List.mem_of_mem_take h)⟩, h5⟩
      have hni2 : i ∉ qTop :: qHat :: flag :: (win ++ prod) := by
        simp only [List.mem_cons, List.mem_append, not_or]
        exact ⟨fun h => h4 (h ▸ hqt_mem), h1, h2, fun h => h3 (hsub_u.subset h), h5⟩
      exact (hyf i hid hni1).trans (hzf i hid hni2)

/-! ### Division register layout and dispatch -/

/-- Total physical registers used by `divModCode m n` (four `Workspace` scratch slots, operands,
outputs, and internal normalization buffers). -/
abbrev divModRegs (m n : ℕ) : ℕ := 3 * m + 4 * n + 10

/-- `m`-limb little-endian dividend register slice of `divModCode m n` (preserved). -/
abbrev divModDividend (m n : ℕ) : List (Fin (divModRegs m n)) :=
  Schoolbook.registers (r := 3 * m + 4 * n + 6) 0 m (by omega)

/-- `n`-limb little-endian divisor register slice of `divModCode m n` (preserved). -/
abbrev divModDivisor (m n : ℕ) : List (Fin (divModRegs m n)) :=
  Schoolbook.registers (r := 3 * m + 4 * n + 6) m n (by omega)

/-- `m`-limb little-endian quotient register slice of `divModCode m n`. -/
abbrev divModQuot (m n : ℕ) : List (Fin (divModRegs m n)) :=
  Schoolbook.registers (r := 3 * m + 4 * n + 6) (m + n) m (by omega)

/-- `n`-limb little-endian remainder register slice of `divModCode m n`. -/
abbrev divModRem (m n : ℕ) : List (Fin (divModRegs m n)) :=
  Schoolbook.registers (r := 3 * m + 4 * n + 6) (2 * m + n) n (by omega)

/-- Worst-case instruction bound of `divModCode m n`, independent of the physical word width. -/
abbrev divModSteps (m n : ℕ) : ℕ :=
  (m + 2) * (32 * n + 35) + 6 * m + 4 * n + 16

private abbrev dmUBuf (m n : ℕ) : List (Fin (divModRegs m n)) :=
  Schoolbook.registers (r := 3 * m + 4 * n + 6) (2 * m + 2 * n) (m + 1) (by omega)

private abbrev dmVBuf (m n : ℕ) : List (Fin (divModRegs m n)) :=
  Schoolbook.registers (r := 3 * m + 4 * n + 6) (3 * m + 2 * n + 1) n (by omega)

private abbrev dmProd (m n : ℕ) : List (Fin (divModRegs m n)) :=
  Schoolbook.registers (r := 3 * m + 4 * n + 6) (3 * m + 3 * n + 1) (n + 1) (by omega)

private abbrev dmS (m n : ℕ) : Fin (divModRegs m n) :=
  ⟨4 + 3 * m + 4 * n + 2, by dsimp only [divModRegs]; omega⟩
private abbrev dmQHat (m n : ℕ) : Fin (divModRegs m n) :=
  ⟨4 + 3 * m + 4 * n + 3, by dsimp only [divModRegs]; omega⟩
private abbrev dmFlag (m n : ℕ) : Fin (divModRegs m n) :=
  ⟨4 + 3 * m + 4 * n + 4, by dsimp only [divModRegs]; omega⟩
private abbrev dmOne (m n : ℕ) : Fin (divModRegs m n) :=
  ⟨4 + 3 * m + 4 * n + 5, by dsimp only [divModRegs]; omega⟩

private def divNormCode (m n k : ℕ) (hk : 2 ≤ k) (hkn : k ≤ n) (_hkm : k ≤ m) :
    Code .exact (divModRegs m n) :=
  let u := divModDividend m n
  let v := (divModDivisor m n).take k
  let q := divModQuot m n
  let rem := divModRem m n
  let uBuf := dmUBuf m n
  let v' := (dmVBuf m n).take k
  let prodLo := (dmProd m n).take k
  let prodHi := (dmProd m n)[k]'(by simp [dmProd, Schoolbook.registers]; omega)
  let vTop := (divModDivisor m n)[k - 1]'(by simp [divModDivisor, Schoolbook.registers]; omega)
  let vHi := v'[k - 1]'(by simp [v', dmVBuf, Schoolbook.registers]; omega)
  let uHi := uBuf[m]'(by simp [uBuf, Schoolbook.registers])
  let count := m - k + 1
  let scaleV := .seq
    (.seq (.op (.exactBin .add total vTop (dmOne m n))) (.op (.exactBin .div (dmS m n) base total)))
    (.seq (clearCode v') (.seq (.op (.const carry 0)) (mulAddRow (dmS m n) v v')))
  let scaleU := .seq (mulScalarCode (dmS m n) u (uBuf.take m) uHi) (clearCode (q.drop count))
  let loop := divLoopCode v' prodLo prodHi vHi (dmQHat m n) (dmFlag m n) (dmOne m n)
    k count uBuf (q.take count)
  let unnorm := .seq (.op (.copy zero (dmS m n)))
    (.seq (divScalarDigits (uBuf.take k) (rem.take k)) (clearCode (rem.drop k)))
  .seq scaleV (.seq scaleU (.seq loop unnorm))

private def divDispatchCode (m n : ℕ) : (k : ℕ) → k ≤ n → Code .exact (divModRegs m n)
  | 0, _ => .skip
  | 1, h1 =>
    let v0 := (divModDivisor m n)[0]'(by simp [divModDivisor, Schoolbook.registers]; omega)
    let r0 := (divModRem m n)[0]'(by simp [divModRem, Schoolbook.registers]; omega)
    .seq (.op (.copy zero v0))
      (.seq (divScalarDigits (divModDividend m n) (divModQuot m n))
        (.seq (clearCode (divModRem m n)) (.op (.copy r0 carry))))
  | k + 2, hkn =>
    let vTop := (divModDivisor m n)[k + 1]'(by simp [divModDivisor, Schoolbook.registers]; omega)
    let body :=
      if hkm : k + 2 ≤ m then
        divNormCode m n (k + 2) (by omega) hkn hkm
      else
        .seq (clearCode (divModQuot m n)) (copyPadCode (divModDividend m n) (divModRem m n))
    .seq (.op (.const zero 0))
      (.branch (.eq vTop zero) (divDispatchCode m n (k + 1) (by omega)) body)

private theorem isRegOnly_divDispatchCode (m n k : ℕ) (hk : k ≤ n) :
    IsRegOnlyCode (divDispatchCode m n k hk) := by
  induction k with
  | zero => trivial
  | succ k ih =>
    cases k with
    | zero => exact ⟨trivial, isRegOnly_divScalarDigits _ _, isRegOnly_clearCode _, trivial⟩
    | succ k =>
      refine ⟨trivial, ih (by omega), ?_⟩
      split_ifs
      · exact ⟨⟨⟨trivial, trivial⟩, isRegOnly_clearCode _, trivial, isRegOnly_mulAddRow _ _ _⟩,
          ⟨isRegOnly_mulScalarCode _ _ _ _, isRegOnly_clearCode _⟩,
          isRegOnly_divLoopCode _ _ _ _ _ _ _ _ _ _ _,
          ⟨trivial, isRegOnly_divScalarDigits _ _, isRegOnly_clearCode _⟩⟩
      · exact ⟨isRegOnly_clearCode _, isRegOnly_copyPadCode _ _⟩

private theorem dm_in_bounds {m n : ℕ} {i : Fin (divModRegs m n)}
    (hi : i ∈ divModDividend m n ++ divModDivisor m n) :
    4 ≤ i.val ∧ i.val < 4 + m + n := by
  rcases List.mem_append.mp hi with hi | hi
  · have := Schoolbook.registers_bounds hi
    omega
  · have := Schoolbook.registers_bounds hi
    omega

private theorem dm_keep_in {m n : ℕ} {a b : Data (divModRegs m n)}
    {ds : List (Fin (divModRegs m n))} (hf : Frame a b ds)
    (hbnd : ∀ d ∈ ds, 4 + m + n ≤ d.val)
    {i : Fin (divModRegs m n)} (hi : i ∈ divModDividend m n ++ divModDivisor m n) :
    b.regs i = a.regs i :=
  hf.digit_regs (dm_in_bounds hi).1 fun hm => by
    have := hbnd i hm
    have := dm_in_bounds hi
    omega

private theorem divNorm_loop_isDigit {m n k : ℕ} (hkn : k ≤ n) :
    let prodLo := (dmProd m n).take k
    let prodHi := (dmProd m n)[k]'(by simp [dmProd, Schoolbook.registers]; omega)
    ∀ i ∈ dmUBuf m n ++ (divModQuot m n).take (m - k + 1) ++ (dmVBuf m n).take k ++
        (prodLo ++ [prodHi]) ++ [dmQHat m n, dmFlag m n, dmOne m n], IsDigit i := by
  intro prodLo prodHi i hi
  have hps : prodLo ++ [prodHi] = (dmProd m n).take (k + 1) :=
    (List.take_succ_eq_append_getElem (l := dmProd m n) (i := k)
      (by simp [dmProd, Schoolbook.registers]; omega)).symm
  rw [hps] at hi
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with ((((hi | hi) | hi) | hi) | rfl | rfl | rfl)
  · exact slice_isDigit _ i hi
  · exact slice_isDigit _ i (List.mem_of_mem_take hi)
  · exact slice_isDigit _ i (List.mem_of_mem_take hi)
  · exact slice_isDigit _ i (List.mem_of_mem_take hi)
  all_goals
    dsimp [IsDigit, dmQHat, dmFlag, dmOne]
    omega

private theorem dm_fin_ne {m n : ℕ} {a b : Fin (divModRegs m n)} (h : a.val ≠ b.val) : a ≠ b :=
  fun he => h (congrArg Fin.val he)

private theorem divNorm_loop_nodup {m n k : ℕ} (hkn : k ≤ n) :
    let prodLo := (dmProd m n).take k
    let prodHi := (dmProd m n)[k]'(by simp [dmProd, Schoolbook.registers]; omega)
    (dmUBuf m n ++ (divModQuot m n).take (m - k + 1) ++ (dmVBuf m n).take k ++
      (prodLo ++ [prodHi]) ++ [dmQHat m n, dmFlag m n, dmOne m n]).Nodup := by
  intro prodLo prodHi
  have hps : prodLo ++ [prodHi] = (dmProd m n).take (k + 1) :=
    (List.take_succ_eq_append_getElem (l := dmProd m n) (i := k)
      (by simp [dmProd, Schoolbook.registers]; omega)).symm
  rw [hps]
  have hnd_u : (dmUBuf m n).Nodup := Schoolbook.nodup_registers _ _ _
  have hnd_q : ((divModQuot m n).take (m - k + 1)).Nodup :=
    (Schoolbook.nodup_registers _ _ _).sublist (List.take_sublist _ _)
  have hnd_v : ((dmVBuf m n).take k).Nodup :=
    (Schoolbook.nodup_registers _ _ _).sublist (List.take_sublist _ _)
  have hnd_p : ((dmProd m n).take (k + 1)).Nodup :=
    (Schoolbook.nodup_registers _ _ _).sublist (List.take_sublist _ _)
  have hnd_uq : (dmUBuf m n ++ (divModQuot m n).take (m - k + 1)).Nodup :=
    List.nodup_append.mpr ⟨hnd_u, hnd_q, fun a ha b hb => dm_fin_ne <| by
      have := Schoolbook.registers_bounds ha
      have := Schoolbook.registers_bounds (List.mem_of_mem_take hb)
      omega⟩
  have hnd_uqv : (dmUBuf m n ++ (divModQuot m n).take (m - k + 1) ++ (dmVBuf m n).take k).Nodup :=
    List.nodup_append.mpr ⟨hnd_uq, hnd_v, fun a ha b hb => dm_fin_ne <| by
      have := Schoolbook.registers_bounds (List.mem_of_mem_take hb)
      rcases List.mem_append.mp ha with ha | ha
      · have := Schoolbook.registers_bounds ha
        omega
      · have := Schoolbook.registers_bounds (List.mem_of_mem_take ha)
        omega⟩
  have hnd_uqvp : (dmUBuf m n ++ (divModQuot m n).take (m - k + 1) ++ (dmVBuf m n).take k ++
      (dmProd m n).take (k + 1)).Nodup :=
    List.nodup_append.mpr ⟨hnd_uqv, hnd_p, fun a ha b hb => dm_fin_ne <| by
      have := Schoolbook.registers_bounds (List.mem_of_mem_take hb)
      rcases List.mem_append.mp ha with ha | ha
      · rcases List.mem_append.mp ha with ha | ha
        · have := Schoolbook.registers_bounds ha
          omega
        · have := Schoolbook.registers_bounds (List.mem_of_mem_take ha)
          omega
      · have := Schoolbook.registers_bounds (List.mem_of_mem_take ha)
        omega⟩
  have hnd_ctrl : ([dmQHat m n, dmFlag m n, dmOne m n] : List (Fin (divModRegs m n))).Nodup :=
    List.nodup_cons.mpr ⟨by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨dm_fin_ne (by dsimp [dmQHat, dmFlag]; omega),
          dm_fin_ne (by dsimp [dmQHat, dmOne]; omega)⟩,
      List.nodup_cons.mpr ⟨by
        simp only [List.mem_singleton]
        exact dm_fin_ne (by dsimp [dmFlag, dmOne]; omega), List.nodup_singleton _⟩⟩
  refine List.nodup_append.mpr ⟨hnd_uqvp, hnd_ctrl, fun a ha b hb => dm_fin_ne <| ?_⟩
  have hb' : 4 + 3 * m + 4 * n + 3 ≤ b.val := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl <;> (dsimp [dmQHat, dmFlag, dmOne]; omega)
  simp only [List.mem_append] at ha
  rcases ha with ((ha | ha) | ha) | ha
  · have := Schoolbook.registers_bounds ha
    omega
  · have := Schoolbook.registers_bounds (List.mem_of_mem_take ha)
    omega
  · have := Schoolbook.registers_bounds (List.mem_of_mem_take ha)
    omega
  · have := Schoolbook.registers_bounds (List.mem_of_mem_take ha)
    omega

private theorem preserves_base_divLoop {k : ℕ} (v' prodLo : List (Fin (r + 4)))
    (prodHi vHi qR fR oR : Fin (r + 4)) (hfixed : ∀ i ∈ qR :: fR :: prodHi :: prodLo, IsDigit i) :
    ∀ cnt uc qc, (∀ i ∈ uc ++ qc, IsDigit i) →
      (divLoopCode v' prodLo prodHi vHi qR fR oR k cnt uc qc).Preserves base
  | 0, _, _, _ => trivial
  | j + 1, uc, qc, huc => by
    dsimp only [divLoopCode]
    split_ifs
    · refine ⟨preserves_base_divDigitStep _ _ _ _ _ _ _ _ _ _ _ fun i hm => ?_,
        preserves_base_divLoop v' prodLo prodHi vHi qR fR oR hfixed j _ _ fun i hi => huc i ?_⟩
      · simp only [List.mem_cons, List.mem_append] at hm
        rcases hm with rfl | rfl | rfl | rfl | hm | hm
        · exact huc _ (List.mem_append_right _ (List.getElem_mem _))
        · exact hfixed i (by simp)
        · exact hfixed i (by simp)
        · exact hfixed i (by simp)
        · exact huc _ (List.mem_append_left _ (List.mem_of_mem_drop hm))
        · exact hfixed i (by simp [hm])
      · rcases List.mem_append.mp hi with hi | hi
        exacts [List.mem_append_left _ (List.mem_of_mem_take hi),
          List.mem_append_right _ (List.mem_of_mem_take hi)]
    · trivial

private theorem exec_divNormScaleV {w m n k : ℕ} (hw : 2 ≤ w) (hk : 2 ≤ k) (hkn : k ≤ n)
    (x : Data (divModRegs m n)) (hbase : x.regs base = radix w) (hone : x.regs (dmOne m n) = 1)
    (hv : Bounded (radix w) x (divModDivisor m n))
    (hv_eq : value (radix w) x ((divModDivisor m n).take k) =
      value (radix w) x (divModDivisor m n))
    (htop_ne : x.regs ((divModDivisor m n)[k - 1]'(by
      simp [divModDivisor, Schoolbook.registers]; omega)) ≠ 0) :
    let v := (divModDivisor m n).take k
    let v' := (dmVBuf m n).take k
    let vTop := (divModDivisor m n)[k - 1]'(by simp [divModDivisor, Schoolbook.registers]; omega)
    let s := radix w / (x.regs vTop + 1)
    ∃ s₃, ExecWithin w
        (.seq (.seq (.op (.exactBin .add total vTop (dmOne m n)))
            (.op (.exactBin .div (dmS m n) base total)))
          (.seq (clearCode v') (.seq (.op (.const carry 0)) (mulAddRow (dmS m n) v v'))))
        x s₃ (6 * k + 3) ∧
      Bounded (radix w) s₃ v' ∧
      value (radix w) s₃ v' = s * value (radix w) x (divModDivisor m n) ∧
      radix w ≤ 2 * s₃.regs (v'[k - 1]'(by simp [v', dmVBuf, Schoolbook.registers]; omega)) ∧
      s₃.regs (dmS m n) = s ∧ s₃.regs base = radix w ∧
      Frame x s₃ (dmS m n :: v') := by
  intro v v' vTop s
  have hβ : 2 ≤ radix w := one_lt_radix hw
  have hvt_lt : x.regs vTop < radix w := hv vTop (List.getElem_mem _)
  obtain ⟨hs_pos, hs_lt, hs_mul_le, hs_norm⟩ :=
    norm_scale_bounds hw (Nat.pos_of_ne_zero htop_ne) hvt_lt
  have hvt1_fit : Fits w (x.regs vTop + 1) := (radix_fits hw).of_le (by omega)
  have hs_fit : Fits w s := hs_lt.trans (radix_fits hw)
  have hvtop_t : vTop ≠ total := (digit_ne (slice_isDigit _ vTop (List.getElem_mem _))).1
  have ho_t : dmOne m n ≠ total := (digit_ne (by dsimp [IsDigit, dmOne]; omega)).1
  have hs_dig : IsDigit (dmS m n) := by
    dsimp [IsDigit, dmS]
    omega
  let s₁ := (x.set total (x.regs vTop + 1)).set (dmS m n) s
  have hs₁ : ExecWithin (B := .exact) w
      (.seq (.op (.exactBin .add total vTop (dmOne m n)))
        (.op (.exactBin .div (dmS m n) base total))) x s₁ 2 := by
    wram_exec [hbase, hone, hvt1_fit, hs_fit, show x.regs vTop + 1 ≠ 0 by omega, hvtop_t, ho_t]
  have hf₁ : Frame x s₁ [dmS m n] := frame_trans (frame_set_total x _ _) (frame_set_mem _ _)
  have hv'_d : ∀ i ∈ v', IsDigit i := fun i hi => slice_isDigit _ i (List.mem_of_mem_take hi)
  have hv'_nd : v'.Nodup := (Schoolbook.nodup_registers _ _ _).sublist (List.take_sublist _ _)
  have hs_not_v' : dmS m n ∉ v' := fun hm => by
    have := Schoolbook.registers_bounds (List.mem_of_mem_take hm)
    dsimp [dmS] at this
    omega
  obtain ⟨s₂, hs₂, hs₂0, hm₂, hf₂r⟩ := exec_clearCode (w := w) v' hv'_nd s₁
  have hf₁₂ : Frame x s₂ (dmS m n :: v') :=
    frame_trans (frame_mono hf₁ (by simp))
      (frame_mono ⟨hm₂, fun i hi _ _ => hf₂r i hi⟩ (by simp))
  have hs₂c_d {i : Fin (divModRegs m n)} (hi : IsDigit i) :
      (s₂.set carry 0).regs i = s₂.regs i :=
    Function.update_of_ne (digit_ne hi).2.1 0 s₂.regs
  have hs₂s : s₂.regs (dmS m n) = s := by
    rw [hf₂r _ hs_not_v']
    simp only [s₁, Data.set_regs, Function.update_self]
  have hs₂b : s₂.regs base = radix w :=
    (hf₁₂.base_regs fun i hi =>
      (List.mem_cons.mp hi).elim (fun h => h ▸ hs_dig) (hv'_d i)).trans hbase
  have hs₂_v : ∀ i ∈ v, s₂.regs i = x.regs i := fun i hi =>
    dm_keep_in hf₁₂ (fun d hd => (List.mem_cons.mp hd).elim
      (fun h => by rw [h]; dsimp [dmS]; omega)
      (fun h => by have := Schoolbook.registers_bounds (List.mem_of_mem_take h); omega))
      (List.mem_append_right _ (List.mem_of_mem_take hi))
  obtain ⟨s₃, hs₃, hs₃v', _, hs₃eq, hf₃⟩ := exec_mulAddRow (w := w) (dmS m n) v v'
    (by simp [v, v', divModDivisor, dmVBuf, Schoolbook.registers, hkn]) hs_dig
    (fun i hi => slice_isDigit _ i (List.mem_of_mem_take hi)) hv'_d hv'_nd hs_not_v'
    (fun i hi hj => slice_disjoint (Or.inr (by omega))
      (List.mem_of_mem_take hi) (List.mem_of_mem_take hj))
    (s₂.set carry 0) (by rw [Data.set_regs, Function.update_of_ne base_ne_carry, hs₂b])
    (by rw [hs₂c_d hs_dig, hs₂s]; exact hs_lt)
    (fun i hi => by
      rw [hs₂c_d (slice_isDigit _ i (List.mem_of_mem_take hi)), hs₂_v i hi]
      exact hv i (List.mem_of_mem_take hi))
    (fun i hi => by rw [hs₂c_d (hv'_d i hi), hs₂0 i hi]; exact Nat.two_pow_pos _)
    (Nat.two_pow_pos _)
  have hv_len : v.length = k := by simp [v, divModDivisor, Schoolbook.registers, hkn]
  have hv'_len : v'.length = k := by simp [v', dmVBuf, Schoolbook.registers, hkn]
  rw [value_congr fun i hi =>
      (hs₂c_d (slice_isDigit _ i (List.mem_of_mem_take hi))).trans (hs₂_v i hi),
    hv_eq, value_eq_zero_of_forall fun i hi => (hs₂c_d (hv'_d i hi)).trans (hs₂0 i hi),
    hs₂c_d hs_dig, hs₂s, show (s₂.set carry 0).regs carry = 0 from rfl, add_zero, add_zero,
    hv'_len] at hs₃eq
  have hv_sp := value_split_top1 (by omega) (by omega) hv_len
    (bounded_mono hv (List.take_subset _ _))
  simp only [v, List.getElem_take, hv_eq] at hv_sp
  have hpow : radix w * radix w ^ (k - 1) = radix w ^ k := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hsv_lt : s * value (radix w) x (divModDivisor m n) < radix w ^ k :=
    lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hv_sp.2 hs_pos)
      (by rw [← Nat.mul_assoc, ← hpow]; exact Nat.mul_le_mul_right _ hs_mul_le)
  have hs₃v'_val : value (radix w) s₃ v' = s * value (radix w) x (divModDivisor m n) := by
    have hc0 : s₃.regs carry = 0 := by
      by_contra hne
      have := Nat.le_mul_of_pos_right (radix w ^ k) (Nat.pos_of_ne_zero hne)
      omega
    rw [hc0, mul_zero, add_zero] at hs₃eq
    exact hs₃eq
  have hk_v' : k - 1 < v'.length := by omega
  have hv'sp := value_split_top1 (by omega) (by omega) hv'_len hs₃v'
  rw [hs₃v'_val] at hv'sp
  have htop_lt' : s * x.regs vTop < s₃.regs (v'[k - 1]'hk_v') + 1 :=
    Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt
      (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left s hv_sp.1) hv'sp.2)
  refine ⟨s₃, (hs₁.seq (hs₂.seq ((ExecWithin.const (fits_zero w)).seq hs₃))).mono
      (by rw [hv'_len]; omega),
    hs₃v', hs₃v'_val, Nat.le_trans hs_norm (Nat.mul_le_mul_left 2 (Nat.le_of_lt_succ htop_lt')),
    (hf₃.digit_regs hs_dig hs_not_v').trans (by rw [hs₂c_d hs_dig, hs₂s]),
    (hf₃.base_regs hv'_d).trans (by rw [Data.set_regs, Function.update_of_ne base_ne_carry, hs₂b]),
    frame_trans hf₁₂ (frame_mono (frame_trans (frame_set_carry s₂ 0 v') hf₃) (by simp))⟩

private theorem exec_divNormScaleU {w m n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) (hkm : k ≤ m)
    (s : ℕ) (hs_lt : s < radix w) (s₃ : Data (divModRegs m n))
    (hbase : s₃.regs base = radix w) (hs : s₃.regs (dmS m n) = s)
    (hu : Bounded (radix w) s₃ (divModDividend m n)) :
    let uBuf := dmUBuf m n
    let uHi := uBuf[m]'(by simp [uBuf, Schoolbook.registers])
    let q := divModQuot m n
    let count := m - k + 1
    ∃ s₅, ExecWithin w
        (.seq (mulScalarCode (dmS m n) (divModDividend m n) (uBuf.take m) uHi)
          (clearCode (q.drop count))) s₃ s₅ (6 * m + k + 1) ∧
      Bounded (radix w) s₅ uBuf ∧
      value (radix w) s₅ uBuf = s * value (radix w) s₃ (divModDividend m n) ∧
      (∀ i ∈ q.drop count, s₅.regs i = 0) ∧
      s₅.regs base = radix w ∧
      Frame s₃ s₅ (uBuf ++ q.drop count) := by
  intro uBuf uHi q count
  have hubuf_len : uBuf.length = m + 1 := by simp [uBuf, Schoolbook.registers]
  have hubuf_split : uBuf.take m ++ [uHi] = uBuf := by
    have h := List.take_succ_eq_append_getElem (l := uBuf) (i := m) (by omega)
    rw [← h, ← hubuf_len, List.take_length]
  obtain ⟨s₄, hs₄, hs₄u, hs₄u_val, hf₄⟩ := exec_mulScalarCode (w := w) (dmS m n)
    (divModDividend m n) (uBuf.take m) uHi
    (by simp [uBuf, divModDividend, Schoolbook.registers])
    (by dsimp [IsDigit, dmS]; omega) (slice_isDigit _)
    (fun i hi => by rw [hubuf_split] at hi; exact slice_isDigit _ i hi)
    (by rw [hubuf_split]; exact Schoolbook.nodup_registers _ _ _)
    (fun hm => by
      rw [hubuf_split] at hm
      have := Schoolbook.registers_bounds hm
      dsimp [dmS] at this
      omega)
    (fun i hi hj => by
      rw [hubuf_split] at hi
      exact slice_disjoint (Or.inr (by omega)) hi hj)
    s₃ hbase (hs ▸ hs_lt) hu
  rw [hubuf_split] at hs₄u hs₄u_val hf₄
  rw [hs] at hs₄u_val
  obtain ⟨s₅, hs₅, hs₅q0, hm₅, hf₅r⟩ := exec_clearCode (w := w) (q.drop count)
    ((Schoolbook.nodup_registers _ _ _).sublist (List.drop_sublist _ _)) s₄
  have hf₄₅ : Frame s₃ s₅ (uBuf ++ q.drop count) :=
    frame_trans (frame_mono hf₄ (by simp))
      (frame_mono ⟨hm₅, fun i hi _ _ => hf₅r i hi⟩ (by simp))
  have hs₅_u : ∀ i ∈ uBuf, s₅.regs i = s₄.regs i := fun i hi =>
    hf₅r i fun hm => by
      have := Schoolbook.registers_bounds hi
      have := Schoolbook.registers_bounds (List.mem_of_mem_drop hm)
      omega
  refine ⟨s₅, (hs₄.seq hs₅).mono
      (by simp [uBuf, q, Schoolbook.registers, count]; omega),
    fun i hi => hs₅_u i hi ▸ hs₄u i hi, (value_congr hs₅_u).trans hs₄u_val, hs₅q0,
    (hf₄₅.base_regs fun i hi => (List.mem_append.mp hi).elim
      (slice_isDigit _ i) fun h => slice_isDigit _ i (List.mem_of_mem_drop h)).trans hbase,
    hf₄₅⟩

private theorem exec_divNormUnnorm {w m n k : ℕ} (hkn : k ≤ n) (hkm : k ≤ m)
    (s uVal vVal : ℕ) (hs_pos : 0 < s) (hs_lt : s < radix w)
    (s₆ : Data (divModRegs m n)) (hbase : s₆.regs base = radix w)
    (hs : s₆.regs (dmS m n) = s)
    (hu : Bounded (radix w) s₆ ((dmUBuf m n).take k))
    (hq_lo : Bounded (radix w) s₆ ((divModQuot m n).take (m - k + 1)))
    (hq_hi : ∀ i ∈ (divModQuot m n).drop (m - k + 1), s₆.regs i = 0)
    (hrem_lt : value (radix w) s₆ ((dmUBuf m n).take k) < s * vVal)
    (heq : value (radix w) s₆ ((dmUBuf m n).take k) +
      value (radix w) s₆ ((divModQuot m n).take (m - k + 1)) * (s * vVal) = s * uVal) :
    let rem := divModRem m n
    ∃ y, ExecWithin w
        (.seq (.op (.copy zero (dmS m n)))
          (.seq (divScalarDigits ((dmUBuf m n).take k) (rem.take k)) (clearCode (rem.drop k))))
        s₆ y (4 * n + 2) ∧
      Bounded (radix w) y (divModQuot m n) ∧ Bounded (radix w) y rem ∧
      value (radix w) y (divModQuot m n) = uVal / vVal ∧
      value (radix w) y rem = uVal % vVal ∧
      y.mem = s₆.mem ∧ ∀ i, IsDigit i → i ∉ rem → y.regs i = s₆.regs i := by
  intro rem
  set count := m - k + 1
  set q := divModQuot m n
  have hs₆z_d {i : Fin (divModRegs m n)} (hi : IsDigit i) :
      (s₆.set zero (s₆.regs (dmS m n))).regs i = s₆.regs i :=
    Function.update_of_ne (digit_ne hi).2.2.2 _ _
  obtain ⟨s₇, hs₇, hs₇r, hs₇c, hs₇eq, hf₇⟩ := exec_divScalarDigits (w := w) ((dmUBuf m n).take k)
    (rem.take k) (by simp [rem, dmUBuf, Schoolbook.registers, hkn])
    (fun i hi => slice_isDigit _ i (List.mem_of_mem_take hi))
    (fun i hi => slice_isDigit _ i (List.mem_of_mem_take hi))
    ((Schoolbook.nodup_registers _ _ _).sublist (List.take_sublist _ _))
    (fun i hi hj => slice_disjoint (Or.inl (by omega))
      (List.mem_of_mem_take hi) (List.mem_of_mem_take hj))
    (s₆.set zero (s₆.regs (dmS m n)))
    (by rw [Data.set_regs, Function.update_of_ne base_ne_zero, hbase])
    (by rw [Data.set_regs, Function.update_self, hs]; exact hs_pos)
    (by rw [Data.set_regs, Function.update_self, hs]; exact hs_lt.le)
    (fun i hi => by rw [hs₆z_d (slice_isDigit _ i (List.mem_of_mem_take hi))]; exact hu i hi)
  have hrem_split := List.take_append_drop k rem
  have hrem_nd := List.nodup_append.mp (show (rem.take k ++ rem.drop k).Nodup by
    rw [hrem_split]
    exact Schoolbook.nodup_registers (r := 3 * m + 4 * n + 6) (2 * m + n) n (by omega))
  obtain ⟨y, hy, hy0, hmy, hf₈⟩ := exec_clearCode (w := w) (rem.drop k) hrem_nd.2.1 s₇
  have hy_keep : ∀ i, IsDigit i → i ∉ rem → y.regs i = s₆.regs i := fun i hid hni => by
    rw [← hrem_split, List.mem_append, not_or] at hni
    exact (hf₈ i hni.2).trans ((hf₇.digit_regs hid hni.1).trans (hs₆z_d hid))
  have hy_q : ∀ i ∈ q, y.regs i = s₆.regs i := fun i hi =>
    hy_keep i (slice_isDigit _ i hi) fun h => slice_disjoint (Or.inl (by omega)) hi h
  have hy_rem_lo : ∀ i ∈ rem.take k, y.regs i = s₇.regs i := fun i hi =>
    hf₈ i fun hd => hrem_nd.2.2 i hi i hd rfl
  rw [value_congr fun i hi => hs₆z_d (slice_isDigit _ i (List.mem_of_mem_take hi))] at hs₇eq
  have hz_s : (s₆.set zero (s₆.regs (dmS m n))).regs zero = s := by
    rw [Data.set_regs, Function.update_self, hs]
  rw [hz_s] at hs₇c hs₇eq
  have hq_split := List.take_append_drop count q
  have hy_rem_val : value (radix w) y rem = value (radix w) s₇ (rem.take k) := by
    conv_lhs => rw [← hrem_split]
    rw [value_append, value_congr hy_rem_lo, value_eq_zero_of_forall hy0, mul_zero, add_zero]
  have hy_q_val : value (radix w) y q = value (radix w) s₆ (q.take count) := by
    conv_lhs => rw [← hq_split]
    rw [value_append, value_congr fun i hi => hy_q i (List.mem_of_mem_take hi),
      value_eq_zero_of_forall fun i hi => (hy_q i (List.mem_of_mem_drop hi)).trans (hq_hi i hi),
      mul_zero, add_zero]
  have hc_zero : s₇.regs carry = 0 := by
    have hqle : value (radix w) s₆ (q.take count) * vVal ≤ uVal :=
      Nat.le_of_mul_le_mul_left (by rw [← Nat.mul_left_comm]; omega) hs_pos
    have hdvd : s ∣ value (radix w) s₆ ((dmUBuf m n).take k) :=
      ⟨uVal - value (radix w) s₆ (q.take count) * vVal,
        by rw [Nat.mul_sub, Nat.mul_left_comm]; omega⟩
    have hmod := congrArg (· % s) hs₇eq
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hs₇c,
      Nat.dvd_iff_mod_eq_zero.mp hdvd] at hmod
    exact hmod
  have hrem_scaled : value (radix w) y rem * s = value (radix w) s₆ ((dmUBuf m n).take k) := by
    rw [hc_zero, add_zero] at hs₇eq
    rw [hy_rem_val]
    exact hs₇eq
  obtain ⟨hq_res, hrem_res⟩ := div_mod_unique_of_eq
    (u := uVal) (v := vVal) (q := value (radix w) y q) (rem := value (radix w) y rem)
    (Nat.lt_of_mul_lt_mul_right (by rw [hrem_scaled, Nat.mul_comm]; exact hrem_lt))
    (Nat.eq_of_mul_eq_mul_left hs_pos (by
      rw [Nat.mul_add, Nat.mul_comm s (value (radix w) y rem), hrem_scaled,
        Nat.mul_left_comm, hy_q_val]
      exact heq))
  refine ⟨y, (ExecWithin.copy.seq (hs₇.seq hy)).mono
      (by simp [rem, dmUBuf, Schoolbook.registers, hkn]; omega),
    fun i hi => by
      rw [hy_q i hi]
      rw [← hq_split, List.mem_append] at hi
      exact hi.elim (hq_lo i) fun h => by rw [hq_hi i h]; exact Nat.two_pow_pos _,
    fun i hi => by
      rw [← hrem_split, List.mem_append] at hi
      exact hi.elim (fun h => by rw [hy_rem_lo i h]; exact hs₇r i h)
        fun h => by rw [hy0 i h]; exact Nat.two_pow_pos _,
    hq_res, hrem_res, hmy.trans hf₇.1, hy_keep⟩

private theorem divNorm_top_lt {w m n k s : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) (hkm : k ≤ m)
    (hs_pos : 0 < s) (x s₅ : Data (divModRegs m n))
    (hu : Bounded (radix w) x (divModDividend m n))
    (hv : Bounded (radix w) x (divModDivisor m n))
    (hv_eq : value (radix w) x ((divModDivisor m n).take k) =
      value (radix w) x (divModDivisor m n))
    (htop_ne : x.regs ((divModDivisor m n)[k - 1]'(by
      simp [divModDivisor, Schoolbook.registers]; omega)) ≠ 0)
    (hu_val : value (radix w) s₅ (dmUBuf m n) = s * value (radix w) x (divModDividend m n)) :
    value (radix w) s₅ ((dmUBuf m n).drop (m - k + 1)) <
      s * value (radix w) x (divModDivisor m n) := by
  have hβp : 0 < radix w := Nat.two_pow_pos _
  set count := m - k + 1
  have hsp : value (radix w) s₅ (dmUBuf m n) =
      value (radix w) s₅ ((dmUBuf m n).take count) +
        radix w ^ count * value (radix w) s₅ ((dmUBuf m n).drop count) := by
    conv_lhs => rw [← List.take_append_drop count (dmUBuf m n)]
    rw [value_append, List.length_take_of_le (by simp [dmUBuf, Schoolbook.registers]; omega)]
  have hu_lt : value (radix w) x (divModDividend m n) < radix w ^ m := by
    have h := value_lt_pow hβp hu
    rwa [show (divModDividend m n).length = m by simp [divModDividend, Schoolbook.registers]] at h
  have hv_sp := value_split_top1 (by omega : 1 ≤ k) hβp
    (show ((divModDivisor m n).take k).length = k by
      simp [divModDivisor, Schoolbook.registers, hkn])
    (bounded_mono hv (List.take_subset _ _))
  have hv_lo : radix w ^ (k - 1) ≤ value (radix w) x (divModDivisor m n) := by
    rw [← hv_eq]
    have hpos : 1 ≤ x.regs ((divModDivisor m n)[k - 1]'(by
      simp [divModDivisor, Schoolbook.registers]; omega)) := Nat.pos_of_ne_zero htop_ne
    exact (Nat.le_mul_of_pos_left _ hpos).trans (by simpa using hv_sp.1)
  have hpow : radix w ^ count * radix w ^ (k - 1) = radix w ^ m := by
    rw [← pow_add, show count + (k - 1) = m by omega]
  exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt (Nat.le_add_left _ _) (by
    rw [← hsp, hu_val]
    calc s * value (radix w) x (divModDividend m n) < s * radix w ^ m :=
          Nat.mul_lt_mul_of_pos_left hu_lt hs_pos
      _ = radix w ^ count * (s * radix w ^ (k - 1)) := by rw [← hpow, Nat.mul_left_comm]
      _ ≤ radix w ^ count * (s * value (radix w) x (divModDivisor m n)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left s hv_lo)))

private theorem divNorm_not_loop {m n k : ℕ} (hkn : k ≤ n) {i : Fin (divModRegs m n)}
    (hi : i.val < 4 + m + n ∨ i.val = 4 + 3 * m + 4 * n + 2) :
    i ∉ dmQHat m n :: dmFlag m n ::
      (dmUBuf m n ++ (divModQuot m n).take (m - k + 1) ++
        ((dmProd m n).take k ++
          [(dmProd m n)[k]'(by simp [dmProd, Schoolbook.registers]; omega)])) := by
  have hps : (dmProd m n).take k ++
      [(dmProd m n)[k]'(by simp [dmProd, Schoolbook.registers]; omega)] =
      (dmProd m n).take (k + 1) :=
    (List.take_succ_eq_append_getElem (l := dmProd m n) (i := k)
      (by simp [dmProd, Schoolbook.registers]; omega)).symm
  rw [hps]
  simp only [List.mem_cons, List.mem_append, not_or]
  refine ⟨dm_fin_ne (by dsimp [dmQHat]; omega), dm_fin_ne (by dsimp [dmFlag]; omega),
    ⟨fun h => by have := Schoolbook.registers_bounds h; omega,
     fun h => by have := Schoolbook.registers_bounds (List.mem_of_mem_take h); omega⟩,
    fun h => by have := Schoolbook.registers_bounds (List.mem_of_mem_take h); omega⟩

private theorem exec_divNormCode {w m n k : ℕ} (hw : 2 ≤ w) (hk : 2 ≤ k) (hkn : k ≤ n)
    (hkm : k ≤ m) (x : Data (divModRegs m n)) (hbase : x.regs base = radix w)
    (hone : x.regs (dmOne m n) = 1)
    (hu : Bounded (radix w) x (divModDividend m n))
    (hv : Bounded (radix w) x (divModDivisor m n))
    (hv_eq : value (radix w) x ((divModDivisor m n).take k) =
      value (radix w) x (divModDivisor m n))
    (htop_ne : x.regs ((divModDivisor m n)[k - 1]'(by
      simp [divModDivisor, Schoolbook.registers]; omega)) ≠ 0) :
    ∃ y, ExecWithin w (divNormCode m n k hk hkn hkm) x y
        ((m + 2) * (32 * n + 35) + 6 * m + n + 9) ∧
      Bounded (radix w) y (divModQuot m n) ∧ Bounded (radix w) y (divModRem m n) ∧
      value (radix w) y (divModQuot m n) =
        value (radix w) x (divModDividend m n) / value (radix w) x (divModDivisor m n) ∧
      value (radix w) y (divModRem m n) =
        value (radix w) x (divModDividend m n) % value (radix w) x (divModDivisor m n) ∧
      y.mem = x.mem ∧ ∀ i ∈ divModDividend m n ++ divModDivisor m n, y.regs i = x.regs i := by
  set u := divModDividend m n
  set q := divModQuot m n
  set uBuf := dmUBuf m n
  set v' := (dmVBuf m n).take k
  set prodLo := (dmProd m n).take k
  set prodHi := (dmProd m n)[k]'(by simp [dmProd, Schoolbook.registers]; omega)
  set vTop := (divModDivisor m n)[k - 1]'(by simp [divModDivisor, Schoolbook.registers]; omega)
  set count := m - k + 1
  set s := radix w / (x.regs vTop + 1)
  have hβp : 0 < radix w := Nat.two_pow_pos _
  obtain ⟨hs_pos, hs_lt, _, _⟩ :=
    norm_scale_bounds hw (Nat.pos_of_ne_zero htop_ne) (hv vTop (List.getElem_mem _))
  obtain ⟨s₃, hs₃, hs₃v', hs₃v'_val, hv'_norm, hs₃s, hs₃b, hf₁₃⟩ :=
    exec_divNormScaleV hw hk hkn x hbase hone hv hv_eq htop_ne
  have hs₃_in : ∀ i ∈ u ++ divModDivisor m n, s₃.regs i = x.regs i := fun i hi =>
    dm_keep_in hf₁₃ (fun d hd => (List.mem_cons.mp hd).elim
      (fun h => by rw [h]; dsimp [dmS]; omega)
      (fun h => by have := Schoolbook.registers_bounds (List.mem_of_mem_take h); omega)) hi
  obtain ⟨s₅, hs₅, hs₅u, hs₅u_val, hs₅q0, hs₅b, hf₄₅⟩ := exec_divNormScaleU hk hkn hkm s hs_lt s₃
    hs₃b hs₃s (fun i hi => hs₃_in i (List.mem_append_left _ hi) ▸ hu i hi)
  rw [value_congr fun i hi => hs₃_in i (List.mem_append_left _ hi)] at hs₅u_val
  have hs₅_v' : ∀ i ∈ v', s₅.regs i = s₃.regs i := fun i hi =>
    hf₄₅.digit_regs (slice_isDigit _ i (List.mem_of_mem_take hi)) fun hm => by
      have := Schoolbook.registers_bounds (List.mem_of_mem_take hi)
      rcases List.mem_append.mp hm with hm | hm
      · have := Schoolbook.registers_bounds hm
        omega
      · have := Schoolbook.registers_bounds (List.mem_of_mem_drop hm)
        omega
  have hs₅_ctrl {r₀ : Fin (divModRegs m n)} (hr₀ : 4 + 3 * m + 4 * n + 2 ≤ r₀.val) :
      s₅.regs r₀ = s₃.regs r₀ :=
    hf₄₅.digit_regs (by dsimp [IsDigit]; omega) fun hm => by
      rcases List.mem_append.mp hm with hm | hm
      · have := Schoolbook.registers_bounds hm
        omega
      · have := Schoolbook.registers_bounds (List.mem_of_mem_drop hm)
        omega
  have hs₅_one : s₅.regs (dmOne m n) = 1 :=
    (hs₅_ctrl (by dsimp [dmOne]; omega)).trans <|
      (hf₁₃.digit_regs (by dsimp [IsDigit, dmOne]; omega) fun hm => by
        rcases List.mem_cons.mp hm with h | h
        · exact dm_fin_ne (by dsimp [dmOne, dmS]; omega) h
        · have := Schoolbook.registers_bounds (List.mem_of_mem_take h)
          dsimp [dmOne] at this
          omega).trans hone
  have htop_lt : value (radix w) s₅ (uBuf.drop count) < value (radix w) s₅ v' := by
    rw [value_congr hs₅_v', hs₃v'_val]
    exact divNorm_top_lt hk hkn hkm hs_pos x s₅ hu hv hv_eq htop_ne hs₅u_val
  have hloop_d := divNorm_loop_isDigit (m := m) (n := n) hkn
  obtain ⟨s₆, hs₆, hs₆u, hs₆q, hs₆rem_lt, hs₆eq, hm₆, hf₆⟩ := exec_divLoop hw hk v' prodLo prodHi
    (dmQHat m n) (dmFlag m n) (dmOne m n) uBuf (q.take count)
    (by simp [uBuf, Schoolbook.registers, count]; omega)
    (by simp [q, Schoolbook.registers, count]; omega)
    (by simp [v', dmVBuf, Schoolbook.registers, hkn])
    (by simp [prodLo, dmProd, Schoolbook.registers]; omega) hloop_d (divNorm_loop_nodup hkn) s₅
    hs₅b hs₅_one hs₅u (fun i hi => hs₅_v' i hi ▸ hs₃v' i hi)
    (by rw [hs₅_v' _ (List.getElem_mem _)]; exact hv'_norm) htop_lt
  have hs₆_s : s₆.regs (dmS m n) = s :=
    (hf₆ _ (by dsimp [IsDigit, dmS]; omega) (divNorm_not_loop hkn (Or.inr rfl))).trans
      ((hs₅_ctrl (by dsimp [dmS]; omega)).trans hs₃s)
  have hs₆_b : s₆.regs base = radix w :=
    (hs₆.regs_eq (preserves_base_divLoop v' prodLo prodHi _ (dmQHat m n) (dmFlag m n) (dmOne m n)
      (fun i hm => by
        simp only [List.mem_cons] at hm
        rcases hm with rfl | rfl | rfl | hm
        · exact hloop_d _ (by simp)
        · exact hloop_d _ (by simp)
        · exact slice_isDigit _ _ (List.getElem_mem _)
        · exact slice_isDigit _ _ (List.mem_of_mem_take hm))
      count uBuf (q.take count) fun i hi =>
        hloop_d i (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ hi))))).trans hs₅b
  have hs₆_qhi : ∀ i ∈ q.drop count, s₆.regs i = 0 := fun i hi => by
    have hq_split := List.take_append_drop count q
    have hqnd := List.nodup_append.mp (show (q.take count ++ q.drop count).Nodup by
      rw [hq_split]
      exact Schoolbook.nodup_registers (r := 3 * m + 4 * n + 6) (m + n) m (by omega))
    have bq := Schoolbook.registers_bounds (List.mem_of_mem_drop hi)
    have hps : prodLo ++ [prodHi] = (dmProd m n).take (k + 1) :=
      (List.take_succ_eq_append_getElem (l := dmProd m n) (i := k)
        (by simp [dmProd, Schoolbook.registers]; omega)).symm
    refine (hf₆ i (slice_isDigit _ i (List.mem_of_mem_drop hi)) ?_).trans (hs₅q0 i hi)
    rw [hps]
    simp only [List.mem_cons, List.mem_append, not_or]
    exact ⟨dm_fin_ne (by dsimp [dmQHat]; omega), dm_fin_ne (by dsimp [dmFlag]; omega),
      ⟨fun h => by have := Schoolbook.registers_bounds h; omega,
       fun h => hqnd.2.2 i h i hi rfl⟩,
      fun h => by have := Schoolbook.registers_bounds (List.mem_of_mem_take h); omega⟩
  rw [value_congr hs₅_v', hs₃v'_val] at hs₆rem_lt hs₆eq
  rw [hs₅u_val] at hs₆eq
  obtain ⟨y, hy, hyq, hyr, hqv, hrv, hmy, hy_keep⟩ := exec_divNormUnnorm hkn hkm s
    (value (radix w) x u) (value (radix w) x (divModDivisor m n)) hs_pos hs_lt s₆ hs₆_b hs₆_s
    hs₆u hs₆q hs₆_qhi hs₆rem_lt hs₆eq
  refine ⟨y, (hs₃.seq (hs₅.seq (hs₆.seq hy))).mono ?_,
    hyq, hyr, hqv, hrv, hmy.trans (hm₆.trans (hf₄₅.1.trans hf₁₃.1)), fun i hi => ?_⟩
  · have hmul : count * (32 * k + 35) ≤ m * (32 * n + 35) :=
      Nat.mul_le_mul (by omega) (by omega)
    nlinarith
  have bi := dm_in_bounds hi
  rw [hy_keep i bi.1 fun h => by have := Schoolbook.registers_bounds h; omega,
    hf₆ i bi.1 (divNorm_not_loop hkn (Or.inl bi.2))]
  exact (dm_keep_in hf₄₅ (fun d hd => (List.mem_append.mp hd).elim
    (fun h => by have := Schoolbook.registers_bounds h; omega)
    (fun h => by have := Schoolbook.registers_bounds (List.mem_of_mem_drop h); omega)) hi).trans
    (hs₃_in i hi)

private theorem exec_divByOne {w m n : ℕ} (h1 : 1 ≤ n) (x : Data (divModRegs m n))
    (hbase : x.regs base = radix w) (hu : Bounded (radix w) x (divModDividend m n))
    (hv : Bounded (radix w) x (divModDivisor m n))
    (hv_pos : 0 < value (radix w) x (divModDivisor m n))
    (hv_eq : value (radix w) x ((divModDivisor m n).take 1) =
      value (radix w) x (divModDivisor m n)) :
    ∃ y, ExecWithin w (divDispatchCode m n 1 h1) x y
        (3 + (m + 2) * (32 * n + 35) + 6 * m + n + 9) ∧
      Bounded (radix w) y (divModQuot m n) ∧ Bounded (radix w) y (divModRem m n) ∧
      value (radix w) y (divModQuot m n) =
        value (radix w) x (divModDividend m n) / value (radix w) x (divModDivisor m n) ∧
      value (radix w) y (divModRem m n) =
        value (radix w) x (divModDividend m n) % value (radix w) x (divModDivisor m n) ∧
      y.mem = x.mem ∧ ∀ i ∈ divModDividend m n ++ divModDivisor m n, y.regs i = x.regs i := by
  have hv_pos_len : 0 < (divModDivisor m n).length := by
    simp [divModDivisor, Schoolbook.registers]
    omega
  set v0 := (divModDivisor m n)[0]'hv_pos_len
  have hr_pos_len : 0 < (divModRem m n).length := by
    simp [divModRem, Schoolbook.registers]
    omega
  set r0 := (divModRem m n)[0]'hr_pos_len
  have hv0_eq : value (radix w) x (divModDivisor m n) = x.regs v0 := by
    have ht1 : (divModDivisor m n).take 1 = [v0] := by
      simpa using List.take_succ_eq_append_getElem hv_pos_len
    rw [← hv_eq, ht1, value_singleton]
  have hv0_pos : 0 < x.regs v0 := hv0_eq ▸ hv_pos
  have hv0_lt : x.regs v0 < radix w := hv v0 (List.getElem_mem _)
  have hxz_d {i : Fin (divModRegs m n)} (hi : IsDigit i) :
      (x.set zero (x.regs v0)).regs i = x.regs i :=
    Function.update_of_ne (digit_ne hi).2.2.2 _ _
  obtain ⟨z, hz, hzq, hzc, hzeq, hzf⟩ := exec_divScalarDigits (w := w) (divModDividend m n)
    (divModQuot m n) (by simp [divModDividend, divModQuot, Schoolbook.registers])
    (slice_isDigit _) (slice_isDigit _) (Schoolbook.nodup_registers _ _ _)
    (slice_disjoint (Or.inr (by omega))) (x.set zero (x.regs v0))
    (by rw [Data.set_regs, Function.update_of_ne base_ne_zero, hbase])
    hv0_pos hv0_lt.le (fun i hi => by rw [hxz_d (slice_isDigit _ i hi)]; exact hu i hi)
  obtain ⟨u, hu_c, hu0, hmu, huf⟩ := exec_clearCode (w := w) (divModRem m n)
    (Schoolbook.nodup_registers _ _ _) z
  let y := u.set r0 (u.regs carry)
  have huc : u.regs carry = z.regs carry :=
    huf carry fun h => (digit_ne (slice_isDigit _ carry h)).2.1 rfl
  have hr_split : r0 :: (divModRem m n).tail = divModRem m n := by
    simpa [r0, List.head_eq_getElem_zero] using
      List.cons_head_tail (List.ne_nil_of_length_pos hr_pos_len)
  have hnd_rem : (r0 :: (divModRem m n).tail).Nodup := by
    rw [hr_split]
    exact Schoolbook.nodup_registers (r := 3 * m + 4 * n + 6) (2 * m + n) n (by omega)
  have hy_rem_val : value (radix w) y (divModRem m n) = z.regs carry := by
    rw [← hr_split, value_cons]
    have htail : ∀ i ∈ (divModRem m n).tail, y.regs i = 0 := fun i hi => by
      have hne : i ≠ r0 := fun h => (List.nodup_cons.mp hnd_rem).1 (h ▸ hi)
      simp [y, hne, hu0 i (List.mem_of_mem_tail hi)]
    rw [value_eq_zero_of_forall htail, mul_zero, add_zero, Data.set_regs, Function.update_self, huc]
  have hdis_qr : List.Disjoint (divModQuot m n) (divModRem m n) :=
    slice_disjoint (r := 3 * m + 4 * n + 6) (Or.inl (by omega))
  have hy_q : ∀ i ∈ divModQuot m n, y.regs i = z.regs i := fun i hi => by
    have hne : i ≠ r0 := fun h => hdis_qr hi (h ▸ List.getElem_mem _)
    simp [y, hne, huf i fun hm => hdis_qr hi hm]
  have hxzz : (x.set zero (x.regs v0)).regs zero = x.regs v0 := rfl
  rw [hxzz] at hzc hzeq
  rw [value_congr fun i hi => hxz_d (slice_isDigit _ i hi)] at hzeq
  obtain ⟨hq_res, hrem_res⟩ := div_mod_unique_of_eq
    (u := value (radix w) x (divModDividend m n)) (v := value (radix w) x (divModDivisor m n))
    (q := value (radix w) y (divModQuot m n)) (rem := value (radix w) y (divModRem m n))
    (hy_rem_val ▸ hv0_eq ▸ hzc)
    (by rw [hy_rem_val, value_congr hy_q, hv0_eq, add_comm]; exact hzeq)
  refine ⟨y, (ExecWithin.copy.seq (hz.seq (hu_c.seq ExecWithin.copy))).mono
      (by simp [divModDividend, divModQuot, divModRem, Schoolbook.registers]; nlinarith),
    fun i hi => hy_q i hi ▸ hzq i hi, fun i hi => by
      by_cases he : i = r0
      · subst he
        rw [Data.set_regs, Function.update_self, huc]
        exact hzc.trans hv0_lt
      · rw [Data.set_regs, Function.update_of_ne he, hu0 i hi]
        exact Nat.two_pow_pos _,
    hq_res, hrem_res, hmu.trans hzf.1, fun i hi => ?_⟩
  have bi := dm_in_bounds hi
  have hnr : i ∉ divModRem m n := fun h => by have := Schoolbook.registers_bounds h; omega
  have hnq : i ∉ divModQuot m n := fun h => by have := Schoolbook.registers_bounds h; omega
  have hnr0 : i ≠ r0 := fun h => hnr (by rw [h]; exact List.getElem_mem _)
  rw [Data.set_regs, Function.update_of_ne hnr0, huf i hnr, hzf.digit_regs bi.1 hnq,
    Data.set_regs, Function.update_of_ne (digit_ne bi.1).2.2.2]

private theorem exec_divSmall {w m n k : ℕ} (hk : k + 2 ≤ n) (hkm : ¬ k + 2 ≤ m)
    (x₀ : Data (divModRegs m n)) (hu : Bounded (radix w) x₀ (divModDividend m n))
    (hv : Bounded (radix w) x₀ (divModDivisor m n))
    (hv_eq : value (radix w) x₀ ((divModDivisor m n).take (k + 2)) =
      value (radix w) x₀ (divModDivisor m n))
    (h0 : x₀.regs ((divModDivisor m n)[k + 1]'(by
      simp [divModDivisor, Schoolbook.registers]; omega)) ≠ 0) :
    ∃ y, ExecWithin w (.seq (clearCode (divModQuot m n))
          (copyPadCode (divModDividend m n) (divModRem m n))) x₀ y (m + n) ∧
      Bounded (radix w) y (divModQuot m n) ∧ Bounded (radix w) y (divModRem m n) ∧
      value (radix w) y (divModQuot m n) =
        value (radix w) x₀ (divModDividend m n) / value (radix w) x₀ (divModDivisor m n) ∧
      value (radix w) y (divModRem m n) =
        value (radix w) x₀ (divModDividend m n) % value (radix w) x₀ (divModDivisor m n) ∧
      y.mem = x₀.mem ∧ ∀ i ∈ divModDividend m n ++ divModDivisor m n, y.regs i = x₀.regs i := by
  obtain ⟨z, hz, hz0, hmz, hzf⟩ := exec_clearCode (w := w) (divModQuot m n)
    (Schoolbook.nodup_registers _ _ _) x₀
  have hzu : ∀ i ∈ divModDividend m n, z.regs i = x₀.regs i := fun i hi =>
    hzf i fun h => slice_disjoint (Or.inr (by omega)) h hi
  obtain ⟨y, hy, hyr, hyrv, hmy, hyf⟩ := exec_copyPadCode (w := w) (divModDividend m n)
    (divModRem m n) (by simp [divModDividend, divModRem, Schoolbook.registers]; omega)
    (Schoolbook.nodup_registers _ _ _) (slice_disjoint (Or.inr (by omega))) z
    (fun i hi => hzu i hi ▸ hu i hi)
  have hult : value (radix w) x₀ (divModDividend m n) < value (radix w) x₀ (divModDivisor m n) := by
    have hβp : 0 < radix w := Nat.two_pow_pos _
    have hu_b : value (radix w) x₀ (divModDividend m n) < radix w ^ m := by
      have hlt := value_lt_pow hβp hu
      rwa [show (divModDividend m n).length = m by
        simp [divModDividend, Schoolbook.registers]] at hlt
    have hv_sp := value_split_top1 (by omega : 1 ≤ k + 2) hβp
      (by simp [divModDivisor, Schoolbook.registers, hk])
      (bounded_mono hv (List.take_subset (k + 2) _))
    have hpow_le : radix w ^ m ≤ radix w ^ (k + 1) := Nat.pow_le_pow_right hβp (by omega)
    have hge : radix w ^ (k + 1) ≤ value (radix w) x₀ (divModDivisor m n) := by
      rw [← hv_eq]
      exact (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h0)).trans (by simpa using hv_sp.1)
    omega
  have hyq0 : ∀ i ∈ divModQuot m n, y.regs i = 0 := fun i hi =>
    (hyf i fun h => slice_disjoint (Or.inl (by omega)) hi h).trans (hz0 i hi)
  refine ⟨y, (hz.seq hy).mono (by simp [divModQuot, divModRem, Schoolbook.registers]),
    bounded_zero_of_forall (β := radix w) (Nat.two_pow_pos _) hyq0, hyr,
    (value_eq_zero_of_forall hyq0).trans (Nat.div_eq_of_lt hult).symm,
    by rw [hyrv, value_congr hzu, Nat.mod_eq_of_lt hult], hmy.trans hmz, fun i hi => by
      have bi := dm_in_bounds hi
      rw [hyf i fun h => by have := Schoolbook.registers_bounds h; omega,
        hzf i fun h => by have := Schoolbook.registers_bounds h; omega]⟩

private theorem exec_divDispatch {w m n k : ℕ} (hw : 2 ≤ w) (hk : k ≤ n)
    (x : Data (divModRegs m n)) (hbase : x.regs base = radix w) (hone : x.regs (dmOne m n) = 1)
    (hu : Bounded (radix w) x (divModDividend m n))
    (hv : Bounded (radix w) x (divModDivisor m n))
    (hv_pos : 0 < value (radix w) x (divModDivisor m n))
    (hv_eq : value (radix w) x ((divModDivisor m n).take k) =
      value (radix w) x (divModDivisor m n)) :
    ∃ y, ExecWithin w (divDispatchCode m n k hk) x y
        (3 * k + (m + 2) * (32 * n + 35) + 6 * m + n + 9) ∧
      Bounded (radix w) y (divModQuot m n) ∧ Bounded (radix w) y (divModRem m n) ∧
      value (radix w) y (divModQuot m n) =
        value (radix w) x (divModDividend m n) / value (radix w) x (divModDivisor m n) ∧
      value (radix w) y (divModRem m n) =
        value (radix w) x (divModDividend m n) % value (radix w) x (divModDivisor m n) ∧
      y.mem = x.mem ∧ ∀ i ∈ divModDividend m n ++ divModDivisor m n, y.regs i = x.regs i := by
  induction k generalizing x with
  | zero =>
    rw [List.take_zero] at hv_eq
    simp only [value, List.map_nil, Nat.ofDigits_nil] at hv_eq
    change 0 < Nat.ofDigits (radix w) (List.map x.regs (divModDivisor m n)) at hv_pos
    rw [← hv_eq] at hv_pos
    exact absurd hv_pos (Nat.not_lt_zero 0)
  | succ k ih =>
    cases k with
    | zero => exact exec_divByOne hk x hbase hu hv hv_pos hv_eq
    | succ k =>
      set vTop := (divModDivisor m n)[k + 1]'(by simp [divModDivisor, Schoolbook.registers]; omega)
      let x₀ := x.set zero 0
      have hx₀_d : ∀ i, IsDigit i → x₀.regs i = x.regs i := fun i hi => by
        simp [x₀, (digit_ne hi).2.2.2]
      have hx₀_top : x₀.regs vTop = x.regs vTop :=
        hx₀_d vTop (slice_isDigit _ vTop (List.getElem_mem _))
      have hx₀_u : ∀ i ∈ divModDividend m n, x₀.regs i = x.regs i := fun i hi =>
        hx₀_d i (slice_isDigit _ i hi)
      have hx₀_v : ∀ i ∈ divModDivisor m n, x₀.regs i = x.regs i := fun i hi =>
        hx₀_d i (slice_isDigit _ i hi)
      by_cases h0 : x.regs vTop = 0
      · have htake_eq : value (radix w) x ((divModDivisor m n).take (k + 1)) =
            value (radix w) x (divModDivisor m n) := by
          have := value_take_eq_of_getLast_zero (β := radix w) (x := x)
            (ds := (divModDivisor m n).take (k + 2)) (k := k + 1)
            (by simp [divModDivisor, Schoolbook.registers, hk]) (by simpa [vTop] using h0)
          simpa [List.take_take, hv_eq] using this
        obtain ⟨y, hy, hyq, hyr, hqv, hrv, hym, hyf⟩ := ih (by omega) x₀ (by simp [x₀, hbase])
          (by rw [hx₀_d _ (by dsimp [IsDigit, dmOne]; omega), hone])
          (fun i hi => hx₀_u i hi ▸ hu i hi) (fun i hi => hx₀_v i hi ▸ hv i hi)
          (by rwa [value_congr hx₀_v])
          (by
            rw [value_congr fun i hi => hx₀_v i (List.mem_of_mem_take hi),
              value_congr hx₀_v, htake_eq])
        rw [value_congr hx₀_u, value_congr hx₀_v] at hqv hrv
        refine ⟨y, ((ExecWithin.const (fits_zero w)).seq
            (ExecWithin.branch_pos (by
              simp only [Cond.holds_eq, Data.set_regs, Function.update_self]
              exact (show x₀.regs vTop = x.regs vTop from hx₀_top).trans h0)
              hy)).mono (by omega),
          hyq, hyr, hqv, hrv, hym, fun i hi => (hyf i hi).trans (hx₀_d i (by
            rcases List.mem_append.mp hi with hi | hi <;> exact slice_isDigit _ i hi))⟩
      · by_cases hkm : k + 2 ≤ m
        · obtain ⟨y, hy, hyq, hyr, hqv, hrv, hym, hyf⟩ := exec_divNormCode hw (by omega) hk hkm x₀
            (by simp [x₀, hbase]) (by rw [hx₀_d _ (by dsimp [IsDigit, dmOne]; omega), hone])
            (fun i hi => hx₀_u i hi ▸ hu i hi) (fun i hi => hx₀_v i hi ▸ hv i hi)
            (by
              rw [value_congr fun i hi => hx₀_v i (List.mem_of_mem_take hi),
                value_congr hx₀_v, hv_eq])
            (hx₀_top ▸ h0)
          rw [value_congr hx₀_u, value_congr hx₀_v] at hqv hrv
          refine ⟨y, ?_, hyq, hyr, hqv, hrv, hym, fun i hi => (hyf i hi).trans (hx₀_d i (by
            rcases List.mem_append.mp hi with hi | hi <;> exact slice_isDigit _ i hi))⟩
          dsimp only [divDispatchCode]
          simp only [hkm, ↓reduceDIte]
          exact ((ExecWithin.const (fits_zero w)).seq
            (ExecWithin.branch_neg (by
              simp only [Cond.holds_eq, Data.set_regs, Function.update_self]
              change x₀.regs vTop ≠ 0
              rwa [hx₀_top]) hy)).mono (by omega)
        · obtain ⟨y, hy, hyq, hyr, hqv, hrv, hym, hyf⟩ := exec_divSmall hk hkm x₀
            (fun i hi => hx₀_u i hi ▸ hu i hi) (fun i hi => hx₀_v i hi ▸ hv i hi)
            (by rw [value_congr fun i hi => hx₀_v i (List.mem_of_mem_take hi),
              value_congr hx₀_v, hv_eq])
            (hx₀_top ▸ h0)
          rw [value_congr hx₀_u, value_congr hx₀_v] at hqv hrv
          refine ⟨y, ?_, hyq, hyr, hqv, hrv, hym, fun i hi =>
            (hyf i hi).trans (hx₀_d i (dm_in_bounds hi).1)⟩
          dsimp only [divDispatchCode]
          simp only [hkm, ↓reduceDIte]
          exact ((ExecWithin.const (fits_zero w)).seq
            (ExecWithin.branch_neg (by
              simp only [Cond.holds_eq, Data.set_regs, Function.update_self]
              change x₀.regs vTop ≠ 0
              rwa [hx₀_top]) hy)).mono (by nlinarith)

end Helpers

/-! ## Public register layouts, programs, and specifications -/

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

/-- Uniform runtime-width `d`-limb addition with outgoing carry bit. -/
def addCode (d : ℕ) : Code .exact (3 * d + 5) :=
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
  have hbit_not : binFlagBit d ∉ binFlagOut d := slice_not_mem_slot (Or.inr (by omega))
  have hyo : ∀ i ∈ binFlagOut d, y.regs i = z.regs i := fun i hi => by
    simp [y, show i ≠ binFlagBit d from fun h => hbit_not (h ▸ hi)]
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
  · have hne : i ≠ binFlagBit d := fun h => by
      rcases List.mem_append.mp hi with hi | hi <;>
        exact slice_not_mem_slot (Or.inr (by omega)) (h ▸ hi)
    simp only [y, Data.set_regs, Function.update_of_ne hne]
    rw [hzf.digit_regs (hin i hi) fun hm => hdis hm hi]
    exact huc_d (hin i hi)

/-- Uniform runtime-width `d`-limb subtraction with outgoing borrow bit (`0` iff `b ≤ a`). -/
def subCode (d : ℕ) : Code .exact (3 * d + 5) :=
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
      (y.regs (binFlagBit d) = 0 →
        value (radix w) y (binFlagOut d) =
          value (radix w) x (binFlagLeft d) - value (radix w) x (binFlagRight d)) ∧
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
  have hbit_not : binFlagBit d ∉ binFlagOut d := slice_not_mem_slot (Or.inr (by omega))
  have hyo : ∀ i ∈ binFlagOut d, y.regs i = z.regs i := fun i hi => by
    simp [y, show i ≠ binFlagBit d from fun h => hbit_not (h ▸ hi)]
  rw [value_congr fun i hi => hu₁d i (slice_isDigit _ i hi),
    value_congr fun i hi => hu₁d i (slice_isDigit _ i hi)] at hzeq
  have hzb_lt : value (radix w) z (binFlagOut d) < radix w ^ d := by
    have hlt := value_lt_pow (show 0 < radix w from Nat.two_pow_pos _) hzb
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
    by simpa [y] using hiff, fun h0 => ?_,
    hzf.1.trans hum, fun i hi => ?_⟩
  · have hc0 : z.regs carry = 0 := by simpa [y] using h0
    rw [value_congr hyo]
    rw [hc0, zero_mul, add_zero] at hzeq'
    omega
  · have hd : IsDigit i := by
      rcases List.mem_append.mp hi with hi | hi <;> exact slice_isDigit _ i hi
    have hne : i ≠ binFlagBit d := fun h => by
      rcases List.mem_append.mp hi with hi | hi <;>
        exact slice_not_mem_slot (Or.inr (by omega)) (h ▸ hi)
    have hno : i ∉ binFlagOut d := fun h => by
      rcases List.mem_append.mp hi with hi | hi
      exacts [hda h hi, hdb h hi]
    simp only [y, Data.set_regs, Function.update_of_ne hne]
    exact (hzf.digit_regs hd hno).trans (hu₁d i hd)

/-- Execute `d`-limb subtraction with borrow in at most `6 * d + 8` instructions (`2 ≤ w`). -/
theorem subCode_exec {w : ℕ} (hw : 2 ≤ w) (d : ℕ) (x : Data (3 * d + 5))
    (ha : Bounded (radix w) x (binFlagLeft d)) (hb : Bounded (radix w) x (binFlagRight d)) :
    ∃ y, ExecWithin w (subCode d) x y (6 * d + 8) ∧
      Bounded (radix w) y (binFlagOut d) ∧ y.regs (binFlagBit d) ≤ 1 ∧
      (y.regs (binFlagBit d) = 0 ↔
        value (radix w) x (binFlagRight d) ≤ value (radix w) x (binFlagLeft d)) ∧
      (y.regs (binFlagBit d) = 0 →
        value (radix w) y (binFlagOut d) =
          value (radix w) x (binFlagLeft d) - value (radix w) x (binFlagRight d)) ∧
      y.mem = x.mem ∧ ∀ i ∈ binFlagLeft d ++ binFlagRight d, y.regs i = x.regs i := by
  obtain ⟨y, hy, hyb, hyc, _, hiff, hval, hym, hyf⟩ := subCode_exec_aux hw d x ha hb
  exact ⟨y, hy, hyb, hyc, hiff, hval, hym, hyf⟩

/-- Uniform runtime-width `d`-limb truncating subtraction (zeroing the output on borrow). -/
def truncSubCode (d : ℕ) : Code .exact (3 * d + 5) :=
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
  · exact ⟨z, (hz.seq (ExecWithin.branch_neg (by simp [hb0, hz1]) execSkip)).mono (by omega),
      hzb, hzc, hiff, hval hb0, hzm, hzf⟩
  · have hb1 : z.regs (binFlagBit d) = 1 := by omega
    obtain ⟨y, hy, hy0, hym, hyf⟩ := exec_clearCode (w := w) (binFlagOut d)
      (Schoolbook.nodup_registers _ _ _) z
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

/-! ### Zero test and order comparisons -/

/-- `d`-limb input slice of `isZeroCode d` (preserved). -/
abbrev isZeroIn (d : ℕ) : List (Fin (d + 5)) :=
  Schoolbook.registers (r := d + 1) 0 d (by omega)

/-- Output indicator register (`1` iff value is `0`) of `isZeroCode d`. -/
abbrev isZeroOut (d : ℕ) : Fin (d + 5) := ⟨4 + d, by omega⟩

/-- Uniform `d`-limb zero test returning `1` when the encoded value is zero and `0` otherwise. -/
def isZeroCode (d : ℕ) : Code .exact (d + 5) :=
  .seq (.seq (.op (.const zero 0)) (.op (.const (isZeroOut d) 1)))
    (isZeroAux (isZeroOut d) (isZeroIn d))

/-- `isZeroCode d` uses only register instructions. -/
theorem isZeroCode_isRegOnlyCode (d : ℕ) : IsRegOnlyCode (isZeroCode d) :=
  ⟨⟨trivial, trivial⟩, isRegOnly_isZeroAux _ _⟩

/-- Execute `isZeroCode d` in at most `3 * d + 2` exact instructions for any `1 ≤ w`. -/
theorem isZeroCode_exec {w : ℕ} (hw : 1 ≤ w) (d : ℕ) (x : Data (d + 5)) :
    ∃ y, ExecWithin w (isZeroCode d) x y (3 * d + 2) ∧
      y.regs (isZeroOut d) ≤ 1 ∧
      (y.regs (isZeroOut d) = 1 ↔ value (radix w) x (isZeroIn d) = 0) ∧
      y.mem = x.mem ∧ ∀ i ∈ isZeroIn d, y.regs i = x.regs i := by
  let z := (x.set zero 0).set (isZeroOut d) 1
  have hz : ExecWithin (B := .exact) w
      (.seq (.op (.const zero 0)) (.op (.const (isZeroOut d) 1))) x z 2 :=
    (ExecWithin.const (fits_zero w)).seq (ExecWithin.const (fits_one (by omega)))
  have hnot : isZeroOut d ∉ isZeroIn d := slice_not_mem_slot (Or.inr (by omega))
  have hzd : ∀ i ∈ isZeroIn d, z.regs i = x.regs i := fun i hi => by
    simp [z, show i ≠ isZeroOut d from fun h => hnot (h ▸ hi),
      (digit_ne (slice_isDigit _ i hi)).2.2.2]
  have hzo_ne : isZeroOut d ≠ zero := (digit_ne (by dsimp [IsDigit, isZeroOut]; omega)).2.2.2
  obtain ⟨y, hy, hyo, hyiff, hym, hyf⟩ := exec_isZeroAux (w := w) (isZeroOut d) (isZeroIn d) hnot
    hzo_ne z (by
      rw [Data.set_regs, Function.update_of_ne hzo_ne.symm, Data.set_regs, Function.update_self])
    (by simp [z])
  refine ⟨y, (hz.seq hy).mono (by simp [Schoolbook.registers]; omega), hyo, ?_, hym,
    fun i hi => (hyf i fun h => hnot (h ▸ hi)).trans (hzd i hi)⟩
  rw [hyiff, value_eq_zero_iff (show 0 < radix w from Nat.two_pow_pos _)]
  simp only [z, Data.set_regs, Function.update_self, true_and]
  exact forall_congr' fun i => imp_congr_right fun hi => by
    change z.regs i = 0 ↔ x.regs i = 0
    rw [hzd i hi]

/-- First `d`-limb operand of `eqCode d` and `ltCode d` (preserved). -/
abbrev cmpLeft (d : ℕ) : List (Fin (2 * d + 5)) :=
  Schoolbook.registers (r := 2 * d + 1) 0 d (by omega)

/-- Second `d`-limb operand of `eqCode d` and `ltCode d` (preserved). -/
abbrev cmpRight (d : ℕ) : List (Fin (2 * d + 5)) :=
  Schoolbook.registers (r := 2 * d + 1) d d (by omega)

/-- Output indicator register (`0` or `1`) of `eqCode d` and `ltCode d`. -/
abbrev cmpOut (d : ℕ) : Fin (2 * d + 5) := ⟨4 + 2 * d, by omega⟩

/-- Uniform `d`-limb equality comparison returning `1` when values agree and `0` otherwise. -/
def eqCode (d : ℕ) : Code .exact (2 * d + 5) :=
  .seq (.op (.const (cmpOut d) 1)) (eqAux (cmpOut d) (cmpLeft d) (cmpRight d))

/-- `eqCode d` uses only register instructions. -/
theorem eqCode_isRegOnlyCode (d : ℕ) : IsRegOnlyCode (eqCode d) :=
  ⟨trivial, isRegOnly_eqAux _ _ _⟩

/-- Execute `eqCode d` in at most `3 * d + 1` exact instructions for any `1 ≤ w`. -/
theorem eqCode_exec {w : ℕ} (hw : 1 ≤ w) (d : ℕ) (x : Data (2 * d + 5))
    (ha : Bounded (radix w) x (cmpLeft d)) (hb : Bounded (radix w) x (cmpRight d)) :
    ∃ y, ExecWithin w (eqCode d) x y (3 * d + 1) ∧
      y.regs (cmpOut d) ≤ 1 ∧
      (y.regs (cmpOut d) = 1 ↔ value (radix w) x (cmpLeft d) = value (radix w) x (cmpRight d)) ∧
      y.mem = x.mem ∧ ∀ i ∈ cmpLeft d ++ cmpRight d, y.regs i = x.regs i := by
  have hnot : cmpOut d ∉ cmpLeft d ++ cmpRight d := by
    rw [List.mem_append, not_or]
    exact ⟨slice_not_mem_slot (r := 2 * d + 1) (s := 0) (l := d) (p := 2 * d) (Or.inr (by omega)),
      slice_not_mem_slot (r := 2 * d + 1) (s := d) (l := d) (p := 2 * d) (Or.inr (by omega))⟩
  have hzd : ∀ i ∈ cmpLeft d ++ cmpRight d, (x.set (cmpOut d) 1).regs i = x.regs i := fun i hi => by
    simp [show i ≠ cmpOut d from fun h => hnot (h ▸ hi)]
  obtain ⟨y, hy, hyo, hyiff, hym, hyf⟩ := exec_eqAux (w := w) (cmpOut d) (cmpLeft d) (cmpRight d)
    (by simp [Schoolbook.registers]) hnot (x.set (cmpOut d) 1) (by simp)
  refine ⟨y, ((ExecWithin.const (fits_one (by omega))).seq hy).mono
      (by simp [Schoolbook.registers]; omega),
    hyo, ?_, hym, fun i hi => (hyf i fun h => hnot (h ▸ hi)).trans (hzd i hi)⟩
  rw [hyiff, List.map_congr_left fun i hi => hzd i (List.mem_append_left _ hi),
    List.map_congr_left fun i hi => hzd i (List.mem_append_right _ hi)]
  simp only [Data.set_regs, Function.update_self, true_and]
  constructor
  · intro h
    simp [value, h]
  · intro h
    rcases eq_or_lt_of_le hw with rfl | hw2
    · refine List.ext_getElem (by simp [Schoolbook.registers]) fun i hi1 hi2 => ?_
      have h1 := ha _ (List.getElem_mem (by simpa using hi1))
      have h2 := hb _ (List.getElem_mem (by simpa using hi2))
      have h1z : x.regs _ = 0 := Nat.lt_one_iff.mp h1
      have h2z : x.regs _ = 0 := Nat.lt_one_iff.mp h2
      simp [h1z, h2z]
    · exact Nat.ofDigits_inj_of_len_eq (one_lt_radix hw2) (by simp [Schoolbook.registers])
        (List.forall_mem_map.mpr ha) (List.forall_mem_map.mpr hb) h

/-- Uniform `d`-limb strict less-than comparison returning `1` iff `value a < value b`. -/
def ltCode (d : ℕ) : Code .exact (2 * d + 5) :=
  cmpLtCode (cmpLeft d) (cmpRight d) (cmpOut d)

/-- `ltCode d` uses only register instructions. -/
theorem ltCode_isRegOnlyCode (d : ℕ) : IsRegOnlyCode (ltCode d) :=
  ⟨trivial, isRegOnly_ltAux _ _ _⟩

/-- Execute `ltCode d` in at most `4 * d + 1` exact instructions for any `1 ≤ w`. -/
theorem ltCode_exec {w : ℕ} (hw : 1 ≤ w) (d : ℕ) (x : Data (2 * d + 5))
    (ha : Bounded (radix w) x (cmpLeft d)) (hb : Bounded (radix w) x (cmpRight d)) :
    ∃ y, ExecWithin w (ltCode d) x y (4 * d + 1) ∧
      y.regs (cmpOut d) ≤ 1 ∧
      (y.regs (cmpOut d) = 1 ↔ value (radix w) x (cmpLeft d) < value (radix w) x (cmpRight d)) ∧
      y.mem = x.mem ∧ ∀ i ∈ cmpLeft d ++ cmpRight d, y.regs i = x.regs i := by
  have hnot : cmpOut d ∉ cmpLeft d ++ cmpRight d := by
    rw [List.mem_append, not_or]
    exact ⟨slice_not_mem_slot (r := 2 * d + 1) (s := 0) (l := d) (p := 2 * d) (Or.inr (by omega)),
      slice_not_mem_slot (r := 2 * d + 1) (s := d) (l := d) (p := 2 * d) (Or.inr (by omega))⟩
  obtain ⟨y, hy, hyo, hyiff, hym, hyf⟩ := exec_cmpLtCode hw (cmpLeft d) (cmpRight d) (cmpOut d)
    (by simp [Schoolbook.registers]) hnot x ha hb
  exact ⟨y, by unfold ltCode; simpa [Schoolbook.registers] using hy, hyo, hyiff, hym,
    fun i hi => hyf i fun h => hnot (h ▸ hi)⟩

/-! ### Schoolbook multiplication (`2 * (m + n) + 4` registers) -/

/-- Uniform runtime-width schoolbook multiplication reusing `Schoolbook.leftRegs`,
`Schoolbook.rightRegs`, and `Schoolbook.outputRegs`. -/
def mulCode (m n : ℕ) : Code .exact (2 * (m + n) + 4) :=
  .seq setupCode
    (.seq (clearCode (Schoolbook.lowRegs m n))
      (mulRows (Schoolbook.leftRegs m n) (Schoolbook.rightRegs m n)
        (Schoolbook.lowRegs m n) (Schoolbook.highRegs m n)))

/-- `mulCode m n` uses only register instructions. -/
theorem mulCode_isRegOnlyCode (m n : ℕ) : IsRegOnlyCode (mulCode m n) :=
  ⟨isRegOnly_setupCode, isRegOnly_clearCode _, isRegOnly_mulRows _ _ _ _⟩

/-- Execute `m`-by-`n`-limb schoolbook multiplication in at most `m * (5 * n + 2) + n + 5` exact
instructions for any `2 ≤ w`. -/
theorem mulCode_exec {w : ℕ} (hw : 2 ≤ w) (m n : ℕ) (x : Data (2 * (m + n) + 4))
    (ha : Bounded (radix w) x (Schoolbook.leftRegs m n))
    (hb : Bounded (radix w) x (Schoolbook.rightRegs m n)) :
    ∃ y, ExecWithin w (mulCode m n) x y (m * (5 * n + 2) + n + 5) ∧
      Bounded (radix w) y (Schoolbook.outputRegs m n) ∧
      value (radix w) y (Schoolbook.outputRegs m n) =
        value (radix w) x (Schoolbook.leftRegs m n) * value (radix w) x (Schoolbook.rightRegs m n) ∧
      y.mem = x.mem ∧ ∀ i ∈ Schoolbook.leftRegs m n ++ Schoolbook.rightRegs m n,
        y.regs i = x.regs i := by
  have hsplit : Schoolbook.lowRegs m n ++ Schoolbook.highRegs m n = Schoolbook.outputRegs m n :=
    List.take_append_drop _ _
  have hnd : (Schoolbook.lowRegs m n ++ Schoolbook.highRegs m n).Nodup :=
    hsplit ▸ Schoolbook.nodup_registers _ _ _
  have hdis : List.Disjoint (Schoolbook.outputRegs m n)
      (Schoolbook.leftRegs m n ++ Schoolbook.rightRegs m n) :=
    List.disjoint_append_right.mpr
      ⟨slice_disjoint (Or.inr (by omega)), slice_disjoint (Or.inr (by omega))⟩
  obtain ⟨u, hu, hub, _, _, hum, huf⟩ := exec_setupCode hw x
  obtain ⟨z, hz, hz0, hzm, hzf⟩ := exec_clearCode (w := w) (Schoolbook.lowRegs m n)
    (List.nodup_append.mp hnd).1 u
  have hzin : ∀ i ∈ Schoolbook.leftRegs m n ++ Schoolbook.rightRegs m n, z.regs i = x.regs i := by
    intro i hi
    have hd : IsDigit i := by
      rcases List.mem_append.mp hi with hi | hi <;> exact slice_isDigit _ i hi
    exact (hzf i fun hm => hdis (hsplit ▸ List.mem_append_left _ hm) hi).trans (huf i hd)
  obtain ⟨y, hy, hyb, hyv, hyf⟩ := exec_mulRows (w := w)
    (Schoolbook.leftRegs m n) (Schoolbook.rightRegs m n)
    (Schoolbook.lowRegs m n) (Schoolbook.highRegs m n)
    (by
      simp [Schoolbook.rightRegs, Schoolbook.lowRegs, Schoolbook.outputRegs, Schoolbook.registers])
    (by
      simp [Schoolbook.leftRegs, Schoolbook.highRegs, Schoolbook.outputRegs, Schoolbook.registers])
    (slice_isDigit _) (slice_isDigit _) (hsplit ▸ slice_isDigit _) hnd (hsplit ▸ hdis) z
    ((hzf base fun hm =>
      (digit_ne (slice_isDigit _ base (hsplit ▸ List.mem_append_left _ hm))).2.2.1 rfl).trans hub)
    (fun i hi => hzin i (List.mem_append_left _ hi) ▸ ha i hi)
    (fun i hi => hzin i (List.mem_append_right _ hi) ▸ hb i hi)
    (bounded_zero_of_forall (β := radix w) (Nat.two_pow_pos _) hz0)
  rw [hsplit] at hyb hyv hyf
  rw [value_eq_zero_of_forall hz0, zero_add,
    value_congr fun i hi => hzin i (List.mem_append_left _ hi),
    value_congr fun i hi => hzin i (List.mem_append_right _ hi)] at hyv
  refine ⟨y, (hu.seq (hz.seq hy)).mono
      (by simp [Schoolbook.leftRegs, Schoolbook.rightRegs, Schoolbook.lowRegs,
        Schoolbook.outputRegs, Schoolbook.registers]; omega),
    hyb, hyv, hyf.1.trans (hzm.trans hum), fun i hi => ?_⟩
  have hd : IsDigit i := by rcases List.mem_append.mp hi with hi | hi <;> exact slice_isDigit _ i hi
  exact (hyf.digit_regs hd fun hm => hdis hm hi).trans (hzin i hi)

/-! ### Limbwise bitwise operations (`3 * d + 4` registers) -/

/-- First `d`-limb operand of `bitwiseCode f d` (preserved). -/
abbrev bitwiseLeft (d : ℕ) : List (Fin (3 * d + 4)) :=
  Schoolbook.registers (r := 3 * d) 0 d (by omega)

/-- Second `d`-limb operand of `bitwiseCode f d` (preserved). -/
abbrev bitwiseRight (d : ℕ) : List (Fin (3 * d + 4)) :=
  Schoolbook.registers (r := 3 * d) d d (by omega)

/-- `d`-limb output slice of `bitwiseCode f d`. -/
abbrev bitwiseOut (d : ℕ) : List (Fin (3 * d + 4)) :=
  Schoolbook.registers (r := 3 * d) (2 * d) d (by omega)

/-- Uniform `d`-limb bitwise operation (`and`, `or`, or `xor`) over `Basis.exact`. -/
def bitwiseCode (f : BinOp) (d : ℕ) : Code .exact (3 * d + 4) :=
  bitwiseAux f (bitwiseLeft d) (bitwiseRight d) (bitwiseOut d)

/-- `bitwiseCode f d` uses only register instructions. -/
theorem bitwiseCode_isRegOnlyCode (f : BinOp) (d : ℕ) : IsRegOnlyCode (bitwiseCode f d) :=
  isRegOnly_bitwiseAux f _ _ _

/-- Execute `bitwiseCode f d` in at most `d` exact instructions for any `Bitwise.Supported f`. -/
theorem bitwiseCode_exec {w : ℕ} {f : BinOp} (hf : Bitwise.Supported f) (d : ℕ)
    (x : Data (3 * d + 4)) (ha : Bounded (radix w) x (bitwiseLeft d))
    (hb : Bounded (radix w) x (bitwiseRight d)) :
    ∃ y, ExecWithin w (bitwiseCode f d) x y d ∧
      Bounded (radix w) y (bitwiseOut d) ∧
      value (radix w) y (bitwiseOut d) =
        f.eval (value (radix w) x (bitwiseLeft d)) (value (radix w) x (bitwiseRight d)) ∧
      y.mem = x.mem ∧ ∀ i ∈ bitwiseLeft d ++ bitwiseRight d, y.regs i = x.regs i := by
  have hdis : List.Disjoint (bitwiseOut d) (bitwiseLeft d ++ bitwiseRight d) :=
    List.disjoint_append_right.mpr
      ⟨slice_disjoint (Or.inr (by omega)), slice_disjoint (Or.inr (by omega))⟩
  obtain ⟨y, hy, hyb, hyv, hym, hyf⟩ := exec_bitwiseAux (w := w) hf (bitwiseLeft d) (bitwiseRight d)
    (bitwiseOut d) (by simp [Schoolbook.registers]) (by simp [Schoolbook.registers])
    (Schoolbook.nodup_registers _ _ _) hdis x ha hb
  exact ⟨y, by unfold bitwiseCode; simpa [Schoolbook.registers] using hy, hyb, hyv, hym,
    fun i hi => hyf i fun h => hdis h hi⟩

/-! ### Variable right shift (`2 * d + 5` registers) -/

/-- `d`-limb input slice of `shiftRightCode d` (preserved). -/
abbrev shrIn (d : ℕ) : List (Fin (2 * d + 5)) :=
  Schoolbook.registers (r := 2 * d + 1) 0 d (by omega)

/-- Physical-word shift-amount register of `shiftRightCode d` (preserved). -/
abbrev shrAmt (d : ℕ) : Fin (2 * d + 5) := ⟨4 + d, by omega⟩

/-- `d`-limb output slice of `shiftRightCode d`. -/
abbrev shrOut (d : ℕ) : List (Fin (2 * d + 5)) :=
  Schoolbook.registers (r := 2 * d + 1) (d + 1) d (by omega)

/-- Uniform runtime-width variable right shift of a `d`-limb integer by a physical word. -/
def shiftRightCode (d : ℕ) : Code .exact (2 * d + 5) :=
  .seq setupCode (.seq (.op (.copy total (shrAmt d))) (shrDispatch (shrIn d) (shrOut d)))

/-- `shiftRightCode d` uses only register instructions. -/
theorem shiftRightCode_isRegOnlyCode (d : ℕ) : IsRegOnlyCode (shiftRightCode d) :=
  ⟨isRegOnly_setupCode, trivial, isRegOnly_shrDispatch _ _⟩

/-- Execute `shiftRightCode d` in at most `4 * d + 10` exact instructions for any `2 ≤ w`. -/
theorem shiftRightCode_exec {w : ℕ} (hw : 2 ≤ w) (d : ℕ) (x : Data (2 * d + 5))
    (ha : Bounded (radix w) x (shrIn d)) (hs : Fits w (x.regs (shrAmt d))) :
    ∃ y, ExecWithin w (shiftRightCode d) x y (4 * d + 10) ∧
      Bounded (radix w) y (shrOut d) ∧
      value (radix w) y (shrOut d) = value (radix w) x (shrIn d) >>> x.regs (shrAmt d) ∧
      y.mem = x.mem ∧ y.regs (shrAmt d) = x.regs (shrAmt d) ∧
      ∀ i ∈ shrIn d, y.regs i = x.regs i := by
  obtain ⟨u, hu, hub, huz, _, hum, huf⟩ := exec_setupCode hw x
  let z := u.set total (u.regs (shrAmt d))
  have hsh : u.regs (shrAmt d) = x.regs (shrAmt d) := huf _ (by simp [IsDigit])
  have hzd : ∀ i, IsDigit i → z.regs i = x.regs i := fun i hi => by
    rw [Data.set_regs, Function.update_of_ne (digit_ne hi).1, huf i hi]
  obtain ⟨y, hy, hyb, hyv, hym, hyf⟩ := exec_shrDispatch hw (shrIn d) (shrOut d)
    (by simp [Schoolbook.registers]) (slice_isDigit _) (slice_isDigit _)
    (Schoolbook.nodup_registers _ _ _) (slice_disjoint (Or.inr (by omega))) z
    (by simp [z, hub]) (by simp [z, huz]) (by simp [z, hsh, hs])
    (fun i hi => hzd i (slice_isDigit _ i hi) ▸ ha i hi)
  rw [value_congr fun i hi => hzd i (slice_isDigit _ i hi)] at hyv
  refine ⟨y, (hu.seq (ExecWithin.copy.seq hy)).mono (by simp [Schoolbook.registers]; omega),
    hyb, by simpa [z, hsh] using hyv,
    hym.trans hum, (hyf _ (by simp [IsDigit]) (slice_not_mem_slot (Or.inl (by omega)))).trans
      (hzd _ (by simp [IsDigit])),
    fun i hi => (hyf i (slice_isDigit _ i hi)
      fun h => slice_disjoint (Or.inr (by omega)) h hi).trans
      (hzd i (slice_isDigit _ i hi))⟩

/-! ### Overflow-checked variable left shift (`2 * d + 6` registers) -/

/-- `d`-limb input slice of `shiftLeftCode d` (preserved). -/
abbrev shlIn (d : ℕ) : List (Fin (2 * d + 6)) :=
  Schoolbook.registers (r := 2 * d + 2) 0 d (by omega)

/-- Physical-word shift-amount register of `shiftLeftCode d` (preserved). -/
abbrev shlAmt (d : ℕ) : Fin (2 * d + 6) := ⟨4 + d, by omega⟩

/-- `d`-limb output slice of `shiftLeftCode d`. -/
abbrev shlOut (d : ℕ) : List (Fin (2 * d + 6)) :=
  Schoolbook.registers (r := 2 * d + 2) (d + 1) d (by omega)

/-- Overflow indicator register (`0` iff `value a <<< sh < radix w ^ d`) of `shiftLeftCode d`. -/
abbrev shlOverflow (d : ℕ) : Fin (2 * d + 6) := ⟨4 + 2 * d + 1, by omega⟩

/-- Uniform runtime-width variable left shift with overflow indicator. -/
def shiftLeftCode (d : ℕ) : Code .exact (2 * d + 6) :=
  .seq setupCode
    (.seq (.seq (.op (.copy total (shlAmt d))) (.op (.const (shlOverflow d) 0)))
      (shlDispatch (shlOverflow d) (shlIn d).reverse [] (shlOut d)))

/-- `shiftLeftCode d` uses only register instructions. -/
theorem shiftLeftCode_isRegOnlyCode (d : ℕ) : IsRegOnlyCode (shiftLeftCode d) :=
  ⟨isRegOnly_setupCode, ⟨trivial, trivial⟩, isRegOnly_shlDispatch _ _ _ _⟩

/-- Execute `shiftLeftCode d` in at most `8 * d + 13` exact instructions for any `2 ≤ w`. -/
theorem shiftLeftCode_exec {w : ℕ} (hw : 2 ≤ w) (d : ℕ) (x : Data (2 * d + 6))
    (ha : Bounded (radix w) x (shlIn d)) (hs : Fits w (x.regs (shlAmt d))) :
    ∃ y, ExecWithin w (shiftLeftCode d) x y (8 * d + 13) ∧
      Bounded (radix w) y (shlOut d) ∧ y.regs (shlOverflow d) ≤ 1 ∧
      (y.regs (shlOverflow d) = 0 ↔
        value (radix w) x (shlIn d) <<< x.regs (shlAmt d) < radix w ^ d) ∧
      (y.regs (shlOverflow d) = 0 →
        value (radix w) y (shlOut d) = value (radix w) x (shlIn d) <<< x.regs (shlAmt d)) ∧
      y.mem = x.mem ∧ y.regs (shlAmt d) = x.regs (shlAmt d) ∧
      ∀ i ∈ shlIn d, y.regs i = x.regs i := by
  obtain ⟨u, hu, hub, huz, _, hum, huf⟩ := exec_setupCode hw x
  let z := (u.set total (u.regs (shlAmt d))).set (shlOverflow d) 0
  have hov_d : IsDigit (shlOverflow d) := by dsimp [IsDigit, shlOverflow]; omega
  have hsh : u.regs (shlAmt d) = x.regs (shlAmt d) := huf _ (by simp [IsDigit])
  have hzd : ∀ i, IsDigit i → i ≠ shlOverflow d → z.regs i = x.regs i := fun i hi hne => by
    rw [Data.set_regs, Function.update_of_ne hne, Data.set_regs,
      Function.update_of_ne (digit_ne hi).1, huf i hi]
  have hov_in : shlOverflow d ∉ (shlIn d).reverse := by
    rw [List.mem_reverse]
    exact slice_not_mem_slot (r := 2 * d + 2) (s := 0) (l := d) (p := 2 * d + 1) (Or.inr (by omega))
  have hov_out : shlOverflow d ∉ shlOut d :=
    slice_not_mem_slot (r := 2 * d + 2) (s := d + 1) (l := d) (p := 2 * d + 1) (by omega)
  obtain ⟨y, hy, hyb, hyov, hyiff, hyval, hym, hyf⟩ := exec_shlDispatch hw (shlOverflow d)
    (shlIn d).reverse [] (shlOut d) (by simp [Schoolbook.registers])
    (fun i hi => slice_isDigit _ i (List.mem_reverse.mp hi)) (by simpa using slice_isDigit _)
    hov_d (by simpa using Schoolbook.nodup_registers _ _ _) (by simpa using hov_out) hov_in
    (by simpa using slice_disjoint (Or.inr (by omega))) z
    (by simp [z, (digit_ne hov_d).2.2.1.symm, hub])
    (by simp [z, (digit_ne hov_d).2.2.2.symm, huz])
    (by simp [z, hsh, hs])
    (fun i hi => hzd i (slice_isDigit _ i (List.mem_reverse.mp hi))
      (fun h => hov_in (h ▸ hi)) ▸ ha i (List.mem_reverse.mp hi)) (by simp [z])
  have hzval : value (radix w) z (shlIn d) = value (radix w) x (shlIn d) :=
    value_congr fun i hi => hzd i (slice_isDigit _ i hi)
      fun h => hov_in (List.mem_reverse.mpr (h ▸ hi))
  simp only [List.reverse_nil, List.nil_append, List.reverse_reverse, List.length_nil, pow_zero,
    one_mul] at hyb hyiff hyval
  rw [hzval] at hyiff hyval
  simp only [Schoolbook.registers, List.length_ofFn, z, Data.set_regs, Function.update_self,
    Function.update_of_ne (digit_ne hov_d).1.symm, hsh, true_and] at hyiff hyval
  refine ⟨y, (hu.seq ((ExecWithin.copy.seq (ExecWithin.const (fits_zero w))).seq hy)).mono
      (by simp [Schoolbook.registers]; omega),
    hyb, hyov, hyiff, hyval, hym.trans hum,
    (hyf _ (by dsimp [IsDigit, shlAmt]; omega)
      (slice_not_mem_slot (r := 2 * d + 2) (s := d + 1) (l := d) (p := d) (hs := by omega)
        (Or.inl (by omega)))
      (by intro h; have := congrArg Fin.val h; dsimp [shlAmt, shlOverflow] at this; omega)).trans
      (hzd _ (by dsimp [IsDigit, shlAmt]; omega)
        (by intro h; have := congrArg Fin.val h; dsimp [shlAmt, shlOverflow] at this; omega)),
    fun i hi => (hyf i (slice_isDigit _ i hi)
      (fun h => slice_disjoint (r := 2 * d + 2) (h₁ := by omega) (Or.inr (by omega)) h hi)
      (fun h => hov_in (List.mem_reverse.mpr (h ▸ hi)))).trans
      (hzd i (slice_isDigit _ i hi) (fun h => hov_in (List.mem_reverse.mpr (h ▸ hi))))⟩

/-! ### Runtime power of two (`d + 6` registers) -/

/-- Exponent input register `k` of `pow2Code d` (preserved). -/
abbrev pow2Exp (d : ℕ) : Fin (d + 6) := ⟨4, by omega⟩

/-- `(d + 1)`-limb output slice holding `2 ^ k` for `pow2Code d`. -/
abbrev pow2Out (d : ℕ) : List (Fin (d + 6)) :=
  Schoolbook.registers (r := d + 2) 1 (d + 1) (by omega)

/-- Uniform runtime-width constructor of the `(d + 1)`-limb representation of `2 ^ k`. -/
def pow2Code (d : ℕ) : Code .exact (d + 6) :=
  .seq setupCode
    (.seq (.seq (.op (.copy total (pow2Exp d))) (.op (.const base 0))) (pow2Aux (pow2Out d)))

/-- `pow2Code d` uses only register instructions. -/
theorem pow2Code_isRegOnlyCode (d : ℕ) : IsRegOnlyCode (pow2Code d) :=
  ⟨isRegOnly_setupCode, ⟨trivial, trivial⟩, isRegOnly_pow2Aux _⟩

/-- Execute `pow2Code d` in at most `6 * d + 13` exact instructions for `2 ≤ w` and
`k ≤ d * (w / 2)` fitting in a physical word. -/
theorem pow2Code_exec {w : ℕ} (hw : 2 ≤ w) (d : ℕ) (x : Data (d + 6))
    (hk : x.regs (pow2Exp d) ≤ d * (w / 2)) (hfit : Fits w (x.regs (pow2Exp d))) :
    ∃ y, ExecWithin w (pow2Code d) x y (6 * d + 13) ∧
      Bounded (radix w) y (pow2Out d) ∧
      value (radix w) y (pow2Out d) = 2 ^ x.regs (pow2Exp d) ∧
      y.mem = x.mem ∧ y.regs (pow2Exp d) = x.regs (pow2Exp d) := by
  obtain ⟨u, hu, _, huz, huc, hum, huf⟩ := exec_setupCode hw x
  let z := (u.set total (u.regs (pow2Exp d))).set base 0
  have hkd : IsDigit (pow2Exp d) := by simp [IsDigit]
  have huk : u.regs (pow2Exp d) = x.regs (pow2Exp d) := huf _ hkd
  obtain ⟨y, hy, hyb, hyv, hym, hyf⟩ := exec_pow2Aux hw (pow2Out d) (slice_isDigit _)
    (Schoolbook.nodup_registers _ _ _) z
    (by rw [Data.set_regs, Function.update_of_ne base_ne_carry.symm, Data.set_regs,
      Function.update_of_ne carry_ne_total, huc])
    (by rw [Data.set_regs, Function.update_of_ne base_ne_zero.symm, Data.set_regs,
      Function.update_of_ne zero_ne_total, huz])
    (Or.inl rfl)
    (fun _ => by
      have hzt : z.regs total = x.regs (pow2Exp d) := by
        rw [Data.set_regs, Function.update_of_ne base_ne_total.symm, Data.set_regs,
          Function.update_self, huk]
      rw [hzt]
      refine ⟨?_, hfit⟩
      simp only [pow2Out, Schoolbook.registers, List.length_ofFn]
      have : 0 < w / 2 := by omega
      nlinarith)
  refine ⟨y, (hu.seq ((ExecWithin.copy.seq (ExecWithin.const (fits_zero w))).seq hy)).mono
      (by simp [Schoolbook.registers]; omega),
    hyb, by simpa [z, huk] using hyv, hym.trans hum,
    (hyf _ hkd (slice_not_mem_slot (r := d + 2) (s := 1) (l := d + 1) (p := 0)
      (Or.inl (by omega)))).trans
      (by rw [Data.set_regs, Function.update_of_ne (digit_ne hkd).2.2.1, Data.set_regs,
        Function.update_of_ne (digit_ne hkd).1, huk])⟩

/-! ### Normalized multiword division and remainder -/

/-- Uniform runtime-width `(m, n)`-limb unsigned division and remainder over `Basis.exact`. -/
def divModCode (m n : ℕ) : Code .exact (divModRegs m n) :=
  .seq setupCode (.seq (.op (.copy (dmOne m n) carry)) (divDispatchCode m n n le_rfl))

/-- `divModCode m n` uses only register instructions. -/
theorem divModCode_isRegOnlyCode (m n : ℕ) : IsRegOnlyCode (divModCode m n) :=
  ⟨isRegOnly_setupCode, trivial, isRegOnly_divDispatchCode m n n le_rfl⟩

/-- Execute `divModCode m n` in at most `divModSteps m n` exact instructions for any `2 ≤ w` and
any nonzero bounded `n`-limb divisor, preserving memory and both operand slices. -/
theorem divModCode_exec {w : ℕ} (hw : 2 ≤ w) (m n : ℕ) (x : Data (divModRegs m n))
    (hu : Bounded (radix w) x (divModDividend m n))
    (hv : Bounded (radix w) x (divModDivisor m n))
    (hv_pos : 0 < value (radix w) x (divModDivisor m n)) :
    ∃ y, ExecWithin w (divModCode m n) x y (divModSteps m n) ∧
      Bounded (radix w) y (divModQuot m n) ∧ Bounded (radix w) y (divModRem m n) ∧
      value (radix w) y (divModQuot m n) =
        value (radix w) x (divModDividend m n) / value (radix w) x (divModDivisor m n) ∧
      value (radix w) y (divModRem m n) =
        value (radix w) x (divModDividend m n) % value (radix w) x (divModDivisor m n) ∧
      y.mem = x.mem ∧ ∀ i ∈ divModDividend m n ++ divModDivisor m n, y.regs i = x.regs i := by
  obtain ⟨u, hu_e, hub, _, huc, hum, huf⟩ := exec_setupCode hw x
  let z := u.set (dmOne m n) (u.regs carry)
  have hzd : ∀ i ∈ divModDividend m n ++ divModDivisor m n, z.regs i = x.regs i := by
    intro i hi
    have bi : 4 ≤ i.val ∧ i.val < 4 + m + n := by
      rcases List.mem_append.mp hi with hi | hi <;> have := Schoolbook.registers_bounds hi <;> omega
    have hne : i ≠ dmOne m n := by
      intro h
      have := congrArg Fin.val h
      dsimp [dmOne] at this
      omega
    simp [z, hne, huf i bi.1]
  have hzu : ∀ i ∈ divModDividend m n, z.regs i = x.regs i := fun i hi =>
    hzd i (List.mem_append_left _ hi)
  have hzv : ∀ i ∈ divModDivisor m n, z.regs i = x.regs i := fun i hi =>
    hzd i (List.mem_append_right _ hi)
  have htake : (divModDivisor m n).take n = divModDivisor m n := by
    simp [divModDivisor, Schoolbook.registers]
  obtain ⟨y, hy, hyq, hyr, hqv, hrv, hym, hyf⟩ := exec_divDispatch hw le_rfl z
    (by
      simp [z, (digit_ne (show IsDigit (dmOne m n) by dsimp [IsDigit, dmOne]; omega)).2.2.1.symm,
        hub])
    (by rw [Data.set_regs, Function.update_self, huc])
    (fun i hi => hzu i hi ▸ hu i hi) (fun i hi => hzv i hi ▸ hv i hi)
    (by rwa [value_congr hzv]) (by rw [htake])
  rw [value_congr hzu, value_congr hzv] at hqv hrv
  refine ⟨y, (hu_e.seq (ExecWithin.copy.seq hy)).mono (by dsimp only [divModSteps]; omega),
    hyq, hyr, hqv, hrv, hym.trans hum, fun i hi => (hyf i hi).trans (hzd i hi)⟩

end Cslib.WordRAM.Multiword.Exact

end

