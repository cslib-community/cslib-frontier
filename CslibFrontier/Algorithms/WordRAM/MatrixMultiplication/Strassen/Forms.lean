/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Strassen.State
import CslibFrontier.Computability.GenericRAM.Signed.Fits
import CslibFrontier.Computability.WordRAM.Record
import CslibFrontier.Computability.WordRAM.Signed.ArrayArithmetic.Exec
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.UpdateSimp
import Mathlib.Tactic.FinCases

/-!
# Strassen quadrant addressing, operand forms, accumulation, and child preparation

Internal execution lemmas for the array and stack primitives beneath each nonleaf Strassen stage:
contiguous quadrant addressing, single-quadrant copying and two-quadrant signed arithmetic forms,
in-place signed accumulation, child-buffer address calculation, seven-word child frame pushes,
and full two-operand child preparation for each of the seven Strassen products.

## Main definitions

* `PushLocal`: register footprint modified by `push`.
* `ChildBuffers`: child quadrant/scratch/depth register invariant produced by `locateChild`.

## Main results

* `exec_quadrant`: contiguous quadrant address calculation.
* `exec_copyForm`, `exec_arithmeticForm`, `exec_form`: uniform execution of operand forms.
* `exec_accumulate`: in-place signed accumulation of a child product into one output quarter.
* `exec_locateChild`, `exec_locateChild_header`, `exec_push`: child buffer derivation and push.
* `exec_prepare`, `exec_prepareChild`: full operand materialization and child-frame push.
-/

public section

namespace Cslib.Algorithms.WordRAM.Strassen

open Cslib.WordRAM Cslib.WordRAM.Signed

/-- Compute one of the four actual contiguous-quadrant pointers, preserving memory and
every register except the chosen low argument and the offset temporary. -/
theorem exec_quadrant {w t : ℕ} (base dst : Fin 64) (x : Data 64)
    (hbt : base ≠ Reg.temporary) (ht : t < 4)
    (hw : Fits w (x.regs base + 4 * x.regs Reg.quarter + 4)) :
    ∃ y, ExecWithin w (quadrant base dst t) x y 3 ∧ y.mem = x.mem ∧
      y.regs dst = x.regs base + t * x.regs Reg.quarter ∧
      ∀ i, i ≠ dst → i ≠ Reg.temporary → y.regs i = x.regs i := by
  have hmul := Nat.mul_le_mul_right (x.regs Reg.quarter) (show t ≤ 3 by omega)
  have hprod : Fits w (t * x.regs Reg.quarter) := by fits [hmul]
  have hsum : Fits w (x.regs base + t * x.regs Reg.quarter) := by fits [hmul]
  unfold quadrant
  by_cases ht0 : t = 0
  · simp only [ht0, ↓reduceIte]
    wram_exec
    wram_simp [ht0, Nat.zero_mul]
    exact fun i hi _ => Data.set_regs_of_ne hi _
  · simp only [ht0, ↓reduceIte]
    wram_exec
    wram_simp
    exact fun i hi htemp => by wram_simp

/-- Copy one real quadrant, including its computed source pointer, argument setup and every
native copy-loop instruction. All high controller fields except the offset temporary survive. -/
theorem exec_copyForm {w q t : ℕ} (base dst : Fin 64) (x : Data 64)
    (hd : 32 ≤ dst.val)
    (hbt : base ≠ Reg.temporary) (hdt : dst ≠ Reg.temporary)
    (hq : x.regs Reg.quarter = q) (ht : t < 4)
    (hw : Fits w (x.regs base + 4 * q + x.regs dst + q + 8))
    (hsep : x.regs base + 4 * q ≤ x.regs dst ∨ x.regs dst + q ≤ x.regs base) :
    ∃ y, ExecWithin w (form base dst t 0 0) x y (7 * q + 9) ∧
      (∀ j < q, y.mem (x.regs dst + j) = x.mem (x.regs base + t * q + j)) ∧
      (∀ a, a < x.regs dst ∨ x.regs dst + q ≤ a → y.mem a = x.mem a) ∧
      ∀ i, 32 ≤ i.val → i ≠ Reg.temporary → y.regs i = x.regs i := by
  have hqfit : Fits w (x.regs base + 4 * x.regs Reg.quarter + 4) := by rw [hq]; fits
  apply WP.exists_execWithin
  simp only [form, ite_true]
  wram_call (exec_quadrant base Reg.copySource x hbt ht hqfit) with s ⟨hsm, hsrc, hsr⟩
  have hhigh (i : Fin 64) (hi : 32 ≤ i.val) (htemp : i ≠ Reg.temporary) :
      s.regs i = x.regs i := hsr i (by intro he; subst i; contradiction) htemp
  have hsq := (hhigh Reg.quarter (by decide) (by decide)).trans hq
  have hsd := hhigh dst hd hdt
  have hss : s.regs Reg.copySource = x.regs base + t * q := by simpa only [hq] using hsrc
  wram_exec [hsq, hsd]
  refine WP.name fun z hz => ?_
  let f : Fin 7 → Fin 64 := Fin.castLE (by decide)
  have hzs : (z.comap f).regs ArrayCopy.src = x.regs base + t * q := by
    simpa +decide [hz, f, Data.comap, Reg.copyTarget, Reg.copyLength,
      Reg.copySource, ArrayCopy.src] using hss
  have hzd : (z.comap f).regs ArrayCopy.dst = x.regs dst := by
    simp +decide [hz, f, Data.comap, Reg.copyTarget, Reg.copyLength, ArrayCopy.dst]
  have hzl : (z.comap f).regs ArrayCopy.len = q := by
    simp [hz, f, Data.comap, Reg.copyLength, ArrayCopy.len]
  wram_call (ArrayCopy.exec_of_separated_or_eq (z.comap f) (by fits)
      (by rw [hzs, hzl]; unfold Fits at hw ⊢; stride_omega)
      (by rw [hzd, hzl]; fits)
      (by rw [hzs, hzd, hzl]; stride_omega)) renamed (Fin.castLE_injective _) with
      y ⟨⟨hum, _, _, _⟩, hframe⟩
  have hym : y.mem = ArrayCopy.copyPrefix x.mem (x.regs base + t * q) (x.regs dst) q := by
    rw [hzs, hzd, hzl] at hum
    have hzm : z.mem = x.mem := by simpa only [hz, Data.set_mem] using hsm
    simpa only [Data.comap_mem, hzm] using hum
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [hzl] using (by omega : 7 * q + 4 + 1 + 1 + 3 ≤ 7 * q + 9)
  · intro j hj
    rw [hym]
    simpa only [Nat.add_assoc] using ArrayCopy.copyPrefix_read (mem := x.mem)
      (src := x.regs base + t * q) (dst := x.regs dst) hj
  · intro a ha
    rw [hym]
    exact ArrayCopy.copyPrefix_outside (by omega)
  · intro i hi htemp
    have hyi : y.regs i = z.regs i := hframe i (fun j hj => by
      have hv := congrArg Fin.val hj; change j.val = i.val at hv; omega)
    apply hyi.trans
    have hi1 : i ≠ Reg.copyTarget := by intro h; subst i; contradiction
    have hi2 : i ≠ Reg.copyLength := by intro h; subst i; contradiction
    simpa only [hz, Data.set, Function.update_of_ne hi1, Function.update_of_ne hi2] using
      hhigh i hi htemp

/-- Materialize a signed sum/difference of two actual matrix quarters in a disjoint buffer,
charging all address multiplication, argument copies and vector instructions. -/
theorem exec_arithmeticForm {w q t₁ t₂ A : ℕ} (base dst : Fin 64) (sign : ℤ)
    (x : Data 64) (u : ℕ → ℤ)
    (hb : 32 ≤ base.val) (hd : 32 ≤ dst.val)
    (hbt : base ≠ Reg.temporary) (hdt : dst ≠ Reg.temporary)
    (hq : x.regs Reg.quarter = q) (ht₁ : t₁ < 4) (ht₂ : t₂ < 4) (hsign : sign ≠ 0)
    (hbound : GenericRAM.Signed.Fits w ((A + A : ℕ) : ℤ))
    (hu : ∀ j < 4 * q, (u j).natAbs ≤ A)
    (hinput : ∀ j < 4 * q, x.mem (x.regs base + j) = encode (u j))
    (hw : Fits (w + 2) (x.regs base + 4 * q + x.regs dst + q + 8))
    (hsep : x.regs base + 4 * q ≤ x.regs dst ∨ x.regs dst + q ≤ x.regs base) :
    ∃ y, ExecWithin (w + 2) (form base dst t₁ t₂ sign) x y (26 * q + 12) ∧
      (∀ j < q, y.mem (x.regs dst + j) = encode
        (if sign < 0 then u (t₁ * q + j) - u (t₂ * q + j)
          else u (t₁ * q + j) + u (t₂ * q + j))) ∧
      (∀ a, a < x.regs dst ∨ x.regs dst + q ≤ a → y.mem a = x.mem a) ∧
      ∀ i, 32 ≤ i.val → i ≠ Reg.temporary → y.regs i = x.regs i := by
  have hqfit : Fits (w + 2) (x.regs base + 4 * x.regs Reg.quarter + 4) := by
    rw [hq]; fits
  have hq₁ : t₁ * q + q ≤ 4 * q := by stride_omega
  have hq₂ : t₂ * q + q ≤ 4 * q := by stride_omega
  apply WP.exists_execWithin
  simp only [form, ite_eq_right hsign]
  wram_call (exec_quadrant base Reg.operandA x hbt ht₁ hqfit) with r ⟨hrmem, hra, hrr⟩
  have hrq : r.regs Reg.quarter = q := by regs_frame
  have hrbase : r.regs base = x.regs base :=
    hrr base (by intro he; subst base; contradiction) hbt
  wram_call (exec_quadrant base Reg.operandB r hbt ht₂
      (by simpa only [hrbase, hrq, hq] using hqfit))
    with s ⟨hsmem, hsb, hsr⟩
  have hsd : s.regs dst = x.regs dst :=
    (hsr dst (by intro he; subst dst; contradiction) hdt).trans
      (hrr dst (by intro he; subst dst; contradiction) hdt)
  have hsa : s.regs Reg.operandA = x.regs base + t₁ * q := by
    rw [hsr Reg.operandA (by decide) (by decide), hra, hq]
  have hsb' : s.regs Reg.operandB = x.regs base + t₂ * q := by simpa only [hrbase, hrq] using hsb
  wram_exec *
  refine WP.name fun z hz => ?_
  let f : Fin 16 → Fin 64 := Fin.castLE (by decide)
  have hza : (z.comap f).regs Signed.ArrayArithmetic.Reg.inputA = x.regs base + t₁ * q := by
    simpa +decide [hz, f, Data.comap, Reg.target, Reg.length, Reg.operandA,
      Signed.ArrayArithmetic.Reg.inputA] using hsa
  have hzb : (z.comap f).regs Signed.ArrayArithmetic.Reg.inputB = x.regs base + t₂ * q := by
    simpa +decide [hz, f, Data.comap, Reg.target, Reg.length, Reg.operandB,
      Signed.ArrayArithmetic.Reg.inputB] using hsb'
  have hzo : (z.comap f).regs Signed.ArrayArithmetic.Reg.output = x.regs dst := by
    simp +decide [hz, f, Data.comap, Reg.target, Reg.length, Signed.ArrayArithmetic.Reg.output]
  have hzl : (z.comap f).regs Signed.ArrayArithmetic.Reg.length = q := by
    simp [hz, f, Data.comap, Reg.length, Signed.ArrayArithmetic.Reg.length]
  have hzm : (z.comap f).mem = x.mem := by
    simpa only [hz, Data.comap_mem, Data.set_mem] using hsmem.trans hrmem
  have hdisj (t : ℕ) (ht : t * q + q ≤ 4 * q) :
      x.regs base + t * q + q ≤ x.regs dst ∨ x.regs dst + q ≤ x.regs base + t * q ∨
        x.regs base + t * q = x.regs dst := by omega
  wram_call (Signed.ArrayArithmetic.exec
      (decide (sign < 0)) (z.comap f) (fun j => u (t₁ * q + j)) (fun j => u (t₂ * q + j))
      hzl hbound (fun _ hj => hu _ (by omega)) (fun _ hj => hu _ (by omega))
      (fun j hj => by rw [hzm, hza, Nat.add_assoc]; exact hinput _ (by omega))
      (fun j hj => by rw [hzm, hzb, Nat.add_assoc]; exact hinput _ (by omega))
      (by rw [hza]; fits [hq₁]) (by rw [hzb]; fits [hq₂]) (by rw [hzo]; fits)
      (by rw [hza, hzo]; exact hdisj t₁ hq₁)
      (by rw [hzb, hzo]; exact hdisj t₂ hq₂)) renamed (Fin.castLE_injective _)
    with y ⟨⟨values, frame, _⟩, hframe⟩
  refine ⟨by omega, fun j hj => by simpa only [hzo, decide_eq_true_eq] using values j hj,
    fun a ha => (frame a (by simpa only [hzo] using ha)).trans (congrFun hzm a),
    fun i hi htemp => ?_⟩
  have hyi : y.regs i = z.regs i :=
    hframe i fun j hj => by have := congrArg Fin.val hj; dsimp [f] at this; omega
  have hit : i ≠ Reg.target := Fin.ne_of_val_ne (by change i.val ≠ 11; omega)
  have hil : i ≠ Reg.length := Fin.ne_of_val_ne (by change i.val ≠ 12; omega)
  exact hyi.trans (by
    wram_simp [hz]
    exact (hsr i (Fin.ne_of_val_ne (by change i.val ≠ 10; omega)) htemp).trans
      (hrr i (Fin.ne_of_val_ne (by change i.val ≠ 9; omega)) htemp))

/-- The actual form code has one uniform bound for copying, addition and subtraction. -/
theorem exec_form {w q t₁ t₂ A : ℕ} (base dst : Fin 64) (sign : ℤ) (x : Data 64) (u : ℕ → ℤ)
    (hb : 32 ≤ base.val) (hd : 32 ≤ dst.val)
    (hbt : base ≠ Reg.temporary) (hdt : dst ≠ Reg.temporary)
    (hq : x.regs Reg.quarter = q) (ht₁ : t₁ < 4) (ht₂ : t₂ < 4)
    (hbound : GenericRAM.Signed.Fits w ((A + A : ℕ) : ℤ))
    (hu : ∀ j < 4 * q, (u j).natAbs ≤ A)
    (hinput : ∀ j < 4 * q, x.mem (x.regs base + j) = encode (u j))
    (hw : Fits (w + 2) (x.regs base + 4 * q + x.regs dst + q + 8))
    (hsep : x.regs base + 4 * q ≤ x.regs dst ∨ x.regs dst + q ≤ x.regs base) :
    ∃ y, ExecWithin (w + 2) (form base dst t₁ t₂ sign) x y (26 * q + 12) ∧
      (∀ j < q, y.mem (x.regs dst + j) = encode
        (if sign = 0 then u (t₁ * q + j) else if sign < 0 then
          u (t₁ * q + j) - u (t₂ * q + j) else u (t₁ * q + j) + u (t₂ * q + j))) ∧
      (∀ a, a < x.regs dst ∨ x.regs dst + q ≤ a → y.mem a = x.mem a) ∧
      ∀ i, 32 ≤ i.val → i ≠ Reg.temporary → y.regs i = x.regs i := by
  by_cases hs : sign = 0
  · obtain ⟨y, hy, values, frame, regs⟩ := exec_copyForm base dst x hd hbt hdt hq ht₁ hw hsep
    have he : ExecWithin (w + 2) (form base dst t₁ t₂ sign) x y (26 * q + 12) := by
      simpa only [form, hs, ite_true] using hy.mono (by omega : 7 * q + 9 ≤ 26 * q + 12)
    refine ⟨y, he, ?_, frame, regs⟩
    intro j hj
    rw [values j hj, Nat.add_assoc, hinput _ (by stride_omega)]
    simp only [hs, ite_true]
  · obtain ⟨y, hy, values, frame, regs⟩ :=
      exec_arithmeticForm base dst sign x u hb hd hbt hdt hq ht₁ ht₂ hs hbound hu hinput hw hsep
    exact ⟨y, hy, by simpa only [ite_eq_right hs] using values, frame, regs⟩

/-- Add/subtract one actual child result in place, charging the selected-quadrant address,
all three argument copies, and the complete signed vector loop. -/
theorem exec_accumulate {w q t A B : ℕ} (subtract : Bool) (x : Data 64) (u v : ℕ → ℤ)
    (hq : x.regs Reg.quarter = q) (ht : t < 4)
    (hbound : GenericRAM.Signed.Fits w ((A + B : ℕ) : ℤ))
    (hu : ∀ j < q, (u j).natAbs ≤ A) (hv : ∀ j < q, (v j).natAbs ≤ B)
    (hout : ∀ j < q, x.mem (x.regs Reg.output + t * q + j) = encode (u j))
    (hprod : ∀ j < q, x.mem (x.regs Reg.product + j) = encode (v j))
    (hw : Fits (w + 2) (x.regs Reg.output + 4 * q + x.regs Reg.product + q + 8))
    (hsep : x.regs Reg.product + q ≤ x.regs Reg.output ∨
      x.regs Reg.output + 4 * q ≤ x.regs Reg.product) :
    ∃ y, ExecWithin (w + 2) (accumulate t subtract) x y (26 * q + 10) ∧
      (∀ j < q, y.mem (x.regs Reg.output + t * q + j) =
        encode (if subtract then u j - v j else u j + v j)) ∧
      (∀ a, a < x.regs Reg.output + t * q ∨ x.regs Reg.output + t * q + q ≤ a →
        y.mem a = x.mem a) ∧
      ∀ i, 32 ≤ i.val → i ≠ Reg.temporary → y.regs i = x.regs i := by
  have hqfit : Fits (w + 2) (x.regs Reg.output + 4 * x.regs Reg.quarter + 4) := by
    rw [hq]; fits
  have hquarter : t * q + q ≤ 4 * q := by stride_omega
  apply WP.exists_execWithin
  unfold accumulate
  wram_call (exec_quadrant Reg.output Reg.operandA x (by decide) ht hqfit) with s ⟨hsm, hsrc, hsr⟩
  have hsa : s.regs Reg.operandA = x.regs Reg.output + t * q := by simpa only [hq] using hsrc
  wram_exec *
  refine WP.name fun z hz => ?_
  let f : Fin 16 → Fin 64 := Fin.castLE (by decide)
  have hza : (z.comap f).regs Signed.ArrayArithmetic.Reg.inputA = x.regs Reg.output + t * q := by
    simpa +decide [hz, f, Data.comap, Reg.operandA, Reg.operandB, Reg.target, Reg.length,
      Signed.ArrayArithmetic.Reg.inputA] using hsa
  have hzb : (z.comap f).regs Signed.ArrayArithmetic.Reg.inputB = x.regs Reg.product := by
    simp +decide [hz, f, Data.comap, Reg.operandB, Reg.target, Reg.length,
      Signed.ArrayArithmetic.Reg.inputB]
  have hzo : (z.comap f).regs Signed.ArrayArithmetic.Reg.output = x.regs Reg.output + t * q := by
    simp +decide [hz, f, Data.comap, Reg.operandB, Reg.target, Reg.length,
      Signed.ArrayArithmetic.Reg.output]
  have hzl : (z.comap f).regs Signed.ArrayArithmetic.Reg.length = q := by
    simp [hz, f, Data.comap, Reg.length, Signed.ArrayArithmetic.Reg.length]
  have hzm : (z.comap f).mem = x.mem := by simpa only [hz, Data.comap_mem, Data.set_mem] using hsm
  wram_call (Signed.ArrayArithmetic.exec subtract (z.comap f) u v hzl hbound hu hv
      (fun j hj => by rw [hzm, hza]; exact hout j hj)
      (fun j hj => by rw [hzm, hzb]; exact hprod j hj)
      (by rw [hza]; fits [hquarter]) (by rw [hzb]; fits) (by rw [hzo]; fits [hquarter])
      (Or.inr (Or.inr (hza.trans hzo.symm))) (by rw [hzb, hzo]; omega))
    renamed (Fin.castLE_injective _)
    with y ⟨⟨values, frame, _⟩, hframe⟩
  refine ⟨by omega, fun j hj => by simpa only [hzo] using values j hj,
    fun a ha => (frame a (by simpa only [hzo] using ha)).trans (congrFun hzm a), ?_⟩
  intro i hi htemp
  have hyi : y.regs i = z.regs i :=
    hframe i fun j hj => by have := congrArg Fin.val hj; dsimp [f] at this; omega
  have hne : i ≠ Reg.operandB ∧ i ≠ Reg.target ∧ i ≠ Reg.length ∧ i ≠ Reg.operandA := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      exact Fin.ne_of_val_ne (by dsimp [Reg.operandB, Reg.target, Reg.length, Reg.operandA]; omega)
  exact hyi.trans (by wram_simp [hz, hne.1, hne.2.1, hne.2.2.1]; exact hsr i hne.2.2.2 htemp)

private def LocateChildLocal (i : Fin 64) : Prop :=
  i = Reg.quarter ∨ i = Reg.formA ∨ i = Reg.formB ∨ i = Reg.product ∨
    i = Reg.childScratch ∨ i = Reg.childDepth

private instance (i : Fin 64) : Decidable (LocateChildLocal i) :=
  inferInstanceAs (Decidable
    (i = Reg.quarter ∨ i = Reg.formA ∨ i = Reg.formB ∨ i = Reg.product ∨
      i = Reg.childScratch ∨ i = Reg.childDepth))

private theorem locateChild_preserves (i : Fin 64) :
    ¬LocateChildLocal i → locateChild.Preserves i := by decide +kernel +revert

/-- Six native arithmetic/copy instructions derive every child buffer and depth. -/
theorem exec_locateChild {w : ℕ} (x : Data 64) (h1 : x.regs Reg.one = 1)
    (h4 : x.regs Reg.four = 4)
    (hw : Fits w (x.regs Reg.scratch + x.regs Reg.size + x.regs Reg.depth + 4)) :
    ∃ y, ExecWithin w locateChild x y 6 ∧ y.mem = x.mem ∧
      y.regs Reg.quarter = x.regs Reg.size / 4 ∧
      y.regs Reg.formA = x.regs Reg.scratch ∧
      y.regs Reg.formB = x.regs Reg.scratch + x.regs Reg.size / 4 ∧
      y.regs Reg.product = x.regs Reg.scratch + 2 * (x.regs Reg.size / 4) ∧
      y.regs Reg.childScratch = x.regs Reg.scratch + 3 * (x.regs Reg.size / 4) ∧
      y.regs Reg.childDepth = x.regs Reg.depth - 1 ∧
      ∀ i, i ≠ Reg.quarter → i ≠ Reg.formA → i ≠ Reg.formB → i ≠ Reg.product →
        i ≠ Reg.childScratch → i ≠ Reg.childDepth → y.regs i = x.regs i := by
  refine WP.exists_execWithin_preserves locateChild_preserves ?_
  wram_exec * [locateChild]
  intro hregs
  wram_simp
  refine ⟨by omega, by omega, fun i h1' h2' h3' h4' h5' h6' => hregs i ?_⟩
  rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> contradiction

/-- Only current frame fields, its pointer, address scratch and dispatch tag change on push. -/
@[expose] def PushLocal (i : Fin 64) : Prop :=
  (32 ≤ i.val ∧ i.val ≤ 39) ∨ i = Reg.address ∨ i = Reg.tag

instance (i : Fin 64) : Decidable (PushLocal i) :=
  inferInstanceAs (Decidable ((32 ≤ i.val ∧ i.val ≤ 39) ∨ i = Reg.address ∨ i = Reg.tag))

private theorem push_preserves (phase : Fin 8) (i : Fin 64) :
    ¬PushLocal i → (push phase.val).Preserves i := by decide +kernel +revert

/-- Push a real child in twenty-six instructions, preserving the old parent fields except
its phase and writing the entire new frame. All child fields come from actual controller words. -/
theorem exec_push {w : ℕ} (phase : Fin 8) (x : Data 64)
    (h1 : x.regs Reg.one = 1) (h7 : x.regs Reg.frameWidth = 7)
    (hw : Fits w (x.regs Reg.frame + 14)) :
    ∃ y, ExecWithin w (push phase.val) x y 26 ∧
      y.regs Reg.frame = x.regs Reg.frame + 7 ∧
      y.regs Reg.inputA = x.regs Reg.formA ∧ y.regs Reg.inputB = x.regs Reg.formB ∧
      y.regs Reg.output = x.regs Reg.product ∧ y.regs Reg.scratch = x.regs Reg.childScratch ∧
      y.regs Reg.depth = x.regs Reg.childDepth ∧ y.regs Reg.size = x.regs Reg.quarter ∧
      y.regs Reg.phase = 0 ∧
      (∀ j : Fin 7, y.mem (y.regs Reg.frame + j.val) = y.regs (field j)) ∧
      y.mem (x.regs Reg.frame + 6) = phase.val ∧
      (∀ a, a < x.regs Reg.frame + 6 ∨ x.regs Reg.frame + 14 ≤ a → y.mem a = x.mem a) ∧
      ∀ i, ¬PushLocal i → y.regs i = x.regs i := by
  have hstore : storeFrame = storeRecord Reg.frame Reg.address Reg.one field := rfl
  refine WP.exists_execWithin_preserves (push_preserves phase) ?_
  unfold push pushArguments
  rw [hstore]
  wram_exec *
  refine WP.of_exec_spec
    (storeRecord_exec Reg.frame Reg.address Reg.one field _
      (by decide) (by decide) (by wram_simp [h1]) (by wram_simp; fits)) ?_
  rintro y ⟨hymem, hymod, _, hyregs⟩
  wram_simp at hymem hymod
  have hfield_ne (j : Fin 7) : field j ≠ Reg.address := by revert j; decide
  have hyframe : y.regs Reg.frame = x.regs Reg.frame + 7 :=
    (hyregs Reg.frame (by decide)).trans (by wram_simp)
  refine ⟨by omega, fun hregs => ⟨hyframe,
    (hyregs Reg.inputA (by decide)).trans (by wram_simp),
    (hyregs Reg.inputB (by decide)).trans (by wram_simp),
    (hyregs Reg.output (by decide)).trans (by wram_simp),
    (hyregs Reg.scratch (by decide)).trans (by wram_simp),
    (hyregs Reg.depth (by decide)).trans (by wram_simp),
    (hyregs Reg.size (by decide)).trans (by wram_simp),
    (hyregs Reg.phase (by decide)).trans (by wram_simp),
    fun j => by rw [hymem, hyframe, writeWords_add_fin, hyregs (field j) (hfield_ne j)],
    by rw [hymod (x.regs Reg.frame + 6) (by simp only [Block.mem_footprint, Block.Owns]; omega),
      Function.update_self],
    fun a ha => by
      rw [hymod a (by simp only [Block.mem_footprint, Block.Owns]; omega)]
      update_simp, hregs⟩⟩

/-- Exact child words computed by the native six-instruction buffer calculation. -/
structure ChildBuffers (p k scratch : ℕ) (x : Data 64) : Prop where
  /-- Runtime quarter length. -/
  quarter_eq : x.regs Reg.quarter = 4 ^ k * p
  /-- Actual first form buffer. -/
  formA_eq : x.regs Reg.formA = scratch
  /-- Actual second form buffer. -/
  formB_eq : x.regs Reg.formB = scratch + 4 ^ k * p
  /-- Actual child output buffer. -/
  product_eq : x.regs Reg.product = scratch + 2 * (4 ^ k * p)
  /-- Remaining scratch begins after the three real buffers. -/
  scratch_eq : x.regs Reg.childScratch = scratch + 3 * (4 ^ k * p)
  /-- Actual child depth. -/
  depth_eq : x.regs Reg.childDepth = k

/-- The low-bank operand kernels preserve every computed child-buffer register. -/
theorem ChildBuffers.of_regs_eq {p k scratch : ℕ} {x y : Data 64}
    (h : ChildBuffers p k scratch x)
    (hr : ∀ i, 50 ≤ i.val → i.val < 56 → y.regs i = x.regs i) :
    ChildBuffers p k scratch y := by regs_frame

/-- The native block derives all child buffer words and preserves the parent header/phase,
using only the original node address envelope for every arithmetic fit. -/
theorem exec_locateChild_header {w p k a b out scratch frames frame : ℕ}
    (x : Data 64) (hx : NodeHeader p (k + 1) a b out scratch frames frame x)
    (hl : NodeLayout p (k + 1) a b out scratch frames frame)
    (haddr : Fits w (addressBound frames frame (k + 1))) :
    ∃ y, ExecWithin w locateChild x y 6 ∧
      NodeHeader p (k + 1) a b out scratch frames frame y ∧
      ChildBuffers p k scratch y ∧ y.mem = x.mem ∧
      ∀ i, i.val < 50 → y.regs i = x.regs i := by
  have hsize : 4 ^ (k + 1) * p = 4 * (4 ^ k * p) := by rw [pow_succ]; ring
  have hq : x.regs Reg.size / 4 = 4 ^ k * p := by rw [hx.size_eq, hsize]; omega
  have hbefore := hl.scratch_before
  obtain ⟨y, hy, hm, hquarter, ha, hb, hp, hs, hd, hr⟩ := exec_locateChild x hx.one_eq hx.four_eq
    (by
      rw [hx.scratch_eq, hx.size_eq, hx.depth_eq]
      exact haddr.of_le (by unfold addressBound; omega))
  have hhigh (i : Fin 64) (hi : i.val < 50) : y.regs i = x.regs i :=
    hr i (by intro he; subst i; contradiction) (by intro he; subst i; contradiction)
      (by intro he; subst i; contradiction) (by intro he; subst i; contradiction)
      (by intro he; subst i; contradiction) (by intro he; subst i; contradiction)
  refine ⟨y, hy, hx.of_regs_eq (fun i _ hi => hhigh i hi), ?_, hm, hhigh⟩
  refine ⟨hquarter.trans hq, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [hx.scratch_eq] using ha
  · simpa only [hx.scratch_eq, hq] using hb
  · simpa only [hx.scratch_eq, hq] using hp
  · simpa only [hx.scratch_eq, hq] using hs
  · simpa only [hx.depth_eq, Nat.add_sub_cancel_right] using hd

/-- Produce two actual operand forms and a complete child frame. Every form, argument,
pointer, store and push instruction is charged, including single-quadrant copies. -/
theorem exec_prepare {w p k A B a b out scratch frames frame a₁ a₂ b₁ b₂ : ℕ}
    (phase : Fin 7) (asign bsign : ℤ) (x : Data 64) (u v : ℕ → ℤ)
    (hx : NodeHeader p (k + 1) a b out scratch frames frame x)
    (hc : ChildBuffers p k scratch x)
    (hl : NodeLayout p (k + 1) a b out scratch frames frame)
    (ha₁ : a₁ < 4) (ha₂ : a₂ < 4) (hb₁ : b₁ < 4) (hb₂ : b₂ < 4)
    (hu : ∀ i < 4 ^ (k + 1) * p, (u i).natAbs ≤ A)
    (hv : ∀ i < 4 ^ (k + 1) * p, (v i).natAbs ≤ B)
    (hleft : ∀ i < 4 ^ (k + 1) * p, x.mem (a + i) = encode (u i))
    (hright : ∀ i < 4 ^ (k + 1) * p, x.mem (b + i) = encode (v i))
    (hmag : GenericRAM.Signed.Fits w (magnitudeBound p A B (k + 1) : ℤ))
    (haddr : Fits (w + 2) (addressBound frames frame (k + 1))) :
    ∃ y, ExecWithin (w + 2)
        (prepare (phase.val + 1) a₁ a₂ asign b₁ b₂ bsign) x y (52 * (4 ^ k * p) + 50) ∧
      NodeReady p k scratch (scratch + 4 ^ k * p) (scratch + 2 * (4 ^ k * p))
        (scratch + 3 * (4 ^ k * p)) frames (frame + 7) y ∧
      (∀ j < 4 ^ k * p, y.mem (scratch + j) = encode
        (if asign = 0 then u (a₁ * (4 ^ k * p) + j) else if asign < 0 then
          u (a₁ * (4 ^ k * p) + j) - u (a₂ * (4 ^ k * p) + j)
          else u (a₁ * (4 ^ k * p) + j) + u (a₂ * (4 ^ k * p) + j))) ∧
      (∀ j < 4 ^ k * p, y.mem (scratch + 4 ^ k * p + j) = encode
        (if bsign = 0 then v (b₁ * (4 ^ k * p) + j) else if bsign < 0 then
          v (b₁ * (4 ^ k * p) + j) - v (b₂ * (4 ^ k * p) + j)
          else v (b₁ * (4 ^ k * p) + j) + v (b₂ * (4 ^ k * p) + j))) ∧
      y.mem (frame + 6) = phase.val + 1 ∧
      ∀ q, (q < scratch ∨ scratch + 2 * (4 ^ k * p) ≤ q) →
        (q < frame + 6 ∨ frame + 14 ≤ q) → y.mem q = x.mem q := by
  let q := 4 ^ k * p
  have hsize : 4 ^ (k + 1) * p = 4 * q := by dsimp [q]; rw [pow_succ]; ring
  have habefore : a + 4 * q ≤ scratch := by simpa only [hsize] using hl.left_before
  have hbbefore : b + 4 * q ≤ scratch := by simpa only [hsize] using hl.right_before
  have hsbefore : scratch + 4 * q ≤ frames := by simpa only [hsize] using hl.scratch_before
  have hfbefore := hl.frames_before
  obtain ⟨hA, hB⟩ := forms_le_magnitudeBound p A B (k + 1)
  have hfitA := hmag.of_natAbs_le ((Int.natAbs_natCast (A + A)).trans_le hA)
  have hfitB := hmag.of_natAbs_le ((Int.natAbs_natCast (B + B)).trans_le hB)
  obtain ⟨s, hs, leftValues, leftFrame, leftRegs⟩ := exec_form Reg.inputA Reg.formA asign x u
    (by decide) (by decide) (by decide) (by decide) hc.quarter_eq ha₁ ha₂ hfitA
    (by simpa only [hsize] using hu)
    (by simpa only [hx.inputA_eq, hsize] using hleft)
    (by rw [hx.inputA_eq, hc.formA_eq]; exact haddr.of_le (by unfold addressBound; omega))
    (Or.inl (by rw [hx.inputA_eq, hc.formA_eq]; exact habefore))
  have hsh : NodeHeader p (k + 1) a b out scratch frames frame s :=
    hx.of_regs_eq (fun i hi hi' => leftRegs i hi (by intro he; subst i; contradiction))
  have hsc : ChildBuffers p k scratch s :=
    hc.of_regs_eq (fun i hi hi' => leftRegs i (by omega) (by intro he; subst i; contradiction))
  have hright' (i : ℕ) (hi : i < 4 * q) : s.mem (s.regs Reg.inputB + i) = encode (v i) := by
    rw [hsh.inputB_eq, leftFrame _ (Or.inl (by rw [hc.formA_eq]; omega))]
    exact hright i (by simpa only [hsize] using hi)
  obtain ⟨r, hr, rightValues, rightFrame, rightRegs⟩ := exec_form Reg.inputB Reg.formB bsign s v
    (by decide) (by decide) (by decide) (by decide) hsc.quarter_eq hb₁ hb₂ hfitB
    (by simpa only [hsize] using hv) hright'
    (by rw [hsh.inputB_eq, hsc.formB_eq]; exact haddr.of_le (by unfold addressBound; omega))
    (Or.inl (by rw [hsh.inputB_eq, hsc.formB_eq]; omega))
  have hrh : NodeHeader p (k + 1) a b out scratch frames frame r :=
    hsh.of_regs_eq (fun i hi hi' => rightRegs i hi (by intro he; subst i; contradiction))
  have hrc : ChildBuffers p k scratch r :=
    hsc.of_regs_eq (fun i hi hi' => rightRegs i (by omega) (by intro he; subst i; contradiction))
  let next : Fin 8 := ⟨phase.val + 1, by omega⟩
  obtain ⟨y, hy, hyf, hya, hyb, hyo, hys, hyd, hysz, hyp, hywords, hyparent,
    hyframe, hyregs⟩ := exec_push next r hrh.one_eq hrh.frameWidth_eq
      (by rw [hrh.frame_eq]; exact haddr.of_le (by unfold addressBound; omega))
  have he : ExecWithin (w + 2)
      (prepare (phase.val + 1) a₁ a₂ asign b₁ b₂ bsign) x y (52 * q + 50) :=
    (hs.seq (hr.seq hy)).mono (by omega)
  have hyframe' : y.regs Reg.frame = frame + 7 := by simpa only [hrh.frame_eq] using hyf
  have hready : NodeReady p k scratch (scratch + q) (scratch + 2 * q) (scratch + 3 * q)
      frames (frame + 7) y := {
    inputA_eq := hya.trans hrc.formA_eq
    inputB_eq := hyb.trans hrc.formB_eq
    output_eq := hyo.trans hrc.product_eq
    scratch_eq := hys.trans hrc.scratch_eq
    modulus_eq := by regs_frame
    depth_eq := hyd.trans hrc.depth_eq
    size_eq := hysz.trans hrc.quarter_eq
    frames_eq := by regs_frame
    frame_eq := hyframe'
    phase_eq := hyp
    active_eq := by regs_frame
    zero_eq := by regs_frame
    one_eq := by regs_frame
    four_eq := by regs_frame
    frameWidth_eq := by regs_frame
    frame_words := by simpa only [hyframe'] using hywords }
  refine ⟨y, he, hready, ?_, ?_, ?_, ?_⟩
  · intro j hj
    rw [hyframe _ (Or.inl (by rw [hrh.frame_eq]; omega)),
      rightFrame _ (Or.inl (by rw [hsc.formB_eq]; change scratch + j < scratch + q; omega))]
    simpa only [hc.formA_eq] using leftValues j hj
  · intro j hj
    rw [hyframe _ (Or.inl (by rw [hrh.frame_eq]; change scratch + q + j < frame + 6; omega))]
    simpa only [hsc.formB_eq] using rightValues j hj
  · simpa only [hrh.frame_eq, next] using hyparent
  · intro d hd hdf
    rw [hyframe _ (by simpa only [hrh.frame_eq] using hdf),
      rightFrame _ (by rw [hsc.formB_eq]; change d < scratch + q ∨ scratch + q + q ≤ d; omega),
      leftFrame _ (by rw [hc.formA_eq]; change d < scratch ∨ scratch + q ≤ d; omega)]

/-- Each static child dispatch produces exactly the operand pair of the existing finite
Strassen recurrence. Its readiness and input meanings follow from the two real form loops
and frame push; no precomputed operand array is assumed. -/
theorem exec_prepareChild {w p k A B a b out scratch frames frame : ℕ}
    (phase : Fin 7) (x : Data 64) (u v : ℕ → ℤ)
    (hx : NodeHeader p (k + 1) a b out scratch frames frame x)
    (hc : ChildBuffers p k scratch x)
    (hl : NodeLayout p (k + 1) a b out scratch frames frame)
    (hu : ∀ i < 4 ^ (k + 1) * p, (u i).natAbs ≤ A)
    (hv : ∀ i < 4 ^ (k + 1) * p, (v i).natAbs ≤ B)
    (hleft : ∀ i < 4 ^ (k + 1) * p, x.mem (a + i) = encode (u i))
    (hright : ∀ i < 4 ^ (k + 1) * p, x.mem (b + i) = encode (v i))
    (hmag : GenericRAM.Signed.Fits w (magnitudeBound p A B (k + 1) : ℤ))
    (haddr : Fits (w + 2) (addressBound frames frame (k + 1))) :
    ∃ y, ExecWithin (w + 2) (prepareChild phase) x y (52 * (4 ^ k * p) + 50) ∧
      NodeReady p k scratch (scratch + 4 ^ k * p) (scratch + 2 * (4 ^ k * p))
        (scratch + 3 * (4 ^ k * p)) frames (frame + 7) y ∧
      (∀ j < 4 ^ k * p, y.mem (scratch + j) = encode
        (Cslib.Algorithms.MatrixMultiplication.Strassen.leftOperand p k u phase j)) ∧
      (∀ j < 4 ^ k * p, y.mem (scratch + 4 ^ k * p + j) = encode
        (Cslib.Algorithms.MatrixMultiplication.Strassen.rightOperand p k v phase j)) ∧
      y.mem (frame + 6) = phase.val + 1 ∧
      ∀ q, (q < scratch ∨ scratch + 2 * (4 ^ k * p) ≤ q) →
        (q < frame + 6 ∨ frame + 14 ≤ q) → y.mem q = x.mem q := by
  have h (ph : Fin 7) (as bs : ℤ) {a₁ a₂ b₁ b₂ : ℕ} (ha₁ : a₁ < 4 := by decide)
      (ha₂ : a₂ < 4 := by decide) (hb₁ : b₁ < 4 := by decide) (hb₂ : b₂ < 4 := by decide) :=
    exec_prepare ph as bs x u v hx hc hl ha₁ ha₂ hb₁ hb₂ hu hv hleft hright hmag haddr
  fin_cases phase <;> simp only [prepareChild]
  all_goals first
    | exact h 0 1 1 | exact h 1 1 0 | exact h 2 0 (-1) | exact h 3 0 (-1) | exact h 4 1 0
    | exact h 5 (-1) 1 | exact h 6 (-1) 1

end Cslib.Algorithms.WordRAM.Strassen
