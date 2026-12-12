/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.MCSP.PermOBDDAndAffineSubspace.Basic
public import CslibFrontier.Computability.WordRAM.Compile
import CslibFrontier.Computability.MCSP.PermOBDDAndAffineSubspace.Bitmask
import CslibFrontier.Computability.MCSP.PermOBDDAndAffineSubspace.LinearJuntaCharacterization
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.Heap
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Tactic.UpdateSimp
import Mathlib.Data.Nat.Bitwise

/-!
# Word-RAM `O((n + 1) * 2 ^ n)` FWHT + `𝔽₂` Pivot Decider for `LinearJuntaDimMCSP`

Constructs and verifies `linearJuntaFWHTCode`, a 20-register Word-RAM program deciding
`LinearJuntaDimMCSP` in `44 * (n + 1) * 2 ^ n + 128` instructions via an offset-unsigned
in-place Fast Walsh–Hadamard Transform (`fwhtCode`) followed by incremental lowest-bit `𝔽₂`
pivot elimination (`pivotCode`) over the nonzero Walsh support.

## Main definitions

* `Cslib.MCSP.linearJuntaFWHTCode`: structured 20-register Word-RAM FWHT + `𝔽₂` pivot decider.

## Main results

* `Cslib.MCSP.linearJuntaFWHTCode_exec`: structured execution bound
  (`≤ 44 * (x.arity + 1) * 2 ^ x.arity + 127`) at word width `w ≥ x.arity + 6`.

## Implementation notes

To avoid signed integers on the unsigned Word-RAM, every stage-`s` FWHT entry is stored shifted by
`+ 2 ^ n`: `(u + v - 2^n)` and `(u + 2^n - v)` stay in `[0, 2 * 2^n]` by `whtStage_bounds`.
All loop invariants (`InitFwhtInv`, `ButterflyInv`, `BlockInv`, `StageInv`, `PivotOuterInv`,
`PivotInnerInv`) are documented `Prop`-valued structures with named fields.
-/

public section

namespace Cslib.MCSP

open Cslib.Circuits.Boolean Cslib.BitString Cslib.WordRAM
open Cslib.MCSP.PermOBDDAndAffineSubspace

namespace FWHTReg

private abbrev rOut : Fin 20 := ⟨0, by omega⟩
private abbrev rZero : Fin 20 := ⟨1, by omega⟩
private abbrev rOne : Fin 20 := ⟨2, by omega⟩
private abbrev rThree : Fin 20 := ⟨3, by omega⟩
private abbrev rN : Fin 20 := ⟨4, by omega⟩
private abbrev rThr : Fin 20 := ⟨5, by omega⟩
private abbrev rTwoN : Fin 20 := ⟨6, by omega⟩
private abbrev rFwhtBase : Fin 20 := ⟨7, by omega⟩
private abbrev rPivBase : Fin 20 := ⟨8, by omega⟩
private abbrev rS : Fin 20 := ⟨9, by omega⟩
private abbrev rStep : Fin 20 := ⟨10, by omega⟩
private abbrev rStride : Fin 20 := ⟨11, by omega⟩
private abbrev rBase : Fin 20 := ⟨12, by omega⟩
private abbrev rP : Fin 20 := ⟨13, by omega⟩
private abbrev rQ : Fin 20 := ⟨14, by omega⟩
private abbrev rK : Fin 20 := ⟨15, by omega⟩
private abbrev rU : Fin 20 := ⟨16, by omega⟩
private abbrev rV : Fin 20 := ⟨17, by omega⟩
private abbrev rTmp1 : Fin 20 := ⟨18, by omega⟩
private abbrev rTmp2 : Fin 20 := ⟨19, by omega⟩

private def fwhtBase (n : ℕ) : ℕ := 2 ^ n + 4
private def pivBase (n : ℕ) : ℕ := 2 * 2 ^ n + 4

attribute [local wram_arith] fwhtBase pivBase

private theorem fwht_fits_bound {n w v : ℕ} (hw : n + 6 ≤ w) (hv : v < 64 * 2 ^ n) :
    Fits w v := by
  have h1 : 64 * 2 ^ n = 2 ^ (n + 6) := by ring
  have h2 : 2 ^ (n + 6) ≤ 2 ^ w := Nat.pow_le_pow_right Nat.two_pos hw
  rw [fits_iff]
  omega

private theorem fwht_val_fits {n w v : ℕ} (hw : n + 6 ≤ w) (hv : v ≤ 5 * 2 ^ n + 4) :
    Fits w v := by
  have h2n : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  exact fwht_fits_bound hw (by omega)

/-- Constant base registers (`1..8`) preserved across all FWHT and pivot phases. -/
private structure FWHTBase (x : MCSP.Instance) (d : Data 20) : Prop where
  zero : d.regs rZero = 0
  one : d.regs rOne = 1
  three : d.regs rThree = 3
  n : d.regs rN = x.arity
  thr : d.regs rThr = x.threshold
  twoN : d.regs rTwoN = 2 ^ x.arity
  fwhtB : d.regs rFwhtBase = fwhtBase x.arity
  pivB : d.regs rPivBase = pivBase x.arity

private theorem FWHTBase.of_regs_eq {x : MCSP.Instance} {d y : Data 20} (hb : FWHTBase x d)
    (h : ∀ i : Fin 20, 1 ≤ i.val → i.val ≤ 8 → y.regs i = d.regs i) : FWHTBase x y where
  zero := (h rZero (by decide) (by decide)).trans hb.zero
  one := (h rOne (by decide) (by decide)).trans hb.one
  three := (h rThree (by decide) (by decide)).trans hb.three
  n := (h rN (by decide) (by decide)).trans hb.n
  thr := (h rThr (by decide) (by decide)).trans hb.thr
  twoN := (h rTwoN (by decide) (by decide)).trans hb.twoN
  fwhtB := (h rFwhtBase (by decide) (by decide)).trans hb.fwhtB
  pivB := (h rPivBase (by decide) (by decide)).trans hb.pivB

private theorem FWHTBase.st {x : MCSP.Instance} {d : Data 20} (hb : FWHTBase x d)
    {r : Fin 20} (hr : r.val = 0 ∨ 8 < r.val) (v : ℕ) : FWHTBase x (d.set r v) :=
  hb.of_regs_eq fun i h1 h2 => by
    have hne : i ≠ r := fun h => absurd h (by omega)
    wram_simp [hne]

private theorem FWHTBase.wr {x : MCSP.Instance} {d : Data 20} (hb : FWHTBase x d) (a v : ℕ) :
    FWHTBase x (d.write a v) :=
  hb.of_regs_eq fun _ _ _ => rfl

private theorem FWHTBase.of_preserves {x : MCSP.Instance} {w T : ℕ} {c : Code .standard 20}
    {d y : Data 20} (hb : FWHTBase x d) (he : ExecWithin w c d y T)
    (hpres : ∀ i : Fin 20, 1 ≤ i.val → i.val ≤ 8 → c.Preserves i) : FWHTBase x y :=
  hb.of_regs_eq fun i h1 h2 => he.regs_eq (hpres i h1 h2)

/-! ### Structured Word-RAM FWHT and `𝔽₂` pivot programs -/

/-- Load parameters and array bases (`10` instructions). -/
private def setupCode : Code .standard 20 := ram[
  rZero ← #0;
  rOne ← #1;
  rThree ← #3;
  rN ← *rOne;
  rTmp1 ← #2;
  rThr ← *rTmp1;
  rTwoN ← rOne <<< rN;
  rTmp1 ← #4;
  rFwhtBase ← rTwoN + rTmp1;
  rPivBase ← rFwhtBase + rTwoN ]

/-- Copy truth table into `fwht[0 .. N - 1]` with offset `+ 2 ^ n`. -/
private def initFwhtBody : Code .standard 20 := ram[
  rTmp1 ← rThree + rK;
  rTmp2 ← *rTmp1;
  rTmp2 ← rTmp2 + rTwoN;
  rTmp1 ← rFwhtBase + rK;
  *rTmp1 ← rTmp2;
  rK ← rK + rOne ]

private def initFwhtCode : Code .standard 20 := ram[
  rK ← #0;
  while rK < rTwoN do [ ⟪initFwhtBody⟫ ] ]

/-- Single offset-unsigned FWHT butterfly (`11` instructions). -/
private def butterflyBody : Code .standard 20 := ram[
  rU ← *rP;
  rV ← *rQ;
  rTmp1 ← rU + rV;
  rTmp1 ← rTmp1 - rTwoN;
  *rP ← rTmp1;
  rTmp1 ← rU + rTwoN;
  rTmp1 ← rTmp1 - rV;
  *rQ ← rTmp1;
  rP ← rP + rOne;
  rQ ← rQ + rOne;
  rK ← rK + rOne ]

/-- Single FWHT block of `rStep` butterflies at offset `rBase`. -/
private def blockBody : Code .standard 20 := ram[
  rP ← rFwhtBase + rBase;
  rQ ← rP + rStep;
  rK ← #0;
  while rK < rStep do [ ⟪butterflyBody⟫ ];
  rBase ← rBase + rStride ]

/-- Single FWHT stage `s = rS` (`rStep = 2 ^ s`). -/
private def stageBody : Code .standard 20 := ram[
  rStride ← rStep + rStep;
  rBase ← #0;
  while rBase < rTwoN do [ ⟪blockBody⟫ ];
  rStep ← rStride;
  rS ← rS + rOne ]

/-- Complete `n`-stage in-place offset-unsigned FWHT. -/
private def fwhtCode : Code .standard 20 := ram[
  rS ← #0;
  rStep ← #1;
  while rS < rN do [ ⟪stageBody⟫ ] ]

/-- Single lowest-bit `𝔽₂` pivot reduction / insertion step at bit `j = rBase` (`rP = 2 ^ j`). -/
private def pivotInnerBody : Code .standard 20 := ram[
  rTmp1 ← rStride &&& rP;
  if rTmp1 = rZero then [
    rBase ← rBase + rOne;
    rP ← rP + rP
  ] else [
    rTmp1 ← rPivBase + rBase;
    rTmp2 ← *rTmp1;
    if rTmp2 = rZero then [
      *rTmp1 ← rStride;
      rStep ← rStep + rOne;
      rBase ← rN
    ] else [
      rStride ← rStride ^^^ rTmp2;
      rBase ← rBase + rOne;
      rP ← rP + rP
    ]
  ] ]

/-- Outer pivot-elimination step for frequency `γ = rS` (`rStep = rank`). -/
private def pivotOuterBody : Code .standard 20 := ram[
  rTmp1 ← rFwhtBase + rS;
  rTmp2 ← *rTmp1;
  if rTmp2 = rTwoN then [
    rS ← rS + rOne
  ] else [
    rStride ← rS;
    rBase ← #0;
    rP ← #1;
    while rBase < rN do [ ⟪pivotInnerBody⟫ ];
    rS ← rS + rOne
  ] ]

/-- Phase 3: compute `𝔽₂` rank of Walsh support and compare against `threshold`. -/
private def pivotCode : Code .standard 20 := ram[
  rS ← #0;
  rStep ← #0;
  while rS < rTwoN do [ ⟪pivotOuterBody⟫ ];
  if rThr < rStep then [ rOut ← rZero ] else [ rOut ← rOne ] ]

/-- Complete `O((n + 1) * 2 ^ n)` FWHT + `𝔽₂` pivot Word-RAM decider for `LinearJuntaDimMCSP`. -/
private def mainCode : Code .standard 20 := ram[
  ⟪setupCode⟫;
  ⟪initFwhtCode⟫;
  ⟪fwhtCode⟫;
  ⟪pivotCode⟫ ]

private theorem preserves_base_initFwhtBody {i : Fin 20} (h1 : 1 ≤ i.val) (h2 : i.val ≤ 8) :
    initFwhtBody.Preserves i := by
  revert i h1 h2
  decide

/-! ### Phase 1 & 2 execution proofs (`setupCode`, `initFwhtCode`, `fwhtCode`) -/

private theorem exec_setupCode (x : MCSP.Instance) {w : ℕ} (hw : x.arity + 6 ≤ w) :
    ∃ y, ExecWithin w setupCode (.init (encodeMCSPWords x)) y 10 ∧
      FWHTBase x y ∧ y.mem = (Data.init (encodeMCSPWords x) : Data 20).mem := by
  obtain ⟨hf0, hf1, hf2, hf3, hf4, hf2n, hff, hfp⟩ :=
    setup_fits_common (n := x.arity) (by omega : x.arity + 4 ≤ w)
  wram_exec [setupCode, init_mem_one x, init_mem_two x, Nat.shiftLeft_eq, one_mul]
  refine ⟨?_, rfl⟩
  exact
    { zero := by wram_simp
      one := by wram_simp
      three := by wram_simp
      n := by wram_simp
      thr := by wram_simp
      twoN := by wram_simp
      fwhtB := by wram_simp [fwhtBase]
      pivB := by
        wram_simp [pivBase]
        omega }

/-- Loop invariant for copying `table[0..k)` into `fwht[0..k)` with offset `+ 2 ^ n`. -/
private structure InitFwhtInv (x : MCSP.Instance) (k : ℕ) (d : Data 20) : Prop where
  k_le : k ≤ 2 ^ x.arity
  base : FWHTBase x d
  rK_eq : d.regs rK = k
  fwht_eq : ∀ u < k, (d.mem (fwhtBase x.arity + u) : ℤ) =
    whtStage x.function 0 u + (2 ^ x.arity : ℤ)
  frame : ∀ a, ¬(fwhtBase x.arity ≤ a ∧ a < fwhtBase x.arity + k) →
    d.mem a = (Data.init (encodeMCSPWords x) : Data 20).mem a

private theorem exec_initFwhtCode (x : MCSP.Instance) {w : ℕ} (hw : x.arity + 6 ≤ w)
    {d0 : Data 20} (hb : FWHTBase x d0)
    (hmem : d0.mem = (Data.init (encodeMCSPWords x) : Data 20).mem) :
    ∃ y, ExecWithin w initFwhtCode d0 y (8 * 2 ^ x.arity + 3) ∧
      FWHTBase x y ∧
      (∀ u < 2 ^ x.arity, (y.mem (fwhtBase x.arity + u) : ℤ) =
        whtStage x.function 0 u + (2 ^ x.arity : ℤ)) ∧
      (∀ j < x.arity, y.mem (pivBase x.arity + j) = 0) := by
  have h2n : 1 ≤ 2 ^ x.arity := Nat.one_le_two_pow
  set N := 2 ^ x.arity
  let d1 := d0.set rK 0
  have hd1_rK : d1.regs rK = 0 := by wram_simp [d1]
  have hd1_I : InitFwhtInv x 0 d1 :=
    { k_le := Nat.zero_le N
      base := hb.st (Or.inr (by decide)) _
      rK_eq := hd1_rK
      fwht_eq := fun _ h => by omega
      frame := fun a _ => hmem ▸ rfl }
  obtain ⟨z, hloop, hzI, _⟩ :
      ∃ z, ExecWithin w (.loop (.lt rK rTwoN) initFwhtBody) d1 z
        ((N - 0) * (6 + 2) + 2) ∧ InitFwhtInv x N z ∧ z.regs rK = N := by
    rw [← hd1_rK]
    apply ExecWithin.loop_count (index := rK) (limit := rTwoN) (N := N) (T := 6) (InitFwhtInv x)
    · exact fun _ hy => hy.base.twoN
    · intro y hy hlt
      set k := y.regs rK
      have hk_lt : k < N := hlt
      have htab : y.mem (3 + y.regs rK) = (x.table ⟨k, hk_lt⟩).toNat := by
        rw [hy.frame (3 + y.regs rK) (by wram_omega)]
        exact init_mem_table x hk_lt
      have hf_3k : Fits w (3 + k) := fwht_val_fits hw (by omega)
      have hf_val : Fits w ((x.table ⟨k, hk_lt⟩).toNat + N) := by
        have : (x.table ⟨k, hk_lt⟩).toNat ≤ 1 := by cases x.table ⟨k, hk_lt⟩ <;> decide
        exact fwht_val_fits hw (by omega)
      have hf_fw : Fits w (fwhtBase x.arity + k) := fwht_val_fits hw (by wram_omega)
      have hf_k1 : Fits w (k + 1) := fwht_val_fits hw (by omega)
      refine (WP.mono' (Q := fun z t => t ≤ 6 ∧ z.regs rK = k + 1 ∧
          (∀ u < k + 1, (z.mem (fwhtBase x.arity + u) : ℤ) = whtStage x.function 0 u + (N : ℤ)) ∧
          (∀ a, ¬(fwhtBase x.arity ≤ a ∧ a < fwhtBase x.arity + (k + 1)) →
            z.mem a = (Data.init (encodeMCSPWords x) : Data 20).mem a)) ?_
        (fun z t he ⟨ht, hK, hFw, hFr⟩ =>
          ⟨ht,
            { k_le := by omega
              base := FWHTBase.of_preserves hy.base he (fun _ => preserves_base_initFwhtBody)
              rK_eq := hK
              fwht_eq := hFw
              frame := hFr }, hK⟩)).exists_execWithin
      wram_exec [initFwhtBody, hy.base.three, hy.base.twoN, hy.base.fwhtB, hy.base.one,
        hy.rK_eq, htab]
      refine ⟨by wram_simp [k], ?_, ?_⟩
      · intro u hu
        by_cases huk : u = k
        · subst huk
          update_simp
          rw [whtStage_zero, function_decodeBit x hk_lt]
          have htab' : y.mem (3 + k) = (x.table ⟨k, hk_lt⟩).toNat := htab
          rw [htab']
          push_cast
          rfl
        · update_simp
          exact hy.fwht_eq u (by omega)
      · intro a ha
        update_simp
        exact hy.frame a (by omega)
    · omega
    · simpa only [hd1_rK] using hd1_I
  have hrun : ExecWithin w initFwhtCode d0 z (8 * 2 ^ x.arity + 3) :=
    ((ExecWithin.const (fits_zero w)).seq hloop).mono (by
      dsimp only [N]
      omega)
  refine ⟨z, hrun, hzI.base, hzI.fwht_eq, fun j hj => ?_⟩
  rw [hzI.frame (pivBase x.arity + j) (by wram_omega)]
  exact init_mem_of_ge x (by wram_omega)

/-- Loop invariant for `butterflyBody` inside block `b` of stage `s`. -/
private structure ButterflyInv (x : MCSP.Instance) (s b k : ℕ) (m : Data 20) : Prop where
  k_le : k ≤ 2 ^ s
  base : FWHTBase x m
  rS_eq : m.regs rS = s
  rStep_eq : m.regs rStep = 2 ^ s
  rStride_eq : m.regs rStride = 2 ^ (s + 1)
  rBase_eq : m.regs rBase = b * 2 ^ (s + 1)
  rP_eq : m.regs rP = fwhtBase x.arity + b * 2 ^ (s + 1) + k
  rQ_eq : m.regs rQ = fwhtBase x.arity + b * 2 ^ (s + 1) + 2 ^ s + k
  rK_eq : m.regs rK = k
  fwht_eq : ∀ u < 2 ^ x.arity, (m.mem (fwhtBase x.arity + u) : ℤ) =
    (if u < b * 2 ^ (s + 1) ∨ (b * 2 ^ (s + 1) ≤ u ∧ u < b * 2 ^ (s + 1) + k) ∨
        (b * 2 ^ (s + 1) + 2 ^ s ≤ u ∧ u < b * 2 ^ (s + 1) + 2 ^ s + k)
      then whtStage x.function (s + 1) u
      else whtStage x.function s u) + (2 ^ x.arity : ℤ)
  piv_zero : ∀ j < x.arity, m.mem (pivBase x.arity + j) = 0

private theorem exec_butterflyBody (x : MCSP.Instance) {w s b k : ℕ}
    (hw : x.arity + 6 ≤ w) (hs : s < x.arity)
    (hbase : b * 2 ^ (s + 1) + 2 ^ (s + 1) ≤ 2 ^ x.arity) (hk : k < 2 ^ s)
    {m : Data 20} (hm : ButterflyInv x s b k m) :
    ∃ z, ExecWithin w butterflyBody m z 11 ∧ ButterflyInv x s b (k + 1) z ∧ z.regs rK = k + 1 := by
  have h2n : 1 ≤ 2 ^ x.arity := Nat.one_le_two_pow
  have hstep_pos : 1 ≤ 2 ^ s := Nat.one_le_two_pow
  have hstride_eq : 2 ^ (s + 1) = 2 ^ s + 2 ^ s := (pow_succ' 2 s).trans (two_mul _)
  have hstride_le : 2 ^ (s + 1) ≤ 2 ^ x.arity := Nat.pow_le_pow_right Nat.two_pos (by omega)
  set p := b * 2 ^ (s + 1) + k
  set q := b * 2 ^ (s + 1) + 2 ^ s + k
  have hq_eq : q = p + 2 ^ s := by omega
  have hp_bit : p.testBit s = false := by
    have hp_rew : p = k + (2 * b) * 2 ^ s := by
      dsimp only [p]
      ring
    have hdiv2 : p / 2 ^ s = 2 * b := by
      rw [hp_rew, Nat.add_mul_div_right _ _ hstep_pos, Nat.div_eq_of_lt hk, Nat.zero_add]
    rw [Nat.testBit_eq_decide_div_mod_eq, hdiv2]
    simp
  set P : ℕ → ℕ → Prop := fun m u =>
    u < b * 2 ^ (s + 1) ∨ (b * 2 ^ (s + 1) ≤ u ∧ u < b * 2 ^ (s + 1) + m) ∨
      (b * 2 ^ (s + 1) + 2 ^ s ≤ u ∧ u < b * 2 ^ (s + 1) + 2 ^ s + m)
  set uVal := m.mem (fwhtBase x.arity + p)
  set vVal := m.mem (fwhtBase x.arity + q)
  have hcastN : (2 ^ x.arity : ℤ) = ((2 ^ x.arity : ℕ) : ℤ) := by norm_cast
  have hnot_p : ¬P k p := by
    dsimp only [P, p]
    omega
  have hnot_q : ¬P k q := by
    dsimp only [P, q]
    omega
  have hread_p : (uVal : ℤ) = whtStage x.function s p + ((2 ^ x.arity : ℕ) : ℤ) := by
    have h := hm.fwht_eq p (by omega)
    rw [ite_eq_right hnot_p, hcastN] at h
    exact h
  have hread_q : (vVal : ℤ) = whtStage x.function s q + ((2 ^ x.arity : ℕ) : ℤ) := by
    have h := hm.fwht_eq q (by omega)
    rw [ite_eq_right hnot_q, hcastN] at h
    exact h
  -- Check non-negativity and fit bounds of shifted sum/difference `(u + v - N)` and `(u + N - v)`.
  have hbp := whtStage_bounds x.function (u := p) (s := s) (by omega)
  have hbq := whtStage_bounds x.function (u := q) (s := s) (by omega)
  have hstep_le_half : 2 * (2 ^ s : ℤ) ≤ ((2 ^ x.arity : ℕ) : ℤ) := by
    exact_mod_cast (by omega : 2 * 2 ^ s ≤ 2 ^ x.arity)
  have hu_bnd : uVal ≤ 2 * 2 ^ x.arity := by omega
  have hv_bnd : vVal ≤ 2 * 2 ^ x.arity := by omega
  have huv_ge : 2 ^ x.arity ≤ uVal + vVal := by omega
  have hv_le : vVal ≤ uVal + 2 ^ x.arity := by omega
  have hf_uv : Fits w (uVal + vVal) := fwht_val_fits hw (by omega)
  have hf_uvN : Fits w (uVal + vVal - 2 ^ x.arity) := fwht_val_fits hw (by omega)
  have hf_uN : Fits w (uVal + 2 ^ x.arity) := fwht_val_fits hw (by omega)
  have hf_uNv : Fits w (uVal + 2 ^ x.arity - vVal) := fwht_val_fits hw (by omega)
  have hf_p1 : Fits w (fwhtBase x.arity + p + 1) := fwht_val_fits hw (by wram_omega)
  have hf_q1 : Fits w (fwhtBase x.arity + q + 1) := fwht_val_fits hw (by wram_omega)
  have hf_k1 : Fits w (k + 1) := fwht_val_fits hw (by omega)
  have hmP' : m.regs rP = fwhtBase x.arity + p := by
    have := hm.rP_eq
    omega
  have hmQ' : m.regs rQ = fwhtBase x.arity + q := by
    have := hm.rQ_eq
    omega
  wram_exec [butterflyBody, hm.base.twoN, hm.base.one, hmP', hmQ', hm.rK_eq]
  refine ⟨{
    k_le := by omega
    base := by repeat (first | exact hm.base | apply FWHTBase.wr | apply FWHTBase.st _ (by decide))
    rS_eq := by wram_simp [hm.rS_eq]
    rStep_eq := by wram_simp [hm.rStep_eq]
    rStride_eq := by wram_simp [hm.rStride_eq]
    rBase_eq := by wram_simp [hm.rBase_eq]
    rP_eq := by
      wram_simp [p]
      omega
    rQ_eq := by
      wram_simp [q]
      omega
    rK_eq := by wram_simp
    fwht_eq := ?_
    piv_zero := ?_ }, by wram_simp⟩
  · intro u hu
    by_cases huq : u = q
    · subst huq
      update_simp
      have hcast : ((uVal + 2 ^ x.arity - vVal : ℕ) : ℤ) =
          (uVal : ℤ) + ((2 ^ x.arity : ℕ) : ℤ) - (vVal : ℤ) := by omega
      change ((uVal + 2 ^ x.arity - vVal : ℕ) : ℤ) = _
      rw [hcast, hread_p, hread_q, hq_eq, whtStage_succ_true x.function hs hp_bit, ← hcastN]
      ring
    · by_cases hup : u = p
      · subst hup
        update_simp
        have hcast : ((uVal + vVal - 2 ^ x.arity : ℕ) : ℤ) =
            (uVal : ℤ) + (vVal : ℤ) - ((2 ^ x.arity : ℕ) : ℤ) := by omega
        change ((uVal + vVal - 2 ^ x.arity : ℕ) : ℤ) = _
        rw [hcast, hread_p, hread_q, hq_eq, whtStage_succ_false x.function hs hp_bit, ← hcastN]
        ring
      · update_simp
        rw [hm.fwht_eq u hu]
        have hiff : P k u ↔ P (k + 1) u := by
          dsimp only [P, p, q] at hup huq ⊢
          omega
        change (if P k u then _ else _) + _ = (if P (k + 1) u then _ else _) + _
        simp only [hiff]
  · intro j hj
    update_simp
    exact hm.piv_zero j hj

/-- Loop invariant for `blockBody` scanning blocks `0..b` of stage `s`. -/
private structure BlockInv (x : MCSP.Instance) (s b : ℕ) (d : Data 20) : Prop where
  b_le : b ≤ 2 ^ (x.arity - 1 - s)
  base : FWHTBase x d
  rS_eq : d.regs rS = s
  rStep_eq : d.regs rStep = 2 ^ s
  rStride_eq : d.regs rStride = 2 ^ (s + 1)
  rBase_eq : d.regs rBase = b * 2 ^ (s + 1)
  fwht_eq : ∀ u < 2 ^ x.arity, (d.mem (fwhtBase x.arity + u) : ℤ) =
    (if u < b * 2 ^ (s + 1) then whtStage x.function (s + 1) u
      else whtStage x.function s u) + (2 ^ x.arity : ℤ)
  piv_zero : ∀ j < x.arity, d.mem (pivBase x.arity + j) = 0

private theorem exec_blockBody (x : MCSP.Instance) {w s b : ℕ}
    (hw : x.arity + 6 ≤ w) (hs : s < x.arity)
    (hbase : b * 2 ^ (s + 1) + 2 ^ (s + 1) ≤ 2 ^ x.arity)
    {d : Data 20} (hd : BlockInv x s b d) (hb1 : b + 1 ≤ 2 ^ (x.arity - 1 - s)) :
    ∃ d', ExecWithin w blockBody d d' (13 * 2 ^ s + 6) ∧ BlockInv x s (b + 1) d' := by
  have hstride_eq : 2 ^ (s + 1) = 2 ^ s + 2 ^ s := (pow_succ' 2 s).trans (two_mul _)
  have hf0 : Fits w 0 := fits_zero w
  have hf_p0 : Fits w (fwhtBase x.arity + b * 2 ^ (s + 1)) := fwht_val_fits hw (by wram_omega)
  have hf_q0 : Fits w (fwhtBase x.arity + b * 2 ^ (s + 1) + 2 ^ s) :=
    fwht_val_fits hw (by wram_omega)
  have hf_bnext : Fits w (b * 2 ^ (s + 1) + 2 ^ (s + 1)) := fwht_val_fits hw (by omega)
  unfold blockBody
  refine (WP.seq ?_).exists_execWithin
  wram_exec [hd.base.fwhtB, hd.rBase_eq, hd.rStep_eq]
  refine WP.name fun d3 hd3 => ?_
  have hd3_rK : d3.regs rK = 0 := hd3 ▸ (by wram_simp)
  have hd3_I : ButterflyInv x s b 0 d3 := by
    subst hd3
    exact
      { k_le := Nat.zero_le _
        base := by repeat (first | exact hd.base | apply FWHTBase.st _ (by decide))
        rS_eq := by wram_simp [hd.rS_eq]
        rStep_eq := by wram_simp [hd.rStep_eq]
        rStride_eq := by wram_simp [hd.rStride_eq]
        rBase_eq := by wram_simp [hd.rBase_eq]
        rP_eq := by wram_simp
        rQ_eq := by wram_simp
        rK_eq := by wram_simp
        fwht_eq := fun u hu => by
          simp only [Data.set_mem, Nat.add_zero]
          rw [hd.fwht_eq u hu]
          split_ifs <;> first | rfl | omega
        piv_zero := hd.piv_zero }
  have hbut_loop : ∃ z2, ExecWithin w (.loop (.lt rK rStep) butterflyBody) d3 z2
      ((2 ^ s - 0) * (11 + 2) + 2) ∧ ButterflyInv x s b (2 ^ s) z2 ∧ z2.regs rK = 2 ^ s := by
    rw [← hd3_rK]
    apply ExecWithin.loop_count (index := rK) (limit := rStep) (N := 2 ^ s) (T := 11)
      (ButterflyInv x s b)
    · exact fun _ hm => hm.rStep_eq
    · exact fun _ hm hklt => exec_butterflyBody x hw hs hbase hklt hm
    · rw [hd3_rK]
      exact Nat.zero_le _
    · simpa only [hd3_rK] using hd3_I
  wram_call hbut_loop with z2 ⟨hz2I, _⟩
  wram_exec [hz2I.rBase_eq, hz2I.rStride_eq]
  refine
    { b_le := hb1
      base := by repeat (first | exact hz2I.base | apply FWHTBase.st _ (by decide))
      rS_eq := by wram_simp [hz2I.rS_eq]
      rStep_eq := by wram_simp [hz2I.rStep_eq]
      rStride_eq := by wram_simp [hz2I.rStride_eq]
      rBase_eq := by wram_simp [Nat.succ_mul]
      fwht_eq := ?_
      piv_zero := hz2I.piv_zero }
  intro u hu
  simp only [Data.set_mem]
  rw [hz2I.fwht_eq u hu]
  have hiff : (u < b * 2 ^ (s + 1) ∨ (b * 2 ^ (s + 1) ≤ u ∧ u < b * 2 ^ (s + 1) + 2 ^ s) ∨
      (b * 2 ^ (s + 1) + 2 ^ s ≤ u ∧ u < b * 2 ^ (s + 1) + 2 ^ s + 2 ^ s)) ↔
      u < (b + 1) * 2 ^ (s + 1) := by
    rw [Nat.succ_mul]
    omega
  simp only [hiff]

/-- Outer stage loop invariant for `fwhtCode` at stage `s ≤ x.arity`. -/
private structure StageInv (x : MCSP.Instance) (s : ℕ) (d : Data 20) : Prop where
  s_le : s ≤ x.arity
  base : FWHTBase x d
  rS_eq : d.regs rS = s
  rStep_eq : d.regs rStep = 2 ^ s
  fwht_eq : ∀ u < 2 ^ x.arity, (d.mem (fwhtBase x.arity + u) : ℤ) =
    whtStage x.function s u + (2 ^ x.arity : ℤ)
  piv_zero : ∀ j < x.arity, d.mem (pivBase x.arity + j) = 0

private theorem exec_stageBody (x : MCSP.Instance) {w s : ℕ}
    (hw : x.arity + 6 ≤ w) (hs : s < x.arity)
    {y : Data 20} (hy : StageInv x s y) :
    ∃ z, ExecWithin w stageBody y z (12 * 2 ^ x.arity + 10) ∧
      StageInv x (s + 1) z ∧ z.regs rS = s + 1 := by
  have h2n : 1 ≤ 2 ^ x.arity := Nat.one_le_two_pow
  have hstep_pos : 1 ≤ 2 ^ s := Nat.one_le_two_pow
  have hstride_add : 2 ^ s + 2 ^ s = 2 ^ (s + 1) := (two_mul _).symm.trans (pow_succ' 2 s).symm
  have hstride_le : 2 ^ (s + 1) ≤ 2 ^ x.arity := Nat.pow_le_pow_right Nat.two_pos (by omega)
  let numB := 2 ^ (x.arity - 1 - s)
  have hnum_blocks : 2 ^ x.arity = numB * 2 ^ (s + 1) := by
    dsimp only [numB]
    have hexp : x.arity - 1 - s + (s + 1) = x.arity := by omega
    rw [← pow_add, hexp]
  have hnumB_step : numB * 2 ^ s * 2 = 2 ^ x.arity := by
    have h1 : 2 ^ (s + 1) = 2 ^ s * 2 := by rw [pow_succ]
    rw [hnum_blocks, h1, mul_assoc]
  have hnumB_le : numB * 2 ≤ 2 ^ x.arity := by
    have := Nat.mul_le_mul_left numB hstep_pos
    omega
  have hf0 : Fits w 0 := fits_zero w
  have hf_stride : Fits w (2 ^ (s + 1)) := fwht_val_fits hw (by omega)
  have hf_s1 : Fits w (s + 1) := by
    have hn2 : x.arity ≤ 2 ^ x.arity := Nat.lt_two_pow_self.le
    exact fwht_val_fits hw (by omega)
  unfold stageBody
  refine (WP.seq ?_).exists_execWithin
  wram_exec [hy.rStep_eq, hstride_add]
  refine WP.name fun d2 hd2 => ?_
  have hd2_I : BlockInv x s 0 d2 := by
    subst hd2
    exact
      { b_le := Nat.zero_le _
        base := by repeat (first | exact hy.base | apply FWHTBase.st _ (by decide))
        rS_eq := by wram_simp [hy.rS_eq]
        rStep_eq := by wram_simp [hy.rStep_eq]
        rStride_eq := by wram_simp
        rBase_eq := by wram_simp [Nat.zero_mul]
        fwht_eq := fun u hu => by
          simpa only [Data.set_mem, Nat.zero_mul, Nat.not_lt_zero, ↓reduceIte] using hy.fwht_eq u hu
        piv_zero := hy.piv_zero }
  -- Run `blockBody` over all `numB = 2 ^ (n - 1 - s)` blocks of stride `2 ^ (s + 1)`.
  have hblk_loop : ∃ z1, ExecWithin w (.loop (.lt rBase rTwoN) blockBody) d2 z1
      (numB * ((13 * 2 ^ s + 6) + 2) + 2) ∧ BlockInv x s numB z1 := by
    have hinv := ExecWithin.loop_invariant_state (w := w) (T := 13 * 2 ^ s + 6)
      (cond := .lt rBase rTwoN) (body := blockBody) (BlockInv x s) (fun b => numB - b)
      (s := 0) (x := d2) (by
        intro b d hIb hcond
        have hb_lt : b < numB := by
          simp only [Cond.holds_lt, hIb.rBase_eq, hIb.base.twoN] at hcond
          by_contra hge
          have hmul : numB * 2 ^ (s + 1) ≤ b * 2 ^ (s + 1) :=
            Nat.mul_le_mul_right _ (by omega)
          linarith
        have hbase_lt : b * 2 ^ (s + 1) + 2 ^ (s + 1) ≤ 2 ^ x.arity := by
          have h1 : (b + 1) * 2 ^ (s + 1) ≤ numB * 2 ^ (s + 1) :=
            Nat.mul_le_mul_right _ (by omega)
          linarith [Nat.succ_mul b (2 ^ (s + 1))]
        obtain ⟨d', he', hIb'⟩ := exec_blockBody x hw hs hbase_lt hIb (by omega)
        exact ⟨b + 1, d', he', hIb', by omega⟩) hd2_I
    obtain ⟨bEnd, z1, he_blk, hIbEnd, hexit_blk⟩ := hinv
    have hbEnd_eq : bEnd = numB := by
      have hle := hIbEnd.b_le
      simp only [Cond.holds_lt, hIbEnd.rBase_eq, hIbEnd.base.twoN] at hexit_blk
      by_contra hne
      have hmul : (bEnd + 1) * 2 ^ (s + 1) ≤ numB * 2 ^ (s + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      linarith [Nat.succ_mul bEnd (2 ^ (s + 1))]
    subst hbEnd_eq
    exact ⟨z1, by simpa only [Nat.sub_zero] using he_blk, hIbEnd⟩
  wram_call hblk_loop with z1 hz1I
  have hcost_blk : numB * (13 * 2 ^ s + 6 + 2) + 2 ≤ 12 * 2 ^ x.arity + 2 := by
    have hexp : 2 * (numB * (13 * 2 ^ s + 6 + 2)) =
        13 * (numB * 2 ^ s * 2) + 8 * (numB * 2) := by ring
    omega
  wram_exec [hz1I.rStride_eq, hz1I.rS_eq, hz1I.base.one]
  refine ⟨{
    s_le := by omega
    base := by repeat (first | exact hz1I.base | apply FWHTBase.st _ (by decide))
    rS_eq := by wram_simp
    rStep_eq := by wram_simp
    fwht_eq := fun u hu => by
      simp only [Data.set_mem]
      rw [hz1I.fwht_eq u hu, ← hnum_blocks]
      simp only [hu, ↓reduceIte]
    piv_zero := hz1I.piv_zero }, by wram_simp⟩

private theorem exec_fwhtCode (x : MCSP.Instance) {w : ℕ} (hw : x.arity + 6 ≤ w)
    {d0 : Data 20} (hb : FWHTBase x d0)
    (hfw0 : ∀ u < 2 ^ x.arity, (d0.mem (fwhtBase x.arity + u) : ℤ) =
      whtStage x.function 0 u + (2 ^ x.arity : ℤ))
    (hpiv0 : ∀ j < x.arity, d0.mem (pivBase x.arity + j) = 0) :
    ∃ y, ExecWithin w fwhtCode d0 y (12 * x.arity * 2 ^ x.arity + 12 * x.arity + 4) ∧
      FWHTBase x y ∧
      (∀ u < 2 ^ x.arity, (y.mem (fwhtBase x.arity + u) : ℤ) =
        wht x.function (decodeBit x.arity u) + (2 ^ x.arity : ℤ)) ∧
      (∀ j < x.arity, y.mem (pivBase x.arity + j) = 0) := by
  have h2n : 1 ≤ 2 ^ x.arity := Nat.one_le_two_pow
  have hf0 : Fits w 0 := fits_zero w
  have hf1 : Fits w 1 := fwht_fits_bound hw (by omega)
  let d1 := (d0.set rS 0).set rStep 1
  have hd1_rS : d1.regs rS = 0 := by wram_simp [d1]
  have hd1_I : StageInv x 0 d1 :=
    { s_le := Nat.zero_le _
      base := (hb.st (Or.inr (by decide)) _).st (Or.inr (by decide)) _
      rS_eq := hd1_rS
      rStep_eq := by wram_simp [d1, Nat.pow_zero]
      fwht_eq := hfw0
      piv_zero := hpiv0 }
  obtain ⟨z, hstage_loop, hzI, _⟩ :
      ∃ z, ExecWithin w (.loop (.lt rS rN) stageBody) d1 z
        ((x.arity - 0) * ((12 * 2 ^ x.arity + 10) + 2) + 2) ∧
        StageInv x x.arity z ∧ z.regs rS = x.arity := by
    rw [← hd1_rS]
    apply ExecWithin.loop_count (index := rS) (limit := rN) (N := x.arity)
      (T := 12 * 2 ^ x.arity + 10) (StageInv x)
    · exact fun _ hy => hy.base.n
    · exact fun _ hy hs_lt => exec_stageBody x hw hs_lt hy
    · omega
    · simpa only [hd1_rS] using hd1_I
  have hmul_eq : (x.arity - 0) * (12 * 2 ^ x.arity + 10 + 2) =
      12 * x.arity * 2 ^ x.arity + 12 * x.arity := by
    rw [Nat.sub_zero]
    ring
  refine ⟨z, ((ExecWithin.const hf0).seq ((ExecWithin.const hf1).seq hstage_loop)).mono (by omega),
    hzI.base, fun u hu => ?_, hzI.piv_zero⟩
  rw [hzI.fwht_eq u hu, whtStage_arity]

/-! ### Phase 3 execution proofs (`pivotInnerBody`, `pivotOuterBody`, `pivotCode`) -/

private def pivSpan (n : ℕ) (mem : ℕ → ℕ) : Submodule Bool (BitString n) :=
  Submodule.span Bool {v : BitString n |
    ∃ j < n, mem (pivBase n + j) ≠ 0 ∧ v = decodeBit n (mem (pivBase n + j))}

private def whtSpan (x : MCSP.Instance) (g : ℕ) : Submodule Bool (BitString x.arity) :=
  Submodule.span Bool {v : BitString x.arity |
    ∃ γ < g, γ < 2 ^ x.arity ∧ wht x.function (decodeBit x.arity γ) ≠ 0 ∧
      v = decodeBit x.arity γ}

/-- Outer loop invariant for `pivotCode` after processing Walsh frequencies `0..g`. -/
private structure PivotOuterInv (x : MCSP.Instance) (d0 : Data 20) (g : ℕ) (d : Data 20) :
    Prop where
  g_le : g ≤ 2 ^ x.arity
  base : FWHTBase x d
  rS_eq : d.regs rS = g
  rStep_eq : d.regs rStep = ((Finset.range x.arity).filter fun j =>
    d.mem (pivBase x.arity + j) ≠ 0).card
  fwht_eq : ∀ u < 2 ^ x.arity, d.mem (fwhtBase x.arity + u) = d0.mem (fwhtBase x.arity + u)
  piv_low : ∀ j < x.arity, d.mem (pivBase x.arity + j) ≠ 0 →
    IsLowestBit x.arity (d.mem (pivBase x.arity + j)) j
  span_eq : pivSpan x.arity d.mem = whtSpan x g

/-- Inner loop invariant for `pivotInnerBody` reducing/inserting frequency `g` at bit `st.1`. -/
private structure PivotInnerInv (x : MCSP.Instance) (d0 y : Data 20) (g : ℕ) (st : ℕ × Bool)
    (m : Data 20) : Prop where
  j_le : st.1 ≤ x.arity
  base : FWHTBase x m
  rS_eq : m.regs rS = g
  rStep_eq : m.regs rStep = ((Finset.range x.arity).filter fun k =>
    m.mem (pivBase x.arity + k) ≠ 0).card
  fwht_eq : ∀ u < 2 ^ x.arity, m.mem (fwhtBase x.arity + u) = d0.mem (fwhtBase x.arity + u)
  piv_low : ∀ k < x.arity, m.mem (pivBase x.arity + k) ≠ 0 →
    IsLowestBit x.arity (m.mem (pivBase x.arity + k)) k
  notIns_rBase : st.2 = false → m.regs rBase = st.1
  notIns_rP : st.2 = false → m.regs rP = 2 ^ st.1
  notIns_vec_lt : st.2 = false → m.regs rStride < 2 ^ x.arity
  notIns_below_zero : st.2 = false → ∀ k < st.1, (m.regs rStride).testBit k = false
  notIns_diff_mem : st.2 = false →
    decodeBit x.arity (m.regs rStride) + decodeBit x.arity g ∈ pivSpan x.arity y.mem
  notIns_mem_eq : st.2 = false → m.mem = y.mem
  ins_rBase : st.2 = true → m.regs rBase = x.arity
  ins_span_eq : st.2 = true →
    pivSpan x.arity m.mem = pivSpan x.arity y.mem ⊔ Submodule.span Bool {decodeBit x.arity g}

private theorem PivotInnerInv.mkSearching {x : MCSP.Instance} {d0 y m : Data 20} {g j : ℕ}
    (j_le : j ≤ x.arity) (base : FWHTBase x m) (rS_eq : m.regs rS = g)
    (rStep_eq : m.regs rStep = ((Finset.range x.arity).filter fun k =>
      m.mem (pivBase x.arity + k) ≠ 0).card)
    (fwht_eq : ∀ u < 2 ^ x.arity, m.mem (fwhtBase x.arity + u) = d0.mem (fwhtBase x.arity + u))
    (piv_low : ∀ k < x.arity, m.mem (pivBase x.arity + k) ≠ 0 →
      IsLowestBit x.arity (m.mem (pivBase x.arity + k)) k)
    (hrBase : m.regs rBase = j) (hrP : m.regs rP = 2 ^ j) (hvec_lt : m.regs rStride < 2 ^ x.arity)
    (hbelow : ∀ k < j, (m.regs rStride).testBit k = false)
    (hdiff : decodeBit x.arity (m.regs rStride) + decodeBit x.arity g ∈ pivSpan x.arity y.mem)
    (hmem : m.mem = y.mem) :
    PivotInnerInv x d0 y g (j, false) m :=
  { j_le, base, rS_eq, rStep_eq, fwht_eq, piv_low,
    notIns_rBase := fun _ => hrBase, notIns_rP := fun _ => hrP,
    notIns_vec_lt := fun _ => hvec_lt, notIns_below_zero := fun _ => hbelow,
    notIns_diff_mem := fun _ => hdiff, notIns_mem_eq := fun _ => hmem,
    ins_rBase := fun h => Bool.noConfusion h, ins_span_eq := fun h => Bool.noConfusion h }

private theorem PivotInnerInv.mkInserted {x : MCSP.Instance} {d0 y m : Data 20} {g : ℕ}
    (base : FWHTBase x m) (rS_eq : m.regs rS = g)
    (rStep_eq : m.regs rStep = ((Finset.range x.arity).filter fun k =>
      m.mem (pivBase x.arity + k) ≠ 0).card)
    (fwht_eq : ∀ u < 2 ^ x.arity, m.mem (fwhtBase x.arity + u) = d0.mem (fwhtBase x.arity + u))
    (piv_low : ∀ k < x.arity, m.mem (pivBase x.arity + k) ≠ 0 →
      IsLowestBit x.arity (m.mem (pivBase x.arity + k)) k)
    (hrBase : m.regs rBase = x.arity)
    (hspan : pivSpan x.arity m.mem =
      pivSpan x.arity y.mem ⊔ Submodule.span Bool {decodeBit x.arity g}) :
    PivotInnerInv x d0 y g (x.arity, true) m :=
  { j_le := le_rfl, base, rS_eq, rStep_eq, fwht_eq, piv_low,
    notIns_rBase := fun h => Bool.noConfusion h, notIns_rP := fun h => Bool.noConfusion h,
    notIns_vec_lt := fun h => Bool.noConfusion h, notIns_below_zero := fun h => Bool.noConfusion h,
    notIns_diff_mem := fun h => Bool.noConfusion h, notIns_mem_eq := fun h => Bool.noConfusion h,
    ins_rBase := fun _ => hrBase, ins_span_eq := fun _ => hspan }

private theorem whtSpan_succ_of_eq_zero (x : MCSP.Instance) {g : ℕ}
    (h0 : wht x.function (decodeBit x.arity g) = 0) :
    whtSpan x (g + 1) = whtSpan x g := by
  dsimp only [whtSpan]
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun ⟨γ, hγ1, hγN, hne, hv⟩ =>
    ⟨γ, if h : γ = g then absurd (h ▸ h0) hne else by omega, hγN, hne, hv⟩,
    fun ⟨γ, hγ, hγN, hne, hv⟩ => ⟨γ, by omega, hγN, hne, hv⟩⟩

private theorem whtSpan_succ_of_ne_zero (x : MCSP.Instance) {g : ℕ}
    (hg : g < 2 ^ x.arity) (hne : wht x.function (decodeBit x.arity g) ≠ 0) :
    whtSpan x (g + 1) = whtSpan x g ⊔ Submodule.span Bool {decodeBit x.arity g} := by
  dsimp only [whtSpan]
  have hset : {v : BitString x.arity | ∃ γ < g + 1, γ < 2 ^ x.arity ∧
      wht x.function (decodeBit x.arity γ) ≠ 0 ∧ v = decodeBit x.arity γ} =
      insert (decodeBit x.arity g) {v : BitString x.arity | ∃ γ < g, γ < 2 ^ x.arity ∧
        wht x.function (decodeBit x.arity γ) ≠ 0 ∧ v = decodeBit x.arity γ} := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff]
    refine ⟨fun ⟨γ, hγ1, hγN, hne', hv⟩ => if h : γ = g then Or.inl (h ▸ hv)
        else Or.inr ⟨γ, by omega, hγN, hne', hv⟩,
      fun h => h.elim (fun hv => ⟨g, Nat.lt_succ_self g, hg, hne, hv⟩)
        (fun ⟨γ, hγ, hγN, hne', hv⟩ => ⟨γ, by omega, hγN, hne', hv⟩)⟩
  rw [hset, Submodule.span_insert, sup_comm]

private theorem pivSpan_insert_eq {n j vec g : ℕ} {mem : ℕ → ℕ}
    (hj : j < n) (hp0 : mem (pivBase n + j) = 0) (hvec_ne0 : vec ≠ 0)
    (hdiff : decodeBit n vec + decodeBit n g ∈ pivSpan n mem) :
    pivSpan n (Function.update mem (pivBase n + j) vec) =
      pivSpan n mem ⊔ Submodule.span Bool {decodeBit n g} := by
  have hset_eq : {v : BitString n | ∃ k < n,
      Function.update mem (pivBase n + j) vec (pivBase n + k) ≠ 0 ∧
        v = decodeBit n (Function.update mem (pivBase n + j) vec (pivBase n + k))} =
      insert (decodeBit n vec) {v : BitString n |
        ∃ k < n, mem (pivBase n + k) ≠ 0 ∧ v = decodeBit n (mem (pivBase n + k))} := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff]
    constructor
    · rintro ⟨k, hk, hne, rfl⟩
      by_cases hkj : k = j
      · subst hkj
        left
        rw [Function.update_self]
      · right
        rw [Function.update_of_ne (by omega)] at hne ⊢
        exact ⟨k, hk, hne, rfl⟩
    · rintro (rfl | ⟨k, hk, hne, rfl⟩)
      · exact ⟨j, hj, by simpa using hvec_ne0, by simp⟩
      · by_cases hkj : k = j
        · subst hkj
          exact absurd hp0 hne
        · exact ⟨k, hk, by simpa [hkj] using hne, by simp [hkj]⟩
  dsimp only [pivSpan]
  rw [hset_eq, Submodule.span_insert, sup_comm]
  apply le_antisymm
  · refine sup_le le_sup_left (Submodule.span_le.mpr ?_)
    rintro v rfl
    have heq : decodeBit n vec = (decodeBit n vec + decodeBit n g) + decodeBit n g := by
      rw [add_assoc, BitString.add_self, add_zero]
    rw [heq]
    exact Submodule.add_mem _ (Submodule.mem_sup_left hdiff)
      (Submodule.mem_sup_right (Submodule.subset_span rfl))
  · refine sup_le le_sup_left (Submodule.span_le.mpr ?_)
    rintro v rfl
    have heq : decodeBit n g = (decodeBit n vec + decodeBit n g) + decodeBit n vec := by
      calc decodeBit n g = (decodeBit n vec + decodeBit n vec) + decodeBit n g := by
            rw [BitString.add_self, zero_add]
        _ = (decodeBit n vec + decodeBit n g) + decodeBit n vec := by abel
    rw [heq]
    exact Submodule.add_mem _ (Submodule.mem_sup_left hdiff)
      (Submodule.mem_sup_right (Submodule.subset_span rfl))

private theorem exec_pivotInnerBody (x : MCSP.Instance) {w g j : ℕ}
    (hw : x.arity + 6 ≤ w) {d0 y m : Data 20}
    (hIm : PivotInnerInv x d0 y g (j, false) m) (hj : j < x.arity) :
    ∃ m', ExecWithin w pivotInnerBody m m' 11 ∧
      ∃ st', PivotInnerInv x d0 y g st' m' ∧
        (if st'.2 then 0 else x.arity - st'.1) < x.arity - j := by
  set N := 2 ^ x.arity
  have h2n : 1 ≤ N := Nat.one_le_two_pow
  have hn2 : x.arity ≤ N := Nat.lt_two_pow_self.le
  have hmJ := hIm.notIns_rBase rfl
  have hmP := hIm.notIns_rP rfl
  have hmVecLt := hIm.notIns_vec_lt rfl
  have hmZero := hIm.notIns_below_zero rfl
  have hmDiff := hIm.notIns_diff_mem rfl
  have hmMem := hIm.notIns_mem_eq rfl
  set vec := m.regs rStride
  have h2j_lt : 2 ^ j < N := Nat.pow_lt_pow_right (by omega) hj
  have h2j_add : 2 ^ j + 2 ^ j = 2 ^ (j + 1) := (two_mul _).symm.trans (pow_succ' 2 j).symm
  have h2j1_le : 2 ^ (j + 1) ≤ N := Nat.pow_le_pow_right Nat.two_pos (by omega)
  have hf_and : Fits w (vec &&& 2 ^ j) := fwht_val_fits hw (le_trans Nat.and_le_left (by omega))
  have hf_j1 : Fits w (j + 1) := fwht_val_fits hw (by omega)
  have hf_2j1 : Fits w (2 ^ j + 2 ^ j) := fwht_val_fits hw (by omega)
  have hf_pj : Fits w (pivBase x.arity + j) := fwht_val_fits hw (by wram_omega)
  have hrank_le : m.regs rStep ≤ x.arity :=
    hIm.rStep_eq ▸ (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
  have hf_rk1 : Fits w (m.regs rStep + 1) := fwht_val_fits hw (by omega)
  set pVal := m.mem (pivBase x.arity + j)
  have hpVal_lt : pVal < N := if hp0 : pVal = 0 then by omega else (hIm.piv_low j hj hp0).lt
  have hxor_lt : vec ^^^ pVal < N := Nat.xor_lt_two_pow hmVecLt hpVal_lt
  have hf_xor : Fits w (vec ^^^ pVal) := fwht_val_fits hw (by omega)
  have hbit1_of : vec &&& 2 ^ j ≠ 0 → vec.testBit j = true := fun hne => by
    cases h : vec.testBit j <;> simp [Nat.and_two_pow, h] at hne ⊢
  dsimp only [vec, pVal, N] at hmVecLt hmDiff hxor_lt hmZero
  -- Execute the 3-way branch: bit `j` clear, empty pivot slot (insert), or occupied pivot (XOR).
  wram_exec [pivotInnerBody, hIm.base.zero, hIm.base.one, hIm.base.pivB, hIm.base.n, hmJ, hmP]
  · have hbit0 : vec.testBit j = false := by
      have h0 : vec &&& 2 ^ j = 0 := ‹_›
      cases h : vec.testBit j <;> simp [Nat.and_two_pow, h] at h0 ⊢
    refine ⟨(j + 1, false), PivotInnerInv.mkSearching (by omega)
      (by repeat (first | exact hIm.base | apply FWHTBase.st _ (by decide)))
      (by wram_simp [hIm.rS_eq]) ((by wram_simp : _ = m.regs rStep).trans hIm.rStep_eq)
      hIm.fwht_eq hIm.piv_low (by wram_simp) (by wram_simp [h2j_add]) (by wram_simp [hmVecLt])
      (fun k hk => by
        wram_simp
        exact if hkj : k = j then hkj ▸ hbit0 else hmZero k (by omega))
      (by wram_simp [hmDiff]) hmMem,
      show x.arity - (j + 1) < x.arity - j by omega⟩
  · have hbit1 := hbit1_of ‹_›
    have hp0 : pVal = 0 := ‹_›
    have hvec_ne0 : vec ≠ 0 := fun h0 => Bool.noConfusion (Nat.zero_testBit j ▸ h0 ▸ hbit1)
    have hfilt_ins : ((Finset.range x.arity).filter fun k =>
        Function.update m.mem (pivBase x.arity + j) vec (pivBase x.arity + k) ≠ 0) =
        insert j ((Finset.range x.arity).filter fun k => m.mem (pivBase x.arity + k) ≠ 0) := by
      ext k
      by_cases hkj : k = j
      · simp [hkj, hj, hvec_ne0]
      · simp [hkj]
    refine ⟨(x.arity, true), PivotInnerInv.mkInserted
      (by repeat (first | exact hIm.base | apply FWHTBase.wr | apply FWHTBase.st _ (by decide)))
      (by wram_simp [hIm.rS_eq]) ?_
      (fun u hu => by
        update_simp
        exact hIm.fwht_eq u hu)
      (fun k hk hne => ?_) (by wram_simp)
      (by simpa only [Data.set_mem, Data.write_mem, hmMem] using
        pivSpan_insert_eq hj (hmMem ▸ hp0) hvec_ne0 hmDiff),
      show 0 < x.arity - j by omega⟩
    · change _ = ({k ∈ Finset.range x.arity |
        Function.update m.mem (pivBase x.arity + j) vec (pivBase x.arity + k) ≠ 0}).card
      wram_simp [hIm.rStep_eq]
      rw [hfilt_ins]
      symm
      exact Finset.card_insert_of_notMem fun hm => (Finset.mem_filter.mp hm).2 hp0
    · by_cases hkj : k = j
      · subst hkj
        update_simp
        exact ⟨hmVecLt, hbit1, hmZero⟩
      · update_simp at hne ⊢
        exact hIm.piv_low k hk hne
  · have hbit1 : (m.regs rStride).testBit j = true := hbit1_of ‹_›
    have hp_ne0 : pVal ≠ 0 := ‹_›
    have hpLow := hIm.piv_low j hj hp_ne0
    refine ⟨(j + 1, false), PivotInnerInv.mkSearching (by omega)
      (by repeat (first | exact hIm.base | apply FWHTBase.st _ (by decide)))
      (by wram_simp [hIm.rS_eq]) ((by wram_simp : _ = m.regs rStep).trans hIm.rStep_eq)
      hIm.fwht_eq hIm.piv_low (by wram_simp) (by wram_simp [h2j_add]) (by wram_simp [hxor_lt])
      (fun k hk => by
        wram_simp
        rw [Nat.testBit_xor]
        by_cases hkj : k = j
        · simp [hkj, hbit1, hpLow.bit_true]
        · simp [hmZero k (by omega), hpLow.below_false k (by omega)])
      (by
        wram_simp
        rw [decodeBit_xor, add_right_comm (decodeBit x.arity vec)]
        exact Submodule.add_mem _ hmDiff
          (Submodule.subset_span ⟨j, hj, hmMem ▸ hp_ne0, by rw [← hmMem]⟩))
      hmMem,
      show x.arity - (j + 1) < x.arity - j by omega⟩

private theorem exec_pivotOuterBody (x : MCSP.Instance) {w g : ℕ}
    (hw : x.arity + 6 ≤ w) {d0 y : Data 20}
    (hfw : ∀ u < 2 ^ x.arity, (d0.mem (fwhtBase x.arity + u) : ℤ) =
      wht x.function (decodeBit x.arity u) + (2 ^ x.arity : ℤ))
    (hy : PivotOuterInv x d0 g y) (hg : g < 2 ^ x.arity) :
    ∃ z, ExecWithin w pivotOuterBody y z (13 * x.arity + 11) ∧
      PivotOuterInv x d0 (g + 1) z ∧ z.regs rS = g + 1 := by
  set N := 2 ^ x.arity
  have h2n : 1 ≤ N := Nat.one_le_two_pow
  have hf0 : Fits w 0 := fits_zero w
  have hf1 : Fits w 1 := fwht_fits_bound hw (by omega)
  have hf_fw : Fits w (fwhtBase x.arity + g) := fwht_val_fits hw (by wram_omega)
  have hf_g1 : Fits w (g + 1) := fwht_val_fits hw (by omega)
  have hread_fw : y.mem (fwhtBase x.arity + g) = d0.mem (fwhtBase x.arity + g) := hy.fwht_eq g hg
  have hwht_iff : d0.mem (fwhtBase x.arity + g) = N ↔ wht x.function (decodeBit x.arity g) = 0 := by
    have h : (d0.mem (fwhtBase x.arity + g) : ℤ) =
        wht x.function (decodeBit x.arity g) + ((2 ^ x.arity : ℕ) : ℤ) := by
      simpa using hfw g hg
    constructor <;> intro heq <;> omega
  by_cases hwht0 : wht x.function (decodeBit x.arity g) = 0
  · -- Zero Walsh coefficient: skip `g` and advance `rS`.
    have hfw_eq : d0.mem (fwhtBase x.arity + g) = N := hwht_iff.mpr hwht0
    have hspan_same : whtSpan x (g + 1) = whtSpan x g := whtSpan_succ_of_eq_zero x hwht0
    wram_exec [pivotOuterBody, hy.base.fwhtB, hy.base.twoN, hy.base.one, hy.rS_eq, hread_fw, hfw_eq]
    refine ⟨{
      g_le := by omega
      base := by repeat (first | exact hy.base | apply FWHTBase.st _ (by decide))
      rS_eq := by wram_simp
      rStep_eq := show _ = {j ∈ Finset.range x.arity |
        y.mem (pivBase x.arity + j) ≠ 0}.card by wram_simp [hy.rStep_eq]
      fwht_eq := hy.fwht_eq
      piv_low := hy.piv_low
      span_eq := by simp only [Data.set_mem, hspan_same, hy.span_eq] }, by wram_simp⟩
  · -- Nonzero Walsh coefficient: run `pivotInnerBody` to reduce/insert `g`.
    have hfw_ne : d0.mem (fwhtBase x.arity + g) ≠ N := fun h => hwht0 (hwht_iff.mp h)
    unfold pivotOuterBody
    refine (WP.seq ?_).exists_execWithin
    wram_exec [hy.base.fwhtB, hy.base.twoN, hy.rS_eq, hread_fw, hfw_ne]
    refine WP.name fun y2 hy2 => ?_
    have hIin0 : PivotInnerInv x d0 y g (0, false) y2 := by
      subst hy2
      exact PivotInnerInv.mkSearching (Nat.zero_le _)
        (by repeat (first | exact hy.base | apply FWHTBase.st _ (by decide)))
        (by wram_simp [hy.rS_eq])
        (show _ = {j ∈ Finset.range x.arity | y.mem (pivBase x.arity + j) ≠ 0}.card by
          wram_simp [hy.rStep_eq])
        hy.fwht_eq hy.piv_low (by wram_simp) (by wram_simp [Nat.pow_zero])
        (by wram_simp [N, hg]) (fun _ hk => by omega)
        (by
          wram_simp
          rw [BitString.add_self]
          exact Submodule.zero_mem _)
        rfl
    have hin_loop : ∃ z2, ExecWithin w (.loop (.lt rBase rN) pivotInnerBody) y2 z2
        (x.arity * (11 + 2) + 2) ∧ ∃ st', PivotInnerInv x d0 y g st' z2 ∧
        ¬Cond.Holds (.lt rBase rN) z2 := by
      obtain ⟨st', z2, he, hI, hex⟩ := ExecWithin.loop_invariant_state (w := w) (T := 11)
        (cond := .lt rBase rN) (body := pivotInnerBody) (PivotInnerInv x d0 y g)
        (fun st : ℕ × Bool => if st.2 then 0 else x.arity - st.1) (s := (0, false)) (x := y2)
        (fun ⟨j, ins⟩ m hIm hcond => by
          cases ins
          · obtain ⟨m', he, st', hI', hdec⟩ := exec_pivotInnerBody x hw hIm
              (by simpa only [Cond.holds_lt, hIm.notIns_rBase rfl, hIm.base.n] using hcond)
            exact ⟨st', m', he, hI', hdec⟩
          · simp only [Cond.holds_lt, hIm.ins_rBase rfl, hIm.base.n] at hcond
            omega) hIin0
      exact ⟨z2, by simpa only [Bool.false_eq_true, ↓reduceIte, Nat.sub_zero] using he,
        st', hI, hex⟩
    wram_call hin_loop with z2 ⟨⟨jEnd, insEnd⟩, hIz2, hexit_in⟩
    have hspan_z2 : pivSpan x.arity z2.mem = whtSpan x (g + 1) := by
      rw [whtSpan_succ_of_ne_zero x hg hwht0, ← hy.span_eq]
      cases insEnd
      · have hjEnd_eq : jEnd = x.arity := by
          simp only [Cond.holds_lt, hIz2.notIns_rBase rfl, hIz2.base.n] at hexit_in
          have := hIz2.j_le
          omega
        have hdec0 : decodeBit x.arity (z2.regs rStride) = 0 :=
          funext fun i => hIz2.notIns_below_zero rfl i.val (by omega)
        have hz2Diff := hIz2.notIns_diff_mem rfl
        rw [hdec0, zero_add] at hz2Diff
        rw [hIz2.notIns_mem_eq rfl]
        exact (sup_eq_left.mpr (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hz2Diff))).symm
      · exact hIz2.ins_span_eq rfl
    wram_exec [hIz2.rS_eq, hIz2.base.one]
    refine ⟨{
      g_le := by omega
      base := hIz2.base.st (Or.inr (by decide)) _
      rS_eq := by wram_simp
      rStep_eq := show _ = {j ∈ Finset.range x.arity | z2.mem (pivBase x.arity + j) ≠ 0}.card by
        wram_simp [hIz2.rStep_eq]
      fwht_eq := hIz2.fwht_eq
      piv_low := hIz2.piv_low
      span_eq := by simp only [Data.set_mem, hspan_z2] }, by wram_simp⟩

private theorem exec_pivotCode (x : MCSP.Instance) {w : ℕ} (hw : x.arity + 6 ≤ w)
    {d0 : Data 20} (hb : FWHTBase x d0)
    (hfw : ∀ u < 2 ^ x.arity, (d0.mem (fwhtBase x.arity + u) : ℤ) =
      wht x.function (decodeBit x.arity u) + (2 ^ x.arity : ℤ))
    (hpiv0 : ∀ j < x.arity, d0.mem (pivBase x.arity + j) = 0) :
    ∃ y, ExecWithin w pivotCode d0 y ((13 * x.arity + 13) * 2 ^ x.arity + 12) ∧
      y.regs outReg ≤ 1 ∧ (y.regs outReg = 1 ↔ x ∈ LinearJuntaDimMCSP) := by
  have h2n : 1 ≤ 2 ^ x.arity := Nat.one_le_two_pow
  set N := 2 ^ x.arity
  have hf0 : Fits w 0 := fits_zero w
  unfold pivotCode
  refine (WP.seq ?_).exists_execWithin
  wram_exec [hb.zero, hb.one, hb.three, hb.n, hb.thr, hb.twoN, hb.fwhtB, hb.pivB]
  refine WP.name fun d1 hd1 => ?_
  have hd1_rS : d1.regs rS = 0 := by
    subst hd1
    wram_simp
  have hd1_I : PivotOuterInv x d0 0 d1 := by
    subst hd1
    refine
      { g_le := Nat.zero_le N
        base := by repeat (first | exact hb | apply FWHTBase.st _ (by decide))
        rS_eq := by wram_simp
        rStep_eq := ?_
        fwht_eq := fun _ _ => rfl
        piv_low := fun j hj hne => absurd (hpiv0 j hj) hne
        span_eq := ?_ }
    · have hempty : ((Finset.range x.arity).filter fun j =>
          ((d0.set rS 0).set rStep 0).mem (pivBase x.arity + j) ≠ 0) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun j hj => not_not.mpr (hpiv0 j (Finset.mem_range.mp hj))
      rw [hempty, Finset.card_empty]
      wram_simp
    · have hp : pivSpan x.arity ((d0.set rS 0).set rStep 0).mem = ⊥ :=
        Submodule.span_eq_bot.mpr fun v ⟨j, hj, hne, _⟩ => absurd (hpiv0 j hj) hne
      have hw0 : whtSpan x 0 = ⊥ := Submodule.span_eq_bot.mpr fun v ⟨γ, hγ, _⟩ => by omega
      rw [hp, hw0]
  -- Scan all `2 ^ n` Walsh frequencies and compare the resulting pivot rank to `threshold`.
  have houter_loop : ∃ z, ExecWithin w (.loop (.lt rS rTwoN) pivotOuterBody) d1 z
      ((N - 0) * ((13 * x.arity + 11) + 2) + 2) ∧ PivotOuterInv x d0 N z ∧ z.regs rS = N := by
    rw [← hd1_rS]
    apply ExecWithin.loop_count (index := rS) (limit := rTwoN) (N := N)
      (T := 13 * x.arity + 11) (PivotOuterInv x d0)
    · exact fun _ hy => hy.base.twoN
    · exact fun _ hy hg_lt => exec_pivotOuterBody x hw hfw hy hg_lt
    · omega
    · simpa only [hd1_rS] using hd1_I
  wram_call houter_loop with z ⟨hzI, _⟩
  have hwhtSpan_all : whtSpan x N = Submodule.span Bool {γ | wht x.function γ ≠ 0} := by
    dsimp only [whtSpan]
    congr 1
    ext γ
    simp only [Set.mem_ofPred_eq]
    refine ⟨fun ⟨_, _, _, hne, h⟩ => h ▸ hne, fun hne =>
      ⟨(BitString.equivFin x.arity γ : ℕ), (BitString.equivFin x.arity γ).isLt,
        (BitString.equivFin x.arity γ).isLt, by rwa [decodeBit_equivFin],
        (decodeBit_equivFin γ).symm⟩⟩
  have hrank_eq : z.regs rStep = x.arity - Module.finrank Bool (invarianceSubspace x.function) := by
    rw [linearJuntaDim_eq_finrank_wht, ← hwhtSpan_all, ← hzI.span_eq, hzI.rStep_eq]
    exact (finrank_span_pivots (fun j => z.mem (pivBase x.arity + j)) hzI.piv_low).symm
  have hcomm : N * (13 * x.arity + 11 + 2) = (13 * x.arity + 13) * N := by ring
  wram_exec [hzI.base.thr, hzI.base.zero, hzI.base.one, hrank_eq, hcomm]
  · refine ⟨by wram_simp, ?_⟩
    change (_ = 1) ↔ x.arity - Module.finrank Bool (invarianceSubspace x.function) ≤ x.threshold
    have hlt_thr :
        x.threshold < x.arity - Module.finrank Bool (invarianceSubspace x.function) := ‹_›
    wram_simp
    exact ⟨fun h => False.elim h, fun h => by omega⟩
  · refine ⟨by wram_simp, ?_⟩
    change (_ = 1) ↔ x.arity - Module.finrank Bool (invarianceSubspace x.function) ≤ x.threshold
    have hge_thr :
        ¬x.threshold < x.arity - Module.finrank Bool (invarianceSubspace x.function) := ‹_›
    wram_simp
    exact ⟨fun _ => by omega, fun _ => trivial⟩

/-- Complete execution proof for `linearJuntaFWHTCode` (`≤ 44 * (n + 1) * 2 ^ n + 127`). -/
private theorem exec_mainCode (x : MCSP.Instance) {w : ℕ} (hw : x.arity + 6 ≤ w) :
    ∃ y, ExecWithin w mainCode (.init (encodeMCSPWords x)) y
        (44 * (x.arity + 1) * 2 ^ x.arity + 127) ∧
      y.regs outReg ≤ 1 ∧ (y.regs outReg = 1 ↔ x ∈ LinearJuntaDimMCSP) := by
  obtain ⟨y1, he1, hb1, hmem1⟩ := exec_setupCode x hw
  obtain ⟨y2, he2, hb2, hfw2, hpiv2⟩ := exec_initFwhtCode x hw hb1 hmem1
  obtain ⟨y3, he3, hb3, hfw3, hpiv3⟩ := exec_fwhtCode x hw hb2 hfw2 hpiv2
  obtain ⟨y4, he4, hle4, hiff4⟩ := exec_pivotCode x hw hb3 hfw3 hpiv3
  refine ⟨y4, (he1.seq (he2.seq (he3.seq he4))).mono ?_, hle4, hiff4⟩
  have hn2 : x.arity ≤ 2 ^ x.arity := Nat.lt_two_pow_self.le
  nlinarith

end FWHTReg

/-- Structured Word-RAM FWHT + `𝔽₂` pivot decider for `LinearJuntaDimMCSP`. -/
def linearJuntaFWHTCode : Code .standard 20 := FWHTReg.mainCode

/-- Structured execution bound for `linearJuntaFWHTCode` (`≤ 44 * (n + 1) * 2 ^ n + 127`). -/
theorem linearJuntaFWHTCode_exec (x : MCSP.Instance) {w : ℕ} (hw : x.arity + 6 ≤ w) :
    linearJuntaFWHTCode.Answers outReg w (encodeMCSPWords x)
      (x ∈ LinearJuntaDimMCSP) (44 * (x.arity + 1) * 2 ^ x.arity + 127) :=
  FWHTReg.exec_mainCode x hw

end Cslib.MCSP
