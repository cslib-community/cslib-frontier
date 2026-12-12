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
import CslibFrontier.Computability.MCSP.PermOBDDAndAffineSubspace.AffineCharacterization
import CslibFrontier.Computability.WordRAM.Heap
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Foundations.Data.BitString.ZModSpace
import CslibFrontier.Tactic.UpdateSimp

/-!
# Linear-Time Word-RAM Coset-Doubling Decider for `AffineSubspaceMCSP`

Constructs and verifies `affineSubspaceCosetCode`, a 20-register Word-RAM program that decides
`AffineSubspaceMCSP` in `O(2 ^ n)` instructions (`36 * 2 ^ n + 64`) via incremental coset doubling
over `𝔽₂ⁿ`, placing `AffineSubspaceMCSP` in `WordRAM.UniformLinearTime`.

## Main definitions

* `Cslib.MCSP.affineSubspaceCosetCode`: structured 20-register Word-RAM coset-doubling decider.

## Main results

* `Cslib.MCSP.affineSubspaceCosetCode_exec`: structured execution bound (`≤ 36 * 2 ^ n + 63`) at
  word width `w ≥ n + 4`.

## Implementation notes

Phase 1 (`findFirstBody`) locates the first `true` index `v₀` (or rejects empty truth tables).
Phase 2 (`scanBody`) scans `i = v₀ + 1 .. 2 ^ n - 1`, maintaining a generated coset `v₀ + V` in
`coset[0..2^dim)` and a membership bitmap `mark[0..2^n)`. Whenever an unmarked `true` point `i` is
seen, `scanDoubleCode` doubles the coset along `δ = i ^^^ v₀` (or rejects immediately on a
3-point closure failure). The geometric series of doublings is amortized by the linear potential
`scanPot = 10 * (N - i) + 24 * (N - |V|)`. All loop invariants (`CosetInv`, `DoubleInv`,
`FindFirstInv`) are structured records with named fields.
-/

public section

namespace Cslib.MCSP

open Cslib.Circuits.Boolean Cslib.BitString Cslib.WordRAM
open Cslib.MCSP.PermOBDDAndAffineSubspace

namespace AffineReg

private abbrev rOut : Fin 20 := ⟨0, by omega⟩
private abbrev rZero : Fin 20 := ⟨1, by omega⟩
private abbrev rOne : Fin 20 := ⟨2, by omega⟩
private abbrev rThree : Fin 20 := ⟨3, by omega⟩
private abbrev rN : Fin 20 := ⟨4, by omega⟩
private abbrev rThr : Fin 20 := ⟨5, by omega⟩
private abbrev rTwoN : Fin 20 := ⟨6, by omega⟩
private abbrev rMarkBase : Fin 20 := ⟨7, by omega⟩
private abbrev rCosetBase : Fin 20 := ⟨8, by omega⟩
private abbrev rI : Fin 20 := ⟨9, by omega⟩
private abbrev rV0 : Fin 20 := ⟨10, by omega⟩
private abbrev rU : Fin 20 := ⟨11, by omega⟩
private abbrev rSize : Fin 20 := ⟨12, by omega⟩
private abbrev rDim : Fin 20 := ⟨13, by omega⟩
private abbrev rOk : Fin 20 := ⟨14, by omega⟩
private abbrev rDelta : Fin 20 := ⟨15, by omega⟩
private abbrev rDst : Fin 20 := ⟨16, by omega⟩
private abbrev rK : Fin 20 := ⟨17, by omega⟩
private abbrev rTmp1 : Fin 20 := ⟨18, by omega⟩
private abbrev rTmp2 : Fin 20 := ⟨19, by omega⟩

private def markBase (n : ℕ) : ℕ := 2 ^ n + 4
private def cosetBase (n : ℕ) : ℕ := 2 * 2 ^ n + 4

attribute [local wram_arith] markBase cosetBase

private theorem affine_fits_bound {n w v : ℕ} (hw : n + 4 ≤ w) (hv : v < 16 * 2 ^ n) :
    Fits w v := by
  have h1 : 16 * 2 ^ n = 2 ^ (n + 4) := by ring
  have h2 : 2 ^ (n + 4) ≤ 2 ^ w := Nat.pow_le_pow_right Nat.two_pos hw
  rw [fits_iff]
  omega

private theorem affine_addr_fits {n w a : ℕ} (hw : n + 4 ≤ w) (ha : a ≤ 3 * 2 ^ n + 4) :
    Fits w a := by
  have h2n : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  exact affine_fits_bound hw (by omega)

/-- Constant base registers (`1..8`) preserved across all phases of `affineSubspaceCosetCode`. -/
private structure AffineBase (x : MCSP.Instance) (d : Data 20) : Prop where
  zero : d.regs rZero = 0
  one : d.regs rOne = 1
  three : d.regs rThree = 3
  n : d.regs rN = x.arity
  thr : d.regs rThr = x.threshold
  twoN : d.regs rTwoN = 2 ^ x.arity
  markB : d.regs rMarkBase = markBase x.arity
  cosetB : d.regs rCosetBase = cosetBase x.arity

private theorem AffineBase.of_regs_eq {x : MCSP.Instance} {d y : Data 20} (hb : AffineBase x d)
    (h : ∀ i : Fin 20, 1 ≤ i.val → i.val ≤ 8 → y.regs i = d.regs i) : AffineBase x y where
  zero := (h rZero (by decide) (by decide)).trans hb.zero
  one := (h rOne (by decide) (by decide)).trans hb.one
  three := (h rThree (by decide) (by decide)).trans hb.three
  n := (h rN (by decide) (by decide)).trans hb.n
  thr := (h rThr (by decide) (by decide)).trans hb.thr
  twoN := (h rTwoN (by decide) (by decide)).trans hb.twoN
  markB := (h rMarkBase (by decide) (by decide)).trans hb.markB
  cosetB := (h rCosetBase (by decide) (by decide)).trans hb.cosetB

private theorem AffineBase.st {x : MCSP.Instance} {d : Data 20} (hb : AffineBase x d)
    {r : Fin 20} (hr : r.val = 0 ∨ 8 < r.val) (v : ℕ) : AffineBase x (d.set r v) :=
  hb.of_regs_eq fun i h1 h2 => by
    have hne : i ≠ r := fun h => absurd h (by omega)
    wram_simp [hne]

private theorem AffineBase.of_preserves {x : MCSP.Instance} {w T : ℕ} {c : Code .standard 20}
    {d y : Data 20} (hb : AffineBase x d) (he : ExecWithin w c d y T)
    (hpres : ∀ i : Fin 20, 1 ≤ i.val → i.val ≤ 8 → c.Preserves i) : AffineBase x y :=
  hb.of_regs_eq fun i h1 h2 => he.regs_eq (hpres i h1 h2)

/-! ### Structured Word-RAM coset-doubling programs -/

/-- Load parameters and array base pointers for coset-doubling (`12` instructions). -/
private def setupCode : Code .standard 20 := ram[
  rZero ← #0;
  rOne ← #1;
  rThree ← #3;
  rN ← *rOne;
  rTmp1 ← #2;
  rThr ← *rTmp1;
  rTwoN ← rOne <<< rN;
  rTmp1 ← #4;
  rMarkBase ← rTwoN + rTmp1;
  rCosetBase ← rMarkBase + rTwoN;
  rI ← #0;
  rSize ← #0 ]

/-- Find the first `true` entry `v₀` of the truth table and initialize `{v₀}`. -/
private def findFirstBody : Code .standard 20 := ram[
  rTmp1 ← rThree + rI;
  rTmp2 ← *rTmp1;
  if rTmp2 = rZero then [
    rI ← rI + rOne
  ] else [
    rV0 ← rI;
    *rCosetBase ← rI;
    rTmp1 ← rMarkBase + rI;
    *rTmp1 ← rOne;
    rSize ← rOne;
    rDim ← rZero;
    rOk ← rOne;
    rDst ← rI + rOne;
    rI ← rTwoN
  ] ]

/-- Inner coset-doubling step verifying `table[coset[k] ^^^ δ] = 1` and appending to `coset`. -/
private def doubleStepBody : Code .standard 20 := ram[
  rTmp1 ← rCosetBase + rK;
  rTmp2 ← *rTmp1;
  rU ← rTmp2 ^^^ rDelta;
  rTmp1 ← rThree + rU;
  rTmp2 ← *rTmp1;
  if rTmp2 = rZero then [
    rOk ← rZero;
    rK ← rSize
  ] else [
    rTmp1 ← rDst + rK;
    *rTmp1 ← rU;
    rTmp1 ← rMarkBase + rU;
    *rTmp1 ← rOne;
    rK ← rK + rOne
  ] ]

/-- Coset-doubling sub-block inside `scanBody` when `table[i] = 1` and `marked[i] = 0`. -/
private def scanDoubleCode : Code .standard 20 := ram[
  rDelta ← rI ^^^ rV0;
  rDst ← rCosetBase + rSize;
  rK ← #0;
  while rK < rSize do [ ⟪doubleStepBody⟫ ];
  if rOk = rZero then [
    rI ← rTwoN
  ] else [
    rSize ← rSize + rSize;
    rDim ← rDim + rOne;
    rI ← rI + rOne
  ] ]

/-- Outer coset-doubling scan step at index `rI`. -/
private def scanBody : Code .standard 20 := ram[
  rTmp1 ← rThree + rI;
  rTmp2 ← *rTmp1;
  if rTmp2 = rZero then [
    rI ← rI + rOne
  ] else [
    rTmp1 ← rMarkBase + rI;
    rTmp2 ← *rTmp1;
    if rTmp2 = rOne then [
      rI ← rI + rOne
    ] else [
      ⟪scanDoubleCode⟫
    ]
  ] ]

/-- Complete `O(2 ^ n)` coset-doubling Word-RAM decider for `AffineSubspaceMCSP`. -/
private def mainCode : Code .standard 20 := ram[
  ⟪setupCode⟫;
  while rI < rTwoN do [ ⟪findFirstBody⟫ ];
  if rSize = rZero then [
    rOut ← rZero
  ] else [
    rI ← rDst;
    while rI < rTwoN do [ ⟪scanBody⟫ ];
    if rOk = rZero then [
      rOut ← rZero
    ] else [
      rTmp1 ← rN - rDim;
      if rThr < rTmp1 then [ rOut ← rZero ] else [ rOut ← rOne ]
    ]
  ] ]

private theorem preserves_base_findFirstBody {i : Fin 20} (h1 : 1 ≤ i.val) (h2 : i.val ≤ 8) :
    findFirstBody.Preserves i := by
  revert i h1 h2
  decide

private theorem preserves_base_doubleStepBody {i : Fin 20} (h1 : 1 ≤ i.val) (h2 : i.val ≤ 8) :
    doubleStepBody.Preserves i := by
  revert i h1 h2
  decide

private theorem exec_setupCode (x : MCSP.Instance) {w : ℕ} (hw : x.arity + 4 ≤ w) :
    ∃ y, ExecWithin w setupCode (.init (encodeMCSPWords x)) y 12 ∧
      AffineBase x y ∧ y.regs rI = 0 ∧ y.regs rSize = 0 ∧
      y.mem = (Data.init (encodeMCSPWords x) : Data 20).mem := by
  obtain ⟨hf0, hf1, hf2, hf3, hf4, hf2n, hfm, hfc⟩ := setup_fits_common hw
  wram_exec [setupCode, init_mem_one x, init_mem_two x, Nat.shiftLeft_eq, one_mul]
  refine ⟨?_, by wram_simp, by wram_simp, rfl⟩
  exact
    { zero := by wram_simp
      one := by wram_simp
      three := by wram_simp
      n := by wram_simp
      thr := by wram_simp
      twoN := by wram_simp
      markB := by wram_simp [markBase]
      cosetB := by
        wram_simp [cosetBase]
        omega }

/-! ### Loop invariants and coset-doubling execution proofs -/

/-- Ghost state for the coset-doubling invariant during Phase 2 (`scanBody`). -/
private structure CosetInv (x : MCSP.Instance) (v0 : ℕ)
    (V : Submodule Bool (BitString x.arity)) (d : Data 20) : Prop where
  base : AffineBase x d
  v0_lt : v0 < 2 ^ x.arity
  rV0_eq : d.regs rV0 = v0
  rDim_eq : d.regs rDim = Module.finrank Bool V
  rSize_eq : d.regs rSize = 2 ^ Module.finrank Bool V
  rI_le : d.regs rI ≤ 2 ^ x.arity
  rOk_le : d.regs rOk ≤ 1
  ok0_exit : d.regs rOk = 0 → d.regs rI = 2 ^ x.arity
  not_aff : d.regs rOk = 0 → x ∉ AffineSubspaceMCSP
  table_eq : ∀ j (hj : j < 2 ^ x.arity), d.mem (3 + j) = (x.table ⟨j, hj⟩).toNat
  ok_coset_lt : d.regs rOk = 1 → ∀ k < 2 ^ Module.finrank Bool V,
    d.mem (cosetBase x.arity + k) < 2 ^ x.arity
  ok_coset_mem : d.regs rOk = 1 → ∀ k < 2 ^ Module.finrank Bool V,
    decodeBit x.arity (d.mem (cosetBase x.arity + k)) + decodeBit x.arity v0 ∈ V
  ok_coset_inj : d.regs rOk = 1 → ∀ k₁ < 2 ^ Module.finrank Bool V,
    ∀ k₂ < 2 ^ Module.finrank Bool V,
      d.mem (cosetBase x.arity + k₁) = d.mem (cosetBase x.arity + k₂) → k₁ = k₂
  ok_coset_true : d.regs rOk = 1 → ∀ k < 2 ^ Module.finrank Bool V,
    x.function (decodeBit x.arity (d.mem (cosetBase x.arity + k))) = true
  ok_mark : d.regs rOk = 1 → ∀ u < 2 ^ x.arity,
    d.mem (markBase x.arity + u) ≤ 1 ∧
      (d.mem (markBase x.arity + u) = 1 ↔ decodeBit x.arity u + decodeBit x.arity v0 ∈ V)
  ok_covered : d.regs rOk = 1 → ∀ j, j < d.regs rI → ∀ (hjN : j < 2 ^ x.arity),
    x.table ⟨j, hjN⟩ = true → decodeBit x.arity j + decodeBit x.arity v0 ∈ V

private theorem coset_surj_of_inv {x : MCSP.Instance} {v0 : ℕ}
    {V : Submodule Bool (BitString x.arity)} {d : Data 20}
    (hInv : CosetInv x v0 V d) (hok : d.regs rOk = 1) :
    ∀ u < 2 ^ x.arity, decodeBit x.arity u + decodeBit x.arity v0 ∈ V →
      ∃ k < 2 ^ Module.finrank Bool V, d.mem (cosetBase x.arity + k) = u := by
  let S := 2 ^ Module.finrank Bool V
  let f : Fin S → V := fun k =>
    ⟨decodeBit x.arity (d.mem (cosetBase x.arity + k.val)) + decodeBit x.arity v0,
      hInv.ok_coset_mem hok k.val k.isLt⟩
  have hinj : Function.Injective f := by
    intro k₁ k₂ heq
    have hval := congrArg Subtype.val heq
    dsimp only [f] at hval
    have hdec : decodeBit x.arity (d.mem (cosetBase x.arity + k₁.val)) =
        decodeBit x.arity (d.mem (cosetBase x.arity + k₂.val)) := by
      have h1 := congrArg (· + decodeBit x.arity v0) hval
      simpa only [add_assoc, BitString.add_self, add_zero] using h1
    exact Fin.ext (hInv.ok_coset_inj hok k₁.val k₁.isLt k₂.val k₂.isLt
      (decodeBit_injective (hInv.ok_coset_lt hok k₁.val k₁.isLt)
        (hInv.ok_coset_lt hok k₂.val k₂.isLt) hdec))
  have hcard : Nat.card (Fin S) = Nat.card V := by
    rw [Nat.card_fin, BitString.natCard_submodule_bool V]
  have e : Fin S ≃ V := Nonempty.some (Finite.card_eq.mp hcard)
  have hbij : Function.Bijective (e.symm ∘ f) :=
    Finite.injective_iff_bijective.mp (e.symm.injective.comp hinj)
  have hsurj : Function.Surjective f := fun v => by
    obtain ⟨k, hk⟩ := hbij.2 (e.symm v)
    exact ⟨k, e.symm.injective hk⟩
  intro u hu hmem
  obtain ⟨k, hk⟩ := hsurj ⟨decodeBit x.arity u + decodeBit x.arity v0, hmem⟩
  have hval := congrArg Subtype.val hk
  dsimp only [f] at hval
  have hdec : decodeBit x.arity (d.mem (cosetBase x.arity + k.val)) = decodeBit x.arity u := by
    have h1 := congrArg (· + decodeBit x.arity v0) hval
    simpa only [add_assoc, BitString.add_self, add_zero] using h1
  exact ⟨k.val, k.isLt, decodeBit_injective (hInv.ok_coset_lt hok k.val k.isLt) hu hdec⟩

/-- Inner loop invariant for `doubleStepBody` doubling `coset[0..S)` along `curI ^^^ v0`. -/
private structure DoubleInv (x : MCSP.Instance) (v0 curI : ℕ)
    (V : Submodule Bool (BitString x.arity)) (d0 : Data 20) (st : ℕ × ℕ) (d : Data 20) : Prop where
  k_le : st.1 ≤ 2 ^ Module.finrank Bool V
  ok_le : st.2 ≤ 1
  base : AffineBase x d
  rI_eq : d.regs rI = curI
  rV0_eq : d.regs rV0 = v0
  rSize_eq : d.regs rSize = 2 ^ Module.finrank Bool V
  rDim_eq : d.regs rDim = Module.finrank Bool V
  rDelta_eq : d.regs rDelta = curI ^^^ v0
  rDst_eq : d.regs rDst = cosetBase x.arity + 2 ^ Module.finrank Bool V
  rOk_eq : d.regs rOk = st.2
  fail_rK : st.2 = 0 → d.regs rK = 2 ^ Module.finrank Bool V
  fail_not_aff : st.2 = 0 → x ∉ AffineSubspaceMCSP
  ok_rK : st.2 = 1 → d.regs rK = st.1
  ok_old : st.2 = 1 → ∀ j < 2 ^ Module.finrank Bool V,
    d.mem (cosetBase x.arity + j) = d0.mem (cosetBase x.arity + j)
  ok_new : st.2 = 1 → ∀ j < st.1,
    d.mem (cosetBase x.arity + (2 ^ Module.finrank Bool V + j)) =
      d0.mem (cosetBase x.arity + j) ^^^ (curI ^^^ v0)
  ok_new_true : st.2 = 1 → ∀ j < st.1,
    x.function (decodeBit x.arity (d0.mem (cosetBase x.arity + j) ^^^ (curI ^^^ v0))) = true
  ok_mark : st.2 = 1 → ∀ u < 2 ^ x.arity, d.mem (markBase x.arity + u) ≤ 1 ∧
    (d.mem (markBase x.arity + u) = 1 ↔
      decodeBit x.arity u + decodeBit x.arity v0 ∈ V ∨
        ∃ j < st.1, d0.mem (cosetBase x.arity + j) ^^^ (curI ^^^ v0) = u)
  table_eq : ∀ j (hj : j < 2 ^ x.arity), d.mem (3 + j) = (x.table ⟨j, hj⟩).toNat

private theorem exec_doubleStepBody_fail (x : MCSP.Instance) {w v0 curI k : ℕ}
    {V : Submodule Bool (BitString x.arity)} (hw : x.arity + 4 ≤ w)
    (hcurI_true : x.function (decodeBit x.arity curI) = true)
    (hv0_true : x.function (decodeBit x.arity v0) = true)
    (hk_lt : k < 2 ^ Module.finrank Bool V)
    {d0 d : Data 20} (hInv : CosetInv x v0 V d0) (hok0 : d0.regs rOk = 1)
    (hIn : DoubleInv x v0 curI V d0 (k, 1) d)
    {hu_lt : d0.mem (cosetBase x.arity + k) ^^^ (curI ^^^ v0) < 2 ^ x.arity}
    (hu_val : x.table ⟨d0.mem (cosetBase x.arity + k) ^^^ (curI ^^^ v0), hu_lt⟩ = false) :
    ∃ y, ExecWithin w doubleStepBody d y 8 ∧ DoubleInv x v0 curI V d0 (k, 0) y := by
  set S := 2 ^ Module.finrank Bool V
  have hS_le : S ≤ 2 ^ x.arity := Nat.pow_le_pow_right Nat.two_pos (finrank_le_arity_bool V)
  set u := d0.mem (cosetBase x.arity + k) ^^^ (curI ^^^ v0)
  have hu_tab0 : d.mem (3 + u) = 0 := by simpa [u, hu_val] using hIn.table_eq u hu_lt
  have hnot_aff : x ∉ AffineSubspaceMCSP := by
    let cK := d0.mem (cosetBase x.arity + k)
    have hu_eq : decodeBit x.arity cK + decodeBit x.arity v0 + decodeBit x.arity curI =
        decodeBit x.arity u := by
      dsimp only [u, cK]
      rw [decodeBit_xor, decodeBit_xor]
      abel
    have hu_false : x.function (decodeBit x.arity cK + decodeBit x.arity v0 +
        decodeBit x.arity curI) = false := by
      rw [hu_eq, function_decodeBit x hu_lt]
      exact hu_val
    exact not_mem_affineSubspaceMCSP_of_three_point_fail x (hInv.ok_coset_true hok0 k hk_lt)
      hv0_true hcurI_true hu_false
  refine (WP.mono' (Q := fun y t => t ≤ 8 ∧
      y.regs rI = curI ∧ y.regs rV0 = v0 ∧
      y.regs rSize = S ∧ y.regs rDim = Module.finrank Bool V ∧
      y.regs rDelta = curI ^^^ v0 ∧ y.regs rDst = cosetBase x.arity + S ∧
      y.regs rOk = 0 ∧ y.regs rK = S ∧
      ∀ j (hj : j < 2 ^ x.arity), y.mem (3 + j) = (x.table ⟨j, hj⟩).toNat) ?_
    (fun y t he ⟨ht, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ =>
      ⟨ht,
        { k_le := by omega
          ok_le := by omega
          base := AffineBase.of_preserves hIn.base he (fun _ => preserves_base_doubleStepBody)
          rI_eq := h1, rV0_eq := h2, rSize_eq := h3, rDim_eq := h4
          rDelta_eq := h5, rDst_eq := h6, rOk_eq := h7
          fail_rK := fun _ => h8
          fail_not_aff := fun _ => hnot_aff
          ok_rK := fun h => by omega
          ok_old := fun h => by omega
          ok_new := fun h => by omega
          ok_new_true := fun h => by omega
          ok_mark := fun h => by omega
          table_eq := h9 }⟩)).exists_execWithin
  wram_exec [doubleStepBody, affine_addr_fits hw, hIn.base.cosetB, hIn.base.three, hIn.base.zero,
    hIn.ok_rK rfl, hIn.rDelta_eq, hIn.rSize_eq, hIn.ok_old rfl k hk_lt, hu_tab0]
  exact ⟨by wram_simp [hIn.rI_eq], by wram_simp [hIn.rV0_eq], by wram_simp [hIn.rSize_eq, S],
    by wram_simp [hIn.rDim_eq], by wram_simp [hIn.rDelta_eq], by wram_simp [hIn.rDst_eq, S],
    by wram_simp, by wram_simp [S], hIn.table_eq⟩

private theorem exec_doubleStepBody_ok (x : MCSP.Instance) {w v0 curI k : ℕ}
    {V : Submodule Bool (BitString x.arity)} (hw : x.arity + 4 ≤ w)
    (h2S_le : 2 * 2 ^ Module.finrank Bool V ≤ 2 ^ x.arity)
    (hk_lt : k < 2 ^ Module.finrank Bool V)
    {d0 d : Data 20} (hIn : DoubleInv x v0 curI V d0 (k, 1) d)
    {hu_lt : d0.mem (cosetBase x.arity + k) ^^^ (curI ^^^ v0) < 2 ^ x.arity}
    (hu_true : x.table ⟨d0.mem (cosetBase x.arity + k) ^^^ (curI ^^^ v0), hu_lt⟩ = true) :
    ∃ y, ExecWithin w doubleStepBody d y 12 ∧ DoubleInv x v0 curI V d0 (k + 1, 1) y := by
  set S := 2 ^ Module.finrank Bool V
  set u := d0.mem (cosetBase x.arity + k) ^^^ (curI ^^^ v0)
  have hu_tab1 : d.mem (3 + u) = 1 := by simpa [u, hu_true] using hIn.table_eq u hu_lt
  refine (WP.mono' (Q := fun y t => t ≤ 12 ∧
      y.regs rI = curI ∧ y.regs rV0 = v0 ∧
      y.regs rSize = S ∧ y.regs rDim = Module.finrank Bool V ∧
      y.regs rDelta = curI ^^^ v0 ∧ y.regs rDst = cosetBase x.arity + S ∧
      y.regs rOk = 1 ∧ y.regs rK = k + 1 ∧
      (∀ j < S, y.mem (cosetBase x.arity + j) = d0.mem (cosetBase x.arity + j)) ∧
      (∀ j < k + 1, y.mem (cosetBase x.arity + (S + j)) =
        d0.mem (cosetBase x.arity + j) ^^^ (curI ^^^ v0)) ∧
      (∀ j < k + 1, x.function (decodeBit x.arity
        (d0.mem (cosetBase x.arity + j) ^^^ (curI ^^^ v0))) = true) ∧
      (∀ z < 2 ^ x.arity, y.mem (markBase x.arity + z) ≤ 1 ∧
        (y.mem (markBase x.arity + z) = 1 ↔
          decodeBit x.arity z + decodeBit x.arity v0 ∈ V ∨
            ∃ j < k + 1, d0.mem (cosetBase x.arity + j) ^^^ (curI ^^^ v0) = z)) ∧
      ∀ j (hj : j < 2 ^ x.arity), y.mem (3 + j) = (x.table ⟨j, hj⟩).toNat) ?_
    (fun y t he ⟨ht, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ =>
      ⟨ht,
        { k_le := by omega
          ok_le := by omega
          base := AffineBase.of_preserves hIn.base he (fun _ => preserves_base_doubleStepBody)
          rI_eq := h1, rV0_eq := h2, rSize_eq := h3, rDim_eq := h4
          rDelta_eq := h5, rDst_eq := h6, rOk_eq := h7
          fail_rK := fun h => by omega
          fail_not_aff := fun h => by omega
          ok_rK := fun _ => h8
          ok_old := fun _ => h9
          ok_new := fun _ => h10
          ok_new_true := fun _ => h11
          ok_mark := fun _ => h12
          table_eq := h13 }⟩)).exists_execWithin
  wram_exec [doubleStepBody, affine_addr_fits hw, hIn.base.cosetB, hIn.base.three, hIn.base.zero,
    hIn.base.one, hIn.base.markB, hIn.ok_rK rfl, hIn.rDelta_eq, hIn.rSize_eq, hIn.rDst_eq,
    hIn.ok_old rfl k hk_lt, hu_tab1]
  refine ⟨by wram_simp [hIn.rI_eq], by wram_simp [hIn.rV0_eq], by wram_simp [hIn.rSize_eq, S],
    by wram_simp [hIn.rDim_eq], by wram_simp [hIn.rDelta_eq], by wram_simp [hIn.rDst_eq, S],
    by wram_simp [hIn.rOk_eq], by wram_simp,
    fun j hj => by
      update_simp
      exact hIn.ok_old rfl j hj,
    ?_, ?_, ?_,
    fun j hj => by
      update_simp
      exact hIn.table_eq j hj⟩
  · intro j hj
    by_cases hjk : j = k
    · subst hjk
      update_simp
    · update_simp
      exact hIn.ok_new rfl j (by omega)
  · intro j hj
    by_cases hjk : j = k
    · subst hjk
      change x.function (decodeBit x.arity u) = true
      rw [function_decodeBit x hu_lt]
      exact hu_true
    · exact hIn.ok_new_true rfl j (by omega)
  · intro z hz
    by_cases hzu : z = u
    · subst hzu
      update_simp
      exact ⟨le_rfl, ⟨fun _ => Or.inr ⟨k, Nat.lt_succ_self k, rfl⟩, fun _ => rfl⟩⟩
    · update_simp
      have hm := hIn.ok_mark rfl z hz
      refine ⟨hm.1, hm.2.trans ⟨?_, ?_⟩⟩
      · rintro (hv | ⟨j, hj, rfl⟩)
        · exact Or.inl hv
        · exact Or.inr ⟨j, by omega, rfl⟩
      · rintro (hv | ⟨j, hj, hjeq⟩)
        · exact Or.inl hv
        · by_cases hjk : j = k
          · subst hjk
            exact False.elim (hzu hjeq.symm)
          · exact Or.inr ⟨j, by omega, hjeq⟩

/-- Algebraic postcondition after a full successful coset doubling from `V` to
`V ⊔ span {decodeBit curI + decodeBit v0}`. -/
private theorem doubleLoop_post (x : MCSP.Instance) {v0 curI : ℕ}
    {V : Submodule Bool (BitString x.arity)} (hi_lt : curI < 2 ^ x.arity)
    (hnotV : decodeBit x.arity curI + decodeBit x.arity v0 ∉ V)
    {d0 y : Data 20} (hInv : CosetInv x v0 V d0) (hok0 : d0.regs rOk = 1)
    (hyOld : ∀ j < 2 ^ Module.finrank Bool V,
      y.mem (cosetBase x.arity + j) = d0.mem (cosetBase x.arity + j))
    (hyNew : ∀ j < 2 ^ Module.finrank Bool V,
      y.mem (cosetBase x.arity + (2 ^ Module.finrank Bool V + j)) =
        d0.mem (cosetBase x.arity + j) ^^^ (curI ^^^ v0))
    (hyNewT : ∀ j < 2 ^ Module.finrank Bool V,
      x.function (decodeBit x.arity (d0.mem (cosetBase x.arity + j) ^^^ (curI ^^^ v0))) = true)
    (hyMark : ∀ u < 2 ^ x.arity, y.mem (markBase x.arity + u) ≤ 1 ∧
      (y.mem (markBase x.arity + u) = 1 ↔
        decodeBit x.arity u + decodeBit x.arity v0 ∈ V ∨
          ∃ j < 2 ^ Module.finrank Bool V,
            d0.mem (cosetBase x.arity + j) ^^^ (curI ^^^ v0) = u)) :
    (∀ k < 2 * 2 ^ Module.finrank Bool V, y.mem (cosetBase x.arity + k) < 2 ^ x.arity) ∧
    (∀ k < 2 * 2 ^ Module.finrank Bool V,
      decodeBit x.arity (y.mem (cosetBase x.arity + k)) + decodeBit x.arity v0 ∈
        V ⊔ Submodule.span Bool {decodeBit x.arity curI + decodeBit x.arity v0}) ∧
    (∀ k₁ < 2 * 2 ^ Module.finrank Bool V, ∀ k₂ < 2 * 2 ^ Module.finrank Bool V,
      y.mem (cosetBase x.arity + k₁) = y.mem (cosetBase x.arity + k₂) → k₁ = k₂) ∧
    (∀ k < 2 * 2 ^ Module.finrank Bool V,
      x.function (decodeBit x.arity (y.mem (cosetBase x.arity + k))) = true) ∧
    (∀ u < 2 ^ x.arity, y.mem (markBase x.arity + u) ≤ 1 ∧
      (y.mem (markBase x.arity + u) = 1 ↔
        decodeBit x.arity u + decodeBit x.arity v0 ∈
          V ⊔ Submodule.span Bool {decodeBit x.arity curI + decodeBit x.arity v0})) := by
  set S := 2 ^ Module.finrank Bool V
  set δ := decodeBit x.arity curI + decodeBit x.arity v0
  set V' := V ⊔ Submodule.span Bool {δ}
  have hdelta_dec : decodeBit x.arity (curI ^^^ v0) = δ := decodeBit_xor
  have hdelta_lt : curI ^^^ v0 < 2 ^ x.arity := Nat.xor_lt_two_pow hi_lt hInv.v0_lt
  have hy_new : ∀ k, S ≤ k → k < 2 * S →
      y.mem (cosetBase x.arity + k) = d0.mem (cosetBase x.arity + (k - S)) ^^^ (curI ^^^ v0) := by
    intro k hk1 hk2
    conv_lhs => rw [← Nat.add_sub_of_le hk1]
    exact hyNew (k - S) (by omega)
  have hcancel : ∀ a b : BitString x.arity, a + δ + b + δ = a + b := fun a b => by
    rw [add_right_comm a δ b, add_assoc, BitString.add_self, add_zero]
  have hcoset : ∀ k < 2 * S,
      y.mem (cosetBase x.arity + k) < 2 ^ x.arity ∧
      decodeBit x.arity (y.mem (cosetBase x.arity + k)) + decodeBit x.arity v0 ∈ V' ∧
      x.function (decodeBit x.arity (y.mem (cosetBase x.arity + k))) = true := by
    intro k hk
    by_cases hkS : k < S
    · rw [hyOld k hkS, mem_sup_span_singleton_bool]
      exact ⟨hInv.ok_coset_lt hok0 k hkS, Or.inl (hInv.ok_coset_mem hok0 k hkS),
        hInv.ok_coset_true hok0 k hkS⟩
    · rw [hy_new k (by omega) hk]
      refine ⟨Nat.xor_lt_two_pow (hInv.ok_coset_lt hok0 (k - S) (by omega)) hdelta_lt, ?_,
        hyNewT (k - S) (by omega)⟩
      rw [mem_sup_span_singleton_bool, decodeBit_xor, hdelta_dec, hcancel]
      exact Or.inr (hInv.ok_coset_mem hok0 (k - S) (by omega))
  -- Verify injectivity across old/new halves and equivalence of the updated mark bitmap.
  refine ⟨fun k hk => (hcoset k hk).1, fun k hk => (hcoset k hk).2.1, ?_,
    fun k hk => (hcoset k hk).2.2, ?_⟩
  · intro k₁ hk₁ k₂ hk₂ heq
    wlog hle : k₁ ≤ k₂ generalizing k₁ k₂
    · exact (this k₂ hk₂ k₁ hk₁ heq.symm (by omega)).symm
    by_cases h1 : k₁ < S <;> by_cases h2 : k₂ < S
    · rw [hyOld k₁ h1, hyOld k₂ h2] at heq
      exact hInv.ok_coset_inj hok0 k₁ h1 k₂ h2 heq
    · rw [hyOld k₁ h1, hy_new k₂ (by omega) hk₂] at heq
      have hδ_eq : δ =
          (decodeBit x.arity (d0.mem (cosetBase x.arity + k₁)) + decodeBit x.arity v0) +
          (decodeBit x.arity (d0.mem (cosetBase x.arity + (k₂ - S))) + decodeBit x.arity v0) := by
        rw [heq, decodeBit_xor, hdelta_dec, add_right_comm _ δ, add_comm _ δ, add_assoc,
          BitString.add_self, add_zero]
      exact False.elim (hnotV (show δ ∈ V from hδ_eq ▸
        V.add_mem (hInv.ok_coset_mem hok0 k₁ h1) (hInv.ok_coset_mem hok0 (k₂ - S) (by omega))))
    · omega
    · rw [hy_new k₁ (by omega) hk₁, hy_new k₂ (by omega) hk₂] at heq
      have hxor : d0.mem (cosetBase x.arity + (k₁ - S)) =
          d0.mem (cosetBase x.arity + (k₂ - S)) := by
        simpa only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] using
          congrArg (· ^^^ (curI ^^^ v0)) heq
      have := hInv.ok_coset_inj hok0 (k₁ - S) (by omega) (k₂ - S) (by omega) hxor
      omega
  · intro u hu
    refine ⟨(hyMark u hu).1, (hyMark u hu).2.trans ?_⟩
    rw [mem_sup_span_singleton_bool]
    refine or_congr_right ⟨fun ⟨j, hj, hju⟩ => ?_, fun hvd => ?_⟩
    · rw [← hju, decodeBit_xor, hdelta_dec, hcancel]
      exact hInv.ok_coset_mem hok0 j hj
    · obtain ⟨j, hj, hjeq⟩ := coset_surj_of_inv hInv hok0 (u ^^^ (curI ^^^ v0))
        (Nat.xor_lt_two_pow hu hdelta_lt) (by rwa [decodeBit_xor, hdelta_dec, add_right_comm])
      exact ⟨j, hj, by rw [hjeq, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]⟩

private theorem exec_doubleLoop (x : MCSP.Instance) {w v0 curI : ℕ}
    {V : Submodule Bool (BitString x.arity)}
    (hw : x.arity + 4 ≤ w) (hi_lt : curI < 2 ^ x.arity)
    (hi_true : x.table ⟨curI, hi_lt⟩ = true)
    (hnotV : decodeBit x.arity curI + decodeBit x.arity v0 ∉ V)
    {d0 : Data 20} (hInv : CosetInv x v0 V d0) (hok0 : d0.regs rOk = 1)
    (hd0_rI : d0.regs rI = curI)
    (hd0_rDelta : d0.regs rDelta = curI ^^^ v0)
    (hd0_rDst : d0.regs rDst = cosetBase x.arity + 2 ^ Module.finrank Bool V)
    (hd0_rK : d0.regs rK = 0) :
    ∃ y t, ExecWithin w (.loop (.lt rK rSize) doubleStepBody) d0 y t ∧
      AffineBase x y ∧ y.regs rI = curI ∧ y.regs rV0 = v0 ∧
      y.regs rSize = 2 ^ Module.finrank Bool V ∧ y.regs rDim = Module.finrank Bool V ∧
      y.regs rOk ≤ 1 ∧
      (∀ j (hj : j < 2 ^ x.arity), y.mem (3 + j) = (x.table ⟨j, hj⟩).toNat) ∧
      (y.regs rOk = 0 → t ≤ 14 * 2 ^ Module.finrank Bool V ∧ x ∉ AffineSubspaceMCSP) ∧
      (y.regs rOk = 1 → t ≤ 14 * 2 ^ Module.finrank Bool V + 2 ∧
        (∀ k < 2 * 2 ^ Module.finrank Bool V, y.mem (cosetBase x.arity + k) < 2 ^ x.arity) ∧
        (∀ k < 2 * 2 ^ Module.finrank Bool V,
          decodeBit x.arity (y.mem (cosetBase x.arity + k)) + decodeBit x.arity v0 ∈
            V ⊔ Submodule.span Bool {decodeBit x.arity curI + decodeBit x.arity v0}) ∧
        (∀ k₁ < 2 * 2 ^ Module.finrank Bool V, ∀ k₂ < 2 * 2 ^ Module.finrank Bool V,
          y.mem (cosetBase x.arity + k₁) = y.mem (cosetBase x.arity + k₂) → k₁ = k₂) ∧
        (∀ k < 2 * 2 ^ Module.finrank Bool V,
          x.function (decodeBit x.arity (y.mem (cosetBase x.arity + k))) = true) ∧
        (∀ u < 2 ^ x.arity, y.mem (markBase x.arity + u) ≤ 1 ∧
          (y.mem (markBase x.arity + u) = 1 ↔
            decodeBit x.arity u + decodeBit x.arity v0 ∈
              V ⊔ Submodule.span Bool {decodeBit x.arity curI + decodeBit x.arity v0}))) := by
  set S := 2 ^ Module.finrank Bool V
  set δ := decodeBit x.arity curI + decodeBit x.arity v0
  set V' := V ⊔ Submodule.span Bool {δ}
  have h2S_le : 2 * S ≤ 2 ^ x.arity := two_mul_two_pow_finrank_le_of_notMem V hnotV
  have hv0_true : x.function (decodeBit x.arity v0) = true := by
    obtain ⟨k0, hk0, hmem0⟩ := coset_surj_of_inv hInv hok0 v0 hInv.v0_lt
      (BitString.add_self _ ▸ V.zero_mem)
    rw [← hmem0]
    exact hInv.ok_coset_true hok0 k0 hk0
  have hcurI_true : x.function (decodeBit x.arity curI) = true := by
    rw [function_decodeBit x hi_lt]
    exact hi_true
  -- Prove the doubling loop by induction on remaining iterations `rem = S - k`.
  have hrec : ∀ rem k (d : Data 20), k + rem = S → DoubleInv x v0 curI V d0 (k, 1) d →
      ∃ y t, ExecWithin w (.loop (.lt rK rSize) doubleStepBody) d y t ∧
        (∃ st', DoubleInv x v0 curI V d0 st' y ∧ ¬Cond.Holds (.lt rK rSize) y ∧
          (y.regs rOk = 0 → t ≤ 14 * rem) ∧
          (y.regs rOk = 1 → t ≤ 14 * rem + 2 ∧ st' = (S, 1))) := by
    intro rem
    induction rem with
    | zero =>
      intro k d hsum hIn
      obtain rfl : k = S := by omega
      have hcond : ¬Cond.Holds (.lt rK rSize) d := by
        simp only [Cond.holds_lt, hIn.rSize_eq, hIn.ok_rK rfl]
        omega
      exact ⟨d, 2, ExecWithin.loop_exit hcond, ⟨(S, 1), hIn, hcond,
        fun h0 => absurd h0 (by linarith [hIn.rOk_eq]), fun _ => ⟨le_rfl, rfl⟩⟩⟩
    | succ rem ih =>
      intro k d hsum hIn
      have hk_lt : k < S := by omega
      have hcond : Cond.Holds (.lt rK rSize) d := by
        simp only [Cond.holds_lt, hIn.rSize_eq, hIn.ok_rK rfl]
        exact hk_lt
      have hu_lt := Nat.xor_lt_two_pow (hInv.ok_coset_lt hok0 k hk_lt)
        (Nat.xor_lt_two_pow hi_lt hInv.v0_lt)
      by_cases hu_val : x.table ⟨d0.mem (cosetBase x.arity + k) ^^^ (curI ^^^ v0), hu_lt⟩ = false
      · obtain ⟨y, he_step, hIy⟩ :=
          exec_doubleStepBody_fail x hw hcurI_true hv0_true hk_lt hInv hok0 hIn hu_val
        have hexit : ¬Cond.Holds (.lt rK rSize) y := by
          simp only [Cond.holds_lt, hIy.rSize_eq, hIy.fail_rK rfl]
          omega
        exact ⟨y, 12, ExecWithin.loop_once hcond he_step hexit, ⟨(k, 0), hIy, hexit,
          fun _ => by omega, fun h1 => absurd h1 (by linarith [hIy.rOk_eq])⟩⟩
      · have hu_true : x.table ⟨_, hu_lt⟩ = true := by cases h : x.table ⟨_, hu_lt⟩ <;> simp_all
        obtain ⟨y1, he1, hIy1⟩ :=
          exec_doubleStepBody_ok x hw h2S_le hk_lt hIn hu_true
        obtain ⟨y2, t2, he2, st', hIst', hexit, hfail, hsucc⟩ := ih (k + 1) y1 (by omega) hIy1
        refine ⟨y2, 12 + t2 + 2, ExecWithin.loop_iter hcond he1 he2, ⟨st', hIst', hexit,
          fun h0 => by linarith [hfail h0], fun h1 => ?_⟩⟩
        obtain ⟨ht2, hst⟩ := hsucc h1
        exact ⟨by omega, hst⟩
  have hIn0 : DoubleInv x v0 curI V d0 (0, 1) d0 :=
    { k_le := Nat.zero_le S
      ok_le := le_rfl
      base := hInv.base
      rI_eq := hd0_rI
      rV0_eq := hInv.rV0_eq
      rSize_eq := hInv.rSize_eq
      rDim_eq := hInv.rDim_eq
      rDelta_eq := hd0_rDelta
      rDst_eq := hd0_rDst
      rOk_eq := hok0
      fail_rK := fun h => by omega
      fail_not_aff := fun h => by omega
      ok_rK := fun _ => hd0_rK
      ok_old := fun _ _ _ => rfl
      ok_new := fun _ _ h => by omega
      ok_new_true := fun _ _ h => by omega
      ok_mark := fun _ u hu => by
        have hm := hInv.ok_mark hok0 u hu
        exact ⟨hm.1, hm.2.trans (by simp only [Nat.not_lt_zero, false_and, exists_false,
          or_false])⟩
      table_eq := hInv.table_eq }
  obtain ⟨y, t, he, st', hIst', _, hfail, hsucc⟩ := hrec S 0 d0 (Nat.zero_add S) hIn0
  refine ⟨y, t, he, hIst'.base, hIst'.rI_eq, hIst'.rV0_eq, hIst'.rSize_eq, hIst'.rDim_eq, ?_,
    hIst'.table_eq, ?_, ?_⟩
  · have := hIst'.ok_le
    have := hIst'.rOk_eq
    omega
  · intro hok
    have hrok := hIst'.rOk_eq
    exact ⟨hfail hok, hIst'.fail_not_aff (by omega)⟩
  · intro hok
    obtain ⟨ht_le, rfl⟩ := hsucc hok
    exact ⟨ht_le, doubleLoop_post x hi_lt hnotV hInv hok0 (hIst'.ok_old rfl)
      (hIst'.ok_new rfl) (hIst'.ok_new_true rfl) (hIst'.ok_mark rfl)⟩

/-! ### Amortized linear-potential scan (`scanDoubleCode`, `scanBody`) -/

private noncomputable def scanPot (n : ℕ) (V : Submodule Bool (BitString n)) (d : Data 20) : ℕ :=
  if d.regs rOk = 0 then 0 else 10 * (2 ^ n - d.regs rI) + 24 * (2 ^ n - 2 ^ Module.finrank Bool V)

private theorem CosetInv.set_scratch {x : MCSP.Instance} {v0 : ℕ}
    {V : Submodule Bool (BitString x.arity)} {d : Data 20} (hInv : CosetInv x v0 V d)
    {r : Fin 20} (hr : 15 ≤ r.val) (v : ℕ) : CosetInv x v0 V (d.set r v) := by
  have hne : ∀ s : Fin 20, s.val ≤ 14 → s ≠ r := fun s hs h => by
    subst h
    omega
  exact
    { base := hInv.base.st (Or.inr (by omega)) v
      v0_lt := hInv.v0_lt
      rV0_eq := by wram_simp [hne rV0 (by decide), hInv.rV0_eq]
      rDim_eq := by wram_simp [hne rDim (by decide), hInv.rDim_eq]
      rSize_eq := by wram_simp [hne rSize (by decide), hInv.rSize_eq]
      rI_le := by wram_simp [hne rI (by decide), hInv.rI_le]
      rOk_le := by wram_simp [hne rOk (by decide), hInv.rOk_le]
      ok0_exit := fun h0 => by
        wram_simp [hne rOk (by decide), hne rI (by decide)] at h0 ⊢
        exact hInv.ok0_exit h0
      not_aff := fun h0 => by
        wram_simp [hne rOk (by decide)] at h0
        exact hInv.not_aff h0
      table_eq := hInv.table_eq
      ok_coset_lt := fun h1 => hInv.ok_coset_lt (by simpa [hne rOk (by decide)] using h1)
      ok_coset_mem := fun h1 => hInv.ok_coset_mem (by simpa [hne rOk (by decide)] using h1)
      ok_coset_inj := fun h1 => hInv.ok_coset_inj (by simpa [hne rOk (by decide)] using h1)
      ok_coset_true := fun h1 => hInv.ok_coset_true (by simpa [hne rOk (by decide)] using h1)
      ok_mark := fun h1 => hInv.ok_mark (by simpa [hne rOk (by decide)] using h1)
      ok_covered := fun h1 j hj =>
        hInv.ok_covered (by simpa [hne rOk (by decide)] using h1) j
          (by simpa [hne rI (by decide)] using hj) }

private theorem CosetInv.advance_i {x : MCSP.Instance} {v0 : ℕ}
    {V : Submodule Bool (BitString x.arity)} {d : Data 20} (hInv : CosetInv x v0 V d)
    (hok : d.regs rOk = 1) (hi_lt : d.regs rI < 2 ^ x.arity)
    (hcov : x.table ⟨d.regs rI, hi_lt⟩ = true →
      decodeBit x.arity (d.regs rI) + decodeBit x.arity v0 ∈ V) :
    CosetInv x v0 V (d.set rI (d.regs rI + 1)) :=
  { base := hInv.base.st (Or.inr (by decide)) _
    v0_lt := hInv.v0_lt
    rV0_eq := by wram_simp [hInv.rV0_eq]
    rDim_eq := by wram_simp [hInv.rDim_eq]
    rSize_eq := by wram_simp [hInv.rSize_eq]
    rI_le := by
      wram_simp
      omega
    rOk_le := by wram_simp [hok]
    ok0_exit := fun h0 => by wram_simp [hok] at h0
    not_aff := fun h0 => by wram_simp [hok] at h0
    table_eq := hInv.table_eq
    ok_coset_lt := fun _ => hInv.ok_coset_lt hok
    ok_coset_mem := fun _ => hInv.ok_coset_mem hok
    ok_coset_inj := fun _ => hInv.ok_coset_inj hok
    ok_coset_true := fun _ => hInv.ok_coset_true hok
    ok_mark := fun _ => hInv.ok_mark hok
    ok_covered := fun _ j hj hjN hjt => by
      wram_simp at hj
      by_cases hji : j = d.regs rI
      · subst hji
        exact hcov hjt
      · exact hInv.ok_covered hok j (by omega) hjN hjt }

/-- Execution of `scanDoubleCode` (Case C of `scanBody`): doubles `V` via `exec_doubleLoop`. -/
private theorem exec_scanDoubleCode (x : MCSP.Instance) {w v0 : ℕ}
    (hw : x.arity + 4 ≤ w) {V : Submodule Bool (BitString x.arity)} {d : Data 20}
    (hInv : CosetInv x v0 V d) (hok : d.regs rOk = 1)
    (hi_lt : d.regs rI < 2 ^ x.arity) (hval1 : x.table ⟨d.regs rI, hi_lt⟩ = true)
    (hmemV : decodeBit x.arity (d.regs rI) + decodeBit x.arity v0 ∉ V) :
    ∃ V' y t, ExecWithin w scanDoubleCode d y t ∧ CosetInv x v0 V' y ∧
      t + 10 + scanPot x.arity V' y ≤ scanPot x.arity V d := by
  set N := 2 ^ x.arity
  set curI := d.regs rI
  set S := 2 ^ Module.finrank Bool V
  have h2n : 1 ≤ N := Nat.one_le_two_pow
  have hS_pos : 1 ≤ S := Nat.one_le_two_pow
  have h2S_le : 2 * S ≤ N := two_mul_two_pow_finrank_le_of_notMem V hmemV
  have hxor_lt : curI ^^^ v0 < N := Nat.xor_lt_two_pow hi_lt hInv.v0_lt
  have hf_del : Fits w (curI ^^^ v0) := affine_addr_fits hw (by omega)
  have hf_dst : Fits w (cosetBase x.arity + S) := affine_addr_fits hw (by wram_omega)
  have hf_i1 : Fits w (curI + 1) := affine_addr_fits hw (by omega)
  have hf0 : Fits w 0 := fits_zero w
  have hpot_d : scanPot x.arity V d = 10 * (N - curI) + 24 * (N - S) := by
    simp only [scanPot, show d.regs rOk ≠ 0 by omega, ↓reduceIte, N, S, curI]
  let y6 := ((d.set rDelta (curI ^^^ v0)).set rDst (cosetBase x.arity + S)).set rK 0
  have hInv6 : CosetInv x v0 V y6 :=
    ((hInv.set_scratch (by decide) _).set_scratch (by decide) _).set_scratch (by decide) _
  obtain ⟨y7, t7, he7, hy7b, hy7I, hy7V0, hy7Sz, hy7Dim, hy7Ok, hy7Tab, hfail, hsucc⟩ :=
    exec_doubleLoop x hw hi_lt hval1 hmemV hInv6 (by wram_simp [y6, hok])
      (by wram_simp [y6, curI]) (by wram_simp [y6]) (by wram_simp [y6, S]) (by wram_simp [y6])
  by_cases hok7 : y7.regs rOk = 0
  · -- Doubling failed: jump `rI ← rTwoN` and discharge potential cleanly.
    obtain ⟨ht7, hnot_aff⟩ := hfail hok7
    have hrun : ∃ y8, ExecWithin w scanDoubleCode d y8 (3 + (t7 + 3)) ∧ y8 = y7.set rI N := by
      unfold scanDoubleCode
      refine (WP.seq ?_).exists_execWithin
      wram_exec [hInv.rV0_eq, hInv.base.cosetB, hInv.rSize_eq]
      wram_call he7
      wram_exec [hok7, hy7b.zero, hy7b.twoN]
      rfl
    obtain ⟨_, he8, hy8⟩ := hrun
    rw [hy8] at he8
    refine ⟨V, y7.set rI N, 3 + (t7 + 3), he8,
      { base := hy7b.st (Or.inr (by decide)) _, v0_lt := hInv.v0_lt
        rV0_eq := by wram_simp [hy7V0], rDim_eq := by wram_simp [hy7Dim]
        rSize_eq := by wram_simp [hy7Sz, S], rI_le := by wram_simp [N, le_rfl]
        rOk_le := by wram_simp [hok7], ok0_exit := fun _ => by wram_simp [N]
        not_aff := fun _ => hnot_aff, table_eq := hy7Tab
        ok_coset_lt := fun h1 => by wram_simp [hok7] at h1
        ok_coset_mem := fun h1 => by wram_simp [hok7] at h1
        ok_coset_inj := fun h1 => by wram_simp [hok7] at h1
        ok_coset_true := fun h1 => by wram_simp [hok7] at h1
        ok_mark := fun h1 => by wram_simp [hok7] at h1
        ok_covered := fun h1 => by wram_simp [hok7] at h1 }, ?_⟩
    rw [hpot_d]
    simp only [scanPot]
    wram_simp [hok7]
    omega
  · -- Doubling succeeded: double `rSize`, increment `rDim` and `rI`, and pay from potential drop.
    have hok7' : y7.regs rOk = 1 := by omega
    obtain ⟨ht7, hclt, hcmem, hcinj, hctrue, hmk⟩ := hsucc hok7'
    let V' := V ⊔ Submodule.span Bool {decodeBit x.arity curI + decodeBit x.arity v0}
    have hdim' : Module.finrank Bool V' = Module.finrank Bool V + 1 :=
      finrank_sup_span_singleton_of_notMem V hmemV
    have h2S_eq : 2 ^ Module.finrank Bool V' = 2 * S := by rw [hdim', pow_succ, mul_comm]
    have hf_2S : Fits w (S + S) := affine_addr_fits hw (by omega)
    have hf_dim1 : Fits w (Module.finrank Bool V + 1) :=
      affine_addr_fits hw (le_trans (hdim' ▸ finrank_le_arity_bool V')
        (Nat.lt_two_pow_self.le.trans (by omega)))
    let y10 := ((y7.set rSize (S + S)).set rDim (Module.finrank Bool V + 1)).set rI (curI + 1)
    have hrun : ∃ y8, ExecWithin w scanDoubleCode d y8 (3 + (t7 + 5)) ∧ y8 = y10 := by
      unfold scanDoubleCode
      refine (WP.seq ?_).exists_execWithin
      wram_exec [hInv.rV0_eq, hInv.base.cosetB, hInv.rSize_eq]
      wram_call he7
      wram_exec [hok7', hy7b.zero, hy7b.one, hy7Sz, hy7Dim, hy7I]
      rfl
    obtain ⟨_, he10, hy10⟩ := hrun
    rw [hy10] at he10
    refine ⟨V', y10, 3 + (t7 + 5), he10,
      { base := ((hy7b.st (Or.inr (by decide)) _).st (Or.inr (by decide)) _).st
          (Or.inr (by decide)) _
        v0_lt := hInv.v0_lt
        rV0_eq := by wram_simp [y10, hy7V0]
        rDim_eq := by wram_simp [y10, hdim']
        rSize_eq := by
          wram_simp [y10]
          omega
        rI_le := by
          wram_simp [y10]
          omega
        rOk_le := by wram_simp [y10, hok7']
        ok0_exit := fun h0 => by wram_simp [y10, hok7'] at h0
        not_aff := fun h0 => by wram_simp [y10, hok7'] at h0
        table_eq := hy7Tab
        ok_coset_lt := fun _ k hk => hclt k (h2S_eq ▸ hk)
        ok_coset_mem := fun _ k hk => hcmem k (h2S_eq ▸ hk)
        ok_coset_inj := fun _ k₁ hk₁ k₂ hk₂ => hcinj k₁ (h2S_eq ▸ hk₁) k₂ (h2S_eq ▸ hk₂)
        ok_coset_true := fun _ k hk => hctrue k (h2S_eq ▸ hk)
        ok_mark := fun _ => hmk
        ok_covered := fun _ j hj hjN hjt => by
          wram_simp [y10] at hj
          rw [mem_sup_span_singleton_bool]
          by_cases hji : j = curI
          · subst hji
            exact Or.inr (BitString.add_self _ ▸ V.zero_mem)
          · exact Or.inl (hInv.ok_covered hok j (by omega) hjN hjt) }, ?_⟩
    rw [hpot_d]
    simp only [scanPot, h2S_eq, N, S, y10]
    wram_simp [hok7']
    omega

/-- Execution of `scanBody` preserving `CosetInv` and paying via the linear potential
`10 * (N - i) + 24 * (N - size)`. -/
private theorem exec_scanBody (x : MCSP.Instance) {w v0 : ℕ}
    (hw : x.arity + 4 ≤ w) {V : Submodule Bool (BitString x.arity)} {d : Data 20}
    (hInv : CosetInv x v0 V d) (hcond : Cond.Holds (.lt rI rTwoN) d) (hok : d.regs rOk = 1) :
    ∃ V' y t, ExecWithin w scanBody d y t ∧ CosetInv x v0 V' y ∧
      t + 2 + scanPot x.arity V' y ≤ scanPot x.arity V d := by
  set N := 2 ^ x.arity
  set curI := d.regs rI
  have h2n : 1 ≤ N := Nat.one_le_two_pow
  have hi_lt : curI < N := by
    simp only [Cond.holds_lt, hInv.base.twoN] at hcond
    exact hcond
  have htab : d.mem (3 + curI) = (x.table ⟨curI, hi_lt⟩).toNat := hInv.table_eq curI hi_lt
  have hf_3i : Fits w (3 + curI) := affine_addr_fits hw (by omega)
  have hf_i1 : Fits w (curI + 1) := affine_addr_fits hw (by omega)
  have hf_mi : Fits w (markBase x.arity + curI) := affine_addr_fits hw (by wram_omega)
  have hpot_d : scanPot x.arity V d = 10 * (N - curI) + 24 * (N - 2 ^ Module.finrank Bool V) := by
    simp only [scanPot, show d.regs rOk ≠ 0 by omega, ↓reduceIte, N, curI]
  have hpot_inc : ∀ z : Data 20, z.regs rOk = 1 → z.regs rI = curI + 1 →
      scanPot x.arity V z = 10 * (N - (curI + 1)) + 24 * (N - 2 ^ Module.finrank Bool V) :=
    fun z h1 h2 => by simp only [scanPot, h1, h2, Nat.one_ne_zero, ↓reduceIte, N]
  let y1 := (d.set rTmp1 (3 + curI)).set rTmp2 (d.mem (3 + curI))
  have hInv1 : CosetInv x v0 V y1 :=
    (hInv.set_scratch (by decide) _).set_scratch (by decide) _
  by_cases hval : x.table ⟨curI, hi_lt⟩ = false
  · have htab0 : d.mem (3 + curI) = 0 := by simpa [hval] using htab
    have hI1 : y1.regs rI = curI := by wram_simp [y1, curI]
    refine ⟨V, y1.set rI (curI + 1), 4, ?_, ?_, ?_⟩
    · wram_exec [scanBody, hInv.base.three, hInv.base.zero, hInv.base.one, htab0]
    · simpa only [hI1] using hInv1.advance_i (by wram_simp [y1, hok]) (hI1.symm ▸ hi_lt)
        fun ht => Bool.noConfusion
          ((congrArg x.table (Fin.ext hI1 :
            (⟨y1.regs rI, hI1.symm ▸ hi_lt⟩ : Fin (2 ^ x.arity)) =
              (⟨curI, hi_lt⟩ : Fin (2 ^ x.arity))) ▸ ht).symm.trans hval)
    · rw [hpot_d, hpot_inc _ (by wram_simp [y1, hok]) (by wram_simp)]
      omega
  · have hval1 : x.table ⟨curI, hi_lt⟩ = true := by cases h : x.table ⟨curI, hi_lt⟩ <;> simp_all
    have htab1 : d.mem (3 + curI) = 1 := by simpa [hval1] using htab
    let y3 := (y1.set rTmp1 (markBase x.arity + curI)).set rTmp2 (d.mem (markBase x.arity + curI))
    have hInv3 : CosetInv x v0 V y3 :=
      (hInv1.set_scratch (by decide) _).set_scratch (by decide) _
    have hI3 : y3.regs rI = curI := by wram_simp [y3, y1, curI]
    by_cases hmemV : decodeBit x.arity curI + decodeBit x.arity v0 ∈ V
    · have hmk1 : d.mem (markBase x.arity + curI) = 1 := (hInv.ok_mark hok curI hi_lt).2.mpr hmemV
      refine ⟨V, y3.set rI (curI + 1), 8, ?_, ?_, ?_⟩
      · wram_exec [scanBody, hInv.base.three, hInv.base.zero, hInv.base.one, hInv.base.markB,
          htab1, hmk1]
      · simpa only [hI3] using hInv3.advance_i (by wram_simp [y3, y1, hok]) (hI3.symm ▸ hi_lt)
          (fun _ => by simpa only [hI3] using hmemV)
      · rw [hpot_d, hpot_inc _ (by wram_simp [y3, y1, hok]) (by wram_simp)]
        omega
    · have hmk0 : d.mem (markBase x.arity + curI) = 0 := by
        have hm := hInv.ok_mark hok curI hi_lt
        have hne1 : d.mem (markBase x.arity + curI) ≠ 1 := fun h => hmemV (hm.2.mp h)
        omega
      have hpot3 : scanPot x.arity V y3 = scanPot x.arity V d := by
        simp only [scanPot]
        wram_simp [y3, y1, curI]
      obtain ⟨V', y, t, heC, hInv', hpay⟩ :=
        exec_scanDoubleCode x hw hInv3 (by wram_simp [y3, y1, hok])
          (hI3.symm ▸ hi_lt) (by simpa only [hI3] using hval1) (by simpa only [hI3] using hmemV)
      have hstepC : ∃ y', ExecWithin w scanBody d y' (t + 8) ∧ y' = y := by
        unfold scanBody
        refine (WP.seq ?_).exists_execWithin
        wram_exec [hInv.base.three, hInv.base.zero, hInv.base.one, hInv.base.markB, htab1, hmk0]
        wram_call heC
        exact ⟨by omega, trivial⟩
      obtain ⟨_, he_body, hy'⟩ := hstepC
      rw [hy'] at he_body
      exact ⟨V', y, t + 8, he_body, hInv', by linarith [hpot3]⟩

/-! ### Phase 1 (`findFirstBody`) and complete `mainCode` verification -/

/-- Loop invariant for Phase 1 (`findFirstBody`) locating the first `true` truth-table entry `i0`.
-/
private structure FindFirstInv (x : MCSP.Instance) (i0 : ℕ) (st : ℕ × Bool) (d : Data 20) :
    Prop where
  base : AffineBase x d
  notFound_le : st.2 = false → st.1 ≤ i0
  notFound_rI : st.2 = false → d.regs rI = st.1
  notFound_rSize : st.2 = false → d.regs rSize = 0
  notFound_mem : st.2 = false → d.mem = (Data.init (encodeMCSPWords x) : Data 20).mem
  found_lt : st.2 = true → i0 < 2 ^ x.arity
  found_rI : st.2 = true → d.regs rI = 2 ^ x.arity
  found_rSize : st.2 = true → d.regs rSize = 1
  found_rV0 : st.2 = true → d.regs rV0 = i0
  found_rDim : st.2 = true → d.regs rDim = 0
  found_rOk : st.2 = true → d.regs rOk = 1
  found_rDst : st.2 = true → d.regs rDst = i0 + 1
  found_coset : st.2 = true → CosetInv x i0 ⊥ (d.set rI (i0 + 1))

private theorem FindFirstInv.mkSearching {x : MCSP.Instance} {i0 i : ℕ} {d : Data 20}
    (base : AffineBase x d) (hle : i ≤ i0) (hrI : d.regs rI = i) (hrSz : d.regs rSize = 0)
    (hmem : d.mem = (Data.init (encodeMCSPWords x) : Data 20).mem) :
    FindFirstInv x i0 (i, false) d :=
  { base, notFound_le := fun _ => hle, notFound_rI := fun _ => hrI,
    notFound_rSize := fun _ => hrSz, notFound_mem := fun _ => hmem,
    found_lt := fun h => Bool.noConfusion h, found_rI := fun h => Bool.noConfusion h,
    found_rSize := fun h => Bool.noConfusion h, found_rV0 := fun h => Bool.noConfusion h,
    found_rDim := fun h => Bool.noConfusion h, found_rOk := fun h => Bool.noConfusion h,
    found_rDst := fun h => Bool.noConfusion h, found_coset := fun h => Bool.noConfusion h }

private theorem FindFirstInv.mkFound {x : MCSP.Instance} {i0 : ℕ} {d : Data 20}
    (base : AffineBase x d) (hlt : i0 < 2 ^ x.arity)
    (hrI : d.regs rI = 2 ^ x.arity) (hrSz : d.regs rSize = 1) (hrV0 : d.regs rV0 = i0)
    (hrDim : d.regs rDim = 0) (hrOk : d.regs rOk = 1) (hrDst : d.regs rDst = i0 + 1)
    (hcos : CosetInv x i0 ⊥ (d.set rI (i0 + 1))) :
    FindFirstInv x i0 (i0, true) d :=
  { base, notFound_le := fun h => Bool.noConfusion h, notFound_rI := fun h => Bool.noConfusion h,
    notFound_rSize := fun h => Bool.noConfusion h, notFound_mem := fun h => Bool.noConfusion h,
    found_lt := fun _ => hlt, found_rI := fun _ => hrI, found_rSize := fun _ => hrSz,
    found_rV0 := fun _ => hrV0, found_rDim := fun _ => hrDim, found_rOk := fun _ => hrOk,
    found_rDst := fun _ => hrDst, found_coset := fun _ => hcos }

private theorem exists_first_true_index (x : MCSP.Instance) :
    ∃ i0 ≤ 2 ^ x.arity,
      (∀ j, j < i0 → ∀ hjN : j < 2 ^ x.arity, x.table ⟨j, hjN⟩ = false) ∧
      (∀ hi0 : i0 < 2 ^ x.arity, x.table ⟨i0, hi0⟩ = true) := by
  let S := Finset.univ.filter fun j : Fin (2 ^ x.arity) => x.table j = true
  by_cases hne : S.Nonempty
  · refine ⟨(S.min' hne).val, (S.min' hne).isLt.le, ?_, ?_⟩
    · intro j hj hjN
      exact Bool.eq_false_iff.mpr fun htr =>
        Nat.not_le.mpr hj
          (Finset.min'_le S ⟨j, hjN⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, htr⟩))
    · intro _
      exact (Finset.mem_filter.mp (Finset.min'_mem S hne)).2
  · refine ⟨2 ^ x.arity, le_rfl, ?_, fun h => by omega⟩
    intro j _ hjN
    exact Bool.eq_false_iff.mpr fun htr =>
      hne ⟨⟨j, hjN⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htr⟩⟩

private theorem cosetInv_singleton (x : MCSP.Instance) {i0 : ℕ}
    (hi0_lt : i0 < 2 ^ x.arity) (htr : x.table ⟨i0, hi0_lt⟩ = true)
    (hi0_before : ∀ j, j < i0 → ∀ hjN : j < 2 ^ x.arity, x.table ⟨j, hjN⟩ = false)
    {y : Data 20} (hyb : AffineBase x y) (h2 : y.regs rSize = 1) (h3 : y.regs rV0 = i0)
    (h4 : y.regs rDim = 0) (h5 : y.regs rOk = 1)
    (h7 : y.mem = Function.update
      (Function.update (Data.init (encodeMCSPWords x) : Data 20).mem
        (cosetBase x.arity) i0) (markBase x.arity + i0) 1) :
    CosetInv x i0 ⊥ (y.set rI (i0 + 1)) := by
  have h2n : 1 ≤ 2 ^ x.arity := Nat.one_le_two_pow
  have hcos0 : ∀ k < 2 ^ Module.finrank Bool (⊥ : Submodule Bool (BitString x.arity)),
      (y.set rI (i0 + 1)).mem (cosetBase x.arity + k) = i0 := by
    intro k hk
    simp only [finrank_bot, pow_zero] at hk
    obtain rfl : k = 0 := by omega
    update_simp [h7]
  exact
    { base := hyb.st (Or.inr (by decide)) _, v0_lt := hi0_lt
      rV0_eq := by wram_simp [h3]
      rDim_eq := by wram_simp [h4, finrank_bot]
      rSize_eq := by wram_simp [h2, finrank_bot, pow_zero]
      rI_le := by
        wram_simp
        omega
      rOk_le := by wram_simp [h5]
      ok0_exit := fun h0 => by wram_simp [h5] at h0
      not_aff := fun h0 => by wram_simp [h5] at h0
      table_eq := fun j hj => by
        update_simp [h7]
        exact init_mem_table x hj
      ok_coset_lt := fun _ k hk => by
        rw [hcos0 k hk]
        exact hi0_lt
      ok_coset_mem := fun _ k hk => by
        rw [hcos0 k hk, BitString.add_self]
        exact Submodule.zero_mem _
      ok_coset_inj := fun _ k₁ hk₁ k₂ hk₂ _ => by
        simp only [finrank_bot, pow_zero] at hk₁ hk₂
        omega
      ok_coset_true := fun _ k hk => by
        rw [hcos0 k hk, function_decodeBit x hi0_lt]
        exact htr
      ok_mark := fun _ u hu => by
        by_cases hui : u = i0
        · subst hui
          update_simp [h7]
          rw [BitString.add_self]
          exact ⟨le_rfl, ⟨fun _ => Submodule.zero_mem _, fun _ => rfl⟩⟩
        · update_simp [h7]
          rw [init_mem_of_ge x (by wram_omega)]
          refine ⟨Nat.zero_le 1, ⟨fun h => by omega, fun hmem => ?_⟩⟩
          rw [Submodule.mem_bot] at hmem
          have hdec : decodeBit x.arity u = decodeBit x.arity i0 := by
            have := congrArg (· + decodeBit x.arity i0) hmem
            simpa only [add_assoc, BitString.add_self, add_zero, zero_add] using this
          exact False.elim (hui (decodeBit_injective hu hi0_lt hdec))
      ok_covered := fun _ j hj hjN hjt => by
        wram_simp at hj
        by_cases hji : j = i0
        · subst hji
          rw [BitString.add_self]
          exact Submodule.zero_mem _
        · have hfalse := hi0_before j (by omega) hjN
          rw [hfalse] at hjt
          exact Bool.noConfusion hjt }

private theorem exec_findFirstLoop (x : MCSP.Instance) {w i0 : ℕ} (hw : x.arity + 4 ≤ w)
    (hi0_before : ∀ j, j < i0 → ∀ hjN : j < 2 ^ x.arity, x.table ⟨j, hjN⟩ = false)
    (hi0_at : ∀ hi0 : i0 < 2 ^ x.arity, x.table ⟨i0, hi0⟩ = true)
    {d1 : Data 20} (hb1 : AffineBase x d1) (hd1I : d1.regs rI = 0) (hd1Sz : d1.regs rSize = 0)
    (hd1Mem : d1.mem = (Data.init (encodeMCSPWords x) : Data 20).mem) :
    ∃ st' d2, ExecWithin w (.loop (.lt rI rTwoN) findFirstBody) d1 d2 (6 * i0 + 17) ∧
      FindFirstInv x i0 st' d2 ∧ ¬Cond.Holds (.lt rI rTwoN) d2 := by
  let μ : ℕ × Bool → ℕ := fun st => if st.2 then 0 else 6 * (i0 - st.1) + 15
  have h2n : 1 ≤ 2 ^ x.arity := Nat.one_le_two_pow
  have hloop : ∃ st' d2, ExecWithin w (.loop (.lt rI rTwoN) findFirstBody) d1 d2
      (μ (0, false) + 2) ∧ FindFirstInv x i0 st' d2 ∧ ¬Cond.Holds (.lt rI rTwoN) d2 := by
    apply ExecWithin.loop_potential_state (FindFirstInv x i0) μ
    · intro ⟨i, found⟩ d hI hcond
      cases found
      · have hi_le := hI.notFound_le rfl
        have hdI := hI.notFound_rI rfl
        have hdSz := hI.notFound_rSize rfl
        have hdMem := hI.notFound_mem rfl
        have hi_lt : i < 2 ^ x.arity := by
          simp only [Cond.holds_lt, hdI, hI.base.twoN] at hcond
          exact hcond
        have hf_3i : Fits w (3 + i) := affine_addr_fits hw (by omega)
        have hf_i1 : Fits w (i + 1) := affine_addr_fits hw (by omega)
        have hf_mi : Fits w (markBase x.arity + i) := affine_addr_fits hw (by wram_omega)
        have htab : d.mem (3 + i) = (x.table ⟨i, hi_lt⟩).toNat := by
          rw [hdMem]
          exact init_mem_table x hi_lt
        by_cases hi_eq : i = i0
        · subst i
          have htr := hi0_at hi_lt
          have htab1 : d.mem (3 + i0) = 1 := by
            rw [htab, htr]
            rfl
          have hstep : ∃ y, ExecWithin w findFirstBody d y 13 ∧ FindFirstInv x i0 (i0, true) y := by
            refine (WP.mono' (Q := fun y t => t ≤ 13 ∧
                y.regs rI = 2 ^ x.arity ∧ y.regs rSize = 1 ∧ y.regs rV0 = i0 ∧
                y.regs rDim = 0 ∧ y.regs rOk = 1 ∧ y.regs rDst = i0 + 1 ∧
                y.mem = Function.update
                  (Function.update (Data.init (encodeMCSPWords x) : Data 20).mem
                    (cosetBase x.arity) i0) (markBase x.arity + i0) 1) ?_
              (fun y t he ⟨ht, h1, h2, h3, h4, h5, h6, h7⟩ => by
                have hyb := AffineBase.of_preserves hI.base he
                  (fun _ => preserves_base_findFirstBody)
                have hcos := cosetInv_singleton x hi_lt htr hi0_before hyb h2 h3 h4 h5 h7
                have hinv := FindFirstInv.mkFound hyb hi_lt h1 h2 h3 h4 h5 h6 hcos
                exact ⟨ht, hinv⟩)).exists_execWithin
            wram_exec [findFirstBody, hI.base.three, hI.base.zero, hI.base.one, hI.base.cosetB,
              hI.base.markB, hI.base.twoN, hdI, htab1]
            exact ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
              by wram_simp, by simp only [Data.set_mem, Data.write_mem, hdMem]⟩
          obtain ⟨y, he, hIy⟩ := hstep
          exact ⟨(i0, true), y, 13, he, hIy, by simp [μ]⟩
        · have htab0 : d.mem (3 + i) = 0 := by
            rw [htab, hi0_before i (by omega) hi_lt]
            rfl
          have hstep : ∃ y, ExecWithin w findFirstBody d y 4 ∧
              FindFirstInv x i0 (i + 1, false) y := by
            refine (WP.mono' (Q := fun y t => t ≤ 4 ∧
                y.regs rI = i + 1 ∧ y.regs rSize = 0 ∧
                y.mem = (Data.init (encodeMCSPWords x) : Data 20).mem) ?_
              (fun y t he ⟨ht, h1, h2, h3⟩ =>
                ⟨ht, FindFirstInv.mkSearching
                  (AffineBase.of_preserves hI.base he (fun _ => preserves_base_findFirstBody))
                  (by omega) h1 h2 h3⟩)).exists_execWithin
            wram_exec [findFirstBody, hI.base.three, hI.base.zero, hI.base.one, hdI, htab0]
            exact ⟨by wram_simp, by wram_simp [hdSz], by simp only [Data.set_mem, hdMem]⟩
          obtain ⟨y, he, hIy⟩ := hstep
          refine ⟨(i + 1, false), y, 4, he, hIy, ?_⟩
          dsimp only [μ]
          simp only [Bool.false_eq_true, ↓reduceIte]
          omega
      · simp only [Cond.holds_lt, hI.found_rI rfl, hI.base.twoN] at hcond
        omega
    · exact FindFirstInv.mkSearching hb1 (Nat.zero_le i0) hd1I hd1Sz hd1Mem
  simpa only [μ, Bool.false_eq_true, ↓reduceIte, Nat.sub_zero] using hloop

/-- Complete execution proof for `affineSubspaceCosetCode` (`≤ 36 * 2 ^ n + 63`). -/
private theorem exec_mainCode (x : MCSP.Instance) {w : ℕ} (hw : x.arity + 4 ≤ w) :
    ∃ y, ExecWithin w mainCode (.init (encodeMCSPWords x)) y (36 * 2 ^ x.arity + 63) ∧
      y.regs outReg ≤ 1 ∧ (y.regs outReg = 1 ↔ x ∈ AffineSubspaceMCSP) := by
  have h2n : 1 ≤ 2 ^ x.arity := Nat.one_le_two_pow
  set N := 2 ^ x.arity
  -- Phase 1: load parameters and find the first `true` truth-table entry `i0`.
  obtain ⟨d1, he_setup, hb1, hd1I, hd1Sz, hd1Mem⟩ := exec_setupCode x hw
  obtain ⟨i0, hi0_le, hi0_before, hi0_at⟩ := exists_first_true_index x
  obtain ⟨⟨iEnd, found⟩, d2, he_find, hI2, hexit_find⟩ :=
    exec_findFirstLoop x hw hi0_before hi0_at hb1 hd1I hd1Sz hd1Mem
  cases found
  · -- Empty truth table: reject immediately.
    have hi_le := hI2.notFound_le rfl
    have hd2I := hI2.notFound_rI rfl
    have hd2Sz := hI2.notFound_rSize rfl
    have hiEnd_eq : iEnd = N := by
      simp only [Cond.holds_lt, hd2I, hI2.base.twoN] at hexit_find
      omega
    have hnot_aff : x ∉ AffineSubspaceMCSP :=
      not_mem_affineSubspaceMCSP_of_empty x fun j hj => hi0_before j (by omega) hj
    have hc_sz : Cond.Holds (.eq rSize rZero) d2 := by
      simp only [Cond.holds_eq, hd2Sz, hI2.base.zero]
    exact ⟨d2.set rOut 0, (he_setup.seq (he_find.seq (ExecWithin.branch_pos hc_sz
        (by wram_exec [hI2.base.zero] : ExecWithin (B := .standard) w (.op (.copy rOut rZero)) d2
          (d2.set rOut 0) 1)))).mono (by omega), by wram_simp, by wram_simp [hnot_aff]⟩
  · -- Phase 2: scan the remaining truth table via `scanBody`, then check codimension.
    have hi0_lt := hI2.found_lt rfl
    have hd2Sz := hI2.found_rSize rfl
    have hd2Ok := hI2.found_rOk rfl
    have hd2Dst := hI2.found_rDst rfl
    have hInv3 := hI2.found_coset rfl
    let d3 := d2.set rI (i0 + 1)
    have hscan_loop : ∃ (st' : Submodule Bool (BitString x.arity) × ℕ) (d4 : Data 20),
        ExecWithin w (.loop (.lt rI rTwoN) scanBody) d3 d4
          (scanPot x.arity ⊥ d3 + 2) ∧
        (CosetInv x i0 st'.1 d4 ∧ scanPot x.arity st'.1 d4 = st'.2) ∧
        ¬Cond.Holds (.lt rI rTwoN) d4 := by
      apply ExecWithin.loop_potential_state (s := (⊥, scanPot x.arity ⊥ d3)) (x := d3)
        (fun st d => CosetInv x i0 st.1 d ∧ scanPot x.arity st.1 d = st.2) Prod.snd
      · intro ⟨V, p⟩ d ⟨hInv, hp⟩ hcond
        dsimp only at hp
        subst hp
        by_cases hok : d.regs rOk = 1
        · obtain ⟨V', y, t, he, hInv', hpay⟩ := exec_scanBody x hw hInv hcond hok
          exact ⟨(V', scanPot x.arity V' y), y, t, he, ⟨hInv', rfl⟩, hpay⟩
        · have hok_le := hInv.rOk_le
          have hI_eq : d.regs rI = N := hInv.ok0_exit (by omega)
          simp only [Cond.holds_lt, hI_eq, hInv.base.twoN] at hcond
          exact False.elim (Nat.lt_irrefl N hcond)
      · exact ⟨hInv3, rfl⟩
    obtain ⟨⟨Vfin, _⟩, d4, he_scan, ⟨hInv4, _⟩, hexit_scan⟩ := hscan_loop
    have hpot3 : scanPot x.arity ⊥ d3 = 10 * (N - (i0 + 1)) + 24 * (N - 1) := by
      simp only [scanPot, d3, finrank_bot, pow_zero, N]
      wram_simp [hd2Ok]
    have hn_leN : x.arity ≤ N := Nat.lt_two_pow_self.le
    have hcod_fits : Fits w (x.arity - Module.finrank Bool Vfin) := affine_addr_fits hw (by omega)
    have hok4_le := hInv4.rOk_le
    have hcar : d4.regs rOk = 1 → (x ∈ AffineSubspaceMCSP ↔
        x.arity - Module.finrank Bool Vfin ≤ x.threshold) := fun hok4' => by
      have hd4I_eq : d4.regs rI = N := by
        have := hInv4.rI_le
        simp only [Cond.holds_lt, hInv4.base.twoN] at hexit_scan
        omega
      refine affineSubspace_carrier_iff x (decodeBit x.arity i0) Vfin fun a => ?_
      set u := (BitString.equivFin x.arity a : ℕ)
      have hu_lt : u < N := (BitString.equivFin x.arity a).isLt
      rw [← decodeBit_equivFin a, function_decodeBit x hu_lt]
      refine ⟨fun ht => hInv4.ok_covered hok4' u (by omega) hu_lt ht, fun hmem => ?_⟩
      obtain ⟨k, hk, hkeq⟩ := coset_surj_of_inv hInv4 hok4' u hu_lt hmem
      have htrue := hInv4.ok_coset_true hok4' k hk
      rwa [hkeq, function_decodeBit x hu_lt] at htrue
    have hbranch : ∃ y, ExecWithin w (ram[
        rI ← rDst;
        while rI < rTwoN do [ ⟪scanBody⟫ ];
        if rOk = rZero then [ rOut ← rZero ] else [
          rTmp1 ← rN - rDim;
          if rThr < rTmp1 then [ rOut ← rZero ] else [ rOut ← rOne ]
        ] ]) d2 y (1 + (scanPot x.arity ⊥ d3 + 2) + 8) ∧
        y.regs outReg ≤ 1 ∧ (y.regs outReg = 1 ↔ x ∈ AffineSubspaceMCSP) := by
      refine (WP.seq ?_).exists_execWithin
      wram_exec [hd2Dst]
      wram_call he_scan
      wram_exec [hInv4.base.zero, hInv4.base.one, hInv4.base.n, hInv4.rDim_eq, hInv4.base.thr]
      · exact ⟨by wram_simp, by wram_simp [hInv4.not_aff ‹_›]⟩
      · exact ⟨by wram_simp, by
          rw [hcar (by omega)]
          wram_simp
          exact ⟨fun h => absurd h (by decide), fun h => by omega⟩⟩
      · exact ⟨by wram_simp, by
          rw [hcar (by omega)]
          wram_simp
          exact ⟨fun _ => by omega, fun _ => trivial⟩⟩
    obtain ⟨y, he_br, hy_le, hy_iff⟩ := hbranch
    have hc_sz : ¬Cond.Holds (.eq rSize rZero) d2 := by
      rw [Cond.holds_eq, hd2Sz, hI2.base.zero]
      exact one_ne_zero
    exact ⟨y, (he_setup.seq (he_find.seq
      (ExecWithin.branch_neg (pos := .op (.copy rOut rZero)) hc_sz he_br))).mono (by omega),
      hy_le, hy_iff⟩

end AffineReg

/-- Structured Word-RAM coset-doubling decider for `AffineSubspaceMCSP`. -/
def affineSubspaceCosetCode : Code .standard 20 := AffineReg.mainCode

/-- Structured execution bound for `affineSubspaceCosetCode` (`≤ 36 * 2 ^ n + 63`). -/
theorem affineSubspaceCosetCode_exec (x : MCSP.Instance) {w : ℕ} (hw : x.arity + 4 ≤ w) :
    affineSubspaceCosetCode.Answers outReg w (encodeMCSPWords x)
      (x ∈ AffineSubspaceMCSP) (36 * 2 ^ x.arity + 63) :=
  AffineReg.exec_mainCode x hw

end Cslib.MCSP
