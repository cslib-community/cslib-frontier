/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Quantum.GaussianStatePrep
public import CslibFrontier.Crypto.Computational.Lattice.RegevQuantumStep

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat -- shake: keep
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.ZMod.Basic
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PolyTime
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Product Discrete Gaussian State Preparation

This module is an intermediate step toward `#1213` (`ROADMAP.md` line 45, Regev's quantum
worst-case to average-case lattice reduction after `[Regev2009]`), not a registered cited result
in `CslibFrontierResults/`. It bridges 1-D discrete Gaussian state preparation
(`CslibFrontier/Computability/Circuit/Quantum/GaussianStatePrep.lean`) to the `2n`-fold product
input register expected by `Cslib.Crypto.exists_regevQuantumStepPrimalCodes_of_prep`
(`CslibFrontier/Crypto/Computational/Lattice/RegevQuantumStep.lean`):

1. **Bit-encoding bijection and zero-SWAP wire remapping:** for `t ≥ 1`, reversing each
   `t`-bit block (`j ↦ i * t + (t - 1 - j)`) and flipping its most significant bit maps the
   big-endian offset-binary encoding `Cslib.Quantum.dyadicInt t` on `[-2^(t-1), 2^(t-1))` to the
   LSB-first two's-complement layout `Cslib.Quantum.encodeVecModPow2` modulo `2 ^ t`, preserving
   squared centered representatives `(valMinAbs)²` and Gaussian weights identically.
   `Cslib.Quantum.DyadicGateCode.relabel` and `Cslib.Quantum.remapDyadicGates` apply arbitrary
   wire remappings to `DyadicGateCode` programs.
2. **Exact tensor-product factorization:** `Cslib.Quantum.productGaussianInputState_eq_tensor`
   shows that `Cslib.Crypto.productGaussianInputState` factors identically as the `2n`-fold tensor
   product of `Cslib.Quantum.truncatedGaussianState` under the wire-reversal and MSB-flip map.
3. **Shared-ancilla product preparation circuit:** `Cslib.Quantum.productGaussianPrepCodes` runs
   the 1-D circuit `n` times at `sSq_u = T² / 2` and `n` times at `sSq_z = rZ² / 2` while reusing
   a clean ancilla block on wires `(n + n) * t ..`; unitary telescoping yields
   `Cslib.Quantum.norm_productGaussianPrep_sub_le`.
4. **Uniform polynomial-time family:** `Cslib.Quantum.exists_productGaussianPrepFamily` gives the
   uniform `ComputableInPolyTime` family matching `exists_regevQuantumStepPrimalCodes_of_prep`.

**Scope.** Uses unbounded-precision dyadic rotation gates (`DyadicGateCode`), not a finite
universal gate set, and targets finite-parameter instances rather than asymptotic `GapSVP`/`SIVP`
reductions (tracked in `#1213`).

## Main definitions

* `Cslib.Quantum.DyadicGateCode.relabel`, `Cslib.Quantum.remapDyadicGates`: wire remapping on
  `DyadicGateCode` lists.
* `Cslib.Quantum.dyadicBitEquivZMod`: bijection between big-endian offset-binary `BitString t`
  and `ZMod (2 ^ t)` obtained by flipping the MSB.
* `Cslib.Quantum.productGaussianPrepCodes`: shared-ancilla `2n`-fold state-preparation circuit.
* `Cslib.Quantum.ProductGaussianPrepInstance`: classical parameter record for `2n`-fold state
  preparation.

## Main results

* `Cslib.Quantum.Circuit.ofDyadicCodes_remapDyadicGates`: decoding a wire-remapped dyadic circuit
  maps the decoded circuit along the register embedding.
* `Cslib.Quantum.productGaussianInputState_eq_tensor`: exact tensor-product factorization of
  `productGaussianInputState`.
* `Cslib.Quantum.norm_productGaussianPrep_sub_le`: `L²` preparation error bound via shared-ancilla
  unitary telescoping.
* `Cslib.Quantum.exists_productGaussianPrepFamily`: uniform polynomial-time `2n`-fold discrete
  Gaussian preparation family.

## References

* [O. Regev, *On lattices, learning with errors, random linear codes, and cryptography*][Regev2009]
-/

public section

namespace Cslib.Quantum

open _root_.Matrix Finset Turing.MultiTapeTM
open Cslib.Crypto Cslib.Crypto.SIS.MR07 Cslib.ForMathlib.ZMod ProbabilityTheory

/-! ### 1. Wire remapping for `DyadicGateCode` -/

/-- Relabel every target and control wire index of a `DyadicGateCode` by `ρ`. -/
@[expose] def DyadicGateCode.relabel (ρ : ℕ → ℕ) : DyadicGateCode → DyadicGateCode
  | .base c => .base (c.relabel ρ)
  | .rotZ t num logDen => .rotZ (ρ t) num logDen
  | .rotY t num logDen => .rotY (ρ t) num logDen
  | .ctrlPhase c t num logDen => .ctrlPhase (ρ c) (ρ t) num logDen

@[simp] theorem DyadicGateCode.relabel_id (g : DyadicGateCode) : g.relabel id = g := by
  cases g <;> simp [DyadicGateCode.relabel]

/-- Remap every qubit wire index in a list of dyadic gate codes by `ρ`. -/
@[expose] def remapDyadicGates (ρ : ℕ → ℕ) (gs : List DyadicGateCode) : List DyadicGateCode :=
  gs.map (DyadicGateCode.relabel ρ)

@[simp] theorem length_remapDyadicGates (ρ : ℕ → ℕ) (gs : List DyadicGateCode) :
    (remapDyadicGates ρ gs).length = gs.length :=
  List.length_map _

@[simp] theorem remapDyadicGates_append (ρ : ℕ → ℕ) (gs hs : List DyadicGateCode) :
    remapDyadicGates ρ (gs ++ hs) = remapDyadicGates ρ gs ++ remapDyadicGates ρ hs :=
  List.map_append

/-- Decoding a well-formed relabelled `DyadicGateCode` maps its placed gate along the register
embedding `e` with which `ρ` agrees on `Fin m`. -/
theorem DyadicGateCode.toPlacedGate?_relabel {m N : ℕ} (e : Fin m ↪ Fin N) (ρ : ℕ → ℕ)
    (hρ : ∀ i : Fin m, ρ i = (e i : ℕ)) {g : DyadicGateCode} (hg : g.WellFormed m) :
    DyadicGateCode.toPlacedGate? N (g.relabel ρ) =
      (DyadicGateCode.toPlacedGate? m g).map (PlacedGate.mapWires e) := by
  cases g with
  | base c => exact PhaseGateCode.toPlacedGate?_relabel e ρ hρ hg
  | rotZ t num logDen =>
    have ht : t < m := hg
    have hpt : ρ t = (e ⟨t, ht⟩ : ℕ) := hρ ⟨t, ht⟩
    have ht' : ρ t < N := hpt ▸ (e ⟨t, ht⟩).isLt
    simp only [relabel, toPlacedGate?, ht, ht', ↓reduceDIte, Option.map_some, Option.some.injEq,
      PlacedGate.mapWires, PlacedGate.mk.injEq, heq_eq_eq, true_and]
    exact Function.Embedding.ext fun _ => Fin.ext hpt
  | rotY t num logDen =>
    have ht : t < m := hg
    have hpt : ρ t = (e ⟨t, ht⟩ : ℕ) := hρ ⟨t, ht⟩
    have ht' : ρ t < N := hpt ▸ (e ⟨t, ht⟩).isLt
    simp only [relabel, toPlacedGate?, ht, ht', ↓reduceDIte, Option.map_some, Option.some.injEq,
      PlacedGate.mapWires, PlacedGate.mk.injEq, heq_eq_eq, true_and]
    exact Function.Embedding.ext fun _ => Fin.ext hpt
  | ctrlPhase c t num logDen =>
    obtain ⟨hc, ht, hne⟩ := hg
    have hpc : ρ c = (e ⟨c, hc⟩ : ℕ) := hρ ⟨c, hc⟩
    have hpt : ρ t = (e ⟨t, ht⟩ : ℕ) := hρ ⟨t, ht⟩
    have hne' : ρ c ≠ ρ t := fun h => hne (by
      have hinj := e.injective (Fin.ext (hpc.symm.trans (h.trans hpt)))
      simpa using congrArg Fin.val hinj)
    have h' : ρ c < N ∧ ρ t < N ∧ ρ c ≠ ρ t :=
      ⟨hpc ▸ (e ⟨c, hc⟩).isLt, hpt ▸ (e ⟨t, ht⟩).isLt, hne'⟩
    simp only [relabel, toPlacedGate?, dite_eq_left (⟨hc, ht, hne⟩ : c < m ∧ t < m ∧ c ≠ t),
      dite_eq_left h', Option.map_some, Option.some.injEq, PlacedGate.mapWires, PlacedGate.mk.injEq,
      heq_eq_eq, true_and]
    exact Function.Embedding.ext fun i => by
      fin_cases i <;> exact Fin.ext (by first | exact hpc | exact hpt)

/-- Remapping a well-formed dyadic gate code by `ρ` agreeing with an embedding `Fin m ↪ Fin N`
stays well formed on `N` qubits. -/
theorem DyadicGateCode.WellFormed.relabel {m N : ℕ} (e : Fin m ↪ Fin N) (ρ : ℕ → ℕ)
    (hρ : ∀ i : Fin m, ρ i = (e i : ℕ)) {g : DyadicGateCode} (hg : g.WellFormed m) :
    (g.relabel ρ).WellFormed N := by
  rw [← DyadicGateCode.isSome_toPlacedGate?_iff, DyadicGateCode.toPlacedGate?_relabel e ρ hρ hg,
    Option.isSome_map]
  exact DyadicGateCode.isSome_toPlacedGate?_iff.mpr hg

/-- Decoding a well-formed `remapDyadicGates ρ gs` circuit maps the decoded circuit along `e`. -/
theorem Circuit.ofDyadicCodes_remapDyadicGates {m N : ℕ} (e : Fin m ↪ Fin N) (ρ : ℕ → ℕ)
    (hρ : ∀ i : Fin m, ρ i = (e i : ℕ)) {gs : List DyadicGateCode}
    (hgs : ∀ g ∈ gs, g.WellFormed m) :
    Circuit.ofDyadicCodes N (remapDyadicGates ρ gs) =
      (Circuit.ofDyadicCodes m gs).mapWires e := by
  simp only [Circuit.ofDyadicCodes, remapDyadicGates, Circuit.mapWires, List.filterMap_map,
    List.map_filterMap]
  exact List.filterMap_congr rfl fun g hg => DyadicGateCode.toPlacedGate?_relabel e ρ hρ (hgs g hg)

private theorem computableInPolyTime_relabel_base {γ : Type} {enc : γ ↪ List Bool}
    {ρ : γ → ℕ → ℕ}
    (hρ : ComputableInPolyTime (fun p : γ × ℕ => ρ p.1 p.2) (encProd enc encUnary) encUnary) :
    ComputableInPolyTime
      (fun p : γ × PhaseGateCode => DyadicGateCode.base (p.2.relabel (ρ p.1)))
      (encProd enc encPhaseGateCode) encDyadicGateCode := by
  have hproj : ComputableInPolyTime (fun p : (γ × PhaseGateCode) × ℕ => (p.1.1, p.2))
      (encProd (encProd enc encPhaseGateCode) encUnary) (encProd enc encUnary) := by
    polytime
  have hctrls : ComputableInPolyTime
      (fun p : γ × PhaseGateCode => p.2.gate.controls.map (ρ p.1))
      (encProd enc encPhaseGateCode) (encList encUnary) :=
    ComputableInPolyTime.mapWithInput (by fun_prop) (hρ.comp hproj)
  have hp : ComputableInPolyTime (fun p : γ × PhaseGateCode => (p.1, p.2.gate.target))
      (encProd enc encPhaseGateCode) (encProd enc encUnary) := by
    polytime
  have htgt := hρ.comp hp
  have hrel : ComputableInPolyTime (fun p : γ × PhaseGateCode => p.2.relabel (ρ p.1))
      (encProd enc encPhaseGateCode) encPhaseGateCode := by
    change ComputableInPolyTime
      (fun p : γ × PhaseGateCode =>
        (⟨p.2.isPhase, ⟨p.2.gate.isHadamard, ρ p.1 p.2.gate.target,
          p.2.gate.controls.map (ρ p.1)⟩⟩ : PhaseGateCode))
      (encProd enc encPhaseGateCode) encPhaseGateCode
    fun_prop
  fun_prop

private theorem computableInPolyTime_relabel_rot {γ : Type} {enc : γ ↪ List Bool}
    {ρ : γ → ℕ → ℕ}
    (hρ : ComputableInPolyTime (fun p : γ × ℕ => ρ p.1 p.2) (encProd enc encUnary) encUnary)
    (rot : ℕ → ℤ → ℕ → DyadicGateCode)
    (hrot : ComputableInPolyTime (fun p : ℕ × ℤ × ℕ => rot p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encIntBin encUnary)) encDyadicGateCode) :
    ComputableInPolyTime
      (fun p : γ × (ℕ × ℤ × ℕ) => rot (ρ p.1 p.2.1) p.2.2.1 p.2.2.2)
      (encProd enc (encProd encUnary (encProd encIntBin encUnary))) encDyadicGateCode := by
  have hp : ComputableInPolyTime (fun p : γ × (ℕ × ℤ × ℕ) => (p.1, p.2.1))
      (encProd enc (encProd encUnary (encProd encIntBin encUnary))) (encProd enc encUnary) := by
    polytime
  have htgt := hρ.comp hp
  have hargs : ComputableInPolyTime
      (fun p : γ × (ℕ × ℤ × ℕ) => (ρ p.1 p.2.1, p.2.2.1, p.2.2.2))
      (encProd enc (encProd encUnary (encProd encIntBin encUnary)))
      (encProd encUnary (encProd encIntBin encUnary)) := by
    fun_prop
  exact hrot.comp hargs

private theorem computableInPolyTime_relabel_ctrl {γ : Type} {enc : γ ↪ List Bool}
    {ρ : γ → ℕ → ℕ}
    (hρ : ComputableInPolyTime (fun p : γ × ℕ => ρ p.1 p.2) (encProd enc encUnary) encUnary) :
    ComputableInPolyTime
      (fun p : γ × (ℕ × ℕ × ℤ × ℕ) =>
        DyadicGateCode.ctrlPhase (ρ p.1 p.2.1) (ρ p.1 p.2.2.1) p.2.2.2.1 p.2.2.2.2)
      (encProd enc (encProd encUnary (encProd encUnary (encProd encIntBin encUnary))))
      encDyadicGateCode := by
  have hc := hρ.comp (show ComputableInPolyTime (fun p : γ × (ℕ × ℕ × ℤ × ℕ) => (p.1, p.2.1))
    (encProd enc (encProd encUnary (encProd encUnary (encProd encIntBin encUnary))))
    (encProd enc encUnary) by polytime)
  have ht := hρ.comp (show ComputableInPolyTime (fun p : γ × (ℕ × ℕ × ℤ × ℕ) => (p.1, p.2.2.1))
    (encProd enc (encProd encUnary (encProd encUnary (encProd encIntBin encUnary))))
    (encProd enc encUnary) by polytime)
  fun_prop

private theorem computableInPolyTime_relabel_pair {γ : Type} {enc : γ ↪ List Bool}
    {ρ : γ → ℕ → ℕ}
    (hρ : ComputableInPolyTime (fun p : γ × ℕ => ρ p.1 p.2) (encProd enc encUnary) encUnary) :
    ComputableInPolyTime (fun p : γ × DyadicGateCode => p.2.relabel (ρ p.1))
      (encProd enc encDyadicGateCode) encDyadicGateCode := by
  have hrotZ := computableInPolyTime_relabel_rot hρ DyadicGateCode.rotZ (by fun_prop)
  have hrotY := computableInPolyTime_relabel_rot hρ DyadicGateCode.rotY (by fun_prop)
  have helim := encDyadicGateCode_elim_polyTime
    (computableInPolyTime_relabel_base hρ) hrotZ hrotY (computableInPolyTime_relabel_ctrl hρ)
  refine helim.of_enc_eq fun ⟨x, g⟩ => congrArg encDyadicGateCode ?_
  cases g <;> rfl

/-- Relabelling a computed `DyadicGateCode` by a computed unary wire map runs in polynomial time. -/
@[fun_prop]
theorem DyadicGateCode.computableInPolyTime_relabel {γ : Type} {enc : γ ↪ List Bool}
    {ρ : γ → ℕ → ℕ} {g : γ → DyadicGateCode}
    (hρ : ComputableInPolyTime (fun p : γ × ℕ => ρ p.1 p.2) (encProd enc encUnary) encUnary)
    (hg : ComputableInPolyTime g enc encDyadicGateCode) :
    ComputableInPolyTime (fun x => (g x).relabel (ρ x)) enc encDyadicGateCode :=
  (computableInPolyTime_relabel_pair hρ).comp (ComputableInPolyTime.id'.prod hg)

/-- Wire-remapping a computed list of `DyadicGateCode` gates runs in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_remapDyadicGates {γ : Type} {enc : γ ↪ List Bool}
    {ρ : γ → ℕ → ℕ} {gs : γ → List DyadicGateCode}
    (hρ : ComputableInPolyTime (fun p : γ × ℕ => ρ p.1 p.2) (encProd enc encUnary) encUnary)
    (hgs : ComputableInPolyTime gs enc (encList encDyadicGateCode)) :
    ComputableInPolyTime (fun x => remapDyadicGates (ρ x) (gs x))
      enc (encList encDyadicGateCode) := by
  have hproj : ComputableInPolyTime (fun p : (γ × DyadicGateCode) × ℕ => (p.1.1, p.2))
      (encProd (encProd enc encDyadicGateCode) encUnary) (encProd enc encUnary) := by
    polytime
  have hρ' : ComputableInPolyTime (fun p : (γ × DyadicGateCode) × ℕ => ρ p.1.1 p.2)
      (encProd (encProd enc encDyadicGateCode) encUnary) encUnary :=
    hρ.comp hproj
  exact ComputableInPolyTime.mapWithInput hgs
    (DyadicGateCode.computableInPolyTime_relabel hρ' (by fun_prop))

/-! ### 2. Big-endian offset-binary to LSB-first two's-complement bijection -/

/-- Flip the most significant bit (index `0`, when `t ≥ 1`) of a `t`-bit string `x`. -/
@[expose] def flipMSB (t : ℕ) (x : BitString t) : BitString t :=
  fun j => if j.val = 0 then !(x j) else x j

@[simp] theorem flipMSB_flipMSB (t : ℕ) (x : BitString t) :
    flipMSB t (flipMSB t x) = x := by
  funext j
  simp only [flipMSB]
  split_ifs <;> simp

private theorem flipMSB_injective (t : ℕ) : Function.Injective (flipMSB t) :=
  Function.LeftInverse.injective (flipMSB_flipMSB t)

/-- `flipMSB t` as an involution on `BitString t`. -/
@[expose] def flipMSBEquiv (t : ℕ) : Equiv.Perm (BitString t) where
  toFun := flipMSB t
  invFun := flipMSB t
  left_inv := flipMSB_flipMSB t
  right_inv := flipMSB_flipMSB t

/-- Canonical bijection `BitString t ≃ ZMod (2 ^ t)` sending big-endian offset-binary `x` to
the signed residue `dyadicInt t x (mod 2^t)` via MSB inversion followed by `bitsEquivZMod t`. -/
@[expose] def dyadicBitEquivZMod (t : ℕ) : BitString t ≃ ZMod (2 ^ t) :=
  (flipMSBEquiv t).trans (bitsEquivZMod t)

/-- `dyadicBitEquivZMod t x` equals the modular residue `(dyadicInt t x : ZMod (2 ^ t))`. -/
theorem dyadicBitEquivZMod_apply (t : ℕ) (x : BitString t) :
    dyadicBitEquivZMod t x = (dyadicInt t x : ZMod (2 ^ t)) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · have : Subsingleton (ZMod (2 ^ 0)) := by
      rw [pow_zero]
      infer_instance
    exact Subsingleton.elim _ _
  · change bitsEquivZMod t (flipMSB t x) = (dyadicInt t x : ZMod (2 ^ t))
    rw [bitsEquivZMod_apply]
    let i0 : Fin t := ⟨0, ht⟩
    let S : ℕ := ∑ i ∈ Finset.univ.erase i0, if x i then 2 ^ (t - 1 - i.val) else 0
    have hsum_x : bitsToNatBE t x = (if x i0 then 2 ^ (t - 1) else 0) + S := by
      rw [bitsToNatBE, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
      rfl
    have hS : (∑ i ∈ Finset.univ.erase i0,
        if flipMSB t x i then 2 ^ (t - 1 - i.val) else 0) = S := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne : i.val ≠ 0 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
      simp [flipMSB, hne]
    have hsum_fx : bitsToNatBE t (flipMSB t x) = (if !(x i0) then 2 ^ (t - 1) else 0) + S := by
      rw [bitsToNatBE, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0), hS]
      simp [flipMSB, i0]
    rw [hsum_fx, dyadicInt, hsum_x]
    cases hx0 : x i0
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, zero_add]
      have hpow : 2 ^ (t - 1) + 2 ^ (t - 1) = 2 ^ t := by
        rw [← two_mul, mul_comm, Nat.two_pow_pred_mul_two ht]
      rw [← Int.cast_natCast (2 ^ (t - 1) + S), ← sub_eq_zero, ← Int.cast_sub]
      refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ⟨1, ?_⟩
      push_cast
      linarith [hpow]
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, zero_add]
      push_cast
      ring

/-- Since `(-2^(t-1))² = (+2^(t-1))²`, the squared centered representative
`(dyadicBitEquivZMod t x).valMinAbs ^ 2` equals `(dyadicInt t x) ^ 2` for every `t ≥ 1` and
`x : BitString t`. -/
theorem valMinAbs_dyadicBitEquivZMod_sq {t : ℕ} (ht : 1 ≤ t) (x : BitString t) :
    ((dyadicBitEquivZMod t x).valMinAbs : ℝ) ^ 2 = (dyadicInt t x : ℝ) ^ 2 := by
  rw [dyadicBitEquivZMod_apply]
  have hlt := bitsToNatBE_lt t x
  have hpow : 2 ^ t = 2 * 2 ^ (t - 1) := (Nat.two_pow_pred_mul_two ht).symm.trans (Nat.mul_comm _ _)
  by_cases hbot : bitsToNatBE t x = 0
  · have hdy : dyadicInt t x = -((2 ^ (t - 1) : ℕ) : ℤ) := by simp [dyadicInt, hbot]
    have hmod : (dyadicInt t x : ZMod (2 ^ t)) = (((2 ^ (t - 1) : ℕ) : ℤ) : ZMod (2 ^ t)) := by
      rw [hdy, ← sub_eq_zero, ← Int.cast_sub]
      refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ⟨-1, ?_⟩
      rw [hpow]
      push_cast
      ring
    have hhalf : (((2 ^ (t - 1) : ℕ) : ℤ) : ZMod (2 ^ t)).valMinAbs = ((2 ^ (t - 1) : ℕ) : ℤ) := by
      have : NeZero (2 ^ t) := ⟨Nat.ne_of_gt (Nat.two_pow_pos t)⟩
      refine (ZMod.valMinAbs_spec _ _).mpr ⟨rfl, Set.mem_Ioc.mpr ?_⟩
      have hdiv : ((2 ^ t : ℕ) : ℤ) / 2 = ((2 ^ (t - 1) : ℕ) : ℤ) := by omega
      have hpos : (0 : ℤ) < ((2 ^ (t - 1) : ℕ) : ℤ) := by positivity
      omega
    rw [hmod, hhalf, hdy]
    push_cast
    ring
  · have h2 : 2 * |dyadicInt t x| < ((2 ^ t : ℕ) : ℤ) := by
      rw [dyadicInt]
      have hpos : 0 < bitsToNatBE t x := Nat.pos_of_ne_zero hbot
      rcases le_or_gt (2 ^ (t - 1)) (bitsToNatBE t x) with h | h
      · rw [abs_of_nonneg (by omega)]
        omega
      · rw [abs_of_neg (by omega)]
        omega
    rw [valMinAbs_intCast_of_two_mul_abs_lt h2]

private theorem testBit_bitsEquivZMod {t : ℕ} (y : BitString t) {j : ℕ} (hj : j < t) :
    (bitsEquivZMod t y).val.testBit j = y ⟨t - 1 - j, by omega⟩ := by
  have heqv : bitsToNatBE t y = (BitString.equivFin t (y ∘ Fin.rev) : ℕ) := by
    rw [bitsToNatBE, BitString.val_equivFin_eq_sum]
    refine Fintype.sum_equiv Fin.revPerm _ _ fun i => ?_
    have hrev : t - 1 - i.val = (Fin.rev i).val := by simp [Fin.val_rev]; omega
    cases hy : y i <;> simp [hrev, hy]
  rw [bitsEquivZMod_val, heqv, BitString.testBit_equivFin (y ∘ Fin.rev) ⟨j, hj⟩]
  simp only [Function.comp_apply]
  congr 1
  exact Fin.ext (by simp; omega)

/-- Bitwise layout of `encodeVecModPow2 (fun i => dyadicBitEquivZMod t (X i))` on `q < n * t`:
block `i = q / t` stores `flipMSB t (X i)` in LSB-first order (bit `q % t` equals
`flipMSB t (X i) (t - 1 - q % t)`). -/
theorem getD_encodeVecModPow2_dyadicBitEquivZMod {n t : ℕ} (X : Fin n → BitString t)
    {q : ℕ} (hq : q < n * t) :
    (encodeVecModPow2 (fun i => dyadicBitEquivZMod t (X i))).getD q false =
      flipMSB t (X ⟨q / t, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hq)⟩)
        ⟨t - 1 - q % t, by
          have ht : 0 < t := Nat.pos_of_ne_zero (fun h0 => by simp [h0] at hq)
          have := Nat.mod_lt q ht
          omega⟩ := by
  have hlen : q < (encodeVecModPow2 (fun i => dyadicBitEquivZMod t (X i))).length := by
    simpa using hq
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
  simp only [encodeVecModPow2, Cslib.Matrix.toBinary, List.getElem_ofFn, BitString.blocksEquiv,
    Equiv.coe_fn_symm_mk, finProdFinEquiv_symm_apply, Matrix.of_apply, Fin.coe_modNat, one_mul,
    Fin.val_cast, Nat.mod_mod]
  have ht : 0 < t := Nat.pos_of_ne_zero (fun h0 => by simp [h0] at hq)
  change (bitsEquivZMod t (flipMSB t (X (Fin.cast _ ⟨q, _⟩).divNat))).val.testBit (q % t) = _
  rw [testBit_bitsEquivZMod _ (Nat.mod_lt q ht)]
  congr 2
  exact Fin.ext (by simp [Fin.coe_divNat])

/-! ### 3. Exact tensor-product factorization of `productGaussianInputState` -/

private noncomputable def gauss1DAmp (sSq : ℝ) (t : ℕ) (x : BitString t) : ℝ :=
  Real.sqrt (Real.exp (-Real.pi * (dyadicInt t x : ℝ) ^ 2 / sSq) / gaussianRootMass sSq t)

private theorem truncatedGaussianState_ofLp_self {t : ℕ} (sSq : ℝ) (x : BitString t) :
    (truncatedGaussianState t sSq t).ofLp x = (gauss1DAmp sSq t x : ℂ) := by
  have hket (y : BitString t) : inputState t (List.ofFn y) = y := by
    funext i
    simp [inputState]
  rw [truncatedGaussianState]
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, hket,
    ket_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, gauss1DAmp]

private theorem sum_gauss1DAmp_sq {t : ℕ} (ht : 1 ≤ t) (sSq : ℝ) :
    ∑ x : BitString t, gauss1DAmp sSq t x ^ 2 = 1 := by
  have hinj : Function.Injective (fun x : BitString t => inputState t (List.ofFn x)) :=
    fun _ _ h => List.ofFn_injective (inputState_inj (by simp) (by simp) h)
  have hnorm := norm_truncatedGaussianState (W := t) ht le_rfl sSq
  rw [truncatedGaussianState, norm_sum_smul_ket_of_injOn hinj.injOn] at hnorm
  have hsq := congrArg (· ^ 2) hnorm
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), one_pow] at hsq
  simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs, gauss1DAmp] using hsq

private theorem gaussianRootMass_pos' {t : ℕ} (ht : 1 ≤ t) (sSq : ℝ) :
    0 < gaussianRootMass sSq t := by
  by_contra hle
  push Not at hle
  have h0 : ∀ x : BitString t, gauss1DAmp sSq t x = 0 := fun x =>
    Real.sqrt_eq_zero_of_nonpos (div_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hle)
  have h1 := sum_gauss1DAmp_sq ht sSq
  simp [h0] at h1

private theorem gauss1DAmp_half_sq (s : ℝ) (t : ℕ) (x : BitString t) :
    gauss1DAmp (s ^ 2 / 2) t x =
      Real.exp (-Real.pi * (dyadicInt t x : ℝ) ^ 2 / s ^ 2) /
        Real.sqrt (gaussianRootMass (s ^ 2 / 2) t) := by
  have hexp : Real.exp (-Real.pi * (dyadicInt t x : ℝ) ^ 2 / (s ^ 2 / 2)) =
      Real.exp (-Real.pi * (dyadicInt t x : ℝ) ^ 2 / s ^ 2) ^ 2 := by
    rw [div_div_eq_mul_div, mul_comm _ 2, mul_div_assoc,
      show (2 : ℝ) * (-Real.pi * (dyadicInt t x : ℝ) ^ 2 / s ^ 2) =
        ((2 : ℕ) : ℝ) * (-Real.pi * (dyadicInt t x : ℝ) ^ 2 / s ^ 2) by norm_num,
      Real.exp_natCast_mul]
  rw [gauss1DAmp, hexp, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le]

private theorem gaussianWeight_toVecℤ {n : ℕ} (s : ℝ) (v : Fin n → ℤ) :
    gaussianWeight s (toVecℤ v) = ∏ i : Fin n, Real.exp (-Real.pi * (v i : ℝ) ^ 2 / s ^ 2) := by
  rw [gaussianWeight, ← norm_sq_toVecℤ, Finset.mul_sum, Finset.sum_div, Real.exp_sum]

/-- MSB-flipped LSB-first partial bit string on `W` qubits holding `m` blocks from `P`. -/
@[expose] def prodMSBFlippedBits {t : ℕ} (W m : ℕ) (P : Fin m → BitString t) : BitString W :=
  fun q =>
    if hq : 0 < t ∧ q.val / t < m then
      flipMSB t (P ⟨q.val / t, hq.2⟩) ⟨t - 1 - q.val % t, by
        have := Nat.mod_lt q.val hq.1
        omega⟩
    else false

/-- Relating the `encodeVecModPow2` concatenation of `(dyadicBitEquivZMod t)` blocks to
`prodMSBFlippedBits`. -/
theorem inputState_encodeVecModPow2_dyadicBitEquivZMod {n t W : ℕ}
    (ht : 1 ≤ t) (X : Fin (n + n) → BitString t) :
    inputState W
      (encodeVecModPow2 (fun i : Fin n => dyadicBitEquivZMod t (X (Fin.castAdd n i))) ++
       encodeVecModPow2 (fun i : Fin n => dyadicBitEquivZMod t (X (Fin.natAdd n i)))) =
      prodMSBFlippedBits W (n + n) X := by
  funext q
  have hlenc (v : Fin n → ZMod (2 ^ t)) : (encodeVecModPow2 v).length = n * t := by simp
  simp only [inputState, prodMSBFlippedBits, List.getD_eq_getElem?_getD]
  by_cases hq : q.val < (n + n) * t
  · have hqdiv : q.val / t < n + n := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hq)
    rw [dite_eq_left ⟨ht, hqdiv⟩]
    by_cases h1 : q.val < n * t
    · rw [List.getElem?_append_left (by simp [h1]), ← List.getD_eq_getElem?_getD,
        getD_encodeVecModPow2_dyadicBitEquivZMod _ h1]
      rfl
    · have hge : n * t ≤ q.val := not_lt.mp h1
      have hsub : q.val - n * t < n * t := by
        rw [Nat.add_mul] at hq
        omega
      rw [List.getElem?_append_right (by simp [hge]), hlenc, ← List.getD_eq_getElem?_getD,
        getD_encodeVecModPow2_dyadicBitEquivZMod _ hsub]
      have hd : (q.val - n * t) / t + n = q.val / t := by
        conv_rhs => rw [← Nat.sub_add_cancel hge, Nat.add_mul_div_right _ _ ht]
      have hm : (q.val - n * t) % t = q.val % t := by
        have hqeq : q.val = (q.val - n * t) + n * t := (Nat.sub_add_cancel hge).symm
        conv_rhs => rw [hqeq, Nat.add_mul_mod_self_right]
      congr 2
      · exact Fin.ext (by simp [hd])
      · simp [hm]
  · have hndiv : ¬ (0 < t ∧ q.val / t < n + n) := fun h => by
      have h1 := (Nat.le_div_iff_mul_le ht).mpr (by simpa [Nat.mul_comm] using not_lt.mp hq)
      omega
    rw [dite_eq_right hndiv, List.getElem?_eq_none]
    · rfl
    · rw [List.length_append, hlenc, hlenc, ← Nat.add_mul]
      omega

private theorem prodMSBFlippedBits_inj {t W m : ℕ} (ht : 1 ≤ t) (hW : m * t ≤ W) :
    Function.Injective (prodMSBFlippedBits (t := t) W m) := by
  intro P₁ P₂ h
  funext k
  apply flipMSB_injective t
  funext j
  let q : Fin W := ⟨k.val * t + (t - 1 - j.val), by
    have hk : k.val + 1 ≤ m := k.isLt
    have hkt : k.val * t + t ≤ m * t := by
      calc k.val * t + t = (k.val + 1) * t := by ring
        _ ≤ m * t := Nat.mul_le_mul_right t hk
    omega⟩
  have hdiv : q.val / t = k.val := by
    dsimp only [q]
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ ht, Nat.div_eq_of_lt (by omega), zero_add]
  have hmod : q.val % t = t - 1 - j.val := by
    dsimp only [q]
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hq := congrFun h q
  have hqlt : q.val / t < m := hdiv ▸ k.isLt
  rw [prodMSBFlippedBits, dite_eq_left ⟨ht, hqlt⟩, prodMSBFlippedBits,
    dite_eq_left ⟨ht, hqlt⟩] at hq
  simpa only [hdiv, hmod, show t - 1 - (t - 1 - j.val) = j.val by omega, Fin.eta] using hq

private noncomputable def ampK (n t : ℕ) (T rZ : ℝ) (k : ℕ) (x : BitString t) : ℝ :=
  gauss1DAmp (if k < n then T ^ 2 / 2 else rZ ^ 2 / 2) t x

private noncomputable def partialProductState (n t W : ℕ) (T rZ : ℝ) (m : ℕ) : Qubits W :=
  ∑ P : Fin m → BitString t,
    ((∏ k : Fin m, ampK n t T rZ k.val (P k) : ℝ) : ℂ) • ket (prodMSBFlippedBits W m P)

private theorem sum_prod_fin_eq_one {t : ℕ} (g : ℕ → BitString t → ℝ)
    (hg : ∀ k, ∑ x : BitString t, g k x = 1) (m : ℕ) :
    ∑ P : Fin m → BitString t, ∏ k : Fin m, g k.val (P k) = 1 := by
  induction m with
  | zero =>
    rw [Fintype.sum_unique]
    simp
  | succ m ih =>
    rw [← (Fin.snocEquiv (fun _ : Fin (m + 1) => BitString t)).sum_comp
        (fun P => ∏ k : Fin (m + 1), g k.val (P k)),
      Fintype.sum_prod_type]
    simp only [Fin.snocEquiv_apply, Fin.prod_univ_castSucc, Fin.snoc_castSucc,
      Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
    simp only [← Finset.sum_mul, ih, one_mul, hg m]

private theorem sum_norm_sq_partialAmp {n t : ℕ} (ht : 1 ≤ t) (T rZ : ℝ) (m : ℕ) :
    ∑ P : Fin m → BitString t, ‖((∏ k : Fin m, ampK n t T rZ k.val (P k) : ℝ) : ℂ)‖ ^ 2 = 1 := by
  have hterm (P : Fin m → BitString t) :
      ‖((∏ k : Fin m, ampK n t T rZ k.val (P k) : ℝ) : ℂ)‖ ^ 2 =
        ∏ k : Fin m, ampK n t T rZ k.val (P k) ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, ← Finset.prod_pow]
  simp_rw [hterm]
  exact sum_prod_fin_eq_one (fun k x => ampK n t T rZ k x ^ 2)
    (fun k => sum_gauss1DAmp_sq ht _) m

private theorem norm_partialProductState {n t W : ℕ} (ht : 1 ≤ t) (T rZ : ℝ) {m : ℕ}
    (hW : m * t ≤ W) : ‖partialProductState n t W T rZ m‖ = 1 := by
  rw [partialProductState, norm_sum_smul_ket_of_injOn (prodMSBFlippedBits_inj ht hW).injOn,
    sum_norm_sq_partialAmp ht T rZ m, Real.sqrt_one]

private theorem partialProductState_zero (n t W : ℕ) (T rZ : ℝ) :
    partialProductState n t W T rZ 0 = ket (inputState W []) := by
  rw [partialProductState, Fintype.sum_unique]
  simp only [Finset.univ_eq_empty, Finset.prod_empty, Complex.ofReal_one, one_smul]
  congr 1
  funext q
  simp [prodMSBFlippedBits, inputState]

private def prodSplitEquiv (n t : ℕ) :
    (Fin (n + n) → BitString t) ≃ (Fin n → ZMod (2 ^ t)) × (Fin n → ZMod (2 ^ t)) where
  toFun X :=
    (fun i => dyadicBitEquivZMod t (X (Fin.castAdd n i)),
     fun i => dyadicBitEquivZMod t (X (Fin.natAdd n i)))
  invFun p k :=
    if hk : k.val < n then (dyadicBitEquivZMod t).symm (p.1 ⟨k.val, hk⟩)
    else (dyadicBitEquivZMod t).symm (p.2 ⟨k.val - n, by omega⟩)
  left_inv X := by
    funext k
    dsimp only
    split_ifs with hk
    · have : Fin.castAdd n ⟨k.val, hk⟩ = k := Fin.ext rfl
      rw [this, Equiv.symm_apply_apply]
    · have : Fin.natAdd n ⟨k.val - n, by omega⟩ = k := Fin.ext (by simp; omega)
      rw [this, Equiv.symm_apply_apply]
  right_inv p := by
    ext i <;> simp

private theorem partialProductState_end {n t W : ℕ} (ht : 1 ≤ t) (hW : (n + n) * t ≤ W)
    (T rZ : ℝ) :
    partialProductState n t W T rZ (n + n) = productGaussianInputState n t W T rZ := by
  let ZU : ℝ := Real.sqrt (gaussianRootMass (T ^ 2 / 2) t)
  let ZZ : ℝ := Real.sqrt (gaussianRootMass (rZ ^ 2 / 2) t)
  let c : ℝ := ZU ^ n * ZZ ^ n
  have hZU : 0 < ZU := Real.sqrt_pos.mpr (gaussianRootMass_pos' ht _)
  have hZZ : 0 < ZZ := Real.sqrt_pos.mpr (gaussianRootMass_pos' ht _)
  have hc : 0 < c := mul_pos (pow_pos hZU n) (pow_pos hZZ n)
  let S : Qubits W :=
    ∑ p : (Fin n → ZMod (2 ^ t)) × (Fin n → ZMod (2 ^ t)),
      ((gaussianWeight T (toVecℤ fun i => (p.1 i).valMinAbs) *
        gaussianWeight rZ (toVecℤ fun i => (p.2 i).valMinAbs) : ℝ) : ℂ) •
        ket (inputState W (encodeVecModPow2 p.1 ++ encodeVecModPow2 p.2))
  have hS : S = ((c : ℝ) : ℂ) • partialProductState n t W T rZ (n + n) := by
    dsimp only [S]
    rw [← (prodSplitEquiv n t).sum_comp, partialProductState, Finset.smul_sum]
    refine Finset.sum_congr rfl fun X _ => ?_
    have hprod : ∏ k : Fin (n + n), ampK n t T rZ k.val (X k) =
        (gaussianWeight T
            (toVecℤ fun i => (dyadicBitEquivZMod t (X (Fin.castAdd n i))).valMinAbs) *
         gaussianWeight rZ
            (toVecℤ fun i => (dyadicBitEquivZMod t (X (Fin.natAdd n i))).valMinAbs)) /
          c := by
      rw [Fin.prod_univ_add]
      have h1 : ∏ i : Fin n, ampK n t T rZ (Fin.castAdd n i).val (X (Fin.castAdd n i)) =
          gaussianWeight T
            (toVecℤ fun i => (dyadicBitEquivZMod t (X (Fin.castAdd n i))).valMinAbs) /
            ZU ^ n := by
        simp only [ampK, Fin.val_castAdd, Fin.isLt, ↓reduceIte, gauss1DAmp_half_sq,
          Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [gaussianWeight_toVecℤ]
        congr 1
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [valMinAbs_dyadicBitEquivZMod_sq ht]
      have h2 : ∏ i : Fin n, ampK n t T rZ (Fin.natAdd n i).val (X (Fin.natAdd n i)) =
          gaussianWeight rZ
            (toVecℤ fun i => (dyadicBitEquivZMod t (X (Fin.natAdd n i))).valMinAbs) /
            ZZ ^ n := by
        simp only [ampK, Fin.val_natAdd, show ∀ i : Fin n, ¬ (n + i.val < n) by omega, ↓reduceIte,
          gauss1DAmp_half_sq, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
        rw [gaussianWeight_toVecℤ]
        congr 1
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [valMinAbs_dyadicBitEquivZMod_sq ht]
      rw [h1, h2]
      simp only [c]
      ring
    rw [smul_smul, ← Complex.ofReal_mul, hprod, mul_div_cancel₀ _ hc.ne']
    simp only [prodSplitEquiv, Equiv.coe_fn_mk]
    rw [inputState_encodeVecModPow2_dyadicBitEquivZMod ht X]
  have hnormS : ‖S‖ = c := by
    rw [hS, norm_smul, norm_partialProductState ht T rZ hW, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hc.le]
  change partialProductState n t W T rZ (n + n) = NormedSpace.normalize S
  rw [NormedSpace.normalize, hnormS, hS, ← Complex.coe_smul, smul_smul, ← Complex.ofReal_mul,
    inv_mul_cancel₀ hc.ne', Complex.ofReal_one, one_smul]

/-- **Exact tensor-product factorization of `productGaussianInputState`**: for `t ≥ 1` and
`(n + n) * t ≤ W`, `productGaussianInputState n t W T rZ` equals the `2n`-fold product
superposition of `truncatedGaussianState t (T² / 2) t` (first `n` blocks) and
`truncatedGaussianState t (rZ² / 2) t` (next `n` blocks), mapped from big-endian offset-binary
coordinates to LSB-first two's complement via `dyadicBitEquivZMod t`. -/
theorem productGaussianInputState_eq_tensor {n t W : ℕ} (ht : 1 ≤ t) (hW : (n + n) * t ≤ W)
    (T rZ : ℝ) :
    productGaussianInputState n t W T rZ =
      ∑ X : Fin (n + n) → BitString t,
        (∏ k : Fin (n + n),
          (truncatedGaussianState t (if k.val < n then T ^ 2 / 2 else rZ ^ 2 / 2) t).ofLp
            (X k)) •
          ket (inputState W
            (encodeVecModPow2 (fun i : Fin n => dyadicBitEquivZMod t (X (Fin.castAdd n i))) ++
             encodeVecModPow2 (fun i : Fin n => dyadicBitEquivZMod t (X (Fin.natAdd n i))))) := by
  rw [← partialProductState_end ht hW T rZ, partialProductState]
  refine Finset.sum_congr rfl fun X _ => ?_
  have hprod : ((∏ k : Fin (n + n), ampK n t T rZ k.val (X k) : ℝ) : ℂ) =
      ∏ k : Fin (n + n),
        (truncatedGaussianState t (if k.val < n then T ^ 2 / 2 else rZ ^ 2 / 2) t).ofLp
          (X k) := by
    push_cast
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [truncatedGaussianState_ofLp_self, ampK]
  rw [hprod, inputState_encodeVecModPow2_dyadicBitEquivZMod ht X]

/-- At `t = 0`, `ZMod 1` is trivial and `productGaussianInputState n 0 W T rZ = |0⟩`. -/
theorem productGaussianInputState_zero_depth (n W : ℕ) (T rZ : ℝ) :
    productGaussianInputState n 0 W T rZ = ket (inputState W []) := by
  have : Subsingleton (ZMod (2 ^ 0)) := by
    rw [pow_zero]
    infer_instance
  have huniq : ∀ p : (Fin n → ZMod (2 ^ 0)) × (Fin n → ZMod (2 ^ 0)), p = (0, 0) := fun p => by
    ext i <;> exact Subsingleton.elim _ _
  have hnil : ∀ u : Fin n → ZMod (2 ^ 0), encodeVecModPow2 u = [] := fun u =>
    List.eq_nil_of_length_eq_zero (by simp)
  have hsum :
      (∑ p : (Fin n → ZMod (2 ^ 0)) × (Fin n → ZMod (2 ^ 0)),
        ((gaussianWeight T (toVecℤ fun i => (p.1 i).valMinAbs) *
          gaussianWeight rZ (toVecℤ fun i => (p.2 i).valMinAbs) : ℝ) : ℂ) •
          ket (inputState W (encodeVecModPow2 p.1 ++ encodeVecModPow2 p.2))) =
        ((gaussianWeight T (toVecℤ fun _ : Fin n => ((0 : ZMod (2 ^ 0))).valMinAbs) *
          gaussianWeight rZ (toVecℤ fun _ : Fin n => ((0 : ZMod (2 ^ 0))).valMinAbs) : ℝ) : ℂ) •
          ket (inputState W []) := by
    rw [Finset.sum_eq_single (0, 0)]
    · rw [hnil, List.nil_append]
      rfl
    · intro p _ hp
      exact absurd (huniq p) hp
    · intro hmem
      exact absurd (Finset.mem_univ (0, 0)) hmem
  have hpos : 0 < gaussianWeight T (toVecℤ fun _ : Fin n => ((0 : ZMod (2 ^ 0))).valMinAbs) *
      gaussianWeight rZ (toVecℤ fun _ : Fin n => ((0 : ZMod (2 ^ 0))).valMinAbs) :=
    mul_pos (gaussianWeight_pos _ _) (gaussianWeight_pos _ _)
  unfold productGaussianInputState
  rw [hsum, NormedSpace.normalize, norm_smul, Complex.norm_real, Real.norm_of_nonneg hpos.le,
    norm_ket, mul_one, ← Complex.coe_smul, smul_smul, ← Complex.ofReal_mul,
    inv_mul_cancel₀ hpos.ne', Complex.ofReal_one, one_smul]

/-! ### 4. Shared-ancilla product preparation circuit and telescoping bound -/

/-- Wire map from a 1-D `w`-qubit circuit (`0 .. t - 1` data, `t .. w - 1` ancillas) to block
`k` of a `(n + n) * t + (w - t)` register, reversing data wires `q ↦ k * t + (t - 1 - q)` and
sharing ancilla wires at `dataW + (q - t)`. -/
@[expose] def blockWireMap (t dataW k q : ℕ) : ℕ :=
  if q < t then k * t + (t - 1 - q) else dataW + (q - t)

/-- Shared-ancilla `2n`-fold discrete Gaussian state-preparation circuit from 1-D dyadic
circuits `gatesU` (width `T² / 2`) and `gatesZ` (width `rZ² / 2`). For `t ≥ 1`, block
`k < n + n` runs the 1-D circuit plus an MSB `NOT` gate remapped via `blockWireMap`, reusing
the single shared ancilla block `(n + n) * t ..`; for `t = 0`, returns `[]`. -/
@[expose] def productGaussianPrepCodes (n t : ℕ) (gatesU gatesZ : List DyadicGateCode) :
    List DyadicGateCode :=
  if t = 0 then []
  else
    (List.range (n + n)).flatMap fun k =>
      remapDyadicGates (blockWireMap t ((n + n) * t) k)
        ((if k < n then gatesU else gatesZ) ++ [.base ⟨false, ⟨false, 0, []⟩⟩])

private def blockWireEmb (n : ℕ) {t w W : ℕ} (_ht : 1 ≤ t) (hw : t ≤ w)
    (hW : (n + n) * t + (w - t) ≤ W) {k : ℕ} (hk : k < n + n) : Fin w ↪ Fin W where
  toFun q := ⟨blockWireMap t ((n + n) * t) k q.val, by
    dsimp only [blockWireMap]
    split_ifs with hq
    · have hkt : k * t + t ≤ (n + n) * t := by
        calc k * t + t = (k + 1) * t := by ring
          _ ≤ (n + n) * t := Nat.mul_le_mul_right t hk
      omega
    · omega⟩
  inj' q₁ q₂ h := by
    have hval := congrArg Fin.val h
    dsimp only [blockWireMap] at hval
    have hkt : k * t + t ≤ (n + n) * t := by
      calc k * t + t = (k + 1) * t := by ring
        _ ≤ (n + n) * t := Nat.mul_le_mul_right t hk
    split_ifs at hval with h₁ h₂ <;> exact Fin.ext (by omega)

private theorem blockWireEmb_val (n : ℕ) {t w W : ℕ} (ht : 1 ≤ t) (hw : t ≤ w)
    (hW : (n + n) * t + (w - t) ≤ W) {k : ℕ} (hk : k < n + n) (i : Fin w) :
    (blockWireEmb n ht hw hW hk i : ℕ) = blockWireMap t ((n + n) * t) k i.val :=
  rfl

private theorem wellFormed_not0Code {w : ℕ} (hw : 1 ≤ w) :
    DyadicGateCode.WellFormed w (.base ⟨false, ⟨false, 0, []⟩⟩) :=
  ⟨by simp, List.nodup_singleton 0, by simp; omega⟩

/-- Every gate in `productGaussianPrepCodes n t gatesU gatesZ` is well formed on any register of
width `W ≥ (n + n) * t + (w - t)` (and on any width `W` when `t = 0`), provided `gatesU` and
`gatesZ` are well formed on `w` with `t ≤ w`. -/
theorem wellFormed_productGaussianPrepCodes {n t w W : ℕ} (hw : t ≤ w)
    (hW : (n + n) * t + (w - t) ≤ W) {gatesU gatesZ : List DyadicGateCode}
    (hgatesU : ∀ g ∈ gatesU, g.WellFormed w) (hgatesZ : ∀ g ∈ gatesZ, g.WellFormed w) :
    ∀ g ∈ productGaussianPrepCodes n t gatesU gatesZ, g.WellFormed W := by
  intro g hg
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp [productGaussianPrepCodes] at hg
  · rw [productGaussianPrepCodes, ite_eq_right ht.ne'] at hg
    obtain ⟨k, hk, hmap⟩ := List.mem_flatMap.mp hg
    rw [remapDyadicGates] at hmap
    obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hmap
    have hwf₀ : g₀.WellFormed w := by
      rw [List.mem_append, List.mem_singleton] at hg₀
      rcases hg₀ with h | rfl
      · split_ifs at h with hkn
        · exact hgatesU g₀ h
        · exact hgatesZ g₀ h
      · exact wellFormed_not0Code (le_trans ht hw)
    exact hwf₀.relabel (blockWireEmb n ht hw hW (List.mem_range.mp hk))
      (blockWireMap t ((n + n) * t) k) (fun _ => rfl)

/-- `productGaussianPrepCodes` is computable in polynomial time whenever its dimension, bit width,
and 1-D circuit families are polynomial-time computable. -/
@[fun_prop]
theorem computableInPolyTime_productGaussianPrepCodes {γ : Type} {enc : γ ↪ List Bool}
    {n t : γ → ℕ} {gatesU gatesZ : γ → List DyadicGateCode}
    (hn : ComputableInPolyTime n enc encUnary) (ht : ComputableInPolyTime t enc encUnary)
    (hU : ComputableInPolyTime gatesU enc (encList encDyadicGateCode))
    (hZ : ComputableInPolyTime gatesZ enc (encList encDyadicGateCode)) :
    ComputableInPolyTime (fun x => productGaussianPrepCodes (n x) (t x) (gatesU x) (gatesZ x))
      enc (encList encDyadicGateCode) := by
  have hmap : ComputableInPolyTime
      (fun p : (γ × ℕ) × ℕ => blockWireMap (t p.1.1) ((n p.1.1 + n p.1.1) * t p.1.1) p.1.2 p.2)
      (encProd (encProd enc encUnary) encUnary) encUnary := by
    polytime [blockWireMap]
  have hgs : ComputableInPolyTime
      (fun p : γ × ℕ =>
        (if p.2 < n p.1 then gatesU p.1 else gatesZ p.1) ++ [.base ⟨false, ⟨false, 0, []⟩⟩])
      (encProd enc encUnary) (encList encDyadicGateCode) := by
    polytime
  have hstep := computableInPolyTime_remapDyadicGates
    (ρ := fun p : γ × ℕ => blockWireMap (t p.1) ((n p.1 + n p.1) * t p.1) p.2) hmap hgs
  have hflat : ComputableInPolyTime
      (fun x => (List.range (n x + n x)).flatMap fun k =>
        remapDyadicGates (blockWireMap (t x) ((n x + n x) * t x) k)
          ((if k < n x then gatesU x else gatesZ x) ++ [.base ⟨false, ⟨false, 0, []⟩⟩]))
      enc (encList encDyadicGateCode) :=
    ComputableInPolyTime.flatMapWithInput (by polytime) hstep
  polytime [productGaussianPrepCodes]

private theorem norm_sum_smul_embedState {ι : Type*} [Fintype ι] {w W : ℕ} (e : Fin w ↪ Fin W)
    (c : ι → ℂ) (pad : ι → (Fin W → Bool))
    (hdisj : ∀ p p', p ≠ p' → ¬ AgreeOff e (pad p) (pad p')) (δ : Qubits w) :
    ‖∑ p : ι, c p • embedState e (pad p) δ‖ = √(∑ p : ι, ‖c p‖ ^ 2) * ‖δ‖ := by
  have hinj : Function.Injective (fun pz : ι × (Fin w → Bool) => glue e pz.2 (pad pz.1)) := by
    intro ⟨p₁, z₁⟩ ⟨p₂, z₂⟩ h
    dsimp only at h
    have hz : z₁ = z₂ := by
      have := congrArg (· ∘ e) h
      simpa only [glue_comp] using this
    have hp : p₁ = p₂ := by
      by_contra hne
      exact hdisj p₁ p₂ hne
        ((agreeOff_glue e z₁ (pad p₁)).symm.trans (h ▸ agreeOff_glue e z₂ (pad p₂)))
    exact Prod.ext hp hz
  have hsum : (∑ p : ι, c p • embedState e (pad p) δ) =
      ∑ pz : ι × (Fin w → Bool), (c pz.1 * δ.ofLp pz.2) • ket (glue e pz.2 (pad pz.1)) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [embedState_eq_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [smul_smul]
  rw [hsum, norm_sum_smul_ket_of_injOn hinj.injOn]
  simp only [Complex.norm_mul, mul_pow, Fintype.sum_prod_type, ← Finset.sum_mul,
    ← Finset.mul_sum]
  rw [← EuclideanSpace.norm_sq_eq δ, Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Real.sqrt_sq (norm_nonneg δ)]

private theorem eval_not0_ket {w t : ℕ} (ht : 1 ≤ t) (hw : t ≤ w) (x : BitString t) :
    Circuit.eval (Circuit.ofDyadicCodes w [.base ⟨false, ⟨false, 0, []⟩⟩])
        (ket (inputState w (List.ofFn x))) =
      ket (inputState w (List.ofFn (flipMSB t x))) := by
  have h0w : 0 < w := lt_of_lt_of_le Nat.zero_lt_one (le_trans ht hw)
  have hwf : GateCode.WellFormed w ⟨false, 0, []⟩ :=
    ⟨by simp, List.nodup_singleton 0, by simp [h0w]⟩
  have hcls : GateCode.IsClassical w [⟨false, 0, []⟩] :=
    GateCode.IsClassical.cons.mpr ⟨⟨rfl, hwf⟩, fun _ h => by simp at h⟩
  rw [show ([DyadicGateCode.base ⟨false, ⟨false, 0, []⟩⟩] : List DyadicGateCode) =
      ([⟨false, 0, []⟩] : List GateCode).map (fun g => DyadicGateCode.base ⟨false, g⟩) from rfl,
    Circuit.ofDyadicCodes_map_gateCode, Circuit.eval_ofCodes_ket hcls]
  simp only [GateCode.classicalRun_cons, GateCode.classicalRun_nil, GateCode.classicalStep,
    h0w, ↓reduceDIte, List.all_nil, Bool.xor_true]
  congr 1
  funext j
  by_cases hj0 : j.val = 0
  · have hjz : j = ⟨0, h0w⟩ := Fin.ext hj0
    subst hjz
    simp [Function.update_self, inputState, flipMSB, show 0 < t from ht]
  · have hne : j ≠ ⟨0, h0w⟩ := fun h => hj0 (congrArg Fin.val h)
    rw [Function.update_of_ne hne]
    simp [inputState, flipMSB, hj0]

private theorem agreeOff_blockWireEmb_partial {n t w W k : ℕ} (ht : 1 ≤ t) (hw : t ≤ w)
    (hW : (n + n) * t + (w - t) ≤ W) (hk : k < n + n) (P : Fin k → BitString t) :
    glue (blockWireEmb n ht hw hW hk) (inputState w []) (prodMSBFlippedBits W k P) =
      prodMSBFlippedBits W k P := by
  funext q
  by_cases hq : ∃ i, blockWireEmb n ht hw hW hk i = q
  · obtain ⟨i, rfl⟩ := hq
    rw [glue_apply_emb, show inputState w [] i = false from rfl]
    symm
    refine dite_eq_right fun ⟨_, hlt⟩ => ?_
    rw [blockWireEmb_val] at hlt
    dsimp only [blockWireMap] at hlt
    split_ifs at hlt with hi
    · rw [Nat.add_comm, Nat.add_mul_div_right _ _ ht, Nat.div_eq_of_lt (by omega), zero_add] at hlt
      exact absurd hlt (lt_irrefl k)
    · have : (n + n) * t ≤ ((n + n) * t + (i.val - t)) := Nat.le_add_right _ _
      have hdiv : n + n ≤ ((n + n) * t + (i.val - t)) / t :=
        (Nat.le_div_iff_mul_le ht).mpr (by simp [Nat.mul_comm])
      omega
  · exact glue_of_not _ _ _ (forall_not_of_not_exists hq)

private theorem glue_snoc_partial_on {n t w W k : ℕ} (ht : 1 ≤ t) (hw : t ≤ w)
    (hW : (n + n) * t + (w - t) ≤ W) (hk : k < n + n) (P : Fin k → BitString t)
    (x : BitString t) (i : Fin w) :
    inputState w (List.ofFn (flipMSB t x)) i =
      prodMSBFlippedBits W (k + 1) (Fin.snoc P x) (blockWireEmb n ht hw hW hk i) := by
  by_cases hi : i.val < t
  · have hval : (blockWireEmb n ht hw hW hk i : ℕ) = k * t + (t - 1 - i.val) := by
      rw [blockWireEmb_val]
      simp [blockWireMap, hi]
    have hdiv : (blockWireEmb n ht hw hW hk i : ℕ) / t = k := by
      rw [hval, Nat.add_comm, Nat.add_mul_div_right _ _ ht, Nat.div_eq_of_lt (by omega), zero_add]
    have hmod : (blockWireEmb n ht hw hW hk i : ℕ) % t = t - 1 - i.val := by
      rw [hval, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hlt_k : (blockWireEmb n ht hw hW hk i : ℕ) / t < k + 1 := by
      rw [hdiv]
      exact Nat.lt_succ_self k
    dsimp only [prodMSBFlippedBits]
    rw [dite_eq_left ⟨ht, hlt_k⟩]
    simp only [inputState, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hi, ↓reduceDIte,
      Option.getD_some]
    have hidx : (⟨(blockWireEmb n ht hw hW hk i : ℕ) / t, hlt_k⟩ : Fin (k + 1)) = Fin.last k :=
      Fin.ext hdiv
    have hsnoc : Fin.snoc (α := fun _ => BitString t) P x
        ⟨(blockWireEmb n ht hw hW hk i : ℕ) / t, hlt_k⟩ = x := by
      rw [hidx, Fin.snoc_last]
    rw [hsnoc]
    congr 1
    exact Fin.ext (by simp [hmod]; omega)
  · have hval : (blockWireEmb n ht hw hW hk i : ℕ) = (n + n) * t + (i.val - t) := by
      rw [blockWireEmb_val]
      simp [blockWireMap, hi]
    have hdiv : n + n ≤ (blockWireEmb n ht hw hW hk i : ℕ) / t := by
      rw [Nat.le_div_iff_mul_le ht, hval, Nat.mul_comm]
      exact Nat.le_add_right _ _
    have hlen : (List.ofFn (flipMSB t x)).length ≤ i.val := by simpa using not_lt.mp hi
    rw [inputState, List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen, Option.getD_none]
    symm
    exact dite_eq_right fun ⟨_, hlt⟩ => by omega

private theorem glue_snoc_partial {n t w W k : ℕ} (ht : 1 ≤ t) (hw : t ≤ w)
    (hW : (n + n) * t + (w - t) ≤ W) (hk : k < n + n) (P : Fin k → BitString t)
    (x : BitString t) :
    glue (blockWireEmb n ht hw hW hk) (inputState w (List.ofFn (flipMSB t x)))
        (prodMSBFlippedBits W k P) =
      prodMSBFlippedBits W (k + 1) (Fin.snoc P x) := by
  funext q
  by_cases hq : ∃ i, blockWireEmb n ht hw hW hk i = q
  · obtain ⟨i, rfl⟩ := hq
    rw [glue_apply_emb]
    exact glue_snoc_partial_on ht hw hW hk P x i
  · rw [glue_of_not _ _ _ (forall_not_of_not_exists hq)]
    have hrem : q.val % t < t := Nat.mod_lt q.val ht
    have hnotk : q.val / t ≠ k := fun hdiv => hq
      ⟨⟨t - 1 - q.val % t, by omega⟩, Fin.ext <| by
        have hsub : t - 1 - (t - 1 - q.val % t) = q.val % t := by omega
        have hqeq := Nat.div_add_mod q.val t
        rw [Nat.mul_comm t (q.val / t)] at hqeq
        rw [blockWireEmb_val]
        dsimp only [blockWireMap]
        rw [ite_eq_left (by omega), ← hdiv, hsub]
        exact hqeq⟩
    dsimp only [prodMSBFlippedBits]
    by_cases h1 : q.val / t < k
    · rw [dite_eq_left ⟨ht, h1⟩, dite_eq_left ⟨ht, Nat.lt_succ_of_lt h1⟩]
      have hidx : (⟨q.val / t, Nat.lt_succ_of_lt h1⟩ : Fin (k + 1)) =
          Fin.castSucc ⟨q.val / t, h1⟩ := rfl
      rw [hidx, Fin.snoc_castSucc]
    · rw [dite_eq_right (fun ⟨_, h⟩ => h1 h),
        dite_eq_right (fun ⟨_, h⟩ => h1 (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h) hnotk))]

private theorem prodMSBFlippedBits_disjointOff {n t w W k : ℕ} (ht : 1 ≤ t) (hw : t ≤ w)
    (hW : (n + n) * t + (w - t) ≤ W) (hk : k < n + n) {P₁ P₂ : Fin k → BitString t}
    (hne : P₁ ≠ P₂) :
    ¬ AgreeOff (blockWireEmb n ht hw hW hk) (prodMSBFlippedBits W k P₁)
        (prodMSBFlippedBits W k P₂) := by
  intro hagree
  apply hne
  funext j
  apply flipMSB_injective t
  funext r
  let q : Fin W := ⟨j.val * t + (t - 1 - r.val), by
    have hjt : j.val * t + t ≤ k * t := by
      calc j.val * t + t = (j.val + 1) * t := by ring
        _ ≤ k * t := Nat.mul_le_mul_right t j.isLt
    have hkt : k * t ≤ (n + n) * t := Nat.mul_le_mul_right t hk.le
    omega⟩
  have hdiv : q.val / t = j.val := by
    dsimp only [q]
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ ht, Nat.div_eq_of_lt (by omega), zero_add]
  have hmod : q.val % t = t - 1 - r.val := by
    dsimp only [q]
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hqnot : ¬ ∃ i, blockWireEmb n ht hw hW hk i = q := by
    rintro ⟨i, hi⟩
    have hval := congrArg Fin.val hi
    rw [blockWireEmb_val] at hval
    dsimp only [blockWireMap, q] at hval
    split_ifs at hval with hlt
    · have h1 := congrArg (· / t) hval
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ ht, Nat.div_eq_of_lt (by omega), zero_add,
        Nat.add_comm, Nat.add_mul_div_right _ _ ht, Nat.div_eq_of_lt (by omega), zero_add] at h1
      exact absurd h1 (Nat.ne_of_gt j.isLt)
    · have hkt : k * t ≤ (n + n) * t := Nat.mul_le_mul_right t hk.le
      have hjt : j.val * t + t ≤ k * t := by
        calc j.val * t + t = (j.val + 1) * t := by ring
          _ ≤ k * t := Nat.mul_le_mul_right t j.isLt
      omega
  have hqeq := hagree q (forall_not_of_not_exists hqnot)
  have hlt_j : q.val / t < k := by
    rw [hdiv]
    exact j.isLt
  rw [prodMSBFlippedBits, dite_eq_left ⟨ht, hlt_j⟩,
    prodMSBFlippedBits, dite_eq_left ⟨ht, hlt_j⟩] at hqeq
  simpa only [hdiv, hmod, show t - 1 - (t - 1 - r.val) = r.val by omega, Fin.eta] using hqeq

private theorem step_productGaussianPrep_lhs {n t w W k : ℕ} (ht : 1 ≤ t) (hw : t ≤ w)
    (hW : (n + n) * t + (w - t) ≤ W) (hk : k < n + n) (gs : List DyadicGateCode)
    (hgs : ∀ g ∈ gs, g.WellFormed w) (T rZ : ℝ) :
    let e := blockWireEmb n ht hw hW hk
    let U1 := (Circuit.ofDyadicCodes w [.base ⟨false, ⟨false, 0, []⟩⟩]).eval
    (Circuit.ofDyadicCodes W
        (remapDyadicGates (blockWireMap t ((n + n) * t) k)
          (gs ++ [.base ⟨false, ⟨false, 0, []⟩⟩]))).eval
        (partialProductState n t W T rZ k) =
      ∑ P : Fin k → BitString t,
        ((∏ j : Fin k, ampK n t T rZ j.val (P j) : ℝ) : ℂ) •
          embedState e (prodMSBFlippedBits W k P)
            (U1 ((Circuit.ofDyadicCodes w gs).run (inputState w []))) := by
  intro e U1
  have hgs' : ∀ g ∈ gs ++ [.base ⟨false, ⟨false, 0, []⟩⟩], g.WellFormed w := fun g hg => by
    rw [List.mem_append, List.mem_singleton] at hg
    rcases hg with h | rfl
    · exact hgs g h
    · exact wellFormed_not0Code (le_trans ht hw)
  have hmap : Circuit.ofDyadicCodes W
      (remapDyadicGates (blockWireMap t ((n + n) * t) k)
        (gs ++ [.base ⟨false, ⟨false, 0, []⟩⟩])) =
      (Circuit.ofDyadicCodes w (gs ++ [.base ⟨false, ⟨false, 0, []⟩⟩])).mapWires e :=
    Circuit.ofDyadicCodes_remapDyadicGates e _ (fun _ => rfl) hgs'
  rw [hmap, partialProductState, map_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [map_smul]
  congr 1
  have hket0 : ket (prodMSBFlippedBits W k P) =
      embedState e (prodMSBFlippedBits W k P) (ket (inputState w [])) := by
    rw [embedState_ket, agreeOff_blockWireEmb_partial]
  rw [hket0, Circuit.eval_mapWires_embedState, Circuit.ofDyadicCodes_append, Circuit.eval_append]
  rfl

private theorem step_productGaussianPrep_rhs {n t w W k : ℕ} (ht : 1 ≤ t) (hw : t ≤ w)
    (hW : (n + n) * t + (w - t) ≤ W) (hk : k < n + n) (T rZ : ℝ) :
    let e := blockWireEmb n ht hw hW hk
    let U1 := (Circuit.ofDyadicCodes w [.base ⟨false, ⟨false, 0, []⟩⟩]).eval
    partialProductState n t W T rZ (k + 1) =
      ∑ P : Fin k → BitString t,
        ((∏ j : Fin k, ampK n t T rZ j.val (P j) : ℝ) : ℂ) •
          embedState e (prodMSBFlippedBits W k P)
            (U1 (truncatedGaussianState w (if k < n then T ^ 2 / 2 else rZ ^ 2 / 2) t)) := by
  intro e U1
  rw [partialProductState, ← (Fin.snocEquiv (fun _ : Fin (k + 1) => BitString t)).sum_comp
    (fun P => ((∏ j : Fin (k + 1), ampK n t T rZ j.val (P j) : ℝ) : ℂ) •
      ket (prodMSBFlippedBits W (k + 1) P)),
    Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro P _
  rw [truncatedGaussianState, map_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl ?_
  intro x _
  rw [Fin.snocEquiv_apply, map_smul, map_smul, smul_smul, ← Complex.ofReal_mul,
    eval_not0_ket ht hw x, embedState_ket, glue_snoc_partial]
  have hamp : ∏ j : Fin (k + 1),
      ampK n t T rZ j.val (Fin.snoc (α := fun _ => BitString t) P x j) =
      (∏ j : Fin k, ampK n t T rZ j.val (P j)) * ampK n t T rZ k x := by
    rw [Fin.prod_univ_castSucc]
    simp [Fin.snoc]
  rw [hamp]
  rfl

private theorem step_productGaussianPrep_le {n t w W k : ℕ} (ht : 1 ≤ t) (hw : t ≤ w)
    (hW : (n + n) * t + (w - t) ≤ W) (hk : k < n + n) (gs : List DyadicGateCode)
    (hgs : ∀ g ∈ gs, g.WellFormed w) (T rZ ε : ℝ)
    (herr : ‖(Circuit.ofDyadicCodes w gs).run (inputState w []) -
        truncatedGaussianState w (if k < n then T ^ 2 / 2 else rZ ^ 2 / 2) t‖ ≤ ε) :
    ‖(Circuit.ofDyadicCodes W
        (remapDyadicGates (blockWireMap t ((n + n) * t) k)
          (gs ++ [.base ⟨false, ⟨false, 0, []⟩⟩]))).eval
        (partialProductState n t W T rZ k) -
        partialProductState n t W T rZ (k + 1)‖ ≤ ε := by
  let e := blockWireEmb n ht hw hW hk
  let U1 := (Circuit.ofDyadicCodes w [.base ⟨false, ⟨false, 0, []⟩⟩]).eval
  let δ := U1 ((Circuit.ofDyadicCodes w gs).run (inputState w []) -
    truncatedGaussianState w (if k < n then T ^ 2 / 2 else rZ ^ 2 / 2) t)
  rw [step_productGaussianPrep_lhs ht hw hW hk gs hgs T rZ,
    step_productGaussianPrep_rhs ht hw hW hk T rZ, ← Finset.sum_sub_distrib]
  have hdiff :
      (∑ P : Fin k → BitString t,
        (((∏ j : Fin k, ampK n t T rZ j.val (P j) : ℝ) : ℂ) •
          embedState e (prodMSBFlippedBits W k P)
            (U1 ((Circuit.ofDyadicCodes w gs).run (inputState w []))) -
         ((∏ j : Fin k, ampK n t T rZ j.val (P j) : ℝ) : ℂ) •
          embedState e (prodMSBFlippedBits W k P)
            (U1 (truncatedGaussianState w (if k < n then T ^ 2 / 2 else rZ ^ 2 / 2) t)))) =
      ∑ P : Fin k → BitString t,
        ((∏ j : Fin k, ampK n t T rZ j.val (P j) : ℝ) : ℂ) •
          embedState e (prodMSBFlippedBits W k P) δ := by
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [← smul_sub, ← map_sub, ← map_sub]
  rw [hdiff, norm_sum_smul_embedState e _ _ (fun _ _ hne =>
    prodMSBFlippedBits_disjointOff ht hw hW hk hne), sum_norm_sq_partialAmp ht T rZ k,
    Real.sqrt_one, one_mul]
  dsimp only [δ, U1]
  rw [Circuit.norm_eval]
  exact herr

private theorem prefix_productGaussianPrep_le {n t w W : ℕ} (ht : 1 ≤ t) (hw : t ≤ w)
    (hW : (n + n) * t + (w - t) ≤ W) {gatesU gatesZ : List DyadicGateCode}
    (hgatesU : ∀ g ∈ gatesU, g.WellFormed w) (hgatesZ : ∀ g ∈ gatesZ, g.WellFormed w)
    {T rZ εU εZ : ℝ}
    (hU : ‖(Circuit.ofDyadicCodes w gatesU).run (inputState w []) -
        truncatedGaussianState w (T ^ 2 / 2) t‖ ≤ εU)
    (hZ : ‖(Circuit.ofDyadicCodes w gatesZ).run (inputState w []) -
        truncatedGaussianState w (rZ ^ 2 / 2) t‖ ≤ εZ)
    (m : ℕ) (hm : m ≤ n + n) :
    let stepFn := fun k => remapDyadicGates (blockWireMap t ((n + n) * t) k)
      ((if k < n then gatesU else gatesZ) ++ [.base ⟨false, ⟨false, 0, []⟩⟩])
    ‖(Circuit.ofDyadicCodes W ((List.range m).flatMap stepFn)).run (inputState W []) -
        partialProductState n t W T rZ m‖ ≤
      ((min m n : ℕ) : ℝ) * εU + ((m - n : ℕ) : ℝ) * εZ := by
  intro stepFn
  induction m with
  | zero =>
    simp [Circuit.run, Circuit.ofDyadicCodes, partialProductState_zero]
  | succ m ih =>
    have hm' : m < n + n := hm
    have hprev := ih hm'.le
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton,
      Circuit.ofDyadicCodes_append, Circuit.run, Circuit.eval_append]
    let ψ := (Circuit.ofDyadicCodes W ((List.range m).flatMap stepFn)).run (inputState W [])
    let φ := partialProductState n t W T rZ m
    let φ' := partialProductState n t W T rZ (m + 1)
    let C := Circuit.ofDyadicCodes W (stepFn m)
    have htri : ‖C.eval ψ - φ'‖ ≤ ‖ψ - φ‖ + ‖C.eval φ - φ'‖ := by
      have h1 := norm_sub_le_norm_sub_add_norm_sub (C.eval ψ) (C.eval φ) φ'
      rwa [← map_sub, Circuit.norm_eval] at h1
    by_cases hmn : m < n
    · have hstep : ‖C.eval φ - φ'‖ ≤ εU := by
        dsimp only [C, stepFn, φ, φ']
        rw [ite_eq_left hmn]
        exact step_productGaussianPrep_le ht hw hW hm' gatesU hgatesU T rZ εU
          (by simpa [hmn] using hU)
      have h1 : min (m + 1) n = min m n + 1 := by omega
      have h2 : m + 1 - n = 0 := by omega
      have h3 : m - n = 0 := by omega
      have hcalc : ((min m n : ℕ) : ℝ) * εU + ((m - n : ℕ) : ℝ) * εZ + εU =
          ((min (m + 1) n : ℕ) : ℝ) * εU + ((m + 1 - n : ℕ) : ℝ) * εZ := by
        rw [h1, h2, h3]
        push_cast
        ring
      exact htri.trans (by linarith)
    · have hstep : ‖C.eval φ - φ'‖ ≤ εZ := by
        dsimp only [C, stepFn, φ, φ']
        rw [ite_eq_right hmn]
        exact step_productGaussianPrep_le ht hw hW hm' gatesZ hgatesZ T rZ εZ
          (by simpa [hmn] using hZ)
      have h1 : min (m + 1) n = min m n := by omega
      have h2 : m + 1 - n = (m - n) + 1 := by omega
      have hcalc : ((min m n : ℕ) : ℝ) * εU + ((m - n : ℕ) : ℝ) * εZ + εZ =
          ((min (m + 1) n : ℕ) : ℝ) * εU + ((m + 1 - n : ℕ) : ℝ) * εZ := by
        rw [h1, h2]
        push_cast
        ring
      exact htri.trans (by linarith)

/-- **Shared-ancilla `L²` preparation error bound (`≤ n * εU + n * εZ`)**: running
`productGaussianPrepCodes n t gatesU gatesZ` on `|0⟩` of width `W ≥ (n + n) * t + (w - t)`
approximates `productGaussianInputState n t W T rZ` within `n * εU + n * εZ` via unitary
telescoping across the `n + n` sequential blocks sharing one ancilla register. -/
theorem norm_productGaussianPrep_sub_le {n t w W : ℕ} (ht : 1 ≤ t) (hw : t ≤ w)
    (hW : (n + n) * t + (w - t) ≤ W) {gatesU gatesZ : List DyadicGateCode}
    (hgatesU : ∀ g ∈ gatesU, g.WellFormed w) (hgatesZ : ∀ g ∈ gatesZ, g.WellFormed w)
    {T rZ εU εZ : ℝ}
    (hU : ‖(Circuit.ofDyadicCodes w gatesU).run (inputState w []) -
        truncatedGaussianState w (T ^ 2 / 2) t‖ ≤ εU)
    (hZ : ‖(Circuit.ofDyadicCodes w gatesZ).run (inputState w []) -
        truncatedGaussianState w (rZ ^ 2 / 2) t‖ ≤ εZ) :
    ‖(Circuit.ofDyadicCodes W (productGaussianPrepCodes n t gatesU gatesZ)).run (inputState W []) -
        productGaussianInputState n t W T rZ‖ ≤ (n : ℝ) * εU + (n : ℝ) * εZ := by
  have hW' : (n + n) * t ≤ W := le_trans (Nat.le_add_right _ _) hW
  have hfin := prefix_productGaussianPrep_le ht hw hW hgatesU hgatesZ hU hZ (n + n) le_rfl
  dsimp only at hfin
  rw [show min (n + n) n = n by omega, show n + n - n = n by omega] at hfin
  rwa [productGaussianPrepCodes, ite_eq_right (by omega : t ≠ 0),
    ← partialProductState_end ht hW' T rZ]

/-! ### 5. Uniform polynomial-time `2n`-fold discrete Gaussian preparation family -/

/-- Classical parameter record for `2n`-fold discrete Gaussian quantum state preparation:
unary lattice dimension `dim`, unary per-coordinate bit width `depth`, binary squared Gaussian
widths `sSqU = T² / 2` and `sSqZ = rZ² / 2`, unary tail cutoff `tail`, unary angle precision
`prec`, and unary quadrature budget `quadPoints`. -/
structure ProductGaussianPrepInstance where
  /-- Lattice dimension `n` (prepares `n + n` independent 1-D registers). -/
  dim : ℕ
  /-- Per-coordinate bit width `t` (binary-tree depth). -/
  depth : ℕ
  /-- Rational squared Gaussian width `T² / 2` for the `n` `u`-coordinates (binary). -/
  sSqU : ℚ
  /-- Rational squared Gaussian width `rZ² / 2` for the `n` `z`-coordinates (binary). -/
  sSqZ : ℚ
  /-- Unary tail-cutoff multiplier. -/
  tail : ℕ
  /-- Unary angle precision (`prec + 1` bits). -/
  prec : ℕ
  /-- Unary composite-midpoint quadrature budget. -/
  quadPoints : ℕ
  deriving @[expose] DecidableEq, Repr

/-- Framing encoding of `ProductGaussianPrepInstance`: unary `dim`, `depth`, `tail`, `prec`,
`quadPoints`; binary `sSqU`, `sSqZ`. -/
enc_structure encProductGaussianPrepInstance : ProductGaussianPrepInstance where
  dim : encUnary,
  depth : encUnary,
  sSqU : encRat,
  sSqZ : encRat,
  tail : encUnary,
  prec : encUnary,
  quadPoints : encUnary

/-- First-coordinate (`u`) 1-D `GaussianStatePrepInstance` projection. -/
@[expose] def ProductGaussianPrepInstance.instU (inst : ProductGaussianPrepInstance) :
    GaussianStatePrepInstance :=
  ⟨inst.sSqU, inst.tail, inst.prec, inst.quadPoints, inst.depth⟩

/-- Second-coordinate (`z`) 1-D `GaussianStatePrepInstance` projection. -/
@[expose] def ProductGaussianPrepInstance.instZ (inst : ProductGaussianPrepInstance) :
    GaussianStatePrepInstance :=
  ⟨inst.sSqZ, inst.tail, inst.prec, inst.quadPoints, inst.depth⟩

private theorem norm_run_pad {w₀ w t : ℕ} (ht : t ≤ w₀) (hw : w₀ ≤ w)
    {gs : List DyadicGateCode} (hgs : ∀ g ∈ gs, g.WellFormed w₀) (sSq : ℝ) :
    ‖(Circuit.ofDyadicCodes w gs).run (inputState w []) - truncatedGaussianState w sSq t‖ =
      ‖(Circuit.ofDyadicCodes w₀ gs).run (inputState w₀ []) -
        truncatedGaussianState w₀ sSq t‖ := by
  let e : Fin w₀ ↪ Fin w := blockEmb 0 (by simpa using hw)
  have hmap : Circuit.ofDyadicCodes w gs = (Circuit.ofDyadicCodes w₀ gs).mapWires e := by
    have hgs0 : gs.map (DyadicGateCode.shift 0) = gs := by
      clear hgs
      induction gs with
      | nil => rfl
      | cons g gs ih => simp [ih]
    conv_lhs => rw [← hgs0]
    rw [Circuit.ofDyadicCodes_map_shift (by simpa using hw) hgs]
  have hin : ket (inputState w []) = embedState e (fun _ => false) (ket (inputState w₀ [])) := by
    rw [embedState_ket]
    congr 1
    funext q
    by_cases hq : ∃ i, e i = q
    · obtain ⟨i, rfl⟩ := hq
      rw [glue_apply_emb]
      rfl
    · rw [glue_of_not _ _ _ (forall_not_of_not_exists hq)]
      rfl
  have hτ : truncatedGaussianState w sSq t =
      embedState e (fun _ => false) (truncatedGaussianState w₀ sSq t) := by
    rw [truncatedGaussianState, truncatedGaussianState, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_smul, embedState_ket]
    congr 2
    funext q
    by_cases hq : q.val < w₀
    · have hqe : e ⟨q.val, hq⟩ = q := Fin.ext rfl
      rw [← hqe, glue_apply_emb]
      rfl
    · have hqnot : ¬ ∃ i, e i = q := by
        rintro ⟨i, rfl⟩
        exact hq i.isLt
      rw [glue_of_not _ _ _ (forall_not_of_not_exists hqnot)]
      have hlen : (List.ofFn x).length ≤ q.val := by
        simp only [List.length_ofFn]
        omega
      simp [inputState, List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen]
  rw [Circuit.run, hmap, hin, hτ, Circuit.eval_mapWires_embedState, ← map_sub,
    LinearIsometry.norm_map]
  rfl

private theorem wellFormed_pad_shift {w₀ w : ℕ} (hw : w₀ ≤ w) {gs : List DyadicGateCode}
    (hgs : ∀ g ∈ gs, g.WellFormed w₀) : ∀ g ∈ gs, g.WellFormed w := fun g hg =>
  DyadicGateCode.shift_zero g ▸ (hgs g hg).shift (offset := 0) ((Nat.zero_add _).trans_le hw)

/-- Intermediate step toward `#1213` (`ROADMAP.md` line 45, Regev's quantum worst-case to
average-case LWE reduction, after `[Regev2009]`): uniform polynomial-time `2n`-fold discrete
Gaussian quantum state-preparation family over `DyadicGateCode`.

Matches the `(wPrep, prep)` interface of `Cslib.Crypto.exists_regevQuantumStepPrimalCodes_of_prep`
verbatim, preparing `productGaussianInputState inst.dim inst.depth (width inst) T rZ` within
`inst.dim * gaussianStatePrepError inst.instU + inst.dim * gaussianStatePrepError inst.instZ`
whenever `(inst.sSqU : ℝ) = T² / 2`, `(inst.sSqZ : ℝ) = rZ² / 2`, and both 1-D instances satisfy
`1 ≤ sSq`, `1 ≤ tail`, `1 ≤ quadPoints`. -/
theorem exists_productGaussianPrepFamily :
    ∃ (width : ProductGaussianPrepInstance → ℕ)
      (gates : ProductGaussianPrepInstance → List DyadicGateCode)
      (polyWidth polyGates : Polynomial ℕ),
      ComputableInPolyTime width encProductGaussianPrepInstance encUnary ∧
      ComputableInPolyTime gates encProductGaussianPrepInstance (encList encDyadicGateCode) ∧
      (∀ inst, (inst.dim + inst.dim) * inst.depth ≤ width inst) ∧
      (∀ inst, width inst ≤ polyWidth.eval (encProductGaussianPrepInstance inst).length) ∧
      (∀ inst, (gates inst).length ≤ polyGates.eval (encProductGaussianPrepInstance inst).length) ∧
      (∀ inst, ∀ g ∈ gates inst, g.WellFormed (width inst)) ∧
      (∀ inst (T rZ : ℝ),
        (inst.sSqU : ℝ) = T ^ 2 / 2 → (inst.sSqZ : ℝ) = rZ ^ 2 / 2 →
        1 ≤ inst.sSqU → 1 ≤ inst.sSqZ → 1 ≤ inst.tail → 1 ≤ inst.quadPoints →
        ‖(Circuit.ofDyadicCodes (width inst) (gates inst)).run (inputState (width inst) []) -
            productGaussianInputState inst.dim inst.depth (width inst) T rZ‖ ≤
          (inst.dim : ℝ) * gaussianStatePrepError inst.instU +
            (inst.dim : ℝ) * gaussianStatePrepError inst.instZ) := by
  obtain ⟨w₁, C₁, _, _, hw₁, hC₁, hdep₁, _, _, hwf₁, hacc₁⟩ := exists_gaussianStatePrepFamily
  let wShared : ProductGaussianPrepInstance → ℕ := fun inst =>
    max (w₁ inst.instU) (w₁ inst.instZ)
  let width : ProductGaussianPrepInstance → ℕ := fun inst =>
    (inst.dim + inst.dim) * inst.depth + (wShared inst - inst.depth)
  let gates : ProductGaussianPrepInstance → List DyadicGateCode := fun inst =>
    productGaussianPrepCodes inst.dim inst.depth (C₁ inst.instU) (C₁ inst.instZ)
  have hU_pt : ComputableInPolyTime ProductGaussianPrepInstance.instU
      encProductGaussianPrepInstance encGaussianStatePrepInstance := by
    polytime [ProductGaussianPrepInstance.instU]
  have hZ_pt : ComputableInPolyTime ProductGaussianPrepInstance.instZ
      encProductGaussianPrepInstance encGaussianStatePrepInstance := by
    polytime [ProductGaussianPrepInstance.instZ]
  have hwShared_pt : ComputableInPolyTime wShared encProductGaussianPrepInstance encUnary :=
    ComputableInPolyTime.unary_max' (hw₁.comp hU_pt) (hw₁.comp hZ_pt)
  have hwidth_pt : ComputableInPolyTime width encProductGaussianPrepInstance encUnary := by
    polytime [width]
  have hgates_pt : ComputableInPolyTime gates encProductGaussianPrepInstance
      (encList encDyadicGateCode) :=
    computableInPolyTime_productGaussianPrepCodes (by polytime) (by polytime)
      (hC₁.comp hU_pt) (hC₁.comp hZ_pt)
  obtain ⟨polyWidth, hpolyWidth⟩ := (ComputableInPolyTime.polyBounded hwidth_pt).exists_polynomial
  obtain ⟨polyGates, hpolyGates⟩ := (ComputableInPolyTime.polyBounded
    ((ComputableInPolyTime.length_list encDyadicGateCode).comp hgates_pt)).exists_polynomial
  have hdw (inst : ProductGaussianPrepInstance) : inst.depth ≤ wShared inst :=
    (le_trans (Nat.le_add_right _ _) (hdep₁ inst.instU)).trans (le_max_left _ _)
  have hwU_le (inst : ProductGaussianPrepInstance) : w₁ inst.instU ≤ wShared inst :=
    le_max_left _ _
  have hwZ_le (inst : ProductGaussianPrepInstance) : w₁ inst.instZ ≤ wShared inst :=
    le_max_right _ _
  refine ⟨width, gates, polyWidth, polyGates, hwidth_pt, hgates_pt,
    fun _ => Nat.le_add_right _ _, hpolyWidth, hpolyGates, fun inst => ?_,
    fun inst T rZ hT hrZ hsU hsZ htail hquad => ?_⟩
  · refine wellFormed_productGaussianPrepCodes (hdw inst) le_rfl
      (wellFormed_pad_shift (hwU_le inst) (hwf₁ inst.instU))
      (wellFormed_pad_shift (hwZ_le inst) (hwf₁ inst.instZ))
  · rcases Nat.eq_zero_or_pos inst.depth with hd0 | hdpos
    · have hnil : gates inst = [] := by simp [gates, productGaussianPrepCodes, hd0]
      rw [hnil, Circuit.ofDyadicCodes, List.filterMap_nil, Circuit.run, Circuit.eval_nil,
        hd0, productGaussianInputState_zero_depth, sub_self, norm_zero]
      exact add_nonneg
        (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _))
        (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _))
    · have hU_pad := (norm_run_pad (le_trans (Nat.le_add_right _ _) (hdep₁ inst.instU))
          (hwU_le inst) (hwf₁ inst.instU) (T ^ 2 / 2)).trans_le
          (hT ▸ hacc₁ inst.instU hsU htail hquad hdpos)
      have hZ_pad := (norm_run_pad (le_trans (Nat.le_add_right _ _) (hdep₁ inst.instZ))
          (hwZ_le inst) (hwf₁ inst.instZ) (rZ ^ 2 / 2)).trans_le
          (hrZ ▸ hacc₁ inst.instZ hsZ htail hquad hdpos)
      exact norm_productGaussianPrep_sub_le hdpos (hdw inst) le_rfl
        (wellFormed_pad_shift (hwU_le inst) (hwf₁ inst.instU))
        (wellFormed_pad_shift (hwZ_le inst) (hwf₁ inst.instZ))
        hU_pad hZ_pad

end Cslib.Quantum

end

/-! ### 6. Concrete witnesses and end-to-end Regev primal-step check -/

section Witnesses

open _root_.Matrix Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.SIS.MR07 Cslib.Probability
open Turing.MultiTapeTM ProbabilityTheory
open LinearMap.BilinForm (dualSubmodule)
open ZLattice
open scoped Matrix.Norms.L2Operator Real

private example :
    let x : BitString 2 := ![false, false]
    dyadicInt 2 x = -2 ∧
      dyadicBitEquivZMod 2 x = (2 : ZMod 4) ∧
      ((dyadicBitEquivZMod 2 x).valMinAbs : ℝ) ^ 2 = (dyadicInt 2 x : ℝ) ^ 2 ∧
      gaussianWeight 5 (toVecℤ fun _ : Fin 1 => (dyadicBitEquivZMod 2 x).valMinAbs) =
        Real.exp (-Real.pi * (dyadicInt 2 x : ℝ) ^ 2 / 5 ^ 2) := by
  refine ⟨by decide, by rw [dyadicBitEquivZMod_apply]; decide,
    valMinAbs_dyadicBitEquivZMod_sq (by decide) _, ?_⟩
  rw [gaussianWeight, ← norm_sq_toVecℤ]
  simp only [Fin.sum_univ_one, valMinAbs_dyadicBitEquivZMod_sq (by decide : 1 ≤ 2)]

private example :
    let wU : List DyadicGateCode := [.rotY 0 1 2]
    let wZ : List DyadicGateCode := [.rotY 0 1 2]
    productGaussianPrepCodes 0 3 wU wZ = [] ∧
      productGaussianPrepCodes 2 0 wU wZ = [] := by
  decide

private theorem mat1_norm_le_one :
    let B₀ : Matrix (Fin 1) (Fin 1) ℤ := !![1]
    ‖matR B₀‖ ≤ 1 ∧ ‖(matR B₀)⁻¹‖ ≤ 1 ∧ (1 : ℝ) ≤ minimum (intLattice B₀) := by
  intro B₀
  have h1 : matR B₀ = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    simp [B₀, matR]
  have hfrob : ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ ≤ 1 := by
    refine (Matrix.l2_opNorm_le_frobenius_norm _).trans ?_
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sqrt_le_left zero_le_one]
    norm_num [Fin.sum_univ_one]
  have hne : intLattice B₀ ≠ ⊥ := by
    refine (Submodule.ne_bot_iff _).mpr ⟨toVecℤ ![1], ?_, fun h0 => ?_⟩
    · refine (mem_intLattice_iff B₀ _).mpr ⟨![1], PiLp.ext fun i => ?_⟩
      fin_cases i
      simp [B₀]
    · have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) h0
      simp at this
  have hinv1 : ‖(matR B₀)⁻¹‖ ≤ 1 := by
    rw [h1, inv_one]
    exact hfrob
  refine ⟨h1 ▸ hfrob, hinv1, (le_minimum_iff hne).mpr fun v hv hv0 => ?_⟩
  obtain ⟨c, rfl⟩ := (mem_intLattice_iff B₀ v).mp hv
  have hBc : (B₀ *ᵥ c) 0 = c 0 := by simp [B₀, Matrix.mulVec, dotProduct]
  have hc0 : c 0 ≠ 0 := by
    intro h
    apply hv0
    refine PiLp.ext fun i => ?_
    fin_cases i
    simp [hBc, h]
  have h1c : (1 : ℝ) ≤ |(c 0 : ℝ)| := by exact_mod_cast Int.one_le_abs hc0
  have hle : |((B₀ *ᵥ c) 0 : ℝ)| ≤ ‖toVecℤ (B₀ *ᵥ c)‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (toVecℤ (B₀ *ᵥ c)) 0
  exact h1c.trans (by simpa [hBc] using hle)

private theorem round1_bdd_isSolution {M t : ℕ} (hM : 0 < M) {Ru d : ℝ} (hd : 2 * d < 1)
    (hnoWrap : 2 * (M : ℝ) * (‖matR !![(1 : ℤ)]‖ * Ru + d) < ((2 ^ t : ℕ) : ℝ))
    (u z : Fin 1 → ℤ) (hu : ‖toVecℤ u‖ ≤ Ru) (hz : ‖toVecℤ z‖ ≤ (M : ℝ) * d) :
    BDD.IsSolution (intLattice !![(1 : ℤ)]) d
      (qftGridTarget M (2 ^ t) (affineLatticeShift !![(1 : ℤ)] M (2 ^ t) u z))
      (toVecℤ fun i : Fin 1 =>
        ([1 * round ((qftGridTargetList M (2 ^ t)
          (affineLatticeShift !![(1 : ℤ)] M (2 ^ t) u z)).getD 0 0 / (1 : ℚ))]).getD i.val 0) := by
  have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  obtain ⟨hval, hsol⟩ := bdd_isSolution_affineLatticeShift !![(1 : ℤ)] hM hnoWrap hu hz
  set y := affineLatticeShift !![(1 : ℤ)] M (2 ^ t) u z
  have hz_le : |(z 0 : ℝ)| ≤ ‖toVecℤ z‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (toVecℤ z) 0
  have hz0 : |(z 0 : ℝ)| ≤ (M : ℝ) * d := hz_le.trans hz
  have hq : (((qftGridTargetList M (2 ^ t) y).getD 0 0 / (1 : ℚ) : ℚ) : ℝ) - (u 0 : ℝ) =
      (z 0 : ℝ) / (M : ℝ) := by
    have hy0 : (y 0).valMinAbs = (M : ℤ) * u 0 + z 0 := by
      simpa [Matrix.mulVec, dotProduct] using hval 0
    simp only [qftGridTargetList, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
      Nat.zero_lt_one, ↓reduceDIte, Option.getD_some, Fin.zero_eta, hy0, div_one]
    push_cast
    field_simp [hMR.ne']
    ring
  have hrnd : round ((qftGridTargetList M (2 ^ t) y).getD 0 0 / (1 : ℚ)) = u 0 := by
    rw [← Int.map_round (Rat.castHom ℝ) Rat.cast_strictMono, Rat.coe_castHom, round_eq_iff,
      Set.mem_Ico]
    have habs : |(z 0 : ℝ) / (M : ℝ)| < 1 / 2 := by
      rw [abs_div, abs_of_pos hMR, div_lt_iff₀ hMR]
      nlinarith
    obtain ⟨hlo, hhi⟩ := abs_lt.mp (hq ▸ habs)
    exact ⟨by linarith, by linarith⟩
  have hvec : (toVecℤ fun i : Fin 1 => ([1 * u 0]).getD i.val 0) = toVecℤ (!![(1 : ℤ)] *ᵥ u) := by
    refine PiLp.ext fun i => ?_
    fin_cases i
    simp [Matrix.mulVec, dotProduct]
  rwa [hrnd, hvec]

private theorem gaussPrepErr_depth21_lt (sSq : ℚ) :
    gaussianStatePrepError ⟨sSq, 4, 30, 10 ^ 10, 21⟩ < 1 / 20 := by
  have hexp : Real.exp (-3 * Real.pi * (4 : ℝ) ^ 2 / 4) ≤ 1 / 10 ^ 9 := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 4) 5
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
    norm_num at hsum
    have hge : (10 ^ 9 : ℝ) ≤ Real.exp 36 := by
      calc (10 ^ 9 : ℝ) ≤ (20 : ℝ) ^ 9 := by norm_num
        _ ≤ Real.exp 4 ^ 9 := pow_le_pow_left₀ (by norm_num) (by linarith) 9
        _ = Real.exp 36 := by
          rw [← Real.exp_natCast_mul]
          norm_num
    have hle : Real.exp (-3 * Real.pi * (4 : ℝ) ^ 2 / 4) ≤ Real.exp (-36) :=
      Real.exp_le_exp.mpr (by linarith [Real.pi_gt_three])
    rw [one_div]
    exact hle.trans (Real.exp_neg 36 ▸ inv_anti₀ (by positivity) hge)
  refine (gaussianStatePrepError_le _).trans_lt ?_
  have hsqrt_lt : Real.sqrt (
      4 / (2 : ℝ) ^ (2 * 30) + 136 * Real.exp (-3 * Real.pi * (4 : ℝ) ^ 2 / 4) +
      80 * ((4 : ℝ) + 2) / (2 : ℝ) ^ 30 + 320 * ((4 : ℝ) + 2) / (10 ^ 10 : ℝ)) < 1 / 1040 := by
    refine (Real.sqrt_lt' (by norm_num)).mpr ?_
    have hnum : (4 : ℝ) / (2 : ℝ) ^ (2 * 30) + 136 * (1 / 10 ^ 9) +
        80 * ((4 : ℝ) + 2) / (2 : ℝ) ^ 30 + 320 * ((4 : ℝ) + 2) / (10 ^ 10 : ℝ) <
        (1 / 1040 : ℝ) ^ 2 := by norm_num
    linarith
  cast_linarith

private theorem stepBound1D_lt_tenth_witness (B : Matrix (Fin 1) (Fin 1) ℤ)
    (hB : ‖matR B‖ ≤ 1) (hinv : ‖(matR B)⁻¹‖ ≤ 1) :
    2 * qftTruncationExpBound B 64 (2 ^ 21) 2000 (1 / 8) 4000 (1 / 4) +
      qftDualSamplingExpBound B 64 (2 ^ 21) 2000 (1 / 8) 16 (1 / 1000) < 1 / 10 := by
  have hmx : max (1 / 8 : ℝ) (2000 * 1) = 2000 * 1 := by norm_num
  obtain ⟨htr, hds'⟩ := qftExpBounds_le_of_margin B (M := 64) (Q := 2 ^ 21) (T := 2000)
    (s := 1 / 8) (Ru := 4000) (d := 1 / 4) (R := 16) (δ := 1 / 1000) (bMax := 1) (invMax := 1)
    le_rfl hB hinv (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by
      rw [hmx]
      norm_num)
  have hsq : √((4 * (2 : ℝ) ^ 1 + 4 * (4 : ℝ) ^ 1) * (1 / 2 : ℝ) ^ 18) < 1 / 80 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hlip : (1 / 8 : ℝ) ^ 2 * (2 * 16 * (1 * (1 / 1000 : ℝ)) + (1 * (1 / 1000 : ℝ)) ^ 2) ≤
      1 / 200 := by norm_num
  linarith only [htr, hds', hsq, hlip]

private theorem witness_prepAcc_one
    (wPrep₀ : ProductGaussianPrepInstance → ℕ)
    (prep₀ : ProductGaussianPrepInstance → List DyadicGateCode)
    (hprepSize₀ : ∀ inst, (inst.dim + inst.dim) * inst.depth ≤ wPrep₀ inst)
    (hprepAcc₀ : ∀ (inst : ProductGaussianPrepInstance) (T rZ : ℝ),
      (inst.sSqU : ℝ) = T ^ 2 / 2 → (inst.sSqZ : ℝ) = rZ ^ 2 / 2 →
      1 ≤ inst.sSqU → 1 ≤ inst.sSqZ → 1 ≤ inst.tail → 1 ≤ inst.quadPoints →
      ‖(Circuit.ofDyadicCodes (wPrep₀ inst) (prep₀ inst)).run (inputState (wPrep₀ inst) []) -
          productGaussianInputState inst.dim inst.depth (wPrep₀ inst) T rZ‖ ≤
        (inst.dim : ℝ) * gaussianStatePrepError inst.instU +
          (inst.dim : ℝ) * gaussianStatePrepError inst.instZ) :
    let p₀ : ProductGaussianPrepInstance := ⟨1, 21, 2000000, 32, 4, 30, 10 ^ 10⟩
    (1 + 1) * 21 ≤ wPrep₀ p₀ ∧
      ‖(Circuit.ofDyadicCodes (wPrep₀ p₀) (prep₀ p₀)).run (inputState (wPrep₀ p₀) []) -
          productGaussianInputState 1 21 (wPrep₀ p₀) 2000 8‖ ≤ 1 / 10 := by
  intro p₀
  have hacc := hprepAcc₀ p₀ 2000 8 (by norm_num [p₀]) (by norm_num [p₀])
    (by norm_num [p₀]) (by norm_num [p₀]) (by norm_num [p₀]) (by norm_num [p₀])
  have herr_prep : gaussianStatePrepError p₀.instU + gaussianStatePrepError p₀.instZ < 1 / 10 := by
    have hU_lt := gaussPrepErr_depth21_lt 2000000
    have hZ_lt := gaussPrepErr_depth21_lt 32
    dsimp only [p₀, ProductGaussianPrepInstance.instU, ProductGaussianPrepInstance.instZ]
    linarith
  have hsz : (1 + 1) * 21 ≤ wPrep₀ p₀ := hprepSize₀ p₀
  have hdim : p₀.dim = 1 := rfl
  have hdep : p₀.depth = 21 := rfl
  rw [hdim, hdep, Nat.cast_one, one_mul, one_mul] at hacc
  exact ⟨hsz, hacc.trans herr_prep.le⟩

/-- Non-vacuous end-to-end instantiation of
`Cslib.Crypto.exists_regevQuantumStepPrimalCodes_of_prep` using
`Cslib.Quantum.exists_productGaussianPrepFamily` on `B = !![-3]` (`det = -3`), achieving
`CloseTo` distance at most `1 / 5` from `|0⟩` to the primal discrete Gaussian. -/
private example :
    let B : Matrix (Fin 1) (Fin 1) ℤ := !![-3]
    let inst₀ : AffineShiftInstance := ⟨21, ((64 : ℕ) : ℤ), RowTable.ofMatrix B⟩
    ∃ (w : AffineShiftInstance → ℕ) (C : AffineShiftInstance → List DyadicGateCode),
      ComputableInPolyTime w encAffineShiftInstance encUnary ∧
      ComputableInPolyTime C encAffineShiftInstance (encList encDyadicGateCode) ∧
      (∀ inst, ∀ g ∈ C inst, g.WellFormed (w inst)) ∧
      CloseTo
        (measureOut ((Circuit.ofDyadicCodes (w inst₀) (C inst₀)).run (inputState (w inst₀) []))
          (Circuit.norm_run _ _)
          (fun y => qftPrimalDecode B 64 (2 ^ 21)
            (bitsEquivZModVec 21 1 (BitString.ofList (1 * 21) (List.ofFn y)))))
        (discreteGaussian (intLattice B) (12 * √2) (by positivity) 0)
        (ENNReal.ofReal (1 / 5)) := by
  intro B inst₀
  have hB : B.det ≠ 0 := by decide
  set B₀ := scaledDualBasis B
  have hadj : B₀ = !![(1 : ℤ)] :=
    (congrArg Matrix.transpose (Matrix.adjugate_fin_one B)).trans (by decide)
  let solve : AffineShiftInstance × List ℚ → List ℤ := fun p => [1 * round (p.2.getD 0 0 / 1)]
  have hsolve : ComputableInPolyTime solve (encBDDTargetQuery encAffineShiftInstance)
      (encList encIntBin) := by polytime [solve, encBDDTargetQuery]
  let pInst : AffineShiftInstance → ProductGaussianPrepInstance := fun a =>
    ⟨a.basis.numRows, a.bitWidth, 2000000, 32, 4, 30, 10 ^ 10⟩
  have hrows : ComputableInPolyTime (fun a : AffineShiftInstance => a.basis.numRows)
      encAffineShiftInstance encUnary :=
    Cslib.LinearAlgebra.IntTable.enc_numRows_polyTime (by polytime)
  have hpInst : ComputableInPolyTime pInst
      encAffineShiftInstance encProductGaussianPrepInstance := by
    polytime [pInst]
  obtain ⟨wPrep₀, prep₀, _, _, hwPrep₀, hprep₀, hprepSize₀, _, _, hprepWF₀, hprepAcc₀⟩ :=
    exists_productGaussianPrepFamily
  obtain ⟨w, C, hw, hC, _, hWF, hsem⟩ := exists_regevQuantumStepPrimalCodes_of_prep
    (enc := encAffineShiftInstance) (inst := id) (wPrep := fun a => wPrep₀ (pInst a))
    (prep := fun a => prep₀ (pInst a)) (by polytime) hsolve (hwPrep₀.comp hpInst)
    (hprep₀.comp hpInst) (fun a => hprepWF₀ (pInst a))
  obtain ⟨hnormB, hnormInv, hmin⟩ := mat1_norm_le_one
  rw [← hadj] at hnormB hnormInv hmin
  have hnw : 2 * ((64 : ℕ) : ℝ) * (‖matR B₀‖ * 4000 + 1 / 4) < ((2 ^ 21 : ℕ) : ℝ) := by
    cast_linarith
  have hM : (16 : ℝ) + ‖(matR B₀)⁻¹‖ * (1 / 1000) < ((64 : ℕ) : ℝ) / 2 := by cast_linarith
  have hd : 2 * (1 / 4 : ℝ) < minimum (intLattice B₀) := by cast_linarith
  have hsol (u z : Fin 1 → ℤ) (hu : ‖toVecℤ u‖ ≤ 4000)
      (hz : ‖toVecℤ z‖ ≤ ((64 : ℕ) : ℝ) * (1 / 4)) :
      BDD.IsSolution (intLattice B₀) (1 / 4)
        (qftGridTarget 64 (2 ^ 21) (affineLatticeShift B₀ 64 (2 ^ 21) u z))
        (toVecℤ fun i : Fin 1 => (solve (inst₀, qftGridTargetList 64 (2 ^ 21)
          (affineLatticeShift B₀ 64 (2 ^ 21) u z))).getD i.val 0) := by
    rw [hadj] at hnw ⊢
    exact round1_bdd_isSolution (by norm_num) (by norm_num) hnw u z hu hz
  have hlt := stepBound1D_lt_tenth_witness B₀ hnormB hnormInv
  have hs₀ : |(B.det : ℝ)| / (√2 * (12 * √2)) = 1 / 8 := by
    rw [show |(B.det : ℝ)| = 3 by norm_num [B],
      show √2 * (12 * √2) = 24 by nlinarith only [Real.sq_sqrt zero_le_two]]
    norm_num
  have hrZ : ((64 : ℕ) : ℝ) * (|(B.det : ℝ)| / (√2 * (12 * √2))) = 8 := by
    rw [hs₀]
    norm_num
  have hp₀ : pInst inst₀ = ⟨1, 21, 2000000, 32, 4, 30, 10 ^ 10⟩ := by
    simp [pInst, inst₀, RowTable.numRows_ofMatrix]
  obtain ⟨hsz, hacc'⟩ := witness_prepAcc_one wPrep₀ prep₀ hprepSize₀ hprepAcc₀
  rw [← hp₀] at hsz hacc'
  rw [← hrZ] at hacc'
  refine ⟨w, C, hw, hC, hWF, ?_⟩
  have hc := hsem inst₀ (n := 1) (t := 21) (M := 64) (B := B) rfl hB hsz (T := 2000)
    (s' := 12 * √2) (Ru := 4000) (d := 1 / 4) (R := 16) (δ := 1 / 1000) (ε_prep := 1 / 10)
    (by norm_num) (by positivity) (by norm_num) (by norm_num) hd hnw (by norm_num) (by norm_num)
    (by norm_num) hM hsol hacc' (w inst₀) le_rfl
  rw [hs₀] at hc
  exact hc.mono (ENNReal.ofReal_le_ofReal (by linarith))

end Witnesses
