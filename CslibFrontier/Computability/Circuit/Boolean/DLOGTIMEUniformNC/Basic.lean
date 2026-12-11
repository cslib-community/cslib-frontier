/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.UniformAC0
public import CslibFrontier.Computability.Circuit.Boolean.UniformDepth
public import CslibFrontier.Computability.Complexity.Classes.PP.AllenderTC0
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure

import CslibFrontier.Computability.Circuit.Boolean.UniformNC.MatrixSquaring
import CslibFrontier.Computability.Circuit.FanIn
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.Linear
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FindCode
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.QueryMachine.Runs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Space
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Ruzzo `U_E` `DLOGTIME`-uniform `NC`, `AC`, `AC[q]`, and `TC` hierarchies

This module generalizes `DLOGTIMEUniformAC0` (`UniformAC0.lean`) and `DLOGTIMEUniformTC0`
(`AllenderTC0.lean`) to arbitrary polylogarithmic depth exponents `i : ℕ` using the library's
canonical binary direct connection encoding `encTC0DCLQuery`, defines Ruzzo's extended-connection
(`U_E`) `DLOGTIME`-uniform `NCⁱ` hierarchy (`NCECLQuery`, `extendedConnectionLanguage`,
`DLOGTIMEUniformNC`) over the De Morgan basis [Ruzzo1981], [BarringtonImmermanStraubing1990],
[Vollmer1999, Definitions 4.28 & 4.30], establishes all basis embeddings
(`DLOGTIMEUniformNC i ⊆ DLOGTIMEUniformAC i ⊆ DLOGTIMEUniformTC i` and `DLOGTIMEUniformACMod q i`),
and proves that every `DLOGTIME`-uniform class embeds into the corresponding `L`-uniform class
(`DLOGTIMEUniformNC i ⊆ LogspaceUniformNC i`, `DLOGTIMEUniformAC i ⊆ LogspaceUniformAC i`,
`DLOGTIMEUniformACMod q i ⊆ LogspaceUniformACMod q i`,
`DLOGTIMEUniformTC i ⊆ LogspaceUniformTC i`).

The `L`-uniform depth reductions `LogspaceUniformTC i ⊆ LogspaceUniformNC (i + 1)` and
`LogspaceUniformACMod q i ⊆ LogspaceUniformNC (i + 1)` are proved in
`CslibFrontier.Computability.Circuit.Boolean.UniformTC` via
`CslibFrontier.Computability.Circuit.Boolean.DLOGTIMEUniformNC.Compiler` and
`CslibFrontier.Computability.Circuit.Boolean.DLOGTIMEUniformNC.LogSpaceCert`.

## Main definitions

* `Cslib.Circuits.Boolean.LogspaceUniformACMod`, `LogspaceUniformTC`: `L`-uniform `ACⁱ[q]` and
  `TCⁱ` built on `LogspaceUniformDepthClass`.
* `Cslib.Circuits.Boolean.DLOGTIMEUniformAC`, `DLOGTIMEUniformACAll`: `DLOGTIME`-uniform `ACⁱ`
  and `AC` (generalizing `DLOGTIMEUniformAC0`).
* `Cslib.Circuits.Boolean.DLOGTIMEUniformACMod`, `DLOGTIMEUniformACModAll`: `DLOGTIME`-uniform
  `ACⁱ[q]` and `AC[q]`.
* `Cslib.Circuits.Boolean.DLOGTIMEUniformTC`, `DLOGTIMEUniformTCAll`: `DLOGTIME`-uniform `TCⁱ`
  and `TC` (generalizing `DLOGTIMEUniformTC0`).
* `Cslib.Circuits.Boolean.childWire`, `Cslib.Circuits.Boolean.walkWire`: single-step and
  path-indexed ancestor navigation in a fan-in-2 De Morgan circuit.
* `Cslib.Circuits.Boolean.NCECLQuery`, `Cslib.Circuits.Boolean.encNCECLQuery`,
  `Cslib.Circuits.Boolean.extendedConnectionLanguage`: Ruzzo `U_E` binary extended-connection
  query structure and language.
* `Cslib.Circuits.Boolean.DLOGTIMEUniformNC`, `Cslib.Circuits.Boolean.DLOGTIMEUniformNCAll`:
  Ruzzo `U_E` `DLOGTIME`-uniform `NCⁱ` and `NC`.

## Main results

* `Cslib.Circuits.Boolean.DLOGTIMEUniformAC_zero`, `DLOGTIMEUniformTC_zero`: exact coincidence
  with `DLOGTIMEUniformAC0` and `DLOGTIMEUniformTC0`.
* `Cslib.Circuits.Boolean.DLOGTIMEUniformNC_subset_DLOGTIMEUniformAC`,
  `DLOGTIMEUniformAC_subset_DLOGTIMEUniformTC`,
  `DLOGTIMEUniformAC_subset_DLOGTIMEUniformACMod`: uniform basis embeddings.
* `Cslib.Circuits.Boolean.DLOGTIMEUniformNC_subset_LogspaceUniformNC`,
  `DLOGTIMEUniformAC_subset_LogspaceUniformAC`,
  `DLOGTIMEUniformACMod_subset_LogspaceUniformACMod`,
  `DLOGTIMEUniformTC_subset_LogspaceUniformTC`: `DLOGTIME`-uniformity implies `L`-uniformity.

## References

* [W. L. Ruzzo, *On Uniform Circuit Complexity*, JCSS 22(3):365–383][Ruzzo1981]
* [D. A. M. Barrington, N. Immerman, H. Straubing, *On Uniformity within NC¹*]
  [BarringtonImmermanStraubing1990]
* [H. Vollmer, *Introduction to Circuit Complexity*, Chapter 4][Vollmer1999]
-/

public section

namespace Cslib.Circuits.Boolean

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.ComputableInSpace
open ComputableInDegree (boolAnd boolOr comp_one const_one ite_one natAdd_one natEqConst
  natEq_one natLt_one)

/-! ### Part 0: Logspace-uniform `ACⁱ[q]` and `TCⁱ` -/

/-- **`L`-uniform `ACⁱ[q]`**: languages over `Bool` decided by a logspace-uniform family of
`O((⌊log₂ n⌋ + 1) ^ i)`-depth unbounded-fan-in circuits with `MOD_q` gates
(`Unbounded.encExtCircuit 1`; polynomial size follows from logspace uniformity).
(Note: moduli `q = 0` and `q = 1` are degenerate under `modGate q`; the intended modular-counting
regime is `q ≥ 2`.) -/
@[expose] def LogspaceUniformACMod (q i : ℕ) : Set (Language Bool) :=
  LogspaceUniformDepthClass (Unbounded.extInterpretation (modGate q)) Unbounded.encExtOp fun n =>
    (Nat.log 2 n + 1) ^ i

/-- **`L`-uniform `TCⁱ`**: languages over `Bool` decided by a logspace-uniform family of
`O((⌊log₂ n⌋ + 1) ^ i)`-depth unbounded-fan-in circuits with majority gates
(`Unbounded.encExtCircuit 1`; polynomial size follows from logspace uniformity)
[Vollmer1999, Chapter 4]. -/
@[expose] def LogspaceUniformTC (i : ℕ) : Set (Language Bool) :=
  LogspaceUniformDepthClass (Unbounded.extInterpretation majority) Unbounded.encExtOp fun n =>
    (Nat.log 2 n + 1) ^ i

/-- `LogspaceUniformACMod q` is monotone in the depth exponent. -/
theorem LogspaceUniformACMod_mono (q : ℕ) {i j : ℕ} (hij : i ≤ j) :
    LogspaceUniformACMod q i ⊆ LogspaceUniformACMod q j := by
  rintro L ⟨C, hgen, c, hC⟩
  exact ⟨C, hgen, c, fun n => ⟨(hC n).1,
    (hC n).2.trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_right (by omega) hij))⟩⟩

/-- `LogspaceUniformTC` is monotone in the depth exponent. -/
theorem LogspaceUniformTC_mono {i j : ℕ} (hij : i ≤ j) :
    LogspaceUniformTC i ⊆ LogspaceUniformTC j := by
  rintro L ⟨C, hgen, c, hC⟩
  exact ⟨C, hgen, c, fun n => ⟨(hC n).1,
    (hC n).2.trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_right (by omega) hij))⟩⟩

/-! ### Part 1: Parametric `DLOGTIME`-uniform `ACⁱ`, `ACⁱ[q]`, and `TCⁱ` -/

/-- **`DLOGTIME`-uniform `ACⁱ`** [BarringtonImmermanStraubing1990], [Vollmer1999, Definition 4.28]:
polynomial-size/fan-in, `O((⌊log₂ n⌋ + 1) ^ i)`-depth single-output `Unbounded.signature` circuit
families whose binary direct connection language lies in `Complexity.DTIME encTC0DCLQuery id`. -/
@[expose] def DLOGTIMEUniformAC (i : ℕ) : Set (Language Bool) :=
  {L | ∃ (C : ∀ n, Circuit Unbounded.signature n 1) (d : ℕ) (s : ℕ → ℕ),
    PolynomiallyBounded s ∧
    ac0DirectConnectionLanguage C ∈ Complexity.DTIME encTC0DCLQuery id ∧
    ∀ n, (C n).Computes Unbounded.interpretation (single (L.slice n)) ∧
      (C n).depth ≤ d * (Nat.log 2 n + 1) ^ i ∧ (C n).size ≤ s n ∧ (C n).FanInAtMost (s n)}

/-- **`DLOGTIME`-uniform `AC`**: the union `⋃ i, DLOGTIMEUniformAC i`. -/
@[expose] def DLOGTIMEUniformACAll : Set (Language Bool) :=
  ⋃ i : ℕ, DLOGTIMEUniformAC i

/-- **`DLOGTIME`-uniform `ACⁱ[q]`**: polynomial-size/fan-in, `O((⌊log₂ n⌋ + 1) ^ i)`-depth
single-output `Unbounded.extSignature` circuit families (interpreted with `modGate q`) whose binary
direct connection language lies in `Complexity.DTIME encTC0DCLQuery id`.
(Note: moduli `q = 0` and `q = 1` are degenerate under `modGate q`; the intended modular-counting
regime is `q ≥ 2`.) -/
@[expose] def DLOGTIMEUniformACMod (q i : ℕ) : Set (Language Bool) :=
  {L | ∃ (C : ∀ n, Circuit Unbounded.extSignature n 1) (d : ℕ) (s : ℕ → ℕ),
    PolynomiallyBounded s ∧
    directConnectionLanguage C ∈ Complexity.DTIME encTC0DCLQuery id ∧
    ∀ n, (C n).Computes (Unbounded.extInterpretation (modGate q)) (single (L.slice n)) ∧
      (C n).depth ≤ d * (Nat.log 2 n + 1) ^ i ∧ (C n).size ≤ s n ∧ (C n).FanInAtMost (s n)}

/-- **`DLOGTIME`-uniform `AC[q]`**: the union `⋃ i, DLOGTIMEUniformACMod q i`.
(Note: moduli `q = 0` and `q = 1` are degenerate under `modGate q`; the intended modular-counting
regime is `q ≥ 2`.) -/
@[expose] def DLOGTIMEUniformACModAll (q : ℕ) : Set (Language Bool) :=
  ⋃ i : ℕ, DLOGTIMEUniformACMod q i

/-- **`DLOGTIME`-uniform `TCⁱ`** [BarringtonImmermanStraubing1990], [Vollmer1999, Definition 4.28]:
polynomial-size/fan-in, `O((⌊log₂ n⌋ + 1) ^ i)`-depth single-output `Unbounded.extSignature`
circuit families (interpreted with `majority`) whose binary direct connection language lies in
`Complexity.DTIME encTC0DCLQuery id`. -/
@[expose] def DLOGTIMEUniformTC (i : ℕ) : Set (Language Bool) :=
  {L | ∃ (C : ∀ n, Circuit Unbounded.extSignature n 1) (d : ℕ) (s : ℕ → ℕ),
    PolynomiallyBounded s ∧
    directConnectionLanguage C ∈ Complexity.DTIME encTC0DCLQuery id ∧
    ∀ n, (C n).Computes (Unbounded.extInterpretation majority) (single (L.slice n)) ∧
      (C n).depth ≤ d * (Nat.log 2 n + 1) ^ i ∧ (C n).size ≤ s n ∧ (C n).FanInAtMost (s n)}

/-- **`DLOGTIME`-uniform `TC`**: the union `⋃ i, DLOGTIMEUniformTC i`. -/
@[expose] def DLOGTIMEUniformTCAll : Set (Language Bool) :=
  ⋃ i : ℕ, DLOGTIMEUniformTC i

/-- `DLOGTIMEUniformAC 0` coincides with `DLOGTIMEUniformAC0`. -/
theorem DLOGTIMEUniformAC_zero : DLOGTIMEUniformAC 0 = DLOGTIMEUniformAC0 := by
  ext L
  simp [DLOGTIMEUniformAC, DLOGTIMEUniformAC0]

/-- `DLOGTIMEUniformTC 0` coincides with `DLOGTIMEUniformTC0`. -/
theorem DLOGTIMEUniformTC_zero : DLOGTIMEUniformTC 0 = DLOGTIMEUniformTC0 := by
  ext L
  simp [DLOGTIMEUniformTC, DLOGTIMEUniformTC0]

/-- Membership characterization for `DLOGTIMEUniformACAll`. -/
theorem mem_DLOGTIMEUniformACAll {L : Language Bool} :
    L ∈ DLOGTIMEUniformACAll ↔ ∃ i, L ∈ DLOGTIMEUniformAC i :=
  Set.mem_iUnion

/-- Membership characterization for `DLOGTIMEUniformACModAll`. -/
theorem mem_DLOGTIMEUniformACModAll {q : ℕ} {L : Language Bool} :
    L ∈ DLOGTIMEUniformACModAll q ↔ ∃ i, L ∈ DLOGTIMEUniformACMod q i :=
  Set.mem_iUnion

/-- Membership characterization for `DLOGTIMEUniformTCAll`. -/
theorem mem_DLOGTIMEUniformTCAll {L : Language Bool} :
    L ∈ DLOGTIMEUniformTCAll ↔ ∃ i, L ∈ DLOGTIMEUniformTC i :=
  Set.mem_iUnion

/-- `DLOGTIMEUniformAC` is monotone in the depth exponent. -/
theorem DLOGTIMEUniformAC_mono {i j : ℕ} (hij : i ≤ j) :
    DLOGTIMEUniformAC i ⊆ DLOGTIMEUniformAC j := by
  rintro L ⟨C, d, s, hs, hDCL, hC⟩
  exact ⟨C, d, s, hs, hDCL, fun n => ⟨(hC n).1,
    (hC n).2.1.trans (Nat.mul_le_mul_left d (Nat.pow_le_pow_right (by omega) hij)),
    (hC n).2.2.1, (hC n).2.2.2⟩⟩

/-- `DLOGTIMEUniformACMod q` is monotone in the depth exponent. -/
theorem DLOGTIMEUniformACMod_mono (q : ℕ) {i j : ℕ} (hij : i ≤ j) :
    DLOGTIMEUniformACMod q i ⊆ DLOGTIMEUniformACMod q j := by
  rintro L ⟨C, d, s, hs, hDCL, hC⟩
  exact ⟨C, d, s, hs, hDCL, fun n => ⟨(hC n).1,
    (hC n).2.1.trans (Nat.mul_le_mul_left d (Nat.pow_le_pow_right (by omega) hij)),
    (hC n).2.2.1, (hC n).2.2.2⟩⟩

/-- `DLOGTIMEUniformTC` is monotone in the depth exponent. -/
theorem DLOGTIMEUniformTC_mono {i j : ℕ} (hij : i ≤ j) :
    DLOGTIMEUniformTC i ⊆ DLOGTIMEUniformTC j := by
  rintro L ⟨C, d, s, hs, hDCL, hC⟩
  exact ⟨C, d, s, hs, hDCL, fun n => ⟨(hC n).1,
    (hC n).2.1.trans (Nat.mul_le_mul_left d (Nat.pow_le_pow_right (by omega) hij)),
    (hC n).2.2.1, (hC n).2.2.2⟩⟩

/-- **`DLOGTIME`-uniform `ACⁱ ⊆ ACⁱ`**. -/
theorem DLOGTIMEUniformAC_subset_AC (i : ℕ) : DLOGTIMEUniformAC i ⊆ AC i := by
  rintro L ⟨C, d, s, hs, -, hC⟩
  exact ⟨d, s, hs, fun n => ⟨C n, (hC n).1, (hC n).2.1, (hC n).2.2.1⟩⟩

/-- **`DLOGTIME`-uniform `ACⁱ[q] ⊆ ACⁱ[q]`**. -/
theorem DLOGTIMEUniformACMod_subset_ACMod (q i : ℕ) : DLOGTIMEUniformACMod q i ⊆ ACMod q i := by
  rintro L ⟨C, d, s, hs, -, hC⟩
  exact ⟨d, s, hs, fun n => ⟨C n, (hC n).1, (hC n).2.1, (hC n).2.2.1⟩⟩

/-- **`DLOGTIME`-uniform `TCⁱ ⊆ TCⁱ`**. -/
theorem DLOGTIMEUniformTC_subset_TC (i : ℕ) : DLOGTIMEUniformTC i ⊆ TC i := by
  rintro L ⟨C, d, s, hs, -, hC⟩
  exact ⟨d, s, hs, fun n => ⟨C n, (hC n).1, (hC n).2.1, (hC n).2.2.1⟩⟩

private theorem exists_wires_mapOp_deMorgan {n g : ℕ} (p : Program signature n g)
    (k : Fin g) (j v : ℕ) :
    (∃ hj : j < ((p.mapOp Unbounded.deMorganToUnbounded).lines k).op.arity,
      (((p.mapOp Unbounded.deMorganToUnbounded).lines k).wires ⟨j, hj⟩).toNat = v) ↔
    (∃ hj : j < signature.Arity (p.lines k).op, ((p.lines k).wires ⟨j, hj⟩).toNat = v) := by
  have h := Program.lines_mapOp (φ := Unbounded.deMorganToUnbounded) p k
  revert h
  generalize (p.mapOp Unbounded.deMorganToUnbounded).lines k = L
  rintro rfl
  rcases p.lines k with ⟨op, wires⟩
  cases op with
  | const b => cases b <;> rfl
  | not | and | or => rfl

/-- **`DLOGTIME`-uniform `ACⁱ ⊆ TCⁱ`**. -/
theorem DLOGTIMEUniformAC_subset_DLOGTIMEUniformTC (i : ℕ) :
    DLOGTIMEUniformAC i ⊆ DLOGTIMEUniformTC i := by
  rintro L ⟨C, d, s, hs, hDCL, hC⟩
  refine ⟨fun n => (C n).mapOp Unbounded.toExt, d, s, hs, ?_, fun n => ?_⟩
  · rwa [directConnectionLanguage_mapOp_toExt]
  · refine ⟨(hC n).1.mapOp, ?_, ?_, ?_⟩
    · simpa only [Circuit.depth_mapOp] using (hC n).2.1
    · simpa only [Circuit.size_mapOp] using (hC n).2.2.1
    · simpa only [Circuit.fanInAtMost_mapOp] using (hC n).2.2.2

/-- **`DLOGTIME`-uniform `ACⁱ ⊆ ACⁱ[q]`**. -/
theorem DLOGTIMEUniformAC_subset_DLOGTIMEUniformACMod (q i : ℕ) :
    DLOGTIMEUniformAC i ⊆ DLOGTIMEUniformACMod q i := by
  rintro L ⟨C, d, s, hs, hDCL, hC⟩
  refine ⟨fun n => (C n).mapOp Unbounded.toExt, d, s, hs, ?_, fun n => ?_⟩
  · rwa [directConnectionLanguage_mapOp_toExt]
  · refine ⟨(hC n).1.mapOp, ?_, ?_, ?_⟩
    · simpa only [Circuit.depth_mapOp] using (hC n).2.1
    · simpa only [Circuit.size_mapOp] using (hC n).2.2.1
    · simpa only [Circuit.fanInAtMost_mapOp] using (hC n).2.2.2

/-- **Parity lies in `DLOGTIME`-uniform `AC⁰[2]`**: a single `MOD_2` gate of fan-in `n`, reusing
`directConnectionLanguage_oneGate_mem_DTIME` directly. -/
theorem parity_mem_DLOGTIMEUniformACMod_two_zero :
    Language.ofSlices parity ∈ DLOGTIMEUniformACMod 2 0 := by
  let C' : ∀ n, Circuit Unbounded.extSignature n 1 :=
    fun n => Circuit.oneGate (σ := Unbounded.extSignature) (.gate n) id
  refine ⟨C', 1, fun n => n + 1, by fun_prop, directConnectionLanguage_oneGate_mem_DTIME,
    fun n => ?_⟩
  refine ⟨fun x => funext fun _ => ?_, by simpa only [pow_zero, mul_one] using
    (Circuit.depth_oneGate (σ := Unbounded.extSignature) (.gate n) id).le, by simp [C'], ?_⟩
  · rw [Language.slice_ofSlices]
    exact congrFun (modGate_two_eq_parity n) x
  · simp only [C', Circuit.oneGate, Circuit.FanInAtMost, Program.FanInAtMost,
      Unbounded.ExtOp.arity]
    exact ⟨trivial, Nat.le_succ n⟩

/-! ### Part 2: Ruzzo `U_E` `DLOGTIME`-uniform `NCⁱ` -/

/-- One-step child navigation in a fan-in-2 De Morgan circuit: from gate wire `w = n + g`
(`g < C.size`), `dir = false` selects child `0` (for `.not`, `.and`, `.or`) and `dir = true`
selects child `1` (for `.and`, `.or`). Input wires, constants, and out-of-range wires yield `none`.
-/
@[expose] def childWire {n : ℕ} (C : Circuit signature n 1) (w : ℕ) (dir : Bool) : Option ℕ :=
  if h : n ≤ w ∧ w - n < C.size then
    let line := C.program.lines ⟨w - n, h.2⟩
    if hj : dir.toNat < signature.Arity line.op then
      some (line.wires ⟨dir.toNat, hj⟩).toNat
    else none
  else none

/-- Every wire returned by `childWire C w dir` is strictly smaller than `w` (topological order)
and strictly smaller than `n + C.size`. -/
theorem childWire_lt {n : ℕ} (C : Circuit signature n 1) {w u : ℕ} {dir : Bool}
    (h : childWire C w dir = some u) : u < w ∧ u < n + C.size := by
  unfold childWire at h
  split at h
  · rename_i hw
    dsimp only at h
    by_cases hj : dir.toNat < signature.Arity ((C.program.lines ⟨w - n, hw.2⟩).op)
    · simp only [hj, ↓reduceDIte, Option.some.injEq] at h
      subst h
      have hlt := ((C.program.lines ⟨w - n, hw.2⟩).wires ⟨dir.toNat, hj⟩).toNat_lt
      have htopo : ((C.program.lines ⟨w - n, hw.2⟩).wires ⟨dir.toNat, hj⟩).toNat < w := by
        cases hwire : (C.program.lines ⟨w - n, hw.2⟩).wires ⟨dir.toNat, hj⟩ with
        | input i =>
          have hi := i.isLt
          simp only [Wire.toNat_input]
          omega
        | gate g =>
          have hlt_g : g.val < w - n :=
            Program.lt_of_lines_wires_eq_gate C.program ⟨w - n, hw.2⟩ ⟨dir.toNat, hj⟩ g hwire
          simp only [Wire.toNat_gate]
          omega
      exact ⟨htopo, hlt⟩
    · simp only [hj, ↓reduceDIte, reduceCtorEq] at h
  · cases h

private theorem childWire_add_left {n : ℕ} (C : Circuit signature n 1) {g : ℕ} (hg : g < C.size)
    (dir : Bool) (hj : dir.toNat < signature.Arity ((C.program.lines ⟨g, hg⟩).op)) :
    childWire C (n + g) dir = some (((C.program.lines ⟨g, hg⟩).wires ⟨dir.toNat, hj⟩).toNat) := by
  have haux : ∀ m (hm : m = g) (hm' : m < C.size),
      (if hj' : dir.toNat < signature.Arity ((C.program.lines ⟨m, hm'⟩).op) then
        some (((C.program.lines ⟨m, hm'⟩).wires ⟨dir.toNat, hj'⟩).toNat) else none) =
      some (((C.program.lines ⟨g, hg⟩).wires ⟨dir.toNat, hj⟩).toNat) := by
    rintro _ rfl _
    simp only [hj, ↓reduceDIte]
  unfold childWire
  split
  · rename_i hpair
    exact haux (n + g - n) (Nat.add_sub_cancel_left n g) hpair.2
  · rename_i hnot
    exfalso
    exact hnot ⟨Nat.le_add_right n g, by omega⟩

private theorem childWire_add_left_none {n : ℕ} (C : Circuit signature n 1) {g : ℕ}
    (dir : Bool)
    (h : ∀ hg : g < C.size, ¬ dir.toNat < signature.Arity ((C.program.lines ⟨g, hg⟩).op)) :
    childWire C (n + g) dir = none := by
  have haux : ∀ m (hm : m = g) (hm' : m < C.size),
      (if hj' : dir.toNat < signature.Arity ((C.program.lines ⟨m, hm'⟩).op) then
        some (((C.program.lines ⟨m, hm'⟩).wires ⟨dir.toNat, hj'⟩).toNat) else none) = none := by
    rintro _ rfl hm'
    simp only [h hm', ↓reduceDIte]
  unfold childWire
  split
  · rename_i hpair
    exact haux (n + g - n) (Nat.add_sub_cancel_left n g) hpair.2
  · rfl

/-- Path-indexed ancestor navigation in a fan-in-2 De Morgan circuit: follows `path` from wire `w`
(`false` = child `0`, `true` = child `1`), returning `some w` on `[]` whenever `w < n + C.size`. -/
@[expose] def walkWire {n : ℕ} (C : Circuit signature n 1) : ℕ → List Bool → Option ℕ
  | w, [] => if w < n + C.size then some w else none
  | w, dir :: rest => (childWire C w dir).bind fun w' => walkWire C w' rest

/-- Walking an empty path from wire `w` returns `some w` iff `w < n + C.size`. -/
@[simp] theorem walkWire_nil {n : ℕ} (C : Circuit signature n 1) (w : ℕ) :
    walkWire C w [] = if w < n + C.size then some w else none := rfl

/-- Walking a nonempty path `dir :: rest` steps once with `childWire` and continues along `rest`. -/
@[simp] theorem walkWire_cons {n : ℕ} (C : Circuit signature n 1) (w : ℕ) (dir : Bool)
    (rest : List Bool) :
    walkWire C w (dir :: rest) = (childWire C w dir).bind fun w' => walkWire C w' rest := rfl

/-- Every wire returned by `walkWire C w p` is strictly smaller than `n + C.size`. -/
theorem walkWire_lt {n : ℕ} (C : Circuit signature n 1) {w y : ℕ} {p : List Bool}
    (h : walkWire C w p = some y) : y < n + C.size := by
  induction p generalizing w with
  | nil =>
    simp only [walkWire_nil] at h
    split_ifs at h with hw
    · injection h with hy
      exact hy ▸ hw
  | cons dir rest ih =>
    simp only [walkWire_cons] at h
    cases hc : childWire C w dir with
    | none => simp [hc] at h
    | some w' =>
      rw [hc, Option.bind_some] at h
      exact ih h

/-- Walking a concatenated path `p₁ ++ p₂` is equivalent to walking `p₁` then `p₂`. -/
theorem walkWire_append {n : ℕ} (C : Circuit signature n 1) (w : ℕ) (p₁ p₂ : List Bool) :
    walkWire C w (p₁ ++ p₂) = (walkWire C w p₁).bind fun u => walkWire C u p₂ := by
  induction p₁ generalizing w with
  | nil =>
    simp only [List.nil_append, walkWire_nil]
    by_cases hw : w < n + C.size
    · simp only [hw, ↓reduceIte, Option.bind_some]
    · simp only [hw, ↓reduceIte, Option.bind_none]
      cases p₂ with
      | nil => simp only [walkWire_nil, hw, ↓reduceIte]
      | cons dir rest =>
        have hnone : childWire C w dir = none := by
          unfold childWire
          have hnot : ¬ (n ≤ w ∧ w - n < C.size) := by omega
          simp only [hnot, ↓reduceDIte]
        simp only [walkWire_cons, hnone, Option.bind_none]
  | cons dir rest ih =>
    simp only [List.cons_append, walkWire_cons]
    cases hc : childWire C w dir with
    | none => simp only [Option.bind_none]
    | some w' => simp only [Option.bind_some, ih w']

private theorem walkWire_singleton_add_left {n : ℕ} (C : Circuit signature n 1) (g : ℕ)
    (dir : Bool) (v : ℕ) :
    walkWire C (n + g) [dir] = some v ↔
      ∃ (hg : g < C.size) (hj : dir.toNat < signature.Arity (C.program.lines ⟨g, hg⟩).op),
        ((C.program.lines ⟨g, hg⟩).wires ⟨dir.toNat, hj⟩).toNat = v := by
  by_cases hg : g < C.size
  · by_cases hj : dir.toNat < signature.Arity (C.program.lines ⟨g, hg⟩).op
    · rw [walkWire_cons, childWire_add_left C hg dir hj, Option.bind_some, walkWire_nil]
      simp only [Wire.toNat_lt, ↓reduceIte, Option.some.injEq]
      exact ⟨fun hw => ⟨hg, hj, hw⟩, fun ⟨_, _, hw⟩ => hw⟩
    · rw [walkWire_cons, childWire_add_left_none C dir fun _ => hj, Option.bind_none]
      exact ⟨(fun h => by cases h), fun ⟨_, hj', _⟩ => absurd hj' hj⟩
  · rw [walkWire_cons, childWire_add_left_none C dir fun hg' => absurd hg' hg, Option.bind_none]
    exact ⟨(fun h => by cases h), fun ⟨hg', _, _⟩ => absurd hg' hg⟩

/-- A query to the Ruzzo `U_E` extended connection language (`ECL`) of a single-output fan-in-2
De Morgan circuit family [Ruzzo1981], [Vollmer1999, Definition 4.30]. All numeric fields are
encoded in **binary** (`encNat`), and `path` is a binary ancestor path of length `O(log n)`:

* `tag = 0` (output wire): `gate = ((C inputLen).outputs 0).toNat`, `path = []`, `target = 0`.
* `tag = 1` (gate op): `gate < (C inputLen).size`, `path = []`, `target = Op.toNat op(gate)`.
* `tag = 2` (extended ancestor): `path.length ≤ pathBound inputLen` and
  `walkWire (C inputLen) gate path = some target`.
* `tag ≥ 3`: rejected. -/
structure NCECLQuery where
  /-- Query selector (`0` = output wire, `1` = gate op code, `2` = extended ancestor), in binary. -/
  tag : ℕ
  /-- Circuit input length `n`, in binary (`encNat`). -/
  inputLen : ℕ
  /-- Wire index (for `tag ∈ {0, 2}`) or gate index `g` (for `tag = 1`), in binary (`encNat`). -/
  gate : ℕ
  /-- Bounded ancestor path (`false` = child `0`, `true` = child `1`), in raw bits (`encBits`). -/
  path : List Bool
  /-- Target output/op/ancestor value `y`, in binary (`encNat`). -/
  target : ℕ
  deriving DecidableEq, Repr

/-- Binary encoding of `NCECLQuery`: every numeric field in binary (`encNat`) and `path` in raw
bits (`encBits`), framed by `enc_structure`. -/
enc_structure encNCECLQuery : NCECLQuery where
  tag : encNat,
  inputLen : encNat,
  gate : encNat,
  path : encBits,
  target : encNat

/-- **Ruzzo `U_E` extended connection language (`ECL`)** of a single-output De Morgan circuit family
with path-length horizon `pathBound : ℕ → ℕ` [Ruzzo1981], [Vollmer1999, Definition 4.30]. -/
@[expose] def extendedConnectionLanguage (C : ∀ n, Circuit signature n 1) (pathBound : ℕ → ℕ) :
    Set NCECLQuery :=
  {q | match q.tag with
    | 0 => q.gate = ((C q.inputLen).outputs 0).toNat ∧ q.path = [] ∧ q.target = 0
    | 1 => ∃ hg : q.gate < (C q.inputLen).size,
        q.path = [] ∧
        (((C q.inputLen).program.lines ⟨q.gate, hg⟩).op).toNat = q.target
    | 2 => q.path.length ≤ pathBound q.inputLen ∧
        walkWire (C q.inputLen) q.gate q.path = some q.target
    | _ => False}

/-- **Ruzzo `U_E` `DLOGTIME`-uniform `NCⁱ`** [Ruzzo1981], [Vollmer1999, Definition 4.30]: languages
over `Bool` decided by a family of single-output fan-in-2 De Morgan circuits of polynomial size
`s n`, depth `O((⌊log₂ n⌋ + 1) ^ i)`, and extended connection language up to path horizon
`c_path * (⌊log₂ n⌋ + 1) ≥ Nat.size (s n) + 1` decidable in deterministic linear time
`DTIME encNCECLQuery id`. -/
@[expose] def DLOGTIMEUniformNC (i : ℕ) : Set (Language Bool) :=
  {L | ∃ (C : ∀ n, Circuit signature n 1) (d c_path : ℕ) (s : ℕ → ℕ),
    PolynomiallyBounded s ∧
    (∀ n, Nat.size (s n) + 1 ≤ c_path * (Nat.log 2 n + 1)) ∧
    extendedConnectionLanguage C (fun n => c_path * (Nat.log 2 n + 1)) ∈
      Complexity.DTIME encNCECLQuery id ∧
    ∀ n, (C n).Computes interpretation (single (L.slice n)) ∧
      (C n).depth ≤ d * (Nat.log 2 n + 1) ^ i ∧ (C n).size ≤ s n}

/-- **Ruzzo `U_E` `DLOGTIME`-uniform `NC`**: the union `⋃ i, DLOGTIMEUniformNC i`. -/
@[expose] def DLOGTIMEUniformNCAll : Set (Language Bool) :=
  ⋃ i : ℕ, DLOGTIMEUniformNC i

/-- Membership characterization for `DLOGTIMEUniformNCAll`. -/
theorem mem_DLOGTIMEUniformNCAll {L : Language Bool} :
    L ∈ DLOGTIMEUniformNCAll ↔ ∃ i, L ∈ DLOGTIMEUniformNC i :=
  Set.mem_iUnion

/-- `DLOGTIMEUniformNC` is monotone in the depth exponent. -/
theorem DLOGTIMEUniformNC_mono {i j : ℕ} (hij : i ≤ j) :
    DLOGTIMEUniformNC i ⊆ DLOGTIMEUniformNC j := by
  rintro L ⟨C, d, cp, s, hs, hcp, hECL, hC⟩
  exact ⟨C, d, cp, s, hs, hcp, hECL, fun n => ⟨(hC n).1,
    (hC n).2.1.trans (Nat.mul_le_mul_left d (Nat.pow_le_pow_right (by omega) hij)), (hC n).2.2⟩⟩

/-- **`DLOGTIME`-uniform `NCⁱ ⊆ NCⁱ`**. -/
theorem DLOGTIMEUniformNC_subset_NC (i : ℕ) : DLOGTIMEUniformNC i ⊆ NC i := by
  rintro L ⟨C, d, cp, s, hs, -, -, hC⟩
  exact ⟨d, s, hs, fun n => ⟨C n, (hC n).1, (hC n).2.1, (hC n).2.2⟩⟩

/-- **First-bit language lies in `DLOGTIME`-uniform `NC⁰`**: concrete input-reading non-vacuity
witness for `DLOGTIMEUniformNC 0`. At length `0` the single gate is `.const false`; at length
`m + 1` the single gate is `.and` on `(input 0, input 0)`, so the circuit reads input bit `0`
(`[] ∉ L`, `[false] ∉ L`, `[true] ∈ L`) and its Ruzzo `U_E` extended connection language is
decidable in strict linear time `DTIME encNCECLQuery id`. -/
theorem headD_mem_DLOGTIMEUniformNC_zero :
    ({w : List Bool | w.headD false = true} : Language Bool) ∈ DLOGTIMEUniformNC 0 := by
  let C : ∀ n, Circuit signature n 1 := fun n =>
    match n with
    | 0 => Circuit.oneGate (σ := signature) (.const false) Fin.elim0
    | m + 1 => Circuit.oneGate (σ := signature) .and (fun _ => ⟨0, Nat.zero_lt_succ m⟩)
  have hC_size (n : ℕ) : (C n).size = 1 := by cases n <;> rfl
  have hC_out (n : ℕ) : ((C n).outputs 0).toNat = n := by
    cases n <;> simp [C, Circuit.oneGate, Wire.toNat_gate]
  have hC_op (n g : ℕ) (hg : g < (C n).size) :
      (((C n).program.lines ⟨g, hg⟩).op).toNat = if n = 0 then 0 else 3 := by
    have hg0 : g = 0 := Nat.lt_one_iff.mp (hC_size n ▸ hg)
    subst hg0
    cases n <;> rfl
  have hC_child (n g : ℕ) (dir : Bool) :
      childWire (C n) g dir = if 0 < n ∧ g = n then some 0 else none := by
    cases n with
    | zero =>
      simp only [Nat.lt_irrefl, false_and, ↓reduceIte, childWire, hC_size, Nat.zero_le,
        Nat.sub_zero, true_and]
      split_ifs with h1 h2
      · obtain rfl : g = 0 := by omega
        exact absurd h2 (by cases dir <;> exact Nat.not_lt_zero _)
      · rfl
      · rfl
    | succ m =>
      by_cases hgm : g = m + 1
      · subst hgm
        have hcw := childWire_add_left (C (m + 1)) (g := 0) Nat.zero_lt_one dir (by
          cases dir with
          | false => exact Nat.zero_lt_two
          | true => exact Nat.one_lt_two)
        simpa only [Nat.add_zero, Nat.zero_lt_succ, and_self, ↓reduceIte] using
          (hcw.trans rfl : childWire (C (m + 1)) (m + 1 + 0) dir = some 0)
      · rw [ite_eq_right (by omega), childWire,
          dite_eq_right (by simp only [hC_size]; omega)]
  have hC_walk_one (n g y : ℕ) (dir : Bool) :
      walkWire (C n) g [dir] = some y ↔ 0 < n ∧ g = n ∧ y = 0 := by
    rw [walkWire_cons, hC_child]
    split_ifs with h
    · simp only [Option.bind_some, walkWire_nil, hC_size, show 0 < n + 1 by omega, ↓reduceIte,
        Option.some.injEq]
      exact ⟨fun hy => ⟨h.1, h.2, hy.symm⟩, fun ⟨_, _, hy⟩ => hy.symm⟩
    · simp only [Option.bind_none, reduceCtorEq, false_iff]
      exact fun ⟨h1, h2, _⟩ => h ⟨h1, h2⟩
  let dec : NCECLQuery → Bool := fun q =>
    (decide (q.tag = 0) && decide (q.gate = q.inputLen) &&
      decide (q.path.length = 0) && decide (q.target = 0)) ||
    (decide (q.tag = 1) && decide (q.gate = 0) && decide (q.path.length = 0) &&
      ((decide (q.inputLen = 0) && decide (q.target = 0)) ||
       (decide (0 < q.inputLen) && decide (q.target = 3)))) ||
    (decide (q.tag = 2) &&
      ((decide (q.path.length = 0) && decide (q.gate < q.inputLen + 1) &&
          decide (q.target = q.gate)) ||
       (decide (q.path.length = 1) && decide (0 < q.inputLen) &&
          decide (q.gate = q.inputLen) && decide (q.target = 0))))
  have hECL : extendedConnectionLanguage C (fun n => 2 * (Nat.log 2 n + 1)) ∈
      Complexity.DTIME encNCECLQuery id := by
    have hlenP : ComputableInDegree (fun q : NCECLQuery => q.path.length)
        encNCECLQuery encNat 1 1 :=
      comp_one (ComputableInO.lengthNat.computableInDegree DegreeBounded.self DegreeBounded.self
        le_rfl) encNCECLQuery_path_deg
    have hdec : ComputableInDegree dec encNCECLQuery encBool 1 1 :=
      boolOr (boolOr
        (boolAnd (boolAnd (boolAnd (natEqConst encNCECLQuery_tag_deg 0)
          (natEq_one encNCECLQuery_gate_deg encNCECLQuery_inputLen_deg))
          (natEqConst hlenP 0)) (natEqConst encNCECLQuery_target_deg 0))
        (boolAnd (boolAnd (boolAnd (natEqConst encNCECLQuery_tag_deg 1)
          (natEqConst encNCECLQuery_gate_deg 0)) (natEqConst hlenP 0))
          (boolOr (boolAnd (natEqConst encNCECLQuery_inputLen_deg 0)
              (natEqConst encNCECLQuery_target_deg 0))
            (boolAnd (natLt_one (const_one 0) encNCECLQuery_inputLen_deg)
              (natEqConst encNCECLQuery_target_deg 3)))))
        (boolAnd (natEqConst encNCECLQuery_tag_deg 2)
          (boolOr
            (boolAnd (boolAnd (natEqConst hlenP 0)
              (natLt_one encNCECLQuery_gate_deg
                (natAdd_one encNCECLQuery_inputLen_deg (const_one 1))))
              (natEq_one encNCECLQuery_target_deg encNCECLQuery_gate_deg))
            (boolAnd (boolAnd (boolAnd (natEqConst hlenP 1)
              (natLt_one (const_one 0) encNCECLQuery_inputLen_deg))
              (natEq_one encNCECLQuery_gate_deg encNCECLQuery_inputLen_deg))
              (natEqConst encNCECLQuery_target_deg 0))))
    have hset : extendedConnectionLanguage C (fun n => 2 * (Nat.log 2 n + 1)) =
        {q | dec q = true} := by
      ext ⟨tag, n, g, path, y⟩
      simp only [extendedConnectionLanguage, Set.mem_ofPred_eq, dec, Bool.or_eq_true,
        Bool.and_eq_true, decide_eq_true_eq]
      match tag with
      | 0 =>
        simp only [hC_out, List.length_eq_zero_iff, true_and, OfNat.zero_ne_ofNat, false_and,
          or_false]
        tauto
      | 1 =>
        simp only [List.length_eq_zero_iff, Nat.one_ne_zero, false_and, true_and,
          Nat.reduceEqDiff, false_or, or_false]
        constructor
        · rintro ⟨hg, rfl, hop⟩
          rw [hC_op n g hg] at hop
          have hg0 : g = 0 := Nat.lt_one_iff.mp (hC_size n ▸ hg)
          by_cases hn : n = 0
          · exact ⟨⟨hg0, rfl⟩, Or.inl ⟨hn, by simpa [hn] using hop.symm⟩⟩
          · exact ⟨⟨hg0, rfl⟩, Or.inr ⟨Nat.pos_of_ne_zero hn, by simpa [hn] using hop.symm⟩⟩
        · have h0lt : 0 < (C n).size := (hC_size n).symm ▸ Nat.zero_lt_one
          rintro ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩ | ⟨hn, rfl⟩⟩
          · exact ⟨h0lt, rfl, hC_op 0 0 h0lt⟩
          · exact ⟨h0lt, rfl, (hC_op n 0 h0lt).trans (ite_eq_right (by omega))⟩
      | 2 =>
        simp only [Nat.reduceEqDiff, false_and, false_or, true_and]
        rcases path with _ | ⟨d₁, _ | ⟨d₂, rest⟩⟩
        · simp only [List.length_nil, Nat.zero_le, true_and, walkWire_nil, hC_size,
            Option.ite_none_right_eq_some, Option.some.injEq, Nat.zero_ne_one, false_and, or_false]
          exact ⟨fun ⟨hlt, h⟩ => ⟨hlt, h.symm⟩, fun ⟨hlt, h⟩ => ⟨hlt, h.symm⟩⟩
        · simp only [List.length_singleton, Nat.one_ne_zero, false_and, true_and, false_or,
            hC_walk_one, show 1 ≤ 2 * (Nat.log 2 n + 1) by omega]
          tauto
        · have hnone : walkWire (C n) g (d₁ :: d₂ :: rest) = none := by
            rw [walkWire_cons, hC_child]
            split_ifs with h
            · rw [Option.bind_some, walkWire_cons, hC_child,
                ite_eq_right (by omega : ¬ (0 < n ∧ 0 = n)), Option.bind_none]
            · rfl
          simp only [List.length_cons, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false,
            false_and, Nat.succ_inj, hnone, reduceCtorEq, or_self]
      | tag + 3 =>
        simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, false_and,
          Nat.reduceEqDiff, or_self]
    rw [hset]
    exact Complexity.setOf_mem_DTIME_of_computableInO hdec.inO_one fun _ => le_rfl
  refine ⟨C, 1, 2, fun _ => 1, by fun_prop, fun n => by
    change Nat.size 1 + 1 ≤ 2 * (Nat.log 2 n + 1)
    have : Nat.size 1 = 1 := by decide
    omega, hECL, fun n => ⟨fun x => funext fun j => ?_, ?_, by rw [hC_size]⟩⟩
  · fin_cases j
    cases n with
    | zero =>
      simp only [C, Circuit.eval_oneGate, interpretation, single, Language.slice]
      rw [Bool.eq_iff_iff, @decide_eq_true_eq _ (Classical.propDecidable _)]
      simp only [Bool.false_eq_true, false_iff]
      change ¬ (List.ofFn x).headD false = true
      simp only [List.ofFn_zero, List.headD_nil, Bool.false_eq_true, not_false_eq_true]
    | succ m =>
      simp only [C, Circuit.eval_oneGate, interpretation, single, Language.slice, Bool.and_self]
      rw [Bool.eq_iff_iff, @decide_eq_true_eq _ (Classical.propDecidable _)]
      change x 0 = true ↔ (List.ofFn x).headD false = true
      rw [List.ofFn_succ, List.headD_cons]
  · cases n <;> simpa only [pow_zero, mul_one] using
      (Circuit.depth_oneGate (σ := signature) _ _).le

/-! ### Part 3: `DLOGTIMEUniformNC i ⊆ DLOGTIMEUniformAC i` -/

private theorem computableInDegree_of_mem_DTIME_id {α : Type} {enc : α ↪ List Bool} {A : Set α}
    (hA : A ∈ Complexity.DTIME enc id) :
    ComputableInDegree (MultiTapeTM.indicator A) enc encBool 1 1 :=
  (Complexity.computableInO_indicator_of_mem_DTIME hA).computableInDegree
    DegreeBounded.self DegreeBounded.self le_rfl

/-- **`DLOGTIME`-uniform `NCⁱ ⊆ ACⁱ`**: translating a fan-in-2 De Morgan circuit family via
`Unbounded.deMorganToUnbounded` reduces its binary `AC` direct connection language in linear time
to length-`≤ 1` queries of its Ruzzo `U_E` extended connection language. -/
theorem DLOGTIMEUniformNC_subset_DLOGTIMEUniformAC (i : ℕ) :
    DLOGTIMEUniformNC i ⊆ DLOGTIMEUniformAC i := by
  rintro L ⟨C, d, cp, s, hs, hcp, hECL, hC⟩
  have hECL_deg : ComputableInDegree
      (MultiTapeTM.indicator (extendedConnectionLanguage C fun n => cp * (Nat.log 2 n + 1)))
      encNCECLQuery encBool 1 1 :=
    computableInDegree_of_mem_DTIME_id hECL
  let indE := MultiTapeTM.indicator (extendedConnectionLanguage C fun n => cp * (Nat.log 2 n + 1))
  let decAC : TC0DCLQuery → Bool := fun q =>
    if decide (q.tag = 0) then
      decide (q.arg1 = 0) && decide (q.arg2 = 0) && indE ⟨0, q.inputLen, q.arg0, [], 0⟩
    else if decide (q.tag = 1) then
      decide (q.arg2 = 0) &&
        ((decide (q.arg1 = 0) && indE ⟨1, q.inputLen, q.arg0, [], 2⟩) ||
         (decide (q.arg1 = 1) &&
            (indE ⟨1, q.inputLen, q.arg0, [], 1⟩ || indE ⟨1, q.inputLen, q.arg0, [], 3⟩)) ||
         (decide (q.arg1 = 2) &&
            (indE ⟨1, q.inputLen, q.arg0, [], 0⟩ || indE ⟨1, q.inputLen, q.arg0, [], 4⟩)))
    else if decide (q.tag = 2) then
      (decide (q.arg1 = 0) && indE ⟨2, q.inputLen, q.inputLen + q.arg0, [false], q.arg2⟩) ||
      (decide (q.arg1 = 1) && indE ⟨2, q.inputLen, q.inputLen + q.arg0, [true], q.arg2⟩)
    else false
  have hdecAC : ComputableInDegree decAC encTC0DCLQuery encBool 1 1 := by
    have htag := encTC0DCLQuery_tag_deg
    have hinp := encTC0DCLQuery_inputLen_deg
    have ha0 := encTC0DCLQuery_arg0_deg
    have ha1 := encTC0DCLQuery_arg1_deg
    have ha2 := encTC0DCLQuery_arg2_deg
    have hadd := natAdd_one hinp ha0
    have mkQ {t g y : TC0DCLQuery → ℕ} {p : TC0DCLQuery → List Bool}
        (ht : ComputableInDegree t encTC0DCLQuery encNat 1 1)
        (hg : ComputableInDegree g encTC0DCLQuery encNat 1 1)
        (hp : ComputableInDegree p encTC0DCLQuery encBits 1 1)
        (hy : ComputableInDegree y encTC0DCLQuery encNat 1 1) :
        ComputableInDegree (fun q => indE ⟨t q, q.inputLen, g q, p q, y q⟩)
          encTC0DCLQuery encBool 1 1 :=
      comp_one hECL_deg (ComputableInDegree.of_enc_eq
        (f := fun q => (t q, (q.inputLen, (g q, (p q, y q)))))
        (ht.prod (hinp.prod (hg.prod (hp.prod hy)))) fun _ => rfl)
    exact ite_one (natEqConst htag 0)
      (boolAnd (boolAnd (natEqConst ha1 0) (natEqConst ha2 0))
        (mkQ (const_one 0) ha0 (const_one []) (const_one 0)))
      (ite_one (natEqConst htag 1)
        (boolAnd (natEqConst ha2 0)
          (boolOr (boolOr
            (boolAnd (natEqConst ha1 0) (mkQ (const_one 1) ha0 (const_one []) (const_one 2)))
            (boolAnd (natEqConst ha1 1)
              (boolOr (mkQ (const_one 1) ha0 (const_one []) (const_one 1))
                (mkQ (const_one 1) ha0 (const_one []) (const_one 3)))))
            (boolAnd (natEqConst ha1 2)
              (boolOr (mkQ (const_one 1) ha0 (const_one []) (const_one 0))
                (mkQ (const_one 1) ha0 (const_one []) (const_one 4))))))
        (ite_one (natEqConst htag 2)
          (boolOr
            (boolAnd (natEqConst ha1 0) (mkQ (const_one 2) hadd (const_one [false]) ha2))
            (boolAnd (natEqConst ha1 1) (mkQ (const_one 2) hadd (const_one [true]) ha2)))
          (const_one false)))
  have hDCL_eq :
      ac0DirectConnectionLanguage (fun n => (C n).mapOp Unbounded.deMorganToUnbounded) =
        {q | decAC q = true} := by
    ext ⟨tag, n, a0, a1, a2⟩
    have h1_le : 1 ≤ cp * (Nat.log 2 n + 1) := by have := hcp n; omega
    have hind (q' : NCECLQuery) :
        indE q' = true ↔ q' ∈ extendedConnectionLanguage C (fun m => cp * (Nat.log 2 m + 1)) := by
      simp [indE, MultiTapeTM.indicator]
    simp only [ac0DirectConnectionLanguage, Set.mem_ofPred_eq, decAC]
    match tag with
    | 0 =>
      simp only [decide_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, hind,
        extendedConnectionLanguage, Circuit.mapOp_outputs]
      exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h2, h3⟩, h1, rfl, rfl⟩,
        fun ⟨⟨h2, h3⟩, h1, _, _⟩ => ⟨h1, h2, h3⟩⟩
    | 1 =>
      simp only [Nat.one_ne_zero, decide_false, Bool.false_eq_true, ↓reduceIte, decide_true,
        Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, hind, extendedConnectionLanguage,
        Set.mem_ofPred_eq, Circuit.size_mapOp, Circuit.mapOp_program, Program.lines_mapOp,
        Line.mapOp_op]
      constructor
      · rintro ⟨hg, hk, rfl⟩
        refine ⟨rfl, ?_⟩
        rcases hop : ((C n).program.lines ⟨a0, hg⟩).op with (_ | _) | _ | _ | _ <;>
          simp only [hop, Unbounded.deMorganToUnbounded, AC0GateKind.ofOp,
            AC0GateKind.toNat] at hk <;>
          subst hk
        · exact Or.inr ⟨rfl, Or.inl ⟨hg, trivial, by simp [hop, Op.toNat]⟩⟩
        · exact Or.inl (Or.inr ⟨rfl, Or.inl ⟨hg, trivial, by simp [hop, Op.toNat]⟩⟩)
        · exact Or.inl (Or.inl ⟨rfl, hg, trivial, by simp [hop, Op.toNat]⟩)
        · exact Or.inl (Or.inr ⟨rfl, Or.inr ⟨hg, trivial, by simp [hop, Op.toNat]⟩⟩)
        · exact Or.inr ⟨rfl, Or.inr ⟨hg, trivial, by simp [hop, Op.toNat]⟩⟩
      · rintro ⟨rfl, ((⟨rfl, hg, -, hop⟩ | ⟨rfl, ⟨hg, -, hop⟩ | ⟨hg, -, hop⟩⟩) |
            ⟨rfl, ⟨hg, -, hop⟩ | ⟨hg, -, hop⟩⟩)⟩ <;>
        · refine ⟨hg, ?_, rfl⟩
          rcases h' : ((C n).program.lines ⟨a0, hg⟩).op with (_ | _) | _ | _ | _ <;>
            simp only [h', Op.toNat] at hop <;> first | omega | rfl
    | 2 =>
      simp only [Nat.reduceEqDiff, decide_false, Bool.false_eq_true, ↓reduceIte, decide_true,
        Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, hind, extendedConnectionLanguage,
        Set.mem_ofPred_eq, Circuit.size_mapOp, Circuit.mapOp_program, List.length_singleton]
      rw [walkWire_singleton_add_left, walkWire_singleton_add_left]
      constructor
      · rintro ⟨hg, hj, hw⟩
        obtain ⟨hj', hw'⟩ := (exists_wires_mapOp_deMorgan (C n).program ⟨a0, hg⟩ a1 a2).mp ⟨hj, hw⟩
        have har_le : signature.Arity ((C n).program.lines ⟨a0, hg⟩).op ≤ 2 := by
          cases ((C n).program.lines ⟨a0, hg⟩).op <;> simp
        rcases (by omega : a1 = 0 ∨ a1 = 1) with rfl | rfl
        · exact Or.inl ⟨rfl, h1_le, hg, hj', hw'⟩
        · exact Or.inr ⟨rfl, h1_le, hg, hj', hw'⟩
      · rintro (⟨rfl, _, hg, hj, hw⟩ | ⟨rfl, _, hg, hj, hw⟩) <;>
          exact ⟨hg, (exists_wires_mapOp_deMorgan (C n).program ⟨a0, hg⟩ _ a2).mpr ⟨hj, hw⟩⟩
    | tag + 3 =>
      simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, decide_false,
        Bool.false_eq_true, ↓reduceIte, Nat.reduceEqDiff]
  refine ⟨fun n => (C n).mapOp Unbounded.deMorganToUnbounded, d, fun n => s n + 2,
    by fun_prop, ?_, fun n => ?_⟩
  · rw [hDCL_eq]
    exact Complexity.setOf_mem_DTIME_of_computableInO hdecAC.inO_one fun _ => le_rfl
  · refine ⟨(hC n).1.mapOp, by simpa only [Circuit.depth_mapOp] using (hC n).2.1,
      by simp only [Circuit.size_mapOp]; have := (hC n).2.2; omega, ?_⟩
    have hprog : ∀ {g : ℕ} (p : Program signature n g), p.FanInAtMost 2 := by
      intro g p
      induction p with
      | empty => trivial
      | gate _ line ih => exact ⟨ih, by cases line.op <;> simp⟩
    exact Circuit.FanInAtMost.mono
      ((Circuit.fanInAtMost_mapOp (c := C n) (φ := Unbounded.deMorganToUnbounded) (r := 2)).mpr
        (hprog (C n).program)) (by dsimp only; omega)

/-! ### Part 4: `DLOGTIME`-uniformity implies `L`-uniformity -/

@[local fun_prop]
private theorem budget_optionGetD_var {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {o : α → Option ℕ} {d : α → ℕ}
    (ho : ComputableInSpace o encIn (encOption encNat) Bs)
    (hd : ComputableInSpace d encIn encNat Bs) :
    ComputableInSpace (fun x => (o x).getD (d x)) encIn encNat Bs :=
  (budget_ite (budget_optionIsSome ho) (budget_optionGetD 0 ho) hd).of_enc_eq fun x => by
    cases o x <;> rfl

private theorem computableInSpace_of_mem_DTIME_id {α : Type} {enc : α ↪ List Bool} {A : Set α}
    (hA : A ∈ Complexity.DTIME enc id) :
    ComputableInSpace (MultiTapeTM.indicator A) enc encBool fun a => (enc a).length := by
  obtain ⟨c, htm, hlen⟩ := Complexity.computableInO_indicator_of_mem_DTIME hA
  exact ⟨fun a => c * ((enc a).length + 1), c, htm, hlen⟩

private theorem findCode_eq_some_of_unique {p : ℕ → Bool} {B k : ℕ}
    (hk : k < B) (ht : p k = true) (huniq : ∀ j < B, p j = true → j = k) :
    Cslib.findCode p 0 B = some k := by
  rw [Cslib.findCode_eq]
  have hmem : k ∈ List.range' 0 B := List.mem_range'_1.2 ⟨Nat.zero_le k, by omega⟩
  cases hf : (List.range' 0 B).find? p with
  | none =>
    have hfalse := List.find?_eq_none.mp hf k hmem
    simp [ht] at hfalse
  | some j =>
    have hjlt : j < B := by have := List.mem_range'_1.1 (List.mem_of_find?_eq_some hf); omega
    rw [huniq j hjlt (List.find?_some hf)]

private theorem findCode_eq_some_first_false {p : ℕ → Bool} {B N : ℕ}
    (hNB : N ≤ B) (hpre : ∀ j < N, p j = true) (hN : p N = false) :
    Cslib.findCode (fun j => !p j) 0 (B + 1) = some N := by
  rw [Cslib.findCode_eq]
  have hmem : N ∈ List.range' 0 (B + 1) := List.mem_range'_1.2 ⟨Nat.zero_le N, by omega⟩
  cases hf : (List.range' 0 (B + 1)).find? (fun j => !p j) with
  | none =>
    have hfalse := List.find?_eq_none.mp hf N hmem
    simp [hN] at hfalse
  | some j =>
    have hjp := List.find?_some hf
    by_cases hlt : j < N
    · simp [hpre j hlt] at hjp
    · by_cases hgt : N < j
      · have hidx : (List.range' 0 (B + 1))[N]? = some N := by
          rw [List.getElem?_range' (by omega)]; simp
        obtain ⟨_, xs, ys, hsplit, hnone⟩ := List.find?_eq_some_iff_append.mp hf
        have hlen_xs : xs.length = j := by
          have hget : (List.range' 0 (B + 1))[xs.length]? = some j := by rw [hsplit]; simp
          have hxs_lt : xs.length < B + 1 := by
            have := congrArg List.length hsplit; simp at this; omega
          rw [List.getElem?_range' hxs_lt] at hget
          simpa using hget
        have hN_in_xs : N ∈ xs := by
          have h1 : (List.range' 0 (B + 1))[N]? = xs[N]? := by
            rw [hsplit, List.getElem?_append_left (by omega)]
          rw [hidx] at h1
          exact List.mem_of_getElem? h1.symm
        have hcontra := hnone N hN_in_xs
        simp [hN] at hcontra
      · congr 1; omega

/-! #### Space certificates for `DLOGTIMEUniformNC_subset_LogspaceUniformNC` -/

private def ncHasGate (indE : NCECLQuery → Bool) (n g : ℕ) : Bool :=
  indE ⟨1, n, g, [], 0⟩ || indE ⟨1, n, g, [], 1⟩ || indE ⟨1, n, g, [], 2⟩ ||
  indE ⟨1, n, g, [], 3⟩ || indE ⟨1, n, g, [], 4⟩

private def ncNumG (indE : NCECLQuery → Bool) (A e n : ℕ) : ℕ :=
  (Cslib.findCode (fun g => !ncHasGate indE n g) 0 (A * (n + 1) ^ e + 1)).getD (A * (n + 1) ^ e)

private def ncOutW (indE : NCECLQuery → Bool) (A e n : ℕ) : ℕ :=
  (Cslib.findCode (fun w => indE ⟨0, n, w, [], 0⟩) 0 (n + A * (n + 1) ^ e)).getD 0

private def ncChild (indE : NCECLQuery → Bool) (dir : Bool) (n g : ℕ) : ℕ :=
  (Cslib.findCode (fun v => indE ⟨2, n, n + g, [dir], v⟩) 0 (n + g)).getD 0

private def ncGCode (indE : NCECLQuery → Bool) (n g : ℕ) : Op × List ℕ :=
  if indE ⟨1, n, g, [], 0⟩ then (.const false, [])
  else if indE ⟨1, n, g, [], 1⟩ then (.const true, [])
  else if indE ⟨1, n, g, [], 2⟩ then (.not, [ncChild indE false n g])
  else if indE ⟨1, n, g, [], 3⟩ then (.and, [ncChild indE false n g, ncChild indE true n g])
  else (.or, [ncChild indE false n g, ncChild indE true n g])

private theorem encStepIn_le_wBudget :
    BigOLe (fun p : (ℕ × ℕ × ℕ) × Bool =>
        (Cslib.Complexity.CircuitValue.WriterSpec.encStepIn p).length)
      fun p => Cslib.Complexity.CircuitValue.wBudget p.1 :=
  .of_le_linear 3 1 fun p => by
    change (encProd encNat3 encBool p).length ≤ 3 * ((encNat3 p.1).length + 1) + 1
    enc_len

private theorem ncNumG_inSpace {indE : NCECLQuery → Bool} (A e : ℕ)
    (hindE : ComputableInSpace indE encNCECLQuery encBool fun q => (encNCECLQuery q).length) :
    ComputableInSpace (fun p : (ℕ × ℕ × ℕ) × Bool => ncNumG indE A e p.1.2.1)
      Cslib.Complexity.CircuitValue.WriterSpec.encStepIn encNat
      fun p => Cslib.Complexity.CircuitValue.wBudget p.1 := by
  have := encStepIn_le_wBudget
  have htest : ComputableInSpace (fun q : ℕ × ℕ => !ncHasGate indE q.1 q.2)
      (encProd encNat encNat) encBool fun q => (encProd encNat encNat q).length := by
    space [ncHasGate]
  have hfc := budget_comp_linear (ComputableInSpace.findCode htest)
    (show ComputableInSpace
        (fun p : (ℕ × ℕ × ℕ) × Bool => (p.1.2.1, 0, A * (p.1.2.1 + 1) ^ e + 1))
        Cslib.Complexity.CircuitValue.WriterSpec.encStepIn (encProd encNat (encProd encNat encNat))
        fun p => Cslib.Complexity.CircuitValue.wBudget p.1 by space)
  space [ncNumG]

private theorem ncOutW_inSpace {indE : NCECLQuery → Bool} (A e : ℕ)
    (hindE : ComputableInSpace indE encNCECLQuery encBool fun q => (encNCECLQuery q).length) :
    ComputableInSpace (fun p : (ℕ × ℕ × ℕ) × Bool => ncOutW indE A e p.1.2.1)
      Cslib.Complexity.CircuitValue.WriterSpec.encStepIn encNat
      fun p => Cslib.Complexity.CircuitValue.wBudget p.1 := by
  have := encStepIn_le_wBudget
  have htest : ComputableInSpace (fun q : ℕ × ℕ => indE ⟨0, q.1, q.2, [], 0⟩)
      (encProd encNat encNat) encBool fun q => (encProd encNat encNat q).length := by
    space
  have hfc := budget_comp_linear (ComputableInSpace.findCode htest)
    (show ComputableInSpace
        (fun p : (ℕ × ℕ × ℕ) × Bool => (p.1.2.1, 0, p.1.2.1 + A * (p.1.2.1 + 1) ^ e))
        Cslib.Complexity.CircuitValue.WriterSpec.encStepIn (encProd encNat (encProd encNat encNat))
        fun p => Cslib.Complexity.CircuitValue.wBudget p.1 by space)
  space [ncOutW]

private theorem ncChild_inSpace {indE : NCECLQuery → Bool} (dir : Bool)
    (hindE : ComputableInSpace indE encNCECLQuery encBool fun q => (encNCECLQuery q).length) :
    ComputableInSpace (fun p : (ℕ × ℕ × ℕ) × Bool => ncChild indE dir p.1.2.1 p.1.2.2)
      Cslib.Complexity.CircuitValue.WriterSpec.encStepIn encNat
      fun p => Cslib.Complexity.CircuitValue.wBudget p.1 := by
  have := encStepIn_le_wBudget
  have htest : ComputableInSpace (fun q : (ℕ × ℕ) × ℕ => indE ⟨2, q.1.1, q.1.1 + q.1.2, [dir], q.2⟩)
      (encProd (encProd encNat encNat) encNat) encBool
      fun q => (encProd (encProd encNat encNat) encNat q).length := by
    space
  have hfc := budget_comp_linear (ComputableInSpace.findCode htest)
    (show ComputableInSpace
        (fun p : (ℕ × ℕ × ℕ) × Bool => ((p.1.2.1, p.1.2.2), 0, p.1.2.1 + p.1.2.2))
        Cslib.Complexity.CircuitValue.WriterSpec.encStepIn
        (encProd (encProd encNat encNat) (encProd encNat encNat))
        fun p => Cslib.Complexity.CircuitValue.wBudget p.1 by space)
  space [ncChild]

private theorem ncGCode_inSpace {indE : NCECLQuery → Bool}
    (hindE : ComputableInSpace indE encNCECLQuery encBool fun q => (encNCECLQuery q).length) :
    ComputableInSpace (fun p : (ℕ × ℕ × ℕ) × Bool => ncGCode indE p.1.2.1 p.1.2.2)
      Cslib.Complexity.CircuitValue.WriterSpec.encStepIn encGate
      fun p => Cslib.Complexity.CircuitValue.wBudget p.1 := by
  have := encStepIn_le_wBudget
  have hc0 := ncChild_inSpace false hindE
  have hc1 := ncChild_inSpace true hindE
  have hnot := MatrixSquaring.unaryGate_inSpace .not hc0
  have hand := MatrixSquaring.binaryGate_inSpace .and hc0 hc1
  have hor := MatrixSquaring.binaryGate_inSpace .or hc0 hc1
  space [ncGCode]

/-- **`DLOGTIME`-uniform `NCⁱ ⊆ L`-uniform `NCⁱ`**: simulates the `DTIME id` extended-connection
decider in `O(log n)` workspace via `ComputableInSpace.findCode` and emits `encCircuit 1` via
`MatrixSquaring.computableInLogSpace_encCircuit`. -/
theorem DLOGTIMEUniformNC_subset_LogspaceUniformNC (i : ℕ) :
    DLOGTIMEUniformNC i ⊆ LogspaceUniformNC i := by
  rintro L ⟨C, d, cp, s, hs, hcp, hECL, hC⟩
  obtain ⟨A, e, hAe⟩ := polynomiallyBounded_iff_le.mp hs
  have hsz_le (n : ℕ) : (C n).size ≤ A * (n + 1) ^ e := ((hC n).2.2).trans (hAe n)
  let indE := MultiTapeTM.indicator (extendedConnectionLanguage C fun n => cp * (Nat.log 2 n + 1))
  have hindE_sp := computableInSpace_of_mem_DTIME_id hECL
  have hind_iff (q : NCECLQuery) :
      indE q = true ↔ q ∈ extendedConnectionLanguage C (fun n => cp * (Nat.log 2 n + 1)) :=
    indicator_eq_true_iff
  have hhasGate_iff (n g : ℕ) : ncHasGate indE n g = true ↔ g < (C n).size := by
    simp only [ncHasGate, Bool.or_eq_true, hind_iff, extendedConnectionLanguage]
    constructor
    · rintro ((((⟨hg, -⟩ | ⟨hg, -⟩) | ⟨hg, -⟩) | ⟨hg, -⟩) | ⟨hg, -⟩) <;> exact hg
    · intro hg
      rcases hop : ((C n).program.lines ⟨g, hg⟩).op with (_ | _) | _ | _ | _ <;>
        simp [hop, Op.toNat, hg]
  have hnumG_eq (n : ℕ) : ncNumG indE A e n = (C n).size := by
    dsimp only [ncNumG]
    rw [findCode_eq_some_first_false (hsz_le n) (fun j hj => (hhasGate_iff n j).mpr hj)
      (Bool.eq_false_iff.mpr fun h => lt_irrefl _ ((hhasGate_iff n _).mp h))]
    rfl
  have houtW_eq (n : ℕ) : ncOutW indE A e n = ((C n).outputs 0).toNat := by
    dsimp only [ncOutW]
    have hlt : ((C n).outputs 0).toNat < n + A * (n + 1) ^ e :=
      lt_of_lt_of_le ((C n).outputs 0).toNat_lt (Nat.add_le_add_left (hsz_le n) n)
    rw [findCode_eq_some_of_unique hlt
      ((hind_iff ⟨0, n, ((C n).outputs 0).toNat, [], 0⟩).mpr ⟨rfl, rfl, rfl⟩)
      fun j _ hj => ((hind_iff ⟨0, n, j, [], 0⟩).mp hj).1]
    rfl
  have hcode (n : ℕ) :
      (C n).code =
        ((List.range (ncNumG indE A e n)).map (ncGCode indE n), [ncOutW indE A e n]) := by
    rw [hnumG_eq, houtW_eq]
    have h1_le : 1 ≤ cp * (Nat.log 2 n + 1) := by have := hcp n; omega
    have hchild_eq {g : ℕ} (hg : g < (C n).size) (dir : Bool)
        (hj : dir.toNat < signature.Arity ((C n).program.lines ⟨g, hg⟩).op) :
        ncChild indE dir n g = (((C n).program.lines ⟨g, hg⟩).wires ⟨dir.toNat, hj⟩).toNat := by
      set u := (((C n).program.lines ⟨g, hg⟩).wires ⟨dir.toNat, hj⟩).toNat
      have hult : u < n + g := (childWire_lt (C n) (childWire_add_left (C n) hg dir hj)).1
      have hwalk_iff (v : ℕ) : indE ⟨2, n, n + g, [dir], v⟩ = true ↔ v = u := by
        rw [hind_iff]
        change [dir].length ≤ cp * (Nat.log 2 n + 1) ∧ walkWire (C n) (n + g) [dir] = some v ↔
          v = u
        rw [walkWire_singleton_add_left]
        simp only [List.length_singleton]
        exact ⟨fun ⟨_, _, _, hw⟩ => hw.symm, fun h => ⟨h1_le, hg, hj, h.symm⟩⟩
      dsimp only [ncChild]
      rw [findCode_eq_some_of_unique hult ((hwalk_iff u).mpr rfl) fun v _ hv => (hwalk_iff v).mp hv]
      rfl
    have hlines_len : (C n).program.code.length = (C n).size := Program.length_code _
    refine Prod.ext ?_ (by simp [Circuit.code, List.ofFn_succ, List.ofFn_zero])
    refine List.ext_getElem (by simp [Circuit.code, hlines_len]) fun g h₁ _ => ?_
    have hg : g < (C n).size := by simpa [Circuit.code, hlines_len] using h₁
    rw [List.getElem_map, List.getElem_range]
    change (C n).program.code[g]'(by simpa [Circuit.code] using h₁) = ncGCode indE n g
    rw [show (C n).program.code[g]'(by omega) = ((C n).program.lines ⟨g, hg⟩).code by
      simp only [Program.code_eq_ofFn_lines, List.getElem_ofFn]]
    have hop_iff (k : ℕ) : indE ⟨1, n, g, [], k⟩ = true ↔
        (((C n).program.lines ⟨g, hg⟩).op).toNat = k := by
      rw [hind_iff]
      exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨hg, rfl, h⟩⟩
    have hc_line := @hchild_eq g hg
    dsimp only [ncGCode, Line.code]
    rcases hlin : (C n).program.lines ⟨g, hg⟩ with ⟨op, wires⟩
    rw [hlin] at hop_iff hc_line
    cases op with
    | const b =>
      cases b <;> simp [hop_iff, Op.toNat, List.ofFn_zero]
    | not =>
      simp [hop_iff, Op.toNat, List.ofFn_succ, List.ofFn_zero, hc_line false (by simp)]
    | and | or =>
      simp [hop_iff, Op.toNat, List.ofFn_succ, List.ofFn_zero, hc_line false (by simp),
        hc_line true (by simp)]
  have hgen := MatrixSquaring.computableInLogSpace_encCircuit C (ncNumG indE A e)
    (ncGCode indE) (ncOutW indE A e) hcode
    ((show PolynomiallyBounded (fun n => A * (n + 1) ^ e) by fun_prop).mono_of_le fun n => by
      rw [hnumG_eq]; exact hsz_le n)
    (ncNumG_inSpace A e hindE_sp) (ncGCode_inSpace hindE_sp) (ncOutW_inSpace A e hindE_sp)
  exact ⟨C, hgen, d, fun n => ⟨(hC n).1, (hC n).2.1⟩⟩

/-! #### Logspace circuit-streaming `QueryMachine` for `DLOGTIME`-uniform `AC`, `AC[q]`, `TC` -/

private structure DCLEmitState where
  phase : ℕ   -- 0 = read n, 1 = gate init, 2 = emit unary op, 3 = emit wires, 4 = done
  n : ℕ
  g : ℕ
  numG : ℕ
  opRem : ℕ
  j : ℕ
  ar : ℕ
  outW : ℕ

private enc_structure encDCLEmitState : DCLEmitState where
  phase : encNat, n : encNat, g : encNat, numG : encNat,
  opRem : encNat, j : encNat, ar : encNat, outW : encNat

private theorem doubled_iter_append (m : ℕ) (u v : List Bool) :
    doubled^[m] (u ++ v) = doubled^[m] u ++ doubled^[m] v := by
  induction m generalizing u v with
  | zero => rfl
  | succ m ih => simp only [Function.iterate_succ_apply, doubled_append, ih]

private theorem doubled_iter_replicate (m k : ℕ) :
    doubled^[m] (List.replicate k true) = (List.replicate k (doubled^[m] [true])).flatten := by
  induction k with
  | zero =>
    simp only [List.replicate_zero, List.flatten_nil]
    induction m with
    | zero => rfl
    | succ m ih => simp only [Function.iterate_succ_apply', ih, doubled_nil]
  | succ k ih =>
    rw [List.replicate_succ, List.replicate_succ, List.flatten_cons, ← ih,
      show true :: List.replicate k true = [true] ++ List.replicate k true from rfl,
      doubled_iter_append]

private theorem encList_eq_flatten {α : Type} (e : α ↪ List Bool) (xs : List α) :
    encList e xs = (xs.map fun x => delimit (e x)).flatten := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [encList_cons, List.map_cons, List.flatten_cons, ih]

private def dclHasGate (isExt : Bool) (decDCL : TC0DCLQuery → Bool) (n g : ℕ) : Bool :=
  decDCL ⟨1, n, g, 0, 0⟩ || decDCL ⟨1, n, g, 1, 0⟩ || decDCL ⟨1, n, g, 2, 0⟩ ||
  (isExt && decDCL ⟨1, n, g, 3, 0⟩)

private def dclNumG (isExt : Bool) (decDCL : TC0DCLQuery → Bool) (bound : ℕ → ℕ) (n : ℕ) : ℕ :=
  (Cslib.findCode (fun g => !dclHasGate isExt decDCL n g) 0 (bound n + 1)).getD (bound n)

private def dclOutW (decDCL : TC0DCLQuery → Bool) (bound : ℕ → ℕ) (n : ℕ) : ℕ :=
  (Cslib.findCode (fun w => decDCL ⟨0, n, w, 0, 0⟩) 0 (n + bound n)).getD 0

private def dclChildOpt (decDCL : TC0DCLQuery → Bool) (n g j : ℕ) : Option ℕ :=
  Cslib.findCode (fun v => decDCL ⟨2, n, g, j, v⟩) 0 (n + g)

private def dclArity (decDCL : TC0DCLQuery → Bool) (bound : ℕ → ℕ) (n g : ℕ) : ℕ :=
  (Cslib.findCode (fun j => (dclChildOpt decDCL n g j).isNone) 0 (bound n + 1)).getD (bound n)

private def dclOpNum (isExt : Bool) (decDCL : TC0DCLQuery → Bool) (n g ar : ℕ) : ℕ :=
  if decDCL ⟨1, n, g, 0, 0⟩ then 0
  else if isExt then
    if decDCL ⟨1, n, g, 1, 0⟩ then 3 * ar + 1
    else if decDCL ⟨1, n, g, 2, 0⟩ then 3 * ar + 2
    else 3 * ar + 3
  else
    if decDCL ⟨1, n, g, 1, 0⟩ then 2 * ar + 1 else 2 * ar + 2

/-- Streaming logspace `QueryMachine` that reconstructs `Circuit.encCircuit encOp 1 ⟨n, C n⟩`
from a `DTIME id` binary DCL decider `decDCL : TC0DCLQuery → Bool`, polynomial bound `bound n`,
and basis flag `isExt` (`false` = `Unbounded.encOp`, `true` = `Unbounded.encExtOp`). -/
private def dclEmitMachine (isExt : Bool) (decDCL : TC0DCLQuery → Bool) (bound : ℕ → ℕ) :
    QueryMachine DCLEmitState where
  init := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
  query s := s.n
  halted s := decide (4 ≤ s.phase)
  finish _ := []
  emit p :=
    let s := p.1
    if s.phase = 0 then
      if p.2.getD false then doubled [true] else [false]
    else if s.phase = 1 then
      if s.g < s.numG then [] else [false] ++ delimit (encNat s.outW)
    else if s.phase = 2 then
      if 0 < s.opRem then doubled (doubled (doubled [true])) else doubled (doubled [false])
    else if s.phase = 3 then
      if s.j < s.ar then
        doubled (doubled (delimit (encNat ((dclChildOpt decDCL s.n s.g s.j).getD 0))))
      else doubled [false]
    else []
  next p :=
    let s := p.1
    if s.phase = 0 then
      if p.2.getD false then { s with n := s.n + 1 }
      else ⟨1, s.n, 0, dclNumG isExt decDCL bound s.n, 0, 0, 0, dclOutW decDCL bound s.n⟩
    else if s.phase = 1 then
      if s.g < s.numG then
        let ar := dclArity decDCL bound s.n s.g
        ⟨2, s.n, s.g, s.numG, dclOpNum isExt decDCL s.n s.g ar, 0, ar, s.outW⟩
      else { s with phase := 4 }
    else if s.phase = 2 then
      if 0 < s.opRem then { s with opRem := s.opRem - 1 }
      else { s with phase := 3, j := 0 }
    else if s.phase = 3 then
      if s.j < s.ar then { s with j := s.j + 1 }
      else { s with phase := 1, g := s.g + 1, j := 0, ar := 0 }
    else s

private theorem dclChildOpt_inSpace {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {decDCL : TC0DCLQuery → Bool}
    (hdec : ComputableInSpace decDCL encTC0DCLQuery encBool fun q => (encTC0DCLQuery q).length)
    {nFn gFn jFn : α → ℕ}
    (hn : ComputableInSpace nFn encIn encNat Bs)
    (hg : ComputableInSpace gFn encIn encNat Bs)
    (hj : ComputableInSpace jFn encIn encNat Bs) :
    ComputableInSpace (fun x => dclChildOpt decDCL (nFn x) (gFn x) (jFn x))
      encIn (encOption encNat) Bs := by
  have htest : ComputableInSpace
      (fun p : (ℕ × ℕ × ℕ) × ℕ => decDCL ⟨2, p.1.1, p.1.2.1, p.1.2.2, p.2⟩)
      (encProd encNat3 encNat) encBool fun p => (encProd encNat3 encNat p).length := by
    space
  exact budget_comp_linear (ComputableInSpace.findCode htest)
    (show ComputableInSpace (fun x => ((nFn x, gFn x, jFn x), 0, nFn x + gFn x))
        encIn (encProd encNat3 (encProd encNat encNat)) Bs by space)

private theorem dclEmitMachine_emit_inSpace (isExt : Bool) {decDCL : TC0DCLQuery → Bool} (A e : ℕ)
    (hdec : ComputableInSpace decDCL encTC0DCLQuery encBool fun q => (encTC0DCLQuery q).length) :
    ComputableInSpace (dclEmitMachine isExt decDCL (fun n => A * (n + 1) ^ e)).emit
      (QueryMachine.encStateRead encDCLEmitState) encBits
      fun p => (QueryMachine.encStateRead encDCLEmitState p).length := by
  let encS := QueryMachine.encStateRead encDCLEmitState
  have hchild := dclChildOpt_inSpace hdec
    (show ComputableInSpace (fun p : DCLEmitState × Option Bool => p.1.n) encS encNat _ by space)
    (show ComputableInSpace (fun p : DCLEmitState × Option Bool => p.1.g) encS encNat _ by space)
    (show ComputableInSpace (fun p : DCLEmitState × Option Bool => p.1.j) encS encNat _ by space)
  have hwire := budget_comp_linear doubled_inSpace <| budget_comp_linear doubled_inSpace <|
    budget_comp_linear (ComputableInSpace.delimit encNat) (budget_optionGetD 0 hchild)
  have hdel := budget_comp_linear (ComputableInSpace.delimit encNat)
    (show ComputableInSpace (fun p : DCLEmitState × Option Bool => p.1.outW) encS encNat _ by space)
  space [dclEmitMachine]

private theorem dclEmitMachine_next_inSpace (isExt : Bool) {decDCL : TC0DCLQuery → Bool} (A e : ℕ)
    (hdec : ComputableInSpace decDCL encTC0DCLQuery encBool fun q => (encTC0DCLQuery q).length) :
    ComputableInSpace (dclEmitMachine isExt decDCL (fun n => A * (n + 1) ^ e)).next
      (QueryMachine.encStateRead encDCLEmitState) encDCLEmitState
      fun p => (QueryMachine.encStateRead encDCLEmitState p).length := by
  let encS := QueryMachine.encStateRead encDCLEmitState
  have hnumG : ComputableInSpace
      (fun p : DCLEmitState × Option Bool => dclNumG isExt decDCL (fun n => A * (n + 1) ^ e) p.1.n)
      encS encNat fun p => (encS p).length := by
    have htest : ComputableInSpace (fun q : ℕ × ℕ => !dclHasGate isExt decDCL q.1 q.2)
        (encProd encNat encNat) encBool fun q => (encProd encNat encNat q).length := by
      space [dclHasGate]
    have hfc := budget_comp_linear (ComputableInSpace.findCode htest)
      (show ComputableInSpace
          (fun p : DCLEmitState × Option Bool => (p.1.n, 0, A * (p.1.n + 1) ^ e + 1))
          encS (encProd encNat (encProd encNat encNat)) fun p => (encS p).length by space)
    space [dclNumG]
  have houtW : ComputableInSpace
      (fun p : DCLEmitState × Option Bool => dclOutW decDCL (fun n => A * (n + 1) ^ e) p.1.n)
      encS encNat fun p => (encS p).length := by
    have htest : ComputableInSpace (fun q : ℕ × ℕ => decDCL ⟨0, q.1, q.2, 0, 0⟩)
        (encProd encNat encNat) encBool fun q => (encProd encNat encNat q).length := by
      space
    have hfc := budget_comp_linear (ComputableInSpace.findCode htest)
      (show ComputableInSpace
          (fun p : DCLEmitState × Option Bool => (p.1.n, 0, p.1.n + A * (p.1.n + 1) ^ e))
          encS (encProd encNat (encProd encNat encNat)) fun p => (encS p).length by space)
    space [dclOutW]
  have har : ComputableInSpace
      (fun p : DCLEmitState × Option Bool => dclArity decDCL (fun n => A * (n + 1) ^ e) p.1.n p.1.g)
      encS encNat fun p => (encS p).length := by
    have htest : ComputableInSpace
        (fun q : (ℕ × ℕ) × ℕ => (dclChildOpt decDCL q.1.1 q.1.2 q.2).isNone)
        (encProd (encProd encNat encNat) encNat) encBool
        fun q => (encProd (encProd encNat encNat) encNat q).length := by
      have := dclChildOpt_inSpace hdec
        (show ComputableInSpace (fun q : (ℕ × ℕ) × ℕ => q.1.1)
          (encProd (encProd encNat encNat) encNat) encNat _ by space)
        (show ComputableInSpace (fun q : (ℕ × ℕ) × ℕ => q.1.2)
          (encProd (encProd encNat encNat) encNat) encNat _ by space)
        (show ComputableInSpace (fun q : (ℕ × ℕ) × ℕ => q.2)
          (encProd (encProd encNat encNat) encNat) encNat _ by space)
      space
    have hfc := budget_comp_linear (ComputableInSpace.findCode htest)
      (show ComputableInSpace
          (fun p : DCLEmitState × Option Bool => ((p.1.n, p.1.g), 0, A * (p.1.n + 1) ^ e + 1))
          encS (encProd (encProd encNat encNat) (encProd encNat encNat))
          fun p => (encS p).length by space)
    space [dclArity]
  space [dclEmitMachine, dclOpNum]

/-- Unified `DLOGTIME`-to-`L`-uniform circuit emitter covering `Unbounded.encOp` (`isExt = false`)
and `Unbounded.encExtOp` (`isExt = true`). -/
private theorem computableInLogSpace_of_dcl {σ : Signature} (encOp : σ.Op ↪ List Bool)
    (isExt : Bool) (C : ∀ n, Circuit σ n 1) (decDCL : TC0DCLQuery → Bool) (A e : ℕ)
    (hdec_sp : ComputableInSpace decDCL encTC0DCLQuery encBool
      fun q => (encTC0DCLQuery q).length)
    (hsz : ∀ n, (C n).size ≤ A * (n + 1) ^ e)
    (hfan : ∀ n, (C n).FanInAtMost (A * (n + 1) ^ e))
    (hout_spec : ∀ n w, decDCL ⟨0, n, w, 0, 0⟩ = true ↔ w = ((C n).outputs 0).toNat)
    (hkind_spec : ∀ n g k,
      k < (if isExt then 4 else 3) → decDCL ⟨1, n, g, k, 0⟩ = true →
        ∃ hg : g < (C n).size,
          let op := ((C n).program.lines ⟨g, hg⟩).op
          encOp op = encUnary
            (if k = 0 then 0 else if isExt then 3 * σ.Arity op + k else 2 * σ.Arity op + k))
    (hkind_ex : ∀ n g, g < (C n).size →
      ∃ k < (if isExt then 4 else 3), decDCL ⟨1, n, g, k, 0⟩ = true)
    (hwire_spec : ∀ n g j v, decDCL ⟨2, n, g, j, v⟩ = true ↔
      ∃ (hg : g < (C n).size) (hj : j < σ.Arity ((C n).program.lines ⟨g, hg⟩).op),
        (((C n).program.lines ⟨g, hg⟩).wires ⟨j, hj⟩).toNat = v) :
    ComputableInLogSpace (fun n => (⟨n, C n⟩ : Σ n, Circuit σ n 1))
      encUnary (Circuit.encCircuit encOp 1) := by
  let bound (n : ℕ) : ℕ := A * (n + 1) ^ e
  let M := dclEmitMachine isExt decDCL bound
  let BoundS (n : ℕ) (s : DCLEmitState) : Prop :=
    s.phase ≤ 4 ∧ s.n ≤ n ∧ s.g ≤ bound n ∧ s.numG ≤ bound n ∧
    s.opRem ≤ 3 * bound n + 3 ∧ s.j ≤ bound n ∧ s.ar ≤ bound n ∧ s.outW ≤ n + bound n
  have hrun_ex (n : ℕ) :
      ∃ T, QueryMachine.Runs M (encUnary n) M.init
        ⟨4, n, (C n).size, (C n).size, 0, 0, 0, ((C n).outputs 0).toNat⟩
        T (Circuit.encCircuit encOp 1 ⟨n, C n⟩) (BoundS n) := by
    have hhas_iff (g : ℕ) : dclHasGate isExt decDCL n g = true ↔ g < (C n).size := by
      simp only [dclHasGate, Bool.or_eq_true, Bool.and_eq_true]
      refine ⟨?_, fun hg => ?_⟩
      · rintro (((h | h) | h) | ⟨hext, h⟩)
        · exact (hkind_spec n g 0 (by cases isExt <;> decide) h).1
        · exact (hkind_spec n g 1 (by cases isExt <;> decide) h).1
        · exact (hkind_spec n g 2 (by cases isExt <;> decide) h).1
        · exact (hkind_spec n g 3 (by simp [hext]) h).1
      · obtain ⟨k, hk_lt, hk⟩ := hkind_ex n g hg
        cases isExt with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hk_lt
          interval_cases k <;> simp [hk]
        | true =>
          simp only [↓reduceIte] at hk_lt
          interval_cases k <;> simp [hk]
    have hnumG_eq : dclNumG isExt decDCL bound n = (C n).size := by
      dsimp only [dclNumG]
      rw [findCode_eq_some_first_false (hsz n) (fun g hg => (hhas_iff g).mpr hg)
        (Bool.eq_false_iff.mpr fun h => lt_irrefl _ ((hhas_iff _).mp h))]
      rfl
    have houtW_eq : dclOutW decDCL bound n = ((C n).outputs 0).toNat := by
      dsimp only [dclOutW]
      have hlt : ((C n).outputs 0).toNat < n + bound n :=
        lt_of_lt_of_le ((C n).outputs 0).toNat_lt (Nat.add_le_add_left (hsz n) n)
      rw [findCode_eq_some_of_unique hlt ((hout_spec n _).mpr rfl) fun w _ hw =>
        (hout_spec n w).mp hw]
      rfl
    have hchild_eq (g : ℕ) (hg : g < (C n).size) (j : ℕ) :
        dclChildOpt decDCL n g j =
          if hj : j < σ.Arity ((C n).program.lines ⟨g, hg⟩).op then
            some (((C n).program.lines ⟨g, hg⟩).wires ⟨j, hj⟩).toNat
          else none := by
      dsimp only [dclChildOpt]
      split_ifs with hj
      · set u := (((C n).program.lines ⟨g, hg⟩).wires ⟨j, hj⟩).toNat
        have hult : u < n + g := by
          cases hwire : ((C n).program.lines ⟨g, hg⟩).wires ⟨j, hj⟩ with
          | input i => simp only [u, hwire, Wire.toNat_input]; omega
          | gate g' =>
            have hlt : g'.val < g :=
              Program.lt_of_lines_wires_eq_gate (C n).program ⟨g, hg⟩ ⟨j, hj⟩ g' hwire
            simp only [u, hwire, Wire.toNat_gate]; omega
        exact findCode_eq_some_of_unique hult ((hwire_spec n g j u).mpr ⟨hg, hj, rfl⟩)
          fun v _ hv => ((hwire_spec n g j v).mp hv).2.2.symm
      · rw [Cslib.findCode_eq, List.find?_eq_none]
        intro v _ hv
        exact hj ((hwire_spec n g j v).mp hv).2.1
    have harity_eq (g : ℕ) (hg : g < (C n).size) :
        dclArity decDCL bound n g = σ.Arity ((C n).program.lines ⟨g, hg⟩).op := by
      have hfn : (fun j => (dclChildOpt decDCL n g j).isNone) =
          fun j => !decide (j < σ.Arity ((C n).program.lines ⟨g, hg⟩).op) := by
        funext j
        rw [hchild_eq g hg j]
        split_ifs with hj <;> simp [hj]
      dsimp only [dclArity]
      rw [hfn, findCode_eq_some_first_false (Program.fanInAtMost_iff.mp (hfan n) ⟨g, hg⟩)
        (fun j hj => by simp [hj]) (by simp)]
      rfl
    have hopNum_eq (g : ℕ) (hg : g < (C n).size) :
        encOp ((C n).program.lines ⟨g, hg⟩).op =
          encUnary (dclOpNum isExt decDCL n g (σ.Arity ((C n).program.lines ⟨g, hg⟩).op)) ∧
          dclOpNum isExt decDCL n g (σ.Arity ((C n).program.lines ⟨g, hg⟩).op) ≤
            3 * bound n + 3 := by
      have har_b : σ.Arity ((C n).program.lines ⟨g, hg⟩).op ≤ bound n :=
        Program.fanInAtMost_iff.mp (hfan n) ⟨g, hg⟩
      refine ⟨?_, ?_⟩
      · obtain ⟨k, hk_lt, hk⟩ := hkind_ex n g hg
        have hof (k : ℕ) (h1 : k < if isExt then 4 else 3) (h2 : decDCL ⟨1, n, g, k, 0⟩ = true) :=
          (hkind_spec n g k h1 h2).2
        dsimp only [dclOpNum]
        split_ifs with h0 hext h1 h2 h1
        · simpa only [↓reduceIte] using hof 0 (by cases isExt <;> decide) h0
        · simpa only [hext, Nat.one_ne_zero, ↓reduceIte] using hof 1 (by simp [hext]) h1
        · simpa only [hext, Nat.reduceEqDiff, ↓reduceIte] using hof 2 (by simp [hext]) h2
        · have hk3 : k = 3 := by
            simp only [hext, ↓reduceIte] at hk_lt
            interval_cases k <;>
              first | exact absurd hk h0 | exact absurd hk h1 | exact absurd hk h2 | rfl
          subst hk3
          simpa only [hext, Nat.reduceEqDiff, ↓reduceIte] using hof 3 (by simp [hext]) hk
        · simpa only [hext, Bool.false_eq_true, Nat.one_ne_zero, ↓reduceIte] using
            hof 1 (by simp [hext]) h1
        · have hk2 : k = 2 := by
            simp only [hext, Bool.false_eq_true, ↓reduceIte] at hk_lt
            interval_cases k <;> first | exact absurd hk h0 | exact absurd hk h1 | rfl
          subst hk2
          simpa only [hext, Bool.false_eq_true, Nat.reduceEqDiff, ↓reduceIte] using
            hof 2 (by simp [hext]) hk
      · dsimp only [dclOpNum]
        split_ifs <;> omega
    have mkB {ph nn gg ng opR jj aa ow : ℕ}
        (h1 : ph ≤ 4) (h2 : nn ≤ n) (h3 : gg ≤ bound n) (h4 : ng ≤ bound n)
        (h5 : opR ≤ 3 * bound n + 3) (h6 : jj ≤ bound n) (h7 : aa ≤ bound n)
        (h8 : ow ≤ n + bound n) : BoundS n ⟨ph, nn, gg, ng, opR, jj, aa, ow⟩ :=
      ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    have step {s s' out} := QueryMachine.Runs.step_of_emit (M := M) (w := encUnary n)
      (B := BoundS n) (s := s) (s' := s') (out := out)
    have iter := QueryMachine.Runs.iterate (M := M) (w := encUnary n) (B := BoundS n)
    have hout_le : ((C n).outputs 0).toNat ≤ n + bound n :=
      (Nat.le_of_lt ((C n).outputs 0).toNat_lt).trans (Nat.add_le_add_left (hsz n) n)
    have hphase0 : QueryMachine.Runs M (encUnary n) M.init
        ⟨1, n, 0, (C n).size, 0, 0, 0, ((C n).outputs 0).toNat⟩ (n + 1)
        (delimit (encUnary n)) (BoundS n) := by
      have hpre := iter (fun k => ⟨0, k, 0, 0, 0, 0, 0, 0⟩) (fun _ => doubled^[1] [true]) n
        (fun k hk => mkB (by omega) hk (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega))
        (fun k hk => by
          have hr : M.read (encUnary n) ⟨0, k, 0, 0, 0, 0, 0, 0⟩ = some true := by
            change (List.replicate n true)[k]? = some true
            rw [List.getElem?_replicate, ite_eq_left hk]
          refine ⟨rfl, ?_, ?_⟩
          · rw [hr]
            simp [M, dclEmitMachine]
          · rw [hr]
            simp [M, dclEmitMachine])
      have hrend : M.read (encUnary n) ⟨0, n, 0, 0, 0, 0, 0, 0⟩ = none := by
        change (List.replicate n true)[n]? = none
        rw [List.getElem?_replicate, ite_eq_right (lt_irrefl n)]
      have hstep := step (s := ⟨0, n, 0, 0, 0, 0, 0, 0⟩)
        (s' := ⟨1, n, 0, (C n).size, 0, 0, 0, ((C n).outputs 0).toNat⟩) (out := [false]) rfl
        (by
          rw [hrend]
          simp [M, dclEmitMachine, hnumG_eq, houtW_eq])
        (by
          rw [hrend]
          simp [M, dclEmitMachine])
        (mkB (by omega) le_rfl (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
        (mkB (by omega) le_rfl (by omega) (hsz n) (by omega) (by omega) (by omega) hout_le)
      refine (hpre.trans hstep).of_emit_eq ?_
      rw [List.map_const', List.length_range, ← doubled_iter_replicate 1 n]
      simp only [Function.iterate_one, encUnary_apply, delimit_eq_doubled]
    have hgate_run (g : ℕ) (hg : g < (C n).size) :
        ∃ Tg, QueryMachine.Runs M (encUnary n)
          ⟨1, n, g, (C n).size, 0, 0, 0, ((C n).outputs 0).toNat⟩
          ⟨1, n, g + 1, (C n).size, 0, 0, 0, ((C n).outputs 0).toNat⟩
          Tg (doubled (delimit (Circuit.encGate encOp ((C n).program.lines ⟨g, hg⟩).code)))
          (BoundS n) := by
      set line := (C n).program.lines ⟨g, hg⟩
      set ar := σ.Arity line.op
      set outW := ((C n).outputs 0).toNat
      set opN := dclOpNum isExt decDCL n g ar
      have har_b : ar ≤ bound n := Program.fanInAtMost_iff.mp (hfan n) ⟨g, hg⟩
      have hgb : g + 1 ≤ bound n := Nat.succ_le_of_lt (lt_of_lt_of_le hg (hsz n))
      obtain ⟨hop_enc, hop_le⟩ := hopNum_eq g hg
      have h12 := step (s := ⟨1, n, g, (C n).size, 0, 0, 0, outW⟩)
        (s' := ⟨2, n, g, (C n).size, opN, 0, ar, outW⟩) (out := []) rfl
        (by simp [M, dclEmitMachine, hg, harity_eq g hg, opN, ar, line])
        (by simp [M, dclEmitMachine, hg])
        (mkB (by omega) le_rfl (by omega) (hsz n) (by omega) (by omega) (by omega) hout_le)
        (mkB (by omega) le_rfl (by omega) (hsz n) hop_le (by omega) har_b hout_le)
      have hop_le' : opN ≤ 3 * bound n + 3 := hop_le
      have h2loop := iter (fun k => ⟨2, n, g, (C n).size, opN - k, 0, ar, outW⟩)
        (fun _ => doubled^[3] [true]) opN
        (fun k _ => mkB (by omega) le_rfl (by omega) (hsz n) (by omega) (by omega) har_b hout_le)
        (fun k hk => ⟨rfl, by simp [M, dclEmitMachine, show 0 < opN - k by omega, Nat.sub_sub],
          by simp [M, dclEmitMachine, show 0 < opN - k by omega]⟩)
      have h23 := step (s := ⟨2, n, g, (C n).size, opN - opN, 0, ar, outW⟩)
        (s' := ⟨3, n, g, (C n).size, 0, 0, ar, outW⟩) (out := doubled (doubled [false])) rfl
        (by simp [M, dclEmitMachine]) (by simp [M, dclEmitMachine])
        (mkB (by omega) le_rfl (by omega) (hsz n) (by omega) (by omega) har_b hout_le)
        (mkB (by omega) le_rfl (by omega) (hsz n) (by omega) (by omega) har_b hout_le)
      have h3loop := iter (fun m => ⟨3, n, g, (C n).size, 0, m, ar, outW⟩)
        (fun m => doubled (doubled (delimit (encNat ((dclChildOpt decDCL n g m).getD 0))))) ar
        (fun m hm => mkB (by omega) le_rfl (by omega) (hsz n) (by omega) (by omega) har_b hout_le)
        (fun m hm => ⟨rfl, by simp [M, dclEmitMachine, hm], by simp [M, dclEmitMachine, hm]⟩)
      have h31 := step (s := ⟨3, n, g, (C n).size, 0, ar, ar, outW⟩)
        (s' := ⟨1, n, g + 1, (C n).size, 0, 0, 0, outW⟩) (out := doubled [false]) rfl
        (by simp [M, dclEmitMachine]) (by simp [M, dclEmitMachine])
        (mkB (by omega) le_rfl (by omega) (hsz n) (by omega) har_b har_b hout_le)
        (mkB (by omega) le_rfl hgb (hsz n) (by omega) (by omega) (by omega) hout_le)
      refine ⟨_, ((((h12.trans h2loop).trans h23).trans h3loop).trans h31).of_emit_eq ?_⟩
      have h3eq : ((List.range ar).map fun m =>
            doubled (doubled (delimit (encNat ((dclChildOpt decDCL n g m).getD 0))))).flatten =
          doubled (doubled (encList encNat line.code.2)) := by
        rw [encList_eq_flatten, doubled_flatten, doubled_flatten, List.map_map, List.map_map]
        congr 1
        refine List.ext_getElem (by simp [Line.code, ar]) fun m hm _ => ?_
        have hm' : m < ar := by simpa using hm
        simp only [List.getElem_map, List.getElem_range, Function.comp_apply, Line.code,
          List.getElem_ofFn, hchild_eq g hg m, show m < σ.Arity ((C n).program.lines ⟨g, hg⟩).op
            from hm', ↓reduceDIte, Option.getD_some]
        rfl
      rw [List.nil_append, List.map_const', List.length_range, ← doubled_iter_replicate 3 opN,
        h3eq, Circuit.encGate, encProd_apply]
      change _ = doubled (delimit (delimit (encOp line.op) ++ encList encNat line.code.2))
      rw [hop_enc, encUnary_apply, delimit_eq_doubled, delimit_eq_doubled]
      simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq, doubled_append,
        List.append_assoc]
      rfl
    have hgates : ∀ k ≤ (C n).size, ∃ T, QueryMachine.Runs M (encUnary n)
        ⟨1, n, 0, (C n).size, 0, 0, 0, ((C n).outputs 0).toNat⟩
        ⟨1, n, k, (C n).size, 0, 0, 0, ((C n).outputs 0).toNat⟩
        T (doubled (encList (Circuit.encGate encOp) ((C n).program.code.take k))) (BoundS n) := by
      intro k hk
      induction k with
      | zero =>
        exact ⟨0, QueryMachine.Runs.refl
          (mkB (by omega) le_rfl (by omega) (hsz n) (by omega) (by omega) (by omega) hout_le)⟩
      | succ k ih =>
        obtain ⟨T₁, h₁⟩ := ih (by omega)
        obtain ⟨T₂, h₂⟩ := hgate_run k (by omega)
        refine ⟨T₁ + T₂, (h₁.trans h₂).of_emit_eq ?_⟩
        have hlen_p : (C n).program.code.length = (C n).size := Program.length_code _
        rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some,
          encList_append, encList_cons, encList_nil, List.append_nil, doubled_append]
        simp [Program.code_eq_ofFn_lines]
    obtain ⟨Tg, hgs⟩ := hgates (C n).size le_rfl
    have hfin := step (s := ⟨1, n, (C n).size, (C n).size, 0, 0, 0, ((C n).outputs 0).toNat⟩)
      (s' := ⟨4, n, (C n).size, (C n).size, 0, 0, 0, ((C n).outputs 0).toNat⟩)
      (out := [false] ++ delimit (encNat ((C n).outputs 0).toNat)) rfl
      (by simp [M, dclEmitMachine]) (by simp [M, dclEmitMachine])
      (mkB (by omega) le_rfl (hsz n) (hsz n) (by omega) (by omega) (by omega) hout_le)
      (mkB (by omega) le_rfl (hsz n) (hsz n) (by omega) (by omega) (by omega) hout_le)
    refine ⟨_, ((hphase0.trans hgs).trans hfin).of_emit_eq ?_⟩
    rw [List.take_of_length_le (Program.length_code _).le]
    change _ = encProd encUnary (Circuit.encCode encOp) (n, (C n).code)
    rw [encProd_apply, Circuit.encCode, encProd_apply]
    simp only [Circuit.code, List.ofFn_succ, List.ofFn_zero, Fin.isValue, encList_cons,
      encList_nil, List.append_nil, delimit_eq_doubled, List.append_assoc]
  classical
  let time (n : ℕ) : ℕ := (hrun_ex n).choose
  have hrun (n : ℕ) := (hrun_ex n).choose_spec
  refine M.computableInLogSpace (by space [M, dclEmitMachine])
    (dclEmitMachine_next_inSpace isExt A e hdec_sp) (dclEmitMachine_emit_inSpace isExt A e hdec_sp)
    (by space [M, dclEmitMachine]) (by space [M, dclEmitMachine]) time
    (fun n => by
      change M.halted (M.runFrom (encUnary n) M.init (time n)) = true
      rw [(hrun n).run_eq]
      rfl)
    (fun n t ht => (hrun n).not_halted t ht)
    (fun n => ((hrun n).output_eq rfl).symm) ?_
  let K_b : ℕ := Nat.size (3 * A + 5) + 2 * (e + 1) + 1
  have hlen_bound (n m : ℕ) (hm : m ≤ 3 * bound n + n + 4) :
      (encNat m).length ≤ K_b * (Nat.log2 n + 1) := by
    have hpow : 1 ≤ (n + 1) ^ e := Nat.one_le_pow _ _ (Nat.succ_pos n)
    have h1 : (n + 1) ^ e ≤ (n + 1) ^ e * (n + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos n)
    have h2 : n + 1 ≤ (n + 1) ^ e * (n + 1) := Nat.le_mul_of_pos_left _ hpow
    refine length_encNat_le_of_le_mul_pow ?_
    rw [pow_succ]
    dsimp only [bound] at hm
    nlinarith
  refine ⟨16 * K_b + 16, fun n t ht => ?_⟩
  obtain ⟨hph, hn', hg', hnumG', hop', hj', har', hout'⟩ :
      BoundS n (M.run (encUnary n) t) := (hrun n).bound t ht
  rw [show (encUnary n).length = n by simp [encUnary_apply], encDCLEmitState_apply]
  dsimp only [encDCLEmitStateFields]
  simp only [length_encProd]
  nlinarith [hlen_bound n _ (by omega : (M.run (encUnary n) t).phase ≤ 3 * bound n + n + 4),
    hlen_bound n _ (by omega : (M.run (encUnary n) t).n ≤ 3 * bound n + n + 4),
    hlen_bound n _ (by omega : (M.run (encUnary n) t).g ≤ 3 * bound n + n + 4),
    hlen_bound n _ (by omega : (M.run (encUnary n) t).numG ≤ 3 * bound n + n + 4),
    hlen_bound n _ (by omega : (M.run (encUnary n) t).opRem ≤ 3 * bound n + n + 4),
    hlen_bound n _ (by omega : (M.run (encUnary n) t).j ≤ 3 * bound n + n + 4),
    hlen_bound n _ (by omega : (M.run (encUnary n) t).ar ≤ 3 * bound n + n + 4),
    hlen_bound n _ (by omega : (M.run (encUnary n) t).outW ≤ 3 * bound n + n + 4)]

/-- **`DLOGTIME`-uniform `ACⁱ ⊆ L`-uniform `ACⁱ`**. -/
theorem DLOGTIMEUniformAC_subset_LogspaceUniformAC (i : ℕ) :
    DLOGTIMEUniformAC i ⊆ LogspaceUniformAC i := by
  rintro L ⟨C, d, s, hs, hDCL, hC⟩
  obtain ⟨A, e, hAe⟩ := polynomiallyBounded_iff_le.mp hs
  have hk_spec (n g k : ℕ) (_ : k < (if false then 4 else 3))
      (h : MultiTapeTM.indicator (ac0DirectConnectionLanguage C) ⟨1, n, g, k, 0⟩ = true) :
      ∃ hg : g < (C n).size,
        let op := ((C n).program.lines ⟨g, hg⟩).op
        Unbounded.encOp op = encUnary (if k = 0 then 0 else 2 * op.arity + k) := by
    rw [indicator_eq_true_iff] at h
    obtain ⟨hg, hkn, -⟩ := h
    refine ⟨hg, ?_⟩
    cases hop : ((C n).program.lines ⟨g, hg⟩).op <;>
      (have hk' : k = (AC0GateKind.ofOp ((C n).program.lines ⟨g, hg⟩).op).toNat := hkn.symm
       simp only [hop, AC0GateKind.ofOp, AC0GateKind.toNat] at hk'; subst hk'; rfl)
  have hgen := computableInLogSpace_of_dcl Unbounded.encOp false C
    (MultiTapeTM.indicator (ac0DirectConnectionLanguage C)) A e
    (computableInSpace_of_mem_DTIME_id hDCL)
    (fun n => (hC n).2.2.1.trans (hAe n))
    (fun n => Circuit.FanInAtMost.mono (hC n).2.2.2 (hAe n))
    (fun n w => by rw [indicator_eq_true_iff]; simp [ac0DirectConnectionLanguage])
    hk_spec
    (fun n g hg => by
      refine ⟨(AC0GateKind.ofOp ((C n).program.lines ⟨g, hg⟩).op).toNat, ?_, ?_⟩
      · cases ((C n).program.lines ⟨g, hg⟩).op <;> simp [AC0GateKind.ofOp, AC0GateKind.toNat]
      · rw [indicator_eq_true_iff]
        exact ⟨hg, rfl, rfl⟩)
    (fun n g j v => by rw [indicator_eq_true_iff]; rfl)
  exact ⟨C, hgen, d, fun n => ⟨(hC n).1, (hC n).2.1⟩⟩

private theorem computableInLogSpace_of_extDCL (C : ∀ n, Circuit Unbounded.extSignature n 1)
    {s : ℕ → ℕ} (hs : PolynomiallyBounded s)
    (hDCL : directConnectionLanguage C ∈ Complexity.DTIME encTC0DCLQuery id)
    (hsz : ∀ n, (C n).size ≤ s n) (hfan : ∀ n, (C n).FanInAtMost (s n)) :
    ComputableInLogSpace (fun n => (⟨n, C n⟩ : Σ n, Circuit Unbounded.extSignature n 1))
      encUnary (Unbounded.encExtCircuit 1) := by
  obtain ⟨A, e, hAe⟩ := polynomiallyBounded_iff_le.mp hs
  refine computableInLogSpace_of_dcl (σ := Unbounded.extSignature) Unbounded.encExtOp true C
    (MultiTapeTM.indicator (directConnectionLanguage C)) A e
    (computableInSpace_of_mem_DTIME_id hDCL)
    (fun n => (hsz n).trans (hAe n))
    (fun n => Circuit.FanInAtMost.mono (hfan n) (hAe n))
    (fun n w => by rw [indicator_eq_true_iff]; simp [directConnectionLanguage])
    (fun n g k _ h => by
      rw [indicator_eq_true_iff] at h
      obtain ⟨hg, hkn, -⟩ := h
      refine ⟨hg, ?_⟩
      rcases hop : ((C n).program.lines ⟨g, hg⟩).op with (_ | m | m) | m <;>
        (have hk' : k = (TC0GateKind.ofExtOp ((C n).program.lines ⟨g, hg⟩).op).toNat := hkn.symm
         simp only [hop, TC0GateKind.ofExtOp, TC0GateKind.toNat] at hk'; subst hk'; rfl))
    (fun n g hg => by
      refine ⟨(TC0GateKind.ofExtOp ((C n).program.lines ⟨g, hg⟩).op).toNat, ?_, ?_⟩
      · rcases ((C n).program.lines ⟨g, hg⟩).op with (_ | m | m) | m <;>
          simp [TC0GateKind.ofExtOp, TC0GateKind.toNat]
      · rw [indicator_eq_true_iff]
        exact ⟨hg, rfl, rfl⟩)
    (fun n g j v => by
      rw [indicator_eq_true_iff]; simp only [directConnectionLanguage, Set.mem_ofPred_eq])

/-- **`DLOGTIME`-uniform `ACⁱ[q] ⊆ L`-uniform `ACⁱ[q]`**. -/
theorem DLOGTIMEUniformACMod_subset_LogspaceUniformACMod (q i : ℕ) :
    DLOGTIMEUniformACMod q i ⊆ LogspaceUniformACMod q i := by
  rintro L ⟨C, d, s, hs, hDCL, hC⟩
  have hgen := computableInLogSpace_of_extDCL C hs hDCL (fun n => (hC n).2.2.1)
    (fun n => (hC n).2.2.2)
  exact ⟨C, hgen, d, fun n => ⟨(hC n).1, (hC n).2.1⟩⟩

/-- **`DLOGTIME`-uniform `TCⁱ ⊆ L`-uniform `TCⁱ`**. -/
theorem DLOGTIMEUniformTC_subset_LogspaceUniformTC (i : ℕ) :
    DLOGTIMEUniformTC i ⊆ LogspaceUniformTC i := by
  rintro L ⟨C, d, s, hs, hDCL, hC⟩
  have hgen := computableInLogSpace_of_extDCL C hs hDCL (fun n => (hC n).2.2.1)
    (fun n => (hC n).2.2.2)
  exact ⟨C, hgen, d, fun n => ⟨(hC n).1, (hC n).2.1⟩⟩

end Cslib.Circuits.Boolean
