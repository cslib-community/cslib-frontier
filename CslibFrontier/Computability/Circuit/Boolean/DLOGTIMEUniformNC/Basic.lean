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
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.QueryMachine.Runs
import CslibFrontier.Tactic.EncLen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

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
* `Cslib.Circuits.Boolean.headD_mem_DLOGTIMEUniformNC_zero`: concrete input-reading non-vacuity
  witness for `DLOGTIMEUniformNC 0`.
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
open ComputableInDegree (boolAnd boolOr ite_one natAdd_one)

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
[Vollmer, Chapter 4][Vollmer1999]. -/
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
direct connection language lies in `Complexity.DTIME encTC0DCLQuery id`. -/
@[expose] def DLOGTIMEUniformACMod (q i : ℕ) : Set (Language Bool) :=
  {L | ∃ (C : ∀ n, Circuit Unbounded.extSignature n 1) (d : ℕ) (s : ℕ → ℕ),
    PolynomiallyBounded s ∧
    directConnectionLanguage C ∈ Complexity.DTIME encTC0DCLQuery id ∧
    ∀ n, (C n).Computes (Unbounded.extInterpretation (modGate q)) (single (L.slice n)) ∧
      (C n).depth ≤ d * (Nat.log 2 n + 1) ^ i ∧ (C n).size ≤ s n ∧ (C n).FanInAtMost (s n)}

/-- **`DLOGTIME`-uniform `AC[q]`**: the union `⋃ i, DLOGTIMEUniformACMod q i`. -/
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
the same direct connection language witness as `majority_mem_DLOGTIMEUniformTC0`. -/
theorem parity_mem_DLOGTIMEUniformAC0Mod_two :
    Language.ofSlices parity ∈ DLOGTIMEUniformACMod 2 0 := by
  let C' : ∀ n, Circuit Unbounded.extSignature n 1 :=
    fun n => Circuit.oneGate (σ := Unbounded.extSignature) (.gate n) id
  have hDCL' : directConnectionLanguage C' ∈ Complexity.DTIME encTC0DCLQuery id := by
    let dec : TC0DCLQuery → Bool := fun q =>
      (decide (q.tag = 0) && decide (q.arg0 = q.inputLen) &&
        decide (q.arg1 = 0) && decide (q.arg2 = 0)) ||
      (decide (q.tag = 1) && decide (q.arg0 = 0) &&
        decide (q.arg1 = 3) && decide (q.arg2 = 0)) ||
      (decide (q.tag = 2) && decide (q.arg0 = 0) &&
        decide (q.arg1 < q.inputLen) && decide (q.arg2 = q.arg1))
    have htag := encTC0DCLQuery_tag_deg; have hinp := encTC0DCLQuery_inputLen_deg
    have ha0 := encTC0DCLQuery_arg0_deg; have ha1 := encTC0DCLQuery_arg1_deg
    have ha2 := encTC0DCLQuery_arg2_deg
    have nEq {f g : TC0DCLQuery → ℕ} {ef eg : ℕ}
        (hf : ComputableInDegree f encTC0DCLQuery encNat 1 ef)
        (hg : ComputableInDegree g encTC0DCLQuery encNat 1 eg) (hef : ef ≤ 1) (heg : eg ≤ 1) :
        ComputableInDegree (fun q => decide (f q = g q)) encTC0DCLQuery encBool 1 1 :=
      (ComputableInDegree.natEq.comp (hf.prod hg)).mono
        (max_le le_rfl (by simp only [mul_one]; exact max_le hef heg))
        (by simp only [mul_one]; exact max_le hef heg)
    have nLt {f g : TC0DCLQuery → ℕ} (hf : ComputableInDegree f encTC0DCLQuery encNat 1 1)
        (hg : ComputableInDegree g encTC0DCLQuery encNat 1 1) :
        ComputableInDegree (fun q => decide (f q < g q)) encTC0DCLQuery encBool 1 1 :=
      (ComputableInDegree.natLt.comp (hf.prod hg)).mono (by decide) (by decide)
    have nEqC {f : TC0DCLQuery → ℕ} (hf : ComputableInDegree f encTC0DCLQuery encNat 1 1) (k : ℕ) :=
      nEq hf (ComputableInDegree.const k) le_rfl (Nat.zero_le 1)
    have hdec : ComputableInDegree dec encTC0DCLQuery encBool 1 1 :=
      boolOr (boolOr
        (boolAnd (boolAnd (boolAnd (nEqC htag 0) (nEq ha0 hinp le_rfl le_rfl))
          (nEqC ha1 0)) (nEqC ha2 0))
        (boolAnd (boolAnd (boolAnd (nEqC htag 1) (nEqC ha0 0)) (nEqC ha1 3))
          (nEqC ha2 0)))
        (boolAnd (boolAnd (boolAnd (nEqC htag 2) (nEqC ha0 0)) (nLt ha1 hinp))
          (nEq ha2 ha1 le_rfl le_rfl))
    have hset : directConnectionLanguage C' = {q | dec q = true} := by
      ext ⟨tag, n, a0, a1, a2⟩
      simp only [directConnectionLanguage, Set.mem_ofPred_eq, dec, Bool.or_eq_true,
        Bool.and_eq_true, decide_eq_true_eq]
      match tag with
      | 0 =>
        simp only [C', Circuit.oneGate, Wire.toNat_gate, Fin.val_zero, Nat.add_zero, true_and,
          OfNat.zero_ne_ofNat, false_and, or_false]
        tauto
      | 1 =>
        simp only [C', Circuit.oneGate, Nat.one_ne_zero, false_and, true_and, Nat.reduceEqDiff,
          false_or, or_false]
        constructor
        · rintro ⟨hg, hk, ha2⟩
          have hg0 : a0 = 0 := by omega
          subst hg0
          exact ⟨⟨rfl, hk.symm⟩, ha2⟩
        · rintro ⟨⟨rfl, rfl⟩, rfl⟩
          exact ⟨Nat.zero_lt_one, rfl, rfl⟩
      | 2 =>
        simp only [C', Circuit.oneGate, Nat.reduceEqDiff, false_and, false_or, true_and]
        constructor
        · rintro ⟨hg, hj, hw⟩
          have hg0 : a0 = 0 := by omega
          subst hg0
          exact ⟨⟨rfl, hj⟩, hw.symm⟩
        · rintro ⟨⟨rfl, hj⟩, rfl⟩
          exact ⟨Nat.zero_lt_one, hj, rfl⟩
      | tag + 3 =>
        simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, false_and,
          Nat.reduceEqDiff, or_self]
    rw [hset]
    exact Complexity.setOf_mem_DTIME_of_computableInO hdec.inO_one fun _ => le_rfl
  refine ⟨C', 1, fun n => n + 1, by fun_prop, hDCL', fun n => ?_⟩
  refine ⟨fun x => funext fun j => ?_, by simpa only [pow_zero, mul_one] using
    (Circuit.depth_oneGate (σ := Unbounded.extSignature) (.gate n) id).le, by simp [C'], ?_⟩
  · rw [Language.slice_ofSlices]
    change modGate 2 n x = parity n x
    rw [modGate_two_eq_parity]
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

@[simp] theorem walkWire_nil {n : ℕ} (C : Circuit signature n 1) (w : ℕ) :
    walkWire C w [] = if w < n + C.size then some w else none := rfl

@[simp] theorem walkWire_cons {n : ℕ} (C : Circuit signature n 1) (w : ℕ) (dir : Bool)
    (rest : List Bool) :
    walkWire C w (dir :: rest) = (childWire C w dir).bind fun w' => walkWire C w' rest := rfl

theorem walkWire_lt {n : ℕ} (C : Circuit signature n 1) {w y : ℕ} {p : List Bool}
    (h : walkWire C w p = some y) : y < n + C.size := by
  induction p generalizing w with
  | nil =>
    simp only [walkWire_nil] at h
    split_ifs at h with hw
    · injection h with hy; exact hy ▸ hw
  | cons dir rest ih =>
    simp only [walkWire_cons] at h
    cases hc : childWire C w dir with
    | none => simp [hc] at h
    | some w' =>
      rw [hc, Option.bind_some] at h
      exact ih h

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
  /-- Gate or wire index `g`, in binary (`encNat`). -/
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
  have hC_size (n : ℕ) : (C n).size = 1 := by
    cases n <;> rfl
  have hC_out (n : ℕ) : ((C n).outputs 0).toNat = n := by
    cases n <;> simp [C, Circuit.oneGate, Wire.toNat_gate]
  have hC_op (n g : ℕ) (hg : g < (C n).size) :
      (((C n).program.lines ⟨g, hg⟩).op).toNat = if n = 0 then 0 else 3 := by
    have hg0 : g = 0 := by rw [hC_size] at hg; omega
    subst hg0
    cases n <;> rfl
  have hC_child (n g : ℕ) (dir : Bool) :
      childWire (C n) g dir = if 0 < n ∧ g = n then some 0 else none := by
    cases n with
    | zero =>
      simp only [Nat.lt_irrefl, false_and, ↓reduceIte]
      unfold childWire
      simp only [hC_size, Nat.zero_le, Nat.sub_zero, true_and]
      split_ifs with h1 h2
      · have hg0 : g = 0 := by omega
        subst hg0
        change dir.toNat < 0 at h2
        omega
      · rfl
      · rfl
    | succ m =>
      by_cases hgm : g = m + 1
      · subst hgm
        have hdir : dir.toNat < signature.Arity
            ((C (m + 1)).program.lines ⟨0, Nat.zero_lt_one⟩).op := by
          change dir.toNat < 2
          cases dir <;> decide
        have hcw := childWire_add_left (C (m + 1)) (g := 0) Nat.zero_lt_one dir hdir
        change childWire (C (m + 1)) (m + 1) dir = some 0 at hcw
        rw [hcw, ite_eq_left ⟨Nat.zero_lt_succ m, rfl⟩]
      · rw [ite_eq_right (by omega)]
        unfold childWire
        rw [dite_eq_right (by rw [hC_size]; omega)]
  have hC_walk_one_eq (n g y : ℕ) (dir : Bool) :
      walkWire (C n) g [dir] = some y ↔ 0 < n ∧ g = n ∧ y = 0 := by
    rw [walkWire_cons, hC_child]
    split_ifs with h
    · simp only [Option.bind_some, walkWire_nil, hC_size, show 0 < n + 1 by omega, ↓reduceIte,
        Option.some.injEq]
      exact ⟨fun hy => ⟨h.1, h.2, hy.symm⟩, fun ⟨_, _, hy⟩ => hy.symm⟩
    · simp only [Option.bind_none, reduceCtorEq, false_iff]
      rintro ⟨h1, h2, _⟩
      exact h ⟨h1, h2⟩
  have hC_walk_two (n g : ℕ) (d₁ d₂ : Bool) (rest : List Bool) :
      walkWire (C n) g (d₁ :: d₂ :: rest) = none := by
    rw [walkWire_cons, hC_child]
    split_ifs with h
    · rw [Option.bind_some, walkWire_cons, hC_child]
      simp only [show ¬ (0 < n ∧ 0 = n) by omega, ↓reduceIte, Option.bind_none]
    · rfl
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
    let encTail := encProd encNat (encProd encNat (encProd encBits encNat))
    have hunpack : ComputableInDegree
        (fun q : NCECLQuery => (q.tag, (q.inputLen, (q.gate, (q.path, q.target)))))
        encNCECLQuery (encProd encNat encTail) 1 1 :=
      ComputableInDegree.of_eq fun _ => rfl
    have htag : ComputableInDegree NCECLQuery.tag encNCECLQuery encNat 1 1 :=
      ((ComputableInDegree.fst encNat encTail).comp hunpack).mono (by decide) (by decide)
    have ht1 : ComputableInDegree
        (fun q : NCECLQuery => (q.inputLen, (q.gate, (q.path, q.target))))
        encNCECLQuery encTail 1 1 :=
      ((ComputableInDegree.snd encNat encTail).comp hunpack).mono (by decide) (by decide)
    have hinp : ComputableInDegree NCECLQuery.inputLen encNCECLQuery encNat 1 1 :=
      ((ComputableInDegree.fst encNat _).comp ht1).mono (by decide) (by decide)
    have ht2 : ComputableInDegree (fun q : NCECLQuery => (q.gate, (q.path, q.target)))
        encNCECLQuery (encProd encNat (encProd encBits encNat)) 1 1 :=
      ((ComputableInDegree.snd encNat _).comp ht1).mono (by decide) (by decide)
    have hgate : ComputableInDegree NCECLQuery.gate encNCECLQuery encNat 1 1 :=
      ((ComputableInDegree.fst encNat _).comp ht2).mono (by decide) (by decide)
    have ht3 : ComputableInDegree (fun q : NCECLQuery => (q.path, q.target))
        encNCECLQuery (encProd encBits encNat) 1 1 :=
      ((ComputableInDegree.snd encNat _).comp ht2).mono (by decide) (by decide)
    have hpath : ComputableInDegree NCECLQuery.path encNCECLQuery encBits 1 1 :=
      ((ComputableInDegree.fst encBits encNat).comp ht3).mono (by decide) (by decide)
    have htarget : ComputableInDegree NCECLQuery.target encNCECLQuery encNat 1 1 :=
      ((ComputableInDegree.snd encBits encNat).comp ht3).mono (by decide) (by decide)
    have hlenPath : ComputableInDegree (fun q : NCECLQuery => q.path.length)
        encNCECLQuery encNat 1 1 :=
      ((ComputableInO.lengthNat.computableInDegree DegreeBounded.self DegreeBounded.self le_rfl
        ).comp hpath).mono (by decide) (by decide)
    have cNat (k : ℕ) : ComputableInDegree (fun _ : NCECLQuery => k) encNCECLQuery encNat 1 1 :=
      (ComputableInDegree.const k).mono (by decide) (by decide)
    have nEq {f g : NCECLQuery → ℕ}
        (hf : ComputableInDegree f encNCECLQuery encNat 1 1)
        (hg : ComputableInDegree g encNCECLQuery encNat 1 1) :
        ComputableInDegree (fun q => decide (f q = g q)) encNCECLQuery encBool 1 1 :=
      (ComputableInDegree.natEq.comp (hf.prod hg)).mono (by decide) (by decide)
    have nLt {f g : NCECLQuery → ℕ}
        (hf : ComputableInDegree f encNCECLQuery encNat 1 1)
        (hg : ComputableInDegree g encNCECLQuery encNat 1 1) :
        ComputableInDegree (fun q => decide (f q < g q)) encNCECLQuery encBool 1 1 :=
      (ComputableInDegree.natLt.comp (hf.prod hg)).mono (by decide) (by decide)
    have hdec : ComputableInDegree dec encNCECLQuery encBool 1 1 :=
      boolOr (boolOr
        (boolAnd (boolAnd (boolAnd (nEq htag (cNat 0)) (nEq hgate hinp))
          (nEq hlenPath (cNat 0))) (nEq htarget (cNat 0)))
        (boolAnd (boolAnd (boolAnd (nEq htag (cNat 1)) (nEq hgate (cNat 0)))
          (nEq hlenPath (cNat 0)))
          (boolOr (boolAnd (nEq hinp (cNat 0)) (nEq htarget (cNat 0)))
            (boolAnd (nLt (cNat 0) hinp) (nEq htarget (cNat 3))))))
        (boolAnd (nEq htag (cNat 2))
          (boolOr
            (boolAnd (boolAnd (nEq hlenPath (cNat 0))
              (nLt hgate (natAdd_one hinp (cNat 1)))) (nEq htarget hgate))
            (boolAnd (boolAnd (boolAnd (nEq hlenPath (cNat 1)) (nLt (cNat 0) hinp))
              (nEq hgate hinp)) (nEq htarget (cNat 0)))))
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
          have hg0 : g = 0 := by rw [hC_size] at hg; omega
          refine ⟨⟨hg0, rfl⟩, ?_⟩
          by_cases hn : n = 0
          · left; exact ⟨hn, by simpa [hn] using hop.symm⟩
          · right; exact ⟨Nat.pos_of_ne_zero hn, by simpa [hn] using hop.symm⟩
        · rintro ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩ | ⟨hn, rfl⟩⟩
          · refine ⟨by rw [hC_size]; omega, rfl, ?_⟩
            rw [hC_op 0 0 (by rw [hC_size]; omega)]; rfl
          · refine ⟨by rw [hC_size]; omega, rfl, ?_⟩
            rw [hC_op n 0 (by rw [hC_size]; omega), ite_eq_right (by omega)]
      | 2 =>
        simp only [Nat.reduceEqDiff, false_and, false_or, true_and]
        rcases path with _ | ⟨d₁, _ | ⟨d₂, rest⟩⟩
        · simp only [List.length_nil, Nat.zero_le, true_and, walkWire_nil, hC_size,
            Option.ite_none_right_eq_some, Option.some.injEq, Nat.zero_ne_one, false_and,
            or_false]
          exact ⟨fun ⟨hlt, h⟩ => ⟨hlt, h.symm⟩, fun ⟨hlt, h⟩ => ⟨hlt, h.symm⟩⟩
        · simp only [List.length_singleton, Nat.one_ne_zero, false_and, true_and, false_or,
            hC_walk_one_eq]
          have h1_le : 1 ≤ 2 * (Nat.log 2 n + 1) := by omega
          simp only [h1_le, true_and]
          tauto
        · simp only [List.length_cons, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false,
            false_and, Nat.succ_inj, hC_walk_two, reduceCtorEq, or_self]
      | tag + 3 =>
        simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, false_and,
          Nat.reduceEqDiff, or_self]
    rw [hset]
    exact Complexity.setOf_mem_DTIME_of_computableInO hdec.inO_one fun _ => le_rfl
  refine ⟨C, 1, 2, fun _ => 1, by fun_prop, fun n => by
    dsimp only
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
    have htag := encTC0DCLQuery_tag_deg; have hinp := encTC0DCLQuery_inputLen_deg
    have ha0 := encTC0DCLQuery_arg0_deg; have ha1 := encTC0DCLQuery_arg1_deg
    have ha2 := encTC0DCLQuery_arg2_deg
    have nEqC {f : TC0DCLQuery → ℕ} (hf : ComputableInDegree f encTC0DCLQuery encNat 1 1) (k : ℕ) :
        ComputableInDegree (fun q => decide (f q = k)) encTC0DCLQuery encBool 1 1 :=
      (ComputableInDegree.natEq.comp (hf.prod (ComputableInDegree.const k))).mono
        (by decide) (by decide)
    have cNat (k : ℕ) : ComputableInDegree (fun _ : TC0DCLQuery => k) encTC0DCLQuery encNat 1 1 :=
      (ComputableInDegree.const k).mono (by decide) (by decide)
    have cBits (w : List Bool) :
        ComputableInDegree (fun _ : TC0DCLQuery => w) encTC0DCLQuery encBits 1 1 :=
      (ComputableInDegree.const w).mono (by decide) (by decide)
    have hadd := natAdd_one hinp ha0
    have mkQ {t g y : TC0DCLQuery → ℕ} {p : TC0DCLQuery → List Bool}
        (ht : ComputableInDegree t encTC0DCLQuery encNat 1 1)
        (hg : ComputableInDegree g encTC0DCLQuery encNat 1 1)
        (hp : ComputableInDegree p encTC0DCLQuery encBits 1 1)
        (hy : ComputableInDegree y encTC0DCLQuery encNat 1 1) :
        ComputableInDegree (fun q => indE ⟨t q, q.inputLen, g q, p q, y q⟩)
          encTC0DCLQuery encBool 1 1 :=
      (hECL_deg.comp (ComputableInDegree.of_enc_eq
        (f := fun q => (t q, (q.inputLen, (g q, (p q, y q)))))
        (ht.prod (hinp.prod (hg.prod (hp.prod hy)))) fun _ => rfl)).mono (by decide) (by decide)
    exact ite_one (nEqC htag 0)
      (boolAnd (boolAnd (nEqC ha1 0) (nEqC ha2 0)) (mkQ (cNat 0) ha0 (cBits []) (cNat 0)))
      (ite_one (nEqC htag 1)
        (boolAnd (nEqC ha2 0)
          (boolOr (boolOr
            (boolAnd (nEqC ha1 0) (mkQ (cNat 1) ha0 (cBits []) (cNat 2)))
            (boolAnd (nEqC ha1 1)
              (boolOr (mkQ (cNat 1) ha0 (cBits []) (cNat 1))
                (mkQ (cNat 1) ha0 (cBits []) (cNat 3)))))
            (boolAnd (nEqC ha1 2)
              (boolOr (mkQ (cNat 1) ha0 (cBits []) (cNat 0))
                (mkQ (cNat 1) ha0 (cBits []) (cNat 4))))))
        (ite_one (nEqC htag 2)
          (boolOr
            (boolAnd (nEqC ha1 0) (mkQ (cNat 2) hadd (cBits [false]) ha2))
            (boolAnd (nEqC ha1 1) (mkQ (cNat 2) hadd (cBits [true]) ha2)))
          ((ComputableInDegree.const false).mono (by decide) (by decide))))
  have hDCL_eq :
      ac0DirectConnectionLanguage (fun n => (C n).mapOp Unbounded.deMorganToUnbounded) =
        {q | decAC q = true} := by
    ext ⟨tag, n, a0, a1, a2⟩
    have h1_le : 1 ≤ cp * (Nat.log 2 n + 1) := by
      have := hcp n; omega
    have hind (q' : NCECLQuery) :
        indE q' = true ↔ q' ∈ extendedConnectionLanguage C (fun m => cp * (Nat.log 2 m + 1)) := by
      simp [indE, MultiTapeTM.indicator]
    simp only [ac0DirectConnectionLanguage, Set.mem_ofPred_eq, decAC]
    match tag with
    | 0 =>
      simp only [decide_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, hind,
        extendedConnectionLanguage, Circuit.mapOp_outputs]
      exact ⟨fun ⟨h0, h1, h2⟩ => ⟨⟨h1, h2⟩, h0, rfl, rfl⟩,
        fun ⟨⟨h1, h2⟩, h0, _, _⟩ => ⟨h0, h1, h2⟩⟩
    | 1 =>
      simp only [Nat.one_ne_zero, decide_false, Bool.false_eq_true, ↓reduceIte, decide_true,
        Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, hind, extendedConnectionLanguage,
        Circuit.size_mapOp, Circuit.mapOp_program, Program.lines_mapOp, Line.mapOp_op]
      constructor
      · rintro ⟨hg, hk, rfl⟩
        refine ⟨rfl, ?_⟩
        cases hop : ((C n).program.lines ⟨a0, hg⟩).op with
        | const b =>
          cases b
          · right
            refine ⟨by simp [Unbounded.deMorganToUnbounded, AC0GateKind.ofOp, AC0GateKind.toNat,
              hop] at hk; exact hk.symm, Or.inl ⟨hg, rfl, by simp [hop, Op.toNat]⟩⟩
          · left; right
            refine ⟨by simp [Unbounded.deMorganToUnbounded, AC0GateKind.ofOp, AC0GateKind.toNat,
              hop] at hk; exact hk.symm, Or.inl ⟨hg, rfl, by simp [hop, Op.toNat]⟩⟩
        | not =>
          left; left
          refine ⟨by simp [Unbounded.deMorganToUnbounded, AC0GateKind.ofOp, AC0GateKind.toNat,
            hop] at hk; exact hk.symm, ⟨hg, rfl, by simp [hop, Op.toNat]⟩⟩
        | and =>
          left; right
          refine ⟨by simp [Unbounded.deMorganToUnbounded, AC0GateKind.ofOp, AC0GateKind.toNat,
            hop] at hk; exact hk.symm, Or.inr ⟨hg, rfl, by simp [hop, Op.toNat]⟩⟩
        | or =>
          right
          refine ⟨by simp [Unbounded.deMorganToUnbounded, AC0GateKind.ofOp, AC0GateKind.toNat,
            hop] at hk; exact hk.symm, Or.inr ⟨hg, rfl, by simp [hop, Op.toNat]⟩⟩
      · rintro ⟨rfl, ((⟨rfl, hg, -, hop⟩ | ⟨rfl, ⟨hg, -, hop⟩ | ⟨hg, -, hop⟩⟩) |
            ⟨rfl, ⟨hg, -, hop⟩ | ⟨hg, -, hop⟩⟩)⟩
        all_goals
          refine ⟨hg, ?_, rfl⟩
          cases h' : ((C n).program.lines ⟨a0, hg⟩).op with
          | const b =>
            cases b <;> simp only [h', Op.toNat] at hop <;> first | omega | rfl
          | not | and | or =>
            simp only [h', Op.toNat] at hop
            first | omega | rfl
    | 2 =>
      simp only [Nat.reduceEqDiff, decide_false, Bool.false_eq_true, ↓reduceIte, decide_true,
        Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, hind, extendedConnectionLanguage,
        Circuit.size_mapOp, Circuit.mapOp_program]
      have hwalk (dir : Bool) :
          walkWire (C n) (n + a0) [dir] = some a2 ↔
            ∃ (hg : a0 < (C n).size)
              (hj : dir.toNat < signature.Arity ((C n).program.lines ⟨a0, hg⟩).op),
              (((C n).program.lines ⟨a0, hg⟩).wires ⟨dir.toNat, hj⟩).toNat = a2 := by
        by_cases hg : a0 < (C n).size
        · by_cases hj : dir.toNat < signature.Arity ((C n).program.lines ⟨a0, hg⟩).op
          · rw [walkWire_cons, childWire_add_left (C n) hg dir hj, Option.bind_some, walkWire_nil]
            simp only [Wire.toNat_lt, ↓reduceIte, Option.some.injEq]
            exact ⟨fun hw => ⟨hg, hj, hw⟩, fun ⟨_, _, hw⟩ => hw⟩
          · rw [walkWire_cons, childWire_add_left_none (C n) dir fun _ => hj, Option.bind_none]
            exact ⟨(fun h => by cases h), fun ⟨_, hj', _⟩ => absurd hj' hj⟩
        · rw [walkWire_cons, childWire_add_left_none (C n) dir fun hg' => absurd hg' hg,
            Option.bind_none]
          exact ⟨(fun h => by cases h), fun ⟨hg', _, _⟩ => absurd hg' hg⟩
      constructor
      · rintro ⟨hg, hj, hw⟩
        obtain ⟨hj', hw'⟩ := (exists_wires_mapOp_deMorgan (C n).program ⟨a0, hg⟩ a1 a2).mp ⟨hj, hw⟩
        have har_le : signature.Arity ((C n).program.lines ⟨a0, hg⟩).op ≤ 2 := by
          cases ((C n).program.lines ⟨a0, hg⟩).op <;> simp
        have ha1_cases : a1 = 0 ∨ a1 = 1 := by omega
        rcases ha1_cases with rfl | rfl
        · exact Or.inl ⟨rfl, h1_le, (hwalk false).mpr ⟨hg, hj', hw'⟩⟩
        · exact Or.inr ⟨rfl, h1_le, (hwalk true).mpr ⟨hg, hj', hw'⟩⟩
      · rintro (⟨rfl, -, hw⟩ | ⟨rfl, -, hw⟩)
        · obtain ⟨hg, hj, hw'⟩ := (hwalk false).mp hw
          obtain ⟨hj', hw''⟩ := (exists_wires_mapOp_deMorgan (C n).program ⟨a0, hg⟩ 0 a2).mpr
            ⟨hj, hw'⟩
          exact ⟨hg, hj', hw''⟩
        · obtain ⟨hg, hj, hw'⟩ := (hwalk true).mp hw
          obtain ⟨hj', hw''⟩ := (exists_wires_mapOp_deMorgan (C n).program ⟨a0, hg⟩ 1 a2).mpr
            ⟨hj, hw'⟩
          exact ⟨hg, hj', hw''⟩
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
      | gate p line ih => exact ⟨ih, by cases line.op <;> simp⟩
    have h2 : ((C n).mapOp Unbounded.deMorganToUnbounded).FanInAtMost 2 :=
      (Circuit.fanInAtMost_mapOp (c := C n) (φ := Unbounded.deMorganToUnbounded) (r := 2)).mpr
        (hprog (C n).program)
    exact Circuit.FanInAtMost.mono h2 (by dsimp only; omega)

/-! ### Part 4: `DLOGTIME`-uniformity implies `L`-uniformity -/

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
    have hjm := List.mem_of_find?_eq_some hf
    have hjp := List.find?_some hf
    have hjlt : j < B := by
      have := List.mem_range'_1.1 hjm; omega
    rw [huniq j hjlt hjp]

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
    have hjm := List.mem_of_find?_eq_some hf
    have hjp := List.find?_some hf
    have hjlt : j < B + 1 := by have := List.mem_range'_1.1 hjm; omega
    by_cases hlt : j < N
    · simp [hpre j hlt] at hjp
    · by_cases hgt : N < j
      · have hidx : (List.range' 0 (B + 1))[N]? = some N := by
          rw [List.getElem?_range' (by omega)]; simp
        have hmin := List.find?_eq_some_iff_append.mp hf
        obtain ⟨_, xs, ys, hsplit, hnone⟩ := hmin
        have hlen_xs : xs.length = j := by
          have hget : (List.range' 0 (B + 1))[xs.length]? = some j := by
            rw [hsplit]; simp
          have hxs_lt : xs.length < B + 1 := by
            have := congrArg List.length hsplit
            simp at this; omega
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

private theorem ncQuery_inSpace {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {indE : NCECLQuery → Bool}
    (hindE : ComputableInSpace indE encNCECLQuery encBool fun q => (encNCECLQuery q).length)
    {tagFn nFn gFn yFn : α → ℕ} (pathConst : List Bool)
    (htag : ComputableInSpace tagFn encIn encNat Bs)
    (hn : ComputableInSpace nFn encIn encNat Bs)
    (hg : ComputableInSpace gFn encIn encNat Bs)
    (hy : ComputableInSpace yFn encIn encNat Bs) :
    ComputableInSpace (fun x => indE ⟨tagFn x, nFn x, gFn x, pathConst, yFn x⟩)
      encIn encBool Bs :=
  budget_comp_linear hindE
    (encNCECLQuery_mk_budget htag hn hg (budget_const (encB := encBits) pathConst) hy)

private theorem encStepIn_le_wBudget :
    BigOLe (fun p : (ℕ × ℕ × ℕ) × Bool =>
        (Cslib.Complexity.CircuitValue.WriterSpec.encStepIn p).length)
      fun p => Cslib.Complexity.CircuitValue.wBudget p.1 :=
  .of_le_linear 3 1 fun p => by
    change (encProd encNat3 encBool p).length ≤ 3 * ((encNat3 p.1).length + 1) + 1
    enc_len

private theorem writerN_inSpace :
    ComputableInSpace (fun p : (ℕ × ℕ × ℕ) × Bool => p.1.2.1)
      Cslib.Complexity.CircuitValue.WriterSpec.encStepIn encNat
      fun p => Cslib.Complexity.CircuitValue.wBudget p.1 :=
  (fst' (snd' (fst encNat3 encBool))).weaken encStepIn_le_wBudget

private theorem writerG_inSpace :
    ComputableInSpace (fun p : (ℕ × ℕ × ℕ) × Bool => p.1.2.2)
      Cslib.Complexity.CircuitValue.WriterSpec.encStepIn encNat
      fun p => Cslib.Complexity.CircuitValue.wBudget p.1 :=
  (snd' (snd' (fst encNat3 encBool))).weaken encStepIn_le_wBudget

private theorem ncNumG_inSpace {indE : NCECLQuery → Bool} (A e : ℕ)
    (hindE : ComputableInSpace indE encNCECLQuery encBool fun q => (encNCECLQuery q).length) :
    ComputableInSpace (fun p : (ℕ × ℕ × ℕ) × Bool => ncNumG indE A e p.1.2.1)
      Cslib.Complexity.CircuitValue.WriterSpec.encStepIn encNat
      fun p => Cslib.Complexity.CircuitValue.wBudget p.1 := by
  have qk (k : ℕ) := ncQuery_inSpace hindE [] (budget_const 1)
    (fst encNat encNat) (snd encNat encNat) (budget_const k)
  have htest := budget_boolNot (budget_boolOr (budget_boolOr (budget_boolOr
    (budget_boolOr (qk 0) (qk 1)) (qk 2)) (qk 3)) (qk 4))
  have hb := budget_natMul (budget_const A) (budget_natPow (budget_natSucc writerN_inSpace) e)
  exact budget_optionGetD_var (budget_comp_linear (ComputableInSpace.findCode htest)
    (budget_prod writerN_inSpace (budget_prod (budget_const 0) (budget_natSucc hb)))) hb

private theorem ncOutW_inSpace {indE : NCECLQuery → Bool} (A e : ℕ)
    (hindE : ComputableInSpace indE encNCECLQuery encBool fun q => (encNCECLQuery q).length) :
    ComputableInSpace (fun p : (ℕ × ℕ × ℕ) × Bool => ncOutW indE A e p.1.2.1)
      Cslib.Complexity.CircuitValue.WriterSpec.encStepIn encNat
      fun p => Cslib.Complexity.CircuitValue.wBudget p.1 := by
  have htest := ncQuery_inSpace hindE [] (budget_const 0) (fst encNat encNat) (snd encNat encNat)
    (budget_const 0)
  have hb := budget_natMul (budget_const A) (budget_natPow (budget_natSucc writerN_inSpace) e)
  exact budget_optionGetD 0 (budget_comp_linear (ComputableInSpace.findCode htest)
    (budget_prod writerN_inSpace (budget_prod (budget_const 0) (budget_natAdd writerN_inSpace hb))))

private theorem ncChild_inSpace {indE : NCECLQuery → Bool} (dir : Bool)
    (hindE : ComputableInSpace indE encNCECLQuery encBool fun q => (encNCECLQuery q).length) :
    ComputableInSpace (fun p : (ℕ × ℕ × ℕ) × Bool => ncChild indE dir p.1.2.1 p.1.2.2)
      Cslib.Complexity.CircuitValue.WriterSpec.encStepIn encNat
      fun p => Cslib.Complexity.CircuitValue.wBudget p.1 := by
  have htest := ncQuery_inSpace hindE [dir] (budget_const 2)
    (fst' (fst (encProd encNat encNat) encNat))
    (budget_natAdd (fst' (fst (encProd encNat encNat) encNat))
      (snd' (fst (encProd encNat encNat) encNat)))
    (snd (encProd encNat encNat) encNat)
  exact budget_optionGetD 0 (budget_comp_linear (ComputableInSpace.findCode htest)
    (budget_prod (budget_prod writerN_inSpace writerG_inSpace)
      (budget_prod (budget_const 0) (budget_natAdd writerN_inSpace writerG_inSpace))))

private theorem ncGCode_inSpace {indE : NCECLQuery → Bool}
    (hindE : ComputableInSpace indE encNCECLQuery encBool fun q => (encNCECLQuery q).length) :
    ComputableInSpace (fun p : (ℕ × ℕ × ℕ) × Bool => ncGCode indE p.1.2.1 p.1.2.2)
      Cslib.Complexity.CircuitValue.WriterSpec.encStepIn encGate
      fun p => Cslib.Complexity.CircuitValue.wBudget p.1 := by
  have hc0 := ncChild_inSpace false hindE
  have hc1 := ncChild_inSpace true hindE
  have hnot : ComputableInSpace
      (fun p : (ℕ × ℕ × ℕ) × Bool => (Op.not, [ncChild indE false p.1.2.1 p.1.2.2]))
      Cslib.Complexity.CircuitValue.WriterSpec.encStepIn encGate
      fun p => Cslib.Complexity.CircuitValue.wBudget p.1 := by
    have hlist : ComputableInSpace
        (fun p : (ℕ × ℕ × ℕ) × Bool => [ncChild indE false p.1.2.1 p.1.2.2])
        Cslib.Complexity.CircuitValue.WriterSpec.encStepIn (encList encNat)
        fun p => Cslib.Complexity.CircuitValue.wBudget p.1 :=
      (budget_comp_linear (ComputableInSpace.delimit encNat) hc0).of_enc_eq fun _ => by
        simp only [encList_cons, encList_nil, List.append_nil, encBits_apply]
    exact budget_prod (budget_const (encB := encOp) .not) hlist
  have hand := MatrixSquaring.binaryGate_inSpace .and hc0 hc1
  have hor := MatrixSquaring.binaryGate_inSpace .or hc0 hc1
  have qk (k : ℕ) := ncQuery_inSpace hindE [] (budget_const 1) writerN_inSpace writerG_inSpace
    (budget_const k)
  exact (budget_ite (qk 0) (budget_const (encB := encGate) (.const false, []))
    (budget_ite (qk 1) (budget_const (encB := encGate) (.const true, []))
      (budget_ite (qk 2) hnot
        (budget_ite (qk 3) hand hor)))).of_enc_eq fun _ => rfl

/-- **`DLOGTIME`-uniform `NCⁱ ⊆ L`-uniform `NCⁱ`**: simulates the `DTIME id` extended-connection
decider in `O(log n)` workspace via `ComputableInSpace.findCode` and emits `encCircuit 1` via
`MatrixSquaring.computableInLogSpace_encCircuit`. -/
theorem DLOGTIMEUniformNC_subset_LogspaceUniformNC (i : ℕ) :
    DLOGTIMEUniformNC i ⊆ LogspaceUniformNC i := by
  rintro L ⟨C, d, cp, s, hs, hcp, hECL, hC⟩
  obtain ⟨A, e, hAe⟩ := polynomiallyBounded_iff_le.mp hs
  have hsz_le (n : ℕ) : (C n).size ≤ A * (n + 1) ^ e := ((hC n).2.2).trans (hAe n)
  let indE := MultiTapeTM.indicator (extendedConnectionLanguage C fun n => cp * (Nat.log 2 n + 1))
  have hindE_sp : ComputableInSpace indE encNCECLQuery encBool
      fun q => (encNCECLQuery q).length :=
    computableInSpace_of_mem_DTIME_id hECL
  have hind_iff (q : NCECLQuery) :
      indE q = true ↔ q ∈ extendedConnectionLanguage C (fun n => cp * (Nat.log 2 n + 1)) :=
    indicator_eq_true_iff
  have hhasGate_iff (n g : ℕ) : ncHasGate indE n g = true ↔ g < (C n).size := by
    simp only [ncHasGate, Bool.or_eq_true, hind_iff, extendedConnectionLanguage]
    constructor
    · rintro ((((⟨hg, -⟩ | ⟨hg, -⟩) | ⟨hg, -⟩) | ⟨hg, -⟩) | ⟨hg, -⟩) <;> exact hg
    · intro hg
      cases hop : ((C n).program.lines ⟨g, hg⟩).op with
      | const b =>
        cases b
        · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hg, rfl, by simp [hop, Op.toNat]⟩)))
        · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hg, rfl, by simp [hop, Op.toNat]⟩)))
      | not => exact Or.inl (Or.inl (Or.inr ⟨hg, rfl, by simp [hop, Op.toNat]⟩))
      | and => exact Or.inl (Or.inr ⟨hg, rfl, by simp [hop, Op.toNat]⟩)
      | or => exact Or.inr ⟨hg, rfl, by simp [hop, Op.toNat]⟩
  have hnumG_eq (n : ℕ) : ncNumG indE A e n = (C n).size := by
    dsimp only [ncNumG]
    rw [findCode_eq_some_first_false (hsz_le n)
      (fun j hj => (hhasGate_iff n j).mpr hj)
      (Bool.eq_false_iff.mpr fun h => lt_irrefl _ ((hhasGate_iff n _).mp h))]
    rfl
  have houtW_eq (n : ℕ) : ncOutW indE A e n = ((C n).outputs 0).toNat := by
    dsimp only [ncOutW]
    have hlt : ((C n).outputs 0).toNat < n + A * (n + 1) ^ e :=
      lt_of_lt_of_le ((C n).outputs 0).toNat_lt (Nat.add_le_add_left (hsz_le n) n)
    have ht : indE ⟨0, n, ((C n).outputs 0).toNat, [], 0⟩ = true :=
      (hind_iff ⟨0, n, ((C n).outputs 0).toNat, [], 0⟩).mpr ⟨rfl, rfl, rfl⟩
    rw [findCode_eq_some_of_unique hlt ht
      (fun j _ hj => ((hind_iff ⟨0, n, j, [], 0⟩).mp hj).1)]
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
      have hcw : childWire (C n) (n + g) dir = some u := childWire_add_left (C n) hg dir hj
      have hult : u < n + g := (childWire_lt (C n) hcw).1
      have hwalk_iff (v : ℕ) : indE ⟨2, n, n + g, [dir], v⟩ = true ↔ v = u := by
        rw [hind_iff]
        change [dir].length ≤ cp * (Nat.log 2 n + 1) ∧ walkWire (C n) (n + g) [dir] = some v ↔
          v = u
        simp only [List.length_singleton, walkWire_cons, hcw, Option.bind_some, walkWire_nil,
          (childWire_lt (C n) hcw).2, ↓reduceIte, Option.some.injEq]
        exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨h1_le, h.symm⟩⟩
      dsimp only [ncChild]
      rw [findCode_eq_some_of_unique hult ((hwalk_iff u).mpr rfl) fun v _ hv => (hwalk_iff v).mp hv]
      rfl
    have hlines_len : (C n).program.code.length = (C n).size := Program.length_code _
    refine Prod.ext ?_ ?_
    · refine List.ext_getElem (by simp [Circuit.code, hlines_len]) fun g h₁ h₂ => ?_
      have hg : g < (C n).size := by simpa [Circuit.code, hlines_len] using h₁
      rw [List.getElem_map, List.getElem_range]
      change (C n).program.code[g]'(by simpa [Circuit.code] using h₁) = ncGCode indE n g
      have hge : (C n).program.code[g]'(by omega) = ((C n).program.lines ⟨g, hg⟩).code := by
        simp only [Program.code_eq_ofFn_lines, List.getElem_ofFn]
      rw [hge]
      have hop_iff (k : ℕ) : indE ⟨1, n, g, [], k⟩ = true ↔
          (((C n).program.lines ⟨g, hg⟩).op).toNat = k := by
        rw [hind_iff]
        change (∃ hg' : g < (C n).size, [] = [] ∧
          (((C n).program.lines ⟨g, hg'⟩).op).toNat = k) ↔ _
        exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨hg, rfl, h⟩⟩
      have hc_line := @hchild_eq g hg
      dsimp only [ncGCode, Line.code]
      rcases hlin : (C n).program.lines ⟨g, hg⟩ with ⟨op, wires⟩
      rw [hlin] at hop_iff hc_line
      cases op with
      | const b =>
        cases b
        · simp only [hop_iff, Op.toNat, ↓reduceIte, Prod.mk.injEq, true_and]
          exact List.eq_nil_iff_length_eq_zero.mpr (by simp)
        · simp only [hop_iff, Op.toNat, Nat.one_ne_zero, ↓reduceIte, Prod.mk.injEq, true_and]
          exact List.eq_nil_iff_length_eq_zero.mpr (by simp)
      | not =>
        simp only [hop_iff, Op.toNat, Nat.reduceEqDiff, ↓reduceIte, Prod.mk.injEq, true_and]
        have hc0 := hc_line false (by simp)
        refine List.ext_getElem (by simp) fun j hj₁ hj₂ => ?_
        have hj0 : j = 0 := by simp at hj₂; omega
        subst hj0
        simp only [List.getElem_ofFn, List.getElem_cons_zero, hc0]
        rfl
      | and | or =>
        simp only [hop_iff, Op.toNat, Nat.reduceEqDiff, ↓reduceIte, Prod.mk.injEq, true_and]
        have hc0 := hc_line false (by simp); have hc1 := hc_line true (by simp)
        refine List.ext_getElem (by simp) fun j hj₁ hj₂ => ?_
        rcases (by simp at hj₂; omega : j = 0 ∨ j = 1) with rfl | rfl
        · simp only [List.getElem_ofFn, List.getElem_cons_zero, hc0]; rfl
        · simp only [List.getElem_ofFn, List.getElem_cons_succ, List.getElem_cons_zero, hc1]; rfl
    · simp [Circuit.code, List.ofFn_succ, List.ofFn_zero]
  have hgen := MatrixSquaring.computableInLogSpace_encCircuit C (ncNumG indE A e)
    (ncGCode indE) (ncOutW indE A e) hcode
    (by
      have hpoly : PolynomiallyBounded (fun n => A * (n + 1) ^ e) := by fun_prop
      exact hpoly.mono_of_le fun n => by rw [hnumG_eq]; exact hsz_le n)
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

private theorem doubled_replicate_true (k : ℕ) :
    doubled (List.replicate k true) = (List.replicate k (doubled [true])).flatten := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, doubled_cons, List.flatten_cons, ih, doubled_nil,
      List.cons_append, List.nil_append]

private theorem doubled3_replicate_true (k : ℕ) :
    doubled (doubled (doubled (List.replicate k true))) =
      (List.replicate k (doubled (doubled (doubled [true])))).flatten := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.replicate_succ, List.flatten_cons, ← ih]
    rw [show (true :: List.replicate k true) = [true] ++ List.replicate k true from rfl]
    simp only [doubled_append]

/-- Streaming logspace `QueryMachine` that reconstructs `Circuit.encCircuit encOp 1 ⟨n, C n⟩`
from a `DTIME id` binary DCL decider `decDCL : TC0DCLQuery → Bool`, polynomial bound `bound n`,
and basis flag `isExt` (`false` = `Unbounded.encOp`, `true` = `Unbounded.encExtOp`). -/
private def dclEmitMachine (isExt : Bool) (decDCL : TC0DCLQuery → Bool) (bound : ℕ → ℕ) :
    QueryMachine DCLEmitState :=
  let hasGate (n g : ℕ) : Bool :=
    decDCL ⟨1, n, g, 0, 0⟩ || decDCL ⟨1, n, g, 1, 0⟩ || decDCL ⟨1, n, g, 2, 0⟩ ||
    (isExt && decDCL ⟨1, n, g, 3, 0⟩)
  let numGFn (n : ℕ) : ℕ :=
    (Cslib.findCode (fun g => !hasGate n g) 0 (bound n + 1)).getD (bound n)
  let outWFn (n : ℕ) : ℕ :=
    (Cslib.findCode (fun w => decDCL ⟨0, n, w, 0, 0⟩) 0 (n + bound n)).getD 0
  let childOpt (n g j : ℕ) : Option ℕ :=
    Cslib.findCode (fun v => decDCL ⟨2, n, g, j, v⟩) 0 (n + g)
  let arityFn (n g : ℕ) : ℕ :=
    (Cslib.findCode (fun j => (childOpt n g j).isNone) 0 (bound n + 1)).getD (bound n)
  let opNumFn (n g ar : ℕ) : ℕ :=
    if decDCL ⟨1, n, g, 0, 0⟩ then 0
    else if isExt then
      if decDCL ⟨1, n, g, 1, 0⟩ then 3 * ar + 1
      else if decDCL ⟨1, n, g, 2, 0⟩ then 3 * ar + 2
      else 3 * ar + 3
    else
      if decDCL ⟨1, n, g, 1, 0⟩ then 2 * ar + 1 else 2 * ar + 2
  { init := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
    query := fun s => s.n
    halted := fun s => decide (4 ≤ s.phase)
    finish := fun _ => []
    emit := fun p =>
      let s := p.1
      if s.phase = 0 then
        if p.2.getD false then doubled [true] else [false]
      else if s.phase = 1 then
        if s.g < s.numG then [] else [false] ++ delimit (encNat s.outW)
      else if s.phase = 2 then
        if 0 < s.opRem then doubled (doubled (doubled [true])) else doubled (doubled [false])
      else if s.phase = 3 then
        if s.j < s.ar then
          doubled (doubled (delimit (encNat ((childOpt s.n s.g s.j).getD 0))))
        else doubled [false]
      else []
    next := fun p =>
      let s := p.1
      if s.phase = 0 then
        if p.2.getD false then { s with n := s.n + 1 }
        else ⟨1, s.n, 0, numGFn s.n, 0, 0, 0, outWFn s.n⟩
      else if s.phase = 1 then
        if s.g < s.numG then
          let ar := arityFn s.n s.g
          ⟨2, s.n, s.g, s.numG, opNumFn s.n s.g ar, 0, ar, s.outW⟩
        else { s with phase := 4 }
      else if s.phase = 2 then
        if 0 < s.opRem then { s with opRem := s.opRem - 1 }
        else { s with phase := 3, j := 0 }
      else if s.phase = 3 then
        if s.j < s.ar then { s with j := s.j + 1 }
        else { s with phase := 1, g := s.g + 1, j := 0, ar := 0 }
      else s }

private theorem dclQuery_inSpace {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {decDCL : TC0DCLQuery → Bool}
    (hdec : ComputableInSpace decDCL encTC0DCLQuery encBool fun q => (encTC0DCLQuery q).length)
    {tFn nFn a0Fn a1Fn a2Fn : α → ℕ}
    (ht : ComputableInSpace tFn encIn encNat Bs)
    (hn : ComputableInSpace nFn encIn encNat Bs)
    (h0 : ComputableInSpace a0Fn encIn encNat Bs)
    (h1 : ComputableInSpace a1Fn encIn encNat Bs)
    (h2 : ComputableInSpace a2Fn encIn encNat Bs) :
    ComputableInSpace (fun x => decDCL ⟨tFn x, nFn x, a0Fn x, a1Fn x, a2Fn x⟩)
      encIn encBool Bs :=
  budget_comp_linear hdec (encTC0DCLQuery_mk_budget ht hn h0 h1 h2)

private theorem dclChildOpt_inSpace {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {decDCL : TC0DCLQuery → Bool}
    (hdec : ComputableInSpace decDCL encTC0DCLQuery encBool fun q => (encTC0DCLQuery q).length)
    {nFn gFn jFn : α → ℕ}
    (hn : ComputableInSpace nFn encIn encNat Bs)
    (hg : ComputableInSpace gFn encIn encNat Bs)
    (hj : ComputableInSpace jFn encIn encNat Bs) :
    ComputableInSpace
      (fun x => Cslib.findCode (fun v => decDCL ⟨2, nFn x, gFn x, jFn x, v⟩) 0 (nFn x + gFn x))
      encIn (encOption encNat) Bs := by
  have htest : ComputableInSpace
      (fun p : (ℕ × ℕ × ℕ) × ℕ => decDCL ⟨2, p.1.1, p.1.2.1, p.1.2.2, p.2⟩)
      (encProd encNat3 encNat) encBool fun p => (encProd encNat3 encNat p).length :=
    dclQuery_inSpace hdec (budget_const 2) (fst' (fst encNat3 encNat))
      (fst' (snd' (fst encNat3 encNat))) (snd' (snd' (fst encNat3 encNat))) (snd encNat3 encNat)
  exact budget_comp_linear (ComputableInSpace.findCode htest)
    (budget_prod (budget_prod hn (budget_prod hg hj))
      (budget_prod (budget_const 0) (budget_natAdd hn hg)))

private theorem dclEmitMachine_emit_inSpace (isExt : Bool) {decDCL : TC0DCLQuery → Bool} (A e : ℕ)
    (hdec : ComputableInSpace decDCL encTC0DCLQuery encBool fun q => (encTC0DCLQuery q).length) :
    ComputableInSpace (dclEmitMachine isExt decDCL (fun n => A * (n + 1) ^ e)).emit
      (QueryMachine.encStateRead encDCLEmitState) encBits
      fun p => (QueryMachine.encStateRead encDCLEmitState p).length := by
  have hs := fst encDCLEmitState (encOption encBool)
  have hb := budget_optionGetD false (snd encDCLEmitState (encOption encBool))
  have hph := encDCLEmitState_phase_budget hs; have hn := encDCLEmitState_n_budget hs
  have hg := encDCLEmitState_g_budget hs; have hnumG := encDCLEmitState_numG_budget hs
  have hopRem := encDCLEmitState_opRem_budget hs; have hj := encDCLEmitState_j_budget hs
  have har := encDCLEmitState_ar_budget hs; have houtW := encDCLEmitState_outW_budget hs
  have htrail := ((budget_const (encB := encBits) [false]).append
    (budget_comp_linear (ComputableInSpace.delimit encNat) houtW)
    (g := fun p => [false] ++ delimit (encNat p.1.outW)) (encD := encBits) fun _ => rfl).weaken
    (.add (.refl _) (.refl _))
  have hwire := budget_comp_linear doubled_inSpace
    (budget_comp_linear doubled_inSpace
      (budget_comp_linear (ComputableInSpace.delimit encNat)
        (budget_optionGetD 0 (dclChildOpt_inSpace hdec hn hg hj))))
  exact (budget_ite (budget_natEq hph (budget_const 0))
    (budget_ite hb (budget_const (doubled [true])) (budget_const [false]))
    (budget_ite (budget_natEq hph (budget_const 1))
      (budget_ite (budget_natLt hg hnumG) (budget_const []) htrail)
      (budget_ite (budget_natEq hph (budget_const 2))
        (budget_ite (budget_natLt (budget_const 0) hopRem)
          (budget_const (doubled (doubled (doubled [true]))))
          (budget_const (doubled (doubled [false]))))
        (budget_ite (budget_natEq hph (budget_const 3))
          (budget_ite (budget_natLt hj har) hwire (budget_const (doubled [false])))
          (budget_const []))))).of_enc_eq fun p => by
    dsimp only [dclEmitMachine]
    simp only [decide_eq_true_eq]

private theorem dclEmitMachine_next_inSpace (isExt : Bool) {decDCL : TC0DCLQuery → Bool} (A e : ℕ)
    (hdec : ComputableInSpace decDCL encTC0DCLQuery encBool fun q => (encTC0DCLQuery q).length) :
    ComputableInSpace (dclEmitMachine isExt decDCL (fun n => A * (n + 1) ^ e)).next
      (QueryMachine.encStateRead encDCLEmitState) encDCLEmitState
      fun p => (QueryMachine.encStateRead encDCLEmitState p).length := by
  have hs := fst encDCLEmitState (encOption encBool)
  have hb := budget_optionGetD false (snd encDCLEmitState (encOption encBool))
  have hph := encDCLEmitState_phase_budget hs; have hn := encDCLEmitState_n_budget hs
  have hg := encDCLEmitState_g_budget hs; have hnumG := encDCLEmitState_numG_budget hs
  have hopRem := encDCLEmitState_opRem_budget hs; have hj := encDCLEmitState_j_budget hs
  have har := encDCLEmitState_ar_budget hs; have houtW := encDCLEmitState_outW_budget hs
  have hbd := budget_natMul (budget_const A) (budget_natPow (budget_natSucc hn) e)
  have mkQ1 (k : ℕ) :=
    dclQuery_inSpace hdec (budget_const 1) (fst encNat encNat) (snd encNat encNat)
      (budget_const k) (budget_const 0)
  have hnumG1 : ComputableInSpace (fun p : DCLEmitState × Option Bool =>
      (Cslib.findCode (fun g => !(decDCL ⟨1, p.1.n, g, 0, 0⟩ || decDCL ⟨1, p.1.n, g, 1, 0⟩ ||
        decDCL ⟨1, p.1.n, g, 2, 0⟩ || (isExt && decDCL ⟨1, p.1.n, g, 3, 0⟩))) 0
        (A * (p.1.n + 1) ^ e + 1)).getD (A * (p.1.n + 1) ^ e))
      (QueryMachine.encStateRead encDCLEmitState) encNat
      fun p => (QueryMachine.encStateRead encDCLEmitState p).length :=
    budget_optionGetD_var
      (budget_comp_linear (ComputableInSpace.findCode (budget_boolNot
        (budget_boolOr (budget_boolOr (budget_boolOr (mkQ1 0) (mkQ1 1)) (mkQ1 2))
          (budget_boolAnd (budget_const isExt) (mkQ1 3)))))
        (budget_prod hn (budget_prod (budget_const 0) (budget_natSucc hbd)))) hbd
  have houtW1 : ComputableInSpace (fun p : DCLEmitState × Option Bool =>
      (Cslib.findCode (fun w => decDCL ⟨0, p.1.n, w, 0, 0⟩) 0
        (p.1.n + A * (p.1.n + 1) ^ e)).getD 0)
      (QueryMachine.encStateRead encDCLEmitState) encNat
      fun p => (QueryMachine.encStateRead encDCLEmitState p).length :=
    budget_optionGetD 0
      (budget_comp_linear (ComputableInSpace.findCode
        (dclQuery_inSpace hdec (budget_const 0) (fst encNat encNat) (snd encNat encNat)
          (budget_const 0) (budget_const 0)))
        (budget_prod hn (budget_prod (budget_const 0) (budget_natAdd hn hbd))))
  have har1 : ComputableInSpace (fun p : DCLEmitState × Option Bool =>
      (Cslib.findCode (fun j =>
        (Cslib.findCode (fun v => decDCL ⟨2, p.1.n, p.1.g, j, v⟩) 0 (p.1.n + p.1.g)).isNone) 0
        (A * (p.1.n + 1) ^ e + 1)).getD (A * (p.1.n + 1) ^ e))
      (QueryMachine.encStateRead encDCLEmitState) encNat
      fun p => (QueryMachine.encStateRead encDCLEmitState p).length := by
    have htest : ComputableInSpace (fun p : (ℕ × ℕ) × ℕ =>
        (Cslib.findCode (fun v => decDCL ⟨2, p.1.1, p.1.2, p.2, v⟩) 0 (p.1.1 + p.1.2)).isNone)
        (encProd (encProd encNat encNat) encNat) encBool
        fun p => (encProd (encProd encNat encNat) encNat p).length :=
      (budget_boolNot (budget_optionIsSome (dclChildOpt_inSpace hdec
        (fst' (fst (encProd encNat encNat) encNat)) (snd' (fst (encProd encNat encNat) encNat))
        (snd (encProd encNat encNat) encNat)))).of_enc_eq fun p => by
          cases Cslib.findCode (fun v => decDCL ⟨2, p.1.1, p.1.2, p.2, v⟩) 0 (p.1.1 + p.1.2) <;>
            rfl
    exact budget_optionGetD_var
      (budget_comp_linear (ComputableInSpace.findCode htest)
        (budget_prod (budget_prod hn hg) (budget_prod (budget_const 0) (budget_natSucc hbd)))) hbd
  have mkQ1s (k : ℕ) :=
    dclQuery_inSpace hdec (budget_const 1) hn hg (budget_const k) (budget_const 0)
  have hop1 := budget_ite (mkQ1s 0) (budget_const 0)
    (budget_ite (budget_const isExt)
      (budget_ite (mkQ1s 1) (budget_natAdd (budget_natMul (budget_const 3) har1) (budget_const 1))
        (budget_ite (mkQ1s 2)
          (budget_natAdd (budget_natMul (budget_const 3) har1) (budget_const 2))
          (budget_natAdd (budget_natMul (budget_const 3) har1) (budget_const 3))))
      (budget_ite (mkQ1s 1) (budget_natAdd (budget_natMul (budget_const 2) har1) (budget_const 1))
        (budget_natAdd (budget_natMul (budget_const 2) har1) (budget_const 2))))
  have hst0 := budget_ite hb
    (encDCLEmitState_mk_budget hph (budget_natSucc hn) hg hnumG hopRem hj har houtW)
    (encDCLEmitState_mk_budget (budget_const 1) hn (budget_const 0) hnumG1
      (budget_const 0) (budget_const 0) (budget_const 0) houtW1)
  have hst1 := budget_ite (budget_natLt hg hnumG)
    (encDCLEmitState_mk_budget (budget_const 2) hn hg hnumG hop1 (budget_const 0) har1 houtW)
    (encDCLEmitState_mk_budget (budget_const 4) hn hg hnumG hopRem hj har houtW)
  have hst2 := budget_ite (budget_natLt (budget_const 0) hopRem)
    (encDCLEmitState_mk_budget hph hn hg hnumG (budget_natPred hopRem) hj har houtW)
    (encDCLEmitState_mk_budget (budget_const 3) hn hg hnumG hopRem (budget_const 0) har houtW)
  have hst3 := budget_ite (budget_natLt hj har)
    (encDCLEmitState_mk_budget hph hn hg hnumG hopRem (budget_natSucc hj) har houtW)
    (encDCLEmitState_mk_budget (budget_const 1) hn (budget_natSucc hg) hnumG hopRem
      (budget_const 0) (budget_const 0) houtW)
  exact (budget_ite (budget_natEq hph (budget_const 0)) hst0
    (budget_ite (budget_natEq hph (budget_const 1)) hst1
      (budget_ite (budget_natEq hph (budget_const 2)) hst2
        (budget_ite (budget_natEq hph (budget_const 3)) hst3 hs)))).of_enc_eq fun p => by
    dsimp only [dclEmitMachine]
    simp only [decide_eq_true_eq]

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
      (k < (if isExt then 4 else 3) ∧ decDCL ⟨1, n, g, k, 0⟩ = true) ↔
        ∃ hg : g < (C n).size,
          let op := ((C n).program.lines ⟨g, hg⟩).op
          k < (if isExt then 4 else 3) ∧
          (encOp op = encUnary
            (if k = 0 then 0
             else if isExt then 3 * σ.Arity op + k
             else 2 * σ.Arity op + k)))
    (hkind_ex : ∀ n g, g < (C n).size →
      ∃ k < (if isExt then 4 else 3), decDCL ⟨1, n, g, k, 0⟩ = true)
    (hwire_spec : ∀ n g j v, decDCL ⟨2, n, g, j, v⟩ = true ↔
      ∃ (hg : g < (C n).size) (hj : j < σ.Arity ((C n).program.lines ⟨g, hg⟩).op),
        (((C n).program.lines ⟨g, hg⟩).wires ⟨j, hj⟩).toNat = v) :
    ComputableInLogSpace (fun n => (⟨n, C n⟩ : Σ n, Circuit σ n 1))
      encUnary (Circuit.encCircuit encOp 1) := by
  let bound (n : ℕ) : ℕ := A * (n + 1) ^ e
  let M := dclEmitMachine isExt decDCL bound
  have hquery : ComputableInSpace M.query encDCLEmitState encNat
      fun s => (encDCLEmitState s).length :=
    encDCLEmitState_n_budget (budget_id (BigOLe.refl _))
  have hhalted : ComputableInSpace M.halted encDCLEmitState encBool
      fun s => (encDCLEmitState s).length :=
    budget_natLe (budget_const 4) (encDCLEmitState_phase_budget (budget_id (BigOLe.refl _)))
  have hfinish : ComputableInSpace M.finish encDCLEmitState encBits
      fun s => (encDCLEmitState s).length :=
    budget_const []
  have hemit := dclEmitMachine_emit_inSpace isExt A e hdec_sp
  have hnext := dclEmitMachine_next_inSpace isExt A e hdec_sp
  -- 2. Exact run verification for every input length `n`.
  let BoundS (n : ℕ) (s : DCLEmitState) : Prop :=
    s.phase ≤ 4 ∧ s.n ≤ n ∧ s.g ≤ bound n ∧ s.numG ≤ bound n ∧
    s.opRem ≤ 3 * bound n + 3 ∧ s.j ≤ bound n ∧ s.ar ≤ bound n ∧ s.outW ≤ n + bound n
  have hrun_ex (n : ℕ) :
      ∃ T, QueryMachine.Runs M (encUnary n) M.init
        ⟨4, n, (C n).size, (C n).size, 0, 0, 0, ((C n).outputs 0).toNat⟩
        T (Circuit.encCircuit encOp 1 ⟨n, C n⟩) (BoundS n) := by
    have hhas_iff (g : ℕ) :
        (decDCL ⟨1, n, g, 0, 0⟩ || decDCL ⟨1, n, g, 1, 0⟩ || decDCL ⟨1, n, g, 2, 0⟩ ||
          (isExt && decDCL ⟨1, n, g, 3, 0⟩)) = true ↔ g < (C n).size := by
      constructor
      · intro h
        simp only [Bool.or_eq_true, Bool.and_eq_true] at h
        rcases h with ((h0 | h1) | h2) | ⟨hext, h3⟩
        · exact ((hkind_spec n g 0).mp ⟨by cases isExt <;> decide, h0⟩).1
        · exact ((hkind_spec n g 1).mp ⟨by cases isExt <;> decide, h1⟩).1
        · exact ((hkind_spec n g 2).mp ⟨by cases isExt <;> decide, h2⟩).1
        · exact ((hkind_spec n g 3).mp ⟨by simp [hext], h3⟩).1
      · intro hg
        obtain ⟨k, hk_lt, hk⟩ := hkind_ex n g hg
        simp only [Bool.or_eq_true, Bool.and_eq_true]
        cases isExt with
        | false =>
          have hcases : k = 0 ∨ k = 1 ∨ k = 2 := by simp at hk_lt; omega
          rcases hcases with rfl | rfl | rfl
          · exact Or.inl (Or.inl (Or.inl hk))
          · exact Or.inl (Or.inl (Or.inr hk))
          · exact Or.inl (Or.inr hk)
        | true =>
          have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by simp at hk_lt; omega
          rcases hcases with rfl | rfl | rfl | rfl
          · exact Or.inl (Or.inl (Or.inl hk))
          · exact Or.inl (Or.inl (Or.inr hk))
          · exact Or.inl (Or.inr hk)
          · exact Or.inr ⟨rfl, hk⟩
    have hnumG_eq :
        (Cslib.findCode (fun g => !(decDCL ⟨1, n, g, 0, 0⟩ || decDCL ⟨1, n, g, 1, 0⟩ ||
          decDCL ⟨1, n, g, 2, 0⟩ || (isExt && decDCL ⟨1, n, g, 3, 0⟩))) 0
          (bound n + 1)).getD (bound n) = (C n).size := by
      rw [findCode_eq_some_first_false (hsz n) (fun g hg => (hhas_iff g).mpr hg)
        (Bool.eq_false_iff.mpr fun h => lt_irrefl _ ((hhas_iff _).mp h))]
      rfl
    have houtW_eq :
        (Cslib.findCode (fun w => decDCL ⟨0, n, w, 0, 0⟩) 0 (n + bound n)).getD 0 =
          ((C n).outputs 0).toNat := by
      have hlt : ((C n).outputs 0).toNat < n + bound n :=
        lt_of_lt_of_le ((C n).outputs 0).toNat_lt (Nat.add_le_add_left (hsz n) n)
      rw [findCode_eq_some_of_unique hlt ((hout_spec n _).mpr rfl) fun w _ hw =>
        (hout_spec n w).mp hw]
      rfl
    have har_le (g : ℕ) (hg : g < (C n).size) :
        σ.Arity ((C n).program.lines ⟨g, hg⟩).op ≤ bound n :=
      Program.fanInAtMost_iff.mp (hfan n) ⟨g, hg⟩
    have hchild_eq (g : ℕ) (hg : g < (C n).size) (j : ℕ) :
        Cslib.findCode (fun v => decDCL ⟨2, n, g, j, v⟩) 0 (n + g) =
          if hj : j < σ.Arity ((C n).program.lines ⟨g, hg⟩).op then
            some (((C n).program.lines ⟨g, hg⟩).wires ⟨j, hj⟩).toNat
          else none := by
      by_cases hj : j < σ.Arity ((C n).program.lines ⟨g, hg⟩).op
      · simp only [hj, ↓reduceDIte]
        set u := (((C n).program.lines ⟨g, hg⟩).wires ⟨j, hj⟩).toNat
        have hult : u < n + g := by
          cases hwire : ((C n).program.lines ⟨g, hg⟩).wires ⟨j, hj⟩ with
          | input i =>
            have := i.isLt
            simp only [u, hwire, Wire.toNat_input]; omega
          | gate g' =>
            have hlt : g'.val < g :=
              Program.lt_of_lines_wires_eq_gate (C n).program ⟨g, hg⟩ ⟨j, hj⟩ g' hwire
            simp only [u, hwire, Wire.toNat_gate]; omega
        refine findCode_eq_some_of_unique hult ((hwire_spec n g j u).mpr ⟨hg, hj, rfl⟩)
          fun v _ hv => ?_
        obtain ⟨_, _, hw⟩ := (hwire_spec n g j v).mp hv
        exact hw.symm
      · simp only [hj, ↓reduceDIte]
        rw [Cslib.findCode_eq, List.find?_eq_none]
        intro v _
        simp only [Bool.not_eq_true]
        refine Bool.eq_false_iff.mpr fun hv => ?_
        obtain ⟨_, hj', -⟩ := (hwire_spec n g j v).mp hv
        exact hj hj'
    have harity_eq (g : ℕ) (hg : g < (C n).size) :
        (Cslib.findCode (fun j =>
          (Cslib.findCode (fun v => decDCL ⟨2, n, g, j, v⟩) 0 (n + g)).isNone) 0
          (bound n + 1)).getD (bound n) = σ.Arity ((C n).program.lines ⟨g, hg⟩).op := by
      have hnone_iff (j : ℕ) :
          (Cslib.findCode (fun v => decDCL ⟨2, n, g, j, v⟩) 0 (n + g)).isNone =
            !decide (j < σ.Arity ((C n).program.lines ⟨g, hg⟩).op) := by
        rw [hchild_eq g hg j]
        split_ifs with hj
        · simp [hj]
        · simp [hj]
      have hfn_eq : (fun j =>
          (Cslib.findCode (fun v => decDCL ⟨2, n, g, j, v⟩) 0 (n + g)).isNone) =
          fun j => !decide (j < σ.Arity ((C n).program.lines ⟨g, hg⟩).op) :=
        funext hnone_iff
      rw [hfn_eq, findCode_eq_some_first_false (har_le g hg)
        (fun j hj => by simp [hj]) (by simp)]
      rfl
    have hopNum_eq (g : ℕ) (hg : g < (C n).size) :
        let op := ((C n).program.lines ⟨g, hg⟩).op
        let ar := σ.Arity op
        let opN :=
          if decDCL ⟨1, n, g, 0, 0⟩ then 0
          else if isExt then
            if decDCL ⟨1, n, g, 1, 0⟩ then 3 * ar + 1
            else if decDCL ⟨1, n, g, 2, 0⟩ then 3 * ar + 2
            else 3 * ar + 3
          else
            if decDCL ⟨1, n, g, 1, 0⟩ then 2 * ar + 1 else 2 * ar + 2
        encOp op = encUnary opN ∧ opN ≤ 3 * bound n + 3 := by
      intro op ar opN
      have har_b : ar ≤ bound n := har_le g hg
      have hopN_le : opN ≤ 3 * bound n + 3 := by
        dsimp only [opN]; split_ifs <;> omega
      refine ⟨?_, hopN_le⟩
      dsimp only [opN]
      by_cases h0 : decDCL ⟨1, n, g, 0, 0⟩ = true
      · simp only [h0, ↓reduceIte]
        have ⟨_, _, henc⟩ := (hkind_spec n g 0).mp ⟨by cases isExt <;> decide, h0⟩
        simpa only [↓reduceIte] using henc
      · simp only [h0, Bool.false_eq_true, ↓reduceIte]
        cases hext : isExt with
        | true =>
          simp only [↓reduceIte]
          by_cases h1 : decDCL ⟨1, n, g, 1, 0⟩ = true
          · simp only [h1, ↓reduceIte]
            have ⟨_, _, henc⟩ := (hkind_spec n g 1).mp ⟨by simp [hext], h1⟩
            simpa only [hext, Nat.one_ne_zero, ↓reduceIte] using henc
          · simp only [h1, Bool.false_eq_true, ↓reduceIte]
            by_cases h2 : decDCL ⟨1, n, g, 2, 0⟩ = true
            · simp only [h2, ↓reduceIte]
              have ⟨_, _, henc⟩ := (hkind_spec n g 2).mp ⟨by simp [hext], h2⟩
              simpa only [hext, Nat.reduceEqDiff, ↓reduceIte] using henc
            · simp only [h2, Bool.false_eq_true, ↓reduceIte]
              obtain ⟨k, hk_lt, hk⟩ := hkind_ex n g hg
              have hk3 : k = 3 := by
                simp only [hext, ↓reduceIte] at hk_lt
                have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
                rcases this with rfl | rfl | rfl | rfl
                · exact absurd hk h0
                · exact absurd hk h1
                · exact absurd hk h2
                · rfl
              subst hk3
              have ⟨_, _, henc⟩ := (hkind_spec n g 3).mp ⟨by simp [hext], hk⟩
              simpa only [hext, Nat.reduceEqDiff, ↓reduceIte] using henc
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases h1 : decDCL ⟨1, n, g, 1, 0⟩ = true
          · simp only [h1, ↓reduceIte]
            have ⟨_, _, henc⟩ := (hkind_spec n g 1).mp ⟨by simp [hext], h1⟩
            simpa only [hext, Nat.one_ne_zero, Bool.false_eq_true, ↓reduceIte] using henc
          · simp only [h1, Bool.false_eq_true, ↓reduceIte]
            obtain ⟨k, hk_lt, hk⟩ := hkind_ex n g hg
            have hk2 : k = 2 := by
              simp only [hext, Bool.false_eq_true, ↓reduceIte] at hk_lt
              have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
              rcases this with rfl | rfl | rfl
              · exact absurd hk h0
              · exact absurd hk h1
              · rfl
            subst hk2
            have ⟨_, _, henc⟩ := (hkind_spec n g 2).mp ⟨by simp [hext], hk⟩
            simpa only [hext, Nat.reduceEqDiff, Bool.false_eq_true, ↓reduceIte] using henc
    have mkB {ph nn gg ng opR jj aa ow : ℕ}
        (h1 : ph ≤ 4) (h2 : nn ≤ n) (h3 : gg ≤ bound n) (h4 : ng ≤ bound n)
        (h5 : opR ≤ 3 * bound n + 3) (h6 : jj ≤ bound n) (h7 : aa ≤ bound n)
        (h8 : ow ≤ n + bound n) :
        BoundS n ⟨ph, nn, gg, ng, opR, jj, aa, ow⟩ :=
      ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    have hout_le : ((C n).outputs 0).toNat ≤ n + bound n :=
      (Nat.le_of_lt ((C n).outputs 0).toNat_lt).trans (Nat.add_le_add_left (hsz n) n)
    -- Phase 0: read `encUnary n` and emit `frame (encUnary n)`.
    have hphase0 : QueryMachine.Runs M (encUnary n) M.init
        ⟨1, n, 0, (C n).size, 0, 0, 0, ((C n).outputs 0).toNat⟩ (n + 1)
        (delimit (encUnary n)) (BoundS n) := by
      have hB0 : ∀ k ≤ n, BoundS n ⟨0, k, 0, 0, 0, 0, 0, 0⟩ := fun k hk =>
        mkB (by omega) hk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      have hpre : ∀ k ≤ n, QueryMachine.Runs M (encUnary n) M.init
          ⟨0, k, 0, 0, 0, 0, 0, 0⟩ k (doubled (List.replicate k true)) (BoundS n) := by
        intro k hk; induction k with
        | zero => exact QueryMachine.Runs.refl (hB0 0 (by omega))
        | succ k ih =>
          have hread : M.read (encUnary n) ⟨0, k, 0, 0, 0, 0, 0, 0⟩ = some true := by
            change (List.replicate n true)[k]? = some true
            rw [List.getElem?_replicate, ite_eq_left (by omega)]
          have hstep := QueryMachine.Runs.step (M := M) (w := encUnary n) (B := BoundS n)
            (s := ⟨0, k, 0, 0, 0, 0, 0, 0⟩) (s' := ⟨0, k + 1, 0, 0, 0, 0, 0, 0⟩) rfl
            (by rw [hread]; simp only [M, dclEmitMachine, Option.getD_some, ↓reduceIte])
            (hB0 k (by omega)) (hB0 (k + 1) hk)
          refine ((ih (by omega)).trans hstep).of_emit_eq ?_
          rw [hread]; simp only [M, dclEmitMachine, Option.getD_some, ↓reduceIte]
          rw [doubled_replicate_true, doubled_replicate_true, List.replicate_succ',
            List.flatten_append, List.flatten_singleton]
      have hread_end : M.read (encUnary n) ⟨0, n, 0, 0, 0, 0, 0, 0⟩ = none := by
        change (List.replicate n true)[n]? = none
        rw [List.getElem?_replicate, ite_eq_right (lt_irrefl n)]
      have hstep_end := QueryMachine.Runs.step (M := M) (w := encUnary n) (B := BoundS n)
        (s := ⟨0, n, 0, 0, 0, 0, 0, 0⟩)
        (s' := ⟨1, n, 0, (C n).size, 0, 0, 0, ((C n).outputs 0).toNat⟩) rfl
        (by rw [hread_end]
            simp only [M, dclEmitMachine, Option.getD_none, Bool.false_eq_true, ↓reduceIte,
              hnumG_eq, houtW_eq])
        (hB0 n le_rfl)
        (mkB (by omega) le_rfl (by omega) (hsz n) (by omega) (by omega) (by omega) hout_le)
      refine ((hpre n le_rfl).trans hstep_end).of_emit_eq ?_
      rw [hread_end]
      simp only [M, dclEmitMachine, Option.getD_none, Bool.false_eq_true, ↓reduceIte,
        encUnary_apply, delimit_eq_doubled]
    -- Phase 2 + Phase 3: emitting one gate `g < (C n).size`.
    have hgate_run (g : ℕ) (hg : g < (C n).size) :
        ∃ Tg, QueryMachine.Runs M (encUnary n)
          ⟨1, n, g, (C n).size, 0, 0, 0, ((C n).outputs 0).toNat⟩
          ⟨1, n, g + 1, (C n).size, 0, 0, 0, ((C n).outputs 0).toNat⟩
          Tg (doubled (delimit (Circuit.encGate encOp ((C n).program.lines ⟨g, hg⟩).code)))
          (BoundS n) := by
      set line := (C n).program.lines ⟨g, hg⟩
      set ar := σ.Arity line.op
      set outW := ((C n).outputs 0).toNat
      have har_b : ar ≤ bound n := har_le g hg
      have hgb : g + 1 ≤ bound n := Nat.succ_le_of_lt (lt_of_lt_of_le hg (hsz n))
      obtain ⟨hop_enc, hop_le⟩ := hopNum_eq g hg
      set opN :=
        if decDCL ⟨1, n, g, 0, 0⟩ then 0
        else if isExt then
          if decDCL ⟨1, n, g, 1, 0⟩ then 3 * ar + 1
          else if decDCL ⟨1, n, g, 2, 0⟩ then 3 * ar + 2
          else 3 * ar + 3
        else
          if decDCL ⟨1, n, g, 1, 0⟩ then 2 * ar + 1 else 2 * ar + 2
      have hBg : ∀ ph g' opR j' a', ph ≤ 4 → g' ≤ bound n → opR ≤ 3 * bound n + 3 →
          j' ≤ bound n → a' ≤ bound n → BoundS n ⟨ph, n, g', (C n).size, opR, j', a', outW⟩ :=
        fun _ _ _ _ _ h1 h3 h5 h6 h7 => mkB h1 le_rfl h3 (hsz n) h5 h6 h7 hout_le
      have h12 := QueryMachine.Runs.step (M := M) (w := encUnary n) (B := BoundS n)
        (s := ⟨1, n, g, (C n).size, 0, 0, 0, outW⟩)
        (s' := ⟨2, n, g, (C n).size, opN, 0, ar, outW⟩) rfl
        (by simp only [M, dclEmitMachine, Nat.one_ne_zero, ↓reduceIte, hg, harity_eq g hg,
          opN, ar, line])
        (hBg 1 g 0 0 0 (by omega) (by omega) (by omega) (by omega) (by omega))
        (hBg 2 g opN 0 ar (by omega) (by omega) hop_le (by omega) har_b)
      have he12 : M.emit (⟨1, n, g, (C n).size, 0, 0, 0, outW⟩,
          M.read (encUnary n) ⟨1, n, g, (C n).size, 0, 0, 0, outW⟩) = [] := by
        simp [M, dclEmitMachine, hg]
      have h2loop : ∀ k ≤ opN, QueryMachine.Runs M (encUnary n)
          ⟨2, n, g, (C n).size, k, 0, ar, outW⟩ ⟨2, n, g, (C n).size, 0, 0, ar, outW⟩
          k (doubled (doubled (doubled (List.replicate k true)))) (BoundS n) := by
        intro k hk; induction k with
        | zero => exact QueryMachine.Runs.refl (hBg 2 g 0 0 ar (by omega) (by omega) (by omega)
            (by omega) har_b)
        | succ k ih =>
          have hst := QueryMachine.Runs.step (M := M) (w := encUnary n) (B := BoundS n)
            (s := ⟨2, n, g, (C n).size, k + 1, 0, ar, outW⟩)
            (s' := ⟨2, n, g, (C n).size, k, 0, ar, outW⟩) rfl
            (by simp only [M, dclEmitMachine, Nat.reduceEqDiff, ↓reduceIte, Nat.zero_lt_succ,
              Nat.add_sub_cancel])
            (hBg 2 g (k + 1) 0 ar (by omega) (by omega) (by omega) (by omega) har_b)
            (hBg 2 g k 0 ar (by omega) (by omega) (by omega) (by omega) har_b)
          have hcomb := hst.trans (ih (by omega)); rw [Nat.add_comm 1 k] at hcomb
          refine hcomb.of_emit_eq ?_
          simp only [M, dclEmitMachine, Nat.reduceEqDiff, ↓reduceIte, Nat.zero_lt_succ]
          rw [doubled3_replicate_true, doubled3_replicate_true, List.replicate_succ,
            List.flatten_cons]
      have h23 := QueryMachine.Runs.step (M := M) (w := encUnary n) (B := BoundS n)
        (s := ⟨2, n, g, (C n).size, 0, 0, ar, outW⟩)
        (s' := ⟨3, n, g, (C n).size, 0, 0, ar, outW⟩) rfl
        (by simp only [M, dclEmitMachine, Nat.reduceEqDiff, ↓reduceIte, lt_irrefl])
        (hBg 2 g 0 0 ar (by omega) (by omega) (by omega) (by omega) har_b)
        (hBg 3 g 0 0 ar (by omega) (by omega) (by omega) (by omega) har_b)
      have he23 : M.emit (⟨2, n, g, (C n).size, 0, 0, ar, outW⟩,
          M.read (encUnary n) ⟨2, n, g, (C n).size, 0, 0, ar, outW⟩) =
          doubled (doubled [false]) := by simp [M, dclEmitMachine]
      have h3loop : ∀ m ≤ ar, QueryMachine.Runs M (encUnary n)
          ⟨3, n, g, (C n).size, 0, 0, ar, outW⟩ ⟨3, n, g, (C n).size, 0, m, ar, outW⟩
          m (doubled (doubled (encList encNat (line.code.2.take m)))) (BoundS n) := by
        intro m hm; induction m with
        | zero => exact QueryMachine.Runs.refl (hBg 3 g 0 0 ar (by omega) (by omega) (by omega)
            (by omega) har_b)
        | succ m ih =>
          have hm_lt : m < ar := by omega
          have hst := QueryMachine.Runs.step (M := M) (w := encUnary n) (B := BoundS n)
            (s := ⟨3, n, g, (C n).size, 0, m, ar, outW⟩)
            (s' := ⟨3, n, g, (C n).size, 0, m + 1, ar, outW⟩) rfl
            (by simp only [M, dclEmitMachine, Nat.reduceEqDiff, ↓reduceIte, hm_lt])
            (hBg 3 g 0 m ar (by omega) (by omega) (by omega) (by omega) har_b)
            (hBg 3 g 0 (m + 1) ar (by omega) (by omega) (by omega) (by omega) har_b)
          refine ((ih (by omega)).trans hst).of_emit_eq ?_
          simp only [M, dclEmitMachine, Nat.reduceEqDiff, ↓reduceIte, hm_lt]
          have hcw : (Cslib.findCode (fun v => decDCL ⟨2, n, g, m, v⟩) 0 (n + g)).getD 0 =
              (line.wires ⟨m, hm_lt⟩).toNat := by
            rw [hchild_eq g hg m]
            have hm_lt' : m < σ.Arity ((C n).program.lines ⟨g, hg⟩).op := hm_lt
            simp only [hm_lt', ↓reduceDIte, Option.getD_some]; rfl
          rw [hcw]
          have hlen_w : line.code.2.length = ar := by simp [Line.code, ar]
          have htake : line.code.2.take (m + 1) =
              line.code.2.take m ++ [(line.wires ⟨m, hm_lt⟩).toNat] := by
            have hget : line.code.2[m]'(by omega) = (line.wires ⟨m, hm_lt⟩).toNat := by
              change (List.ofFn fun idx => (line.wires idx).toNat)[m]'(by simp; omega) = _
              rw [List.getElem_ofFn]
            rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some, hget]
          rw [htake, encList_append, encList_cons, encList_nil, List.append_nil,
            doubled_append, doubled_append]
      have h31 := QueryMachine.Runs.step (M := M) (w := encUnary n) (B := BoundS n)
        (s := ⟨3, n, g, (C n).size, 0, ar, ar, outW⟩)
        (s' := ⟨1, n, g + 1, (C n).size, 0, 0, 0, outW⟩) rfl
        (by simp only [M, dclEmitMachine, Nat.reduceEqDiff, ↓reduceIte, lt_irrefl])
        (hBg 3 g 0 ar ar (by omega) (by omega) (by omega) har_b har_b)
        (hBg 1 (g + 1) 0 0 0 (by omega) hgb (by omega) (by omega) (by omega))
      have he31 : M.emit (⟨3, n, g, (C n).size, 0, ar, ar, outW⟩,
          M.read (encUnary n) ⟨3, n, g, (C n).size, 0, ar, ar, outW⟩) = doubled [false] := by
        simp [M, dclEmitMachine]
      refine ⟨_, ((((h12.of_emit_eq he12).trans (h2loop opN le_rfl)).trans
        (h23.of_emit_eq he23)).trans (h3loop ar le_rfl)).trans (h31.of_emit_eq he31) |>.of_emit_eq
          ?_⟩
      have hlen_w : line.code.2.length = ar := by simp [Line.code, ar]
      rw [List.take_of_length_le hlen_w.le]
      change [] ++ _ ++ _ ++ _ ++ _ = _
      rw [List.nil_append, Circuit.encGate, encProd_apply]
      change _ = doubled (delimit (delimit (encOp line.op) ++ encList encNat line.code.2))
      rw [hop_enc, encUnary_apply, delimit_eq_doubled, delimit_eq_doubled]
      simp only [doubled_append, List.append_assoc]
    have hgates : ∀ k ≤ (C n).size, ∃ T, QueryMachine.Runs M (encUnary n)
        ⟨1, n, 0, (C n).size, 0, 0, 0, ((C n).outputs 0).toNat⟩
        ⟨1, n, k, (C n).size, 0, 0, 0, ((C n).outputs 0).toNat⟩
        T (doubled (encList (Circuit.encGate encOp) ((C n).program.code.take k))) (BoundS n) := by
      intro k hk; induction k with
      | zero =>
        exact ⟨0, QueryMachine.Runs.refl
          (mkB (by omega) le_rfl (by omega) (hsz n) (by omega) (by omega) (by omega) hout_le)⟩
      | succ k ih =>
        obtain ⟨T₁, h₁⟩ := ih (by omega); obtain ⟨T₂, h₂⟩ := hgate_run k (by omega)
        refine ⟨T₁ + T₂, (h₁.trans h₂).of_emit_eq ?_⟩
        have hlen_p : (C n).program.code.length = (C n).size := Program.length_code _
        have htake : (C n).program.code.take (k + 1) =
            (C n).program.code.take k ++ [((C n).program.lines ⟨k, by omega⟩).code] := by
          rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]
          simp [Program.code_eq_ofFn_lines]
        rw [htake, encList_append, encList_cons, encList_nil, List.append_nil, doubled_append]
    obtain ⟨Tg, hgs⟩ := hgates (C n).size le_rfl
    have hfin_step := QueryMachine.Runs.step (M := M) (w := encUnary n) (B := BoundS n)
      (s := ⟨1, n, (C n).size, (C n).size, 0, 0, 0, ((C n).outputs 0).toNat⟩)
      (s' := ⟨4, n, (C n).size, (C n).size, 0, 0, 0, ((C n).outputs 0).toNat⟩) rfl
      (by simp only [M, dclEmitMachine, Nat.one_ne_zero, ↓reduceIte, lt_irrefl])
      (mkB (by omega) le_rfl (hsz n) (hsz n) (by omega) (by omega) (by omega) hout_le)
      (mkB (by omega) le_rfl (hsz n) (hsz n) (by omega) (by omega) (by omega) hout_le)
    have hefin : M.emit (⟨1, n, (C n).size, (C n).size, 0, 0, 0, ((C n).outputs 0).toNat⟩,
        M.read (encUnary n) ⟨1, n, (C n).size, (C n).size, 0, 0, 0, ((C n).outputs 0).toNat⟩) =
        [false] ++ delimit (encNat ((C n).outputs 0).toNat) := by simp [M, dclEmitMachine]
    refine ⟨_, ((hphase0.trans hgs).trans (hfin_step.of_emit_eq hefin)).of_emit_eq ?_⟩
    have hlen_p : (C n).program.code.length = (C n).size := Program.length_code _
    rw [List.take_of_length_le hlen_p.le]
    change _ = encProd encUnary (Circuit.encCode encOp) (n, (C n).code)
    rw [encProd_apply, Circuit.encCode, encProd_apply]
    simp only [Circuit.code, List.ofFn_succ, List.ofFn_zero, Fin.isValue, encList_cons,
      encList_nil, List.append_nil, delimit_eq_doubled, List.append_assoc]
  -- 3. Package into `QueryMachine.computableInLogSpace`.
  classical
  let time (n : ℕ) : ℕ := (hrun_ex n).choose
  have hrun (n : ℕ) := (hrun_ex n).choose_spec
  refine M.computableInLogSpace hquery hnext hemit hhalted hfinish time
    (fun n => by change M.halted (M.runFrom (encUnary n) M.init (time n)) = true
                 rw [(hrun n).run_eq]; rfl)
    (fun n t ht => (hrun n).not_halted t ht)
    (fun n => ((hrun n).output_eq rfl).symm) ?_
  let K_b : ℕ := Nat.size (3 * A + 4) + e + 2
  have hlen_bound (n m : ℕ) (hm : m ≤ 3 * bound n + n + 4) :
      (encNat m).length ≤ K_b * (Nat.log2 n + 1) := by
    rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le]
    have hn_pow : (n + 1) ^ e ≤ 2 ^ (e * (Nat.log2 n + 1)) := by
      rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left Nat.lt_log2_self e
    have hn_lt : n + 1 ≤ 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self
    have hpos : 1 ≤ (n + 1) ^ e := Nat.one_le_pow _ _ (Nat.succ_pos n)
    have hpos2 : 1 ≤ 2 ^ (e * (Nat.log2 n + 1)) := Nat.one_le_two_pow
    have hpos3 : 1 ≤ 2 ^ (Nat.log2 n + 1) := Nat.one_le_two_pow
    have hsz3 : 3 * A + 4 + 1 < 2 ^ Nat.size (3 * A + 4) * 2 ^ 1 := by
      have := Nat.lt_size_self (3 * A + 4)
      have : 1 ≤ 2 ^ Nat.size (3 * A + 4) := Nat.one_le_two_pow; omega
    have h1 : 3 * bound n + n + 4 < 2 ^ (K_b * (Nat.log2 n + 1)) :=
      calc 3 * bound n + n + 4
          ≤ (3 * A + 4) * (n + 1) ^ e + (n + 1) := by dsimp only [bound]; nlinarith
        _ ≤ (3 * A + 4) * (n + 1) ^ e * (n + 1) + (n + 1) :=
            Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (Nat.succ_pos n)) _
        _ ≤ (3 * A + 4) * (n + 1) ^ e * (n + 1) + (n + 1) ^ e * (n + 1) :=
            Nat.add_le_add_left (Nat.le_mul_of_pos_left _ hpos) _
        _ = (3 * A + 4 + 1) * ((n + 1) ^ e * (n + 1)) := by ring
        _ ≤ (3 * A + 4 + 1) * (2 ^ (e * (Nat.log2 n + 1)) * 2 ^ (Nat.log2 n + 1)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul hn_pow hn_lt)
        _ < (2 ^ Nat.size (3 * A + 4) * 2 ^ 1) *
              (2 ^ (e * (Nat.log2 n + 1)) * 2 ^ (Nat.log2 n + 1)) :=
            Nat.mul_lt_mul_of_pos_right hsz3 (Nat.mul_pos hpos2 hpos3)
        _ = 2 ^ (Nat.size (3 * A + 4) + 1 + e * (Nat.log2 n + 1) + (Nat.log2 n + 1)) := by
            simp only [pow_add]; ring
        _ ≤ 2 ^ (K_b * (Nat.log2 n + 1)) :=
            Nat.pow_le_pow_right (by norm_num) (by dsimp only [K_b]; nlinarith)
    omega
  refine ⟨16 * K_b + 16, fun n t ht => ?_⟩
  obtain ⟨hph, hn', hg', hnumG', hop', hj', har', hout'⟩ :
      BoundS n (M.run (encUnary n) t) := (hrun n).bound t ht
  have hlen_u : (encUnary n).length = n := by simp only [encUnary_apply, List.length_replicate]
  rw [hlen_u, encDCLEmitState_apply]; dsimp only [encDCLEmitStateFields]; simp only [length_encProd]
  have h1 := hlen_bound n _ (by omega : (M.run (encUnary n) t).phase ≤ 3 * bound n + n + 4)
  have h2 := hlen_bound n _ (by omega : (M.run (encUnary n) t).n ≤ 3 * bound n + n + 4)
  have h3 := hlen_bound n _ (by omega : (M.run (encUnary n) t).g ≤ 3 * bound n + n + 4)
  have h4 := hlen_bound n _ (by omega : (M.run (encUnary n) t).numG ≤ 3 * bound n + n + 4)
  have h5 := hlen_bound n _ (by omega : (M.run (encUnary n) t).opRem ≤ 3 * bound n + n + 4)
  have h6 := hlen_bound n _ (by omega : (M.run (encUnary n) t).j ≤ 3 * bound n + n + 4)
  have h7 := hlen_bound n _ (by omega : (M.run (encUnary n) t).ar ≤ 3 * bound n + n + 4)
  have h8 := hlen_bound n _ (by omega : (M.run (encUnary n) t).outW ≤ 3 * bound n + n + 4)
  nlinarith

/-- **`DLOGTIME`-uniform `ACⁱ ⊆ L`-uniform `ACⁱ`**. -/
theorem DLOGTIMEUniformAC_subset_LogspaceUniformAC (i : ℕ) :
    DLOGTIMEUniformAC i ⊆ LogspaceUniformAC i := by
  rintro L ⟨C, d, s, hs, hDCL, hC⟩
  obtain ⟨A, e, hAe⟩ := polynomiallyBounded_iff_le.mp hs
  have hk_spec (n g k : ℕ) :
      (k < (if false then 4 else 3) ∧
        MultiTapeTM.indicator (ac0DirectConnectionLanguage C) ⟨1, n, g, k, 0⟩ = true) ↔
        ∃ hg : g < (C n).size,
          let op := ((C n).program.lines ⟨g, hg⟩).op
          k < (if false then 4 else 3) ∧
          (Unbounded.encOp op = encUnary (if k = 0 then 0 else 2 * op.arity + k)) := by
    rw [indicator_eq_true_iff]
    simp only [Bool.false_eq_true, ↓reduceIte, ac0DirectConnectionLanguage, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hk, hg, hkn, -⟩
      refine ⟨hg, hk, ?_⟩
      cases hop : ((C n).program.lines ⟨g, hg⟩).op with
      | not =>
        have hk0 : k = 0 := by simpa [hop, AC0GateKind.ofOp, AC0GateKind.toNat] using hkn.symm
        subst hk0; rfl
      | and m =>
        have hk1 : k = 1 := by simpa [hop, AC0GateKind.ofOp, AC0GateKind.toNat] using hkn.symm
        subst hk1; rfl
      | or m =>
        have hk2 : k = 2 := by simpa [hop, AC0GateKind.ofOp, AC0GateKind.toNat] using hkn.symm
        subst hk2; rfl
    · rintro ⟨hg, hk, henc⟩
      refine ⟨hk, hg, ?_, trivial⟩
      have hnat : ((C n).program.lines ⟨g, hg⟩).op.toNat =
          if k = 0 then 0 else 2 * ((C n).program.lines ⟨g, hg⟩).op.arity + k :=
        encUnary.injective henc
      cases hop : ((C n).program.lines ⟨g, hg⟩).op <;>
        (simp only [hop, Unbounded.Op.toNat, Unbounded.Op.arity] at hnat
         have : k = (AC0GateKind.ofOp ((C n).program.lines ⟨g, hg⟩).op).toNat := by
           simp only [hop, AC0GateKind.ofOp, AC0GateKind.toNat]; split_ifs at hnat <;> omega
         simpa [hop] using this.symm)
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

private theorem extDCL_kind_spec (C : ∀ n, Circuit Unbounded.extSignature n 1) (n g k : ℕ) :
    (k < (if true then 4 else 3) ∧
      MultiTapeTM.indicator (directConnectionLanguage C) ⟨1, n, g, k, 0⟩ = true) ↔
      ∃ hg : g < (C n).size,
        let op := ((C n).program.lines ⟨g, hg⟩).op
        k < (if true then 4 else 3) ∧
        (Unbounded.encExtOp op =
          encUnary (if k = 0 then 0 else if true then 3 * Unbounded.extSignature.Arity op + k
            else 2 * Unbounded.extSignature.Arity op + k)) := by
  rw [indicator_eq_true_iff]
  simp only [↓reduceIte, directConnectionLanguage, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hk, hg, hkn, -⟩
    refine ⟨hg, hk, ?_⟩
    rcases hop : ((C n).program.lines ⟨g, hg⟩).op with (_ | m | m) | m <;>
      (have hk' : k = (TC0GateKind.ofExtOp ((C n).program.lines ⟨g, hg⟩).op).toNat := hkn.symm
       simp only [hop, TC0GateKind.ofExtOp, TC0GateKind.toNat] at hk'; subst hk'; rfl)
  · rintro ⟨hg, hk, henc⟩
    refine ⟨hk, hg, ?_, trivial⟩
    have hnat : ((C n).program.lines ⟨g, hg⟩).op.toNat =
        if k = 0 then 0 else 3 * ((C n).program.lines ⟨g, hg⟩).op.arity + k :=
      encUnary.injective henc
    rcases hop : ((C n).program.lines ⟨g, hg⟩).op with (_ | m | m) | m <;>
      (simp only [hop, Unbounded.ExtOp.toNat, Unbounded.ExtOp.arity, Unbounded.Op.arity] at hnat
       have : k = (TC0GateKind.ofExtOp ((C n).program.lines ⟨g, hg⟩).op).toNat := by
         simp only [hop, TC0GateKind.ofExtOp, TC0GateKind.toNat]; split_ifs at hnat <;> omega
       simpa [hop] using this.symm)

private theorem extDCL_kind_ex (C : ∀ n, Circuit Unbounded.extSignature n 1) (n g : ℕ)
    (hg : g < (C n).size) :
    ∃ k < (if true then 4 else 3),
      MultiTapeTM.indicator (directConnectionLanguage C) ⟨1, n, g, k, 0⟩ = true := by
  refine ⟨(TC0GateKind.ofExtOp ((C n).program.lines ⟨g, hg⟩).op).toNat, ?_, ?_⟩
  · rcases ((C n).program.lines ⟨g, hg⟩).op with (_ | m | m) | m <;>
      simp [TC0GateKind.ofExtOp, TC0GateKind.toNat]
  · rw [indicator_eq_true_iff]
    change ∃ hg' : g < (C n).size,
      (TC0GateKind.ofExtOp ((C n).program.lines ⟨g, hg'⟩).op).toNat =
        (TC0GateKind.ofExtOp ((C n).program.lines ⟨g, hg⟩).op).toNat ∧ 0 = 0
    exact ⟨hg, rfl, rfl⟩

private theorem extDCL_out_spec (C : ∀ n, Circuit Unbounded.extSignature n 1) (n w : ℕ) :
    MultiTapeTM.indicator (directConnectionLanguage C) ⟨0, n, w, 0, 0⟩ = true ↔
      w = ((C n).outputs 0).toNat := by
  rw [indicator_eq_true_iff]
  simp [directConnectionLanguage]

private theorem extDCL_wire_spec (C : ∀ n, Circuit Unbounded.extSignature n 1) (n g j v : ℕ) :
    MultiTapeTM.indicator (directConnectionLanguage C) ⟨2, n, g, j, v⟩ = true ↔
      ∃ (hg : g < (C n).size)
        (hj : j < Unbounded.extSignature.Arity ((C n).program.lines ⟨g, hg⟩).op),
        (((C n).program.lines ⟨g, hg⟩).wires ⟨j, hj⟩).toNat = v := by
  rw [indicator_eq_true_iff]
  simp only [directConnectionLanguage, Set.mem_ofPred_eq]

private theorem computableInLogSpace_of_extDCL (C : ∀ n, Circuit Unbounded.extSignature n 1)
    {s : ℕ → ℕ} (hs : PolynomiallyBounded s)
    (hDCL : directConnectionLanguage C ∈ Complexity.DTIME encTC0DCLQuery id)
    (hsz : ∀ n, (C n).size ≤ s n) (hfan : ∀ n, (C n).FanInAtMost (s n)) :
    ComputableInLogSpace (fun n => (⟨n, C n⟩ : Σ n, Circuit Unbounded.extSignature n 1))
      encUnary (Unbounded.encExtCircuit 1) := by
  obtain ⟨A, e, hAe⟩ := polynomiallyBounded_iff_le.mp hs
  exact computableInLogSpace_of_dcl (σ := Unbounded.extSignature) Unbounded.encExtOp true C
    (MultiTapeTM.indicator (directConnectionLanguage C)) A e
    (computableInSpace_of_mem_DTIME_id hDCL)
    (fun n => (hsz n).trans (hAe n))
    (fun n => Circuit.FanInAtMost.mono (hfan n) (hAe n))
    (extDCL_out_spec C)
    (extDCL_kind_spec C)
    (extDCL_kind_ex C)
    (extDCL_wire_spec C)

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

