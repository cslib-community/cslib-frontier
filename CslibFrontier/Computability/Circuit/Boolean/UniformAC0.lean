/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.AC0
public import CslibFrontier.Computability.Circuit.Boolean.DepthClasses
public import CslibFrontier.Computability.Circuit.Boolean.Majority
public import CslibFrontier.Computability.Complexity.Classes.LogarithmicTimeHierarchy
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.Classes.PP.AllenderTC0
public import CslibFrontier.Computability.Complexity.Classes.Time
public import CslibFrontier.Computability.Circuit.MapOp
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.Bounds
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Words
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Computability.Complexity.Classes.P.Countable
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BitString.Cut
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.Linear
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Ring

/-!
# `DLOGTIME`-uniform `AC⁰`, `LH ⊆ DLOGTIME-uniform AC⁰`, and strict separations

This module defines Barrington–Immerman–Straubing `DLOGTIME`-uniform `AC⁰`
(`Cslib.Circuits.Boolean.DLOGTIMEUniformAC0`) over the library's canonical unbounded-fan-in
Boolean basis `Unbounded.signature` and binary direct connection language encoding
`encTC0DCLQuery` [BarringtonImmermanStraubing1990], [Vollmer1999, Definition 4.28], establishes its
structural inclusions into `AC0`, `DLOGTIMEUniformTC0`, `NC 1`, and `P`, proves the descriptive
complexity inclusion `LH ⊆ DLOGTIMEUniformAC0` (`FO(≤, BIT)` on binary words) [Immerman1999,
Theorem 5.30], and derives unconditional non-membership and strict separation results.

## Proof outline

1. **Basis embedding into `DLOGTIMEUniformTC0`** (`DLOGTIMEUniformAC0_subset_DLOGTIMEUniformTC0`):
   translating an `Unbounded.signature` circuit family along `Unbounded.toExt` preserves circuit
   semantics, size, depth, fan-in, and the binary direct connection language verbatim because
   `AC0GateKind.toNat` aligns codes `0 = not`, `1 = and`, `2 = or` with `TC0GateKind.toNat`.
2. **Polynomial-time evaluation** (`DLOGTIMEUniformAC0_subset_P`):
   since `Program` lines are topologically ordered (`Program.lt_of_lines_wires_eq_gate`), a single
   polynomial-time bottom-up `List.foldl` evaluates all gates `g < B(n)` by querying the `DTIME id`
   (hence `P`) direct connection decider over slots `j < B(n)` and wires `u < n + B(n)`.
3. **`LH ⊆ DLOGTIMEUniformAC0`** (`LH_subset_DLOGTIMEUniformAC0`):
   every ordered first-order sentence `φ` over `language (wordLanguage Bool)` is compiled in
   post-order into a fixed flat table of `M` nodes of maximum bound-variable arity `K`. For
   `n ≥ 2`, letting `w := Nat.size n` (so `n < 2 ^ w ≤ 2 * n`), gate index
   `g = id * 2 ^ (K * w) + ∑_{r < K} v_r * 2 ^ (r * w)` puts the post-order node index `id < M` in
   the high bits above the `K` fixed-width `w`-bit variable slots, making topological order
   (`childGate < parentGate`), depth `≤ M`, polynomial size `M * 2 ^ (K * w)`, and fan-in `≤ n + 2`
   automatic. Because all coordinate extractions (`g / 2 ^ (r * w) % 2 ^ w`), shifts
   (`x * 2 ^ (r * w)`), comparisons (`=`, `<`, `≤`), and `Nat.testBit` run in strict linear time
   `ComputableInDegree ... 1 1` (binary `Nat.testBit` checks `b < |a.bits|` via `lengthNat` before
   converting `b` to unary on the `b < |a.bits|` branch), the direct connection language lies in
   `DTIME encTC0DCLQuery id`. Finite lengths `n = 0, 1` are handled by 1-gate circuits.
4. **Unconditional non-membership & strict separations**:
   `parity_notMem_AC0` and `majority_notMem_AC0` transfer immediately to `DLOGTIMEUniformAC0`,
   pairing with `majority_mem_DLOGTIMEUniformTC0` to separate
   `DLOGTIMEUniformAC0 ⊂ DLOGTIMEUniformTC0`; countability of `P` (`countable_P`) against the
   uncountably many unary-slice languages in `AC0` yields `DLOGTIMEUniformAC0 ⊂ AC0`.

## Main definitions

* `Cslib.Circuits.Boolean.AC0GateKind`, `AC0GateKind.ofOp`, `AC0GateKind.toNat`: gate tags in
  `Unbounded.signature` aligned with `TC0GateKind`.
* `Cslib.Circuits.Boolean.ac0DirectConnectionLanguage`: binary direct connection language for
  single-output `Unbounded.signature` circuit families.
* `Cslib.Circuits.Boolean.DLOGTIMEUniformAC0`: `DLOGTIME`-uniform `AC⁰`.

## Main results

* `Cslib.Circuits.Boolean.DLOGTIMEUniformAC0_subset_AC0`,
  `Cslib.Circuits.Boolean.DLOGTIMEUniformAC0_subset_DLOGTIMEUniformTC0`,
  `Cslib.Circuits.Boolean.DLOGTIMEUniformAC0_subset_NC_one`,
  `Cslib.Circuits.Boolean.DLOGTIMEUniformAC0_subset_P`: structural inclusions.
* `Cslib.Circuits.Boolean.LH_subset_DLOGTIMEUniformAC0`: Barrington–Immerman–Straubing inclusion
  `LH ⊆ DLOGTIMEUniformAC0`.
* `Cslib.Circuits.Boolean.parity_notMem_DLOGTIMEUniformAC0`,
  `Cslib.Circuits.Boolean.majority_notMem_DLOGTIMEUniformAC0`: unconditional lower bounds.
* `Cslib.Circuits.Boolean.DLOGTIMEUniformAC0_ssubset_DLOGTIMEUniformTC0`,
  `Cslib.Circuits.Boolean.DLOGTIMEUniformAC0_ssubset_AC0`: strict separations.

## References

* [D. A. M. Barrington, N. Immerman, H. Straubing, *On Uniformity within NC¹*]
  [BarringtonImmermanStraubing1990]
* [N. Immerman, *Descriptive Complexity*, Theorem 5.30][Immerman1999]
* [H. Vollmer, *Introduction to Circuit Complexity*, Definition 4.28][Vollmer1999]
* [E. Allender, *The Permanent Requires Large Uniform Threshold Circuits*][Allender1999]
* [J. Håstad, *Almost optimal lower bounds for small depth circuits*][Hastad1986]
* [M. Furst, J. B. Saxe, M. Sipser, *Parity, circuits, and the polynomial-time hierarchy*]
  [FurstSaxeSipser1984]
-/

public section

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Finset
open _root_.Turing _root_.Turing.MultiTapeTM
open ComputableInDegree (boolAnd boolOr)
open FirstOrder Language

namespace Cslib.Circuits.Boolean

/-! ### `DLOGTIME`-uniform `AC⁰` definitions and basic inclusions -/

/-- Gate operation tag in the unbounded-fan-in `AC⁰` basis `Unbounded.signature`. -/
inductive AC0GateKind where
  /-- Unary negation gate (`Unbounded.Op.not`). -/
  | not
  /-- Unbounded-fan-in conjunction gate (`Unbounded.Op.and m`). -/
  | and
  /-- Unbounded-fan-in disjunction gate (`Unbounded.Op.or m`). -/
  | or
  deriving DecidableEq, Repr

/-- Extract the `AC0GateKind` of an unbounded-fan-in gate operation. -/
@[expose] def AC0GateKind.ofOp : Unbounded.Op → AC0GateKind
  | .not => .not
  | .and _ => .and
  | .or _ => .or

/-- Natural code of an `AC0GateKind`: `0` = `not`, `1` = `and`, `2` = `or`, matching
`TC0GateKind.toNat`. -/
@[expose] def AC0GateKind.toNat : AC0GateKind → ℕ
  | .not => 0
  | .and => 1
  | .or => 2

/-- Direct connection language for single-output `Unbounded.signature` circuit families, reusing
`TC0DCLQuery` (`not` = 0, `and` = 1, `or` = 2) so inclusions into `DLOGTIMEUniformTC0` keep the
same binary query encoding [BarringtonImmermanStraubing1990], [Vollmer1999, Definition 4.28]. -/
@[expose] def ac0DirectConnectionLanguage (C : ∀ n, Circuit Unbounded.signature n 1) :
    Set TC0DCLQuery :=
  {q | match q.tag with
    | 0 => q.arg0 = ((C q.inputLen).outputs 0).toNat ∧ q.arg1 = 0 ∧ q.arg2 = 0
    | 1 => ∃ hg : q.arg0 < (C q.inputLen).size,
        (AC0GateKind.ofOp ((C q.inputLen).program.lines ⟨q.arg0, hg⟩).op).toNat = q.arg1 ∧
        q.arg2 = 0
    | 2 => ∃ (hg : q.arg0 < (C q.inputLen).size)
        (hj : q.arg1 < ((C q.inputLen).program.lines ⟨q.arg0, hg⟩).op.arity),
        (((C q.inputLen).program.lines ⟨q.arg0, hg⟩).wires ⟨q.arg1, hj⟩).toNat = q.arg2
    | _ => False}

/-- **`DLOGTIME`-uniform `AC⁰`** [BarringtonImmermanStraubing1990], [Vollmer1999, Definition 4.28]:
constant-depth, polynomial-size/fan-in single-output `Unbounded.signature` circuit families whose
binary direct connection language lies in `Complexity.DTIME encTC0DCLQuery id`. -/
@[expose] def DLOGTIMEUniformAC0 : Set (Language Bool) :=
  {L | ∃ (C : ∀ n, Circuit Unbounded.signature n 1) (d : ℕ) (s : ℕ → ℕ),
    PolynomiallyBounded s ∧
    ac0DirectConnectionLanguage C ∈ Complexity.DTIME encTC0DCLQuery id ∧
    ∀ n, (C n).Computes Unbounded.interpretation (single (L.slice n)) ∧
      (C n).depth ≤ d ∧ (C n).size ≤ s n ∧ (C n).FanInAtMost (s n)}

/-- **`DLOGTIME`-uniform `AC⁰ ⊆ AC⁰`**. -/
theorem DLOGTIMEUniformAC0_subset_AC0 : DLOGTIMEUniformAC0 ⊆ AC0 := by
  rintro L ⟨C, d, s, hs, -, hC⟩
  exact ConstDepth.mem_iff.mpr ⟨d, s, hs, fun n =>
    ⟨C n, (hC n).1, (hC n).2.1, (hC n).2.2.1⟩⟩

theorem program_lines_mapOp {σ τ : Signature} (φ : σ.Hom τ) {n g : ℕ}
    (p : Program σ n g) (k : Fin g) :
    (p.mapOp φ).lines k = (p.lines k).mapOp φ := by
  induction p with
  | empty => exact k.elim0
  | gate p line ih =>
    induction k using Fin.lastCases with
    | last =>
      rw [Program.mapOp_gate, Program.lines_gate_last, Program.lines_gate_last]
      rfl
    | cast k =>
      rw [Program.mapOp_gate, Program.lines_gate_castSucc, Program.lines_gate_castSucc, ih k]
      rfl

private theorem exists_wires_mapOp_toExt {n g : ℕ} (p : Program Unbounded.signature n g)
    (k : Fin g) (j v : ℕ) :
    (∃ hj : j < ((p.mapOp Unbounded.toExt).lines k).op.arity,
      (((p.mapOp Unbounded.toExt).lines k).wires ⟨j, hj⟩).toNat = v) ↔
    (∃ hj : j < (p.lines k).op.arity, ((p.lines k).wires ⟨j, hj⟩).toNat = v) := by
  have h := program_lines_mapOp Unbounded.toExt p k
  revert h
  generalize (p.mapOp Unbounded.toExt).lines k = L
  rintro rfl
  rfl

theorem directConnectionLanguage_mapOp_toExt
    (C : ∀ n, Circuit Unbounded.signature n 1) :
    directConnectionLanguage (fun n => (C n).mapOp Unbounded.toExt) =
      ac0DirectConnectionLanguage C := by
  ext q
  simp only [directConnectionLanguage, ac0DirectConnectionLanguage, Set.mem_ofPred_eq]
  rcases q with ⟨tag, n, a0, a1, a2⟩
  match tag with
  | 0 =>
    simp only [Circuit.mapOp_outputs]
    exact Iff.rfl
  | 1 =>
    simp only [Circuit.size_mapOp, Circuit.mapOp_program, program_lines_mapOp, Line.mapOp_op]
    refine exists_congr fun hg => ?_
    cases ((C n).program.lines ⟨a0, hg⟩).op <;> rfl
  | 2 =>
    simp only [Circuit.size_mapOp, Circuit.mapOp_program]
    exact exists_congr fun hg => exists_wires_mapOp_toExt (C n).program ⟨a0, hg⟩ a1 a2
  | tag + 3 =>
    exact Iff.rfl

/-- **`DLOGTIME`-uniform `AC⁰ ⊆ DLOGTIME`-uniform `TC⁰`**: embedding `Unbounded.signature` into
`Unbounded.extSignature` via `Unbounded.toExt` preserves the binary direct connection language
verbatim. -/
theorem DLOGTIMEUniformAC0_subset_DLOGTIMEUniformTC0 :
    DLOGTIMEUniformAC0 ⊆ DLOGTIMEUniformTC0 := by
  rintro L ⟨C, d, s, hs, hDCL, hC⟩
  refine ⟨fun n => (C n).mapOp Unbounded.toExt, d, s, hs, ?_, fun n => ?_⟩
  · rwa [directConnectionLanguage_mapOp_toExt]
  · refine ⟨(hC n).1.mapOp, ?_, ?_, ?_⟩
    · simpa only [Circuit.depth_mapOp] using (hC n).2.1
    · simpa only [Circuit.size_mapOp] using (hC n).2.2.1
    · simpa only [Circuit.fanInAtMost_mapOp] using (hC n).2.2.2

/-- **`DLOGTIME`-uniform `AC⁰ ⊆ NC¹`**. -/
theorem DLOGTIMEUniformAC0_subset_NC_one : DLOGTIMEUniformAC0 ⊆ NC 1 :=
  DLOGTIMEUniformAC0_subset_DLOGTIMEUniformTC0.trans DLOGTIMEUniformTC0_subset_NC_one

/-- **Parity is not in `DLOGTIME`-uniform `AC⁰`** [Hastad1986], [FurstSaxeSipser1984]. -/
theorem parity_notMem_DLOGTIMEUniformAC0 : Language.ofSlices parity ∉ DLOGTIMEUniformAC0 :=
  fun h => parity_notMem_AC0 (DLOGTIMEUniformAC0_subset_AC0 h)

/-- **Majority is not in `DLOGTIME`-uniform `AC⁰`** [FurstSaxeSipser1984]. -/
theorem majority_notMem_DLOGTIMEUniformAC0 : Language.ofSlices majority ∉ DLOGTIMEUniformAC0 :=
  fun h => majority_notMem_AC0 (DLOGTIMEUniformAC0_subset_AC0 h)

/-- **`DLOGTIME`-uniform `AC⁰ ⊂ DLOGTIME`-uniform `TC⁰`**: witnessed unconditionally by
`Language.ofSlices majority`. -/
theorem DLOGTIMEUniformAC0_ssubset_DLOGTIMEUniformTC0 :
    DLOGTIMEUniformAC0 ⊂ DLOGTIMEUniformTC0 :=
  (Set.ssubset_iff_of_subset DLOGTIMEUniformAC0_subset_DLOGTIMEUniformTC0).2
    ⟨Language.ofSlices majority, majority_mem_DLOGTIMEUniformTC0,
      majority_notMem_DLOGTIMEUniformAC0⟩

/-! ### Polynomial-time evaluation: `DLOGTIMEUniformAC0 ⊆ P` and `⊂ AC0` -/

private theorem mem_P_of_mem_DTIME_id {α : Type} {enc : α ↪ List Bool} {A : Set α}
    (hA : A ∈ Complexity.DTIME enc id) : A ∈ Complexity.P enc := by
  refine Complexity.mem_P_iff_exists_mem_DTIME.mpr ⟨1, ?_⟩
  exact Complexity.DTIME_mono (fun n => by simp only [id_eq, pow_one, le_rfl]) hA

/-- One bottom-up gate evaluation step for an `AC⁰` circuit given its DCL decider `decDCL` and
the polynomial gate/fan-in bound `B` on input length `n`. -/
private def evalGateStep (decDCL : TC0DCLQuery → Bool) (n B : ℕ) (vals : List Bool) (g : ℕ) :
    List Bool :=
  let bit :=
    if decDCL ⟨1, n, g, 0, 0⟩ then
      !(List.range (n + B)).any fun u => decDCL ⟨2, n, g, 0, u⟩ && vals.getD u false
    else if decDCL ⟨1, n, g, 1, 0⟩ then
      (List.range B).all fun j =>
        (List.range (n + B)).all fun u => !decDCL ⟨2, n, g, j, u⟩ || vals.getD u false
    else if decDCL ⟨1, n, g, 2, 0⟩ then
      (List.range B).any fun j =>
        (List.range (n + B)).any fun u => decDCL ⟨2, n, g, j, u⟩ && vals.getD u false
    else false
  vals ++ [bit]

private theorem length_foldl_evalGateStep (decDCL : TC0DCLQuery → Bool) (n B : ℕ)
    (l : List ℕ) (vals : List Bool) :
    (l.foldl (evalGateStep decDCL n B) vals).length = vals.length + l.length := by
  induction l generalizing vals with
  | nil => simp only [List.foldl_nil, List.length_nil, Nat.add_zero]
  | cons g l ih =>
    simp only [List.foldl_cons, ih, evalGateStep, List.length_append, List.length_cons,
      List.length_nil]
    omega

private theorem evalGateStep_correct (C : ∀ n, Circuit Unbounded.signature n 1) {n B : ℕ}
    (hfan : (C n).FanInAtMost B)
    (decDCL : TC0DCLQuery → Bool)
    (hdec : ∀ q, q ∈ ac0DirectConnectionLanguage C ↔ decDCL q = true)
    (x : List Bool) (hx : x.length = n) :
    ∀ k ≤ B,
      let vals := (List.range k).foldl (evalGateStep decDCL n B) x
      vals.length = n + k ∧
      ∀ (w : Wire n (C n).size), w.toNat < n + k →
        vals.getD w.toNat false =
          (C n).program.trace Unbounded.interpretation (BitString.ofList n x) w := by
  intro k hk
  induction k with
  | zero =>
    refine ⟨by simp only [List.range_zero, List.foldl_nil, hx, Nat.add_zero], fun w hw => ?_⟩
    cases w with
    | input i =>
      simp only [List.range_zero, List.foldl_nil, Wire.toNat_input, Program.trace_input,
        BitString.ofList]
    | gate g =>
      simp only [Wire.toNat_gate] at hw
      omega
  | succ k ih =>
    obtain ⟨hlen, hvals⟩ := ih (Nat.le_of_succ_le hk)
    set prev := (List.range k).foldl (evalGateStep decDCL n B) x
    have hfold : (List.range (k + 1)).foldl (evalGateStep decDCL n B) x =
        evalGateStep decDCL n B prev k := by
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hfold]
    refine ⟨by simp only [evalGateStep, List.length_append, List.length_cons, List.length_nil,
        hlen]; omega,
      fun w hw => ?_⟩
    by_cases hlt : w.toNat < n + k
    · have hprev : (evalGateStep decDCL n B prev k).getD w.toNat false =
          prev.getD w.toNat false := by
        simp only [evalGateStep, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by omega : w.toNat < prev.length)]
      rw [hprev]
      exact hvals w hlt
    · have heq : w.toNat = n + k := by omega
      cases w with
      | input i =>
        have := i.isLt
        simp only [Wire.toNat_input] at heq
        omega
      | gate g =>
        simp only [Wire.toNat_gate] at heq
        rcases g with ⟨gv, hgv⟩
        dsimp only at heq
        have hgk : gv = k := by omega
        subst hgk
        have hbit : (evalGateStep decDCL n B prev gv).getD (n + gv) false =
            (if decDCL ⟨1, n, gv, 0, 0⟩ then
              !(List.range (n + B)).any fun u => decDCL ⟨2, n, gv, 0, u⟩ && prev.getD u false
            else if decDCL ⟨1, n, gv, 1, 0⟩ then
              (List.range B).all fun j =>
                (List.range (n + B)).all fun u => !decDCL ⟨2, n, gv, j, u⟩ || prev.getD u false
            else if decDCL ⟨1, n, gv, 2, 0⟩ then
              (List.range B).any fun j =>
                (List.range (n + B)).any fun u => decDCL ⟨2, n, gv, j, u⟩ && prev.getD u false
            else false) := by
          simp only [evalGateStep, List.getD_eq_getElem?_getD,
            List.getElem?_append_right (by omega : prev.length ≤ n + gv),
            show n + gv - prev.length = 0 by omega, List.getElem?_cons_zero, Option.getD_some]
        rw [Wire.toNat_gate, hbit, Program.trace_gate]
        have hkind (code : ℕ) : decDCL ⟨1, n, gv, code, 0⟩ = true ↔
            (AC0GateKind.ofOp ((C n).program.lines ⟨gv, hgv⟩).op).toNat = code := by
          rw [← hdec]
          simp only [ac0DirectConnectionLanguage, Set.mem_ofPred_eq, and_true]
          exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hgv, h⟩⟩
        have hedge (j u : ℕ) : decDCL ⟨2, n, gv, j, u⟩ = true ↔
            ∃ hj : j < ((C n).program.lines ⟨gv, hgv⟩).op.arity,
              (((C n).program.lines ⟨gv, hgv⟩).wires ⟨j, hj⟩).toNat = u := by
          rw [← hdec]
          simp only [ac0DirectConnectionLanguage, Set.mem_ofPred_eq]
          exact ⟨fun ⟨_, hj', hw'⟩ => ⟨hj', hw'⟩, fun ⟨hj', hw'⟩ => ⟨hgv, hj', hw'⟩⟩
        have hwire_lt (a : Fin ((C n).program.lines ⟨gv, hgv⟩).op.arity) :
            (((C n).program.lines ⟨gv, hgv⟩).wires a).toNat < n + gv := by
          cases hwa : ((C n).program.lines ⟨gv, hgv⟩).wires a with
          | input i =>
            simp only [Wire.toNat_input]
            omega
          | gate j =>
            have hjl : j.val < gv := (C n).program.lt_of_lines_wires_eq_gate ⟨gv, hgv⟩ a j hwa
            simp only [Wire.toNat_gate]
            omega
        have hwire_val (a : Fin ((C n).program.lines ⟨gv, hgv⟩).op.arity) :
            prev.getD (((C n).program.lines ⟨gv, hgv⟩).wires a).toNat false =
              (C n).program.trace Unbounded.interpretation (BitString.ofList n x)
                (((C n).program.lines ⟨gv, hgv⟩).wires a) :=
          hvals (((C n).program.lines ⟨gv, hgv⟩).wires a) (hwire_lt a)
        have harity_le : ((C n).program.lines ⟨gv, hgv⟩).op.arity ≤ B :=
          Program.fanInAtMost_iff.mp hfan ⟨gv, hgv⟩
        revert hkind hedge hwire_lt hwire_val harity_le
        generalize (C n).program.lines ⟨gv, hgv⟩ = line
        rcases line with ⟨op, wires⟩
        intro hkind hedge hwire_lt hwire_val harity_le
        dsimp only at hkind hedge hwire_lt hwire_val harity_le ⊢
        cases op with
        | not =>
          have h0 : decDCL ⟨1, n, gv, 0, 0⟩ = true := (hkind 0).mpr rfl
          simp only [h0, ↓reduceIte, Unbounded.interpretation_not]
          congr 1
          rw [Bool.eq_iff_iff, List.any_eq_true]
          constructor
          · rintro ⟨u, -, hu⟩
            simp only [Bool.and_eq_true] at hu
            obtain ⟨hj, rfl⟩ := (hedge 0 u).mp hu.1
            have h0eq : (⟨0, hj⟩ : Fin 1) = 0 := rfl
            rw [h0eq] at hu
            rw [← hwire_val 0]
            exact hu.2
          · intro ht
            refine ⟨(wires 0).toNat, List.mem_range.mpr (by have := hwire_lt 0; omega), ?_⟩
            rw [Bool.and_eq_true]
            exact ⟨(hedge 0 _).mpr ⟨Nat.zero_lt_one, rfl⟩, (hwire_val 0).trans ht⟩
        | and m =>
          have h0 : decDCL ⟨1, n, gv, 0, 0⟩ = false := Bool.eq_false_iff.mpr fun h => by
            have := (hkind 0).mp h; simp only [AC0GateKind.ofOp, AC0GateKind.toNat] at this; omega
          have h1 : decDCL ⟨1, n, gv, 1, 0⟩ = true := (hkind 1).mpr rfl
          simp only [h0, h1, Bool.false_eq_true, ↓reduceIte, Unbounded.interpretation_and]
          rw [Bool.eq_iff_iff, decide_eq_true_eq, List.all_eq_true]
          constructor
          · intro hall a
            have hjB : a.val < B := lt_of_lt_of_le a.isLt harity_le
            have huB : (wires a).toNat < n + B := by have := hwire_lt a; omega
            have hinner := List.all_eq_true.mp (hall a.val (List.mem_range.mpr hjB))
              (wires a).toNat (List.mem_range.mpr huB)
            simp only [Bool.or_eq_true, Bool.not_eq_true'] at hinner
            have he := (hedge a.val (wires a).toNat).mpr ⟨a.isLt, rfl⟩
            rcases hinner with hne | hval
            · rw [he] at hne; exact absurd hne (by decide)
            · exact (hwire_val a).symm.trans hval
          · intro hall j _
            rw [List.all_eq_true]
            intro u _
            simp only [Bool.or_eq_true, Bool.not_eq_true']
            by_cases he : decDCL ⟨2, n, gv, j, u⟩ = true
            · obtain ⟨hj', rfl⟩ := (hedge j u).mp he
              exact Or.inr ((hwire_val ⟨j, hj'⟩).trans (hall ⟨j, hj'⟩))
            · exact Or.inl (Bool.eq_false_iff.mpr he)
        | or m =>
          have h0 : decDCL ⟨1, n, gv, 0, 0⟩ = false := Bool.eq_false_iff.mpr fun h => by
            have := (hkind 0).mp h; simp only [AC0GateKind.ofOp, AC0GateKind.toNat] at this; omega
          have h1 : decDCL ⟨1, n, gv, 1, 0⟩ = false := Bool.eq_false_iff.mpr fun h => by
            have := (hkind 1).mp h; simp only [AC0GateKind.ofOp, AC0GateKind.toNat] at this; omega
          have h2 : decDCL ⟨1, n, gv, 2, 0⟩ = true := (hkind 2).mpr rfl
          simp only [h0, h1, h2, Bool.false_eq_true, ↓reduceIte, Unbounded.interpretation_or]
          rw [Bool.eq_iff_iff, decide_eq_true_eq, List.any_eq_true]
          constructor
          · rintro ⟨j, -, hj⟩
            obtain ⟨u, -, hu⟩ := List.any_eq_true.mp hj
            simp only [Bool.and_eq_true] at hu
            obtain ⟨hj', rfl⟩ := (hedge j u).mp hu.1
            exact ⟨⟨j, hj'⟩, (hwire_val ⟨j, hj'⟩).symm.trans hu.2⟩
          · rintro ⟨a, ha⟩
            have hjB : a.val < B := lt_of_lt_of_le a.isLt harity_le
            have huB : (wires a).toNat < n + B := by have := hwire_lt a; omega
            refine ⟨a.val, List.mem_range.mpr hjB, List.any_eq_true.mpr
              ⟨(wires a).toNat, List.mem_range.mpr huB, ?_⟩⟩
            rw [Bool.and_eq_true]
            exact ⟨(hedge a.val _).mpr ⟨a.isLt, rfl⟩, (hwire_val a).trans ha⟩

/-- **`DLOGTIME`-uniform `AC⁰ ⊆ P`**: every `DLOGTIME`-uniform `AC⁰` circuit family can be
evaluated bottom-up in deterministic polynomial time. -/
theorem DLOGTIMEUniformAC0_subset_P :
    DLOGTIMEUniformAC0 ⊆ Complexity.P encBits := by
  rintro L ⟨C, d, s, hs, hDCL, hC⟩
  obtain ⟨decDCL, hdec_pt, hdec_spec⟩ := mem_P_of_mem_DTIME_id hDCL
  obtain ⟨cs, ds, hcs⟩ := polynomiallyBounded_iff_le.mp hs
  let B : ℕ → ℕ := fun n => cs * (n + 1) ^ ds
  let evalAll : List Bool → List Bool := fun x =>
    (List.range (B x.length)).foldl (evalGateStep decDCL x.length (B x.length)) x
  let evalOut : List Bool → Bool := fun x =>
    let vals := evalAll x
    (List.range (x.length + B x.length)).any fun u =>
      decDCL ⟨0, x.length, u, 0, 0⟩ && vals.getD u false
  have hB_pt : ComputableInPolyTime B encUnary encUnary := by
    dsimp only [B]
    fun_prop
  have hstep_pt : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List Bool) × ℕ => evalGateStep decDCL p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encProd (encProd (encProd encUnary encUnary) encBits) encUnary) encBits := by
    have hq_dcl {γ : Type} {encIn : γ ↪ List Bool}
        {t a b c e : γ → ℕ}
        (ht : ComputableInPolyTime t encIn encNat)
        (ha : ComputableInPolyTime a encIn encNat)
        (hb : ComputableInPolyTime b encIn encNat)
        (hc : ComputableInPolyTime c encIn encNat)
        (he : ComputableInPolyTime e encIn encNat) :
        ComputableInPolyTime (fun z => decDCL ⟨t z, a z, b z, c z, e z⟩) encIn encBool :=
      hdec_pt.comp (encTC0DCLQuery_mk_polyTime ht ha hb hc he)
    let encS := encProd (encProd (encProd encUnary encUnary) encBits) encUnary
    let encS1 := encProd encS encUnary
    let encS2 := encProd encS1 encUnary
    have hnU : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List Bool) × ℕ => p.1.1.1)
        encS encUnary :=
      ((ComputableInPolyTime.fst encUnary encUnary).comp
        (ComputableInPolyTime.fst (encProd encUnary encUnary) encBits)).comp
        (ComputableInPolyTime.fst (encProd (encProd encUnary encUnary) encBits) encUnary)
    have hBU : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List Bool) × ℕ => p.1.1.2)
        encS encUnary :=
      ((ComputableInPolyTime.snd encUnary encUnary).comp
        (ComputableInPolyTime.fst (encProd encUnary encUnary) encBits)).comp
        (ComputableInPolyTime.fst (encProd (encProd encUnary encUnary) encBits) encUnary)
    have hvals : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List Bool) × ℕ => p.1.2) encS encBits :=
      (ComputableInPolyTime.snd (encProd encUnary encUnary) encBits).comp
        (ComputableInPolyTime.fst (encProd (encProd encUnary encUnary) encBits) encUnary)
    have hgU : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List Bool) × ℕ => p.2) encS encUnary :=
      ComputableInPolyTime.snd (encProd (encProd encUnary encUnary) encBits) encUnary
    have hnB : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List Bool) × ℕ => p.1.1.1) encS encNat :=
      ComputableInPolyTime.unary_to_binary.comp hnU
    have hgB : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List Bool) × ℕ => p.2) encS encNat :=
      ComputableInPolyTime.unary_to_binary.comp hgU
    have hnbU : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List Bool) × ℕ => p.1.1.1 + p.1.1.2)
        encS encUnary := ComputableInPolyTime.unary_add' hnU hBU
    have hrangeNB : ComputableInPolyTime
        (fun p : ((ℕ × ℕ) × List Bool) × ℕ => List.range (p.1.1.1 + p.1.1.2))
        encS (encList encUnary) :=
      ComputableInPolyTime.range.comp hnbU
    have hrangeB : ComputableInPolyTime
        (fun p : ((ℕ × ℕ) × List Bool) × ℕ => List.range p.1.1.2)
        encS (encList encUnary) :=
      ComputableInPolyTime.range.comp hBU
    have hisNot : ComputableInPolyTime
        (fun p : ((ℕ × ℕ) × List Bool) × ℕ => decDCL ⟨1, p.1.1.1, p.2, 0, 0⟩) encS encBool :=
      hq_dcl (.const 1) hnB hgB (.const 0) (.const 0)
    have hisAnd : ComputableInPolyTime
        (fun p : ((ℕ × ℕ) × List Bool) × ℕ => decDCL ⟨1, p.1.1.1, p.2, 1, 0⟩) encS encBool :=
      hq_dcl (.const 1) hnB hgB (.const 1) (.const 0)
    have hisOr : ComputableInPolyTime
        (fun p : ((ℕ × ℕ) × List Bool) × ℕ => decDCL ⟨1, p.1.1.1, p.2, 2, 0⟩) encS encBool :=
      hq_dcl (.const 1) hnB hgB (.const 2) (.const 0)
    have hnotVal : ComputableInPolyTime
        (fun p : ((ℕ × ℕ) × List Bool) × ℕ =>
          !(List.range (p.1.1.1 + p.1.1.2)).any fun u =>
            decDCL ⟨2, p.1.1.1, p.2, 0, u⟩ && p.1.2.getD u false) encS encBool := by
      refine ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.anyWithInput hrangeNB ?_)
      have hed := hq_dcl (.const 2)
        (hnB.comp (ComputableInPolyTime.fst encS encUnary))
        (hgB.comp (ComputableInPolyTime.fst encS encUnary))
        (.const 0)
        (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd encS encUnary))
      have hget := ComputableInPolyTime.bitsGetDWithInput
        (hvals.comp (ComputableInPolyTime.fst encS encUnary))
        (ComputableInPolyTime.snd encS encUnary) false
      exact ComputableInPolyTime.bool_and.comp (hed.prod hget)
    have hS2_ed : ComputableInPolyTime
        (fun q : ((((ℕ × ℕ) × List Bool) × ℕ) × ℕ) × ℕ =>
          decDCL ⟨2, q.1.1.1.1.1, q.1.1.2, q.1.2, q.2⟩) encS2 encBool :=
      hq_dcl (.const 2)
        ((hnB.comp (ComputableInPolyTime.fst encS encUnary)).comp
          (ComputableInPolyTime.fst encS1 encUnary))
        ((hgB.comp (ComputableInPolyTime.fst encS encUnary)).comp
          (ComputableInPolyTime.fst encS1 encUnary))
        (ComputableInPolyTime.unary_to_binary.comp
          ((ComputableInPolyTime.snd encS encUnary).comp (ComputableInPolyTime.fst encS1 encUnary)))
        (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd encS1 encUnary))
    have hS2_get : ComputableInPolyTime
        (fun q : ((((ℕ × ℕ) × List Bool) × ℕ) × ℕ) × ℕ => q.1.1.1.2.getD q.2 false)
        encS2 encBool :=
      ComputableInPolyTime.bitsGetDWithInput
        ((hvals.comp (ComputableInPolyTime.fst encS encUnary)).comp
          (ComputableInPolyTime.fst encS1 encUnary))
        (ComputableInPolyTime.snd encS1 encUnary) false
    have handVal : ComputableInPolyTime
        (fun p : ((ℕ × ℕ) × List Bool) × ℕ =>
          (List.range p.1.1.2).all fun j =>
            (List.range (p.1.1.1 + p.1.1.2)).all fun u =>
              !decDCL ⟨2, p.1.1.1, p.2, j, u⟩ || p.1.2.getD u false) encS encBool :=
      ComputableInPolyTime.allWithInput hrangeB
        (ComputableInPolyTime.allWithInput
          (hrangeNB.comp (ComputableInPolyTime.fst encS encUnary))
          (ComputableInPolyTime.bool_or.comp
            ((ComputableInPolyTime.bool_not.comp hS2_ed).prod hS2_get)))
    have horVal : ComputableInPolyTime
        (fun p : ((ℕ × ℕ) × List Bool) × ℕ =>
          (List.range p.1.1.2).any fun j =>
            (List.range (p.1.1.1 + p.1.1.2)).any fun u =>
              decDCL ⟨2, p.1.1.1, p.2, j, u⟩ && p.1.2.getD u false) encS encBool :=
      ComputableInPolyTime.anyWithInput hrangeB
        (ComputableInPolyTime.anyWithInput
          (hrangeNB.comp (ComputableInPolyTime.fst encS encUnary))
          (ComputableInPolyTime.bool_and.comp (hS2_ed.prod hS2_get)))
    have hbit_pt :=
      hisNot.ite' hnotVal (hisAnd.ite' handVal (hisOr.ite' horVal (.const false)))
    have hsing : ComputableInPolyTime (fun b : Bool => [b]) encBool encBits :=
      ComputableInPolyTime.of_finite _
    exact ComputableInPolyTime.bitsAppend hvals (hsing.comp hbit_pt)
  have hevalAll_pt : ComputableInPolyTime evalAll encBits encBits := by
    have hpar : ComputableInPolyTime (fun x : List Bool => (x.length, B x.length))
        encBits (encProd encUnary encUnary) :=
      ComputableInPolyTime.length_bits.prod (hB_pt.comp ComputableInPolyTime.length_bits)
    have hlist : ComputableInPolyTime (fun x : List Bool => List.range (B x.length))
        encBits (encList encUnary) :=
      ComputableInPolyTime.range.comp (hB_pt.comp ComputableInPolyTime.length_bits)
    have hBbound : PolyBounded (fun x : List Bool => (encBits x).length)
        (fun x => x.length + B x.length) :=
      (ComputableInPolyTime.unary_add' ComputableInPolyTime.length_bits
        (hB_pt.comp ComputableInPolyTime.length_bits)).polyBounded
    refine ComputableInPolyTime.foldlWith (encA := encUnary) (encL := encList encUnary)
      (encB := encBits) (encP := encProd encUnary encUnary)
      (par := fun x => (x.length, B x.length)) (list := fun x => List.range (B x.length))
      (init := id) (step := fun par vals g => evalGateStep decDCL par.1 par.2 vals g)
      hpar hlist ComputableInPolyTime.id' hstep_pt hBbound ?_
    intro x i hi
    simp only [List.length_range] at hi
    simp only [encBits_apply, id_eq, length_foldl_evalGateStep, List.length_take, List.length_range]
    omega
  have hevalOut_pt : ComputableInPolyTime evalOut encBits encBool := by
    have hrange : ComputableInPolyTime (fun x : List Bool => List.range (x.length + B x.length))
        encBits (encList encUnary) :=
      ComputableInPolyTime.range.comp
        (ComputableInPolyTime.unary_add' ComputableInPolyTime.length_bits
          (hB_pt.comp ComputableInPolyTime.length_bits))
    refine ComputableInPolyTime.anyWithInput hrange ?_
    have hq0 : ComputableInPolyTime (fun p : List Bool × ℕ => decDCL ⟨0, p.1.length, p.2, 0, 0⟩)
        (encProd encBits encUnary) encBool :=
      hdec_pt.comp (encTC0DCLQuery_mk_polyTime (.const 0)
        (ComputableInPolyTime.unary_to_binary.comp
          (ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.fst encBits encUnary)))
        (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd encBits encUnary))
        (.const 0) (.const 0))
    have hget := ComputableInPolyTime.bitsGetDWithInput
      (hevalAll_pt.comp (ComputableInPolyTime.fst encBits encUnary))
      (ComputableInPolyTime.snd encBits encUnary) false
    exact ComputableInPolyTime.bool_and.comp (hq0.prod hget)
  refine ⟨evalOut, hevalOut_pt, fun x => ?_⟩
  set n := x.length
  have hsizeB : (C n).size ≤ B n := (hC n).2.2.1.trans (hcs n)
  have hfanB : (C n).FanInAtMost (B n) := by
    rw [Circuit.FanInAtMost, Program.fanInAtMost_iff]
    intro k
    exact (Program.fanInAtMost_iff.mp (hC n).2.2.2 k).trans (hcs n)
  obtain ⟨-, hvals⟩ := evalGateStep_correct C hfanB decDCL hdec_spec x rfl (B n) le_rfl
  have hout_lt : ((C n).outputs 0).toNat < n + B n :=
    lt_of_lt_of_le ((C n).outputs 0).toNat_lt (Nat.add_le_add_left hsizeB n)
  have hout_val : evalOut x =
      (C n).program.trace Unbounded.interpretation (BitString.ofList n x) ((C n).outputs 0) := by
    rw [Bool.eq_iff_iff]
    simp only [evalOut, evalAll, List.any_eq_true, List.mem_range, Bool.and_eq_true, ← hdec_spec,
      ac0DirectConnectionLanguage, Set.mem_ofPred_eq, and_true]
    constructor
    · rintro ⟨u, -, rfl, hget⟩
      exact (hvals ((C n).outputs 0) hout_lt).symm.trans hget
    · intro ht
      exact ⟨((C n).outputs 0).toNat, hout_lt, rfl, (hvals ((C n).outputs 0) hout_lt).trans ht⟩
  have hcomp := congrFun ((hC n).1 (BitString.ofList n x)) 0
  simp only [Circuit.eval, Function.comp_apply, single] at hcomp
  rw [hout_val, hcomp, Language.slice_eq_true_iff]
  have hof : List.ofFn (BitString.ofList n x) = x := by
    refine List.ext_getElem (by simp only [List.length_ofFn, n]) fun i hi _ => ?_
    simp only [List.getElem_ofFn, BitString.ofList,
      List.getD_eq_getElem _ _ (by omega : i < x.length)]
  rw [hof]
  exact Iff.rfl

/-- **`DLOGTIME`-uniform `AC⁰ ⊂ AC⁰`**: every unary-slice language `{w | w.length ∈ S}` lies in
non-uniform `AC⁰` (by a 1-gate constant circuit at each length), giving uncountably many languages
in `AC⁰`, whereas `DLOGTIMEUniformAC0 ⊆ P encBits` is countable. -/
theorem DLOGTIMEUniformAC0_ssubset_AC0 : DLOGTIMEUniformAC0 ⊂ AC0 := by
  classical
  refine (Set.ssubset_iff_of_subset DLOGTIMEUniformAC0_subset_AC0).2 ?_
  by_contra hnot
  push Not at hnot
  have hsub : AC0 ⊆ Complexity.P encBits :=
    fun L hL => DLOGTIMEUniformAC0_subset_P (hnot L hL)
  let unaryLang : Set ℕ → Language Bool := fun S => {w | w.length ∈ S}
  have hunary_AC0 (S : Set ℕ) : unaryLang S ∈ AC0 := by
    refine ConstDepth.mem_iff.mpr ⟨1, fun _ => 1, by fun_prop, fun n => ?_⟩
    refine ⟨Unbounded.constCircuit (Signature.Hom.id _) (decide (n ∈ S)),
      fun x => funext fun j => ?_, Unbounded.depth_constCircuit_le _,
      (Unbounded.size_constCircuit _).le⟩
    rw [Unbounded.eval_constCircuit, single, Bool.eq_iff_iff, decide_eq_true_eq,
      Language.slice_eq_true_iff]
    change n ∈ S ↔ (List.ofFn x).length ∈ S
    rw [List.length_ofFn]
  have hinj : Function.Injective unaryLang := by
    intro S T hST
    ext n
    have hmem := Set.ext_iff.mp hST (List.replicate n false)
    simpa only [unaryLang, Set.mem_ofPred_eq, List.length_replicate] using hmem
  have hcountP : (Complexity.P encBits).Countable := Complexity.countable_P encBits
  have hcountRange : (Set.range unaryLang).Countable :=
    hcountP.mono fun _ ⟨S, hS⟩ => hS ▸ hsub (hunary_AC0 S)
  have hcountSetNat : (Set.univ : Set (Set ℕ)).Countable := by
    have : Countable (Set.range unaryLang) := hcountRange.to_subtype
    have : Countable (Set ℕ) := Function.Injective.countable
      (f := fun S => (⟨unaryLang S, ⟨S, rfl⟩⟩ : Set.range unaryLang))
      fun _ _ h => hinj (congrArg Subtype.val h)
    exact Set.to_countable Set.univ
  obtain ⟨f, hf⟩ := (Set.countable_iff_exists_surjective Set.univ_nonempty).mp hcountSetNat
  exact Function.cantor_surjective (fun n => (f n).val) fun S => by
    obtain ⟨n, hn⟩ := hf ⟨S, trivial⟩
    exact ⟨n, congrArg Subtype.val hn⟩

/-! ### Linear-time binary bit-slicing primitives (`ComputableInDegree ... 1 1`) -/

private theorem mem_DTIME_id_of_degree_one {α : Type} {enc : α ↪ List Bool} {f : α → Bool}
    (hf : ComputableInDegree f enc encBool 1 1) :
    {a | f a = true} ∈ Complexity.DTIME enc id :=
  Complexity.setOf_mem_DTIME_of_computableInO hf.inO_one fun _ => le_rfl

private theorem deg_const1 {α β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool} (b : β) :
    ComputableInDegree (fun _ : α => b) encIn encOut 1 1 :=
  (ComputableInDegree.const b).mono (d' := 1) (e' := 1) (by decide) (by decide)

private theorem deg_comp11 {α β γ : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {encC : γ ↪ List Bool} {f : β → γ} {g : α → β}
    (hf : ComputableInDegree f encB encC 1 1) (hg : ComputableInDegree g encA encB 1 1) :
    ComputableInDegree (fun x => f (g x)) encA encC 1 1 :=
  (hf.comp hg).mono (d' := 1) (e' := 1) (by decide) (by decide)

private theorem deg_bin11 {α β₁ β₂ γ : Type} {encA : α ↪ List Bool}
    {encB₁ : β₁ ↪ List Bool} {encB₂ : β₂ ↪ List Bool} {encC : γ ↪ List Bool}
    {f : β₁ × β₂ → γ} {g₁ : α → β₁} {g₂ : α → β₂}
    (hf : ComputableInDegree f (encProd encB₁ encB₂) encC 1 1)
    (hg₁ : ComputableInDegree g₁ encA encB₁ 1 1)
    (hg₂ : ComputableInDegree g₂ encA encB₂ 1 1) :
    ComputableInDegree (fun x => f (g₁ x, g₂ x)) encA encC 1 1 :=
  (hf.comp (hg₁.prod hg₂)).mono (d' := 1) (e' := 1) (by decide) (by decide)

theorem deg_ite {α β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {c : α → Bool} {f g : α → β}
    (hc : ComputableInDegree c encIn encBool 1 1)
    (hf : ComputableInDegree f encIn encOut 1 1)
    (hg : ComputableInDegree g encIn encOut 1 1) :
    ComputableInDegree (fun a => if c a then f a else g a) encIn encOut 1 1 :=
  (hc.ite (hf.restrict _) (hg.restrict _)).mono (d' := 1) (e' := 1) (by decide) (by decide)

private theorem deg_natEq {α : Type} {enc : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInDegree f enc encNat 1 1) (hg : ComputableInDegree g enc encNat 1 1) :
    ComputableInDegree (fun a => decide (f a = g a)) enc encBool 1 1 :=
  deg_bin11 ComputableInDegree.natEq hf hg

private theorem deg_natLt {α : Type} {enc : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInDegree f enc encNat 1 1) (hg : ComputableInDegree g enc encNat 1 1) :
    ComputableInDegree (fun a => decide (f a < g a)) enc encBool 1 1 :=
  deg_bin11 ComputableInDegree.natLt hf hg

private theorem deg_natLe {α : Type} {enc : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInDegree f enc encNat 1 1) (hg : ComputableInDegree g enc encNat 1 1) :
    ComputableInDegree (fun a => decide (f a ≤ g a)) enc encBool 1 1 :=
  deg_bin11 ComputableInDegree.natLe hf hg

private theorem deg_natEq_const {α : Type} {enc : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInDegree f enc encNat 1 1) (c : ℕ) :
    ComputableInDegree (fun a => decide (f a = c)) enc encBool 1 1 :=
  deg_natEq hf (deg_const1 c)

theorem deg_natAdd {α : Type} {enc : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInDegree f enc encNat 1 1)
    (hg : ComputableInDegree g enc encNat 1 1) :
    ComputableInDegree (fun a => f a + g a) enc encNat 1 1 :=
  deg_comp11 ComputableInDegree.natAdd (hf.prod hg)

/-- Streaming transducer replacing every bit by a fixed bit `b`. -/
private def constBitT (b : Bool) : Transducer Bool Unit where
  q₀ := ()
  step _ _ := ((), [b])
  final _ := []
  length_step_le _ _ := by simp only [List.length_singleton, Nat.one_le_ofNat]
  length_final_le _ := by simp only [List.length_nil, Nat.zero_le]

private theorem run_constBitT (b : Bool) (w : List Bool) :
    (constBitT b).run () w = List.replicate w.length b := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change [b] ++ (constBitT b).run () w = List.replicate (w.length + 1) b
    rw [ih, List.replicate_succ, List.singleton_append]

theorem deg_natSizeUnary : ComputableInDegree Nat.size encNat encUnary 1 1 :=
  ComputableInDegree.of_transducer (constBitT true) fun n => by
    rw [encUnary_apply, encNat_apply, run_constBitT, Nat.size_eq_bits_len]

private theorem deg_unaryConstMul (c : ℕ) :
    ComputableInDegree (fun w : ℕ => c * w) encUnary encUnary 1 1 := by
  induction c with
  | zero =>
    simpa only [Nat.zero_mul] using (deg_const1 (encIn := encUnary) (encOut := encUnary) 0)
  | succ c ih =>
    have hadd := ih.append ComputableInDegree.id' (encOut := encUnary)
      (g := fun w => (c + 1) * w) fun w => by
        simp only [encUnary_apply, ← List.replicate_add]
        congr 1
        ring
    exact hadd.mono (d' := 1) (e' := 1) (by decide) (by decide)

theorem deg_ofBits : ComputableInDegree ofBits encBits encNat 1 1 :=
  ComputableInO.bitsToNat.computableInDegree DegreeBounded.self DegreeBounded.self le_rfl

private theorem testBit_ofBits (l : List Bool) (i : ℕ) :
    (ofBits l).testBit i = l.getD i false := by
  induction l generalizing i with
  | nil =>
    simp only [ofBits, List.foldr_nil, Nat.zero_testBit, List.getD_nil]
  | cons b l ih =>
    cases i with
    | zero =>
      simp only [ofBits, List.foldr_cons, Nat.testBit_bit_zero, List.getD_cons_zero]
    | succ i =>
      simp only [ofBits, List.foldr_cons, Nat.testBit_bit_succ, List.getD_cons_succ]
      exact ih i

private theorem ofBits_take_bits (n k : ℕ) : ofBits (n.bits.take k) = n % 2 ^ k := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [testBit_ofBits, Nat.testBit_mod_two_pow]
  by_cases hi : i < k
  · simp only [hi, decide_true, Bool.true_and, List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt hi, Nat.testBit_eq_inth, List.getI_eq_getElem?_getD]
    rfl
  · rw [decide_eq_false hi, Bool.false_and, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by simp only [List.length_take]; omega), Option.getD_none]

theorem deg_modTwoPowNat :
    ComputableInDegree (fun p : ℕ × ℕ => p.1 % 2 ^ p.2) (encProd encNat encUnary) encNat 1 1 := by
  have htake : ComputableInDegree (fun p : ℕ × ℕ => p.1.bits.take p.2)
      (encProd encNat encUnary) encBits 1 1 :=
    ComputableInDegree.bitsTake.of_encIn_eq (fun p : ℕ × ℕ => (p.1.bits, p.2)) fun _ => rfl
  exact (deg_comp11 deg_ofBits htake).of_enc_eq fun p => by
    simp only [ofBits_take_bits]

theorem deg_shiftRightNat :
    ComputableInDegree (fun p : ℕ × ℕ => p.1 / 2 ^ p.2) (encProd encNat encUnary) encNat 1 1 := by
  have hdrop : ComputableInDegree (fun p : ℕ × ℕ => p.1.bits.drop p.2)
      (encProd encNat encUnary) encBits 1 1 :=
    ComputableInDegree.bitsDrop.of_encIn_eq (fun p : ℕ × ℕ => (p.1.bits, p.2)) fun _ => rfl
  exact hdrop.of_enc_eq fun p => by
    rw [encNat_apply, encBits_apply, ← Nat.shiftRight_eq_div_pow, Nat.bits_shiftRight]

private theorem bits_mul_two_pow {n : ℕ} (hn : n ≠ 0) (k : ℕ) :
    (n * 2 ^ k).bits = List.replicate k false ++ n.bits := by
  induction k with
  | zero => simp only [pow_zero, Nat.mul_one, List.replicate_zero, List.nil_append]
  | succ k ih =>
    have hne : n * 2 ^ k ≠ 0 := Nat.mul_ne_zero hn (Nat.ne_of_gt (by positivity))
    rw [pow_succ, ← Nat.mul_assoc, Nat.mul_comm (n * 2 ^ k) 2, Nat.bit0_bits _ hne, ih,
      List.replicate_succ, List.cons_append]

theorem deg_shiftLeftNat :
    ComputableInDegree (fun p : ℕ × ℕ => p.1 * 2 ^ p.2) (encProd encNat encUnary) encNat 1 1 := by
  have hc : ComputableInDegree (fun p : ℕ × ℕ => decide (p.1 = 0))
      (encProd encNat encUnary) encBool 1 1 :=
    deg_comp11 ComputableInDegree.natIsZero (ComputableInDegree.fst encNat encUnary)
  have hrep : ComputableInDegree (fun k : ℕ => List.replicate k false) encUnary encBits 1 1 :=
    ComputableInDegree.of_transducer (constBitT false) fun k => by
      rw [encBits_apply, encUnary_apply, run_constBitT, List.length_replicate]
  let encPos := (Function.Embedding.subtype fun p : ℕ × ℕ => decide (p.1 = 0) = false).trans
    (encProd encNat encUnary)
  have hpos_rep : ComputableInDegree (fun q : {p : ℕ × ℕ // decide (p.1 = 0) = false} =>
      List.replicate q.val.2 false) encPos encBits 1 1 :=
    deg_comp11 hrep ((ComputableInDegree.snd encNat encUnary).restrict _)
  have hpos_x : ComputableInDegree (fun q : {p : ℕ × ℕ // decide (p.1 = 0) = false} => q.val.1)
      encPos encNat 1 1 :=
    (ComputableInDegree.fst encNat encUnary).restrict _
  have hpos : ComputableInDegree ((fun p : ℕ × ℕ => p.1 * 2 ^ p.2) ∘ Subtype.val)
      encPos encNat 1 1 :=
    (hpos_rep.append hpos_x fun q => by
      have hne : q.val.1 ≠ 0 := by
        have hq := q.property
        simp only [decide_eq_false_iff_not] at hq
        exact hq
      rw [Function.comp_apply, encNat_apply, encBits_apply, encNat_apply,
        bits_mul_two_pow hne]).mono (d' := 1) (e' := 1) (by decide) (by decide)
  have hzero : ComputableInDegree ((fun _ : ℕ × ℕ => (0 : ℕ)) ∘ Subtype.val)
      ((Function.Embedding.subtype fun p : ℕ × ℕ => decide (p.1 = 0) = true).trans
        (encProd encNat encUnary)) encNat 1 0 :=
    (ComputableInDegree.const 0).restrict _
  have hite := (hc.ite hzero hpos).mono (d' := 1) (e' := 1) (by decide) (by decide)
  exact hite.of_enc_eq fun p => by
    by_cases hp : p.1 = 0 <;> simp only [hp, decide_true, decide_false, ↓reduceIte,
      Bool.false_eq_true, Nat.zero_mul]

/-- **Binary `Nat.testBit` in strict linear time**: checks `b < |a.bits|` via linear-time binary
bit-length `lengthNat` before converting `b` to unary (`O(b) ≤ O(|a.bits|)` on the `b < |a.bits|`
branch) and indexing into `a.bits` with `bitsDrop` and `headD`. -/
private theorem deg_natTestBit :
    ComputableInDegree (fun p : ℕ × ℕ => p.1.testBit p.2) (encProd encNat encNat) encBool 1 1 := by
  have hlenNat : ComputableInDegree (fun l : List Bool => l.length) encBits encNat 1 1 :=
    ComputableInO.lengthNat.computableInDegree DegreeBounded.self DegreeBounded.self le_rfl
  have hbitsA : ComputableInDegree (fun p : ℕ × ℕ => p.1.bits)
      (encProd encNat encNat) encBits 1 1 :=
    (ComputableInDegree.fst encNat encNat).of_enc_eq fun _ => rfl
  have hlenA : ComputableInDegree (fun p : ℕ × ℕ => p.1.bits.length)
      (encProd encNat encNat) encNat 1 1 :=
    deg_comp11 hlenNat hbitsA
  have hc : ComputableInDegree (fun p : ℕ × ℕ => decide (p.2 < p.1.bits.length))
      (encProd encNat encNat) encBool 1 1 :=
    deg_natLt (ComputableInDegree.snd encNat encNat) hlenA
  let S := {p : ℕ × ℕ // decide (p.2 < p.1.bits.length) = true}
  let encS : S ↪ List Bool :=
    (Function.Embedding.subtype fun p : ℕ × ℕ => decide (p.2 < p.1.bits.length) = true).trans
      (encProd encNat encNat)
  have hb_unary : ComputableInDegree (fun q : S => q.val.2) encS encUnary 1 1 := by
    have hb_inO : ComputableInO (fun q : S => q.val.2) encS encNat
        (fun q => (encS q).length) (fun q => (encS q).length) :=
      ((ComputableInDegree.snd encNat encNat).restrict _).inO_one
    have hcomp := ComputableInO.natToUnary.comp hb_inO
    have hbound : DegreeBounded (fun q : S => (encS q).length)
        (fun q : S => (encS q).length + q.val.2) 1 := by
      refine ⟨2, fun q => ?_⟩
      have hlt : q.val.2 < q.val.1.bits.length := of_decide_eq_true q.property
      have hlen : q.val.1.bits.length ≤ (encS q).length := by
        change q.val.1.bits.length ≤ (encProd encNat encNat q.val).length
        rw [length_encProd, encNat_apply]
        omega
      simp only [pow_one]
      omega
    exact hcomp.computableInDegree hbound hbound le_rfl
  have hthen : ComputableInDegree
      ((fun p : ℕ × ℕ => (p.1.bits.drop p.2).headD false) ∘ Subtype.val) encS encBool 1 1 := by
    have hdrop : ComputableInDegree (fun q : S => q.val.1.bits.drop q.val.2) encS encBits 1 1 :=
      deg_comp11 ComputableInDegree.bitsDrop ((hbitsA.restrict _).prod hb_unary)
    exact (deg_comp11 (ComputableInDegree.headD (enc₁ := encBool) (enc := encBits) false)
      hdrop).of_enc_eq fun _ => rfl
  have helse : ComputableInDegree ((fun _ : ℕ × ℕ => false) ∘ Subtype.val)
      ((Function.Embedding.subtype fun p : ℕ × ℕ => decide (p.2 < p.1.bits.length) = false).trans
        (encProd encNat encNat)) encBool 1 0 :=
    (ComputableInDegree.const false).restrict _
  have hite := (hc.ite hthen helse).mono (d' := 1) (e' := 1) (by decide) (by decide)
  refine hite.of_enc_eq fun ⟨a, b⟩ => ?_
  congr 1
  rw [Nat.testBit_eq_inth, List.getI_eq_getElem?_getD]
  change a.bits[b]?.getD false = _
  by_cases hlt : b < a.bits.length
  · rw [decide_eq_true hlt, ite_eq_left rfl, List.headD_eq_head?_getD, List.head?_drop]
  · rw [decide_eq_false hlt, ite_eq_right (by decide),
      List.getElem?_eq_none (Nat.not_lt.mp hlt), Option.getD_none]

/-! ### `LH ⊆ DLOGTIMEUniformAC0`: ordered `FO(≤, BIT)` compilation -/

/-- Terms in `Ordered.language (WordMSO.wordLanguage Bool)` with `m` bound variables and no free
variables: since the vocabulary has only the nullary numeric constants `0`, `1`, `max`, every term
is either a bound variable or one of those three constants. -/
private inductive SimpleTerm (m : ℕ) where
  | var (i : Fin m)
  | zero
  | one
  | max

private def SimpleTerm.ofTerm {m : ℕ} :
    (Cslib.Logic.FO.Ordered.language (Cslib.Logic.WordMSO.wordLanguage Bool)).Term
      (Empty ⊕ Fin m) → SimpleTerm m
  | .var (.inl e) => Empty.elim e
  | .var (.inr i) => .var i
  | .func (.inl f) _ => Empty.elim f
  | .func (.inr .zero) _ => .zero
  | .func (.inr .one) _ => .one
  | .func (.inr .max) _ => .max

private def SimpleTerm.evalNat (n : ℕ) (env : ℕ → ℕ) {m : ℕ} : SimpleTerm m → ℕ
  | .var i => env i.val
  | .zero => 0
  | .one => 1
  | .max => n - 1

private theorem SimpleTerm.evalNat_eq_realize {w : List Bool} (hw : 2 ≤ w.length) {m : ℕ}
    (t : (Cslib.Logic.FO.Ordered.language (Cslib.Logic.WordMSO.wordLanguage Bool)).Term
      (Empty ⊕ Fin m))
    (v : Fin m → Fin w.length) :
    (SimpleTerm.ofTerm t).evalNat w.length (fun r => if h : r < m then (v ⟨r, h⟩).val else 0) =
      (@Term.realize _ (Cslib.Logic.FO.Ordered.ofWord w hw) _ _
        (Sum.elim Empty.elim v) t).val := by
  cases t with
  | var x =>
    rcases x with e | i
    · exact e.elim
    · simp only [SimpleTerm.ofTerm, SimpleTerm.evalNat, i.isLt, ↓reduceDIte]
      rfl
  | func f ts =>
    rcases f with f | f
    · exact f.elim
    · cases f <;> rfl

/-- Atomic formulas over `Ordered.language (WordMSO.wordLanguage Bool)` with `m` bound variables. -/
private inductive FOAtom (m : ℕ) where
  | falsum
  | eq (t₁ t₂ : SimpleTerm m)
  | lt (t₁ t₂ : SimpleTerm m)
  | le (t₁ t₂ : SimpleTerm m)
  | bit (t₁ t₂ : SimpleTerm m)
  | letter (b : Bool) (t : SimpleTerm m)

/-- First-order AST over `{atom, not, or, all}` so every AST node compiles to a single gate per
variable assignment. -/
private inductive FOAst : ℕ → Type where
  | atom {m : ℕ} (a : FOAtom m) : FOAst m
  | not {m : ℕ} (ψ : FOAst m) : FOAst m
  | or {m : ℕ} (ψ₁ ψ₂ : FOAst m) : FOAst m
  | all {m : ℕ} (ψ : FOAst (m + 1)) : FOAst m

private def FOAst.ofBoundedFormula :
    {m : ℕ} →
      (Cslib.Logic.FO.Ordered.language (Cslib.Logic.WordMSO.wordLanguage Bool)).BoundedFormula
        Empty m → FOAst m
  | _, .falsum => .atom .falsum
  | _, .equal t₁ t₂ => .atom (.eq (.ofTerm t₁) (.ofTerm t₂))
  | _, .rel (.inl .lt) ts => .atom (.lt (.ofTerm (ts 0)) (.ofTerm (ts 1)))
  | _, .rel (.inl (.letter b)) ts => .atom (.letter b (.ofTerm (ts 0)))
  | _, .rel (.inr .le) ts => .atom (.le (.ofTerm (ts 0)) (.ofTerm (ts 1)))
  | _, .rel (.inr .bit) ts => .atom (.bit (.ofTerm (ts 0)) (.ofTerm (ts 1)))
  | _, .imp φ₁ φ₂ => .or (.not (ofBoundedFormula φ₁)) (ofBoundedFormula φ₂)
  | _, .all ψ => .all (ofBoundedFormula ψ)

private def FOAtom.eval (n : ℕ) (x : BitString n) (env : ℕ → ℕ) {m : ℕ} : FOAtom m → Bool
  | .falsum => false
  | .eq t₁ t₂ => decide (t₁.evalNat n env = t₂.evalNat n env)
  | .lt t₁ t₂ => decide (t₁.evalNat n env < t₂.evalNat n env)
  | .le t₁ t₂ => decide (t₁.evalNat n env ≤ t₂.evalNat n env)
  | .bit t₁ t₂ => (t₁.evalNat n env).testBit (t₂.evalNat n env)
  | .letter b t =>
    if h : t.evalNat n env < n then decide (x ⟨t.evalNat n env, h⟩ = b) else false

private def FOAst.eval (n : ℕ) (x : BitString n) : {m : ℕ} → FOAst m → (Fin m → Fin n) → Bool
  | _, .atom a, v => a.eval n x fun r => if h : r < _ then (v ⟨r, h⟩).val else 0
  | _, .not ψ, v => !ψ.eval n x v
  | _, .or ψ₁ ψ₂, v => ψ₁.eval n x v || ψ₂.eval n x v
  | _, .all ψ, v => decide (∀ j : Fin n, ψ.eval n x (Fin.snoc v j) = true)

private theorem FOAst.eval_ofBoundedFormula {w : List Bool} (hw : 2 ≤ w.length) :
    ∀ {m : ℕ}
      (φ : (Cslib.Logic.FO.Ordered.language (Cslib.Logic.WordMSO.wordLanguage Bool)).BoundedFormula
        Empty m)
      (v : Fin m → Fin w.length),
      (FOAst.ofBoundedFormula φ).eval w.length (fun i => w[i]) v = true ↔
        @BoundedFormula.Realize _ (Cslib.Logic.FO.Ordered.ofWord w hw) _ _ _ φ Empty.elim v
  | _, .falsum, _ => by
    change false = true ↔ False
    simp only [Bool.false_eq_true]
  | m, .equal t₁ t₂, v => by
    change decide ((SimpleTerm.ofTerm t₁).evalNat w.length _ =
        (SimpleTerm.ofTerm t₂).evalNat w.length _) = true ↔
      @Term.realize _ (Cslib.Logic.FO.Ordered.ofWord w hw) _ _ (Sum.elim Empty.elim v) t₁ =
        @Term.realize _ (Cslib.Logic.FO.Ordered.ofWord w hw) _ _ (Sum.elim Empty.elim v) t₂
    rw [decide_eq_true_eq, SimpleTerm.evalNat_eq_realize hw t₁ v,
      SimpleTerm.evalNat_eq_realize hw t₂ v, Fin.val_inj]
  | m, .rel (.inl .lt) ts, v => by
    let xs : Fin 2 → Fin w.length := fun i =>
      @Term.realize _ (Cslib.Logic.FO.Ordered.ofWord w hw) _ _ (Sum.elim Empty.elim v) (ts i)
    simp only [FOAst.ofBoundedFormula, FOAst.eval, FOAtom.eval, decide_eq_true_eq,
      SimpleTerm.evalNat_eq_realize hw _ v]
    exact Fin.lt_def.symm.trans (Cslib.Logic.WordMSO.wordStructure.relMap_ltSymb w xs).symm
  | m, .rel (.inl (.letter b)) ts, v => by
    let xs : Fin 1 → Fin w.length := fun i =>
      @Term.realize _ (Cslib.Logic.FO.Ordered.ofWord w hw) _ _ (Sum.elim Empty.elim v) (ts i)
    have hval := SimpleTerm.evalNat_eq_realize hw (ts 0) v
    simp only [FOAst.ofBoundedFormula, FOAst.eval, FOAtom.eval]
    have hlt := hval ▸ (xs 0).isLt
    rw [dite_eq_left hlt, decide_eq_true_eq, show ⟨_, hlt⟩ = xs 0 from Fin.ext hval]
    exact (Cslib.Logic.WordMSO.wordStructure.relMap_letterSymb w b xs).symm
  | m, .rel (.inr .le) ts, v => by
    change decide ((SimpleTerm.ofTerm (ts 0)).evalNat w.length _ ≤
        (SimpleTerm.ofTerm (ts 1)).evalNat w.length _) = true ↔
      (@Term.realize _ (Cslib.Logic.FO.Ordered.ofWord w hw) _ _ (Sum.elim Empty.elim v) (ts 0) ≤
        @Term.realize _ (Cslib.Logic.FO.Ordered.ofWord w hw) _ _ (Sum.elim Empty.elim v) (ts 1))
    rw [decide_eq_true_eq, SimpleTerm.evalNat_eq_realize hw (ts 0) v,
      SimpleTerm.evalNat_eq_realize hw (ts 1) v, Fin.le_def]
  | m, .rel (.inr .bit) ts, v => by
    change ((SimpleTerm.ofTerm (ts 0)).evalNat w.length _).testBit
        ((SimpleTerm.ofTerm (ts 1)).evalNat w.length _) = true ↔
      (@Term.realize _ (Cslib.Logic.FO.Ordered.ofWord w hw) _ _
          (Sum.elim Empty.elim v) (ts 0)).val.testBit
        (@Term.realize _ (Cslib.Logic.FO.Ordered.ofWord w hw) _ _
          (Sum.elim Empty.elim v) (ts 1)).val = true
    rw [SimpleTerm.evalNat_eq_realize hw (ts 0) v, SimpleTerm.evalNat_eq_realize hw (ts 1) v]
  | _, .imp φ₁ φ₂, v => by
    change (!(FOAst.ofBoundedFormula φ₁).eval w.length (fun i => w[i]) v ||
        (FOAst.ofBoundedFormula φ₂).eval w.length (fun i => w[i]) v) = true ↔
      (@BoundedFormula.Realize _ (Cslib.Logic.FO.Ordered.ofWord w hw) _ _ _ φ₁ Empty.elim v →
        @BoundedFormula.Realize _ (Cslib.Logic.FO.Ordered.ofWord w hw) _ _ _ φ₂ Empty.elim v)
    rw [Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
      ← FOAst.eval_ofBoundedFormula hw φ₁ v, ← FOAst.eval_ofBoundedFormula hw φ₂ v]
    tauto
  | _, .all ψ, v => by
    change decide (∀ j : Fin w.length,
        (FOAst.ofBoundedFormula ψ).eval w.length (fun i => w[i]) (Fin.snoc v j) = true) = true ↔
      ∀ j : Fin w.length,
        @BoundedFormula.Realize _ (Cslib.Logic.FO.Ordered.ofWord w hw) _ _ _ ψ Empty.elim
          (Fin.snoc v j)
    rw [decide_eq_true_eq]
    exact forall_congr' fun j => FOAst.eval_ofBoundedFormula hw ψ (Fin.snoc v j)

/-- Post-order compiled node of an `FOAst`. -/
private inductive FlatNode where
  | atom (m : ℕ) (a : FOAtom m)
  | not (m : ℕ) (child : ℕ)
  | or (m : ℕ) (left right : ℕ)
  | all (m : ℕ) (body : ℕ)

private def FlatNode.maxArity : FlatNode → ℕ
  | .atom m _ => m
  | .not m _ => m
  | .or m _ _ => m
  | .all m _ => m + 1

/-- Well-formedness of a flat post-order node at index `idx` under arity ceiling `K`. -/
private def FlatNode.Valid (K idx : ℕ) : FlatNode → Prop
  | .atom m _ => m ≤ K
  | .not m c => m ≤ K ∧ c < idx
  | .or m l r => m ≤ K ∧ l < idx ∧ r < idx
  | .all m b => m + 1 ≤ K ∧ b < idx

private def compileAcc (acc : List FlatNode) : {m : ℕ} → FOAst m → List FlatNode × ℕ
  | m, .atom a => (acc ++ [.atom m a], acc.length)
  | m, .not ψ =>
    let (acc₁, c) := compileAcc acc ψ
    (acc₁ ++ [.not m c], acc₁.length)
  | m, .or ψ₁ ψ₂ =>
    let (acc₁, l) := compileAcc acc ψ₁
    let (acc₂, r) := compileAcc acc₁ ψ₂
    (acc₂ ++ [.or m l r], acc₂.length)
  | m, .all ψ =>
    let (acc₁, b) := compileAcc acc ψ
    (acc₁ ++ [.all m b], acc₁.length)

private def maxListArity (nodes : List FlatNode) : ℕ :=
  nodes.foldl (fun acc node => max acc node.maxArity) 0

private theorem le_maxListArity_of_mem {nodes : List FlatNode} {node : FlatNode}
    (h : node ∈ nodes) : node.maxArity ≤ maxListArity nodes := by
  have hfold (l : List FlatNode) (init : ℕ) :
      init ≤ l.foldl (fun a x => max a x.maxArity) init ∧
      ∀ x ∈ l, x.maxArity ≤ l.foldl (fun a y => max a y.maxArity) init := by
    induction l generalizing init with
    | nil => exact ⟨le_rfl, fun _ h => by cases h⟩
    | cons a l ih =>
      obtain ⟨h1, h2⟩ := ih (max init a.maxArity)
      refine ⟨(le_max_left _ _).trans h1, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact (le_max_right _ _).trans h1
      · exact h2 x hx'
  exact (hfold nodes 0).2 node h

/-! #### Bit-packed gate arithmetic -/

private abbrev gateCoord (w g r : ℕ) : ℕ :=
  (g / 2 ^ (r * w)) % 2 ^ w

private theorem mul_add_div_right {a b m : ℕ} (hm : 0 < m) :
    (a * m + b) / m = a + b / m := by
  rw [Nat.mul_comm, Nat.mul_add_div hm]

private theorem gateCoord_mul_two_pow_add {w M r a b : ℕ} (hr : r < M) :
    gateCoord w (a * 2 ^ (M * w) + b) r = gateCoord w b r := by
  have hsplit : M * w = r * w + (w + (M - 1 - r) * w) := by
    have : M = r + (1 + (M - 1 - r)) := by omega
    conv_lhs => rw [this]
    ring
  have hpow1 : a * 2 ^ (M * w) = 2 ^ (r * w) * (a * 2 ^ (w + (M - 1 - r) * w)) := by
    rw [hsplit, pow_add]; ring
  have hpow2 : a * 2 ^ (w + (M - 1 - r) * w) = 2 ^ w * (a * 2 ^ ((M - 1 - r) * w)) := by
    rw [pow_add]; ring
  rw [gateCoord, gateCoord, hpow1, Nat.mul_add_div (by positivity), hpow2, Nat.mul_add_mod]

private theorem gateCoord_mod_two_pow {w M r g : ℕ} (hr : r < M) :
    gateCoord w (g % 2 ^ (M * w)) r = gateCoord w g r := by
  have h := gateCoord_mul_two_pow_add (w := w) (M := M) (r := r) (a := g / 2 ^ (M * w))
    (b := g % 2 ^ (M * w)) hr
  rw [Nat.mul_comm, Nat.div_add_mod] at h
  exact h.symm

private theorem childGate_lt_parent {w K c id g : ℕ} (hc : c < id) (hid : id = g / 2 ^ (K * w)) :
    c * 2 ^ (K * w) + g % 2 ^ (K * w) < g := by
  have hmod : g % 2 ^ (K * w) < 2 ^ (K * w) := Nat.mod_lt _ (by positivity)
  have hle : (c + 1) * 2 ^ (K * w) ≤ (g / 2 ^ (K * w)) * 2 ^ (K * w) :=
    Nat.mul_le_mul_right _ (by omega)
  have hdiv : (g / 2 ^ (K * w)) * 2 ^ (K * w) ≤ g := by
    rw [Nat.mul_comm]; exact Nat.mul_div_le g _
  rw [Nat.add_mul, Nat.one_mul] at hle
  omega

private theorem allChildGate_low_lt {w K m j g : ℕ} (hm : m + 1 ≤ K) (hj : j < 2 ^ w) :
    j * 2 ^ (m * w) + g % 2 ^ (m * w) < 2 ^ (K * w) := by
  have hmod : g % 2 ^ (m * w) < 2 ^ (m * w) := Nat.mod_lt _ (by positivity)
  have hstep : (j + 1) * 2 ^ (m * w) ≤ 2 ^ w * 2 ^ (m * w) :=
    Nat.mul_le_mul_right _ (by omega)
  have hpow : 2 ^ w * 2 ^ (m * w) = 2 ^ ((m + 1) * w) := by
    rw [← pow_add]; congr 1; ring
  have hle : 2 ^ ((m + 1) * w) ≤ 2 ^ (K * w) :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right w hm)
  rw [Nat.add_mul, Nat.one_mul] at hstep
  omega

private theorem allChildGate_lt_parent {w K m b id j g : ℕ} (hb : b < id)
    (hid : id = g / 2 ^ (K * w)) (hm : m + 1 ≤ K) (hj : j < 2 ^ w) :
    b * 2 ^ (K * w) + (j * 2 ^ (m * w) + g % 2 ^ (m * w)) < g := by
  have hlow := allChildGate_low_lt (g := g) hm hj
  have hle : (b + 1) * 2 ^ (K * w) ≤ (g / 2 ^ (K * w)) * 2 ^ (K * w) :=
    Nat.mul_le_mul_right _ (by omega)
  have hdiv : (g / 2 ^ (K * w)) * 2 ^ (K * w) ≤ g := by
    rw [Nat.mul_comm]; exact Nat.mul_div_le g _
  rw [Nat.add_mul, Nat.one_mul] at hle
  omega

/-! #### Building a `Program` from a gate-line specification -/

private def programOfLines {σ : Signature} {n : ℕ} :
    ∀ {N : ℕ}, (∀ k : Fin N, Line σ n k.val) → Program σ n N
  | 0, _ => .empty
  | N + 1, f => (programOfLines fun k : Fin N => f k.castSucc).gate (f (Fin.last N))

private theorem programOfLines_lines_op {σ : Signature} {n : ℕ} :
    ∀ {N : ℕ} (f : ∀ k : Fin N, Line σ n k.val) (k : Fin N),
      ((programOfLines f).lines k).op = (f k).op
  | 0, _, k => k.elim0
  | N + 1, f, k => by
    induction k using Fin.lastCases with
    | last =>
      dsimp only [programOfLines]
      rw [Program.lines_gate_last, Line.mapWires_op]
    | cast k =>
      dsimp only [programOfLines]
      rw [Program.lines_gate_castSucc, Line.mapWires_op,
        programOfLines_lines_op (fun j : Fin N => f j.castSucc) k]

private theorem programOfLines_lines_wires_toNat {σ : Signature} {n : ℕ} :
    ∀ {N : ℕ} (f : ∀ k : Fin N, Line σ n k.val) (k : Fin N) (j : ℕ)
      (h1 : j < σ.Arity ((programOfLines f).lines k).op)
      (h2 : j < σ.Arity (f k).op),
      (((programOfLines f).lines k).wires ⟨j, h1⟩).toNat = ((f k).wires ⟨j, h2⟩).toNat
  | 0, _, k, _, _, _ => k.elim0
  | N + 1, f, k, j, h1, h2 => by
    induction k using Fin.lastCases with
    | last =>
      revert h1
      dsimp only [programOfLines]
      rw [Program.lines_gate_last]
      intro h1
      simp only [Line.mapWires, Function.comp_apply, Wire.Renaming.castSucc_apply,
        Wire.toNat_castSucc]
    | cast k =>
      revert h1
      dsimp only [programOfLines]
      rw [Program.lines_gate_castSucc]
      intro h1
      simp only [Line.mapWires, Function.comp_apply, Wire.Renaming.castSucc_apply,
        Wire.toNat_castSucc]
      exact programOfLines_lines_wires_toNat (fun i : Fin N => f i.castSucc) k j h1 h2

/-! #### Flat-table `AC⁰` circuit construction for `n ≥ 2` -/

private def evalStaticAtom (n : ℕ) (env : ℕ → ℕ) {m : ℕ} : FOAtom m → Bool
  | .falsum => false
  | .eq t₁ t₂ => decide (t₁.evalNat n env = t₂.evalNat n env)
  | .lt t₁ t₂ => decide (t₁.evalNat n env < t₂.evalNat n env)
  | .le t₁ t₂ => decide (t₁.evalNat n env ≤ t₂.evalNat n env)
  | .bit t₁ t₂ => (t₁.evalNat n env).testBit (t₂.evalNat n env)
  | .letter _ _ => false

private def nodeKindCode (n g : ℕ) : FlatNode → ℕ
  | .atom _ (.letter b t) =>
    if t.evalNat n (gateCoord (Nat.size n) g) < n then (if b then 1 else 0) else 2
  | .atom _ a =>
    if evalStaticAtom n (gateCoord (Nat.size n) g) a then 1 else 2
  | .not _ _ => 0
  | .or _ _ _ => 2
  | .all _ _ => 1

private def nodeEdgeMatch (K n g j v : ℕ) : FlatNode → Bool
  | .atom _ (.letter _ t) =>
    let pos := t.evalNat n (gateCoord (Nat.size n) g)
    decide (pos < n) && decide (j = 0) && decide (v = pos)
  | .atom _ _ => false
  | .not _ c =>
    decide (j = 0) && decide (v = n + (c * 2 ^ (K * Nat.size n) + g % 2 ^ (K * Nat.size n)))
  | .or _ l r =>
    (decide (j = 0) && decide (v = n + (l * 2 ^ (K * Nat.size n) + g % 2 ^ (K * Nat.size n)))) ||
    (decide (j = 1) && decide (v = n + (r * 2 ^ (K * Nat.size n) + g % 2 ^ (K * Nat.size n))))
  | .all m b =>
    decide (j < n) &&
    decide (v = n + (b * 2 ^ (K * Nat.size n) +
      (j * 2 ^ (m * Nat.size n) + g % 2 ^ (m * Nat.size n))))

private def flatGateLineOfNode (K n g : ℕ) (node : FlatNode)
    (hv : node.Valid K (g / 2 ^ (K * Nat.size n))) :
    Line Unbounded.signature n g :=
  let w := Nat.size n
  let stride := 2 ^ (K * w)
  let constLine (b : Bool) : Line Unbounded.signature n g :=
    if b then ⟨.and 0, Fin.elim0⟩ else ⟨.or 0, Fin.elim0⟩
  match node, hv with
  | .atom m a, _ =>
    match a with
    | .letter b t =>
      let pos := t.evalNat n (gateCoord w g)
      if hpos : pos < n then
        if b then ⟨.and 1, fun _ => .input ⟨pos, hpos⟩⟩
        else ⟨.not, fun _ => .input ⟨pos, hpos⟩⟩
      else ⟨.or 0, Fin.elim0⟩
    | .falsum => constLine (evalStaticAtom n (gateCoord w g) (.falsum : FOAtom m))
    | .eq t₁ t₂ => constLine (evalStaticAtom n (gateCoord w g) (.eq t₁ t₂))
    | .lt t₁ t₂ => constLine (evalStaticAtom n (gateCoord w g) (.lt t₁ t₂))
    | .le t₁ t₂ => constLine (evalStaticAtom n (gateCoord w g) (.le t₁ t₂))
    | .bit t₁ t₂ => constLine (evalStaticAtom n (gateCoord w g) (.bit t₁ t₂))
  | .not _ c, hv =>
    ⟨.not, fun _ => .gate ⟨c * stride + g % stride, childGate_lt_parent hv.2 rfl⟩⟩
  | .or _ l r, hv =>
    ⟨.or 2, fun j =>
      if j.val = 0 then .gate ⟨l * stride + g % stride, childGate_lt_parent hv.2.1 rfl⟩
      else .gate ⟨r * stride + g % stride, childGate_lt_parent hv.2.2 rfl⟩⟩
  | .all m b, hv =>
    ⟨.and n, fun j =>
      .gate ⟨b * stride + (j.val * 2 ^ (m * w) + g % 2 ^ (m * w)),
        allChildGate_lt_parent hv.2 rfl hv.1 (lt_trans j.isLt (Nat.lt_size_self n))⟩⟩

private theorem flatGateLineOfNode_arity_le (K n g : ℕ) (node : FlatNode)
    (hv : node.Valid K (g / 2 ^ (K * Nat.size n))) :
    (flatGateLineOfNode K n g node hv).op.arity ≤ n + 2 := by
  cases node with
  | atom _ a =>
    cases a <;> simp only [flatGateLineOfNode] <;> split_ifs <;>
      simp only [Unbounded.Op.arity] <;> omega
  | not _ _ => simp only [flatGateLineOfNode, Unbounded.Op.arity]; omega
  | or _ _ _ => simp only [flatGateLineOfNode, Unbounded.Op.arity]; omega
  | all _ _ => simp only [flatGateLineOfNode, Unbounded.Op.arity]; omega

private theorem flatGateLineOfNode_kind (K n g : ℕ) (node : FlatNode)
    (hv : node.Valid K (g / 2 ^ (K * Nat.size n))) :
    (AC0GateKind.ofOp (flatGateLineOfNode K n g node hv).op).toNat = nodeKindCode n g node := by
  cases node with
  | atom _ a =>
    cases a with
    | letter b t =>
      simp only [flatGateLineOfNode, nodeKindCode]
      split_ifs <;> cases b <;> rfl
    | falsum | eq _ _ | lt _ _ | le _ _ | bit _ _ =>
      simp only [flatGateLineOfNode, nodeKindCode]
      split_ifs <;> rfl
  | not _ _ | or _ _ _ | all _ _ => rfl

private theorem flatGateLineOfNode_edge_iff (K n g j v : ℕ) (node : FlatNode)
    (hv : node.Valid K (g / 2 ^ (K * Nat.size n))) :
    (∃ hj : j < (flatGateLineOfNode K n g node hv).op.arity,
      ((flatGateLineOfNode K n g node hv).wires ⟨j, hj⟩).toNat = v) ↔
      nodeEdgeMatch K n g j v node = true := by
  cases node with
  | atom _ a =>
    cases a with
    | letter b t =>
      dsimp only [flatGateLineOfNode]
      simp only [nodeEdgeMatch, Bool.and_eq_true, decide_eq_true_eq]
      by_cases hpos : t.evalNat n (gateCoord (Nat.size n) g) < n
      · rw [dite_eq_left hpos]
        cases b <;>
          simp only [↓reduceIte, Bool.false_eq_true, Unbounded.Op.arity, hpos, true_and] <;>
          exact ⟨fun ⟨hj, hw⟩ => ⟨by omega, hw.symm⟩, fun ⟨hj, hw⟩ => ⟨by omega, hw.symm⟩⟩
      · rw [dite_eq_right hpos]
        simp only [Unbounded.Op.arity, hpos, false_and, iff_false, not_exists]
        intro hj; omega
    | falsum | eq _ _ | lt _ _ | le _ _ | bit _ _ =>
      dsimp only [flatGateLineOfNode]
      simp only [nodeEdgeMatch, Bool.false_eq_true, iff_false, not_exists]
      split_ifs <;> (intro hj; simp only [Unbounded.Op.arity] at hj; omega)
  | not _ c =>
    simp only [flatGateLineOfNode, nodeEdgeMatch, Unbounded.Op.arity, Wire.toNat_gate,
      Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun ⟨hj, hw⟩ => ⟨by omega, hw.symm⟩, fun ⟨hj, hw⟩ => ⟨by omega, hw.symm⟩⟩
  | or _ l r =>
    simp only [flatGateLineOfNode, nodeEdgeMatch, Unbounded.Op.arity, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨hj, hw⟩
      by_cases hj0 : j = 0
      · simp only [hj0, ↓reduceIte, Wire.toNat_gate] at hw
        exact Or.inl ⟨hj0, hw.symm⟩
      · simp only [hj0, ↓reduceIte, Wire.toNat_gate] at hw
        exact Or.inr ⟨by omega, hw.symm⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨by decide, rfl⟩
      · exact ⟨by decide, rfl⟩
  | all m b =>
    simp only [flatGateLineOfNode, nodeEdgeMatch, Unbounded.Op.arity, Wire.toNat_gate,
      Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun ⟨hj, hw⟩ => ⟨hj, hw.symm⟩, fun ⟨hj, hw⟩ => ⟨hj, hw.symm⟩⟩

private theorem wire_ne_gate_of_letter {n g : ℕ} (b : Bool) (pos : ℕ) [hdec : Decidable (pos < n)] :
    let line : Line Unbounded.signature n g :=
      if hpos : pos < n then
        if b then ⟨.and 1, fun _ => .input ⟨pos, hpos⟩⟩
        else ⟨.not, fun _ => .input ⟨pos, hpos⟩⟩
      else ⟨.or 0, Fin.elim0⟩
    ∀ (a : Fin line.op.arity) (j : Fin g), line.wires a ≠ .gate j := by
  cases hdec with
  | isFalse _ =>
    intro _ a
    exact a.elim0
  | isTrue _ =>
    cases b <;> (intro _ _ _ h; cases h)

private theorem flatGateLineOfNode_gate_div_lt (K n g : ℕ) (node : FlatNode)
    (hv : node.Valid K (g / 2 ^ (K * Nat.size n)))
    (a : Fin (flatGateLineOfNode K n g node hv).op.arity) (j : Fin g)
    (hw : (flatGateLineOfNode K n g node hv).wires a = .gate j) :
    j.val / 2 ^ (K * Nat.size n) < g / 2 ^ (K * Nat.size n) := by
  cases node with
  | atom _ a' =>
    cases a' with
    | letter b t =>
      exact False.elim (wire_ne_gate_of_letter b (t.evalNat n (gateCoord (Nat.size n) g)) a j hw)
    | falsum | eq _ _ | lt _ _ | le _ _ | bit _ _ =>
      dsimp only [flatGateLineOfNode] at a
      split_ifs at a <;> exact a.elim0
  | not _ c =>
    dsimp only [flatGateLineOfNode] at hw
    have hjv : j.val = c * 2 ^ (K * Nat.size n) + g % 2 ^ (K * Nat.size n) :=
      (congrArg Fin.val (Wire.gate.inj hw)).symm
    rw [hjv, mul_add_div_right (by positivity), Nat.div_eq_of_lt (Nat.mod_lt _ (by positivity)),
      Nat.add_zero]
    exact hv.2
  | or _ l r =>
    dsimp only [flatGateLineOfNode] at hw
    split_ifs at hw
    · have hjv : j.val = l * 2 ^ (K * Nat.size n) + g % 2 ^ (K * Nat.size n) :=
        (congrArg Fin.val (Wire.gate.inj hw)).symm
      rw [hjv, mul_add_div_right (by positivity), Nat.div_eq_of_lt (Nat.mod_lt _ (by positivity)),
        Nat.add_zero]
      exact hv.2.1
    · have hjv : j.val = r * 2 ^ (K * Nat.size n) + g % 2 ^ (K * Nat.size n) :=
        (congrArg Fin.val (Wire.gate.inj hw)).symm
      rw [hjv, mul_add_div_right (by positivity), Nat.div_eq_of_lt (Nat.mod_lt _ (by positivity)),
        Nat.add_zero]
      exact hv.2.2
  | all m b =>
    dsimp only [flatGateLineOfNode] at hw
    have hjv : j.val = b * 2 ^ (K * Nat.size n) +
        (a.val * 2 ^ (m * Nat.size n) + g % 2 ^ (m * Nat.size n)) :=
      (congrArg Fin.val (Wire.gate.inj hw)).symm
    have ha_lt : a.val < n := a.isLt
    have hlow := allChildGate_low_lt (w := Nat.size n) (K := K) (m := m) (j := a.val) (g := g)
      hv.1 (lt_trans ha_lt (Nat.lt_size_self n))
    rw [hjv, mul_add_div_right (by positivity), Nat.div_eq_of_lt hlow, Nat.add_zero]
    exact hv.2

private def flatGateLine (nodes : List FlatNode) (K : ℕ)
    (hvalid : ∀ i (hi : i < nodes.length), FlatNode.Valid K i nodes[i])
    (n : ℕ) (k : Fin (nodes.length * 2 ^ (K * Nat.size n))) :
    Line Unbounded.signature n k.val :=
  have hid : k.val / 2 ^ (K * Nat.size n) < nodes.length :=
    (Nat.div_lt_iff_lt_mul (by positivity)).mpr k.isLt
  flatGateLineOfNode K n k.val nodes[k.val / 2 ^ (K * Nat.size n)] (hvalid _ hid)

private def flatCircuit (nodes : List FlatNode) (K : ℕ)
    (hvalid : ∀ i (hi : i < nodes.length), FlatNode.Valid K i nodes[i])
    (hne : 0 < nodes.length) (n : ℕ) : Circuit Unbounded.signature n 1 where
  size := nodes.length * 2 ^ (K * Nat.size n)
  program := programOfLines (flatGateLine nodes K hvalid n)
  outputs := fun _ =>
    .gate ⟨(nodes.length - 1) * 2 ^ (K * Nat.size n),
      Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)⟩

private theorem flatCircuit_fanInAtMost (nodes : List FlatNode) (K : ℕ)
    (hvalid : ∀ i (hi : i < nodes.length), FlatNode.Valid K i nodes[i])
    (hne : 0 < nodes.length) (n : ℕ) :
    (flatCircuit nodes K hvalid hne n).FanInAtMost (n + 2) := by
  rw [Circuit.FanInAtMost, Program.fanInAtMost_iff]
  intro k
  change ((programOfLines (flatGateLine nodes K hvalid n)).lines k).op.arity ≤ n + 2
  rw [programOfLines_lines_op (flatGateLine nodes K hvalid n) k]
  exact flatGateLineOfNode_arity_le K n k.val _ _

private theorem flatCircuit_depth_le (nodes : List FlatNode) (K : ℕ)
    (hvalid : ∀ i (hi : i < nodes.length), FlatNode.Valid K i nodes[i])
    (hne : 0 < nodes.length) (n : ℕ) :
    (flatCircuit nodes K hvalid hne n).depth ≤ nodes.length := by
  set w := Nat.size n
  set stride := 2 ^ (K * w)
  set f := flatGateLine nodes K hvalid n
  have hgate : ∀ id : ℕ, ∀ k : Fin (nodes.length * stride),
      k.val / stride = id → (programOfLines f).depths k ≤ id + 1 := by
    intro id
    induction id using Nat.strong_induction_on with
    | _ id ih =>
      intro k hk
      rw [Program.depths_eq_depth_lines (programOfLines f) k, ← Line.depthWith_one,
        Line.depthWith_eq_sup]
      simp only [Pi.one_apply]
      have hsup : (Finset.univ.sup fun a =>
          (programOfLines f).wireDepths (((programOfLines f).lines k).wires a)) ≤ id := by
        refine Finset.sup_le fun a _ => ?_
        have ha2 : a.val < (f k).op.arity := by
          rw [← programOfLines_lines_op f k]; exact a.isLt
        have hwa_nat := programOfLines_lines_wires_toNat f k a.val a.isLt ha2
        cases hw : ((programOfLines f).lines k).wires a with
        | input i =>
          simp only [Program.wireDepths_input, Nat.zero_le]
        | gate j =>
          rw [hw, Wire.toNat_gate] at hwa_nat
          simp only [Program.wireDepths_gateWire]
          cases hwf : (f k).wires ⟨a.val, ha2⟩ with
          | input i =>
            rw [hwf, Wire.toNat_input] at hwa_nat
            have := i.isLt
            omega
          | gate j' =>
            rw [hwf, Wire.toNat_gate] at hwa_nat
            have hj_eq : j.val = j'.val := by omega
            have hj_lt : j.val / stride < id := by
              rw [hj_eq, ← hk]
              exact flatGateLineOfNode_gate_div_lt K n k.val _ _ ⟨a.val, ha2⟩ j' hwf
            exact Nat.le_of_lt_succ (Nat.lt_of_le_of_lt (ih (j.val / stride) hj_lt j rfl)
              (Nat.succ_lt_succ hj_lt))
      exact Nat.add_le_add_right hsup 1
  rw [Circuit.depth_le_iff]
  intro o
  change (programOfLines f).depths ⟨(nodes.length - 1) * stride,
    Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)⟩ ≤ nodes.length
  have hdiv : (nodes.length - 1) * stride / stride = nodes.length - 1 :=
    Nat.mul_div_cancel _ (by positivity)
  have hle := hgate (nodes.length - 1) ⟨(nodes.length - 1) * stride,
    Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)⟩ hdiv
  omega

/-! #### Compilation correctness and semantic equivalence -/

private theorem compileAcc_prefix_length (acc : List FlatNode) {m : ℕ} (φ : FOAst m) :
    acc <+: (compileAcc acc φ).1 ∧ (compileAcc acc φ).2 + 1 = (compileAcc acc φ).1.length := by
  induction φ generalizing acc with
  | atom a =>
    exact ⟨List.prefix_append _ _, by
      simp only [compileAcc, List.length_append, List.length_singleton]⟩
  | not ψ ih =>
    obtain ⟨hp, _⟩ := ih acc
    exact ⟨hp.trans (List.prefix_append _ _), by
      simp only [compileAcc, List.length_append, List.length_singleton]⟩
  | or ψ₁ ψ₂ ih₁ ih₂ =>
    obtain ⟨hp₁, _⟩ := ih₁ acc
    obtain ⟨hp₂, _⟩ := ih₂ (compileAcc acc ψ₁).1
    exact ⟨hp₁.trans (hp₂.trans (List.prefix_append _ _)), by
      simp only [compileAcc, List.length_append, List.length_singleton]⟩
  | all ψ ih =>
    obtain ⟨hp, _⟩ := ih acc
    exact ⟨hp.trans (List.prefix_append _ _), by
      simp only [compileAcc, List.length_append, List.length_singleton]⟩

private theorem compileAcc_valid (acc : List FlatNode) {m : ℕ} (φ : FOAst m) :
    (∀ i (hi : i < acc.length), FlatNode.Valid (maxListArity acc) i acc[i]) →
    ∀ i (hi : i < (compileAcc acc φ).1.length),
      FlatNode.Valid (maxListArity (compileAcc acc φ).1) i (compileAcc acc φ).1[i] := by
  have hmono {K₁ K₂ idx : ℕ} {node : FlatNode} (hK : K₁ ≤ K₂) (hv : node.Valid K₁ idx) :
      node.Valid K₂ idx := by
    cases node with
    | atom _ _ => exact hv.trans hK
    | not _ _ | or _ _ _ | all _ _ => exact ⟨hv.1.trans hK, hv.2⟩
  have happend (l : List FlatNode) (node : FlatNode)
      (hl : ∀ i (hi : i < l.length), FlatNode.Valid (maxListArity l) i l[i])
      (hnode : FlatNode.Valid node.maxArity l.length node)
      (i : ℕ) (hi : i < (l ++ [node]).length) :
      FlatNode.Valid (maxListArity (l ++ [node])) i (l ++ [node])[i] := by
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hlt : i < l.length
    · rw [List.getElem_append_left hlt]
      exact hmono (by
        simp only [maxListArity, List.foldl_append, List.foldl_cons, List.foldl_nil]
        exact le_max_left _ _) (hl i hlt)
    · obtain rfl : i = l.length := by omega
      rw [List.getElem_append_right le_rfl]
      simpa only [Nat.sub_self, List.getElem_singleton] using
        hmono (le_maxListArity_of_mem (List.mem_append_right l (List.mem_singleton_self node)))
          hnode
  induction φ generalizing acc with
  | @atom m a =>
    intro hacc
    exact happend acc (.atom m a) hacc le_rfl
  | @not m ψ ih =>
    intro hacc
    have hlen₁ := (compileAcc_prefix_length acc ψ).2
    have hacc₁ := ih acc hacc
    rcases h1 : compileAcc acc ψ with ⟨l₁, idx₁⟩
    rw [h1] at hlen₁ hacc₁
    simpa only [compileAcc, h1] using
      happend l₁ (.not m idx₁) hacc₁ ⟨le_rfl, by dsimp only at hlen₁; omega⟩
  | @or m ψ₁ ψ₂ ih₁ ih₂ =>
    intro hacc
    have hlen₁ := (compileAcc_prefix_length acc ψ₁).2
    have hacc₁ := ih₁ acc hacc
    rcases h1 : compileAcc acc ψ₁ with ⟨l₁, idx₁⟩
    rw [h1] at hlen₁ hacc₁
    obtain ⟨hp₂, hlen₂⟩ := compileAcc_prefix_length l₁ ψ₂
    have hacc₂ := ih₂ l₁ hacc₁
    rcases h2 : compileAcc l₁ ψ₂ with ⟨l₂, idx₂⟩
    rw [h2] at hp₂ hlen₂ hacc₂
    have hle12 : l₁.length ≤ l₂.length := hp₂.length_le
    simpa only [compileAcc, h1, h2] using
      happend l₂ (.or m idx₁ idx₂) hacc₂
        ⟨le_rfl, by dsimp only at hlen₁; omega, by dsimp only at hlen₂; omega⟩
  | @all m ψ ih =>
    intro hacc
    have hlen₁ := (compileAcc_prefix_length acc ψ).2
    have hacc₁ := ih acc hacc
    rcases h1 : compileAcc acc ψ with ⟨l₁, idx₁⟩
    rw [h1] at hlen₁ hacc₁
    simpa only [compileAcc, h1] using
      happend l₁ (.all m idx₁) hacc₁ ⟨le_rfl, by dsimp only at hlen₁; omega⟩

private theorem eval_dite_line {n k g : ℕ} {p : Program Unbounded.signature n k}
    {x : Fin n → Bool} {P : Prop} [hdec : Decidable P]
    (hP : P) (l₁ : P → Line Unbounded.signature n g) (l₂ : ¬P → Line Unbounded.signature n g)
    (hg : g ≤ k) :
    Unbounded.interpretation (if h : P then l₁ h else l₂ h).op
      (fun a => p.trace Unbounded.interpretation x
        (Wire.ofNat ((if h : P then l₁ h else l₂ h).wires a).toNat
          (lt_of_lt_of_le ((if h : P then l₁ h else l₂ h).wires a).toNat_lt
            (Nat.add_le_add_left hg n)))) =
    Unbounded.interpretation (l₁ hP).op
      (fun a => p.trace Unbounded.interpretation x
        (Wire.ofNat ((l₁ hP).wires a).toNat
          (lt_of_lt_of_le ((l₁ hP).wires a).toNat_lt (Nat.add_le_add_left hg n)))) := by
  match hdec with
  | isFalse hnp => exact absurd hP hnp
  | isTrue _ => rfl

private theorem eval_ite_line {n k g : ℕ} {p : Program Unbounded.signature n k}
    {x : Fin n → Bool} {c : Bool} (l₁ l₂ : Line Unbounded.signature n g) (hg : g ≤ k) :
    Unbounded.interpretation (if c = true then l₁ else l₂).op
      (fun a => p.trace Unbounded.interpretation x
        (Wire.ofNat ((if c = true then l₁ else l₂).wires a).toNat
          (lt_of_lt_of_le ((if c = true then l₁ else l₂).wires a).toNat_lt
            (Nat.add_le_add_left hg n)))) =
    if c = true then
      Unbounded.interpretation l₁.op
        (fun a => p.trace Unbounded.interpretation x
          (Wire.ofNat (l₁.wires a).toNat
            (lt_of_lt_of_le (l₁.wires a).toNat_lt (Nat.add_le_add_left hg n))))
    else
      Unbounded.interpretation l₂.op
        (fun a => p.trace Unbounded.interpretation x
          (Wire.ofNat (l₂.wires a).toNat
            (lt_of_lt_of_le (l₂.wires a).toNat_lt (Nat.add_le_add_left hg n)))) := by
  cases c <;> rfl

private theorem trace_programOfLines_eq {σ : Signature} {n N : ℕ}
    (f : ∀ k : Fin N, Line σ n k.val) (I : Interpretation σ Bool) (x : Fin n → Bool)
    (g : Fin N) (line : Line σ n g.val) (hfl : f g = line) :
    (programOfLines f).trace I x (.gate g) =
      I line.op fun a => (programOfLines f).trace I x
        (Wire.ofNat (line.wires a).toNat
          (lt_of_lt_of_le (line.wires a).toNat_lt
            (Nat.add_le_add_left (Nat.le_of_lt g.isLt) n))) := by
  rw [Program.trace_gate]
  have hop : ((programOfLines f).lines g).op = line.op :=
    (programOfLines_lines_op f g).trans (congrArg Line.op hfl)
  have hw (j : ℕ) (h1 : j < σ.Arity ((programOfLines f).lines g).op) (h2 : j < σ.Arity line.op) :
      (((programOfLines f).lines g).wires ⟨j, h1⟩).toNat = (line.wires ⟨j, h2⟩).toNat := by
    refine (programOfLines_lines_wires_toNat f g j h1 (by rw [hfl]; exact h2)).trans ?_
    revert h2
    generalize f g = L' at hfl
    subst hfl
    intro h2
    rfl
  revert hop hw
  generalize (programOfLines f).lines g = L
  rcases L with ⟨opL, wiresL⟩
  rcases line with ⟨opF, wiresF⟩
  intro hop hw
  dsimp only at hop
  subst hop
  congr 1
  funext a
  congr 1
  apply Wire.toNat_injective
  rw [Wire.toNat_ofNat]
  exact hw a.val a.isLt a.isLt

private theorem eval_flatGateLineOfNode_static {K n k g m : ℕ}
    {p : Program Unbounded.signature n k} {x : Fin n → Bool} {a : FOAtom m}
    (ha : ∀ b t, a ≠ .letter b t)
    (hv : (FlatNode.atom m a).Valid K (g / 2 ^ (K * Nat.size n))) (hg : g ≤ k) :
    Unbounded.interpretation (flatGateLineOfNode K n g (.atom m a) hv).op
      (fun i => p.trace Unbounded.interpretation x
        (Wire.ofNat ((flatGateLineOfNode K n g (.atom m a) hv).wires i).toNat
          (lt_of_lt_of_le ((flatGateLineOfNode K n g (.atom m a) hv).wires i).toNat_lt
            (Nat.add_le_add_left hg n)))) =
    evalStaticAtom n (gateCoord (Nat.size n) g) a := by
  cases a with
  | letter b t => exact absurd rfl (ha b t)
  | falsum => exact decide_eq_false fun ⟨j, _⟩ => j.elim0
  | eq t₁ t₂ | lt t₁ t₂ | le t₁ t₂ | bit t₁ t₂ =>
    dsimp only [flatGateLineOfNode]
    rw [eval_ite_line _ _ hg]
    cases evalStaticAtom n (gateCoord (Nat.size n) g) _
    · simp only [Bool.false_eq_true, ↓reduceIte, Unbounded.interpretation_or]
      exact decide_eq_false fun ⟨j, _⟩ => j.elim0
    · simp only [↓reduceIte, Unbounded.interpretation_and]
      exact decide_eq_true fun j => j.elim0

private theorem flatCircuit_eval_compileAcc {nodes : List FlatNode} {K : ℕ}
    (hvalid : ∀ i (hi : i < nodes.length), FlatNode.Valid K i nodes[i])
    {n : ℕ} (hn : 2 ≤ n) (x : BitString n) :
    ∀ {m : ℕ} (φ : FOAst m) (acc : List FlatNode),
      (compileAcc acc φ).1 <+: nodes →
      ∀ (v : Fin m → Fin n) (g : Fin (nodes.length * 2 ^ (K * Nat.size n))),
        g.val / 2 ^ (K * Nat.size n) = (compileAcc acc φ).2 →
        (∀ r : Fin m, gateCoord (Nat.size n) g.val r.val = (v r).val) →
        (programOfLines (flatGateLine nodes K hvalid n)).trace Unbounded.interpretation x
          (.gate g) = φ.eval n x v := by
  have hwire_in (u : ℕ) (hu : u < n) (hi : u < n + nodes.length * 2 ^ (K * Nat.size n)) :
      (Wire.ofNat u hi : Wire n (nodes.length * 2 ^ (K * Nat.size n))) = .input ⟨u, hu⟩ :=
    Wire.toNat_injective (by simp only [Wire.toNat_ofNat, Wire.toNat_input])
  have hwire_gate (u : ℕ) (hu : u < nodes.length * 2 ^ (K * Nat.size n))
      (h : n + u < n + nodes.length * 2 ^ (K * Nat.size n)) :
      (Wire.ofNat (n + u) h : Wire n (nodes.length * 2 ^ (K * Nat.size n))) = .gate ⟨u, hu⟩ :=
    Wire.toNat_injective (by simp only [Wire.toNat_ofNat, Wire.toNat_gate])
  have htrace_of_node (g : Fin (nodes.length * 2 ^ (K * Nat.size n))) (node : FlatNode)
      (hnd : nodes[g.val / 2 ^ (K * Nat.size n)]'
        ((Nat.div_lt_iff_lt_mul (by positivity)).mpr g.isLt) = node)
      (hv : node.Valid K (g.val / 2 ^ (K * Nat.size n))) :
      (programOfLines (flatGateLine nodes K hvalid n)).trace Unbounded.interpretation x (.gate g) =
        Unbounded.interpretation (flatGateLineOfNode K n g.val node hv).op fun a =>
          (programOfLines (flatGateLine nodes K hvalid n)).trace Unbounded.interpretation x
            (Wire.ofNat ((flatGateLineOfNode K n g.val node hv).wires a).toNat
              (lt_of_lt_of_le ((flatGateLineOfNode K n g.val node hv).wires a).toNat_lt
                (Nat.add_le_add_left (Nat.le_of_lt g.isLt) n))) := by
    refine trace_programOfLines_eq (flatGateLine nodes K hvalid n) Unbounded.interpretation x g _ ?_
    unfold flatGateLine
    dsimp only
    generalize_proofs h1 h2
    revert h2
    rw [hnd]
    intro h2
    rfl
  have htrace_append (l : List FlatNode) (node : FlatNode) (hpref : l ++ [node] <+: nodes)
      (g : Fin (nodes.length * 2 ^ (K * Nat.size n)))
      (hgid : g.val / 2 ^ (K * Nat.size n) = l.length) :
      ∃ hv : node.Valid K (g.val / 2 ^ (K * Nat.size n)),
        (programOfLines (flatGateLine nodes K hvalid n)).trace Unbounded.interpretation x
          (.gate g) =
        Unbounded.interpretation (flatGateLineOfNode K n g.val node hv).op fun a =>
          (programOfLines (flatGateLine nodes K hvalid n)).trace Unbounded.interpretation x
            (Wire.ofNat ((flatGateLineOfNode K n g.val node hv).wires a).toNat
              (lt_of_lt_of_le ((flatGateLineOfNode K n g.val node hv).wires a).toNat_lt
                (Nat.add_le_add_left (Nat.le_of_lt g.isLt) n))) := by
    have hlt := (Nat.div_lt_iff_lt_mul (by positivity)).mpr g.isLt
    have hget := List.IsPrefix.getElem hpref (i := l.length)
      (by simp only [List.length_append, List.length_singleton]; omega)
    have hcomp : (l ++ [node])[l.length]'(by
        simp only [List.length_append, List.length_singleton]; omega) = node := by
      simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton]
    have hnode : nodes[g.val / 2 ^ (K * Nat.size n)]'hlt = node := by
      simpa only [hgid] using hget.symm.trans hcomp
    have hv : node.Valid K (g.val / 2 ^ (K * Nat.size n)) := hnode ▸ hvalid _ hlt
    exact ⟨hv, htrace_of_node g node hnode hv⟩
  have heval_child {m : ℕ} {ψ : FOAst m} {acc' : List FlatNode}
      (ih : ∀ acc, (compileAcc acc ψ).1 <+: nodes → ∀ (v : Fin m → Fin n)
        (g : Fin (nodes.length * 2 ^ (K * Nat.size n))),
        g.val / 2 ^ (K * Nat.size n) = (compileAcc acc ψ).2 →
        (∀ r : Fin m, gateCoord (Nat.size n) g.val r.val = (v r).val) →
        (programOfLines (flatGateLine nodes K hvalid n)).trace Unbounded.interpretation x
          (.gate g) = ψ.eval n x v)
      (hpref' : (compileAcc acc' ψ).1 <+: nodes) (v : Fin m → Fin n)
      (g : Fin (nodes.length * 2 ^ (K * Nat.size n))) (hvm : m ≤ K)
      (henv : ∀ r : Fin m, gateCoord (Nat.size n) g.val r.val = (v r).val) {idx : ℕ}
      (hidx : (compileAcc acc' ψ).2 = idx) (hc_lt : idx < g.val / 2 ^ (K * Nat.size n)) :
      ∃ hcg : idx * 2 ^ (K * Nat.size n) + g.val % 2 ^ (K * Nat.size n) <
          nodes.length * 2 ^ (K * Nat.size n),
        (programOfLines (flatGateLine nodes K hvalid n)).trace Unbounded.interpretation x
          (.gate ⟨idx * 2 ^ (K * Nat.size n) + g.val % 2 ^ (K * Nat.size n), hcg⟩) =
        ψ.eval n x v := by
    have hcg := lt_trans (childGate_lt_parent hc_lt rfl) g.isLt
    refine ⟨hcg, ih acc' hpref' v ⟨_, hcg⟩ ?_ fun r => ?_⟩
    · dsimp only
      rw [mul_add_div_right (by positivity), Nat.div_eq_of_lt (Nat.mod_lt _ (by positivity)),
        Nat.add_zero, hidx]
    · have hrK : r.val < K := lt_of_lt_of_le r.isLt hvm
      dsimp only
      rw [gateCoord_mul_two_pow_add hrK, gateCoord_mod_two_pow hrK]
      exact henv r
  intro m φ
  induction φ with
  | @atom m a =>
    intro acc hpref v g hgid henv
    obtain ⟨hv, htr⟩ := htrace_append acc (.atom m a) hpref g hgid
    have hterm_eq (t : SimpleTerm m) :
        t.evalNat n (gateCoord (Nat.size n) g.val) =
          t.evalNat n (fun r => if h : r < m then (v ⟨r, h⟩).val else 0) := by
      cases t with
      | var i => simp only [SimpleTerm.evalNat, i.isLt, ↓reduceDIte]; exact henv i
      | zero | one | max => rfl
    rw [htr]
    cases a with
    | letter b t =>
      have ht_lt : t.evalNat n (gateCoord (Nat.size n) g.val) < n := by
        rw [hterm_eq]
        cases t with
        | var i => simp only [SimpleTerm.evalNat, i.isLt, ↓reduceDIte]; exact (v i).isLt
        | zero | one | max => simp only [SimpleTerm.evalNat]; omega
      have ht_lt' : t.evalNat n (fun r => if h : r < m then (v ⟨r, h⟩).val else 0) < n := by
        rwa [← hterm_eq]
      dsimp only [flatGateLineOfNode, FOAst.eval, FOAtom.eval]
      rw [eval_dite_line ht_lt _ _ (Nat.le_of_lt g.isLt),
        eval_ite_line _ _ (Nat.le_of_lt g.isLt), dite_eq_left ht_lt']
      have hfin_pos :
          (⟨t.evalNat n (gateCoord (Nat.size n) g.val), ht_lt⟩ : Fin n) =
            ⟨t.evalNat n (fun r => if h : r < m then (v ⟨r, h⟩).val else 0), ht_lt'⟩ :=
        Fin.ext (hterm_eq t)
      cases b with
      | true =>
        simp only [↓reduceIte, Unbounded.interpretation_and, Wire.toNat_input, Fin.forall_fin_one]
        rw [hwire_in _ ht_lt, Program.trace_input, hfin_pos]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Unbounded.interpretation_not, Wire.toNat_input]
        rw [hwire_in _ ht_lt, Program.trace_input, hfin_pos]
        cases x ⟨t.evalNat n (fun r => if h : r < m then (v ⟨r, h⟩).val else 0), ht_lt'⟩ <;> rfl
    | falsum =>
      rw [eval_flatGateLineOfNode_static (by nofun) hv (Nat.le_of_lt g.isLt)]
      rfl
    | eq t₁ t₂ | lt t₁ t₂ | le t₁ t₂ | bit t₁ t₂ =>
      rw [eval_flatGateLineOfNode_static (by nofun) hv (Nat.le_of_lt g.isLt)]
      simp only [evalStaticAtom, FOAst.eval, FOAtom.eval, hterm_eq]
  | @not m ψ ih =>
    intro acc hpref v g hgid henv
    have hlen₁ := (compileAcc_prefix_length acc ψ).2
    rcases h1 : compileAcc acc ψ with ⟨l₁, idx₁⟩
    rw [h1] at hlen₁
    dsimp only at hlen₁
    simp only [compileAcc, h1] at hpref hgid
    have hpref₁ : (compileAcc acc ψ).1 <+: nodes := by
      rw [h1]; exact (List.prefix_append l₁ [.not m idx₁]).trans hpref
    obtain ⟨hv, htr⟩ := htrace_append l₁ (.not m idx₁) hpref g hgid
    obtain ⟨hcg_lt, hchild⟩ := heval_child ih hpref₁ v g hv.1 henv
      (by rw [h1]) (by omega)
    rw [htr]
    dsimp only [flatGateLineOfNode, FOAst.eval]
    simp only [Unbounded.interpretation_not, Wire.toNat_gate, hwire_gate _ hcg_lt, hchild]
  | @or m ψ₁ ψ₂ ih₁ ih₂ =>
    intro acc hpref v g hgid henv
    have hlen₁ := (compileAcc_prefix_length acc ψ₁).2
    rcases h1 : compileAcc acc ψ₁ with ⟨l₁, idx₁⟩
    rw [h1] at hlen₁
    dsimp only at hlen₁
    obtain ⟨hp₂, hlen₂⟩ := compileAcc_prefix_length l₁ ψ₂
    rcases h2 : compileAcc l₁ ψ₂ with ⟨l₂, idx₂⟩
    rw [h2] at hp₂ hlen₂
    dsimp only at hp₂ hlen₂
    simp only [compileAcc, h1, h2] at hpref hgid
    have hpref₂ : (compileAcc l₁ ψ₂).1 <+: nodes := by
      rw [h2]; exact (List.prefix_append l₂ [.or m idx₁ idx₂]).trans hpref
    have hpref₁ : (compileAcc acc ψ₁).1 <+: nodes := by
      rw [h1]; exact hp₂.trans (by rwa [h2] at hpref₂)
    obtain ⟨hv, htr⟩ := htrace_append l₂ (.or m idx₁ idx₂) hpref g hgid
    have hle12 : l₁.length ≤ l₂.length := hp₂.length_le
    obtain ⟨hlg_lt, hleft⟩ := heval_child ih₁ hpref₁ v g hv.1 henv
      (by rw [h1]) (by omega)
    obtain ⟨hrg_lt, hright⟩ := heval_child ih₂ hpref₂ v g hv.1 henv
      (by rw [h2]) (by omega)
    rw [htr]
    dsimp only [flatGateLineOfNode, FOAst.eval]
    simp only [Unbounded.interpretation_or]
    rw [Bool.eq_iff_iff, decide_eq_true_eq, Bool.or_eq_true, Fin.exists_fin_two]
    simp only [Fin.val_zero, ↓reduceIte, Fin.val_one, Nat.one_ne_zero, Wire.toNat_gate,
      hwire_gate _ hlg_lt, hwire_gate _ hrg_lt, hleft, hright]
  | @all m ψ ih =>
    intro acc hpref v g hgid henv
    have hlen₁ := (compileAcc_prefix_length acc ψ).2
    rcases h1 : compileAcc acc ψ with ⟨l₁, idx₁⟩
    rw [h1] at hlen₁
    dsimp only at hlen₁
    simp only [compileAcc, h1] at hpref hgid
    have hpref₁ : (compileAcc acc ψ).1 <+: nodes := by
      rw [h1]; exact (List.prefix_append l₁ [.all m idx₁]).trans hpref
    obtain ⟨hv, htr⟩ := htrace_append l₁ (.all m idx₁) hpref g hgid
    have hvm : m + 1 ≤ K := hv.1
    rw [htr]
    dsimp only [flatGateLineOfNode, FOAst.eval]
    simp only [Unbounded.interpretation_and, Wire.toNat_gate]
    congr 1
    refine propext (forall_congr' fun j => ?_)
    have hlow := allChildGate_low_lt (w := Nat.size n) (K := K) (m := m) (j := j.val) (g := g.val)
      hvm (lt_trans j.isLt (Nat.lt_size_self n))
    have hcg_lt : idx₁ * 2 ^ (K * Nat.size n) +
        (j.val * 2 ^ (m * Nat.size n) + g.val % 2 ^ (m * Nat.size n)) <
        nodes.length * 2 ^ (K * Nat.size n) :=
      lt_trans (allChildGate_lt_parent (by omega) rfl hvm (lt_trans j.isLt (Nat.lt_size_self n)))
        g.isLt
    rw [hwire_gate _ hcg_lt]
    have hchild := ih acc hpref₁ (Fin.snoc v j) ⟨_, hcg_lt⟩
      (by
        rw [h1]
        dsimp only
        rw [mul_add_div_right (by positivity), Nat.div_eq_of_lt hlow, Nat.add_zero])
      (fun r => by
        refine Fin.lastCases ?_ (fun r' => ?_) r
        · simp only [Fin.snoc_last, Fin.val_last]
          rw [gateCoord_mul_two_pow_add (by omega : m < K), gateCoord,
            mul_add_div_right (by positivity), Nat.div_eq_of_lt (Nat.mod_lt _ (by positivity)),
            Nat.add_zero, Nat.mod_eq_of_lt (lt_trans j.isLt (Nat.lt_size_self n))]
        · simp only [Fin.snoc_castSucc, Fin.val_castSucc]
          have hrew : idx₁ * 2 ^ (K * Nat.size n) +
                (j.val * 2 ^ (m * Nat.size n) + g.val % 2 ^ (m * Nat.size n)) =
              (idx₁ * 2 ^ ((K - m) * Nat.size n) + j.val) * 2 ^ (m * Nat.size n) +
              g.val % 2 ^ (m * Nat.size n) := by
            calc idx₁ * 2 ^ (K * Nat.size n) +
                  (j.val * 2 ^ (m * Nat.size n) + g.val % 2 ^ (m * Nat.size n))
                = idx₁ * (2 ^ ((K - m) * Nat.size n) * 2 ^ (m * Nat.size n)) +
                  (j.val * 2 ^ (m * Nat.size n) + g.val % 2 ^ (m * Nat.size n)) := by
                    congr 2
                    rw [← pow_add, ← Nat.add_mul, Nat.sub_add_cancel (by omega)]
              _ = _ := by ring
          change gateCoord (Nat.size n)
            (idx₁ * 2 ^ (K * Nat.size n) +
              (j.val * 2 ^ (m * Nat.size n) + g.val % 2 ^ (m * Nat.size n))) r'.val = _
          rw [hrew, gateCoord_mul_two_pow_add r'.isLt, gateCoord_mod_two_pow r'.isLt]
          exact henv r')
    rw [hchild]

/-! #### Linear-time DCL decider for compiled `FlatNode` circuits -/

private theorem deg_evalTerm (n_fn g_fn : TC0DCLQuery → ℕ)
    (hn : ComputableInDegree n_fn encTC0DCLQuery encNat 1 1)
    (hg : ComputableInDegree g_fn encTC0DCLQuery encNat 1 1)
    {m : ℕ} (t : SimpleTerm m) :
    ComputableInDegree (fun q => t.evalNat (n_fn q) (gateCoord (Nat.size (n_fn q)) (g_fn q)))
      encTC0DCLQuery encNat 1 1 := by
  cases t with
  | var i =>
    have hw : ComputableInDegree (fun q => Nat.size (n_fn q)) encTC0DCLQuery encUnary 1 1 :=
      deg_comp11 deg_natSizeUnary hn
    have hrw : ComputableInDegree (fun q => i.val * Nat.size (n_fn q))
        encTC0DCLQuery encUnary 1 1 :=
      deg_comp11 (deg_unaryConstMul i.val) hw
    have hdiv : ComputableInDegree (fun q => g_fn q / 2 ^ (i.val * Nat.size (n_fn q)))
        encTC0DCLQuery encNat 1 1 :=
      deg_comp11 deg_shiftRightNat (hg.prod hrw)
    exact deg_comp11 deg_modTwoPowNat (hdiv.prod hw)
  | zero => exact deg_const1 0
  | one => exact deg_const1 1
  | max => exact deg_comp11 ComputableInDegree.natPred hn

private theorem deg_evalStaticAtom (n_fn g_fn : TC0DCLQuery → ℕ)
    (hn : ComputableInDegree n_fn encTC0DCLQuery encNat 1 1)
    (hg : ComputableInDegree g_fn encTC0DCLQuery encNat 1 1)
    {m : ℕ} (a : FOAtom m) :
    ComputableInDegree (fun q => evalStaticAtom (n_fn q) (gateCoord (Nat.size (n_fn q)) (g_fn q)) a)
      encTC0DCLQuery encBool 1 1 := by
  cases a with
  | falsum | letter _ _ => exact deg_const1 false
  | eq t₁ t₂ => exact deg_natEq (deg_evalTerm n_fn g_fn hn hg t₁) (deg_evalTerm n_fn g_fn hn hg t₂)
  | lt t₁ t₂ => exact deg_natLt (deg_evalTerm n_fn g_fn hn hg t₁) (deg_evalTerm n_fn g_fn hn hg t₂)
  | le t₁ t₂ => exact deg_natLe (deg_evalTerm n_fn g_fn hn hg t₁) (deg_evalTerm n_fn g_fn hn hg t₂)
  | bit t₁ t₂ =>
    exact deg_bin11 deg_natTestBit
      (deg_evalTerm n_fn g_fn hn hg t₁) (deg_evalTerm n_fn g_fn hn hg t₂)

private def dclNodeList (K : ℕ) (matchNode : FlatNode → TC0DCLQuery → Bool) :
    List (FlatNode × ℕ) → TC0DCLQuery → Bool
  | [], _ => false
  | (node, idx) :: rest, q =>
    (decide (q.arg0 / 2 ^ (K * Nat.size q.inputLen) = idx) && matchNode node q) ||
    dclNodeList K matchNode rest q

private abbrev dclKindList (K : ℕ) : List (FlatNode × ℕ) → TC0DCLQuery → Bool :=
  dclNodeList K fun node q => decide (nodeKindCode q.inputLen q.arg0 node = q.arg1)

private abbrev dclEdgeList (K : ℕ) : List (FlatNode × ℕ) → TC0DCLQuery → Bool :=
  dclNodeList K fun node q => nodeEdgeMatch K q.inputLen q.arg0 q.arg1 q.arg2 node

private theorem deg_nodeKindEq (node : FlatNode) :
    ComputableInDegree
      (fun q : TC0DCLQuery => decide (nodeKindCode q.inputLen q.arg0 node = q.arg1))
      encTC0DCLQuery encBool 1 1 := by
  have hn := encTC0DCLQuery_inputLen_deg
  have ha0 := encTC0DCLQuery_arg0_deg
  have ha1 := encTC0DCLQuery_arg1_deg
  cases node with
  | atom m a =>
    have hstatic (a : FOAtom m)
        (ha : ∀ q : TC0DCLQuery, nodeKindCode q.inputLen q.arg0 (.atom m a) =
          if evalStaticAtom q.inputLen (gateCoord (Nat.size q.inputLen) q.arg0) a
          then 1 else 2) :
        ComputableInDegree
          (fun q : TC0DCLQuery => decide (nodeKindCode q.inputLen q.arg0 (.atom m a) = q.arg1))
          encTC0DCLQuery encBool 1 1 := by
      have hs := deg_evalStaticAtom (fun q => q.inputLen) (fun q => q.arg0) hn ha0 a
      have hcode : ComputableInDegree (fun q : TC0DCLQuery =>
          if evalStaticAtom q.inputLen (gateCoord (Nat.size q.inputLen) q.arg0) a
          then (1 : ℕ) else 2) encTC0DCLQuery encNat 1 1 :=
        deg_ite hs (deg_const1 1) (deg_const1 2)
      exact (deg_natEq hcode ha1).of_enc_eq fun q => by rw [ha q]
    cases a with
    | letter b t =>
      have ht := deg_evalTerm (fun q => q.inputLen) (fun q => q.arg0) hn ha0 t
      have hlt := deg_natLt ht hn
      have hcode : ComputableInDegree (fun q : TC0DCLQuery =>
          if decide (t.evalNat q.inputLen (gateCoord (Nat.size q.inputLen) q.arg0) < q.inputLen)
          then (if b then (1 : ℕ) else 0) else 2) encTC0DCLQuery encNat 1 1 :=
        deg_ite hlt (deg_const1 _) (deg_const1 2)
      exact (deg_natEq hcode ha1).of_enc_eq fun q => by
        congr 1
        simp only [nodeKindCode]
        by_cases hlt' : t.evalNat q.inputLen (gateCoord (Nat.size q.inputLen) q.arg0) < q.inputLen
        · simp only [hlt', decide_true, ↓reduceIte]
        · simp only [hlt', decide_false, Bool.false_eq_true, ↓reduceIte]
    | falsum => exact hstatic .falsum fun _ => rfl
    | eq t₁ t₂ => exact hstatic (.eq t₁ t₂) fun _ => rfl
    | lt t₁ t₂ => exact hstatic (.lt t₁ t₂) fun _ => rfl
    | le t₁ t₂ => exact hstatic (.le t₁ t₂) fun _ => rfl
    | bit t₁ t₂ => exact hstatic (.bit t₁ t₂) fun _ => rfl
  | not _ _ => exact deg_natEq (deg_const1 0) ha1
  | or _ _ _ => exact deg_natEq (deg_const1 2) ha1
  | all _ _ => exact deg_natEq (deg_const1 1) ha1

private theorem deg_nodeEdgeMatch (K : ℕ) (node : FlatNode) :
    ComputableInDegree
      (fun q : TC0DCLQuery => nodeEdgeMatch K q.inputLen q.arg0 q.arg1 q.arg2 node)
      encTC0DCLQuery encBool 1 1 := by
  have hn := encTC0DCLQuery_inputLen_deg
  have ha0 := encTC0DCLQuery_arg0_deg
  have ha1 := encTC0DCLQuery_arg1_deg
  have ha2 := encTC0DCLQuery_arg2_deg
  have hw : ComputableInDegree (fun q : TC0DCLQuery => Nat.size q.inputLen)
      encTC0DCLQuery encUnary 1 1 :=
    deg_comp11 deg_natSizeUnary hn
  have hKw : ComputableInDegree (fun q : TC0DCLQuery => K * Nat.size q.inputLen)
      encTC0DCLQuery encUnary 1 1 :=
    deg_comp11 (deg_unaryConstMul K) hw
  have hmodK : ComputableInDegree (fun q : TC0DCLQuery => q.arg0 % 2 ^ (K * Nat.size q.inputLen))
      encTC0DCLQuery encNat 1 1 :=
    deg_comp11 deg_modTwoPowNat (ha0.prod hKw)
  have hconstShift (c : ℕ) :
      ComputableInDegree (fun q : TC0DCLQuery => c * 2 ^ (K * Nat.size q.inputLen))
        encTC0DCLQuery encNat 1 1 :=
    deg_bin11 deg_shiftLeftNat (deg_const1 c) hKw
  cases node with
  | atom _ a =>
    cases a with
    | letter _ t =>
      have ht := deg_evalTerm (fun q => q.inputLen) (fun q => q.arg0) hn ha0 t
      exact boolAnd (boolAnd (deg_natLt ht hn) (deg_natEq_const ha1 0)) (deg_natEq ha2 ht)
    | falsum | eq _ _ | lt _ _ | le _ _ | bit _ _ =>
      exact deg_const1 false
  | not _ c =>
    have hwire := deg_natAdd hn (deg_natAdd (hconstShift c) hmodK)
    exact boolAnd (deg_natEq_const ha1 0) (deg_natEq ha2 hwire)
  | or _ l r =>
    have hwireL := deg_natAdd hn (deg_natAdd (hconstShift l) hmodK)
    have hwireR := deg_natAdd hn (deg_natAdd (hconstShift r) hmodK)
    exact boolOr
      (boolAnd (deg_natEq_const ha1 0) (deg_natEq ha2 hwireL))
      (boolAnd (deg_natEq_const ha1 1) (deg_natEq ha2 hwireR))
  | all m b =>
    have hmw : ComputableInDegree (fun q : TC0DCLQuery => m * Nat.size q.inputLen)
        encTC0DCLQuery encUnary 1 1 :=
      deg_comp11 (deg_unaryConstMul m) hw
    have hjShift : ComputableInDegree
        (fun q : TC0DCLQuery => q.arg1 * 2 ^ (m * Nat.size q.inputLen))
        encTC0DCLQuery encNat 1 1 :=
      deg_comp11 deg_shiftLeftNat (ha1.prod hmw)
    have hmodm : ComputableInDegree (fun q : TC0DCLQuery => q.arg0 % 2 ^ (m * Nat.size q.inputLen))
        encTC0DCLQuery encNat 1 1 :=
      deg_comp11 deg_modTwoPowNat (ha0.prod hmw)
    have hwire := deg_natAdd hn (deg_natAdd (hconstShift b) (deg_natAdd hjShift hmodm))
    exact boolAnd (deg_natLt ha1 hn) (deg_natEq ha2 hwire)

private theorem deg_dclNodeList (K : ℕ) (matchNode : FlatNode → TC0DCLQuery → Bool)
    (hm : ∀ node, ComputableInDegree (matchNode node) encTC0DCLQuery encBool 1 1)
    (pairs : List (FlatNode × ℕ)) :
    ComputableInDegree (dclNodeList K matchNode pairs) encTC0DCLQuery encBool 1 1 := by
  have hn := encTC0DCLQuery_inputLen_deg
  have ha0 := encTC0DCLQuery_arg0_deg
  have hKw : ComputableInDegree (fun q : TC0DCLQuery => K * Nat.size q.inputLen)
      encTC0DCLQuery encUnary 1 1 :=
    deg_comp11 (deg_unaryConstMul K) (deg_comp11 deg_natSizeUnary hn)
  have hdiv : ComputableInDegree (fun q : TC0DCLQuery => q.arg0 / 2 ^ (K * Nat.size q.inputLen))
      encTC0DCLQuery encNat 1 1 :=
    deg_comp11 deg_shiftRightNat (ha0.prod hKw)
  induction pairs with
  | nil => exact deg_const1 false
  | cons p rest ih =>
    exact boolOr (boolAnd (deg_natEq_const hdiv p.2) (hm p.1)) ih

private theorem dclNodeList_eq_true_iff (K : ℕ) (matchNode : FlatNode → TC0DCLQuery → Bool)
    (pairs : List (FlatNode × ℕ)) (q : TC0DCLQuery) :
    dclNodeList K matchNode pairs q = true ↔
      ∃ p ∈ pairs, q.arg0 / 2 ^ (K * Nat.size q.inputLen) = p.2 ∧ matchNode p.1 q = true := by
  induction pairs with
  | nil =>
    simp only [dclNodeList, Bool.false_eq_true, List.not_mem_nil, false_and, exists_false]
  | cons p rest ih =>
    simp only [dclNodeList, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ih, List.mem_cons]
    exact ⟨fun
        | .inl ⟨h1, h2⟩ => ⟨p, .inl rfl, h1, h2⟩
        | .inr ⟨r, hr, h1, h2⟩ => ⟨r, .inr hr, h1, h2⟩,
      fun
        | ⟨_, .inl rfl, h1, h2⟩ => .inl ⟨h1, h2⟩
        | ⟨r, .inr hr, h1, h2⟩ => .inr ⟨r, hr, h1, h2⟩⟩

/-! #### Small-length (`n = 0, 1`) single-gate circuits and per-length DCL specifications -/

private def circuitLen0 (b0 : Bool) : Circuit Unbounded.signature 0 1 :=
  if b0 then Circuit.oneGate (σ := Unbounded.signature) (.and 0) Fin.elim0
  else Circuit.oneGate (σ := Unbounded.signature) (.or 0) Fin.elim0

private def circuitLen1 (b10 b11 : Bool) : Circuit Unbounded.signature 1 1 :=
  match b10, b11 with
  | false, false => Circuit.oneGate (σ := Unbounded.signature) (.or 0) Fin.elim0
  | true, true => Circuit.oneGate (σ := Unbounded.signature) (.and 0) Fin.elim0
  | false, true => Circuit.oneGate (σ := Unbounded.signature) (.and 1) fun _ => 0
  | true, false => Circuit.oneGate (σ := Unbounded.signature) .not fun _ => 0

private def dclOneGate (n kindCode : ℕ) (hasEdge : Bool) (q : TC0DCLQuery) : Bool :=
  (decide (q.tag = 0) && decide (q.arg0 = n) && decide (q.arg1 = 0) && decide (q.arg2 = 0)) ||
  (decide (q.tag = 1) && decide (q.arg0 = 0) && decide (q.arg1 = kindCode) &&
    decide (q.arg2 = 0)) ||
  (hasEdge && decide (q.tag = 2) && decide (q.arg0 = 0) && decide (q.arg1 = 0) &&
    decide (q.arg2 = 0))

private theorem deg_dclOneGate (n kindCode : ℕ) (hasEdge : Bool) :
    ComputableInDegree (dclOneGate n kindCode hasEdge) encTC0DCLQuery encBool 1 1 := by
  have htag := encTC0DCLQuery_tag_deg
  have ha0 := encTC0DCLQuery_arg0_deg
  have ha1 := encTC0DCLQuery_arg1_deg
  have ha2 := encTC0DCLQuery_arg2_deg
  exact boolOr
    (boolOr
      (boolAnd (boolAnd (boolAnd (deg_natEq_const htag 0) (deg_natEq_const ha0 n))
        (deg_natEq_const ha1 0)) (deg_natEq_const ha2 0))
      (boolAnd (boolAnd (boolAnd (deg_natEq_const htag 1) (deg_natEq_const ha0 0))
        (deg_natEq_const ha1 kindCode)) (deg_natEq_const ha2 0)))
    (boolAnd
      (boolAnd
        (boolAnd (boolAnd (deg_const1 hasEdge) (deg_natEq_const htag 2))
          (deg_natEq_const ha0 0))
        (deg_natEq_const ha1 0))
      (deg_natEq_const ha2 0))

private theorem dcl_oneGate_iff {n : ℕ} (op : Unbounded.Op) (wires : Fin op.arity → Fin n)
    (har : op.arity ≤ 1) (hw : ∀ i, (wires i).val = 0) (tag a0 a1 a2 : ℕ) :
    let C₁ := Circuit.oneGate (σ := Unbounded.signature) op wires
    (match tag with
      | 0 => a0 = (C₁.outputs 0).toNat ∧ a1 = 0 ∧ a2 = 0
      | 1 => ∃ hg : a0 < C₁.size,
          (AC0GateKind.ofOp (C₁.program.lines ⟨a0, hg⟩).op).toNat = a1 ∧ a2 = 0
      | 2 => ∃ (hg : a0 < C₁.size)
          (hj : a1 < (C₁.program.lines ⟨a0, hg⟩).op.arity),
          ((C₁.program.lines ⟨a0, hg⟩).wires ⟨a1, hj⟩).toNat = a2
      | _ => False) ↔
    dclOneGate n (AC0GateKind.ofOp op).toNat (decide (op.arity = 1))
      ⟨tag, n, a0, a1, a2⟩ = true := by
  intro C₁
  match tag with
  | 0 =>
    simp only [C₁, dclOneGate, Circuit.oneGate, Wire.toNat_gate, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, OfNat.zero_ne_ofNat, true_and, false_and, and_false,
      or_false]
    omega
  | 1 =>
    simp only [C₁, dclOneGate, Circuit.oneGate, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, Nat.one_ne_zero, Nat.reduceEqDiff, and_false, false_and, false_or,
      or_false, true_and]
    constructor
    · rintro ⟨hg, hk, ha2⟩
      obtain rfl : a0 = 0 := by omega
      exact ⟨⟨rfl, hk.symm⟩, ha2⟩
    · rintro ⟨⟨rfl, rfl⟩, rfl⟩
      exact ⟨Nat.zero_lt_one, rfl, rfl⟩
  | 2 =>
    simp only [C₁, dclOneGate, Circuit.oneGate, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, Nat.reduceEqDiff, false_and, false_or]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp har with har0 | har1
    · constructor
      · rintro ⟨hg, hj, -⟩
        obtain rfl : a0 = 0 := by omega
        change a1 < op.arity at hj
        omega
      · rintro ⟨⟨⟨⟨hb, _⟩, _⟩, _⟩, _⟩
        omega
    · constructor
      · rintro ⟨hg, hj, hwire⟩
        obtain rfl : a0 = 0 := by omega
        change a1 < op.arity at hj
        obtain rfl : a1 = 0 := by omega
        exact ⟨⟨⟨⟨har1, trivial⟩, rfl⟩, rfl⟩, hwire.symm.trans (hw ⟨0, hj⟩)⟩
      · rintro ⟨⟨⟨⟨_, _⟩, rfl⟩, rfl⟩, rfl⟩
        exact ⟨Nat.zero_lt_one, show 0 < op.arity by omega, hw _⟩
  | tag + 3 =>
    simp only [dclOneGate, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, false_and, Nat.reduceEqDiff, or_self]

private theorem dcl_circuitLen0_iff (b0 : Bool) (tag a0 a1 a2 : ℕ) :
    (match tag with
      | 0 => a0 = ((circuitLen0 b0).outputs 0).toNat ∧ a1 = 0 ∧ a2 = 0
      | 1 => ∃ hg : a0 < (circuitLen0 b0).size,
          (AC0GateKind.ofOp ((circuitLen0 b0).program.lines ⟨a0, hg⟩).op).toNat = a1 ∧ a2 = 0
      | 2 => ∃ (hg : a0 < (circuitLen0 b0).size)
          (hj : a1 < ((circuitLen0 b0).program.lines ⟨a0, hg⟩).op.arity),
          (((circuitLen0 b0).program.lines ⟨a0, hg⟩).wires ⟨a1, hj⟩).toNat = a2
      | _ => False) ↔
    dclOneGate 0 (if b0 then 1 else 2) false ⟨tag, 0, a0, a1, a2⟩ = true := by
  cases b0 <;> exact dcl_oneGate_iff _ _ (by decide) (fun i => i.elim0) tag a0 a1 a2

private def kindCodeLen1 (b10 b11 : Bool) : ℕ :=
  match b10, b11 with
  | false, false => 2
  | true, true | false, true => 1
  | true, false => 0

private theorem dcl_circuitLen1_iff (b10 b11 : Bool) (tag a0 a1 a2 : ℕ) :
    (match tag with
      | 0 => a0 = ((circuitLen1 b10 b11).outputs 0).toNat ∧ a1 = 0 ∧ a2 = 0
      | 1 => ∃ hg : a0 < (circuitLen1 b10 b11).size,
          (AC0GateKind.ofOp ((circuitLen1 b10 b11).program.lines ⟨a0, hg⟩).op).toNat = a1 ∧ a2 = 0
      | 2 => ∃ (hg : a0 < (circuitLen1 b10 b11).size)
          (hj : a1 < ((circuitLen1 b10 b11).program.lines ⟨a0, hg⟩).op.arity),
          (((circuitLen1 b10 b11).program.lines ⟨a0, hg⟩).wires ⟨a1, hj⟩).toNat = a2
      | _ => False) ↔
    dclOneGate 1 (kindCodeLen1 b10 b11) (b10 != b11) ⟨tag, 1, a0, a1, a2⟩ = true := by
  cases b10 <;> cases b11 <;>
    exact dcl_oneGate_iff _ _ (by decide) (fun i => by first | exact i.elim0 | rfl) tag a0 a1 a2

private theorem dcl_flatCircuit_iff (nodes : List FlatNode) (K : ℕ)
    (hvalid : ∀ i (hi : i < nodes.length), FlatNode.Valid K i nodes[i])
    (hne : 0 < nodes.length) (m tag a0 a1 a2 : ℕ) :
    let C := flatCircuit nodes K hvalid hne m
    (match tag with
      | 0 => a0 = (C.outputs 0).toNat ∧ a1 = 0 ∧ a2 = 0
      | 1 => ∃ hg : a0 < C.size,
          (AC0GateKind.ofOp (C.program.lines ⟨a0, hg⟩).op).toNat = a1 ∧ a2 = 0
      | 2 => ∃ (hg : a0 < C.size)
          (hj : a1 < (C.program.lines ⟨a0, hg⟩).op.arity),
          ((C.program.lines ⟨a0, hg⟩).wires ⟨a1, hj⟩).toNat = a2
      | _ => False) ↔
    ((decide (tag = 0) &&
        decide (a0 = m + (nodes.length - 1) * 2 ^ (K * Nat.size m)) &&
        decide (a1 = 0) && decide (a2 = 0)) ||
      (decide (tag = 1) && dclKindList K nodes.zipIdx ⟨tag, m, a0, a1, a2⟩ && decide (a2 = 0)) ||
      (decide (tag = 2) && dclEdgeList K nodes.zipIdx ⟨tag, m, a0, a1, a2⟩)) = true := by
  have hlookup (P : FlatNode → Prop) :
      (∃ p ∈ nodes.zipIdx, a0 / 2 ^ (K * Nat.size m) = p.2 ∧ P p.1) ↔
      ∃ hg : a0 < nodes.length * 2 ^ (K * Nat.size m),
        P (nodes[a0 / 2 ^ (K * Nat.size m)]'((Nat.div_lt_iff_lt_mul (by positivity)).mpr hg)) := by
    constructor
    · rintro ⟨⟨node, idx⟩, hp, hdiv, hP⟩
      obtain ⟨hidx, hget⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hp)
      have hg := (Nat.div_lt_iff_lt_mul (by positivity)).mp (hdiv ▸ hidx)
      refine ⟨hg, ?_⟩
      have hget' : nodes[a0 / 2 ^ (K * Nat.size m)]'
          ((Nat.div_lt_iff_lt_mul (by positivity)).mpr hg) = node := by simpa only [hdiv] using hget
      rwa [hget']
    · rintro ⟨hg, hP⟩
      have hid := (Nat.div_lt_iff_lt_mul (by positivity)).mpr hg
      exact ⟨⟨nodes[a0 / 2 ^ (K * Nat.size m)], a0 / 2 ^ (K * Nat.size m)⟩,
        List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_some_iff.mpr ⟨hid, rfl⟩), rfl, hP⟩
  simp only [flatCircuit, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  match tag with
  | 0 =>
    simp only [Wire.toNat_gate, true_and, OfNat.zero_ne_ofNat, false_and, or_false]
    tauto
  | 1 =>
    simp only [Nat.one_ne_zero, false_and, true_and, Nat.reduceEqDiff, false_or, or_false,
      dclKindList, dclNodeList_eq_true_iff, decide_eq_true_eq]
    rw [hlookup (fun node => nodeKindCode m a0 node = a1)]
    refine ⟨fun ⟨hg, hk, ha2⟩ => ⟨⟨hg, ?_⟩, ha2⟩, fun ⟨⟨hg, hkind⟩, ha2⟩ => ⟨hg, ?_, ha2⟩⟩
    · rw [programOfLines_lines_op (flatGateLine nodes K hvalid m) ⟨a0, hg⟩] at hk
      exact (flatGateLineOfNode_kind K m a0 _ _).symm.trans hk
    · rw [programOfLines_lines_op (flatGateLine nodes K hvalid m) ⟨a0, hg⟩]
      exact (flatGateLineOfNode_kind K m a0 _ _).trans hkind
  | 2 =>
    simp only [Nat.reduceEqDiff, false_and, false_or, true_and, dclEdgeList,
      dclNodeList_eq_true_iff]
    rw [hlookup (fun node => nodeEdgeMatch K m a0 a1 a2 node = true)]
    constructor
    · rintro ⟨hg, hj, hw⟩
      have hj' : a1 < (flatGateLine nodes K hvalid m ⟨a0, hg⟩).op.arity := by
        rwa [← programOfLines_lines_op]
      have hw' : ((flatGateLine nodes K hvalid m ⟨a0, hg⟩).wires ⟨a1, hj'⟩).toNat = a2 := by
        rw [← programOfLines_lines_wires_toNat (flatGateLine nodes K hvalid m) ⟨a0, hg⟩ a1 hj hj']
        exact hw
      exact ⟨hg, (flatGateLineOfNode_edge_iff K m a0 a1 a2 _ _).mp ⟨hj', hw'⟩⟩
    · rintro ⟨hg, hedge⟩
      obtain ⟨hj', hw'⟩ := (flatGateLineOfNode_edge_iff K m a0 a1 a2 _ _).mpr hedge
      refine ⟨hg, by rwa [programOfLines_lines_op], ?_⟩
      rw [programOfLines_lines_wires_toNat (flatGateLine nodes K hvalid m) ⟨a0, hg⟩ a1 _ hj']
      exact hw'
  | tag + 3 =>
    simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, false_and,
      Nat.reduceEqDiff, or_self]

private theorem circuitLen0_bounds (b0 : Bool) :
    (circuitLen0 b0).depth ≤ 1 ∧ (circuitLen0 b0).size = 1 ∧ (circuitLen0 b0).FanInAtMost 0 := by
  cases b0 <;> exact ⟨(Circuit.depth_oneGate _ _).le, Circuit.size_oneGate _ _, ⟨trivial, le_rfl⟩⟩

private theorem circuitLen1_bounds (b10 b11 : Bool) :
    (circuitLen1 b10 b11).depth ≤ 1 ∧ (circuitLen1 b10 b11).size = 1 ∧
      (circuitLen1 b10 b11).FanInAtMost 1 := by
  cases b10 <;> cases b11 <;>
    exact ⟨(Circuit.depth_oneGate _ _).le, Circuit.size_oneGate _ _, ⟨trivial, by decide⟩⟩

/-- **Barrington–Immerman–Straubing (1990), `LH ⊆ DLOGTIME-uniform AC⁰`**
[BarringtonImmermanStraubing1990], [Immerman1999, Theorem 5.30]: every language in
`Complexity.LH encBits` (`FO(≤, BIT)` on binary words) is decided by a `DLOGTIME`-uniform `AC⁰`
circuit family (with finite lengths `n = 0, 1` handled directly by 1-gate circuits). -/
theorem LH_subset_DLOGTIMEUniformAC0 :
    Complexity.LH encBits ⊆ DLOGTIMEUniformAC0 := by
  classical
  intro (A : Language Bool)
  rintro ⟨φ, hφ⟩
  let ast : FOAst 0 := FOAst.ofBoundedFormula φ
  let res := compileAcc [] ast
  let nodes : List FlatNode := res.1
  let K : ℕ := maxListArity nodes
  have hres := compileAcc_prefix_length [] ast
  have hne : 0 < nodes.length := by
    have := hres.2
    dsimp only [nodes, res]
    omega
  have hvalid : ∀ i (hi : i < nodes.length), FlatNode.Valid K i nodes[i] :=
    compileAcc_valid [] ast (fun _ hi => absurd hi (Nat.not_lt_zero _))
  let b0 : Bool := decide ([] ∈ A)
  let b10 : Bool := decide ([false] ∈ A)
  let b11 : Bool := decide ([true] ∈ A)
  let C : ∀ n, Circuit Unbounded.signature n 1
    | 0 => circuitLen0 b0
    | 1 => circuitLen1 b10 b11
    | n + 2 => flatCircuit nodes K hvalid hne (n + 2)
  refine ⟨C, max 1 nodes.length, fun n => nodes.length * (2 * n + 2) ^ K + n + 2, by fun_prop,
    ?_, fun n => ?_⟩
  · -- Linear-time DCL decider for `C`.
    let pairs := nodes.zipIdx
    let decGe2 : TC0DCLQuery → Bool := fun q =>
      (decide (q.tag = 0) &&
        decide (q.arg0 = q.inputLen + (nodes.length - 1) * 2 ^ (K * Nat.size q.inputLen)) &&
        decide (q.arg1 = 0) && decide (q.arg2 = 0)) ||
      (decide (q.tag = 1) && dclKindList K pairs q && decide (q.arg2 = 0)) ||
      (decide (q.tag = 2) && dclEdgeList K pairs q)
    let dec : TC0DCLQuery → Bool := fun q =>
      if decide (q.inputLen = 0) then dclOneGate 0 (if b0 then 1 else 2) false q
      else if decide (q.inputLen = 1) then dclOneGate 1 (kindCodeLen1 b10 b11) (b10 != b11) q
      else decGe2 q
    have hdecGe2 : ComputableInDegree decGe2 encTC0DCLQuery encBool 1 1 := by
      have htag := encTC0DCLQuery_tag_deg
      have hn := encTC0DCLQuery_inputLen_deg
      have ha0 := encTC0DCLQuery_arg0_deg
      have ha1 := encTC0DCLQuery_arg1_deg
      have ha2 := encTC0DCLQuery_arg2_deg
      have hKw : ComputableInDegree (fun q : TC0DCLQuery => K * Nat.size q.inputLen)
          encTC0DCLQuery encUnary 1 1 :=
        deg_comp11 (deg_unaryConstMul K) (deg_comp11 deg_natSizeUnary hn)
      have houtWire : ComputableInDegree
          (fun q : TC0DCLQuery => q.inputLen + (nodes.length - 1) * 2 ^ (K * Nat.size q.inputLen))
          encTC0DCLQuery encNat 1 1 :=
        deg_natAdd hn (deg_bin11 deg_shiftLeftNat (deg_const1 (nodes.length - 1)) hKw)
      exact boolOr
        (boolOr
          (boolAnd
            (boolAnd
              (boolAnd (deg_natEq_const htag 0) (deg_natEq ha0 houtWire))
              (deg_natEq_const ha1 0))
            (deg_natEq_const ha2 0))
          (boolAnd (boolAnd (deg_natEq_const htag 1) (deg_dclNodeList K _ deg_nodeKindEq pairs))
            (deg_natEq_const ha2 0)))
        (boolAnd (deg_natEq_const htag 2) (deg_dclNodeList K _ (deg_nodeEdgeMatch K) pairs))
    have hdec : ComputableInDegree dec encTC0DCLQuery encBool 1 1 :=
      deg_ite (deg_natEq_const encTC0DCLQuery_inputLen_deg 0)
        (deg_dclOneGate 0 (if b0 then 1 else 2) false)
        (deg_ite (deg_natEq_const encTC0DCLQuery_inputLen_deg 1)
          (deg_dclOneGate 1 (kindCodeLen1 b10 b11) (b10 != b11)) hdecGe2)
    have hset : ac0DirectConnectionLanguage C = {q | dec q = true} := by
      ext ⟨tag, n, a0, a1, a2⟩
      simp only [ac0DirectConnectionLanguage, Set.mem_ofPred_eq]
      cases n with
      | zero =>
        simp only [dec, decide_true, ↓reduceIte, C]
        exact dcl_circuitLen0_iff b0 tag a0 a1 a2
      | succ n =>
        cases n with
        | zero =>
          simp only [dec, Nat.succ_ne_zero, decide_false, Bool.false_eq_true, ↓reduceIte,
            decide_true, C]
          exact dcl_circuitLen1_iff b10 b11 tag a0 a1 a2
        | succ n =>
          have hm0 : n + 2 ≠ 0 := by omega
          have hm1 : n + 2 ≠ 1 := by omega
          simp only [dec, hm0, hm1, decide_false, Bool.false_eq_true, ↓reduceIte, decGe2, C]
          exact dcl_flatCircuit_iff nodes K hvalid hne (n + 2) tag a0 a1 a2
    rw [hset]
    exact mem_DTIME_id_of_degree_one hdec
  · -- Correctness, depth, size, and fan-in bounds at every input length `n`.
    have honeGate_bds {m : ℕ} (C₁ : Circuit Unbounded.signature m 1)
        (hb : C₁.depth ≤ 1 ∧ C₁.size = 1 ∧ C₁.FanInAtMost m) :
        C₁.depth ≤ max 1 nodes.length ∧
          C₁.size ≤ nodes.length * (2 * m + 2) ^ K + m + 2 ∧
          C₁.FanInAtMost (nodes.length * (2 * m + 2) ^ K + m + 2) := by
      obtain ⟨hd1, hs1, hf1⟩ := hb
      refine ⟨hd1.trans (le_max_left 1 _), by omega, ?_⟩
      rw [Circuit.FanInAtMost, Program.fanInAtMost_iff]
      exact fun k => (Program.fanInAtMost_iff.mp hf1 k).trans (by omega)
    cases n with
    | zero =>
      obtain ⟨hd0, hs0, hf0⟩ := honeGate_bds (circuitLen0 b0) (circuitLen0_bounds b0)
      refine ⟨fun x => funext fun o => ?_, hd0, hs0, hf0⟩
      fin_cases o
      change (circuitLen0 b0).eval Unbounded.interpretation x 0 =
        Language.slice (A : Language Bool) 0 x
      rw [Bool.eq_iff_iff, Language.slice_eq_true_iff]
      have hx : List.ofFn x = [] := List.eq_nil_of_length_eq_zero List.length_ofFn
      rw [hx]
      simp only [circuitLen0]
      cases hb0 : b0
      · simp only [Bool.false_eq_true, ↓reduceIte, Circuit.eval_oneGate,
          Unbounded.interpretation_or, decide_eq_true_eq]
        have hnot : [] ∉ A := decide_eq_false_iff_not.mp hb0
        exact ⟨fun ⟨j, _⟩ => j.elim0, fun h => absurd h hnot⟩
      · simp only [↓reduceIte, Circuit.eval_oneGate, Unbounded.interpretation_and,
          decide_eq_true_eq]
        have hmem : [] ∈ A := of_decide_eq_true hb0
        exact ⟨fun _ => hmem, fun _ j => j.elim0⟩
    | succ n =>
      cases n with
      | zero =>
        obtain ⟨hd1, hs1, hf1⟩ := honeGate_bds (circuitLen1 b10 b11) (circuitLen1_bounds b10 b11)
        refine ⟨fun x => funext fun o => ?_, hd1, hs1, hf1⟩
        fin_cases o
        change (circuitLen1 b10 b11).eval Unbounded.interpretation x 0 =
          Language.slice (A : Language Bool) 1 x
        rw [Bool.eq_iff_iff, Language.slice_eq_true_iff]
        have hx : List.ofFn x = [x 0] := by simp only [List.ofFn_succ, List.ofFn_zero]
        rw [hx]
        simp only [circuitLen1]
        cases hb10 : b10 <;> cases hb11 : b11 <;> cases hx0 : x 0
        all_goals
          simp only [Circuit.eval_oneGate, Unbounded.interpretation_or,
            Unbounded.interpretation_and, Unbounded.interpretation_not, decide_eq_true_eq,
            Fin.forall_fin_one, hx0, Bool.not_false, Bool.not_true, Bool.false_eq_true]
          first
          | exact ⟨fun ⟨j, _⟩ => j.elim0, fun h => absurd h (decide_eq_false_iff_not.mp hb10)⟩
          | exact ⟨fun ⟨j, _⟩ => j.elim0, fun h => absurd h (decide_eq_false_iff_not.mp hb11)⟩
          | exact ⟨fun _ => of_decide_eq_true hb10, fun _ j => j.elim0⟩
          | exact ⟨fun _ => of_decide_eq_true hb11, fun _ j => j.elim0⟩
          | exact ⟨False.elim, fun h => absurd h (decide_eq_false_iff_not.mp hb10)⟩
          | exact ⟨False.elim, fun h => absurd h (decide_eq_false_iff_not.mp hb11)⟩
          | exact ⟨fun _ => of_decide_eq_true hb11, fun _ => trivial⟩
          | exact ⟨fun _ => of_decide_eq_true hb10, fun _ => trivial⟩
      | succ n =>
        have hm : 2 ≤ n + 2 := by omega
        refine ⟨fun x => funext fun o => ?_, ?_, ?_, ?_⟩
        · fin_cases o
          change (flatCircuit nodes K hvalid hne (n + 2)).eval Unbounded.interpretation x 0 =
            Language.slice (A : Language Bool) (n + 2) x
          rw [Bool.eq_iff_iff, Language.slice_eq_true_iff]
          have hlen_of : (List.ofFn x).length = n + 2 := List.length_ofFn
          have hge2 : 2 ≤ (List.ofFn x).length := by omega
          have hlen_res : (compileAcc [] ast).2 = nodes.length - 1 := by
            have := hres.2
            dsimp only [nodes, res]
            omega
          have heval := flatCircuit_eval_compileAcc hvalid hm x ast [] (List.prefix_refl _)
            Fin.elim0
            ⟨(nodes.length - 1) * 2 ^ (K * Nat.size (n + 2)),
              Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)⟩
            (by rw [Nat.mul_div_cancel _ (by positivity), hlen_res])
            (fun r => r.elim0)
          have hreal := FOAst.eval_ofBoundedFormula (w := List.ofFn x) hge2 φ Fin.elim0
          have hcast : ast.eval (n + 2) x Fin.elim0 =
              ast.eval (List.ofFn x).length (fun i => (List.ofFn x)[i]) Fin.elim0 := by
            have hfn : ∀ (m : ℕ) (y : BitString m) (w : List Bool) (hw : w.length = m),
                (∀ i : Fin w.length, w[i] = y (Fin.cast hw i)) →
                ast.eval m y Fin.elim0 = ast.eval w.length (fun i => w[i]) Fin.elim0 := by
              intro m y w hw hwi
              subst hw
              congr 1
              funext i
              exact (hwi i).symm
            exact hfn (n + 2) x (List.ofFn x) hlen_of fun i => by
              simp only [Fin.getElem_fin, List.getElem_ofFn]
              rfl
          have hgoal : (flatCircuit nodes K hvalid hne (n + 2)).eval Unbounded.interpretation x 0 =
              true ↔ φ.Realize (Cslib.Logic.FO.Ordered.ofWord (List.ofFn x) hge2) := by
            simp only [flatCircuit, Circuit.eval, Function.comp_apply]
            rw [heval, hcast, hreal, Sentence.Realize, Formula.Realize]
            rw [Subsingleton.elim (default : Fin 0 → _) Fin.elim0,
              Subsingleton.elim (default : Empty → _) Empty.elim]
            exact Iff.rfl
          exact hgoal.trans (hφ (List.ofFn x) hge2).symm
        · exact (flatCircuit_depth_le nodes K hvalid hne (n + 2)).trans
            (le_max_right 1 nodes.length)
        · change (flatCircuit nodes K hvalid hne (n + 2)).size ≤
            nodes.length * (2 * (n + 2) + 2) ^ K + (n + 2) + 2
          simp only [flatCircuit]
          have h2w : 2 ^ Nat.size (n + 2) ≤ 2 * (n + 2) + 2 := by
            have h := two_pow_length_encNat_le (n + 2)
            rwa [encNat_apply, Nat.size_eq_bits_len] at h
          have hpow : 2 ^ (K * Nat.size (n + 2)) ≤ (2 * (n + 2) + 2) ^ K := by
            rw [Nat.mul_comm, pow_mul]
            exact Nat.pow_le_pow_left h2w K
          have := Nat.mul_le_mul_left nodes.length hpow
          omega
        · change (flatCircuit nodes K hvalid hne (n + 2)).FanInAtMost
            (nodes.length * (2 * (n + 2) + 2) ^ K + (n + 2) + 2)
          rw [Circuit.FanInAtMost, Program.fanInAtMost_iff]
          intro k
          have h :=
            Program.fanInAtMost_iff.mp (flatCircuit_fanInAtMost nodes K hvalid hne (n + 2)) k
          exact h.trans (by omega)

end Cslib.Circuits.Boolean
