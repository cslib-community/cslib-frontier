/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.Refuter4n.RefuterBound
public import CslibFrontier.Computability.Circuit.Encoding.Basic
public import CslibFrontier.Computability.Complexity.AffineDisperser
public import CslibFrontier.Computability.Complexity.AffineDisperser.Li.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
import CslibFrontier.Computability.Circuit.Encoding.PolyTime
import CslibFrontier.Computability.GenericRAM.Simulation.Degree
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.WordRAM.Turing
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# Deterministic multi-tape Turing-machine `poly(n, 2^d)` refuter for `4n - 9d`

This module lifts the uniform packed Word-RAM refuter of `RefuterBound` to a single deterministic
multi-tape Turing machine running in time and space `poly(n, 2 ^ d)` for every polynomial-time
Boolean function family `f : ∀ n, BooleanFunction n`, removing the linear word-width model
assumption of the Word-RAM statement and completing Milestone 4 of issue `#4322`
([MishraSanthanam2026Revision1], Theorem 4.1, p. 21, with the local `4n - 9d` tightening).

## Encoding and machine interface

An instance `a = ⟨n, d, C⟩ : RefuterInstance` is encoded by
`encRefuterInput`: the dimension `d` in unary paired with the standard circuit encoding
`Circuit.encCircuit encFullB2Op 1 ⟨n, C⟩`, where each `B₂` gate operation `.fn op` is encoded in
binary by its 4-bit truth table `ttOf` (`0..15`) and each constant `.con c` by `16 + c.toNat`
(`encFullB2Op`).

Given any polynomial-time evaluator `ComputableInPolyTime (fun x => f x.length (BitString.ofList
x.length x)) encBits encBool`, `exists_framedEvaluator_of_computableInPolyTime` produces one uniform
framed Word-RAM evaluator `ev` with polynomially bounded `space` and `cost`, and `refuterCode ev`
gives one fixed standard-basis Word-RAM program running in `O(poly(n + C.size) * 2 ^ d)`
instructions at a polynomial-time unary word width `width`. Simulating this fixed program on a
multi-tape Turing machine via `WordRAM.transport_inO`, `Basis.standard.nativePrimitives`,
`GenericRAM.FiniteState.roundCertificate_isPolynomial`, `GenericRAM.FiniteState.runTime_le`,
and `WordRAM.length_resultEncoding_run_initState_le`, and unpacking the Word-RAM result word
`2 * pointWord x + 1` into `List Bool` (`decodeWitness`), yields one deterministic multi-tape
Turing machine that:

* computes the witness string in `ComputableInO` time and space
  `O((|encRefuterInput a| + 2 ^ a.dim) ^ E)` on every input `a : RefuterInstance`
  (`exists_turing_refuter_of_computableInPolyTime`);
* on every `n`, `d` for which `f n` is a `d`-affine disperser and every circuit `C` with
  `C.size + 9 * d < 4 * n`, halts in time and space at most `K * (n + 2 ^ d) ^ E` with an
  `n`-bit input `x` on which `C(x) ≠ f n x`
  (`exists_poly_turing_refuter_of_computableInPolyTime`).

Instantiating at `Cslib.AffineDisperser.explicitDisperser` and
`Cslib.AffineDisperser.Li.primeDisperser` gives unconditional explicit Turing-machine refuters
(`exists_poly_turing_refuter_explicitDisperser`, `exists_poly_turing_refuter_primeDisperser`).

## Main definitions

* `Cslib.Algorithms.WordRAM.Refuter4n.fullB2OpTag`, `encFullB2Op`: canonical binary encoding of
  `(fullSignature 2 Bool).Op`.
* `Cslib.Algorithms.WordRAM.Refuter4n.encRefuterInput`: binary encoding of `RefuterInstance`.
* `Cslib.Algorithms.WordRAM.Refuter4n.decodeWitness`: unpacking a Word-RAM result word
  `2 * pointWord x + 1` to the `n`-bit witness `List.ofFn x`.

## Main results

* `Cslib.Algorithms.WordRAM.Refuter4n.exists_turing_refuter_of_computableInPolyTime`: uniform
  `ComputableInO` multi-tape Turing-machine refuter for any polynomial-time family `f`.
* `Cslib.Algorithms.WordRAM.Refuter4n.exists_poly_turing_refuter_of_computableInPolyTime`:
  deterministic multi-tape Turing-machine refuter in explicit `K * (n + 2 ^ d) ^ E` time and space.
* `Cslib.Algorithms.WordRAM.Refuter4n.exists_poly_turing_refuter_explicitDisperser`,
  `Cslib.Algorithms.WordRAM.Refuter4n.exists_poly_turing_refuter_primeDisperser`: unconditional
  explicit instantiations at `explicitDisperser` and `Li.primeDisperser`.

## References

* [O. S. Mishra and R. Santhanam, *An Explicit 4n - O(log n) Size Lower Bound against General
  Boolean Circuits*][MishraSanthanam2026Revision1], ECCC TR26-260 revision 1, Theorem 4.1 (p. 21).
-/

public section

namespace Cslib.Algorithms.WordRAM.Refuter4n

open Cslib Cslib.WordRAM Cslib.GenericRAM Cslib.Circuits Cslib.BitString
open Cslib.Circuits.Boolean.AffineDisperser4n Cslib.Circuits.Boolean.AffineDisperserCore
open Turing.MultiTapeTM

/-! ### Encoding `RefuterInstance` for Turing-machine refutation -/

/-- Canonical numeric tag for operations of `fullSignature 2 Bool`: binary operations use their
4-bit truth table `ttOf` (`0..15`), and constants `c` use `16 + c.toNat` (`16, 17`). -/
@[expose] def fullB2OpTag : (fullSignature 2 Bool).Op → ℕ
  | .fn op => ttOf fun a b => op ![a, b]
  | .con c => 16 + c.toNat

private theorem ttOf_injective : Function.Injective (ttOf : (Bool → Bool → Bool) → ℕ) := by
  intro f g h
  funext a b
  have hbit := congrArg (fun k => k.testBit (idx a b)) h
  rwa [testBit_ttOf f a b, testBit_ttOf g a b] at hbit

/-- Distinct operations of `fullSignature 2 Bool` receive distinct tags under `fullB2OpTag`. -/
theorem fullB2OpTag_injective : Function.Injective fullB2OpTag := by
  intro op₁ op₂ h
  cases op₁ with
  | fn f₁ =>
    cases op₂ with
    | fn f₂ =>
      simp only [fullB2OpTag] at h
      have hff := ttOf_injective h
      congr 1
      funext v
      have hv : v = ![v 0, v 1] := by
        funext i
        fin_cases i <;> rfl
      rw [hv]
      exact congrFun (congrFun hff (v 0)) (v 1)
    | con c₂ =>
      have hlt : ttOf (fun a b => f₁ ![a, b]) < 16 := ttOf_lt _
      simp only [fullB2OpTag] at h
      omega
  | con c₁ =>
    cases op₂ with
    | fn f₂ =>
      have hlt : ttOf (fun a b => f₂ ![a, b]) < 16 := ttOf_lt _
      simp only [fullB2OpTag] at h
      omega
    | con c₂ =>
      simp only [fullB2OpTag] at h
      cases c₁ <;> cases c₂ <;> first | rfl | (simp at h)

private theorem fullB2OpTag_lt (op : (fullSignature 2 Bool).Op) : fullB2OpTag op < 18 := by
  cases op with
  | fn f =>
    simp only [fullB2OpTag]
    exact (ttOf_lt _).trans (by decide : 16 < 18)
  | con c => cases c <;> decide

/-- Binary encoding of `(fullSignature 2 Bool).Op` via its canonical 5-bit tag `fullB2OpTag`. -/
@[expose] def encFullB2Op : (fullSignature 2 Bool).Op ↪ List Bool :=
  ⟨fun op => encNat (fullB2OpTag op), encNat.injective.comp fullB2OpTag_injective⟩

/-- Standard binary encoding of a `RefuterInstance`: the affine dimension `dim` in unary paired
with the encoded `B₂` circuit `Circuit.encCircuit encFullB2Op 1 ⟨arity, circuit⟩`. -/
@[expose] def encRefuterInput : RefuterInstance ↪ List Bool :=
  (⟨fun a => (a.dim, ⟨a.arity, a.circuit⟩), by
    rintro ⟨n₁, d₁, C₁⟩ ⟨n₂, d₂, C₂⟩ h
    cases h
    rfl⟩ : RefuterInstance ↪ ℕ × (Σ n, Circuit (fullSignature 2 Bool) n 1)).trans
    (encProd encUnary (Circuit.encCircuit encFullB2Op 1))

private theorem encRefuterInput_apply (a : RefuterInstance) :
    encRefuterInput a =
      encProd encUnary (Circuit.encCircuit encFullB2Op 1) (a.dim, ⟨a.arity, a.circuit⟩) := rfl

private theorem dim_le_length_encRefuterInput (a : RefuterInstance) :
    a.dim ≤ (encRefuterInput a).length := by
  rw [encRefuterInput_apply, length_encProd]
  enc_len

private theorem arity_le_length_encRefuterInput (a : RefuterInstance) :
    a.arity ≤ (encRefuterInput a).length := by
  have h := Circuit.le_length_encCircuit encFullB2Op ⟨a.arity, a.circuit⟩
  rw [encRefuterInput_apply, length_encProd]
  dsimp only at h ⊢
  omega

private theorem size_le_length_encRefuterInput (a : RefuterInstance) :
    a.circuit.size ≤ (encRefuterInput a).length := by
  have h := Circuit.size_le_length_encCircuit encFullB2Op ⟨a.arity, a.circuit⟩
  rw [encRefuterInput_apply, length_encProd]
  dsimp only at h ⊢
  omega

private theorem length_encRefuterInput_le {n : ℕ} (d : ℕ)
    (C : Circuit (fullSignature 2 Bool) n 1) :
    (encRefuterInput ⟨n, d, C⟩).length ≤ 82 * (n + C.size + d + 1) ^ 2 := by
  have hwire (w : ℕ) (hw : w < n + C.size) : (encNat w).length ≤ n + C.size :=
    length_encNat_le_of_lt_two_pow (lt_trans hw Nat.lt_two_pow_self)
  have hop (op : (fullSignature 2 Bool).Op) : (encFullB2Op op).length ≤ 5 :=
    length_encNat_le_of_lt_two_pow ((fullB2OpTag_lt op).trans (by decide))
  have hgate (g : (fullSignature 2 Bool).Op × List ℕ) (hg : g ∈ C.code.1) :
      2 * (Circuit.encGate encFullB2Op g).length + 1 ≤ 8 * (n + C.size) + 27 := by
    have hmem : g ∈ (List.ofFn fun j : Fin C.size => (C.program.lines j).code) := by
      rwa [← Program.code_eq_ofFn_lines C.program]
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hmem
    have hlen : (C.program.lines j).code.2.length ≤ 2 := by
      rw [Line.length_code_snd]
      cases (C.program.lines j).op <;> simp [fullSignature]
    have hws : (encList encNat (C.program.lines j).code.2).length ≤ 4 * (n + C.size) + 2 := by
      rw [length_encList]
      have hle : ∀ w ∈ (C.program.lines j).code.2, 2 * (encNat w).length + 1 ≤
          2 * (n + C.size) + 1 := fun w hw => by
        simp only [Line.code, List.mem_ofFn] at hw
        obtain ⟨a, rfl⟩ := hw
        have hwj := Wire.toNat_lt ((C.program.lines j).wires a)
        have := hwire _ (by omega)
        omega
      calc ((C.program.lines j).code.2.map fun w => 2 * (encNat w).length + 1).sum
          ≤ ((C.program.lines j).code.2.map fun _ => 2 * (n + C.size) + 1).sum :=
            List.sum_le_sum fun w hw => hle w hw
        _ = (C.program.lines j).code.2.length * (2 * (n + C.size) + 1) := by
            simp [List.map_const', List.sum_replicate]
        _ ≤ 2 * (2 * (n + C.size) + 1) := Nat.mul_le_mul_right _ hlen
        _ = 4 * (n + C.size) + 2 := by ring
    rw [Circuit.encGate, length_encProd]
    have := hop (C.program.lines j).code.1
    omega
  have hgates : (encList (Circuit.encGate encFullB2Op) C.code.1).length ≤
      C.size * (8 * (n + C.size) + 27) := by
    rw [length_encList]
    calc (C.code.1.map fun g => 2 * (Circuit.encGate encFullB2Op g).length + 1).sum
        ≤ (C.code.1.map fun _ => 8 * (n + C.size) + 27).sum :=
          List.sum_le_sum fun g hg => hgate g hg
      _ = C.code.1.length * (8 * (n + C.size) + 27) := by
          simp [List.map_const', List.sum_replicate]
      _ = C.size * (8 * (n + C.size) + 27) := by rw [Circuit.length_code_fst]
  have hout : (encList encNat C.code.2).length ≤ 2 * (n + C.size) + 1 := by
    have hc2 : C.code.2 = [(C.outputs 0).toNat] := by simp [Circuit.code]
    rw [hc2, length_encList]
    have := hwire _ (Wire.toNat_lt (C.outputs 0))
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    omega
  rw [encRefuterInput_apply, length_encProd, Circuit.encCircuit_apply, length_encProd,
    Circuit.encCode, length_encProd]
  simp only [encUnary_apply, List.length_replicate]
  set M := n + C.size + d + 1
  have hM1 : n + C.size ≤ M := by omega
  have hM2 : C.size ≤ M := by omega
  have hM3 : n ≤ M := by omega
  have hM4 : d ≤ M := by omega
  have hM5 : 1 ≤ M := by omega
  nlinarith

/-! ### Polynomial-time Word-RAM input construction and witness decoding -/

private def lineTriples (g : (fullSignature 2 Bool).Op × List ℕ) : List ℕ :=
  let w := codeWords g
  [w.tag, w.left, w.right]

private theorem lineTriples_eq (g : (fullSignature 2 Bool).Op × List ℕ) :
    lineTriples g =
      if decide (fullB2OpTag g.1 < 16) then
        [fullB2OpTag g.1, g.2.getD 0 0, g.2.getD 1 0]
      else [fullB2OpTag g.1, 0, 0] := by
  rcases g with ⟨op, ws⟩
  cases op with
  | fn f =>
    simp [lineTriples, codeWords, fullB2OpTag, ttOf_lt]
  | con c =>
    have hnot : ¬ (16 + c.toNat < 16) := by omega
    simp [lineTriples, codeWords, fullB2OpTag, hnot]

private theorem computableInPolyTime_lineTriples :
    ComputableInPolyTime lineTriples (Circuit.encGate encFullB2Op) (encList encNat) := by
  have htag : ComputableInPolyTime
      (fun g : (fullSignature 2 Bool).Op × List ℕ => fullB2OpTag g.1)
      (Circuit.encGate encFullB2Op) encNat :=
    (ComputableInPolyTime.of_eq (encIn := encFullB2Op) (encOut := encNat) fun _ => rfl).comp
      (ComputableInPolyTime.fst encFullB2Op (encList encNat))
  have hws : ComputableInPolyTime
      (fun g : (fullSignature 2 Bool).Op × List ℕ => g.2)
      (Circuit.encGate encFullB2Op) (encList encNat) :=
    ComputableInPolyTime.snd encFullB2Op (encList encNat)
  have hget (i : ℕ) : ComputableInPolyTime
      (fun g : (fullSignature 2 Bool).Op × List ℕ => g.2.getD i 0)
      (Circuit.encGate encFullB2Op) encNat :=
    ComputableInPolyTime.listGetDWithInput hws (ComputableInPolyTime.const i) 0
  have hcond : ComputableInPolyTime
      (fun g : (fullSignature 2 Bool).Op × List ℕ => decide (fullB2OpTag g.1 < 16))
      (Circuit.encGate encFullB2Op) encBool :=
    ComputableInPolyTime.binary_lt' htag (ComputableInPolyTime.const 16)
  have h1 : ComputableInPolyTime
      (fun g : (fullSignature 2 Bool).Op × List ℕ => [fullB2OpTag g.1, g.2.getD 0 0, g.2.getD 1 0])
      (Circuit.encGate encFullB2Op) (encList encNat) :=
    htag.cons' ((hget 0).cons' ((hget 1).cons' (ComputableInPolyTime.const [])))
  have h2 : ComputableInPolyTime
      (fun g : (fullSignature 2 Bool).Op × List ℕ => [fullB2OpTag g.1, 0, 0])
      (Circuit.encGate encFullB2Op) (encList encNat) :=
    htag.cons' ((ComputableInPolyTime.const 0).cons'
      ((ComputableInPolyTime.const 0).cons' (ComputableInPolyTime.const [])))
  simpa only [← lineTriples_eq] using hcond.ite h1 h2

private theorem computableInPolyTime_toProd :
    ComputableInPolyTime
      (fun a : RefuterInstance =>
        (a.dim, (⟨a.arity, a.circuit⟩ : Σ n, Circuit (fullSignature 2 Bool) n 1)))
      encRefuterInput (encProd encUnary (Circuit.encCircuit encFullB2Op 1)) :=
  (ComputableInPolyTime.id' (encIn := encRefuterInput)).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_encodeInput :
    ComputableInPolyTime
      (fun a : RefuterInstance => encodeInput a.dim a.circuit)
      encRefuterInput (encList encNat) := by
  have hd : ComputableInPolyTime (fun a : RefuterInstance => a.dim) encRefuterInput encUnary :=
    computableInPolyTime_toProd.fst'
  have hcirc : ComputableInPolyTime
      (fun a : RefuterInstance => (a.arity, a.circuit.code))
      encRefuterInput (encProd encUnary (Circuit.encCode encFullB2Op)) :=
    (Circuit.computableInPolyTime_arity_code encFullB2Op 1).comp computableInPolyTime_toProd.snd'
  have hn : ComputableInPolyTime (fun a : RefuterInstance => a.arity) encRefuterInput encUnary :=
    hcirc.fst'
  have hcode : ComputableInPolyTime (fun a : RefuterInstance => a.circuit.code)
      encRefuterInput (Circuit.encCode encFullB2Op) := hcirc.snd'
  have hgates : ComputableInPolyTime (fun a : RefuterInstance => a.circuit.code.1)
      encRefuterInput (encList (Circuit.encGate encFullB2Op)) := hcode.fst'
  have houts : ComputableInPolyTime (fun a : RefuterInstance => a.circuit.code.2)
      encRefuterInput (encList encNat) := hcode.snd'
  have hsize : ComputableInPolyTime (fun a : RefuterInstance => a.circuit.code.1.length)
      encRefuterInput encUnary := ComputableInPolyTime.length_list' hgates
  have hflat : ComputableInPolyTime
      (fun a : RefuterInstance => a.circuit.code.1.flatMap lineTriples)
      encRefuterInput (encList encNat) :=
    ComputableInPolyTime.flatMapWithInput hgates
      (computableInPolyTime_lineTriples.comp
        (ComputableInPolyTime.snd encRefuterInput (Circuit.encGate encFullB2Op)))
  have hbody : ComputableInPolyTime
      (fun a : RefuterInstance =>
        a.arity :: a.circuit.code.1.length ::
          (a.circuit.code.1.flatMap lineTriples ++ a.circuit.code.2) ++ [a.dim])
      encRefuterInput (encList encNat) := by
    have hnB := ComputableInPolyTime.unary_to_binary.comp hn
    have hsB := ComputableInPolyTime.unary_to_binary.comp hsize
    have hdB := ComputableInPolyTime.unary_to_binary.comp hd
    have htail := hflat.listAppend' houts
    have hpre := hnB.cons' (hsB.cons' htail)
    exact hpre.listAppend' (hdB.cons' (ComputableInPolyTime.const []))
  refine hbody.of_enc_eq fun a => congrArg (encList encNat) ?_
  simp only [encodeInput, encode, Circuit.length_code_fst, List.flatMap_map]
  rfl

/-- Unpack a Word-RAM refuter result word `v` into an `n`-bit list: for `v = 2 * pointWord x + 1`,
dropping the low flag bit and zero-padding/truncating to `n` bits recovers `List.ofFn x`. -/
@[expose] def decodeWitness (n v : ℕ) : List Bool :=
  (v.bits.drop 1 ++ List.replicate n false).take n

/-- Decoding `2 * pointWord x + 1` recovers the `n`-bit string `List.ofFn x`. -/
theorem decodeWitness_resultWord {n : ℕ} (x : BitString n) :
    decodeWitness n (2 * pointWord x + 1) = List.ofFn x := by
  simp only [decodeWitness, Nat.bit1_bits, List.drop_succ_cons, List.drop_zero]
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
  have hin : i < n := by simpa using hi₂
  rw [List.getElem_take, List.getElem_ofFn, ← testBit_equivFin x ⟨i, hin⟩, Nat.testBit_eq_inth]
  by_cases hlt : i < (pointWord x).bits.length
  · rw [List.getElem_append_left hlt, List.getI_eq_getElem _ hlt]
  · rw [List.getElem_append_right (Nat.le_of_not_lt hlt), List.getElem_replicate,
      List.getI_eq_default _ (Nat.le_of_not_lt hlt)]
    rfl

private theorem computableInPolyTime_decodeWitness :
    ComputableInPolyTime (fun p : ℕ × ℕ => decodeWitness p.1 p.2)
      (encProd encUnary encNat) encBits := by
  have htail : ComputableInPolyTime (fun p : ℕ × ℕ => p.2.bits.drop 1)
      (encProd encUnary encNat) encBits :=
    ComputableInPolyTime.bitsDropWithInput
      (ComputableInPolyTime.natBits.comp (ComputableInPolyTime.snd encUnary encNat))
      (ComputableInPolyTime.const 1)
  have hpad : ComputableInPolyTime (fun p : ℕ × ℕ => List.replicate p.1 false)
      (encProd encUnary encNat) encBits :=
    (bits_encList_polyTime encBool).2.comp
      (ComputableInPolyTime.replicate (ComputableInPolyTime.fst encUnary encNat)
        (ComputableInPolyTime.const false))
  exact ComputableInPolyTime.bitsTakeWithInput
    (ComputableInPolyTime.bitsAppend htail hpad)
    (ComputableInPolyTime.fst encUnary encNat)

/-! ### Auxiliary domination bounds -/

private theorem poly_le_pow_add_two_pow {C e L d : ℕ} :
    C * (L + 1) ^ e ≤ C * (2 ^ e) * (L + 2 ^ d) ^ e := by
  have h1 : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 Nat.zero_lt_two
  have hle : L + 1 ≤ 2 * (L + 2 ^ d) := by omega
  calc C * (L + 1) ^ e
      ≤ C * (2 * (L + 2 ^ d)) ^ e := Nat.mul_le_mul_left C (Nat.pow_le_pow_left hle e)
    _ = C * (2 ^ e) * (L + 2 ^ d) ^ e := by rw [mul_pow, mul_assoc]

private theorem runEnd_le_linear {n : ℕ} (C : Circuit (fullSignature 2 Bool) n 1) :
    runEnd C ≤ 24 * (n + C.size + 1) := by
  simp only [runEnd, layout, Layout.top, nameBound, eqnBound]
  omega

private theorem length_encNat_le_self (m : ℕ) : (encNat m).length ≤ m := by
  rw [encNat_apply, Nat.size_eq_bits_len]
  exact Nat.size_le_self m

private theorem stateBound_window_le {r Lbl w eLen st M Kw Ks dw ds : ℕ}
    (hM : 1 ≤ M) (hw : w ≤ Kw * M ^ dw) (he : eLen ≤ 7 * M) (hs : st ≤ Ks * M ^ ds) :
    2 * w + WordRAM.stateBound r Lbl w (eLen + 1 + st) + 2 ≤
      ((2 * (encNat Lbl).length + (4 * r + 5) + 2 * r + 9 * (8 + Ks) + 7) * (Kw + 1)) *
        M ^ (dw + ds + 1) := by
  have h1s : 1 ≤ M ^ (ds + 1) := Nat.one_le_pow _ _ hM
  have hMs : M ≤ M ^ (ds + 1) := Nat.le_self_pow (Nat.succ_ne_zero _) M
  have hds : M ^ ds ≤ M ^ (ds + 1) := Nat.pow_le_pow_right hM (Nat.le_succ ds)
  have hE : eLen + 1 + st ≤ (8 + Ks) * M ^ (ds + 1) := by
    have h7 : 7 * M ≤ 7 * M ^ (ds + 1) := Nat.mul_le_mul_left 7 hMs
    have hKs : Ks * M ^ ds ≤ Ks * M ^ (ds + 1) := Nat.mul_le_mul_left Ks hds
    calc eLen + 1 + st ≤ 7 * M ^ (ds + 1) + M ^ (ds + 1) + Ks * M ^ (ds + 1) := by omega
      _ = (8 + Ks) * M ^ (ds + 1) := by ring
  have h6w : 6 * w + 3 ≤ 9 * (Kw + 1) * M ^ dw := by
    have h1d : 1 ≤ M ^ dw := Nat.one_le_pow _ _ hM
    calc 6 * w + 3 ≤ 6 * (Kw * M ^ dw) + 3 * M ^ dw := by omega
      _ ≤ 9 * (Kw + 1) * M ^ dw := by nlinarith
  have hprod : (eLen + 1 + st) * (6 * w + 3) ≤
      9 * (8 + Ks) * ((Kw + 1) * M ^ (dw + ds + 1)) := calc
    (eLen + 1 + st) * (6 * w + 3)
      ≤ ((8 + Ks) * M ^ (ds + 1)) * (9 * (Kw + 1) * M ^ dw) := Nat.mul_le_mul hE h6w
    _ = 9 * (8 + Ks) * ((Kw + 1) * (M ^ dw * M ^ (ds + 1))) := by ring
    _ = 9 * (8 + Ks) * ((Kw + 1) * M ^ (dw + ds + 1)) := by rw [← pow_add, Nat.add_assoc]
  have hwd : w ≤ (Kw + 1) * M ^ (dw + ds + 1) :=
    hw.trans (Nat.mul_le_mul (Nat.le_succ Kw) (Nat.pow_le_pow_right hM (by omega)))
  have hunit : 1 ≤ (Kw + 1) * M ^ (dw + ds + 1) :=
    Nat.mul_pos (Nat.succ_pos Kw) (Nat.one_le_pow _ _ hM)
  simp only [WordRAM.stateBound]
  have hlin : 2 * w + (2 * (encNat Lbl).length + 2 * r * (2 * w + 1) + 2 * w +
      (eLen + 1 + st) * (6 * w + 3) + w + 5) + 2 =
      2 * (encNat Lbl).length + (4 * r + 5) * w + 2 * r + (eLen + 1 + st) * (6 * w + 3) + 7 := by
    ring
  rw [hlin]
  have h1 := Nat.le_mul_of_pos_right (2 * (encNat Lbl).length) hunit
  have h2 := Nat.mul_le_mul_left (4 * r + 5) hwd
  have h3 := Nat.le_mul_of_pos_right (2 * r) hunit
  have h4 := Nat.le_mul_of_pos_right 7 hunit
  calc 2 * (encNat Lbl).length + (4 * r + 5) * w + 2 * r + (eLen + 1 + st) * (6 * w + 3) + 7
      ≤ 2 * (encNat Lbl).length * ((Kw + 1) * M ^ (dw + ds + 1)) +
        (4 * r + 5) * ((Kw + 1) * M ^ (dw + ds + 1)) +
        2 * r * ((Kw + 1) * M ^ (dw + ds + 1)) +
        9 * (8 + Ks) * ((Kw + 1) * M ^ (dw + ds + 1)) +
        7 * ((Kw + 1) * M ^ (dw + ds + 1)) := by omega
    _ = ((2 * (encNat Lbl).length + (4 * r + 5) + 2 * r + 9 * (8 + Ks) + 7) * (Kw + 1)) *
          M ^ (dw + ds + 1) := by ring

private theorem pow_window_le {X Kb M eB deg D : ℕ} (hM : 1 ≤ M) (hKb : 1 ≤ Kb)
    (hX : X ≤ Kb * M ^ eB) (hdeg : deg ≤ D) : X ^ deg ≤ Kb ^ D * M ^ (D * eB) := calc
  X ^ deg ≤ (Kb * M ^ eB) ^ deg := Nat.pow_le_pow_left hX deg
  _ = Kb ^ deg * M ^ (eB * deg) := by rw [mul_pow, ← pow_mul]
  _ ≤ Kb ^ D * M ^ (D * eB) := Nat.mul_le_mul (Nat.pow_le_pow_right hKb hdeg)
      (Nat.pow_le_pow_right hM (by rw [Nat.mul_comm D eB]; exact Nat.mul_le_mul_left eB hdeg))

private theorem runTime_poly_le {M Kb X st eB e₀ Drt D E₁ Ks Crt Crs Kpre Kin pre rIn rt : ℕ}
    (hM : 1 ≤ M) (hKb : 1 ≤ Kb) (hX : X ≤ Kb * M ^ eB) (hst : st ≤ Ks * M ^ (e₀ + 1))
    (hDrt : Drt ≤ D) (h1D : 1 ≤ D) (hE₁ : e₀ + 1 + max (D * eB) (2 * (e₀ + 1)) ≤ E₁)
    (hpre : pre ≤ Kpre * M ^ E₁) (hrin : rIn ≤ Kin * M ^ E₁)
    (hrt : rt ≤ 3 * rIn + (st + 1) * (Crt * X ^ Drt + X + ((encNat st).length + 1) ^ 2)) :
    pre + rt ≤ (Kpre + 3 * Kin + (Ks + 1) * ((Crt + Crs + 1) * Kb ^ D + (Ks + 1) ^ 2)) *
      (M ^ E₁ + 1) := by
  set eIn := max (D * eB) (2 * (e₀ + 1))
  have h1e : 1 ≤ M ^ (e₀ + 1) := Nat.one_le_pow _ _ hM
  have hst1 : st + 1 ≤ (Ks + 1) * M ^ (e₀ + 1) := by
    rw [Nat.add_mul, one_mul]
    omega
  have hSlen : ((encNat st).length + 1) ^ 2 ≤ (Ks + 1) ^ 2 * M ^ (2 * (e₀ + 1)) := by
    have h1 : (encNat st).length + 1 ≤ (Ks + 1) * M ^ (e₀ + 1) := by
      have := (length_encNat_le_self st).trans hst
      rw [Nat.add_mul, one_mul]
      omega
    calc _ ≤ ((Ks + 1) * M ^ (e₀ + 1)) ^ 2 := Nat.pow_le_pow_left h1 2
      _ = (Ks + 1) ^ 2 * M ^ (2 * (e₀ + 1)) := by
          rw [mul_pow, ← pow_mul, Nat.mul_comm (e₀ + 1) 2]
  have h1 : Crt * X ^ Drt ≤ Crt * Kb ^ D * M ^ eIn :=
    (Nat.mul_le_mul_left Crt (pow_window_le hM hKb hX hDrt)).trans (by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM (le_max_left _ _)))
  have h2 : X ≤ Kb ^ D * M ^ eIn := by
    have hX1 := pow_window_le hM hKb hX h1D
    rw [pow_one] at hX1
    exact hX1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM (le_max_left _ _)))
  have h3 : ((encNat st).length + 1) ^ 2 ≤ (Ks + 1) ^ 2 * M ^ eIn :=
    hSlen.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM (le_max_right _ _)))
  have hle : Crt * Kb ^ D + Kb ^ D ≤ (Crt + Crs + 1) * Kb ^ D := by
    simp only [Nat.add_mul, one_mul]
    omega
  have hinner : Crt * X ^ Drt + X + ((encNat st).length + 1) ^ 2 ≤
      ((Crt + Crs + 1) * Kb ^ D + (Ks + 1) ^ 2) * M ^ eIn := calc
    _ ≤ (Crt * Kb ^ D + Kb ^ D + (Ks + 1) ^ 2) * M ^ eIn := by
        simp only [Nat.add_mul]
        omega
    _ ≤ ((Crt + Crs + 1) * Kb ^ D + (Ks + 1) ^ 2) * M ^ eIn :=
        Nat.mul_le_mul_right _ (Nat.add_le_add_right hle _)
  have hprod : (st + 1) * (Crt * X ^ Drt + X + ((encNat st).length + 1) ^ 2) ≤
      ((Ks + 1) * ((Crt + Crs + 1) * Kb ^ D + (Ks + 1) ^ 2)) * M ^ E₁ := calc
    _ ≤ ((Ks + 1) * M ^ (e₀ + 1)) *
          (((Crt + Crs + 1) * Kb ^ D + (Ks + 1) ^ 2) * M ^ eIn) := Nat.mul_le_mul hst1 hinner
    _ = ((Ks + 1) * ((Crt + Crs + 1) * Kb ^ D + (Ks + 1) ^ 2)) * (M ^ (e₀ + 1) * M ^ eIn) := by
        ring
    _ = ((Ks + 1) * ((Crt + Crs + 1) * Kb ^ D + (Ks + 1) ^ 2)) * M ^ (e₀ + 1 + eIn) := by
        rw [← pow_add]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM hE₁)
  calc pre + rt
      ≤ Kpre * M ^ E₁ + (3 * (Kin * M ^ E₁) +
          ((Ks + 1) * ((Crt + Crs + 1) * Kb ^ D + (Ks + 1) ^ 2)) * M ^ E₁) :=
        Nat.add_le_add hpre (hrt.trans (Nat.add_le_add (Nat.mul_le_mul_left 3 hrin) hprod))
    _ = (Kpre + 3 * Kin + (Ks + 1) * ((Crt + Crs + 1) * Kb ^ D + (Ks + 1) ^ 2)) * M ^ E₁ := by
        ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_succ _)

private theorem runSpace_poly_le {M Kb X st eB e₀ Drs D E₁ Ks Crt Crs Kpre Kin pre rIn rs : ℕ}
    (hM : 1 ≤ M) (hKb : 1 ≤ Kb) (hX : X ≤ Kb * M ^ eB) (hst : st ≤ Ks * M ^ (e₀ + 1))
    (hDrs : Drs ≤ D) (h1D : 1 ≤ D) (hDeB : D * eB ≤ E₁) (he₀ : e₀ + 1 ≤ E₁)
    (hpre : pre ≤ Kpre * M ^ E₁) (hrin : rIn ≤ Kin * M ^ E₁)
    (hrs : rs ≤ 3 * rIn + Crs * X ^ Drs + X + (encNat st).length) :
    pre + rs ≤ (Kpre + 3 * Kin + (Ks + 1) * ((Crt + Crs + 1) * Kb ^ D + (Ks + 1) ^ 2)) *
      (M ^ E₁ + 1) := by
  have hsp1 : Crs * X ^ Drs ≤ Crs * Kb ^ D * M ^ E₁ :=
    (Nat.mul_le_mul_left Crs (pow_window_le hM hKb hX hDrs)).trans (by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM hDeB))
  have hsp2 : X ≤ Kb ^ D * M ^ E₁ := by
    have hX1 := pow_window_le hM hKb hX h1D
    rw [pow_one] at hX1
    exact hX1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM hDeB))
  have hsp3 : (encNat st).length ≤ Ks * M ^ E₁ :=
    (length_encNat_le_self st).trans (hst.trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM he₀)))
  have hK : Crs * Kb ^ D + Kb ^ D + Ks ≤
      (Ks + 1) * ((Crt + Crs + 1) * Kb ^ D + (Ks + 1) ^ 2) := by
    have h1 : Ks ≤ (Ks + 1) ^ 2 :=
      (Nat.le_succ Ks).trans (Nat.le_self_pow (by decide) (Ks + 1))
    have h2 : Crs * Kb ^ D + Kb ^ D ≤ (Crt + Crs + 1) * Kb ^ D := by
      simp only [Nat.add_mul, one_mul]
      omega
    calc Crs * Kb ^ D + Kb ^ D + Ks
        ≤ (Crt + Crs + 1) * Kb ^ D + (Ks + 1) ^ 2 := Nat.add_le_add h2 h1
      _ ≤ (Ks + 1) * ((Crt + Crs + 1) * Kb ^ D + (Ks + 1) ^ 2) :=
          Nat.le_mul_of_pos_left _ (Nat.succ_pos Ks)
  have hspRun : Crs * X ^ Drs + X + (encNat st).length ≤
      ((Ks + 1) * ((Crt + Crs + 1) * Kb ^ D + (Ks + 1) ^ 2)) * M ^ E₁ := calc
    _ ≤ (Crs * Kb ^ D + Kb ^ D + Ks) * M ^ E₁ := by
        simp only [Nat.add_mul]
        omega
    _ ≤ _ := Nat.mul_le_mul_right _ hK
  have h3r := Nat.mul_le_mul_left 3 hrin
  calc pre + rs
      ≤ Kpre * M ^ E₁ + (3 * (Kin * M ^ E₁) +
          ((Ks + 1) * ((Crt + Crs + 1) * Kb ^ D + (Ks + 1) ^ 2)) * M ^ E₁) := by omega
    _ = (Kpre + 3 * Kin + (Ks + 1) * ((Crt + Crs + 1) * Kb ^ D + (Ks + 1) ^ 2)) * M ^ E₁ := by
        ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_succ _)

private theorem refuter_wordRAM_transport_inO {r : ℕ} {f : ∀ n, BooleanFunction n}
    (ev : FramedEvaluator f r) (hspace : PolynomiallyBounded ev.space)
    (hcost : PolynomiallyBounded ev.cost) :
    ∃ E₁, ComputableInO
      (fun a : RefuterInstance => resultWord (refuteSearch a.circuit (f a.arity) a.dim))
      encRefuterInput encNat
      (fun a => ((encRefuterInput a).length + 2 ^ a.dim) ^ E₁)
      (fun a => ((encRefuterInput a).length + 2 ^ a.dim) ^ E₁) := by
  obtain ⟨Ds, ds, hDs⟩ := Cslib.polynomiallyBounded_iff_le.mp hspace
  obtain ⟨Dc, dc, hDc⟩ := Cslib.polynomiallyBounded_iff_le.mp hcost
  let prog := (refuterCode ev).program (searchBank r SReg.result)
  let refVal : RefuterInstance → ℕ :=
    fun a => resultWord (refuteSearch a.circuit (f a.arity) a.dim)
  have huPoly : PolyBounded (fun a => (encRefuterInput a).length)
      (fun a : RefuterInstance =>
        nameBound a.circuit + 7 + a.dim + (runEnd a.circuit + ev.space a.arity)) := by
    refine PolyBounded.of_forall_le (Ds + 60) (ds + 1) fun a => ?_
    set L := (encRefuterInput a).length
    have hd := dim_le_length_encRefuterInput a
    have hn := arity_le_length_encRefuterInput a
    have hs := size_le_length_encRefuterInput a
    have hre := runEnd_le_linear a.circuit
    have hsp : ev.space a.arity ≤ Ds * (L + 1) ^ (ds + 1) :=
      (hDs a.arity).trans <| Nat.mul_le_mul_left Ds <|
        (Nat.pow_le_pow_left (by omega) ds).trans
          (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ ds))
    have h1 : L + 1 ≤ (L + 1) ^ (ds + 1) := Nat.le_self_pow (Nat.succ_ne_zero _) (L + 1)
    have hnb : nameBound a.circuit = a.arity + a.circuit.size := rfl
    rw [Nat.add_mul]
    omega
  obtain ⟨width, hwidth, hwidth_ge⟩ := WordRAM.exists_unary_majorant huPoly
  let K₀ := 43970 * 3 ^ 5 + Dc + 149 * 3 ^ 2 + 1
  let e₀ := max 5 dc
  let steps : RefuterInstance → ℕ :=
    fun a => K₀ * ((encRefuterInput a).length + 1) ^ e₀ * 2 ^ a.dim
  have hsteps : ComputableInPolyTime steps encRefuterInput encNat := by
    have hL : ComputableInPolyTime (fun a => (encRefuterInput a).length + 1)
        encRefuterInput encUnary :=
      ComputableInPolyTime.unary_add' (ComputableInPolyTime.encoding_length encRefuterInput)
        (ComputableInPolyTime.const 1)
    have hpow : ComputableInPolyTime (fun a => ((encRefuterInput a).length + 1) ^ e₀)
        encRefuterInput encNat :=
      ComputableInPolyTime.binary_pow' (ComputableInPolyTime.unary_to_binary.comp hL)
        (ComputableInPolyTime.const e₀)
    have htwo : ComputableInPolyTime (fun a : RefuterInstance => 2 ^ a.dim)
        encRefuterInput encNat :=
      ComputableInPolyTime.binary_two_pow.comp computableInPolyTime_toProd.fst'
    exact ComputableInPolyTime.binary_mul'
      (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const K₀) hpow) htwo
  have hRefFits (a : RefuterInstance) : RefuterFits a.dim ev a.circuit (width a) := by
    have hw := hwidth_ge a
    refine ⟨⟨by simp only [nameBound] at hw ⊢; omega, by omega⟩, by omega, ?_⟩
    exact Nat.lt_of_le_of_lt (by omega) Nat.lt_two_pow_self
  have hFits (a : RefuterInstance) : InputFits (width a) (encodeInput a.dim a.circuit) :=
    inputFits_encodeInput a.dim a.circuit (hRefFits a).1 (hRefFits a).2.1
  have hExec (a : RefuterInstance) :
      ∃ m ≤ steps a, Executes (width a) prog (WordRAM.State.init (encodeInput a.dim a.circuit))
        (refVal a) m := by
    obtain ⟨m, hm, hle⟩ := computesInTime_refuter ev a (width a) (hRefFits a) (hFits a)
    refine ⟨m, hle.trans ?_, hm⟩
    set L := (encRefuterInput a).length
    have hn := arity_le_length_encRefuterInput a
    have hs := size_le_length_encRefuterInput a
    have hsum : a.arity + a.circuit.size + 1 ≤ 3 * (L + 1) := by omega
    have hpow (k : ℕ) (hk : k ≤ e₀) : (a.arity + a.circuit.size + 1) ^ k ≤ 3 ^ k * (L + 1) ^ e₀ :=
      calc
        _ ≤ (3 * (L + 1)) ^ k := Nat.pow_le_pow_left hsum k
        _ = 3 ^ k * (L + 1) ^ k := mul_pow 3 (L + 1) k
        _ ≤ 3 ^ k * (L + 1) ^ e₀ :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) hk)
    have hpow5 := hpow 5 (le_max_left 5 dc)
    have hpow2 := hpow 2 (le_trans (by decide) (le_max_left 5 dc))
    have hcostA : ev.cost a.arity ≤ Dc * (L + 1) ^ e₀ :=
      (hDc a.arity).trans <| Nat.mul_le_mul_left Dc <|
        (Nat.pow_le_pow_left (by omega) dc).trans
          (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right 5 dc))
    have h1pow : 1 ≤ (L + 1) ^ e₀ := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have h2pos : 1 ≤ 2 ^ a.dim := Nat.one_le_pow _ _ Nat.zero_lt_two
    have hrt := refuterTime_le a.dim ev a.circuit
    have hbase : 43970 * (a.arity + a.circuit.size + 1) ^ 5 + 1 ≤
        (43970 * 3 ^ 5 + 1) * (L + 1) ^ e₀ * 2 ^ a.dim := by
      have h1 : 43970 * (a.arity + a.circuit.size + 1) ^ 5 + 1 ≤
          (43970 * 3 ^ 5 + 1) * (L + 1) ^ e₀ := by
        rw [Nat.add_mul, one_mul]
        have := Nat.mul_le_mul_left 43970 hpow5
        rw [← mul_assoc] at this
        omega
      exact h1.trans (Nat.le_mul_of_pos_right _ h2pos)
    have hper : 2 ^ a.dim * (ev.cost a.arity + 149 * (a.arity + a.circuit.size + 1) ^ 2) ≤
        (Dc + 149 * 3 ^ 2) * (L + 1) ^ e₀ * 2 ^ a.dim := by
      rw [Nat.mul_comm (2 ^ a.dim)]
      refine Nat.mul_le_mul_right (2 ^ a.dim) ?_
      rw [Nat.add_mul]
      have := Nat.mul_le_mul_left 149 hpow2
      rw [← mul_assoc] at this
      omega
    have hsumK : (43970 * 3 ^ 5 + 1) * (L + 1) ^ e₀ * 2 ^ a.dim +
        (Dc + 149 * 3 ^ 2) * (L + 1) ^ e₀ * 2 ^ a.dim = steps a := by
      dsimp only [steps, K₀]
      ring
    dsimp only
    omega
  let cSteps := GenericRAM.NativeCertificate.ofPolyTime hsteps
  let cCfg := GenericRAM.NativeCertificate.ofPolyTime hwidth
  obtain ⟨cInit, hInit⟩ :=
    WordRAM.exists_initState_certificate (B := .standard) (r := 49 + r)
      computableInPolyTime_encodeInput
  obtain ⟨hStepsT, hStepsS⟩ := GenericRAM.NativeCertificate.ofPolyTime_isPolynomial hsteps
  obtain ⟨hCfgT, hCfgS⟩ := GenericRAM.NativeCertificate.ofPolyTime_isPolynomial hwidth
  have hTrans := WordRAM.transport_inO Basis.standard.encoding Basis.standard.nativePrimitives prog
    cSteps cCfg cInit (u := fun a => WordRAM.State.init (encodeInput a.dim a.circuit))
    (fun a => WordRAM.denote_initState (encodeInput a.dim a.circuit)) hExec
  obtain ⟨hRoundT, hRoundS⟩ := FiniteState.roundCertificate_isPolynomial Basis.standard.encoding
    Basis.standard.nativePrimitives prog.toGeneric Basis.standard.nativePrimitives_isPolynomial
  obtain ⟨Crt, Drt, hCrt⟩ := hRoundT.exists_le
  obtain ⟨Crs, Drs, hCrs⟩ := hRoundS.exists_le
  obtain ⟨Cst, dst, hCst⟩ := hStepsT.exists_le
  obtain ⟨Css, dss, hCss⟩ := hStepsS.exists_le
  obtain ⟨Cct, dct, hCct⟩ := hCfgT.exists_le
  obtain ⟨Ccs, dcs, hCcs⟩ := hCfgS.exists_le
  obtain ⟨Cit, dit, hCit⟩ := hInit.1.exists_le
  obtain ⟨Cis, dis, hCis⟩ := hInit.2.exists_le
  obtain ⟨Cil, dil, hCil⟩ := (cInit.polyTime hInit).polyBounded_length.exists_le
  obtain ⟨Cw, dw, hCw⟩ := (show PolyBounded (fun a => (encRefuterInput a).length) width by
    simpa only [encUnary_apply, List.length_replicate] using hwidth.polyBounded_length).exists_le
  let D := max Drt Drs + 1
  let Lbl := WordRAM.labelBound prog.toGeneric
  let Ks := K₀ * 2 ^ e₀
  let Kw := Cw * 2 ^ dw
  let eB := dw + (e₀ + 1) + 1
  let eIn := max (D * eB) (2 * (e₀ + 1))
  let E₁ := max (max (max dst dss) (max dct dcs)) (max (max dit dis) (max dil (e₀ + 1 + eIn)))
  let Kb := (2 * (encNat Lbl).length + (4 * (49 + r) + 5) + 2 * (49 + r) + 9 * (8 + Ks) + 7) *
    (Kw + 1)
  let Kpre := Cst * 2 ^ dst + Css * 2 ^ dss + Cct * 2 ^ dct + Ccs * 2 ^ dcs +
    Cit * 2 ^ dit + Cis * 2 ^ dis
  let Kin := 2 * Ks + 2 * Kw + Cil * 2 ^ dil + 2
  let Krun := (Ks + 1) * ((Crt + Crs + 1) * Kb ^ D + (Ks + 1) ^ 2)
  -- Shared per-input bounds for both the time and space branches.
  let M : RefuterInstance → ℕ := fun a => (encRefuterInput a).length + 2 ^ a.dim
  have hM1 (a : RefuterInstance) : 1 ≤ M a :=
    le_trans (Nat.one_le_pow _ _ Nat.zero_lt_two) (Nat.le_add_left _ _)
  have hsteps_le (a : RefuterInstance) : steps a ≤ Ks * (M a) ^ (e₀ + 1) := calc
    steps a ≤ (Ks * (M a) ^ e₀) * M a :=
        Nat.mul_le_mul poly_le_pow_add_two_pow (Nat.le_add_left _ _)
    _ = Ks * (M a) ^ (e₀ + 1) := by rw [pow_succ, mul_assoc]
  have hwidth_le (a : RefuterInstance) : width a ≤ Kw * (M a) ^ dw :=
    (hCw a).trans poly_le_pow_add_two_pow
  have hX (a : RefuterInstance) :
      2 * width a + WordRAM.stateBound (49 + r) Lbl (width a)
        ((encodeInput a.dim a.circuit).length + 1 + steps a) + 2 ≤ Kb * (M a) ^ eB := by
    have hencLen : (encodeInput a.dim a.circuit).length ≤ 7 * M a := by
      rw [length_encodeInput]
      have := size_le_length_encRefuterInput a
      have : (encRefuterInput a).length ≤ M a := Nat.le_add_right _ _
      have := hM1 a
      omega
    exact stateBound_window_le (r := 49 + r) (Lbl := Lbl) (hM1 a) (hwidth_le a)
      hencLen (hsteps_le a)
  have hKbPos : 1 ≤ Kb := Nat.mul_pos (by omega) (Nat.succ_pos Kw)
  have hE₁_le : e₀ + 1 + max (D * eB) (2 * (e₀ + 1)) ≤ E₁ := by
    dsimp only [E₁, eIn]
    omega
  have hDeB : D * eB ≤ E₁ := le_trans (le_max_left _ _) (le_trans (Nat.le_add_left _ _) hE₁_le)
  have he₀ : e₀ + 1 ≤ E₁ := le_trans (Nat.le_add_right _ _) hE₁_le
  have hcfgLen (a : RefuterInstance) :
      (Basis.standard.encoding.config (width a)).length = width a := by
    simp [Basis.encoding]
  have hRunIn (a : RefuterInstance) :
      (FiniteState.runInputEncoding Basis.standard.encoding
        (steps a, (width a, WordRAM.initState .standard (49 + r)
          (encodeInput a.dim a.circuit)))).length ≤ Kin * (M a) ^ E₁ := by
    have h1 : (encNat (steps a)).length ≤ Ks * (M a) ^ E₁ :=
      (length_encNat_le_self _).trans ((hsteps_le a).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (hM1 a) he₀)))
    have h2 : (Basis.standard.encoding.config (width a)).length ≤ Kw * (M a) ^ E₁ := by
      rw [hcfgLen a]
      have hdw : dw ≤ E₁ := le_trans (by dsimp only [eB]; omega)
        (le_trans (Nat.le_mul_of_pos_left eB (by dsimp only [D]; omega)) hDeB)
      exact (hwidth_le a).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (hM1 a) hdw))
    have h3 : (FiniteState.encoding Basis.standard.encoding
        (WordRAM.initState .standard (49 + r) (encodeInput a.dim a.circuit))).length ≤
        (Cil * 2 ^ dil) * (M a) ^ E₁ :=
      (hCil a).trans (poly_le_pow_add_two_pow.trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (hM1 a) (by dsimp only [E₁]; omega))))
    have h4 : 2 ≤ 2 * (M a) ^ E₁ := Nat.le_mul_of_pos_right 2 (Nat.one_le_pow _ _ (hM1 a))
    simp only [FiniteState.runInputEncoding, FiniteState.inputEncoding, length_encProd]
    have hKin : Kin * (M a) ^ E₁ =
        2 * (Ks * (M a) ^ E₁) + 2 * (Kw * (M a) ^ E₁) + (Cil * 2 ^ dil) * (M a) ^ E₁ +
          2 * (M a) ^ E₁ := by
      dsimp only [Kin]
      ring
    rw [hKin]
    omega
  have hpolyE (a : RefuterInstance) {v C d : ℕ}
      (hv : v ≤ C * ((encRefuterInput a).length + 1) ^ d) (hd : d ≤ E₁) :
      v ≤ (C * 2 ^ d) * (M a) ^ E₁ :=
    hv.trans (poly_le_pow_add_two_pow.trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (hM1 a) hd)))
  refine ⟨E₁, hTrans.mono (Kpre + 3 * Kin + Krun) (fun a => ?_) (fun a => ?_)⟩
  · have hrt := FiniteState.runTime_le Basis.standard.encoding Basis.standard.nativePrimitives
      prog.toGeneric hCrt (steps a) (width a)
      (WordRAM.initState .standard (49 + r) (encodeInput a.dim a.circuit))
      (fun j hj => WordRAM.length_resultEncoding_run_initState_le (hFits a) prog.toGeneric hj)
    rw [hcfgLen a] at hrt
    have hst := hpolyE a (hCst a) (by dsimp only [E₁]; omega)
    have hct := hpolyE a (hCct a) (by dsimp only [E₁]; omega)
    have hit := hpolyE a (hCit a) (by dsimp only [E₁]; omega)
    have hpre : cSteps.time a + (cCfg.time a + cInit.time a) ≤ Kpre * (M a) ^ E₁ := by
      dsimp only [cSteps, cCfg]
      simp only [Kpre, Nat.add_mul]
      omega
    exact runTime_poly_le (Crs := Crs) (hM1 a) hKbPos (hX a) (hsteps_le a)
      (by dsimp only [D]; omega) (by dsimp only [D]; omega) hE₁_le hpre (hRunIn a) hrt
  · have hrs := FiniteState.runSpace_le Basis.standard.encoding Basis.standard.nativePrimitives
      prog.toGeneric hCrs (steps a) (width a)
      (WordRAM.initState .standard (49 + r) (encodeInput a.dim a.circuit))
      (fun j hj => WordRAM.length_resultEncoding_run_initState_le (hFits a) prog.toGeneric hj)
    rw [hcfgLen a] at hrs
    have hss := hpolyE a (hCss a) (by dsimp only [E₁]; omega)
    have hcs := hpolyE a (hCcs a) (by dsimp only [E₁]; omega)
    have his := hpolyE a (hCis a) (by dsimp only [E₁]; omega)
    have hpre : cSteps.space a + (cCfg.space a + cInit.space a) ≤ Kpre * (M a) ^ E₁ := by
      dsimp only [cSteps, cCfg]
      simp only [Kpre, Nat.add_mul]
      omega
    exact runSpace_poly_le (Crt := Crt) (hM1 a) hKbPos (hX a) (hsteps_le a)
      (by dsimp only [D]; omega) (by dsimp only [D]; omega) hDeB he₀ hpre (hRunIn a) hrs

/-! ### Headline Turing-machine refuter theorems -/

/-- **Uniform deterministic multi-tape Turing-machine refuter (`ComputableInO`).**
For any polynomial-time Boolean function family `f : ∀ n, BooleanFunction n`, there exist an
exponent `E` and a function `w : RefuterInstance → List Bool` computable by a single deterministic
multi-tape Turing machine in time and space `O((|encRefuterInput a| + 2 ^ a.dim) ^ E)` on every
input `a : RefuterInstance` such that whenever `f n` is a `d`-affine disperser and
`C.size + 9 * d < 4 * n`, `w ⟨n, d, C⟩` has length `n` and disagrees with `f n` on `C`. -/
theorem exists_turing_refuter_of_computableInPolyTime
    {f : ∀ n, BooleanFunction n}
    (hf : ComputableInPolyTime
      (fun x : List Bool => f x.length (BitString.ofList x.length x)) encBits encBool) :
    ∃ (E : ℕ) (w : RefuterInstance → List Bool),
      ComputableInO w encRefuterInput encBits
        (fun a => ((encRefuterInput a).length + 2 ^ a.dim) ^ E)
        (fun a => ((encRefuterInput a).length + 2 ^ a.dim) ^ E) ∧
      ∀ {n d : ℕ}, IsAffineDisperser (f n) d → ∀ (C : Circuit (fullSignature 2 Bool) n 1),
        C.size + 9 * d < 4 * n →
        (w ⟨n, d, C⟩).length = n ∧
          C.eval fullInterpretation (BitString.ofList n (w ⟨n, d, C⟩)) 0 ≠
            f n (BitString.ofList n (w ⟨n, d, C⟩)) := by
  obtain ⟨r, ev, hspace, hcost⟩ := exists_framedEvaluator_of_computableInPolyTime hf
  obtain ⟨E₁, hRefO⟩ := refuter_wordRAM_transport_inO ev hspace hcost
  have hnPoly : ComputableInPolyTime (fun a : RefuterInstance => a.arity)
      encRefuterInput encUnary :=
    ((Circuit.computableInPolyTime_arity_code encFullB2Op 1).comp
      computableInPolyTime_toProd.snd').fst'
  obtain ⟨Tn, Sn, hTn, hSn, hnO⟩ := hnPoly.exists_computableInO
  obtain ⟨Cnt, ent, hCnt⟩ := hTn.exists_le
  obtain ⟨Cns, ens, hCns⟩ := hSn.exists_le
  let E₂ := max E₁ (max ent ens)
  have hPair : ComputableInO
      (fun a : RefuterInstance => (a.arity, resultWord (refuteSearch a.circuit (f a.arity) a.dim)))
      encRefuterInput (encProd encUnary encNat)
      (fun a => ((encRefuterInput a).length + 2 ^ a.dim) ^ E₂)
      (fun a => ((encRefuterInput a).length + 2 ^ a.dim) ^ E₂) := by
    have hnBound (a : RefuterInstance) {v C d : ℕ}
        (hv : v ≤ C * ((encRefuterInput a).length + 1) ^ d)
        (hC : C * 2 ^ d ≤ Cnt * 2 ^ ent + Cns * 2 ^ ens) (hd : d ≤ E₂) :
        v ≤ (Cnt * 2 ^ ent + Cns * 2 ^ ens) *
          (((encRefuterInput a).length + 2 ^ a.dim) ^ E₂ + 1) := by
      have hM1 : 1 ≤ (encRefuterInput a).length + 2 ^ a.dim :=
        le_trans (Nat.one_le_pow _ _ Nat.zero_lt_two) (Nat.le_add_left _ _)
      have h := hv.trans (poly_le_pow_add_two_pow.trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM1 hd)))
      exact h.trans (Nat.mul_le_mul hC (Nat.le_succ _))
    have hnO' : ComputableInO (fun a : RefuterInstance => a.arity)
        encRefuterInput encUnary
        (fun a => ((encRefuterInput a).length + 2 ^ a.dim) ^ E₂)
        (fun a => ((encRefuterInput a).length + 2 ^ a.dim) ^ E₂) :=
      hnO.mono (Cnt * 2 ^ ent + Cns * 2 ^ ens)
        (fun a => hnBound a (hCnt a) (Nat.le_add_right _ _) (by dsimp only [E₂]; omega))
        (fun a => hnBound a (hCns a) (Nat.le_add_left _ _) (by dsimp only [E₂]; omega))
    have hRefStep (a : RefuterInstance) :
        ((encRefuterInput a).length + 2 ^ a.dim) ^ E₁ ≤
          1 * (((encRefuterInput a).length + 2 ^ a.dim) ^ E₂ + 1) := by
      have hM1 : 1 ≤ (encRefuterInput a).length + 2 ^ a.dim :=
        le_trans (Nat.one_le_pow _ _ Nat.zero_lt_two) (Nat.le_add_left _ _)
      simpa only [one_mul] using
        (Nat.pow_le_pow_right hM1 (le_max_left E₁ _)).trans (Nat.le_succ _)
    have hRefO' := hRefO.mono 1 hRefStep hRefStep
    exact (hnO'.prod hRefO').mono 2 (fun a => by omega) (fun a => by omega)
  obtain ⟨Td, Sd, hTd, hSd, hDecO⟩ := computableInPolyTime_decodeWitness.exists_computableInO
  obtain ⟨Cdt, edt, hCdt⟩ := hTd.exists_le
  obtain ⟨Cds, eds, hCds⟩ := hSd.exists_le
  obtain ⟨cL, hcL⟩ := hPair.length_le
  let ed := max edt eds
  let E := max E₂ (E₂ * ed)
  let Kd := (Cdt + Cds) * (2 * cL + 1) ^ ed + 1
  have hdecBound (a : RefuterInstance) {v C d : ℕ}
      (hv : v ≤ C * ((encProd encUnary encNat
        (a.arity, resultWord (refuteSearch a.circuit (f a.arity) a.dim))).length + 1) ^ d)
      (hC : C ≤ Cdt + Cds) (hd : d ≤ ed) :
      ((encRefuterInput a).length + 2 ^ a.dim) ^ E₂ + v ≤
        Kd * (((encRefuterInput a).length + 2 ^ a.dim) ^ E + 1) := by
    set M := (encRefuterInput a).length + 2 ^ a.dim
    have hM1 : 1 ≤ M := le_trans (Nat.one_le_pow _ _ Nat.zero_lt_two) (Nat.le_add_left _ _)
    have h1E : 1 ≤ M ^ E₂ := Nat.one_le_pow _ _ hM1
    have hlen : (encProd encUnary encNat
        (a.arity, resultWord (refuteSearch a.circuit (f a.arity) a.dim))).length + 1 ≤
        (2 * cL + 1) * M ^ E₂ := by
      have : (encProd encUnary encNat
          (a.arity, resultWord (refuteSearch a.circuit (f a.arity) a.dim))).length ≤
          cL * (M ^ E₂ + 1) := hcL a
      nlinarith
    have hval : v ≤ (Cdt + Cds) * (2 * cL + 1) ^ ed * M ^ E := calc
      v ≤ C * ((2 * cL + 1) * M ^ E₂) ^ d :=
          hv.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlen d))
      _ = C * (2 * cL + 1) ^ d * M ^ (E₂ * d) := by rw [mul_pow, ← pow_mul, mul_assoc]
      _ ≤ (Cdt + Cds) * (2 * cL + 1) ^ ed * M ^ E := Nat.mul_le_mul
        (Nat.mul_le_mul hC (Nat.pow_le_pow_right (Nat.succ_pos _) hd))
        (Nat.pow_le_pow_right hM1 (le_trans (Nat.mul_le_mul_left E₂ hd) (le_max_right _ _)))
    have hME : M ^ E₂ ≤ M ^ E := Nat.pow_le_pow_right hM1 (le_max_left _ _)
    have htot : Kd * M ^ E ≤ Kd * (M ^ E + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
    dsimp only [Kd] at htot ⊢
    nlinarith
  have hComp : ComputableInO
      (fun a : RefuterInstance =>
        decodeWitness a.arity (resultWord (refuteSearch a.circuit (f a.arity) a.dim)))
      encRefuterInput encBits
      (fun a => ((encRefuterInput a).length + 2 ^ a.dim) ^ E)
      (fun a => ((encRefuterInput a).length + 2 ^ a.dim) ^ E) :=
    (hDecO.comp hPair).mono Kd
      (fun a => hdecBound a (hCdt _) (Nat.le_add_right _ _) (le_max_left _ _))
      (fun a => hdecBound a (hCds _) (Nat.le_add_left _ _) (le_max_right _ _))
  refine ⟨E, fun a => decodeWitness a.arity (resultWord (refuteSearch a.circuit (f a.arity) a.dim)),
    hComp, fun {n d} hdisp C hC => ?_⟩
  obtain ⟨x, hx, hne⟩ := refuter_result_of_disperser hdisp C hC
  dsimp only
  rw [hx, decodeWitness_resultWord]
  have hof : BitString.ofList n (List.ofFn x) = x := by
    funext i
    simp [BitString.ofList]
  exact ⟨by simp, by rwa [hof]⟩

/-- **Deterministic multi-tape Turing-machine `poly(n, 2 ^ d)` refuter**
([MishraSanthanam2026Revision1], Theorem 4.1, p. 21, with the local `4n - 9d` tightening).
For any polynomial-time Boolean function
family `f : ∀ n, BooleanFunction n`, there exist constants `K, E`, a single function `w`, and
time/space bounds `t, s` realized by one deterministic multi-tape Turing machine such that for
every `n, d` where `f n` is a `d`-affine disperser and every circuit `C` with
`C.size + 9 * d < 4 * n`:

* the machine halts on `encRefuterInput ⟨n, d, C⟩` in time `t ≤ K * (n + 2 ^ d) ^ E` and
  space `s ≤ K * (n + 2 ^ d) ^ E`;
* the output `w ⟨n, d, C⟩` is an `n`-bit witness on which `C` and `f n` disagree. -/
theorem exists_poly_turing_refuter_of_computableInPolyTime
    {f : ∀ n, BooleanFunction n}
    (hf : ComputableInPolyTime
      (fun x : List Bool => f x.length (BitString.ofList x.length x)) encBits encBool) :
    ∃ (K E : ℕ) (w : RefuterInstance → List Bool) (t s : RefuterInstance → ℕ),
      ComputableInTimeAndSpace w encRefuterInput encBits t s ∧
      ∀ {n d : ℕ}, IsAffineDisperser (f n) d → ∀ (C : Circuit (fullSignature 2 Bool) n 1),
        C.size + 9 * d < 4 * n →
        t ⟨n, d, C⟩ ≤ K * (n + 2 ^ d) ^ E ∧
        s ⟨n, d, C⟩ ≤ K * (n + 2 ^ d) ^ E ∧
        (w ⟨n, d, C⟩).length = n ∧
        C.eval fullInterpretation (BitString.ofList n (w ⟨n, d, C⟩)) 0 ≠
          f n (BitString.ofList n (w ⟨n, d, C⟩)) := by
  obtain ⟨E, w, ⟨c, hts, -⟩, hcorr⟩ := exists_turing_refuter_of_computableInPolyTime hf
  refine ⟨c * (2953 ^ E + 1), 2 * E, w, _, _, hts, fun {n d} hdisp C hC => ?_⟩
  obtain ⟨hlen, hne⟩ := hcorr hdisp C hC
  have h2pos : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 Nat.zero_lt_two
  have hN1 : 1 ≤ n + 2 ^ d := by omega
  have hsum : n + C.size + d + 1 ≤ 6 * (n + 2 ^ d) := by omega
  have hL : (encRefuterInput ⟨n, d, C⟩).length ≤ 2952 * (n + 2 ^ d) ^ 2 := calc
    (encRefuterInput ⟨n, d, C⟩).length
      ≤ 82 * (n + C.size + d + 1) ^ 2 := length_encRefuterInput_le d C
    _ ≤ 82 * (6 * (n + 2 ^ d)) ^ 2 := Nat.mul_le_mul_left 82 (Nat.pow_le_pow_left hsum 2)
    _ = 2952 * (n + 2 ^ d) ^ 2 := by ring
  have h2sq : 2 ^ d ≤ (n + 2 ^ d) ^ 2 :=
    le_trans (Nat.le_add_left _ _) (Nat.le_self_pow (by decide) _)
  have hM : (encRefuterInput ⟨n, d, C⟩).length + 2 ^ d ≤ 2953 * (n + 2 ^ d) ^ 2 := by omega
  have hpow : ((encRefuterInput ⟨n, d, C⟩).length + 2 ^ d) ^ E ≤
      2953 ^ E * (n + 2 ^ d) ^ (2 * E) := calc
    _ ≤ (2953 * (n + 2 ^ d) ^ 2) ^ E := Nat.pow_le_pow_left hM E
    _ = 2953 ^ E * (n + 2 ^ d) ^ (2 * E) := by rw [mul_pow, ← pow_mul]
  have h1p : 1 ≤ (n + 2 ^ d) ^ (2 * E) := Nat.one_le_pow _ _ hN1
  have hbound : c * (((encRefuterInput ⟨n, d, C⟩).length + 2 ^ d) ^ E + 1) ≤
      c * (2953 ^ E + 1) * (n + 2 ^ d) ^ (2 * E) := by
    rw [mul_assoc]
    refine Nat.mul_le_mul_left c ?_
    rw [Nat.add_mul, one_mul]
    omega
  exact ⟨hbound, hbound, hlen, hne⟩

/-! ### Unconditional explicit instantiations -/

/-- Unconditional deterministic multi-tape Turing-machine refuter for
`Cslib.AffineDisperser.explicitDisperser`: refutes every circuit with
`C.size + 9 * (explicitThreshold n + 1) < 4 * n` in time and space
`K * (n + 2 ^ (explicitThreshold n + 1)) ^ E`. -/
theorem exists_poly_turing_refuter_explicitDisperser :
    ∃ (K E : ℕ) (w : RefuterInstance → List Bool) (t s : RefuterInstance → ℕ),
      ComputableInTimeAndSpace w encRefuterInput encBits t s ∧
      ∀ {n : ℕ} (C : Circuit (fullSignature 2 Bool) n 1),
        C.size + 9 * (Cslib.AffineDisperser.explicitThreshold n + 1) < 4 * n →
        t ⟨n, Cslib.AffineDisperser.explicitThreshold n + 1, C⟩ ≤
          K * (n + 2 ^ (Cslib.AffineDisperser.explicitThreshold n + 1)) ^ E ∧
        s ⟨n, Cslib.AffineDisperser.explicitThreshold n + 1, C⟩ ≤
          K * (n + 2 ^ (Cslib.AffineDisperser.explicitThreshold n + 1)) ^ E ∧
        (w ⟨n, Cslib.AffineDisperser.explicitThreshold n + 1, C⟩).length = n ∧
        C.eval fullInterpretation
            (BitString.ofList n (w ⟨n, Cslib.AffineDisperser.explicitThreshold n + 1, C⟩)) 0 ≠
          Cslib.AffineDisperser.explicitDisperser n
            (BitString.ofList n (w ⟨n, Cslib.AffineDisperser.explicitThreshold n + 1, C⟩)) := by
  obtain ⟨K, E, w, t, s, hts, hcorr⟩ :=
    exists_poly_turing_refuter_of_computableInPolyTime
      Cslib.AffineDisperser.computableInPolyTime_explicitDisperser
  exact ⟨K, E, w, t, s, hts, fun C hC =>
    hcorr (Cslib.AffineDisperser.isAffineDisperser_explicitDisperser _) C hC⟩

/-- Unconditional deterministic multi-tape Turing-machine refuter for
`Cslib.AffineDisperser.Li.primeDisperser`: refutes every circuit with
`C.size + 9 * (Li.primeThreshold n + 1) < 4 * n` in time and space
`K * (n + 2 ^ (Li.primeThreshold n + 1)) ^ E`. -/
theorem exists_poly_turing_refuter_primeDisperser :
    ∃ (K E : ℕ) (w : RefuterInstance → List Bool) (t s : RefuterInstance → ℕ),
      ComputableInTimeAndSpace w encRefuterInput encBits t s ∧
      ∀ {n : ℕ} (C : Circuit (fullSignature 2 Bool) n 1),
        C.size + 9 * (Cslib.AffineDisperser.Li.primeThreshold n + 1) < 4 * n →
        t ⟨n, Cslib.AffineDisperser.Li.primeThreshold n + 1, C⟩ ≤
          K * (n + 2 ^ (Cslib.AffineDisperser.Li.primeThreshold n + 1)) ^ E ∧
        s ⟨n, Cslib.AffineDisperser.Li.primeThreshold n + 1, C⟩ ≤
          K * (n + 2 ^ (Cslib.AffineDisperser.Li.primeThreshold n + 1)) ^ E ∧
        (w ⟨n, Cslib.AffineDisperser.Li.primeThreshold n + 1, C⟩).length = n ∧
        C.eval fullInterpretation
            (BitString.ofList n (w ⟨n, Cslib.AffineDisperser.Li.primeThreshold n + 1, C⟩)) 0 ≠
          Cslib.AffineDisperser.Li.primeDisperser n
            (BitString.ofList n (w ⟨n, Cslib.AffineDisperser.Li.primeThreshold n + 1, C⟩)) := by
  obtain ⟨K, E, w, t, s, hts, hcorr⟩ :=
    exists_poly_turing_refuter_of_computableInPolyTime
      Cslib.AffineDisperser.Li.computableInPolyTime_primeDisperser
  exact ⟨K, E, w, t, s, hts, fun C hC =>
    hcorr (Cslib.AffineDisperser.Li.isAffineDisperser_primeDisperser _) C hC⟩

end Cslib.Algorithms.WordRAM.Refuter4n
