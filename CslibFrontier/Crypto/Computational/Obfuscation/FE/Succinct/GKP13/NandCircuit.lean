/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.CodeComposition
public import CslibFrontier.Computability.Circuit.Boolean.WordConstant
public import CslibFrontier.Crypto.Computational.Homomorphic.PrimeGSW.Basic

import CslibFrontier.Computability.Circuit.Boolean.CarrySave.Reduce.PolyTime
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.BitString.Prefix
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.Nat.BigOperators
import CslibFrontier.Tactic.PolyTime

/-!
# NC1 homomorphic NAND circuit for prime-modulus GSW

Constructs an explicit `NC^1` De Morgan Boolean circuit family (`nandCircuit k p`) computing
`PrimeGSW.nandSerialized k p left right` on serialized `PrimeGSW` ciphertexts, proves exact
bitwise agreement across all well-sized inputs, bounds its depth by `O(log(k * log p))`
(`depth_nandCircuit_le`), and certifies uniform polynomial-time raw code synthesis (`nandCode`,
`computableInPolyTime_nandCode`).

To avoid modular division inside the circuit, each output residue of `PrimeGSW.nandEntry` is
expanded into `1 + rows k p * bitWidth p` precomputed modular bit weights `< p`, summed without
overflow via `Cslib.Circuits.Boolean.sumPairs`, reduced modulo `p` via parallel constant
subtractions (`carryLookahead`) and a balanced word-level OR tree, and concatenated across all
`(k + 1) * bitWidth p * (k + 1)` entries.

## Main definitions

* `Cslib.Crypto.Obfuscation.FE.GKP13.falseWordCircuit`, `.falseWordCode`,
  `.wordConstBitsCode`, `.concatCircuits`: shared Boolean-circuit word helpers.
* `Cslib.Crypto.Obfuscation.FE.GKP13.nandDepthBound`: explicit `O(log(k * log p))` depth bound.
* `Cslib.Crypto.Obfuscation.FE.GKP13.nandCircuit`, `.nandCode`: `NC^1` homomorphic `PrimeGSW`
  NAND circuit and raw code generator.

## Main results

* `Cslib.Crypto.Obfuscation.FE.GKP13.eval_falseWordCircuit`, `.falseWordCode_eq_code`,
  `.depth_falseWordCircuit_le`, `.wordConstBitsCode_eq_code`: word-constant circuit lemmas.
* `Cslib.Crypto.Obfuscation.FE.GKP13.ofFn_eval_concatCircuits`, `.depth_concatCircuits_le`,
  `.size_concatCircuits_le`, `.code_concatCircuits`: parallel block-concatenation interface.
* `Cslib.Crypto.Obfuscation.FE.GKP13.eval_nandCircuit`: exact bitwise agreement with
  `PrimeGSW.nandSerialized k p`.
* `Cslib.Crypto.Obfuscation.FE.GKP13.depth_nandCircuit_le`: explicit `NC^1` depth bound.
* `Cslib.Crypto.Obfuscation.FE.GKP13.nandCode_eq_code`, `.computableInPolyTime_nandCode`:
  exact code agreement and uniform polynomial-time synthesis.

## References

* [S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Section 6.1][AroraBarak09]
* [C. Gentry, A. Sahai, and B. Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*][GentrySahaiWaters2013]
* [R. E. Ladner and M. J. Fischer, *Parallel Prefix Computation*][LadnerFischer1980]
* S. Goldwasser, Y. T. Kalai, R. A. Popa, V. Vaikuntanathan, and N. Zeldovich, *Reusable Garbled
  Circuits and Succinct Functional Encryption*, STOC 2013 (background; exact section locators are
  not audited here).
* Builds natively on `cslib-frontier` (Apache-2.0, `origin/main` commit
  `f9e4ca3e6d8df92b0231df8a556aa24f8885babf`):
  `CslibFrontier/Crypto/Computational/Homomorphic/PrimeGSW/Basic.lean`,
  `CslibFrontier/Computability/Circuit/Boolean/CarrySave/Reduce/PolyTime.lean`,
  `CslibFrontier/Computability/Circuit/Boolean/CodeComposition.lean`, and
  `CslibFrontier/Computability/Circuit/Boolean/WordConstant.lean` (Samuel Schlesinger);
  with supporting imports from
  `CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/PolyTime/List/Range.lean`
  (Erik Demaine, Samuel Schlesinger, Olivia Daniels),
  `CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/PolyTime/Nat/BinaryDiv.lean`
  (Samuel Schlesinger, Karn Seth),
  `CslibFrontier/Foundations/Data/BitString/Binary.lean` (Samuel Schlesinger, Renfei Zhou),
  `CslibFrontier/Foundations/Data/BitString/Prefix.lean` (Renfei Zhou, Samuel Schlesinger),
  `CslibFrontier/Foundations/Data/List/Lookup.lean` (Christian Reitwiessner, Samuel Schlesinger),
  and `CslibFrontier/Foundations/Data/Nat/BigOperators.lean` (Karn Seth).
-/

public section

namespace Cslib.Crypto.Obfuscation.FE.GKP13

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.BitString
open Cslib.Crypto.Homomorphic PrimeGSW
open Turing.MultiTapeTM ComputableInPolyTime
open scoped BigOperators

local notation "Code" => List (Op × List ℕ) × List ℕ

/-! ### 1. Shared word-constant and parallel-concatenation circuit helpers -/

/-- Constant `w`-bit all-`false` circuit on `n` inputs using one constant gate. -/
def falseWordCircuit (n w : ℕ) : Circuit signature n w :=
  (Circuit.wiring signature fun _ : Fin w => (0 : Fin 1)).comp
    (Circuit.oneGate (Op.const false) Fin.elim0)

/-- Raw code of `falseWordCircuit n w`. -/
@[expose] def falseWordCode (n w : ℕ) : Code :=
  ([(.const false, [])], List.replicate w n)

/-- `falseWordCircuit n w` outputs all `false`. -/
theorem eval_falseWordCircuit (n w : ℕ) (x : BitString n) :
    (falseWordCircuit n w).eval interpretation x = fun _ => false := by
  funext i
  simp [falseWordCircuit, circuit_simps, interpretation]

/-- Raw code agreement for `falseWordCircuit`. -/
theorem falseWordCode_eq_code (n w : ℕ) :
    falseWordCode n w = (falseWordCircuit n w).code := by
  refine Prod.ext rfl ?_
  change List.replicate w n = List.ofFn (fun _ : Fin w => n)
  simp

/-- `falseWordCircuit` has depth at most `1`. -/
@[circuit_bound]
theorem depth_falseWordCircuit_le (n w : ℕ) : (falseWordCircuit n w).depth ≤ 1 := by
  circuit_bound [falseWordCircuit]

/-- `falseWordCircuit` has size `1`. -/
@[simp] theorem size_falseWordCircuit (n w : ℕ) : (falseWordCircuit n w).size = 1 := by
  simp [falseWordCircuit]

/-- Raw code for a constant word circuit given an explicit list of bits. -/
@[expose] def wordConstBitsCode (n : ℕ) (bits : List Bool) : Code :=
  ([(.const false, []), (.const true, [])],
    bits.map fun b => if b then n + 1 else n)

/-- Raw code agreement between `wordConstBitsCode` and `wordConstCircuit`. -/
theorem wordConstBitsCode_eq_code {n w : ℕ} (bits : List Bool) (hb : bits.length = w) :
    wordConstBitsCode n bits = (wordConstCircuit n (ofList w bits)).code := by
  have hw (i : Fin w) : ((wordConstCircuit n (ofList w bits)).outputs i).toNat =
      if bits.getD i.val false then n + 1 else n := by
    change (Wire.castAdd 0
      (((Circuit.oneGate (σ := signature) (n := n) (Op.const false) Fin.elim0).append
        (Circuit.oneGate (σ := signature) (n := n) (Op.const true) Fin.elim0)).outputs
        (if ofList w bits i then Fin.natAdd 1 0 else Fin.castAdd 1 0))).toNat = _
    have hof : ofList w bits i = bits.getD i.val false := rfl
    rw [hof]
    cases bits.getD i.val false <;> rfl
  refine Prod.ext rfl (List.ext_getElem (by simp [wordConstBitsCode, Circuit.code, hb])
    fun i hi _ => ?_)
  have hi' : i < w := by simpa [wordConstBitsCode, hb] using hi
  simp only [wordConstBitsCode, List.getElem_map, Circuit.code, List.getElem_ofFn, hw,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hb.symm ▸ hi'), Option.getD_some]

/-- Concatenate `k` equal-output-width circuits in parallel on shared `n` inputs. -/
def concatCircuits {n w : ℕ} : (k : ℕ) → (Fin k → Circuit signature n w) →
    Circuit signature n (k * w)
  | 0, _ => Circuit.wiring signature fun i => Fin.elim0 (Fin.cast (Nat.zero_mul w) i)
  | k + 1, cs =>
    (Circuit.wiring signature fun i : Fin ((k + 1) * w) =>
        Fin.cast (Nat.succ_mul k w) i).comp
      ((concatCircuits k fun j => cs j.castSucc).append (cs (Fin.last k)))

/-- Evaluating `concatCircuits` concatenates the component output lists in order. -/
theorem ofFn_eval_concatCircuits {n w : ℕ} (k : ℕ) (cs : Fin k → Circuit signature n w)
    (x : BitString n) :
    List.ofFn ((concatCircuits k cs).eval interpretation x) =
      (List.ofFn fun j => List.ofFn ((cs j).eval interpretation x)).flatten := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ_last, List.flatten_append, List.flatten_singleton, ← ih]
    simp only [concatCircuits, Circuit.eval_comp, Circuit.eval_wiring, Circuit.eval_append]
    have hcast : List.ofFn (fun i : Fin ((k + 1) * w) =>
        Fin.append ((concatCircuits k fun j => cs j.castSucc).eval interpretation x)
          ((cs (Fin.last k)).eval interpretation x) (Fin.cast (Nat.succ_mul k w) i)) =
        List.ofFn (Fin.append ((concatCircuits k fun j => cs j.castSucc).eval interpretation x)
          ((cs (Fin.last k)).eval interpretation x)) := by
      refine List.ext_getElem (by simp [Nat.succ_mul]) fun i h1 _ => ?_
      simp only [List.getElem_ofFn, Fin.cast_mk]
    rw [← List.ofFn_fin_append]
    exact hcast

/-- Depth of `concatCircuits` is bounded by any uniform depth bound on its components. -/
theorem depth_concatCircuits_le {n w k D : ℕ} (cs : Fin k → Circuit signature n w)
    (hD : ∀ j, (cs j).depth ≤ D) : (concatCircuits k cs).depth ≤ D := by
  induction k with
  | zero => simp [concatCircuits]
  | succ k ih =>
    have h1 := Circuit.depth_comp_le
      (Circuit.wiring signature fun i : Fin ((k + 1) * w) => Fin.cast (Nat.succ_mul k w) i)
      ((concatCircuits k fun j => cs j.castSucc).append (cs (Fin.last k)))
    have h2 := Circuit.depth_append_le (concatCircuits k fun j => cs j.castSucc) (cs (Fin.last k))
    have h3 : (Circuit.wiring signature fun i : Fin ((k + 1) * w) =>
        Fin.cast (Nat.succ_mul k w) i).depth = 0 := by simp
    have h4 := ih (fun j => cs j.castSucc) (fun j => hD j.castSucc)
    have h5 := hD (Fin.last k)
    simp only [concatCircuits]
    omega

/-- Size of `concatCircuits` is bounded by `k * S` when every component has size at most `S`. -/
theorem size_concatCircuits_le {n w k S : ℕ} (cs : Fin k → Circuit signature n w)
    (hS : ∀ j, (cs j).size ≤ S) : (concatCircuits k cs).size ≤ k * S := by
  induction k with
  | zero => simp [concatCircuits]
  | succ k ih =>
    have h1 := ih (fun j => cs j.castSucc) (fun j => hS j.castSucc)
    have h2 := hS (Fin.last k)
    simp only [concatCircuits, Circuit.size_comp, Circuit.size_wiring, Circuit.size_append,
      Nat.add_zero, Nat.succ_mul]
    omega

/-- Raw code of `concatCircuits` equals `appendCodes` of the component codes. -/
theorem code_concatCircuits {n w : ℕ} (k : ℕ) (cs : Fin k → Circuit signature n w) :
    (concatCircuits k cs).code = appendCodes n (List.ofFn fun j => (cs j).code) := by
  induction k with
  | zero => simp [concatCircuits, Circuit.code, Circuit.wiring]
  | succ k ih =>
    have hwir : (Circuit.wiring signature fun i : Fin ((k + 1) * w) =>
        Fin.cast (Nat.succ_mul k w) i).code = ([], List.range ((k + 1) * w)) := by
      refine Prod.ext rfl (List.ext_getElem (by simp [Circuit.code]) fun i hi _ => ?_)
      simp [Circuit.code, Circuit.wiring]
    have hlen : ((concatCircuits k fun j => cs j.castSucc).append (cs (Fin.last k))).code.2.length
        = (k + 1) * w := by
      simp [Circuit.code, Nat.succ_mul]
    rw [concatCircuits, Circuit.code_comp, hwir, Circuit.compCode_range_left _ _ _ hlen,
      Circuit.code_append, ih, List.ofFn_succ_last, appendCodes_append_singleton]

private def maskedAndCircuit (n W : ℕ) (sel₁ sel₂ : Fin n) (weight : ℕ) :
    Circuit signature n W :=
  (Circuit.wiring signature fun i : Fin W =>
      if weight.testBit i.val then Fin.natAdd 1 (0 : Fin 1) else Fin.castAdd 1 (0 : Fin 1)).comp
    ((Circuit.oneGate (Op.const false) Fin.elim0).append (Circuit.oneGate Op.and ![sel₁, sel₂]))

private def maskedAndCode (n W sel₁ sel₂ weight : ℕ) : Code :=
  ([(.const false, []), (.and, [sel₁, sel₂])],
    (List.range W).map fun i => if weight.testBit i then n + 1 else n)

private theorem maskedAndCode_eq_code {n W : ℕ} (sel₁ sel₂ : Fin n) (weight : ℕ) :
    maskedAndCode n W sel₁.val sel₂.val weight = (maskedAndCircuit n W sel₁ sel₂ weight).code := by
  have hw (i : Fin W) : ((maskedAndCircuit n W sel₁ sel₂ weight).outputs i).toNat =
      if weight.testBit i.val then n + 1 else n := by
    dsimp only [maskedAndCircuit, Circuit.comp, Circuit.wiring, Function.comp_apply,
      Program.appendedWire]
    split_ifs <;> rfl
  refine Prod.ext rfl (List.ext_getElem (by simp [maskedAndCode, Circuit.code]) fun i hi _ => ?_)
  simp only [maskedAndCode, List.getElem_map, List.getElem_range, Circuit.code,
    List.getElem_ofFn, hw]

private theorem val_eval_maskedAndCircuit {n W : ℕ} (sel₁ sel₂ : Fin n) {weight : ℕ}
    (hw : weight < 2 ^ W) (x : BitString n) :
    (BitString.equivFin W ((maskedAndCircuit n W sel₁ sel₂ weight).eval interpretation x) : ℕ) =
      if x sel₁ && x sel₂ then weight else 0 := by
  have hev : (maskedAndCircuit n W sel₁ sel₂ weight).eval interpretation x =
      fun i : Fin W => if weight.testBit i.val then (x sel₁ && x sel₂) else false := by
    funext i
    simp only [circuit_simps, maskedAndCircuit]
    split_ifs <;> rfl
  rw [hev]
  cases x sel₁ && x sel₂
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have : (fun i : Fin W => if weight.testBit i.val then false else false) = fun _ => false :=
      funext fun i => by split_ifs <;> rfl
    rw [this, BitString.val_equivFin_false]
  · simp only [↓reduceIte]
    have : (fun i : Fin W => if weight.testBit i.val then true else false) =
        fun i : Fin W => weight.testBit i.val :=
      funext fun i => by cases weight.testBit i.val <;> rfl
    rw [this, BitString.val_equivFin_testBit hw]

@[circuit_bound]
private theorem depth_maskedAndCircuit_le (n W : ℕ) (sel₁ sel₂ : Fin n) (weight : ℕ) :
    (maskedAndCircuit n W sel₁ sel₂ weight).depth ≤ 1 := by
  circuit_bound [maskedAndCircuit]

private def negWordConstCircuit (W c : ℕ) : Circuit signature W W :=
  wordConstCircuit W (fun i : Fin W => !(c.testBit i.val))

private def negWordConstCode (W c : ℕ) : Code :=
  ([(.const false, []), (.const true, [])],
    (List.range W).map fun i => if c.testBit i then W else W + 1)

private theorem negWordConstCode_eq_code (W c : ℕ) :
    negWordConstCode W c = (negWordConstCircuit W c).code := by
  have hw (i : Fin W) : ((negWordConstCircuit W c).outputs i).toNat =
      if c.testBit i.val then W else W + 1 := by
    dsimp only [negWordConstCircuit, wordConstCircuit, Circuit.comp, Circuit.wiring,
      Function.comp_apply, Program.appendedWire]
    by_cases h : c.testBit i.val <;> simp [h] <;> rfl
  refine Prod.ext rfl (List.ext_getElem (by simp [negWordConstCode, Circuit.code]) fun i hi _ => ?_)
  simp only [negWordConstCode, List.getElem_map, List.getElem_range, Circuit.code,
    List.getElem_ofFn, hw]

private theorem val_equivFin_not_testBit {W c : ℕ} (hc : c < 2 ^ W) :
    (BitString.equivFin W (fun i : Fin W => !(c.testBit i.val)) : ℕ) + c = 2 ^ W - 1 := by
  have h1 : (BitString.equivFin W (fun i : Fin W => !(c.testBit i.val)) : ℕ) +
      (BitString.equivFin W (fun i : Fin W => c.testBit i.val) : ℕ) = ∑ i : Fin W, 2 ^ i.val := by
    rw [BitString.val_equivFin_eq_sum, BitString.val_equivFin_eq_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by cases c.testBit i.val <;> simp
  rwa [BitString.val_equivFin_testBit hc, Nat.sum_fin_two_pow] at h1

/-! ### 2. Carry-save phase summation for one `PrimeGSW.nandEntry` -/

private def nandSummandCount (k p : ℕ) : ℕ :=
  1 + rows k p * bitWidth p

private def nandAccWidth (k p : ℕ) : ℕ :=
  bitWidth p + Nat.clog 2 (nandSummandCount k p + 1)

/-- Explicit `O(log(k * log p))` depth bound (`NC^1`) for `nandCircuit k p`. -/
@[expose] def nandDepthBound (k p : ℕ) : ℕ :=
  32 + 34 * Nat.clog 2 ((k + 1) * (bitWidth p + 1) + 1)

private def gWeight (p i d j : ℕ) : ℕ :=
  (if i = j then 2 ^ d else 0) % p

private def negPowWeight (p m : ℕ) : ℕ :=
  (p - 2 ^ m % p) % p

private theorem nandSummandCount_mul_lt_pow_accWidth (k p : ℕ) :
    nandSummandCount k p * p < 2 ^ nandAccWidth k p := by
  have h1 : p < 2 ^ bitWidth p := lt_pow_bitWidth p
  have h2 : nandSummandCount k p < 2 ^ Nat.clog 2 (nandSummandCount k p + 1) :=
    lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_pow_clog (by decide) _)
  rw [nandAccWidth, pow_add, Nat.mul_comm (2 ^ bitWidth p)]
  exact Nat.mul_lt_mul_of_lt_of_lt h2 h1

private theorem lt_pow_nandAccWidth_of_lt_p {k p a : ℕ} (ha : a < p) :
    a < 2 ^ nandAccWidth k p :=
  lt_of_lt_of_le (lt_trans ha (lt_pow_bitWidth p))
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))

private theorem leftNandWire_lt {k p : ℕ} (i : Fin (k + 1)) (d : Fin (bitWidth p))
    (r : Fin (k + 1)) (l : Fin (bitWidth p)) :
    (i.val * bitWidth p + d.val) * rows k p + r.val * bitWidth p + l.val <
      ciphertextWidth k p := by
  have h1 : i.val * bitWidth p + d.val < rows k p := by
    have := (finProdFinEquiv (i, d)).isLt
    simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk] at this
    unfold rows
    nlinarith
  have h2 : r.val * bitWidth p + l.val < rows k p := by
    have := (finProdFinEquiv (r, l)).isLt
    simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk] at this
    unfold rows
    nlinarith
  have h3 : (i.val * bitWidth p + d.val + 1) * rows k p ≤ ciphertextWidth k p :=
    Nat.mul_le_mul_right _ h1
  unfold ciphertextWidth at h3 ⊢
  nlinarith

private theorem rightNandWire_lt {k p : ℕ} (r : Fin (k + 1)) (l : Fin (bitWidth p))
    (j : Fin (k + 1)) (m : Fin (bitWidth p)) :
    ((r.val * bitWidth p + l.val) * (k + 1) + j.val) * bitWidth p + m.val <
      ciphertextWidth k p := by
  have h1 : r.val * bitWidth p + l.val < rows k p := by
    have := (finProdFinEquiv (r, l)).isLt
    simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk] at this
    unfold rows
    nlinarith
  have h2 : j.val * bitWidth p + m.val < rows k p := by
    have := (finProdFinEquiv (j, m)).isLt
    simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk] at this
    unfold rows
    nlinarith
  have h3 : (r.val * bitWidth p + l.val + 1) * rows k p ≤ ciphertextWidth k p :=
    Nat.mul_le_mul_right _ h1
  have h4 : ((r.val * bitWidth p + l.val) * (k + 1) + j.val) * bitWidth p =
      (r.val * bitWidth p + l.val) * rows k p + j.val * bitWidth p := by
    unfold rows
    ring
  rw [h4]
  nlinarith

private def leftNandWire {k p : ℕ} (i : Fin (k + 1)) (d : Fin (bitWidth p))
    (r : Fin (k + 1)) (l : Fin (bitWidth p)) : Fin (ciphertextWidth k p + ciphertextWidth k p) :=
  Fin.castAdd (ciphertextWidth k p)
    ⟨(i.val * bitWidth p + d.val) * rows k p + r.val * bitWidth p + l.val,
      leftNandWire_lt i d r l⟩

private def rightNandWire {k p : ℕ} (r : Fin (k + 1)) (l : Fin (bitWidth p))
    (j : Fin (k + 1)) (m : Fin (bitWidth p)) : Fin (ciphertextWidth k p + ciphertextWidth k p) :=
  Fin.natAdd (ciphertextWidth k p)
    ⟨((r.val * bitWidth p + l.val) * (k + 1) + j.val) * bitWidth p + m.val,
      rightNandWire_lt r l j m⟩

private def nandEntryLeaves {k p : ℕ} (i : Fin (k + 1)) (d : Fin (bitWidth p))
    (j : Fin (k + 1)) :
    List (Circuit signature (ciphertextWidth k p + ciphertextWidth k p)
      (nandAccWidth k p + nandAccWidth k p)) :=
  let cW := ciphertextWidth k p
  let W := nandAccWidth k p
  let gLeaf := pairWithZero (wordConstCircuit (cW + cW)
    (fun b : Fin W => (gWeight p i.val d.val j.val).testBit b.val))
  let pLeaves := (List.ofFn fun r : Fin (k + 1) =>
    (List.ofFn fun l : Fin (bitWidth p) =>
      List.ofFn fun m : Fin (bitWidth p) =>
        pairWithZero (maskedAndCircuit (cW + cW) W
          (leftNandWire i d r l) (rightNandWire r l j m) (negPowWeight p m.val))).flatten).flatten
  gLeaf :: pLeaves

private theorem length_nandEntryLeaves {k p : ℕ} (i : Fin (k + 1)) (d : Fin (bitWidth p))
    (j : Fin (k + 1)) : (nandEntryLeaves i d j).length = nandSummandCount k p := by
  simp only [nandEntryLeaves, nandSummandCount, rows, List.length_cons, List.length_flatten,
    List.map_ofFn, Function.comp_def, List.length_ofFn, List.sum_ofFn, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

private theorem depth_mem_nandEntryLeaves {k p : ℕ} (i : Fin (k + 1)) (d : Fin (bitWidth p))
    (j : Fin (k + 1)) {C} (hC : C ∈ nandEntryLeaves i d j) : C.depth ≤ 1 := by
  rcases List.mem_cons.mp hC with rfl | hR
  · exact (depth_pairWithZero_le _).trans (max_le (depth_wordConstCircuit_le ..) le_rfl)
  · obtain ⟨a, ha, hCa⟩ := List.mem_flatten.mp hR
    obtain ⟨r, rfl⟩ := List.mem_ofFn.mp ha
    obtain ⟨b, hb, hCb⟩ := List.mem_flatten.mp hCa
    obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hb
    obtain ⟨m, rfl⟩ := List.mem_ofFn.mp hCb
    exact (depth_pairWithZero_le _).trans (max_le (depth_maskedAndCircuit_le ..) le_rfl)

private def nandEntrySumCircuit {k p : ℕ} (i : Fin (k + 1)) (d : Fin (bitWidth p))
    (j : Fin (k + 1)) : Circuit signature (ciphertextWidth k p + ciphertextWidth k p)
      (nandAccWidth k p) :=
  sumPairs (ciphertextWidth k p + ciphertextWidth k p) (nandAccWidth k p) (nandEntryLeaves i d j)

private def nandProdSum {k p : ℕ} (i : Fin (k + 1)) (d : Fin (bitWidth p)) (j : Fin (k + 1))
    (x : BitString (ciphertextWidth k p + ciphertextWidth k p)) : ℕ :=
  ∑ r : Fin (k + 1), ∑ l : Fin (bitWidth p), ∑ m : Fin (bitWidth p),
    if x (leftNandWire i d r l) && x (rightNandWire r l j m) then negPowWeight p m.val else 0

private theorem eval_nandEntrySumCircuit_val {k p : ℕ} (hp : 2 ≤ p)
    (i : Fin (k + 1)) (d : Fin (bitWidth p)) (j : Fin (k + 1))
    (x : BitString (ciphertextWidth k p + ciphertextWidth k p)) :
    let S := (BitString.equivFin (nandAccWidth k p)
      ((nandEntrySumCircuit i d j).eval interpretation x) : ℕ)
    S = gWeight p i.val d.val j.val + nandProdSum i d j x ∧
      gWeight p i.val d.val j.val + nandProdSum i d j x < nandSummandCount k p * p := by
  have hp0 : 0 < p := by omega
  have hg_lt : gWeight p i.val d.val j.val < p := Nat.mod_lt _ hp0
  have hprod_le : nandProdSum i d j x ≤ rows k p * bitWidth p * p := by
    calc nandProdSum i d j x
        ≤ ∑ _ : Fin (k + 1), ∑ _ : Fin (bitWidth p), ∑ _ : Fin (bitWidth p), p :=
          Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => by
            split_ifs
            · exact (Nat.mod_lt _ hp0).le
            · exact Nat.zero_le p
      _ = rows k p * bitWidth p * p := by simp [rows, Nat.mul_assoc]
  have hS_lt : gWeight p i.val d.val j.val + nandProdSum i d j x < nandSummandCount k p * p := by
    unfold nandSummandCount
    rw [Nat.add_mul, Nat.one_mul]
    omega
  refine ⟨?_, hS_lt⟩
  rw [nandEntrySumCircuit, val_eval_sumPairs]
  have hgw : gWeight p i.val d.val j.val < 2 ^ nandAccWidth k p := lt_pow_nandAccWidth_of_lt_p hg_lt
  have hmap : ((nandEntryLeaves i d j).map fun C =>
      pairVal (C.eval interpretation x) % 2 ^ nandAccWidth k p).sum =
      gWeight p i.val d.val j.val + nandProdSum i d j x := by
    simp only [nandEntryLeaves, nandProdSum, List.map_cons, List.sum_cons, List.map_flatten,
      List.sum_flatten, List.map_ofFn, Function.comp_def, pairVal_eval_pairWithZero, List.sum_ofFn,
      eval_wordConstCircuit, BitString.val_equivFin_testBit hgw, Nat.mod_eq_of_lt hgw]
    congr 1
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun l _ =>
      Finset.sum_congr rfl fun m _ => ?_
    have hw : negPowWeight p m.val < 2 ^ nandAccWidth k p :=
      lt_pow_nandAccWidth_of_lt_p (Nat.mod_lt _ hp0)
    rw [val_eval_maskedAndCircuit _ _ hw]
    split_ifs <;> simp [Nat.mod_eq_of_lt hw]
  rw [hmap, Nat.mod_eq_of_lt (lt_trans hS_lt (nandSummandCount_mul_lt_pow_accWidth k p))]

private theorem binaryEntry_eq_sum_bits (cols w : ℕ) (bits : List Bool) (r c : ℕ) :
    Cslib.Matrix.binaryEntry cols w bits r c =
      ∑ m : Fin w, (bits.getD ((r * cols + c) * w + m.val) false).toNat * 2 ^ m.val := by
  unfold Cslib.Matrix.binaryEntry
  have hrow : listRow w (r * cols + c) bits =
      List.ofFn (fun m : Fin w => bits.getD ((r * cols + c) * w + m.val) false) := by
    rw [listRow_eq_ofFn w (⟨r * cols + c, Nat.lt_succ_self _⟩ : Fin (r * cols + c + 1)) bits]
    refine congrArg List.ofFn (funext fun m => ?_)
    simp [block, ofList, finProdFinEquiv, Nat.add_comm, Nat.mul_comm]
  rw [hrow, Nat.foldr_bit_ofFn]

private theorem nandEntrySum_cast_eq {k p : ℕ} (hp : 2 ≤ p)
    (i : Fin (k + 1)) (d : Fin (bitWidth p)) (j : Fin (k + 1))
    (left right : List Bool) (hl : left.length = ciphertextWidth k p)
    (hr : right.length = ciphertextWidth k p) :
    let x := ofList (ciphertextWidth k p + ciphertextWidth k p) (left ++ right)
    ((gWeight p i.val d.val j.val + nandProdSum i d j x : ℕ) : ZMod p) =
      ((nandEntry k p left right i.val d.val j.val : ℕ) : ZMod p) := by
  have hp0 : 0 < p := by omega
  have : NeZero p := ⟨by omega⟩
  intro x
  have hx : x = Fin.append (ofList (ciphertextWidth k p) left)
      (ofList (ciphertextWidth k p) right) := ofList_append hl hr
  have hL (r : Fin (k + 1)) (l : Fin (bitWidth p)) :
      x (leftNandWire i d r l) =
        left.getD ((i.val * bitWidth p + d.val) * rows k p + r.val * bitWidth p + l.val) false := by
    rw [hx, leftNandWire, Fin.append_left]
    rfl
  have hR (r : Fin (k + 1)) (l : Fin (bitWidth p)) (m : Fin (bitWidth p)) :
      x (rightNandWire r l j m) =
        right.getD (((r.val * bitWidth p + l.val) * (k + 1) + j.val) * bitWidth p + m.val)
          false := by
    rw [hx, rightNandWire, Fin.append_right]
    rfl
  have hprodC : (nandProdSum i d j x : ZMod p) =
      -(((List.range (k + 1)).map fun r =>
        ((List.range (bitWidth p)).map fun l =>
          if left.getD ((i.val * bitWidth p + d.val) * ((k + 1) * bitWidth p) +
              r * bitWidth p + l) false then
            Cslib.Matrix.binaryEntry (k + 1) (bitWidth p) right (r * bitWidth p + l) j.val
          else 0).sum).sum : ZMod p) := by
    simp only [nandProdSum, List.map_range_eq_ofFn, List.sum_ofFn, Nat.cast_sum,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun l _ => ?_
    rw [hL r l]
    have hnw (m : Fin (bitWidth p)) :
        (negPowWeight p m.val : ZMod p) = -((2 : ZMod p) ^ m.val) := by
      unfold negPowWeight
      rw [ZMod.natCast_mod, Nat.cast_sub (Nat.mod_lt _ hp0).le, ZMod.natCast_self, zero_sub,
        ZMod.natCast_mod, Nat.cast_pow, Nat.cast_ofNat]
    cases hb : left.getD ((i.val * bitWidth p + d.val) * rows k p + r.val * bitWidth p + l.val)
        false
    · simp only [rows] at hb
      simp only [hb, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.cast_zero,
        Finset.sum_const_zero, neg_zero]
    · simp only [rows] at hb
      simp only [hb, ↓reduceIte, Bool.true_and, binaryEntry_eq_sum_bits, Nat.cast_sum,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [hR r l m]
      cases right.getD (((r.val * bitWidth p + l.val) * (k + 1) + j.val) * bitWidth p + m.val)
          false <;> simp [hnw m]
  rw [Nat.cast_add, hprodC, nandEntry, natSubMod_eq_val, ZMod.natCast_zmod_val, sub_eq_add_neg]
  congr 1
  simp [gWeight, ZMod.natCast_mod]

private theorem eval_nandEntrySumCircuit_spec {k p : ℕ} (hp : 2 ≤ p)
    (i : Fin (k + 1)) (d : Fin (bitWidth p)) (j : Fin (k + 1))
    (left right : List Bool) (hl : left.length = ciphertextWidth k p)
    (hr : right.length = ciphertextWidth k p) :
    let x := ofList (ciphertextWidth k p + ciphertextWidth k p) (left ++ right)
    let S := (BitString.equivFin (nandAccWidth k p)
      ((nandEntrySumCircuit i d j).eval interpretation x) : ℕ)
    S < nandSummandCount k p * p ∧ S % p = nandEntry k p left right i.val d.val j.val := by
  have hp0 : 0 < p := by omega
  have : NeZero p := ⟨by omega⟩
  have ⟨hval, hS_lt⟩ := eval_nandEntrySumCircuit_val hp i d j
    (ofList (ciphertextWidth k p + ciphertextWidth k p) (left ++ right))
  refine ⟨hval.symm ▸ hS_lt, ?_⟩
  rw [hval]
  have hcast := congrArg ZMod.val (nandEntrySum_cast_eq hp i d j left right hl hr)
  rw [ZMod.val_natCast, ZMod.val_natCast] at hcast
  have hltRes : nandEntry k p left right i.val d.val j.val < p := Nat.mod_lt _ hp0
  rwa [Nat.mod_eq_of_lt hltRes] at hcast

/-! ### 3. Logarithmic-depth modular reduction `S ↦ lowBits (bitWidth p) (S % p)` -/

private def subConstCircuit (W c : ℕ) : Circuit signature W (W + 1) :=
  (carryLookahead W).comp
    (((Circuit.wiring signature id).append (negWordConstCircuit W c)).append
      (Circuit.oneGate (Op.const true) Fin.elim0))

private def subConstCode (W c : ℕ) : Code :=
  compCode W (carryLookahead W).code
    (appendCode W (appendCode W ([], List.range W) (negWordConstCode W c))
      ([(.const true, [])], [W]))

private theorem subConstCode_eq_code (W c : ℕ) :
    subConstCode W c = (subConstCircuit W c).code := by
  have hid : ([], List.range W) = (Circuit.wiring signature (id : Fin W → Fin W)).code :=
    (Circuit.code_wiring_id (σ := signature) (n := W)).symm
  have htrue : ([(.const true, [])], [W]) =
      (Circuit.oneGate (σ := signature) (n := W) (Op.const true) Fin.elim0).code := rfl
  rw [subConstCode, hid, negWordConstCode_eq_code, htrue, appendCode_code, appendCode_code,
    compCode_code]
  rfl

private theorem eval_subConstCircuit {W c : ℕ} (hc : c < 2 ^ W) (x : BitString W) :
    let out := (subConstCircuit W c).eval interpretation x
    out (Fin.last W) = decide (c ≤ (BitString.equivFin W x : ℕ)) ∧
      (c ≤ (BitString.equivFin W x : ℕ) →
        (BitString.equivFin W (Fin.init out) : ℕ) = (BitString.equivFin W x : ℕ) - c) := by
  let notC : BitString W := fun i => !(c.testBit i.val)
  have hadd := val_eval_carryLookahead x notC true
  have hnot : (BitString.equivFin W notC : ℕ) + c = 2 ^ W - 1 := val_equivFin_not_testBit hc
  have hout : (subConstCircuit W c).eval interpretation x =
      (carryLookahead W).eval interpretation (Fin.append (Fin.append x notC) (fun _ => true)) := by
    simp only [circuit_simps, subConstCircuit, negWordConstCircuit, eval_wordConstCircuit,
      Function.comp_id, notC]
    rfl
  dsimp only
  rw [hout]
  rw [BitString.val_equivFin_succ] at hadd
  have hinit := (BitString.equivFin W
    (Fin.init ((carryLookahead W).eval interpretation
      (Fin.append (Fin.append x notC) (fun _ => true))))).isLt
  have hpow : 1 ≤ 2 ^ W := Nat.one_le_pow W 2 (by decide)
  cases hco : ((carryLookahead W).eval interpretation
      (Fin.append (Fin.append x notC) (fun _ => true))) (Fin.last W)
  · simp only [hco, Bool.toNat_false, zero_mul, Nat.add_zero, Bool.toNat_true] at hadd
    refine ⟨?_, fun h => by omega⟩
    symm
    exact decide_eq_false (by omega)
  · simp only [hco, Bool.toNat_true, one_mul] at hadd
    refine ⟨?_, fun _ => by omega⟩
    symm
    exact decide_eq_true (by omega)

@[circuit_bound]
private theorem depth_subConstCircuit_le (W c : ℕ) :
    (subConstCircuit W c).depth ≤ 8 + 2 * Nat.clog 2 (W + 1) := by
  circuit_bound [subConstCircuit, negWordConstCircuit]

private def geConstCircuit (W c : ℕ) : Circuit signature W 1 :=
  (Circuit.wiring signature fun _ : Fin 1 => Fin.last W).comp (subConstCircuit W c)

private def geConstCode (W c : ℕ) : Code :=
  compCode W ([], [W]) (subConstCode W c)

private theorem geConstCode_eq_code (W c : ℕ) :
    geConstCode W c = (geConstCircuit W c).code := by
  have hlast : ([], [W]) = (Circuit.wiring signature fun _ : Fin 1 => Fin.last W).code := rfl
  rw [geConstCode, hlast, subConstCode_eq_code, compCode_code]
  rfl

private theorem eval_geConstCircuit {W c : ℕ} (hc : c < 2 ^ W) (x : BitString W) :
    (geConstCircuit W c).eval interpretation x 0 =
      decide (c ≤ (BitString.equivFin W x : ℕ)) := by
  simpa [geConstCircuit, circuit_simps] using (eval_subConstCircuit hc x).1

private def maskQuotientStage (W w : ℕ) (hw : w ≤ W) : Circuit signature ((W + 1) + 1) w :=
  Circuit.pi fun b : Fin w =>
    ((Formula.input (Fin.castAdd 1 (Fin.last W))).and
      ((Formula.input (Fin.natAdd (W + 1) 0)).not)).and
      (Formula.input (Fin.castAdd 1 (Fin.castSucc ⟨b.val, lt_of_lt_of_le b.isLt hw⟩))) |>.toCircuit

private def maskQuotientStageCode (W w : ℕ) : Code :=
  appendCodes ((W + 1) + 1) ((List.range w).map fun b =>
    ([(.not, [W + 1]), (.and, [W, W + 2]), (.and, [W + 3, b])], [W + 4]))

private theorem maskQuotientStageCode_eq_code (W w : ℕ) (hw : w ≤ W) :
    maskQuotientStageCode W w = (maskQuotientStage W w hw).code := by
  rw [maskQuotientStage, Circuit.code_pi, maskQuotientStageCode, List.map_range_eq_ofFn]
  rfl

@[circuit_bound]
private theorem depth_maskQuotientStage_le (W w : ℕ) (hw : w ≤ W) :
    (maskQuotientStage W w hw).depth ≤ 3 :=
  Circuit.depth_pi_le _ fun b => by circuit_bound

private theorem bitWidth_le_nandAccWidth (k p : ℕ) : bitWidth p ≤ nandAccWidth k p :=
  Nat.le_add_right _ _

private def quotientBinCircuit (k p q : ℕ) : Circuit signature (nandAccWidth k p) (bitWidth p) :=
  (maskQuotientStage (nandAccWidth k p) (bitWidth p) (bitWidth_le_nandAccWidth k p)).comp
    ((subConstCircuit (nandAccWidth k p) (q * p)).append
      (geConstCircuit (nandAccWidth k p) ((q + 1) * p)))

private def quotientBinCode (k p q : ℕ) : Code :=
  let W := nandAccWidth k p
  compCode W (maskQuotientStageCode W (bitWidth p))
    (appendCode W (subConstCode W (q * p)) (geConstCode W ((q + 1) * p)))

private theorem quotientBinCode_eq_code (k p q : ℕ) :
    quotientBinCode k p q = (quotientBinCircuit k p q).code := by
  unfold quotientBinCode quotientBinCircuit
  dsimp only
  rw [maskQuotientStageCode_eq_code _ _ (bitWidth_le_nandAccWidth k p),
    subConstCode_eq_code, geConstCode_eq_code, appendCode_code, compCode_code]

private theorem eval_quotientBinCircuit {k p q : ℕ} (hq : q < nandSummandCount k p)
    (x : BitString (nandAccWidth k p)) (b : Fin (bitWidth p)) :
    let X := (BitString.equivFin (nandAccWidth k p) x : ℕ)
    (quotientBinCircuit k p q).eval interpretation x b =
      if q * p ≤ X ∧ X < (q + 1) * p then (X - q * p).testBit b.val else false := by
  have hMlt := nandSummandCount_mul_lt_pow_accWidth k p
  have hq1 : (q + 1) * p ≤ nandSummandCount k p * p := Nat.mul_le_mul_right p hq
  have hq0 : q * p ≤ (q + 1) * p := Nat.mul_le_mul_right p (Nat.le_succ q)
  have hsub := eval_subConstCircuit (lt_of_le_of_lt (hq0.trans hq1) hMlt) x
  have hge := eval_geConstCircuit (lt_of_le_of_lt hq1 hMlt) x
  have hev : (quotientBinCircuit k p q).eval interpretation x b =
      (((subConstCircuit (nandAccWidth k p) (q * p)).eval interpretation x (Fin.last _) &&
        !((geConstCircuit (nandAccWidth k p) ((q + 1) * p)).eval interpretation x 0)) &&
        ((subConstCircuit (nandAccWidth k p) (q * p)).eval interpretation x
          (Fin.castSucc ⟨b.val, lt_of_lt_of_le b.isLt (bitWidth_le_nandAccWidth k p)⟩))) := by
    simp only [quotientBinCircuit, maskQuotientStage, circuit_simps, Fin.append_left,
      Fin.append_right]
  rw [hev, hsub.1, hge]
  set X := (BitString.equivFin (nandAccWidth k p) x : ℕ)
  by_cases h1 : q * p ≤ X <;> by_cases h2 : (q + 1) * p ≤ X
  · simp [h1, h2]
  · dsimp only
    rw [ite_eq_left (⟨h1, by omega⟩ : q * p ≤ X ∧ X < (q + 1) * p)]
    simp only [h1, h2, decide_true, decide_false, Bool.not_false, Bool.and_true, Bool.true_and]
    have hdiff := hsub.2 h1
    have hbit := BitString.testBit_equivFin
      (Fin.init ((subConstCircuit (nandAccWidth k p) (q * p)).eval interpretation x))
      ⟨b.val, lt_of_lt_of_le b.isLt (bitWidth_le_nandAccWidth k p)⟩
    rw [hdiff] at hbit
    exact hbit.symm
  · simp [h1, h2]
  · simp [h1, h2]

@[circuit_bound]
private theorem depth_quotientBinCircuit_le (k p q : ℕ) :
    (quotientBinCircuit k p q).depth ≤ 11 + 2 * Nat.clog 2 (nandAccWidth k p + 1) := by
  have hc := Circuit.depth_comp_le
    (maskQuotientStage (nandAccWidth k p) (bitWidth p) (bitWidth_le_nandAccWidth k p))
    ((subConstCircuit (nandAccWidth k p) (q * p)).append
      (geConstCircuit (nandAccWidth k p) ((q + 1) * p)))
  have ha := Circuit.depth_append_le (subConstCircuit (nandAccWidth k p) (q * p))
    (geConstCircuit (nandAccWidth k p) ((q + 1) * p))
  have hm := depth_maskQuotientStage_le (nandAccWidth k p) (bitWidth p)
    (bitWidth_le_nandAccWidth k p)
  have hs := depth_subConstCircuit_le (nandAccWidth k p) (q * p)
  have hg : (geConstCircuit (nandAccWidth k p) ((q + 1) * p)).depth ≤
      8 + 2 * Nat.clog 2 (nandAccWidth k p + 1) := by
    have h1 := Circuit.depth_comp_le
      (Circuit.wiring signature fun _ : Fin 1 => Fin.last (nandAccWidth k p))
      (subConstCircuit (nandAccWidth k p) ((q + 1) * p))
    have h2 := depth_subConstCircuit_le (nandAccWidth k p) ((q + 1) * p)
    simp only [Circuit.depth_wiring] at h1
    unfold geConstCircuit
    omega
  unfold quotientBinCircuit
  omega

private def orWordGate (w : ℕ) : Circuit signature (w + w) w :=
  Circuit.pi fun b : Fin w => Circuit.oneGate Op.or ![Fin.castAdd w b, Fin.natAdd w b]

private def orWordGateCode (w : ℕ) : Code :=
  appendCodes (w + w) ((List.range w).map fun b => ([(.or, [b, w + b])], [w + w]))

private theorem orWordGateCode_eq_code (w : ℕ) :
    orWordGateCode w = (orWordGate w).code := by
  rw [orWordGate, Circuit.code_pi, orWordGateCode, List.map_range_eq_ofFn]
  rfl

private theorem eval_orWordGate {w : ℕ} (a b : BitString w) (i : Fin w) :
    (orWordGate w).eval interpretation (Fin.append a b) i = (a i || b i) := by
  simp only [orWordGate, circuit_simps, interpretation, Fin.append_left, Fin.append_right]

@[circuit_bound]
private theorem depth_orWordGate_le (w : ℕ) : (orWordGate w).depth ≤ 1 :=
  Circuit.depth_pi_le _ fun _ => by simp

private theorem eval_balanced_orWordGate {n w : ℕ} (leaves : List (Circuit signature n w))
    (x : BitString n) (b : Fin w) :
    (Circuit.balanced (orWordGate w) (falseWordCircuit n w) leaves).eval interpretation x b =
      true ↔ ∃ C ∈ leaves, C.eval interpretation x b = true := by
  rw [Circuit.eval_balanced]
  exact List.balancedFold_induction
    (op := fun u v => (orWordGate w).eval interpretation (Fin.append u v))
    (e := (falseWordCircuit n w).eval interpretation x)
    (f := fun C => C.eval interpretation x)
    (p := fun l (v : BitString w) => v b = true ↔ ∃ C ∈ l, C.eval interpretation x b = true)
    (by simp [eval_falseWordCircuit])
    (fun C => by simp)
    (fun l₁ l₂ u v _ _ ih₁ ih₂ => by
      rw [eval_orWordGate, Bool.or_eq_true, ih₁, ih₂]
      simp [or_and_right, exists_or]) leaves

private def modPCircuit (k p : ℕ) : Circuit signature (nandAccWidth k p) (bitWidth p) :=
  Circuit.balanced (orWordGate (bitWidth p)) (falseWordCircuit (nandAccWidth k p) (bitWidth p))
    (List.ofFn fun q : Fin (nandSummandCount k p) => quotientBinCircuit k p q.val)

private def modPCode (k p : ℕ) : Code :=
  let W := nandAccWidth k p
  balancedCode W (orWordGateCode (bitWidth p)) (falseWordCode W (bitWidth p))
    ((List.range (nandSummandCount k p)).map fun q => quotientBinCode k p q)

private theorem modPCode_eq_code (k p : ℕ) : modPCode k p = (modPCircuit k p).code := by
  have hmap : ((List.range (nandSummandCount k p)).map fun q => quotientBinCode k p q) =
      (List.ofFn fun q : Fin (nandSummandCount k p) => quotientBinCircuit k p q.val).map
        Circuit.code := by
    rw [List.map_ofFn, List.map_range_eq_ofFn]
    exact congrArg List.ofFn (funext fun q => quotientBinCode_eq_code k p q.val)
  unfold modPCode modPCircuit
  dsimp only
  rw [orWordGateCode_eq_code, falseWordCode_eq_code, hmap, balancedCode_eq_code]

private theorem eval_modPCircuit {k p : ℕ} (hp : 2 ≤ p) (x : BitString (nandAccWidth k p))
    (hS : (BitString.equivFin (nandAccWidth k p) x : ℕ) < nandSummandCount k p * p)
    (b : Fin (bitWidth p)) :
    (modPCircuit k p).eval interpretation x b =
      ((BitString.equivFin (nandAccWidth k p) x : ℕ) % p).testBit b.val := by
  set X := (BitString.equivFin (nandAccWidth k p) x : ℕ)
  apply Bool.eq_iff_iff.mpr
  rw [modPCircuit, eval_balanced_orWordGate]
  constructor
  · rintro ⟨C, hC, htrue⟩
    obtain ⟨q, rfl⟩ := List.mem_ofFn.mp hC
    rw [eval_quotientBinCircuit q.isLt x b] at htrue
    split_ifs at htrue with hband
    · have hsub : X - q.val * p < p := by
        have : (q.val + 1) * p = q.val * p + p := by ring
        omega
      have hmod : X % p = X - q.val * p := by
        conv_lhs => rw [show X = q.val * p + (X - q.val * p) by omega]
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hsub]
      rwa [hmod]
  · intro hbit
    have hqLt : X / p < nandSummandCount k p := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    refine ⟨quotientBinCircuit k p (X / p), List.mem_ofFn.mpr ⟨⟨X / p, hqLt⟩, rfl⟩, ?_⟩
    rw [eval_quotientBinCircuit hqLt x b]
    have hdiv := Nat.div_add_mod X p
    have hmodlt : X % p < p := Nat.mod_lt X (by omega)
    have hband : X / p * p ≤ X ∧ X < (X / p + 1) * p := by
      have : (X / p + 1) * p = X / p * p + p := by ring
      rw [Nat.mul_comm] at hdiv
      omega
    have hsub : X - X / p * p = X % p := by
      rw [Nat.mul_comm] at hdiv
      omega
    rw [ite_eq_left hband, hsub]
    exact hbit

/-! ### 4. Complete `NC^1` homomorphic NAND circuit (`nandCircuit`, `nandCode`) -/

private def nandEntryCircuit {k p : ℕ} (i : Fin (k + 1)) (d : Fin (bitWidth p))
    (j : Fin (k + 1)) :
    Circuit signature (ciphertextWidth k p + ciphertextWidth k p) (bitWidth p) :=
  (modPCircuit k p).comp (nandEntrySumCircuit i d j)

private theorem nandEntries_mul_eq (k p : ℕ) :
    ((k + 1) * bitWidth p * (k + 1)) * bitWidth p = ciphertextWidth k p := by
  unfold ciphertextWidth rows
  ring

private def decodeEntryTriple (k p idx : ℕ) : ℕ × ℕ × ℕ :=
  let w := bitWidth p
  let stride := w * (k + 1)
  (idx / stride, (idx % stride) / (k + 1), (idx % stride) % (k + 1))

private theorem decodeEntryTriple_spec {k p : ℕ} (hp : 2 ≤ p)
    (idx : Fin ((k + 1) * bitWidth p * (k + 1))) :
    (decodeEntryTriple k p idx.val).1 < k + 1 ∧
      (decodeEntryTriple k p idx.val).2.1 < bitWidth p ∧
      (decodeEntryTriple k p idx.val).2.2 < k + 1 ∧
      idx.val = ((decodeEntryTriple k p idx.val).1 * bitWidth p +
        (decodeEntryTriple k p idx.val).2.1) * (k + 1) +
        (decodeEntryTriple k p idx.val).2.2 := by
  have hw : 0 < bitWidth p := lt_of_lt_of_le (by decide) (two_le_bitWidth hp)
  have hk1 : 0 < k + 1 := Nat.succ_pos k
  have hst : 0 < bitWidth p * (k + 1) := Nat.mul_pos hw hk1
  have hmul : (k + 1) * bitWidth p * (k + 1) = bitWidth p * (k + 1) * (k + 1) := by ring
  have hi : idx.val / (bitWidth p * (k + 1)) < k + 1 :=
    Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.isLt hmul)
  have hmod : idx.val % (bitWidth p * (k + 1)) < (k + 1) * bitWidth p :=
    lt_of_lt_of_eq (Nat.mod_lt idx.val hst) (Nat.mul_comm _ _)
  have hd : idx.val % (bitWidth p * (k + 1)) / (k + 1) < bitWidth p := Nat.div_lt_of_lt_mul hmod
  have hj : idx.val % (bitWidth p * (k + 1)) % (k + 1) < k + 1 := Nat.mod_lt _ hk1
  refine ⟨hi, hd, hj, ?_⟩
  have h1 := Nat.div_add_mod idx.val (bitWidth p * (k + 1))
  have h2 := Nat.div_add_mod (idx.val % (bitWidth p * (k + 1))) (k + 1)
  change idx.val = _
  dsimp only [decodeEntryTriple]
  nlinarith

private theorem flatMap_range_mul (a b : ℕ) (g : ℕ → List Bool) :
    ((List.range a).flatMap fun r => (List.range b).flatMap fun c => g (r * b + c)) =
      (List.range (a * b)).flatMap g := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ih, Nat.succ_mul,
      List.range_add, List.flatMap_append, List.flatMap_map]

private theorem div_mod_mul_add {q r m : ℕ} (hm : 0 < m) (hr : r < m) :
    (q * m + r) / m = q ∧ (q * m + r) % m = r := by
  rw [Nat.mul_comm q m, Nat.mul_add_div hm, Nat.div_eq_of_lt hr, Nat.add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  exact ⟨rfl, rfl⟩

private theorem flatMap_triple_eq_ofFn {k p : ℕ} (hp : 2 ≤ p) (f : ℕ → ℕ → ℕ → List Bool) :
    ((List.range (k + 1)).flatMap fun i => (List.range (bitWidth p)).flatMap fun d =>
      (List.range (k + 1)).flatMap fun j => f i d j) =
    (List.ofFn fun idx : Fin ((k + 1) * bitWidth p * (k + 1)) =>
      let t := decodeEntryTriple k p idx.val
      f t.1 t.2.1 t.2.2).flatten := by
  have hw : 0 < bitWidth p := lt_of_lt_of_le (by decide) (two_le_bitWidth hp)
  have h1 : ((List.range (k + 1)).flatMap fun i => (List.range (bitWidth p)).flatMap fun d =>
      (List.range (k + 1)).flatMap fun j => f i d j) =
      (List.range ((k + 1) * bitWidth p)).flatMap fun s =>
        (List.range (k + 1)).flatMap fun j => f (s / bitWidth p) (s % bitWidth p) j := by
    rw [← flatMap_range_mul (k + 1) (bitWidth p)]
    refine List.flatMap_congr fun i _ => List.flatMap_congr fun d hd => ?_
    have ⟨hd1, hd2⟩ := div_mod_mul_add (q := i) hw (List.mem_range.mp hd)
    rw [hd1, hd2]
  have h2 : ((List.range ((k + 1) * bitWidth p)).flatMap fun s =>
      (List.range (k + 1)).flatMap fun j => f (s / bitWidth p) (s % bitWidth p) j) =
      (List.range ((k + 1) * bitWidth p * (k + 1))).flatMap fun u =>
        let s := u / (k + 1)
        f (s / bitWidth p) (s % bitWidth p) (u % (k + 1)) := by
    rw [← flatMap_range_mul ((k + 1) * bitWidth p) (k + 1)]
    refine List.flatMap_congr fun s _ => List.flatMap_congr fun j hj => ?_
    have ⟨hj1, hj2⟩ := div_mod_mul_add (q := s) (Nat.succ_pos k) (List.mem_range.mp hj)
    dsimp only
    rw [hj1, hj2]
  rw [h1, h2, List.flatMap_def, List.map_range_eq_ofFn]
  refine congrArg List.flatten (congrArg List.ofFn (funext fun idx => ?_))
  have ht := decodeEntryTriple_spec hp idx
  set t := decodeEntryTriple k p idx.val
  have ⟨h1d, h1m⟩ := div_mod_mul_add (q := t.1 * bitWidth p + t.2.1) (Nat.succ_pos k) ht.2.2.1
  have ⟨h2d, h2m⟩ := div_mod_mul_add (q := t.1) hw ht.2.1
  dsimp only
  rw [ht.2.2.2, h1d, h1m, h2d, h2m]

private def nandEntryCircuitAt {k p : ℕ} (hp : 2 ≤ p)
    (idx : Fin ((k + 1) * bitWidth p * (k + 1))) :
    Circuit signature (ciphertextWidth k p + ciphertextWidth k p) (bitWidth p) :=
  let t := decodeEntryTriple k p idx.val
  let ht := decodeEntryTriple_spec hp idx
  nandEntryCircuit ⟨t.1, ht.1⟩ ⟨t.2.1, ht.2.1⟩ ⟨t.2.2, ht.2.2.1⟩

/-- Explicit `NC^1` De Morgan Boolean circuit computing `PrimeGSW.nandSerialized k p`. -/
def nandCircuit (k p : ℕ) :
    Circuit signature (ciphertextWidth k p + ciphertextWidth k p) (ciphertextWidth k p) :=
  private_decl% (if hp : 2 ≤ p then
    (Circuit.wiring signature fun idx : Fin (ciphertextWidth k p) =>
        Fin.cast (nandEntries_mul_eq k p).symm idx).comp
      (concatCircuits ((k + 1) * bitWidth p * (k + 1)) (nandEntryCircuitAt hp))
  else falseWordCircuit (ciphertextWidth k p + ciphertextWidth k p) (ciphertextWidth k p))

/-- Exact bitwise agreement between `nandCircuit k p` and `PrimeGSW.nandSerialized k p` on all
well-sized serialized ciphertext words. -/
theorem eval_nandCircuit (k p : ℕ) (left right : List Bool)
    (hl : left.length = ciphertextWidth k p) (hr : right.length = ciphertextWidth k p) :
    List.ofFn ((nandCircuit k p).eval interpretation
        (ofList (ciphertextWidth k p + ciphertextWidth k p) (left ++ right))) =
      nandSerialized k p left right := by
  unfold nandCircuit
  split_ifs with hp
  · have hcast : ∀ (v : BitString (((k + 1) * bitWidth p * (k + 1)) * bitWidth p)),
        List.ofFn (v ∘ fun idx : Fin (ciphertextWidth k p) =>
          Fin.cast (nandEntries_mul_eq k p).symm idx) = List.ofFn v := fun v =>
      List.ext_getElem (by simp [nandEntries_mul_eq]) fun _ _ _ => by simp [Fin.cast]
    rw [Circuit.eval_comp, Circuit.eval_wiring, hcast, ofFn_eval_concatCircuits, nandSerialized,
      flatMap_triple_eq_ofFn hp]
    refine congrArg List.flatten (congrArg List.ofFn (funext fun idx => ?_))
    have ht := decodeEntryTriple_spec hp idx
    set t := decodeEntryTriple k p idx.val
    have hspec := eval_nandEntrySumCircuit_spec hp ⟨t.1, ht.1⟩ ⟨t.2.1, ht.2.1⟩ ⟨t.2.2, ht.2.2.1⟩
      left right hl hr
    rw [lowBits_eq_ofFn]
    refine congrArg List.ofFn (funext fun b => ?_)
    rw [nandEntryCircuitAt, nandEntryCircuit, Circuit.eval_comp, eval_modPCircuit hp _ hspec.1 b,
      hspec.2]
  · rw [eval_falseWordCircuit, List.ofFn_const]
    rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl
    · simp [nandSerialized, ciphertextWidth, rows, bitWidth]
    · have hbw : bitWidth 1 = 1 := by decide
      have hne (i d j : ℕ) : nandEntry k 1 left right i d j = 0 := by
        simp [nandEntry, natSubMod, Nat.mod_one]
      have hrep (n : ℕ) (xs : List Bool) (b : Bool) (h : ∀ x ∈ xs, x = b) :
          xs = List.replicate xs.length b := List.eq_replicate_iff.mpr ⟨rfl, h⟩
      have hall : ∀ b ∈ nandSerialized k 1 left right, b = false := by
        intro b hb
        simp only [nandSerialized, hbw, hne, List.mem_flatMap, lowBits] at hb
        obtain ⟨_, _, _, _, _, _, hb'⟩ := hb
        simpa using hb'
      rw [hrep (ciphertextWidth k 1) (nandSerialized k 1 left right) false hall,
        length_nandSerialized]

private theorem clog_nandSummandCount_le (k p : ℕ) :
    Nat.clog 2 (nandSummandCount k p) ≤ 2 * Nat.clog 2 ((k + 1) * (bitWidth p + 1) + 1) := by
  have hM : nandSummandCount k p ≤ ((k + 1) * (bitWidth p + 1) + 1) ^ 2 := by
    unfold nandSummandCount rows
    have h1 : (k + 1) * bitWidth p ≤ (k + 1) * (bitWidth p + 1) :=
      Nat.mul_le_mul_left _ (Nat.le_succ _)
    have h2 : bitWidth p ≤ (k + 1) * (bitWidth p + 1) := by nlinarith
    nlinarith
  calc Nat.clog 2 (nandSummandCount k p)
      ≤ Nat.clog 2 (((k + 1) * (bitWidth p + 1) + 1) ^ 2) := Nat.clog_mono_right 2 hM
    _ ≤ 2 * Nat.clog 2 ((k + 1) * (bitWidth p + 1) + 1) := by
        refine Nat.clog_le_of_le_pow ?_
        rw [pow_mul']
        exact Nat.pow_le_pow_left (Nat.le_pow_clog (b := 2) (by decide) _) 2

private theorem clog_nandAccWidth_succ_le (k p : ℕ) :
    Nat.clog 2 (nandAccWidth k p + 1) ≤ 1 + 2 * Nat.clog 2 ((k + 1) * (bitWidth p + 1) + 1) := by
  have hlog : Nat.clog 2 (nandSummandCount k p + 1) ≤ nandSummandCount k p + 1 :=
    Nat.clog_le_of_le_pow (Nat.le_of_lt (Nat.lt_pow_self (by decide)))
  have hW : nandAccWidth k p + 1 ≤ 2 * ((k + 1) * (bitWidth p + 1) + 1) ^ 2 := by
    have h1 : (k + 1) * bitWidth p ≤ (k + 1) * (bitWidth p + 1) :=
      Nat.mul_le_mul_left _ (Nat.le_succ _)
    have h2 : bitWidth p ≤ (k + 1) * (bitWidth p + 1) := by nlinarith
    unfold nandAccWidth nandSummandCount rows at hlog ⊢
    nlinarith
  calc Nat.clog 2 (nandAccWidth k p + 1)
      ≤ Nat.clog 2 (2 * ((k + 1) * (bitWidth p + 1) + 1) ^ 2) := Nat.clog_mono_right 2 hW
    _ ≤ 1 + 2 * Nat.clog 2 ((k + 1) * (bitWidth p + 1) + 1) := by
        refine Nat.clog_le_of_le_pow ?_
        rw [pow_add, pow_one, pow_mul']
        exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (Nat.le_pow_clog (b := 2) (by decide) _) 2)

private theorem depth_nandEntryCircuit_le {k p : ℕ} (i : Fin (k + 1)) (d : Fin (bitWidth p))
    (j : Fin (k + 1)) : (nandEntryCircuit i d j).depth ≤ nandDepthBound k p := by
  have hsum : (nandEntrySumCircuit i d j).depth ≤
      9 + 2 * Nat.clog 2 (nandAccWidth k p + 1) + 12 * Nat.clog 2 (nandSummandCount k p) := by
    have h := depth_sumPairs_le (nandEntryLeaves i d j) (D := 1)
      (fun _ hC => depth_mem_nandEntryLeaves i d j hC)
    rw [length_nandEntryLeaves] at h
    unfold nandEntrySumCircuit
    omega
  have hmod : (modPCircuit k p).depth ≤
      11 + 2 * Nat.clog 2 (nandAccWidth k p + 1) + Nat.clog 2 (nandSummandCount k p) := by
    have h := Circuit.depth_balanced_le_max (orWordGate (bitWidth p))
      (falseWordCircuit (nandAccWidth k p) (bitWidth p))
      (l := List.ofFn fun q : Fin (nandSummandCount k p) => quotientBinCircuit k p q.val)
      (D := 11 + 2 * Nat.clog 2 (nandAccWidth k p + 1))
      (fun C hC => by
        obtain ⟨q, rfl⟩ := List.mem_ofFn.mp hC
        exact depth_quotientBinCircuit_le ..)
    have hor : (orWordGate (bitWidth p)).depth ≤ 1 := depth_orWordGate_le _
    have hunit : (falseWordCircuit (nandAccWidth k p) (bitWidth p)).depth ≤ 1 :=
      depth_falseWordCircuit_le ..
    simp only [List.length_ofFn] at h
    have hmul : (orWordGate (bitWidth p)).depth * Nat.clog 2 (nandSummandCount k p) ≤
        Nat.clog 2 (nandSummandCount k p) := by
      simpa using Nat.mul_le_mul_right _ hor
    unfold modPCircuit
    omega
  have hcomp := Circuit.depth_comp_le (modPCircuit k p) (nandEntrySumCircuit i d j)
  have hM := clog_nandSummandCount_le k p
  have hW := clog_nandAccWidth_succ_le k p
  unfold nandEntryCircuit nandDepthBound
  omega

/-- Explicit `O(log(k * log p))` depth bound (`NC^1`) for `nandCircuit k p`. -/
@[circuit_bound]
theorem depth_nandCircuit_le (k p : ℕ) : (nandCircuit k p).depth ≤ nandDepthBound k p := by
  unfold nandCircuit
  split_ifs with hp
  · have hc := Circuit.depth_comp_le
      (Circuit.wiring signature fun idx : Fin (ciphertextWidth k p) =>
        Fin.cast (nandEntries_mul_eq k p).symm idx)
      (concatCircuits ((k + 1) * bitWidth p * (k + 1)) (nandEntryCircuitAt hp))
    have hcat : (concatCircuits ((k + 1) * bitWidth p * (k + 1))
        (nandEntryCircuitAt hp)).depth ≤ nandDepthBound k p :=
      depth_concatCircuits_le _ fun idx => depth_nandEntryCircuit_le _ _ _
    simp only [Circuit.depth_wiring] at hc
    omega
  · have := depth_falseWordCircuit_le (ciphertextWidth k p + ciphertextWidth k p)
      (ciphertextWidth k p)
    unfold nandDepthBound
    omega

private def nandEntryLeavesCode (k p i d j : ℕ) : List Code :=
  let cW := ciphertextWidth k p
  let n := cW + cW
  let W := nandAccWidth k p
  let w := bitWidth p
  let R := rows k p
  let gCode := pairWithZeroCode n W (wordConstBitsCode n (lowBits W (gWeight p i d j)))
  let pCodes := ((List.range (k + 1)).map fun r =>
    ((List.range w).map fun l =>
      (List.range w).map fun m =>
        pairWithZeroCode n W
          (maskedAndCode n W ((i * w + d) * R + r * w + l)
            (cW + (((r * w + l) * (k + 1) + j) * w + m))
            (negPowWeight p m))).flatten).flatten
  gCode :: pCodes

private theorem nandEntryLeavesCode_eq_map {k p : ℕ} (i : Fin (k + 1)) (d : Fin (bitWidth p))
    (j : Fin (k + 1)) :
    nandEntryLeavesCode k p i.val d.val j.val = (nandEntryLeaves i d j).map Circuit.code := by
  simp only [nandEntryLeavesCode, nandEntryLeaves, List.map_cons]
  congr 1
  · rw [← pairWithZeroCode_eq_code,
      wordConstBitsCode_eq_code _ (length_lowBits (nandAccWidth k p) _)]
    have hbits : ofList (nandAccWidth k p)
        (lowBits (nandAccWidth k p) (gWeight p i.val d.val j.val)) =
        fun b : Fin (nandAccWidth k p) => (gWeight p i.val d.val j.val).testBit b.val := by
      funext b
      simp [ofList, lowBits_eq_ofFn]
    rw [hbits]
  · simp only [List.map_flatten, List.map_ofFn, List.map_range_eq_ofFn, Function.comp_def]
    refine congrArg List.flatten (congrArg List.ofFn (funext fun r =>
      congrArg List.flatten (congrArg List.ofFn (funext fun l =>
        congrArg List.ofFn (funext fun m => ?_)))))
    rw [← pairWithZeroCode_eq_code, ← maskedAndCode_eq_code]
    simp [leftNandWire, rightNandWire, Nat.add_comm]

/-- Raw De Morgan circuit code generator for `nandCircuit k p`. -/
def nandCode (k p : ℕ) : Code :=
  private_decl% (let cW := ciphertextWidth k p
  let n := cW + cW
  if 2 ≤ p then
    let W := nandAccWidth k p
    let mp := modPCode k p
    appendCodes n ((List.range ((k + 1) * bitWidth p * (k + 1))).map fun idx =>
      let (r, l, m) := decodeEntryTriple k p idx
      compCode n mp (sumPairsCode n W (nandEntryLeavesCode k p r l m)))
  else falseWordCode n cW)

/-- Exact raw-code agreement between `nandCode k p` and `(nandCircuit k p).code`. -/
theorem nandCode_eq_code (k p : ℕ) : nandCode k p = (nandCircuit k p).code := by
  unfold nandCode nandCircuit
  dsimp only
  split_ifs with hp
  · have hwir : (Circuit.wiring signature fun idx : Fin (ciphertextWidth k p) =>
        Fin.cast (nandEntries_mul_eq k p).symm idx).code = ([], List.range (ciphertextWidth k p)) :=
      by refine Prod.ext rfl (List.ext_getElem (by simp [Circuit.code]) fun i hi _ => by
          simp [Circuit.code, Circuit.wiring])
    have hlen : (concatCircuits ((k + 1) * bitWidth p * (k + 1))
        (nandEntryCircuitAt hp)).code.2.length = ciphertextWidth k p := by
      simp [Circuit.code, nandEntries_mul_eq]
    rw [Circuit.code_comp, hwir, Circuit.compCode_range_left _ _ _ hlen, code_concatCircuits,
      List.map_range_eq_ofFn]
    congr 1
    refine congrArg List.ofFn (funext fun idx => ?_)
    let t := decodeEntryTriple k p idx.val
    let ht := decodeEntryTriple_spec hp idx
    change compCode (ciphertextWidth k p + ciphertextWidth k p) (modPCode k p)
        (sumPairsCode (ciphertextWidth k p + ciphertextWidth k p) (nandAccWidth k p)
          (nandEntryLeavesCode k p t.1 t.2.1 t.2.2)) =
      (nandEntryCircuit (⟨t.1, ht.1⟩ : Fin (k + 1)) (⟨t.2.1, ht.2.1⟩ : Fin (bitWidth p))
        (⟨t.2.2, ht.2.2.1⟩ : Fin (k + 1))).code
    rw [nandEntryCircuit, nandEntrySumCircuit, modPCode_eq_code,
      nandEntryLeavesCode_eq_map (⟨t.1, ht.1⟩ : Fin (k + 1))
        (⟨t.2.1, ht.2.1⟩ : Fin (bitWidth p)) (⟨t.2.2, ht.2.2.1⟩ : Fin (k + 1)),
      sumPairsCode_eq_code, compCode_code]
  · exact falseWordCode_eq_code _ _

/-! ### 5. Uniform polynomial-time synthesis of `nandCode` -/

section PolyTime

variable {α : Type} {enc : α ↪ List Bool}

/-- `falseWordCode` is computable in uniform polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_falseWordCode {n w : α → ℕ}
    (hn : ComputableInPolyTime n enc encNat) (hw : ComputableInPolyTime w enc encUnary) :
    ComputableInPolyTime (fun a => falseWordCode (n a) (w a)) enc encCode := by
  polytime [falseWordCode]

/-- `wordConstBitsCode` is computable in uniform polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_wordConstBitsCode {n : α → ℕ} {bits : α → List Bool}
    (hn : ComputableInPolyTime n enc encNat) (hb : ComputableInPolyTime bits enc encBits) :
    ComputableInPolyTime (fun a => wordConstBitsCode (n a) (bits a)) enc encCode := by
  have _ : ComputableInPolyTime bits enc (encList encBool) :=
    (bits_encList_polyTime encBool).1.comp hb
  polytime [wordConstBitsCode]

@[local fun_prop]
private theorem computableInPolyTime_nandSummandCount {k p : α → ℕ}
    (hk : ComputableInPolyTime k enc encUnary) (hp : ComputableInPolyTime p enc encNat) :
    ComputableInPolyTime (fun a => nandSummandCount (k a) (p a)) enc encUnary := by
  have _ := computableInPolyTime_bitWidth hp
  have _ := computableInPolyTime_rows hk hp
  unfold nandSummandCount
  fun_prop

@[local fun_prop]
private theorem computableInPolyTime_nandAccWidth {k p : α → ℕ}
    (hk : ComputableInPolyTime k enc encUnary) (hp : ComputableInPolyTime p enc encNat) :
    ComputableInPolyTime (fun a => nandAccWidth (k a) (p a)) enc encUnary := by
  have _ := computableInPolyTime_bitWidth hp
  unfold nandAccWidth
  fun_prop

@[local fun_prop]
private theorem computableInPolyTime_maskedAndCode {n W sel₁ sel₂ wt : α → ℕ}
    (hn : ComputableInPolyTime n enc encNat) (hW : ComputableInPolyTime W enc encUnary)
    (hs₁ : ComputableInPolyTime sel₁ enc encNat) (hs₂ : ComputableInPolyTime sel₂ enc encNat)
    (hwt : ComputableInPolyTime wt enc encNat) :
    ComputableInPolyTime (fun a => maskedAndCode (n a) (W a) (sel₁ a) (sel₂ a) (wt a))
      enc encCode := by
  polytime [maskedAndCode]

@[local fun_prop]
private theorem computableInPolyTime_negWordConstCode {W c : α → ℕ}
    (hW : ComputableInPolyTime W enc encUnary) (hc : ComputableInPolyTime c enc encNat) :
    ComputableInPolyTime (fun a => negWordConstCode (W a) (c a)) enc encCode := by
  polytime [negWordConstCode]

@[local fun_prop]
private theorem computableInPolyTime_subConstCode {W c : α → ℕ}
    (hW : ComputableInPolyTime W enc encUnary) (hc : ComputableInPolyTime c enc encNat) :
    ComputableInPolyTime (fun a => subConstCode (W a) (c a)) enc encCode := by
  have _ : ComputableInPolyTime (fun a => List.range (W a)) enc (encList encNat) :=
    range_binary.comp hW
  have _ : ComputableInPolyTime (fun a => (carryLookahead (W a)).code) enc encCode :=
    computableInPolyTime_carryLookahead.comp hW
  polytime [subConstCode]

@[local fun_prop]
private theorem computableInPolyTime_geConstCode {W c : α → ℕ}
    (hW : ComputableInPolyTime W enc encUnary) (hc : ComputableInPolyTime c enc encNat) :
    ComputableInPolyTime (fun a => geConstCode (W a) (c a)) enc encCode := by
  polytime [geConstCode]

@[local fun_prop]
private theorem computableInPolyTime_maskQuotientStageCode {W w : α → ℕ}
    (hW : ComputableInPolyTime W enc encNat) (hw : ComputableInPolyTime w enc encUnary) :
    ComputableInPolyTime (fun a => maskQuotientStageCode (W a) (w a)) enc encCode := by
  polytime [maskQuotientStageCode]

@[local fun_prop]
private theorem computableInPolyTime_quotientBinCode {k p q : α → ℕ}
    (hk : ComputableInPolyTime k enc encUnary) (hp : ComputableInPolyTime p enc encNat)
    (hq : ComputableInPolyTime q enc encUnary) :
    ComputableInPolyTime (fun a => quotientBinCode (k a) (p a) (q a)) enc encCode := by
  have _ := computableInPolyTime_bitWidth hp
  polytime [quotientBinCode]

@[local fun_prop]
private theorem computableInPolyTime_orWordGateCode {w : α → ℕ}
    (hw : ComputableInPolyTime w enc encUnary) :
    ComputableInPolyTime (fun a => orWordGateCode (w a)) enc encCode := by
  polytime [orWordGateCode]

@[local fun_prop]
private theorem computableInPolyTime_modPCode {k p : α → ℕ}
    (hk : ComputableInPolyTime k enc encUnary) (hp : ComputableInPolyTime p enc encNat) :
    ComputableInPolyTime (fun a => modPCode (k a) (p a)) enc encCode := by
  have _ := computableInPolyTime_bitWidth hp
  polytime [modPCode]

@[local fun_prop]
private theorem computableInPolyTime_gWeight {p i d j : α → ℕ}
    (hp : ComputableInPolyTime p enc encNat) (hi : ComputableInPolyTime i enc encUnary)
    (hd : ComputableInPolyTime d enc encUnary) (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun a => gWeight (p a) (i a) (d a) (j a)) enc encNat := by
  unfold gWeight
  exact binary_mod' (by polytime) hp

@[local fun_prop]
private theorem computableInPolyTime_negPowWeight {p m : α → ℕ}
    (hp : ComputableInPolyTime p enc encNat) (hm : ComputableInPolyTime m enc encUnary) :
    ComputableInPolyTime (fun a => negPowWeight (p a) (m a)) enc encNat :=
  binary_mod' (binary_sub' hp (binary_mod' (binary_pow' (const 2) hm) hp)) hp

@[local fun_prop]
private theorem computableInPolyTime_nandEntryLeavesCode {k p i d j : α → ℕ}
    (hk : ComputableInPolyTime k enc encUnary) (hp : ComputableInPolyTime p enc encNat)
    (hi : ComputableInPolyTime i enc encUnary) (hd : ComputableInPolyTime d enc encUnary)
    (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun a => nandEntryLeavesCode (k a) (p a) (i a) (d a) (j a))
      enc (encList encCode) := by
  have _ := computableInPolyTime_bitWidth hp
  have _ := computableInPolyTime_rows hk hp
  have _ := computableInPolyTime_ciphertextWidth hk hp
  polytime [nandEntryLeavesCode]

@[local fun_prop]
private theorem computableInPolyTime_decodeEntryTriple {k p idx : α → ℕ}
    (hk : ComputableInPolyTime k enc encUnary) (hp : ComputableInPolyTime p enc encNat)
    (hidx : ComputableInPolyTime idx enc encUnary) :
    ComputableInPolyTime (fun a => decodeEntryTriple (k a) (p a) (idx a))
      enc (encProd encUnary (encProd encUnary encUnary)) := by
  have _ := computableInPolyTime_bitWidth hp
  polytime [decodeEntryTriple]

/-- `nandCode k p` is computable in uniform polynomial time from unary `k` and binary `p`. -/
@[fun_prop]
theorem computableInPolyTime_nandCode {k p : α → ℕ}
    (hk : ComputableInPolyTime k enc encUnary) (hp : ComputableInPolyTime p enc encNat) :
    ComputableInPolyTime (fun a => nandCode (k a) (p a)) enc encCode := by
  have _ := computableInPolyTime_bitWidth hp
  have _ := computableInPolyTime_ciphertextWidth hk hp
  polytime [nandCode]

end PolyTime

end Cslib.Crypto.Obfuscation.FE.GKP13
