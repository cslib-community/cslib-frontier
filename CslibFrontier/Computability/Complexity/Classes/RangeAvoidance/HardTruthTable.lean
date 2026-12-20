/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.DeMorgan
public import CslibFrontier.Computability.Complexity.Classes.RangeAvoidance.Uniform
public import CslibFrontier.Computability.MCSP.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.PolyTime

/-!
# Hard Truth Tables in `APEPP`

Following [Korten, Section 3.1, Definitions 4–5 and Theorem 1][Korten2021], a bit string `x` of
length `N` is *computed by a De Morgan circuit of size `s`*
(`Cslib.Complexity.ComputedByCircuitOfSize`) when some circuit over cslib's De Morgan basis
(`Cslib.Circuits.Boolean.signature`, which includes Boolean constants alongside `∧`, `∨`, `¬`) on
`⌈log₂ N⌉` inputs with at most `s` gates evaluates to `x[i]` on the binary index
`Cslib.BitString.indexBits i` for every `i : Fin N` (leaving inputs `≥ N` unconstrained when `N`
is not a power of `2`). On powers of `2`, this coincides identically with `Cslib.MCSP`
(`Cslib.Complexity.computedByCircuitOfSize_truthTable_iff`).

The **Hard Truth Table** search problem (`Cslib.Complexity.HardTruthTable`) formalizes the
rounded-cutoff, constant-gate variant: given `1 ^ N`, find an `N`-bit string not computed by any
circuit over `Boolean.signature` of size at most
`hardTruthTableThreshold N = N / (2 * Nat.log 2 N)`. Both differences from Korten's exact source
formulation — rounding the denominator down from `2 * Real.logb 2 N` to `2 * Nat.log 2 N` before
dividing (so every natural gate count `s ≤ N / (2 * Real.logb 2 N)` satisfies
`s ≤ hardTruthTableThreshold N`, with agreement on powers of `2` and strict inequality at lengths
such as `N = 272`, where `hardTruthTableThreshold 272 = 17` whereas
`⌊272 / (2 * Real.logb 2 272)⌋ = 16`), and allowing Boolean constant gates in addition to
`{∧, ∨, ¬}` (`Boolean.DeMorgan.signature`) — make the witness requirement at least as strong on
every `2 ≤ N`. Consequently, every witness to `HardTruthTable N x` automatically satisfies Korten's
exact source condition (`HardTruthTable.not_computedByCircuitOfSize_of_le_real_logb`,
`HardTruthTable.not_exists_deMorganCircuit_of_le_real_logb`).

As in [Korten, Section 3, p. 9][Korten2021], small lengths `N` can fail to be total (for instance,
at `N = 2` the threshold is `1` and every `2`-bit string has a `1`-gate De Morgan circuit); on the
admitted large-length domain `Cslib.Complexity.HardTruthTableInstance` (`256 ≤ N`, encoded in unary
`1 ^ N` via `Cslib.Complexity.encHardTruthTable`), compact fixed-width binary circuit coding
(`3 + 2 * ⌈log₂ (n + s)⌉` bits per gate plus `⌈log₂ (n + s)⌉` bits for the output wire) strictly
stretches (`compactCodeLen < N`) for every `N ≥ 256` and surjects onto precisely the `N`-bit
strings computed by size-`s` De Morgan circuits.

Consequently, `Cslib.Complexity.HardTruthTableSearch` coincides identically with `avoidRel` of this
uniform polynomial-time stretching truth-table generator (`HardTruthTableSearch_eq_avoidRel`),
placing `HardTruthTableSearch` in `TFΣ₂^P` (`HardTruthTableSearch_mem_TFSigma2P`) and proving
[Korten, Section 3.1, Theorem 1][Korten2021]: `HardTruthTableSearch` reduces in polynomial time to
`RangeAvoidance` (`HardTruthTableSearch_searchReducible_RangeAvoidance`) and belongs to `APEPP`
(`HardTruthTableSearch_mem_APEPP`).

## Main definitions

* `Cslib.Complexity.ComputedByCircuitOfSize`: whether a bit string `x` is computed by a circuit
  over cslib's De Morgan basis with constants (`Boolean.signature`) on `⌈log₂ x.length⌉` inputs
  with at most `s` gates (library variant of [Korten, Section 3.1, Definition 4][Korten2021]).
* `Cslib.Complexity.hardTruthTableThreshold`: the rounded-denominator integer threshold
  `N / (2 * Nat.log 2 N)`, which upper-bounds every natural gate count
  `s ≤ N / (2 * Real.logb 2 N)` for `2 ≤ N`.
* `Cslib.Complexity.HardTruthTable`: the rounded-cutoff, constant-gate hard truth-table search
  relation on `ℕ` (variant of [Korten, Section 3.1, Definition 5][Korten2021]).
* `Cslib.Complexity.HardTruthTableInstance`, `Cslib.Complexity.encHardTruthTable`,
  `Cslib.Complexity.HardTruthTableSearch`: the admitted large-length domain (`256 ≤ N`) encoded in
  unary `1 ^ N` and its restricted search relation.

## Main results

* `Cslib.Complexity.computedByCircuitOfSize_truthTable_iff`: on powers of `2`,
  `ComputedByCircuitOfSize` coincides with `Cslib.MCSP`.
* `Cslib.Complexity.le_hardTruthTableThreshold_of_le_real_logb`,
  `Cslib.Complexity.HardTruthTable.not_computedByCircuitOfSize_of_le_real_logb`,
  `Cslib.Complexity.HardTruthTable.not_exists_deMorganCircuit_of_le_real_logb`: every witness to
  `HardTruthTable N x` (for `2 ≤ N`) satisfies Korten's exact real-logarithm cutoff
  `N / (2 * Real.logb 2 N)` over the constant-free `{∧, ∨, ¬}` basis (`Boolean.DeMorgan.signature`).
* `Cslib.Complexity.isTotalSearch_HardTruthTableSearch`: every `N ≥ 256` admits a hard truth table.
* `Cslib.Complexity.HardTruthTableSearch_mem_TFSigma2P`: `HardTruthTableSearch ∈ TFSigma2P`.
* `Cslib.Complexity.HardTruthTableSearch_searchReducible_RangeAvoidance`,
  `Cslib.Complexity.HardTruthTableSearch_mem_APEPP`: **Theorem 1 of
  [Korten, Section 3.1][Korten2021]** (`Hard Truth Table ≤_p RangeAvoidance`, hence in `APEPP`).

## References

* [O. Korten, *The Hardest Explicit Construction*, Section 3.1][Korten2021]
-/

@[expose] public section

namespace Cslib.Complexity

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean
open Turing.MultiTapeTM ComputableInPolyTime

/-! ### Hard Truth Table definitions and MCSP bridge -/

/-- A bit string `x` of length `N` is **computed by a De Morgan circuit of size at most `s`**
([Korten, Section 3.1, Definition 4][Korten2021]): some De Morgan circuit on `⌈log₂ N⌉` inputs with
at most `s` gates outputs `x[i]` on the binary numeral `BitString.indexBits i` for every
`i : Fin N`. When `N` is not a power of `2`, outputs on inputs `≥ N` are unconstrained. -/
def ComputedByCircuitOfSize (x : List Bool) (s : ℕ) : Prop :=
  ∃ c : Circuit signature (Nat.clog 2 x.length) 1,
    c.size ≤ s ∧
    ∀ i : Fin x.length, c.eval interpretation (BitString.indexBits i) 0 = x[i.val]

private theorem computedByCircuitOfSize_iff_of_length {x : List Bool} {N s : ℕ}
    (h : x.length = N) :
    ComputedByCircuitOfSize x s ↔
      ∃ c : Circuit signature (Nat.clog 2 N) 1,
        c.size ≤ s ∧
        ∀ i : Fin N,
          c.eval interpretation (BitString.indexBits i) 0 = x[i.val]'(h.symm ▸ i.isLt) := by
  subst h
  rfl

/-- On powers of `2`, `ComputedByCircuitOfSize` coincides identically with `Cslib.MCSP`. -/
theorem computedByCircuitOfSize_truthTable_iff {k s : ℕ} (f : BooleanFunction k) :
    ComputedByCircuitOfSize (List.ofFn (MCSP.truthTable k f)) s ↔
      ⟨k, MCSP.truthTable k f, s⟩ ∈ MCSP := by
  rw [computedByCircuitOfSize_iff_of_length List.length_ofFn, MCSP.mem_iff_exists_circuit]
  have hidx (i : Fin (2 ^ k)) : BitString.indexBits i =
      fun j : Fin (Nat.clog 2 (2 ^ k)) => i.val.testBit j.val :=
    funext fun j => by simp [BitString.indexBits, BitString.equivFin_symm_apply]
  simp only [hidx, List.getElem_ofFn]
  generalize hm : Nat.clog 2 (2 ^ k) = m
  rw [Nat.clog_pow 2 k one_lt_two] at hm
  subst hm
  refine exists_congr fun c => and_comm.trans (and_congr_left fun _ => ?_)
  rw [Circuit.computes_single_iff]
  exact ⟨fun h x => by
      simpa [(show (fun j : Fin k => (BitString.equivFin k x : ℕ).testBit j.val) = x from
        funext (BitString.testBit_equivFin x)), MCSP.Instance.function] using
        h (BitString.equivFin k x),
    fun h i => by
      simpa [(show (fun j : Fin k => i.val.testBit j.val) = (BitString.equivFin k).symm i from
        funext fun j => (BitString.equivFin_symm_apply i j).symm), MCSP.Instance.function] using
        h ((BitString.equivFin k).symm i)⟩

/-- The rounded-denominator integer circuit-size threshold `N / (2 * Nat.log 2 N)`. For every
`2 ≤ N`, every natural gate count `s ≤ N / (2 * Real.logb 2 N)` satisfies
`s ≤ hardTruthTableThreshold N` (`le_hardTruthTableThreshold_of_le_real_logb`). -/
def hardTruthTableThreshold (N : ℕ) : ℕ :=
  N / (2 * Nat.log 2 N)

/-- **Hard Truth Table** (rounded-cutoff, constant-gate variant of
[Korten, Section 3.1, Definition 5][Korten2021]): given `N`, find an `N`-bit string not computed by
any circuit over `Boolean.signature` of size at most `hardTruthTableThreshold N`. By
`HardTruthTable.not_exists_deMorganCircuit_of_le_real_logb`, every witness for `2 ≤ N` satisfies
Korten's exact real-logarithm cutoff over the constant-free `{∧, ∨, ¬}` basis. -/
def HardTruthTable (N : ℕ) (x : List Bool) : Prop :=
  x.length = N ∧ ¬ComputedByCircuitOfSize x (hardTruthTableThreshold N)

/-- Monotonicity of `ComputedByCircuitOfSize` in the circuit-size bound. -/
theorem ComputedByCircuitOfSize.mono {x : List Bool} {s₁ s₂ : ℕ}
    (h : ComputedByCircuitOfSize x s₁) (hs : s₁ ≤ s₂) :
    ComputedByCircuitOfSize x s₂ :=
  match h with
  | ⟨c, hc, heval⟩ => ⟨c, hc.trans hs, heval⟩

/-- Every natural gate count `s` at most Korten's real-logarithm cutoff `N / (2 * Real.logb 2 N)`
is at most the integer threshold `hardTruthTableThreshold N = N / (2 * Nat.log 2 N)` for `2 ≤ N`. -/
theorem le_hardTruthTableThreshold_of_le_real_logb {N s : ℕ} (hN : 2 ≤ N)
    (hs : (s : ℝ) ≤ (N : ℝ) / (2 * Real.logb 2 (N : ℝ))) :
    s ≤ hardTruthTableThreshold N := by
  have hk_pos : 0 < Nat.log 2 N := Nat.log_pos one_lt_two hN
  have hlog_le : (Nat.log 2 N : ℝ) ≤ Real.logb 2 (N : ℝ) := Real.natLog_le_logb N 2
  have hmul_real : (s : ℝ) * (2 * Real.logb 2 (N : ℝ)) ≤ N :=
    (le_div_iff₀ (mul_pos two_pos (lt_of_lt_of_le (Nat.cast_pos.mpr hk_pos) hlog_le))).mp hs
  have hmul_nat : s * (2 * Nat.log 2 N) ≤ N := by
    exact_mod_cast le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hlog_le zero_le_two) (Nat.cast_nonneg s)) hmul_real
  exact (Nat.le_div_iff_mul_le (by omega)).mpr hmul_nat

/-- Every witness to `HardTruthTable N x` (for `2 ≤ N`) avoids all circuits over
`Boolean.signature` of size at most Korten's real-logarithm cutoff `N / (2 * Real.logb 2 N)`. -/
theorem HardTruthTable.not_computedByCircuitOfSize_of_le_real_logb {N s : ℕ} {x : List Bool}
    (hN : 2 ≤ N) (hx : HardTruthTable N x)
    (hs : (s : ℝ) ≤ (N : ℝ) / (2 * Real.logb 2 (N : ℝ))) :
    ¬ComputedByCircuitOfSize x s :=
  fun h => hx.2 (h.mono (le_hardTruthTableThreshold_of_le_real_logb hN hs))

/-- Every witness to `HardTruthTable N x` (for `2 ≤ N`) satisfies Korten's exact source condition
([Korten, Section 3.1, Definitions 4–5][Korten2021]): no constant-free De Morgan circuit over
`{∧, ∨, ¬}` (`DeMorgan.signature`) of size at most `N / (2 * Real.logb 2 N)` computes `x` on
`0, …, N - 1`. -/
theorem HardTruthTable.not_exists_deMorganCircuit_of_le_real_logb {N : ℕ} {x : List Bool}
    (hN : 2 ≤ N) (hx : HardTruthTable N x) :
    ¬∃ c : Circuit DeMorgan.signature (Nat.clog 2 x.length) 1,
      (c.size : ℝ) ≤ (N : ℝ) / (2 * Real.logb 2 (N : ℝ)) ∧
      ∀ i : Fin x.length,
        c.eval DeMorgan.interpretation (BitString.indexBits i) 0 = x[i.val] := by
  rintro ⟨c, hsize, heval⟩
  exact hx.not_computedByCircuitOfSize_of_le_real_logb hN hsize
    ⟨c.mapOp DeMorgan.toBoolean, by simp, fun i => by
      simpa [Circuit.eval_mapOp (I := DeMorgan.interpretation)] using heval i⟩

/-- Admitted large-length instances (`256 ≤ N`) for `HardTruthTableSearch`, matching the
sufficiently-large-`N` regime of [Korten, Section 3.1, Theorem 1][Korten2021]. -/
abbrev HardTruthTableInstance : Type := {N : ℕ // 256 ≤ N}

/-- Unary `1 ^ N` encoding of admitted `HardTruthTableInstance` lengths. -/
def encHardTruthTable : HardTruthTableInstance ↪ List Bool where
  toFun N := encUnary N.val
  inj' _ _ h := Subtype.val_injective (encUnary.injective h)

@[fun_prop]
theorem computableInPolyTime_HardTruthTableInstance_val :
    ComputableInPolyTime (Subtype.val : HardTruthTableInstance → ℕ)
      encHardTruthTable encUnary :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- The **Hard Truth Table** total search problem on admitted lengths `256 ≤ N`
([Korten, Section 3.1, Definition 5 and Theorem 1][Korten2021]). -/
def HardTruthTableSearch : HardTruthTableInstance → List Bool → Prop :=
  fun N => HardTruthTable N.val

/-! ### Compact fixed-width De Morgan circuit coding -/

/-- Bit width of a wire index in a circuit on `n` inputs with `s` gates: `⌈log₂ (n + s)⌉`. -/
private def wireBits (n s : ℕ) : ℕ :=
  Nat.clog 2 (n + s)

/-- Bit width of one gate record: `3` bits for the De Morgan operation and `2 * wireBits n s`
bits for its up to two input wire indices. -/
private def gateWidth (n s : ℕ) : ℕ :=
  3 + 2 * wireBits n s

/-- Total bit length of the compact fixed-width encoding of a size-`s` De Morgan circuit on `n`
inputs (`s` gate records plus one output wire index). -/
private def compactCodeLen (n s : ℕ) : ℕ :=
  s * gateWidth n s + wireBits n s

private def decodeOp (p : Bool × (Bool × Bool)) : Op :=
  match p with
  | (false, false, false) => .const false
  | (true, false, false) => .const true
  | (false, true, false) => .not
  | (true, true, false) => .and
  | (false, false, true) => .or
  | _ => .const false

private def encodeOpBits : Op → List Bool
  | .const false => [false, false, false]
  | .const true => [true, false, false]
  | .not => [false, true, false]
  | .and => [true, true, false]
  | .or => [false, false, true]

private theorem decodeOp_encodeOpBits (op : Op) :
    decodeOp ((encodeOpBits op).getD 0 false,
      ((encodeOpBits op).getD 1 false, (encodeOpBits op).getD 2 false)) = op := by
  cases op with
  | const b => cases b <;> rfl
  | _ => rfl

@[local simp] private theorem length_encodeOpBits (op : Op) : (encodeOpBits op).length = 3 := by
  cases op with
  | const b => cases b <;> rfl
  | _ => rfl

private def gateInputs (op : Op) (a b : ℕ) : List ℕ :=
  if op == .not then [a]
  else if op == .and || op == .or then [a, b]
  else []

private theorem length_gateInputs (op : Op) (a b : ℕ) :
    (gateInputs op a b).length = signature.Arity op := by
  cases op <;> rfl

private theorem mem_gateInputs_lt {op : Op} {a b m : ℕ} (ha : a < m) (hb : b < m) :
    ∀ i ∈ gateInputs op a b, i < m := by
  cases op <;> simp [gateInputs, ha, hb]

private def decodeCompactGate (n s : ℕ) (u : List Bool) (j : ℕ) : Op × List ℕ :=
  let w := wireBits n s
  let row := listRow (gateWidth n s) j u
  let op := decodeOp (row.getD 0 false, (row.getD 1 false, row.getD 2 false))
  let rawA := binaryValue ((row.drop 3).take w)
  let rawB := binaryValue ((row.drop (3 + w)).take w)
  let a := if rawA < n + j then rawA else 0
  let b := if rawB < n + j then rawB else 0
  (op, gateInputs op a b)

private def compactGates (n s : ℕ) (u : List Bool) : List (Op × List ℕ) :=
  (List.range s).map (decodeCompactGate n s u)

private def compactOutput (n s : ℕ) (u : List Bool) : ℕ :=
  let w := wireBits n s
  let rawOut := binaryValue ((u.drop (s * gateWidth n s)).take w)
  if rawOut < n + s then rawOut else 0

/-- Decode a compact fixed-width circuit description `u` and evaluate its `N`-bit truth table. -/
private def compactTruthTable (N s : ℕ) (u : List Bool) : List Bool :=
  let n := Nat.clog 2 N
  let gates := compactGates n s u
  let out := compactOutput n s u
  (List.range N).map fun i => evalOutput (lowBits n i) gates out

private theorem length_compactTruthTable (N s : ℕ) (u : List Bool) :
    (compactTruthTable N s u).length = N := by
  simp [compactTruthTable]

/-! ### Exact equivalence between `ComputedByCircuitOfSize` and `compactTruthTable` -/

private theorem lowBits_eq_ofFn_indexBits {N : ℕ} (i : Fin N) :
    lowBits (Nat.clog 2 N) i.val = List.ofFn (BitString.indexBits i) := by
  simpa only [BitString.indexBits, Fin.val_castLE] using
    lowBits_eq_ofFn_equivFin_symm (Nat.clog 2 N) (Fin.castLE (Nat.le_pow_clog one_lt_two N) i)

/-- Every compact bit string `u` decodes to a genuine De Morgan circuit of size `s` on `n > 0`
inputs. -/
private theorem computedByCircuitOfSize_compactTruthTable {N s : ℕ} (hN : 2 ≤ N) (u : List Bool) :
    ComputedByCircuitOfSize (compactTruthTable N s u) s := by
  rw [computedByCircuitOfSize_iff_of_length (length_compactTruthTable N s u)]
  let n := Nat.clog 2 N
  have hn : 0 < n := Nat.clog_pos one_lt_two (by omega)
  have hsome : (Circuit.ofCode n 1 (compactGates n s u, [compactOutput n s u]) :
      Option (Circuit signature n 1)).isSome :=
    Circuit.isSome_ofCode_iff.2 ⟨Program.isCodeFrom_of_getElem fun j hj => by
      simp only [compactGates, List.getElem_map, List.getElem_range, decodeCompactGate]
      refine ⟨length_gateInputs .., mem_gateInputs_lt ?_ ?_⟩ <;> split <;> omega,
      rfl, by
        simp only [List.mem_singleton, forall_eq, compactGates, List.length_map,
          List.length_range, compactOutput]
        split <;> omega⟩
  let c : Circuit signature n 1 :=
    (Circuit.ofCode n 1 (compactGates n s u, [compactOutput n s u])).get hsome
  have hc_code := Circuit.code_of_ofCode_eq_some (Option.get_mem hsome)
  have hc_out : (c.outputs 0).toNat = compactOutput n s u := by
    simpa [Circuit.code] using congrArg (fun p => p.2.getD 0 0) hc_code
  refine ⟨c, ?_, fun i => ?_⟩
  · rw [← Circuit.length_code_fst c, hc_code]
    simp [compactGates]
  · simpa [c, compactTruthTable, n, ← lowBits_eq_ofFn_indexBits i, hc_code, hc_out] using
      c.eval_eq_evalOutput (BitString.indexBits i) 0

private def encodeCompactGate (w : ℕ) (g : Op × List ℕ) : List Bool :=
  encodeOpBits g.1 ++ binaryWord w (g.2.getD 0 0) ++ binaryWord w (g.2.getD 1 0)

private theorem length_encodeCompactGate {w : ℕ} {g : Op × List ℕ}
    (h0 : g.2.getD 0 0 < 2 ^ w) (h1 : g.2.getD 1 0 < 2 ^ w) :
    (encodeCompactGate w g).length = 3 + 2 * w := by
  simp only [encodeCompactGate, List.length_append, length_encodeOpBits,
    length_binaryWord h0, length_binaryWord h1]
  omega

private theorem gateInputs_eq_of_arity {g : Op × List ℕ} (har : g.2.length = signature.Arity g.1) :
    gateInputs g.1 (g.2.getD 0 0) (g.2.getD 1 0) = g.2 := by
  rcases g with ⟨op, ws⟩
  cases op <;> rcases ws with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp_all [gateInputs]

private theorem decodeCompactGate_encodeCompactGate {n s j : ℕ} {g : Op × List ℕ}
    (hn : 0 < n) (hj : j < s) (har : g.2.length = signature.Arity g.1)
    (hwires : ∀ i ∈ g.2, i < n + j) (u : List Bool)
    (hrow : listRow (gateWidth n s) j u = encodeCompactGate (wireBits n s) g) :
    decodeCompactGate n s u j = g := by
  let w := wireBits n s
  have hpow : n + s ≤ 2 ^ w := Nat.le_pow_clog one_lt_two (n + s)
  have hlt (k : ℕ) : g.2.getD k 0 < n + j := (List.getD_mem_or g.2 k 0).elim (hwires _) (by omega)
  have hget (k : ℕ) (hk : k < 3) :
      (encodeCompactGate w g).getD k false = (encodeOpBits g.1).getD k false := by
    simp [encodeCompactGate, List.append_assoc, List.getD_eq_getElem?_getD,
      List.getElem?_append_left, hk]
  dsimp only [decodeCompactGate]
  rw [hrow, hget 0 (by decide), hget 1 (by decide), hget 2 (by decide), decodeOp_encodeOpBits,
    show ((encodeCompactGate w g).drop 3).take w = binaryWord w (g.2.getD 0 0) by
      rw [encodeCompactGate, List.append_assoc, List.drop_left' (length_encodeOpBits g.1),
        List.take_left' (length_binaryWord ((hlt 0).trans_le (by omega)))],
    show ((encodeCompactGate w g).drop (3 + w)).take w = binaryWord w (g.2.getD 1 0) by
      rw [encodeCompactGate, List.drop_left' (by rw [List.length_append, length_encodeOpBits,
        length_binaryWord ((hlt 0).trans_le (by omega))]),
        List.take_of_length_le (length_binaryWord ((hlt 1).trans_le (by omega))).le],
    binaryValue_binaryWord, binaryValue_binaryWord]
  simp only [hlt 0, hlt 1, ↓reduceIte, gateInputs_eq_of_arity har]

/-- Every `N`-bit string (`2 ≤ N`) computed by a size-`s` De Morgan circuit is hit by
`compactTruthTable N s` on some bit string of length `compactCodeLen (Nat.clog 2 N) s`. -/
private theorem exists_compactTruthTable_eq {N s : ℕ} (hN : 2 ≤ N) {x : List Bool}
    (hx : x.length = N) (hcomp : ComputedByCircuitOfSize x s) :
    ∃ u : List Bool, u.length = compactCodeLen (Nat.clog 2 N) s ∧
      compactTruthTable N s u = x := by
  obtain ⟨c, hsize, heval⟩ := hcomp
  subst hx
  let n := Nat.clog 2 x.length
  have hn : 0 < n := Nat.clog_pos one_lt_two (by omega)
  let w := wireBits n s
  have hpow : n + s ≤ 2 ^ w := Nat.le_pow_clog one_lt_two (n + s)
  let padded : List (Op × List ℕ) := c.code.1 ++ List.replicate (s - c.size) (.const false, [])
  have hpadded_len : padded.length = s := by simp [padded, Circuit.length_code_fst c]; omega
  have hpadded_isCode : Program.IsCodeFrom signature n 0 padded :=
    (Program.isCodeFrom_append 0 _ _).2
      ⟨(Circuit.isSome_ofCode_iff.mp (by simp : (Circuit.ofCode n 1 c.code).isSome)).1,
        Program.isCodeFrom_of_getElem fun _ _ => by simp⟩
  have hgate_len (g : Op × List ℕ) (hg : g ∈ padded) :
      (encodeCompactGate w g).length = gateWidth n s := by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
    have hlt (k : ℕ) : padded[j].2.getD k 0 < 2 ^ w :=
      (List.getD_mem_or _ k 0).elim
        (fun h => ((hpadded_isCode.getElem j hj).2 _ h).trans_le (by omega)) (by omega)
    exact length_encodeCompactGate (hlt 0) (hlt 1)
  have hout_lt_c : (c.outputs 0).toNat < n + c.size := Wire.toNat_lt (c.outputs 0)
  have hout_pow : (c.outputs 0).toNat < 2 ^ w := lt_of_lt_of_le (by omega) hpow
  let u : List Bool := padded.flatMap (encodeCompactGate w) ++ binaryWord w (c.outputs 0).toNat
  have hflat_len : (padded.flatMap (encodeCompactGate w)).length = s * gateWidth n s := by
    rw [List.length_flatMap, List.map_congr_left hgate_len, List.map_const', List.sum_replicate,
      smul_eq_mul, hpadded_len]
  have hgates_eq : compactGates n s u = padded :=
    List.ext_getElem (by simp [compactGates, hpadded_len])
    fun j hj _ => by
      have hjs : j < s := by simpa [compactGates] using hj
      obtain ⟨har, hwires⟩ := hpadded_isCode.getElem j (hpadded_len.symm ▸ hjs)
      simpa only [compactGates, List.getElem_map, List.getElem_range] using
        decodeCompactGate_encodeCompactGate hn hjs har (by simpa using hwires) u
          (listRow_flatMap_append _ _ hgate_len _ j (hpadded_len.symm ▸ hjs))
  refine ⟨u, by simp [u, hflat_len, length_binaryWord hout_pow, compactCodeLen, w, n],
    List.ext_getElem (length_compactTruthTable x.length s u) fun i _ hi' => ?_⟩
  simp only [compactTruthTable, List.getElem_map, List.getElem_range]
  change evalOutput (lowBits n i) (compactGates n s u) (compactOutput n s u) = x[i]
  rw [hgates_eq, show compactOutput n s u = (c.outputs 0).toNat by
      dsimp only [compactOutput]
      rw [List.drop_left' hflat_len, List.take_of_length_le (length_binaryWord hout_pow).le,
        binaryValue_binaryWord, ite_eq_left (by omega)],
    show evalOutput (lowBits n i) padded (c.outputs 0).toNat =
      evalOutput (lowBits n i) c.code.1 (c.outputs 0).toNat by
      dsimp only [evalOutput, padded]
      rw [evalCode_append, getD_evalCode_of_lt _ _ _ _ (by
        rw [length_evalCode, length_lowBits, Circuit.length_code_fst]
        exact hout_lt_c)],
    lowBits_eq_ofFn_indexBits ⟨i, hi'⟩, ← c.eval_eq_evalOutput (BitString.indexBits ⟨i, hi'⟩) 0]
  exact heval ⟨i, hi'⟩

/-! ### Stretching inequality for `N ≥ 256` -/

private theorem add_one_le_two_pow_sub_three {k : ℕ} (hk : 8 ≤ k) : k + 1 ≤ 2 ^ (k - 3) := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih => simp [show k + 1 - 3 = (k - 3) + 1 by omega, pow_succ]; omega

private theorem two_mul_mul_pred_le_two_pow {k : ℕ} (hk : 8 ≤ k) : 2 * k * (k - 1) ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have := add_one_le_two_pow_sub_three hk
    have : 8 * 2 ^ (k - 3) = 2 ^ k := by
      rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_add, show 3 + (k - 3) = k by omega]
    have : 2 * (k + 1) * k = 2 * k * (k - 1) + 4 * k := by
      zify [show 1 ≤ k by omega]
      ring
    simp [pow_succ]; omega

/-- **Stretching bound** ([Korten, Section 3.1, Theorem 1][Korten2021]): for every `N ≥ 256`, the
compact De Morgan circuit encoding at threshold `s = N / (2 * Nat.log 2 N)` uses strictly fewer
than `N` bits. -/
private theorem compactCodeLen_lt_self {N : ℕ} (hN : 256 ≤ N) :
    compactCodeLen (Nat.clog 2 N) (hardTruthTableThreshold N) < N := by
  set k := Nat.log 2 N
  have hk : 8 ≤ k := (Nat.le_log_iff_pow_le one_lt_two (by omega)).mpr (by omega)
  have hlt_pow : N < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self one_lt_two N
  have hn_le : Nat.clog 2 N ≤ k + 1 := Nat.clog_le_of_le_pow hlt_pow.le
  have h2ks : 2 * k * hardTruthTableThreshold N ≤ N := Nat.mul_div_le N (2 * k)
  have hs_lt : hardTruthTableThreshold N < 2 ^ (k - 3) := by
    have : 16 * 2 ^ (k - 3) = 2 ^ (k + 1) := by
      rw [show (16 : ℕ) = 2 ^ 4 by decide, ← pow_add, show 4 + (k - 3) = k + 1 by omega]
    have := Nat.mul_le_mul_right (hardTruthTableThreshold N) (show 16 ≤ 2 * k by omega)
    omega
  have hw_le : wireBits (Nat.clog 2 N) (hardTruthTableThreshold N) ≤ k - 2 :=
    Nat.clog_le_of_le_pow <| by
      have := add_one_le_two_pow_sub_three hk
      simp [show k - 2 = (k - 3) + 1 by omega, pow_succ]; omega
  have hk_lt_s : k - 1 ≤ hardTruthTableThreshold N := (Nat.le_div_iff_mul_le (by omega)).mpr <| by
    rw [Nat.mul_comm]
    exact (two_mul_mul_pred_le_two_pow hk).trans (Nat.pow_log_le_self 2 (by omega))
  have hmul := Nat.mul_le_mul_left (hardTruthTableThreshold N)
    (show 3 + 2 * wireBits (Nat.clog 2 N) (hardTruthTableThreshold N) ≤ 2 * k - 1 by omega)
  have h2ks' : hardTruthTableThreshold N * (2 * k - 1) + hardTruthTableThreshold N =
      2 * k * hardTruthTableThreshold N := by
    zify [show 1 ≤ 2 * k by omega]
    ring
  dsimp only [compactCodeLen, gateWidth]
  omega

/-! ### Polynomial-time certification -/

@[local fun_prop]
private theorem computableInPolyTime_hardTruthTableThreshold :
    ComputableInPolyTime hardTruthTableThreshold encUnary encUnary := by
  polytime [hardTruthTableThreshold]

@[local fun_prop]
private theorem computableInPolyTime_wireBits :
    ComputableInPolyTime (fun p : ℕ × ℕ => wireBits p.1 p.2)
      (encProd encUnary encUnary) encUnary := by
  polytime [wireBits]

@[local fun_prop]
private theorem computableInPolyTime_gateWidth :
    ComputableInPolyTime (fun p : ℕ × ℕ => gateWidth p.1 p.2)
      (encProd encUnary encUnary) encUnary := by
  polytime [gateWidth, wireBits]

@[local fun_prop]
private theorem computableInPolyTime_compactCodeLen :
    ComputableInPolyTime (fun p : ℕ × ℕ => compactCodeLen p.1 p.2)
      (encProd encUnary encUnary) encUnary := by
  polytime [compactCodeLen, gateWidth, wireBits]

@[local fun_prop]
private theorem computableInPolyTime_decodeOp :
    ComputableInPolyTime decodeOp (encProd encBool (encProd encBool encBool)) encOp :=
  of_finite decodeOp

@[local fun_prop]
private theorem computableInPolyTime_gateInputs :
    ComputableInPolyTime (fun p : Op × (ℕ × ℕ) => gateInputs p.1 p.2.1 p.2.2)
      (encProd encOp (encProd encNat encNat)) (encList encNat) := by
  have := of_finite (encIn := encOp) (encOut := encBool) fun x : Op => x == .not
  have := of_finite (encIn := encOp) (encOut := encBool) fun x : Op => (x == .and) || (x == .or)
  polytime [gateInputs]

/-- Parameterized compact-circuit input `(numVars, size, word)` for gate decoding and
truth-table evaluation. -/
private structure CompactCircuitIn where
  /-- Input count or truth-table length parameter (in unary). -/
  numVars : ℕ
  /-- Compact circuit size parameter (in unary). -/
  size : ℕ
  /-- Packed bitstring representation of the circuit. -/
  word : List Bool

private enc_structure encCompactCircuitIn : CompactCircuitIn where
  numVars : encUnary,
  size : encUnary,
  word : encBits

@[local fun_prop]
private theorem computableInPolyTime_decodeCompactGate :
    ComputableInPolyTime
      (fun p : CompactCircuitIn × ℕ => decodeCompactGate p.1.numVars p.1.size p.1.word p.2)
      (encProd encCompactCircuitIn encUnary) encGate := by
  have := bitsRowWithInput (input := encProd encCompactCircuitIn encUnary)
    (width := fun p : CompactCircuitIn × ℕ => gateWidth p.1.numVars p.1.size)
    (row := fun p => p.2) (word := fun p => p.1.word)
    (by polytime) (by polytime) (by polytime)
  polytime [decodeCompactGate]

private theorem computableInPolyTime_compactGates :
    ComputableInPolyTime (fun p : CompactCircuitIn => compactGates p.numVars p.size p.word)
      encCompactCircuitIn (encList encGate) := by
  polytime [compactGates]

private theorem computableInPolyTime_compactOutput :
    ComputableInPolyTime (fun p : CompactCircuitIn => compactOutput p.numVars p.size p.word)
      encCompactCircuitIn encNat := by
  polytime [compactOutput]

private theorem computableInPolyTime_compactTruthTable_raw :
    ComputableInPolyTime
      (fun p : CompactCircuitIn => compactTruthTable p.numVars p.size p.word)
      encCompactCircuitIn encBits := by
  have := unary_clog_const 2
  have hlow := bitsLow (input := encProd encCompactCircuitIn encUnary)
    (width := fun q : CompactCircuitIn × ℕ => Nat.clog 2 q.1.numVars)
    (value := fun q => q.2) (by polytime) (by polytime)
  have hg : ComputableInPolyTime (fun q : CompactCircuitIn × ℕ =>
      CompactCircuitIn.mk (Nat.clog 2 q.1.numVars) q.1.size q.1.word)
      (encProd encCompactCircuitIn encUnary) encCompactCircuitIn := by polytime
  have := computableInPolyTime_evalOutput hlow
    (computableInPolyTime_compactGates.comp hg) (computableInPolyTime_compactOutput.comp hg)
  polytime [compactTruthTable]

private theorem computableInPolyTime_compactTruthTable :
    ComputableInPolyTime
      (fun p : HardTruthTableInstance × List Bool =>
        compactTruthTable p.1.val (hardTruthTableThreshold p.1.val) p.2)
      (encProd encHardTruthTable encBits) encBits :=
  have := computableInPolyTime_HardTruthTableInstance_val
  computableInPolyTime_compactTruthTable_raw.comp
    (g := fun p : HardTruthTableInstance × List Bool =>
      CompactCircuitIn.mk p.1.val (hardTruthTableThreshold p.1.val) p.2) (by polytime)

/-! ### Main results: totality, `TFΣ₂^P`, and Korten Section 3.1 Theorem 1 (`APEPP`) -/

private def httInputLen (N : HardTruthTableInstance) : ℕ :=
  compactCodeLen (Nat.clog 2 N.val) (hardTruthTableThreshold N.val)

private def httFamily (p : HardTruthTableInstance × List Bool) : List Bool :=
  compactTruthTable p.1.val (hardTruthTableThreshold p.1.val) p.2

private theorem computableInPolyTime_httInputLen :
    ComputableInPolyTime httInputLen encHardTruthTable encUnary := by
  have := unary_clog_const 2
  have := computableInPolyTime_HardTruthTableInstance_val
  polytime [httInputLen]

/-- On admitted lengths (`256 ≤ N`), `HardTruthTableSearch` coincides identically with `avoidRel`
of the compact polynomial-time stretching truth-table generator. -/
private theorem HardTruthTableSearch_eq_avoidRel :
    HardTruthTableSearch = avoidRel httInputLen Subtype.val httFamily := by
  funext N x
  refine propext ⟨fun ⟨hlen, hnot⟩ => ⟨hlen, fun u _ heq => hnot (heq ▸
      computedByCircuitOfSize_compactTruthTable (by omega : 2 ≤ N.val) u)⟩,
    fun ⟨hlen, havoid⟩ => ⟨hlen, fun hcomp => ?_⟩⟩
  obtain ⟨u, hu, heq⟩ := exists_compactTruthTable_eq (by omega : 2 ≤ N.val) hlen hcomp
  exact havoid u hu heq

/-- Every admitted length `256 ≤ N` admits a hard truth table. -/
theorem isTotalSearch_HardTruthTableSearch : IsTotalSearch HardTruthTableSearch := by
  rw [HardTruthTableSearch_eq_avoidRel]
  exact isTotalSearch_avoidRel fun N => compactCodeLen_lt_self N.property

/-- `HardTruthTableSearch` belongs to `TFΣ₂^P`. -/
theorem HardTruthTableSearch_mem_TFSigma2P :
    HardTruthTableSearch ∈ TFSigma2P encHardTruthTable := by
  rw [HardTruthTableSearch_eq_avoidRel]
  exact avoidRel_mem_TFSigma2P computableInPolyTime_httInputLen
    computableInPolyTime_HardTruthTableInstance_val
    computableInPolyTime_compactTruthTable
    fun N => compactCodeLen_lt_self N.property

/-- **Theorem 1 of [Korten, Section 3.1][Korten2021]**: `Hard Truth Table` reduces in polynomial
time to `RangeAvoidance` (preserving hard truth-table witnesses identically). -/
theorem HardTruthTableSearch_searchReducible_RangeAvoidance :
    SearchReducible encHardTruthTable encRangeAvoidance HardTruthTableSearch RangeAvoidance := by
  rw [HardTruthTableSearch_eq_avoidRel]
  exact avoidRel_searchReducible_RangeAvoidance computableInPolyTime_httInputLen
    computableInPolyTime_HardTruthTableInstance_val
    computableInPolyTime_compactTruthTable
    (fun N => compactCodeLen_lt_self N.property)
    fun N _ _ => length_compactTruthTable N.val _ _

/-- **Theorem 1 of [Korten, Section 3.1][Korten2021]**: `Hard Truth Table` belongs to `APEPP`. -/
theorem HardTruthTableSearch_mem_APEPP :
    HardTruthTableSearch ∈ APEPP encHardTruthTable :=
  ⟨HardTruthTableSearch_mem_TFSigma2P, HardTruthTableSearch_searchReducible_RangeAvoidance⟩

end Cslib.Complexity
