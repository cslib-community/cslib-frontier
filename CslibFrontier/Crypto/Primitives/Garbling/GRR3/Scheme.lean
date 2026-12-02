/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.Garbling.GRR3
public import CslibFrontier.Crypto.Primitives.Garbling.PointPermute.Efficient
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Foundations.Data.BitString.List.Operations
import CslibFrontier.Foundations.Data.BitString.Neg
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.PolyTime

/-!
# GRR3 garbled row reduction as a garbling scheme

This module packages the typed GRR3 construction of
`CslibFrontier.Crypto.Primitives.Garbling.GRR3` as a word-level garbling scheme
`GRR3.scheme family : Scheme ValidCircuit`, reusing the word primitives of
`CslibFrontier.Crypto.Primitives.Garbling.PointPermute` and proving validity (`scheme_isValid`),
typing (`scheme_wellTyped`), strict `25%` gate-table size reduction over `PointPermute`
(`length_fnWord_lt`, `length_fnWord_lt_valid`), and polynomial-time efficiency
(`scheme_isEfficient`).

Each gate in `GRR3.fnWord` stores only `3` ciphertexts (`i = 1, 2, 3`); the omitted `00` row is
implicitly the all-zero ciphertext, recovered during evaluation (`GRR3.evalGate`) directly from the
PRF masks when both incoming label colour bits are `false`.

## Main definitions

* `Cslib.Crypto.Garbling.GRR3.fnWord`, `Cslib.Crypto.Garbling.GRR3.encInfoWord`,
  `Cslib.Crypto.Garbling.GRR3.decInfoWord`, `Cslib.Crypto.Garbling.GRR3.evalWord`: word-level
  GRR3 algorithms.
* `Cslib.Crypto.Garbling.GRR3.scheme`: word-level garbling scheme `Scheme ValidCircuit`.
* `Cslib.Crypto.Garbling.GRR3.encodeFn3`, `Cslib.Crypto.Garbling.GRR3.encodeGarbled3`,
  `Cslib.Crypto.Garbling.GRR3.viewWord3`: bridges from typed `Garbled3` and `View3` to words.

## Main results

* `Cslib.Crypto.Garbling.GRR3.length_fnWord`, `Cslib.Crypto.Garbling.GRR3.length_fnWord_lt`,
  `Cslib.Crypto.Garbling.GRR3.length_fnWord_lt_valid`: exact `3 * (k + 2)` per-gate ciphertext
  size and strict size reduction relative to `PointPermute.fnWord`.
* `Cslib.Crypto.Garbling.GRR3.gb_eq_encodeGarbled3`,
  `Cslib.Crypto.Garbling.GRR3.evalWord_encodeFn3`: equivalence with typed `garble3With` and fixed
  points.
* `Cslib.Crypto.Garbling.GRR3.scheme_isValid`, `Cslib.Crypto.Garbling.GRR3.scheme_wellTyped`,
  `Cslib.Crypto.Garbling.GRR3.scheme_isEfficient`: validity, typing, and strict PPT efficiency.
-/

public section

namespace Cslib.Crypto.Garbling.GRR3

open Cslib.Circuits Turing.MultiTapeTM ConventionalCircuit PointPermute

/-! ### Helper word operations -/

/-- Number of random coins required by `GRR3.scheme` at security parameter `k` for `(n, m, q)`:
`n` input permutation bits, `m` output decoding bits, and two `(k + 1)`-bit base keys per wire. -/
@[expose] def coinLen (k n m q : ℕ) : ℕ := n + m + (n + q) * 2 * (k + 1)

/-- Canonical `NonZeroRow` for binary gate `g` and `i' : Fin 3`, encoding row index `i' + 1`. -/
@[expose] def nonZeroRowOf {n m s : ℕ} (τ : Circuit.Topology n m s) (g : Fin s)
    (hg : τ.arity g = 2) (i' : Fin 3) : NonZeroRow τ where
  gate := g
  colours := fun a => (i'.val + 1).testBit (τ.arity g - 1 - a)
  nonZero := by
    intro h
    have hc := congrFun h
    fin_cases i'
    · have h1 := hc ⟨1, by omega⟩; simp only [hg] at h1; revert h1; decide
    · have h0 := hc ⟨0, by omega⟩; simp only [hg] at h0; revert h0; decide
    · have h0 := hc ⟨0, by omega⟩; simp only [hg] at h0; revert h0; decide

private lemma colours_nonZeroRowOf {n m s : ℕ} (τ : Circuit.Topology n m s) (g : Fin s)
    (hg : τ.arity g = 2) (i' : Fin 3) (a : Fin (τ.arity g)) :
    (nonZeroRowOf τ g hg i').colours a = (i'.val + 1).testBit (τ.arity g - 1 - a) :=
  rfl

/-- Initial input wire states `[perm, key0, key1]` for `n` inputs with `m` decoding bits at
indices `n .. n + m - 1`. -/
@[expose] def initWireStates (k n m : ℕ) (coins : List Bool) : List (List Bool) :=
  (List.range n).map fun i =>
    [permOf coins i] ++ keyOf k (n + m) coins i false ++ keyOf k (n + m) coins i true

private lemma length_initWireStates (k n m : ℕ) (coins : List Bool) :
    (initWireStates k n m coins).length = n := by
  simp [initWireStates]

variable (family : List Bool → List Bool → List Bool)

private lemma length_ite_eq {α : Type*} {P : Prop} [Decidable P] {a b : List α} {n : ℕ}
    (ha : a.length = n) (hb : b.length = n) : (if P then a else b).length = n := by
  split_ifs <;> assumption

/-- Single non-zero ciphertext row `j + 1` (`j ∈ {0, 1, 2}`) produced inside `gateStep`. -/
@[expose] def gateRow (k : ℕ) (pA pB pOut : Bool) (kA0 kA1 kB0 kB1 kOut0 kOut1 t : List Bool)
    (g j : ℕ) : List Bool :=
  let i := j + 1
  let bit := t.getD ((if i.testBit 1 ^^ pA then 2 else 0) +
    (if i.testBit 0 ^^ pB then 1 else 0)) false
  let outCol := bit ^^ pOut
  let outKey := if outCol then kOut1 else kOut0
  let kA := if i.testBit 1 then kA1 else kA0
  let kB := if i.testBit 0 then kB1 else kB0
  List.zipWith xor (outKey ++ [outCol])
    (List.zipWith xor (labelWord family k kA (tweak k g i 0))
      (labelWord family k kB (tweak k g i 1)))

private lemma length_gateRow (k : ℕ) (pA pB pOut : Bool)
    (kA0 kA1 kB0 kB1 kOut0 kOut1 t : List Bool) (g j : ℕ)
    (h0 : kOut0.length = k + 1) (h1 : kOut1.length = k + 1) :
    (gateRow family k pA pB pOut kA0 kA1 kB0 kB1 kOut0 kOut1 t g j).length = k + 2 := by
  simp only [gateRow, List.length_zipWith, length_labelWord, min_self, List.length_append,
    List.length_cons, List.length_nil]
  have hout : (if (t.getD ((if (j + 1).testBit 1 ^^ pA then 2 else 0) +
        (if (j + 1).testBit 0 ^^ pB then 1 else 0)) false ^^ pOut) = true
      then kOut1 else kOut0).length = k + 1 :=
    length_ite_eq h1 h0
  omega

/-- A single gate step of the GRR3 word garbler, computing the gate wire's state `[perm, k0, k1]`
and its `2 * w + 3 * (k + 2)`-bit gate block `(A_g, B_g, row_1, row_2, row_3)`. Argument wires are
capped at `states.length + 1` so the unary list lookup remains polynomial-time. -/
@[expose] def gateStep (k n m q : ℕ) (coins : List Bool) (a b : ℕ) (t : List Bool)
    (acc : List (List Bool) × List Bool) (g : ℕ) : List (List Bool) × List Bool :=
  let states := acc.1
  let body := acc.2
  let cap := states.length + 1
  let stA := states.getD (min cap a - 1) []
  let stB := states.getD (min cap b - 1) []
  let pA := stA.getD 0 false
  let kA0 := (stA.drop 1).take (k + 1)
  let kA1 := (stA.drop (k + 2)).take (k + 1)
  let pB := stB.getD 0 false
  let kB0 := (stB.drop 1).take (k + 1)
  let kB1 := (stB.drop (k + 2)).take (k + 1)
  let mask00 := List.zipWith xor (labelWord family k kA0 (tweak k g 0 0))
    (labelWord family k kB0 (tweak k g 0 1))
  let c00 := mask00.getD (k + 1) false
  let k00 := mask00.take (k + 1)
  let b00 := t.getD ((if pA then 2 else 0) + (if pB then 1 else 0)) false
  let pOut := c00 ^^ b00
  let kBase := keyOf k (n + m) coins (n + g) true
  let kOut0 := if !c00 then k00 else kBase
  let kOut1 := if c00 then k00 else kBase
  let stOut := [pOut] ++ kOut0 ++ kOut1
  let rows := ((List.range 3).map
    (gateRow family k pA pB pOut kA0 kA1 kB0 kB1 kOut0 kOut1 t g)).flatten
  let block := BitString.lowBits (wireWidth n q) a ++ BitString.lowBits (wireWidth n q) b ++ rows
  (states ++ [stOut], body ++ block)

private lemma length_gateStep_stOut (k n m q : ℕ) (coins : List Bool) (a b : ℕ) (t : List Bool)
    (acc : List (List Bool) × List Bool) (g : ℕ) :
    ((gateStep family k n m q coins a b t acc g).1.getD acc.1.length []).length = 2 * k + 3 := by
  have hk00 : ((List.zipWith xor (labelWord family k ((acc.1.getD (min (acc.1.length + 1) a - 1)
      []).drop 1 |>.take (k + 1)) (tweak k g 0 0))
      (labelWord family k ((acc.1.getD (min (acc.1.length + 1) b - 1) []).drop 1 |>.take (k + 1))
        (tweak k g 0 1))).take (k + 1)).length = k + 1 := by
    rw [List.length_take, List.length_zipWith, length_labelWord, length_labelWord]
    omega
  have hkBase : (keyOf k (n + m) coins (n + g) true).length = k + 1 := by simp [keyOf]
  dsimp only [gateStep]
  rw [List.getD_eq_getElem?_getD, List.getElem?_concat_length, Option.getD_some]
  simp only [List.length_append, List.length_cons, List.length_nil]
  split_ifs <;> simp only [hk00, hkBase] <;> omega

private lemma length_gateStep_body_diff (k n m q : ℕ) (coins : List Bool) (a b : ℕ) (t : List Bool)
    (acc : List (List Bool) × List Bool) (g : ℕ) :
    (gateStep family k n m q coins a b t acc g).2.length =
      acc.2.length + (2 * wireWidth n q + 3 * (k + 2)) := by
  have hk00 : ((List.zipWith xor (labelWord family k ((acc.1.getD (min (acc.1.length + 1) a - 1)
      []).drop 1 |>.take (k + 1)) (tweak k g 0 0))
      (labelWord family k ((acc.1.getD (min (acc.1.length + 1) b - 1) []).drop 1 |>.take (k + 1))
        (tweak k g 0 1))).take (k + 1)).length = k + 1 := by
    rw [List.length_take, List.length_zipWith, length_labelWord, length_labelWord]
    omega
  have hkBase : (keyOf k (n + m) coins (n + g) true).length = k + 1 := by simp [keyOf]
  have hlen0 : (if !(List.zipWith xor (labelWord family k ((acc.1.getD
      (min (acc.1.length + 1) a - 1) []).drop 1 |>.take (k + 1)) (tweak k g 0 0))
      (labelWord family k ((acc.1.getD (min (acc.1.length + 1) b - 1) []).drop 1 |>.take (k + 1))
        (tweak k g 0 1))).getD (k + 1) false then
      (List.zipWith xor (labelWord family k ((acc.1.getD (min (acc.1.length + 1) a - 1)
          []).drop 1 |>.take (k + 1)) (tweak k g 0 0))
        (labelWord family k ((acc.1.getD (min (acc.1.length + 1) b - 1)
          []).drop 1 |>.take (k + 1)) (tweak k g 0 1))).take (k + 1)
    else keyOf k (n + m) coins (n + g) true).length = k + 1 := by
    split_ifs <;> assumption
  have hlen1 : (if (List.zipWith xor (labelWord family k ((acc.1.getD
      (min (acc.1.length + 1) a - 1) []).drop 1 |>.take (k + 1)) (tweak k g 0 0))
      (labelWord family k ((acc.1.getD (min (acc.1.length + 1) b - 1) []).drop 1 |>.take (k + 1))
        (tweak k g 0 1))).getD (k + 1) false then
      (List.zipWith xor (labelWord family k ((acc.1.getD (min (acc.1.length + 1) a - 1)
          []).drop 1 |>.take (k + 1)) (tweak k g 0 0))
        (labelWord family k ((acc.1.getD (min (acc.1.length + 1) b - 1)
          []).drop 1 |>.take (k + 1)) (tweak k g 0 1))).take (k + 1)
    else keyOf k (n + m) coins (n + g) true).length = k + 1 := by
    split_ifs <;> assumption
  dsimp only [gateStep]
  rw [List.length_append, List.length_append, List.length_append, BitString.length_lowBits,
    BitString.length_lowBits, List.length_flatten, List.map_map]
  have hrow : ∀ j ∈ List.range 3, (List.length ∘ gateRow family k
      ((acc.1.getD (min (acc.1.length + 1) a - 1) []).getD 0 false)
      ((acc.1.getD (min (acc.1.length + 1) b - 1) []).getD 0 false)
      ((List.zipWith xor (labelWord family k ((acc.1.getD (min (acc.1.length + 1) a - 1)
          []).drop 1 |>.take (k + 1)) (tweak k g 0 0))
        (labelWord family k ((acc.1.getD (min (acc.1.length + 1) b - 1)
          []).drop 1 |>.take (k + 1)) (tweak k g 0 1))).getD (k + 1) false ^^
        t.getD ((if (acc.1.getD (min (acc.1.length + 1) a - 1) []).getD 0 false then 2 else 0) +
          (if (acc.1.getD (min (acc.1.length + 1) b - 1) []).getD 0 false then 1 else 0)) false)
      ((acc.1.getD (min (acc.1.length + 1) a - 1) []).drop 1 |>.take (k + 1))
      ((acc.1.getD (min (acc.1.length + 1) a - 1) []).drop (k + 2) |>.take (k + 1))
      ((acc.1.getD (min (acc.1.length + 1) b - 1) []).drop 1 |>.take (k + 1))
      ((acc.1.getD (min (acc.1.length + 1) b - 1) []).drop (k + 2) |>.take (k + 1))
      _ _ t g) j = k + 2 :=
    fun j _ => length_gateRow family _ _ _ _ _ _ _ _ _ _ _ _ _ hlen0 hlen1
  rw [List.map_congr_left hrow, List.map_const', List.length_range, List.sum_replicate, smul_eq_mul]
  omega

/-- The GRR3 garbled function word `F` for circuit `f` at security parameter `k` and coins
`coins`: header `(k, n, m, q)` followed by the `q` 3-row gate blocks and `m` output-colour flip
bits. -/
@[expose] def fnWord (k : ℕ) (f : ConventionalCircuit) (coins : List Bool) : List Bool :=
  let (states, body) := (List.range f.q).foldl
    (fun acc g =>
      if h : g < f.q then
        let gf : Fin f.q := ⟨g, h⟩
        gateStep family k f.n f.m f.q coins (f.A gf) (f.B gf)
          [f.G gf false false, f.G gf false true, f.G gf true false, f.G gf true true] acc g
      else acc)
    (initWireStates k f.n f.m coins, [])
  let outFlips := (List.range f.m).map fun o =>
    (states.getD (f.n + f.q - f.m + o) []).getD 0 false ^^ permOf coins (f.n + o)
  encFn ((k, f.n, f.m, f.q), body ++ outFlips)

/-- The encoding information `e` of `GRR3.scheme`: the two `(k + 2)`-bit labels for each input
wire `0 .. n - 1`. -/
@[expose] def encInfoWord (k : ℕ) (f : ConventionalCircuit) (coins : List Bool) : List Bool :=
  (List.ofFn fun j : Fin (2 * f.n) =>
    labelOf k (f.n + f.m) coins (j / 2) (j.val.testBit 0 ^^ permOf coins (j / 2))).flatten

/-- The decoding information `d` of `GRR3.scheme`: `m` fresh random coin bits independent of the
circuit's gates. -/
@[expose] def decInfoWord (f : ConventionalCircuit) (coins : List Bool) : List Bool :=
  List.ofFn fun o : Fin f.m => permOf coins (f.n + o)

/-- One gate of GRR3 evaluation `Ev`: reads the two argument labels and computes the gate output
label. On row index `i = 0`, the ciphertext is implicitly `0`, so only the two PRF masks are
needed; on `i ∈ {1, 2, 3}`, row `i - 1` is read from the gate's 3-ciphertext block. -/
@[expose] def evalGate (k w : ℕ) (body : List Bool) (labels : List (List Bool)) (g : ℕ) :
    List (List Bool) :=
  let gate := BitString.listRow (2 * w + 3 * (k + 2)) g body
  let la := labels.getD (BitString.boundedBinaryValue labels.length (gate.take w).reverse - 1) []
  let lb := labels.getD
    (BitString.boundedBinaryValue labels.length ((gate.drop w).take w).reverse - 1) []
  let i := (if la.getD (k + 1) false then 2 else 0) + (if lb.getD (k + 1) false then 1 else 0)
  let mask := List.zipWith xor (labelWord family k (la.take (k + 1)) (tweak k g i 0))
    (labelWord family k (lb.take (k + 1)) (tweak k g i 1))
  let cipher :=
    if i = 0 then List.replicate (k + 2) false
    else BitString.listRow (k + 2) (i - 1) (gate.drop (2 * w))
  labels ++ [List.zipWith xor cipher mask]

/-- `Ev(F, X)` for GRR3: evaluates the `q` gates in order starting from the `n` input labels of `X`,
and outputs the `m` masked colour bits `wire_colour ⊕ outFlip` of the last `m` wires. -/
@[expose] def evalWord (F X : List Bool) : List Bool :=
  let ((k, n, m, q), body) := fnDecoder.decode F
  let labels := (List.range q).foldl (evalGate family k (wireWidth n q) body)
    (BitString.listRows n (k + 2) X)
  let outFlips := body.drop (q * (2 * wireWidth n q + 3 * (k + 2)))
  (List.range m).map fun o =>
    (labels.getD (n + q - m + o) []).getD (k + 1) false ^^ outFlips.getD o false

/-- **Garbled Row Reduction (`GRR3`)** as a garbling scheme over valid conventional circuits, with
masks keyed by `family`. -/
@[expose] def scheme : Scheme ValidCircuit where
  inLen f := f.1.n
  outLen f := f.1.m
  size f := f.1.q
  ev f x := f.1.evalCirc x
  coinLen := GRR3.coinLen
  gb k f coins := ⟨fnWord family k f.1 coins, encInfoWord k f.1 coins, decInfoWord f.1 coins⟩
  encode := projectiveEncode
  evalGarbled := evalWord family
  decode := decodeWord

/-- Its length readers are `(n, m, q)` and its semantics is `ConventionalCircuit.evalCirc`. -/
theorem scheme_isCircuitScheme : (scheme family).IsCircuitScheme :=
  ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun _ _ => rfl⟩

/-! ### Exact lengths and 25% gate-table size reduction -/

private lemma foldl_gateStep_length (k n q : ℕ) (coins : List Bool)
    (f : ConventionalCircuit) (hn : f.n = n) (hq : f.q = q) (c : ℕ)
    (hc : c ≤ f.q) :
    let res := (List.range c).foldl
      (fun acc g =>
        if h : g < f.q then
          let gf : Fin f.q := ⟨g, h⟩
          gateStep family k f.n f.m f.q coins (f.A gf) (f.B gf)
            [f.G gf false false, f.G gf false true, f.G gf true false, f.G gf true true] acc g
        else acc)
      (initWireStates k f.n f.m coins, [])
    res.1.length = n + c ∧ res.2.length = c * (2 * wireWidth n q + 3 * (k + 2)) := by
  subst hn hq
  induction c with
  | zero => simp [length_initWireStates]
  | succ c ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    have hc' : c < f.q := by omega
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, dite_eq_left hc']
    refine ⟨?_, ?_⟩
    · have hstep_len : ∀ a b t acc g,
          (gateStep family k f.n f.m f.q coins a b t acc g).1.length = acc.1.length + 1 :=
        fun a b t acc g => by simp [gateStep]
      rw [hstep_len, h1]
      omega
    · rw [length_gateStep_body_diff, h2]
      ring

/-- The GRR3 garbled function word has length fixed by `k` and the shape `(n, m, q)`, storing only
`3` ciphertexts of `(k + 2)` bits per gate plus `m` output-flip bits. -/
theorem length_fnWord (k : ℕ) (f : ConventionalCircuit) (coins : List Bool) :
    (fnWord family k f coins).length =
      2 * (encHeader (k, f.n, f.m, f.q)).length + 1 +
        (f.q * (2 * wireWidth f.n f.q + 3 * (k + 2)) + f.m) := by
  obtain ⟨h1, h2⟩ := foldl_gateStep_length family k f.n f.q coins f rfl rfl f.q le_rfl
  dsimp only [fnWord]
  rw [length_encPair]
  congr 1
  rw [encBits_apply, List.length_append, h2, List.length_map, List.length_range]

/-- Whenever `f.m < f.q * (k + 2)`, `GRR3.fnWord` is strictly shorter than `PointPermute.fnWord`
for the same circuit `f` and parameter `k` (saving `q * (k + 2) - m` bits). -/
theorem length_fnWord_lt (k : ℕ) (f : ConventionalCircuit) (coins coins' : List Bool)
    (hm : f.m < f.q * (k + 2)) :
    (fnWord family k f coins).length < (PointPermute.fnWord family k f coins').length := by
  rw [length_fnWord, PointPermute.length_fnWord]
  have hmul : f.q * (2 * wireWidth f.n f.q + 3 * (k + 2)) + f.q * (k + 2) =
      f.q * (2 * wireWidth f.n f.q + 4 * (k + 2)) := by
    ring
  omega

/-- For every valid circuit `f` (`0 < f.m ≤ f.q`) and every security parameter `k`, `GRR3.fnWord`
is unconditionally strictly shorter than `PointPermute.fnWord`. -/
theorem length_fnWord_lt_valid (k : ℕ) (f : ValidCircuit) (coins coins' : List Bool) :
    (fnWord family k f.1 coins).length < (PointPermute.fnWord family k f.1 coins').length := by
  have hm_pos : 0 < f.1.m := f.2.one_le_m
  have hm_le : f.1.m ≤ f.1.q := f.2.m_le_q
  have hlt : f.1.m < f.1.q * (k + 2) := by
    calc f.1.m ≤ f.1.q := hm_le
      _ < f.1.q * 2 := by nlinarith
      _ ≤ f.1.q * (k + 2) := Nat.mul_le_mul_left _ (by omega)
  exact length_fnWord_lt family k f.1 coins coins' hlt

/-- The GRR3 encoding information has `2 * n` labels of width `k + 2`. -/
theorem length_encInfoWord (k : ℕ) (f : ConventionalCircuit) (coins : List Bool) :
    (encInfoWord k f coins).length = 2 * f.n * (k + 2) := by
  simp only [encInfoWord, List.length_flatten, List.map_ofFn, Function.comp_def,
    length_labelOf, List.sum_ofFn, Finset.sum_const, Finset.card_fin, smul_eq_mul]

/-- The GRR3 decoding information has length `m`. -/
theorem length_decInfoWord (f : ConventionalCircuit) (coins : List Bool) :
    (decInfoWord f coins).length = f.m := by
  simp [decInfoWord]

/-! ### Bridges between typed `Garbled3` / `View3` and words -/

/-- The word body of a typed 3-row table and `outFlip` bits on a valid circuit `f`. -/
@[expose] noncomputable def encodeBody3 (k : ℕ) (f : ValidCircuit)
    (table : NonZeroRow (toCircuit f).topology → BitString (k + 1) × Bool)
    (outFlip : Fin f.1.m → Bool) : List Bool :=
  (List.ofFn fun g : Fin (toCircuit f).size =>
    BitString.lowBits (wireWidth f.1.n (toCircuit f).size) (f.1.A (g.cast (size_toCircuit f))) ++
      BitString.lowBits (wireWidth f.1.n (toCircuit f).size)
        (f.1.B (g.cast (size_toCircuit f))) ++
      (List.ofFn fun i' : Fin 3 =>
        labelBits (table (nonZeroRowOf (toCircuit f).topology g
          (arity_topology_toCircuit f g) i'))).flatten).flatten ++
    List.ofFn outFlip

/-- The word garbled function `F` of a typed 3-row table and `outFlip` bits on `f`. -/
@[expose] noncomputable def encodeFn3 (k : ℕ) (f : ValidCircuit)
    (table : NonZeroRow (toCircuit f).topology → BitString (k + 1) × Bool)
    (outFlip : Fin f.1.m → Bool) : List Bool :=
  encFn ((k, f.1.n, f.1.m, f.1.q), encodeBody3 k f table outFlip)

/-- The word garbled triple `(F, e, d)` of a typed `Garbled3`. -/
@[expose] noncomputable def encodeGarbled3 (k : ℕ) (f : ValidCircuit)
    (gb3 : Garbled3 (toCircuit f).topology (BitString (k + 1))) : Scheme.Garbled where
  fn := encodeFn3 k f gb3.table gb3.outFlip
  encInfo := (List.ofFn fun j : Fin (2 * f.1.n) =>
    labelBits (gb3.encoding ⟨j / 2, by omega⟩ (j.val.testBit 0))).flatten
  decInfo := List.ofFn gb3.decoding

/-- The word privacy view `(F, X, d)` of a typed `View3`. -/
@[expose] noncomputable def viewWord3 (k : ℕ) (f : ValidCircuit)
    (V : View3 (toCircuit f).topology (BitString (k + 1))) : PrvView where
  fn := encodeFn3 k f V.table V.outFlip
  input := (List.ofFn fun i => labelBits (V.input i)).flatten
  decInfo := List.ofFn V.decoding

/-- Input permutation bits `Fin n → Bool` read from the front of `coins`. -/
@[expose] def permInOf (n : ℕ) (coins : List Bool) : Fin n → Bool :=
  fun i => permOf coins i

/-- Output decoding coins `Fin m → Bool` read from positions `n .. n + m - 1` of `coins`. -/
@[expose] def decCoinOf (n m : ℕ) (coins : List Bool) : Fin m → Bool :=
  fun o => permOf coins (n + o)

/-- Base keys `(Wire n s × Bool) → BitString (k + 1)` read from `coins` after the `(n + m)` bit
header. -/
@[expose] def baseKeyOf (k n m s : ℕ) (coins : List Bool) :
    Wire n s × Bool → BitString (k + 1) :=
  fun ⟨w, c⟩ => BitString.ofList (k + 1) (keyOf k (n + m) coins w.toNat c)

private lemma ofFn_baseKeyOf (k n m s : ℕ) (coins : List Bool) (w : Wire n s) (c : Bool) :
    List.ofFn (baseKeyOf k n m s coins (w, c)) = keyOf k (n + m) coins w.toNat c := by
  have hlen : (keyOf k (n + m) coins w.toNat c).length = k + 1 := by simp [keyOf]
  exact BitString.ofFn_ofList hlen

private lemma getD_zero_triple {p : Bool} {l0 l1 : List Bool} :
    ([p] ++ l0 ++ l1).getD 0 false = p := rfl

private lemma drop_one_take_triple {k : ℕ} {p : Bool} {l0 l1 : List Bool}
    (h0 : l0.length = k + 1) :
    (([p] ++ l0 ++ l1).drop 1).take (k + 1) = l0 := by
  simp [h0]

private lemma drop_k_add_two_take_triple {k : ℕ} {p : Bool} {l0 l1 : List Bool}
    (h0 : l0.length = k + 1) (h1 : l1.length = k + 1) :
    (([p] ++ l0 ++ l1).drop (k + 2)).take (k + 1) = l1 := by
  simp [h0, h1]

private lemma gate_parts3 {w : ℕ} {a b rows : List Bool} (ha : a.length = w) (hb : b.length = w) :
    ((a ++ b) ++ rows).take w = a ∧ (((a ++ b) ++ rows).drop w).take w = b ∧
      ((a ++ b) ++ rows).drop (2 * w) = rows := by
  subst ha
  refine ⟨by simp, by simp [hb], ?_⟩
  rw [two_mul, ← List.drop_drop, List.append_assoc, List.drop_left, ← hb, List.drop_left]

private lemma length_ofFn_labelBits {c k : ℕ} (f : Fin c → BitString (k + 1) × Bool) :
    (List.ofFn fun i => labelBits (f i)).flatten.length = c * (k + 2) := by
  simp [List.length_flatten, List.sum_ofFn, length_labelBits]

private lemma sum_fin_of_eq_two {M : Type*} [AddCommMonoid M] {r : ℕ} (hr : r = 2)
    (h : Fin r → M) : ∑ a, h a = h ⟨0, by omega⟩ + h ⟨1, by omega⟩ := by
  subst hr
  exact Fin.sum_univ_two h

private lemma wireA_lt (f : ValidCircuit) (g : Fin (toCircuit f).size) :
    f.1.A (g.cast (size_toCircuit f)) - 1 < f.1.n + (toCircuit f).size := by
  have h1 := f.2.A_lt_B (g.cast (size_toCircuit f))
  have h2 := f.2.B_lt_gate (g.cast (size_toCircuit f))
  have hg : g.val < f.1.q := by rw [← size_toCircuit f]; exact g.isLt
  have hsz : (toCircuit f).size = f.1.q := size_toCircuit f
  simp only [topo] at h1 h2
  omega

private lemma wireB_lt (f : ValidCircuit) (g : Fin (toCircuit f).size) :
    f.1.B (g.cast (size_toCircuit f)) - 1 < f.1.n + (toCircuit f).size := by
  have h2 := f.2.B_lt_gate (g.cast (size_toCircuit f))
  have hg : g.val < f.1.q := by rw [← size_toCircuit f]; exact g.isLt
  have hsz : (toCircuit f).size = f.1.q := size_toCircuit f
  simp only [topo] at h2
  omega

private lemma sum_arity_toCircuit {M : Type*} [AddCommMonoid M] (f : ValidCircuit)
    (g : Fin (toCircuit f).size) (h : Fin ((toCircuit f).topology.arity g) → M) :
    ∑ a, h a =
      h ⟨0, by rw [arity_topology_toCircuit]; omega⟩ +
        h ⟨1, by rw [arity_topology_toCircuit]; omega⟩ := by
  have har := arity_topology_toCircuit f g
  rw [← Equiv.sum_comp (finCongr har.symm) h, Fin.sum_univ_two]
  rfl

private lemma wires_toCircuit_zero' (f : ValidCircuit) (g : Fin (toCircuit f).size) :
    (toCircuit f).topology.wires g ⟨0, by rw [arity_topology_toCircuit]; omega⟩ =
      Wire.ofNat (f.1.A (g.cast (size_toCircuit f)) - 1) (wireA_lt f g) :=
  Wire.toNat_injective (by rw [toNat_wires_toCircuit, Wire.toNat_ofNat]; rfl)

private lemma wires_toCircuit_one' (f : ValidCircuit) (g : Fin (toCircuit f).size) :
    (toCircuit f).topology.wires g ⟨1, by rw [arity_topology_toCircuit]; omega⟩ =
      Wire.ofNat (f.1.B (g.cast (size_toCircuit f)) - 1) (wireB_lt f g) :=
  Wire.toNat_injective (by rw [toNat_wires_toCircuit, Wire.toNat_ofNat]; rfl)

private lemma labelBits_mask00 (k : ℕ) (f : ValidCircuit) (coins : List Bool)
    (g : Fin (toCircuit f).size) :
    let gf := g.cast (size_toCircuit f)
    let stA := grr3WireState (toCircuit f) fullInterpretation
      (PRF.label (PRF.atLevel family (k + 1))) (slotTweak _ k)
      (permInOf f.1.n coins) (baseKeyOf k f.1.n f.1.m (toCircuit f).size coins)
      (Wire.ofNat (f.1.A gf - 1) (wireA_lt f g))
    let stB := grr3WireState (toCircuit f) fullInterpretation
      (PRF.label (PRF.atLevel family (k + 1))) (slotTweak _ k)
      (permInOf f.1.n coins) (baseKeyOf k f.1.n f.1.m (toCircuit f).size coins)
      (Wire.ofNat (f.1.B gf - 1) (wireB_lt f g))
    let kA0 := List.ofFn (stA.key false)
    let kB0 := List.ofFn (stB.key false)
    labelBits (∑ a, PRF.label (PRF.atLevel family (k + 1))
        ((grr3WireState (toCircuit f) fullInterpretation
          (PRF.label (PRF.atLevel family (k + 1))) (slotTweak _ k)
          (permInOf f.1.n coins) (baseKeyOf k f.1.n f.1.m (toCircuit f).size coins)
          ((toCircuit f).topology.wires g a)).key false)
        (slotTweak (toCircuit f).topology k ⟨⟨g, fun _ => false⟩, a⟩)) =
      List.zipWith xor (labelWord family k kA0 (tweak k g.val 0 0))
        (labelWord family k kB0 (tweak k g.val 0 1)) := by
  have hrz : rowIndex (fun _ : Fin ((toCircuit f).topology.arity g) => false) = 0 := by
    rw [rowIndex_of_eq_two (arity_topology_toCircuit f g)]
    rfl
  rw [sum_arity_toCircuit f g, wires_toCircuit_zero' f g, wires_toCircuit_one' f g]
  simp only [slotTweak, labelBits_add, hrz, ← labelWord_ofFn, ofFn_ofList_tweak]

private lemma grr3WireState_gate_word (k : ℕ) (f : ValidCircuit) (coins : List Bool)
    (g : Fin (toCircuit f).size) :
    let gf := g.cast (size_toCircuit f)
    let stA := grr3WireState (toCircuit f) fullInterpretation
      (PRF.label (PRF.atLevel family (k + 1))) (slotTweak _ k)
      (permInOf f.1.n coins) (baseKeyOf k f.1.n f.1.m (toCircuit f).size coins)
      (Wire.ofNat (f.1.A gf - 1) (wireA_lt f g))
    let stB := grr3WireState (toCircuit f) fullInterpretation
      (PRF.label (PRF.atLevel family (k + 1))) (slotTweak _ k)
      (permInOf f.1.n coins) (baseKeyOf k f.1.n f.1.m (toCircuit f).size coins)
      (Wire.ofNat (f.1.B gf - 1) (wireB_lt f g))
    let stOut := grr3WireState (toCircuit f) fullInterpretation
      (PRF.label (PRF.atLevel family (k + 1))) (slotTweak _ k)
      (permInOf f.1.n coins) (baseKeyOf k f.1.n f.1.m (toCircuit f).size coins) (.gate g)
    let kA0 := List.ofFn (stA.key false)
    let kB0 := List.ofFn (stB.key false)
    let mask00 := List.zipWith xor (labelWord family k kA0 (tweak k g.val 0 0))
      (labelWord family k kB0 (tweak k g.val 0 1))
    let c00 := mask00.getD (k + 1) false
    let k00 := mask00.take (k + 1)
    let b00 := f.1.G gf stA.perm stB.perm
    let kBase := keyOf k (f.1.n + f.1.m) coins (f.1.n + g.val) true
    stOut.perm = (c00 ^^ b00) ∧
      List.ofFn (stOut.key false) = (if !c00 then k00 else kBase) ∧
      List.ofFn (stOut.key true) = (if c00 then k00 else kBase) := by
  dsimp only
  have hm := labelBits_mask00 family k f coins g
  dsimp only at hm
  have hc00 : (∑ a, PRF.label (PRF.atLevel family (k + 1))
      ((grr3WireState (toCircuit f) fullInterpretation
        (PRF.label (PRF.atLevel family (k + 1))) (slotTweak _ k)
        (permInOf f.1.n coins) (baseKeyOf k f.1.n f.1.m (toCircuit f).size coins)
        ((toCircuit f).topology.wires g a)).key false)
      (slotTweak (toCircuit f).topology k ⟨⟨g, fun _ => false⟩, a⟩)).2 =
      (List.zipWith xor (labelWord family k (List.ofFn ((grr3WireState (toCircuit f)
          fullInterpretation (PRF.label (PRF.atLevel family (k + 1))) (slotTweak _ k)
          (permInOf f.1.n coins) (baseKeyOf k f.1.n f.1.m (toCircuit f).size coins)
          (Wire.ofNat (f.1.A (g.cast (size_toCircuit f)) - 1) (wireA_lt f g))).key false))
          (tweak k g.val 0 0))
        (labelWord family k (List.ofFn ((grr3WireState (toCircuit f) fullInterpretation
          (PRF.label (PRF.atLevel family (k + 1))) (slotTweak _ k)
          (permInOf f.1.n coins) (baseKeyOf k f.1.n f.1.m (toCircuit f).size coins)
          (Wire.ofNat (f.1.B (g.cast (size_toCircuit f)) - 1) (wireB_lt f g))).key false))
          (tweak k g.val 0 1))).getD (k + 1) false := by
    rw [← hm, getD_labelBits]
  have hk00 : List.ofFn (-(∑ a, PRF.label (PRF.atLevel family (k + 1))
      ((grr3WireState (toCircuit f) fullInterpretation
        (PRF.label (PRF.atLevel family (k + 1))) (slotTweak _ k)
        (permInOf f.1.n coins) (baseKeyOf k f.1.n f.1.m (toCircuit f).size coins)
        ((toCircuit f).topology.wires g a)).key false)
      (slotTweak (toCircuit f).topology k ⟨⟨g, fun _ => false⟩, a⟩)).1) =
      (List.zipWith xor (labelWord family k (List.ofFn ((grr3WireState (toCircuit f)
          fullInterpretation (PRF.label (PRF.atLevel family (k + 1))) (slotTweak _ k)
          (permInOf f.1.n coins) (baseKeyOf k f.1.n f.1.m (toCircuit f).size coins)
          (Wire.ofNat (f.1.A (g.cast (size_toCircuit f)) - 1) (wireA_lt f g))).key false))
          (tweak k g.val 0 0))
        (labelWord family k (List.ofFn ((grr3WireState (toCircuit f) fullInterpretation
          (PRF.label (PRF.atLevel family (k + 1))) (slotTweak _ k)
          (permInOf f.1.n coins) (baseKeyOf k f.1.n f.1.m (toCircuit f).size coins)
          (Wire.ofNat (f.1.B (g.cast (size_toCircuit f)) - 1) (wireB_lt f g))).key false))
          (tweak k g.val 0 1))).take (k + 1) := by
    rw [BitString.neg_eq_self, ← hm, take_labelBits]
  have hb00 : fullInterpretation ((toCircuit f).program.lines g).op (fun a =>
      (grr3WireState (toCircuit f) fullInterpretation
        (PRF.label (PRF.atLevel family (k + 1))) (slotTweak _ k)
        (permInOf f.1.n coins) (baseKeyOf k f.1.n f.1.m (toCircuit f).size coins)
        ((toCircuit f).topology.wires g a)).perm) =
      f.1.G (g.cast (size_toCircuit f))
        (grr3WireState (toCircuit f) fullInterpretation
          (PRF.label (PRF.atLevel family (k + 1))) (slotTweak _ k)
          (permInOf f.1.n coins) (baseKeyOf k f.1.n f.1.m (toCircuit f).size coins)
          (Wire.ofNat (f.1.A (g.cast (size_toCircuit f)) - 1) (wireA_lt f g))).perm
        (grr3WireState (toCircuit f) fullInterpretation
          (PRF.label (PRF.atLevel family (k + 1))) (slotTweak _ k)
          (permInOf f.1.n coins) (baseKeyOf k f.1.n f.1.m (toCircuit f).size coins)
          (Wire.ofNat (f.1.B (g.cast (size_toCircuit f)) - 1) (wireB_lt f g))).perm := by
    simp only [Circuit.topology]
    rw [lines_toCircuit f g]
    simp [fullSignature, fullInterpretation]
  have hBase : List.ofFn (baseKeyOf k f.1.n f.1.m (toCircuit f).size coins (.gate g, true)) =
      keyOf k (f.1.n + f.1.m) coins (f.1.n + g.val) true := by
    rw [ofFn_baseKeyOf, Wire.toNat_gate]
  simp only [grr3WireState_gate, hc00, hb00, Bool.add_eq_xor]
  refine ⟨trivial, ?_, ?_⟩
  · rw [← hk00, ← hBase]
    cases (List.zipWith xor (labelWord family k (List.ofFn ((grr3WireState (toCircuit f)
        fullInterpretation (PRF.label (PRF.atLevel family (k + 1))) (slotTweak _ k)
        (permInOf f.1.n coins) (baseKeyOf k f.1.n f.1.m (toCircuit f).size coins)
        (Wire.ofNat (f.1.A (g.cast (size_toCircuit f)) - 1) (wireA_lt f g))).key false))
        (tweak k g.val 0 0))
      (labelWord family k (List.ofFn ((grr3WireState (toCircuit f) fullInterpretation
        (PRF.label (PRF.atLevel family (k + 1))) (slotTweak _ k)
        (permInOf f.1.n coins) (baseKeyOf k f.1.n f.1.m (toCircuit f).size coins)
        (Wire.ofNat (f.1.B (g.cast (size_toCircuit f)) - 1) (wireB_lt f g))).key false))
        (tweak k g.val 0 1))).getD (k + 1) false <;> rfl
  · rw [← hk00, ← hBase]
    cases (List.zipWith xor (labelWord family k (List.ofFn ((grr3WireState (toCircuit f)
        fullInterpretation (PRF.label (PRF.atLevel family (k + 1))) (slotTweak _ k)
        (permInOf f.1.n coins) (baseKeyOf k f.1.n f.1.m (toCircuit f).size coins)
        (Wire.ofNat (f.1.A (g.cast (size_toCircuit f)) - 1) (wireA_lt f g))).key false))
        (tweak k g.val 0 0))
      (labelWord family k (List.ofFn ((grr3WireState (toCircuit f) fullInterpretation
        (PRF.label (PRF.atLevel family (k + 1))) (slotTweak _ k)
        (permInOf f.1.n coins) (baseKeyOf k f.1.n f.1.m (toCircuit f).size coins)
        (Wire.ofNat (f.1.B (g.cast (size_toCircuit f)) - 1) (wireB_lt f g))).key false))
        (tweak k g.val 0 1))).getD (k + 1) false <;> rfl

private lemma grr3_table_row_labelBits (k : ℕ) (f : ValidCircuit) (coins : List Bool)
    (g : Fin (toCircuit f).size) (i' : Fin 3) :
    let gf := g.cast (size_toCircuit f)
    let stA := grr3WireState (toCircuit f) fullInterpretation
      (PRF.label (PRF.atLevel family (k + 1))) (slotTweak _ k)
      (permInOf f.1.n coins) (baseKeyOf k f.1.n f.1.m (toCircuit f).size coins)
      (Wire.ofNat (f.1.A gf - 1) (wireA_lt f g))
    let stB := grr3WireState (toCircuit f) fullInterpretation
      (PRF.label (PRF.atLevel family (k + 1))) (slotTweak _ k)
      (permInOf f.1.n coins) (baseKeyOf k f.1.n f.1.m (toCircuit f).size coins)
      (Wire.ofNat (f.1.B gf - 1) (wireB_lt f g))
    let stOut := grr3WireState (toCircuit f) fullInterpretation
      (PRF.label (PRF.atLevel family (k + 1))) (slotTweak _ k)
      (permInOf f.1.n coins) (baseKeyOf k f.1.n f.1.m (toCircuit f).size coins) (.gate g)
    let i := i'.val + 1
    let bit := f.1.G gf (i.testBit 1 ^^ stA.perm) (i.testBit 0 ^^ stB.perm)
    let outCol := bit ^^ stOut.perm
    let outKey := List.ofFn (stOut.key outCol)
    let kA := List.ofFn (stA.key (i.testBit 1))
    let kB := List.ofFn (stB.key (i.testBit 0))
    labelBits (garble3Table (toCircuit f) fullInterpretation
        (PRF.label (PRF.atLevel family (k + 1))) (slotTweak _ k)
        (permInOf f.1.n coins) (baseKeyOf k f.1.n f.1.m (toCircuit f).size coins)
        (nonZeroRowOf (toCircuit f).topology g (arity_topology_toCircuit f g) i')) =
      List.zipWith xor (outKey ++ [outCol])
        (List.zipWith xor (labelWord family k kA (tweak k g.val i 0))
          (labelWord family k kB (tweak k g.val i 1))) := by
  have har := arity_topology_toCircuit f g
  have hrow : (nonZeroRowOf (toCircuit f).topology g (arity_topology_toCircuit f g) i').toRow =
      ⟨g, fun a => (i'.val + 1).testBit ((toCircuit f).topology.arity g - 1 - a)⟩ := rfl
  unfold garble3Table
  rw [hrow]
  simp only [garbleTable, plainRow, rowMask, grr3Key, grr3Perm]
  rw [labelBits_add]
  have hri : rowIndex (fun a : Fin ((toCircuit f).topology.arity g) =>
      (i'.val + 1).testBit ((toCircuit f).topology.arity g - 1 - a)) = i'.val + 1 := by
    rw [rowIndex_of_eq_two har]
    simp only [har]
    fin_cases i' <;> decide
  have hmask : labelBits (∑ k_1, PRF.label (PRF.atLevel family (k + 1))
      ((grr3WireState (toCircuit f) fullInterpretation
        (PRF.label (PRF.atLevel family (k + 1))) (slotTweak (toCircuit f).topology k)
        (permInOf f.1.n coins) (baseKeyOf k f.1.n f.1.m (toCircuit f).size coins)
        ((toCircuit f).topology.wires g k_1)).key
        ((i'.val + 1).testBit ((toCircuit f).topology.arity g - 1 - k_1)))
      (slotTweak (toCircuit f).topology k ⟨⟨g, fun a =>
        (i'.val + 1).testBit ((toCircuit f).topology.arity g - 1 - a)⟩, k_1⟩)) =
      List.zipWith xor (labelWord family k (List.ofFn ((grr3WireState (toCircuit f)
          fullInterpretation (PRF.label (PRF.atLevel family (k + 1))) (slotTweak _ k)
          (permInOf f.1.n coins) (baseKeyOf k f.1.n f.1.m (toCircuit f).size coins)
          (Wire.ofNat (f.1.A (g.cast (size_toCircuit f)) - 1) (wireA_lt f g))).key
          ((i'.val + 1).testBit 1))) (tweak k g.val (i'.val + 1) 0))
        (labelWord family k (List.ofFn ((grr3WireState (toCircuit f) fullInterpretation
          (PRF.label (PRF.atLevel family (k + 1))) (slotTweak _ k)
          (permInOf f.1.n coins) (baseKeyOf k f.1.n f.1.m (toCircuit f).size coins)
          (Wire.ofNat (f.1.B (g.cast (size_toCircuit f)) - 1) (wireB_lt f g))).key
          ((i'.val + 1).testBit 0))) (tweak k g.val (i'.val + 1) 1)) := by
    rw [sum_arity_toCircuit f g, wires_toCircuit_zero' f g, wires_toCircuit_one' f g]
    have htest0 : (i'.val + 1).testBit ((toCircuit f).topology.arity g - 1) =
        (i'.val + 1).testBit 1 := by
      rw [har]
    have htest1 : (i'.val + 1).testBit ((toCircuit f).topology.arity g - 1 - 1) =
        (i'.val + 1).testBit 0 := by
      rw [har]
    simp only [slotTweak, labelBits_add, hri, Nat.sub_zero, htest0, htest1, ← labelWord_ofFn,
      ofFn_ofList_tweak]
  rw [hmask]
  have hbit : fullInterpretation ((toCircuit f).program.lines g).op (fun k_1 =>
      (i'.val + 1).testBit ((toCircuit f).topology.arity g - 1 - k_1) +
        (grr3WireState (toCircuit f) fullInterpretation
          (PRF.label (PRF.atLevel family (k + 1))) (slotTweak (toCircuit f).topology k)
          (permInOf f.1.n coins) (baseKeyOf k f.1.n f.1.m (toCircuit f).size coins)
          (((toCircuit f).program.lines g).wires k_1)).perm) =
      f.1.G (g.cast (size_toCircuit f))
        ((i'.val + 1).testBit 1 ^^ (grr3WireState (toCircuit f) fullInterpretation
          (PRF.label (PRF.atLevel family (k + 1))) (slotTweak _ k)
          (permInOf f.1.n coins) (baseKeyOf k f.1.n f.1.m (toCircuit f).size coins)
          (Wire.ofNat (f.1.A (g.cast (size_toCircuit f)) - 1) (wireA_lt f g))).perm)
        ((i'.val + 1).testBit 0 ^^ (grr3WireState (toCircuit f) fullInterpretation
          (PRF.label (PRF.atLevel family (k + 1))) (slotTweak _ k)
          (permInOf f.1.n coins) (baseKeyOf k f.1.n f.1.m (toCircuit f).size coins)
          (Wire.ofNat (f.1.B (g.cast (size_toCircuit f)) - 1) (wireB_lt f g))).perm) := by
    rw [har, lines_toCircuit f g]
    simp only [fullSignature, fullInterpretation, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.val_zero, Fin.val_one, Nat.sub_zero, Bool.add_eq_xor]
  rw [hbit]
  rfl

private lemma foldl_gateStep_eq (k : ℕ) (f : ValidCircuit) (coins : List Bool)
    (c : ℕ) (hc : c ≤ (toCircuit f).size) :
    let res := (List.range c).foldl
      (fun acc g =>
        if h : g < f.1.q then
          let gf : Fin f.1.q := ⟨g, h⟩
          gateStep family k f.1.n f.1.m f.1.q coins (f.1.A gf) (f.1.B gf)
            [f.1.G gf false false, f.1.G gf false true, f.1.G gf true false,
              f.1.G gf true true] acc g
        else acc)
      (initWireStates k f.1.n f.1.m coins, [])
    res.1 = (List.ofFn fun v : Fin (f.1.n + c) =>
        let st := grr3WireState (toCircuit f) fullInterpretation
          (PRF.label (PRF.atLevel family (k + 1))) (slotTweak _ k)
          (permInOf f.1.n coins) (baseKeyOf k f.1.n f.1.m (toCircuit f).size coins)
          (Wire.ofNat v.val (by omega))
        [st.perm] ++ List.ofFn (st.key false) ++ List.ofFn (st.key true)) ∧
      res.2 = (List.ofFn fun g' : Fin c =>
        let g : Fin (toCircuit f).size := ⟨g'.val, by omega⟩
        let gf := g.cast (size_toCircuit f)
        BitString.lowBits (wireWidth f.1.n (toCircuit f).size) (f.1.A gf) ++
          BitString.lowBits (wireWidth f.1.n (toCircuit f).size) (f.1.B gf) ++
          (List.ofFn fun i' : Fin 3 =>
            labelBits (garble3Table (toCircuit f) fullInterpretation
              (PRF.label (PRF.atLevel family (k + 1))) (slotTweak _ k)
              (permInOf f.1.n coins) (baseKeyOf k f.1.n f.1.m (toCircuit f).size coins)
              (nonZeroRowOf (toCircuit f).topology g (arity_topology_toCircuit f g)
                i'))).flatten).flatten := by
  induction c with
  | zero =>
    refine ⟨?_, by simp⟩
    apply List.ext_getElem (by simp [initWireStates])
    intro i h₁ h₂
    simp only [List.range_zero, List.foldl_nil, initWireStates, List.length_map,
      List.length_range] at h₁
    have hin : (Wire.ofNat i (by omega) : Wire f.1.n (toCircuit f).size) = .input ⟨i, h₁⟩ :=
      Wire.toNat_injective (by simp)
    simp only [List.range_zero, List.foldl_nil, initWireStates, List.getElem_map,
      List.getElem_range, List.getElem_ofFn, hin, grr3WireState_input, permInOf, ofFn_baseKeyOf,
      Wire.toNat_input]
  | succ c ih =>
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    have hc_q : c < f.1.q := by rw [← size_toCircuit f]; omega
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, dite_eq_left hc_q]
    set res := (List.range c).foldl _ (initWireStates k f.1.n f.1.m coins, [])
    let g : Fin (toCircuit f).size := ⟨c, hc⟩
    let gf : Fin f.1.q := g.cast (size_toCircuit f)
    have hA1 := f.2.one_le_A gf
    have hAB := f.2.A_lt_B gf
    have hBg := f.2.B_lt_gate gf
    simp only [topo] at hA1 hAB hBg
    have hBg' : f.1.B gf < f.1.n + 1 + c := hBg
    have hA_eq : f.1.A ⟨c, hc_q⟩ = f.1.A gf := rfl
    have hB_eq : f.1.B ⟨c, hc_q⟩ = f.1.B gf := rfl
    have hG_eq : f.1.G ⟨c, hc_q⟩ = f.1.G gf := rfl
    have hlen1 : res.1.length = f.1.n + c := by rw [ih1, List.length_ofFn]
    have hminA : min (res.1.length + 1) (f.1.A gf) - 1 = f.1.A gf - 1 := by
      rw [hlen1]; omega
    have hminB : min (res.1.length + 1) (f.1.B gf) - 1 = f.1.B gf - 1 := by
      rw [hlen1]; omega
    have hA_lt_nc : f.1.A gf - 1 < f.1.n + c := by omega
    have hB_lt_nc : f.1.B gf - 1 < f.1.n + c := by omega
    have hgetA : res.1.getD (min (res.1.length + 1) (f.1.A gf) - 1) [] =
        [(grr3WireState (toCircuit f) fullInterpretation
          (PRF.label (PRF.atLevel family (k + 1))) (slotTweak _ k)
          (permInOf f.1.n coins) (baseKeyOf k f.1.n f.1.m (toCircuit f).size coins)
          (Wire.ofNat (f.1.A gf - 1) (wireA_lt f g))).perm] ++
        List.ofFn ((grr3WireState (toCircuit f) fullInterpretation
          (PRF.label (PRF.atLevel family (k + 1))) (slotTweak _ k)
          (permInOf f.1.n coins) (baseKeyOf k f.1.n f.1.m (toCircuit f).size coins)
          (Wire.ofNat (f.1.A gf - 1) (wireA_lt f g))).key false) ++
        List.ofFn ((grr3WireState (toCircuit f) fullInterpretation
          (PRF.label (PRF.atLevel family (k + 1))) (slotTweak _ k)
          (permInOf f.1.n coins) (baseKeyOf k f.1.n f.1.m (toCircuit f).size coins)
          (Wire.ofNat (f.1.A gf - 1) (wireA_lt f g))).key true) := by
      rw [hminA, ih1, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left hA_lt_nc]
      rfl
    have hgetB : res.1.getD (min (res.1.length + 1) (f.1.B gf) - 1) [] =
        [(grr3WireState (toCircuit f) fullInterpretation
          (PRF.label (PRF.atLevel family (k + 1))) (slotTweak _ k)
          (permInOf f.1.n coins) (baseKeyOf k f.1.n f.1.m (toCircuit f).size coins)
          (Wire.ofNat (f.1.B gf - 1) (wireB_lt f g))).perm] ++
        List.ofFn ((grr3WireState (toCircuit f) fullInterpretation
          (PRF.label (PRF.atLevel family (k + 1))) (slotTweak _ k)
          (permInOf f.1.n coins) (baseKeyOf k f.1.n f.1.m (toCircuit f).size coins)
          (Wire.ofNat (f.1.B gf - 1) (wireB_lt f g))).key false) ++
        List.ofFn ((grr3WireState (toCircuit f) fullInterpretation
          (PRF.label (PRF.atLevel family (k + 1))) (slotTweak _ k)
          (permInOf f.1.n coins) (baseKeyOf k f.1.n f.1.m (toCircuit f).size coins)
          (Wire.ofNat (f.1.B gf - 1) (wireB_lt f g))).key true) := by
      rw [hminB, ih1, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left hB_lt_nc]
      rfl
    have hst := grr3WireState_gate_word family k f coins g
    have htab : ∀ i' : Fin 3,
        let t := [f.1.G gf false false, f.1.G gf false true, f.1.G gf true false,
          f.1.G gf true true]
        let stA := grr3WireState (toCircuit f) fullInterpretation
          (PRF.label (PRF.atLevel family (k + 1))) (slotTweak _ k)
          (permInOf f.1.n coins) (baseKeyOf k f.1.n f.1.m (toCircuit f).size coins)
          (Wire.ofNat (f.1.A gf - 1) (wireA_lt f g))
        let stB := grr3WireState (toCircuit f) fullInterpretation
          (PRF.label (PRF.atLevel family (k + 1))) (slotTweak _ k)
          (permInOf f.1.n coins) (baseKeyOf k f.1.n f.1.m (toCircuit f).size coins)
          (Wire.ofNat (f.1.B gf - 1) (wireB_lt f g))
        let stOut := grr3WireState (toCircuit f) fullInterpretation
          (PRF.label (PRF.atLevel family (k + 1))) (slotTweak _ k)
          (permInOf f.1.n coins) (baseKeyOf k f.1.n f.1.m (toCircuit f).size coins) (.gate g)
        let i := i'.val + 1
        let bit := t.getD ((if i.testBit 1 ^^ stA.perm then 2 else 0) +
          (if i.testBit 0 ^^ stB.perm then 1 else 0)) false
        let outCol := bit ^^ stOut.perm
        let outKey := if outCol then List.ofFn (stOut.key true) else List.ofFn (stOut.key false)
        let kA := if i.testBit 1 then List.ofFn (stA.key true) else List.ofFn (stA.key false)
        let kB := if i.testBit 0 then List.ofFn (stB.key true) else List.ofFn (stB.key false)
        List.zipWith xor (outKey ++ [outCol])
          (List.zipWith xor (labelWord family k kA (tweak k c i 0))
            (labelWord family k kB (tweak k c i 1))) =
        labelBits (garble3Table (toCircuit f) fullInterpretation
          (PRF.label (PRF.atLevel family (k + 1))) (slotTweak _ k)
          (permInOf f.1.n coins) (baseKeyOf k f.1.n f.1.m (toCircuit f).size coins)
          (nonZeroRowOf (toCircuit f).topology g (arity_topology_toCircuit f g) i')) := by
      intro i'
      have hrow := grr3_table_row_labelBits family k f coins g i'
      dsimp only at hrow ⊢
      rw [hrow]
      have hget : ∀ a b : Bool,
          ([f.1.G gf false false, f.1.G gf false true, f.1.G gf true false,
            f.1.G gf true true].getD ((if a then 2 else 0) + (if b then 1 else 0)) false) =
            f.1.G gf a b := fun a b => by cases a <;> cases b <;> rfl
      rw [hget]
      cases f.1.G gf ((i'.val + 1).testBit 1 ^^ _) ((i'.val + 1).testBit 0 ^^ _) ^^
          (grr3WireState (toCircuit f) fullInterpretation
            (PRF.label (PRF.atLevel family (k + 1))) (slotTweak _ k)
            (permInOf f.1.n coins) (baseKeyOf k f.1.n f.1.m (toCircuit f).size coins)
            (.gate g)).perm <;>
        cases (i'.val + 1).testBit 1 <;>
        cases (i'.val + 1).testBit 0 <;>
        rfl
    have hstOut_eq :
        (let stA := grr3WireState (toCircuit f) fullInterpretation
          (PRF.label (PRF.atLevel family (k + 1))) (slotTweak _ k)
          (permInOf f.1.n coins) (baseKeyOf k f.1.n f.1.m (toCircuit f).size coins)
          (Wire.ofNat (f.1.A gf - 1) (wireA_lt f g))
        let stB := grr3WireState (toCircuit f) fullInterpretation
          (PRF.label (PRF.atLevel family (k + 1))) (slotTweak _ k)
          (permInOf f.1.n coins) (baseKeyOf k f.1.n f.1.m (toCircuit f).size coins)
          (Wire.ofNat (f.1.B gf - 1) (wireB_lt f g))
        let stOut := grr3WireState (toCircuit f) fullInterpretation
          (PRF.label (PRF.atLevel family (k + 1))) (slotTweak _ k)
          (permInOf f.1.n coins) (baseKeyOf k f.1.n f.1.m (toCircuit f).size coins) (.gate g)
        let mask00 := List.zipWith xor (labelWord family k (List.ofFn (stA.key false))
          (tweak k c 0 0)) (labelWord family k (List.ofFn (stB.key false)) (tweak k c 0 1))
        let c00 := mask00.getD (k + 1) false
        let k00 := mask00.take (k + 1)
        let b00 := [f.1.G gf false false, f.1.G gf false true, f.1.G gf true false,
          f.1.G gf true true].getD ((if stA.perm then 2 else 0) +
            (if stB.perm then 1 else 0)) false
        let pOut := c00 ^^ b00
        let kBase := keyOf k (f.1.n + f.1.m) coins (f.1.n + c) true
        let kOut0 := if !c00 then k00 else kBase
        let kOut1 := if c00 then k00 else kBase
        [pOut] ++ kOut0 ++ kOut1 =
          [stOut.perm] ++ List.ofFn (stOut.key false) ++ List.ofFn (stOut.key true)) := by
      have hget00 : ∀ a b : Bool,
          ([f.1.G gf false false, f.1.G gf false true, f.1.G gf true false,
            f.1.G gf true true].getD ((if a then 2 else 0) + (if b then 1 else 0)) false) =
            f.1.G gf a b := fun a b => by cases a <;> cases b <;> rfl
      dsimp only
      rw [hget00, ← hst.1, ← hst.2.1, ← hst.2.2]
    refine ⟨?_, ?_⟩
    · simp only [gateStep]
      rw [hA_eq, hB_eq, hG_eq, hgetA, hgetB, getD_zero_triple, getD_zero_triple,
        drop_one_take_triple (by simp), drop_one_take_triple (by simp), hstOut_eq]
      rw [ih1, List.ofFn_succ' (n := f.1.n + c)]
      have hgate_wire : (Wire.ofNat (f.1.n + c) (by rw [size_toCircuit]; omega) :
          Wire f.1.n (toCircuit f).size) = .gate g := Wire.toNat_injective (by simp [g])
      simp [hgate_wire]
    · simp only [gateStep]
      rw [hA_eq, hB_eq, hG_eq, hgetA, hgetB, getD_zero_triple, getD_zero_triple,
        drop_one_take_triple (by simp), drop_k_add_two_take_triple (by simp) (by simp),
        drop_one_take_triple (by simp), drop_k_add_two_take_triple (by simp) (by simp)]
      have hw : wireWidth f.1.n f.1.q = wireWidth f.1.n (toCircuit f).size := by
        rw [size_toCircuit]
      rw [ih2, List.ofFn_succ' (n := c), List.concat_eq_append, List.flatten_append,
        List.flatten_singleton, hw]
      congr 1
      congr 1
      rw [List.map_range_eq_ofFn]
      congr 1
      exact congrArg List.ofFn (funext fun i' => by
        have hget00 : ∀ a b : Bool,
            ([f.1.G gf false false, f.1.G gf false true, f.1.G gf true false,
              f.1.G gf true true].getD ((if a then 2 else 0) + (if b then 1 else 0)) false) =
              f.1.G gf a b := fun a b => by cases a <;> cases b <;> rfl
        have hst1 := hst.1
        have hst21 := hst.2.1
        have hst22 := hst.2.2
        dsimp only [g] at hst1 hst21 hst22
        rw [← hget00] at hst1
        dsimp only [gateRow]
        rw [← hst1, ← hst21, ← hst22]
        exact htab i')

/-- **`Gb` computes `garble3With`.** At parameter `k`, `(scheme family).gb k f coins` produces
the word encoding `encodeGarbled3` of `garble3With` on `toCircuit f` with the scheme's keys,
input permutation bits, and output decoding coins. -/
theorem gb_eq_encodeGarbled3 (k : ℕ) (f : ValidCircuit) (coins : List Bool) :
    (scheme family).gb k f coins = encodeGarbled3 k f
      (garble3With (toCircuit f) fullInterpretation (PRF.label (PRF.atLevel family (k + 1)))
        (slotTweak _ k) (permInOf f.1.n coins)
        (baseKeyOf k f.1.n f.1.m (toCircuit f).size coins) (decCoinOf f.1.n f.1.m coins)) := by
  obtain ⟨hstates, hbody⟩ := foldl_gateStep_eq family k f coins (toCircuit f).size le_rfl
  simp only [scheme, encodeGarbled3, garble3With, Scheme.Garbled.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · simp only [fnWord, encodeFn3, encodeBody3]
    let step : List (List Bool) × List Bool → ℕ → List (List Bool) × List Bool := fun acc g =>
      if h : g < f.1.q then
        let gf : Fin f.1.q := ⟨g, h⟩
        gateStep family k f.1.n f.1.m f.1.q coins (f.1.A gf) (f.1.B gf)
          [f.1.G gf false false, f.1.G gf false true, f.1.G gf true false,
            f.1.G gf true true] acc g
      else acc
    have hrange : List.range f.1.q = List.range (toCircuit f).size :=
      congrArg List.range (size_toCircuit f).symm
    have hbody' : ((List.range f.1.q).foldl step
        (initWireStates k f.1.n f.1.m coins, [])).2 =
        (List.ofFn fun g : Fin (toCircuit f).size =>
          BitString.lowBits (wireWidth f.1.n (toCircuit f).size)
            (f.1.A (g.cast (size_toCircuit f))) ++
          BitString.lowBits (wireWidth f.1.n (toCircuit f).size)
            (f.1.B (g.cast (size_toCircuit f))) ++
          (List.ofFn fun i' : Fin 3 =>
            labelBits (garble3Table (toCircuit f) fullInterpretation
              (PRF.label (PRF.atLevel family (k + 1))) (slotTweak _ k)
              (permInOf f.1.n coins) (baseKeyOf k f.1.n f.1.m (toCircuit f).size coins)
              (nonZeroRowOf (toCircuit f).topology g (arity_topology_toCircuit f g)
                i'))).flatten).flatten := by
      rw [hrange, hbody]
    have houtFlips : (List.range f.1.m).map (fun o =>
        (((List.range f.1.q).foldl step (initWireStates k f.1.n f.1.m coins, [])).1.getD
          (f.1.n + f.1.q - f.1.m + o) []).getD 0 false ^^ permOf coins (f.1.n + o)) =
        List.ofFn fun j => grr3Perm (toCircuit f) fullInterpretation
          (PRF.label (PRF.atLevel family (k + 1))) (slotTweak _ k) (permInOf f.1.n coins)
          (baseKeyOf k f.1.n f.1.m (toCircuit f).size coins) ((toCircuit f).outputs j) +
          decCoinOf f.1.n f.1.m coins j := by
      rw [List.map_range_eq_ofFn]
      congr 1
      funext o
      have hm_le := f.2.m_le_q
      simp only [topo] at hm_le
      have hout_lt : f.1.n + f.1.q - f.1.m + o.val < f.1.n + (toCircuit f).size := by
        rw [size_toCircuit]; omega
      have hout_wire : (Wire.ofNat (f.1.n + f.1.q - f.1.m + o.val) hout_lt :
          Wire f.1.n (toCircuit f).size) = (toCircuit f).outputs o := by
        apply Wire.toNat_injective
        rw [Wire.toNat_ofNat, toNat_outputs_toCircuit]
      have hget_st : (List.ofFn fun v : Fin (f.1.n + (toCircuit f).size) =>
          let st := grr3WireState (toCircuit f) fullInterpretation
            (PRF.label (PRF.atLevel family (k + 1))) (slotTweak _ k)
            (permInOf f.1.n coins) (baseKeyOf k f.1.n f.1.m (toCircuit f).size coins)
            (Wire.ofNat v v.isLt)
          [st.perm] ++ List.ofFn (st.key false) ++ List.ofFn (st.key true)).getD
            (f.1.n + f.1.q - f.1.m + o.val) [] =
          (let st := grr3WireState (toCircuit f) fullInterpretation
            (PRF.label (PRF.atLevel family (k + 1))) (slotTweak _ k)
            (permInOf f.1.n coins) (baseKeyOf k f.1.n f.1.m (toCircuit f).size coins)
            ((toCircuit f).outputs o)
          [st.perm] ++ List.ofFn (st.key false) ++ List.ofFn (st.key true)) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left hout_lt,
          Option.getD_some, hout_wire]
      rw [hrange, hstates, hget_st]
      simp only [getD_zero_triple, grr3Perm, decCoinOf, Bool.add_eq_xor]
    rw [hbody', houtFlips]
  · simp only [encInfoWord, inputEncoding, grr3Key, grr3Perm, grr3WireState_input, permInOf,
      labelOf]
    congr 2
    funext j
    rw [labelBits_apply, Bool.add_eq_xor, ofFn_baseKeyOf, Wire.toNat_input]
  · rfl

/-! ### Word evaluation matches typed evaluation fixed points -/

private lemma getD_take_labels {k n s : ℕ} (A : Wire n s → BitString (k + 1) × Bool) {j i : ℕ}
    (hij : i < j) (hj : j ≤ n + s) :
    ((List.ofFn fun v : Fin (n + s) => labelBits (A (Wire.ofNat v v.isLt))).take j).getD i [] =
      labelBits (A (Wire.ofNat i (by omega))) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hij, List.getElem?_ofFn]
  simp [show i < n + s by omega]

private lemma listRow_flatten_ofFn_append {count width : ℕ} (rows : Fin count → List Bool)
    (hrows : ∀ i, (rows i).length = width) (rest : List Bool) (i : Fin count) :
    BitString.listRow width i.val ((List.ofFn rows).flatten ++ rest) = rows i := by
  have h := BitString.listRow_flatMap_append id (List.ofFn rows)
    (by simpa [List.mem_ofFn] using fun _ => hrows _) rest i.val (by simp)
  rw [← List.flatten_eq_flatMap] at h
  simpa using h

private lemma evalGate_take (k : ℕ) (f : ValidCircuit)
    (table : NonZeroRow (toCircuit f).topology → BitString (k + 1) × Bool)
    (outFlip : Fin f.1.m → Bool)
    (X : Fin f.1.n → BitString (k + 1) × Bool)
    (A : Wire f.1.n (toCircuit f).size → BitString (k + 1) × Bool)
    (hA : ∀ w, Garbling.evalStep (toCircuit f).topology (PRF.label (PRF.atLevel family (k + 1)))
      (slotTweak _ k) (expandTable table) X A w = A w)
    (g : Fin (toCircuit f).size) :
    evalGate family k (wireWidth f.1.n (toCircuit f).size)
        (encodeBody3 k f table outFlip)
        ((List.ofFn fun v : Fin (f.1.n + (toCircuit f).size) =>
          labelBits (A (Wire.ofNat v v.isLt))).take (f.1.n + g)) g =
      (List.ofFn fun v : Fin (f.1.n + (toCircuit f).size) =>
          labelBits (A (Wire.ofNat v v.isLt))).take (f.1.n + g + 1) := by
  have harity := arity_topology_toCircuit f g
  have hA₁ := f.2.one_le_A (g.cast (size_toCircuit f))
  have hAB := f.2.A_lt_B (g.cast (size_toCircuit f))
  have hBg := f.2.B_lt_gate (g.cast (size_toCircuit f))
  simp only [topo, Fin.val_cast] at hA₁ hAB hBg
  let blockFn : Fin (toCircuit f).size → List Bool := fun g₀ =>
    BitString.lowBits (wireWidth f.1.n (toCircuit f).size) (f.1.A (g₀.cast (size_toCircuit f))) ++
      BitString.lowBits (wireWidth f.1.n (toCircuit f).size)
        (f.1.B (g₀.cast (size_toCircuit f))) ++
      (List.ofFn fun i' : Fin 3 =>
        labelBits (table (nonZeroRowOf (toCircuit f).topology g₀
          (arity_topology_toCircuit f g₀) i'))).flatten
  have hblock (g₀ : Fin (toCircuit f).size) :
      (blockFn g₀).length = 2 * wireWidth f.1.n (toCircuit f).size + 3 * (k + 2) := by
    simp only [blockFn, List.length_append, BitString.length_lowBits, length_ofFn_labelBits]
    omega
  have hgate : BitString.listRow (2 * wireWidth f.1.n (toCircuit f).size + 3 * (k + 2)) g.val
      (encodeBody3 k f table outFlip) = blockFn g :=
    listRow_flatten_ofFn_append blockFn hblock (List.ofFn outFlip) g
  rw [evalGate, hgate]
  obtain ⟨hp₁, hp₂, hp₃⟩ := gate_parts3
    (rows := (List.ofFn fun i' : Fin 3 =>
      labelBits (table (nonZeroRowOf (toCircuit f).topology g
        (arity_topology_toCircuit f g) i'))).flatten)
    (BitString.length_lowBits _ (f.1.A (g.cast (size_toCircuit f))))
    (BitString.length_lowBits _ (f.1.B (g.cast (size_toCircuit f))))
  have hsize : (f.1.n + (toCircuit f).size) < 2 ^ wireWidth f.1.n (toCircuit f).size :=
    Nat.lt_size_self _
  have hgs := g.isLt
  have hval (a : ℕ) (ha : a ≤ f.1.n + g) (hw : a < 2 ^ wireWidth f.1.n (toCircuit f).size) :
      BitString.boundedBinaryValue
        ((List.ofFn fun v : Fin (f.1.n + (toCircuit f).size) =>
          labelBits (A (Wire.ofNat v v.isLt))).take (f.1.n + g)).length
        (BitString.lowBits (wireWidth f.1.n (toCircuit f).size) a).reverse = a := by
    rw [BitString.boundedBinaryValue_eq, ← ofBits_reverse, List.reverse_reverse,
      ofBits_lowBits hw, List.length_take, List.length_ofFn]
    omega
  rw [hp₁, hp₂, hp₃, hval _ (by omega) (by omega), hval _ (by omega) (by omega),
    getD_take_labels A (by omega) (by omega), getD_take_labels A (by omega) (by omega)]
  simp only [getD_labelBits, take_labelBits]
  have hwa : (toCircuit f).topology.wires g ⟨0, by omega⟩ =
      Wire.ofNat (f.1.A (g.cast (size_toCircuit f)) - 1) (by omega) :=
    Wire.toNat_injective (by rw [toNat_wires_toCircuit, Wire.toNat_ofNat]; rfl)
  have hwb : (toCircuit f).topology.wires g ⟨1, by omega⟩ =
      Wire.ofNat (f.1.B (g.cast (size_toCircuit f)) - 1) (by omega) :=
    Wire.toNat_injective (by rw [toNat_wires_toCircuit, Wire.toNat_ofNat]; rfl)
  have hindex : rowIndex (fun a => (A ((toCircuit f).topology.wires g a)).2) =
      (if (A (Wire.ofNat (f.1.A (g.cast (size_toCircuit f)) - 1) (by omega))).2 then 2 else 0) +
        (if (A (Wire.ofNat (f.1.B (g.cast (size_toCircuit f)) - 1)
            (by omega))).2 then 1 else 0) := by
    rw [rowIndex_of_eq_two harity, hwa, hwb]
  have hgateA := hA (.gate g)
  simp only [Garbling.evalStep] at hgateA
  rw [sum_fin_of_eq_two harity, show ∀ x y : BitString (k + 1) × Bool, x - y = x + y from
    fun x y => Prod.ext (BitString.sub_eq_add _ _) (BooleanRing.sub_eq_add _ _)] at hgateA
  simp only [slotTweak, hwa, hwb, hindex] at hgateA
  set idx := (if (A (Wire.ofNat (f.1.A (g.cast (size_toCircuit f)) - 1)
      (by omega))).2 then 2 else 0) +
      (if (A (Wire.ofNat (f.1.B (g.cast (size_toCircuit f)) - 1) (by omega))).2 then 1 else 0)
  have hidx_lt : idx < 4 := by
    dsimp only [idx]
    cases (A (Wire.ofNat (f.1.A (g.cast (size_toCircuit f)) - 1) (by omega))).2 <;>
      cases (A (Wire.ofNat (f.1.B (g.cast (size_toCircuit f)) - 1) (by omega))).2 <;> simp
  have hcipher :
      (if idx = 0 then List.replicate (k + 2) false
        else BitString.listRow (k + 2) (idx - 1)
          (List.ofFn fun i' : Fin 3 =>
            labelBits (table (nonZeroRowOf (toCircuit f).topology g
              (arity_topology_toCircuit f g) i'))).flatten) =
      labelBits (expandTable table ⟨g, fun a => (A ((toCircuit f).topology.wires g a)).2⟩) := by
    by_cases hz : idx = 0
    · have hcol0 : (A (Wire.ofNat (f.1.A (g.cast (size_toCircuit f)) - 1) (by omega))).2 =
          false ∧ (A (Wire.ofNat (f.1.B (g.cast (size_toCircuit f)) - 1) (by omega))).2 =
          false := by
        dsimp only [idx] at hz
        cases h1 : (A (Wire.ofNat (f.1.A (g.cast (size_toCircuit f)) - 1) (by omega))).2 <;>
          cases h2 : (A (Wire.ofNat (f.1.B (g.cast (size_toCircuit f)) - 1) (by omega))).2 <;>
          simp_all
      have hzero_col : (fun a => (A ((toCircuit f).topology.wires g a)).2) = fun _ => false := by
        funext a
        have ha : a.val = 0 ∨ a.val = 1 := by
          have hlt : a.val < 2 := Nat.lt_of_lt_of_eq a.isLt harity
          omega
        rcases ha with h0 | h1
        · have ha0 : a = ⟨0, by rw [harity]; omega⟩ := Fin.ext h0
          rw [ha0, hwa]; exact hcol0.1
        · have ha1 : a = ⟨1, by rw [harity]; omega⟩ := Fin.ext h1
          rw [ha1, hwb]; exact hcol0.2
      simp only [hz, ↓reduceIte, expandTable, dite_eq_left hzero_col, labelBits_apply]
      change List.replicate (k + 2) false = List.ofFn (fun _ : Fin (k + 1) => false) ++ [false]
      rw [List.ofFn_const, ← List.replicate_succ']
    · have hi' : idx - 1 < 3 := by omega
      have hnz : (fun a => (A ((toCircuit f).topology.wires g a)).2) ≠ fun _ => false := by
        intro heq
        have hcol0 := congrFun heq ⟨0, by rw [harity]; omega⟩
        have hcol1 := congrFun heq ⟨1, by rw [harity]; omega⟩
        rw [hwa] at hcol0
        rw [hwb] at hcol1
        dsimp only [idx] at hz
        rw [hcol0, hcol1] at hz
        exact hz rfl
      have hcols : (fun a => (A ((toCircuit f).topology.wires g a)).2) =
          (nonZeroRowOf (toCircuit f).topology g (arity_topology_toCircuit f g)
            ⟨idx - 1, hi'⟩).colours := by
        funext a
        rw [colours_nonZeroRowOf]
        have ht := congrFun (testBit_rowIndex_of_eq_two harity
          (fun a => (A ((toCircuit f).topology.wires g a)).2)) a
        rw [hindex] at ht
        have hsub : idx - 1 + 1 = idx := Nat.sub_add_cancel (Nat.pos_of_ne_zero hz)
        rw [hsub]
        exact ht.symm
      have hnr : (⟨g, fun a => (A ((toCircuit f).topology.wires g a)).2, hnz⟩ :
          NonZeroRow (toCircuit f).topology) =
          nonZeroRowOf (toCircuit f).topology g (arity_topology_toCircuit f g)
            ⟨idx - 1, hi'⟩ := by
        change NonZeroRow.mk g _ hnz = NonZeroRow.mk g _ _
        congr 1
      rw [ite_eq_right hz, show (idx - 1) = (⟨idx - 1, hi'⟩ : Fin 3).val from rfl,
        BitString.listRow_flatten_ofFn _ fun _ => length_labelBits _]
      simp only [expandTable, dite_eq_right hnz, hnr]
  rw [hcipher, ← ofFn_ofList_tweak k g.val idx 0, ← ofFn_ofList_tweak k g.val idx 1,
    labelWord_ofFn, labelWord_ofFn, ← labelBits_add, ← labelBits_add, hgateA,
    List.take_add_one, List.getElem?_ofFn]
  have hgate_w : (Wire.ofNat (f.1.n + g) (by omega) : Wire f.1.n (toCircuit f).size) = .gate g :=
    Wire.toNat_injective (by simp)
  simp [show f.1.n + g < f.1.n + (toCircuit f).size by omega, hgate_w]

/-- **`Ev` follows every fixed point of the typed evaluation round.** On the GRR3 encoding of
`(table, outFlip)` and encoded input labels `X`, `evalWord` outputs the colour bit of `A` on each
output wire XORed with `outFlip`. -/
theorem evalWord_encodeFn3 (k : ℕ) (f : ValidCircuit)
    (table : NonZeroRow (toCircuit f).topology → BitString (k + 1) × Bool)
    (outFlip : Fin f.1.m → Bool)
    (X : Fin f.1.n → BitString (k + 1) × Bool)
    (A : Wire f.1.n (toCircuit f).size → BitString (k + 1) × Bool)
    (hA : ∀ w, Garbling.evalStep (toCircuit f).topology (PRF.label (PRF.atLevel family (k + 1)))
      (slotTweak _ k) (expandTable table) X A w = A w) :
    evalWord family (encodeFn3 k f table outFlip)
        (List.ofFn fun i => labelBits (X i)).flatten =
      List.ofFn fun o => (A ((toCircuit f).outputs o)).2 ^^ outFlip o := by
  have hinit : BitString.listRows f.1.n (k + 2) (List.ofFn fun i => labelBits (X i)).flatten =
      (List.ofFn fun v : Fin (f.1.n + (toCircuit f).size) =>
        labelBits (A (Wire.ofNat v v.isLt))).take f.1.n := by
    apply List.ext_getElem (by simp)
    intro i h₁ h₂
    simp only [BitString.length_listRows] at h₁
    have hin : (Wire.ofNat i (by omega) : Wire f.1.n (toCircuit f).size) = .input ⟨i, h₁⟩ :=
      Wire.toNat_injective (by simp)
    simp only [BitString.listRows, List.getElem_map, List.getElem_range, List.getElem_take,
      List.getElem_ofFn, hin, ← hA (.input ⟨i, h₁⟩), Garbling.evalStep]
    exact BitString.listRow_flatten_ofFn (fun i => labelBits (X i)) (fun _ => length_labelBits _)
      ⟨i, h₁⟩
  have hfold : ∀ g ≤ (toCircuit f).size,
      (List.range g).foldl (evalGate family k (wireWidth f.1.n (toCircuit f).size)
          (encodeBody3 k f table outFlip))
        (BitString.listRows f.1.n (k + 2) (List.ofFn fun i => labelBits (X i)).flatten) =
      (List.ofFn fun v : Fin (f.1.n + (toCircuit f).size) =>
        labelBits (A (Wire.ofNat v v.isLt))).take (f.1.n + g) := by
    intro g hg
    induction g with
    | zero => exact hinit
    | succ g ih =>
      rw [List.range_succ, List.foldl_append, ih (by omega), List.foldl_cons, List.foldl_nil]
      exact evalGate_take family k f table outFlip X A hA ⟨g, by omega⟩
  have hw : wireWidth f.1.n f.1.q = wireWidth f.1.n (toCircuit f).size := by rw [size_toCircuit]
  have hblocks_len : (List.ofFn fun g : Fin (toCircuit f).size =>
      BitString.lowBits (wireWidth f.1.n (toCircuit f).size) (f.1.A (g.cast (size_toCircuit f))) ++
        BitString.lowBits (wireWidth f.1.n (toCircuit f).size)
          (f.1.B (g.cast (size_toCircuit f))) ++
        (List.ofFn fun i' : Fin 3 =>
          labelBits (table (nonZeroRowOf (toCircuit f).topology g
            (arity_topology_toCircuit f g) i'))).flatten).flatten.length =
      f.1.q * (2 * wireWidth f.1.n f.1.q + 3 * (k + 2)) := by
    rw [List.length_flatten, List.map_ofFn]
    have hgate_len : ∀ g : Fin (toCircuit f).size,
        (BitString.lowBits (wireWidth f.1.n (toCircuit f).size)
            (f.1.A (g.cast (size_toCircuit f))) ++
          BitString.lowBits (wireWidth f.1.n (toCircuit f).size)
            (f.1.B (g.cast (size_toCircuit f))) ++
          (List.ofFn fun i' : Fin 3 =>
            labelBits (table (nonZeroRowOf (toCircuit f).topology g
              (arity_topology_toCircuit f g) i'))).flatten).length =
          2 * wireWidth f.1.n f.1.q + 3 * (k + 2) := by
      intro g
      simp only [List.length_append, BitString.length_lowBits, length_ofFn_labelBits, hw]
      omega
    dsimp only [Function.comp_def]
    rw [List.sum_ofFn, Finset.sum_congr rfl (fun g _ => hgate_len g), Finset.sum_const,
      Finset.card_fin, size_toCircuit, smul_eq_mul]
  have houtFlips : (encodeBody3 k f table outFlip).drop
      (f.1.q * (2 * wireWidth f.1.n f.1.q + 3 * (k + 2))) = List.ofFn outFlip := by
    simp only [encodeBody3]
    rw [← hblocks_len, List.drop_left]
  simp only [evalWord, encodeFn3, fnDecoder.decode_enc]
  have hfold' : (List.range f.1.q).foldl (evalGate family k (wireWidth f.1.n f.1.q)
      (encodeBody3 k f table outFlip))
      (BitString.listRows f.1.n (k + 2) (List.ofFn fun i => labelBits (X i)).flatten) =
      (List.ofFn fun v : Fin (f.1.n + (toCircuit f).size) =>
        labelBits (A (Wire.ofNat v v.isLt))).take (f.1.n + (toCircuit f).size) := by
    have hq_eq : f.1.q = (toCircuit f).size := (size_toCircuit f).symm
    rw [hw, hq_eq, hfold _ le_rfl]
  rw [hfold', List.take_of_length_le (by simp), houtFlips, List.map_range_eq_ofFn]
  congr 1
  funext o
  have hm_le := f.2.m_le_q
  simp only [topo] at hm_le
  have hout : (Wire.ofNat (f.1.n + f.1.q - f.1.m + o.val) (by
      rw [size_toCircuit]; omega) : Wire f.1.n (toCircuit f).size) = (toCircuit f).outputs o :=
    Wire.toNat_injective (by rw [Wire.toNat_ofNat, toNat_outputs_toCircuit])
  have hout_lt : f.1.n + f.1.q - f.1.m + o.val < f.1.n + (toCircuit f).size := by
    rw [size_toCircuit]; omega
  have hget1 : (List.ofFn fun v : Fin (f.1.n + (toCircuit f).size) =>
      labelBits (A (Wire.ofNat v v.isLt))).getD (f.1.n + f.1.q - f.1.m + o.val) [] =
      labelBits (A ((toCircuit f).outputs o)) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left hout_lt,
      Option.getD_some, hout]
  rw [hget1, getD_labelBits, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left o.isLt]
  rfl

/-! ### Validity and typing -/

private lemma scheme_lengthCondition : (scheme family).LengthCondition := by
  rintro k - f f' ⟨hn, hm, hq⟩ g hg g' hg'
  obtain ⟨coins, -, rfl⟩ := (scheme family).mem_support_eval_garble_iff.mp hg
  obtain ⟨coins', -, rfl⟩ := (scheme family).mem_support_eval_garble_iff.mp hg'
  simp only [scheme] at hn hm hq ⊢
  refine ⟨?_, ?_, ?_⟩
  · rw [length_fnWord, length_fnWord, hn, hm, hq]
  · rw [length_encInfoWord, length_encInfoWord, hn]
  · rw [length_decInfoWord, length_decInfoWord, hm]

private lemma scheme_nonDegenerate : (scheme family).NonDegenerate := by
  rintro k - ⟨⟨n, m, q, A, B, G⟩, hf⟩ ⟨⟨n', m', q', A', B', G'⟩, hf'⟩ ⟨hn, hm, hq⟩ coins -
  simp only [scheme] at hn hm hq ⊢
  subst hn hm hq
  exact ⟨rfl, rfl⟩

private lemma decodeWord_ofFn_bits {m : ℕ} (hm : 0 < m) (d Y : Fin m → Bool) :
    decodeWord (List.ofFn d) (List.ofFn Y) = some (List.ofFn fun o => Y o ^^ d o) := by
  rw [decodeWord, ite_eq_left (by simp)]
  congr 1
  apply List.ext_getElem (by simp)
  intro o h₁ h₂
  simp only [List.length_map, List.length_range, List.length_ofFn] at h₁
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, List.length_ofFn,
    Nat.div_self hm, mul_one, Nat.add_sub_cancel, List.getD_eq_getElem?_getD,
    List.getElem?_ofFn, h₁]
  rfl

private lemma scheme_correct : (scheme family).Correct := by
  intro k _ f x hx g hg
  obtain ⟨coins, -, rfl⟩ := (scheme family).mem_support_eval_garble_iff.mp hg
  let pIn := permInOf f.1.n coins
  let bKey := baseKeyOf k f.1.n f.1.m (toCircuit f).size coins
  let dCoin := decCoinOf f.1.n f.1.m coins
  let F := PRF.label (PRF.atLevel family (k + 1))
  let tw := slotTweak (toCircuit f).topology k
  let tbl := garble3Table (toCircuit f) fullInterpretation F tw pIn bKey
  let enc := inputEncoding (grr3Key (toCircuit f) fullInterpretation F tw pIn bKey)
    (grr3Perm (toCircuit f) fullInterpretation F tw pIn bKey)
  let X : Fin f.1.n → BitString (k + 1) × Bool :=
    fun i => enc i (BitString.ofList f.1.n x i)
  have h_eq : expandTable tbl = garbleTable (toCircuit f) fullInterpretation F tw
      (grr3Key (toCircuit f) fullInterpretation F tw pIn bKey)
      (grr3Perm (toCircuit f) fullInterpretation F tw pIn bKey) :=
    expandTable_garble3Table (toCircuit f) fullInterpretation F tw pIn bKey
  have hact : ∀ w, Garbling.evalStep (toCircuit f).topology F tw (expandTable tbl) X
      (activeLabel (toCircuit f) fullInterpretation
        (grr3Key (toCircuit f) fullInterpretation F tw pIn bKey)
        (grr3Perm (toCircuit f) fullInterpretation F tw pIn bKey)
        (BitString.ofList f.1.n x)) w =
      activeLabel (toCircuit f) fullInterpretation
        (grr3Key (toCircuit f) fullInterpretation F tw pIn bKey)
        (grr3Perm (toCircuit f) fullInterpretation F tw pIn bKey)
        (BitString.ofList f.1.n x) w := by
    rw [h_eq]
    exact evalStep_activeLabel (toCircuit f) fullInterpretation F tw
      (grr3Key (toCircuit f) fullInterpretation F tw pIn bKey)
      (grr3Perm (toCircuit f) fullInterpretation F tw pIn bKey) (BitString.ofList f.1.n x)
  have hev := evaluate_eq_of_evalStep (toCircuit f).isOrdered_topology F tw (expandTable tbl) X _
    hact
  have hrun := decode_Garbled3_run (toCircuit f) fullInterpretation F tw pIn bKey dCoin
    (BitString.ofList f.1.n x)
  rw [gb_eq_encodeGarbled3]
  simp only [scheme, encodeGarbled3, garble3With]
  have hm_pos : 0 < f.1.m := f.2.one_le_m
  rw [projectiveEncode_labelBits (n := f.1.n) _ hx,
    evalWord_encodeFn3 family k f _ _ X _ hact, decodeWord_ofFn_bits hm_pos]
  congr 1
  have hev' : evaluate (toCircuit f).topology F tw
      (expandTable (garble3Table (toCircuit f) fullInterpretation F tw pIn bKey))
      (encode (inputEncoding (grr3Key (toCircuit f) fullInterpretation F tw pIn bKey)
        (grr3Perm (toCircuit f) fullInterpretation F tw pIn bKey)) (BitString.ofList f.1.n x)) =
      activeLabel (toCircuit f) fullInterpretation
        (grr3Key (toCircuit f) fullInterpretation F tw pIn bKey)
        (grr3Perm (toCircuit f) fullInterpretation F tw pIn bKey)
        (BitString.ofList f.1.n x) ∘ (toCircuit f).topology.outputs := hev
  have hout : ∀ o : Fin f.1.m,
      (((activeLabel (toCircuit f) fullInterpretation
        (grr3Key (toCircuit f) fullInterpretation F tw pIn bKey)
        (grr3Perm (toCircuit f) fullInterpretation F tw pIn bKey)
        (BitString.ofList f.1.n x) ((toCircuit f).outputs o)).2 ^^
        (grr3Perm (toCircuit f) fullInterpretation F tw pIn bKey ((toCircuit f).outputs o) +
          decCoinOf f.1.n f.1.m coins o)) ^^ decCoinOf f.1.n f.1.m coins o) =
      (toCircuit f).eval fullInterpretation (BitString.ofList f.1.n x) o := by
    intro o
    have h := congrFun hrun o
    dsimp only [Garbled3.run, Garbled.run, decode, Garbled3.toGarbled, garbleWith,
      garble3With, outputDecoding] at h
    rw [hev'] at h
    dsimp only [Function.comp_def, dCoin] at h
    rw [← h]
    simp only [Bool.add_eq_xor]
    change (((activeLabel (toCircuit f) fullInterpretation
          (grr3Key (toCircuit f) fullInterpretation F tw pIn bKey)
          (grr3Perm (toCircuit f) fullInterpretation F tw pIn bKey)
          (BitString.ofList f.1.n x) ((toCircuit f).outputs o)).2 ^^
          (grr3Perm (toCircuit f) fullInterpretation F tw pIn bKey ((toCircuit f).outputs o) ^^
            decCoinOf f.1.n f.1.m coins o)) ^^ decCoinOf f.1.n f.1.m coins o) =
      (((activeLabel (toCircuit f) fullInterpretation
          (grr3Key (toCircuit f) fullInterpretation F tw pIn bKey)
          (grr3Perm (toCircuit f) fullInterpretation F tw pIn bKey)
          (BitString.ofList f.1.n x) ((toCircuit f).outputs o)).2 ^^
          decCoinOf f.1.n f.1.m coins o) ^^
        (grr3Perm (toCircuit f) fullInterpretation F tw pIn bKey ((toCircuit f).outputs o) ^^
          decCoinOf f.1.n f.1.m coins o))
    cases (activeLabel (toCircuit f) fullInterpretation
      (grr3Key (toCircuit f) fullInterpretation F tw pIn bKey)
      (grr3Perm (toCircuit f) fullInterpretation F tw pIn bKey)
      (BitString.ofList f.1.n x) ((toCircuit f).outputs o)).2 <;>
      cases grr3Perm (toCircuit f) fullInterpretation F tw pIn bKey ((toCircuit f).outputs o) <;>
      cases decCoinOf f.1.n f.1.m coins o <;>
      rfl
  rw [show (List.ofFn fun o => _ ^^ decCoinOf f.1.n f.1.m coins o) =
      List.ofFn ((toCircuit f).eval fullInterpretation (BitString.ofList f.1.n x)) from
    congrArg List.ofFn (funext hout)]
  rw [eval_toCircuit, BitString.ofFn_ofList (n := f.1.n) hx]

/-- **GRR3 garbling is a valid garbling scheme**: length condition, non-degeneracy, and
correctness hold unconditionally for every PRF word family `family`. -/
theorem scheme_isValid : (scheme family).IsValid :=
  ⟨scheme_lengthCondition family, scheme_nonDegenerate family, scheme_correct family⟩

/-- **GRR3 garbling is well typed**: `ev` outputs `f.m` bits and every successful `decode` outputs
`f.m` bits. -/
theorem scheme_wellTyped : (scheme family).WellTyped := by
  refine ⟨fun f x hx => ?_, fun k _ f g hg Y y hy => ?_⟩
  · have h := eval_toCircuit f (BitString.ofList f.1.n x)
    rw [BitString.ofFn_ofList (n := f.1.n) hx] at h
    dsimp only [scheme]
    rw [← h]
    exact List.length_ofFn
  · obtain ⟨coins, -, rfl⟩ := (scheme family).mem_support_eval_garble_iff.mp hg
    simp only [scheme, decodeWord] at hy ⊢
    split_ifs at hy with hdiv
    · simp only [Option.mem_def, Option.some.injEq] at hy
      rw [← hy, List.length_map, List.length_range, length_decInfoWord]
    · simp at hy

private lemma flatten_map_range_three {α : Type*} (f : ℕ → List α) :
    ((List.range 3).map f).flatten = f 0 ++ f 1 ++ f 2 := by
  simp [List.range_succ]

private lemma length_gateStep_enc_le (k n m q : ℕ) (coins : List Bool) (a b : ℕ) (t : List Bool)
    (acc : List (List Bool) × List Bool) (g : ℕ) :
    (encPair (encList encBits) encBits (gateStep family k n m q coins a b t acc g)).length ≤
      (encPair (encList encBits) encBits acc).length +
        (2 * (4 * k + 7) + (2 * wireWidth n q + 3 * (k + 2))) := by
  have hst : (encList encBits (gateStep family k n m q coins a b t acc g).1).length =
      (encList encBits acc.1).length + (2 * (2 * k + 3) + 1) := by
    have hlen : ((gateStep family k n m q coins a b t acc g).1.getD acc.1.length []).length =
        2 * k + 3 :=
      length_gateStep_stOut family k n m q coins a b t acc g
    have hpop : ∃ stOut, stOut.length = 2 * k + 3 ∧
        (gateStep family k n m q coins a b t acc g).1 = acc.1 ++ [stOut] := by
      refine ⟨_, hlen, ?_⟩
      simp only [gateStep, List.getD_eq_getElem?_getD, List.getElem?_concat_length,
        Option.getD_some]
    rcases hpop with ⟨stOut, hstOut, heq⟩
    rw [heq, length_encList, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, encBits_apply, hstOut, ← length_encList]
    omega
  have hbody := length_gateStep_body_diff family k n m q coins a b t acc g
  simp only [length_encPair, encBits_apply]
  rw [hst, hbody]
  omega

private def fnWordRaw (k n m : ℕ) (gates : List (ℕ × ℕ × List Bool)) (coins : List Bool) :
    List Bool :=
  let res := (List.range gates.length).foldl
    (fun acc g =>
      let entry := gates.getD g (0, 0, [])
      gateStep family k n m gates.length coins entry.1 entry.2.1 entry.2.2 acc g)
    (initWireStates k n m coins, [])
  let outFlips := (List.range m).map fun o =>
    (res.1.getD (n + gates.length - m + o) []).getD 0 false ^^ permOf coins (n + o)
  encFn ((k, n, m, gates.length), res.2 ++ outFlips)

private theorem fnWord_eq_fnWordRaw (k : ℕ) (f : ConventionalCircuit) (coins : List Bool) :
    fnWord family k f coins = fnWordRaw family k f.n f.m f.gateList coins := by
  have hfold : ∀ c ≤ f.q,
      (List.range c).foldl
        (fun acc g =>
          if h : g < f.q then
            let gf : Fin f.q := ⟨g, h⟩
            gateStep family k f.n f.m f.q coins (f.A gf) (f.B gf)
              [f.G gf false false, f.G gf false true, f.G gf true false, f.G gf true true] acc g
          else acc)
        (initWireStates k f.n f.m coins, []) =
      (List.range c).foldl
        (fun acc g =>
          let entry := f.gateList.getD g (0, 0, [])
          gateStep family k f.n f.m f.q coins entry.1 entry.2.1 entry.2.2 acc g)
        (initWireStates k f.n f.m coins, []) := by
    intro c hc
    induction c with
    | zero => rfl
    | succ c ih =>
      have hc' : c < f.q := by omega
      rw [List.range_succ, List.foldl_append, List.foldl_append, ih (by omega),
        List.foldl_cons, List.foldl_nil, List.foldl_cons, List.foldl_nil, dite_eq_left hc']
      have hgate : f.gateList.getD c (0, 0, []) = (f.A ⟨c, hc'⟩, f.B ⟨c, hc'⟩,
          [f.G ⟨c, hc'⟩ false false, f.G ⟨c, hc'⟩ false true, f.G ⟨c, hc'⟩ true false,
            f.G ⟨c, hc'⟩ true true]) := by
        simp [ConventionalCircuit.gateList, List.getD_eq_getElem?_getD, hc']
      rw [hgate]
  dsimp only [fnWord, fnWordRaw]
  rw [hfold f.q le_rfl, ConventionalCircuit.length_gateList]

private lemma length_evalGate_le (k w : ℕ) (body : List Bool) (labels : List (List Bool))
    (g : ℕ) : (encList encBits (evalGate family k w body labels g)).length ≤
      (encList encBits labels).length + (2 * (k + 2) + 1) := by
  simp only [evalGate, length_encList, List.map_append, List.sum_append, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, encBits_apply]
  let gate := BitString.listRow (2 * w + 3 * (k + 2)) g body
  let la := labels.getD (BitString.boundedBinaryValue labels.length (gate.take w).reverse - 1) []
  let lb := labels.getD
    (BitString.boundedBinaryValue labels.length ((gate.drop w).take w).reverse - 1) []
  let i := (if la.getD (k + 1) false then 2 else 0) + (if lb.getD (k + 1) false then 1 else 0)
  have hcip : (if i = 0 then List.replicate (k + 2) false
      else BitString.listRow (k + 2) (i - 1) (gate.drop (2 * w))).length = k + 2 := by
    split_ifs
    · exact List.length_replicate
    · exact BitString.length_listRow (k + 2) (i - 1) (gate.drop (2 * w))
  have hzip : (List.zipWith xor (if i = 0 then List.replicate (k + 2) false
        else BitString.listRow (k + 2) (i - 1) (gate.drop (2 * w)))
      (List.zipWith xor (labelWord family k (la.take (k + 1)) (tweak k g i 0))
        (labelWord family k (lb.take (k + 1)) (tweak k g i 1)))).length = k + 2 := by
    rw [List.length_zipWith, hcip, List.length_zipWith, length_labelWord, length_labelWord]
    omega
  change (List.map (fun a => 2 * a.length + 1) labels).sum + (2 * _ + 1 + 0) ≤ _
  rw [hzip]
  omega

private def evalBodyRaw (k n m q : ℕ) (body X : List Bool) : List Bool :=
  let labels := (List.range q).foldl (evalGate family k (wireWidth n q) body)
    (BitString.listRows n (k + 2) X)
  let outFlips := body.drop (q * (2 * wireWidth n q + 3 * (k + 2)))
  (List.range m).map fun o =>
    (labels.getD (n + q - m + o) []).getD (k + 1) false ^^ outFlips.getD o false

/-! ### Strict PPT efficiency -/

section Efficiency

variable {family}
  (hf : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
    (encPair encBits encBits) encBits)

attribute [local fun_prop] labelWord_polyTime tweak_polyTime wireWidth_polyTime permOf_polyTime
  keyOf_polyTime labelOf_polyTime

private theorem initWireStates_polyTime :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ × List Bool) =>
        initWireStates p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encUnary encUnary) (encPair encUnary encBits)) (encList encBits) := by
  polytime [initWireStates]

include hf in
private theorem gateRow_comp_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {k g j : γ → ℕ} {pA pB pOut : γ → Bool}
    {kA0 kA1 kB0 kB1 kOut0 kOut1 t : γ → List Bool}
    (hk : ComputableInPolyTime k encIn encUnary)
    (hpA : ComputableInPolyTime pA encIn encBool)
    (hpB : ComputableInPolyTime pB encIn encBool)
    (hpOut : ComputableInPolyTime pOut encIn encBool)
    (hkA0 : ComputableInPolyTime kA0 encIn encBits)
    (hkA1 : ComputableInPolyTime kA1 encIn encBits)
    (hkB0 : ComputableInPolyTime kB0 encIn encBits)
    (hkB1 : ComputableInPolyTime kB1 encIn encBits)
    (hkOut0 : ComputableInPolyTime kOut0 encIn encBits)
    (hkOut1 : ComputableInPolyTime kOut1 encIn encBits)
    (ht : ComputableInPolyTime t encIn encBits)
    (hg : ComputableInPolyTime g encIn encUnary)
    (hj : ComputableInPolyTime j encIn encUnary) :
    ComputableInPolyTime (fun x =>
        gateRow family (k x) (pA x) (pB x) (pOut x) (kA0 x) (kA1 x) (kB0 x) (kB1 x)
          (kOut0 x) (kOut1 x) (t x) (g x) (j x))
      encIn encBits := by
  have hraw : ComputableInPolyTime (fun p :
        ((ℕ × Bool) × (Bool × Bool)) ×
        (((List Bool × List Bool) × (List Bool × List Bool)) ×
          ((List Bool × List Bool) × (List Bool × ℕ × ℕ))) =>
        let hd := p.1
        let dt := p.2
        let ks := dt.1
        let ks2 := dt.2
        let tg := ks2.2.2
        gateRow family hd.1.1 hd.1.2 hd.2.1 hd.2.2
          ks.1.1 ks.1.2 ks.2.1 ks.2.2 ks2.1.1 ks2.1.2 ks2.2.1 tg.1 tg.2)
      (encPair (encPair (encPair encUnary encBool) (encPair encBool encBool))
        (encPair
          (encPair (encPair encBits encBits) (encPair encBits encBits))
          (encPair (encPair encBits encBits) (encPair encBits (encPair encUnary encUnary)))))
      encBits := by
    polytime [gateRow]
  exact hraw.comp (((hk.prod hpA).prod (hpB.prod hpOut)).prod
    (((hkA0.prod hkA1).prod (hkB0.prod hkB1)).prod
      ((hkOut0.prod hkOut1).prod (ht.prod (hg.prod hj)))))

include hf in
private theorem gateStep_comp_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {k n m q a b g : γ → ℕ} {coins t : γ → List Bool} {acc : γ → List (List Bool) × List Bool}
    (hk : ComputableInPolyTime k encIn encUnary) (hn : ComputableInPolyTime n encIn encUnary)
    (hm : ComputableInPolyTime m encIn encUnary) (hq : ComputableInPolyTime q encIn encUnary)
    (hcoins : ComputableInPolyTime coins encIn encBits)
    (ha : ComputableInPolyTime a encIn encNat) (hb : ComputableInPolyTime b encIn encNat)
    (ht : ComputableInPolyTime t encIn encBits)
    (hacc : ComputableInPolyTime acc encIn (encPair (encList encBits) encBits))
    (hg : ComputableInPolyTime g encIn encUnary) :
    ComputableInPolyTime (fun x =>
        gateStep family (k x) (n x) (m x) (q x) (coins x) (a x) (b x) (t x) (acc x) (g x))
      encIn (encPair (encList encBits) encBits) := by
  let stA : γ → List Bool := fun x => (acc x).1.getD (min ((acc x).1.length + 1) (a x) - 1) []
  let stB : γ → List Bool := fun x => (acc x).1.getD (min ((acc x).1.length + 1) (b x) - 1) []
  let pA : γ → Bool := fun x => (stA x).getD 0 false
  let pB : γ → Bool := fun x => (stB x).getD 0 false
  let kA0 : γ → List Bool := fun x => ((stA x).drop 1).take (k x + 1)
  let kA1 : γ → List Bool := fun x => ((stA x).drop (k x + 2)).take (k x + 1)
  let kB0 : γ → List Bool := fun x => ((stB x).drop 1).take (k x + 1)
  let kB1 : γ → List Bool := fun x => ((stB x).drop (k x + 2)).take (k x + 1)
  let mask00 : γ → List Bool := fun x =>
    List.zipWith xor (labelWord family (k x) (kA0 x) (tweak (k x) (g x) 0 0))
      (labelWord family (k x) (kB0 x) (tweak (k x) (g x) 0 1))
  let c00 : γ → Bool := fun x => (mask00 x).getD (k x + 1) false
  let k00 : γ → List Bool := fun x => (mask00 x).take (k x + 1)
  let b00 : γ → Bool := fun x =>
    (t x).getD ((if pA x then 2 else 0) + (if pB x then 1 else 0)) false
  let pOut : γ → Bool := fun x => c00 x ^^ b00 x
  let kBase : γ → List Bool := fun x => keyOf (k x) (n x + m x) (coins x) (n x + g x) true
  let kOut0 : γ → List Bool := fun x => if !c00 x then k00 x else kBase x
  let kOut1 : γ → List Bool := fun x => if c00 x then k00 x else kBase x
  let stOut : γ → List Bool := fun x => [pOut x] ++ kOut0 x ++ kOut1 x
  let rows : γ → List Bool := fun x =>
    ((List.range 3).map (gateRow family (k x) (pA x) (pB x) (pOut x)
      (kA0 x) (kA1 x) (kB0 x) (kB1 x) (kOut0 x) (kOut1 x) (t x) (g x))).flatten
  let block : γ → List Bool := fun x =>
    BitString.lowBits (wireWidth (n x) (q x)) (a x) ++
      BitString.lowBits (wireWidth (n x) (q x)) (b x) ++ rows x
  have hstates : ComputableInPolyTime (fun x => (acc x).1) encIn (encList encBits) := hacc.fst'
  have hbody : ComputableInPolyTime (fun x => (acc x).2) encIn encBits := hacc.snd'
  have hminRaw : ComputableInPolyTime (fun p : ℕ × ℕ => min (p.1 + 1) p.2 - 1)
      (encPair encUnary encNat) encUnary := by polytime
  have hcap : ComputableInPolyTime (fun x => (acc x).1.length) encIn encUnary :=
    (ComputableInPolyTime.length_list _).comp hstates
  have hstA : ComputableInPolyTime stA encIn encBits :=
    ComputableInPolyTime.listGetDWithInput hstates (hminRaw.comp (hcap.prod ha)) []
  have hstB : ComputableInPolyTime stB encIn encBits :=
    ComputableInPolyTime.listGetDWithInput hstates (hminRaw.comp (hcap.prod hb)) []
  have hget0 : ComputableInPolyTime (fun l : List Bool => l.getD 0 false) encBits encBool := by
    polytime
  have hpA : ComputableInPolyTime pA encIn encBool := hget0.comp hstA
  have hpB : ComputableInPolyTime pB encIn encBool := hget0.comp hstB
  have hdropTake1 : ComputableInPolyTime (fun p : List Bool × ℕ => (p.1.drop 1).take (p.2 + 1))
      (encPair encBits encUnary) encBits := by polytime
  have hdropTake2 : ComputableInPolyTime (fun p : List Bool × ℕ =>
      (p.1.drop (p.2 + 2)).take (p.2 + 1)) (encPair encBits encUnary) encBits := by polytime
  have hkA0 : ComputableInPolyTime kA0 encIn encBits := hdropTake1.comp (hstA.prod hk)
  have hkA1 : ComputableInPolyTime kA1 encIn encBits := hdropTake2.comp (hstA.prod hk)
  have hkB0 : ComputableInPolyTime kB0 encIn encBits := hdropTake1.comp (hstB.prod hk)
  have hkB1 : ComputableInPolyTime kB1 encIn encBits := hdropTake2.comp (hstB.prod hk)
  have hmask00 : ComputableInPolyTime mask00 encIn encBits := by
    have hraw : ComputableInPolyTime (fun p : (ℕ × ℕ) × (List Bool × List Bool) =>
        List.zipWith xor (labelWord family p.1.1 p.2.1 (tweak p.1.1 p.1.2 0 0))
          (labelWord family p.1.1 p.2.2 (tweak p.1.1 p.1.2 0 1)))
        (encPair (encPair encUnary encUnary) (encPair encBits encBits)) encBits := by
      polytime
    exact hraw.comp ((hk.prod hg).prod (hkA0.prod hkB0))
  have hc00 : ComputableInPolyTime c00 encIn encBool :=
    (by polytime : ComputableInPolyTime (fun p : List Bool × ℕ => p.1.getD (p.2 + 1) false)
      (encPair encBits encUnary) encBool).comp (hmask00.prod hk)
  have hk00 : ComputableInPolyTime k00 encIn encBits :=
    (by polytime : ComputableInPolyTime (fun p : List Bool × ℕ => p.1.take (p.2 + 1))
      (encPair encBits encUnary) encBits).comp (hmask00.prod hk)
  have hpOut : ComputableInPolyTime pOut encIn encBool :=
    (by polytime : ComputableInPolyTime (fun p : (Bool × List Bool) × (Bool × Bool) =>
      p.1.1 ^^ p.1.2.getD ((if p.2.1 then 2 else 0) + (if p.2.2 then 1 else 0)) false)
      (encPair (encPair encBool encBits) (encPair encBool encBool)) encBool).comp
      ((hc00.prod ht).prod (hpA.prod hpB))
  have hkBase : ComputableInPolyTime kBase encIn encBits := by
    have hraw : ComputableInPolyTime (fun p : (ℕ × ℕ) × (List Bool × ℕ) =>
        keyOf p.1.1 p.1.2 p.2.1 p.2.2 true)
        (encPair (encPair encUnary encUnary) (encPair encBits encUnary)) encBits := by polytime
    have hadd : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 + p.2)
        (encPair encUnary encUnary) encUnary := by polytime
    exact hraw.comp ((hk.prod (hadd.comp (hn.prod hm))).prod (hcoins.prod (hadd.comp (hn.prod hg))))
  have hkOut0 : ComputableInPolyTime kOut0 encIn encBits :=
    (by polytime : ComputableInPolyTime (fun p : Bool × (List Bool × List Bool) =>
      if !p.1 then p.2.1 else p.2.2)
      (encPair encBool (encPair encBits encBits)) encBits).comp (hc00.prod (hk00.prod hkBase))
  have hkOut1 : ComputableInPolyTime kOut1 encIn encBits :=
    (by polytime : ComputableInPolyTime (fun p : Bool × (List Bool × List Bool) =>
      if p.1 then p.2.1 else p.2.2)
      (encPair encBool (encPair encBits encBits)) encBits).comp (hc00.prod (hk00.prod hkBase))
  have hstOut : ComputableInPolyTime stOut encIn encBits :=
    (by polytime : ComputableInPolyTime (fun p : Bool × (List Bool × List Bool) =>
      [p.1] ++ p.2.1 ++ p.2.2)
      (encPair encBool (encPair encBits encBits)) encBits).comp (hpOut.prod (hkOut0.prod hkOut1))
  have hstates' : ComputableInPolyTime (fun x => (acc x).1 ++ [stOut x]) encIn
      (encList encBits) :=
    (by polytime : ComputableInPolyTime (fun p : List (List Bool) × List Bool =>
      p.1 ++ [p.2]) (encPair (encList encBits) encBits) (encList encBits)).comp
      (hstates.prod hstOut)
  have hrow0 := gateRow_comp_polyTime hf hk hpA hpB hpOut hkA0 hkA1 hkB0 hkB1 hkOut0 hkOut1 ht hg
    (ComputableInPolyTime.const 0)
  have hrow1 := gateRow_comp_polyTime hf hk hpA hpB hpOut hkA0 hkA1 hkB0 hkB1 hkOut0 hkOut1 ht hg
    (ComputableInPolyTime.const 1)
  have hrow2 := gateRow_comp_polyTime hf hk hpA hpB hpOut hkA0 hkA1 hkB0 hkB1 hkOut0 hkOut1 ht hg
    (ComputableInPolyTime.const 2)
  have hrows : ComputableInPolyTime rows encIn encBits := by
    have hraw : ComputableInPolyTime (fun p : List Bool × (List Bool × List Bool) =>
        p.1 ++ p.2.1 ++ p.2.2) (encPair encBits (encPair encBits encBits)) encBits := by
      polytime
    have heq : rows = (fun p : List Bool × (List Bool × List Bool) =>
        p.1 ++ p.2.1 ++ p.2.2) ∘ (fun x =>
          (gateRow family (k x) (pA x) (pB x) (pOut x) (kA0 x) (kA1 x) (kB0 x) (kB1 x)
            (kOut0 x) (kOut1 x) (t x) (g x) 0,
           (gateRow family (k x) (pA x) (pB x) (pOut x) (kA0 x) (kA1 x) (kB0 x) (kB1 x)
            (kOut0 x) (kOut1 x) (t x) (g x) 1,
            gateRow family (k x) (pA x) (pB x) (pOut x) (kA0 x) (kA1 x) (kB0 x) (kB1 x)
            (kOut0 x) (kOut1 x) (t x) (g x) 2))) :=
      funext fun x => flatten_map_range_three _
    rw [heq]
    exact hraw.comp (hrow0.prod (hrow1.prod hrow2))
  have hblk : ComputableInPolyTime (fun x =>
      BitString.lowBits (wireWidth (n x) (q x)) (a x) ++
        BitString.lowBits (wireWidth (n x) (q x)) (b x)) encIn encBits := by
    have hraw : ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ) =>
        BitString.lowBits (wireWidth p.1.1 p.1.2) p.2.1 ++
          BitString.lowBits (wireWidth p.1.1 p.1.2) p.2.2)
        (encPair (encPair encUnary encUnary) (encPair encNat encNat)) encBits := by
      polytime
    exact hraw.comp ((hn.prod hq).prod (ha.prod hb))
  have hbody' : ComputableInPolyTime (fun x => (acc x).2 ++ block x) encIn encBits :=
    (by polytime : ComputableInPolyTime (fun p : List Bool × (List Bool × List Bool) =>
      p.1 ++ (p.2.1 ++ p.2.2)) (encPair encBits (encPair encBits encBits)) encBits).comp
      (hbody.prod (hblk.prod hrows))
  exact hstates'.prod hbody'

private theorem outFlips_fn_polyTime :
    ComputableInPolyTime (fun p : (List (List Bool) × List Bool) × (ℕ × ℕ × ℕ) =>
        let st := p.1.1
        let coins := p.1.2
        let n := p.2.1
        let m := p.2.2.1
        let q := p.2.2.2
        (List.range m).map fun o =>
          (st.getD (n + q - m + o) []).getD 0 false ^^ permOf coins (n + o))
      (encPair (encPair (encList encBits) encBits)
        (encPair encUnary (encPair encUnary encUnary))) encBits := by
  polytime

private theorem growth_fn_polyTime :
    ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) =>
        2 * (4 * p.1 + 7) + (2 * wireWidth p.2.1 p.2.2 + 3 * (p.1 + 2)))
      (encPair encUnary (encPair encUnary encUnary)) encUnary := by
  polytime

private abbrev encFnRawIn :
    ((ℕ × List Bool) × (ℕ × ℕ × List (ℕ × ℕ × List Bool))) ↪ List Bool :=
  encPair (encPair encUnary encBits) encCircuitData

private abbrev encFnPar :
    ((ℕ × ℕ) × (ℕ × ℕ)) × (List Bool × List (ℕ × ℕ × List Bool)) ↪ List Bool :=
  encPair (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))
    (encPair encBits (encList (encPair encNat (encPair encNat encBits))))

include hf in
private theorem fnWordRaw_polyTime :
    ComputableInPolyTime (fun x : (ℕ × List Bool) × (ℕ × ℕ × List (ℕ × ℕ × List Bool)) =>
        fnWordRaw family x.1.1 x.2.1 x.2.2.1 x.2.2.2 x.1.2)
      encFnRawIn encBits := by
  have hx1 := ComputableInPolyTime.fst (encPair encUnary encBits) encCircuitData
  have hx2 := ComputableInPolyTime.snd (encPair encUnary encBits) encCircuitData
  have hk := hx1.fst'
  have hcoins := hx1.snd'
  have hn := hx2.fst'
  have hm := hx2.snd'.fst'
  have hgates := hx2.snd'.snd'
  have hq : ComputableInPolyTime
      (fun x : (ℕ × List Bool) × (ℕ × ℕ × List (ℕ × ℕ × List Bool)) => x.2.2.2.length)
      encFnRawIn encUnary :=
    (ComputableInPolyTime.length_list _).comp hgates
  let par := fun x : (ℕ × List Bool) × (ℕ × ℕ × List (ℕ × ℕ × List Bool)) =>
    (((x.1.1, x.2.1), (x.2.2.1, x.2.2.2.length)), (x.1.2, x.2.2.2))
  have hpar : ComputableInPolyTime par encFnRawIn encFnPar :=
    ((hk.prod hn).prod (hm.prod hq)).prod (hcoins.prod hgates)
  have hstep : ComputableInPolyTime (fun q :
        ((((ℕ × ℕ) × (ℕ × ℕ)) × (List Bool × List (ℕ × ℕ × List Bool))) ×
          (List (List Bool) × List Bool)) × ℕ =>
        let a := q.1
        let p := a.1
        let h1 := p.1
        let h2 := p.2
        let entry := h2.2.getD q.2 (0, 0, [])
        gateStep family h1.1.1 h1.1.2 h1.2.1 h1.2.2 h2.1 entry.1 entry.2.1 entry.2.2 a.2 q.2)
      (encPair (encPair encFnPar (encPair (encList encBits) encBits)) encUnary)
      (encPair (encList encBits) encBits) := by
    have ha := ComputableInPolyTime.fst (encPair encFnPar (encPair (encList encBits) encBits))
      encUnary
    have hp := ha.fst'
    have hacc := ha.snd'
    have hgi := ComputableInPolyTime.snd (encPair encFnPar (encPair (encList encBits) encBits))
      encUnary
    have h1 := hp.fst'
    have h2 := hp.snd'
    have h11 := h1.fst'
    have h12 := h1.snd'
    have hentry := ComputableInPolyTime.listGetDWithInput h2.snd' hgi (0, 0, [])
    exact gateStep_comp_polyTime hf h11.fst' h11.snd' h12.fst' h12.snd' h2.fst'
      hentry.fst' hentry.snd'.fst' hentry.snd'.snd' hacc hgi
  have hinit : ComputableInPolyTime
      (fun x : (ℕ × List Bool) × (ℕ × ℕ × List (ℕ × ℕ × List Bool)) =>
        (initWireStates x.1.1 x.2.1 x.2.2.1 x.1.2, ([] : List Bool)))
      encFnRawIn (encPair (encList encBits) encBits) :=
    (initWireStates_polyTime.comp ((hk.prod hn).prod (hm.prod hcoins))).prod
      (ComputableInPolyTime.const [])
  have hfold := ComputableInPolyTime.foldlWith_of_bounded_growth
    (encP := encFnPar) (encL := encList encUnary)
    (encB := encPair (encList encBits) encBits) (encA := encUnary) (encIn := encFnRawIn)
    (step := fun p acc g =>
      let h1 := p.1
      let h2 := p.2
      let entry := h2.2.getD g (0, 0, [])
      gateStep family h1.1.1 h1.1.2 h1.2.1 h1.2.2 h2.1 entry.1 entry.2.1 entry.2.2 acc g)
    (par := par)
    (list := fun x => List.range x.2.2.2.length)
    (init := fun x => (initWireStates x.1.1 x.2.1 x.2.2.1 x.1.2, []))
    hpar (ComputableInPolyTime.range.comp hq) hinit hstep
    (growth := fun x =>
      2 * (4 * x.1.1 + 7) + (2 * wireWidth x.2.1 x.2.2.2.length + 3 * (x.1.1 + 2)))
    (by
      have hgPoly := growth_fn_polyTime.comp (hk.prod (hn.prod hq))
      exact hgPoly.polyBounded_length.mono fun x => by
        dsimp only [Function.comp_def]
        rw [encUnary_apply, List.length_replicate])
    (fun x acc g _ => length_gateStep_enc_le family x.1.1 x.2.1 x.2.2.1 x.2.2.2.length
      x.1.2 _ _ _ acc g)
  have houtFlips := outFlips_fn_polyTime.comp ((hfold.fst'.prod hcoins).prod (hn.prod (hm.prod hq)))
  have hhead : ComputableInPolyTime
      (fun x : (ℕ × List Bool) × (ℕ × ℕ × List (ℕ × ℕ × List Bool)) =>
        (x.1.1, x.2.1, x.2.2.1, x.2.2.2.length)) encFnRawIn encHeader :=
    hk.prod (hn.prod (hm.prod hq))
  have henc : ComputableInPolyTime (fun y : (ℕ × ℕ × ℕ × ℕ) × List Bool => encFn y) encFn
      encBits := .of_eq fun _ => rfl
  exact henc.comp (hhead.prod (ComputableInPolyTime.bitsAppend hfold.snd' houtFlips))

private abbrev encGbInput : (ℕ × ValidCircuit × List Bool) ↪ List Bool :=
  encPair encUnary (encPair encValidCircuit encBits)

include hf in
private theorem fnWord_polyTime :
    ComputableInPolyTime (fun x : ℕ × ValidCircuit × List Bool => fnWord family x.1 x.2.1.1 x.2.2)
      encGbInput encBits := by
  have hk : ComputableInPolyTime (fun x : ℕ × ValidCircuit × List Bool => x.1)
      encGbInput encUnary := ComputableInPolyTime.fst _ _
  have hcoins : ComputableInPolyTime (fun x : ℕ × ValidCircuit × List Bool => x.2.2)
      encGbInput encBits := (ComputableInPolyTime.snd _ _).snd'
  have hdata : ComputableInPolyTime (fun x : ℕ × ValidCircuit × List Bool =>
      (x.2.1.1.n, x.2.1.1.m, x.2.1.1.gateList)) encGbInput encCircuitData :=
    circuitData_polyTime.comp (ComputableInPolyTime.snd _ _).fst'
  have heq : (fun x : ℕ × ValidCircuit × List Bool => fnWord family x.1 x.2.1.1 x.2.2) =
      (fun x : (ℕ × List Bool) × (ℕ × ℕ × List (ℕ × ℕ × List Bool)) =>
        fnWordRaw family x.1.1 x.2.1 x.2.2.1 x.2.2.2 x.1.2) ∘
        (fun x => ((x.1, x.2.2), (x.2.1.1.n, x.2.1.1.m, x.2.1.1.gateList))) :=
    funext fun x => fnWord_eq_fnWordRaw family x.1 x.2.1.1 x.2.2
  rw [heq]
  exact (fnWordRaw_polyTime hf).comp ((hk.prod hcoins).prod hdata)

private theorem encInfoWord_polyTime :
    ComputableInPolyTime (fun x : ℕ × ValidCircuit × List Bool =>
        encInfoWord x.1 x.2.1.1 x.2.2) encGbInput encBits := by
  have hd : ComputableInPolyTime (fun x : ℕ × ValidCircuit × List Bool =>
      (x.2.1.1.n, x.2.1.1.m, x.2.1.1.gateList)) encGbInput encCircuitData :=
    circuitData_polyTime.comp (ComputableInPolyTime.snd _ _).fst'
  have hk := ComputableInPolyTime.fst encUnary (encPair encValidCircuit encBits)
  have hcoins := (ComputableInPolyTime.snd encUnary (encPair encValidCircuit encBits)).snd'
  have hn := hd.fst'
  have hm := hd.snd'.fst'
  have hrange : ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ × List Bool) =>
      ((List.range (2 * p.1.2)).map fun j =>
        labelOf p.1.1 (p.1.2 + p.2.1) p.2.2 (j / 2)
          (j.testBit 0 ^^ permOf p.2.2 (j / 2))).flatten)
      (encPair (encPair encUnary encUnary) (encPair encUnary encBits)) encBits := by
    polytime
  have heq : (fun x : ℕ × ValidCircuit × List Bool => encInfoWord x.1 x.2.1.1 x.2.2) =
      fun x => ((List.range (2 * x.2.1.1.n)).map fun j =>
        labelOf x.1 (x.2.1.1.n + x.2.1.1.m) x.2.2 (j / 2)
          (j.testBit 0 ^^ permOf x.2.2 (j / 2))).flatten := by
    funext x
    simp [encInfoWord, List.map_range_eq_ofFn]
  rw [heq]
  exact hrange.comp ((hk.prod hn).prod (hm.prod hcoins))

private theorem decInfoWord_polyTime :
    ComputableInPolyTime (fun x : ℕ × ValidCircuit × List Bool => decInfoWord x.2.1.1 x.2.2)
      encGbInput encBits := by
  have hd : ComputableInPolyTime (fun x : ℕ × ValidCircuit × List Bool =>
      (x.2.1.1.n, x.2.1.1.m, x.2.1.1.gateList)) encGbInput encCircuitData :=
    circuitData_polyTime.comp (ComputableInPolyTime.snd _ _).fst'
  have hn := hd.fst'
  have hm := hd.snd'.fst'
  have hcoins := (ComputableInPolyTime.snd encUnary (encPair encValidCircuit encBits)).snd'
  have hrange : ComputableInPolyTime (fun p : ℕ × (ℕ × List Bool) =>
      (List.range p.2.1).map fun o => permOf p.2.2 (p.1 + o))
      (encPair encUnary (encPair encUnary encBits)) encBits := by
    polytime
  have heq : (fun x : ℕ × ValidCircuit × List Bool => decInfoWord x.2.1.1 x.2.2) =
      fun x => (List.range x.2.1.1.m).map fun o => permOf x.2.2 (x.2.1.1.n + o) := by
    funext x
    simp [decInfoWord, List.map_range_eq_ofFn]
  rw [heq]
  exact hrange.comp (hn.prod (hm.prod hcoins))

include hf in
private theorem evalGate_step :
    ComputableInPolyTime (fun p : ((ℕ × (ℕ × List Bool)) × List (List Bool)) × ℕ =>
        let h := p.1.1
        evalGate family h.1 h.2.1 h.2.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary (encPair encUnary encBits)) (encList encBits)) encUnary)
      (encList encBits) := by
  polytime [evalGate]

private theorem outRead_polyTime :
    ComputableInPolyTime (fun p : (List (List Bool) × List Bool) × (ℕ × (ℕ × ℕ)) =>
        (List.range p.2.2.2).map fun o =>
          (p.1.1.getD (p.2.1 + o) []).getD p.2.2.1 false ^^ p.1.2.getD o false)
      (encPair (encPair (encList encBits) encBits)
        (encPair encUnary (encPair encUnary encUnary))) encBits := by
  polytime

private theorem listRows_raw_polyTime :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool => BitString.listRows p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encBits) (encList encBits) := by
  polytime [BitString.listRows, BitString.listRow]

include hf in
private theorem evalBodyRaw_polyTime :
    ComputableInPolyTime (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × (List Bool × List Bool) =>
        evalBodyRaw family p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2.1 p.2.2)
      (encPair (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))
        (encPair encBits encBits)) encBits := by
  have hp1 := ComputableInPolyTime.fst (encPair (encPair encUnary encUnary)
    (encPair encUnary encUnary)) (encPair encBits encBits)
  have hp2 := ComputableInPolyTime.snd (encPair (encPair encUnary encUnary)
    (encPair encUnary encUnary)) (encPair encBits encBits)
  have hk := hp1.fst'.fst'
  have hn := hp1.fst'.snd'
  have hm := hp1.snd'.fst'
  have hq := hp1.snd'.snd'
  have hbody := hp2.fst'
  have hX := hp2.snd'
  have hpar : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × (List Bool × List Bool) =>
        (p.1.1.1, wireWidth p.1.1.2 p.1.2.2, p.2.1))
      (encPair (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))
        (encPair encBits encBits)) (encPair encUnary (encPair encUnary encBits)) := by polytime
  have hlist : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × (List Bool × List Bool) => List.range p.1.2.2)
      (encPair (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))
        (encPair encBits encBits)) (encList encUnary) := by polytime
  have hk2 : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × (List Bool × List Bool) => p.1.1.1 + 2)
      (encPair (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))
        (encPair encBits encBits)) encUnary := by polytime
  have hinit : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × (List Bool × List Bool) =>
        BitString.listRows p.1.1.2 (p.1.1.1 + 2) p.2.2)
      (encPair (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))
        (encPair encBits encBits)) (encList encBits) := by
    have heq : (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × (List Bool × List Bool) =>
        BitString.listRows p.1.1.2 (p.1.1.1 + 2) p.2.2) =
        (fun q : (ℕ × ℕ) × List Bool => BitString.listRows q.1.1 q.1.2 q.2) ∘
          (fun p => ((p.1.1.2, p.1.1.1 + 2), p.2.2)) := rfl
    rw [heq]
    exact listRows_raw_polyTime.comp ((hn.prod hk2).prod hX)
  have hfold := ComputableInPolyTime.foldlWith_of_bounded_growth
    (encP := encPair encUnary (encPair encUnary encBits)) (encL := encList encUnary)
    (encB := encList encBits) (encA := encUnary)
    (encIn := encPair (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))
      (encPair encBits encBits))
    (step := fun par labels g => evalGate family par.1 par.2.1 par.2.2 labels g)
    hpar hlist hinit (evalGate_step hf)
    (growth := fun p => 2 * (p.1.1.1 + 2) + 1)
    (by
      have hgPoly : ComputableInPolyTime
          (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × (List Bool × List Bool) => 2 * (p.1.1.1 + 2) + 1)
          (encPair (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))
            (encPair encBits encBits)) encUnary := by polytime
      exact hgPoly.polyBounded_length.mono fun p => by rw [encUnary_apply, List.length_replicate])
    (fun p labels g _ => length_evalGate_le family _ _ _ _ _)
  have houtFlips : ComputableInPolyTime (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × (List Bool × List Bool) =>
      p.2.1.drop (p.1.2.2 * (2 * wireWidth p.1.1.2 p.1.2.2 + 3 * (p.1.1.1 + 2))))
      (encPair (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))
        (encPair encBits encBits)) encBits := by polytime
  have hbase : ComputableInPolyTime (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × (List Bool × List Bool) =>
      p.1.1.2 + p.1.2.2 - p.1.2.1)
      (encPair (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))
        (encPair encBits encBits)) encUnary := by polytime
  have hk1 : ComputableInPolyTime (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × (List Bool × List Bool) =>
      p.1.1.1 + 1)
      (encPair (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))
        (encPair encBits encBits)) encUnary := by polytime
  have hres := outRead_polyTime.comp ((hfold.prod houtFlips).prod (hbase.prod (hk1.prod hm)))
  have heq : (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × (List Bool × List Bool) =>
      evalBodyRaw family p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2.1 p.2.2) = _ :=
    funext fun _ => rfl
  rw [heq]
  exact hres

include hf in
private theorem evalWord_polyTime :
    ComputableInPolyTime (fun (F, X) => evalWord family F X) (encPair encBits encBits)
      encBits := by
  have hdec : ComputableInPolyTime (fun p : List Bool × List Bool => fnDecoder.decode p.1)
      (encPair encBits encBits) encFn :=
    fnDecoder.computableInPolyTime.comp (ComputableInPolyTime.fst _ _)
  have hhdr : ComputableInPolyTime (fun p : List Bool × List Bool =>
      let d := (fnDecoder.decode p.1).1
      ((d.1, d.2.1), (d.2.2.1, d.2.2.2)))
      (encPair encBits encBits)
      (encPair (encPair encUnary encUnary) (encPair encUnary encUnary)) := by
    have hd1 := hdec.fst'
    have hk := hd1.fst'
    have hrest := hd1.snd'
    have hn := hrest.fst'
    have hm := hrest.snd'.fst'
    have hq := hrest.snd'.snd'
    exact (hk.prod hn).prod (hm.prod hq)
  have hbodyX : ComputableInPolyTime (fun p : List Bool × List Bool =>
      ((fnDecoder.decode p.1).2, p.2))
      (encPair encBits encBits) (encPair encBits encBits) :=
    hdec.snd'.prod (ComputableInPolyTime.snd _ _)
  have heq : (fun (F, X) => evalWord family F X) =
      (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × (List Bool × List Bool) =>
        evalBodyRaw family p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2.1 p.2.2) ∘
        (fun p => (let d := (fnDecoder.decode p.1).1; ((d.1, d.2.1), (d.2.2.1, d.2.2.2)),
          ((fnDecoder.decode p.1).2, p.2))) :=
    funext fun ⟨_, _⟩ => rfl
  rw [heq]
  exact (evalBodyRaw_polyTime hf).comp (hhdr.prod hbodyX)

private theorem coins_polyTime :
    ComputableInPolyTime (fun (k, f) => (scheme family).coins k f)
      (encPair encUnary encValidCircuit) encUnary := by
  have hd : ComputableInPolyTime (fun x : ℕ × ValidCircuit =>
      (x.2.1.n, x.2.1.m, x.2.1.gateList)) (encPair encUnary encValidCircuit) encCircuitData :=
    circuitData_polyTime.comp (ComputableInPolyTime.snd _ _)
  have hk := ComputableInPolyTime.fst encUnary encValidCircuit
  have hn := hd.fst'
  have hm := hd.snd'.fst'
  have hq : ComputableInPolyTime (fun x : ℕ × ValidCircuit => x.2.1.q)
      (encPair encUnary encValidCircuit) encUnary := by
    simpa only [Function.comp_def, ConventionalCircuit.length_gateList] using
      (ComputableInPolyTime.length_list _).comp hd.snd'.snd'
  have hraw : ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ) =>
      p.1.2 + p.2.1 + (p.1.2 + p.2.2) * 2 * (p.1.1 + 1))
      (encPair (encPair encUnary encUnary) (encPair encUnary encUnary)) encUnary := by polytime
  have heq : (fun (k, f) => (scheme family).coins k f) =
      (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.1.2 + p.2.1 + (p.1.2 + p.2.2) * 2 * (p.1.1 + 1)) ∘
        (fun x => ((x.1, x.2.1.n), (x.2.1.m, x.2.1.q))) :=
    funext fun ⟨_, _⟩ => rfl
  rw [heq]
  exact hraw.comp ((hk.prod hn).prod (hm.prod hq))

include hf in
/-- **GRR3 garbling is efficient** whenever the word family `family` is computed in polynomial
time (`PseudorandomFunction.polyTime` provides `hf`). -/
theorem scheme_isEfficient : (scheme family).IsEfficient encValidCircuit where
  inLen := circuitData_polyTime.fst'
  outLen := circuitData_polyTime.snd'.fst'
  coins := coins_polyTime
  gb := Scheme.encGarbled_mk_polyTime (fnWord_polyTime hf) encInfoWord_polyTime decInfoWord_polyTime
  encode := projectiveEncode_polyTime
  evalGarbled := evalWord_polyTime hf
  decode := decodeWord_polyTime
  ev := evalCirc_polyTime

end Efficiency

end Cslib.Crypto.Garbling.GRR3
