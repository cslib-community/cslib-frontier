/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.CircularCorrelationRobust
public import CslibFrontier.Crypto.Primitives.Garbling.PointPermute
import CslibFrontier.Foundations.Data.List.Flatten
import CslibFrontier.Foundations.Data.List.Fold
import CslibFrontier.Foundations.Data.List.Lookup

/-!
# Shared word-level compiler for global-offset binary garbling

Library infrastructure (original shared construction; not a cited theorem or definition of
[ZahurRosulekEvans2015], [KolesnikovSchneider2008] or [ChoiKatzKumaresanZhou2012]).

Both `HalfGates.scheme` and `FreeXOR.scheme` compile a binary conventional circuit into a
word-level `Garbling.Scheme` with a global offset `Δ = (R, 1)` of `k + 2` bits, projective input
encoding (`projectiveEncode`), colour-bit output decoding (`PointPermute.decodeWord`), a
topological wire-label fold (`topoFold`), a tagged variable-width garbled-function body where free
(XOR) gates carry no ciphertexts and non-free gates carry `numCt` ciphertexts of `k + 2` bits, and
a cursor-based evaluator (`WordGadget.evalWord`).

This module gathers the shared offset/hash word helpers, `topoFold`, `taggedBody`, the per-gate
input records (`ZeroGateIn`, `GarbleGateIn`, `EvalGateIn`), `WordGadget`, and the shared
word-to-typed evaluation theorem `WordGadget.evalWord_encFn`. Polynomial-time efficiency
certificates live separately in `CslibFrontier.Crypto.Primitives.Garbling.GateGadget.Efficient` so
this module stays free of efficiency imports.

## Main definitions

* `Cslib.Crypto.Garbling.GateGadget.hashWord`, `maskWord`, `colourWord`, `offsetWord`, `offsetKey`,
  `inputWord`, `encInfoWord`, `truthTable`: shared word-level label, coin and truth-table helpers.
* `Cslib.Crypto.Garbling.GateGadget.topoFold`: topological label fold over a `Topo`.
* `Cslib.Crypto.Garbling.GateGadget.taggedBody`: tagged garbled-function body with `numCt`
  ciphertexts per non-free gate and capped wire indices.
* `Cslib.Crypto.Garbling.GateGadget.ZeroGateIn`, `GarbleGateIn`, `EvalGateIn`: named per-gate input
  records for a `WordGadget`.
* `Cslib.Crypto.Garbling.GateGadget.WordGadget`: word-level non-free gate gadget and its compiled
  `zeroWords`, `gateWord`, `fnWord`, `decInfoWord`, `evalGate`, `evalWord` and `scheme`.

## Main results

* `Cslib.Crypto.Garbling.GateGadget.topoFold_eq_take_labels`: `topoFold` computes the prefix of a
  typed wire labelling satisfying its input and gate equations.
* `Cslib.Crypto.Garbling.GateGadget.WordGadget.evalWord_encFn`: `evalWord` recovers the output
  labels of any typed wire labelling matching the tagged gate blocks.

## References

* [M. Bellare, V. T. Hoang, P. Rogaway, *Foundations of Garbled Circuits*][BellareHoangRogaway2012]
* [V. Kolesnikov, T. Schneider, *Improved Garbled Circuit: Free XOR Gates and
  Applications*][KolesnikovSchneider2008]
* [S. G. Choi, J. Katz, R. Kumaresan, H.-S. Zhou, *On the Security of the "Free-XOR"
  Technique*][ChoiKatzKumaresanZhou2012]
* [S. Zahur, M. Rosulek, D. Evans, *Two Halves Make a Whole: Reducing Data Transfer in Garbled
  Circuits using Half Gates*][ZahurRosulekEvans2015]
-/

public section

namespace Cslib.Crypto.Garbling.GateGadget

open Cslib.Circuits

/-! ### Shared word and coin helpers -/

/-- The hash at parameter `k` on words: the first `k + 2` bits of `hash x t`, padded with `false`.
On a label and a `k`-bit tweak it agrees with `CCR.atLevel hash k` (`labelBits_atLevel`). -/
@[expose] def hashWord (hash : List Bool → List Bool → List Bool) (k : ℕ) (x t : List Bool) :
    List Bool :=
  (hash x t ++ List.replicate (k + 2) false).take (k + 2)

/-- `bitOffset Δ b` on words at parameter `k`: `Δ` when `b` is set, the zero label otherwise. -/
@[expose] def maskWord (k : ℕ) (Δ : List Bool) (b : Bool) : List Bool :=
  if b then Δ else List.replicate (k + 2) false

/-- The colour of a label word at parameter `k`: its bit `k + 1`. -/
@[expose] def colourWord (k : ℕ) (a : List Bool) : Bool :=
  a.getD (k + 1) false

/-- The offset `Δ = (R, 1)` read from the coins: their first `k + 1` bits, padded with `false`,
followed by `true`. -/
@[expose] def offsetWord (k : ℕ) (coins : List Bool) : List Bool :=
  BitString.listRow (k + 1) 0 coins ++ [true]

/-- The offset key `R` read from the coins: their first `k + 1` bits. -/
@[expose] def offsetKey (k : ℕ) (coins : List Bool) : BitString (k + 1) :=
  BitString.ofList (k + 1) coins

/-- Block `i` of `k + 2` bits read from `coins` after the `(k + 1)`-bit offset key (used for input
zero labels at `i < n` and, when a gadget sets `hasGateCoin = true`, gate base labels at
`n + g`). -/
@[expose] def inputWord (k : ℕ) (coins : List Bool) (i : ℕ) : List Bool :=
  BitString.listRow (k + 2) i (coins.drop (k + 1))

/-- The projective encoding information of `f` under a global offset: for each input wire, the
labels encoding `0` and `1`; label `j` encodes bit `j mod 2` of input `j / 2`. -/
@[expose] def encInfoWord (k : ℕ) (f : ConventionalCircuit) (coins : List Bool) : List Bool :=
  (List.ofFn fun j : Fin (2 * f.n) => List.zipWith xor (inputWord k coins (j / 2))
    (maskWord k (offsetWord k coins) (j.val.testBit 0))).flatten

/-- The four-bit truth table `[G 0 0, G 0 1, G 1 0, G 1 1]` of a binary Boolean gate, matching
the layout of `ConventionalCircuit.gateList`. -/
@[expose] def truthTable (G : Bool → Bool → Bool) : List Bool :=
  [G false false, G false true, G true false, G true true]

/-- Reading `truthTable G` at the two-bit index of `(x, y)` returns `G x y`. -/
theorem getD_truthTable (G : Bool → Bool → Bool) (x y : Bool) :
    (truthTable G).getD ((if x then 2 else 0) + (if y then 1 else 0)) false = G x y := by
  cases x <;> cases y <;> rfl

/-- A hash word has `k + 2` bits. -/
@[simp] theorem length_hashWord (hash : List Bool → List Bool → List Bool) (k : ℕ)
    (x t : List Bool) : (hashWord hash k x t).length = k + 2 := by
  simp [hashWord]

/-- An `inputWord` block has `k + 2` bits. -/
@[simp] theorem length_inputWord (k : ℕ) (coins : List Bool) (i : ℕ) :
    (inputWord k coins i).length = k + 2 :=
  BitString.length_listRow _ _ _

/-- The hash on words agrees with `CCR.atLevel`. -/
theorem labelBits_atLevel (hash : List Bool → List Bool → List Bool) (k : ℕ)
    (x : BitString (k + 1) × Bool) (t : BitString k) :
    labelBits (CCR.atLevel hash k x t) = hashWord hash k (labelBits x) (List.ofFn t) :=
  labelBits_labelOfWord_eq_take k _

/-- `bitOffset` on words is `maskWord`. -/
theorem labelBits_bitOffset (k : ℕ) (Δ : BitString (k + 1) × Bool) (b : Bool) :
    labelBits (bitOffset Δ b) = maskWord k (labelBits Δ) b := by
  cases b <;> simp [bitOffset_false, bitOffset_true, labelBits_zero, maskWord]

/-- The colour of a label word is the label's colour bit. -/
theorem colourWord_labelBits {k : ℕ} (x : BitString (k + 1) × Bool) :
    colourWord k (labelBits x) = x.2 :=
  getD_labelBits x

/-- The offset read from the coins, as a word, is `offsetWord`. -/
theorem labelBits_offset (k : ℕ) (coins : List Bool) :
    labelBits (CCR.offset (offsetKey k coins)) = offsetWord k coins := by
  rw [offsetWord, BitString.listRow_zero]
  rfl

/-- A defaulted lookup in a list of words of length at most `bound` has length at most `bound`. -/
theorem length_getD_le {bound : ℕ} {ws : List (List Bool)}
    (hws : ∀ w ∈ ws, w.length ≤ bound) (i : ℕ) : (ws.getD i []).length ≤ bound := by
  rcases List.getD_mem_or ws i [] with h | h
  · exact hws _ h
  · rw [h]
    exact Nat.zero_le _

/-- An entry of the label words of a typed wire labelling. -/
theorem getD_ofFn_labels {n s k : ℕ} (A : Wire n s → BitString (k + 1) × Bool) {i : ℕ}
    (hi : i < n + s) :
    (List.ofFn fun v : Fin (n + s) =>
      labelBits (A (Wire.ofNat v v.isLt))).getD i [] =
        labelBits (A (Wire.ofNat i hi)) := by
  simp [List.getD_eq_getElem?_getD, hi]

/-! ### Topological label fold -/

/-- Topological label fold over a circuit topology `t`: starts from the `t.n` input label words
`init i`, then for each gate `s < t.q` appends `step s a b` from the labels already assigned to
its 1-indexed argument wires `t.A s` and `t.B s`. -/
@[expose] def topoFold (t : Topo) (init : ℕ → List Bool)
    (step : Fin t.q → List Bool → List Bool → List Bool) : ℕ → List (List Bool)
  | 0 => List.ofFn fun i : Fin t.n => init i
  | s + 1 =>
    if h : s < t.q then
      let ws := topoFold t init step s
      ws ++ [step ⟨s, h⟩ (ws.getD (t.A ⟨s, h⟩ - 1) []) (ws.getD (t.B ⟨s, h⟩ - 1) [])]
    else topoFold t init step s

/-- After `s ≤ t.q` gates, `topoFold` holds `t.n + s` label words. -/
theorem length_topoFold (t : Topo) (init : ℕ → List Bool)
    (step : Fin t.q → List Bool → List Bool → List Bool) {s : ℕ} (hs : s ≤ t.q) :
    (topoFold t init step s).length = t.n + s := by
  induction s with
  | zero => simp [topoFold]
  | succ s ih =>
    rw [topoFold, dite_eq_left (show s < t.q by omega), List.length_append, ih (by omega)]
    rfl

/-- Every word produced by `topoFold` has length at most `bound` when `init` and `step` preserve
that bound. -/
theorem length_le_of_mem_topoFold {bound : ℕ} (t : Topo) (init : ℕ → List Bool)
    (step : Fin t.q → List Bool → List Bool → List Bool)
    (hinit : ∀ i < t.n, (init i).length ≤ bound)
    (hstep : ∀ g a b, a.length ≤ bound → b.length ≤ bound → (step g a b).length ≤ bound)
    (s : ℕ) : ∀ w ∈ topoFold t init step s, w.length ≤ bound := by
  fun_induction topoFold t init step s with
  | case1 =>
    intro w hw
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
    exact hinit i i.isLt
  | case2 s hsq ws ih =>
    intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · exact ih w hw
    · rw [List.mem_singleton.mp hw]
      exact hstep ⟨s, hsq⟩ _ _ (length_getD_le ih _) (length_getD_le ih _)
  | case3 => assumption

/-- `topoFold` produces the first `t.n + s` label words of a typed wire labelling `W` whenever
`init` matches `W` on inputs and `step` matches `W` on every gate. -/
theorem topoFold_eq_take_labels {k sz : ℕ} {t : Topo} (hsz : sz = t.q)
    (hA_lt : ∀ g : Fin t.q, t.A g - 1 < t.n + g.val)
    (hB_lt : ∀ g : Fin t.q, t.B g - 1 < t.n + g.val)
    (init : ℕ → List Bool) (step : Fin t.q → List Bool → List Bool → List Bool)
    (W : Wire t.n sz → BitString (k + 1) × Bool)
    (hinit : ∀ i : Fin t.n, init i = labelBits (W (.input i)))
    (hstep : ∀ (g : Fin sz) (hA : t.A (g.cast hsz) - 1 < t.n + sz)
        (hB : t.B (g.cast hsz) - 1 < t.n + sz),
      step (g.cast hsz) (labelBits (W (Wire.ofNat (t.A (g.cast hsz) - 1) hA)))
        (labelBits (W (Wire.ofNat (t.B (g.cast hsz) - 1) hB))) = labelBits (W (.gate g)))
    (s : ℕ) :
    topoFold t init step s =
      (List.ofFn fun v : Fin (t.n + sz) => labelBits (W (Wire.ofNat v v.isLt))).take (t.n + s) := by
  induction s with
  | zero =>
    apply List.ext_getElem (by simp [topoFold])
    intro i h₁ h₂
    simp only [topoFold, List.length_ofFn] at h₁
    have hin : (Wire.ofNat i (by omega) : Wire t.n sz) = .input ⟨i, h₁⟩ :=
      Wire.toNat_injective (by simp)
    simp only [topoFold, List.getElem_ofFn, List.getElem_take, hin, hinit ⟨i, h₁⟩]
  | succ s ih =>
    by_cases hsq : s < t.q
    · let g : Fin sz := ⟨s, hsz ▸ hsq⟩
      have hgate : (Wire.ofNat (t.n + s) (by omega) : Wire t.n sz) = .gate g :=
        Wire.toNat_injective (by simp [g])
      rw [topoFold, dite_eq_left hsq, ih, ← Nat.add_assoc, List.take_add_one,
        List.getElem?_ofFn]
      simp only [show t.n + s < t.n + sz by omega, dite_true, Option.toList_some, hgate]
      congr 1
      have hAs := hA_lt ⟨s, hsq⟩
      have hBs := hB_lt ⟨s, hsq⟩
      rw [PointPermute.getD_take_labels W hAs (by omega),
        PointPermute.getD_take_labels W hBs (by omega)]
      exact congrArg (· :: []) (hstep g (hAs.trans_le (by omega)) (hBs.trans_le (by omega)))
    · rw [topoFold, dite_eq_right hsq, ih,
        List.take_of_length_le (by rw [List.length_ofFn]; omega),
        List.take_of_length_le (by rw [List.length_ofFn]; omega)]

/-! ### Tagged garbled-function body -/

/-- The body of a tagged garbled function with `n` inputs, `q` gates and `numCt` ciphertext slots
per non-free gate: for each gate `g < q`, its two `wireWidth n q`-bit argument wire numbers, the
tag bit `isFree g == freeTag`, and either `[]` (when free) or the `numCt` ciphertexts `ct g a b i`
at the 0-indexed argument wires capped at `cap - 1`. -/
@[expose] def taggedBody (numCt : ℕ) (freeTag : Bool) (n q cap : ℕ) (A B : ℕ → ℕ)
    (isFree : ℕ → Bool) (ct : ℕ → ℕ → ℕ → ℕ → List Bool) : List Bool :=
  ((List.range q).map fun g =>
    BitString.lowBits (PointPermute.wireWidth n q) (A g) ++
      BitString.lowBits (PointPermute.wireWidth n q) (B g) ++ [isFree g == freeTag] ++
      if isFree g then []
      else ((List.range numCt).map
        (ct g (min cap (A g) - 1) (min cap (B g) - 1))).flatten).flatten

/-- `taggedBody` agrees with the `List.ofFn` gate-by-gate body when its wire readers, free flags
and capped ciphertext function match on every `g : Fin q`. -/
theorem taggedBody_eq_ofFn {numCt : ℕ} {freeTag : Bool} {n q cap : ℕ}
    {A B : ℕ → ℕ} {isFree : ℕ → Bool} {ct : ℕ → ℕ → ℕ → ℕ → List Bool}
    (A' B' : Fin q → ℕ) (isFree' : Fin q → Bool) (ct' : Fin q → Fin numCt → List Bool)
    (hA : ∀ g : Fin q, A g = A' g) (hB : ∀ g : Fin q, B g = B' g)
    (hfree : ∀ g : Fin q, isFree g = isFree' g)
    (hct : ∀ (g : Fin q) (i : Fin numCt),
      ct g (min cap (A' g) - 1) (min cap (B' g) - 1) i = ct' g i) :
    taggedBody numCt freeTag n q cap A B isFree ct =
      (List.ofFn fun g : Fin q =>
        BitString.lowBits (PointPermute.wireWidth n q) (A' g) ++
          BitString.lowBits (PointPermute.wireWidth n q) (B' g) ++ [isFree' g == freeTag] ++
          if isFree' g then [] else (List.ofFn (ct' g)).flatten).flatten := by
  simp only [taggedBody, List.map_range_eq_ofFn, hA, hB, hfree, hct]

/-! ### Per-gate input records and `WordGadget` -/

/-- Per-gate word inputs for computing the zero label of a non-free gate. -/
structure ZeroGateIn where
  /-- Security parameter `k` (labels have `k + 2` bits; encoded in unary). -/
  secParam : ℕ
  /-- Zero-based gate index `g` (encoded in unary). -/
  gate : ℕ
  /-- Global offset word `Δ = (R, 1)`. -/
  offset : List Bool
  /-- Zero label word of the first argument wire. -/
  left : List Bool
  /-- Zero label word of the second argument wire. -/
  right : List Bool
  /-- Fresh `(k + 2)`-bit gate coin label when `hasGateCoin = true`, or `[]` otherwise. -/
  gateCoin : List Bool

/-- Per-gate word inputs for computing one ciphertext slot of a non-free gate. -/
structure GarbleGateIn where
  /-- Security parameter `k` (labels have `k + 2` bits; encoded in unary). -/
  secParam : ℕ
  /-- Zero-based gate index `g` (encoded in unary). -/
  gate : ℕ
  /-- Global offset word `Δ = (R, 1)`. -/
  offset : List Bool
  /-- Zero label word of the first argument wire. -/
  left : List Bool
  /-- Zero label word of the second argument wire. -/
  right : List Bool
  /-- Zero label word of the gate's own output wire. -/
  out : List Bool
  /-- Four-bit truth table `[G 0 0, G 0 1, G 1 0, G 1 1]` of the gate. -/
  table : List Bool
  /-- Zero-based ciphertext slot index `i < numCt` (encoded in unary). -/
  slot : ℕ

/-- Per-gate word inputs for evaluating a non-free gate. -/
structure EvalGateIn where
  /-- Security parameter `k` (labels have `k + 2` bits; encoded in unary). -/
  secParam : ℕ
  /-- Zero-based gate index `g` (encoded in unary). -/
  gate : ℕ
  /-- Active label word of the first argument wire. -/
  left : List Bool
  /-- Active label word of the second argument wire. -/
  right : List Bool
  /-- Unpadded ciphertext slices of length at most `k + 2`, one per slot in `0 ..< numCt`. -/
  cts : List (List Bool)

/-- Library infrastructure (no cited definition): a word-level non-free gate gadget for
global-offset (`Δ = (R, 1)`) binary garbling with free XOR gates. Free gates (those with
`isFreeTable tt = true`) XOR their two argument labels, write tag bit `freeTag`, and emit no
ciphertexts; non-free gates write tag bit `!freeTag` and emit `numCt` ciphertexts. -/
structure WordGadget where
  /-- Number of `(k + 2)`-bit ciphertext slots emitted per non-free gate. -/
  numCt : ℕ
  /-- Whether the garbler allocates one extra `(k + 2)`-bit coin label per gate. -/
  hasGateCoin : Bool
  /-- Tag bit written into a gate block to mark a free gate (`!freeTag` marks a non-free gate). -/
  freeTag : Bool
  /-- Predicate on a four-bit truth table identifying free gates. -/
  isFreeTable : List Bool → Bool
  /-- Zero label word of a non-free gate. -/
  zeroOut : ZeroGateIn → List Bool
  /-- Ciphertext word for one slot of a non-free gate. -/
  garbleCt : GarbleGateIn → List Bool
  /-- Evaluated output label word of a non-free gate. -/
  evalOut : EvalGateIn → List Bool
  /-- Non-free zero labels have at most `k + 2` bits when argument labels and gate coin do. -/
  length_zeroOut_le : ∀ inp : ZeroGateIn,
    inp.left.length ≤ inp.secParam + 2 →
    inp.right.length ≤ inp.secParam + 2 →
    inp.gateCoin.length ≤ inp.secParam + 2 →
    (zeroOut inp).length ≤ inp.secParam + 2
  /-- Non-free evaluated labels have at most `k + 2` bits. -/
  length_evalOut_le : ∀ inp : EvalGateIn, (evalOut inp).length ≤ inp.secParam + 2

namespace WordGadget

variable (G : WordGadget)

/-- The zero labels of the first `n + s` wires of `f` at parameter `k`, in wire order. -/
@[expose] def zeroWords (k : ℕ) (f : ConventionalCircuit) (coins : List Bool) :
    ℕ → List (List Bool) :=
  topoFold f.topo (inputWord k coins) fun g a b =>
    if G.isFreeTable (truthTable (f.G g)) then List.zipWith xor a b
    else G.zeroOut ⟨k, g, offsetWord k coins, a, b,
      if G.hasGateCoin then inputWord k coins (f.n + g) else []⟩

/-- The block of gate `g` in the garbled function: its two `w`-bit argument wire numbers, the tag
bit `isFree == G.freeTag`, and `G.numCt` ciphertexts when the gate is not free. -/
@[expose] def gateWord (k w : ℕ) (f : ConventionalCircuit) (Δ : List Bool)
    (labels : List (List Bool)) (g : Fin f.q) : List Bool :=
  let tt := truthTable (f.G g)
  let isFree := G.isFreeTable tt
  BitString.lowBits w (f.A g) ++ BitString.lowBits w (f.B g) ++ [isFree == G.freeTag] ++
    if isFree then []
    else (List.ofFn fun i : Fin G.numCt =>
      G.garbleCt ⟨k, g, Δ, labels.getD (f.A g - 1) [], labels.getD (f.B g - 1) [],
        labels.getD (f.n + g) [], tt, i⟩).flatten

/-- The garbled function of `f`: the header `(k, n, m, q)`, then the blocks of its gates. -/
@[expose] def fnWord (k : ℕ) (f : ConventionalCircuit) (coins : List Bool) : List Bool :=
  PointPermute.encFn ((k, f.n, f.m, f.q), (List.ofFn fun g : Fin f.q =>
    G.gateWord k (PointPermute.wireWidth f.n f.q) f (offsetWord k coins)
      (G.zeroWords k f coins f.q) g).flatten)

/-- The decoding information of `f`: the colours of the zero labels of its last `m` wires. -/
@[expose] def decInfoWord (k : ℕ) (f : ConventionalCircuit) (coins : List Bool) : List Bool :=
  List.ofFn fun o : Fin f.m =>
    colourWord k ((G.zeroWords k f coins f.q).getD (f.n + f.q - f.m + o) [])

/-- One gate of cursor-based evaluation: reads the two `w`-bit argument wire numbers and the tag
bit at `pos`; on `G.freeTag` appends the XOR of the argument labels and advances by `2 * w + 1`,
otherwise passes the `G.numCt` unpadded `drop`/`take` ciphertext slices to `G.evalOut` and advances
by `2 * w + 1 + G.numCt * (k + 2)`. -/
@[expose] def evalGate (k w : ℕ) (body : List Bool) (state : List (List Bool) × ℕ) (g : ℕ) :
    List (List Bool) × ℕ :=
  let (labels, pos) := state
  let block := body.drop pos
  let a := labels.getD
    (BitString.boundedBinaryValue labels.length (block.take w).reverse - 1) []
  let b := labels.getD
    (BitString.boundedBinaryValue labels.length ((block.drop w).take w).reverse - 1) []
  if block.getD (2 * w) false == G.freeTag then
    (labels ++ [List.zipWith xor a b], pos + (2 * w + 1))
  else
    let cts := (List.range G.numCt).map fun i =>
      (block.drop (2 * w + 1 + i * (k + 2))).take (k + 2)
    (labels ++ [G.evalOut ⟨k, g, a, b, cts⟩], pos + (2 * w + 1 + G.numCt * (k + 2)))

/-- `Ev(F, X)`: decode the header `(k, n, m, q)` of `F`, start from the `n` labels of `X`, fold
`evalGate` over the `q` gates, and return the labels of the last `m` wires. -/
@[expose] def evalWord (F X : List Bool) : List Bool :=
  let ((k, n, m, q), body) := PointPermute.fnDecoder.decode F
  let (labels, _) := (List.range q).foldl (G.evalGate k (PointPermute.wireWidth n q) body)
    (BitString.listRows n (k + 2) X, 0)
  (labels.drop (n + q - m)).flatten

end WordGadget

/-! ### Array-backed compiled implementations (`@[csimp]`) -/

/-- Tail-recursively prepend `rem` bits starting at `off` from `arr` onto `acc`, padding with
`false` beyond `arr.size`. -/
private def prependSlicePadFalse (arr : Array Bool) (off : ℕ) : ℕ → List Bool → List Bool
  | 0, acc => acc
  | i + 1, acc => prependSlicePadFalse arr off i (arr.getD (off + i) false :: acc)

private theorem prependSlicePadFalse_eq_ofFn (arr : Array Bool) (off : ℕ) :
    ∀ (width : ℕ) (acc : List Bool),
      prependSlicePadFalse arr off width acc =
        List.ofFn (fun i : Fin width => arr.getD (off + i.val) false) ++ acc
  | 0, _ => rfl
  | i + 1, acc => by
    rw [prependSlicePadFalse, prependSlicePadFalse_eq_ofFn arr off i,
      List.ofFn_succ' (f := fun j : Fin (i + 1) => arr.getD (off + j.val) false)]
    simp [List.concat_eq_append, List.append_assoc]

/-- Extract `width` bits starting at `off` from `arr`, padding with `false` beyond `arr.size`. -/
private def slicePadFalse (arr : Array Bool) (off width : ℕ) : List Bool :=
  prependSlicePadFalse arr off width []

private theorem slicePadFalse_eq_listRow (word : List Bool) (width row : ℕ) :
    slicePadFalse word.toArray (row * width) width = BitString.listRow width row word := by
  refine List.ext_getElem (by simp [slicePadFalse, prependSlicePadFalse_eq_ofFn])
    fun i h₁ h₂ => ?_
  simp only [slicePadFalse, prependSlicePadFalse_eq_ofFn, List.append_nil, List.getElem_ofFn,
    BitString.getElem_listRow (by simpa using h₂), Array.getD_eq_getD_getElem?,
    ← Array.getElem?_toList, List.getD_eq_getElem?_getD]

private theorem slicePadFalse_eq_inputWord (k : ℕ) (coins : List Bool) (idx : ℕ) :
    slicePadFalse coins.toArray (k + 1 + idx * (k + 2)) (k + 2) = inputWord k coins idx := by
  refine List.ext_getElem (by simp [slicePadFalse, prependSlicePadFalse_eq_ofFn])
    fun i h₁ h₂ => ?_
  simp only [slicePadFalse, prependSlicePadFalse_eq_ofFn, List.append_nil, List.getElem_ofFn,
    inputWord, BitString.getElem_listRow (by simpa using h₂), Array.getD_eq_getD_getElem?,
    ← Array.getElem?_toList, List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_assoc]

private theorem slicePadFalse_offsetWord (k : ℕ) (coins : List Bool) :
    slicePadFalse coins.toArray 0 (k + 1) ++ [true] = offsetWord k coins := by
  simpa only [offsetWord, Nat.zero_mul] using
    congrArg (· ++ [true]) (slicePadFalse_eq_listRow coins (k + 1) 0)

/-- Extract `(body.drop off).take len` directly from `arr` without padding, in
`O(min len (arr.size - off))` time. -/
private def sliceNoPad (arr : Array Bool) (off len : ℕ) : List Bool :=
  prependSlicePadFalse arr off (min len (arr.size - off)) []

private theorem sliceNoPad_eq (body : List Bool) (off len : ℕ) :
    sliceNoPad body.toArray off len = (body.drop off).take len := by
  refine List.ext_getElem (by simp [sliceNoPad, prependSlicePadFalse_eq_ofFn])
    fun i h₁ h₂ => ?_
  have hi : off + i < body.length := by
    simp only [List.length_take, List.length_drop] at h₂
    omega
  simp only [sliceNoPad, prependSlicePadFalse_eq_ofFn, List.append_nil, List.getElem_ofFn,
    List.getElem_take, List.getElem_drop, Array.getD_eq_getD_getElem?, ← Array.getElem?_toList,
    List.getElem?_eq_getElem hi, Option.getD_some]

/-- Decode `((body.drop off).take w).reverse` with saturating bound `bound` directly from
`body.toArray` without allocating intermediate lists. -/
private def boundedBinRevAux (arr : Array Bool) (off bound : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | i + 1, acc =>
    boundedBinRevAux arr off bound i
      (min bound (2 * acc + (arr.getD (off + i) false).toNat))

private theorem boundedBinRevAux_eq (arr : Array Bool) (off bound : ℕ) :
    ∀ (rem acc : ℕ),
      boundedBinRevAux arr off bound rem acc =
        (List.ofFn fun i : Fin rem => arr.getD (off + i.val) false).reverse.foldl
          (fun v b => min bound (2 * v + b.toNat)) acc
  | 0, _ => rfl
  | i + 1, acc => by
    rw [boundedBinRevAux, boundedBinRevAux_eq arr off bound i,
      List.ofFn_succ' (f := fun j : Fin (i + 1) => arr.getD (off + j.val) false)]
    simp [List.concat_eq_append]

private theorem boundedBinRevAux_toArray (body : List Bool) (off w bound : ℕ) :
    boundedBinRevAux body.toArray off bound (min w (body.toArray.size - off)) 0 =
      BitString.boundedBinaryValue bound ((body.drop off).take w).reverse := by
  have hsl : List.ofFn (fun i : Fin (min w (body.toArray.size - off)) =>
      body.toArray.getD (off + i.val) false) = (body.drop off).take w := by
    rw [← sliceNoPad_eq]
    simpa only [sliceNoPad, List.append_nil] using
      (prependSlicePadFalse_eq_ofFn body.toArray off (min w (body.toArray.size - off)) []).symm
  rw [boundedBinRevAux_eq, hsl]
  rfl

/-- Tail-recursively push `init 0, ..., init (n - 1)` onto `acc`. -/
private def pushInitLabels (init : ℕ → List Bool) (n i : ℕ) (acc : Array (List Bool)) :
    Array (List Bool) :=
  if i < n then pushInitLabels init n (i + 1) (acc.push (init i)) else acc
termination_by n - i

private theorem pushInitLabels_toList (init : ℕ → List Bool) (n i : ℕ) (hi : i ≤ n)
    (acc : Array (List Bool)) (hacc : acc.toList = List.ofFn fun j : Fin i => init j) :
    (pushInitLabels init n i acc).toList = List.ofFn fun j : Fin n => init j := by
  unfold pushInitLabels
  split_ifs with h
  · refine pushInitLabels_toList init n (i + 1) h _ ?_
    rw [Array.toList_push, hacc, List.ofFn_succ' (f := fun j : Fin (i + 1) => init j)]
    simp [List.concat_eq_append]
  · have : i = n := by omega
    subst this
    exact hacc
termination_by n - i

/-- Tail-recursively evaluate gates `i, ..., limit - 1` of `topoFold` into `acc` using `O(1)`
array lookups and amortized `O(1)` pushes. -/
private def topoFoldLoop (t : Topo) (step : Fin t.q → List Bool → List Bool → List Bool)
    (limit : ℕ) (hlim : limit ≤ t.q) (i : ℕ) (acc : Array (List Bool)) : Array (List Bool) :=
  if h : i < limit then
    let g : Fin t.q := ⟨i, Nat.lt_of_lt_of_le h hlim⟩
    let a := acc.getD (t.A g - 1) []
    let b := acc.getD (t.B g - 1) []
    topoFoldLoop t step limit hlim (i + 1) (acc.push (step g a b))
  else acc
termination_by limit - i

private theorem topoFoldLoop_toList (t : Topo) (init : ℕ → List Bool)
    (step : Fin t.q → List Bool → List Bool → List Bool)
    (limit : ℕ) (hlim : limit ≤ t.q) (i : ℕ) (hi : i ≤ limit) (acc : Array (List Bool))
    (hacc : acc.toList = topoFold t init step i) :
    (topoFoldLoop t step limit hlim i acc).toList = topoFold t init step limit := by
  unfold topoFoldLoop
  split_ifs with h
  · have hq : i < t.q := Nat.lt_of_lt_of_le h hlim
    refine topoFoldLoop_toList t init step limit hlim (i + 1) h _ ?_
    rw [Array.toList_push, hacc, topoFold, dite_eq_left hq]
    simp only [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, List.getD_eq_getElem?_getD,
      hacc]
  · have : i = limit := by omega
    subst this
    exact hacc
termination_by limit - i

private theorem topoFold_eq_min (t : Topo) (init : ℕ → List Bool)
    (step : Fin t.q → List Bool → List Bool → List Bool) (s : ℕ) :
    topoFold t init step s = topoFold t init step (min s t.q) := by
  induction s with
  | zero => simp
  | succ s ih =>
    by_cases h : s < t.q
    · rw [Nat.min_eq_left (Nat.succ_le_of_lt h)]
    · rw [topoFold, dite_eq_right h, ih, Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)]

/-- Evaluate `topoFold` into a preallocated `Array (List Bool)` of capacity `t.n + min s t.q`. -/
private def topoFoldArr (t : Topo) (init : ℕ → List Bool)
    (step : Fin t.q → List Bool → List Bool → List Bool) (s : ℕ) : Array (List Bool) :=
  let limit := min s t.q
  let initArr := pushInitLabels init t.n 0 (Array.mkEmpty (t.n + limit))
  topoFoldLoop t step limit (Nat.min_le_right s t.q) 0 initArr

private theorem topoFoldArr_toList (t : Topo) (init : ℕ → List Bool)
    (step : Fin t.q → List Bool → List Bool → List Bool) (s : ℕ) :
    (topoFoldArr t init step s).toList = topoFold t init step s := by
  rw [topoFold_eq_min]
  refine topoFoldLoop_toList t init step (min s t.q) (Nat.min_le_right s t.q) 0 (Nat.zero_le _) _ ?_
  exact pushInitLabels_toList init t.n 0 (Nat.zero_le _) _ (by simp)

/-- Array-backed compiler implementation of `topoFold`: preallocates an `Array (List Bool)` of
capacity `t.n + min s t.q`, reads wire labels in `O(1)`, and pushes each gate label in amortized
`O(1)`. -/
def topoFoldImpl (t : Topo) (init : ℕ → List Bool)
    (step : Fin t.q → List Bool → List Bool → List Bool) (s : ℕ) : List (List Bool) :=
  (topoFoldArr t init step s).toList

/-- Proved compiler replacement of `topoFold` by `topoFoldImpl`. -/
@[csimp] theorem topoFold_eq_topoFoldImpl : @topoFold = @topoFoldImpl := by
  funext t init step s
  exact (topoFoldArr_toList t init step s).symm

/-- Tail-recursively prepend the `rem` projective encoding tokens from `coinsArr` onto `acc`. -/
private def prependEncInfo (k : ℕ) (coinsArr : Array Bool) (Δ : List Bool) :
    ℕ → List Bool → List Bool
  | 0, acc => acc
  | j + 1, acc =>
    let w := slicePadFalse coinsArr (k + 1 + (j / 2) * (k + 2)) (k + 2)
    let tok := List.zipWith xor w (maskWord k Δ (j.testBit 0))
    prependEncInfo k coinsArr Δ j (tok ++ acc)

private theorem prependEncInfo_eq (k : ℕ) (coins : List Bool) :
    ∀ (rem : ℕ) (acc : List Bool),
      prependEncInfo k coins.toArray (offsetWord k coins) rem acc =
        (List.ofFn fun j : Fin rem => List.zipWith xor (inputWord k coins (j / 2))
          (maskWord k (offsetWord k coins) (j.val.testBit 0))).flatten ++ acc
  | 0, _ => rfl
  | j + 1, acc => by
    rw [prependEncInfo, prependEncInfo_eq k coins j, slicePadFalse_eq_inputWord,
      List.ofFn_succ' (f := fun i : Fin (j + 1) => List.zipWith xor (inputWord k coins (i / 2))
        (maskWord k (offsetWord k coins) (i.val.testBit 0)))]
    simp [List.concat_eq_append, List.append_assoc]

/-- Array-backed compiler implementation of `encInfoWord`: converts `coins` to an `Array Bool` and
computes `offsetWord` once, then emits all `2 * f.n` input tokens by tail-recursive prepending. -/
def encInfoWordImpl (k : ℕ) (f : ConventionalCircuit) (coins : List Bool) : List Bool :=
  let coinsArr := coins.toArray
  let Δ := slicePadFalse coinsArr 0 (k + 1) ++ [true]
  prependEncInfo k coinsArr Δ (2 * f.n) []

/-- Proved compiler replacement of `encInfoWord` by `encInfoWordImpl`. -/
@[csimp] theorem encInfoWord_eq_encInfoWordImpl : @encInfoWord = @encInfoWordImpl := by
  funext k f coins
  simp only [encInfoWord, encInfoWordImpl, slicePadFalse_offsetWord, prependEncInfo_eq,
    List.append_nil]

namespace WordGadget

variable (G : WordGadget)

/-- Compute the first `f.n + min s f.q` zero labels into a preallocated `Array (List Bool)` using
an `Array Bool` view of `coins` and a precomputed offset word `Δ`. -/
private def zeroWordsArr (k : ℕ) (f : ConventionalCircuit) (coinsArr : Array Bool)
    (Δ : List Bool) (s : ℕ) : Array (List Bool) :=
  topoFoldArr f.topo
    (fun i => slicePadFalse coinsArr (k + 1 + i * (k + 2)) (k + 2))
    (fun g a b =>
      if G.isFreeTable (truthTable (f.G g)) then List.zipWith xor a b
      else G.zeroOut ⟨k, g, Δ, a, b,
        if G.hasGateCoin then slicePadFalse coinsArr (k + 1 + (f.n + g) * (k + 2)) (k + 2)
        else []⟩) s

private theorem zeroWordsArr_toList (k : ℕ) (f : ConventionalCircuit) (coins : List Bool)
    (s : ℕ) :
    (G.zeroWordsArr k f coins.toArray (slicePadFalse coins.toArray 0 (k + 1) ++ [true]) s).toList =
      G.zeroWords k f coins s := by
  rw [zeroWordsArr, topoFoldArr_toList, zeroWords, slicePadFalse_offsetWord]
  congr 1
  · funext i
    exact slicePadFalse_eq_inputWord k coins i
  · funext g a b
    simp [slicePadFalse_eq_inputWord]

/-- Array-backed compiler implementation of `WordGadget.zeroWords`: converts `coins` to an
`Array Bool` and computes `offsetWord` once before running the topological wire-label fold. -/
def zeroWordsImpl (k : ℕ) (f : ConventionalCircuit) (coins : List Bool) (s : ℕ) :
    List (List Bool) :=
  let coinsArr := coins.toArray
  let Δ := slicePadFalse coinsArr 0 (k + 1) ++ [true]
  (G.zeroWordsArr k f coinsArr Δ s).toList

/-- Proved compiler replacement of `WordGadget.zeroWords` by `WordGadget.zeroWordsImpl`. -/
@[csimp] theorem zeroWords_eq_zeroWordsImpl : @zeroWords = @zeroWordsImpl := by
  funext G k f coins s
  exact (G.zeroWordsArr_toList k f coins s).symm

/-- Tail-recursively prepend the `rem` ciphertext slots of gate `g` onto `acc`. -/
private def prependGarbleCts (G : WordGadget) (k g : ℕ) (Δ a b out tt : List Bool) :
    ℕ → List Bool → List Bool
  | 0, acc => acc
  | slot + 1, acc =>
    G.prependGarbleCts k g Δ a b out tt slot (G.garbleCt ⟨k, g, Δ, a, b, out, tt, slot⟩ ++ acc)

private theorem prependGarbleCts_eq (G : WordGadget) (k g : ℕ) (Δ a b out tt : List Bool) :
    ∀ (rem : ℕ) (acc : List Bool),
      G.prependGarbleCts k g Δ a b out tt rem acc =
        (List.ofFn fun i : Fin rem => G.garbleCt ⟨k, g, Δ, a, b, out, tt, i⟩).flatten ++ acc
  | 0, _ => rfl
  | slot + 1, acc => by
    rw [prependGarbleCts, G.prependGarbleCts_eq k g Δ a b out tt slot,
      List.ofFn_succ' (f := fun i : Fin (slot + 1) => G.garbleCt ⟨k, g, Δ, a, b, out, tt, i⟩)]
    simp [List.concat_eq_append, List.append_assoc]

/-- Tail-recursively prepend gate blocks `0, ..., rem - 1` onto `acc` using `O(1)` wire-label
lookups from `labelsArr`. -/
private def prependFnGates (G : WordGadget) (k w : ℕ) (f : ConventionalCircuit) (Δ : List Bool)
    (labelsArr : Array (List Bool)) : (rem : ℕ) → rem ≤ f.q → List Bool → List Bool
  | 0, _, acc => acc
  | g + 1, hle, acc =>
    let gf : Fin f.q := ⟨g, hle⟩
    let tt := truthTable (f.G gf)
    let isFree := G.isFreeTable tt
    let acc1 :=
      if isFree then acc
      else
        let a := labelsArr.getD (f.A gf - 1) []
        let b := labelsArr.getD (f.B gf - 1) []
        let out := labelsArr.getD (f.n + g) []
        G.prependGarbleCts k g Δ a b out tt G.numCt acc
    let acc2 := BitString.lowBits w (f.A gf) ++
      (BitString.lowBits w (f.B gf) ++ ((isFree == G.freeTag) :: acc1))
    G.prependFnGates k w f Δ labelsArr g (Nat.le_of_succ_le hle) acc2

private theorem prependFnGates_eq (G : WordGadget) (k w : ℕ) (f : ConventionalCircuit)
    (Δ : List Bool) (labelsArr : Array (List Bool)) :
    ∀ (rem : ℕ) (hle : rem ≤ f.q) (acc : List Bool),
      G.prependFnGates k w f Δ labelsArr rem hle acc =
        (List.ofFn fun g : Fin rem =>
          G.gateWord k w f Δ labelsArr.toList ⟨g.val, Nat.lt_of_lt_of_le g.isLt hle⟩).flatten ++ acc
  | 0, _, _ => rfl
  | g + 1, hle, acc => by
    rw [prependFnGates, G.prependFnGates_eq k w f Δ labelsArr g (Nat.le_of_succ_le hle),
      List.ofFn_succ' (f := fun j : Fin (g + 1) =>
        G.gateWord k w f Δ labelsArr.toList ⟨j.val, Nat.lt_of_lt_of_le j.isLt hle⟩)]
    simp only [List.concat_eq_append, List.flatten_append, List.flatten_singleton,
      List.append_assoc, gateWord, Array.getD_eq_getD_getElem?, ← Array.getElem?_toList,
      List.getD_eq_getElem?_getD, G.prependGarbleCts_eq, Fin.val_last]
    split_ifs <;> simp

/-- Array-backed compiler implementation of `WordGadget.fnWord`: computes `offsetWord` and
`zeroWords` once into an `Array (List Bool)`, reads wire labels in `O(1)`, and emits gate blocks
by tail-recursive prepending in linear total work. -/
def fnWordImpl (k : ℕ) (f : ConventionalCircuit) (coins : List Bool) : List Bool :=
  let coinsArr := coins.toArray
  let Δ := slicePadFalse coinsArr 0 (k + 1) ++ [true]
  let labelsArr := G.zeroWordsArr k f coinsArr Δ f.q
  let body := G.prependFnGates k (PointPermute.wireWidth f.n f.q) f Δ labelsArr f.q le_rfl []
  PointPermute.encFn ((k, f.n, f.m, f.q), body)

/-- Proved compiler replacement of `WordGadget.fnWord` by `WordGadget.fnWordImpl`. -/
@[csimp] theorem fnWord_eq_fnWordImpl : @fnWord = @fnWordImpl := by
  funext G k f coins
  simp only [fnWord, fnWordImpl]
  rw [G.prependFnGates_eq, G.zeroWordsArr_toList, slicePadFalse_offsetWord, List.append_nil]

/-- Tail-recursively prepend the `rem` output wire colours starting at `base` from `labelsArr`. -/
private def prependDecInfo (k base : ℕ) (labelsArr : Array (List Bool)) :
    ℕ → List Bool → List Bool
  | 0, acc => acc
  | o + 1, acc =>
    prependDecInfo k base labelsArr o (colourWord k (labelsArr.getD (base + o) []) :: acc)

private theorem prependDecInfo_eq (k base : ℕ) (labelsArr : Array (List Bool)) :
    ∀ (rem : ℕ) (acc : List Bool),
      prependDecInfo k base labelsArr rem acc =
        List.ofFn (fun o : Fin rem => colourWord k (labelsArr.toList.getD (base + o) [])) ++ acc
  | 0, _ => rfl
  | o + 1, acc => by
    rw [prependDecInfo, prependDecInfo_eq k base labelsArr o,
      List.ofFn_succ' (f := fun j : Fin (o + 1) =>
        colourWord k (labelsArr.toList.getD (base + j) []))]
    simp [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, List.getD_eq_getElem?_getD,
      List.concat_eq_append, List.append_assoc]

/-- Array-backed compiler implementation of `WordGadget.decInfoWord`: computes `zeroWords` once
into an `Array (List Bool)` and reads the `m` output colours with `O(1)` array indexing. -/
def decInfoWordImpl (k : ℕ) (f : ConventionalCircuit) (coins : List Bool) : List Bool :=
  let coinsArr := coins.toArray
  let Δ := slicePadFalse coinsArr 0 (k + 1) ++ [true]
  let labelsArr := G.zeroWordsArr k f coinsArr Δ f.q
  prependDecInfo k (f.n + f.q - f.m) labelsArr f.m []

/-- Proved compiler replacement of `WordGadget.decInfoWord` by `WordGadget.decInfoWordImpl`. -/
@[csimp] theorem decInfoWord_eq_decInfoWordImpl : @decInfoWord = @decInfoWordImpl := by
  funext G k f coins
  simp only [decInfoWord, decInfoWordImpl, prependDecInfo_eq, G.zeroWordsArr_toList,
    List.append_nil]

/-- Tail-recursively push the `n` fixed-width input rows of `xArr` onto `acc`. -/
private def pushRowsArr (xArr : Array Bool) (width n i : ℕ) (acc : Array (List Bool)) :
    Array (List Bool) :=
  if i < n then
    pushRowsArr xArr width n (i + 1) (acc.push (slicePadFalse xArr (i * width) width))
  else acc
termination_by n - i

private theorem pushRowsArr_toList (X : List Bool) (width n i : ℕ) (hi : i ≤ n)
    (acc : Array (List Bool)) (hacc : acc.toList = BitString.listRows i width X) :
    (pushRowsArr X.toArray width n i acc).toList = BitString.listRows n width X := by
  unfold pushRowsArr
  split_ifs with h
  · refine pushRowsArr_toList X width n (i + 1) h _ ?_
    rw [Array.toList_push, hacc, slicePadFalse_eq_listRow, BitString.listRows, BitString.listRows,
      List.range_succ, List.map_append, List.map_singleton]
  · have : i = n := by omega
    subst this
    exact hacc
termination_by n - i

/-- Tail-recursively prepend the `rem` unpadded ciphertext slices starting at `ctBase` from
`bodyArr`. -/
private def prependEvalCts (bodyArr : Array Bool) (ctBase width : ℕ) :
    ℕ → List (List Bool) → List (List Bool)
  | 0, acc => acc
  | i + 1, acc =>
    prependEvalCts bodyArr ctBase width i (sliceNoPad bodyArr (ctBase + i * width) width :: acc)

private theorem prependEvalCts_eq (body : List Bool) (pos w k : ℕ) :
    ∀ (rem : ℕ) (acc : List (List Bool)),
      prependEvalCts body.toArray (pos + (2 * w + 1)) (k + 2) rem acc =
        ((List.range rem).map fun i =>
          ((body.drop pos).drop (2 * w + 1 + i * (k + 2))).take (k + 2)) ++ acc
  | 0, _ => rfl
  | i + 1, acc => by
    rw [prependEvalCts, prependEvalCts_eq body pos w k i, sliceNoPad_eq, List.range_succ,
      List.map_append, List.map_singleton, List.drop_drop, Nat.add_assoc]
    simp [List.append_assoc]

/-- One cursor-based gate step on an `Array (List Bool)` wire table and an `Array Bool` body. -/
@[inline] private def evalGateArr (G : WordGadget) (k w : ℕ) (bodyArr : Array Bool)
    (labelsArr : Array (List Bool)) (pos g : ℕ) : Array (List Bool) × ℕ :=
  let len := labelsArr.size
  let aIdx := boundedBinRevAux bodyArr pos len (min w (bodyArr.size - pos)) 0 - 1
  let bIdx := boundedBinRevAux bodyArr (pos + w) len (min w (bodyArr.size - (pos + w))) 0 - 1
  let a := labelsArr.getD aIdx []
  let b := labelsArr.getD bIdx []
  if bodyArr.getD (pos + 2 * w) false == G.freeTag then
    (labelsArr.push (List.zipWith xor a b), pos + (2 * w + 1))
  else
    let cts := prependEvalCts bodyArr (pos + (2 * w + 1)) (k + 2) G.numCt []
    (labelsArr.push (G.evalOut ⟨k, g, a, b, cts⟩), pos + (2 * w + 1 + G.numCt * (k + 2)))

private theorem evalGateArr_eq (G : WordGadget) (k w : ℕ) (body : List Bool)
    (labelsArr : Array (List Bool)) (pos g : ℕ) :
    let res := G.evalGateArr k w body.toArray labelsArr pos g
    (res.1.toList, res.2) = G.evalGate k w body (labelsArr.toList, pos) g := by
  have htag : body.toArray.getD (pos + 2 * w) false = (body.drop pos).getD (2 * w) false := by
    rw [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, List.toList_toArray,
      List.getD_eq_getElem?_getD, List.getElem?_drop]
  simp only [evalGateArr, evalGate, boundedBinRevAux_toArray, ← List.drop_drop,
    Array.length_toList, Array.getD_eq_getD_getElem?, ← Array.getElem?_toList,
    List.getD_eq_getElem?_getD, htag, prependEvalCts_eq, List.append_nil]
  split_ifs <;> simp

/-- Tail-recursively evaluate gates `g, ..., q - 1` into `labelsArr` using `O(1)` body slicing and
amortized `O(1)` array pushes. -/
private def evalWordLoop (G : WordGadget) (k w q : ℕ) (bodyArr : Array Bool) (g : ℕ)
    (labelsArr : Array (List Bool)) (pos : ℕ) : Array (List Bool) :=
  if g < q then
    let (labelsArr', pos') := G.evalGateArr k w bodyArr labelsArr pos g
    G.evalWordLoop k w q bodyArr (g + 1) labelsArr' pos'
  else labelsArr
termination_by q - g

private theorem evalWordLoop_toList (G : WordGadget) (k w q : ℕ) (body : List Bool) (g : ℕ)
    (hg : g ≤ q) (labelsArr : Array (List Bool)) (pos : ℕ) :
    (G.evalWordLoop k w q body.toArray g labelsArr pos).toList =
      ((List.range' g (q - g)).foldl (G.evalGate k w body) (labelsArr.toList, pos)).1 := by
  unfold evalWordLoop
  split_ifs with h
  · have hsub : q - g = (q - (g + 1)) + 1 := by omega
    rw [G.evalWordLoop_toList k w q body (g + 1) h, hsub, List.range'_succ, List.foldl_cons,
      ← G.evalGateArr_eq k w body labelsArr pos g]
  · have hzero : q - g = 0 := by omega
    simp [hzero]
termination_by q - g

/-- Tail-recursively prepend the flattened words `arr[start ..< stop]` onto `acc`. -/
private def prependFlattenTail (arr : Array (List Bool)) (start : ℕ) :
    ℕ → List Bool → List Bool
  | 0, acc => acc
  | i + 1, acc =>
    if start ≤ i then prependFlattenTail arr start i (arr.getD i [] ++ acc) else acc

private theorem prependFlattenTail_eq (arr : Array (List Bool)) (start : ℕ) :
    ∀ (stop : ℕ), stop ≤ arr.size → ∀ (acc : List Bool),
      prependFlattenTail arr start stop acc = ((arr.toList.take stop).drop start).flatten ++ acc
  | 0, _, acc => by simp [prependFlattenTail]
  | i + 1, hle, acc => by
    rw [prependFlattenTail]
    split_ifs with h
    · rw [prependFlattenTail_eq arr start i (by omega), List.take_add_one,
        List.getElem?_eq_getElem (by simpa using hle), Option.toList_some,
        List.drop_append_of_le_length (by simp; omega), List.flatten_append,
        List.flatten_singleton, Array.getD_eq_getD_getElem?, ← Array.getElem?_toList,
        List.getElem?_eq_getElem (by simpa using hle), Option.getD_some, List.append_assoc]
    · have hdrop : (arr.toList.take (i + 1)).drop start = [] :=
        List.drop_eq_nil_of_le (by simp; omega)
      rw [hdrop, List.flatten_nil, List.nil_append]

/-- Array-backed compiler implementation of `WordGadget.evalWord`: converts `body` and `X` to
`Array Bool` once, evaluates all `q` gates in a preallocated `Array (List Bool)` with `O(1)`
cursor indexing and amortized `O(1)` pushes, and flattens only the final output wire labels. -/
def evalWordImpl (F X : List Bool) : List Bool :=
  let ((k, n, m, q), body) := PointPermute.fnDecoder.decode F
  let w := PointPermute.wireWidth n q
  let initArr := pushRowsArr X.toArray (k + 2) n 0 (Array.mkEmpty (n + q))
  let labelsArr := G.evalWordLoop k w q body.toArray 0 initArr 0
  prependFlattenTail labelsArr (n + q - m) labelsArr.size []

/-- Proved compiler replacement of `WordGadget.evalWord` by `WordGadget.evalWordImpl`. -/
@[csimp] theorem evalWord_eq_evalWordImpl : @evalWord = @evalWordImpl := by
  funext G F X
  rcases hdec : PointPermute.fnDecoder.decode F with ⟨⟨k, n, m, q⟩, body⟩
  simp only [evalWord, evalWordImpl, hdec]
  have hinit : (pushRowsArr X.toArray (k + 2) n 0 (Array.mkEmpty (n + q))).toList =
      BitString.listRows n (k + 2) X :=
    pushRowsArr_toList X (k + 2) n 0 (Nat.zero_le _) _ (by simp [BitString.listRows])
  rw [prependFlattenTail_eq _ _ _ le_rfl,
    List.take_of_length_le (by simp), List.append_nil,
    G.evalWordLoop_toList k (PointPermute.wireWidth n q) q body 0 (Nat.zero_le _), hinit]
  simp [List.range_eq_range']

/-- The global-offset binary garbling scheme compiled from `G` over any circuit type `Fn` with a
projection `toConv : Fn → ConventionalCircuit`. -/
@[expose] def scheme {Fn : Type} (toConv : Fn → ConventionalCircuit) : Scheme Fn where
  inLen f := (toConv f).n
  outLen f := (toConv f).m
  size f := (toConv f).q
  ev f x := (toConv f).evalCirc x
  coinLen k n _ q := (k + 1) + (if G.hasGateCoin then n + q else n) * (k + 2)
  gb k f coins :=
    ⟨G.fnWord k (toConv f) coins, encInfoWord k (toConv f) coins,
      G.decInfoWord k (toConv f) coins⟩
  encode := projectiveEncode
  evalGarbled := G.evalWord
  decode := PointPermute.decodeWord

/-! ### Shared cursor-based evaluation lemmas -/

private theorem block_parts {w : ℕ} {a b cts more : List Bool} (d : Bool) (ha : a.length = w)
    (hb : b.length = w) :
    (a ++ b ++ [d] ++ cts ++ more).take w = a ∧
      ((a ++ b ++ [d] ++ cts ++ more).drop w).take w = b ∧
      (a ++ b ++ [d] ++ cts ++ more).getD (2 * w) false = d ∧
        (a ++ b ++ [d] ++ cts ++ more).drop (2 * w + 1) = cts ++ more := by
  subst ha
  simp only [List.append_assoc, List.cons_append]
  refine ⟨by simp, by simp [hb], ?_, ?_⟩
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
      List.getElem?_append_right (by omega)]
    simp [hb, two_mul]
  · simpa only [List.append_assoc, List.singleton_append, List.cons_append] using
      List.drop_left' (l₁ := a ++ b ++ [d]) (l₂ := cts ++ more)
        (by simp [hb, two_mul, Nat.add_assoc])

private theorem take_drop_flatten_ofFn {r len : ℕ} (rows : Fin r → List Bool)
    (hlen : ∀ i, (rows i).length = len) (more : List Bool) (i : Fin r) :
    (((List.ofFn rows).flatten ++ more).drop (i.val * len)).take len = rows i := by
  have htot := PointPermute.length_flatten_ofFn rows hlen
  have hle : i.val * len + len ≤ (List.ofFn rows).flatten.length := by
    rw [htot, ← Nat.succ_mul]
    exact Nat.mul_le_mul_right len i.isLt
  have hdrop : len ≤ ((List.ofFn rows).flatten.drop (i.val * len)).length := by
    rw [List.length_drop]
    omega
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length hdrop,
    ← List.take_append_of_le_length (l₂ := List.replicate len false) hdrop]
  exact BitString.listRow_flatten_ofFn rows hlen i

private theorem evalGate_take {k n s : ℕ} (blocks : Fin s → List Bool)
    (leftW rightW : Fin s → Wire n s) (A : Wire n s → BitString (k + 1) × Bool)
    (g : Fin s) (hl : (leftW g).toNat < n + g.val) (hr : (rightW g).toNat < n + g.val)
    (hgate :
      let w := PointPermute.wireWidth n s
      let hdr := BitString.lowBits w ((leftW g).toNat + 1) ++
        BitString.lowBits w ((rightW g).toNat + 1)
      (blocks g = hdr ++ [G.freeTag] ++ [] ∧ A (.gate g) = A (leftW g) + A (rightW g)) ∨
      (∃ rows : Fin G.numCt → List Bool,
        (∀ i, (rows i).length = k + 2) ∧
        blocks g = hdr ++ [!G.freeTag] ++ (List.ofFn rows).flatten ∧
        G.evalOut ⟨k, g, labelBits (A (leftW g)), labelBits (A (rightW g)), List.ofFn rows⟩ =
          labelBits (A (.gate g)))) :
    G.evalGate k (PointPermute.wireWidth n s) (List.ofFn blocks).flatten
        ((List.ofFn fun v : Fin (n + s) => labelBits (A (Wire.ofNat v v.isLt))).take (n + g.val),
          ((List.ofFn blocks).take g.val).flatten.length) g.val =
      ((List.ofFn fun v : Fin (n + s) => labelBits (A (Wire.ofNat v v.isLt))).take (n + g.val + 1),
        ((List.ofFn blocks).take (g.val + 1)).flatten.length) := by
  set w := PointPermute.wireWidth n s
  have hsize : n + s < 2 ^ w := Nat.lt_size_self _
  have hgs : g.val < s := g.isLt
  have hg : g.val < (List.ofFn blocks).length := by simp
  obtain ⟨tag, payload, hb, hcase⟩ : ∃ tag payload,
      blocks g = BitString.lowBits w ((leftW g).toNat + 1) ++
        BitString.lowBits w ((rightW g).toNat + 1) ++ [tag] ++ payload ∧
      ((tag = G.freeTag ∧ payload = [] ∧ A (.gate g) = A (leftW g) + A (rightW g)) ∨
        (tag = !G.freeTag ∧ ∃ rows : Fin G.numCt → List Bool,
          (∀ i, (rows i).length = k + 2) ∧ payload = (List.ofFn rows).flatten ∧
          G.evalOut ⟨k, g, labelBits (A (leftW g)), labelBits (A (rightW g)), List.ofFn rows⟩ =
            labelBits (A (.gate g)))) := by
    rcases hgate with ⟨hb, hA⟩ | ⟨rows, hlen, hb, hA⟩
    · exact ⟨G.freeTag, [], hb, .inl ⟨rfl, rfl, hA⟩⟩
    · exact ⟨!G.freeTag, (List.ofFn rows).flatten, hb, .inr ⟨rfl, rows, hlen, rfl, hA⟩⟩
  obtain ⟨hp₁, hp₂, hp₃, hp₄⟩ := block_parts tag (cts := payload)
    (more := ((List.ofFn blocks).drop (g.val + 1)).flatten)
    (BitString.length_lowBits w ((leftW g).toNat + 1))
    (BitString.length_lowBits w ((rightW g).toNat + 1))
  have hwire : (Wire.ofNat (n + g.val) (by omega) : Wire n s) = .gate g :=
    Wire.toNat_injective (by simp)
  rw [evalGate, List.drop_flatten_take _ hg, List.length_flatten_take_succ _ hg,
    List.getElem_ofFn, hb]
  dsimp only
  rw [hp₁, hp₂, hp₃, List.length_take, List.length_ofFn,
    PointPermute.boundedBinaryValue_reverse_lowBits (by omega) (by omega),
    PointPermute.boundedBinaryValue_reverse_lowBits (by omega) (by omega),
    Nat.add_sub_cancel, Nat.add_sub_cancel,
    PointPermute.getD_take_labels A (by omega) (by omega),
    PointPermute.getD_take_labels A (by omega) (by omega),
    Wire.ofNat_toNat, Wire.ofNat_toNat, List.take_add_one (i := n + g.val), List.getElem?_ofFn]
  simp only [Nat.add_lt_add_left hgs n, dite_true, Option.toList_some, hwire]
  rcases hcase with ⟨rfl, rfl, hA⟩ | ⟨rfl, rows, hlen, rfl, hA⟩
  · simp only [beq_self_eq_true, ↓reduceIte, hA, labelBits_add, List.length_append,
      BitString.length_lowBits, List.length_singleton, List.length_nil]
    exact Prod.ext rfl (by omega)
  · have hneq : ((!G.freeTag) == G.freeTag) = false := by cases G.freeTag <;> rfl
    simp only [hneq, Bool.false_eq_true, ↓reduceIte, List.map_range_eq_ofFn]
    have hcts : (List.ofFn fun i : Fin G.numCt =>
        ((BitString.lowBits w ((leftW g).toNat + 1) ++
            BitString.lowBits w ((rightW g).toNat + 1) ++ [!G.freeTag] ++
            (List.ofFn rows).flatten ++ ((List.ofFn blocks).drop (g.val + 1)).flatten).drop
          (2 * w + 1 + i.val * (k + 2))).take (k + 2)) = List.ofFn rows := by
      congr 1 with i
      rw [← List.drop_drop (i := i.val * (k + 2)) (j := 2 * w + 1), hp₄,
        take_drop_flatten_ofFn rows hlen]
    rw [hcts, hA]
    simp only [List.length_append, BitString.length_lowBits, List.length_singleton,
      PointPermute.length_flatten_ofFn rows hlen]
    exact Prod.ext rfl (by omega)

/-- **Shared evaluator correctness on tagged gate blocks.** When `A` agrees with `X` on input wires
and every block `blocks g` encodes two earlier wires `leftW g`, `rightW g` with either the free tag
and no ciphertexts (for a gate summing its arguments) or `!G.freeTag` and `G.numCt` ciphertext
words of length `k + 2` evaluated by `G.evalOut` to `labelBits (A (.gate g))`, `G.evalWord`
returns the flattened output labels of `A`. -/
theorem evalWord_encFn {k n m s : ℕ} {outputs : Fin m → Wire n s}
    (blocks : Fin s → List Bool) (leftW rightW : Fin s → Wire n s)
    (X : Fin n → BitString (k + 1) × Bool) (A : Wire n s → BitString (k + 1) × Bool)
    (hinit : ∀ i : Fin n, A (.input i) = X i)
    (hout : ∀ o : Fin m, (outputs o).toNat = n + s - m + o.val)
    (hleft : ∀ g : Fin s, (leftW g).toNat < n + g.val)
    (hright : ∀ g : Fin s, (rightW g).toNat < n + g.val)
    (hgate : ∀ g : Fin s,
      let w := PointPermute.wireWidth n s
      let hdr := BitString.lowBits w ((leftW g).toNat + 1) ++
        BitString.lowBits w ((rightW g).toNat + 1)
      (blocks g = hdr ++ [G.freeTag] ++ [] ∧ A (.gate g) = A (leftW g) + A (rightW g)) ∨
      (∃ rows : Fin G.numCt → List Bool,
        (∀ i, (rows i).length = k + 2) ∧
        blocks g = hdr ++ [!G.freeTag] ++ (List.ofFn rows).flatten ∧
        G.evalOut ⟨k, g, labelBits (A (leftW g)), labelBits (A (rightW g)), List.ofFn rows⟩ =
          labelBits (A (.gate g)))) :
    G.evalWord (PointPermute.encFn ((k, n, m, s), (List.ofFn blocks).flatten))
        (List.ofFn fun i => labelBits (X i)).flatten =
      (List.ofFn fun o => labelBits (A (outputs o))).flatten := by
  simp only [evalWord, PointPermute.fnDecoder.decode_enc]
  have hrow := PointPermute.listRows_flatten_labelBits_eq_take X A hinit
  let inv : ℕ → List (List Bool) × ℕ := fun g =>
    ((List.ofFn fun v : Fin (n + s) => labelBits (A (Wire.ofNat v v.isLt))).take (n + g),
      ((List.ofFn blocks).take g).flatten.length)
  let step := G.evalGate k (PointPermute.wireWidth n s) (List.ofFn blocks).flatten
  have hfold : (List.range s).foldl step (inv 0) = inv s := by
    have h := List.foldl_take_invariant (List.range s) step (inv 0) (fun g acc => acc = inv g) rfl
      (fun g hg _ h => by
        subst h
        have hgs : g < s := by simpa using hg
        simpa [inv, step, Nat.add_assoc] using
          G.evalGate_take blocks leftW rightW A ⟨g, hgs⟩ (hleft _) (hright _) (hgate _))
      s (by simp)
    rwa [List.take_of_length_le (by simp)] at h
  rw [show (BitString.listRows n (k + 2) (List.ofFn fun i => labelBits (X i)).flatten, 0) = inv 0
      by simp [inv, hrow], hfold]
  dsimp only [inv]
  rw [List.take_of_length_le (by simp)]
  exact congrArg List.flatten (PointPermute.drop_ofFn_labelBits_eq_outputs hout A)

end WordGadget

end Cslib.Crypto.Garbling.GateGadget
