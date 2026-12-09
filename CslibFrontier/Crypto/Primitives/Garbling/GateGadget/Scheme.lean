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

* `Cslib.Crypto.Garbling.GateGadget.labelBits_atLevel`: `hashWord` agrees with `CCR.atLevel`.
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

/-- An entry of a prefix of the label words of a typed wire labelling. -/
theorem getD_take_labels {n s k : ℕ} (A : Wire n s → BitString (k + 1) × Bool) {j i : ℕ}
    (hij : i < j) (hj : j ≤ n + s) :
    ((List.ofFn fun v : Fin (n + s) =>
      labelBits (A (Wire.ofNat v v.isLt))).take j).getD i [] =
        labelBits (A (Wire.ofNat i (hij.trans_le hj))) := by
  have hi : i < n + s := hij.trans_le hj
  simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hij, hi]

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
    {s : ℕ} (hs : s ≤ t.q) :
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
    have hsq : s < t.q := hs
    let g : Fin sz := ⟨s, hsz ▸ hsq⟩
    have hgate : (Wire.ofNat (t.n + s) (by omega) : Wire t.n sz) = .gate g :=
      Wire.toNat_injective (by simp [g])
    rw [topoFold, dite_eq_left hsq, ih hsq.le, ← Nat.add_assoc, List.take_add_one,
      List.getElem?_ofFn]
    simp only [show t.n + s < t.n + sz by omega, dite_true, Option.toList_some, hgate]
    congr 1
    have hAs := hA_lt ⟨s, hsq⟩
    have hBs := hB_lt ⟨s, hsq⟩
    rw [getD_take_labels W hAs (by omega), getD_take_labels W hBs (by omega)]
    exact congrArg (· :: []) (hstep g (hAs.trans_le (by omega)) (hBs.trans_le (by omega)))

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

private theorem length_flatten_ofFn_const {r len : ℕ} (rows : Fin r → List Bool)
    (hlen : ∀ i, (rows i).length = len) : (List.ofFn rows).flatten.length = r * len := by
  simp only [List.length_flatten, List.map_ofFn, Function.comp_def, hlen, List.sum_ofFn,
    Finset.sum_const, Finset.card_fin, smul_eq_mul]

private theorem take_drop_flatten_ofFn {r len : ℕ} (rows : Fin r → List Bool)
    (hlen : ∀ i, (rows i).length = len) (more : List Bool) (i : Fin r) :
    (((List.ofFn rows).flatten ++ more).drop (i.val * len)).take len = rows i := by
  have htot := length_flatten_ofFn_const rows hlen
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
    getD_take_labels A (by omega) (by omega), getD_take_labels A (by omega) (by omega),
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
      length_flatten_ofFn_const rows hlen]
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
