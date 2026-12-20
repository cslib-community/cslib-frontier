/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.ROABP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.WordRAM.Time
public import CslibFrontier.Foundations.NumberTheory.PrimeCounting

/-!
# Core definitions and encodings for sparse-exponent Raz–Shpilka PIT

Defines the modular (`ModSparseROABP`) and signed-integer (`IntSparseROABP`) sparse-exponent
commutative read-once oblivious algebraic branching program (ROABP) instance types, their binary
Turing-machine encodings (`encModSparseROABP`, `encIntSparseROABP`), structural well-formedness
predicates (`ModSparseROABP.WellFormed`, `IntSparseROABP.WellFormed`), polynomial semantics,
Boolean-quotient reduction (`boolReducePoly`, `boolReduceLayers`, `ModSparseROABP.boolReduce`),
modular reduction (`IntSparseROABP.reduceMod`), and the externally pre-grouped Word-RAM stream
layout (`encodeModSparseROABP`), width contract (`FitsModROABPWidth`), and worst-case instruction
bound (`modSparseROABPTime`).

## Main definitions

* `Cslib.Algorithms.WordRAM.ROABP.SparseNatCellTerm`,
  `Cslib.Algorithms.WordRAM.ROABP.SparseIntCellTerm`: sparse matrix-layer monomial terms.
* `Cslib.Algorithms.WordRAM.ROABP.ModSparseROABP`,
  `Cslib.Algorithms.WordRAM.ROABP.IntSparseROABP`: modular and integer-coefficient sparse ROABP
  instances with raw binary encodings `encModSparseROABP` and `encIntSparseROABP`.
* `Cslib.Algorithms.WordRAM.ROABP.ModSparseROABP.WellFormed`,
  `Cslib.Algorithms.WordRAM.ROABP.IntSparseROABP.WellFormed`: structural well-formedness
  structures with named fields.
* `Cslib.Algorithms.WordRAM.ROABP.boolReduceLayers`,
  `Cslib.Algorithms.WordRAM.ROABP.ModSparseROABP.boolReduce`: multilinear Boolean-quotient
  layer reduction `X^e ↦ X` (`e ≥ 1`).
* `Cslib.Algorithms.WordRAM.ROABP.SparseRatROABPPIT`: integer-coefficient sparse ROABP identity
  testing language over `ℚ`.
* `Cslib.Algorithms.WordRAM.ROABP.encodeModSparseROABP`,
  `Cslib.Algorithms.WordRAM.ROABP.FitsModROABPWidth`,
  `Cslib.Algorithms.WordRAM.ROABP.modSparseROABPTime`: externally preprocessed (exponent-grouped,
  active-state-compressed, mod-`p`-reduced) single-word stream layout, width contract, and
  instruction bound for the pre-grouped Word-RAM core.
* `Cslib.Algorithms.WordRAM.ROABP.intCoeffBitBudget`,
  `Cslib.Algorithms.WordRAM.ROABP.crtNumPrimes`,
  `Cslib.Algorithms.WordRAM.ROABP.crtPrimeBound`: coefficient bit-length budget and Chebyshev
  multi-prime CRT bound for integer sparse ROABPs.

## Implementation notes

* `ModSparseROABP.WellFormed` and `IntSparseROABP.WellFormed` are `Prop`-valued `structure`s so
  callers access invariants by field name (`hwf.src_lt`, `hwf.order_nodup`, etc.) instead of
  positional conjunction projections.
* `encodeModSparseROABP` compresses active states (`activeStates`), deduplicates active exponents
  per layer (`layerActiveExps`), and reduces coefficients modulo `p` before Word-RAM execution;
  the multi-tape Turing machine lowering charges this preprocessing explicitly in polynomial time.
-/

public section

namespace Cslib.Algorithms.WordRAM.ROABP

open Cslib.WordRAM MvPolynomial
open _root_.Turing.MultiTapeTM

/-! ## Data types and binary encodings -/

/-- A sparse univariate term `coeff * X^exp` in entry `(row, col)` of a modular ROABP layer. -/
structure SparseNatCellTerm where
  /-- Source state index in `0, …, width - 1`. -/
  row : ℕ
  /-- Target state index in `0, …, width - 1`. -/
  col : ℕ
  /-- Exponent of the layer variable (encoded in binary). -/
  exp : ℕ
  /-- Nonnegative residue coefficient (encoded in binary). -/
  coeff : ℕ
  deriving DecidableEq, Repr

/-- Binary tuple encoding of `SparseNatCellTerm`. -/
enc_structure encSparseNatCellTerm : SparseNatCellTerm where
  row : encNat,
  col : encNat,
  exp : encNat,
  coeff : encNat

/-- A sparse univariate term `coeff * X^exp` in entry `(row, col)` of an integer ROABP layer. -/
structure SparseIntCellTerm where
  /-- Source state index in `0, …, width - 1`. -/
  row : ℕ
  /-- Target state index in `0, …, width - 1`. -/
  col : ℕ
  /-- Exponent of the layer variable (encoded in binary). -/
  exp : ℕ
  /-- Signed integer coefficient (encoded in sign-magnitude binary). -/
  coeff : ℤ
  deriving DecidableEq, Repr

/-- Binary tuple encoding of `SparseIntCellTerm`. -/
enc_structure encSparseIntCellTerm : SparseIntCellTerm where
  row : encNat,
  col : encNat,
  exp : encNat,
  coeff : encIntBin

/-- Binary framed encoding of a modular sparse layer. -/
abbrev encSparseNatLayer : List SparseNatCellTerm ↪ List Bool :=
  encList encSparseNatCellTerm

/-- Binary framed encoding of a list of modular sparse layers. -/
abbrev encSparseNatLayerList : List (List SparseNatCellTerm) ↪ List Bool :=
  encList encSparseNatLayer

/-- Binary framed encoding of an integer sparse layer. -/
abbrev encSparseIntLayer : List SparseIntCellTerm ↪ List Bool :=
  encList encSparseIntCellTerm

/-- Binary framed encoding of a list of integer sparse layers. -/
abbrev encSparseIntLayerList : List (List SparseIntCellTerm) ↪ List Bool :=
  encList encSparseIntLayer

/-- Binary framed encoding of a read-once variable order. -/
abbrev encVarOrder : List ℕ ↪ List Bool :=
  encList encNat

/-- A modular sparse-exponent commutative ROABP instance over `ZMod modulus`. -/
structure ModSparseROABP where
  /-- Prime modulus `p`. -/
  modulus : ℕ
  /-- Ambient number of variables `n`. -/
  numVars : ℕ
  /-- Declared matrix width `w`. -/
  width : ℕ
  /-- Source state index `src < width`. -/
  src : ℕ
  /-- Sink state index `snk < width`. -/
  snk : ℕ
  /-- Read-once variable order `order` of length equal to `layers.length`. -/
  order : List ℕ
  /-- Sparse layer matrices aligned with `order`. -/
  layers : List (List SparseNatCellTerm)
  deriving DecidableEq, Repr

/-- Binary tuple encoding of `ModSparseROABP`. -/
enc_structure encModSparseROABP : ModSparseROABP where
  modulus : encNat,
  numVars : encNat,
  width : encNat,
  src : encNat,
  snk : encNat,
  order : encVarOrder,
  layers : encSparseNatLayerList

/-- An integer-coefficient sparse-exponent commutative ROABP instance over `ℚ` (via `ℤ ↪ ℚ`). -/
structure IntSparseROABP where
  /-- Ambient number of variables `n`. -/
  numVars : ℕ
  /-- Declared matrix width `w`. -/
  width : ℕ
  /-- Source state index `src < width`. -/
  src : ℕ
  /-- Sink state index `snk < width`. -/
  snk : ℕ
  /-- Read-once variable order `order` of length equal to `layers.length`. -/
  order : List ℕ
  /-- Sparse integer layer matrices aligned with `order`. -/
  layers : List (List SparseIntCellTerm)
  deriving DecidableEq, Repr

/-- Binary tuple encoding of `IntSparseROABP`. -/
enc_structure encIntSparseROABP : IntSparseROABP where
  numVars : encNat,
  width : encNat,
  src : encNat,
  snk : encNat,
  order : encVarOrder,
  layers : encSparseIntLayerList

/-! ## Structural well-formedness -/

/-- Structural well-formedness of a modular sparse ROABP. -/
structure ModSparseROABP.WellFormed (inst : ModSparseROABP) : Prop where
  /-- Source state index lies below `width`. -/
  src_lt : inst.src < inst.width
  /-- Sink state index lies below `width`. -/
  snk_lt : inst.snk < inst.width
  /-- Variable order and layer list have matching lengths. -/
  order_length_eq : inst.order.length = inst.layers.length
  /-- Each variable appears at most once in the order. -/
  order_nodup : inst.order.Nodup
  /-- Every variable in the order lies below `numVars`. -/
  order_lt : ∀ v ∈ inst.order, v < inst.numVars
  /-- Every sparse term's source and target states lie below `width`. -/
  terms_lt : ∀ L ∈ inst.layers, ∀ t ∈ L, t.row < inst.width ∧ t.col < inst.width

/-- Structural well-formedness of an integer sparse ROABP. -/
structure IntSparseROABP.WellFormed (inst : IntSparseROABP) : Prop where
  /-- Source state index lies below `width`. -/
  src_lt : inst.src < inst.width
  /-- Sink state index lies below `width`. -/
  snk_lt : inst.snk < inst.width
  /-- Variable order and layer list have matching lengths. -/
  order_length_eq : inst.order.length = inst.layers.length
  /-- Each variable appears at most once in the order. -/
  order_nodup : inst.order.Nodup
  /-- Every variable in the order lies below `numVars`. -/
  order_lt : ∀ v ∈ inst.order, v < inst.numVars
  /-- Every sparse term's source and target states lie below `width`. -/
  terms_lt : ∀ L ∈ inst.layers, ∀ t ∈ L, t.row < inst.width ∧ t.col < inst.width

/-! ## Polynomial semantics and Boolean quotient -/

/-- Evaluate a sparse layer list to a `w × w` univariate polynomial matrix over any semiring `R`. -/
noncomputable abbrev evalSparseLayer {R α : Type*} [Semiring R] (w : ℕ)
    (row col exp : α → ℕ) (coeff : α → R) (terms : List α) :
    Matrix (Fin w) (Fin w) (Polynomial R) :=
  Matrix.of fun r c =>
    (terms.map fun t =>
      if row t = r.val ∧ col t = c.val then
        AddMonoidAlgebra.single (exp t) (coeff t)
      else 0).sum

/-- Evaluate a sparse modular layer list to a `w × w` univariate polynomial matrix over `ZMod p`. -/
@[expose] noncomputable def evalSparseNatLayer (p w : ℕ) (terms : List SparseNatCellTerm) :
    Matrix (Fin w) (Fin w) (Polynomial (ZMod p)) :=
  evalSparseLayer w (·.row) (·.col) (·.exp) (fun t => (t.coeff : ZMod p)) terms

/-- Evaluate a sparse integer layer list to a `w × w` univariate polynomial matrix over `ℤ`. -/
@[expose] noncomputable def evalSparseIntLayer (w : ℕ) (terms : List SparseIntCellTerm) :
    Matrix (Fin w) (Fin w) (Polynomial ℤ) :=
  evalSparseLayer w (·.row) (·.col) (·.exp) (·.coeff) terms

/-- Multivariate layer matrix for variable `v` in a modular sparse ROABP. -/
@[expose] noncomputable def sparseNatLayerMvMatrix (p n w : ℕ) (v : ℕ)
    (terms : List SparseNatCellTerm) :
    Matrix (Fin w) (Fin w) (MvPolynomial (Fin n) (ZMod p)) :=
  if hv : v < n then
    (evalSparseNatLayer p w terms).map
      (Polynomial.aeval (X ⟨v, hv⟩ : MvPolynomial (Fin n) (ZMod p)))
  else 1

/-- Multivariate layer matrix for variable `v` in an integer sparse ROABP. -/
@[expose] noncomputable def sparseIntLayerMvMatrix (n w : ℕ) (v : ℕ)
    (terms : List SparseIntCellTerm) :
    Matrix (Fin w) (Fin w) (MvPolynomial (Fin n) ℤ) :=
  if hv : v < n then
    (evalSparseIntLayer w terms).map
      (Polynomial.aeval (X ⟨v, hv⟩ : MvPolynomial (Fin n) ℤ))
  else 1

/-- Multivariate polynomial over `ZMod inst.modulus` denoted by a modular sparse ROABP. -/
@[expose] noncomputable def ModSparseROABP.toMvPolynomial (inst : ModSparseROABP) :
    MvPolynomial (Fin inst.numVars) (ZMod inst.modulus) :=
  if h : inst.src < inst.width ∧ inst.snk < inst.width then
    ((inst.order.zip inst.layers).map fun pair =>
      sparseNatLayerMvMatrix inst.modulus inst.numVars inst.width pair.fst pair.snd).prod
      ⟨inst.src, h.left⟩ ⟨inst.snk, h.right⟩
  else 0

/-- Boolean evaluation of a modular sparse ROABP at `b : Fin inst.numVars → Bool`. -/
@[expose] noncomputable def ModSparseROABP.evalBool (inst : ModSparseROABP)
    (b : Fin inst.numVars → Bool) : ZMod inst.modulus :=
  MvPolynomial.eval (fun i => if b i then (1 : ZMod inst.modulus) else 0) inst.toMvPolynomial

/-- Multivariate polynomial over `ℤ` denoted by an integer sparse ROABP. -/
@[expose] noncomputable def IntSparseROABP.toIntMvPolynomial (inst : IntSparseROABP) :
    MvPolynomial (Fin inst.numVars) ℤ :=
  if h : inst.src < inst.width ∧ inst.snk < inst.width then
    ((inst.order.zip inst.layers).map fun pair =>
      sparseIntLayerMvMatrix inst.numVars inst.width pair.fst pair.snd).prod
      ⟨inst.src, h.left⟩ ⟨inst.snk, h.right⟩
  else 0

/-- Multivariate polynomial over `ℚ` denoted by an integer sparse ROABP. -/
@[expose] noncomputable def IntSparseROABP.toRatMvPolynomial (inst : IntSparseROABP) :
    MvPolynomial (Fin inst.numVars) ℚ :=
  MvPolynomial.map (Int.castRingHom ℚ) inst.toIntMvPolynomial

/-- Boolean-quotient reduction `X^e ↦ X` (`e ≥ 1`) of a univariate polynomial. -/
@[expose] noncomputable def boolReducePoly {R : Type*} [CommRing R] (p : Polynomial R) :
    Polynomial R :=
  Polynomial.C (p.eval 0) + Polynomial.C (p.eval 1 - p.eval 0) * Polynomial.X

/-- Apply `boolReducePoly` entrywise to every layer matrix of an ROABP. -/
@[expose] noncomputable def boolReduceLayers {R : Type*} [CommRing R] {n w : ℕ}
    (M : Fin n → Matrix (Fin w) (Fin w) (Polynomial R)) :
    Fin n → Matrix (Fin w) (Fin w) (Polynomial R) :=
  fun i => (M i).map boolReducePoly

/-- Reduce a single sparse modular term modulo `X^2 - X`. -/
@[expose] def boolReduceNatTerm (t : SparseNatCellTerm) : SparseNatCellTerm :=
  { t with exp := if t.exp = 0 then 0 else 1 }

/-- Reduce every layer of a modular sparse ROABP modulo `X^2 - X`. -/
@[expose] def ModSparseROABP.boolReduce (inst : ModSparseROABP) : ModSparseROABP :=
  { inst with layers := inst.layers.map (List.map boolReduceNatTerm) }

/-- Reduce an integer sparse ROABP modulo `p`. -/
@[expose] def IntSparseROABP.reduceMod (inst : IntSparseROABP) (p : ℕ) : ModSparseROABP where
  modulus := p
  numVars := inst.numVars
  width := inst.width
  src := inst.src
  snk := inst.snk
  order := inst.order
  layers := inst.layers.map (List.map fun t =>
    { row := t.row, col := t.col, exp := t.exp, coeff := (t.coeff % (p : ℤ)).toNat })

/-- Integer-coefficient sparse ROABP polynomial identity testing language over `ℚ`. -/
@[expose] def SparseRatROABPPIT : Set IntSparseROABP :=
  {inst | inst.WellFormed ∧ inst.toRatMvPolynomial = 0}

/-! ## WordRAM encoding, width contract, and time bound -/

/-- Deduplicated list of states referenced by `src`, `snk`, and all layer terms. -/
@[expose] def ModSparseROABP.activeStates (inst : ModSparseROABP) : List ℕ :=
  (inst.src :: inst.snk ::
    (inst.layers.flatten.flatMap fun t => [t.row, t.col])).eraseDupsBy
      (fun a b => decide (a = b))

/-- Effective active state width `≤ min inst.width (2 + 2 * totalTerms)`. -/
@[expose] def ModSparseROABP.effWidth (inst : ModSparseROABP) : ℕ :=
  inst.activeStates.length

/-- Deduplicated active exponents of a single sparse layer. -/
@[expose] def layerActiveExps (terms : List SparseNatCellTerm) : List ℕ :=
  (terms.map fun t => t.exp).eraseDupsBy (fun a b => decide (a = b))

/-- Maximum number of distinct active exponents across all layers. -/
@[expose] def ModSparseROABP.maxActiveExps (inst : ModSparseROABP) : ℕ :=
  (inst.layers.map fun L => (layerActiveExps L).length).foldl max 0

/-- Total number of sparse terms across all layers. -/
@[expose] def ModSparseROABP.totalTerms (inst : ModSparseROABP) : ℕ :=
  (inst.layers.map List.length).sum

/-- Encode a single layer grouped by active exponent using compressed state indices. -/
@[expose] def encodeGroupedLayer (p : ℕ) (states : List ℕ) (terms : List SparseNatCellTerm) :
    List ℕ :=
  let exps := layerActiveExps terms
  exps.length ::
    (exps.flatMap fun e =>
      let grp := terms.filter fun t => decide (t.exp = e)
      grp.length :: (grp.flatMap fun t =>
        [states.idxOf t.row, states.idxOf t.col, t.coeff % p]))

/-- Externally preprocessed single-word stream layout for the pre-grouped Word-RAM core
`sparseRazShpilkaProgram`: performs arbitrary-exponent grouping (`layerActiveExps`, `filter`),
active-state compression (`activeStates`, `states.idxOf`), and modular reduction (`t.coeff % p`)
outside the Word-RAM in `0` instructions, stripping raw exponent values and unused `width`
magnitudes from the stream. Charged in polynomial time on the multi-tape TM by
`encodeModSparseROABP_polyTime`. -/
@[expose] def encodeModSparseROABP (inst : ModSparseROABP) : List ℕ :=
  let states := inst.activeStates
  [inst.modulus, states.length, states.idxOf inst.src, states.idxOf inst.snk, inst.layers.length] ++
    (inst.layers.flatMap (encodeGroupedLayer inst.modulus states))

/-- Single-word width contract for the pre-grouped Word-RAM core `sparseRazShpilkaProgram` on
`encodeModSparseROABP inst`: every residue product `p^2`, grouped-stream word, and
`O(effWidth^2)` workspace address fits in an `ω`-bit word (independent of raw exponent magnitudes
and unused `width`, which `encodeModSparseROABP` strips externally). -/
@[expose] def FitsModROABPWidth (inst : ModSparseROABP) (ω : ℕ) : Prop :=
  Fits ω (inst.modulus * inst.modulus + 4 * inst.modulus +
    3 * inst.effWidth * inst.effWidth + 2 * inst.effWidth +
    (encodeModSparseROABP inst).length + 32)

/-- Explicit worst-case instruction bound for the pre-grouped Word-RAM core
`sparseRazShpilkaProgram` starting from `State.init (encodeModSparseROABP inst)`; does not charge
the external exponent grouping, active-state compression, or modular reduction performed by
`encodeModSparseROABP`. -/
@[expose] def modSparseROABPTime (inst : ModSparseROABP) : ℕ :=
  let L := inst.layers.length
  let w := inst.effWidth
  let s := inst.maxActiveExps
  let m := inst.totalTerms
  let lp := Nat.log 2 inst.modulus + 1
  L * (64 * w * w * w * s + 32 * w * w * s + 64 * w * w + 32 * w * lp + 64 * w + 64) +
    32 * m * w + 64 * w * w + 64 * w + 128

/-! ## Multi-prime CRT bit budget and Chebyshev prime bound -/

/-- Sum of bit-lengths `t.coeff.natAbs.size + 1` over all integer terms (in unary). -/
@[expose] def intCoeffBitBudget (inst : IntSparseROABP) : ℕ :=
  (inst.layers.map fun L => (L.map fun t => t.coeff.natAbs.size + 1).sum).sum

/-- Number of primes needed to certify `inst.toIntMvPolynomial = 0` via CRT. -/
@[expose] def crtNumPrimes (inst : IntSparseROABP) : ℕ :=
  inst.layers.length * (inst.width.size + intCoeffBitBudget inst) + 1

/-- Explicit Chebyshev prime upper bound guaranteeing at least `crtNumPrimes inst` primes. -/
@[expose] def crtPrimeBound (inst : IntSparseROABP) : ℕ :=
  Nat.chebyshevPrimeBound (crtNumPrimes inst)

end Cslib.Algorithms.WordRAM.ROABP
