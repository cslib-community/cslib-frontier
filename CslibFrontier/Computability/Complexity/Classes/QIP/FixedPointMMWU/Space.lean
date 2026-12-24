/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Promise.Basic
public import CslibFrontier.Computability.Complexity.Classes.QIP.FixedPointMMWU
public import CslibFrontier.Computability.Complexity.Classes.Space
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure

import CslibFrontier.Computability.Complexity.Classes.QIP.FixedPointMMWU.Internal.SpaceDag
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolySpace.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Exponential
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Space Evaluation of the Fixed-Point `QIP(3)` MMWU Solver

This module proves that the computable finite-precision Gaussian-dyadic `QIP(3)` MMWU SDP gap
decider `Cslib.Quantum.qip3FpDecides`
(`CslibFrontier.Computability.Complexity.Classes.QIP.FixedPointMMWU`) runs in deterministic
polynomial space on native multi-tape Turing machines (`Turing.MultiTapeTM.ComputableInPolySpace`)
whenever the verifier's `p`-bit `QIP3FixedPointInput` is supplied by a polynomial-space entry
oracle (`Cslib.Quantum.QIP3PolySpaceOracle`) and the rational completeness/soundness thresholds
`c, s` are computable in polynomial space with an inverse-polynomial gap (following the MMWU and
quantum interactive proof frameworks of [AroraHazanKale2012], [KitaevWatrous2000], [Watrous2008],
and [Watrous2018]).

## Scope

This is an intermediate, oracle-parameterized step toward `QIP = PSPACE` (`ROADMAP.md`). It
evaluates `qip3FpDecides` in polynomial space on exponentially large `Fin dimV × Fin dimM`
registers by recursive entry-by-entry recomputation through the privately imported
`CslibFrontier.Computability.Complexity.Classes.QIP.FixedPointMMWU.Internal.SpaceDag` evaluator
(built on `Turing.MultiTapeTM.ComputableInSpaceWithOutput.recWith`). Every intermediate matrix
entry is a node of a polynomial-depth DAG of leaves, two-query combinators, and truncated-division
inner products over `GaussianInt` of depth `O(T * (K + m'))`.
`Cslib.Quantum.qip3FpSolver_entry_bounds` bounds every saved frame's bit length polynomially in the
encoded input length, while the local step machine's polynomial workspace is reused across calls.

Constructing a `QIP3PolySpaceOracle` from uniform quantum verifier circuits and proving uniform
`QIP(3) ⊆ PSPACE` or full polynomial-round `Cslib.Complexity.QIP ⊆ Cslib.Complexity.PSPACE` are
outside the scope of this module.

## Main definitions

* `Cslib.Quantum.encGaussianInt`: binary sign-magnitude encoding of `GaussianInt` as the framed
  pair `(z.re, z.im)` of `encIntBin` words.
* `Cslib.Quantum.QIP3EntryQuery`, `Cslib.Quantum.encQIP3EntryQuery`: binary-encoded matrix-entry
  coordinates `(rowV, rowM, colV, colM)` on `Fin dimV × Fin dimM`.
* `Cslib.Quantum.QIP3PolySpaceOracle`, `Cslib.Quantum.QIP3PolySpaceOracle.toInput`:
  polynomial-space entry-oracle contract for a family of `QIP3FixedPointInput` instances and the
  induced per-instance fixed-point input.

## Main results

* `Cslib.Quantum.encGaussianInt_apply`: unfolding of `encGaussianInt`.
* `Cslib.Quantum.computableInPolySpace_qip3FpPrecision`,
  `Cslib.Quantum.polyBounded_qip3FpPrecision`: polynomial-space computability and polynomial value
  bound for `qip3FpPrecision` on `Fin dimV` and `Fin dimM`.
* `Cslib.Quantum.computableInPolySpace_qip3FpDecides`: `qip3FpDecides` is computable in
  polynomial space for any `QIP3PolySpaceOracle` approximating a `QIPVerifier 3` on each instance
  with `0 < c - s ≤ 1` and polynomially bounded `qip3FpGapInv c s`.
* `Cslib.Complexity.mem_promiseClass_PSPACE_of_qip3Oracle`: any promise problem separated by a
  family of `QIPVerifier 3` instances with a polynomial-space entry oracle and inverse-polynomial
  rational gap lies in `promiseClass (PSPACE enc)`.

## References

* [S. Arora, E. Hazan, S. Kale, *The Multiplicative Weights Update Method: a Meta-Algorithm and
  Applications*][AroraHazanKale2012]
* [A. Kitaev, J. Watrous, *Parallelization, Amplification, and Exponential Time Simulation of
  Quantum Interactive Proof Systems*][KitaevWatrous2000]
* [J. Watrous, *Quantum Computational Complexity*][Watrous2008]
* [J. Watrous, *The Theory of Quantum Information*][Watrous2018]
-/

public section

namespace Cslib.Quantum

open Finset _root_.Matrix Turing.MultiTapeTM
open Cslib.Matrix.GaussianDyadic Cslib.Matrix.MMWU
open Cslib.Quantum.FixedPointMMWU.Internal
open Cslib.ForMathlib.Matrix (l2_opNorm_le_one_of_mem_unitaryGroup)
open scoped Matrix.Norms.L2Operator Kronecker

/-! ### Public Encodings, Entry-Oracle Contract, and Precision Certificates -/

/-- Binary sign-magnitude encoding of a Gaussian integer `z : GaussianInt` as the framed pair
`(z.re, z.im)` using `encIntBin` for each component. -/
@[expose] def encGaussianInt : GaussianInt ↪ List Bool where
  toFun z := encProd encIntBin encIntBin (z.re, z.im)
  inj' _ _ h :=
    Zsqrtd.ext (congrArg Prod.fst ((encProd encIntBin encIntBin).injective h))
      (congrArg Prod.snd ((encProd encIntBin encIntBin).injective h))

/-- Unfolding of `encGaussianInt` as a framed pair of binary integers. -/
@[simp] theorem encGaussianInt_apply (z : GaussianInt) :
    encGaussianInt z = encProd encIntBin encIntBin (z.re, z.im) := rfl

/-- Coordinates of a single entry of a verifier-step matrix on `Fin dimV × Fin dimM`. -/
structure QIP3EntryQuery where
  /-- Row index in the verifier private register. -/
  rowV : ℕ
  /-- Row index in the message register. -/
  rowM : ℕ
  /-- Column index in the verifier private register. -/
  colV : ℕ
  /-- Column index in the message register. -/
  colM : ℕ

/-- Right-nested framed binary encoding of `QIP3EntryQuery`: `rowV`, `rowM`, `colV`, `colM` in
declaration order, each encoded with `encNat`. -/
enc_structure encQIP3EntryQuery : QIP3EntryQuery where
  rowV : encNat, rowM : encNat, colV : encNat, colM : encNat

/-- Polynomial-space entry oracle specifying a family of `QIP3FixedPointInput` instances on
`Fin (dimV a)` and `Fin (dimM a)`. Dimensions and indices are encoded in binary (`encNat`), so
register dimensions may be exponential in `(enc a).length`. -/
structure QIP3PolySpaceOracle {α : Type} (enc : α ↪ List Bool) where
  /-- Dimension of the verifier private register. -/
  dimV : α → ℕ
  /-- Dimension of the message register. -/
  dimM : α → ℕ
  /-- Index of the initial verifier private basis state. -/
  v0 : α → ℕ
  /-- The initial private basis state lies within `Fin (dimV a)`. -/
  v0_lt : ∀ a, v0 a < dimV a
  /-- Membership predicate for the accepting subset of `Fin (dimV a)`. -/
  acc : α → ℕ → Bool
  /-- Entry oracle for the fixed-point approximation to `step 0`. -/
  step0 : α → QIP3EntryQuery → GaussianInt
  /-- Entry oracle for the fixed-point approximation to `step 1`. -/
  step1 : α → QIP3EntryQuery → GaussianInt
  /-- `dimV` is computable in polynomial space in binary. -/
  computableInPolySpace_dimV : ComputableInPolySpace dimV enc encNat
  /-- `dimM` is computable in polynomial space in binary. -/
  computableInPolySpace_dimM : ComputableInPolySpace dimM enc encNat
  /-- `v0` is computable in polynomial space in binary. -/
  computableInPolySpace_v0 : ComputableInPolySpace v0 enc encNat
  /-- `acc` is computable in polynomial space on binary indices. -/
  computableInPolySpace_acc :
    ComputableInPolySpace (fun q : α × ℕ => acc q.1 q.2) (encProd enc encNat) encBool
  /-- `step0` is computable in polynomial space on binary entry queries. -/
  computableInPolySpace_step0 :
    ComputableInPolySpace (fun q : α × QIP3EntryQuery => step0 q.1 q.2)
      (encProd enc encQIP3EntryQuery) encGaussianInt
  /-- `step1` is computable in polynomial space on binary entry queries. -/
  computableInPolySpace_step1 :
    ComputableInPolySpace (fun q : α × QIP3EntryQuery => step1 q.1 q.2)
      (encProd enc encQIP3EntryQuery) encGaussianInt

/-- The `QIP3FixedPointInput` on `Fin (O.dimV a)` and `Fin (O.dimM a)` represented by `O` at `a`. -/
@[expose] def QIP3PolySpaceOracle.toInput {α : Type} {enc : α ↪ List Bool}
    (O : QIP3PolySpaceOracle enc) (a : α) :
    QIP3FixedPointInput (Fin (O.dimV a)) (Fin (O.dimM a)) where
  v0 := ⟨O.v0 a, O.v0_lt a⟩
  acc := univ.filter fun v => O.acc a v.val = true
  step0 r c := O.step0 a ⟨r.1.val, r.2.val, c.1.val, c.2.val⟩
  step1 r c := O.step1 a ⟨r.1.val, r.2.val, c.1.val, c.2.val⟩

/-- The fixed-point precision `qip3FpPrecision (Fin (dV a)) (Fin (dM a)) (c a) (s a)` is computable
in polynomial space in binary whenever `dV`, `dM`, `c`, and `s` are. -/
theorem computableInPolySpace_qip3FpPrecision {α : Type} {enc : α ↪ List Bool}
    {dV dM : α → ℕ} {c s : α → ℚ}
    (hdV : ComputableInPolySpace dV enc encNat) (hdM : ComputableInPolySpace dM enc encNat)
    (hc : ComputableInPolySpace c enc encRat) (hs : ComputableInPolySpace s enc encRat) :
    ComputableInPolySpace (fun a => qip3FpPrecision (Fin (dV a)) (Fin (dM a)) (c a) (s a))
      enc encNat := by
  have h := psMap polyTime_qip3FpPrecision (hdV.prod (hdM.prod (hc.prod hs)))
  exact h.congr fun _ => rfl

/-- The fixed-point precision `qip3FpPrecision (Fin (dV a)) (Fin (dM a)) (c a) (s a)` is
polynomially bounded in `sz` whenever the binary bit-lengths of `dV` and `dM` and the inverse-gap
bound `qip3FpGapInv (c a) (s a)` are polynomially bounded and `|c a - s a| ≤ 1`. (An upper bound on
`|c a - s a|` is required because `qip3FpRadius` scales quadratically in `c a - s a`.) -/
theorem polyBounded_qip3FpPrecision {α : Type*} {sz dV dM : α → ℕ} {c s : α → ℚ}
    (hdV : PolyBounded sz fun a => (dV a).size)
    (hdM : PolyBounded sz fun a => (dM a).size)
    (hgap_le : ∀ a, |c a - s a| ≤ 1)
    (hgap : PolyBounded sz fun a => qip3FpGapInv (c a) (s a)) :
    PolyBounded sz fun a => qip3FpPrecision (Fin (dV a)) (Fin (dM a)) (c a) (s a) := by
  obtain ⟨_, _, _, _, _, hp⟩ := polyBounded_all_params hdV hdM hgap_le hgap
  exact hp

/-! ### Oracle-Backed MMWU DAG, Specification, and Entry-Level Identities -/

section MMWUSoundness

private theorem gTdiv_one (z : GaussianInt) : gTdiv z 1 = z := by
  apply Zsqrtd.ext <;> simp [gTdiv]

private theorem sum_fin_prod_eq_range {M : Type*} [AddCommMonoid M] (a b : ℕ)
    (f : ℕ → ℕ → M) :
    (∑ x : Fin a × Fin b, f x.1.val x.2.val) =
      ∑ ℓ ∈ range (a * b), f (ℓ / b) (ℓ % b) := by
  rw [← finProdFinEquiv.symm.sum_comp, ← Fin.sum_univ_eq_sum_range (fun ℓ => f (ℓ / b) (ℓ % b))]
  rfl

private theorem sum_range_two_mul {M : Type*} [AddCommMonoid M] (d : ℕ) (f g : ℕ → M) :
    (∑ ℓ ∈ range (2 * d), if ℓ < d then f ℓ else g (ℓ - d)) =
      (∑ ℓ ∈ range d, f ℓ) + ∑ ℓ ∈ range d, g ℓ := by
  rw [two_mul, sum_range_add]
  congr 1
  · exact sum_congr rfl fun ℓ hℓ => ite_eq_left (mem_range.mp hℓ)
  · refine sum_congr rfl fun ℓ _ => ?_
    rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]

private def jobLeafVal {α : Type} {enc : α ↪ List Bool} (O : QIP3PolySpaceOracle enc)
    (a : α) (sp : SolverParams) (j : Job) : GaussianInt :=
  match j.tag with
  | .constOne => 1
  | .step1AccStar =>
    if O.acc a (j.i / sp.dM) then
      star (O.step1 a ⟨j.i / sp.dM, j.i % sp.dM, j.j / sp.dM, j.j % sp.dM⟩)
    else 0
  | .step1Entry => O.step1 a ⟨j.i / sp.dM, j.i % sp.dM, j.j / sp.dM, j.j % sp.dM⟩
  | .step0Pair =>
    O.step0 a ⟨j.i / sp.dM, j.k, sp.v0, j.i % sp.dM⟩ *
      star (O.step0 a ⟨j.j / sp.dM, j.k, sp.v0, j.j % sp.dM⟩)
  | .expTerm => if j.i = j.j then (sp.twoP : GaussianInt) else 0
  | _ => 0

private def mmwuDagOf {α : Type} {enc : α ↪ List Bool} (O : QIP3PolySpaceOracle enc)
    (sp : α → SolverParams) : DotBinDag α Job where
  mode _ j := jobMode j
  leafVal a j := jobLeafVal O a (sp a) j
  binQ1 a j := jobBinQ1 (sp a) j
  binQ2 a j z := jobBinQ2 (sp a) j z
  binFinish a j z₁ z₂ := jobBinFinish (sp a) j z₁ z₂
  dotLen a j := jobDotLen (sp a) j
  dotQL a j ℓ := jobDotQL (sp a) j ℓ
  dotQR a j ℓ := jobDotQR (sp a) j ℓ
  dotDiv a j := jobDotDiv (sp a) j

private abbrev mmwuDag {α : Type} {enc : α ↪ List Bool} (O : QIP3PolySpaceOracle enc)
    (c s : α → ℚ) : DotBinDag α Job :=
  mmwuDagOf O fun a => mkSolverParams (O.dimV a) (O.dimM a) (O.v0 a) (c a) (s a)

private def getFin {n : ℕ} (A : Matrix (Fin n) (Fin n) GaussianInt) (i j : ℕ) : GaussianInt :=
  if hi : i < n then if hj : j < n then A ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0

private def getVM {dV dM : ℕ}
    (A : Matrix (Fin dV × Fin dM) (Fin dV × Fin dM) GaussianInt) (i j : ℕ) : GaussianInt :=
  if hi : i < dV * dM then
    if hj : j < dV * dM then
      A (finProdFinEquiv.symm ⟨i, hi⟩) (finProdFinEquiv.symm ⟨j, hj⟩)
    else 0
  else 0

private def getSide {dV dM : ℕ}
    (A₁ : Matrix (Fin dV × Fin dM) (Fin dV × Fin dM) GaussianInt)
    (A₂ : Matrix (Fin dM) (Fin dM) GaussianInt) (side : Bool) (i j : ℕ) : GaussianInt :=
  if side then getFin A₂ i j else getVM A₁ i j

private def chan1PreMat {dV dM : ℕ} (inp : QIP3FixedPointInput (Fin dV) (Fin dM)) (p : ℕ)
    (σ : Matrix (Fin dM) (Fin dM) GaussianInt) :
    Matrix (Fin dV × Fin dM) (Fin dV × Fin dM) GaussianInt :=
  let ketP : Matrix (Fin dV) (Fin dV) GaussianInt :=
    Matrix.diagonal fun v => if v = inp.v0 then 1 else 0
  fpMatDiv ((2 : ℕ) ^ (2 * p) : ℤ) (inp.step0 * (ketP ⊗ₖ σ) * inp.step0ᴴ)

private def roundDiff {dV dM : ℕ} (inp : QIP3FixedPointInput (Fin dV) (Fin dM)) (c s : ℚ)
    (t : ℕ) : Matrix (Fin dV) (Fin dV) GaussianInt :=
  let p := qip3FpPrecision (Fin dV) (Fin dM) c s
  let r := qip3FpRound inp c s t
  partialTraceRight r.xi - qip3FpChannel1 inp p r.sigma

private def gain1Mat {dV dM : ℕ} (inp : QIP3FixedPointInput (Fin dV) (Fin dM)) (c s : ℚ)
    (t : ℕ) : Matrix (Fin dV × Fin dM) (Fin dV × Fin dM) GaussianInt :=
  let p := qip3FpPrecision (Fin dV) (Fin dM) c s
  let r := qip3FpRound inp c s t
  if (r.acceptInt : ℚ) / (2 : ℚ) ^ p < (c + s) / 2 + (c - s) ^ 2 / 256 then
    qip3FpAcceptOp inp p
  else -(r.signObs ⊗ₖ (1 : Matrix (Fin dM) (Fin dM) GaussianInt))

private def gain2Mat {dV dM : ℕ} (inp : QIP3FixedPointInput (Fin dV) (Fin dM)) (c s : ℚ)
    (t : ℕ) : Matrix (Fin dM) (Fin dM) GaussianInt :=
  let p := qip3FpPrecision (Fin dV) (Fin dM) c s
  let r := qip3FpRound inp c s t
  if (r.acceptInt : ℚ) / (2 : ℚ) ^ p < (c + s) / 2 + (c - s) ^ 2 / 256 then 0
  else qip3FpInitChannelAdjoint inp p r.signObs

private def jobSpec {α : Type} {enc : α ↪ List Bool} (O : QIP3PolySpaceOracle enc)
    (c s : α → ℚ) (a : α) (j : Job) : GaussianInt :=
  let dV := O.dimV a
  let dM := O.dimM a
  let inp := O.toInput a
  let p := qip3FpPrecision (Fin dV) (Fin dM) (c a) (s a)
  let T := qip3FpRounds (Fin dV) (Fin dM) (c a) (s a)
  let sp := mkSolverParams dV dM (O.v0 a) (c a) (s a)
  let ac := qip3FpAcc inp (c a) (s a) j.t
  let r := qip3FpRound inp (c a) (s a) j.t
  let nsZ := (fpNewtonSchulzStep p)^[j.k] r.signInit
  match j.tag with
  | .constOne | .step1AccStar | .step1Entry | .step0Pair => jobLeafVal O a sp j
  | .acceptOp => getVM (qip3FpAcceptOp inp p) j.i j.j
  | .sum => getSide ac.sum₁ ac.sum₂ j.side j.i j.j
  | .logPot => getSide r.logPot₁ r.logPot₂ j.side j.i j.j
  | .expTerm =>
    getSide ((fpExpTruncStep p r.logPot₁)^[j.k] (fpExpTruncInit p)).term
      ((fpExpTruncStep p r.logPot₂)^[j.k] (fpExpTruncInit p)).term j.side j.i j.j
  | .weight => getSide r.weight₁ r.weight₂ j.side j.i j.j
  | .weightTrace => if j.side then r.weight₂.trace else r.weight₁.trace
  | .state => getSide r.xi r.sigma j.side j.i j.j
  | .ptXi => getFin (partialTraceRight r.xi) j.i j.j
  | .chan1Pre => getVM (chan1PreMat inp p r.sigma) (j.i * dM + j.k) (j.j * dM + j.k)
  | .chan1 => getFin (qip3FpChannel1 inp p r.sigma) j.i j.j
  | .diff => getFin (roundDiff inp (c a) (s a) j.t) j.i j.j
  | .ns => getFin nsZ j.i j.j
  | .nsSq => getFin (nsZ * nsZ) j.i j.j
  | .nsCube => getFin (nsZ * nsZ * nsZ) j.i j.j
  | .signObs => getFin r.signObs j.i j.j
  | .initAdj => getFin (qip3FpInitChannelAdjoint inp p r.signObs) j.i j.j
  | .acceptInt => gTdiv (qip3FpAcceptOp inp p * r.xi).trace ((2 : ℕ) ^ p : ℤ)
  | .traceNormInt => gTdiv (r.signObs * roundDiff inp (c a) (s a) j.t).trace ((2 : ℕ) ^ p : ℤ)
  | .gain => getSide (gain1Mat inp (c a) (s a) j.t) (gain2Mat inp (c a) (s a) j.t) j.side j.i j.j
  | .roundOk => if qip3FpRoundAccepts inp (c a) (s a) j.t then 1 else 0
  | .decides => ∑ t ∈ range T, if qip3FpRoundAccepts inp (c a) (s a) t then 1 else 0

private theorem getFin_of_lt {n : ℕ} (A : Matrix (Fin n) (Fin n) GaussianInt) {i j : ℕ}
    (hi : i < n) (hj : j < n) : getFin A i j = A ⟨i, hi⟩ ⟨j, hj⟩ := by
  simp [getFin, hi, hj]

private theorem getVM_of_lt {dV dM : ℕ}
    (A : Matrix (Fin dV × Fin dM) (Fin dV × Fin dM) GaussianInt) {i j : ℕ}
    (hi : i < dV * dM) (hj : j < dV * dM) :
    getVM A i j = A (finProdFinEquiv.symm ⟨i, hi⟩) (finProdFinEquiv.symm ⟨j, hj⟩) := by
  simp [getVM, hi, hj]

private theorem finProd_symm_mk {dV dM v m : ℕ} (hv : v < dV) (hm : m < dM) :
    finProdFinEquiv.symm ⟨v * dM + m, mul_add_lt_mul hv hm⟩ = (⟨v, hv⟩, ⟨m, hm⟩) := by
  apply finProdFinEquiv.injective
  rw [Equiv.apply_symm_apply]
  ext
  simp only [finProdFinEquiv, Equiv.coe_fn_mk]
  ring

private theorem finProd_symm_vals {dV dM i : ℕ} (hi : i < dV * dM) :
    (finProdFinEquiv.symm ⟨i, hi⟩).1.val = i / dM ∧
      (finProdFinEquiv.symm ⟨i, hi⟩).2.val = i % dM :=
  ⟨rfl, rfl⟩

private theorem getVM_mul {dV dM : ℕ}
    (A B : Matrix (Fin dV × Fin dM) (Fin dV × Fin dM) GaussianInt) {i j : ℕ}
    (hi : i < dV * dM) (hj : j < dV * dM) :
    getVM (A * B) i j = ∑ ℓ ∈ range (dV * dM), getVM A i ℓ * getVM B ℓ j := by
  rw [getVM_of_lt _ hi hj, Matrix.mul_apply, ← finProdFinEquiv.symm.sum_comp,
    ← Fin.sum_univ_eq_sum_range (fun ℓ => getVM A i ℓ * getVM B ℓ j)]
  exact sum_congr rfl fun ℓ _ => by rw [getVM_of_lt A hi ℓ.isLt, getVM_of_lt B ℓ.isLt hj]

private theorem getFin_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) GaussianInt) {i j : ℕ}
    (hi : i < n) (hj : j < n) :
    getFin (A * B) i j = ∑ ℓ ∈ range n, getFin A i ℓ * getFin B ℓ j := by
  rw [getFin_of_lt _ hi hj, Matrix.mul_apply,
    ← Fin.sum_univ_eq_sum_range (fun ℓ => getFin A i ℓ * getFin B ℓ j)]
  exact sum_congr rfl fun ℓ _ => by rw [getFin_of_lt A hi ℓ.isLt, getFin_of_lt B ℓ.isLt hj]

private theorem fpExpTruncStep_idx {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℕ) (H : Matrix ι ι GaussianInt) (k : ℕ) :
    ((fpExpTruncStep p H)^[k] (fpExpTruncInit p)).idx = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply']; simp [fpExpTruncStep, ih]

private theorem fpExpTruncStep_acc {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℕ) (H : Matrix ι ι GaussianInt) (k : ℕ) :
    ((fpExpTruncStep p H)^[k] (fpExpTruncInit p)).acc =
      ∑ r ∈ range k, ((fpExpTruncStep p H)^[r] (fpExpTruncInit p)).term := by
  induction k with
  | zero => simp [fpExpTruncInit]
  | succ k ih => rw [Function.iterate_succ_apply', sum_range_succ, ← ih]; rfl

private theorem fpExpTruncStep_term_succ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℕ) (H : Matrix ι ι GaussianInt) (k : ℕ) :
    ((fpExpTruncStep p H)^[k + 1] (fpExpTruncInit p)).term =
      fpMatDiv (2 * ((k + 1 : ℕ) : ℤ) * ((2 : ℕ) ^ p : ℤ))
        (H * ((fpExpTruncStep p H)^[k] (fpExpTruncInit p)).term +
          ((fpExpTruncStep p H)^[k] (fpExpTruncInit p)).term * H) := by
  rw [Function.iterate_succ_apply']
  simp [fpExpTruncStep, fpExpTruncStep_idx]

private theorem acceptOp_entry_eq {dV dM : ℕ} (inp : QIP3FixedPointInput (Fin dV) (Fin dM))
    (p : ℕ) (x y : Fin dV × Fin dM) :
    qip3FpAcceptOp inp p x y =
      gTdiv (∑ k : Fin dV × Fin dM,
        (if k.1 ∈ inp.acc then star (inp.step1 k x) else 0) * inp.step1 k y)
        ((2 : ℕ) ^ p : ℤ) := by
  dsimp only [qip3FpAcceptOp]
  simp only [fpMatDiv, Matrix.map_apply, Matrix.mul_apply, conjTranspose_apply,
    kroneckerMap_apply, diagonal_apply, Matrix.one_apply]
  congr 1
  refine sum_congr rfl fun ⟨v, m⟩ _ => ?_
  rw [sum_eq_single (v, m)]
  · by_cases hv : v ∈ inp.acc <;> simp [hv]
  · intro ⟨v', m'⟩ _ hne
    by_cases hv : v' = v <;> by_cases hm : m' = m <;> simp_all
  · intro h; exact absurd (mem_univ _) h

private theorem chan1Pre_entry_eq {dV dM : ℕ} (inp : QIP3FixedPointInput (Fin dV) (Fin dM))
    (p : ℕ) (σ : Matrix (Fin dM) (Fin dM) GaussianInt) (v₁ v₂ : Fin dV) (m : Fin dM) :
    chan1PreMat inp p σ (v₁, m) (v₂, m) =
      gTdiv (∑ q : Fin dM × Fin dM,
        (inp.step0 (v₁, m) (inp.v0, q.1) * star (inp.step0 (v₂, m) (inp.v0, q.2))) * σ q.1 q.2)
        ((2 : ℕ) ^ (2 * p) : ℤ) := by
  simp only [chan1PreMat, fpMatDiv, Matrix.map_apply, Matrix.mul_apply, conjTranspose_apply,
    kroneckerMap_apply, diagonal_apply]
  congr 1
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, sum_eq_single inp.v0]
  · rw [sum_comm]
    refine sum_congr rfl fun m₂ _ => ?_
    rw [Fintype.sum_prod_type, sum_eq_single inp.v0]
    · simp only [↓reduceIte, one_mul, sum_mul]
      exact sum_congr rfl fun m₁ _ => by ring
    · intro v' _ hv; simp [hv]
    · intro h; exact absurd (mem_univ _) h
  · intro v' _ hv
    refine sum_eq_zero fun m₂ _ => ?_
    have hz : ∀ x : Fin dV × Fin dM,
        (if x.1 = v' then if x.1 = inp.v0 then (1 : GaussianInt) else 0 else 0) = 0 := by
      intro x; split_ifs with h1 h2 <;> simp_all
    simp [hz]
  · intro h; exact absurd (mem_univ _) h

private theorem initAdj_entry_eq {dV dM : ℕ} (inp : QIP3FixedPointInput (Fin dV) (Fin dM))
    (p : ℕ) (Y : Matrix (Fin dV) (Fin dV) GaussianInt) (m₁ m₂ : Fin dM) :
    qip3FpInitChannelAdjoint inp p Y m₁ m₂ =
      gTdiv (∑ m : Fin dM, ∑ q : Fin dV × Fin dV,
        (inp.step0 (q.2, m) (inp.v0, m₂) * star (inp.step0 (q.1, m) (inp.v0, m₁))) * Y q.1 q.2)
        ((2 : ℕ) ^ (2 * p) : ℤ) := by
  dsimp only [qip3FpInitChannelAdjoint]
  simp only [fpMatDiv, Matrix.map_apply, submatrix_apply,
    Matrix.mul_apply, conjTranspose_apply, kroneckerMap_apply, Matrix.one_apply]
  congr 1
  rw [Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun m _ => ?_
  rw [Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun v₂ _ => ?_
  rw [Fintype.sum_prod_type, sum_mul]
  refine sum_congr rfl fun v₁ _ => ?_
  rw [sum_eq_single m]
  · simp only [↓reduceIte, mul_one]; ring
  · intro m' _ hm; simp [hm]
  · intro h; exact absurd (mem_univ _) h

private theorem qip3FpAcc_succ_eq {dV dM : ℕ} (inp : QIP3FixedPointInput (Fin dV) (Fin dM))
    (c s : ℚ) (u : ℕ) :
    (qip3FpAcc inp c s (u + 1)).sum₁ = (qip3FpAcc inp c s u).sum₁ + gain1Mat inp c s u ∧
      (qip3FpAcc inp c s (u + 1)).sum₂ = (qip3FpAcc inp c s u).sum₂ + gain2Mat inp c s u := by
  have h : qip3FpAcc inp c s (u + 1) = qip3FpStepAcc inp c s (qip3FpAcc inp c s u) := by
    rw [qip3FpAcc, Function.iterate_succ_apply', ← qip3FpAcc]
  rw [h]
  dsimp only [qip3FpStepAcc, gain1Mat, gain2Mat, qip3FpRound]
  by_cases hlt : ((qip3FpEvalRound inp c s (qip3FpAcc inp c s u)).acceptInt : ℚ) /
      (2 : ℚ) ^ qip3FpPrecision (Fin dV) (Fin dM) c s < (c + s) / 2 + (c - s) ^ 2 / 256 <;>
    simp [hlt]

private theorem trace_mul_eq_sum_range_fin {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) GaussianInt) :
    (A * B).trace = ∑ ℓ ∈ range (n * n), getFin A (ℓ / n) (ℓ % n) * getFin B (ℓ % n) (ℓ / n) := by
  rw [Matrix.trace, ← sum_fin_prod_eq_range n n (fun i j => getFin A i j * getFin B j i),
    Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [diag_apply, Matrix.mul_apply]
  exact sum_congr rfl fun j _ => by rw [getFin_of_lt A i.isLt j.isLt, getFin_of_lt B j.isLt i.isLt]

private theorem trace_mul_eq_sum_range_vm {dV dM : ℕ}
    (A B : Matrix (Fin dV × Fin dM) (Fin dV × Fin dM) GaussianInt) :
    (A * B).trace =
      ∑ ℓ ∈ range ((dV * dM) * (dV * dM)),
        getVM A (ℓ / (dV * dM)) (ℓ % (dV * dM)) * getVM B (ℓ % (dV * dM)) (ℓ / (dV * dM)) := by
  rw [Matrix.trace,
    ← (finProdFinEquiv (m := dV) (n := dM)).symm.sum_comp (diag (A * B)),
    ← sum_fin_prod_eq_range (dV * dM) (dV * dM) (fun i j => getVM A i j * getVM B j i),
    Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [diag_apply, Matrix.mul_apply, ← finProdFinEquiv.symm.sum_comp]
  exact sum_congr rfl fun j _ => by rw [getVM_of_lt A i.isLt j.isLt, getVM_of_lt B j.isLt i.isLt]

private theorem mmwu_leaf_eq {α : Type} {enc : α ↪ List Bool} (O : QIP3PolySpaceOracle enc)
    (c s : α → ℚ) (a : α) {j : Job}
    (hv : jobValid (mkSolverParams (O.dimV a) (O.dimM a) (O.v0 a) (c a) (s a)) j)
    (hm : jobMode j = .leaf) :
    jobLeafVal O a (mkSolverParams (O.dimV a) (O.dimM a) (O.v0 a) (c a) (s a)) j =
      jobSpec O c s a j := by
  dsimp only [jobValid] at hv
  cases htag : j.tag <;> rw [htag] at hv <;> dsimp only at hv <;>
    simp only [jobMode, jobLeafVal, jobSpec, htag] at hm ⊢ <;>
    try contradiction
  · have ht0 : j.t = 0 := by by_contra h; simp [h] at hm
    cases j.side <;> simp [ht0, getSide, getFin, getVM, qip3FpAcc]
  · obtain ⟨_, _, hi, hj⟩ := hv
    have hk0 : j.k = 0 := by by_contra h; simp [h] at hm
    cases hs : j.side <;> simp only [sideDim, hs, ↓reduceIte, Bool.false_eq_true,
      mkSolverParams] at hi hj ⊢
    · rw [hk0, getSide, ite_eq_right Bool.false_ne_true, getVM_of_lt _ hi hj]
      simp only [Function.iterate_zero, id_eq, fpExpTruncInit, Matrix.smul_apply, Matrix.one_apply,
        EmbeddingLike.apply_eq_iff_eq, Fin.mk.injEq]
      split_ifs <;> simp [zsmul_eq_mul]
    · rw [hk0, getSide, ite_eq_left rfl, getFin_of_lt _ hi hj]
      simp only [Function.iterate_zero, id_eq, fpExpTruncInit, Matrix.smul_apply, Matrix.one_apply,
        Fin.mk.injEq]
      split_ifs <;> simp [zsmul_eq_mul]

private theorem mmwu_bin_eq_gain {α : Type} {enc : α ↪ List Bool} (O : QIP3PolySpaceOracle enc)
    (c s : α → ℚ) (a : α) (side : Bool) (t i j : ℕ)
    (hi : i < sideDim (mkSolverParams (O.dimV a) (O.dimM a) (O.v0 a) (c a) (s a)) side)
    (hj : j < sideDim (mkSolverParams (O.dimV a) (O.dimM a) (O.v0 a) (c a) (s a)) side) :
    let sp := mkSolverParams (O.dimV a) (O.dimM a) (O.v0 a) (c a) (s a)
    let jb : Job := ⟨.gain, side, t, 0, i, j⟩
    let z₁ := jobSpec O c s a (jobBinQ1 sp jb)
    jobBinFinish sp jb z₁ (jobSpec O c s a (jobBinQ2 sp jb z₁)) = jobSpec O c s a jb := by
  intro sp jb z₁
  set p := qip3FpPrecision (Fin (O.dimV a)) (Fin (O.dimM a)) (c a) (s a)
  set r := qip3FpRound (O.toInput a) (c a) (s a) t
  have hcond : accBelow sp z₁ =
      decide ((r.acceptInt : ℚ) / (2 : ℚ) ^ p < (c a + s a) / 2 + (c a - s a) ^ 2 / 256) := by
    simp only [accBelow, sp, mkSolverParams, z₁, jb, jobBinQ1, jobSpec, gTdiv, r, qip3FpRound,
      qip3FpEvalRound, p, Nat.cast_pow, Nat.cast_ofNat]
  dsimp only [jobBinFinish, jobBinQ2, jb]
  rw [hcond]
  by_cases hlt : (r.acceptInt : ℚ) / (2 : ℚ) ^ p < (c a + s a) / 2 + (c a - s a) ^ 2 / 256
  · cases side <;> simp only [sideDim, mkSolverParams, ↓reduceIte, Bool.false_eq_true] at hi hj
    · simp only [hlt, decide_true, ↓reduceIte, Bool.false_eq_true, jobSpec, getSide, gain1Mat,
        r, p]
    · simp only [hlt, decide_true, ↓reduceIte, jobSpec, getSide, gain2Mat, r, p,
        getFin_of_lt _ hi hj, Matrix.zero_apply]
  · cases side <;> simp only [sideDim, mkSolverParams, ↓reduceIte, Bool.false_eq_true] at hi hj
    · have hdi : i / O.dimM a < O.dimV a := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      have hdj : j / O.dimM a < O.dimV a := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, jobSpec, getSide, gain1Mat,
        r, p, sp, mkSolverParams, getFin_of_lt _ hdi hdj, getVM_of_lt _ hi hj, Matrix.neg_apply,
        kroneckerMap_apply, Matrix.one_apply, Fin.ext_iff]
      change (if i % O.dimM a = j % O.dimM a then
          -r.signObs ⟨i / O.dimM a, hdi⟩ ⟨j / O.dimM a, hdj⟩ else 0) =
        -(r.signObs ⟨i / O.dimM a, hdi⟩ ⟨j / O.dimM a, hdj⟩ *
          if i % O.dimM a = j % O.dimM a then 1 else 0)
      split_ifs <;> simp
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, jobSpec, getSide, gain2Mat,
        r, p]

private theorem mmwu_bin_eq {α : Type} {enc : α ↪ List Bool} (O : QIP3PolySpaceOracle enc)
    (c s : α → ℚ) (a : α) {j : Job}
    (hv : jobValid (mkSolverParams (O.dimV a) (O.dimM a) (O.v0 a) (c a) (s a)) j)
    (hm : jobMode j = .bin) :
    let sp := mkSolverParams (O.dimV a) (O.dimM a) (O.v0 a) (c a) (s a)
    let z₁ := jobSpec O c s a (jobBinQ1 sp j)
    jobBinFinish sp j z₁ (jobSpec O c s a (jobBinQ2 sp j z₁)) = jobSpec O c s a j := by
  intro sp z₁
  rcases j with ⟨tag, side, t, k, i, jj⟩
  cases tag <;> dsimp only [jobMode, jobValid] at hv hm <;> try contradiction
  all_goals obtain ⟨_, hk, hi, hj⟩ := hv
  · obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := t) fun h => by simp [h] at hm
    obtain ⟨h1, h2⟩ := qip3FpAcc_succ_eq (O.toInput a) (c a) (s a) u
    cases side <;> simp only [sideDim, mkSolverParams, ↓reduceIte, Bool.false_eq_true] at hi hj
    · simp only [jobBinFinish, jobBinQ1, jobBinQ2, z₁, jobSpec, getSide, Bool.false_eq_true,
        ↓reduceIte, Nat.succ_sub_one, h1, getVM_of_lt _ hi hj, Matrix.add_apply]
    · simp only [jobBinFinish, jobBinQ1, jobBinQ2, z₁, jobSpec, getSide, ↓reduceIte,
        Nat.succ_sub_one, h2, getFin_of_lt _ hi hj, Matrix.add_apply]
  · cases side <;> simp only [sideDim, mkSolverParams, ↓reduceIte, Bool.false_eq_true] at hi hj
    · simp only [jobBinFinish, jobBinQ1, z₁, jobSpec, getSide, Bool.false_eq_true, ↓reduceIte,
        sp, mkSolverParams, getVM_of_lt _ hi hj, qip3FpRound, qip3FpEvalRound, fpMatDiv,
        Matrix.map_apply, Matrix.smul_apply]
    · simp only [jobBinFinish, jobBinQ1, z₁, jobSpec, getSide, ↓reduceIte, sp, mkSolverParams,
        getFin_of_lt _ hi hj, qip3FpRound, qip3FpEvalRound, fpMatDiv, Matrix.map_apply,
        Matrix.smul_apply]
  · split_ifs at hm
  · cases side <;> simp only [sideDim, mkSolverParams, ↓reduceIte, Bool.false_eq_true] at hi hj
    · simp only [jobBinFinish, jobBinQ1, jobBinQ2, z₁, jobSpec, getSide, Bool.false_eq_true,
        ↓reduceIte, sp, mkSolverParams, getVM_of_lt _ hi hj, qip3FpRound, qip3FpEvalRound,
        fpTraceNormalize, Nat.cast_pow, Nat.cast_ofNat]
      split_ifs <;> rfl
    · simp only [jobBinFinish, jobBinQ1, jobBinQ2, z₁, jobSpec, getSide, ↓reduceIte, sp,
        mkSolverParams, getFin_of_lt _ hi hj, qip3FpRound, qip3FpEvalRound, fpTraceNormalize,
        Nat.cast_pow, Nat.cast_ofNat]
      split_ifs <;> rfl
  · simp only [mkSolverParams] at hi hj
    simp only [jobBinFinish, jobBinQ1, jobBinQ2, z₁, jobSpec, roundDiff, getFin_of_lt _ hi hj,
      Matrix.sub_apply]
  · simp only [mkSolverParams] at hi hj
    cases k with
    | zero =>
      simp only [jobBinFinish, jobBinQ1, z₁, jobSpec, ↓reduceIte, Function.iterate_zero, id_eq,
        getFin_of_lt _ hi hj, roundDiff, qip3FpRound, qip3FpEvalRound, fpMatDiv, Matrix.map_apply]
    | succ r =>
      simp only [jobBinFinish, jobBinQ1, jobBinQ2, z₁, jobSpec, Nat.succ_ne_zero, ↓reduceIte,
        Nat.add_sub_cancel, Function.iterate_succ_apply', fpNewtonSchulzStep, getFin_of_lt _ hi hj,
        fpMatDiv, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, sp, mkSolverParams,
        Nat.cast_pow, Nat.cast_ofNat, ← pow_add, ← two_mul, pow_succ']
  · simp only [mkSolverParams] at hi hj
    simp only [jobBinFinish, jobBinQ1, z₁, jobSpec, sp, mkSolverParams, getFin_of_lt _ hi hj,
      qip3FpRound, qip3FpEvalRound, fpNewtonSchulzSign, fpMatDiv, Matrix.map_apply,
      Matrix.smul_apply, Nat.cast_pow, Nat.cast_ofNat]
  · rw [hk]; exact mmwu_bin_eq_gain O c s a side t i jj hi hj
  · refine congrArg (fun b : Bool => if b then (1 : GaussianInt) else 0) ?_
    apply Bool.eq_iff_iff.mpr
    dsimp only [jobBinQ1, jobBinQ2, z₁, jobSpec, roundPass, sp, mkSolverParams,
      qip3FpRoundAccepts, roundDiff, qip3FpRound, qip3FpEvalRound]
    simp only [gTdiv, Nat.cast_pow, Nat.cast_ofNat, Bool.and_eq_true, decide_eq_true_eq]
    exact decide_eq_true_iff.symm

private theorem mmwu_dot_eq_expTerm {α : Type} {enc : α ↪ List Bool} (O : QIP3PolySpaceOracle enc)
    (c s : α → ℚ) (a : α) (side : Bool) (t k i j : ℕ)
    (hi : i < sideDim (mkSolverParams (O.dimV a) (O.dimM a) (O.v0 a) (c a) (s a)) side)
    (hj : j < sideDim (mkSolverParams (O.dimV a) (O.dimM a) (O.v0 a) (c a) (s a)) side) :
    let sp := mkSolverParams (O.dimV a) (O.dimM a) (O.v0 a) (c a) (s a)
    let jb : Job := ⟨.expTerm, side, t, k + 1, i, j⟩
    gTdiv (∑ ℓ ∈ range (jobDotLen sp jb),
        jobSpec O c s a (jobDotQL sp jb ℓ) * jobSpec O c s a (jobDotQR sp jb ℓ))
      (jobDotDiv sp jb) = jobSpec O c s a jb := by
  intro sp jb
  have hsplit : (∑ ℓ ∈ range (2 * sideDim sp side),
      jobSpec O c s a (jobDotQL sp jb ℓ) * jobSpec O c s a (jobDotQR sp jb ℓ)) =
      (∑ ℓ ∈ range (sideDim sp side),
        jobSpec O c s a ⟨.logPot, side, t, 0, i, ℓ⟩ *
          jobSpec O c s a ⟨.expTerm, side, t, k, ℓ, j⟩) +
      (∑ ℓ ∈ range (sideDim sp side),
        jobSpec O c s a ⟨.expTerm, side, t, k, i, ℓ⟩ *
          jobSpec O c s a ⟨.logPot, side, t, 0, ℓ, j⟩) := by
    rw [← sum_range_two_mul]
    refine sum_congr rfl fun ℓ _ => ?_
    simp only [jb, jobDotQL, jobDotQR, Nat.add_sub_cancel]
    split_ifs <;> rfl
  change gTdiv (∑ ℓ ∈ range (2 * sideDim sp side), _) (2 * ((k + 1 : ℕ) : ℤ) * (sp.twoP : ℤ)) = _
  rw [hsplit]
  cases side <;> simp only [sideDim, sp, mkSolverParams, ↓reduceIte, Bool.false_eq_true] at hi hj ⊢
  · simp only [jb, jobSpec, getSide, Bool.false_eq_true, ↓reduceIte, fpExpTruncStep_term_succ,
      getVM_of_lt _ hi hj, fpMatDiv, Matrix.map_apply, Matrix.add_apply, Nat.cast_pow,
      Nat.cast_ofNat]
    rw [← getVM_mul _ _ hi hj, ← getVM_mul _ _ hi hj, getVM_of_lt _ hi hj, getVM_of_lt _ hi hj]
  · simp only [jb, jobSpec, getSide, ↓reduceIte, fpExpTruncStep_term_succ,
      getFin_of_lt _ hi hj, fpMatDiv, Matrix.map_apply, Matrix.add_apply, Nat.cast_pow,
      Nat.cast_ofNat]
    rw [← getFin_mul _ _ hi hj, ← getFin_mul _ _ hi hj, getFin_of_lt _ hi hj, getFin_of_lt _ hi hj]

private theorem mmwu_dot_eq_ops {α : Type} {enc : α ↪ List Bool} (O : QIP3PolySpaceOracle enc)
    (c s : α → ℚ) (a : α) :
    let sp := mkSolverParams (O.dimV a) (O.dimM a) (O.v0 a) (c a) (s a)
    (∀ i j, i < O.dimV a * O.dimM a → j < O.dimV a * O.dimM a →
      let jb : Job := ⟨.acceptOp, false, 0, 0, i, j⟩
      gTdiv (∑ ℓ ∈ range (jobDotLen sp jb),
          jobSpec O c s a (jobDotQL sp jb ℓ) * jobSpec O c s a (jobDotQR sp jb ℓ))
        (jobDotDiv sp jb) = jobSpec O c s a jb) ∧
    (∀ t m i j, m < O.dimM a → i < O.dimV a → j < O.dimV a →
      let jb : Job := ⟨.chan1Pre, false, t, m, i, j⟩
      gTdiv (∑ ℓ ∈ range (jobDotLen sp jb),
          jobSpec O c s a (jobDotQL sp jb ℓ) * jobSpec O c s a (jobDotQR sp jb ℓ))
        (jobDotDiv sp jb) = jobSpec O c s a jb) ∧
    (∀ t i j, i < O.dimM a → j < O.dimM a →
      let jb : Job := ⟨.initAdj, false, t, 0, i, j⟩
      gTdiv (∑ ℓ ∈ range (jobDotLen sp jb),
          jobSpec O c s a (jobDotQL sp jb ℓ) * jobSpec O c s a (jobDotQR sp jb ℓ))
        (jobDotDiv sp jb) = jobSpec O c s a jb) := by
  intro sp
  have hdiv_mod {v m d : ℕ} (hm : m < d) : (v * d + m) / d = v ∧ (v * d + m) % d = m := by
    rw [mul_comm v d, Nat.mul_add_div (Nat.zero_lt_of_lt hm), Nat.div_eq_of_lt hm, add_zero,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hm]
    exact ⟨rfl, rfl⟩
  refine ⟨fun i j hi hj => ?_, fun t m i j hm hi hj => ?_, fun t i j hi hj => ?_⟩
  · simp only [jobDotLen, jobDotQL, jobDotQR, jobDotDiv, jobSpec, jobLeafVal, sp, mkSolverParams,
      getVM_of_lt _ hi hj, acceptOp_entry_eq, Nat.cast_pow, Nat.cast_ofNat]
    congr 1
    rw [← finProdFinEquiv.symm.sum_comp,
      ← Fin.sum_univ_eq_sum_range (n := O.dimV a * O.dimM a)]
    refine sum_congr rfl fun ℓ _ => ?_
    simp only [QIP3PolySpaceOracle.toInput, mem_filter, mem_univ, true_and,
      (finProd_symm_vals ℓ.isLt).1, (finProd_symm_vals ℓ.isLt).2,
      (finProd_symm_vals hi).1, (finProd_symm_vals hi).2,
      (finProd_symm_vals hj).1, (finProd_symm_vals hj).2]
    by_cases hacc : O.acc a (ℓ.val / O.dimM a) = true <;> simp [hacc]
  · simp only [jobDotLen, jobDotQL, jobDotQR, jobDotDiv, jobSpec, jobLeafVal, getSide, ↓reduceIte,
      sp, mkSolverParams, getVM_of_lt _ (mul_add_lt_mul hi hm) (mul_add_lt_mul hj hm),
      finProd_symm_mk hi hm, finProd_symm_mk hj hm, chan1Pre_entry_eq, Nat.cast_pow,
      Nat.cast_ofNat, ← pow_add, ← two_mul]
    congr 1
    let dM := O.dimM a
    let g (m₁ m₂ : ℕ) :=
      O.step0 a ⟨(i * dM + m₁) / dM, m, O.v0 a, (i * dM + m₁) % dM⟩ *
        star (O.step0 a ⟨(j * dM + m₂) / dM, m, O.v0 a, (j * dM + m₂) % dM⟩) *
        getFin (qip3FpRound (O.toInput a) (c a) (s a) t).sigma m₁ m₂
    rw [← sum_fin_prod_eq_range dM dM g]
    refine sum_congr rfl fun ⟨m₁, m₂⟩ _ => ?_
    dsimp only [g, dM]
    rw [getFin_of_lt _ m₁.isLt m₂.isLt, (hdiv_mod m₁.isLt).1, (hdiv_mod m₁.isLt).2,
      (hdiv_mod m₂.isLt).1, (hdiv_mod m₂.isLt).2]
    rfl
  · simp only [jobDotLen, jobDotQL, jobDotQR, jobDotDiv, jobSpec, jobLeafVal, sp, mkSolverParams,
      getFin_of_lt _ hi hj, initAdj_entry_eq, Nat.cast_pow, Nat.cast_ofNat,
      ← pow_add, ← two_mul]
    congr 1
    let dV := O.dimV a
    let dM := O.dimM a
    let g (m v₁ v₂ : ℕ) :=
      O.step0 a ⟨(v₂ * dM + j) / dM, m, O.v0 a, (v₂ * dM + j) % dM⟩ *
        star (O.step0 a ⟨(v₁ * dM + i) / dM, m, O.v0 a, (v₁ * dM + i) % dM⟩) *
        getFin (qip3FpRound (O.toInput a) (c a) (s a) t).signObs v₁ v₂
    rw [← sum_fin_prod_eq_range dM (dV * dV) (fun m rem => g m (rem / dV) (rem % dV)),
      Fintype.sum_prod_type]
    refine sum_congr rfl fun m _ => ?_
    rw [Fin.sum_univ_eq_sum_range (fun rem => g m.val (rem / dV) (rem % dV)),
      ← sum_fin_prod_eq_range dV dV (g m.val)]
    refine sum_congr rfl fun ⟨v₁, v₂⟩ _ => ?_
    dsimp only [g, dM]
    rw [getFin_of_lt _ v₁.isLt v₂.isLt, (hdiv_mod hj).1, (hdiv_mod hj).2,
      (hdiv_mod hi).1, (hdiv_mod hi).2]
    rfl

private theorem mmwu_dot_eq {α : Type} {enc : α ↪ List Bool} (O : QIP3PolySpaceOracle enc)
    (c s : α → ℚ) (a : α) {j : Job}
    (hv : jobValid (mkSolverParams (O.dimV a) (O.dimM a) (O.v0 a) (c a) (s a)) j)
    (hm : jobMode j = .dot) :
    let sp := mkSolverParams (O.dimV a) (O.dimM a) (O.v0 a) (c a) (s a)
    gTdiv (∑ ℓ ∈ range (jobDotLen sp j),
        jobSpec O c s a (jobDotQL sp j ℓ) * jobSpec O c s a (jobDotQR sp j ℓ))
      (jobDotDiv sp j) = jobSpec O c s a j := by
  intro sp
  obtain ⟨haccOp, hchPre, hadj⟩ := mmwu_dot_eq_ops O c s a
  rcases j with ⟨tag, side, t, k, i, jj⟩
  cases tag <;> dsimp only [jobMode, jobValid] at hv hm <;> try contradiction
  all_goals obtain ⟨_, hk, hi, hj⟩ := hv
  · exact haccOp i jj hi hj
  · split_ifs at hm
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := k) fun h => by simp [h] at hm
    exact mmwu_dot_eq_expTerm O c s a side t r i jj hi hj
  · simp only [jobDotLen, jobDotQL, jobDotQR, jobDotDiv, oneJob, jobSpec, jobLeafVal, one_mul,
      gTdiv_one, sp, mkSolverParams]
    cases side <;> simp only [sideDim, mkSolverParams, ↓reduceIte, Bool.false_eq_true] at hi hj
    · dsimp only [getSide, qip3FpRound, qip3FpEvalRound, fpExpTrunc]
      simp only [Bool.false_eq_true, ↓reduceIte, getVM_of_lt _ hi hj, fpExpTruncStep_acc,
        Matrix.sum_apply]
    · dsimp only [getSide, qip3FpRound, qip3FpEvalRound, fpExpTrunc]
      simp only [↓reduceIte, getFin_of_lt _ hi hj, fpExpTruncStep_acc, Matrix.sum_apply]
  · simp only [jobDotLen, jobDotQL, jobDotQR, jobDotDiv, oneJob, jobSpec, jobLeafVal, one_mul,
      gTdiv_one, sp, mkSolverParams, Matrix.trace, diag_apply]
    cases side
    · simp only [sideDim, Bool.false_eq_true, ↓reduceIte, getSide]
      rw [← finProdFinEquiv.symm.sum_comp, ← Fin.sum_univ_eq_sum_range]
      exact sum_congr rfl fun ℓ _ => getVM_of_lt _ ℓ.isLt ℓ.isLt
    · simp only [sideDim, ↓reduceIte, getSide]
      rw [← Fin.sum_univ_eq_sum_range]
      exact sum_congr rfl fun ℓ _ => getFin_of_lt _ ℓ.isLt ℓ.isLt
  · simp only [mkSolverParams] at hi hj
    simp only [jobDotLen, jobDotQL, jobDotQR, jobDotDiv, oneJob, jobSpec, jobLeafVal, one_mul,
      gTdiv_one, getSide, Bool.false_eq_true, ↓reduceIte, sp, mkSolverParams,
      getFin_of_lt _ hi hj, partialTraceRight_apply]
    rw [← Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl fun m _ => by
      rw [getVM_of_lt _ (mul_add_lt_mul hi m.isLt) (mul_add_lt_mul hj m.isLt),
        finProd_symm_mk hi m.isLt, finProd_symm_mk hj m.isLt]
  · exact hchPre t k i jj hk hi hj
  · simp only [mkSolverParams] at hi hj
    dsimp only [jobDotLen, jobDotQL, jobDotQR, jobDotDiv, oneJob, jobSpec, jobLeafVal, sp,
      mkSolverParams, qip3FpChannel1]
    simp only [one_mul, gTdiv_one, getFin_of_lt _ hi hj, partialTraceRight_apply]
    rw [← Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl fun m _ => by
      rw [getVM_of_lt _ (mul_add_lt_mul hi m.isLt) (mul_add_lt_mul hj m.isLt),
        finProd_symm_mk hi m.isLt, finProd_symm_mk hj m.isLt]; rfl
  · simp only [mkSolverParams] at hi hj
    simp only [jobDotLen, jobDotQL, jobDotQR, jobDotDiv, jobSpec, gTdiv_one, sp, mkSolverParams]
    exact (getFin_mul _ _ hi hj).symm
  · simp only [mkSolverParams] at hi hj
    simp only [jobDotLen, jobDotQL, jobDotQR, jobDotDiv, jobSpec, gTdiv_one, sp, mkSolverParams]
    exact (getFin_mul _ _ hi hj).symm
  · exact hadj t i jj hi hj
  · simp only [jobDotLen, jobDotQL, jobDotQR, jobDotDiv, jobSpec, getSide, Bool.false_eq_true,
      ↓reduceIte, sp, mkSolverParams, Nat.cast_pow, Nat.cast_ofNat, trace_mul_eq_sum_range_vm]
  · simp only [jobDotLen, jobDotQL, jobDotQR, jobDotDiv, jobSpec, sp, mkSolverParams,
      Nat.cast_pow, Nat.cast_ofNat, trace_mul_eq_sum_range_fin]
  · simp only [jobDotLen, jobDotQL, jobDotQR, jobDotDiv, oneJob, jobSpec, jobLeafVal, one_mul,
      gTdiv_one, sp, mkSolverParams]
    refine sum_congr rfl fun u _ => ?_
    by_cases hu : qip3FpRoundAccepts (O.toInput a) (c a) (s a) u = true <;> simp [hu]

/-! ### Uniform Entry-Magnitude and Loop-Length Bounds -/

private def dimBits (dV dM : ℕ) : ℕ :=
  Nat.clog 2 (dV + 1) + Nat.clog 2 (dM + 1)

private def mmwuValBits (dV dM : ℕ) (c s : ℚ) : ℕ :=
  4 * qip3FpPrecision (Fin dV) (Fin dM) c s +
    2 * qip3FpRadius (Fin dV) (Fin dM) c s +
    5 * dimBits dV dM +
    Nat.clog 2 (qip3FpRounds (Fin dV) (Fin dM) c s + 1) + 10

private def mmwuLenBits (dV dM : ℕ) (c s : ℚ) : ℕ :=
  3 * dimBits dV dM +
    Nat.clog 2 (qip3FpExpOrder (Fin dV) (Fin dM) c s + 1) +
    Nat.clog 2 (qip3FpRounds (Fin dV) (Fin dM) c s + 1) + 2

private theorem dim_le_two_pow_dimBits (dV dM : ℕ) :
    dV ≤ 2 ^ dimBits dV dM ∧ dM ≤ 2 ^ dimBits dV dM ∧ dV * dM ≤ 2 ^ dimBits dV dM := by
  have hv : dV ≤ 2 ^ Nat.clog 2 (dV + 1) :=
    (Nat.le_succ _).trans (Nat.le_pow_clog one_lt_two _)
  have hm : dM ≤ 2 ^ Nat.clog 2 (dM + 1) :=
    (Nat.le_succ _).trans (Nat.le_pow_clog one_lt_two _)
  have h1 : 1 ≤ 2 ^ Nat.clog 2 (dV + 1) := Nat.one_le_two_pow
  have h2 : 1 ≤ 2 ^ Nat.clog 2 (dM + 1) := Nat.one_le_two_pow
  rw [dimBits, pow_add]
  exact ⟨by nlinarith, by nlinarith, Nat.mul_le_mul hv hm⟩

private theorem mmwu_dotLen_le (dV dM v0 : ℕ) (c s : ℚ) (j : Job) :
    jobDotLen (mkSolverParams dV dM v0 c s) j ≤ 2 ^ mmwuLenBits dV dM c s := by
  obtain ⟨hv, hm, hvm⟩ := dim_le_two_pow_dimBits dV dM
  set bD := dimBits dV dM
  have hpow {x e : ℕ} (hx : x ≤ 2 ^ e) (he : e ≤ mmwuLenBits dV dM c s) :
      x ≤ 2 ^ mmwuLenBits dV dM c s := hx.trans (Nat.pow_le_pow_right two_pos he)
  have hmul2 {x y : ℕ} (hx : x ≤ 2 ^ bD) (hy : y ≤ 2 ^ bD) : x * y ≤ 2 ^ (bD + bD) := by
    rw [pow_add]; exact Nat.mul_le_mul hx hy
  have hsd : (if j.side then dM else dV * dM) ≤ 2 ^ bD := by cases j.side <;> assumption
  have hK : qip3FpExpOrder (Fin dV) (Fin dM) c s ≤
      2 ^ Nat.clog 2 (qip3FpExpOrder (Fin dV) (Fin dM) c s + 1) :=
    (Nat.le_succ _).trans (Nat.le_pow_clog one_lt_two _)
  have hT : qip3FpRounds (Fin dV) (Fin dM) c s ≤
      2 ^ Nat.clog 2 (qip3FpRounds (Fin dV) (Fin dM) c s + 1) :=
    (Nat.le_succ _).trans (Nat.le_pow_clog one_lt_two _)
  cases htag : j.tag <;> simp only [jobDotLen, mkSolverParams, sideDim, htag]
  all_goals first
    | exact Nat.zero_le _
    | exact hpow hvm (by dsimp [mmwuLenBits, bD]; omega)
    | exact hpow hm (by dsimp [mmwuLenBits, bD]; omega)
    | exact hpow hv (by dsimp [mmwuLenBits, bD]; omega)
    | exact hpow hsd (by dsimp [mmwuLenBits, bD]; omega)
    | exact hpow hK (by dsimp [mmwuLenBits]; omega)
    | exact hpow hT (by dsimp [mmwuLenBits]; omega)
    | exact hpow (e := bD + 1) (by rw [pow_succ']; exact Nat.mul_le_mul_left 2 hsd)
        (by dsimp [mmwuLenBits, bD]; omega)
    | exact hpow (hmul2 hm hm) (by dsimp [mmwuLenBits, bD]; omega)
    | exact hpow (hmul2 hv hv) (by dsimp [mmwuLenBits, bD]; omega)
    | exact hpow (hmul2 hvm hvm) (by dsimp [mmwuLenBits, bD]; omega)
    | exact hpow (e := bD + (bD + bD)) (by rw [pow_add]; exact Nat.mul_le_mul hm (hmul2 hv hv))
        (by dsimp [mmwuLenBits, bD]; omega)

private theorem gBound_of_opNorm {κ : Type*} [Fintype κ] [DecidableEq κ]
    {p B : ℕ} {A : Matrix κ κ GaussianInt} (hA : ‖fpMatDecode p A‖ ≤ (B : ℝ)) (i j : κ) :
    gBound (A i j) (2 ^ p * B) := by
  refine ⟨?_, ?_⟩
  · exact_mod_cast (show ((A i j).re.natAbs : ℝ) ≤ ((2 ^ p * B : ℕ) : ℝ) by
      push_cast; exact natAbs_re_le_of_l2_opNorm hA i j)
  · exact_mod_cast (show ((A i j).im.natAbs : ℝ) ≤ ((2 ^ p * B : ℕ) : ℝ) by
      push_cast; exact natAbs_im_le_of_l2_opNorm hA i j)

private theorem gBound_getFin {n B : ℕ} {A : Matrix (Fin n) (Fin n) GaussianInt}
    (h : ∀ x y, gBound (A x y) B) (i j : ℕ) : gBound (getFin A i j) B := by
  unfold getFin
  split_ifs
  · exact h _ _
  · exact gBound_zero B
  · exact gBound_zero B

private theorem gBound_getVM {dV dM B : ℕ}
    {A : Matrix (Fin dV × Fin dM) (Fin dV × Fin dM) GaussianInt}
    (h : ∀ x y, gBound (A x y) B) (i j : ℕ) : gBound (getVM A i j) B := by
  unfold getVM
  split_ifs
  · exact h _ _
  · exact gBound_zero B
  · exact gBound_zero B

private theorem gBound_getSide {dV dM B : ℕ}
    {A₁ : Matrix (Fin dV × Fin dM) (Fin dV × Fin dM) GaussianInt}
    {A₂ : Matrix (Fin dM) (Fin dM) GaussianInt}
    (h₁ : ∀ x y, gBound (A₁ x y) B) (h₂ : ∀ x y, gBound (A₂ x y) B)
    (side : Bool) (i j : ℕ) : gBound (getSide A₁ A₂ side i j) B := by
  cases side
  · exact gBound_getVM h₁ i j
  · exact gBound_getFin h₂ i j

private theorem gBound_matMul_pow {κ : Type*} [Fintype κ] {A B : Matrix κ κ GaussianInt}
    {c a b : ℕ} (hc : Fintype.card κ ≤ 2 ^ c)
    (hA : ∀ i j, gBound (A i j) (2 ^ a)) (hB : ∀ i j, gBound (B i j) (2 ^ b)) (i j : κ) :
    gBound ((A * B) i j) (2 ^ (c + (a + b + 1))) := by
  rw [Matrix.mul_apply]
  exact gBound_sum_pow univ _ (by rwa [card_univ]) fun k _ => gBound_mul_pow (hA i k) (hB k j)

private theorem gBound_trace_pow {κ : Type*} [Fintype κ] {A : Matrix κ κ GaussianInt}
    {c b : ℕ} (hc : Fintype.card κ ≤ 2 ^ c) (hA : ∀ i j, gBound (A i j) (2 ^ b)) :
    gBound A.trace (2 ^ (c + b)) := by
  rw [Matrix.trace]
  exact gBound_sum_pow univ _ (by rwa [card_univ]) fun i _ => hA i i

private theorem step_and_acceptOp_gBound {dV dM : ℕ}
    {inp : QIP3FixedPointInput (Fin dV) (Fin dM)}
    {V : QIPVerifier 3 (Fin dV) (Fin dM)} {c s : ℚ} (hsc : s < c)
    (happrox : inp.Approximates V (qip3FpPrecision (Fin dV) (Fin dM) c s)
      (2 * (Fintype.card (Fin dV) * Fintype.card (Fin dM) : ℝ) /
        (2 : ℝ) ^ qip3FpPrecision (Fin dV) (Fin dM) c s)) :
    let p := qip3FpPrecision (Fin dV) (Fin dM) c s
    (∀ x y, gBound (inp.step0 x y) (2 ^ (p + 1))) ∧
    (∀ x y, gBound (inp.step1 x y) (2 ^ (p + 1))) ∧
    (∀ x y, gBound (qip3FpAcceptOp inp p x y) (2 ^ (p + 3))) := by
  intro p
  have hδ1 := (qip3FpPrecision_exp_bounds (Fin dV) (Fin dM) hsc).1
  have hstep_bd {A : Matrix (Fin dV × Fin dM) (Fin dV × Fin dM) GaussianInt}
      (U : unitaryGroup (Fin dV × Fin dM) ℂ)
      (hd : ‖fpMatDecode p A - U.val‖ ≤
        2 * (Fintype.card (Fin dV) * Fintype.card (Fin dM) : ℝ) / (2 : ℝ) ^ p) :
      ∀ x y, gBound (A x y) (2 ^ (p + 1)) := by
    have hU := l2_opNorm_le_one_of_mem_unitaryGroup U.property
    have hn : ‖fpMatDecode p A‖ ≤ ((2 : ℕ) : ℝ) := by
      cast_linarith [norm_sub_norm_le (fpMatDecode p A) U.val]
    exact fun x y => by simpa [pow_succ] using gBound_of_opNorm hn x y
  have hQn : ‖fpMatDecode p (qip3FpAcceptOp inp p)‖ ≤ ((8 : ℕ) : ℝ) := by
    have hQ := l2_opNorm_qip3FpAcceptOp_sub_le happrox hδ1
    cast_linarith [norm_sub_norm_le (fpMatDecode p (qip3FpAcceptOp inp p)) (qip3AcceptOp V),
      l2_opNorm_qip3AcceptOp_le_one V]
  exact ⟨hstep_bd (V.step ⟨0, by decide⟩) happrox.step0_approx,
    hstep_bd (V.step ⟨1, by decide⟩) happrox.step1_approx,
    fun x y => by simpa [pow_add] using gBound_of_opNorm hQn x y⟩

private structure DerivedRoundBounds {dV dM : ℕ}
    (inp : QIP3FixedPointInput (Fin dV) (Fin dM)) (c s : ℚ) (t : ℕ) : Prop where
  pt : ∀ x y, gBound (partialTraceRight (qip3FpRound inp c s t).xi x y)
    (2 ^ mmwuValBits dV dM c s)
  pre : ∀ v₁ v₂ m, gBound (chan1PreMat inp (qip3FpPrecision (Fin dV) (Fin dM) c s)
    (qip3FpRound inp c s t).sigma (v₁, m) (v₂, m)) (2 ^ mmwuValBits dV dM c s)
  chan1 : ∀ x y, gBound (qip3FpChannel1 inp (qip3FpPrecision (Fin dV) (Fin dM) c s)
    (qip3FpRound inp c s t).sigma x y) (2 ^ mmwuValBits dV dM c s)
  diff : ∀ x y, gBound (roundDiff inp c s t x y) (2 ^ mmwuValBits dV dM c s)
  adj : ∀ x y, gBound (qip3FpInitChannelAdjoint inp (qip3FpPrecision (Fin dV) (Fin dM) c s)
    (qip3FpRound inp c s t).signObs x y) (2 ^ mmwuValBits dV dM c s)
  accInt : gBound (gTdiv (qip3FpAcceptOp inp (qip3FpPrecision (Fin dV) (Fin dM) c s) *
    (qip3FpRound inp c s t).xi).trace ((2 : ℕ) ^ qip3FpPrecision (Fin dV) (Fin dM) c s : ℤ))
    (2 ^ mmwuValBits dV dM c s)
  trInt : gBound (gTdiv ((qip3FpRound inp c s t).signObs * roundDiff inp c s t).trace
    ((2 : ℕ) ^ qip3FpPrecision (Fin dV) (Fin dM) c s : ℤ)) (2 ^ mmwuValBits dV dM c s)
  gain1 : ∀ x y, gBound (gain1Mat inp c s t x y) (2 ^ mmwuValBits dV dM c s)
  gain2 : ∀ x y, gBound (gain2Mat inp c s t x y) (2 ^ mmwuValBits dV dM c s)

private theorem derived_round_gBounds {dV dM : ℕ}
    {inp : QIP3FixedPointInput (Fin dV) (Fin dM)} {c s : ℚ} {t : ℕ}
    (hs0 : ∀ x y, gBound (inp.step0 x y) (2 ^ (qip3FpPrecision (Fin dV) (Fin dM) c s + 1)))
    (hQ : ∀ x y, gBound (qip3FpAcceptOp inp (qip3FpPrecision (Fin dV) (Fin dM) c s) x y)
      (2 ^ (qip3FpPrecision (Fin dV) (Fin dM) c s + 3)))
    (hxi : ∀ x y, gBound ((qip3FpRound inp c s t).xi x y)
      (2 ^ (qip3FpPrecision (Fin dV) (Fin dM) c s + 1)))
    (hsig : ∀ x y, gBound ((qip3FpRound inp c s t).sigma x y)
      (2 ^ (qip3FpPrecision (Fin dV) (Fin dM) c s + 1)))
    (hobs : ∀ x y, gBound ((qip3FpRound inp c s t).signObs x y)
      (2 ^ qip3FpPrecision (Fin dV) (Fin dM) c s)) :
    DerivedRoundBounds inp c s t := by
  set p := qip3FpPrecision (Fin dV) (Fin dM) c s
  set bD := dimBits dV dM
  set VB := mmwuValBits dV dM c s
  have hVB : 4 * p + 5 * bD + 10 ≤ VB := by dsimp only [VB, mmwuValBits, p, bD]; omega
  obtain ⟨hv, hm, hvm⟩ := dim_le_two_pow_dimBits dV dM
  have hcV : Fintype.card (Fin dV) ≤ 2 ^ bD := by simpa using hv
  have hcM : Fintype.card (Fin dM) ≤ 2 ^ bD := by simpa using hm
  have hcVM : Fintype.card (Fin dV × Fin dM) ≤ 2 ^ bD := by simpa [Fintype.card_prod] using hvm
  have hcMM : (univ : Finset (Fin dM × Fin dM)).card ≤ 2 ^ (bD + bD) := by
    simpa [card_univ, Fintype.card_prod, pow_add] using Nat.mul_le_mul hm hm
  have hcVV : (univ : Finset (Fin dV × Fin dV)).card ≤ 2 ^ (bD + bD) := by
    simpa [card_univ, Fintype.card_prod, pow_add] using Nat.mul_le_mul hv hv
  have hpt x y : gBound (partialTraceRight (qip3FpRound inp c s t).xi x y) (2 ^ (bD + (p + 1))) :=
    by rw [partialTraceRight_apply]
       exact gBound_sum_pow univ _ (by rwa [card_univ]) fun m _ => hxi (x, m) (y, m)
  have hpre v₁ v₂ m : gBound (chan1PreMat inp p (qip3FpRound inp c s t).sigma (v₁, m) (v₂, m))
      (2 ^ (3 * p + 2 * bD + 5)) := by
    rw [chan1Pre_entry_eq]
    refine gBound_tdiv (gBound_pow_mono (gBound_sum_pow univ _ hcMM fun q _ =>
      gBound_mul_pow (gBound_mul_pow (hs0 _ _) (gBound_star (hs0 _ _))) (hsig q.1 q.2))
      (by omega)) _
  have hch x y : gBound (qip3FpChannel1 inp p (qip3FpRound inp c s t).sigma x y)
      (2 ^ (bD + (3 * p + 2 * bD + 5))) := by
    rw [qip3FpChannel1, partialTraceRight_apply]
    exact gBound_sum_pow univ _ (by rwa [card_univ]) fun m _ => hpre x y m
  have hdiff x y : gBound (roundDiff inp c s t x y) (2 ^ (3 * p + 3 * bD + 6)) :=
    gBound_sub_pow (hpt x y) (hch x y) (by omega) (by omega)
  have hadj x y : gBound (qip3FpInitChannelAdjoint inp p (qip3FpRound inp c s t).signObs x y)
      (2 ^ VB) := by
    rw [initAdj_entry_eq]
    refine gBound_tdiv (gBound_pow_mono (gBound_sum_pow univ _ (by rwa [card_univ]) fun m _ =>
      gBound_sum_pow univ _ hcVV fun q _ =>
        gBound_mul_pow (gBound_mul_pow (hs0 _ _) (gBound_star (hs0 _ _))) (hobs q.1 q.2))
      (by omega)) _
  refine ⟨fun x y => gBound_pow_mono (hpt x y) (by omega),
    fun v₁ v₂ m => gBound_pow_mono (hpre v₁ v₂ m) (by omega),
    fun x y => gBound_pow_mono (hch x y) (by omega),
    fun x y => gBound_pow_mono (hdiff x y) (by omega), hadj,
    gBound_tdiv (gBound_pow_mono (gBound_trace_pow hcVM (gBound_matMul_pow hcVM hQ hxi))
      (by omega)) _,
    gBound_tdiv (gBound_pow_mono (gBound_trace_pow hcV (gBound_matMul_pow hcV hobs hdiff))
      (by omega)) _,
    fun x y => ?_, fun x y => ?_⟩
  · dsimp only [gain1Mat]; split_ifs
    · exact gBound_pow_mono (hQ x y) (by omega)
    · simp only [Matrix.neg_apply, kroneckerMap_apply, Matrix.one_apply]
      split_ifs
      · simpa using gBound_pow_mono (gBound_neg (hobs x.1 y.1)) (by omega)
      · simp [gBound_zero]
  · dsimp only [gain2Mat]; split_ifs
    · exact gBound_zero _
    · exact hadj x y

private theorem mmwu_val_bound_static {α : Type} {enc : α ↪ List Bool}
    (O : QIP3PolySpaceOracle enc) {c s : α → ℚ} (a : α)
    (hs0 : ∀ x y, gBound ((O.toInput a).step0 x y)
      (2 ^ (qip3FpPrecision (Fin (O.dimV a)) (Fin (O.dimM a)) (c a) (s a) + 1)))
    (hs1 : ∀ x y, gBound ((O.toInput a).step1 x y)
      (2 ^ (qip3FpPrecision (Fin (O.dimV a)) (Fin (O.dimM a)) (c a) (s a) + 1)))
    (hQ : ∀ x y, gBound (qip3FpAcceptOp (O.toInput a)
      (qip3FpPrecision (Fin (O.dimV a)) (Fin (O.dimM a)) (c a) (s a)) x y)
      (2 ^ (qip3FpPrecision (Fin (O.dimV a)) (Fin (O.dimM a)) (c a) (s a) + 3)))
    {j : Job} (hv : jobValid (mkSolverParams (O.dimV a) (O.dimM a) (O.v0 a) (c a) (s a)) j)
    (hstat : j.tag = .constOne ∨ j.tag = .step1AccStar ∨ j.tag = .step1Entry ∨
      j.tag = .step0Pair ∨ j.tag = .acceptOp ∨ j.tag = .decides) :
    gBound (jobSpec O c s a j) (2 ^ mmwuValBits (O.dimV a) (O.dimM a) (c a) (s a)) := by
  set p := qip3FpPrecision (Fin (O.dimV a)) (Fin (O.dimM a)) (c a) (s a)
  set T := qip3FpRounds (Fin (O.dimV a)) (Fin (O.dimM a)) (c a) (s a)
  set VB := mmwuValBits (O.dimV a) (O.dimM a) (c a) (s a)
  have hVB : 4 * p + Nat.clog 2 (T + 1) + 10 ≤ VB := by dsimp only [VB, mmwuValBits, p, T]; omega
  have hs1' {x y : ℕ} (hx : x < O.dimV a * O.dimM a) (hy : y < O.dimV a * O.dimM a) :
      gBound (O.step1 a ⟨x / O.dimM a, x % O.dimM a, y / O.dimM a, y % O.dimM a⟩) (2 ^ (p + 1)) :=
    hs1 (finProdFinEquiv.symm ⟨x, hx⟩) (finProdFinEquiv.symm ⟨y, hy⟩)
  have hs0' {x m : ℕ} (hx : x < O.dimV a * O.dimM a) (hm : m < O.dimM a) :
      gBound (O.step0 a ⟨x / O.dimM a, m, O.v0 a, x % O.dimM a⟩) (2 ^ (p + 1)) :=
    hs0 ((finProdFinEquiv.symm ⟨x, hx⟩).1, ⟨m, hm⟩)
      (⟨O.v0 a, O.v0_lt a⟩, (finProdFinEquiv.symm ⟨x, hx⟩).2)
  dsimp only [jobValid, mkSolverParams] at hv
  rcases hstat with h | h | h | h | h | h <;> rw [h] at hv <;> dsimp only at hv <;>
    simp only [jobSpec, jobLeafVal, mkSolverParams, h]
  · exact gBound_mono gBound_one Nat.one_le_two_pow
  · obtain ⟨_, _, hi, hj⟩ := hv
    by_cases hacc : O.acc a (j.i / O.dimM a) = true <;> simp only [hacc, ↓reduceIte]
    · exact gBound_pow_mono (gBound_star (hs1' hi hj)) (by omega)
    · exact gBound_zero _
  · obtain ⟨_, _, hi, hj⟩ := hv
    exact gBound_pow_mono (hs1' hi hj) (by omega)
  · obtain ⟨_, hk, hi, hj⟩ := hv
    exact gBound_pow_mono (gBound_mul_pow (hs0' hi hk) (gBound_star (hs0' hj hk))) (by omega)
  · exact gBound_pow_mono (gBound_getVM hQ _ _) (by omega)
  · refine gBound_mono (gBound_sum (range T) _ (B := 1) fun _ _ => ?_) ?_
    · split_ifs
      · exact gBound_one
      · exact gBound_zero 1
    · rw [card_range, mul_one]
      exact ((Nat.le_succ T).trans (Nat.le_pow_clog one_lt_two (T + 1))).trans
        (Nat.pow_le_pow_right two_pos (by omega))

private theorem mmwu_val_bound_core {dV dM : ℕ}
    {inp : QIP3FixedPointInput (Fin dV) (Fin dM)} {c s : ℚ} {t : ℕ}
    (hS1 : ∀ i j, gBound ((qip3FpAcc inp c s t).sum₁ i j)
      (2 ^ qip3FpPrecision (Fin dV) (Fin dM) c s * (7 * qip3FpRounds (Fin dV) (Fin dM) c s)))
    (hS2 : ∀ i j, gBound ((qip3FpAcc inp c s t).sum₂ i j)
      (2 ^ qip3FpPrecision (Fin dV) (Fin dM) c s * (7 * qip3FpRounds (Fin dV) (Fin dM) c s)))
    (hL1 : ∀ i j, gBound ((qip3FpRound inp c s t).logPot₁ i j)
      (2 ^ qip3FpPrecision (Fin dV) (Fin dM) c s * (qip3FpRadius (Fin dV) (Fin dM) c s + 1)))
    (hL2 : ∀ i j, gBound ((qip3FpRound inp c s t).logPot₂ i j)
      (2 ^ qip3FpPrecision (Fin dV) (Fin dM) c s * (qip3FpRadius (Fin dV) (Fin dM) c s + 1)))
    (hw1 : ∀ i j, gBound ((qip3FpRound inp c s t).weight₁ i j)
      (2 ^ (qip3FpPrecision (Fin dV) (Fin dM) c s + 2 * qip3FpRadius (Fin dV) (Fin dM) c s + 3)))
    (hw2 : ∀ i j, gBound ((qip3FpRound inp c s t).weight₂ i j)
      (2 ^ (qip3FpPrecision (Fin dV) (Fin dM) c s + 2 * qip3FpRadius (Fin dV) (Fin dM) c s + 3)))
    (side : Bool) (i j : ℕ) :
    let VB := mmwuValBits dV dM c s
    gBound (getSide (qip3FpAcc inp c s t).sum₁ (qip3FpAcc inp c s t).sum₂ side i j) (2 ^ VB) ∧
    gBound (getSide (qip3FpRound inp c s t).logPot₁ (qip3FpRound inp c s t).logPot₂ side i j)
      (2 ^ VB) ∧
    gBound (if side then (qip3FpRound inp c s t).weight₂.trace
      else (qip3FpRound inp c s t).weight₁.trace) (2 ^ VB) := by
  intro VB
  set p := qip3FpPrecision (Fin dV) (Fin dM) c s
  set R := qip3FpRadius (Fin dV) (Fin dM) c s
  set T := qip3FpRounds (Fin dV) (Fin dM) c s
  set bD := dimBits dV dM
  set bT := Nat.clog 2 (T + 1)
  have hVB : 4 * p + 2 * R + 5 * bD + bT + 10 ≤ VB := le_rfl
  obtain ⟨_, hdM, hdVM⟩ := dim_le_two_pow_dimBits dV dM
  have hT : T ≤ 2 ^ bT := (Nat.le_succ _).trans (Nat.le_pow_clog one_lt_two _)
  refine ⟨gBound_mono (gBound_getSide hS1 hS2 side i j) ?_, ?_, ?_⟩
  · calc 2 ^ p * (7 * T) ≤ 2 ^ p * (2 ^ 3 * 2 ^ bT) := by gcongr; omega
      _ = 2 ^ (p + (3 + bT)) := by rw [pow_add, pow_add]
      _ ≤ 2 ^ VB := Nat.pow_le_pow_right two_pos (by omega)
  · exact gBound_pow_mono (gBound_mono (gBound_getSide hL1 hL2 side i j)
      (by rw [pow_add]; exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le)) (by omega)
  · cases side <;> simp only [↓reduceIte, Bool.false_eq_true]
    · exact gBound_pow_mono (gBound_trace_pow (by simpa [Fintype.card_prod] using hdVM) hw1)
        (by omega)
    · exact gBound_pow_mono (gBound_trace_pow (by simpa using hdM) hw2) (by omega)

private theorem mmwu_val_bound {α : Type} {enc : α ↪ List Bool}
    (O : QIP3PolySpaceOracle enc) {c s : α → ℚ} (a : α)
    {V : QIPVerifier 3 (Fin (O.dimV a)) (Fin (O.dimM a))} (hsc : s a < c a)
    (happrox : (O.toInput a).Approximates V
      (qip3FpPrecision (Fin (O.dimV a)) (Fin (O.dimM a)) (c a) (s a))
      (2 * (Fintype.card (Fin (O.dimV a)) * Fintype.card (Fin (O.dimM a)) : ℝ) /
        (2 : ℝ) ^ qip3FpPrecision (Fin (O.dimV a)) (Fin (O.dimM a)) (c a) (s a)))
    {j : Job} (hv : jobValid (mkSolverParams (O.dimV a) (O.dimM a) (O.v0 a) (c a) (s a)) j) :
    gBound (jobSpec O c s a j) (2 ^ mmwuValBits (O.dimV a) (O.dimM a) (c a) (s a)) := by
  have ht : j.t < qip3FpRounds (Fin (O.dimV a)) (Fin (O.dimM a)) (c a) (s a) := by
    have hTpos : 0 < qip3FpRounds (Fin (O.dimV a)) (Fin (O.dimM a)) (c a) (s a) := Nat.succ_pos _
    dsimp only [jobValid, mkSolverParams] at hv
    cases htag : j.tag <;> rw [htag] at hv <;> dsimp only at hv <;> omega
  set p := qip3FpPrecision (Fin (O.dimV a)) (Fin (O.dimM a)) (c a) (s a)
  set R := qip3FpRadius (Fin (O.dimV a)) (Fin (O.dimM a)) (c a) (s a)
  set bD := dimBits (O.dimV a) (O.dimM a)
  have hVB : 4 * p + 2 * R + 5 * bD + 10 ≤ mmwuValBits (O.dimV a) (O.dimM a) (c a) (s a) := by
    dsimp only [mmwuValBits, p, R, bD]; omega
  have hcV : Fintype.card (Fin (O.dimV a)) ≤ 2 ^ bD := by
    simpa using (dim_le_two_pow_dimBits (O.dimV a) (O.dimM a)).1
  obtain ⟨hs0, hs1, hQ⟩ := step_and_acceptOp_gBound hsc happrox
  obtain ⟨hS1, hS2, hL1, hL2, hexp, hxi, hsig, hns, hobs⟩ :=
    qip3FpSolver_entry_bounds (O.toInput a) V hsc happrox j.t ht
  obtain ⟨_, hw1, _, hw2⟩ := hexp _ le_rfl
  obtain ⟨hcSum, hcLog, hcTr⟩ := mmwu_val_bound_core hS1 hS2 hL1 hL2 hw1 hw2 j.side j.i j.j
  have hder := derived_round_gBounds hs0 hQ hxi hsig hobs
  cases htag : j.tag
  case constOne | step1AccStar | step1Entry | step0Pair | acceptOp | decides =>
    exact mmwu_val_bound_static O a hs0 hs1 hQ hv (by simp [htag])
  all_goals dsimp only [jobValid, mkSolverParams] at hv
  all_goals rw [htag] at hv
  all_goals dsimp only at hv
  all_goals simp only [jobSpec, htag]
  all_goals obtain ⟨_, hk, hi, hj⟩ := hv
  case sum => exact hcSum
  case logPot => exact hcLog
  case expTerm =>
    obtain ⟨he1, _, he2, _⟩ := hexp j.k hk
    exact gBound_pow_mono (gBound_getSide he1 he2 _ _ _) (by omega)
  case weight => exact gBound_pow_mono (gBound_getSide hw1 hw2 _ _ _) (by omega)
  case weightTrace => exact hcTr
  case state => exact gBound_pow_mono (gBound_getSide hxi hsig _ _ _) (by omega)
  case ptXi => exact gBound_getFin hder.pt _ _
  case chan1Pre =>
    rw [getVM_of_lt _ (mul_add_lt_mul hi hk) (mul_add_lt_mul hj hk),
      finProd_symm_mk hi hk, finProd_symm_mk hj hk]
    exact hder.pre _ _ _
  case chan1 => exact gBound_getFin hder.chan1 _ _
  case diff => exact gBound_getFin hder.diff _ _
  case ns => exact gBound_pow_mono (gBound_getFin (hns j.k hk) _ _) (by omega)
  case nsSq =>
    exact gBound_pow_mono (gBound_getFin
      (gBound_matMul_pow hcV (hns j.k hk.le) (hns j.k hk.le)) _ _) (by omega)
  case nsCube =>
    have hZ := hns j.k hk.le
    exact gBound_pow_mono (gBound_getFin
      (gBound_matMul_pow hcV (gBound_matMul_pow hcV hZ hZ) hZ) _ _) (by omega)
  case signObs => exact gBound_pow_mono (gBound_getFin hobs _ _) (by omega)
  case initAdj => exact gBound_getFin hder.adj _ _
  case acceptInt => exact hder.accInt
  case traceNormInt => exact hder.trInt
  case gain => exact gBound_getSide hder.gain1 hder.gain2 _ _ _
  case roundOk =>
    split_ifs
    · exact gBound_mono gBound_one Nat.one_le_two_pow
    · exact gBound_zero _

/-! ### Oracle Leaf Certificate and Assembly -/

private theorem psQueryMk {γ : Type} {e : γ ↪ List Bool} {rv rm cv cm : γ → ℕ}
    (hrv : ComputableInPolySpace rv e encNat) (hrm : ComputableInPolySpace rm e encNat)
    (hcv : ComputableInPolySpace cv e encNat) (hcm : ComputableInPolySpace cm e encNat) :
    ComputableInPolySpace (fun x => QIP3EntryQuery.mk (rv x) (rm x) (cv x) (cm x))
      e encQIP3EntryQuery := by
  have hmk : ComputableInPolyTime
      (fun q : ℕ × ℕ × ℕ × ℕ => QIP3EntryQuery.mk q.1 q.2.1 q.2.2.1 q.2.2.2)
      (encProd encNat (encProd encNat (encProd encNat encNat))) encQIP3EntryQuery := by polytime
  have h := psMap hmk (hrv.prod (hrm.prod (hcv.prod hcm)))
  exact h.congr fun _ => rfl

private theorem jobLeafVal_ps {α : Type} {enc : α ↪ List Bool} (O : QIP3PolySpaceOracle enc)
    {sp : α → SolverParams} (hsp : ComputableInPolySpace sp enc encSolverParams) :
    ComputableInPolySpace (fun q : α × Job => jobLeafVal O q.1 (sp q.1) q.2)
      (encProd enc encJob) encGaussianInt := by
  have ha := ComputableInPolySpace.of_polyTime (ComputableInPolyTime.fst enc encJob)
  have hjb := ComputableInPolyTime.snd enc encJob
  have hsp' := hsp.comp ha
  have htag := ComputableInPolySpace.of_polyTime (encJob_tag_polyTime hjb)
  have hk := ComputableInPolySpace.of_polyTime (encJob_k_polyTime hjb)
  have hi := ComputableInPolySpace.of_polyTime (encJob_i_polyTime hjb)
  have hj := ComputableInPolySpace.of_polyTime (encJob_j_polyTime hjb)
  have hdM := psMap (encSolverParams_dM_polyTime .id') hsp'
  have hv0 := psMap (encSolverParams_v0_polyTime .id') hsp'
  have h2p := psMap (encSolverParams_twoP_polyTime .id') hsp'
  have hid := psDiv hi hdM
  have him := psMod hi hdM
  have hjd := psDiv hj hdM
  have hjm := psMod hj hdM
  have hs1 := O.computableInPolySpace_step1.comp (ha.prod (psQueryMk hid him hjd hjm))
  have hs0i := O.computableInPolySpace_step0.comp (ha.prod (psQueryMk hid hk hv0 him))
  have hs0j := O.computableInPolySpace_step0.comp (ha.prod (psQueryMk hjd hk hv0 hjm))
  have hG := encGaussianInt_apply
  refine (psCasesAll allJobTags mem_allJobTags .constOne htag
    (f := fun tg q => jobLeafVal O q.1 (sp q.1) { q.2 with tag := tg })
    fun tg => ?_).congr fun _ => rfl
  cases tg <;> dsimp only [jobLeafVal]
  case constOne => exact psConst 1
  case step1AccStar =>
    exact (O.computableInPolySpace_acc.comp (ha.prod hid)).ite
      (psMap (gInt_star_pt hG) hs1) (psConst 0)
  case step1Entry => exact hs1
  case step0Pair => exact psMap2 (gInt_mul_pt hG) hs0i (psMap (gInt_star_pt hG) hs0j)
  case expTerm => exact psIte (psEq hi hj) (psMap (gInt_natCast_pt hG) h2p) (psConst 0)
  all_goals exact psConst 0

private theorem mmwuDag_computable {α : Type} {enc : α ↪ List Bool} (O : QIP3PolySpaceOracle enc)
    {sp : α → SolverParams} (hsp : ComputableInPolySpace sp enc encSolverParams) :
    (mmwuDagOf O sp).Computable enc encJob encGaussianInt := by
  have hspj := (hsp.comp (psFst enc encJob)).prod (psSnd enc encJob)
  have hlift {γ : Type} (eγ : γ ↪ List Bool) :=
    (hspj.comp (psFst (encProd enc encJob) eγ)).prod (psSnd (encProd enc encJob) eγ)
  obtain ⟨hQL, hQR⟩ := jobDotQ_ps
  have hmode := jobMode_ps.comp (psSnd enc encJob)
  have hb1 := jobBinQ1_ps.comp hspj
  have hb2 := (jobBinQ2_ps encGaussianInt_apply).comp (hlift encGaussianInt)
  have hbf := (jobBinFinish_ps encGaussianInt_apply).comp
    (hlift (encProd encGaussianInt encGaussianInt))
  have hdl := jobDotLen_ps.comp hspj
  have hdql := hQL.comp (hlift encNat)
  have hdqr := hQR.comp (hlift encNat)
  have hdd := jobDotDiv_ps.comp hspj
  exact
    { mode := hmode.congr fun _ => rfl
      leafVal := jobLeafVal_ps O hsp
      binQ1 := hb1.congr fun _ => rfl
      binQ2 := hb2.congr fun ⟨⟨_, _⟩, _⟩ => rfl
      binFinish := hbf.congr fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
      dotLen := hdl.congr fun _ => rfl
      dotQL := hdql.congr fun ⟨⟨_, _⟩, _⟩ => rfl
      dotQR := hdqr.congr fun ⟨⟨_, _⟩, _⟩ => rfl
      dotDiv := hdd.congr fun _ => rfl }

private theorem re_sum_ite_one_pos_iff (T : ℕ) (P : ℕ → Bool) :
    (0 : ℤ) < (∑ t ∈ range T, if P t then (1 : GaussianInt) else 0).re ↔
      (List.range T).any P = true := by
  have hre : (∑ t ∈ range T, if P t then (1 : GaussianInt) else 0).re =
      ∑ t ∈ range T, if P t then (1 : ℤ) else 0 := by
    induction T with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, sum_range_succ, Zsqrtd.re_add, ih]
      cases P n <;> rfl
  rw [hre, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, Nat.cast_pos, card_pos,
    Finset.Nonempty, List.any_eq_true]
  simp only [mem_filter, mem_range, List.mem_range]

end MMWUSoundness

/-! ### Main Polynomial-Space Evaluation Theorem -/

/-- **Polynomial-space evaluation of `qip3FpDecides`**: given a polynomial-space entry oracle `O`
and polynomial-space rational thresholds `c, s` with `0 < c a - s a ≤ 1` and polynomially bounded
inverse gap `qip3FpGapInv (c a) (s a)`, if `O.toInput a` approximates some `QIPVerifier 3` within
`2 * (O.dimV a * O.dimM a) / 2 ^ p` at precision `p = qip3FpPrecision` on every input `a`, then
`qip3FpDecides (O.toInput a) (c a) (s a)` is computable in deterministic polynomial space.

This is an oracle-parameterized step toward `QIP = PSPACE` (`ROADMAP.md`); it does not by itself
prove uniform `QIP(3) ⊆ PSPACE` or polynomial-round `QIP ⊆ PSPACE`. -/
theorem computableInPolySpace_qip3FpDecides {α : Type} {enc : α ↪ List Bool}
    (O : QIP3PolySpaceOracle enc) {c s : α → ℚ}
    (hc : ComputableInPolySpace c enc encRat) (hs : ComputableInPolySpace s enc encRat)
    (hsc : ∀ a, s a < c a) (hg1 : ∀ a, c a - s a ≤ 1)
    (hgap : PolyBounded (fun a => (enc a).length) fun a => qip3FpGapInv (c a) (s a))
    (happrox : ∀ a, ∃ V : QIPVerifier 3 (Fin (O.dimV a)) (Fin (O.dimM a)),
      (O.toInput a).Approximates V
        (qip3FpPrecision (Fin (O.dimV a)) (Fin (O.dimM a)) (c a) (s a))
        (2 * (Fintype.card (Fin (O.dimV a)) * Fintype.card (Fin (O.dimM a)) : ℝ) /
          (2 : ℝ) ^ qip3FpPrecision (Fin (O.dimV a)) (Fin (O.dimM a)) (c a) (s a))) :
    ComputableInPolySpace (fun a => qip3FpDecides (O.toInput a) (c a) (s a)) enc encBool := by
  have hdV_sz : PolyBounded (fun a => (enc a).length) fun a => (O.dimV a).size := by
    simpa only [length_encNat_eq_size] using O.computableInPolySpace_dimV.polyBounded_length
  have hdM_sz : PolyBounded (fun a => (enc a).length) fun a => (O.dimM a).size := by
    simpa only [length_encNat_eq_size] using O.computableInPolySpace_dimM.polyBounded_length
  have habs : ∀ a, |c a - s a| ≤ 1 := fun a => by
    rw [abs_of_pos (sub_pos.mpr (hsc a))]; exact hg1 a
  obtain ⟨hT, hR, hK, hm', hsShr, hp⟩ := polyBounded_all_params hdV_sz hdM_sz habs hgap
  let sp (a : α) := mkSolverParams (O.dimV a) (O.dimM a) (O.v0 a) (c a) (s a)
  have hsp := polySpace_mkSolverParams O.computableInPolySpace_dimV O.computableInPolySpace_dimM
    O.computableInPolySpace_v0 hc hs hp hsShr
  have hbD : PolyBounded (fun a => (enc a).length) fun a => dimBits (O.dimV a) (O.dimM a) :=
    ((hdV_sz.add (.const 1)).add (hdM_sz.add (.const 1))).mono fun _ =>
      Nat.add_le_add (clog_two_succ_le_size_succ _) (clog_two_succ_le_size_succ _)
  have hbT : PolyBounded (fun a => (enc a).length)
      fun a => Nat.clog 2 (qip3FpRounds (Fin (O.dimV a)) (Fin (O.dimM a)) (c a) (s a) + 1) :=
    (hT.add (.const 1)).mono fun _ => Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have hbK : PolyBounded (fun a => (enc a).length)
      fun a => Nat.clog 2 (qip3FpExpOrder (Fin (O.dimV a)) (Fin (O.dimM a)) (c a) (s a) + 1) :=
    (hK.add (.const 1)).mono fun _ => Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have hS : (mmwuDag O c s).Sound encJob (jobSpec O c s) (fun a => jobValid (sp a))
      (fun a => jobLevel (sp a)) (fun a => 2 + (sp a).rounds * roundStride (sp a))
      (fun a => jobBitsCap (sp a)) (fun a => mmwuValBits (O.dimV a) (O.dimM a) (c a) (s a))
      (fun a => mmwuLenBits (O.dimV a) (O.dimM a) (c a) (s a)) :=
    { level_le := fun a _ hv => jobLevel_le_max (sp a) hv
      job_len := fun a _ hv => job_length_le (sp a) hv
      val_bound := fun a _ hv => let ⟨_, hVa⟩ := happrox a; mmwu_val_bound O a (hsc a) hVa hv
      leaf_ok := fun a _ hv hm => mmwu_leaf_eq O c s a hv hm
      bin_ok := fun a j hv hm => by
        obtain ⟨h1, h2, h3, h4⟩ :=
          mmwu_bin_valid_level (sp a) hv hm (jobSpec O c s a (jobBinQ1 (sp a) j))
        exact ⟨h1, h2, h3, h4, mmwu_bin_eq O c s a hv hm⟩
      dot_ok := fun a j hv hm =>
        ⟨mmwu_dotLen_le _ _ _ _ _ j, fun _ hℓ => mmwu_dot_valid_level (sp a) hv hm hℓ,
         mmwu_dot_eq O c s a hv hm⟩ }
  have hroot := (mmwuDag O c s).computableInPolySpace encGaussianInt_apply
    (root := ⟨.decides, false, 0, 0, 0, 0⟩) (mmwuDag_computable O hsp) hS
    (by dsimp only [sp, mkSolverParams, roundStride]; growth_poly)
    (by dsimp only [sp, mkSolverParams, jobBitsCap]; growth_poly)
    (by dsimp only [mmwuValBits]; growth_poly)
    (by dsimp only [mmwuLenBits]; growth_poly)
    (fun _ => ⟨rfl, rfl, rfl, rfl⟩)
  have hpos := psMap
    (ComputableInPolyTime.intBin_isPos.comp (gInt_re_pt encGaussianInt_apply)) hroot
  refine hpos.congr fun a => ?_
  dsimp only [Function.comp_apply, jobSpec, qip3FpDecides]
  exact Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans (re_sum_ite_one_pos_iff _ _))

end Cslib.Quantum

/-! ### Promise-`PSPACE` Separation from a Polynomial-Space Entry Oracle -/

namespace Cslib.Complexity

open Cslib.Quantum Cslib.Matrix.GaussianDyadic Turing.MultiTapeTM
open scoped Matrix.Norms.L2Operator

private def trivialQIP3Verifier : QIPVerifier 3 (Fin 1) (Fin 1) where
  v0 := 0
  m0 := 0
  acc := ∅
  step _ := 1

private def trivialQIP3Scale : GaussianInt :=
  ((2 ^ qip3FpPrecision (Fin 1) (Fin 1) (2 / 3) (1 / 3) : ℕ) : GaussianInt)

private theorem trivialQIP3_approximates :
    (QIP3FixedPointInput.mk (0 : Fin 1) ∅ (fun _ _ => trivialQIP3Scale)
      (fun _ _ => trivialQIP3Scale)).Approximates trivialQIP3Verifier
      (qip3FpPrecision (Fin 1) (Fin 1) (2 / 3) (1 / 3))
      (2 * (Fintype.card (Fin 1) * Fintype.card (Fin 1) : ℝ) /
        (2 : ℝ) ^ qip3FpPrecision (Fin 1) (Fin 1) (2 / 3) (1 / 3)) := by
  set p := qip3FpPrecision (Fin 1) (Fin 1) (2 / 3) (1 / 3)
  have hmat : (fun (_ _ : Fin 1 × Fin 1) => trivialQIP3Scale) =
      (((2 : ℕ) ^ p : ℤ)) • (1 : _root_.Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) GaussianInt) := by
    funext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp [Subsingleton.elim i₁ j₁, Subsingleton.elim i₂ j₂, trivialQIP3Scale, p, zsmul_eq_mul]
  have hzero : ‖fpMatDecode p (fun (_ _ : Fin 1 × Fin 1) => trivialQIP3Scale) -
      (1 : _root_.Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ)‖ ≤
      2 * (Fintype.card (Fin 1) * Fintype.card (Fin 1) : ℝ) / (2 : ℝ) ^ p := by
    rw [hmat, fpMatDecode_scale_one, sub_self, norm_zero]
    positivity
  exact ⟨rfl, rfl, hzero, hzero⟩

private def guardOracle {α : Type} {enc : α ↪ List Bool} (O : QIP3PolySpaceOracle enc)
    (inR : α → Bool) (hR : ComputableInPolySpace inR enc encBool) :
    QIP3PolySpaceOracle enc where
  dimV a := if inR a then O.dimV a else 1
  dimM a := if inR a then O.dimM a else 1
  v0 a := if inR a then O.v0 a else 0
  v0_lt a := by cases inR a <;> simp [O.v0_lt a]
  acc a v := if inR a then O.acc a v else false
  step0 a q := if inR a then O.step0 a q else trivialQIP3Scale
  step1 a q := if inR a then O.step1 a q else trivialQIP3Scale
  computableInPolySpace_dimV := hR.ite O.computableInPolySpace_dimV (.of_polyTime (.const 1))
  computableInPolySpace_dimM := hR.ite O.computableInPolySpace_dimM (.of_polyTime (.const 1))
  computableInPolySpace_v0 := hR.ite O.computableInPolySpace_v0 (.of_polyTime (.const 0))
  computableInPolySpace_acc :=
    (hR.comp (.of_polyTime (.fst _ _))).ite O.computableInPolySpace_acc
      (.of_polyTime (.const false))
  computableInPolySpace_step0 :=
    (hR.comp (.of_polyTime (.fst _ _))).ite O.computableInPolySpace_step0
      (.of_polyTime (.const trivialQIP3Scale))
  computableInPolySpace_step1 :=
    (hR.comp (.of_polyTime (.fst _ _))).ite O.computableInPolySpace_step1
      (.of_polyTime (.const trivialQIP3Scale))

private def guardInput {α : Type} {enc : α ↪ List Bool} (O : QIP3PolySpaceOracle enc)
    (a : α) (b : Bool) :
    QIP3FixedPointInput (Fin (if b then O.dimV a else 1)) (Fin (if b then O.dimM a else 1)) where
  v0 := ⟨if b then O.v0 a else 0, by cases b <;> simp [O.v0_lt a]⟩
  acc := Finset.univ.filter fun v => (if b then O.acc a v.val else false) = true
  step0 r c := if b then O.step0 a ⟨r.1.val, r.2.val, c.1.val, c.2.val⟩ else trivialQIP3Scale
  step1 r c := if b then O.step1 a ⟨r.1.val, r.2.val, c.1.val, c.2.val⟩ else trivialQIP3Scale

private theorem guardOracle_approx {α : Type} {enc : α ↪ List Bool} (O : QIP3PolySpaceOracle enc)
    (inR : α → Bool) (hR : ComputableInPolySpace inR enc encBool) (c s : α → ℚ) (a : α)
    (h : inR a = true → ∃ V : QIPVerifier 3 (Fin (O.dimV a)) (Fin (O.dimM a)),
      (O.toInput a).Approximates V
        (qip3FpPrecision (Fin (O.dimV a)) (Fin (O.dimM a)) (c a) (s a))
        (2 * (Fintype.card (Fin (O.dimV a)) * Fintype.card (Fin (O.dimM a)) : ℝ) /
          (2 : ℝ) ^ qip3FpPrecision (Fin (O.dimV a)) (Fin (O.dimM a)) (c a) (s a))) :
    let O' := guardOracle O inR hR
    let c' := if inR a then c a else 2 / 3
    let s' := if inR a then s a else 1 / 3
    ∃ V : QIPVerifier 3 (Fin (O'.dimV a)) (Fin (O'.dimM a)),
      (O'.toInput a).Approximates V
        (qip3FpPrecision (Fin (O'.dimV a)) (Fin (O'.dimM a)) c' s')
        (2 * (Fintype.card (Fin (O'.dimV a)) * Fintype.card (Fin (O'.dimM a)) : ℝ) /
          (2 : ℝ) ^ qip3FpPrecision (Fin (O'.dimV a)) (Fin (O'.dimM a)) c' s') := by
  have haux (b : Bool) (hb : b = inR a) :
      let dV := if b then O.dimV a else 1
      let dM := if b then O.dimM a else 1
      let c' := if b then c a else 2 / 3
      let s' := if b then s a else 1 / 3
      ∃ V : QIPVerifier 3 (Fin dV) (Fin dM),
        (guardInput O a b).Approximates V (qip3FpPrecision (Fin dV) (Fin dM) c' s')
          (2 * (Fintype.card (Fin dV) * Fintype.card (Fin dM) : ℝ) /
            (2 : ℝ) ^ qip3FpPrecision (Fin dV) (Fin dM) c' s') := by
    cases b with
    | false =>
      exact ⟨trivialQIP3Verifier, rfl, by simp [guardInput, trivialQIP3Verifier],
        trivialQIP3_approximates.step0_approx, trivialQIP3_approximates.step1_approx⟩
    | true => exact h hb.symm
  exact haux (inR a) rfl

private theorem guardOracle_decides_true {α : Type} {enc : α ↪ List Bool}
    (O : QIP3PolySpaceOracle enc) (inR : α → Bool) (hR : ComputableInPolySpace inR enc encBool)
    (c s : ℚ) (a : α) (hr : inR a = true) :
    qip3FpDecides ((guardOracle O inR hR).toInput a)
      (if inR a then c else 2 / 3) (if inR a then s else 1 / 3) =
      qip3FpDecides (O.toInput a) c s := by
  have haux (b : Bool) (hb : b = true) :
      qip3FpDecides (guardInput O a b) (if b then c else 2 / 3) (if b then s else 1 / 3) =
        qip3FpDecides (O.toInput a) c s := by
    subst hb; rfl
  exact haux (inR a) hr

/-- **Promise-`PSPACE` containment from a polynomial-space `QIP(3)` entry oracle**: if a promise
problem `X` is separated by a family of `QIPVerifier 3` instances `V a` at polynomial-space
rational thresholds `s a < c a` with polynomially bounded inverse gap `qip3FpGapInv (c a) (s a)`,
and `O` approximates `V a` in polynomial space at precision `qip3FpPrecision` whenever
`0 ≤ s a` and `c a ≤ 1`, then `X ∈ promiseClass (PSPACE enc)`.

Thresholds outside `[0, 1]` are decided immediately because `qipUnitaryValue (V a) ∈ [0, 1]`. This
is an oracle-parameterized step toward `QIP = PSPACE` (`ROADMAP.md`). -/
theorem mem_promiseClass_PSPACE_of_qip3Oracle {α : Type} {enc : α ↪ List Bool}
    {X : PromiseProblem α} (O : QIP3PolySpaceOracle enc)
    (V : ∀ a, QIPVerifier 3 (Fin (O.dimV a)) (Fin (O.dimM a))) {c s : α → ℚ}
    (hc : ComputableInPolySpace c enc encRat) (hs : ComputableInPolySpace s enc encRat)
    (hsc : ∀ a, s a < c a)
    (hgap : PolyBounded (fun a => (enc a).length) fun a => qip3FpGapInv (c a) (s a))
    (happrox : ∀ a, 0 ≤ s a → c a ≤ 1 →
      (O.toInput a).Approximates (V a)
        (qip3FpPrecision (Fin (O.dimV a)) (Fin (O.dimM a)) (c a) (s a))
        (2 * (Fintype.card (Fin (O.dimV a)) * Fintype.card (Fin (O.dimM a)) : ℝ) /
          (2 : ℝ) ^ qip3FpPrecision (Fin (O.dimV a)) (Fin (O.dimM a)) (c a) (s a)))
    (hyes : ∀ a ∈ X.yes, (c a : ℝ) ≤ qipUnitaryValue (V a))
    (hno : ∀ a ∈ X.no, qipUnitaryValue (V a) ≤ (s a : ℝ)) :
    X ∈ promiseClass (PSPACE enc) := by
  have hsNeg := (ComputableInPolySpace.of_polyTime ComputableInPolyTime.rat_lt).comp
    (hs.prod (.of_polyTime (.const 0)))
  have hcGt := (ComputableInPolySpace.of_polyTime ComputableInPolyTime.rat_lt).comp
    ((ComputableInPolySpace.of_polyTime (.const 1)).prod hc)
  let inR (a : α) : Bool := !decide (s a < 0) && !decide (1 < c a)
  have hinR : ComputableInPolySpace inR enc encBool :=
    (ComputableInPolySpace.of_polyTime
      (ComputableInPolyTime.of_finite fun p : Bool × Bool => !p.1 && !p.2)).comp (hsNeg.prod hcGt)
  have h01 {a : α} (hr : inR a = true) : 0 ≤ s a ∧ c a ≤ 1 := by
    simpa only [inR, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt] using hr
  have hdec' := computableInPolySpace_qip3FpDecides (guardOracle O inR hinR)
    (hinR.ite hc (.of_polyTime (.const (2 / 3 : ℚ))))
    (hinR.ite hs (.of_polyTime (.const (1 / 3 : ℚ))))
    (fun a => by cases inR a <;> [norm_num; exact hsc a])
    (fun a => by
      cases hr : inR a
      · norm_num
      · obtain ⟨h1, h2⟩ := h01 hr; simp only [↓reduceIte]; linarith)
    ((hgap.add (.const (qip3FpGapInv (2 / 3) (1 / 3)))).mono fun a => by
      cases inR a <;> simp)
    (fun a => guardOracle_approx O inR hinR c s a fun hr =>
      ⟨V a, happrox a (h01 hr).1 (h01 hr).2⟩)
  refine (mem_promiseClass_iff_solvedBy fun _ => mem_PSPACE).mpr
    ⟨_, hsNeg.ite (.of_polyTime (.const true)) (hcGt.ite (.of_polyTime (.const false)) hdec'),
      fun a ha => ?_, fun a ha => ?_⟩
  · dsimp only
    by_cases hs0 : s a < 0
    · simp [hs0]
    · have hc1 : ¬ (1 : ℚ) < c a := fun h => by
        linarith [hyes a ha, qipUnitaryValue_le_one (V a),
          (show (1 : ℝ) < (c a : ℝ) by exact_mod_cast h)]
      have hr : inR a = true := by simp [inR, hs0, hc1]
      simp only [hs0, hc1, decide_false, Bool.false_eq_true, ↓reduceIte,
        guardOracle_decides_true O inR hinR (c a) (s a) a hr]
      exact qip3FpDecides_complete _ (V a) (not_lt.mp hs0) (hsc a)
        (happrox a (not_lt.mp hs0) (not_lt.mp hc1)) (hyes a ha)
  · dsimp only
    have hs0 : ¬ s a < 0 := fun h => by
      linarith [hno a ha, qipUnitaryValue_nonneg (V a),
        (show (s a : ℝ) < 0 by exact_mod_cast h)]
    by_cases hc1 : (1 : ℚ) < c a
    · simp [hs0, hc1]
    · have hr : inR a = true := by simp [inR, hs0, hc1]
      simp only [hs0, hc1, decide_false, Bool.false_eq_true, ↓reduceIte,
        guardOracle_decides_true O inR hinR (c a) (s a) a hr]
      exact qip3FpDecides_sound _ (V a) (hsc a)
        (happrox a (not_lt.mp hs0) (not_lt.mp hc1)) (hno a ha)

/-! ### Boundary Witnesses -/

/-- Out-of-`[0, 1]` threshold boundary: `mem_promiseClass_PSPACE_of_qip3Oracle` never requires
`happrox` when `s a < 0` or `1 < c a`, so even an all-zero (non-approximating) oracle suffices. -/
private example :
    PromiseProblem.ofSet {b : Bool | b = true} ∈ promiseClass (PSPACE encBool) := by
  let zeroO : QIP3PolySpaceOracle encBool :=
    { dimV := fun _ => 1, dimM := fun _ => 1, v0 := fun _ => 0, v0_lt := fun _ => Nat.zero_lt_one
      acc := fun _ _ => false, step0 := fun _ _ => 0, step1 := fun _ _ => 0
      computableInPolySpace_dimV := .of_polyTime (.const 1)
      computableInPolySpace_dimM := .of_polyTime (.const 1)
      computableInPolySpace_v0 := .of_polyTime (.const 0)
      computableInPolySpace_acc := .of_polyTime (.const false)
      computableInPolySpace_step0 := .of_polyTime (.const 0)
      computableInPolySpace_step1 := .of_polyTime (.const 0) }
  let X : PromiseProblem Bool := PromiseProblem.ofSet {b | b = true}
  let c : Bool → ℚ := fun b => if b then 0 else 3 / 2
  let s : Bool → ℚ := fun b => if b then -1 / 2 else 1
  refine mem_promiseClass_PSPACE_of_qip3Oracle (X := X) zeroO (fun _ => trivialQIP3Verifier)
    (c := c) (s := s) (.of_polyTime (.of_finite c)) (.of_polyTime (.of_finite s))
    (fun b => by cases b <;> norm_num [c, s])
    ((PolyBounded.const (max (qip3FpGapInv (3 / 2) 1) (qip3FpGapInv 0 (-1 / 2)))).mono fun b => by
      cases b <;> simp [c, s])
    (fun b hs0 hc1 => by cases b <;> [norm_num [c, s] at hc1; norm_num [c, s] at hs0])
    (fun b hb => by
      have : b = true := hb
      subst this; simpa [c] using qipUnitaryValue_nonneg trivialQIP3Verifier)
    (fun b hb => by
      have : b = false := Bool.eq_false_iff.mpr hb
      subst this; simpa [s] using qipUnitaryValue_le_one trivialQIP3Verifier)

/-- Sharpness of the `|c - s|` upper bound in `polyBounded_qip3FpPrecision`: with constant
dimensions `1` and bounded `qip3FpGapInv (2 ^ n) 0 ≤ 2`, `qip3FpPrecision` is not polynomially
bounded in `n` when `c n = 2 ^ n` and `s n = 0`. -/
private example :
    (∀ n : ℕ, qip3FpGapInv ((2 : ℚ) ^ n) 0 ≤ 2) ∧
    ¬ PolyBounded id (fun n : ℕ => qip3FpPrecision (Fin 1) (Fin 1) ((2 : ℚ) ^ n) 0) := by
  refine ⟨fun n => ?_, fun hbd => ?_⟩
  · have hq : ((2 : ℚ) ^ n - 0) = ((2 ^ n : ℕ) : ℚ) := by simp
    have hden : (((2 ^ n : ℕ) : ℚ)).den = 1 := rfl
    rw [qip3FpGapInv, hq, hden]
    have := Nat.div_le_self 1 (((2 ^ n : ℕ) : ℚ)).num.natAbs
    omega
  · obtain ⟨C, hC⟩ := hbd.exists_le_mul_two_pow
    let n := 2048 * C
    have hRp : qip3FpRadius (Fin 1) (Fin 1) ((2 : ℚ) ^ n) 0 ≤
        qip3FpPrecision (Fin 1) (Fin 1) ((2 : ℚ) ^ n) 0 := by
      dsimp only [qip3FpPrecision]; omega
    have hR := (qip3FpRadius_bounds (Fin 1) (Fin 1) ((2 : ℚ) ^ n) 0).1
    have hT1 : (1 : ℝ) ≤ (qip3FpRounds (Fin 1) (Fin 1) ((2 : ℚ) ^ n) 0 : ℝ) := by
      exact_mod_cast Nat.succ_pos _
    have hRle : (qip3FpRadius (Fin 1) (Fin 1) ((2 : ℚ) ^ n) 0 : ℝ) ≤
        ((C * 2 ^ n : ℕ) : ℝ) := by exact_mod_cast hRp.trans (hC n)
    simp only [Rat.cast_pow, Rat.cast_ofNat, Rat.cast_zero, sub_zero] at hR
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hsq : ((2 : ℝ) ^ n) ^ 2 ≤ (2048 * (C : ℝ)) * (2 : ℝ) ^ n := by
      cast_nlinarith
    have hle : 2 ^ n ≤ 2048 * C := by
      exact_mod_cast (show (2 : ℝ) ^ n ≤ ((2048 * C : ℕ) : ℝ) by cast_nlinarith)
    exact (Nat.lt_two_pow_self (n := n)).not_ge hle

end Cslib.Complexity
