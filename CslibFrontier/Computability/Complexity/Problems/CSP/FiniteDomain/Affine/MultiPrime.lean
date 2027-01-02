/-
Copyright (c) 2026 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.Affine.NormalForm
public import CslibFrontier.Computability.PolyTime.FieldOps.AffineCoset
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Algebra.Group.ShiftAddSubgroup
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Foundations.Data.List.LookupBEq
import CslibFrontier.Foundations.Data.ZMod.PrimeSplitting
import CslibFrontier.Foundations.Data.ZMod.ValEq
import CslibFrontier.Tactic.OptionMatch
import CslibFrontier.Tactic.PolyTime
import Mathlib.Algebra.Module.ZMod
import Mathlib.Data.List.GetD

/-!
# Heterogeneous prime-product affine-coset solver (`MultiPrimeCoset`)

Executable solver and exact representation for nonempty affine cosets in heterogeneous products
of prime fields `∏ k : Fin moduli.length, ZMod moduli[k]`, where `moduli : List ℕ` lists prime
moduli encoded in binary (`encNat`) and allows repeated primes (e.g. `[2, 3, 2]`).

Coordinates sharing the same prime `q` are grouped into `coordsOf moduli q`. Given a
`MultiPrimeInstance` carrying modular linear equations (`equations`) and optional single-prime
affine-coset restrictions (`cosets`, allowing downstream solvers to intersect previously computed
solution cosets with new constraints), `MultiPrimeCoset.solveLinear` checks constant equations
over primes absent from `moduli`, solves each distinct prime block `q ∈ moduli.dedup` via
`FieldOps.zmodBinOps q` (`affineCosetOfEquations` followed by folding
`FieldOps.affineCosetIntersect` on lifted coset blocks), and returns the exact solution coset
`Option MultiPrimeCoset` (with `MultiPrimeCoset.witness` / `witnessAssignment` extracting a
satisfying assignment whenever `some C` is returned).

## Main definitions

* `Cslib.Complexity.FinCSP.MultiPrimeAssignment`, `MultiPrimeAssignment.extend`,
  `PrimeCosetBlock`, `MultiPrimeInstance`, `MultiPrimeCoset`, `encPrimeTerm`, `encPrimeEquation`,
  `encPrimeCosetBlock`, `encMultiPrimeInstance`, `encMultiPrimeCoset`: heterogeneous prime-product
  assignment, instance, and affine-coset types together with their `enc_structure` encodings.
* `Cslib.Complexity.FinCSP.coordsOf`, `restrictToCoords`, `equationToRow`, `liftBlockCoset`,
  `solvePrimeBlock`.
* `Cslib.Complexity.FinCSP.MultiPrimeCoset.WellFormed`, `toSet`, `optToSet`, `witness`,
  `witnessAssignment`, `solveLinear`.

## Main results

* `Cslib.Complexity.FinCSP.kernelBasisWord_primeEquations_holds_iff`: exactness of
  `FieldOps.kernelBasisWord (zmodBinOps p)` `PrimeEquation ℕ`s on nonempty affine-Maltsev-closed
  row sets in `Fin n → ZMod p`.
* `Cslib.Complexity.FinCSP.MultiPrimeCoset.wellFormed_solveLinear`: block well-formedness of
  returned cosets.
* `Cslib.Complexity.FinCSP.MultiPrimeCoset.witnessAssignment_mem`: witness extraction lies in
  `C.toSet moduli` for every well-formed `MultiPrimeCoset`.
* `Cslib.Complexity.FinCSP.MultiPrimeCoset.WellFormed.block_prime_inj`, `.find?_block_prime`,
  `.find?_block_eq_some`, `.block_coord_spec`, `.block_eq_of_mem_coords`, `.exists_block_of_coord`,
  `.exists_mem_of_block`, `.block_toSet_subset`: block lookup, coordinate disjointness, lifting,
  and inclusion lemmas for well-formed `MultiPrimeCoset`s.
* `Cslib.Complexity.FinCSP.MultiPrimeCoset.toSet_eq_of_blocks`: prime-splitting assembly of
  `C.toSet moduli` from per-prime block projections of a nonempty affine-Maltsev set.
* `Cslib.Complexity.FinCSP.MultiPrimeCoset.solveLinear_spec`: exact solution-set correctness.
* `Cslib.Complexity.FinCSP.MultiPrimeCoset.computableInPolyTime_solveLinear`: uniform multi-tape
  polynomial-time certificate with binary-encoded prime moduli (`encNat`).
* `Cslib.Complexity.FinCSP.MultiPrimeCoset.computableInPolyTime_witness`: uniform multi-tape
  polynomial-time certificate for `MultiPrimeCoset.witness`.

## References

* [L. Barto, A. Krokhin, R. Willard, *Polymorphisms, and How to Use Them*]
  [BartoKrokhinWillard2017] (background survey on algebraic CSPs).
* [H. Chen, *A Rendezvous of Logic, Complexity, and Algebra*][Chen2006CSP], Theorem 4.3 (arXiv v1,
  pp. 15–16; Boolean `ZMod 2` Gaussian-elimination pattern).
-/

public section

namespace Cslib.Complexity.FinCSP

open Cslib.FieldOps Turing.MultiTapeTM
open scoped Matrix

/-- An assignment choosing one residue in `ZMod moduli[k]` for each global coordinate `k`. -/
abbrev MultiPrimeAssignment (moduli : List ℕ) : Type :=
  ∀ k : Fin moduli.length, ZMod moduli[k]

/-- Extend a `MultiPrimeAssignment moduli` to all `k : ℕ`, assigning `0` outside `moduli`, so
`PrimeEquation ℕ` evaluates directly via `PrimeEquation.Holds`. -/
@[expose] def MultiPrimeAssignment.extend {moduli : List ℕ} (x : MultiPrimeAssignment moduli)
    (k : ℕ) : ZMod (moduli.getD k 0) :=
  if h : k < moduli.length then ((x ⟨k, h⟩).val : ZMod (moduli.getD k 0)) else 0

/-- On in-range coordinates, `MultiPrimeAssignment.extend` preserves `ZMod.val`. -/
@[simp] theorem MultiPrimeAssignment.val_extend {moduli : List ℕ}
    (x : MultiPrimeAssignment moduli) {k : ℕ} (h : k < moduli.length) :
    (MultiPrimeAssignment.extend x k).val = (x ⟨k, h⟩).val := by
  simp only [extend, dite_eq_left h]
  have aux : ∀ {m₁ m₂ : ℕ} (a : ZMod m₁), m₁ = m₂ → ((a.val : ℕ) : ZMod m₂).val = a.val := by
    rintro (_ | m) _ a rfl
    · exact Int.natAbs_natCast _
    · exact ZMod.val_natCast_of_lt (ZMod.val_lt a)
  exact aux (x ⟨k, h⟩) (by simp [List.getD_eq_getElem?_getD, h])

/-- Framed encoding of `PrimeTerm ℕ`: unary coordinate index `var`, binary coefficient `coeff`. -/
enc_structure encPrimeTerm : PrimeTerm ℕ where
  var : encUnary,
  coeff : encNat

/-- Framed encoding of `PrimeEquation ℕ`: binary `prime`, framed list `terms` over `encPrimeTerm`
(unary `var`, binary `coeff`), and binary `rhs`. -/
enc_structure encPrimeEquation : PrimeEquation ℕ where
  prime : encNat,
  terms : (encList encPrimeTerm),
  rhs : encNat

/-- One single-prime affine-coset block: a prime modulus `prime`, a list of distinct global
coordinate indices `coords`, and a nonempty affine coset `coset` in
`(ZMod prime) ^ coords.length`. -/
structure PrimeCosetBlock where
  /-- Prime modulus shared by all coordinates in `coords`. -/
  prime : ℕ
  /-- Global coordinate indices in `Fin moduli.length`. -/
  coords : List ℕ
  /-- Nonempty affine coset over `zmodBinOps prime` in dimension `coords.length`. -/
  coset : AffineCoset ℕ
deriving DecidableEq, Repr

/-- Framed encoding of `PrimeCosetBlock`: binary `prime`, unary-indexed framed list `coords`, and
binary-entry `encAffineCoset encNat` record `coset`. -/
enc_structure encPrimeCosetBlock : PrimeCosetBlock where
  prime : encNat,
  coords : (encList encUnary),
  coset : (encAffineCoset encNat)

/-- A system of modular linear equations and single-prime affine-coset restrictions over a
heterogeneous product of prime fields `∏ k : Fin moduli.length, ZMod moduli[k]`. Repeated primes
in `moduli` are permitted. -/
structure MultiPrimeInstance where
  /-- Prime modulus for each global coordinate. -/
  moduli : List ℕ
  /-- Modular linear equations (repeated variables inside one equation sum). -/
  equations : List (PrimeEquation ℕ)
  /-- Additional single-prime affine-coset restrictions (each on a duplicate-free subset of
  coordinates sharing one prime modulus). -/
  cosets : List PrimeCosetBlock
deriving DecidableEq, Repr

/-- Framed encoding of `MultiPrimeInstance`: binary-encoded prime `moduli`, framed `equations`,
and framed `cosets`. -/
enc_structure encMultiPrimeInstance : MultiPrimeInstance where
  moduli : (encList encNat),
  equations : (encList encPrimeEquation),
  cosets : (encList encPrimeCosetBlock)

/-- Representation of a nonempty affine coset in `∏ k : Fin moduli.length, ZMod moduli[k]`,
factored into one `PrimeCosetBlock` per distinct prime in `moduli`. -/
structure MultiPrimeCoset where
  /-- Ambient per-coordinate prime moduli. -/
  moduli : List ℕ
  /-- Prime-grouped affine-coset blocks. -/
  blocks : List PrimeCosetBlock
deriving DecidableEq, Repr

/-- Framed encoding of `MultiPrimeCoset`: binary-encoded `moduli` and framed `blocks`. -/
enc_structure encMultiPrimeCoset : MultiPrimeCoset where
  moduli : (encList encNat),
  blocks : (encList encPrimeCosetBlock)

/-- Global coordinate indices `< moduli.length` carrying modulus `q`, in ascending order. -/
@[expose] def coordsOf (moduli : List ℕ) (q : ℕ) : List ℕ :=
  (List.range moduli.length).filter fun k => decide (moduli.getD k 0 = q)

/-- Restrict a `MultiPrimeAssignment` to `coords` and cast each residue into `ZMod q` (defaulting
out-of-range indices to `0`). When `moduli[coords[j]] = q`, this equals `x ⟨coords[j], _⟩` with
no dependent `cast`. -/
@[expose] def restrictToCoords (moduli : List ℕ) (q : ℕ) (coords : List ℕ)
    (x : MultiPrimeAssignment moduli) (j : Fin coords.length) : ZMod q :=
  if h : coords[j.val] < moduli.length then ((x ⟨coords[j.val], h⟩).val : ZMod q) else 0

/-- Structural well-formedness of a `PrimeCosetBlock` constraint against `moduli`: `b.prime` is
prime, `b.coords` is duplicate-free and in range with modulus `b.prime`, and `b.coset` is
well-formed in dimension `b.coords.length`. -/
@[expose] def PrimeCosetBlock.WellFormed (moduli : List ℕ) (b : PrimeCosetBlock) : Prop :=
  b.prime.Prime ∧ b.coords.Nodup ∧
    (∀ k ∈ b.coords, ∃ h : k < moduli.length, moduli[k] = b.prime) ∧
    b.coset.WellFormed b.coords.length

/-- Satisfaction of a `PrimeCosetBlock` restriction by `x : MultiPrimeAssignment moduli`. -/
@[expose] def PrimeCosetBlock.Holds (moduli : List ℕ) (b : PrimeCosetBlock)
    (x : MultiPrimeAssignment moduli) : Prop :=
  restrictToCoords moduli b.prime b.coords x ∈
    b.coset.toSet (zmodBinOps b.prime) (Nat.cast : ℕ → ZMod b.prime) b.coords.length

/-- Well-formedness of a `MultiPrimeInstance`: all moduli are prime and every equation and coset
block is well-formed relative to `inst.moduli` (using `inst.moduli.getD · 0`, which forces every
referenced variable in range since `0` is not prime). -/
@[expose] def MultiPrimeInstance.WellFormed (inst : MultiPrimeInstance) : Prop :=
  (∀ p ∈ inst.moduli, p.Prime) ∧
    (∀ e ∈ inst.equations, e.WellFormed (inst.moduli.getD · 0)) ∧
    (∀ b ∈ inst.cosets, b.WellFormed inst.moduli)

/-- Exact solution set of a `MultiPrimeInstance` in `MultiPrimeAssignment inst.moduli`. -/
@[expose] def MultiPrimeInstance.solutionSet (inst : MultiPrimeInstance) :
    Set (MultiPrimeAssignment inst.moduli) :=
  {x | (∀ e ∈ inst.equations, e.Holds (MultiPrimeAssignment.extend x)) ∧
    (∀ b ∈ inst.cosets, b.Holds inst.moduli x)}

/-- Well-formedness of a solved `MultiPrimeCoset`: matching `moduli`, one block per prime in
`moduli.dedup`, covering `coordsOf moduli b.prime` with a well-formed `AffineCoset`. -/
@[expose] def MultiPrimeCoset.WellFormed (moduli : List ℕ) (C : MultiPrimeCoset) : Prop :=
  C.moduli = moduli ∧ C.blocks.map (·.prime) = moduli.dedup ∧
    ∀ b ∈ C.blocks, b.coords = coordsOf moduli b.prime ∧ b.coset.WellFormed b.coords.length

/-- Semantic affine coset of `C : MultiPrimeCoset` in `MultiPrimeAssignment moduli`. -/
@[expose] def MultiPrimeCoset.toSet (moduli : List ℕ) (C : MultiPrimeCoset) :
    Set (MultiPrimeAssignment moduli) :=
  {x | ∀ b ∈ C.blocks, b.Holds moduli x}

/-- Semantic set of `Option MultiPrimeCoset`, mapping `none` to `∅`. -/
@[expose] def MultiPrimeCoset.optToSet (moduli : List ℕ) :
    Option MultiPrimeCoset → Set (MultiPrimeAssignment moduli)
  | none => ∅
  | some C => C.toSet moduli

/-- Extract the canonical origin residue list of length `C.moduli.length` from a
`MultiPrimeCoset` (defaulting uncovered coordinates to `0`). -/
@[expose] def MultiPrimeCoset.witness (C : MultiPrimeCoset) : List ℕ :=
  (List.range C.moduli.length).map fun k =>
    match C.blocks.find? fun b => decide (k ∈ b.coords) with
    | none => 0
    | some b => b.coset.origin.getD (b.coords.idxOf k) 0

/-- Interpret `C.witness` as a `MultiPrimeAssignment moduli`. -/
@[expose] def MultiPrimeCoset.witnessAssignment (moduli : List ℕ) (C : MultiPrimeCoset) :
    MultiPrimeAssignment moduli :=
  fun k => ((C.witness.getD k.val 0 : ℕ) : ZMod moduli[k])

/-- Convert a `PrimeEquation ℕ` to a dense `LinearEquation ℕ` on block coordinates `coords`,
summing repeated variable occurrences via `ops.add`. -/
@[expose] def equationToRow (ops : FieldOps ℕ) (coords : List ℕ) (e : PrimeEquation ℕ) :
    LinearEquation ℕ where
  coeffs := (List.range coords.length).map fun j =>
    let k := coords.getD j 0
    e.terms.foldl (fun acc t => if t.var == k then ops.add acc t.coeff else acc) ops.zero
  rhs := e.rhs

/-- Lift a single-prime `PrimeCosetBlock` supported on `b.coords ⊆ coords` into a full-block
`AffineCoset ℕ` of dimension `coords.length`, padding free coordinates with standard basis
vectors. -/
@[expose] def liftBlockCoset (ops : FieldOps ℕ) (coords : List ℕ) (b : PrimeCosetBlock) :
    AffineCoset ℕ :=
  let liftVec (v : List ℕ) : List ℕ :=
    (List.range coords.length).map fun j =>
      let k := coords.getD j 0
      if decide (k ∈ b.coords) then v.getD (b.coords.idxOf k) ops.zero else ops.zero
  let free := (List.range coords.length).filter fun j => !decide (coords.getD j 0 ∈ b.coords)
  let basisMapped := b.coset.basis.map liftVec
  let basisFree := free.map fun j₀ =>
    (List.range coords.length).map fun j => if j = j₀ then ops.one else ops.zero
  ⟨coords.length, liftVec b.coset.origin, basisMapped ++ basisFree⟩

/-- Solve the `q`-prime block of `inst`: solve all `q`-equations via `affineCosetOfEquations`
over `zmodBinOps q`, then intersect with each lifted `q`-coset block via
`FieldOps.affineCosetIntersect`. -/
@[expose] def solvePrimeBlock (inst : MultiPrimeInstance) (q : ℕ) : Option PrimeCosetBlock :=
  let ops := zmodBinOps q
  let coords := coordsOf inst.moduli q
  let eqs := (inst.equations.filter fun e => decide (e.prime = q)).map (equationToRow ops coords)
  let init := ops.affineCosetOfEquations coords.length eqs
  let blocks := inst.cosets.filter fun b => decide (b.prime = q)
  let final := blocks.foldl
    (fun acc b => acc.elim none fun C => ops.affineCosetIntersect C (liftBlockCoset ops coords b))
    init
  final.map fun C => ⟨q, coords, C⟩

/-- Solve a `MultiPrimeInstance` into its exact `Option MultiPrimeCoset` solution set. Checks
constant equations at primes absent from `inst.moduli` and solves each distinct prime block in
`inst.moduli.dedup` via `solvePrimeBlock`. -/
@[expose] def MultiPrimeCoset.solveLinear (inst : MultiPrimeInstance) : Option MultiPrimeCoset :=
  let constOk := inst.equations.all fun e =>
    decide (e.prime ∈ inst.moduli) ||
      decide ((zmodBinOps e.prime).norm e.rhs =
        (zmodBinOps e.prime).norm (zmodBinOps e.prime).zero)
  if !constOk then none
  else
    let solved := inst.moduli.dedup.map (solvePrimeBlock inst)
    if solved.all Option.isSome then
      some ⟨inst.moduli, solved.flatMap fun o => o.elim [] fun b => [b]⟩
    else none

end Cslib.Complexity.FinCSP

end

/-! ### Internal correctness and polynomial-time decomposition lemmas -/

namespace Cslib.Complexity.FinCSP

open Cslib.FieldOps Turing.MultiTapeTM
open scoped Matrix

/-- `coordsOf moduli q` is duplicate-free and contains exactly the indices `k < moduli.length` with
`moduli[k] = q`. -/
public theorem coordsOf_spec (moduli : List ℕ) (q : ℕ) :
    (coordsOf moduli q).Nodup ∧
      ∀ k, k ∈ coordsOf moduli q ↔ ∃ h : k < moduli.length, moduli[k] = q := by
  refine ⟨List.nodup_range.filter _, fun k => ?_⟩
  simp only [coordsOf, List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨hk, hq⟩
    exact ⟨hk, by simpa [List.getD_eq_getElem?_getD, hk] using hq⟩
  · rintro ⟨hk, hq⟩
    exact ⟨hk, by simpa [List.getD_eq_getElem?_getD, hk] using hq⟩

theorem equationToRow_spec {moduli : List ℕ} {q : ℕ} {e : PrimeEquation ℕ}
    (hprime : e.prime = q) (he : e.WellFormed (moduli.getD · 0))
    (x : MultiPrimeAssignment moduli) :
    decodeVec (zmodBinOps q) (Nat.cast : ℕ → ZMod q) (coordsOf moduli q).length
        (equationToRow (zmodBinOps q) (coordsOf moduli q) e).coeffs ⬝ᵥ
        restrictToCoords moduli q (coordsOf moduli q) x = (e.rhs : ZMod q) ↔
      e.Holds (MultiPrimeAssignment.extend x) := by
  subst hprime
  have : NeZero e.prime := ⟨he.1.ne_zero⟩
  have hring := zmodBinOps_ringLawful (p := e.prime)
  set coords := coordsOf moduli e.prime
  have hcoords := coordsOf_spec moduli e.prime
  have hfold (k : ℕ) :
      ((e.terms.foldl
          (fun acc t => if t.var == k then (zmodBinOps e.prime).add acc t.coeff else acc)
          (zmodBinOps e.prime).zero : ℕ) : ZMod e.prime) =
        (e.terms.map fun t => if t.var == k then (t.coeff : ZMod e.prime) else 0).sum := by
    have hhom : List.foldl
        (fun acc t => acc + if t.var == k then (t.coeff : ZMod e.prime) else 0)
        ((zmodBinOps e.prime).zero : ZMod e.prime) e.terms =
        ((e.terms.foldl
          (fun acc t => if t.var == k then (zmodBinOps e.prime).add acc t.coeff else acc)
          (zmodBinOps e.prime).zero : ℕ) : ZMod e.prime) :=
      List.foldl_hom (Nat.cast : ℕ → ZMod e.prime) fun acc t => by
        split_ifs <;> simp [hring.toRing_add]
    rw [List.sum_eq_foldl, List.foldl_map, ← hhom, hring.toRing_zero]
  have hswap (f : Fin coords.length → PrimeTerm ℕ → ZMod e.prime) :
      (∑ j : Fin coords.length, (e.terms.map (f j)).sum) =
        (e.terms.map fun t => ∑ j : Fin coords.length, f j t).sum := by
    induction e.terms with
    | nil => simp
    | cons _ _ ih => simp [Finset.sum_add_distrib, ih]
  rw [PrimeEquation.Holds]
  refine iff_of_eq (congrArg (· = (e.rhs : ZMod e.prime)) ?_)
  simp only [dotProduct, decodeVec, equationToRow, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_range, Fin.isLt, Option.map_some, Option.getD_some,
    List.getElem?_eq_getElem, hfold]
  have hmul : ∀ j : Fin coords.length,
      (e.terms.map fun t => if t.var == coords[j.val] then (t.coeff : ZMod e.prime) else 0).sum *
        restrictToCoords moduli e.prime coords x j =
      (e.terms.map fun t =>
        (if t.var == coords[j.val] then (t.coeff : ZMod e.prime) else 0) *
          restrictToCoords moduli e.prime coords x j).sum := fun j =>
    (List.sum_map_hom e.terms _
      (AddMonoidHom.mulRight (restrictToCoords moduli e.prime coords x j))).symm
  simp_rw [hmul, hswap]
  refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
  have hvar := he.2 t ht
  have hlt : t.var < moduli.length := by
    by_contra hge
    simp [List.getD_eq_getElem?_getD, Nat.le_of_not_lt hge, he.1.ne_zero.symm] at hvar
  have hmem : t.var ∈ coords :=
    (hcoords.2 t.var).2 ⟨hlt, by simpa [List.getD_eq_getElem?_getD, hlt] using hvar⟩
  obtain ⟨j₀, hj₀, hcoord⟩ := List.mem_iff_getElem.mp hmem
  rw [Finset.sum_eq_single ⟨j₀, hj₀⟩]
  · simp only [restrictToCoords, hcoord, beq_self_eq_true, ↓reduceIte, dite_eq_left hlt,
      MultiPrimeAssignment.val_extend x hlt]
    congr 2
    exact congrArg (fun k : Fin moduli.length => (x k).val) (Fin.ext hcoord)
  · intro j _ hne
    have hne' : t.var ≠ coords[j.val] := fun h =>
      hne (Fin.ext ((hcoords.1.getElem_inj_iff).mp (hcoord.trans h) |>.symm))
    simp [beq_false_of_ne hne']
  · simp

theorem wellFormed_liftBlockCoset {moduli : List ℕ} {q : ℕ} {b : PrimeCosetBlock}
    (hprime : b.prime = q) (hb : b.WellFormed moduli) :
    (liftBlockCoset (zmodBinOps q) (coordsOf moduli q) b).WellFormed
      (coordsOf moduli q).length := by
  let coords := coordsOf moduli q
  have hcoords := coordsOf_spec moduli q
  rcases hb with ⟨_, hbnodup, hbmem, _, _, hblen, _⟩
  refine ⟨rfl, by simp [liftBlockCoset], ?_, ?_⟩
  · simp only [liftBlockCoset, List.length_append, List.length_map, hblen]
    have hsub : b.coords ⊆ coords := fun k hk =>
      (hcoords.2 k).2 (hprime ▸ hbmem k hk)
    have hperm : (coords.filter fun k => decide (k ∈ b.coords)).Perm b.coords :=
      (List.perm_ext_iff_of_nodup (hcoords.1.filter _) hbnodup).2 fun k => by
        simp only [List.mem_filter, decide_eq_true_eq]
        exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
    rw [List.length_filter_range_getD coords 0 (fun k => !decide (k ∈ b.coords)), ← hperm.length_eq]
    exact (List.length_eq_length_filter_add (fun k => decide (k ∈ b.coords))).symm
  · intro row hrow
    simp only [liftBlockCoset, List.mem_append, List.mem_map] at hrow
    rcases hrow with ⟨v, _, rfl⟩ | ⟨j₀, _, rfl⟩ <;> simp

theorem mem_toSet_liftBlockCoset_iff {moduli : List ℕ} {q : ℕ}
    {b : PrimeCosetBlock} (hprime : b.prime = q) (hb : b.WellFormed moduli)
    (x : MultiPrimeAssignment moduli) :
    restrictToCoords moduli q (coordsOf moduli q) x ∈
        (liftBlockCoset (zmodBinOps q) (coordsOf moduli q) b).toSet
          (zmodBinOps q) (Nat.cast : ℕ → ZMod q) (coordsOf moduli q).length ↔
      b.Holds moduli x := by
  subst hprime
  set ops := zmodBinOps b.prime
  set coords := coordsOf moduli b.prime
  rcases hb with ⟨hqprime, hbnodup, hbmem, hbwf⟩
  have hring := @zmodBinOps_ringLawful b.prime ⟨hqprime.ne_zero⟩
  let liftVec (v : List ℕ) : List ℕ := (List.range coords.length).map fun j =>
    if decide (coords.getD j 0 ∈ b.coords) then v.getD (b.coords.idxOf (coords.getD j 0)) ops.zero
    else ops.zero
  let free := (List.range coords.length).filter fun j => !decide (coords.getD j 0 ∈ b.coords)
  let basisFree := free.map fun j₀ =>
    (List.range coords.length).map fun j => if j = j₀ then ops.one else ops.zero
  have hfree_mem (j : Fin coords.length) : j.val ∈ free ↔ coords[j.val] ∉ b.coords := by
    simp [free, j.isLt, List.getD_eq_getElem?_getD]
  have hfree_lt (m : Fin free.length) : free[m.val] < coords.length :=
    List.mem_range.1 (List.mem_of_mem_filter (List.getElem_mem m.isLt))
  let C' := liftBlockCoset ops coords b
  have hlen : b.coords.length + free.length = coords.length := by
    simpa [C', liftBlockCoset, hbwf.2.2.1, free] using
      (wellFormed_liftBlockCoset rfl ⟨hqprime, hbnodup, hbmem, hbwf⟩).2.2.1
  have hdecode_lift (v : List ℕ) (j : Fin coords.length) :
      decodeVec ops (Nat.cast : ℕ → ZMod b.prime) coords.length (liftVec v) j =
        if h : coords[j.val] ∈ b.coords then decodeVec ops Nat.cast b.coords.length v
          ⟨b.coords.idxOf coords[j.val], List.idxOf_lt_length_of_mem h⟩ else 0 := by
    simp only [decodeVec, liftVec, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range j.isLt, Option.map_some, Option.getD_some,
      List.getElem?_eq_getElem j.isLt, decide_eq_true_eq]
    split_ifs <;> [rfl; exact hring.toRing_zero]
  have hdecode_free (m : Fin free.length) (j : Fin coords.length) :
      decodeVec ops (Nat.cast : ℕ → ZMod b.prime) coords.length (basisFree.getD m.val []) j =
        if j.val = free[m.val] then 1 else 0 := by
    simp only [decodeVec, basisFree, List.getD_eq_getElem?_getD, List.getElem?_map, Option.map_some,
      List.getElem?_eq_getElem m.isLt, List.getElem?_range j.isLt, Option.getD_some]
    split_ifs <;> simp [ops, hring.toRing_one, hring.toRing_zero]
  have hrestrict {j : Fin coords.length} (hj : coords[j.val] ∈ b.coords) :
      restrictToCoords moduli b.prime coords x j = restrictToCoords moduli b.prime b.coords x
        ⟨b.coords.idxOf coords[j.val], List.idxOf_lt_length_of_mem hj⟩ := by
    have hidx := List.getElem_idxOf (List.idxOf_lt_length_of_mem hj)
    simp only [restrictToCoords, dite_eq_left (hbmem _ hj).1,
      dite_eq_left (hidx.symm ▸ (hbmem _ hj).1)]
    exact congrArg (fun k => ((x k).val : ZMod b.prime)) (Fin.ext hidx.symm)
  have heval (c : Fin coords.length → ZMod b.prime) (j : Fin coords.length) :
      ((decodeVec ops Nat.cast coords.length C'.origin + ∑ k, c k • decodeVec ops Nat.cast
          coords.length (C'.basis.getD k.val [])) : Fin coords.length → ZMod b.prime) j =
        if h : coords[j.val] ∈ b.coords then
          ((decodeVec ops (Nat.cast : ℕ → ZMod b.prime) b.coords.length b.coset.origin + ∑ i,
              c ((Fin.castAdd free.length i).cast hlen) • decodeVec ops Nat.cast b.coords.length
              (b.coset.basis.getD i.val [])) : Fin b.coords.length → ZMod b.prime)
            ⟨b.coords.idxOf coords[j.val], List.idxOf_lt_length_of_mem h⟩
        else c ((Fin.natAdd b.coords.length ⟨free.idxOf j.val,
          List.idxOf_lt_length_of_mem ((hfree_mem j).2 h)⟩).cast hlen) := by
    have hmap (i : Fin b.coords.length) :
        C'.basis.getD i.val [] = liftVec (b.coset.basis.getD i.val []) := by
      rw [show C'.basis = b.coset.basis.map liftVec ++ basisFree from rfl, List.getD_append _ _ _ _
        (by simp [hbwf.2.2.1]), List.getD_eq_getElem _ _ (by simp [hbwf.2.2.1]), List.getElem_map,
        List.getD_eq_getElem _ _ (hbwf.2.2.1.symm ▸ i.isLt)]
    have hfr (m : Fin free.length) :
        C'.basis.getD (b.coords.length + m.val) [] = basisFree.getD m.val [] := by
      rw [show C'.basis = b.coset.basis.map liftVec ++ basisFree from rfl, List.getD_append_right
        _ _ _ _ (by simp [hbwf.2.2.1]), List.length_map, hbwf.2.2.1, Nat.add_sub_cancel_left]
    rw [show C'.origin = liftVec b.coset.origin from rfl,
      Pi.add_apply, Finset.sum_apply, ← Fin.sum_congr' _ hlen, Fin.sum_univ_add]
    simp only [Pi.smul_apply, smul_eq_mul, Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd, hmap, hfr]
    split_ifs with hj
    · have hzero (m : Fin free.length) : decodeVec ops (Nat.cast : ℕ → ZMod b.prime) coords.length
          (basisFree.getD m.val []) j = 0 := by
        rw [hdecode_free m j, ite_eq_right fun heq =>
          (hfree_mem ⟨free[m.val], hfree_lt m⟩).1 (List.getElem_mem m.isLt) (by simp [← heq, hj])]
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hdecode_lift _ j,
        dite_eq_left hj, hzero, mul_zero, Finset.sum_const_zero, add_zero]
    · let m₀ : Fin _ := ⟨free.idxOf j.val, List.idxOf_lt_length_of_mem ((hfree_mem j).2 hj)⟩
      have hm₀ : free[m₀.val] = j.val := List.getElem_idxOf m₀.isLt
      simp only [hdecode_lift _ j, dite_eq_right hj, mul_zero, Finset.sum_const_zero, zero_add]
      refine (Finset.sum_eq_single m₀ (fun m _ hne => ?_) (by simp)).trans ?_
      · rw [hdecode_free m j, ite_eq_right fun heq => hne (Fin.ext (((List.nodup_range.filter
          _).getElem_inj_iff).1 (hm₀.trans heq)).symm), mul_zero]
      · rw [hdecode_free m₀ j, hm₀, ite_eq_left rfl, mul_one]
  simp only [PrimeCosetBlock.Holds, AffineCoset.toSet, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun i => c ((Fin.castAdd free.length i).cast hlen), funext fun i => ?_⟩
    let j : Fin coords.length := ⟨coords.idxOf b.coords[i.val], List.idxOf_lt_length_of_mem
      (((coordsOf_spec moduli b.prime).2 _).2 (hbmem _ (List.getElem_mem i.isLt)))⟩
    have hj : coords[j.val] ∈ b.coords := (List.getElem_idxOf j.isLt) ▸ List.getElem_mem i.isLt
    have hidx : (⟨b.coords.idxOf coords[j.val], List.idxOf_lt_length_of_mem hj⟩ : Fin _) = i :=
      Fin.ext (by simp [j, List.getElem_idxOf j.isLt, hbnodup.idxOf_getElem])
    have hhfj := congrFun hc j
    rw [heval c j, dite_eq_left hj, hrestrict hj, hidx] at hhfj
    exact hhfj
  · rintro ⟨c₁, hc₁⟩
    refine ⟨Fin.addCases c₁ (fun m => restrictToCoords moduli b.prime coords x
      ⟨free[m.val], hfree_lt m⟩) ∘ Fin.cast hlen.symm, funext fun j => ?_⟩
    rw [heval]
    simp only [Function.comp_apply, Fin.cast_cast, Fin.cast_refl, id_eq,
      Fin.addCases_left, Fin.addCases_right]
    split_ifs with hj
    · rw [← hc₁, ← hrestrict hj]
    · exact congrArg (restrictToCoords moduli b.prime coords x)
        (Fin.ext (List.getElem_idxOf (List.idxOf_lt_length_of_mem ((hfree_mem j).2 hj))).symm)

theorem solvePrimeBlock_wellFormed (inst : MultiPrimeInstance) (q : ℕ) {b : PrimeCosetBlock}
    (hb : solvePrimeBlock inst q = some b) :
    b.prime = q ∧ b.coords = coordsOf inst.moduli q ∧ b.coset.WellFormed b.coords.length := by
  dsimp only [solvePrimeBlock] at hb
  rw [Option.map_eq_some_iff] at hb
  rcases hb with ⟨C, hfinal, rfl⟩
  refine ⟨rfl, rfl, ?_⟩
  let ops := zmodBinOps q
  let coords := coordsOf inst.moduli q
  have hfold : ∀ (l : List PrimeCosetBlock) (init : Option (AffineCoset ℕ)),
      (∀ C₀, init = some C₀ → C₀.WellFormed coords.length) →
      ∀ C', l.foldl (fun acc b => acc.elim none fun C =>
        ops.affineCosetIntersect C (liftBlockCoset ops coords b)) init = some C' →
      C'.WellFormed coords.length := by
    intro l
    induction l with
    | nil => exact fun init hinit C' hC' => hinit C' hC'
    | cons _ l ih =>
      intro init hinit C' hC'
      refine ih _ (fun C₁ hC₁ => ?_) C' hC'
      rcases init with _ | C₀
      · cases hC₁
      · exact (hinit C₀ rfl).1 ▸ wellFormed_affineCosetIntersect ops hC₁
  exact hfold _ _
    (fun _ hC₀ => wellFormed_affineCosetOfEquations ops coords.length _ hC₀) C hfinal

theorem solvePrimeBlock_spec (inst : MultiPrimeInstance) (hwf : inst.WellFormed)
    (q : ℕ) (hq : q ∈ inst.moduli) :
    ∀ x : MultiPrimeAssignment inst.moduli,
      (∃ b, solvePrimeBlock inst q = some b ∧ b.Holds inst.moduli x) ↔
        (∀ e ∈ inst.equations, e.prime = q → e.Holds (MultiPrimeAssignment.extend x)) ∧
        (∀ b ∈ inst.cosets, b.prime = q → b.Holds inst.moduli x) := by
  intro x
  have : Fact q.Prime := ⟨hwf.1 q hq⟩
  have hlawful := zmodBinOps_lawful (p := q)
  set ops := zmodBinOps q
  set coords := coordsOf inst.moduli q
  set eqs := (inst.equations.filter fun e => decide (e.prime = q)).map (equationToRow ops coords)
  set blocks := inst.cosets.filter fun b => decide (b.prime = q)
  let step : Option (AffineCoset ℕ) → PrimeCosetBlock → Option (AffineCoset ℕ) :=
    fun acc b => acc.elim none fun C => ops.affineCosetIntersect C (liftBlockCoset ops coords b)
  have hfold : ∀ (l : List PrimeCosetBlock) (init : Option (AffineCoset ℕ)),
      (∀ C, init = some C → C.WellFormed coords.length) →
      (∀ b ∈ l, b.prime = q ∧ b.WellFormed inst.moduli) →
      AffineCoset.optToSet ops (Nat.cast : ℕ → ZMod q) coords.length (l.foldl step init) =
        AffineCoset.optToSet ops (Nat.cast : ℕ → ZMod q) coords.length init ∩
          {v | ∀ b ∈ l, v ∈ (liftBlockCoset ops coords b).toSet ops
            (Nat.cast : ℕ → ZMod q) coords.length} := by
    intro l
    induction l with
    | nil =>
      intro init _ _
      ext v
      simp
    | cons b l ih =>
      intro init hinit hl
      have hb := hl b (by simp)
      have hblift : (liftBlockCoset ops coords b).WellFormed coords.length :=
        wellFormed_liftBlockCoset hb.1 hb.2
      have hstep_wf : ∀ C, step init b = some C → C.WellFormed coords.length := by
        cases init with
        | none => intro C hC; cases hC
        | some C₀ =>
          intro C hC
          exact (Lawful.affineCosetIntersect_spec hlawful (hinit C₀ rfl) hblift).1 C hC
      have hstep_set :
          AffineCoset.optToSet ops (Nat.cast : ℕ → ZMod q) coords.length (step init b) =
            AffineCoset.optToSet ops (Nat.cast : ℕ → ZMod q) coords.length init ∩
              (liftBlockCoset ops coords b).toSet ops (Nat.cast : ℕ → ZMod q) coords.length := by
        cases init with
        | none => simp [step, AffineCoset.optToSet]
        | some C₀ =>
          exact (Lawful.affineCosetIntersect_spec hlawful (hinit C₀ rfl) hblift).2
      rw [List.foldl_cons, ih (step init b) hstep_wf (fun b' hb' => hl b' (by simp [hb'])),
        hstep_set]
      ext v
      simp [Set.mem_inter_iff, forall_eq_or_imp, and_assoc]
  have hblocks : ∀ b ∈ blocks, b.prime = q ∧ b.WellFormed inst.moduli := by
    intro b hb
    simp only [blocks, List.mem_filter, decide_eq_true_eq] at hb
    exact ⟨hb.2, hwf.2.2 b hb.1⟩
  have hopt :
      (∃ b, solvePrimeBlock inst q = some b ∧ b.Holds inst.moduli x) ↔
        restrictToCoords inst.moduli q coords x ∈
          AffineCoset.optToSet ops (Nat.cast : ℕ → ZMod q) coords.length
            (blocks.foldl step (ops.affineCosetOfEquations coords.length eqs)) := by
    dsimp only [solvePrimeBlock]
    change (∃ b : PrimeCosetBlock,
        Option.map (fun C => (⟨q, coords, C⟩ : PrimeCosetBlock))
          (blocks.foldl step (ops.affineCosetOfEquations coords.length eqs)) = some b ∧
        b.Holds inst.moduli x) ↔ _
    cases blocks.foldl step (ops.affineCosetOfEquations coords.length eqs) with
    | none => simp [AffineCoset.optToSet]
    | some C => simp [PrimeCosetBlock.Holds, AffineCoset.optToSet, ops]
  rw [hopt, hfold blocks _ (fun _ hC => wellFormed_affineCosetOfEquations ops coords.length eqs hC)
    hblocks, Lawful.affineCosetOfEquations_spec hlawful coords.length eqs]
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  refine and_congr ?_ ?_
  · simp only [eqs, List.mem_map, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h e he hprime =>
        (equationToRow_spec hprime (hwf.2.1 e he) x).1 (h _ ⟨e, ⟨he, hprime⟩, rfl⟩),
      fun h row ⟨e, ⟨he, hprime⟩, hrow⟩ =>
        hrow ▸ (equationToRow_spec hprime (hwf.2.1 e he) x).2 (h e he hprime)⟩
  · simp only [blocks, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h b hb hprime =>
        (mem_toSet_liftBlockCoset_iff hprime (hwf.2.2 b hb) x).1 (h b ⟨hb, hprime⟩),
      fun h b ⟨hb, hprime⟩ =>
        (mem_toSet_liftBlockCoset_iff hprime (hwf.2.2 b hb) x).2 (h b hb hprime)⟩

theorem constEquation_holds_iff {moduli : List ℕ} {e : PrimeEquation ℕ}
    (he : e.WellFormed (moduli.getD · 0)) (hnot : e.prime ∉ moduli)
    (x : MultiPrimeAssignment moduli) :
    e.Holds (MultiPrimeAssignment.extend x) ↔
      (zmodBinOps e.prime).norm e.rhs =
        (zmodBinOps e.prime).norm (zmodBinOps e.prime).zero := by
  have : Fact e.prime.Prime := ⟨he.1⟩
  have hnil : e.terms = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    intro t ht
    have hm := he.2 t ht
    by_cases hlt : t.var < moduli.length
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt,
        Option.getD_some] at hm
      exact hnot (hm ▸ List.getElem_mem hlt)
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hlt),
        Option.getD_none] at hm
      exact he.1.ne_zero hm.symm
  have hlawful := zmodBinOps_lawful (p := e.prime)
  rw [PrimeEquation.Holds, hnil, List.map_nil, List.sum_nil, eq_comm,
    hlawful.norm_eq_iff, hlawful.toRing_zero]

/-- Restricting `C.witnessAssignment moduli` to any prime block `b ∈ C.blocks` recovers the decoded
origin vector of `b`. -/
public theorem restrictToCoords_witnessAssignment {moduli : List ℕ} {C : MultiPrimeCoset}
    (hC : C.WellFormed moduli) {b : PrimeCosetBlock} (hb : b ∈ C.blocks) :
    restrictToCoords moduli b.prime b.coords (C.witnessAssignment moduli) =
      decodeVec (zmodBinOps b.prime) (Nat.cast : ℕ → ZMod b.prime) b.coords.length
        b.coset.origin := by
  ext j
  rcases hC with ⟨hmod, hprimes, hblocks⟩
  obtain ⟨hb_coords, hb_wf⟩ := hblocks b hb
  have hspec := coordsOf_spec moduli b.prime
  have hnodup : b.coords.Nodup := hb_coords ▸ hspec.1
  have hk_mem : b.coords[j.val] ∈ coordsOf moduli b.prime := hb_coords ▸ List.getElem_mem j.isLt
  obtain ⟨hk_lt, hk_mod⟩ := (hspec.2 b.coords[j.val]).mp hk_mem
  have hfind : C.blocks.find? (fun b' => decide (b.coords[j.val] ∈ b'.coords)) = some b := by
    cases hf : C.blocks.find? (fun b' => decide (b.coords[j.val] ∈ b'.coords)) with
    | none =>
      have hfalse := List.find?_eq_none.mp hf b hb
      simp only [decide_eq_true_eq] at hfalse
      exact absurd (List.getElem_mem j.isLt) hfalse
    | some b' =>
      have hb' : b' ∈ C.blocks := List.mem_of_find?_eq_some hf
      have hk_b' : b.coords[j.val] ∈ b'.coords := by
        have hdec := List.find?_some
          (p := fun b' : PrimeCosetBlock => decide (b.coords[j.val] ∈ b'.coords)) hf
        exact of_decide_eq_true hdec
      obtain ⟨hb'_coords, _⟩ := hblocks b' hb'
      obtain ⟨_, hk_mod'⟩ := ((coordsOf_spec moduli b'.prime).2 b.coords[j.val]).mp
        (hb'_coords ▸ hk_b')
      have hprime_eq : b'.prime = b.prime := hk_mod'.symm.trans hk_mod
      have hnodup_primes : (C.blocks.map (·.prime)).Nodup := hprimes ▸ List.nodup_dedup moduli
      obtain ⟨i₁, hi₁, hi₁_eq⟩ := List.mem_iff_getElem.mp hb'
      obtain ⟨i₂, hi₂, hi₂_eq⟩ := List.mem_iff_getElem.mp hb
      have hi_eq : i₁ = i₂ := by
        have hinj := List.nodup_iff_injective_getElem.mp hnodup_primes
        exact congrArg Fin.val (@hinj ⟨i₁, by simpa using hi₁⟩ ⟨i₂, by simpa using hi₂⟩
          (by simpa [hi₁_eq, hi₂_eq] using hprime_eq))
      subst hi_eq
      rw [← hi₁_eq, hi₂_eq]
  have hj_orig : j.val < b.coset.origin.length := hb_wf.2.1.symm ▸ j.isLt
  have hwit : C.witness.getD b.coords[j.val] 0 = b.coset.origin[j.val]'hj_orig := by
    have hlt_C : b.coords[j.val] < C.moduli.length := hmod ▸ hk_lt
    simp only [MultiPrimeCoset.witness, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hlt_C, Option.map_some, Option.getD_some, hfind]
    rw [List.Nodup.idxOf_getElem hnodup j.val j.isLt]
    simp only [List.getElem?_eq_getElem hj_orig, Option.getD_some]
  have hcast :
      ∀ {m₁ m₂ : ℕ} (n : ℕ), m₁ = m₂ → ((n : ZMod m₁).val : ZMod m₂) = (n : ZMod m₂) := by
    rintro (_ | m) _ n rfl
    · exact congrArg (Nat.cast : ℕ → ℤ) (Int.natAbs_natCast n)
    · exact ZMod.natCast_zmod_val _
  simp only [restrictToCoords, dite_eq_left hk_lt, MultiPrimeCoset.witnessAssignment, decodeVec]
  rw [hcast _ hk_mod, hwit, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_orig,
    Option.getD_some]

theorem isPolyTime_coordsOf :
    ComputableInPolyTime (fun p : List ℕ × ℕ => coordsOf p.1 p.2)
      (encProd (encList encNat) encNat) (encList encUnary) := by
  polytime [coordsOf]

theorem isPolyTime_equationToRow :
    ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × PrimeEquation ℕ => equationToRow (zmodBinOps p.1.1) p.1.2 p.2)
      (encProd (encProd encNat (encList encUnary)) encPrimeEquation)
      (encLinearEquation encNat) := by
  obtain ⟨B, hB, _, hadd_le, _, _⟩ := zmodBinOps_isPolyTime.elemBound
  have hq : ComputableInPolyTime (fun x : ((ℕ × List ℕ) × PrimeEquation ℕ) × ℕ => x.1.1.1)
      (encProd (encProd (encProd encNat (encList encUnary)) encPrimeEquation) encUnary) encNat := by
    polytime
  have hzero : ComputableInPolyTime
      (fun x : ((ℕ × List ℕ) × PrimeEquation ℕ) × ℕ => (zmodBinOps x.1.1.1).zero)
      (encProd (encProd (encProd encNat (encList encUnary)) encPrimeEquation) encUnary) encNat :=
    zmodBinOps_isPolyTime.zero hq
  have hB' : PolyBounded (fun x : ((ℕ × List ℕ) × PrimeEquation ℕ) × ℕ =>
      (encProd (encProd (encProd encNat (encList encUnary)) encPrimeEquation) encUnary x).length)
      (fun x => B x.1.1.1 + (encNat (zmodBinOps x.1.1.1).zero).length) := by
    have _ := hB.comp hq.polyBounded_length
    have _ := hzero.polyBounded_length
    growth_poly
  have hstep : ComputableInPolyTime
      (fun r : ((ℕ × ℕ) × ℕ) × PrimeTerm ℕ =>
        if r.2.var == r.1.1.2 then (zmodBinOps r.1.1.1).add r.1.2 r.2.coeff else r.1.2)
      (encProd (encProd (encProd encNat encUnary) encNat) encPrimeTerm) encNat :=
    (ComputableInPolyTime.beq (by polytime) (by polytime)).ite'
      (zmodBinOps_isPolyTime.add (by polytime) (by polytime) (by polytime)) (by polytime)
  let f : (ℕ × List ℕ) × PrimeEquation ℕ → ℕ → ℕ := fun p j =>
    p.2.terms.foldl
      (fun acc t => if t.var == p.1.2.getD j 0 then (zmodBinOps p.1.1).add acc t.coeff else acc)
      (zmodBinOps p.1.1).zero
  have hcoeff : ComputableInPolyTime (fun x : ((ℕ × List ℕ) × PrimeEquation ℕ) × ℕ => f x.1 x.2)
      (encProd (encProd (encProd encNat (encList encUnary)) encPrimeEquation) encUnary) encNat :=
    ComputableInPolyTime.foldlWith_inv (par := fun x => (x.1.1.1, x.1.1.2.getD x.2 0))
      (list := fun x => x.1.2.terms) (init := fun x => (zmodBinOps x.1.1.1).zero)
      (step := fun qk acc t => if t.var == qk.2 then (zmodBinOps qk.1).add acc t.coeff else acc)
      (by polytime) (by polytime) hzero hstep
      (fun x acc => (encNat acc).length ≤ B x.1.1.1 + (encNat (zmodBinOps x.1.1.1).zero).length)
      (fun _ => Nat.le_add_left _ _)
      (fun x acc t _ hacc => by
        dsimp only
        split_ifs
        · exact (hadd_le x.1.1.1 acc t.coeff).trans (Nat.le_add_right _ _)
        · exact hacc)
      hB' (fun _ _ h => h)
  have hrange : ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × PrimeEquation ℕ => List.range p.1.2.length)
      (encProd (encProd encNat (encList encUnary)) encPrimeEquation) (encList encUnary) := by
    polytime
  have hcoeffs := ComputableInPolyTime.mapWithInput hrange hcoeff
  have hrhs : ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × PrimeEquation ℕ => p.2.rhs)
      (encProd (encProd encNat (encList encUnary)) encPrimeEquation) encNat := by polytime
  exact encLinearEquation_mk_polyTime encNat hcoeffs hrhs

theorem isPolyTime_liftBlockCoset :
    ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × PrimeCosetBlock => liftBlockCoset (zmodBinOps p.1.1) p.1.2 p.2)
      (encProd (encProd encNat (encList encUnary)) encPrimeCosetBlock)
      (encAffineCoset encNat) := by
  let encIn := encProd (encProd encNat (encList encUnary)) encPrimeCosetBlock
  let liftVec (p : (ℕ × List ℕ) × PrimeCosetBlock) (v : List ℕ) : List ℕ :=
    (List.range p.1.2.length).map fun j =>
      let k := p.1.2.getD j 0
      if decide (k ∈ p.2.coords) then v.getD (p.2.coords.idxOf k) (zmodBinOps p.1.1).zero
      else (zmodBinOps p.1.1).zero
  let basisFree (p : (ℕ × List ℕ) × PrimeCosetBlock) : List (List ℕ) :=
    ((List.range p.1.2.length).filter fun j => !decide (p.1.2.getD j 0 ∈ p.2.coords)).map
      fun j₀ => (List.range p.1.2.length).map fun j =>
        if j = j₀ then (zmodBinOps p.1.1).one else (zmodBinOps p.1.1).zero
  have hlift : ComputableInPolyTime (fun q : ((ℕ × List ℕ) × PrimeCosetBlock) × List ℕ =>
      liftVec q.1 q.2) (encProd encIn (encList encNat)) (encList encNat) := by
    refine ComputableInPolyTime.mapWithInput (by polytime) ?_
    have hz : ComputableInPolyTime
        (fun r : (((ℕ × List ℕ) × PrimeCosetBlock) × List ℕ) × ℕ => (zmodBinOps r.1.1.1.1).zero)
        (encProd (encProd encIn (encList encNat)) encUnary) encNat :=
      zmodBinOps_isPolyTime.zero (by polytime)
    exact ComputableInPolyTime.ite (by polytime)
      (ComputableInPolyTime.listGetD_dyn (by polytime) (by polytime) hz) hz
  have hfree : ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × PrimeCosetBlock =>
        (List.range p.1.2.length).filter fun j => !decide (p.1.2.getD j 0 ∈ p.2.coords))
      encIn (encList encUnary) := by
    polytime
  have hbasisFree : ComputableInPolyTime basisFree encIn (encList (encList encNat)) := by
    apply ComputableInPolyTime.mapWithInput hfree
    apply ComputableInPolyTime.mapWithInput (by polytime)
    apply ComputableInPolyTime.ite_decide (by polytime)
    · exact zmodBinOps_isPolyTime.one (by polytime)
    · exact zmodBinOps_isPolyTime.zero (by polytime)
  have horigin : ComputableInPolyTime (fun p => liftVec p p.2.coset.origin)
      encIn (encList encNat) :=
    hlift.comp (ComputableInPolyTime.id'.prod (by polytime))
  have hbasis : ComputableInPolyTime (fun p => p.2.coset.basis.map (liftVec p) ++ basisFree p)
      encIn (encWordMatrix encNat) :=
    (ComputableInPolyTime.listAppend (encList encNat)).comp
      ((ComputableInPolyTime.mapWithInput (by polytime) hlift).prod hbasisFree)
  unfold liftBlockCoset
  dsimp only
  exact encAffineCoset_mk_polyTime encNat (by polytime) horigin hbasis

theorem isPolyTime_solvePrimeBlock :
    ComputableInPolyTime (fun p : MultiPrimeInstance × ℕ => solvePrimeBlock p.1 p.2)
      (encProd encMultiPrimeInstance encNat) (encSilentOption encPrimeCosetBlock) := by
  open ComputableInPolyTime in
  let encIn := encProd encMultiPrimeInstance encNat
  have hq : ComputableInPolyTime (fun p : MultiPrimeInstance × ℕ => p.2) encIn encNat := by polytime
  have hcoords : ComputableInPolyTime (fun p : MultiPrimeInstance × ℕ => coordsOf p.1.moduli p.2)
      encIn (encList encUnary) :=
    isPolyTime_coordsOf.comp ((by polytime :
      ComputableInPolyTime (fun p : MultiPrimeInstance × ℕ => p.1.moduli) encIn
        (encList encNat)).prod hq)
  have hcols : ComputableInPolyTime
      (fun p : MultiPrimeInstance × ℕ => (coordsOf p.1.moduli p.2).length) encIn encUnary := by
    polytime
  have heqs : ComputableInPolyTime
      (fun p : MultiPrimeInstance × ℕ =>
        (p.1.equations.filter fun e => decide (e.prime = p.2)).map
          (equationToRow (zmodBinOps p.2) (coordsOf p.1.moduli p.2)))
      encIn (encList (encLinearEquation encNat)) :=
    mapWithInput
      (filterWithInput (by polytime) (decide_eq' (encB := encNat) (by polytime) (by polytime)))
      (isPolyTime_equationToRow.comp
        (((hq.comp (fst encIn encPrimeEquation)).prod
          (hcoords.comp (fst encIn encPrimeEquation))).prod (snd encIn encPrimeEquation)))
  have hinit := FieldOps.IsPolyTime.affineCosetOfEquations zmodBinOps_isPolyTime hq hcols heqs
  have hblocks : ComputableInPolyTime
      (fun p : MultiPrimeInstance × ℕ => p.1.cosets.filter fun b => decide (b.prime = p.2))
      encIn (encList encPrimeCosetBlock) :=
    filterWithInput (by polytime) (decide_eq' (encB := encNat) (by polytime) (by polytime))
  obtain ⟨B, hB, _, hadd_le, hsub_le, _⟩ := zmodBinOps_isPolyTime.elemBound
  let M (p : MultiPrimeInstance × ℕ) : ℕ :=
    (encNat (zmodBinOps p.2).zero).length + (encNat (zmodBinOps p.2).one).length + B p.2
  have _ := (zmodBinOps_isPolyTime.zero hq).polyBounded_length
  have _ := (zmodBinOps_isPolyTime.one hq).polyBounded_length
  have _ := hB.comp hq.polyBounded_length
  have _ := hcols.polyBounded_length
  have hstep : ComputableInPolyTime
      (fun r : ((ℕ × List ℕ) × Option (AffineCoset ℕ)) × PrimeCosetBlock =>
        r.1.2.elim none fun C =>
          (zmodBinOps r.1.1.1).affineCosetIntersect C
            (liftBlockCoset (zmodBinOps r.1.1.1) r.1.1.2 r.2))
      (encProd (encProd (encProd encNat (encList encUnary))
        (encSilentOption (encAffineCoset encNat))) encPrimeCosetBlock)
      (encSilentOption (encAffineCoset encNat)) :=
    optionElimWithInput (by polytime) (const none)
      (FieldOps.IsPolyTime.affineCosetIntersect_isPolyTime zmodBinOps_isPolyTime
        (by polytime) (by polytime)
        (isPolyTime_liftBlockCoset.comp
          (by polytime : ComputableInPolyTime
            (fun y : (((ℕ × List ℕ) × Option (AffineCoset ℕ)) × PrimeCosetBlock) ×
                AffineCoset ℕ =>
              ((y.1.1.1.1, y.1.1.1.2), y.1.2))
            _ (encProd (encProd encNat (encList encUnary)) encPrimeCosetBlock))))
  have hfinal := foldlWith_inv
    (step := fun qk acc b => acc.elim none fun C =>
      (zmodBinOps qk.1).affineCosetIntersect C (liftBlockCoset (zmodBinOps qk.1) qk.2 b))
    (hq.prod hcoords) hblocks hinit hstep
    (fun p acc => ∀ C, acc = some C →
      C.WellFormed (coordsOf p.1.moduli p.2).length ∧
        C.EntriesSatisfy (fun v => (encNat v).length ≤ M p))
    (fun p C hC => ⟨wellFormed_affineCosetOfEquations _ _ _ hC,
      entriesSatisfy_affineCosetOfEquations _ (P := fun v => (encNat v).length ≤ M p)
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
        (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))
        (fun x y => (hadd_le p.2 x y).trans (Nat.le_add_left _ _))
        (fun x y => (hsub_le p.2 x y).trans (Nat.le_add_left _ _)) _ _ hC⟩)
    (fun p acc b _ hacc C hC => by
      cases acc with
      | none => cases hC
      | some C₀ =>
        obtain ⟨hwf₀, hent₀⟩ := hacc C₀ rfl
        exact ⟨hwf₀.1 ▸ wellFormed_affineCosetIntersect _ hC,
          entriesSatisfy_affineCosetIntersect _
            (fun x y => (hadd_le p.2 x y).trans (Nat.le_add_left _ _))
            (fun x y => (hsub_le p.2 x y).trans (Nat.le_add_left _ _)) hent₀ hC⟩)
    (size := fun p => 4 * (coordsOf p.1.moduli p.2).length + 4 +
      ((coordsOf p.1.moduli p.2).length + 2) *
        (2 * ((coordsOf p.1.moduli p.2).length * (2 * M p + 1)) + 1) + 1)
    (by growth_poly)
    (fun p acc hacc => length_encOption_le (encAffineCoset encNat) fun C hC => by
      obtain ⟨hwf, hent⟩ := hacc C hC
      exact length_encAffineCoset_le encNat hwf hent)
  unfold solvePrimeBlock
  dsimp only
  exact optionMapWithInput hfinal (by polytime)

end Cslib.Complexity.FinCSP

/-! ### Public theorems -/

public section

namespace Cslib.Complexity.FinCSP.MultiPrimeCoset

open Cslib.FieldOps Turing.MultiTapeTM

/-- Every coset returned by `MultiPrimeCoset.solveLinear inst` is well-formed relative to
`inst.moduli`. -/
theorem wellFormed_solveLinear (inst : MultiPrimeInstance) {C : MultiPrimeCoset}
    (h : MultiPrimeCoset.solveLinear inst = some C) : C.WellFormed inst.moduli := by
  dsimp only [MultiPrimeCoset.solveLinear] at h
  split_ifs at h with hconst hsome
  cases h
  have haux : ∀ (l : List ℕ),
      (l.map (solvePrimeBlock inst)).all Option.isSome = true →
      ((l.map (solvePrimeBlock inst)).flatMap fun o => o.elim [] fun b => [b]).map (·.prime) = l ∧
        ∀ b ∈ (l.map (solvePrimeBlock inst)).flatMap fun o => o.elim [] fun b => [b],
          b.coords = coordsOf inst.moduli b.prime ∧ b.coset.WellFormed b.coords.length := by
    intro l
    induction l with
    | nil => simp
    | cons q qs ih =>
      intro hall
      simp only [List.map_cons, List.all_cons, Bool.and_eq_true] at hall
      rcases hall with ⟨hq, hqs⟩
      obtain ⟨b₀, hb₀⟩ := Option.isSome_iff_exists.mp hq
      obtain ⟨hprime, hcoords, hwf⟩ := solvePrimeBlock_wellFormed inst q hb₀
      obtain ⟨ih_map, ih_wf⟩ := ih hqs
      refine ⟨?_, ?_⟩
      · simp [hb₀, hprime, ih_map]
      · intro b hb
        simp only [List.map_cons, List.flatMap_cons, hb₀, Option.elim_some, List.cons_append,
          List.nil_append, List.mem_cons] at hb
        rcases hb with rfl | hb
        · exact ⟨hprime ▸ hcoords, hwf⟩
        · exact ih_wf b hb
  obtain ⟨hmap, hwf⟩ := haux inst.moduli.dedup hsome
  exact ⟨rfl, hmap, hwf⟩

/-- For every well-formed `MultiPrimeCoset`, `C.witnessAssignment moduli` lies in `C.toSet moduli`
(in particular, `some C` always represents a nonempty solution set). -/
theorem witnessAssignment_mem {moduli : List ℕ}
    {C : MultiPrimeCoset} (hC : C.WellFormed moduli) :
    C.witnessAssignment moduli ∈ C.toSet moduli := by
  intro b hb
  rw [PrimeCosetBlock.Holds, restrictToCoords_witnessAssignment hC hb]
  exact ⟨0, by simp⟩

/-- Distinct blocks of a well-formed `MultiPrimeCoset` have distinct primes. -/
theorem WellFormed.block_prime_inj {moduli : List ℕ} {C : MultiPrimeCoset}
    (hC : C.WellFormed moduli) {b₁ b₂ : PrimeCosetBlock}
    (h₁ : b₁ ∈ C.blocks) (h₂ : b₂ ∈ C.blocks) (hp : b₁.prime = b₂.prime) : b₁ = b₂ :=
  List.inj_on_of_nodup_map (hC.2.1 ▸ List.nodup_dedup moduli) h₁ h₂ hp

/-- Looking up a member block `b` of a well-formed `MultiPrimeCoset` by its prime returns `b`. -/
theorem WellFormed.find?_block_eq_some {moduli : List ℕ} {C : MultiPrimeCoset}
    (hC : C.WellFormed moduli) {b : PrimeCosetBlock} (hb : b ∈ C.blocks) :
    C.blocks.find? (fun b' => decide (b'.prime = b.prime)) = some b :=
  List.find?_eq_some_of_nodup_map (hC.2.1 ▸ List.nodup_dedup moduli) hb

/-- Every `p ∈ moduli` has a unique matching block found by `C.blocks.find?`. -/
theorem WellFormed.find?_block_prime {moduli : List ℕ} {C : MultiPrimeCoset}
    (hC : C.WellFormed moduli) {p : ℕ} (hp : p ∈ moduli) :
    ∃ b ∈ C.blocks, C.blocks.find? (fun b => decide (b.prime = p)) = some b ∧
      b.prime = p ∧ b.coords = coordsOf moduli p ∧
      b.coset.WellFormed (coordsOf moduli p).length := by
  obtain ⟨b, hb, hbp⟩ := List.mem_map.mp (hC.2.1.symm ▸ List.mem_dedup.mpr hp)
  obtain ⟨hbc, hbw⟩ := hC.2.2 b hb
  subst hbp
  exact ⟨b, hb, hC.find?_block_eq_some hb, rfl, hbc, hbc ▸ hbw⟩

/-- Every coordinate entry `b.coords[j]` of a block `b` in a well-formed `MultiPrimeCoset` is
in-range in `moduli` with modulus equal to `b.prime`. -/
theorem WellFormed.block_coord_spec {moduli : List ℕ} {C : MultiPrimeCoset}
    (hC : C.WellFormed moduli) {b : PrimeCosetBlock} (hb : b ∈ C.blocks)
    (j : Fin b.coords.length) :
    ∃ hlt : b.coords[j.val] < moduli.length, moduli[b.coords[j.val]]'hlt = b.prime := by
  have hm : b.coords[j.val] ∈ coordsOf moduli b.prime := by
    rw [← (hC.2.2 b hb).1]
    exact List.getElem_mem j.isLt
  exact ((coordsOf_spec moduli b.prime).2 b.coords[j.val]).mp hm

/-- Two blocks of a well-formed `MultiPrimeCoset` sharing a coordinate index must coincide. -/
theorem WellFormed.block_eq_of_mem_coords {moduli : List ℕ} {C : MultiPrimeCoset}
    (hC : C.WellFormed moduli) {b b' : PrimeCosetBlock}
    (hb : b ∈ C.blocks) (hb' : b' ∈ C.blocks) {c : ℕ}
    (hc : c ∈ b.coords) (hc' : c ∈ b'.coords) : b = b' := by
  obtain ⟨_, hp⟩ := ((coordsOf_spec moduli b.prime).2 c).mp ((hC.2.2 b hb).1 ▸ hc)
  obtain ⟨_, hp'⟩ := ((coordsOf_spec moduli b'.prime).2 c).mp ((hC.2.2 b' hb').1 ▸ hc')
  exact hC.block_prime_inj hb hb' (hp.symm.trans hp')

/-- Every coordinate `k : Fin moduli.length` belongs to a block `b ∈ C.blocks`. -/
theorem WellFormed.exists_block_of_coord {moduli : List ℕ} {C : MultiPrimeCoset}
    (hC : C.WellFormed moduli) (k : Fin moduli.length) :
    ∃ b ∈ C.blocks, ∃ j : Fin b.coords.length, b.coords[j.val] = k.val := by
  obtain ⟨b, hb, hbp⟩ := List.mem_map.mp
    (hC.2.1.symm ▸ List.mem_dedup.mpr (List.getElem_mem k.isLt))
  have hkm : k.val ∈ b.coords :=
    (hC.2.2 b hb).1.symm ▸ ((coordsOf_spec moduli b.prime).2 k.val).mpr ⟨k.isLt, hbp.symm⟩
  obtain ⟨j, hj, hjk⟩ := List.mem_iff_getElem.mp hkm
  exact ⟨b, hb, ⟨j, hj⟩, hjk⟩

private theorem WellFormed.exists_mem_of_block_nat {moduli : List ℕ} {C : MultiPrimeCoset}
    (hC : C.WellFormed moduli) {b : PrimeCosetBlock} (hb : b ∈ C.blocks)
    (w : Fin b.coords.length → ℕ)
    (hw : (fun j => (w j : ZMod b.prime)) ∈
      b.coset.toSet (zmodBinOps b.prime) (Nat.cast : ℕ → ZMod b.prime) b.coords.length) :
    ∃ x ∈ C.toSet moduli, restrictToCoords moduli b.prime b.coords x =
      fun j => (w j : ZMod b.prime) := by
  have hbc : b.coords = coordsOf moduli b.prime := (hC.2.2 b hb).1
  have hcs := coordsOf_spec moduli b.prime
  have hnd : b.coords.Nodup := hbc ▸ hcs.1
  let x : MultiPrimeAssignment moduli := fun k =>
    if hk : k.val ∈ b.coords then
      (w ⟨b.coords.idxOf k.val, List.idxOf_lt_length_of_mem hk⟩ : ZMod moduli[k])
    else C.witnessAssignment moduli k
  have hrx : restrictToCoords moduli b.prime b.coords x = fun j => (w j : ZMod b.prime) :=
    funext fun j => by
      have hmem : b.coords[j.val] ∈ b.coords := List.getElem_mem j.isLt
      obtain ⟨hlt, hme⟩ := hC.block_coord_spec hb j
      simp only [restrictToCoords, x, dite_eq_left hlt, dite_eq_left hmem]
      rw [Cslib.ForMathlib.ZMod.natCast_val_of_eq hme]
      exact congrArg (fun i => (w i : ZMod b.prime)) (Fin.ext (hnd.idxOf_getElem j.val j.isLt))
  refine ⟨x, fun c hc => ?_, hrx⟩
  by_cases hcp : c.prime = b.prime
  · rw [hC.block_prime_inj hc hb hcp, PrimeCosetBlock.Holds, hrx]
    exact hw
  · have hrc : restrictToCoords moduli c.prime c.coords x =
        restrictToCoords moduli c.prime c.coords (C.witnessAssignment moduli) := funext fun j => by
      obtain ⟨hlt, hme⟩ := hC.block_coord_spec hc j
      have hno : c.coords[j.val] ∉ b.coords := fun hm =>
        hcp (hme.symm.trans ((hcs.2 _).mp (hbc ▸ hm)).2)
      simp only [restrictToCoords, x, dite_eq_left hlt, dite_eq_right hno]
    rw [PrimeCosetBlock.Holds, hrc]
    exact witnessAssignment_mem hC c hc

/-- Lift a single-block vector `v` matching block `b` of a well-formed `MultiPrimeCoset` `C` into
a full assignment in `C.toSet moduli`, copying `C.witnessAssignment moduli` on all other blocks.
Requires `b.prime ≠ 0` because `restrictToCoords` emits canonical natural-number casts (excluding
negative elements of `ZMod 0 = ℤ`). -/
theorem WellFormed.exists_mem_of_block {moduli : List ℕ} {C : MultiPrimeCoset}
    (hC : C.WellFormed moduli) {b : PrimeCosetBlock} (hb : b ∈ C.blocks)
    (hp : b.prime ≠ 0) (v : Fin b.coords.length → ZMod b.prime)
    (hv : v ∈ b.coset.toSet (zmodBinOps b.prime) (Nat.cast : ℕ → ZMod b.prime) b.coords.length) :
    ∃ x ∈ C.toSet moduli, restrictToCoords moduli b.prime b.coords x = v := by
  have : NeZero b.prime := ⟨hp⟩
  have heq : (fun j => ((v j).val : ZMod b.prime)) = v := funext fun j => ZMod.natCast_zmod_val _
  obtain ⟨x, hx, hrx⟩ := hC.exists_mem_of_block_nat hb (fun j => (v j).val) (heq.symm ▸ hv)
  exact ⟨x, hx, hrx.trans heq⟩

/-- Inclusion of `MultiPrimeCoset` solution sets restricts to inclusion of matching single-prime
`AffineCoset` blocks (for every modulus `p : ℕ`, including `p = 0`). -/
theorem WellFormed.block_toSet_subset {moduli : List ℕ} {C' C : MultiPrimeCoset}
    (hC' : C'.WellFormed moduli) (hsub : C'.toSet moduli ⊆ C.toSet moduli)
    {p : ℕ} {coords' : List ℕ} {cos' cos : AffineCoset ℕ}
    (hb' : ⟨p, coords', cos'⟩ ∈ C'.blocks)
    (hb : ⟨p, coordsOf moduli p, cos⟩ ∈ C.blocks) :
    cos'.toSet (zmodBinOps p) (Nat.cast : ℕ → ZMod p) (coordsOf moduli p).length ⊆
      cos.toSet (zmodBinOps p) (Nat.cast : ℕ → ZMod p) (coordsOf moduli p).length := by
  have hc' : coords' = coordsOf moduli p := (hC'.2.2 _ hb').1
  subst hc'
  let n := (coordsOf moduli p).length
  let ops := zmodBinOps p
  let dec := decodeVec ops (Nat.cast : ℕ → ZMod p) n
  have hlift (w : Fin n → ℕ)
      (hw : (fun j => (w j : ZMod p)) ∈ cos'.toSet ops (Nat.cast : ℕ → ZMod p) n) :
      (fun j => (w j : ZMod p)) ∈ cos.toSet ops (Nat.cast : ℕ → ZMod p) n := by
    obtain ⟨x, hxC', hrx⟩ := hC'.exists_mem_of_block_nat hb' w hw
    exact hrx ▸ hsub hxC' ⟨p, coordsOf moduli p, cos⟩ hb
  obtain ⟨a₀, ha₀⟩ := hlift (fun j => cos'.origin.getD j.val ops.zero)
    ⟨0, by simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]; rfl⟩
  have hbasis (i : Fin n) : ∃ a : Fin n → ZMod p,
      dec cos'.origin + dec (cos'.basis.getD i.val []) =
        dec cos.origin + ∑ j : Fin n, a j • dec (cos.basis.getD j.val []) := by
    have hi : (fun j : Fin n => ((cos'.origin.getD j.val ops.zero +
        (cos'.basis.getD i.val []).getD j.val ops.zero : ℕ) : ZMod p)) =
        dec cos'.origin + dec (cos'.basis.getD i.val []) :=
      funext fun j => Nat.cast_add _ _
    refine hi ▸ hlift _ (hi.symm ▸ ⟨Pi.single i 1, ?_⟩)
    rw [Fintype.sum_eq_single i (fun j hj => by simp only [Pi.single_eq_of_ne hj, zero_smul]),
      Pi.single_eq_same, one_smul]
  choose a ha using hbasis
  rintro _ ⟨c, rfl⟩
  refine ⟨fun j => a₀ j + ∑ i : Fin n, c i * (a i j - a₀ j), ?_⟩
  have ha₀' : dec cos'.origin =
      dec cos.origin + ∑ j : Fin n, a₀ j • dec (cos.basis.getD j.val []) := ha₀
  have hdiff (i : Fin n) : dec (cos'.basis.getD i.val []) =
      ∑ j : Fin n, (a i j - a₀ j) • dec (cos.basis.getD j.val []) := by
    have h := congrArg₂ (· - ·) (ha i) ha₀'
    simpa only [add_sub_cancel_left, add_sub_add_left_eq_sub, sub_smul,
      Finset.sum_sub_distrib] using h
  -- Rewrite the `cos'` affine combination into `dec cos.origin` plus the `cos` basis sum.
  change dec cos'.origin + ∑ i : Fin n, c i • dec (cos'.basis.getD i.val []) =
    dec cos.origin + ∑ j : Fin n, (a₀ j + ∑ i : Fin n, c i * (a i j - a₀ j)) •
      dec (cos.basis.getD j.val [])
  simp_rw [hdiff, add_smul, Finset.sum_smul, Finset.sum_add_distrib, ← add_assoc, ← ha₀',
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]

/-- Assemble a `MultiPrimeCoset.toSet` equality from per-prime block projections of a nonempty
affine-Maltsev subset `R` over prime `moduli`. -/
theorem toSet_eq_of_blocks {moduli : List ℕ} {C : MultiPrimeCoset}
    {R : Set (MultiPrimeAssignment moduli)}
    (hprime : ∀ p ∈ moduli, p.Prime)
    (hR_M : ∀ x ∈ R, ∀ y ∈ R, ∀ z ∈ R, x - y + z ∈ R) (hR_ne : R.Nonempty)
    (hmem : ∀ b ∈ C.blocks, b.coords = coordsOf moduli b.prime ∧
      b.coset.toSet (zmodBinOps b.prime) (Nat.cast : ℕ → ZMod b.prime) b.coords.length =
        restrictToCoords moduli b.prime b.coords '' R)
    (hhas : ∀ p ∈ moduli, ∃ b ∈ C.blocks, b.prime = p) :
    C.toSet moduli = R := by
  refine Set.Subset.antisymm (fun y hy => ?_) (fun y hy b hb => ?_)
  · rw [@Cslib.ForMathlib.ZMod.primeSplit_of_affineMaltsev (Fin moduli.length) (fun k => moduli[k])
      (fun k => ⟨hprime _ (List.getElem_mem k.isLt)⟩) (Set.finite_range _) R hR_M hR_ne y]
    rintro p ⟨k₀, rfl⟩
    have hp : moduli[k₀] ∈ moduli := List.getElem_mem k₀.isLt
    obtain ⟨b, hbm, hbp⟩ := hhas moduli[k₀] hp
    obtain ⟨hbc, hset'⟩ := hmem b hbm
    have hhy := hy b hbm
    rw [PrimeCosetBlock.Holds, hset'] at hhy
    obtain ⟨u, hu, huy⟩ := hhy
    refine ⟨u, hu, fun k hk => ?_⟩
    have hidx := List.idxOf_lt_length_of_mem
      (hbc ▸ ((coordsOf_spec moduli b.prime).2 k.val).mpr ⟨k.isLt, hk.trans hbp.symm⟩)
    have heq_k : b.coords[b.coords.idxOf k.val]'hidx = k.val := List.getElem_idxOf hidx
    have hjj := congrFun huy ⟨_, hidx⟩
    have hlt_k : b.coords[b.coords.idxOf k.val]'hidx < moduli.length := heq_k.symm ▸ k.isLt
    simp only [restrictToCoords, dite_eq_left hlt_k] at hjj
    have hve (f : MultiPrimeAssignment moduli) {i j : Fin moduli.length} (h : i.val = j.val) :
        (f i).val = (f j).val := by rw [Fin.ext h]
    rw [hve u (i := ⟨_, hlt_k⟩) (j := k) heq_k, hve y (i := ⟨_, hlt_k⟩) (j := k) heq_k] at hjj
    have : NeZero moduli[k.val] := ⟨hk ▸ (hprime _ hp).ne_zero⟩
    exact Cslib.ForMathlib.ZMod.val_inj_of_eq (hk.trans hbp.symm) hjj
  · rw [PrimeCosetBlock.Holds, (hmem b hb).2]
    exact ⟨y, hy, rfl⟩

/-- Exact solution-set specification for `MultiPrimeCoset.solveLinear` on every well-formed
`MultiPrimeInstance`. -/
theorem solveLinear_spec (inst : MultiPrimeInstance) (hwf : inst.WellFormed) :
    MultiPrimeCoset.optToSet inst.moduli (MultiPrimeCoset.solveLinear inst) =
      inst.solutionSet := by
  dsimp only [MultiPrimeCoset.solveLinear]
  split_ifs with hconst hsome
  · rw [MultiPrimeCoset.optToSet, eq_comm, Set.eq_empty_iff_forall_notMem]
    intro x hx
    simp only [Bool.not_eq_true', List.all_eq_false, Bool.or_eq_true,
      decide_eq_true_eq, not_or] at hconst
    obtain ⟨e, he, hnot, hne⟩ := hconst
    exact hne ((constEquation_holds_iff (hwf.2.1 e he) hnot x).1 (hx.1 e he))
  · ext x
    simp only [MultiPrimeCoset.optToSet, MultiPrimeCoset.toSet, MultiPrimeInstance.solutionSet,
      Set.mem_ofPred_eq]
    have hmem_blocks : ∀ b : PrimeCosetBlock,
        b ∈ ((inst.moduli.dedup.map (solvePrimeBlock inst)).flatMap fun o =>
          o.elim [] fun b => [b]) ↔
        ∃ q ∈ inst.moduli, solvePrimeBlock inst q = some b := by
      intro b
      simp only [List.mem_flatMap, List.mem_map, List.mem_dedup]
      constructor
      · rintro ⟨o, ⟨q, hq, rfl⟩, hb⟩
        cases hsp : solvePrimeBlock inst q with
        | none => simp [hsp] at hb
        | some b' =>
          simp only [hsp, Option.elim_some, List.mem_singleton] at hb
          exact ⟨q, hq, hb ▸ hsp⟩
      · rintro ⟨q, hq, hsp⟩
        exact ⟨some b, ⟨q, hq, hsp⟩, by simp⟩
    have hblock_holds : ∀ {q : ℕ}, q ∈ inst.moduli →
        (∀ b ∈ (inst.moduli.dedup.map (solvePrimeBlock inst)).flatMap
          (fun o => o.elim [] fun b => [b]), b.Holds inst.moduli x) →
        (∀ e ∈ inst.equations, e.prime = q → e.Holds (MultiPrimeAssignment.extend x)) ∧
        (∀ b ∈ inst.cosets, b.prime = q → b.Holds inst.moduli x) := by
      intro q hmem hblocks
      have his : (solvePrimeBlock inst q).isSome = true := by
        simp only [List.all_eq_true, List.mem_map, List.mem_dedup] at hsome
        exact hsome _ ⟨q, hmem, rfl⟩
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp his
      exact (solvePrimeBlock_spec inst hwf q hmem x).1
        ⟨b, hb, hblocks b ((hmem_blocks b).2 ⟨q, hmem, hb⟩)⟩
    constructor
    · intro hblocks
      constructor
      · intro e he
        by_cases hmem : e.prime ∈ inst.moduli
        · exact (hblock_holds hmem hblocks).1 e he rfl
        · simp only [Bool.not_eq_true, Bool.not_eq_false', List.all_eq_true, Bool.or_eq_true,
            decide_eq_true_eq] at hconst
          exact (constEquation_holds_iff (hwf.2.1 e he) hmem x).2
            ((hconst e he).resolve_left hmem)
      · intro b₀ hb₀
        by_cases hmem : b₀.prime ∈ inst.moduli
        · exact (hblock_holds hmem hblocks).2 b₀ hb₀ rfl
        · have hnil : b₀.coords = [] := by
            rw [List.eq_nil_iff_forall_not_mem]
            intro k hk
            obtain ⟨hlt, hmod⟩ := (hwf.2.2 b₀ hb₀).2.2.1 k hk
            exact hmem (hmod ▸ List.getElem_mem hlt)
          exact ⟨0, funext fun j => (Fin.cast (congrArg List.length hnil) j).elim0⟩
    · rintro ⟨heqs, hcos⟩ b hb
      obtain ⟨q, hq, hsp⟩ := (hmem_blocks b).1 hb
      obtain ⟨b', hb', hholds⟩ := (solvePrimeBlock_spec inst hwf q hq x).2
        ⟨fun e he _ => heqs e he, fun b₀ hb₀ _ => hcos b₀ hb₀⟩
      rw [hsp] at hb'
      cases hb'
      exact hholds
  · rw [MultiPrimeCoset.optToSet, eq_comm, Set.eq_empty_iff_forall_notMem]
    intro x hx
    simp only [List.all_eq_false, List.mem_map, List.mem_dedup, Bool.not_eq_true] at hsome
    obtain ⟨o, ⟨q, hq, hsp⟩, ho⟩ := hsome
    obtain ⟨b, hb, _⟩ := (solvePrimeBlock_spec inst hwf q hq x).2
      ⟨fun e he _ => hx.1 e he, fun b₀ hb₀ _ => hx.2 b₀ hb₀⟩
    rw [← hsp, hb] at ho
    cases ho

/-- Uniform multi-tape polynomial-time certificate for `MultiPrimeCoset.solveLinear` with
binary-encoded prime moduli (`encNat`). -/
theorem computableInPolyTime_solveLinear :
    ComputableInPolyTime MultiPrimeCoset.solveLinear
      encMultiPrimeInstance (encSilentOption encMultiPrimeCoset) := by
  open ComputableInPolyTime in
  have hconstOk : ComputableInPolyTime
      (fun inst : MultiPrimeInstance => inst.equations.all fun e =>
        decide (e.prime ∈ inst.moduli) ||
          decide ((FieldOps.zmodBinOps e.prime).norm e.rhs =
            (FieldOps.zmodBinOps e.prime).norm (FieldOps.zmodBinOps e.prime).zero))
      encMultiPrimeInstance encBool := by
    refine allWithInput (by polytime) (bool_or' (decide_mem (by polytime) (by polytime)) ?_)
    exact decide_eq' (FieldOps.zmodBinOps_isPolyTime.norm (by polytime) (by polytime))
      (FieldOps.zmodBinOps_isPolyTime.norm (by polytime)
        (FieldOps.zmodBinOps_isPolyTime.zero (by polytime)))
  have hsolved : ComputableInPolyTime
      (fun inst : MultiPrimeInstance => inst.moduli.dedup.map (solvePrimeBlock inst))
      encMultiPrimeInstance (encList (encSilentOption encPrimeCosetBlock)) :=
    mapWithInput (dedup (by polytime)) isPolyTime_solvePrimeBlock
  have hblocks : ComputableInPolyTime
      (fun inst : MultiPrimeInstance =>
        (inst.moduli.dedup.map (solvePrimeBlock inst)).flatMap fun o => o.elim [] fun b => [b])
      encMultiPrimeInstance (encList encPrimeCosetBlock) :=
    flatMapWithInput hsolved
      (optionElimWithInput (snd _ _) (const []) (cons' (snd _ _) (const [])))
  have hsome : ComputableInPolyTime
      (fun inst : MultiPrimeInstance =>
        some ⟨inst.moduli,
          (inst.moduli.dedup.map (solvePrimeBlock inst)).flatMap fun o => o.elim [] fun b => [b]⟩)
      encMultiPrimeInstance (encSilentOption encMultiPrimeCoset) :=
    (optionSome encMultiPrimeCoset).comp (encMultiPrimeCoset_mk_polyTime (by polytime) hblocks)
  unfold MultiPrimeCoset.solveLinear
  dsimp only
  exact (bool_not.comp hconstOk).ite (const none)
    ((allWithInput hsolved (optionIsSome (snd _ _))).ite hsome (const none))

attribute [fun_prop] computableInPolyTime_solveLinear

/-- Uniform multi-tape polynomial-time certificate for `MultiPrimeCoset.witness`. -/
theorem computableInPolyTime_witness :
    ComputableInPolyTime MultiPrimeCoset.witness encMultiPrimeCoset (encList encNat) := by
  have _ : ComputableInPolyTime
      (fun p : (MultiPrimeCoset × ℕ) × PrimeCosetBlock =>
        p.2.coset.origin.getD (p.2.coords.idxOf p.1.2) 0)
      (encProd (encProd encMultiPrimeCoset encUnary) encPrimeCosetBlock) encNat :=
    ComputableInPolyTime.listGetDWithInput
      (Cslib.FieldOps.encAffineCoset_origin_polyTime encNat (by polytime)) (by polytime) 0
  unfold MultiPrimeCoset.witness
  option_match_to_elim
  polytime

attribute [fun_prop] computableInPolyTime_witness

end Cslib.Complexity.FinCSP.MultiPrimeCoset

namespace Cslib.Complexity.FinCSP

open Cslib.FieldOps

/-- Kernel-basis `PrimeEquation ℕ`s over `zmodBinOps p` cut out any nonempty affine-Maltsev-closed
row set `rows` in `Fin n → ZMod p`: an assignment `x : ∀ k, ZMod (m k)` satisfies every equation
built from `(zmodBinOps p).kernelBasisWord n` on `rows` shifted by `rows.getD 0 []` (mapped onto
variables `varOf 0, …, varOf (n - 1)`) iff the extracted vector
`fun j => ((x (varOf j.val)).val : ZMod p)` matches some row of `rows`. -/
theorem kernelBasisWord_primeEquations_holds_iff {p n : ℕ} (hp : p.Prime)
    {rows : List (List ℕ)} (hne : rows ≠ []) (varOf : ℕ → ℕ)
    {m : ℕ → ℕ} (x : ∀ k : ℕ, ZMod (m k))
    (hM :
      let R : Set (Fin n → ZMod p) :=
        {v | ∃ r ∈ rows, v = fun j : Fin n => (r.getD j.val (zmodBinOps p).zero : ZMod p)}
      ∀ u ∈ R, ∀ v ∈ R, ∀ w ∈ R, u - v + w ∈ R) :
    (let ops := zmodBinOps p
     let u₀ := rows.getD 0 []
     let shifted := rows.map fun u =>
       (List.range n).map fun j => ops.sub (u.getD j ops.zero) (u₀.getD j ops.zero)
     ∀ row ∈ ops.kernelBasisWord n shifted,
       (⟨p, (List.range n).map fun j => ⟨varOf j, row.getD j ops.zero⟩,
         ops.dot row u₀⟩ : PrimeEquation ℕ).Holds x) ↔
      ∃ r ∈ rows, (fun j : Fin n => ((x (varOf j.val)).val : ZMod p)) =
        fun j : Fin n => (r.getD j.val (zmodBinOps p).zero : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  let ops := zmodBinOps p
  have hLaw : ops.Lawful (Nat.cast : ℕ → ZMod p) p := zmodBinOps_lawful
  let rowVec (r : List ℕ) (j : Fin n) : ZMod p := (r.getD j.val ops.zero : ZMod p)
  let u₀ := rows.getD 0 []
  let shifted := rows.map fun u =>
    (List.range n).map fun j => ops.sub (u.getD j ops.zero) (u₀.getD j ops.zero)
  let basis := ops.kernelBasisWord n shifted
  have ⟨hblen, hbrow⟩ := length_kernelBasisWord ops n shifted
  let A : Matrix (Fin shifted.length) (Fin n) (ZMod p) :=
    Matrix.of fun r j => (shifted[r].getD j.val ops.zero : ZMod p)
  have hA_row (r : Fin shifted.length) :
      A r = rowVec (rows[r.val]'(by simpa only [shifted, List.length_map] using r.isLt)) -
        rowVec u₀ := funext fun j => by
    simp only [A, Matrix.of_apply, Pi.sub_apply, rowVec]
    rw [List.getD_eq_getElem shifted[r] ops.zero (by simp [shifted, j.isLt])]
    simp only [Fin.getElem_fin, shifted, List.getElem_map, List.getElem_range, hLaw.toRing_sub]
  let z : Fin n → ZMod p := fun j => ((x (varOf j.val)).val : ZMod p)
  have hrow_eq (i : Fin n) :
      (⟨p, (List.range n).map fun j => ⟨varOf j, (basis.getD i.val []).getD j ops.zero⟩,
        ops.dot (basis.getD i.val []) u₀⟩ : PrimeEquation ℕ).Holds x ↔
      LinearAlgebra.kernelBasis A i ⬝ᵥ (z - rowVec u₀) = 0 := by
    have hKb : rowVec (basis.getD i.val []) = LinearAlgebra.kernelBasis A i :=
      funext fun j => hLaw.toField_getD_kernelBasisWord n shifted i j
    have hlen_i : (basis.getD i.val []).length = n := by
      rw [List.getD_eq_getElem basis [] (hblen.symm ▸ i.isLt)]
      exact hbrow _ (List.getElem_mem _)
    have hdot_u₀ : (ops.dot (basis.getD i.val []) u₀ : ZMod p) =
        LinearAlgebra.kernelBasis A i ⬝ᵥ rowVec u₀ :=
      (hLaw.toRingLawful.toRing_dot _ u₀ ((Nat.min_le_left _ _).trans hlen_i.le)).trans
        (congrArg₂ dotProduct hKb rfl)
    have hdot_z : ((List.range n).map fun j =>
        ((basis.getD i.val []).getD j ops.zero : ZMod p) * ((x (varOf j)).val : ZMod p)).sum =
        LinearAlgebra.kernelBasis A i ⬝ᵥ z := by
      rw [← hKb, dotProduct, Fin.sum_univ_eq_sum_range (fun j =>
          ((basis.getD i.val []).getD j ops.zero : ZMod p) * ((x (varOf j)).val : ZMod p)),
        ← List.toFinset_range, List.sum_toFinset _ List.nodup_range]
    simp only [PrimeEquation.Holds, List.map_map, Function.comp_def, hdot_z, hdot_u₀,
      dotProduct_sub, sub_eq_zero]
  have hall : (∀ row ∈ basis,
      (⟨p, (List.range n).map fun j => ⟨varOf j, row.getD j ops.zero⟩,
        ops.dot row u₀⟩ : PrimeEquation ℕ).Holds x) ↔
      ∀ i : Fin n, LinearAlgebra.kernelBasis A i ⬝ᵥ (z - rowVec u₀) = 0 :=
    ⟨fun h i => (hrow_eq i).1 (by
        rw [List.getD_eq_getElem basis [] (hblen.symm ▸ i.isLt)]
        exact h _ (List.getElem_mem _)),
      fun h row hrow => by
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hrow
        have hi' := (hrow_eq ⟨i, hblen ▸ hi⟩).2 (h ⟨i, hblen ▸ hi⟩)
        rwa [List.getD_eq_getElem basis [] hi] at hi'⟩
  rw [hall, ← LinearAlgebra.exists_eq_sum_iff_forall_kernelBasis_dotProduct A (z - rowVec u₀)]
  refine ⟨fun ⟨coeff, hcoeff⟩ => ?_, fun ⟨row, hrow, hzr⟩ => ?_⟩
  · have h0 := List.length_pos_of_ne_nil hne
    let H := Cslib.ForMathlib.AddSubgroup.shiftAddSubgroup (fun t u v ht hu hv => hM t ht u hu v hv)
      (show rowVec u₀ ∈ {v | ∃ r ∈ rows, v = rowVec r} from
        ⟨rows[0]'h0, List.getElem_mem h0, congrArg rowVec (List.getD_eq_getElem rows [] h0)⟩)
    have hmemH : z - rowVec u₀ ∈ H := hcoeff ▸ H.sum_mem fun r _ => by
      have hAr : A r ∈ H := Cslib.ForMathlib.AddSubgroup.mem_shiftAddSubgroup.2 <| by
        rw [hA_row r, add_sub_cancel]
        exact ⟨_, List.getElem_mem _, rfl⟩
      simpa only [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val] using
        H.nsmul_mem hAr (coeff r).val
    simpa only [add_sub_cancel, Set.mem_ofPred_eq] using
      Cslib.ForMathlib.AddSubgroup.mem_shiftAddSubgroup.1 hmemH
  · obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.1 hrow
    have hr' : r < shifted.length := by simpa only [shifted, List.length_map] using hr
    refine ⟨Pi.single ⟨r, hr'⟩ 1, ?_⟩
    rw [Fintype.sum_eq_single ⟨r, hr'⟩ (fun j hj => by simp [Pi.single_eq_of_ne hj]),
      Pi.single_eq_same, one_smul, hA_row ⟨r, hr'⟩]
    exact congrArg (· - rowVec u₀) hzr

end Cslib.Complexity.FinCSP

end
