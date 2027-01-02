/-
Copyright (c) 2027 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Foundations.Data.BitString.List
public import CslibFrontier.Probability.PairwiseIndependentHash
import CslibFrontier.Computability.Complexity.AffineDisperser.Li.ShoupPolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BinaryIrreducible.AllDegrees
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Foundations.Data.BitString.Prefix
import CslibFrontier.Foundations.FieldTheory.Finite.BinaryPolynomial
import CslibFrontier.Probability.KWiseIndependent
import CslibFrontier.Probability.PairwiseIndependentHash.Shift

/-!
# Exact-seed pairwise independent binary hashing

Use a uniform multiplier of width `max n m` and an independent `m`-bit offset. The evaluator
constructs the binary field at that exact width and reduces the affine expression in it.
The same evaluator has a deterministic multitape polynomial-time certificate and is pairwise
independent. See [Vadhan2012], Theorem 3.26.
-/

public section

namespace Cslib.Probability

open AffineDisperser.Li BitString Polynomial
open BinaryField (modulusEquivBits)
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-- A request for one evaluation with a seed of exactly `max inputWidth outputWidth + outputWidth`
bits, with the multiplier first and the offset last. -/
structure PairwiseRequest where
  /-- The bit width of the inputs in the hash family. -/
  inputWidth : ℕ
  /-- The number of low field coordinates retained in each label. -/
  outputWidth : ℕ
  /-- The full-width multiplier followed by the short offset, both constant-first. -/
  seed : BitString (max inputWidth outputWidth + outputWidth)
  /-- The input word, read as binary polynomial coefficients in increasing degree. -/
  point : BitString inputWidth

/-- Encode the widths in unary, followed by the seed and input as bit lists. -/
enc_structure encPairwiseRequest : PairwiseRequest where
  inputWidth : encUnary, outputWidth : encUnary,
  seed : List.ofFn using List.ofFn_injective, point : List.ofFn using List.ofFn_injective

/-- The encoded request length is linear in the sum of its widths. -/
theorem length_encPairwiseRequest_le (q : PairwiseRequest) :
    (encPairwiseRequest q).length ≤ 6 * (q.inputWidth + q.outputWidth) + 3 := by
  have hw : max q.inputWidth q.outputWidth ≤ q.inputWidth + q.outputWidth :=
    max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  simp only [encPairwiseRequest_apply, encPairwiseRequestFields, length_encProd, encUnary_apply,
    encBits_apply, List.length_replicate, List.length_ofFn]
  omega

private def affineWord (f : List Bool) (w m : ℕ) (seed x : List Bool) : List Bool :=
  let r := polyMod (polyAdd (polyMul (seed.take w) x) (seed.drop w)) f
  (r ++ List.replicate m false).take m

/-- Compute the affine label, including the deterministic choice of a modulus.
The output is a constant-first list of exactly `q.outputWidth` bits. -/
def evalPairwiseRequest (q : PairwiseRequest) : List Bool :=
  let w := max q.inputWidth q.outputWidth
  affineWord (allDegreeModulus w) w q.outputWidth (List.ofFn q.seed) (List.ofFn q.point)

/-- Evaluate the request in deterministic multitape polynomial time, including modulus setup. -/
theorem computableInPolyTime_evalPairwiseRequest :
    ComputableInPolyTime evalPairwiseRequest encPairwiseRequest encBits := by
  let hId : ComputableInPolyTime (fun q => q) encPairwiseRequest encPairwiseRequest := id'
  have hn := encPairwiseRequest_inputWidth_polyTime hId
  have hm := encPairwiseRequest_outputWidth_polyTime hId
  have hs := encPairwiseRequest_seed_polyTime hId
  have hx := encPairwiseRequest_point_polyTime hId
  have hw := unary_max' hn hm
  have hmul := computableInPolyTime_polyMul.comp ((bitsTakeWithInput hs hw).prod hx)
  have hadd := computableInPolyTime_polyAdd.comp (hmul.prod (bitsDropWithInput hs hw))
  have hf := computableInPolyTime_allDegreeModulus.comp hw
  have hrem := computableInPolyTime_polyMod.comp (hadd.prod hf)
  exact bitsTakeWithInput (bitsAppend hrem ((bitsReplicate false).comp hm)) hm

/-- The fixed-width label preserves the full output word of the evaluator. -/
theorem evalPairwiseRequest_ofFn (q : PairwiseRequest) :
    List.ofFn (ofList q.outputWidth (evalPairwiseRequest q)) = evalPairwiseRequest q :=
  ofFn_ofList (by simp [evalPairwiseRequest, affineWord])

private noncomputable def clippedSlope {F : Type*} [Field F] {w n m : ℕ}
    (e : F ≃+ BitString w) (hm : m ≤ w) : BitString w →+ (BitString n → BitString m) where
  toFun a x := restrictBitsAddHom hm (e (e.symm a * e.symm (zeroExtend (d' := w) x)))
  map_zero' := by
    funext x
    simp only [map_zero, zero_mul, Pi.zero_apply]
  map_add' a b := by
    funext x
    simp only [map_add, add_mul, Pi.add_apply]

private theorem clippedSlope_pairwise {F : Type*} [Field F] {w n m : ℕ}
    (e : F ≃+ BitString w) (hn : n ≤ w) (hm : m ≤ w) :
    IsPairwiseIndependentHash (fun (seed : BitString (w + m)) (x : BitString n) =>
      let parts := (Fin.appendEquiv w m).symm seed
      clippedSlope e hm parts.1 x + parts.2) := by
  have h : IsPairwiseIndependentHash
      (fun (s : BitString w × BitString m) (x : BitString n) => clippedSlope e hm s.1 x + s.2) := by
    refine isPairwiseIndependentHash_add_of_surjective (clippedSlope e hm) ?_
    intro x y hxy target
    let toField (a : BitString n) := e.symm (zeroExtend (d' := w) a)
    have hinj : Function.Injective toField := e.symm.injective.comp (zeroExtend_injective hn)
    let δ := toField x - toField y
    have hδ : δ ≠ 0 := sub_ne_zero.mpr (hinj.ne hxy)
    obtain ⟨v, hv⟩ := restrictBitsAddHom_surjective hm target
    refine ⟨e (e.symm v / δ), ?_⟩
    change restrictBitsAddHom hm (e (e.symm (e (e.symm v / δ)) * toField x)) -
      restrictBitsAddHom hm (e (e.symm (e (e.symm v / δ)) * toField y)) = target
    rw [← map_sub, ← map_sub, ← mul_sub, AddEquiv.symm_apply_apply]
    change restrictBitsAddHom hm (e ((e.symm v / δ) * δ)) = target
    rw [div_mul_cancel₀ _ hδ, AddEquiv.apply_symm_apply, hv]
  exact h.comp_seedEquiv (Fin.appendEquiv w m).symm

private theorem affineWord_coordinates {l : List Bool} {n m : ℕ}
    (hn : n ≤ l.length) (hm : m ≤ l.length)
    (a : BitString l.length) (b : BitString m) (x : BitString n) :
    ofList m (affineWord (l ++ [true]) l.length m (List.ofFn a ++ List.ofFn b) (List.ofFn x)) =
      (fun j => modulusEquivBits l ((modulusEquivBits l).symm a *
        (modulusEquivBits l).symm (zeroExtend x)) (Fin.castLE hm j)) + b := by
  let g := l ++ [true]
  let y := polyAdd (polyMul (List.ofFn a) (List.ofFn x)) (List.ofFn b)
  let r := polyMod y g
  have hmon := monic_polyOfBits_append_true l
  have hdeg := natDegree_polyOfBits_append_true l
  have hdiv := polyOfBits_polyDivMod_spec (a := y) hmon.ne_zero
  have hr : r.length ≤ l.length := by
    simpa only [r, g, polyTrim_append_true, List.length_append, List.length_singleton,
      Nat.lt_succ_iff] using hdiv.2.1
  have hpoly : AdjoinRoot.mk (polyOfBits g) (polyOfBits r) =
      AdjoinRoot.mk (polyOfBits g) (polyOfBits y) := by
    simpa only [r, g, map_add, map_mul, AdjoinRoot.mk_self, mul_zero, zero_add] using
      congrArg (AdjoinRoot.mk (polyOfBits g)) hdiv.1
  simp only [affineWord, List.take_left' List.length_ofFn, List.drop_left' List.length_ofFn,
    ← ofFn_ofList_eq_take, ofList_ofFn]
  funext j
  calc
    r.getD j.val false =
        modulusEquivBits l (AdjoinRoot.mk (polyOfBits g) (polyOfBits r)) (Fin.castLE hm j) :=
      (BinaryField.quotientEquivBits_mk_polyOfBits hmon hdeg hr (Fin.castLE hm j)).symm
    _ = _ := by
      rw [hpoly]
      dsimp only [y, g, modulusEquivBits]
      rw [polyOfBits_polyAdd, polyOfBits_polyMul, map_add, map_mul,
        BinaryField.mk_polyOfBits_ofFn hmon hdeg le_rfl a,
        BinaryField.mk_polyOfBits_ofFn hmon hdeg hn x,
        BinaryField.mk_polyOfBits_ofFn hmon hdeg hm b,
        zeroExtend_self, map_add, AddEquiv.apply_symm_apply]
      change _ + (if hj : j.val < m then b ⟨j.val, hj⟩ else false) = _ + b j
      rw [dite_eq_left j.isLt]

private theorem affineWord_pairwise {l : List Bool} {n m : ℕ}
    (hn : n ≤ l.length) (hm : m ≤ l.length)
    (hirr : Irreducible (polyOfBits (l ++ [true]))) :
    IsPairwiseIndependentHash (fun (seed : BitString (l.length + m)) (x : BitString n) =>
      ofList m (affineWord (l ++ [true]) l.length m (List.ofFn seed) (List.ofFn x))) := by
  let _ : Fact (Irreducible (polyOfBits (l ++ [true]))) := ⟨hirr⟩
  have heq :
      (fun (seed : BitString (l.length + m)) (x : BitString n) =>
        ofList m (affineWord (l ++ [true]) l.length m (List.ofFn seed) (List.ofFn x))) =
      (fun seed x =>
        let parts := (Fin.appendEquiv l.length m).symm seed
        clippedSlope (modulusEquivBits l) hm parts.1 x + parts.2) := by
    funext seed x
    let e := Fin.appendEquiv (α := Bool) l.length m
    let s := e.symm seed
    have hword : List.ofFn seed = List.ofFn s.1 ++ List.ofFn s.2 :=
      (congrArg List.ofFn (e.apply_symm_apply seed).symm).trans (List.ofFn_fin_append s.1 s.2)
    change ofList m (affineWord (l ++ [true]) l.length m (List.ofFn seed) (List.ofFn x)) =
      clippedSlope (modulusEquivBits l) hm s.1 x + s.2
    rw [hword]
    exact affineWord_coordinates hn hm s.1 s.2 x
  rw [heq]
  exact clippedSlope_pairwise (modulusEquivBits l) hn hm

/-- Uniform seeds give uniform outputs and independent labels at each pair of distinct inputs. -/
theorem evalPairwiseRequest_isPairwise (n m : ℕ) :
    IsPairwiseIndependentHash
      (fun (seed : BitString (max n m + m)) (x : BitString n) =>
        ofList m (evalPairwiseRequest ⟨n, m, seed, x⟩)) := by
  by_cases hm : m = 0
  · subst m
    refine IsKWiseIndependentHash.isPairwiseIndependentHash (k := 2) ?_ le_rfl
    exact IsKWiseIndependentHash.of_card_eq_one (by rw [BitString.card, pow_zero])
  let w := max n m
  have hnw : n ≤ w := le_max_left _ _
  have hmw : m ≤ w := le_max_right _ _
  have hw : w ≠ 0 := ((Nat.pos_of_ne_zero hm).trans_le hmw).ne'
  have hi := (allDegreeModulus_spec w).1 hw
  obtain ⟨l, hlw, he⟩ := exists_allDegreeModulus_eq_append_true w
  change IsPairwiseIndependentHash (fun (seed : BitString (w + m)) (x : BitString n) =>
    ofList m (affineWord (allDegreeModulus w) w m (List.ofFn seed) (List.ofFn x)))
  rw [he, ← hlw]
  exact affineWord_pairwise (hlw.symm ▸ hnw) (hlw.symm ▸ hmw) (he ▸ hi)

end Cslib.Probability
