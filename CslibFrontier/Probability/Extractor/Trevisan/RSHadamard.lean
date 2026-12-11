/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.Binary
public import CslibFrontier.Foundations.Data.Code.ListDecoding
public import CslibFrontier.Foundations.FieldTheory.Finite.Trinomial
import CslibFrontier.Foundations.Data.Code.BinaryJohnson
import CslibFrontier.Foundations.Data.Code.Concatenation
import CslibFrontier.Foundations.Data.Code.Hadamard
import CslibFrontier.Foundations.Data.Code.ReedSolomon
import CslibFrontier.Probability.HashFamily.Polynomial
import CslibFrontier.Tactic.NatDegree
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Executable `TrinomialField` Reed–Solomon ∘ Hadamard list-decodable code

This module constructs the concatenated Reed–Solomon ∘ Hadamard binary code over
`Cslib.TrinomialField t` (`q = 2 * 3 ^ t`) together with an executable word-level Horner evaluator
(`trinomialHorner`, `rsHadamardBit`) and proves `(1 / 2 - δ, ⌊1 / (2 * δ ^ 2)⌋₊ + 1)`
list-decodability via the binary Johnson bound ([Trevisan2001], [Vadhan2012]).

An `m_X`-bit message `x` is unpacked into `rsCoeffCount t m_X = m_X / (2 * 3 ^ t) + 1`
coefficients over `TrinomialField t`, evaluated as a degree-`< rsCoeffCount t m_X` polynomial at
`α` via Horner's rule, and paired with the binary Hadamard inner product at `β`. Combining
`Code.card_filter_eval_eq_eval_le`, `BitString.two_mul_hammingDist_hadamardCode`,
`Code.mul_hammingDist_le_hammingDist_concat`, and the binary Johnson bound
`Code.card_filter_hammingDist_le_mul_two_mul_sq_lt_one` establishes `exists_rsHadamard_listCode`.

## Main definitions

* `Cslib.Probability.trinomialHorner`: ascending-degree Horner evaluation over `TrinomialField t`.
* `Cslib.Probability.bitListToCodes`, `Cslib.Probability.rsCoeffCount`: `q`-bit little-endian
  coefficient unpacking and coefficient count.
* `Cslib.Probability.codeDotBit`: executable `q`-bit binary inner product.
* `Cslib.Probability.rsHadamardEncode`, `Cslib.Probability.rsHadamardBit`: mathematical and
  executable `List Bool` Reed–Solomon ∘ Hadamard codeword evaluators.

## Main results

* `Cslib.Probability.trinomialHorner_lt`, `Cslib.Probability.mk_polyOfCode_trinomialHorner`:
  range bound and algebraic correctness of `trinomialHorner` in `TrinomialField t`.
* `Cslib.Probability.rsHadamardBit_eq_rsHadamardEncode`: bit-for-bit equality between
  `rsHadamardBit` and `rsHadamardEncode`.
* `Cslib.Probability.exists_rsHadamard_listCode`: `(1 / 2 - δ, ⌊1 / (2 * δ ^ 2)⌋₊ + 1)`
  list-decodability of `rsHadamardEncode`.

## Implementation notes

* Message chunking (`rsChunk`) and input-coordinate halving (`rsLoHalf`, `rsHiHalf`) are factored
  as private helpers shared between the mathematical encoder `rsHadamardEncode` and the executable
  equivalence proof `rsHadamardBit_eq_rsHadamardEncode`.
* The outer Reed–Solomon polynomial is factored as `rsPoly` with dedicated coefficient,
  injectivity, and evaluation lemmas so the Hamming-distance lower bound reads directly off
  `Code.card_filter_eval_eq_eval_le`.

## References

* [L. Trevisan, *Extractors and Pseudorandom Generators*][Trevisan2001]
* [S. P. Vadhan, *Pseudorandomness*][Vadhan2012]
-/

public section

namespace Cslib.Probability

open Finset Fintype
open scoped BigOperators

/-! ### Horner evaluation over `TrinomialField` -/

/-- Horner evaluation over `TrinomialField t` of ascending-degree coefficient codes
`coeffs = [c₀, c₁, …, c_{k-1}]` at field code `a`. -/
@[expose] def trinomialHorner (t : ℕ) (coeffs : List ℕ) (a : ℕ) : ℕ :=
  coeffs.foldr (fun c acc => c ^^^ reduceTrinomialCode t (clmul acc a)) 0

/-- `trinomialHorner` stays strictly below `2 ^ (2 * 3 ^ t)` on reduced inputs. -/
theorem trinomialHorner_lt (t : ℕ) (coeffs : List ℕ) (a : ℕ)
    (hcoeffs : ∀ c ∈ coeffs, c < 2 ^ (2 * 3 ^ t)) (ha : a < 2 ^ (2 * 3 ^ t)) :
    trinomialHorner t coeffs a < 2 ^ (2 * 3 ^ t) := by
  induction coeffs with
  | nil => simp [trinomialHorner]
  | cons c cs ih =>
    have hc : c < 2 ^ (2 * 3 ^ t) := hcoeffs c List.mem_cons_self
    have hacc : trinomialHorner t cs a < 2 ^ (2 * 3 ^ t) :=
      ih fun x hx => hcoeffs x (List.mem_cons_of_mem c hx)
    simp only [trinomialHorner, List.foldr_cons]
    refine Nat.xor_lt_two_pow hc (reduceTrinomialCode_lt t ?_)
    have h4 : 4 * 3 ^ t = 2 * (2 * 3 ^ t) := by ring
    rw [h4]
    exact clmul_lt_two_pow_two_mul hacc ha

/-- `trinomialHorner` computes ascending-degree polynomial evaluation in `TrinomialField t`. -/
theorem mk_polyOfCode_trinomialHorner (t : ℕ) (coeffs : List ℕ) (a : ℕ) :
    AdjoinRoot.mk (trinomial t) (polyOfCode (trinomialHorner t coeffs a)) =
      ∑ j : Fin coeffs.length,
        AdjoinRoot.mk (trinomial t) (polyOfCode coeffs[j.val]) *
          (AdjoinRoot.mk (trinomial t) (polyOfCode a)) ^ j.val := by
  induction coeffs with
  | nil => simp [trinomialHorner]
  | cons c cs ih =>
    change AdjoinRoot.mk (trinomial t)
        (polyOfCode (c ^^^ reduceTrinomialCode t (clmul (trinomialHorner t cs a) a))) =
      ∑ j : Fin (cs.length + 1),
        AdjoinRoot.mk (trinomial t) (polyOfCode (c :: cs)[j.val]) *
          (AdjoinRoot.mk (trinomial t) (polyOfCode a)) ^ j.val
    simp only [polyOfCode_xor, map_add,
      mk_polyOfCode_reduceTrinomialCode, polyOfCode_clmul, map_mul]
    rw [ih, Fin.sum_univ_succ]
    simp only [List.getElem_cons_zero, List.getElem_cons_succ, pow_zero, mul_one, Fin.val_zero,
      Fin.val_succ, pow_succ]
    rw [Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => by ring

/-! ### Executable RS ∘ Hadamard encoder and bit-level agreement -/

section Encoder

/-- Split a bit list `x` into `k` consecutive `q`-bit little-endian natural-number codes. -/
@[expose] def bitListToCodes (q k : ℕ) (x : List Bool) : List ℕ :=
  (List.range k).map fun j => BitString.lsbValue ((x.drop (j * q)).take q)

/-- Binary inner product of the low `q` bits of natural-number codes `a` and `b`. -/
@[expose] def codeDotBit (q a b : ℕ) : Bool :=
  (List.range q).foldl (fun acc j => acc ^^ (a.testBit j && b.testBit j)) false

private theorem codeDotBit_eq_hadamardCode {q : ℕ} (u v : BitString q) :
    codeDotBit q (BitString.equivFin q u).val (BitString.equivFin q v).val =
      BitString.hadamardCode u v := by
  have hfold : ∀ (k : ℕ) (hk : k ≤ q),
      (List.range k).foldl (fun acc j => acc ^^ ((BitString.equivFin q u).val.testBit j &&
        (BitString.equivFin q v).val.testBit j)) false =
        ∑ i : Fin k, u ⟨i.val, by omega⟩ * v ⟨i.val, by omega⟩ := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega),
        BitString.testBit_equivFin u ⟨k, by omega⟩, BitString.testBit_equivFin v ⟨k, by omega⟩,
        Fin.sum_univ_castSucc]
      rfl
  rw [codeDotBit, hfold q le_rfl, BitString.hadamardCode_apply, dotProduct]

/-- Number of `TrinomialField t` coefficients needed to pack an `m_X`-bit message. -/
abbrev rsCoeffCount (t m_X : ℕ) : ℕ :=
  m_X / (2 * 3 ^ t) + 1

variable (t m_X : ℕ)

/-- The `r`-th zero-padded `(2 * 3 ^ t)`-bit chunk of an `m_X`-bit message `x`. -/
private def rsChunk (x : BitString m_X) (r : Fin (rsCoeffCount t m_X)) : BitString (2 * 3 ^ t) :=
  fun j =>
    if h : r.val * (2 * 3 ^ t) + j.val < m_X then x ⟨r.val * (2 * 3 ^ t) + j.val, h⟩ else false

/-- Unpack an `m_X`-bit message `x` into `rsCoeffCount t m_X` elements of `TrinomialField t`. -/
private noncomputable def rsCoeffs (x : BitString m_X) :
    Fin (rsCoeffCount t m_X) → TrinomialField t :=
  fun r => (TrinomialField.equivBits t).symm (rsChunk t m_X x r)

private theorem rsCoeffs_injective : Function.Injective (rsCoeffs t m_X) := by
  intro x y hxy
  funext idx
  set q := 2 * 3 ^ t
  have hq : 0 < q := by positivity
  have hr_lt : idx.val / q < rsCoeffCount t m_X :=
    Nat.lt_succ_of_le (Nat.div_le_div_right idx.isLt.le)
  have hj_lt : idx.val % q < q := Nat.mod_lt idx.val hq
  have heq := congrArg
    (fun f => TrinomialField.equivBits t (f ⟨idx.val / q, hr_lt⟩) ⟨idx.val % q, hj_lt⟩) hxy
  simp only [rsCoeffs] at heq
  rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply] at heq
  have hdiv : idx.val / q * q + idx.val % q = idx.val :=
    (congrArg (· + idx.val % q) (mul_comm _ _)).trans (Nat.div_add_mod idx.val q)
  simpa [rsChunk, q, hdiv, idx.isLt] using heq

/-- Lower `(2 * 3 ^ t)`-bit half of a codeword coordinate `ab`. -/
private abbrev rsLoHalf (ab : BitString (2 * (2 * 3 ^ t))) : BitString (2 * 3 ^ t) :=
  fun j => ab ⟨j.val, by omega⟩

/-- Upper `(2 * 3 ^ t)`-bit half of a codeword coordinate `ab`. -/
private abbrev rsHiHalf (ab : BitString (2 * (2 * 3 ^ t))) : BitString (2 * 3 ^ t) :=
  fun j => ab ⟨2 * 3 ^ t + j.val, by omega⟩

/-- **Reed–Solomon ∘ Hadamard codeword evaluation** on `(α, β) : BitString (2 * (2 * 3 ^ t))`. -/
noncomputable def rsHadamardEncode (x : BitString m_X) :
    BitString (2 * (2 * 3 ^ t)) → Bool :=
  fun ab =>
    let a : TrinomialField t := (TrinomialField.equivBits t).symm (rsLoHalf t ab)
    let val : TrinomialField t := polynomialHash (rsCoeffs t m_X x) a
    BitString.hadamardCode (TrinomialField.equivBits t val) (rsHiHalf t ab)

/-- Executable word-level evaluator matching `rsHadamardEncode` bit-for-bit. -/
@[expose] def rsHadamardBit (xBits abBits : List Bool) : Bool :=
  let q := 2 * 3 ^ t
  let coeffs := bitListToCodes q (rsCoeffCount t m_X) xBits
  let aCode := BitString.lsbValue (abBits.take q)
  let bCode := BitString.lsbValue ((abBits.drop q).take q)
  let valCode := trinomialHorner t coeffs aCode
  codeDotBit q valCode bCode

private theorem ofFn_rsChunk_eq_pad (x : BitString m_X) (r : Fin (rsCoeffCount t m_X)) :
    List.ofFn (rsChunk t m_X x r) =
      (((List.ofFn x).drop (r.val * (2 * 3 ^ t))).take (2 * 3 ^ t)) ++
        List.replicate
          (2 * 3 ^ t - (((List.ofFn x).drop (r.val * (2 * 3 ^ t))).take (2 * 3 ^ t)).length)
          false := by
  refine List.ext_getElem (by simp) fun j hj₁ _ => ?_
  have hj_q : j < 2 * 3 ^ t := by simpa using hj₁
  simp only [List.getElem_ofFn, rsChunk]
  by_cases hlt : r.val * (2 * 3 ^ t) + j < m_X
  · have hj_take : j < (((List.ofFn x).drop (r.val * (2 * 3 ^ t))).take (2 * 3 ^ t)).length := by
      simp only [List.length_take, List.length_drop, List.length_ofFn]
      omega
    rw [dite_eq_left hlt, List.getElem_append_left hj_take, List.getElem_take,
      List.getElem_drop, List.getElem_ofFn]
  · have hj_take : (((List.ofFn x).drop (r.val * (2 * 3 ^ t))).take (2 * 3 ^ t)).length ≤ j := by
      simp only [List.length_take, List.length_drop, List.length_ofFn]
      omega
    rw [dite_eq_right hlt, List.getElem_append_right hj_take, List.getElem_replicate]

private theorem bitListToCodes_getElem_ofFn (x : BitString m_X) (r : Fin (rsCoeffCount t m_X)) :
    (bitListToCodes (2 * 3 ^ t) (rsCoeffCount t m_X) (List.ofFn x))[r.val]'(by
      simp only [bitListToCodes, List.length_map, List.length_range]
      exact r.isLt) =
      (TrinomialField.equivFin t (rsCoeffs t m_X x r)).val := by
  simp only [bitListToCodes, List.getElem_map, List.getElem_range]
  have hchunk :
      BitString.lsbValue (((List.ofFn x).drop (r.val * (2 * 3 ^ t))).take (2 * 3 ^ t)) =
        BitString.lsbValue (List.ofFn (rsChunk t m_X x r)) := by
    rw [ofFn_rsChunk_eq_pad, BitString.lsbValue_append, BitString.lsbValue_replicate_false,
      mul_zero, add_zero]
  rw [hchunk, BitString.lsbValue_ofFn]
  have heq_f :
      TrinomialField.equivFin t (rsCoeffs t m_X x r) =
        BitString.equivFin (2 * 3 ^ t) (rsChunk t m_X x r) := by
    simp [TrinomialField.equivFin, rsCoeffs]
  exact congrArg Fin.val heq_f.symm

private theorem bitListToCodes_lt_two_pow (x : BitString m_X) :
    ∀ c ∈ bitListToCodes (2 * 3 ^ t) (rsCoeffCount t m_X) (List.ofFn x), c < 2 ^ (2 * 3 ^ t) := by
  intro c hc
  obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hc
  have hr' : r < rsCoeffCount t m_X := by simpa [bitListToCodes] using hr
  rw [bitListToCodes_getElem_ofFn t m_X x ⟨r, hr'⟩]
  exact (TrinomialField.equivFin t _).isLt

private theorem mk_polyOfCode_equivFin_eq (α : BitString (2 * 3 ^ t)) :
    AdjoinRoot.mk (trinomial t) (polyOfCode (BitString.equivFin (2 * 3 ^ t) α).val) =
      (TrinomialField.equivBits t).symm α := by
  have h1 := TrinomialField.equivFin_symm_eq_mk_polyOfCode t (BitString.equivFin (2 * 3 ^ t) α)
  have h2 :
      (TrinomialField.equivFin t).symm (BitString.equivFin (2 * 3 ^ t) α) =
        (TrinomialField.equivBits t).symm α := by
    simp [TrinomialField.equivFin]
  exact h1.symm.trans h2

private theorem trinomialHorner_bitListToCodes_eq (x : BitString m_X) (α : BitString (2 * 3 ^ t)) :
    trinomialHorner t (bitListToCodes (2 * 3 ^ t) (rsCoeffCount t m_X) (List.ofFn x))
      (BitString.equivFin (2 * 3 ^ t) α).val =
      (BitString.equivFin (2 * 3 ^ t) (TrinomialField.equivBits t
        (polynomialHash (rsCoeffs t m_X x) ((TrinomialField.equivBits t).symm α)))).val := by
  have hval_lt :
      trinomialHorner t (bitListToCodes (2 * 3 ^ t) (rsCoeffCount t m_X) (List.ofFn x))
        (BitString.equivFin (2 * 3 ^ t) α).val < 2 ^ (2 * 3 ^ t) :=
    trinomialHorner_lt t _ _ (bitListToCodes_lt_two_pow t m_X x)
      (BitString.equivFin (2 * 3 ^ t) α).isLt
  have hlen :
      (bitListToCodes (2 * 3 ^ t) (rsCoeffCount t m_X) (List.ofFn x)).length =
        rsCoeffCount t m_X := by
    simp [bitListToCodes]
  -- Evaluate the Horner sum inside `TrinomialField t` via `AdjoinRoot.mk`.
  have hmk_val :
      AdjoinRoot.mk (trinomial t)
        (polyOfCode (trinomialHorner t
          (bitListToCodes (2 * 3 ^ t) (rsCoeffCount t m_X) (List.ofFn x))
          (BitString.equivFin (2 * 3 ^ t) α).val)) =
        polynomialHash (rsCoeffs t m_X x) ((TrinomialField.equivBits t).symm α) := by
    rw [mk_polyOfCode_trinomialHorner, mk_polyOfCode_equivFin_eq, polynomialHash]
    refine Finset.sum_equiv (finCongr hlen) (fun _ => by simp) fun r _ => ?_
    have hr : r.val < rsCoeffCount t m_X := r.isLt.trans_eq hlen
    simp only [finCongr_apply, Fin.val_cast]
    rw [bitListToCodes_getElem_ofFn t m_X x ⟨r.val, hr⟩, TrinomialField.mk_polyOfCode_val_equivFin]
    rfl
  have hfin := TrinomialField.val_equivFin_mk_polyOfCode t hval_lt
  rw [hmk_val] at hfin
  exact hfin.symm

/-- `rsHadamardBit` agrees identically with `rsHadamardEncode`. -/
theorem rsHadamardBit_eq_rsHadamardEncode (x : BitString m_X) (ab : BitString (2 * (2 * 3 ^ t))) :
    rsHadamardBit t m_X (List.ofFn x) (List.ofFn ab) = rsHadamardEncode t m_X x ab := by
  have htake : (List.ofFn ab).take (2 * 3 ^ t) = List.ofFn (rsLoHalf t ab) := by
    refine List.ext_getElem (by simp) fun j _ _ => by simp [rsLoHalf]
  have hdrop : ((List.ofFn ab).drop (2 * 3 ^ t)).take (2 * 3 ^ t) = List.ofFn (rsHiHalf t ab) := by
    refine List.ext_getElem ?_ fun j _ _ => by simp [rsHiHalf]
    simp only [List.length_take, List.length_drop, List.length_ofFn]
    omega
  change codeDotBit (2 * 3 ^ t)
      (trinomialHorner t (bitListToCodes (2 * 3 ^ t) (rsCoeffCount t m_X) (List.ofFn x))
        (BitString.lsbValue ((List.ofFn ab).take (2 * 3 ^ t))))
      (BitString.lsbValue (((List.ofFn ab).drop (2 * 3 ^ t)).take (2 * 3 ^ t))) =
    BitString.hadamardCode (TrinomialField.equivBits t
      (polynomialHash (rsCoeffs t m_X x) ((TrinomialField.equivBits t).symm (rsLoHalf t ab))))
      (rsHiHalf t ab)
  rw [htake, hdrop, BitString.lsbValue_ofFn, BitString.lsbValue_ofFn,
    trinomialHorner_bitListToCodes_eq, codeDotBit_eq_hadamardCode]

end Encoder

/-! ### Minimum distance and binary Johnson list-decodability -/

section DistanceAndListDecoding

variable (t m_X : ℕ)

/-- Outer Reed–Solomon message polynomial over `TrinomialField t` associated to `x`. -/
private noncomputable def rsPoly (x : BitString m_X) : Polynomial (TrinomialField t) :=
  ∑ r : Fin (rsCoeffCount t m_X), Polynomial.C (rsCoeffs t m_X x r) * Polynomial.X ^ r.val

private theorem rsPoly_coeff (x : BitString m_X) (j : ℕ) :
    (rsPoly t m_X x).coeff j =
      if h : j < rsCoeffCount t m_X then rsCoeffs t m_X x ⟨j, h⟩ else 0 := by
  rw [rsPoly, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
  by_cases h : j < rsCoeffCount t m_X
  · rw [dite_eq_left h, Finset.sum_eq_single ⟨j, h⟩]
    · simp
    · intro r _ hr
      have hne : j ≠ r.val := fun heq => hr (Fin.ext heq.symm)
      simp [hne]
    · intro habs
      exact absurd (Finset.mem_univ _) habs
  · rw [dite_eq_right h]
    refine Finset.sum_eq_zero fun r _ => ?_
    have hne : j ≠ r.val := fun heq => h (heq ▸ r.isLt)
    simp [hne]

private theorem rsPoly_injective : Function.Injective (rsPoly t m_X) := by
  intro x y heq
  refine rsCoeffs_injective t m_X (funext fun r => ?_)
  have hc := congrArg (fun p => p.coeff r.val) heq
  rwa [rsPoly_coeff, rsPoly_coeff, dite_eq_left r.isLt, dite_eq_left r.isLt] at hc

private theorem rsPoly_eval (x : BitString m_X) (a : TrinomialField t) :
    (rsPoly t m_X x).eval a = polynomialHash (rsCoeffs t m_X x) a := by
  rw [rsPoly, ← Polynomial.coe_evalRingHom, map_sum]
  simp [polynomialHash]

private theorem rsPoly_natDegree_le (x : BitString m_X) :
    (rsPoly t m_X x).natDegree ≤ rsCoeffCount t m_X - 1 := by
  dsimp only [rsPoly]
  nat_degree

private theorem hammingDist_rsOuter_ge {x y : BitString m_X} (hxy : x ≠ y) :
    2 ^ (2 * 3 ^ t) - (rsCoeffCount t m_X - 1) ≤
      hammingDist
        (fun a => TrinomialField.equivBits t (polynomialHash (rsCoeffs t m_X x) a))
        (fun a => TrinomialField.equivBits t (polynomialHash (rsCoeffs t m_X y) a)) := by
  have hne : rsPoly t m_X x ≠ rsPoly t m_X y := fun heq => hxy (rsPoly_injective t m_X heq)
  -- Distinct polynomials of degree `≤ rsCoeffCount - 1` agree on at most `rsCoeffCount - 1` points.
  have hagree : #{a : TrinomialField t | (rsPoly t m_X x).eval a = (rsPoly t m_X y).eval a} ≤
      rsCoeffCount t m_X - 1 := by
    simpa using Code.card_filter_eval_eq_eval_le (α := (id : TrinomialField t → TrinomialField t))
      Function.injective_id (rsPoly_natDegree_le t m_X x) (rsPoly_natDegree_le t m_X y) hne
  have hcompl :
      hammingDist (fun a => TrinomialField.equivBits t (polynomialHash (rsCoeffs t m_X x) a))
        (fun a => TrinomialField.equivBits t (polynomialHash (rsCoeffs t m_X y) a)) +
        #{a : TrinomialField t | (rsPoly t m_X x).eval a = (rsPoly t m_X y).eval a} =
        Fintype.card (TrinomialField t) := by
    have heq_f : (Finset.univ.filter fun a : TrinomialField t =>
          TrinomialField.equivBits t (polynomialHash (rsCoeffs t m_X x) a) ≠
            TrinomialField.equivBits t (polynomialHash (rsCoeffs t m_X y) a)) =
        (Finset.univ.filter fun a : TrinomialField t =>
          ¬ (rsPoly t m_X x).eval a = (rsPoly t m_X y).eval a) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, rsPoly_eval, ne_eq,
        (TrinomialField.equivBits t).injective.eq_iff]
    rw [hammingDist, heq_f, add_comm]
    exact Finset.card_filter_add_card_filter_not _
  rw [TrinomialField.card t] at hcompl
  omega

/-- Relative Hamming distance lower bound for distinct `rsHadamardEncode` codewords. -/
private theorem hammingDist_rsHadamardEncode_ge {x y : BitString m_X} (hxy : x ≠ y) :
    ((2 ^ (2 * 3 ^ t) - (rsCoeffCount t m_X - 1)) * 2 ^ (2 * 3 ^ t - 1) : ℕ) ≤
      hammingDist (rsHadamardEncode t m_X x) (rsHadamardEncode t m_X y) := by
  set q := 2 * 3 ^ t
  have hq_pos : 0 < q := by positivity
  -- Identify `BitString (2 * q)` with `TrinomialField t × BitString q` to apply `Code.concat`.
  let e : BitString (2 * q) ≃ TrinomialField t × BitString q :=
    ((Equiv.arrowCongr (finCongr (two_mul q)) (Equiv.refl Bool)).trans
      (Fin.appendEquiv q q).symm).trans
      (Equiv.prodCongr (TrinomialField.equivBits t).symm (Equiv.refl _))
  let outer (z : BitString m_X) : TrinomialField t → BitString q :=
    fun a => TrinomialField.equivBits t (polynomialHash (rsCoeffs t m_X z) a)
  have hcomp (z : BitString m_X) (ab : BitString (2 * q)) :
      rsHadamardEncode t m_X z ab = Code.concat BitString.hadamardCode (outer z) (e ab) :=
    rfl
  have hdist_eq :
      hammingDist (rsHadamardEncode t m_X x) (rsHadamardEncode t m_X y) =
        hammingDist (Code.concat BitString.hadamardCode (outer x))
          (Code.concat BitString.hadamardCode (outer y)) := by
    simp only [hammingDist, hcomp]
    exact Finset.card_bij (fun ab _ => e ab)
      (fun ab hab => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hab).2⟩)
      (fun _ _ _ _ h => e.injective h)
      (fun p hp => ⟨e.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa using (Finset.mem_filter.mp hp).2⟩, e.apply_symm_apply p⟩)
  rw [hdist_eq]
  -- Inner Hadamard code has distance `2 ^ (q - 1)` between distinct codewords.
  have hinner : ∀ u v : BitString q, u ≠ v →
      2 ^ (q - 1) ≤ hammingDist (BitString.hadamardCode u) (BitString.hadamardCode v) := by
    intro u v huv
    have h2 := BitString.two_mul_hammingDist_hadamardCode huv
    rw [Fintype.card_fin q] at h2
    have hpow : 2 ^ q = 2 * 2 ^ (q - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hq_pos, pow_succ']
    omega
  calc (2 ^ q - (rsCoeffCount t m_X - 1)) * 2 ^ (q - 1)
      ≤ hammingDist (outer x) (outer y) * 2 ^ (q - 1) :=
        Nat.mul_le_mul_right _ (hammingDist_rsOuter_ge t m_X hxy)
    _ = 2 ^ (q - 1) * hammingDist (outer x) (outer y) := mul_comm _ _
    _ ≤ hammingDist (Code.concat BitString.hadamardCode (outer x))
          (Code.concat BitString.hadamardCode (outer y)) :=
        Code.mul_hammingDist_le_hammingDist_concat hinner (outer x) (outer y)

private theorem rsCoeffCount_le_two_pow {δ : ℝ} (hδ : 0 ≤ δ) (hδ_le : δ ≤ 1 / 2)
    (hdist : (rsCoeffCount t m_X : ℝ) / (2 * (2 ^ (2 * 3 ^ t) : ℝ)) ≤ δ ^ 2) :
    rsCoeffCount t m_X ≤ 2 ^ (2 * 3 ^ t) := by
  have hsq : δ ^ 2 ≤ 1 / 4 := by nlinarith
  have hle : (rsCoeffCount t m_X : ℝ) ≤ (2 ^ (2 * 3 ^ t) : ℝ) :=
    calc (rsCoeffCount t m_X : ℝ)
        ≤ δ ^ 2 * (2 * (2 ^ (2 * 3 ^ t) : ℝ)) := (div_le_iff₀ (by positivity)).mp hdist
      _ ≤ (1 / 4) * (2 * (2 ^ (2 * 3 ^ t) : ℝ)) := by gcongr
      _ ≤ (2 ^ (2 * 3 ^ t) : ℝ) := by
          nlinarith [pow_nonneg (zero_le_two (α := ℝ)) (2 * 3 ^ t)]
  exact_mod_cast hle

private theorem card_bitString_two_mul_eq {q : ℕ} (hq : 0 < q) :
    (Fintype.card (BitString (2 * q)) : ℝ) = (2 ^ q : ℝ) * (2 * (2 ^ (q - 1) : ℝ)) := by
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hnat : 2 ^ (2 * q) = 2 ^ q * (2 * 2 ^ (q - 1)) := by
    rw [two_mul, pow_add]
    congr 1
    conv_lhs => rw [← Nat.sub_add_cancel hq, pow_succ']
  exact_mod_cast hnat

private theorem pair_dist_rsHadamardEncode_ge {δ : ℝ} (hδ : 0 ≤ δ) (hδ_le : δ ≤ 1 / 2)
    (hdist : (rsCoeffCount t m_X : ℝ) / (2 * (2 ^ (2 * 3 ^ t) : ℝ)) ≤ δ ^ 2)
    {x y : BitString m_X} (hxy : x ≠ y) :
    (1 / 2 - δ ^ 2) * (Fintype.card (BitString (2 * (2 * 3 ^ t))) : ℝ) ≤
      (hammingDist (rsHadamardEncode t m_X x) (rsHadamardEncode t m_X y) : ℝ) := by
  set q := 2 * 3 ^ t
  set k := rsCoeffCount t m_X
  have hq_pos : 0 < q := by positivity
  have hk_le : k ≤ 2 ^ q := rsCoeffCount_le_two_pow t m_X hδ hδ_le hdist
  have hk_mul : (k : ℝ) ≤ δ ^ 2 * (2 * (2 ^ q : ℝ)) := (div_le_iff₀ (by positivity)).mp hdist
  have hreal : (((2 ^ q - (k - 1)) * 2 ^ (q - 1) : ℕ) : ℝ) ≤
      (hammingDist (rsHadamardEncode t m_X x) (rsHadamardEncode t m_X y) : ℝ) := by
    exact_mod_cast hammingDist_rsHadamardEncode_ge t m_X hxy
  rw [card_bitString_two_mul_eq hq_pos]
  calc (1 / 2 - δ ^ 2) * ((2 ^ q : ℝ) * (2 * (2 ^ (q - 1) : ℝ)))
      ≤ ((2 ^ q : ℝ) - (k : ℝ)) * (2 ^ (q - 1) : ℝ) := by
        nlinarith [show (0 : ℝ) ≤ (2 ^ (q - 1) : ℝ) by positivity]
    _ ≤ ((2 ^ q - (k - 1) : ℕ) : ℝ) * (2 ^ (q - 1) : ℝ) := by
        gcongr
        rw [Nat.cast_sub ((Nat.sub_le k 1).trans hk_le), Nat.cast_pow, Nat.cast_ofNat]
        exact sub_le_sub_left (Nat.cast_le.mpr (Nat.sub_le k 1)) _
    _ = (((2 ^ q - (k - 1)) * 2 ^ (q - 1) : ℕ) : ℝ) := by
        simp [Nat.cast_mul, Nat.cast_pow]
    _ ≤ _ := hreal

private theorem rsHadamardEncode_injective {δ : ℝ} (hδ : 0 < δ) (hδ_le : δ ≤ 1 / 2)
    (hdist : (rsCoeffCount t m_X : ℝ) / (2 * (2 ^ (2 * 3 ^ t) : ℝ)) ≤ δ ^ 2) :
    Function.Injective (rsHadamardEncode t m_X) := by
  intro x y heq
  by_contra hne
  have hd := pair_dist_rsHadamardEncode_ge t m_X hδ.le hδ_le hdist hne
  rw [heq, hammingDist_self, Nat.cast_zero] at hd
  have hpos_dom : (0 : ℝ) < (Fintype.card (BitString (2 * (2 * 3 ^ t))) : ℝ) := by positivity
  have hpos_coef : (0 : ℝ) < 1 / 2 - δ ^ 2 := by nlinarith
  nlinarith

/-- **List-decodability of `rsHadamardEncode`** via the binary Johnson bound ([Vadhan2012]):
whenever `0 < δ`, `δ ≤ 1 / 2`, and `(rsCoeffCount t m_X : ℝ) / (2 * 2 ^ (2 * 3 ^ t)) ≤ δ ^ 2`,
there exists a `ListCode` with encoder `rsHadamardEncode t m_X` that list-decodes up to radius
`1 / 2 - δ` with list size `L = ⌊1 / (2 * δ ^ 2)⌋₊ + 1`. -/
theorem exists_rsHadamard_listCode {δ : ℝ} (hδ : 0 < δ) (hδ_le : δ ≤ 1 / 2)
    (hdist : (rsCoeffCount t m_X : ℝ) / (2 * (2 ^ (2 * 3 ^ t) : ℝ)) ≤ δ ^ 2) :
    ∃ C : ListCode (BitString m_X) (BitString (2 * (2 * 3 ^ t))) Bool
        (Nat.floor (1 / (2 * δ ^ 2)) + 1),
      C.encode = rsHadamardEncode t m_X ∧ C.ListDecodes (1 / 2 - δ) := by
  classical
  set q := 2 * 3 ^ t
  rw [← Code.isListDecodable_range_iff_exists_listCode
    (rsHadamardEncode_injective t m_X hδ hδ_le hdist)]
  have hrange : Set.range (rsHadamardEncode t m_X) =
      ((Finset.univ.image (rsHadamardEncode t m_X) : Finset (BitString (2 * q) → Bool)) :
        Set (BitString (2 * q) → Bool)) := by
    ext c
    simp
  rw [hrange, Code.isListDecodable_finset_iff]
  intro w
  set Cfin := (Finset.univ.image (rsHadamardEncode t m_X) : Finset (BitString (2 * q) → Bool))
  -- Apply the binary Johnson bound to the pairwise distance `(1 / 2 - δ ^ 2)` of `Cfin`.
  have hC : ∀ c ∈ Cfin, ∀ c' ∈ Cfin, c ≠ c' →
      (1 / 2 - δ ^ 2) * (Fintype.card (BitString (2 * q)) : ℝ) ≤ (hammingDist c c' : ℝ) := by
    intro c hc c' hc' hcc'
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hc'
    exact pair_dist_rsHadamardEncode_ge t m_X hδ.le hδ_le hdist fun hxy => hcc' (congrArg _ hxy)
  have hjohn := Code.card_filter_hammingDist_le_mul_two_mul_sq_lt_one hδ.le hC w
  have hlt_real :
      (#{c ∈ Cfin | (hammingDist c w : ℝ) ≤
        (1 / 2 - δ) * (Fintype.card (BitString (2 * q)) : ℝ)} : ℝ) <
        1 / (2 * δ ^ 2) := by
    rwa [lt_div_iff₀ (by positivity)]
  have hlt_floor :
      #{c ∈ Cfin | (hammingDist c w : ℝ) ≤ (1 / 2 - δ) * (Fintype.card (BitString (2 * q)) : ℝ)} <
        Nat.floor (1 / (2 * δ ^ 2)) + 1 := by
    exact_mod_cast hlt_real.trans (Nat.lt_floor_add_one (1 / (2 * δ ^ 2)))
  exact hlt_floor.le

end DistanceAndListDecoding

end Cslib.Probability
