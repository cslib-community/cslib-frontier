/-
Copyright (c) 2027 David Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryPolynomial
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Foundations.FieldTheory.Finite.BinaryQuadratic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Trace.Basic
import Mathlib.Tactic.ComputeDegree

/-!
# Binary irreducibles at power-of-two degrees

The reciprocal transform sends a polynomial `f` of degree `n` to
`X ^ n * f (X + X⁻¹)`, interpreted as a polynomial after clearing denominators.
The coefficient algorithm computes this transform by a scaled Horner fold.
The degree-doubling sequence starts from `X + 1`.

## Main definitions

* `Cslib.binaryPowerOfTwoIrreducibleBits`: coefficient bits after the required
  number of reciprocal transforms.

## Main results

* `Cslib.binaryPowerOfTwoIrreducibleBits_spec`: the returned word represents a monic
  irreducible polynomial of the requested degree, for power-of-two degrees.
* `Cslib.computableInPolyTime_binaryPowerOfTwoIrreducibleBits`: native multitape evaluation
  polynomial in the unary requested degree.

## References

* [S. Ugolini, *Sequences of Binary Irreducible Polynomials*][Ugolini2012],
  Theorem 1.2 and the type-A iteration on pp. 1–2.
-/

public section

namespace Cslib

open BitString Polynomial Turing.MultiTapeTM
open scoped IntermediateField

private def reciprocalHornerStep (b : Bool) : List Bool → List Bool
  | [] => [b]
  | c :: cs =>
    let p := c :: cs
    let j := (p.length + 1) / 2
    let doubled := (p ++ [false, false]).zipWith xor (false :: false :: p)
    doubled.zipWith xor (List.replicate j false ++ [b] ++ List.replicate j false)

private def reciprocalTransformBits (p : List Bool) : List Bool :=
  p.foldr reciprocalHornerStep []

private theorem reciprocalHornerStep_of_ne_nil (b : Bool) {p : List Bool} (hp : p ≠ []) :
    reciprocalHornerStep b p =
      ((p ++ [false, false]).zipWith xor (false :: false :: p)).zipWith xor
        (List.replicate ((p.length + 1) / 2) false ++ [b] ++
          List.replicate ((p.length + 1) / 2) false) := by
  cases p with
  | nil => exact (hp rfl).elim
  | cons _ _ => rfl

private theorem length_reciprocalHornerStep (b : Bool) {p : List Bool} {n : ℕ}
    (hp : p.length = 2 * n + 1) :
    (reciprocalHornerStep b p).length = 2 * (n + 1) + 1 := by
  cases p with
  | nil => simp at hp
  | cons c cs =>
    simp only [reciprocalHornerStep, List.length_zipWith, List.length_append,
      List.length_replicate, hp, List.length_cons, List.length_nil]
    omega

private theorem polyOfBits_reciprocalHornerStep (b : Bool) {p : List Bool} {n : ℕ}
    (hp : p.length = 2 * n + 1) :
    polyOfBits (reciprocalHornerStep b p) =
      (X ^ 2 + 1) * polyOfBits p + C (bitEquiv.symm b) * X ^ (n + 1) := by
  have hzip : (p ++ [false, false]).length = (false :: false :: p).length := by
    simp only [List.length_append, List.length_cons, List.length_nil]
  have hpad : ((p ++ [false, false]).zipWith xor (false :: false :: p)).length =
      (List.replicate (n + 1) false ++ [b] ++ List.replicate (n + 1) false).length := by
    simp only [List.length_zipWith, ← hzip, min_self, List.length_append,
      List.length_replicate, List.length_cons, List.length_nil, hp]
    omega
  have hj : (p.length + 1) / 2 = n + 1 := by omega
  rw [reciprocalHornerStep_of_ne_nil b (by rintro rfl; simp at hp), hj,
    polyOfBits_zipWith_xor hpad, polyOfBits_zipWith_xor hzip, polyOfBits_append]
  simp only [polyOfBits_append, polyOfBits_cons, polyOfBits_nil, bitEquiv_symm_false,
    map_zero, mul_zero, add_zero, zero_add, polyOfBits_replicate_false, List.length_replicate]
  ring

private theorem length_reciprocalTransformBits {p : List Bool} (hp : p ≠ []) :
    (reciprocalTransformBits p).length = 2 * (p.length - 1) + 1 := by
  induction p with
  | nil => exact (hp rfl).elim
  | cons b p ih =>
    cases p with
    | nil => rfl
    | cons c cs =>
      change (reciprocalHornerStep b (reciprocalTransformBits (c :: cs))).length = _
      rw [length_reciprocalHornerStep b (ih (by simp))]
      simp

private theorem aeval_reciprocalTransformBits {A : Type*} [Field A] [Algebra (ZMod 2) A]
    {z : A} (hz : z ≠ 0) {p : List Bool} (hp : p ≠ []) :
    aeval z (polyOfBits (reciprocalTransformBits p)) =
      z ^ (p.length - 1) * aeval (z + z⁻¹) (polyOfBits p) := by
  induction p with
  | nil => exact (hp rfl).elim
  | cons b p ih =>
    cases p with
    | nil => simp [reciprocalTransformBits, reciprocalHornerStep]
    | cons c cs =>
      have hlen := length_reciprocalTransformBits (p := c :: cs) (by simp)
      have hidx : (b :: c :: cs).length - 1 = ((c :: cs).length - 1) + 1 := by simp
      have hzmul : z * (z + z⁻¹) = z ^ 2 + 1 := by
        rw [mul_add, ← pow_two, mul_inv_cancel₀ hz]
      change aeval z (polyOfBits (reciprocalHornerStep b (reciprocalTransformBits (c :: cs)))) = _
      rw [polyOfBits_reciprocalHornerStep b hlen]
      simp only [map_add, map_mul, map_pow, aeval_X, map_one, aeval_C]
      rw [← hzmul, ih (by simp), polyOfBits_cons b (c :: cs), hidx]
      simp only [map_add, map_mul, aeval_C, aeval_X, pow_succ]
      ring

private theorem reciprocalTransformBits_append_true (p : List Bool) :
    ∃ w, reciprocalTransformBits (p ++ [true]) = w ++ [true] := by
  induction p with
  | nil => exact ⟨[], rfl⟩
  | cons b p ih =>
    obtain ⟨w, hw⟩ := ih
    have hlen := length_reciprocalTransformBits (p := p ++ [true]) (by simp)
    rw [hw] at hlen
    simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel,
      Nat.add_right_cancel_iff] at hlen
    let l := w ++ [true, false]
    let r := false :: false :: w
    let m := List.replicate (p.length + 1) false ++ [b] ++ List.replicate p.length false
    have h₁ : l.length = r.length := by simp [l, r]
    have h₂ : (l.zipWith xor r).length = m.length := by
      simp only [List.length_zipWith, ← h₁, min_self, l, m, List.length_append,
        List.length_cons, List.length_nil, List.length_replicate, hlen]
      omega
    have hj : ((w ++ [true]).length + 1) / 2 = p.length + 1 := by
      simp only [List.length_append, List.length_singleton, hlen]
      omega
    have hl : (w ++ [true]) ++ [false, false] = l ++ [false] := by
      simp only [l, List.append_assoc]
      rfl
    have hr : false :: false :: (w ++ [true]) = r ++ [true] := rfl
    have hm : List.replicate (p.length + 1) false ++ [b] ++
        List.replicate (p.length + 1) false = m ++ [false] := by
      exact (congrArg (fun s => List.replicate (p.length + 1) false ++ [b] ++ s)
        (List.replicate_succ' (n := p.length) (a := false))).trans (List.append_assoc ..).symm
    refine ⟨(l.zipWith xor r).zipWith xor m, ?_⟩
    change reciprocalHornerStep b (reciprocalTransformBits (p ++ [true])) = _
    rw [hw, reciprocalHornerStep_of_ne_nil b (by simp), hj, hl, hr, hm, List.zipWith_append h₁]
    change ((l.zipWith xor r) ++ [true]).zipWith xor (m ++ [false]) = _
    rw [List.zipWith_append h₂]
    rfl

private theorem polyOfBits_reciprocalTransformBits_degree (p : List Bool) :
    let f := polyOfBits (reciprocalTransformBits (p ++ [true]))
    f.Monic ∧ f.natDegree = 2 * p.length := by
  obtain ⟨w, hw⟩ := reciprocalTransformBits_append_true p
  have hlen := length_reciprocalTransformBits (p := p ++ [true]) (by simp)
  rw [hw] at hlen
  dsimp only
  rw [hw, natDegree_polyOfBits_append_true]
  exact ⟨monic_polyOfBits_append_true w, by simpa only [List.length_append,
    List.length_singleton, Nat.add_sub_cancel, Nat.add_right_cancel_iff] using hlen⟩

private theorem adjoin_root_reciprocal_eq_top
    {f : (ZMod 2)[X]} [Fact (Irreducible f)]
    {g : (AdjoinRoot f)[X]} [Fact (Irreducible g)]
    (h : AdjoinRoot.root g + (AdjoinRoot.root g)⁻¹ =
      algebraMap (AdjoinRoot f) (AdjoinRoot g) (AdjoinRoot.root f)) :
    (ZMod 2)⟮AdjoinRoot.root g⟯ = ⊤ := by
  let b := AdjoinRoot.root g
  let L := (ZMod 2)⟮b⟯
  have hb : b ∈ L := IntermediateField.mem_adjoin_simple_self ..
  have ha : algebraMap (AdjoinRoot f) (AdjoinRoot g) (AdjoinRoot.root f) ∈ L :=
    h ▸ add_mem hb (inv_mem hb)
  have hK (x : AdjoinRoot f) : algebraMap (AdjoinRoot f) (AdjoinRoot g) x ∈ L := by
    induction x using AdjoinRoot.induction_on with
    | ih p =>
      let a : L := ⟨_, ha⟩
      rw [← AdjoinRoot.aeval_eq, ← aeval_algebraMap_apply]
      change aeval (L.val a) p ∈ L
      rw [aeval_algHom_apply]
      exact (aeval a p).property
  apply top_unique
  intro y hy
  clear hy
  induction y using AdjoinRoot.induction_on with
  | ih q =>
    rw [← AdjoinRoot.aeval_eq]
    induction q using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add]
      exact add_mem hp hq
    | monomial n c =>
      rw [aeval_monomial]
      exact mul_mem (hK c) (pow_mem hb n)

private theorem reciprocal_root_trace {K : Type*} [Field K] [CharP K 2] (a : K)
    {g : K[X]} [Fact (Irreducible g)] (hg : g = X ^ 2 + C a * X + C 1) :
    let b := AdjoinRoot.root g
    b ≠ 0 ∧ b + b⁻¹ = algebraMap K (AdjoinRoot g) a ∧
      Algebra.trace K (AdjoinRoot g) b = a ∧ Algebra.trace K (AdjoinRoot g) b⁻¹ = a := by
  let E := AdjoinRoot g
  let b := AdjoinRoot.root g
  have : CharP E 2 := charP_of_injective_algebraMap (algebraMap K E).injective 2
  have hm : g.Monic := by rw [hg]; monicity!
  have hd : g.natDegree = 2 := by rw [hg]; compute_degree!
  let pb := AdjoinRoot.powerBasis hm.ne_zero
  have heq : b ^ 2 + algebraMap K E a * b + 1 = 0 := by
    have h : aeval b g = 0 := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    simpa only [hg, map_add, map_mul, map_pow, aeval_X, aeval_C, map_one] using h
  have hb : b ≠ 0 := by
    intro hz
    simp only [hz, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add, one_ne_zero] at heq
  have hsum : b + b⁻¹ = algebraMap K E a := by
    have h := congrArg (· * b⁻¹) heq
    simpa only [add_mul, pow_two, mul_assoc, mul_inv_cancel₀ hb, mul_one, one_mul, zero_mul,
      add_right_comm, CharTwo.add_eq_zero] using h
  have hdim : Module.finrank K E = 2 :=
    pb.finrank.trans ((AdjoinRoot.powerBasis_dim _).trans hd)
  have hmin : minpoly K b = g := by
    rw [AdjoinRoot.minpoly_root hm.ne_zero, hm.leadingCoeff, inv_one, C_1, mul_one]
  have ht : Algebra.trace K E b = a := by
    have h := pb.trace_gen_eq_nextCoeff_minpoly
    change Algebra.trace K E b = -(minpoly K b).nextCoeff at h
    rw [h, hmin, nextCoeff_of_natDegree_pos (hd ▸ two_pos), hd]
    rw [hg, coeff_add, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X_one, coeff_C]
    simp [CharTwo.neg_eq]
  have hti : Algebra.trace K E b⁻¹ = a := by
    have h := congrArg (Algebra.trace K E) hsum
    rw [map_add, Algebra.trace_algebraMap, hdim, two_nsmul, CharTwo.add_self_eq_zero, ht] at h
    exact (CharTwo.add_eq_zero.mp h).symm
  exact ⟨hb, hsum, ht, hti⟩

private def hasUnitRootTraces (f : (ZMod 2)[X]) : Prop :=
  ∃ hf : Irreducible f, letI : Fact (Irreducible f) := ⟨hf⟩
    Algebra.trace (ZMod 2) (AdjoinRoot f) (AdjoinRoot.root f) = 1 ∧
      Algebra.trace (ZMod 2) (AdjoinRoot f) (AdjoinRoot.root f)⁻¹ = 1

private theorem hasUnitRootTraces_reciprocalTransformBits (p : List Bool)
    (hp : hasUnitRootTraces (polyOfBits (p ++ [true]))) :
    hasUnitRootTraces (polyOfBits (reciprocalTransformBits (p ++ [true]))) := by
  let f := polyOfBits (p ++ [true])
  let F := ZMod 2
  let K := AdjoinRoot f
  obtain ⟨hf, hta, htai⟩ := hp
  let : Fact (Irreducible f) := ⟨hf⟩
  let : Module.Finite F K := (AdjoinRoot.powerBasis hf.ne_zero).finite
  have : Finite K := Module.finite_of_finite F
  have : CharP K 2 := charP_of_injective_algebraMap (algebraMap F K).injective 2
  let a := AdjoinRoot.root f
  let g : K[X] := X ^ 2 + C a * X + C 1
  have hg : Irreducible g := by
    apply (irreducible_X_sq_add_C_mul_X_add_C_iff_trace a 1).2
    have h := Algebra.trace_eq_of_algEquiv (FiniteField.frobeniusAlgEquiv F K 2) a⁻¹
    have hc : Fintype.card F = 2 := ZMod.card 2
    have ht : Algebra.trace F K a⁻¹ = 1 := htai
    simpa only [FiniteField.frobeniusAlgEquiv_apply, hc, one_div, inv_pow, ht] using h
  let : Fact (Irreducible g) := ⟨hg⟩
  let E := AdjoinRoot g
  let : Module.Finite K E := (AdjoinRoot.powerBasis hg.ne_zero).finite
  let : Module.Finite F E := Module.Finite.trans K E
  let b := AdjoinRoot.root g
  obtain ⟨hb, hsum, htb, htbi⟩ := reciprocal_root_trace a (g := g) rfl
  let Q := polyOfBits (reciprocalTransformBits (p ++ [true]))
  obtain ⟨hQm, hQd⟩ := polyOfBits_reciprocalTransformBits_degree p
  have hQ : aeval b Q = 0 := by
    change aeval b (polyOfBits (reciprocalTransformBits (p ++ [true]))) = 0
    rw [aeval_reciprocalTransformBits hb (by simp), hsum, aeval_algebraMap_apply,
      AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero, mul_zero]
  have hi : IsIntegral F b := Algebra.IsIntegral.isIntegral b
  have hgen : F⟮b⟯ = ⊤ := adjoin_root_reciprocal_eq_top hsum
  let pb := PowerBasis.ofAdjoinSimpleEqTop hi hgen
  have hbd : (minpoly F b).natDegree = 2 * p.length := by
    have hf' : Module.finrank F K = p.length :=
      (AdjoinRoot.powerBasis hf.ne_zero).finrank.trans
        ((AdjoinRoot.powerBasis_dim _).trans (natDegree_polyOfBits_append_true p))
    have hg' : Module.finrank K E = 2 :=
      (AdjoinRoot.powerBasis hg.ne_zero).finrank.trans
        ((AdjoinRoot.powerBasis_dim _).trans (by dsimp only [g]; compute_degree!))
    rw [← PowerBasis.ofAdjoinSimpleEqTop_dim hi hgen,
      ← pb.finrank, ← Module.finrank_mul_finrank F K E, hf', hg', mul_comm]
  have hQeq : Q = minpoly F b :=
    eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hi) hQm (minpoly.dvd F b hQ)
      ((show Q.natDegree = _ from hQd).trans hbd.symm).le
  have hQi : Irreducible Q := hQeq ▸ minpoly.irreducible hi
  let : Fact (Irreducible Q) := ⟨hQi⟩
  let pq := AdjoinRoot.powerBasis hQi.ne_zero
  have heq : minpoly F pb.gen = minpoly F pq.gen := by
    change minpoly F pb.gen = minpoly F (AdjoinRoot.root Q)
    rw [PowerBasis.ofAdjoinSimpleEqTop_gen, AdjoinRoot.minpoly_root hQi.ne_zero,
      hQm.leadingCoeff, inv_one, C_1, mul_one, ← hQeq]
  let e := pb.equivOfMinpoly pq heq
  have he : e b = AdjoinRoot.root Q := by
    simpa only [e, pb, PowerBasis.ofAdjoinSimpleEqTop_gen, pq, AdjoinRoot.powerBasis_gen]
      using pb.equivOfMinpoly_gen pq heq
  refine ⟨hQi, ?_, ?_⟩
  · rw [← he, Algebra.trace_eq_of_algEquiv, ← Algebra.trace_trace (S := K), htb]
    exact hta
  · rw [← he, ← map_inv₀, Algebra.trace_eq_of_algEquiv, ← Algebra.trace_trace (S := K), htbi]
    exact hta

private theorem hasUnitRootTraces_base : hasUnitRootTraces (polyOfBits [true, true]) := by
  have heq : polyOfBits [true, true] = X + 1 := by
    simp [polyOfBits_cons, polyOfBits_nil, bitEquiv_symm_true, add_comm]
  have hirr : Irreducible (polyOfBits [true, true]) := by
    rw [heq, ← C_1, ← CharTwo.sub_eq_add]
    exact irreducible_X_sub_C _
  refine ⟨hirr, ?_⟩
  let f := polyOfBits [true, true]
  let : Fact (Irreducible f) := ⟨hirr⟩
  let E := AdjoinRoot f
  have : CharP E 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) E).injective 2
  have hb : AdjoinRoot.root f = 1 := by
    have h : aeval (AdjoinRoot.root f) f = 0 := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    simpa only [f, heq, map_add, aeval_X, map_one, CharTwo.add_eq_zero] using h
  have hd : Module.finrank (ZMod 2) E = 1 :=
    (AdjoinRoot.powerBasis hirr.ne_zero).finrank.trans
      ((AdjoinRoot.powerBasis_dim _).trans (by change f.natDegree = 1; simp [f, heq]))
  change Algebra.trace (ZMod 2) E (AdjoinRoot.root f) = 1 ∧
    Algebra.trace (ZMod 2) E (AdjoinRoot.root f)⁻¹ = 1
  rw [hb, inv_one, ← map_one (algebraMap (ZMod 2) E), Algebra.trace_algebraMap, hd, one_nsmul]
  exact ⟨rfl, rfl⟩

private theorem reciprocalTransformBits_iterate_spec (e : ℕ) :
    ∃ p, reciprocalTransformBits^[e] [true, true] = p ++ [true] ∧
      hasUnitRootTraces (polyOfBits (p ++ [true])) := by
  induction e with
  | zero => exact ⟨[true], rfl, hasUnitRootTraces_base⟩
  | succ e ih =>
    obtain ⟨p, hp, ht⟩ := ih
    obtain ⟨q, hq⟩ := reciprocalTransformBits_append_true p
    refine ⟨q, ?_, hq ▸ hasUnitRootTraces_reciprocalTransformBits p ht⟩
    rw [Function.iterate_succ_apply', hp, hq]

/-- Iterate the binary reciprocal transform starting at `X + 1`.
On a positive power of two, the requested degree equals the final degree. -/
def binaryPowerOfTwoIrreducibleBits (d : ℕ) : List Bool :=
  reciprocalTransformBits^[Nat.log 2 d] [true, true]

private theorem length_iterate_reciprocalTransformBits (e : ℕ) :
    (reciprocalTransformBits^[e] [true, true]).length = 2 ^ e + 1 := by
  induction e with
  | zero => rfl
  | succ e ih =>
    rw [Function.iterate_succ_apply']
    have hne : (reciprocalTransformBits^[e] [true, true]) ≠ [] := by
      intro hz
      rw [hz] at ih
      simp at ih
    rw [length_reciprocalTransformBits hne, ih, Nat.add_sub_cancel, pow_succ]
    omega

/-- Iterating the binary reciprocal transform from `X + 1` produces a monic irreducible
polynomial of each power-of-two degree ([Ugolini2012], Theorem 1.2 and the type-A iteration).
This is the degree and irreducibility conclusion for this initial polynomial, not the
general theorem about starting polynomials or the self-reciprocity conclusion. -/
theorem binaryPowerOfTwoIrreducibleBits_spec (e : ℕ) :
    let f := polyOfBits (binaryPowerOfTwoIrreducibleBits (2 ^ e))
    f.Monic ∧ f.natDegree = 2 ^ e ∧ Irreducible f := by
  obtain ⟨p, hp, hi, -⟩ := reciprocalTransformBits_iterate_spec e
  have hl := length_iterate_reciprocalTransformBits e
  rw [hp, List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hl
  dsimp only
  rw [binaryPowerOfTwoIrreducibleBits, Nat.log_pow (by decide : 1 < 2), hp]
  exact ⟨monic_polyOfBits_append_true p, (natDegree_polyOfBits_append_true p).trans hl, hi⟩

open ComputableInPolyTime in
private theorem computableInPolyTime_reciprocalHornerStep :
    ComputableInPolyTime (fun x : List Bool × Bool => reciprocalHornerStep x.2 x.1)
      (encProd encBits encBool) encBits := by
  have hp := fst encBits encBool
  have hb := snd encBits encBool
  have hj := (unary_div_const 2).comp (unary_add' (length_bits.comp hp) (const 1))
  have hz := (bitsReplicate false).comp hj
  have hd := bitsZipWithInput xor (bitsAppend hp (const [false, false]))
    (bitsAppend (const [false, false]) hp)
  refine (ite' (bitsIsEmpty.comp hp) (bitsCons hb (const []))
    (bitsZipWithInput xor hd (bitsAppend hz (bitsCons hb hz)))).of_enc_eq ?_
  rintro ⟨p, b⟩
  cases p <;> simp [reciprocalHornerStep, Function.comp_def, List.append_assoc]

open ComputableInPolyTime in
private theorem computableInPolyTime_reciprocalTransformBits :
    ComputableInPolyTime reciprocalTransformBits encBits encBits := by
  refine (foldl_of_bounded_growth (step := fun p b => reciprocalHornerStep b p) (growth := 2)
    bitsReverse (const [])
    computableInPolyTime_reciprocalHornerStep ?_).of_enc_eq ?_
  · intro p b
    cases p with
    | nil => simp [reciprocalHornerStep]
    | cons c cs =>
      simp only [encBits_apply, reciprocalHornerStep, List.length_zipWith, List.length_append,
        List.length_cons, List.length_nil]
      omega
  · intro p
    rw [reciprocalTransformBits, List.foldl_reverse]

open ComputableInPolyTime in
/-- Polynomial-time construction on a deterministic multitape machine, charging the requested
degree in unary. The `i`-th intermediate coefficient word has length `2 ^ i + 1`. -/
@[fun_prop]
theorem computableInPolyTime_binaryPowerOfTwoIrreducibleBits :
    ComputableInPolyTime binaryPowerOfTwoIrreducibleBits encUnary encBits := by
  refine iterate unary_log_two (const [true, true]) computableInPolyTime_reciprocalTransformBits
    (bound := fun d => d + 2) (PolyBounded.of_forall_le 2 1 (by
      intro d
      simp only [encUnary_apply, List.length_replicate, pow_one]
      omega)) ?_
  intro d i hi
  rw [encBits_apply, length_iterate_reciprocalTransformBits]
  by_cases hd : d = 0
  · subst d
    simp only [Nat.log_zero_right, Nat.le_zero] at hi
    simp [hi]
  · have h := (Nat.pow_le_pow_right (by decide : 0 < 2) hi).trans (Nat.pow_log_le_self 2 hd)
    omega

private example : binaryPowerOfTwoIrreducibleBits 4 = [true, true, true, true, true] := by decide

private example : binaryPowerOfTwoIrreducibleBits 0 = [true, true] := by decide

end Cslib
