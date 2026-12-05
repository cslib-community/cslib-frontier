/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.DiffieHellman
public import CslibFrontier.Crypto.Computational.DiscreteLog.Interpolation
public import CslibFrontier.Crypto.Protocols.ObliviousPolyEval
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.PairCapture
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Probability.PMF.Bind

/-!
# Word-Level Naor–Pinkas Oblivious Polynomial Evaluation (OPE)

This module defines word-level algorithms, uniform strict-PPT / polynomial-time certificates,
algebraic bridges to `Cslib.Crypto.Protocols.ObliviousPolyEval`, and end-to-end completeness for
Naor–Pinkas oblivious polynomial evaluation (STOC 1999; *SIAM Journal on Computing*, 2006) over
`ZMod (F.order d)` for a `PrimeOrderGroupFamily` `F`, in two complementary layers:

1. **Scalar OT-hybrid Naor–Pinkas OPE (chaff-pair 1-out-of-2 batch OT model):**
   * Polynomial representation `opePolyOfList` and forward left-fold evaluation `opePolyEvalNat`,
     bridging directly to `Shamir.Polynomial.tailPolynomial`, `Shamir.Polynomial.sharingPolynomial`,
     and `Protocols.ObliviousPolyEval.{evalPoint, maskedCurve}`.
   * Receiver query preparation (`opeSampleCurve`, `opeBuildChaffPairs`, `opeReceiverPrepare`):
     hides `α` as the constant term of a degree-`k` curve `S`, embeds each evaluation `S(xᵢ)` with a
     random chaff point `uᵢ` at a random bit `bᵢ` across `m` rows `pts`.
   * Sender masking and evaluation (`opeSampleMask`, `opeSenderEvalPairs`, `opeSenderRespond`):
     draws `dR` mask tail coefficients via `F.sampleExp n d` and evaluates `Q(xᵢ, y) = R(xᵢ) + P(y)`
     on both entries of every row.
   * Ideal 1-out-of-2 batch OT selection (`opeSelectOT`) and receiver Lagrange reconstruction at `0`
     (`opeInterpolateZeroNat`, `opeReceiverReconstruct`), reusing
     `PrimeOrderGroupFamily.lagrangeWeightNat`.
   * Keyless strict-PPT OT-hybrid sender-privacy simulator (`opeSimEvalView`).
   * Exact completeness (`ope_complete`, `ope_otHybrid_complete`) recovering `P.eval α`.

2. **Plain-model exponent-domain Naor–Pinkas OPE (`P(α) • g ∈ F.Carrier d` via parallel DDH-OT):**
   * Parallel 1-out-of-2 ElGamal/DDH-OT over a shared sender base `u = a • g`
     (`opeWordSub`, `opeExpReceiverKeys`, `opeExpEncryptBranch`, `opeExpDecryptBranch`,
     `opeExpSenderReply`, `opeExpDecryptSelected`, `opeExpReceiverReconstruct`), reconstructing
     `P(α) • g` via `PrimeOrderGroupFamily.lagrangeCombine`.
   * Keyless strict-PPT plain-model sender-privacy simulator (`opeExpSimCiphertexts`), taking only
     the encoded target group element `F.encode d (P(α) • g)`.
   * Exact exponent-domain completeness (`opeExp_complete`).

## Main definitions

* `Cslib.Crypto.ObliviousPolyEval.opePolyOfList`, `Cslib.Crypto.ObliviousPolyEval.opePolyEvalNat`,
  `Cslib.Crypto.ObliviousPolyEval.opeEvalPointNat`,
  `Cslib.Crypto.ObliviousPolyEval.opeInterpolateZeroNat`: polynomial evaluation and Lagrange
  interpolation at `0` modulo `q`.
* `Cslib.Crypto.ObliviousPolyEval.opeBuildChaffPairs`,
  `Cslib.Crypto.ObliviousPolyEval.opeReceiverPrepare`,
  `Cslib.Crypto.ObliviousPolyEval.opeSenderEvalPairs`,
  `Cslib.Crypto.ObliviousPolyEval.opeSenderRespond`,
  `Cslib.Crypto.ObliviousPolyEval.opeSelectOT`,
  `Cslib.Crypto.ObliviousPolyEval.opeReceiverReconstruct`,
  `Cslib.Crypto.ObliviousPolyEval.opeSimEvalView`: scalar OT-hybrid OPE party algorithms and
  keyless PPT simulator.
* `Cslib.Crypto.ObliviousPolyEval.OPEExpOTCiphertext`,
  `Cslib.Crypto.ObliviousPolyEval.OPEExpOTPair`,
  `Cslib.Crypto.ObliviousPolyEval.opeWordSub`,
  `Cslib.Crypto.ObliviousPolyEval.opeExpReceiverKeys`,
  `Cslib.Crypto.ObliviousPolyEval.opeExpEncryptBranch`,
  `Cslib.Crypto.ObliviousPolyEval.opeExpDecryptBranch`,
  `Cslib.Crypto.ObliviousPolyEval.opeExpSenderReply`,
  `Cslib.Crypto.ObliviousPolyEval.opeExpDecryptSelected`,
  `Cslib.Crypto.ObliviousPolyEval.opeExpReceiverReconstruct`,
  `Cslib.Crypto.ObliviousPolyEval.opeExpSimCiphertexts`: plain-model exponent-domain OPE
  algorithms and keyless PPT simulator.

## Main results

* `Cslib.Crypto.ObliviousPolyEval.opePolyEvalNat_cast_eq`,
  `Cslib.Crypto.ObliviousPolyEval.opePolyOfList_cons_eq_sharingPolynomial`,
  `Cslib.Crypto.ObliviousPolyEval.opeEvalPointNat_cast_eq`,
  `Cslib.Crypto.ObliviousPolyEval.opeInterpolateZeroNat_cast_eq_eval_zero`: algebraic bridges to
  `Shamir.Polynomial` and `Protocols.ObliviousPolyEval`.
* `Cslib.Crypto.ObliviousPolyEval.computableInPolyTime_opePolyEvalNat`,
  `Cslib.Crypto.ObliviousPolyEval.computableInPolyTime_opeEvalPointNat`,
  `Cslib.Crypto.ObliviousPolyEval.computableInPolyTime_opeInterpolateZeroNat`,
  `Cslib.Crypto.ObliviousPolyEval.computableInPolyTime_opeBuildChaffPairs`,
  `Cslib.Crypto.ObliviousPolyEval.isPPTOn_opeReceiverPrepare`,
  `Cslib.Crypto.ObliviousPolyEval.computableInPolyTime_opeSenderEvalPairs`,
  `Cslib.Crypto.ObliviousPolyEval.isPPTOn_opeSenderRespond`,
  `Cslib.Crypto.ObliviousPolyEval.computableInPolyTime_opeSelectOT`,
  `Cslib.Crypto.ObliviousPolyEval.isPPTOn_opeSimEvalView`,
  `Cslib.Crypto.ObliviousPolyEval.computableInPolyTime_opeExpReceiverKeys`,
  `Cslib.Crypto.ObliviousPolyEval.isPPTOn_opeExpSenderReply`,
  `Cslib.Crypto.ObliviousPolyEval.computableInPolyTime_opeExpDecryptSelected`,
  `Cslib.Crypto.ObliviousPolyEval.isPPTOn_opeExpSimCiphertexts`: uniform polynomial-time and
  strict-PPT witnesses.
* `Cslib.Crypto.ObliviousPolyEval.ope_complete`,
  `Cslib.Crypto.ObliviousPolyEval.ope_otHybrid_complete`,
  `Cslib.Crypto.ObliviousPolyEval.opeExp_complete`: scalar and exponent-domain OPE completeness.
-/

public section

namespace Cslib.Crypto.ObliviousPolyEval

open Cslib.Probability Cslib.Crypto.Protocols.SecretSharing
  Cslib.Crypto.Protocols.ObliviousPolyEval Turing.MultiTapeTM Polynomial

/-! ### Polynomial representation, evaluation, and Lagrange interpolation modulo `q` -/

/-- Interpret a coefficient list `[c₀, c₁, …, c_d]` as the polynomial
`∑ i, c_i * X^i` over `ZMod q`. -/
@[expose] noncomputable def opePolyOfList (q : ℕ) : List ℕ → (ZMod q)[X]
  | [] => 0
  | c :: cs => Polynomial.C (c : ZMod q) + Polynomial.X * opePolyOfList q cs

/-- Coefficient formula for `opePolyOfList`. -/
theorem opePolyOfList_coeff (q : ℕ) (coeffs : List ℕ) (i : ℕ) :
    (opePolyOfList q coeffs).coeff i =
      if h : i < coeffs.length then (coeffs[i] : ZMod q) else 0 := by
  induction coeffs generalizing i with
  | nil => simp [opePolyOfList]
  | cons c cs ih =>
    cases i with
    | zero => simp [opePolyOfList]
    | succ k => simp [opePolyOfList, ih]

/-- Degree bound for `opePolyOfList`: `natDegree ≤ coeffs.length - 1`. -/
theorem natDegree_opePolyOfList_le (q : ℕ) (coeffs : List ℕ) :
    (opePolyOfList q coeffs).natDegree ≤ coeffs.length - 1 := by
  cases coeffs with
  | nil => simp [opePolyOfList]
  | cons c cs =>
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
    rw [opePolyOfList_coeff, dite_eq_right_iff.mpr (by intro h; simp at hi h; omega)]

/-- Bridge from `opePolyOfList q (a :: v)` to `Shamir.Polynomial.sharingPolynomial` and
`Shamir.Polynomial.tailPolynomial`. -/
theorem opePolyOfList_cons_eq_sharingPolynomial (q : ℕ) [Fact q.Prime] (a : ℕ) (v : List ℕ) :
    opePolyOfList q (a :: v) =
      Shamir.Polynomial.sharingPolynomial (a : ZMod q)
        (Shamir.Polynomial.tailPolynomial v.length fun i => (v[i] : ZMod q)) := by
  ext i
  cases i with
  | zero =>
    simp [opePolyOfList_coeff, Shamir.Polynomial.sharingPolynomial]
  | succ k =>
    rw [opePolyOfList_coeff, Shamir.Polynomial.sharingPolynomial, Polynomial.coeff_add,
      Polynomial.coeff_C_succ, zero_add, Polynomial.coeff_X_mul]
    by_cases hk : k < v.length
    · simp only [List.length_cons, Nat.add_lt_add_iff_right, hk, ↓reduceDIte,
        List.getElem_cons_succ]
      simpa using (Shamir.Polynomial.tailPolynomial_coeff v.length
        (fun j : Fin v.length => (v[j] : ZMod q)) ⟨k, hk⟩).symm
    · have hdeg : (Shamir.Polynomial.tailPolynomial v.length
          fun j : Fin v.length => (v[j] : ZMod q)).degree < (k : WithBot ℕ) :=
        (Shamir.Polynomial.tailPolynomial_degree_lt v.length _).trans_le
          (WithBot.coe_le_coe.mpr (Nat.le_of_not_lt hk))
      simp only [List.length_cons, Nat.add_lt_add_iff_right, hk, ↓reduceDIte]
      exact (Polynomial.coeff_eq_zero_of_degree_lt hdeg).symm

/-- Zero-constant-term specialization: `opePolyOfList q (0 :: r)` equals
`X * tailPolynomial r.length (fun i => r[i])`. -/
theorem opePolyOfList_zero_cons_eq (q : ℕ) [Fact q.Prime] (r : List ℕ) :
    opePolyOfList q (0 :: r) =
      Polynomial.X * Shamir.Polynomial.tailPolynomial r.length fun i => (r[i] : ZMod q) := by
  rw [opePolyOfList_cons_eq_sharingPolynomial, Shamir.Polynomial.sharingPolynomial]
  simp

/-- Evaluate a coefficient list `[c₀, c₁, …, c_d]` at `x` modulo `q` via a single forward left
fold maintaining `(acc, x^i mod q)`. -/
@[expose] def opePolyEvalNat (q : ℕ) (coeffs : List ℕ) (x : ℕ) : ℕ :=
  (coeffs.foldl (fun st c => ((st.1 + c * st.2) % q, (st.2 * x) % q)) (0, 1 % q)).1

private theorem opePolyEvalStep_foldl_cast (q : ℕ) (coeffs : List ℕ) (x acc pow : ℕ) :
    (((coeffs.foldl (fun st c => ((st.1 + c * st.2) % q, (st.2 * x) % q)) (acc, pow)).1 : ℕ) :
      ZMod q) =
      (acc : ZMod q) + (pow : ZMod q) * (opePolyOfList q coeffs).eval (x : ZMod q) := by
  induction coeffs generalizing acc pow with
  | nil => simp [opePolyOfList]
  | cons c cs ih =>
    rw [List.foldl_cons, ih]
    simp only [opePolyOfList, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul,
      Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]
    ring

/-- Modulo `q`, `opePolyEvalNat q coeffs x` equals `(opePolyOfList q coeffs).eval (x : ZMod q)`. -/
theorem opePolyEvalNat_cast_eq (q : ℕ) (coeffs : List ℕ) (x : ℕ) :
    ((opePolyEvalNat q coeffs x : ℕ) : ZMod q) = (opePolyOfList q coeffs).eval (x : ZMod q) := by
  rw [opePolyEvalNat, opePolyEvalStep_foldl_cast]
  simp [ZMod.natCast_mod]

/-- When `0 < q`, `opePolyEvalNat q coeffs x < q`. -/
theorem opePolyEvalNat_lt {q : ℕ} (hq : 0 < q) (coeffs : List ℕ) (x : ℕ) :
    opePolyEvalNat q coeffs x < q := by
  unfold opePolyEvalNat
  have h : ∀ (acc pow : ℕ), acc < q →
      (coeffs.foldl (fun st c => ((st.1 + c * st.2) % q, (st.2 * x) % q)) (acc, pow)).1 < q := by
    induction coeffs with
    | nil => intro acc _ hacc; exact hacc
    | cons c cs ih =>
      intro acc pow _
      rw [List.foldl_cons]
      exact ih _ _ (Nat.mod_lt _ hq)
  exact h 0 (1 % q) hq

/-- `opePolyEvalNat` modulo `F.order d` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_opePolyEvalNat {F : PrimeOrderGroupFamily} {α : Type}
    {enc : α ↪ List Bool} {d : α → F.Desc} {coeffs : α → List ℕ} {x : α → ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hcoeffs : ComputableInPolyTime coeffs enc (encList encNat))
    (hx : ComputableInPolyTime x enc encNat) :
    ComputableInPolyTime (fun a => opePolyEvalNat (F.order (d a)) (coeffs a) (x a)) enc encNat := by
  have hq : ComputableInPolyTime (fun a => F.order (d a)) enc encNat :=
    F.computableInPolyTime_order.comp hd
  let E := encProd (encProd (encProd encNat encNat) (encProd encNat encNat)) encNat
  let step : (ℕ × ℕ) → (ℕ × ℕ) → ℕ → (ℕ × ℕ) :=
    fun par st c => ((st.1 + c * st.2) % par.1, (st.2 * par.2) % par.1)
  have hstep : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ => step p.1.1 p.1.2 p.2)
      E (encProd encNat encNat) := by
    dsimp only [step]
    refine (ComputableInPolyTime.binary_mod' ?_ (by fun_prop)).prod
      (ComputableInPolyTime.binary_mod' ?_ (by fun_prop)) <;> fun_prop
  have hfold : ComputableInPolyTime
      (fun a => (coeffs a).foldl (step (F.order (d a), x a)) (0, 1 % F.order (d a)))
      enc (encProd encNat encNat) := by
    refine ComputableInPolyTime.foldlWith_inv (encA := encNat) (encB := encProd encNat encNat)
      (encL := encList encNat) (encP := encProd encNat encNat) (step := step)
      (hq.prod hx) hcoeffs
      ((ComputableInPolyTime.const 0).prod (ComputableInPolyTime.binary_mod' (.const 1) hq))
      hstep (fun a st => st.1 ≤ F.order (d a) ∧ st.2 ≤ F.order (d a))
      (fun a => ⟨Nat.zero_le _,
        (Nat.mod_le _ _).trans (Nat.le_of_lt (F.prime_order (d a)).one_lt)⟩)
      (fun a _ _ _ _ => ⟨(Nat.mod_lt _ (F.prime_order (d a)).pos).le,
        (Nat.mod_lt _ (F.prime_order (d a)).pos).le⟩)
      (size := fun a => 3 * (encNat (F.order (d a))).length + 2)
      (by
        obtain ⟨p, hp, hlen⟩ := hq.polyBounded_length
        exact ⟨fun n => 3 * p n + 2, by fun_prop, fun a => by
          have hl := hlen a; dsimp only at hl ⊢; omega⟩)
      fun a st ⟨h1, h2⟩ => by
        rw [length_encProd]
        have hl1 := length_encNat_mono h1
        have hl2 := length_encNat_mono h2
        omega
  exact (ComputableInPolyTime.fst encNat encNat).comp hfold

/-- Word-level bivariate evaluation `Q(x, y) = R(x) + P(y) mod q` with `R(X) = X * tail(rTail)`. -/
@[expose] def opeEvalPointNat (q : ℕ) (pCoeffs rTail : List ℕ) (x y : ℕ) : ℕ :=
  (opePolyEvalNat q (0 :: rTail) x + opePolyEvalNat q pCoeffs y) % q

/-- Modulo `q`, `opeEvalPointNat` matches `Protocols.ObliviousPolyEval.evalPoint`. -/
theorem opeEvalPointNat_cast_eq (q : ℕ) (pCoeffs rTail : List ℕ) (x y : ℕ) :
    ((opeEvalPointNat q pCoeffs rTail x y : ℕ) : ZMod q) =
      evalPoint (opePolyOfList q pCoeffs) (opePolyOfList q (0 :: rTail)) (x : ZMod q)
        (y : ZMod q) := by
  simp only [opeEvalPointNat, evalPoint, ZMod.natCast_mod, Nat.cast_add, opePolyEvalNat_cast_eq]

/-- `opeEvalPointNat` modulo `F.order d` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_opeEvalPointNat {F : PrimeOrderGroupFamily} {α : Type}
    {enc : α ↪ List Bool} {d : α → F.Desc} {pCoeffs rTail : α → List ℕ} {x y : α → ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hP : ComputableInPolyTime pCoeffs enc (encList encNat))
    (hR : ComputableInPolyTime rTail enc (encList encNat))
    (hx : ComputableInPolyTime x enc encNat) (hy : ComputableInPolyTime y enc encNat) :
    ComputableInPolyTime
      (fun a => opeEvalPointNat (F.order (d a)) (pCoeffs a) (rTail a) (x a) (y a)) enc encNat := by
  unfold opeEvalPointNat
  have h0R : ComputableInPolyTime (fun a => (0 : ℕ) :: rTail a) enc (encList encNat) :=
    (ComputableInPolyTime.cons encNat).comp ((ComputableInPolyTime.const 0).prod hR)
  have h1 := computableInPolyTime_opePolyEvalNat hd h0R hx
  have h2 := computableInPolyTime_opePolyEvalNat hd hP hy
  exact ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_add' h1 h2)
    (F.computableInPolyTime_order.comp hd)

/-- Word-level Lagrange interpolation at `0` modulo `q`, reusing
`PrimeOrderGroupFamily.lagrangeWeightNat`. -/
@[expose] def opeInterpolateZeroNat (q : ℕ) (pts vals : List ℕ) : ℕ :=
  (pts.zip vals).foldl
    (fun acc p => (acc + PrimeOrderGroupFamily.lagrangeWeightNat q pts p.1 0 * p.2) % q) 0

private theorem foldl_opeInterpolate_cast (q : ℕ) (pts : List ℕ)
    (pairs : List (ℕ × ℕ)) (acc : ℕ) :
    (((pairs.foldl
        (fun acc p => (acc + PrimeOrderGroupFamily.lagrangeWeightNat q pts p.1 0 * p.2) % q)
        acc : ℕ) : ZMod q)) =
      (acc : ZMod q) + (pairs.map fun p =>
        (PrimeOrderGroupFamily.lagrangeWeightNat q pts p.1 0 : ZMod q) * (p.2 : ZMod q)).sum := by
  induction pairs generalizing acc with
  | nil => simp
  | cons p ps ih =>
    rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]
    simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul]
    ring

/-- Modulo a prime `q`, `opeInterpolateZeroNat q pts vals` recovers `f.eval 0` whenever `pts` has
distinct residues modulo `q`, `f.degree < pts.length`, and `vals` matches `f.eval` on `pts`. -/
theorem opeInterpolateZeroNat_cast_eq_eval_zero {q : ℕ} [Fact q.Prime] {pts vals : List ℕ}
    (hpts : (pts.map (Nat.cast : ℕ → ZMod q)).Nodup) (hlen : vals.length = pts.length)
    {f : (ZMod q)[X]} (hf : f.degree < pts.length)
    (hvals : ∀ (i : ℕ) (hi : i < pts.length),
      (vals[i]'(by omega) : ZMod q) = f.eval (pts[i] : ZMod q)) :
    ((opeInterpolateZeroNat q pts vals : ℕ) : ZMod q) = f.eval 0 := by
  rw [opeInterpolateZeroNat, foldl_opeInterpolate_cast, Nat.cast_zero, zero_add]
  have hmap : (pts.zip vals).map (fun p =>
      (PrimeOrderGroupFamily.lagrangeWeightNat q pts p.1 0 : ZMod q) * (p.2 : ZMod q)) =
      pts.map (fun j =>
        (PrimeOrderGroupFamily.lagrangeWeightNat q pts j 0 : ZMod q) * f.eval (j : ZMod q)) := by
    refine List.ext_getElem (by simp [hlen]) fun i hi₁ hi₂ => ?_
    simp only [List.getElem_map, List.getElem_zip]
    rw [hvals i (by simpa using hi₂)]
  rw [hmap]
  simpa only [Nat.cast_zero] using
    (PrimeOrderGroupFamily.eval_eq_sum_lagrangeWeightNat_mul_eval hpts hf 0).symm

/-- When `0 < q`, `opeInterpolateZeroNat q pts vals < q`. -/
theorem opeInterpolateZeroNat_lt {q : ℕ} (hq : 0 < q) (pts vals : List ℕ) :
    opeInterpolateZeroNat q pts vals < q := by
  unfold opeInterpolateZeroNat
  have h : ∀ (l : List (ℕ × ℕ)) (acc : ℕ), acc < q →
      (l.foldl (fun acc p =>
        (acc + PrimeOrderGroupFamily.lagrangeWeightNat q pts p.1 0 * p.2) % q) acc) < q := by
    intro l
    induction l with
    | nil => intro acc hacc; exact hacc
    | cons p ps ih =>
      intro acc _
      rw [List.foldl_cons]
      exact ih _ (Nat.mod_lt _ hq)
  exact h (pts.zip vals) 0 hq

/-- `opeInterpolateZeroNat` modulo `F.order d` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_opeInterpolateZeroNat {F : PrimeOrderGroupFamily} {α : Type}
    {enc : α ↪ List Bool} {d : α → F.Desc} {pts vals : α → List ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hpts : ComputableInPolyTime pts enc (encList encNat))
    (hvals : ComputableInPolyTime vals enc (encList encNat)) :
    ComputableInPolyTime
      (fun a => opeInterpolateZeroNat (F.order (d a)) (pts a) (vals a)) enc encNat := by
  unfold opeInterpolateZeroNat
  have hzip : ComputableInPolyTime (fun a => (pts a).zip (vals a)) enc
      (encList (encProd encNat encNat)) :=
    (ComputableInPolyTime.zip encNat encNat).comp (hpts.prod hvals)
  have hq : ComputableInPolyTime (fun a => F.order (d a)) enc encNat :=
    F.computableInPolyTime_order.comp hd
  let E := encProd (encProd (encProd F.encDesc (encList encNat)) encNat) (encProd encNat encNat)
  let step : (F.Desc × List ℕ) → ℕ → (ℕ × ℕ) → ℕ :=
    fun par acc p =>
      (acc + PrimeOrderGroupFamily.lagrangeWeightNat (F.order par.1) par.2 p.1 0 * p.2) %
        F.order par.1
  have hstep : ComputableInPolyTime
      (fun p : ((F.Desc × List ℕ) × ℕ) × (ℕ × ℕ) => step p.1.1 p.1.2 p.2) E encNat := by
    dsimp only [step]
    have hq' : ComputableInPolyTime
        (fun p : ((F.Desc × List ℕ) × ℕ) × (ℕ × ℕ) => F.order p.1.1.1) E encNat :=
      F.computableInPolyTime_order.comp (by fun_prop)
    have hw : ComputableInPolyTime
        (fun p : ((F.Desc × List ℕ) × ℕ) × (ℕ × ℕ) =>
          PrimeOrderGroupFamily.lagrangeWeightNat (F.order p.1.1.1) p.1.1.2 p.2.1 0) E encNat :=
      PrimeOrderGroupFamily.computableInPolyTime_lagrangeWeightNat (F := F)
        (by fun_prop) (by fun_prop) (by fun_prop) (.const 0)
    exact ComputableInPolyTime.binary_mod'
      (ComputableInPolyTime.binary_add' (by fun_prop)
        (ComputableInPolyTime.binary_mul' hw (by fun_prop))) hq'
  exact ComputableInPolyTime.foldlWith_nat_le (step := step) (hd.prod hpts) hzip (.const 0) hq
    hstep (fun _ => Nat.zero_le _) fun a _ _ _ _ => (Nat.mod_lt _ (F.prime_order (d a)).pos).le

/-! ### Scalar OT-hybrid Naor–Pinkas OPE algorithms and PPT certificates -/

/-- Sample `k` hiding-curve tail coefficients modulo `F.order d` using `F.sampleExp`. -/
@[expose] noncomputable def opeSampleCurve (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (k : ℕ) : ProbComp (List ℕ) :=
  OracleComp.replicate k (F.sampleExp n d)

/-- Sample `dR` masking-polynomial tail coefficients modulo `F.order d` using `F.sampleExp`. -/
@[expose] noncomputable def opeSampleMask (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (dR : ℕ) : ProbComp (List ℕ) :=
  OracleComp.replicate dR (F.sampleExp n d)

/-- Canonical encoding for a list of natural-number pairs (chaff or evaluation pairs). -/
abbrev encOPENatPairs : List (ℕ × ℕ) ↪ List Bool := encList (encProd encNat encNat)

/-- Build the receiver's `m` chaff pairs `(y_{i,0}, y_{i,1})`: row `i` puts `S(xᵢ)` at slot `bᵢ`
and `chaff[i] % q` at slot `¬bᵢ`. -/
@[expose] def opeBuildChaffPairs (q : ℕ) (α : ℕ) (sTail pts chaff : List ℕ)
    (bits : List Bool) : List (ℕ × ℕ) :=
  (pts.zip (chaff.zip bits)).map fun (x, c, b) =>
    let yReal := opePolyEvalNat q (α :: sTail) x
    let yChaff := c % q
    if b then (yChaff, yReal) else (yReal, yChaff)

/-- `opeBuildChaffPairs` modulo `F.order d` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_opeBuildChaffPairs {F : PrimeOrderGroupFamily} {α : Type}
    {enc : α ↪ List Bool} {d : α → F.Desc} {sec : α → ℕ}
    {sTail pts chaff : α → List ℕ} {bits : α → List Bool}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hsec : ComputableInPolyTime sec enc encNat)
    (hsTail : ComputableInPolyTime sTail enc (encList encNat))
    (hpts : ComputableInPolyTime pts enc (encList encNat))
    (hchaff : ComputableInPolyTime chaff enc (encList encNat))
    (hbits : ComputableInPolyTime bits enc (encList encBool)) :
    ComputableInPolyTime
      (fun a => opeBuildChaffPairs (F.order (d a)) (sec a) (sTail a) (pts a) (chaff a) (bits a))
      enc encOPENatPairs := by
  unfold opeBuildChaffPairs
  have hrows : ComputableInPolyTime
      (fun a => (pts a).zip ((chaff a).zip (bits a))) enc
      (encList (encProd encNat (encProd encNat encBool))) :=
    (ComputableInPolyTime.zip encNat (encProd encNat encBool)).comp
      (hpts.prod ((ComputableInPolyTime.zip encNat encBool).comp (hchaff.prod hbits)))
  have hS : ComputableInPolyTime (fun a => sec a :: sTail a) enc (encList encNat) :=
    (ComputableInPolyTime.cons encNat).comp (hsec.prod hsTail)
  let E := encProd enc (encProd encNat (encProd encNat encBool))
  refine ComputableInPolyTime.mapWithInput hrows ?_
  have hd' : ComputableInPolyTime (fun p : α × (ℕ × (ℕ × Bool)) => d p.1) E F.encDesc :=
    hd.comp (by fun_prop)
  have hS' : ComputableInPolyTime (fun p : α × (ℕ × (ℕ × Bool)) => sec p.1 :: sTail p.1) E
      (encList encNat) := hS.comp (by fun_prop)
  have hReal : ComputableInPolyTime
      (fun p : α × (ℕ × (ℕ × Bool)) => opePolyEvalNat (F.order (d p.1)) (sec p.1 :: sTail p.1)
        p.2.1) E encNat :=
    computableInPolyTime_opePolyEvalNat hd' hS' (by fun_prop)
  have hChaff : ComputableInPolyTime
      (fun p : α × (ℕ × (ℕ × Bool)) => p.2.2.1 % F.order (d p.1)) E encNat :=
    ComputableInPolyTime.binary_mod' (by fun_prop) (F.computableInPolyTime_order.comp hd')
  have hb : ComputableInPolyTime (fun p : α × (ℕ × (ℕ × Bool)) => p.2.2.2) E encBool := by fun_prop
  exact (ComputableInPolyTime.ite' hb (hChaff.prod hReal) (hReal.prod hChaff)).of_enc_eq
    fun ⟨_, _, _, _⟩ => rfl

/-- Input record for `opeReceiverPrepare`. -/
structure OPEReceiverPrepIn (F : PrimeOrderGroupFamily) where
  /-- Security parameter (encoded in unary). -/
  secParam : ℕ
  /-- Group description supplying prime modulus `q = F.order desc`. -/
  desc : F.Desc
  /-- Degree `k` of the receiver's hiding curve `S` (encoded in unary). -/
  curveDeg : ℕ
  /-- Secret evaluation point `α`. -/
  secret : ℕ
  /-- Public evaluation x-coordinates `[x₀, …, x_{m-1}]`. -/
  pts : List ℕ

/-- Canonical encoding for `OPEReceiverPrepIn`. -/
enc_structure encOPEReceiverPrepIn (F : PrimeOrderGroupFamily) : OPEReceiverPrepIn F where
  secParam : encUnary,
  desc : F.encDesc,
  curveDeg : encUnary,
  secret : encNat,
  pts : (encList encNat)

/-- Receiver query preparation: sample hiding curve tail `sTail`, chaff values `chaff`, and choice
bits `bits`, returning `(bits, chaffPairs)`. -/
@[expose] noncomputable def opeReceiverPrepare (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (k : ℕ) (α : ℕ) (pts : List ℕ) : ProbComp (List Bool × List (ℕ × ℕ)) := do
  let sTail ← opeSampleCurve F n d k
  let chaff ← OracleComp.replicate pts.length (F.sampleExp n d)
  let bits ← BitString.sampleList pts.length
  return (bits, opeBuildChaffPairs (F.order d) α sTail pts chaff bits)

/-- `opeReceiverPrepare` is uniform strict PPT on `encOPEReceiverPrepIn`. -/
@[program_certificate]
theorem isPPTOn_opeReceiverPrepare (F : PrimeOrderGroupFamily) :
    IsPPTOn (encOPEReceiverPrepIn F) (encProd encBits encOPENatPairs)
      (fun x => opeReceiverPrepare F x.secParam x.desc x.curveDeg x.secret x.pts) := by
  unfold opeReceiverPrepare opeSampleCurve
  have h1 : IsPPTOn (encOPEReceiverPrepIn F) (encList encNat)
      (fun x => OracleComp.replicate x.curveDeg (F.sampleExp x.secParam x.desc)) :=
    (F.isPPTOn_sampleExp (by fun_prop) (by fun_prop)).replicate (by fun_prop)
  let E1 := encProd (encOPEReceiverPrepIn F) (encList encNat)
  have hlen1 : ComputableInPolyTime (fun p : OPEReceiverPrepIn F × List ℕ => p.1.pts.length)
      E1 encUnary := (ComputableInPolyTime.length_list encNat).comp (by fun_prop)
  have h2 : IsPPTOn E1 (encList encNat)
      (fun p => OracleComp.replicate p.1.pts.length (F.sampleExp p.1.secParam p.1.desc)) :=
    (F.isPPTOn_sampleExp (by fun_prop) (by fun_prop)).replicate hlen1
  let E2 := encProd E1 (encList encNat)
  have hlen2 : ComputableInPolyTime
      (fun p : (OPEReceiverPrepIn F × List ℕ) × List ℕ => p.1.1.pts.length) E2 encUnary :=
    (ComputableInPolyTime.length_list encNat).comp (by fun_prop)
  have h3 : IsPPTOn E2 encBits
      (fun p => BitString.sampleList p.1.1.pts.length) := hlen2.sampleList
  let E3 := encProd E2 encBits
  have hbitsList : ComputableInPolyTime
      (fun p : ((OPEReceiverPrepIn F × List ℕ) × List ℕ) × List Bool => p.2)
      E3 (encList encBool) := ComputableInPolyTime.bitsToList.comp (by fun_prop)
  have hbuild : ComputableInPolyTime
      (fun p : ((OPEReceiverPrepIn F × List ℕ) × List ℕ) × List Bool =>
        (p.2, opeBuildChaffPairs (F.order p.1.1.1.desc) p.1.1.1.secret p.1.1.2 p.1.1.1.pts
          p.1.2 p.2))
      E3 (encProd encBits (encList (encProd encNat encNat))) :=
    (by fun_prop : ComputableInPolyTime
        (fun p : ((OPEReceiverPrepIn F × List ℕ) × List ℕ) × List Bool => p.2) E3 encBits).prod
      (computableInPolyTime_opeBuildChaffPairs (by fun_prop) (by fun_prop) (by fun_prop)
        (by fun_prop) (by fun_prop) hbitsList)
  exact (h1.bind_pair (h2.bind_pair (h3.map_with
    (f := fun q b => (b, opeBuildChaffPairs (F.order q.1.1.desc) q.1.1.secret q.1.2 q.1.1.pts
      q.2 b)) hbuild))).congr fun x => by
    simp [map_eq_bind_pure_comp]

/-- Evaluate `Q(xᵢ, y_{i,0})` and `Q(xᵢ, y_{i,1})` across all rows of `pairs`. -/
@[expose] def opeSenderEvalPairs (q : ℕ) (pCoeffs rTail pts : List ℕ)
    (pairs : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (pts.zip pairs).map fun (x, y0, y1) =>
    (opeEvalPointNat q pCoeffs rTail x y0,
     opeEvalPointNat q pCoeffs rTail x y1)

/-- `opeSenderEvalPairs` modulo `F.order d` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_opeSenderEvalPairs {F : PrimeOrderGroupFamily} {α : Type}
    {enc : α ↪ List Bool} {d : α → F.Desc} {pCoeffs rTail pts : α → List ℕ}
    {pairs : α → List (ℕ × ℕ)}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hP : ComputableInPolyTime pCoeffs enc (encList encNat))
    (hR : ComputableInPolyTime rTail enc (encList encNat))
    (hpts : ComputableInPolyTime pts enc (encList encNat))
    (hpairs : ComputableInPolyTime pairs enc encOPENatPairs) :
    ComputableInPolyTime
      (fun a => opeSenderEvalPairs (F.order (d a)) (pCoeffs a) (rTail a) (pts a) (pairs a))
      enc encOPENatPairs := by
  unfold opeSenderEvalPairs
  have hrows : ComputableInPolyTime (fun a => (pts a).zip (pairs a)) enc
      (encList (encProd encNat (encProd encNat encNat))) :=
    (ComputableInPolyTime.zip encNat (encProd encNat encNat)).comp (hpts.prod hpairs)
  refine ComputableInPolyTime.mapWithInput hrows ?_
  have hd' := hd.comp (ComputableInPolyTime.fst enc (encProd encNat (encProd encNat encNat)))
  have hP' := hP.comp (ComputableInPolyTime.fst enc (encProd encNat (encProd encNat encNat)))
  have hR' := hR.comp (ComputableInPolyTime.fst enc (encProd encNat (encProd encNat encNat)))
  have hstep : ComputableInPolyTime
      (fun p : α × (ℕ × (ℕ × ℕ)) =>
        (opeEvalPointNat (F.order (d p.1)) (pCoeffs p.1) (rTail p.1) p.2.1 p.2.2.1,
         opeEvalPointNat (F.order (d p.1)) (pCoeffs p.1) (rTail p.1) p.2.1 p.2.2.2))
      (encProd enc (encProd encNat (encProd encNat encNat))) (encProd encNat encNat) :=
    (computableInPolyTime_opeEvalPointNat hd' hP' hR' (by fun_prop) (by fun_prop)).prod
      (computableInPolyTime_opeEvalPointNat hd' hP' hR' (by fun_prop) (by fun_prop))
  exact hstep.of_enc_eq fun ⟨_, _, _, _⟩ => rfl

/-- Input record for `opeSenderRespond`. -/
structure OPESenderRespIn (F : PrimeOrderGroupFamily) where
  /-- Security parameter (encoded in unary). -/
  secParam : ℕ
  /-- Group description supplying prime modulus `q = F.order desc`. -/
  desc : F.Desc
  /-- Masking polynomial degree `dR` (encoded in unary). -/
  maskDeg : ℕ
  /-- Sender's polynomial coefficients `[p₀, …, p_{dP}]`. -/
  pCoeffs : List ℕ
  /-- Public evaluation x-coordinates. -/
  pts : List ℕ
  /-- Receiver's chaff pairs `(y_{i,0}, y_{i,1})`. -/
  pairs : List (ℕ × ℕ)

/-- Canonical encoding for `OPESenderRespIn`. -/
enc_structure encOPESenderRespIn (F : PrimeOrderGroupFamily) : OPESenderRespIn F where
  secParam : encUnary,
  desc : F.encDesc,
  maskDeg : encUnary,
  pCoeffs : (encList encNat),
  pts : (encList encNat),
  pairs : encOPENatPairs

/-- Sender evaluation response: draw `rTail ← opeSampleMask F n d dR` and evaluate `Q` on every
chaff pair. -/
@[expose] noncomputable def opeSenderRespond (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (dR : ℕ) (pCoeffs pts : List ℕ) (pairs : List (ℕ × ℕ)) : ProbComp (List (ℕ × ℕ)) := do
  let rTail ← opeSampleMask F n d dR
  return opeSenderEvalPairs (F.order d) pCoeffs rTail pts pairs

/-- `opeSenderRespond` is uniform strict PPT on `encOPESenderRespIn`. -/
@[program_certificate]
theorem isPPTOn_opeSenderRespond (F : PrimeOrderGroupFamily) :
    IsPPTOn (encOPESenderRespIn F) encOPENatPairs
      (fun x => opeSenderRespond F x.secParam x.desc x.maskDeg x.pCoeffs x.pts x.pairs) := by
  unfold opeSenderRespond opeSampleMask
  have hmask : IsPPTOn (encOPESenderRespIn F) (encList encNat)
      (fun x => OracleComp.replicate x.maskDeg (F.sampleExp x.secParam x.desc)) :=
    (F.isPPTOn_sampleExp (by fun_prop) (by fun_prop)).replicate (by fun_prop)
  have hpost : ComputableInPolyTime
      (fun p : OPESenderRespIn F × List ℕ =>
        opeSenderEvalPairs (F.order p.1.desc) p.1.pCoeffs p.2 p.1.pts p.1.pairs)
      (encProd (encOPESenderRespIn F) (encList encNat)) encOPENatPairs :=
    computableInPolyTime_opeSenderEvalPairs (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop)
  exact (hmask.map_with
    (f := fun x rTail => opeSenderEvalPairs (F.order x.desc) x.pCoeffs rTail x.pts x.pairs)
    hpost).congr fun x => by
    simp [map_eq_bind_pure_comp]

/-- Ideal 1-out-of-2 batch OT selection: given choice bits `bits` and sender evaluation pairs
`evalPairs`, select `p.2` when `b = true` and `p.1` when `b = false`. -/
@[expose] def opeSelectOT (bits : List Bool) (evalPairs : List (ℕ × ℕ)) : List ℕ :=
  (bits.zip evalPairs).map fun (b, y0, y1) => if b then y1 else y0

/-- `opeSelectOT` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_opeSelectOT {α : Type} {enc : α ↪ List Bool}
    {bits : α → List Bool} {evalPairs : α → List (ℕ × ℕ)}
    (hbits : ComputableInPolyTime bits enc (encList encBool))
    (hpairs : ComputableInPolyTime evalPairs enc encOPENatPairs) :
    ComputableInPolyTime (fun a => opeSelectOT (bits a) (evalPairs a)) enc (encList encNat) := by
  unfold opeSelectOT
  have hzip := (ComputableInPolyTime.zip encBool (encProd encNat encNat)).comp (hbits.prod hpairs)
  have hstep : ComputableInPolyTime
      (fun p : α × (Bool × (ℕ × ℕ)) => if p.2.1 then p.2.2.2 else p.2.2.1)
      (encProd enc (encProd encBool (encProd encNat encNat))) encNat :=
    ComputableInPolyTime.ite' (by fun_prop) (by fun_prop) (by fun_prop)
  exact ComputableInPolyTime.mapWithInput hzip (hstep.of_enc_eq fun ⟨_, _, _, _⟩ => rfl)

/-- Receiver reconstruction of `P(α)` from the OT-selected evaluations via Lagrange interpolation
at `0`. -/
@[expose] def opeReceiverReconstruct (q : ℕ) (pts selected : List ℕ) : ℕ :=
  opeInterpolateZeroNat q pts selected

/-- Input record for the keyless OT-hybrid sender-privacy simulator `opeSimEvalView`. -/
structure OPESimViewIn (F : PrimeOrderGroupFamily) where
  /-- Security parameter (encoded in unary). -/
  secParam : ℕ
  /-- Group description supplying prime modulus `q = F.order desc`. -/
  desc : F.Desc
  /-- Masking polynomial degree `dR` (encoded in unary). -/
  maskDeg : ℕ
  /-- Public evaluation x-coordinates. -/
  pts : List ℕ
  /-- Ideal functionality output `y = P(α) mod q`. -/
  evalVal : ℕ

/-- Canonical encoding for `OPESimViewIn`. -/
enc_structure encOPESimViewIn (F : PrimeOrderGroupFamily) : OPESimViewIn F where
  secParam : encUnary,
  desc : F.encDesc,
  maskDeg : encUnary,
  pts : (encList encNat),
  evalVal : encNat

/-- Keyless strict-PPT simulator for the OT-hybrid receiver evaluation view: samples `dR` random
tail coefficients via `F.sampleExp n d` and evaluates `y + X * tail(uTail)` on `pts`. -/
@[expose] noncomputable def opeSimEvalView (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (dR : ℕ) (pts : List ℕ) (y : ℕ) : ProbComp (List ℕ) := do
  let uTail ← opeSampleMask F n d dR
  return pts.map fun x => opePolyEvalNat (F.order d) (y :: uTail) x

/-- `opeSimEvalView` is uniform strict PPT on `encOPESimViewIn`. -/
@[program_certificate]
theorem isPPTOn_opeSimEvalView (F : PrimeOrderGroupFamily) :
    IsPPTOn (encOPESimViewIn F) (encList encNat)
      (fun x => opeSimEvalView F x.secParam x.desc x.maskDeg x.pts x.evalVal) := by
  unfold opeSimEvalView opeSampleMask
  have hmask : IsPPTOn (encOPESimViewIn F) (encList encNat)
      (fun x => OracleComp.replicate x.maskDeg (F.sampleExp x.secParam x.desc)) :=
    (F.isPPTOn_sampleExp (by fun_prop) (by fun_prop)).replicate (by fun_prop)
  let E := encProd (encOPESimViewIn F) (encList encNat)
  have hmap : ComputableInPolyTime
      (fun p : OPESimViewIn F × List ℕ =>
        p.1.pts.map fun x => opePolyEvalNat (F.order p.1.desc) (p.1.evalVal :: p.2) x)
      E (encList encNat) := by
    refine ComputableInPolyTime.mapWithInput (by fun_prop) ?_
    have hcoeff : ComputableInPolyTime
        (fun q : (OPESimViewIn F × List ℕ) × ℕ => q.1.1.evalVal :: q.1.2)
        (encProd E encNat) (encList encNat) :=
      (ComputableInPolyTime.cons encNat).comp
        ((by fun_prop : ComputableInPolyTime
            (fun q : (OPESimViewIn F × List ℕ) × ℕ => q.1.1.evalVal) (encProd E encNat) encNat).prod
          (by fun_prop))
    exact (computableInPolyTime_opePolyEvalNat (by fun_prop) hcoeff (by fun_prop) :
      ComputableInPolyTime
        (fun q : (OPESimViewIn F × List ℕ) × ℕ =>
          opePolyEvalNat (F.order q.1.1.desc) (q.1.1.evalVal :: q.1.2) q.2)
        (encProd E encNat) encNat)
  exact (hmask.map_with
    (f := fun x uTail =>
      x.pts.map fun pt => opePolyEvalNat (F.order x.desc) (x.evalVal :: uTail) pt)
    hmap).congr fun x => by simp [map_eq_bind_pure_comp]

/-! ### Algebraic correspondence and completeness of scalar OT-hybrid OPE -/

/-- Selecting the receiver's chosen branch from `opeSenderEvalPairs` on `opeBuildChaffPairs`
cancels the chaff and bits identically, yielding pointwise `opeEvalPointNat` along `S(xᵢ)`. -/
theorem opeSelectOT_senderEvalPairs_chaffPairs (q α : ℕ) (pCoeffs rTail sTail pts chaff : List ℕ)
    (bits : List Bool) (hchaff : chaff.length = pts.length) (hbits : bits.length = pts.length) :
    opeSelectOT bits
      (opeSenderEvalPairs q pCoeffs rTail pts (opeBuildChaffPairs q α sTail pts chaff bits)) =
      pts.map fun x => opeEvalPointNat q pCoeffs rTail x (opePolyEvalNat q (α :: sTail) x) := by
  unfold opeSelectOT opeSenderEvalPairs opeBuildChaffPairs
  refine List.ext_getElem (by simp [hchaff, hbits]) fun i hi₁ hi₂ => ?_
  have hi : i < pts.length := by simpa using hi₂
  simp only [List.getElem_map, List.getElem_zip]
  cases bits[i]'(by omega) <;> rfl

/-- **Deterministic completeness of word-level scalar OPE:** whenever `pCoeffs.length ≤ dP + 1`,
`sTail.length ≤ k`, `rTail.length ≤ dR`, `dP * k ≤ dR`, `pts` has distinct residues modulo prime
`q` with `dR + 1 ≤ pts.length`, and `chaff`/`bits` have length `pts.length`, receiver
reconstruction recovers `(opePolyOfList q pCoeffs).eval (α : ZMod q)` modulo `q` (and equals
`opePolyEvalNat q pCoeffs α` as a natural number). -/
theorem ope_complete {q : ℕ} [Fact q.Prime] {dP k dR α : ℕ}
    {pCoeffs rTail sTail pts chaff : List ℕ} {bits : List Bool}
    (hP : pCoeffs.length ≤ dP + 1) (hS : sTail.length ≤ k) (hR : rTail.length ≤ dR)
    (hdeg : dP * k ≤ dR) (hpts : (pts.map (Nat.cast : ℕ → ZMod q)).Nodup)
    (hcard : dR + 1 ≤ pts.length) (hchaff : chaff.length = pts.length)
    (hbits : bits.length = pts.length) :
    opeReceiverReconstruct q pts
      (opeSelectOT bits
        (opeSenderEvalPairs q pCoeffs rTail pts (opeBuildChaffPairs q α sTail pts chaff bits))) =
      opePolyEvalNat q pCoeffs α := by
  have hPdeg : (opePolyOfList q pCoeffs).natDegree ≤ dP :=
    (natDegree_opePolyOfList_le q pCoeffs).trans (by omega)
  have hSdeg : (opePolyOfList q (α :: sTail)).natDegree ≤ k :=
    (natDegree_opePolyOfList_le q (α :: sTail)).trans (by simp; omega)
  have hRdeg : (opePolyOfList q (0 :: rTail)).natDegree ≤ dR :=
    (natDegree_opePolyOfList_le q (0 :: rTail)).trans (by simp; omega)
  let M := maskedCurve (opePolyOfList q pCoeffs) (opePolyOfList q (0 :: rTail))
    (opePolyOfList q (α :: sTail))
  have hMlt : M.degree < pts.length :=
    (degree_maskedCurve_lt_succ hPdeg hSdeg hRdeg hdeg).trans_le (WithBot.coe_le_coe.mpr hcard)
  rw [opeReceiverReconstruct, opeSelectOT_senderEvalPairs_chaffPairs q α pCoeffs rTail sTail pts
    chaff bits hchaff hbits]
  have hcast : ((opeInterpolateZeroNat q pts
      (pts.map fun x => opeEvalPointNat q pCoeffs rTail x (opePolyEvalNat q (α :: sTail) x)) :
      ℕ) : ZMod q) = (opePolyEvalNat q pCoeffs α : ZMod q) := by
    rw [opeInterpolateZeroNat_cast_eq_eval_zero hpts (by simp) hMlt]
    · simp only [M, eval_maskedCurve, evalPoint, opePolyOfList_cons_eq_sharingPolynomial,
        Shamir.Polynomial.sharingPolynomial_eval, opePolyEvalNat_cast_eq, Nat.cast_zero, zero_mul,
        add_zero, zero_add]
    · intro i hi
      simp only [List.getElem_map, opeEvalPointNat_cast_eq, opePolyEvalNat_cast_eq,
        M, eval_maskedCurve]
  have hlt1 := opeInterpolateZeroNat_lt (Fact.out : q.Prime).pos pts
    (pts.map fun x => opeEvalPointNat q pCoeffs rTail x (opePolyEvalNat q (α :: sTail) x))
  have hlt2 := opePolyEvalNat_lt (Fact.out : q.Prime).pos pCoeffs α
  have hmod := (ZMod.natCast_eq_natCast_iff' _ _ q).mp hcast
  rwa [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod

/-- **Probabilistic OT-hybrid completeness:** every output in the support of honest
`opeReceiverPrepare` followed by `opeSenderRespond`, `opeSelectOT`, and `opeReceiverReconstruct`
equals `opePolyEvalNat (F.order d) pCoeffs α`. -/
theorem ope_otHybrid_complete (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    {dP k dR α : ℕ} {pCoeffs pts : List ℕ}
    (hP : pCoeffs.length ≤ dP + 1) (hdeg : dP * k ≤ dR)
    (hpts : (pts.map (Nat.cast : ℕ → ZMod (F.order d))).Nodup) (hcard : dR + 1 ≤ pts.length) :
    ProbComp.eval (do
      let (bits, pairs) ← opeReceiverPrepare F n d k α pts
      let evalPairs ← opeSenderRespond F n d dR pCoeffs pts pairs
      return opeReceiverReconstruct (F.order d) pts (opeSelectOT bits evalPairs)) =
      PMF.pure (opePolyEvalNat (F.order d) pCoeffs α) := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  unfold opeReceiverPrepare opeSenderRespond opeSampleCurve opeSampleMask
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure (opePolyEvalNat (F.order d) pCoeffs α))
    fun sTail hsTail => ?_).trans (PMF.bind_const _ _)
  have hsLen : sTail.length = k := by
    rw [ProbComp.eval_replicate_iid, PMF.mem_support_map_iff] at hsTail
    obtain ⟨v, _, rfl⟩ := hsTail; simp
  refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure (opePolyEvalNat (F.order d) pCoeffs α))
    fun chaff hchaff => ?_).trans (PMF.bind_const _ _)
  have hcLen : chaff.length = pts.length := by
    rw [ProbComp.eval_replicate_iid, PMF.mem_support_map_iff] at hchaff
    obtain ⟨v, _, rfl⟩ := hchaff; simp
  refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure (opePolyEvalNat (F.order d) pCoeffs α))
    fun bits hbits => ?_).trans (PMF.bind_const _ _)
  have hbLen : bits.length = pts.length := by
    rw [BitString.eval_sampleList, BitString.uniformList, PMF.mem_support_map_iff] at hbits
    obtain ⟨v, _, rfl⟩ := hbits; simp
  refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure (opePolyEvalNat (F.order d) pCoeffs α))
    fun rTail hrTail => ?_).trans (PMF.bind_const _ _)
  have hrLen : rTail.length = dR := by
    rw [ProbComp.eval_replicate_iid, PMF.mem_support_map_iff] at hrTail
    obtain ⟨v, _, rfl⟩ := hrTail; simp
  rw [ope_complete hP hsLen.le hrLen.le hdeg hpts hcard hcLen hbLen]

/-! ### Plain-model exponent-domain OPE via parallel ElGamal/DDH-OT -/

/-- Encoded ElGamal ciphertext `(ephem, body)` over a `PrimeOrderGroupFamily`. -/
@[ext] structure OPEExpOTCiphertext where
  /-- Encoded ephemeral group element `t • g`. -/
  ephem : List Bool
  /-- Encoded masked payload `m + t • pk`. -/
  body : List Bool
deriving DecidableEq

/-- Canonical encoding for `OPEExpOTCiphertext`. -/
enc_structure encOPEExpOTCiphertext : OPEExpOTCiphertext where
  ephem : encBits,
  body : encBits

/-- Pair of branch ciphertexts `(branch0, branch1)` for one 1-out-of-2 DDH-OT row. -/
@[ext] structure OPEExpOTPair where
  /-- Ciphertext for branch `false`. -/
  branch0 : OPEExpOTCiphertext
  /-- Ciphertext for branch `true`. -/
  branch1 : OPEExpOTCiphertext
deriving DecidableEq

/-- Canonical encoding for `OPEExpOTPair`. -/
enc_structure encOPEExpOTPair : OPEExpOTPair where
  branch0 : encOPEExpOTCiphertext,
  branch1 : encOPEExpOTCiphertext

/-- Word-level group subtraction `w₁ - w₂` implemented as `w₁ + (q - 1) • w₂`. -/
@[expose] def opeWordSub (F : PrimeOrderGroupFamily) (d : F.Desc) (w₁ w₂ : List Bool) :
    List Bool :=
  F.add (d, w₁, F.smul (d, F.order d - 1, w₂))

/-- On encoded group elements, `opeWordSub` computes `F.encode d (x - y)`. -/
@[simp] theorem opeWordSub_encode (F : PrimeOrderGroupFamily) (d : F.Desc) (x y : F.Carrier d) :
    opeWordSub F d (F.encode d x) (F.encode d y) = F.encode d (x - y) := by
  have hneg1 : ((F.order d - 1 : ℕ) : ZMod (F.order d)) = -1 := by
    rw [Nat.cast_sub (F.prime_order d).pos, ZMod.natCast_self, Nat.cast_one, zero_sub]
  rw [opeWordSub, F.smul_encode, F.add_encode, hneg1, neg_one_smul, sub_eq_add_neg]

/-- `opeWordSub` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_opeWordSub {F : PrimeOrderGroupFamily} {α : Type}
    {enc : α ↪ List Bool} {d : α → F.Desc} {w₁ w₂ : α → List Bool}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hw₁ : ComputableInPolyTime w₁ enc encBits) (hw₂ : ComputableInPolyTime w₂ enc encBits) :
    ComputableInPolyTime (fun a => opeWordSub F (d a) (w₁ a) (w₂ a)) enc encBits := by
  unfold opeWordSub
  exact F.computableInPolyTime_add_comp hd hw₁
    (F.computableInPolyTime_smul_comp hd
      ((F.computableInPolyTime_order.comp hd).binary_sub' (.const 1)) hw₂)

/-- Build the receiver's `m` Round-2 branch-0 public keys `pk_{i,0}` given sender base `u`, choice
bits `bits`, and receiver exponents `recvCoins`: `pk_{i, bᵢ} = rᵢ • g` and
`pk_{i, ¬bᵢ} = u - rᵢ • g`, so `pk_{i,0} = if bᵢ then u - rᵢ • g else rᵢ • g`. -/
@[expose] def opeExpReceiverKeys (F : PrimeOrderGroupFamily) (d : F.Desc) (uWord : List Bool)
    (bits : List Bool) (recvCoins : List ℕ) : List (List Bool) :=
  let gW := F.encode d (F.generator d)
  (bits.zip recvCoins).map fun p =>
    let vW := F.smul (d, p.2, gW)
    if p.1 then opeWordSub F d uWord vW else vW

/-- `opeExpReceiverKeys` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_opeExpReceiverKeys {F : PrimeOrderGroupFamily} {α : Type}
    {enc : α ↪ List Bool} {d : α → F.Desc} {uWord : α → List Bool}
    {bits : α → List Bool} {recvCoins : α → List ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hu : ComputableInPolyTime uWord enc encBits)
    (hbits : ComputableInPolyTime bits enc (encList encBool))
    (hcoins : ComputableInPolyTime recvCoins enc (encList encNat)) :
    ComputableInPolyTime
      (fun a => opeExpReceiverKeys F (d a) (uWord a) (bits a) (recvCoins a)) enc
      (encList encBits) := by
  unfold opeExpReceiverKeys
  have hzip := (ComputableInPolyTime.zip encBool encNat).comp (hbits.prod hcoins)
  refine ComputableInPolyTime.mapWithInput hzip ?_
  have hd' := hd.comp (ComputableInPolyTime.fst enc (encProd encBool encNat))
  have hu' := hu.comp (ComputableInPolyTime.fst enc (encProd encBool encNat))
  have hg' := F.computableInPolyTime_encode_generator hd'
  have hv := F.computableInPolyTime_smul_comp hd'
    (by fun_prop : ComputableInPolyTime (fun p : α × (Bool × ℕ) => p.2.2)
      (encProd enc (encProd encBool encNat)) encNat) hg'
  exact ComputableInPolyTime.ite' (by fun_prop) (computableInPolyTime_opeWordSub hd' hu' hv) hv

/-- Word-level ElGamal encryption of scalar `val • g` under branch public key `pkWord` with
randomness `t`. -/
@[expose] def opeExpEncryptBranch (F : PrimeOrderGroupFamily) (d : F.Desc) (pkWord : List Bool)
    (val t : ℕ) : OPEExpOTCiphertext :=
  let gW := F.encode d (F.generator d)
  ⟨F.smul (d, t, gW), F.add (d, F.smul (d, val, gW), F.smul (d, t, pkWord))⟩

/-- Word-level ElGamal decryption of `ct` using receiver secret exponent `r`: `body - r • ephem`. -/
@[expose] def opeExpDecryptBranch (F : PrimeOrderGroupFamily) (d : F.Desc) (r : ℕ)
    (ct : OPEExpOTCiphertext) : List Bool :=
  opeWordSub F d ct.body (F.smul (d, r, ct.ephem))

/-- Algebraic correctness of `opeExpDecryptBranch` on `opeExpEncryptBranch` under `pk = r • g`. -/
theorem opeExpDecryptBranch_encrypt (F : PrimeOrderGroupFamily) (d : F.Desc) (r val t : ℕ) :
    opeExpDecryptBranch F d r
      (opeExpEncryptBranch F d (F.encode d ((r : ZMod (F.order d)) • F.generator d)) val t) =
      F.encode d ((val : ZMod (F.order d)) • F.generator d) := by
  simp only [opeExpDecryptBranch, opeExpEncryptBranch, F.smul_encode, F.add_encode,
    opeWordSub_encode, smul_smul]
  congr 1
  rw [mul_comm (t : ZMod (F.order d)) (r : ZMod (F.order d)), add_sub_cancel_right]

/-- Pure assembly of the sender's `m` branch-ciphertext pairs from sampled `rTail` and branch
randomness `randPairs : List (ℕ × ℕ)`. -/
@[expose] def opeExpSenderReplyWithCoins (F : PrimeOrderGroupFamily) (d : F.Desc)
    (pCoeffs rTail pts : List ℕ) (pairs : List (ℕ × ℕ)) (uWord : List Bool)
    (pk0s : List (List Bool)) (randPairs : List (ℕ × ℕ)) : List OPEExpOTPair :=
  let evalPairs := opeSenderEvalPairs (F.order d) pCoeffs rTail pts pairs
  (evalPairs.zip (pk0s.zip randPairs)).map fun ((q0, q1), pk0, t0, t1) =>
    let pk1 := opeWordSub F d uWord pk0
    ⟨opeExpEncryptBranch F d pk0 q0 t0,
     opeExpEncryptBranch F d pk1 q1 t1⟩

/-- `opeExpSenderReplyWithCoins` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_opeExpSenderReplyWithCoins {F : PrimeOrderGroupFamily} {α : Type}
    {enc : α ↪ List Bool} {d : α → F.Desc} {pCoeffs rTail pts : α → List ℕ}
    {pairs : α → List (ℕ × ℕ)} {uWord : α → List Bool} {pk0s : α → List (List Bool)}
    {randPairs : α → List (ℕ × ℕ)}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hP : ComputableInPolyTime pCoeffs enc (encList encNat))
    (hR : ComputableInPolyTime rTail enc (encList encNat))
    (hpts : ComputableInPolyTime pts enc (encList encNat))
    (hpairs : ComputableInPolyTime pairs enc encOPENatPairs)
    (hu : ComputableInPolyTime uWord enc encBits)
    (hpk0s : ComputableInPolyTime pk0s enc (encList encBits))
    (hrand : ComputableInPolyTime randPairs enc encOPENatPairs) :
    ComputableInPolyTime
      (fun a => opeExpSenderReplyWithCoins F (d a) (pCoeffs a) (rTail a) (pts a) (pairs a)
        (uWord a) (pk0s a) (randPairs a))
      enc (encList encOPEExpOTPair) := by
  unfold opeExpSenderReplyWithCoins
  have heval := computableInPolyTime_opeSenderEvalPairs hd hP hR hpts hpairs
  have hzip := (ComputableInPolyTime.zip (encProd encNat encNat)
    (encProd encBits (encProd encNat encNat))).comp
    (heval.prod ((ComputableInPolyTime.zip encBits (encProd encNat encNat)).comp
      (hpk0s.prod hrand)))
  refine ComputableInPolyTime.mapWithInput hzip ?_
  let E := encProd enc (encProd (encProd encNat encNat) (encProd encBits (encProd encNat encNat)))
  have hd' : ComputableInPolyTime (fun p : α × ((ℕ × ℕ) × (List Bool × (ℕ × ℕ))) => d p.1)
      E F.encDesc := hd.comp (by fun_prop)
  have hu' : ComputableInPolyTime
      (fun p : α × ((ℕ × ℕ) × (List Bool × (ℕ × ℕ))) => uWord p.1) E encBits :=
    hu.comp (by fun_prop)
  have hg' := F.computableInPolyTime_encode_generator hd'
  have hpk1 : ComputableInPolyTime
      (fun p : α × ((ℕ × ℕ) × (List Bool × (ℕ × ℕ))) =>
        opeWordSub F (d p.1) (uWord p.1) p.2.2.1) E encBits :=
    computableInPolyTime_opeWordSub hd' hu' (by fun_prop)
  have hct0 : ComputableInPolyTime
      (fun p : α × ((ℕ × ℕ) × (List Bool × (ℕ × ℕ))) =>
        opeExpEncryptBranch F (d p.1) p.2.2.1 p.2.1.1 p.2.2.2.1)
      E encOPEExpOTCiphertext := by
    unfold opeExpEncryptBranch
    exact encOPEExpOTCiphertext_mk_polyTime
      (F.computableInPolyTime_smul_comp hd' (by fun_prop) hg')
      (F.computableInPolyTime_add_comp hd'
        (F.computableInPolyTime_smul_comp hd' (by fun_prop) hg')
        (F.computableInPolyTime_smul_comp hd' (by fun_prop) (by fun_prop)))
  have hct1 : ComputableInPolyTime
      (fun p : α × ((ℕ × ℕ) × (List Bool × (ℕ × ℕ))) => opeExpEncryptBranch F (d p.1)
        (opeWordSub F (d p.1) (uWord p.1) p.2.2.1) p.2.1.2 p.2.2.2.2)
      E encOPEExpOTCiphertext := by
    unfold opeExpEncryptBranch
    exact encOPEExpOTCiphertext_mk_polyTime
      (F.computableInPolyTime_smul_comp hd' (by fun_prop) hg')
      (F.computableInPolyTime_add_comp hd'
        (F.computableInPolyTime_smul_comp hd' (by fun_prop) hg')
        (F.computableInPolyTime_smul_comp hd' (by fun_prop) hpk1))
  exact (encOPEExpOTPair_mk_polyTime hct0 hct1).of_enc_eq fun ⟨_, ⟨_, _⟩, _, _, _⟩ => rfl

/-- Input record for `opeExpSenderReply`. -/
structure OPEExpSenderReplyIn (F : PrimeOrderGroupFamily) where
  /-- Security parameter (encoded in unary). -/
  secParam : ℕ
  /-- Group description. -/
  desc : F.Desc
  /-- Masking polynomial degree `dR` (encoded in unary). -/
  maskDeg : ℕ
  /-- Sender polynomial coefficients. -/
  pCoeffs : List ℕ
  /-- Public x-coordinates. -/
  pts : List ℕ
  /-- Receiver chaff pairs. -/
  pairs : List (ℕ × ℕ)
  /-- Sender's Round-1 base `u = a • g`. -/
  senderKey : List Bool
  /-- Receiver's Round-2 branch-0 keys `pk_{i,0}`. -/
  recvKeys : List (List Bool)

/-- Canonical encoding for `OPEExpSenderReplyIn`. -/
enc_structure encOPEExpSenderReplyIn (F : PrimeOrderGroupFamily) : OPEExpSenderReplyIn F where
  secParam : encUnary,
  desc : F.encDesc,
  maskDeg : encUnary,
  pCoeffs : (encList encNat),
  pts : (encList encNat),
  pairs : encOPENatPairs,
  senderKey : encBits,
  recvKeys : (encList encBits)

/-- Plain-model sender Round-3 reply: sample `rTail` and two ElGamal exponents per row, returning
`m` pairs of branch ciphertexts. -/
@[expose] noncomputable def opeExpSenderReply (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (dR : ℕ) (pCoeffs pts : List ℕ) (pairs : List (ℕ × ℕ)) (uWord : List Bool)
    (pk0s : List (List Bool)) : ProbComp (List OPEExpOTPair) := do
  let rTail ← opeSampleMask F n d dR
  let randPairs ← OracleComp.replicate pts.length (do
    let t0 ← F.sampleExp n d
    let t1 ← F.sampleExp n d
    return (t0, t1))
  return opeExpSenderReplyWithCoins F d pCoeffs rTail pts pairs uWord pk0s randPairs

/-- `opeExpSenderReply` is uniform strict PPT on `encOPEExpSenderReplyIn`. -/
@[program_certificate]
theorem isPPTOn_opeExpSenderReply (F : PrimeOrderGroupFamily) :
    IsPPTOn (encOPEExpSenderReplyIn F) (encList encOPEExpOTPair)
      (fun x => opeExpSenderReply F x.secParam x.desc x.maskDeg x.pCoeffs x.pts x.pairs
        x.senderKey x.recvKeys) := by
  unfold opeExpSenderReply opeSampleMask
  have hmask : IsPPTOn (encOPEExpSenderReplyIn F) (encList encNat)
      (fun x => OracleComp.replicate x.maskDeg (F.sampleExp x.secParam x.desc)) :=
    (F.isPPTOn_sampleExp (by fun_prop) (by fun_prop)).replicate (by fun_prop)
  let E1 := encProd (encOPEExpSenderReplyIn F) (encList encNat)
  have hpairOne : IsPPTOn E1 (encProd encNat encNat)
      (fun p => do
        let t0 ← F.sampleExp p.1.secParam p.1.desc
        let t1 ← F.sampleExp p.1.secParam p.1.desc
        return (t0, t1)) := by
    have h0 : IsPPTOn E1 encNat (fun p => F.sampleExp p.1.secParam p.1.desc) :=
      F.isPPTOn_sampleExp (by fun_prop) (by fun_prop)
    have h1 : IsPPTOn (encProd E1 encNat) encNat (fun p => F.sampleExp p.1.1.secParam p.1.1.desc) :=
      F.isPPTOn_sampleExp (by fun_prop) (by fun_prop)
    exact (h0.bind_pair (h1.map_with (f := fun q t1 => (q.2, t1)) (by fun_prop))).congr fun p => by
      simp [map_eq_bind_pure_comp]
  have hlen : ComputableInPolyTime (fun p : OPEExpSenderReplyIn F × List ℕ => p.1.pts.length)
      E1 encUnary := (ComputableInPolyTime.length_list encNat).comp (by fun_prop)
  have hrand : IsPPTOn E1 (encList (encProd encNat encNat))
      (fun p => OracleComp.replicate p.1.pts.length (do
        let t0 ← F.sampleExp p.1.secParam p.1.desc
        let t1 ← F.sampleExp p.1.secParam p.1.desc
        return (t0, t1))) := hpairOne.replicate hlen
  let E2 := encProd E1 (encList (encProd encNat encNat))
  have hpost : ComputableInPolyTime
      (fun p : (OPEExpSenderReplyIn F × List ℕ) × List (ℕ × ℕ) =>
        opeExpSenderReplyWithCoins F p.1.1.desc p.1.1.pCoeffs p.1.2 p.1.1.pts p.1.1.pairs
          p.1.1.senderKey p.1.1.recvKeys p.2)
      E2 (encList encOPEExpOTPair) :=
    computableInPolyTime_opeExpSenderReplyWithCoins (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  exact (hmask.bind_pair (hrand.map_with
    (f := fun q randPairs => opeExpSenderReplyWithCoins F q.1.desc q.1.pCoeffs q.2 q.1.pts
      q.1.pairs q.1.senderKey q.1.recvKeys randPairs) hpost)).congr fun x => by
    simp [map_eq_bind_pure_comp]

/-- Receiver decrypts its chosen branch `bᵢ` of each ciphertext pair using `rᵢ`. -/
@[expose] def opeExpDecryptSelected (F : PrimeOrderGroupFamily) (d : F.Desc) (bits : List Bool)
    (recvCoins : List ℕ) (ctPairs : List OPEExpOTPair) : List (List Bool) :=
  ((bits.zip recvCoins).zip ctPairs).map fun ((b, r), pair) =>
    let ct := if b then pair.branch1 else pair.branch0
    opeExpDecryptBranch F d r ct

/-- `opeExpDecryptSelected` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_opeExpDecryptSelected {F : PrimeOrderGroupFamily} {α : Type}
    {enc : α ↪ List Bool} {d : α → F.Desc} {bits : α → List Bool} {recvCoins : α → List ℕ}
    {ctPairs : α → List OPEExpOTPair}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hbits : ComputableInPolyTime bits enc (encList encBool))
    (hcoins : ComputableInPolyTime recvCoins enc (encList encNat))
    (hcts : ComputableInPolyTime ctPairs enc (encList encOPEExpOTPair)) :
    ComputableInPolyTime
      (fun a => opeExpDecryptSelected F (d a) (bits a) (recvCoins a) (ctPairs a)) enc
      (encList encBits) := by
  unfold opeExpDecryptSelected
  have hzip := (ComputableInPolyTime.zip (encProd encBool encNat) encOPEExpOTPair).comp
    (((ComputableInPolyTime.zip encBool encNat).comp (hbits.prod hcoins)).prod hcts)
  refine ComputableInPolyTime.mapWithInput hzip ?_
  let E := encProd enc (encProd (encProd encBool encNat) encOPEExpOTPair)
  have hd' : ComputableInPolyTime (fun p : α × ((Bool × ℕ) × OPEExpOTPair) => d p.1)
      E F.encDesc := hd.comp (by fun_prop)
  have hct : ComputableInPolyTime
      (fun p : α × ((Bool × ℕ) × OPEExpOTPair) =>
        if p.2.1.1 then p.2.2.branch1 else p.2.2.branch0)
      E encOPEExpOTCiphertext :=
    ComputableInPolyTime.ite' (by fun_prop) (by fun_prop) (by fun_prop)
  have hr : ComputableInPolyTime (fun p : α × ((Bool × ℕ) × OPEExpOTPair) => p.2.1.2)
      E encNat := by fun_prop
  unfold opeExpDecryptBranch
  exact (computableInPolyTime_opeWordSub hd' (encOPEExpOTCiphertext_body_polyTime hct)
    (F.computableInPolyTime_smul_comp hd' hr
      (encOPEExpOTCiphertext_ephem_polyTime hct))).of_enc_eq fun ⟨_, ⟨_, _⟩, _⟩ => rfl

/-- Receiver exponent-domain reconstruction via `F.lagrangeCombine d 0`. -/
@[expose] def opeExpReceiverReconstruct (F : PrimeOrderGroupFamily) (d : F.Desc)
    (pts : List ℕ) (elems : List (F.Carrier d)) : F.Carrier d :=
  F.lagrangeCombine d 0 (pts.zip elems)

/-- **Exact completeness of plain-model exponent-domain OPE:** decrypting the receiver's chosen
branches from `opeExpSenderReplyWithCoins` recovers `F.encode d (Q(xᵢ, S(xᵢ)) • g)` at every row
`i`, and `opeExpReceiverReconstruct` recovers `(opePolyOfList (F.order d) pCoeffs).eval α • g`
via `PrimeOrderGroupFamily.lagrangeCombine_eval_smul`. -/
theorem opeExp_complete (F : PrimeOrderGroupFamily) (d : F.Desc) {dP k dR α : ℕ}
    {pCoeffs rTail sTail pts chaff recvCoins : List ℕ} {bits : List Bool}
    {randPairs : List (ℕ × ℕ)} (u : F.Carrier d)
    (hP : pCoeffs.length ≤ dP + 1) (hS : sTail.length ≤ k) (hR : rTail.length ≤ dR)
    (hdeg : dP * k ≤ dR) (hpts : (pts.map (Nat.cast : ℕ → ZMod (F.order d))).Nodup)
    (hcard : dR + 1 ≤ pts.length) (hchaff : chaff.length = pts.length)
    (hbits : bits.length = pts.length) (hcoins : recvCoins.length = pts.length)
    (hrand : randPairs.length = pts.length) :
    let q := F.order d
    let pairs := opeBuildChaffPairs q α sTail pts chaff bits
    let pk0s := opeExpReceiverKeys F d (F.encode d u) bits recvCoins
    let ctPairs := opeExpSenderReplyWithCoins F d pCoeffs rTail pts pairs (F.encode d u)
      pk0s randPairs
    let elems := pts.map fun x =>
      (opeEvalPointNat q pCoeffs rTail x (opePolyEvalNat q (α :: sTail) x) : ZMod q) •
        F.generator d
    opeExpDecryptSelected F d bits recvCoins ctPairs = elems.map (F.encode d) ∧
      opeExpReceiverReconstruct F d pts elems =
        (opePolyOfList q pCoeffs).eval (α : ZMod q) • F.generator d := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  dsimp only
  constructor
  · unfold opeExpDecryptSelected opeExpSenderReplyWithCoins opeSenderEvalPairs opeBuildChaffPairs
      opeExpReceiverKeys
    refine List.ext_getElem (by simp [hchaff, hbits, hcoins, hrand]) fun i hi₁ hi₂ => ?_
    have hi : i < pts.length := by simpa using hi₂
    simp only [List.getElem_map, List.getElem_zip]
    cases hb : bits[i]'(by omega)
    · simp only [Bool.false_eq_true, ↓reduceIte, F.smul_encode]
      exact opeExpDecryptBranch_encrypt F d (recvCoins[i]'(by omega)) _ _
    · simp only [↓reduceIte, F.smul_encode, opeWordSub_encode, sub_sub_cancel]
      exact opeExpDecryptBranch_encrypt F d (recvCoins[i]'(by omega)) _ _
  · have hPdeg : (opePolyOfList (F.order d) pCoeffs).natDegree ≤ dP :=
      (natDegree_opePolyOfList_le (F.order d) pCoeffs).trans (by omega)
    have hSdeg : (opePolyOfList (F.order d) (α :: sTail)).natDegree ≤ k :=
      (natDegree_opePolyOfList_le (F.order d) (α :: sTail)).trans (by simp; omega)
    have hRdeg : (opePolyOfList (F.order d) (0 :: rTail)).natDegree ≤ dR :=
      (natDegree_opePolyOfList_le (F.order d) (0 :: rTail)).trans (by simp; omega)
    let M := maskedCurve (opePolyOfList (F.order d) pCoeffs)
      (opePolyOfList (F.order d) (0 :: rTail)) (opePolyOfList (F.order d) (α :: sTail))
    have hMlt : M.degree < pts.length :=
      (degree_maskedCurve_lt_succ hPdeg hSdeg hRdeg hdeg).trans_le (WithBot.coe_le_coe.mpr hcard)
    have hzip : pts.zip (pts.map fun x =>
        (opeEvalPointNat (F.order d) pCoeffs rTail x (opePolyEvalNat (F.order d) (α :: sTail) x) :
          ZMod (F.order d)) • F.generator d) =
        pts.map fun (j : ℕ) => (j, M.eval (j : ZMod (F.order d)) • F.generator d) := by
      refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
      simp only [List.getElem_zip, List.getElem_map, opeEvalPointNat_cast_eq,
        opePolyEvalNat_cast_eq, M, eval_maskedCurve]
    rw [opeExpReceiverReconstruct, hzip, F.lagrangeCombine_eval_smul d hpts hMlt 0 (F.generator d)]
    simp only [Nat.cast_zero, M, eval_maskedCurve, evalPoint,
      opePolyOfList_cons_eq_sharingPolynomial, zero_mul, Shamir.Polynomial.sharingPolynomial_eval,
      add_zero, zero_add]

/-- Input record for the keyless plain-model exponent-domain sender-privacy simulator
`opeExpSimCiphertexts`. -/
structure OPEExpSimIn (F : PrimeOrderGroupFamily) where
  /-- Security parameter (encoded in unary). -/
  secParam : ℕ
  /-- Group description. -/
  desc : F.Desc
  /-- Masking polynomial degree `dR` (encoded in unary). -/
  maskDeg : ℕ
  /-- Public x-coordinates. -/
  pts : List ℕ
  /-- Encoded ideal functionality output `F.encode d (P(α) • g)`. -/
  targetElem : List Bool
  /-- Receiver choice bits `bits`. -/
  bits : List Bool
  /-- Receiver secret exponents `recvCoins`. -/
  recvCoins : List ℕ

/-- Canonical encoding for `OPEExpSimIn`. -/
enc_structure encOPEExpSimIn (F : PrimeOrderGroupFamily) : OPEExpSimIn F where
  secParam : encUnary,
  desc : F.encDesc,
  maskDeg : encUnary,
  pts : (encList encNat),
  targetElem : encBits,
  bits : (encList encBool),
  recvCoins : (encList encNat)

/-- Pure assembly of simulated plain-model branch ciphertexts from simulated curve tail `uTail`
and per-row randomness `(tChosen, tUnchosen, zUnchosen)`. -/
@[expose] def opeExpSimCiphertextsWithCoins (F : PrimeOrderGroupFamily) (d : F.Desc)
    (pts : List ℕ) (targetElem : List Bool) (bits : List Bool) (recvCoins : List ℕ)
    (uTail : List ℕ) (randTriples : List (ℕ × (ℕ × ℕ))) : List OPEExpOTPair :=
  let gW := F.encode d (F.generator d)
  ((pts.zip (bits.zip recvCoins)).zip randTriples).map fun ((x, b, r), tC, tU, zU) =>
    let hChosen := F.add (d, targetElem,
      F.smul (d, opePolyEvalNat (F.order d) (0 :: uTail) x, gW))
    let pkChosen := F.smul (d, r, gW)
    let ctChosen : OPEExpOTCiphertext :=
      ⟨F.smul (d, tC, gW), F.add (d, hChosen, F.smul (d, tC, pkChosen))⟩
    let ctUnchosen : OPEExpOTCiphertext :=
      ⟨F.smul (d, tU, gW), F.smul (d, zU, gW)⟩
    if b then ⟨ctUnchosen, ctChosen⟩ else ⟨ctChosen, ctUnchosen⟩

/-- Keyless strict-PPT plain-model sender-privacy simulator: given only `targetElem =
F.encode d (P(α) • g)`, simulates all `m` branch-ciphertext pairs. -/
@[expose] noncomputable def opeExpSimCiphertexts (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (dR : ℕ) (pts : List ℕ) (targetElem : List Bool) (bits : List Bool)
    (recvCoins : List ℕ) : ProbComp (List OPEExpOTPair) := do
  let uTail ← opeSampleMask F n d dR
  let randTriples ← OracleComp.replicate pts.length (do
    let tC ← F.sampleExp n d
    let tU ← F.sampleExp n d
    let zU ← F.sampleExp n d
    return (tC, (tU, zU)))
  return opeExpSimCiphertextsWithCoins F d pts targetElem bits recvCoins uTail randTriples

private theorem computableInPolyTime_opeExpSimZip (F : PrimeOrderGroupFamily) :
    ComputableInPolyTime
      (fun p : (OPEExpSimIn F × List ℕ) × List (ℕ × (ℕ × ℕ)) =>
        (p.1.1.pts.zip (p.1.1.bits.zip p.1.1.recvCoins)).zip p.2)
      (encProd (encProd (encOPEExpSimIn F) (encList encNat))
        (encList (encProd encNat (encProd encNat encNat))))
      (encList (encProd (encProd encNat (encProd encBool encNat))
        (encProd encNat (encProd encNat encNat)))) := by
  let E0 := encProd (encProd (encOPEExpSimIn F) (encList encNat))
    (encList (encProd encNat (encProd encNat encNat)))
  have hpts' : ComputableInPolyTime
      (fun p : (OPEExpSimIn F × List ℕ) × List (ℕ × (ℕ × ℕ)) => p.1.1.pts) E0
      (encList encNat) := by fun_prop
  have hbits' : ComputableInPolyTime
      (fun p : (OPEExpSimIn F × List ℕ) × List (ℕ × (ℕ × ℕ)) => p.1.1.bits) E0
      (encList encBool) := by fun_prop
  have hcoins' : ComputableInPolyTime
      (fun p : (OPEExpSimIn F × List ℕ) × List (ℕ × (ℕ × ℕ)) => p.1.1.recvCoins) E0
      (encList encNat) := by fun_prop
  have htri' : ComputableInPolyTime
      (fun p : (OPEExpSimIn F × List ℕ) × List (ℕ × (ℕ × ℕ)) => p.2) E0
      (encList (encProd encNat (encProd encNat encNat))) := by fun_prop
  exact (ComputableInPolyTime.zip (encProd encNat (encProd encBool encNat))
    (encProd encNat (encProd encNat encNat))).comp
    (((ComputableInPolyTime.zip encNat (encProd encBool encNat)).comp
      (hpts'.prod ((ComputableInPolyTime.zip encBool encNat).comp
        (hbits'.prod hcoins')))).prod htri')

private theorem computableInPolyTime_opeExpSimCiphertextsWithCoins (F : PrimeOrderGroupFamily) :
    ComputableInPolyTime
      (fun p : (OPEExpSimIn F × List ℕ) × List (ℕ × (ℕ × ℕ)) =>
        opeExpSimCiphertextsWithCoins F p.1.1.desc p.1.1.pts p.1.1.targetElem p.1.1.bits
          p.1.1.recvCoins p.1.2 p.2)
      (encProd (encProd (encOPEExpSimIn F) (encList encNat))
        (encList (encProd encNat (encProd encNat encNat))))
      (encList encOPEExpOTPair) := by
  unfold opeExpSimCiphertextsWithCoins
  let E0 := encProd (encProd (encOPEExpSimIn F) (encList encNat))
    (encList (encProd encNat (encProd encNat encNat)))
  refine ComputableInPolyTime.mapWithInput (computableInPolyTime_opeExpSimZip F) ?_
  let E := encProd E0 (encProd (encProd encNat (encProd encBool encNat))
    (encProd encNat (encProd encNat encNat)))
  have hd' : ComputableInPolyTime
      (fun q : ((OPEExpSimIn F × List ℕ) × List (ℕ × (ℕ × ℕ))) ×
        ((ℕ × (Bool × ℕ)) × (ℕ × (ℕ × ℕ))) => q.1.1.1.desc) E F.encDesc := by fun_prop
  have hg' := F.computableInPolyTime_encode_generator hd'
  have h0u : ComputableInPolyTime
      (fun q : ((OPEExpSimIn F × List ℕ) × List (ℕ × (ℕ × ℕ))) ×
        ((ℕ × (Bool × ℕ)) × (ℕ × (ℕ × ℕ))) => (0 : ℕ) :: q.1.1.2) E (encList encNat) :=
    (ComputableInPolyTime.cons encNat).comp ((ComputableInPolyTime.const 0).prod (by fun_prop))
  have hev : ComputableInPolyTime
      (fun q : ((OPEExpSimIn F × List ℕ) × List (ℕ × (ℕ × ℕ))) ×
        ((ℕ × (Bool × ℕ)) × (ℕ × (ℕ × ℕ))) =>
        opePolyEvalNat (F.order q.1.1.1.desc) (0 :: q.1.1.2) q.2.1.1) E encNat :=
    computableInPolyTime_opePolyEvalNat hd' h0u (by fun_prop)
  have htarget : ComputableInPolyTime
      (fun q : ((OPEExpSimIn F × List ℕ) × List (ℕ × (ℕ × ℕ))) ×
        ((ℕ × (Bool × ℕ)) × (ℕ × (ℕ × ℕ))) => q.1.1.1.targetElem) E encBits := by fun_prop
  have hhC := F.computableInPolyTime_add_comp hd' htarget
    (F.computableInPolyTime_smul_comp hd' hev hg')
  have hpkC := F.computableInPolyTime_smul_comp hd'
    (by fun_prop : ComputableInPolyTime
      (fun q : ((OPEExpSimIn F × List ℕ) × List (ℕ × (ℕ × ℕ))) ×
        ((ℕ × (Bool × ℕ)) × (ℕ × (ℕ × ℕ))) => q.2.1.2.2) E encNat) hg'
  have htC : ComputableInPolyTime
      (fun q : ((OPEExpSimIn F × List ℕ) × List (ℕ × (ℕ × ℕ))) ×
        ((ℕ × (Bool × ℕ)) × (ℕ × (ℕ × ℕ))) => q.2.2.1) E encNat := by fun_prop
  have htU : ComputableInPolyTime
      (fun q : ((OPEExpSimIn F × List ℕ) × List (ℕ × (ℕ × ℕ))) ×
        ((ℕ × (Bool × ℕ)) × (ℕ × (ℕ × ℕ))) => q.2.2.2.1) E encNat := by fun_prop
  have hzU : ComputableInPolyTime
      (fun q : ((OPEExpSimIn F × List ℕ) × List (ℕ × (ℕ × ℕ))) ×
        ((ℕ × (Bool × ℕ)) × (ℕ × (ℕ × ℕ))) => q.2.2.2.2) E encNat := by fun_prop
  have hctC := encOPEExpOTCiphertext_mk_polyTime
    (F.computableInPolyTime_smul_comp hd' htC hg')
    (F.computableInPolyTime_add_comp hd' hhC (F.computableInPolyTime_smul_comp hd' htC hpkC))
  have hctU := encOPEExpOTCiphertext_mk_polyTime
    (F.computableInPolyTime_smul_comp hd' htU hg')
    (F.computableInPolyTime_smul_comp hd' hzU hg')
  have hb : ComputableInPolyTime
      (fun q : ((OPEExpSimIn F × List ℕ) × List (ℕ × (ℕ × ℕ))) ×
        ((ℕ × (Bool × ℕ)) × (ℕ × (ℕ × ℕ))) => q.2.1.2.1) E encBool := by fun_prop
  exact (ComputableInPolyTime.ite' hb
    (encOPEExpOTPair_mk_polyTime hctU hctC) (encOPEExpOTPair_mk_polyTime hctC hctU)).of_enc_eq
    fun ⟨_, ⟨_, _, _⟩, _, _, _⟩ => rfl

/-- `opeExpSimCiphertexts` is uniform strict PPT on `encOPEExpSimIn`. -/
@[program_certificate]
theorem isPPTOn_opeExpSimCiphertexts (F : PrimeOrderGroupFamily) :
    IsPPTOn (encOPEExpSimIn F) (encList encOPEExpOTPair)
      (fun x => opeExpSimCiphertexts F x.secParam x.desc x.maskDeg x.pts x.targetElem x.bits
        x.recvCoins) := by
  unfold opeExpSimCiphertexts opeSampleMask
  have hmask : IsPPTOn (encOPEExpSimIn F) (encList encNat)
      (fun x => OracleComp.replicate x.maskDeg (F.sampleExp x.secParam x.desc)) :=
    (F.isPPTOn_sampleExp (by fun_prop) (by fun_prop)).replicate (by fun_prop)
  let E1 := encProd (encOPEExpSimIn F) (encList encNat)
  have htriple : IsPPTOn E1 (encProd encNat (encProd encNat encNat))
      (fun p => do
        let tC ← F.sampleExp p.1.secParam p.1.desc
        let tU ← F.sampleExp p.1.secParam p.1.desc
        let zU ← F.sampleExp p.1.secParam p.1.desc
        return (tC, (tU, zU))) := by
    have h0 : IsPPTOn E1 encNat (fun p => F.sampleExp p.1.secParam p.1.desc) :=
      F.isPPTOn_sampleExp (by fun_prop) (by fun_prop)
    have h1 : IsPPTOn (encProd E1 encNat) encNat (fun p => F.sampleExp p.1.1.secParam p.1.1.desc) :=
      F.isPPTOn_sampleExp (by fun_prop) (by fun_prop)
    have h2 : IsPPTOn (encProd (encProd E1 encNat) encNat) encNat
        (fun p => F.sampleExp p.1.1.1.secParam p.1.1.1.desc) :=
      F.isPPTOn_sampleExp (by fun_prop) (by fun_prop)
    exact (h0.bind_pair (h1.bind_pair (h2.map_with (f := fun q zU => (q.1.2, (q.2, zU)))
      (by fun_prop)))).congr fun p => by
      simp [map_eq_bind_pure_comp]
  have hlen : ComputableInPolyTime (fun p : OPEExpSimIn F × List ℕ => p.1.pts.length)
      E1 encUnary := (ComputableInPolyTime.length_list encNat).comp (by fun_prop)
  have hrand := htriple.replicate hlen
  exact (hmask.bind_pair (hrand.map_with
    (f := fun q randTriples => opeExpSimCiphertextsWithCoins F q.1.desc q.1.pts q.1.targetElem
      q.1.bits q.1.recvCoins q.2 randTriples)
    (computableInPolyTime_opeExpSimCiphertextsWithCoins F))).congr fun x => by
    simp [map_eq_bind_pure_comp]

end Cslib.Crypto.ObliviousPolyEval
