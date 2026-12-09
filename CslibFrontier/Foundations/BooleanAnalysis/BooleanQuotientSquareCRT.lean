/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/RingTheory/MvPolynomial/BooleanQuotientSquareCRT.lean`)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.BooleanAnalysis.BooleanQuotient
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Ideal.Operations

/-!
# Exact Bézout-CRT Splitting of `R[x] / I_B²` and `R[x] / I_B^k`

Over every commutative ring `R` (without requiring `2⁻¹`), division-free Bézout identities split
every power `(boolIdeal ι R) ^ k` of the Boolean ideal `⟨X i ^ 2 - X i⟩` completely into `2 ^ |ι|`
decoupled corner quotients, and in particular identify `MvPolynomial ι R ⧸ (boolIdeal ι R) ^ 2`
with the product of `2 ^ |ι|` decoupled first-order dual-number rings
`TrivSqZeroExt R (ι → R)` via explicit Bézout corner idempotents.

This formalizes the algebraic obstruction to local conormal-jet lower bounds: local conormal
jets in `R[x] / I_B^2` (and higher-order local jets in `R[x] / I_B^k`) decouple completely corner
by corner with zero cross-cube coupling over every commutative ring `R` (including `ℤ`, `ZMod 2`,
`ZMod 3`, and `W₂(𝔽₃) = ZMod 9`).

## Main definitions

* `Cslib.BitString.bezoutPartZero`, `Cslib.BitString.bezoutPartOne`: lower and upper halves of
  the all-`r` binomial partition `(x + (1 - x)) ^ (2 * r + 1) = 1`.
* `Cslib.BitString.cornerIdeal`: maximal-style corner ideal `⟨X i - C (bitVal R (a i))⟩` at
  `a : ι → Bool`.
* `Cslib.BitString.boolIdealPowCRTEquiv`: all-`k` `R`-algebra CRT isomorphism
  `(MvPolynomial ι R ⧸ (boolIdeal ι R) ^ k) ≃ₐ[R]
    ((a : ι → Bool) → MvPolynomial ι R ⧸ (cornerIdeal a) ^ k)`.
* `Cslib.BitString.jetCornerHom`, `Cslib.BitString.jetCubeHom`: first-order jet homomorphisms
  `p ↦ (eval (bitPoint a) p, fun i => eval (bitPoint a) (pderiv i p))`.
* `Cslib.BitString.bezoutBit`, `Cslib.BitString.bezoutIdem`, `Cslib.BitString.crtLift`:
  explicit division-free Bézout corner idempotents and CRT right inverse to `jetCubeHom`.
* `Cslib.BitString.boolIdealSqCRTEquiv`: exact `R`-algebra isomorphism
  `(MvPolynomial ι R ⧸ (boolIdeal ι R) ^ 2) ≃ₐ[R] ((ι → Bool) → TrivSqZeroExt R (ι → R))`.
* `Cslib.BitString.conormalJet`: exact conormal jet
  `q_i(a) = (2 * a_i - 1) * (∂_i p(a) - Δ_i p(a))` over any commutative ring `R`.

## Main results

* `Cslib.BitString.bezout_sq_identity`: `(1 + 2 * x) * (1 - x) ^ 2 + (3 - 2 * x) * x ^ 2 = 1`.
* `Cslib.BitString.bezoutPart_spec`: all-`r` Bézout partition of unity with exact
  divisibility by `(1 - x) ^ (r + 1)`, `x ^ (r + 1)`, and `(x ^ 2 - x) ^ (r + 1)`.
* `Cslib.BitString.boolIdeal_pow_eq_iInf_cornerIdeal_pow`:
  `(boolIdeal ι R) ^ k = ⨅ a : ι → Bool, (cornerIdeal a) ^ k` for every `k : ℕ`.
* `Cslib.BitString.ker_jetCubeHom`: `RingHom.ker (jetCubeHom ι R) = (boolIdeal ι R) ^ 2`.
* `Cslib.BitString.bezoutIdem_sum_eq_one`, `Cslib.BitString.bezoutIdem_mul_mem_boolIdeal_sq`,
  `Cslib.BitString.bezoutIdem_sq_sub_mem_boolIdeal_sq`: exact orthogonal idempotent partition of
  unity modulo `(boolIdeal ι R) ^ 2`.
* `Cslib.BitString.existsUnique_boolIdealSq_normalForm`: every polynomial has a unique normal
  form `f + ∑ i, q i * (X i ^ 2 - X i)` modulo `(boolIdeal ι R) ^ 2` with multilinear `f, q i`,
  explicitly given by `multilinearExtension` of values and `conormalJet`.
* `Cslib.BitString.finrank_boolIdealSq_quotient`: over a field `K`,
  `Module.finrank K (MvPolynomial ι K ⧸ (boolIdeal ι K) ^ 2) = (|ι| + 1) * 2 ^ |ι|`.
* `Cslib.BitString.mixed_boolIdeal_sq_pderiv`, `Cslib.BitString.frobenius_boolIdeal_pderiv_eq_zero`:
  unconstrained mixed `(X i ^ 2 - X i) * (X j ^ 2 - X j) ∈ I_B²` has unit mixed second partial at
  every corner (in contrast to Frobenius `(X i ^ 2 - X i) ^ p` in characteristic `p`).
-/

public section

namespace Cslib.BitString

open MvPolynomial Finset TrivSqZeroExt

section BezoutIdentities

variable {R : Type*} [CommRing R]

/-- Exact division-free Bézout identity `(1 + 2x)(1 - x)² + (3 - 2x)x² = 1` over any ring. -/
theorem bezout_sq_identity (x : R) :
    (1 + 2 * x) * (1 - x) ^ 2 + (3 - 2 * x) * x ^ 2 = 1 := by
  ring

/-- Lower half of `(x + (1 - x)) ^ (2 * r + 1)` divisible by `(1 - x) ^ (r + 1)`. -/
@[expose] def bezoutPartZero (r : ℕ) (x : R) : R :=
  ∑ j ∈ range (r + 1), x ^ j * (1 - x) ^ (2 * r + 1 - j) * ((2 * r + 1).choose j : R)

/-- Upper half of `(x + (1 - x)) ^ (2 * r + 1)` divisible by `x ^ (r + 1)`. -/
@[expose] def bezoutPartOne (r : ℕ) (x : R) : R :=
  ∑ j ∈ Ico (r + 1) (2 * r + 2), x ^ j * (1 - x) ^ (2 * r + 1 - j) * ((2 * r + 1).choose j : R)

/-- General all-`r` Bézout CRT partition of unity over any commutative ring `R`. -/
theorem bezoutPart_spec (r : ℕ) (x : R) :
    bezoutPartZero r x + bezoutPartOne r x = 1 ∧
      (1 - x) ^ (r + 1) ∣ bezoutPartZero r x ∧
      x ^ (r + 1) ∣ bezoutPartOne r x ∧
      (x ^ 2 - x) ^ (r + 1) ∣ bezoutPartZero r x * bezoutPartOne r x := by
  have hd0 : (1 - x) ^ (r + 1) ∣ bezoutPartZero r x := dvd_sum fun j hj => dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right (pow_dvd_pow _ (by have := mem_range.1 hj; omega)) _) _
  have hd1 : x ^ (r + 1) ∣ bezoutPartOne r x := dvd_sum fun j hj =>
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow x (mem_Ico.1 hj).1) _) _
  refine ⟨by rw [bezoutPartZero, bezoutPartOne, sum_range_add_sum_Ico _ (by omega),
    ← add_pow, add_sub_cancel, one_pow], hd0, hd1, ?_⟩
  rcases hd0 with ⟨c0, hc0⟩
  rcases hd1 with ⟨c1, hc1⟩
  refine ⟨(-1 : R) ^ (r + 1) * (c0 * c1), ?_⟩
  rw [hc0, hc1, show x ^ 2 - x = (-1 : R) * ((1 - x) * x) by ring, mul_pow, mul_pow,
    show (-1 : R) ^ (r + 1) * ((1 - x) ^ (r + 1) * x ^ (r + 1)) * ((-1 : R) ^ (r + 1) * (c0 * c1))
      = ((-1 : R) * (-1)) ^ (r + 1) * ((1 - x) ^ (r + 1) * c0 * (x ^ (r + 1) * c1)) by
        rw [mul_pow]; ring,
    show (-1 : R) * (-1) = 1 by ring, one_pow, one_mul]

end BezoutIdentities

section AllOrderCRT

variable {ι R : Type*} [CommRing R]

/-- The vanishing ideal `⟨X i - C (bitVal R (a i))⟩` at a Boolean corner `a : ι → Bool`. -/
@[expose] noncomputable def cornerIdeal (a : ι → Bool) : Ideal (MvPolynomial ι R) :=
  Ideal.span (Set.range fun i : ι => (X i - C (bitVal R (a i)) : MvPolynomial ι R))

/-- Every generator `X i - C (bitVal R (a i))` belongs to `cornerIdeal a`. -/
theorem X_sub_bitVal_mem_cornerIdeal (a : ι → Bool) (i : ι) :
    (X i - C (bitVal R (a i)) : MvPolynomial ι R) ∈ cornerIdeal (R := R) a :=
  Ideal.subset_span ⟨i, rfl⟩

private theorem sub_C_eval_bitPoint_mem_cornerIdeal (a : ι → Bool) (p : MvPolynomial ι R) :
    p - C (eval (bitPoint a) p) ∈ cornerIdeal (R := R) a := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    simp only [eval_C, sub_self]
    exact Ideal.zero_mem _
  | add p q hp hq =>
    rw [map_add, map_add, show p + q - (C (eval (bitPoint a) p) + C (eval (bitPoint a) q)) =
      (p - C (eval (bitPoint a) p)) + (q - C (eval (bitPoint a) q)) by ring]
    exact Ideal.add_mem _ hp hq
  | mul_X p i hp =>
    rw [map_mul, eval_X, map_mul,
      show p * X i - C (eval (bitPoint a) p) * C (bitPoint a i) =
        (p - C (eval (bitPoint a) p)) * X i +
          C (eval (bitPoint a) p) * (X i - C (bitVal R (a i))) by
        simp only [bitPoint]; ring]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp)
      (Ideal.mul_mem_left _ _ (X_sub_bitVal_mem_cornerIdeal a i))

/-- A polynomial belongs to `cornerIdeal a` iff it vanishes at `bitPoint a`. -/
theorem mem_cornerIdeal_iff_eval_bitPoint {a : ι → Bool} {p : MvPolynomial ι R} :
    p ∈ cornerIdeal (R := R) a ↔ eval (bitPoint a) p = 0 := by
  constructor
  · intro hp
    have hle : cornerIdeal (R := R) a ≤ RingHom.ker (eval (bitPoint a)) := by
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      simp [SetLike.mem_coe, RingHom.mem_ker, bitPoint]
    exact RingHom.mem_ker.1 (hle hp)
  · intro hp
    have h := sub_C_eval_bitPoint_mem_cornerIdeal a p
    simpa only [hp, map_zero, sub_zero] using h

/-- Distinct Boolean corner ideals are comaximal over every commutative ring `R`. -/
theorem isCoprime_cornerIdeal {a b : ι → Bool} (hab : a ≠ b) :
    IsCoprime (cornerIdeal (R := R) a) (cornerIdeal (R := R) b) := by
  rw [Ideal.isCoprime_iff_exists]
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hab
  cases ha : a i <;> cases hb : b i
  · exact absurd (ha.trans hb.symm) hi
  · refine ⟨X i - C (bitVal R (a i)), X_sub_bitVal_mem_cornerIdeal a i,
      -(X i - C (bitVal R (b i))), Submodule.neg_mem _ (X_sub_bitVal_mem_cornerIdeal b i), ?_⟩
    simp only [ha, hb, bitVal, Bool.false_eq_true, ↓reduceIte, map_zero, map_one]
    ring
  · refine ⟨-(X i - C (bitVal R (a i))), Submodule.neg_mem _ (X_sub_bitVal_mem_cornerIdeal a i),
      X i - C (bitVal R (b i)), X_sub_bitVal_mem_cornerIdeal b i, ?_⟩
    simp only [ha, hb, bitVal, Bool.false_eq_true, ↓reduceIte, map_zero, map_one]
    ring
  · exact absurd (ha.trans hb.symm) hi

/-- The Boolean ideal is the intersection of all corner ideals. -/
theorem boolIdeal_eq_iInf_cornerIdeal :
    boolIdeal ι R = ⨅ a : ι → Bool, cornerIdeal (R := R) a := by
  ext p
  simp only [mem_boolIdeal_iff_forall_eval_bitPoint, Ideal.mem_iInf,
    mem_cornerIdeal_iff_eval_bitPoint]

/-- Every power `(boolIdeal ι R) ^ k` equals the intersection of the corner-ideal powers
`(cornerIdeal a) ^ k` over any commutative ring `R` and finite variable set `ι`. -/
theorem boolIdeal_pow_eq_iInf_cornerIdeal_pow [Finite ι] (k : ℕ) :
    (boolIdeal ι R) ^ k = ⨅ a : ι → Bool, (cornerIdeal (R := R) a) ^ k := by
  classical
  have := Fintype.ofFinite ι
  have hcop : ((Finset.univ : Finset (ι → Bool)) : Set (ι → Bool)).Pairwise
      (Function.onFun IsCoprime (cornerIdeal (R := R))) :=
    fun _ _ _ _ h => isCoprime_cornerIdeal h
  have hcopk : ((Finset.univ : Finset (ι → Bool)) : Set (ι → Bool)).Pairwise
      (Function.onFun IsCoprime fun a : ι → Bool => (cornerIdeal (R := R) a) ^ k) :=
    fun _ _ _ _ h => (isCoprime_cornerIdeal h).pow
  have h1 : (∏ a : ι → Bool, cornerIdeal (R := R) a) = ⨅ a : ι → Bool, cornerIdeal (R := R) a := by
    simpa only [iInf_pos (Finset.mem_univ _)] using
      Ideal.prod_eq_iInf_of_pairwise_isCoprime hcop
  have hk : (∏ a : ι → Bool, (cornerIdeal (R := R) a) ^ k) =
      ⨅ a : ι → Bool, (cornerIdeal (R := R) a) ^ k := by
    simpa only [iInf_pos (Finset.mem_univ _)] using
      Ideal.prod_eq_iInf_of_pairwise_isCoprime hcopk
  rw [boolIdeal_eq_iInf_cornerIdeal, ← h1, ← Finset.prod_pow, hk]

/-- **All-`k` Boolean-ideal power CRT isomorphism**: over every `[CommRing R]`, finite `ι`, and
exponent `k : ℕ`, `R[x] / I_B^k` splits as an `R`-algebra into the product of `2 ^ |ι|` decoupled
local corner quotients `R[x] / (cornerIdeal a)^k`. -/
noncomputable def boolIdealPowCRTEquiv (ι R : Type*) [CommRing R] [Finite ι] (k : ℕ) :
    (MvPolynomial ι R ⧸ (boolIdeal ι R) ^ k) ≃ₐ[R]
      ((a : ι → Bool) → MvPolynomial ι R ⧸ (cornerIdeal (R := R) a) ^ k) :=
  letI := Fintype.ofFinite (ι → Bool)
  (Ideal.quotientEquivAlgOfEq R (boolIdeal_pow_eq_iInf_cornerIdeal_pow (ι := ι) (R := R) k)).trans
    { toRingEquiv := Ideal.quotientInfRingEquivPiQuotient
        (fun a : ι → Bool => (cornerIdeal (R := R) a) ^ k)
        (fun _ _ h => (isCoprime_cornerIdeal h).pow)
      map_smul' := fun _ x => by induction x using Quotient.inductionOn; rfl }

/-- Applying `boolIdealPowCRTEquiv` to a coset sends it to the corner cosets. -/
@[simp] theorem boolIdealPowCRTEquiv_mk [Finite ι] (k : ℕ) (p : MvPolynomial ι R)
    (a : ι → Bool) :
    boolIdealPowCRTEquiv ι R k (Ideal.Quotient.mk _ p) a = Ideal.Quotient.mk _ p := by
  unfold boolIdealPowCRTEquiv
  rfl

end AllOrderCRT

section FirstOrderJetCRT

variable {ι R : Type*} [CommRing R]

/-- First-order jet evaluation `P ↦ (P(a), ∇P(a))` at corner `a : ι → Bool`. -/
@[expose] noncomputable def jetCornerHom [DecidableEq ι] (a : ι → Bool) :
    MvPolynomial ι R →ₐ[R] TrivSqZeroExt R (ι → R) :=
  aeval fun i => inl (bitVal R (a i)) + inr (Pi.single i (1 : R))

/-- Cube-wide first-order jet homomorphism into `2 ^ |ι|` decoupled dual-number rings. -/
@[expose] noncomputable def jetCubeHom (ι R : Type*) [CommRing R] [DecidableEq ι] :
    MvPolynomial ι R →ₐ[R] ((ι → Bool) → TrivSqZeroExt R (ι → R)) :=
  AlgHom.pi jetCornerHom

/-- Scalar part of `jetCornerHom a p` is `eval (bitPoint a) p`. -/
@[simp] theorem jetCornerHom_fst [DecidableEq ι] (a : ι → Bool) (p : MvPolynomial ι R) :
    (jetCornerHom a p).fst = eval (bitPoint a) p := by
  induction p using MvPolynomial.induction_on with
  | C _ => simp [jetCornerHom, Algebra.algebraMap_eq_smul_one]
  | add _ _ hp hq => simp [hp, hq]
  | mul_X _ _ hp =>
    rw [map_mul, fst_mul, hp]
    simp [jetCornerHom, bitPoint]

/-- Dual part of `jetCornerHom a p` at `i` is `eval (bitPoint a) (pderiv i p)`. -/
@[simp] theorem jetCornerHom_snd [DecidableEq ι] (a : ι → Bool) (p : MvPolynomial ι R) (i : ι) :
    (jetCornerHom a p).snd i = eval (bitPoint a) (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C _ => simp [jetCornerHom, Algebra.algebraMap_eq_smul_one]
  | add _ _ hp hq => simp [hp, hq]
  | mul_X _ _ hp =>
    rw [map_mul, snd_mul, jetCornerHom_fst]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hp]
    simp [jetCornerHom, pderiv_X, Pi.single_apply, bitPoint, apply_ite, eq_comm,
      add_comm, mul_comm]

private theorem eval_pderiv_mul_X_sq_sub_X [DecidableEq ι] (a : ι → Bool)
    (q : MvPolynomial ι R) (i j : ι) :
    eval (bitPoint a) (pderiv j (q * (X i ^ 2 - X i))) =
      if i = j then eval (bitPoint a) q * (2 * bitVal R (a j) - 1) else 0 := by
  rw [pderiv_mul, map_add, map_mul, map_mul]
  by_cases hij : i = j
  · subst hij; cases ha : a i <;> simp [bitPoint, bitVal, ha]
  · cases ha : a i <;> simp [bitPoint, bitVal, ha, pderiv_X_of_ne hij, hij]

private theorem two_mul_bitVal_sub_one_mul_self (b : Bool) :
    (2 * bitVal R b - 1) * (2 * bitVal R b - 1) = 1 := by
  cases b <;> (simp only [bitVal, Bool.false_eq_true, ↓reduceIte]; ring)

/-- The kernel of `jetCubeHom ι R` is exactly `(boolIdeal ι R) ^ 2`. -/
theorem ker_jetCubeHom [Finite ι] [DecidableEq ι] :
    RingHom.ker (jetCubeHom ι R) = (boolIdeal ι R) ^ 2 := by
  have := Fintype.ofFinite ι
  refine le_antisymm (fun p hp => ?_) (by
    rw [sq]
    refine Ideal.mul_le.2 fun p hp q hq => RingHom.mem_ker.2 <| funext fun a => by
      change jetCornerHom a (p * q) = 0
      rw [map_mul]
      ext <;> simp [(jetCornerHom_fst a p).trans (mem_boolIdeal_iff_forall_eval_bitPoint.1 hp a),
        (jetCornerHom_fst a q).trans (mem_boolIdeal_iff_forall_eval_bitPoint.1 hq a)])
  obtain ⟨q, hq⟩ := Ideal.mem_span_range_iff_exists_fun.1 (mem_boolIdeal_iff_forall_eval_bitPoint.2
    fun a => by simpa [jetCubeHom] using congrArg fst (congrFun (RingHom.mem_ker.1 hp) a))
  have hq_mem (j : ι) : q j ∈ boolIdeal ι R := mem_boolIdeal_iff_forall_eval_bitPoint.2 fun a => by
    have hj : eval (bitPoint a) (pderiv j p) = 0 := by
      simpa [jetCubeHom] using congrFun (congrArg snd (congrFun (RingHom.mem_ker.1 hp) a)) j
    rw [← hq, map_sum, map_sum] at hj
    simp only [eval_pderiv_mul_X_sq_sub_X, sum_ite_eq', mem_univ, ↓reduceIte] at hj
    rw [← mul_one (eval (bitPoint a) (q j)), ← two_mul_bitVal_sub_one_mul_self (a j),
      ← mul_assoc, hj, zero_mul]
  rw [← hq, sq]
  exact Submodule.sum_mem _ fun j _ => Ideal.mul_mem_mul (hq_mem j) (X_sq_sub_X_mem_boolIdeal ι R j)

/-- Univariate Bézout bit factor `(3 - 2t)t²` (`true`) or `(1 + 2t)(1 - t)²` (`false`). -/
@[expose] noncomputable def bezoutBit (b : Bool) (t : MvPolynomial ι R) : MvPolynomial ι R :=
  if b then (C 3 - C 2 * t) * t ^ 2 else (1 + C 2 * t) * (1 - t) ^ 2

/-- Multivariate Bézout corner idempotent `E_a^(2) = ∏ i, bezoutBit (a i) (X i)`. -/
@[expose] noncomputable def bezoutIdem [Fintype ι] (a : ι → Bool) : MvPolynomial ι R :=
  ∏ i, bezoutBit (a i) (X i)

/-- Explicit CRT lift inverting `jetCubeHom` via Bézout corner idempotents. -/
@[expose] noncomputable def crtLift [Fintype ι] [DecidableEq ι]
    (g : (ι → Bool) → TrivSqZeroExt R (ι → R)) : MvPolynomial ι R :=
  ∑ a, bezoutIdem a * (C (g a).fst + ∑ i, C ((g a).snd i) * (X i - C (bitVal R (a i))))

/-- The Bézout corner idempotents form an exact partition of unity in `MvPolynomial ι R`. -/
theorem bezoutIdem_sum_eq_one [Fintype ι] [DecidableEq ι] :
    (∑ a : ι → Bool, bezoutIdem (R := R) a) = 1 := by
  rw [show (∑ a : ι → Bool, bezoutIdem (R := R) a) =
      ∏ i : ι, ∑ b : Bool, bezoutBit b (X i : MvPolynomial ι R) from
    (Fintype.prod_sum fun i b => bezoutBit b (X i : MvPolynomial ι R)).symm]
  exact Finset.prod_eq_one fun i _ => by
    rw [Fintype.sum_bool]
    simp only [bezoutBit, ↓reduceIte, Bool.false_eq_true, map_ofNat]
    rw [add_comm]
    exact bezout_sq_identity (X i)

/-- At corner `b`, `bezoutIdem a` has jet `1` if `a = b` and `0` if `a ≠ b`. -/
theorem jetCornerHom_bezoutIdem [Fintype ι] [DecidableEq ι] (a b : ι → Bool) :
    jetCornerHom b (bezoutIdem (R := R) a) = if a = b then 1 else 0 := by
  have hbit (i : ι) : jetCornerHom b (bezoutBit (a i) (X i : MvPolynomial ι R)) =
      if a i = b i then 1 else 0 := by
    apply TrivSqZeroExt.ext
    · rw [jetCornerHom_fst]
      cases a i <;> cases hb : b i <;> (
        simp only [bezoutBit, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, map_mul,
          map_add, map_sub, map_pow, map_one, eval_C, eval_X, bitPoint, bitVal, hb,
          fst_one, fst_zero]
        ring)
    · funext j
      rw [jetCornerHom_snd]
      by_cases hij : i = j
      · subst hij
        cases a i <;> cases hb : b i <;> (
          simp only [bezoutBit, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, pderiv_mul,
            map_add, map_sub, pderiv_pow, pderiv_one, pderiv_C, pderiv_X_self, Nat.reduceSub]
          simp only [map_mul, map_add, map_sub, map_pow, map_zero, map_one, map_ofNat,
            Nat.cast_ofNat, eval_X, bitPoint, bitVal, hb, Bool.false_eq_true, ↓reduceIte,
            snd_one, snd_zero, Pi.zero_apply]
          ring)
      · cases a i <;> cases b i <;> simp [bezoutBit, pderiv_X_of_ne hij]
  rw [bezoutIdem, map_prod]
  split_ifs with h
  · subst h
    exact prod_eq_one fun i _ => (hbit i).trans (ite_eq_left rfl)
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    exact prod_eq_zero (mem_univ i) ((hbit i).trans (ite_eq_right hi))

/-- `crtLift` is an exact right inverse to `jetCubeHom`. -/
theorem jetCubeHom_crtLift [Fintype ι] [DecidableEq ι]
    (g : (ι → Bool) → TrivSqZeroExt R (ι → R)) :
    jetCubeHom ι R (crtLift g) = g := by
  funext b
  change jetCornerHom b (crtLift g) = g b
  simp only [crtLift, map_sum, map_mul, jetCornerHom_bezoutIdem, ite_mul, one_mul, zero_mul,
    sum_ite_eq', mem_univ, ↓reduceIte]
  exact TrivSqZeroExt.ext (by rw [jetCornerHom_fst]; simp [bitPoint])
    (funext fun j => by rw [jetCornerHom_snd]; simp [pderiv_X, Pi.single_apply, apply_ite])

/-- **Exact Bézout-CRT isomorphism**: `R[x] / I_B² ≃ₐ[R] ((ι → Bool) → TrivSqZeroExt R (ι → R))`. -/
@[expose] noncomputable def boolIdealSqCRTEquiv (ι R : Type*) [CommRing R] [Fintype ι]
    [DecidableEq ι] :
    (MvPolynomial ι R ⧸ (boolIdeal ι R) ^ 2) ≃ₐ[R]
      ((ι → Bool) → TrivSqZeroExt R (ι → R)) :=
  (Ideal.quotientEquivAlgOfEq R (ker_jetCubeHom (ι := ι) (R := R)).symm).trans
    (Ideal.quotientKerAlgEquivOfRightInverse (g := crtLift) jetCubeHom_crtLift)

/-- Applying `boolIdealSqCRTEquiv` to a coset evaluates `jetCubeHom`. -/
@[simp] theorem boolIdealSqCRTEquiv_mk [Fintype ι] [DecidableEq ι] (p : MvPolynomial ι R) :
    boolIdealSqCRTEquiv ι R (Ideal.Quotient.mk _ p) = jetCubeHom ι R p :=
  rfl

/-- The inverse of `boolIdealSqCRTEquiv` sends a corner jet family to the coset of `crtLift`. -/
@[simp] theorem boolIdealSqCRTEquiv_symm_apply [Fintype ι] [DecidableEq ι]
    (g : (ι → Bool) → TrivSqZeroExt R (ι → R)) :
    (boolIdealSqCRTEquiv ι R).symm g = Ideal.Quotient.mk _ (crtLift g) := by
  apply (boolIdealSqCRTEquiv ι R).injective
  rw [AlgEquiv.apply_symm_apply, boolIdealSqCRTEquiv_mk, jetCubeHom_crtLift]

/-- Distinct Bézout corner idempotents are orthogonal modulo `(boolIdeal ι R) ^ 2`. -/
theorem bezoutIdem_mul_mem_boolIdeal_sq [Fintype ι] {a b : ι → Bool} (h : a ≠ b) :
    bezoutIdem (R := R) a * bezoutIdem b ∈ (boolIdeal ι R) ^ 2 := by
  classical
  rw [← ker_jetCubeHom, RingHom.mem_ker]
  funext c
  change jetCornerHom c (bezoutIdem a * bezoutIdem b) = 0
  rw [map_mul, jetCornerHom_bezoutIdem, jetCornerHom_bezoutIdem]
  split_ifs <;> simp_all

/-- Every Bézout corner idempotent is idempotent modulo `(boolIdeal ι R) ^ 2`. -/
theorem bezoutIdem_sq_sub_mem_boolIdeal_sq [Fintype ι] (a : ι → Bool) :
    bezoutIdem (R := R) a ^ 2 - bezoutIdem a ∈ (boolIdeal ι R) ^ 2 := by
  classical
  rw [← ker_jetCubeHom, RingHom.mem_ker]
  funext c
  change jetCornerHom c (bezoutIdem a ^ 2 - bezoutIdem a) = 0
  rw [map_sub, map_pow, jetCornerHom_bezoutIdem]
  split_ifs <;> simp

end FirstOrderJetCRT

section NormalFormAndKernel

variable {ι R : Type*} [CommRing R]

/-- For a multilinear polynomial `f ∈ restrictDegree ι R 1`, the partial derivative `pderiv i f` at
a Boolean corner `a` equals the discrete difference `f(a[i := 1]) - f(a[i := 0])`. -/
theorem eval_bitPoint_pderiv_of_mem_restrictDegree [DecidableEq ι] {f : MvPolynomial ι R}
    (hf : f ∈ restrictDegree ι R 1) (i : ι) (a : ι → Bool) :
    eval (bitPoint a) (pderiv i f) =
      eval (bitPoint (Function.update a i true)) f -
        eval (bitPoint (Function.update a i false)) f := by
  have hsle : ∀ s ∈ f.support, s i ≤ 1 := fun s hs => (mem_restrictDegree _ _ _).1 hf s hs i
  have hlhs : eval (bitPoint a) (pderiv i f) =
      ∑ s ∈ f.support, eval (bitPoint a) (pderiv i (MvPolynomial.monomial s (f.coeff s))) := by
    rw [← map_sum, ← map_sum, ← f.as_sum]
  have hrhs : eval (bitPoint (Function.update a i true)) f -
      eval (bitPoint (Function.update a i false)) f =
      ∑ s ∈ f.support,
        (eval (bitPoint (Function.update a i true)) (MvPolynomial.monomial s (f.coeff s)) -
          eval (bitPoint (Function.update a i false)) (MvPolynomial.monomial s (f.coeff s))) := by
    rw [Finset.sum_sub_distrib, ← map_sum, ← map_sum, ← f.as_sum]
  rw [hlhs, hrhs]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hsi : s i ≤ 1 := hsle s hs
  have hprod_ne (b : Bool) :
      (∏ j ∈ s.support.erase i, bitPoint (R := R) (Function.update a i b) j ^ s j) =
        ∏ j ∈ s.support.erase i, bitPoint (R := R) a j ^ s j :=
    Finset.prod_congr rfl fun j hj => by
      simp [bitPoint, Function.update_of_ne (Finset.mem_erase.1 hj).1]
  by_cases h0 : s i = 0
  · have hi_not : i ∉ s.support := Finsupp.notMem_support_iff.2 h0
    rw [pderiv_monomial, h0, Nat.cast_zero, mul_zero, monomial_zero, map_zero, eval_monomial,
      eval_monomial, Finsupp.prod, Finsupp.prod]
    have heq (b : Bool) :
        (∏ j ∈ s.support, bitPoint (R := R) (Function.update a i b) j ^ s j) =
          ∏ j ∈ s.support, bitPoint (R := R) a j ^ s j :=
      Finset.prod_congr rfl fun j hj => by
        have hji : j ≠ i := fun h => hi_not (h ▸ hj)
        simp [bitPoint, Function.update_of_ne hji]
    rw [heq true, heq false, sub_self]
  · have h1 : s i = 1 := by omega
    have hi_mem : i ∈ s.support := Finsupp.mem_support_iff.2 h0
    have hsub_supp : (s - Finsupp.single i 1).support = s.support.erase i := by
      ext j
      rw [Finset.mem_erase, Finsupp.mem_support_iff, Finsupp.mem_support_iff, Finsupp.tsub_apply,
        Finsupp.single_apply]
      by_cases hji : j = i
      · subst hji; simp [h1]
      · simp [hji, Ne.symm hji]
    rw [pderiv_monomial, h1, Nat.cast_one, mul_one, eval_monomial, eval_monomial, eval_monomial,
      Finsupp.prod, Finsupp.prod, Finsupp.prod, hsub_supp,
      ← Finset.mul_prod_erase _ _ hi_mem, ← Finset.mul_prod_erase _ _ hi_mem,
      hprod_ne true, hprod_ne false]
    have hcongr :
        (∏ j ∈ s.support.erase i,
            bitPoint (R := R) a j ^ ((s - Finsupp.single i 1 : ι →₀ ℕ) j)) =
          ∏ j ∈ s.support.erase i, bitPoint (R := R) a j ^ s j :=
      Finset.prod_congr rfl fun j hj => by
        have hji : j ≠ i := (Finset.mem_erase.1 hj).1
        simp [Finsupp.tsub_apply, hji.symm]
    rw [hcongr]
    simp [bitPoint, bitVal, h1]

/-- Exact conormal jet `q_i(a) = (2 * a_i - 1) * (∂_i p(a) - Δ_i p(a))` over any commutative ring
`R`, where `Δ_i p(a) = p(a[i := 1]) - p(a[i := 0])`. -/
@[expose] noncomputable def conormalJet [DecidableEq ι] (p : MvPolynomial ι R) (i : ι)
    (a : ι → Bool) : R :=
  (2 * bitVal R (a i) - 1) *
    (eval (bitPoint a) (pderiv i p) -
      (eval (bitPoint (Function.update a i true)) p -
        eval (bitPoint (Function.update a i false)) p))

/-- Every polynomial `p` is congruent modulo `(boolIdeal ι R) ^ 2` to its canonical normal form
`multilinearExtension (fun a => eval (bitPoint a) p) +
  ∑ i, multilinearExtension (conormalJet p i) * (X i ^ 2 - X i)`. -/
theorem sub_boolIdealSq_normalForm_mem [Fintype ι] [DecidableEq ι] (p : MvPolynomial ι R) :
    p - (multilinearExtension (fun a => eval (bitPoint a) p) +
      ∑ i, multilinearExtension (conormalJet p i) * (X i ^ 2 - X i)) ∈ (boolIdeal ι R) ^ 2 := by
  let f₀ : MvPolynomial ι R := multilinearExtension (fun a => eval (bitPoint a) p)
  let q₀ : ι → MvPolynomial ι R := fun i => multilinearExtension (conormalJet p i)
  have hf₀ : f₀ ∈ restrictDegree ι R 1 := multilinearExtension_mem_restrictDegree _
  rw [← ker_jetCubeHom, RingHom.mem_ker]
  funext a
  change jetCornerHom a (p - (f₀ + ∑ i, q₀ i * (X i ^ 2 - X i))) = 0
  apply TrivSqZeroExt.ext
  · rw [map_sub, fst_sub, jetCornerHom_fst, jetCornerHom_fst, map_add, map_sum]
    have h0 : (∑ i, eval (bitPoint a) (q₀ i * (X i ^ 2 - X i))) = 0 :=
      Finset.sum_eq_zero fun i _ => by
        rw [map_mul, map_sub, map_pow, eval_X, bitPoint, bitVal_pow _ two_ne_zero, sub_self,
          mul_zero]
    rw [h0, add_zero, eval_multilinearExtension, sub_self, fst_zero]
  · funext j
    rw [map_sub, snd_sub, Pi.sub_apply, jetCornerHom_snd, jetCornerHom_snd, map_add, map_sum,
      map_add, map_sum]
    simp only [eval_pderiv_mul_X_sq_sub_X, sum_ite_eq', mem_univ, ↓reduceIte, q₀,
      eval_multilinearExtension]
    rw [eval_bitPoint_pderiv_of_mem_restrictDegree hf₀, eval_multilinearExtension,
      eval_multilinearExtension, conormalJet]
    rw [show (2 * bitVal R (a j) - 1) *
          (eval (bitPoint a) (pderiv j p) -
            (eval (bitPoint (Function.update a j true)) p -
              eval (bitPoint (Function.update a j false)) p)) *
          (2 * bitVal R (a j) - 1) =
        ((2 * bitVal R (a j) - 1) * (2 * bitVal R (a j) - 1)) *
          (eval (bitPoint a) (pderiv j p) -
            (eval (bitPoint (Function.update a j true)) p -
              eval (bitPoint (Function.update a j false)) p)) by ring,
      two_mul_bitVal_sub_one_mul_self, one_mul]
    simp [snd_zero]

/-- Any multilinear `(f, q)` normal form of `p` modulo `(boolIdeal ι R) ^ 2` is uniquely given by
`multilinearExtension` of values and `conormalJet`. -/
theorem eq_of_boolIdealSq_normalForm [Fintype ι] [DecidableEq ι] {p f : MvPolynomial ι R}
    {q : ι → MvPolynomial ι R} (hf : f ∈ restrictDegree ι R 1)
    (hq : ∀ i, q i ∈ restrictDegree ι R 1)
    (hmem : p - (f + ∑ i, q i * (X i ^ 2 - X i)) ∈ (boolIdeal ι R) ^ 2) :
    f = multilinearExtension (fun a => eval (bitPoint a) p) ∧
      ∀ i, q i = multilinearExtension (conormalJet p i) := by
  have hjet : ∀ a, jetCornerHom a (f + ∑ i, q i * (X i ^ 2 - X i)) = jetCornerHom a p := by
    rw [← ker_jetCubeHom, RingHom.mem_ker] at hmem
    intro a
    have h0 := congrFun hmem a
    change jetCornerHom a (p - (f + ∑ i, q i * (X i ^ 2 - X i))) = 0 at h0
    rw [map_sub, sub_eq_zero] at h0
    exact h0.symm
  have hf_eq : f = multilinearExtension (fun a => eval (bitPoint a) p) := by
    refine eq_of_mem_restrictDegree_of_forall_eval_bitPoint hf
      (multilinearExtension_mem_restrictDegree _) fun a => ?_
    have hfst := congrArg fst (hjet a)
    rw [jetCornerHom_fst, jetCornerHom_fst, map_add, map_sum] at hfst
    have hzero : (∑ i, eval (bitPoint a) (q i * (X i ^ 2 - X i))) = 0 :=
      Finset.sum_eq_zero fun i _ => by
        rw [map_mul, map_sub, map_pow, eval_X, bitPoint, bitVal_pow _ two_ne_zero, sub_self,
          mul_zero]
    rw [hzero, add_zero] at hfst
    rw [eval_multilinearExtension, hfst]
  refine ⟨hf_eq, fun j => eq_of_mem_restrictDegree_of_forall_eval_bitPoint (hq j)
    (multilinearExtension_mem_restrictDegree _) fun a => ?_⟩
  have hsnd := congrFun (congrArg snd (hjet a)) j
  rw [jetCornerHom_snd, jetCornerHom_snd, map_add, map_sum, map_add, map_sum] at hsnd
  simp only [eval_pderiv_mul_X_sq_sub_X, sum_ite_eq', mem_univ, ↓reduceIte] at hsnd
  rw [eval_bitPoint_pderiv_of_mem_restrictDegree hf, hf_eq, eval_multilinearExtension,
    eval_multilinearExtension] at hsnd
  rw [eval_multilinearExtension, conormalJet]
  calc
    eval (bitPoint a) (q j)
        = (2 * bitVal R (a j) - 1) * (eval (bitPoint a) (q j) * (2 * bitVal R (a j) - 1)) := by
          rw [show (2 * bitVal R (a j) - 1) * (eval (bitPoint a) (q j) * (2 * bitVal R (a j) - 1))
            = eval (bitPoint a) (q j) * ((2 * bitVal R (a j) - 1) * (2 * bitVal R (a j) - 1))
            by ring, two_mul_bitVal_sub_one_mul_self, mul_one]
    _ = (2 * bitVal R (a j) - 1) *
          (eval (bitPoint a) (pderiv j p) -
            (eval (bitPoint (Function.update a j true)) p -
              eval (bitPoint (Function.update a j false)) p)) := by
          rw [← hsnd]; ring

/-- **Canonical `R[x] / I_B²` normal form**: every polynomial `p` has a unique representation
`p ≡ f + ∑ i, q i * (X i ^ 2 - X i) (mod I_B²)` with multilinear `f` and `q i`. -/
theorem existsUnique_boolIdealSq_normalForm [Fintype ι] (p : MvPolynomial ι R) :
    ∃! fq : MvPolynomial ι R × (ι → MvPolynomial ι R),
      fq.1 ∈ restrictDegree ι R 1 ∧
      (∀ i, fq.2 i ∈ restrictDegree ι R 1) ∧
      p - (fq.1 + ∑ i, fq.2 i * (X i ^ 2 - X i)) ∈ (boolIdeal ι R) ^ 2 := by
  classical
  refine ⟨(multilinearExtension (fun a => eval (bitPoint a) p),
      fun i => multilinearExtension (conormalJet p i)),
    ⟨multilinearExtension_mem_restrictDegree _, fun _ => multilinearExtension_mem_restrictDegree _,
      sub_boolIdealSq_normalForm_mem p⟩, ?_⟩
  rintro ⟨f, q⟩ ⟨hf, hq, hmem⟩
  obtain ⟨hf_eq, hq_eq⟩ := eq_of_boolIdealSq_normalForm hf hq hmem
  exact Prod.ext hf_eq (funext hq_eq)

/-- Over any field `K` and finite index type `ι`, the quotient `K[x] / I_B²` has `K`-dimension
`(|ι| + 1) * 2 ^ |ι|`. -/
theorem finrank_boolIdealSq_quotient (ι K : Type*) [Field K] [Fintype ι] :
    Module.finrank K (MvPolynomial ι K ⧸ (boolIdeal ι K) ^ 2) =
      (Fintype.card ι + 1) * 2 ^ Fintype.card ι := by
  classical
  let e : ((ι → Bool) → TrivSqZeroExt K (ι → K)) ≃ₗ[K]
      ((ι → Bool) → K) × (((ι → Bool) × ι) → K) :=
    { toFun := fun g => (fun a => (g a).fst, fun p => (g p.1).snd p.2)
      invFun := fun q a => inl (q.1 a) + inr fun i => q.2 (a, i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun g => funext fun a => by ext <;> simp
      right_inv := fun p => Prod.ext (funext fun _ => by simp) (funext fun _ => by simp) }
  rw [(boolIdealSqCRTEquiv ι K).toLinearEquiv.finrank_eq, e.finrank_eq, Module.finrank_prod,
    Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
    Fintype.card_prod, Fintype.card_fun, Fintype.card_bool]
  ring

/-- **Unconstrained mixed `I_B²` kernel witness**: for `i ≠ j`, the mixed product
`(X i ^ 2 - X i) * (X j ^ 2 - X j)` lies in `(boolIdeal ι R) ^ 2` (hence is killed by
`jetCubeHom`), yet its mixed second partial derivative at every Boolean corner `a` is the unit
`(2 * a_i - 1) * (2 * a_j - 1)` (nonzero over every nontrivial commutative ring `R`). -/
theorem mixed_boolIdeal_sq_pderiv [DecidableEq ι] {i j : ι} (hij : i ≠ j) :
    let rMix : MvPolynomial ι R := (X i ^ 2 - X i) * (X j ^ 2 - X j)
    rMix ∈ (boolIdeal ι R) ^ 2 ∧
      jetCubeHom ι R rMix = 0 ∧
      ∀ a : ι → Bool,
        eval (bitPoint a) (pderiv i (pderiv j rMix)) =
          (2 * bitVal R (a i) - 1) * (2 * bitVal R (a j) - 1) := by
  intro rMix
  have hmem : rMix ∈ (boolIdeal ι R) ^ 2 := by
    rw [sq]
    exact Ideal.mul_mem_mul (X_sq_sub_X_mem_boolIdeal ι R i) (X_sq_sub_X_mem_boolIdeal ι R j)
  have hjet : jetCubeHom ι R rMix = 0 := by
    funext a
    change jetCornerHom a rMix = 0
    rw [map_mul]
    ext
    · rw [fst_mul, jetCornerHom_fst, jetCornerHom_fst]
      simp [bitPoint, bitVal_pow _ two_ne_zero]
    · rw [snd_mul, jetCornerHom_fst, jetCornerHom_fst]
      simp [bitPoint, bitVal_pow _ two_ne_zero]
  have hpdj : pderiv j rMix = (X i ^ 2 - X i) * (2 * X j - 1) := by
    simp only [rMix, pderiv_mul, map_sub, pderiv_pow, pderiv_X_self, pderiv_X_of_ne hij]
    ring
  have hpdij : pderiv i (pderiv j rMix) = (2 * X i - 1) * (2 * X j - 1) := by
    rw [hpdj]
    simp only [pderiv_mul, map_sub, pderiv_pow, pderiv_one, pderiv_X_self,
      pderiv_X_of_ne hij.symm]
    have h2 : pderiv i (2 : MvPolynomial ι R) = 0 := by
      rw [show (2 : MvPolynomial ι R) = C 2 from rfl, pderiv_C]
    rw [h2]
    ring
  refine ⟨hmem, hjet, fun a => ?_⟩
  rw [hpdij]
  simp [bitPoint]

/-- Contrast with Frobenius powers: whenever `(p : R) = 0` (e.g. `CharP R p`), every partial
derivative of `(X i ^ 2 - X i) ^ p` vanishes identically. -/
theorem frobenius_boolIdeal_pderiv_eq_zero {p : ℕ} (hp : (p : R) = 0) (i j : ι) :
    pderiv j ((X i ^ 2 - X i : MvPolynomial ι R) ^ p) = 0 := by
  rw [pderiv_pow, show (p : MvPolynomial ι R) = C (p : R) from rfl, hp, map_zero, zero_mul,
    zero_mul]

end NormalFormAndKernel

end Cslib.BitString
