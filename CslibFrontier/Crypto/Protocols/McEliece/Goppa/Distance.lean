/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.McEliece.Goppa.Basic
public import CslibFrontier.Foundations.Data.Code.Basic
public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryField
import CslibFrontier.Foundations.Data.Code.Linear
import CslibFrontier.Foundations.Data.Code.SyndromeDecoding
import CslibFrontier.Foundations.Data.ZMod.Two
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.Perfect

/-!
# Binary Goppa Code Distance Doubling (`d_min ≥ 2t + 1`) and Defensive Counterexamples

This module proves the classic **binary Goppa distance doubling theorem**
(`d_min(Γ(L, g)) ≥ 2t + 1`) for separable / square-free / irreducible Goppa polynomials `g` over
characteristic-`2` fields [MacWilliamsSloane1977], establishes unique bounded-distance syndrome
decoding up to weight `t`, and provides two concrete defensive counterexamples certifying sharpness
of both the decoding radius and the square-freeness hypothesis:

1. **Characteristic-2 derivative doubling (`derivative_derivative_eq_zero`,
   `sq_dvd_derivative_of_dvd_of_separable`)**: over any commutative ring of characteristic `2`, the
   second formal derivative vanishes identically (`derivative (derivative p) = 0`). Consequently,
   if `g` is separable (`IsCoprime g (derivative g)`) and `g ∣ derivative p`, differentiating
   `derivative p = g * q` yields `g ∣ derivative g * q`, hence `g ∣ q` and `g ^ 2 ∣ derivative p`.
2. **Minimum distance doubling (`le_minDist_goppaCode_of_separable`,
   `le_minDist_goppaCode_of_squarefree`, `le_minDist_goppaCode_of_irreducible`)**: for every
   nonzero codeword `c ∈ goppaCode P`, `P.poly ^ 2 ∣ derivative (errorLocator P c)` and
   `derivative (errorLocator P c) ≠ 0`, yielding
   `2 * P.poly.natDegree ≤ (derivative (errorLocator P c)).natDegree < hammingNorm c`,
   i.e., `2 * P.poly.natDegree + 1 ≤ hammingNorm c`. Over any finite characteristic-`2` field
   (including `BinaryField m`), `Squarefree P.poly` and `Irreducible P.poly` both imply
   `P.poly.Separable`.
3. **Unique bounded-distance syndrome decoding (`goppaSyndrome_injOn_ball`)**: distinct binary
   errors of Hamming weight `≤ P.poly.natDegree` have distinct Goppa syndromes.
4. **Defensive counterexample 1 — non-square-free binary Goppa code (`nonSquarefreeGoppaParams`,
   `minDist_nonSquarefreeGoppaCode_lt_two_mul_add_one`)**: over `BinaryField 2` (`𝔽₄`), with
   support `L = ![1, α, α + 1]` and `g(X) = X^2` (`t = 2`, not square-free), the all-ones word
   `![1, 1, 1]` lies in `Γ(L, X^2)` and has weight `3 < 5 = 2t + 1`, showing that
   square-freeness / separability is load-bearing for distance doubling.
5. **Defensive counterexample 2 — weight-`(t + 1)` syndrome ambiguity
   (`exists_syndrome_collision_of_codeword_weight`,
   `irreducibleGoppa3_weight_two_syndrome_collision`)**: on any binary linear code with a codeword
   of weight `2t + 1` (instantiated on the irreducible binary Goppa code `Γ(![1, α, α + 1], X)`
   over `BinaryField 2` with `t = 1`, `d_min = 3`), there exist distinct errors of weights `t` and
   `t + 1` sharing the same syndrome, so no decoder can uniquely decode weight `t + 1`.

## Main results

* `Cslib.Crypto.Protocols.McEliece.Goppa.sq_dvd_derivative_of_dvd_of_separable`:
  `g ∣ derivative p → g ^ 2 ∣ derivative p` for separable `g` in characteristic `2`.
* `Cslib.Crypto.Protocols.McEliece.Goppa.le_minDist_goppaCode`: general lower bound
  `d_min ≥ deg(g) + 1`.
* `Cslib.Crypto.Protocols.McEliece.Goppa.le_minDist_goppaCode_of_separable`,
  `.le_minDist_goppaCode_of_squarefree`, `.le_minDist_goppaCode_of_irreducible`:
  binary Goppa distance doubling `d_min ≥ 2 * deg(g) + 1`.
* `Cslib.Crypto.Protocols.McEliece.Goppa.goppaSyndrome_injOn_ball`: unique syndrome decoding up
  to weight `deg(g)`.
* `Cslib.Crypto.Protocols.McEliece.Goppa.minDist_nonSquarefreeGoppaCode_lt_two_mul_add_one`:
  concrete non-square-free counterexample refuting `d_min ≥ 2t + 1`.
* `Cslib.Crypto.Protocols.McEliece.Goppa.exists_syndrome_collision_of_codeword_weight`,
  `.irreducibleGoppa3_weight_two_syndrome_collision`: weight-`(t + 1)` ambiguity witnesses.

## References

* [F. J. MacWilliams, N. J. A. Sloane, *The Theory of Error-Correcting Codes*]
  [MacWilliamsSloane1977], Ch. 12, §3, Theorem 6 (binary Goppa distance doubling; internal page
  locator not verified).
-/

public section

namespace Cslib.Crypto.Protocols.McEliece.Goppa

open Polynomial Finset Cslib.Code

/-! ### Characteristic-2 derivative doubling -/

/-- Over any commutative ring of characteristic `2`, the second formal derivative of every
polynomial vanishes identically. -/
theorem derivative_derivative_eq_zero {R : Type*} [CommRing R] [CharP R 2] (p : R[X]) :
    derivative (derivative p) = 0 := by
  ext k
  simp only [Polynomial.coeff_derivative, Polynomial.coeff_zero]
  have heven : 2 ∣ (k + 1) * (k + 2) :=
    even_iff_two_dvd.mp (Nat.even_mul_succ_self (k + 1))
  have hcast : (((k + 1) * (k + 2) : ℕ) : R) = 0 :=
    (CharP.cast_eq_zero_iff R 2 _).mpr heven
  calc
    p.coeff (k + 1 + 1) * ((k + 1 : ℕ) + 1 : R) * ((k : R) + 1)
        = p.coeff (k + 1 + 1) * (((k + 1) * (k + 2) : ℕ) : R) := by
          push_cast
          ring
    _ = 0 := by rw [hcast, mul_zero]

/-- **Characteristic-2 separable divisor doubling**: if `g` is separable over a characteristic-`2`
field and `g ∣ derivative p`, then `g ^ 2 ∣ derivative p`. -/
theorem sq_dvd_derivative_of_dvd_of_separable {F : Type*} [Field F] [CharP F 2]
    {g p : F[X]} (hg : g.Separable) (hdvd : g ∣ derivative p) :
    g ^ 2 ∣ derivative p := by
  obtain ⟨q, hq⟩ := hdvd
  have hzero : derivative g * q + g * derivative q = 0 := by
    rw [← Polynomial.derivative_mul, ← hq, derivative_derivative_eq_zero]
  have hdvd_mul : g ∣ derivative g * q := by
    refine ⟨-derivative q, ?_⟩
    have heq := eq_neg_of_add_eq_zero_left hzero
    rw [heq]
    ring
  have hdvd_q : g ∣ q := hg.dvd_of_dvd_mul_left hdvd_mul
  obtain ⟨r, rfl⟩ := hdvd_q
  refine ⟨r, ?_⟩
  rw [hq]
  ring

/-! ### General (`d_min ≥ t + 1`) and doubled (`d_min ≥ 2t + 1`) Goppa distance bounds -/

section DistanceBounds

variable {F : Type*} [Field F] [CharP F 2] {n : ℕ}

omit [CharP F 2] in
private theorem natDegree_derivative_errorLocator_lt (P : GoppaParams F n) {c : Fin n → ZMod 2}
    (hc : c ≠ 0) :
    (derivative (errorLocator P c)).natDegree < hammingNorm c := by
  have hpos : 0 < (errorLocator P c).natDegree := by
    rw [natDegree_errorLocator]
    exact Nat.pos_of_ne_zero (hammingNorm_ne_zero_iff.mpr hc)
  have hlt := Polynomial.natDegree_derivative_lt (p := errorLocator P c) (by omega)
  rwa [natDegree_errorLocator] at hlt

/-- **General Goppa weight bound (`wt(c) ≥ deg(g) + 1`)**: every nonzero binary codeword of
`Γ(L, g)` has Hamming weight at least `P.poly.natDegree + 1` (without requiring square-freeness). -/
theorem natDegree_add_one_le_hammingNorm (P : GoppaParams F n) {c : Fin n → ZMod 2}
    (hc : c ∈ goppaCode P) (hne : c ≠ 0) :
    P.poly.natDegree + 1 ≤ hammingNorm c := by
  have hdvd := poly_dvd_derivative_errorLocator P hc
  have hder_ne := derivative_errorLocator_ne_zero P hne
  have hle := Polynomial.natDegree_le_of_dvd hdvd hder_ne
  have hlt := natDegree_derivative_errorLocator_lt P hne
  omega

/-- General minimum distance lower bound `d_min(Γ(L, g)) ≥ deg(g) + 1`. -/
theorem le_minDist_goppaCode (P : GoppaParams F n) :
    ((P.poly.natDegree + 1 : ℕ) : ℕ∞) ≤ minDist (goppaCode P : Set (Fin n → ZMod 2)) := by
  rw [le_minDist_iff_hammingNorm]
  intro c hc hne
  exact Nat.cast_le.mpr (natDegree_add_one_le_hammingNorm P hc hne)

/-- **Binary Goppa distance doubling (word form)**: when `P.poly` is separable over a field of
characteristic `2`, every nonzero codeword `c ∈ goppaCode P` satisfies
`2 * P.poly.natDegree + 1 ≤ hammingNorm c`. -/
theorem two_mul_natDegree_add_one_le_hammingNorm_of_separable (P : GoppaParams F n)
    (hsep : P.poly.Separable) {c : Fin n → ZMod 2} (hc : c ∈ goppaCode P) (hne : c ≠ 0) :
    2 * P.poly.natDegree + 1 ≤ hammingNorm c := by
  have hdvd : P.poly ^ 2 ∣ derivative (errorLocator P c) :=
    sq_dvd_derivative_of_dvd_of_separable hsep (poly_dvd_derivative_errorLocator P hc)
  have hder_ne := derivative_errorLocator_ne_zero P hne
  have hle : (P.poly ^ 2).natDegree ≤ (derivative (errorLocator P c)).natDegree :=
    Polynomial.natDegree_le_of_dvd hdvd hder_ne
  rw [Polynomial.natDegree_pow] at hle
  have hlt := natDegree_derivative_errorLocator_lt P hne
  omega

/-- **Binary Goppa distance doubling theorem (`d_min(Γ(L, g)) ≥ 2t + 1`)** for any separable
Goppa polynomial `g` over a field of characteristic `2`. -/
theorem le_minDist_goppaCode_of_separable (P : GoppaParams F n) (hsep : P.poly.Separable) :
    ((2 * P.poly.natDegree + 1 : ℕ) : ℕ∞) ≤ minDist (goppaCode P : Set (Fin n → ZMod 2)) := by
  rw [le_minDist_iff_hammingNorm]
  intro c hc hne
  exact Nat.cast_le.mpr (two_mul_natDegree_add_one_le_hammingNorm_of_separable P hsep hc hne)

/-- **Binary Goppa distance doubling for square-free polynomials over finite fields `𝔽_{2^m}`**:
every finite field is perfect, so `Squarefree P.poly` implies `P.poly.Separable` and
`d_min(Γ(L, g)) ≥ 2 * deg(g) + 1`. -/
theorem le_minDist_goppaCode_of_squarefree [Finite F] (P : GoppaParams F n)
    (hsq : Squarefree P.poly) :
    ((2 * P.poly.natDegree + 1 : ℕ) : ℕ∞) ≤ minDist (goppaCode P : Set (Fin n → ZMod 2)) :=
  le_minDist_goppaCode_of_separable P (PerfectField.separable_iff_squarefree.mpr hsq)

/-- **Binary irreducible Goppa code distance doubling theorem (`d_min(Γ(L, g)) ≥ 2t + 1`)** over
any finite field `𝔽_{2^m}` (`[Finite F] [CharP F 2]`). -/
theorem le_minDist_goppaCode_of_irreducible [Finite F] (P : GoppaParams F n)
    (hirr : Irreducible P.poly) :
    ((2 * P.poly.natDegree + 1 : ℕ) : ℕ∞) ≤ minDist (goppaCode P : Set (Fin n → ZMod 2)) :=
  le_minDist_goppaCode_of_squarefree P hirr.squarefree

/-- **Unique bounded-distance syndrome decoding up to weight `t = deg(g)`**: distinct binary errors
of Hamming weight `≤ P.poly.natDegree` have distinct Goppa syndromes whenever `P.poly.Separable`. -/
theorem goppaSyndrome_injOn_ball (P : GoppaParams F n) (hsep : P.poly.Separable) :
    Set.InjOn (goppaSyndrome P) {e : Fin n → ZMod 2 | hammingNorm e ≤ P.poly.natDegree} := by
  refine injOn_syndrome_of_two_mul_lt_minDist (C := (goppaCode P : Set (Fin n → ZMod 2))) ?_ ?_
  · intro x y
    have hsub : x - y = x + y := by
      ext i
      exact CharTwo.sub_eq_add (x i) (y i)
    simp only [SetLike.mem_coe, mem_goppaCode, hsub, goppaSyndrome_add, CharTwo.add_eq_zero]
  · have hd := le_minDist_goppaCode_of_separable P hsep
    refine lt_of_lt_of_le ?_ hd
    exact_mod_cast Nat.lt_succ_self (2 * P.poly.natDegree)

end DistanceBounds

/-! ### Defensive counterexamples: non-square-free Goppa code & weight-`(t + 1)` ambiguity -/

section Counterexamples

/-- The root `α` of `X^2 + X + 1` in `𝔽₄ = BinaryField 2`. -/
@[expose] noncomputable def gf4Alpha : BinaryField 2 :=
  AdjoinRoot.root (leastIrreducible 2)

private theorem leastIrreducible_two :
    leastIrreducible 2 = (X ^ 2 + X + 1 : (ZMod 2)[X]) := by
  obtain ⟨m, hm4, hm8, hcode, _⟩ := exists_code_leastIrreducible (p := 2) (by decide)
  have hirr := irreducible_leastIrreducible 2
  have hnoRoot : ∀ x : ZMod 2, (leastIrreducible 2).eval x ≠ 0 := by
    intro x hx
    have hdeg := natDegree_leastIrreducible (p := 2) (by decide)
    have hlin : (X - C x) ∣ leastIrreducible 2 := Polynomial.dvd_iff_isRoot.mpr hx
    obtain ⟨q, hq⟩ := hlin
    rcases hirr.isUnit_or_isUnit hq with h1 | h2
    · have := Polynomial.natDegree_eq_zero_of_isUnit h1
      rw [Polynomial.natDegree_X_sub_C] at this
      omega
    · have hq0 := Polynomial.natDegree_eq_zero_of_isUnit h2
      have hqne : q ≠ 0 := h2.ne_zero
      have hlinne : (X - C x : (ZMod 2)[X]) ≠ 0 := (Polynomial.monic_X_sub_C x).ne_zero
      have hdm : (leastIrreducible 2).natDegree = (X - C x).natDegree + q.natDegree := by
        rw [hq, Polynomial.natDegree_mul hlinne hqne]
      rw [hdeg, Polynomial.natDegree_X_sub_C, hq0] at hdm
      omega
  have hm7 : m = 7 := by
    have hcases : m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · exfalso
      apply hnoRoot 0
      rw [hcode, show polyOfCode 4 = X ^ 2 by
        rw [show (4 : ℕ) = 2 * 2 by decide, polyOfCode_two_mul, polyOfCode_two]
        ring]
      simp
    · exfalso
      apply hnoRoot 1
      rw [hcode, show polyOfCode 5 = 1 + X ^ 2 by
        rw [show (5 : ℕ) = 2 * 2 + 1 by decide, polyOfCode_two_mul_add_one, polyOfCode_two]
        ring]
      simp [CharTwo.add_self_eq_zero]
    · exfalso
      apply hnoRoot 0
      rw [hcode, show polyOfCode 6 = X * (1 + X) by
        rw [show (6 : ℕ) = 2 * 3 by decide, polyOfCode_two_mul, polyOfCode_three]]
      simp
    · rfl
  rw [hcode, hm7, show (7 : ℕ) = 2 * 3 + 1 by decide, polyOfCode_two_mul_add_one, polyOfCode_three]
  ring

private theorem gf4Alpha_sq_add : gf4Alpha ^ 2 + gf4Alpha + 1 = 0 := by
  have h := congrArg (Polynomial.eval₂ (algebraMap (ZMod 2) (BinaryField 2)) gf4Alpha)
    leastIrreducible_two
  have hroot : Polynomial.eval₂ (algebraMap (ZMod 2) (BinaryField 2)) gf4Alpha
      (leastIrreducible 2) = 0 := AdjoinRoot.eval₂_root (leastIrreducible 2)
  rw [hroot] at h
  simpa only [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
    Polynomial.eval₂_one] using h.symm

private theorem gf4Alpha_ne_zero : gf4Alpha ≠ 0 := by
  intro h
  have h0 := gf4Alpha_sq_add
  rw [h] at h0
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, zero_add,
    one_ne_zero] at h0

private theorem gf4Alpha_ne_one : gf4Alpha ≠ 1 := by
  intro h
  have h0 := gf4Alpha_sq_add
  rw [h, one_pow, CharTwo.add_self_eq_zero, zero_add] at h0
  exact one_ne_zero h0

private theorem gf4Alpha_add_one_ne_zero : gf4Alpha + 1 ≠ 0 := by
  intro h
  exact gf4Alpha_ne_one ((CharTwo.add_eq_zero.mp h))

private theorem gf4Alpha_mul_add_one : gf4Alpha * (gf4Alpha + 1) = 1 := by
  have h0 := gf4Alpha_sq_add
  have h1 : gf4Alpha * (gf4Alpha + 1) + 1 = gf4Alpha ^ 2 + gf4Alpha + 1 := by ring
  rw [h0] at h1
  exact CharTwo.add_eq_zero.mp h1

private theorem gf4Alpha_inv : gf4Alpha⁻¹ = gf4Alpha + 1 :=
  inv_eq_of_mul_eq_one_right gf4Alpha_mul_add_one

private theorem gf4Alpha_add_one_inv : (gf4Alpha + 1)⁻¹ = gf4Alpha :=
  inv_eq_of_mul_eq_one_left gf4Alpha_mul_add_one

private theorem gf4Alpha_add_one_ne_one : gf4Alpha + 1 ≠ 1 := by
  intro h
  have h0 : gf4Alpha = 0 := by
    have := congrArg (· + 1) h
    simpa only [add_assoc, CharTwo.add_self_eq_zero, add_zero] using this
  exact gf4Alpha_ne_zero h0

private theorem gf4Alpha_ne_add_one : gf4Alpha ≠ gf4Alpha + 1 := by
  intro h
  have h0 : (0 : BinaryField 2) = 1 := by
    have := congrArg (gf4Alpha + ·) h
    simpa only [← add_assoc, CharTwo.add_self_eq_zero, zero_add] using this
  exact one_ne_zero h0.symm

/-- Distinct support `L = ![1, α, α + 1]` consisting of the three nonzero elements of `𝔽₄`. -/
@[expose] noncomputable def gf4NonzeroSupport : Fin 3 ↪ BinaryField 2 where
  toFun := ![1, gf4Alpha, gf4Alpha + 1]
  inj' i j h := by
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd h.symm gf4Alpha_ne_one
    · exact absurd h.symm gf4Alpha_add_one_ne_one
    · exact absurd h gf4Alpha_ne_one
    · rfl
    · exact absurd h gf4Alpha_ne_add_one
    · exact absurd h gf4Alpha_add_one_ne_one
    · exact absurd h.symm gf4Alpha_ne_add_one
    · rfl

private theorem gf4NonzeroSupport_zero : gf4NonzeroSupport 0 = 1 := rfl
private theorem gf4NonzeroSupport_one : gf4NonzeroSupport 1 = gf4Alpha := rfl
private theorem gf4NonzeroSupport_two : gf4NonzeroSupport 2 = gf4Alpha + 1 := rfl

/-- **Non-square-free binary Goppa code witness**: over `BinaryField 2` (`𝔽₄`), support
`L = ![1, α, α + 1]` and `g(X) = X^2` (`t = 2`). -/
@[expose] noncomputable def nonSquarefreeGoppaParams : GoppaParams (BinaryField 2) 3 where
  support := gf4NonzeroSupport
  poly := X ^ 2
  poly_ne_zero := pow_ne_zero 2 Polynomial.X_ne_zero
  eval_ne_zero i := by
    fin_cases i
    · change ((X ^ 2 : (BinaryField 2)[X]).eval (gf4NonzeroSupport 0)) ≠ 0
      rw [gf4NonzeroSupport_zero, Polynomial.eval_pow, Polynomial.eval_X, one_pow]
      exact one_ne_zero
    · change ((X ^ 2 : (BinaryField 2)[X]).eval (gf4NonzeroSupport 1)) ≠ 0
      rw [gf4NonzeroSupport_one, Polynomial.eval_pow, Polynomial.eval_X]
      exact pow_ne_zero 2 gf4Alpha_ne_zero
    · change ((X ^ 2 : (BinaryField 2)[X]).eval (gf4NonzeroSupport 2)) ≠ 0
      rw [gf4NonzeroSupport_two, Polynomial.eval_pow, Polynomial.eval_X]
      exact pow_ne_zero 2 gf4Alpha_add_one_ne_zero

/-- `nonSquarefreeGoppaParams.poly = X^2` is not square-free. -/
theorem not_squarefree_nonSquarefreeGoppaParams : ¬ Squarefree nonSquarefreeGoppaParams.poly := by
  intro hsq
  have hunit : IsUnit (X : (BinaryField 2)[X]) := hsq X (by
    change X * X ∣ X ^ 2
    rw [sq])
  have h0 := Polynomial.natDegree_eq_zero_of_isUnit hunit
  rw [Polynomial.natDegree_X] at h0
  omega

private theorem divByMonic_X_sq_sub_C {F : Type*} [Field F] (a : F) :
    (X ^ 2 : F[X]) /ₘ (X - C a) = X + C a := by
  have hq : (X ^ 2 : F[X]) = (X - C a) * (X + C a) + C (a ^ 2) := by
    rw [map_pow]
    ring
  have hmonic := Polynomial.monic_X_sub_C a
  have hmod := Polynomial.modByMonic_add_div (X ^ 2 : F[X]) (X - C a)
  rw [Polynomial.modByMonic_X_sub_C_eq_C_eval, Polynomial.eval_pow, Polynomial.eval_X] at hmod
  have heq : (X - C a) * ((X ^ 2 : F[X]) /ₘ (X - C a)) = (X - C a) * (X + C a) := by
    have h1 : (X - C a) * ((X ^ 2 : F[X]) /ₘ (X - C a)) = X ^ 2 - C (a ^ 2) :=
      eq_sub_of_add_eq' hmod
    have h2 : (X - C a) * (X + C a) = X ^ 2 - C (a ^ 2) := eq_sub_of_add_eq hq.symm
    exact h1.trans h2.symm
  exact mul_left_cancel₀ hmonic.ne_zero heq

/-- The all-ones word `![1, 1, 1]` of Hamming weight `3` belongs to `Γ(L, X^2)` over `𝔽₄`. -/
theorem allOnes_mem_nonSquarefreeGoppaCode :
    (fun _ : Fin 3 => (1 : ZMod 2)) ∈ goppaCode nonSquarefreeGoppaParams := by
  rw [mem_goppaCode]
  unfold goppaSyndrome invLinearMod
  rw [Fin.sum_univ_three]
  simp only [nonSquarefreeGoppaParams, gf4NonzeroSupport_zero, gf4NonzeroSupport_one,
    gf4NonzeroSupport_two, divByMonic_X_sq_sub_C]
  simp only [map_one, one_mul, Polynomial.eval_pow, Polynomial.eval_X, CharTwo.neg_eq, inv_one,
    one_pow]
  have hsq1 : (gf4Alpha + 1) ^ 2 = gf4Alpha := by
    rw [add_sq, mul_one, two_mul, CharTwo.add_self_eq_zero, add_zero, one_pow]
    have h := gf4Alpha_sq_add
    have := congrArg (· + gf4Alpha) h
    simpa only [add_assoc, CharTwo.add_self_eq_zero, add_zero, add_comm gf4Alpha, zero_add] using
      this
  have hsq2 : gf4Alpha ^ 2 = gf4Alpha + 1 := by
    have h := gf4Alpha_sq_add
    have := congrArg (· + (gf4Alpha + 1)) h
    simpa only [add_assoc, CharTwo.add_self_eq_zero, add_zero, zero_add] using this
  rw [hsq1, hsq2, gf4Alpha_inv, gf4Alpha_add_one_inv]
  ext k
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C,
    Polynomial.coeff_one, Polynomial.coeff_zero]
  by_cases hk0 : k = 0 <;> by_cases hk1 : k = 1
  · omega
  · subst hk0
    simp only [↓reduceIte, zero_ne_one, zero_add]
    have hmul1 : gf4Alpha * gf4Alpha = gf4Alpha + 1 := by rw [← sq, hsq2]
    have hmul2 : (gf4Alpha + 1) * (gf4Alpha + 1) = gf4Alpha := by rw [← sq, hsq1]
    rw [hmul1, hmul2]
    calc
      (1 : BinaryField 2) + (gf4Alpha + 1) + gf4Alpha
          = (1 + 1) + (gf4Alpha + gf4Alpha) := by ring
      _ = 0 := by rw [CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, add_zero]
  · subst hk1
    simp only [↓reduceIte, one_ne_zero, mul_one, add_zero]
    calc
      (1 : BinaryField 2) + gf4Alpha + (gf4Alpha + 1)
          = (1 + 1) + (gf4Alpha + gf4Alpha) := by ring
      _ = 0 := by rw [CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, add_zero]
  · simp only [hk0, hk1, ↓reduceIte, mul_zero, add_zero]

/-- **Defensive counterexample (square-freeness is load-bearing)**: for `g(X) = X^2` (`t = 2`)
over `BinaryField 2`, `d_min(Γ(L, X^2)) ≤ 3 < 5 = 2 * deg(g) + 1`. -/
theorem minDist_nonSquarefreeGoppaCode_lt_two_mul_add_one :
    minDist (goppaCode nonSquarefreeGoppaParams : Set (Fin 3 → ZMod 2)) <
      ((2 * nonSquarefreeGoppaParams.poly.natDegree + 1 : ℕ) : ℕ∞) := by
  have hne : (fun _ : Fin 3 => (1 : ZMod 2)) ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    exact one_ne_zero h0
  have hle := minDist_le_hammingDist (C := (goppaCode nonSquarefreeGoppaParams : Set _))
    allOnes_mem_nonSquarefreeGoppaCode (goppaCode nonSquarefreeGoppaParams).zero_mem hne
  have hwt : hammingDist (fun _ : Fin 3 => (1 : ZMod 2)) 0 = 3 := by decide
  have hdeg : nonSquarefreeGoppaParams.poly.natDegree = 2 := by
    change (X ^ 2 : (BinaryField 2)[X]).natDegree = 2
    exact Polynomial.natDegree_X_pow 2
  rw [hwt] at hle
  rw [hdeg]
  exact lt_of_le_of_lt hle (by decide)

/-- **Irreducible binary Goppa code witness**: over `BinaryField 2` (`𝔽₄`), support
`L = ![1, α, α + 1]` and monic irreducible `g(X) = X` (`t = 1`), giving the `[3, 1, 3]` binary
irreducible Goppa code. -/
@[expose] noncomputable def irreducibleGoppa3Params : GoppaParams (BinaryField 2) 3 where
  support := gf4NonzeroSupport
  poly := X
  poly_ne_zero := Polynomial.X_ne_zero
  eval_ne_zero i := by
    fin_cases i
    · change ((X : (BinaryField 2)[X]).eval (gf4NonzeroSupport 0)) ≠ 0
      rw [gf4NonzeroSupport_zero, Polynomial.eval_X]
      exact one_ne_zero
    · change ((X : (BinaryField 2)[X]).eval (gf4NonzeroSupport 1)) ≠ 0
      rw [gf4NonzeroSupport_one, Polynomial.eval_X]
      exact gf4Alpha_ne_zero
    · change ((X : (BinaryField 2)[X]).eval (gf4NonzeroSupport 2)) ≠ 0
      rw [gf4NonzeroSupport_two, Polynomial.eval_X]
      exact gf4Alpha_add_one_ne_zero

/-- `irreducibleGoppa3Params.poly = X` is irreducible over `BinaryField 2`. -/
theorem irreducible_irreducibleGoppa3Params : Irreducible irreducibleGoppa3Params.poly :=
  Polynomial.irreducible_X

private theorem divByMonic_X_sub_C {F : Type*} [Field F] (a : F) :
    (X : F[X]) /ₘ (X - C a) = 1 := by
  have hmonic := Polynomial.monic_X_sub_C a
  have hmod := Polynomial.modByMonic_add_div (X : F[X]) (X - C a)
  rw [Polynomial.modByMonic_X_sub_C_eq_C_eval, Polynomial.eval_X] at hmod
  have heq : (X - C a) * ((X : F[X]) /ₘ (X - C a)) = (X - C a) * 1 := by
    rw [mul_one]
    exact eq_sub_of_add_eq' hmod
  exact mul_left_cancel₀ hmonic.ne_zero heq

/-- The all-ones word `![1, 1, 1]` of weight `3 = 2 * 1 + 1` lies in `Γ(L, X)`. -/
theorem allOnes_mem_irreducibleGoppa3Code :
    (fun _ : Fin 3 => (1 : ZMod 2)) ∈ goppaCode irreducibleGoppa3Params := by
  rw [mem_goppaCode]
  unfold goppaSyndrome invLinearMod
  rw [Fin.sum_univ_three]
  simp only [irreducibleGoppa3Params, gf4NonzeroSupport_zero, gf4NonzeroSupport_one,
    gf4NonzeroSupport_two, divByMonic_X_sub_C]
  simp only [mul_one, map_one, one_mul, Polynomial.eval_X, CharTwo.neg_eq, inv_one, gf4Alpha_inv,
    gf4Alpha_add_one_inv]
  rw [← Polynomial.C_1, ← map_add, ← map_add]
  have hsum : (1 : BinaryField 2) + (gf4Alpha + 1) + gf4Alpha = 0 := by
    calc
      (1 : BinaryField 2) + (gf4Alpha + 1) + gf4Alpha
          = (1 + 1) + (gf4Alpha + gf4Alpha) := by ring
      _ = 0 := by rw [CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, add_zero]
  rw [hsum, map_zero]

/-- **General weight-`(t + 1)` syndrome collision theorem**: whenever a binary code `C` contains a
codeword `c` of Hamming weight `2 * t + 1`, splitting its support into a subset of size `t` and its
complement of size `t + 1` produces distinct error vectors `e₁, e₂` of weights `t` and `t + 1` with
`e₁ - e₂ ∈ C`, so no bounded-distance syndrome decoder can uniquely decode weight `t + 1`. -/
theorem exists_syndrome_collision_of_codeword_weight {n t : ℕ}
    {C : Submodule (ZMod 2) (Fin n → ZMod 2)} {c : Fin n → ZMod 2}
    (hc : c ∈ C) (hwt : hammingNorm c = 2 * t + 1) :
    ∃ e₁ e₂ : Fin n → ZMod 2, e₁ ≠ e₂ ∧ hammingNorm e₁ = t ∧ hammingNorm e₂ = t + 1 ∧
      e₁ - e₂ ∈ C := by
  let S := Finset.univ.filter (fun i : Fin n => c i ≠ 0)
  have hcard : S.card = 2 * t + 1 := hwt
  have hle : t ≤ S.card := by omega
  obtain ⟨A, hAS, hAcard⟩ := Finset.exists_subset_card_eq hle
  let e₁ : Fin n → ZMod 2 := fun i => if i ∈ A then 1 else 0
  let e₂ : Fin n → ZMod 2 := fun i => if i ∈ S \ A then 1 else 0
  have he1_wt : hammingNorm e₁ = t := by
    have hfilt : Finset.univ.filter (fun i : Fin n => e₁ i ≠ 0) = A := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, e₁]
      by_cases hi : i ∈ A <;> simp [hi]
    rw [hammingNorm, hfilt, hAcard]
  have he2_wt : hammingNorm e₂ = t + 1 := by
    have hfilt : Finset.univ.filter (fun i : Fin n => e₂ i ≠ 0) = S \ A := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, e₂]
      by_cases hi : i ∈ S \ A <;> simp [hi]
    rw [hammingNorm, hfilt, Finset.card_sdiff, Finset.inter_eq_left.mpr hAS, hcard, hAcard]
    omega
  have hdiff : e₁ - e₂ = c := by
    ext i
    have hsub : e₁ i - e₂ i = e₁ i + e₂ i := CharTwo.sub_eq_add _ _
    rw [Pi.sub_apply, hsub]
    by_cases hiA : i ∈ A
    · have hiS : i ∈ S := hAS hiA
      have hci : c i = 1 := ZMod.eq_one_of_ne_zero (Finset.mem_filter.mp hiS).2
      have hnot : i ∉ S \ A := fun h => (Finset.mem_sdiff.mp h).2 hiA
      simp only [e₁, e₂, hiA, hnot, ↓reduceIte, add_zero, hci]
    · by_cases hiS : i ∈ S
      · have hci : c i = 1 := ZMod.eq_one_of_ne_zero (Finset.mem_filter.mp hiS).2
        have hmem : i ∈ S \ A := Finset.mem_sdiff.mpr ⟨hiS, hiA⟩
        simp only [e₁, e₂, hiA, hmem, ↓reduceIte, zero_add, hci]
      · have hci : c i = 0 := not_not.mp (by
          intro hne
          exact hiS (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩))
        have hnot : i ∉ S \ A := fun h => hiS (Finset.mem_sdiff.mp h).1
        simp only [e₁, e₂, hiA, hnot, ↓reduceIte, add_zero, hci]
  have hne : e₁ ≠ e₂ := fun heq => by
    have := congrArg hammingNorm heq
    omega
  exact ⟨e₁, e₂, hne, he1_wt, he2_wt, hdiff.symm ▸ hc⟩

/-- **Concrete weight-`(t + 1)` ambiguity witness on `irreducibleGoppa3Params`** (`t = 1`):
`e₁ = ![1, 0, 0]` (weight `1 = t`) and `e₂ = ![0, 1, 1]` (weight `2 = t + 1`) are distinct yet
share the exact same Goppa syndrome, refuting unique syndrome decoding at weight `t + 1`. -/
theorem irreducibleGoppa3_weight_two_syndrome_collision :
    ∃ e₁ e₂ : Fin 3 → ZMod 2, e₁ ≠ e₂ ∧ hammingNorm e₁ = 1 ∧ hammingNorm e₂ = 2 ∧
      goppaSyndrome irreducibleGoppa3Params e₁ = goppaSyndrome irreducibleGoppa3Params e₂ := by
  obtain ⟨e₁, e₂, hne, hw1, hw2, hmem⟩ :=
    exists_syndrome_collision_of_codeword_weight (t := 1) allOnes_mem_irreducibleGoppa3Code
      (by decide)
  refine ⟨e₁, e₂, hne, hw1, hw2, ?_⟩
  have hsub : e₁ - e₂ = e₁ + e₂ := by
    ext i
    exact CharTwo.sub_eq_add _ _
  rw [mem_goppaCode, hsub, goppaSyndrome_add] at hmem
  exact CharTwo.add_eq_zero.mp hmem

end Counterexamples

end Cslib.Crypto.Protocols.McEliece.Goppa
