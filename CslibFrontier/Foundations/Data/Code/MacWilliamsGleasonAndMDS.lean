/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Group.Even
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Rat.Cast.Order
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# MacWilliams Duality, Delsarte and MDS Theory, Gleason's Theorem, and Mallows–Sloane Bounds

This module develops algebraic weight-enumerator theory, linear-programming bounds, Maximum
Distance Separable (MDS) weight distributions, self-dual invariant rings, and extremal minimum-
distance bounds over finite fields and finite alphabets without importing `Real` or `Complex`:

1. **MacWilliams duality over arbitrary finite fields (`macwilliams_homWeightEnum`,
   `macwilliams_weightCount_krawtchouk`):**
   For every finite field `F` of cardinality `q` (prime or extension) and every linear code
   `C : Submodule F (Fin n → F)` with orthogonal dual `orthoDualCode C`, the homogeneous weight
   enumerator `homWeightEnum C ∈ ℤ[X, Y]` satisfies
   `|C| · W_{C^⊥}(X, Y) = W_C(X + (q - 1) Y, X - Y)` and Krawtchouk duality
   `|C| · A_k(C^⊥) = ∑_{w=0}^n A_w(C) K_k(w; n, q)` ([MacWilliams1963]), proved
   algebraically via the cyclotomic ring `AdjoinRoot (∑_{a < p} X^a : ℤ[X])`.
2. **Pless moments, all-alphabet `ℚ`-Delsarte LP bound, and MDS / Singleton theory
   (`pless_binomial_moment`, `pless_power_moment`, `sum_krawtchoukInt_vecHammingDist_nonneg`,
   `card_code_le_delsarte_rat`, `isMDSCode_orthoDualCode_iff`, `weightCount_of_isMDSCode`,
   `finrank_and_isMDSCode_reedSolomonSubmodule`):**
   Establishes V. Pless's binomial and Stirling power moments (1963), Krawtchouk `ℤ`-positivity
   and P. Delsarte's linear-programming bound over `ℚ` for arbitrary nonlinear codes over any
   nonempty finite alphabet `α` (including composite sizes such as `|α| = 6`; [Delsarte1973]),
   and R. C. Singleton's MDS duality ([Singleton1964]) together with the unique closed-form
   weight distribution of every `[n, k, n - k + 1]_q` MDS code ([MacWilliamsSloane1977]) and
   explicit `reedSolomonSubmodule` witnesses. Unlike
   `Cslib.Code.sum_pow_hammingNorm_eq_card_mul_sum_orthogonal` in
   `CslibFrontier/Foundations/Data/Code/MacWilliams.lean` (binary codes evaluated over `ℝ`) and
   `Cslib.Code.reedSolomon` in `CslibFrontier/Foundations/Data/Code/ReedSolomon.lean`
   (which imports `Real` through `CslibFrontier/Foundations/Data/Code/Basic.lean`), all
   definitions and proofs here are purely algebraic over `ℕ`, `ℤ`, and `ℚ`.
3. **Gleason's theorem for Type I, Type II, and Type III self-dual codes and Mallows–Sloane bounds
   (`gleason_typeI`, `gleason_typeII`, `gleason_typeIII`,
   `isTypeII_and_weightEnum_extHamming8`, `isSelfDual_and_weightEnum_tetracode4`,
   `mallows_sloane_typeII_minWeight_le`, `mallows_sloane_typeI_minWeight_le`,
   `mallows_sloane_typeIII_minWeight_le`):**
   Proves A. M. Gleason's invariant-ring theorem (1970/1971) giving existence and uniqueness in
   both `ℤ[U, V]` and `ℚ[U, V]` of the polynomial representation of `W_C(X, Y)` in
   `(gleasonPsi2, gleasonPhi8)` for binary self-dual (Type I) codes (`2 ∣ n`),
   `(gleasonPsi8, gleasonPhi24)` for doubly-even binary self-dual (Type II) codes (`8 ∣ n`,
   realized by `extHamming8`), and `(gleasonPsi4, gleasonPhi12)` for ternary self-dual (Type III)
   codes (`4 ∣ n`, realized by `tetracode4`), followed by C. L. Mallows and N. J. A. Sloane's
   extremal minimum-weight bounds `d ≤ 4 ⌊n / 24⌋ + 4`, `d ≤ 2 ⌊n / 8⌋ + 2`, and
   `d ≤ 3 ⌊n / 12⌋ + 3` (1973) via truncated polynomial Bürmann–Lagrange inversion over `ℚ[X]`.

## Main definitions

* `Cslib.Code.MacWilliamsGleason.vecHammingWeight`: computable Hamming weight on `Fin n → α`.
* `Cslib.Code.MacWilliamsGleason.vecHammingDist`: computable Hamming distance on `Fin n → α`.
* `Cslib.Code.MacWilliamsGleason.orthoDualCode`: dot-product orthogonal dual `C^⊥` of a linear code.
* `Cslib.Code.MacWilliamsGleason.weightCount`: number `A_w(C)` of codewords of weight `w`.
* `Cslib.Code.MacWilliamsGleason.homWeightEnum`: homogeneous weight enumerator in `ℤ[X, Y]`.
* `Cslib.Code.MacWilliamsGleason.krawtchoukInt`: integer `q`-ary Krawtchouk polynomial value.
* `Cslib.Code.MacWilliamsGleason.stirlingSnd`: Stirling numbers of the second kind `S(m, r)`.
* `Cslib.Code.MacWilliamsGleason.IsMDSCode`: Maximum Distance Separable (Singleton-attaining) code.
* `Cslib.Code.MacWilliamsGleason.reedSolomonSubmodule`: `[n, k, n - k + 1]_q` Reed–Solomon code.
* `Cslib.Code.MacWilliamsGleason.IsSelfDualCode`: self-dual linear code (`orthoDualCode C = C`).
* `Cslib.Code.MacWilliamsGleason.IsTypeIICode`: binary doubly-even self-dual code (`4 ∣ wt(c)`).
* `Cslib.Code.MacWilliamsGleason.gleasonPsi2`, `Cslib.Code.MacWilliamsGleason.gleasonPhi8`,
  `Cslib.Code.MacWilliamsGleason.gleasonPsi8`, `Cslib.Code.MacWilliamsGleason.gleasonPhi24`,
  `Cslib.Code.MacWilliamsGleason.gleasonPsi4`, `Cslib.Code.MacWilliamsGleason.gleasonPhi12`:
  Gleason generator polynomials in `ℤ[X, Y]`.
* `Cslib.Code.MacWilliamsGleason.extHamming8`: extended binary Hamming `[8, 4, 4]_2` Type II code.
* `Cslib.Code.MacWilliamsGleason.tetracode4`: ternary `[4, 2, 3]_3` self-dual tetracode.

## Main results

* `Cslib.Code.MacWilliamsGleason.finrank_add_finrank_orthoDualCode_and_bidual`: dimension
  complementarity and biduality `orthoDualCode (orthoDualCode C) = C`.
* `Cslib.Code.MacWilliamsGleason.macwilliams_homWeightEnum`: MacWilliams homogeneous weight-
  enumerator identity over arbitrary finite fields.
* `Cslib.Code.MacWilliamsGleason.macwilliams_weightCount_krawtchouk`: MacWilliams Krawtchouk
  duality for weight distributions over arbitrary finite fields.
* `Cslib.Code.MacWilliamsGleason.pless_binomial_moment`: Pless binomial-moment identity.
* `Cslib.Code.MacWilliamsGleason.pless_power_moment`: Pless Stirling power-moment identity.
* `Cslib.Code.MacWilliamsGleason.sum_krawtchoukInt_vecHammingDist_nonneg`: all-alphabet Krawtchouk
  sum nonnegativity in `ℤ` for unrestricted codes.
* `Cslib.Code.MacWilliamsGleason.card_code_le_delsarte_rat`: rational `q`-ary Delsarte linear-
  programming bound for unrestricted codes over any nonempty finite alphabet.
* `Cslib.Code.MacWilliamsGleason.isMDSCode_orthoDualCode_iff`: the orthogonal dual of a linear code
  is MDS if and only if the code is MDS.
* `Cslib.Code.MacWilliamsGleason.weightCount_of_isMDSCode`: closed-form weight distribution of
  every `[n, k, n - k + 1]_q` MDS code.
* `Cslib.Code.MacWilliamsGleason.finrank_and_isMDSCode_reedSolomonSubmodule`: dimension `k` and MDS
  property of `reedSolomonSubmodule`.
* `Cslib.Code.MacWilliamsGleason.gleason_typeI`: Gleason's theorem for Type I binary self-dual
  codes (`2 ∣ n`, even weights, unique representation in `ℤ[ψ_2, φ_8]` and `ℚ[ψ_2, φ_8]`).
* `Cslib.Code.MacWilliamsGleason.gleason_typeII`: Gleason's theorem for Type II doubly-even binary
  self-dual codes (`8 ∣ n`, unique representation in `ℤ[ψ_8, φ_{24}]` and `ℚ[ψ_8, φ_{24}]`).
* `Cslib.Code.MacWilliamsGleason.gleason_typeIII`: Gleason's theorem for Type III ternary self-dual
  codes (`4 ∣ n`, weights divisible by `3`, unique representation in `ℤ[ψ_4, φ_{12}]` and
  `ℚ[ψ_4, φ_{12}]`).
* `Cslib.Code.MacWilliamsGleason.isTypeII_and_weightEnum_extHamming8`: `extHamming8` is Type II
  with homogeneous weight enumerator `gleasonPsi8`.
* `Cslib.Code.MacWilliamsGleason.isSelfDual_and_weightEnum_tetracode4`: `tetracode4` is self-dual
  with homogeneous weight enumerator `gleasonPsi4`.
* `Cslib.Code.MacWilliamsGleason.mallows_sloane_typeII_minWeight_le`: Mallows–Sloane upper bound
  `4 * (n / 24) + 4` on the minimum nonzero weight of a Type II code (`8 ≤ n`).
* `Cslib.Code.MacWilliamsGleason.mallows_sloane_typeI_minWeight_le`: Mallows–Sloane upper bound
  `2 * (n / 8) + 2` on the minimum nonzero weight of a binary self-dual code (`2 ≤ n`).
* `Cslib.Code.MacWilliamsGleason.mallows_sloane_typeIII_minWeight_le`: Mallows–Sloane upper bound
  `3 * (n / 12) + 3` on the minimum nonzero weight of a ternary self-dual code (`4 ≤ n`).

## References

* [F. J. MacWilliams, *A theorem on the distribution of weights in a systematic code*]
  [MacWilliams1963].
* V. Pless, *Power moment identities on weight distributions in error correcting codes*, Inform.
  and Control 6 (1963).
* [R. C. Singleton, *Maximum distance q-nary codes*][Singleton1964].
* A. M. Gleason, *Weight polynomials of self-dual codes and the MacWilliams identities*, Actes
  Congr. Intern. Math. Nice (1970/1971).
* [P. Delsarte, *An algebraic approach to the association schemes of coding theory*][Delsarte1973].
* C. L. Mallows and N. J. A. Sloane, *An upper bound for self-dual codes*, Inform. and Control 22
  (1973).
* [F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*]
  [MacWilliamsSloane1977].
-/

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
private instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

assert_not_exists Real

public section

namespace Cslib.Code.MacWilliamsGleason

open Finset

universe u

/-! ### Zero-`Real` Hamming weight, distance, dual codes, Krawtchouk, & weight enumerator -/

/-- Computable Hamming weight of a word in `Fin n → α`. -/
@[expose] def vecHammingWeight {α : Type u} [Zero α] [DecidableEq α] {n : ℕ}
    (x : Fin n → α) : ℕ :=
  (univ.filter fun i : Fin n => x i ≠ 0).card

/-- Computable Hamming distance between two words in `Fin n → α`. -/
@[expose] def vecHammingDist {α : Type u} [DecidableEq α] {n : ℕ} (x y : Fin n → α) : ℕ :=
  (univ.filter fun i : Fin n => x i ≠ y i).card

/-- Dot-product orthogonal dual `C^⊥ = {y | ∀ c ∈ C, c ⬝ᵥ y = 0}` of a linear code `C`. -/
@[expose] def orthoDualCode {F : Type u} [CommRing F] {n : ℕ}
    (C : Submodule F (Fin n → F)) : Submodule F (Fin n → F) where
  carrier := {y | ∀ c ∈ C, dotProduct c y = 0}
  zero_mem' c _ := dotProduct_zero c
  add_mem' ha hb c hc := by rw [dotProduct_add, ha c hc, hb c hc, add_zero]
  smul_mem' r _ ha c hc := by rw [dotProduct_smul, ha c hc, smul_zero]

/-- Number `A_w(C)` of codewords of Hamming weight `w` in a finite linear code `C`. -/
@[expose] def weightCount {F : Type u} [CommRing F] [Fintype F] [DecidableEq F] {n : ℕ}
    (C : Submodule F (Fin n → F)) [DecidablePred (· ∈ C)] (w : ℕ) : ℕ :=
  (univ.filter fun c : Fin n → F => c ∈ C ∧ vecHammingWeight c = w).card

/-- Homogeneous bivariate weight enumerator `W_C(X, Y) = ∑_{w=0}^n A_w(C) X^{n - w} Y^w ∈ ℤ[X, Y]`
(`X = MvPolynomial.X 0`, `Y = MvPolynomial.X 1`). -/
@[expose] noncomputable def homWeightEnum {F : Type u} [CommRing F] [Fintype F] [DecidableEq F]
    {n : ℕ} (C : Submodule F (Fin n → F)) [DecidablePred (· ∈ C)] : MvPolynomial (Fin 2) ℤ :=
  ∑ w ∈ range (n + 1),
    MvPolynomial.C (weightCount C w : ℤ) *
      MvPolynomial.X 0 ^ (n - w) * MvPolynomial.X 1 ^ w

/-- Integer `q`-ary Krawtchouk value
`K_k(w; n, q) = ∑_{j=0}^k (-1)^j (q - 1)^{k - j} C(w, j) C(n - w, k - j)`. -/
@[expose] def krawtchoukInt (q n k w : ℕ) : ℤ :=
  ∑ j ∈ range (k + 1),
    (-1 : ℤ) ^ j * ((q : ℤ) - 1) ^ (k - j) *
      (w.choose j : ℤ) * ((n - w).choose (k - j) : ℤ)

private theorem vecHammingWeight_eq_zero_iff {α : Type*} [Zero α] [DecidableEq α] {n : ℕ}
    (x : Fin n → α) : vecHammingWeight x = 0 ↔ x = 0 := by
  rw [vecHammingWeight, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  refine ⟨fun h => funext fun i => not_not.mp (h (Finset.mem_univ i)), ?_⟩
  rintro rfl i -
  exact not_not.mpr rfl

private theorem weightCount_zero {F : Type*} [CommRing F] [Fintype F] [DecidableEq F] {n : ℕ}
    (C : Submodule F (Fin n → F)) [DecidablePred (· ∈ C)] :
    weightCount C 0 = 1 := by
  rw [weightCount]
  have hfilter :
      (univ.filter fun c : Fin n → F => c ∈ C ∧ vecHammingWeight c = 0) = {0} := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      vecHammingWeight_eq_zero_iff]
    exact ⟨fun ⟨_, hc⟩ => hc, fun hc => ⟨hc ▸ C.zero_mem, hc⟩⟩
  rw [hfilter, Finset.card_singleton]

/-! ### Biduality and dimension complementarity -/

private def dualPairing {F : Type u} [Field F] {n : ℕ}
    (C : Submodule F (Fin n → F)) : (Fin n → F) →ₗ[F] Module.Dual F C where
  toFun y :=
    { toFun := fun c => dotProduct c.val y
      map_add' := fun a b => add_dotProduct a.val b.val y
      map_smul' := fun r a => by
        simp only [SetLike.val_smul, smul_dotProduct, RingHom.id_apply, smul_eq_mul] }
  map_add' y₁ y₂ := by
    ext c
    exact dotProduct_add c.val y₁ y₂
  map_smul' r y := by
    ext c
    change dotProduct c.val (r • y) = r * dotProduct c.val y
    rw [dotProduct_smul, smul_eq_mul]

private theorem ker_dualPairing {F : Type u} [Field F] {n : ℕ}
    (C : Submodule F (Fin n → F)) :
    LinearMap.ker (dualPairing C) = orthoDualCode C := by
  ext y
  simp only [LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.zero_apply]
  exact ⟨fun hy c hc => hy ⟨c, hc⟩, fun hy c => hy c.val c.property⟩

private theorem surjective_dualPairing {F : Type u} [Field F] {n : ℕ}
    (C : Submodule F (Fin n → F)) :
    Function.Surjective (dualPairing C) := by
  classical
  intro f
  obtain ⟨g, hg⟩ := f.exists_extend
  refine ⟨fun i => g (Pi.single i 1), ?_⟩
  ext c
  have hsum : c.val = ∑ i : Fin n, c.val i • Pi.single i (1 : F) := by
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero]
    rw [Finset.sum_ite_eq univ j (fun i => c.val i)]
    simp only [Finset.mem_univ, ↓reduceIte]
  calc
    dotProduct c.val (fun i => g (Pi.single i 1))
      = ∑ i : Fin n, c.val i * g (Pi.single i 1) := rfl
    _ = g (∑ i : Fin n, c.val i • Pi.single i 1) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, smul_eq_mul]
    _ = g (C.subtype c) := by rw [← hsum]; rfl
    _ = f c := LinearMap.congr_fun hg c

private theorem finrank_add_orthoDualCode {F : Type u} [Field F] {n : ℕ}
    (C : Submodule F (Fin n → F)) :
    Module.finrank F C + Module.finrank F (orthoDualCode C) = n := by
  have hker := ker_dualPairing C
  have hrange : LinearMap.range (dualPairing C) = ⊤ :=
    LinearMap.range_eq_top.mpr (surjective_dualPairing C)
  have hrn := LinearMap.finrank_range_add_finrank_ker (dualPairing C)
  rw [hrange, hker, finrank_top, Subspace.dual_finrank_eq, Module.finrank_fin_fun] at hrn
  exact hrn

/-- Dimension complementarity and biduality for orthogonal dual codes over every field `F`. -/
theorem finrank_add_finrank_orthoDualCode_and_bidual {F : Type u} [Field F] {n : ℕ}
    (C : Submodule F (Fin n → F)) :
    Module.finrank F C + Module.finrank F (orthoDualCode C) = n ∧
    orthoDualCode (orthoDualCode C) = C := by
  refine ⟨finrank_add_orthoDualCode C, ?_⟩
  have h1 := finrank_add_orthoDualCode C
  have h2 := finrank_add_orthoDualCode (orthoDualCode C)
  have hle : C ≤ orthoDualCode (orthoDualCode C) := by
    intro c hc y hy
    rw [dotProduct_comm]
    exact hy c hc
  exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm

/-! ### MacWilliams (1963) exact duality over every finite field `F` (`|F| = q = p^f`) -/

private theorem poly_eval_sum {ι R : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → Polynomial R) (x : R) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x :=
  map_sum (Polynomial.evalRingHom x) f s

private theorem eval₂_sum_range {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (x : S)
    (g : ℕ → Polynomial R) :
    ∀ m : ℕ, Polynomial.eval₂ f x (∑ a ∈ range m, g a) =
      ∑ a ∈ range m, Polynomial.eval₂ f x (g a)
  | 0 => by simp
  | m + 1 => by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Polynomial.eval₂_add,
        eval₂_sum_range f x g m]

private noncomputable def cycPoly (p : ℕ) : Polynomial ℤ :=
  ∑ a ∈ range p, Polynomial.X ^ a

private theorem cycPoly_coeff (p m : ℕ) :
    (cycPoly p).coeff m = if m < p then 1 else 0 := by
  unfold cycPoly
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_X_pow]
  rw [Finset.sum_ite_eq (range p) m (fun _ => (1 : ℤ))]
  simp only [Finset.mem_range]

private theorem cycPoly_monic_and_natDegree {p : ℕ} (hp : 2 ≤ p) :
    (cycPoly p).Monic ∧ (cycPoly p).natDegree = p - 1 := by
  have hle : (cycPoly p).natDegree ≤ p - 1 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm
    rw [cycPoly_coeff]
    have hnot : ¬ m < p := by omega
    simp only [hnot, ↓reduceIte]
  have hpm1 : (cycPoly p).coeff (p - 1) = 1 := by
    rw [cycPoly_coeff]
    have hlt : p - 1 < p := by omega
    simp only [hlt, ↓reduceIte]
  have hge : p - 1 ≤ (cycPoly p).natDegree := by
    refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [hpm1]
    exact one_ne_zero
  have hdeg : (cycPoly p).natDegree = p - 1 := le_antisymm hle hge
  refine ⟨?_, hdeg⟩
  rw [Polynomial.Monic.def, Polynomial.leadingCoeff, hdeg, hpm1]

private theorem cycRoot_sum_zero (p : ℕ) :
    ∑ a ∈ range p, (AdjoinRoot.root (cycPoly p)) ^ a = 0 := by
  have hr := AdjoinRoot.eval₂_root (cycPoly p)
  change Polynomial.eval₂ (AdjoinRoot.of (cycPoly p)) (AdjoinRoot.root (cycPoly p))
    (∑ a ∈ range p, Polynomial.X ^ a) = 0 at hr
  rw [eval₂_sum_range] at hr
  simpa only [Polynomial.eval₂_X_pow] using hr

private theorem cycRoot_pow_eq_one (p : ℕ) :
    (AdjoinRoot.root (cycPoly p)) ^ p = 1 := by
  have h := mul_geom_sum (AdjoinRoot.root (cycPoly p)) p
  rw [cycRoot_sum_zero p, mul_zero] at h
  exact sub_eq_zero.mp h.symm

private theorem cycRoot_pow_mod (p m : ℕ) :
    (AdjoinRoot.root (cycPoly p)) ^ (m % p) = (AdjoinRoot.root (cycPoly p)) ^ m := by
  conv_rhs => rw [← Nat.div_add_mod m p]
  rw [pow_add, pow_mul, cycRoot_pow_eq_one p, one_pow, one_mul]

private theorem cycRoot_zmod_add {p : ℕ} [NeZero p] (a b : ZMod p) :
    (AdjoinRoot.root (cycPoly p)) ^ (a + b).val =
      (AdjoinRoot.root (cycPoly p)) ^ a.val * (AdjoinRoot.root (cycPoly p)) ^ b.val := by
  rw [ZMod.val_add, cycRoot_pow_mod p, pow_add]

private theorem cycRoot_zmod_sum {p : ℕ} [NeZero p] :
    ∑ a : ZMod p, (AdjoinRoot.root (cycPoly p)) ^ a.val = 0 := by
  have hbij : ∑ a : ZMod p, (AdjoinRoot.root (cycPoly p)) ^ a.val =
      ∑ k ∈ range p, (AdjoinRoot.root (cycPoly p)) ^ k := by
    refine Finset.sum_bij (fun a _ => a.val) ?_ ?_ ?_ ?_
    · intro a _
      exact Finset.mem_range.mpr a.val_lt
    · intro a₁ _ a₂ _ h
      exact ZMod.val_injective p h
    · intro k hk
      refine ⟨(k : ZMod p), Finset.mem_univ _, ?_⟩
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hk)]
    · intro _ _
      rfl
  rw [hbij, cycRoot_sum_zero p]

private theorem cycAdjoin_intCast_injective {p : ℕ} (hp : 2 ≤ p) :
    Function.Injective (algebraMap ℤ (AdjoinRoot (cycPoly p))) := by
  rw [injective_iff_map_eq_zero]
  intro m hm
  by_contra hm0
  have hmk : AdjoinRoot.mk (cycPoly p) (Polynomial.C m) = 0 := hm
  rw [AdjoinRoot.mk_eq_zero] at hmk
  obtain ⟨q, hq⟩ := hmk
  obtain ⟨hmon, hdeg⟩ := cycPoly_monic_and_natDegree hp
  have hq0 : q ≠ 0 := by
    intro hq0
    rw [hq0, mul_zero] at hq
    exact hm0 (Polynomial.C_eq_zero.mp hq)
  have hdeg_mul := Polynomial.natDegree_mul hmon.ne_zero hq0
  rw [← hq, Polynomial.natDegree_C, hdeg] at hdeg_mul
  omega

@[instance_reducible]
private def charPrimeAlgebra {F : Type u} [Field F] (p : ℕ) [CharP F p] : Algebra (ZMod p) F :=
  (ZMod.castHom (dvd_refl p) F).toAlgebra

attribute [local instance] charPrimeAlgebra in
private theorem exists_addMonoidHom_one_ne_zero {F : Type u} [Field F] (p : ℕ) [CharP F p]
    [Fact (Nat.Prime p)] : ∃ τ : F →+ ZMod p, τ 1 ≠ 0 := by
  let u : ZMod p →ₗ[ZMod p] F := LinearMap.toSpanSingleton (ZMod p) F (1 : F)
  have hu_inj : Function.Injective u := by
    intro a b hab
    have hcast : algebraMap (ZMod p) F a = algebraMap (ZMod p) F b := by
      simpa only [u, LinearMap.toSpanSingleton_apply, Algebra.smul_def, mul_one] using hab
    exact (RingHom.injective (algebraMap (ZMod p) F)) hcast
  let e := LinearEquiv.ofInjective u hu_inj
  obtain ⟨g, hg⟩ := e.symm.toLinearMap.exists_extend
  refine ⟨g.toAddMonoidHom, ?_⟩
  have he1 : (e 1).val = (1 : F) := by
    change u 1 = 1
    simp only [u, LinearMap.toSpanSingleton_apply, one_smul]
  have hg1 : g 1 = 1 := by
    rw [← he1]
    have hcomp := LinearMap.congr_fun hg (e 1)
    simpa only [LinearMap.comp_apply, Submodule.subtype_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply] using hcomp
  change g 1 ≠ 0
  rw [hg1]
  exact one_ne_zero

private theorem sum_cycRoot_addMonoidHom_eq_zero {p : ℕ} [Fact (Nat.Prime p)] [NeZero p]
    {V : Type*} [AddCommGroup V] [Fintype V]
    (ψ : V →+ ZMod p) (v₀ : V) (hv₀ : ψ v₀ ≠ 0) :
    ∑ v : V, (AdjoinRoot.root (cycPoly p)) ^ (ψ v).val = 0 := by
  let ζ := AdjoinRoot.root (cycPoly p)
  have hpart : ∑ v : V, ζ ^ (ψ v).val =
      ∑ a : ZMod p, ∑ v ∈ (univ : Finset V).filter (fun v : V => ψ v = a), ζ ^ (ψ v).val := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := (univ : Finset (ZMod p)))
      (fun _ _ => Finset.mem_univ _)]
  rw [hpart]
  have hcard : ∀ a : ZMod p,
      ((univ : Finset V).filter (fun v : V => ψ v = a)).card =
        ((univ : Finset V).filter (fun v : V => ψ v = 0)).card := by
    intro a
    let w : V := (a * (ψ v₀)⁻¹).val • v₀
    have hψw : ψ w = a := by
      simp only [w, map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val]
      exact inv_mul_cancel_right₀ hv₀ a
    refine Finset.card_bij (fun v _ => v - w) ?_ ?_ ?_
    · intro v hv
      rw [Finset.mem_filter] at hv ⊢
      exact ⟨Finset.mem_univ _, by rw [map_sub, hv.right, hψw, sub_self]⟩
    · intro v₁ _ v₂ _ h
      exact sub_left_injective h
    · intro u hu
      rw [Finset.mem_filter] at hu
      refine ⟨u + w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, add_sub_cancel_right u w⟩
      rw [map_add, hu.right, zero_add, hψw]
  have hterm : ∀ a : ZMod p,
      (∑ v ∈ (univ : Finset V).filter (fun v : V => ψ v = a), ζ ^ (ψ v).val) =
        (((univ : Finset V).filter (fun v : V => ψ v = 0)).card : AdjoinRoot (cycPoly p)) *
          ζ ^ a.val := by
    intro a
    calc
      (∑ v ∈ (univ : Finset V).filter (fun v : V => ψ v = a), ζ ^ (ψ v).val)
        = ∑ _v ∈ (univ : Finset V).filter (fun v : V => ψ v = a), ζ ^ a.val := by
            refine Finset.sum_congr rfl fun v hv => ?_
            rw [(Finset.mem_filter.mp hv).right]
      _ = (((univ : Finset V).filter (fun v : V => ψ v = a)).card : AdjoinRoot (cycPoly p)) *
            ζ ^ a.val := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ = (((univ : Finset V).filter (fun v : V => ψ v = 0)).card : AdjoinRoot (cycPoly p)) *
            ζ ^ a.val := by
            rw [hcard a]
  simp_rw [hterm, ← Finset.mul_sum]
  rw [cycRoot_zmod_sum, mul_zero]

private theorem prod_ite_eq_pow_vecHammingWeight {α R : Type*} [Zero α] [DecidableEq α]
    [CommSemiring R] {n : ℕ} (x : Fin n → α) (A B : R) :
    (∏ i : Fin n, if x i = 0 then A else B) =
      A ^ (n - vecHammingWeight x) * B ^ vecHammingWeight x := by
  have hsplit := (Finset.prod_filter_mul_prod_filter_not univ (fun i : Fin n => x i ≠ 0)
    (fun i : Fin n => if x i = 0 then A else B)).symm
  rw [hsplit, mul_comm]
  congr 1
  · calc
      (∏ i ∈ univ.filter (fun i : Fin n => ¬ x i ≠ 0), if x i = 0 then A else B)
        = ∏ _i ∈ univ.filter (fun i : Fin n => ¬ x i ≠ 0), A := by
            refine Finset.prod_congr rfl fun i hi => ?_
            have h0 : x i = 0 := not_not.mp (Finset.mem_filter.mp hi).right
            simp only [h0, ↓reduceIte]
      _ = A ^ (univ.filter (fun i : Fin n => ¬ x i ≠ 0)).card := Finset.prod_const A
      _ = A ^ (n - vecHammingWeight x) := by
            have hadd := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
              (fun i : Fin n => x i ≠ 0)
            simp only [Finset.card_univ, Fintype.card_fin] at hadd
            unfold vecHammingWeight
            congr 1
            omega
  · calc
      (∏ i ∈ univ.filter (fun i : Fin n => x i ≠ 0), if x i = 0 then A else B)
        = ∏ _i ∈ univ.filter (fun i : Fin n => x i ≠ 0), B := by
            refine Finset.prod_congr rfl fun i hi => ?_
            have hne : x i ≠ 0 := (Finset.mem_filter.mp hi).right
            simp only [hne, ↓reduceIte]
      _ = B ^ vecHammingWeight x := Finset.prod_const B

private theorem sum_code_monomials_eq_eval₂ {F : Type u} [Field F] [Fintype F]
    [DecidableEq F] {n : ℕ} (C : Submodule F (Fin n → F)) [DecidablePred (· ∈ C)]
    {S : Type*} [CommRing S] (A B : S) :
    (∑ c : C, A ^ (n - vecHammingWeight c.val) * B ^ vecHammingWeight c.val) =
      MvPolynomial.eval₂ (Int.castRingHom S) ![A, B] (homWeightEnum C) := by
  classical
  have hbij : (∑ c : C, A ^ (n - vecHammingWeight c.val) * B ^ vecHammingWeight c.val) =
      ∑ c ∈ univ.filter (fun x : Fin n → F => x ∈ C),
        A ^ (n - vecHammingWeight c) * B ^ vecHammingWeight c := by
    refine Finset.sum_bij (fun c _ => c.val) ?_ ?_ ?_ ?_
    · intro c _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.property⟩
    · intro c₁ _ c₂ _ h
      exact Subtype.ext h
    · intro x hx
      exact ⟨⟨x, (Finset.mem_filter.mp hx).right⟩, Finset.mem_univ _, rfl⟩
    · intro _ _
      rfl
  rw [hbij]
  have hfib : (∑ c ∈ univ.filter (fun x : Fin n → F => x ∈ C),
        A ^ (n - vecHammingWeight c) * B ^ vecHammingWeight c) =
      ∑ w ∈ range (n + 1),
        ∑ c ∈ (univ.filter (fun x : Fin n → F => x ∈ C)).filter
          (fun c => vecHammingWeight c = w),
          A ^ (n - vecHammingWeight c) * B ^ vecHammingWeight c := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := range (n + 1))]
    intro c _
    rw [Finset.mem_range]
    have hle : vecHammingWeight c ≤ n := by
      unfold vecHammingWeight
      exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
    omega
  rw [hfib]
  unfold homWeightEnum
  rw [MvPolynomial.eval₂_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hfilt : (univ.filter (fun x : Fin n → F => x ∈ C)).filter
      (fun c => vecHammingWeight c = w) =
      univ.filter (fun c : Fin n → F => c ∈ C ∧ vecHammingWeight c = w) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hfilt]
  calc
    (∑ c ∈ univ.filter (fun c : Fin n → F => c ∈ C ∧ vecHammingWeight c = w),
        A ^ (n - vecHammingWeight c) * B ^ vecHammingWeight c)
      = ∑ _c ∈ univ.filter (fun c : Fin n → F => c ∈ C ∧ vecHammingWeight c = w),
          A ^ (n - w) * B ^ w := by
          refine Finset.sum_congr rfl fun c hc => ?_
          rw [(Finset.mem_filter.mp hc).right.right]
    _ = (weightCount C w : S) * A ^ (n - w) * B ^ w := by
          unfold weightCount
          rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    _ = MvPolynomial.eval₂ (Int.castRingHom S) ![A, B]
          (MvPolynomial.C (weightCount C w : ℤ) * MvPolynomial.X 0 ^ (n - w) *
            MvPolynomial.X 1 ^ w) := by
          rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C]
          simp only [MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_fin_one, eq_intCast, Int.cast_natCast]

/-- Single-coordinate character sum over a finite field `F` in the cyclotomic polynomial ring
`(AdjoinRoot (cycPoly p))[X, Y]`. -/
private theorem macwilliams_coord_sum {F : Type u} [Field F] [Fintype F] [DecidableEq F]
    {p : ℕ} [Fact (Nat.Prime p)] [NeZero p] (τ : F →+ ZMod p) (hτ1 : τ 1 ≠ 0) (x : F) :
    let R := AdjoinRoot (cycPoly p)
    let ζ : R := AdjoinRoot.root (cycPoly p)
    let X0 : MvPolynomial (Fin 2) R := MvPolynomial.X 0
    let X1 : MvPolynomial (Fin 2) R := MvPolynomial.X 1
    (∑ b : F, (ζ ^ (τ (x * b)).val) • (if b = 0 then X0 else X1)) =
      if x = 0 then X0 + MvPolynomial.C ((Fintype.card F : R) - 1) * X1 else X0 - X1 := by
  intro R ζ X0 X1
  have hf0 : (univ.filter fun b : F => b = 0) = {0} := by ext b; simp
  by_cases hx : x = 0
  · subst hx
    simp only [zero_mul, map_zero, ZMod.val_zero, pow_zero, one_smul, ↓reduceIte]
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun b : F => b = 0)]
    have h0 : (∑ b ∈ univ.filter (fun b : F => b = 0), if b = 0 then X0 else X1) = X0 := by
      rw [hf0, Finset.sum_singleton]
      simp only [↓reduceIte]
    have h1 : (∑ b ∈ univ.filter (fun b : F => ¬ b = 0), if b = 0 then X0 else X1) =
        MvPolynomial.C ((Fintype.card F : R) - 1) * X1 := by
      have hconst : (∑ b ∈ univ.filter (fun b : F => ¬ b = 0), if b = 0 then X0 else X1) =
          ((univ.filter (fun b : F => ¬ b = 0)).card : MvPolynomial (Fin 2) R) * X1 := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_congr rfl fun b hb => by
          simp only [(Finset.mem_filter.mp hb).right, ↓reduceIte]
      have hc := Finset.card_filter_add_card_filter_not (s := (univ : Finset F)) (· = 0)
      rw [hf0, Finset.card_singleton, Finset.card_univ] at hc
      have hcard_ne : (univ.filter (fun b : F => ¬ b = 0)).card = Fintype.card F - 1 := by omega
      rw [hconst, hcard_ne, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
      simp only [MvPolynomial.C_sub, MvPolynomial.C_1, map_natCast]
    rw [h0, h1]
  · simp only [hx, ↓reduceIte]
    let ψx : F →+ ZMod p :=
      { toFun := fun b => τ (x * b)
        map_zero' := by rw [mul_zero, map_zero]
        map_add' := fun b₁ b₂ => by rw [mul_add, map_add] }
    have hψx : ψx x⁻¹ ≠ 0 := by
      change τ (x * x⁻¹) ≠ 0
      rw [mul_inv_cancel₀ hx]
      exact hτ1
    have htot := sum_cycRoot_addMonoidHom_eq_zero ψx x⁻¹ hψx
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun b : F => b = 0)]
    have h0 : (∑ b ∈ univ.filter (fun b : F => b = 0),
        (ζ ^ (τ (x * b)).val) • (if b = 0 then X0 else X1)) = X0 := by
      rw [hf0, Finset.sum_singleton, mul_zero, map_zero, ZMod.val_zero, pow_zero, one_smul]
      simp only [↓reduceIte]
    have h1 : (∑ b ∈ univ.filter (fun b : F => ¬ b = 0),
        (ζ ^ (τ (x * b)).val) • (if b = 0 then X0 else X1)) = -X1 := by
      rw [← Finset.sum_filter_add_sum_filter_not univ (fun b : F => b = 0), hf0,
        Finset.sum_singleton] at htot
      have hz0 : ζ ^ (ψx 0).val = 1 := by
        change ζ ^ (τ (x * 0)).val = 1
        rw [mul_zero, map_zero, ZMod.val_zero, pow_zero]
      rw [hz0] at htot
      have hrest : (∑ b ∈ univ.filter (fun b : F => ¬ b = 0), ζ ^ (τ (x * b)).val) = -1 :=
        eq_neg_of_add_eq_zero_right htot
      calc (∑ b ∈ univ.filter (fun b : F => ¬ b = 0),
              (ζ ^ (τ (x * b)).val) • (if b = 0 then X0 else X1))
          = (∑ b ∈ univ.filter (fun b : F => ¬ b = 0), ζ ^ (τ (x * b)).val) • X1 := by
              rw [Finset.sum_smul]
              exact Finset.sum_congr rfl fun b hb => by
                simp only [(Finset.mem_filter.mp hb).right, ↓reduceIte]
        _ = -X1 := by rw [hrest, neg_one_smul]
    rw [h0, h1, sub_eq_add_neg]

/-- Character orthogonality for a linear code `C`: `∑ c ∈ C, ζ^{τ(c · y)} = |C|` if `y ∈ C^⊥`,
else `0`. -/
private theorem macwilliams_char_dual {F : Type u} [Field F] [Fintype F] {n : ℕ}
    (C : Submodule F (Fin n → F)) [DecidablePred (· ∈ C)] [DecidablePred (· ∈ orthoDualCode C)]
    {p : ℕ} [Fact (Nat.Prime p)] [NeZero p] (τ : F →+ ZMod p) (hτ1 : τ 1 ≠ 0) (y : Fin n → F) :
    let R := AdjoinRoot (cycPoly p)
    let ζ : R := AdjoinRoot.root (cycPoly p)
    (∑ c : C, ζ ^ (τ (dotProduct c.val y)).val) =
      if y ∈ orthoDualCode C then (Fintype.card C : R) else 0 := by
  classical
  intro R ζ
  by_cases hy : y ∈ orthoDualCode C
  · simp only [hy, ↓reduceIte]
    calc (∑ c : C, ζ ^ (τ (dotProduct c.val y)).val)
        = ∑ _c : C, (1 : R) := Finset.sum_congr rfl fun c _ => by
            rw [hy c.val c.property, map_zero, ZMod.val_zero, pow_zero]
      _ = (Fintype.card C : R) := by simp
  · simp only [hy, ↓reduceIte]
    have hex : ∃ c₀ : C, dotProduct c₀.val y ≠ 0 := by
      by_contra! hall
      exact hy fun c hc => hall ⟨c, hc⟩
    obtain ⟨c₀, hc₀⟩ := hex
    let ψy : C →+ ZMod p :=
      { toFun := fun c => τ (dotProduct c.val y)
        map_zero' := by simp only [Submodule.coe_zero, zero_dotProduct, map_zero]
        map_add' := fun a b => by simp only [Submodule.coe_add, add_dotProduct, map_add] }
    have hψy : ψy ((dotProduct c₀.val y)⁻¹ • c₀) ≠ 0 := by
      change τ (dotProduct ((dotProduct c₀.val y)⁻¹ • c₀.val) y) ≠ 0
      rw [smul_dotProduct, smul_eq_mul, inv_mul_cancel₀ hc₀]
      exact hτ1
    exact sum_cycRoot_addMonoidHom_eq_zero ψy _ hψy

/-- `eval₂` of `homWeightEnum C` into `MvPolynomial (Fin 2) R` matches mapping `aeval` along
`algebraMap ℤ R`. -/
private theorem eval₂_homWeightEnum_eq_map_aeval {F : Type u} [CommRing F] [Fintype F]
    [DecidableEq F] {n : ℕ} (C : Submodule F (Fin n → F)) [DecidablePred (· ∈ C)]
    {R : Type*} [CommRing R] [Algebra ℤ R] (a b : MvPolynomial (Fin 2) ℤ) :
    MvPolynomial.eval₂ (Int.castRingHom (MvPolynomial (Fin 2) R))
        ![MvPolynomial.map (algebraMap ℤ R) a, MvPolynomial.map (algebraMap ℤ R) b]
        (homWeightEnum C) =
      MvPolynomial.map (algebraMap ℤ R) (MvPolynomial.aeval ![a, b] (homWeightEnum C)) := by
  unfold homWeightEnum
  rw [MvPolynomial.eval₂_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C,
    map_mul (MvPolynomial.aeval _), map_mul (MvPolynomial.aeval _), MvPolynomial.aeval_C,
    MvPolynomial.algebraMap_eq, map_mul, map_mul, MvPolynomial.map_C]
  simp only [MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X, MvPolynomial.aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_pow, map_natCast]

/-- Single-codeword Fourier transform in `AdjoinRoot (cycPoly p)`: summing
`ζ^{τ(c · y)} X^{n - wt(y)} Y^{wt(y)}` over all `y : Fin n → F` factors coordinatewise into
`(X + (q - 1)Y)^{n - wt(c)} (X - Y)^{wt(c)}`. -/
private theorem macwilliams_char_transform {F : Type u} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} {p : ℕ} [Fact (Nat.Prime p)] [NeZero p] (τ : F →+ ZMod p) (hτ1 : τ 1 ≠ 0)
    (c : Fin n → F) :
    let R := AdjoinRoot (cycPoly p)
    let ζ : R := AdjoinRoot.root (cycPoly p)
    let X0 : MvPolynomial (Fin 2) R := MvPolynomial.X 0
    let X1 : MvPolynomial (Fin 2) R := MvPolynomial.X 1
    (∑ y : Fin n → F, (ζ ^ (τ (dotProduct c y)).val) •
      (X0 ^ (n - vecHammingWeight y) * X1 ^ vecHammingWeight y)) =
      (X0 + MvPolynomial.C ((Fintype.card F : R) - 1) * X1) ^ (n - vecHammingWeight c) *
        (X0 - X1) ^ vecHammingWeight c := by
  intro R ζ X0 X1
  have hdot_pow (y : Fin n → F) :
      ζ ^ (τ (dotProduct c y)).val = ∏ i : Fin n, ζ ^ (τ (c i * y i)).val := by
    unfold dotProduct
    rw [map_sum]
    have hind : ∀ (s : Finset (Fin n)) (g : Fin n → ZMod p),
        ζ ^ (∑ i ∈ s, g i).val = ∏ i ∈ s, ζ ^ (g i).val := fun s g =>
      Finset.induction_on s (by simp) fun i s hi ih => by
        rw [Finset.sum_insert hi, Finset.prod_insert hi, cycRoot_zmod_add, ih]
    exact hind univ (fun i => τ (c i * y i))
  calc (∑ y : Fin n → F, (ζ ^ (τ (dotProduct c y)).val) •
          (X0 ^ (n - vecHammingWeight y) * X1 ^ vecHammingWeight y))
      = ∑ y : Fin n → F, ∏ i : Fin n,
          (ζ ^ (τ (c i * y i)).val) • (if y i = 0 then X0 else X1) :=
        Finset.sum_congr rfl fun y _ => by
          rw [Finset.prod_smul, hdot_pow y, prod_ite_eq_pow_vecHammingWeight y X0 X1]
    _ = ∏ i : Fin n, ∑ b : F,
          (ζ ^ (τ (c i * b)).val) • (if b = 0 then X0 else X1) :=
        (Fintype.prod_sum (fun (i : Fin n) (b : F) =>
          (ζ ^ (τ (c i * b)).val) • (if b = 0 then X0 else X1))).symm
    _ = ∏ i : Fin n,
          if c i = 0 then X0 + MvPolynomial.C ((Fintype.card F : R) - 1) * X1 else X0 - X1 :=
        Finset.prod_congr rfl fun i _ => macwilliams_coord_sum τ hτ1 (c i)
    _ = (X0 + MvPolynomial.C ((Fintype.card F : R) - 1) * X1) ^ (n - vecHammingWeight c) *
          (X0 - X1) ^ vecHammingWeight c :=
        prod_ite_eq_pow_vecHammingWeight c _ _

/-- MacWilliams homogeneous weight-enumerator identity (MacWilliams 1963): for every finite field
`F` of cardinality `q = Fintype.card F` and every linear code `C : Submodule F (Fin n → F)`,
`|C| · W_{C^⊥}(X, Y) = W_C(X + (q - 1) Y, X - Y)` in `ℤ[X, Y]`. -/
theorem macwilliams_homWeightEnum {F : Type u} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (C : Submodule F (Fin n → F)) [DecidablePred (· ∈ C)]
    [DecidablePred (· ∈ orthoDualCode C)] :
    MvPolynomial.C ((Fintype.card F ^ Module.finrank F C : ℕ) : ℤ) *
        homWeightEnum (orthoDualCode C) =
      MvPolynomial.aeval
        ![MvPolynomial.X 0 + MvPolynomial.C ((Fintype.card F : ℤ) - 1) * MvPolynomial.X 1,
          MvPolynomial.X 0 - MvPolynomial.X 1]
        (homWeightEnum C) := by
  let p := ringChar F
  have : CharP F p := ringChar.charP F
  have hp : Nat.Prime p := CharP.char_is_prime F p
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨τ, hτ1⟩ := exists_addMonoidHom_one_ne_zero (F := F) p
  let R := AdjoinRoot (cycPoly p)
  let ζ : R := AdjoinRoot.root (cycPoly p)
  let X0 : MvPolynomial (Fin 2) R := MvPolynomial.X 0
  let X1 : MvPolynomial (Fin 2) R := MvPolynomial.X 1
  let q : ℕ := Fintype.card F
  have hswap :
      (∑ c : C,
          (X0 + MvPolynomial.C ((q : R) - 1) * X1) ^ (n - vecHammingWeight c.val) *
            (X0 - X1) ^ vecHammingWeight c.val) =
        MvPolynomial.C (Fintype.card C : R) *
          (∑ d : orthoDualCode C, X0 ^ (n - vecHammingWeight d.val) *
            X1 ^ vecHammingWeight d.val) := by
    calc (∑ c : C,
            (X0 + MvPolynomial.C ((q : R) - 1) * X1) ^ (n - vecHammingWeight c.val) *
              (X0 - X1) ^ vecHammingWeight c.val)
        = ∑ y : Fin n → F, (∑ c : C, ζ ^ (τ (dotProduct c.val y)).val) •
            (X0 ^ (n - vecHammingWeight y) * X1 ^ vecHammingWeight y) := by
            rw [Finset.sum_congr rfl fun c _ => (macwilliams_char_transform τ hτ1 c.val).symm,
              Finset.sum_comm]
            exact Finset.sum_congr rfl fun y _ => Finset.sum_smul.symm
      _ = ∑ y ∈ univ.filter (· ∈ orthoDualCode C), (Fintype.card C : R) •
            (X0 ^ (n - vecHammingWeight y) * X1 ^ vecHammingWeight y) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [macwilliams_char_dual C τ hτ1 y]
            split_ifs <;> simp
      _ = ∑ d : orthoDualCode C, (Fintype.card C : R) •
            (X0 ^ (n - vecHammingWeight d.val) * X1 ^ vecHammingWeight d.val) :=
            (Finset.sum_bij (fun (d : orthoDualCode C) _ => d.val)
              (fun d _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, d.property⟩)
              (fun _ _ _ _ h => Subtype.ext h)
              (fun y hy => ⟨⟨y, (Finset.mem_filter.mp hy).right⟩, Finset.mem_univ _, rfl⟩)
              (fun _ _ => rfl)).symm
      _ = MvPolynomial.C (Fintype.card C : R) *
            (∑ d : orthoDualCode C, X0 ^ (n - vecHammingWeight d.val) *
              X1 ^ vecHammingWeight d.val) := by
            rw [← Finset.smul_sum, Algebra.smul_def, MvPolynomial.algebraMap_eq]
  have hR_eq :
      MvPolynomial.map (algebraMap ℤ R)
          (MvPolynomial.C ((Fintype.card F ^ Module.finrank F C : ℕ) : ℤ) *
            homWeightEnum (orthoDualCode C)) =
        MvPolynomial.map (algebraMap ℤ R)
          (MvPolynomial.aeval
            ![MvPolynomial.X 0 + MvPolynomial.C ((Fintype.card F : ℤ) - 1) * MvPolynomial.X 1,
              MvPolynomial.X 0 - MvPolynomial.X 1]
            (homWeightEnum C)) := by
    have haeval_lhs := eval₂_homWeightEnum_eq_map_aeval (orthoDualCode C) (R := R)
      (MvPolynomial.X 0) (MvPolynomial.X 1)
    have haeval_id :
        MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1]
          (homWeightEnum (orthoDualCode C)) = homWeightEnum (orthoDualCode C) := by
      have hid : (![MvPolynomial.X 0, MvPolynomial.X 1] : Fin 2 → MvPolynomial (Fin 2) ℤ) =
          MvPolynomial.X := funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
      rw [hid, MvPolynomial.aeval_X_left]
      rfl
    rw [haeval_id] at haeval_lhs
    have haeval_rhs := eval₂_homWeightEnum_eq_map_aeval C (R := R)
      (MvPolynomial.X 0 + MvPolynomial.C ((Fintype.card F : ℤ) - 1) * MvPolynomial.X 1)
      (MvPolynomial.X 0 - MvPolynomial.X 1)
    conv_lhs at haeval_lhs => simp only [MvPolynomial.map_X]
    conv_lhs at haeval_rhs =>
      simp only [map_add, map_sub, map_mul, MvPolynomial.map_C, MvPolynomial.map_X,
        map_natCast, map_one]
    rw [sum_code_monomials_eq_eval₂ C, sum_code_monomials_eq_eval₂ (orthoDualCode C)] at hswap
    simp only [X0, X1, q, MvPolynomial.C_sub, MvPolynomial.C_1, map_natCast] at hswap
    rw [haeval_lhs, haeval_rhs] at hswap
    rw [map_mul, MvPolynomial.map_C, eq_intCast, Int.cast_natCast, map_natCast,
      ← Module.card_eq_pow_finrank (K := F) (V := C)]
    exact hswap.symm
  exact MvPolynomial.map_injective (algebraMap ℤ R) (cycAdjoin_intCast_injective hp.two_le) hR_eq

/-! ### Krawtchouk coefficient extraction -/

private theorem coeff_one_add_C_mul_X_pow (c : ℤ) (m i : ℕ) :
    ((1 + Polynomial.C c * Polynomial.X : Polynomial ℤ) ^ m).coeff i =
      c ^ i * (m.choose i : ℤ) := by
  rw [add_comm, add_pow, Polynomial.finsetSum_coeff]
  have hterm : ∀ j : ℕ,
      (((Polynomial.C c * Polynomial.X : Polynomial ℤ) ^ j * 1 ^ (m - j) *
          (m.choose j : Polynomial ℤ)).coeff i) =
        if i = j then c ^ j * (m.choose j : ℤ) else 0 := by
    intro j
    have hp : (Polynomial.C c * Polynomial.X : Polynomial ℤ) ^ j * 1 ^ (m - j) *
        (m.choose j : Polynomial ℤ) =
        Polynomial.C (c ^ j * (m.choose j : ℤ)) * Polynomial.X ^ j := by
      rw [mul_pow, ← Polynomial.C_pow, one_pow, mul_one, ← Polynomial.C_eq_natCast,
        mul_right_comm, ← Polynomial.C_mul]
    rw [hp, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs <;> ring
  simp_rw [hterm]
  rw [Finset.sum_ite_eq (range (m + 1)) i (fun j => c ^ j * (m.choose j : ℤ))]
  by_cases hi : i < m + 1
  · simp only [Finset.mem_range, hi, ↓reduceIte]
  · simp only [Finset.mem_range, hi, ↓reduceIte]
    have hgt : m < i := by omega
    rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, mul_zero]

private theorem coeff_pow_mul_pow_eq_krawtchoukInt (q n k w : ℕ) :
    ((1 - Polynomial.X : Polynomial ℤ) ^ w *
      (1 + Polynomial.C ((q : ℤ) - 1) * Polynomial.X) ^ (n - w)).coeff k =
      krawtchoukInt q n k w := by
  have hsub : (1 - Polynomial.X : Polynomial ℤ) = 1 + Polynomial.C (-1) * Polynomial.X := by
    simp only [Polynomial.C_neg, Polynomial.C_1, neg_mul, one_mul, sub_eq_add_neg]
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  unfold krawtchoukInt
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hsub, coeff_one_add_C_mul_X_pow (-1) w j, coeff_one_add_C_mul_X_pow ((q : ℤ) - 1) (n - w)
    (k - j)]
  ring

/-- MacWilliams Krawtchouk weight-distribution duality: for every `k : ℕ`,
`|C| · A_k(C^⊥) = ∑_{w=0}^n A_w(C) · K_k(w; n, q)` in `ℤ`. -/
theorem macwilliams_weightCount_krawtchouk {F : Type u} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (C : Submodule F (Fin n → F)) [DecidablePred (· ∈ C)]
    [DecidablePred (· ∈ orthoDualCode C)] (k : ℕ) :
    ((Fintype.card F ^ Module.finrank F C : ℕ) : ℤ) *
        (weightCount (orthoDualCode C) k : ℤ) =
      ∑ w ∈ range (n + 1), (weightCount C w : ℤ) * krawtchoukInt (Fintype.card F) n k w := by
  have hm := congrArg (fun P => (MvPolynomial.eval₂ (Int.castRingHom (Polynomial ℤ))
    ![1, (Polynomial.X : Polynomial ℤ)] P).coeff k) (macwilliams_homWeightEnum C)
  have hlhs :
      (MvPolynomial.eval₂ (Int.castRingHom (Polynomial ℤ)) ![1, (Polynomial.X : Polynomial ℤ)]
          (MvPolynomial.C ((Fintype.card F ^ Module.finrank F C : ℕ) : ℤ) *
            homWeightEnum (orthoDualCode C))).coeff k =
        ((Fintype.card F ^ Module.finrank F C : ℕ) : ℤ) *
          (weightCount (orthoDualCode C) k : ℤ) := by
    unfold homWeightEnum
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, MvPolynomial.eval₂_sum]
    have hsum_eq :
        (∑ w ∈ range (n + 1),
            MvPolynomial.eval₂ (Int.castRingHom (Polynomial ℤ)) ![1, (Polynomial.X : Polynomial ℤ)]
              (MvPolynomial.C (weightCount (orthoDualCode C) w : ℤ) *
                MvPolynomial.X 0 ^ (n - w) * MvPolynomial.X 1 ^ w)) =
          ∑ w ∈ range (n + 1),
            Polynomial.C (weightCount (orthoDualCode C) w : ℤ) * Polynomial.X ^ w := by
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C]
      simp only [MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, one_pow, mul_one, eq_intCast]
    rw [hsum_eq, eq_intCast, ← Polynomial.C_eq_intCast, Polynomial.coeff_C_mul,
    Polynomial.finsetSum_coeff]
    congr 1
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq (range (n + 1)) k]
    by_cases hk : k ≤ n
    · have hmem : k ∈ range (n + 1) := Finset.mem_range.mpr (by omega)
      simp only [hmem, ↓reduceIte]
    · have hnmem : k ∉ range (n + 1) := by rw [Finset.mem_range]; omega
      simp only [hnmem, ↓reduceIte]
      symm
      rw [Nat.cast_eq_zero]
      unfold weightCount
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro c _ hc
      have hle : vecHammingWeight c ≤ n := by
        unfold vecHammingWeight
        exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
      omega
  have hrhs :
      (MvPolynomial.eval₂ (Int.castRingHom (Polynomial ℤ)) ![1, (Polynomial.X : Polynomial ℤ)]
          (MvPolynomial.aeval
            ![MvPolynomial.X 0 + MvPolynomial.C ((Fintype.card F : ℤ) - 1) * MvPolynomial.X 1,
              MvPolynomial.X 0 - MvPolynomial.X 1]
            (homWeightEnum C))).coeff k =
        ∑ w ∈ range (n + 1), (weightCount C w : ℤ) * krawtchoukInt (Fintype.card F) n k w := by
    unfold homWeightEnum
    rw [map_sum, MvPolynomial.eval₂_sum, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [map_mul, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
      MvPolynomial.eval₂_mul, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C]
    have hqC :
        MvPolynomial.eval₂ (Int.castRingHom (Polynomial ℤ)) ![1, (Polynomial.X : Polynomial ℤ)]
          (((Fintype.card F : ℤ) - 1 : ℤ) : MvPolynomial (Fin 2) ℤ) =
        Polynomial.C ((Fintype.card F : ℤ) - 1) := by
      change MvPolynomial.eval₂Hom (Int.castRingHom (Polynomial ℤ))
        ![1, (Polynomial.X : Polynomial ℤ)]
        (((Fintype.card F : ℤ) - 1 : ℤ) : MvPolynomial (Fin 2) ℤ) = _
      rw [map_intCast, (Polynomial.C_eq_intCast _).symm]
      rfl
    simp only [map_pow, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, MvPolynomial.eval₂_pow, MvPolynomial.eval₂_add,
      MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, eq_intCast,
      Int.cast_natCast]
    rw [hqC]
    have hterm :
        (((weightCount C w : ℕ) : Polynomial ℤ) *
            (1 + Polynomial.C ((Fintype.card F : ℤ) - 1) * Polynomial.X) ^ (n - w) *
            (1 - Polynomial.X) ^ w) =
          Polynomial.C (weightCount C w : ℤ) *
            ((1 - Polynomial.X) ^ w *
              (1 + Polynomial.C ((Fintype.card F : ℤ) - 1) * Polynomial.X) ^ (n - w)) := by
      rw [← Polynomial.C_eq_natCast]
      ring
    rw [hterm, Polynomial.coeff_C_mul, coeff_pow_mul_pow_eq_krawtchoukInt]
  rw [hlhs, hrhs] at hm
  exact hm

/-! ### Pless (1963) moments, all-`q` `ℚ`-Delsarte (1973) LP bound, & exact MDS weights -/

/-- Computable Stirling numbers of the second kind `S(m, r)`. -/
@[expose] def stirlingSnd : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | m + 1, r + 1 => stirlingSnd m r + (r + 1) * stirlingSnd m (r + 1)

/-- A linear code `C ≤ Fin n → F` is Maximum Distance Separable (MDS) if every nonzero codeword
attains the Singleton bound `n + 1 ≤ finrank F C + vecHammingWeight c` [Singleton1964]. -/
@[expose] def IsMDSCode {F : Type u} [Field F] [DecidableEq F] {n : ℕ}
    (C : Submodule F (Fin n → F)) : Prop :=
  ∀ c ∈ C, c ≠ 0 → n + 1 ≤ Module.finrank F C + vecHammingWeight c

/-- Explicit `[n, k, n - k + 1]_q` Reed–Solomon linear code on `n` distinct evaluation points
`pts : Fin n ↪ F`. -/
@[expose] def reedSolomonSubmodule {F : Type u} [Field F] {n : ℕ}
    (pts : Fin n ↪ F) (k : ℕ) : Submodule F (Fin n → F) :=
  Submodule.span F (Set.range fun j : Fin k => fun i : Fin n => pts i ^ j.val)

/-! ### Pless binomial and Stirling power moments -/

private theorem homWeightEnum_congr {F : Type*} [CommRing F] [Fintype F] [DecidableEq F] {n : ℕ}
    {C D : Submodule F (Fin n → F)} [DecidablePred (· ∈ C)] [DecidablePred (· ∈ D)]
    (hCD : C = D) : homWeightEnum C = homWeightEnum D := by
  unfold homWeightEnum weightCount
  refine sum_congr rfl fun w _ => ?_
  have hcard :
      (univ.filter fun c : Fin n → F => c ∈ C ∧ vecHammingWeight c = w) =
        (univ.filter fun c : Fin n → F => c ∈ D ∧ vecHammingWeight c = w) := by
    ext c
    simp [hCD]
  rw [hcard]

private theorem poly_coeff_mul_X_pow_of_lt {R : Type*} [Semiring R] (p : Polynomial R) :
    ∀ {j r : ℕ}, r < j → (p * Polynomial.X ^ j).coeff r = 0
  | 0, _, hr => absurd hr (Nat.not_lt_zero _)
  | j + 1, 0, _ => by
    rw [pow_succ, ← mul_assoc, Polynomial.coeff_mul_X_zero]
  | j + 1, r + 1, hr => by
    rw [pow_succ, ← mul_assoc, Polynomial.coeff_mul_X]
    exact poly_coeff_mul_X_pow_of_lt p (Nat.lt_of_succ_lt_succ hr)

private theorem coeff_C_add_X_pow (a : ℤ) (m r : ℕ) :
    ((Polynomial.C a + Polynomial.X) ^ m).coeff r = a ^ (m - r) * (m.choose r : ℤ) := by
  rw [add_comm, add_pow, Polynomial.finsetSum_coeff]
  have hterm : ∀ x : ℕ,
      (Polynomial.X ^ x * Polynomial.C a ^ (m - x) * (m.choose x : Polynomial ℤ)).coeff r =
        if r = x then a ^ (m - x) * (m.choose x : ℤ) else 0 := by
    intro x
    rw [← Polynomial.C_pow, ← Polynomial.C_eq_natCast, Polynomial.coeff_mul_C,
      Polynomial.coeff_mul_C, Polynomial.coeff_X_pow]
    split_ifs <;> simp
  simp_rw [hterm]
  by_cases hr : r ≤ m
  · rw [sum_eq_single r]
    · simp
    · intro b _ hbr
      exact ite_eq_right fun hrb => hbr hrb.symm
    · intro hr'
      exact absurd (mem_range.mpr (Nat.lt_succ_of_le hr)) hr'
  · have hlt : m < r := Nat.lt_of_not_ge hr
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero]
    refine sum_eq_zero fun b hb => ?_
    have hbr : r ≠ b := by
      have hbm : b < m + 1 := mem_range.mp hb
      omega
    exact ite_eq_right hbr

private theorem coeff_C_add_X_pow_mul_X_pow (a : ℤ) {n j r : ℕ} (hr : r ≤ n) :
    (((Polynomial.C a + Polynomial.X) ^ (n - j)) * Polynomial.X ^ j).coeff r =
      if j ≤ r then a ^ (n - r) * ((n - j).choose (r - j) : ℤ) else 0 := by
  by_cases hj : j ≤ r
  · rw [ite_eq_left hj]
    have hrj : r = (r - j) + j := (Nat.sub_add_cancel hj).symm
    conv_lhs => rw [hrj]
    rw [Polynomial.coeff_mul_X_pow, coeff_C_add_X_pow]
    have hsub : n - j - (r - j) = n - r := by omega
    rw [hsub]
  · rw [ite_eq_right hj]
    exact poly_coeff_mul_X_pow_of_lt _ (Nat.lt_of_not_ge hj)

private theorem aeval_C_polyInt (v : Fin 2 → Polynomial ℤ) (z : ℤ) :
    MvPolynomial.aeval v (MvPolynomial.C z) = Polynomial.C z := by
  rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, Polynomial.algebraMap_eq]

private theorem aeval_C_mvPoly (v : Fin 2 → MvPolynomial (Fin 2) ℤ) (z : ℤ) :
    MvPolynomial.aeval v (MvPolynomial.C z) = MvPolynomial.C z := by
  rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]

private theorem sum_range_ite_le {R : Type*} [AddCommMonoid R] {r n : ℕ} (hr : r ≤ n)
    (f : ℕ → R) :
    ∑ j ∈ range (n + 1), (if j ≤ r then f j else 0) = ∑ j ∈ range (r + 1), f j := by
  rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hr))]
  · exact Finset.sum_congr rfl fun j hj => ite_eq_left (Nat.lt_succ_iff.mp (mem_range.mp hj))
  · exact fun j _ hnot => ite_eq_right fun hle => hnot (mem_range.mpr (Nat.lt_succ_of_le hle))

private theorem pless_binomial_moment_of_le {F : Type u} [Field F] [Fintype F] [DecidableEq F]
    {n r : ℕ} (hr : r ≤ n) (C : Submodule F (Fin n → F)) [DecidablePred (· ∈ C)]
    [DecidablePred (· ∈ orthoDualCode C)] :
    Fintype.card F ^ r * ∑ w ∈ range (n + 1), weightCount C w * (n - w).choose r =
      Fintype.card F ^ Module.finrank F C *
        ∑ j ∈ range (r + 1), weightCount (orthoDualCode C) j * (n - j).choose (r - j) := by
  classical
  obtain ⟨hdim, hbidual_eq⟩ := finrank_add_finrank_orthoDualCode_and_bidual C
  set q := Fintype.card F
  have hm := macwilliams_homWeightEnum (orthoDualCode C)
  rw [homWeightEnum_congr hbidual_eq] at hm
  let φ : MvPolynomial (Fin 2) ℤ →ₐ[ℤ] Polynomial ℤ := MvPolynomial.aeval ![1 + Polynomial.X, 1]
  have hφ := congrArg (fun p => (φ p).coeff r) hm
  have hlhs :
      (φ (MvPolynomial.C ((q ^ Module.finrank F (orthoDualCode C) : ℕ) : ℤ) *
          homWeightEnum C)).coeff r =
        ((q ^ Module.finrank F (orthoDualCode C) *
          ∑ w ∈ range (n + 1), weightCount C w * (n - w).choose r : ℕ) : ℤ) := by
    unfold homWeightEnum
    simp only [φ, map_mul, map_sum, map_pow, aeval_C_polyInt, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_pow, mul_one]
    rw [Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
    have h1 : (1 : Polynomial ℤ) + Polynomial.X = Polynomial.C 1 + Polynomial.X := by simp
    simp only [Polynomial.coeff_C_mul, h1, coeff_C_add_X_pow, one_pow, one_mul, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_sum]
  have hrhs :
      (φ (MvPolynomial.aeval
          ![MvPolynomial.X 0 + MvPolynomial.C ((q : ℤ) - 1) * MvPolynomial.X 1,
            MvPolynomial.X 0 - MvPolynomial.X 1]
          (homWeightEnum (orthoDualCode C)))).coeff r =
        ((q ^ (n - r) *
          ∑ j ∈ range (r + 1), weightCount (orthoDualCode C) j * (n - j).choose (r - j) : ℕ) :
          ℤ) := by
    unfold homWeightEnum
    simp only [φ, map_sum, map_mul, map_pow, map_add, map_sub, aeval_C_mvPoly, aeval_C_polyInt,
      MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hX0 : (1 : Polynomial ℤ) + Polynomial.X + (Polynomial.C (q : ℤ) - Polynomial.C 1) * 1 =
        Polynomial.C (q : ℤ) + Polynomial.X := by rw [mul_one, Polynomial.C_1]; ring
    have hX1 : (1 : Polynomial ℤ) + Polynomial.X - 1 = Polynomial.X := by ring
    simp only [hX0, hX1, mul_assoc, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
      coeff_C_add_X_pow_mul_X_pow _ hr]
    simp_rw [mul_ite, mul_zero]
    rw [sum_range_ite_le hr]
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sum, mul_sum]
    refine sum_congr rfl fun _ _ => by ring
  rw [hlhs, hrhs] at hφ
  have hnat :
      q ^ Module.finrank F (orthoDualCode C) *
          ∑ w ∈ range (n + 1), weightCount C w * (n - w).choose r =
        q ^ (n - r) *
          ∑ j ∈ range (r + 1), weightCount (orthoDualCode C) j * (n - j).choose (r - j) :=
    Nat.cast_injective hφ
  have hmul :
      q ^ Module.finrank F (orthoDualCode C) *
          (q ^ r * ∑ w ∈ range (n + 1), weightCount C w * (n - w).choose r) =
        q ^ Module.finrank F (orthoDualCode C) *
          (q ^ Module.finrank F C *
            ∑ j ∈ range (r + 1), weightCount (orthoDualCode C) j * (n - j).choose (r - j)) := by
    calc q ^ Module.finrank F (orthoDualCode C) *
            (q ^ r * ∑ w ∈ range (n + 1), weightCount C w * (n - w).choose r)
        = q ^ r * (q ^ (n - r) *
            ∑ j ∈ range (r + 1), weightCount (orthoDualCode C) j * (n - j).choose (r - j)) := by
          rw [← hnat]
          ring
      _ = q ^ (Module.finrank F C + Module.finrank F (orthoDualCode C)) *
            ∑ j ∈ range (r + 1), weightCount (orthoDualCode C) j * (n - j).choose (r - j) := by
          rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hr, hdim]
      _ = q ^ Module.finrank F (orthoDualCode C) *
            (q ^ Module.finrank F C *
              ∑ j ∈ range (r + 1), weightCount (orthoDualCode C) j * (n - j).choose (r - j)) := by
          rw [pow_add]
          ring
  exact Nat.mul_left_cancel (pow_pos Fintype.card_pos _) hmul

private theorem pless_binomial_moment_of_lt {F : Type u} [Field F] [Fintype F] [DecidableEq F]
    {n r : ℕ} (hr : n < r) (C : Submodule F (Fin n → F)) [DecidablePred (· ∈ C)]
    [DecidablePred (· ∈ orthoDualCode C)] :
    Fintype.card F ^ r * ∑ w ∈ range (n + 1), weightCount C w * (n - w).choose r =
      Fintype.card F ^ Module.finrank F C *
        ∑ j ∈ range (r + 1), weightCount (orthoDualCode C) j * (n - j).choose (r - j) := by
  have hlhs : ∑ w ∈ range (n + 1), weightCount C w * (n - w).choose r = 0 :=
    Finset.sum_eq_zero fun w _ => by rw [Nat.choose_eq_zero_of_lt (by omega), mul_zero]
  have hrhs :
      ∑ j ∈ range (r + 1), weightCount (orthoDualCode C) j * (n - j).choose (r - j) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hjn : j ≤ n
    · rw [Nat.choose_eq_zero_of_lt (by omega), mul_zero]
    · have hwc : weightCount (orthoDualCode C) j = 0 := by
        rw [weightCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        rintro c - ⟨_, hcw⟩
        have hle : vecHammingWeight c ≤ n :=
          (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
        omega
      rw [hwc, zero_mul]
  rw [hlhs, hrhs, mul_zero, mul_zero]

/-- Pless binomial-moment identity (Pless 1963): for every `r : ℕ`,
`q^r ∑_{w=0}^n A_w(C) C(n - w, r) = |C| ∑_{j=0}^r A_j(C^⊥) C(n - j, r - j)`. -/
theorem pless_binomial_moment {F : Type u} [Field F] [Fintype F] [DecidableEq F] {n r : ℕ}
    (C : Submodule F (Fin n → F)) [DecidablePred (· ∈ C)]
    [DecidablePred (· ∈ orthoDualCode C)] :
    Fintype.card F ^ r * ∑ w ∈ range (n + 1), weightCount C w * (n - w).choose r =
      Fintype.card F ^ Module.finrank F C *
        ∑ j ∈ range (r + 1), weightCount (orthoDualCode C) j * (n - j).choose (r - j) := by
  rcases le_or_gt r n with hr | hr
  · exact pless_binomial_moment_of_le hr C
  · exact pless_binomial_moment_of_lt hr C

private theorem stirlingSnd_eq_zero_of_lt : ∀ {m r : ℕ}, m < r → stirlingSnd m r = 0
  | 0, _ + 1, _ => rfl
  | m + 1, r + 1, h => by
    have hmr : m < r := Nat.lt_of_succ_lt_succ h
    have hmr1 : m < r + 1 := Nat.lt_succ_of_lt hmr
    simp only [stirlingSnd, stirlingSnd_eq_zero_of_lt hmr, stirlingSnd_eq_zero_of_lt hmr1,
      mul_zero, add_zero]

private theorem mul_choose_eq_succ_choose_add (x r : ℕ) :
    x * x.choose r = (r + 1) * x.choose (r + 1) + r * x.choose r := by
  by_cases hr : r ≤ x
  · have h := Nat.choose_succ_right_eq x r
    calc
      x * x.choose r = ((x - r) + r) * x.choose r := by rw [Nat.sub_add_cancel hr]
      _ = x.choose r * (x - r) + r * x.choose r := by ring
      _ = x.choose (r + 1) * (r + 1) + r * x.choose r := by rw [h]
      _ = (r + 1) * x.choose (r + 1) + r * x.choose r := by ring
  · have hlt : x < r := Nat.lt_of_not_ge hr
    have hlt1 : x < r + 1 := Nat.lt_succ_of_lt hlt
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.choose_eq_zero_of_lt hlt1]
    ring

private theorem pow_eq_sum_stirlingSnd (x : ℕ) :
    ∀ m : ℕ, x ^ m = ∑ r ∈ range (m + 1), r.factorial * stirlingSnd m r * x.choose r
  | 0 => by simp [stirlingSnd]
  | m + 1 => by
    rw [pow_succ, pow_eq_sum_stirlingSnd x m, sum_mul]
    have hstep :
        ∑ r ∈ range (m + 1), r.factorial * stirlingSnd m r * x.choose r * x =
          (∑ r ∈ range (m + 1), (r + 1).factorial * stirlingSnd m r * x.choose (r + 1)) +
            ∑ r ∈ range (m + 1), r.factorial * (r * stirlingSnd m r) * x.choose r := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun r _ => ?_
      calc
        r.factorial * stirlingSnd m r * x.choose r * x
          = r.factorial * stirlingSnd m r * (x * x.choose r) := by ring
        _ = r.factorial * stirlingSnd m r *
              ((r + 1) * x.choose (r + 1) + r * x.choose r) := by
              rw [mul_choose_eq_succ_choose_add]
        _ = ((r + 1) * r.factorial) * stirlingSnd m r * x.choose (r + 1) +
              r.factorial * (r * stirlingSnd m r) * x.choose r := by ring
        _ = (r + 1).factorial * stirlingSnd m r * x.choose (r + 1) +
              r.factorial * (r * stirlingSnd m r) * x.choose r := by rw [Nat.factorial_succ]
    rw [hstep]
    conv_rhs => rw [sum_range_succ']
    simp only [stirlingSnd, mul_zero, zero_mul, add_zero]
    rw [show ∑ k ∈ range (m + 1),
          (k + 1).factorial * (stirlingSnd m k + (k + 1) * stirlingSnd m (k + 1)) *
            x.choose (k + 1) =
        (∑ k ∈ range (m + 1), (k + 1).factorial * stirlingSnd m k * x.choose (k + 1)) +
          ∑ k ∈ range (m + 1),
            (k + 1).factorial * ((k + 1) * stirlingSnd m (k + 1)) * x.choose (k + 1) by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun k _ => ?_
        ring]
    congr 1
    rw [sum_range_succ']
    simp only [zero_mul, mul_zero, add_zero]
    rw [sum_range_succ (fun k =>
      (k + 1).factorial * ((k + 1) * stirlingSnd m (k + 1)) * x.choose (k + 1)) m]
    rw [stirlingSnd_eq_zero_of_lt (Nat.lt_succ_self m)]
    ring

/-- Pless Stirling power-moment identity (Pless 1963): expresses
`q^m ∑_{w=0}^n A_w(C) (n - w)^m` in terms of `A_0(C^⊥), …, A_{min m n}(C^⊥)`. -/
theorem pless_power_moment {F : Type u} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (C : Submodule F (Fin n → F)) [DecidablePred (· ∈ C)]
    [DecidablePred (· ∈ orthoDualCode C)] (m : ℕ) :
    Fintype.card F ^ m * ∑ w ∈ range (n + 1), weightCount C w * (n - w) ^ m =
      Fintype.card F ^ Module.finrank F C *
        ∑ j ∈ range (min m n + 1), weightCount (orthoDualCode C) j *
          ∑ r ∈ Icc j (min m n),
            r.factorial * stirlingSnd m r * Fintype.card F ^ (m - r) * (n - j).choose (r - j) := by
  set q := Fintype.card F
  set M := min m n
  have hpow_trunc (w : ℕ) :
      (n - w) ^ m = ∑ r ∈ range (M + 1), r.factorial * stirlingSnd m r * (n - w).choose r := by
    rw [pow_eq_sum_stirlingSnd (n - w) m]
    symm
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (Nat.min_le_left m n)))
      fun r hr hnot => ?_
    have hrm : r ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hr)
    have hMr : min m n < r := Nat.not_lt.mp (fun h => hnot (mem_range.mpr h))
    have hlt : n - w < r := by omega
    rw [Nat.choose_eq_zero_of_lt hlt, mul_zero]
  have hlhs :
      q ^ m * ∑ w ∈ range (n + 1), weightCount C w * (n - w) ^ m =
        ∑ r ∈ range (M + 1),
          r.factorial * stirlingSnd m r * q ^ (m - r) *
            (q ^ r * ∑ w ∈ range (n + 1), weightCount C w * (n - w).choose r) := by
    simp_rw [hpow_trunc, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun r hr => ?_
    have hrm : r ≤ m := le_trans (Nat.lt_succ_iff.mp (mem_range.mp hr)) (Nat.min_le_left m n)
    have hqm : q ^ m = q ^ (m - r) * q ^ r := by rw [← pow_add, Nat.sub_add_cancel hrm]
    exact sum_congr rfl fun _ _ => by rw [hqm]; ring
  rw [hlhs]
  have hstep :
      ∑ r ∈ range (M + 1),
        r.factorial * stirlingSnd m r * q ^ (m - r) *
          (q ^ r * ∑ w ∈ range (n + 1), weightCount C w * (n - w).choose r) =
      q ^ Module.finrank F C *
        ∑ r ∈ range (M + 1),
          r.factorial * stirlingSnd m r * q ^ (m - r) *
            ∑ j ∈ range (r + 1), weightCount (orthoDualCode C) j * (n - j).choose (r - j) := by
    rw [mul_sum]
    refine sum_congr rfl fun r _ => ?_
    rw [pless_binomial_moment C]
    ring
  rw [hstep]
  congr 1
  have hswap :
      (∑ r ∈ range (M + 1),
        r.factorial * stirlingSnd m r * q ^ (m - r) *
          ∑ j ∈ range (r + 1), weightCount (orthoDualCode C) j * (n - j).choose (r - j)) =
      ∑ r ∈ range (M + 1), ∑ j ∈ range (M + 1),
        if j ≤ r then
          weightCount (orthoDualCode C) j *
            (r.factorial * stirlingSnd m r * q ^ (m - r) * (n - j).choose (r - j))
        else 0 := by
    refine sum_congr rfl fun r hr => ?_
    rw [sum_range_ite_le (Nat.lt_succ_iff.mp (mem_range.mp hr)), mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [hswap, sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum, ← sum_filter]
  have hfilt : (range (M + 1)).filter (fun r => j ≤ r) = Icc j M := by
    ext r
    simp only [mem_filter, mem_range, mem_Icc]
    omega
  rw [hfilt]

/-! ### All-alphabet Krawtchouk nonnegativity and `ℚ`-Delsarte LP bound -/

private def krawtchoukVec {α : Type u} [Fintype α] [DecidableEq α] {n : ℕ}
    (x : Fin n → α) (T : Finset (Fin n)) (f : T → α) : ℤ :=
  ∏ i : T, if f i = x i.val then (Fintype.card α : ℤ) - 1 else -1

private theorem sum_krawtchoukVec_coord {α : Type u} [Fintype α] [DecidableEq α] (u v : α) :
    ∑ a : α,
        (if a = u then (Fintype.card α : ℤ) - 1 else -1) *
          (if a = v then (Fintype.card α : ℤ) - 1 else -1) =
      (Fintype.card α : ℤ) * if u = v then (Fintype.card α : ℤ) - 1 else -1 := by
  set q : ℤ := (Fintype.card α : ℤ)
  have hite : ∀ (a w : α), (if a = w then q - 1 else -1) = (if a = w then q else 0) - 1 := by
    intro a w
    split_ifs <;> ring
  simp_rw [hite]
  have hexp : ∀ a : α,
      ((if a = u then q else 0) - 1) * ((if a = v then q else 0) - 1) =
        (if a = u then if u = v then q * q else 0 else 0) -
          (if a = u then q else 0) - (if a = v then q else 0) + 1 := by
    intro a
    by_cases hau : a = u
    · subst hau
      rcases eq_or_ne a v with rfl | huv
      · simp only [↓reduceIte]
        ring
      · simp only [ite_eq_right huv, ↓reduceIte]
        ring
    · simp only [ite_eq_right hau]
      rcases eq_or_ne a v with rfl | hav
      · simp only [↓reduceIte]
        ring
      · simp only [ite_eq_right hav]
        ring
  simp_rw [hexp, sum_add_distrib, sum_sub_distrib]
  simp only [sum_ite_eq', mem_univ, ↓reduceIte]
  have h1 : ∑ _a : α, (1 : ℤ) = q := by simp [q]
  rw [h1]
  rcases eq_or_ne u v with rfl | huv
  · simp only [↓reduceIte]
    ring
  · simp only [ite_eq_right huv]
    ring

private theorem sum_krawtchoukVec_mul {α : Type u} [Fintype α] [DecidableEq α] {n : ℕ}
    (x y : Fin n → α) (T : Finset (Fin n)) :
    ∑ f : T → α, krawtchoukVec x T f * krawtchoukVec y T f =
      (Fintype.card α : ℤ) ^ T.card *
        ((-1 : ℤ) ^ (T.filter fun i => x i ≠ y i).card *
          ((Fintype.card α : ℤ) - 1) ^ (T.card - (T.filter fun i => x i ≠ y i).card)) := by
  unfold krawtchoukVec
  simp_rw [← prod_mul_distrib]
  rw [(Fintype.prod_sum fun (i : T) (a : α) =>
    (if a = x i.val then (Fintype.card α : ℤ) - 1 else -1) *
      (if a = y i.val then (Fintype.card α : ℤ) - 1 else -1)).symm]
  simp_rw [sum_krawtchoukVec_coord]
  rw [prod_mul_distrib]
  have hqpow : (∏ _i : T, (Fintype.card α : ℤ)) = (Fintype.card α : ℤ) ^ T.card := by
    simp
  rw [hqpow, prod_coe_sort T (fun i => if x i = y i then (Fintype.card α : ℤ) - 1 else -1),
    prod_ite, prod_const, prod_const]
  have hcard :
      (T.filter fun i => x i = y i).card + (T.filter fun i => ¬ x i = y i).card = T.card :=
    card_filter_add_card_filter_not _
  have hneq : (T.filter fun i => ¬ x i = y i) = T.filter fun i => x i ≠ y i := rfl
  rw [hneq] at hcard ⊢
  have heq : (T.filter fun i => x i = y i).card = T.card - (T.filter fun i => x i ≠ y i).card := by
    omega
  rw [heq]
  ring

private theorem pow_mul_krawtchoukInt_eq_sum_powersetCard {α : Type u} [Fintype α] [DecidableEq α]
    {n : ℕ} (x y : Fin n → α) (k : ℕ) :
    (Fintype.card α : ℤ) ^ k * krawtchoukInt (Fintype.card α) n k (vecHammingDist x y) =
      ∑ T ∈ (univ : Finset (Fin n)).powersetCard k,
        ∑ f : T → α, krawtchoukVec x T f * krawtchoukVec y T f := by
  set q : ℤ := (Fintype.card α : ℤ)
  set D : Finset (Fin n) := univ.filter fun i => x i ≠ y i
  set E : Finset (Fin n) := univ.filter fun i => x i = y i
  have hdisjDE : Disjoint D E := by
    rw [disjoint_left]
    intro i hiD hiE
    exact (mem_filter.mp hiD).right (mem_filter.mp hiE).right
  have hunionDE : D ∪ E = univ := by
    ext i
    simp only [D, E, mem_union, mem_filter, mem_univ, true_and, iff_true]
    exact ne_or_eq (x i) (y i)
  have hDcard : D.card = vecHammingDist x y := rfl
  have hEcard : E.card = n - vecHammingDist x y := by
    have hsum : D.card + E.card = n := by
      rw [← card_union_of_disjoint hdisjDE, hunionDE, card_univ, Fintype.card_fin]
    omega
  have hrhs_step :
      ∑ T ∈ (univ : Finset (Fin n)).powersetCard k,
        ∑ f : T → α, krawtchoukVec x T f * krawtchoukVec y T f =
      ∑ T ∈ (univ : Finset (Fin n)).powersetCard k,
        q ^ k * ((-1 : ℤ) ^ (T ∩ D).card * (q - 1) ^ (k - (T ∩ D).card)) := by
    refine sum_congr rfl fun T hT => ?_
    rw [sum_krawtchoukVec_mul, (mem_powersetCard.mp hT).right]
    have hfilt : (T.filter fun i => x i ≠ y i) = T ∩ D := by
      ext i
      simp [D]
    rw [hfilt]
  rw [hrhs_step]
  have hinterD {A B : Finset (Fin n)} (hA : A ⊆ D) (hB : B ⊆ E) : (A ∪ B) ∩ D = A := by
    rw [union_inter_distrib_right, inter_eq_left.mpr hA,
      disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hB hdisjDE.symm), union_empty]
  have hinterE {A B : Finset (Fin n)} (hA : A ⊆ D) (hB : B ⊆ E) : (A ∪ B) ∩ E = B := by
    rw [union_inter_distrib_right,
      disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hA hdisjDE), empty_union,
      inter_eq_left.mpr hB]
  let S := (range (k + 1)).sigma fun j => D.powersetCard j ×ˢ E.powersetCard (k - j)
  have hbij :
      ∑ p ∈ S, q ^ k * ((-1 : ℤ) ^ p.fst * (q - 1) ^ (k - p.fst)) =
        ∑ T ∈ (univ : Finset (Fin n)).powersetCard k,
          q ^ k * ((-1 : ℤ) ^ (T ∩ D).card * (q - 1) ^ (k - (T ∩ D).card)) := by
    refine sum_bij (fun p _ => p.snd.fst ∪ p.snd.snd) ?_ ?_ ?_ ?_
    · rintro ⟨j, T₁, T₂⟩ hp
      simp only [S, mem_sigma, mem_range, mem_product, mem_powersetCard] at hp
      rcases hp with ⟨hjk, ⟨hT₁D, hT₁c⟩, ⟨hT₂E, hT₂c⟩⟩
      rw [mem_powersetCard]
      refine ⟨subset_univ _, ?_⟩
      rw [card_union_of_disjoint (Disjoint.mono hT₁D hT₂E hdisjDE), hT₁c, hT₂c]
      omega
    · rintro ⟨j₁, T₁, T₂⟩ hp₁ ⟨j₂, U₁, U₂⟩ hp₂ heq
      simp only [S, mem_sigma, mem_range, mem_product, mem_powersetCard] at hp₁ hp₂
      rcases hp₁ with ⟨_, ⟨hT₁D, hT₁c⟩, ⟨hT₂E, _⟩⟩
      rcases hp₂ with ⟨_, ⟨hU₁D, hU₁c⟩, ⟨hU₂E, _⟩⟩
      have hT₁ : T₁ = U₁ := by
        rw [← hinterD hT₁D hT₂E, heq, hinterD hU₁D hU₂E]
      have hT₂ : T₂ = U₂ := by
        rw [← hinterE hT₁D hT₂E, heq, hinterE hU₁D hU₂E]
      have hj : j₁ = j₂ := by rw [← hT₁c, hT₁, hU₁c]
      subst hj hT₁ hT₂
      rfl
    · intro T hT
      have hTcard : T.card = k := (mem_powersetCard.mp hT).right
      refine ⟨⟨(T ∩ D).card, (T ∩ D, T ∩ E)⟩, ?_, ?_⟩
      · simp only [S, mem_sigma, mem_range, mem_product, mem_powersetCard]
        have hdisj : Disjoint (T ∩ D) (T ∩ E) :=
          Disjoint.mono inter_subset_right inter_subset_right hdisjDE
        have hunion : (T ∩ D) ∪ (T ∩ E) = T := by
          rw [← inter_union_distrib_left, hunionDE, inter_univ]
        have hsum : (T ∩ D).card + (T ∩ E).card = k := by
          rw [← card_union_of_disjoint hdisj, hunion, hTcard]
        refine ⟨by omega, ⟨inter_subset_right, trivial⟩, ⟨inter_subset_right, by omega⟩⟩
      · rw [← inter_union_distrib_left, hunionDE, inter_univ]
    · rintro ⟨j, T₁, T₂⟩ hp
      simp only [S, mem_sigma, mem_range, mem_product, mem_powersetCard] at hp
      rcases hp with ⟨_, ⟨hT₁D, hT₁c⟩, ⟨hT₂E, _⟩⟩
      rw [hinterD hT₁D hT₂E, hT₁c]
  rw [← hbij]
  simp only [S, sum_sigma, sum_const, card_product, card_powersetCard, hDcard, hEcard,
    nsmul_eq_mul, Nat.cast_mul]
  unfold krawtchoukInt
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  ring

/-- All-alphabet MacWilliams–Delsarte `ℤ`-positivity [Delsarte1973]: for every finite alphabet
`α`, unrestricted code `C : Finset (Fin n → α)`, and `k : ℕ`,
`0 ≤ ∑_{x, y ∈ C} K_k(d(x, y); n, |α|)`. -/
theorem sum_krawtchoukInt_vecHammingDist_nonneg {α : Type u} [Fintype α] [DecidableEq α] {n : ℕ}
    (C : Finset (Fin n → α)) (k : ℕ) :
    0 ≤ ∑ x ∈ C, ∑ y ∈ C, krawtchoukInt (Fintype.card α) n k (vecHammingDist x y) := by
  by_cases hq : 0 < Fintype.card α
  · have hqpow : (0 : ℤ) < (Fintype.card α : ℤ) ^ k :=
      pow_pos (Nat.cast_pos.mpr hq) k
    have hmul :
        (Fintype.card α : ℤ) ^ k *
            ∑ x ∈ C, ∑ y ∈ C, krawtchoukInt (Fintype.card α) n k (vecHammingDist x y) =
          ∑ T ∈ (univ : Finset (Fin n)).powersetCard k,
            ∑ f : T → α, (∑ x ∈ C, krawtchoukVec x T f) ^ 2 := by
      simp_rw [mul_sum, pow_mul_krawtchoukInt_eq_sum_powersetCard]
      calc
        ∑ x ∈ C, ∑ y ∈ C, ∑ T ∈ (univ : Finset (Fin n)).powersetCard k,
            ∑ f : T → α, krawtchoukVec x T f * krawtchoukVec y T f
          = ∑ x ∈ C, ∑ T ∈ (univ : Finset (Fin n)).powersetCard k,
              ∑ y ∈ C, ∑ f : T → α, krawtchoukVec x T f * krawtchoukVec y T f := by
              refine sum_congr rfl fun _ _ => sum_comm
        _ = ∑ T ∈ (univ : Finset (Fin n)).powersetCard k,
              ∑ x ∈ C, ∑ f : T → α, ∑ y ∈ C, krawtchoukVec x T f * krawtchoukVec y T f := by
              rw [sum_comm]
              refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
        _ = ∑ T ∈ (univ : Finset (Fin n)).powersetCard k,
              ∑ f : T → α, (∑ x ∈ C, krawtchoukVec x T f) ^ 2 := by
              refine sum_congr rfl fun T _ => ?_
              rw [sum_comm]
              refine sum_congr rfl fun f _ => ?_
              rw [sq, sum_mul]
              refine sum_congr rfl fun x _ => ?_
              rw [mul_sum]
    have hsq :
        0 ≤ ∑ T ∈ (univ : Finset (Fin n)).powersetCard k,
          ∑ f : T → α, (∑ x ∈ C, krawtchoukVec x T f) ^ 2 :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
    rw [← hmul] at hsq
    exact nonneg_of_mul_nonneg_right hsq hqpow
  · have hq0 : Fintype.card α = 0 := by omega
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine sum_nonneg fun x _ => sum_nonneg fun y _ => ?_
      have hd0 : vecHammingDist x y = 0 := by
        unfold vecHammingDist
        simp
      rw [hq0, hd0]
      rcases k with _ | k
      · simp [krawtchoukInt]
      · unfold krawtchoukInt
        refine le_of_eq (sum_eq_zero fun j _ => ?_).symm
        rcases j with _ | j
        · simp
        · simp
    · have hC : C = ∅ := by
        refine eq_empty_of_forall_notMem fun x _ => ?_
        have hpos : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨x ⟨0, hn⟩⟩
        omega
      rw [hC]
      simp

private theorem krawtchoukInt_zero_right (q n k : ℕ) :
    krawtchoukInt q n k 0 = ((q : ℤ) - 1) ^ k * (n.choose k : ℤ) := by
  unfold krawtchoukInt
  rw [sum_range_succ']
  have htail :
      ∑ j ∈ range k,
        (-1 : ℤ) ^ (j + 1) * ((q : ℤ) - 1) ^ (k - (j + 1)) *
          ((0 : ℕ).choose (j + 1) : ℤ) * ((n - 0).choose (k - (j + 1)) : ℤ) = 0 := by
    refine sum_eq_zero fun j _ => ?_
    simp
  rw [htail, zero_add]
  simp

private theorem krawtchoukInt_zero_left (q n w : ℕ) : krawtchoukInt q n 0 w = 1 := by
  simp [krawtchoukInt]

/-- Rational `q`-ary Delsarte linear-programming bound [Delsarte1973] for unrestricted codes `C`
over any nonempty finite alphabet `α` (`1 ≤ Fintype.card α`). -/
theorem card_code_le_delsarte_rat {α : Type u} [Fintype α] [DecidableEq α] {n d : ℕ}
    (hq : 1 ≤ Fintype.card α) (C : Finset (Fin n → α))
    (hd : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ vecHammingDist x y)
    (c : ℕ → ℚ) (hc0 : 0 < c 0) (hck : ∀ k ∈ Icc 1 n, 0 ≤ c k)
    (hfw : ∀ w ∈ Icc d n,
      ∑ k ∈ range (n + 1), c k * (krawtchoukInt (Fintype.card α) n k w : ℚ) ≤ 0) :
    (C.card : ℚ) ≤
      (∑ k ∈ range (n + 1), c k * (krawtchoukInt (Fintype.card α) n k 0 : ℚ)) / c 0 := by
  set q := Fintype.card α
  let f : ℕ → ℚ := fun w => ∑ k ∈ range (n + 1), c k * (krawtchoukInt q n k w : ℚ)
  rw [le_div_iff₀ hc0]
  rcases C.eq_empty_or_nonempty with rfl | hC
  · simp only [card_empty, Nat.cast_zero, zero_mul]
    refine sum_nonneg fun k hk => ?_
    have hck_nonneg : 0 ≤ c k := by
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · exact le_of_lt hc0
      · exact hck k (mem_Icc.mpr ⟨hkpos, Nat.lt_succ_iff.mp (mem_range.mp hk)⟩)
    have hk0_nonneg : (0 : ℚ) ≤ (krawtchoukInt q n k 0 : ℚ) := by
      exact_mod_cast (by
        rw [krawtchoukInt_zero_right]
        exact mul_nonneg (pow_nonneg (by omega) k) (Nat.cast_nonneg _))
    exact mul_nonneg hck_nonneg hk0_nonneg
  · have hcard_pos : (0 : ℚ) < (C.card : ℚ) := Nat.cast_pos.mpr hC.card_pos
    have hupper : ∑ x ∈ C, ∑ y ∈ C, f (vecHammingDist x y) ≤ (C.card : ℚ) * f 0 := by
      calc
        ∑ x ∈ C, ∑ y ∈ C, f (vecHammingDist x y)
          ≤ ∑ _x ∈ C, f 0 := by
            refine sum_le_sum fun x hx => ?_
            rw [← add_sum_erase C _ hx]
            have hself : vecHammingDist x x = 0 := by
              unfold vecHammingDist
              simp
            rw [hself]
            have hrest : ∑ y ∈ C.erase x, f (vecHammingDist x y) ≤ 0 := by
              refine sum_nonpos fun y hy => ?_
              have hyC : y ∈ C := mem_of_mem_erase hy
              have hxy : x ≠ y := (ne_of_mem_erase hy).symm
              have hdn : vecHammingDist x y ≤ n := by
                unfold vecHammingDist
                exact le_trans (card_filter_le _ _) (by simp)
              exact hfw (vecHammingDist x y) (mem_Icc.mpr ⟨hd x hx y hyC hxy, hdn⟩)
            linarith
        _ = (C.card : ℚ) * f 0 := by simp [f]
    have hlower :
        (C.card : ℚ) * ((C.card : ℚ) * c 0) ≤ ∑ x ∈ C, ∑ y ∈ C, f (vecHammingDist x y) := by
      have hswap :
          ∑ x ∈ C, ∑ y ∈ C, f (vecHammingDist x y) =
            ∑ k ∈ range (n + 1),
              c k * ((∑ x ∈ C, ∑ y ∈ C, krawtchoukInt q n k (vecHammingDist x y) : ℤ) : ℚ) := by
        simp only [f, Int.cast_sum]
        calc
          ∑ x ∈ C, ∑ y ∈ C,
              ∑ k ∈ range (n + 1), c k * (krawtchoukInt q n k (vecHammingDist x y) : ℚ)
            = ∑ x ∈ C, ∑ k ∈ range (n + 1),
                ∑ y ∈ C, c k * (krawtchoukInt q n k (vecHammingDist x y) : ℚ) := by
                refine sum_congr rfl fun _ _ => sum_comm
          _ = ∑ k ∈ range (n + 1), ∑ x ∈ C,
                ∑ y ∈ C, c k * (krawtchoukInt q n k (vecHammingDist x y) : ℚ) := sum_comm
          _ = ∑ k ∈ range (n + 1),
                c k * ∑ x ∈ C, ∑ y ∈ C, (krawtchoukInt q n k (vecHammingDist x y) : ℚ) := by
                refine sum_congr rfl fun k _ => ?_
                simp_rw [mul_sum]
      rw [hswap, sum_range_succ']
      have hk0 :
          c 0 * ((∑ x ∈ C, ∑ y ∈ C, krawtchoukInt q n 0 (vecHammingDist x y) : ℤ) : ℚ) =
            (C.card : ℚ) * ((C.card : ℚ) * c 0) := by
        simp only [krawtchoukInt_zero_left, sum_const, Int.nsmul_eq_mul, mul_one, Int.cast_mul,
          Int.cast_natCast]
        ring
      have htail :
          0 ≤ ∑ k ∈ range n,
            c (k + 1) *
              ((∑ x ∈ C, ∑ y ∈ C, krawtchoukInt q n (k + 1) (vecHammingDist x y) : ℤ) : ℚ) := by
        refine sum_nonneg fun k hk => ?_
        have hk_lt := mem_range.mp hk
        have hck1 : 0 ≤ c (k + 1) :=
          hck (k + 1) (mem_Icc.mpr ⟨by omega, by omega⟩)
        have hsum1 :
            (0 : ℚ) ≤
              ((∑ x ∈ C, ∑ y ∈ C, krawtchoukInt q n (k + 1) (vecHammingDist x y) : ℤ) : ℚ) := by
          exact_mod_cast sum_krawtchoukInt_vecHammingDist_nonneg C (k + 1)
        exact mul_nonneg hck1 hsum1
      linarith
    exact le_of_mul_le_mul_left (le_trans hlower hupper) hcard_pos

/-! ### Singleton / MDS duality, closed-form MDS weight distribution, and Reed–Solomon -/

private theorem isMDSCode_orthoDualCode_of_isMDSCode {F : Type u} [Field F] [DecidableEq F] {n : ℕ}
    {C : Submodule F (Fin n → F)}
    (hdim : Module.finrank F C + Module.finrank F (orthoDualCode C) = n)
    (hmds : IsMDSCode C) : IsMDSCode (orthoDualCode C) := by
  classical
  intro y hy hy0
  by_contra hcontra
  set k := Module.finrank F C
  have hwt_le : vecHammingWeight y ≤ k := by omega
  obtain ⟨i₀, hyi₀⟩ : ∃ i₀ : Fin n, y i₀ ≠ 0 := Function.ne_iff.mp hy0
  have hi₀_mem : i₀ ∈ univ.filter (fun i : Fin n => y i ≠ 0) :=
    mem_filter.mpr ⟨mem_univ i₀, hyi₀⟩
  have hwt_pos : 1 ≤ vecHammingWeight y := card_pos.mpr ⟨i₀, hi₀_mem⟩
  have hk_pos : 1 ≤ k := le_trans hwt_pos hwt_le
  have hkn : k ≤ n := by omega
  set supp0 := (univ.filter fun i : Fin n => y i ≠ 0).erase i₀
  have hsupp0_card : supp0.card = vecHammingWeight y - 1 := card_erase_of_mem hi₀_mem
  have hsupp0_sub : supp0 ⊆ univ.erase i₀ := by
    intro i hi
    exact mem_erase.mpr ⟨ne_of_mem_erase hi, mem_univ i⟩
  have hsdiff_card : ((univ.erase i₀) \ supp0).card = (n - 1) - supp0.card := by
    rw [card_sdiff_of_subset hsupp0_sub, card_erase_of_mem (mem_univ i₀), card_univ,
      Fintype.card_fin]
  have hextra_le : (k - 1) - supp0.card ≤ ((univ.erase i₀) \ supp0).card := by omega
  obtain ⟨extra, hextra_sub, hextra_card⟩ :=
    exists_subset_card_eq hextra_le
  set S : Finset (Fin n) := supp0 ∪ extra
  have hdisj_Se : Disjoint supp0 extra :=
    disjoint_sdiff_self_right.mono_right hextra_sub
  have hS_card : S.card = k - 1 := by
    rw [card_union_of_disjoint hdisj_Se, hextra_card]
    omega
  have hi₀_notMem_S : i₀ ∉ S := by
    intro hiS
    rcases mem_union.mp hiS with hi1 | hi2
    · exact (mem_erase.mp hi1).left rfl
    · exact (mem_erase.mp (sdiff_subset (hextra_sub hi2))).left rfl
  let res : C →ₗ[F] (S → F) :=
    (LinearMap.pi fun j : S => LinearMap.proj j.val).comp C.subtype
  have hnot_inj : ¬ Function.Injective res := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hS_card] at hle
    omega
  rw [injective_iff_map_eq_zero] at hnot_inj
  push Not at hnot_inj
  obtain ⟨⟨c, hcC⟩, hres0, hc_sub_ne⟩ := hnot_inj
  have hc0 : c ≠ 0 := fun h => hc_sub_ne (Subtype.ext h)
  have hcS : ∀ j ∈ S, c j = 0 := fun j hj => congrFun hres0 ⟨j, hj⟩
  have hc_wt : n + 1 ≤ k + vecHammingWeight c := hmds c hcC hc0
  have hci₀ : c i₀ ≠ 0 := by
    intro hci₀0
    set W := univ.filter fun i : Fin n => c i ≠ 0
    have hdisjW : Disjoint W (insert i₀ S) := by
      rw [disjoint_left]
      intro i hiW hiS
      have hci : c i ≠ 0 := (mem_filter.mp hiW).right
      rcases mem_insert.mp hiS with rfl | hiS'
      · exact hci hci₀0
      · exact hci (hcS i hiS')
    have hle_n : W.card + (insert i₀ S).card ≤ n := by
      calc
        W.card + (insert i₀ S).card = (W ∪ insert i₀ S).card :=
          (card_union_of_disjoint hdisjW).symm
        _ ≤ (univ : Finset (Fin n)).card := card_le_card (subset_univ _)
        _ = n := by simp
    rw [card_insert_of_notMem hi₀_notMem_S, hS_card] at hle_n
    have hW_eq : W.card = vecHammingWeight c := rfl
    omega
  have hdot : dotProduct c y = 0 := hy c hcC
  have hdot_eq : dotProduct c y = c i₀ * y i₀ := by
    unfold dotProduct
    refine sum_eq_single i₀ ?_ ?_
    · intro i _ hii₀
      by_cases hyi : y i = 0
      · rw [hyi, mul_zero]
      · have hi_supp0 : i ∈ supp0 := mem_erase.mpr ⟨hii₀, mem_filter.mpr ⟨mem_univ i, hyi⟩⟩
        have hiS : i ∈ S := subset_union_left hi_supp0
        rw [hcS i hiS, zero_mul]
    · intro hi₀
      exact absurd (mem_univ i₀) hi₀
  rw [hdot_eq] at hdot
  exact mul_ne_zero hci₀ hyi₀ hdot

/-- The orthogonal dual of a linear code is MDS if and only if the code is MDS. -/
theorem isMDSCode_orthoDualCode_iff {F : Type u} [Field F] [DecidableEq F] {n : ℕ}
    (C : Submodule F (Fin n → F)) :
    IsMDSCode (orthoDualCode C) ↔ IsMDSCode C := by
  obtain ⟨hdim, hbidual_eq⟩ := finrank_add_finrank_orthoDualCode_and_bidual C
  constructor
  · intro hdual
    have hdim' :
        Module.finrank F (orthoDualCode C) +
          Module.finrank F (orthoDualCode (orthoDualCode C)) = n := by
      rw [hbidual_eq, add_comm]
      exact hdim
    have h := isMDSCode_orthoDualCode_of_isMDSCode hdim' hdual
    rwa [hbidual_eq] at h
  · exact isMDSCode_orthoDualCode_of_isMDSCode hdim

private theorem weightCount_eq_zero_of_isMDSCode {F : Type u} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (D : Submodule F (Fin n → F)) [DecidablePred (· ∈ D)] (hmds : IsMDSCode D) {w : ℕ}
    (hw0 : w ≠ 0) (hw_out : w ≤ n - Module.finrank F D ∨ n < w) :
    weightCount D w = 0 := by
  unfold weightCount
  rw [card_eq_zero, filter_eq_empty_iff]
  intro c _
  rintro ⟨hcD, hwt⟩
  have hwt_le_n : vecHammingWeight c ≤ n := by
    unfold vecHammingWeight
    exact le_trans (card_filter_le _ _) (by simp)
  rcases hw_out with hw_le | hw_gt
  · have hc0 : c ≠ 0 := by
      rintro rfl
      have h0 : vecHammingWeight (0 : Fin n → F) = 0 := by
        unfold vecHammingWeight
        simp
      omega
    have hsingleton := hmds c hcD hc0
    have hfin_le : Module.finrank F D ≤ n := by
      have h := Submodule.finrank_le D
      rwa [Module.finrank_fin_fun] at h
    omega
  · omega

private theorem choose_mul_choose_eq {s r t : ℕ} (hrs : r ≤ s) (htr : t ≤ r) :
    s.choose r * r.choose t = s.choose t * (s - t).choose (r - t) := by
  have hts : t ≤ s := le_trans htr hrs
  have hsub : r - t ≤ s - t := Nat.sub_le_sub_right hrs t
  have hpos : 0 < t.factorial * (r - t).factorial * (s - r).factorial :=
    Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) (Nat.factorial_pos _)
  have h1 := Nat.choose_mul_factorial_mul_factorial hrs
  have h2 := Nat.choose_mul_factorial_mul_factorial htr
  have h3 := Nat.choose_mul_factorial_mul_factorial hts
  have h4 := Nat.choose_mul_factorial_mul_factorial hsub
  have hst_sub : s - t - (r - t) = s - r := by omega
  rw [hst_sub] at h4
  refine Nat.mul_right_cancel hpos ?_
  calc
    s.choose r * r.choose t * (t.factorial * (r - t).factorial * (s - r).factorial)
      = s.choose r * (r.choose t * t.factorial * (r - t).factorial) * (s - r).factorial := by ring
    _ = s.choose r * r.factorial * (s - r).factorial := by rw [h2]
    _ = s.factorial := h1
    _ = s.choose t * t.factorial * (s - t).factorial := h3.symm
    _ = s.choose t * t.factorial *
          ((s - t).choose (r - t) * (r - t).factorial * (s - r).factorial) := by rw [← h4]
    _ = s.choose t * (s - t).choose (r - t) *
          (t.factorial * (r - t).factorial * (s - r).factorial) := by ring

private theorem sum_alternating_choose_mul_choose {s t : ℕ} (hts : t ≤ s) :
    ∑ r ∈ Icc t s, (-1 : ℤ) ^ (r - t) * (s.choose r : ℤ) * (r.choose t : ℤ) =
      if s = t then 1 else 0 := by
  have hbij :
      ∑ j ∈ range (s - t + 1),
          (-1 : ℤ) ^ j * ((s.choose t : ℤ) * ((s - t).choose j : ℤ)) =
        ∑ r ∈ Icc t s, (-1 : ℤ) ^ (r - t) * (s.choose r : ℤ) * (r.choose t : ℤ) := by
    refine sum_bij (fun j _ => t + j) ?_ ?_ ?_ ?_
    · intro j hj
      have hj' := mem_range.mp hj
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    · intro j₁ _ j₂ _ heq
      omega
    · intro r hr
      obtain ⟨hrt, hrs⟩ := mem_Icc.mp hr
      exact ⟨r - t, mem_range.mpr (by omega), by omega⟩
    · intro j hj
      have hj' := mem_range.mp hj
      have hrt : t ≤ t + j := by omega
      have hrs : t + j ≤ s := by omega
      have hsub : t + j - t = j := by omega
      have hcm := choose_mul_choose_eq hrs hrt
      rw [hsub] at hcm ⊢
      have hcm_int :
          ((s.choose (t + j) : ℤ) * ((t + j).choose t : ℤ)) =
            (s.choose t : ℤ) * ((s - t).choose j : ℤ) := by exact_mod_cast hcm
      rw [mul_assoc, hcm_int]
  rw [← hbij]
  have hpull :
      ∑ j ∈ range (s - t + 1),
          (-1 : ℤ) ^ j * ((s.choose t : ℤ) * ((s - t).choose j : ℤ)) =
        (s.choose t : ℤ) *
          ∑ j ∈ range (s - t + 1), (-1 : ℤ) ^ j * (1 : ℤ) ^ (s - t - j) *
            ((s - t).choose j : ℤ) := by
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [one_pow, mul_one]
    ring
  rw [hpull, ← add_pow]
  norm_num
  rcases eq_or_ne s t with rfl | hne
  · simp
  · have hpos : s - t ≠ 0 := by omega
    rw [zero_pow hpos, mul_zero, ite_eq_right hne]

private theorem mds_pascal_telescope (q : ℤ) (w' : ℕ) :
    ∀ d : ℕ,
      ∑ j ∈ range (d + 1), (-1 : ℤ) ^ j * ((w' + 1).choose j : ℤ) * (q ^ (d + 1 - j) - 1) =
        (q - 1) * ∑ j ∈ range (d + 1), (-1 : ℤ) ^ j * (w'.choose j : ℤ) * q ^ (d - j)
  | 0 => by simp
  | d + 1 => by
    have ih := mds_pascal_telescope q w' d
    have hlhs_rec :
        ∑ j ∈ range (d + 2), (-1 : ℤ) ^ j * ((w' + 1).choose j : ℤ) * (q ^ (d + 2 - j) - 1) =
          q * (∑ j ∈ range (d + 1),
              (-1 : ℤ) ^ j * ((w' + 1).choose j : ℤ) * (q ^ (d + 1 - j) - 1)) +
            (q - 1) * ∑ j ∈ range (d + 2), (-1 : ℤ) ^ j * ((w' + 1).choose j : ℤ) := by
      rw [sum_range_succ (fun j =>
        (-1 : ℤ) ^ j * ((w' + 1).choose j : ℤ) * (q ^ (d + 2 - j) - 1)) (d + 1)]
      rw [sum_range_succ (fun j => (-1 : ℤ) ^ j * ((w' + 1).choose j : ℤ)) (d + 1)]
      have hsub1 : d + 2 - (d + 1) = 1 := by omega
      rw [hsub1, pow_one]
      simp only [mul_add, mul_sum]
      have hhead :
          ∑ x ∈ range (d + 1),
              (-1 : ℤ) ^ x * ((w' + 1).choose x : ℤ) * (q ^ (d + 2 - x) - 1) =
            ∑ x ∈ range (d + 1),
              (q * ((-1 : ℤ) ^ x * ((w' + 1).choose x : ℤ) * (q ^ (d + 1 - x) - 1)) +
                (q - 1) * ((-1 : ℤ) ^ x * ((w' + 1).choose x : ℤ))) := by
        refine sum_congr rfl fun x hx => ?_
        have hxd : x ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hx)
        have hexp : d + 2 - x = (d + 1 - x) + 1 := by omega
        rw [hexp, pow_succ]
        ring
      rw [hhead, sum_add_distrib]
      ring
    rw [hlhs_rec, ih, Int.alternating_sum_range_choose_eq_choose]
    rw [sum_range_succ (fun j => (-1 : ℤ) ^ j * (w'.choose j : ℤ) * q ^ (d + 1 - j)) (d + 1)]
    simp only [tsub_self, pow_zero, mul_one, mul_add]
    have hrhs_scale :
        ∑ x ∈ range (d + 1), (-1 : ℤ) ^ x * (w'.choose x : ℤ) * q ^ (d + 1 - x) =
          q * ∑ x ∈ range (d + 1), (-1 : ℤ) ^ x * (w'.choose x : ℤ) * q ^ (d - x) := by
      rw [mul_sum]
      refine sum_congr rfl fun x hx => ?_
      have hxd : x ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hx)
      have hexp : d + 1 - x = (d - x) + 1 := by omega
      rw [hexp, pow_succ]
      ring
    rw [hrhs_scale]
    ring

/-- Pless binomial moments specialized to an `[n, k]` MDS code. -/
private theorem mds_binomial_moment {F : Type u} [Field F] [Fintype F] [DecidableEq F] {n r : ℕ}
    (C : Submodule F (Fin n → F)) [DecidablePred (· ∈ C)] (hmds : IsMDSCode C)
    (hrk : r < Module.finrank F C) :
    ∑ s ∈ range (Module.finrank F C), (weightCount C (n - s) : ℤ) * (s.choose r : ℤ) =
      ((Fintype.card F : ℤ) ^ (Module.finrank F C - r) - 1) * (n.choose r : ℤ) := by
  classical
  set k := Module.finrank F C
  set q := Fintype.card F
  have hdim := (finrank_add_finrank_orthoDualCode_and_bidual C).left
  have hmds_dual : IsMDSCode (orthoDualCode C) := (isMDSCode_orthoDualCode_iff C).mpr hmds
  have hpless := pless_binomial_moment (r := r) C
  have hrhs_dual :
      ∑ j ∈ range (r + 1), weightCount (orthoDualCode C) j * (n - j).choose (r - j) =
        n.choose r := by
    rw [sum_range_succ']
    have htail :
        ∑ j ∈ range r,
            weightCount (orthoDualCode C) (j + 1) * (n - (j + 1)).choose (r - (j + 1)) = 0 :=
      sum_eq_zero fun j hj => by
        have := mem_range.mp hj
        rw [weightCount_eq_zero_of_isMDSCode (orthoDualCode C) hmds_dual (by omega)
          (Or.inl (by omega)), zero_mul]
    rw [htail, zero_add, weightCount_zero]
    simp
  have hlhs_split :
      ∑ u ∈ range (n + 1), weightCount C u * (n - u).choose r =
        n.choose r + ∑ s ∈ range k, weightCount C (n - s) * s.choose r := by
    rw [sum_range_succ']
    simp only [Nat.sub_zero, weightCount_zero, one_mul]
    rw [add_comm]
    congr 1
    have hsplit : range n = range (n - k) ∪ Ico (n - k) n := by
      ext u
      simp only [mem_range, mem_union, mem_Ico]
      omega
    have hdisj : Disjoint (range (n - k)) (Ico (n - k) n) := disjoint_left.mpr fun u h1 h2 => by
      have h1' := mem_range.mp h1
      have h2' := (mem_Ico.mp h2).1
      omega
    rw [hsplit, sum_union hdisj,
      sum_eq_zero fun u hu => by
        have := mem_range.mp hu
        rw [weightCount_eq_zero_of_isMDSCode C hmds (by omega) (Or.inl (by omega)), zero_mul],
      zero_add]
    refine sum_bij (fun u _ => n - (u + 1))
      (fun u hu => mem_range.mpr (by
        have := mem_Ico.mp hu
        omega))
      (fun u₁ hu₁ u₂ hu₂ heq => by
        have := mem_Ico.mp hu₁
        have := mem_Ico.mp hu₂
        omega)
      (fun s hs => ⟨n - 1 - s, mem_Ico.mpr ⟨by
          have := mem_range.mp hs
          omega,
        by
          have := mem_range.mp hs
          omega⟩, by
        have := mem_range.mp hs
        omega⟩)
      fun u hu => by
        have := mem_Ico.mp hu
        rw [show n - (n - (u + 1)) = u + 1 by omega]
  rw [hrhs_dual, hlhs_split, show q ^ k = q ^ r * q ^ (k - r) by
    rw [← pow_add, Nat.add_sub_of_le (by omega)], mul_assoc] at hpless
  have hint :
      ((n.choose r + ∑ s ∈ range k, weightCount C (n - s) * s.choose r : ℕ) : ℤ) =
        ((q ^ (k - r) * n.choose r : ℕ) : ℤ) :=
    congrArg Nat.cast (Nat.mul_left_cancel (pow_pos Fintype.card_pos r) hpless)
  simp only [Nat.cast_add, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow] at hint
  linarith

/-- Finite binomial inversion over `range k`: recovers `B t` from its binomial moments
`∑ s < k, B s * s.choose r` for `t ≤ r < k`. -/
private theorem binomial_inversion_range {k t : ℕ} (htk : t < k) (B M : ℕ → ℤ)
    (hmoment : ∀ r ∈ range k, ∑ s ∈ range k, B s * (s.choose r : ℤ) = M r) :
    B t = ∑ r ∈ Icc t (k - 1), (-1 : ℤ) ^ (r - t) * (r.choose t : ℤ) * M r := by
  have h1 :
      ∑ r ∈ Icc t (k - 1),
          (-1 : ℤ) ^ (r - t) * (r.choose t : ℤ) * (∑ s ∈ range k, B s * (s.choose r : ℤ)) =
        ∑ r ∈ Icc t (k - 1), (-1 : ℤ) ^ (r - t) * (r.choose t : ℤ) * M r :=
    sum_congr rfl fun r hr => by
      have hr' := (mem_Icc.mp hr).2
      rw [hmoment r (mem_range.mpr (by omega))]
  rw [← h1]
  simp_rw [mul_sum]
  rw [sum_comm]
  have hs_eval :
      ∑ s ∈ range k,
          ∑ r ∈ Icc t (k - 1), (-1 : ℤ) ^ (r - t) * (r.choose t : ℤ) * (B s * (s.choose r : ℤ)) =
        ∑ s ∈ range k, if s = t then B s else 0 := by
    refine sum_congr rfl fun s hs => ?_
    have hsk : s ≤ k - 1 := by
      have := mem_range.mp hs
      omega
    by_cases hts : t ≤ s
    · rw [← sum_subset (Icc_subset_Icc_right hsk) fun r hr hnot => by
          have := mem_Icc.mp hr
          have hrs : s < r := by
            by_contra hle
            exact hnot (mem_Icc.mpr ⟨this.1, Nat.not_lt.mp hle⟩)
          rw [Nat.choose_eq_zero_of_lt hrs, Nat.cast_zero, mul_zero, mul_zero]]
      have hpull :
          ∑ r ∈ Icc t s, (-1 : ℤ) ^ (r - t) * (r.choose t : ℤ) * (B s * (s.choose r : ℤ)) =
            B s * ∑ r ∈ Icc t s, (-1 : ℤ) ^ (r - t) * (s.choose r : ℤ) * (r.choose t : ℤ) := by
        rw [mul_sum]
        exact sum_congr rfl fun _ _ => by ring
      rw [hpull, sum_alternating_choose_mul_choose hts]
      rcases eq_or_ne s t with rfl | hne
      · simp
      · simp [hne]
    · have hlt : s < t := Nat.lt_of_not_ge hts
      rw [ite_eq_right (ne_of_lt hlt)]
      exact sum_eq_zero fun r hr => by
        rw [Nat.choose_eq_zero_of_lt (lt_of_lt_of_le hlt (mem_Icc.mp hr).1),
          Nat.cast_zero, mul_zero, mul_zero]
  rw [hs_eval]
  simp [htk]

/-- Exact closed-form weight distribution of every `[n, k, n - k + 1]_q` MDS code
[MacWilliamsSloane1977]. -/
theorem weightCount_of_isMDSCode {F : Type u} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (C : Submodule F (Fin n → F)) [DecidablePred (· ∈ C)] (hmds : IsMDSCode C) (w : ℕ) :
    (weightCount C w : ℤ) =
      if w = 0 then 1
      else if w ≤ n - Module.finrank F C ∨ n < w then 0
      else (n.choose w : ℤ) * ((Fintype.card F : ℤ) - 1) *
        ∑ j ∈ range (w - (n - Module.finrank F C)),
          (-1 : ℤ) ^ j * ((w - 1).choose j : ℤ) *
            (Fintype.card F : ℤ) ^ (w - (n - Module.finrank F C) - 1 - j) := by
  classical
  by_cases hw0 : w = 0
  · subst hw0
    simp [weightCount_zero]
  · rw [ite_eq_right hw0]
    by_cases hw_out : w ≤ n - Module.finrank F C ∨ n < w
    · rw [ite_eq_left hw_out, weightCount_eq_zero_of_isMDSCode C hmds hw0 hw_out, Nat.cast_zero]
    · rw [ite_eq_right hw_out]
      push Not at hw_out
      rcases hw_out with ⟨hw_gt, hw_le_n⟩
      set k := Module.finrank F C
      set q := Fintype.card F
      have hdim := (finrank_add_finrank_orthoDualCode_and_bidual C).left
      set t := n - w
      have htk : t < k := by omega
      have hBt : (weightCount C (n - t) : ℤ) = (weightCount C w : ℤ) := by
        rw [show n - t = w by omega]
      rw [← hBt, binomial_inversion_range htk (fun s => (weightCount C (n - s) : ℤ))
        (fun r => ((q : ℤ) ^ (k - r) - 1) * (n.choose r : ℤ))
        (fun r hr => mds_binomial_moment C hmds (mem_range.mp hr))]
      set m := w - (n - k)
      have hreindex :
          ∑ r ∈ Icc t (k - 1),
              (-1 : ℤ) ^ (r - t) * (r.choose t : ℤ) *
                (((q : ℤ) ^ (k - r) - 1) * (n.choose r : ℤ)) =
            (n.choose w : ℤ) *
              ∑ j ∈ range m, (-1 : ℤ) ^ j * (w.choose j : ℤ) * ((q : ℤ) ^ (m - j) - 1) := by
        rw [mul_sum]
        symm
        refine sum_bij (fun j _ => t + j)
          (fun j hj => mem_Icc.mpr ⟨by omega, by have := mem_range.mp hj; omega⟩)
          (fun _ _ _ _ heq => by omega)
          (fun r hr => ⟨r - t, mem_range.mpr (by have := mem_Icc.mp hr; omega),
            by have := mem_Icc.mp hr; omega⟩)
          fun j hj => ?_
        have hjm := mem_range.mp hj
        have hcm := choose_mul_choose_eq (by omega : t + j ≤ n) (by omega : t ≤ t + j)
        rw [show t + j - t = j by omega, show n - t = w by omega, Nat.choose_symm hw_le_n] at hcm
        have hcm_int : ((n.choose (t + j) : ℤ) * ((t + j).choose t : ℤ)) =
            (n.choose w : ℤ) * (w.choose j : ℤ) := by exact_mod_cast hcm
        rw [show t + j - t = j by omega, show k - (t + j) = m - j by omega]
        calc (n.choose w : ℤ) * ((-1 : ℤ) ^ j * (w.choose j : ℤ) * ((q : ℤ) ^ (m - j) - 1))
            = (-1 : ℤ) ^ j * ((n.choose w : ℤ) * (w.choose j : ℤ)) * ((q : ℤ) ^ (m - j) - 1) := by
              ring
          _ = (-1 : ℤ) ^ j * ((n.choose (t + j) : ℤ) * ((t + j).choose t : ℤ)) *
                ((q : ℤ) ^ (m - j) - 1) := by rw [← hcm_int]
          _ = (-1 : ℤ) ^ j * ((t + j).choose t : ℤ) *
                (((q : ℤ) ^ (m - j) - 1) * (n.choose (t + j) : ℤ)) := by ring
      rw [hreindex]
      set d := m - 1
      set w' := w - 1
      have hd_succ : d + 1 = m := by omega
      have hw'_succ : w' + 1 = w := by omega
      rw [← hd_succ, ← hw'_succ, mds_pascal_telescope (q : ℤ) w' d]
      simp only [d, w', m, q, mul_assoc]

private noncomputable def rsPoly {F : Type u} [Field F] {k : ℕ} (c : Fin k → F) : Polynomial F :=
  ∑ j : Fin k, Polynomial.C (c j) * Polynomial.X ^ j.val

private theorem rsPoly_eval {F : Type u} [Field F] {k : ℕ} (c : Fin k → F) (x : F) :
    (rsPoly c).eval x = ∑ j : Fin k, c j * x ^ j.val := by
  unfold rsPoly
  rw [poly_eval_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]

private theorem rsPoly_coeff {F : Type u} [Field F] {k : ℕ} (c : Fin k → F) (m : ℕ) :
    (rsPoly c).coeff m = ∑ j : Fin k, if m = j.val then c j else 0 := by
  unfold rsPoly
  rw [Polynomial.finsetSum_coeff]
  refine sum_congr rfl fun j _ => ?_
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  split_ifs <;> ring

private theorem rsPoly_ne_zero {F : Type u} [Field F] {k : ℕ} {c : Fin k → F} (hc : c ≠ 0) :
    rsPoly c ≠ 0 := by
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hc
  intro hp0
  have hcoeff := congrArg (fun p => p.coeff j₀.val) hp0
  rw [Polynomial.coeff_zero, rsPoly_coeff] at hcoeff
  have hsingle : (∑ j : Fin k, if j₀.val = j.val then c j else 0) = c j₀ := by
    rw [sum_eq_single j₀]
    · simp
    · intro j _ hjj₀
      exact ite_eq_right fun hv => hjj₀ (Fin.ext hv.symm)
    · intro hj₀'
      exact absurd (mem_univ j₀) hj₀'
  rw [hsingle] at hcoeff
  exact hj₀ hcoeff

private theorem rsPoly_natDegree_le {F : Type u} [Field F] {k : ℕ} (c : Fin k → F) :
    (rsPoly c).natDegree ≤ k - 1 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro m hm
  rw [rsPoly_coeff]
  refine sum_eq_zero fun j _ => ?_
  have hmj : m ≠ j.val := by
    have hj_lt := j.isLt
    omega
  exact ite_eq_right hmj

private theorem card_roots_rsPoly_le {F : Type u} [Field F] [DecidableEq F] {n k : ℕ}
    (pts : Fin n ↪ F) {c : Fin k → F} (hc : c ≠ 0) :
    (univ.filter fun i : Fin n => (rsPoly c).eval (pts i) = 0).card ≤ k - 1 := by
  have hp0 : rsPoly c ≠ 0 := rsPoly_ne_zero hc
  rw [← card_image_of_injective _ pts.injective]
  refine le_trans (Polynomial.card_le_degree_of_subset_roots fun a ha => ?_)
    (rsPoly_natDegree_le c)
  obtain ⟨i, hi, rfl⟩ := mem_image.mp (Finset.mem_def.mpr ha)
  exact (Polynomial.mem_roots hp0).mpr (mem_filter.mp hi).right

/-- For `k ≤ n`, `reedSolomonSubmodule pts k` has dimension `k` and is MDS. -/
theorem finrank_and_isMDSCode_reedSolomonSubmodule {F : Type u} [Field F] [DecidableEq F]
    {n k : ℕ} (pts : Fin n ↪ F) (hk : k ≤ n) :
    Module.finrank F (reedSolomonSubmodule pts k) = k ∧
    IsMDSCode (reedSolomonSubmodule pts k) := by
  let v : Fin k → Fin n → F := fun j i => pts i ^ j.val
  have hli : LinearIndependent F v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc0
    by_contra hc_all
    push Not at hc_all
    obtain ⟨j₀, hj₀⟩ := hc_all
    have hc_ne : c ≠ 0 := fun h => hj₀ (congrFun h j₀)
    have hk_pos : 1 ≤ k := by
      have hj₀_lt := j₀.isLt
      omega
    have hall_zero : (univ.filter fun i : Fin n => (rsPoly c).eval (pts i) = 0) = univ := by
      ext i
      simp only [mem_filter, mem_univ, true_and, iff_true, rsPoly_eval]
      have hi := congrFun hc0 i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v] at hi
      exact hi
    have hle := card_roots_rsPoly_le pts hc_ne
    rw [hall_zero, card_univ, Fintype.card_fin] at hle
    omega
  have hfinrank : Module.finrank F (reedSolomonSubmodule pts k) = k := by
    unfold reedSolomonSubmodule
    change Module.finrank F (Submodule.span F (Set.range v)) = k
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  refine ⟨hfinrank, ?_⟩
  intro w hw hw0
  rw [hfinrank]
  change w ∈ Submodule.span F (Set.range v) at hw
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hw
  have hc_ne : c ≠ 0 := by
    rintro rfl
    exact hw0 (by simp)
  obtain ⟨j₀, _⟩ := Function.ne_iff.mp hc_ne
  have hk_pos : 1 ≤ k := by
    have hj₀_lt := j₀.isLt
    omega
  have hfilter_eq :
      (univ.filter fun i : Fin n => (∑ j : Fin k, c j • v j) i = 0) =
        univ.filter fun i : Fin n => (rsPoly c).eval (pts i) = 0 := by
    ext i
    simp [rsPoly_eval, v]
  have hzero_le :
      (univ.filter fun i : Fin n => (∑ j : Fin k, c j • v j) i = 0).card ≤ k - 1 := by
    rw [hfilter_eq]
    exact card_roots_rsPoly_le pts hc_ne
  have hpart :
      (univ.filter fun i : Fin n => (∑ j : Fin k, c j • v j) i = 0).card +
        vecHammingWeight (∑ j : Fin k, c j • v j) = n := by
    unfold vecHammingWeight
    have h := card_filter_add_card_filter_not
      (s := (univ : Finset (Fin n))) (fun i : Fin n => (∑ j : Fin k, c j • v j) i = 0)
    rw [card_univ, Fintype.card_fin] at h
    exact h
  omega

/-! ### Gleason's theorem (1970) for Type I, II, & III self-dual codes + Mallows–Sloane (1973) -/

/-- A linear code `C` is self-dual if `orthoDualCode C = C`. -/
@[expose] def IsSelfDualCode {F : Type u} [CommRing F] {n : ℕ}
    (C : Submodule F (Fin n → F)) : Prop :=
  orthoDualCode C = C

/-- A binary linear code `C` is Type II (doubly-even self-dual) if `IsSelfDualCode C` and every
codeword weight is divisible by `4`. -/
@[expose] def IsTypeIICode {n : ℕ} (C : Submodule (ZMod 2) (Fin n → ZMod 2)) : Prop :=
  IsSelfDualCode C ∧ ∀ c ∈ C, 4 ∣ vecHammingWeight c

/-- Gleason degree-`2` Type I generator `ψ_2(X, Y) = X^2 + Y^2`. -/
@[expose] noncomputable def gleasonPsi2 : MvPolynomial (Fin 2) ℤ :=
  MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2

/-- Gleason degree-`8` Type I generator `φ_8(X, Y) = X^2 Y^2 (X^2 - Y^2)^2`. -/
@[expose] noncomputable def gleasonPhi8 : MvPolynomial (Fin 2) ℤ :=
  MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 *
    (MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2) ^ 2

/-- Gleason degree-`8` Type II generator `ψ_8(X, Y) = X^8 + 14 X^4 Y^4 + Y^8`. -/
@[expose] noncomputable def gleasonPsi8 : MvPolynomial (Fin 2) ℤ :=
  MvPolynomial.X 0 ^ 8 + MvPolynomial.C 14 * MvPolynomial.X 0 ^ 4 * MvPolynomial.X 1 ^ 4 +
    MvPolynomial.X 1 ^ 8

/-- Gleason degree-`24` Type II generator `φ_{24}(X, Y) = X^4 Y^4 (X^4 - Y^4)^4`. -/
@[expose] noncomputable def gleasonPhi24 : MvPolynomial (Fin 2) ℤ :=
  MvPolynomial.X 0 ^ 4 * MvPolynomial.X 1 ^ 4 *
    (MvPolynomial.X 0 ^ 4 - MvPolynomial.X 1 ^ 4) ^ 4

/-- Gleason degree-`4` Type III generator `ψ_4(X, Y) = X^4 + 8 X Y^3`. -/
@[expose] noncomputable def gleasonPsi4 : MvPolynomial (Fin 2) ℤ :=
  MvPolynomial.X 0 ^ 4 + MvPolynomial.C 8 * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 3

/-- Gleason degree-`12` Type III generator `φ_{12}(X, Y) = Y^3 (X^3 - Y^3)^3`. -/
@[expose] noncomputable def gleasonPhi12 : MvPolynomial (Fin 2) ℤ :=
  MvPolynomial.X 1 ^ 3 * (MvPolynomial.X 0 ^ 3 - MvPolynomial.X 1 ^ 3) ^ 3

/-- Extended binary Hamming `[8, 4, 4]_2` code realizing `gleasonPsi8`. -/
@[expose] def extHamming8 : Submodule (ZMod 2) (Fin 8 → ZMod 2) :=
  Submodule.span (ZMod 2)
    (Set.range fun r : Fin 4 => fun c : Fin 8 =>
      if c.val < 4 then (if c.val = r.val then 1 else 0)
      else (if c.val - 4 = r.val then 0 else 1))

/-- Ternary `[4, 2, 3]_3` tetracode realizing `gleasonPsi4`. -/
@[expose] def tetracode4 : Submodule (ZMod 3) (Fin 4 → ZMod 3) :=
  Submodule.span (ZMod 3) ({![1, 0, 1, 1], ![0, 1, 1, 2]} : Set (Fin 4 → ZMod 3))

/-! ### Polynomial homogenization and MacWilliams specialization -/

private noncomputable def homog (N : ℕ) (p : Polynomial ℤ) : MvPolynomial (Fin 2) ℤ :=
  ∑ w ∈ range (N + 1),
    MvPolynomial.C (p.coeff w) * MvPolynomial.X 0 ^ (N - w) * MvPolynomial.X 1 ^ w

private noncomputable def dehom : MvPolynomial (Fin 2) ℤ →ₐ[ℤ] Polynomial ℤ :=
  MvPolynomial.aeval ![1, Polynomial.X]

private noncomputable def macwSubst (q : ℤ) :
    MvPolynomial (Fin 2) ℤ →ₐ[ℤ] MvPolynomial (Fin 2) ℤ :=
  MvPolynomial.aeval
    ![MvPolynomial.X 0 + MvPolynomial.C (q - 1) * MvPolynomial.X 1,
      MvPolynomial.X 0 - MvPolynomial.X 1]

private noncomputable def macwPoly (q : ℤ) (N : ℕ) (p : Polynomial ℤ) : Polynomial ℤ :=
  ∑ w ∈ range (N + 1),
    Polynomial.C (p.coeff w) * (1 + Polynomial.C (q - 1) * Polynomial.X) ^ (N - w) *
      (1 - Polynomial.X) ^ w

private noncomputable def weightPoly {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    {n : ℕ} (C : Submodule F (Fin n → F)) [DecidablePred (· ∈ C)] : Polynomial ℤ :=
  ∑ w ∈ range (n + 1), Polynomial.C (weightCount C w : ℤ) * Polynomial.X ^ w

private theorem coeff_weightPoly_le {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    {n : ℕ} (C : Submodule F (Fin n → F)) [DecidablePred (· ∈ C)] {w : ℕ} (hw : w ≤ n) :
    (weightPoly C).coeff w = (weightCount C w : ℤ) := by
  unfold weightPoly
  rw [Polynomial.finsetSum_coeff, sum_eq_single w]
  · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
  · intro j _ hjw
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs with h
    · exact absurd h.symm hjw
    · exact mul_zero _
  · intro hnot
    exact absurd (mem_range.mpr (by omega)) hnot

private theorem coeff_weightPoly_gt {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    {n : ℕ} (C : Submodule F (Fin n → F)) [DecidablePred (· ∈ C)] (w : ℕ) (hw : w > n) :
    (weightPoly C).coeff w = 0 := by
  unfold weightPoly
  rw [Polynomial.finsetSum_coeff]
  refine sum_eq_zero fun j hj => ?_
  have hj' : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  split_ifs with h
  · omega
  · exact mul_zero _

private theorem homWeightEnum_eq_homog {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    {n : ℕ} (C : Submodule F (Fin n → F)) [DecidablePred (· ∈ C)] :
    homWeightEnum C = homog n (weightPoly C) := by
  unfold homWeightEnum homog
  refine sum_congr rfl fun w hw => ?_
  rw [coeff_weightPoly_le C (Nat.lt_succ_iff.mp (mem_range.mp hw))]

private theorem poly_eq_sum_range {N : ℕ} {p : Polynomial ℤ} (hp : ∀ w > N, p.coeff w = 0) :
    p = ∑ w ∈ range (N + 1), Polynomial.C (p.coeff w) * Polynomial.X ^ w := by
  ext w
  rw [Polynomial.finsetSum_coeff]
  by_cases hw : w ≤ N
  · rw [sum_eq_single w]
    · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
    · intro j _ hjw
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      split_ifs with h
      · exact absurd h.symm hjw
      · exact mul_zero _
    · intro hnot
      exact absurd (mem_range.mpr (by omega)) hnot
  · rw [hp w (by omega), eq_comm]
    refine sum_eq_zero fun j hj => ?_
    have hj' : j ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs with h
    · omega
    · exact mul_zero _

private theorem dehom_homog {N : ℕ} {p : Polynomial ℤ} (hp : ∀ w > N, p.coeff w = 0) :
    dehom (homog N p) = p := by
  simp only [dehom, homog, map_sum, map_mul, map_pow, MvPolynomial.aeval_C,
    MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    one_pow, mul_one]
  change (∑ w ∈ range (N + 1), Polynomial.C (p.coeff w) * Polynomial.X ^ w) = p
  exact (poly_eq_sum_range hp).symm

private theorem homog_add (N : ℕ) (p q : Polynomial ℤ) :
    homog N (p + q) = homog N p + homog N q := by
  simp only [homog, Polynomial.coeff_add, map_add, add_mul, sum_add_distrib]

private theorem homog_sub (N : ℕ) (p q : Polynomial ℤ) :
    homog N (p - q) = homog N p - homog N q := by
  simp only [homog, Polynomial.coeff_sub, map_sub, sub_mul, sum_sub_distrib]

private theorem homog_C_mul (N : ℕ) (c : ℤ) (p : Polynomial ℤ) :
    homog N (Polynomial.C c * p) = MvPolynomial.C c * homog N p := by
  simp only [homog, Polynomial.coeff_C_mul, map_mul, mul_assoc, mul_sum]

private theorem homog_X_pow {N i : ℕ} (hi : i ≤ N) :
    homog N (Polynomial.X ^ i) = MvPolynomial.X 0 ^ (N - i) * MvPolynomial.X 1 ^ i := by
  unfold homog
  rw [sum_eq_single i]
  · simp only [Polynomial.coeff_X_pow_self, map_one, one_mul]
  · intro w _ hwi
    rw [Polynomial.coeff_X_pow]
    split_ifs with h
    · exact absurd h hwi
    · simp only [map_zero, zero_mul]
  · intro hi'
    exact absurd (mem_range.mpr (by omega)) hi'

private theorem homog_sum {ι : Type*} (s : Finset ι) (N : ℕ) (f : ι → Polynomial ℤ) :
    homog N (∑ i ∈ s, f i) = ∑ i ∈ s, homog N (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [homog]
  | insert a s ha ih => rw [sum_insert ha, homog_add, ih, sum_insert ha]

private theorem homog_mul {N₁ N₂ : ℕ} {p q : Polynomial ℤ}
    (hp : ∀ i > N₁, p.coeff i = 0) (hq : ∀ j > N₂, q.coeff j = 0) :
    homog (N₁ + N₂) (p * q) = homog N₁ p * homog N₂ q := by
  conv_lhs => rw [poly_eq_sum_range hp, poly_eq_sum_range hq, sum_mul]
  conv_rhs => rw [poly_eq_sum_range hp, poly_eq_sum_range hq, homog_sum, homog_sum, sum_mul]
  simp only [mul_sum, homog_sum]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  have hi' : i ≤ N₁ := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have hj' : j ≤ N₂ := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hterm :
      Polynomial.C (p.coeff i) * Polynomial.X ^ i *
          (Polynomial.C (q.coeff j) * Polynomial.X ^ j) =
        Polynomial.C (p.coeff i * q.coeff j) * Polynomial.X ^ (i + j) := by
    rw [map_mul, pow_add]
    ring
  rw [hterm, homog_C_mul, homog_C_mul, homog_C_mul, homog_X_pow (by omega),
    homog_X_pow hi', homog_X_pow hj', map_mul]
  have hsub : N₁ + N₂ - (i + j) = (N₁ - i) + (N₂ - j) := by omega
  rw [hsub, pow_add, pow_add]
  ring

private theorem coeff_mul_gt {N₁ N₂ : ℕ} {p q : Polynomial ℤ}
    (hp : ∀ i > N₁, p.coeff i = 0) (hq : ∀ j > N₂, q.coeff j = 0)
    (w : ℕ) (hw : w > N₁ + N₂) : (p * q).coeff w = 0 := by
  rw [Polynomial.coeff_mul]
  refine sum_eq_zero fun x hx => ?_
  have hsum : x.fst + x.snd = w := mem_antidiagonal.mp hx
  by_cases h1 : x.fst > N₁
  · rw [hp x.fst h1, zero_mul]
  · rw [hq x.snd (by omega), mul_zero]

private theorem coeff_pow_gt {d : ℕ} {p : Polynomial ℤ} (hp : ∀ i > d, p.coeff i = 0) :
    ∀ (m w : ℕ), w > d * m → (p ^ m).coeff w = 0
  | 0, w, hw => by
      rw [pow_zero, Polynomial.coeff_one]
      split_ifs <;> omega
  | m + 1, w, hw => by
      rw [pow_succ]
      exact coeff_mul_gt (coeff_pow_gt hp m) hp w (by linarith)

private theorem homog_pow {d : ℕ} {p : Polynomial ℤ} (hp : ∀ i > d, p.coeff i = 0) (m : ℕ) :
    homog (d * m) (p ^ m) = homog d p ^ m := by
  induction m with
  | zero =>
      have h1 : (1 : Polynomial ℤ) = Polynomial.X ^ 0 := by simp
      rw [Nat.mul_zero, pow_zero, pow_zero, h1, homog_X_pow (le_refl 0)]
      simp only [Nat.sub_zero, pow_zero, mul_one]
  | succ m ih =>
      have hmul : d * (m + 1) = d * m + d := by ring
      rw [hmul, pow_succ, homog_mul (coeff_pow_gt hp m) hp, ih, pow_succ]

private theorem coeff_linear_pow_gt (a b : ℤ) (k : ℕ) (w : ℕ) (hw : w > k) :
    ((Polynomial.C a + Polynomial.C b * Polynomial.X) ^ k).coeff w = 0 := by
  refine coeff_pow_gt (d := 1) (fun i hi => ?_) k w (by omega)
  rw [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul, Polynomial.coeff_X]
  split_ifs <;> omega

private theorem coeff_macwPoly_gt (q : ℤ) (N : ℕ) (p : Polynomial ℤ) (w : ℕ) (hw : w > N) :
    (macwPoly q N p).coeff w = 0 := by
  unfold macwPoly
  rw [Polynomial.finsetSum_coeff]
  refine sum_eq_zero fun j hj => ?_
  have hj' : j ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [mul_assoc, Polynomial.coeff_C_mul]
  have h1 : ∀ i > N - j, ((1 + Polynomial.C (q - 1) * Polynomial.X) ^ (N - j)).coeff i = 0 := by
    intro i hi
    have hA : (1 + Polynomial.C (q - 1) * Polynomial.X : Polynomial ℤ) =
        Polynomial.C 1 + Polynomial.C (q - 1) * Polynomial.X := by simp
    rw [hA]
    exact coeff_linear_pow_gt 1 (q - 1) (N - j) i hi
  have h2 : ∀ i > j, ((1 - Polynomial.X : Polynomial ℤ) ^ j).coeff i = 0 := by
    intro i hi
    have hB : (1 - Polynomial.X : Polynomial ℤ) =
        Polynomial.C 1 + Polynomial.C (-1) * Polynomial.X := by simp [sub_eq_add_neg]
    rw [hB]
    exact coeff_linear_pow_gt 1 (-1) j i hi
  rw [coeff_mul_gt h1 h2 w (by omega), mul_zero]

private theorem macwSubst_homog (q : ℤ) (N : ℕ) (p : Polynomial ℤ) :
    macwSubst q (homog N p) = homog N (macwPoly q N p) := by
  unfold macwPoly
  rw [homog_sum]
  conv_lhs =>
    unfold macwSubst homog
    rw [map_sum]
  refine sum_congr rfl fun w hw => ?_
  have hw' : w ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hw)
  have hassoc :
      Polynomial.C (p.coeff w) * (1 + Polynomial.C (q - 1) * Polynomial.X) ^ (N - w) *
          (1 - Polynomial.X) ^ w =
        Polynomial.C (p.coeff w) *
          ((1 + Polynomial.C (q - 1) * Polynomial.X) ^ (N - w) * (1 - Polynomial.X) ^ w) :=
    mul_assoc _ _ _
  rw [hassoc, homog_C_mul]
  simp only [map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, MvPolynomial.algebraMap_eq]
  rw [mul_assoc]
  congr 1
  have hA : (1 + Polynomial.C (q - 1) * Polynomial.X : Polynomial ℤ) =
      Polynomial.C 1 + Polynomial.C (q - 1) * Polynomial.X := by simp
  have hB : (1 - Polynomial.X : Polynomial ℤ) =
      Polynomial.C 1 + Polynomial.C (-1) * Polynomial.X := by simp [sub_eq_add_neg]
  have hdegA : ∀ i > 1, (1 + Polynomial.C (q - 1) * Polynomial.X : Polynomial ℤ).coeff i = 0 := by
    intro i hi
    rw [hA, ← pow_one (Polynomial.C 1 + Polynomial.C (q - 1) * Polynomial.X)]
    exact coeff_linear_pow_gt 1 (q - 1) 1 i hi
  have hdegB : ∀ i > 1, (1 - Polynomial.X : Polynomial ℤ).coeff i = 0 := by
    intro i hi
    rw [hB, ← pow_one (Polynomial.C 1 + Polynomial.C (-1) * Polynomial.X)]
    exact coeff_linear_pow_gt 1 (-1) 1 i hi
  have hN : N = 1 * (N - w) + 1 * w := by omega
  conv_rhs =>
    arg 1
    rw [hN]
  rw [homog_mul (coeff_pow_gt hdegA (N - w)) (coeff_pow_gt hdegB w),
    homog_pow hdegA (N - w), homog_pow hdegB w]
  have hhomA : homog 1 (1 + Polynomial.C (q - 1) * Polynomial.X) =
      MvPolynomial.X 0 + MvPolynomial.C (q - 1) * MvPolynomial.X 1 := by
    have hX0 : (1 : Polynomial ℤ) = Polynomial.X ^ 0 := by simp
    have hX1 : (Polynomial.X : Polynomial ℤ) = Polynomial.X ^ 1 := by simp
    rw [hX0, homog_add, homog_X_pow (by decide), homog_C_mul, hX1, homog_X_pow (by decide)]
    simp only [Nat.sub_zero, pow_one, pow_zero, mul_one, Nat.sub_self, one_mul]
  have hhomB : homog 1 (1 - Polynomial.X) = MvPolynomial.X 0 - MvPolynomial.X 1 := by
    have hX0 : (1 : Polynomial ℤ) = Polynomial.X ^ 0 := by simp
    have hX1 : (Polynomial.X : Polynomial ℤ) = Polynomial.X ^ 1 := by simp
    rw [hX0, homog_sub, homog_X_pow (by decide), hX1, homog_X_pow (by decide)]
    simp only [Nat.sub_zero, pow_one, pow_zero, mul_one, Nat.sub_self, one_mul]
  rw [hhomA, hhomB]

private theorem macwPoly_mul (q : ℤ) {N₁ N₂ : ℕ} {p r : Polynomial ℤ}
    (hp : ∀ i > N₁, p.coeff i = 0) (hr : ∀ j > N₂, r.coeff j = 0) :
    macwPoly q (N₁ + N₂) (p * r) = macwPoly q N₁ p * macwPoly q N₂ r := by
  have h1 := coeff_macwPoly_gt q (N₁ + N₂) (p * r)
  have h2 := coeff_mul_gt (coeff_macwPoly_gt q N₁ p) (coeff_macwPoly_gt q N₂ r)
  rw [← dehom_homog h1, ← macwSubst_homog, homog_mul hp hr, map_mul,
    macwSubst_homog, macwSubst_homog, ← homog_mul (coeff_macwPoly_gt q N₁ p)
      (coeff_macwPoly_gt q N₂ r), dehom_homog h2]

/-! ### Self-dual MacWilliams specialization and codeword weight divisibility -/

private theorem selfDual_macwPoly {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (C : Submodule F (Fin n → F)) [DecidablePred (· ∈ C)] (hC : IsSelfDualCode C) :
    Polynomial.C ((Fintype.card F ^ Module.finrank F C : ℕ) : ℤ) * weightPoly C =
      macwPoly (Fintype.card F : ℤ) n (weightPoly C) ∧
    (weightPoly C).eval 1 = ((Fintype.card F ^ Module.finrank F C : ℕ) : ℤ) := by
  classical
  have hm := macwilliams_homWeightEnum C
  rw [homWeightEnum_congr hC, homWeightEnum_eq_homog] at hm
  change MvPolynomial.C ((Fintype.card F ^ Module.finrank F C : ℕ) : ℤ) *
      homog n (weightPoly C) = macwSubst (Fintype.card F : ℤ) (homog n (weightPoly C)) at hm
  rw [← homog_C_mul, macwSubst_homog] at hm
  have hpoly : Polynomial.C ((Fintype.card F ^ Module.finrank F C : ℕ) : ℤ) * weightPoly C =
      macwPoly (Fintype.card F : ℤ) n (weightPoly C) := by
    have hL : ∀ w > n,
        (Polynomial.C ((Fintype.card F ^ Module.finrank F C : ℕ) : ℤ) * weightPoly C).coeff w =
          0 := by
      intro w hw
      rw [Polynomial.coeff_C_mul, coeff_weightPoly_gt C w hw, mul_zero]
    rw [← dehom_homog hL, hm, dehom_homog (coeff_macwPoly_gt _ n _)]
  refine ⟨hpoly, ?_⟩
  have hev0 := congrArg (Polynomial.eval 0) hpoly
  rw [Polynomial.eval_mul, Polynomial.eval_C, ← Polynomial.coeff_zero_eq_eval_zero,
    coeff_weightPoly_le C (Nat.zero_le n), weightCount_zero C, Nat.cast_one,
    mul_one] at hev0
  unfold macwPoly at hev0
  rw [poly_eval_sum] at hev0
  have hrhs :
      (∑ w ∈ range (n + 1),
        (Polynomial.C ((weightPoly C).coeff w) *
          (1 + Polynomial.C ((Fintype.card F : ℤ) - 1) * Polynomial.X) ^ (n - w) *
            (1 - Polynomial.X) ^ w).eval 0) =
      (weightPoly C).eval 1 := by
    conv_rhs => rw [poly_eq_sum_range (coeff_weightPoly_gt C)]
    rw [poly_eval_sum]
    refine sum_congr rfl fun w _ => ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
      mul_zero, add_zero, sub_zero, one_pow, mul_one]
  linarith

private theorem finrank_selfDual_two_mul {F : Type*} [Field F] {n : ℕ}
    (C : Submodule F (Fin n → F)) (hC : IsSelfDualCode C) :
    2 * Module.finrank F C = n := by
  have h := (finrank_add_finrank_orthoDualCode_and_bidual C).left
  rw [hC] at h
  omega

private theorem dvd_weight_of_selfDual_zmod {m n : ℕ}
    (hbit : ∀ x : ZMod m, ((if x ≠ 0 then 1 else 0 : ℕ) : ZMod m) = x * x)
    (C : Submodule (ZMod m) (Fin n → ZMod m)) (hC : IsSelfDualCode C)
    {c : Fin n → ZMod m} (hc : c ∈ C) :
    m ∣ vecHammingWeight c := by
  have hdot : dotProduct c c = 0 := by
    have hc' : c ∈ orthoDualCode C := hC.symm ▸ hc
    exact hc' c hc
  have hcast : (vecHammingWeight c : ZMod m) = dotProduct c c := by
    unfold vecHammingWeight dotProduct
    rw [card_filter, Nat.cast_sum]
    exact sum_congr rfl fun i _ => hbit (c i)
  rw [hdot] at hcast
  exact (ZMod.natCast_eq_zero_iff (vecHammingWeight c) m).mp hcast

private theorem even_weight_of_selfDual_zmod2 {n : ℕ} (C : Submodule (ZMod 2) (Fin n → ZMod 2))
    (hC : IsSelfDualCode C) {c : Fin n → ZMod 2} (hc : c ∈ C) :
    Even (vecHammingWeight c) :=
  even_iff_two_dvd.mpr (dvd_weight_of_selfDual_zmod (by decide) C hC hc)

private theorem three_dvd_weight_of_selfDual_zmod3 {n : ℕ} (C : Submodule (ZMod 3) (Fin n → ZMod 3))
    (hC : IsSelfDualCode C) {c : Fin n → ZMod 3} (hc : c ∈ C) :
    3 ∣ vecHammingWeight c :=
  dvd_weight_of_selfDual_zmod (by decide) C hC hc

private theorem dvd_of_coeff_weightPoly_ne_zero {F : Type*} [CommRing F] [Fintype F]
    [DecidableEq F] {n s : ℕ} (C : Submodule F (Fin n → F)) [DecidablePred (· ∈ C)]
    (hdiv : ∀ c ∈ C, s ∣ vecHammingWeight c) {w : ℕ}
    (hw : (weightPoly C).coeff w ≠ 0) : s ∣ w := by
  by_cases hwn : w ≤ n
  · rw [coeff_weightPoly_le C hwn, Nat.cast_ne_zero] at hw
    unfold weightCount at hw
    rcases Finset.card_pos.mp (Nat.pos_of_ne_zero hw) with ⟨c, hc⟩
    rw [mem_filter] at hc
    exact hc.right.right ▸ hdiv c hc.right.left
  · exact absurd (coeff_weightPoly_gt C w (by omega)) hw

private theorem eq_zero_of_monic_deg_two_dvd_deg_le_one {Φ p : Polynomial ℤ}
    (hmon : Φ.Monic) (hdeg : Φ.natDegree = 2)
    (hp : ∀ i ≥ 2, p.coeff i = 0) (hdvd : Φ ∣ p) : p = 0 := by
  rcases hdvd with ⟨q, rfl⟩
  by_cases hq : q = 0
  · simp only [hq, mul_zero]
  · have hnd : (Φ * q).natDegree = Φ.natDegree + q.natDegree :=
      hmon.natDegree_mul' hq
    have hle : (Φ * q).natDegree ≤ 1 :=
      Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi => hp i (by omega)
    omega

private theorem dvd_selfDual_macw_diff {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n s : ℕ} (C : Submodule F (Fin n → F))
    (hC : IsSelfDualCode C) (hdiv : ∀ c ∈ C, s ∣ vecHammingWeight c)
    (Φ B : Polynomial ℤ)
    (hΦX : Φ ∣ Polynomial.X ^ s - 1)
    (hΦM :
      Φ ∣ (1 - Polynomial.X) ^ s -
        (1 + Polynomial.C ((Fintype.card F : ℤ) - 1) * Polynomial.X) ^ s)
    (hΦB :
      Φ ∣ (1 + Polynomial.C ((Fintype.card F : ℤ) - 1) * Polynomial.X) ^ 2 - B) :
    Φ ∣ Polynomial.C ((Fintype.card F ^ Module.finrank F C : ℕ) : ℤ) *
      (B ^ Module.finrank F C -
        Polynomial.C ((Fintype.card F ^ Module.finrank F C : ℕ) : ℤ)) := by
  classical
  obtain ⟨hpoly, heval1⟩ := selfDual_macwPoly C hC
  set k := Module.finrank F C
  set q : ℤ := (Fintype.card F : ℤ)
  set M : ℤ := ((Fintype.card F ^ k : ℕ) : ℤ)
  set A : Polynomial ℤ := 1 + Polynomial.C (q - 1) * Polynomial.X
  have hn : 2 * k = n := finrank_selfDual_two_mul C hC
  have hs_sum : ∑ w ∈ range (n + 1), (weightPoly C).coeff w = M := by
    rw [← heval1]
    conv_rhs => rw [poly_eq_sum_range (coeff_weightPoly_gt C)]
    rw [poly_eval_sum]
    refine sum_congr rfl fun w _ => ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, one_pow, mul_one]
  have hdvd_L : Φ ∣ weightPoly C - Polynomial.C M := by
    have heq : weightPoly C - Polynomial.C M =
        ∑ w ∈ range (n + 1),
          Polynomial.C ((weightPoly C).coeff w) * (Polynomial.X ^ w - 1) := by
      conv_lhs =>
        lhs
        rw [poly_eq_sum_range (coeff_weightPoly_gt C)]
      rw [← hs_sum, map_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun w _ => ?_
      ring
    rw [heq]
    refine dvd_sum fun w _ => ?_
    by_cases hw0 : (weightPoly C).coeff w = 0
    · simp only [hw0, map_zero, zero_mul, dvd_zero]
    · rcases dvd_of_coeff_weightPoly_ne_zero C hdiv hw0 with ⟨r, rfl⟩
      have hr := sub_dvd_pow_sub_pow ((Polynomial.X : Polynomial ℤ) ^ s) 1 r
      rw [← pow_mul, one_pow] at hr
      exact dvd_mul_of_dvd_right (dvd_trans hΦX hr) _
  have hdvd_M1 : Φ ∣ macwPoly q n (weightPoly C) - Polynomial.C M * A ^ n := by
    have heq : macwPoly q n (weightPoly C) - Polynomial.C M * A ^ n =
        ∑ w ∈ range (n + 1), Polynomial.C ((weightPoly C).coeff w) *
          A ^ (n - w) * ((1 - Polynomial.X) ^ w - A ^ w) := by
      unfold macwPoly
      rw [← hs_sum, map_sum, sum_mul, ← sum_sub_distrib]
      refine sum_congr rfl fun w hw => ?_
      have hw' : w ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hw)
      have hnw : A ^ n = A ^ (n - w) * A ^ w := by
        rw [← pow_add, Nat.sub_add_cancel hw']
      change Polynomial.C ((weightPoly C).coeff w) * A ^ (n - w) * (1 - Polynomial.X) ^ w -
          Polynomial.C ((weightPoly C).coeff w) * A ^ n = _
      rw [hnw]
      ring
    rw [heq]
    refine dvd_sum fun w _ => ?_
    by_cases hw0 : (weightPoly C).coeff w = 0
    · simp only [hw0, map_zero, zero_mul, dvd_zero]
    · rcases dvd_of_coeff_weightPoly_ne_zero C hdiv hw0 with ⟨r, rfl⟩
      have hr := sub_dvd_pow_sub_pow ((1 - Polynomial.X : Polynomial ℤ) ^ s) (A ^ s) r
      rw [← pow_mul, ← pow_mul] at hr
      exact dvd_mul_of_dvd_right (dvd_trans hΦM hr) _
  have hdvd_M2 : Φ ∣ Polynomial.C M * A ^ n - Polynomial.C M * B ^ k := by
    rw [← mul_sub, ← hn, pow_mul]
    exact dvd_mul_of_dvd_right (dvd_trans hΦB (sub_dvd_pow_sub_pow (A ^ 2) B k)) _
  have hdvd_R : Φ ∣ macwPoly q n (weightPoly C) - Polynomial.C M * B ^ k := by
    simpa only [sub_add_sub_cancel] using dvd_add hdvd_M1 hdvd_M2
  have hL' : Φ ∣ macwPoly q n (weightPoly C) - Polynomial.C M * Polynomial.C M := by
    rw [← hpoly, ← mul_sub]
    exact dvd_mul_of_dvd_right hdvd_L _
  have hdiff := dvd_sub hL' hdvd_R
  have hsimp :
      (macwPoly q n (weightPoly C) - Polynomial.C M * Polynomial.C M) -
        (macwPoly q n (weightPoly C) - Polynomial.C M * B ^ k) =
      Polynomial.C M * (B ^ k - Polynomial.C M) := by ring
  rwa [hsimp] at hdiff

private theorem four_dvd_of_X_sq_add_one_dvd {k : ℕ} {m : ℤ} (hm_ne : m ≠ 0)
    (hdvd_comb : (Polynomial.X ^ 2 + 1 : Polynomial ℤ) ∣ Polynomial.C m * (Polynomial.X ^ k - 1)) :
    4 ∣ k := by
  let Φ : Polynomial ℤ := Polynomial.X ^ 2 + 1
  have hΦ_mon : Φ.Monic := by
    change (Polynomial.X ^ 2 + Polynomial.C 1 : Polynomial ℤ).Monic
    exact Polynomial.monic_X_pow_add_C 1 (by decide)
  have hΦ_deg : Φ.natDegree = 2 := by
    change (Polynomial.X ^ 2 + Polynomial.C 1 : Polynomial ℤ).natDegree = 2
    exact Polynomial.natDegree_X_pow_add_C
  have hdvd_X4 : ∀ r : ℕ, Φ ∣ Polynomial.X ^ (4 * r) - 1 := by
    intro r
    have h1 : Φ ∣ (Polynomial.X : Polynomial ℤ) ^ 4 - 1 := ⟨Polynomial.X ^ 2 - 1, by ring⟩
    have h2 := sub_dvd_pow_sub_pow ((Polynomial.X : Polynomial ℤ) ^ 4) 1 r
    rw [← pow_mul, one_pow] at h2
    exact dvd_trans h1 h2
  have hk_div : k = 4 * (k / 4) + k % 4 := (Nat.div_add_mod k 4).symm
  have hdvd_rem : Φ ∣ Polynomial.C m * (Polynomial.X ^ (k % 4) - 1) := by
    have hsplit : (Polynomial.X : Polynomial ℤ) ^ k - 1 =
        Polynomial.X ^ (k % 4) * (Polynomial.X ^ (4 * (k / 4)) - 1) +
          (Polynomial.X ^ (k % 4) - 1) := by
      conv_lhs => rw [hk_div, pow_add]
      ring
    rw [hsplit, mul_add, ← mul_assoc] at hdvd_comb
    exact (dvd_add_right (dvd_mul_of_dvd_right (hdvd_X4 (k / 4)) _)).mp hdvd_comb
  have hmod : k % 4 = 0 := by
    rcases (show k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 by omega) with
      hr | hr | hr | hr
    · exact hr
    · rw [hr] at hdvd_rem
      have h0 := eq_zero_of_monic_deg_two_dvd_deg_le_one hΦ_mon hΦ_deg (fun i hi => by
        rw [pow_one, Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_X,
          Polynomial.coeff_one]
        split_ifs <;> omega) hdvd_rem
      have hev := congrArg (Polynomial.eval 0) h0
      simp only [pow_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_zero] at hev
      exact absurd (by linarith : m = 0) hm_ne
    · rw [hr] at hdvd_rem
      have hdvd2 : Φ ∣ Polynomial.C (-2 * m) := by
        have hsp : Polynomial.C m * (Polynomial.X ^ 2 - 1) =
            Φ * Polynomial.C m + Polynomial.C (-2 * m) := by
          dsimp [Φ]
          have hc : Polynomial.C (-2 * m) = -(2 * Polynomial.C m) := by simp
          rw [hc]
          ring
        rw [hsp] at hdvd_rem
        exact (dvd_add_right (dvd_mul_right Φ _)).mp hdvd_rem
      have h0 := eq_zero_of_monic_deg_two_dvd_deg_le_one hΦ_mon hΦ_deg (fun i hi => by
        rw [Polynomial.coeff_C]
        split_ifs <;> omega) hdvd2
      have hev := congrArg (Polynomial.eval 0) h0
      simp only [Polynomial.eval_C, Polynomial.eval_zero] at hev
      exact absurd (by linarith : m = 0) hm_ne
    · rw [hr] at hdvd_rem
      have hdvd3 : Φ ∣ Polynomial.C (-m) * (Polynomial.X + 1) := by
        have hsp : Polynomial.C m * (Polynomial.X ^ 3 - 1) =
            Φ * (Polynomial.C m * Polynomial.X) + Polynomial.C (-m) * (Polynomial.X + 1) := by
          dsimp [Φ]
          rw [map_neg]
          ring
        rw [hsp] at hdvd_rem
        exact (dvd_add_right (dvd_mul_right Φ _)).mp hdvd_rem
      have h0 := eq_zero_of_monic_deg_two_dvd_deg_le_one hΦ_mon hΦ_deg (fun i hi => by
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_add, Polynomial.coeff_X,
          Polynomial.coeff_one]
        split_ifs <;> omega) hdvd3
      have hev := congrArg (Polynomial.eval 0) h0
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_zero] at hev
      exact absurd (by linarith : m = 0) hm_ne
  omega

private theorem eight_dvd_of_typeII {n : ℕ} (C : Submodule (ZMod 2) (Fin n → ZMod 2))
    (hC : IsTypeIICode C) :
    8 ∣ n := by
  set k := Module.finrank (ZMod 2) C
  have hn : 2 * k = n := finrank_selfDual_two_mul C hC.left
  let Φ : Polynomial ℤ := Polynomial.X ^ 2 + 1
  have hcard2 : (Fintype.card (ZMod 2) : ℤ) = 2 := by decide
  have hdvd_raw := dvd_selfDual_macw_diff C hC.left hC.right Φ (2 * Polynomial.X)
    ⟨Polynomial.X ^ 2 - 1, by
      dsimp [Φ]
      ring⟩
    (by
      rw [hcard2]
      refine ⟨-8 * Polynomial.X, ?_⟩
      dsimp [Φ]
      simp
      ring)
    (by
      rw [hcard2]
      refine ⟨1, ?_⟩
      dsimp [Φ]
      simp
      ring)
  rw [ZMod.card 2] at hdvd_raw
  have hdvd_comb : Φ ∣ Polynomial.C ((2 ^ (2 * k) : ℕ) : ℤ) * (Polynomial.X ^ k - 1) := by
    have hsimp :
        Polynomial.C ((2 ^ k : ℕ) : ℤ) *
          ((2 * Polynomial.X) ^ k - Polynomial.C ((2 ^ k : ℕ) : ℤ)) =
        Polynomial.C ((2 ^ (2 * k) : ℕ) : ℤ) * (Polynomial.X ^ k - 1) := by
      have hp2 : ((2 ^ (2 * k) : ℕ) : ℤ) = ((2 ^ k : ℕ) : ℤ) * ((2 ^ k : ℕ) : ℤ) := by
        rw [← Nat.cast_mul, ← pow_add, two_mul]
      have h2X : (2 * Polynomial.X : Polynomial ℤ) ^ k =
          Polynomial.C ((2 ^ k : ℕ) : ℤ) * Polynomial.X ^ k := by
        rw [mul_pow]
        push_cast
        simp only [map_pow, map_ofNat]
      rw [hp2, map_mul, h2X]
      ring
    rwa [hsimp] at hdvd_raw
  have hk4 : 4 ∣ k := four_dvd_of_X_sq_add_one_dvd (by positivity) hdvd_comb
  omega

private theorem four_dvd_of_typeIII {n : ℕ} (C : Submodule (ZMod 3) (Fin n → ZMod 3))
    (hC : IsSelfDualCode C) :
    4 ∣ n := by
  set k := Module.finrank (ZMod 3) C
  have hn : 2 * k = n := finrank_selfDual_two_mul C hC
  let Φ : Polynomial ℤ := Polynomial.X ^ 2 + Polynomial.X + 1
  have hΦ_deg : Φ.natDegree = 2 := by
    have hle : Φ.natDegree ≤ 2 := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
      change (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℤ).coeff i = 0
      rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_one]
      split_ifs <;> omega
    have hc2 : Φ.coeff 2 = 1 := by
      change (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℤ).coeff 2 = 1
      rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_X_pow_self,
        Polynomial.coeff_X, Polynomial.coeff_one]
      norm_num
    have hge : 2 ≤ Φ.natDegree := Polynomial.le_natDegree_of_ne_zero (by rw [hc2]; decide)
    omega
  have hΦ_mon : Φ.Monic := by
    rw [Polynomial.Monic.def, Polynomial.leadingCoeff, hΦ_deg]
    change (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℤ).coeff 2 = 1
    rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_X_pow_self,
      Polynomial.coeff_X, Polynomial.coeff_one]
    norm_num
  have hcard3 : (Fintype.card (ZMod 3) : ℤ) = 3 := by decide
  have hdvd_const := dvd_selfDual_macw_diff C hC
    (fun c hc => three_dvd_weight_of_selfDual_zmod3 C hC hc) Φ (Polynomial.C (-3))
    ⟨Polynomial.X - 1, by dsimp [Φ]; ring⟩
    (by
      rw [hcard3]
      refine ⟨-9 * Polynomial.X, ?_⟩
      dsimp [Φ]
      simp only [map_ofNat]
      ring)
    (by
      rw [hcard3]
      refine ⟨4, ?_⟩
      dsimp [Φ]
      simp only [map_ofNat, map_neg]
      ring)
  rw [ZMod.card 3, ← map_pow, ← map_sub, ← map_mul] at hdvd_const
  have h0 := eq_zero_of_monic_deg_two_dvd_deg_le_one hΦ_mon hΦ_deg
    (fun i hi => by rw [Polynomial.coeff_C]; split_ifs <;> omega) hdvd_const
  have hev := congrArg (Polynomial.eval 0) h0
  simp only [Polynomial.eval_C, Polynomial.eval_zero] at hev
  have hk_even : k % 2 = 0 := by
    by_contra hk_odd
    have hk1 : k % 2 = 1 := by omega
    have hodd : Odd k := Nat.odd_iff.mpr hk1
    have hneg : (-3 : ℤ) ^ k = -((3 ^ k : ℕ) : ℤ) := by
      rw [hodd.neg_pow]
      push_cast
      rfl
    rw [hneg] at hev
    have hpos : (0 : ℤ) < ((3 ^ k : ℕ) : ℤ) := by positivity
    nlinarith
  omega

/-! ### Unified Gleason existence and uniqueness -/

private theorem dvd_of_pow_dvd_comp_pow {s : ℕ} (hs : 1 ≤ s) (h : Polynomial ℤ) :
    ∀ r : ℕ,
      (Polynomial.X - 1 : Polynomial ℚ) ^ r ∣
        (h.map (Int.castRingHom ℚ)).comp (Polynomial.X ^ s) →
      (Polynomial.X - 1 : Polynomial ℤ) ^ r ∣ h
  | 0, _ => by simp only [pow_zero, one_dvd]
  | r + 1, hdvd => by
      have hdvd_r :
          (Polynomial.X - 1 : Polynomial ℚ) ^ r ∣
            (h.map (Int.castRingHom ℚ)).comp (Polynomial.X ^ s) :=
        dvd_trans (pow_dvd_pow _ (Nat.le_succ r)) hdvd
      rcases dvd_of_pow_dvd_comp_pow hs h r hdvd_r with ⟨h₀, rfl⟩
      have hcomp :
          (((Polynomial.X - 1 : Polynomial ℤ) ^ r * h₀).map (Int.castRingHom ℚ)).comp
            (Polynomial.X ^ s) =
          (Polynomial.X - 1 : Polynomial ℚ) ^ r *
            ((∑ j ∈ range s, (Polynomial.X : Polynomial ℚ) ^ j) ^ r *
              (h₀.map (Int.castRingHom ℚ)).comp (Polynomial.X ^ s)) := by
        simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub,
          Polynomial.map_X, Polynomial.map_one, Polynomial.mul_comp, Polynomial.pow_comp,
          Polynomial.sub_comp, Polynomial.X_comp, Polynomial.one_comp]
        rw [← mul_geom_sum (Polynomial.X : Polynomial ℚ) s, mul_pow, mul_assoc]
      rw [hcomp, pow_succ] at hdvd
      have hne : (Polynomial.X - 1 : Polynomial ℚ) ^ r ≠ 0 := by
        have h1 : (Polynomial.X - 1 : Polynomial ℚ) = Polynomial.X - Polynomial.C 1 := by simp
        rw [h1]
        exact pow_ne_zero r (Polynomial.X_sub_C_ne_zero 1)
      have hdvd1 := (mul_dvd_mul_iff_left hne).mp hdvd
      have h1_rat : (Polynomial.X - 1 : Polynomial ℚ) = Polynomial.X - Polynomial.C 1 := by simp
      rw [h1_rat] at hdvd1
      have hroot := Polynomial.dvd_iff_isRoot.mp hdvd1
      rw [Polynomial.IsRoot.def, Polynomial.eval_mul, Polynomial.eval_pow,
        poly_eval_sum] at hroot
      have hsum1 : (∑ j ∈ range s, ((Polynomial.X : Polynomial ℚ) ^ j).eval 1) = (s : ℚ) := by
        simp only [Polynomial.eval_pow, Polynomial.eval_X, one_pow, sum_const, card_range,
          nsmul_eq_mul, mul_one]
      rw [hsum1, Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X, one_pow,
        mul_eq_zero] at hroot
      have hs_ne : ((s : ℚ) ^ r) ≠ 0 := pow_ne_zero r (by positivity)
      have heval_rat : (h₀.map (Int.castRingHom ℚ)).eval 1 = 0 :=
        hroot.resolve_left hs_ne
      have heval_int : h₀.eval 1 = 0 := by
        have hcast : ((h₀.eval 1 : ℤ) : ℚ) = 0 := by
          simpa [Polynomial.eval_map_apply] using heval_rat
        exact Int.cast_eq_zero.mp hcast
      have hdvd_h0 : (Polynomial.X - 1 : Polynomial ℤ) ∣ h₀ := by
        have h1_int : (Polynomial.X - 1 : Polynomial ℤ) = Polynomial.X - Polynomial.C 1 := by simp
        rw [h1_int]
        exact Polynomial.dvd_iff_isRoot.mpr heval_int
      rw [pow_succ]
      exact mul_dvd_mul_left _ hdvd_h0

private theorem coeff_comp_X_pow (p : Polynomial ℤ) {s : ℕ} (hs : 1 ≤ s) (w : ℕ) :
    (p.comp (Polynomial.X ^ s)).coeff w = if s ∣ w then p.coeff (w / s) else 0 := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
      rw [Polynomial.add_comp, Polynomial.coeff_add, ihp, ihq, Polynomial.coeff_add]
      split_ifs <;> ring
  | monomial n a =>
      have hmon : Polynomial.monomial n a = Polynomial.C a * Polynomial.X ^ n :=
        Polynomial.C_mul_X_pow_eq_monomial.symm
      rw [hmon, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
        Polynomial.X_comp, ← pow_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hsw : s ∣ w
      · by_cases h1 : w = s * n
        · have h2 : w / s = n := by rw [h1, Nat.mul_div_cancel_left n (by omega)]
          have hite1 : (if w = s * n then (1 : ℤ) else 0) = 1 := by simp only [h1, ↓reduceIte]
          rw [hite1]
          simp only [hsw, h2, ↓reduceIte]
        · have h2 : ¬ w / s = n := fun h2 => h1 (by rw [← h2, Nat.mul_div_cancel' hsw])
          simp only [hsw, h1, h2, ↓reduceIte]
      · have h1 : ¬ w = s * n := fun h1 => hsw ⟨n, h1⟩
        simp only [hsw, h1, ↓reduceIte, mul_zero]

private theorem coeff_pow_supp_dvd {s : ℕ} {ψ : Polynomial ℤ}
    (hψ_supp : ∀ w, ψ.coeff w ≠ 0 → s ∣ w) : ∀ k w, (ψ ^ k).coeff w ≠ 0 → s ∣ w
  | 0, w, hw => by
    rw [pow_zero, Polynomial.coeff_one] at hw
    split_ifs at hw with hw0
    · exact hw0 ▸ dvd_zero s
    · exact absurd rfl hw
  | k + 1, w, hw => by
    rw [pow_succ, Polynomial.coeff_mul] at hw
    rcases exists_ne_zero_of_sum_ne_zero hw with ⟨x, hx_mem, hx_ne⟩
    exact (mem_antidiagonal.mp hx_mem) ▸
      dvd_add (coeff_pow_supp_dvd hψ_supp k x.fst (left_ne_zero_of_mul hx_ne))
        (hψ_supp x.snd (right_ne_zero_of_mul hx_ne))

private theorem macwPoly_pow_eq (q : ℤ) (d₀ eig : ℕ) {ψ : Polynomial ℤ}
    (hψ_deg : ∀ w > d₀, ψ.coeff w = 0)
    (hψ_macw : Polynomial.C (eig : ℤ) * ψ = macwPoly q d₀ ψ) :
    ∀ m, Polynomial.C ((eig ^ m : ℕ) : ℤ) * ψ ^ m = macwPoly q (d₀ * m) (ψ ^ m)
  | 0 => by
    unfold macwPoly
    simp only [pow_zero, Nat.cast_one, map_one, mul_one, Nat.mul_zero, Nat.zero_add,
      range_one, sum_singleton, Nat.sub_zero, Polynomial.coeff_one, ↓reduceIte]
  | k + 1 => by
    rw [show d₀ * (k + 1) = d₀ * k + d₀ by ring, pow_succ ψ k,
      macwPoly_mul q (coeff_pow_gt hψ_deg k) hψ_deg, ← macwPoly_pow_eq q d₀ eig hψ_deg hψ_macw k,
      ← hψ_macw, pow_succ, Nat.cast_mul, map_mul]
    ring

/-- Factoring `X^s * (1 - X^s)^s` out of a MacWilliams eigenpolynomial `g` with `g(0) = 0` and
support in `s ℕ`. -/
private theorem gleason_factor_phi {q : ℤ} {N s c : ℕ} (hs : 1 ≤ s) (hc : 1 ≤ c)
    {g : Polynomial ℤ} (hg_deg : ∀ w > N, g.coeff w = 0)
    (hg_supp : ∀ w, g.coeff w ≠ 0 → s ∣ w) (hg_zero : g.coeff 0 = 0)
    (hg_macw : Polynomial.C (c : ℤ) * g = macwPoly q N g) :
    ∃ f₀ : Polynomial ℤ, g = (Polynomial.X ^ s * (1 - Polynomial.X ^ s) ^ s) *
      f₀.comp (Polynomial.X ^ s) := by
  let h : Polynomial ℤ :=
    ∑ r ∈ range (N / s + 1), Polynomial.C (g.coeff (s * r)) * Polynomial.X ^ r
  have hg_eq_comp : g = h.comp (Polynomial.X ^ s) := by
    ext w
    rw [coeff_comp_X_pow h hs w]
    split_ifs with hsw
    · dsimp [h]
      rw [Polynomial.finsetSum_coeff]
      by_cases hle : w ≤ N
      · rw [sum_eq_single (w / s)]
        · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one, Nat.mul_div_cancel' hsw]
        · intro j _ hj
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right hj.symm, mul_zero]
        · exact fun hnot =>
            absurd (mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hle))) hnot
      · rw [hg_deg w (by omega), eq_comm]
        refine sum_eq_zero fun j _ => ?_
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        split_ifs with heq
        · rw [← heq, Nat.mul_div_cancel' hsw, hg_deg w (by omega), mul_one]
        · exact mul_zero _
    · exact by_contra fun hne => hsw (hg_supp w hne)
  have hdvd_1mX : (1 - Polynomial.X : Polynomial ℤ) ^ s ∣ Polynomial.C (c : ℤ) * g := by
    rw [hg_macw]
    unfold macwPoly
    refine dvd_sum fun w _ => ?_
    by_cases hw0 : g.coeff w = 0
    · simp only [hw0, map_zero, zero_mul, dvd_zero]
    · have hws : s ≤ w := by
        rcases hg_supp w hw0 with ⟨r, rfl⟩
        rcases eq_or_ne r 0 with rfl | hr0
        · simp only [Nat.mul_zero, hg_zero, not_true_eq_false] at hw0
        · exact le_mul_of_one_le_right (Nat.zero_le s) (Nat.pos_of_ne_zero hr0)
      rw [show (1 - Polynomial.X : Polynomial ℤ) ^ w =
          (1 - Polynomial.X) ^ s * (1 - Polynomial.X) ^ (w - s) by
        rw [← pow_add, Nat.add_sub_of_le hws]]
      exact ⟨Polynomial.C (g.coeff w) * (1 + Polynomial.C (q - 1) * Polynomial.X) ^ (N - w) *
        (1 - Polynomial.X) ^ (w - s), by ring⟩
  have hdvd_rat : (Polynomial.X - 1 : Polynomial ℚ) ^ s ∣
      (h.map (Int.castRingHom ℚ)).comp (Polynomial.X ^ s) := by
    rcases hdvd_1mX with ⟨u, hu⟩
    rw [hg_eq_comp] at hu
    have hmap := congrArg (Polynomial.map (Int.castRingHom ℚ)) hu
    simp only [Polynomial.map_mul, Polynomial.map_C, Int.coe_castRingHom, Int.cast_natCast,
      Polynomial.map_comp, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_one,
      Polynomial.map_X] at hmap
    rw [show (1 - Polynomial.X : Polynomial ℚ) ^ s = (-1) ^ s * (Polynomial.X - 1) ^ s by
      rw [show (1 - Polynomial.X : Polynomial ℚ) = (-1) * (Polynomial.X - 1) by ring,
        mul_pow]] at hmap
    have hc_inv : (c : ℚ) ≠ 0 := by positivity
    refine ⟨Polynomial.C (c : ℚ)⁻¹ * ((-1) ^ s * u.map (Int.castRingHom ℚ)), ?_⟩
    calc (h.map (Int.castRingHom ℚ)).comp (Polynomial.X ^ s)
        = Polynomial.C (c : ℚ)⁻¹ * (Polynomial.C (c : ℚ) *
            (h.map (Int.castRingHom ℚ)).comp (Polynomial.X ^ s)) := by
          rw [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hc_inv, Polynomial.C_1, one_mul]
      _ = Polynomial.C (c : ℚ)⁻¹ *
            ((-1) ^ s * (Polynomial.X - 1) ^ s * u.map (Int.castRingHom ℚ)) :=
          congrArg (Polynomial.C (c : ℚ)⁻¹ * ·) hmap
      _ = (Polynomial.X - 1) ^ s * (Polynomial.C (c : ℚ)⁻¹ *
            ((-1) ^ s * u.map (Int.castRingHom ℚ))) := by ring
  rcases dvd_of_pow_dvd_comp_pow hs h s hdvd_rat with ⟨u₀, hu₀⟩
  let u : Polynomial ℤ := (-1) ^ s * u₀
  have hu : h = (1 - Polynomial.X : Polynomial ℤ) ^ s * u := by
    rw [hu₀, show (Polynomial.X - 1 : Polynomial ℤ) ^ s = (-1) ^ s * (1 - Polynomial.X) ^ s by
      rw [show (Polynomial.X - 1 : Polynomial ℤ) = (-1) * (1 - Polynomial.X) by ring, mul_pow]]
    dsimp [u]
    ring
  have hu0 : u.IsRoot 0 := by
    have hh0 : h.eval 0 = 0 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero]
      dsimp [h]
      rw [Polynomial.finsetSum_coeff, sum_eq_single 0]
      · rw [Nat.mul_zero, hg_zero, Polynomial.C_0, zero_mul, Polynomial.coeff_zero]
      · intro j _ hj0
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right hj0.symm, mul_zero]
      · exact fun hnot => absurd (mem_range.mpr (Nat.zero_lt_succ _)) hnot
    rw [Polynomial.IsRoot]
    simpa only [hu, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_X, sub_zero, one_pow, one_mul] using hh0
  rcases Polynomial.dvd_iff_isRoot.mpr hu0 with ⟨f₀, hf₀⟩
  rw [map_zero, sub_zero] at hf₀
  refine ⟨f₀, ?_⟩
  rw [hg_eq_comp, hu, hf₀]
  simp only [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.one_comp,
    Polynomial.X_comp]
  ring

private theorem gleason_phi_natDegree {s : ℕ} (hs : 1 ≤ s) :
    (Polynomial.X ^ s * (1 - Polynomial.X ^ s) ^ s : Polynomial ℤ) ≠ 0 ∧
      (Polynomial.X ^ s * (1 - Polynomial.X ^ s) ^ s : Polynomial ℤ).natDegree = s + s * s := by
  have h1mXs : (1 - Polynomial.X ^ s : Polynomial ℤ) =
      Polynomial.C (-1) * (Polynomial.X ^ s - Polynomial.C 1) := by simp
  have hmon :
      (Polynomial.X ^ s * (Polynomial.X ^ s - Polynomial.C 1) ^ s : Polynomial ℤ).Monic :=
    (Polynomial.monic_X_pow s).mul ((Polynomial.monic_X_pow_sub_C 1 (by omega)).pow s)
  have hnd_mon :
      (Polynomial.X ^ s * (Polynomial.X ^ s - Polynomial.C 1) ^ s : Polynomial ℤ).natDegree =
        s + s * s := by
    rw [(Polynomial.monic_X_pow s).natDegree_mul
      ((Polynomial.monic_X_pow_sub_C 1 (by omega)).pow s), Polynomial.natDegree_X_pow,
      (Polynomial.monic_X_pow_sub_C 1 (by omega)).natDegree_pow,
      Polynomial.natDegree_X_pow_sub_C 1, mul_comm]
  have hφ_eq : (Polynomial.X ^ s * (1 - Polynomial.X ^ s) ^ s : Polynomial ℤ) =
      Polynomial.C ((-1 : ℤ) ^ s) *
        (Polynomial.X ^ s * (Polynomial.X ^ s - Polynomial.C 1) ^ s) := by
    rw [h1mXs, mul_pow, ← map_pow]
    ring
  have hc_ne : ((-1 : ℤ) ^ s) ≠ 0 := pow_ne_zero s (by decide)
  refine ⟨fun hz => ?_, by rw [hφ_eq, Polynomial.natDegree_C_mul hc_ne, hnd_mon]⟩
  have hc_top := congrArg (fun u => u.coeff (s + s * s)) hz
  rw [hφ_eq, Polynomial.coeff_C_mul, ← hnd_mon, ← Polynomial.leadingCoeff,
    hmon.leadingCoeff, mul_one, Polynomial.coeff_zero] at hc_top
  exact hc_ne hc_top

private theorem macwPoly_two_top_coeff_eq_eval_one {N s : ℕ} (heven_s : Even s)
    {g : Polynomial ℤ} (hg_deg : ∀ w > N, g.coeff w = 0)
    (hg_supp : ∀ w, g.coeff w ≠ 0 → s ∣ w) :
    (macwPoly 2 N g).coeff N = g.eval 1 := by
  unfold macwPoly
  rw [Polynomial.finsetSum_coeff]
  have h21 : (1 + Polynomial.C ((2 : ℤ) - 1) * Polynomial.X : Polynomial ℤ) =
      Polynomial.X + Polynomial.C 1 := by
    simp only [show (2 : ℤ) - 1 = 1 by decide, map_one, one_mul]
    ring
  have h1m : (1 - Polynomial.X : Polynomial ℤ) =
      Polynomial.C (-1) * (Polynomial.X - Polynomial.C 1) := by simp
  have hev : g.eval 1 = ∑ w ∈ range (N + 1), g.coeff w := by
    conv_lhs => rw [poly_eq_sum_range hg_deg]
    rw [poly_eval_sum]
    exact sum_congr rfl fun _ _ => by simp
  rw [hev]
  refine sum_congr rfl fun w hw => ?_
  have hw' : w ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hw)
  rw [mul_assoc, Polynomial.coeff_C_mul]
  by_cases hgw : g.coeff w = 0
  · simp only [hgw, zero_mul]
  · have hmon1 : ((Polynomial.X + Polynomial.C 1 : Polynomial ℤ) ^ (N - w)).Monic :=
      (Polynomial.monic_X_add_C 1).pow _
    have hmon2 : ((Polynomial.X - Polynomial.C 1 : Polynomial ℤ) ^ w).Monic :=
      (Polynomial.monic_X_sub_C 1).pow _
    have heven_w : Even w := even_iff_two_dvd.mpr
      (dvd_trans (even_iff_two_dvd.mp heven_s) (hg_supp w hgw))
    rw [h21, show (1 - Polynomial.X : Polynomial ℤ) ^ w = (Polynomial.X - Polynomial.C 1) ^ w by
      rw [h1m, mul_pow, ← map_pow, heven_w.neg_one_pow, map_one, one_mul]]
    have hprod_nd : (((Polynomial.X + Polynomial.C 1 : Polynomial ℤ) ^ (N - w) *
        (Polynomial.X - Polynomial.C 1) ^ w)).natDegree = N := by
      rw [hmon1.natDegree_mul hmon2, (Polynomial.monic_X_add_C 1).natDegree_pow,
        Polynomial.natDegree_X_add_C, (Polynomial.monic_X_sub_C 1).natDegree_pow,
        Polynomial.natDegree_X_sub_C, mul_one, mul_one, Nat.sub_add_cancel hw']
    have hlc : (((Polynomial.X + Polynomial.C 1 : Polynomial ℤ) ^ (N - w) *
        (Polynomial.X - Polynomial.C 1) ^ w)).coeff N = 1 := by
      have h := (hmon1.mul hmon2).leadingCoeff
      rwa [Polynomial.leadingCoeff, hprod_nd] at h
    rw [hlc, mul_one]

/-- Degree bound on the quotient `f` after factoring out `X^s (1 - X^s)^s` in Gleason's theorem. -/
private theorem gleason_quotient_deg_bound {q : ℤ} {d₀ r_step s eig m : ℕ} (hs : 1 ≤ s)
    (heig : 1 ≤ eig) (hm_pos : 1 ≤ m) {g f : Polynomial ℤ} (hf0 : f ≠ 0)
    (hg_fact : g = Polynomial.X ^ s * (1 - Polynomial.X ^ s) ^ s * f)
    (hg_deg : ∀ w > d₀ * m, g.coeff w = 0) (hg_supp : ∀ w, g.coeff w ≠ 0 → s ∣ w)
    (hg_macw : Polynomial.C ((eig ^ m : ℕ) : ℤ) * g = macwPoly q (d₀ * m) g)
    (h_gap : d₀ * r_step = s + s * s ∨
      (q = 2 ∧ Even s ∧ s ∣ d₀ ∧ s ≤ d₀ ∧ d₀ * r_step ≤ s + s * s + s)) :
    d₀ * r_step + f.natDegree ≤ d₀ * m := by
  have hφ_props := gleason_phi_natDegree hs
  have hg_nd : g.natDegree = (s + s * s) + f.natDegree := by
    rw [hg_fact, Polynomial.natDegree_mul hφ_props.left hf0, hφ_props.right]
  rcases h_gap with hgap_eq | ⟨hq2, heven_s, hsdvd, hs_le_d0, hgap_le⟩
  · have hg_le := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hg_deg
    omega
  · have hg_eval1 : g.eval 1 = 0 := by
      rw [hg_fact]
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_one, Polynomial.eval_X, one_pow, sub_self,
        zero_pow (by omega : s ≠ 0), mul_zero, zero_mul]
    have hg_top : g.coeff (d₀ * m) = 0 := by
      have htop := congrArg (fun u => u.coeff (d₀ * m)) hg_macw
      rw [hq2, Polynomial.coeff_C_mul,
        macwPoly_two_top_coeff_eq_eval_one heven_s hg_deg hg_supp, hg_eval1] at htop
      exact (mul_eq_zero.mp htop).resolve_left (Nat.cast_ne_zero.mpr (pow_ne_zero m (by omega)))
    have hg_le : g.natDegree ≤ d₀ * m - s :=
      Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun w hw => by
        by_cases hw_lt : w < d₀ * m
        · by_contra hne
          rcases hg_supp w hne with ⟨r₁, rfl⟩
          rcases dvd_mul_of_dvd_left hsdvd m with ⟨r₂, hr₂⟩
          rw [hr₂] at hw_lt hw
          have hr_lt : r₁ < r₂ := Nat.lt_of_mul_lt_mul_left hw_lt
          have hmul : s * (r₁ + 1) ≤ s * r₂ := Nat.mul_le_mul_left s hr_lt
          have hadd : s * (r₁ + 1) = s * r₁ + s := by ring
          omega
        · rcases eq_or_lt_of_le (Nat.not_lt.mp hw_lt) with rfl | hgt
          · exact hg_top
          · exact hg_deg w hgt
    have hsd0m : s ≤ d₀ * m := le_trans hs_le_d0 (Nat.le_mul_of_pos_right d₀ hm_pos)
    omega

private theorem macwPoly_sub_C_mul (q : ℤ) (N : ℕ) (a : ℤ) (p r : Polynomial ℤ) :
    macwPoly q N (p - Polynomial.C a * r) =
      macwPoly q N p - Polynomial.C a * macwPoly q N r := by
  unfold macwPoly
  rw [mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by
    simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, map_sub, map_mul]
    ring

private theorem gleason_exists_unified (q : ℤ) (d₀ r_step s eig : ℕ)
    (hd₀ : 1 ≤ d₀) (hs : 1 ≤ s) (heig : 1 ≤ eig)
    (ψ_poly : Polynomial ℤ)
    (hψ_deg : ∀ w > d₀, ψ_poly.coeff w = 0)
    (hψ_supp : ∀ w, ψ_poly.coeff w ≠ 0 → s ∣ w)
    (hψ_zero : ψ_poly.coeff 0 = 1)
    (hψ_macw : Polynomial.C (eig : ℤ) * ψ_poly = macwPoly q d₀ ψ_poly)
    (hφ_deg : s + s * s ≤ d₀ * r_step)
    (hφ_macw : Polynomial.C ((eig ^ r_step : ℕ) : ℤ) *
        (Polynomial.X ^ s * (1 - Polynomial.X ^ s) ^ s) =
      macwPoly q (d₀ * r_step) (Polynomial.X ^ s * (1 - Polynomial.X ^ s) ^ s))
    (h_gap : d₀ * r_step = s + s * s ∨
      (q = 2 ∧ Even s ∧ s ∣ d₀ ∧ s ≤ d₀ ∧ d₀ * r_step ≤ s + s * s + s)) :
    ∀ (m : ℕ) (p : Polynomial ℤ),
      (∀ w > d₀ * m, p.coeff w = 0) →
      (∀ w, p.coeff w ≠ 0 → s ∣ w) →
      Polynomial.C ((eig ^ m : ℕ) : ℤ) * p = macwPoly q (d₀ * m) p →
      (∃ P : MvPolynomial (Fin 2) ℤ,
        homog (d₀ * m) p =
          MvPolynomial.aeval
            ![homog d₀ ψ_poly,
              homog (d₀ * r_step) (Polynomial.X ^ s * (1 - Polynomial.X ^ s) ^ s)] P) ∧
      (m < r_step → p = Polynomial.C (p.coeff 0) * ψ_poly ^ m) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro p hp_deg hp_supp hp_macw
    rcases eq_or_ne m 0 with rfl | hm_ne
    · refine ⟨⟨MvPolynomial.C (p.coeff 0), ?_⟩, fun _ => ?_⟩
      · unfold homog
        simp only [Nat.mul_zero, Nat.zero_add, range_one, sum_singleton, Nat.sub_zero, pow_zero,
          mul_one, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
      · rw [pow_zero, mul_one]
        simpa only [Nat.mul_zero, Nat.zero_add, range_one, sum_singleton, pow_zero,
          mul_one] using poly_eq_sum_range hp_deg
    · have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero hm_ne
      let φ_poly : Polynomial ℤ := Polynomial.X ^ s * (1 - Polynomial.X ^ s) ^ s
      have hψm_deg : ∀ w > d₀ * m, (ψ_poly ^ m).coeff w = 0 := coeff_pow_gt hψ_deg m
      have hψm_macw := macwPoly_pow_eq q d₀ eig hψ_deg hψ_macw m
      let g : Polynomial ℤ := p - Polynomial.C (p.coeff 0) * ψ_poly ^ m
      have hg_deg (w : ℕ) (hw : w > d₀ * m) : g.coeff w = 0 := by
        simp only [g, Polynomial.coeff_sub, Polynomial.coeff_C_mul, hp_deg w hw,
          hψm_deg w hw, mul_zero, sub_zero]
      have hg_supp (w : ℕ) (hw : g.coeff w ≠ 0) : s ∣ w := by
        simp only [g, Polynomial.coeff_sub, Polynomial.coeff_C_mul] at hw
        by_cases hw1 : p.coeff w ≠ 0
        · exact hp_supp w hw1
        · rw [not_not.mp hw1, zero_sub, neg_ne_zero] at hw
          exact coeff_pow_supp_dvd hψ_supp m w (right_ne_zero_of_mul hw)
      have hg_zero : g.coeff 0 = 0 := by
        have hψm0 : (ψ_poly ^ m).coeff 0 = 1 := by
          rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow,
            ← Polynomial.coeff_zero_eq_eval_zero, hψ_zero, one_pow]
        simp only [g, Polynomial.coeff_sub, Polynomial.coeff_C_mul, hψm0, mul_one, sub_self]
      have hg_macw : Polynomial.C ((eig ^ m : ℕ) : ℤ) * g = macwPoly q (d₀ * m) g := by
        dsimp only [g]
        rw [macwPoly_sub_C_mul, ← hp_macw, ← hψm_macw]
        ring
      obtain ⟨f₀, hg_fact⟩ := gleason_factor_phi hs (Nat.one_le_pow m eig heig) hg_deg hg_supp
        hg_zero hg_macw
      let f : Polynomial ℤ := f₀.comp (Polynomial.X ^ s)
      by_cases hf0 : f = 0
      · rw [show f₀.comp (Polynomial.X ^ s) = 0 from hf0, mul_zero] at hg_fact
        have hp_eq : p = Polynomial.C (p.coeff 0) * ψ_poly ^ m := sub_eq_zero.mp hg_fact
        refine ⟨⟨MvPolynomial.C (p.coeff 0) * MvPolynomial.X 0 ^ m, ?_⟩, fun _ => hp_eq⟩
        conv_lhs => rw [hp_eq]
        rw [homog_C_mul, homog_pow hψ_deg m]
        simp only [map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
          Matrix.cons_val_zero, MvPolynomial.algebraMap_eq]
      · have hφ_props := gleason_phi_natDegree hs
        have hdf_bound : d₀ * r_step + f.natDegree ≤ d₀ * m :=
          gleason_quotient_deg_bound hs heig hm_pos hf0 hg_fact hg_deg hg_supp hg_macw h_gap
        have hr_le_m : r_step ≤ m := Nat.le_of_mul_le_mul_left (by omega) hd₀
        have hr_pos : 1 ≤ r_step := by nlinarith
        have hf_deg : ∀ w > d₀ * (m - r_step), f.coeff w = 0 :=
          Polynomial.natDegree_le_iff_coeff_eq_zero.mp (by rw [Nat.mul_sub_left_distrib]; omega)
        have hf_supp (w : ℕ) (hw : f.coeff w ≠ 0) : s ∣ w := by
          rw [coeff_comp_X_pow f₀ hs w] at hw
          split_ifs at hw with hsw
          · exact hsw
          · exact absurd rfl hw
        have hφ_deg' : ∀ w > d₀ * r_step, φ_poly.coeff w = 0 :=
          Polynomial.natDegree_le_iff_coeff_eq_zero.mp (hφ_props.right ▸ hφ_deg)
        have hdm : d₀ * m = d₀ * r_step + d₀ * (m - r_step) := by
          rw [← Nat.mul_add, Nat.add_sub_of_le hr_le_m]
        have hf_macw : Polynomial.C ((eig ^ (m - r_step) : ℕ) : ℤ) * f =
            macwPoly q (d₀ * (m - r_step)) f := by
          have hm1 : Polynomial.C ((eig ^ m : ℕ) : ℤ) * (φ_poly * f) =
              macwPoly q (d₀ * r_step + d₀ * (m - r_step)) (φ_poly * f) := by
            rwa [← hdm, ← hg_fact]
          rw [macwPoly_mul q hφ_deg' hf_deg, ← hφ_macw,
            show Polynomial.C ((eig ^ m : ℕ) : ℤ) =
              Polynomial.C ((eig ^ r_step : ℕ) : ℤ) *
                Polynomial.C ((eig ^ (m - r_step) : ℕ) : ℤ) by
              rw [← map_mul, ← Nat.cast_mul, ← pow_add, Nat.add_sub_of_le hr_le_m]] at hm1
          have hne_eig : (Polynomial.C ((eig ^ r_step : ℕ) : ℤ) : Polynomial ℤ) ≠ 0 :=
            Polynomial.C_ne_zero.mpr (Nat.cast_ne_zero.mpr (pow_ne_zero r_step (by omega)))
          refine mul_left_cancel₀ (mul_ne_zero hne_eig hφ_props.left) ?_
          calc Polynomial.C ((eig ^ r_step : ℕ) : ℤ) * φ_poly *
                  (Polynomial.C ((eig ^ (m - r_step) : ℕ) : ℤ) * f)
              = Polynomial.C ((eig ^ r_step : ℕ) : ℤ) *
                  Polynomial.C ((eig ^ (m - r_step) : ℕ) : ℤ) * (φ_poly * f) := by ring
            _ = Polynomial.C ((eig ^ r_step : ℕ) : ℤ) * φ_poly *
                  macwPoly q (d₀ * (m - r_step)) f := hm1
        rcases (ih (m - r_step) (Nat.sub_lt hm_pos hr_pos) f hf_deg hf_supp hf_macw).left with
          ⟨P₀, hP₀⟩
        refine ⟨⟨MvPolynomial.C (p.coeff 0) * MvPolynomial.X 0 ^ m +
          MvPolynomial.X 1 * P₀, ?_⟩, fun hlt => absurd hlt (not_lt_of_ge hr_le_m)⟩
        conv_lhs => rw [show p = Polynomial.C (p.coeff 0) * ψ_poly ^ m + φ_poly * f from
          eq_add_of_sub_eq' hg_fact]
        rw [homog_add, homog_C_mul, homog_pow hψ_deg m]
        conv_lhs => rhs; rw [hdm, homog_mul hφ_deg' hf_deg, hP₀]
        simp only [map_add, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
          Matrix.cons_val_zero, Matrix.cons_val_one, MvPolynomial.algebraMap_eq]
        rfl

private theorem evST_aeval_expand {d_ψ d_φ s : ℕ} (ψ φ : MvPolynomial (Fin 2) ℤ)
    (ψ_T g_T : Polynomial ℚ) (Δ : MvPolynomial (Fin 2) ℚ)
    (hψ_ev : MvPolynomial.aeval (R := ℚ)
        (![Polynomial.X, Polynomial.C Polynomial.X * Polynomial.X] :
          Fin 2 → Polynomial (Polynomial ℚ))
        (MvPolynomial.map (Int.castRingHom ℚ) ψ) =
      Polynomial.C ψ_T * Polynomial.X ^ d_ψ)
    (hφ_ev : MvPolynomial.aeval (R := ℚ)
        (![Polynomial.X, Polynomial.C Polynomial.X * Polynomial.X] :
          Fin 2 → Polynomial (Polynomial ℚ))
        (MvPolynomial.map (Int.castRingHom ℚ) φ) =
      Polynomial.C (Polynomial.X ^ s * g_T) * Polynomial.X ^ d_φ) :
    MvPolynomial.aeval (R := ℚ)
        (![Polynomial.X, Polynomial.C Polynomial.X * Polynomial.X] :
          Fin 2 → Polynomial (Polynomial ℚ))
        (MvPolynomial.aeval
          ![MvPolynomial.map (Int.castRingHom ℚ) ψ, MvPolynomial.map (Int.castRingHom ℚ) φ] Δ) =
      ∑ m ∈ Δ.support,
        Polynomial.C (Polynomial.C (Δ.coeff m) * ψ_T ^ m 0 *
          (Polynomial.X ^ s * g_T) ^ m 1) * Polynomial.X ^ (d_ψ * m 0 + d_φ * m 1) := by
  classical
  conv_lhs => rw [MvPolynomial.as_sum Δ]; simp only [map_sum]
  refine sum_congr rfl fun m _ => ?_
  conv_lhs =>
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_two]
    simp only [map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, MvPolynomial.algebraMap_eq]
  have hc_ev : (algebraMap ℚ (Polynomial (Polynomial ℚ))) (Δ.coeff m) =
      Polynomial.C (Polynomial.C (Δ.coeff m)) := rfl
  rw [hc_ev, hψ_ev, hφ_ev, pow_add]
  simp only [map_mul, map_pow, pow_mul]
  ring

private theorem gleason_aeval_rat_injective (d_ψ d_φ s : ℕ) (hd_ψ : 1 ≤ d_ψ) (hs : 1 ≤ s)
    (ψ φ : MvPolynomial (Fin 2) ℤ)
    (ψ_T g_T : Polynomial ℚ)
    (hψ_zero : ψ_T.coeff 0 = 1) (hg_zero : g_T.coeff 0 = 1)
    (hψ_ev : MvPolynomial.aeval (R := ℚ)
        (![Polynomial.X, Polynomial.C Polynomial.X * Polynomial.X] :
          Fin 2 → Polynomial (Polynomial ℚ))
        (MvPolynomial.map (Int.castRingHom ℚ) ψ) =
      Polynomial.C ψ_T * Polynomial.X ^ d_ψ)
    (hφ_ev : MvPolynomial.aeval (R := ℚ)
        (![Polynomial.X, Polynomial.C Polynomial.X * Polynomial.X] :
          Fin 2 → Polynomial (Polynomial ℚ))
        (MvPolynomial.map (Int.castRingHom ℚ) φ) =
      Polynomial.C (Polynomial.X ^ s * g_T) * Polynomial.X ^ d_φ) :
    Function.Injective
      (MvPolynomial.aeval (R := ℚ)
        ![MvPolynomial.map (Int.castRingHom ℚ) ψ,
          MvPolynomial.map (Int.castRingHom ℚ) φ]) := by
  classical
  intro Q₁ Q₂ hQ
  by_contra hne
  let Δ : MvPolynomial (Fin 2) ℚ := Q₁ - Q₂
  have hΔ_aeval : MvPolynomial.aeval
      ![MvPolynomial.map (Int.castRingHom ℚ) ψ, MvPolynomial.map (Int.castRingHom ℚ) φ] Δ = 0 := by
    simp only [Δ, map_sub, hQ, sub_self]
  let evST : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] Polynomial (Polynomial ℚ) :=
    MvPolynomial.aeval ![Polynomial.X, Polynomial.C Polynomial.X * Polynomial.X]
  have hev0 : evST (MvPolynomial.aeval
      ![MvPolynomial.map (Int.castRingHom ℚ) ψ, MvPolynomial.map (Int.castRingHom ℚ) φ] Δ) = 0 := by
    rw [hΔ_aeval, map_zero]
  rcases MvPolynomial.support_nonempty.mpr (sub_ne_zero.mpr hne) with ⟨m₀, hm₀⟩
  let D : ℕ := d_ψ * m₀ 0 + d_φ * m₀ 1
  let S_D := Δ.support.filter fun m => d_ψ * m 0 + d_φ * m 1 = D
  rcases S_D.exists_min_image (fun m => m 1) ⟨m₀, mem_filter.mpr ⟨hm₀, rfl⟩⟩ with
    ⟨m_min, hm_min_SD, hm_min_le⟩
  rw [evST_aeval_expand ψ φ ψ_T g_T Δ hψ_ev hφ_ev] at hev0
  have hcoeffD := congrArg (fun P => P.coeff D) hev0
  rw [Polynomial.coeff_zero, Polynomial.finsetSum_coeff] at hcoeffD
  have hcoeffD' :
      (∑ m ∈ S_D,
        Polynomial.C (Δ.coeff m) * ψ_T ^ m 0 * (Polynomial.X ^ s * g_T) ^ m 1) = 0 := by
    rw [← hcoeffD, sum_filter]
    refine sum_congr rfl fun m _ => ?_
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs with h1 h2 h3
    · rw [mul_one]
    · exact absurd h1.symm h2
    · exact absurd h3.symm h1
    · rw [mul_zero]
  have hcoeff_sb := congrArg (fun p => p.coeff (s * m_min 1)) hcoeffD'
  rw [Polynomial.coeff_zero, Polynomial.finsetSum_coeff, sum_eq_single m_min] at hcoeff_sb
  · have hrew : Polynomial.C (Δ.coeff m_min) * ψ_T ^ m_min 0 * (Polynomial.X ^ s * g_T) ^ m_min 1 =
        Polynomial.X ^ (s * m_min 1) *
          (Polynomial.C (Δ.coeff m_min) * (ψ_T ^ m_min 0 * g_T ^ m_min 1)) := by
      rw [mul_pow, ← pow_mul]
      ring
    rw [hrew, Polynomial.coeff_X_pow_mul'] at hcoeff_sb
    simp only [le_refl, ↓reduceIte, Nat.sub_self, Polynomial.coeff_C_mul] at hcoeff_sb
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_pow, ← Polynomial.coeff_zero_eq_eval_zero,
      ← Polynomial.coeff_zero_eq_eval_zero, hψ_zero, hg_zero, one_pow, one_pow,
      mul_one, mul_one] at hcoeff_sb
    exact (MvPolynomial.mem_support_iff.mp (mem_filter.mp hm_min_SD).left) hcoeff_sb
  · intro m hm_SD hm_ne
    have hle : m_min 1 ≤ m 1 := hm_min_le m hm_SD
    have hlt : m_min 1 < m 1 := by
      refine lt_of_le_of_ne hle fun heq1 => hm_ne ?_
      have hD1 := (mem_filter.mp hm_min_SD).right
      have hD2 := (mem_filter.mp hm_SD).right
      rw [heq1] at hD1
      have hm0_eq : m_min 0 = m 0 := by
        have : d_ψ * m_min 0 = d_ψ * m 0 := by omega
        exact Nat.eq_of_mul_eq_mul_left hd_ψ this
      refine Finsupp.ext (Fin.forall_fin_two.mpr ⟨hm0_eq.symm, heq1.symm⟩)
    have hslt : s * m_min 1 < s * m 1 := Nat.mul_lt_mul_of_pos_left hlt hs
    have hrew :
        Polynomial.C (Δ.coeff m) * ψ_T ^ m 0 * (Polynomial.X ^ s * g_T) ^ m 1 =
          Polynomial.X ^ (s * m 1) *
            (Polynomial.C (Δ.coeff m) * ψ_T ^ m 0 * g_T ^ m 1) := by
      rw [mul_pow, ← pow_mul]
      ring
    have hnle : ¬ s * m 1 ≤ s * m_min 1 := not_le_of_gt hslt
    rw [hrew, Polynomial.coeff_X_pow_mul']
    simp only [hnle, ↓reduceIte]
  · intro hnot
    exact absurd hm_min_SD hnot

private theorem gleason_existsUnique_from_exists
    {W ψ φ : MvPolynomial (Fin 2) ℤ}
    (hex : ∃ P : MvPolynomial (Fin 2) ℤ, W = MvPolynomial.aeval ![ψ, φ] P)
    (hinj : Function.Injective
      (MvPolynomial.aeval (R := ℚ)
        ![MvPolynomial.map (Int.castRingHom ℚ) ψ,
          MvPolynomial.map (Int.castRingHom ℚ) φ])) :
    (∃! P : MvPolynomial (Fin 2) ℤ, W = MvPolynomial.aeval ![ψ, φ] P) ∧
    (∃! Q : MvPolynomial (Fin 2) ℚ,
      MvPolynomial.map (Int.castRingHom ℚ) W =
        MvPolynomial.aeval
          ![MvPolynomial.map (Int.castRingHom ℚ) ψ,
            MvPolynomial.map (Int.castRingHom ℚ) φ] Q) := by
  rcases hex with ⟨P, hP⟩
  have hmap_aeval : ∀ R : MvPolynomial (Fin 2) ℤ,
      MvPolynomial.map (Int.castRingHom ℚ) (MvPolynomial.aeval ![ψ, φ] R) =
        MvPolynomial.aeval
          ![MvPolynomial.map (Int.castRingHom ℚ) ψ,
            MvPolynomial.map (Int.castRingHom ℚ) φ]
          (MvPolynomial.map (Int.castRingHom ℚ) R) := by
    intro R
    induction R using MvPolynomial.induction_on with
    | C a =>
        simp only [MvPolynomial.algebraMap_eq, MvPolynomial.aeval_C, MvPolynomial.map_C]
    | add p q hp hq =>
        simp only [map_add, hp, hq]
    | mul_X p i hp =>
        revert i
        refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
        · simp only [map_mul, hp, MvPolynomial.map_X, MvPolynomial.aeval_X, Matrix.cons_val_zero]
        · simp only [map_mul, hp, MvPolynomial.map_X, MvPolynomial.aeval_X, Matrix.cons_val_one]
          rfl
  refine ⟨⟨P, hP, fun P' hP' => ?_⟩,
    ⟨MvPolynomial.map (Int.castRingHom ℚ) P, ?_, fun Q' hQ' => ?_⟩⟩
  · refine MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective (hinj ?_)
    rw [← hmap_aeval, ← hmap_aeval, ← hP', ← hP]
  · rw [hP, hmap_aeval]
  · refine hinj ?_
    rw [← hQ', hP, hmap_aeval]

/-! ### Concrete generator lemmas and Gleason Type I, II, III -/

private theorem deg_one_sub_X_pow {s : ℕ} (i : ℕ) (hi : i > s) :
    (1 - Polynomial.X ^ s : Polynomial ℤ).coeff i = 0 := by
  rw [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X_pow]
  split_ifs <;> omega

private theorem homog_one_sub_X_pow {s : ℕ} :
    homog s (1 - Polynomial.X ^ s) = MvPolynomial.X 0 ^ s - MvPolynomial.X 1 ^ s := by
  have h1 : (1 : Polynomial ℤ) = Polynomial.X ^ 0 := by simp
  rw [h1, homog_sub, homog_X_pow (Nat.zero_le s), homog_X_pow (le_refl s)]
  simp only [Nat.sub_zero, pow_zero, mul_one, Nat.sub_self, one_mul]

private theorem homog_phi_gen {d_φ s : ℕ} (hd : s + s * s ≤ d_φ) :
    homog d_φ (Polynomial.X ^ s * (1 - Polynomial.X ^ s) ^ s) =
      MvPolynomial.X 0 ^ (d_φ - (s + s * s)) * MvPolynomial.X 1 ^ s *
        (MvPolynomial.X 0 ^ s - MvPolynomial.X 1 ^ s) ^ s := by
  have hsplit : d_φ = (d_φ - s * s) + s * s := by omega
  have hxs : ∀ i > d_φ - s * s, (Polynomial.X ^ s : Polynomial ℤ).coeff i = 0 := by
    intro i hi
    rw [Polynomial.coeff_X_pow]
    split_ifs <;> omega
  conv_lhs => rw [hsplit]
  rw [homog_mul hxs (coeff_pow_gt deg_one_sub_X_pow s),
    homog_X_pow (by omega), homog_pow deg_one_sub_X_pow s, homog_one_sub_X_pow]
  have hsub : d_φ - s * s - s = d_φ - (s + s * s) := by omega
  rw [hsub]

private theorem macwPoly_of_bivariate (q eig : ℤ) (N : ℕ) {p : Polynomial ℤ}
    (hp : ∀ i > N, p.coeff i = 0)
    (hbiv : MvPolynomial.C eig * homog N p = macwSubst q (homog N p)) :
    Polynomial.C eig * p = macwPoly q N p := by
  have hL : ∀ i > N, (Polynomial.C eig * p).coeff i = 0 := by
    intro i hi
    rw [Polynomial.coeff_C_mul, hp i hi, mul_zero]
  rw [← dehom_homog hL, homog_C_mul, hbiv, macwSubst_homog,
    dehom_homog (coeff_macwPoly_gt q N p)]

/-- Gleason's theorem for Type I binary self-dual codes (Gleason 1970/1971): `2 ∣ n`, every
codeword has even weight, and `homWeightEnum C` has a unique polynomial expression in
`(gleasonPsi2, gleasonPhi8)` over both `ℤ` and `ℚ`. -/
theorem gleason_typeI {n : ℕ} (C : Submodule (ZMod 2) (Fin n → ZMod 2)) [DecidablePred (· ∈ C)]
    (hC : IsSelfDualCode C) :
    2 ∣ n ∧ (∀ c ∈ C, Even (vecHammingWeight c)) ∧
    (∃! P : MvPolynomial (Fin 2) ℤ,
      homWeightEnum C = MvPolynomial.aeval ![gleasonPsi2, gleasonPhi8] P) ∧
    (∃! Q : MvPolynomial (Fin 2) ℚ,
      MvPolynomial.map (Int.castRingHom ℚ) (homWeightEnum C) =
        MvPolynomial.aeval
          ![MvPolynomial.map (Int.castRingHom ℚ) gleasonPsi2,
            MvPolynomial.map (Int.castRingHom ℚ) gleasonPhi8] Q) := by
  set m := Module.finrank (ZMod 2) C
  have hn : 2 * m = n := finrank_selfDual_two_mul C hC
  have heven : ∀ c ∈ C, Even (vecHammingWeight c) :=
    fun c hc => even_weight_of_selfDual_zmod2 C hC hc
  refine ⟨⟨m, hn.symm⟩, heven, ?_⟩
  let psi2P : Polynomial ℤ := 1 + Polynomial.X ^ 2
  have hpsi2_deg : ∀ w > 2, psi2P.coeff w = 0 := by
    intro w hw
    change (1 + Polynomial.X ^ 2 : Polynomial ℤ).coeff w = 0
    rw [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X_pow]
    split_ifs <;> omega
  have hpsi2_hom : homog 2 psi2P = gleasonPsi2 := by
    have h1 : psi2P = Polynomial.X ^ 0 + Polynomial.X ^ 2 := by dsimp [psi2P]; simp
    rw [h1, homog_add, homog_X_pow (by decide), homog_X_pow (by decide)]
    unfold gleasonPsi2
    simp only [Nat.sub_zero, pow_zero, mul_one, Nat.sub_self, one_mul]
  have hphi8_hom :
      homog (2 * 4) (Polynomial.X ^ 2 * (1 - Polynomial.X ^ 2) ^ 2) = gleasonPhi8 := by
    rw [homog_phi_gen (by decide)]
    rfl
  have hpsi2_macw : Polynomial.C (2 : ℤ) * psi2P = macwPoly 2 2 psi2P := by
    refine macwPoly_of_bivariate 2 2 2 hpsi2_deg ?_
    rw [hpsi2_hom]
    unfold gleasonPsi2 macwSubst
    simp only [map_add, map_pow, map_sub, map_ofNat, map_one, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hphi8_deg : ∀ w > 8,
      (Polynomial.X ^ 2 * (1 - Polynomial.X ^ 2) ^ 2 : Polynomial ℤ).coeff w = 0 := by
    intro w hw
    refine coeff_mul_gt (N₁ := 2) (N₂ := 4)
      (fun i hi => by rw [Polynomial.coeff_X_pow]; split_ifs <;> omega)
      (coeff_pow_gt (deg_one_sub_X_pow (s := 2)) 2) w (by omega)
  have hphi8_macw : Polynomial.C ((2 ^ 4 : ℕ) : ℤ) *
      (Polynomial.X ^ 2 * (1 - Polynomial.X ^ 2) ^ 2) =
      macwPoly 2 (2 * 4) (Polynomial.X ^ 2 * (1 - Polynomial.X ^ 2) ^ 2) := by
    refine macwPoly_of_bivariate 2 ((2 ^ 4 : ℕ) : ℤ) 8 hphi8_deg ?_
    rw [hphi8_hom]
    unfold gleasonPhi8 macwSubst
    have hc16 : (MvPolynomial.C ((2 ^ 4 : ℕ) : ℤ) : MvPolynomial (Fin 2) ℤ) = 16 := by norm_num
    rw [hc16]
    simp only [map_mul, map_pow, map_sub, map_ofNat, map_one, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hpoly := (selfDual_macwPoly C hC).left
  have hcard2 : (Fintype.card (ZMod 2) : ℤ) = 2 := by decide
  rw [hcard2, ZMod.card 2] at hpoly
  have hex_raw := (gleason_exists_unified 2 2 4 2 2 (by decide) (by decide) (by decide)
    psi2P hpsi2_deg
    (fun w hw => by
      by_cases hw2 : w = 0 ∨ w = 2
      · rcases hw2 with rfl | rfl <;> decide
      · change (1 + Polynomial.X ^ 2 : Polynomial ℤ).coeff w ≠ 0 at hw
        rw [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X_pow] at hw
        split_ifs at hw <;> omega)
    (by rw [Polynomial.coeff_zero_eq_eval_zero]; simp [psi2P])
    hpsi2_macw (by decide) hphi8_macw
    (Or.inr ⟨rfl, even_two, dvd_refl 2, le_refl 2, by decide⟩)
    m (weightPoly C)
    (fun w hw => coeff_weightPoly_gt C w (by omega))
    (fun w hw => dvd_of_coeff_weightPoly_ne_zero C
      (fun c hc => even_iff_two_dvd.mp (heven c hc)) hw)
    (hn.symm ▸ hpoly)).left
  rw [hpsi2_hom, hphi8_hom, hn, ← homWeightEnum_eq_homog] at hex_raw
  refine gleason_existsUnique_from_exists hex_raw
    (gleason_aeval_rat_injective 2 8 2 (by decide) (by decide) gleasonPsi2 gleasonPhi8
      (1 + Polynomial.X ^ 2) ((1 - Polynomial.X ^ 2) ^ 2)
      (by rw [Polynomial.coeff_zero_eq_eval_zero]; simp)
      (by rw [Polynomial.coeff_zero_eq_eval_zero]; simp)
      ?_ ?_)
  · unfold gleasonPsi2
    simp only [map_add, map_pow, MvPolynomial.map_X, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Polynomial.C_1]
    ring
  · unfold gleasonPhi8
    simp only [map_mul, map_pow, map_sub, MvPolynomial.map_X, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Polynomial.C_1]
    ring

private noncomputable def psi8P : Polynomial ℤ :=
  1 + Polynomial.C 14 * Polynomial.X ^ 4 + Polynomial.X ^ 8

private theorem psi8P_deg : ∀ w > 8, psi8P.coeff w = 0 := by
  intro w hw
  change (1 + Polynomial.C 14 * Polynomial.X ^ 4 +
      Polynomial.X ^ 8 : Polynomial ℤ).coeff w = 0
  rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_one,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X_pow]
  split_ifs <;> omega

private theorem psi8P_hom : homog 8 psi8P = gleasonPsi8 := by
  have h1 :
      psi8P = Polynomial.X ^ 0 + Polynomial.C 14 * Polynomial.X ^ 4 + Polynomial.X ^ 8 := by
    unfold psi8P; simp
  rw [h1, homog_add, homog_add, homog_C_mul, homog_X_pow (by decide), homog_X_pow (by decide),
    homog_X_pow (by decide)]
  unfold gleasonPsi8
  simp only [Nat.sub_zero, pow_zero, mul_one, Nat.sub_self, one_mul]
  ring

private theorem typeII_gleason_step (m : ℕ) (C : Submodule (ZMod 2) (Fin (8 * m) → ZMod 2))
    [DecidablePred (· ∈ C)] (hC : IsTypeIICode C) :
    (∃ P : MvPolynomial (Fin 2) ℤ,
      homWeightEnum C = MvPolynomial.aeval ![gleasonPsi8, gleasonPhi24] P) ∧
    (m < 3 → weightPoly C = Polynomial.C ((weightPoly C).coeff 0) * psi8P ^ m) := by
  have hfin : Module.finrank (ZMod 2) C = 4 * m := by
    have := finrank_selfDual_two_mul C hC.left
    omega
  have hphi24_hom : homog (8 * 3) (Polynomial.X ^ 4 * (1 - Polynomial.X ^ 4) ^ 4) =
      gleasonPhi24 := homog_phi_gen (by decide)
  have hpsi8_macw : Polynomial.C (16 : ℤ) * psi8P = macwPoly 2 8 psi8P := by
    refine macwPoly_of_bivariate 2 16 8 psi8P_deg ?_
    rw [psi8P_hom]
    unfold gleasonPsi8 macwSubst
    simp only [map_add, map_mul, map_pow, map_sub, map_ofNat, map_one, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hphi24_deg : ∀ w > 24,
      (Polynomial.X ^ 4 * (1 - Polynomial.X ^ 4) ^ 4 : Polynomial ℤ).coeff w = 0 := by
    intro w hw
    refine coeff_mul_gt (N₁ := 4) (N₂ := 16)
      (fun i hi => by rw [Polynomial.coeff_X_pow]; split_ifs <;> omega)
      (coeff_pow_gt (deg_one_sub_X_pow (s := 4)) 4) w (by omega)
  have hphi24_macw : Polynomial.C ((16 ^ 3 : ℕ) : ℤ) *
      (Polynomial.X ^ 4 * (1 - Polynomial.X ^ 4) ^ 4) =
      macwPoly 2 (8 * 3) (Polynomial.X ^ 4 * (1 - Polynomial.X ^ 4) ^ 4) := by
    refine macwPoly_of_bivariate 2 ((16 ^ 3 : ℕ) : ℤ) 24 hphi24_deg ?_
    rw [hphi24_hom]
    unfold gleasonPhi24 macwSubst
    simp only [map_mul, map_pow, map_sub, map_ofNat, map_one, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have hc4096 : (MvPolynomial.C ((16 ^ 3 : ℕ) : ℤ) : MvPolynomial (Fin 2) ℤ) = 8 ^ 4 := by
      norm_num
    have h21 : ((2 : MvPolynomial (Fin 2) ℤ) - 1) = 1 := by norm_num
    rw [hc4096, h21, one_mul]
    set X := (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ)
    set Y := (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ)
    have hf1 : (X + Y) ^ 4 - (X - Y) ^ 4 = 8 * X * Y * (X ^ 2 + Y ^ 2) := by ring
    have hf2 : (X + Y) * (X - Y) * (X ^ 2 + Y ^ 2) = X ^ 4 - Y ^ 4 := by ring
    rw [hf1]
    calc 8 ^ 4 * (X ^ 4 * Y ^ 4 * (X ^ 4 - Y ^ 4) ^ 4)
        = (8 * X * Y) ^ 4 * ((X + Y) * (X - Y) * (X ^ 2 + Y ^ 2)) ^ 4 := by
          have h8XY : (8 * X * Y) ^ 4 = 8 ^ 4 * (X ^ 4 * Y ^ 4) := by ring
          rw [hf2, h8XY]
          simp only [mul_assoc]
      _ = (X + Y) ^ 4 * (X - Y) ^ 4 * (8 * X * Y * (X ^ 2 + Y ^ 2)) ^ 4 := by
          rw [← mul_pow (X + Y) (X - Y), ← mul_pow, ← mul_pow]
          congr 1
          ring
  have hpoly := (selfDual_macwPoly C hC.left).left
  have hcard2 : (Fintype.card (ZMod 2) : ℤ) = 2 := by decide
  rw [hcard2, ZMod.card 2, hfin] at hpoly
  have hpow16 : (2 ^ (4 * m) : ℕ) = 16 ^ m := by rw [pow_mul]; norm_num
  rw [hpow16] at hpoly
  have ⟨hex_raw, hsmall⟩ := gleason_exists_unified 2 8 3 4 16 (by decide) (by decide) (by decide)
    psi8P psi8P_deg
    (fun w hw => by
      by_cases hw4 : w = 0 ∨ w = 4 ∨ w = 8
      · rcases hw4 with rfl | rfl | rfl <;> decide
      · change (1 + Polynomial.C 14 * Polynomial.X ^ 4 + Polynomial.X ^ 8 :
            Polynomial ℤ).coeff w ≠ 0 at hw
        rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_one,
          Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X_pow] at hw
        split_ifs at hw <;> omega)
    (by rw [Polynomial.coeff_zero_eq_eval_zero]; unfold psi8P; simp)
    hpsi8_macw (by decide) hphi24_macw
    (Or.inr ⟨rfl, ⟨2, rfl⟩, ⟨2, rfl⟩, by decide, by decide⟩)
    m (weightPoly C)
    (coeff_weightPoly_gt C)
    (fun _ hw => dvd_of_coeff_weightPoly_ne_zero C hC.right hw)
    hpoly
  rw [psi8P_hom, hphi24_hom, ← homWeightEnum_eq_homog] at hex_raw
  exact ⟨hex_raw, hsmall⟩

/-- Gleason's theorem for Type II doubly-even binary self-dual codes (Gleason 1970/1971):
`8 ∣ n`, and `homWeightEnum C` has a unique polynomial expression in
`(gleasonPsi8, gleasonPhi24)` over both `ℤ` and `ℚ`. -/
theorem gleason_typeII {n : ℕ} (C : Submodule (ZMod 2) (Fin n → ZMod 2)) [DecidablePred (· ∈ C)]
    (hC : IsTypeIICode C) :
    8 ∣ n ∧
    (∃! P : MvPolynomial (Fin 2) ℤ,
      homWeightEnum C = MvPolynomial.aeval ![gleasonPsi8, gleasonPhi24] P) ∧
    (∃! Q : MvPolynomial (Fin 2) ℚ,
      MvPolynomial.map (Int.castRingHom ℚ) (homWeightEnum C) =
        MvPolynomial.aeval
          ![MvPolynomial.map (Int.castRingHom ℚ) gleasonPsi8,
            MvPolynomial.map (Int.castRingHom ℚ) gleasonPhi24] Q) := by
  have h8 : 8 ∣ n := eight_dvd_of_typeII C hC
  refine ⟨h8, ?_⟩
  rcases h8 with ⟨m, rfl⟩
  have hex_raw := (typeII_gleason_step m C hC).left
  refine gleason_existsUnique_from_exists hex_raw
    (gleason_aeval_rat_injective 8 24 4 (by decide) (by decide) gleasonPsi8 gleasonPhi24
      (1 + Polynomial.C 14 * Polynomial.X ^ 4 + Polynomial.X ^ 8)
      ((1 - Polynomial.X ^ 4) ^ 4)
      (by rw [Polynomial.coeff_zero_eq_eval_zero]; simp)
      (by rw [Polynomial.coeff_zero_eq_eval_zero]; simp)
      ?_ ?_)
  · unfold gleasonPsi8
    simp only [map_add, map_mul, map_pow, MvPolynomial.map_C, Int.coe_castRingHom,
      Int.cast_ofNat, MvPolynomial.map_X, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Polynomial.C_1, Polynomial.C_ofNat]
    have h14 : (algebraMap ℚ (Polynomial (Polynomial ℚ)) 14) = 14 := map_ofNat _ 14
    rw [h14]
    ring
  · unfold gleasonPhi24
    simp only [map_mul, map_pow, map_sub, MvPolynomial.map_X, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Polynomial.C_1]
    ring

private noncomputable def psi4P : Polynomial ℤ :=
  1 + Polynomial.C 8 * Polynomial.X ^ 3

private theorem psi4P_deg : ∀ w > 4, psi4P.coeff w = 0 := by
  intro w hw
  change (1 + Polynomial.C 8 * Polynomial.X ^ 3 : Polynomial ℤ).coeff w = 0
  rw [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  split_ifs <;> omega

private theorem psi4P_hom : homog 4 psi4P = gleasonPsi4 := by
  have h1 : psi4P = Polynomial.X ^ 0 + Polynomial.C 8 * Polynomial.X ^ 3 := by
    unfold psi4P; simp
  rw [h1, homog_add, homog_C_mul, homog_X_pow (by decide), homog_X_pow (by decide)]
  unfold gleasonPsi4
  simp only [Nat.sub_zero, pow_zero, mul_one]
  ring

private theorem typeIII_gleason_step (m : ℕ) (C : Submodule (ZMod 3) (Fin (4 * m) → ZMod 3))
    [DecidablePred (· ∈ C)] (hC : IsSelfDualCode C) :
    (∃ P : MvPolynomial (Fin 2) ℤ,
      homWeightEnum C = MvPolynomial.aeval ![gleasonPsi4, gleasonPhi12] P) ∧
    (m < 3 → weightPoly C = Polynomial.C ((weightPoly C).coeff 0) * psi4P ^ m) := by
  have hdiv3 : ∀ c ∈ C, 3 ∣ vecHammingWeight c :=
    fun c hc => three_dvd_weight_of_selfDual_zmod3 C hC hc
  have h2k : 2 * Module.finrank (ZMod 3) C = 4 * m := finrank_selfDual_two_mul C hC
  have hfin : Module.finrank (ZMod 3) C = 2 * m := by omega
  have hphi12_hom : homog (4 * 3) (Polynomial.X ^ 3 * (1 - Polynomial.X ^ 3) ^ 3) =
      gleasonPhi12 := by
    rw [homog_phi_gen (by decide)]
    unfold gleasonPhi12
    simp only [Nat.sub_self, pow_zero, one_mul]
  have hpsi4_macw : Polynomial.C (9 : ℤ) * psi4P = macwPoly 3 4 psi4P := by
    refine macwPoly_of_bivariate 3 9 4 psi4P_deg ?_
    rw [psi4P_hom]
    unfold gleasonPsi4 macwSubst
    simp only [map_add, map_mul, map_pow, map_sub, map_ofNat, map_one, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hphi12_deg : ∀ w > 12,
      (Polynomial.X ^ 3 * (1 - Polynomial.X ^ 3) ^ 3 : Polynomial ℤ).coeff w = 0 := by
    intro w hw
    refine coeff_mul_gt (N₁ := 3) (N₂ := 9)
      (fun i hi => by rw [Polynomial.coeff_X_pow]; split_ifs <;> omega)
      (coeff_pow_gt (deg_one_sub_X_pow (s := 3)) 3) w (by omega)
  have hphi12_macw : Polynomial.C ((9 ^ 3 : ℕ) : ℤ) *
      (Polynomial.X ^ 3 * (1 - Polynomial.X ^ 3) ^ 3) =
      macwPoly 3 (4 * 3) (Polynomial.X ^ 3 * (1 - Polynomial.X ^ 3) ^ 3) := by
    refine macwPoly_of_bivariate 3 ((9 ^ 3 : ℕ) : ℤ) 12 hphi12_deg ?_
    rw [hphi12_hom]
    unfold gleasonPhi12 macwSubst
    have hc729 : (MvPolynomial.C ((9 ^ 3 : ℕ) : ℤ) : MvPolynomial (Fin 2) ℤ) = 9 ^ 3 := by
      norm_num
    have hc2 : (MvPolynomial.C ((3 : ℤ) - 1) : MvPolynomial (Fin 2) ℤ) = 2 := by norm_num
    rw [hc729, hc2]
    simp only [map_mul, map_pow, map_sub, MvPolynomial.aeval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    set X := (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ)
    set Y := (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ)
    have hf1 : (X + 2 * Y) ^ 3 - (X - Y) ^ 3 = 9 * Y * (X ^ 2 + X * Y + Y ^ 2) := by ring
    have hf2 : (X - Y) * (X ^ 2 + X * Y + Y ^ 2) = X ^ 3 - Y ^ 3 := by ring
    rw [hf1]
    calc 9 ^ 3 * (Y ^ 3 * (X ^ 3 - Y ^ 3) ^ 3)
        = (9 * Y) ^ 3 * ((X - Y) * (X ^ 2 + X * Y + Y ^ 2)) ^ 3 := by
          rw [hf2, mul_pow, ← mul_assoc]
      _ = (X - Y) ^ 3 * (9 * Y * (X ^ 2 + X * Y + Y ^ 2)) ^ 3 := by
          rw [← mul_pow, ← mul_pow]
          congr 1
          ring
  have hpoly := (selfDual_macwPoly C hC).left
  have hcard3 : (Fintype.card (ZMod 3) : ℤ) = 3 := by decide
  rw [hcard3, ZMod.card 3, hfin] at hpoly
  have hpow9 : (3 ^ (2 * m) : ℕ) = 9 ^ m := by rw [pow_mul]; norm_num
  rw [hpow9] at hpoly
  have ⟨hex_raw, hsmall⟩ := gleason_exists_unified 3 4 3 3 9 (by decide) (by decide) (by decide)
    psi4P psi4P_deg
    (fun w hw => by
      by_cases hw3 : w = 0 ∨ w = 3
      · rcases hw3 with rfl | rfl <;> decide
      · change (1 + Polynomial.C 8 * Polynomial.X ^ 3 : Polynomial ℤ).coeff w ≠ 0 at hw
        rw [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow] at hw
        split_ifs at hw <;> omega)
    (by rw [Polynomial.coeff_zero_eq_eval_zero]; unfold psi4P; simp)
    hpsi4_macw (by decide) hphi12_macw
    (Or.inl rfl)
    m (weightPoly C)
    (coeff_weightPoly_gt C)
    (fun _ hw => dvd_of_coeff_weightPoly_ne_zero C hdiv3 hw)
    hpoly
  rw [psi4P_hom, hphi12_hom, ← homWeightEnum_eq_homog] at hex_raw
  exact ⟨hex_raw, hsmall⟩

/-- Gleason's theorem for Type III ternary self-dual codes (Gleason 1970/1971): `4 ∣ n`, every
codeword weight is divisible by `3`, and `homWeightEnum C` has a unique polynomial expression in
`(gleasonPsi4, gleasonPhi12)` over both `ℤ` and `ℚ`. -/
theorem gleason_typeIII {n : ℕ} (C : Submodule (ZMod 3) (Fin n → ZMod 3)) [DecidablePred (· ∈ C)]
    (hC : IsSelfDualCode C) :
    4 ∣ n ∧ (∀ c ∈ C, 3 ∣ vecHammingWeight c) ∧
    (∃! P : MvPolynomial (Fin 2) ℤ,
      homWeightEnum C = MvPolynomial.aeval ![gleasonPsi4, gleasonPhi12] P) ∧
    (∃! Q : MvPolynomial (Fin 2) ℚ,
      MvPolynomial.map (Int.castRingHom ℚ) (homWeightEnum C) =
        MvPolynomial.aeval
          ![MvPolynomial.map (Int.castRingHom ℚ) gleasonPsi4,
            MvPolynomial.map (Int.castRingHom ℚ) gleasonPhi12] Q) := by
  have h4 : 4 ∣ n := four_dvd_of_typeIII C hC
  have hdiv3 : ∀ c ∈ C, 3 ∣ vecHammingWeight c :=
    fun c hc => three_dvd_weight_of_selfDual_zmod3 C hC hc
  refine ⟨h4, hdiv3, ?_⟩
  rcases h4 with ⟨m, rfl⟩
  have hex_raw := (typeIII_gleason_step m C hC).left
  refine gleason_existsUnique_from_exists hex_raw
    (gleason_aeval_rat_injective 4 12 3 (by decide) (by decide) gleasonPsi4 gleasonPhi12
      (1 + Polynomial.C 8 * Polynomial.X ^ 3) ((1 - Polynomial.X ^ 3) ^ 3)
      (by rw [Polynomial.coeff_zero_eq_eval_zero]; simp)
      (by rw [Polynomial.coeff_zero_eq_eval_zero]; simp)
      ?_ ?_)
  · unfold gleasonPsi4
    simp only [map_add, map_mul, map_pow, MvPolynomial.map_C, Int.coe_castRingHom,
      Int.cast_ofNat, MvPolynomial.map_X, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Polynomial.C_1, Polynomial.C_ofNat]
    have h8 : (algebraMap ℚ (Polynomial (Polynomial ℚ)) 8) = 8 := map_ofNat _ 8
    rw [h8]
    ring
  · unfold gleasonPhi12
    simp only [map_mul, map_pow, map_sub, MvPolynomial.map_X, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Polynomial.C_1]
    ring

/-! ### Extremal witnesses: `extHamming8` and `tetracode4` -/

private theorem span_le_orthoDualCode {F : Type*} [CommRing F] {n : ℕ}
    (S : Set (Fin n → F)) (hS : ∀ u ∈ S, ∀ v ∈ S, dotProduct u v = 0) :
    Submodule.span F S ≤ orthoDualCode (Submodule.span F S) := by
  refine Submodule.span_le.mpr fun v hv => ?_
  let kerDot : Submodule F (Fin n → F) :=
    { carrier := {c | dotProduct c v = 0}
      zero_mem' := zero_dotProduct v
      add_mem' := fun {x y} hx hy => by
        change dotProduct (x + y) v = 0
        rw [add_dotProduct, hx, hy, add_zero]
      smul_mem' := fun r x hx => by
        change dotProduct (r • x) v = 0
        rw [smul_dotProduct, hx, smul_zero] }
  have hle : Submodule.span F S ≤ kerDot :=
    Submodule.span_le.mpr fun u hu => hS u hu v hv
  exact fun c hc => hle hc

private theorem finrank_ge_of_surjective {F : Type*} [Field F] {n k : ℕ}
    (C : Submodule F (Fin n → F)) (f : C →ₗ[F] (Fin k → F))
    (hf : Function.Surjective f) :
    k ≤ Module.finrank F C := by
  have hrange : LinearMap.range f = ⊤ := LinearMap.range_eq_top.mpr hf
  have hle := LinearMap.finrank_range_le f
  rw [hrange, finrank_top, Module.finrank_fin_fun] at hle
  exact hle

private theorem isSelfDual_of_le_and_finrank_ge {F : Type*} [Field F] {n k : ℕ}
    (hn : 2 * k = n) (C : Submodule F (Fin n → F))
    (hle : C ≤ orthoDualCode C) (hk : k ≤ Module.finrank F C) :
    IsSelfDualCode C := by
  have hmono : Module.finrank F C ≤ Module.finrank F (orthoDualCode C) :=
    Submodule.finrank_mono hle
  have hsum := (finrank_add_finrank_orthoDualCode_and_bidual C).left
  have heq : Module.finrank F C = Module.finrank F (orthoDualCode C) := by omega
  exact (Submodule.eq_of_le_of_finrank_eq hle heq).symm

private theorem zmod2_add_wt_bit :
    ∀ a b : ZMod 2,
      (if a + b ≠ 0 then 1 else 0) + 2 * (if a * b ≠ 0 then 1 else 0) =
        (if a ≠ 0 then 1 else 0) + (if b ≠ 0 then 1 else 0) := by decide

private theorem zmod2_mul_wt_cast :
    ∀ a b : ZMod 2, ((if a * b ≠ 0 then 1 else 0 : ℕ) : ZMod 2) = a * b := by decide

private theorem zmod2_eq_zero_or_one :
    ∀ r : ZMod 2, r = 0 ∨ r = 1 := by decide

private theorem four_dvd_weight_span_zmod2 {n : ℕ} (S : Set (Fin n → ZMod 2))
    (hself : Submodule.span (ZMod 2) S ≤ orthoDualCode (Submodule.span (ZMod 2) S))
    (hwt4 : ∀ u ∈ S, 4 ∣ vecHammingWeight u) :
    ∀ c ∈ Submodule.span (ZMod 2) S, 4 ∣ vecHammingWeight c := by
  set C := Submodule.span (ZMod 2) S
  let D : Submodule (ZMod 2) (Fin n → ZMod 2) :=
    { carrier := {c | c ∈ C ∧ 4 ∣ vecHammingWeight c}
      zero_mem' := by
        refine ⟨C.zero_mem, ?_⟩
        have h0 : vecHammingWeight (0 : Fin n → ZMod 2) = 0 := by
          unfold vecHammingWeight
          simp
        rw [h0]
        exact dvd_zero 4
      add_mem' := fun {u v} hu hv => by
        refine ⟨C.add_mem hu.left hv.left, ?_⟩
        have hdot : dotProduct u v = 0 := hself hv.left u hu.left
        have hsum_wt :
            vecHammingWeight (u + v) + 2 * vecHammingWeight (fun i => u i * v i) =
              vecHammingWeight u + vecHammingWeight v := by
          simp only [vecHammingWeight, card_filter, Pi.add_apply]
          rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
          refine sum_congr rfl fun i _ => ?_
          exact zmod2_add_wt_bit (u i) (v i)
        have hcast : (vecHammingWeight (fun i => u i * v i) : ZMod 2) = dotProduct u v := by
          unfold vecHammingWeight dotProduct
          rw [card_filter, Nat.cast_sum]
          exact sum_congr rfl fun i _ => zmod2_mul_wt_cast (u i) (v i)
        rw [hdot] at hcast
        have hdvd2 : 2 ∣ vecHammingWeight (fun i => u i * v i) :=
          (ZMod.natCast_eq_zero_iff _ 2).mp hcast
        rcases hdvd2 with ⟨t, ht⟩
        rcases hu.right with ⟨a, ha⟩
        rcases hv.right with ⟨b, hb⟩
        refine ⟨a + b - t, ?_⟩
        omega
      smul_mem' := fun r c hc => by
        rcases zmod2_eq_zero_or_one r with rfl | rfl
        · rw [zero_smul]
          refine ⟨C.zero_mem, ?_⟩
          have h0 : vecHammingWeight (0 : Fin n → ZMod 2) = 0 := by
            unfold vecHammingWeight
            simp
          rw [h0]
          exact dvd_zero 4
        · simpa only [one_smul] using hc }
  have hle : C ≤ D := Submodule.span_le.mpr fun u hu => ⟨Submodule.subset_span hu, hwt4 u hu⟩
  exact fun c hc => (hle hc).right

private def extHamming8Gen (r : Fin 4) : Fin 8 → ZMod 2 :=
  fun c =>
    if c.val < 4 then (if c.val = r.val then 1 else 0)
    else (if c.val - 4 = r.val then 0 else 1)

private theorem homWeightEnum_eq_of_weightPoly_eq_psi {F : Type*} [CommRing F] [Fintype F]
    [DecidableEq F] {n : ℕ} (C : Submodule F (Fin n → F)) [DecidablePred (· ∈ C)]
    {ψ : Polynomial ℤ} {G : MvPolynomial (Fin 2) ℤ}
    (hwp : weightPoly C = Polynomial.C ((weightPoly C).coeff 0) * ψ ^ 1)
    (hhom : homog n ψ = G) :
    homWeightEnum C = G := by
  rw [coeff_weightPoly_le C (Nat.zero_le n), weightCount_zero, Nat.cast_one, map_one,
    one_mul, pow_one] at hwp
  rw [homWeightEnum_eq_homog, hwp, hhom]

/-- `extHamming8` is a Type II code with homogeneous weight enumerator `gleasonPsi8`. -/
theorem isTypeII_and_weightEnum_extHamming8 [DecidablePred (· ∈ extHamming8)] :
    IsTypeIICode extHamming8 ∧ homWeightEnum extHamming8 = gleasonPsi8 := by
  have horth_gen : ∀ r₁ r₂ : Fin 4, dotProduct (extHamming8Gen r₁) (extHamming8Gen r₂) = 0 := by
    decide
  have hwt4_gen : ∀ r : Fin 4, 4 ∣ vecHammingWeight (extHamming8Gen r) := by decide
  have hle : extHamming8 ≤ orthoDualCode extHamming8 := by
    refine span_le_orthoDualCode _ ?_
    rintro _ ⟨r₁, rfl⟩ _ ⟨r₂, rfl⟩
    exact horth_gen r₁ r₂
  have hwt4 : ∀ c ∈ extHamming8, 4 ∣ vecHammingWeight c := by
    refine four_dvd_weight_span_zmod2 _ hle ?_
    rintro _ ⟨r, rfl⟩
    exact hwt4_gen r
  let proj4 : extHamming8 →ₗ[ZMod 2] (Fin 4 → ZMod 2) :=
    { toFun := fun x i => x.val ⟨i.val, by omega⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hsurj : Function.Surjective proj4 := by
    intro v
    let x : Fin 8 → ZMod 2 := ∑ r : Fin 4, v r • extHamming8Gen r
    have hx : x ∈ extHamming8 :=
      Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
    refine ⟨⟨x, hx⟩, ?_⟩
    ext i
    change (∑ r : Fin 4, v r • extHamming8Gen r) ⟨i.val, by omega⟩ = v i
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, extHamming8Gen, i.isLt, ↓reduceIte,
      Fin.ext_iff.symm]
    rw [sum_eq_single i]
    · simp only [↓reduceIte, mul_one]
    · intro r _ hri
      have hne : ¬ i = r := fun h => hri h.symm
      simp only [hne, ↓reduceIte, mul_zero]
    · intro hnot
      exact absurd (mem_univ i) hnot
  have hself : IsSelfDualCode extHamming8 :=
    isSelfDual_of_le_and_finrank_ge (by decide) extHamming8 hle
      (finrank_ge_of_surjective extHamming8 proj4 hsurj)
  have hII : IsTypeIICode extHamming8 := ⟨hself, hwt4⟩
  exact ⟨hII, homWeightEnum_eq_of_weightPoly_eq_psi extHamming8
    ((typeII_gleason_step 1 extHamming8 hII).right (by decide)) psi8P_hom⟩

/-- `tetracode4` is a self-dual ternary code with homogeneous weight enumerator `gleasonPsi4`. -/
theorem isSelfDual_and_weightEnum_tetracode4 [DecidablePred (· ∈ tetracode4)] :
    IsSelfDualCode tetracode4 ∧ homWeightEnum tetracode4 = gleasonPsi4 := by
  have hle : tetracode4 ≤ orthoDualCode tetracode4 := by
    refine span_le_orthoDualCode _ ?_
    rintro u (rfl | rfl) v (rfl | rfl) <;> decide
  let proj2 : tetracode4 →ₗ[ZMod 3] (Fin 2 → ZMod 3) :=
    { toFun := fun x i => x.val ⟨i.val, by omega⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hsurj : Function.Surjective proj2 := by
    intro v
    let g₀ : Fin 4 → ZMod 3 := ![1, 0, 1, 1]
    let g₁ : Fin 4 → ZMod 3 := ![0, 1, 1, 2]
    let x : Fin 4 → ZMod 3 := v 0 • g₀ + v 1 • g₁
    have hx : x ∈ tetracode4 :=
      Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr rfl)))
    refine ⟨⟨x, hx⟩, ?_⟩
    refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · change (v 0 • g₀ + v 1 • g₁) 0 = v 0
      simp [g₀, g₁]
    · change (v 0 • g₀ + v 1 • g₁) 1 = v 1
      simp [g₀, g₁]
  have hself : IsSelfDualCode tetracode4 :=
    isSelfDual_of_le_and_finrank_ge (by decide) tetracode4 hle
      (finrank_ge_of_surjective tetracode4 proj2 hsurj)
  exact ⟨hself, homWeightEnum_eq_of_weightPoly_eq_psi tetracode4
    ((typeIII_gleason_step 1 tetracode4 hself).right (by decide)) psi4P_hom⟩

/-! ### Truncated polynomial Bürmann–Lagrange extremal coefficient lemma -/

private def CongMod (k : ℕ) (A B : Polynomial ℚ) : Prop :=
  (Polynomial.X ^ k : Polynomial ℚ) ∣ A - B

private theorem congMod_iff_coeff (k : ℕ) (A B : Polynomial ℚ) :
    CongMod k A B ↔ ∀ j < k, A.coeff j = B.coeff j := by
  rw [CongMod, Polynomial.X_pow_dvd_iff]
  refine ⟨fun h j hj => sub_eq_zero.mp (by rw [← Polynomial.coeff_sub]; exact h j hj),
    fun h j hj => by rw [Polynomial.coeff_sub, sub_eq_zero]; exact h j hj⟩

private theorem congMod_refl (k : ℕ) (A : Polynomial ℚ) : CongMod k A A := by
  rw [CongMod, sub_self]
  exact dvd_zero _

private theorem congMod_symm {k : ℕ} {A B : Polynomial ℚ} (h : CongMod k A B) :
    CongMod k B A := by
  rw [CongMod, ← neg_sub]
  exact h.neg_right

private theorem congMod_trans {k : ℕ} {A B D : Polynomial ℚ}
    (h1 : CongMod k A B) (h2 : CongMod k B D) : CongMod k A D := by
  rw [CongMod, show A - D = (A - B) + (B - D) by ring]
  exact dvd_add h1 h2

private theorem congMod_mono {k₁ k₂ : ℕ} {A B : Polynomial ℚ}
    (hk : k₁ ≤ k₂) (h : CongMod k₂ A B) : CongMod k₁ A B :=
  dvd_trans (pow_dvd_pow Polynomial.X hk) h

private theorem congMod_add {k : ℕ} {A₁ B₁ A₂ B₂ : Polynomial ℚ}
    (h1 : CongMod k A₁ B₁) (h2 : CongMod k A₂ B₂) :
    CongMod k (A₁ + A₂) (B₁ + B₂) := by
  rw [CongMod, show (A₁ + A₂) - (B₁ + B₂) = (A₁ - B₁) + (A₂ - B₂) by ring]
  exact dvd_add h1 h2

private theorem congMod_sub {k : ℕ} {A₁ B₁ A₂ B₂ : Polynomial ℚ}
    (h1 : CongMod k A₁ B₁) (h2 : CongMod k A₂ B₂) :
    CongMod k (A₁ - A₂) (B₁ - B₂) := by
  rw [CongMod, show (A₁ - A₂) - (B₁ - B₂) = (A₁ - B₁) - (A₂ - B₂) by ring]
  exact dvd_sub h1 h2

private theorem congMod_mul {k : ℕ} {A₁ B₁ A₂ B₂ : Polynomial ℚ}
    (h1 : CongMod k A₁ B₁) (h2 : CongMod k A₂ B₂) :
    CongMod k (A₁ * A₂) (B₁ * B₂) := by
  rw [CongMod, show A₁ * A₂ - B₁ * B₂ = (A₁ - B₁) * A₂ + B₁ * (A₂ - B₂) by ring]
  exact dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_right h2 _)

private theorem congMod_pow {k : ℕ} {A B : Polynomial ℚ} (h : CongMod k A B) (e : ℕ) :
    CongMod k (A ^ e) (B ^ e) := by
  induction e with
  | zero => simpa using congMod_refl k 1
  | succ e ih =>
    rw [pow_succ, pow_succ]
    exact congMod_mul ih h

private theorem congMod_sum {ι : Type*} (s : Finset ι) {k : ℕ} {f g : ι → Polynomial ℚ}
    (h : ∀ i ∈ s, CongMod k (f i) (g i)) :
    CongMod k (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  rw [CongMod, ← Finset.sum_sub_distrib]
  exact Finset.dvd_sum h

private theorem congMod_X_mul {k : ℕ} {A B : Polynomial ℚ} (h : CongMod k A B) :
    CongMod (k + 1) (Polynomial.X * A) (Polynomial.X * B) := by
  rcases h with ⟨H, hH⟩
  refine ⟨H, ?_⟩
  calc Polynomial.X * A - Polynomial.X * B
      = Polynomial.X * (A - B) := by ring
    _ = Polynomial.X * (Polynomial.X ^ k * H) := by rw [hH]
    _ = Polynomial.X ^ (k + 1) * H := by ring

private theorem congMod_derivative {k : ℕ} {A B : Polynomial ℚ}
    (h : CongMod (k + 1) A B) :
    CongMod k (Polynomial.derivative A) (Polynomial.derivative B) := by
  rw [congMod_iff_coeff] at h ⊢
  intro j hj
  rw [Polynomial.coeff_derivative, Polynomial.coeff_derivative, h (j + 1) (by omega)]

private noncomputable def pInv (N : ℕ) (p : Polynomial ℚ) : Polynomial ℚ :=
  ∑ j ∈ range N, (-Polynomial.X * p.divX) ^ j

private theorem congMod_mul_pInv (N : ℕ) {p : Polynomial ℚ} (hp : p.coeff 0 = 1) :
    CongMod N (p * pInv N p) 1 := by
  have hp_eq : p = -((-Polynomial.X * p.divX) - 1) := by
    have h := Polynomial.X_mul_divX_add p
    rw [hp, Polynomial.C_1] at h
    calc p = Polynomial.X * p.divX + 1 := h.symm
      _ = -((-Polynomial.X * p.divX) - 1) := by ring
  refine ⟨-((-p.divX) ^ N), ?_⟩
  calc p * pInv N p - 1
      = -(((-Polynomial.X * p.divX) - 1) *
          (∑ j ∈ range N, (-Polynomial.X * p.divX) ^ j)) - 1 := by
        rw [← neg_mul, ← hp_eq, pInv]
    _ = -((-Polynomial.X * p.divX) ^ N - 1) - 1 := by rw [mul_geom_sum]
    _ = Polynomial.X ^ N * (-((-p.divX) ^ N)) := by ring

private theorem pInv_coeff_zero {N : ℕ} (hN : 1 ≤ N) {p : Polynomial ℚ} (hp : p.coeff 0 = 1) :
    (pInv N p).coeff 0 = 1 := by
  have h0 := (congMod_iff_coeff N _ _).mp (congMod_mul_pInv N hp) 0 (by omega)
  rw [Polynomial.mul_coeff_zero, hp, one_mul] at h0
  simpa using h0

private theorem derivative_pow_eq (p : Polynomial ℚ) (k : ℕ) :
    Polynomial.derivative (p ^ k) =
      Polynomial.C (k : ℚ) * p ^ (k - 1) * Polynomial.derivative p := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases k with _ | k
    · simp
    · rw [pow_succ p (k + 1), Polynomial.derivative_mul, ih]
      have hsub1 : k + 1 - 1 = k := by omega
      have hsub2 : k + 1 + 1 - 1 = k + 1 := by omega
      rw [hsub1, hsub2]
      have hpow : p ^ k * p = p ^ (k + 1) := (pow_succ p k).symm
      have hC : Polynomial.C ((k + 1 + 1 : ℕ) : ℚ) = Polynomial.C ((k + 1 : ℕ) : ℚ) + 1 := by
        push_cast
        rw [map_add, map_one]
      rw [hC]
      calc Polynomial.C ((k + 1 : ℕ) : ℚ) * p ^ k * Polynomial.derivative p * p +
            p ^ (k + 1) * Polynomial.derivative p
          = Polynomial.C ((k + 1 : ℕ) : ℚ) * (p ^ k * p) * Polynomial.derivative p +
              p ^ (k + 1) * Polynomial.derivative p := by ring
        _ = (Polynomial.C ((k + 1 : ℕ) : ℚ) + 1) * p ^ (k + 1) * Polynomial.derivative p := by
            rw [hpow]
            ring

private theorem lagrange_vanish_step {μ d : ℕ} (hd : 1 ≤ d) {g h : Polynomial ℚ}
    (hgh : CongMod (μ + 1) (g * h) 1) :
    CongMod (μ + 1)
      ((g + Polynomial.X * Polynomial.derivative g) * h ^ (d + 1))
      (h ^ d - Polynomial.C ((d : ℚ)⁻¹) * (Polynomial.X * Polynomial.derivative (h ^ d))) := by
  have hderiv : CongMod μ (Polynomial.derivative (g * h)) 0 := by
    simpa using congMod_derivative hgh
  rw [Polynomial.derivative_mul] at hderiv
  have hXderiv :
      CongMod (μ + 1)
        (Polynomial.X * (Polynomial.derivative g * h + g * Polynomial.derivative h)) 0 := by
    simpa using congMod_X_mul hderiv
  have hrel :
      CongMod (μ + 1)
        ((Polynomial.X * Polynomial.derivative g * h) * h ^ d)
        (-(g * h) * (Polynomial.X * h ^ (d - 1) * Polynomial.derivative h)) := by
    have hmul := congMod_mul hXderiv (congMod_refl (μ + 1) (h ^ d))
    have hhd : h * h ^ (d - 1) = h ^ d := by
      simpa [Nat.sub_add_cancel hd] using (pow_succ' h (d - 1)).symm
    refine ⟨hmul.choose, ?_⟩
    calc (Polynomial.X * Polynomial.derivative g * h) * h ^ d -
          (-(g * h) * (Polynomial.X * h ^ (d - 1) * Polynomial.derivative h))
        = Polynomial.X * (Polynomial.derivative g * h + g * Polynomial.derivative h) * h ^ d -
            0 * h ^ d := by
          calc (Polynomial.X * Polynomial.derivative g * h) * h ^ d -
                (-(g * h) * (Polynomial.X * h ^ (d - 1) * Polynomial.derivative h))
              = (Polynomial.X * Polynomial.derivative g * h) * h ^ d +
                  g * Polynomial.X * Polynomial.derivative h * (h * h ^ (d - 1)) := by ring
            _ = Polynomial.X * (Polynomial.derivative g * h + g * Polynomial.derivative h) *
                  h ^ d - 0 * h ^ d := by
                rw [hhd]
                ring
      _ = Polynomial.X ^ (μ + 1) * hmul.choose := hmul.choose_spec
  have h1 :
      CongMod (μ + 1)
        ((g + Polynomial.X * Polynomial.derivative g) * h ^ (d + 1))
        ((g * h) * h ^ d - (g * h) * (Polynomial.X * h ^ (d - 1) * Polynomial.derivative h)) := by
    have hsplit :
        (g + Polynomial.X * Polynomial.derivative g) * h ^ (d + 1) =
          (g * h) * h ^ d + (Polynomial.X * Polynomial.derivative g * h) * h ^ d := by
      rw [pow_succ]
      ring
    rw [hsplit, sub_eq_add_neg, neg_mul_eq_neg_mul]
    exact congMod_add (congMod_refl _ _) hrel
  have h2 :
      CongMod (μ + 1)
        ((g * h) * h ^ d - (g * h) * (Polynomial.X * h ^ (d - 1) * Polynomial.derivative h))
        (1 * h ^ d - 1 * (Polynomial.X * h ^ (d - 1) * Polynomial.derivative h)) :=
    congMod_sub
      (congMod_mul hgh (congMod_refl _ _))
      (congMod_mul hgh (congMod_refl _ _))
  have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow_d :
      Polynomial.C ((d : ℚ)⁻¹) * (Polynomial.X * Polynomial.derivative (h ^ d)) =
        Polynomial.X * h ^ (d - 1) * Polynomial.derivative h := by
    rw [derivative_pow_eq]
    calc Polynomial.C ((d : ℚ)⁻¹) *
          (Polynomial.X * (Polynomial.C (d : ℚ) * h ^ (d - 1) * Polynomial.derivative h))
        = (Polynomial.C ((d : ℚ)⁻¹) * Polynomial.C (d : ℚ)) *
            (Polynomial.X * h ^ (d - 1) * Polynomial.derivative h) := by ring
      _ = Polynomial.X * h ^ (d - 1) * Polynomial.derivative h := by
          rw [← Polynomial.C_mul, inv_mul_cancel₀ hd_ne, Polynomial.C_1, one_mul]
  simpa [one_mul, hpow_d] using congMod_trans h1 h2

private theorem coeff_lagrange_vanish {d : ℕ} (hd : 1 ≤ d) (h : Polynomial ℚ) :
    (h ^ d - Polynomial.C ((d : ℚ)⁻¹) * (Polynomial.X * Polynomial.derivative (h ^ d))).coeff d =
      0 := by
  have hd_eq : d - 1 + 1 = d := Nat.sub_add_cancel hd
  have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
  have hX :
      (Polynomial.X * Polynomial.derivative (h ^ d)).coeff d =
        (h ^ d).coeff d * (d : ℚ) := by
    conv_lhs => rw [← hd_eq]
    rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative, hd_eq]
    have hcast : ((d - 1 : ℕ) : ℚ) + 1 = (d : ℚ) := by exact_mod_cast hd_eq
    rw [hcast]
  have hcancel : (d : ℚ)⁻¹ * ((h ^ d).coeff d * (d : ℚ)) = (h ^ d).coeff d := by
    calc (d : ℚ)⁻¹ * ((h ^ d).coeff d * (d : ℚ))
        = ((d : ℚ)⁻¹ * (d : ℚ)) * (h ^ d).coeff d := by ring
      _ = (h ^ d).coeff d := by rw [inv_mul_cancel₀ hd_ne, one_mul]
  rw [hX, hcancel, sub_self]

private theorem coeff_mul_nonneg {P Q : Polynomial ℚ}
    (hP : ∀ i, 0 ≤ P.coeff i) (hQ : ∀ i, 0 ≤ Q.coeff i) (i : ℕ) :
    0 ≤ (P * Q).coeff i := by
  rw [Polynomial.coeff_mul]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (hP x.fst) (hQ x.snd)

private theorem coeff_pow_nonneg {P : Polynomial ℚ} (hP : ∀ i, 0 ≤ P.coeff i) (k i : ℕ) :
    0 ≤ (P ^ k).coeff i := by
  induction k generalizing i with
  | zero =>
    rw [pow_zero, Polynomial.coeff_one]
    split_ifs <;> norm_num
  | succ k ih =>
    rw [pow_succ]
    exact coeff_mul_nonneg ih hP i

private theorem coeff_mul_ge_coeff_zero_mul {P Q : Polynomial ℚ}
    (hP : ∀ i, 0 ≤ P.coeff i) (hQ : ∀ i, 0 ≤ Q.coeff i) (i : ℕ) :
    P.coeff 0 * Q.coeff i ≤ (P * Q).coeff i := by
  rw [Polynomial.coeff_mul]
  have hmem : ((0 : ℕ), i) ∈ antidiagonal i := by simp
  exact Finset.single_le_sum (fun x _ => mul_nonneg (hP x.fst) (hQ x.snd)) hmem

/-- Bürmann–Lagrange vanishing of the degree-`μ` coefficient of
`derivative (∑_{b ≤ μ} c_b u^b) * h^(μ + 1)` when `u = X * g` and `g * h ≡ 1 (mod X^(μ + 1))`. -/
private theorem lagrange_lhs_coeff_zero {μ : ℕ} {g h : Polynomial ℚ}
    (hgh : CongMod (μ + 1) (g * h) 1) (c : ℕ → ℚ) :
    (Polynomial.derivative (∑ b ∈ range (μ + 1), Polynomial.C (c b) * (Polynomial.X * g) ^ b) *
      h ^ (μ + 1)).coeff μ = 0 := by
  rw [Polynomial.derivative_sum, Finset.sum_mul, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun b hb => ?_
  rcases eq_or_ne b 0 with rfl | hb0
  · simp
  · have hb_le : b ≤ μ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    set d := μ + 1 - b
    have hd : 1 ≤ d := by omega
    have hbd : d + (b - 1) = μ := by omega
    have hbd1 : (b - 1) + (d + 1) = μ + 1 := by omega
    rw [Polynomial.derivative_C_mul, derivative_pow_eq]
    have hu_deriv :
        Polynomial.derivative (Polynomial.X * g) = g + Polynomial.X * Polynomial.derivative g := by
      simp only [Polynomial.derivative_mul, Polynomial.derivative_X, one_mul]
    have hterm :
        Polynomial.C (c b) * (Polynomial.C (b : ℚ) * (Polynomial.X * g) ^ (b - 1) *
            Polynomial.derivative (Polynomial.X * g)) * h ^ (μ + 1) =
          Polynomial.C (c b * (b : ℚ)) *
            (Polynomial.X ^ (b - 1) * (g * h) ^ (b - 1) *
              ((g + Polynomial.X * Polynomial.derivative g) * h ^ (d + 1))) := by
      rw [hu_deriv, ← hbd1, pow_add h (b - 1) (d + 1), Polynomial.C_mul]
      ring
    rw [hterm, Polynomial.coeff_C_mul]
    have hc1 : CongMod (μ + 1) (Polynomial.X ^ (b - 1) * (g * h) ^ (b - 1))
        (Polynomial.X ^ (b - 1)) := by
      simpa using congMod_mul (congMod_refl (μ + 1) (Polynomial.X ^ (b - 1)))
        (congMod_pow hgh (b - 1))
    have hcong_b := congMod_mul hc1 (lagrange_vanish_step hd hgh)
    rw [(congMod_iff_coeff (μ + 1) _ _).mp hcong_b μ (by omega), ← hbd,
      Polynomial.coeff_X_pow_mul, coeff_lagrange_vanish hd h, mul_zero]

/-- Derivative identity modulo `X^(μ + 1)` for `invΨ^m * (S^α * ψ^r)^(μ + 1)`. -/
private theorem congMod_derivative_pInv_pow {m r α μ e : ℕ} {ψ invΨ S : Polynomial ℚ}
    (hm : 1 ≤ m) (hψ_inv : CongMod (μ + 2) (ψ * invΨ) 1) (hexp_r : (m + 1) + e = r * (μ + 1)) :
    CongMod (μ + 1)
      (Polynomial.derivative (invΨ ^ m) * (S ^ α * ψ ^ r) ^ (μ + 1))
      (-Polynomial.C (m : ℚ) * (Polynomial.derivative ψ * (ψ ^ e * S ^ (α * (μ + 1))))) := by
  have hψ_inv_μ : CongMod (μ + 1) (ψ * invΨ) 1 := congMod_mono (by omega) hψ_inv
  have hinv_deriv :
      CongMod (μ + 1) (Polynomial.derivative invΨ) (-Polynomial.derivative ψ * invΨ ^ 2) := by
    have hd := congMod_derivative hψ_inv
    rw [Polynomial.derivative_one, Polynomial.derivative_mul] at hd
    have hmul := congMod_mul (congMod_refl (μ + 1) invΨ) hd
    have hstep1 : CongMod (μ + 1) (invΨ * ψ * Polynomial.derivative invΨ)
        (-Polynomial.derivative ψ * invΨ ^ 2) :=
      ⟨hmul.choose, by
        calc invΨ * ψ * Polynomial.derivative invΨ - (-Polynomial.derivative ψ * invΨ ^ 2)
            = invΨ * (Polynomial.derivative ψ * invΨ + ψ * Polynomial.derivative invΨ) -
                invΨ * 0 := by ring
          _ = Polynomial.X ^ (μ + 1) * hmul.choose := hmul.choose_spec⟩
    have hstep0 : CongMod (μ + 1) (Polynomial.derivative invΨ)
        (invΨ * ψ * Polynomial.derivative invΨ) := by
      have hc : CongMod (μ + 1) 1 (invΨ * ψ) := by rw [mul_comm]; exact congMod_symm hψ_inv_μ
      simpa using congMod_mul hc (congMod_refl (μ + 1) (Polynomial.derivative invΨ))
    exact congMod_trans hstep0 hstep1
  rw [derivative_pow_eq]
  have hc_deriv := congMod_mul
    (congMod_mul (congMod_refl (μ + 1) (Polynomial.C (m : ℚ) * invΨ ^ (m - 1))) hinv_deriv)
    (congMod_refl (μ + 1) ((S ^ α * ψ ^ r) ^ (μ + 1)))
  have hrewrite :
      Polynomial.C (m : ℚ) * invΨ ^ (m - 1) * (-Polynomial.derivative ψ * invΨ ^ 2) *
          (S ^ α * ψ ^ r) ^ (μ + 1) =
        -Polynomial.C (m : ℚ) * Polynomial.derivative ψ * (ψ * invΨ) ^ (m + 1) *
          (ψ ^ e * S ^ (α * (μ + 1))) := by
    have hh_pow : (S ^ α * ψ ^ r) ^ (μ + 1) = S ^ (α * (μ + 1)) * ψ ^ ((m + 1) + e) := by
      rw [hexp_r, mul_pow, ← pow_mul, ← pow_mul]
    rw [hh_pow, pow_add ψ (m + 1) e]
    calc Polynomial.C (m : ℚ) * invΨ ^ (m - 1) * (-Polynomial.derivative ψ * invΨ ^ 2) *
            (S ^ (α * (μ + 1)) * (ψ ^ (m + 1) * ψ ^ e))
        = -Polynomial.C (m : ℚ) * Polynomial.derivative ψ *
            (invΨ ^ (m - 1) * invΨ ^ 2) * ψ ^ (m + 1) * (ψ ^ e * S ^ (α * (μ + 1))) := by ring
      _ = -Polynomial.C (m : ℚ) * Polynomial.derivative ψ * (ψ * invΨ) ^ (m + 1) *
            (ψ ^ e * S ^ (α * (μ + 1))) := by
          rw [← pow_add invΨ (m - 1) 2, show m - 1 + 2 = m + 1 by omega, mul_pow]
          ring
  rw [hrewrite] at hc_deriv
  refine congMod_trans hc_deriv ?_
  simpa [mul_assoc] using congMod_mul
    (congMod_mul (congMod_refl (μ + 1) (-Polynomial.C (m : ℚ) * Polynomial.derivative ψ))
      (congMod_pow hψ_inv_μ (m + 1)))
    (congMod_refl (μ + 1) (ψ ^ e * S ^ (α * (μ + 1))))

/-- Positivity of the degree-`μ` coefficient of `ψ' * ψ^e * (∑_{i ≤ μ} X^i)^K` for `K ≥ 1`. -/
private theorem extremal_pos_term_pos {μ e K : ℕ} (hK : 1 ≤ K) {ψ : Polynomial ℚ}
    (hψ0 : ψ.coeff 0 = 1) (hψ_nonneg : ∀ j, 0 ≤ ψ.coeff j) (hψ1 : 0 < ψ.coeff 1) :
    0 < (Polynomial.derivative ψ * (ψ ^ e *
      (∑ i ∈ range (μ + 1), (Polynomial.X : Polynomial ℚ) ^ i) ^ K)).coeff μ := by
  set S : Polynomial ℚ := ∑ i ∈ range (μ + 1), (Polynomial.X : Polynomial ℚ) ^ i
  have hS_nonneg (i : ℕ) : 0 ≤ S.coeff i := by
    simp only [S, Polynomial.finsetSum_coeff]
    exact Finset.sum_nonneg fun _ _ => by rw [Polynomial.coeff_X_pow]; split_ifs <;> norm_num
  have hS_coeff (t : ℕ) (ht : t ≤ μ) : S.coeff t = 1 := by
    simp only [S, Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single t]
    · simp
    · intro b _ hbt; rw [Polynomial.coeff_X_pow, ite_eq_right hbt.symm]
    · exact fun h => absurd (Finset.mem_range.mpr (by omega)) h
  have hSK_ge_one : ∀ k : ℕ, 1 ≤ k → 1 ≤ (S ^ k).coeff μ := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      rcases eq_or_ne k 0 with rfl | hk0
      · simp [hS_coeff μ le_rfl]
      · rw [pow_succ']
        have hge := coeff_mul_ge_coeff_zero_mul hS_nonneg (coeff_pow_nonneg hS_nonneg k) μ
        rw [hS_coeff 0 (Nat.zero_le μ), one_mul] at hge
        exact le_trans (ih (by omega)) hge
  have hψe_nonneg : ∀ i, 0 ≤ (ψ ^ e).coeff i := coeff_pow_nonneg hψ_nonneg e
  have hψe_zero : (ψ ^ e).coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow,
      ← Polynomial.coeff_zero_eq_eval_zero, hψ0, one_pow]
  have hprod1_ge : 1 ≤ (ψ ^ e * S ^ K).coeff μ := by
    have hge := coeff_mul_ge_coeff_zero_mul hψe_nonneg (coeff_pow_nonneg hS_nonneg K) μ
    rw [hψe_zero, one_mul] at hge
    exact le_trans (hSK_ge_one K hK) hge
  have hderiv_nonneg (i : ℕ) : 0 ≤ (Polynomial.derivative ψ).coeff i := by
    rw [Polynomial.coeff_derivative]
    exact mul_nonneg (hψ_nonneg (i + 1)) (by positivity)
  have hge := coeff_mul_ge_coeff_zero_mul hderiv_nonneg
    (coeff_mul_nonneg hψe_nonneg (coeff_pow_nonneg hS_nonneg K)) μ
  simp only [Polynomial.coeff_derivative, zero_add, Nat.cast_zero, mul_one] at hge
  exact lt_of_lt_of_le (mul_pos hψ1 (lt_of_lt_of_le zero_lt_one hprod1_ge)) hge

/-- Truncation congruence modulo `X^(m / r + 2)` relating the Lagrange-inversion expansion `W` to
`invΨ^m + W_{μ + 1} X^{μ + 1}`. -/
private theorem extremal_congMod_W {m r α : ℕ} (ψ : Polynomial ℚ) (hψ0 : ψ.coeff 0 = 1)
    (c : ℕ → ℚ) (hc0 : c 0 = 1)
    (hvanish : ∀ j ∈ Icc 1 (m / r),
      (∑ b ∈ range (m / r + 1),
        Polynomial.C (c b) * ψ ^ (m - r * b) *
          (Polynomial.X * (1 - Polynomial.X) ^ α) ^ b).coeff j = 0) :
    let μ := m / r
    let invΨ := pInv (μ + 2) ψ
    let u := Polynomial.X * ((1 - Polynomial.X) ^ α * invΨ ^ r)
    let W := ∑ b ∈ range (μ + 1),
      Polynomial.C (c b) * ψ ^ (m - r * b) * (Polynomial.X * (1 - Polynomial.X) ^ α) ^ b
    CongMod (μ + 2) (∑ b ∈ range (μ + 1), Polynomial.C (c b) * u ^ b)
      (invΨ ^ m + Polynomial.C (W.coeff (μ + 1)) * Polynomial.X ^ (μ + 1)) := by
  intro μ invΨ u W
  set N := μ + 2
  set φ : Polynomial ℚ := Polynomial.X * (1 - Polynomial.X) ^ α
  have hψ_inv : CongMod N (ψ * invΨ) 1 := congMod_mul_pInv N hψ0
  have hinv0 : invΨ.coeff 0 = 1 := pInv_coeff_zero (Nat.succ_le_succ (Nat.zero_le (μ + 1))) hψ0
  have hW_lhs : CongMod N (W * invΨ ^ m) (∑ b ∈ range (μ + 1), Polynomial.C (c b) * u ^ b) := by
    rw [Finset.sum_mul]
    refine congMod_sum (range (μ + 1)) fun b hb => ?_
    have hrb : r * b ≤ m := le_trans
      (Nat.mul_le_mul_left r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb))) (Nat.mul_div_le m r)
    have hterm : Polynomial.C (c b) * ψ ^ (m - r * b) * φ ^ b * invΨ ^ m =
        Polynomial.C (c b) * (ψ * invΨ) ^ (m - r * b) * u ^ b := by
      rw [show invΨ ^ m = invΨ ^ (m - r * b) * (invΨ ^ r) ^ b by
        rw [← pow_mul, ← pow_add, Nat.sub_add_cancel hrb],
        show u = φ * invΨ ^ r by simp only [u, φ]; ring]
      ring
    rw [hterm]
    simpa [mul_one] using congMod_mul
      (congMod_mul (congMod_refl N (Polynomial.C (c b))) (congMod_pow hψ_inv (m - r * b)))
      (congMod_refl N (u ^ b))
  have hW0 : W.coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    dsimp only [W]
    rw [poly_eval_sum, Finset.sum_range_succ']
    have hφ0 : φ.eval 0 = 0 := by simp [φ]
    have hψ_ev0 : ψ.eval 0 = 1 := by rw [← Polynomial.coeff_zero_eq_eval_zero, hψ0]
    have htail :
        ∑ k ∈ range μ,
            (Polynomial.C (c (k + 1)) * ψ ^ (m - r * (k + 1)) * φ ^ (k + 1)).eval 0 = 0 :=
      Finset.sum_eq_zero fun k _ => by
        simp only [Polynomial.eval_mul, Polynomial.eval_pow, hφ0, zero_pow (Nat.succ_ne_zero k),
          mul_zero]
    rw [htail, zero_add]
    simp [hc0, hψ_ev0]
  have hW_trunc : CongMod N W (1 + Polynomial.C (W.coeff (μ + 1)) * Polynomial.X ^ (μ + 1)) := by
    rw [congMod_iff_coeff]
    intro j hj
    rw [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rcases eq_or_ne j 0 with rfl | hj0
    · simp [hW0]
    · rcases eq_or_ne j (μ + 1) with rfl | hjμ
      · simp
      · simp only [hj0, hjμ, ↓reduceIte, zero_add, mul_zero]
        exact hvanish j (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hX_inv : CongMod N (Polynomial.X ^ (μ + 1) * invΨ ^ m) (Polynomial.X ^ (μ + 1)) := by
    rw [congMod_iff_coeff]
    intro j hj
    rw [Polynomial.coeff_X_pow_mul' (invΨ ^ m) (μ + 1) j, Polynomial.coeff_X_pow]
    rcases lt_or_ge j (μ + 1) with hj_lt | hj_ge
    · split_ifs <;> first | rfl | omega
    · have hj_eq : j = μ + 1 := by omega
      subst hj_eq
      simp only [le_refl, ↓reduceIte, Nat.sub_self]
      rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow,
        ← Polynomial.coeff_zero_eq_eval_zero, hinv0, one_pow]
  have hW_rhs : CongMod N (W * invΨ ^ m)
      (invΨ ^ m + Polynomial.C (W.coeff (μ + 1)) * Polynomial.X ^ (μ + 1)) := by
    have hmul := congMod_mul hW_trunc (congMod_refl N (invΨ ^ m))
    rw [add_mul, one_mul, mul_assoc] at hmul
    exact congMod_trans hmul
      (congMod_add (congMod_refl N _) (congMod_mul (congMod_refl N _) hX_inv))
  exact congMod_trans (congMod_symm hW_lhs) hW_rhs

private theorem extremal_coeff_pos {m r α : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) (hα : 1 ≤ α)
    (ψ : Polynomial ℚ) (hψ0 : ψ.coeff 0 = 1) (hψ_nonneg : ∀ j, 0 ≤ ψ.coeff j)
    (hψ1 : 0 < ψ.coeff 1) (c : ℕ → ℚ) (hc0 : c 0 = 1)
    (hvanish : ∀ j ∈ Icc 1 (m / r),
      (∑ b ∈ range (m / r + 1),
        Polynomial.C (c b) * ψ ^ (m - r * b) *
          (Polynomial.X * (1 - Polynomial.X) ^ α) ^ b).coeff j = 0) :
    0 < (∑ b ∈ range (m / r + 1),
      Polynomial.C (c b) * ψ ^ (m - r * b) *
        (Polynomial.X * (1 - Polynomial.X) ^ α) ^ b).coeff (m / r + 1) := by
  set μ := m / r
  set N := μ + 2
  set φ : Polynomial ℚ := Polynomial.X * (1 - Polynomial.X) ^ α
  set W : Polynomial ℚ := ∑ b ∈ range (μ + 1), Polynomial.C (c b) * ψ ^ (m - r * b) * φ ^ b
  set invΨ : Polynomial ℚ := pInv N ψ
  set g : Polynomial ℚ := (1 - Polynomial.X) ^ α * invΨ ^ r
  set u : Polynomial ℚ := Polynomial.X * g
  set S : Polynomial ℚ := ∑ i ∈ range (μ + 1), (Polynomial.X : Polynomial ℚ) ^ i
  set h : Polynomial ℚ := S ^ α * ψ ^ r
  have hψ_inv : CongMod N (ψ * invΨ) 1 := congMod_mul_pInv N hψ0
  have hderiv_eq := congMod_mul
    (by have hd := congMod_derivative (extremal_congMod_W (α := α) ψ hψ0 c hc0 hvanish)
        rwa [Polynomial.derivative_add] at hd)
    (congMod_refl (μ + 1) (h ^ (μ + 1)))
  have hS_inv : CongMod (μ + 1) ((1 - Polynomial.X) * S) 1 := ⟨-1, by
    calc (1 - Polynomial.X) * S - 1 = -((Polynomial.X - 1) * S) - 1 := by ring
      _ = -(Polynomial.X ^ (μ + 1) - 1) - 1 := by simp only [S]; rw [mul_geom_sum]
      _ = Polynomial.X ^ (μ + 1) * (-1) := by ring⟩
  have hgh : CongMod (μ + 1) (g * h) 1 := by
    rw [show g * h = ((1 - Polynomial.X) * S) ^ α * (ψ * invΨ) ^ r by
      simp only [g, h, mul_pow]; ring]
    simpa using congMod_mul (congMod_pow hS_inv α) (congMod_pow (congMod_mono (by omega) hψ_inv) r)
  have hh0 : (h ^ (μ + 1)).coeff 0 = 1 := by
    have hS0 : S.eval 0 = 1 := by
      dsimp only [S]
      rw [poly_eval_sum, Finset.sum_range_succ',
        Finset.sum_eq_zero fun k _ => by simp [Polynomial.eval_pow, zero_pow (Nat.succ_ne_zero k)],
        zero_add]
      simp
    have hψ_ev0 : ψ.eval 0 = 1 := by rw [← Polynomial.coeff_zero_eq_eval_zero, hψ0]
    rw [Polynomial.coeff_zero_eq_eval_zero]
    simp [h, hS0, hψ_ev0]
  have hrhs_second :
      (Polynomial.derivative (Polynomial.C (W.coeff (μ + 1)) * Polynomial.X ^ (μ + 1)) *
        h ^ (μ + 1)).coeff μ = W.coeff (μ + 1) * ((μ : ℚ) + 1) := by
    rw [Polynomial.derivative_C_mul, derivative_pow_eq, Polynomial.derivative_X,
      Nat.add_sub_cancel, mul_one, ← mul_assoc, ← Polynomial.C_mul,
      show Polynomial.C (W.coeff (μ + 1) * ((μ + 1 : ℕ) : ℚ)) * Polynomial.X ^ μ * h ^ (μ + 1) =
        Polynomial.X ^ μ * (Polynomial.C (W.coeff (μ + 1) * ((μ + 1 : ℕ) : ℚ)) * h ^ (μ + 1)) by
        ring, Polynomial.coeff_X_pow_mul']
    simp only [le_refl, ↓reduceIte, Nat.sub_self, Polynomial.coeff_C_mul, hh0, mul_one]
    push_cast
    ring
  set e := r - 1 - m % r
  have hm_mod_lt : m % r < r := Nat.mod_lt m hr
  have hm_div_mod : r * μ + m % r = m := Nat.div_add_mod m r
  have hexp_r : (m + 1) + e = r * (μ + 1) := by
    have hr_mul : r * (μ + 1) = r * μ + r := by ring
    dsimp [e]
    omega
  have hrhs_first : (Polynomial.derivative (invΨ ^ m) * h ^ (μ + 1)).coeff μ =
      -(m : ℚ) * (Polynomial.derivative ψ * (ψ ^ e * S ^ (α * (μ + 1)))).coeff μ := by
    rw [(congMod_iff_coeff (μ + 1) _ _).mp
      (congMod_derivative_pInv_pow hm hψ_inv hexp_r) μ (by omega),
      neg_mul, Polynomial.coeff_neg, Polynomial.coeff_C_mul, neg_mul]
  have hbalance : W.coeff (μ + 1) * ((μ : ℚ) + 1) =
      (m : ℚ) * (Polynomial.derivative ψ * (ψ ^ e * S ^ (α * (μ + 1)))).coeff μ := by
    have hcoeff := (congMod_iff_coeff (μ + 1) _ _).mp hderiv_eq μ (by omega)
    rw [lagrange_lhs_coeff_zero hgh c, add_mul, Polynomial.coeff_add, hrhs_first,
      hrhs_second] at hcoeff
    linarith
  have hK : 1 ≤ α * (μ + 1) := Nat.mul_pos hα (Nat.succ_pos μ)
  have hpos := mul_pos (Nat.cast_pos.mpr (by omega : 0 < m))
    (extremal_pos_term_pos (μ := μ) (e := e) hK hψ0 hψ_nonneg hψ1)
  exact (mul_pos_iff_of_pos_right (by positivity : (0 : ℚ) < (μ : ℚ) + 1)).mp (hbalance ▸ hpos)

/-! ### Mallows–Sloane extremal minimum-weight bounds -/

private theorem weightCount_eq_zero_of_lt {F : Type u} [CommRing F] [Fintype F] [DecidableEq F]
    {n w : ℕ} (C : Submodule F (Fin n → F)) [DecidablePred (· ∈ C)] (hw0 : w ≠ 0)
    (hmin : ∀ c ∈ C, c ≠ 0 → w < vecHammingWeight c) :
    weightCount C w = 0 := by
  rw [weightCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro c - ⟨hc, hcw⟩
  have hc0 : c ≠ 0 := by
    intro h0
    subst h0
    exact hw0 (by rw [← hcw, (vecHammingWeight_eq_zero_iff 0).mpr rfl])
  exact (ne_of_gt (hmin c hc hc0)) hcw

private theorem exists_codeword_of_weightCount_pos {F : Type u} [CommRing F] [Fintype F]
    [DecidableEq F] {n w : ℕ} (C : Submodule F (Fin n → F)) [DecidablePred (· ∈ C)]
    (hw0 : 0 < w) (hpos : 0 < weightCount C w) :
    ∃ c ∈ C, c ≠ 0 ∧ vecHammingWeight c = w := by
  rw [weightCount, Finset.card_pos] at hpos
  rcases hpos with ⟨c, hc⟩
  rw [Finset.mem_filter] at hc
  rcases hc with ⟨-, hcC, hcw⟩
  have hc0 : c ≠ 0 := by
    intro h0
    subst h0
    rw [(vecHammingWeight_eq_zero_iff 0).mpr rfl] at hcw
    omega
  exact ⟨c, hcC, hc0, hcw⟩

private noncomputable def substPow (s : ℕ) : Polynomial ℚ →+* Polynomial ℚ :=
  Polynomial.eval₂RingHom Polynomial.C (Polynomial.X ^ s)

private theorem coeff_substPow_mul {s : ℕ} (hs : 1 ≤ s) (p : Polynomial ℚ) (j : ℕ) :
    (substPow s p).coeff (s * j) = p.coeff j := by
  conv_lhs => rw [Polynomial.as_sum_range p]
  rw [map_sum, Polynomial.finsetSum_coeff]
  simp only [substPow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, ← pow_mul,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  rcases le_or_gt j p.natDegree with hj | hj
  · rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      have hne : s * j ≠ s * i := fun h => hij.symm ((Nat.mul_right_inj (by omega)).mp h)
      split_ifs with heq
      · exact absurd heq hne
      · simp
    · intro hj_mem
      exact absurd (Finset.mem_range.mpr (by omega)) hj_mem
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hj]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi_lt : i < p.natDegree + 1 := Finset.mem_range.mp hi
    have hne : s * j ≠ s * i := fun h => by
      have hij : j = i := (Nat.mul_right_inj (by omega)).mp h
      omega
    split_ifs with heq
    · exact absurd heq hne
    · simp

private noncomputable def homEv : MvPolynomial (Fin 2) ℤ →+* Polynomial (Polynomial ℚ) :=
  MvPolynomial.eval₂Hom (Int.castRingHom (Polynomial (Polynomial ℚ)))
    ![Polynomial.X, Polynomial.C Polynomial.X * Polynomial.X]

private theorem coeff_C_mul_X_pow_outer (A : Polynomial ℚ) (k m : ℕ) :
    (Polynomial.C A * (Polynomial.X : Polynomial (Polynomial ℚ)) ^ k).coeff m =
      if m = k then A else 0 := by
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  split_ifs <;> simp

private theorem coeff_homEv_homWeightEnum {F : Type u} [CommRing F] [Fintype F] [DecidableEq F]
    {n : ℕ} (C : Submodule F (Fin n → F)) [DecidablePred (· ∈ C)] :
    (homEv (homWeightEnum C)).coeff n =
      ∑ w ∈ range (n + 1), Polynomial.C (weightCount C w : ℚ) * Polynomial.X ^ w := by
  rw [homWeightEnum, map_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun w hw => ?_
  have hw_le : w ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hw)
  have hnw : n - w + w = n := Nat.sub_add_cancel hw_le
  have hterm :
      homEv (MvPolynomial.C (weightCount C w : ℤ) *
          MvPolynomial.X 0 ^ (n - w) * MvPolynomial.X 1 ^ w) =
        Polynomial.C (Polynomial.C (weightCount C w : ℚ) * Polynomial.X ^ w) *
          (Polynomial.X : Polynomial (Polynomial ℚ)) ^ n := by
    conv_lhs =>
      simp only [homEv, map_mul, map_pow, map_natCast, MvPolynomial.eval₂Hom_X',
        Matrix.cons_val_zero, Matrix.cons_val_one]
    have hcast :
        ((weightCount C w : ℕ) : Polynomial (Polynomial ℚ)) =
          Polynomial.C (Polynomial.C (weightCount C w : ℚ)) := by
      simp
    rw [hcast, mul_pow, ← map_pow Polynomial.C]
    calc Polynomial.C (Polynomial.C (weightCount C w : ℚ)) * Polynomial.X ^ (n - w) *
          (Polynomial.C (Polynomial.X ^ w) * Polynomial.X ^ w)
        = (Polynomial.C (Polynomial.C (weightCount C w : ℚ)) *
            Polynomial.C (Polynomial.X ^ w)) *
            (Polynomial.X ^ (n - w) * Polynomial.X ^ w) := by ring
      _ = Polynomial.C (Polynomial.C (weightCount C w : ℚ) * Polynomial.X ^ w) *
            Polynomial.X ^ n := by
          rw [← map_mul Polynomial.C, ← pow_add, hnw]
  rw [hterm, coeff_C_mul_X_pow_outer]
  simp

private theorem homEv_aeval_monomial_coeff {d r s : ℕ} (ψ_mv φ_mv : MvPolynomial (Fin 2) ℤ)
    (ψ_t φ_t : Polynomial ℚ) (v : Fin 2 →₀ ℕ) (a : ℤ) (N : ℕ)
    (hψ_ev : homEv ψ_mv = Polynomial.C (substPow s ψ_t) * Polynomial.X ^ d)
    (hφ_ev : homEv φ_mv = Polynomial.C (substPow s φ_t) * Polynomial.X ^ (d * r)) :
    (homEv ((MvPolynomial.aeval ![ψ_mv, φ_mv]) (MvPolynomial.monomial v a))).coeff N =
      if N = d * v 0 + d * r * v 1 then
        Polynomial.C (a : ℚ) * (substPow s ψ_t) ^ v 0 * (substPow s φ_t) ^ v 1
      else 0 := by
  have hv_prod : (v.prod fun n e => MvPolynomial.X n ^ e : MvPolynomial (Fin 2) ℤ) =
      MvPolynomial.X 0 ^ v 0 * MvPolynomial.X 1 ^ v 1 := by
    rw [Finsupp.prod_of_support_subset v (Finset.subset_univ v.support) _ (fun _ _ => pow_zero _),
      Fin.prod_univ_two]
  conv_lhs =>
    rw [MvPolynomial.monomial_eq, hv_prod]
    simp only [map_mul, map_pow, MvPolynomial.aeval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, eq_intCast, map_intCast, hψ_ev, hφ_ev]
  have hcast : (a : Polynomial (Polynomial ℚ)) = Polynomial.C (Polynomial.C (a : ℚ)) := by simp
  conv_lhs =>
    rw [hcast, mul_pow, mul_pow, ← map_pow Polynomial.C, ← map_pow Polynomial.C,
      ← pow_mul, ← pow_mul]
  have hgather :
      Polynomial.C (Polynomial.C (a : ℚ)) *
          (Polynomial.C (substPow s ψ_t ^ v 0) * Polynomial.X ^ (d * v 0) *
            (Polynomial.C (substPow s φ_t ^ v 1) * Polynomial.X ^ (d * r * v 1))) =
        Polynomial.C (Polynomial.C (a : ℚ) * substPow s ψ_t ^ v 0 * substPow s φ_t ^ v 1) *
          Polynomial.X ^ (d * v 0 + d * r * v 1) := by
    calc _ = (Polynomial.C (Polynomial.C (a : ℚ)) * Polynomial.C (substPow s ψ_t ^ v 0) *
              Polynomial.C (substPow s φ_t ^ v 1)) *
              (Polynomial.X ^ (d * v 0) * Polynomial.X ^ (d * r * v 1)) := by ring
      _ = _ := by rw [← map_mul Polynomial.C, ← map_mul Polynomial.C, ← pow_add]
  rw [hgather, coeff_C_mul_X_pow_outer]

private theorem coeff_homEv_aeval_gleason {d m r s : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r)
    (ψ_mv φ_mv P : MvPolynomial (Fin 2) ℤ) (ψ_t φ_t : Polynomial ℚ)
    (hψ_ev : homEv ψ_mv = Polynomial.C (substPow s ψ_t) * Polynomial.X ^ d)
    (hφ_ev : homEv φ_mv = Polynomial.C (substPow s φ_t) * Polynomial.X ^ (d * r)) :
    (homEv (MvPolynomial.aeval ![ψ_mv, φ_mv] P)).coeff (d * m) =
      substPow s
        (∑ b ∈ range (m / r + 1),
          Polynomial.C (P.coeff (Finsupp.equivFunOnFinite.symm ![m - r * b, b]) : ℚ) *
            ψ_t ^ (m - r * b) * φ_t ^ b) := by
  classical
  conv_lhs => rw [MvPolynomial.as_sum P]
  rw [map_sum, map_sum, Polynomial.finsetSum_coeff,
    Finset.sum_congr rfl fun v _ =>
      homEv_aeval_monomial_coeff ψ_mv φ_mv ψ_t φ_t v (P.coeff v) (d * m) hψ_ev hφ_ev,
    ← Finset.sum_filter]
  set idx : ℕ → Fin 2 →₀ ℕ := fun b => Finsupp.equivFunOnFinite.symm ![m - r * b, b]
  have hidx0 (b) : idx b 0 = m - r * b := rfl
  have hidx1 (b) : idx b 1 = b := rfl
  have hrhs_expand :
      substPow s
          (∑ b ∈ range (m / r + 1),
            Polynomial.C (P.coeff (idx b) : ℚ) * ψ_t ^ (m - r * b) * φ_t ^ b) =
        ∑ b ∈ (range (m / r + 1)).filter (fun b => idx b ∈ P.support),
          Polynomial.C (P.coeff (idx b) : ℚ) *
            (substPow s ψ_t) ^ (m - r * b) * (substPow s φ_t) ^ b := by
    rw [map_sum]
    simp only [substPow, map_mul, map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs with hmem
    · rfl
    · simp [MvPolynomial.notMem_support_iff.mp hmem]
  rw [hrhs_expand]
  refine (Finset.sum_bij (fun b _ => idx b) ?_ ?_ ?_ fun _ _ => by rw [hidx0, hidx1]).symm
  · intro b hb
    rcases Finset.mem_filter.mp hb with ⟨hb_range, hb_supp⟩
    have hrb : r * b ≤ m := le_trans
      (Nat.mul_le_mul_left r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb_range)))
      (Nat.mul_div_le m r)
    refine Finset.mem_filter.mpr ⟨hb_supp, ?_⟩
    rw [hidx0, hidx1, mul_assoc d r b, ← Nat.mul_add, Nat.sub_add_cancel hrb]
  · intro b₁ _ b₂ _ heq
    simpa [hidx1] using congrArg (fun v : Fin 2 →₀ ℕ => v 1) heq
  · intro v hv
    rcases Finset.mem_filter.mp hv with ⟨hv_supp, hv_deg⟩
    have hm_eq : v 0 + r * v 1 = m := Nat.mul_left_cancel (by omega : 0 < d) (by
      calc d * (v 0 + r * v 1) = d * v 0 + d * r * v 1 := by ring
        _ = d * m := hv_deg.symm)
    have hv1_le : v 1 ≤ m / r := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; omega)
    have hidx_v : idx (v 1) = v := by
      ext i
      revert i
      refine Fin.forall_fin_two.mpr ⟨?_, rfl⟩
      rw [hidx0]
      omega
    refine ⟨v 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, hidx_v⟩
    rwa [hidx_v]

private theorem minWeight_le_of_gleason {F : Type u} [CommRing F] [Fintype F] [DecidableEq F]
    {n d m r s α : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) (hr : 1 ≤ r) (hs : 1 ≤ s) (hα : 1 ≤ α)
    (hn : n = d * m) (hbound : s * (m / r + 1) ≤ n)
    (C : Submodule F (Fin n → F)) [DecidablePred (· ∈ C)]
    (ψ_mv φ_mv P : MvPolynomial (Fin 2) ℤ)
    (hP : homWeightEnum C = MvPolynomial.aeval ![ψ_mv, φ_mv] P)
    (ψ_t : Polynomial ℚ) (hψ0 : ψ_t.coeff 0 = 1) (hψ_nonneg : ∀ j, 0 ≤ ψ_t.coeff j)
    (hψ1 : 0 < ψ_t.coeff 1)
    (hψ_ev : homEv ψ_mv = Polynomial.C (substPow s ψ_t) * Polynomial.X ^ d)
    (hφ_ev :
      homEv φ_mv =
        Polynomial.C (substPow s (Polynomial.X * (1 - Polynomial.X) ^ α)) *
          Polynomial.X ^ (d * r)) :
    ∃ c ∈ C, c ≠ 0 ∧ vecHammingWeight c ≤ s * (m / r + 1) := by
  set φ_t : Polynomial ℚ := Polynomial.X * (1 - Polynomial.X) ^ α
  set coeffFn : ℕ → ℚ := fun b =>
    (P.coeff (Finsupp.equivFunOnFinite.symm ![m - r * b, b]) : ℚ)
  set W_t : Polynomial ℚ :=
    ∑ b ∈ range (m / r + 1), Polynomial.C (coeffFn b) * ψ_t ^ (m - r * b) * φ_t ^ b
  have hpoly_eq :
      ∑ w ∈ range (n + 1), Polynomial.C (weightCount C w : ℚ) * Polynomial.X ^ w =
        substPow s W_t := by
    have h1 := congrArg (fun Q => (homEv Q).coeff n) hP
    rw [coeff_homEv_homWeightEnum C] at h1
    rw [h1, hn, coeff_homEv_aeval_gleason hd hr ψ_mv φ_mv P ψ_t φ_t hψ_ev hφ_ev]
  have hWt_coeff : ∀ j, s * j ≤ n → W_t.coeff j = (weightCount C (s * j) : ℚ) := by
    intro j hsj
    rw [← coeff_substPow_mul hs W_t j, ← hpoly_eq, Polynomial.finsetSum_coeff,
    Finset.sum_eq_single (s * j)]
    · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      simp
    · intro w _ hws
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      split_ifs with heq
      · exact absurd heq.symm hws
      · simp
    · intro hmem
      exact absurd (Finset.mem_range.mpr (by omega)) hmem
  have hc0 : coeffFn 0 = 1 := by
    have hW0_wt : W_t.coeff 0 = 1 := by
      rw [hWt_coeff 0 (by simp), Nat.mul_zero, weightCount_zero C]
      norm_num
    rw [Polynomial.coeff_zero_eq_eval_zero] at hW0_wt
    simp only [W_t] at hW0_wt
    rw [poly_eval_sum, Finset.sum_range_succ'] at hW0_wt
    have hφ0 : φ_t.eval 0 = 0 := by simp [φ_t]
    have hψ_ev0 : ψ_t.eval 0 = 1 := by rw [← Polynomial.coeff_zero_eq_eval_zero, hψ0]
    have htail :
        ∑ k ∈ range (m / r),
            (Polynomial.C (coeffFn (k + 1)) * ψ_t ^ (m - r * (k + 1)) * φ_t ^ (k + 1)).eval 0 =
          0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      simp [hφ0]
    rw [htail, zero_add] at hW0_wt
    simpa [hψ_ev0] using hW0_wt
  by_cases hex : ∃ c ∈ C, c ≠ 0 ∧ vecHammingWeight c ≤ s * (m / r + 1)
  · exact hex
  · have hmin : ∀ c ∈ C, c ≠ 0 → s * (m / r + 1) < vecHammingWeight c := by
      intro c hcC hc0_ne
      by_contra hle
      exact hex ⟨c, hcC, hc0_ne, Nat.not_lt.mp hle⟩
    have hvanish : ∀ j ∈ Icc 1 (m / r), W_t.coeff j = 0 := by
      intro j hj
      rcases Finset.mem_Icc.mp hj with ⟨hj1, hj_le⟩
      have hsj_lt : s * j < s * (m / r + 1) :=
        Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      have hsj_le_n : s * j ≤ n := le_trans (Nat.le_of_lt hsj_lt) hbound
      have hsj_ne : s * j ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
      have hmin_j : ∀ c ∈ C, c ≠ 0 → s * j < vecHammingWeight c :=
        fun c hcC hc0_ne => lt_trans hsj_lt (hmin c hcC hc0_ne)
      rw [hWt_coeff j hsj_le_n, weightCount_eq_zero_of_lt C hsj_ne hmin_j]
      norm_num
    have hpos_rat : 0 < W_t.coeff (m / r + 1) :=
      extremal_coeff_pos hm hr hα ψ_t hψ0 hψ_nonneg hψ1 coeffFn hc0 hvanish
    rw [hWt_coeff (m / r + 1) hbound] at hpos_rat
    have hpos_nat : 0 < weightCount C (s * (m / r + 1)) := Nat.cast_pos.mp hpos_rat
    have hs_pos : 0 < s * (m / r + 1) := Nat.mul_pos (by omega) (Nat.succ_pos _)
    rcases exists_codeword_of_weightCount_pos C hs_pos hpos_nat with ⟨c, hcC, hc0_ne, hcw⟩
    exact ⟨c, hcC, hc0_ne, le_of_eq hcw⟩

private theorem mallows_sloane_from_quad {F : Type u} [CommRing F] [Fintype F] [DecidableEq F]
    {d m r s α : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) (hr : 1 ≤ r) (hs : 1 ≤ s) (hα : 1 ≤ α)
    (hbound : s * (m / r + 1) ≤ d * m) (C : Submodule F (Fin (d * m) → F))
    [DecidablePred (· ∈ C)] (ψ_mv φ_mv P : MvPolynomial (Fin 2) ℤ)
    (hP : homWeightEnum C = MvPolynomial.aeval ![ψ_mv, φ_mv] P)
    {a b : ℚ} (ha : 0 < a) (hb : 0 ≤ b)
    (hψ_ev : homEv ψ_mv =
      Polynomial.C (substPow s
          (1 + Polynomial.C a * Polynomial.X + Polynomial.C b * Polynomial.X ^ 2)) *
        Polynomial.X ^ d)
    (hφ_ev : homEv φ_mv =
      Polynomial.C (substPow s (Polynomial.X * (1 - Polynomial.X) ^ α)) *
        Polynomial.X ^ (d * r)) :
    ∃ c ∈ C, c ≠ 0 ∧ vecHammingWeight c ≤ s * (d * m / (d * r)) + s := by
  have hdiv : d * m / (d * r) = m / r := Nat.mul_div_mul_left m r hd
  rw [hdiv, show s * (m / r) + s = s * (m / r + 1) by ring]
  set ψ_t : Polynomial ℚ := 1 + Polynomial.C a * Polynomial.X + Polynomial.C b * Polynomial.X ^ 2
  have hψ0 : ψ_t.coeff 0 = 1 := by simp [ψ_t, Polynomial.coeff_X_pow]
  have hψ_nonneg (j : ℕ) : 0 ≤ ψ_t.coeff j := by
    simp only [ψ_t, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_X_pow]
    split_ifs <;> linarith
  have hψ1 : 0 < ψ_t.coeff 1 := by
    simpa [ψ_t, Polynomial.coeff_one, Polynomial.coeff_X_pow] using ha
  exact minWeight_le_of_gleason hd hm hr hs hα rfl hbound C ψ_mv φ_mv P hP ψ_t hψ0 hψ_nonneg
    hψ1 hψ_ev hφ_ev

/-- Mallows–Sloane extremal minimum-weight bound for Type II codes (Mallows–Sloane 1973): if
`8 ≤ n`, every Type II code has a nonzero codeword of weight at most `4 * (n / 24) + 4`. -/
theorem mallows_sloane_typeII_minWeight_le {n : ℕ} (hn : 8 ≤ n)
    (C : Submodule (ZMod 2) (Fin n → ZMod 2)) (hC : IsTypeIICode C) :
    ∃ c ∈ C, c ≠ 0 ∧ vecHammingWeight c ≤ 4 * (n / 24) + 4 := by
  classical
  obtain ⟨⟨m, rfl⟩, ⟨P, hP, -⟩, -⟩ := gleason_typeII C hC
  refine mallows_sloane_from_quad (d := 8) (r := 3) (s := 4) (α := 4)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) C gleasonPsi8 gleasonPhi24
    P hP (a := 14) (b := 1) (by norm_num) (by norm_num) ?_ ?_
  · simp only [homEv, gleasonPsi8, substPow, map_add, map_mul, map_pow, map_one,
      MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero, Matrix.cons_val_one,
      Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, map_ofNat]
    ring
  · simp only [homEv, gleasonPhi24, substPow, map_sub, map_mul, map_pow, map_one,
      MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero, Matrix.cons_val_one,
      Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    ring

/-- Mallows–Sloane extremal minimum-weight bound for Type I binary self-dual codes
(Mallows–Sloane 1973): if `2 ≤ n`, every binary self-dual code has a nonzero codeword of weight
at most `2 * (n / 8) + 2`. -/
theorem mallows_sloane_typeI_minWeight_le {n : ℕ} (hn : 2 ≤ n)
    (C : Submodule (ZMod 2) (Fin n → ZMod 2)) (hC : IsSelfDualCode C) :
    ∃ c ∈ C, c ≠ 0 ∧ vecHammingWeight c ≤ 2 * (n / 8) + 2 := by
  classical
  obtain ⟨⟨m, rfl⟩, -, ⟨P, hP, -⟩, -⟩ := gleason_typeI C hC
  refine mallows_sloane_from_quad (d := 2) (r := 4) (s := 2) (α := 2)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) C gleasonPsi2 gleasonPhi8
    P hP (a := 1) (b := 0) (by norm_num) (by norm_num) ?_ ?_
  · simp only [homEv, gleasonPsi2, substPow, map_add, map_mul, map_pow, map_one, map_zero,
      MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero, Matrix.cons_val_one,
      Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    ring
  · simp only [homEv, gleasonPhi8, substPow, map_sub, map_mul, map_pow, map_one,
      MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero, Matrix.cons_val_one,
      Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    ring

/-- Mallows–Sloane extremal minimum-weight bound for Type III ternary self-dual codes
(Mallows–Sloane 1973): if `4 ≤ n`, every ternary self-dual code has a nonzero codeword of weight
at most `3 * (n / 12) + 3`. -/
theorem mallows_sloane_typeIII_minWeight_le {n : ℕ} (hn : 4 ≤ n)
    (C : Submodule (ZMod 3) (Fin n → ZMod 3)) (hC : IsSelfDualCode C) :
    ∃ c ∈ C, c ≠ 0 ∧ vecHammingWeight c ≤ 3 * (n / 12) + 3 := by
  classical
  obtain ⟨⟨m, rfl⟩, -, ⟨P, hP, -⟩, -⟩ := gleason_typeIII C hC
  refine mallows_sloane_from_quad (d := 4) (r := 3) (s := 3) (α := 3)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) C gleasonPsi4 gleasonPhi12
    P hP (a := 8) (b := 0) (by norm_num) (by norm_num) ?_ ?_
  · simp only [homEv, gleasonPsi4, substPow, map_add, map_mul, map_pow, map_one, map_zero,
      MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero, Matrix.cons_val_one,
      Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, map_ofNat]
    ring
  · simp only [homEv, gleasonPhi12, substPow, map_sub, map_mul, map_pow, map_one,
      MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero, Matrix.cons_val_one,
      Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    ring

end Cslib.Code.MacWilliamsGleason
