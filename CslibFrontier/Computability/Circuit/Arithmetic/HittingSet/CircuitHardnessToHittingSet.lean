/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.Determinant
public import CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.Defs
public import CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.NWDesign
public import CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.NWGenerator
public import CslibFrontier.Computability.Circuit.Arithmetic.RootCircuit
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Hardness of multilinear polynomials and the permanent gives hitting sets for arithmetic circuits

Over a field `K` of characteristic zero, superpolynomial arithmetic circuit lower bounds for a
multilinear polynomial yield subexponential hitting sets (`IsHittingSet`) for general arithmetic
circuits (`HasCircuit`), formalizing the non-uniform algebraic black-box hitting-set step after
Kabanets and Impagliazzo [KabanetsImpagliazzo2004] (with the root-extraction step supplied by
`exists_circuit_of_root`, parallel to `HardnessToHittingSet` for constant-depth formulas).

## Mathematical results

1. **General-circuit hybrid argument (`exists_circuit_root_of_generator_vanishing`).** If a
   multilinear polynomial `f` of degree at most `e` in `m` variables is fed through a
   Nisan–Wigderson design `S` of `n` blocks with pairwise intersections at most `a`, and a nonzero
   polynomial `P` of degree at most `d` with a circuit of size at most `s` vanishes at
   `nwGenerator f S`, then `exists_hybrid_of_generator_vanishing` produces a nonzero `Q` in `m + 1`
   variables of degree at most `d * (e + 1)` and circuit size at most `s + n * (2 ^ a * (a + 2))`
   satisfying `Q(y, f(y)) = 0`.
2. **Hardness-to-hitting-set for general circuits
   (`isHittingSet_generatorHittingSet_of_not_hasCircuit`).**
   In characteristic zero, combining the hybrid argument with `exists_circuit_of_root` shows that
   if `f` has no arithmetic circuit of size `kiCost n a s d e`, then
   `generatorHittingSet f S (d * e)` hits every nonzero `n`-variate polynomial of degree at most
   `d` and circuit size at most `s`.
3. **Permanent hardness to subexponential hitting sets
   (`eventually_isHittingSet_kiHittingSet_of_permanentHard`,
   `frequently_isHittingSet_kiHittingSet_of_not_mem_VP`).** Instantiating `f` with the generic
   `m × m` permanent `(permFamily K).poly m` at `m = kiSeed ε s = ⌈s ^ (min ε 1 / 5)⌉₊` and `S`
   with the prime-field Reed–Solomon design `nwDesign (m * m) n`:
   * under almost-everywhere superpolynomial permanent hardness (`PermanentHard K`), for every
     `ε > 0` and all sufficiently large `s` (`∀ᶠ s in atTop`), the hitting set
     `kiHittingSet K ε s n` has at most `2 ^ (s ^ ε)` points and hits every nonzero polynomial in
     `n ≤ s` variables of degree at most `s` and circuit size at most `s`;
   * under standard Valiant non-membership `permFamily K ∉ VP K` alone (infinitely-often
     superpolynomial hardness), the same size and hitting-set guarantees hold for infinitely many
     `s` (`∃ᶠ s in atTop`).

## Scope and model conventions

* Arithmetic circuits use `Cslib.Circuits.arithSignature K` (binary `+` and `×`, plus constant
  gates, all counted in `Circuit.size`).
* Only set cardinality (`#(kiHittingSet K ε s n) ≤ 2 ^ (s ^ ε)`) and the black-box hitting property
  (`IsHittingSet`) are formalized; `kiSeed` and `kiHittingSet` are `noncomputable` definitions, and
  uniform Turing/Word-RAM deterministic PIT time complexity is not modeled here.

## Main definitions

* `Cslib.Circuits.Arithmetic.kiCost`: circuit-size threshold required of the hard polynomial.
* `Cslib.Circuits.Arithmetic.PermanentHard`: almost-everywhere superpolynomial arithmetic circuit
  hardness of `permFamily K`.
* `Cslib.Circuits.Arithmetic.kiSeed`, `Cslib.Circuits.Arithmetic.kiHittingSet`: the seed dimension
  `⌈s ^ (min ε 1 / 5)⌉₊` and the Nisan–Wigderson permanent hitting set.

## Main results

* `Cslib.Circuits.Arithmetic.exists_circuit_root_of_generator_vanishing`: the hybrid argument for
  general arithmetic circuits.
* `Cslib.Circuits.Arithmetic.isHittingSet_generatorHittingSet_of_not_hasCircuit`: multilinear
  circuit hardness gives a hitting set for bounded-size, bounded-degree circuits.
* `Cslib.Circuits.Arithmetic.degreeOf_permanent_genericMatrix_le`: multilinearity of the generic
  permanent.
* `Cslib.Circuits.Arithmetic.PermanentHard.permFamily_not_mem_VP`: `PermanentHard K` implies
  `permFamily K ∉ VP K`.
* `Cslib.Circuits.Arithmetic.eventually_isHittingSet_kiHittingSet_of_permanentHard`: non-uniform
  black-box hitting-set step after [KabanetsImpagliazzo2004] from `PermanentHard K`.
* `Cslib.Circuits.Arithmetic.frequently_isHittingSet_kiHittingSet_of_not_mem_VP`: infinitely-often
  non-uniform black-box hitting-set step after [KabanetsImpagliazzo2004] from `permFamily K ∉ VP K`.

## References

* [V. Kabanets, R. Impagliazzo, *Derandomizing Polynomial Identity Tests Means Proving Circuit
  Lower Bounds*][KabanetsImpagliazzo2004]
* [E. Kaltofen, *Factorization of Polynomials Given by Straight-Line Programs*][Kaltofen1989]
* [N. Nisan, A. Wigderson, *Hardness vs Randomness*][NisanWigderson1994]
-/

public section

namespace Cslib.Circuits.Arithmetic

open Filter Finset MvPolynomial

universe u

/-- The circuit-size bound that the multilinear seed polynomial must exceed in
`isHittingSet_generatorHittingSet_of_not_hasCircuit`, for `n` blocks of pairwise overlap at most
`a`, target circuits of size `s` and degree `d`, and seed degree at most `e`. -/
@[expose] def kiCost (n a s d e : ℕ) : ℕ :=
  (s + n * (2 ^ a * (a + 2)) + d * (e + 1) + 2) ^ 18

/-! ### General-circuit hybrid argument and hitting sets from multilinear hardness -/

/-- **The Kabanets–Impagliazzo hybrid argument for general arithmetic circuits**
[KabanetsImpagliazzo2004]. If `f` is multilinear of total degree at most `e`, any two blocks of `S`
share at most `a` seed variables, and a nonzero polynomial `P` of total degree at most `d` with a
circuit of size at most `s` vanishes at `nwGenerator f S`, then there is a nonzero polynomial `Q`
in `m + 1` variables of total degree at most `d * (e + 1)` and circuit size at most
`s + n * (2 ^ a * (a + 2))` that vanishes when `f` is substituted for its last variable. -/
theorem exists_circuit_root_of_generator_vanishing {K : Type u} [Field K] [Infinite K]
    {L : Type*} [DecidableEq L] {m n a s d e : ℕ}
    {f : MvPolynomial (Fin m) K} (hmul : ∀ i, f.degreeOf i ≤ 1) (he : f.totalDegree ≤ e)
    {S : Fin n → (Fin m ↪ L)} (hS : ∀ i j, i ≠ j → #(univ.map (S i) ∩ univ.map (S j)) ≤ a)
    {P : MvPolynomial (Fin n) K} (hP0 : P ≠ 0) (hP : HasCircuit P s) (hd : P.totalDegree ≤ d)
    (hvan : aeval (nwGenerator f S) P = 0) :
    ∃ Q : MvPolynomial (Fin (m + 1)) K,
      Q ≠ 0 ∧ HasCircuit Q (s + n * (2 ^ a * (a + 2))) ∧
      Q.totalDegree ≤ d * (e + 1) ∧ aeval (Fin.lastCases f X) Q = 0 := by
  obtain ⟨G, hne, hroot, hG⟩ := exists_hybrid_of_generator_vanishing hmul hS hP0 hvan
  refine ⟨aeval G P, hne, hP.aeval G fun j => ?_, ?_, hroot⟩
  · rcases (hG j).2 with ⟨h1, h2⟩ | ⟨x, hx⟩ | ⟨c, hc⟩
    · exact HasCircuit.ofSparse (G j) h1 h2 Nat.one_le_two_pow
    · exact hx ▸ (HasCircuit.X x).mono (Nat.zero_le _)
    · exact hc ▸ (HasCircuit.C c).mono (Nat.mul_pos (Nat.two_pow_pos a) (Nat.succ_pos _))
  · exact (totalDegree_aeval_le_mul (fun j => (hG j).1.trans (Nat.succ_le_succ he)) P).trans
      (Nat.mul_le_mul_right (e + 1) hd)

/-- **Hardness of a multilinear polynomial gives hitting sets for general arithmetic circuits**
(black-box generator hitting-set step after [KabanetsImpagliazzo2004]). Over a field `K` of
characteristic zero, if a multilinear polynomial `f` of total degree at most `e` has no circuit of
size `kiCost n a s d e`, and the blocks of `S` pairwise share at most `a` seed variables, then
`generatorHittingSet f S (d * e)` hits every nonzero polynomial in `n` variables of total degree at
most `d` with a circuit of size at most `s`. -/
theorem isHittingSet_generatorHittingSet_of_not_hasCircuit {K : Type u} [Field K] [CharZero K]
    {L : Type*} [Fintype L] [DecidableEq L] {m n a s d e : ℕ}
    {f : MvPolynomial (Fin m) K} (hmul : ∀ i, f.degreeOf i ≤ 1) (he : f.totalDegree ≤ e)
    {S : Fin n → (Fin m ↪ L)} (hS : ∀ i j, i ≠ j → #(univ.map (S i) ∩ univ.map (S j)) ≤ a)
    (hf : ¬ HasCircuit f (kiCost n a s d e)) :
    IsHittingSet (generatorHittingSet f S (d * e))
      {P : MvPolynomial (Fin n) K | HasCircuit P s ∧ P.totalDegree ≤ d} := by
  rintro P ⟨hPc, hd⟩ hP0
  by_cases hvan : aeval (nwGenerator f S) P = 0
  · exfalso
    have : Infinite K := Infinite.of_injective Nat.cast Nat.cast_injective
    obtain ⟨Q, hQ0, hQc, hQd, hroot⟩ :=
      exists_circuit_root_of_generator_vanishing hmul he hS hP0 hPc hd hvan
    exact hf (exists_circuit_of_root hQ0 hQc hQd hroot)
  · exact exists_mem_generatorHittingSet_of_aeval_ne_zero he hd hvan

/-! ### Permanent multilinearity and superpolynomial hardness -/

/-- Every entry variable has degree at most `1` in the generic `m × m` permanent. -/
theorem degreeOf_permanent_genericMatrix_le {K : Type u} [CommSemiring K]
    (m : ℕ) (k : Fin (m * m)) :
    ((genericMatrix K m).permanent).degreeOf k ≤ 1 := by
  classical
  rcases subsingleton_or_nontrivial K with hsub | _
  · simp [Subsingleton.elim ((genericMatrix K m).permanent) 0]
  rw [Matrix.permanent]
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun σ _ => ?_)
  refine (degreeOf_prod_le _ _ _).trans ?_
  simp only [genericMatrix, Matrix.of_apply, degreeOf_X, Finset.sum_boole, Nat.cast_id]
  refine Finset.card_le_one.2 fun i hi j hj => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
  exact (Prod.ext_iff.1 (finProdFinEquiv.injective (hi.symm.trans hj))).2

/-- **Almost-everywhere superpolynomial circuit hardness of the permanent** over `K`: for every
exponent `C`, for all sufficiently large `m`, the generic `m × m` permanent `(permFamily K).poly m`
has no arithmetic circuit over `K` with at most `m ^ C` gates.

This strengthens `permFamily K ∉ VP K` (`PermanentHard.permFamily_not_mem_VP`), which requires
exceeding `m ^ C` infinitely often (`∃ᶠ m`), to an eventual lower bound (`∀ᶠ m in atTop`). -/
@[expose] def PermanentHard (K : Type u) [CommSemiring K] : Prop :=
  ∀ C : ℕ, ∀ᶠ m in atTop, ¬ HasCircuit ((permFamily K).poly m) (m ^ C)

/-- Almost-everywhere superpolynomial hardness of `permFamily K` implies `permFamily K ∉ VP K`. -/
theorem PermanentHard.permFamily_not_mem_VP {K : Type u} [CommSemiring K]
    (hP : PermanentHard K) : permFamily K ∉ VP K := by
  rintro ⟨-, c, ⟨C, hC⟩, hpoly⟩
  obtain ⟨m, hmC, hmH⟩ := (hC.and (hP C)).exists
  exact hmH ⟨c m, hpoly m, hmC⟩

private theorem frequently_not_hasCircuit_of_not_mem_VP {K : Type u} [CommRing K]
    (hVP : permFamily K ∉ VP K) (C : ℕ) :
    ∃ᶠ m in atTop, ¬ HasCircuit ((permFamily K).poly m) (m ^ C) := by
  by_contra h
  rw [Filter.not_frequently] at h
  simp only [not_not] at h
  have hex (m : ℕ) : ∃ c : Circuit (arithSignature K) ((permFamily K).vars m) 1,
      c.polynomial 0 = (permFamily K).poly m ∧
      (HasCircuit ((permFamily K).poly m) (m ^ C) → c.size ≤ m ^ C) := by
    by_cases hm : HasCircuit ((permFamily K).poly m) (m ^ C)
    · obtain ⟨c, hc, hs⟩ := hm
      exact ⟨c, hc, fun _ => hs⟩
    · set q := (permFamily K).poly m
      obtain ⟨c, hc, -⟩ :=
        HasCircuit.ofSparse q (le_max_right 1 #q.support) le_rfl (le_max_left 1 _)
      exact ⟨c, hc, fun hm' => (hm hm').elim⟩
  choose c hpoly hsize using hex
  exact hVP ⟨isPFamily_permFamily, c, ⟨C, h.mono fun m hm => hsize m hm⟩, hpoly⟩

/-! ### Permanent Nisan–Wigderson hitting set and asymptotic parameter bounds -/

/-- The permanent dimension `m = ⌈s ^ (min ε 1 / 5)⌉₊` used by `kiHittingSet`. -/
@[expose] noncomputable def kiSeed (ε : ℝ) (s : ℕ) : ℕ :=
  ⌈(s : ℝ) ^ (min ε 1 / 5)⌉₊

/-- The **Kabanets–Impagliazzo hitting set** [KabanetsImpagliazzo2004]: the values of the
Nisan–Wigderson generator built from the generic `m × m` permanent (`m = kiSeed ε s`) and the
prime-field Reed–Solomon design `nwDesign (m * m) n`, evaluated on the grid `{0, …, s * m} ^ L`. -/
@[expose] noncomputable def kiHittingSet (K : Type u) [CommRing K] (ε : ℝ) (s n : ℕ) :
    Finset (Fin n → K) :=
  generatorHittingSet ((permFamily K).poly (kiSeed ε s))
    (nwDesign (kiSeed ε s * kiSeed ε s) n) (s * kiSeed ε s)

private theorem kiDelta_pos {ε : ℝ} (hε : 0 < ε) : 0 < min ε 1 / 5 := by
  have := lt_min hε one_pos
  positivity

private theorem rpow_le_kiSeed (ε : ℝ) (s : ℕ) : (s : ℝ) ^ (min ε 1 / 5) ≤ kiSeed ε s :=
  Nat.le_ceil _

private theorem kiSeed_lt (ε : ℝ) (s : ℕ) : (kiSeed ε s : ℝ) < (s : ℝ) ^ (min ε 1 / 5) + 1 :=
  Nat.ceil_lt_add_one (by positivity)

private theorem kiSeed_le {ε : ℝ} {s : ℕ} (hs : 1 ≤ s) : kiSeed ε s ≤ s := by
  refine Nat.ceil_le.2 ?_
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  calc (s : ℝ) ^ (min ε 1 / 5) ≤ (s : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hs' (by linarith [min_le_right ε 1])
    _ = s := Real.rpow_one _

private theorem tendsto_kiSeed {ε : ℝ} (hε : 0 < ε) : Tendsto (kiSeed ε) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  have h := ((tendsto_rpow_atTop (kiDelta_pos hε)).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop (b : ℝ)
  filter_upwards [h] with s hs
  exact_mod_cast hs.trans (rpow_le_kiSeed ε s)

private theorem nw_hybrid_term_le {n s : ℕ} (hn : n ≤ s) :
    n * (2 ^ Nat.log 2 n * (Nat.log 2 n + 2)) ≤ s * s * (s + 2) := by
  have h2 : n * 2 ^ Nat.log 2 n ≤ s * s := by
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · simp
    · exact Nat.mul_le_mul hn ((Nat.pow_log_le_self 2 hn0.ne').trans hn)
  have hlog : Nat.log 2 n + 2 ≤ s + 2 := by
    have := Nat.log_le_self 2 n
    omega
  rw [← mul_assoc]
  exact Nat.mul_le_mul h2 hlog

private theorem kiCost_le {n s m : ℕ} (hn : n ≤ s) (hm : m ≤ s) (hs : 8 ≤ s) :
    kiCost n (Nat.log 2 n) s s m ≤ s ^ 72 := by
  rw [kiCost, show (72 : ℕ) = 4 * 18 by rfl, pow_mul]
  refine Nat.pow_le_pow_left ?_ 18
  have h3 := nw_hybrid_term_le hn
  have h4 : s * (m + 1) ≤ s * (s + 1) := Nat.mul_le_mul_left _ (by omega)
  have h5 : s + s * s * (s + 2) + s * (s + 1) + 2 ≤ s ^ 4 := by
    have : 8 * (s * s * s) ≤ s * (s * s * s) := Nat.mul_le_mul_right _ hs
    nlinarith
  omega

private theorem pow_le_kiSeed_pow {ε : ℝ} (hε : 0 < ε) (A : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    s ^ A ≤ kiSeed ε s ^ ⌈(A : ℝ) / (min ε 1 / 5)⌉₊ := by
  set δ := min ε 1 / 5
  have hδ : 0 < δ := kiDelta_pos hε
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hC : (A : ℝ) ≤ δ * ⌈(A : ℝ) / δ⌉₊ := by
    have := Nat.le_ceil ((A : ℝ) / δ)
    rw [div_le_iff₀ hδ] at this
    linarith
  have key : (s : ℝ) ^ (A : ℕ) ≤ (kiSeed ε s : ℝ) ^ ⌈(A : ℝ) / δ⌉₊ := by
    calc (s : ℝ) ^ (A : ℕ) = (s : ℝ) ^ (A : ℝ) := (Real.rpow_natCast _ A).symm
      _ ≤ (s : ℝ) ^ (δ * ⌈(A : ℝ) / δ⌉₊) := Real.rpow_le_rpow_of_exponent_le hs' hC
      _ = ((s : ℝ) ^ δ) ^ ⌈(A : ℝ) / δ⌉₊ := by
          rw [Real.rpow_mul (by positivity), Real.rpow_natCast]
      _ ≤ (kiSeed ε s : ℝ) ^ ⌈(A : ℝ) / δ⌉₊ :=
          pow_le_pow_left₀ (by positivity) (rpow_le_kiSeed ε s) _
  exact_mod_cast key

private theorem card_designUniverse_sq_le (m : ℕ) :
    Fintype.card (DesignUniverse (m * m)) ≤ 4 * (m + 1) ^ 4 := by
  refine (card_designUniverse_le (m * m)).trans ?_
  nlinarith

private theorem grid_exp_le {ε : ℝ} (hε : 0 < ε) {s : ℕ} (hs2 : 2 ≤ s)
    (hlogx : Real.log (s : ℝ) ≤ Real.log 2 / 1000 * (s : ℝ) ^ (min ε 1 / 5)) :
    ((4 * (kiSeed ε s + 1) ^ 4 : ℕ) : ℝ) * Real.log ((s * kiSeed ε s + 1 : ℕ) : ℝ) ≤
      Real.log 2 * (s : ℝ) ^ ε := by
  set δ := min ε 1 / 5
  set m := kiSeed ε s
  set x : ℝ := (s : ℝ)
  set u : ℝ := x ^ δ with hudef
  have hδ : 0 < δ := kiDelta_pos hε
  have hx1 : (1 : ℝ) ≤ x := by simp only [x]; exact_mod_cast (by omega : 1 ≤ s)
  have hu1 : 1 ≤ u := Real.one_le_rpow hx1 hδ.le
  have hy : ((s * m + 1 : ℕ) : ℝ) ≤ x ^ 3 := by
    have hms : m ≤ s := kiSeed_le (by omega)
    have : s * m + 1 ≤ s ^ 3 := by
      have : s * m ≤ s * s := Nat.mul_le_mul_left _ hms
      have : 2 * (s * s) ≤ s * (s * s) := Nat.mul_le_mul_right _ hs2
      nlinarith
    simp only [x]
    exact_mod_cast this
  have hlogy : Real.log ((s * m + 1 : ℕ) : ℝ) ≤ 3 * Real.log x := by
    calc Real.log ((s * m + 1 : ℕ) : ℝ) ≤ Real.log (x ^ 3) := Real.log_le_log (by positivity) hy
      _ = 3 * Real.log x := by rw [Real.log_pow]; norm_num
  have hN : ((4 * (m + 1) ^ 4 : ℕ) : ℝ) ≤ 324 * u ^ 4 := by
    have : (m : ℝ) + 1 ≤ 3 * u := by linarith [kiSeed_lt ε s]
    calc ((4 * (m + 1) ^ 4 : ℕ) : ℝ) = 4 * ((m : ℝ) + 1) ^ 4 := by push_cast; rfl
      _ ≤ 4 * (3 * u) ^ 4 := by gcongr
      _ = 324 * u ^ 4 := by ring
  have hu5 : u ^ 5 ≤ x ^ ε := by
    calc u ^ 5 = u ^ ((5 : ℕ) : ℝ) := (Real.rpow_natCast u 5).symm
      _ = x ^ (δ * 5) := by rw [Real.rpow_mul (by positivity), ← hudef]; norm_num
      _ ≤ x ^ ε := Real.rpow_le_rpow_of_exponent_le hx1 (by
          simp only [δ]; linarith [min_le_left ε 1])
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hl0 : 0 ≤ Real.log ((s * m + 1 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.le_add_left 1 (s * m))
  calc ((4 * (m + 1) ^ 4 : ℕ) : ℝ) * Real.log ((s * m + 1 : ℕ) : ℝ)
      ≤ 324 * u ^ 4 * (3 * (Real.log 2 / 1000 * u)) := by
        gcongr
        exact hlogy.trans (by gcongr)
    _ = 972 / 1000 * Real.log 2 * u ^ 5 := by ring
    _ ≤ Real.log 2 * x ^ ε := by
        have : 0 ≤ u ^ 5 := by positivity
        nlinarith

private theorem eventually_grid_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s : ℕ in atTop,
      ((s * kiSeed ε s + 1 : ℕ) : ℝ) ^ (4 * (kiSeed ε s + 1) ^ 4) ≤ 2 ^ ((s : ℝ) ^ ε) := by
  have hδ : 0 < min ε 1 / 5 := kiDelta_pos hε
  have hc : (0 : ℝ) < Real.log 2 / 1000 := by positivity
  have hlo := (isLittleO_log_rpow_atTop hδ).bound hc
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hlo, eventually_ge_atTop 2]
    with s hlog hs2
  have hx1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : 1 ≤ s)
  have hu1 : 1 ≤ (s : ℝ) ^ (min ε 1 / 5) := Real.one_le_rpow hx1 hδ.le
  have hlogx : Real.log (s : ℝ) ≤ Real.log 2 / 1000 * (s : ℝ) ^ (min ε 1 / 5) := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hx1),
      abs_of_nonneg (zero_le_one.trans hu1)] using hlog
  calc ((s * kiSeed ε s + 1 : ℕ) : ℝ) ^ (4 * (kiSeed ε s + 1) ^ 4)
      = Real.exp (((4 * (kiSeed ε s + 1) ^ 4 : ℕ) : ℝ) *
          Real.log ((s * kiSeed ε s + 1 : ℕ) : ℝ)) := by
        rw [← Real.log_pow, Real.exp_log (by positivity)]
    _ ≤ Real.exp (Real.log 2 * (s : ℝ) ^ ε) := Real.exp_le_exp.2 (grid_exp_le hε hs2 hlogx)
    _ = 2 ^ ((s : ℝ) ^ ε) := by rw [Real.rpow_def_of_pos two_pos]

private theorem isHittingSet_and_card_kiHittingSet {K : Type u} [Field K] [CharZero K]
    {ε : ℝ} (hε : 0 < ε) {s : ℕ} (hs8 : 8 ≤ s)
    (hgrid : ((s * kiSeed ε s + 1 : ℕ) : ℝ) ^ (4 * (kiSeed ε s + 1) ^ 4) ≤ 2 ^ ((s : ℝ) ^ ε))
    (hhard : ¬ HasCircuit ((permFamily K).poly (kiSeed ε s))
      (kiSeed ε s ^ ⌈(72 : ℝ) / (min ε 1 / 5)⌉₊))
    {n : ℕ} (hn : n ≤ s) :
    IsHittingSet (kiHittingSet K ε s n)
      {P : MvPolynomial (Fin n) K | HasCircuit P s ∧ P.totalDegree ≤ s} ∧
      (#(kiHittingSet K ε s n) : ℝ) ≤ 2 ^ ((s : ℝ) ^ ε) := by
  set m := kiSeed ε s
  refine ⟨isHittingSet_generatorHittingSet_of_not_hasCircuit
    (degreeOf_permanent_genericMatrix_le m) (totalDegree_permanent_genericMatrix_le m)
    (isDesign_nwDesign (m * m) n).2 (fun hc => hhard (hc.mono ?_)), ?_⟩
  · exact (kiCost_le hn (kiSeed_le (by omega)) hs8).trans (pow_le_kiSeed_pow hε 72 (by omega))
  · calc (#(kiHittingSet K ε s n) : ℝ)
        ≤ (((s * m + 1) ^ Fintype.card (DesignUniverse (m * m)) : ℕ) : ℝ) := by
          exact_mod_cast card_generatorHittingSet_le _ _ _
      _ ≤ ((s * m + 1 : ℕ) : ℝ) ^ (4 * (m + 1) ^ 4) := by
          push_cast
          exact pow_le_pow_right₀ (by norm_cast; omega) (card_designUniverse_sq_le m)
      _ ≤ 2 ^ ((s : ℝ) ^ ε) := hgrid

private theorem rpow_add_one_le {a r : ℝ} (ha1 : 1 ≤ a) (hr2 : 2 ≤ r) :
    a ^ r + 1 ≤ (a + 1) ^ r := by
  have ha0 : 0 < a := by linarith
  have hq1 : 1 ≤ (a + 1) / a := by rw [le_div_iff₀ ha0]; linarith
  have hpow := Real.rpow_le_rpow_of_exponent_le hq1 hr2
  rw [Real.rpow_two, Real.div_rpow (by positivity) ha0.le] at hpow
  have hmul : a ^ r * (((a + 1) / a) ^ 2) ≤ (a + 1) ^ r := by
    rwa [le_div_iff₀ (by positivity : 0 < a ^ r), mul_comm] at hpow
  have ha2_le : a ^ 2 ≤ a ^ r := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le ha1 hr2
  have hident : a ^ r * (((a + 1) / a) ^ 2) = a ^ r + (a ^ r / a ^ 2) * (2 * a + 1) := by
    field_simp [ha0.ne']
    ring
  have hquot1 : 1 ≤ a ^ r / a ^ 2 := (one_le_div (by positivity)).2 ha2_le
  have h3 : 1 ≤ (a ^ r / a ^ 2) * (2 * a + 1) := by nlinarith
  linarith

private theorem exists_kiSeed_eq {ε : ℝ} (hε : 0 < ε) {S₁ m : ℕ} (hm2 : 2 ≤ m)
    (hmS : kiSeed ε S₁ < m) : ∃ s ≥ S₁, kiSeed ε s = m := by
  set δ := min ε 1 / 5
  have hδ : 0 < δ := kiDelta_pos hε
  have hδ5 : δ ≤ 1 / 5 := div_le_div_of_nonneg_right (min_le_right ε 1) (by norm_num)
  set r := δ⁻¹
  have hr2 : (2 : ℝ) ≤ r := by
    have hr5 : (5 : ℝ) ≤ r := by
      rw [show (5 : ℝ) = (1 / 5 : ℝ)⁻¹ by norm_num]
      exact inv_anti₀ hδ hδ5
    linarith
  set a : ℝ := ((m - 1 : ℕ) : ℝ)
  have ha1 : 1 ≤ a := by simp only [a]; exact_mod_cast (by omega : 1 ≤ m - 1)
  have ha0 : 0 < a := zero_lt_one.trans_le ha1
  have ham : a + 1 = (m : ℝ) := by
    simp only [a]
    exact_mod_cast (show m - 1 + 1 = m by omega)
  let s : ℕ := ⌊a ^ r⌋₊ + 1
  have hs_gt : a ^ r < (s : ℝ) := by
    simp only [s, Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one (a ^ r)
  have hs_le : (s : ℝ) ≤ (a + 1) ^ r := by
    have hfl : (⌊a ^ r⌋₊ : ℝ) ≤ a ^ r := Nat.floor_le (by positivity)
    have hgap := rpow_add_one_le ha1 hr2
    simp only [s, Nat.cast_add, Nat.cast_one]
    linarith
  refine ⟨s, ?_, ?_⟩
  · have hS_le_a : (S₁ : ℝ) ^ δ ≤ a := by
      have hm1 : kiSeed ε S₁ ≤ m - 1 := by omega
      exact (rpow_le_kiSeed ε S₁).trans (by simp only [a]; exact_mod_cast hm1)
    have hS_le_ar : (S₁ : ℝ) ≤ a ^ r := by
      calc (S₁ : ℝ) = ((S₁ : ℝ) ^ δ) ^ r := by
            rw [← Real.rpow_mul (by positivity), mul_inv_cancel₀ hδ.ne', Real.rpow_one]
        _ ≤ a ^ r := Real.rpow_le_rpow (by positivity) hS_le_a (by positivity)
    have hlt : (S₁ : ℝ) < (s : ℝ) := hS_le_ar.trans_lt hs_gt
    exact le_of_lt (by exact_mod_cast hlt)
  · rw [kiSeed, Nat.ceil_eq_iff (by omega)]
    constructor
    · calc ((m - 1 : ℕ) : ℝ) = a := rfl
        _ = (a ^ r) ^ δ := by
            rw [← Real.rpow_mul ha0.le, inv_mul_cancel₀ hδ.ne', Real.rpow_one]
        _ < (s : ℝ) ^ δ := Real.rpow_lt_rpow (by positivity) hs_gt hδ
    · calc (s : ℝ) ^ δ ≤ ((a + 1) ^ r) ^ δ :=
            Real.rpow_le_rpow (by positivity) hs_le hδ.le
        _ = a + 1 := by
            rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hδ.ne', Real.rpow_one]
        _ = (m : ℝ) := ham

/-! ### Main Kabanets–Impagliazzo permanent-to-hitting-set theorems -/

/-- **Non-uniform black-box hitting-set step from `PermanentHard K`** after
[KabanetsImpagliazzo2004] (leaving uniform deterministic `DTIME` PIT open). Over a field `K` of
characteristic zero, if `PermanentHard K` holds, then for every `ε > 0` and all sufficiently large
`s`, `kiHittingSet K ε s n` has at most `2 ^ (s ^ ε)` points and hits every nonzero polynomial in
`n ≤ s` variables of total degree at most `s` computed by an arithmetic circuit with at most `s`
gates. -/
theorem eventually_isHittingSet_kiHittingSet_of_permanentHard {K : Type u} [Field K] [CharZero K]
    (hP : PermanentHard K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s : ℕ in atTop, ∀ n ≤ s,
      IsHittingSet (kiHittingSet K ε s n)
        {P : MvPolynomial (Fin n) K | HasCircuit P s ∧ P.totalDegree ≤ s} ∧
      (#(kiHittingSet K ε s n) : ℝ) ≤ 2 ^ ((s : ℝ) ^ ε) := by
  have hhard := (tendsto_kiSeed hε).eventually (hP ⌈(72 : ℝ) / (min ε 1 / 5)⌉₊)
  filter_upwards [hhard, eventually_grid_le hε, eventually_ge_atTop 8] with s hs hgrid hs8 n hn
  exact isHittingSet_and_card_kiHittingSet hε hs8 hgrid hs hn

/-- **Infinitely-often non-uniform black-box hitting-set step from `permFamily K ∉ VP K`** after
[KabanetsImpagliazzo2004] (leaving uniform deterministic `DTIME` PIT open). Over a field `K` of
characteristic zero, if `permFamily K ∉ VP K`, then for every `ε > 0` there are infinitely many `s`
such that for every `n ≤ s`, `kiHittingSet K ε s n` has at most `2 ^ (s ^ ε)` points and hits every
nonzero polynomial in `n` variables of total degree at most `s` computed by an arithmetic circuit
with at most `s` gates. -/
theorem frequently_isHittingSet_kiHittingSet_of_not_mem_VP {K : Type u} [Field K] [CharZero K]
    (hVP : permFamily K ∉ VP K) {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ s : ℕ in atTop, ∀ n ≤ s,
      IsHittingSet (kiHittingSet K ε s n)
        {P : MvPolynomial (Fin n) K | HasCircuit P s ∧ P.totalDegree ≤ s} ∧
      (#(kiHittingSet K ε s n) : ℝ) ≤ 2 ^ ((s : ℝ) ^ ε) := by
  have hfreq := frequently_not_hasCircuit_of_not_mem_VP hVP ⌈(72 : ℝ) / (min ε 1 / 5)⌉₊
  obtain ⟨Sgrid, hSgrid⟩ := eventually_atTop.1 (eventually_grid_le hε)
  rw [frequently_atTop] at hfreq ⊢
  intro S₀
  set S₁ := max (max S₀ Sgrid) 8
  obtain ⟨m, hm, hhard⟩ := hfreq (max 2 (kiSeed ε S₁ + 1))
  obtain ⟨s, hsS₁, hsm⟩ := exists_kiSeed_eq hε (le_of_max_le_left hm) (le_of_max_le_right hm)
  refine ⟨s, (le_max_left S₀ Sgrid).trans ((le_max_left _ 8).trans hsS₁), fun n hn => ?_⟩
  exact isHittingSet_and_card_kiHittingSet hε ((le_max_right _ 8).trans hsS₁)
    (hSgrid s ((le_max_right S₀ Sgrid).trans ((le_max_left _ 8).trans hsS₁)))
    (hsm.symm ▸ hhard) hn

end Cslib.Circuits.Arithmetic
