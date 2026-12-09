/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Polynomial.HankelVandermonde
public import CslibFrontier.Foundations.Data.Polynomial.LagrangeEval
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Vandermonde syndrome collision and total projection equivocation for 2-witness NP systems

Formalizes the quadratic cyclic-XOR 2-witness NP system `ℰ_{2NP, n₀}` over any field `F` (and
in particular every prime field `ZMod p`), together with an explicit Vandermonde power-sum
syndrome collision pair `(W_A, W_B)` whose bivariate Lagrange interpolation difference is
nonvanishing at **every** point of `F_257 × F_257` (`CT_106 L-007`).

For `n₀ ≥ 2` and `x, w : Fin n₀ → F`, the system consists of `2 * n₀` degree-2 equations:
* `twoNPBitEq w c = w c * (1 - w c)` (constraining `w c ∈ {0, 1}`),
* `twoNPXorEq x w c = w c + w (c + 1) - 2 * w c * w (c + 1) - x c` (cyclic XOR constraint).

## Main results

* `Polynomial.twoNP_no_solution_of_odd_parity`: when `x : Fin n₀ → Bool` has odd parity, there
  is no solution `w : Fin n₀ → F` to `IsTwoNPSolution`.
* `Polynomial.twoNP_exact_two_solutions_of_even_parity`: when `x` has even parity, there are
  exactly two distinct solutions `w₀ ≠ w₁ = 1 - w₀` in `Fin n₀ → F` (both `{0, 1}`-valued).
* `Polynomial.twoNP_unique_solution_with_pin`: adjoining `w 0 - x 0 * x 1 = 0` selects a unique
  solution over every field `F`.
* `Polynomial.not_isSquare_five_zmod_257`: `5` is a quadratic non-residue in `ZMod 257`, proved
  via Euler's criterion (`5 ^ 128 = -1 ≠ 1` in `ZMod 257`).
* `Polynomial.twoNP_syndrome_collision_equivocation_prime`: general prime-field theorem for any
  prime `p ≥ 5` with `¬ IsSquare (5 : ZMod p)`.
* `Polynomial.twoNP_syndrome_collision_equivocation_257`: exact `ZMod 257` theorem showing the
  two distinct witness tables `W_A, W_B` share `m = 0, 1` Vandermonde power-sum syndromes over
  `H₂ = {1, 2, 3, 4}` while their 0-th coordinate bivariate Lagrange extension equals
  `α₂ ^ 2 - 5 * α₂ + 5 ≠ 0` at every `(α₁, α₂) ∈ ZMod 257 × ZMod 257` (`257 ^ 2 = 66049` points).
-/

public section

namespace Polynomial

open Finset

/-- Embedding of `Bool` into `{0, 1} ⊆ R`. -/
@[expose] def embedBit {R : Type*} [Zero R] [One R] (b : Bool) : R :=
  if b then 1 else 0

/-- Bit vector embedding `(Fin n₀ → Bool) → (Fin n₀ → R)`. -/
@[expose] def embedBoolVec {R : Type*} [Zero R] [One R] {n₀ : ℕ} (x : Fin n₀ → Bool) :
    Fin n₀ → R :=
  fun c => embedBit (x c)

/-- Bit constraint equation `w c * (1 - w c)` (`E_c`). -/
@[expose] def twoNPBitEq {R : Type*} [CommRing R] {n₀ : ℕ} (w : Fin n₀ → R) (c : Fin n₀) : R :=
  w c * (1 - w c)

/-- Cyclic XOR constraint equation `w c + w (c + 1) - 2 * w c * w (c + 1) - x c` (`E_{n₀ + c}`). -/
@[expose] def twoNPXorEq {R : Type*} [CommRing R] {n₀ : ℕ} [NeZero n₀]
    (x w : Fin n₀ → R) (c : Fin n₀) : R :=
  w c + w (c + 1) - 2 * w c * w (c + 1) - x c

/-- Predicate that `w : Fin n₀ → R` satisfies all `2 * n₀` degree-2 equations of `ℰ_{2NP, n₀}`. -/
@[expose] def IsTwoNPSolution {R : Type*} [CommRing R] {n₀ : ℕ} [NeZero n₀]
    (x w : Fin n₀ → R) : Prop :=
  (∀ c : Fin n₀, twoNPBitEq w c = 0) ∧ (∀ c : Fin n₀, twoNPXorEq x w c = 0)

/-- Recursive prefix XOR of the first `k` coordinates of `x : Fin n₀ → Bool`. -/
@[expose] def prefixXor {n₀ : ℕ} (x : Fin n₀ → Bool) : ℕ → Bool
  | 0 => false
  | k + 1 => if hk : k < n₀ then xor (prefixXor x k) (x ⟨k, hk⟩) else prefixXor x k

/-- Explicit witness `w^(b)(x)` indexed by the initial bit `b : Bool`. -/
@[expose] def twoNPWitness {R : Type*} [Zero R] [One R] {n₀ : ℕ}
    (x : Fin n₀ → Bool) (b : Bool) : Fin n₀ → R :=
  fun c => embedBit (xor b (prefixXor x c.val))

private theorem embedBit_injective {R : Type*} [Zero R] [One R] [NeZero (1 : R)] :
    Function.Injective (embedBit (R := R)) := by
  intro a b h
  cases a <;> cases b <;> simp only [embedBit, Bool.false_eq_true, ↓reduceIte] at h ⊢
  · exact (NeZero.ne (1 : R) h.symm).elim
  · exact (NeZero.ne (1 : R) h).elim

private theorem embedBit_xor {R : Type*} [CommRing R] (a b : Bool) :
    (embedBit (xor a b) : R) =
      embedBit a + embedBit b - 2 * embedBit a * embedBit b := by
  cases a <;> cases b <;> simp only [embedBit, Bool.xor_false, Bool.xor_true, Bool.not_false,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte] <;> ring

private theorem embedBit_not {R : Type*} [CommRing R] (b : Bool) :
    (embedBit (!b) : R) = 1 - embedBit b := by
  cases b <;> simp only [Bool.not_false, Bool.not_true, embedBit, Bool.false_eq_true,
    ↓reduceIte] <;> ring

private theorem bool_eq_zero_or_one_of_mul_sub {F : Type*} [CommRing F] [IsDomain F]
    {a : F} (h : a * (1 - a) = 0) : ∃ b : Bool, a = embedBit b := by
  rcases mul_eq_zero.mp h with h0 | h1
  · exact ⟨false, by simp [embedBit, h0]⟩
  · exact ⟨true, by simp [embedBit, (sub_eq_zero.mp h1).symm]⟩

private theorem prefixXor_toNat_eq_sum_mod_two {n₀ : ℕ} (x : Fin n₀ → Bool) :
    ∀ k ≤ n₀, (prefixXor x k).toNat =
      (∑ j ∈ Finset.range k, if hj : j < n₀ then (x ⟨j, hj⟩).toNat else 0) % 2
  | 0, _ => by simp [prefixXor]
  | k + 1, hk => by
    have hklt : k < n₀ := hk
    have ih := prefixXor_toNat_eq_sum_mod_two x k (Nat.le_of_succ_le hk)
    rw [Finset.sum_range_succ, prefixXor]
    simp only [hklt, ↓reduceDIte]
    cases hp : prefixXor x k <;> cases hx : x ⟨k, hklt⟩
    · simp only [hp, Bool.toNat_false] at ih
      simp only [Bool.false_xor, Bool.toNat_false]
      omega
    · simp only [hp, Bool.toNat_false] at ih
      simp only [Bool.false_xor, Bool.toNat_true]
      omega
    · simp only [hp, Bool.toNat_true] at ih
      simp only [Bool.true_xor, Bool.not_false, Bool.toNat_false, Bool.toNat_true]
      omega
    · simp only [hp, Bool.toNat_true] at ih
      simp only [Bool.true_xor, Bool.not_true, Bool.toNat_false, Bool.toNat_true]
      omega

/-- Equivalence between `prefixXor x n₀` and the mod-2 parity of `∑ c : Fin n₀, (x c).toNat`. -/
theorem prefixXor_eq_false_iff_parity_zero {n₀ : ℕ} (x : Fin n₀ → Bool) :
    prefixXor x n₀ = false ↔ (∑ c : Fin n₀, (x c).toNat) % 2 = 0 := by
  have hsum : ∑ j ∈ Finset.range n₀, (if hj : j < n₀ then (x ⟨j, hj⟩).toNat else 0) =
      ∑ c : Fin n₀, (x c).toNat := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => if hj : j < n₀ then (x ⟨j, hj⟩).toNat else 0)]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [c.isLt, ↓reduceDIte, Fin.eta]
  have h := prefixXor_toNat_eq_sum_mod_two x n₀ le_rfl
  rw [hsum] at h
  cases hp : prefixXor x n₀
  · simp only [hp, Bool.toNat_false] at h
    exact ⟨fun _ => h.symm, fun _ => rfl⟩
  · simp only [hp, Bool.toNat_true] at h
    exact ⟨fun he => Bool.noConfusion he, fun hz => by omega⟩

private theorem fin_add_one_val_of_lt {n₀ : ℕ} [NeZero n₀] (c : Fin n₀) (hc : c.val + 1 < n₀) :
    (c + 1 : Fin n₀) = ⟨c.val + 1, hc⟩ := by
  ext
  have h1 : (1 : Fin n₀).val = 1 := by
    rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  rw [Fin.val_add, h1, Nat.mod_eq_of_lt hc]

private theorem fin_add_one_last {n₀ : ℕ} [NeZero n₀] (h : 1 ≤ n₀) :
    (⟨n₀ - 1, by omega⟩ : Fin n₀) + 1 = 0 := by
  ext
  cases n₀ with
  | zero => omega
  | succ m =>
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    · have h1 : (1 : Fin (m + 1)).val = 1 := by
        rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
      simp only [Fin.val_add, h1, Fin.val_zero, Nat.add_sub_cancel]
      exact Nat.mod_self (m + 1)

private theorem prefixXor_succ_of_lt {n₀ : ℕ} (x : Fin n₀ → Bool) {k : ℕ} (hk : k < n₀) :
    prefixXor x (k + 1) = xor (prefixXor x k) (x ⟨k, hk⟩) := by
  simp only [prefixXor, hk, ↓reduceDIte]

private theorem prefixXor_full_eq {n₀ : ℕ} (hn : 1 ≤ n₀) (x : Fin n₀ → Bool) :
    prefixXor x n₀ = xor (prefixXor x (n₀ - 1)) (x ⟨n₀ - 1, by omega⟩) := by
  cases n₀ with
  | zero => omega
  | succ m =>
    exact prefixXor_succ_of_lt x (Nat.lt_succ_self m)

/-- Characterization of all solutions to `IsTwoNPSolution (embedBoolVec x) w` over any field. -/
theorem isTwoNPSolution_iff {F : Type*} [Field F] {n₀ : ℕ} (hn : 1 ≤ n₀) [NeZero n₀]
    (x : Fin n₀ → Bool) (w : Fin n₀ → F) :
    IsTwoNPSolution (embedBoolVec x) w ↔
      prefixXor x n₀ = false ∧ ∃ b : Bool, w = twoNPWitness x b := by
  constructor
  · rintro ⟨hbit, hxor⟩
    have hwb : ∀ c : Fin n₀, ∃ b : Bool, w c = embedBit b := fun c =>
      bool_eq_zero_or_one_of_mul_sub (hbit c)
    let wb : Fin n₀ → Bool := fun c => Classical.choose (hwb c)
    have hweq : ∀ c : Fin n₀, w c = embedBit (wb c) := fun c => Classical.choose_spec (hwb c)
    have hstep : ∀ c : Fin n₀, wb (c + 1) = xor (wb c) (x c) := fun c => by
      have heq : w c + w (c + 1) - 2 * w c * w (c + 1) = embedBit (x c) := sub_eq_zero.mp (hxor c)
      rw [hweq c, hweq (c + 1), ← embedBit_xor] at heq
      have hxb := embedBit_injective (R := F) heq
      cases h1 : wb c <;> cases h2 : wb (c + 1) <;> cases h3 : x c <;>
        simp_all
    have hwalk : ∀ k (hk : k < n₀), wb ⟨k, hk⟩ = xor (wb 0) (prefixXor x k) := by
      intro k
      induction k with
      | zero => intro hk; simp only [prefixXor, Bool.xor_false]; rfl
      | succ k ih =>
        intro hk
        have hk' : k < n₀ := by omega
        have hsucc := hstep ⟨k, hk'⟩
        rw [fin_add_one_val_of_lt ⟨k, hk'⟩ hk] at hsucc
        rw [hsucc, ih hk', prefixXor_succ_of_lt x hk']
        cases wb 0 <;> cases prefixXor x k <;> cases x ⟨k, hk'⟩ <;> rfl
    have hwrap := hstep ⟨n₀ - 1, by omega⟩
    rw [fin_add_one_last hn, hwalk (n₀ - 1) (by omega)] at hwrap
    have hpar : prefixXor x n₀ = false := by
      rw [prefixXor_full_eq hn x]
      cases h1 : wb 0 <;> cases h2 : prefixXor x (n₀ - 1) <;>
        cases h3 : x ⟨n₀ - 1, by omega⟩ <;>
        simp only [h1, h2, h3, Bool.xor_false, Bool.xor_true, Bool.not_false,
          Bool.not_true] at hwrap ⊢ <;>
        exact Bool.noConfusion hwrap
    refine ⟨hpar, wb 0, ?_⟩
    ext c
    rw [hweq c, twoNPWitness, ← hwalk c.val c.isLt]
  · rintro ⟨hpar, b, rfl⟩
    refine ⟨fun c => ?_, fun c => ?_⟩
    · simp only [twoNPBitEq, twoNPWitness]
      cases xor b (prefixXor x c.val) <;> simp [embedBit]
    · simp only [twoNPXorEq, twoNPWitness, embedBoolVec]
      rw [← embedBit_xor, sub_eq_zero]
      congr 1
      by_cases hc : c.val + 1 < n₀
      · rw [fin_add_one_val_of_lt c hc, prefixXor_succ_of_lt x c.isLt]
        cases b <;> cases prefixXor x c.val <;> cases x c <;> rfl
      · have hval : c.val = n₀ - 1 := by have := c.isLt; omega
        have hceq : c = ⟨n₀ - 1, by omega⟩ := Fin.ext hval
        rw [hceq, fin_add_one_last hn]
        change xor (xor b (prefixXor x (n₀ - 1))) (xor b (prefixXor x 0)) = x ⟨n₀ - 1, by omega⟩
        rw [prefixXor, Bool.xor_false]
        have hpx := (prefixXor_full_eq hn x).symm.trans hpar
        cases b <;> cases h2 : prefixXor x (n₀ - 1) <;> cases h3 : x ⟨n₀ - 1, by omega⟩ <;>
          simp_all

/-- **Odd-parity unsatisfiability (`CT_106 L-007(1)` odd branch)**: over every field `F`, if
`∑ c, (x c).toNat` is odd, then `ℰ_{2NP, n₀}` has no solution in `F ^ n₀`. -/
theorem twoNP_no_solution_of_odd_parity {F : Type*} [Field F] {n₀ : ℕ} (hn : 1 ≤ n₀) [NeZero n₀]
    (x : Fin n₀ → Bool) (hodd : (∑ c : Fin n₀, (x c).toNat) % 2 = 1) :
    ¬ ∃ w : Fin n₀ → F, IsTwoNPSolution (embedBoolVec x) w := by
  rintro ⟨w, hw⟩
  have hpar := ((isTwoNPSolution_iff hn x w).mp hw).1
  have heven := (prefixXor_eq_false_iff_parity_zero x).mp hpar
  omega

/-- **Even-parity exact two-solution dichotomy (`CT_106 L-007(1)` even branch)**: over every field
`F`, if `∑ c, (x c).toNat` is even, there are exactly two distinct solutions
`w₀ = twoNPWitness x false` and `w₁ = twoNPWitness x true = 1 - w₀`. -/
theorem twoNP_exact_two_solutions_of_even_parity {F : Type*} [Field F] {n₀ : ℕ}
    (hn : 1 ≤ n₀) [NeZero n₀] (x : Fin n₀ → Bool)
    (heven : (∑ c : Fin n₀, (x c).toNat) % 2 = 0) :
    IsTwoNPSolution (embedBoolVec x) (twoNPWitness (R := F) x false) ∧
    IsTwoNPSolution (embedBoolVec x) (twoNPWitness (R := F) x true) ∧
    twoNPWitness (R := F) x false ≠ twoNPWitness (R := F) x true ∧
    twoNPWitness (R := F) x true = (fun _ => (1 : F)) - twoNPWitness (R := F) x false ∧
    ∀ w : Fin n₀ → F, IsTwoNPSolution (embedBoolVec x) w →
      w = twoNPWitness x false ∨ w = twoNPWitness x true := by
  have hpar : prefixXor x n₀ = false := (prefixXor_eq_false_iff_parity_zero x).mpr heven
  refine ⟨(isTwoNPSolution_iff hn x _).mpr ⟨hpar, false, rfl⟩,
    (isTwoNPSolution_iff hn x _).mpr ⟨hpar, true, rfl⟩, ?_, ?_, ?_⟩
  · intro heq
    have h0 := congrFun heq 0
    simp only [twoNPWitness, Fin.val_zero, prefixXor, Bool.false_xor, Bool.true_xor,
      embedBit, Bool.false_eq_true, ↓reduceIte] at h0
    exact zero_ne_one h0
  · ext c
    simp only [twoNPWitness, Pi.sub_apply, Bool.true_xor, Bool.false_xor, embedBit_not]
  · intro w hw
    rcases ((isTwoNPSolution_iff hn x w).mp hw).2 with ⟨b, rfl⟩
    cases b
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- **Unique solution after pinning `w 0 = x 0 * x 1` (`CT_106 L-007(1)` pin clause)**. -/
theorem twoNP_unique_solution_with_pin {F : Type*} [Field F] {n₀ : ℕ} (hn : 2 ≤ n₀) [NeZero n₀]
    (x : Fin n₀ → Bool) (heven : (∑ c : Fin n₀, (x c).toNat) % 2 = 0) :
    ∃! w : Fin n₀ → F, IsTwoNPSolution (embedBoolVec x) w ∧
      w 0 - embedBoolVec x 0 * embedBoolVec x 1 = 0 := by
  have hpar : prefixXor x n₀ = false := (prefixXor_eq_false_iff_parity_zero x).mpr heven
  have hprod : embedBoolVec (R := F) x 0 * embedBoolVec x 1 = embedBit (x 0 && x 1) := by
    cases hx0 : x 0 <;> cases hx1 : x 1 <;>
      simp [embedBoolVec, embedBit, hx0, hx1]
  refine ⟨twoNPWitness x (x 0 && x 1), ⟨(isTwoNPSolution_iff (by omega) x _).mpr
      ⟨hpar, x 0 && x 1, rfl⟩, ?_⟩, ?_⟩
  · simp only [twoNPWitness, Fin.val_zero, prefixXor, Bool.xor_false, hprod, sub_self]
  · rintro w ⟨hw, hpin⟩
    rcases ((isTwoNPSolution_iff (by omega) x w).mp hw).2 with ⟨b, rfl⟩
    have h0 := sub_eq_zero.mp hpin
    simp only [twoNPWitness, Fin.val_zero, prefixXor, Bool.xor_false, hprod] at h0
    rw [embedBit_injective (R := F) h0]

/-- Primality of `257`. -/
theorem prime_257 : Nat.Prime 257 := by norm_num

/-- `Fact (Nat.Prime 257)` helper instance for `ZMod 257` field arithmetic. -/
private theorem zmod_257_pow_128 : (5 : ZMod 257) ^ 128 = -1 := by decide

private theorem zmod_257_five_ne_zero : (5 : ZMod 257) ≠ 0 := by decide

private theorem zmod_257_neg_one_ne_one : (-1 : ZMod 257) ≠ 1 := by decide

/-- In `ZMod 257`, `5` is not a square (Euler's criterion: `5 ^ 128 = -1 ≠ 1`). -/
theorem not_isSquare_five_zmod_257 : ¬ IsSquare (5 : ZMod 257) := by
  have : Fact (Nat.Prime 257) := ⟨prime_257⟩
  rintro ⟨y, hy⟩
  have hy_ne : y ≠ 0 := fun h0 => zmod_257_five_ne_zero (by rw [hy, h0, mul_zero])
  have hfermat : y ^ 256 = 1 := by
    have hu := FiniteField.pow_card_sub_one_eq_one y hy_ne
    simpa only [ZMod.card] using hu
  have hpow : (5 : ZMod 257) ^ 128 = 1 := by
    calc
      (5 : ZMod 257) ^ 128 = (y * y) ^ 128 := by rw [hy]
      _ = (y ^ 2) ^ 128 := by rw [sq]
      _ = y ^ 256 := by rw [← pow_mul]
      _ = 1 := hfermat
  exact zmod_257_neg_one_ne_one (zmod_257_pow_128.symm.trans hpow)

/-- The batch input `x = (1, 1, 0, …, 0) : Fin n₀ → Bool`. -/
@[expose] def twoNPBatchInput (n₀ : ℕ) : Fin n₀ → Bool :=
  fun c => decide (c.val < 2)

private theorem parity_twoNPBatchInput {n₀ : ℕ} (hn : 4 ≤ n₀) :
    (∑ c : Fin n₀, (twoNPBatchInput n₀ c).toNat) % 2 = 0 := by
  have hsum : ∑ c : Fin n₀, (twoNPBatchInput n₀ c).toNat = 2 := by
    let c0 : Fin n₀ := ⟨0, by omega⟩
    let c1 : Fin n₀ := ⟨1, by omega⟩
    have hsplit : ∑ c : Fin n₀, (twoNPBatchInput n₀ c).toNat =
        ∑ c ∈ ({c0, c1} : Finset (Fin n₀)), (twoNPBatchInput n₀ c).toNat := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun c _ hnot => ?_).symm
      have hne0 : c.val ≠ 0 := fun h => hnot (Finset.mem_insert_self _ _ |> fun hm => by
        rwa [show c = c0 from Fin.ext h])
      have hne1 : c.val ≠ 1 := fun h => hnot (Finset.mem_insert_of_mem
        (by rw [Finset.mem_singleton]; exact Fin.ext h))
      have hge : ¬ c.val < 2 := by omega
      simp [twoNPBatchInput, hge]
    have hne : c0 ≠ c1 := fun h => by have := congrArg Fin.val h; norm_num [c0, c1] at this
    rw [hsplit, Finset.sum_pair hne]
    simp [twoNPBatchInput, c0, c1]
  rw [hsum]

private theorem twoNP_four_nodes_distinct {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) :
    (1 : ZMod p) ≠ 2 ∧ (1 : ZMod p) ≠ 3 ∧ (1 : ZMod p) ≠ 4 ∧
      (2 : ZMod p) ≠ 3 ∧ (2 : ZMod p) ≠ 4 ∧ (3 : ZMod p) ≠ 4 := by
  have hcast : ∀ a b : ℕ, a < p → b < p → a ≠ b → (a : ZMod p) ≠ (b : ZMod p) :=
    fun a b ha hb hne heq => hne (by
      have := congrArg ZMod.val heq
      rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at this)
  refine ⟨by simpa using hcast 1 2 (by omega) (by omega) (by omega),
    by simpa using hcast 1 3 (by omega) (by omega) (by omega),
    by simpa using hcast 1 4 (by omega) (by omega) (by omega),
    by simpa using hcast 2 3 (by omega) (by omega) (by omega),
    by simpa using hcast 2 4 (by omega) (by omega) (by omega),
    by simpa using hcast 3 4 (by omega) (by omega) (by omega)⟩

/-- Partition of unity for `Lagrange.basis`: for any nonempty finite set `H ⊆ F`, the Lagrange
basis polynomials evaluated at `α` sum to `1`. -/
theorem sum_eval_lagrange_basis_eq_one {F : Type*} [Field F] [DecidableEq F]
    {H : Finset F} (hH : H.Nonempty) (α : F) :
    ∑ a ∈ H, (Lagrange.basis H id a).eval α = 1 := by
  have hdeg : (1 : F[X]).degree < #H := by
    rw [degree_one]
    exact_mod_cast hH.card_pos
  have heq := Lagrange.eval_eq_sum_eval_basis_mul_eval (s := H) (v := id)
    Function.injective_id.injOn hdeg α
  simpa only [eval_one, mul_one] using heq.symm

/-- Quadratic nonvanishing on `ZMod p` whenever `5` is a non-square modulo `p`. -/
theorem quadratic_diff_ne_zero_of_not_isSquare_five {p : ℕ}
    (hnsq : ¬ IsSquare (5 : ZMod p)) (α : ZMod p) :
    α ^ 2 - 5 * α + 5 ≠ 0 := by
  intro h0
  have hsq : (2 * α - 5) ^ 2 = (5 : ZMod p) := by
    have hid : (2 * α - 5) ^ 2 - 5 = 4 * (α ^ 2 - 5 * α + 5) := by ring
    rw [h0, mul_zero] at hid
    exact sub_eq_zero.mp hid
  exact hnsq ⟨2 * α - 5, by rw [← sq, hsq]⟩

/-- The Lagrange interpolation difference polynomial on `H₂ = {1, 2, 3, 4}` for signs
`(1, -1, -1, 1)` equals `α₂ ^ 2 - 5 * α₂ + 5` identically over `ZMod p` (`p ≥ 5`). -/
private theorem lagrange_diff_eval_eq_quad {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (α₂ : ZMod p) :
    let H₂ : Finset (ZMod p) := {1, 2, 3, 4}
    ∑ b ∈ H₂, (Lagrange.basis H₂ id b).eval α₂ *
      (if b = 1 ∨ b = 4 then (1 : ZMod p) else -1) = α₂ ^ 2 - 5 * α₂ + 5 := by
  intro H₂
  obtain ⟨h12, h13, h14, h23, h24, h34⟩ := twoNP_four_nodes_distinct (p := p) hp
  have hcard : #H₂ = 4 := by
    rw [show H₂ = insert 1 (insert 2 (insert 3 {4})) from rfl]
    rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14])]
    rw [Finset.card_insert_of_notMem (by simp [h23, h24])]
    rw [Finset.card_insert_of_notMem (by simp [h34]), Finset.card_singleton]
  let Q : (ZMod p)[X] := X ^ 2 - C 5 * X + C 5
  have hQdeg : Q.degree < #H₂ := by
    rw [hcard]
    refine degree_le_natDegree.trans_lt ?_
    have hnat : Q.natDegree ≤ 2 := by
      refine (natDegree_add_le _ _).trans (max_le ?_ (by simp))
      refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
      exact (natDegree_C_mul_le _ _).trans (by simp)
    exact_mod_cast Nat.lt_of_le_of_lt hnat (by omega : 2 < 4)
  have hinterp := Lagrange.eval_eq_sum_eval_basis_mul_eval (s := H₂) (v := id)
    Function.injective_id.injOn hQdeg α₂
  have hQeval : Q.eval α₂ = α₂ ^ 2 - 5 * α₂ + 5 := by
    simp [Q, eval_add, eval_sub, eval_pow, eval_mul, eval_C, eval_X]
  rw [hQeval] at hinterp
  rw [hinterp]
  refine Finset.sum_congr rfl fun b hb => ?_
  congr 1
  simp only [H₂, Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl | rfl | rfl
  · simp only [id_eq, true_or, ↓reduceIte, Q, eval_add, eval_sub, eval_pow, eval_mul, eval_C,
      eval_X]
    ring
  · simp only [id_eq, h12.symm, h24, or_self, ↓reduceIte, Q, eval_add, eval_sub, eval_pow,
      eval_mul, eval_C, eval_X]
    ring
  · simp only [id_eq, h13.symm, h34, or_self, ↓reduceIte, Q, eval_add, eval_sub, eval_pow,
      eval_mul, eval_C, eval_X]
    ring
  · simp only [id_eq, or_true, ↓reduceIte, Q, eval_add, eval_sub, eval_pow, eval_mul, eval_C,
      eval_X]
    ring

/-- Equality of `m = 0, 1` Vandermonde power-sum syndromes on `H₂ = {1, 2, 3, 4}` for the
alternating witness assignment `(w₁, w₀, w₀, w₁)` vs `(w₀, w₁, w₁, w₀)`. -/
private theorem alternating_powerSum_eq {p n₀ : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    (w₀ w₁ : Fin n₀ → ZMod p) {m : ℕ} (hm : m < 2) :
    let H₂ : Finset (ZMod p) := {1, 2, 3, 4}
    powerSum H₂ m (fun b => if b = 1 ∨ b = 4 then w₁ else w₀) =
      powerSum H₂ m (fun b => if b = 1 ∨ b = 4 then w₀ else w₁) := by
  intro H₂
  obtain ⟨h12, h13, h14, h23, h24, h34⟩ := twoNP_four_nodes_distinct (p := p) hp
  apply sub_eq_zero.mp
  rw [powerSum, powerSum, ← Finset.sum_sub_distrib]
  ext c
  simp only [Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  have hdecomp : H₂ = insert 1 (insert 2 (insert 3 {4})) := rfl
  rw [hdecomp, Finset.sum_insert (by simp [h12, h13, h14]),
    Finset.sum_insert (by simp [h23, h24]), Finset.sum_insert (by simp [h34]), Finset.sum_singleton]
  simp only [h12.symm, h24, h13.symm, h34, true_or, or_true, or_self, ↓reduceIte]
  rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl <;> ring

/-- **General prime-field Vandermonde syndrome collision & total projection equivocation
(`CT_106 L-007(2)` generalized to any prime `p ≥ 5` with `¬ IsSquare (5 : ZMod p)`)**. -/
theorem twoNP_syndrome_collision_equivocation_prime {p n₀ : ℕ} [Fact p.Prime]
    (hp : 5 ≤ p) (hnsq : ¬ IsSquare (5 : ZMod p)) (hn : 4 ≤ n₀) [NeZero n₀]
    (H₁ : Finset (ZMod p)) (hH₁ : H₁.Nonempty) :
    let H₂ : Finset (ZMod p) := {1, 2, 3, 4}
    let x := embedBoolVec (R := ZMod p) (twoNPBatchInput n₀)
    ∃ WA WB : ZMod p → ZMod p → (Fin n₀ → ZMod p),
      (∃ a ∈ H₁, ∃ b ∈ H₂, WA a b ≠ WB a b) ∧
      (∀ a ∈ H₁, ∀ b ∈ H₂, ∀ c : Fin n₀,
        (WA a b c = 0 ∨ WA a b c = 1) ∧ (WB a b c = 0 ∨ WB a b c = 1)) ∧
      (∀ a ∈ H₁, ∀ b ∈ H₂, IsTwoNPSolution x (WA a b) ∧ IsTwoNPSolution x (WB a b)) ∧
      (∀ a ∈ H₁, ∀ m < 2,
        powerSum H₂ m (fun b => WA a b) = powerSum H₂ m (fun b => WB a b)) ∧
      ∀ α₁ α₂ : ZMod p,
        (∑ a ∈ H₁, ∑ b ∈ H₂,
          (Lagrange.basis H₁ id a).eval α₁ * (Lagrange.basis H₂ id b).eval α₂ *
            (WA a b 0 - WB a b 0)) = α₂ ^ 2 - 5 * α₂ + 5 ∧
        α₂ ^ 2 - 5 * α₂ + 5 ≠ 0 := by
  classical
  intro H₂ x
  let w₀ : Fin n₀ → ZMod p := twoNPWitness (twoNPBatchInput n₀) false
  let w₁ : Fin n₀ → ZMod p := twoNPWitness (twoNPBatchInput n₀) true
  have hsol := twoNP_exact_two_solutions_of_even_parity (F := ZMod p) (by omega)
    (twoNPBatchInput n₀) (parity_twoNPBatchInput hn)
  let WA : ZMod p → ZMod p → (Fin n₀ → ZMod p) :=
    fun _ b => if b = 1 ∨ b = 4 then w₁ else w₀
  let WB : ZMod p → ZMod p → (Fin n₀ → ZMod p) :=
    fun _ b => if b = 1 ∨ b = 4 then w₀ else w₁
  obtain ⟨a₀, ha₀⟩ := hH₁
  refine ⟨WA, WB,
    ⟨a₀, ha₀, 1, by simp [H₂], fun heq => hsol.2.2.1 (by simpa [WA, WB] using heq.symm)⟩,
    ?_, ?_, fun _ _ m hm => alternating_powerSum_eq hp w₀ w₁ hm, ?_⟩
  · intro _ _ b _ c
    have hbit : ∀ t : Bool, twoNPWitness (R := ZMod p) (twoNPBatchInput n₀) t c = 0 ∨
        twoNPWitness (R := ZMod p) (twoNPBatchInput n₀) t c = 1 := fun t => by
      simp only [twoNPWitness, embedBit]
      cases xor t (prefixXor (twoNPBatchInput n₀) c.val) <;> simp
    dsimp only [WA, WB]; split_ifs
    · exact ⟨hbit true, hbit false⟩
    · exact ⟨hbit false, hbit true⟩
  · intro _ _ b _
    dsimp only [WA, WB]; split_ifs
    · exact ⟨hsol.2.1, hsol.1⟩
    · exact ⟨hsol.1, hsol.2.1⟩
  · intro α₁ α₂
    refine ⟨?_, quadratic_diff_ne_zero_of_not_isSquare_five hnsq α₂⟩
    have hdiff0 : ∀ a b, WA a b 0 - WB a b 0 =
        if b = 1 ∨ b = 4 then (1 : ZMod p) else -1 := fun a b => by
      have hw0 : w₀ 0 = 0 := by simp [w₀, twoNPWitness, prefixXor, embedBit]
      have hw1 : w₁ 0 = 1 := by simp [w₁, twoNPWitness, prefixXor, embedBit]
      dsimp only [WA, WB]; split_ifs <;> simp [hw0, hw1]
    calc
      ∑ a ∈ H₁, ∑ b ∈ H₂,
          (Lagrange.basis H₁ id a).eval α₁ * (Lagrange.basis H₂ id b).eval α₂ *
            (WA a b 0 - WB a b 0)
          = (∑ a ∈ H₁, (Lagrange.basis H₁ id a).eval α₁) *
              ∑ b ∈ H₂, (Lagrange.basis H₂ id b).eval α₂ *
                (if b = 1 ∨ b = 4 then (1 : ZMod p) else -1) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun b _ => by rw [hdiff0 a b]; ring
      _ = α₂ ^ 2 - 5 * α₂ + 5 := by
            rw [sum_eval_lagrange_basis_eq_one ⟨a₀, ha₀⟩ α₁, lagrange_diff_eval_eq_quad hp α₂,
              one_mul]

private theorem zmod_257_one_ne_zero : (1 : ZMod 257) ≠ 0 := by decide
private theorem zmod_257_two_ne_zero : (2 : ZMod 257) ≠ 0 := by decide
private theorem zmod_257_three_ne_zero : (3 : ZMod 257) ≠ 0 := by decide
private theorem zmod_257_four_ne_zero : (4 : ZMod 257) ≠ 0 := by decide

/-- `Fact` witness that `257` is prime, giving `Field (ZMod 257)`. -/
scoped instance fact_prime_257 : Fact (Nat.Prime 257) := ⟨prime_257⟩

/-- **Exact `ZMod 257` Vandermonde syndrome collision & total projection equivocation
(`CT_106 L-007(2)`)**: for `n₀ ≥ 4`, `H₁ = {1, …, h₁} ⊆ (ZMod 257)ˣ` (`1 ≤ h₁ ≤ 256`), and
`H₂ = {1, 2, 3, 4} ⊆ (ZMod 257)ˣ`, there exist two distinct `{0, 1}`-valued witness tables
`WA, WB` solving `ℰ_{2NP, n₀}` at every `(a, b) ∈ H₁ × H₂` with identical `m = 0, 1` Vandermonde
power-sum syndromes, whose 0-th coordinate bivariate Lagrange extension difference equals
`α₂ ^ 2 - 5 * α₂ + 5 ≠ 0` at **all** `257 ^ 2 = 66049` points `(α₁, α₂) ∈ ZMod 257 × ZMod 257`. -/
theorem twoNP_syndrome_collision_equivocation_257 {n₀ h₁ : ℕ}
    (hn : 4 ≤ n₀) [NeZero n₀] (hh₁ : 1 ≤ h₁) (hh₁' : h₁ ≤ 256) :
    let H₁ : Finset (ZMod 257) := (Finset.Icc 1 h₁).image Nat.cast
    let H₂ : Finset (ZMod 257) := {1, 2, 3, 4}
    let x := embedBoolVec (R := ZMod 257) (twoNPBatchInput n₀)
    #H₁ = h₁ ∧ (∀ a ∈ H₁, a ≠ 0) ∧ (∀ b ∈ H₂, b ≠ 0) ∧
    ∃ WA WB : ZMod 257 → ZMod 257 → (Fin n₀ → ZMod 257),
      (∃ a ∈ H₁, ∃ b ∈ H₂, WA a b ≠ WB a b) ∧
      (∀ a ∈ H₁, ∀ b ∈ H₂, ∀ c : Fin n₀,
        (WA a b c = 0 ∨ WA a b c = 1) ∧ (WB a b c = 0 ∨ WB a b c = 1)) ∧
      (∀ a ∈ H₁, ∀ b ∈ H₂, IsTwoNPSolution x (WA a b) ∧ IsTwoNPSolution x (WB a b)) ∧
      (∀ a ∈ H₁, ∀ m < 2,
        powerSum H₂ m (fun b => WA a b) = powerSum H₂ m (fun b => WB a b)) ∧
      ∀ α₁ α₂ : ZMod 257,
        (∑ a ∈ H₁, ∑ b ∈ H₂,
          (Lagrange.basis H₁ id a).eval α₁ * (Lagrange.basis H₂ id b).eval α₂ *
            (WA a b 0 - WB a b 0)) = α₂ ^ 2 - 5 * α₂ + 5 ∧
        α₂ ^ 2 - 5 * α₂ + 5 ≠ 0 := by
  intro H₁ H₂ x
  have hcard : #H₁ = h₁ := by
    rw [Finset.card_image_of_injOn ?_, Nat.card_Icc]
    · omega
    · intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_Icc] at ha hb
      have hval := congrArg ZMod.val hab
      rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
  have hH₁_ne : ∀ a ∈ H₁, a ≠ 0 := by
    intro a ha h0
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ha
    rw [Finset.mem_Icc] at hk
    have hval := congrArg ZMod.val h0
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hval
    omega
  have hH₂_ne : ∀ b ∈ H₂, b ≠ 0 := by
    intro b hb
    simp only [H₂, Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact zmod_257_one_ne_zero
    · exact zmod_257_two_ne_zero
    · exact zmod_257_three_ne_zero
    · exact zmod_257_four_ne_zero
  have hne : H₁.Nonempty := Finset.card_pos.mp (by omega)
  exact ⟨hcard, hH₁_ne, hH₂_ne, twoNP_syndrome_collision_equivocation_prime (p := 257)
    (by omega) not_isSquare_five_zmod_257 hn H₁ hne⟩

end Polynomial
