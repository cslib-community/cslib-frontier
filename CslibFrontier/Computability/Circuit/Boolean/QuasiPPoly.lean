/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Advice
public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import Mathlib.Data.Nat.Log
import CslibFrontier.Foundations.Data.Nat.Quasipolynomial

/-!
# Quasipolynomial-size non-uniform De Morgan circuits (`QP/poly`)

This lightweight module defines non-uniform quasipolynomial-size De Morgan circuit classes
(`Cslib.Circuits.Boolean.QuasiPPoly`, `QuasiPPolyOn`, and fixed-polylogarithmic-exponent
`QSIZEWithExp`) mirroring `CslibFrontier.Computability.Circuit.Boolean.PPoly`, so downstream
circuit-lower-bound and complexity modules can import `QP/poly` without pulling in Merlin–Arthur
or `EXPSPACE` machinery.

## Main definitions

* `Cslib.Circuits.Boolean.QuasiPPoly`: languages over `Bool` with De Morgan circuits of size
  `c * 2 ^ ((Nat.log 2 (n + 2)) ^ k)`.
* `Cslib.Circuits.Boolean.QuasiPPolyOn`: decision problems with quasipolynomial-size circuits
  under an encoding `enc`.
* `Cslib.Circuits.Boolean.QSIZEWithExp`: languages with De Morgan circuits of size
  `2 ^ (c * (Nat.log 2 (n + 2)) ^ k + c)` for a fixed polylogarithmic exponent `k`.

## Main results

* `Cslib.Circuits.Boolean.PPoly_subset_QuasiPPoly`,
  `Cslib.Circuits.Boolean.PPolyOn_subset_QuasiPPolyOn`: `P/poly ⊆ QP/poly`.
* `Cslib.Circuits.Boolean.QSIZEWithExp_mono`,
  `Cslib.Circuits.Boolean.PPoly_subset_QSIZEWithExp_one`,
  `Cslib.Circuits.Boolean.QuasiPPoly_eq_iUnion_QSIZEWithExp`: monotonicity,
  `P/poly ⊆ QSIZEWithExp 1`, and equality `QP/poly = ⋃ k, QSIZEWithExp k`.
* `Cslib.Circuits.Boolean.QuasiPPoly.exists_evalAdvice`: explicit polynomial-query advice strings
  for languages in `QP/poly`.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, Section 6.1][AroraBarak09]
-/

public section

namespace Cslib.Circuits.Boolean

open Turing.MultiTapeTM

/-- **Quasipolynomial-size non-uniform De Morgan circuits (`QP/poly`)**: languages over `Bool`
decided at every input length `n` by De Morgan circuits of size at most
`c * 2 ^ ((Nat.log 2 (n + 2)) ^ k)` for constants `c k : ℕ`. -/
@[expose] def QuasiPPoly : Set (Language Bool) :=
  {L | ∃ c k : ℕ, L ∈ SIZE fun n => c * 2 ^ (Nat.log 2 (n + 2)) ^ k}

/-- Membership characterization of `QuasiPPoly`. -/
theorem mem_QuasiPPoly {L : Language Bool} :
    L ∈ QuasiPPoly ↔ ∃ c k : ℕ, L ∈ SIZE fun n => c * 2 ^ (Nat.log 2 (n + 2)) ^ k :=
  Iff.rfl

/-- **Problems with quasipolynomial-size circuits (`QP/poly`)** under an encoding `enc`. -/
@[expose] def QuasiPPolyOn {α : Type*} (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ L ∈ QuasiPPoly, ∀ a, a ∈ A ↔ enc a ∈ L}

/-- Membership characterization of `QuasiPPolyOn`. -/
theorem mem_QuasiPPolyOn {α : Type*} {enc : α ↪ List Bool} {A : Set α} :
    A ∈ QuasiPPolyOn enc ↔ ∃ L ∈ QuasiPPoly, ∀ a, a ∈ A ↔ enc a ∈ L :=
  Iff.rfl

/-- Over bitstrings (`encBits`), membership in `QuasiPPolyOn encBits` is `QuasiPPoly`. -/
@[simp] theorem mem_QuasiPPolyOn_encBits_iff {A : Language Bool} :
    (A : Set (List Bool)) ∈ QuasiPPolyOn encBits ↔ A ∈ QuasiPPoly :=
  ⟨fun ⟨L, hL, h⟩ => (Language.ext fun w => h w : A = L) ▸ hL,
    fun hA => ⟨A, hA, fun _ => Iff.rfl⟩⟩

/-- **`P/poly ⊆ QP/poly`**: polynomial-size circuits are quasipolynomial-size circuits. -/
theorem PPoly_subset_QuasiPPoly : PPoly ⊆ QuasiPPoly := by
  intro L hL
  obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.1 (mem_PPoly.1 hL)
  obtain ⟨C, hC⟩ := exists_mul_two_pow_log_pow_ge c (2 * d) 1
  refine ⟨C, 2, fun n => (hcd n).trans ?_⟩
  have hpow : (n + 1) ^ d ≤ 2 ^ (2 * d * (Nat.log 2 (n + 2)) ^ 1) := by
    simpa only [pow_one] using succ_pow_le_two_pow_two_mul_log n d
  exact (Nat.mul_le_mul_left c hpow).trans (hC n)

/-- **`PPolyOn enc ⊆ QuasiPPolyOn enc`**. -/
theorem PPolyOn_subset_QuasiPPolyOn {α : Type*} {enc : α ↪ List Bool} :
    PPolyOn enc ⊆ QuasiPPolyOn enc :=
  fun _ ⟨L, hL, h⟩ => ⟨L, PPoly_subset_QuasiPPoly hL, h⟩

/-- Fixed-polylogarithmic-exponent quasipolynomial De Morgan circuit size: languages over `Bool`
decided at every input length `n` by De Morgan circuits of size at most
`2 ^ (c * (Nat.log 2 (n + 2)) ^ k + c)` for some constant `c : ℕ`. (For `k = 0`, this collapses
to constant-size circuits; `k ≥ 1` is the standard quasipolynomial regime.) -/
@[expose] def QSIZEWithExp (k : ℕ) : Set (Language Bool) :=
  ⋃ c : ℕ, SIZE fun n => 2 ^ (c * (Nat.log 2 (n + 2)) ^ k + c)

/-- Membership characterization for `QSIZEWithExp`. -/
theorem mem_QSIZEWithExp_iff {k : ℕ} {L : Language Bool} :
    L ∈ QSIZEWithExp k ↔
      ∃ c : ℕ, ∀ n,
        complexity interpretation (single (L.slice n)) ≤
          2 ^ (c * (Nat.log 2 (n + 2)) ^ k + c) := by
  simp only [QSIZEWithExp, Set.mem_iUnion, SIZE, Set.mem_ofPred_eq]

/-- Circuit-family membership characterization for `QSIZEWithExp`. -/
theorem mem_QSIZEWithExp_iff_exists_circuits {k : ℕ} {L : Language Bool} :
    L ∈ QSIZEWithExp k ↔
      ∃ c : ℕ, ∀ n, ∃ C : Circuit signature n 1,
        C.Computes interpretation (single (L.slice n)) ∧
        C.size ≤ 2 ^ (c * (Nat.log 2 (n + 2)) ^ k + c) := by
  rw [mem_QSIZEWithExp_iff]
  refine exists_congr fun c => forall_congr' fun n => ?_
  exact complexity_le_iff

/-- `QSIZEWithExp` is monotone in the polylogarithmic exponent `k`. -/
theorem QSIZEWithExp_mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) : QSIZEWithExp k₁ ⊆ QSIZEWithExp k₂ := by
  intro L hL
  obtain ⟨c, hc⟩ := mem_QSIZEWithExp_iff.1 hL
  refine mem_QSIZEWithExp_iff.2 ⟨c, fun n => (hc n).trans ?_⟩
  have hlog : 1 ≤ Nat.log 2 (n + 2) := Nat.log_pos Nat.one_lt_two (by omega)
  exact Nat.pow_le_pow_right Nat.one_lt_two.le
    (Nat.add_le_add_right (Nat.mul_le_mul_left c (Nat.pow_le_pow_right hlog hk)) c)

/-- Every polynomial-size language lies in `QSIZEWithExp 1`. -/
theorem PPoly_subset_QSIZEWithExp_one : PPoly ⊆ QSIZEWithExp 1 := by
  intro L hL
  obtain ⟨c, hc⟩ := (mem_PPoly.1 hL).exists_le_two_pow_log
  exact mem_QSIZEWithExp_iff.2 ⟨c, fun n => by simpa only [pow_one] using hc n⟩

/-- Quasipolynomial-size De Morgan circuits `QuasiPPoly` coincide with the union of the
fixed-polylog-exponent families `QSIZEWithExp k`. -/
theorem QuasiPPoly_eq_iUnion_QSIZEWithExp : QuasiPPoly = ⋃ k : ℕ, QSIZEWithExp k := by
  ext L
  simp only [mem_QuasiPPoly, Set.mem_iUnion, mem_QSIZEWithExp_iff, SIZE, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨c, k, hck⟩
    refine ⟨k, c + 1, fun n => (hck n).trans ?_⟩
    calc c * 2 ^ (Nat.log 2 (n + 2)) ^ k
        ≤ 2 ^ c * 2 ^ (Nat.log 2 (n + 2)) ^ k := Nat.mul_le_mul_right _ c.lt_two_pow_self.le
      _ = 2 ^ (c + (Nat.log 2 (n + 2)) ^ k) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ ((c + 1) * (Nat.log 2 (n + 2)) ^ k + (c + 1)) :=
          Nat.pow_le_pow_right Nat.one_lt_two.le (by rw [Nat.add_mul, one_mul]; omega)
  · rintro ⟨k, c, hc⟩
    obtain ⟨C, hC⟩ := exists_mul_two_pow_log_pow_ge (2 ^ c) c k
    refine ⟨C, k + 1, fun n => (hc n).trans ?_⟩
    rw [pow_add, mul_comm (2 ^ (c * (Nat.log 2 (n + 2)) ^ k))]
    exact hC n

/-- **`QuasiPPoly` advice strings up to a polynomial query-length bound `N`**: given
`L ∈ QuasiPPoly` and `N : Polynomial ℕ`, there exist `C K : ℕ` such that at each length `n`, with
`s n = C * 2 ^ ((Nat.log 2 (N.eval n + 2)) ^ K)` and `W n = certLength (N.eval n) (s n)`, there
exists an advice string `α n` of length `(N.eval n + 1) * W n` deciding `L` on every word of length
at most `N.eval n`. -/
theorem QuasiPPoly.exists_evalAdvice {L : Language Bool} (hL : L ∈ QuasiPPoly)
    (N : Polynomial ℕ) :
    ∃ (C K : ℕ) (α : ℕ → List Bool),
      let s := fun n => C * 2 ^ (Nat.log 2 (N.eval n + 2)) ^ K
      let W := fun n => certLength (N.eval n) (s n)
      (∀ n, (α n).length = (N.eval n + 1) * W n) ∧
      ∀ n (x : List Bool), x.length ≤ N.eval n →
        (evalAdvice (s n) (W n) (α n) x = true ↔ x ∈ L) := by
  obtain ⟨c, k, hSIZE⟩ := hL
  choose Cfam hCfam_comp hCfam_sz using fun m =>
    exists_computes_size_eq_complexity (I := interpretation) (f := single (L.slice m))
  refine ⟨c, k, fun n => familyAdvice (N.eval n) (c * 2 ^ (Nat.log 2 (N.eval n + 2)) ^ k) Cfam,
    ?_, ?_⟩
  · intro n
    refine length_familyAdvice fun m hm => ?_
    calc (Cfam m).size = complexity interpretation (single (L.slice m)) := hCfam_sz m
      _ ≤ c * 2 ^ (Nat.log 2 (m + 2)) ^ k := hSIZE m
      _ ≤ c * 2 ^ (Nat.log 2 (N.eval n + 2)) ^ k :=
        Nat.mul_le_mul_left c (Nat.pow_le_pow_right Nat.one_lt_two.le
          (Nat.pow_le_pow_left (Nat.log_mono_right (by omega)) k))
  · intro n x hx
    have hsz : ∀ m ≤ N.eval n, (Cfam m).size ≤ c * 2 ^ (Nat.log 2 (N.eval n + 2)) ^ k :=
      fun m hm =>
        (hCfam_sz m).le.trans ((hSIZE m).trans (Nat.mul_le_mul_left c
          (Nat.pow_le_pow_right Nat.one_lt_two.le
            (Nat.pow_le_pow_left (Nat.log_mono_right (by omega)) k))))
    rw [evalAdvice_familyAdvice hsz hx, hCfam_comp x.length, single_apply,
      Language.slice_eq_true_iff]
    simp only [Fin.getElem_fin, List.ofFn_getElem]

end Cslib.Circuits.Boolean
