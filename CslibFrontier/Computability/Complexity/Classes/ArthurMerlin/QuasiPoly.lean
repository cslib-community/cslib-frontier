/-
Copyright (c) 2026 Sam Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Advice
public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.Exp
public import CslibFrontier.Computability.Complexity.Classes.EXPSPACE
public import CslibFrontier.Computability.Complexity.Classes.EXPSPACE.CircuitLowerBound
public import CslibFrontier.Computability.Complexity.Classes.HardTable
public import CslibFrontier.Computability.Complexity.Classes.Space
public import CslibFrontier.Computability.MCSP.NP
public import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.Complexity.Classes.IP.TQBF
import CslibFrontier.Computability.Complexity.Classes.Inclusions
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Foundations.Data.Nat.LogRpow
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quasipolynomial Merlin–Arthur (`MAQP`), `QPSPACE`, and Shannon-Hard Space Languages

This module develops the quasipolynomial Merlin–Arthur and space hierarchy on canonical
`Turing.MultiTapeTM` and non-uniform De Morgan circuit (`SIZE` / `PPoly`) models, supplying the
definitions, Shannon-hard space lower bounds, and padding bridges supporting super-quasipolynomial
Buhrman–Fortnow–Thierauf lower bounds such as `MAEXP ⊄ QP/poly`:

1. **Quasipolynomial classes:**
   * `Cslib.Circuits.Boolean.QuasiPPoly` and `QuasiPPolyOn`: languages / problems with
     non-uniform De Morgan circuits of size `c * 2 ^ ((Nat.log 2 (n + 2)) ^ k)`.
   * `Cslib.Complexity.MAQP`: uniform quasipolynomial-time Merlin–Arthur
     `⋃ k, MATIME enc (fun n => 2 ^ (Nat.log 2 (n + 2)) ^ k)`.
   * `Cslib.Complexity.QPSPACE`: deterministic quasipolynomial space
     `⋃ k, DSPACE enc (fun n => 2 ^ (Nat.log 2 (n + 2)) ^ k)`.
2. **Explicit Shannon-hard `QPSPACE` languages (`qShannonHardLanguage k`) & `EXPSPACE ⊄ QP/poly`:**
   at length `n`, evaluates on the first `m = (Nat.log 2 (n + 2)) ^ (k + 1)` bits the
   lexicographically first `m`-input truth table exceeding `2 ^ m / (m + 1)` De Morgan gates,
   yielding unconditional `not_QPSPACE_subset_PPolyOn` (`QPSPACE ⊄ P/poly`),
   `forall_exists_mem_QPSPACE_notMem_SIZE_quasipoly` (every fixed quasipolynomial exponent `k` is
   defeated by a `QPSPACE` language), and `not_EXPSPACE_subset_QuasiPPolyOn` (`EXPSPACE ⊄ QP/poly`).
3. **Padding bridges:**
   * `QPSPACE_subset_MAQP_of_PSPACE_subset_MAQP` and `EXPSPACE_subset_MAEXP_of_PSPACE_subset_MAQP`.

## Main definitions

* `Cslib.Circuits.Boolean.QuasiPPoly`, `Cslib.Circuits.Boolean.QuasiPPolyOn`,
  `Cslib.Circuits.Boolean.QSIZEWithExp`.
* `Cslib.Complexity.MAQP`, `Cslib.Complexity.QPSPACE`.
* `Cslib.Complexity.IsFirstHardTable`, `Cslib.Complexity.qPadInEnc`,
  `Cslib.Complexity.qShannonHardLanguage`.

## Main results

* `Cslib.Circuits.Boolean.PPoly_subset_QuasiPPoly`,
  `Cslib.Circuits.Boolean.PPoly_subset_QSIZEWithExp_one`,
  `Cslib.Circuits.Boolean.QuasiPPoly_eq_iUnion_QSIZEWithExp`,
  `Cslib.Circuits.Boolean.QuasiPPoly.exists_evalAdvice`.
* `Cslib.Complexity.PolyTimeReducible.mem_MAQP`, `Cslib.Complexity.MAQP_subset_MAEXP`,
  `Cslib.Complexity.PSPACE_subset_QPSPACE`, `Cslib.Complexity.QPSPACE_subset_EXPSPACE`.
* `Cslib.Complexity.setOf_mem_QPSPACE_of_mem_PSPACE_pad`,
  `Cslib.Complexity.firstHardTableLanguage_mem_QPSPACE`: generic quasipolynomial space padding and
  `Σ₃^P ⊆ PSPACE` membership for lexicographically-first hard truth-table languages.
* `Cslib.Complexity.not_QPSPACE_subset_PPolyOn`,
  `Cslib.Complexity.forall_exists_mem_QPSPACE_notMem_SIZE_quasipoly`,
  `Cslib.Complexity.not_EXPSPACE_subset_QuasiPPolyOn`.
* `Cslib.Complexity.QPSPACE_subset_MAQP_of_PSPACE_subset_MAQP`,
  `Cslib.Complexity.EXPSPACE_subset_MAEXP_of_PSPACE_subset_MAQP`.

## References

* [H. Buhrman, L. Fortnow, T. Thierauf, *Nonrelativizing Separations*][BuhrmanFortnowThierauf1998],
  pp. 8–12.
* [A. Shamir, *IP = PSPACE*][Shamir1992]
* [C. E. Shannon, *The Synthesis of Two-Terminal Switching Circuits*][Shannon1949]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
-/

public section

namespace Cslib.Circuits.Boolean

open Filter Turing.MultiTapeTM

/-! ### Quasipolynomial-size non-uniform De Morgan circuits (`QuasiPPoly`) -/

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

/-- Auxiliary absorption: any `c * 2 ^ (d * (Nat.log 2 (n + 2)) ^ k)` is eventually bounded by
`2 ^ ((Nat.log 2 (n + 2)) ^ (k + 1))`. -/
theorem eventually_mul_two_pow_mul_log_pow_le (c d k : ℕ) :
    ∀ᶠ n in atTop, c * 2 ^ (d * (Nat.log 2 (n + 2)) ^ k) ≤ 2 ^ (Nat.log 2 (n + 2)) ^ (k + 1) := by
  filter_upwards [eventually_ge_atTop (2 ^ (c + d + 2))] with n hn
  have hlog : c + d + 2 ≤ Nat.log 2 (n + 2) :=
    (Nat.le_log_iff_pow_le Nat.one_lt_two (by omega)).2 (hn.trans (by omega))
  set L := Nat.log 2 (n + 2)
  have hL1 : 1 ≤ L := by omega
  have hLk : 1 ≤ L ^ k := Nat.one_le_pow k L hL1
  have hc : c ≤ 2 ^ c := Nat.lt_two_pow_self.le
  have hexp : c + d * L ^ k ≤ L ^ (k + 1) := by
    have h1 : c ≤ c * L ^ k := Nat.le_mul_of_pos_right c hLk
    have h2 : c * L ^ k + d * L ^ k = (c + d) * L ^ k := by ring
    have h3 : (c + d) * L ^ k ≤ L * L ^ k := Nat.mul_le_mul_right _ (by omega)
    rw [pow_succ']
    omega
  calc c * 2 ^ (d * L ^ k)
      ≤ 2 ^ c * 2 ^ (d * L ^ k) := Nat.mul_le_mul_right _ hc
    _ = 2 ^ (c + d * L ^ k) := (pow_add 2 _ _).symm
    _ ≤ 2 ^ (L ^ (k + 1)) := Nat.pow_le_pow_right two_pos hexp

/-- Uniform absorption: any `c * 2 ^ (d * (Nat.log 2 (n + 2)) ^ k)` is bounded at every `n` by
`C * 2 ^ ((Nat.log 2 (n + 2)) ^ (k + 1))`. -/
theorem exists_mul_two_pow_log_pow_ge (c d k : ℕ) :
    ∃ C : ℕ, ∀ n : ℕ,
      c * 2 ^ (d * (Nat.log 2 (n + 2)) ^ k) ≤ C * 2 ^ (Nat.log 2 (n + 2)) ^ (k + 1) := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (eventually_mul_two_pow_mul_log_pow_le c d k)
  refine ⟨max 1 (c * 2 ^ (d * (Nat.log 2 (N₀ + 2)) ^ k)), fun n => ?_⟩
  by_cases hn : N₀ ≤ n
  · exact (hN₀ n hn).trans (Nat.le_mul_of_pos_left _ (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))
  · have hmono : Nat.log 2 (n + 2) ≤ Nat.log 2 (N₀ + 2) := Nat.log_mono_right (by omega)
    have hle : c * 2 ^ (d * (Nat.log 2 (n + 2)) ^ k) ≤
        c * 2 ^ (d * (Nat.log 2 (N₀ + 2)) ^ k) :=
      Nat.mul_le_mul_left c (Nat.pow_le_pow_right two_pos
        (Nat.mul_le_mul_left d (Nat.pow_le_pow_left hmono k)))
    exact hle.trans ((le_max_right 1 _).trans (Nat.le_mul_of_pos_right _ Nat.one_le_two_pow))

/-- **`P/poly ⊆ QP/poly`**: polynomial-size circuits are quasipolynomial-size circuits. -/
theorem PPoly_subset_QuasiPPoly : PPoly ⊆ QuasiPPoly := by
  intro L hL
  obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.1 (mem_PPoly.1 hL)
  obtain ⟨C, hC⟩ := exists_mul_two_pow_log_pow_ge c (2 * d) 1
  refine ⟨C, 2, fun n => (hcd n).trans ?_⟩
  have hlog1 : 1 ≤ Nat.log 2 (n + 2) :=
    (Nat.le_log_iff_pow_le Nat.one_lt_two (by omega)).2 (by omega)
  have hn1 : n + 1 ≤ 2 ^ (Nat.log 2 (n + 2) + 1) :=
    (Nat.le_succ _).trans (Nat.lt_pow_succ_log_self Nat.one_lt_two (n + 2)).le
  have hpow : (n + 1) ^ d ≤ 2 ^ (2 * d * (Nat.log 2 (n + 2)) ^ 1) := by
    calc (n + 1) ^ d
        ≤ (2 ^ (Nat.log 2 (n + 2) + 1)) ^ d := Nat.pow_le_pow_left hn1 d
      _ = 2 ^ (d * (Nat.log 2 (n + 2) + 1)) := by rw [← pow_mul, Nat.mul_comm]
      _ ≤ 2 ^ (2 * d * (Nat.log 2 (n + 2)) ^ 1) := by
        refine Nat.pow_le_pow_right two_pos ?_
        rw [pow_one]
        nlinarith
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
  have hlog : 1 ≤ Nat.log 2 (n + 2) :=
    (Nat.le_log_iff_pow_le Nat.one_lt_two (by omega)).2 (by omega)
  exact Nat.pow_le_pow_right Nat.one_lt_two.le
    (Nat.add_le_add_right (Nat.mul_le_mul_left c (Nat.pow_le_pow_right hlog hk)) c)

/-- Any polynomial bound `c * (n + 1) ^ k` is dominated by the `k = 1` fixed-exponent
quasipolynomial envelope `2 ^ ((c + k) * (Nat.log 2 (n + 2)) ^ 1 + (c + k))`. -/
theorem mul_succ_pow_le_two_pow_log (c k n : ℕ) :
    c * (n + 1) ^ k ≤ 2 ^ ((c + k) * (Nat.log 2 (n + 2)) ^ 1 + (c + k)) := by
  have hn1 : n + 1 ≤ 2 ^ (Nat.log 2 (n + 2) + 1) :=
    (Nat.le_succ _).trans (Nat.lt_pow_succ_log_self Nat.one_lt_two (n + 2)).le
  calc c * (n + 1) ^ k
      ≤ 2 ^ c * (2 ^ (Nat.log 2 (n + 2) + 1)) ^ k :=
        Nat.mul_le_mul c.lt_two_pow_self.le (Nat.pow_le_pow_left hn1 k)
    _ = 2 ^ (c + (Nat.log 2 (n + 2) + 1) * k) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ ((c + k) * (Nat.log 2 (n + 2)) ^ 1 + (c + k)) := by
        refine Nat.pow_le_pow_right Nat.one_lt_two.le ?_
        rw [pow_one]
        nlinarith

/-- Every polynomial-size language lies in `QSIZEWithExp 1`. -/
theorem PPoly_subset_QSIZEWithExp_one : PPoly ⊆ QSIZEWithExp 1 := by
  intro L hL
  obtain ⟨c, k, hck⟩ := polynomiallyBounded_iff_le.1 (mem_PPoly.1 hL)
  exact mem_QSIZEWithExp_iff.2 ⟨c + k, fun n => (hck n).trans (mul_succ_pow_le_two_pow_log c k n)⟩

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
        Nat.mul_le_mul_left c (Nat.pow_le_pow_right two_pos
          (Nat.pow_le_pow_left (Nat.log_mono_right (by omega)) k))
  · intro n x hx
    have hsz : ∀ m ≤ N.eval n, (Cfam m).size ≤ c * 2 ^ (Nat.log 2 (N.eval n + 2)) ^ k :=
      fun m hm =>
        (hCfam_sz m).le.trans ((hSIZE m).trans (Nat.mul_le_mul_left c
          (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_left (Nat.log_mono_right (by omega)) k))))
    rw [evalAdvice_familyAdvice hsz hx, hCfam_comp x.length, single_apply,
      Language.slice_eq_true_iff]
    simp only [Fin.getElem_fin, List.ofFn_getElem]

end Cslib.Circuits.Boolean

namespace Cslib.Complexity

open Circuits Circuits.Boolean Finset Filter _root_.Turing.MultiTapeTM

variable {α : Type} {enc : α ↪ List Bool} {A : Set α}

/-! ### Uniform quasipolynomial Merlin–Arthur (`MAQP`) and quasipolynomial space (`QPSPACE`) -/

/-- **Uniform quasipolynomial-time Merlin–Arthur (`MAQP`)**: the union of
`MATIME enc (fun n => 2 ^ (Nat.log 2 (n + 2)) ^ k)` over `k : ℕ`, matching `MAEXP` and `QPNP`. -/
@[expose] def MAQP (enc : α ↪ List Bool) : Set (Set α) :=
  ⋃ k, MATIME enc fun n => 2 ^ (Nat.log 2 (n + 2)) ^ k

/-- Membership characterization of `MAQP`. -/
theorem mem_MAQP_iff : A ∈ MAQP enc ↔ ∃ k, A ∈ MATIME enc fun n => 2 ^ (Nat.log 2 (n + 2)) ^ k :=
  Set.mem_iUnion

/-- **Deterministic quasipolynomial space (`QPSPACE`)**: the union of
`DSPACE enc (fun n => 2 ^ (Nat.log 2 (n + 2)) ^ k)` over `k : ℕ`. -/
@[expose] def QPSPACE (enc : α ↪ List Bool) : Set (Set α) :=
  ⋃ k, DSPACE enc fun n => 2 ^ (Nat.log 2 (n + 2)) ^ k

/-- Membership characterization of `QPSPACE`. -/
theorem mem_QPSPACE_iff :
    A ∈ QPSPACE enc ↔ ∃ k, A ∈ DSPACE enc fun n => 2 ^ (Nat.log 2 (n + 2)) ^ k :=
  Set.mem_iUnion

/-- Any `MATIME` class bounded by `c * 2 ^ (d * (Nat.log 2 (n + 2)) ^ k)` lies in `MAQP`. -/
theorem MATIME_quasipoly_subset_MAQP (c d k : ℕ) :
    MATIME enc (fun n => c * 2 ^ (d * (Nat.log 2 (n + 2)) ^ k)) ⊆ MAQP enc := fun _ hA =>
  mem_MAQP_iff.mpr ⟨k + 1,
    MATIME_mono_of_eventually_le (eventually_mul_two_pow_mul_log_pow_le c d k) hA⟩

/-- Any `DSPACE` class bounded by `c * 2 ^ (d * (Nat.log 2 (n + 2)) ^ k)` lies in `QPSPACE`. -/
theorem DSPACE_quasipoly_subset_QPSPACE (c d k : ℕ) :
    DSPACE enc (fun n => c * 2 ^ (d * (Nat.log 2 (n + 2)) ^ k)) ⊆ QPSPACE enc := fun _ hA =>
  mem_QPSPACE_iff.mpr ⟨k + 1,
    DSPACE_mono_of_eventually_le (eventually_mul_two_pow_mul_log_pow_le c d k) hA⟩

/-- **`MAQP ⊆ MAEXP`**: every quasipolynomial Merlin–Arthur time bound is subexponential. -/
theorem MAQP_subset_MAEXP : MAQP enc ⊆ MAEXP enc := fun _ hA => by
  obtain ⟨k, hk⟩ := mem_MAQP_iff.mp hA
  refine mem_MAEXP_iff.mpr ⟨k, MATIME_mono_of_eventually_le ?_ hk⟩
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hlog : Nat.log 2 (n + 2) ≤ n := by
    have hlt : n + 2 < 2 ^ (n + 1) := by
      induction n, hn using Nat.le_induction with
      | base => norm_num
      | succ m hm ih => rw [pow_succ']; omega
    have := (Nat.log_lt_iff_lt_pow Nat.one_lt_two (by omega)).2 hlt
    omega
  exact Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_left hlog k)

/-- **`PSPACE ⊆ QPSPACE`**. -/
theorem PSPACE_subset_QPSPACE : PSPACE enc ⊆ QPSPACE enc := fun _ hA => by
  obtain ⟨k, hk⟩ := mem_PSPACE_iff_exists_mem_DSPACE.mp hA
  refine DSPACE_quasipoly_subset_QPSPACE 1 (2 * k) 1 (DSPACE_mono (fun n => ?_) hk)
  have hlog1 : 1 ≤ Nat.log 2 (n + 2) :=
    (Nat.le_log_iff_pow_le Nat.one_lt_two (by omega)).2 (by omega)
  have hn1 : n ≤ 2 ^ (Nat.log 2 (n + 2) + 1) :=
    (Nat.le_add_right n 2).trans (Nat.lt_pow_succ_log_self Nat.one_lt_two (n + 2)).le
  calc n ^ k
      ≤ (2 ^ (Nat.log 2 (n + 2) + 1)) ^ k := Nat.pow_le_pow_left hn1 k
    _ = 2 ^ (k * (Nat.log 2 (n + 2) + 1)) := by rw [← pow_mul, Nat.mul_comm]
    _ ≤ 1 * 2 ^ (2 * k * (Nat.log 2 (n + 2)) ^ 1) := by
      rw [one_mul, pow_one]
      exact Nat.pow_le_pow_right two_pos (by nlinarith)

/-- **`QPSPACE ⊆ EXPSPACE`**. -/
theorem QPSPACE_subset_EXPSPACE : QPSPACE enc ⊆ EXPSPACE enc := fun _ hA => by
  obtain ⟨k, hk⟩ := mem_QPSPACE_iff.mp hA
  refine mem_EXPSPACE_iff.mpr ⟨k, DSPACE_mono_of_eventually_le ?_ hk⟩
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hlog : Nat.log 2 (n + 2) ≤ n := by
    have hlt : n + 2 < 2 ^ (n + 1) := by
      induction n, hn using Nat.le_induction with
      | base => norm_num
      | succ m hm ih => rw [pow_succ']; omega
    have := (Nat.log_lt_iff_lt_pow Nat.one_lt_two (by omega)).2 hlt
    omega
  exact Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_left hlog k)

/-- **`MAQP` is closed under polynomial-time many-one reductions**. -/
theorem PolyTimeReducible.mem_MAQP {β : Type} {encB : β ↪ List Bool} {B : Set β}
    (h : PolyTimeReducible enc encB A B) (hB : B ∈ MAQP encB) : A ∈ MAQP enc := by
  obtain ⟨f, hf, hAB⟩ := h
  obtain ⟨k, hBk⟩ := mem_MAQP_iff.mp hB
  obtain ⟨V, c, hV, hVB⟩ := mem_MATIME_iff.mp hBk
  let encTripleA := encProd enc (encProd encBits encBits)
  let encTripleB := encProd encB (encProd encBits encBits)
  obtain ⟨Tf, Sf, hTf, hSf, hfO⟩ := hf.exists_computableInO
  obtain ⟨cf, df, hcf⟩ := hTf.exists_le
  obtain ⟨cl, dl, hcl⟩ := hf.polyBounded_length.exists_le
  have hfst := (ComputableInDegree.fst enc (encProd encBits encBits)).inO_one
  have hsnd := (ComputableInDegree.snd enc (encProd encBits encBits)).inO_one
  have hmap := (hfO.comp hfst).prod hsnd
  have hcomp := hV.comp hmap
  -- Bound `Nat.log 2 (cl * (n + 1) ^ dl + 2)` by `C_log * Nat.log 2 (n + 2)`.
  set C_log := cl + 2 * dl + 4
  have hlog_bound (n : ℕ) :
      Nat.log 2 (cl * (n + 1) ^ dl + 2) ≤ C_log * Nat.log 2 (n + 2) := by
    have hL1 : 1 ≤ Nat.log 2 (n + 2) :=
      (Nat.le_log_iff_pow_le Nat.one_lt_two (by omega)).2 (by omega)
    have hn1 : n + 1 ≤ 2 ^ (Nat.log 2 (n + 2) + 1) :=
      (Nat.le_succ _).trans (Nat.lt_pow_succ_log_self Nat.one_lt_two (n + 2)).le
    have hcl2 : cl + 2 ≤ 2 ^ (cl + 2) := Nat.lt_two_pow_self.le
    have hpow : cl * (n + 1) ^ dl + 2 < 2 ^ (C_log * Nat.log 2 (n + 2) + 1) := by
      have h1 : (n + 1) ^ dl ≤ 2 ^ (2 * dl * Nat.log 2 (n + 2)) := by
        calc (n + 1) ^ dl ≤ (2 ^ (Nat.log 2 (n + 2) + 1)) ^ dl := Nat.pow_le_pow_left hn1 dl
          _ = 2 ^ (dl * (Nat.log 2 (n + 2) + 1)) := by rw [← pow_mul, Nat.mul_comm]
          _ ≤ 2 ^ (2 * dl * Nat.log 2 (n + 2)) := Nat.pow_le_pow_right two_pos (by nlinarith)
      have h2 : 1 ≤ (n + 1) ^ dl := Nat.one_le_pow _ _ (Nat.succ_pos n)
      calc cl * (n + 1) ^ dl + 2
          ≤ (cl + 2) * (n + 1) ^ dl := by nlinarith
        _ ≤ 2 ^ (cl + 2) * 2 ^ (2 * dl * Nat.log 2 (n + 2)) := Nat.mul_le_mul hcl2 h1
        _ = 2 ^ (cl + 2 + 2 * dl * Nat.log 2 (n + 2)) := (pow_add 2 _ _).symm
        _ < 2 ^ (C_log * Nat.log 2 (n + 2) + 1) := by
          refine Nat.pow_lt_pow_right Nat.one_lt_two ?_
          dsimp only [C_log]
          nlinarith
    have := (Nat.log_lt_iff_lt_pow Nat.one_lt_two (by omega)).2 hpow
    omega
  set d_exp := C_log ^ k + 2 * (df + dl) + 2
  set c_fac := 2 * c + cf + cl + 16
  refine MATIME_quasipoly_subset_MAQP c_fac d_exp (max k 1) ?_
  refine mem_MATIME_of_time_le (c := 1) (K := 16) hcomp ?_ ?_
  · intro a L hL u v huL hvL
    set n := (enc a).length
    have hL1 : 1 ≤ Nat.log 2 (n + 2) :=
      (Nat.le_log_iff_pow_le Nat.one_lt_two (by omega)).2 (by omega)
    have hpow_n (e : ℕ) : (n + 1) ^ e ≤ 2 ^ (2 * e * (Nat.log 2 (n + 2)) ^ max k 1) := by
      have hn1 : n + 1 ≤ 2 ^ (Nat.log 2 (n + 2) + 1) :=
        (Nat.le_succ _).trans (Nat.lt_pow_succ_log_self Nat.one_lt_two (n + 2)).le
      have hlog_pow : Nat.log 2 (n + 2) ≤ (Nat.log 2 (n + 2)) ^ max k 1 :=
        Nat.le_self_pow (by omega) _
      calc (n + 1) ^ e ≤ (2 ^ (Nat.log 2 (n + 2) + 1)) ^ e := Nat.pow_le_pow_left hn1 e
        _ = 2 ^ (e * (Nat.log 2 (n + 2) + 1)) := by rw [← pow_mul, Nat.mul_comm]
        _ ≤ 2 ^ (2 * e * (Nat.log 2 (n + 2)) ^ max k 1) :=
          Nat.pow_le_pow_right two_pos (by nlinarith)
    have hTf_le : Tf a ≤ cf * 2 ^ (d_exp * (Nat.log 2 (n + 2)) ^ max k 1) :=
      (hcf a).trans (Nat.mul_le_mul_left cf ((hpow_n df).trans
        (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right _ (by dsimp only [d_exp]; omega)))))
    have hfl_le : (encB (f a)).length ≤ cl * 2 ^ (d_exp * (Nat.log 2 (n + 2)) ^ max k 1) :=
      (hcl a).trans (Nat.mul_le_mul_left cl ((hpow_n dl).trans
        (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right _ (by dsimp only [d_exp]; omega)))))
    have htL : c_fac * 2 ^ (d_exp * (Nat.log 2 (n + 2)) ^ max k 1) ≤ L := by omega
    have hlenA : (encTripleA (a, (u, v))).length = 2 * n + 1 + (2 * L + 1 + L) := by
      simp only [encTripleA, length_encProd, encBits_apply, huL, hvL, n]
    have hlenB : (encTripleB (f a, (u, v))).length =
        2 * (encB (f a)).length + 1 + (2 * L + 1 + L) := by
      simp only [encTripleB, length_encProd, encBits_apply, huL, hvL]
    dsimp only [Function.comp_apply]
    change _ ≤ 16 * (encTripleA (a, (u, v))).length + 16
    rw [hlenA, hlenB]
    have h2pos : 1 ≤ 2 ^ (d_exp * (Nat.log 2 (n + 2)) ^ max k 1) := Nat.one_le_two_pow
    have : cf * 2 ^ (d_exp * (Nat.log 2 (n + 2)) ^ max k 1) +
        2 * (cl * 2 ^ (d_exp * (Nat.log 2 (n + 2)) ^ max k 1)) ≤ 2 * L := by
      dsimp only [c_fac] at htL
      nlinarith
    omega
  · intro a L hL
    set n := (enc a).length
    have hL1 : 1 ≤ Nat.log 2 (n + 2) :=
      (Nat.le_log_iff_pow_le Nat.one_lt_two (by omega)).2 (by omega)
    have hfa_log : (Nat.log 2 ((encB (f a)).length + 2)) ^ k ≤
        d_exp * (Nat.log 2 (n + 2)) ^ max k 1 := by
      have h1 : Nat.log 2 ((encB (f a)).length + 2) ≤ C_log * Nat.log 2 (n + 2) :=
        (Nat.log_mono_right (Nat.add_le_add_right (hcl a) 2)).trans (hlog_bound n)
      calc (Nat.log 2 ((encB (f a)).length + 2)) ^ k
          ≤ (C_log * Nat.log 2 (n + 2)) ^ k := Nat.pow_le_pow_left h1 k
        _ = C_log ^ k * (Nat.log 2 (n + 2)) ^ k := Nat.mul_pow _ _ k
        _ ≤ d_exp * (Nat.log 2 (n + 2)) ^ max k 1 :=
          Nat.mul_le_mul (by dsimp only [d_exp]; omega)
            (Nat.pow_le_pow_right hL1 (le_max_left k 1))
    have hthresh : c * 2 ^ (Nat.log 2 ((encB (f a)).length + 2)) ^ k + c ≤ L := by
      have h2 := Nat.pow_le_pow_right two_pos hfa_log
      have h2pos : 1 ≤ 2 ^ (d_exp * (Nat.log 2 (n + 2)) ^ max k 1) := Nat.one_le_two_pow
      have hmul : c * 2 ^ (Nat.log 2 ((encB (f a)).length + 2)) ^ k ≤
          c * 2 ^ (d_exp * (Nat.log 2 (n + 2)) ^ max k 1) := Nat.mul_le_mul_left c h2
      dsimp only [c_fac] at hL
      nlinarith
    have hspec := hVB (f a) L hthresh
    exact ⟨fun ha => hspec.1 ((hAB a).1 ha), fun ha => hspec.2 (mt (hAB a).2 ha)⟩

/-! ### Shannon-hard `QPSPACE` languages (`QPSPACE ⊄ P/poly`, fixed-`k`, `EXPSPACE ⊄ QP/poly`) -/

/-- The truth-table arity `(Nat.log 2 (n + 2)) ^ (k + 1)` for `qShannonHardLanguage k`. -/
private def qArity (k n : ℕ) : ℕ := (Nat.log 2 (n + 2)) ^ (k + 1)

private theorem eventually_qArity_le (k : ℕ) : ∀ᶠ n in atTop, qArity k n ≤ n := by
  have h := Nat.eventually_mul_log_add_pow_le_rpow (b := 2) Nat.one_lt_two 2 0 (k + 1)
    (K := (1 : ℝ)) one_pos one_pos
  filter_upwards [h] with n hn
  simp only [one_mul, Nat.cast_zero, add_zero, Real.rpow_one] at hn
  exact_mod_cast hn

private theorem eventually_le_qArity (k N : ℕ) : ∀ᶠ n in atTop, N ≤ qArity k n := by
  filter_upwards [eventually_ge_atTop (2 ^ N)] with n hn
  have hlog : N ≤ Nat.log 2 (n + 2) :=
    (Nat.le_log_iff_pow_le Nat.one_lt_two (by omega)).2 (hn.trans (by omega))
  exact hlog.trans (Nat.le_self_pow (Nat.succ_ne_zero k) _)

private def IsQHard (k n N : ℕ) (T : List Bool) : Prop :=
  T.length = N ∧
    N / (qArity k n + 1) < complexity interpretation (single (MCSP.tableFunction (qArity k n) T))

private theorem eventually_exists_isQHard (k : ℕ) :
    ∀ᶠ n in atTop, ∃ T, IsQHard k n (2 ^ qArity k n) T := by
  obtain ⟨M₀, hM₀⟩ := exists_shannonHard_div_of_ge (c := 1) le_rfl
  filter_upwards [eventually_le_qArity k M₀] with n hm
  obtain ⟨T, hlen, hhard⟩ := hM₀ (qArity k n) hm
  exact ⟨T, hlen, by simpa only [one_mul] using hhard⟩

/-- **Explicit Shannon-hard `QPSPACE` language at exponent `k`**: at each input length `n`,
evaluates on the first `m = (Nat.log 2 (n + 2)) ^ (k + 1)` bits the lexicographically first
`m`-input truth table whose De Morgan circuit complexity exceeds `2 ^ m / (m + 1)`. -/
def qShannonHardLanguage (k : ℕ) : Language Bool :=
  {x | ∃ T, IsFirstHardTable (IsQHard k x.length (2 ^ qArity k x.length)) T ∧
    MCSP.tableValue T (x.take (qArity k x.length)) = true}

open ComputableInPolyTime in
private theorem computableInPolyTime_qArity (k : ℕ) :
    ComputableInPolyTime (fun x : List Bool => qArity k x.length) encBits encUnary := by
  have hlog : ComputableInPolyTime (fun x : List Bool => Nat.log 2 (x.length + 2))
      encBits encUnary :=
    unary_log_two.comp (unary_add' length_bits (const 2))
  exact (unary_pow (k + 1)).comp hlog

/-- Quasipolynomial space padding from `PSPACE`: for any polynomial-time unary-computable
exponent `ν : List Bool → ℕ` bounded by `ν x ≤ (Nat.log 2 (x.length + 2)) ^ r`, substituting
`N = 2 ^ ν x` into a `PSPACE` language on `qPadInEnc` lands in `QPSPACE encBits`. -/
theorem setOf_mem_QPSPACE_of_mem_PSPACE_pad {B : Set (List Bool × ℕ)} {ν : List Bool → ℕ} {r : ℕ}
    (hν : ComputableInPolyTime ν encBits encUnary)
    (hν_le : ∀ x : List Bool, ν x ≤ (Nat.log 2 (x.length + 2)) ^ r)
    (hB : B ∈ PSPACE qPadInEnc) :
    {x : List Bool | (x, 2 ^ ν x) ∈ B} ∈ QPSPACE encBits := by
  obtain ⟨K, E, t, hdec⟩ := exists_decidableInTimeAndSpace_of_mem_PSPACE_pad hν hB
  set expDeg := max r 1
  refine DSPACE_quasipoly_subset_QPSPACE 1 (3 * E) expDeg
    (mem_DSPACE_iff.mpr ⟨K, 0, t, hdec.mono (fun _ => le_rfl) fun x => ?_⟩)
  set n := x.length
  set L := Nat.log 2 (n + 2)
  have hL1 : 1 ≤ L := (Nat.le_log_iff_pow_le Nat.one_lt_two (by omega)).2 (by omega)
  have hLr : ν x ≤ L ^ expDeg :=
    (hν_le x).trans (Nat.pow_le_pow_right hL1 (le_max_left r 1))
  have hL1e : L ≤ L ^ expDeg := Nat.le_self_pow (by dsimp only [expDeg]; omega) L
  have hn1 : n + 1 ≤ 2 ^ (2 * L) := by
    have h1 : n + 1 ≤ 2 ^ (L + 1) :=
      (Nat.le_succ _).trans (Nat.lt_pow_succ_log_self Nat.one_lt_two (n + 2)).le
    exact h1.trans (Nat.pow_le_pow_right two_pos (by omega))
  have hpow : (n + 1) ^ E * 2 ^ (E * ν x) ≤ 2 ^ (3 * E * L ^ expDeg) := by
    calc (n + 1) ^ E * 2 ^ (E * ν x)
        ≤ (2 ^ (2 * L)) ^ E * 2 ^ (E * L ^ expDeg) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hn1 E)
            (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left E hLr))
      _ = 2 ^ (2 * E * L + E * L ^ expDeg) := by rw [← pow_mul, ← pow_add]; congr 1; ring
      _ ≤ 2 ^ (3 * E * L ^ expDeg) := Nat.pow_le_pow_right two_pos (by nlinarith)
  simpa only [one_mul, add_zero, encBits_apply] using Nat.mul_le_mul_left K hpow

/-- **First-hard-table languages lie in `QPSPACE`**: given a polynomially computable arity
`arity n ≤ (Nat.log 2 (n + 2)) ^ r`, threshold `thresh n N`, hardness predicate `Hard n N`
supported on length-`N` truth tables, and polynomial-time refuter `ver` that is sound and complete
on certificates of length at most `certLength L L` (where `L` is the padded input length), the
language evaluating the lexicographically least `Hard`-table on the first `arity |x|` bits of `x`
belongs to `QPSPACE encBits`. -/
theorem firstHardTableLanguage_mem_QPSPACE
    {arity : ℕ → ℕ} {r : ℕ} {thresh : ℕ → ℕ → ℕ}
    {Hard : ℕ → ℕ → List Bool → Prop}
    {ver : (List Bool × ℕ) × List Bool → Bool}
    (harity_pt : ComputableInPolyTime (fun x : List Bool => arity x.length) encBits encUnary)
    (harity_le : ∀ n, arity n ≤ (Nat.log 2 (n + 2)) ^ r)
    (hthresh_pt : ComputableInPolyTime (fun p : List Bool × ℕ => thresh p.1.length p.2)
      qPadInEnc encNat)
    (hver_pt : ComputableInPolyTime ver (encProd (encProd encBits encNat) encBits) encBool)
    (hHard_len : ∀ n N T, Hard n N T → T.length = N)
    (hsound : ∀ n T w, T.length = 2 ^ arity n →
      ver ((T, thresh n (2 ^ arity n)), w) = true → ¬ Hard n (2 ^ arity n) T)
    (hcomplete : ∀ x T, T.length = 2 ^ arity x.length →
      ¬ Hard x.length (2 ^ arity x.length) T →
      ∃ u : List Bool,
        u.length ≤ certLength (qPadInEnc (x, 2 ^ arity x.length)).length
          (qPadInEnc (x, 2 ^ arity x.length)).length ∧
        ∀ extra, ver ((T, thresh x.length (2 ^ arity x.length)), u ++ extra) = true) :
    ({x : List Bool | ∃ T, IsFirstHardTable (Hard x.length (2 ^ arity x.length)) T ∧
      MCSP.tableValue T (x.take (arity x.length)) = true} : Set (List Bool)) ∈
      QPSPACE encBits := by
  have hPSPACE := paddedFirstHardLanguage_mem_PSPACE harity_pt hthresh_pt hver_pt hHard_len hsound
    hcomplete
  have heq : ({x : List Bool | ∃ T, IsFirstHardTable (Hard x.length (2 ^ arity x.length)) T ∧
      MCSP.tableValue T (x.take (arity x.length)) = true} : Set (List Bool)) =
      {x : List Bool | (x, 2 ^ arity x.length) ∈
        {p : List Bool × ℕ | p.2 = 2 ^ arity p.1.length ∧
          ∃ T, IsFirstHardTable (Hard p.1.length p.2) T ∧
            MCSP.tableValue T (p.1.take (arity p.1.length)) = true}} := by
    ext x; simp
  rw [heq]
  exact setOf_mem_QPSPACE_of_mem_PSPACE_pad harity_pt (fun x => harity_le x.length) hPSPACE

/-- **`qShannonHardLanguage k` lies in `QPSPACE encBits`** for every `k : ℕ`. -/
theorem qShannonHardLanguage_mem_QPSPACE (k : ℕ) :
    (qShannonHardLanguage k : Set (List Bool)) ∈ QPSPACE encBits := by
  refine firstHardTableLanguage_mem_QPSPACE (r := k + 1)
    (thresh := fun n N => N / (qArity k n + 1)) (Hard := IsQHard k) (ver := MCSP.tableVerifier)
    (computableInPolyTime_qArity k) (fun _ => le_rfl) ?_ MCSP.computableInPolyTime_tableVerifier
    (fun _ _ _ h => h.1)
    (fun n T w hT hV hHard => not_le.2 hHard.2 (MCSP.complexity_le_of_tableVerifier hT hV))
    fun x T hT hNot => ?_
  · open ComputableInPolyTime in
    exact unary_to_binary.comp (unary_div' (snd encBits encUnary)
      (unary_add' ((computableInPolyTime_qArity k).comp (fst encBits encUnary)) (const 1)))
  · have heasy : complexity interpretation (single (MCSP.tableFunction (qArity k x.length) T)) ≤
        2 ^ qArity k x.length / (qArity k x.length + 1) :=
      not_lt.1 fun h => hNot ⟨hT, h⟩
    obtain ⟨u, hu, hV⟩ := MCSP.exists_tableVerifier_append hT heasy
    exact ⟨u, hu.trans_le (certLength_budget_le_qPadLen (qArity k) x), hV⟩

/-- For all sufficiently large `n`, the `n`-bit slice of `qShannonHardLanguage k` requires more
than `2 ^ m / (m + 1) - 2` De Morgan gates where `m = (Nat.log 2 (n + 2)) ^ (k + 1)`. -/
theorem eventually_qShannon_lt_complexity_slice (k : ℕ) :
    ∀ᶠ n in atTop,
      2 ^ (Nat.log 2 (n + 2)) ^ (k + 1) / ((Nat.log 2 (n + 2)) ^ (k + 1) + 1) <
        complexity interpretation (single ((qShannonHardLanguage k).slice n)) + 2 := by
  filter_upwards [eventually_exists_isQHard k, eventually_qArity_le k] with n hex hm
  obtain ⟨T, hT⟩ := exists_isFirstHardTable hex
  exact hT.1.2.trans_le
    (complexity_tableFunction_le_slice_firstHardTable (m := qArity k)
      (Hard := fun r => IsQHard k r (2 ^ qArity k r)) (fun _ => Iff.rfl) (fun _ h => h.1) hT hm)

/-- **`qShannonHardLanguage k` escapes `SIZE (c * 2 ^ (d * (Nat.log 2 (n + 2)) ^ k))`** for all
`c d : ℕ`. -/
theorem qShannonHardLanguage_notMem_SIZE_quasipoly (k c d : ℕ) :
    qShannonHardLanguage k ∉ SIZE fun n => c * 2 ^ (d * (Nat.log 2 (n + 2)) ^ k) := by
  intro hSIZE
  have hpoly : PolynomiallyBounded (fun t => 2 * t + 3) := by fun_prop
  have hm_tend : Tendsto (fun n => (Nat.log 2 (n + 2)) ^ (k + 1) / 2) atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨2 ^ (2 * b + 2), fun n hn => by
      have hlog : 2 * b + 2 ≤ Nat.log 2 (n + 2) :=
        (Nat.le_log_iff_pow_le Nat.one_lt_two (by omega)).2 (hn.trans (by omega))
      have hpow : 2 * b + 2 ≤ (Nat.log 2 (n + 2)) ^ (k + 1) :=
        hlog.trans (Nat.le_self_pow (Nat.succ_ne_zero k) _)
      omega⟩
  have hdom : ∀ᶠ n in atTop,
      (c * 2 ^ (d * (Nat.log 2 (n + 2)) ^ k) + 2) * ((Nat.log 2 (n + 2)) ^ (k + 1) + 1) <
        2 ^ (Nat.log 2 (n + 2)) ^ (k + 1) := by
    filter_upwards [eventually_ge_atTop (2 ^ (2 * (c + d + 4))),
      hm_tend.eventually hpoly.eventually_lt_two_pow] with n hn hmp
    set L := Nat.log 2 (n + 2)
    set m := L ^ (k + 1)
    have hL : 2 * (c + d + 4) ≤ L :=
      (Nat.le_log_iff_pow_le Nat.one_lt_two (by omega)).2 (hn.trans (by omega))
    have hLk_pos : 1 ≤ L ^ k := Nat.one_le_pow k L (by omega)
    have hc2 : c + 2 ≤ 2 ^ (c + 2) := Nat.lt_two_pow_self.le
    have h1 : c * 2 ^ (d * L ^ k) + 2 ≤ 2 ^ (m / 2) := by
      have ha : c * 2 ^ (d * L ^ k) + 2 ≤ (c + 2) * 2 ^ (d * L ^ k) := by
        have := Nat.one_le_two_pow (n := d * L ^ k); nlinarith
      have hb : (c + 2) + d * L ^ k ≤ m / 2 := by
        have h1 : c + 2 ≤ (c + 2) * L ^ k := Nat.le_mul_of_pos_right _ hLk_pos
        have hadd : (c + 2) * L ^ k + d * L ^ k = (c + d + 2) * L ^ k := by ring
        have h2 : 2 * ((c + d + 2) * L ^ k) ≤ L * L ^ k := by
          rw [← Nat.mul_assoc]
          exact Nat.mul_le_mul_right _ (by omega)
        have hm_eq : m = L * L ^ k := pow_succ' L k
        omega
      calc c * 2 ^ (d * L ^ k) + 2
          ≤ (c + 2) * 2 ^ (d * L ^ k) := ha
        _ ≤ 2 ^ (c + 2) * 2 ^ (d * L ^ k) := Nat.mul_le_mul_right _ hc2
        _ = 2 ^ ((c + 2) + d * L ^ k) := (pow_add 2 _ _).symm
        _ ≤ 2 ^ (m / 2) := Nat.pow_le_pow_right two_pos hb
    have h2 : m + 1 < 2 ^ (m / 2) := lt_of_le_of_lt (by omega : m + 1 ≤ 2 * (m / 2) + 3) hmp
    calc (c * 2 ^ (d * L ^ k) + 2) * (m + 1)
        ≤ 2 ^ (m / 2) * (m + 1) := Nat.mul_le_mul_right _ h1
      _ < 2 ^ (m / 2) * 2 ^ (m / 2) := Nat.mul_lt_mul_of_pos_left h2 (Nat.two_pow_pos _)
      _ = 2 ^ (m / 2 + m / 2) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ m := Nat.pow_le_pow_right two_pos (by omega)
  obtain ⟨n, hhard, hlt⟩ := ((eventually_qShannon_lt_complexity_slice k).and hdom).exists
  have hle : complexity interpretation (single ((qShannonHardLanguage k).slice n)) ≤
      c * 2 ^ (d * (Nat.log 2 (n + 2)) ^ k) := hSIZE n
  have hdiv : c * 2 ^ (d * (Nat.log 2 (n + 2)) ^ k) + 2 ≤
      2 ^ (Nat.log 2 (n + 2)) ^ (k + 1) / ((Nat.log 2 (n + 2)) ^ (k + 1) + 1) :=
    (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr hlt.le
  omega

/-- **`qShannonHardLanguage 1 ∉ P/poly`**: a single explicit `QPSPACE` language defeats every
polynomial-size De Morgan circuit family. -/
theorem qShannonHardLanguage_one_notMem_PPoly : qShannonHardLanguage 1 ∉ PPoly := by
  intro hP
  obtain ⟨c, hc⟩ := mem_PPoly_iff_exists_mem_SIZE.mp hP
  refine qShannonHardLanguage_notMem_SIZE_quasipoly 1 c (2 * c) (SIZE_mono (fun n => ?_) hc)
  have hlog1 : 1 ≤ Nat.log 2 (n + 2) :=
    (Nat.le_log_iff_pow_le Nat.one_lt_two (by omega)).2 (by omega)
  have hn1 : n + 1 ≤ 2 ^ (Nat.log 2 (n + 2) + 1) :=
    (Nat.le_succ _).trans (Nat.lt_pow_succ_log_self Nat.one_lt_two (n + 2)).le
  refine Nat.mul_le_mul_left c ?_
  calc (n + 1) ^ c
      ≤ (2 ^ (Nat.log 2 (n + 2) + 1)) ^ c := Nat.pow_le_pow_left hn1 c
    _ = 2 ^ (c * (Nat.log 2 (n + 2) + 1)) := by rw [← pow_mul, Nat.mul_comm]
    _ ≤ 2 ^ (2 * c * (Nat.log 2 (n + 2)) ^ 1) := by
        rw [pow_one]
        exact Nat.pow_le_pow_right two_pos (by nlinarith)

/-- **`QPSPACE ⊄ P/poly`** unconditionally. -/
theorem not_QPSPACE_subset_PPolyOn : ¬ QPSPACE encBits ⊆ PPolyOn encBits := fun hsub =>
  qShannonHardLanguage_one_notMem_PPoly
    (mem_PPolyOn_encBits_iff.mp (hsub (qShannonHardLanguage_mem_QPSPACE 1)))

/-- **Fixed-quasipolynomial `QPSPACE` lower bound**: for every `k : ℕ`, some language in
`QPSPACE encBits` escapes `SIZE (c * 2 ^ (d * (Nat.log 2 (n + 2)) ^ k))` for all `c d : ℕ`. -/
theorem forall_exists_mem_QPSPACE_notMem_SIZE_quasipoly (k : ℕ) :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ QPSPACE encBits ∧
      ∀ c d : ℕ, L ∉ SIZE fun n => c * 2 ^ (d * (Nat.log 2 (n + 2)) ^ k) :=
  ⟨qShannonHardLanguage k, qShannonHardLanguage_mem_QPSPACE k,
    qShannonHardLanguage_notMem_SIZE_quasipoly k⟩

/-- **`shannonHardLanguage ∉ QP/poly`**: the explicit `EXPSPACE` Shannon-hard language defeats
every quasipolynomial-size De Morgan circuit family. -/
theorem shannonHardLanguage_notMem_SIZE_quasipoly (c d k : ℕ) :
    shannonHardLanguage ∉ SIZE fun n => c * 2 ^ (d * (Nat.log 2 (n + 2)) ^ k) := by
  intro hSIZE
  have hlog := Nat.eventually_mul_log_add_pow_le_rpow (b := 2) Nat.one_lt_two 2 0 k
    (K := (4 * (d + 1) : ℝ)) (by positivity) one_pos
  have hpoly : PolynomiallyBounded (fun m => 4 * (c + 1) * (2 * m + 2)) := by fun_prop
  have hhalf_tend : Tendsto (fun n : ℕ => n / 2) atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨2 * b, fun n hn => by omega⟩
  have hdom : ∀ᶠ n in atTop,
      c * 2 ^ (d * (Nat.log 2 (n + 2)) ^ k) * (n + 1) < 2 ^ n := by
    filter_upwards [hlog, hhalf_tend.eventually hpoly.eventually_lt_two_pow,
      eventually_ge_atTop 4] with n hln hhalf hn4
    simp only [Nat.cast_zero, add_zero, Real.rpow_one] at hln
    have hln_nat : 4 * (d + 1) * (Nat.log 2 (n + 2)) ^ k ≤ n := by exact_mod_cast hln
    have h4 : 4 * (d * (Nat.log 2 (n + 2)) ^ k) ≤ n := by nlinarith
    have hdk : d * (Nat.log 2 (n + 2)) ^ k ≤ n / 4 := by omega
    have hcn : c * (n + 1) < 2 ^ (n / 2) := by
      have h1 : n + 1 ≤ 2 * (n / 2) + 2 := by omega
      have h2 : c * (n + 1) ≤ 4 * (c + 1) * (2 * (n / 2) + 2) := by nlinarith
      exact lt_of_le_of_lt h2 hhalf
    have hsum : n / 2 + d * (Nat.log 2 (n + 2)) ^ k ≤ n := by omega
    calc c * 2 ^ (d * (Nat.log 2 (n + 2)) ^ k) * (n + 1)
        = (c * (n + 1)) * 2 ^ (d * (Nat.log 2 (n + 2)) ^ k) := by ring
      _ < 2 ^ (n / 2) * 2 ^ (d * (Nat.log 2 (n + 2)) ^ k) :=
          Nat.mul_lt_mul_of_pos_right hcn (Nat.two_pow_pos _)
      _ = 2 ^ (n / 2 + d * (Nat.log 2 (n + 2)) ^ k) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ n := Nat.pow_le_pow_right two_pos hsum
  obtain ⟨n, hhard, hlt⟩ := (eventually_shannon_lt_complexity_slice.and hdom).exists
  have hle : complexity interpretation (single (shannonHardLanguage.slice n)) ≤
      c * 2 ^ (d * (Nat.log 2 (n + 2)) ^ k) := hSIZE n
  have hdiv : c * 2 ^ (d * (Nat.log 2 (n + 2)) ^ k) ≤ 2 ^ n / (n + 1) :=
    (Nat.le_div_iff_mul_le (Nat.succ_pos n)).mpr hlt.le
  exact absurd (hle.trans hdiv) (not_le.mpr hhard)

/-- **`EXPSPACE ⊄ QP/poly`** unconditionally. -/
theorem not_EXPSPACE_subset_QuasiPPolyOn : ¬ EXPSPACE encBits ⊆ QuasiPPolyOn encBits := by
  intro hsub
  obtain ⟨c, k, hSIZE⟩ := mem_QuasiPPolyOn_encBits_iff.mp (hsub shannonHardLanguage_mem_EXPSPACE)
  exact shannonHardLanguage_notMem_SIZE_quasipoly c 1 k
    (by simpa only [one_mul] using hSIZE)

/-! ### Quasipolynomial and exponential padding from `PSPACE ⊆ MAQP` -/

/-- Lifting `ArthurMerlin.padWordWith ν '' A ∈ MAQP encBits` back to `A ∈ MATIME encBits t`, for
any polynomial-time unary exponent `ν` with `ν x = f x.length`. -/
private theorem mem_MATIME_of_padLangWith_mem_MAQP {ν : List Bool → ℕ} {f : ℕ → ℕ}
    {A : Set (List Bool)} (hν : ComputableInPolyTime ν encBits encUnary)
    (hν_eq : ∀ x : List Bool, ν x = f x.length)
    (hMA : ArthurMerlin.padWordWith ν '' A ∈ MAQP encBits) :
    ∃ (C D r c : ℕ), A ∈ MATIME encBits fun n =>
      C * 2 ^ (D * f n) * (n + 1) ^ D + c * 2 ^ (Nat.log 2 (2 * n + 1 + 2 ^ f n + 2)) ^ r +
        2 * n + 2 ^ f n + c + 1 := by
  obtain ⟨r, hMAr⟩ := mem_MAQP_iff.mp hMA
  obtain ⟨W, c, hW, hW_spec⟩ := mem_MATIME_iff.mp hMAr
  have hpadPT : ComputableInPolyTime
      (fun p : List Bool × ℕ => ArthurMerlin.expPadEnc p) ArthurMerlin.expPadEnc encBits :=
    ComputableInPolyTime.id'.of_enc_eq fun _ => rfl
  obtain ⟨C, D, hpadO⟩ := hpadPT.exists_computableInO_pad hν
  have hfst := (ComputableInDegree.fst encBits (encProd encBits encBits)).inO_one
  have hsnd := (ComputableInDegree.snd encBits (encProd encBits encBits)).inO_one
  have hcomp := hW.comp ((hpadO.comp hfst).prod hsnd)
  refine ⟨C, D, r, c, mem_MATIME_of_time_le (c := 1) (K := 16) hcomp ?_ ?_⟩
  · intro x L hL u v huL hvL
    set n := x.length
    have hpad_len : (ArthurMerlin.padWordWith ν x).length = 2 * n + 1 + 2 ^ f n := by
      simpa only [hν_eq x] using ArthurMerlin.length_padWordWith ν x
    have hlen_in : (encProd encBits (encProd encBits encBits) (x, (u, v))).length =
        2 * n + 1 + (2 * L + 1 + L) := by
      simp only [length_encProd, encBits_apply, huL, hvL, n]
    have hlen_pad :
        (encProd encBits (encProd encBits encBits) (ArthurMerlin.padWordWith ν x, (u, v))).length =
          2 * (2 * n + 1 + 2 ^ f n) + 1 + (2 * L + 1 + L) := by
      simp only [length_encProd, encBits_apply, huL, hvL, hpad_len]
    dsimp only [Function.comp_apply]
    change _ ≤ 16 * (encProd encBits (encProd encBits encBits) (x, (u, v))).length + 16
    dsimp only [ArthurMerlin.padWordWith] at hlen_pad
    rw [hlen_in, hlen_pad]
    simp only [encBits_apply, hν_eq x, n] at hL ⊢
    omega
  · intro x L hL
    set n := x.length
    have hpad_len : (ArthurMerlin.padWordWith ν x).length = 2 * n + 1 + 2 ^ f n := by
      simpa only [hν_eq x] using ArthurMerlin.length_padWordWith ν x
    have hmem : x ∈ A ↔ ArthurMerlin.padWordWith ν x ∈ ArthurMerlin.padWordWith ν '' A :=
      ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨x', hx', heq⟩ => by
        have hinj : x' = x := (Prod.ext_iff.mp (ArthurMerlin.expPadEnc.injective heq)).1
        exact hinj ▸ hx'⟩
    have hthresh : c * 2 ^ (Nat.log 2 ((ArthurMerlin.padWordWith ν x).length + 2)) ^ r + c ≤ L := by
      dsimp only [n] at hpad_len
      rw [hpad_len]
      simp only [encBits_apply] at hL
      omega
    have hspec := hW_spec (ArthurMerlin.padWordWith ν x) L hthresh
    exact ⟨fun hx => hspec.1 (hmem.mp hx), fun hx => hspec.2 (mt hmem.mpr hx)⟩

/-- **Exponential padding from `PSPACE ⊆ MAQP` to `EXPSPACE ⊆ MAEXP`**: if `PSPACE` lies in
quasipolynomial Merlin–Arthur time `MAQP`, then `EXPSPACE` lies in `MAEXP`. -/
theorem EXPSPACE_subset_MAEXP_of_PSPACE_subset_MAQP
    (h : PSPACE encBits ⊆ MAQP encBits) :
    EXPSPACE encBits ⊆ MAEXP encBits := by
  intro A hA
  obtain ⟨k, hk⟩ := mem_EXPSPACE_iff.mp hA
  let ν : List Bool → ℕ := fun x => x.length ^ k
  have hν : ComputableInPolyTime ν encBits encUnary :=
    (ComputableInPolyTime.unary_pow k).comp ComputableInPolyTime.length_bits
  have hpadPS : ArthurMerlin.padWordWith ν '' A ∈ PSPACE encBits :=
    padLangWith_mem_PSPACE (f := fun n => n ^ k) hν (fun _ => rfl) hk
  obtain ⟨C, D, r, c, hMA⟩ :=
    mem_MATIME_of_padLangWith_mem_MAQP (f := fun n => n ^ k) hν (fun _ => rfl) (h hpadPS)
  let hExp : ℕ → ℕ := fun n =>
    (C + D + c + 8) * (n + 2) + (D + 2) * n ^ k + (n ^ k + n + 4) ^ r + 4
  have hhPoly : PolynomiallyBounded hExp := by dsimp only [hExp]; fun_prop
  refine MATIME_two_pow_subset_MAEXP hhPoly (MATIME_mono_of_eventually_le ?_ hMA)
  refine Filter.Eventually.of_forall fun n => ?_
  have hsub : hExp n - 3 =
      (C + D + c + 8) * (n + 2) + (D + 2) * n ^ k + (n ^ k + n + 4) ^ r + 1 := by
    dsimp only [hExp]; omega
  have hlog : Nat.log 2 (2 * n + 1 + 2 ^ n ^ k + 2) ≤ n ^ k + n + 4 := by
    have hlt : 2 * n + 1 + 2 ^ n ^ k + 2 < 2 ^ (n ^ k + n + 4) := by
      have hn : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
      have h2n : 2 ^ n ≤ 2 ^ (n ^ k + n) := Nat.pow_le_pow_right two_pos (by omega)
      have h2k : 2 ^ n ^ k ≤ 2 ^ (n ^ k + n) := Nat.pow_le_pow_right two_pos (by omega)
      have hpow : 2 ^ (n ^ k + n + 4) = 16 * 2 ^ (n ^ k + n) := by rw [pow_add]; ring
      have hpos : 1 ≤ 2 ^ (n ^ k + n) := Nat.one_le_two_pow
      omega
    exact ((Nat.log_lt_iff_lt_pow Nat.one_lt_two (by positivity)).2 hlt).le
  have h1 : C * 2 ^ (D * n ^ k) * (n + 1) ^ D ≤ 2 ^ (hExp n - 3) := by
    have hC : C ≤ 2 ^ C := Nat.lt_two_pow_self.le
    have hnp : (n + 1) ^ D ≤ 2 ^ (D * (n + 1)) := by
      calc (n + 1) ^ D ≤ (2 ^ (n + 1)) ^ D := Nat.pow_le_pow_left Nat.lt_two_pow_self.le D
        _ = 2 ^ (D * (n + 1)) := by rw [← pow_mul, Nat.mul_comm]
    have hexp1 : C + D * n ^ k + D * (n + 1) ≤ hExp n - 3 := by
      have ha : C + D * (n + 1) ≤ (C + D + c + 8) * (n + 2) := by nlinarith
      have hb : D * n ^ k ≤ (D + 2) * n ^ k := Nat.mul_le_mul_right _ (by omega)
      rw [hsub]; omega
    calc C * 2 ^ (D * n ^ k) * (n + 1) ^ D
        ≤ 2 ^ C * 2 ^ (D * n ^ k) * 2 ^ (D * (n + 1)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ hC) hnp
      _ = 2 ^ (C + D * n ^ k + D * (n + 1)) := by rw [← pow_add, ← pow_add]
      _ ≤ 2 ^ (hExp n - 3) := Nat.pow_le_pow_right two_pos hexp1
  have h2 : c * 2 ^ (Nat.log 2 (2 * n + 1 + 2 ^ n ^ k + 2)) ^ r ≤ 2 ^ (hExp n - 3) := by
    have hc : c ≤ 2 ^ c := Nat.lt_two_pow_self.le
    have hexp2 : c + (n ^ k + n + 4) ^ r ≤ hExp n - 3 := by
      have ha : c ≤ (C + D + c + 8) * (n + 2) := by nlinarith
      rw [hsub]; omega
    calc c * 2 ^ (Nat.log 2 (2 * n + 1 + 2 ^ n ^ k + 2)) ^ r
        ≤ 2 ^ c * 2 ^ ((n ^ k + n + 4) ^ r) :=
          Nat.mul_le_mul hc (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_left hlog r))
      _ = 2 ^ (c + (n ^ k + n + 4) ^ r) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ (hExp n - 3) := Nat.pow_le_pow_right two_pos hexp2
  have h3 : 2 * n + 2 ^ n ^ k + c + 1 ≤ 2 * 2 ^ (hExp n - 3) := by
    have ha : 2 * n + c + 1 ≤ 2 ^ (hExp n - 3) :=
      Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (by
        have hlin : 2 * n + c + 1 ≤ (C + D + c + 8) * (n + 2) := by nlinarith
        rw [hsub]; omega))
    have hb : 2 ^ n ^ k ≤ 2 ^ (hExp n - 3) :=
      Nat.pow_le_pow_right two_pos (by
        have hnk : n ^ k ≤ (D + 2) * n ^ k := Nat.le_mul_of_pos_left _ (by omega)
        rw [hsub]; omega)
    omega
  have hsum : 4 * 2 ^ (hExp n - 3) ≤ 2 ^ hExp n := by
    have hh3 : 3 ≤ hExp n := by dsimp only [hExp]; omega
    calc 4 * 2 ^ (hExp n - 3) = 2 ^ 2 * 2 ^ (hExp n - 3) := by norm_num
      _ = 2 ^ (2 + (hExp n - 3)) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ hExp n := Nat.pow_le_pow_right two_pos (by omega)
  omega

/-- **Quasipolynomial padding from `PSPACE ⊆ MAQP` to `QPSPACE ⊆ MAQP`**: if `PSPACE` lies in
`MAQP`, then all of `QPSPACE` lies in `MAQP`. -/
theorem QPSPACE_subset_MAQP_of_PSPACE_subset_MAQP
    (h : PSPACE encBits ⊆ MAQP encBits) :
    QPSPACE encBits ⊆ MAQP encBits := by
  intro A hA
  obtain ⟨k, hk⟩ := mem_QPSPACE_iff.mp hA
  let ν : List Bool → ℕ := fun x => (Nat.log 2 (x.length + 2)) ^ k
  have hν : ComputableInPolyTime ν encBits encUnary :=
    (ComputableInPolyTime.unary_pow k).comp
      (ComputableInPolyTime.unary_log_two.comp
        (ComputableInPolyTime.unary_add' ComputableInPolyTime.length_bits
          (ComputableInPolyTime.const 2)))
  have hpadPS : ArthurMerlin.padWordWith ν '' A ∈ PSPACE encBits :=
    padLangWith_mem_PSPACE (f := fun n => (Nat.log 2 (n + 2)) ^ k) hν (fun _ => rfl) hk
  obtain ⟨C, D, r, c, hMA⟩ :=
    mem_MATIME_of_padLangWith_mem_MAQP (f := fun n => (Nat.log 2 (n + 2)) ^ k) hν (fun _ => rfl)
      (h hpadPS)
  set K_exp := max (max k 1 * r) (max k 1)
  set D_tot := D + 2 * D + 6 ^ r + 4
  set C_tot := C + 2 * c + 8
  refine MATIME_quasipoly_subset_MAQP C_tot D_tot K_exp (MATIME_mono_of_eventually_le ?_ hMA)
  refine Filter.Eventually.of_forall fun n => ?_
  set L := Nat.log 2 (n + 2)
  have hL1 : 1 ≤ L := (Nat.le_log_iff_pow_le Nat.one_lt_two (by omega)).2 (by omega)
  have hLk_le : L ^ k ≤ L ^ max k 1 := Nat.pow_le_pow_right hL1 (le_max_left k 1)
  have hL1_le : L ≤ L ^ max k 1 := Nat.le_self_pow (by omega) L
  have hLm_le : L ^ max k 1 ≤ L ^ K_exp := Nat.pow_le_pow_right hL1 (le_max_right _ _)
  have hLK_ge_L : L ≤ L ^ K_exp := hL1_le.trans hLm_le
  have hLmr_le : (L ^ max k 1) ^ r ≤ L ^ K_exp := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right hL1 (le_max_left _ _)
  have hn1 : n + 1 ≤ 2 ^ (2 * L) := by
    have h1 : n + 1 ≤ 2 ^ (L + 1) :=
      (Nat.le_succ _).trans (Nat.lt_pow_succ_log_self Nat.one_lt_two (n + 2)).le
    exact h1.trans (Nat.pow_le_pow_right two_pos (by omega))
  have hlog : Nat.log 2 (2 * n + 1 + 2 ^ L ^ k + 2) ≤ 6 * L ^ max k 1 := by
    have hlt : 2 * n + 1 + 2 ^ L ^ k + 2 < 2 ^ (6 * L ^ max k 1) := by
      have h2n : 2 * n + 3 ≤ 4 * 2 ^ (2 * L) := by omega
      have h2a : 2 ^ (2 * L) ≤ 2 ^ (2 * L ^ max k 1) :=
        Nat.pow_le_pow_right two_pos (by omega)
      have h2b : 2 ^ L ^ k ≤ 2 ^ (2 * L ^ max k 1) :=
        Nat.pow_le_pow_right two_pos (by omega)
      have hpos : 1 ≤ 2 ^ (2 * L ^ max k 1) := Nat.one_le_two_pow
      have h8 : 8 * 2 ^ (2 * L ^ max k 1) = 2 ^ (2 * L ^ max k 1 + 3) := by
        rw [pow_add]; ring
      have hstep : 2 * L ^ max k 1 + 3 ≤ 6 * L ^ max k 1 := by
        have : 1 ≤ L ^ max k 1 := Nat.one_le_pow _ _ hL1
        omega
      calc 2 * n + 1 + 2 ^ L ^ k + 2
          < 8 * 2 ^ (2 * L ^ max k 1) := by omega
        _ = 2 ^ (2 * L ^ max k 1 + 3) := h8
        _ ≤ 2 ^ (6 * L ^ max k 1) := Nat.pow_le_pow_right two_pos hstep
    exact ((Nat.log_lt_iff_lt_pow Nat.one_lt_two (by positivity)).2 hlt).le
  have hlog_r : (Nat.log 2 (2 * n + 1 + 2 ^ L ^ k + 2)) ^ r ≤ 6 ^ r * L ^ K_exp := by
    calc (Nat.log 2 (2 * n + 1 + 2 ^ L ^ k + 2)) ^ r
        ≤ (6 * L ^ max k 1) ^ r := Nat.pow_le_pow_left hlog r
      _ = 6 ^ r * (L ^ max k 1) ^ r := Nat.mul_pow _ _ r
      _ ≤ 6 ^ r * L ^ K_exp := Nat.mul_le_mul_left _ hLmr_le
  have hterm1 : C * 2 ^ (D * L ^ k) * (n + 1) ^ D ≤ C * 2 ^ (D_tot * L ^ K_exp) := by
    have hnp : (n + 1) ^ D ≤ 2 ^ (2 * D * L ^ K_exp) := by
      calc (n + 1) ^ D ≤ (2 ^ (2 * L)) ^ D := Nat.pow_le_pow_left hn1 D
        _ = 2 ^ (2 * D * L) := by rw [← pow_mul]; congr 1; ring
        _ ≤ 2 ^ (2 * D * L ^ K_exp) := Nat.pow_le_pow_right two_pos (by nlinarith)
    calc C * 2 ^ (D * L ^ k) * (n + 1) ^ D
        ≤ C * 2 ^ (D * L ^ K_exp) * 2 ^ (2 * D * L ^ K_exp) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left C
            (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left D (hLk_le.trans hLm_le)))) hnp
      _ = C * 2 ^ ((D + 2 * D) * L ^ K_exp) := by rw [Nat.mul_assoc, ← pow_add]; congr 2; ring
      _ ≤ C * 2 ^ (D_tot * L ^ K_exp) :=
          Nat.mul_le_mul_left C (Nat.pow_le_pow_right two_pos
            (Nat.mul_le_mul_right _ (by
              dsimp only [D_tot]
              exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))))
  have hterm2 : c * 2 ^ (Nat.log 2 (2 * n + 1 + 2 ^ L ^ k + 2)) ^ r ≤
      c * 2 ^ (D_tot * L ^ K_exp) :=
    Nat.mul_le_mul_left c (Nat.pow_le_pow_right two_pos
      (hlog_r.trans (Nat.mul_le_mul_right _ (by
        dsimp only [D_tot]
        exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)))))
  have hterm3 : 2 * n + 2 ^ L ^ k + c + 1 ≤ (c + 8) * 2 ^ (D_tot * L ^ K_exp) := by
    have hD4 : 4 ≤ D_tot := by dsimp only [D_tot]; exact Nat.le_add_left 4 _
    have h2n : n + 1 ≤ 2 ^ (D_tot * L ^ K_exp) :=
      hn1.trans (Nat.pow_le_pow_right two_pos (by nlinarith))
    have h2k : 2 ^ L ^ k ≤ 2 ^ (D_tot * L ^ K_exp) :=
      Nat.pow_le_pow_right two_pos (by
        have h1 : L ^ k ≤ L ^ K_exp := hLk_le.trans hLm_le
        nlinarith)
    have h1 : 1 ≤ 2 ^ (D_tot * L ^ K_exp) := Nat.one_le_two_pow
    nlinarith
  have hsum : C * 2 ^ (D_tot * L ^ K_exp) + c * 2 ^ (D_tot * L ^ K_exp) +
      (c + 8) * 2 ^ (D_tot * L ^ K_exp) = C_tot * 2 ^ (D_tot * L ^ K_exp) := by
    dsimp only [C_tot]; ring
  linarith

end Cslib.Complexity
