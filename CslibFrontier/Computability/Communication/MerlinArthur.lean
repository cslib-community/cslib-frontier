/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.MerlinArthur.AlgebraicProtocol
public import CslibFrontier.Computability.Communication.MerlinArthur.CorruptionBounds
public import CslibFrontier.Computability.Communication.MerlinArthur.Defs
import CslibFrontier.Computability.Communication.Disjointness
import CslibFrontier.Computability.Communication.Nondeterministic.Functions
import CslibFrontier.Computability.Communication.RandomizedEquality
import CslibFrontier.Tactic.NatLog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Merlin–Arthur communication complexity: lower bounds, upper bounds, and separations

This module re-exports the Merlin–Arthur (`MA`) communication complexity model, Klauck's
corruption lower bounds, and Aaronson–Wigderson's algebraic `MA₁` protocols, and derives the
resulting unconditional communication-class separations:

* `CslibFrontier.Computability.Communication.MerlinArthur.Defs`: `MAProtocol`, `commCost`,
  `totalCost`, `acceptProb`, `Solves`, `SolvesOneSided`, `ecomplexity`, `ecomplexityOneSided`,
  `coEcomplexity`, `comap`, `amplify`, and bridges to public-coin and nondeterministic protocols.
* `CslibFrontier.Computability.Communication.MerlinArthur.CorruptionBounds`: Klauck's general
  corruption lower bound (`Corrupted.ma_lower_bound`, `Corrupted.ma_amplified_lower_bound`) and
  `m · c = Ω(n)` / `Ω(√n)` lower bounds for `disjointness` and `dotProduct`.
* `CslibFrontier.Computability.Communication.MerlinArthur.AlgebraicProtocol`: Aaronson–Wigderson
  algebraic `MA₁` protocol over prime fields for predicates of the integer overlap count.

## Main results

* `Cslib.Communication.MAProtocol.disjointness_upper_bound_tradeoff`,
  `.ecomplexityOneSided_disjointness_le`, `.ecomplexity_disjointness_le`: Aaronson–Wigderson
  parametric tradeoff and `O(√n log n)` `MA₁` / `MA` upper bounds for `disjointness`.
* `Cslib.Communication.MAProtocol.dotProduct_upper_bound_tradeoff`,
  `.ecomplexityOneSided_dotProduct_le`, `.ecomplexity_dotProduct_le`: Aaronson–Wigderson
  parametric tradeoff and `O(√n log n)` `MA₁` / `MA` upper bounds for `x ⬝ᵥ y`.
* `Cslib.Communication.Nondeterministic.ecomplexityFun_false_disjointness_le`:
  `N⁰(DISJ_n) ≤ ⌈log₂ n⌉`.
* `Cslib.Communication.MAProtocol.coEcomplexity_disjointness_le`:
  `coMA_ε(DISJ_n) ≤ ⌈log₂ n⌉ + 2`.
* `Cslib.Communication.MAProtocol.ecomplexity_equality_le`: `MA_{1/3}(EQ_n) ≤ 2`.
* `Cslib.Communication.exists_mul_fourWay_disjointness_separation`: four-way strict separation
  `coMA^{cc} ≪ MA^{cc} ≪ R^{pub}` and `MA^{cc} ≪ NP^{cc}` on `disjointness`.
* `Cslib.Communication.exists_mul_ma_lt_nondeterministic_dotProduct`: quadratic separation
  `MA^{cc} ≪ NP^{cc}` and `MA^{cc} ≪ coNP^{cc}` on `dotProduct`.

## References

* [L. Babai, P. Frankl and J. Simon, *Complexity Classes in Communication Complexity Theory*]
  [BabaiFranklSimon1986]
* [H. Klauck, *Rectangle Size Bounds and Threshold Covers in Communication Complexity*][Klauck2003]
* [S. Aaronson and A. Wigderson, *Algebrization: A New Barrier in Complexity Theory*]
  [AaronsonWigderson2009]
* [A. A. Razborov, *On the distributional complexity of disjointness*][Razborov1992]
-/

public section

namespace Cslib.Communication

/-! ### Aaronson–Wigderson `MA₁` / `MA` upper bounds for Disjointness and Inner Product -/

section UpperBounds

/-- **Aaronson–Wigderson parametric `MA₁` tradeoff for Set Disjointness**
[Aaronson and Wigderson][AaronsonWigderson2009]: for any `1 ≤ a` with
`n ≤ a * b`, there is a perfect-completeness `MA` protocol for `disjointness` with soundness error
`≤ 1 / 3`, proof length `≤ 2 * a * (⌈log₂ (max (n + 1) (6 * a))⌉ + 1)`, and communication cost
`≤ b * (⌈log₂ (max (n + 1) (6 * a))⌉ + 1) + 1`. -/
theorem MAProtocol.disjointness_upper_bound_tradeoff {n a b : ℕ} (ha : 1 ≤ a) (hnab : n ≤ a * b) :
    ∃ M : MAProtocol (BitString n) (BitString n),
      M.SolvesOneSided (1 / 3) (disjointness : BitString n → BitString n → Bool) ∧
      M.proofBits ≤ 2 * a * (Nat.clog 2 (max (n + 1) (6 * a)) + 1) ∧
      M.commCost ≤ ((b * (Nat.clog 2 (max (n + 1) (6 * a)) + 1) + 1 : ℕ) : ℕ∞) := by
  let _ := ha
  have hfun : (fun x y : BitString n => decide (innerCount x y = 0)) = disjointness :=
    funext₂ fun x y => (disjointness_eq_decide_innerCount x y).symm
  simpa only [hfun] using exists_awInnerCountMA_tradeoff hnab (fun k => decide (k = 0))

/-- **Aaronson–Wigderson `O(√n log n)` `MA₁` upper bound for Set Disjointness**
[Aaronson and Wigderson][AaronsonWigderson2009]. -/
theorem MAProtocol.ecomplexityOneSided_disjointness_le (n : ℕ) :
    MAProtocol.ecomplexityOneSided (1 / 3) (disjointness : BitString n → BitString n → Bool) ≤
      ((3 * (Nat.sqrt n + 1) * (Nat.clog 2 (n + 1) + 4) + 1 : ℕ) : ℕ∞) := by
  have hfun : (fun x y : BitString n => decide (innerCount x y = 0)) = disjointness :=
    funext₂ fun x y => (disjointness_eq_decide_innerCount x y).symm
  simpa only [hfun] using ecomplexityOneSided_innerCount_le n (fun k => decide (k = 0))

/-- **`MA_{1/3}(DISJ_n) = O(√n log n)` upper bound**. -/
theorem MAProtocol.ecomplexity_disjointness_le (n : ℕ) :
    MAProtocol.ecomplexity (1 / 3) (disjointness : BitString n → BitString n → Bool) ≤
      ((3 * (Nat.sqrt n + 1) * (Nat.clog 2 (n + 1) + 4) + 1 : ℕ) : ℕ∞) :=
  (MAProtocol.ecomplexity_le_ecomplexityOneSided (by linarith) _).trans
    (MAProtocol.ecomplexityOneSided_disjointness_le n)

/-- **Aaronson–Wigderson parametric `MA₁` tradeoff for Inner Product mod 2**
[Aaronson and Wigderson][AaronsonWigderson2009]. -/
theorem MAProtocol.dotProduct_upper_bound_tradeoff {n a b : ℕ} (ha : 1 ≤ a) (hnab : n ≤ a * b) :
    ∃ M : MAProtocol (BitString n) (BitString n),
      M.SolvesOneSided (1 / 3) (fun x y : BitString n => x ⬝ᵥ y) ∧
      M.proofBits ≤ 2 * a * (Nat.clog 2 (max (n + 1) (6 * a)) + 1) ∧
      M.commCost ≤ ((b * (Nat.clog 2 (max (n + 1) (6 * a)) + 1) + 1 : ℕ) : ℕ∞) := by
  let _ := ha
  have hfun : (fun x y : BitString n => decide (innerCount x y % 2 = 1)) =
      (fun x y => x ⬝ᵥ y) :=
    funext₂ fun x y => (dotProduct_eq_decide_innerCount x y).symm
  simpa only [hfun] using exists_awInnerCountMA_tradeoff hnab (fun k => decide (k % 2 = 1))

/-- **Aaronson–Wigderson `O(√n log n)` `MA₁` upper bound for Inner Product mod 2**. -/
theorem MAProtocol.ecomplexityOneSided_dotProduct_le (n : ℕ) :
    MAProtocol.ecomplexityOneSided (1 / 3) (fun x y : BitString n => x ⬝ᵥ y) ≤
      ((3 * (Nat.sqrt n + 1) * (Nat.clog 2 (n + 1) + 4) + 1 : ℕ) : ℕ∞) := by
  have hfun : (fun x y : BitString n => decide (innerCount x y % 2 = 1)) =
      (fun x y => x ⬝ᵥ y) :=
    funext₂ fun x y => (dotProduct_eq_decide_innerCount x y).symm
  simpa only [hfun] using ecomplexityOneSided_innerCount_le n (fun k => decide (k % 2 = 1))

/-- **`MA_{1/3}(IP_n) = O(√n log n)` upper bound**. -/
theorem MAProtocol.ecomplexity_dotProduct_le (n : ℕ) :
    MAProtocol.ecomplexity (1 / 3) (fun x y : BitString n => x ⬝ᵥ y) ≤
      ((3 * (Nat.sqrt n + 1) * (Nat.clog 2 (n + 1) + 4) + 1 : ℕ) : ℕ∞) :=
  (MAProtocol.ecomplexity_le_ecomplexityOneSided (by linarith) _).trans
    (MAProtocol.ecomplexityOneSided_dotProduct_le n)

end UpperBounds

/-! ### Unconditional communication-class separations -/

section Separations

/-- `N⁰(DISJ_n) ≤ ⌈log₂ n⌉`: any intersecting pair `(x, y)` is witnessed by a common coordinate
`i : Fin n` encoded in `Nat.clog 2 n` bits. -/
theorem Nondeterministic.ecomplexityFun_false_disjointness_le (n : ℕ) :
    Nondeterministic.ecomplexityFun false (disjointness : BitString n → BitString n → Bool)
      Set.univ Set.univ ≤ Nat.clog 2 n := by
  refine Nondeterministic.ecomplexityFun_le_iff.mpr ?_
  let C (w : BitString (Nat.clog 2 n)) : Set (BitString n) × Set (BitString n) :=
    let idx := (BitString.equivFin (Nat.clog 2 n) w).val
    if h : idx < n then
      ({x | x ⟨idx, h⟩ = true}, {y | y ⟨idx, h⟩ = true})
    else (∅, ∅)
  refine ⟨C, Nondeterministic.isCover_fun_iff.mpr ⟨?_, ?_⟩⟩
  · intro w x _ hx y _ hy
    dsimp only [C] at hx hy
    split_ifs at hx hy with h
    · simp only [Set.mem_ofPred_eq] at hx hy
      simp only [disjointness, decide_eq_false_iff_not, not_forall]
      exact ⟨⟨(BitString.equivFin (Nat.clog 2 n) w).val, h⟩, by simp [hx, hy]⟩
    · exact False.elim hx
  · intro x _ y _ hxy
    simp only [disjointness, decide_eq_false_iff_not, not_forall] at hxy
    obtain ⟨i, hi⟩ := hxy
    have hxi : x i = true := by cases hx : x i <;> simp_all
    have hyi : y i = true := by cases hy : y i <;> simp_all
    refine ⟨BitString.indexBits i, ?_⟩
    have hval : (BitString.equivFin (Nat.clog 2 n) (BitString.indexBits i)).val = i.val := by
      simp [BitString.indexBits]
    dsimp only [C]
    rw [dite_eq_left (hval.symm ▸ i.isLt)]
    have hfin : (⟨(BitString.equivFin (Nat.clog 2 n) (BitString.indexBits i)).val,
        hval.symm ▸ i.isLt⟩ : Fin n) = i := Fin.ext hval
    simpa [hfin] using And.intro hxi hyi

/-- **`coMA_ε(DISJ_n) ≤ ⌈log₂ n⌉ + 2`** for every `0 ≤ ε`: Set Intersection (`!disjointness`)
has an `O(log n)` zero-error `MA` protocol. -/
theorem MAProtocol.coEcomplexity_disjointness_le {ε : ℝ} (hε : 0 ≤ ε) (n : ℕ) :
    MAProtocol.coEcomplexity ε (disjointness : BitString n → BitString n → Bool) ≤
      ((Nat.clog 2 n + 2 : ℕ) : ℕ∞) := by
  rw [MAProtocol.coEcomplexity]
  refine (MAProtocol.ecomplexity_le_nondeterministic_add_two hε _).trans ?_
  rw [Nondeterministic.ecomplexityFun_not, Bool.not_true]
  exact add_le_add (Nondeterministic.ecomplexityFun_false_disjointness_le n) le_rfl

/-- **`MA_{1/3}(EQ_n) ≤ 2`**: public-coin equality gives a constant-cost `MA` protocol, yielding
an exponential separation against `N¹(EQ_n) = n`. -/
theorem MAProtocol.ecomplexity_equality_le (n : ℕ) :
    MAProtocol.ecomplexity (1 / 3) (equality : BitString n → BitString n → Bool) ≤ 2 :=
  (MAProtocol.ecomplexity_le_publicCoin (1 / 3) _).trans
    (PublicCoin.ecomplexityFun_equality_one_third_le (X := BitString n))

/-- For all `n ≥ 2 ^ 10`, `(Nat.log 2 n) ^ 3 ≤ n`. -/
private theorem log_cube_le_self {n : ℕ} (hn : 2 ^ 10 ≤ n) : (Nat.log 2 n) ^ 3 ≤ n := by
  have hcube : ∀ m, 10 ≤ m → m ^ 3 ≤ 2 ^ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
        rw [pow_succ' 2 k]
        have hk2 : 10 * k ^ 2 ≤ k ^ 3 := by
          calc 10 * k ^ 2 ≤ k * k ^ 2 := Nat.mul_le_mul_right (k ^ 2) hk
            _ = k ^ 3 := by ring
        have hstep : (k + 1) ^ 3 ≤ 2 * k ^ 3 := by nlinarith
        exact hstep.trans (Nat.mul_le_mul_left 2 ih)
  have hlog : 10 ≤ Nat.log 2 n := by nat_log
  exact (hcube (Nat.log 2 n) hlog).trans (Nat.pow_log_le_self 2 (by omega))

/-- Shared asymptotic arithmetic helper: if `n ≥ 2 ^ (4 * D ^ 2 + 100)`, then
`D * (Nat.sqrt n + 1) * (Nat.log 2 n) < n`. -/
private theorem mul_sqrt_log_lt {D n : ℕ} (hn : 2 ^ (4 * D ^ 2 + 100) ≤ n) :
    D * (Nat.sqrt n + 1) * Nat.log 2 n < n := by
  set m := Nat.log 2 n
  have hm_ge : 4 * D ^ 2 + 100 ≤ m := by nat_log
  have hn10 : 2 ^ 10 ≤ n := by nat_log
  have hm_cube : m ^ 3 ≤ n := log_cube_le_self hn10
  have hsqrt_le : (Nat.sqrt n + 1) ^ 2 ≤ 4 * n := by
    have h1 : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
    have h2 : Nat.sqrt n ≤ n := Nat.sqrt_le_self n
    nlinarith
  have hsq_lt : (D * (Nat.sqrt n + 1) * m) ^ 2 < n ^ 2 := by
    calc (D * (Nat.sqrt n + 1) * m) ^ 2
        = D ^ 2 * m ^ 2 * (Nat.sqrt n + 1) ^ 2 := by ring
      _ ≤ D ^ 2 * m ^ 2 * (4 * n) := Nat.mul_le_mul_left _ hsqrt_le
      _ = (4 * D ^ 2 * m ^ 2) * n := by ring
      _ < n * n := by
          have hlt_m : 4 * D ^ 2 < m := by omega
          have hm2_pos : 0 < m ^ 2 := Nat.pow_pos (by omega)
          have hlt_n : 4 * D ^ 2 * m ^ 2 < n :=
            (Nat.mul_lt_mul_of_pos_right hlt_m hm2_pos).trans_le
              ((le_of_eq (by ring : m * m ^ 2 = m ^ 3)).trans hm_cube)
          exact Nat.mul_lt_mul_of_pos_right hlt_n (by omega)
      _ = n ^ 2 := by ring
  by_contra hge
  have hle : n ≤ D * (Nat.sqrt n + 1) * m := Nat.not_lt.mp hge
  have hsq_ge : n ^ 2 ≤ (D * (Nat.sqrt n + 1) * m) ^ 2 := Nat.pow_le_pow_left hle 2
  omega

/-- Shared asymptotic domination of the Aaronson–Wigderson `O(√n log n)` upper bound: for any
linear constants `A, B, C : ℕ` and `n ≥ 2 ^ (4 * ((8 * A + B + 1) * (C + 1)) ^ 2 + 100)`,
`A * (C * (3 * (Nat.sqrt n + 1) * (Nat.clog 2 (n + 1) + 4) + 1)) + B < n`. -/
private theorem linear_mul_aw_bound_lt {A B C n : ℕ}
    (hn : 2 ^ (4 * ((8 * A + B + 1) * (C + 1)) ^ 2 + 100) ≤ n) :
    A * (C * (3 * (Nat.sqrt n + 1) * (Nat.clog 2 (n + 1) + 4) + 1)) + B < n := by
  set K := C + 1
  set D := (8 * A + B + 1) * K
  set m := Nat.log 2 n
  have hm_ge : 4 * D ^ 2 + 100 ≤ m := by nat_log
  have hclog_le : Nat.clog 2 (n + 1) ≤ m + 2 := by nat_log
  set U := 3 * (Nat.sqrt n + 1) * (Nat.clog 2 (n + 1) + 4) + 1
  have hD_lt : D * (Nat.sqrt n + 1) * m < n := mul_sqrt_log_lt hn
  have hU_le : U ≤ 8 * (Nat.sqrt n + 1) * m := by
    have hcl2 : Nat.clog 2 (n + 1) + 4 ≤ 2 * m := by omega
    have h1 : 3 * (Nat.sqrt n + 1) * (Nat.clog 2 (n + 1) + 4) ≤ 6 * (Nat.sqrt n + 1) * m := by
      calc 3 * (Nat.sqrt n + 1) * (Nat.clog 2 (n + 1) + 4)
          ≤ 3 * (Nat.sqrt n + 1) * (2 * m) := Nat.mul_le_mul_left _ hcl2
        _ = 6 * (Nat.sqrt n + 1) * m := by ring
    have h2 : 1 ≤ (Nat.sqrt n + 1) * m := Nat.mul_pos (Nat.succ_pos _) (by omega)
    dsimp only [U]
    linarith
  have hprod_pos : 1 ≤ K * (Nat.sqrt n + 1) * m :=
    Nat.mul_pos (Nat.mul_pos (by omega) (Nat.succ_pos _)) (by omega)
  have hC_le : C ≤ K := by omega
  have hCU_le : C * U ≤ 8 * (K * (Nat.sqrt n + 1) * m) :=
    (Nat.mul_le_mul hC_le hU_le).trans_eq (by ring)
  have hACU_le : A * (C * U) ≤ (8 * A) * (K * (Nat.sqrt n + 1) * m) :=
    (Nat.mul_le_mul_left A hCU_le).trans_eq (by ring)
  have hB_le : B ≤ B * (K * (Nat.sqrt n + 1) * m) := Nat.le_mul_of_pos_right B hprod_pos
  have hD_eq : D * (Nat.sqrt n + 1) * m = (8 * A + B + 1) * (K * (Nat.sqrt n + 1) * m) := by
    dsimp only [D]
    ring
  have htot : A * (C * U) + B ≤ D * (Nat.sqrt n + 1) * m := by
    rw [hD_eq]
    have hsum : (8 * A) * (K * (Nat.sqrt n + 1) * m) + B * (K * (Nat.sqrt n + 1) * m) ≤
        (8 * A + B + 1) * (K * (Nat.sqrt n + 1) * m) := by nlinarith
    omega
  exact lt_of_le_of_lt htot hD_lt

/-- For sufficiently large `n` (`log₂ n > 161280 * (C + 1)^2 + 2400`), `C * coMA_{1/3}(DISJ_n) <
MA_{1/3}(DISJ_n)`. -/
private theorem mul_coEcomplexity_lt_ecomplexity_disjointness {C n : ℕ}
    (hn10 : 2 ^ 10 ≤ n) (hlog : 161280 * (C + 1) ^ 2 + 2400 < Nat.log 2 n) :
    (C : ℕ∞) * MAProtocol.coEcomplexity (1 / 3)
      (disjointness : BitString n → BitString n → Bool) <
      MAProtocol.ecomplexity (1 / 3) (disjointness : BitString n → BitString n → Bool) := by
  set m := Nat.log 2 n
  set K := C + 1
  have hm_cube : m ^ 3 ≤ n := log_cube_le_self hn10
  have hclog_n_le : Nat.clog 2 n ≤ m + 2 := by nat_log
  have hco : MAProtocol.coEcomplexity (1 / 3) (disjointness : BitString n → BitString n → Bool) ≤
      ((m + 4 : ℕ) : ℕ∞) :=
    (MAProtocol.coEcomplexity_disjointness_le (by norm_num) n).trans (Nat.cast_le.mpr (by omega))
  have hmul_co : (C : ℕ∞) * MAProtocol.coEcomplexity (1 / 3)
      (disjointness : BitString n → BitString n → Bool) ≤ ((C * (m + 4) : ℕ) : ℕ∞) := by
    calc (C : ℕ∞) * _ ≤ (C : ℕ∞) * ((m + 4 : ℕ) : ℕ∞) := mul_le_mul_right hco _
      _ = ((C * (m + 4) : ℕ) : ℕ∞) := by norm_cast
  refine lt_of_le_of_lt hmul_co ?_
  by_contra hnot
  push Not at hnot
  have hlb := MAProtocol.le_mul_sq_ecomplexity_disjointness_add n
  have hle_n : (n : ℕ∞) ≤ ((40320 * (C * (m + 4) + 1) ^ 2 + 2400 : ℕ) : ℕ∞) := by
    refine hlb.trans ?_
    have hadd1 : MAProtocol.ecomplexity (1 / 3)
        (disjointness : BitString n → BitString n → Bool) + 1 ≤
        ((C * (m + 4) + 1 : ℕ) : ℕ∞) := by
      simpa only [Nat.cast_add, Nat.cast_one] using add_le_add_left hnot (1 : ℕ∞)
    have hstep : (MAProtocol.ecomplexity (1 / 3)
        (disjointness : BitString n → BitString n → Bool) + 1) ^ 2 ≤
        ((C * (m + 4) + 1 : ℕ) : ℕ∞) ^ 2 := by
      rw [sq, sq]
      exact mul_le_mul' hadd1 hadd1
    exact_mod_cast add_le_add_left (mul_le_mul_right hstep (40320 : ℕ∞)) (2400 : ℕ∞)
  have hnat : n ≤ 40320 * (C * (m + 4) + 1) ^ 2 + 2400 := Nat.cast_le.mp hle_n
  have hcm : C * (m + 4) + 1 ≤ 2 * K * m := by
    have h1 : C * (m + 4) ≤ K * (m + 4) := Nat.mul_le_mul_right _ (by omega)
    have h2 : 5 * K ≤ K * m := (mul_comm 5 K).trans_le (Nat.mul_le_mul_left K (by omega))
    have hK1 : 1 ≤ K := by omega
    linarith
  have hsq : (C * (m + 4) + 1) ^ 2 ≤ 4 * K ^ 2 * m ^ 2 :=
    (Nat.pow_le_pow_left hcm 2).trans_eq (by ring)
  have hm2_pos : 0 < m ^ 2 := Nat.pow_pos (by omega)
  have h2 : (161280 * K ^ 2 + 2400) * m ^ 2 < m * m ^ 2 :=
    Nat.mul_lt_mul_of_pos_right hlog hm2_pos
  have h3 : m * m ^ 2 = m ^ 3 := by ring
  nlinarith

/-- **Four-way strict separation on Set Disjointness** (`coMA^{cc} ≪ MA^{cc} ≪ R^{pub}` and
`MA^{cc} ≪ NP^{cc}`): for every multiplicative gap `C : ℕ`, there exists `N : ℕ` such that for all
`n ≥ N`, on `disjointness : BitString n → BitString n → Bool`:
1. `C * coMA_{1/3}(DISJ_n) < MA_{1/3}(DISJ_n)` (`O(log n)` vs. `Ω(√n)`),
2. `C * MA_{1/3}(DISJ_n) < R^{pub}_{1/3}(DISJ_n)` (`O(√n log n)` vs. `Ω(n)`),
3. `C * MA_{1/3}(DISJ_n) < N¹(DISJ_n)` (`O(√n log n)` vs. `n`). -/
theorem exists_mul_fourWay_disjointness_separation (C : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N,
      (C : ℕ∞) * MAProtocol.coEcomplexity (1 / 3)
        (disjointness : BitString n → BitString n → Bool) <
        MAProtocol.ecomplexity (1 / 3) (disjointness : BitString n → BitString n → Bool) ∧
      (C : ℕ∞) * MAProtocol.ecomplexity (1 / 3)
        (disjointness : BitString n → BitString n → Bool) <
        PublicCoin.ecomplexityFun (1 / 3) (disjointness : BitString n → BitString n → Bool) ∧
      (C : ℕ∞) * MAProtocol.ecomplexity (1 / 3)
        (disjointness : BitString n → BitString n → Bool) <
        Nondeterministic.ecomplexityFun true (disjointness : BitString n → BitString n → Bool)
          Set.univ Set.univ := by
  let K : ℕ := C + 1
  let D : ℕ := (8 * 2 ^ 16 + 2 ^ 12 + 1) * K
  let M : ℕ := 4 * D ^ 2 + 100
  refine ⟨2 ^ M, fun n hn => ?_⟩
  have hm_ge : M ≤ Nat.log 2 n := by nat_log
  have hn10 : 2 ^ 10 ≤ n := by nat_log
  have hlog_big : 161280 * K ^ 2 + 2400 < Nat.log 2 n := by
    have hD : 4 * D ^ 2 = 4 * (8 * 2 ^ 16 + 2 ^ 12 + 1) ^ 2 * K ^ 2 := by
      dsimp only [D]
      ring
    have hM : M = 4 * (8 * 2 ^ 16 + 2 ^ 12 + 1) ^ 2 * K ^ 2 + 100 := by
      dsimp only [M]
      rw [hD]
    have hK1 : 1 ≤ K ^ 2 := Nat.pow_pos (by omega)
    omega
  have h1 := mul_coEcomplexity_lt_ecomplexity_disjointness hn10 hlog_big
  set U := 3 * (Nat.sqrt n + 1) * (Nat.clog 2 (n + 1) + 4) + 1
  have hma_le : MAProtocol.ecomplexity (1 / 3) (disjointness : BitString n → BitString n → Bool) ≤
      (U : ℕ∞) := MAProtocol.ecomplexity_disjointness_le n
  have hCU_small : 2 ^ 16 * (C * U) + 2 ^ 12 < n :=
    linear_mul_aw_bound_lt (A := 2 ^ 16) (B := 2 ^ 12) (C := C) hn
  have h2 : (C : ℕ∞) * MAProtocol.ecomplexity (1 / 3)
        (disjointness : BitString n → BitString n → Bool) <
      PublicCoin.ecomplexityFun (1 / 3) (disjointness : BitString n → BitString n → Bool) := by
    have hmul_ma : (C : ℕ∞) * MAProtocol.ecomplexity (1 / 3)
        (disjointness : BitString n → BitString n → Bool) ≤ ((C * U : ℕ) : ℕ∞) := by
      calc (C : ℕ∞) * _ ≤ (C : ℕ∞) * (U : ℕ∞) := mul_le_mul_right hma_le _
        _ = ((C * U : ℕ) : ℕ∞) := by norm_cast
    refine lt_of_le_of_lt hmul_ma ?_
    by_contra hnot
    push Not at hnot
    have hpub := PublicCoin.le_mul_ecomplexityFun_disjointness_add n
    have hle : (n : ℕ∞) ≤ ((2 ^ 16 * (C * U) + 2 ^ 12 : ℕ) : ℕ∞) := by
      refine hpub.trans ?_
      exact_mod_cast add_le_add_left (mul_le_mul_right hnot (2 ^ 16 : ℕ∞)) (2 ^ 12 : ℕ∞)
    have : n ≤ 2 ^ 16 * (C * U) + 2 ^ 12 := Nat.cast_le.mp hle
    omega
  have h3 : (C : ℕ∞) * MAProtocol.ecomplexity (1 / 3)
        (disjointness : BitString n → BitString n → Bool) <
      Nondeterministic.ecomplexityFun true (disjointness : BitString n → BitString n → Bool)
        Set.univ Set.univ := by
    rw [Nondeterministic.ecomplexityFun_disjointness]
    calc (C : ℕ∞) * MAProtocol.ecomplexity (1 / 3) (disjointness : BitString n → BitString n → Bool)
        ≤ (C : ℕ∞) * (U : ℕ∞) := mul_le_mul_right hma_le _
      _ = ((C * U : ℕ) : ℕ∞) := by norm_cast
      _ < (n : ℕ∞) := Nat.cast_lt.mpr (by omega)
  exact ⟨h1, h2, h3⟩

/-- **Quadratic separation `MA^{cc} ≪ NP^{cc}` and `MA^{cc} ≪ coNP^{cc}` on Inner Product mod 2**:
for every `C : ℕ`, there exists `N : ℕ` such that for all `n ≥ N`,
`C * MA_{1/3}(IP_n) < N¹(IP_n)` and `C * MA_{1/3}(IP_n) < N⁰(IP_n)`. -/
theorem exists_mul_ma_lt_nondeterministic_dotProduct (C : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N,
      (C : ℕ∞) * MAProtocol.ecomplexity (1 / 3) (fun x y : BitString n => x ⬝ᵥ y) <
        Nondeterministic.ecomplexityFun true (fun x y : BitString n => x ⬝ᵥ y)
          Set.univ Set.univ ∧
      (C : ℕ∞) * MAProtocol.ecomplexity (1 / 3) (fun x y : BitString n => x ⬝ᵥ y) <
        Nondeterministic.ecomplexityFun false (fun x y : BitString n => x ⬝ᵥ y)
          Set.univ Set.univ := by
  refine ⟨2 ^ (4 * ((8 * 1 + 1 + 1) * (C + 1)) ^ 2 + 100), fun n hn => ?_⟩
  set U := 3 * (Nat.sqrt n + 1) * (Nat.clog 2 (n + 1) + 4) + 1
  have hma_le : MAProtocol.ecomplexity (1 / 3) (fun x y : BitString n => x ⬝ᵥ y) ≤ (U : ℕ∞) :=
    MAProtocol.ecomplexity_dotProduct_le n
  have hCU_lt : C * U < n - 1 := by
    have h : 1 * (C * U) + 1 < n := linear_mul_aw_bound_lt (A := 1) (B := 1) (C := C) hn
    omega
  constructor
  · calc (C : ℕ∞) * MAProtocol.ecomplexity (1 / 3) (fun x y : BitString n => x ⬝ᵥ y)
        ≤ (C : ℕ∞) * (U : ℕ∞) := mul_le_mul_right hma_le _
      _ = ((C * U : ℕ) : ℕ∞) := by norm_cast
      _ < ((n - 1 : ℕ) : ℕ∞) := Nat.cast_lt.mpr hCU_lt
      _ ≤ Nondeterministic.ecomplexityFun true (fun x y : BitString n => x ⬝ᵥ y)
            Set.univ Set.univ := Nondeterministic.le_ecomplexityFun_true_dotProduct n
  · calc (C : ℕ∞) * MAProtocol.ecomplexity (1 / 3) (fun x y : BitString n => x ⬝ᵥ y)
        ≤ (C : ℕ∞) * (U : ℕ∞) := mul_le_mul_right hma_le _
      _ = ((C * U : ℕ) : ℕ∞) := by norm_cast
      _ < (n : ℕ∞) := Nat.cast_lt.mpr (by omega)
      _ ≤ Nondeterministic.ecomplexityFun false (fun x y : BitString n => x ⬝ᵥ y)
            Set.univ Set.univ := Nondeterministic.le_ecomplexityFun_false_dotProduct n

end Separations

end Cslib.Communication
