/-
Copyright (c) 2026 Sam Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Functions
public import CslibFrontier.Computability.Communication.UnboundedError
import CslibFrontier.Computability.Communication.Newman
import CslibFrontier.Computability.Communication.RandomizedEquality
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Weakly-unbounded-error communication complexity (`PP^{cc}`)

This module defines weakly-unbounded-error (`PP`) two-party communication complexity
`Cslib.Communication.PublicCoin.ppComplexityFun` [BabaiFranklSimon1986],
[BuhrmanVereshchaginDeWolf2007]: the minimum of `c + t` over all `c, t : ℕ` for which a
public-coin randomized protocol of depth at most `c` computes `f` with worst-case error at most
`1 / 2 - 2 ^ (-t)`. The corresponding polylogarithmic communication complexity class is
`Cslib.Communication.PPCC`.

By Newman's theorem (`PrivateCoin.ecomplexity_le_add_clog`, [Newman1991]), every `PP^{cc}` family
also lies in `UPP^{cc}` (`Cslib.Communication.PPCC_subset_UPPCC`). Two-party `equality` has
`PublicCoin.ppComplexityFun equality ≤ 5` (`PublicCoin.ppComplexityFun_equality_le_five`),
providing a checked input-reading non-vacuity witness `equality_mem_PPCC`.

## Main definitions

* `Cslib.Communication.PublicCoin.ppComplexityFun`: weakly-unbounded-error (`PP`) public-coin
  communication complexity.
* `Cslib.Communication.PPCC`: the polylogarithmic `PP^{cc}` communication complexity class.

## Main results

* `Cslib.Communication.PublicCoin.le_ppComplexityFun_iff`,
  `Cslib.Communication.PublicCoin.ppComplexityFun_le_iff`,
  `Cslib.Communication.PublicCoin.ppComplexityFun_comap_le`: interface characterizations and
  comap monotonicity for `PublicCoin.ppComplexityFun`.
* `Cslib.Communication.PublicCoin.ppComplexityFun_equality_le_five`,
  `Cslib.Communication.equality_mem_PPCC`: constant upper bound for `equality` and checked
  non-vacuity witness for `PPCC`.
* `Cslib.Communication.PPCC_subset_UPPCC`: `PP^{cc} ⊆ UPP^{cc}` via Newman's theorem.

## References

* [L. Babai, P. Frankl, J. Simon, *Complexity classes in communication complexity
  theory*][BabaiFranklSimon1986]
* [H. Buhrman, N. Vereshchagin, R. de Wolf, *On computation and communication with small
  bias*][BuhrmanVereshchaginDeWolf2007]
* [I. Newman, *Private vs. common random bits in communication complexity*][Newman1991]
-/

public section

namespace Cslib.Communication

open BitString

/-- **Weakly-unbounded-error (`PP`) communication complexity** [BabaiFranklSimon1986],
[BuhrmanVereshchaginDeWolf2007]: the minimum of `c + t` over all `c, t : ℕ` for which a
public-coin randomized protocol of depth at most `c` computes `f` with worst-case error at most
`1 / 2 - 2 ^ (-t)`. -/
@[expose] noncomputable def PublicCoin.ppComplexityFun {X Y : Type*} (f : X → Y → Bool) : ℕ∞ :=
  ⨅ (c : ℕ) (t : ℕ) (_ : PublicCoin.ecomplexityFun (1 / 2 - 1 / (2 : ℝ) ^ t) f ≤ c),
    ((c + t : ℕ) : ℕ∞)

theorem PublicCoin.le_ppComplexityFun_iff {X Y : Type*} {f : X → Y → Bool} {k : ℕ∞} :
    k ≤ PublicCoin.ppComplexityFun f ↔
      ∀ c t : ℕ, PublicCoin.ecomplexityFun (1 / 2 - 1 / (2 : ℝ) ^ t) f ≤ c → k ≤ c + t := by
  simp only [PublicCoin.ppComplexityFun, le_iInf_iff, Nat.cast_add]

theorem PublicCoin.ppComplexityFun_le_iff {X Y : Type*} {f : X → Y → Bool} {k : ℕ} :
    PublicCoin.ppComplexityFun f ≤ k ↔
      ∃ c t : ℕ, PublicCoin.ecomplexityFun (1 / 2 - 1 / (2 : ℝ) ^ t) f ≤ c ∧ c + t ≤ k := by
  classical
  constructor
  · intro h
    by_contra hnot
    push Not at hnot
    have hge : ((k + 1 : ℕ) : ℕ∞) ≤ PublicCoin.ppComplexityFun f := by
      rw [PublicCoin.le_ppComplexityFun_iff]
      intro c t hct
      exact_mod_cast hnot c t hct
    have hlt : k + 1 ≤ k := by exact_mod_cast hge.trans h
    omega
  · rintro ⟨c, t, hct, hle⟩
    exact (iInf_le_of_le c (iInf_le_of_le t (iInf_le _ hct))).trans (Nat.cast_le.mpr hle)

theorem PublicCoin.ppComplexityFun_comap_le {X Y X' Y' : Type*} (f : X → Y → Bool)
    (a : X' → X) (b : Y' → Y) :
    PublicCoin.ppComplexityFun (fun x y => f (a x) (b y)) ≤ PublicCoin.ppComplexityFun f := by
  rw [PublicCoin.le_ppComplexityFun_iff]
  intro c t hct
  have hle := (PublicCoin.ecomplexityFun_comap_le (ε := 1 / 2 - 1 / (2 : ℝ) ^ t) f a b).trans hct
  exact iInf_le_of_le c (iInf_le_of_le t (iInf_le _ hle))

/-- Upper bound `PublicCoin.ppComplexityFun equality ≤ 5`: the 2-hash public-coin equality
protocol has depth at most `3` and error at most `1 / 4 = 1 / 2 - 2 ^ (-2)`. -/
theorem PublicCoin.ppComplexityFun_equality_le_five {X : Type*} [Finite X] [DecidableEq X] :
    PublicCoin.ppComplexityFun (equality : X → X → Bool) ≤ 5 := by
  refine PublicCoin.ppComplexityFun_le_iff.mpr ⟨3, 2, ?_, le_rfl⟩
  simpa only [show (1 / 2 - 1 / (2 : ℝ) ^ 2 : ℝ) = 1 / (2 : ℝ) ^ 2 by norm_num,
    show ((3 : ℕ) : ℕ∞) = (2 : ℕ) + 1 by rfl] using
    PublicCoin.ecomplexityFun_equality_two_pow_le (X := X) 2

/-- The communication complexity class `PP^{cc}` of families of two-party Boolean functions with
polylogarithmic weakly-unbounded-error communication complexity [BabaiFranklSimon1986]. -/
@[expose] def PPCC : Set (∀ n, BitString n → BitString n → Bool) :=
  {F | ∃ p : ℕ → ℕ, PolynomiallyBounded p ∧
    ∀ n, PublicCoin.ppComplexityFun (F n) ≤ (p (Nat.clog 2 n + 1) : ℕ∞)}

/-- Checked non-vacuity witness for `PPCC`: two-party equality on `n`-bit strings has
weakly-unbounded-error communication complexity at most `5` for every `n`. -/
theorem equality_mem_PPCC : (fun n (x y : BitString n) => equality x y) ∈ PPCC :=
  ⟨fun _ => 5, by fun_prop, fun _ => PublicCoin.ppComplexityFun_equality_le_five⟩

/-- **`PP^{cc} ⊆ UPP^{cc}`**: by Newman's theorem (`PrivateCoin.ecomplexity_le_add_clog`), any
public-coin protocol of depth `c` with error `1 / 2 - 2 ^ (-t)` on `n`-bit inputs converts to a
private-coin protocol of depth `c + O(log n + t)` with error `1 / 2 - 2 ^ (-(t + 1)) < 1 / 2`. -/
theorem PPCC_subset_UPPCC : PPCC ⊆ UPPCC := by
  rintro F ⟨p, hp, hF⟩
  refine ⟨fun l => 3 * p l + l + 4, by fun_prop, fun n => ?_⟩
  obtain ⟨c, t, hct, hle⟩ := PublicCoin.ppComplexityFun_le_iff.mp (hF n)
  have hcard : Nat.card (BitString n) ≤ 2 ^ n := by
    rw [Nat.card_eq_fintype_card, BitString.card]
  have hnewman := PrivateCoin.ecomplexity_le_add_clog
    (R := fun x y z => F n x y = z) (A := Set.univ) (B := Set.univ)
    (n := n) hcard hcard (ε := 1 / 2 - 1 / (2 : ℝ) ^ t)
    (δ := 1 / (2 : ℝ) ^ (t + 1)) (by positivity)
  have hsum_err : 1 / 2 - 1 / (2 : ℝ) ^ t + 1 / (2 : ℝ) ^ (t + 1) < 1 / 2 := by
    rw [pow_succ']
    have hpos : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
    have h1 : 1 / (2 * (2 : ℝ) ^ t) < 1 / (2 : ℝ) ^ t := by
      rw [div_lt_div_iff₀ (by positivity) hpos]
      linarith
    linarith
  have hupp := PrivateCoin.uppComplexity_le_ecomplexity
    (R := fun x y z => F n x y = z) (A := Set.univ) (B := Set.univ) hsum_err
  have hceil_le : ⌈(n : ℝ) / (1 / (2 : ℝ) ^ (t + 1)) ^ 2⌉₊ ≤ n * 4 ^ (t + 1) := by
    refine Nat.ceil_le.mpr ?_
    have h4 : ((2 : ℝ) ^ (t + 1)) ^ 2 = (4 : ℝ) ^ (t + 1) := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [one_div, inv_pow, div_inv_eq_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, h4]
  have hclog_le : Nat.clog 2 ⌈(n : ℝ) / (1 / (2 : ℝ) ^ (t + 1)) ^ 2⌉₊ ≤
      Nat.clog 2 n + 2 * t + 2 := by
    refine (Nat.clog_mono_right 2 hceil_le).trans (Nat.clog_le_of_le_pow ?_)
    have hn : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog one_lt_two n
    calc n * 4 ^ (t + 1) ≤ 2 ^ Nat.clog 2 n * (2 ^ 2) ^ (t + 1) :=
          Nat.mul_le_mul_right _ hn
      _ = 2 ^ (Nat.clog 2 n + 2 * t + 2) := by
          rw [← pow_mul, ← pow_add]
          exact congrArg (2 ^ ·) (by omega)
  have hstep1 : PrivateCoin.uppComplexityFun (F n) ≤
      (c : ℕ∞) + (Nat.clog 2 ⌈(n : ℝ) / (1 / (2 : ℝ) ^ (t + 1)) ^ 2⌉₊ : ℕ∞) :=
    hupp.trans (hnewman.trans (add_le_add_left hct _))
  refine hstep1.trans ?_
  exact_mod_cast (by omega : c + Nat.clog 2 ⌈(n : ℝ) / (1 / (2 : ℝ) ^ (t + 1)) ^ 2⌉₊ ≤
    3 * p (Nat.clog 2 n + 1) + (Nat.clog 2 n + 1) + 4)

end Cslib.Communication
