/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.MillerRabin
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Foundations.NumberTheory.Primality.RabinMonier
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Tactic.NormNum

/-!
# Concrete soundness, completeness, and liar tightness for Miller–Rabin

Concrete `Game.SuccWithin` soundness bounds, prime completeness, and strong-liar tightness
lower bounds for `millerRabinTest` (`CslibFrontier/Crypto/Computational/MillerRabin.lean`):

* **Tight per-round and `t`-round error `(4 ^ t)⁻¹`
  (`eval_millerRabinTest_le_quarter_pow_of_not_prime`):**
  Combines `ZMod.four_mul_card_isStrongLiar_le`
  (`CslibFrontier/Foundations/NumberTheory/Primality/RabinMonier.lean`, odd composites `n ≠ 9`)
  with the exact count at the exception `n = 9` (`2 / 8 = 1 / 4` strong liars) and `0` acceptance
  on `0, 1` and even composites to sharpen the `2⁻ᵗ` bound of
  `eval_millerRabinTest_le_of_not_prime` to `(4 ^ t)⁻¹` for every `¬ n.Prime`.
* **Concrete `Game.SuccWithin` soundness (`millerRabinFoolGame`):** When an adversary `A` picks a
  candidate `x ← A n` and wins iff `!x.Prime` yet `millerRabinTest x (rounds n) = true`, every
  adversary class `Within` (including `WithinTime` and `IsPPTOn`) achieves `Game.SuccWithin` error
  `(4 ^ rounds n)⁻¹` (`millerRabinFool_succWithin_quarter_pow`). Primes always pass with
  `0` false-negative error (`millerRabin_falseNegative_eq_zero`), and the verifier itself is
  strict PPT (`isPPTOn_millerRabinTest`).
* **Strong-liar tightness (`eval_millerRabinTest_ge_two_div_pow`, `eval_millerRabinTest_nine`):**
  Modulo every odd `n ≥ 3`, the bases `1` and `n - 1` are always strong liars, yielding
  `(2 / (n : ℝ≥0)) ^ t ≤ (ProbComp.eval (millerRabinTest n t) true).toNNReal` and exact equality
  `(4 ^ t)⁻¹` at `n = 9`. Thus any strict-PPT candidate selector `constCandidate 9` refutes
  `Game.SuccWithin` strictly below `(4 ^ rounds n)⁻¹` over arbitrary `{Within}`
  (`not_millerRabinFool_succWithin_lt_quarter_pow`).
-/

@[expose] public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Strong-liar witnesses (`1` and `n - 1`) and exact `4⁻ᵗ` soundness -/

/-- For every odd `n ≥ 3`, `(1 : ZMod n)` is a strong liar. -/
theorem one_isStrongLiar {n : ℕ} : ZMod.IsStrongLiar n (1 : ZMod n) := by
  rw [ZMod.isStrongLiar_iff]
  exact Or.inl (one_pow _)

/-- For every odd `n ≥ 3`, `(-1 : ZMod n)` is a strong liar. -/
theorem neg_one_isStrongLiar {n : ℕ} (hodd : Odd n) (h3 : 3 ≤ n) :
    ZMod.IsStrongLiar n (-1 : ZMod n) := by
  have hs0 : 0 < (n - 1).factorization 2 :=
    Nat.prime_two.factorization_pos_of_dvd (by omega) (Nat.Odd.sub_odd hodd odd_one).two_dvd
  rw [ZMod.isStrongLiar_iff]
  refine Or.inr ⟨0, hs0, ?_⟩
  rw [pow_zero, one_mul]
  exact Odd.neg_one_pow
    (Nat.odd_iff.2 (Nat.two_dvd_ne_zero.1 (Nat.not_dvd_ordCompl Nat.prime_two (by omega))))

private theorem round_apply_eq_reject_div {n : ℕ} :
    ProbComp.eval (millerRabinRound n) true =
      ((Finset.univ.filter fun r : Fin (2 * n.size) → Bool =>
          Cslib.Complexity.MillerRabin.verifier (n, List.ofFn r) = false).card : ℝ≥0∞) /
        2 ^ (2 * n.size) := by
  rw [eval_millerRabinRound, BitString.uniformList_map_apply]
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true]

private theorem card_filter_ofBits_mod_mem_le' {k N : ℕ} (hN : 0 < N) (S : Finset ℕ) :
    (Finset.univ.filter fun r : Fin k → Bool =>
        ofBits (List.ofFn r) % N ∈ S).card ≤ (2 ^ k / N + 1) * S.card := by
  classical
  refine Finset.card_le_mul_card_image_of_maps_to
    (f := fun r => ofBits (List.ofFn r) % N)
    (fun r hr => (Finset.mem_filter.1 hr).2) _ fun v _ => ?_
  calc _ ≤ ((Finset.range (2 ^ k)).filter fun x => x ≡ v [MOD N]).card := by
        refine Finset.card_le_card_of_injOn (fun r => ofBits (List.ofFn r)) ?_ ?_
        · intro r hr
          simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
            Set.mem_ofPred_eq] at hr
          simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq, ofBits_ofFn]
          refine ⟨(BitString.equivFin k r).isLt, ?_⟩
          rw [← ofBits_ofFn r, Nat.ModEq, ← hr.2, Nat.mod_mod]
        · exact fun r _ r' _ h => (BitString.equivFin k).injective
            (Fin.ext (by simpa only [ofBits_ofFn] using h))
    _ = (2 ^ k).count (· ≡ v [MOD N]) := (Nat.count_eq_card_filter_range _ _).symm
    _ ≤ 2 ^ k / N + 1 := by
        rw [Nat.count_modEq_card (2 ^ k) hN v]
        split_ifs <;> omega

private theorem strongLiar_card_lt_or_eq_nine {n : ℕ} (hodd : Odd n) (h1 : 1 < n) (hn : ¬ n.Prime) :
    (Finset.univ.filter fun r : Fin (2 * n.size) → Bool =>
        Cslib.Complexity.MillerRabin.passes (n - 1)
          (1 + ofBits (List.ofFn r) % (n - 1)) = true).card * 4 ≤ 2 ^ (2 * n.size) := by
  classical
  by_cases h9 : n = 9
  · subst h9
    decide
  · have : NeZero n := ⟨by omega⟩
    set N := n - 1
    have hN : 0 < N := by obtain ⟨k, rfl⟩ := hodd; omega
    have hnN : N + 1 = n := by omega
    set S := (Finset.range N).filter fun v =>
      Cslib.Complexity.MillerRabin.passes N (1 + v) = true
    have hsub : (Finset.univ.filter fun r : Fin (2 * n.size) → Bool =>
        Cslib.Complexity.MillerRabin.passes N (1 + ofBits (List.ofFn r) % N) = true) ⊆
        Finset.univ.filter fun r : Fin (2 * n.size) → Bool =>
          ofBits (List.ofFn r) % N ∈ S := by
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, Finset.mem_range] at hr ⊢
      exact ⟨Nat.mod_lt _ hN, hr⟩
    have hcount := (Finset.card_le_card hsub).trans (card_filter_ofBits_mod_mem_le' hN S)
    have hS_le : 4 * S.card ≤ N - 1 := by
      have hinj : S.card ≤ (Finset.univ.filter (ZMod.IsStrongLiar n)).card := by
        refine Finset.card_le_card_of_injOn (fun v => ((1 + v : ℕ) : ZMod n)) ?_ ?_
        · intro v hv
          simp only [S, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hv
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
          have := (Cslib.Complexity.MillerRabin.passes_eq_true_iff hN).1 hv.2
          rwa [hnN] at this
        · intro v hv w hw h
          simp only [S, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hv hw
          have h' := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h'
          omega
      have hliar := ZMod.four_mul_card_isStrongLiar_le hodd h1 hn h9
      have hlt := Nat.totient_lt n h1
      have hne : n.totient ≠ n - 1 := fun h => hn ((Nat.totient_eq_iff_prime (by omega)).1 h)
      omega
    have hsq : N * N ≤ 2 ^ (2 * n.size) := by
      have hlt : n < 2 ^ n.size := Nat.lt_size_self n
      rw [two_mul, pow_add]
      exact Nat.mul_le_mul (by omega) (by omega)
    have hQ : N - 1 ≤ 2 ^ (2 * n.size) / N := by
      rw [Nat.le_div_iff_mul_le hN]
      exact (Nat.mul_le_mul_right _ (Nat.sub_le N 1)).trans hsq
    have hsucc : (2 ^ (2 * n.size) / N + 1) * (N - 1) ≤ (2 ^ (2 * n.size) / N) * N := by
      rcases N with _ | N
      · simp
      · rw [Nat.add_sub_cancel] at hQ ⊢
        nlinarith
    calc _ * 4 = 4 * _ := mul_comm _ 4
      _ ≤ 4 * ((2 ^ (2 * n.size) / N + 1) * S.card) := Nat.mul_le_mul_left 4 hcount
      _ = (2 ^ (2 * n.size) / N + 1) * (4 * S.card) := by ring
      _ ≤ (2 ^ (2 * n.size) / N + 1) * (N - 1) := Nat.mul_le_mul_left _ hS_le
      _ ≤ 2 ^ (2 * n.size) / N * N := hsucc
      _ ≤ 2 ^ (2 * n.size) := Nat.div_mul_le_self _ _

/-- **Per-round Rabin–Monier soundness:** every non-prime `n` (including `n = 9`, `0`, `1`, and even
composites) passes a single Miller–Rabin round with probability at most `1 / 4`. -/
theorem eval_millerRabinRound_le_quarter_of_not_prime {n : ℕ} (hn : ¬ n.Prime) :
    ProbComp.eval (millerRabinRound n) true ≤ 4⁻¹ := by
  rw [round_apply_eq_reject_div, ENNReal.div_le_iff (by simp) (by simp)]
  have h4 : (Finset.univ.filter fun r : Fin (2 * n.size) → Bool =>
      Cslib.Complexity.MillerRabin.verifier (n, List.ofFn r) = false).card * 4 ≤
      2 ^ (2 * n.size) := by
    by_cases hodd : n < 2 ∨ n % 2 = 0
    · have hempty : (Finset.univ.filter fun r : Fin (2 * n.size) → Bool =>
          Cslib.Complexity.MillerRabin.verifier (n, List.ofFn r) = false) = ∅ := by
        refine Finset.filter_eq_empty_iff.2 fun r _ => ?_
        rcases hodd with h | h <;>
          simp [Cslib.Complexity.MillerRabin.verifier, h, show n ≠ 2 from fun h2 =>
            hn (h2 ▸ Nat.prime_two)]
      simp [hempty]
    · rw [not_or, not_lt] at hodd
      have hodd' : Odd n := Nat.odd_iff.2 (by omega)
      have heq : (Finset.univ.filter fun r : Fin (2 * n.size) → Bool =>
          Cslib.Complexity.MillerRabin.verifier (n, List.ofFn r) = false) =
          Finset.univ.filter fun r : Fin (2 * n.size) → Bool =>
            Cslib.Complexity.MillerRabin.passes (n - 1)
              (1 + ofBits (List.ofFn r) % (n - 1)) = true := by
        refine Finset.filter_congr fun r _ => ?_
        simp only [Cslib.Complexity.MillerRabin.verifier, show ¬ n < 2 by omega, hodd.2,
          ite_false, Bool.not_eq_false']
      rw [heq]
      exact strongLiar_card_lt_or_eq_nine hodd' (by omega) hn
  calc (_ : ℝ≥0∞) = 4⁻¹ * (4 * _) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]
    _ ≤ 4⁻¹ * 2 ^ (2 * n.size) := by
        gcongr
        exact_mod_cast (by linarith : 4 * (Finset.univ.filter fun r : Fin (2 * n.size) → Bool =>
          Cslib.Complexity.MillerRabin.verifier (n, List.ofFn r) = false).card ≤ 2 ^ (2 * n.size))

/-- **`t`-round Rabin–Monier soundness:** every non-prime `n` passes `t` independent rounds of
`millerRabinTest` with probability at most `(4 ^ t)⁻¹`. -/
theorem eval_millerRabinTest_le_quarter_pow_of_not_prime {n : ℕ} (hn : ¬ n.Prime) (t : ℕ) :
    ProbComp.eval (millerRabinTest n t) true ≤ (4 ^ t)⁻¹ := by
  rw [eval_millerRabinTest_true, ENNReal.inv_pow]
  exact pow_le_pow_left' (eval_millerRabinRound_le_quarter_of_not_prime hn) t

/-! ### Strong-liar lower bound for odd `n ≥ 3` and exact `n = 9` tightness -/

private theorem card_modEq_two_pow_ge {k N v : ℕ} (hN : 0 < N) (hv : v < N) :
    2 ^ k / N ≤ (Finset.univ.filter fun r : Fin k → Bool =>
        ofBits (List.ofFn r) % N = v).card := by
  let f : Fin (2 ^ k / N) → {r : Fin k → Bool // ofBits (List.ofFn r) % N = v} :=
    fun j => ⟨(BitString.equivFin k).symm ⟨j.val * N + v, by
      have hj : j.val + 1 ≤ 2 ^ k / N := j.isLt
      calc j.val * N + v < j.val * N + N := Nat.add_lt_add_left hv _
        _ = (j.val + 1) * N := by ring
        _ ≤ (2 ^ k / N) * N := Nat.mul_le_mul_right N hj
        _ ≤ 2 ^ k := Nat.div_mul_le_self _ _⟩, by
      simp only [ofBits_ofFn, Equiv.apply_symm_apply]
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hv]⟩
  have hinj : Function.Injective f := by
    intro a b h
    have hval := congrArg Fin.val ((BitString.equivFin k).symm.injective (congrArg Subtype.val h))
    exact Fin.ext (by dsimp only [f] at hval; nlinarith)
  simpa only [Fintype.card_fin, Fintype.card_subtype] using Fintype.card_le_of_injective f hinj

private theorem card_millerRabin_verifier_ge {n : ℕ} (hodd : Odd n) (h3 : 3 ≤ n) :
    2 * (2 ^ (2 * n.size) / (n - 1)) ≤
      (Finset.univ.filter fun r : Fin (2 * n.size) → Bool =>
        Cslib.Complexity.MillerRabin.verifier (n, List.ofFn r) = false).card := by
  have hN : 0 < n - 1 := by omega
  have h2lt : n - 2 < n - 1 := by omega
  have h0ne : (0 : ℕ) ≠ n - 2 := by omega
  let S0 := Finset.univ.filter fun r : Fin (2 * n.size) → Bool =>
    ofBits (List.ofFn r) % (n - 1) = 0
  let S2 := Finset.univ.filter fun r : Fin (2 * n.size) → Bool =>
    ofBits (List.ofFn r) % (n - 1) = n - 2
  have hdisj : Disjoint S0 S2 := by
    rw [Finset.disjoint_left]
    intro r hr0 hr2
    simp only [S0, S2, Finset.mem_filter, Finset.mem_univ, true_and] at hr0 hr2
    exact h0ne (hr0.symm.trans hr2)
  have hsub : S0 ∪ S2 ⊆ Finset.univ.filter fun r : Fin (2 * n.size) → Bool =>
      Cslib.Complexity.MillerRabin.verifier (n, List.ofFn r) = false := by
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Cslib.Complexity.MillerRabin.verifier, ite_eq_right (by omega),
      ite_eq_right (Nat.odd_iff.1 hodd ▸ by decide)]
    simp only [Bool.not_eq_false']
    rw [Cslib.Complexity.MillerRabin.passes_eq_true_iff hN, Nat.sub_add_cancel (by omega)]
    rcases Finset.mem_union.1 hr with hr0 | hr2
    · simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and] at hr0
      rw [hr0, add_zero, Nat.cast_one]
      exact one_isStrongLiar
    · simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and] at hr2
      rw [hr2, show 1 + (n - 2) = n - 1 by omega]
      have hneg1 : ((n - 1 : ℕ) : ZMod n) = -1 := by
        rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, Nat.cast_one]
      rw [hneg1]
      exact neg_one_isStrongLiar hodd h3
  have hc : S0.card + S2.card ≤ (Finset.univ.filter fun r : Fin (2 * n.size) → Bool =>
      Cslib.Complexity.MillerRabin.verifier (n, List.ofFn r) = false).card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card hsub
  rw [two_mul]
  exact (Nat.add_le_add (card_modEq_two_pow_ge (k := 2 * n.size) hN hN)
    (card_modEq_two_pow_ge (k := 2 * n.size) hN h2lt)).trans hc

/-- For every odd `n ≥ 3`, `1` and `n - 1` pass one Miller–Rabin round, so `millerRabinRound n`
passes with probability at least `2 / n`. -/
theorem eval_millerRabinRound_ge_two_div {n : ℕ} (hodd : Odd n) (h3 : 3 ≤ n) :
    (2 : ℝ≥0∞) / n ≤ ProbComp.eval (millerRabinRound n) true := by
  have hN : 0 < n - 1 := by omega
  have hcard := card_millerRabin_verifier_ge hodd h3
  have hsq : n * (n - 1) < 2 ^ (2 * n.size) := by
    have hlt : n < 2 ^ n.size := Nat.lt_size_self n
    have hle : n * n ≤ 2 ^ (2 * n.size) := by
      rw [two_mul, pow_add]
      exact Nat.mul_le_mul hlt.le hlt.le
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (by omega) (by omega)) hle
  have hq : n ≤ 2 ^ (2 * n.size) / (n - 1) := (Nat.le_div_iff_mul_le hN).mpr hsq.le
  have hmul : 2 ^ (2 * n.size) ≤ (2 ^ (2 * n.size) / (n - 1)) * n := by
    have hdiv := Nat.div_add_mod (2 ^ (2 * n.size)) (n - 1)
    have hmod := Nat.mod_lt (2 ^ (2 * n.size)) hN
    rw [mul_comm (n - 1)] at hdiv
    have hmul_n : (2 ^ (2 * n.size) / (n - 1)) * n =
        (2 ^ (2 * n.size) / (n - 1)) * (n - 1) + 2 ^ (2 * n.size) / (n - 1) := by
      rw [← mul_add_one, Nat.sub_add_cancel (by omega)]
    omega
  rw [round_apply_eq_reject_div, ENNReal.div_le_iff (Nat.cast_ne_zero.mpr (by omega))
    (ENNReal.natCast_ne_top _), mul_comm, ← mul_div_assoc,
    ENNReal.le_div_iff_mul_le (Or.inl (by simp)) (Or.inl (by simp))]
  have hnat : 2 * 2 ^ (2 * n.size) ≤
      (Finset.univ.filter fun r : Fin (2 * n.size) → Bool =>
        Cslib.Complexity.MillerRabin.verifier (n, List.ofFn r) = false).card * n :=
    calc 2 * 2 ^ (2 * n.size) ≤ 2 * ((2 ^ (2 * n.size) / (n - 1)) * n) :=
          Nat.mul_le_mul_left 2 hmul
      _ = 2 * (2 ^ (2 * n.size) / (n - 1)) * n := by ring
      _ ≤ _ := Nat.mul_le_mul_right n hcard
  rw [mul_comm _ n] at hnat
  exact_mod_cast hnat

/-- For every odd `n ≥ 3` and every `t`, `millerRabinTest n t` passes with probability at least
`(2 / n) ^ t`. -/
theorem eval_millerRabinTest_ge_two_div_pow {n : ℕ} (hodd : Odd n) (h3 : 3 ≤ n) (t : ℕ) :
    ((2 : ℝ≥0) / n) ^ t ≤ (ProbComp.eval (millerRabinTest n t) true).toNNReal := by
  have h1 : ((((2 : ℝ≥0) / n) ^ t : ℝ≥0) : ℝ≥0∞) ≤ ProbComp.eval (millerRabinTest n t) true := by
    rw [eval_millerRabinTest_true, ENNReal.coe_pow]
    exact pow_le_pow_left' (by
      simpa only [ENNReal.coe_div (Nat.cast_ne_zero.mpr (by omega : n ≠ 0)),
        ENNReal.coe_natCast, ENNReal.coe_ofNat] using
        eval_millerRabinRound_ge_two_div hodd h3) t
  exact ENNReal.coe_le_coe.mp (h1.trans (ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)).symm.le)

/-- Exact `n = 9` Miller–Rabin acceptance probability: `ProbComp.eval (millerRabinTest 9 t) true =
(4 ^ t)⁻¹`. -/
theorem eval_millerRabinTest_nine (t : ℕ) :
    ProbComp.eval (millerRabinTest 9 t) true = (4 ^ t)⁻¹ := by
  have hr : ProbComp.eval (millerRabinRound 9) true = 4⁻¹ := by
    rw [round_apply_eq_reject_div]
    have hcard : (Finset.univ.filter fun r : Fin (2 * (9 : ℕ).size) → Bool =>
        Cslib.Complexity.MillerRabin.verifier (9, List.ofFn r) = false).card = 64 := by
      decide
    have hsz : (9 : ℕ).size = 4 := by decide
    rw [hcard, hsz]
    calc ((64 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ (2 * 4)
        = (1 * 64 : ℝ≥0∞) / (4 * 64) := by norm_num
      _ = 1 / 4 := ENNReal.mul_div_mul_right 1 4 (by norm_num) (by norm_num)
      _ = 4⁻¹ := one_div 4
  rw [eval_millerRabinTest_true, hr, ENNReal.inv_pow]

/-! ### Concrete `Game.SuccWithin` soundness, completeness, and liar refutations -/

/-- Miller–Rabin soundness adversary game: an adversary `A` outputs a candidate integer `x ← A n`
and wins when `!x.Prime` yet `millerRabinTest x (rounds n)` accepts `x` as prime. -/
noncomputable def millerRabinFoolGame (rounds : ℕ → ℕ) (A : ℕ → ProbComp ℕ) (n : ℕ) : Game := do
  let x ← ProbComp.eval (A n)
  let b ← ProbComp.eval (millerRabinTest x (rounds n))
  return (!x.Prime && b)

/-- Miller–Rabin false-negative error game: returns `true` when `millerRabinTest x (rounds n)`
rejects a prime `x`. -/
noncomputable def millerRabinFalseNegativeGame (rounds : ℕ → ℕ) (A : ℕ → ProbComp ℕ)
    (n : ℕ) : Game := do
  let x ← ProbComp.eval (A n)
  let b ← ProbComp.eval (millerRabinTest x (rounds n))
  return (x.Prime && !b)

/-- Primes incur zero false-negative error under `millerRabinTest`. -/
theorem succProbability_millerRabinFalseNegativeGame_eq_zero (rounds : ℕ → ℕ)
    (A : ℕ → ProbComp ℕ) (n : ℕ) :
    Game.succProbability (millerRabinFalseNegativeGame rounds A n) = 0 := by
  have hzero : millerRabinFalseNegativeGame rounds A n = PMF.pure false := by
    rw [millerRabinFalseNegativeGame, ← PMF.bind_const (ProbComp.eval (A n)) (PMF.pure false)]
    refine PMF.bind_congr_on_support _ _ _ fun x _ => ?_
    by_cases hx : x.Prime
    · have h1 := eval_millerRabinTest_of_prime hx (rounds n)
      have hpure : ProbComp.eval (millerRabinTest x (rounds n)) = PMF.pure true := by
        have hsupp : (ProbComp.eval (millerRabinTest x (rounds n))).support = {true} :=
          (PMF.apply_eq_one_iff _ true).1 h1
        ext b
        cases b
        · have h0 : ProbComp.eval (millerRabinTest x (rounds n)) false = 0 :=
            (PMF.apply_eq_zero_iff _ _).2 fun hm => by rw [hsupp] at hm; simp at hm
          simp [h0]
        · simp [h1]
      simp [hpure, hx]
    · simp [hx]
  rw [hzero]
  simp [Game.succProbability]

/-- **Concrete Rabin–Monier `Game.SuccWithin` soundness:** for every adversary class `Within`
(including `WithinTime` and `IsPPTOn`), `millerRabinFoolGame rounds` succeeds with probability at
most `(4 ^ rounds n)⁻¹`. -/
theorem millerRabinFool_succWithin_quarter_pow {Resource : Type*}
    (rounds : ℕ → ℕ) (Within : ℕ → Resource → (ℕ → ProbComp ℕ) → Prop) :
    Game.SuccWithin (millerRabinFoolGame rounds) Within (fun n _ => (4 ^ rounds n)⁻¹) := by
  intro n _ A _
  have hbound : (millerRabinFoolGame rounds A n) true ≤ ((4 ^ rounds n : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [millerRabinFoolGame]
    simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_apply]
    calc _ ≤ ∑' x : ℕ, ProbComp.eval (A n) x * ((4 ^ rounds n : ℕ) : ℝ≥0∞)⁻¹ := by
          refine tsum_le_tsum fun x => mul_le_mul_of_nonneg_left ?_ zero_le
          by_cases hx : x.Prime
          · simp [hx]
          · have heval := eval_millerRabinTest_le_quarter_pow_of_not_prime hx (rounds n)
            have hle : (∑' b : Bool, ProbComp.eval (millerRabinTest x (rounds n)) b *
                (PMF.pure ((!decide x.Prime && b))) true) ≤
                ProbComp.eval (millerRabinTest x (rounds n)) true := by
              rw [tsum_bool]
              simp [hx]
            exact hle.trans (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using heval)
      _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  exact ENNReal.coe_le_coe.mp (by
    calc (Game.succProbability (millerRabinFoolGame rounds A n) : ℝ≥0∞)
        = (millerRabinFoolGame rounds A n) true := ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)
      _ ≤ ((4 ^ rounds n : ℕ) : ℝ≥0∞)⁻¹ := hbound
      _ = (((4 ^ rounds n : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
          rw [ENNReal.coe_inv (by positivity)]; simp)

/-- Deterministic constant candidate selector returning `m`. -/
def constCandidate (m : ℕ) : ℕ → ProbComp ℕ := fun _ => pure m

/-- `constCandidate m` is uniform strict PPT. -/
theorem isPPTOn_constCandidate (m : ℕ) :
    IsPPTOn encUnary encNat (constCandidate m) :=
  (ComputableInPolyTime.const m).isPPTOn.congr fun _ => by simp [constCandidate]

/-- On `constCandidate 9`, `millerRabinFoolGame rounds` wins with probability `(4 ^ rounds n)⁻¹`,
refuting any `Game.SuccWithin` bound strictly below `(4 ^ rounds n)⁻¹` over arbitrary `{Within}`
admitting `constCandidate 9`. -/
theorem not_millerRabinFool_succWithin_lt_quarter_pow {Resource : Type*}
    {rounds : ℕ → ℕ} {Within : ℕ → Resource → (ℕ → ProbComp ℕ) → Prop}
    {ε : ℕ → Resource → ℝ≥0} (n : ℕ) (r : Resource)
    (hw : Within n r (constCandidate 9)) (hε : ε n r < (4 ^ rounds n)⁻¹) :
    ¬ Game.SuccWithin (millerRabinFoolGame rounds) Within ε := by
  intro hsec
  have h9 : Game.succProbability (millerRabinFoolGame rounds (constCandidate 9) n) =
      (4 ^ rounds n)⁻¹ := by
    have hnot : ¬ (9 : ℕ).Prime := by decide
    have hgame : millerRabinFoolGame rounds (constCandidate 9) n =
        ProbComp.eval (millerRabinTest 9 (rounds n)) := by
      ext b
      cases b <;> simp [millerRabinFoolGame, constCandidate, hnot]
    rw [hgame, Game.succProbability, eval_millerRabinTest_nine]
    apply NNReal.eq
    simp [ENNReal.toNNReal_inv, show ((4 : ℝ≥0∞).toNNReal) = 4 from rfl]
  exact absurd (h9.symm.le.trans (hsec n r _ hw)) (not_le_of_gt hε)

/-- For any odd composite `m ≥ 3`, `constCandidate m` refutes `Game.SuccWithin` strictly below
`(2 / m) ^ rounds n` over arbitrary `{Within}` admitting `constCandidate m`. -/
theorem not_millerRabinFool_succWithin_lt_odd_liar {Resource : Type*}
    {rounds : ℕ → ℕ} {Within : ℕ → Resource → (ℕ → ProbComp ℕ) → Prop}
    {ε : ℕ → Resource → ℝ≥0} (n : ℕ) (r : Resource) (m : ℕ)
    (hodd : Odd m) (h3 : 3 ≤ m) (hnot : ¬ m.Prime)
    (hw : Within n r (constCandidate m)) (hε : ε n r < ((2 : ℝ≥0) / m) ^ rounds n) :
    ¬ Game.SuccWithin (millerRabinFoolGame rounds) Within ε := by
  intro hsec
  have hgame : millerRabinFoolGame rounds (constCandidate m) n =
      ProbComp.eval (millerRabinTest m (rounds n)) := by
    ext b
    cases b <;> simp [millerRabinFoolGame, constCandidate, hnot]
  have hge := eval_millerRabinTest_ge_two_div_pow hodd h3 (rounds n)
  rw [← hgame] at hge
  exact absurd (hge.trans (hsec n r _ hw)) (not_le_of_gt hε)

end Cslib.Crypto
