/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Functions
public import CslibFrontier.Computability.Communication.Randomized
public import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.Communication.Newman
import CslibFrontier.Computability.Communication.RandomizedEquality.PublicCoin
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Private-coin randomized communication complexity of equality (`R^{priv}_{1/3}(EQ_n) = Θ(log n)`)

Proves both the `O(log n)` private-coin upper bound via Newman's theorem [Newman1991]
(`PrivateCoin.ecomplexityFun_equality_le_clog_add`) and the matching `Ω(log n)` /
`(1 - o(1)) log₂ n` private-coin lower bound ([KushilevitzNisan1997, Chapter 3, Example 3.9,
Theorem 3.14]) via leaf-rectangle marginal factorization and uniform grid discretization.

## Main results

* `Cslib.Communication.PrivateCoin.ecomplexityFun_equality_le_clog_add`: Newman `O(log n)`
  private-coin upper bound `R^{priv}_{1/3}(EQ_n) ≤ ⌈log₂ n⌉ + 9`.
* `Cslib.Communication.PrivateCoin.card_le_pow_two_pow_depth_of_solves_equality`,
  `Cslib.Communication.PrivateCoin.le_add_two_mul_two_pow_depth_of_solves_equality`,
  `Cslib.Communication.PrivateCoin.clog_le_two_mul_ecomplexityFun_equality_add_one`,
  `Cslib.Communication.PrivateCoin.log_le_ecomplexityFun_equality_add_clog_log`:
  `Ω(log n)` private-coin lower bound and asymptotic tightness of Newman's theorem.

## References

* [E. Kushilevitz and N. Nisan, *Communication Complexity*, Chapter 3, Example 3.9 & Theorem 3.14]
  [KushilevitzNisan1997]
* [I. Newman, *Private vs. common random bits in communication complexity*][Newman1991]
-/

public section

namespace Cslib.Communication

open Finset Probability

/-! ### 1. Private-coin `O(log n)` upper bound via Newman's theorem -/

section PrivateCoinUpper

/-- **Private-coin upper bound for `n`-bit `equality`**: Newman's theorem applied to the `3`-hash
one-sided public-coin protocol (depth `4`, error `1 / 8`) with `δ = 1 / 5` yields
`R^{priv}_{1/3}(EQ_n) ≤ ⌈log₂ n⌉ + 9`. -/
theorem PrivateCoin.ecomplexityFun_equality_le_clog_add (n : ℕ) :
    PrivateCoin.ecomplexityFun (1 / 3) (equality : BitString n → BitString n → Bool) ≤
      Nat.clog 2 n + 9 := by
  have hanti : PrivateCoin.ecomplexityFun (1 / 3) (equality : BitString n → BitString n → Bool) ≤
      PrivateCoin.ecomplexityFun (1 / 8 + 1 / 5)
        (equality : BitString n → BitString n → Bool) :=
    PrivateCoin.ecomplexity_anti (by norm_num)
  have hcard : Nat.card (BitString n) ≤ 2 ^ n := by
    rw [Nat.card_eq_fintype_card, BitString.card]
  have hnew := PrivateCoin.ecomplexity_le_add_clog
    (X := BitString n) (Y := BitString n) (Z := Bool)
    (R := fun x y z => equality x y = z) (A := Set.univ) (B := Set.univ)
    (n := n) hcard hcard (ε := 1 / 8) (δ := 1 / 5) (by norm_num)
  have hpub :
      PublicCoin.ecomplexityFun (1 / 8) (equality : BitString n → BitString n → Bool) ≤ 4 := by
    have h := PublicCoin.ecomplexityFun_equality_two_pow_le (X := BitString n) 3
    rw [show (1 : ℝ) / (2 : ℝ) ^ 3 = 1 / 8 by norm_num] at h
    exact h.trans_eq (by norm_num)
  have hceil : ⌈(n : ℝ) / (1 / 5 : ℝ) ^ 2⌉₊ = 25 * n := by
    have hrew : (n : ℝ) / (1 / 5 : ℝ) ^ 2 = ((25 * n : ℕ) : ℝ) := by push_cast; ring
    rw [hrew, Nat.ceil_natCast]
  have hclog : Nat.clog 2 (25 * n) ≤ Nat.clog 2 n + 5 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · refine Nat.clog_le_of_le_pow ?_
      calc 25 * n ≤ 32 * n := by omega
        _ = 2 ^ 5 * n := by norm_num
        _ ≤ 2 ^ 5 * 2 ^ Nat.clog 2 n :=
            Nat.mul_le_mul_left _ (Nat.le_pow_clog Nat.one_lt_two n)
        _ = 2 ^ (Nat.clog 2 n + 5) := by rw [pow_add, mul_comm]
  refine hanti.trans (hnew.trans ?_)
  rw [hceil]
  calc PublicCoin.ecomplexityFun (1 / 8) (equality : BitString n → BitString n → Bool) +
        (Nat.clog 2 (25 * n) : ℕ∞)
      ≤ 4 + (Nat.clog 2 n + 5 : ℕ) := add_le_add hpub (Nat.cast_le.2 hclog)
    _ = (Nat.clog 2 n : ℕ∞) + 9 := by push_cast; ring

end PrivateCoinUpper

/-! ### 2. Private-coin `Ω(log n)` lower bound ([KushilevitzNisan1997, Chapter 3, Example 3.9]) -/

section PrivateCoinLower

private theorem abs_sub_le_inv_of_bucket_eq {M : ℕ} (hM : 1 ≤ M) {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (heq : min (M - 1) ⌊(M : ℝ) * p⌋₊ = min (M - 1) ⌊(M : ℝ) * q⌋₊) :
    |p - q| ≤ 1 / (M : ℝ) := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hMp_nn : 0 ≤ (M : ℝ) * p := mul_nonneg hMpos.le hp0
  have hMq_nn : 0 ≤ (M : ℝ) * q := mul_nonneg hMpos.le hq0
  have hdiff : |(M : ℝ) * p - (M : ℝ) * q| ≤ 1 := by
    set j := min (M - 1) ⌊(M : ℝ) * p⌋₊
    by_cases hj : j < M - 1
    · have hpj : ⌊(M : ℝ) * p⌋₊ = j := by
        have hlt : ⌊(M : ℝ) * p⌋₊ < M - 1 := by
          by_contra hge
          have : j = M - 1 := min_eq_left (Nat.le_of_not_lt hge)
          omega
        exact (min_eq_right hlt.le).symm
      have hqj : ⌊(M : ℝ) * q⌋₊ = j := by
        have hlt : ⌊(M : ℝ) * q⌋₊ < M - 1 := by
          by_contra hge
          have : j = M - 1 := heq.trans (min_eq_left (Nat.le_of_not_lt hge))
          omega
        exact (min_eq_right hlt.le).symm.trans heq.symm
      have hp_lo : (j : ℝ) ≤ (M : ℝ) * p := hpj ▸ Nat.floor_le hMp_nn
      have hp_hi : (M : ℝ) * p < (j : ℝ) + 1 := hpj ▸ Nat.lt_floor_add_one _
      have hq_lo : (j : ℝ) ≤ (M : ℝ) * q := hqj ▸ Nat.floor_le hMq_nn
      have hq_hi : (M : ℝ) * q < (j : ℝ) + 1 := hqj ▸ Nat.lt_floor_add_one _
      rw [abs_le]
      constructor <;> linarith
    · have hj_eq : j = M - 1 := le_antisymm (min_le_left _ _) (Nat.le_of_not_lt hj)
      have hp_ge : M - 1 ≤ ⌊(M : ℝ) * p⌋₊ := hj_eq ▸ min_le_right _ _
      have hq_ge : M - 1 ≤ ⌊(M : ℝ) * q⌋₊ := (hj_eq.symm.trans heq) ▸ min_le_right _ _
      have hM1 : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by rw [Nat.cast_sub hM, Nat.cast_one]
      have hp_lo : (M : ℝ) - 1 ≤ (M : ℝ) * p :=
        hM1 ▸ (Nat.cast_le.2 hp_ge).trans (Nat.floor_le hMp_nn)
      have hq_lo : (M : ℝ) - 1 ≤ (M : ℝ) * q :=
        hM1 ▸ (Nat.cast_le.2 hq_ge).trans (Nat.floor_le hMq_nn)
      have hp_hi : (M : ℝ) * p ≤ (M : ℝ) := by nlinarith
      have hq_hi : (M : ℝ) * q ≤ (M : ℝ) := by nlinarith
      rw [abs_le]
      constructor <;> linarith
  have habs : (M : ℝ) * |p - q| ≤ 1 := by
    have : (M : ℝ) * |p - q| = |(M : ℝ) * p - (M : ℝ) * q| := by
      rw [← mul_sub, abs_mul, abs_of_pos hMpos]
    linarith
  exact (le_div_iff₀ hMpos).2 (by linarith)

open Classical in
/-- **Product-of-marginals leaf factorization for private-coin protocols**: for any
`P : PrivateCoin a b X Y Bool`, the probability that `P` outputs `true` on `(x, y)` equals
`∑ ℓ ∈ T, p_A(x, ℓ) * p_B(y, ℓ)` over accepting leaves `T`. -/
private theorem acceptProb_eq_sum_leafMarginals {a b : ℕ} {X Y : Type*}
    (P : PrivateCoin a b X Y Bool) (x : X) (y : Y) :
    let T : Finset (Fin P.leafCount) := univ.filter fun ℓ => P.leafOutput ℓ = true
    let pA : X → Fin P.leafCount → ℝ := fun u ℓ =>
      (#{rA : BitString a | (u, rA) ∈ P.leafAlice ℓ} : ℝ) / (2 : ℝ) ^ a
    let pB : Y → Fin P.leafCount → ℝ := fun v ℓ =>
      (#{rB : BitString b | (v, rB) ∈ P.leafBob ℓ} : ℝ) / (2 : ℝ) ^ b
    ((PMF.uniformOfFintype (BitString a × BitString b)).toOuterMeasure
      {r | P.run (x, r.1) (y, r.2) = true}).toReal =
      ∑ ℓ ∈ T, pA x ℓ * pB y ℓ := by
  intro T pA pB
  rw [PMF.toOuterMeasure_uniformOfFintype_toReal, Fintype.card_prod, BitString.card, BitString.card]
  have hcard_split :
      #{r : BitString a × BitString b | P.run (x, r.1) (y, r.2) = true} =
      ∑ ℓ ∈ T, #{rA : BitString a | (x, rA) ∈ P.leafAlice ℓ} *
        #{rB : BitString b | (y, rB) ∈ P.leafBob ℓ} := by
    have hfib := Finset.card_eq_sum_card_fiberwise
      (s := univ.filter fun r : BitString a × BitString b => P.run (x, r.1) (y, r.2) = true)
      (t := T) (f := fun r => P.leaf (x, r.1) (y, r.2)) fun r hr => by
        rw [Finset.mem_coe, mem_filter] at hr ⊢
        exact ⟨mem_univ _, by rw [← Protocol.run_eq_leafOutput_leaf]; exact hr.2⟩
    rw [hfib]
    refine sum_congr rfl fun ℓ hℓ => ?_
    have hℓ_out : P.leafOutput ℓ = true := (mem_filter.1 hℓ).2
    have hprod :
        ((univ.filter fun r : BitString a × BitString b => P.run (x, r.1) (y, r.2) = true).filter
          fun r => P.leaf (x, r.1) (y, r.2) = ℓ) =
        (univ.filter fun rA : BitString a => (x, rA) ∈ P.leafAlice ℓ) ×ˢ
          (univ.filter fun rB : BitString b => (y, rB) ∈ P.leafBob ℓ) := by
      ext ⟨rA, rB⟩
      simp only [mem_filter, mem_univ, true_and, mem_product, Protocol.leaf_eq_iff]
      exact ⟨fun h => h.2, fun h => ⟨by rw [Protocol.run_eq_leafOutput h.1 h.2, hℓ_out], h⟩⟩
    rw [hprod, card_product]
  change (#{r : BitString a × BitString b | P.run (x, r.1) (y, r.2) = true} : ℝ) / _ = _
  rw [hcard_split, Nat.cast_sum, sum_div]
  refine sum_congr rfl fun ℓ _ => ?_
  dsimp only [pA, pB]
  push_cast
  ring

private theorem card_filter_bitString_div_le_one {k : ℕ} (P : BitString k → Prop)
    [DecidablePred P] :
    (#{r : BitString k | P r} : ℝ) / (2 : ℝ) ^ k ≤ 1 := by
  rw [div_le_one (by positivity)]
  exact_mod_cast (card_filter_le _ _).trans_eq (by rw [card_univ, BitString.card])

private theorem acceptProb_add_errorProb_diag {a b : ℕ} {X : Type*} [DecidableEq X]
    (P : PrivateCoin a b X X Bool) (x : X) :
    ((PMF.uniformOfFintype (BitString a × BitString b)).toOuterMeasure
      {r | P.run (x, r.1) (x, r.2) = true}).toReal +
    P.errorProb (fun u v z => equality u v = z) x x = 1 := by
  have hcompl :
      {r : BitString a × BitString b | ¬equality x x = P.run (x, r.1) (x, r.2)} =
      {r : BitString a × BitString b | P.run (x, r.1) (x, r.2) = true}ᶜ := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, equality, decide_true]
    exact not_congr eq_comm
  rw [PrivateCoin.errorProb, hcompl]
  exact PMF.toOuterMeasure_toReal_add_compl _ _

open Classical in
/-- **Private-coin finite-set cardinality bound for `equality`** ([KushilevitzNisan1997, Chapter 3,
Example 3.9]): if a private-coin protocol `P : PrivateCoin a b X X Bool` solves `equality` on a
finite type `X` with error `ε < 1 / 2`, then
`|X| ≤ (⌊2 ^ P.depth / (1 - 2 ε)⌋₊ + 1) ^ (2 ^ P.depth)`, independent of the numbers `a, b` of
private random bits. -/
theorem PrivateCoin.card_le_pow_two_pow_depth_of_solves_equality {a b : ℕ} {X : Type*}
    [Fintype X] [DecidableEq X] {P : PrivateCoin a b X X Bool} {ε : ℝ} (hε : ε < 1 / 2)
    (hP : P.Solves ε (fun x y z => equality x y = z) Set.univ Set.univ) :
    Fintype.card X ≤ (⌊(2 ^ P.depth : ℝ) / (1 - 2 * ε)⌋₊ + 1) ^ (2 ^ P.depth) := by
  let T : Finset (Fin P.leafCount) := univ.filter fun ℓ => P.leafOutput ℓ = true
  let pA : X → Fin P.leafCount → ℝ := fun u ℓ =>
    (#{rA : BitString a | (u, rA) ∈ P.leafAlice ℓ} : ℝ) / (2 : ℝ) ^ a
  let pB : X → Fin P.leafCount → ℝ := fun v ℓ =>
    (#{rB : BitString b | (v, rB) ∈ P.leafBob ℓ} : ℝ) / (2 : ℝ) ^ b
  have hpA_nn (u : X) (ℓ : Fin P.leafCount) : 0 ≤ pA u ℓ := by dsimp only [pA]; positivity
  have hpA_le1 (u : X) (ℓ : Fin P.leafCount) : pA u ℓ ≤ 1 := card_filter_bitString_div_le_one _
  have hpB_nn (v : X) (ℓ : Fin P.leafCount) : 0 ≤ pB v ℓ := by dsimp only [pB]; positivity
  have hpB_le1 (v : X) (ℓ : Fin P.leafCount) : pB v ℓ ≤ 1 := card_filter_bitString_div_le_one _
  have hacc_diag (x : X) : 1 - ε ≤ ∑ ℓ ∈ T, pA x ℓ * pB x ℓ := by
    rw [← acceptProb_eq_sum_leafMarginals P x x]
    linarith [hP x trivial x trivial, acceptProb_add_errorProb_diag P x]
  have hacc_off {x y : X} (hxy : x ≠ y) : ∑ ℓ ∈ T, pA x ℓ * pB y ℓ ≤ ε := by
    have heq : P.errorProb (fun u v z => equality u v = z) x y =
        ((PMF.uniformOfFintype (BitString a × BitString b)).toOuterMeasure
          {r | P.run (x, r.1) (y, r.2) = true}).toReal := by
      rw [PrivateCoin.errorProb]
      congr 2
      ext r
      simp [equality, hxy]
    rw [← acceptProb_eq_sum_leafMarginals P x y, ← heq]
    exact hP x trivial y trivial
  have hsep {x y : X} (hxy : x ≠ y) : 1 - 2 * ε ≤ ∑ ℓ ∈ T, |pA x ℓ - pA y ℓ| := by
    have hdiff : ∑ ℓ ∈ T, pA y ℓ * pB y ℓ - ∑ ℓ ∈ T, pA x ℓ * pB y ℓ ≤
        ∑ ℓ ∈ T, |pA x ℓ - pA y ℓ| := by
      rw [← sum_sub_distrib]
      refine sum_le_sum fun ℓ _ => ?_
      have hfac : pA y ℓ * pB y ℓ - pA x ℓ * pB y ℓ = (pA y ℓ - pA x ℓ) * pB y ℓ := by ring
      rw [hfac]
      calc (pA y ℓ - pA x ℓ) * pB y ℓ
          ≤ |pA y ℓ - pA x ℓ| * pB y ℓ :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (hpB_nn y ℓ)
        _ ≤ |pA y ℓ - pA x ℓ| * 1 :=
            mul_le_mul_of_nonneg_left (hpB_le1 y ℓ) (abs_nonneg _)
        _ = |pA x ℓ - pA y ℓ| := by rw [mul_one, abs_sub_comm]
    linarith [hacc_diag y, hacc_off hxy]
  set M : ℕ := ⌊(#T : ℝ) / (1 - 2 * ε)⌋₊ + 1
  have hM1 : 1 ≤ M := Nat.succ_pos _
  let bucket : X → (T → Fin M) := fun x ℓ =>
    ⟨min (M - 1) ⌊(M : ℝ) * pA x ℓ.val⌋₊, by omega⟩
  have hinj : Function.Injective bucket := by
    intro x y hxy_eq
    by_contra hne
    have hsum_le : ∑ ℓ ∈ T, |pA x ℓ - pA y ℓ| ≤ (#T : ℝ) / (M : ℝ) := by
      calc ∑ ℓ ∈ T, |pA x ℓ - pA y ℓ|
          ≤ ∑ _ℓ ∈ T, (1 / (M : ℝ)) :=
            sum_le_sum fun ℓ hℓ => abs_sub_le_inv_of_bucket_eq hM1 (hpA_nn x ℓ) (hpA_le1 x ℓ)
              (hpA_nn y ℓ) (hpA_le1 y ℓ) (congrArg Fin.val (congrFun hxy_eq ⟨ℓ, hℓ⟩))
        _ = (#T : ℝ) / (M : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one_div]
    have hlt_M : (#T : ℝ) / (1 - 2 * ε) < (M : ℝ) := by
      dsimp only [M]
      push_cast
      exact Nat.lt_floor_add_one _
    have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
    have hγpos : (0 : ℝ) < 1 - 2 * ε := by linarith
    have hlt_γ : (#T : ℝ) / (M : ℝ) < 1 - 2 * ε := by
      rw [div_lt_iff₀ hMpos]
      linarith [(div_lt_iff₀ hγpos).1 hlt_M]
    linarith [hsep hne]
  have hcard_le : Fintype.card X ≤ M ^ #T := by
    simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] using
      Fintype.card_le_of_injective bucket hinj
  have hT_le : #T ≤ 2 ^ P.depth :=
    ((card_filter_le _ _).trans_eq (by rw [card_univ, Fintype.card_fin])).trans
      P.leafCount_le_two_pow_depth
  have hM_le : M ≤ ⌊(2 ^ P.depth : ℝ) / (1 - 2 * ε)⌋₊ + 1 :=
    Nat.add_le_add_right (Nat.floor_mono
      (div_le_div_of_nonneg_right (by exact_mod_cast hT_le) (by linarith))) 1
  exact hcard_le.trans ((Nat.pow_le_pow_left hM_le #T).trans
    (Nat.pow_le_pow_right (Nat.succ_pos _) hT_le))

/-- **Bit-string private-coin depth lower bound for `equality` at `ε = 1 / 3`**: every private-coin
protocol of depth `c` solving `n`-bit `equality` with error `1 / 3` satisfies
`n ≤ (c + 2) * 2 ^ c`. -/
theorem PrivateCoin.le_add_two_mul_two_pow_depth_of_solves_equality {a b n : ℕ}
    {P : PrivateCoin a b (BitString n) (BitString n) Bool}
    (hP : P.Solves (1 / 3) (fun x y z => equality x y = z) Set.univ Set.univ) :
    n ≤ (P.depth + 2) * 2 ^ P.depth := by
  have hcard := PrivateCoin.card_le_pow_two_pow_depth_of_solves_equality (by norm_num) hP
  rw [BitString.card] at hcard
  have hbase : ⌊(2 ^ P.depth : ℝ) / (1 - 2 * (1 / 3 : ℝ))⌋₊ + 1 ≤ 2 ^ (P.depth + 2) := by
    have heq : (2 ^ P.depth : ℝ) / (1 - 2 * (1 / 3 : ℝ)) = ((3 * 2 ^ P.depth : ℕ) : ℝ) := by
      push_cast; ring
    rw [heq, Nat.floor_natCast, pow_add]
    have h1 : 1 ≤ 2 ^ P.depth := Nat.one_le_two_pow
    norm_num
    omega
  have hpow : 2 ^ n ≤ 2 ^ ((P.depth + 2) * 2 ^ P.depth) := by
    calc 2 ^ n ≤ (⌊(2 ^ P.depth : ℝ) / (1 - 2 * (1 / 3 : ℝ))⌋₊ + 1) ^ (2 ^ P.depth) := hcard
      _ ≤ (2 ^ (P.depth + 2)) ^ (2 ^ P.depth) := Nat.pow_le_pow_left hbase _
      _ = 2 ^ ((P.depth + 2) * 2 ^ P.depth) := (pow_mul 2 _ _).symm
  exact (Nat.pow_le_pow_iff_right Nat.one_lt_two).1 hpow

private theorem privateCoin_equality_bound_of_solves {n : ℕ} {P : ℕ∞ → Prop} (htop : P ⊤)
    (hcoe : ∀ c : ℕ, n ≤ (c + 2) * 2 ^ c → P c) :
    P (PrivateCoin.ecomplexityFun (1 / 3) (equality : BitString n → BitString n → Bool)) := by
  cases h : PrivateCoin.ecomplexityFun (1 / 3) (equality : BitString n → BitString n → Bool)
    using ENat.recTopCoe with
  | top => exact htop
  | coe c =>
    obtain ⟨_, _, prot, hP, hdepth⟩ := PrivateCoin.ecomplexity_le_iff.1 h.le
    exact hcoe c <| (PrivateCoin.le_add_two_mul_two_pow_depth_of_solves_equality hP).trans
      (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right Nat.one_lt_two.le hdepth))

/-- **Private-coin `Ω(log n)` lower bound for `equality`** (linear `Nat.clog` form): for all
`n : ℕ`, `⌈log₂ n⌉ ≤ 2 * R^{priv}_{1/3}(EQ_n) + 1`. -/
theorem PrivateCoin.clog_le_two_mul_ecomplexityFun_equality_add_one (n : ℕ) :
    (Nat.clog 2 n : ℕ∞) ≤
      2 * PrivateCoin.ecomplexityFun (1 / 3) (equality : BitString n → BitString n → Bool) + 1 :=
  privateCoin_equality_bound_of_solves (P := fun x => (Nat.clog 2 n : ℕ∞) ≤ 2 * x + 1) (by simp)
    fun c hn => by
      have hc2 : c + 2 ≤ 2 ^ (c + 1) := by
        have h1 : c + 1 < 2 ^ (c + 1) := (c + 1).lt_two_pow_self
        omega
      have hpow : n ≤ 2 ^ (2 * c + 1) := by
        calc n ≤ (c + 2) * 2 ^ c := hn
          _ ≤ 2 ^ (c + 1) * 2 ^ c := Nat.mul_le_mul_right _ hc2
          _ = 2 ^ (2 * c + 1) := by rw [← pow_add]; congr 1; omega
      exact_mod_cast Nat.clog_le_of_le_pow hpow

/-- **Sharp `(1 - o(1)) log₂ n` private-coin lower bound for `equality`** ([KushilevitzNisan1997,
Chapter 3, Example 3.9]): for every `n : ℕ`,
`⌊log₂ n⌋ ≤ R^{priv}_{1/3}(EQ_n) + ⌈log₂ (⌊log₂ n⌋ + 1)⌉`, proving asymptotic tightness of
Newman's `O(log n)` public-to-private theorem ([Newman1991], [KushilevitzNisan1997, Theorem 3.14],
`PrivateCoin.ecomplexity_le_add_clog`). -/
theorem PrivateCoin.log_le_ecomplexityFun_equality_add_clog_log (n : ℕ) :
    (Nat.log 2 n : ℕ∞) ≤
      PrivateCoin.ecomplexityFun (1 / 3) (equality : BitString n → BitString n → Bool) +
        Nat.clog 2 (Nat.log 2 n + 1) :=
  privateCoin_equality_bound_of_solves
    (P := fun x => (Nat.log 2 n : ℕ∞) ≤ x + Nat.clog 2 (Nat.log 2 n + 1)) (by simp)
    fun c hn => by
      by_cases hle : Nat.log 2 n ≤ c
      · exact_mod_cast hle.trans (Nat.le_add_right _ _)
      · have hlt : c < Nat.log 2 n := Nat.lt_of_not_ge hle
        have hn_pos : 0 < n := by
          by_contra h0
          have : n = 0 := by omega
          subst this
          simp at hlt
        have hpow : 2 ^ Nat.log 2 n ≤ 2 ^ (c + Nat.clog 2 (Nat.log 2 n + 1)) := by
          calc 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 hn_pos.ne'
            _ ≤ (c + 2) * 2 ^ c := hn
            _ ≤ (Nat.log 2 n + 1) * 2 ^ c := Nat.mul_le_mul_right _ (by omega)
            _ ≤ 2 ^ Nat.clog 2 (Nat.log 2 n + 1) * 2 ^ c :=
                Nat.mul_le_mul_right _ (Nat.le_pow_clog Nat.one_lt_two _)
            _ = 2 ^ (c + Nat.clog 2 (Nat.log 2 n + 1)) := by rw [← pow_add, add_comm]
        exact_mod_cast (Nat.pow_le_pow_iff_right Nat.one_lt_two).1 hpow

end PrivateCoinLower

end Cslib.Communication
