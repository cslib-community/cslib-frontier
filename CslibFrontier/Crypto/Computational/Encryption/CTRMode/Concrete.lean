/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.CTRMode
public import CslibFrontier.Crypto.Computational.Encryption.CTRMode.Uniform
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Foundations.Data.BitString.List.ZipWith
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PPT

/-!
# Concrete Security, Sharpness, and Attacks for Counter Mode

Provides concrete `Game.IndistinguishableWithin` bounds (for typed block-mode CTR encryption
`Cslib.Crypto.ctrCpaGame`), query-budget predicates (`CTRWithinQueries`), asymptotic collision
decay, and exact-advantage sharpness / necessity breaks for both typed `Cslib.Crypto.ctrCpaGame`
and uniform word-level counter mode (`Cslib.Crypto.ctrWordEncrypt`):

* **Typed finite-instance `CTRMode` concrete bounds (`BlockModeWithinCost`):**
  * `ctrCpaGame_randomFunction_indistinguishableWithin`: unconditional concrete
    random-function indistinguishability (`if ℓ ≤ 2 ^ n then 2 * K ^ 2 / 2 ^ n else 1`) for any
    counter schedule satisfying intra-query distinctness and per-offset IV injectivity whenever
    `ℓ ≤ 2 ^ n`.
  * `ctrCpaGame_ctrModCounter_randomFunction_indistinguishableWithin`: unconditional modular
    counter specialization (`if ℓ ≤ 2 ^ n then 2 * K ^ 2 / 2 ^ n else 1`).
  * `ctrCpaGame_ctrModCounter_indistinguishableWithin_of_prf`: concrete time-unbounded `K`-query
    keyed-PRF transfer (`2 * εPRF n K + 2 * K ^ 2 / 2 ^ n` when `ℓ ≤ 2 ^ n`).
* **Word-level `CTRWithinQueries` predicate and asymptotic decay:**
  * `CTRWithinQueries` and `ctrWithinQueries_mono`: query-count and request-length resource class
    for uniform word-level CTR adversaries.
  * `negligible_ctr_collision_of_poly`: negligible decay of `2 * (Q n * L n) ^ 2 / 2 ^ n` along
    polynomially bounded `(Q, L)`.
* **Modular counter wrap-around attack (`Q = 1`, `2 ^ n + 1` blocks, exact advantage `= 1`):**
  * `ctrWordCounter_two_pow` and `ctrModCounter_two_pow`: `counter iv (2 ^ n) = counter iv 0`.
  * `ctrWrapAroundAdversary` / `ctrTypedWrapAroundAdversary`: single-query attacks achieving
    exact advantage `= 1` against ANY function `family` / `F` (including ideal random functions)
    when `ℓ = 2 ^ n + 1`, refuting `< 1` bounds and proving necessity of `ℓ ≤ 2 ^ n` / `L ≤ 2 ^ n`.
* **Two-query IV-collision tightness attack (`Q = 2`, 1-block queries, exact advantage `= 2⁻ⁿ`):**
  * `ctrTwoQueryCollisionAdversary` (`IsOraclePPT encBool`, `IsQueryBounded 2`) and
    `ctrTypedTwoQueryCollisionAdversary` (`K = 2`): achieve exact advantage `((2 : ℝ≥0) ^ n)⁻¹`
    against ANY length-preserving `family` / `F` (`1 ≤ n`), refuting bounds strictly below `2⁻ⁿ`.
* **Non-PRF and broken-counter necessary-condition breaks (`= 1`):**
  * `ctrZeroKeystreamFamily` (`1`-query PPT adversary `ctrZeroBlockAdversary`, exact advantage `1`,
    refuting both concrete `< 1` bounds and asymptotic `SymmetricINDCPAOn`), and constant-zero
    counter schedule (`ctrConstCounter` / `ctrRepeatBlockAdversary`, exact advantage `1` for any
    `F`, proving counter injectivity/distinctness hypotheses are indispensable).

## References

* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*, 3rd ed.][KatzLindell2020],
  Section 3.6.3 (Figure 3.9, Theorem 3.33, pp. 92–93).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 5.4.2 (Theorem 5.3, (5.14), pp. 189–191).
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Section 1: Typed Block-Mode Concrete Bounds -/

section TypedBlockModeConcrete

/-- Cost-bounded resource class for typed block-mode adversary families: at security parameter `n`,
`A n` encrypts at most `K` total blocks across queries of at most `ℓ` blocks each. -/
@[expose] def BlockModeWithinCost (ℓ n K : ℕ) (adversary : ∀ m, BlockModeAdversary m) : Prop :=
  OracleComp.IsCostBounded (blockModeCost ℓ) (adversary n) K

/-- **Typed random-function CTR concrete bound:** against a uniform random function and any
counter schedule satisfying intra-query distinctness and per-offset IV injectivity whenever
`ℓ ≤ 2 ^ n`, any adversary encrypting at most `K` blocks across queries of at most `ℓ` blocks
has advantage at most `2 * (K ^ 2 / 2 ^ n)` when `ℓ ≤ 2 ^ n` (and trivially `≤ 1` otherwise). -/
theorem ctrCpaGame_randomFunction_indistinguishableWithin (ℓ : ℕ)
    (counter : ∀ n, BitString n → ℕ → BitString n)
    (hintra : ∀ n, ℓ ≤ 2 ^ n →
      ∀ iv i j, i < ℓ → j < ℓ → i ≠ j → counter n iv i ≠ counter n iv j)
    (hiv : ∀ n, ℓ ≤ 2 ^ n → ∀ i, i < ℓ → Function.Injective (fun iv => counter n iv i)) :
    Game.IndistinguishableWithin
      (fun (A : ∀ m, BlockModeAdversary m) n =>
        ctrCpaGame (counter n) (fun f : BitString n → BitString n => f) ℓ false (A n))
      (fun (A : ∀ m, BlockModeAdversary m) n =>
        ctrCpaGame (counter n) (fun f : BitString n → BitString n => f) ℓ true (A n))
      (BlockModeWithinCost ℓ)
      (fun n K => if ℓ ≤ 2 ^ n then 2 * ((K : ℝ≥0) ^ 2 / (2 : ℝ≥0) ^ n) else 1) := by
  intro n K A hcost
  dsimp only
  split_ifs with hℓ
  · rw [← NNReal.coe_le_coe]
    push_cast
    exact advantage_ctrCpaGame_randomFunction_le (counter n) ℓ hcost
      (fun iv _ _ hi hj hij => hintra n hℓ iv _ _ hi hj hij)
      (fun i hi => hiv n hℓ i hi)
  · exact Game.advantage_le_one _ _

/-- **Typed modular CTR concrete random-function bound:** for `ctrModCounter` and queries of at
most `ℓ` blocks, any `K`-block adversary has random-function distinguishing advantage at most
`2 * (K ^ 2 / 2 ^ n)` whenever `ℓ ≤ 2 ^ n` (and trivially `≤ 1` otherwise). -/
theorem ctrCpaGame_ctrModCounter_randomFunction_indistinguishableWithin (ℓ : ℕ) :
    Game.IndistinguishableWithin
      (fun (A : ∀ m, BlockModeAdversary m) n =>
        ctrCpaGame ctrModCounter (fun f : BitString n → BitString n => f) ℓ false (A n))
      (fun (A : ∀ m, BlockModeAdversary m) n =>
        ctrCpaGame ctrModCounter (fun f : BitString n → BitString n => f) ℓ true (A n))
      (BlockModeWithinCost ℓ)
      (fun n K => if ℓ ≤ 2 ^ n then 2 * ((K : ℝ≥0) ^ 2 / (2 : ℝ≥0) ^ n) else 1) :=
  ctrCpaGame_randomFunction_indistinguishableWithin ℓ (fun _ => ctrModCounter)
    (fun _ hℓ iv _ _ hi hj hij => ctrModCounter_injOn hℓ iv hi hj hij)
    (fun _ _ i _ => ctrModCounter_injective_left i)

/-- **Typed modular CTR keyed-PRF concrete transfer:** if `F` is concretely `εPRF`-indistinguishable
against computationally unbounded (time-unbounded) `K`-query typed PRF distinguishers, then modular
CTR mode with `ℓ`-block queries is concretely `BlockModeWithinCost ℓ`-indistinguishable with error
`if ℓ ≤ 2 ^ n then 2 * εPRF n K + 2 * (K ^ 2 / 2 ^ n) else 1`. -/
theorem ctrCpaGame_ctrModCounter_indistinguishableWithin_of_prf (ℓ : ℕ)
    (Key : ℕ → Type) [∀ n, Fintype (Key n)] [∀ n, Nonempty (Key n)]
    (F : ∀ n, Key n → BitString n → BitString n) {εPRF : ℕ → ℕ → ℝ≥0}
    (hPRF : ∀ n K (B : PRF.Adversary (BitString n) (BitString n)),
      ProbOracleComp.IsQueryBounded B K → PRF.advantage (F n) B ≤ εPRF n K) :
    Game.IndistinguishableWithin
      (fun (A : ∀ m, BlockModeAdversary m) n =>
        ctrCpaGame ctrModCounter (F n) ℓ false (A n))
      (fun (A : ∀ m, BlockModeAdversary m) n =>
        ctrCpaGame ctrModCounter (F n) ℓ true (A n))
      (BlockModeWithinCost ℓ)
      (fun n K => if ℓ ≤ 2 ^ n then 2 * εPRF n K + 2 * ((K : ℝ≥0) ^ 2 / (2 : ℝ≥0) ^ n) else 1) := by
  intro n K A hcost
  dsimp only
  split_ifs with hℓ
  · have h₀ := hPRF n K (ctrReduction ctrModCounter ℓ false (A n))
      (isQueryBounded_ctrReduction ctrModCounter ℓ false hcost)
    have h₁ := hPRF n K (ctrReduction ctrModCounter ℓ true (A n))
      (isQueryBounded_ctrReduction ctrModCounter ℓ true hcost)
    have hmain := advantage_ctrCpaGame_ctrModCounter_le (F n) hℓ hcost
    have h0' : (PRF.advantage (F n) (ctrReduction ctrModCounter ℓ false (A n)) : ℝ) ≤
        εPRF n K := by exact_mod_cast h₀
    have h1' : (PRF.advantage (F n) (ctrReduction ctrModCounter ℓ true (A n)) : ℝ) ≤
        εPRF n K := by exact_mod_cast h₁
    rw [← NNReal.coe_le_coe]
    simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_pow,
      NNReal.coe_natCast, NNReal.coe_ofNat]
    linarith
  · exact Game.advantage_le_one _ _

end TypedBlockModeConcrete

/-! ### Section 2: Word-Level `CTRWithinQueries` and Collision Decay -/

section WordLevelConcrete

/-- Query-count and request-length resource predicate for uniform word-level CTR adversaries:
at parameter `n`, `adversary n []` makes at most `r.1` requests, each of encoded length at most
`r.2`. -/
@[expose] def CTRWithinQueries (n : ℕ) (r : ℕ × ℕ) (adversary : OracleDistinguisher) : Prop :=
  (adversary n []).IsQueryBounded r.1 ∧
    (adversary n []).QueriesSatisfy fun request => request.2.length ≤ r.2

/-- Enlarging the query budget `r.1` or request-length cap `r.2` preserves `CTRWithinQueries`. -/
theorem ctrWithinQueries_mono {n : ℕ} {r₁ r₂ : ℕ × ℕ} {adversary : OracleDistinguisher}
    (h : CTRWithinQueries n r₁ adversary) (hQ : r₁.1 ≤ r₂.1) (hL : r₁.2 ≤ r₂.2) :
    CTRWithinQueries n r₂ adversary :=
  ⟨h.1.mono hQ, h.2.mono fun _ hlen => hlen.trans hL⟩

/-- Along any polynomially bounded query and request-length schedules `(Q, L)`, the CTR collision
error `2 * (Q n * L n) ^ 2 / 2 ^ n` is negligible. -/
theorem negligible_ctr_collision_of_poly {Q L : ℕ → ℕ}
    (_hQ : PolynomiallyBounded Q) (_hL : PolynomiallyBounded L) :
    Negligible fun n => 2 * ((Q n : ℝ≥0) * L n) ^ 2 / (2 : ℝ≥0) ^ n := by
  negligible

end WordLevelConcrete

/-! ### Section 3: Modular Counter Wrap-Around Attack (`ℓ, L > 2 ^ n`, Exact Advantage `1`) -/

section ModularWrapAroundAttack

/-- Modular counter wrap-around for word CTR: offset `2 ^ n` repeats offset `0`. -/
theorem ctrWordCounter_two_pow (n : ℕ) (iv : List Bool) :
    ctrWordCounter n iv (2 ^ n) = ctrWordCounter n iv 0 := by
  simp only [ctrWordCounter]
  rw [← BitString.lowBits_mod_two_pow n (BitString.lsbValue iv + 2 ^ n), Nat.add_mod_right,
    add_zero, BitString.lowBits_mod_two_pow]

/-- Modular counter wrap-around for typed CTR: `ctrModCounter iv (2 ^ n) = ctrModCounter iv 0`. -/
theorem ctrModCounter_two_pow (n : ℕ) (iv : BitString n) :
    ctrModCounter iv (2 ^ n) = ctrModCounter iv 0 := by
  simp [ctrModCounter, Nat.add_mod_right]

private theorem xor_replicate_true_ne {w : List Bool} (hw : 0 < w.length) :
    List.zipWith xor w (List.replicate w.length true) ≠ w := by
  cases w with
  | nil => simp at hw
  | cons b w =>
    intro h
    have hb : xor b true = b := by
      have := congrArg List.head? h
      simp [List.replicate_succ] at this
    cases b <;> simp at hb

/-- One-query typed block-mode distinguisher sending `2 ^ n + 1` blocks (`0^(2^n+1)` vs
`0^(2^n) ++ [allOnes]`) and checking whether ciphertext blocks `0` and `2 ^ n` coincide. -/
@[expose] def ctrTypedWrapAroundAdversary (n : ℕ) : BlockModeAdversary n := do
  let ans ← ProbOracleComp.query (spec := BlockModeSpec n)
    (List.replicate (2 ^ n + 1) (0 : BitString n),
      List.replicate (2 ^ n) (0 : BitString n) ++ [fun _ => true])
  return decide (ans.2.head? = ans.2.getLast?)

/-- `ctrTypedWrapAroundAdversary n` costs at most `2 ^ n + 1` blocks under
`blockModeCost (2 ^ n + 1)`. -/
theorem isCostBounded_ctrTypedWrapAroundAdversary (n : ℕ) :
    OracleComp.IsCostBounded (blockModeCost (2 ^ n + 1)) (ctrTypedWrapAroundAdversary n)
      (2 ^ n + 1) := by
  unfold ctrTypedWrapAroundAdversary
  exact ((OracleComp.IsCostBounded.query (Sum.inr _)).bind fun _ => .pure _ 0).mono
    (by simp [blockModeCost, blockModeBlocks])

private theorem ctrTypedWrapAround_eval {n : ℕ} {Key : Type} [Fintype Key] [Nonempty Key]
    (F : Key → BitString n → BitString n) (hn : 1 ≤ n) (b : Bool) :
    ctrCpaGame ctrModCounter F (2 ^ n + 1) b (ctrTypedWrapAroundAdversary n) = PMF.pure (!b) := by
  unfold ctrCpaGame blockModeCpaExperiment ctrTypedWrapAroundAdversary
  simp only [ProbComp.eval_bind, ProbOracleComp.run_bind, ProbOracleComp.run_query,
    ProbOracleComp.run_pure, blockModeOracle, blockModeSelect, ProbComp.eval_pure,
    List.length_replicate, List.length_append, List.length_singleton, le_refl, and_self,
    ↓reduceIte, PMF.bind_bind, PMF.pure_bind]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun k _ => ?_
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun iv _ => ?_
  have hne : (0 : BitString n) ≠ (fun _ => true) := fun h => by
    have := congrFun h ⟨0, hn⟩
    simp at this
  cases b
  · have hzipLen :
        (ctrEncryptBlocks (F k) ctrModCounter iv (List.replicate (2 ^ n + 1) 0)).length =
          2 ^ n + 1 := by simp
    have hhead :
        (ctrEncryptBlocks (F k) ctrModCounter iv (List.replicate (2 ^ n + 1) 0)).head? =
          some (F k (ctrModCounter iv 0)) := by
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by rw [hzipLen]; exact Nat.succ_pos _)]
      simp [ctrEncryptBlocks, ctrMaskBlocks]
    have hlast :
        (ctrEncryptBlocks (F k) ctrModCounter iv (List.replicate (2 ^ n + 1) 0)).getLast? =
          some (F k (ctrModCounter iv (2 ^ n))) := by
      rw [List.getLast?_eq_getElem?, hzipLen, Nat.add_sub_cancel,
        List.getElem?_eq_getElem (by rw [hzipLen]; exact Nat.lt_succ_self _)]
      simp [ctrEncryptBlocks, ctrMaskBlocks]
    simp [hhead, hlast, ctrModCounter_two_pow]
  · have hzipLen : (ctrEncryptBlocks (F k) ctrModCounter iv
        (List.replicate (2 ^ n) (0 : BitString n) ++ [fun _ => true])).length = 2 ^ n + 1 := by
      simp
    have hhead : (ctrEncryptBlocks (F k) ctrModCounter iv
        (List.replicate (2 ^ n) (0 : BitString n) ++ [fun _ => true])).head? =
        some (F k (ctrModCounter iv 0)) := by
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by rw [hzipLen]; exact Nat.succ_pos _)]
      have h0lt : 0 < (List.replicate (2 ^ n) (0 : BitString n)).length := by
        simp [Nat.two_pow_pos n]
      simp [ctrEncryptBlocks, ctrMaskBlocks, List.getElem_append_left h0lt]
    have hlast : (ctrEncryptBlocks (F k) ctrModCounter iv
        (List.replicate (2 ^ n) (0 : BitString n) ++ [fun _ => true])).getLast? =
        some (F k (ctrModCounter iv (2 ^ n)) + fun _ => true) := by
      rw [List.getLast?_eq_getElem?, hzipLen, Nat.add_sub_cancel,
        List.getElem?_eq_getElem (by rw [hzipLen]; exact Nat.lt_succ_self _)]
      simp [ctrEncryptBlocks, ctrMaskBlocks]
    simp [hhead, hlast, ctrModCounter_two_pow, hne.symm]

/-- **Sharpness of `ℓ ≤ 2 ^ n` in typed CTR:** for `1 ≤ n` and ANY function family `F` (including
a uniform random function), `ctrTypedWrapAroundAdversary n` achieves exact advantage `1` at cap
`ℓ = 2 ^ n + 1`. -/
theorem advantage_ctrCpaGame_ctrTypedWrapAroundAdversary_eq_one {n : ℕ} {Key : Type} [Fintype Key]
    [Nonempty Key] (F : Key → BitString n → BitString n) (hn : 1 ≤ n) :
    Game.advantage (ctrCpaGame ctrModCounter F (2 ^ n + 1) false (ctrTypedWrapAroundAdversary n))
        (ctrCpaGame ctrModCounter F (2 ^ n + 1) true (ctrTypedWrapAroundAdversary n)) = 1 := by
  rw [ctrTypedWrapAround_eval F hn false, ctrTypedWrapAround_eval F hn true, Bool.not_false,
    Bool.not_true, Game.advantage_pure_true_left]
  simp [Game.failProbability_eq, Game.succProbability]

/-- No `BlockModeWithinCost (2 ^ n + 1)` concrete bound strictly below `1` can hold for
`ctrModCounter` at `n ≥ 1`, regardless of `Key` and `F`. -/
theorem not_ctrCpaGame_ctrModCounter_indistinguishableWithin_of_wrapAround {Key : ℕ → Type}
    [∀ m, Fintype (Key m)] [∀ m, Nonempty (Key m)] (F : ∀ m, Key m → BitString m → BitString m)
    {n : ℕ} (hn : 1 ≤ n) {ε : ℕ → ℕ → ℝ≥0} (hlt : ε n (2 ^ n + 1) < 1) :
    ¬ Game.IndistinguishableWithin
        (fun (A : ∀ m, BlockModeAdversary m) m =>
          ctrCpaGame ctrModCounter (F m) (2 ^ n + 1) false (A m))
        (fun (A : ∀ m, BlockModeAdversary m) m =>
          ctrCpaGame ctrModCounter (F m) (2 ^ n + 1) true (A m))
        (BlockModeWithinCost (2 ^ n + 1)) ε := by
  refine Game.IndistinguishableWithin.not_of_lt n (2 ^ n + 1) ctrTypedWrapAroundAdversary
    (isCostBounded_ctrTypedWrapAroundAdversary n) ?_
  simpa only [advantage_ctrCpaGame_ctrTypedWrapAroundAdversary_eq_one (F n) hn] using hlt

/-- One-query word-level wrap-around distinguisher for `ctrWordEncrypt`: requests
`m₀ = 0^((2 ^ n + 1) * n)` vs `m₁ = 0^(2 ^ n * n) ++ 1^n` and checks whether ciphertext block `0`
equals ciphertext block `2 ^ n`. -/
@[expose] def ctrWrapAroundAdversary : OracleDistinguisher :=
  fun n _ =>
    let m0 := List.replicate ((2 ^ n + 1) * n) false
    let m1 := List.replicate (2 ^ n * n) false ++ List.replicate n true
    (fun reply =>
        (reply.drop n).take n == (reply.drop ((2 ^ n + 1) * n)).take n) <$>
      (List.take ((2 ^ n + 2) * n) <$>
        ProbOracleComp.query ((), encProd encBits encBits (m0, m1)))

/-- `ctrWrapAroundAdversary` makes at most `1` CPA oracle query. -/
theorem isQueryBounded_ctrWrapAroundAdversary (n : ℕ) (aux : List Bool) :
    (ctrWrapAroundAdversary n aux).IsQueryBounded 1 := by
  simp only [ctrWrapAroundAdversary, OracleComp.isCostBounded_map_iff]
  exact ProbOracleComp.IsQueryBounded.query _

/-- Encoded query length bound for `ctrWrapAroundAdversary`. -/
theorem queriesSatisfy_ctrWrapAroundAdversary (n : ℕ) (aux : List Bool) :
    (ctrWrapAroundAdversary n aux).QueriesSatisfy fun request =>
      request.2.length ≤ 3 * ((2 ^ n + 1) * n) + 1 := by
  simp only [ctrWrapAroundAdversary, OracleComp.queriesSatisfy_map_iff]
  refine ProbOracleComp.QueriesSatisfy.query ?_
  simp only [encProd_apply, encBits_apply, List.length_append, length_delimit,
    List.length_replicate, Nat.succ_mul]
  omega

private theorem ctrWrapAround_slice_eq {n : ℕ} {iv xs : List Bool} (hivLen : iv.length = n) :
    ((iv ++ xs).take ((2 ^ n + 2) * n)).drop n = xs.take ((2 ^ n + 1) * n) ∧
      ((iv ++ xs).take ((2 ^ n + 2) * n)).drop ((2 ^ n + 1) * n) =
        (xs.drop (2 ^ n * n)).take n := by
  have hle1 : n ≤ (2 ^ n + 2) * n := Nat.le_mul_of_pos_left n (Nat.succ_pos _)
  have hle2 : n ≤ (2 ^ n + 1) * n := Nat.le_mul_of_pos_left n (Nat.succ_pos _)
  have htake : (iv ++ xs).take ((2 ^ n + 2) * n) = iv ++ xs.take ((2 ^ n + 1) * n) := by
    rw [List.take_append, List.take_of_length_le (by rw [hivLen]; exact hle1), hivLen,
      show (2 ^ n + 2) * n - n = (2 ^ n + 1) * n by rw [Nat.add_mul, Nat.add_mul, one_mul]; omega]
  refine ⟨?_, ?_⟩
  · rw [htake, List.drop_append, List.drop_eq_nil_of_le hivLen.le, List.nil_append, hivLen,
      Nat.sub_self, List.drop_zero]
  · rw [htake, List.drop_append, List.drop_eq_nil_of_le (by rw [hivLen]; exact hle2),
      List.nil_append, hivLen,
      show (2 ^ n + 1) * n - n = 2 ^ n * n by rw [Nat.add_mul, one_mul]; omega,
      List.drop_take, show (2 ^ n + 1) * n - 2 ^ n * n = n by rw [Nat.add_mul, one_mul]; omega]

private theorem ctrWrapAround_reply_decide
    {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {n : ℕ} (hn : 1 ≤ n) {k iv : List Bool} (hkLen : k.length = n) (hivLen : iv.length = n)
    (bit : Bool) :
    let m := if bit then List.replicate (2 ^ n * n) false ++ List.replicate n true
      else List.replicate ((2 ^ n + 1) * n) false
    let reply := (iv ++ List.zipWith xor (ctrWordKeystream family n k iv (m.length / n)) m).take
      ((2 ^ n + 2) * n)
    ((reply.drop n).take n == (reply.drop ((2 ^ n + 1) * n)).take n) = !bit := by
  intro m reply
  have hle2 : n ≤ (2 ^ n + 1) * n := Nat.le_mul_of_pos_left n (Nat.succ_pos _)
  have hmLen : m.length = (2 ^ n + 1) * n := by
    cases bit <;> simp [m]; ring
  have hdiv : m.length / n = 2 ^ n + 1 := by rw [hmLen, Nat.mul_div_left _ hn]
  have hf0 : (family k (ctrWordCounter n iv 0)).length = n :=
    (hlen k _ ((length_ctrWordCounter n iv 0).trans hkLen.symm)).trans hkLen
  have hf2 : (family k (ctrWordCounter n iv (2 ^ n))).length = n :=
    (hlen k _ ((length_ctrWordCounter n iv (2 ^ n)).trans hkLen.symm)).trans hkLen
  have hks0 : (ctrWordKeystream family n k iv (2 ^ n + 1)).take n =
      family k (ctrWordCounter n iv 0) := by
    rw [ctrWordKeystream, show 2 ^ n + 1 = 1 + 2 ^ n by omega, List.range_add,
      List.flatMap_append, List.range_one, List.flatMap_singleton,
      List.take_append_of_le_length hf0.symm.le, List.take_of_length_le hf0.le]
  have hpre : ((List.range (2 ^ n)).flatMap fun j => family k (ctrWordCounter n iv j)).length =
      2 ^ n * n := by
    simpa [ctrWordKeystream] using length_ctrWordKeystream hlen hkLen iv (2 ^ n)
  have hks2 : (ctrWordKeystream family n k iv (2 ^ n + 1)).drop (2 ^ n * n) =
      family k (ctrWordCounter n iv (2 ^ n)) := by
    rw [ctrWordKeystream, List.range_succ, List.flatMap_append, List.drop_append,
      List.drop_eq_nil_of_le hpre.le, List.nil_append, hpre, Nat.sub_self, List.drop_zero,
      List.flatMap_singleton]
  have hrepF : List.replicate n false =
      List.replicate (family k (ctrWordCounter n iv 0)).length false := by rw [hf0]
  have hleft : ((List.zipWith xor (ctrWordKeystream family n k iv (2 ^ n + 1)) m).take
      ((2 ^ n + 1) * n)).take n = family k (ctrWordCounter n iv 0) := by
    rw [List.take_take, Nat.min_eq_left hle2, List.take_zipWith, hks0]
    cases bit
    · simp only [m, Bool.false_eq_true, ↓reduceIte, List.take_replicate, Nat.min_eq_left hle2]
      rw [hrepF, BitString.zipWith_xor_replicate_false_right]
    · have h2p : n ≤ (List.replicate (2 ^ n * n) false).length := by
        simpa using Nat.le_mul_of_pos_left n (Nat.two_pow_pos n)
      simp only [m, ↓reduceIte, List.take_append_of_le_length h2p, List.take_replicate,
        Nat.min_eq_left (Nat.le_mul_of_pos_left n (Nat.two_pow_pos n))]
      rw [hrepF, BitString.zipWith_xor_replicate_false_right]
  have hright : ((List.zipWith xor (ctrWordKeystream family n k iv (2 ^ n + 1)) m).drop
      (2 ^ n * n)).take n =
      List.zipWith xor (family k (ctrWordCounter n iv (2 ^ n))) (List.replicate n bit) := by
    rw [List.drop_zipWith, List.take_zipWith, hks2, List.take_of_length_le hf2.le]
    cases bit
    · simp [m, List.drop_replicate,
        show (2 ^ n + 1) * n - 2 ^ n * n = n by rw [Nat.add_mul, one_mul]; omega,
        List.take_replicate]
    · simp [m]
  dsimp only [reply]
  rw [hdiv, (ctrWrapAround_slice_eq hivLen).1, (ctrWrapAround_slice_eq hivLen).2,
    hleft, hright, ctrWordCounter_two_pow]
  cases bit
  · rw [hrepF, BitString.zipWith_xor_replicate_false_right, List.take_of_length_le hf0.le]
    simp
  · have hzipLen : (List.zipWith xor (family k (ctrWordCounter n iv 0))
        (List.replicate n true)).length = n := by simp [hf0]
    have hrepT : List.replicate n true =
        List.replicate (family k (ctrWordCounter n iv 0)).length true := by rw [hf0]
    rw [List.take_of_length_le hzipLen.le, hrepT]
    simp only [Bool.not_true, beq_eq_false_iff_ne]
    exact (xor_replicate_true_ne (hf0.symm ▸ hn)).symm

private theorem eval_ctrWrapAroundAdversary_eq
    {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {n : ℕ} (hn : 1 ≤ n) (bit : Bool) :
    ProbComp.eval (symmetricCPAGameOn blockPairValid BitString.sampleList
        (ctrWordEncrypt family) ctrWrapAroundAdversary bit n) = PMF.pure (!bit) := by
  unfold symmetricCPAGameOn ctrWrapAroundAdversary symmetricCPAReplyOn
  simp only [ProbComp.eval_bind, ProbOracleComp.run_map, ProbOracleComp.run_query,
    BitString.eval_sampleList, encProd_apply, encBits_apply, undelimit_delimit_append,
    dropDelimited_delimit_append]
  have hm0 : (List.replicate ((2 ^ n + 1) * n) false).length = (2 ^ n + 1) * n := by simp
  have hm1 : (List.replicate (2 ^ n * n) false ++ List.replicate n true).length =
      (2 ^ n + 1) * n := by simp; ring
  have hvalid : blockPairValid n (List.replicate ((2 ^ n + 1) * n) false)
      (List.replicate (2 ^ n * n) false ++ List.replicate n true) = true := by
    simp [blockPairValid, hm0, hm1]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun k hk => ?_
  have hkLen : k.length = n := BitString.length_of_mem_support_uniformList hk
  simp only [hvalid, ↓reduceIte, ctrWordEncrypt, ivStreamEncrypt, ivModeEncrypt,
    ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, BitString.eval_sampleList,
    PMF.map_bind, PMF.pure_map]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun iv hiv => ?_
  have hivLen : iv.length = n := BitString.length_of_mem_support_uniformList hiv
  simp only [ctrWrapAround_reply_decide hlen hn hkLen hivLen bit]

/-- **Sharpness of `L ≤ 2 ^ n` blocks in `ctrWordEncrypt`:** for `1 ≤ n` (`2 ^ n + 1` blocks,
encoded request length `3 * ((2 ^ n + 1) * n) + 1`) and ANY length-preserving function `family`,
the 1-query distinguisher `ctrWrapAroundAdversary` achieves exact CPA advantage `1`. -/
theorem advantage_ctrWordCPAGame_ctrWrapAroundAdversary_eq_one
    {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {n : ℕ} (hn : 1 ≤ n) :
    Game.advantage
      (ProbComp.eval (symmetricCPAGameOn blockPairValid BitString.sampleList
        (ctrWordEncrypt family) ctrWrapAroundAdversary false n))
      (ProbComp.eval (symmetricCPAGameOn blockPairValid BitString.sampleList
        (ctrWordEncrypt family) ctrWrapAroundAdversary true n)) = 1 := by
  rw [eval_ctrWrapAroundAdversary_eq hlen hn false, eval_ctrWrapAroundAdversary_eq hlen hn true,
    Bool.not_false, Bool.not_true, Game.advantage_pure_true_left]
  simp [Game.failProbability_eq, Game.succProbability]

/-- No `CTRWithinQueries` concrete bound strictly below `1` can hold when `L` admits `2 ^ n + 1`
blocks (`3 * ((2 ^ n + 1) * n) + 1 ≤ L`), for any length-preserving `family`. -/
theorem not_ctrWordEncrypt_indistinguishableWithin_of_wrapAround
    {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {n Q L : ℕ} (hn : 1 ≤ n) (hQ : 1 ≤ Q) (hL : 3 * ((2 ^ n + 1) * n) + 1 ≤ L)
    {ε : ℕ → ℕ × ℕ → ℝ≥0} (hlt : ε n (Q, L) < 1) :
    ¬ Game.IndistinguishableWithin
        (fun adv m => ProbComp.eval (symmetricCPAGameOn blockPairValid BitString.sampleList
          (ctrWordEncrypt family) adv false m))
        (fun adv m => ProbComp.eval (symmetricCPAGameOn blockPairValid BitString.sampleList
          (ctrWordEncrypt family) adv true m))
        CTRWithinQueries ε := by
  refine Game.IndistinguishableWithin.not_of_lt n (Q, L) ctrWrapAroundAdversary
    (ctrWithinQueries_mono (r₁ := (1, 3 * ((2 ^ n + 1) * n) + 1))
      ⟨isQueryBounded_ctrWrapAroundAdversary n [], queriesSatisfy_ctrWrapAroundAdversary n []⟩
      hQ hL) ?_
  simpa only [advantage_ctrWordCPAGame_ctrWrapAroundAdversary_eq_one hlen hn] using hlt

end ModularWrapAroundAttack

/-! ### Section 4: Two-Query IV-Collision Tightness (`2⁻ⁿ` Lower Bound Against Any Function) -/

section TwoQueryIVCollision

private theorem pmf_uniform_eq_inv_two_pow {n : ℕ} {α : Type*} [Fintype α] [Nonempty α]
    [DecidableEq α] (hcard : Fintype.card α = 2 ^ n) :
    ((PMF.uniformOfFintype α).bind fun x =>
        (PMF.uniformOfFintype α).bind fun y => PMF.pure (decide (x = y))) true =
      ((2 : ℝ≥0∞) ^ n)⁻¹ := by
  rw [PMF.bind_apply, tsum_fintype]
  have hterm : ∀ x : α,
      (PMF.uniformOfFintype α x *
        ((PMF.uniformOfFintype α).bind fun y => PMF.pure (decide (x = y))) true) =
        ((Fintype.card α : ℝ≥0∞))⁻¹ * ((Fintype.card α : ℝ≥0∞))⁻¹ := fun x => by
    rw [PMF.uniformOfFintype_apply, PMF.bind_apply, tsum_eq_single x]
    · simp [PMF.uniformOfFintype_apply]
    · intro y hy
      simp [hy.symm]
  simp only [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, Nat.cast_pow,
    Nat.cast_ofNat]
  have hpos : ((2 : ℝ≥0∞) ^ n) ≠ 0 := by positivity
  have htop : ((2 : ℝ≥0∞) ^ n) ≠ ⊤ := by simp
  rw [← mul_assoc, ENNReal.mul_inv_cancel hpos htop, one_mul]

private theorem pmf_bind_const_on_support {α : Type*} (μ : PMF α) (f : α → PMF Bool) (c : ℝ≥0∞)
    (h : ∀ x ∈ μ.support, f x true = c) : (μ.bind f) true = c := by
  rw [PMF.bind_apply]
  have hcongr : ∀ x, μ x * f x true = μ x * c := fun x => by
    by_cases hx : x ∈ μ.support
    · rw [h x hx]
    · rw [(PMF.apply_eq_zero_iff _ _).mpr hx, zero_mul, zero_mul]
  simp_rw [hcongr, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

private theorem pmf_uniformList_eq_inv_two_pow (n : ℕ) :
    ((BitString.uniformList n).bind fun x =>
        (BitString.uniformList n).bind fun y => PMF.pure (decide (x = y))) true =
      ((2 : ℝ≥0∞) ^ n)⁻¹ := by
  refine pmf_bind_const_on_support _ _ _ fun x hx => ?_
  have hxLen := BitString.length_of_mem_support_uniformList hx
  rw [PMF.bind_apply, tsum_eq_single x]
  · simp [BitString.uniformList_apply, hxLen]
  · intro y hy
    simp [hy.symm]

/-- Two-query typed block-mode distinguisher sending `([0], [allOnes])` then `([0], [0])`, and
checking whether the two replies coincide. -/
@[expose] def ctrTypedTwoQueryCollisionAdversary (n : ℕ) : BlockModeAdversary n := do
  let ans₁ ← ProbOracleComp.query (spec := BlockModeSpec n) ([0], [fun _ => true])
  let ans₂ ← ProbOracleComp.query (spec := BlockModeSpec n) ([0], [0])
  return decide (ans₁ = ans₂)

/-- `ctrTypedTwoQueryCollisionAdversary n` costs at most `2` blocks under `blockModeCost 1`. -/
theorem isCostBounded_ctrTypedTwoQueryCollisionAdversary (n : ℕ) :
    OracleComp.IsCostBounded (blockModeCost 1) (ctrTypedTwoQueryCollisionAdversary n) 2 := by
  unfold ctrTypedTwoQueryCollisionAdversary
  exact ((OracleComp.IsCostBounded.query (Sum.inr _)).bind fun _ =>
    (OracleComp.IsCostBounded.query (Sum.inr _)).bind fun _ => .pure _ 0).mono
    (by simp [blockModeCost, blockModeBlocks])

private theorem ctrTypedTwoQuery_eval_false {n : ℕ} {Key : Type} [Fintype Key] [Nonempty Key]
    (F : Key → BitString n → BitString n) :
    ctrCpaGame ctrModCounter F 1 false (ctrTypedTwoQueryCollisionAdversary n) true =
      ((2 : ℝ≥0∞) ^ n)⁻¹ := by
  unfold ctrCpaGame blockModeCpaExperiment ctrTypedTwoQueryCollisionAdversary
  simp only [ProbComp.eval_bind, ProbOracleComp.run_bind, ProbOracleComp.run_query,
    ProbOracleComp.run_pure, blockModeOracle, blockModeSelect, ProbComp.eval_pure,
    List.length_singleton, le_refl, and_self, ↓reduceIte, PMF.bind_bind, PMF.pure_bind,
    ProbComp.eval_uniform]
  have hinner : ∀ k : Key,
      ((PMF.uniformOfFintype (BitString n)).bind fun iv₁ =>
        (PMF.uniformOfFintype (BitString n)).bind fun iv₂ =>
          PMF.pure (decide (
            (iv₁, ctrEncryptBlocks (F k) ctrModCounter iv₁ [0]) =
              (iv₂, ctrEncryptBlocks (F k) ctrModCounter iv₂ [0])))) true =
        ((2 : ℝ≥0∞) ^ n)⁻¹ := fun k => by
    have hdec : ∀ iv₁ iv₂ : BitString n,
        decide ((iv₁, ctrEncryptBlocks (F k) ctrModCounter iv₁ [0]) =
          (iv₂, ctrEncryptBlocks (F k) ctrModCounter iv₂ [0])) = decide (iv₁ = iv₂) := by
      intro iv₁ iv₂
      by_cases h : iv₁ = iv₂
      · subst h; simp
      · simp [h]
    simp only [hdec]
    exact pmf_uniform_eq_inv_two_pow (show Fintype.card (BitString n) = 2 ^ n by simp)
  exact Probability.PMF.bind_apply_of_forall _ hinner

private theorem ctrTypedTwoQuery_eval_true {n : ℕ} {Key : Type} [Fintype Key] [Nonempty Key]
    (F : Key → BitString n → BitString n) (hn : 1 ≤ n) :
    ctrCpaGame ctrModCounter F 1 true (ctrTypedTwoQueryCollisionAdversary n) = PMF.pure false := by
  unfold ctrCpaGame blockModeCpaExperiment ctrTypedTwoQueryCollisionAdversary
  simp only [ProbComp.eval_bind, ProbOracleComp.run_bind, ProbOracleComp.run_query,
    ProbOracleComp.run_pure, blockModeOracle, blockModeSelect, ProbComp.eval_pure,
    List.length_singleton, le_refl, and_self, ↓reduceIte, PMF.bind_bind, PMF.pure_bind]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun k _ => ?_
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun iv₁ _ => ?_
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun iv₂ _ => ?_
  by_cases h : iv₁ = iv₂
  · subst h
    have hne : (fun _ : Fin n => true) ≠ (0 : BitString n) := fun heq => by
      have := congrFun heq ⟨0, hn⟩
      simp at this
    simp [ctrEncryptBlocks, ctrMaskBlocks, hne]
  · simp [h]

/-- **Two-query IV-collision tightness in typed CTR:** for `1 ≤ n` and ANY key space / function
family `F` (even an ideal uniform random function), `ctrTypedTwoQueryCollisionAdversary n` achieves
exact advantage `((2 : ℝ≥0) ^ n)⁻¹` using only `K = 2` single-block queries. -/
theorem advantage_ctrCpaGame_ctrTwoQueryCollisionAdversary_eq {n : ℕ} {Key : Type} [Fintype Key]
    [Nonempty Key] (F : Key → BitString n → BitString n) (hn : 1 ≤ n) :
    Game.advantage
      (ctrCpaGame ctrModCounter F 1 false (ctrTypedTwoQueryCollisionAdversary n))
      (ctrCpaGame ctrModCounter F 1 true (ctrTypedTwoQueryCollisionAdversary n)) =
      ((2 : ℝ≥0) ^ n)⁻¹ := by
  rw [ctrTypedTwoQuery_eval_true F hn, Game.advantage_pure_false, Game.succProbability,
    ctrTypedTwoQuery_eval_false F]
  ennreal_to_nnreal

/-- No `BlockModeWithinCost 1` concrete bound strictly below `((2 : ℝ≥0) ^ n)⁻¹` can hold at
`(n, 2)` for `1 ≤ n`, regardless of `F`. -/
theorem not_ctrCpaGame_ctrModCounter_indistinguishableWithin_of_collision {Key : ℕ → Type}
    [∀ m, Fintype (Key m)] [∀ m, Nonempty (Key m)] (F : ∀ m, Key m → BitString m → BitString m)
    {n : ℕ} (hn : 1 ≤ n) {ε : ℕ → ℕ → ℝ≥0} (hlt : ε n 2 < ((2 : ℝ≥0) ^ n)⁻¹) :
    ¬ Game.IndistinguishableWithin
        (fun (A : ∀ m, BlockModeAdversary m) m =>
          ctrCpaGame ctrModCounter (F m) 1 false (A m))
        (fun (A : ∀ m, BlockModeAdversary m) m =>
          ctrCpaGame ctrModCounter (F m) 1 true (A m))
        (BlockModeWithinCost 1) ε := by
  refine Game.IndistinguishableWithin.not_of_lt n 2 ctrTypedTwoQueryCollisionAdversary
    (isCostBounded_ctrTypedTwoQueryCollisionAdversary n) ?_
  simpa only [advantage_ctrCpaGame_ctrTwoQueryCollisionAdversary_eq (F n) hn] using hlt

/-- Uniform strict oracle-PPT two-query IV-collision distinguisher for `ctrWordEncrypt`: queries
`(0^n, 1^n)` and `(0^n, 0^n)` and checks whether the two ciphertexts coincide. -/
@[expose] def ctrTwoQueryCollisionAdversary : OracleDistinguisher :=
  fun n _ => do
    let r₁ ← List.take (2 * n) <$>
      ProbOracleComp.query ((), encProd encBits encBits
        (List.replicate n false, List.replicate n true))
    let r₂ ← List.take (2 * n) <$>
      ProbOracleComp.query ((), encProd encBits encBits
        (List.replicate n false, List.replicate n false))
    return decide (r₁ = r₂)

/-- `ctrTwoQueryCollisionAdversary` is uniformly strict oracle PPT. -/
theorem isOraclePPT_ctrTwoQueryCollisionAdversary :
    IsOraclePPT encBool ctrTwoQueryCollisionAdversary := by
  unfold ctrTwoQueryCollisionAdversary
  ppt

/-- `ctrTwoQueryCollisionAdversary` makes at most `2` CPA oracle queries. -/
theorem isQueryBounded_ctrTwoQueryCollisionAdversary (n : ℕ) (aux : List Bool) :
    (ctrTwoQueryCollisionAdversary n aux).IsQueryBounded 2 := by
  unfold ctrTwoQueryCollisionAdversary
  refine ProbOracleComp.isCostBounded_query_map_bind fun _ => ?_
  exact ProbOracleComp.isCostBounded_query_map_bind fun _ => .pure _ 0

/-- Every request of `ctrTwoQueryCollisionAdversary` has encoded length at most `3 * n + 1`. -/
theorem queriesSatisfy_ctrTwoQueryCollisionAdversary (n : ℕ) (aux : List Bool) :
    (ctrTwoQueryCollisionAdversary n aux).QueriesSatisfy fun request =>
      request.2.length ≤ 3 * n + 1 := by
  unfold ctrTwoQueryCollisionAdversary
  refine OracleComp.QueriesSatisfy.bind
    ((OracleComp.queriesSatisfy_map_iff _ _).mpr (ProbOracleComp.QueriesSatisfy.query ?_))
    fun _ => OracleComp.QueriesSatisfy.bind
      ((OracleComp.queriesSatisfy_map_iff _ _).mpr (ProbOracleComp.QueriesSatisfy.query ?_))
      fun _ => .pure _
  all_goals
    simp only [encProd_apply, encBits_apply, List.length_append, length_delimit,
      List.length_replicate]
    omega

private theorem ctrWord_oneBlock_take {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {n : ℕ} {k iv : List Bool} (hk : k.length = n) (hiv : iv.length = n) (b : Bool) :
    (iv ++ List.zipWith xor
      (ctrWordKeystream family n k iv ((List.replicate n b).length / n))
      (List.replicate n b)).take (2 * n) =
      iv ++ List.zipWith xor (family k (ctrWordCounter n iv 0)) (List.replicate n b) := by
  have hks : ctrWordKeystream family n k iv ((List.replicate n b).length / n) =
      if n = 0 then [] else family k (ctrWordCounter n iv 0) := by
    cases n with
    | zero => simp [ctrWordKeystream]
    | succ m =>
      rw [List.length_replicate, Nat.div_self (Nat.succ_pos m)]
      simp [ctrWordKeystream]
  have hdivLe : (List.replicate n b).length / n * n ≤ n := by
    rw [List.length_replicate]
    exact Nat.div_mul_le_self n n
  have hlenOut : (iv ++ List.zipWith xor
      (ctrWordKeystream family n k iv ((List.replicate n b).length / n))
      (List.replicate n b)).length ≤ 2 * n := by
    rw [List.length_append, hiv, List.length_zipWith, length_ctrWordKeystream hlen hk]
    omega
  rw [List.take_of_length_le hlenOut, hks]
  cases n <;> simp

private theorem eval_ctrTwoQuery_false {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (n : ℕ) :
    ProbComp.eval (symmetricCPAGameOn blockPairValid BitString.sampleList
        (ctrWordEncrypt family) ctrTwoQueryCollisionAdversary false n) true =
      ((2 : ℝ≥0∞) ^ n)⁻¹ := by
  unfold symmetricCPAGameOn ctrTwoQueryCollisionAdversary symmetricCPAReplyOn
  simp only [ProbComp.eval_bind, ProbOracleComp.run_bind, ProbOracleComp.run_map,
    ProbOracleComp.run_query, ProbOracleComp.run_pure, BitString.eval_sampleList,
    encProd_apply, encBits_apply, undelimit_delimit_append, dropDelimited_delimit_append]
  have hvalid₁ : blockPairValid n (List.replicate n false) (List.replicate n true) = true := by
    simp [blockPairValid]
  have hvalid₂ : blockPairValid n (List.replicate n false) (List.replicate n false) = true := by
    simp [blockPairValid]
  simp only [hvalid₁, hvalid₂, Bool.false_eq_true, ↓reduceIte, ctrWordEncrypt, ivStreamEncrypt,
    ivModeEncrypt, ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure,
    BitString.eval_sampleList, PMF.map_bind, PMF.bind_bind, PMF.pure_bind, PMF.pure_map]
  refine pmf_bind_const_on_support _ _ _ fun k hk => ?_
  have hkLen := BitString.length_of_mem_support_uniformList hk
  have hstep₁ : ((BitString.uniformList n).bind fun iv₁ =>
      (BitString.uniformList n).bind fun iv₂ =>
        PMF.pure (decide (
          (iv₁ ++ List.zipWith xor
            (ctrWordKeystream family n k iv₁ ((List.replicate n false).length / n))
            (List.replicate n false)).take (2 * n) =
          (iv₂ ++ List.zipWith xor
            (ctrWordKeystream family n k iv₂ ((List.replicate n false).length / n))
            (List.replicate n false)).take (2 * n)))) =
      ((BitString.uniformList n).bind fun iv₁ =>
        (BitString.uniformList n).bind fun iv₂ => PMF.pure (decide (iv₁ = iv₂))) := by
    refine Probability.PMF.bind_congr_on_support _ _ _ fun iv₁ hiv₁ => ?_
    refine Probability.PMF.bind_congr_on_support _ _ _ fun iv₂ hiv₂ => ?_
    have hiv₁Len := BitString.length_of_mem_support_uniformList hiv₁
    have hiv₂Len := BitString.length_of_mem_support_uniformList hiv₂
    rw [ctrWord_oneBlock_take hlen hkLen hiv₁Len false,
      ctrWord_oneBlock_take hlen hkLen hiv₂Len false]
    by_cases h : iv₁ = iv₂
    · subst h; simp
    · have hne :
          iv₁ ++ List.zipWith xor (family k (ctrWordCounter n iv₁ 0)) (List.replicate n false) ≠
          iv₂ ++ List.zipWith xor (family k (ctrWordCounter n iv₂ 0)) (List.replicate n false) :=
        fun heq => h ((List.append_inj heq (hiv₁Len.trans hiv₂Len.symm)).1)
      simp [h, hne]
  rw [hstep₁, pmf_uniformList_eq_inv_two_pow n]

private theorem eval_ctrTwoQuery_true {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {n : ℕ} (hn : 1 ≤ n) :
    ProbComp.eval (symmetricCPAGameOn blockPairValid BitString.sampleList
        (ctrWordEncrypt family) ctrTwoQueryCollisionAdversary true n) = PMF.pure false := by
  unfold symmetricCPAGameOn ctrTwoQueryCollisionAdversary symmetricCPAReplyOn
  simp only [ProbComp.eval_bind, ProbOracleComp.run_bind, ProbOracleComp.run_map,
    ProbOracleComp.run_query, ProbOracleComp.run_pure, BitString.eval_sampleList,
    encProd_apply, encBits_apply, undelimit_delimit_append, dropDelimited_delimit_append]
  have hvalid₁ : blockPairValid n (List.replicate n false) (List.replicate n true) = true := by
    simp [blockPairValid]
  have hvalid₂ : blockPairValid n (List.replicate n false) (List.replicate n false) = true := by
    simp [blockPairValid]
  simp only [hvalid₁, hvalid₂, ↓reduceIte, ctrWordEncrypt, ivStreamEncrypt, ivModeEncrypt,
    ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, BitString.eval_sampleList,
    PMF.map_bind, PMF.bind_bind, PMF.pure_bind, PMF.pure_map]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun k hk => ?_
  have hkLen := BitString.length_of_mem_support_uniformList hk
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun iv₁ hiv₁ => ?_
  have hiv₁Len := BitString.length_of_mem_support_uniformList hiv₁
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun iv₂ hiv₂ => ?_
  have hiv₂Len := BitString.length_of_mem_support_uniformList hiv₂
  rw [ctrWord_oneBlock_take hlen hkLen hiv₁Len true,
    ctrWord_oneBlock_take hlen hkLen hiv₂Len false]
  have hne : iv₁ ++ List.zipWith xor (family k (ctrWordCounter n iv₁ 0)) (List.replicate n true) ≠
      iv₂ ++ List.zipWith xor (family k (ctrWordCounter n iv₂ 0)) (List.replicate n false) := by
    intro heq
    obtain ⟨hiv_eq, hbody_eq⟩ := List.append_inj heq (hiv₁Len.trans hiv₂Len.symm)
    subst hiv_eq
    have hfLen : (family k (ctrWordCounter n iv₁ 0)).length = n :=
      (hlen k _ ((length_ctrWordCounter n iv₁ 0).trans hkLen.symm)).trans hkLen
    have hrepF : List.replicate n false =
        List.replicate (family k (ctrWordCounter n iv₁ 0)).length false := by rw [hfLen]
    have hrepT : List.replicate n true =
        List.replicate (family k (ctrWordCounter n iv₁ 0)).length true := by rw [hfLen]
    rw [hrepF, hrepT, BitString.zipWith_xor_replicate_false_right] at hbody_eq
    exact xor_replicate_true_ne (hfLen.symm ▸ hn) hbody_eq
  simp [hne]

/-- **Two-query IV-collision tightness in `ctrWordEncrypt`:** for `1 ≤ n` and ANY length-preserving
function `family`, the uniform strict oracle-PPT 2-query distinguisher
`ctrTwoQueryCollisionAdversary` achieves exact CPA advantage `((2 : ℝ≥0) ^ n)⁻¹`. -/
theorem advantage_ctrWordCPAGame_ctrTwoQueryCollisionAdversary_eq
    {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {n : ℕ} (hn : 1 ≤ n) :
    Game.advantage
      (ProbComp.eval (symmetricCPAGameOn blockPairValid BitString.sampleList
        (ctrWordEncrypt family) ctrTwoQueryCollisionAdversary false n))
      (ProbComp.eval (symmetricCPAGameOn blockPairValid BitString.sampleList
        (ctrWordEncrypt family) ctrTwoQueryCollisionAdversary true n)) =
      ((2 : ℝ≥0) ^ n)⁻¹ := by
  rw [eval_ctrTwoQuery_true hlen hn, Game.advantage_pure_false, Game.succProbability,
    eval_ctrTwoQuery_false hlen n]
  ennreal_to_nnreal

/-- No `CTRWithinQueries` concrete bound strictly below `((2 : ℝ≥0) ^ n)⁻¹` can hold at
`(n, (Q, L))` when `2 ≤ Q`, `3 * n + 1 ≤ L`, and `1 ≤ n`, regardless of `family`. -/
theorem not_ctrWordEncrypt_indistinguishableWithin_of_twoQueryCollision
    {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {n Q L : ℕ} (hn : 1 ≤ n) (hQ : 2 ≤ Q) (hL : 3 * n + 1 ≤ L)
    {ε : ℕ → ℕ × ℕ → ℝ≥0} (hlt : ε n (Q, L) < ((2 : ℝ≥0) ^ n)⁻¹) :
    ¬ Game.IndistinguishableWithin
        (fun adv m => ProbComp.eval (symmetricCPAGameOn blockPairValid BitString.sampleList
          (ctrWordEncrypt family) adv false m))
        (fun adv m => ProbComp.eval (symmetricCPAGameOn blockPairValid BitString.sampleList
          (ctrWordEncrypt family) adv true m))
        CTRWithinQueries ε := by
  refine Game.IndistinguishableWithin.not_of_lt n (Q, L) ctrTwoQueryCollisionAdversary
    (ctrWithinQueries_mono (r₁ := (2, 3 * n + 1))
      ⟨isQueryBounded_ctrTwoQueryCollisionAdversary n [],
        queriesSatisfy_ctrTwoQueryCollisionAdversary n []⟩ hQ hL) ?_
  simpa only [advantage_ctrWordCPAGame_ctrTwoQueryCollisionAdversary_eq hlen hn] using hlt

end TwoQueryIVCollision

/-! ### Section 5: Non-PRF and Broken-Counter Necessary-Condition Refutations -/

section NecessaryConditionBreaks

/-- Degenerate all-zero keyed family (length-preserving, not pseudorandom). -/
@[expose] def ctrZeroKeystreamFamily (_ query : List Bool) : List Bool :=
  List.replicate query.length false

/-- `ctrZeroKeystreamFamily` preserves input length. -/
theorem length_ctrZeroKeystreamFamily (key query : List Bool)
    (h : query.length = key.length) : (ctrZeroKeystreamFamily key query).length = key.length := by
  simp [ctrZeroKeystreamFamily, h]

/-- One-query distinguisher sending `(0^n, 1^n)` and testing whether the first ciphertext block's
head bit is `false`. -/
@[expose] def ctrZeroBlockAdversary : OracleDistinguisher :=
  fun n _ =>
    (fun reply => (reply.drop n).head? == some false) <$>
      (List.take (2 * n) <$>
        ProbOracleComp.query ((), encProd encBits encBits
          (List.replicate n false, List.replicate n true)))

/-- `ctrZeroBlockAdversary` is uniformly strict oracle PPT. -/
theorem isOraclePPT_ctrZeroBlockAdversary : IsOraclePPT encBool ctrZeroBlockAdversary := by
  unfold ctrZeroBlockAdversary
  ppt

/-- `ctrZeroBlockAdversary` makes at most `1` CPA oracle query. -/
theorem isQueryBounded_ctrZeroBlockAdversary (n : ℕ) (aux : List Bool) :
    (ctrZeroBlockAdversary n aux).IsQueryBounded 1 := by
  simp only [ctrZeroBlockAdversary, OracleComp.isCostBounded_map_iff]
  exact ProbOracleComp.IsQueryBounded.query _

/-- Every request of `ctrZeroBlockAdversary` has encoded length at most `3 * n + 1`. -/
theorem queriesSatisfy_ctrZeroBlockAdversary (n : ℕ) (aux : List Bool) :
    (ctrZeroBlockAdversary n aux).QueriesSatisfy fun request => request.2.length ≤ 3 * n + 1 := by
  simp only [ctrZeroBlockAdversary, OracleComp.queriesSatisfy_map_iff]
  refine ProbOracleComp.QueriesSatisfy.query ?_
  simp only [encProd_apply, encBits_apply, List.length_append, length_delimit,
    List.length_replicate, Nat.succ_mul]
  omega

private theorem ctrWordKeystream_zeroFamily (n : ℕ) (k iv : List Bool) (blocks : ℕ) :
    ctrWordKeystream ctrZeroKeystreamFamily n k iv blocks = List.replicate (blocks * n) false := by
  induction blocks with
  | zero => simp [ctrWordKeystream]
  | succ blocks ih =>
    rw [ctrWordKeystream, List.range_succ, List.flatMap_append, ← ctrWordKeystream, ih]
    have hblk : ctrZeroKeystreamFamily k (ctrWordCounter n iv blocks) =
        List.replicate n false := by
      simp [ctrZeroKeystreamFamily, length_ctrWordCounter]
    rw [List.flatMap_singleton, hblk, ← List.replicate_add, Nat.succ_mul]

private theorem eval_ctrZeroBlockAdversary_eq {n : ℕ} (hn : 1 ≤ n) (bit : Bool) :
    ProbComp.eval (symmetricCPAGameOn blockPairValid BitString.sampleList
        (ctrWordEncrypt ctrZeroKeystreamFamily) ctrZeroBlockAdversary bit n) =
      PMF.pure (!bit) := by
  unfold symmetricCPAGameOn ctrZeroBlockAdversary symmetricCPAReplyOn
  simp only [ProbComp.eval_bind, ProbOracleComp.run_map, ProbOracleComp.run_query,
    BitString.eval_sampleList, encProd_apply, encBits_apply, undelimit_delimit_append,
    dropDelimited_delimit_append]
  have hvalid : blockPairValid n (List.replicate n false) (List.replicate n true) = true := by
    simp [blockPairValid]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun k _ => ?_
  simp only [hvalid, ↓reduceIte, ctrWordEncrypt, ivStreamEncrypt, ivModeEncrypt,
    ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, BitString.eval_sampleList,
    PMF.map_bind, PMF.pure_map]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun iv hiv => ?_
  have hivLen := BitString.length_of_mem_support_uniformList hiv
  have hdiv : (if bit then List.replicate n true else List.replicate n false).length / n = 1 := by
    cases bit <;> simp [Nat.div_self hn]
  have hzipLen : (List.zipWith xor (List.replicate n false)
      (if bit then List.replicate n true else List.replicate n false)).length = n := by
    cases bit <;> simp
  rw [hdiv, ctrWordKeystream_zeroFamily n k iv 1, one_mul,
    List.take_of_length_le (by rw [List.length_append, hivLen, hzipLen]; omega),
    List.drop_append, List.drop_eq_nil_of_le hivLen.le, List.nil_append, hivLen,
    Nat.sub_self, List.drop_zero]
  obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  subst hm
  cases bit
  · simp [List.replicate_succ]
  · simp [List.replicate_succ]

/-- Against `ctrZeroKeystreamFamily`, `ctrZeroBlockAdversary` achieves exact CPA advantage `1`
for every `1 ≤ n`. -/
theorem advantage_ctrWordCPAGame_ctrZeroBlockAdversary_eq_one {n : ℕ} (hn : 1 ≤ n) :
    Game.advantage
      (ProbComp.eval (symmetricCPAGameOn blockPairValid BitString.sampleList
        (ctrWordEncrypt ctrZeroKeystreamFamily) ctrZeroBlockAdversary false n))
      (ProbComp.eval (symmetricCPAGameOn blockPairValid BitString.sampleList
        (ctrWordEncrypt ctrZeroKeystreamFamily) ctrZeroBlockAdversary true n)) = 1 := by
  rw [eval_ctrZeroBlockAdversary_eq hn false, eval_ctrZeroBlockAdversary_eq hn true,
    Bool.not_false, Bool.not_true, Game.advantage_pure_true_left]
  simp [Game.failProbability_eq, Game.succProbability]

/-- Asymptotic necessity of pseudorandomness: `ctrWordEncrypt ctrZeroKeystreamFamily` is not
`SymmetricINDCPAOn`. -/
theorem not_symmetricINDCPAOn_ctrWordEncrypt_constZero :
    ¬ SymmetricINDCPAOn blockPairValid BitString.sampleList
        (ctrWordEncrypt ctrZeroKeystreamFamily) := by
  intro hind
  have hneg := hind ctrZeroBlockAdversary isOraclePPT_ctrZeroBlockAdversary
  have h1 : ∀ᶠ n in Filter.atTop,
      ((1 : ℝ≥0) : ℝ≥0) ≤ Game.advantage
        (ProbComp.eval (symmetricCPAGameOn blockPairValid BitString.sampleList
          (ctrWordEncrypt ctrZeroKeystreamFamily) ctrZeroBlockAdversary false n))
        (ProbComp.eval (symmetricCPAGameOn blockPairValid BitString.sampleList
          (ctrWordEncrypt ctrZeroKeystreamFamily) ctrZeroBlockAdversary true n)) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    rw [advantage_ctrWordCPAGame_ctrZeroBlockAdversary_eq_one hn]
  exact not_negligible_const one_ne_zero (negligible_of_eventually_le hneg h1)

/-- Concrete necessity of pseudorandomness: no `CTRWithinQueries` bound strictly below `1` can
hold for `ctrWordEncrypt ctrZeroKeystreamFamily` at `1 ≤ n`, `1 ≤ Q`, `3 * n + 1 ≤ L`. -/
theorem not_ctrWordEncrypt_indistinguishableWithin_of_zeroFamily {n Q L : ℕ} (hn : 1 ≤ n)
    (hQ : 1 ≤ Q) (hL : 3 * n + 1 ≤ L) {ε : ℕ → ℕ × ℕ → ℝ≥0} (hlt : ε n (Q, L) < 1) :
    ¬ Game.IndistinguishableWithin
        (fun adv m => ProbComp.eval (symmetricCPAGameOn blockPairValid BitString.sampleList
          (ctrWordEncrypt ctrZeroKeystreamFamily) adv false m))
        (fun adv m => ProbComp.eval (symmetricCPAGameOn blockPairValid BitString.sampleList
          (ctrWordEncrypt ctrZeroKeystreamFamily) adv true m))
        CTRWithinQueries ε := by
  refine Game.IndistinguishableWithin.not_of_lt n (Q, L) ctrZeroBlockAdversary
    (ctrWithinQueries_mono (r₁ := (1, 3 * n + 1))
      ⟨isQueryBounded_ctrZeroBlockAdversary n [], queriesSatisfy_ctrZeroBlockAdversary n []⟩
      hQ hL) ?_
  simpa only [advantage_ctrWordCPAGame_ctrZeroBlockAdversary_eq_one hn] using hlt

/-- Degenerate constant-zero counter schedule (violating intra-query distinctness and IV
injectivity). -/
@[expose] def ctrConstCounter {n : ℕ} : BitString n → ℕ → BitString n := fun _ _ => 0

/-- One-query `2`-block adversary testing equality of the two ciphertext blocks. -/
@[expose] def ctrRepeatBlockAdversary (n : ℕ) : BlockModeAdversary n := do
  let ans ← ProbOracleComp.query (spec := BlockModeSpec n)
    ([0, 0], [0, fun _ => true])
  return decide (ans.2.head? = ans.2.getLast?)

/-- `ctrRepeatBlockAdversary n` costs at most `2` blocks under `blockModeCost 2`. -/
theorem isCostBounded_ctrRepeatBlockAdversary (n : ℕ) :
    OracleComp.IsCostBounded (blockModeCost 2) (ctrRepeatBlockAdversary n) 2 := by
  unfold ctrRepeatBlockAdversary
  exact ((OracleComp.IsCostBounded.query (Sum.inr _)).bind fun _ => .pure _ 0).mono
    (by simp [blockModeCost, blockModeBlocks])

private theorem eval_ctrConstCounter_eq {n : ℕ} {Key : Type} [Fintype Key] [Nonempty Key]
    (F : Key → BitString n → BitString n) (hn : 1 ≤ n) (b : Bool) :
    ctrCpaGame ctrConstCounter F 2 b (ctrRepeatBlockAdversary n) = PMF.pure (!b) := by
  unfold ctrCpaGame blockModeCpaExperiment ctrRepeatBlockAdversary
  simp only [ProbComp.eval_bind, ProbOracleComp.run_bind, ProbOracleComp.run_query,
    ProbOracleComp.run_pure, blockModeOracle, blockModeSelect, ProbComp.eval_pure,
    List.length_cons, List.length_nil, le_refl, and_self, ↓reduceIte, PMF.bind_bind,
    PMF.pure_bind]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun k _ => ?_
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun iv _ => ?_
  have hne : (0 : BitString n) ≠ (fun _ => true) := fun h => by
    have := congrFun h ⟨0, hn⟩
    simp at this
  cases b <;> simp [ctrEncryptBlocks, ctrMaskBlocks, ctrConstCounter, hne.symm]

/-- **Necessity of counter distinctness/injectivity:** under `ctrConstCounter`, ANY keyed function
`F` (even an ideal random function) suffers exact CPA advantage `1` in a single `2`-block query. -/
theorem advantage_ctrCpaGame_ctrConstCounter_eq_one {n : ℕ} {Key : Type} [Fintype Key]
    [Nonempty Key] (F : Key → BitString n → BitString n) (hn : 1 ≤ n) :
    Game.advantage (ctrCpaGame ctrConstCounter F 2 false (ctrRepeatBlockAdversary n))
        (ctrCpaGame ctrConstCounter F 2 true (ctrRepeatBlockAdversary n)) = 1 := by
  rw [eval_ctrConstCounter_eq F hn false, eval_ctrConstCounter_eq F hn true, Bool.not_false,
    Bool.not_true, Game.advantage_pure_true_left]
  simp [Game.failProbability_eq, Game.succProbability]

end NecessaryConditionBreaks

end Cslib.Crypto
