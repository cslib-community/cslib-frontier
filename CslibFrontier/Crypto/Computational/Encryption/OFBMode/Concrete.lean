/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.OFBMode
public import CslibFrontier.Crypto.Computational.Encryption.OFBMode.Uniform
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformPi
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete Security, Sharpness, and Refutations for OFB Mode

Provides concrete security bounds, `< 1` parameter regimes, exact query-budget bounds on the
uniform reduction `ofbToPrfDistinguisher`, asymptotic recovery, and concrete attacks/sharpness
witnesses for both the typed block-level OFB experiment (`Cslib.Crypto.ofbCpaGame`) and the
uniform word-level OFB scheme (`Cslib.Crypto.ofbWordEncrypt`):

* **Typed block-level bounds and `< 1` regime:** `ofbBlockCollisionError` packages the chain
  collision term `2 * K * (K + ℓ) / 2 ^ n` in `ℝ≥0` (`ofbCpaGame_randomFunction_advantage_le`,
  `ofbCpaGame_advantage_le`), together with the strict non-trivial regime criterion
  `2 * K * (K + ℓ) < 2 ^ n` (`ofbCpaGame_randomFunction_advantage_lt_one`).
* **Block-level fixed-function break and random-function fixed-point witness:** every fixed
  block function `g : BitString n → BitString n` (`Unit`-keyed) is broken with exact advantage
  `1` (`advantage_ofbCpaGame_knownFunction_eq_one`), yielding a concrete PRF lower bound on `g`
  (`prf_advantage_knownFunction_ge`). Against a true uniform random function `f`, the `2`-block
  fixed-point distinguisher `ofbFixedPointAdversary n` achieves exact advantage `((2 : ℝ≥0) ^ n)⁻¹`
  whenever `1 ≤ n` and `2 ≤ ℓ` (`advantage_ofbCpaGame_randomFunction_fixedPoint_eq`), proving
  that the random-function collision loss term is genuinely non-zero.
* **Word-level query bounds, `Game.IndistinguishableWithin` transfer, and asymptotic recovery:**
  proves exact query bounds on `ofbKeystreamQueries` (`isQueryBounded_ofbKeystreamQueries`) and on
  `ofbToPrfDistinguisher` (`isQueryBounded_ofbToPrfDistinguisher`), defines the query-and-block
  budget predicate `OFBWithinQueries`, proves the unconditional query-bounded concrete transfer
  `ofbWord_indistinguishableWithin_queries` with error
  `2 * εPRF n (r.1 * r.2) + ofbWordCollisionError n r.1 r.2`, and recovers uniform strict
  oracle-PPT `SymmetricINDCPAOn` security (`symmetricINDCPAOn_of_ofbWithinQueries`,
  `symmetricINDCPAOn_ofbWordEncrypt_of_prfWithinQueries`).
* **Word-level concrete breaks (`= 1`):** explicit uniform strict oracle-PPT `1`-query attackers
  achieving exact advantage `1` against both the constant-zero family `ofbConstZeroFamily` (`1`
  block) and the XOR involution family `ofbXorWordFamily` (`2` blocks, canceling the key in the
  second chain step), refuting concrete bounds below `1` via
  `Game.IndistinguishableWithin.not_of_lt` as well as `SymmetricINDCPAOn`.

## Main definitions

* `Cslib.Crypto.ofbBlockCollisionError`: block-level OFB chain-collision term in `ℝ≥0`.
* `Cslib.Crypto.ofbKnownFunctionAdversary`, `Cslib.Crypto.ofbFixedPointAdversary`: block-level
  fixed-function (`= 1`) and random-function fixed-point (`= 2⁻ⁿ`) witnesses.
* `Cslib.Crypto.OFBWithinQueries`: concrete `(Q, B)` query-count and per-request block-count
  budget for word-level OFB CPA adversaries.
* `Cslib.Crypto.ofbWordCollisionError`: word-level OFB chain-collision term in `ℝ≥0`.
* `Cslib.Crypto.ofbConstZeroFamily`, `Cslib.Crypto.ofbWordSingleBlockAdversary`,
  `Cslib.Crypto.ofbXorWordFamily`, `Cslib.Crypto.ofbWordTwoBlockInvolutionAdversary`: explicit
  word-level concrete break witnesses.

## Main results

* `Cslib.Crypto.ofbCpaGame_randomFunction_advantage_le`,
  `Cslib.Crypto.ofbCpaGame_randomFunction_advantage_lt_one`,
  `Cslib.Crypto.ofbCpaGame_advantage_le`: block-level `ℝ≥0` concrete bounds and `< 1` regime.
* `Cslib.Crypto.advantage_ofbCpaGame_knownFunction_eq_one`,
  `Cslib.Crypto.prf_advantage_knownFunction_ge`,
  `Cslib.Crypto.advantage_ofbCpaGame_randomFunction_fixedPoint_eq`: block-level break and
  random-function fixed-point sharpness witness.
* `Cslib.Crypto.isQueryBounded_ofbKeystreamQueries`,
  `Cslib.Crypto.isQueryBounded_ofbToPrfDistinguisher`,
  `Cslib.Crypto.advantage_ofbWordCPAGame_blocks_le`,
  `Cslib.Crypto.ofbWord_indistinguishableWithin_queries`,
  `Cslib.Crypto.symmetricINDCPAOn_of_ofbWithinQueries`,
  `Cslib.Crypto.symmetricINDCPAOn_ofbWordEncrypt_of_prfWithinQueries`: word-level concrete
  query transfer and asymptotic recovery.
* `Cslib.Crypto.advantage_ofbWordCPAGame_constZero_eq_one`,
  `Cslib.Crypto.not_ofbWord_indistinguishableWithin_constZero`,
  `Cslib.Crypto.not_symmetricINDCPAOn_constZero`,
  `Cslib.Crypto.advantage_ofbWordCPAGame_xorWordFamily_eq_one`,
  `Cslib.Crypto.not_ofbWord_indistinguishableWithin_xorWordFamily`,
  `Cslib.Crypto.not_symmetricINDCPAOn_xorWordFamily`: word-level `= 1` refutations.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 5.3 (Attack Game 5.2, pp. 181–182), Section 5.4.2, and Exercise 5.15(b) (p. 212).
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

private theorem bitString_one_ne_zero {n : ℕ} (hn : 1 ≤ n) :
    (1 : BitString n) ≠ 0 := by
  intro h
  have h0 := congrFun h ⟨0, hn⟩
  simp at h0

private theorem bitString_add_one_ne_self {n : ℕ} (hn : 1 ≤ n) (x : BitString n) :
    x + 1 ≠ x := by
  intro h
  have h1 : (1 : BitString n) = 0 := by
    simpa [add_comm] using congrArg (· + x) h
  exact bitString_one_ne_zero hn h1

/-! ### Block-level concrete bounds and `< 1` regime -/

/-- Block-level OFB chain-collision upper bound `2 * K * (K + ℓ) / 2 ^ n` in `ℝ≥0` for total
query-block budget `K` and per-query block cap `ℓ`. -/
@[expose] noncomputable def ofbBlockCollisionError (n K ℓ : ℕ) : ℝ≥0 :=
  2 * ((K : ℝ≥0) * (K + ℓ)) / 2 ^ n

/-- Concrete `ℝ≥0` CPA advantage bound for block-level OFB mode with a uniform random function. -/
theorem ofbCpaGame_randomFunction_advantage_le {n : ℕ} (ℓ : ℕ)
    {adversary : BlockModeAdversary n} {K : ℕ}
    (h : OracleComp.IsCostBounded (blockModeCost ℓ) adversary K) :
    Game.advantage
        (ofbCpaGame (fun f : BitString n → BitString n => f) ℓ false adversary)
        (ofbCpaGame (fun f : BitString n → BitString n => f) ℓ true adversary) ≤
      ofbBlockCollisionError n K ℓ := by
  apply NNReal.coe_le_coe.mp
  have hle := advantage_ofbCpaGame_randomFunction_le ℓ h
  dsimp only [ofbBlockCollisionError]
  rw [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_pow,
    NNReal.coe_ofNat, NNReal.coe_natCast, NNReal.coe_natCast]
  simpa only [mul_div_assoc] using hle

/-- Non-trivial `< 1` regime criterion for block-level random-function OFB: whenever
`2 * K * (K + ℓ) < 2 ^ n`, every `K`-block adversary has advantage strictly below `1`. -/
theorem ofbCpaGame_randomFunction_advantage_lt_one {n : ℕ} (ℓ : ℕ)
    {adversary : BlockModeAdversary n} {K : ℕ}
    (h : OracleComp.IsCostBounded (blockModeCost ℓ) adversary K)
    (hlt : 2 * K * (K + ℓ) < 2 ^ n) :
    Game.advantage
        (ofbCpaGame (fun f : BitString n → BitString n => f) ℓ false adversary)
        (ofbCpaGame (fun f : BitString n → BitString n => f) ℓ true adversary) < 1 := by
  refine (ofbCpaGame_randomFunction_advantage_le ℓ h).trans_lt ?_
  have hden : (0 : ℝ≥0) < (2 : ℝ≥0) ^ n := by positivity
  rw [ofbBlockCollisionError, div_lt_one hden]
  exact_mod_cast (by simpa only [mul_assoc] using hlt)

/-- Concrete `ℝ≥0` keyed PRF bound for block-level OFB mode
(`PRF.advantage + ofbBlockCollisionError`). -/
theorem ofbCpaGame_advantage_le {n : ℕ} {Key : Type} [Fintype Key] [Nonempty Key]
    (F : Key → BitString n → BitString n) (ℓ : ℕ)
    {adversary : BlockModeAdversary n} {K : ℕ}
    (h : OracleComp.IsCostBounded (blockModeCost ℓ) adversary K) :
    Game.advantage (ofbCpaGame F ℓ false adversary) (ofbCpaGame F ℓ true adversary) ≤
      PRF.advantage F (ofbReduction ℓ false adversary) +
        PRF.advantage F (ofbReduction ℓ true adversary) +
        ofbBlockCollisionError n K ℓ := by
  apply NNReal.coe_le_coe.mp
  have hle := advantage_ofbCpaGame_le F ℓ h
  dsimp only [ofbBlockCollisionError]
  rw [NNReal.coe_add, NNReal.coe_add, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_mul,
    NNReal.coe_add, NNReal.coe_pow, NNReal.coe_ofNat, NNReal.coe_natCast, NNReal.coe_natCast]
  simpa only [mul_div_assoc] using hle

/-! ### Block-level fixed-function break (`= 1`) and random-function fixed-point witness -/

/-- One-query `1`-block distinguisher against OFB instantiated with a known block function `g`:
queries `([0], [1])`, gets `(iv, cs)`, and checks whether the first ciphertext block equals
`g iv + 1`. -/
@[expose] def ofbKnownFunctionAdversary {n : ℕ} (g : BitString n → BitString n) :
    BlockModeAdversary n := do
  let r ← ProbOracleComp.query (spec := BlockModeSpec n) ([0], [1])
  return decide (r.2.head? = some (g r.1 + 1))

/-- Whenever `1 ≤ ℓ`, `ofbKnownFunctionAdversary g` satisfies `IsCostBounded (blockModeCost ℓ) 1`.
-/
theorem isCostBounded_ofbKnownFunctionAdversary {n ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (g : BitString n → BitString n) :
    OracleComp.IsCostBounded (blockModeCost ℓ) (ofbKnownFunctionAdversary g) 1 := by
  unfold ofbKnownFunctionAdversary ProbOracleComp.query
  refine OracleComp.IsCostBounded.mono
    (OracleComp.IsCostBounded.bind (OracleComp.IsCostBounded.query (Sum.inr ([0], [1])))
      fun _ => OracleComp.IsCostBounded.pure _ 0) ?_
  simp [blockModeCost, blockModeBlocks, hℓ]

private theorem eval_ofbCpaGame_knownFunction {n ℓ : ℕ} (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ)
    (g : BitString n → BitString n) (b : Bool) :
    ofbCpaGame (fun _ : Unit => g) ℓ b (ofbKnownFunctionAdversary g) = PMF.pure b := by
  simp only [ofbCpaGame, blockModeCpaExperiment, ofbKnownFunctionAdversary,
    ProbComp.eval_bind, ProbComp.eval_uniform, PMF.bind_const, ProbOracleComp.run_bind,
    ProbOracleComp.run_query, blockModeOracle, ProbOracleComp.run_pure, blockModeSelect,
    List.length_singleton, hℓ, and_self, ↓reduceIte, ProbComp.eval_pure, PMF.bind_bind,
    PMF.pure_bind]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, ofbEncryptBlocks, ofbChain, List.length_singleton,
      List.zipWith_cons_cons, List.zipWith_nil_left, List.head?_cons, Option.some.injEq,
      add_zero]
    have hfn : (fun iv : BitString n => PMF.pure (decide (g iv = g iv + 1))) =
        fun _ => PMF.pure false := by
      funext iv
      simp [(bitString_add_one_ne_self hn (g iv)).symm]
    rw [hfn, PMF.bind_const]
  · simp [ofbEncryptBlocks, ofbChain, PMF.bind_const]

/-- **Exact `= 1` fixed-function break:** for every `1 ≤ n`, `1 ≤ ℓ`, and fixed `g`,
`ofbKnownFunctionAdversary g` breaks `ofbCpaGame (fun _ : Unit => g) ℓ` with advantage `1`. -/
theorem advantage_ofbCpaGame_knownFunction_eq_one {n ℓ : ℕ} (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ)
    (g : BitString n → BitString n) :
    Game.advantage
        (ofbCpaGame (fun _ : Unit => g) ℓ false (ofbKnownFunctionAdversary g))
        (ofbCpaGame (fun _ : Unit => g) ℓ true (ofbKnownFunctionAdversary g)) = 1 := by
  rw [eval_ofbCpaGame_knownFunction hn hℓ g false,
    eval_ofbCpaGame_knownFunction hn hℓ g true]
  exact Game.advantage_pure_of_ne (by decide)

/-- Combining `advantage_ofbCpaGame_knownFunction_eq_one` with `ofbCpaGame_advantage_le`
lower-bounds the summed PRF advantage of any fixed block function `g` by
`1 - ofbBlockCollisionError n 1 ℓ`. -/
theorem prf_advantage_knownFunction_ge {n ℓ : ℕ} (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ)
    (g : BitString n → BitString n) :
    1 - ofbBlockCollisionError n 1 ℓ ≤
      PRF.advantage (fun _ : Unit => g) (ofbReduction ℓ false (ofbKnownFunctionAdversary g)) +
        PRF.advantage (fun _ : Unit => g) (ofbReduction ℓ true (ofbKnownFunctionAdversary g)) := by
  have h1 := advantage_ofbCpaGame_knownFunction_eq_one hn hℓ g
  have h2 := ofbCpaGame_advantage_le (fun _ : Unit => g) ℓ
    (isCostBounded_ofbKnownFunctionAdversary hℓ g)
  rw [h1] at h2
  exact tsub_le_iff_right.mpr h2

/-- One-query `2`-block fixed-point distinguisher against random-function OFB: queries
`([0, 0], [0, 1])`, gets `(iv, [c₀, c₁])`, and checks whether `c₀ = iv` and `c₁ = iv`. Under
a random function `f`, this holds if and only if `f iv = iv` when `b = false` (probability `2⁻ⁿ`)
and never holds when `b = true` (`1 ≤ n`). -/
@[expose] def ofbFixedPointAdversary (n : ℕ) : BlockModeAdversary n := do
  let r ← ProbOracleComp.query (spec := BlockModeSpec n) ([0, 0], [0, 1])
  return match r.2 with
    | [c₀, c₁] => decide (c₀ = r.1 ∧ c₁ = r.1)
    | _ => false

/-- Whenever `2 ≤ ℓ`, `ofbFixedPointAdversary n` satisfies `IsCostBounded (blockModeCost ℓ) 2`. -/
theorem isCostBounded_ofbFixedPointAdversary {n ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    OracleComp.IsCostBounded (blockModeCost ℓ) (ofbFixedPointAdversary n) 2 := by
  unfold ofbFixedPointAdversary ProbOracleComp.query
  refine OracleComp.IsCostBounded.mono
    (OracleComp.IsCostBounded.bind (OracleComp.IsCostBounded.query (Sum.inr ([0, 0], [0, 1])))
      fun _ => OracleComp.IsCostBounded.pure _ 0) ?_
  simp [blockModeCost, blockModeBlocks, hℓ]

private theorem eval_ofbCpaGame_fixedPoint_true {n ℓ : ℕ} (hn : 1 ≤ n) (hℓ : 2 ≤ ℓ) :
    ofbCpaGame (fun f : BitString n → BitString n => f) ℓ true (ofbFixedPointAdversary n) =
      PMF.pure false := by
  simp only [ofbCpaGame, blockModeCpaExperiment, ofbFixedPointAdversary,
    ProbComp.eval_bind, ProbComp.eval_uniform, ProbOracleComp.run_bind,
    ProbOracleComp.run_query, blockModeOracle, ProbOracleComp.run_pure,
    blockModeSelect, List.length_cons, List.length_nil, hℓ, and_self,
    ↓reduceIte, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind,
    ofbEncryptBlocks, ofbChain, List.zipWith_cons_cons, List.zipWith_nil_left,
    add_zero]
  have hfalse : ∀ (f : BitString n → BitString n) (iv : BitString n),
      decide (f iv = iv ∧ f (f iv) + 1 = iv) = false := by
    intro f iv
    rw [decide_eq_false_iff_not]
    rintro ⟨h1, h2⟩
    rw [h1, h1] at h2
    exact bitString_add_one_ne_self hn iv h2
  have hfn : ∀ f : BitString n → BitString n,
      (fun iv : BitString n =>
        PMF.pure (decide (f iv = iv) && decide (f (f iv) + 1 = iv))) =
      fun _ => PMF.pure false := fun f => by
    funext iv
    simpa [Bool.decide_and] using congrArg PMF.pure (hfalse f iv)
  simp [hfn, PMF.bind_const]

private theorem eval_ofbCpaGame_fixedPoint_false_true {n ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    (ofbCpaGame (fun f : BitString n → BitString n => f) ℓ false
        (ofbFixedPointAdversary n)) true = ((2 : ℝ≥0∞) ^ n)⁻¹ := by
  have hdec : ∀ (f : BitString n → BitString n) (iv : BitString n),
      decide (f iv = iv ∧ f (f iv) = iv) = decide (iv = f iv) := by
    intro f iv
    by_cases h : f iv = iv
    · simp [h]
    · simp [h, Ne.symm h]
  have heq :
      ofbCpaGame (fun f : BitString n → BitString n => f) ℓ false (ofbFixedPointAdversary n) =
        (PMF.uniformOfFintype (BitString n)).bind fun iv =>
          (PMF.uniformOfFintype (BitString n → BitString n)).bind fun f =>
            PMF.pure (decide (iv = f iv)) := by
    rw [PMF.bind_comm]
    simp only [ofbCpaGame, blockModeCpaExperiment, ofbFixedPointAdversary,
      ProbComp.eval_bind, ProbComp.eval_uniform, ProbOracleComp.run_bind,
      ProbOracleComp.run_query, blockModeOracle, ProbOracleComp.run_pure,
      blockModeSelect, List.length_cons, List.length_nil, hℓ, and_self,
      ↓reduceIte, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind,
      ofbEncryptBlocks, ofbChain, List.zipWith_cons_cons, List.zipWith_nil_left,
      add_zero, Bool.false_eq_true, hdec]
  rw [heq]
  refine Probability.PMF.bind_apply_of_forall _ fun iv => ?_
  rw [Probability.PMF.eval_uniformOfFintype_pi_eq_const, BitString.card, Nat.cast_pow,
    Nat.cast_ofNat]

/-- **Random-function fixed-point sharpness witness (`= 2⁻ⁿ`):** for `1 ≤ n` and `2 ≤ ℓ`,
`ofbFixedPointAdversary n` achieves exact advantage `((2 : ℝ≥0) ^ n)⁻¹` against OFB mode
even when instantiated with a truly uniform random function, witnessing that the collision loss in
`ofbBlockCollisionError` cannot vanish below `2⁻ⁿ`. -/
theorem advantage_ofbCpaGame_randomFunction_fixedPoint_eq {n ℓ : ℕ} (hn : 1 ≤ n) (hℓ : 2 ≤ ℓ) :
    Game.advantage
        (ofbCpaGame (fun f : BitString n → BitString n => f) ℓ false
          (ofbFixedPointAdversary n))
        (ofbCpaGame (fun f : BitString n → BitString n => f) ℓ true
          (ofbFixedPointAdversary n)) =
      ((2 : ℝ≥0) ^ n)⁻¹ := by
  rw [eval_ofbCpaGame_fixedPoint_true hn hℓ, Game.advantage_pure_false, Game.succProbability,
    eval_ofbCpaGame_fixedPoint_false_true hℓ]
  ennreal_to_nnreal

/-! ### Word-level query bounds, concrete transfer, and asymptotic recovery -/

/-- `ofbKeystreamQueries n iv blocks` makes at most `blocks` external oracle queries. -/
theorem isQueryBounded_ofbKeystreamQueries (n : ℕ) (iv : List Bool) (blocks : ℕ) :
    (ofbKeystreamQueries n iv blocks).IsQueryBounded blocks := by
  have hloop : ∀ (b : ℕ) (st : List Bool × List Bool),
      ProbOracleComp.IsQueryBounded (OracleComp.iterate b (ofbKeystreamStep n) st) b := by
    intro b
    induction b with
    | zero => intro st; exact OracleComp.IsCostBounded.pure st 0
    | succ b ih =>
      intro st
      rw [OracleComp.iterate_succ]
      refine OracleComp.IsCostBounded.bind (ih st) fun st' => ?_
      dsimp only [ofbKeystreamStep]
      exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
        ((OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _))
  exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (hloop blocks (iv, []))

/-- Exact query budget of `ofbToPrfDistinguisher`: if `adversary n []` makes at most `Q` CPA
requests and every admissible request has left message at most `B` blocks (`m₀.length / n ≤ B`),
then `ofbToPrfDistinguisher adversary bit n aux` makes at most `Q * B` PRF oracle queries. -/
theorem isQueryBounded_ofbToPrfDistinguisher {adversary : OracleDistinguisher}
    (bit : Bool) (aux : List Bool) {n Q B : ℕ}
    (hQ : (adversary n []).IsQueryBounded Q)
    (hB : (adversary n []).QueriesSatisfy fun request =>
      blockPairValid n (undelimit request.2) (dropDelimited request.2) = true →
        (undelimit request.2).length / n ≤ B) :
    ((ofbToPrfDistinguisher adversary bit) n aux).IsQueryBounded (Q * B) :=
  isQueryBounded_ivStreamToPrfDistinguisher isQueryBounded_ofbKeystreamQueries bit aux hQ hB

/-- Concrete `(Q, B)` query-and-block resource predicate for word-level OFB CPA adversaries: at
security parameter `n`, `adversary n []` makes at most `Q` encryption queries and every query's
left message contains at most `B` `n`-bit blocks. -/
@[expose] def OFBWithinQueries (n : ℕ) (r : ℕ × ℕ) (adversary : OracleDistinguisher) : Prop :=
  (adversary n []).IsQueryBounded r.1 ∧
    (adversary n []).QueriesSatisfy fun request => (undelimit request.2).length / n ≤ r.2

/-- Word-level OFB chain-collision upper bound `2 * (Q * B) * (Q * B + B) / 2 ^ n` in `ℝ≥0` for
`Q` CPA queries of at most `B` blocks each. -/
@[expose] noncomputable def ofbWordCollisionError (n Q B : ℕ) : ℝ≥0 :=
  2 * ((Q : ℝ≥0) * B) * ((Q : ℝ≥0) * B + B) / 2 ^ n

private theorem eval_prfIdealGame_ofbToPrfDistinguisher_blocks (adversary : OracleDistinguisher)
    (bit : Bool) {n B : ℕ}
    (hB : (adversary n []).QueriesSatisfy fun request => (undelimit request.2).length / n ≤ B) :
    ProbComp.eval (prfIdealGame id id (ofbToPrfDistinguisher adversary bit) n) =
      ProbComp.eval (PRF.idealExperiment
        (ofbReduction B bit (blockModeWordAdversary adversary n))) :=
  eval_prfIdealGame_ivStreamToPrfDistinguisher_blocks
    (keystreamBlocks := fun f iv blocks => ofbChain f iv blocks)
    (fun f iv blocks => length_ofbChain f iv blocks)
    (fun f iv blocks => run_ofbChainQueries f iv blocks)
    (fun f iv blocks => run_ofbKeystreamQueries_randomFunction f iv blocks)
    adversary bit hB

/-- Tight block-capped `ℝ≥0` concrete CPA bound for `ofbWordEncrypt`: an adversary satisfying
`OFBWithinQueries n (Q, B)` has CPA advantage at most the PRF advantages of the two fixed-bit
reductions plus `ofbWordCollisionError n Q B`. -/
theorem advantage_ofbWordCPAGame_blocks_le
    {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (adversary : OracleDistinguisher) {n Q B : ℕ}
    (hadv : OFBWithinQueries n (Q, B) adversary) :
    Game.advantage
        (ProbComp.eval (symmetricCPAGameOn blockPairValid BitString.sampleList
          (ofbWordEncrypt family) adversary false n))
        (ProbComp.eval (symmetricCPAGameOn blockPairValid BitString.sampleList
          (ofbWordEncrypt family) adversary true n)) ≤
      Game.advantage
          (ProbComp.eval (prfRealGame id family (ofbToPrfDistinguisher adversary false) n))
          (ProbComp.eval (prfIdealGame id id (ofbToPrfDistinguisher adversary false) n)) +
        Game.advantage
          (ProbComp.eval (prfRealGame id family (ofbToPrfDistinguisher adversary true) n))
          (ProbComp.eval (prfIdealGame id id (ofbToPrfDistinguisher adversary true) n)) +
        ofbWordCollisionError n Q B := by
  apply NNReal.coe_le_coe.mp
  rw [← eval_prfRealGame_ofbToPrfDistinguisher hlen adversary false n,
    ← eval_prfRealGame_ofbToPrfDistinguisher hlen adversary true n]
  have hcost := isCostBounded_blockModeWordAdversary hadv.1 B
  have h₀ := advantage_idealExperiment_ofbReduction_le B false hcost
  have h₁ := advantage_idealExperiment_ofbReduction_le B true hcost
  rw [← eval_prfIdealGame_ofbToPrfDistinguisher_blocks adversary false hadv.2] at h₀
  rw [← eval_prfIdealGame_ofbToPrfDistinguisher_blocks adversary true hadv.2] at h₁
  have htri :
      (Game.advantage
          (ProbComp.eval (prfRealGame id family (ofbToPrfDistinguisher adversary false) n))
          (ProbComp.eval (prfRealGame id family (ofbToPrfDistinguisher adversary true) n)) : ℝ) ≤
        (Game.advantage
          (ProbComp.eval (prfRealGame id family (ofbToPrfDistinguisher adversary false) n))
          (ProbComp.eval (prfIdealGame id id (ofbToPrfDistinguisher adversary false) n)) : ℝ) +
        (Game.advantage
          (ProbComp.eval (prfRealGame id family (ofbToPrfDistinguisher adversary true) n))
          (ProbComp.eval (prfIdealGame id id (ofbToPrfDistinguisher adversary true) n)) : ℝ) +
        2 * ((Q : ℝ) * B) * ((Q : ℝ) * B + B) / 2 ^ n := by
    dsimp only at hcost h₀ h₁
    refine (advantage_le_four _
      (ProbComp.eval (prfIdealGame id id (ofbToPrfDistinguisher adversary false) n))
      (ProbComp.eval (blockModeIdealExperiment B (blockModeWordAdversary adversary n)))
      (ProbComp.eval (prfIdealGame id id (ofbToPrfDistinguisher adversary true) n)) _).trans ?_
    rw [Nat.cast_mul] at h₀ h₁
    ring_nf at h₀ h₁ ⊢
    linarith
  dsimp only [ofbWordCollisionError]
  rw [NNReal.coe_add, NNReal.coe_add, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_mul,
    NNReal.coe_mul, NNReal.coe_add, NNReal.coe_pow, NNReal.coe_ofNat, NNReal.coe_natCast,
    NNReal.coe_natCast]
  exact htri

/-- **Query-bounded concrete security transfer for word-level OFB:** against a function family
whose `q`-query PRF advantage is at most `εPRF n q` under `Game.WithinQueries`, every word-level
OFB adversary within `OFBWithinQueries n (Q, B)` has CPA advantage at most
`2 * εPRF n (Q * B) + ofbWordCollisionError n Q B`. Because `isQueryBounded_ofbToPrfDistinguisher`
certifies the reduction's query count internally, no reduction-admissibility hypothesis is required.
-/
theorem ofbWord_indistinguishableWithin_queries
    {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {εPRF : ℕ → ℕ → ℝ≥0}
    (hPRF : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (prfRealGame id family adversary n))
      (fun adversary n => ProbComp.eval (prfIdealGame id id adversary n))
      Game.WithinQueries εPRF) :
    Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (symmetricCPAGameOn blockPairValid BitString.sampleList
        (ofbWordEncrypt family) adversary false n))
      (fun adversary n => ProbComp.eval (symmetricCPAGameOn blockPairValid BitString.sampleList
        (ofbWordEncrypt family) adversary true n))
      OFBWithinQueries
      (fun n r => 2 * εPRF n (r.1 * r.2) + ofbWordCollisionError n r.1 r.2) := by
  intro n r adversary hadv
  have hle := advantage_ofbWordCPAGame_blocks_le hlen adversary hadv
  have hB : (adversary n []).QueriesSatisfy fun request =>
      blockPairValid n (undelimit request.2) (dropDelimited request.2) = true →
        (undelimit request.2).length / n ≤ r.2 :=
    hadv.2.mono fun _ h _ => h
  have h0 := hPRF n (r.1 * r.2) (ofbToPrfDistinguisher adversary false)
    (isQueryBounded_ofbToPrfDistinguisher false [] hadv.1 hB)
  have h1 := hPRF n (r.1 * r.2) (ofbToPrfDistinguisher adversary true)
    (isQueryBounded_ofbToPrfDistinguisher true [] hadv.1 hB)
  calc
    Game.advantage _ _
        ≤ _ := hle
    _ ≤ εPRF n (r.1 * r.2) + εPRF n (r.1 * r.2) + ofbWordCollisionError n r.1 r.2 := by
        gcongr
    _ = 2 * εPRF n (r.1 * r.2) + ofbWordCollisionError n r.1 r.2 := by ring

/-- **Asymptotic recovery from `OFBWithinQueries`:** any concrete `OFBWithinQueries` CPA bound
whose error surface is negligible along all polynomially bounded `(Q, B)` schedules implies
asymptotic `SymmetricINDCPAOn` security against uniform strict `IsOraclePPT encBool` adversaries.
-/
theorem symmetricINDCPAOn_of_ofbWithinQueries
    (family : List Bool → List Bool → List Bool)
    {ε : ℕ → ℕ × ℕ → ℝ≥0}
    (hconc : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (symmetricCPAGameOn blockPairValid BitString.sampleList
        (ofbWordEncrypt family) adversary false n))
      (fun adversary n => ProbComp.eval (symmetricCPAGameOn blockPairValid BitString.sampleList
        (ofbWordEncrypt family) adversary true n))
      OFBWithinQueries ε)
    (hneg : ∀ Q B : ℕ → ℕ, PolynomiallyBounded Q → PolynomiallyBounded B →
      Negligible fun n => ε n (Q n, B n)) :
    SymmetricINDCPAOn blockPairValid BitString.sampleList (ofbWordEncrypt family) := by
  intro adversary hadversary
  obtain ⟨c, d, hbounds⟩ := hadversary.query_bounds
  let P : ℕ → ℕ := fun n => c * (n + 2) ^ d
  have hP : PolynomiallyBounded P :=
    (PolynomiallyBounded.const c).mul ((PolynomiallyBounded.id.add (.const 2)).pow d)
  refine negligible_of_le (hneg P P hP hP) fun n => hconc n (P n, P n) adversary ?_
  refine ⟨by simpa only [P, List.length_nil, Nat.add_zero] using (hbounds n []).1, ?_⟩
  exact ((hbounds n []).2.mono fun request hreq =>
    (Nat.div_le_self _ _).trans ((length_undelimit_le _).trans (by
      simpa only [P, List.length_nil, Nat.add_zero] using hreq)))

/-- **Asymptotic recovery from concrete query-bounded PRF security:** if `family` is
`(Game.WithinQueries, εPRF)`-secure with `εPRF n (Q n)` negligible for polynomially bounded `Q`,
then `ofbWordEncrypt family` satisfies `SymmetricINDCPAOn`. -/
theorem symmetricINDCPAOn_ofbWordEncrypt_of_prfWithinQueries
    {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {εPRF : ℕ → ℕ → ℝ≥0}
    (hPRF : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (prfRealGame id family adversary n))
      (fun adversary n => ProbComp.eval (prfIdealGame id id adversary n))
      Game.WithinQueries εPRF)
    (hneg : ∀ Q : ℕ → ℕ, PolynomiallyBounded Q → Negligible fun n => εPRF n (Q n)) :
    SymmetricINDCPAOn blockPairValid BitString.sampleList (ofbWordEncrypt family) := by
  refine symmetricINDCPAOn_of_ofbWithinQueries family
    (ofbWord_indistinguishableWithin_queries hlen hPRF) fun Q B hQ hB => ?_
  have hneg1 : Negligible fun n => 2 * εPRF n (Q n * B n) := by
    simpa [Nat.cast_ofNat] using (hneg (fun n => Q n * B n) (hQ.mul hB)).const_mul 2
  have hneg2 : Negligible fun n => ofbWordCollisionError n (Q n) (B n) := by
    have hpoly : PolynomiallyBounded (fun n => 2 * (Q n * B n) * (Q n * B n + B n)) :=
      ((PolynomiallyBounded.const 2).mul (hQ.mul hB)).mul ((hQ.mul hB).add hB)
    have hle : ∀ n, (ofbWordCollisionError n (Q n) (B n) : ℝ) ≤
        ((2 * (Q n * B n) * (Q n * B n + B n) : ℕ) : ℝ) / 2 ^ n := fun n => by
      dsimp only [ofbWordCollisionError]
      push_cast
      rfl
    negligible using hle
  exact hneg1.add hneg2

/-! ### Word-level concrete breaks (`= 1`) -/

/-- Degenerate length-preserving family returning `n` zero bits on every query. -/
@[expose] def ofbConstZeroFamily (key _query : List Bool) : List Bool :=
  List.replicate key.length false

/-- Uniform `1`-query, `1`-block CPA adversary submitting `(0^n, 1^n)` and returning bit `n` of
the ciphertext. -/
@[expose] def ofbWordSingleBlockAdversary : OracleDistinguisher :=
  fun n _ => do
    let ct ← List.take (2 * n) <$> ProbOracleComp.query ((), encProd encBits encBits
      (List.replicate n false, List.replicate n true))
    return (ct.drop n).headD false

/-- `ofbWordSingleBlockAdversary` is uniform strict oracle PPT (`IsOraclePPT encBool`). -/
theorem isOraclePPT_ofbWordSingleBlockAdversary :
    IsOraclePPT encBool ofbWordSingleBlockAdversary := by
  have _ : ComputableInPolyTime (fun n : ℕ =>
      encProd encBits encBits (List.replicate n false, List.replicate n true))
      encUnary encBits := by
    realize_ppt
  realize_ppt [ofbWordSingleBlockAdversary]

/-- `ofbWordSingleBlockAdversary` satisfies `OFBWithinQueries n (1, 1)` for every `1 ≤ n`. -/
theorem ofbWithinQueries_ofbWordSingleBlockAdversary {n : ℕ} (hn : 1 ≤ n) :
    OFBWithinQueries n (1, 1) ofbWordSingleBlockAdversary := by
  refine ⟨?_, ?_⟩
  · unfold ofbWordSingleBlockAdversary
    exact OracleComp.IsCostBounded.bind
      ((OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _))
      fun _ => OracleComp.IsCostBounded.pure _ 0
  · unfold ofbWordSingleBlockAdversary
    refine OracleComp.QueriesSatisfy.bind
      ((OracleComp.queriesSatisfy_map_iff _ _).mpr (ProbOracleComp.QueriesSatisfy.query ?_))
      fun _ => OracleComp.QueriesSatisfy.pure _
    simp [Nat.div_self hn]

private theorem ofbWordKeystream_constZero {n : ℕ} (hn : 1 ≤ n) {k iv : List Bool}
    (hk : k.length = n) :
    ofbWordKeystream ofbConstZeroFamily n k iv (n / n) = List.replicate n false := by
  have hstep : ∀ st : List Bool × List Bool,
      ofbWordStep ofbConstZeroFamily n k st =
        (List.replicate n false, st.2 ++ List.replicate n false) := by
    intro st
    simp [ofbWordStep, ofbConstZeroFamily, hk]
  rw [Nat.div_self hn]
  simp [ofbWordKeystream, hstep]

private theorem zipWith_xor_replicate_false (l : List Bool) :
    List.zipWith xor (List.replicate l.length false) l = l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [List.replicate_succ, ih]

private theorem eval_symmetricCPAGameOn_constZero {n : ℕ} (hn : 1 ≤ n) (b : Bool) :
    ProbComp.eval (symmetricCPAGameOn blockPairValid BitString.sampleList
      (ofbWordEncrypt ofbConstZeroFamily) ofbWordSingleBlockAdversary b n) = PMF.pure b := by
  have hvalid : blockPairValid n (List.replicate n false) (List.replicate n true) = true := by
    simp [blockPairValid]
  rw [← PMF.bind_const (BitString.uniformList n) (PMF.pure b)]
  simp only [symmetricCPAGameOn, ofbWordSingleBlockAdversary, ProbComp.eval_bind,
    BitString.eval_sampleList, ProbOracleComp.run_bind, ProbOracleComp.run_map,
    ProbOracleComp.run_query, symmetricCPAReplyOn, undelimit_encProd_encBits,
    dropDelimited_encProd_encBits, hvalid, ↓reduceIte, ProbOracleComp.run_pure,
    ProbComp.eval_pure]
  refine PMF.bind_congr_on_support _ _ _ fun k hk => ?_
  have hklen : k.length = n := BitString.length_of_mem_support_uniformList hk
  simp only [ofbWordEncrypt, ivStreamEncrypt, ivModeEncrypt, ProbComp.eval_map,
    ProbComp.eval_bind, BitString.eval_sampleList, ProbComp.eval_pure, pmf_norm]
  rw [← PMF.bind_const (BitString.uniformList n) (PMF.pure b)]
  refine PMF.bind_congr_on_support _ _ _ fun iv hiv => ?_
  have hivlen : iv.length = n := BitString.length_of_mem_support_uniformList hiv
  have hzb : List.zipWith xor (List.replicate n false) (List.replicate n b) =
      List.replicate n b := by
    simpa only [List.length_replicate] using
      zipWith_xor_replicate_false (List.replicate n b)
  have hif : (if b = true then List.replicate n true else List.replicate n false) =
      List.replicate n b := by
    cases b <;> rfl
  rw [hif, List.length_replicate, ofbWordKeystream_constZero hn hklen, hzb,
    List.take_of_length_le (by simp [hivlen, two_mul]),
    List.drop_append_of_le_length hivlen.symm.le, List.drop_of_length_le hivlen.le,
    List.nil_append]
  cases n with
  | zero => omega
  | succ m => cases b <;> simp [List.replicate_succ]

private theorem not_symmetricINDCPAOn_of_eq_one
    {encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool)} {adv : OracleDistinguisher}
    (hppt : IsOraclePPT encBool adv)
    (h1 : ∀ n, 1 ≤ n → Game.advantage
      (ProbComp.eval (symmetricCPAGameOn blockPairValid BitString.sampleList
        encrypt adv false n))
      (ProbComp.eval (symmetricCPAGameOn blockPairValid BitString.sampleList
        encrypt adv true n)) = 1) :
    ¬ SymmetricINDCPAOn blockPairValid BitString.sampleList encrypt := fun h =>
  not_negligible_const (by norm_num : (1 : ℝ≥0) ≠ 0)
    (negligible_of_eventually_le (h adv hppt)
      (Filter.eventually_atTop.mpr ⟨1, fun n hn => by simp [h1 n hn]⟩))

/-- **Exact `= 1` constant-zero break:** for every `1 ≤ n`, `ofbWordSingleBlockAdversary`
breaks `ofbWordEncrypt ofbConstZeroFamily` with exact CPA advantage `1`. -/
theorem advantage_ofbWordCPAGame_constZero_eq_one {n : ℕ} (hn : 1 ≤ n) :
    Game.advantage
        (ProbComp.eval (symmetricCPAGameOn blockPairValid BitString.sampleList
          (ofbWordEncrypt ofbConstZeroFamily) ofbWordSingleBlockAdversary false n))
        (ProbComp.eval (symmetricCPAGameOn blockPairValid BitString.sampleList
          (ofbWordEncrypt ofbConstZeroFamily) ofbWordSingleBlockAdversary true n)) = 1 := by
  rw [eval_symmetricCPAGameOn_constZero hn false, eval_symmetricCPAGameOn_constZero hn true]
  exact Game.advantage_pure_of_ne (by decide)

/-- Refutes any `OFBWithinQueries` concrete bound strictly below `1` at `(n, (1, 1))` (`1 ≤ n`)
for `ofbWordEncrypt ofbConstZeroFamily`. -/
theorem not_ofbWord_indistinguishableWithin_constZero {ε : ℕ → ℕ × ℕ → ℝ≥0} {n : ℕ} (hn : 1 ≤ n)
    (hlt : ε n (1, 1) < 1) :
    ¬ Game.IndistinguishableWithin
        (fun adversary m => ProbComp.eval (symmetricCPAGameOn blockPairValid BitString.sampleList
          (ofbWordEncrypt ofbConstZeroFamily) adversary false m))
        (fun adversary m => ProbComp.eval (symmetricCPAGameOn blockPairValid BitString.sampleList
          (ofbWordEncrypt ofbConstZeroFamily) adversary true m))
        OFBWithinQueries ε :=
  Game.IndistinguishableWithin.not_of_lt n (1, 1) ofbWordSingleBlockAdversary
    (ofbWithinQueries_ofbWordSingleBlockAdversary hn)
    (by simpa only [advantage_ofbWordCPAGame_constZero_eq_one hn] using hlt)

/-- Refutes asymptotic `SymmetricINDCPAOn` security of `ofbWordEncrypt ofbConstZeroFamily`. -/
theorem not_symmetricINDCPAOn_constZero :
    ¬ SymmetricINDCPAOn blockPairValid BitString.sampleList
        (ofbWordEncrypt ofbConstZeroFamily) :=
  not_symmetricINDCPAOn_of_eq_one isOraclePPT_ofbWordSingleBlockAdversary
    fun _ hn => advantage_ofbWordCPAGame_constZero_eq_one hn

/-- Length-preserving XOR family `F(k, x) = k ⊕ x` (bitwise one-time pad on single blocks, which
is an involution `F(k, F(k, x)) = x` across two OFB chain steps). -/
@[expose] def ofbXorWordFamily (key query : List Bool) : List Bool :=
  List.zipWith xor key query

/-- Uniform `1`-query, `2`-block involution adversary against `ofbWordEncrypt ofbXorWordFamily`:
submits `(0^n ++ 0^n, 0^n ++ 1^n)` and compares the initial value `ct.take n` with the second
ciphertext block `ct.drop (2 * n)`. -/
@[expose] def ofbWordTwoBlockInvolutionAdversary : OracleDistinguisher :=
  fun n _ => do
    let ct ← List.take (3 * n) <$> ProbOracleComp.query ((), encProd encBits encBits
      (List.replicate (2 * n) false, List.replicate n false ++ List.replicate n true))
    return decide (ct.take n == ct.drop (2 * n))

/-- `ofbWordTwoBlockInvolutionAdversary` is uniform strict oracle PPT (`IsOraclePPT encBool`). -/
theorem isOraclePPT_ofbWordTwoBlockInvolutionAdversary :
    IsOraclePPT encBool ofbWordTwoBlockInvolutionAdversary := by
  have _ : ComputableInPolyTime (fun n : ℕ =>
      encProd encBits encBits
        (List.replicate (2 * n) false, List.replicate n false ++ List.replicate n true))
      encUnary encBits := by
    realize_ppt
  realize_ppt [ofbWordTwoBlockInvolutionAdversary]

/-- `ofbWordTwoBlockInvolutionAdversary` satisfies `OFBWithinQueries n (1, 2)` for every `1 ≤ n`.
-/
theorem ofbWithinQueries_ofbWordTwoBlockInvolutionAdversary {n : ℕ} (hn : 1 ≤ n) :
    OFBWithinQueries n (1, 2) ofbWordTwoBlockInvolutionAdversary := by
  refine ⟨?_, ?_⟩
  · unfold ofbWordTwoBlockInvolutionAdversary
    exact OracleComp.IsCostBounded.bind
      ((OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _))
      fun _ => OracleComp.IsCostBounded.pure _ 0
  · unfold ofbWordTwoBlockInvolutionAdversary
    refine OracleComp.QueriesSatisfy.bind
      ((OracleComp.queriesSatisfy_map_iff _ _).mpr (ProbOracleComp.QueriesSatisfy.query ?_))
      fun _ => OracleComp.QueriesSatisfy.pure _
    have hdiv : (2 * n) / n = 2 := by rw [Nat.mul_div_left 2 hn]
    simp [hdiv]

private theorem zipWith_xor_append_eq {a b c d : List Bool} (h : a.length = c.length) :
    List.zipWith xor (a ++ b) (c ++ d) = List.zipWith xor a c ++ List.zipWith xor b d := by
  induction a generalizing c with
  | nil =>
    cases c with
    | nil => rfl
    | cons => simp at h
  | cons x xs ih =>
    cases c with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp [ih h]

private theorem zipWith_xor_replicate_false_right (l : List Bool) :
    List.zipWith xor l (List.replicate l.length false) = l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [List.replicate_succ, ih]

private theorem zipWith_xor_replicate_true (l : List Bool) :
    List.zipWith xor l (List.replicate l.length true) = l.map not := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [List.replicate_succ, ih]

private theorem ofbWordKeystream_xorWordFamily {n : ℕ} (hn : 1 ≤ n) {k iv : List Bool}
    (hk : k.length = n) (hiv : iv.length = n) :
    ofbWordKeystream ofbXorWordFamily n k iv ((2 * n) / n) = List.zipWith xor k iv ++ iv := by
  have h1 : (List.zipWith xor k iv).length = n := by simp [hk, hiv]
  have hcancel : List.zipWith xor k (List.zipWith xor k iv) = iv :=
    BitString.zipWith_xor_self_left k iv (hk.trans hiv.symm)
  rw [Nat.mul_div_left 2 hn]
  simp only [ofbWordKeystream, Function.iterate_succ_apply', Function.iterate_zero, id_eq,
    ofbWordStep, ofbXorWordFamily, List.nil_append]
  rw [List.take_of_length_le h1.le, hcancel, List.take_of_length_le hiv.le]

private theorem list_ne_map_not {l : List Bool} (hne : l ≠ []) : l ≠ l.map not := by
  cases l with
  | nil => exact absurd rfl hne
  | cons b t =>
    intro h
    have hb : b = !b := by simpa using congrArg List.head? h
    cases b <;> simp at hb

private theorem eval_symmetricCPAGameOn_xorWordFamily {n : ℕ} (hn : 1 ≤ n) (b : Bool) :
    ProbComp.eval (symmetricCPAGameOn blockPairValid BitString.sampleList
      (ofbWordEncrypt ofbXorWordFamily) ofbWordTwoBlockInvolutionAdversary b n) =
      PMF.pure (!b) := by
  have hvalid : blockPairValid n (List.replicate (2 * n) false)
      (List.replicate n false ++ List.replicate n true) = true := by
    simp [blockPairValid, two_mul]
  rw [← PMF.bind_const (BitString.uniformList n) (PMF.pure (!b))]
  simp only [symmetricCPAGameOn, ofbWordTwoBlockInvolutionAdversary, ProbComp.eval_bind,
    BitString.eval_sampleList, ProbOracleComp.run_bind, ProbOracleComp.run_map,
    ProbOracleComp.run_query, symmetricCPAReplyOn, undelimit_encProd_encBits,
    dropDelimited_encProd_encBits, hvalid, ↓reduceIte, ProbOracleComp.run_pure,
    ProbComp.eval_pure]
  refine PMF.bind_congr_on_support _ _ _ fun k hk => ?_
  have hklen : k.length = n := BitString.length_of_mem_support_uniformList hk
  simp only [ofbWordEncrypt, ivStreamEncrypt, ivModeEncrypt, ProbComp.eval_map,
    ProbComp.eval_bind, BitString.eval_sampleList, ProbComp.eval_pure, pmf_norm]
  rw [← PMF.bind_const (BitString.uniformList n) (PMF.pure (!b))]
  refine PMF.bind_congr_on_support _ _ _ fun iv hiv => ?_
  have hivlen : iv.length = n := BitString.length_of_mem_support_uniformList hiv
  have hx1len : (List.zipWith xor k iv).length = n := by simp [hklen, hivlen]
  have hkey : ofbWordKeystream ofbXorWordFamily n k iv ((2 * n) / n) =
      List.zipWith xor k iv ++ iv := ofbWordKeystream_xorWordFamily hn hklen hivlen
  have hx1z : List.zipWith xor (List.zipWith xor k iv) (List.replicate n false) =
      List.zipWith xor k iv := by
    simpa only [hx1len, List.length_replicate] using
      zipWith_xor_replicate_false_right (List.zipWith xor k iv)
  cases b
  · have hivz : List.zipWith xor iv (List.replicate n false) = iv := by
      simpa only [hivlen, List.length_replicate] using zipWith_xor_replicate_false_right iv
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [List.length_replicate, hkey, two_mul, List.replicate_add,
      zipWith_xor_append_eq (by simp [hx1len]), hx1z, hivz]
    have hctlen : (iv ++ (List.zipWith xor k iv ++ iv)).length ≤ 3 * n := by
      simp only [List.length_append, hivlen, hx1len]
      omega
    rw [List.take_of_length_le hctlen]
    have htake : (iv ++ (List.zipWith xor k iv ++ iv)).take n = iv := by
      simp [hivlen]
    have hdrop : (iv ++ (List.zipWith xor k iv ++ iv)).drop (n + n) = iv := by
      rw [← List.append_assoc, List.drop_append_of_le_length (by simp [hivlen, hx1len])]
      simp [hivlen, hx1len]
    simp [htake, hdrop]
  · have hivt : List.zipWith xor iv (List.replicate n true) = iv.map not := by
      simpa only [hivlen, List.length_replicate] using zipWith_xor_replicate_true iv
    simp only [↓reduceIte]
    rw [List.length_append, List.length_replicate, List.length_replicate, ← two_mul, hkey,
      zipWith_xor_append_eq (by simp [hx1len]), hx1z, hivt]
    have hctlen : (iv ++ (List.zipWith xor k iv ++ iv.map not)).length ≤ 3 * n := by
      simp only [List.length_append, List.length_map, hivlen, hx1len]
      omega
    rw [List.take_of_length_le hctlen]
    have htake : (iv ++ (List.zipWith xor k iv ++ iv.map not)).take n = iv := by
      simp [hivlen]
    have hdrop : (iv ++ (List.zipWith xor k iv ++ iv.map not)).drop (2 * n) = iv.map not := by
      rw [← List.append_assoc, List.drop_append_of_le_length (by simp [hivlen, hx1len, two_mul])]
      simp [hivlen, hx1len, two_mul]
    have hivne : iv ≠ [] := by intro h; simp [h] at hivlen; omega
    simp [htake, hdrop, list_ne_map_not hivne]

/-- **Exact `= 1` two-block OFB involution break:** for every `1 ≤ n`,
`ofbWordTwoBlockInvolutionAdversary` breaks `ofbWordEncrypt ofbXorWordFamily` with exact CPA
advantage `1`. -/
theorem advantage_ofbWordCPAGame_xorWordFamily_eq_one {n : ℕ} (hn : 1 ≤ n) :
    Game.advantage
        (ProbComp.eval (symmetricCPAGameOn blockPairValid BitString.sampleList
          (ofbWordEncrypt ofbXorWordFamily) ofbWordTwoBlockInvolutionAdversary false n))
        (ProbComp.eval (symmetricCPAGameOn blockPairValid BitString.sampleList
          (ofbWordEncrypt ofbXorWordFamily) ofbWordTwoBlockInvolutionAdversary true n)) = 1 := by
  rw [eval_symmetricCPAGameOn_xorWordFamily hn false,
    eval_symmetricCPAGameOn_xorWordFamily hn true]
  exact Game.advantage_pure_of_ne (by decide)

/-- Refutes any `OFBWithinQueries` concrete bound strictly below `1` at `(n, (1, 2))` (`1 ≤ n`)
for `ofbWordEncrypt ofbXorWordFamily`. -/
theorem not_ofbWord_indistinguishableWithin_xorWordFamily {ε : ℕ → ℕ × ℕ → ℝ≥0} {n : ℕ}
    (hn : 1 ≤ n) (hlt : ε n (1, 2) < 1) :
    ¬ Game.IndistinguishableWithin
        (fun adversary m => ProbComp.eval (symmetricCPAGameOn blockPairValid BitString.sampleList
          (ofbWordEncrypt ofbXorWordFamily) adversary false m))
        (fun adversary m => ProbComp.eval (symmetricCPAGameOn blockPairValid BitString.sampleList
          (ofbWordEncrypt ofbXorWordFamily) adversary true m))
        OFBWithinQueries ε :=
  Game.IndistinguishableWithin.not_of_lt n (1, 2) ofbWordTwoBlockInvolutionAdversary
    (ofbWithinQueries_ofbWordTwoBlockInvolutionAdversary hn)
    (by simpa only [advantage_ofbWordCPAGame_xorWordFamily_eq_one hn] using hlt)

/-- Refutes asymptotic `SymmetricINDCPAOn` security of `ofbWordEncrypt ofbXorWordFamily`. -/
theorem not_symmetricINDCPAOn_xorWordFamily :
    ¬ SymmetricINDCPAOn blockPairValid BitString.sampleList
        (ofbWordEncrypt ofbXorWordFamily) :=
  not_symmetricINDCPAOn_of_eq_one isOraclePPT_ofbWordTwoBlockInvolutionAdversary
    fun _ hn => advantage_ofbWordCPAGame_xorWordFamily_eq_one hn

end Cslib.Crypto
