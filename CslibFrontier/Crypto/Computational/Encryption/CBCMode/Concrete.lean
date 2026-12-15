/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.Encryption.CBCMode.Uniform
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Probability.BitString
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete CPA security, query bounds, key perturbations, and separations for random-IV CBC mode

This module equips both the typed CBC experiments
(`CslibFrontier/Crypto/Computational/Encryption/CBCMode.lean`)
and the word-level uniform `BlockCipher.cbcEncrypt` cipher
(`CslibFrontier/Crypto/Computational/Encryption/CBCMode/Uniform.lean`) with concrete
`Game.IndistinguishableWithin` security bounds, `< 1` parameter-regime criteria,
`CloseTo` key-perturbation stability, and concrete breaks/sharpness witnesses
([BonehShoup2023], §5.4.3, Theorem 5.4 and (5.22), (5.28)).

## Model and scope

* `CBCBlockWithin` bounds typed `BlockModeAdversary` block costs (`OracleComp.IsCostBounded
  (blockModeCost (ℓ n))`), and `CBCWithinQueries` bounds word-level query count and request length
  `(Q, L)`. The resulting query-only and random-function/random-permutation bounds are
  unconditional information-theoretic / reduction bounds.
* `cbcEncrypt_indistinguishableWithin_of_reduction` lifts any concrete PRP hypothesis `(Within,
  εPRP)` to CBC CPA security conditionally on reduction preservation (`hred`);
  `WithinOracleTime` / `WithinTimeAndQueries` leaves machine state count and encoded description
  size unbounded unless instantiated with an explicit clocked/sized certificate.

## Main definitions

* `Cslib.Crypto.CBCBlockWithin`, `Cslib.Crypto.CBCWithinQueries`: typed block-cost and word-level
  `(queries, bit-length)` resource predicates.
* `Cslib.Crypto.cbcCollisionError`, `Cslib.Crypto.cbcConcreteError`: concrete `(4 * choose (Q * L)
  2) / 2 ^ w` collision term and combined PRP + collision error.
* `Cslib.Crypto.cbcTwoBlockIdBlockAdversary`, `Cslib.Crypto.cbcIVCollisionBlockAdversary`:
  typed `= 1` identity break and `1 - (1 - 2 ^ -(n + 1)) ^ q` universal permutation IV-collision
  distinguisher.
* `Cslib.Crypto.cbcIdBlockCipher`, `Cslib.Crypto.cbcTwoBlockIdWordAttack`,
  `Cslib.Crypto.cbcTwoQueryCollisionAttack`: word-level `= 1` identity break and universal `2`-query
  `2 ^ -(E.blockLen n)` collision distinguisher (`IsOraclePPT`).

## Main results

* `Cslib.Crypto.cbcRandomFunction_indistinguishableWithin`,
  `Cslib.Crypto.cbcRandomPermutation_indistinguishableWithin`,
  `Cslib.Crypto.cbcCpaGame_prf_indistinguishableWithin`,
  `Cslib.Crypto.cbcCpaGame_prp_indistinguishableWithin`: concrete typed CBC CPA bounds.
* `Cslib.Crypto.cbcConcreteError_lt_one_of_bounds`,
  `Cslib.Crypto.cbcCollisionError_le_two_mul_sq`: `< 1` regime criteria and `(5.22)` bound.
* `Cslib.Crypto.BlockCipher.cbcEncrypt_indistinguishableWithin_queries`,
  `Cslib.Crypto.BlockCipher.indcpa_cbcEncrypt_of_queryBounded`:
  concrete `CBCWithinQueries` transfer and asymptotic `SymmetricINDCPAOn` recovery.
* `Cslib.Crypto.cbcCpaGame_indistinguishableWithin_of_keyCloseTo`,
  `Cslib.Crypto.BlockCipher.cbcEncrypt_indistinguishableWithin_queries_of_keyCloseTo`:
  total-variation (`CloseTo`) key-perturbation stability (`+ 2 * δ`).
* `Cslib.Crypto.advantage_cbcCpaGame_id_eq_one`,
  `Cslib.Crypto.not_cbcCpaGame_id_indistinguishableWithin`,
  `Cslib.Crypto.advantage_cbcCpaGame_ivCollision_eq`,
  `Cslib.Crypto.not_cbcCpaGame_prp_lt_ivCollision`,
  `Cslib.Crypto.advantage_cbcEncrypt_cbcIdBlockCipher_eq_one`,
  `Cslib.Crypto.not_cbcEncrypt_withinQueries_idCipher`,
  `Cslib.Crypto.not_cbcEncrypt_withinTimeAndQueries_idCipher`,
  `Cslib.Crypto.inv_two_pow_le_advantage_cbcTwoQueryCollisionAttack`,
  `Cslib.Crypto.not_cbcEncrypt_withinQueries_lt_inv_two_pow`,
  `Cslib.Crypto.not_cbcEncrypt_withinTimeAndQueries_lt_inv_two_pow`: concrete non-vacuity and
  collision sharpness refutations.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 5.4.3, Theorem 5.4, (5.22) and (5.28) (pp. 194–199).
-/

public section

namespace Cslib.Crypto

open Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### 1. Typed `BlockModeAdversary` concrete security bounds -/

/-- Block-cost resource predicate for typed CBC mode adversaries: at block length `n`, the
adversary's queries ask at most `K` blocks in total under cap `ℓ n`. -/
@[expose] def CBCBlockWithin (ℓ : ℕ → ℕ) (n K : ℕ)
    (adversary : (m : ℕ) → BlockModeAdversary m) : Prop :=
  OracleComp.IsCostBounded (blockModeCost (ℓ n)) (adversary n) K

/-- Concrete left-or-right CPA security of typed CBC mode with a uniform random block function
(`2 * K.choose 2 / 2 ^ n`). -/
theorem cbcRandomFunction_indistinguishableWithin (ℓ : ℕ → ℕ) :
    Game.IndistinguishableWithin
      (fun A n => cbcCpaGame (fun f : BitString n → BitString n => f) (ℓ n) false (A n))
      (fun A n => cbcCpaGame (fun f : BitString n → BitString n => f) (ℓ n) true (A n))
      (CBCBlockWithin ℓ)
      (fun n K => 2 * ((K.choose 2 : ℝ≥0) / (2 : ℝ≥0) ^ n)) := by
  intro n K A hA
  rw [← NNReal.coe_le_coe]
  push_cast
  exact advantage_cbcCpaGame_randomFunction_le (ℓ n) hA

/-- Concrete left-or-right CPA security of typed CBC mode with a uniform random block permutation
(`4 * K.choose 2 / 2 ^ n`). -/
theorem cbcRandomPermutation_indistinguishableWithin (ℓ : ℕ → ℕ) :
    Game.IndistinguishableWithin
      (fun A n => cbcCpaGame (fun π : Equiv.Perm (BitString n) => ⇑π) (ℓ n) false (A n))
      (fun A n => cbcCpaGame (fun π : Equiv.Perm (BitString n) => ⇑π) (ℓ n) true (A n))
      (CBCBlockWithin ℓ)
      (fun n K => 4 * ((K.choose 2 : ℝ≥0) / (2 : ℝ≥0) ^ n)) := by
  intro n K A hA
  rw [← NNReal.coe_le_coe]
  push_cast
  exact advantage_cbcCpaGame_randomPermutation_le (ℓ n) hA

/-- Concrete keyed PRF-to-CBC reduction in `Game.IndistinguishableWithin`: any `K`-query PRF
bound `εPRF n K` implies typed CBC CPA security with error
`2 * εPRF n K + 2 * K.choose 2 / 2 ^ n`. -/
theorem cbcCpaGame_prf_indistinguishableWithin {Key : ℕ → Type}
    [∀ n, Fintype (Key n)] [∀ n, Nonempty (Key n)]
    (F : (n : ℕ) → Key n → BitString n → BitString n) (ℓ : ℕ → ℕ) {εPRF : ℕ → ℕ → ℝ≥0}
    (hPRF : ∀ n K (R : PRF.Adversary (BitString n) (BitString n)),
      ProbOracleComp.IsQueryBounded R K →
      Game.advantage (ProbComp.eval (PRF.realExperiment (F n) R))
        (ProbComp.eval (PRF.idealExperiment R)) ≤ εPRF n K) :
    Game.IndistinguishableWithin
      (fun A n => cbcCpaGame (F n) (ℓ n) false (A n))
      (fun A n => cbcCpaGame (F n) (ℓ n) true (A n))
      (CBCBlockWithin ℓ)
      (fun n K => 2 * εPRF n K + 2 * ((K.choose 2 : ℝ≥0) / (2 : ℝ≥0) ^ n)) := by
  intro n K A hA
  have hle := advantage_cbcCpaGame_prf_le (F n) (ℓ n) hA
  have h0 := hPRF n K (cbcReduction (ℓ n) false (A n)) (isQueryBounded_cbcReduction (ℓ n) false hA)
  have h1 := hPRF n K (cbcReduction (ℓ n) true (A n)) (isQueryBounded_cbcReduction (ℓ n) true hA)
  simp only [PRF.advantage] at hle
  rw [← NNReal.coe_le_coe]
  simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_ofNat,
    NNReal.coe_natCast]
  linarith [NNReal.coe_le_coe.mpr h0, NNReal.coe_le_coe.mpr h1]

/-- Concrete keyed PRP-to-CBC reduction in `Game.IndistinguishableWithin`: any `K`-query PRP
bound `εPRP n K` implies typed CBC CPA security with error
`2 * εPRP n K + 4 * K.choose 2 / 2 ^ n`. -/
theorem cbcCpaGame_prp_indistinguishableWithin {Key : ℕ → Type}
    [∀ n, Fintype (Key n)] [∀ n, Nonempty (Key n)]
    (E : (n : ℕ) → Key n → Equiv.Perm (BitString n)) (ℓ : ℕ → ℕ) {εPRP : ℕ → ℕ → ℝ≥0}
    (hPRP : ∀ n K (R : PRF.Adversary (BitString n) (BitString n)),
      ProbOracleComp.IsQueryBounded R K →
      Game.advantage (ProbComp.eval (PRP.realExperiment (E n) R))
        (ProbComp.eval (PRP.idealExperiment R)) ≤ εPRP n K) :
    Game.IndistinguishableWithin
      (fun A n => cbcCpaGame (fun k => ⇑(E n k)) (ℓ n) false (A n))
      (fun A n => cbcCpaGame (fun k => ⇑(E n k)) (ℓ n) true (A n))
      (CBCBlockWithin ℓ)
      (fun n K => 2 * εPRP n K + 4 * ((K.choose 2 : ℝ≥0) / (2 : ℝ≥0) ^ n)) := by
  intro n K A hA
  have hle := advantage_cbcCpaGame_le (E n) (ℓ n) hA
  have h0 := hPRP n K (cbcReduction (ℓ n) false (A n)) (isQueryBounded_cbcReduction (ℓ n) false hA)
  have h1 := hPRP n K (cbcReduction (ℓ n) true (A n)) (isQueryBounded_cbcReduction (ℓ n) true hA)
  simp only [PRP.advantage] at hle
  rw [← NNReal.coe_le_coe]
  simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_ofNat,
    NNReal.coe_natCast]
  linarith [NNReal.coe_le_coe.mpr h0, NNReal.coe_le_coe.mpr h1]

/-! ### 2. Concrete `< 1` parameter regimes and `(5.22)` upper bound -/

/-- Concrete CBC birthday/PRP-switching collision error `4 * K.choose 2 / 2 ^ w` (`ℝ≥0`). -/
@[expose] noncomputable def cbcCollisionError (K w : ℕ) : ℝ≥0 :=
  4 * ((K.choose 2 : ℝ≥0) / (2 : ℝ≥0) ^ w)

/-- Combined concrete CBC CPA error bound `2 * εPRP + 4 * ((Q * L).choose 2) / 2 ^ w`. -/
@[expose] noncomputable def cbcConcreteError (εPRP : ℝ≥0) (Q L w : ℕ) : ℝ≥0 :=
  2 * εPRP + cbcCollisionError (Q * L) w

/-- Connection to [BonehShoup2023], (5.22): `cbcCollisionError (Q * L) w ≤ 2 * (Q * L) ^ 2 / 2 ^ w`
since `2 * m.choose 2 ≤ m ^ 2`. -/
theorem cbcCollisionError_le_two_mul_sq (Q L w : ℕ) :
    cbcCollisionError (Q * L) w ≤ 2 * (((Q * L : ℕ) : ℝ≥0) ^ 2 / (2 : ℝ≥0) ^ w) := by
  have hchoose : 2 * (Q * L).choose 2 ≤ (Q * L) ^ 2 := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd]
    nlinarith [Nat.sub_le (Q * L) 1]
  rw [cbcCollisionError, mul_div_assoc', mul_div_assoc']
  refine div_le_div_of_nonneg_right ?_ (pow_nonneg zero_le _)
  exact_mod_cast (by omega : 4 * (Q * L).choose 2 ≤ 2 * (Q * L) ^ 2)

/-- Sufficient `< 1` condition for `cbcConcreteError`: `εPRP < 1 / 4` and `8 * (Q * L).choose 2 <
2 ^ w` imply `cbcConcreteError εPRP Q L w < 1`. -/
theorem cbcConcreteError_lt_one_of_bounds {εPRP : ℝ≥0} {Q L w : ℕ}
    (hε : εPRP < 1 / 4) (hcol : 8 * (Q * L).choose 2 < 2 ^ w) :
    cbcConcreteError εPRP Q L w < 1 := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ w := pow_pos (by norm_num) w
  have h2 : (cbcCollisionError (Q * L) w : ℝ) < 1 / 2 := by
    rw [cbcCollisionError, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_ofNat,
      NNReal.coe_ofNat, NNReal.coe_natCast, mul_div_assoc', div_lt_iff₀ hpos]
    have hlt : (4 * (Q * L).choose 2 : ℝ) * 2 < (2 : ℝ) ^ w := by
      exact_mod_cast (by omega : 4 * (Q * L).choose 2 * 2 < 2 ^ w)
    linarith
  rw [cbcConcreteError, ← NNReal.coe_lt_coe]
  push_cast
  have hεR : (εPRP : ℝ) < 1 / 4 := by exact_mod_cast hε
  linarith

/-! ### 3. Word-level resource predicate, query-bounded transfer, and conditional transfer -/

/-- Word-level `(Q, L)` resource bound for CBC CPA adversaries: at parameter `n`, `(adversary n [])`
makes at most `r.1` encryption-oracle queries and every request word has length at most `r.2`. -/
@[expose] def CBCWithinQueries (n : ℕ) (r : ℕ × ℕ) (adversary : OracleDistinguisher) : Prop :=
  (adversary n []).IsQueryBounded r.1 ∧
    (adversary n []).QueriesSatisfy fun req => req.2.length ≤ r.2

/-- **Word-level query-bounded concrete CBC CPA security** (no computational runtime bound):
if `E` satisfies a concrete `q`-query PRP bound `εPRP n q`, every `(Q, L)`-bounded CPA adversary has
advantage against `E.cbcEncrypt` at most `2 * εPRP n (Q * (L / E.blockLen n)) + 4 * ((Q * L).choose
2) / 2 ^ E.blockLen n`. -/
theorem BlockCipher.cbcEncrypt_indistinguishableWithin_queries (E : BlockCipher)
    {εPRP : ℕ → ℕ → ℝ≥0}
    (hPRP : Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (E.prpRealGame A n))
      (fun A n => ProbComp.eval (prpIdealGame E.blockLen A n))
      Game.WithinQueries εPRP) :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (symmetricCPAGameOn (fun m => blockPairValid (E.blockLen m))
        (fun m => BitString.sampleList (E.keyLen m)) E.cbcEncrypt A false n))
      (fun A n => ProbComp.eval (symmetricCPAGameOn (fun m => blockPairValid (E.blockLen m))
        (fun m => BitString.sampleList (E.keyLen m)) E.cbcEncrypt A true n))
      CBCWithinQueries
      (fun n r => cbcConcreteError (εPRP n (r.1 * (r.2 / E.blockLen n))) r.1 r.2
        (E.blockLen n)) := by
  intro n r adversary ⟨hQ, hL⟩
  have hle := E.advantage_cbcEncrypt_le adversary hQ hL
  have h0 := hPRP n (r.1 * (r.2 / E.blockLen n)) (E.cbcToPrpDistinguisher adversary false)
    (E.isQueryBounded_cbcToPrpDistinguisher adversary false hQ hL)
  have h1 := hPRP n (r.1 * (r.2 / E.blockLen n)) (E.cbcToPrpDistinguisher adversary true)
    (E.isQueryBounded_cbcToPrpDistinguisher adversary true hQ hL)
  dsimp only
  rw [cbcConcreteError, cbcCollisionError, ← NNReal.coe_le_coe]
  simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_ofNat,
    NNReal.coe_natCast]
  linarith [NNReal.coe_le_coe.mpr h0, NNReal.coe_le_coe.mpr h1]

/-- **Asymptotic `SymmetricINDCPAOn` recovery from query-bounded concrete PRP security** (Theorem
5.4): if `E` has negligible `εPRP` on polynomial query schedules and super-polynomial block space
`2 ^ E.blockLen n`, `E.cbcEncrypt` is `SymmetricINDCPAOn`. -/
theorem BlockCipher.indcpa_cbcEncrypt_of_queryBounded (E : BlockCipher) {εPRP : ℕ → ℕ → ℝ≥0}
    (hPRP : Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (E.prpRealGame A n))
      (fun A n => ProbComp.eval (prpIdealGame E.blockLen A n))
      Game.WithinQueries εPRP)
    (hnegPRP : ∀ Q : ℕ → ℕ, PolynomiallyBounded Q → Negligible (fun n => εPRP n (Q n)))
    (hnegBlock : Negligible fun n => ((2 : ℝ≥0) ^ E.blockLen n)⁻¹) :
    SymmetricINDCPAOn (fun n => blockPairValid (E.blockLen n))
      (fun n => BitString.sampleList (E.keyLen n)) E.cbcEncrypt := by
  have hprp_asymp : E.PRP :=
    Game.Indistinguishable.of_queryBounded εPRP hPRP hnegPRP
  exact hprp_asymp.indcpa_cbcEncrypt hnegBlock

/-- **Conditional computational concrete transfer**: given any resource class
`Within` with a reduction map `mapRes` and query-length witness `qRes` preserving `Within` on
both fixed-bit reductions `E.cbcToPrpDistinguisher A b`, PRP `(Within, εPRP)`-security yields CBC
CPA `(TargetWithin, cbcConcreteError (εPRP n (mapRes n r)) (qRes n r).1 (qRes n r).2
(E.blockLen n))`-security. -/
theorem BlockCipher.cbcEncrypt_indistinguishableWithin_of_reduction
    {Resource TargetResource : Type*} (E : BlockCipher)
    {Within : ℕ → Resource → OracleDistinguisher → Prop}
    {TargetWithin : ℕ → TargetResource → OracleDistinguisher → Prop}
    {εPRP : ℕ → Resource → ℝ≥0}
    (hPRP : Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (E.prpRealGame A n))
      (fun A n => ProbComp.eval (prpIdealGame E.blockLen A n))
      Within εPRP)
    (mapRes : ℕ → TargetResource → Resource)
    (qRes : ℕ → TargetResource → ℕ × ℕ)
    (hqueries : ∀ n r A, TargetWithin n r A → CBCWithinQueries n (qRes n r) A)
    (hred : ∀ n r A, TargetWithin n r A →
      Within n (mapRes n r) (E.cbcToPrpDistinguisher A false) ∧
      Within n (mapRes n r) (E.cbcToPrpDistinguisher A true)) :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (symmetricCPAGameOn (fun m => blockPairValid (E.blockLen m))
        (fun m => BitString.sampleList (E.keyLen m)) E.cbcEncrypt A false n))
      (fun A n => ProbComp.eval (symmetricCPAGameOn (fun m => blockPairValid (E.blockLen m))
        (fun m => BitString.sampleList (E.keyLen m)) E.cbcEncrypt A true n))
      TargetWithin
      (fun n r => cbcConcreteError (εPRP n (mapRes n r)) (qRes n r).1 (qRes n r).2
        (E.blockLen n)) := by
  intro n r adversary hW
  obtain ⟨hQ, hL⟩ := hqueries n r adversary hW
  obtain ⟨h0W, h1W⟩ := hred n r adversary hW
  have hle := E.advantage_cbcEncrypt_le adversary hQ hL
  have h0 := hPRP n (mapRes n r) (E.cbcToPrpDistinguisher adversary false) h0W
  have h1 := hPRP n (mapRes n r) (E.cbcToPrpDistinguisher adversary true) h1W
  dsimp only
  rw [cbcConcreteError, cbcCollisionError, ← NNReal.coe_le_coe]
  simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_ofNat,
    NNReal.coe_natCast]
  linarith [NNReal.coe_le_coe.mpr h0, NNReal.coe_le_coe.mpr h1]

/-! ### 4. Total-variation (`CloseTo`) key-perturbation stability -/

/-- **Typed key-perturbation stability (`CloseTo`)**: if a block-mode CPA game draws keys from
`keyGen n` satisfying `CloseTo (ProbComp.eval (keyGen n)) (PMF.uniformOfFintype (Key n)) (δ n r)`,
any `CBCBlockWithin`-secure ideal-key bound transfers with an additive `2 * δ n r` loss. -/
theorem cbcCpaGame_indistinguishableWithin_of_keyCloseTo {Key : ℕ → Type}
    [∀ n, Fintype (Key n)] [∀ n, Nonempty (Key n)]
    {Resource : Type*} {Within : ℕ → Resource → ((m : ℕ) → BlockModeAdversary m) → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    (F : (n : ℕ) → Key n → BitString n → BitString n) (ℓ : ℕ → ℕ)
    (keyGen : (n : ℕ) → ProbComp (Key n)) (δ : ℕ → Resource → ℝ≥0)
    (hbase : Game.IndistinguishableWithin
      (fun A n => cbcCpaGame (F n) (ℓ n) false (A n))
      (fun A n => cbcCpaGame (F n) (ℓ n) true (A n)) Within ε)
    (hclose : ∀ n r, Probability.CloseTo (ProbComp.eval (keyGen n))
      (Probability.PMF.uniformOfFintype (Key n)) (δ n r : ℝ≥0∞)) :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (do
        let key ← keyGen n
        ProbOracleComp.run (A n) (blockModeOracle (cbcEncryptBlocks (F n key)) (ℓ n) false)))
      (fun A n => ProbComp.eval (do
        let key ← keyGen n
        ProbOracleComp.run (A n) (blockModeOracle (cbcEncryptBlocks (F n key)) (ℓ n) true)))
      Within (fun n r => ε n r + 2 * δ n r) := by
  intro n r A hW
  have hbit (b : Bool) : Game.advantage
      (ProbComp.eval (do
        let key ← keyGen n
        ProbOracleComp.run (A n) (blockModeOracle (cbcEncryptBlocks (F n key)) (ℓ n) b)))
      (cbcCpaGame (F n) (ℓ n) b (A n)) ≤ δ n r := by
    rw [cbcCpaGame, blockModeCpaExperiment, ProbComp.eval_bind, ProbComp.eval_bind,
      ProbComp.eval_uniform]
    exact Game.advantage_bind_le_of_closeTo (hclose n r) _
  let g0 := ProbComp.eval (do
    let key ← keyGen n
    ProbOracleComp.run (A n) (blockModeOracle (cbcEncryptBlocks (F n key)) (ℓ n) false))
  let g1 := ProbComp.eval (do
    let key ← keyGen n
    ProbOracleComp.run (A n) (blockModeOracle (cbcEncryptBlocks (F n key)) (ℓ n) true))
  have htri1 := Game.advantage_triangle g0 (cbcCpaGame (F n) (ℓ n) false (A n)) g1
  have htri2 := Game.advantage_triangle (cbcCpaGame (F n) (ℓ n) false (A n))
    (cbcCpaGame (F n) (ℓ n) true (A n)) g1
  have h0 := hbit false
  have h1 : Game.advantage (cbcCpaGame (F n) (ℓ n) true (A n)) g1 ≤ δ n r := by
    rw [Game.advantage_comm]; exact hbit true
  calc
    Game.advantage g0 g1
        ≤ Game.advantage g0 (cbcCpaGame (F n) (ℓ n) false (A n)) +
            Game.advantage (cbcCpaGame (F n) (ℓ n) false (A n)) g1 := htri1
    _ ≤ Game.advantage g0 (cbcCpaGame (F n) (ℓ n) false (A n)) +
            (Game.advantage (cbcCpaGame (F n) (ℓ n) false (A n))
              (cbcCpaGame (F n) (ℓ n) true (A n)) +
              Game.advantage (cbcCpaGame (F n) (ℓ n) true (A n)) g1) :=
        add_le_add le_rfl htri2
    _ ≤ δ n r + (ε n r + δ n r) := add_le_add h0 (add_le_add (hbase n r A hW) h1)
    _ = ε n r + 2 * δ n r := by ring

/-- **Word-level key-perturbation stability (`CloseTo`)**: if `keyGen n` is `δ n r`-close in total
variation to `BitString.sampleList (E.keyLen n)`, every `CBCWithinQueries` adversary has CPA
advantage against `symmetricCPAGameOn ... keyGen E.cbcEncrypt` at most `cbcConcreteError ... + 2 *
δ n r`. -/
theorem BlockCipher.cbcEncrypt_indistinguishableWithin_queries_of_keyCloseTo (E : BlockCipher)
    {εPRP : ℕ → ℕ → ℝ≥0}
    (hPRP : Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (E.prpRealGame A n))
      (fun A n => ProbComp.eval (prpIdealGame E.blockLen A n))
      Game.WithinQueries εPRP)
    (keyGen : ℕ → ProbComp (List Bool)) (δ : ℕ → ℕ × ℕ → ℝ≥0)
    (hclose : ∀ n r, Probability.CloseTo (ProbComp.eval (keyGen n))
      (ProbComp.eval (BitString.sampleList (E.keyLen n))) (δ n r : ℝ≥0∞)) :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (symmetricCPAGameOn (fun m => blockPairValid (E.blockLen m))
        keyGen E.cbcEncrypt A false n))
      (fun A n => ProbComp.eval (symmetricCPAGameOn (fun m => blockPairValid (E.blockLen m))
        keyGen E.cbcEncrypt A true n))
      CBCWithinQueries
      (fun n r => cbcConcreteError (εPRP n (r.1 * (r.2 / E.blockLen n))) r.1 r.2
        (E.blockLen n) + 2 * δ n r) := by
  intro n r adversary hW
  have hbit (b : Bool) : Game.advantage
      (ProbComp.eval (symmetricCPAGameOn (fun m => blockPairValid (E.blockLen m))
        keyGen E.cbcEncrypt adversary b n))
      (ProbComp.eval (symmetricCPAGameOn (fun m => blockPairValid (E.blockLen m))
        (fun m => BitString.sampleList (E.keyLen m)) E.cbcEncrypt adversary b n)) ≤ δ n r := by
    simp only [symmetricCPAGameOn, ProbComp.eval_bind]
    exact Game.advantage_bind_le_of_closeTo (hclose n r) _
  have h0 := hbit false
  have h1 : Game.advantage
      (ProbComp.eval (symmetricCPAGameOn (fun m => blockPairValid (E.blockLen m))
        (fun m => BitString.sampleList (E.keyLen m)) E.cbcEncrypt adversary true n))
      (ProbComp.eval (symmetricCPAGameOn (fun m => blockPairValid (E.blockLen m))
        keyGen E.cbcEncrypt adversary true n)) ≤ δ n r := by
    rw [Game.advantage_comm]; exact hbit true
  have hbase := E.cbcEncrypt_indistinguishableWithin_queries hPRP n r adversary hW
  let g0 := ProbComp.eval (symmetricCPAGameOn (fun m => blockPairValid (E.blockLen m))
    keyGen E.cbcEncrypt adversary false n)
  let g1 := ProbComp.eval (symmetricCPAGameOn (fun m => blockPairValid (E.blockLen m))
    keyGen E.cbcEncrypt adversary true n)
  let m0 := ProbComp.eval (symmetricCPAGameOn (fun m => blockPairValid (E.blockLen m))
    (fun m => BitString.sampleList (E.keyLen m)) E.cbcEncrypt adversary false n)
  let m1 := ProbComp.eval (symmetricCPAGameOn (fun m => blockPairValid (E.blockLen m))
    (fun m => BitString.sampleList (E.keyLen m)) E.cbcEncrypt adversary true n)
  have htri1 := Game.advantage_triangle g0 m0 g1
  have htri2 := Game.advantage_triangle m0 m1 g1
  dsimp only
  calc
    Game.advantage g0 g1
        ≤ Game.advantage g0 m0 + Game.advantage m0 g1 := htri1
    _ ≤ Game.advantage g0 m0 + (Game.advantage m0 m1 + Game.advantage m1 g1) :=
        add_le_add le_rfl htri2
    _ ≤ δ n r + (cbcConcreteError (εPRP n (r.1 * (r.2 / E.blockLen n))) r.1 r.2
            (E.blockLen n) + δ n r) :=
        add_le_add h0 (add_le_add hbase h1)
    _ = cbcConcreteError (εPRP n (r.1 * (r.2 / E.blockLen n))) r.1 r.2
          (E.blockLen n) + 2 * δ n r := by ring

/-! ### 5. Concrete breaks, collision sharpness, and non-vacuity refutations -/

private theorem zipWith_xor_zeros :
    ∀ (u : List Bool) {n : ℕ}, u.length = n → List.zipWith xor u (List.replicate n false) = u
  | [], 0, _ => rfl
  | b :: u, n + 1, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp [List.replicate_succ, zipWith_xor_zeros u h]

/-- Standard `0`-th unit vector in `BitString (n + 1)` (`true` at coordinate `0`,
`false` elsewhere). -/
@[expose] def oneBitBlock (n : ℕ) : BitString (n + 1) := fun i => decide (i.val = 0)

theorem oneBitBlock_ne_zero (n : ℕ) : oneBitBlock n ≠ 0 := by
  intro h
  have := congrFun h 0
  simp [oneBitBlock] at this

/-- Typed `2`-block CPA adversary breaking identity-function CBC mode (`f = id`) with advantage `1`:
queries `([0, 0], [0, oneBitBlock n])` and checks whether the two ciphertext blocks agree. -/
@[expose] def cbcTwoBlockIdBlockAdversary : (n : ℕ) → BlockModeAdversary n
  | 0 => pure false
  | n + 1 => do
    let ans ← ProbOracleComp.query (spec := BlockModeSpec (n + 1)) ([0, 0], [0, oneBitBlock n])
    return match ans.2 with | [c₁, c₂] => decide (c₁ = c₂) | _ => false

/-- `cbcTwoBlockIdBlockAdversary (n + 1)` asks `2` blocks (`CBCBlockWithin (fun _ => 2) (n + 1) 2`).
-/
theorem isCostBounded_cbcTwoBlockIdBlockAdversary (n : ℕ) :
    CBCBlockWithin (fun _ => 2) (n + 1) 2 cbcTwoBlockIdBlockAdversary := by
  dsimp only [CBCBlockWithin, cbcTwoBlockIdBlockAdversary]
  refine (ProbOracleComp.isCostBounded_query_bind fun _ =>
    OracleComp.IsCostBounded.pure _ 0).mono ?_
  simp [blockModeBlocks]

/-- Against the identity block function, `cbcTwoBlockIdBlockAdversary (n + 1)` has CPA advantage
exactly `1`. -/
theorem advantage_cbcCpaGame_id_eq_one (n : ℕ) :
    Game.advantage
      (cbcCpaGame (fun (_ : Unit) (x : BitString (n + 1)) => x) 2 false
        (cbcTwoBlockIdBlockAdversary (n + 1)))
      (cbcCpaGame (fun (_ : Unit) (x : BitString (n + 1)) => x) 2 true
        (cbcTwoBlockIdBlockAdversary (n + 1))) = 1 := by
  have hbit (b : Bool) :
      cbcCpaGame (fun (_ : Unit) (x : BitString (n + 1)) => x) 2 b
        (cbcTwoBlockIdBlockAdversary (n + 1)) = PMF.pure (!b) := by
    rw [cbcCpaGame, blockModeCpaExperiment]
    simp only [cbcTwoBlockIdBlockAdversary, ProbOracleComp.run_bind, ProbOracleComp.run_query,
      ProbOracleComp.run_pure, blockModeOracle, blockModeSelect, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    have hsel : (if ([0, 0] : List (BitString (n + 1))).length =
          ([0, oneBitBlock n] : List (BitString (n + 1))).length ∧
          ([0, 0] : List (BitString (n + 1))).length ≤ 2 then
          if b then [0, oneBitBlock n] else [0, 0] else []) =
        if b then [0, oneBitBlock n] else [0, 0] := by simp
    rw [← PMF.bind_const (Probability.PMF.uniformOfFintype Unit) (PMF.pure (!b))]
    refine PMF.bind_congr_on_support _ _ _ fun _ _ => ?_
    rw [← PMF.bind_const (Probability.PMF.uniformOfFintype (BitString (n + 1))) (PMF.pure (!b))]
    refine PMF.bind_congr_on_support _ _ _ fun iv _ => ?_
    cases b
    · simp
    · simp [oneBitBlock_ne_zero]
  rw [hbit false, hbit true]
  simp [Game.succProbability]

/-- **Typed non-vacuity refutation**: with the identity block function, no bound strictly below `1`
holds in `CBCBlockWithin (fun _ => 2)` at any `n + 1 ≥ 1`. -/
theorem not_cbcCpaGame_id_indistinguishableWithin (n : ℕ) {ε : ℕ → ℕ → ℝ≥0}
    (hε : ε (n + 1) 2 < 1) :
    ¬ Game.IndistinguishableWithin
        (fun A m => cbcCpaGame (fun (_ : Unit) (x : BitString m) => x) 2 false (A m))
        (fun A m => cbcCpaGame (fun (_ : Unit) (x : BitString m) => x) 2 true (A m))
        (CBCBlockWithin (fun _ => 2)) ε :=
  Game.IndistinguishableWithin.not_of_lt (n + 1) 2 cbcTwoBlockIdBlockAdversary
    (isCostBounded_cbcTwoBlockIdBlockAdversary n)
    ((advantage_cbcCpaGame_id_eq_one n).symm ▸ hε)

/-- Helper loop for `cbcIVCollisionBlockAdversary`: makes `q` single-block queries `([0],
[oneBitBlock n])` and returns `true` iff any reply equals `(iv₀, [c₀])`. -/
@[expose] def cbcIVCollisionLoop (n : ℕ) (iv₀ c₀ : BitString (n + 1)) :
    ℕ → BlockModeAdversary (n + 1)
  | 0 => pure false
  | q + 1 => do
    let ans ← ProbOracleComp.query (spec := BlockModeSpec (n + 1)) ([0], [oneBitBlock n])
    if ans.1 == iv₀ && ans.2 == [c₀] then pure true else cbcIVCollisionLoop n iv₀ c₀ q

/-- Typed universal `(1 + q)`-query IV-collision distinguisher against CBC mode: records `(iv₀, c₀)`
on `([0], [0])` and compares against `q` subsequent queries `([0], [oneBitBlock n])`. -/
@[expose] def cbcIVCollisionBlockAdversary (q : ℕ) : (n : ℕ) → BlockModeAdversary n
  | 0 => pure false
  | n + 1 => do
    let ans ← ProbOracleComp.query (spec := BlockModeSpec (n + 1)) ([0], [0])
    match ans.2 with
    | [c₀] => cbcIVCollisionLoop n ans.1 c₀ q
    | _ => pure false

/-- `cbcIVCollisionBlockAdversary q (n + 1)` asks at most `1 + q` blocks under block cap `1`. -/
theorem isCostBounded_cbcIVCollisionBlockAdversary (q n : ℕ) :
    CBCBlockWithin (fun _ => 1) (n + 1) (1 + q) (cbcIVCollisionBlockAdversary q) := by
  have hloop : ∀ (iv₀ c₀ : BitString (n + 1)) (k : ℕ),
      OracleComp.IsCostBounded (blockModeCost 1) (cbcIVCollisionLoop n iv₀ c₀ k) k := by
    intro iv₀ c₀ k
    induction k with
    | zero => exact OracleComp.IsCostBounded.pure false 0
    | succ k ih =>
      dsimp only [cbcIVCollisionLoop]
      refine (ProbOracleComp.isCostBounded_query_bind (n := k) fun ans => ?_).mono ?_
      · split_ifs
        · exact (OracleComp.IsCostBounded.pure true 0).mono (Nat.zero_le k)
        · exact ih
      · simp [blockModeBlocks]
  dsimp only [CBCBlockWithin, cbcIVCollisionBlockAdversary]
  refine (ProbOracleComp.isCostBounded_query_bind (n := q) fun ans => ?_).mono ?_
  · cases ans.2 with
    | nil => exact (OracleComp.IsCostBounded.pure false 0).mono (Nat.zero_le q)
    | cons c₀ tl =>
      cases tl with
      | nil => exact hloop ans.1 c₀ q
      | cons _ _ => exact (OracleComp.IsCostBounded.pure false 0).mono (Nat.zero_le q)
  · simp [blockModeBlocks]

private theorem eval_cbcIVCollisionLoop_true {n : ℕ} {f : BitString (n + 1) → BitString (n + 1)}
    (hinj : Function.Injective f) (iv₀ : BitString (n + 1)) (q : ℕ) :
    ProbComp.eval ((cbcIVCollisionLoop n iv₀ (f iv₀) q).run
      (blockModeOracle (cbcEncryptBlocks f) 1 true)) = PMF.pure false := by
  induction q with
  | zero => simp [cbcIVCollisionLoop]
  | succ q ih =>
    have hsel : blockModeSelect (n := n + 1) 1 true ([0], [oneBitBlock n]) = [oneBitBlock n] := by
      simp [blockModeSelect]
    simp only [cbcIVCollisionLoop, ProbOracleComp.run_bind, ProbOracleComp.run_query,
      blockModeOracle, hsel, cbcEncryptBlocks, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    rw [← PMF.bind_const (Probability.PMF.uniformOfFintype (BitString (n + 1))) (PMF.pure false)]
    refine PMF.bind_congr_on_support _ _ _ fun iv _ => ?_
    by_cases heq : iv = iv₀
    · subst heq
      have hne : f (iv + oneBitBlock n) ≠ f iv := by
        intro hf
        have : oneBitBlock n = 0 := by
          simpa [BitString.add_self] using congrArg (iv + ·) (hinj hf)
        exact oneBitBlock_ne_zero n this
      simp [hne, ih]
    · simp [heq, ih]

private theorem eval_cbcIVCollisionLoop_false_apply_false {n : ℕ}
    (f : BitString (n + 1) → BitString (n + 1)) (iv₀ : BitString (n + 1)) (q : ℕ) :
    (ProbComp.eval ((cbcIVCollisionLoop n iv₀ (f iv₀) q).run
      (blockModeOracle (cbcEncryptBlocks f) 1 false))) false =
      (((1 - ((2 : ℝ≥0) ^ (n + 1))⁻¹) ^ q : ℝ≥0) : ℝ≥0∞) := by
  induction q with
  | zero => simp [cbcIVCollisionLoop]
  | succ q ih =>
    have hsel : blockModeSelect (n := n + 1) 1 false ([0], [oneBitBlock n]) = [0] := by
      simp [blockModeSelect]
    have hcard0 : Fintype.card (BitString (n + 1)) = 2 ^ (n + 1) := by simp
    simp only [cbcIVCollisionLoop, ProbOracleComp.run_bind, ProbOracleComp.run_query,
      blockModeOracle, hsel, cbcEncryptBlocks, add_zero, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind,
      PMF.bind_apply, PMF.uniformOfFintype_apply, hcard0]
    let p : ℝ≥0∞ := (((1 - ((2 : ℝ≥0) ^ (n + 1))⁻¹) ^ q : ℝ≥0) : ℝ≥0∞)
    let u : ℝ≥0∞ := ((2 : ℝ≥0∞) ^ (n + 1))⁻¹
    have hterm : ∀ iv : BitString (n + 1),
        ((2 ^ (n + 1) : ℕ) : ℝ≥0∞)⁻¹ *
          ((if (iv == iv₀ && ([f iv] == [f iv₀])) = true then pure true
            else cbcIVCollisionLoop n iv₀ (f iv₀) q).run
              (blockModeOracle (cbcEncryptBlocks f) 1 false)).eval false =
        if iv ≠ iv₀ then u * p else 0 := by
      intro iv
      by_cases heq : iv = iv₀
      · subst heq; simp [ProbOracleComp.run_pure]
      · simp [heq, ih, u, p]
    have hcard : Fintype.card (BitString (n + 1)) - 1 = 2 ^ (n + 1) - 1 := by simp
    rw [tsum_congr hterm, tsum_fintype, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, hcard, nsmul_eq_mul]
    have hstep : ((2 ^ (n + 1) - 1 : ℕ) : ℝ≥0∞) * u =
        ((1 - ((2 : ℝ≥0) ^ (n + 1))⁻¹ : ℝ≥0) : ℝ≥0∞) := by
      have hpos : (1 : ℕ) ≤ 2 ^ (n + 1) := Nat.one_le_pow _ _ (by omega)
      have hne : ((2 : ℝ≥0) ^ (n + 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
      have hu : u = ((((2 : ℝ≥0) ^ (n + 1))⁻¹ : ℝ≥0) : ℝ≥0∞) := by
        dsimp only [u]
        rw [ENNReal.coe_inv hne, ENNReal.coe_pow, ENNReal.coe_ofNat]
      rw [← ENNReal.coe_natCast, hu, ← ENNReal.coe_mul]
      congr 1
      rw [← NNReal.coe_inj, NNReal.coe_mul, NNReal.coe_natCast,
        NNReal.coe_sub (inv_le_one_of_one_le₀ (by exact_mod_cast hpos)),
        NNReal.coe_one, NNReal.coe_inv, NNReal.coe_pow, NNReal.coe_ofNat]
      rw [Nat.cast_sub hpos, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_mul,
        mul_inv_cancel₀ (by positivity), one_mul]
    rw [← mul_assoc, hstep]
    dsimp only [p]
    rw [← ENNReal.coe_mul, ← pow_succ']

/-- **Exact typed IV-collision advantage** (`1 - (1 - 2 ^ -(n + 1)) ^ q`): against ANY keyed
permutation `E : Key → Equiv.Perm (BitString (n + 1))`, `cbcIVCollisionBlockAdversary q (n + 1)`
outputs `true` with probability `0` under `bit = true` and `1 - (1 - 2 ^ -(n + 1)) ^ q` under
`bit = false`. -/
theorem advantage_cbcCpaGame_ivCollision_eq {Key : Type} [Fintype Key] [Nonempty Key] {n : ℕ}
    (E : Key → Equiv.Perm (BitString (n + 1))) (q : ℕ) :
    Game.advantage
      (cbcCpaGame (fun k => ⇑(E k)) 1 false (cbcIVCollisionBlockAdversary q (n + 1)))
      (cbcCpaGame (fun k => ⇑(E k)) 1 true (cbcIVCollisionBlockAdversary q (n + 1))) =
      1 - (1 - ((2 : ℝ≥0) ^ (n + 1))⁻¹) ^ q := by
  have hsel (b : Bool) : blockModeSelect (n := n + 1) 1 b ([0], [0]) = [0] := by
    simp [blockModeSelect]
  have h1 : cbcCpaGame (fun k => ⇑(E k)) 1 true (cbcIVCollisionBlockAdversary q (n + 1)) =
      PMF.pure false := by
    rw [cbcCpaGame, blockModeCpaExperiment, ProbComp.eval_bind, ProbComp.eval_uniform,
      ← PMF.bind_const (Probability.PMF.uniformOfFintype Key) (PMF.pure false)]
    refine PMF.bind_congr_on_support _ _ _ fun k _ => ?_
    simp only [cbcIVCollisionBlockAdversary, ProbOracleComp.run_bind, ProbOracleComp.run_query,
      blockModeOracle, hsel true, cbcEncryptBlocks, add_zero, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    rw [← PMF.bind_const (Probability.PMF.uniformOfFintype (BitString (n + 1))) (PMF.pure false)]
    exact PMF.bind_congr_on_support _ _ _ fun iv _ =>
      eval_cbcIVCollisionLoop_true (E k).injective iv q
  have h0f : (cbcCpaGame (fun k => ⇑(E k)) 1 false
      (cbcIVCollisionBlockAdversary q (n + 1))) false =
      (((1 - ((2 : ℝ≥0) ^ (n + 1))⁻¹) ^ q : ℝ≥0) : ℝ≥0∞) := by
    rw [cbcCpaGame, blockModeCpaExperiment, ProbComp.eval_bind, ProbComp.eval_uniform]
    refine Probability.PMF.bind_apply_of_forall _ fun k => ?_
    simp only [cbcIVCollisionBlockAdversary, ProbOracleComp.run_bind, ProbOracleComp.run_query,
      blockModeOracle, hsel false, cbcEncryptBlocks, add_zero, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    exact Probability.PMF.bind_apply_of_forall _ fun iv =>
      eval_cbcIVCollisionLoop_false_apply_false (fun x => E k x) iv q
  rw [h1, Game.advantage_pure_false,
    eq_tsub_of_add_eq (Game.succProbability_add_failProbability _),
    Game.failProbability, h0f, ENNReal.toNNReal_coe]

/-- **Universal typed collision sharpness refutation**: for ANY keyed permutation `E`, no concrete
error bound in `CBCBlockWithin (fun _ => 1)` at `(n + 1, 1 + q)` can beat
`1 - (1 - 2 ^ -(n + 1)) ^ q`. -/
theorem not_cbcCpaGame_prp_lt_ivCollision {Key : ℕ → Type}
    [∀ m, Fintype (Key m)] [∀ m, Nonempty (Key m)]
    (E : (m : ℕ) → Key m → Equiv.Perm (BitString m)) (n q : ℕ) {ε : ℕ → ℕ → ℝ≥0}
    (hε : ε (n + 1) (1 + q) < 1 - (1 - ((2 : ℝ≥0) ^ (n + 1))⁻¹) ^ q) :
    ¬ Game.IndistinguishableWithin
        (fun A m => cbcCpaGame (fun k => ⇑(E m k)) 1 false (A m))
        (fun A m => cbcCpaGame (fun k => ⇑(E m k)) 1 true (A m))
        (CBCBlockWithin (fun _ => 1)) ε :=
  Game.IndistinguishableWithin.not_of_lt (n + 1) (1 + q) (cbcIVCollisionBlockAdversary q)
    (isCostBounded_cbcIVCollisionBlockAdversary q n)
    ((advantage_cbcCpaGame_ivCollision_eq (E (n + 1)) q).symm ▸ hε)

/-- The identity `BlockCipher` (`keyLen = id`, `blockLen = id`, `encrypt _ _ x = x`,
`decrypt _ _ y = y`), used to witness `= 1` word-level non-vacuity of the `PRP` hypothesis. -/
@[expose] def cbcIdBlockCipher : BlockCipher where
  keyLen := id
  blockLen := id
  keyLen_polyTime := ComputableInPolyTime.id'
  blockLen_polyTime := ComputableInPolyTime.id'
  encrypt _ _ x := x
  decrypt _ _ y := y
  encrypt_polyTime := by polytime
  decrypt_polyTime := by polytime
  length_encrypt _ _ _ _ hx := hx
  length_decrypt _ _ _ _ hy := hy
  decrypt_encrypt _ _ _ _ _ := rfl
  encrypt_decrypt _ _ _ _ _ := rfl

/-- Word-level `1`-query, `2`-block CPA distinguisher against `cbcIdBlockCipher`: queries
`(0^{2n}, 0^n ++ 1^n)` and tests whether the two ciphertext blocks after the IV coincide. -/
@[expose] def cbcTwoBlockIdWordAttack : OracleDistinguisher :=
  fun n _ =>
    (fun reply => (reply.drop n).take n == reply.drop (2 * n)) <$>
      (List.take (3 * n) <$> ProbOracleComp.query
        ((), encProd encBits encBits
          (List.replicate (2 * n) false,
           List.replicate n false ++ List.replicate n true)))

/-- `cbcTwoBlockIdWordAttack` is uniform strict oracle PPT (`IsOraclePPT encBool`). -/
theorem isOraclePPT_cbcTwoBlockIdWordAttack : IsOraclePPT encBool cbcTwoBlockIdWordAttack := by
  have hreq : ComputableInPolyTime
      (fun p : ℕ × List Bool =>
        encProd encBits encBits
          (List.replicate (2 * p.1) false,
           List.replicate p.1 false ++ List.replicate p.1 true))
      (encProd encUnary encBits) encBits := by polytime
  have hlim : ComputableInPolyTime (fun p : ℕ × List Bool => 3 * p.1)
      (encProd encUnary encBits) encUnary := by polytime
  have hout : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool =>
        (p.2.drop p.1.1).take p.1.1 == p.2.drop (2 * p.1.1))
      (encProd (encProd encUnary encBits) encBits) encBool := by polytime
  unfold cbcTwoBlockIdWordAttack
  exact ((IsOraclePPTOn.query_take () hreq hlim).map_with hout).isOraclePPT

/-- Request word length of `encProd encBits encBits (m₀, m₁)` when both halves have length `2 * n`.
-/
private theorem encProd_twoBlock_length (n : ℕ) :
    (encProd encBits encBits
      (List.replicate (2 * n) false, List.replicate n false ++ List.replicate n true)).length =
      6 * n + 1 := by
  simp [encProd_apply, encBits_apply, length_delimit, List.length_replicate]
  omega

/-- `cbcTwoBlockIdWordAttack` satisfies `CBCWithinQueries n (1, 6 * n + 1)`. -/
theorem cbcWithinQueries_twoBlockIdWordAttack (n : ℕ) :
    CBCWithinQueries n (1, 6 * n + 1) cbcTwoBlockIdWordAttack := by
  refine ⟨?_, ?_⟩
  · unfold cbcTwoBlockIdWordAttack ProbOracleComp.IsQueryBounded
    rw [OracleComp.isCostBounded_map_iff, OracleComp.isCostBounded_map_iff]
    exact ProbOracleComp.IsQueryBounded.query _
  · unfold cbcTwoBlockIdWordAttack ProbOracleComp.QueriesSatisfy
    rw [OracleComp.queriesSatisfy_map_iff, OracleComp.queriesSatisfy_map_iff]
    exact ProbOracleComp.QueriesSatisfy.query (by dsimp only; rw [encProd_twoBlock_length])

private theorem cbcWordBody_id_twoBlocks {n : ℕ} (k : List Bool) {iv m₁ m₂ : List Bool}
    (hiv : iv.length = n) (hm₁ : m₁.length = n) (hm₂ : m₂.length = n) :
    cbcWordBody (fun _ x => x) n k iv (m₁ ++ m₂) =
      List.zipWith xor iv m₁ ++ List.zipWith xor (List.zipWith xor iv m₁) m₂ := by
  by_cases hn : n = 0
  · subst hn
    obtain rfl : iv = [] := List.eq_nil_of_length_eq_zero hiv
    obtain rfl : m₁ = [] := List.eq_nil_of_length_eq_zero hm₁
    obtain rfl : m₂ = [] := List.eq_nil_of_length_eq_zero hm₂
    simp [cbcWordBody, BitString.listRows]
  · have h1 : BitString.listRows 1 n m₂ = [m₂] := by
      simpa [BitString.listRows] using BitString.listRows_succ_append 0 n hm₂ []
    have hdiv : (m₁ ++ m₂).length / n = 2 := by
      simp [hm₁, hm₂, ← Nat.two_mul, Nat.mul_div_cancel 2 (Nat.pos_of_ne_zero hn)]
    have h2 : BitString.listRows ((m₁ ++ m₂).length / n) n (m₁ ++ m₂) = [m₁, m₂] := by
      rw [hdiv, BitString.listRows_succ_append 1 n hm₁ m₂, h1]
    unfold cbcWordBody
    rw [h2]
    have l1 : (List.zipWith xor iv m₁).length = n := by simp [hiv, hm₁]
    have l2 : (List.zipWith xor (List.zipWith xor iv m₁) m₂).length = n := by simp [l1, hm₂]
    simp only [List.foldl_cons, List.foldl_nil, List.take_of_length_le l1.le,
      List.take_of_length_le l2.le, List.nil_append]

/-- Against `cbcIdBlockCipher`, `cbcTwoBlockIdWordAttack` achieves CPA advantage exactly `1` at
every `n + 1 ≥ 1`. -/
theorem advantage_cbcEncrypt_cbcIdBlockCipher_eq_one (n : ℕ) :
    Game.advantage
      (ProbComp.eval (symmetricCPAGameOn (fun m => blockPairValid (cbcIdBlockCipher.blockLen m))
        (fun m => BitString.sampleList (cbcIdBlockCipher.keyLen m))
        cbcIdBlockCipher.cbcEncrypt cbcTwoBlockIdWordAttack false (n + 1)))
      (ProbComp.eval (symmetricCPAGameOn (fun m => blockPairValid (cbcIdBlockCipher.blockLen m))
        (fun m => BitString.sampleList (cbcIdBlockCipher.keyLen m))
        cbcIdBlockCipher.cbcEncrypt cbcTwoBlockIdWordAttack true (n + 1))) = 1 := by
  let w := n + 1
  have hval : blockPairValid w (List.replicate (2 * w) false)
      (List.replicate w false ++ List.replicate w true) = true := by
    simp [blockPairValid, Nat.two_mul, Nat.add_mod_right]
  have hbit (b : Bool) : ProbComp.eval (symmetricCPAGameOn
      (fun m => blockPairValid (cbcIdBlockCipher.blockLen m))
      (fun m => BitString.sampleList (cbcIdBlockCipher.keyLen m))
      cbcIdBlockCipher.cbcEncrypt cbcTwoBlockIdWordAttack b w) = PMF.pure (!b) := by
    simp only [symmetricCPAGameOn, symmetricCPAReplyOn, cbcIdBlockCipher, cbcTwoBlockIdWordAttack,
      id_eq, encProd_apply, encBits_apply, undelimit_delimit_append, dropDelimited_delimit_append,
      hval, ↓reduceIte, ProbOracleComp.run_map, ProbOracleComp.run_query, BlockCipher.cbcEncrypt,
      ivModeEncrypt, ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure,
      BitString.eval_sampleList, Function.comp_def, ← PMF.bind_pure_comp,
      PMF.bind_bind, PMF.pure_bind]
    rw [← PMF.bind_const (BitString.uniformList w) (PMF.pure (!b))]
    refine PMF.bind_congr_on_support _ _ _ fun k _ => ?_
    rw [← PMF.bind_const (BitString.uniformList w) (PMF.pure (!b))]
    refine PMF.bind_congr_on_support _ _ _ fun iv hiv => ?_
    have hivLen : iv.length = w := BitString.length_of_mem_support_uniformList hiv
    have h0eq :
        List.replicate (2 * w) false = List.replicate w false ++ List.replicate w false := by
      rw [Nat.two_mul, List.replicate_add]
    have hzf : List.zipWith xor iv (List.replicate w false) = iv := zipWith_xor_zeros iv hivLen
    cases b
    · have hbody : cbcWordBody (fun _ x => x) w k iv (List.replicate (2 * w) false) = iv ++ iv := by
        rw [h0eq, cbcWordBody_id_twoBlocks k hivLen List.length_replicate List.length_replicate,
          hzf, hzf]
      have ht3 : (iv ++ (iv ++ iv)).take (3 * w) = iv ++ (iv ++ iv) :=
        List.take_of_length_le (by simp [hivLen]; omega)
      have hd1 : ((iv ++ (iv ++ iv)).drop w).take w = iv := by
        rw [← hivLen, List.drop_left, List.take_left]
      have hd2 : (iv ++ (iv ++ iv)).drop (2 * w) = iv := by
        rw [Nat.two_mul, ← List.drop_drop, ← hivLen, List.drop_left, List.drop_left]
      simp only [Bool.false_eq_true, ↓reduceIte, hbody, ht3, hd1, hd2, beq_self_eq_true,
        Bool.not_false]
    · have hbody : cbcWordBody (fun _ x => x) w k iv
          (List.replicate w false ++ List.replicate w true) =
          iv ++ List.zipWith xor iv (List.replicate w true) := by
        rw [cbcWordBody_id_twoBlocks k hivLen List.length_replicate List.length_replicate, hzf]
      let c2 := List.zipWith xor iv (List.replicate w true)
      have hc2 : c2.length = w := by simp [c2, hivLen]
      have ht3 : (iv ++ (iv ++ c2)).take (3 * w) = iv ++ (iv ++ c2) :=
        List.take_of_length_le (by simp [hivLen, hc2]; omega)
      have hd1 : ((iv ++ (iv ++ c2)).drop w).take w = iv := by
        rw [← hivLen, List.drop_left, List.take_left]
      have hd2 : (iv ++ (iv ++ c2)).drop (2 * w) = c2 := by
        rw [Nat.two_mul, ← List.drop_drop, ← hivLen, List.drop_left, List.drop_left]
      have hne : iv ≠ c2 := by
        intro heq
        have hhd := congrArg List.head? heq
        cases iv with
        | nil => simp [w] at hivLen
        | cons x xs => simp [c2, w, List.replicate_succ] at hhd
      simp only [↓reduceIte, hbody, Bool.not_true]
      rw [ht3, hd1, hd2, beq_false_of_ne hne]
  rw [hbit false, hbit true]
  simp [Game.succProbability]

/-- **Word-level query-bounded non-vacuity refutation**: for `cbcIdBlockCipher`, no
`CBCWithinQueries` CPA bound strictly below `1` holds at `(n + 1, (1, 6 * (n + 1) + 1))`. -/
theorem not_cbcEncrypt_withinQueries_idCipher (n : ℕ) {ε : ℕ → ℕ × ℕ → ℝ≥0}
    (hε : ε (n + 1) (1, 6 * (n + 1) + 1) < 1) :
    ¬ Game.IndistinguishableWithin
        (fun A m => ProbComp.eval (symmetricCPAGameOn
          (fun k => blockPairValid (cbcIdBlockCipher.blockLen k))
          (fun k => BitString.sampleList (cbcIdBlockCipher.keyLen k))
          cbcIdBlockCipher.cbcEncrypt A false m))
        (fun A m => ProbComp.eval (symmetricCPAGameOn
          (fun k => blockPairValid (cbcIdBlockCipher.blockLen k))
          (fun k => BitString.sampleList (cbcIdBlockCipher.keyLen k))
          cbcIdBlockCipher.cbcEncrypt A true m))
        CBCWithinQueries ε :=
  Game.IndistinguishableWithin.not_of_lt (n + 1) (1, 6 * (n + 1) + 1) cbcTwoBlockIdWordAttack
    (cbcWithinQueries_twoBlockIdWordAttack (n + 1))
    ((advantage_cbcEncrypt_cbcIdBlockCipher_eq_one n).symm ▸ hε)

/-- **Uniform existential-schedule computational non-vacuity refutation** for `cbcIdBlockCipher`
in `Game.WithinTimeAndQueries`. -/
theorem not_cbcEncrypt_withinTimeAndQueries_idCipher :
    ∃ T : ℕ → ℕ → ℕ,
      PolyBounded (fun p : ℕ × ℕ => p.1 + p.2) (Function.uncurry T) ∧
      ∀ (n : ℕ) {ε : ℕ → ℕ × ℕ → ℝ≥0},
        ε (n + 1) (T (n + 1) 0, 1) < 1 →
        ¬ Game.IndistinguishableWithin
            (fun A m => ProbComp.eval (symmetricCPAGameOn
              (fun k => blockPairValid (cbcIdBlockCipher.blockLen k))
              (fun k => BitString.sampleList (cbcIdBlockCipher.keyLen k))
              cbcIdBlockCipher.cbcEncrypt A false m))
            (fun A m => ProbComp.eval (symmetricCPAGameOn
              (fun k => blockPairValid (cbcIdBlockCipher.blockLen k))
              (fun k => BitString.sampleList (cbcIdBlockCipher.keyLen k))
              cbcIdBlockCipher.cbcEncrypt A true m))
            (Game.WithinTimeAndQueries encBool) ε := by
  obtain ⟨T, hpoly, hcomp⟩ :=
    isOraclePPT_iff_exists_polyBounded_computesOracleInTime.mp isOraclePPT_cbcTwoBlockIdWordAttack
  refine ⟨T, hpoly, fun n {_} hε => Game.IndistinguishableWithin.not_of_lt (n + 1)
    (T (n + 1) 0, 1) cbcTwoBlockIdWordAttack
    ⟨Game.withinOracleTime_iff.mpr ⟨T, le_rfl, hcomp⟩,
      (cbcWithinQueries_twoBlockIdWordAttack (n + 1)).1⟩
    ((advantage_cbcEncrypt_cbcIdBlockCipher_eq_one n).symm ▸ hε)⟩

/-- Word-level `2`-query `1`-block CBC collision distinguisher for an arbitrary `BlockCipher E`:
queries `(0^w, 0^w)` and `(0^w, 1^w)` (`w = E.blockLen n`) and checks reply equality. -/
@[expose] def cbcTwoQueryCollisionAttack (E : BlockCipher) : OracleDistinguisher :=
  fun n _ =>
    let w := E.blockLen n
    let m0 := List.replicate w false
    let m1 := List.replicate w true
    do
      let r₁ ← List.take (2 * w) <$> ProbOracleComp.query ((), encProd encBits encBits (m0, m0))
      let r₂ ← List.take (2 * w) <$> ProbOracleComp.query ((), encProd encBits encBits (m0, m1))
      return decide (r₁ = r₂)

/-- `cbcTwoQueryCollisionAttack E` is uniform strict oracle PPT for every `BlockCipher E`. -/
theorem isOraclePPT_cbcTwoQueryCollisionAttack (E : BlockCipher) :
    IsOraclePPT encBool (cbcTwoQueryCollisionAttack E) := by
  have _ := E.blockLen_polyTime
  unfold cbcTwoQueryCollisionAttack
  realize_ppt

/-- Request length bound of `cbcTwoQueryCollisionAttack E`:
`CBCWithinQueries n (2, 3 * E.blockLen n + 1)`. -/
theorem cbcWithinQueries_twoQueryCollisionAttack (E : BlockCipher) (n : ℕ) :
    CBCWithinQueries n (2, 3 * E.blockLen n + 1) (cbcTwoQueryCollisionAttack E) := by
  have hl (b : Bool) : (encProd encBits encBits
      (List.replicate (E.blockLen n) false, List.replicate (E.blockLen n) b)).length =
      3 * E.blockLen n + 1 := by
    simp [encProd_apply, encBits_apply, length_delimit, List.length_replicate]; omega
  refine ⟨?_, ?_⟩
  · unfold cbcTwoQueryCollisionAttack ProbOracleComp.IsQueryBounded
    refine (OracleComp.IsCostBounded.bind (n := 1) (m := 1) ?_ fun _ =>
      (OracleComp.IsCostBounded.bind (n := 1) (m := 0) ?_ fun _ =>
        OracleComp.IsCostBounded.pure _ 0)).mono (by simp)
    all_goals
      rw [OracleComp.isCostBounded_map_iff]
      exact ProbOracleComp.IsQueryBounded.query _
  · unfold cbcTwoQueryCollisionAttack ProbOracleComp.QueriesSatisfy
    refine OracleComp.QueriesSatisfy.bind ?_ fun _ =>
      OracleComp.QueriesSatisfy.bind ?_ fun _ => .pure _
    · rw [OracleComp.queriesSatisfy_map_iff]
      exact ProbOracleComp.QueriesSatisfy.query (by dsimp only; rw [hl false])
    · rw [OracleComp.queriesSatisfy_map_iff]
      exact ProbOracleComp.QueriesSatisfy.query (by dsimp only; rw [hl true])

private theorem cbcWordBody_oneBlock (encFamily : List Bool → List Bool → List Bool)
    {w : ℕ} {k iv m : List Bool} (hm : m.length = w) :
    cbcWordBody encFamily w k iv m = (encFamily k (List.zipWith xor iv m)).take w := by
  by_cases hw : w = 0
  · subst hw
    obtain rfl : m = [] := List.eq_nil_of_length_eq_zero hm
    simp [cbcWordBody, BitString.listRows]
  · have hdiv : m.length / w = 1 := by rw [hm, Nat.div_self (Nat.pos_of_ne_zero hw)]
    have h1 : BitString.listRows 1 w m = [m] := by
      simpa [BitString.listRows] using BitString.listRows_succ_append 0 w hm []
    unfold cbcWordBody
    rw [hdiv, h1]
    simp

private theorem eval_cbcTwoQueryCollisionAttack_true (E : BlockCipher) {n : ℕ}
    (hw : 0 < E.blockLen n) :
    ProbComp.eval (symmetricCPAGameOn (fun m => blockPairValid (E.blockLen m))
      (fun m => BitString.sampleList (E.keyLen m))
      E.cbcEncrypt (cbcTwoQueryCollisionAttack E) true n) = PMF.pure false := by
  let w := E.blockLen n
  have hv0 : blockPairValid (E.blockLen n)
      (List.replicate (E.blockLen n) false) (List.replicate (E.blockLen n) false) = true := by
    simp [blockPairValid]
  have hv1 : blockPairValid (E.blockLen n)
      (List.replicate (E.blockLen n) false) (List.replicate (E.blockLen n) true) = true := by
    simp [blockPairValid]
  simp only [symmetricCPAGameOn, symmetricCPAReplyOn, cbcTwoQueryCollisionAttack,
    encProd_apply, encBits_apply, undelimit_delimit_append, dropDelimited_delimit_append,
    hv0, hv1, ↓reduceIte, ProbOracleComp.run_bind, ProbOracleComp.run_map,
    ProbOracleComp.run_query, BlockCipher.cbcEncrypt, ivModeEncrypt,
    ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, BitString.eval_sampleList,
    Function.comp_def, ← PMF.bind_pure_comp, PMF.bind_bind, PMF.pure_bind]
  rw [← PMF.bind_const (BitString.uniformList (E.keyLen n)) (PMF.pure false)]
  refine PMF.bind_congr_on_support _ _ _ fun k hk => ?_
  have hkLen : k.length = E.keyLen n := BitString.length_of_mem_support_uniformList hk
  rw [← PMF.bind_const (BitString.uniformList w) (PMF.pure false)]
  refine PMF.bind_congr_on_support _ _ _ fun iv1 hiv1 => ?_
  rw [← PMF.bind_const (BitString.uniformList w) (PMF.pure false)]
  refine PMF.bind_congr_on_support _ _ _ fun iv2 hiv2 => ?_
  have hl1 : iv1.length = w := BitString.length_of_mem_support_uniformList hiv1
  have hl2 : iv2.length = w := BitString.length_of_mem_support_uniformList hiv2
  have hzf : List.zipWith xor iv1 (List.replicate w false) = iv1 := zipWith_xor_zeros iv1 hl1
  have hx1 : (List.zipWith xor iv2 (List.replicate w true)).length = w := by simp [hl2]
  have he1 : (E.encrypt n k iv1).length = w := E.length_encrypt n k iv1 hkLen hl1
  have he2 : (E.encrypt n k (List.zipWith xor iv2 (List.replicate w true))).length = w :=
    E.length_encrypt n k _ hkLen hx1
  rw [cbcWordBody_oneBlock _ List.length_replicate, hzf, List.take_of_length_le he1.le,
    List.take_of_length_le (by simp [hl1, he1]; omega),
    cbcWordBody_oneBlock _ List.length_replicate, List.take_of_length_le he2.le,
    List.take_of_length_le (by simp [hl2, he2]; omega)]
  have hne : iv1 ++ E.encrypt n k iv1 ≠
      iv2 ++ E.encrypt n k (List.zipWith xor iv2 (List.replicate w true)) := by
    intro heq
    obtain ⟨hiv_eq, he_eq⟩ := List.append_inj heq (hl1.trans hl2.symm)
    have hdec := congrArg (E.decrypt n k) he_eq
    rw [E.decrypt_encrypt n k iv1 hkLen hl1, E.decrypt_encrypt n k _ hkLen hx1, ← hiv_eq] at hdec
    have hhd := congrArg List.head? hdec
    cases iv1 with
    | nil => simp [w] at hl1; omega
    | cons b bs =>
      have hkp : ∃ k0, w = k0 + 1 := Nat.exists_eq_succ_of_ne_zero hw.ne'
      obtain ⟨k0, hk0⟩ := hkp
      rw [hk0, List.replicate_succ] at hhd
      cases b <;> simp at hhd
  simp [hne]

private theorem le_bind_apply_of_mem_support {α : Type*} (μ : PMF α) (g : α → Game) (c : ℝ≥0∞)
    (hc : ∀ x ∈ μ.support, c ≤ (g x) true) : c ≤ (μ.bind g) true := by
  rw [PMF.bind_apply]
  calc
    c = ∑' x, μ x * c := by rw [ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]
    _ ≤ ∑' x, μ x * (g x) true := by
      refine tsum_le_tsum fun x => ?_
      by_cases hx : x ∈ μ.support
      · exact mul_le_mul_of_nonneg_left (hc x hx) zero_le
      · simp only [PMF.mem_support_iff, not_not] at hx
        rw [hx, zero_mul, zero_mul]

/-- **Universal word-level `2`-query CBC collision lower bound**: for EVERY `BlockCipher E` and
every `n` with `0 < E.blockLen n`, `cbcTwoQueryCollisionAttack E` achieves CPA advantage at least
`((2 : ℝ≥0) ^ E.blockLen n)⁻¹`. -/
theorem inv_two_pow_le_advantage_cbcTwoQueryCollisionAttack (E : BlockCipher) {n : ℕ}
    (hw : 0 < E.blockLen n) :
    ((2 : ℝ≥0) ^ E.blockLen n)⁻¹ ≤
      Game.advantage
        (ProbComp.eval (symmetricCPAGameOn (fun m => blockPairValid (E.blockLen m))
          (fun m => BitString.sampleList (E.keyLen m))
          E.cbcEncrypt (cbcTwoQueryCollisionAttack E) false n))
        (ProbComp.eval (symmetricCPAGameOn (fun m => blockPairValid (E.blockLen m))
          (fun m => BitString.sampleList (E.keyLen m))
          E.cbcEncrypt (cbcTwoQueryCollisionAttack E) true n)) := by
  let w := E.blockLen n
  have hv0 : blockPairValid (E.blockLen n)
      (List.replicate (E.blockLen n) false) (List.replicate (E.blockLen n) false) = true := by
    simp [blockPairValid]
  have hv1 : blockPairValid (E.blockLen n)
      (List.replicate (E.blockLen n) false) (List.replicate (E.blockLen n) true) = true := by
    simp [blockPairValid]
  rw [eval_cbcTwoQueryCollisionAttack_true E hw, Game.advantage_pure_false, Game.succProbability,
    ← ENNReal.coe_le_coe, ENNReal.coe_toNNReal ((ProbComp.eval _).apply_ne_top true)]
  have hfalse : ProbComp.eval (symmetricCPAGameOn (fun m => blockPairValid (E.blockLen m))
      (fun m => BitString.sampleList (E.keyLen m))
      E.cbcEncrypt (cbcTwoQueryCollisionAttack E) false n) =
      (BitString.uniformList (E.keyLen n)).bind fun k =>
        (BitString.uniformList w).bind fun iv1 =>
          (BitString.uniformList w).bind fun iv2 =>
            PMF.pure (decide (
              (iv1 ++ (cbcWordBody (E.encrypt n) w k iv1 (List.replicate w false))).take (2 * w) =
              (iv2 ++ (cbcWordBody (E.encrypt n) w k iv2
                (List.replicate w false))).take (2 * w))) := by
    dsimp only [w]
    simp only [symmetricCPAGameOn, symmetricCPAReplyOn, cbcTwoQueryCollisionAttack,
      encProd_apply, encBits_apply, undelimit_delimit_append, dropDelimited_delimit_append,
      hv0, hv1, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.run_bind, ProbOracleComp.run_map,
      ProbOracleComp.run_query, ProbOracleComp.run_pure, BlockCipher.cbcEncrypt, ivModeEncrypt,
      ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, BitString.eval_sampleList,
      Function.comp_def, ← PMF.bind_pure_comp, PMF.bind_bind, PMF.pure_bind]
  rw [hfalse]
  have hcoe : ((((2 : ℝ≥0) ^ w)⁻¹ : ℝ≥0) : ℝ≥0∞) = ((2 : ℝ≥0∞) ^ w)⁻¹ := by
    have hne : ((2 : ℝ≥0) ^ w) ≠ 0 := pow_ne_zero _ (by norm_num)
    simp [ENNReal.coe_inv hne]
  rw [hcoe]
  refine le_bind_apply_of_mem_support _ _ _ fun k _ => ?_
  refine le_bind_apply_of_mem_support _ _ _ fun iv1 hiv1 => ?_
  have hl1 : iv1.length = w := BitString.length_of_mem_support_uniformList hiv1
  rw [PMF.bind_apply]
  refine le_trans ?_ (le_tsum _ iv1)
  simp [BitString.uniformList_apply, hl1]

/-- **Universal word-level query-bounded collision refutation**: for EVERY `BlockCipher E` and
any `n` with `0 < E.blockLen n`, no `CBCWithinQueries` CPA bound strictly below
`((2 : ℝ≥0) ^ E.blockLen n)⁻¹` holds at `(n, (2, 3 * E.blockLen n + 1))`. -/
theorem not_cbcEncrypt_withinQueries_lt_inv_two_pow (E : BlockCipher) {n : ℕ}
    (hw : 0 < E.blockLen n) {ε : ℕ → ℕ × ℕ → ℝ≥0}
    (hε : ε n (2, 3 * E.blockLen n + 1) < ((2 : ℝ≥0) ^ E.blockLen n)⁻¹) :
    ¬ Game.IndistinguishableWithin
        (fun A m => ProbComp.eval (symmetricCPAGameOn (fun k => blockPairValid (E.blockLen k))
          (fun k => BitString.sampleList (E.keyLen k)) E.cbcEncrypt A false m))
        (fun A m => ProbComp.eval (symmetricCPAGameOn (fun k => blockPairValid (E.blockLen k))
          (fun k => BitString.sampleList (E.keyLen k)) E.cbcEncrypt A true m))
        CBCWithinQueries ε :=
  Game.IndistinguishableWithin.not_of_lt n (2, 3 * E.blockLen n + 1) (cbcTwoQueryCollisionAttack E)
    (cbcWithinQueries_twoQueryCollisionAttack E n)
    (lt_of_lt_of_le hε (inv_two_pow_le_advantage_cbcTwoQueryCollisionAttack E hw))

/-- **Uniform existential-schedule computational collision refutation**: for EVERY `BlockCipher E`,
exhibits one polynomially bounded halting schedule `T` realizing `cbcTwoQueryCollisionAttack E`,
refuting `Game.WithinTimeAndQueries encBool` below `((2 : ℝ≥0) ^ E.blockLen n)⁻¹` whenever
`0 < E.blockLen n`. -/
theorem not_cbcEncrypt_withinTimeAndQueries_lt_inv_two_pow (E : BlockCipher) :
    ∃ T : ℕ → ℕ → ℕ,
      PolyBounded (fun p : ℕ × ℕ => p.1 + p.2) (Function.uncurry T) ∧
      ∀ (n : ℕ) {ε : ℕ → ℕ × ℕ → ℝ≥0}, 0 < E.blockLen n →
        ε n (T n 0, 2) < ((2 : ℝ≥0) ^ E.blockLen n)⁻¹ →
        ¬ Game.IndistinguishableWithin
            (fun A m => ProbComp.eval (symmetricCPAGameOn (fun k => blockPairValid (E.blockLen k))
              (fun k => BitString.sampleList (E.keyLen k)) E.cbcEncrypt A false m))
            (fun A m => ProbComp.eval (symmetricCPAGameOn (fun k => blockPairValid (E.blockLen k))
              (fun k => BitString.sampleList (E.keyLen k)) E.cbcEncrypt A true m))
            (Game.WithinTimeAndQueries encBool) ε := by
  obtain ⟨T, hpoly, hcomp⟩ := isOraclePPT_iff_exists_polyBounded_computesOracleInTime.mp
    (isOraclePPT_cbcTwoQueryCollisionAttack E)
  refine ⟨T, hpoly, fun n {_} hw hε => Game.IndistinguishableWithin.not_of_lt n (T n 0, 2)
    (cbcTwoQueryCollisionAttack E)
    ⟨Game.withinOracleTime_iff.mpr ⟨T, le_rfl, hcomp⟩,
      (cbcWithinQueries_twoQueryCollisionAttack E n).1⟩
    (lt_of_lt_of_le hε (inv_two_pow_le_advantage_cbcTwoQueryCollisionAttack E hw))⟩

end Cslib.Crypto
