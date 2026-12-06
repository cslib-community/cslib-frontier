/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Computational.BGN.Concrete
import CslibFrontier.Crypto.Computational.Benaloh.Concrete
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Crypto.Protocols.BatchVerify.Concrete
import CslibFrontier.Crypto.Protocols.ElGamalMixnet.Concrete
import CslibFrontierTests.Crypto.Benaloh

/-!
# Checked concrete and boundary tests for batch verification, mixnets, BGN, and Benaloh

Exercises concrete games, adaptive `OracleComp.evalWith` distinguishers, torsion and modular
boundaries, `Game.advantage` reductions, and arbitrary-`(Within, ε)` refutations (`not_of_lt`)
across:

* `BatchVerify.Concrete`: adaptive `2`-query `batchCheckAdd` and `batchVerifySchnorrSmall`
  distinguishers via `OracleComp.evalWith`, growing-prime asymptotic security (`∀ᶠ n`), the
  `NoSmallOrder` torsion boundary (`-1 : (ZMod 23)ˣ` vs. its order-`11` subgroup at `L = 4`), and
  arbitrary-`(Within, ε)` refutation of `batchSchnorrSmallSoundnessGame` (`4⁻¹ ≤ succProbability`);
* `ElGamalMixnet.Concrete`: adaptive `2`-query `shuffleChallengeOracle` distinguisher
  (`Game.WithinQueries` advantage `0` and deterministic fallback evaluation via
  `OracleComp.evalWith`), plus arbitrary-`(Within, ε)` refutations when `g = 0` or
  `dec sk ct₀ ≠ dec sk ct₁`;
* `BGN`: pointwise `bgnEncAdvantage_le_subgroupAdvantage` reduction composition across distinct
  `(SourceWithin, TargetWithin, mapRes)`, witness inequality on `testBgn15ZeroA`, and
  arbitrary-`(Within, ε)` refutations for modular `satisfiedCount % q₂` (including length `≥ q₂`)
  and `a = 0`;
* `Benaloh`: `benalohEncAdvantage_le_rthResAdvantage` reduction composition reusing `params35`,
  witness inequality, and arbitrary-`(Within, ε)` refutations for `m₀ % r ≠ m₁ % r` and
  re-randomization mismatch.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteBatchVerifyMixnet

open Cslib Cslib.Crypto Cslib.Probability
open Cslib.Crypto.Protocols.BatchVerify Cslib.Crypto.Protocols.ElGamalMixnet
open Cslib.Crypto.BGN Cslib.Crypto.Benaloh
open CslibFrontierTests.Crypto.Benaloh (params35)
open scoped ENNReal NNReal

local instance instFactPrime23 : Fact (Nat.Prime 23) := ⟨by decide⟩

/-- Order-`11` multiplicative subgroup of `(ZMod 23)ˣ` eliminating order-`2` torsion. -/
private abbrev Order11Subgroup23 : Subgroup (ZMod 23)ˣ :=
  MonoidHom.ker (powMonoidHom 11)

private def growingPrime (n : ℕ) : ℕ :=
  Nat.find (Nat.exists_infinite_primes (2 ^ n))

private theorem growingPrime_spec (n : ℕ) :
    2 ^ n ≤ growingPrime n ∧ Nat.Prime (growingPrime n) :=
  Nat.find_spec (Nat.exists_infinite_primes (2 ^ n))

local instance instFactGrowingPrime (n : ℕ) : Fact (Nat.Prime (growingPrime n)) :=
  ⟨(growingPrime_spec n).2⟩

private theorem negligible_inv_growingPrime :
    Negligible (fun n => (growingPrime n : ℝ≥0)⁻¹) :=
  negligible_of_le negligible_inv_two_pow fun n =>
    inv_anti₀ (by positivity) (by exact_mod_cast (growingPrime_spec n).1)

/-! ### 1. `BatchVerify.Concrete` behavioral, adaptive, boundary, and tightness checks -/

/-- Valid `batchCheckAdd` request over `ZMod 23` paired with a forged second query conditioned on
query 1's verdict. -/
private def adaptiveTwoQueryAddDist :
    ℕ → List Bool →
      ProbOracleComp (fun _ : TaggedBatchQuery (fun _ => BatchAddQuery (ZMod 23)) => Bool)
        Bool :=
  fun _ _ => do
    let b₁ ← ProbOracleComp.query
      ⟨0, ⟨2, fun i => if i = 0 then 1 else 2, fun i => if i = 0 then 1 else 2⟩⟩
    if b₁ then
      ProbOracleComp.query ⟨0, ⟨1, fun _ => 1, fun _ => 0⟩⟩
    else
      ProbOracleComp.query ⟨0, ⟨1, fun _ => 1, fun _ => 1⟩⟩

private theorem isQueryBounded_twoQueryAdd (n : ℕ) :
    Game.WithinQueries n 2 adaptiveTwoQueryAddDist := by
  change (adaptiveTwoQueryAddDist n []).IsQueryBounded 2
  rw [adaptiveTwoQueryAddDist]
  refine (OracleComp.IsCostBounded.bind (n := 1) (m := 1)
    (ProbOracleComp.IsQueryBounded.query _) fun _ => ?_).mono (by decide)
  split_ifs <;> exact ProbOracleComp.IsQueryBounded.query _

/-- Concrete `2`-query bound (`≤ 2 * 23⁻¹`) and ideal deterministic behavior on
`adaptiveTwoQueryAddDist` under stateless `OracleComp.evalWith`. -/
private theorem batchAdd_adaptive_twoQuery_23 (n : ℕ) :
    Game.advantage
        (OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle (taggedBatchOracle
          (Query := fun _ => BatchAddQuery (ZMod 23))
          (fun _ req => Fin req.size → ZMod 23)
          (fun _ req s => decide (batchCheckAdd s req.lhs req.rhs))
          (fun _ req => ∀ i, req.lhs i = req.rhs i) n))
          (adaptiveTwoQueryAddDist n []))
        (OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle
          (idealBatchOracle fun req :
            TaggedBatchQuery (fun _ => BatchAddQuery (ZMod 23)) =>
              ∀ i, req.query.lhs i = req.query.rhs i))
          (adaptiveTwoQueryAddDist n [])) ≤
        2 * (23 : ℝ≥0)⁻¹ ∧
      OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle
        (idealBatchOracle fun req :
          TaggedBatchQuery (fun _ => BatchAddQuery (ZMod 23)) =>
            ∀ i, req.query.lhs i = req.query.rhs i))
        (adaptiveTwoQueryAddDist n []) = PMF.pure false := by
  have hbound := batchAddOracle_indistinguishableWithin (fun _ => 23) (fun _ => ZMod 23)
    n 2 adaptiveTwoQueryAddDist (isQueryBounded_twoQueryAdd n)
  simp only [Nat.cast_ofNat] at hbound
  refine ⟨hbound, ?_⟩
  have hq₂ : ¬ ∀ _ : Fin 1, (1 : ZMod 23) = 0 := fun h => by
    have : (1 : ZMod 23) = 0 := h 0
    contradiction
  simp only [adaptiveTwoQueryAddDist, OracleComp.evalWith_bind, ProbOracleComp.query,
    OracleComp.evalWith_query, OracleComp.sumHandler, idealBatchOracle, decide_true,
    PMF.pure_bind, ↓reduceIte, hq₂, decide_false, implies_true]

/-- Adaptive `2`-query `batchVerifySchnorrSmall` distinguisher over `ZMod 23` with `L = 4`. -/
private def adaptiveTwoQuerySchnorrDist :
    ℕ → List Bool →
      ProbOracleComp
        (fun _ : TaggedBatchQuery (fun _ => SchnorrBatchQuery 23 (ZMod 23)) => Bool) Bool :=
  fun _ _ => do
    let b₁ ← ProbOracleComp.query ⟨0, ⟨1, fun _ => ⟨0, 0, 0, 0⟩⟩⟩
    ProbOracleComp.query
      ⟨0, ⟨1, fun _ => if b₁ then ⟨0, 1, 0, 0⟩ else ⟨0, 0, 0, 0⟩⟩⟩

private theorem isQueryBounded_twoQuerySchnorr (n : ℕ) :
    Game.WithinQueries n 2 adaptiveTwoQuerySchnorrDist := by
  change (adaptiveTwoQuerySchnorrDist n []).IsQueryBounded 2
  rw [adaptiveTwoQuerySchnorrDist]
  refine (OracleComp.IsCostBounded.bind (n := 1) (m := 1)
    (ProbOracleComp.IsQueryBounded.query _) fun _ => ?_).mono (by decide)
  exact ProbOracleComp.IsQueryBounded.query _

/-- Concrete `2`-query bound (`≤ 2 * 4⁻¹`) for `adaptiveTwoQuerySchnorrDist` with `L = 4` under
`OracleComp.evalWith`. -/
private theorem batchSchnorrSmall_adaptive_twoQuery_23_4 (n : ℕ) :
    Game.advantage
      (OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle (taggedBatchOracle
        (Query := fun _ => SchnorrBatchQuery 23 (ZMod 23))
        (fun _ req => Fin req.size → Fin 4)
        (fun _ req s => decide (batchVerifySchnorrSmall (1 : ZMod 23) s req.entries))
        (fun _ req => ∀ i, (req.entries i).valid (1 : ZMod 23)) n))
        (adaptiveTwoQuerySchnorrDist n []))
      (OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle
        (idealBatchOracle fun req :
          TaggedBatchQuery (fun _ => SchnorrBatchQuery 23 (ZMod 23)) =>
            ∀ i, (req.query.entries i).valid (1 : ZMod 23)))
        (adaptiveTwoQuerySchnorrDist n [])) ≤
      (2 : ℝ≥0) * (4 : ℝ≥0)⁻¹ := by
  have hbound := batchSchnorrSmallOracle_indistinguishableWithin (fun _ => 23) (fun _ => 4)
    (fun _ => ZMod 23) (fun _ => 1) (fun _ => by decide)
    n 2 adaptiveTwoQuerySchnorrDist (isQueryBounded_twoQuerySchnorr n)
  simpa only [Nat.cast_ofNat] using hbound

/-- Adaptive `1`-query distinguisher for `batchCheckAdd` over `growingPrime n`. -/
private def oneQueryGrowingAddDist :
    ℕ → List Bool →
      ProbOracleComp (fun _ : TaggedBatchQuery (fun k => BatchAddQuery (ZMod (growingPrime k))) =>
        Bool) Bool :=
  fun n _ =>
    ProbOracleComp.query ⟨n, ⟨1, fun _ => 1, fun _ => 0⟩⟩

/-- Asymptotic instantiation of `batchAddOracle_indistinguishable` over `growingPrime`. -/
private theorem batchAdd_asymptotic_growingPrime :
    Negligible (fun n => Game.advantage
      (OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle (taggedBatchOracle
        (Query := fun k => BatchAddQuery (ZMod (growingPrime k)))
        (fun k req => Fin req.size → ZMod (growingPrime k))
        (fun _ req s => decide (batchCheckAdd s req.lhs req.rhs))
        (fun _ req => ∀ i, req.lhs i = req.rhs i) n))
        (oneQueryGrowingAddDist n []))
      (OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle
        (idealBatchOracle fun req :
          TaggedBatchQuery (fun k => BatchAddQuery (ZMod (growingPrime k))) =>
            ∀ i, req.query.lhs i = req.query.rhs i))
        (oneQueryGrowingAddDist n []))) := by
  refine batchAddOracle_indistinguishable growingPrime (fun k => ZMod (growingPrime k))
    negligible_inv_growingPrime oneQueryGrowingAddDist ⟨fun _ => 1, PolynomiallyBounded.const 1,
    Filter.Eventually.of_forall fun n => ?_⟩
  change (oneQueryGrowingAddDist n []).IsQueryBounded 1
  rw [oneQueryGrowingAddDist]
  exact ProbOracleComp.IsQueryBounded.query _

/-- Torsion boundary on `(ZMod 23)ˣ` at `L = 4`: `-1` has order `2`, violating `NoSmallOrder 5` on
full `(ZMod 23)ˣ`, whereas `Order11Subgroup23` satisfies `NoSmallOrder 5 e` for every `e ≠ 1`,
giving `0` false-accept error for `batchCheckMulPos` at `m = 1` across any `(Within, D)`. -/
private theorem batchMulPos_torsion_boundary_23 {Adversary Resource : Type*}
    (Within : ℕ → Resource → Adversary → Prop)
    (D : Adversary → ℕ →
      ProbOracleComp (fun _ : Fin 1 → Order11Subgroup23 × Order11Subgroup23 => Bool) Bool) :
    ¬ NoSmallOrder 5 (-1 : (ZMod 23)ˣ) ∧
      Game.IndistinguishableWithin
        (fun A n => OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle
          (batchVerifierOracle (fun _ => Fin 1 → Fin 4)
            fun req s => decide (batchCheckMulPos s (fun i => (req i).1) (fun i => (req i).2))))
          (D A n))
        (fun A n => OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle
          (idealBatchOracle fun req : Fin 1 → Order11Subgroup23 × Order11Subgroup23 =>
            ∀ i, (req i).1 = (req i).2))
          (D A n))
        Within (fun _ _ => 0) := by
  have hneg1 : ¬ NoSmallOrder 5 (-1 : (ZMod 23)ˣ) := fun h =>
    h 2 (by decide) (by decide) (by decide : (-1 : (ZMod 23)ˣ) ^ 2 = 1)
  have hdec : ∀ (x : (ZMod 23)ˣ) (d : Fin 5),
      x ^ 11 = 1 → x ≠ 1 → 0 < d.val → x ^ d.val ≠ 1 := by decide
  have hord : ∀ (_ : ℕ) (e : Order11Subgroup23), e ≠ 1 → NoSmallOrder (4 + 1) e := by
    intro _ e he d hd0 hd5 hpow
    have hval := hdec e.val ⟨d, hd5⟩ e.property (fun hv => he (Subtype.ext hv)) hd0
    exact hval (congrArg Subtype.val hpow)
  exact ⟨hneg1, batchMulPosSingletonOracle_indistinguishableWithin (fun _ => 4)
    (fun _ => Order11Subgroup23) hord Within D⟩

/-- Generalized tightness witness for `batchVerifySchnorrSmall`: with `q = 23`, `L = 4`, and
`g = 1`, the forged batch `fun _ => ⟨0, 1, 0, 0⟩` achieves false-accept probability at least
`4⁻¹`, refuting `Game.SuccWithin` for ANY `(Within, ε)` satisfying `Within n r () ∧ ε n r < 4⁻¹`
and specializing at `(n = 0, r = (), ε = 5⁻¹)`. -/
private theorem schnorrSmall_23_4_refutes_tighter :
    (∀ {Resource : Type} (Within : ℕ → Resource → Unit → Prop) (ε : ℕ → Resource → ℝ≥0)
      (n : ℕ) (r : Resource), Within n r () → ε n r < (4 : ℝ≥0)⁻¹ →
      ¬ Game.SuccWithin
        (batchSchnorrSmallSoundnessGame (fun _ => 23) (fun _ => 4) (fun _ => ZMod 23)
          (fun _ => 1) (fun _ => 1) (fun (_ : Unit) _ => pure fun _ => ⟨0, 1, 0, 0⟩))
        Within ε) ∧
      ¬ Game.SuccWithin
        (batchSchnorrSmallSoundnessGame (fun _ => 23) (fun _ => 4) (fun _ => ZMod 23)
          (fun _ => 1) (fun _ => 1) (fun (_ : Unit) _ => pure fun _ => ⟨0, 1, 0, 0⟩))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (5 : ℝ≥0)⁻¹) := by
  have hns :
      ∀ {Resource : Type} (Within : ℕ → Resource → Unit → Prop) (ε : ℕ → Resource → ℝ≥0)
        (n : ℕ) (r : Resource), Within n r () → ε n r < (4 : ℝ≥0)⁻¹ →
        ¬ Game.SuccWithin
          (batchSchnorrSmallSoundnessGame (fun _ => 23) (fun _ => 4) (fun _ => ZMod 23)
            (fun _ => 1) (fun _ => 1) (fun (_ : Unit) _ => pure fun _ => ⟨0, 1, 0, 0⟩))
          Within ε := by
    intro _ Within ε n r hw hε hsucc
    have hlow := inv_le_batchSchnorrSmallSoundness_succProbability (fun _ => 23) (fun _ => 4)
      (fun _ => ZMod 23) (fun _ => 1) (fun (_ : Unit) _ => pure fun _ => ⟨0, 1, 0, 0⟩) ()
      (n := n) rfl (by decide : (1 : ZMod 23) ≠ 0)
    simp only [Nat.cast_ofNat] at hlow
    exact absurd (hlow.trans (hsucc n r () hw)) (not_le_of_gt hε)
  exact ⟨hns, hns (fun _ (_ : Unit) _ => True) (fun _ _ => (5 : ℝ≥0)⁻¹) 0 () trivial
    (by norm_num)⟩

/-! ### 2. `ElGamalMixnet.Concrete` adaptive oracle and non-vacuity checks -/

/-- Adaptive `2`-query distinguisher for `shuffleOracleGame` over `ZMod 23` branching on the first
output ciphertext's `c₁` coordinate. -/
private def adaptiveShuffleDist :
    ℕ → List Bool →
      ProbOracleComp (fun req : TaggedShuffleQuery (fun _ => ZMod 23) =>
        Fin req.query.size → Ciphertext (ZMod 23)) Bool :=
  fun _ _ => do
    let ct₀ : Ciphertext (ZMod 23) := ⟨2, 5⟩
    let ct₁ : Ciphertext (ZMod 23) := ⟨11, 17⟩
    let out₁ ← ProbOracleComp.query ⟨0, { size := 2, cts₀ := ![ct₀, ct₁], cts₁ := ![ct₁, ct₀] }⟩
    if (out₁ 0).c₁ = 0 then do
      let r ← ProbOracleComp.query ⟨0, { size := 1, cts₀ := ![ct₀], cts₁ := ![ct₀] }⟩
      pure (decide ((r 0).c₁ = 0))
    else do
      let r ← ProbOracleComp.query ⟨0, { size := 2, cts₀ := ![ct₀, ct₁], cts₁ := ![ct₁, ct₀] }⟩
      pure (decide ((r 0).c₁ = 0))

/-- Adaptive `2`-query malformed-pair distinguisher for `shuffleChallengeOracle` exercising the
deterministic fallback branch across both queries under `OracleComp.evalWith`. -/
private def adaptiveShuffleFallbackDist :
    ℕ → List Bool →
      ProbOracleComp (fun req : TaggedShuffleQuery (fun _ => ZMod 23) =>
        Fin req.query.size → Ciphertext (ZMod 23)) Bool :=
  fun _ _ => do
    let ct₀ : Ciphertext (ZMod 23) := ⟨2, 5⟩
    let ct₁ : Ciphertext (ZMod 23) := ⟨11, 17⟩
    let out₁ ← ProbOracleComp.query ⟨0, { size := 1, cts₀ := ![ct₀], cts₁ := ![⟨0, 0⟩] }⟩
    if (out₁ 0).c₁ = 2 then do
      let r ← ProbOracleComp.query ⟨0, { size := 1, cts₀ := ![ct₁], cts₁ := ![⟨0, 0⟩] }⟩
      pure (decide ((r 0).c₁ = 11))
    else do
      let r ← ProbOracleComp.query ⟨0, { size := 1, cts₀ := ![ct₀], cts₁ := ![⟨0, 0⟩] }⟩
      pure (decide ((r 0).c₁ = 0))

/-- Exact `0`-advantage adaptive `2`-query `shuffleOracleGame` unlinkability (`Game.WithinQueries`)
and deterministic `OracleComp.evalWith` evaluation of `adaptiveShuffleFallbackDist` over
`ZMod 23` (`g = 1`, `sk = 7`). -/
private theorem elgamalShuffle_adaptive_23_exact (n : ℕ) (b : Bool) :
    Game.advantage
        (OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle
          fun req : TaggedShuffleQuery (fun _ => ZMod 23) =>
            shuffleChallengeOracle (q := 23) (1 : ZMod 23) 7 false req.query)
          (adaptiveShuffleDist n []))
        (OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle
          fun req : TaggedShuffleQuery (fun _ => ZMod 23) =>
            shuffleChallengeOracle (q := 23) (1 : ZMod 23) 7 true req.query)
          (adaptiveShuffleDist n [])) = 0 ∧
      OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle
        fun req : TaggedShuffleQuery (fun _ => ZMod 23) =>
          shuffleChallengeOracle (q := 23) (1 : ZMod 23) 7 b req.query)
        (adaptiveShuffleFallbackDist n []) = PMF.pure true := by
  have hqb : ∀ k, Game.WithinQueries k 2 adaptiveShuffleDist := fun k => by
    change (adaptiveShuffleDist k []).IsQueryBounded 2
    rw [adaptiveShuffleDist]
    refine (OracleComp.IsCostBounded.bind (n := 1) (m := 1)
      (ProbOracleComp.IsQueryBounded.query _) fun _ => ?_).mono (by decide)
    split_ifs <;> exact (OracleComp.IsCostBounded.bind (n := 1) (m := 0)
      (ProbOracleComp.IsQueryBounded.query _) fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono (by decide)
  have hsurj : ∀ (_ : ℕ), Function.Surjective fun c : ZMod 23 => c • (1 : ZMod 23) := fun _ y =>
    ⟨y, by simp⟩
  have hadv : Game.advantage
      (shuffleOracleGame (fun _ => 23) (fun _ => ZMod 23) (fun _ => 1) (fun _ => 7) false
        adaptiveShuffleDist n)
      (shuffleOracleGame (fun _ => 23) (fun _ => ZMod 23) (fun _ => 1) (fun _ => 7) true
        adaptiveShuffleDist n) ≤ 0 :=
    shuffleOracle_indistinguishableWithin (fun _ => 23) (fun _ => ZMod 23) (fun _ => 1)
      (fun _ => 7) hsurj Game.WithinQueries n 2 adaptiveShuffleDist (hqb n)
  have hne : ∀ c : Ciphertext (ZMod 23), dec (7 : ZMod 23) c ≠ dec (7 : ZMod 23) ⟨0, 0⟩ →
      ¬ ∃ σ : Equiv.Perm (Fin 1), ∀ i : Fin 1,
        dec (7 : ZMod 23) ((![c] : Fin 1 → Ciphertext (ZMod 23)) i) =
          dec (7 : ZMod 23) ((![⟨0, 0⟩] : Fin 1 → Ciphertext (ZMod 23)) (σ i)) := by
    rintro c hc ⟨σ, hσ⟩
    have h0 := hσ 0
    have hfin : σ 0 = 0 := Fin.ext (by omega)
    rw [hfin] at h0
    exact hc h0
  have hne₁ := hne ⟨2, 5⟩ (by decide)
  have hne₂ := hne ⟨11, 17⟩ (by decide)
  have hbranch : ((![⟨2, 5⟩] : Fin 1 → Ciphertext (ZMod 23)) 0).c₁ = 2 := rfl
  refine ⟨le_antisymm (by simpa [shuffleOracleGame] using hadv) bot_le, ?_⟩
  simp only [adaptiveShuffleFallbackDist, OracleComp.evalWith_bind, ProbOracleComp.query,
    OracleComp.evalWith_query, OracleComp.sumHandler, shuffleChallengeOracle, hne₁, ↓reduceIte,
    PMF.pure_bind, hbranch]
  simp only [hne₂, ↓reduceIte, PMF.pure_bind]
  rfl

/-- Arbitrary-`(Within, ε)` refutations of `reEncGame` when `g = 0` (`advantage = 1`) or when
`dec 7 ct₀ ≠ dec 7 ct₁` (`advantage = 1`) over `ZMod 23`. -/
private theorem elgamalReEnc_boundaries_refute {Resource : Type*}
    (Within : ℕ → Resource → Unit → Prop) (ε : ℕ → Resource → ℝ≥0)
    (n : ℕ) (r : Resource) (hw : Within n r ()) (hε : ε n r < 1) :
    ¬ Game.IndistinguishableWithin
        (reEncGame (fun _ => 23) (fun _ => ZMod 23) (fun _ => 0) (fun _ => 0) (fun _ => ⟨0, 0⟩)
          (fun (_ : Unit) _ ct => PMF.pure (decide (ct = ⟨0, 0⟩))))
        (reEncGame (fun _ => 23) (fun _ => ZMod 23) (fun _ => 0) (fun _ => 0) (fun _ => ⟨1, 0⟩)
          (fun (_ : Unit) _ ct => PMF.pure (decide (ct = ⟨0, 0⟩))))
        Within ε ∧
      ¬ Game.IndistinguishableWithin
        (reEncGame (fun _ => 23) (fun _ => ZMod 23) (fun _ => 1) (fun _ => (7 : ZMod 23) • 1)
          (fun _ => ⟨0, 2⟩)
          (fun (_ : Unit) _ ct =>
            PMF.pure (decide (dec (7 : ZMod 23) ct = dec (7 : ZMod 23) ⟨0, 2⟩))))
        (reEncGame (fun _ => 23) (fun _ => ZMod 23) (fun _ => 1) (fun _ => (7 : ZMod 23) • 1)
          (fun _ => ⟨0, 3⟩)
          (fun (_ : Unit) _ ct =>
            PMF.pure (decide (dec (7 : ZMod 23) ct = dec (7 : ZMod 23) ⟨0, 2⟩))))
        Within ε := by
  have hzero := advantage_reEncGame_zeroGen (fun _ => 23) (fun _ => ZMod 23) (fun _ => 1)
    (n := n) (by decide : (1 : ZMod 23) ≠ 0)
  have hdec := advantage_reEncGame_ne_dec (fun _ => 23) (fun _ => ZMod 23) (fun _ => 1)
    (fun _ => (7 : ZMod 23)) (fun _ => ⟨0, 2⟩) (fun _ => ⟨0, 3⟩) (n := n)
    (by decide : dec (7 : ZMod 23) (⟨0, 2⟩ : Ciphertext (ZMod 23)) ≠
      dec (7 : ZMod 23) (⟨0, 3⟩ : Ciphertext (ZMod 23)))
  exact ⟨Game.IndistinguishableWithin.not_of_lt n r () hw (hε.trans_eq hzero.symm),
    Game.IndistinguishableWithin.not_of_lt n r () hw (hε.trans_eq hdec.symm)⟩

/-! ### 3. `BGN` reduction composition, witness inequality, and modular DNF boundary -/

/-- Composing `bgnEncAdvantage_le_subgroupAdvantage` across distinct `(SourceWithin, TargetWithin)`
and resource maps `mapRes`. -/
private theorem bgnEnc_subgroup_reduction_of_indistinguishableWithin
    (k : ℕ → ℕ) (G GT : ℕ → Type*) [∀ n, NeZero (k n)]
    [∀ n, AddCommGroup (G n)] [∀ n, Module (ZMod (k n)) (G n)]
    [∀ n, AddCommGroup (GT n)] [∀ n, Module (ZMod (k n)) (GT n)]
    (P : ∀ n, Params (k n) (G n) (GT n)) (m₀ m₁ : ∀ n, ZMod (k n))
    {Adversary SourceResource TargetResource : Type*}
    (D : Adversary → ∀ n, G n → Game)
    {SourceWithin : ℕ → SourceResource → Adversary → Prop}
    {TargetWithin : ℕ → TargetResource → Adversary → Prop}
    (mapRes : ℕ → TargetResource → SourceResource)
    {ε : ℕ → SourceResource → ℝ≥0}
    (hsub₀ : Game.IndistinguishableWithin
      (bgnSubgroupRealGame k G GT P (bgnShiftDistinguisher k G GT P m₀ D))
      (bgnSubgroupIdealGame k G GT P (bgnShiftDistinguisher k G GT P m₀ D))
      SourceWithin ε)
    (hsub₁ : Game.IndistinguishableWithin
      (bgnSubgroupRealGame k G GT P (bgnShiftDistinguisher k G GT P m₁ D))
      (bgnSubgroupIdealGame k G GT P (bgnShiftDistinguisher k G GT P m₁ D))
      SourceWithin ε)
    (hmap : ∀ n r A, TargetWithin n r A → SourceWithin n (mapRes n r) A) :
    Game.IndistinguishableWithin
      (bgnEncGame k G GT P m₀ D) (bgnEncGame k G GT P m₁ D)
      TargetWithin (fun n r => ε n (mapRes n r) + ε n (mapRes n r)) := by
  intro n r A hw
  exact (bgnEncAdvantage_le_subgroupAdvantage k G GT P m₀ m₁ D A n).trans
    (add_le_add (hsub₀ n (mapRes n r) A (hmap n r A hw))
      (hsub₁ n (mapRes n r) A (hmap n r A hw)))

/-- Local transparent `n = 15 = 3 * 5` BGN parameters (`g = 1, a = 1`). -/
private def testBgn15 : Params 15 (ZMod 15) (ZMod 15) where
  q₁ := 3
  q₂ := 5
  mul_eq := rfl
  g := 1
  a := 1
  pair := LinearMap.mul (ZMod 15) (ZMod 15)

private def testFormula : List (Clause (Fin 4)) :=
  [⟨⟨0, true⟩, ⟨1, true⟩⟩, ⟨⟨2, true⟩, ⟨3, false⟩⟩, ⟨⟨0, false⟩, ⟨3, true⟩⟩]

private def testTwoClauses : Fin 4 → Bool :=
  ![true, true, true, false]

/-- `6`-clause formula exercising `satisfiedCount % q₂` when length exceeds `q₂ = 5`. -/
private def sixClauseFormula : List (Clause (Fin 4)) :=
  List.replicate 6 ⟨⟨0, true⟩, ⟨1, true⟩⟩

/-- `5`-clause formula hitting the exact `q₂ = 5` modular wraparound (`5 % 5 = 0`). -/
private def fiveClauseFormula : List (Clause (Fin 4)) :=
  List.replicate 5 ⟨⟨0, true⟩, ⟨1, true⟩⟩

/-- `testBgn15` with `a := 0` (`h = 0`) witnessing deterministic blinding breakdown. -/
private def testBgn15ZeroA : Params 15 (ZMod 15) (ZMod 15) :=
  { testBgn15 with a := 0 }

private theorem testBgn15_gT_injective :
    Function.Injective fun z : ZMod 15 => z • testBgn15.gT := by
  decide

/-- BGN witness inequality on `testBgn15ZeroA` (`1 ≤ subgroup adv false + subgroup adv true`),
modular wraparound checks (`5 % 5 = 0`, `6 % 5 = 1 ≠ 2`), and arbitrary-`(Within, ε)` refutations
for `bgnEvalDNFGame` (`sixClauseFormula` vs. `testFormula`) and `bgnEncGame` (`a = 0`). -/
private theorem bgn_reduction_witness_and_boundaries_refute {Resource : Type*}
    (Within : ℕ → Resource → Unit → Prop) (ε : ℕ → Resource → ℝ≥0)
    (n : ℕ) (r : Resource) (hw : Within n r ()) (hε : ε n r < 1) :
    let dZeroA : Unit → ∀ _ : ℕ, ZMod 15 → Game :=
      fun _ _ c => PMF.pure (decide (c = (1 : ZMod 15) • testBgn15ZeroA.g))
    let dDnf : Unit → ∀ _ : ℕ, ZMod 15 → Game :=
      fun _ _ c => PMF.pure (decide ((testBgn15.decryptT c).map Fin.val =
        some (satisfiedCount sixClauseFormula testTwoClauses % testBgn15.q₂)))
    satisfiedCount fiveClauseFormula testTwoClauses % testBgn15.q₂ = 0 ∧
      (1 : ℝ≥0) ≤
        Game.advantage
          (bgnSubgroupRealGame (fun _ => 15) (fun _ => ZMod 15) (fun _ => ZMod 15)
            (fun _ => testBgn15ZeroA) (bgnShiftDistinguisher (fun _ => 15) (fun _ => ZMod 15)
              (fun _ => ZMod 15) (fun _ => testBgn15ZeroA) (fun _ => 1) dZeroA) () n)
          (bgnSubgroupIdealGame (fun _ => 15) (fun _ => ZMod 15) (fun _ => ZMod 15)
            (fun _ => testBgn15ZeroA) (bgnShiftDistinguisher (fun _ => 15) (fun _ => ZMod 15)
              (fun _ => ZMod 15) (fun _ => testBgn15ZeroA) (fun _ => 1) dZeroA) () n) +
        Game.advantage
          (bgnSubgroupRealGame (fun _ => 15) (fun _ => ZMod 15) (fun _ => ZMod 15)
            (fun _ => testBgn15ZeroA) (bgnShiftDistinguisher (fun _ => 15) (fun _ => ZMod 15)
              (fun _ => ZMod 15) (fun _ => testBgn15ZeroA) (fun _ => 2) dZeroA) () n)
          (bgnSubgroupIdealGame (fun _ => 15) (fun _ => ZMod 15) (fun _ => ZMod 15)
            (fun _ => testBgn15ZeroA) (bgnShiftDistinguisher (fun _ => 15) (fun _ => ZMod 15)
              (fun _ => ZMod 15) (fun _ => testBgn15ZeroA) (fun _ => 2) dZeroA) () n) ∧
      ¬ Game.IndistinguishableWithin
        (bgnEvalDNFGame (fun _ => 15) (fun _ => ZMod 15) (fun _ => ZMod 15) (fun _ => testBgn15)
          (fun _ => sixClauseFormula) (fun _ => testTwoClauses) (fun _ _ => 0) dDnf)
        (bgnEvalDNFGame (fun _ => 15) (fun _ => ZMod 15) (fun _ => ZMod 15) (fun _ => testBgn15)
          (fun _ => testFormula) (fun _ => testTwoClauses) (fun _ _ => 0) dDnf)
        Within ε ∧
      ¬ Game.IndistinguishableWithin
        (bgnEncGame (fun _ => 15) (fun _ => ZMod 15) (fun _ => ZMod 15)
          (fun _ => testBgn15ZeroA) (fun _ => 1) dZeroA)
        (bgnEncGame (fun _ => 15) (fun _ => ZMod 15) (fun _ => ZMod 15)
          (fun _ => testBgn15ZeroA) (fun _ => 2) dZeroA)
        Within ε := by
  intro dZeroA dDnf
  have htriv := advantage_bgnEncGame_trivial_blinding (fun _ => 15) (fun _ => ZMod 15)
    (fun _ => ZMod 15) (fun _ => testBgn15ZeroA) (fun _ => 1) (fun _ => 2) (n := n)
    rfl (by decide : (1 : ZMod 15) • testBgn15ZeroA.g ≠ (2 : ZMod 15) • testBgn15ZeroA.g)
  have hred := bgnEncAdvantage_le_subgroupAdvantage (fun _ => 15) (fun _ => ZMod 15)
    (fun _ => ZMod 15) (fun _ => testBgn15ZeroA) (fun _ => 1) (fun _ => 2) dZeroA () n
  have hdnf := advantage_bgnEvalDNFGame_ne_count (fun _ => 15) (fun _ => ZMod 15)
    (fun _ => ZMod 15) (fun _ => testBgn15) (fun _ => sixClauseFormula)
    (fun _ => testTwoClauses) (fun _ _ => 0) (fun _ => testFormula)
    (fun _ => testTwoClauses) (fun _ _ => 0) (n := n) testBgn15_gT_injective
    (by decide : satisfiedCount sixClauseFormula testTwoClauses % testBgn15.q₂ ≠
      satisfiedCount testFormula testTwoClauses % testBgn15.q₂)
  exact ⟨by decide, htriv ▸ hred,
    Game.IndistinguishableWithin.not_of_lt n r () hw (hε.trans_eq hdnf.symm),
    Game.IndistinguishableWithin.not_of_lt n r () hw (hε.trans_eq htriv.symm)⟩

/-! ### 4. `Benaloh` reduction composition, witness inequality, and refutations -/

/-- Composing `benalohEncAdvantage_le_rthResAdvantage` across distinct
`(SourceWithin, TargetWithin)` and resource maps `mapRes`. -/
private theorem benalohEnc_rthRes_reduction_of_indistinguishableWithin
    (P : ℕ → BenalohParams) (m₀ m₁ : ℕ → ℕ)
    {Adversary SourceResource TargetResource : Type*}
    (D : Adversary → ∀ n, (ZMod (P n).modulus)ˣ → Game)
    {SourceWithin : ℕ → SourceResource → Adversary → Prop}
    {TargetWithin : ℕ → TargetResource → Adversary → Prop}
    (mapRes : ℕ → TargetResource → SourceResource)
    {ε : ℕ → SourceResource → ℝ≥0}
    (hrth₀ : Game.IndistinguishableWithin
      (benalohRthResGame P (benalohShiftDistinguisher P m₀ D))
      (benalohUniformUnitGame P (benalohShiftDistinguisher P m₀ D))
      SourceWithin ε)
    (hrth₁ : Game.IndistinguishableWithin
      (benalohRthResGame P (benalohShiftDistinguisher P m₁ D))
      (benalohUniformUnitGame P (benalohShiftDistinguisher P m₁ D))
      SourceWithin ε)
    (hmap : ∀ n r A, TargetWithin n r A → SourceWithin n (mapRes n r) A) :
    Game.IndistinguishableWithin
      (benalohEncGame P m₀ D) (benalohEncGame P m₁ D)
      TargetWithin (fun n r => ε n (mapRes n r) + ε n (mapRes n r)) := by
  intro n r A hw
  exact (benalohEncAdvantage_le_rthResAdvantage P m₀ m₁ D A n).trans
    (add_le_add (hrth₀ n (mapRes n r) A (hmap n r A hw))
      (hrth₁ n (mapRes n r) A (hmap n r A hw)))

/-- Concrete `params35` `r`-th residuosity reduction witness (`1 ≤ sum`) and arbitrary-`(Within, ε)`
refutations for modular decryption (`1 % 3 ≠ 2 % 3`) and re-randomization mismatch. -/
private theorem benaloh_reduction_witness_and_boundaries_refute {Resource : Type*}
    (Within : ℕ → Resource → Unit → Prop) (ε : ℕ → Resource → ℝ≥0)
    (n : ℕ) (r : Resource) (hw : Within n r ()) (hε : ε n r < 1) :
    let dMod : Unit → ∀ _ : ℕ, (ZMod params35.modulus)ˣ → Game :=
      fun _ _ c => PMF.pure (decide (params35.decrypt c = some (1 % params35.r)))
    let dDec : Unit → ∀ _ : ℕ, (ZMod params35.modulus)ˣ → Game :=
      fun _ _ z => PMF.pure (decide (params35.decrypt z = some 0))
    let ctBad : (ZMod params35.modulus)ˣ := encrypt params35.y params35.r 1 1
    (1 : ℝ≥0) ≤
        Game.advantage
          (benalohRthResGame (fun _ => params35)
            (benalohShiftDistinguisher (fun _ => params35) (fun _ => 1) dMod) () n)
          (benalohUniformUnitGame (fun _ => params35)
            (benalohShiftDistinguisher (fun _ => params35) (fun _ => 1) dMod) () n) +
        Game.advantage
          (benalohRthResGame (fun _ => params35)
            (benalohShiftDistinguisher (fun _ => params35) (fun _ => 2) dMod) () n)
          (benalohUniformUnitGame (fun _ => params35)
            (benalohShiftDistinguisher (fun _ => params35) (fun _ => 2) dMod) () n) ∧
      ¬ Game.IndistinguishableWithin
        (benalohEncGame (fun _ => params35) (fun _ => 1) dMod)
        (benalohEncGame (fun _ => params35) (fun _ => 2) dMod)
        Within ε ∧
      ¬ Game.IndistinguishableWithin
        (fun (_ : Unit) _ => ((PMF.uniformOfFintype (ZMod params35.modulus)ˣ).map
          fun v => ctBad * v ^ params35.r).bind fun z => dDec () 0 z)
        (benalohEncGame (fun _ => params35) (fun _ => 0) dDec)
        Within ε := by
  intro dMod dDec ctBad
  have hmod := advantage_benalohEncGame_ne_mod (fun _ => params35) (fun _ => 1) (fun _ => 2)
    (n := n) (by decide : 1 % params35.r ≠ 2 % params35.r)
  have hred := benalohEncAdvantage_le_rthResAdvantage (fun _ => params35) (fun _ => 1)
    (fun _ => 2) dMod () n
  have hrerand := advantage_benalohRerandomize_ne_dec (fun _ => params35) (fun _ => ctBad)
    (fun _ => 0) (n := n) (by decide : 0 < params35.r)
    (by decide : params35.decrypt ctBad ≠ some 0)
  exact ⟨hmod ▸ hred,
    Game.IndistinguishableWithin.not_of_lt n r () hw (hε.trans_eq hmod.symm),
    Game.IndistinguishableWithin.not_of_lt n r () hw (hε.trans_eq hrerand.symm)⟩

end CslibFrontierTests.Crypto.ConcreteBatchVerifyMixnet
