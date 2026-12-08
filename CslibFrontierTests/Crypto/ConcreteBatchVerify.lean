/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Crypto.Protocols.BatchVerify.Concrete

/-!
# Checked concrete and boundary tests for batch verification

Exercises concrete batch-verification games, adaptive `OracleComp.evalWith` distinguishers with
security-parameter tags (`taggedBatchOracle` / `taggedIdealBatchOracle`), growing-prime asymptotic
security (`∀ᶠ n`), rejection of a valid batch with a mismatched tag, the `NoSmallOrder` torsion
boundary (`-1 : (ZMod 23)ˣ` vs. its order-`11` subgroup at `L = 4`), and arbitrary-`(Within, ε)`
refutation of `batchSchnorrSmallSoundnessGame` (`4⁻¹ ≤ succProbability`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteBatchVerify

open Cslib Cslib.Crypto Cslib.Probability
open Cslib.Crypto.Protocols.BatchVerify
open scoped NNReal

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
  fun n _ => do
    let b₁ ← ProbOracleComp.query
      ⟨n, ⟨2, fun i => if i = 0 then 1 else 2, fun i => if i = 0 then 1 else 2⟩⟩
    if b₁ then
      ProbOracleComp.query ⟨n, ⟨1, fun _ => 1, fun _ => 0⟩⟩
    else
      ProbOracleComp.query ⟨n, ⟨1, fun _ => 1, fun _ => 1⟩⟩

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
          (fun _ req s => decide (batchCheckAdd s req.lhs req.rhs)) n))
          (adaptiveTwoQueryAddDist n []))
        (OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle
          (taggedIdealBatchOracle (Query := fun _ => BatchAddQuery (ZMod 23))
            (fun _ req => ∀ i, req.lhs i = req.rhs i) n))
          (adaptiveTwoQueryAddDist n [])) ≤
        2 * (23 : ℝ≥0)⁻¹ ∧
      OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle
        (taggedIdealBatchOracle (Query := fun _ => BatchAddQuery (ZMod 23))
          (fun _ req => ∀ i, req.lhs i = req.rhs i) n))
        (adaptiveTwoQueryAddDist n []) = PMF.pure false := by
  have hbound := batchAddOracle_indistinguishableWithin (fun _ => 23) (fun _ => ZMod 23)
    n 2 adaptiveTwoQueryAddDist (isQueryBounded_twoQueryAdd n)
  simp only [Nat.cast_ofNat] at hbound
  refine ⟨hbound, ?_⟩
  have hq₂ : ¬ ∀ _ : Fin 1, (1 : ZMod 23) = 0 := fun h => by
    have : (1 : ZMod 23) = 0 := h 0
    contradiction
  simp only [adaptiveTwoQueryAddDist, OracleComp.evalWith_bind, ProbOracleComp.query,
    OracleComp.evalWith_query, OracleComp.sumHandler, taggedIdealBatchOracle, idealBatchOracle,
    decide_true,
    PMF.pure_bind, ↓reduceIte, hq₂, decide_false, implies_true]

/-- One otherwise valid additive batch tagged with the wrong parameter `n + 1`. -/
private def wrongTagAddDist :
    ℕ → List Bool →
      ProbOracleComp (fun _ : TaggedBatchQuery (fun _ => BatchAddQuery (ZMod 23)) => Bool) Bool :=
  fun n _ => ProbOracleComp.query ⟨n + 1, ⟨1, fun _ => 1, fun _ => 1⟩⟩

/-- Both tagged oracles at parameter `n` reject the valid batch tagged `n + 1`. -/
private theorem wrongTag_rejected (n : ℕ) :
    OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle (taggedBatchOracle
        (Query := fun _ => BatchAddQuery (ZMod 23))
        (fun _ req => Fin req.size → ZMod 23)
        (fun _ req s => decide (batchCheckAdd s req.lhs req.rhs)) n))
        (wrongTagAddDist n []) = PMF.pure false ∧
      OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle
        (taggedIdealBatchOracle (Query := fun _ => BatchAddQuery (ZMod 23))
          (fun _ req => ∀ i, req.lhs i = req.rhs i) n))
        (wrongTagAddDist n []) = PMF.pure false := by
  constructor <;> simp [wrongTagAddDist, ProbOracleComp.query, OracleComp.evalWith_query,
    OracleComp.sumHandler, taggedBatchOracle, taggedIdealBatchOracle]

/-- Adaptive `2`-query `batchVerifySchnorrSmall` distinguisher over `ZMod 23` with `L = 4`. -/
private def adaptiveTwoQuerySchnorrDist :
    ℕ → List Bool →
      ProbOracleComp
        (fun _ : TaggedBatchQuery (fun _ => SchnorrBatchQuery 23 (ZMod 23)) => Bool) Bool :=
  fun n _ => do
    let b₁ ← ProbOracleComp.query ⟨n, ⟨1, fun _ => ⟨0, 0, 0, 0⟩⟩⟩
    ProbOracleComp.query
      ⟨n, ⟨1, fun _ => if b₁ then ⟨0, 1, 0, 0⟩ else ⟨0, 0, 0, 0⟩⟩⟩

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
        (fun _ req s => decide (batchVerifySchnorrSmall (1 : ZMod 23) s req.entries)) n))
        (adaptiveTwoQuerySchnorrDist n []))
      (OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle
        (taggedIdealBatchOracle (Query := fun _ => SchnorrBatchQuery 23 (ZMod 23))
          (fun _ req => ∀ i, (req.entries i).valid (1 : ZMod 23)) n))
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
        (fun _ req s => decide (batchCheckAdd s req.lhs req.rhs)) n))
        (oneQueryGrowingAddDist n []))
      (OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle
        (taggedIdealBatchOracle (Query := fun k => BatchAddQuery (ZMod (growingPrime k)))
          (fun _ req => ∀ i, req.lhs i = req.rhs i) n))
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
          Within ε := fun Within ε n r hw hε =>
    Game.SuccWithin.not_of_lt n r () hw (hε.trans_le (by
      simpa only [Nat.cast_ofNat] using inv_le_batchSchnorrSmallSoundness_succProbability
        (fun _ => 23) (fun _ => 4) (fun _ => ZMod 23) (fun _ => 1)
        (fun (_ : Unit) _ => pure fun _ => ⟨0, 1, 0, 0⟩) () (n := n) rfl
        (by decide : (1 : ZMod 23) ≠ 0)))
  exact ⟨hns, hns (fun _ (_ : Unit) _ => True) (fun _ _ => (5 : ℝ≥0)⁻¹) 0 () trivial
    (by norm_num)⟩

end CslibFrontierTests.Crypto.ConcreteBatchVerify
