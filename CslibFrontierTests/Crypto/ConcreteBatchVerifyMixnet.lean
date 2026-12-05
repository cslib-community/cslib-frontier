/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Computational.BGN.Concrete
public import CslibFrontier.Crypto.Computational.Benaloh.Concrete
public import CslibFrontier.Crypto.Protocols.BatchVerify.Concrete
public import CslibFrontier.Crypto.Protocols.ElGamalMixnet.Concrete
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import Mathlib.Data.Nat.Prime.Basic

/-!
# Concrete Security Instantiations and Boundary Refutations for BatchVerify, Mixnet, BGN, Benaloh

This test suite exercises the concrete `Game.SuccWithin`, `Game.IndistinguishableWithin`,
adaptive `Game.WithinQueries`, growing-parameter asymptotic `Game.Indistinguishable`, conditional
`…_of_reduction_le` step helpers, and boundary refutations (`¬ Game.SuccWithin`,
`¬ Game.IndistinguishableWithin`) from:

* `CslibFrontier/Crypto/Protocols/BatchVerify/Concrete.lean`
* `CslibFrontier/Crypto/Protocols/ElGamalMixnet/Concrete.lean`
* `CslibFrontier/Crypto/Computational/BGN/Concrete.lean`
* `CslibFrontier/Crypto/Computational/Benaloh/Concrete.lean`

## Instantiated vs. assumed breakdown

* **`BatchVerify` and `ElGamalMixnet` tests:** fully concrete and assumption-free. Finite-group
  tests instantiate prime field `ZMod 23`, multiplicative prime-order group
  `Multiplicative (ZMod 23)` (`NoSmallOrder 5` checked exhaustively), and small exponents `L = 4`;
  asymptotic tests construct a growing prime family `growingPrime n ≥ 2 ^ (n + 1)` via
  `Nat.exists_infinite_primes` with zero unproved assumptions.
* **`BGN` exact circuit / re-randomization / refutation tests:** fully concrete over explicit
  `Params 15 (ZMod 15) (ZMod 15)` (`q₁ = 3`, `q₂ = 5`, `pair = LinearMap.mul (ZMod 15) (ZMod 15)`),
  including an explicit proof that `z ↦ z • gT` is injective (`gT = 1`).
* **`Benaloh` exact modular / re-randomization / refutation tests:** fully concrete over explicit
  `BenalohParams` with `p = 7`, `q = 5`, `r = 3`, `modulus = 35`, `y = 2`.
* **Conditional step-helper tests (`bgnEnc_step_transfer_15`, `benalohEnc_step_transfer_35`):**
  instantiate the concrete schemes (`testBgnParams 3`, `testBenalohParams`), plaintext families,
  and explicit message-shift distinguishers while keeping `(Within, ε₀, ε₁)` and subgroup-decision /
  `r`-th residuosity bounds `(h₀, h₁)` abstract per `#11120` and `#5285` (avoiding false
  transition-only computational premises).
-/

namespace CslibFrontierTests.Crypto.ConcreteBatchVerifyMixnet

open Cslib Cslib.Crypto Cslib.Probability
open Cslib.Crypto.Protocols.BatchVerify
open Cslib.Crypto.Protocols.ElGamalMixnet
open Cslib.Crypto.BGN
open Cslib.Crypto.Benaloh
open scoped ENNReal NNReal

public section

/-! ### BatchVerify concrete instances and refutations -/

section BatchVerifyTests

instance instFactPrime23 : Fact (Nat.Prime 23) := ⟨by decide⟩

/-- Concrete single-batch additive soundness over `ZMod 23` (`m = 3`) has false-accept
probability at most `23⁻¹`. -/
theorem batchAdd_concrete_23 {Adversary Resource : Type*}
    (Within : ℕ → Resource → Adversary → Prop)
    (batches : Adversary → ∀ _ : ℕ, ProbComp ((Fin 3 → ZMod 23) × (Fin 3 → ZMod 23))) :
    Game.SuccWithin
      (batchAddSoundnessGame (fun _ => 23) (fun _ => ZMod 23) (fun _ => 3) batches)
      Within (fun _ _ => (23 : ℝ≥0)⁻¹) :=
  batchAddSoundness_succWithin (fun _ => 23) (fun _ => ZMod 23) (fun _ => 3) Within batches

/-- Concrete Bellare–Garay–Rabin small-exponent Schnorr soundness over `ZMod 23` with `L = 4 ≤ 23`
has false-accept probability at most `4⁻¹`. -/
theorem batchSchnorrSmall_concrete_23_4 {Adversary Resource : Type*}
    (Within : ℕ → Resource → Adversary → Prop)
    (batches : Adversary → ∀ _ : ℕ, ProbComp (Fin 2 → SchnorrEntry 23 (ZMod 23))) :
    Game.SuccWithin
      (batchSchnorrSmallSoundnessGame (fun _ => 23) (fun _ => 4) (fun _ => ZMod 23)
        (fun _ => (1 : ZMod 23)) (fun _ => 2) batches)
      Within (fun _ _ => (4 : ℝ≥0)⁻¹) :=
  batchSchnorrSmallSoundness_succWithin (fun _ => 23) (fun _ => 4) (fun _ => ZMod 23)
    (fun _ => (1 : ZMod 23)) (fun _ => 2) (fun _ => by decide) Within batches

/-- Explicit adaptive `2`-query distinguisher for `batchCheckAdd` over `ZMod 23`: chooses the
second batch query adaptively from the oracle's answer to the first invalid batch. -/
noncomputable def adaptiveTwoQueryAddDist :
    ℕ → List Bool →
      ProbOracleComp (fun _ : TaggedBatchQuery (fun _ => BatchAddQuery (ZMod 23)) => Bool) Bool :=
  fun n _ =>
    let qFirst : TaggedBatchQuery (fun _ => BatchAddQuery (ZMod 23)) :=
      ⟨n, ⟨2, (fun _ => (1 : ZMod 23)), (fun _ => (2 : ZMod 23))⟩⟩
    ProbOracleComp.query qFirst >>= fun b =>
      let qSecond : TaggedBatchQuery (fun _ => BatchAddQuery (ZMod 23)) :=
        ⟨n, ⟨1, (fun _ => cond b (1 : ZMod 23) 0), (fun _ => 0)⟩⟩
      ProbOracleComp.query qSecond

/-- Explicit query bound `2` for `adaptiveTwoQueryAddDist`. -/
theorem adaptiveTwoQueryAddDist_queryBounded (n : ℕ) :
    (adaptiveTwoQueryAddDist n []).IsQueryBounded 2 := by
  dsimp only [adaptiveTwoQueryAddDist]
  change OracleComp.IsCostBounded _ _ (1 + 1)
  exact OracleComp.IsCostBounded.bind (ProbOracleComp.IsQueryBounded.query _) fun _ =>
    ProbOracleComp.IsQueryBounded.query _

/-- Instantiating `batchAddOracle_indistinguishableWithin` on `adaptiveTwoQueryAddDist` yields
concrete advantage at most `2 * 23⁻¹` over `ZMod 23`. -/
theorem batchAdd_adaptive_twoQuery_23 (n : ℕ) :
    Game.advantage
      ((ProbOracleComp.runWith (taggedBatchOracle
        (Query := fun _ => BatchAddQuery (ZMod 23))
        (fun _ req => Fin req.size → ZMod 23)
        (fun _ req s => decide (batchCheckAdd s req.lhs req.rhs))
        (fun _ req => ∀ i, req.lhs i = req.rhs i) n)
        (adaptiveTwoQueryAddDist n []) ()).map Prod.fst)
      ((ProbOracleComp.runWith (idealBatchOracle fun req :
        TaggedBatchQuery (fun _ => BatchAddQuery (ZMod 23)) =>
        ∀ i, req.query.lhs i = req.query.rhs i) (adaptiveTwoQueryAddDist n []) ()).map Prod.fst) ≤
      (2 : ℝ≥0) * (23 : ℝ≥0)⁻¹ := by
  have hw := batchAddOracle_indistinguishableWithin (fun _ => 23) (fun _ => ZMod 23) n 2
    adaptiveTwoQueryAddDist (adaptiveTwoQueryAddDist_queryBounded n)
  simp only [Nat.cast_ofNat] at hw
  exact hw

/-- Explicit adaptive `2`-query distinguisher for `batchVerifySchnorrSmall` over `ZMod 23`. -/
noncomputable def adaptiveTwoQuerySchnorrDist :
    ℕ → List Bool → ProbOracleComp
      (fun _ : TaggedBatchQuery (fun _ => SchnorrBatchQuery 23 (ZMod 23)) => Bool) Bool :=
  fun n _ =>
    let qFirst : TaggedBatchQuery (fun _ => SchnorrBatchQuery 23 (ZMod 23)) :=
      ⟨n, ⟨1, fun _ => ⟨0, (1 : ZMod 23), 0, 0⟩⟩⟩
    ProbOracleComp.query qFirst >>= fun b =>
      let qSecond : TaggedBatchQuery (fun _ => SchnorrBatchQuery 23 (ZMod 23)) :=
        ⟨n, ⟨1, fun _ => ⟨0, cond b (2 : ZMod 23) 0, 0, 0⟩⟩⟩
      ProbOracleComp.query qSecond

/-- Explicit query bound `2` for `adaptiveTwoQuerySchnorrDist`. -/
theorem adaptiveTwoQuerySchnorrDist_queryBounded (n : ℕ) :
    (adaptiveTwoQuerySchnorrDist n []).IsQueryBounded 2 := by
  dsimp only [adaptiveTwoQuerySchnorrDist]
  change OracleComp.IsCostBounded _ _ (1 + 1)
  exact OracleComp.IsCostBounded.bind (ProbOracleComp.IsQueryBounded.query _) fun _ =>
    ProbOracleComp.IsQueryBounded.query _

/-- Instantiating `batchSchnorrSmallOracle_indistinguishableWithin` on `adaptiveTwoQuerySchnorrDist`
at `q = 23, L = 4` yields concrete advantage at most `2 * 4⁻¹ = 2⁻¹`. -/
theorem batchSchnorrSmall_adaptive_twoQuery_23_4 (n : ℕ) :
    Game.advantage
      ((ProbOracleComp.runWith (taggedBatchOracle
        (Query := fun _ => SchnorrBatchQuery 23 (ZMod 23))
        (fun _ req => Fin req.size → Fin 4)
        (fun _ req s => decide (batchVerifySchnorrSmall (1 : ZMod 23) s req.entries))
        (fun _ req => ∀ i, (req.entries i).valid (1 : ZMod 23)) n)
        (adaptiveTwoQuerySchnorrDist n []) ()).map Prod.fst)
      ((ProbOracleComp.runWith (idealBatchOracle fun req :
        TaggedBatchQuery (fun _ => SchnorrBatchQuery 23 (ZMod 23)) =>
        ∀ i, (req.query.entries i).valid (1 : ZMod 23))
        (adaptiveTwoQuerySchnorrDist n []) ()).map Prod.fst) ≤
      (2 : ℝ≥0) * (4 : ℝ≥0)⁻¹ := by
  have hw := batchSchnorrSmallOracle_indistinguishableWithin (fun _ => 23) (fun _ => 4)
    (fun _ => ZMod 23) (fun _ => (1 : ZMod 23)) (fun _ => by decide) n 2
    adaptiveTwoQuerySchnorrDist (adaptiveTwoQuerySchnorrDist_queryBounded n)
  simp only [Nat.cast_ofNat] at hw
  exact hw

/-- Every non-identity element in the prime-order group `Multiplicative (ZMod 23)` has
`NoSmallOrder 5`. -/
theorem noSmallOrder_five_multZMod23 :
    ∀ x : Multiplicative (ZMod 23), x ≠ 1 → NoSmallOrder 5 x := by
  have hdec : ∀ x : Multiplicative (ZMod 23), x ≠ 1 →
      ∀ d : Fin 5, 0 < d.val → x ^ d.val ≠ 1 := by
    decide
  intro x hx d hd0 hd5
  exact hdec x hx ⟨d, hd5⟩ hd0

/-- Exact `0`-error singleton `batchCheckMulPos` indistinguishability in `Multiplicative (ZMod 23)`
with `L = 4` (`NoSmallOrder 5` verified unconditionally). -/
theorem batchMulPos_singleton_multZMod23_exact {Adversary Resource : Type*}
    (Within : ℕ → Resource → Adversary → Prop)
    (D : Adversary → ∀ _ : ℕ,
      ProbOracleComp (fun _ : Fin 1 → Multiplicative (ZMod 23) × Multiplicative (ZMod 23) => Bool)
        Bool) :
    Game.IndistinguishableWithin
      (fun A n => (ProbOracleComp.runWith (batchVerifierOracle
        (fun _ => Fin 1 → Fin 4)
        fun req s => decide (batchCheckMulPos s (fun i => (req i).1) (fun i => (req i).2)))
        (D A n) ()).map Prod.fst)
      (fun A n => (ProbOracleComp.runWith (idealBatchOracle fun req :
        Fin 1 → Multiplicative (ZMod 23) × Multiplicative (ZMod 23) => ∀ i, (req i).1 = (req i).2)
        (D A n) ()).map Prod.fst)
      Within (fun _ _ => 0) :=
  batchMulPosSingletonOracle_indistinguishableWithin (fun _ => 4)
    (fun _ => Multiplicative (ZMod 23))
    (fun _ lhs rhs hne => noSmallOrder_five_multZMod23 _ (by simpa [mul_inv_eq_one] using hne))
    Within D

/-- Concrete growing prime family `growingPrime n ≥ 2 ^ (n + 1)` with zero assumptions. -/
noncomputable def growingPrime (n : ℕ) : ℕ :=
  Nat.find (Nat.exists_infinite_primes (2 ^ (n + 1)))

theorem growingPrime_ge (n : ℕ) : 2 ^ (n + 1) ≤ growingPrime n :=
  (Nat.find_spec (Nat.exists_infinite_primes (2 ^ (n + 1)))).1

theorem growingPrime_prime (n : ℕ) : (growingPrime n).Prime :=
  (Nat.find_spec (Nat.exists_infinite_primes (2 ^ (n + 1)))).2

instance instFactGrowingPrime (n : ℕ) : Fact (growingPrime n).Prime := ⟨growingPrime_prime n⟩

/-- Assumption-free asymptotic `batchCheckAdd` soundness over `ZMod (growingPrime n)` against
polynomially query-bounded adaptive distinguishers. -/
theorem batchAdd_asymptotic_growingPrime :
    Game.Indistinguishable
      (fun (D : ℕ → List Bool → ProbOracleComp
          (fun _ : TaggedBatchQuery (fun k => BatchAddQuery (ZMod (growingPrime k))) => Bool)
          Bool) n =>
        (ProbOracleComp.runWith (taggedBatchOracle
          (Query := fun k => BatchAddQuery (ZMod (growingPrime k)))
          (fun k req => Fin req.size → ZMod (growingPrime k))
          (fun _ req s => decide (batchCheckAdd s req.lhs req.rhs))
          (fun _ req => ∀ i, req.lhs i = req.rhs i) n) (D n []) ()).map Prod.fst)
      (fun D n => (ProbOracleComp.runWith (idealBatchOracle fun req :
          TaggedBatchQuery (fun k => BatchAddQuery (ZMod (growingPrime k))) =>
        ∀ i, req.query.lhs i = req.query.rhs i) (D n []) ()).map Prod.fst)
      (fun D => ∃ Q : ℕ → ℕ, PolynomiallyBounded Q ∧ ∀ n, (D n []).IsQueryBounded (Q n)) :=
  batchAddOracle_indistinguishable growingPrime (fun n => n + 1) (fun n => ZMod (growingPrime n))
    (fun _ => Nat.le_succ _) growingPrime_ge

/-- Non-vacuity tightness refutation: over `ZMod 23` (`L = 4`), forged entry `⟨0, 1, 0, 0⟩`
achieves false-accept probability `4⁻¹ > 5⁻¹`. -/
theorem schnorrSmall_23_4_refutes_tighter :
    ¬ Game.SuccWithin
        (batchSchnorrSmallSoundnessGame (fun _ => 23) (fun _ => 4) (fun _ => ZMod 23)
          (fun _ => (1 : ZMod 23)) (fun _ => 1)
          (fun (_ : Unit) _ => (pure fun _ => ⟨0, (1 : ZMod 23), 0, 0⟩ :
            ProbComp (Fin 1 → SchnorrEntry 23 (ZMod 23)))))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (5 : ℝ≥0)⁻¹) := by
  have h := not_batchSchnorrSmallSoundness_succWithin_lt (fun _ => 23) (fun _ => 4)
    (fun _ => ZMod 23) (fun _ => (1 : ZMod 23)) (fun _ => by decide)
  have h5 : (((4 : ℕ) : ℝ≥0) + 1)⁻¹ = (5 : ℝ≥0)⁻¹ := by norm_num
  simpa only [h5] using h

/-- Local unguarded singleton multiplicative soundness game `(lhs 0 * (rhs 0)⁻¹) ^ s = 1` without
`NoSmallOrder`, for boundary comparison only. -/
@[expose] noncomputable def batchMulSingletonSoundnessGame (L : ℕ → ℕ) (G : ℕ → Type*)
    [∀ n, CommGroup (G n)] [∀ n, DecidableEq (G n)] [∀ n, NeZero (L n)] {Adversary : Type*}
    (batches : Adversary → ∀ n, ProbComp ((Fin 1 → G n) × (Fin 1 → G n)))
    (A : Adversary) (n : ℕ) : Game :=
  (batches A n).eval.bind fun ⟨lhs, rhs⟩ =>
    (PMF.uniformOfFintype (Fin 1 → Fin (L n))).map fun s =>
      decide (lhs 0 ≠ rhs 0) && decide (batchCheckMul s lhs rhs)

/-- Small-order necessity refutation: an order-`2` element `e ≠ 1` (`e ^ 2 = 1`) and `4 ≤ L 0`
yield false-accept probability `≥ 2 / L > 1 / L` on unguarded `batchCheckMul`. -/
private theorem not_batchMulSingleton_succWithin_orderTwo (L : ℕ → ℕ) (G : ℕ → Type*)
    [∀ n, CommGroup (G n)] [∀ n, DecidableEq (G n)] [∀ n, NeZero (L n)]
    (e : ∀ n, G n) (hne : ∀ n, e n ≠ 1) (hsq : ∀ n, e n ^ 2 = 1) (hL : 4 ≤ L 0) :
    ¬ Game.SuccWithin
        (batchMulSingletonSoundnessGame L G
          (fun (_ : Unit) n => (pure (fun _ => e n, fun _ => 1) :
            ProbComp ((Fin 1 → G n) × (Fin 1 → G n)))))
        (fun _ (_ : Unit) _ => True)
        (fun n _ => ((L n : ℝ≥0)⁻¹)) := by
  intro h
  have hw := h 0 () () trivial
  have heq : batchMulSingletonSoundnessGame L G
      (fun _ n => pure (fun _ => e n, fun _ => 1)) () 0 =
      (PMF.uniformOfFintype (Fin 1 → Fin (L 0))).map fun s =>
        decide (batchCheckMul s (fun _ => e 0) (fun _ => 1)) := by
    simp only [batchMulSingletonSoundnessGame, ProbComp.eval_pure, PMF.pure_bind]
    congr 1
    funext s
    simp [hne 0]
  have hp0 : batchCheckMul (fun _ : Fin 1 => (0 : Fin (L 0))) (fun _ => e 0) (fun _ => 1) := by
    simp [batchCheckMul]
  let two : Fin (L 0) := ⟨2, by omega⟩
  have hp2 : batchCheckMul (fun _ : Fin 1 => two) (fun _ => e 0) (fun _ => 1) := by
    simp [batchCheckMul, two, hsq 0]
  have hge : ((L 0 : ℝ≥0∞)⁻¹ + (L 0 : ℝ≥0∞)⁻¹) ≤
      ((batchMulSingletonSoundnessGame L G
        (fun _ n => pure (fun _ => e n, fun _ => 1)) () 0) true) := by
    rw [heq, PMF.map_apply]
    have hdisj : (fun _ : Fin 1 => (0 : Fin (L 0))) ≠ fun _ => two := by
      intro heqt
      exact absurd (congrArg Fin.val (congrFun heqt 0)) (by simp [two])
    have hsum := sum_le_tsum
      (f := fun s => if decide (batchCheckMul s (fun _ => e 0) (fun _ => 1)) = true then
        PMF.uniformOfFintype (Fin 1 → Fin (L 0)) s else 0)
      ({(fun _ : Fin 1 => (0 : Fin (L 0))), (fun _ => two)} : Finset (Fin 1 → Fin (L 0)))
    rw [Finset.sum_pair hdisj] at hsum
    simpa [hp0, hp2, PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin] using hsum
  have hL0 : (L 0 : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne (L 0))
  have hge_nn : (L 0 : ℝ≥0)⁻¹ + (L 0 : ℝ≥0)⁻¹ ≤
      (batchMulSingletonSoundnessGame L G
        (fun _ n => pure (fun _ => e n, fun _ => 1)) () 0).succProbability := by
    rw [Game.succProbability]
    have hge' : (((((L 0 : ℝ≥0)⁻¹ + (L 0 : ℝ≥0)⁻¹ : ℝ≥0)) : ℝ≥0∞)) ≤
        ((batchMulSingletonSoundnessGame L G
          (fun _ n => pure (fun _ => e n, fun _ => 1)) () 0) true) := by
      simpa only [ENNReal.coe_add, ENNReal.coe_inv hL0, ENNReal.coe_natCast] using hge
    simpa only [ENNReal.toNNReal_coe] using
      ENNReal.toNNReal_mono (ne_of_lt (lt_of_le_of_lt (PMF.coe_le_one _ _) ENNReal.one_lt_top)) hge'
  have hgeR : (L 0 : ℝ)⁻¹ + (L 0 : ℝ)⁻¹ ≤ (L 0 : ℝ)⁻¹ := by
    exact_mod_cast hge_nn.trans hw
  have hpos : (0 : ℝ) < (L 0 : ℝ)⁻¹ := by positivity
  linarith

/-- Non-vacuity small-order refutation: `-1` of order `2` in `(ZMod 23)ˣ` breaks the `4⁻¹` bound
of unguarded `batchCheckMul` (`(-1)^0 = (-1)^2 = 1`). -/
theorem batchMul_orderTwo_zmod23_refutes :
    ¬ Game.SuccWithin
        (batchMulSingletonSoundnessGame (fun _ => 4) (fun _ => (ZMod 23)ˣ)
          (fun (_ : Unit) _ => (pure (fun _ => (-1 : (ZMod 23)ˣ), fun _ => 1) :
            ProbComp ((Fin 1 → (ZMod 23)ˣ) × (Fin 1 → (ZMod 23)ˣ)))))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (4 : ℝ≥0)⁻¹) :=
  not_batchMulSingleton_succWithin_orderTwo (fun _ => 4) (fun _ => (ZMod 23)ˣ)
    (fun _ => (-1 : (ZMod 23)ˣ)) (fun _ => by decide) (fun _ => by decide) (by decide)

end BatchVerifyTests

/-! ### ElGamalMixnet concrete instances and refutations -/

section ElGamalMixnetTests

private theorem zmod23_smul_one_surj :
    Function.Surjective fun c : ZMod 23 => c • (1 : ZMod 23) :=
  fun y => ⟨y, by simp⟩

/-- Concrete `0`-advantage re-encryption privacy over `ZMod 23` for two ciphertexts decrypting to
the same plaintext `1`. -/
theorem elgamalReEnc_concrete_23 (sk : ℕ → ZMod 23)
    {Adversary Resource : Type*} (Within : ℕ → Resource → Adversary → Prop)
    (D : Adversary → ∀ _ : ℕ, Ciphertext (ZMod 23) → Game) :
    Game.IndistinguishableWithin
      (reEncLeftGame (fun _ => 23) (fun _ => ZMod 23) (fun _ => (1 : ZMod 23))
        (fun n => sk n • (1 : ZMod 23))
        (fun n => enc (q := 23) (1 : ZMod 23) (sk n • (1 : ZMod 23)) 1 3) D)
      (reEncRightGame (fun _ => 23) (fun _ => ZMod 23) (fun _ => (1 : ZMod 23))
        (fun n => sk n • (1 : ZMod 23))
        (fun n => enc (q := 23) (1 : ZMod 23) (sk n • (1 : ZMod 23)) 1 9) D)
      Within (fun _ _ => 0) :=
  reEnc_indistinguishableWithin (fun _ => 23) (fun _ => ZMod 23) (fun _ => (1 : ZMod 23)) sk
    (fun n => enc (q := 23) (1 : ZMod 23) (sk n • (1 : ZMod 23)) 1 3)
    (fun n => enc (q := 23) (1 : ZMod 23) (sk n • (1 : ZMod 23)) 1 9)
    (fun _ => zmod23_smul_one_surj)
    (fun n => by rw [dec_enc (q := 23), dec_enc (q := 23)]) Within D

/-- Exact `0`-advantage adaptive `Q`-query mix-shuffle unlinkability over `ZMod 23`. -/
theorem elgamalShuffle_adaptive_23 (sk : ℕ → ZMod 23) :
    Game.IndistinguishableWithin
      (shuffleOracleGame (fun _ => 23) (fun _ => ZMod 23) (fun _ => (1 : ZMod 23)) sk false)
      (shuffleOracleGame (fun _ => 23) (fun _ => ZMod 23) (fun _ => (1 : ZMod 23)) sk true)
      Game.WithinQueries (fun _ _ => 0) :=
  shuffleOracle_indistinguishableWithin (fun _ => 23) (fun _ => ZMod 23)
    (fun _ => (1 : ZMod 23)) sk (fun _ => zmod23_smul_one_surj)

/-- Concrete non-vacuity refutation: degenerate generator `g = 0` breaks `reEnc` privacy
(`advantage = 1`). -/
theorem elgamal_zeroGen_refutes_23 :
    ¬ Game.IndistinguishableWithin
        (reEncLeftGame (fun _ => 23) (fun _ => ZMod 23) (fun _ => 0) (fun _ => 0)
          (fun _ => ⟨0, 0⟩) (fun (_ : Unit) _ ct => PMF.pure (decide (ct = ⟨0, 0⟩))))
        (reEncRightGame (fun _ => 23) (fun _ => ZMod 23) (fun _ => 0) (fun _ => 0)
          (fun _ => ⟨1, 0⟩) (fun (_ : Unit) _ ct => PMF.pure (decide (ct = ⟨0, 0⟩))))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (2 : ℝ≥0)⁻¹) :=
  not_reEnc_indistinguishableWithin_zeroGen (fun _ => 23) (fun _ => ZMod 23)
    (fun _ => (1 : ZMod 23)) (by decide)

/-- Concrete non-vacuity refutation: distinct plaintexts `0 ≠ 1` are distinguished under `sk = 5`
with advantage `1 > 2⁻¹`. -/
theorem elgamal_nePlaintext_refutes_23 :
    ¬ Game.IndistinguishableWithin
        (reEncLeftGame (fun _ => 23) (fun _ => ZMod 23) (fun _ => (1 : ZMod 23))
          (fun _ => (5 : ZMod 23) • (1 : ZMod 23))
          (fun _ => enc (q := 23) (1 : ZMod 23) ((5 : ZMod 23) • (1 : ZMod 23)) 0 1)
          (fun (_ : Unit) _ ct =>
            PMF.pure (decide (dec (q := 23) (5 : ZMod 23) ct =
              dec (q := 23) (5 : ZMod 23)
                (enc (q := 23) (1 : ZMod 23) ((5 : ZMod 23) • (1 : ZMod 23)) 0 1)))))
        (reEncRightGame (fun _ => 23) (fun _ => ZMod 23) (fun _ => (1 : ZMod 23))
          (fun _ => (5 : ZMod 23) • (1 : ZMod 23))
          (fun _ => enc (q := 23) (1 : ZMod 23) ((5 : ZMod 23) • (1 : ZMod 23)) 1 1)
          (fun (_ : Unit) _ ct =>
            PMF.pure (decide (dec (q := 23) (5 : ZMod 23) ct =
              dec (q := 23) (5 : ZMod 23)
                (enc (q := 23) (1 : ZMod 23) ((5 : ZMod 23) • (1 : ZMod 23)) 0 1)))))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (2 : ℝ≥0)⁻¹) :=
  not_reEnc_indistinguishableWithin_ne_dec (fun _ => 23) (fun _ => ZMod 23)
    (fun _ => (1 : ZMod 23)) (fun _ => 5)
    (fun _ => enc (q := 23) (1 : ZMod 23) ((5 : ZMod 23) • (1 : ZMod 23)) 0 1)
    (fun _ => enc (q := 23) (1 : ZMod 23) ((5 : ZMod 23) • (1 : ZMod 23)) 1 1)
    (by rw [dec_enc (q := 23), dec_enc (q := 23)]; decide)

end ElGamalMixnetTests

/-! ### BGN concrete instances and refutations -/

section BGNTests

/-- Concrete BGN parameters over `ZMod 15` (`q₁ = 3`, `q₂ = 5`, `pair = mul`). -/
def testBgnParams (aVal : ZMod 15) : Params 15 (ZMod 15) (ZMod 15) where
  q₁ := 3
  q₂ := 5
  mul_eq := rfl
  g := 1
  a := aVal
  pair := LinearMap.mul (ZMod 15) (ZMod 15)

private theorem testBgnParams_gT_inj (aVal : ZMod 15) :
    Function.Injective fun z : ZMod 15 => z • (testBgnParams aVal).gT := by
  intro x y h
  have h1 : (testBgnParams aVal).gT = 1 := by simp [Params.gT, testBgnParams]
  simpa [h1] using h

/-- Positive conjunction clause `x₀ ∧ x₁`. -/
def bgnClauseAnd : Clause (Fin 2) := ⟨⟨0, true⟩, ⟨1, true⟩⟩

/-- Mixed conjunction clause `x₀ ∧ ¬x₁`. -/
def bgnClauseTrueFalse : Clause (Fin 2) := ⟨⟨0, true⟩, ⟨1, false⟩⟩

/-- Concrete `0`-advantage 2-DNF evaluation circuit privacy over `testBgnParams 3`: two distinct
formulas with equal satisfied clause count (`1` modulo `15`) yield identical ciphertext
distributions. -/
theorem bgnEvalDNF_concrete_15 {Adversary Resource : Type*}
    (Within : ℕ → Resource → Adversary → Prop)
    (D : Adversary → ∀ _ : ℕ, ZMod 15 → Game) :
    Game.IndistinguishableWithin
      (bgnEvalDNFGame (fun _ => 15) (fun _ => ZMod 15) (fun _ => ZMod 15)
        (fun _ => testBgnParams 3) (fun _ => [bgnClauseAnd])
        (fun _ _ => true) (fun _ _ => 2) D)
      (bgnEvalDNFGame (fun _ => 15) (fun _ => ZMod 15) (fun _ => ZMod 15)
        (fun _ => testBgnParams 3) (fun _ => [bgnClauseTrueFalse])
        (fun _ i => decide (i = 0)) (fun _ _ => 4) D)
      Within (fun _ _ => 0) :=
  bgnEvalDNF_indistinguishableWithin (fun _ => 15) (fun _ => ZMod 15) (fun _ => ZMod 15)
    (fun _ => testBgnParams 3) (fun _ => [bgnClauseAnd]) (fun _ _ => true) (fun _ _ => 2)
    (fun _ => [bgnClauseTrueFalse]) (fun _ i => decide (i = 0)) (fun _ _ => 4)
    (fun _ => by decide) Within D

/-- Concrete `0`-advantage re-randomization privacy on `testBgnParams 3`. -/
theorem bgnReRand_concrete_15 {Adversary Resource : Type*}
    (Within : ℕ → Resource → Adversary → Prop)
    (D : Adversary → ∀ _ : ℕ, ZMod 15 → Game) :
    Game.IndistinguishableWithin
      (fun A n => ((PMF.uniformOfFintype (ZMod 15)).map
        fun r => (testBgnParams 3).enc 2 7 + r • (testBgnParams 3).h).bind (D A n))
      (bgnEncGame (fun _ => 15) (fun _ => ZMod 15) (fun _ => ZMod 15)
        (fun _ => testBgnParams 3) (fun _ => 2) D)
      Within (fun _ _ => 0) :=
  bgnReRand_indistinguishableWithin (fun _ => 15) (fun _ => ZMod 15) (fun _ => ZMod 15)
    (fun _ => testBgnParams 3) (fun _ => 2) (fun _ => 7) Within D

/-- Concrete `0`-advantage homomorphic product re-randomization privacy on `testBgnParams 3`. -/
theorem bgnMul_concrete_15 {Adversary Resource : Type*}
    (Within : ℕ → Resource → Adversary → Prop)
    (D : Adversary → ∀ _ : ℕ, ZMod 15 → Game) :
    Game.IndistinguishableWithin
      (fun A n => ((PMF.uniformOfFintype (ZMod 15)).map
        ((testBgnParams 3).mul ((testBgnParams 3).enc 2 7) ((testBgnParams 3).enc 4 11))).bind
        (D A n))
      (fun A n => ((PMF.uniformOfFintype (ZMod 15)).map
        ((testBgnParams 3).encT (2 * 4))).bind (D A n))
      Within (fun _ _ => 0) :=
  bgnMul_indistinguishableWithin (fun _ => 15) (fun _ => ZMod 15) (fun _ => ZMod 15)
    (fun _ => testBgnParams 3) (fun _ => 2) (fun _ => 7) (fun _ => 4) (fun _ => 11) Within D

/-- Step-helper test over `testBgnParams 3`: instantiates the concrete group/params, plaintexts
`0` vs `1`, and explicit message-shift distinguishers while keeping `(Within, ε₀, ε₁)` and the
subgroup-decision premises `(h₀, h₁)` abstract per `#11120` / `#5285`. -/
theorem bgnEnc_step_transfer_15 {Adversary Resource : Type*}
    (Within : ℕ → Resource → Adversary → Prop) (D : Adversary → ∀ _ : ℕ, ZMod 15 → Game)
    {ε₀ ε₁ : ℕ → Resource → ℝ≥0}
    (h₀ : Game.IndistinguishableWithin
      (bgnSubgroupRealGame (fun _ => 15) (fun _ => ZMod 15) (fun _ => ZMod 15)
        (fun _ => testBgnParams 3)
        (bgnShiftDistinguisher (fun _ => 15) (fun _ => ZMod 15) (fun _ => ZMod 15)
          (fun _ => testBgnParams 3) (fun _ => 0) D))
      (bgnSubgroupIdealGame (fun _ => 15) (fun _ => ZMod 15) (fun _ => ZMod 15)
        (fun _ => testBgnParams 3)
        (bgnShiftDistinguisher (fun _ => 15) (fun _ => ZMod 15) (fun _ => ZMod 15)
          (fun _ => testBgnParams 3) (fun _ => 0) D))
      Within ε₀)
    (h₁ : Game.IndistinguishableWithin
      (bgnSubgroupRealGame (fun _ => 15) (fun _ => ZMod 15) (fun _ => ZMod 15)
        (fun _ => testBgnParams 3)
        (bgnShiftDistinguisher (fun _ => 15) (fun _ => ZMod 15) (fun _ => ZMod 15)
          (fun _ => testBgnParams 3) (fun _ => 1) D))
      (bgnSubgroupIdealGame (fun _ => 15) (fun _ => ZMod 15) (fun _ => ZMod 15)
        (fun _ => testBgnParams 3)
        (bgnShiftDistinguisher (fun _ => 15) (fun _ => ZMod 15) (fun _ => ZMod 15)
          (fun _ => testBgnParams 3) (fun _ => 1) D))
      Within ε₁) :
    Game.IndistinguishableWithin
      (bgnEncGame (fun _ => 15) (fun _ => ZMod 15) (fun _ => ZMod 15)
        (fun _ => testBgnParams 3) (fun _ => 0) D)
      (bgnEncGame (fun _ => 15) (fun _ => ZMod 15) (fun _ => ZMod 15)
        (fun _ => testBgnParams 3) (fun _ => 1) D)
      Within (fun n r => ε₀ n r + ε₁ n r) :=
  bgnEnc_indistinguishableWithin_of_reduction_le (fun _ => 15) (fun _ => ZMod 15)
    (fun _ => ZMod 15) (fun _ => testBgnParams 3) (fun _ => 0) (fun _ => 1) Within D h₀ h₁

/-- Concrete non-vacuity refutation: formulas with `1 ≠ 0` satisfied clauses below `q₂ = 5` on
`testBgnParams 3` are distinguished by `P.decryptT` with advantage `1 > 2⁻¹`. -/
theorem bgnEvalDNF_ne_count_refutes_15 :
    ¬ Game.IndistinguishableWithin
        (bgnEvalDNFGame (fun _ => 15) (fun _ => ZMod 15) (fun _ => ZMod 15)
          (fun _ => testBgnParams 3) (fun _ => [bgnClauseAnd])
          (fun _ _ => true) (fun _ _ => 2)
          (fun (_ : Unit) _ c =>
            PMF.pure (decide (((testBgnParams 3).decryptT c).map Fin.val =
              some (satisfiedCount [bgnClauseAnd] (fun _ => true))))))
        (bgnEvalDNFGame (fun _ => 15) (fun _ => ZMod 15) (fun _ => ZMod 15)
          (fun _ => testBgnParams 3) (fun _ => [bgnClauseAnd])
          (fun _ _ => false) (fun _ _ => 4)
          (fun (_ : Unit) _ c =>
            PMF.pure (decide (((testBgnParams 3).decryptT c).map Fin.val =
              some (satisfiedCount [bgnClauseAnd] (fun _ => true))))))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (2 : ℝ≥0)⁻¹) :=
  not_bgnEvalDNF_indistinguishableWithin_ne_count (fun _ => 15) (fun _ => ZMod 15)
    (fun _ => ZMod 15) (fun _ => testBgnParams 3)
    (fun _ => [bgnClauseAnd]) (fun _ _ => true) (fun _ _ => 2)
    (fun _ => [bgnClauseAnd]) (fun _ _ => false) (fun _ _ => 4)
    (testBgnParams_gT_inj 3) (by decide) (by decide) (by decide)

/-- Concrete non-vacuity refutation: `a = 0` (`testBgnParams 0`) collapses blinding (`h = 0`) and
breaks ciphertext indistinguishability (`0 • 1 ≠ 1 • 1`). -/
theorem bgnEnc_trivial_blinding_refutes_15 :
    ¬ Game.IndistinguishableWithin
        (bgnEncGame (fun _ => 15) (fun _ => ZMod 15) (fun _ => ZMod 15)
          (fun _ => testBgnParams 0) (fun _ => 0)
          (fun (_ : Unit) _ c => PMF.pure (decide (c = (0 : ZMod 15) • (testBgnParams 0).g))))
        (bgnEncGame (fun _ => 15) (fun _ => ZMod 15) (fun _ => ZMod 15)
          (fun _ => testBgnParams 0) (fun _ => 1)
          (fun (_ : Unit) _ c => PMF.pure (decide (c = (0 : ZMod 15) • (testBgnParams 0).g))))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (2 : ℝ≥0)⁻¹) :=
  not_bgnEnc_indistinguishableWithin_trivial_blinding (fun _ => 15) (fun _ => ZMod 15)
    (fun _ => ZMod 15) (fun _ => testBgnParams 0) (fun _ => 0) (fun _ => 1) rfl
    (by decide : (0 : ZMod 15) • (testBgnParams 0).g ≠ (1 : ZMod 15) • (testBgnParams 0).g)

end BGNTests

/-! ### Benaloh concrete instances and refutations -/

section BenalohTests

/-- Concrete Benaloh parameters `p = 7`, `q = 5`, `r = 3`, `modulus = 35`, `y = 2`. -/
def testBenalohParams : BenalohParams where
  p := 7
  q := 5
  r := 3
  prime_p := by decide
  prime_q := by decide
  p_ne_q := by decide
  two_lt_q := by decide
  two_le_r := by decide
  r_dvd_p_sub_one := by decide
  coprime_r_p_div := by decide
  coprime_r_q_sub_one := by decide
  y := ZMod.unitOfCoprime 2 (by decide)
  y_pow_ne_one := by
    intro f hf hdvd
    have hf3 : f = 3 := (Nat.Prime.dvd_iff_eq (by decide) hf.ne_one).mp hdvd |>.symm
    subst hf3
    decide

/-- Concrete `0`-advantage congruence privacy on `testBenalohParams` (`1 ≡ 4 [MOD 3]`). -/
theorem benalohEncryptMod_concrete_35 {Adversary Resource : Type*}
    (Within : ℕ → Resource → Adversary → Prop)
    (D : Adversary → ∀ _ : ℕ, (ZMod testBenalohParams.modulus)ˣ → Game) :
    Game.IndistinguishableWithin
      (benalohEncGame (fun _ => testBenalohParams) (fun _ => 1) D)
      (benalohEncGame (fun _ => testBenalohParams) (fun _ => 4) D)
      Within (fun _ _ => 0) :=
  benalohEncryptMod_indistinguishableWithin (fun _ => testBenalohParams)
    (fun _ => 1) (fun _ => 4) (fun _ => by decide) Within D

/-- Concrete `0`-advantage re-randomization privacy on `testBenalohParams`. -/
theorem benalohRerandomize_concrete_35 {Adversary Resource : Type*}
    (Within : ℕ → Resource → Adversary → Prop)
    (D : Adversary → ∀ _ : ℕ, (ZMod testBenalohParams.modulus)ˣ → Game) :
    Game.IndistinguishableWithin
      (fun A n => ((PMF.uniformOfFintype (ZMod testBenalohParams.modulus)ˣ).map
        fun v => encrypt testBenalohParams.y testBenalohParams.r 1 1 *
          v ^ testBenalohParams.r).bind (D A n))
      (benalohEncGame (fun _ => testBenalohParams) (fun _ => 1) D)
      Within (fun _ _ => 0) :=
  benalohRerandomize_indistinguishableWithin (fun _ => testBenalohParams)
    (fun _ => encrypt testBenalohParams.y testBenalohParams.r 1 1) (fun _ => 1)
    (fun _ => testBenalohParams.decrypt_encrypt (m := 1) (by decide) 1) Within D

/-- Concrete `0`-advantage homomorphic product privacy on `testBenalohParams`. -/
theorem benalohMul_concrete_35 {Adversary Resource : Type*}
    (Within : ℕ → Resource → Adversary → Prop)
    (D : Adversary → ∀ _ : ℕ, (ZMod testBenalohParams.modulus)ˣ → Game) :
    Game.IndistinguishableWithin
      (fun A n => (testBenalohParams.encryptDist 1 |>.bind fun c₁ =>
        (testBenalohParams.encryptDist 2).map fun c₂ => c₁ * c₂).bind (D A n))
      (benalohEncGame (fun _ => testBenalohParams) (fun _ => (1 + 2) % testBenalohParams.r) D)
      Within (fun _ _ => 0) :=
  benalohMul_indistinguishableWithin (fun _ => testBenalohParams)
    (fun _ => 1) (fun _ => 2) Within D

/-- Step-helper test over `testBenalohParams`: instantiates `testBenalohParams`, plaintexts `1`
vs `2`, and explicit message-shift distinguishers while keeping `(Within, ε₀, ε₁)` and `r`-th
residuosity bounds `(h₀, h₁)` abstract per `#11120` / `#5285`. -/
theorem benalohEnc_step_transfer_35 {Adversary Resource : Type*}
    (Within : ℕ → Resource → Adversary → Prop)
    (D : Adversary → ∀ _ : ℕ, (ZMod testBenalohParams.modulus)ˣ → Game)
    {ε₀ ε₁ : ℕ → Resource → ℝ≥0}
    (h₀ : Game.IndistinguishableWithin
      (benalohRthResGame (fun _ => testBenalohParams)
        (benalohShiftDistinguisher (fun _ => testBenalohParams) (fun _ => 1) D))
      (benalohUniformUnitGame (fun _ => testBenalohParams)
        (benalohShiftDistinguisher (fun _ => testBenalohParams) (fun _ => 1) D))
      Within ε₀)
    (h₁ : Game.IndistinguishableWithin
      (benalohRthResGame (fun _ => testBenalohParams)
        (benalohShiftDistinguisher (fun _ => testBenalohParams) (fun _ => 2) D))
      (benalohUniformUnitGame (fun _ => testBenalohParams)
        (benalohShiftDistinguisher (fun _ => testBenalohParams) (fun _ => 2) D))
      Within ε₁) :
    Game.IndistinguishableWithin
      (benalohEncGame (fun _ => testBenalohParams) (fun _ => 1) D)
      (benalohEncGame (fun _ => testBenalohParams) (fun _ => 2) D)
      Within (fun n r => ε₀ n r + ε₁ n r) :=
  benalohEnc_indistinguishableWithin_of_reduction_le (fun _ => testBenalohParams)
    (fun _ => 1) (fun _ => 2) Within D h₀ h₁

/-- Concrete non-vacuity refutation: `1 % 3 ≠ 2 % 3` distinguishes `testBenalohParams` ciphertexts
with advantage `1 > 2⁻¹`. -/
theorem benalohEnc_ne_mod_refutes_35 :
    ¬ Game.IndistinguishableWithin
        (benalohEncGame (fun _ => testBenalohParams) (fun _ => 1)
          (fun (_ : Unit) _ c => PMF.pure (decide (testBenalohParams.decrypt c = some (1 % 3)))))
        (benalohEncGame (fun _ => testBenalohParams) (fun _ => 2)
          (fun (_ : Unit) _ c => PMF.pure (decide (testBenalohParams.decrypt c = some (1 % 3)))))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (2 : ℝ≥0)⁻¹) :=
  not_benalohEnc_indistinguishableWithin_ne_mod (fun _ => testBenalohParams)
    (fun _ => 1) (fun _ => 2) (by decide)

/-- Concrete non-vacuity refutation: re-randomizing an encryption of `2` preserves its class and is
distinguished from an encryption of `1` with advantage `1 > 2⁻¹`. -/
theorem benalohRerandomize_ne_dec_refutes_35 :
    ¬ Game.IndistinguishableWithin
        (fun (_ : Unit) _ => ((PMF.uniformOfFintype (ZMod testBenalohParams.modulus)ˣ).map
          fun v => encrypt testBenalohParams.y testBenalohParams.r 2 1 *
            v ^ testBenalohParams.r).bind fun z =>
              PMF.pure (decide (testBenalohParams.decrypt z = some 1)))
        (benalohEncGame (fun _ => testBenalohParams) (fun _ => 1)
          (fun (_ : Unit) _ z => PMF.pure (decide (testBenalohParams.decrypt z = some 1))))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (2 : ℝ≥0)⁻¹) :=
  not_benalohRerandomize_indistinguishableWithin_ne_dec (fun _ => testBenalohParams)
    (fun _ => encrypt testBenalohParams.y testBenalohParams.r 2 1) (fun _ => 1) (by decide)
    (by rw [testBenalohParams.decrypt_encrypt (m := 2) (by decide) 1]; decide)

end BenalohTests

end

end CslibFrontierTests.Crypto.ConcreteBatchVerifyMixnet
