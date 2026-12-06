/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.BatchVerify
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Languages.Probabilistic.Oracle.Lipschitz

/-!
# Concrete Soundness and Query-Bounded Oracle Indistinguishability for Batch Verification

This module wraps the exact finite-`PMF` soundness theorems of
`CslibFrontier/Crypto/Protocols/BatchVerify.lean` in resource-indexed concrete security games
(`Game.SuccWithin`, `Game.IndistinguishableWithin`) and adaptive `Q`-query oracle games
(`Game.WithinQueries`), paired with uniform asymptotic recovery (`Game.Indistinguishable`) and a
tightness lower bound.

## Model and accounting

* **Single-batch soundness (`Game.SuccWithin`):** parameterized over arbitrary `{Adversary}` and
  `{Resource}` with admissibility predicate `Within`, so bounds are unconditional and
  information-theoretic — holding for unbounded, computationally bounded, or query-bounded
  adversaries alike (`batchCheckAdd`, `batchVerifySchnorr`, `batchVerifySchnorrSmall`,
  `batchVerifyPairing`, `batchVerifyPairingShared`).
* **Adaptive multi-batch oracle soundness (`Game.WithinQueries`):** an adaptive `ProbOracleComp`
  distinguisher submits up to `Q` batches `(m, claim)` dynamically to stateless oracles evaluated
  via `OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle _)` and observes the Boolean
  accept/reject decision vs. an ideal sound verifier.
  By `ProbOracleComp.LipschitzAt.of_isQueryBounded`,
  each batch query adds at most `q⁻¹` (or `L⁻¹` for Bellare–Garay–Rabin small exponents), yielding
  total advantage at most `Q * ε n`.

## Main definitions

* `Cslib.Crypto.Protocols.BatchVerify.batchVerifierOracle`,
  `Cslib.Crypto.Protocols.BatchVerify.taggedBatchOracle`,
  `Cslib.Crypto.Protocols.BatchVerify.idealBatchOracle`: stateless randomized batch-verifier,
  security-parameter-tagged adaptive batch-verifier, and ideal sound-verifier oracles.
* `Cslib.Crypto.Protocols.BatchVerify.TaggedBatchQuery`,
  `Cslib.Crypto.Protocols.BatchVerify.BatchAddQuery`,
  `Cslib.Crypto.Protocols.BatchVerify.SchnorrBatchQuery`,
  `Cslib.Crypto.Protocols.BatchVerify.PairingBatchQuery`,
  `Cslib.Crypto.Protocols.BatchVerify.PairingSharedQuery`: dynamic-size query structures for
  additive, Schnorr, multi-key pairing, and shared-key pairing batch verification.
* `Cslib.Crypto.Protocols.BatchVerify.batchAddSoundnessGame`,
  `Cslib.Crypto.Protocols.BatchVerify.batchSchnorrSmallSoundnessGame`: single-batch soundness
  experiments against randomized batch generators.

## Main results

* `Cslib.Crypto.Protocols.BatchVerify.batchAddSoundness_succWithin`,
  `Cslib.Crypto.Protocols.BatchVerify.batchSchnorrSmallSoundness_succWithin`: single-batch concrete
  `SuccWithin` soundness bounds `(q n : ℝ≥0)⁻¹` and `(L n : ℝ≥0)⁻¹`.
* `Cslib.Crypto.Protocols.BatchVerify.batchAddOracle_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.BatchVerify.batchSchnorrOracle_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.BatchVerify.batchSchnorrSmallOracle_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.BatchVerify.batchPairingOracle_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.BatchVerify.batchPairingSharedOracle_indistinguishableWithin`:
  adaptive `Q`-query `WithinQueries` bounds `Q * (q n : ℝ≥0)⁻¹` and `Q * (L n : ℝ≥0)⁻¹`.
* `Cslib.Crypto.Protocols.BatchVerify.batchMulPosSingletonOracle_indistinguishableWithin`: exact
  `0`-error indistinguishability at `m = 1` under `NoSmallOrder (L n + 1)`.
* `Cslib.Crypto.Protocols.BatchVerify.batchAddOracle_indistinguishable`,
  `Cslib.Crypto.Protocols.BatchVerify.batchSchnorrSmallOracle_indistinguishable`: asymptotic
  indistinguishability over polynomially query-bounded adversaries whenever `(q n : ℝ≥0)⁻¹` or
  `(L n : ℝ≥0)⁻¹` is `Negligible`.
* `Cslib.Crypto.Protocols.BatchVerify.inv_le_batchSchnorrSmallSoundness_succProbability`:
  tightness lower bound `(L n : ℝ≥0)⁻¹ ≤ succProbability` at `m = 1` for arbitrary `n` when
  `g n ≠ 0`.

## References

* M. Bellare, J. A. Garay, and T. Rabin, *Fast Batch Verification for Modular Exponentiation and
  Digital Signatures*, EUROCRYPT 1998 (background motivation).
-/

public section

namespace Cslib.Crypto.Protocols.BatchVerify

open Cslib.Crypto Cslib.Probability
open scoped ENNReal NNReal

/-! ### Shared adaptive `Q`-query oracle helper -/

section OracleHelpers

/-- Stateless randomized batch-verifier oracle returning `check req s` for uniform
`s : S req`. -/
@[expose] noncomputable def batchVerifierOracle {Query : Type} (S : Query → Type)
    [∀ req, Fintype (S req)] [∀ req, Nonempty (S req)] (check : ∀ req, S req → Bool) :
    Query → PMF Bool :=
  fun req => (PMF.uniformOfFintype (S req)).map fun s => check req s

/-- Stateless ideal sound batch verifier returning `decide (valid req)`. -/
@[expose] noncomputable def idealBatchOracle {Query : Type} (valid : Query → Prop)
    [DecidablePred valid] : Query → PMF Bool :=
  fun req => PMF.pure (decide (valid req))

/-- Security-parameter-tagged adaptive query wrapper pairing parameter `param` with `query`. -/
structure TaggedBatchQuery (Query : ℕ → Type) where
  /-- Target security parameter index. -/
  param : ℕ
  /-- Underlying batch query payload at security parameter `param`. -/
  query : Query param

/-- Security-parameter-tagged adaptive batch oracle: at parameter `n`, runs `batchVerifierOracle`
on queries tagged with `n` (`req.param = n`) and falls back to `idealBatchOracle` otherwise. -/
@[expose] noncomputable def taggedBatchOracle {Query : ℕ → Type} (S : ∀ n, Query n → Type)
    [∀ n req, Fintype (S n req)] [∀ n req, Nonempty (S n req)]
    (check : ∀ n req, S n req → Bool) (valid : ∀ n, Query n → Prop)
    [∀ n, DecidablePred (valid n)] (n : ℕ) :
    TaggedBatchQuery Query → PMF Bool :=
  fun req =>
    if req.param = n then
      batchVerifierOracle (S req.param) (check req.param) req.query
    else
      idealBatchOracle (fun r : TaggedBatchQuery Query => valid r.param r.query) req

/-- Step closeness for stateless `batchVerifierOracle` vs. `idealBatchOracle`. -/
private theorem closeTo_batchVerifierOracle {Query : Type} (S : Query → Type)
    [∀ req, Fintype (S req)] [∀ req, Nonempty (S req)]
    (check : ∀ req, S req → Bool) (valid : Query → Prop) [DecidablePred valid] {ε : ℝ≥0}
    (hcomp : ∀ req s, valid req → check req s = true)
    (hsound : ∀ req, ¬ valid req →
      ((PMF.uniformOfFintype (S req)).map fun s => check req s) true ≤ ε)
    (req : Query) :
    CloseTo (batchVerifierOracle S check req) (idealBatchOracle valid req) ε := by
  by_cases hv : valid req
  · have hleft : batchVerifierOracle S check req = PMF.pure true := by
      simp only [batchVerifierOracle, hcomp req _ hv]
      exact PMF.map_const _ true
    have hright : idealBatchOracle valid req = PMF.pure true := by
      simp [idealBatchOracle, hv]
    rw [hleft, hright]
    exact (CloseTo.refl _).mono zero_le
  · have hright : idealBatchOracle valid req = PMF.pure false := by
      simp [idealBatchOracle, hv]
    rw [batchVerifierOracle, hright]
    refine Game.closeTo_iff_advantage_le.mpr ?_
    rw [Game.advantage_pure_false, Game.succProbability]
    simpa only [ENNReal.toNNReal_coe] using
      ENNReal.toNNReal_mono ENNReal.coe_ne_top (hsound req hv)

/-- Shared adaptive `Q`-query indistinguishability of stateless `taggedBatchOracle` vs.
`idealBatchOracle` with error `(M n : ℝ≥0)⁻¹`. -/
private theorem batchOracle_indistinguishableWithin {Query : ℕ → Type}
    (S : ∀ n, Query n → Type) [∀ n req, Fintype (S n req)] [∀ n req, Nonempty (S n req)]
    (check : ∀ n req, S n req → Bool) (valid : ∀ n, Query n → Prop)
    [∀ n, DecidablePred (valid n)] (M : ℕ → ℕ) [∀ n, NeZero (M n)]
    (hcomp : ∀ n req (s : S n req), valid n req → check n req s = true)
    (hsound : ∀ n req, ¬ valid n req →
      ((PMF.uniformOfFintype (S n req)).map fun s => check n req s) true ≤ (M n : ℝ≥0∞)⁻¹) :
    Game.IndistinguishableWithin
      (fun (D : ℕ → List Bool → ProbOracleComp (fun _ : TaggedBatchQuery Query => Bool) Bool) n =>
        OracleComp.evalWith
          (OracleComp.sumHandler ProbComp.unifOracle (taggedBatchOracle S check valid n))
          (D n []))
      (fun D n => OracleComp.evalWith
        (OracleComp.sumHandler ProbComp.unifOracle
          (idealBatchOracle fun r : TaggedBatchQuery Query => valid r.param r.query))
        (D n []))
      Game.WithinQueries (fun n Q => Q * (M n : ℝ≥0)⁻¹) := fun n Q D hD => by
  have hM0 : (M n : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne (M n))
  have hstep : ∀ req : TaggedBatchQuery Query,
      CloseTo (taggedBatchOracle S check valid n req)
        (idealBatchOracle (fun r : TaggedBatchQuery Query => valid r.param r.query) req)
        (((M n : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    rintro ⟨k, q⟩
    by_cases hk : k = n
    · subst hk
      rw [taggedBatchOracle]
      simp only [↓reduceIte]
      have hid : idealBatchOracle (fun r : TaggedBatchQuery Query => valid r.param r.query)
          ⟨k, q⟩ = idealBatchOracle (valid k) q :=
        congrArg (fun d => PMF.pure (@decide (valid k q) d)) (Subsingleton.elim _ _)
      rw [hid]
      exact closeTo_batchVerifierOracle (S k) (check k) (valid k) (fun r s hv => hcomp k r s hv)
        (fun r hv => by simpa only [ENNReal.coe_inv hM0, ENNReal.coe_natCast] using hsound k r hv)
        q
    · rw [taggedBatchOracle]
      simp only [hk, ↓reduceIte]
      exact (CloseTo.refl _).mono zero_le
  refine Game.closeTo_iff_advantage_le.mp ?_
  simpa only [ENNReal.coe_mul, ENNReal.coe_natCast] using
    (ProbOracleComp.LipschitzAt.of_isQueryBounded hD (taggedBatchOracle S check valid n))
      (idealBatchOracle fun r : TaggedBatchQuery Query => valid r.param r.query)
      ((M n : ℝ≥0)⁻¹ : ℝ≥0) hstep

/-- Convert an `ℝ≥0∞` unit probability bound into a `Game.SuccWithin` bound over a sampler. -/
private theorem succWithin_bind_of_le {α : ℕ → Type*} {Adversary Resource : Type*}
    {Within : ℕ → Resource → Adversary → Prop} (batches : Adversary → ∀ n, ProbComp (α n))
    (step : ∀ n, α n → Game) (ε : ℕ → ℝ≥0)
    (h : ∀ n a, Game.succProbability (step n a) ≤ ε n) :
    Game.SuccWithin (fun A n => (batches A n).eval.bind (step n)) Within (fun n _ => ε n) := by
  intro n _ A _
  rw [← Game.advantage_pure_false, ← (batches A n).eval.bind_const (PMF.pure false)]
  refine Game.advantage_bind_le_nnreal (batches A n).eval (step n) (fun _ => PMF.pure false) ?_
  intro a
  simpa only [Game.advantage_pure_false] using h n a

end OracleHelpers

/-! ### Single-batch concrete soundness (`Game.SuccWithin`) -/

section SingleBatch

/-- Randomized single-batch additive soundness experiment: `batches A n` emits `(lhs, rhs)` and
uniform `s : Fin (m n) → ZMod (q n)` tests whether `batchCheckAdd` falsely accepts an invalid
claim. -/
@[expose] noncomputable def batchAddSoundnessGame (q : ℕ → ℕ) (G : ℕ → Type*) (m : ℕ → ℕ)
    [∀ n, AddCommGroup (G n)] [∀ n, Module (ZMod (q n)) (G n)] [∀ n, DecidableEq (G n)]
    [∀ n, NeZero (q n)] {Adversary : Type*}
    (batches : Adversary → ∀ n, ProbComp ((Fin (m n) → G n) × (Fin (m n) → G n)))
    (A : Adversary) (n : ℕ) : Game :=
  (batches A n).eval.bind fun ⟨lhs, rhs⟩ =>
    (PMF.uniformOfFintype (Fin (m n) → ZMod (q n))).map fun s =>
      decide (∃ i, lhs i ≠ rhs i) && decide (batchCheckAdd s lhs rhs)

/-- **Unconditional single-batch additive soundness:** over any `ZMod (q n)`-module (`q n` prime),
any adversary has false-accept probability at most `(q n : ℝ≥0)⁻¹`. -/
theorem batchAddSoundness_succWithin (q : ℕ → ℕ) (G : ℕ → Type*) (m : ℕ → ℕ)
    [∀ n, Fact (q n).Prime] [∀ n, AddCommGroup (G n)] [∀ n, Module (ZMod (q n)) (G n)]
    [∀ n, DecidableEq (G n)] {Adversary Resource : Type*}
    (Within : ℕ → Resource → Adversary → Prop)
    (batches : Adversary → ∀ n, ProbComp ((Fin (m n) → G n) × (Fin (m n) → G n))) :
    Game.SuccWithin (batchAddSoundnessGame q G m batches) Within (fun n _ => (q n : ℝ≥0)⁻¹) := by
  refine succWithin_bind_of_le batches _ (fun n => (q n : ℝ≥0)⁻¹) fun n p => ?_
  rcases p with ⟨lhs, rhs⟩
  by_cases hbad : ∃ i, lhs i ≠ rhs i
  · have hpr : ((PMF.uniformOfFintype (Fin (m n) → ZMod (q n))).map fun s =>
        decide (∃ i, lhs i ≠ rhs i) && decide (batchCheckAdd s lhs rhs)) true ≤
        ((q n : ℝ≥0)⁻¹ : ℝ≥0∞) := by
      simpa [hbad] using eval_batchCheckAdd_le_inv_q (q := q n) hbad
    rw [Game.succProbability]
    have hq0 : (q n : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : (q n).Prime).ne_zero
    simpa only [ENNReal.coe_inv hq0, ENNReal.toNNReal_coe] using
      ENNReal.toNNReal_mono ENNReal.coe_ne_top
        (by simpa [ENNReal.coe_inv hq0] using hpr)
  · have hfalse : ((PMF.uniformOfFintype (Fin (m n) → ZMod (q n))).map fun s =>
        decide (∃ i, lhs i ≠ rhs i) && decide (batchCheckAdd s lhs rhs)) =
        PMF.pure false := by
      simp only [hbad, decide_false, Bool.false_and]
      exact PMF.map_const _ false
    dsimp only
    rw [hfalse, Game.succProbability, PMF.pure_apply]
    simp

/-- Randomized single-batch small-exponent Schnorr soundness experiment (Bellare–Garay–Rabin). -/
@[expose] noncomputable def batchSchnorrSmallSoundnessGame (q L : ℕ → ℕ) (G : ℕ → Type*)
    (g : ∀ n, G n) (m : ℕ → ℕ) [∀ n, AddCommGroup (G n)] [∀ n, Module (ZMod (q n)) (G n)]
    [∀ n, DecidableEq (G n)] [∀ n, NeZero (L n)] {Adversary : Type*}
    (batches : Adversary → ∀ n, ProbComp (Fin (m n) → SchnorrEntry (q n) (G n)))
    (A : Adversary) (n : ℕ) : Game :=
  (batches A n).eval.bind fun entries =>
    (PMF.uniformOfFintype (Fin (m n) → Fin (L n))).map fun s =>
      decide (∃ i, ¬ (entries i).valid (g n)) && decide (batchVerifySchnorrSmall (g n) s entries)

/-- **Unconditional single-batch small-exponent Schnorr soundness:** for `q n` prime and
`L n ≤ q n`, any adversary has false-accept probability at most `(L n : ℝ≥0)⁻¹`. -/
theorem batchSchnorrSmallSoundness_succWithin (q L : ℕ → ℕ) (G : ℕ → Type*) (g : ∀ n, G n)
    (m : ℕ → ℕ) [∀ n, Fact (q n).Prime] [∀ n, AddCommGroup (G n)]
    [∀ n, Module (ZMod (q n)) (G n)] [∀ n, DecidableEq (G n)] [∀ n, NeZero (L n)]
    (hL : ∀ n, L n ≤ q n) {Adversary Resource : Type*}
    (Within : ℕ → Resource → Adversary → Prop)
    (batches : Adversary → ∀ n, ProbComp (Fin (m n) → SchnorrEntry (q n) (G n))) :
    Game.SuccWithin (batchSchnorrSmallSoundnessGame q L G g m batches) Within
      (fun n _ => (L n : ℝ≥0)⁻¹) := by
  refine succWithin_bind_of_le batches _ (fun n => (L n : ℝ≥0)⁻¹) fun n entries => ?_
  by_cases hbad : ∃ i, ¬ (entries i).valid (g n)
  · have hpr := eval_batchVerifySchnorrSmall_le_inv (hL n) (g n) hbad
    rw [Game.succProbability]
    have hL0 : (L n : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne (L n))
    have hpr' : ((PMF.uniformOfFintype (Fin (m n) → Fin (L n))).map fun s =>
        decide (∃ i, ¬ (entries i).valid (g n)) &&
          decide (batchVerifySchnorrSmall (g n) s entries)) true ≤
        (((L n : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
      simpa [hbad, ENNReal.coe_inv hL0] using hpr
    simpa only [ENNReal.toNNReal_coe] using ENNReal.toNNReal_mono ENNReal.coe_ne_top hpr'
  · have hfalse : ((PMF.uniformOfFintype (Fin (m n) → Fin (L n))).map fun s =>
        decide (∃ i, ¬ (entries i).valid (g n)) &&
          decide (batchVerifySchnorrSmall (g n) s entries)) = PMF.pure false := by
      simp only [hbad, decide_false, Bool.false_and]
      exact PMF.map_const _ false
    rw [hfalse, Game.succProbability, PMF.pure_apply]
    simp

end SingleBatch

/-! ### Dynamic-size adaptive `Q`-query oracle security (`WithinQueries`) -/

section AdaptiveOracle

/-- Dynamic-size additive batch-check query `(size, lhs, rhs)`. -/
structure BatchAddQuery (G : Type) where
  /-- Number of equations in the batch. -/
  size : ℕ
  /-- Left-hand-side claims. -/
  lhs : Fin size → G
  /-- Right-hand-side claims. -/
  rhs : Fin size → G

/-- Dynamic-size Schnorr batch-verification query `(size, entries)`. -/
structure SchnorrBatchQuery (q : ℕ) (G : Type) where
  /-- Number of Schnorr verification entries in the batch. -/
  size : ℕ
  /-- Batch of Schnorr entries. -/
  entries : Fin size → SchnorrEntry q G

/-- Dynamic-size multi-key pairing batch-verification query `(size, entries)`. -/
structure PairingBatchQuery (G₁ G₂ : Type) where
  /-- Number of pairing verification entries in the batch. -/
  size : ℕ
  /-- Batch of multi-key pairing entries. -/
  entries : Fin size → PairingEntry G₁ G₂

/-- Dynamic-size shared-key pairing batch-verification query `(size, sigs, msgHashes)`. -/
structure PairingSharedQuery (G₁ : Type) where
  /-- Number of shared-key pairing entries in the batch. -/
  size : ℕ
  /-- Batch of signature group elements. -/
  sigs : Fin size → G₁
  /-- Batch of hashed-message group elements. -/
  msgHashes : Fin size → G₁

/-- **Adaptive `Q`-query security of `batchCheckAdd`**: distinguishing the randomized additive
batch verifier from an ideal sound verifier over at most `Q` dynamic-size queries has advantage at
most `Q * (q n : ℝ≥0)⁻¹`. -/
theorem batchAddOracle_indistinguishableWithin (q : ℕ → ℕ) (G : ℕ → Type)
    [∀ n, Fact (q n).Prime] [∀ n, AddCommGroup (G n)] [∀ n, Module (ZMod (q n)) (G n)]
    [∀ n, DecidableEq (G n)] :
    Game.IndistinguishableWithin
      (fun (D : ℕ → List Bool →
          ProbOracleComp (fun _ : TaggedBatchQuery (fun k => BatchAddQuery (G k)) => Bool) Bool)
        n => OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle (taggedBatchOracle
          (Query := fun k => BatchAddQuery (G k))
          (fun k req => Fin req.size → ZMod (q k))
          (fun _ req s => decide (batchCheckAdd s req.lhs req.rhs))
          (fun _ req => ∀ i, req.lhs i = req.rhs i) n)) (D n []))
      (fun D n => OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle
        (idealBatchOracle fun req : TaggedBatchQuery (fun k => BatchAddQuery (G k)) =>
          ∀ i, req.query.lhs i = req.query.rhs i)) (D n []))
      Game.WithinQueries (fun n Q => Q * (q n : ℝ≥0)⁻¹) := by
  classical
  exact batchOracle_indistinguishableWithin
    (Query := fun k => BatchAddQuery (G k)) (fun k req => Fin req.size → ZMod (q k))
    (fun _ req s => decide (batchCheckAdd s req.lhs req.rhs))
    (fun _ req => ∀ i, req.lhs i = req.rhs i) q
    (fun _ _ s hv => decide_eq_true (batchCheckAdd_of_forall_eq hv s))
    fun _ _ hnv => eval_batchCheckAdd_le_inv_q (not_forall.mp hnv)

/-- **Adaptive `Q`-query security of `batchVerifySchnorr`**: distinguishing the randomized Schnorr
batch verifier from the ideal sound verifier over at most `Q` queries has advantage at most
`Q * (q n : ℝ≥0)⁻¹`. -/
theorem batchSchnorrOracle_indistinguishableWithin (q : ℕ → ℕ) (G : ℕ → Type) (g : ∀ n, G n)
    [∀ n, Fact (q n).Prime] [∀ n, AddCommGroup (G n)] [∀ n, Module (ZMod (q n)) (G n)]
    [∀ n, DecidableEq (G n)] :
    Game.IndistinguishableWithin
      (fun (D : ℕ → List Bool → ProbOracleComp
          (fun _ : TaggedBatchQuery (fun k => SchnorrBatchQuery (q k) (G k)) => Bool) Bool) n =>
        OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle (taggedBatchOracle
          (Query := fun k => SchnorrBatchQuery (q k) (G k))
          (fun k req => Fin req.size → ZMod (q k))
          (fun k req s => decide (batchVerifySchnorr (g k) s req.entries))
          (fun k req => ∀ i, (req.entries i).valid (g k)) n)) (D n []))
      (fun D n => OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle
        (idealBatchOracle fun req : TaggedBatchQuery (fun k => SchnorrBatchQuery (q k) (G k)) =>
          ∀ i, (req.query.entries i).valid (g req.param))) (D n []))
      Game.WithinQueries (fun n Q => Q * (q n : ℝ≥0)⁻¹) := by
  classical
  exact batchOracle_indistinguishableWithin
    (Query := fun k => SchnorrBatchQuery (q k) (G k)) (fun k req => Fin req.size → ZMod (q k))
    (fun k req s => decide (batchVerifySchnorr (g k) s req.entries))
    (fun k req => ∀ i, (req.entries i).valid (g k)) q
    (fun k _ s hv => decide_eq_true (batchVerifySchnorr_of_forall_valid (g k) hv s))
    fun n _ hnv => eval_batchVerifySchnorr_le_inv_q (g n) (not_forall.mp hnv)

/-- **Adaptive `Q`-query security of Bellare–Garay–Rabin `batchVerifySchnorrSmall`**: over at most
`Q` queries with small-exponent bound `L n ≤ q n`, distinguishing from the ideal sound verifier
has advantage at most `Q * (L n : ℝ≥0)⁻¹`. -/
theorem batchSchnorrSmallOracle_indistinguishableWithin (q L : ℕ → ℕ) (G : ℕ → Type)
    (g : ∀ n, G n) [∀ n, Fact (q n).Prime] [∀ n, AddCommGroup (G n)]
    [∀ n, Module (ZMod (q n)) (G n)] [∀ n, DecidableEq (G n)] [∀ n, NeZero (L n)]
    (hL : ∀ n, L n ≤ q n) :
    Game.IndistinguishableWithin
      (fun (D : ℕ → List Bool → ProbOracleComp
          (fun _ : TaggedBatchQuery (fun k => SchnorrBatchQuery (q k) (G k)) => Bool) Bool) n =>
        OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle (taggedBatchOracle
          (Query := fun k => SchnorrBatchQuery (q k) (G k))
          (fun k req => Fin req.size → Fin (L k))
          (fun k req s => decide (batchVerifySchnorrSmall (g k) s req.entries))
          (fun k req => ∀ i, (req.entries i).valid (g k)) n)) (D n []))
      (fun D n => OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle
        (idealBatchOracle fun req : TaggedBatchQuery (fun k => SchnorrBatchQuery (q k) (G k)) =>
          ∀ i, (req.query.entries i).valid (g req.param))) (D n []))
      Game.WithinQueries (fun n Q => Q * (L n : ℝ≥0)⁻¹) := by
  classical
  exact batchOracle_indistinguishableWithin
    (Query := fun k => SchnorrBatchQuery (q k) (G k)) (fun k req => Fin req.size → Fin (L k))
    (fun k req s => decide (batchVerifySchnorrSmall (g k) s req.entries))
    (fun k req => ∀ i, (req.entries i).valid (g k)) L
    (fun _ _ s hv => decide_eq_true ((batchVerifySchnorrSmall_iff_batchCheckMul _ _ _).mpr
      (batchCheckMul_of_forall_eq (fun i => by rw [hv i]) s)))
    fun n _ hnv => eval_batchVerifySchnorrSmall_le_inv (hL n) (g n) (not_forall.mp hnv)

/-- **Adaptive `Q`-query security of `batchVerifyPairing`**: multi-key bilinear-pairing batch
verification has distinguishing advantage at most `Q * (q n : ℝ≥0)⁻¹`. -/
theorem batchPairingOracle_indistinguishableWithin (q : ℕ → ℕ) (G₁ G₂ GT : ℕ → Type)
    [∀ n, Fact (q n).Prime] [∀ n, AddCommGroup (G₁ n)] [∀ n, Module (ZMod (q n)) (G₁ n)]
    [∀ n, AddCommGroup (G₂ n)] [∀ n, Module (ZMod (q n)) (G₂ n)]
    [∀ n, AddCommGroup (GT n)] [∀ n, Module (ZMod (q n)) (GT n)] [∀ n, DecidableEq (GT n)]
    (pair : ∀ n, G₁ n →ₗ[ZMod (q n)] G₂ n →ₗ[ZMod (q n)] GT n) (g₂ : ∀ n, G₂ n) :
    Game.IndistinguishableWithin
      (fun (D : ℕ → List Bool → ProbOracleComp
          (fun _ : TaggedBatchQuery (fun k => PairingBatchQuery (G₁ k) (G₂ k)) => Bool) Bool)
        n => OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle (taggedBatchOracle
          (Query := fun k => PairingBatchQuery (G₁ k) (G₂ k))
          (fun k req => Fin req.size → ZMod (q k))
          (fun k req s => decide (batchVerifyPairing (pair k) (g₂ k) s req.entries))
          (fun k req => ∀ i, (req.entries i).valid (pair k) (g₂ k)) n)) (D n []))
      (fun D n => OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle
        (idealBatchOracle fun req :
          TaggedBatchQuery (fun k => PairingBatchQuery (G₁ k) (G₂ k)) =>
        ∀ i, (req.query.entries i).valid (pair req.param) (g₂ req.param))) (D n []))
      Game.WithinQueries (fun n Q => Q * (q n : ℝ≥0)⁻¹) := by
  classical
  exact batchOracle_indistinguishableWithin
    (Query := fun k => PairingBatchQuery (G₁ k) (G₂ k)) (fun k req => Fin req.size → ZMod (q k))
    (fun k req s => decide (batchVerifyPairing (pair k) (g₂ k) s req.entries))
    (fun k req => ∀ i, (req.entries i).valid (pair k) (g₂ k)) q
    (fun k _ s hv => decide_eq_true (batchVerifyPairing_of_forall_valid (pair k) (g₂ k) hv s))
    fun n _ hnv => eval_batchVerifyPairing_le_inv_q (pair n) (g₂ n) (not_forall.mp hnv)

/-- **Adaptive `Q`-query security of `batchVerifyPairingShared`**: shared-key pairing batching
(2 pairings per batch) has advantage at most `Q * (q n : ℝ≥0)⁻¹`. -/
theorem batchPairingSharedOracle_indistinguishableWithin (q : ℕ → ℕ) (G₁ G₂ GT : ℕ → Type)
    [∀ n, Fact (q n).Prime] [∀ n, AddCommGroup (G₁ n)] [∀ n, Module (ZMod (q n)) (G₁ n)]
    [∀ n, AddCommGroup (G₂ n)] [∀ n, Module (ZMod (q n)) (G₂ n)]
    [∀ n, AddCommGroup (GT n)] [∀ n, Module (ZMod (q n)) (GT n)] [∀ n, DecidableEq (GT n)]
    (pair : ∀ n, G₁ n →ₗ[ZMod (q n)] G₂ n →ₗ[ZMod (q n)] GT n) (g₂ : ∀ n, G₂ n) (pk : ∀ n, G₂ n) :
    Game.IndistinguishableWithin
      (fun (D : ℕ → List Bool → ProbOracleComp
          (fun _ : TaggedBatchQuery (fun k => PairingSharedQuery (G₁ k)) => Bool) Bool) n =>
        OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle (taggedBatchOracle
          (Query := fun k => PairingSharedQuery (G₁ k))
          (fun k req => Fin req.size → ZMod (q k))
          (fun k req s => decide (batchVerifyPairingShared (pair k) (g₂ k) (pk k) s req.sigs
            req.msgHashes))
          (fun k req => ∀ i, pair k (req.sigs i) (g₂ k) = pair k (req.msgHashes i) (pk k)) n))
          (D n []))
      (fun D n => OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle
        (idealBatchOracle fun req :
          TaggedBatchQuery (fun k => PairingSharedQuery (G₁ k)) => ∀ i,
            pair req.param (req.query.sigs i) (g₂ req.param) =
              pair req.param (req.query.msgHashes i) (pk req.param))) (D n []))
      Game.WithinQueries (fun n Q => Q * (q n : ℝ≥0)⁻¹) := by
  classical
  exact batchOracle_indistinguishableWithin
    (Query := fun k => PairingSharedQuery (G₁ k)) (fun k req => Fin req.size → ZMod (q k))
    (fun k req s => decide (batchVerifyPairingShared (pair k) (g₂ k) (pk k) s req.sigs
      req.msgHashes))
    (fun k req => ∀ i, pair k (req.sigs i) (g₂ k) = pair k (req.msgHashes i) (pk k)) q
    (fun k _ s hv => decide_eq_true
      (batchVerifyPairingShared_of_forall_valid (pair k) (g₂ k) (pk k) hv s))
    fun n _ hnv => eval_batchVerifyPairingShared_le_inv_q (pair n) (g₂ n) (pk n) (not_forall.mp hnv)

/-- **Zero false-accept singleton oracle for `batchCheckMulPos`**: when `m = 1` and
`NoSmallOrder (L n + 1)` holds on every non-identity element, `batchCheckMulPos` is identically
distributed to the ideal sound verifier (`0` error for all adversaries and query counts). -/
theorem batchMulPosSingletonOracle_indistinguishableWithin (L : ℕ → ℕ) (G : ℕ → Type)
    [∀ n, CommGroup (G n)] [∀ n, DecidableEq (G n)] [∀ n, NeZero (L n)]
    (hord : ∀ n (e : G n), e ≠ 1 → NoSmallOrder (L n + 1) e)
    {Adversary Resource : Type*} (Within : ℕ → Resource → Adversary → Prop)
    (D : Adversary → ∀ n, ProbOracleComp (fun _ : Fin 1 → G n × G n => Bool) Bool) :
    Game.IndistinguishableWithin
      (fun A n => OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle
        (batchVerifierOracle (fun _ => Fin 1 → Fin (L n))
          fun req s => decide (batchCheckMulPos s (fun i => (req i).1) (fun i => (req i).2))))
        (D A n))
      (fun A n => OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle
        (idealBatchOracle fun req : Fin 1 → G n × G n => ∀ i, (req i).1 = (req i).2))
        (D A n))
      Within (fun _ _ => 0) := by
  classical
  intro n _ A _
  dsimp only
  have horac :
      batchVerifierOracle (fun _ : Fin 1 → G n × G n => Fin 1 → Fin (L n))
        (fun req s => decide (batchCheckMulPos s (fun i => (req i).1) (fun i => (req i).2))) =
        idealBatchOracle fun req : Fin 1 → G n × G n => ∀ i, (req i).1 = (req i).2 := by
    funext req
    have hconst : ∀ s : Fin 1 → Fin (L n),
        decide (batchCheckMulPos s (fun i => (req i).1) (fun i => (req i).2)) =
          decide (∀ i, (req i).1 = (req i).2) := fun s => by
      by_cases hv : ∀ i, (req i).1 = (req i).2
      · rw [decide_eq_true (batchCheckMulPos_of_forall_eq hv s), decide_eq_true hv]
      · have hne : (req 0).1 ≠ (req 0).2 := fun heq => hv fun i => by
          fin_cases i
          exact heq
        have hcard := card_filter_batchCheckMulPos_singleton_eq_zero (G := G n) (L := L n)
          (lhs := fun i => (req i).1) (rhs := fun i => (req i).2)
          (hord n _ fun heq => hne (eq_of_mul_inv_eq_one heq))
        have hmem : ¬ batchCheckMulPos s (fun i => (req i).1) (fun i => (req i).2) :=
          fun hs => absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩) <| by
            rw [Finset.card_eq_zero.mp hcard]
            exact Finset.notMem_empty s
        simp [hv, hmem]
    rw [batchVerifierOracle, idealBatchOracle]
    simp only [hconst]
    exact PMF.map_const _ _
  rw [horac, Game.advantage_self]

end AdaptiveOracle

/-! ### Asymptotic recovery for polynomially query-bounded adversaries -/

section Asymptotic

/-- **Asymptotic adaptive `batchCheckAdd` soundness**: whenever `(q n : ℝ≥0)⁻¹` is negligible, no
polynomially query-bounded adaptive distinguisher can distinguish `batchCheckAdd` from an ideal
rejecting verifier. -/
theorem batchAddOracle_indistinguishable (q : ℕ → ℕ) (G : ℕ → Type)
    [∀ n, Fact (q n).Prime] [∀ n, AddCommGroup (G n)] [∀ n, Module (ZMod (q n)) (G n)]
    [∀ n, DecidableEq (G n)] (hq : Negligible fun n => (q n : ℝ≥0)⁻¹) :
    Game.Indistinguishable
      (fun (D : ℕ → List Bool →
          ProbOracleComp (fun _ : TaggedBatchQuery (fun k => BatchAddQuery (G k)) => Bool) Bool)
        n => OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle (taggedBatchOracle
          (Query := fun k => BatchAddQuery (G k))
          (fun k req => Fin req.size → ZMod (q k))
          (fun _ req s => decide (batchCheckAdd s req.lhs req.rhs))
          (fun _ req => ∀ i, req.lhs i = req.rhs i) n)) (D n []))
      (fun D n => OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle
        (idealBatchOracle fun req : TaggedBatchQuery (fun k => BatchAddQuery (G k)) =>
          ∀ i, req.query.lhs i = req.query.rhs i)) (D n []))
      (fun D => ∃ Q : ℕ → ℕ,
        PolynomiallyBounded Q ∧ ∀ᶠ n in Filter.atTop, (D n []).IsQueryBounded (Q n)) :=
  (batchAddOracle_indistinguishableWithin q G).indistinguishable PolynomiallyBounded
    (fun _ h => h) (fun _ hQ => hq.polynomiallyBounded_mul hQ)

/-- **Asymptotic adaptive Bellare–Garay–Rabin `batchVerifySchnorrSmall` soundness**: whenever
`L n ≤ q n` and `(L n : ℝ≥0)⁻¹` is negligible, no polynomially query-bounded adaptive
distinguisher can distinguish `batchVerifySchnorrSmall` from an ideal rejecting verifier. -/
theorem batchSchnorrSmallOracle_indistinguishable (q L : ℕ → ℕ) (G : ℕ → Type)
    (g : ∀ n, G n) [∀ n, Fact (q n).Prime] [∀ n, AddCommGroup (G n)]
    [∀ n, Module (ZMod (q n)) (G n)] [∀ n, DecidableEq (G n)] [∀ n, NeZero (L n)]
    (hL : ∀ n, L n ≤ q n) (hLneg : Negligible fun n => (L n : ℝ≥0)⁻¹) :
    Game.Indistinguishable
      (fun (D : ℕ → List Bool → ProbOracleComp
          (fun _ : TaggedBatchQuery (fun k => SchnorrBatchQuery (q k) (G k)) => Bool) Bool) n =>
        OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle (taggedBatchOracle
          (Query := fun k => SchnorrBatchQuery (q k) (G k))
          (fun k req => Fin req.size → Fin (L k))
          (fun k req s => decide (batchVerifySchnorrSmall (g k) s req.entries))
          (fun k req => ∀ i, (req.entries i).valid (g k)) n)) (D n []))
      (fun D n => OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle
        (idealBatchOracle fun req : TaggedBatchQuery (fun k => SchnorrBatchQuery (q k) (G k)) =>
          ∀ i, (req.query.entries i).valid (g req.param))) (D n []))
      (fun D => ∃ Q : ℕ → ℕ,
        PolynomiallyBounded Q ∧ ∀ᶠ n in Filter.atTop, (D n []).IsQueryBounded (Q n)) :=
  (batchSchnorrSmallOracle_indistinguishableWithin q L G g hL).indistinguishable
    PolynomiallyBounded (fun _ h => h) (fun _ hQ => hLneg.polynomiallyBounded_mul hQ)

end Asymptotic

/-! ### Non-vacuity tightness witness -/

section NonVacuity

private theorem eval_batchCheckMul_singleton_ge_inv {L : ℕ} [NeZero L]
    (P : (Fin 1 → Fin L) → Prop) [DecidablePred P] (h0 : P (fun _ => 0)) :
    ((L : ℝ≥0∞)⁻¹) ≤ ((PMF.uniformOfFintype (Fin 1 → Fin L)).map fun s => decide (P s)) true := by
  rw [PMF.map_apply]
  refine le_trans ?_ (le_tsum _ (fun _ : Fin 1 => (0 : Fin L)))
  simp only [h0, decide_true, ↓reduceIte, PMF.uniformOfFintype_apply, Fintype.card_fun,
    Fintype.card_fin, pow_one, le_refl]

/-- **Tightness and non-trivial `L` lower bound for `batchVerifySchnorrSmall`:** for any parameter
`n`, modulus `q`, `L ≥ 1`, and nonzero generator `g n ≠ 0`, any adversary `A` outputting the forged
singleton entry `⟨0, g n, 0, 0⟩` passes at `s = fun _ => 0` and achieves false-accept probability
at least `(L n : ℝ≥0)⁻¹`, refuting `Game.SuccWithin` at any strictly smaller threshold `ε n r <
(L n : ℝ≥0)⁻¹`. -/
theorem inv_le_batchSchnorrSmallSoundness_succProbability (q L : ℕ → ℕ) (G : ℕ → Type*)
    (g : ∀ n, G n) [∀ n, AddCommGroup (G n)] [∀ n, Module (ZMod (q n)) (G n)]
    [∀ n, DecidableEq (G n)] [∀ n, NeZero (L n)] {Adversary : Type*}
    (batches : Adversary → ∀ k, ProbComp (Fin 1 → SchnorrEntry (q k) (G k)))
    (A : Adversary) {n : ℕ} (hA : batches A n = pure fun _ => ⟨0, g n, 0, 0⟩)
    (hg : g n ≠ 0) :
    (L n : ℝ≥0)⁻¹ ≤
      (batchSchnorrSmallSoundnessGame q L G g (fun _ => 1) batches A n).succProbability := by
  have hbad : ∃ i : Fin 1, ¬ (⟨0, g n, 0, 0⟩ : SchnorrEntry (q n) (G n)).valid (g n) :=
    ⟨0, by simp [SchnorrEntry.valid, hg.symm]⟩
  have heq : batchSchnorrSmallSoundnessGame q L G g (fun _ => 1) batches A n =
      (PMF.uniformOfFintype (Fin 1 → Fin (L n))).map fun s =>
        decide (batchVerifySchnorrSmall (g n) s
          (fun _ : Fin 1 => (⟨0, g n, 0, 0⟩ : SchnorrEntry (q n) (G n)))) := by
    simp only [batchSchnorrSmallSoundnessGame, hA, ProbComp.eval_pure, PMF.pure_bind]
    congr 1
    funext s
    simp [hbad]
  have hzero : batchVerifySchnorrSmall (g n) (fun _ : Fin 1 => (0 : Fin (L n)))
      (fun _ : Fin 1 => (⟨0, g n, 0, 0⟩ : SchnorrEntry (q n) (G n))) := by
    simp [batchVerifySchnorrSmall]
  have hge := eval_batchCheckMul_singleton_ge_inv
    (fun s : Fin 1 → Fin (L n) => batchVerifySchnorrSmall (g n) s
      (fun _ : Fin 1 => (⟨0, g n, 0, 0⟩ : SchnorrEntry (q n) (G n)))) hzero
  rw [← heq] at hge
  have hL0 : (L n : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne (L n))
  rw [← Game.coe_succProbability_ennreal, ← ENNReal.coe_natCast, ← ENNReal.coe_inv hL0,
    ENNReal.coe_le_coe] at hge
  exact hge

end NonVacuity

end Cslib.Crypto.Protocols.BatchVerify
