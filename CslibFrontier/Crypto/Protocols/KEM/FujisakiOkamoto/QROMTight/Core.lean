/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.KEM
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.Security
public import CslibFrontier.Crypto.Quantum.QROM.O2H
import CslibFrontier.Probability.PMF.SqrtExpect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions and Quantum-to-Game Bridges for FO-QROM Security

This module provides the foundational definitions and reusable probability/quantum bridges for
`CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.QROMTight`:

* Lifting `Cslib.Crypto.QROM.QuantumOracleAlg` executions to canonical Boolean `Game`s
  (`quantumRunGame`) and translating `O2HCore.o2h_semiclassical_standard` / `O2HCore.o2h_standard`
  into `Game.advantage` (`ℝ≥0`).
* The exact Pythagorean telescoping bound `semiClassicalFindProb_le_four_mul_extractProb`
  (`P_find ≤ 4 · q · extractProb`).
* The joint `(G, H, Decaps_≠c*)` QROM oracle interface (`FOQromQuery`, `FOQromResp`,
  `FOQromAdversary`), the real and hybrid FO-notbot oracles (`foRealOracle`, `foFbOracle`,
  `foCoupledOracle`, `foKeylessOracle`), canonical games (`foQromRealGame`, `foQromIdealGame`),
  and the keyless semi-classical find probability (`foQromKeylessFindProbAt`, `foQromFindProb`).
* Reusable finite-product measure-preserving swap and `√`-expectation averaging helpers.

## Main definitions

* `Cslib.Crypto.Protocols.FujisakiOkamoto.QROM.quantumRunGame`: Born-rule Boolean `Game` of a
  `QuantumOracleAlg`.
* `Cslib.Crypto.Protocols.FujisakiOkamoto.QROM.FOQromQuery`,
  `Cslib.Crypto.Protocols.FujisakiOkamoto.QROM.FOQromResp`,
  `Cslib.Crypto.Protocols.FujisakiOkamoto.QROM.FOQromAdversary`: joint `(G, H, Decaps)` QROM
  interface and query-bounded adversary structure.
* `Cslib.Crypto.Protocols.FujisakiOkamoto.QROM.foQromRealGame`,
  `Cslib.Crypto.Protocols.FujisakiOkamoto.QROM.foQromIdealGame`: real and ideal `FO-notbot` QROM
  IND-CCA experiments.
* `Cslib.Crypto.Protocols.FujisakiOkamoto.QROM.foQromKeylessFindProbAt`,
  `Cslib.Crypto.Protocols.FujisakiOkamoto.QROM.foQromFindProb`: keyless OW-CPA semi-classical
  detection probabilities.

## Main results

* `Cslib.Crypto.Protocols.FujisakiOkamoto.QROM.advantage_quantumGame_le_of_semiclassical_o2h`,
  `Cslib.Crypto.Protocols.FujisakiOkamoto.QROM.advantage_quantumGame_le_of_standard_o2h`:
  canonical `Game.advantage` lifts of semi-classical and standard O2H.
* `Cslib.Crypto.Protocols.FujisakiOkamoto.QROM.semiClassicalFindProb_le_four_mul_extractProb`:
  Pythagorean telescoping bound relating semi-classical detection to unpunctured extraction.
-/

public section

namespace Cslib.Crypto.Protocols.FujisakiOkamoto.QROM

open Finset Cslib.Quantum Cslib.Crypto Cslib.Crypto.QROM Cslib.Probability
open scoped BigOperators ENNReal NNReal

/-! ### Section 1: Lifting `QuantumOracleAlg` and `O2HCore` to Canonical `Game.advantage` -/

section QuantumGameBridge

variable {Ω Z ι V W α : Type*} [Fintype ι] [Fintype V] [Fintype W]

/-- Canonical Boolean security `Game` (`PMF Bool`) obtained by running a sequential unitary
quantum oracle algorithm `A` against `H`, measuring its final state in the computational basis via
`Cslib.Quantum.measure`, and testing membership in `acc`. Returns `PMF.pure false` when
`‖A.init‖ ≠ 1`. -/
@[expose] noncomputable def quantumRunGame [DecidableEq ι] [DecidableEq V] [DecidableEq W]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (acc : Finset (ι × V × W)) : Game :=
  if h : ‖A.init‖ = 1 then
    (Cslib.Quantum.measure (A.run step H) ((A.norm_run step H).trans h)).map
      (fun p => decide (p ∈ acc))
  else
    PMF.pure false

/-- For a unit initial state, the real-valued success probability of `quantumRunGame` equals
`measureProb (A.run step H) acc`. -/
theorem coe_succProbability_quantumRunGame [DecidableEq ι] [DecidableEq V] [DecidableEq W]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hinit : ‖A.init‖ = 1) (H : ι → α)
    (acc : Finset (ι × V × W)) :
    (Game.succProbability (quantumRunGame step A H acc) : ℝ) =
      measureProb (A.run step H) acc := by
  have hrun : ‖A.run step H‖ = 1 := (A.norm_run step H).trans hinit
  have hmap : (quantumRunGame step A H acc) true =
      (Cslib.Quantum.measure (A.run step H) hrun).toOuterMeasure (acc : Set (ι × V × W)) := by
    rw [quantumRunGame, dite_eq_left_of_eq_true (eq_true hinit), PMF.map_apply,
      PMF.toOuterMeasure_apply]
    refine tsum_congr fun p => ?_
    by_cases hp : p ∈ acc <;> simp [Set.indicator, hp]
  rw [Game.coe_succProbability, hmap, Cslib.Quantum.measure_toOuterMeasure_apply,
    ENNReal.toReal_ofReal (measureProb_nonneg _ _)]

/-- When `A` makes `0` oracle queries, `quantumRunGame` is independent of the oracle table. -/
theorem quantumRunGame_eq_of_queries_zero [DecidableEq ι] [DecidableEq V] [DecidableEq W]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hq : A.queries = 0) (G H : ι → α)
    (acc : Finset (ι × V × W)) :
    quantumRunGame step A G acc = quantumRunGame step A H acc := by
  simp only [quantumRunGame, QuantumOracleAlg.run, QuantumOracleAlg.runAt, hq, runValue]

/-- Real-valued success probability of a `μ`-averaged `quantumRunGame`. -/
theorem coe_succProbability_bind_quantumRunGame [Fintype Ω]
    [DecidableEq ι] [DecidableEq V] [DecidableEq W]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (μ : PMF Ω) (G : Ω → ι → α) (z : Ω → Z)
    (A : Z → QuantumOracleAlg ι V W) (acc : Z → Finset (ι × V × W))
    (hinit : ∀ ω ∈ μ.support, ‖(A (z ω)).init‖ = 1) :
    (Game.succProbability
      (μ.bind fun ω => quantumRunGame step (A (z ω)) (G ω) (acc (z ω))) : ℝ) =
      ∑ ω : Ω, (μ ω).toReal * measureProb ((A (z ω)).run step (G ω)) (acc (z ω)) := by
  rw [Game.coe_succProbability, Cslib.Probability.PMF.bind_apply_toReal]
  refine sum_congr rfl fun ω _ => ?_
  by_cases hmem : ω ∈ μ.support
  · rw [← Game.coe_succProbability, coe_succProbability_quantumRunGame _ _ (hinit ω hmem)]
  · have h0 : μ ω = 0 := by simpa [PMF.mem_support_iff] using hmem
    simp [h0]

/-- **Semi-classical O2H lifted to canonical `Game.advantage` (`ℝ≥0`)**:
reprogramming `H ω` to `G ω` on `S ω` changes the distinguishing advantage of `q`-query
sequential unitary algorithms by at most `2 * √(q * E_μ[P_find])`. -/
theorem advantage_quantumGame_le_of_semiclassical_o2h [Fintype Ω]
    [DecidableEq ι] [DecidableEq V] [DecidableEq W]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (μ : PMF Ω) (G H : Ω → ι → α) (S : Ω → Finset ι) (z : Ω → Z)
    (A : Z → QuantumOracleAlg ι V W) (acc : Z → Finset (ι × V × W)) (q : ℕ)
    (hq : ∀ ω ∈ μ.support, (A (z ω)).queries ≤ q)
    (hinit : ∀ ω ∈ μ.support, ‖(A (z ω)).init‖ = 1)
    (hagree : ∀ ω ∈ μ.support, ∀ i ∉ S ω, G ω i = H ω i) :
    (Game.advantage
      (μ.bind fun ω => quantumRunGame step (A (z ω)) (G ω) (acc (z ω)))
      (μ.bind fun ω => quantumRunGame step (A (z ω)) (H ω) (acc (z ω))) : ℝ) ≤
      2 * Real.sqrt ((q : ℝ) *
        ∑ ω : Ω, (μ ω).toReal * semiClassicalFindProb step (A (z ω)) (H ω) (S ω)) := by
  rw [Game.coe_advantage, coe_succProbability_bind_quantumRunGame step μ G z A acc hinit,
    coe_succProbability_bind_quantumRunGame step μ H z A acc hinit]
  exact o2h_semiclassical_standard step μ G H S z A acc q hq hinit hagree

/-- **Standard O2H lifted to canonical `Game.advantage` (`ℝ≥0`)**:
reprogramming `H ω` to `G ω` on `S ω` changes the distinguishing advantage of `q`-query
sequential unitary algorithms by at most `2 * q * √(E_μ[extractProb])`. -/
theorem advantage_quantumGame_le_of_standard_o2h [Fintype Ω]
    [DecidableEq ι] [DecidableEq V] [DecidableEq W]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (μ : PMF Ω) (G H : Ω → ι → α) (S : Ω → Finset ι) (z : Ω → Z)
    (A : Z → QuantumOracleAlg ι V W) (acc : Z → Finset (ι × V × W)) (q : ℕ)
    (hq : ∀ ω ∈ μ.support, (A (z ω)).queries ≤ q)
    (hinit : ∀ ω ∈ μ.support, ‖(A (z ω)).init‖ = 1)
    (hagree : ∀ ω ∈ μ.support, ∀ i ∉ S ω, G ω i = H ω i) :
    (Game.advantage
      (μ.bind fun ω => quantumRunGame step (A (z ω)) (G ω) (acc (z ω)))
      (μ.bind fun ω => quantumRunGame step (A (z ω)) (H ω) (acc (z ω))) : ℝ) ≤
      2 * (q : ℝ) *
        Real.sqrt (∑ ω : Ω, (μ ω).toReal * extractProb step (A (z ω)) (H ω) (S ω)) := by
  rw [Game.coe_advantage, coe_succProbability_bind_quantumRunGame step μ G z A acc hinit,
    coe_succProbability_bind_quantumRunGame step μ H z A acc hinit]
  exact o2h_standard step μ G H S z A acc q hq hinit hagree

/-- For a unit initial state, `semiClassicalFindProb` lies in `[0, 1]`. -/
theorem semiClassicalFindProb_le_one [DecidableEq ι]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hinit : ‖A.init‖ = 1) (H : ι → α) (S : Finset ι) :
    semiClassicalFindProb step A H S ≤ 1 := by
  rw [semiClassicalFindProb_eq_one_sub_norm_sq step A hinit H S]
  nlinarith [sq_nonneg ‖runPunctured step A H S A.queries‖]

/-- Coordinatewise orthogonality between `setQueryProj S u` and `complQueryProj S v`. -/
private theorem norm_sq_setQueryProj_add_complQueryProj_pair [DecidableEq ι]
    (S : Finset ι) (u v : ValueState ι V W) :
    ‖setQueryProj S u + complQueryProj S v‖ ^ 2 =
      ‖setQueryProj S u‖ ^ 2 + ‖complQueryProj S v‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, ← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : p.1 ∈ S <;> simp [setQueryProj_apply, complQueryProj_apply, hp]

/-- Exact Pythagorean telescoping identity for the punctured-vs-unpunctured state difference
`Δ_t = A.runAt step H t - runPunctured step A H S t`. -/
private theorem norm_sq_runAt_sub_runPunctured_add_sum [DecidableEq ι]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (S : Finset ι) (t : ℕ) :
    ‖A.runAt step H t - runPunctured step A H S t‖ ^ 2 +
      ∑ k ∈ range t, ‖setQueryProj S (A.runAt step H k - runPunctured step A H S k)‖ ^ 2 =
      ∑ k ∈ range t, ‖setQueryProj S (A.runAt step H k)‖ ^ 2 := by
  induction t with
  | zero => simp [QuantumOracleAlg.runAt, runValue, runPunctured]
  | succ t ih =>
    set ψ := A.runAt step H t
    set φ := runPunctured step A H S t
    have hsplit : ψ - complQueryProj S φ = setQueryProj S ψ + complQueryProj S (ψ - φ) := by
      rw [map_sub, ← add_sub_assoc, setQueryProj_add_complQueryProj]
    have hstep :
        ‖A.runAt step H (t + 1) - runPunctured step A H S (t + 1)‖ ^ 2 =
          ‖setQueryProj S ψ‖ ^ 2 + ‖complQueryProj S (ψ - φ)‖ ^ 2 := by
      change ‖A.unitary (t + 1) (valueOracle step H ψ) -
          A.unitary (t + 1) (valueOracle step H (complQueryProj S φ))‖ ^ 2 = _
      rw [← map_sub, LinearIsometry.norm_map, ← map_sub, LinearIsometryEquiv.norm_map, hsplit,
        norm_sq_setQueryProj_add_complQueryProj_pair]
    have hpyth := norm_sq_setQueryProj_add_complQueryProj S (ψ - φ)
    rw [sum_range_succ, sum_range_succ]
    linarith

/-- **Exact Pythagorean bound relating semi-classical detection to unpunctured extraction**:
`semiClassicalFindProb step A H S ≤ 4 * A.queries * extractProb step A H S`. -/
theorem semiClassicalFindProb_le_four_mul_extractProb [DecidableEq ι]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (S : Finset ι) :
    semiClassicalFindProb step A H S ≤
      4 * (A.queries : ℝ) * extractProb step A H S := by
  by_cases hq : A.queries = 0
  · simp [semiClassicalFindProb, extractProb, hq]
  · have hqne : (A.queries : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
    have htele := norm_sq_runAt_sub_runPunctured_add_sum step A H S A.queries
    have hdelta_le :
        ∑ k ∈ range A.queries,
            ‖setQueryProj S (A.runAt step H k - runPunctured step A H S k)‖ ^ 2 ≤
          ∑ k ∈ range A.queries, ‖setQueryProj S (A.runAt step H k)‖ ^ 2 := by
      linarith [sq_nonneg ‖A.runAt step H A.queries - runPunctured step A H S A.queries‖]
    have hterm (k : ℕ) :
        ‖setQueryProj S (runPunctured step A H S k)‖ ^ 2 ≤
          2 * ‖setQueryProj S (A.runAt step H k)‖ ^ 2 +
            2 * ‖setQueryProj S (A.runAt step H k - runPunctured step A H S k)‖ ^ 2 := by
      have heq : setQueryProj S (runPunctured step A H S k) =
          setQueryProj S (A.runAt step H k) -
            setQueryProj S (A.runAt step H k - runPunctured step A H S k) := by
        rw [map_sub]; abel
      have htri : ‖setQueryProj S (runPunctured step A H S k)‖ ≤
          ‖setQueryProj S (A.runAt step H k)‖ +
            ‖setQueryProj S (A.runAt step H k - runPunctured step A H S k)‖ := by
        rw [heq]; exact norm_sub_le _ _
      nlinarith [sq_nonneg (‖setQueryProj S (A.runAt step H k)‖ -
        ‖setQueryProj S (A.runAt step H k - runPunctured step A H S k)‖), norm_nonneg
        (setQueryProj S (runPunctured step A H S k))]
    have hsum :
        semiClassicalFindProb step A H S ≤
          4 * ∑ k ∈ range A.queries, ‖setQueryProj S (A.runAt step H k)‖ ^ 2 := by
      calc semiClassicalFindProb step A H S
          ≤ ∑ k ∈ range A.queries,
              (2 * ‖setQueryProj S (A.runAt step H k)‖ ^ 2 +
                2 * ‖setQueryProj S (A.runAt step H k - runPunctured step A H S k)‖ ^ 2) :=
            sum_le_sum fun k _ => hterm k
        _ = 2 * (∑ k ∈ range A.queries, ‖setQueryProj S (A.runAt step H k)‖ ^ 2) +
              2 * (∑ k ∈ range A.queries,
                ‖setQueryProj S (A.runAt step H k - runPunctured step A H S k)‖ ^ 2) := by
            rw [sum_add_distrib, ← mul_sum, ← mul_sum]
        _ ≤ 4 * ∑ k ∈ range A.queries, ‖setQueryProj S (A.runAt step H k)‖ ^ 2 := by linarith
    refine hsum.trans_eq ?_
    simp only [extractProb, hq, ↓reduceIte]
    field_simp [hqne]

end QuantumGameBridge

/-! ### Section 2: `FO-notbot` QROM Query Interface, Oracles, and Games -/

section FOQromDefs

/-- Joint query domain `(G, H, Decaps)` for the `FO-notbot` QROM IND-CCA experiment. -/
inductive FOQromQuery (M CT : Type*) where
  /-- Coherent query to the coin-derivation random oracle `G : M → R`. -/
  | hashG (m : M)
  /-- Coherent query to the key-derivation random oracle `H : M × CT → K`. -/
  | hashH (m : M) (c : CT)
  /-- Coherent query to the punctured decapsulation oracle `Decaps_≠c* : CT → Option K`. -/
  | decaps (c : CT)
  deriving DecidableEq

/-- Equivalence between `FOQromQuery M CT` and `M ⊕ (M × CT) ⊕ CT`. -/
@[expose] def foQromQueryEquiv (M CT : Type*) : FOQromQuery M CT ≃ M ⊕ (M × CT) ⊕ CT where
  toFun
    | .hashG m => Sum.inl m
    | .hashH m c => Sum.inr (Sum.inl (m, c))
    | .decaps c => Sum.inr (Sum.inr c)
  invFun
    | Sum.inl m => .hashG m
    | Sum.inr (Sum.inl (m, c)) => .hashH m c
    | Sum.inr (Sum.inr c) => .decaps c
  left_inv q := by cases q <;> rfl
  right_inv x := by rcases x with m | (⟨m, c⟩ | c) <;> rfl

instance {M CT : Type*} [Fintype M] [Fintype CT] : Fintype (FOQromQuery M CT) :=
  Fintype.ofEquiv _ (foQromQueryEquiv M CT).symm

/-- Joint response alphabet `(R, K, Option K)` for `FOQromQuery M CT`. -/
inductive FOQromResp (R K : Type*) where
  /-- Response from `G : M → R`. -/
  | respG (r : R)
  /-- Response from `H : M × CT → K`. -/
  | respH (k : K)
  /-- Response from punctured decapsulation (`none` at `c*`, `some k` otherwise). -/
  | respDecaps (ok : Option K)
  deriving DecidableEq

/-- Equivalence between `FOQromResp R K` and `R ⊕ K ⊕ Option K`. -/
@[expose] def foQromRespEquiv (R K : Type*) : FOQromResp R K ≃ R ⊕ K ⊕ Option K where
  toFun
    | .respG r => Sum.inl r
    | .respH k => Sum.inr (Sum.inl k)
    | .respDecaps ok => Sum.inr (Sum.inr ok)
  invFun
    | Sum.inl r => .respG r
    | Sum.inr (Sum.inl k) => .respH k
    | Sum.inr (Sum.inr ok) => .respDecaps ok
  left_inv r := by cases r <;> rfl
  right_inv x := by rcases x with r | (k | ok) <;> rfl

instance {R K : Type*} [Fintype R] [Fintype K] : Fintype (FOQromResp R K) :=
  Fintype.ofEquiv _ (foQromRespEquiv R K).symm

/-- A query-bounded sequential unitary QROM adversary for `FO-notbot` IND-CCA, indexed by the
classical KEM challenge `⟨pk, c*, k*⟩`. -/
structure FOQromAdversary (PK M CT V W K : Type)
    [Fintype M] [Fintype CT] [Fintype V] [Fintype W] where
  /-- Sequential unitary quantum oracle algorithm for each challenge `⟨pk, c*, k*⟩`. -/
  alg : KEM.Challenge PK CT K → QuantumOracleAlg (FOQromQuery M CT) V W
  /-- Computational-basis acceptance event for each challenge `⟨pk, c*, k*⟩`. -/
  acc : KEM.Challenge PK CT K → Finset (FOQromQuery M CT × V × W)
  /-- Uniform query budget `q` across all challenges. -/
  queryBound : ℕ
  /-- Every branch makes at most `queryBound` queries. -/
  queries_le : ∀ ch, (alg ch).queries ≤ queryBound
  /-- Every branch starts from a unit-norm quantum state. -/
  norm_init : ∀ ch, ‖(alg ch).init‖ = 1

variable {PK SK M R CT K V W : Type}

/-- Real punctured `FO-notbot` oracle: answers `G`, `H`, and decapsulation (`none` at `cStar`,
`some (S.decapsNotBot G H dk c)` otherwise). -/
@[expose] def foRealOracle [DecidableEq CT] (S : Scheme PK SK M R CT K) (dk : ImplicitSK PK SK M)
    (cStar : CT) (G : M → R) (H : M × CT → K) : FOQromQuery M CT → FOQromResp R K
  | .hashG m => .respG (G m)
  | .hashH m c => .respH (H (m, c))
  | .decaps c =>
      if c = cStar then .respDecaps none else .respDecaps (some (S.decapsNotBot G H dk c))

/-- Hybrid 1 (`O_fb`) oracle: replaces implicit-rejection keys `H(dk.fallback, c)` on rejected
ciphertexts `c ≠ cStar` with an independent ciphertext-indexed key table `Hq : CT → K`. -/
@[expose] def foFbOracle [DecidableEq CT] (S : Scheme PK SK M R CT K) (pk : PK) (sk : SK)
    (cStar : CT) (G : M → R) (H : M × CT → K) (Hq : CT → K) :
    FOQromQuery M CT → FOQromResp R K
  | .hashG m => .respG (G m)
  | .hashH m c => .respH (H (m, c))
  | .decaps c =>
      if c = cStar then .respDecaps none
      else match decT S.pke G pk sk c with
        | some m' => .respDecaps (some (H (m', c)))
        | none => .respDecaps (some (Hq c))

/-- Hybrid 2 (`O_coupled`) oracle: answers all `c ≠ cStar` decapsulation queries directly from
`Hq c` and couples `H(m, c)` to `Hq c` whenever `c ≠ cStar`, `Enc(pk, m; G(m)) = c`, and
`Dec(sk, c) = some m`. -/
@[expose] def foCoupledOracle [DecidableEq M] [DecidableEq CT] (S : Scheme PK SK M R CT K)
    (pk : PK) (sk : SK) (cStar : CT) (G : M → R) (H : M × CT → K) (Hq : CT → K) :
    FOQromQuery M CT → FOQromResp R K
  | .hashG m => .respG (G m)
  | .hashH m c =>
      if c ≠ cStar ∧ S.pke.encDet pk m (G m) = c ∧ S.pke.dec sk c = some m then .respH (Hq c)
      else .respH (H (m, c))
  | .decaps c =>
      if c = cStar then .respDecaps none else .respDecaps (some (Hq c))

/-- Hybrid 3 (`O_keyless`) oracle: completely independent of `sk` and `fallback`; answers all
`c ≠ cStar` decapsulation queries from `Hq c` and couples `H(m, c)` to `Hq c` whenever
`c ≠ cStar` and `Enc(pk, m; G(m)) = c`. -/
@[expose] def foKeylessOracle [DecidableEq CT] (S : Scheme PK SK M R CT K) (pk : PK) (cStar : CT)
    (G : M → R) (H : M × CT → K) (Hq : CT → K) : FOQromQuery M CT → FOQromResp R K
  | .hashG m => .respG (G m)
  | .hashH m c =>
      if c ≠ cStar ∧ S.pke.encDet pk m (G m) = c then .respH (Hq c)
      else .respH (H (m, c))
  | .decaps c =>
      if c = cStar then .respDecaps none else .respDecaps (some (Hq c))

/-- Target query set `S_target(m*) = {hashG m*} ∪ {hashH m* c | c : CT}` used by semi-classical
O2H to reprogram both `G(m*)` and `H(m*, c*)` simultaneously. -/
@[expose] def foTargetSet [Fintype M] [Fintype CT] [DecidableEq M] (mStar : M) :
    Finset (FOQromQuery M CT) :=
  univ.filter fun q =>
    (match q with
      | .hashG m => decide (m = mStar)
      | .hashH m _ => decide (m = mStar)
      | .decaps _ => false) = true

/-- Membership characterization for `foTargetSet`. -/
@[simp] theorem mem_foTargetSet_hashG [Fintype M] [Fintype CT] [DecidableEq M] (mStar m : M) :
    (FOQromQuery.hashG m : FOQromQuery M CT) ∈ foTargetSet mStar ↔ m = mStar := by
  simp [foTargetSet]

/-- Membership characterization for `foTargetSet` on `hashH`. -/
@[simp] theorem mem_foTargetSet_hashH [Fintype M] [Fintype CT] [DecidableEq M]
    (mStar m : M) (c : CT) :
    FOQromQuery.hashH m c ∈ foTargetSet mStar ↔ m = mStar := by
  simp [foTargetSet]

/-- Membership characterization for `foTargetSet` on `decaps`. -/
@[simp] theorem notMem_foTargetSet_decaps [Fintype M] [Fintype CT] [DecidableEq M]
    (mStar : M) (c : CT) :
    FOQromQuery.decaps c ∉ foTargetSet mStar := by
  simp [foTargetSet]

variable [Fintype M] [Fintype CT] [Fintype V] [Fintype W]

/-- Real-key (`b = false`) or random-key (`b = true`) `FO-notbot` QROM IND-CCA experiment as a
canonical `Game := PMF Bool`. -/
@[expose] noncomputable def foQromGame [DecidableEq M] [DecidableEq CT] [DecidableEq V]
    [DecidableEq W] [Finite R] [Finite K] (S : Scheme PK SK M R CT K)
    (step : FOQromResp R K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary PK M CT V W K) (b : Bool) : Game :=
  (ProbComp.eval S.keyGenNotBot).bind fun ⟨pk, dk⟩ =>
    S.coinTable.bind fun G =>
      (S.keyTable (M × CT)).bind fun H =>
        (ProbComp.eval S.sampleMsg).bind fun mStar =>
          (ProbComp.eval S.sampleKey).bind fun kRand =>
            let cStar := encT S.pke G pk mStar
            let kStar := if b then kRand else H (mStar, cStar)
            let ch : KEM.Challenge PK CT K := ⟨pk, cStar, kStar⟩
            quantumRunGame step (A.alg ch) (foRealOracle S dk cStar G H) (A.acc ch)

/-- Real `FO-notbot` QROM IND-CCA experiment (`k* = H(m*, c*)`). -/
@[expose] noncomputable def foQromRealGame [DecidableEq M] [DecidableEq CT] [DecidableEq V]
    [DecidableEq W] [Finite R] [Finite K] (S : Scheme PK SK M R CT K)
    (step : FOQromResp R K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary PK M CT V W K) : Game :=
  foQromGame S step A false

/-- Ideal `FO-notbot` QROM IND-CCA experiment (`k* ← S.sampleKey` independent of `H`). -/
@[expose] noncomputable def foQromIdealGame [DecidableEq M] [DecidableEq CT] [DecidableEq V]
    [DecidableEq W] [Finite R] [Finite K] (S : Scheme PK SK M R CT K)
    (step : FOQromResp R K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary PK M CT V W K) : Game :=
  foQromGame S step A true

/-- Pointwise keyless semi-classical detection probability `P_find(pk, mTarget, cStar)` averaged
over independent `(G, H, Hq, kRand)`. -/
@[expose] noncomputable def foQromKeylessFindProbAt [DecidableEq M] [DecidableEq CT]
    [Fintype R] [Fintype K] (S : Scheme PK SK M R CT K)
    (step : FOQromResp R K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary PK M CT V W K) (pk : PK) (mTarget : M) (cStar : CT) : ℝ :=
  ∑ G : M → R, (S.coinTable G).toReal *
    ∑ H : M × CT → K, (S.keyTable (M × CT) H).toReal *
      ∑ Hq : CT → K, (S.keyTable CT Hq).toReal *
        ∑ kRand : K, (ProbComp.eval S.sampleKey kRand).toReal *
          semiClassicalFindProb step (A.alg ⟨pk, cStar, kRand⟩)
            (foKeylessOracle S pk cStar G H Hq) (foTargetSet mTarget)

/-- Keyless OW-CPA semi-classical detection probability `E[P_find]` for `FO-notbot`: samples
`(pk, _) ← S.pke.keyGen`, `m* ← S.sampleMsg`, and fresh encryption coins `r* ← S.pke.sampleCoins`,
and evaluates `foQromKeylessFindProbAt` on `(pk, m*, Enc(pk, m*; r*))`. -/
@[expose] noncomputable def foQromFindProb [DecidableEq M] [DecidableEq CT]
    [Fintype PK] [Fintype SK] [Fintype R] [Fintype K] (S : Scheme PK SK M R CT K)
    (step : FOQromResp R K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary PK M CT V W K) : ℝ :=
  ∑ keys : PK × SK, (ProbComp.eval S.pke.keyGen keys).toReal *
    ∑ mStar : M, (ProbComp.eval S.sampleMsg mStar).toReal *
      ∑ rStar : R, (ProbComp.eval S.pke.sampleCoins rStar).toReal *
        foQromKeylessFindProbAt S step A keys.1 mStar (S.pke.encDet keys.1 mStar rStar)

/-- Helper: a `PMF`-weighted average of values bounded above by `B` is at most `B`. -/
theorem sum_pmf_mul_le_const {α : Type*} [Fintype α] (μ : PMF α) {f : α → ℝ} {B : ℝ}
    (hf : ∀ a, f a ≤ B) :
    ∑ a : α, (μ a).toReal * f a ≤ B :=
  calc ∑ a : α, (μ a).toReal * f a
      ≤ ∑ a : α, (μ a).toReal * B :=
        sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hf a) ENNReal.toReal_nonneg
    _ = B := by rw [← sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]

/-- `foQromKeylessFindProbAt` is always nonnegative. -/
theorem foQromKeylessFindProbAt_nonneg [DecidableEq M] [DecidableEq CT]
    [Fintype R] [Fintype K] (S : Scheme PK SK M R CT K)
    (step : FOQromResp R K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary PK M CT V W K) (pk : PK) (mTarget : M) (cStar : CT) :
    0 ≤ foQromKeylessFindProbAt S step A pk mTarget cStar :=
  sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg <|
    sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg <|
      sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg <|
        sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (semiClassicalFindProb_nonneg ..)

/-- `foQromKeylessFindProbAt` is always at most `1`. -/
theorem foQromKeylessFindProbAt_le_one [DecidableEq M] [DecidableEq CT]
    [Fintype R] [Fintype K] (S : Scheme PK SK M R CT K)
    (step : FOQromResp R K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary PK M CT V W K) (pk : PK) (mTarget : M) (cStar : CT) :
    foQromKeylessFindProbAt S step A pk mTarget cStar ≤ 1 :=
  sum_pmf_mul_le_const S.coinTable fun _ =>
    sum_pmf_mul_le_const (S.keyTable (M × CT)) fun _ =>
      sum_pmf_mul_le_const (S.keyTable CT) fun _ =>
        sum_pmf_mul_le_const (ProbComp.eval S.sampleKey) fun _ =>
          semiClassicalFindProb_le_one _ _ (A.norm_init _) _ _

/-- `foQromFindProb` is always nonnegative. -/
theorem foQromFindProb_nonneg [DecidableEq M] [DecidableEq CT]
    [Fintype PK] [Fintype SK] [Fintype R] [Fintype K] (S : Scheme PK SK M R CT K)
    (step : FOQromResp R K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary PK M CT V W K) :
    0 ≤ foQromFindProb S step A :=
  sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg <|
    sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg <|
      sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg
        (foQromKeylessFindProbAt_nonneg ..)

/-- Lift a pointwise `Game.advantage ≤ 2 * √(q * f a)` bound through a finite `PMF.bind` via
Jensen's inequality (`tsum_mul_sqrt_le_sqrt_tsum`). -/
theorem advantage_bind_le_two_sqrt {α : Type*} [Fintype α] (μ : PMF α)
    (g₁ g₂ : α → Game) (f : α → ℝ) (q : ℕ)
    (hf0 : ∀ a, 0 ≤ f a) (hf1 : ∀ a, f a ≤ 1)
    (hpt : ∀ a, (Game.advantage (g₁ a) (g₂ a) : ℝ) ≤ 2 * Real.sqrt ((q : ℝ) * f a)) :
    (Game.advantage (μ.bind g₁) (μ.bind g₂) : ℝ) ≤
      2 * Real.sqrt ((q : ℝ) * ∑ a : α, (μ a).toReal * f a) := by
  have havg : (Game.advantage (μ.bind g₁) (μ.bind g₂) : ℝ) ≤
      ∑ a : α, (μ a).toReal * (2 * Real.sqrt ((q : ℝ) * f a)) := by
    rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability,
      Cslib.Probability.PMF.bind_apply_toReal, Cslib.Probability.PMF.bind_apply_toReal,
      ← sum_sub_distrib]
    calc |∑ a : α, ((μ a).toReal * (g₁ a true).toReal - (μ a).toReal * (g₂ a true).toReal)|
        ≤ ∑ a : α, |(μ a).toReal * (g₁ a true).toReal - (μ a).toReal * (g₂ a true).toReal| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : α, (μ a).toReal * (2 * Real.sqrt ((q : ℝ) * f a)) := by
          refine sum_le_sum fun a _ => ?_
          rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
          refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          simpa only [Game.coe_advantage, Game.coe_succProbability] using hpt a
  have hj := Cslib.Probability.PMF.tsum_mul_sqrt_le_sqrt_tsum μ (f := fun a => (q : ℝ) * f a)
    (q : ℝ) (fun a => mul_nonneg (Nat.cast_nonneg q) (hf0 a))
    (fun a => mul_le_of_le_one_right (Nat.cast_nonneg q) (hf1 a))
  rw [tsum_fintype, tsum_fintype] at hj
  calc (Game.advantage (μ.bind g₁) (μ.bind g₂) : ℝ)
      ≤ 2 * ∑ a : α, (μ a).toReal * Real.sqrt ((q : ℝ) * f a) :=
        havg.trans_eq (by rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring)
    _ ≤ 2 * Real.sqrt (∑ a : α, (μ a).toReal * ((q : ℝ) * f a)) := by gcongr
    _ = 2 * Real.sqrt ((q : ℝ) * ∑ a : α, (μ a).toReal * f a) := by
        congr 2; rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring

end FOQromDefs

/-! ### Section 3: Measure-Preserving Finite-Product Table Swaps -/

section TableSwaps

variable {PK SK M R CT K : Type}

/-- Swap `H (mOf c, c)` with `Hq c` for every `c` satisfying `pred c`. -/
@[expose] def swapKeyTables [DecidableEq M] (pred : CT → Bool) (mOf : CT → M)
    (p : (M × CT → K) × (CT → K)) : (M × CT → K) × (CT → K) :=
  (fun mc => if pred mc.2 ∧ mc.1 = mOf mc.2 then p.2 mc.2 else p.1 mc,
   fun c => if pred c then p.1 (mOf c, c) else p.2 c)

/-- `swapKeyTables` is an involution on `(M × CT → K) × (CT → K)`. -/
theorem swapKeyTables_involutive [DecidableEq M] (pred : CT → Bool) (mOf : CT → M) :
    Function.Involutive (swapKeyTables (K := K) pred mOf) := by
  rintro ⟨H, Hq⟩
  refine Prod.ext (funext fun ⟨m, c⟩ => ?_) (funext fun c => ?_)
  · dsimp only [swapKeyTables]
    by_cases hp : pred c = true <;> by_cases hm : m = mOf c <;> simp [hp, hm]
  · dsimp only [swapKeyTables]
    by_cases hp : pred c = true <;> simp [hp]

private theorem keyTable_swap_mass [Fintype M] [Fintype CT] [DecidableEq M] [Finite K]
    (d : PMF K) (pred : CT → Bool) (mOf : CT → M) (p : (M × CT → K) × (CT → K)) :
    (PMF.pi (fun _ : M × CT => d) (swapKeyTables pred mOf p).1) *
      (PMF.pi (fun _ : CT => d) (swapKeyTables pred mOf p).2) =
      (PMF.pi (fun _ : M × CT => d) p.1) * (PMF.pi (fun _ : CT => d) p.2) := by
  simp only [Cslib.Probability.PMF.pi_apply]
  rw [Fintype.prod_prod_type, Fintype.prod_prod_type, Finset.prod_comm,
    Finset.prod_comm (f := fun m c => d (p.1 (m, c))), ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun c _ => ?_
  by_cases hp : pred c = true
  · rw [← Finset.mul_prod_erase univ (fun m => d ((swapKeyTables pred mOf p).1 (m, c)))
      (mem_univ (mOf c)),
      ← Finset.mul_prod_erase univ (fun m => d (p.1 (m, c))) (mem_univ (mOf c))]
    have hrest :
        ∏ m ∈ univ.erase (mOf c), d ((swapKeyTables pred mOf p).1 (m, c)) =
          ∏ m ∈ univ.erase (mOf c), d (p.1 (m, c)) :=
      Finset.prod_congr rfl fun m hm => by simp [swapKeyTables, hp, (mem_erase.mp hm).1]
    rw [hrest]
    simp only [swapKeyTables, hp, true_and, ↓reduceIte]
    ring
  · simp [swapKeyTables, hp]

/-- Measure-preserving table swap between `H : M × CT → K` and `Hq : CT → K`. -/
theorem bind_keyTable_swap {γ : Type} [Fintype M] [Fintype CT] [DecidableEq M] [Finite K]
    (S : Scheme PK SK M R CT K) (pred : CT → Bool) (mOf : CT → M)
    (F : (M × CT → K) → (CT → K) → PMF γ) :
    (S.keyTable (M × CT)).bind (fun H => (S.keyTable CT).bind fun Hq => F H Hq) =
      (S.keyTable (M × CT)).bind fun H => (S.keyTable CT).bind fun Hq =>
        let p := swapKeyTables pred mOf (H, Hq)
        F p.1 p.2 := by
  classical
  have : Fintype K := Fintype.ofFinite K
  let e := Function.Involutive.toPerm _ (swapKeyTables_involutive (K := K) pred mOf)
  ext y
  simp only [PMF.bind_apply, tsum_fintype]
  simp_rw [Finset.mul_sum]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  conv_lhs => rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hmass := keyTable_swap_mass (ProbComp.eval S.sampleKey) pred mOf p
  simp only [Scheme.keyTable, e, Function.Involutive.coe_toPerm] at hmass ⊢
  rw [← mul_assoc, ← mul_assoc, hmass]

/-- Single-point involutive swap between `f : X → α` drawn from `PMF.pi (fun _ => d)` and an
independent draw `v ← d`. -/
theorem bind_pi_const_update_swap {X α γ : Type} [Fintype X] [DecidableEq X] [Finite α]
    (d : PMF α) (x₀ : X) (F : (X → α) → α → PMF γ) :
    (PMF.pi (fun _ : X => d)).bind (fun f => d.bind fun v => F f v) =
      (PMF.pi (fun _ : X => d)).bind fun f => d.bind fun v =>
        F (Function.update f x₀ v) (f x₀) := by
  have : Fintype α := Fintype.ofFinite α
  let swap : (X → α) × α → (X → α) × α := fun p => (Function.update p.1 x₀ p.2, p.1 x₀)
  have hinv : Function.Involutive swap := fun ⟨f, v⟩ => by
    refine Prod.ext (funext fun x => ?_) (by simp [swap])
    by_cases hx : x = x₀ <;> simp [swap, hx]
  ext y
  simp only [PMF.bind_apply, tsum_fintype]
  simp_rw [Finset.mul_sum]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  conv_lhs => rw [← Equiv.sum_comp hinv.toPerm]
  refine Finset.sum_congr rfl fun ⟨f, v⟩ _ => ?_
  have hmass :
      PMF.pi (fun _ : X => d) (Function.update f x₀ v) * d (f x₀) =
        PMF.pi (fun _ : X => d) f * d v := by
    simp only [Cslib.Probability.PMF.pi_apply]
    rw [← Finset.mul_prod_erase univ (fun x => d (Function.update f x₀ v x)) (mem_univ x₀),
      ← Finset.mul_prod_erase univ (fun x => d (f x)) (mem_univ x₀)]
    have hrest : ∏ x ∈ univ.erase x₀, d (Function.update f x₀ v x) =
        ∏ x ∈ univ.erase x₀, d (f x) :=
      Finset.prod_congr rfl fun x hx => by simp [(mem_erase.mp hx).1]
    simp only [Function.update_self, hrest]
    ring
  simp only [Function.Involutive.coe_toPerm, swap, ← mul_assoc, hmass]

/-- Single-point resampling of `G : M → R` at `m₀` from `S.coinTable`. -/
theorem bind_coinTable_update {γ : Type} [Fintype M] [DecidableEq M] [Finite R]
    (S : Scheme PK SK M R CT K) (m₀ : M) (F : (M → R) → R → PMF γ) :
    S.coinTable.bind (fun G => F G (G m₀)) =
      (ProbComp.eval S.pke.sampleCoins).bind fun r₀ =>
        S.coinTable.bind fun G => F (Function.update G m₀ r₀) r₀ := by
  have h := bind_pi_const_update_swap (ProbComp.eval S.pke.sampleCoins) m₀
    (fun G _ => F G (G m₀))
  simp only [PMF.bind_const, Function.update_self] at h
  rw [PMF.bind_comm]
  exact h

end TableSwaps

end Cslib.Crypto.Protocols.FujisakiOkamoto.QROM
