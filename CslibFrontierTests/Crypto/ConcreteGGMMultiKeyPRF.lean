/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Computational.GGM.Concrete
public import CslibFrontier.Crypto.Computational.PseudorandomFunction.MultiKeyConcrete
public import CslibFrontier.Crypto.Computational.PseudorandomFunction.MultiKey
public import CslibFrontier.Crypto.Computational.PseudorandomFunction
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial
public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
public import Cslib.Foundations.Data.Nat.PolynomialBound
public import Mathlib.Basic.NNReal.Defs
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.PPT

/-!
# Checked tests for concrete `(t, q, ε)` GGM and multi-key PRF security

Exercises:
* concrete `128`-bit (`n = 128`) instantiations of `GGM.advantage_le_of_reduction_four_mul`,
  `GGM.advantage_le_doubleHybrid_of_prgWithinTimeUpTo`, and
  `indistinguishableWithin_multiKey_withinQueries`;
* exact `n = 0`, `q = 0`, and `t = 0` zero-advantage boundaries;
* non-vacuity checks showing that constant-zero generators and constant-zero PRF families achieve
  concrete distinguishing advantage `1 - 2 ^ (-n)` (`1 / 2` at `n = 1`) with `1` query;
* asymptotic recovery of `PseudorandomGenerator.ggm_of_concrete` and
  `multiKey_constantCount_of_concrete`.
-/

public section

namespace Cslib.Tests.ConcreteGGMMultiKeyPRF

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Boundary cases (`n = 0`, `q = 0`, `t = 0`) -/

/-- At width `n = 0`, GGM advantage is identically zero for every generator and adversary. -/
theorem test_ggm_zero_width (generator : List Bool → List Bool)
    (adversary : OracleDistinguisher) :
    Game.advantage (ProbComp.eval (prfRealGame id (GGM.eval generator) adversary 0))
      (ProbComp.eval (prfIdealGame id id adversary 0)) = 0 :=
  GGM.advantage_eq_zero_of_zero_width generator adversary

/-- A `0`-query adversary has identically zero GGM advantage at any width (including `n = 128`). -/
theorem test_ggm_zero_queries (generator : List Bool → List Bool)
    (adversary : OracleDistinguisher) (hq : (adversary 128 []).IsQueryBounded 0) :
    Game.advantage (ProbComp.eval (prfRealGame id (GGM.eval generator) adversary 128))
      (ProbComp.eval (prfIdealGame id id adversary 128)) = 0 :=
  GGM.advantage_eq_zero_of_zero_queries generator adversary 128 hq

/-- With `t = 0` keys, multi-key PRF advantage is identically zero. -/
theorem test_multiKey_zero_keys
    {family : List Bool → List Bool → List Bool}
    (hlength : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (adversary : MultiKeyDistinguisher 0) :
    Game.advantage (ProbComp.eval (prfMultiRealGame family 0 adversary 128))
      (ProbComp.eval (prfMultiIdealGame 0 adversary 128)) = 0 :=
  advantage_prfMultiRealGame_zero_keys hlength 128 adversary

/-- `prfMultiReduction` preserves a `64`-query budget `1:1` across every key index `j`. -/
theorem test_multiKey_query_preservation
    (family : List Bool → List Bool → List Bool) (j : ℕ)
    (adversary : MultiKeyDistinguisher 4) (hq : (adversary 128 []).IsQueryBounded 64) :
    (prfMultiReduction family 4 j adversary 128 []).IsQueryBounded 64 :=
  isQueryBounded_prfMultiReduction family 4 j 128 64 adversary hq

/-! ### 2. Concrete `128`-bit parameter instantiations (`n = 128`, `q = 64`, `t = 4`) -/

/-- Example `128`-bit concrete PRG security loss (`t * 2 ^ (-n)`): instantiating
`GGM.advantage_le_doubleHybrid_of_prgWithinTimeUpTo` at `n = 128`, `q = 64` produces explicit
loss `(8192 : ℝ≥0) * (t_red * 2 ^ (-128))`. -/
theorem test_ggm_128bit_doubleHybrid
    {generator : List Bool → List Bool}
    (hpoly : ComputableInPolyTime generator encBits encBits)
    (hPRG : Game.IndistinguishableWithin
      (fun a n => ProbComp.eval (prgRealGame generator a n))
      (fun a n => ProbComp.eval (prgIdealGame (fun m => 2 * m) a n))
      (Game.WithinTimeUpTo encBool (fun m => 2 * m))
      (fun n t => (t : ℝ≥0) * ((2 : ℝ≥0) ^ n)⁻¹))
    {adversary : OracleDistinguisher} (hadversary : IsOraclePPT encBool adversary)
    (hq : (adversary 128 []).IsQueryBounded 64) :
    ∃ t_red : ℕ,
      Game.advantage (ProbComp.eval (prfRealGame id (GGM.eval generator) adversary 128))
        (ProbComp.eval (prfIdealGame id id adversary 128)) ≤
        (8192 : ℝ≥0) * ((t_red : ℝ≥0) * ((2 : ℝ≥0) ^ 128)⁻¹) := by
  obtain ⟨t_red, hadv⟩ := GGM.advantage_le_doubleHybrid_of_prgWithinTimeUpTo
    hpoly (fun _ => le_rfl) hPRG hadversary 128 64 hq
  refine ⟨t_red, hadv.trans_eq ?_⟩
  norm_num

/-- Instantiating `GGM.advantage_le_of_reduction_four_mul` at `n = 128` and `q = 64` gives an
explicit factor `32768 = 4 * 128 * 64`. -/
theorem test_ggm_128bit_four_mul
    (generator : List Bool → List Bool) (adversary : OracleDistinguisher)
    (hq : (adversary 128 []).IsQueryBounded 64) {ε : ℝ≥0}
    (hred : Game.advantage
      (ProbComp.eval ((generator <$> BitString.sampleList 128) >>=
        GGM.reduction generator adversary (fun _ => 64) 128))
      (ProbComp.eval (BitString.sampleList (2 * 128) >>=
        GGM.reduction generator adversary (fun _ => 64) 128)) ≤ ε) :
    Game.advantage (ProbComp.eval (prfRealGame id (GGM.eval generator) adversary 128))
      (ProbComp.eval (prfIdealGame id id adversary 128)) ≤ (32768 : ℝ≥0) * ε := by
  have h := GGM.advantage_le_of_reduction_four_mul generator adversary (fun _ => 64) 128
    (by decide) (by decide) hq hred
  refine h.trans_eq ?_
  norm_num

/-- Instantiating `indistinguishableWithin_multiKey_withinQueries` for `t = 4` keys and `q = 64`
queries at `n = 128` under `q * 2 ^ (-n)` base error gives `256 * 2 ^ (-128)`. -/
theorem test_multiKey_128bit_withinQueries
    {family : List Bool → List Bool → List Bool}
    (hlength : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (hPRF : Game.IndistinguishableWithin
      (fun a n => ProbComp.eval (prfRealGame id family a n))
      (fun a n => ProbComp.eval (prfIdealGame id id a n))
      Game.WithinQueries (fun n q => (q : ℝ≥0) * ((2 : ℝ≥0) ^ n)⁻¹))
    (adversary : MultiKeyDistinguisher 4) (hq : (adversary 128 []).IsQueryBounded 64) :
    Game.advantage (ProbComp.eval (prfMultiRealGame family 4 adversary 128))
      (ProbComp.eval (prfMultiIdealGame 4 adversary 128)) ≤
      (256 : ℝ≥0) * ((2 : ℝ≥0) ^ 128)⁻¹ := by
  have h := indistinguishableWithin_multiKey_withinQueries hlength 4 hPRF 128 64 adversary hq
  refine h.trans_eq ?_
  norm_num

/-- Instantiating `advantage_le_multiKey_of_withinTimeAndQueries` at
`t = 3`, `n = 128`, `q = 64`. -/
theorem test_multiKey_128bit_withinTimeAndQueries
    {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun pair => family pair.1 pair.2)
      (encProd encBits encBits) encBits)
    (hlength : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (hPRF : Game.IndistinguishableWithin
      (fun a n => ProbComp.eval (prfRealGame id family a n))
      (fun a n => ProbComp.eval (prfIdealGame id id a n))
      (Game.WithinTimeAndQueries encBool)
      (fun n r => ((r.1 + r.2 : ℕ) : ℝ≥0) * ((2 : ℝ≥0) ^ n)⁻¹))
    (adversary : MultiKeyDistinguisher 3) (hadversary : IsOraclePPT encBool adversary)
    (hq : (adversary 128 []).IsQueryBounded 64) :
    ∃ T_red : ℕ → ℕ → ℕ,
      PolyBounded (fun p : ℕ × ℕ => p.1 + p.2) (Function.uncurry T_red) ∧
      Game.advantage (ProbComp.eval (prfMultiRealGame family 3 adversary 128))
        (ProbComp.eval (prfMultiIdealGame 3 adversary 128)) ≤
        (3 : ℝ≥0) * (((T_red 128 0 + 64 : ℕ) : ℝ≥0) * ((2 : ℝ≥0) ^ 128)⁻¹) := by
  obtain ⟨T_red, hpb, hadv⟩ :=
    advantage_le_multiKey_of_withinTimeAndQueries hpoly hlength 3 hPRF hadversary
  exact ⟨T_red, hpb, hadv 128 64 hq⟩

/-! ### 3. Non-vacuity: broken zero generators and PRF families are distinguishable -/

/-- A trivial all-zero generator doubling the seed length. -/
def constZeroGen (seed : List Bool) : List Bool :=
  List.replicate (2 * seed.length) false

/-- One-query distinguisher checking whether the all-zeros query maps to all-zeros. -/
def zeroQueryTester : OracleDistinguisher := fun n _ => do
  let reply ← ProbOracleComp.query ((), List.replicate n false)
  pure (decide (reply = List.replicate n false))

private theorem prfReal_constZeroGen_true (n : ℕ) :
    ProbComp.eval (prfRealGame id (GGM.eval constZeroGen) zeroQueryTester n) true = 1 := by
  have heval1 : ∀ (m : ℕ) (seed : List Bool),
      GGM.eval constZeroGen seed (List.replicate (m + 1) false) =
        List.replicate seed.length false := by
    intro m
    induction m with
    | zero =>
      intro seed
      rw [List.replicate_succ, GGM.eval_cons]
      simp [GGM.eval, GGM.child, GGM.selectChild, constZeroGen, List.take_replicate,
        Nat.min_eq_left (by omega : seed.length ≤ 2 * seed.length)]
    | succ m ih =>
      intro seed
      rw [List.replicate_succ, GGM.eval_cons, ih]
      simp [GGM.child, GGM.selectChild, constZeroGen, List.take_replicate,
        Nat.min_eq_left (by omega : seed.length ≤ 2 * seed.length)]
  simp only [prfRealGame, zeroQueryTester, ProbOracleComp.run_bind, ProbOracleComp.run_query,
    ProbOracleComp.run_pure, pure_bind, prfOracle, List.length_replicate, ↓reduceIte, id_eq]
  simp_rw [ProbComp.eval_bind, BitString.eval_sampleList, ProbComp.eval_pure]
  rw [_root_.PMF.bind_apply]
  have hterm : ∀ key : List Bool, (BitString.uniformList n) key *
      _root_.PMF.pure (decide (GGM.eval constZeroGen key (List.replicate n false) =
        List.replicate n false)) true = (BitString.uniformList n) key := by
    intro key
    by_cases hk : key ∈ (BitString.uniformList n).support
    · have hlen := BitString.length_of_mem_support_uniformList hk
      cases n with
      | zero =>
        simp only [List.length_eq_zero_iff] at hlen
        subst hlen
        simp [GGM.eval]
      | succ m =>
        rw [heval1 m key, hlen]
        simp
    · rw [_root_.PMF.mem_support_iff, not_not] at hk
      simp [hk]
  rw [tsum_congr hterm, _root_.PMF.tsum_coe]

private theorem eval_singlePoint_eq_uniform {n : ℕ} (q0 : BitString n) :
    (Probability.PMF.uniformOfFintype (BitString n → BitString n)).map (fun f => f q0) =
      Probability.PMF.uniformOfFintype (BitString n) := by
  let e : Unit ↪ BitString n := ⟨fun _ => q0, fun _ _ _ => rfl⟩
  have hemb := Probability.PMF.uniformOfFintype_pi_map_comp_embedding (α := BitString n) e
  have heq : (fun f : BitString n → BitString n => f q0) =
      ⇑(Equiv.funUnique Unit (BitString n)) ∘ (fun f (i : Unit) => f (e i)) := rfl
  rw [heq, ← _root_.PMF.map_comp, hemb, Probability.PMF.uniformOfFintype_map_equiv
    (Equiv.funUnique Unit (BitString n))]

private theorem prfIdeal_zeroQueryTester_true (n : ℕ) :
    Game.succProbability (ProbComp.eval (prfIdealGame id id zeroQueryTester n)) =
      ((2 : ℝ≥0) ^ n)⁻¹ := by
  let q0 : BitString n := BitString.ofList n (List.replicate n false)
  let zeroWord : BitString n := fun _ => false
  have hcheck : ∀ w : BitString n,
      decide (List.ofFn w = List.replicate n false) = decide (w = zeroWord) := by
    intro w
    simp only [decide_eq_decide, zeroWord]
    constructor
    · intro h
      funext i
      simpa using congrArg (fun l => l.getD i.val false) h
    · intro h
      rw [h]
      simp
  have heval : ProbComp.eval (prfIdealGame id id zeroQueryTester n) =
      (Probability.PMF.uniformOfFintype (BitString n)).map (fun w => decide (w = zeroWord)) := by
    simp only [prfIdealGame, zeroQueryTester, ProbOracleComp.run_bind, ProbOracleComp.run_query,
      ProbOracleComp.run_pure, pure_bind, randomFunctionOracle, List.length_replicate, ↓reduceIte,
      id_eq, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
    have hcomp : (fun f : BitString n → BitString n =>
        _root_.PMF.pure (decide (List.ofFn (f (BitString.ofList n (List.replicate n false))) =
          List.replicate n false))) =
        _root_.PMF.pure ∘ ((fun w : BitString n =>
          decide (List.ofFn w = List.replicate n false)) ∘ (fun f => f q0)) := rfl
    rw [hcomp, _root_.PMF.bind_pure_comp, ← _root_.PMF.map_comp, eval_singlePoint_eq_uniform q0]
    congr 1 with w : 1
    exact hcheck w
  unfold Game.succProbability
  rw [heval, Probability.PMF.map_decide_eq_apply_true, Probability.PMF.uniformOfFintype_apply]
  simp [ENNReal.toNNReal_inv, ENNReal.toNNReal_pow, ENNReal.toNNReal_ofNat]

/-- Non-vacuity check: `constZeroGen` does not yield a `WithinQueries` GGM PRF with error
`< 1 / 2` (at `n = 1`, `zeroQueryTester` achieves advantage `1 / 2`). -/
theorem not_constZeroGen_ggm_at_one :
    Game.advantage (ProbComp.eval (prfRealGame id (GGM.eval constZeroGen) zeroQueryTester 1))
      (ProbComp.eval (prfIdealGame id id zeroQueryTester 1)) = (2 : ℝ≥0)⁻¹ := by
  have h1 : ProbComp.eval (prfRealGame id (GGM.eval constZeroGen) zeroQueryTester 1) =
      _root_.PMF.pure true := by
    ext b
    cases b
    · simp only [_root_.PMF.pure_apply, Bool.false_eq_true, ↓reduceIte]
      have ht := prfReal_constZeroGen_true 1
      have hsum := _root_.PMF.tsum_coe (ProbComp.eval (prfRealGame id (GGM.eval constZeroGen)
        zeroQueryTester 1))
      rw [tsum_bool, ht] at hsum
      exact (ENNReal.add_left_inj ENNReal.one_ne_top).mp (by simpa using hsum)
    · simpa [_root_.PMF.pure_apply] using prfReal_constZeroGen_true 1
  have h2 := prfIdeal_zeroQueryTester_true 1
  unfold Game.advantage
  rw [show Game.succProbability (ProbComp.eval (prfRealGame id (GGM.eval constZeroGen)
      zeroQueryTester 1)) = 1 by
    rw [h1]; unfold Game.succProbability; simp, h2]
  apply Subtype.ext
  simp [nndist, NNReal.dist_eq]
  norm_num

/-- A trivial all-zero family preserving query length. -/
def constZeroPRF (_ query : List Bool) : List Bool :=
  List.replicate query.length false

/-- One-query `3`-key distinguisher checking key `0` on the all-zeros query. -/
def zeroMultiQueryTester : MultiKeyDistinguisher 3 := fun n _ => do
  let reply ← ProbOracleComp.query (⟨0, by decide⟩, List.replicate n false)
  pure (decide (reply = List.replicate n false))

private theorem prfIdeal_zeroMultiQueryTester_true :
    Game.succProbability (ProbComp.eval (prfMultiIdealGame 3 zeroMultiQueryTester 1)) =
      (2 : ℝ≥0)⁻¹ := by
  let q0 : BitString 1 := BitString.ofList 1 [false]
  let zeroWord : BitString 1 := fun _ => false
  have heval : ProbComp.eval (prfMultiIdealGame 3 zeroMultiQueryTester 1) =
      (Probability.PMF.uniformOfFintype (BitString 1)).map (fun w => decide (w = zeroWord)) := by
    simp only [prfMultiIdealGame, zeroMultiQueryTester, ProbOracleComp.run_bind,
      ProbOracleComp.run_query, ProbOracleComp.run_pure, pure_bind, randomFunctionOracle,
      List.length_replicate, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure]
    rw [show (fun x : Fin 3 → BitString 1 → BitString 1 =>
        _root_.PMF.pure (decide (List.ofFn (x ⟨0, by decide⟩
          (BitString.ofList 1 (List.replicate 1 false))) = List.replicate 1 false))) =
        _root_.PMF.pure ∘ (fun x : Fin 3 → BitString 1 → BitString 1 =>
          decide (List.ofFn (x ⟨0, by decide⟩ q0) = [false])) from rfl,
      _root_.PMF.bind_pure_comp]
    let e0 : Unit ↪ Fin 3 := ⟨fun _ => ⟨0, by decide⟩, fun _ _ _ => rfl⟩
    have h0 := Probability.PMF.uniformOfFintype_pi_map_comp_embedding
      (α := BitString 1 → BitString 1) e0
    have hproj : (Probability.PMF.uniformOfFintype (Fin 3 → BitString 1 → BitString 1)).map
        (fun x => x ⟨0, by decide⟩ q0) = Probability.PMF.uniformOfFintype (BitString 1) := by
      have h1 : (fun x : Fin 3 → BitString 1 → BitString 1 => x ⟨0, by decide⟩ q0) =
          ((fun w : BitString 1 → BitString 1 => w q0) ∘
            ⇑(Equiv.funUnique Unit (BitString 1 → BitString 1))) ∘
            (fun x (i : Unit) => x (e0 i)) := rfl
      rw [h1, ← _root_.PMF.map_comp, h0, ← _root_.PMF.map_comp,
        Probability.PMF.uniformOfFintype_map_equiv
          (Equiv.funUnique Unit (BitString 1 → BitString 1)),
        eval_singlePoint_eq_uniform q0]
    have hcomp : (fun x : Fin 3 → BitString 1 → BitString 1 =>
        decide (List.ofFn (x ⟨0, by decide⟩ q0) = [false])) =
        (fun w : BitString 1 => decide (List.ofFn w = [false])) ∘
          (fun x => x ⟨0, by decide⟩ q0) := rfl
    rw [hcomp, ← _root_.PMF.map_comp, hproj]
    congr 1 with w : 1
    simp only [decide_eq_decide, zeroWord]
    constructor
    · intro h; funext i
      have hi : i = 0 := Fin.eq_zero i
      rw [hi]
      simpa using congrArg (fun l => l.getD 0 false) h
    · intro h; rw [h]; simp
  unfold Game.succProbability
  rw [heval, Probability.PMF.map_decide_eq_apply_true, Probability.PMF.uniformOfFintype_apply]
  simp [ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat]

/-- Non-vacuity check for multi-key PRF: `constZeroPRF` achieves distinguishing advantage
`1 / 2` with `1` query at `n = 1` across `t = 3` keys. -/
theorem not_constZeroPRF_multiKey_at_one :
    Game.advantage (ProbComp.eval (prfMultiRealGame constZeroPRF 3 zeroMultiQueryTester 1))
      (ProbComp.eval (prfMultiIdealGame 3 zeroMultiQueryTester 1)) = (2 : ℝ≥0)⁻¹ := by
  have hreal : ProbComp.eval (prfMultiRealGame constZeroPRF 3 zeroMultiQueryTester 1) =
      _root_.PMF.pure true := by
    simp only [prfMultiRealGame, zeroMultiQueryTester, ProbOracleComp.run_bind,
      ProbOracleComp.run_query, ProbOracleComp.run_pure, pure_bind, prfOracle,
      List.length_replicate, ↓reduceIte, constZeroPRF]
    ext b
    cases b <;> simp [_root_.PMF.tsum_coe]
  have hideal := prfIdeal_zeroMultiQueryTester_true
  unfold Game.advantage
  rw [show Game.succProbability (ProbComp.eval (prfMultiRealGame constZeroPRF 3
      zeroMultiQueryTester 1)) = 1 by
    rw [hreal]; unfold Game.succProbability; simp, hideal]
  apply Subtype.ext
  simp [nndist, NNReal.dist_eq]
  norm_num

/-! ### 4. Asymptotic recovery checks -/

/-- Concrete `WithinTimeUpTo` PRG security recovers asymptotic `PseudorandomFunction` via
`PseudorandomGenerator.ggm_of_concrete`. -/
theorem test_ggm_asymptotic_recovery
    {generator : List Bool → List Bool} {length : ℕ → ℕ}
    (hpoly : ComputableInPolyTime generator encBits encBits)
    (hgenLen : ∀ seed, (generator seed).length = length seed.length)
    (hdouble : ∀ n, 2 * n ≤ length n)
    (hlengthPoly : PolynomiallyBounded length)
    (hPRG : Game.IndistinguishableWithin
      (fun a n => ProbComp.eval (prgRealGame generator a n))
      (fun a n => ProbComp.eval (prgIdealGame length a n))
      (Game.WithinTimeUpTo encBool length)
      (fun n t => (t : ℝ≥0) * ((2 : ℝ≥0) ^ n)⁻¹)) :
    PseudorandomFunction (GGM.eval generator) := by
  refine PseudorandomGenerator.ggm_of_concrete hpoly hgenLen hdouble hlengthPoly hPRG ?_
  intro T hTpb
  have hgeom : Negligible (fun n => ((2 : ℝ≥0) ^ n)⁻¹) := by
    simpa only [inv_pow] using negligible_geometric (ratio := (2 : ℝ≥0)⁻¹) (by norm_num)
  exact hgeom.polynomiallyBounded_mul hTpb

/-- Concrete `WithinTimeAndQueries` PRF security recovers asymptotic multi-key indistinguishability
via `multiKey_constantCount_of_concrete`. -/
theorem test_multiKey_asymptotic_recovery
    {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun pair => family pair.1 pair.2)
      (encProd encBits encBits) encBits)
    (hlength : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (hPRF : Game.IndistinguishableWithin
      (fun a n => ProbComp.eval (prfRealGame id family a n))
      (fun a n => ProbComp.eval (prfIdealGame id id a n))
      (Game.WithinTimeAndQueries encBool)
      (fun n r => ((r.1 + r.2 : ℕ) : ℝ≥0) * ((2 : ℝ≥0) ^ n)⁻¹))
    (t : ℕ) :
    Game.Indistinguishable
      (fun adversary n => ProbComp.eval (prfMultiRealGame family t adversary n))
      (fun adversary n => ProbComp.eval (prfMultiIdealGame t adversary n))
      (IsOraclePPT encBool) := by
  refine multiKey_constantCount_of_concrete hpoly hlength hPRF ?_ t
  intro T Q hTpb hQpb
  have hgeom : Negligible (fun n => ((2 : ℝ≥0) ^ n)⁻¹) := by
    simpa only [inv_pow] using negligible_geometric (ratio := (2 : ℝ≥0)⁻¹) (by norm_num)
  have hTQ : PolynomiallyBounded (fun n => T n + Q n) := by fun_prop
  exact hgeom.polynomiallyBounded_mul hTQ

end Cslib.Tests.ConcreteGGMMultiKeyPRF
