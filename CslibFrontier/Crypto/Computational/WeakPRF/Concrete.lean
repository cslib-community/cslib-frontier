/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.WeakPRF
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.PolyTime
-- `import all`: unfolds unexposed `weakToPrfDistinguisher` and private `weakSampleQuery` to prove
-- exact query-count preservation without duplicating `weakToPrfDistinguisher`.
import all CslibFrontier.Crypto.Computational.WeakPRF

/-!
# Concrete security and separations for weak PRFs and zero-patched PRFs

Packages the PRF-to-weak-PRF reduction and the `zeroPatch` construction from
`CslibFrontier/Crypto/Computational/WeakPRF.lean` into concrete
`Game.IndistinguishableWithin` and `Game.SuccWithin` statements:

* Exact `1`-for-`1` query-budget preservation (`isQueryBounded_weakToPrfDistinguisher`) and
  zero-loss concrete transfer (`weakPrf_indistinguishableWithin_of_prf`,
  `weakPrf_indistinguishableWithin_withinQueries_of_prf`) showing any PRF is weakly secure within
  the same query bound `Q`.
* Exact `Q / 2 ^ n` concrete bound for `zeroPatch family` relative to `family`
  (`weakPrfRealGame_zeroPatch_indistinguishableWithin`) and combined weak-PRF security
  (`weakPrf_zeroPatch_indistinguishableWithin`), recovering `WeakPseudorandomFunction.zeroPatch`.
* Certified `0`-query uniform strict oracle-PPT MAC forgery break on `prfMAC (zeroPatch family)`
  over arbitrary `{Within}` predicates (`not_eufCma_prfMAC_zeroPatch_succWithin`), and a `1`-query
  uniform strict oracle-PPT adaptive PRF distinguisher `zeroPatchPrfDistinguisher` achieving exact
  advantage `1 - (1 : ℝ≥0) / 2 ^ n` (`advantage_prf_zeroPatch_eq`,
  `not_prf_zeroPatch_indistinguishableWithin`), contrasting `1 - 2⁻ⁿ` adaptive vs `Q / 2ⁿ` weak
  distinguishing gaps.

## Main definitions

* `Cslib.Crypto.zeroPatchPrfDistinguisher`: `1`-query uniform strict oracle-PPT distinguisher
  querying `List.replicate n false` against adaptive PRF games.

## Main results

* `Cslib.Crypto.isQueryBounded_weakToPrfDistinguisher`: `weakToPrfDistinguisher` preserves any
  query bound `Q`.
* `Cslib.Crypto.weakPrf_indistinguishableWithin_of_prf`,
  `Cslib.Crypto.weakPrf_indistinguishableWithin_withinQueries_of_prf`: zero-loss PRF-to-weak-PRF
  transfers under general `{Within}` and query-bounded classes.
* `Cslib.Crypto.weakPrfRealGame_zeroPatch_indistinguishableWithin`,
  `Cslib.Crypto.weakPrf_zeroPatch_indistinguishableWithin`: concrete `Q / 2 ^ n` weak-PRF bounds
  for `zeroPatch family`.
* `Cslib.Crypto.not_eufCma_prfMAC_zeroPatch_succWithin`: `0`-query MAC break refuting any
  admissible `{Within}` below `1`.
* `Cslib.Crypto.advantage_prf_zeroPatch_eq`,
  `Cslib.Crypto.not_prf_zeroPatch_indistinguishableWithin`: exact `1 - 2⁻ⁿ` adaptive PRF break
  refuting any admissible `{Within}` below `1 - 2⁻ⁿ`.
-/

@[expose] public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Query preservation and zero-loss PRF-to-weak-PRF concrete transfer -/

/-- `weakToPrfDistinguisher` replaces each weak sample call with one `weakSampleQuery`, making at
most one external query per original query. -/
theorem isQueryBounded_weakToPrfDistinguisher {adversary : OracleDistinguisher} {n Q : ℕ}
    (hq : (adversary n []).IsQueryBounded Q) :
    (weakToPrfDistinguisher adversary n []).IsQueryBounded Q := by
  have hqSample : (weakSampleQuery n).IsQueryBounded (0 + 1) := by
    rw [weakSampleQuery]
    refine (ProbOracleComp.IsQueryBounded.sample _).bind fun point => ?_
    simp only [bind_pure_comp]
    exact (ProbOracleComp.IsQueryBounded.query ((), point)).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0
  rw [zero_add] at hqSample
  refine hq.interpret fun q => ?_
  rcases q with m | ⟨_, _⟩
  · simpa using ProbOracleComp.IsQueryBounded.sample (ProbComp.unifFin m)
  · simpa using hqSample

/-- Zero-loss concrete PRF-to-weak-PRF transfer for arbitrary resource-indexed adversary classes. -/
theorem weakPrf_indistinguishableWithin_of_prf {ResourcePRF ResourceWeak : Type}
    {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {WithinPRF : ℕ → ResourcePRF → OracleDistinguisher → Prop}
    {WithinWeak : ℕ → ResourceWeak → OracleDistinguisher → Prop}
    {εPRF : ℕ → ResourcePRF → ℝ≥0} {εWeak : ℕ → ResourceWeak → ℝ≥0}
    {mapResource : ℕ → ResourceWeak → ResourcePRF}
    (hred : ∀ n r adversary, WithinWeak n r adversary →
      WithinPRF n (mapResource n r) (weakToPrfDistinguisher adversary))
    (hε : ∀ n r, εPRF n (mapResource n r) ≤ εWeak n r)
    (hprf : Game.IndistinguishableWithin
      (fun adversary k => ProbComp.eval (prfRealGame id family adversary k))
      (fun adversary k => ProbComp.eval (prfIdealGame id id adversary k)) WithinPRF εPRF) :
    Game.IndistinguishableWithin
      (fun adversary k => ProbComp.eval (weakPrfRealGame family adversary k))
      (fun adversary k => ProbComp.eval (weakPrfIdealGame adversary k)) WithinWeak εWeak := by
  refine (Game.IndistinguishableWithin.of_reduction hprf weakToPrfDistinguisher mapResource
    (fun _ _ => 1) (fun _ _ => 0) hred fun _ _ adversary _ => ?_).mono fun n r => by
      simpa only [one_mul, add_zero] using hε n r
  rw [← eval_prfRealGame_weakToPrfDistinguisher family hlen,
    ← eval_prfIdealGame_weakToPrfDistinguisher]
  simp

/-- Concrete query-bounded specialization of `weakPrf_indistinguishableWithin_of_prf` with `0`
query inflation. -/
theorem weakPrf_indistinguishableWithin_withinQueries_of_prf
    {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {ε : ℕ → ℕ → ℝ≥0}
    (hprf : Game.IndistinguishableWithin
      (fun adversary k => ProbComp.eval (prfRealGame id family adversary k))
      (fun adversary k => ProbComp.eval (prfIdealGame id id adversary k))
      (fun n Q adversary => IsOraclePPT encBool adversary ∧ (adversary n []).IsQueryBounded Q) ε) :
    Game.IndistinguishableWithin
      (fun adversary k => ProbComp.eval (weakPrfRealGame family adversary k))
      (fun adversary k => ProbComp.eval (weakPrfIdealGame adversary k))
      (fun n Q adversary => IsOraclePPT encBool adversary ∧ (adversary n []).IsQueryBounded Q) ε :=
  weakPrf_indistinguishableWithin_of_prf hlen (mapResource := fun _ Q => Q)
    (fun _ _ _ ⟨hppt, hq⟩ =>
      ⟨isOraclePPT_weakToPrfDistinguisher hppt, isQueryBounded_weakToPrfDistinguisher hq⟩)
    (fun _ _ => le_rfl) hprf

/-! ### Concrete `Q / 2 ^ n` weak-PRF bounds for zero-patched families -/

/-- `ℝ≥0`-valued concrete distinguishing gap `(Q : ℝ≥0) / 2 ^ n` between `weakPrfRealGame` on
`zeroPatch family` and `family`. -/
theorem advantage_weakPrfRealGame_zeroPatch_le_nnreal (family : List Bool → List Bool → List Bool)
    (adversary : OracleDistinguisher) (n Q : ℕ) (hq : (adversary n []).IsQueryBounded Q) :
    Game.advantage (ProbComp.eval (weakPrfRealGame (zeroPatch family) adversary n))
        (ProbComp.eval (weakPrfRealGame family adversary n)) ≤
      (Q : ℝ≥0) / 2 ^ n := by
  rw [← NNReal.coe_le_coe]
  push_cast
  exact advantage_weakPrfRealGame_zeroPatch_le family adversary n Q hq

/-- Any query-bounded adversary class distinguishes `weakPrfRealGame (zeroPatch family)` from
`weakPrfRealGame family` by at most `(Q n r : ℝ≥0) / 2 ^ n`. -/
theorem weakPrfRealGame_zeroPatch_indistinguishableWithin {Resource : Type}
    (family : List Bool → List Bool → List Bool)
    (Within : ℕ → Resource → OracleDistinguisher → Prop) (Q : ℕ → Resource → ℕ)
    (hq : ∀ n r adversary, Within n r adversary → (adversary n []).IsQueryBounded (Q n r)) :
    Game.IndistinguishableWithin
      (fun adversary k => ProbComp.eval (weakPrfRealGame (zeroPatch family) adversary k))
      (fun adversary k => ProbComp.eval (weakPrfRealGame family adversary k))
      Within (fun n r => (Q n r : ℝ≥0) / 2 ^ n) :=
  fun n r adversary hW => advantage_weakPrfRealGame_zeroPatch_le_nnreal family adversary n (Q n r)
    (hq n r adversary hW)

/-- Concrete weak-PRF bound for `zeroPatch family`: combining concrete weak security `ε` of
`family` with query bound `Q n r` yields total distinguishing bound `(Q n r : ℝ≥0) / 2 ^ n + ε n r`.
-/
theorem weakPrf_zeroPatch_indistinguishableWithin {Resource : Type}
    {family : List Bool → List Bool → List Bool}
    {Within : ℕ → Resource → OracleDistinguisher → Prop}
    {Q : ℕ → Resource → ℕ} {ε : ℕ → Resource → ℝ≥0}
    (hq : ∀ n r adversary, Within n r adversary → (adversary n []).IsQueryBounded (Q n r))
    (hweak : Game.IndistinguishableWithin
      (fun adversary k => ProbComp.eval (weakPrfRealGame family adversary k))
      (fun adversary k => ProbComp.eval (weakPrfIdealGame adversary k)) Within ε) :
    Game.IndistinguishableWithin
      (fun adversary k => ProbComp.eval (weakPrfRealGame (zeroPatch family) adversary k))
      (fun adversary k => ProbComp.eval (weakPrfIdealGame adversary k))
      Within (fun n r => (Q n r : ℝ≥0) / 2 ^ n + ε n r) :=
  (weakPrfRealGame_zeroPatch_indistinguishableWithin family Within Q hq).trans hweak

/-! ### Certified PPT MAC and adaptive PRF breaks -/

/-- `zeroForger` issues `0` signing queries. -/
theorem isQueryBounded_zeroForger (n : ℕ) (pk : List Bool) :
    (zeroForger n pk).IsQueryBounded 0 := by
  simpa [zeroForger] using OracleComp.IsCostBounded.pure _ 0

/-- Any concrete MAC adversary class `Within` admitting `zeroForger` at `(n, r)` cannot achieve
`Game.SuccWithin` below `1` on `prfMAC (zeroPatch family)`. -/
theorem not_eufCma_prfMAC_zeroPatch_succWithin {Resource : Type}
    {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime
      (fun pair : List Bool × List Bool => zeroPatch family pair.1 pair.2)
      (encProd encBits encBits) encBits)
    {Within : ℕ → Resource → Forger → Prop} {ε : ℕ → Resource → ℝ≥0}
    {n : ℕ} {r : Resource} (hW : Within n r zeroForger) (hε : ε n r < 1) :
    ¬ Game.SuccWithin (fun adversary k =>
      ProbComp.eval ((prfMAC (zeroPatch family) hpoly).eufCmaGame adversary k)) Within ε := by
  intro hsec
  have hle := hsec n r zeroForger hW
  have hsucc : Game.succProbability
      (ProbComp.eval ((prfMAC (zeroPatch family) hpoly).eufCmaGame zeroForger n)) = 1 := by
    simp [Game.succProbability, eval_eufCmaGame_prfMAC_zeroPatch_zeroForger hpoly n]
  rw [hsucc] at hle
  exact absurd hle (not_le_of_gt hε)

/-- Adaptive `1`-query uniform strict oracle-PPT PRF distinguisher against `zeroPatch family`: it
queries the all-zero `n`-bit point `List.replicate n false`, truncating the reply to `n` bits, and
checks whether the reply is also all-zero. -/
noncomputable def zeroPatchPrfDistinguisher : OracleDistinguisher :=
  fun n _ => do
    let answer ← List.take n <$> ProbOracleComp.query ((), List.replicate n false)
    return decide (answer = List.replicate n false)

/-- `zeroPatchPrfDistinguisher` issues at most `1` oracle query. -/
theorem isQueryBounded_zeroPatchPrfDistinguisher (n : ℕ) (input : List Bool) :
    (zeroPatchPrfDistinguisher n input).IsQueryBounded 1 := by
  simp only [zeroPatchPrfDistinguisher, bind_pure_comp]
  exact (ProbOracleComp.IsQueryBounded.query ((), List.replicate n false)).bind
    fun _ => OracleComp.IsCostBounded.pure _ 0

/-- `zeroPatchPrfDistinguisher` is uniformly strict oracle-PPT. -/
theorem isOraclePPT_zeroPatchPrfDistinguisher :
    IsOraclePPT encBool zeroPatchPrfDistinguisher := by
  have hzero : ComputableInPolyTime (fun p : ℕ × List Bool => List.replicate p.1 false)
      (encProd encUnary encBits) encBits := by fun_prop
  have hlim : ComputableInPolyTime (fun p : ℕ × List Bool => p.1)
      (encProd encUnary encBits) encUnary := by fun_prop
  have hq : IsOraclePPTOn (encProd encUnary encBits) encBits
      (fun p : ℕ × List Bool => List.take p.1 <$>
        ProbOracleComp.query ((), List.replicate p.1 false)) :=
    IsOraclePPTOn.query_take () hzero hlim
  have hret : ComputableInPolyTime
      (fun pair : (ℕ × List Bool) × List Bool => decide (pair.2 = List.replicate pair.1.1 false))
      (encProd (encProd encUnary encBits) encBits) encBool := by fun_prop
  have hm : IsOraclePPTOn (encProd encUnary encBits) encBool (fun a : ℕ × List Bool =>
      (fun b => decide (b = List.replicate a.1 false)) <$>
        (List.take a.1 <$> ProbOracleComp.query ((), List.replicate a.1 false))) :=
    hq.map_with (f := fun a b => decide (b = List.replicate a.1 false)) hret
  simpa only [zeroPatchPrfDistinguisher, bind_pure_comp] using hm.isOraclePPT

/-- In `prfRealGame id (zeroPatch family)`, `zeroPatchPrfDistinguisher` returns `true` with exact
probability `1`. -/
theorem eval_prfRealGame_zeroPatch_distinguisher (family : List Bool → List Bool → List Bool)
    (n : ℕ) :
    ProbComp.eval (prfRealGame id (zeroPatch family) zeroPatchPrfDistinguisher n) =
      PMF.pure true := by
  simp only [prfRealGame, id_eq, zeroPatchPrfDistinguisher, interp_norm, pmf_norm]
  refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun key hkey => ?_).trans
    (PMF.bind_const _ _)
  rw [BitString.eval_sampleList] at hkey
  have hkeyLen : key.length = n := BitString.length_of_mem_support_uniformList hkey
  simp [prfOracle, zeroPatch_replicate_false]

/-- In `prfIdealGame id id`, `zeroPatchPrfDistinguisher` returns `true` with exact probability
`2⁻ⁿ`. -/
theorem eval_prfIdealGame_zeroPatch_distinguisher_true (n : ℕ) :
    ProbComp.eval (prfIdealGame id id zeroPatchPrfDistinguisher n) true =
      ((1 : ℝ≥0) / 2 ^ n : ℝ≥0∞) := by
  rw [prfIdealGame_eq_lazy]
  have hrw :
      ((OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifOracle k))
          (fun request => lazyRandomFunctionOracle (id n) (id n) request.2))
            (zeroPatchPrfDistinguisher n [])).run (fun _ => none)).map Prod.fst =
        (PMF.uniformOfFintype (BitString n)).map
          (fun w => decide (List.ofFn w = List.replicate n false)) := by
    simp only [id_eq, zeroPatchPrfDistinguisher, OracleComp.interpret_bind,
      OracleComp.interpret_map, ProbOracleComp.interpret_query, lazyRandomFunctionOracle,
      randomFunctionQuery, List.length_replicate, ↓reduceIte, StateT.run_bind, StateT.run_map,
      pmf_norm]
    dsimp only [StateT.run]
    rw [RandomOracle.answer_of_none (fun _ : BitString n => PMF.uniformOfFintype (BitString n))
      (fun _ => none) (BitString.ofList n (List.replicate n false)) rfl]
    simp only [OracleComp.interpret_pure, List.take_of_length_le (List.length_ofFn.le),
      PMF.bind_map]
    change ((PMF.uniformOfFintype (BitString n)).bind fun x =>
        PMF.map Prod.fst (PMF.pure (decide (List.ofFn x = List.replicate n false),
          Function.update (fun _ => none)
            (BitString.ofList n (List.replicate n false)) (some x)))) =
      ((PMF.uniformOfFintype (BitString n)).bind fun w =>
        PMF.pure (decide (List.ofFn w = List.replicate n false)))
    simp only [PMF.pure_map]
  rw [hrw, PMF.map_apply, tsum_eq_single (fun (_ : Fin n) => false) fun w hw => ?_]
  · simp only [List.ofFn_const, decide_true, ↓reduceIte, PMF.uniformOfFintype_apply,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
      ENNReal.coe_one, one_div]
  · have hne : List.ofFn w ≠ List.replicate n false := fun heq => hw <|
      List.ofFn_injective (heq.trans (List.ofFn_const n false).symm)
    simp [hne]

/-- Exact distinguishing advantage `1 - (1 : ℝ≥0) / 2 ^ n` of `zeroPatchPrfDistinguisher` against
`prfRealGame id (zeroPatch family)` vs `prfIdealGame id id`. -/
theorem advantage_prf_zeroPatch_eq (family : List Bool → List Bool → List Bool) (n : ℕ) :
    Game.advantage
        (ProbComp.eval (prfRealGame id (zeroPatch family) zeroPatchPrfDistinguisher n))
        (ProbComp.eval (prfIdealGame id id zeroPatchPrfDistinguisher n)) =
      1 - (1 : ℝ≥0) / 2 ^ n := by
  rw [eval_prfRealGame_zeroPatch_distinguisher, Game.advantage_pure_true_left,
    Game.failProbability_eq, Game.succProbability,
    eval_prfIdealGame_zeroPatch_distinguisher_true]
  simp [ENNReal.toNNReal_inv, ENNReal.toNNReal_pow, ENNReal.toNNReal_ofNat]

/-- Any concrete adaptive PRF adversary class `Within` admitting `zeroPatchPrfDistinguisher` at
`(n, r)` fails `Game.IndistinguishableWithin` below `1 - (1 : ℝ≥0) / 2 ^ n`. -/
theorem not_prf_zeroPatch_indistinguishableWithin {Resource : Type}
    (family : List Bool → List Bool → List Bool)
    {Within : ℕ → Resource → OracleDistinguisher → Prop} {ε : ℕ → Resource → ℝ≥0}
    {n : ℕ} {r : Resource} (hW : Within n r zeroPatchPrfDistinguisher)
    (hε : ε n r < 1 - (1 : ℝ≥0) / 2 ^ n) :
    ¬ Game.IndistinguishableWithin
      (fun adversary k => ProbComp.eval (prfRealGame id (zeroPatch family) adversary k))
      (fun adversary k => ProbComp.eval (prfIdealGame id id adversary k)) Within ε := by
  intro hsec
  have hle := hsec n r zeroPatchPrfDistinguisher hW
  rw [advantage_prf_zeroPatch_eq family n] at hle
  exact absurd hle (not_le_of_gt hε)

end Cslib.Crypto
