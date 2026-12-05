/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PseudorandomFunction.MultiKey
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Probabilistic.Memoize
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete security of the multi-key PRF hybrid

Quantitative finite-resource bounds for the `t`-key PRF experiment
(`CslibFrontier.Crypto.Computational.PseudorandomFunction.MultiKey`), linking
`prfMultiRealGame` / `prfMultiIdealGame` directly to `Game.IndistinguishableWithin` on
`prfRealGame` / `prfIdealGame` under `Game.WithinQueries` and `Game.WithinTimeAndQueries`.

Every reduction `prfMultiReduction family t j adversary` preserves the adversary's external query
budget identically (`1:1`), and loses a uniform factor of `t` across the `t` hybrids. Together with
`Game.Indistinguishable.of_timeAndQueryBounded`, concrete `(t, q, ε)` PRF security cleanly recovers
asymptotic `PseudorandomFunction` security and `PseudorandomFunction.multiKey_constantCount`.

## Main results

* `Cslib.Crypto.isQueryBounded_prfMultiReduction`: `1:1` external query preservation for every
  hybrid reduction `prfMultiReduction`.
* `Cslib.Crypto.isOraclePPT_prfMultiReduction_of_polyTime`: strict oracle PPT certificate for
  `prfMultiReduction` from polynomial-time family evaluation alone.
* `Cslib.Crypto.advantage_prfMultiRealGame_prfMultiIdealGame_le_mul`: uniform `t`-factor
  concrete advantage bound across the `Finset.range t` hybrid sum.
* `Cslib.Crypto.advantage_prfMultiRealGame_zero_keys`: zero advantage at `t = 0` keys.
* `Cslib.Crypto.indistinguishableWithin_multiKey_withinQueries`: concrete
  `Game.IndistinguishableWithin` bound under `Game.WithinQueries`.
* `Cslib.Crypto.exists_polyBounded_prfMultiReduction`,
  `Cslib.Crypto.exists_polyBounded_prfMultiReduction_of_computesOracleInTime`: common polynomial
  `WithinOracleTime` schedule across all hybrid indices `j < t`.
* `Cslib.Crypto.advantage_le_multiKey_of_withinTimeAndQueries`,
  `Cslib.Crypto.indistinguishableWithin_multiKey_of_withinTimeAndQueries`: concrete `(t, q, ε)`
  security bounds under `Game.WithinTimeAndQueries`.
* `Cslib.Crypto.pseudorandomFunction_of_concrete`,
  `Cslib.Crypto.multiKey_constantCount_of_concrete`: asymptotic recovery of
  `PseudorandomFunction` and `PseudorandomFunction.multiKey_constantCount`.
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Exact `1:1` query preservation and efficiency from polynomial-time evaluation -/

private theorem isQueryBounded_prfMultiHandler
    (family : List Bool → List Bool → List Bool) (t j n : ℕ) (key : List Bool)
    (q : Fin t × List Bool) (cache : MultiKeyCache t) :
    (prfMultiHandler family t j n key q cache).IsQueryBounded 1 := by
  rcases q with ⟨i, query⟩
  simp only [prfMultiHandler]
  split_ifs
  · exact (ProbOracleComp.IsQueryBounded.sample _).mono (Nat.zero_le 1)
  · exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le 1)
  · rw [Functor.map_map]
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (ProbOracleComp.IsQueryBounded.query ((), query))
  · exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le 1)

/-- Each hybrid reduction `prfMultiReduction family t j adversary` preserves the adversary's
external query budget `1:1`. -/
theorem isQueryBounded_prfMultiReduction
    (family : List Bool → List Bool → List Bool) (t j n q : ℕ)
    (adversary : MultiKeyDistinguisher t)
    (hq : (adversary n []).IsQueryBounded q) :
    (prfMultiReduction family t j adversary n []).IsQueryBounded q := by
  unfold prfMultiReduction
  have hbind : (do
      let key ← ProbOracleComp.sample (BitString.sampleList (t * n))
      Prod.fst <$> (OracleComp.interpret
        (OracleComp.sumHandler
          (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
          (prfMultiHandler family t j n key))
        (adversary n [])).run []).IsQueryBounded (0 + q) := by
    refine (ProbOracleComp.IsQueryBounded.sample (BitString.sampleList (t * n))).bind
      fun key => ?_
    refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
    exact ProbOracleComp.IsCostBounded.run_interpret (cost := fun _ => 1) (cost' := fun _ => 1)
      (isQueryBounded_prfMultiHandler family t j n key) hq []
  simpa only [Nat.zero_add] using hbind

private abbrev multiKeyCacheEncoding (t : ℕ) : MultiKeyCache t ↪ List Bool :=
  encMemoCache (encProd (encFinEnum (Fin t)) encBits) encBits

private theorem computableInPolyTime_keyBlock (t : ℕ) :
    ComputableInPolyTime (fun p : (ℕ × List Bool) × (Fin t × List Bool) =>
        keyBlock p.1.1 p.2.1.val p.1.2)
      (encProd (encProd encUnary encBits) (encProd (encFinEnum (Fin t)) encBits)) encBits := by
  unfold keyBlock
  have hi : ComputableInPolyTime (fun p : (ℕ × List Bool) × (Fin t × List Bool) => p.2.1.val)
      (encProd (encProd encUnary encBits) (encProd (encFinEnum (Fin t)) encBits)) encUnary := by
    have hfin : ComputableInPolyTime (fun i : Fin t => i.val) (encFinEnum (Fin t)) encUnary :=
      ComputableInPolyTime.of_finite _
    fun_prop
  fun_prop

private theorem isOraclePPTOn_prfMultiHandler_leftBranch (t : ℕ) :
    IsOraclePPTOn (Operation := Unit)
      (encHandlerCall (encProd encUnary encBits) (encFinEnum (Fin t)) (multiKeyCacheEncoding t))
      (encProd encBits (multiKeyCacheEncoding t))
      (fun p => if p.2.1.2.length = p.1.1 then
        ProbOracleComp.sample (memoize (fun _ => BitString.sampleList p.1.1) p.2.1 p.2.2)
      else pure ([], p.2.2)) := by
  let EIn := encHandlerCall (encProd encUnary encBits)
    (encFinEnum (Fin t)) (multiKeyCacheEncoding t)
  have hcaller : ComputableInPolyTime (fun p : (ℕ × List Bool) × (Fin t × List Bool) ×
      MultiKeyCache t => p.1) EIn (encProd encUnary encBits) := by
    dsimp only [EIn, encHandlerCall]; fun_prop
  have hreq : ComputableInPolyTime (fun p : (ℕ × List Bool) × (Fin t × List Bool) ×
      MultiKeyCache t => p.2.1) EIn (encProd (encFinEnum (Fin t)) encBits) := by
    dsimp only [EIn, encHandlerCall]; fun_prop
  have hcache : ComputableInPolyTime (fun p : (ℕ × List Bool) × (Fin t × List Bool) ×
      MultiKeyCache t => p.2.2) EIn (multiKeyCacheEncoding t) := by
    dsimp only [EIn, encHandlerCall]; fun_prop
  have hqLen : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × (Fin t × List Bool) × MultiKeyCache t =>
        decide (p.2.1.2.length = p.1.1)) EIn encBool := by fun_prop
  have hn : ComputableInPolyTime (fun p : (ℕ × List Bool) × (Fin t × List Bool) ×
      MultiKeyCache t => p.1.1) EIn encUnary :=
    (ComputableInPolyTime.fst encUnary encBits).comp hcaller
  have hm : IsPPTOn EIn (encProd encBits (multiKeyCacheEncoding t))
      (fun p => memoize (fun _ => BitString.sampleList p.1.1) p.2.1 p.2.2) :=
    IsPPTOn.memoize hn.sampleList hreq hcache
  simpa only [decide_eq_true_eq] using IsOraclePPTOn.cond hqLen hm.isOraclePPTOn
    ((ComputableInPolyTime.const ([] : List Bool)).prod hcache).isOraclePPTOn

private theorem computableInPolyTime_prfMultiOracle
    {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun pair => family pair.1 pair.2)
      (encProd encBits encBits) encBits) (t : ℕ) :
    ComputableInPolyTime
      (fun p : (ℕ × List Bool) × (Fin t × List Bool) × MultiKeyCache t =>
        ((prfOracle family p.1.1 (keyBlock p.1.1 p.2.1.1.val p.1.2) p.2.1.2).take p.1.1,
          p.2.2))
      (encHandlerCall (encProd encUnary encBits) (encFinEnum (Fin t)) (multiKeyCacheEncoding t))
      (encProd encBits (multiKeyCacheEncoding t)) := by
  let EIn := encHandlerCall (encProd encUnary encBits)
    (encFinEnum (Fin t)) (multiKeyCacheEncoding t)
  have hcaller : ComputableInPolyTime (fun p : (ℕ × List Bool) × (Fin t × List Bool) ×
      MultiKeyCache t => p.1) EIn (encProd encUnary encBits) := by
    dsimp only [EIn, encHandlerCall]; fun_prop
  have hreq : ComputableInPolyTime (fun p : (ℕ × List Bool) × (Fin t × List Bool) ×
      MultiKeyCache t => p.2.1) EIn (encProd (encFinEnum (Fin t)) encBits) := by
    dsimp only [EIn, encHandlerCall]; fun_prop
  have hcache : ComputableInPolyTime (fun p : (ℕ × List Bool) × (Fin t × List Bool) ×
      MultiKeyCache t => p.2.2) EIn (multiKeyCacheEncoding t) := by
    dsimp only [EIn, encHandlerCall]; fun_prop
  have hq : ComputableInPolyTime (fun p : (ℕ × List Bool) × (Fin t × List Bool) ×
      MultiKeyCache t => p.2.1.2) EIn encBits :=
    (ComputableInPolyTime.snd (encFinEnum (Fin t)) encBits).comp hreq
  have hn : ComputableInPolyTime (fun p : (ℕ × List Bool) × (Fin t × List Bool) ×
      MultiKeyCache t => p.1.1) EIn encUnary :=
    (ComputableInPolyTime.fst encUnary encBits).comp hcaller
  have hqLen : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × (Fin t × List Bool) × MultiKeyCache t =>
        decide (p.2.1.2.length = p.1.1)) EIn encBool := by fun_prop
  have hkb : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × (Fin t × List Bool) × MultiKeyCache t =>
        keyBlock p.1.1 p.2.1.1.val p.1.2) EIn encBits :=
    (computableInPolyTime_keyBlock t).comp (hcaller.prod hreq)
  have horacle : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × (Fin t × List Bool) × MultiKeyCache t =>
        prfOracle family p.1.1 (keyBlock p.1.1 p.2.1.1.val p.1.2) p.2.1.2) EIn encBits := by
    unfold prfOracle
    simpa only [decide_eq_true_eq, Function.comp_def] using
      hqLen.ite (hpoly.comp (hkb.prod hq)) (ComputableInPolyTime.const [])
  exact (ComputableInPolyTime.bitsTakeWithInput horacle hn).prod hcache

private theorem isOraclePPTOn_prfMultiHandler_of_polyTime
    {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun pair => family pair.1 pair.2)
      (encProd encBits encBits) encBits) (t j : ℕ) :
    IsOraclePPTOn
      (encHandlerCall (encProd encUnary encBits) (encFinEnum (Fin t)) (multiKeyCacheEncoding t))
      (encProd encBits (multiKeyCacheEncoding t))
      (fun call => prfMultiHandler family t j call.1.1 call.1.2 call.2.1 call.2.2) := by
  let EIn := encHandlerCall (encProd encUnary encBits)
    (encFinEnum (Fin t)) (multiKeyCacheEncoding t)
  have hreq : ComputableInPolyTime (fun p : (ℕ × List Bool) × (Fin t × List Bool) ×
      MultiKeyCache t => p.2.1) EIn (encProd (encFinEnum (Fin t)) encBits) := by
    dsimp only [EIn, encHandlerCall]; fun_prop
  have hcache : ComputableInPolyTime (fun p : (ℕ × List Bool) × (Fin t × List Bool) ×
      MultiKeyCache t => p.2.2) EIn (multiKeyCacheEncoding t) := by
    dsimp only [EIn, encHandlerCall]; fun_prop
  have hi : ComputableInPolyTime (fun p : (ℕ × List Bool) × (Fin t × List Bool) ×
      MultiKeyCache t => p.2.1.1) EIn (encFinEnum (Fin t)) :=
    (ComputableInPolyTime.fst (encFinEnum (Fin t)) encBits).comp hreq
  have hq : ComputableInPolyTime (fun p : (ℕ × List Bool) × (Fin t × List Bool) ×
      MultiKeyCache t => p.2.1.2) EIn encBits :=
    (ComputableInPolyTime.snd (encFinEnum (Fin t)) encBits).comp hreq
  have hn : ComputableInPolyTime (fun p : (ℕ × List Bool) × (Fin t × List Bool) ×
      MultiKeyCache t => p.1.1) EIn encUnary := by dsimp only [EIn, encHandlerCall]; fun_prop
  have hltCond : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × (Fin t × List Bool) × MultiKeyCache t => decide (p.2.1.1.val < j))
      EIn encBool :=
    (ComputableInPolyTime.of_finite (fun i : Fin t => decide (i.val < j))).comp hi
  have heqCond : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × (Fin t × List Bool) × MultiKeyCache t => decide (p.2.1.1.val = j))
      EIn encBool :=
    (ComputableInPolyTime.of_finite (fun i : Fin t => decide (i.val = j))).comp hi
  have hqBranch : IsOraclePPTOn EIn (encProd encBits (multiKeyCacheEncoding t))
      (fun p => (fun reply => (reply, p.2.2)) <$>
        (List.take p.1.1 <$> ProbOracleComp.query ((), p.2.1.2))) :=
    (IsOraclePPTOn.query_take () hq hn).map_with
      ((ComputableInPolyTime.snd EIn encBits).prod
        (hcache.comp (ComputableInPolyTime.fst EIn encBits)))
  have hrightBranch : IsOraclePPTOn EIn (encProd encBits (multiKeyCacheEncoding t))
      (fun p => if p.2.1.1.val = j then
        (fun reply => (reply, p.2.2)) <$> List.take p.1.1 <$> ProbOracleComp.query ((), p.2.1.2)
      else pure
        ((prfOracle family p.1.1 (keyBlock p.1.1 p.2.1.1.val p.1.2) p.2.1.2).take p.1.1,
          p.2.2)) := by
    simpa only [decide_eq_true_eq] using IsOraclePPTOn.cond heqCond hqBranch
      (computableInPolyTime_prfMultiOracle hpoly t).isOraclePPTOn
  simpa only [prfMultiHandler, decide_eq_true_eq] using
    IsOraclePPTOn.cond hltCond (isOraclePPTOn_prfMultiHandler_leftBranch t) hrightBranch

private theorem prfMultiHandler_bounds (family : List Bool → List Bool → List Bool)
    (t j : ℕ) (caller : ℕ × List Bool) (request : Fin t × List Bool)
    (cache : MultiKeyCache t) (hcache : ∀ entry ∈ cache, entry.2.length ≤ caller.1)
    (result : List Bool × MultiKeyCache t)
    (hresult : result ∈ OracleComp.support
      (prfMultiHandler family t j caller.1 caller.2 request cache)) :
    (∀ entry ∈ result.2, entry.2.length ≤ caller.1) ∧
      result.1.length ≤ 8 * t + 4 * request.2.length + 2 * caller.1 + 8 ∧
      (multiKeyCacheEncoding t result.2).length ≤
        (multiKeyCacheEncoding t cache).length +
          (8 * t + 4 * request.2.length + 2 * caller.1 + 8) := by
  rcases request with ⟨i, query⟩
  have hkeyLen : ((encProd (encFinEnum (Fin t)) encBits) (i, query)).length ≤
      2 * t + 1 + query.length := by
    have hlen : (encFinEnum (Fin t) i).length < t := by
      simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using length_encFinEnum_lt i
    simp only [length_encProd, encBits_apply]
    omega
  by_cases hlt : i.val < j
  · by_cases hlen : query.length = caller.1
    · simp only [prfMultiHandler, hlt, hlen, ite_true, ProbOracleComp.support_sample] at hresult
      obtain ⟨hwidth, hcache', hgrowth⟩ := memoize_call_size_le
        (encProd (encFinEnum (Fin t)) encBits) encBits
        (fun _ => BitString.uniformList caller.1) (i, query) cache caller.1 hcache
        (fun _ hv => (BitString.length_of_mem_support_uniformList hv).le) result
        (by simpa only [ProbComp.eval_memoize, BitString.eval_sampleList] using hresult)
      dsimp only [multiKeyCacheEncoding, encBits_apply] at *
      exact ⟨hcache', by omega, by omega⟩
    · simp only [prfMultiHandler, hlt, hlen, ↓reduceIte] at hresult
      supp_cases hresult
      exact ⟨hcache, by simp, by simp⟩
  · by_cases heq : i.val = j
    · simp only [prfMultiHandler, heq, Nat.lt_irrefl, ↓reduceIte] at hresult
      supp_cases hresult with ⟨reply, hreply, rfl⟩
      rcases hreply with ⟨raw, -, rfl⟩
      have htake := List.length_take_le caller.1 raw
      exact ⟨hcache, by dsimp only; omega, by dsimp only; omega⟩
    · simp only [prfMultiHandler, hlt, heq, ↓reduceIte] at hresult
      supp_cases hresult
      have htake := List.length_take_le caller.1
        (prfOracle family caller.1 (keyBlock caller.1 i.val caller.2) query)
      exact ⟨hcache, by dsimp only; omega, by dsimp only; omega⟩

/-- Certify `prfMultiReduction` as strict oracle PPT using only polynomial-time evaluation of
`family` (without requiring security of `family`). -/
theorem isOraclePPT_prfMultiReduction_of_polyTime
    {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun pair => family pair.1 pair.2)
      (encProd encBits encBits) encBits)
    (t j : ℕ) {adversary : MultiKeyDistinguisher t}
    (hadversary : IsOraclePPT encBool adversary) :
    IsOraclePPT encBool (prfMultiReduction family t j adversary) := by
  let ECaller := encProd (encProd encUnary encBits) encBits
  let EReqCache := encProd (encProd (encFinEnum (Fin t)) encBits) (multiKeyCacheEncoding t)
  have hres : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × List Bool) × List Bool =>
        8 * t + 4 * p.2.length + 2 * p.1.1.1 + 8)
      (encProd ECaller encBits) encUnary := by fun_prop
  have hhandlerPrep : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × List Bool) × (Fin t × List Bool) × MultiKeyCache t =>
        ((p.1.1.1, p.1.2), p.2))
      (encProd ECaller EReqCache) (encProd (encProd encUnary encBits) EReqCache) := by
    dsimp only [ECaller, EReqCache]
    fun_prop
  have hhandler := (isOraclePPTOn_prfMultiHandler_of_polyTime hpoly t j).preprocess
    (prepare := fun p : ((ℕ × List Bool) × List Bool) × (Fin t × List Bool) × MultiKeyCache t =>
      ((p.1.1.1, p.1.2), p.2)) hhandlerPrep
  have hrun := hadversary.run_interpret_preprocess_open (External := Unit)
    (operationEncoding := encFinEnum (Fin t)) (stateEncoding := multiKeyCacheEncoding t)
    (prepare := fun caller : (ℕ × List Bool) × List Bool => caller.1)
    (handler := fun caller => prfMultiHandler family t j caller.1.1 caller.2)
    (initial := fun _ => ([] : MultiKeyCache t))
    (resources := fun caller query => 8 * t + 4 * query.length + 2 * caller.1.1 + 8)
    (by dsimp only [ECaller]; fun_prop) hhandler
    (ComputableInPolyTime.const [])
    (fun caller (cache : MultiKeyCache t) => ∀ entry ∈ cache, entry.2.length ≤ caller.1.1)
    (fun _ => by simp) hres
    (fun caller req cache hcache res hres' =>
      prfMultiHandler_bounds family t j (caller.1.1, caller.2) req cache hcache res hres')
  have hsample : IsOraclePPTOn (Operation := Unit) (encProd encUnary encBits) encBits
      (fun p : ℕ × List Bool => ProbOracleComp.sample (BitString.sampleList (t * p.1))) :=
    (show ComputableInPolyTime (fun p : ℕ × List Bool => t * p.1)
      (encProd encUnary encBits) encUnary by fun_prop).sampleList.isOraclePPTOn
  exact (hsample.bind_with
    (hrun.map (ComputableInPolyTime.fst encBool (multiKeyCacheEncoding t)))).isOraclePPT

/-! ### Concrete multi-key hybrid advantage bounds -/

/-- Summing uniform per-hybrid advantage bounds over `j < t` incurs loss `t`. -/
theorem advantage_prfMultiRealGame_prfMultiIdealGame_le_mul
    {family : List Bool → List Bool → List Bool}
    (hlength : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (t n : ℕ) (adversary : MultiKeyDistinguisher t) {bound : ℝ≥0}
    (hbound : ∀ j < t,
      Game.advantage
        (ProbComp.eval (prfRealGame id family (prfMultiReduction family t j adversary) n))
        (ProbComp.eval (prfIdealGame id id (prfMultiReduction family t j adversary) n)) ≤
        bound) :
    Game.advantage (ProbComp.eval (prfMultiRealGame family t adversary n))
      (ProbComp.eval (prfMultiIdealGame t adversary n)) ≤ (t : ℝ≥0) * bound := by
  refine (advantage_prfMultiRealGame_prfMultiIdealGame_le hlength adversary n).trans ?_
  calc ∑ j ∈ Finset.range t,
        Game.advantage
          (ProbComp.eval (prfRealGame id family (prfMultiReduction family t j adversary) n))
          (ProbComp.eval (prfIdealGame id id (prfMultiReduction family t j adversary) n))
      ≤ ∑ _j ∈ Finset.range t, bound :=
        Finset.sum_le_sum fun j hj => hbound j (Finset.mem_range.mp hj)
    _ = (t : ℝ≥0) * bound := by
        simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- With `t = 0` keys, the multi-key real and ideal PRF experiments have zero advantage. -/
theorem advantage_prfMultiRealGame_zero_keys
    {family : List Bool → List Bool → List Bool}
    (hlength : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (n : ℕ) (adversary : MultiKeyDistinguisher 0) :
    Game.advantage (ProbComp.eval (prfMultiRealGame family 0 adversary n))
      (ProbComp.eval (prfMultiIdealGame 0 adversary n)) = 0 := by
  apply le_antisymm _ bot_le
  have h := advantage_prfMultiRealGame_prfMultiIdealGame_le_mul hlength 0 n adversary
    (bound := 0) fun _ hj => by simp at hj
  simpa using h

/-- Concrete `Game.IndistinguishableWithin` bound under `Game.WithinQueries`, losing a factor
of `t`. -/
theorem indistinguishableWithin_multiKey_withinQueries
    {family : List Bool → List Bool → List Bool}
    (hlength : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (t : ℕ) {ε : ℕ → ℕ → ℝ≥0}
    (hPRF : Game.IndistinguishableWithin
      (fun a n => ProbComp.eval (prfRealGame id family a n))
      (fun a n => ProbComp.eval (prfIdealGame id id a n))
      Game.WithinQueries ε) :
    Game.IndistinguishableWithin
      (fun a n => ProbComp.eval (prfMultiRealGame family t a n))
      (fun a n => ProbComp.eval (prfMultiIdealGame t a n))
      Game.WithinQueries (fun n q => (t : ℝ≥0) * ε n q) := by
  intro n q adversary hq
  refine advantage_prfMultiRealGame_prfMultiIdealGame_le_mul hlength t n adversary fun j _ => ?_
  exact hPRF n q (prfMultiReduction family t j adversary)
    (isQueryBounded_prfMultiReduction family t j n q adversary hq)

/-! ### Explicit polynomial reduction schedules and `WithinTimeAndQueries` bounds -/

/-- Any strict oracle-PPT `t`-key adversary admits one common polynomially bounded
`WithinOracleTime` schedule `T_red` covering all `t` hybrid reductions
`prfMultiReduction family t j adversary`. -/
theorem exists_polyBounded_prfMultiReduction
    {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun pair => family pair.1 pair.2)
      (encProd encBits encBits) encBits)
    (t : ℕ) {adversary : MultiKeyDistinguisher t} (hadversary : IsOraclePPT encBool adversary) :
    ∃ T_red : ℕ → ℕ → ℕ,
      PolyBounded (fun p : ℕ × ℕ => p.1 + p.2) (Function.uncurry T_red) ∧
      ∀ j < t, ∀ n, Game.WithinOracleTime encBool n (T_red n 0)
        (prfMultiReduction family t j adversary) := by
  have hex : ∀ j < t, ∃ c d : ℕ,
      ComputesOracleInTime encBool (fun n m => c * (n + m + 1) ^ d)
        (prfMultiReduction family t j adversary) := by
    intro j _
    obtain ⟨T₀, hT₀pb, hT₀⟩ := isOraclePPT_iff_exists_polyBounded_computesOracleInTime.mp
      (isOraclePPT_prfMultiReduction_of_polyTime hpoly t j hadversary)
    obtain ⟨c₀, d₀, hle₀⟩ := hT₀pb.exists_le
    exact ⟨c₀, d₀, hT₀.mono fun n m => hle₀ (n, m)⟩
  choose cj dj hTj using hex
  let C : ℕ := (Finset.range t).sup fun j => if hj : j < t then cj j hj else 0
  let D : ℕ := (Finset.range t).sup fun j => if hj : j < t then dj j hj else 0
  refine ⟨fun n m => C * (n + m + 1) ^ D, PolyBounded.of_forall_le C D (fun _ => le_rfl),
    fun j hj n => ?_⟩
  refine ⟨fun n' m' => cj j hj * (n' + m' + 1) ^ dj j hj, ?_, hTj j hj⟩
  have hC : cj j hj ≤ C := by
    simpa [hj] using Finset.le_sup (f := fun i => if hi : i < t then cj i hi else 0)
      (Finset.mem_range.mpr hj)
  have hD : dj j hj ≤ D := by
    simpa [hj] using Finset.le_sup (f := fun i => if hi : i < t then dj i hi else 0)
      (Finset.mem_range.mpr hj)
  intro m hm
  dsimp only at hm
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)).trans
    (Nat.mul_le_mul hC (Nat.pow_le_pow_right (Nat.succ_pos _) hD))

/-- Specialization of `exists_polyBounded_prfMultiReduction` when the adversary supplies an
explicit polynomially bounded `ComputesOracleInTime` schedule. -/
theorem exists_polyBounded_prfMultiReduction_of_computesOracleInTime
    {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun pair => family pair.1 pair.2)
      (encProd encBits encBits) encBits)
    (t : ℕ) {adversary : MultiKeyDistinguisher t} {T : ℕ → ℕ → ℕ}
    (hTpb : PolyBounded (fun p : ℕ × ℕ => p.1 + p.2) (Function.uncurry T))
    (hT : ComputesOracleInTime encBool T adversary) :
    ∃ T_red : ℕ → ℕ → ℕ,
      PolyBounded (fun p : ℕ × ℕ => p.1 + p.2) (Function.uncurry T_red) ∧
      ∀ j < t, ∀ n, Game.WithinOracleTime encBool n (T_red n 0)
        (prfMultiReduction family t j adversary) :=
  exists_polyBounded_prfMultiReduction hpoly t (hT.isOraclePPT hTpb)

/-- **Concrete `(t, q, ε)` multi-key PRF security** from `WithinTimeAndQueries` base PRF
security, giving one explicit polynomial schedule `T_red` covering every hybrid reduction. -/
theorem advantage_le_multiKey_of_withinTimeAndQueries
    {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun pair => family pair.1 pair.2)
      (encProd encBits encBits) encBits)
    (hlength : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (t : ℕ) {ε : ℕ → ℕ × ℕ → ℝ≥0}
    (hPRF : Game.IndistinguishableWithin
      (fun a n => ProbComp.eval (prfRealGame id family a n))
      (fun a n => ProbComp.eval (prfIdealGame id id a n))
      (Game.WithinTimeAndQueries encBool) ε)
    {adversary : MultiKeyDistinguisher t} (hadversary : IsOraclePPT encBool adversary) :
    ∃ T_red : ℕ → ℕ → ℕ,
      PolyBounded (fun p : ℕ × ℕ => p.1 + p.2) (Function.uncurry T_red) ∧
      ∀ n q, (adversary n []).IsQueryBounded q →
        Game.advantage (ProbComp.eval (prfMultiRealGame family t adversary n))
          (ProbComp.eval (prfMultiIdealGame t adversary n)) ≤
          (t : ℝ≥0) * ε n (T_red n 0, q) := by
  obtain ⟨T_red, hTredPb, hWithin⟩ := exists_polyBounded_prfMultiReduction hpoly t hadversary
  refine ⟨T_red, hTredPb, fun n q hq => ?_⟩
  refine advantage_prfMultiRealGame_prfMultiIdealGame_le_mul hlength t n adversary fun j hj => ?_
  exact hPRF n (T_red n 0, q) (prfMultiReduction family t j adversary)
    ⟨hWithin j hj n, isQueryBounded_prfMultiReduction family t j n q adversary hq⟩

/-- **Concrete `Game.IndistinguishableWithin` multi-key PRF bound** combining adversary
`WithinTimeAndQueries` resources with a specified reduction runtime `redTime`. -/
theorem indistinguishableWithin_multiKey_of_withinTimeAndQueries
    {family : List Bool → List Bool → List Bool}
    (hlength : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (t : ℕ) {ε : ℕ → ℕ × ℕ → ℝ≥0}
    (hPRF : Game.IndistinguishableWithin
      (fun a n => ProbComp.eval (prfRealGame id family a n))
      (fun a n => ProbComp.eval (prfIdealGame id id a n))
      (Game.WithinTimeAndQueries encBool) ε)
    (redTime : ℕ → ℕ × ℕ → ℕ) :
    Game.IndistinguishableWithin
      (fun a n => ProbComp.eval (prfMultiRealGame family t a n))
      (fun a n => ProbComp.eval (prfMultiIdealGame t a n))
      (fun n r a => Game.WithinTimeAndQueries encBool n r a ∧
        ∀ j < t, Game.WithinOracleTime encBool n (redTime n r)
          (prfMultiReduction family t j a))
      (fun n r => (t : ℝ≥0) * ε n (redTime n r, r.2)) := by
  intro n r adversary ⟨⟨_, hq⟩, hred⟩
  refine advantage_prfMultiRealGame_prfMultiIdealGame_le_mul hlength t n adversary fun j hj => ?_
  exact hPRF n (redTime n r, r.2) (prfMultiReduction family t j adversary)
    ⟨hred j hj, isQueryBounded_prfMultiReduction family t j n r.2 adversary hq⟩

/-! ### Asymptotic recovery -/

/-- Recover asymptotic single-key `PseudorandomFunction family` from concrete
`WithinTimeAndQueries` PRF security via `Game.Indistinguishable.of_timeAndQueryBounded`. -/
theorem pseudorandomFunction_of_concrete
    {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun pair => family pair.1 pair.2)
      (encProd encBits encBits) encBits)
    (hlength : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {ε : ℕ → ℕ × ℕ → ℝ≥0}
    (hPRF : Game.IndistinguishableWithin
      (fun a n => ProbComp.eval (prfRealGame id family a n))
      (fun a n => ProbComp.eval (prfIdealGame id id a n))
      (Game.WithinTimeAndQueries encBool) ε)
    (hneg : ∀ T Q : ℕ → ℕ, PolynomiallyBounded T → PolynomiallyBounded Q →
      Negligible (fun n => ε n (T n, Q n))) :
    PseudorandomFunction family := by
  refine ⟨hpoly, fun key query hq => hlength key query hq, ?_⟩
  exact Game.Indistinguishable.of_timeAndQueryBounded ε hPRF hneg

/-- Recover `PseudorandomFunction.multiKey_constantCount` directly from concrete
`WithinTimeAndQueries` PRF security via the concrete multi-key bound. -/
theorem multiKey_constantCount_of_concrete
    {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun pair => family pair.1 pair.2)
      (encProd encBits encBits) encBits)
    (hlength : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {ε : ℕ → ℕ × ℕ → ℝ≥0}
    (hPRF : Game.IndistinguishableWithin
      (fun a n => ProbComp.eval (prfRealGame id family a n))
      (fun a n => ProbComp.eval (prfIdealGame id id a n))
      (Game.WithinTimeAndQueries encBool) ε)
    (hneg : ∀ T Q : ℕ → ℕ, PolynomiallyBounded T → PolynomiallyBounded Q →
      Negligible (fun n => ε n (T n, Q n)))
    (t : ℕ) :
    Game.Indistinguishable
      (fun adversary n => ProbComp.eval (prfMultiRealGame family t adversary n))
      (fun adversary n => ProbComp.eval (prfMultiIdealGame t adversary n))
      (IsOraclePPT encBool) := by
  intro adversary hadversary
  obtain ⟨Q, hQpb, hQ⟩ := IsOraclePPT.exists_computable_queryBound hadversary
  obtain ⟨T_red, hTredPb, hadv⟩ :=
    advantage_le_multiKey_of_withinTimeAndQueries hpoly hlength t hPRF hadversary
  have hTpb : PolynomiallyBounded (fun n => T_red n 0) := by
    obtain ⟨c, d, hle⟩ := hTredPb.exists_le
    exact polynomiallyBounded_iff_le.mpr
      ⟨c, d, fun n => by simpa only [Function.uncurry, Nat.add_zero] using hle (n, 0)⟩
  have hnegl : Negligible (fun n => (t : ℝ≥0) * ε n (T_red n 0, Q n)) :=
    (hneg _ _ hTpb hQpb.polynomiallyBounded).polynomiallyBounded_mul (PolynomiallyBounded.const t)
  exact negligible_of_le hnegl fun n => hadv n (Q n) (hQ.2 n []).1

end Cslib.Crypto
