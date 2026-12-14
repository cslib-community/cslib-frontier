/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.Oracle.Time.Basic
public import CslibFrontier.Crypto.Computational.PseudorandomFunction.NMAC
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Probabilistic.Oracle.QueryBounds
import CslibFrontier.Computability.Probabilistic.Oracle.Time
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Foundations.Data.BitString.List.LowBits
import CslibFrontier.Foundations.Data.BitString.List.Rows
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.QueryCount.Congr
import CslibFrontier.Languages.Probabilistic.Traverse.SupportWith
import CslibFrontier.Probability.BitString
import CslibFrontier.Probability.BitString.List
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete Security, Machine Realizations, and Sharpness Attacks for NMAC

Concrete security surfaces, boundary collapses, uniform computational and explicit-time halting
reduction packages, and necessity/sharpness attacks complementing
`CslibFrontier.Crypto.Computational.PseudorandomFunction.NMAC` ([BonehShoup2023], v0.6,
Section 6.5.1.2, Theorem 6.7 and Equation (6.20), pp. 233–234):

1. **Concrete error surface and boundary collapses:** `PRF.nmacConcreteError` packages the exact
   Equation (6.20) bound
   `εOuter + (dyadicSize (ℓ + 1) * dyadicSize Q * εInner + Q.choose 2 / 2 ^ n)`.
   Three sharp regimes avoid unnecessary cascade/birthday loss:
   * `PRF.advantage_nmac_zero_eq`: at `n = 0`, every valid output collapses to `[]`, giving exact
     `0` advantage for arbitrary adversaries and query caps.
   * `PRF.advantage_nmac_le_outer_of_queryBounded_one` and
     `PRF.advantage_nmac_le_outer_of_zero_blocks`: when `A` makes at most `1` query or when
     `ℓ n = 0 ∨ width n = 0`, at most one valid digest is queried so no collision can occur,
     eliminating both the `inner` cascade term and the birthday term completely.
2. **Concrete security & explicit `(T, Q)` machine-time reductions:**
   * `PRF.indistinguishableWithin_nmac_withinQueries`: query-bounded `Game.WithinQueries`
     concrete security proved directly from internally verified `IsQueryBounded` bounds on `outer`
     and `inner` (no caller-supplied `hwithin` assumption; per `#5285`, `Game.WithinQueries` leaves
     runtime and finite control unbounded, so positive `εF` premises apply to information-theoretic
     `q`-wise unpredictable families).
   * `PRF.exists_prfReductions_nmac_of_queryBound`, `PRF.exists_prfReductions_nmac`, and
     `PRF.exists_computesOracleInTimeAndQueries_nmacReductions`: extract explicit `outer` and
     `inner` PRF distinguishers with internally verified `IsOraclePPT`, `IsQueryBounded`, and
     polynomial `ComputesOracleInTimeAndQueries` halting `MultiTapePTM` witnesses alongside the
     concrete `PRF.nmacConcreteError` inequality.
3. **Necessity, linearity, and universal birthday separations:**
   * `PRF.widthGuardedFamily` + `PRF.nmacLengthDistinguisher`: preserves
     `PseudorandomFunctionOver width id` for any secure base PRF `F`, yet achieves `1`-query
     `IsOraclePPT` advantage `= 1` whenever `width n < n`, proving necessity of `n ≤ width n`.
   * `PRF.nmacXorFamily` + `PRF.nmacXorDistinguisher`: achieves exact `0` NMAC advantage at `Q ≤ 1`
     query while breaking with `IsOraclePPT` `2`-query advantage `1 - 2 ^ (-n)` at `Q = 2`.
   * `PRF.nmacCascadeCollisionDistinguisher`: makes `3 * (2 ^ n + 1)` valid distinct queries for
     `1 ≤ n ≤ width n` and `3 ≤ ℓ n`, achieving advantage at least `1 - 2 ^ (-n)` against
     **every** length-preserving base family `F` (even an ideal PRF), proving that the
     chaining-state collision floor cannot be eliminated by strengthening `F`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 6.5.1.2 (Figure 6.5b, Theorem 6.7, and Equation (6.20),
  pp. 233–234).
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal

namespace PRF

/-! ### 1. Concrete Error Surface and Sharp Boundary Collapses -/

section ConcreteBounds

/-- Concrete NMAC distinguishing error matching Equation (6.20) of [BonehShoup2023]
(Theorem 6.7, p. 234) with the fair-coin dyadic sampling factor `dyadicSize (ℓ + 1) * dyadicSize Q`
and exact unordered collision-pair count `Q.choose 2`. -/
@[expose] noncomputable def nmacConcreteError (ℓ Q n : ℕ) (εOuter εInner : ℝ≥0) : ℝ≥0 :=
  εOuter + ((dyadicSize (ℓ + 1) * dyadicSize Q : ℕ) * εInner +
    (Q.choose 2 : ℝ≥0) / (2 : ℝ≥0) ^ n)

private theorem eval_hashThenPRFWordIdealRun_zero_map_fst (width ℓ : ℕ → ℕ)
    (A : OracleDistinguisher) :
    (ProbComp.eval (hashThenPRFWordIdealRun id (boundedBlockWordValid width ℓ) A (0, []))).map
        Prod.fst =
      ProbComp.eval ((A 0 []).run fun _ => pure []) := by
  let valid0 := boundedBlockWordValid width ℓ 0
  let oracle : Unit × List Bool → StateT (List (List Bool × List Bool)) PMF (List Bool) :=
    fun req s => ProbComp.eval (cachedRandomFunctionOracle valid0 0 req.2 s)
  let oracle' : Unit × List Bool → StateT Unit PMF (List Bool) := fun _ _ => PMF.pure ([], ())
  have hstep : ∀ (q : Unit × List Bool) (s : List (List Bool × List Bool)),
      (∀ e ∈ s, e.2 = []) →
      ∀ a s', (a, s') ∈ (oracle q s).support → a = [] ∧ ∀ e ∈ s', e.2 = [] := by
    intro q s hs a s' hp
    by_cases hv : valid0 q.2 = true
    · simp only [oracle, cachedRandomFunctionOracle, cachedSamplerOracle, hv, ↓reduceIte,
        ProbComp.eval_memoize, RandomOracle.mem_support_memoize_iff] at hp
      rcases hp with ⟨hlook, rfl⟩ | ⟨_, hSample, rfl⟩
      · rcases List.lookup_eq_some_iff.mp hlook with ⟨as, bs, rfl, _⟩
        exact ⟨hs (q.2, a) (by simp), hs⟩
      · have ha : a = [] := List.length_eq_zero_iff.mp
          (BitString.length_of_mem_support_uniformList
            (by simpa only [BitString.eval_sampleList] using hSample))
        exact ⟨ha, fun e he => (List.mem_cons.mp he).elim (· ▸ ha) (hs e)⟩
    · simp only [oracle, cachedRandomFunctionOracle, cachedSamplerOracle, hv,
        Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, PMF.mem_support_pure_iff,
        Prod.ext_iff] at hp
      rcases hp with ⟨rfl, rfl⟩
      exact ⟨rfl, hs⟩
  have hsim := ProbOracleComp.runWith_map_fst_simulation_of_invariant oracle oracle'
    (fun _ => PMF.pure ()) (fun s => ∀ e ∈ s, e.2 = [])
    (fun q s hs a s' hp => (hstep q s hs a s' hp).2)
    (fun q s hs => by
      simp only [PMF.pure_map, PMF.pure_bind, oracle']
      refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure ([], ())) fun p hp => ?_).trans
        (PMF.bind_const _ _)
      obtain ⟨ha, _⟩ := hstep q s hs p.1 p.2 hp
      simp [ha])
    (A 0 []) [] (fun _ h => by contradiction)
  rw [hashThenPRFWordIdealRun, ProbOracleComp.eval_runState]
  change (ProbOracleComp.runWith oracle (A 0 []) []).map Prod.fst = _
  rw [hsim, PMF.pure_bind]
  rw [ProbOracleComp.runWith_pure_state (fun _ => ([] : List Bool)) (A 0 []) (),
    PMF.map_comp, ProbOracleComp.eval_run_eq_evalWith]
  simp [Function.comp_def, Probability.PMF.map_id']

/-- **Exact zero-level collapse (`n = 0`):** at security parameter `0`, NMAC's real and ideal
games both answer every valid query with `[]`, giving exact `0` advantage for every base length
property `hLen` and arbitrary adversary `A`. -/
theorem advantage_nmac_zero_eq {width ℓ : ℕ → ℕ} {F : List Bool → List Bool → List Bool}
    (hLen : ∀ key block, block.length = width key.length → (F key block).length = key.length)
    (A : OracleDistinguisher) :
    let valid := boundedBlockWordValid width ℓ
    Game.advantage
        (ProbComp.eval (hashThenPRFWordRealGame id valid (nmacDigest width F) F A 0))
        ((ProbComp.eval (hashThenPRFWordIdealRun id valid A (0, []))).map Prod.fst) =
      0 := by
  intro valid
  have hreal :
      ProbComp.eval (hashThenPRFWordRealGame id valid (nmacDigest width F) F A 0) =
        ProbComp.eval ((A 0 []).run fun _ => pure []) := by
    simp only [hashThenPRFWordRealGame, id_eq, ProbComp.eval_bind, BitString.eval_sampleList]
    refine (PMF.bind_congr_on_support _ _ _ fun hashKey hh => ?_).trans (PMF.bind_const _ _)
    refine (PMF.bind_congr_on_support _ _ _ fun prfKey hf => ?_).trans (PMF.bind_const _ _)
    have hhk : hashKey.length = 0 := BitString.length_of_mem_support_uniformList hh
    have hfk : prfKey.length = 0 := BitString.length_of_mem_support_uniformList hf
    apply congrArg (fun oracle => ProbComp.eval ((A 0 []).run oracle))
    funext req
    by_cases hv : valid 0 req.2 = true
    · have hdl : (nmacDigest width F 0 hashKey req.2).length = width prfKey.length := by
        simpa only [hfk] using length_nmacDigest hLen (by simp [hhk]) req.2
      have hfl : (F prfKey (nmacDigest width F 0 hashKey req.2)).length = 0 := by
        simpa only [hfk] using hLen prfKey _ hdl
      simp only [hv, ite_true, hashThenPRF, List.length_eq_zero_iff.mp hfl]
    · simp only [hv, Bool.false_eq_true, ite_false]
  rw [hreal, eval_hashThenPRFWordIdealRun_zero_map_fst, Game.advantage_self]

/-- **Single-query boundary collapse (`Q ≤ 1`):** any `1`-query adversary observes at most one
valid query in `hashThenPRFWordIdealQueries`, so no digest collision can occur and NMAC's advantage
is bounded directly by the outer PRF reduction without any inner cascade or birthday loss. -/
theorem advantage_nmac_le_outer_of_queryBounded_one {width ℓ : ℕ → ℕ}
    {F : List Bool → List Bool → List Bool}
    (hLen : ∀ key block, block.length = width key.length → (F key block).length = key.length)
    (A : OracleDistinguisher) (n : ℕ) (hQ : (A n []).IsQueryBounded 1) (hFits : n ≤ width n) :
    let valid := boundedBlockWordValid width ℓ
    let outer := hashThenPRFWordReduction id id valid (nmacDigest width F) A
    Game.advantage
        (ProbComp.eval (hashThenPRFWordRealGame id valid (nmacDigest width F) F A n))
        ((ProbComp.eval (hashThenPRFWordIdealRun id valid A (n, []))).map Prod.fst) ≤
      Game.advantage (ProbComp.eval (prfRealGame width F outer n))
        (ProbComp.eval (prfIdealGame width id outer n)) := by
  intro valid outer
  have hDigestWidth (key msg : List Bool) (hk : key.length = n) :
      (nmacDigest width F n key msg).length = width n :=
    length_nmacDigest hLen (hk.trans_le hFits) msg
  have hAdd := advantage_hashThenPRFWord_le_add_multiQuery (keyLen := id) (outLen := id) valid
    (nmacDigest width F) F n (fun key msg hk _ => hDigestWidth key msg hk)
    (fun key hashKey msg hk hh _ =>
      hk ▸ (hLen key _ (hk.symm ▸ hDigestWidth hashKey msg hh)).le) A
  have hZero :
      UHF.multiQueryGame (fun k => pure k) (fun k _ => valid k)
        (hashThenPRFWordHash id width (nmacDigest width F))
        (fun p => hashThenPRFWordIdealQueries id valid A (p.1, [])) n = PMF.pure false := by
    simp only [UHF.multiQueryGame, Game.withSetup, ProbComp.eval_pure, ProbComp.eval_bind,
      ProbComp.eval_uniform, PMF.pure_bind]
    refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun ms hms => ?_).trans
      (PMF.bind_const _ _)
    have hlen := length_le_of_mem_support_hashThenPRFWordIdealQueries hQ hms
    have hfalse (key : BitString n) :
        decide (∃ m ∈ ms, ∃ m' ∈ ms, m ≠ m' ∧ valid n m = true ∧ valid n m' = true ∧
          hashThenPRFWordHash id width (nmacDigest width F) n n key m =
            hashThenPRFWordHash id width (nmacDigest width F) n n key m') = false :=
      decide_eq_false (fun ⟨u, hu, v, hv, hne, _⟩ => by
        cases ms with
        | nil => simp at hu
        | cons x xs =>
          cases xs with
          | nil =>
            simp only [List.mem_singleton] at hu hv
            exact hne (hu.trans hv.symm)
          | cons _ _ => simp at hlen)
    simp only [hfalse, PMF.bind_const]
  simpa only [hZero, Game.succProbability, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
    ENNReal.toNNReal_zero, add_zero] using hAdd

/-- **Trivial-domain boundary collapse (`ℓ n = 0 ∨ width n = 0`):** when only the empty word `[]`
is valid under `boundedBlockWordValid width ℓ n`, no collision pair exists regardless of query
count, eliminating the inner cascade and birthday terms completely. -/
theorem advantage_nmac_le_outer_of_zero_blocks {width ℓ : ℕ → ℕ}
    {F : List Bool → List Bool → List Bool}
    (hLen : ∀ key block, block.length = width key.length → (F key block).length = key.length)
    (A : OracleDistinguisher) (n : ℕ) (hZ : ℓ n = 0 ∨ width n = 0) (hFits : n ≤ width n) :
    let valid := boundedBlockWordValid width ℓ
    let outer := hashThenPRFWordReduction id id valid (nmacDigest width F) A
    Game.advantage
        (ProbComp.eval (hashThenPRFWordRealGame id valid (nmacDigest width F) F A n))
        ((ProbComp.eval (hashThenPRFWordIdealRun id valid A (n, []))).map Prod.fst) ≤
      Game.advantage (ProbComp.eval (prfRealGame width F outer n))
        (ProbComp.eval (prfIdealGame width id outer n)) := by
  intro valid outer
  have hDigestWidth (key msg : List Bool) (hk : key.length = n) :
      (nmacDigest width F n key msg).length = width n :=
    length_nmacDigest hLen (hk.trans_le hFits) msg
  have hAdd := advantage_hashThenPRFWord_le_add_multiQuery (keyLen := id) (outLen := id) valid
    (nmacDigest width F) F n (fun key msg hk _ => hDigestWidth key msg hk)
    (fun key hashKey msg hk hh _ =>
      hk ▸ (hLen key _ (hk.symm ▸ hDigestWidth hashKey msg hh)).le) A
  have hSub : ∀ d ∈ (ProbComp.eval (pure n : ProbComp ℕ)).support, ∀ u v,
      (fun k _ => valid k) n d u = true → (fun k _ => valid k) n d v = true → u = v := by
    intro _ _ u v hu hv
    have hu' := boundedBlockWordValid_spec.mp hu
    have hv' := boundedBlockWordValid_spec.mp hv
    rcases hZ with hℓ0 | hw0
    · rw [hℓ0, Nat.zero_mul, Nat.le_zero, List.length_eq_zero_iff] at hu' hv'
      exact hu'.2.trans hv'.2.symm
    · rw [hw0, Nat.zero_dvd, List.length_eq_zero_iff] at hu' hv'
      exact hu'.1.trans hv'.1.symm
  have hZero := UHF.multiQueryGame_eq_pure_false_of_subsingleton_valid (fun k => pure k)
    (fun k _ => valid k) (hashThenPRFWordHash id width (nmacDigest width F))
    (fun p => hashThenPRFWordIdealQueries id valid A (p.1, [])) n hSub
  simpa only [hZero, Game.succProbability, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
    ENNReal.toNNReal_zero, add_zero] using hAdd

end ConcreteBounds

/-! ### 2. Concrete `Game.WithinQueries` Security and Computational Reductions -/

section ConcreteReductions

/-- **Query-bounded concrete NMAC security (`Game.WithinQueries`):** if `F` satisfies concrete
query-bounded PRF indistinguishability `(Game.WithinQueries, εF)`, then NMAC satisfies concrete
`(Game.WithinQueries, nmacConcreteError)` security without any external `hwithin` assumption
(`outer` and `inner` query bounds are proved internally).

Resource caveat (`#5285`): `Game.WithinQueries` bounds only the oracle query budget on empty
auxiliary input `[]`, leaving runtime and finite-control description size unbounded; positive
`(Game.WithinQueries, εF)` premises therefore cover information-theoretic `q`-wise
unpredictable/independent families, while uniform computational `F` uses
`exists_prfReductions_nmac` and `exists_computesOracleInTimeAndQueries_nmacReductions` below. -/
theorem indistinguishableWithin_nmac_withinQueries {width ℓ : ℕ → ℕ}
    {F : List Bool → List Bool → List Bool} {εF : ℕ → ℕ → ℝ≥0}
    (hLen : ∀ key block, block.length = width key.length → (F key block).length = key.length)
    (hFits : ∀ n, n ≤ width n)
    (hF : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGame width F B n))
      (fun B n => ProbComp.eval (prfIdealGame width id B n))
      Game.WithinQueries εF) :
    let valid := boundedBlockWordValid width ℓ
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (hashThenPRFWordRealGame id valid (nmacDigest width F) F A n))
      (fun A n => (ProbComp.eval (hashThenPRFWordIdealRun id valid A (n, []))).map Prod.fst)
      Game.WithinQueries (fun n q => nmacConcreteError (ℓ n) q n (εF n q) (εF n q)) := by
  intro valid n q A hQ
  have hQ' : (A n []).IsQueryBounded q := hQ
  have hOuter : Game.WithinQueries n q
      (hashThenPRFWordReduction id id valid (nmacDigest width F) A) :=
    isQueryBounded_hashThenPRFWordReduction id id valid (nmacDigest width F) hQ'
  have hInner : Game.WithinQueries n q
      (UHF.cascadeMultiQueryReduction width ℓ (fun _ => q) valid F
        (fun p => hashThenPRFWordIdealQueries id valid A (p.1, []))) :=
    UHF.isQueryBounded_cascadeMultiQueryReduction width ℓ (fun _ => q) valid F _ n []
  have hNmac := advantage_nmac_le (width := width) (ℓ := ℓ) (Q := fun _ => q) hLen A n hQ'
    (hFits n)
  exact hNmac.trans (add_le_add (hF n q _ hOuter)
    (add_le_add (mul_le_mul_of_nonneg_left (hF n q _ hInner) (Nat.cast_nonneg _)) le_rfl))

/-- **Parameterized concrete NMAC reduction package for a computable query schedule `Q`:** given a
computable polynomial-time query bound `Q` on `A`, produces explicit uniform `outer` and `inner`
base-PRF distinguishers carrying `IsOraclePPT encBool` certificates, `(Q n)` query bounds, and the
exact `nmacConcreteError` advantage inequality. -/
private theorem nmacReductions_core {width ℓ Q : ℕ → ℕ}
    {F : List Bool → List Bool → List Bool} {A : OracleDistinguisher}
    (hWidth : ComputableInPolyTime width encUnary encUnary)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hQ : ComputableInPolyTime Q encUnary encUnary)
    (hLen : ∀ key block, block.length = width key.length → (F key block).length = key.length)
    (hEval : ComputableInPolyTime (fun p : List Bool × List Bool => F p.1 p.2)
      (encProd encBits encBits) encBits)
    (hFits : ∀ n, n ≤ width n)
    (hA : IsOraclePPT encBool A)
    (hAq : ∀ n, (A n []).IsQueryBounded (Q n)) :
    let valid := boundedBlockWordValid width ℓ
    let outer := hashThenPRFWordReduction id id valid (nmacDigest width F) A
    let inner := UHF.cascadeMultiQueryReduction width ℓ Q valid F
      (fun p => hashThenPRFWordIdealQueries id valid A (p.1, []))
    IsOraclePPT encBool outer ∧ IsOraclePPT encBool inner ∧
    ∀ n,
      Game.advantage
          (ProbComp.eval (hashThenPRFWordRealGame id valid (nmacDigest width F) F A n))
          ((ProbComp.eval (hashThenPRFWordIdealRun id valid A (n, []))).map Prod.fst) ≤
        nmacConcreteError (ℓ n) (Q n) n
          (Game.advantage (ProbComp.eval (prfRealGame width F outer n))
            (ProbComp.eval (prfIdealGame width id outer n)))
          (Game.advantage (ProbComp.eval (prfRealGame width F inner n))
            (ProbComp.eval (prfIdealGame width id inner n))) := by
  intro valid outer inner
  have hValid := computableInPolyTime_boundedBlockWordValid hWidth hℓ
  have hCollect : IsPPTOn (encProd encUnary encUnary) (encList encBits)
      (fun p => hashThenPRFWordIdealQueries id valid A (p.1, [])) :=
    (isPPTOn_hashThenPRFWordIdealQueries (valid := valid) (outLen := id) .id' hValid hA).preprocess
      (input := encProd encUnary encUnary) (prepare := fun p : ℕ × ℕ => (p.1, [])) (by fun_prop)
  exact ⟨isOraclePPT_hashThenPRFWordReduction .id' .id' hValid
      (computableInPolyTime_nmacDigest hWidth hLen hEval) hA,
    UHF.isOraclePPT_cascadeMultiQueryReduction hWidth hℓ hQ hValid hLen hEval hCollect,
    fun n => advantage_nmac_le hLen A n (hAq n) (hFits n)⟩

theorem exists_prfReductions_nmac_of_queryBound {width ℓ Q : ℕ → ℕ}
    {F : List Bool → List Bool → List Bool} {A : OracleDistinguisher}
    (hWidth : ComputableInPolyTime width encUnary encUnary)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hQ : ComputableInPolyTime Q encUnary encUnary)
    (hLen : ∀ key block, block.length = width key.length → (F key block).length = key.length)
    (hEval : ComputableInPolyTime (fun p : List Bool × List Bool => F p.1 p.2)
      (encProd encBits encBits) encBits)
    (hFits : ∀ n, n ≤ width n)
    (hA : IsOraclePPT encBool A)
    (hAq : ∀ n, (A n []).IsQueryBounded (Q n)) :
    let valid := boundedBlockWordValid width ℓ
    ∃ outer inner : OracleDistinguisher,
      IsOraclePPT encBool outer ∧ IsOraclePPT encBool inner ∧
      (∀ n, (outer n []).IsQueryBounded (Q n)) ∧
      (∀ n, (inner n []).IsQueryBounded (Q n)) ∧
      ∀ n,
        Game.advantage
            (ProbComp.eval (hashThenPRFWordRealGame id valid (nmacDigest width F) F A n))
            ((ProbComp.eval (hashThenPRFWordIdealRun id valid A (n, []))).map Prod.fst) ≤
          nmacConcreteError (ℓ n) (Q n) n
            (Game.advantage (ProbComp.eval (prfRealGame width F outer n))
              (ProbComp.eval (prfIdealGame width id outer n)))
            (Game.advantage (ProbComp.eval (prfRealGame width F inner n))
              (ProbComp.eval (prfIdealGame width id inner n))) := by
  obtain ⟨hoPPT, hiPPT, hAdv⟩ := nmacReductions_core hWidth hℓ hQ hLen hEval hFits hA hAq
  exact ⟨_, _, hoPPT, hiPPT,
    fun n => isQueryBounded_hashThenPRFWordReduction id id _ _ (hAq n),
    fun n => UHF.isQueryBounded_cascadeMultiQueryReduction width ℓ Q _ F _ n [],
    hAdv⟩

/-- **Automatic concrete NMAC reduction package from `IsOraclePPT`:** extracts the adversary's
computable polynomial-time query schedule `Q` and produces `outer` and `inner` carrying both
`IsOraclePPT` and `Q n` query certificates alongside `nmacConcreteError`. -/
theorem exists_prfReductions_nmac {width ℓ : ℕ → ℕ}
    {F : List Bool → List Bool → List Bool} {A : OracleDistinguisher}
    (hWidth : ComputableInPolyTime width encUnary encUnary)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hLen : ∀ key block, block.length = width key.length → (F key block).length = key.length)
    (hEval : ComputableInPolyTime (fun p : List Bool × List Bool => F p.1 p.2)
      (encProd encBits encBits) encBits)
    (hFits : ∀ n, n ≤ width n)
    (hA : IsOraclePPT encBool A) :
    let valid := boundedBlockWordValid width ℓ
    ∃ (Q : ℕ → ℕ) (outer inner : OracleDistinguisher),
      ComputableInPolyTime Q encUnary encUnary ∧ PolynomiallyBounded Q ∧
      IsOraclePPT encBool outer ∧ IsOraclePPT encBool inner ∧
      (∀ n, (outer n []).IsQueryBounded (Q n)) ∧
      (∀ n, (inner n []).IsQueryBounded (Q n)) ∧
      ∀ n,
        Game.advantage
            (ProbComp.eval (hashThenPRFWordRealGame id valid (nmacDigest width F) F A n))
            ((ProbComp.eval (hashThenPRFWordIdealRun id valid A (n, []))).map Prod.fst) ≤
          nmacConcreteError (ℓ n) (Q n) n
            (Game.advantage (ProbComp.eval (prfRealGame width F outer n))
              (ProbComp.eval (prfIdealGame width id outer n)))
            (Game.advantage (ProbComp.eval (prfRealGame width F inner n))
              (ProbComp.eval (prfIdealGame width id inner n))) := by
  obtain ⟨Q, hQc, hQp, hQb⟩ := hA.exists_computable_queryBound
  obtain ⟨outer, inner, hoPPT, hiPPT, hoQ, hiQ, hAdv⟩ :=
    exists_prfReductions_nmac_of_queryBound hWidth hℓ hQc hLen hEval hFits hA fun n =>
      (hQb n []).1
  exact ⟨Q, outer, inner, hQc, hQp, hoPPT, hiPPT, hoQ, hiQ, hAdv⟩

/-- **Explicit `(T, Q)` halting `MultiTapePTM` NMAC reductions:** from any adversary `A` realized
by a halting oracle machine `ComputesOracleInTime encBool TA A` with polynomially bounded `TA`,
extracts polynomial step schedules `Tout`, `Tin`, query schedule `Q`, and `outer`, `inner`
realizing `ComputesOracleInTimeAndQueries` alongside the concrete `nmacConcreteError` bound. -/
theorem exists_computesOracleInTimeAndQueries_nmacReductions {width ℓ : ℕ → ℕ}
    {F : List Bool → List Bool → List Bool} {TA : ℕ → ℕ → ℕ} {A : OracleDistinguisher}
    (hWidth : ComputableInPolyTime width encUnary encUnary)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hLen : ∀ key block, block.length = width key.length → (F key block).length = key.length)
    (hEval : ComputableInPolyTime (fun p : List Bool × List Bool => F p.1 p.2)
      (encProd encBits encBits) encBits)
    (hFits : ∀ n, n ≤ width n)
    (hTA : PolyBounded (fun p : ℕ × ℕ => p.1 + p.2) (Function.uncurry TA))
    (hComp : ComputesOracleInTime encBool TA A) :
    let valid := boundedBlockWordValid width ℓ
    ∃ (Q : ℕ → ℕ) (Tout Tin : ℕ → ℕ → ℕ) (outer inner : OracleDistinguisher),
      ComputableInPolyTime Q encUnary encUnary ∧ PolynomiallyBounded Q ∧
      PolyBounded (fun p : ℕ × ℕ => p.1 + p.2) (Function.uncurry Tout) ∧
      PolyBounded (fun p : ℕ × ℕ => p.1 + p.2) (Function.uncurry Tin) ∧
      ComputesOracleInTimeAndQueries encBool Tout (fun n m => Q (n + m)) outer ∧
      ComputesOracleInTimeAndQueries encBool Tin (fun n _ => Q n) inner ∧
      ∀ n,
        Game.advantage
            (ProbComp.eval (hashThenPRFWordRealGame id valid (nmacDigest width F) F A n))
            ((ProbComp.eval (hashThenPRFWordIdealRun id valid A (n, []))).map Prod.fst) ≤
          nmacConcreteError (ℓ n) (Q n) n
            (Game.advantage (ProbComp.eval (prfRealGame width F outer n))
              (ProbComp.eval (prfIdealGame width id outer n)))
            (Game.advantage (ProbComp.eval (prfRealGame width F inner n))
              (ProbComp.eval (prfIdealGame width id inner n))) := by
  have hA : IsOraclePPT encBool A := hComp.isOraclePPT hTA
  obtain ⟨Q, hQc, hQp, hQb⟩ := hA.exists_computable_queryBound
  let valid := boundedBlockWordValid width ℓ
  let outer := hashThenPRFWordReduction id id valid (nmacDigest width F) A
  let inner := UHF.cascadeMultiQueryReduction width ℓ Q valid F
    (fun p => hashThenPRFWordIdealQueries id valid A (p.1, []))
  obtain ⟨hoPPT, hiPPT, hAdv⟩ :=
    nmacReductions_core hWidth hℓ hQc hLen hEval hFits hA fun n => (hQb n []).1
  obtain ⟨Tout, hTout_poly, hTout⟩ :=
    isOraclePPT_iff_exists_polyBounded_computesOracleInTime.mp hoPPT
  obtain ⟨Tin, hTin_poly, hTin⟩ :=
    isOraclePPT_iff_exists_polyBounded_computesOracleInTime.mp hiPPT
  exact ⟨Q, Tout, Tin, outer, inner, hQc, hQp, hTout_poly, hTin_poly,
    ⟨hTout, fun n aux => isQueryBounded_hashThenPRFWordReduction id id valid (nmacDigest width F)
      (hQb n aux).1⟩,
    ⟨hTin, fun n aux => UHF.isQueryBounded_cascadeMultiQueryReduction width ℓ Q valid F _ n aux⟩,
    hAdv⟩

end ConcreteReductions

/-! ### 3. Necessity, Linearity, and Universal Chaining-State Separations -/

section Separations

/-! #### 3a. Necessity of `n ≤ width n` against `1`-query `IsOraclePPT` adversaries -/

/-- Guard a base PRF family `F` to return `[]` whenever its input does not have length
`width key.length`. This preserves `PseudorandomFunctionOver width id` and length preservation on
valid blocks, while exposing out-of-domain digest truncation whenever `width n < n`. -/
@[expose] def widthGuardedFamily (width : ℕ → ℕ)
    (F : List Bool → List Bool → List Bool) (key block : List Bool) : List Bool :=
  if block.length = width key.length then F key block else []

/-- Length preservation on valid `width key.length`-bit blocks transfers unchanged to
`widthGuardedFamily`. -/
theorem length_widthGuardedFamily {width : ℕ → ℕ} {F : List Bool → List Bool → List Bool}
    (hLen : ∀ key block, block.length = width key.length → (F key block).length = key.length) :
    ∀ key block, block.length = width key.length →
      (widthGuardedFamily width F key block).length = key.length := by
  intro key block hb
  simpa only [widthGuardedFamily, hb, ↓reduceIte] using hLen key block hb

/-- `widthGuardedFamily width F` preserves full `PseudorandomFunctionOver width id` security of
any secure base PRF `F` (when `width` is computable in unary polynomial time). -/
theorem pseudorandomFunctionOver_widthGuardedFamily {width : ℕ → ℕ}
    {F : List Bool → List Bool → List Bool}
    (hWidth : ComputableInPolyTime width encUnary encUnary)
    (hF : PseudorandomFunctionOver width id F) :
    PseudorandomFunctionOver width id (widthGuardedFamily width F) := by
  refine ⟨?_, ?_, ?_⟩
  · have hFpoly := hF.polyTime
    have _ := hWidth
    realize_ppt [widthGuardedFamily]
  · intro key query hq
    exact length_widthGuardedFamily hF.length_eq key query hq
  · intro A hA
    have hEq (n : ℕ) :
        ProbComp.eval (prfRealGame width (widthGuardedFamily width F) A n) =
          ProbComp.eval (prfRealGame width F A n) := by
      simp only [prfRealGame, ProbComp.eval_bind, BitString.eval_sampleList]
      refine PMF.bind_congr_on_support _ _ _ fun key hkey => ?_
      have hk := BitString.length_of_mem_support_uniformList hkey
      congr 2; funext req
      by_cases hq : req.2.length = width n
      · simp [prfOracle, widthGuardedFamily, hq, hk]
      · simp [prfOracle, hq]
    refine negligible_of_le (hF.secure A hA) fun n => ?_
    dsimp only
    rw [hEq n]

/-- `1`-query uniform strict oracle-PPT distinguisher querying `[]` and checking whether the reply
is shorter than `n`. -/
@[expose] def nmacLengthDistinguisher : OracleDistinguisher := fun n _ => do
  let reply ← List.take n <$> ProbOracleComp.query ((), [])
  return decide (reply.length < n)

/-- `nmacLengthDistinguisher` makes at most `1` external query. -/
theorem isQueryBounded_nmacLengthDistinguisher (n : ℕ) :
    (nmacLengthDistinguisher n []).IsQueryBounded 1 := by
  unfold nmacLengthDistinguisher
  exact ProbOracleComp.isCostBounded_query_map_bind fun _ => .pure _ 0

/-- `nmacLengthDistinguisher` is uniform strict oracle PPT. -/
theorem isOraclePPT_nmacLengthDistinguisher : IsOraclePPT encBool nmacLengthDistinguisher := by
  unfold nmacLengthDistinguisher
  realize_ppt

/-- Whenever `width n < n` (even if `F` is a secure `PseudorandomFunctionOver width id`), NMAC
over `widthGuardedFamily width F` feeds an `n`-bit digest (`≠ width n`) to the outer call, causing
`nmacLengthDistinguisher` to achieve **exact advantage `1`** in `1` query for every `ℓ`. -/
theorem advantage_nmac_widthGuarded_nmacLengthDistinguisher_eq_one {width ℓ : ℕ → ℕ}
    {F : List Bool → List Bool → List Bool} {n : ℕ} (hlt : width n < n) :
    let valid := boundedBlockWordValid width ℓ
    Game.advantage
        (ProbComp.eval (hashThenPRFWordRealGame id valid
          (nmacDigest width (widthGuardedFamily width F)) (widthGuardedFamily width F)
          nmacLengthDistinguisher n))
        ((ProbComp.eval (hashThenPRFWordIdealRun id valid nmacLengthDistinguisher (n, []))).map
          Prod.fst) =
      1 := by
  intro valid
  have hv0 : valid n [] = true := by simp [valid, boundedBlockWordValid]
  have hreal :
      ProbComp.eval (hashThenPRFWordRealGame id valid
          (nmacDigest width (widthGuardedFamily width F)) (widthGuardedFamily width F)
          nmacLengthDistinguisher n) =
        PMF.pure true := by
    simp only [hashThenPRFWordRealGame, nmacLengthDistinguisher, ProbComp.eval_bind,
      BitString.eval_sampleList, ProbOracleComp.run_bind, ProbOracleComp.run_map,
      ProbOracleComp.run_query, ProbOracleComp.run_pure, map_pure, pure_bind, hv0, ite_true,
      ProbComp.eval_pure]
    refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun hashKey hhk => ?_).trans
      (PMF.bind_const _ _)
    refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun prfKey hfk => ?_).trans
      (PMF.bind_const _ _)
    have hh := BitString.length_of_mem_support_uniformList hhk
    have hf := BitString.length_of_mem_support_uniformList hfk
    have hdl : (nmacDigest width (widthGuardedFamily width F) n hashKey []).length = n := by
      simp only [nmacDigest, id_eq, cascadeFamily_nil, List.length_append,
        List.length_replicate, hh, Nat.sub_eq_zero_of_le hlt.le, Nat.add_zero]
    have hne : (nmacDigest width (widthGuardedFamily width F) n hashKey []).length ≠
        width prfKey.length := by
      rw [hdl, hf]
      omega
    have h0 : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) hlt
    simp [hashThenPRF, widthGuardedFamily, hne, h0]
  have hideal :
      (ProbComp.eval (hashThenPRFWordIdealRun id valid nmacLengthDistinguisher (n, []))).map
          Prod.fst =
        PMF.pure false := by
    simp only [hashThenPRFWordIdealRun, ProbOracleComp.eval_runState,
      nmacLengthDistinguisher, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, PMF.map_bind,
      cachedRandomFunctionOracle, eval_cachedSamplerOracle, BitString.eval_sampleList,
      cachedDistOracle, hv0, ↓reduceIte, memoize, List.lookup_nil, pmf_norm, Prod.map_apply]
    refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun reply hrep => ?_).trans
      (PMF.bind_const _ _)
    have hr : reply.length = n := BitString.length_of_mem_support_uniformList hrep
    simp [List.take_of_length_le hr.le, hr]
  rw [hreal, hideal, Game.advantage_pure_true_left, Game.failProbability_eq, Game.succProbability,
    PMF.pure_apply]
  simp

/-- **Concrete & asymptotic refutation of NMAC when `width n < n`:** even starting from any
secure base PRF `PseudorandomFunctionOver width id F`, `widthGuardedFamily width F` remains a
secure base PRF while breaking NMAC with advantage `1` in `1` query whenever `width n < n`. -/
theorem not_indistinguishableWithin_nmac_of_lt_width {width ℓ : ℕ → ℕ}
    {F : List Bool → List Bool → List Bool} {ε : ℕ → ℕ → ℝ≥0} {n : ℕ}
    (hlt : width n < n) (hε : ε n 1 < 1) :
    let valid := boundedBlockWordValid width ℓ
    ¬ Game.IndistinguishableWithin
      (fun A m => ProbComp.eval (hashThenPRFWordRealGame id valid
        (nmacDigest width (widthGuardedFamily width F)) (widthGuardedFamily width F) A m))
      (fun A m => (ProbComp.eval (hashThenPRFWordIdealRun id valid A (m, []))).map Prod.fst)
      Game.WithinQueries ε :=
  Game.IndistinguishableWithin.not_of_lt n 1 nmacLengthDistinguisher
    (isQueryBounded_nmacLengthDistinguisher n)
    (hε.trans_eq (advantage_nmac_widthGuarded_nmacLengthDistinguisher_eq_one hlt).symm)

private theorem eval_cachedRandomFunctionOracle_fresh {valid : List Bool → Bool} {n : ℕ}
    {w : List Bool} {c : List (List Bool × List Bool)} (hw : valid w = true)
    (hc : w ∉ c.map Prod.fst) :
    ProbComp.eval (cachedRandomFunctionOracle valid n w c) =
      (BitString.uniformList n).map fun y => (y, (w, y) :: c) := by
  have hlook : c.lookup w = none := List.lookup_eq_none_iff.mpr fun e he =>
    bne_iff_ne.mpr fun heq => hc (List.mem_map.mpr ⟨e, he, heq.symm⟩)
  simp only [cachedRandomFunctionOracle, eval_cachedSamplerOracle, cachedDistOracle, hw,
    ↓reduceIte, memoize, hlook, BitString.eval_sampleList, PMF.monad_pure_eq_pure,
    PMF.monad_bind_eq_bind]
  rfl

/-! #### 3b. Sharp `Q ≤ 1` vs `Q = 2` transition on `nmacXorFamily` -/

/-- Prefix-XOR base family parameterized by block width `width`: on `width key.length`-bit blocks,
XORs `key` with the first `key.length` bits of `block`. -/
@[expose] def nmacXorFamily (width : ℕ → ℕ) (key block : List Bool) : List Bool :=
  if block.length = width key.length then List.zipWith xor key (block.take key.length) else []

/-- `nmacXorFamily width` preserves key lengths on `width key.length`-bit blocks whenever
`key.length ≤ width key.length`. -/
theorem length_nmacXorFamily {width : ℕ → ℕ} (hFits : ∀ k, k ≤ width k) :
    ∀ key block, block.length = width key.length →
      (nmacXorFamily width key block).length = key.length := by
  intro key block hb
  have hle : key.length ≤ block.length := (hFits key.length).trans_eq hb.symm
  simp [nmacXorFamily, hb]
  omega

private theorem map_prfOracle_nmacXorFamily_eq {width : ℕ → ℕ} {n : ℕ} (hFits : n ≤ width n)
    (query : List Bool) :
    (BitString.uniformList n).map (fun key => prfOracle (nmacXorFamily width) (width n) key query) =
      (PMF.uniformOfFintype (BitString (width n) → BitString n)).map
        (fun table => randomFunctionOracle (width n) table query) := by
  by_cases hq : query.length = width n
  · have hreal :
        (BitString.uniformList n).map
            (fun key => prfOracle (nmacXorFamily width) (width n) key query) =
          BitString.uniformList n := by
      have hcongr :
          (BitString.uniformList n).map
              (fun key => prfOracle (nmacXorFamily width) (width n) key query) =
            (BitString.uniformList n).map
              (fun key => List.zipWith xor key (query.take n)) := by
        rw [PMF.map, PMF.map]
        refine PMF.bind_congr_on_support _ _ _ fun key hk => ?_
        have hkl := BitString.length_of_mem_support_uniformList hk
        simp [prfOracle, nmacXorFamily, hq, hkl]
      have hqt : (query.take n).length = n := by simp [hq, hFits]
      rw [hcongr]
      simpa only [hqt] using BitString.uniformList_map_zipWith_xor (query.take n)
    have hideal :
        (PMF.uniformOfFintype (BitString (width n) → BitString n)).map
            (fun table => randomFunctionOracle (width n) table query) =
          BitString.uniformList n := by
      simp only [randomFunctionOracle, hq, ↓reduceIte]
      have hcomp :
          (fun table : BitString (width n) → BitString n =>
            List.ofFn (table (BitString.ofList (width n) query))) =
          List.ofFn ∘ (fun table => table (BitString.ofList (width n) query)) := rfl
      rw [hcomp, ← PMF.map_comp, ← PMF.pi_uniformOfFintype, PMF.pi_map_eval]
      rfl
    exact hreal.trans hideal.symm
  · have h1 : (BitString.uniformList n).map
        (fun key => prfOracle (nmacXorFamily width) (width n) key query) = PMF.pure [] := by
      have hconst : (fun key => prfOracle (nmacXorFamily width) (width n) key query) =
          Function.const _ [] := funext fun key => by simp [prfOracle, hq]
      rw [hconst, PMF.map_const]
    have h2 : (PMF.uniformOfFintype (BitString (width n) → BitString n)).map
        (fun table => randomFunctionOracle (width n) table query) = PMF.pure [] := by
      have hconst : (fun table : BitString (width n) → BitString n =>
          randomFunctionOracle (width n) table query) = Function.const _ [] :=
        funext fun table => by simp [randomFunctionOracle, hq]
      rw [hconst, PMF.map_const]
    exact h1.trans h2.symm

/-- For every `1`-query program `prog` and `n ≤ width n`, `nmacXorFamily width` is distributionally
identical to a uniform random function on `(width n, n)` bits. -/
theorem eval_prfRealGame_nmacXorFamily_oneQuery {width : ℕ → ℕ} {n : ℕ} (hFits : n ≤ width n)
    {A : OracleDistinguisher} (hq : (A n []).IsQueryBounded 1) :
    Game.advantage (ProbComp.eval (prfRealGame width (nmacXorFamily width) A n))
      (ProbComp.eval (prfIdealGame width id A n)) = 0 := by
  have heq : ∀ {α : Type} (prog : FunctionOracleComp Unit α), prog.IsQueryBounded 1 →
      (BitString.uniformList n).bind (fun key =>
        ProbComp.eval (prog.run fun req =>
          pure (prfOracle (nmacXorFamily width) (width n) key req.2))) =
      (PMF.uniformOfFintype (BitString (width n) → BitString n)).bind (fun table =>
        ProbComp.eval (prog.run fun req => pure (randomFunctionOracle (width n) table req.2))) := by
    intro α prog hprog
    induction prog using OracleComp.induction with
    | pure a => simp [ProbOracleComp.run_pure, ProbComp.eval_pure, PMF.bind_const]
    | query_bind q cont ih =>
      rw [PFunctor.FreeM.bind_eq_bind] at hprog
      obtain ⟨_, hcont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hprog
      rcases q with k | req
      · simp only [Sum.elim_inl] at hcont
        have hL {Ω : Type} (μ : PMF Ω) (f : Ω → List Bool → List Bool) :
            μ.bind (fun ω => ProbComp.eval (ProbOracleComp.run
              (PFunctor.FreeM.bind (OracleComp.query (Sum.inl k)) cont)
              fun q => pure (f ω q.2))) =
            (ProbComp.eval (ProbComp.unifFin k)).bind fun x =>
              μ.bind fun ω => ProbComp.eval (ProbOracleComp.run (cont x)
                fun q => pure (f ω q.2)) := by
          rw [PFunctor.FreeM.bind_eq_bind]
          simp only [ProbOracleComp.run, OracleComp.interpret_bind, OracleComp.interpret_query,
            OracleComp.sumHandler, ProbComp.eval_bind, ProbComp.eval_unifFin]
          pmf_swap
        rw [hL, hL]
        exact congrArg (PMF.bind _) (funext fun x => ih x (hcont x))
      · simp only [Sum.elim_inr] at hcont
        have hQ {Ω : Type} (μ : PMF Ω) (f : Ω → List Bool → List Bool) :
            μ.bind (fun ω => ProbComp.eval (ProbOracleComp.run
              (PFunctor.FreeM.bind (OracleComp.query (Sum.inr req)) cont)
              fun q => pure (f ω q.2))) =
            (μ.map fun ω => f ω req.2).bind fun r =>
              ProbComp.eval (ProbOracleComp.run (cont r) fun _ => pure []) := by
          rw [PMF.bind_map]
          refine congrArg (PMF.bind _) (funext fun ω => ?_)
          rw [PFunctor.FreeM.bind_eq_bind]
          simp only [OracleComp.interpret_bind, OracleComp.interpret_query,
            OracleComp.sumHandler, ProbOracleComp.run, ProbComp.eval_bind,
            ProbComp.eval_pure, PMF.pure_bind]
          exact ProbOracleComp.IsQueryBounded.eval_run_eq_of_zero (hcont _) _ (fun _ => pure [])
        rw [hQ, hQ, map_prfOracle_nmacXorFamily_eq hFits req.2]
  simp only [prfRealGame, prfIdealGame, id_eq, ProbComp.eval_bind, BitString.eval_sampleList,
    ProbComp.eval_uniform]
  rw [heq (A n []) hq, Game.advantage_self]

/-- **Sharp `1`-query zero-advantage security of NMAC over `nmacXorFamily`:** because
`nmacXorFamily` is a `0`-error PRF at `≤ 1` query and NMAC eliminates inner/birthday terms at
`Q ≤ 1`, NMAC instantiated with `nmacXorFamily` has exact `0` distinguishing advantage against
every `1`-query adversary. -/
theorem advantage_nmac_nmacXorFamily_oneQuery_eq_zero {width ℓ : ℕ → ℕ}
    (hFits : ∀ k, k ≤ width k) {A : OracleDistinguisher} {n : ℕ}
    (hQ : (A n []).IsQueryBounded 1) :
    let valid := boundedBlockWordValid width ℓ
    Game.advantage
        (ProbComp.eval (hashThenPRFWordRealGame id valid
          (nmacDigest width (nmacXorFamily width)) (nmacXorFamily width) A n))
        ((ProbComp.eval (hashThenPRFWordIdealRun id valid A (n, []))).map Prod.fst) =
      0 := by
  intro valid
  have h1 := advantage_nmac_le_outer_of_queryBounded_one (width := width) (ℓ := ℓ)
    (length_nmacXorFamily hFits) A n hQ (hFits n)
  have hOutQ := isQueryBounded_hashThenPRFWordReduction id id valid
    (nmacDigest width (nmacXorFamily width)) hQ
  have h2 := eval_prfRealGame_nmacXorFamily_oneQuery (hFits n) hOutQ
  exact le_antisymm (h1.trans_eq h2) zero_le

/-- `2`-query uniform strict oracle-PPT distinguisher testing linear XOR shift `1 ‖ 0^(n-1)`
between single-block messages `0^(width n)` and `(1 ‖ 0^(width n - 1))`. -/
@[expose] def nmacXorDistinguisher (width : ℕ → ℕ) : OracleDistinguisher := fun n _ => do
  let m₀ := List.replicate (width n) false
  let m₁ := true :: List.replicate (width n - 1) false
  let y₀ ← List.take n <$> ProbOracleComp.query ((), m₀)
  let y₁ ← List.take n <$> ProbOracleComp.query ((), m₁)
  return y₁ == List.zipWith xor y₀ (true :: List.replicate (n - 1) false)

/-- `nmacXorDistinguisher` makes at most `2` oracle queries. -/
theorem isQueryBounded_nmacXorDistinguisher (width : ℕ → ℕ) (n : ℕ) :
    (nmacXorDistinguisher width n []).IsQueryBounded 2 := by
  unfold nmacXorDistinguisher
  refine ProbOracleComp.isCostBounded_query_map_bind fun _ => ?_
  exact ProbOracleComp.isCostBounded_query_map_bind fun _ => .pure _ 0

/-- `nmacXorDistinguisher width` is uniform strict oracle PPT when `width` is computable in unary
polynomial time. -/
theorem isOraclePPT_nmacXorDistinguisher {width : ℕ → ℕ}
    (hWidth : ComputableInPolyTime width encUnary encUnary) :
    IsOraclePPT encBool (nmacXorDistinguisher width) := by
  have _ := hWidth
  realize_ppt [nmacXorDistinguisher]

/-- Exact `2`-query `IsOraclePPT` break of NMAC with `nmacXorFamily`: whenever `1 ≤ n ≤ width n`
and `1 ≤ ℓ n`, `nmacXorDistinguisher` achieves advantage `1 - 2 ^ (-n)` (contrasting with exact `0`
advantage at `1` query). -/
private theorem hashThenPRF_nmacXor_take {width : ℕ → ℕ} {n : ℕ}
    (hwPos : 0 < width n) (hFits : n ≤ width n) {hk fk m : List Bool}
    (hh : hk.length = n) (hf : fk.length = n) (hm : m.length = width n) :
    List.take n (hashThenPRF (nmacDigest width (nmacXorFamily width) n)
      (nmacXorFamily width) (hk, fk) m) =
      List.zipWith xor fk (List.zipWith xor hk (m.take n)) := by
  have hcas : cascadeFamily width (nmacXorFamily width) hk m = nmacXorFamily width hk m := by
    obtain ⟨r, hr⟩ := List.length_eq_one_iff.mp (BitString.length_listRows 1 (width n) m)
    have hflat := BitString.flatten_listRows_of_length (count := 1) (width := width n)
      (by simpa using hm)
    rw [hr, List.flatten_singleton] at hflat
    rw [cascadeFamily]; dsimp only
    rw [hh, hm, Nat.div_self hwPos, hr, hflat]; rfl
  have hxorLen : (nmacXorFamily width hk m).length = n := by
    rw [nmacXorFamily]
    simp only [hh, hm, ↓reduceIte, List.length_zipWith, List.length_take, min_eq_left hFits,
      min_self]
  have hdLen : (nmacDigest width (nmacXorFamily width) n hk m).length = width n := by
    simp [nmacDigest, hcas, hxorLen, hh, Nat.add_sub_of_le hFits]
  have htakeN : (nmacDigest width (nmacXorFamily width) n hk m).take n =
      List.zipWith xor hk (m.take n) := by
    rw [nmacDigest, List.take_append_of_le_length (by rw [hcas, hxorLen]),
      List.take_of_length_le (by rw [hcas, hxorLen]), hcas]
    simp [nmacXorFamily, hh, hm]
  simp only [hashThenPRF, nmacXorFamily, hdLen, hf, ↓reduceIte, htakeN]
  exact List.take_of_length_le (by simp [hf, hh, hm, hFits])

/-- On `nmacXorFamily width` (`1 ≤ n ≤ width n`, `1 ≤ ℓ n`), `nmacXorDistinguisher` achieves
exact advantage `1 - 2 ^ (-n)` in `2` queries. -/
theorem advantage_nmac_nmacXorFamily_twoQuery_eq {width ℓ : ℕ → ℕ} {n : ℕ}
    (hn : 1 ≤ n) (hFits : n ≤ width n) (hℓ : 1 ≤ ℓ n) :
    let valid := boundedBlockWordValid width ℓ
    Game.advantage
        (ProbComp.eval (hashThenPRFWordRealGame id valid
          (nmacDigest width (nmacXorFamily width)) (nmacXorFamily width)
          (nmacXorDistinguisher width) n))
        ((ProbComp.eval (hashThenPRFWordIdealRun id valid
          (nmacXorDistinguisher width) (n, []))).map Prod.fst) =
      1 - ((2 : ℝ≥0) ^ n)⁻¹ := by
  intro valid
  have hwPos : 0 < width n := lt_of_lt_of_le hn hFits
  let m₀ := List.replicate (width n) false
  let m₁ := true :: List.replicate (width n - 1) false
  have hm0len : m₀.length = width n := List.length_replicate
  have hm1len : m₁.length = width n := by simp [m₁, Nat.sub_add_cancel hwPos]
  have hm_ne : m₀ ≠ m₁ := fun heq => by
    have h0 := congrArg List.head? heq
    cases hwn : width n <;> simp_all [m₀, m₁, List.replicate_succ]
  have hv0 : valid n m₀ = true := by
    simp [valid, boundedBlockWordValid_spec, hm0len, Nat.le_mul_of_pos_left _ hℓ]
  have hv1 : valid n m₁ = true := by
    simp [valid, boundedBlockWordValid_spec, hm1len, Nat.le_mul_of_pos_left _ hℓ]
  let delta := true :: List.replicate (n - 1) false
  have hdelta : delta.length = n := by simp [delta, Nat.sub_add_cancel hn]
  have hreal :
      ProbComp.eval (hashThenPRFWordRealGame id valid
          (nmacDigest width (nmacXorFamily width)) (nmacXorFamily width)
          (nmacXorDistinguisher width) n) = PMF.pure true := by
    simp only [hashThenPRFWordRealGame, nmacXorDistinguisher, ProbComp.eval_bind,
      BitString.eval_sampleList, ProbOracleComp.run_bind, ProbOracleComp.run_map,
      ProbOracleComp.run_query, ProbOracleComp.run_pure, map_pure, pure_bind, ProbComp.eval_pure]
    refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun hk hhk => ?_).trans
      (PMF.bind_const _ _)
    refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun fk hfk => ?_).trans
      (PMF.bind_const _ _)
    have hh : hk.length = n := BitString.length_of_mem_support_uniformList hhk
    have hf : fk.length = n := BitString.length_of_mem_support_uniformList hfk
    have hm0t : m₀.take n = List.replicate n false := by
      simp [m₀, List.take_replicate, Nat.min_eq_left hFits]
    have hm1t : m₁.take n = delta := by
      cases n with
      | zero => omega
      | succ k =>
        simp [m₁, delta, Nat.min_eq_left (by omega : k ≤ width (k + 1) - 1)]
    have heq_list :
        List.take n (hashThenPRF (nmacDigest width (nmacXorFamily width) n)
          (nmacXorFamily width) (hk, fk) m₁) =
        List.zipWith xor (List.take n (hashThenPRF (nmacDigest width (nmacXorFamily width) n)
          (nmacXorFamily width) (hk, fk) m₀)) delta := by
      rw [hashThenPRF_nmacXor_take hwPos hFits hh hf hm0len,
        hashThenPRF_nmacXor_take hwPos hFits hh hf hm1len, hm0t, hm1t]
      refine List.ext_getElem (by simp [hf, hh, hdelta]) fun i hi1 _ => ?_
      have hi : i < n := by simpa [hf, hh, hdelta] using hi1
      have hih : i < hk.length := hh.symm ▸ hi
      simp only [List.getElem_zipWith, List.getElem_replicate]
      cases fk[i] <;> cases hk[i] <;> cases delta[i] <;> rfl
    simp [m₀, m₁, delta, hv0, hv1, heq_list]
  have hideal :
      (ProbComp.eval (hashThenPRFWordIdealRun id valid
          (nmacXorDistinguisher width) (n, []))).map Prod.fst true =
        ((2 : ℝ≥0∞) ^ n)⁻¹ := by
    classical
    have hdisj0 : m₀ ∉ ([] : List (List Bool × List Bool)).map Prod.fst := by simp
    have hstep0 := eval_cachedRandomFunctionOracle_fresh (n := n) (valid := valid n)
      (c := []) hv0 hdisj0
    have hdist :
        (ProbComp.eval (hashThenPRFWordIdealRun id valid
            (nmacXorDistinguisher width) (n, []))).map Prod.fst =
          (BitString.uniformList n).bind fun y₀ =>
            (BitString.uniformList n).map fun y₁ => decide (y₁ = List.zipWith xor y₀ delta) := by
      simp only [hashThenPRFWordIdealRun, ProbOracleComp.eval_runState, nmacXorDistinguisher,
        ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
        ProbOracleComp.runWith_pure, PMF.map_bind, id_eq]
      rw [hstep0, PMF.map_comp, PMF.bind_map]
      refine PMF.bind_congr_on_support _ _ _ fun y₀ hy₀ => ?_
      have hl0 := BitString.length_of_mem_support_uniformList hy₀
      have hdisj1 : m₁ ∉ ([(m₀, y₀)]).map Prod.fst := by simp [hm_ne.symm]
      have hstep1 := eval_cachedRandomFunctionOracle_fresh (n := n) (valid := valid n)
        (c := [(m₀, y₀)]) hv1 hdisj1
      dsimp only [m₁] at hstep1
      simp only [Function.comp_def, Prod.map_apply, id_eq, List.take_of_length_le hl0.le]
      rw [hstep1, PMF.map_comp, PMF.bind_map]
      refine PMF.bind_congr_on_support _ _ _ fun y₁ hy₁ => ?_
      have hl1 := BitString.length_of_mem_support_uniformList hy₁
      simp only [Function.comp_def, Prod.map_apply, id_eq, List.take_of_length_le hl1.le,
        PMF.pure_map]
      congr 1; exact Bool.eq_iff_iff.mpr (by simp [beq_iff_eq, delta])
    rw [hdist, PMF.bind_apply]
    have heach : ∀ y₀ ∈ (BitString.uniformList n).support,
        ((BitString.uniformList n).map fun y₁ =>
          decide (y₁ = List.zipWith xor y₀ delta)) true = ((2 : ℝ≥0∞) ^ n)⁻¹ := fun y₀ hy₀ => by
      have hl0 := BitString.length_of_mem_support_uniformList hy₀
      have heq1 : ((BitString.uniformList n).map fun y₁ =>
          decide (y₁ = List.zipWith xor y₀ delta)) true =
          (BitString.uniformList n) (List.zipWith xor y₀ delta) := by
        rw [PMF.map_apply, tsum_eq_single (List.zipWith xor y₀ delta)]
        · simp
        · intro x hx; simp [hx]
      simp [heq1, BitString.uniformList_apply n (List.zipWith xor y₀ delta), hl0, hdelta]
    rw [tsum_congr fun y₀ => if h : y₀ ∈ (BitString.uniformList n).support then
        congrArg _ (heach y₀ h)
      else by simp [((BitString.uniformList n).apply_eq_zero_iff y₀).2 h]]
    rw [ENNReal.tsum_mul_right, (BitString.uniformList n).tsum_coe, one_mul]
  have hle1 : ((2 : ℝ≥0) ^ n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
  rw [hreal, ← NNReal.coe_inj, Game.coe_advantage_pure_true_left, hideal, NNReal.coe_sub hle1]
  simp

/-! #### 3c. Universal `O(2 ^ n)`-query chaining-state collision attack (for every `F`) -/

/-- The `2 ^ n + 1` distinct `2`-block messages paired with two distinct `1`-block suffix
extensions (`0^(width n)` and `1 ‖ 0^(width n - 1)`), forcing a cascade state collision for
every `n`-bit chaining PRF `F`. -/
@[expose] def nmacCascadeProbeBlocks (width : ℕ → ℕ) (n : ℕ) :
    List (List Bool × List Bool × List Bool) :=
  let s₀ := List.replicate (width n) false
  let s₁ := true :: List.replicate (width n - 1) false
  (List.range (2 ^ n + 1)).map fun i =>
    let m := BitString.lowBits (2 * width n) i
    (m, m ++ s₀, m ++ s₁)

private def tripleProbeComp (n : ℕ) :
    List Bool × List Bool × List Bool → FunctionOracleComp Unit (List Bool) :=
  fun (m, m0, m1) => do
    let y ← List.take n <$> ProbOracleComp.query ((), m)
    let y0 ← List.take n <$> ProbOracleComp.query ((), m0)
    let y1 ← List.take n <$> ProbOracleComp.query ((), m1)
    return y ++ y0 ++ y1

/-- Explicit `3 * (2 ^ n + 1)`-query distinguisher checking whether any two of `2 ^ n + 1`
distinct `2`-block prefixes share identical replies on `(m, m ++ 0^w, m ++ (1‖0^(w-1)))`. -/
@[expose] def nmacCascadeCollisionDistinguisher (width : ℕ → ℕ) : OracleDistinguisher :=
  fun n _ => do
    let triples ← (nmacCascadeProbeBlocks width n).mapM fun (m, m0, m1) => do
      let y ← List.take n <$> ProbOracleComp.query ((), m)
      let y0 ← List.take n <$> ProbOracleComp.query ((), m0)
      let y1 ← List.take n <$> ProbOracleComp.query ((), m1)
      return y ++ y0 ++ y1
    return !decide triples.Nodup

/-- `nmacCascadeCollisionDistinguisher` makes at most `3 * (2 ^ n + 1)` oracle queries. -/
theorem isQueryBounded_nmacCascadeCollisionDistinguisher (width : ℕ → ℕ) (n : ℕ) :
    (nmacCascadeCollisionDistinguisher width n []).IsQueryBounded (3 * (2 ^ n + 1)) := by
  unfold nmacCascadeCollisionDistinguisher
  have hstep : ∀ q : List Bool × List Bool × List Bool,
      (tripleProbeComp n q).IsQueryBounded 3 := fun _ =>
    ProbOracleComp.isCostBounded_query_map_bind fun _ =>
      ProbOracleComp.isCostBounded_query_map_bind fun _ =>
        ProbOracleComp.isCostBounded_query_map_bind fun _ => .pure _ 0
  have hmapM := (OracleComp.IsCostBounded.mapM (n := 3) (program := tripleProbeComp n)
      (inputs := nmacCascadeProbeBlocks width n) fun q _ => hstep q).mono (by
    simp only [nmacCascadeProbeBlocks, List.length_map, List.length_range]
    exact (Nat.mul_comm _ _).le)
  exact hmapM.bind fun _ => .pure _ 0

private theorem pmf_append_apply_le {p q : PMF (List Bool)} {k : ℕ} {C D : ℝ≥0∞}
    (hlen : ∀ x ∈ p.support, x.length = k) (hp : ∀ x, p x ≤ C) (hq : ∀ y, q y ≤ D)
    (w : List Bool) :
    (p.bind fun x => q.map fun y => x ++ y) w ≤ C * D := by
  classical
  rw [PMF.bind_apply]
  have houter : ∀ x, p x * (q.map fun y => x ++ y) w ≤ if x = w.take k then C * D else 0 := by
    intro x
    by_cases hx : x ∈ p.support
    · have hlenx := hlen x hx
      have hy : ∀ y, (if w = x ++ y then q y else 0) ≤
          if y = w.drop k then (if x = w.take k then D else 0) else 0 := by
        intro y
        by_cases heq1 : w = x ++ y
        · subst heq1
          simp [List.take_left' hlenx, List.drop_left' hlenx, hq y]
        · simp [heq1]
      have hinner : (q.map fun y => x ++ y) w ≤ if x = w.take k then D else 0 := by
        rw [PMF.map_apply]
        convert (tsum_le_tsum hy).trans (le_of_eq (tsum_ite_eq _ _))
      by_cases htake : x = w.take k
      · subst htake
        simp only [↓reduceIte] at hinner ⊢
        exact mul_le_mul' (hp (w.take k)) hinner
      · have hle0 : (q.map fun y => x ++ y) w ≤ 0 := by simpa [htake] using hinner
        simp [htake, nonpos_iff_eq_zero.mp hle0]
    · simp [(p.apply_eq_zero_iff x).2 hx]
  exact (tsum_le_tsum houter).trans (le_of_eq (tsum_ite_eq _ _))

private theorem uniformList_triple_append_apply_le (n : ℕ) (w : List Bool) :
    ((BitString.uniformList n).bind fun a =>
      (BitString.uniformList n).bind fun b =>
        (BitString.uniformList n).map fun c => a ++ b ++ c) w ≤
      ((2 : ℝ≥0∞) ^ (3 * n))⁻¹ := by
  let μ2 : PMF (List Bool) :=
    (BitString.uniformList n).bind fun b => (BitString.uniformList n).map fun c => b ++ c
  have hu : ∀ x, (BitString.uniformList n) x ≤ ((2 : ℝ≥0∞) ^ n)⁻¹ := fun x => by
    simpa only [one_div] using BitString.uniformList_apply_le n x
  have h2 : ∀ x, μ2 x ≤ ((2 : ℝ≥0∞) ^ n)⁻¹ * ((2 : ℝ≥0∞) ^ n)⁻¹ :=
    pmf_append_apply_le (fun _ ha => BitString.length_of_mem_support_uniformList ha) hu hu
  have h3 : ((BitString.uniformList n).bind fun a => μ2.map fun bc => a ++ bc) w ≤
      ((2 : ℝ≥0∞) ^ n)⁻¹ * (((2 : ℝ≥0∞) ^ n)⁻¹ * ((2 : ℝ≥0∞) ^ n)⁻¹) :=
    pmf_append_apply_le (fun _ ha => BitString.length_of_mem_support_uniformList ha) hu h2 w
  have hpmf :
      ((BitString.uniformList n).bind fun a =>
        (BitString.uniformList n).bind fun b =>
          (BitString.uniformList n).map fun c => a ++ b ++ c) =
        (BitString.uniformList n).bind fun a => μ2.map fun bc => a ++ bc := by
    simp only [μ2, PMF.map_bind, PMF.map_comp, Function.comp_def, List.append_assoc]
  rw [hpmf]
  refine h3.trans_eq ?_
  have hne0 : (2 : ℝ≥0∞) ≠ 0 := by simp
  have hneTop : (2 : ℝ≥0∞) ≠ ⊤ := by simp
  rw [← ENNReal.mul_inv (Or.inl (pow_ne_zero _ hne0)) (Or.inl (ENNReal.pow_ne_top hneTop)),
    ← pow_add, ← ENNReal.mul_inv (Or.inl (pow_ne_zero _ hne0)) (Or.inl (ENNReal.pow_ne_top hneTop)),
    ← pow_add, show n + (n + n) = 3 * n by omega]

private theorem runWith_tripleProbeComp_fresh {n : ℕ} {valid : List Bool → Bool}
    {m m0 m1 : List Bool} {cache : List (List Bool × List Bool)}
    (hm_m0 : m ≠ m0) (hm_m1 : m ≠ m1) (hm0_m1 : m0 ≠ m1)
    (hv : valid m = true ∧ valid m0 = true ∧ valid m1 = true)
    (hd : m ∉ cache.map Prod.fst ∧ m0 ∉ cache.map Prod.fst ∧ m1 ∉ cache.map Prod.fst) :
    ProbOracleComp.runWith (fun req s =>
        ProbComp.eval (cachedRandomFunctionOracle valid n req.2 s))
      (tripleProbeComp n (m, m0, m1)) cache =
    (BitString.uniformList n).bind fun y =>
      (BitString.uniformList n).bind fun y0 =>
        (BitString.uniformList n).map fun y1 =>
          (y ++ y0 ++ y1, (m1, y1) :: (m0, y0) :: (m, y) :: cache) := by
  simp only [tripleProbeComp, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
    ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
    eval_cachedRandomFunctionOracle_fresh hv.1 hd.1, PMF.map_comp, PMF.bind_map,
    Function.comp_def, Prod.map_apply, id_eq]
  refine PMF.bind_congr_on_support _ _ _ fun y hy => ?_
  have hc0 : m0 ∉ ((m, y) :: cache).map Prod.fst := by simp [hm_m0.symm, hd.2.1]
  rw [eval_cachedRandomFunctionOracle_fresh hv.2.1 hc0, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun y0 hy0 => ?_
  dsimp only [Function.comp_def, Prod.map_apply, id_eq]
  have hc1 : m1 ∉ ((m0, y0) :: (m, y) :: cache).map Prod.fst := by
    simp [hm0_m1.symm, hm_m1.symm, hd.2.2]
  rw [eval_cachedRandomFunctionOracle_fresh hv.2.2 hc1, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun y1 hy1 => ?_
  have hl : y.length = n ∧ y0.length = n ∧ y1.length = n :=
    ⟨BitString.length_of_mem_support_uniformList hy,
      BitString.length_of_mem_support_uniformList hy0,
      BitString.length_of_mem_support_uniformList hy1⟩
  simp [List.take_of_length_le hl.1.le, List.take_of_length_le hl.2.1.le,
    List.take_of_length_le hl.2.2.le]

private theorem tripleBind_add_const_le (n : ℕ) (seen : List (List Bool)) (B : ℝ≥0∞)
    (g : List Bool → List Bool → List Bool → ℝ≥0∞)
    (hg : ∀ a b c, g a b c ≤ (if a ++ b ++ c ∈ seen then (1 : ℝ≥0∞) else 0) + B) :
    (∑' a, (BitString.uniformList n) a * ∑' b, (BitString.uniformList n) b *
      ∑' c, (BitString.uniformList n) c * g a b c) ≤
      seen.length * ((2 : ℝ≥0∞) ^ (3 * n))⁻¹ + B := by
  classical
  let μ3 : PMF (List Bool) :=
    (BitString.uniformList n).bind fun a =>
      (BitString.uniformList n).bind fun b =>
        (BitString.uniformList n).map fun c => a ++ b ++ c
  have hlin (s : List Bool → ℝ≥0∞) :
      (∑' x, (BitString.uniformList n) x * (s x + B)) =
        (∑' x, (BitString.uniformList n) x * s x) + B := by
    simp_rw [mul_add, tsum_add, ENNReal.tsum_mul_right, (BitString.uniformList n).tsum_coe,
      one_mul]
  have hpush (f : List Bool → List Bool → ℝ≥0∞) :
      (∑' x, if x ∈ seen then ∑' a, (BitString.uniformList n) a * f a x else 0) =
        ∑' a, (BitString.uniformList n) a * ∑' x, if x ∈ seen then f a x else 0 := by
    rw [tsum_congr fun x => show (if x ∈ seen then ∑' a, _ else 0) =
        ∑' a, (BitString.uniformList n) a * if x ∈ seen then f a x else 0 from
      by split_ifs <;> simp, tsum_comm]
    exact tsum_congr fun a => ENNReal.tsum_mul_left
  have hmeas :
      (∑' a, (BitString.uniformList n) a * ∑' b, (BitString.uniformList n) b *
        ∑' c, (BitString.uniformList n) c * if a ++ b ++ c ∈ seen then (1 : ℝ≥0∞) else 0) =
        μ3.toOuterMeasure {t | t ∈ seen} := by
    rw [PMF.toOuterMeasure_apply]
    simp only [μ3, PMF.bind_apply, PMF.map_apply, Set.indicator_apply, Set.mem_ofPred_eq]
    symm
    rw [hpush]
    refine tsum_congr fun a => congrArg _ ?_
    rw [hpush]
    refine tsum_congr fun b => congrArg _ ?_
    rw [tsum_congr fun x => show (if x ∈ seen then ∑' c, _ else 0) =
        ∑' c, if x ∈ seen then if x = a ++ b ++ c then (BitString.uniformList n) c else 0 else 0
      from by split_ifs <;> simp, tsum_comm]
    refine tsum_congr fun c => ?_
    by_cases hmem : a ++ b ++ c ∈ seen
    · simp only [hmem, ↓reduceIte, mul_one]
      refine (tsum_congr fun x => ?_).trans
        (tsum_ite_eq (a ++ b ++ c) fun _ => (BitString.uniformList n) c)
      by_cases hx : x = a ++ b ++ c
      · subst hx
        simp only [hmem, ↓reduceIte]
      · simp only [eq_false hx, ↓reduceIte, ite_self]
    · simp only [hmem, ↓reduceIte, mul_zero]
      refine (tsum_congr fun x => ?_).trans tsum_zero
      by_cases hx : x = a ++ b ++ c
      · subst hx
        simp only [eq_false hmem, ↓reduceIte]
      · simp only [eq_false hx, ↓reduceIte, ite_self]
  calc
    _ ≤ ∑' a, (BitString.uniformList n) a * ∑' b, (BitString.uniformList n) b *
          ∑' c, (BitString.uniformList n) c * ((if a ++ b ++ c ∈ seen then 1 else 0) + B) :=
        tsum_le_tsum fun a => mul_le_mul_of_nonneg_left
          (tsum_le_tsum fun b => mul_le_mul_of_nonneg_left
            (tsum_le_tsum fun c => mul_le_mul_of_nonneg_left (hg a b c) (by positivity))
            (by positivity)) (by positivity)
    _ = μ3.toOuterMeasure {t | t ∈ seen} + B := by simp_rw [hlin, hmeas]
    _ ≤ seen.length * ((2 : ℝ≥0∞) ^ (3 * n))⁻¹ + B := add_le_add
        (Probability.PMF.toOuterMeasure_mem_list_le μ3 id (fun d => by
          rw [← PMF.map_apply_eq_toOuterMeasure μ3 id d]
          simpa only [PMF.map_id] using uniformList_triple_append_apply_le n d) seen) le_rfl

private theorem prob_not_nodup_triples_le {n : ℕ} {valid : List Bool → Bool}
    (qs : List (List Bool × List Bool × List Bool))
    (hqs : ∀ q ∈ qs, valid q.1 = true ∧ valid q.2.1 = true ∧ valid q.2.2 = true)
    (hflat : (qs.flatMap fun q => [q.1, q.2.1, q.2.2]).Nodup)
    (cache : List (List Bool × List Bool))
    (hdisj : ∀ q ∈ qs, q.1 ∉ cache.map Prod.fst ∧ q.2.1 ∉ cache.map Prod.fst ∧
      q.2.2 ∉ cache.map Prod.fst)
    (seen : List (List Bool)) (hseen : seen.Nodup) :
    ((ProbOracleComp.runWith (fun req s =>
        ProbComp.eval (cachedRandomFunctionOracle valid n req.2 s))
      (qs.mapM (tripleProbeComp n)) cache).map
      fun res => !decide (seen ++ res.1).Nodup) true ≤
      (qs.length * seen.length + qs.length.choose 2 : ℕ) * ((2 : ℝ≥0∞) ^ (3 * n))⁻¹ := by
  let oracle : Unit × List Bool → StateT (List (List Bool × List Bool)) PMF (List Bool) :=
    fun req s => ProbComp.eval (cachedRandomFunctionOracle valid n req.2 s)
  change ((ProbOracleComp.runWith oracle (qs.mapM (tripleProbeComp n)) cache).map
    fun res => !decide (seen ++ res.1).Nodup) true ≤ _
  induction qs generalizing cache seen with
  | nil => simp [hseen, ProbOracleComp.runWith_pure]
  | cons q rest ih =>
    rcases q with ⟨m, m0, m1⟩
    have hhapp : ([m, m0, m1] ++ rest.flatMap fun q => [q.1, q.2.1, q.2.2]).Nodup := by
      simpa only [List.flatMap_cons, List.cons_append, List.nil_append] using hflat
    obtain ⟨hq3_nodup, hrest_nodup, hcross⟩ := List.nodup_append.mp hhapp
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hq3_nodup
    have hstep := runWith_tripleProbeComp_fresh (n := n) (valid := valid) (cache := cache)
      hq3_nodup.1.1 hq3_nodup.1.2 hq3_nodup.2.1 (hqs _ List.mem_cons_self)
      (hdisj _ List.mem_cons_self)
    let B : ℝ≥0∞ := (rest.length * (seen.length + 1) + rest.length.choose 2 : ℕ) *
      ((2 : ℝ≥0∞) ^ (3 * n))⁻¹
    have hinner :
        ∀ a b c : List Bool,
          ((ProbOracleComp.runWith oracle (rest.mapM (tripleProbeComp n))
            ((m1, c) :: (m0, b) :: (m, a) :: cache)).map
            fun res => !decide (seen ++ (a ++ b ++ c) :: res.1).Nodup) true ≤
            (if a ++ b ++ c ∈ seen then 1 else 0) + B := by
      intro a b c
      let t := a ++ b ++ c
      let c' := (m1, c) :: (m0, b) :: (m, a) :: cache
      by_cases hmem : t ∈ seen
      · simp only [show a ++ b ++ c = t from rfl, hmem, ↓reduceIte]
        exact (PMF.coe_le_one _ true).trans le_self_add
      · simp only [show a ++ b ++ c = t from rfl, hmem, ↓reduceIte, zero_add]
        have hnodup' : (seen ++ [t]).Nodup := List.nodup_append.mpr
          ⟨hseen, List.nodup_singleton _, fun _ hx _ hy hxy =>
            hmem (List.mem_singleton.mp hy ▸ hxy ▸ hx)⟩
        have hc'_disj : ∀ q ∈ rest, q.1 ∉ c'.map Prod.fst ∧ q.2.1 ∉ c'.map Prod.fst ∧
            q.2.2 ∉ c'.map Prod.fst := fun q hq => by
          have hqd := hdisj q (List.mem_cons_of_mem _ hq)
          have hnot : ∀ w ∈ [q.1, q.2.1, q.2.2], w ∉ cache.map Prod.fst →
              w ∉ c'.map Prod.fst := fun w hw1 hw2 => by
            have hnw := fun z hz => hcross z hz w (List.mem_flatMap.mpr ⟨q, hq, hw1⟩)
            simp only [c', List.map_cons, List.mem_cons, not_or]
            exact ⟨fun h => hnw m1 (by simp) h.symm, fun h => hnw m0 (by simp) h.symm,
              fun h => hnw m (by simp) h.symm, hw2⟩
          exact ⟨hnot _ (by simp) hqd.1, hnot _ (by simp) hqd.2.1, hnot _ (by simp) hqd.2.2⟩
        have ih' := ih (fun q hq => hqs q (List.mem_cons_of_mem _ hq))
          hrest_nodup c' hc'_disj (seen ++ [t]) hnodup'
        simp only [List.length_append, List.length_singleton] at ih'
        rw [show (fun res : List (List Bool) × List (List Bool × List Bool) =>
            !decide (seen ++ (a ++ b ++ c) :: res.1).Nodup) =
            fun res => !decide ((seen ++ [t]) ++ res.1).Nodup from
          funext fun res => by simp [t, List.append_assoc]]
        exact ih'
    simp only [List.mapM_cons, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure,
      PMF.map_bind]
    rw [hstep]
    simp only [pmf_norm, PMF.bind_apply]
    refine (tripleBind_add_const_le n seen B _ hinner).trans_eq ?_
    dsimp only [B]
    rw [← add_mul, ← Nat.cast_add, List.length_cons,
      Nat.choose_succ_succ' rest.length 1, Nat.choose_one_right, show (1 : ℕ) + 1 = 2 from rfl]
    congr 2
    ring

private theorem nmacCascadeProbeBlocks_valid {width ℓ : ℕ → ℕ} {n : ℕ}
    (hn : 1 ≤ n) (hFits : n ≤ width n) (hℓ : 3 ≤ ℓ n) :
    let valid := boundedBlockWordValid width ℓ
    ∀ q ∈ nmacCascadeProbeBlocks width n,
      valid n q.1 = true ∧ valid n q.2.1 = true ∧ valid n q.2.2 = true := by
  intro valid q hq
  have hwPos : 0 < width n := lt_of_lt_of_le hn hFits
  have hs0 : (List.replicate (width n) false).length = width n := List.length_replicate
  have hs1 : (true :: List.replicate (width n - 1) false).length = width n := by
    simp [Nat.sub_add_cancel hwPos]
  simp only [nmacCascadeProbeBlocks, List.mem_map, List.mem_range] at hq
  obtain ⟨i, _, rfl⟩ := hq
  have hm_len : (BitString.lowBits (2 * width n) i).length = 2 * width n :=
    BitString.length_lowBits _ _
  refine ⟨?_, ?_, ?_⟩
  · simp only [valid, boundedBlockWordValid_spec, hm_len]
    exact ⟨⟨2, Nat.mul_comm _ _⟩, Nat.mul_le_mul_right _ (by omega : 2 ≤ ℓ n)⟩
  · simp only [valid, boundedBlockWordValid_spec, List.length_append, hm_len, hs0]
    exact ⟨dvd_add ⟨2, Nat.mul_comm _ _⟩ (dvd_refl _), by nlinarith⟩
  · simp only [valid, boundedBlockWordValid_spec, List.length_append, hm_len, hs1]
    exact ⟨dvd_add ⟨2, Nat.mul_comm _ _⟩ (dvd_refl _), by nlinarith⟩

private theorem nmacCascadeProbeBlocks_pow_le {width : ℕ → ℕ} {n : ℕ}
    (hn : 1 ≤ n) (hFits : n ≤ width n) : 2 ^ n + 1 ≤ 2 ^ (2 * width n) := by
  have hpos : 2 ≤ 2 ^ n := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 2) hn
  have h2n : 2 ^ n + 1 ≤ 2 ^ (2 * n) := by
    rw [Nat.two_mul, pow_add]
    nlinarith
  exact h2n.trans (Nat.pow_le_pow_right (by decide) (by omega))

private theorem nmacCascadeProbeBlocks_flatMap_nodup {width : ℕ → ℕ} {n : ℕ}
    (hn : 1 ≤ n) (hFits : n ≤ width n) :
    ((nmacCascadeProbeBlocks width n).flatMap fun q => [q.1, q.2.1, q.2.2]).Nodup := by
  have hwPos : 0 < width n := lt_of_lt_of_le hn hFits
  let s₀ := List.replicate (width n) false
  let s₁ := true :: List.replicate (width n - 1) false
  have hs0 : s₀.length = width n := List.length_replicate
  have hs1 : s₁.length = width n := by simp [s₁, Nat.sub_add_cancel hwPos]
  have hs01 : s₀ ≠ s₁ := fun heq => by
    have h0 := congrArg List.head? heq
    simp [s₀, s₁, List.head?_replicate] at h0
  have hpow := nmacCascadeProbeBlocks_pow_le hn hFits
  let blk (i : ℕ) : List Bool × List Bool × List Bool :=
    (BitString.lowBits (2 * width n) i,
     BitString.lowBits (2 * width n) i ++ s₀,
     BitString.lowBits (2 * width n) i ++ s₁)
  change (((List.range (2 ^ n + 1)).map blk).flatMap fun q => [q.1, q.2.1, q.2.2]).Nodup
  rw [List.flatMap_map]
  have hcomp : ∀ l : List ℕ, (∀ i ∈ l, i < 2 ^ n + 1) → l.Nodup →
      (l.flatMap fun i => [(blk i).1, (blk i).2.1, (blk i).2.2]).Nodup := by
    intro l hl hnod
    induction l with
    | nil => simp
    | cons i rest ih =>
      have hi := hl i List.mem_cons_self
      have hrest_lt : ∀ j ∈ rest, j < 2 ^ n + 1 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
      rw [List.flatMap_cons]
      refine List.nodup_append.mpr ⟨?_, ih hrest_lt (List.nodup_cons.mp hnod).2, ?_⟩
      · simp only [blk, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, and_true, not_false_eq_true]
        refine ⟨⟨?_, ?_⟩, fun h => hs01 (List.append_cancel_left h)⟩ <;>
          exact fun h => by have := congrArg List.length h; simp [hs0, hs1] at this; omega
      · intro x hx y hy hxy
        subst hxy
        obtain ⟨j, hj, hy⟩ := List.mem_flatMap.mp hy
        have hlow_ne : BitString.lowBits (2 * width n) i ≠ BitString.lowBits (2 * width n) j :=
          fun heq => ((List.nodup_cons.mp hnod).1)
            ((BitString.lowBits_injective_of_lt (lt_of_lt_of_le hi hpow)
              (lt_of_lt_of_le (hrest_lt j hj) hpow) heq) ▸ hj)
        simp only [blk, List.mem_cons, List.not_mem_nil, or_false] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with hy | hy | hy
        · exact hlow_ne hy
        · have := congrArg List.length hy; simp [hs0] at this; omega
        · have := congrArg List.length hy; simp [hs1] at this; omega
        · have := congrArg List.length hy; simp [hs0] at this; omega
        · exact hlow_ne (List.append_cancel_right hy)
        · have := congrArg (List.drop (2 * width n)) hy
          simp only [List.drop_left', BitString.length_lowBits] at this
          exact hs01 this
        · have := congrArg List.length hy; simp [hs1] at this; omega
        · have := congrArg (List.drop (2 * width n)) hy
          simp only [List.drop_left', BitString.length_lowBits] at this
          exact hs01 this.symm
        · exact hlow_ne (List.append_cancel_right hy)
  exact hcomp _ (fun i hi => List.mem_range.mp hi) List.nodup_range

private theorem nmacCascade_pigeonhole_eq {width : ℕ → ℕ}
    {F : List Bool → List Bool → List Bool}
    (hLen : ∀ key block, block.length = width key.length → (F key block).length = key.length)
    {n : ℕ} {hk : List Bool} (hh : hk.length = n) :
    ∃ i j : Fin (2 ^ n + 1), i ≠ j ∧
      cascadeFamily width F hk (BitString.lowBits (2 * width n) i.val) =
        cascadeFamily width F hk (BitString.lowBits (2 * width n) j.val) := by
  let stateFn (i : Fin (2 ^ n + 1)) : BitString n :=
    BitString.ofList n (cascadeFamily width F hk (BitString.lowBits (2 * width n) i.val))
  have hcard : Fintype.card (BitString n) < Fintype.card (Fin (2 ^ n + 1)) := by
    simp
  obtain ⟨i, j, hij, hst⟩ := Fintype.exists_ne_map_eq_of_card_lt stateFn hcard
  have hcas_i : (cascadeFamily width F hk (BitString.lowBits (2 * width n) i.val)).length = n := by
    rw [length_cascadeFamily hLen, hh]
  have hcas_j : (cascadeFamily width F hk (BitString.lowBits (2 * width n) j.val)).length = n := by
    rw [length_cascadeFamily hLen, hh]
  refine ⟨i, j, hij, ?_⟩
  have := congrArg List.ofFn hst
  simpa [stateFn, BitString.ofFn_ofList hcas_i, BitString.ofFn_ofList hcas_j] using this

/-- **Universal `O(2 ^ n)`-query real-game success of `nmacCascadeCollisionDistinguisher`:**
for **every** length-preserving base function `F` (`∀ k b, b.length = width k.length →
(F k b).length = k.length`), when `1 ≤ n ≤ width n`, `nmacCascadeCollisionDistinguisher width`
accepts with exact probability `1` in `hashThenPRFWordRealGame` (even if `F` is ideal). -/
theorem eval_hashThenPRFWordRealGame_nmacCascadeCollision {width ℓ : ℕ → ℕ}
    {F : List Bool → List Bool → List Bool}
    (hLen : ∀ key block, block.length = width key.length → (F key block).length = key.length)
    {n : ℕ} (hn : 1 ≤ n) (hFits : n ≤ width n) (hℓ : 3 ≤ ℓ n) :
    let valid := boundedBlockWordValid width ℓ
    ProbComp.eval (hashThenPRFWordRealGame id valid (nmacDigest width F) F
      (nmacCascadeCollisionDistinguisher width) n) = PMF.pure true := by
  intro valid
  let s₀ := List.replicate (width n) false
  let s₁ := true :: List.replicate (width n - 1) false
  have hmem_valid := nmacCascadeProbeBlocks_valid hn hFits hℓ
  have hpow := nmacCascadeProbeBlocks_pow_le hn hFits
  simp only [hashThenPRFWordRealGame, nmacCascadeCollisionDistinguisher, ProbComp.eval_bind,
    BitString.eval_sampleList, ProbOracleComp.run_bind, ProbOracleComp.run_mapM,
    ProbOracleComp.run_map, ProbOracleComp.run_query, ProbOracleComp.run_pure, map_pure,
    List.mapM_pure, pure_bind, ProbComp.eval_pure]
  refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun hk hhk => ?_).trans
    (PMF.bind_const _ _)
  refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun fk _ => ?_).trans
    (PMF.bind_const _ _)
  have hh : hk.length = n := BitString.length_of_mem_support_uniformList hhk
  obtain ⟨i, j, hij, hcas_eq⟩ := nmacCascade_pigeonhole_eq hLen hh
  have hdiv (k : ℕ) : width hk.length ∣ (BitString.lowBits (2 * width n) k).length := by
    rw [hh, BitString.length_lowBits]; exact ⟨2, Nat.mul_comm _ _⟩
  let outFn : List Bool × List Bool × List Bool → List Bool := fun q =>
    (List.take n (if valid n q.1 = true then hashThenPRF (nmacDigest width F n) F (hk, fk) q.1
      else [])) ++
    (List.take n (if valid n q.2.1 = true then hashThenPRF (nmacDigest width F n) F (hk, fk) q.2.1
      else [])) ++
    (List.take n (if valid n q.2.2 = true then hashThenPRF (nmacDigest width F n) F (hk, fk) q.2.2
      else []))
  let blk (k : ℕ) :=
    (BitString.lowBits (2 * width n) k,
     BitString.lowBits (2 * width n) k ++ s₀,
     BitString.lowBits (2 * width n) k ++ s₁)
  have heq_out : outFn (blk i.val) = outFn (blk j.val) := by
    have hvi := hmem_valid _ (List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, rfl⟩)
    have hvj := hmem_valid _ (List.mem_map.mpr ⟨j.val, List.mem_range.mpr j.isLt, rfl⟩)
    simp [valid, s₀, s₁, outFn, blk, hvi.1, hvi.2.1, hvi.2.2, hvj.1, hvj.2.1, hvj.2.2,
      hashThenPRF, nmacDigest, cascadeFamily_append hLen hk (hdiv i.val),
      cascadeFamily_append hLen hk (hdiv j.val), hcas_eq]
  have hnot_nodup : ¬ ((nmacCascadeProbeBlocks width n).map outFn).Nodup := by
    intro hnod
    have hbij := List.inj_on_of_nodup_map hnod
      (List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, rfl⟩)
      (List.mem_map.mpr ⟨j.val, List.mem_range.mpr j.isLt, rfl⟩) heq_out
    exact hij (Fin.ext (BitString.lowBits_injective_of_lt
      (lt_of_lt_of_le i.isLt hpow) (lt_of_lt_of_le j.isLt hpow) (congrArg Prod.fst hbij)))
  change PMF.pure (!decide ((nmacCascadeProbeBlocks width n).map outFn).Nodup) = PMF.pure true
  simp [hnot_nodup]

/-- **Ideal collision upper bound for `nmacCascadeCollisionDistinguisher`:** against a fresh random
function on valid words (`1 ≤ n ≤ width n`, `3 ≤ ℓ n`), all `3 * (2 ^ n + 1)` queries are distinct
and valid, giving acceptance probability at most `(2 ^ n + 1).choose 2 / 8 ^ n ≤ 2 ^ (-n)`. -/
theorem eval_hashThenPRFWordIdealRun_nmacCascadeCollision_le {width ℓ : ℕ → ℕ} {n : ℕ}
    (hn : 1 ≤ n) (hFits : n ≤ width n) (hℓ : 3 ≤ ℓ n) :
    let valid := boundedBlockWordValid width ℓ
    (ProbComp.eval (hashThenPRFWordIdealRun id valid
      (nmacCascadeCollisionDistinguisher width) (n, []))).map Prod.fst true ≤
      ((2 : ℝ≥0∞) ^ n)⁻¹ := by
  intro valid
  have hprob := prob_not_nodup_triples_le (n := n) (valid := valid n)
    (nmacCascadeProbeBlocks width n) (nmacCascadeProbeBlocks_valid hn hFits hℓ)
    (nmacCascadeProbeBlocks_flatMap_nodup hn hFits) [] (fun _ _ => by simp) [] List.nodup_nil
  simp only [List.length_nil, mul_zero, zero_add, nmacCascadeProbeBlocks, List.length_map,
    List.length_range, List.nil_append] at hprob
  have heval_eq :
      (ProbComp.eval (hashThenPRFWordIdealRun id valid
          (nmacCascadeCollisionDistinguisher width) (n, []))).map Prod.fst =
        ((ProbOracleComp.runWith (fun req s =>
            ProbComp.eval (cachedRandomFunctionOracle (valid n) n req.2 s))
          ((nmacCascadeProbeBlocks width n).mapM (tripleProbeComp n)) []).map
          fun res => !decide res.1.Nodup) := by
    simp only [hashThenPRFWordIdealRun, ProbOracleComp.eval_runState,
      nmacCascadeCollisionDistinguisher, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure,
      PMF.map_bind, PMF.pure_map]
    rfl
  rw [heval_eq]
  refine hprob.trans ?_
  have hpos : 2 ≤ 2 ^ n := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 2) hn
  have hchoose_le : (2 ^ n + 1).choose 2 ≤ 2 ^ (2 * n) := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel]
    refine Nat.div_le_of_le_mul ?_
    rw [Nat.two_mul n, pow_add]
    nlinarith
  have h3 : (2 : ℝ≥0∞) ^ (3 * n) = (2 : ℝ≥0∞) ^ (2 * n) * (2 : ℝ≥0∞) ^ n := by
    rw [← pow_add, show 2 * n + n = 3 * n by omega]
  have hne0 : (2 : ℝ≥0∞) ≠ 0 := by simp
  have hneTop : (2 : ℝ≥0∞) ≠ ⊤ := by simp
  rw [h3, ENNReal.mul_inv (Or.inl (pow_ne_zero _ hne0)) (Or.inl (ENNReal.pow_ne_top hneTop))]
  have hle1 : ((2 ^ n + 1).choose 2 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ (2 * n))⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, ENNReal.div_le_iff_le_mul (Or.inl (pow_ne_zero _ hne0))
      (Or.inl (ENNReal.pow_ne_top hneTop))]
    simpa only [one_mul, Nat.cast_pow, Nat.cast_ofNat] using
      (Nat.cast_le (α := ℝ≥0∞)).mpr hchoose_le
  simpa only [← mul_assoc] using
    (mul_le_mul_of_nonneg_right hle1 (by positivity)).trans_eq (one_mul _)

/-- **Universal chaining-state collision lower bound:** for **every** base family `F` satisfying
`hLen`, whenever `1 ≤ n ≤ width n` and `3 ≤ ℓ n`, the `3 * (2 ^ n + 1)`-query distinguisher
`nmacCascadeCollisionDistinguisher width` achieves NMAC advantage at least `1 - 2 ^ (-n)` (and
therefore `≥ 1 / 2`). -/
theorem advantage_nmac_cascadeCollision_ge {width ℓ : ℕ → ℕ}
    {F : List Bool → List Bool → List Bool}
    (hLen : ∀ key block, block.length = width key.length → (F key block).length = key.length)
    {n : ℕ} (hn : 1 ≤ n) (hFits : n ≤ width n) (hℓ : 3 ≤ ℓ n) :
    let valid := boundedBlockWordValid width ℓ
    1 - ((2 : ℝ≥0) ^ n)⁻¹ ≤
      Game.advantage
        (ProbComp.eval (hashThenPRFWordRealGame id valid (nmacDigest width F) F
          (nmacCascadeCollisionDistinguisher width) n))
        ((ProbComp.eval (hashThenPRFWordIdealRun id valid
          (nmacCascadeCollisionDistinguisher width) (n, []))).map Prod.fst) := by
  intro valid
  have hreal := eval_hashThenPRFWordRealGame_nmacCascadeCollision hLen (ℓ := ℓ) hn hFits hℓ
  have hideal := eval_hashThenPRFWordIdealRun_nmacCascadeCollision_le (width := width) (ℓ := ℓ)
    hn hFits hℓ
  have hideal_nn :
      (((ProbComp.eval (hashThenPRFWordIdealRun id valid
          (nmacCascadeCollisionDistinguisher width) (n, []))).map Prod.fst) true).toNNReal ≤
        ((2 : ℝ≥0) ^ n)⁻¹ := by
    have hfin : ((2 : ℝ≥0∞) ^ n)⁻¹ ≠ ⊤ := by finiteness
    have hle := ENNReal.toNNReal_mono hfin hideal
    ennreal_to_nnreal at hle
    exact hle
  rw [hreal, Game.advantage_pure_true_left, Game.failProbability_eq, Game.succProbability]
  exact tsub_le_tsub_left hideal_nn 1

/-- **Universal `Game.WithinQueries` birthday floor:** no base family `F` preserving lengths
can achieve concrete query-bounded NMAC error strictly below `1 - 2 ^ (-n)` at query budget
`3 * (2 ^ n + 1)` whenever `1 ≤ n ≤ width n` and `3 ≤ ℓ n`, proving that the `(Q.choose 2) / 2^n`
collision term cannot be eliminated by strengthening `F`. -/
theorem not_indistinguishableWithin_nmac_withinQueries_universal {width ℓ : ℕ → ℕ}
    {F : List Bool → List Bool → List Bool}
    (hLen : ∀ key block, block.length = width key.length → (F key block).length = key.length)
    {ε : ℕ → ℕ → ℝ≥0} {n : ℕ} (hn : 1 ≤ n) (hFits : n ≤ width n) (hℓ : 3 ≤ ℓ n)
    (hε : ε n (3 * (2 ^ n + 1)) < 1 - ((2 : ℝ≥0) ^ n)⁻¹) :
    let valid := boundedBlockWordValid width ℓ
    ¬ Game.IndistinguishableWithin
      (fun A m => ProbComp.eval (hashThenPRFWordRealGame id valid (nmacDigest width F) F A m))
      (fun A m => (ProbComp.eval (hashThenPRFWordIdealRun id valid A (m, []))).map Prod.fst)
      Game.WithinQueries ε :=
  Game.IndistinguishableWithin.not_of_lt n (3 * (2 ^ n + 1))
    (nmacCascadeCollisionDistinguisher width)
    (isQueryBounded_nmacCascadeCollisionDistinguisher width n)
    (hε.trans_le (advantage_nmac_cascadeCollision_ge hLen hn hFits hℓ))

end Separations

end PRF

end Cslib.Crypto
