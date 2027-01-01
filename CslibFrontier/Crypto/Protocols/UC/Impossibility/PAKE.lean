/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.Impossibility.PAKE.Coupling
public import CslibFrontier.Crypto.Protocols.UC.Impossibility.PAKE.IdealBounds
public import CslibFrontier.Crypto.Protocols.UC.Impossibility.PAKE.RealExec
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Probability.PMF.Bind

/-!
# Plain-Model Impossibility and Quantitative Trade-Off for UC PAKE (`fpake`)

This module proves concrete quantitative trade-offs and asymptotic impossibility for realizing the
ideal two-party symmetric password-authenticated key exchange functionality `fpake`
(`CslibFrontier/Crypto/Protocols/UC/Functionality/PAKE.lean`) by a plain-model, finite-round,
two-party protocol without trusted setup (no CRS, no random oracle, no PKI).

It re-exports:
* `CslibFrontier.Crypto.Protocols.UC.Impossibility.PAKE.IdealStep` and
  `CslibFrontier.Crypto.Protocols.UC.Impossibility.PAKE.IdealBounds`: ideal-side pre-guess view,
  `noGuess1` coupling, and the `2 * epsPwd` single-online-guess secrecy bound.
* `CslibFrontier.Crypto.Protocols.UC.Impossibility.PAKE.Defs`: `PlainPAKEProtocol` interface,
  `toProtocol` embedding, distinguishing environments, and query/poly/external-query budgets.
* `CslibFrontier.Crypto.Protocols.UC.Impossibility.PAKE.RealExec`: exact real-world execution laws
  (`eval_exec_honestPAKEEnv`, `eval_exec_real_pakeMatchEnv`).
* `CslibFrontier.Crypto.Protocols.UC.Impossibility.PAKE.Coupling`: ideal `C = {1}` matching upper
  bound (`succProbability_exec_fpake_pakeMatchEnv_le`).

## Proof overview

The argument adapts the simulator-embedding technique of [CanettiFischlin2001] to `fpake`'s
single-online-guess semantics:

1. **Corrupted-party-`1` matching environment (`C = {1}`, `pakeMatchEnv`):** samples
   `pw <- samplePwd k`, starts honest party `0` on `(sid, pw)`, emulates honest party `1` across
   `rounds k` alternating exchanges, and accepts iff honest party `0` outputs the same key
   `some (.key k)` that party `1` computed. Real execution equals `prot.acceptProb samplePwd sid k`
   (`eval_exec_real_pakeMatchEnv`); ideal execution with simulator `S1` is bounded by real `C = {0}`
   `pakeExtractEnv` success plus `epsKey` (`succProbability_exec_fpake_pakeMatchEnv_le`).
2. **Corrupted-party-`0` extraction environment (`C = {0}`, `pakeExtractEnv`):** samples
   `pw <- samplePwd k`, starts honest party `1` on `(sid, pw)`, and embeds `S1 k {1}` against honest
   party `1` and `fpakePreGuessStep sid`, halting on `S1`'s first unclosed `testPwd sid 0 g` and
   outputting `decide (g = pw)`. Ideal execution against any simulator `S0` (even unbounded in calls
   and local computation) is bounded by `2 * epsPwd` (`fpake_single_guess_secrecy_corrupt0`).

Combining both gives `acceptProb <= 2 * epsPwd + epsKey + adv1 + adv0`
(`acceptProb_le_two_pwd_add_key_add_advantage`), yielding concrete and asymptotic refutations
(`acceptProb_le_of_indistinguishableWithin`, `not_emulatesDummyWithin_fpake`,
`not_realizesWithin_fpake`, `not_realizes_fpake`, `not_realizes_fpakeUniform`,
`not_realizes_fpakeUniform_of_perfectlyComplete`).

## Model and scope

All definitions and theorems are original library adaptations (`sources := []`; no literal
correspondence to a published theorem is claimed) in `cslib-frontier`'s statistical,
unbounded-local-computation, static-corruption, call-bounded, pull-based UC port model:

* **Unbounded local computation and `testPwd` extraction:** `IsBounded`, `IsQueryBounded`, and
  `PolyBounded` count oracle queries and private random draws only, not Turing-machine runtime.
  Because `pakeExtractEnv` executes `S1` itself inside the `C = {0}` environment, even an
  unbounded-local-computation `S1` that extracts `pw` straight-line via `testPwd` violates
  `fpake`'s `2 * epsPwd` single-guess secrecy bound in `C = {0}` (even against unbounded `S0`).
* **Static simulator choice:** `Realizes` fixes `S k C` before the environment is chosen; the proof
  uses `S1 = S . {1}` and `S0 = S . {0}`. Environment-dependent simulators and computational PPT
  UC PAKE impossibility are not covered here.
* **Protocol class (`PlainPAKEProtocol`):** covers two-party, finite-round (`rounds k`
  alternating `0 -> 1`, `1 -> 0` exchanges; `1`-first protocols fit by taking `0`'s leading
  message to be dummy), write-once, pull-based plain-model protocols without setup. While the
  concrete trade-offs (`acceptProb_le_two_pwd_add_key_add_advantage`,
  `acceptProb_le_of_indistinguishableWithin`) allow arbitrary `rounds : Nat -> Nat`, the
  `EmulatesDummyWithin`, `RealizesWithin`, and `Realizes` impossibility theorems
  (`not_emulatesDummyWithin_fpake` through `not_realizes_fpakeUniform_of_perfectlyComplete`)
  require a polynomial round bound `hR : forall k, prot.rounds k <= pR.eval k` and a polynomial
  party-`1` call bound `Party1Bounded`. Adaptive
  schedules and multi-session-correlated protocols are not modeled.
* **Single session against multi-session `fpake`:** the distinguishing environments open one
  session `sid`, which suffices to refute realizing full multi-session `fpake`.

## Main results

* `Cslib.Crypto.Protocols.UC.PAKE.succProbability_exec_fpake_pakeExtractEnv_le`,
  `Cslib.Crypto.Protocols.UC.PAKE.acceptProb_le_two_pwd_add_key_add_advantage`,
  `Cslib.Crypto.Protocols.UC.PAKE.acceptProb_le_of_indistinguishableWithin`.
* `Cslib.Crypto.Protocols.UC.PAKE.not_emulatesDummyWithin_fpake`,
  `Cslib.Crypto.Protocols.UC.PAKE.not_realizesWithin_fpake`,
  `Cslib.Crypto.Protocols.UC.PAKE.not_realizes_fpake`,
  `Cslib.Crypto.Protocols.UC.PAKE.not_realizes_fpakeUniform`,
  `Cslib.Crypto.Protocols.UC.PAKE.not_realizes_fpakeUniform_of_perfectlyComplete`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution framework.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001]:
  corrupted-party simulator-embedding technique (background context).
* Mathematical background context (locator not verified): R. Canetti, S. Halevi, J. Katz,
  Y. Lindell, and P. MacKenzie, *Universally Composable Password-Based Key Exchange*
  (EUROCRYPT 2005).
-/

namespace Cslib.Crypto.Protocols.UC.PAKE

open Polynomial Probability Cslib.Crypto Cslib.Crypto.Protocols.UC
open scoped ENNReal NNReal

variable {State0 State1 Msg Key : Type}

private theorem queriesSatisfy_pakeExtractLoop (sid : PAKESessionId) (S₁ : PlainPAKESim Msg Key)
    (κ : ℕ) : ∀ rem stS comp, ProbOracleComp.QueriesSatisfy
      (Sum.elim (fun _ => False) (fun _ => True))
      (pakeExtractLoop sid S₁ κ rem stS comp)
  | 0, _, _ => .pure _
  | rem + 1, stS, comp =>
    .bind (ProbOracleComp.QueriesSatisfy.sample _) fun
      | .inl _ => .pure _
      | .inr ((r₀, stS'), comp') => by
        rcases r₀ with _ | ⟨(_ | m₀) | _ | _⟩ <;> try exact .pure _
        refine .bind (ProbOracleComp.QueriesSatisfy.query trivial) fun _ =>
          .bind (ProbOracleComp.QueriesSatisfy.query trivial) fun r₁ => ?_
        rcases r₁ with _ | ⟨_ | (_ | m₁) | _⟩ <;> try exact .pure _
        exact .bind (ProbOracleComp.QueriesSatisfy.sample _) fun
          | .inl _ => .pure _
          | .inr ((_, stS''), comp'') =>
            queriesSatisfy_pakeExtractLoop sid S₁ κ rem stS'' comp''

/-- Ideal `C = {0}` `pakeExtractEnv` success probability against any simulator `S0` is bounded by
`2 * epsPwd`. -/
public theorem succProbability_exec_fpake_pakeExtractEnv_le (rounds : ℕ → ℕ)
    (sampleKey : ℕ → ProbComp Key) (samplePwd : ℕ → ProbComp (List Bool))
    (sid : PAKESessionId) (S₁ S₀ : PlainPAKESim Msg Key) (κ : ℕ) (z : List Bool)
    {εPwd : ℝ≥0} (hPwd : ∀ pw, (samplePwd κ).eval pw ≤ εPwd) :
    Game.succProbability (exec (fpake sampleKey).toProtocol S₀ {0}
      (pakeExtractEnv rounds samplePwd sid S₁) κ z).eval ≤ 2 * εPwd := by
  have hno := OracleComp.QueriesSatisfy.bind
    (ProbOracleComp.QueriesSatisfy.sample (S₁ κ {1}).init) fun stS =>
    queriesSatisfy_pakeExtractLoop sid S₁ κ (rounds κ) stS false
  have heq : pakeExtractEnv rounds samplePwd sid S₁ =
      pakeGuessEnv samplePwd sid (fun κ' _ => do
        let stS ← ProbOracleComp.sample (S₁ κ' {1}).init
        pakeExtractLoop sid S₁ κ' (rounds κ') stS false) := by
    funext κ' z'
    simp [pakeExtractEnv, pakeGuessEnv]
  rw [heq]
  exact fpake_single_guess_secrecy_corrupt0 sampleKey samplePwd sid S₀
    (fun κ' _ => do
      let stS ← ProbOracleComp.sample (S₁ κ' {1}).init
      pakeExtractLoop sid S₁ κ' (rounds κ') stS false) κ z hno hPwd

/-- **Quantitative plain-model UC PAKE trade-off:** honest key agreement is bounded by
`2 * epsPwd + epsKey + adv1 + adv0`. -/
public theorem acceptProb_le_two_pwd_add_key_add_advantage [DecidableEq Key]
    (prot : PlainPAKEProtocol State0 State1 Msg Key)
    (samplePwd : ℕ → ProbComp (List Bool)) (sampleKey : ℕ → ProbComp Key)
    (sid : PAKESessionId) (S₁ S₀ : PlainPAKESim Msg Key) (κ : ℕ) (z : List Bool)
    {εPwd εKey : ℝ≥0}
    (hPwd : ∀ pw, (samplePwd κ).eval pw ≤ εPwd)
    (hKey : ∀ k, (sampleKey κ).eval k ≤ εKey) :
    prot.acceptProb samplePwd sid κ ≤
      2 * εPwd + εKey +
      advantage prot.toProtocol (fpake sampleKey).toProtocol (dummyAdversary 2 _ _) S₁ {1}
        (pakeMatchEnv prot samplePwd sid) κ z +
      advantage prot.toProtocol (fpake sampleKey).toProtocol (dummyAdversary 2 _ _) S₀ {0}
        (pakeExtractEnv prot.rounds samplePwd sid S₁) κ z := by
  have h1 : prot.acceptProb samplePwd sid κ ≤
      Game.succProbability (exec (fpake sampleKey).toProtocol S₁ {1}
        (pakeMatchEnv prot samplePwd sid) κ z).eval +
      advantage prot.toProtocol (fpake sampleKey).toProtocol (dummyAdversary 2 _ _) S₁ {1}
        (pakeMatchEnv prot samplePwd sid) κ z := by
    rw [PlainPAKEProtocol.acceptProb, ← eval_exec_real_pakeMatchEnv prot samplePwd sid κ z]
    exact Game.succProbability_le_add_of_advantage_le le_rfl
  have h2 := succProbability_exec_fpake_pakeMatchEnv_le prot samplePwd sampleKey sid S₁ κ z z hKey
  have h3 : Game.succProbability (exec prot.toProtocol (dummyAdversary 2 _ _) {0}
        (pakeExtractEnv prot.rounds samplePwd sid S₁) κ z).eval ≤
      Game.succProbability (exec (fpake sampleKey).toProtocol S₀ {0}
        (pakeExtractEnv prot.rounds samplePwd sid S₁) κ z).eval +
      advantage prot.toProtocol (fpake sampleKey).toProtocol (dummyAdversary 2 _ _) S₀ {0}
        (pakeExtractEnv prot.rounds samplePwd sid S₁) κ z :=
    Game.succProbability_le_add_of_advantage_le le_rfl
  have h4 := succProbability_exec_fpake_pakeExtractEnv_le prot.rounds sampleKey samplePwd sid
    S₁ S₀ κ z hPwd
  rw [← NNReal.coe_le_coe] at h1 h2 h3 h4 ⊢
  push_cast at h1 h2 h3 h4 ⊢
  linarith

/-- Concrete `Game.IndistinguishableWithin` lower bound for plain-model UC PAKE. -/
public theorem acceptProb_le_of_indistinguishableWithin [DecidableEq Key]
    {prot : PlainPAKEProtocol State0 State1 Msg Key}
    {samplePwd : ℕ → ProbComp (List Bool)} {sampleKey : ℕ → ProbComp Key}
    {sid : PAKESessionId} {S₁ S₀ : PlainPAKESim Msg Key}
    {κ pPwd pInit pStep pFin tS : ℕ} (z : List Bool)
    {εPwd εKey : ℝ≥0} {ε₁ ε₀ : ℕ → ℕ → ℝ≥0}
    (hPwdProb : ∀ pw, (samplePwd κ).eval pw ≤ εPwd)
    (hKeyProb : ∀ k, (sampleKey κ).eval k ≤ εKey)
    (hPwdB : (samplePwd κ).IsQueryBounded pPwd)
    (hInit : ∀ pw, (prot.init1 κ sid pw).IsQueryBounded pInit)
    (hStep : ∀ t st m, (prot.step1 κ t st m).IsQueryBounded pStep)
    (hFin : ∀ st, (prot.finish1 κ st).IsQueryBounded pFin)
    (hS : (S₁ κ {1}).IsBounded tS)
    (h1 : Game.IndistinguishableWithin
      (fun (Z : Environment 2 PAKEInput (PAKEOutput Key)
        (RoutedNetQ 2 PAKEInput (PlainPAKENetQ Msg))
        (RoutedNetR (PAKEOutput Key) (PlainPAKENetR Msg))) κ' =>
        (exec prot.toProtocol (dummyAdversary 2 _ _) {1} Z κ' z).eval)
      (fun Z κ' => (exec (fpake sampleKey).toProtocol S₁ {1} Z κ' z).eval)
      (fun κ' q Z => OracleComp.IsQueryBounded (Z κ' z) q) ε₁)
    (h0 : Game.IndistinguishableWithin
      (fun (Z : Environment 2 PAKEInput (PAKEOutput Key)
        (RoutedNetQ 2 PAKEInput (PlainPAKENetQ Msg))
        (RoutedNetR (PAKEOutput Key) (PlainPAKENetR Msg))) κ' =>
        (exec prot.toProtocol (dummyAdversary 2 _ _) {0} Z κ' z).eval)
      (fun Z κ' => (exec (fpake sampleKey).toProtocol S₀ {0} Z κ' z).eval)
      (fun κ' q Z => OracleComp.IsQueryBounded (Z κ' z) q) ε₀) :
    prot.acceptProb samplePwd sid κ ≤
      2 * εPwd + εKey +
      ε₁ κ (pPwd + pInit + pFin + prot.rounds κ * (pStep + 2) + 2) +
      ε₀ κ (pPwd + tS + 1 + prot.rounds κ * (2 * tS + 2)) :=
  (acceptProb_le_two_pwd_add_key_add_advantage prot samplePwd sampleKey sid S₁ S₀ κ z
    hPwdProb hKeyProb).trans (add_le_add
    (add_le_add le_rfl (h1 κ _ _ (isQueryBounded_pakeMatchEnv prot hPwdB hInit hStep hFin z)))
    (h0 κ _ _ (isQueryBounded_pakeExtractEnv prot.rounds sid hPwdB hS z)))

/-- Concrete impossibility against the dummy adversary (`EmulatesDummyWithin`). -/
public theorem not_emulatesDummyWithin_fpake [DecidableEq Key]
    {prot : PlainPAKEProtocol State0 State1 Msg Key}
    {pR : Polynomial ℕ} (hR : ∀ κ, prot.rounds κ ≤ pR.eval κ)
    {samplePwd : ℕ → ProbComp (List Bool)} {sampleKey : ℕ → ProbComp Key}
    {sid : PAKESessionId} {pPwd pL pD : Polynomial ℕ}
    (hPwdB : ∀ κ, (samplePwd κ).IsQueryBounded (pPwd.eval κ))
    (hL : ∀ κ, prot.Party1Bounded κ (pL.eval κ))
    (ε : Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ) {εPwd εKey : ℝ≥0}
    (hPwdProb : ∀ pw, (samplePwd κ).eval pw ≤ εPwd)
    (hKeyProb : ∀ k, (sampleKey κ).eval k ≤ εKey)
    (hgap : 2 * εPwd + εKey + ε (pPwd + pL + pL + pR * (pL + 2) + 2) κ +
        ε (pPwd + pD + 1 + pR * (2 * pD + 2)) κ <
      prot.acceptProb samplePwd sid κ) :
    ¬ EmulatesDummyWithin prot.toProtocol (fpake sampleKey).toProtocol pD ε := by
  rintro ⟨S, hS_poly, hadv⟩
  refine not_lt_of_ge ?_ hgap
  grw [acceptProb_le_two_pwd_add_key_add_advantage prot samplePwd sampleKey sid S S κ []
      hPwdProb hKeyProb,
    hadv {1} _ _ (pakeMatchEnv_polyBounded prot hR hPwdB hL) κ [],
    hadv {0} _ _ (pakeExtractEnv_polyBounded hR sid hPwdB (fun κ' => hS_poly κ' {1})) κ []]

/-- Concrete impossibility of UC PAKE (`RealizesWithin`). -/
public theorem not_realizesWithin_fpake [DecidableEq Key]
    {prot : PlainPAKEProtocol State0 State1 Msg Key}
    {pR : Polynomial ℕ} (hR : ∀ κ, prot.rounds κ ≤ pR.eval κ)
    {samplePwd : ℕ → ProbComp (List Bool)} {sampleKey : ℕ → ProbComp Key}
    {sid : PAKESessionId} {pPwd pL g : Polynomial ℕ}
    (hPwdB : ∀ κ, (samplePwd κ).IsQueryBounded (pPwd.eval κ))
    (hL : ∀ κ, prot.Party1Bounded κ (pL.eval κ))
    (ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ) {εPwd εKey : ℝ≥0}
    (hPwdProb : ∀ pw, (samplePwd κ).eval pw ≤ εPwd)
    (hKeyProb : ∀ k, (sampleKey κ).eval k ≤ εKey)
    (hgap : ∀ pD, SimPolyBound g 1 pD →
      2 * εPwd + εKey + ε 1 (pPwd + pL + pL + pR * (pL + 2) + 2) κ +
        ε 1 (pPwd + pD + 1 + pR * (2 * pD + 2)) κ <
      prot.acceptProb samplePwd sid κ) :
    ¬ RealizesWithin prot.toProtocol (fpake sampleKey) g ε :=
  fun h => h.emulatesDummyWithin.elim fun pD ⟨hg, hd⟩ =>
    not_emulatesDummyWithin_fpake hR hPwdB hL (ε 1) κ hPwdProb hKeyProb (hgap pD hg) hd

/-- Asymptotic impossibility of plain-model UC PAKE against `fpake sampleKey`. -/
public theorem not_realizes_fpake [DecidableEq Key]
    {prot : PlainPAKEProtocol State0 State1 Msg Key}
    {pR : Polynomial ℕ} (hR : ∀ κ, prot.rounds κ ≤ pR.eval κ)
    {samplePwd : ℕ → ProbComp (List Bool)} {sampleKey : ℕ → ProbComp Key}
    {sid : PAKESessionId} {pPwd pL : Polynomial ℕ}
    (hPwdB : ∀ κ, (samplePwd κ).IsQueryBounded (pPwd.eval κ))
    (hL : ∀ κ, prot.Party1Bounded κ (pL.eval κ))
    {εPwd εKey : ℕ → ℝ≥0}
    (hPwdProb : ∀ κ pw, (samplePwd κ).eval pw ≤ εPwd κ)
    (hKeyProb : ∀ κ k, (sampleKey κ).eval k ≤ εKey κ)
    {c : ℝ≥0} (hc : 0 < c)
    (hcomplete : ∀ᶠ κ in Filter.atTop,
      2 * εPwd κ + εKey κ + c ≤ prot.acceptProb samplePwd sid κ) :
    ¬ Realizes prot.toProtocol (fpake sampleKey) := by
  intro hreal
  obtain ⟨S, pD, hS_poly, hsim⟩ := (emulates_iff_emulatesDummy _ _).mp hreal
  obtain ⟨ε₁, hε₁_neg, hε₁⟩ := hsim (pPwd + pL + pL + pR * (pL + 2) + 2)
  obtain ⟨ε₀, hε₀_neg, hε₀⟩ := hsim (pPwd + pD + 1 + pR * (2 * pD + 2))
  have ht : Filter.Tendsto (fun κ => ε₁ κ + ε₀ κ) Filter.atTop (nhds 0) := by
    simpa using (hε₁_neg.add hε₀_neg) 0
  obtain ⟨κ, hκ_c, hκ_lt⟩ := (hcomplete.and (ht.eventually_lt_const hc)).exists
  refine not_lt_of_ge ?_ (add_lt_add_left hκ_lt (2 * εPwd κ + εKey κ))
  rw [add_comm] at hκ_c
  grw [hκ_c, acceptProb_le_two_pwd_add_key_add_advantage prot samplePwd sampleKey sid S S κ []
      (hPwdProb κ) (hKeyProb κ),
    hε₁ {1} _ (pakeMatchEnv_polyBounded prot hR hPwdB hL) κ [],
    hε₀ {0} _ (pakeExtractEnv_polyBounded hR sid hPwdB (fun κ' => hS_poly κ' {1})) κ []]
  exact le_of_eq (by ac_rfl)

/-- Asymptotic impossibility of plain-model UC PAKE against `fpakeUniform keyLen`. -/
public theorem not_realizes_fpakeUniform
    {prot : PlainPAKEProtocol State0 State1 Msg (List Bool)}
    {pR : Polynomial ℕ} (hR : ∀ κ, prot.rounds κ ≤ pR.eval κ)
    {pwLen keyLen : ℕ → ℕ} {sid : PAKESessionId} {pL : Polynomial ℕ}
    (hL : ∀ κ, prot.Party1Bounded κ (pL.eval κ))
    {c : ℝ≥0} (hc : 0 < c)
    (hcomplete : ∀ᶠ κ in Filter.atTop,
      2 * ((2 : ℝ≥0) ^ pwLen κ)⁻¹ + ((2 : ℝ≥0) ^ keyLen κ)⁻¹ + c ≤
        prot.acceptProb (fun κ' => BitString.uniformBits (pwLen κ')) sid κ) :
    ¬ Realizes prot.toProtocol (fpakeUniform keyLen) :=
  not_realizes_fpake hR (pPwd := 1)
    (fun κ => by simpa only [Polynomial.eval_one] using
      BitString.uniformBits_isQueryBounded (pwLen κ)) hL
    (fun κ => BitString.eval_uniformBits_le (pwLen κ))
    (fun κ => BitString.eval_uniformBits_le (keyLen κ)) hc hcomplete

/-- No perfectly complete plain-model PAKE with polynomial round bound and polynomial party-`1`
call budget UC-realizes `fpakeUniform keyLen` whenever `2 <= pwLen k` and `2 <= keyLen k`
eventually. -/
public theorem not_realizes_fpakeUniform_of_perfectlyComplete
    {prot : PlainPAKEProtocol State0 State1 Msg (List Bool)}
    {pR : Polynomial ℕ} (hR : ∀ κ, prot.rounds κ ≤ pR.eval κ)
    {pwLen keyLen : ℕ → ℕ} {sid : PAKESessionId} {pL : Polynomial ℕ}
    (hL : ∀ κ, prot.Party1Bounded κ (pL.eval κ))
    (hpw : ∀ᶠ κ in Filter.atTop, 2 ≤ pwLen κ) (hkey : ∀ᶠ κ in Filter.atTop, 2 ≤ keyLen κ)
    (hcomp : prot.PerfectlyComplete (fun κ' => BitString.uniformBits (pwLen κ')) sid) :
    ¬ Realizes prot.toProtocol (fpakeUniform keyLen) := by
  refine not_realizes_fpakeUniform hR (pwLen := pwLen) (sid := sid) hL
    (c := (4 : ℝ≥0)⁻¹) (by positivity) ?_
  filter_upwards [hpw, hkey] with κ hpwκ hkeyκ
  rw [hcomp κ]
  have hp : ((2 : ℝ≥0) ^ pwLen κ)⁻¹ ≤ (4 : ℝ≥0)⁻¹ :=
    inv_anti₀ (by positivity) (by
      exact_mod_cast (show 4 ≤ 2 ^ pwLen κ from le_trans (by decide)
        (Nat.pow_le_pow_right (by decide) hpwκ)))
  have hk : ((2 : ℝ≥0) ^ keyLen κ)⁻¹ ≤ (4 : ℝ≥0)⁻¹ :=
    inv_anti₀ (by positivity) (by
      exact_mod_cast (show 4 ≤ 2 ^ keyLen κ from le_trans (by decide)
        (Nat.pow_le_pow_right (by decide) hkeyκ)))
  calc 2 * ((2 : ℝ≥0) ^ pwLen κ)⁻¹ + ((2 : ℝ≥0) ^ keyLen κ)⁻¹ + (4 : ℝ≥0)⁻¹
      ≤ 2 * (4 : ℝ≥0)⁻¹ + (4 : ℝ≥0)⁻¹ + (4 : ℝ≥0)⁻¹ :=
        add_le_add (add_le_add (mul_le_mul_right hp 2) hk) le_rfl
    _ = 1 := by norm_num

/-! ### Non-vacuous finite witnesses -/

/-- One-round plaintext-password PAKE protocol used for non-vacuity witnesses. -/
@[expose] public def plaintextPAKE (keyLen : ℕ → ℕ) :
    PlainPAKEProtocol (List Bool × Option (List Bool)) (Option (List Bool) × Option (List Bool))
      (List Bool) (List Bool) where
  rounds _ := 1
  init0 _ _ pw := pure (pw, none)
  init1 _ _ pw := pure (some pw, none)
  send0 _ _ st := pure (st.1, st)
  step1 κ _ st m₀ :=
    if st.1 == some m₀ then (fun k => (k, (st.1, some k))) <$> BitString.uniformBits (keyLen κ)
    else pure ([], (st.1, none))
  recv0 _ _ st m₁ := pure (st.1, some m₁)
  finish0 _ st := pure st.2
  finish1 _ st := pure st.2

private theorem plaintextPAKE_localBounded (keyLen : ℕ → ℕ) (κ : ℕ) :
    (plaintextPAKE keyLen).LocalBounded κ 1 := by
  refine ⟨fun _ _ => .pure _ _, fun _ _ => .pure _ _, fun _ _ => .pure _ _,
    fun _ st m₀ => ?_, fun _ _ _ => .pure _ _, fun _ => .pure _ _, fun _ => .pure _ _⟩
  dsimp only [plaintextPAKE]
  split_ifs
  · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (BitString.uniformBits_isQueryBounded _)
  · exact .pure _ _

private theorem plaintextPAKE_perfectlyComplete (pwLen keyLen : ℕ → ℕ) (sid : PAKESessionId) :
    (plaintextPAKE keyLen).PerfectlyComplete (fun κ => BitString.uniformBits (pwLen κ)) sid := by
  intro κ
  refine Game.succProbability_eq_one_iff.mpr ?_
  simp only [PlainPAKEProtocol.acceptGame, PlainPAKEProtocol.honestLoop, plaintextPAKE,
    ProbComp.eval_bind, ProbComp.eval_pure, beq_iff_eq, PMF.pure_bind, pmf_norm,
    Option.some.injEq, ↓reduceIte, ProbComp.eval_map, BitString.eval_uniformBits]
  refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun _ _ => ?_).trans
    (PMF.bind_const _ _)
  exact (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun _ _ => by
    ext b
    cases b <;> simp).trans (PMF.bind_const _ _)

/-- Non-vacuity witness: the `1`-round plaintext-password protocol is perfectly complete with
unit local call budget, yet cannot UC-realize `fpakeUniform (fun k => k + 2)`. -/
private example :
    ¬ Realizes (plaintextPAKE (fun κ => κ + 2)).toProtocol (fpakeUniform (fun κ => κ + 2)) :=
  not_realizes_fpakeUniform_of_perfectlyComplete (pR := 1) (fun _ => by simp [plaintextPAKE])
    (pwLen := fun κ => κ + 2) (sid := ⟨[]⟩) (pL := 1)
    (fun κ => by
      simpa only [Polynomial.eval_one] using (plaintextPAKE_localBounded _ κ).party1Bounded)
    (Filter.Eventually.of_forall fun κ => by omega)
    (Filter.Eventually.of_forall fun κ => by omega)
    (plaintextPAKE_perfectlyComplete _ _ ⟨[]⟩)

/-- Concrete `acceptProb_le_of_indistinguishableWithin` witness at `k = 0`, `pwLen = keyLen = 2`:
`plaintextPAKE` cannot be indistinguishable from `fpakeUniform` with error `1 / 16` on both sides
(`2 / 4 + 1 / 4 + 1 / 16 + 1 / 16 = 7 / 8 < 1`). -/
private example (S₁ S₀ : PlainPAKESim (List Bool) (List Bool)) (hS : (S₁ 0 {1}).IsBounded 1) :
    ¬ (Game.IndistinguishableWithin
        (fun (Z : Environment 2 PAKEInput (PAKEOutput (List Bool))
          (RoutedNetQ 2 PAKEInput (PlainPAKENetQ (List Bool)))
          (RoutedNetR (PAKEOutput (List Bool)) (PlainPAKENetR (List Bool)))) κ' =>
          (exec (plaintextPAKE (fun _ => 2)).toProtocol (dummyAdversary 2 _ _) {1} Z κ' []).eval)
        (fun Z κ' => (exec (fpakeUniform (fun _ => 2)).toProtocol S₁ {1} Z κ' []).eval)
        (fun κ' q Z => OracleComp.IsQueryBounded (Z κ' []) q) (fun _ _ => (16 : ℝ≥0)⁻¹) ∧
      Game.IndistinguishableWithin
        (fun (Z : Environment 2 PAKEInput (PAKEOutput (List Bool))
          (RoutedNetQ 2 PAKEInput (PlainPAKENetQ (List Bool)))
          (RoutedNetR (PAKEOutput (List Bool)) (PlainPAKENetR (List Bool)))) κ' =>
          (exec (plaintextPAKE (fun _ => 2)).toProtocol (dummyAdversary 2 _ _) {0} Z κ' []).eval)
        (fun Z κ' => (exec (fpakeUniform (fun _ => 2)).toProtocol S₀ {0} Z κ' []).eval)
        (fun κ' q Z => OracleComp.IsQueryBounded (Z κ' []) q) (fun _ _ => (16 : ℝ≥0)⁻¹)) := by
  rintro ⟨h1, h0⟩
  have hle := acceptProb_le_of_indistinguishableWithin
    (samplePwd := fun _ => BitString.uniformBits 2) (sid := ⟨[]⟩) (κ := 0) []
    (BitString.eval_uniformBits_le 2) (BitString.eval_uniformBits_le 2)
    (BitString.uniformBits_isQueryBounded 2)
    (fun _ => (plaintextPAKE_localBounded (fun _ => 2) 0).2.1 ⟨[]⟩ _)
    (plaintextPAKE_localBounded (fun _ => 2) 0).2.2.2.1
    (plaintextPAKE_localBounded (fun _ => 2) 0).2.2.2.2.2.2 hS h1 h0
  rw [plaintextPAKE_perfectlyComplete (fun _ => 2) (fun _ => 2) ⟨[]⟩ 0] at hle
  rw [← NNReal.coe_le_coe] at hle
  push_cast at hle
  norm_num at hle

end Cslib.Crypto.Protocols.UC.PAKE
