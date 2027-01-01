/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Impossibility.VSS.Hexagon
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Probability.PMF.RealExpect
import CslibFrontier.Tactic.SuppCases

/-!
# Plain-Model Impossibility of 3-Party UC Verifiable Secret Sharing (`n <= 3t`)

This module proves an original quantitative impossibility theorem for 3-party Verifiable Secret
Sharing against one statically corrupted party (`n = 3, t = 1`, without PKI or broadcast) against
the exact ideal VSS functionality `fvss 3 0 S L leak`
(`CslibFrontier/Crypto/Protocols/UC/Functionality/VSS.lean`) in this library's statistical,
call-bounded, static-corruption, pull-based UC execution model
(`CslibFrontier/Crypto/Protocols/UC/Execution.lean`), building on the 6-node hexagon coupling in
`CslibFrontier/Crypto/Protocols/UC/Impossibility/VSS/Hexagon.lean`.

## Protocol model and scope

* **Plain-model 3-party synchronous point-to-point VSS (`PlainVSSProtocol`):** parties
  `0, 1, 2 : Fin 3` (`0` = dealer, `1, 2` = receivers) initialize independent local states and
  private coins (`initParty`), process `.deal s` (dealer `0`) and `.openReq` locally, and run
  arbitrary fixed `dealRounds` dealing rounds and `openRounds` reconstruction rounds over private,
  authenticated point-to-point links (no PKI, no CRS, no broadcast).
* **Arbitrary leakage (`leak : S -> L`) and threshold-1 (`C.card <= 1`):** the proof uses only
  `fvss_validity` and `fvss_agreement`, so it applies to `fvss 3 0 S L leak` for every `S` with
  distinct `s0 != s1` and every `leak` (both `fvssHiding` and `fvssCommitted`). All three attack
  environments corrupt one party (`{2}`, `{1}`, `{0}`) and never run any simulator internally, so
  the trade-off holds against arbitrary (possibly call-unbounded) simulators and yields both
  concrete (`not_indistinguishableWithin_threshold_fvss`) and asymptotic
  (`not_realizes_threshold_fvss`) threshold-1 (`C.card <= 1`) impossibility, as well as the
  unthresholded library-level corollaries `not_emulatesDummyWithin_fvss`,
  `not_realizesWithin_fvss`, `not_realizes_fvss`, and `not_realizes_fvss_of_terminating` (since
  `EmulatesDummyWithin`, `RealizesWithin`, and `Realizes` quantify over all `C`, including
  `C.card = 1`). Asynchronous or run-dependent-round protocols and ITM UC are out of scope.

## Main results

* `Cslib.Crypto.Protocols.UC.succProbability_exec_fvss_hexBadC2Env`,
  `Cslib.Crypto.Protocols.UC.succProbability_exec_fvss_hexBadC1Env`,
  `Cslib.Crypto.Protocols.UC.succProbability_exec_fvss_hexSplitC0Env`: exact zero ideal success
  probabilities against `fvss 3 0 S L leak` for arbitrary simulators.
* `Cslib.Crypto.Protocols.UC.termProb_add_le_one_add_advantage`,
  `Cslib.Crypto.Protocols.UC.termProb_add_le_of_indistinguishableWithin_threshold`: quantitative
  trade-offs against arbitrary simulators and threshold-1 `Game.IndistinguishableWithin`.
* `Cslib.Crypto.Protocols.UC.not_indistinguishableWithin_threshold_fvss`,
  `Cslib.Crypto.Protocols.UC.not_realizes_threshold_fvss`: concrete and asymptotic threshold-1
  (`C.card <= 1`) plain-model impossibility of 3-party UC VSS against `fvss 3 0 S L leak`,
  even for call-unbounded simulators.
* `Cslib.Crypto.Protocols.UC.not_emulatesDummyWithin_fvss`,
  `Cslib.Crypto.Protocols.UC.not_realizesWithin_fvss`,
  `Cslib.Crypto.Protocols.UC.not_realizes_fvss`,
  `Cslib.Crypto.Protocols.UC.not_realizes_fvss_of_terminating`: unthresholded concrete and
  asymptotic `EmulatesDummyWithin`/`RealizesWithin`/`Realizes` impossibility corollaries.

## References

* [M. J. Fischer, N. A. Lynch, M. Merritt, *Easy impossibility proofs for distributed consensus
  problems*][FischerLynchMerritt1985]: Section 3.1 (double-cover / hexagon context).
* [M. Pease, R. Shostak, L. Lamport, *Reaching agreement in the presence of
  faults*][PeaseShostakLamport1980]: Section 4 (3-party broadcast impossibility context).
* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution context.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Polynomial Cslib.Crypto Cslib.Probability
open scoped NNReal ENNReal

/-! ### Ideal-world zero-probability laws for `fvss` -/

section IdealZero

variable {S L PartyState Msg : Type}

private theorem succProbability_eq_zero_of_not_mem_support {μ : Game}
    (h : true ∉ μ.support) : Game.succProbability μ = 0 := by
  have hz : μ true = 0 := by simpa only [PMF.mem_support_iff, not_not] using h
  simp [Game.succProbability, hz]

private theorem succProbability_fvss_invalid_eq_zero [DecidableEq S]
    (leak : S → L) (Sim : PlainVSSSim S L Msg)
    {C : Finset (Fin 3)} (h0 : (0 : Fin 3) ∉ C) {i : Fin 3} (hi : i ∉ C) (m : S)
    (body : ProbOracleComp (PlainVSSSpec S Msg) Unit) (κ : ℕ) (z : List Bool) :
    Game.succProbability (exec (fvss 3 0 S L leak).toProtocol Sim C
      (fun _ _ => do
        let _ ← queryParty 0 (.deal m); body
        vssIsInvalidTerminal m <$> queryParty i .poll) κ z).eval = 0 := by
  refine succProbability_eq_zero_of_not_mem_support fun hsup => ?_
  rw [exec_eq_exec_dummy, exec_dummyAdversary, Machine.run, Machine.link] at hsup
  have hinit : (corruptRouter C ((fvss 3 0 S L leak).toProtocol κ C)).init =
      pure ({ corrupt := C } : VSSState 3 S) := rfl
  rw [hinit] at hsup
  uc_norm [absorbAdversary, Machine.link, liftAdversary, Machine.liftRight,
    corruptRouter_handle_inl_of_notMem C _ h0, corruptRouter_handle_inl_of_notMem C _ hi,
    IdealFunctionality.toProtocol, fvss, VSSState.onInput, StateT.run] at hsup
  supp_cases hsup with ⟨stS, _, ⟨⟨_, _⟩, s₂⟩, hs₂, hres⟩
  obtain ⟨hno, hrec⟩ := fvss_validity 0 leak κ C h0 m _ hs₂
  rcases hv : s₂.partyView i with _ | (_ | _ | v)
  · simp [hv, vssIsInvalidTerminal] at hres
  · simp [hv, vssIsInvalidTerminal] at hres
  · exact hno i hv
  · simp [hv, vssIsInvalidTerminal, hrec i v hv] at hres

/-- Against `fvss 3 0 S L leak` with `C = {2}`, every simulator `Sim` has success probability `0`
on `hexBadC2Env` (by `fvss_validity`). -/
theorem succProbability_exec_fvss_hexBadC2Env [DecidableEq S]
    (leak : S → L) (P : PlainVSSProtocol S PartyState Msg)
    (Sim : PlainVSSSim S L Msg) (s₀ s₁ : S) (κ : ℕ) (z : List Bool) :
    Game.succProbability
        (exec (fvss 3 0 S L leak).toProtocol Sim {2} (hexBadC2Env P s₀ s₁) κ z).eval = 0 :=
  succProbability_fvss_invalid_eq_zero leak Sim (C := {2}) (by decide) (i := 1) (by decide)
    s₀ (hexBodyProg P 2 s₀ s₁ κ) κ z

/-- Against `fvss 3 0 S L leak` with `C = {1}`, every simulator `Sim` has success probability `0`
on `hexBadC1Env` (by `fvss_validity`). -/
theorem succProbability_exec_fvss_hexBadC1Env [DecidableEq S]
    (leak : S → L) (P : PlainVSSProtocol S PartyState Msg)
    (Sim : PlainVSSSim S L Msg) (s₀ s₁ : S) (κ : ℕ) (z : List Bool) :
    Game.succProbability
        (exec (fvss 3 0 S L leak).toProtocol Sim {1} (hexBadC1Env P s₀ s₁) κ z).eval = 0 :=
  succProbability_fvss_invalid_eq_zero leak Sim (C := {1}) (by decide) (i := 2) (by decide)
    s₁ (hexBodyProg P 1 s₀ s₁ κ) κ z

/-- Against `fvss 3 0 S L leak` with `C = {0}`, every simulator `Sim` has success probability `0`
on `hexSplitC0Env` whenever `s0 != s1` (by `fvss_agreement`). -/
theorem succProbability_exec_fvss_hexSplitC0Env [DecidableEq S]
    (leak : S → L) (P : PlainVSSProtocol S PartyState Msg)
    (Sim : PlainVSSSim S L Msg) {s₀ s₁ : S} (hne : s₀ ≠ s₁) (κ : ℕ) (z : List Bool) :
    Game.succProbability
        (exec (fvss 3 0 S L leak).toProtocol Sim {0} (hexSplitC0Env P s₀ s₁) κ z).eval = 0 := by
  refine succProbability_eq_zero_of_not_mem_support fun hsup => ?_
  rw [exec_eq_exec_dummy, exec_dummyAdversary, Machine.run, Machine.link] at hsup
  have hinit : (corruptRouter ({0} : Finset (Fin 3)) ((fvss 3 0 S L leak).toProtocol κ {0})).init =
      pure ({ corrupt := {0} } : VSSState 3 S) := rfl
  have h1m : (1 : Fin 3) ∉ ({0} : Finset (Fin 3)) := by decide
  have h2m : (2 : Fin 3) ∉ ({0} : Finset (Fin 3)) := by decide
  rw [hinit] at hsup
  uc_norm [hexSplitC0Env, absorbAdversary, Machine.link, liftAdversary, Machine.liftRight,
    corruptRouter_handle_inl_of_notMem ({0} : Finset (Fin 3)) _ h1m,
    corruptRouter_handle_inl_of_notMem ({0} : Finset (Fin 3)) _ h2m,
    IdealFunctionality.toProtocol, fvss, VSSState.onInput, StateT.run] at hsup
  supp_cases hsup with ⟨stS, _, ⟨⟨_, _⟩, s₁'⟩, _, hres⟩
  have ⟨h1, h2⟩ : s₁'.partyView 1 = some (.reconstructed s₀) ∧
      s₁'.partyView 2 = some (.reconstructed s₁) := by
    simpa only [decide_eq_true_eq] using hres.symm
  have hpure : ((), s₁') ∈ (Machine.closeEval
      ((corruptRouter {0} ((fvss 3 0 S L leak).toProtocol κ {0})).runFrom
        (pure ()) s₁')).support := Machine.mem_support_closeEval_pure.mpr rfl
  exact hne (fvss_agreement 0 leak κ {0} (pure ()) hpure h1 h2)

end IdealZero

/-! ### Quantitative trade-off and impossibility theorems -/

section Impossibility

variable {S L PartyState Msg : Type}

private theorem terminal_indicator_le [DecidableEq S] (s₀ s₁ : S)
    (o₁ o₂ : Option (VSSOutput S)) :
    (if vssIsTerminal o₁ then (1 : ℝ) else 0) + (if vssIsTerminal o₂ then 1 else 0) ≤
      1 + (if vssIsInvalidTerminal s₀ o₁ then 1 else 0) +
        (if vssIsInvalidTerminal s₁ o₂ then 1 else 0) +
        (if decide (o₁ = some (.reconstructed s₀) ∧ o₂ = some (.reconstructed s₁))
          then 1 else 0) := by
  rcases o₁ with _ | (_ | _ | v₁) <;> rcases o₂ with _ | (_ | _ | v₂) <;>
    simp only [vssIsTerminal, vssIsInvalidTerminal, decide_eq_true_eq] <;>
    first | (by_cases h1 : v₁ = s₀ <;> by_cases h2 : v₂ = s₁ <;> simp [h1, h2])
          | (by_cases h1 : v₁ = s₀ <;> simp [h1])
          | (by_cases h2 : v₂ = s₁ <;> simp [h2]) | norm_num

private theorem succProb_map_bool_toReal {α : Type} (μ : PMF α) (f : α → Bool) :
    (Game.succProbability (μ.map f) : ℝ) = ∑' x, (μ x).toReal * (if f x then 1 else 0) := by
  rw [Game.coe_succProbability, PMF.map_apply, ENNReal.tsum_toReal_eq (fun a => by
    split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top])]
  exact tsum_congr fun x => by cases f x <;> simp

private theorem hexGame_termProb_bound [DecidableEq S]
    (P : PlainVSSProtocol S PartyState Msg) (s₀ s₁ : S) (κ : ℕ) :
    P.termProb1 s₀ s₁ κ + P.termProb2 s₀ s₁ κ ≤
      1 +
      Game.succProbability ((fun p => vssIsInvalidTerminal s₀ p.1) <$> hexGame P s₀ s₁ κ).eval +
      Game.succProbability ((fun p => vssIsInvalidTerminal s₁ p.2) <$> hexGame P s₀ s₁ κ).eval +
      Game.succProbability
        ((fun p => decide (p.1 = some (.reconstructed s₀) ∧ p.2 = some (.reconstructed s₁))) <$>
          hexGame P s₀ s₁ κ).eval := by
  let μ := (hexGame P s₀ s₁ κ).eval
  have summ_ind (f : Option (VSSOutput S) × Option (VSSOutput S) → Bool) :
      Summable fun x => (μ x).toReal * (if f x then (1 : ℝ) else 0) :=
    Probability.PMF.summable_toReal_mul_of_abs_le μ (fun x => if f x then (1 : ℝ) else 0) (C := 1)
      fun _ _ => by split_ifs <;> norm_num
  let s1 := summ_ind (fun p => vssIsTerminal p.1)
  let s2 := summ_ind (fun p => vssIsTerminal p.2)
  let sg1 := summ_ind (fun p => vssIsInvalidTerminal s₀ p.1)
  let sg2 := summ_ind (fun p => vssIsInvalidTerminal s₁ p.2)
  let sg0 := summ_ind
    (fun p => decide (p.1 = some (.reconstructed s₀) ∧ p.2 = some (.reconstructed s₁)))
  have hsμ := Probability.PMF.summable_toReal μ
  simp only [PlainVSSProtocol.termProb1, PlainVSSProtocol.termProb2, ProbComp.eval_map]
  rw [← NNReal.coe_le_coe]
  simp only [NNReal.coe_add, NNReal.coe_one, succProb_map_bool_toReal]
  have hle := Summable.tsum_le_tsum (fun x => by
      have hind := terminal_indicator_le s₀ s₁ x.1 x.2
      have hnn : 0 ≤ (μ x).toReal := ENNReal.toReal_nonneg
      nlinarith) (s1.add s2) (((hsμ.add sg1).add sg2).add sg0)
  rw [s1.tsum_add s2, ((hsμ.add sg1).add sg2).tsum_add sg0, (hsμ.add sg1).tsum_add sg2,
    hsμ.tsum_add sg1, Probability.PMF.tsum_toReal μ] at hle
  exact hle

/-- **Quantitative 3-Party Plain-Model VSS Trade-Off (`n = 3, t = 1`):** for every 3-party
plain-model protocol `P`, distinct secrets `s0 != s1`, leakage map `leak : S -> L`, and arbitrary
(possibly unbounded) simulators `S2, S1, S0`, the sum of 1-corrupt termination probabilities is
bounded by `1` plus the three single-corrupt-party advantages against `fvss 3 0 S L leak`. -/
theorem termProb_add_le_one_add_advantage [DecidableEq S]
    (leak : S → L) (P : PlainVSSProtocol S PartyState Msg)
    (S₂ S₁ S₀ : PlainVSSSim S L Msg) {s₀ s₁ : S} (hne : s₀ ≠ s₁) (κ : ℕ) (z : List Bool) :
    P.termProb1 s₀ s₁ κ + P.termProb2 s₀ s₁ κ ≤
      1 +
      advantage P.toProtocol (fvss 3 0 S L leak).toProtocol (dummyAdversary 3 _ _) S₂ {2}
        (hexBadC2Env P s₀ s₁) κ z +
      advantage P.toProtocol (fvss 3 0 S L leak).toProtocol (dummyAdversary 3 _ _) S₁ {1}
        (hexBadC1Env P s₀ s₁) κ z +
      advantage P.toProtocol (fvss 3 0 S L leak).toProtocol (dummyAdversary 3 _ _) S₀ {0}
        (hexSplitC0Env P s₀ s₁) κ z := by
  have hadv (g₁ : Game) {g₂ : Game} (hz : Game.succProbability g₂ = 0) :
      Game.succProbability g₁ = Game.advantage g₁ g₂ := by
    rw [← NNReal.coe_inj, Game.coe_advantage, hz]; simp [abs_of_nonneg]
  have h2 := hadv (exec P.toProtocol (dummyAdversary 3 _ _) {2} (hexBadC2Env P s₀ s₁) κ z).eval
    (succProbability_exec_fvss_hexBadC2Env leak P S₂ s₀ s₁ κ z)
  have h1 := hadv (exec P.toProtocol (dummyAdversary 3 _ _) {1} (hexBadC1Env P s₀ s₁) κ z).eval
    (succProbability_exec_fvss_hexBadC1Env leak P S₁ s₀ s₁ κ z)
  have h0 := hadv (exec P.toProtocol (dummyAdversary 3 _ _) {0} (hexSplitC0Env P s₀ s₁) κ z).eval
    (succProbability_exec_fvss_hexSplitC0Env leak P S₀ hne κ z)
  rw [advantage, advantage, advantage, ← h2, ← h1, ← h0, eval_exec_real_hexBadC2Env,
    eval_exec_real_hexBadC1Env, eval_exec_real_hexSplitC0Env]
  exact hexGame_termProb_bound P s₀ s₁ κ

/-- **Concrete Threshold-1 Trade-Off (`Game.IndistinguishableWithin`, `C.card <= 1`):** for any
simulator `Sim` (even unbounded), threshold-1 indistinguishability against `fvss 3 0 S L leak`
with error `eps` implies `termProb1 + termProb2 <= 1 + 3 * eps k (hexEnvCalls ...)`. -/
theorem termProb_add_le_of_indistinguishableWithin_threshold
    (leak : S → L) {P : PlainVSSProtocol S PartyState Msg}
    {κ bInit bDeal bOpen bStep : ℕ} (hP : P.IsCallBounded κ bInit bDeal bOpen bStep)
    {Sim : PlainVSSSim S L Msg} {ε : ℕ → ℕ → ℝ≥0}
    (hInd : Game.IndistinguishableWithin
      (ucDummyGame P.toProtocol) (ucGame (fvss 3 0 S L leak).toProtocol Sim)
      (fun κ' q test => test.corrupted.card ≤ 1 ∧ ucWithinCalls κ' q test) ε)
    {s₀ s₁ : S} (hne : s₀ ≠ s₁) :
    P.termProb1 s₀ s₁ κ + P.termProb2 s₀ s₁ κ ≤
      1 + 3 * ε κ (hexEnvCalls (P.dealRounds + P.openRounds) bInit bDeal bOpen bStep) := by
  classical
  let q := hexEnvCalls (P.dealRounds + P.openRounds) bInit bDeal bOpen bStep
  have h2 := hInd κ q (hexBadC2Test P s₀ s₁)
    ⟨by simp [hexBadC2Test], isQueryBounded_hexBadC2Env hP s₀ s₁ []⟩
  have h1 := hInd κ q (hexBadC1Test P s₀ s₁)
    ⟨by simp [hexBadC1Test], isQueryBounded_hexBadC1Env hP s₀ s₁ []⟩
  have h0 := hInd κ q (hexSplitC0Test P s₀ s₁)
    ⟨by simp [hexSplitC0Test], isQueryBounded_hexSplitC0Env hP s₀ s₁ []⟩
  calc P.termProb1 s₀ s₁ κ + P.termProb2 s₀ s₁ κ
      ≤ 1 + ε κ q + ε κ q + ε κ q :=
        (termProb_add_le_one_add_advantage leak P Sim Sim Sim hne κ []).trans
          (add_le_add (add_le_add (add_le_add le_rfl h2) h1) h0)
    _ = 1 + 3 * ε κ q := by ring

/-- **Concrete Threshold-1 Impossibility (`Game.IndistinguishableWithin`, `C.card <= 1`):**
whenever `1 + 3 * eps k q < termProb1 + termProb2`, no simulator `Sim` (even unbounded) achieves
threshold-1 indistinguishability. -/
theorem not_indistinguishableWithin_threshold_fvss
    (leak : S → L) {P : PlainVSSProtocol S PartyState Msg}
    {κ bInit bDeal bOpen bStep : ℕ} (hP : P.IsCallBounded κ bInit bDeal bOpen bStep)
    (Sim : PlainVSSSim S L Msg) (ε : ℕ → ℕ → ℝ≥0) {s₀ s₁ : S} (hne : s₀ ≠ s₁)
    (hgap : 1 + 3 * ε κ (hexEnvCalls (P.dealRounds + P.openRounds) bInit bDeal bOpen bStep) <
      P.termProb1 s₀ s₁ κ + P.termProb2 s₀ s₁ κ) :
    ¬ Game.IndistinguishableWithin
        (ucDummyGame P.toProtocol) (ucGame (fvss 3 0 S L leak).toProtocol Sim)
        (fun κ' q test => test.corrupted.card ≤ 1 ∧ ucWithinCalls κ' q test) ε :=
  fun hInd => not_lt_of_ge
    (termProb_add_le_of_indistinguishableWithin_threshold leak hP hInd hne) hgap

/-- **Concrete Dummy-Adversary Impossibility (`EmulatesDummyWithin`):** no polynomial-call-bounded
`PlainVSSProtocol` whose termination sum exceeds `1 + 3 * eps (hexEnvPoly ...) k` emulates
`fvss 3 0 S L leak` against the dummy adversary within `(pD, eps)`. -/
theorem not_emulatesDummyWithin_fvss
    (leak : S → L) {P : PlainVSSProtocol S PartyState Msg}
    {pInit pDeal pOpen pStep : Polynomial ℕ} (hP : P.IsPolyBounded pInit pDeal pOpen pStep)
    (pD : Polynomial ℕ) (ε : Polynomial ℕ → ℕ → ℝ≥0) {s₀ s₁ : S} (hne : s₀ ≠ s₁) (κ : ℕ)
    (hgap : 1 + 3 * ε (hexEnvPoly (P.dealRounds + P.openRounds) pInit pDeal pOpen pStep) κ <
      P.termProb1 s₀ s₁ κ + P.termProb2 s₀ s₁ κ) :
    ¬ EmulatesDummyWithin P.toProtocol (fvss 3 0 S L leak).toProtocol pD ε := by
  classical
  rintro ⟨Sim, _, hadv⟩
  refine not_lt_of_ge ?_ hgap
  grw [termProb_add_le_one_add_advantage leak P Sim Sim Sim hne κ [],
    hadv {2} _ _ (hexBadC2Env_polyBounded hP s₀ s₁) κ [],
    hadv {1} _ _ (hexBadC1Env_polyBounded hP s₀ s₁) κ [],
    hadv {0} _ _ (hexSplitC0Env_polyBounded hP s₀ s₁) κ []]
  exact le_of_eq (by ring)

/-- **Concrete UC Impossibility (`RealizesWithin`):** no polynomial-call-bounded
`PlainVSSProtocol` whose termination sum exceeds `1 + 3 * eps 1 (hexEnvPoly ...) k` UC-realizes
`fvss 3 0 S L leak` within `(g, eps)`. -/
theorem not_realizesWithin_fvss
    (leak : S → L) {P : PlainVSSProtocol S PartyState Msg}
    {pInit pDeal pOpen pStep : Polynomial ℕ} (hP : P.IsPolyBounded pInit pDeal pOpen pStep)
    (g : Polynomial ℕ) (ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) {s₀ s₁ : S} (hne : s₀ ≠ s₁)
    (κ : ℕ)
    (hgap : 1 + 3 * ε 1 (hexEnvPoly (P.dealRounds + P.openRounds) pInit pDeal pOpen pStep) κ <
      P.termProb1 s₀ s₁ κ + P.termProb2 s₀ s₁ κ) :
    ¬ RealizesWithin P.toProtocol (fvss 3 0 S L leak) g ε :=
  fun h => h.emulatesDummyWithin.elim fun pD ⟨_, hd⟩ =>
    not_emulatesDummyWithin_fvss leak hP pD (ε 1) hne κ hgap hd

/-- **Asymptotic Threshold-1 (`C.card <= 1`) Plain-Model Impossibility of 3-Party UC VSS:** no
polynomial-call-bounded 3-party plain-model protocol with `1 + c <= termProb1 + termProb2`
eventually (`0 < c`) admits a (even call-unbounded) dummy-adversary simulator achieving negligible
advantage for all single-corrupt-party sets `C.card <= 1` and polynomial-call-bounded environments
`Z` against `fvss 3 0 S L leak`. -/
theorem not_realizes_threshold_fvss
    (leak : S → L) {P : PlainVSSProtocol S PartyState Msg}
    {pInit pDeal pOpen pStep : Polynomial ℕ} (hP : P.IsPolyBounded pInit pDeal pOpen pStep)
    {s₀ s₁ : S} (hne : s₀ ≠ s₁) {c : ℝ≥0} (hc : 0 < c)
    (hterm : ∀ᶠ κ in Filter.atTop, 1 + c ≤ P.termProb1 s₀ s₁ κ + P.termProb2 s₀ s₁ κ) :
    ¬ ∃ Sim : PlainVSSSim S L Msg,
        ∀ (C : Finset (Fin 3)), C.card ≤ 1 →
          ∀ (Z : PlainVSSEnv S Msg) (pZ : Polynomial ℕ), Z.PolyBounded pZ →
            ∃ ν : ℕ → ℝ≥0, Negligible ν ∧
              ∀ (κ : ℕ) (z : List Bool),
                advantage P.toProtocol (fvss 3 0 S L leak).toProtocol
                  (dummyAdversary 3 _ _) Sim C Z κ z ≤ ν κ := by
  classical
  rintro ⟨Sim, hsim⟩
  let pZ := hexEnvPoly (P.dealRounds + P.openRounds) pInit pDeal pOpen pStep
  obtain ⟨ν₂, hν₂_neg, hν₂⟩ :=
    hsim {2} (by decide) (hexBadC2Env P s₀ s₁) pZ (hexBadC2Env_polyBounded hP s₀ s₁)
  obtain ⟨ν₁, hν₁_neg, hν₁⟩ :=
    hsim {1} (by decide) (hexBadC1Env P s₀ s₁) pZ (hexBadC1Env_polyBounded hP s₀ s₁)
  obtain ⟨ν₀, hν₀_neg, hν₀⟩ :=
    hsim {0} (by decide) (hexSplitC0Env P s₀ s₁) pZ (hexSplitC0Env_polyBounded hP s₀ s₁)
  have ht : Filter.Tendsto (fun κ => ν₂ κ + ν₁ κ + ν₀ κ) Filter.atTop (nhds 0) := by
    simpa using ((hν₂_neg.add hν₁_neg).add hν₀_neg) 0
  obtain ⟨κ, hκ_term, hκ_lt⟩ := (hterm.and (ht.eventually_lt_const hc)).exists
  refine not_lt_of_ge ?_ (add_lt_add_right hκ_lt 1)
  grw [hκ_term, termProb_add_le_one_add_advantage leak P Sim Sim Sim hne κ [],
    hν₂ κ [], hν₁ κ [], hν₀ κ []]
  exact le_of_eq (by ring)

/-- **Asymptotic Plain-Model Impossibility of 3-Party UC VSS (`Realizes`):** no
polynomial-call-bounded 3-party plain-model protocol with `1 + c <= termProb1 + termProb2`
eventually (`0 < c`) UC-realizes `fvss 3 0 S L leak`. -/
theorem not_realizes_fvss
    (leak : S → L) {P : PlainVSSProtocol S PartyState Msg}
    {pInit pDeal pOpen pStep : Polynomial ℕ} (hP : P.IsPolyBounded pInit pDeal pOpen pStep)
    {s₀ s₁ : S} (hne : s₀ ≠ s₁) {c : ℝ≥0} (hc : 0 < c)
    (hterm : ∀ᶠ κ in Filter.atTop, 1 + c ≤ P.termProb1 s₀ s₁ κ + P.termProb2 s₀ s₁ κ) :
    ¬ Realizes P.toProtocol (fvss 3 0 S L leak) := by
  intro hreal
  obtain ⟨Sim, _, _, hsim⟩ := (emulates_iff_emulatesDummy _ _).mp hreal
  exact not_realizes_threshold_fvss leak hP hne hc hterm ⟨Sim, fun C _ Z pZ hZ =>
    let ⟨ν, hν, hle⟩ := hsim pZ
    ⟨ν, hν, fun κ z => hle C Z hZ κ z⟩⟩

/-- **Asymptotic Impossibility for Perfectly Terminating Protocols:** if both 1-corrupt
termination probabilities equal `1`, `P.toProtocol` cannot UC-realize `fvss 3 0 S L leak`. -/
theorem not_realizes_fvss_of_terminating
    (leak : S → L) {P : PlainVSSProtocol S PartyState Msg}
    {pInit pDeal pOpen pStep : Polynomial ℕ} (hP : P.IsPolyBounded pInit pDeal pOpen pStep)
    {s₀ s₁ : S} (hne : s₀ ≠ s₁)
    (h1 : ∀ κ, P.termProb1 s₀ s₁ κ = 1) (h2 : ∀ κ, P.termProb2 s₀ s₁ κ = 1) :
    ¬ Realizes P.toProtocol (fvss 3 0 S L leak) :=
  not_realizes_fvss leak hP hne (c := 1) zero_lt_one (Filter.Eventually.of_forall fun κ => by
    rw [h1 κ, h2 κ])

end Impossibility

/-! ### Closed non-vacuity and sharpness witnesses -/

section Witnesses

private def echoVSSProtocol : PlainVSSProtocol Bool (Option Bool) Bool where
  dealRounds := 1; openRounds := 0
  initParty _ _ := pure none; onDeal _ _ b := pure (some b); onOpen _ _ st := pure st
  send _ i st _ := if i = 0 then st else none
  step _ _ i st inbox := pure (if i = 0 then st else inbox 0)
  output i st := if i = 0 then none else st.map VSSOutput.reconstructed

private theorem echoVSSProtocol_polyBounded : echoVSSProtocol.IsPolyBounded 0 0 0 0 :=
  ⟨fun _ => ⟨fun _ => .pure _ _, fun _ _ => .pure _ _, fun _ _ => .pure _ _,
    fun _ _ _ _ => .pure _ _⟩⟩

private theorem termProb_echoVSSProtocol (κ : ℕ) :
    echoVSSProtocol.termProb1 false true κ = 1 ∧ echoVSSProtocol.termProb2 false true κ = 1 := by
  have heq : (hexGame echoVSSProtocol false true κ).eval =
      PMF.pure (some (.reconstructed false), some (.reconstructed true)) := by
    simp [hexGame, hexInit, hexAfterInit, hexRounds, hexStep, hexOpen, hexInbox, hexNbr, hexCross,
      HexState.get, echoVSSProtocol]
  simp [PlainVSSProtocol.termProb1, PlainVSSProtocol.termProb2, heq, vssIsTerminal,
    Game.succProbability]

/-- Closed non-vacuous witness: `echoVSSProtocol` cannot UC-realize `fvssHiding 3 0 Bool`. -/
private example : ¬ Realizes echoVSSProtocol.toProtocol (fvssHiding 3 0 Bool) :=
  not_realizes_fvss_of_terminating (fun _ => ()) echoVSSProtocol_polyBounded Bool.false_ne_true
    (fun κ => (termProb_echoVSSProtocol κ).1) (fun κ => (termProb_echoVSSProtocol κ).2)

/-- Closed non-vacuous witness for concrete threshold-1 (`C.card <= 1`) impossibility at `1 / 4`. -/
private example (Sim : PlainVSSSim Bool Unit Bool) :
    ¬ Game.IndistinguishableWithin (ucDummyGame echoVSSProtocol.toProtocol)
      (ucGame (fvssHiding 3 0 Bool).toProtocol Sim)
      (fun κ q test => test.corrupted.card ≤ 1 ∧ ucWithinCalls κ q test) (fun _ _ => 1 / 4) :=
  not_indistinguishableWithin_threshold_fvss (fun _ => ())
    (echoVSSProtocol_polyBounded.atParam 0) Sim (fun _ _ => 1 / 4) Bool.false_ne_true (by
      rw [(termProb_echoVSSProtocol 0).1, (termProb_echoVSSProtocol 0).2]; norm_num)

private def stallVSSProtocol : PlainVSSProtocol Bool Unit Unit where
  dealRounds := 0; openRounds := 0
  initParty _ _ := pure (); onDeal _ _ _ := pure (); onOpen _ _ _ := pure ()
  send _ _ _ _ := none; step _ _ _ _ _ := pure (); output _ _ := none

private def stallSim : PlainVSSSim Bool Unit Unit := fun _ _ => {
  State := Unit
  init := pure ()
  handle q _ := match q with
    | .inl _ => pure (.inl none, ())
    | .inr (.readMsg _ _) => pure (.inr (.msg none), ())
    | .inr (.injectMsg _ _ _) => pure (.inr .ack, ())
    | .inr .advanceRound => pure (.inr .ack, ()) }

private theorem stall_step_eq (C : Finset (Fin 3)) (κ : ℕ)
    (q : (Fin 3 × VSSInput Bool) ⊕ RoutedNetQ 3 (VSSInput Bool) (PlainVSSNetQ Unit))
    (stP : (corruptRouter C (stallVSSProtocol.toProtocol κ C)).State)
    (stS : (execMachine (fvssHiding 3 0 Bool).toProtocol stallSim κ C).State)
    (hout : stS.2.dealOutcome = none) :
    ∃ r stP' stS', stS'.2.dealOutcome = none ∧
      ((corruptRouter C (stallVSSProtocol.toProtocol κ C)).handle q).run stP = pure (r, stP') ∧
      ((execMachine (fvssHiding 3 0 Bool).toProtocol stallSim κ C).handle q).run stS =
        pure (r, stS') := by
  rcases q with ⟨i, x⟩ | (⟨i, x⟩ | nq)
  · by_cases hi : i ∈ C
    · exact ⟨none, stP, stS, hout, congrFun (corruptRouter_handle_inl_of_mem C _ hi x) stP,
        congrFun (execMachine_handle_inl_of_mem _ _ _ _ hi x) stS⟩
    · obtain ⟨stP', hP'⟩ : ∃ stP', ((corruptRouter C (stallVSSProtocol.toProtocol κ C)).handle
          (.inl (i, x))).run stP = pure (none, stP') := by
        rw [corruptRouter_handle_inl_of_notMem C _ hi]
        cases x <;>
          simp only [PlainVSSProtocol.toProtocol, stallVSSProtocol, StateT.run, hi, ↓reduceIte,
            ProbOracleComp.sample_pure, pure_bind] <;>
          first | (split_ifs <;> exact ⟨_, rfl⟩) | exact ⟨_, rfl⟩
      obtain ⟨stS', hout', hS'⟩ : ∃ stS', stS'.2.dealOutcome = none ∧
          ((execMachine (fvssHiding 3 0 Bool).toProtocol stallSim κ C).handle
            (.inl (i, x))).run stS = pure (none, stS') := by
        rw [execMachine_handle_inl_of_notMem _ _ _ _ hi]
        cases x with
        | deal s =>
          dsimp only [IdealFunctionality.toProtocol, fvssHiding, fvss, VSSState.onInput, StateT.run]
          split_ifs
          · exact ⟨(stS.1, { stS.2 with submitted := some s }), hout, by uc_norm⟩
          · exact ⟨stS, hout, by uc_norm⟩
        | openReq | poll =>
          dsimp only [IdealFunctionality.toProtocol, fvssHiding, fvss, VSSState.onInput,
            VSSState.partyView, StateT.run]
          rw [hout]
          exact ⟨stS, hout, by uc_norm⟩
      exact ⟨none, stP', stS', hout', hP', hS'⟩
  · by_cases hi : i ∈ C
    · exact ⟨.inl none, stP, stS, hout, by
        uc_norm [corruptRouter_handle_inr_inl_of_mem C _ hi]
        uc_norm [PlainVSSProtocol.toProtocol, stallVSSProtocol, StateT.run, hi], rfl⟩
    · exact ⟨.inl none, stP, stS, hout,
        congrFun (corruptRouter_handle_inr_inl_of_notMem C _ hi x) stP, rfl⟩
  · cases nq with
    | readMsg a b =>
      refine ⟨.inr (.msg none), stP, stS, hout, ?_, rfl⟩
      uc_norm [corruptRouter_handle_inr_inr]
      uc_norm [PlainVSSProtocol.toProtocol, stallVSSProtocol, StateT.run]
      split_ifs <;> rfl
    | injectMsg a b m =>
      let inj' := if a ∈ C ∧ b ∉ C then
        Function.update stP.injected a (Function.update (stP.injected a) b m) else stP.injected
      refine ⟨.inr .ack, ({ stP with injected := inj' } : PlainVSSState Unit Unit),
        stS, hout, ?_, rfl⟩
      uc_norm [corruptRouter_handle_inr_inr]
      uc_norm [PlainVSSProtocol.toProtocol, stallVSSProtocol, StateT.run, inj']
      split_ifs <;> rfl
    | advanceRound =>
      let stP' : PlainVSSState Unit Unit :=
        { stP with
          parties := PlainVSSProtocol.mkFin3 () () (), round := stP.round + 1,
          injected := fun _ _ => none }
      refine ⟨.inr .ack, stP', stS, hout, ?_, rfl⟩
      uc_norm [corruptRouter_handle_inr_inr]
      uc_norm [PlainVSSProtocol.toProtocol, PlainVSSProtocol.advanceRoundComp,
        PlainVSSProtocol.stepPartyAt, stallVSSProtocol, StateT.run, stP']
      have hu : ∀ j : Fin 3, (if j ∈ C then (pure (stP.parties j) : ProbComp Unit) else pure ()) =
          pure () := fun _ => by split_ifs <;> rfl
      simp only [hu]
      uc_norm

/-- Closed boundary witness: without termination, `stallVSSProtocol` trivially UC-realizes
`fvssHiding 3 0 Bool` with `0` error in the plain model (termination hypothesis is sharp). -/
private example : Realizes stallVSSProtocol.toProtocol (fvssHiding 3 0 Bool) := by
  refine (emulates_iff_emulatesDummy _ _).mpr ⟨stallSim, 0, fun _ _ => ⟨.pure _ _, fun q _ => by
    rcases q with _ | (_ | _ | _) <;> exact .pure _ _⟩, fun _ => ⟨fun _ => 0, negligible_zero, ?_⟩⟩
  intro C Z _ κ z
  have hrun : (exec stallVSSProtocol.toProtocol (dummyAdversary 3 _ _) C Z κ z) =
      (exec (fvssHiding 3 0 Bool).toProtocol stallSim C Z κ z) := by
    rw [exec_dummyAdversary, exec, Machine.run, Machine.run, Machine.link, Machine.link]
    let sP0 : (corruptRouter C (stallVSSProtocol.toProtocol κ C)).State :=
      { parties := PlainVSSProtocol.mkFin3 () () () }
    let sS0 : (execMachine (fvssHiding 3 0 Bool).toProtocol stallSim κ C).State :=
      ((), { corrupt := C })
    have hP0 : (corruptRouter C (stallVSSProtocol.toProtocol κ C)).init = pure sP0 := rfl
    have hS0 : (execMachine (fvssHiding 3 0 Bool).toProtocol stallSim κ C).init = pure sS0 := rfl
    rw [hP0, hS0, ProbOracleComp.sample_pure, ProbOracleComp.sample_pure, pure_bind, pure_bind,
      map_eq_bind_pure_comp, map_eq_bind_pure_comp]
    exact congrArg Machine.closeProgram (Machine.runFrom_intertwine
      (corruptRouter C (stallVSSProtocol.toProtocol κ C))
      (execMachine (fvssHiding 3 0 Bool).toProtocol stallSim κ C)
      (fun _ => True) (fun _ stS => stS.2.dealOutcome = none) (Z κ z)
      (OracleComp.QueriesSatisfy.of_forall (fun u => by cases u <;> trivial) (Z κ z)) sP0 sS0 rfl
      (fun p => pure p.1) (fun p => pure p.1) (fun _ _ _ _ => rfl)
      (fun q s1 s2 k1 k2 _ hR hk => by
        obtain ⟨r, s1', s2', hR', h1, h2⟩ := stall_step_eq C κ q s1 s2 hR
        rw [h1, h2, pure_bind, pure_bind]; exact hk r s1' s2' hR'))
  simp only [advantage, hrun, Game.advantage_self, le_rfl]

end Witnesses

end Cslib.Crypto.Protocols.UC

end
