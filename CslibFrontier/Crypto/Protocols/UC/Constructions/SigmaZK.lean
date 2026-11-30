/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Interactive
public import CslibFrontier.Crypto.Protocols.UC.Composition
public import CslibFrontier.Crypto.Protocols.UC.Constructions.SigmaZK.Core
public import CslibFrontier.Crypto.Protocols.UC.Functionality.ZeroKnowledge
public import CslibFrontier.Languages.Probabilistic.Repeat
public import CslibFrontier.Probability.StatisticalDistance.CloseTo

import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Crypto.Protocols.UC.Constructions.SigmaZK.CorruptProver
import CslibFrontier.Crypto.Protocols.UC.Constructions.SigmaZK.HonestProver
import CslibFrontier.Crypto.Protocols.UC.Constructions.SigmaZK.Steps
import CslibFrontier.Languages.Probabilistic.QueryCount.Support
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform

/-!
# Language-Membership UC Zero-Knowledge from Sigma Protocols

This file proves that the commit-challenge-first Sigma-protocol construction
`Cslib.Crypto.Protocols.UC.sigmaZKProtocol` (defined in
`CslibFrontier.Crypto.Protocols.UC.Constructions.SigmaZK.Core`) realizes this library's
language-membership UC zero-knowledge functionality `Cslib.Crypto.Protocols.UC.fzkMembership` in
the `Cslib.Crypto.Protocols.UC.fcomVal`-hybrid model, in the call-bounded static-corruption
statistical UC framework.

**Target distinction.** `fzkMembership R` allows a corrupted prover's simulator to submit
`ZKBackdoor.corruptProve x` and classically checks `∃ w, R w x` without requiring a witness; it
is distinct from Canetti's witness-submission $\mathcal{F}_{\mathrm{zk}}$ (which demands
straight-line witness extraction and remains open).

**Emulation vs. completeness.** The pull-based UC emulation bounds (`advantage_sigmaZK_le`,
`realizesWithin_sigmaZK`, `realizes_sigmaZK`) intentionally omit completeness because `sigmaZKSim`
runs `(proto κ).verify` explicitly and may withhold `deliver`. Honest-run completeness under an
explicit delivery schedule (`sigmaZKHonestEnv`) is proved separately in
`eval_exec_sigmaZKHonestEnv`, `eval_exec_sigmaZKHonestEnv_const`, and
`eval_exec_sigmaZKHonestEnv_listRepetition`.

## Protocol Intuition

To eliminate rewinding and obtain straight-line UC simulation for any Sigma protocol in the
commitment-hybrid model (the classical commit-to-challenge construction; cf.
[CanettiFischlin2001], [Canetti2020]):

1. The verifier `1` samples the challenge `e ← sampleChallenge κ` and commits to `e` via
   `fcomVal 1 E`.
2. Once the prover `0` receives the commitment receipt from `fcomVal 1 E`, it computes `(t, st)`
   via `sampleCommit κ w x` and sends `(x, t)` to `1`.
3. Upon receiving `(x, t)`, the verifier `1` opens `fcomVal 1 E` to reveal `e`.
4. Once `0` observes the opened challenge `e`, it responds with `z = respond w x st e`, and `1`
   accepts `x` if `(proto κ).verify x t e z = true`.

In the ideal world, `sigmaZKSim` emulates `fcomVal 1 E` internally:
* When `1` is corrupted (`C = {1}`) or both parties are honest (`C = ∅`), `sigmaZKSim` reads the
  committed challenge `e` from its internal `fcomVal` state and runs the straight-line HVZK
  simulator `simComp κ x e`, incurring at most `δ κ` statistical distance.
* When `0` is corrupted (`C = {0}`), the challenge `e` remains information-theoretically hidden
  until `0` fixes `(x, t)`. By 2-special soundness, any statement `x ∉ L_R` has at most one
  accepting challenge for a fixed `t`, so cheating succeeds with probability at most `α κ`.
* When both parties are corrupted (`C = {0, 1}`), simulation is exact (error `0`).

## Main Results

* `Cslib.Crypto.Protocols.UC.advantage_sigmaZK_le`: for every corruption set `C : Finset (Fin 2)`
  and arbitrary (even query-unbounded) environment `Env`, the dummy-adversary distinguishing
  advantage against `fzkMembership cfg.rel` is at most `max (δ κ) (α κ)`.
* `Cslib.Crypto.Protocols.UC.realizesWithin_sigmaZK` and
  `Cslib.Crypto.Protocols.UC.realizes_sigmaZK`: concrete `RealizesWithin` and asymptotic `Realizes`
  theorems for `fzkMembership cfg.rel`.
* `Cslib.Crypto.Protocols.UC.sigmaZKHonestEnv` and
  `Cslib.Crypto.Protocols.UC.eval_exec_sigmaZKHonestEnv`: generic honest-run completeness showing
  that on a valid `(w, x)` under completeness on the challenge support, the honest delivery
  schedule delivers `some (.verified x)` with probability `1`.
* `Cslib.Crypto.Protocols.UC.realizesWithin_sigmaZK_const` and
  `Cslib.Crypto.Protocols.UC.eval_exec_sigmaZKHonestEnv_const`: specialization to a fixed Sigma
  protocol with uniform challenges (advantage bound at most the uniform atom
  `(Fintype.card E : ℝ≥0)⁻¹`).
* `Cslib.Crypto.Protocols.UC.realizes_compose_sigmaZK` and
  `Cslib.Crypto.Protocols.UC.realizesWithin_compose_sigmaZK`: UC composition corollaries replacing
  `fcomVal 1 E` by any protocol realizing `fcomVal 1 E`.
* `Cslib.Crypto.Protocols.UC.listRepetition`,
  `Cslib.Crypto.Protocols.UC.realizes_sigmaZK_listRepetition`, and
  `Cslib.Crypto.Protocols.UC.eval_exec_sigmaZKHonestEnv_listRepetition`: `(κ + 1)`-fold parallel
  repetition over fixed `List` carrier types amplifying any single Sigma protocol with
  `2 ≤ Fintype.card E` into an asymptotic `Realizes` construction for `fzkMembership R` with
  negligible error, reusing `OracleComp.replicate` and `Probability.PMF.iid`.

## References

* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001].
* [R. Canetti, *Universally Composable Security*][Canetti2020].
-/

open Cslib.Probability
open scoped ENNReal NNReal

namespace Cslib.Crypto.Protocols.UC

private theorem complete_of_specialHVZK {W X T E Z : Type} {R : W → X → Prop}
    {P : SigmaProtocol W X T E Z} {simulate : X → E → PMF (T × Z)}
    (hhvzk : P.SpecialHVZK R simulate) : P.Complete R := by
  intro w x hR e tz htz
  rw [← hhvzk.transcript_eq w x hR e] at htz
  exact hhvzk.accepts x e tz htz

private theorem eval_replicate_apply_le {α : Type} {p : ProbComp α} {c : ℝ≥0∞}
    (hc : ∀ a, p.eval a ≤ c) : ∀ k xs, ProbComp.eval (OracleComp.replicate k p) xs ≤ c ^ k
  | 0, xs => by
    cases xs with
    | nil => simp [OracleComp.replicate_zero]
    | cons _ _ => simp [OracleComp.replicate_zero]
  | k + 1, xs => by
    rw [OracleComp.replicate_succ, ProbComp.eval_bind]
    cases xs with
    | nil =>
      simp [ProbComp.eval_map, PMF.bind_apply, PMF.map_apply]
    | cons a₀ rest₀ =>
      simp only [ProbComp.eval_map, PMF.bind_apply, PMF.map_apply]
      rw [tsum_eq_single a₀]
      · rw [tsum_eq_single rest₀]
        · simp only [↓reduceIte, pow_succ']
          exact mul_le_mul' (hc a₀) (eval_replicate_apply_le hc k rest₀)
        · intro rest hne
          have : a₀ :: rest₀ ≠ a₀ :: rest := by
            intro h; injection h with _ h2; exact hne h2.symm
          simp [this]
      · intro a hne
        have : ∀ rest, a₀ :: rest₀ ≠ a :: rest := by
          intro rest h; injection h with h1 _; exact hne h1.symm
        simp [this]

private def extractZip {W X T E Z : Type} [DecidableEq E]
    (extract : X → T → E → Z → E → Z → W) (x : X) (w₀ : W) :
    List T → List E → List Z → List E → List Z → W
  | t :: ts, e :: es, z :: zs, e' :: es', z' :: zs' =>
    if e ≠ e' then extract x t e z e' z' else extractZip extract x w₀ ts es zs es' zs'
  | _, _, _, _, _ => w₀

public section

variable {W X T E Z : Type} (cfg : SigmaZKParams W X T E Z)

/-! ### Main Security Theorems (Weak Emulation against `fzkMembership`) -/

/-- Master dummy-adversary distinguishing bound for `sigmaZKProtocol` against the
language-membership functionality `fzkMembership cfg.rel` (not witness-submission
$\mathcal{F}_{\mathrm{zk}}$): for every corruption set `C : Finset (Fin 2)` and arbitrary (even
query-unbounded) environment `Env`, the distinguishing advantage is at most `max (δ κ) (α κ)`.
This is a weak pull-based emulation bound; honest-run completeness is proved separately in
`eval_exec_sigmaZKHonestEnv`. -/
theorem advantage_sigmaZK_le [DecidableRel cfg.rel] [DecidableEq X] [DecidableEq T]
    [DecidableEq Z] {simComp : ℕ → X → E → ProbComp (T × Z)} {pCom pCh pSim : Polynomial ℕ}
    {δ α : ℕ → ℝ≥0} (hsec : SigmaZKSecurity cfg simComp pCom pCh pSim δ α)
    (C : Finset (Fin 2))
    (Env : Environment 2 (ZKInput X W) (ZKOutput X)
      (RoutedNetQ 2 (ZKInput X W) (SigmaZKFullNetQ X T E Z))
      (RoutedNetR (ZKOutput X) (SigmaZKFullNetR X T E Z)))
    (κ : ℕ) (z : List Bool) :
    advantage (sigmaZKProtocol cfg) (fzkMembership cfg.rel).toProtocol
      (dummyAdversary 2 (RoutedNetQ 2 (ZKInput X W) (SigmaZKFullNetQ X T E Z))
        (RoutedNetR (ZKOutput X) (SigmaZKFullNetR X T E Z)))
      (sigmaZKSim cfg simComp) C Env κ z ≤ max (δ κ) (α κ) := by
  rcases SigmaZKInternal.finset_fin2_cases C with rfl | rfl | rfl | rfl
  · exact (SigmaZKInternal.advantage_sigmaZK_CE cfg hsec κ Env z).trans (le_max_left _ _)
  · exact (SigmaZKInternal.advantage_sigmaZK_C0 cfg hsec κ Env z).trans (le_max_right _ _)
  · exact (SigmaZKInternal.advantage_sigmaZK_C1 cfg hsec κ Env z).trans (le_max_left _ _)
  · rw [SigmaZKInternal.advantage_sigmaZK_C01 cfg κ Env z]; exact zero_le

/-- Concrete UC realization (`RealizesWithin`) of the language-membership functionality
`fzkMembership cfg.rel` by `sigmaZKProtocol cfg` in the `fcomVal`-hybrid model, with simulator
overhead `compSimPoly (pCh + pSim + 2)` and error bound at most `max (δ κ) (α κ)` independent of
adversary and environment budgets. See `eval_exec_sigmaZKHonestEnv` for honest completeness. -/
theorem realizesWithin_sigmaZK [DecidableRel cfg.rel] [DecidableEq X] [DecidableEq T]
    [DecidableEq Z] {simComp : ℕ → X → E → ProbComp (T × Z)} {pCom pCh pSim : Polynomial ℕ}
    {δ α : ℕ → ℝ≥0} (hsec : SigmaZKSecurity cfg simComp pCom pCh pSim δ α) :
    RealizesWithin (sigmaZKProtocol cfg) (fzkMembership cfg.rel) (compSimPoly (pCh + pSim + 2))
      (fun _ _ κ => max (δ κ) (α κ)) := by
  have hdummy : EmulatesDummyWithin (sigmaZKProtocol cfg) (fzkMembership cfg.rel).toProtocol
      (pCh + pSim + 2) (fun _ κ => max (δ κ) (α κ)) :=
    ⟨sigmaZKSim cfg simComp, sigmaZKSim_polyBounded cfg hsec.challenge_bounded hsec.sim_bounded,
      fun C Env _ _ κ z => advantage_sigmaZK_le cfg hsec C Env κ z⟩
  exact hdummy.emulatesWithin

/-- Asymptotic UC realization (`Realizes`) of the language-membership functionality
`fzkMembership cfg.rel` by `sigmaZKProtocol cfg` whenever the HVZK statistical distance `δ` and
challenge max-atom bound `α` are negligible. See `eval_exec_sigmaZKHonestEnv` for honest
completeness. -/
theorem realizes_sigmaZK [DecidableRel cfg.rel] [DecidableEq X] [DecidableEq T]
    [DecidableEq Z] {simComp : ℕ → X → E → ProbComp (T × Z)} {pCom pCh pSim : Polynomial ℕ}
    {δ α : ℕ → ℝ≥0} (hsec : SigmaZKSecurity cfg simComp pCom pCh pSim δ α)
    (hδ : Negligible δ) (hα : Negligible α) :
    Realizes (sigmaZKProtocol cfg) (fzkMembership cfg.rel) :=
  (realizesWithin_sigmaZK cfg hsec).emulates fun _ _ =>
    negligible_of_le (hδ.add hα) fun _κ => max_le (le_add_right le_rfl) (le_add_left le_rfl)

/-! ### Honest-Run Completeness -/

/-- Explicit 9-query honest-delivery environment for `sigmaZKProtocol`: sends `prove x w` to
prover `0`, initializes verifier `1`'s challenge commitment, delivers the receipt, forwards the
prover's `(x, t)`, delivers the commitment opening, forwards the response `z`, queries verifier
`1`, and returns `true` iff verifier `1` outputs `some (.verified x)`. -/
@[expose] def sigmaZKHonestEnv {W X T E Z : Type} [DecidableEq X] (x : X) (w : W) :
    Environment 2 (ZKInput X W) (ZKOutput X)
      (RoutedNetQ 2 (ZKInput X W) (SigmaZKFullNetQ X T E Z))
      (RoutedNetR (ZKOutput X) (SigmaZKFullNetR X T E Z)) :=
  fun _ _ => do
    let _ ← ProbOracleComp.query (Sum.inl (0, ZKInput.prove x w))
    let _ ← ProbOracleComp.query (Sum.inr (Sum.inr (Sum.inl SigmaZKNetQ.initChallenge)))
    let _ ← ProbOracleComp.query
      (Sum.inr (Sum.inr (Sum.inr (Sum.inr CommitmentBackdoor.deliverCommit))))
    let rc ← ProbOracleComp.query (Sum.inr (Sum.inr (Sum.inl SigmaZKNetQ.readCommit)))
    match rc with
    | .inr (.inl (.commitMsg (some (x', t)))) =>
      let _ ← ProbOracleComp.query
        (Sum.inr (Sum.inr (Sum.inl (SigmaZKNetQ.deliverCommit x' t))))
      let _ ← ProbOracleComp.query
        (Sum.inr (Sum.inr (Sum.inr (Sum.inr CommitmentBackdoor.deliverOpen))))
      let rr ← ProbOracleComp.query (Sum.inr (Sum.inr (Sum.inl SigmaZKNetQ.readResp)))
      match rr with
      | .inr (.inl (.respMsg (some z))) =>
        let _ ← ProbOracleComp.query (Sum.inr (Sum.inr (Sum.inl (SigmaZKNetQ.deliverResp z))))
        let out ← ProbOracleComp.query (Sum.inl (1, ZKInput.query))
        return decide (out = some (.verified x))
      | _ => return false
    | _ => return false

/-- Generic honest-run completeness of `sigmaZKProtocol cfg`: under the explicit honest delivery
schedule `sigmaZKHonestEnv x w` with no corrupted parties (`C = ∅`), whenever `cfg.rel w x`,
`sampleCommit κ` realizes `(cfg.proto κ).commit`, and every honest transcript for every challenge
in `(cfg.sampleChallenge κ).eval.support` accepts, the real protocol delivers `some (.verified x)`
with probability `1` (`PMF.pure true`). -/
theorem eval_exec_sigmaZKHonestEnv [DecidableRel cfg.rel] [DecidableEq X] [DecidableEq T]
    [DecidableEq Z] (κ : ℕ) {w : W} {x : X} (hR : cfg.rel w x)
    (hcom : (cfg.proto κ).CommitRealizedBy (cfg.sampleCommit κ))
    (hcomp : ∀ e ∈ (cfg.sampleChallenge κ).eval.support,
      ∀ tz ∈ ((cfg.proto κ).transcript w x e).support, (cfg.proto κ).Accepts x tz.1 e tz.2)
    (aux : List Bool) :
    (exec (sigmaZKProtocol cfg) (dummyAdversary 2 _ _) ∅ (sigmaZKHonestEnv x w) κ aux).eval =
      PMF.pure true := by
  rw [SigmaZKInternal.exec_real_eq_runWith]
  simp only [sigmaZKHonestEnv, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure, SigmaZKInternal.realStep,
    SigmaZKInternal.ensureProverCommitPMF, SigmaZKInternal.ensureProverRespVal,
    ValComState.stepRouted, ValComState.stepInput, ValComState.stepBackdoor, ValComState.applyOpen,
    ValComState.applyDeliverCommit, ValComState.applyDeliverOpen, ValComState.receiverView,
    ValComState.committed, Finset.notMem_empty, ↓reduceIte, Fin.reduceEq, hR,
    Bool.false_eq_true, Bool.and_self, PMF.pure_bind, PMF.bind_map, PMF.map_bind, PMF.pure_map,
    Function.comp_apply]
  trans ((cfg.sampleChallenge κ).eval.bind fun _ => PMF.pure true)
  · refine Probability.PMF.bind_congr_on_support _ _ _ fun e he => ?_
    trans ((cfg.sampleCommit κ w x).eval.bind fun _ => PMF.pure true)
    · refine Probability.PMF.bind_congr_on_support _ _ _ fun ts hts => ?_
      rw [hcom w x] at hts
      have htz : (ts.1, (cfg.proto κ).respond w x ts.2 e) ∈
          ((cfg.proto κ).transcript w x e).support :=
        (PMF.mem_support_map_iff _ _ _).mpr ⟨ts, hts, rfl⟩
      have hacc : (cfg.proto κ).verify x ts.1 e ((cfg.proto κ).respond w x ts.2 e) = true :=
        hcomp e he _ htz
      simp [hacc]
    · exact PMF.bind_const _ _
  · exact PMF.bind_const _ _

/-! ### Fixed-Protocol Specialization and UC Composition -/

/-- Constant-protocol specialization of `SigmaZKParams`: fixes a single Sigma protocol `P` with
uniform challenges over `[Fintype E] [Nonempty E]`. -/
@[reducible, expose] noncomputable def constParams {W X T E Z : Type} [Fintype E] [Nonempty E]
    (R : W → X → Prop) (P : SigmaProtocol W X T E Z)
    (sampleCommit : W → X → ProbComp (T × P.State)) : SigmaZKParams W X T E Z where
  rel := R
  proto := fun _ => P
  sampleCommit := fun _ => sampleCommit
  sampleChallenge := fun _ => ProbComp.uniform E

/-- Concrete UC realization of `fzkMembership R` for any fixed 2-special-sound,
perfect-special-HVZK Sigma protocol `P` with uniform challenges over `E`: achieves `RealizesWithin`
with distinguishing advantage at most the uniform challenge atom `(Fintype.card E : ℝ≥0)⁻¹`. -/
theorem realizesWithin_sigmaZK_const {W X T E Z : Type} [Fintype E] [Nonempty E]
    [DecidableEq X] [DecidableEq T] [DecidableEq Z]
    {R : W → X → Prop} [DecidableRel R] (P : SigmaProtocol W X T E Z)
    (sampleCommit : W → X → ProbComp (T × P.State))
    (simComp : X → E → ProbComp (T × Z)) {bCom bSim : ℕ}
    (hcom : P.CommitRealizedBy sampleCommit)
    (hcomB : ∀ w x, (sampleCommit w x).IsQueryBounded bCom)
    (hsimB : ∀ x e, (simComp x e).IsQueryBounded bSim)
    {extract : X → T → E → Z → E → Z → W} (hsound : P.SpecialSoundness R extract)
    {simulate : X → E → PMF (T × Z)} (hhvzk : P.SpecialHVZK R simulate)
    (hsim : ∀ x e, (simComp x e).eval = simulate x e) :
    RealizesWithin (sigmaZKProtocol (constParams R P sampleCommit)) (fzkMembership R)
      (compSimPoly (1 + Polynomial.C bSim + 2))
      (fun _ _ _ => (Fintype.card E : ℝ≥0)⁻¹) := by
  have hsec : SigmaZKSecurity (constParams R P sampleCommit) (fun _ => simComp)
      (Polynomial.C bCom) 1 (Polynomial.C bSim) (fun _ => 0)
      (fun _ => (Fintype.card E : ℝ≥0)⁻¹) := {
    commit_realized := fun _ => hcom
    commit_bounded := fun _ w x => by simpa using hcomB w x
    challenge_bounded := fun _ => by
      simpa [constParams, ProbComp.uniform, OracleComp.isCostBounded_map_iff] using
        ProbComp.isQueryBounded_unifFin _
    sim_bounded := fun _ x e => by simpa using hsimB x e
    sound := fun _ => ⟨extract, hsound⟩
    hvzk := fun _ w x hR e => by
      rw [constParams, hsim x e, hhvzk.transcript_eq w x hR e]; exact CloseTo.refl _
    challenge_atom := fun _ e => by
      rw [constParams, ProbComp.eval_uniform, Probability.PMF.uniformOfFintype_apply]
      have hne : (Fintype.card E : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      rw [ENNReal.coe_inv hne, ENNReal.coe_natCast] }
  have h := realizesWithin_sigmaZK (constParams R P sampleCommit) hsec
  have hmax : (fun (_ _ : Polynomial ℕ) (_ : ℕ) => max (0 : ℝ≥0) (Fintype.card E : ℝ≥0)⁻¹) =
      (fun _ _ _ => (Fintype.card E : ℝ≥0)⁻¹) := by
    funext _ _ _; exact max_eq_right zero_le
  rw [hmax] at h
  exact h

/-- Honest-run completeness for `constParams`, derived from `SigmaProtocol.SpecialHVZK` (via
`accepts` and `transcript_eq`). -/
theorem eval_exec_sigmaZKHonestEnv_const {W X T E Z : Type} [Fintype E] [Nonempty E]
    [DecidableEq X] [DecidableEq T] [DecidableEq Z]
    {R : W → X → Prop} [DecidableRel R] (P : SigmaProtocol W X T E Z)
    (sampleCommit : W → X → ProbComp (T × P.State))
    (hcom : P.CommitRealizedBy sampleCommit)
    {simulate : X → E → PMF (T × Z)} (hhvzk : P.SpecialHVZK R simulate)
    {w : W} {x : X} (hR : R w x) (κ : ℕ) (aux : List Bool) :
    (exec (sigmaZKProtocol (constParams R P sampleCommit)) (dummyAdversary 2 _ _) ∅
      (sigmaZKHonestEnv x w) κ aux).eval = PMF.pure true :=
  eval_exec_sigmaZKHonestEnv (constParams R P sampleCommit) κ hR hcom
    (fun e _ => complete_of_specialHVZK hhvzk w x hR e) aux

/-- Generic UC composition corollary: replacing `fcomVal 1 E` by any protocol `π` realizing
`fcomVal 1 E` yields a protocol realizing `fzkMembership cfg.rel`. -/
theorem realizes_compose_sigmaZK [DecidableRel cfg.rel] [DecidableEq X] [DecidableEq T]
    [DecidableEq Z] {simComp : ℕ → X → E → ProbComp (T × Z)} {pCom pCh pSim : Polynomial ℕ}
    {δ α : ℕ → ℝ≥0} (hsec : SigmaZKSecurity cfg simComp pCom pCh pSim δ α)
    (hδ : Negligible δ) (hα : Negligible α)
    {NQ NR : Type} {π : Protocol 2 (ValComInput E) (ValComOutput E) NQ NR}
    (hπ : Realizes π (fcomVal 1 E)) :
    Realizes (UC.compose (sigmaZKHybrid cfg) π) (fzkMembership cfg.rel) :=
  Realizes.compose_trans
    (sigmaZKHybrid_polyBounded cfg hsec.commit_bounded hsec.challenge_bounded)
    hπ (realizes_sigmaZK cfg hsec hδ hα)

/-- Concrete UC composition corollary: replacing `fcomVal 1 E` by a protocol `π` satisfying
`RealizesWithin π (fcomVal 1 E) g ε` yields concrete `RealizesWithin` for `fzkMembership cfg.rel`.
-/
theorem realizesWithin_compose_sigmaZK [DecidableRel cfg.rel] [DecidableEq X] [DecidableEq T]
    [DecidableEq Z] {simComp : ℕ → X → E → ProbComp (T × Z)} {pCom pCh pSim : Polynomial ℕ}
    {δ α : ℕ → ℝ≥0} (hsec : SigmaZKSecurity cfg simComp pCom pCh pSim δ α)
    {NQ NR : Type} {π : Protocol 2 (ValComInput E) (ValComOutput E) NQ NR}
    {g : Polynomial ℕ} {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}
    (hπ : RealizesWithin π (fcomVal 1 E) g ε) :
    RealizesWithin (UC.compose (sigmaZKHybrid cfg) π) (fzkMembership cfg.rel)
      ((compSimPoly (pCh + pSim + 2)).comp
        (Polynomial.X + compSimPoly (g.comp (Polynomial.X + 1) + 1)))
      (fun pA pZ κ =>
        ε 1 (absorbPoly (absorbPoly pZ pA) (pCom + pCh + 2)) κ + max (δ κ) (α κ)) :=
  RealizesWithin.compose_trans
    (sigmaZKHybrid_polyBounded cfg hsec.commit_bounded hsec.challenge_bounded)
    hπ (realizesWithin_sigmaZK cfg hsec) (fun _ _ _ _ _ => le_rfl)

/-! ### Parallel-Repetition Amplification (`listRepetition`) -/

/-- All-call cost bound for `OracleComp.replicate`: if `p` has cost at most `b`, then
`OracleComp.replicate k p` has cost at most `k * b`. Unlike
`ProbOracleComp.isQueryBounded_replicate`, this counts every call including private samples. -/
theorem isCostBounded_replicate {ι : Type} {spec : OracleSpec ι} {α : Type}
    {cost : ι → ℕ} {p : OracleComp spec α} {b : ℕ}
    (hp : OracleComp.IsCostBounded cost p b) :
    ∀ k, OracleComp.IsCostBounded cost (OracleComp.replicate k p) (k * b)
  | 0 => by simpa [OracleComp.replicate_zero] using OracleComp.IsCostBounded.pure [] 0
  | k + 1 => by
    rw [OracleComp.replicate_succ, Nat.succ_mul, Nat.add_comm]
    exact hp.bind fun a =>
      (OracleComp.isCostBounded_map_iff _ _ _).mpr (isCostBounded_replicate hp k)

/-- Coordinatewise verification of lists of commitments, challenges, and responses. -/
@[expose] def verifyZip {W X T E Z : Type} (P : SigmaProtocol W X T E Z) (x : X) :
    List T → List E → List Z → Bool
  | [], [], [] => true
  | t :: ts, e :: es, z :: zs => P.verify x t e z && verifyZip P x ts es zs
  | _, _, _ => false

/-- `k`-fold parallel repetition of `P` over fixed `List` carrier types, using `Probability.PMF.iid`
for independent commitment draws. -/
@[expose] noncomputable def listRepetition {W X T E Z : Type} (P : SigmaProtocol W X T E Z)
    (k : ℕ) : SigmaProtocol W X (List T) (List E) (List Z) where
  State := List P.State
  commit w x := (Probability.PMF.iid (P.commit w x) k).map fun v =>
    ((List.ofFn v).map Prod.fst, (List.ofFn v).map Prod.snd)
  respond w x sts es := List.zipWith (P.respond w x) sts es
  verify x ts es zs := decide (ts.length = k) && verifyZip P x ts es zs

/-- `ProbComp` commitment sampler for `listRepetition P k` reusing `OracleComp.replicate`. -/
@[expose] def listRepetitionCommit {W X T E Z : Type} (P : SigmaProtocol W X T E Z)
    (sampleCommit : W → X → ProbComp (T × P.State)) (k : ℕ) (w : W) (x : X) :
    ProbComp (List T × List P.State) := do
  let tss ← OracleComp.replicate k (sampleCommit w x)
  return (tss.map Prod.fst, tss.map Prod.snd)

/-- Challenge-conditioned HVZK simulator for `listRepetition P k`. Recurses on `k` (never
`es.length`) using a padding challenge `e₀ : E` so its query budget is strictly `k * bSim` on all
inputs, including malformed challenge lists of length `≠ k`. -/
@[expose] def listRepetitionSimComp {X T E Z : Type} (e₀ : E)
    (simComp : X → E → ProbComp (T × Z)) (x : X) :
    ℕ → List E → ProbComp (List T × List Z)
  | 0, _ => pure ([], [])
  | k + 1, [] => do
    let tz ← simComp x e₀
    let rest ← listRepetitionSimComp e₀ simComp x k []
    return (tz.1 :: rest.1, rest.2)
  | k + 1, e :: es => do
    let tz ← simComp x e
    let rest ← listRepetitionSimComp e₀ simComp x k es
    return (tz.1 :: rest.1, tz.2 :: rest.2)

/-- `listRepetitionCommit` realizes `(listRepetition P k).commit`. -/
theorem listRepetition_commit_realized {W X T E Z : Type} (P : SigmaProtocol W X T E Z)
    {sampleCommit : W → X → ProbComp (T × P.State)} (hcom : P.CommitRealizedBy sampleCommit)
    (k : ℕ) : (listRepetition P k).CommitRealizedBy (listRepetitionCommit P sampleCommit k) := by
  intro w x
  simp only [listRepetitionCommit, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbComp.eval_replicate_iid, hcom w x, listRepetition, PMF.map, PMF.bind_bind, PMF.pure_bind,
    Function.comp_def]

/-- Call budget of `listRepetitionCommit`. -/
theorem listRepetitionCommit_isQueryBounded {W X T E Z : Type} (P : SigmaProtocol W X T E Z)
    {sampleCommit : W → X → ProbComp (T × P.State)} {bCom : ℕ}
    (hcomB : ∀ w x, (sampleCommit w x).IsQueryBounded bCom) (k : ℕ) (w : W) (x : X) :
    (listRepetitionCommit P sampleCommit k w x).IsQueryBounded (k * bCom) := by
  have h := (isCostBounded_replicate (hcomB w x) k).bind fun tss =>
    OracleComp.IsCostBounded.pure (tss.map Prod.fst, tss.map Prod.snd) 0
  simpa [listRepetitionCommit] using h

/-- Call budget of `listRepetitionSimComp` over all inputs (regardless of `es.length`). -/
theorem listRepetitionSimComp_isQueryBounded {X T E Z : Type} (e₀ : E)
    {simComp : X → E → ProbComp (T × Z)} {bSim : ℕ}
    (hsimB : ∀ x e, (simComp x e).IsQueryBounded bSim) (x : X) :
    ∀ k es, (listRepetitionSimComp e₀ simComp x k es).IsQueryBounded (k * bSim)
  | 0, _ => by simpa [listRepetitionSimComp] using OracleComp.IsCostBounded.pure ([], []) 0
  | k + 1, [] => by
    have ih := listRepetitionSimComp_isQueryBounded e₀ hsimB x k []
    have hstep := (hsimB x e₀).bind fun tz => ih.bind fun rest =>
      OracleComp.IsCostBounded.pure (tz.1 :: rest.1, rest.2) 0
    simpa [listRepetitionSimComp, Nat.succ_mul, Nat.add_comm] using hstep
  | k + 1, e :: es => by
    have ih := listRepetitionSimComp_isQueryBounded e₀ hsimB x k es
    have hstep := (hsimB x e).bind fun tz => ih.bind fun rest =>
      OracleComp.IsCostBounded.pure (tz.1 :: rest.1, tz.2 :: rest.2) 0
    simpa [listRepetitionSimComp, Nat.succ_mul, Nat.add_comm] using hstep

/-- Coordinatewise completeness of `listRepetition P k` on challenges of length `k`. -/
theorem listRepetition_complete_of_length {W X T E Z : Type} {R : W → X → Prop}
    {P : SigmaProtocol W X T E Z} (hcomp : P.Complete R) {k : ℕ} {w : W} {x : X} (hR : R w x)
    {es : List E} (hlen : es.length = k) :
    ∀ tz ∈ ((listRepetition P k).transcript w x es).support,
      (listRepetition P k).Accepts x tz.1 es tz.2 := by
  intro tz htz
  simp only [SigmaProtocol.transcript, listRepetition, PMF.mem_support_map_iff] at htz
  rcases htz with ⟨_, ⟨v, hv, rfl⟩, rfl⟩
  rw [Probability.PMF.mem_support_iid_iff] at hv
  simp only [SigmaProtocol.Accepts, listRepetition, List.length_map, List.length_ofFn, decide_true,
    Bool.true_and]
  have aux : ∀ (m : ℕ) (v' : Fin m → T × P.State) (es' : List E),
      (∀ i, v' i ∈ (P.commit w x).support) → es'.length = m →
      verifyZip P x ((List.ofFn v').map Prod.fst) es'
        (List.zipWith (P.respond w x) ((List.ofFn v').map Prod.snd) es') = true := by
    intro m
    induction m with
    | zero =>
      intro v' es' _ hes'
      cases es' with
      | nil => rfl
      | cons _ _ => simp at hes'
    | succ m ih =>
      intro v' es' hv' hes'
      cases es' with
      | nil => simp at hes'
      | cons e es'' =>
        simp only [List.length_cons, Nat.succ.injEq] at hes'
        simp only [List.ofFn_succ, List.map_cons, List.zipWith_cons_cons, verifyZip,
          Bool.and_eq_true]
        exact ⟨hcomp.accepts_of_mem_support_commit hR (hv' 0) e,
          ih (fun i => v' i.succ) es'' (fun i => hv' i.succ) hes'⟩
  exact aux k v es hv hlen

private theorem extractZip_spec {W X T E Z : Type} [DecidableEq E] {R : W → X → Prop}
    {P : SigmaProtocol W X T E Z} {extract : X → T → E → Z → E → Z → W}
    (hsound : P.SpecialSoundness R extract) (x : X) (w₀ : W) :
    ∀ (ts : List T) (es : List E) (zs : List Z) (es' : List E) (zs' : List Z),
      es ≠ es' → verifyZip P x ts es zs = true → verifyZip P x ts es' zs' = true →
      R (extractZip extract x w₀ ts es zs es' zs') x
  | [], [], [], [], [], hne, _, _ => (hne rfl).elim
  | t :: ts, e :: es, z :: zs, e' :: es', z' :: zs', hne, hv, hv' => by
    simp only [verifyZip, Bool.and_eq_true] at hv hv'
    simp only [extractZip]
    split_ifs with he
    · exact hsound x t e z e' z' he hv.1 hv'.1
    · push Not at he
      have hes : es ≠ es' := by intro h; exact hne (by rw [he, h])
      exact extractZip_spec hsound x w₀ ts es zs es' zs' hes hv.2 hv'.2
  | [], _ :: _, _, _, _, _, hv, _ => by simp [verifyZip] at hv
  | [], _, _ :: _, _, _, _, hv, _ => by simp [verifyZip] at hv
  | [], [], [], _ :: _, _, _, _, hv' => by simp [verifyZip] at hv'
  | [], [], [], [], _ :: _, _, _, hv' => by simp [verifyZip] at hv'
  | _ :: _, [], _, _, _, _, hv, _ => by simp [verifyZip] at hv
  | _ :: _, _ :: _, [], _, _, _, hv, _ => by simp [verifyZip] at hv
  | _ :: _, _ :: _, _ :: _, [], _, _, _, hv' => by simp [verifyZip] at hv'
  | _ :: _, _ :: _, _ :: _, _ :: _, [], _, _, hv' => by simp [verifyZip] at hv'

/-- 2-special soundness of `listRepetition P k` for every `k : ℕ`. -/
theorem listRepetition_specialSoundness {W X T E Z : Type} [Nonempty W]
    {R : W → X → Prop} {P : SigmaProtocol W X T E Z} {extract : X → T → E → Z → E → Z → W}
    (hsound : P.SpecialSoundness R extract) (k : ℕ) :
    ∃ extractList : X → List T → List E → List Z → List E → List Z → W,
      (listRepetition P k).SpecialSoundness R extractList := by
  classical
  let w₀ : W := Classical.arbitrary W
  refine ⟨fun x ts es zs es' zs' => extractZip extract x w₀ ts es zs es' zs', ?_⟩
  intro x ts es zs es' zs' hne hv hv'
  simp only [SigmaProtocol.Accepts, listRepetition, Bool.and_eq_true] at hv hv'
  exact extractZip_spec hsound x w₀ ts es zs es' zs' hne hv.2 hv'.2

/-- Exact special HVZK of `listRepetitionSimComp` for `listRepetition P k` on every challenge list
`es : List E` (including malformed lists with `es.length ≠ k`). -/
theorem listRepetition_hvzk {W X T E Z : Type} {R : W → X → Prop}
    {P : SigmaProtocol W X T E Z} (e₀ : E) {simComp : X → E → ProbComp (T × Z)}
    {simulate : X → E → PMF (T × Z)} (hhvzk : P.SpecialHVZK R simulate)
    (hsim : ∀ x e, (simComp x e).eval = simulate x e)
    {w : W} {x : X} (hR : R w x) :
    ∀ (k : ℕ) (es : List E),
      (listRepetitionSimComp e₀ simComp x k es).eval = (listRepetition P k).transcript w x es
  | 0, es => by
    simp [listRepetitionSimComp, SigmaProtocol.transcript, listRepetition, Probability.PMF.iid]
  | k + 1, [] => by
    have ih := listRepetition_hvzk e₀ hhvzk hsim hR k []
    simp only [listRepetitionSimComp, ProbComp.eval_bind, ProbComp.eval_pure]
    rw [ih, hsim x e₀, hhvzk.transcript_eq w x hR e₀]
    simp only [SigmaProtocol.transcript, listRepetition, Probability.PMF.iid,
      PMF.monad_bind_eq_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def,
      List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.map_cons, List.zipWith_nil_right]
    rfl
  | k + 1, e :: es => by
    have ih := listRepetition_hvzk e₀ hhvzk hsim hR k es
    simp only [listRepetitionSimComp, ProbComp.eval_bind, ProbComp.eval_pure]
    rw [ih, hsim x e, hhvzk.transcript_eq w x hR e]
    simp only [SigmaProtocol.transcript, listRepetition, Probability.PMF.iid,
      PMF.monad_bind_eq_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def,
      List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.map_cons, List.zipWith_cons_cons]
    rfl

/-- `(κ + 1)`-fold parallel-repetition `SigmaZKParams` family turning any fixed Sigma protocol `P`
with uniform challenges over `E` into a security-parameter-indexed family over fixed `List` carrier
types, reusing `OracleComp.replicate`. -/
@[reducible, expose] noncomputable def listRepetitionParams {W X T E Z : Type} [Fintype E]
    [Nonempty E] (R : W → X → Prop) (P : SigmaProtocol W X T E Z)
    (sampleCommit : W → X → ProbComp (T × P.State)) :
    SigmaZKParams W X (List T) (List E) (List Z) where
  rel := R
  proto := fun κ => listRepetition P (κ + 1)
  sampleCommit := fun κ => listRepetitionCommit P sampleCommit (κ + 1)
  sampleChallenge := fun κ => OracleComp.replicate (κ + 1) (ProbComp.uniform E)

/-- Asymptotic UC realization (`Realizes`) of the language-membership functionality
`fzkMembership R` via `(κ + 1)`-fold parallel repetition of any single fixed 2-special-sound,
perfect-special-HVZK Sigma protocol `P` with `2 ≤ Fintype.card E`. -/
theorem realizes_sigmaZK_listRepetition {W X T E Z : Type} [Nonempty W] [Fintype E] [Nonempty E]
    [DecidableEq X] [DecidableEq T] [DecidableEq Z]
    {R : W → X → Prop} [DecidableRel R] (P : SigmaProtocol W X T E Z)
    (hcard : 2 ≤ Fintype.card E)
    (sampleCommit : W → X → ProbComp (T × P.State))
    (simComp : X → E → ProbComp (T × Z)) {bCom bSim : ℕ}
    (hcom : P.CommitRealizedBy sampleCommit)
    (hcomB : ∀ w x, (sampleCommit w x).IsQueryBounded bCom)
    (hsimB : ∀ x e, (simComp x e).IsQueryBounded bSim)
    {extract : X → T → E → Z → E → Z → W} (hsound : P.SpecialSoundness R extract)
    {simulate : X → E → PMF (T × Z)} (hhvzk : P.SpecialHVZK R simulate)
    (hsim : ∀ x e, (simComp x e).eval = simulate x e) :
    Realizes (sigmaZKProtocol (listRepetitionParams R P sampleCommit)) (fzkMembership R) := by
  let e₀ : E := Classical.arbitrary E
  let α : ℕ → ℝ≥0 := fun κ => (Fintype.card E : ℝ≥0)⁻¹ ^ (κ + 1)
  have hsec : SigmaZKSecurity (listRepetitionParams R P sampleCommit)
      (fun κ x es => listRepetitionSimComp e₀ simComp x (κ + 1) es)
      ((Polynomial.X + 1) * Polynomial.C bCom) (Polynomial.X + 1)
      ((Polynomial.X + 1) * Polynomial.C bSim) (fun _ => 0) α := {
    commit_realized := fun κ => listRepetition_commit_realized P hcom (κ + 1)
    commit_bounded := fun κ w x => by
      simpa [listRepetitionParams, listRepetition, Polynomial.eval_mul, Polynomial.eval_add] using
        listRepetitionCommit_isQueryBounded P hcomB (κ + 1) w x
    challenge_bounded := fun κ => by
      have hunif : (ProbComp.uniform E).IsQueryBounded 1 := by
        simpa [ProbComp.uniform, OracleComp.isCostBounded_map_iff] using
          ProbComp.isQueryBounded_unifFin _
      simpa [listRepetitionParams, Polynomial.eval_add] using
        isCostBounded_replicate hunif (κ + 1)
    sim_bounded := fun κ x es => by
      simpa [Polynomial.eval_mul, Polynomial.eval_add] using
        listRepetitionSimComp_isQueryBounded e₀ hsimB x (κ + 1) es
    sound := fun κ => listRepetition_specialSoundness hsound (κ + 1)
    hvzk := fun κ w x hR es => by
      rw [listRepetitionParams, listRepetition_hvzk e₀ hhvzk hsim hR (κ + 1) es]
      exact CloseTo.refl _
    challenge_atom := fun κ es => by
      have hne : (Fintype.card E : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have hatom : ∀ e : E,
          (ProbComp.uniform E).eval e ≤ (((Fintype.card E : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
        intro e
        rw [ProbComp.eval_uniform, Probability.PMF.uniformOfFintype_apply, ENNReal.coe_inv hne,
          ENNReal.coe_natCast]
      have hrep := eval_replicate_apply_le hatom (κ + 1) es
      change ProbComp.eval (OracleComp.replicate (κ + 1) (ProbComp.uniform E)) es ≤ (α κ : ℝ≥0∞)
      simpa only [α, ENNReal.coe_pow] using hrep }
  have hα : Negligible α := by
    apply negligible_of_le negligible_one_div_two_pow
    intro κ
    have hcard_le : (2 : ℝ≥0) ≤ (Fintype.card E : ℝ≥0) := by exact_mod_cast hcard
    have hinv_le : (Fintype.card E : ℝ≥0)⁻¹ ≤ (2 : ℝ≥0)⁻¹ :=
      inv_anti₀ (by norm_num) hcard_le
    have hpow_le : (Fintype.card E : ℝ≥0)⁻¹ ^ (κ + 1) ≤ (2 : ℝ≥0)⁻¹ ^ (κ + 1) :=
      pow_le_pow_left₀ zero_le hinv_le _
    have hstep : (2 : ℝ≥0)⁻¹ ^ (κ + 1) ≤ (1 : ℝ≥0) / 2 ^ κ := by
      rw [pow_succ, one_div, inv_pow]
      exact mul_le_of_le_one_right zero_le (by norm_num)
    exact hpow_le.trans hstep
  exact realizes_sigmaZK (listRepetitionParams R P sampleCommit) hsec negligible_zero hα

/-- Honest-run completeness for `listRepetitionParams`, derived from `SigmaProtocol.SpecialHVZK`
and the challenge length invariant of `OracleComp.replicate`. -/
theorem eval_exec_sigmaZKHonestEnv_listRepetition {W X T E Z : Type} [Fintype E] [Nonempty E]
    [DecidableEq X] [DecidableEq T] [DecidableEq Z]
    {R : W → X → Prop} [DecidableRel R] (P : SigmaProtocol W X T E Z)
    (sampleCommit : W → X → ProbComp (T × P.State))
    (hcom : P.CommitRealizedBy sampleCommit)
    {simulate : X → E → PMF (T × Z)} (hhvzk : P.SpecialHVZK R simulate)
    {w : W} {x : X} (hR : R w x) (κ : ℕ) (aux : List Bool) :
    (exec (sigmaZKProtocol (listRepetitionParams R P sampleCommit)) (dummyAdversary 2 _ _) ∅
      (sigmaZKHonestEnv x w) κ aux).eval = PMF.pure true :=
  eval_exec_sigmaZKHonestEnv (listRepetitionParams R P sampleCommit) κ hR
    (listRepetition_commit_realized P hcom (κ + 1))
    (fun es hes =>
      listRepetition_complete_of_length (complete_of_specialHVZK hhvzk) hR
        ((ProbComp.mem_support_replicate_iff (κ + 1) (ProbComp.uniform E) es).mp hes).1)
    aux

end

end Cslib.Crypto.Protocols.UC
