/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.SigmaZK.Core
public import CslibFrontier.Languages.Probabilistic.UntilBad.Flag

/-!
# Compact Oracle Step Semantics for Commit-Challenge-First UC Zero-Knowledge

Internal proof machinery for `CslibFrontier/Crypto/Protocols/UC/Constructions/SigmaZK.lean`:

* Generic `ProbOracleComp.runWith` helpers: machine-run translation `eval_machine_run_eq_runWith`,
  subsingleton outer-measure bound `toOuterMeasure_subsingleton_le`, one-shot approximate state
  simulation `closeTo_runWith_oneShot_of_invariant`, and query-count-independent bad-event bound
  `oneShotBad_le`.
* Closed-form PMF oracle kernels `realStep` and `idealStep` together with the execution identities
  `exec_real_eq_runWith` and `exec_ideal_eq_runWith`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.SigmaZKInternal.realStep`,
  `Cslib.Crypto.Protocols.UC.SigmaZKInternal.idealStep`.

## Main results

* `Cslib.Crypto.Protocols.UC.SigmaZKInternal.closeTo_runWith_oneShot_of_invariant`,
  `Cslib.Crypto.Protocols.UC.SigmaZKInternal.oneShotBad_le`,
  `Cslib.Crypto.Protocols.UC.SigmaZKInternal.exec_real_eq_runWith`,
  `Cslib.Crypto.Protocols.UC.SigmaZKInternal.exec_ideal_eq_runWith`.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC.SigmaZKInternal

open Cslib.Crypto.Protocols.UC
open Cslib.Probability (CloseTo)
open scoped NNReal ENNReal

/-! ### Shared proof helpers -/

section SharedLemmas

/-- Pushing `PMF.map` past `PMF.pure`. -/
theorem pmf_map_pure {α β : Type} (f : α → β) (a : α) : (PMF.pure a).map f = PMF.pure (f a) :=
  PMF.pure_bind a (PMF.pure ∘ f)

/-- Translate `Machine.closeEval (M.runFrom prog s)` into `ProbOracleComp.runWith`. -/
theorem eval_machine_runFrom_eq_runWith {ιE : Type} {E : ιE → Type} {α : Type}
    (M : Machine OracleSpec.empty E) (prog : ProbOracleComp E α) (s : M.State) :
    Machine.closeEval (M.runFrom prog s) =
      ProbOracleComp.runWith (fun q st => Machine.closeEval ((M.handle q).run st)) prog s := by
  induction prog using ProbOracleComp.induction generalizing s with
  | pure a => simp only [Machine.runFrom_pure, Machine.closeEval_pure, ProbOracleComp.runWith_pure]
  | sample_bind n cont ih =>
    simp only [Machine.runFrom_bind, Machine.runFrom_sample, Machine.closeEval_bind,
      Machine.closeEval_map, Machine.closeEval_sample, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_sample, PMF.bind_map]
    exact congrArg (PMF.bind _) (funext fun i => ih i s)
  | query_bind q cont ih =>
    simp only [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
    exact congrArg (PMF.bind _) (funext fun x => ih x.1 x.2)

/-- Translate `(M.run prog).eval` into `ProbOracleComp.runWith` from `M.init`. -/
theorem eval_machine_run_eq_runWith {ιE : Type} {E : ιE → Type} {α : Type}
    (M : Machine OracleSpec.empty E) (prog : ProbOracleComp E α) :
    (M.run prog).eval =
      M.init.eval.bind fun s =>
        (ProbOracleComp.runWith (fun q st => Machine.closeEval ((M.handle q).run st)) prog s).map
          Prod.fst := by
  change Machine.closeEval (M.link prog) = _
  simp only [Machine.link, Machine.closeEval_bind, Machine.closeEval_sample, Machine.closeEval_map,
    eval_machine_runFrom_eq_runWith]

/-- Exhaustive 4-way case split on static corruption subsets of `Fin 2`. -/
theorem finset_fin2_cases (C : Finset (Fin 2)) : C = ∅ ∨ C = {0} ∨ C = {1} ∨ C = {0, 1} := by
  by_cases h0 : (0 : Fin 2) ∈ C <;> by_cases h1 : (1 : Fin 2) ∈ C
  · right; right; right; ext i; fin_cases i <;> simp [h0, h1]
  · right; left; ext i; fin_cases i <;> simp [h0, h1]
  · right; right; left; ext i; fin_cases i <;> simp [h0, h1]
  · left; ext i; fin_cases i <;> simp [h0, h1]

private theorem pmf_toOuterMeasure_le_one {α : Type} (μ : PMF α) (S : Set α) :
    μ.toOuterMeasure S ≤ 1 := by
  calc μ.toOuterMeasure S ≤ μ.toOuterMeasure Set.univ := μ.toOuterMeasure.mono (Set.subset_univ S)
    _ = 1 := by rw [PMF.toOuterMeasure_apply]; simp only [Set.indicator_univ, PMF.tsum_coe]

/-- Outer-measure bound on any subsingleton event under a point-mass cap, without `[Fintype α]`. -/
theorem toOuterMeasure_subsingleton_le {α : Type} (μ : PMF α) {S : Set α}
    (hsub : S.Subsingleton) {c : ℝ≥0∞} (hμ : ∀ a, μ a ≤ c) : μ.toOuterMeasure S ≤ c := by
  rcases hsub.eq_empty_or_singleton with rfl | ⟨a, rfl⟩
  · rw [show μ.toOuterMeasure ∅ = 0 from μ.toOuterMeasure.empty]; exact zero_le
  · simpa only [PMF.toOuterMeasure_apply_singleton] using hμ a

/-- One-shot approximate state simulation: if at most one step transitions `spent : false → true`
within `CloseTo _ _ ε`, and every other step is exact, then the whole run is within `ε`. -/
theorem closeTo_runWith_oneShot_of_invariant {Query : Type} {spec : Query → Type}
    {S₁ S₂ α : Type} (o₁ : (q : Query) → S₁ → PMF (spec q × S₁))
    (o₂ : (q : Query) → S₂ → PMF (spec q × S₂)) (rep : S₁ → S₂) (inv : S₁ → Prop)
    (spent : S₁ → Bool) (ε : ℝ≥0∞)
    (hpres : ∀ q s, inv s → ∀ a s', (a, s') ∈ (o₁ q s).support → inv s')
    (hmono : ∀ q s, inv s → spent s = true → ∀ a s', (a, s') ∈ (o₁ q s).support → spent s' = true)
    (hspent : ∀ q s, inv s → spent s = true →
      (o₁ q s).map (Prod.map id rep) = o₂ q (rep s))
    (hunspent : ∀ q s, inv s → spent s = false →
      ((∀ a s', (a, s') ∈ (o₁ q s).support → spent s' = false) ∧
        (o₁ q s).map (Prod.map id rep) = o₂ q (rep s)) ∨
      ((∀ a s', (a, s') ∈ (o₁ q s).support → spent s' = true) ∧
        CloseTo ((o₁ q s).map (Prod.map id rep)) (o₂ q (rep s)) ε))
    (prog : ProbOracleComp spec α) (s : S₁) (hs : inv s) :
    CloseTo ((ProbOracleComp.runWith o₁ prog s).map Prod.fst)
      ((ProbOracleComp.runWith o₂ prog (rep s)).map Prod.fst)
      (if spent s then 0 else ε) := by
  induction prog using ProbOracleComp.induction generalizing s with
  | pure a =>
    simp only [ProbOracleComp.runWith_pure, PMF.pure_map]
    exact (CloseTo.refl (PMF.pure a)).mono zero_le
  | sample_bind n cont ih =>
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.bind_map,
      PMF.map_bind]
    exact CloseTo.bind_right _ fun i _ => ih i s hs
  | query_bind q cont ih =>
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.map_bind]
    cases hsp : spent s with
    | true =>
      simp only [↓reduceIte]
      have hstep := hspent q s hs hsp
      rw [← hstep, PMF.bind_map]
      refine CloseTo.bind_right (o₁ q s) fun ⟨a, s'⟩ hmem => ?_
      have hs' := hpres q s hs a s' hmem
      have hsp' := hmono q s hs hsp a s' hmem
      simpa only [Function.comp_apply, Prod.map_apply, id_eq, hsp', ↓reduceIte] using ih a s' hs'
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rcases hunspent q s hs hsp with ⟨hkeep, heq⟩ | ⟨hflip, hcl⟩
      · rw [← heq, PMF.bind_map]
        refine CloseTo.bind_right (o₁ q s) fun ⟨a, s'⟩ hmem => ?_
        have hs' := hpres q s hs a s' hmem
        have hsp' := hkeep a s' hmem
        simpa only [Function.comp_apply, Prod.map_apply, id_eq, hsp', Bool.false_eq_true,
          ↓reduceIte] using ih a s' hs'
      · have h1 : CloseTo ((o₁ q s).bind fun x =>
            (ProbOracleComp.runWith o₁ (cont x.1) x.2).map Prod.fst)
            ((o₁ q s).bind fun x =>
              (ProbOracleComp.runWith o₂ (cont x.1) (rep x.2)).map Prod.fst) 0 := by
          refine CloseTo.bind_right (o₁ q s) fun x hmem => ?_
          have hs' := hpres q s hs x.1 x.2 hmem
          have hsp' := hflip x.1 x.2 hmem
          simpa only [hsp', ↓reduceIte] using ih x.1 x.2 hs'
        have h2 : CloseTo (((o₁ q s).map (Prod.map id rep)).bind fun y =>
            (ProbOracleComp.runWith o₂ (cont y.1) y.2).map Prod.fst)
            ((o₂ q (rep s)).bind fun y =>
              (ProbOracleComp.runWith o₂ (cont y.1) y.2).map Prod.fst) ε :=
          hcl.bind_left _
        rw [PMF.bind_map] at h2
        simpa only [zero_add] using h1.trans h2

/-- One-shot bad-event supermartingale bound on `withBadFlag` without query-count dependence. -/
theorem oneShotBad_le {Query : Type} {spec : Query → Type} {S α : Type}
    (step : (q : Query) → S → PMF (spec q × (S × Bool))) (good : S → Prop) (armed : S → Bool)
    (ε : ℝ≥0∞)
    (hpres : ∀ q s, good s → ∀ a s', (a, (s', false)) ∈ (step q s).support → good s')
    (hstep : ∀ q s, good s →
      ((∀ a s' b, (a, (s', b)) ∈ (step q s).support →
          b = false ∧ (armed s' = true → armed s = true)) ∨
       (armed s = true ∧
        (∀ a s', (a, (s', false)) ∈ (step q s).support → armed s' = false) ∧
        (step q s).toOuterMeasure {x | OracleComp.FlagBad x.2} ≤ ε)))
    (prog : ProbOracleComp spec α) (s : S) (b : Bool) (hs : b = false → good s) :
    (ProbOracleComp.runWith (OracleComp.withBadFlag step) prog (s, b)).toOuterMeasure
      {x | OracleComp.FlagBad x.2} ≤
      if b then 1 else if armed s then ε else 0 := by
  induction prog using ProbOracleComp.induction generalizing s b with
  | pure a =>
    simp only [ProbOracleComp.runWith_pure, PMF.toOuterMeasure_pure_apply, Set.mem_ofPred_eq,
      OracleComp.FlagBad]
    cases b with
    | true => simp only [↓reduceIte, le_rfl]
    | false => simp only [Bool.false_eq_true, ↓reduceIte, zero_le]
  | sample_bind n cont ih =>
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.bind_map,
      PMF.toOuterMeasure_bind_apply, Function.comp_apply]
    calc ∑' i, (ProbComp.unifFin n).eval i *
          (ProbOracleComp.runWith (OracleComp.withBadFlag step) (cont i) (s, b)).toOuterMeasure
            {x | OracleComp.FlagBad x.2}
        ≤ ∑' i, (ProbComp.unifFin n).eval i * (if b then 1 else if armed s then ε else 0) :=
          tsum_le_tsum fun i => mul_le_mul_of_nonneg_left (ih i s b hs) zero_le
      _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  | query_bind q cont ih =>
    cases b with
    | true =>
      simp only [↓reduceIte]
      exact pmf_toOuterMeasure_le_one _ _
    | false =>
      have hmap : PMF.map (Prod.map id (Prod.map id (fun x : Bool => false || x))) (step q s) =
          step q s := by
        have hid : Prod.map (id : spec q → spec q)
            (Prod.map (id : S → S) (fun x : Bool => false || x)) = id := by
          ext ⟨_, _, _⟩ <;> rfl
        rw [hid, PMF.map_id]
      simp only [Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_query, OracleComp.withBadFlag, hmap,
        PMF.toOuterMeasure_bind_apply]
      have hgs := hs rfl
      rcases hstep q s hgs with hsafe | ⟨harm, hdisarm, hbad⟩
      · calc ∑' x, step q s x *
              (ProbOracleComp.runWith (OracleComp.withBadFlag step) (cont x.1) x.2).toOuterMeasure
                {y | OracleComp.FlagBad y.2}
            ≤ ∑' x, step q s x * (if armed s then ε else 0) := by
              refine tsum_le_tsum fun ⟨a, s', bf⟩ => ?_
              by_cases hmem : (a, (s', bf)) ∈ (step q s).support
              · obtain ⟨rfl, hmon⟩ := hsafe a s' bf hmem
                refine mul_le_mul_of_nonneg_left ?_ zero_le
                refine (ih a s' false (fun _ => hpres q s hgs a s' hmem)).trans ?_
                simp only [Bool.false_eq_true, ↓reduceIte]
                cases h1 : armed s' <;> cases h2 : armed s
                · simp only [Bool.false_eq_true, ↓reduceIte, le_rfl]
                · simp only [Bool.false_eq_true, ↓reduceIte, zero_le]
                · exact (Bool.false_ne_true (h2 ▸ hmon h1)).elim
                · simp only [↓reduceIte, le_rfl]
              · simp only [PMF.mem_support_iff, not_not] at hmem
                simp only [hmem, zero_mul, le_rfl]
          _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      · simp only [harm, ↓reduceIte]
        calc ∑' x, step q s x *
              (ProbOracleComp.runWith (OracleComp.withBadFlag step) (cont x.1) x.2).toOuterMeasure
                {y | OracleComp.FlagBad y.2}
            ≤ ∑' x, Set.indicator {y : spec q × (S × Bool) | OracleComp.FlagBad y.2} (step q s) x :=
              by
                refine tsum_le_tsum fun ⟨a, s', bf⟩ => ?_
                by_cases hmem : (a, (s', bf)) ∈ (step q s).support
                · cases bf with
                  | true =>
                    simp only [Set.indicator_of_mem, Set.mem_ofPred_eq, OracleComp.FlagBad]
                    exact mul_le_of_le_one_right zero_le (pmf_toOuterMeasure_le_one _ _)
                  | false =>
                    have hna := hdisarm a s' hmem
                    have hle := ih a s' false (fun _ => hpres q s hgs a s' hmem)
                    simp only [Bool.false_eq_true, ↓reduceIte, hna] at hle
                    rw [le_zero_iff.mp hle, mul_zero]
                    exact zero_le
                · simp only [PMF.mem_support_iff, not_not] at hmem
                  rw [hmem, zero_mul]
                  exact zero_le
          _ = (step q s).toOuterMeasure {y | OracleComp.FlagBad y.2} :=
            (PMF.toOuterMeasure_apply _ _).symm
          _ ≤ ε := hbad

end SharedLemmas

/-! ### Compact oracle step lemmas for real and ideal executions -/

section OracleSteps

variable {W X T E Z : Type} (cfg : SigmaZKParams W X T E Z)

/-- Environment query type against the dummy-adversary real/ideal `SigmaZK` executions. -/
abbrev ExecQ (W X T E Z : Type) : Type :=
  (Fin 2 × ZKInput X W) ⊕ RoutedNetQ 2 (ZKInput X W) (SigmaZKFullNetQ X T E Z)

/-- Environment oracle specification for the dummy-adversary real/ideal `SigmaZK` executions. -/
abbrev ExecSpec (W X T E Z : Type) :=
  execSpec 2 (ZKInput X W) (ZKOutput X)
    (RoutedNetQ 2 (ZKInput X W) (SigmaZKFullNetQ X T E Z))
    (RoutedNetR (ZKOutput X) (SigmaZKFullNetR X T E Z))

/-- Combined state of the real execution `sigmaZKProtocol cfg`. -/
abbrev RealState (κ : ℕ) : Type :=
  (ZKProverState W X T (cfg.proto κ).State Z × ZKVerifierState X T E) × ValComState E

/-- Combined state of the ideal execution `(fzk cfg.rel, sigmaZKSim cfg simComp)`. -/
abbrev IdealState (X T E Z : Type) : Type :=
  SigmaZKSimState X T E Z × ZKState X

private noncomputable def realOracle [DecidableRel cfg.rel] [DecidableEq X] [DecidableEq T]
    [DecidableEq Z] (κ : ℕ) (C : Finset (Fin 2)) (q : ExecQ W X T E Z) (s : RealState cfg κ) :
    PMF (ExecSpec W X T E Z q × RealState cfg κ) :=
  Machine.closeEval (((corruptRouter C (sigmaZKProtocol cfg κ C)).handle q).run s)

private noncomputable def idealOracle [DecidableEq X] [DecidableEq T] [DecidableEq Z]
    (simComp : ℕ → X → E → ProbComp (T × Z)) (κ : ℕ) (C : Finset (Fin 2)) (q : ExecQ W X T E Z)
    (s : IdealState X T E Z) : PMF (ExecSpec W X T E Z q × IdealState X T E Z) :=
  Machine.closeEval
    (((execMachine (fzk cfg.rel).toProtocol (sigmaZKSim cfg simComp) κ C).handle q).run s)

private theorem fcomVal_runFrom_liftParty_query {κ : ℕ} {C : Finset (Fin 2)}
    (i : Fin 2) (cx : ValComInput E) (fc : ValComState E) :
    (corruptRouter C ((fcomVal 1 E).toProtocol κ C)).runFrom
      (liftParty (NetQ := RoutedNetQ 2 (ValComInput E) CommitmentBackdoor)
        (NetR := RoutedNetR (ValComOutput E) (Option (ValComOutput E)))
        (ProbOracleComp.query (spec := partySpec 2 (ValComInput E) (ValComOutput E))
          (i, cx))) fc =
      if i ∈ C then pure (none, fc)
      else ProbOracleComp.sample (((fcomVal 1 E).onInput i cx).run fc) := by
  simp only [liftParty, ProbOracleComp.query, OracleComp.interpret_query, OracleComp.sumHandler,
    queryParty]
  erw [Machine.runFrom_query]
  by_cases hi : i ∈ C
  · simp only [corruptRouter_handle_inl_of_mem _ _ hi, hi, ↓reduceIte]; rfl
  · simp only [corruptRouter_handle_inl_of_notMem _ _ hi, hi, ↓reduceIte]; rfl

private theorem liftParty_bind {α β : Type}
    (p : ProbOracleComp (partySpec 2 (ValComInput E) (ValComOutput E)) α)
    (k : α → ProbOracleComp (partySpec 2 (ValComInput E) (ValComOutput E)) β) :
    liftParty (NetQ := RoutedNetQ 2 (ValComInput E) CommitmentBackdoor)
      (NetR := RoutedNetR (ValComOutput E) (Option (ValComOutput E))) (p >>= k) =
      liftParty p >>= fun a => liftParty (k a) :=
  OracleComp.interpret_bind _ _ _

private theorem liftParty_sample {α : Type} (p : ProbComp α) :
    liftParty (n := 2) (In := ValComInput E) (Out := ValComOutput E)
      (NetQ := RoutedNetQ 2 (ValComInput E) CommitmentBackdoor)
      (NetR := RoutedNetR (ValComOutput E) (Option (ValComOutput E)))
      (ProbOracleComp.sample p) = ProbOracleComp.sample p := by
  simp only [liftParty, ProbOracleComp.interpret_sample]
  exact (OracleComp.substitute_eq_interpret _ _).symm

private theorem closeEval_runFrom_ensureProverCommit {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (p : ZKProverState W X T (cfg.proto κ).State Z) (fc : ValComState E) :
    Machine.closeEval ((corruptRouter C ((fcomVal 1 E).toProtocol κ C)).runFrom
      (liftParty (ensureProverCommit cfg κ p)) fc) =
      match p with
      | .ready x w =>
        match valComReceiverView fc with
        | some _ => (cfg.sampleCommit κ w x).eval.map fun ts =>
            ((some (x, ts.1), .sentCommit x w ts.1 ts.2), fc)
        | none => PMF.pure ((none, .ready x w), fc)
      | .sentCommit x w t st => PMF.pure ((some (x, t), .sentCommit x w t st), fc)
      | .sentResp x t z => PMF.pure ((some (x, t), .sentResp x t z), fc)
      | .idle => PMF.pure ((none, .idle), fc) := by
  cases p with
  | idle | sentCommit _ _ _ _ | sentResp _ _ _ => rfl
  | ready x w =>
    simp only [ensureProverCommit, liftParty_bind]
    erw [Machine.runFrom_bind]
    have hq := fcomVal_runFrom_liftParty_query (E := E) (κ := κ) (C := C) 0 .query fc
    have h0q : ((fcomVal 1 E).onInput 0 .query).run fc = pure (valComReceiverView fc, fc) := rfl
    simp only [h0, ↓reduceIte, h0q] at hq
    erw [hq, pure_bind]
    cases valComReceiverView fc with
    | none => rfl
    | some _ =>
      simp only [liftParty_bind, liftParty_sample]
      erw [Machine.runFrom_bind, Machine.runFrom_sample]
      simp only [Machine.closeEval_bind, Machine.closeEval_map, Machine.closeEval_sample,
        PMF.bind_map]
      rfl

private theorem runFrom_ensureProverResp {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (p : ZKProverState W X T (cfg.proto κ).State Z) (fc : ValComState E) :
    (corruptRouter C ((fcomVal 1 E).toProtocol κ C)).runFrom
      (liftParty (ensureProverResp cfg κ p)) fc =
      match p with
      | .sentCommit x w t st =>
        match valComReceiverView fc with
        | some (.opened e) =>
          let z := (cfg.proto κ).respond w x st e
          pure ((some z, .sentResp x t z), fc)
        | _ => pure ((none, .sentCommit x w t st), fc)
      | .sentResp x t z => pure ((some z, .sentResp x t z), fc)
      | .idle => pure ((none, .idle), fc)
      | .ready x w => pure ((none, .ready x w), fc) := by
  cases p with
  | idle | ready _ _ | sentResp _ _ _ => rfl
  | sentCommit x w t st =>
    simp only [ensureProverResp, liftParty, OracleComp.interpret_bind]
    erw [Machine.runFrom_bind]
    have hq := fcomVal_runFrom_liftParty_query (E := E) (κ := κ) (C := C) 0 .query fc
    have h0q : ((fcomVal 1 E).onInput 0 .query).run fc = pure (valComReceiverView fc, fc) := rfl
    simp only [liftParty, h0, ↓reduceIte, h0q] at hq
    erw [hq, pure_bind]
    cases valComReceiverView fc with
    | none => rfl
    | some o => cases o <;> rfl

private theorem fzk_runFrom_liftNet_backdoor {κ : ℕ} {C : Finset (Fin 2)}
    (bq : ZKBackdoor X) (sf : ZKState X) :
    (corruptRouter C ((fzk cfg.rel).toProtocol κ C)).runFrom
      (liftNet (ProbOracleComp.query (spec := FzkNetSpec X W) (.inr bq))) sf =
      (fun r => (Sum.inr r.1, r.2)) <$> ProbOracleComp.sample (((fzk cfg.rel).onBackdoor bq).run sf)
    := by
  simp only [liftNet, Machine.liftRightProgram, ProbOracleComp.query, OracleComp.interpret_query,
    OracleComp.sumHandler]
  erw [Machine.runFrom_query, corruptRouter_handle_inr_inr, StateT.run_map]; rfl

private theorem fzk_runFrom_liftNet_pollFzk {κ : ℕ} {C : Finset (Fin 2)} (sf : ZKState X) :
    (corruptRouter C ((fzk cfg.rel).toProtocol κ C)).runFrom
      (liftNet (pollFzk (W := W) (X := X))) sf = pure (sf.stmt, sf) := by
  simp only [pollFzk, liftNet, Machine.liftRightProgram, OracleComp.interpret_bind]
  erw [Machine.runFrom_bind]
  have hq := fzk_runFrom_liftNet_backdoor cfg (κ := κ) (C := C) .query sf
  have hbq : ((fzk cfg.rel).onBackdoor .query).run sf = pure (sf.stmt, sf) := rfl
  simp only [liftNet, Machine.liftRightProgram, hbq] at hq
  erw [hq, pure_bind]; rfl

private theorem closeEval_runFrom_simEnsureTranscript {simComp : ℕ → X → E → ProbComp (T × Z)}
    {κ : ℕ} {C : Finset (Fin 2)} (ss : SigmaZKSimState X T E Z) (sf : ZKState X) :
    Machine.closeEval ((corruptRouter C ((fzk cfg.rel).toProtocol κ C)).runFrom
      (liftNet (simEnsureTranscript (W := W) simComp κ ss)) sf) =
      match ss.simTranscript with
      | some (x, t, _) => PMF.pure ((some (x, t), ss), sf)
      | none =>
        match ss.fcom with
        | .active e ph =>
          if ph.recDelivered then
            match sf.stmt with
            | some x => (simComp κ x e).eval.map fun tz =>
                ((some (x, tz.1), { ss with simTranscript := some (x, tz.1, tz.2) }), sf)
            | none => PMF.pure ((none, ss), sf)
          else PMF.pure ((none, ss), sf)
        | .idle => PMF.pure ((none, ss), sf) := by
  dsimp only [simEnsureTranscript]
  cases htr : ss.simTranscript with
  | some xtz => rfl
  | none =>
    cases hfc : ss.fcom with
    | idle => rfl
    | active e ph =>
      dsimp only
      cases hrec : ph.recDelivered with
      | false => rfl
      | true =>
        simp only [↓reduceIte, liftNet, Machine.liftRightProgram_bind]
        erw [Machine.runFrom_bind]
        have hp := fzk_runFrom_liftNet_pollFzk cfg (κ := κ) (C := C) sf
        simp only [liftNet] at hp
        erw [hp, pure_bind]
        cases sf.stmt with
        | none => rfl
        | some x =>
          simp only [Machine.liftRightProgram_bind, Machine.liftRightProgram_sample]
          erw [Machine.runFrom_bind, Machine.runFrom_sample]
          simp only [Machine.closeEval_bind, Machine.closeEval_map, Machine.closeEval_sample,
            PMF.bind_map]
          rfl

/-- Closed-form PMF of `ensureProverCommit` evaluated against `fcomVal` state `fc`. -/
noncomputable def ensureProverCommitPMF (κ : ℕ)
    (p : ZKProverState W X T (cfg.proto κ).State Z) (fc : ValComState E) :
    PMF (Option (X × T) × ZKProverState W X T (cfg.proto κ).State Z) :=
  match p with
  | .ready x w =>
    match valComReceiverView fc with
    | some _ => (cfg.sampleCommit κ w x).eval.map fun ts =>
        (some (x, ts.1), .sentCommit x w ts.1 ts.2)
    | none => PMF.pure (none, .ready x w)
  | .sentCommit x w t st => PMF.pure (some (x, t), .sentCommit x w t st)
  | .sentResp x t z => PMF.pure (some (x, t), .sentResp x t z)
  | .idle => PMF.pure (none, .idle)

/-- Pure evaluation of `ensureProverResp` against `fcomVal` state `fc`. -/
def ensureProverRespVal (κ : ℕ)
    (p : ZKProverState W X T (cfg.proto κ).State Z) (fc : ValComState E) :
    Option Z × ZKProverState W X T (cfg.proto κ).State Z :=
  match p with
  | .sentCommit x w t st =>
    match valComReceiverView fc with
    | some (.opened e) =>
      let z := (cfg.proto κ).respond w x st e
      (some z, .sentResp x t z)
    | _ => (none, .sentCommit x w t st)
  | .sentResp x t z => (some z, .sentResp x t z)
  | .idle => (none, .idle)
  | .ready x w => (none, .ready x w)

/-- Closed-form one-step PMF oracle kernel of the real execution `sigmaZKProtocol cfg`. -/
noncomputable def realStep [DecidableRel cfg.rel] [DecidableEq X] [DecidableEq T]
    [DecidableEq Z] (κ : ℕ) (C : Finset (Fin 2)) (q : ExecQ W X T E Z) (s : RealState cfg κ) :
    PMF (ExecSpec W X T E Z q × RealState cfg κ) :=
  let ((p, v), fc) := s
  match q with
  | .inl (i, inp) =>
    if i ∈ C then PMF.pure (none, s)
    else if i = 0 then
      match inp, p with
      | .prove x w, .idle =>
        if cfg.rel w x then PMF.pure (none, ((.ready x w, v), fc)) else PMF.pure (none, s)
      | _, _ => PMF.pure (none, s)
    else
      match inp, v with
      | .query, .done (some x) => PMF.pure (some (.verified x), s)
      | _, _ => PMF.pure (none, s)
  | .inr (.inl (_, _)) => PMF.pure (.inl none, s)
  | .inr (.inr (.inl .initChallenge)) =>
    if (1 : Fin 2) ∈ C then PMF.pure (.inr (.inl .ack), s)
    else match v with
      | .idle => (cfg.sampleChallenge κ).eval.map fun e =>
          (.inr (.inl .ack), ((p, .committed e), (valComStepInput 1 (.commit e) fc).2))
      | _ => PMF.pure (.inr (.inl .ack), s)
  | .inr (.inr (.inl .readCommit)) =>
    if (0 : Fin 2) ∈ C then PMF.pure (.inr (.inl (.commitMsg none)), s)
    else (ensureProverCommitPMF cfg κ p fc).map fun mp =>
      (.inr (.inl (.commitMsg mp.1)), ((mp.2, v), fc))
  | .inr (.inr (.inl (.deliverCommit x t))) =>
    if (1 : Fin 2) ∈ C then PMF.pure (.inr (.inl .ack), s)
    else match v with
      | .committed e =>
        if (0 : Fin 2) ∈ C then
          PMF.pure (.inr (.inl .ack), ((p, .opened e x t), valComApplyOpen fc))
        else (ensureProverCommitPMF cfg κ p fc).map fun mp =>
          if mp.1 = some (x, t) then
            (.inr (.inl .ack), ((mp.2, .opened e x t), valComApplyOpen fc))
          else (.inr (.inl .ack), ((mp.2, .committed e), fc))
      | _ => PMF.pure (.inr (.inl .ack), s)
  | .inr (.inr (.inl .readResp)) =>
    if (0 : Fin 2) ∈ C then PMF.pure (.inr (.inl (.respMsg none)), s)
    else let mp := ensureProverRespVal cfg κ p fc
      PMF.pure (.inr (.inl (.respMsg mp.1)), ((mp.2, v), fc))
  | .inr (.inr (.inl (.deliverResp z))) =>
    if (1 : Fin 2) ∈ C then PMF.pure (.inr (.inl .ack), s)
    else match v with
      | .opened e x t =>
        if (0 : Fin 2) ∈ C then
          let out := if (cfg.proto κ).verify x t e z then some x else none
          PMF.pure (.inr (.inl .ack), ((p, .done out), fc))
        else let mp := ensureProverRespVal cfg κ p fc
          if mp.1 = some z then
            let out := if (cfg.proto κ).verify x t e z then some x else none
            PMF.pure (.inr (.inl .ack), ((mp.2, .done out), fc))
          else PMF.pure (.inr (.inl .ack), ((mp.2, .opened e x t), fc))
      | _ => PMF.pure (.inr (.inl .ack), s)
  | .inr (.inr (.inr (.inl (i, cx)))) =>
    if i ∈ C then
      let res := valComStepInput i cx fc
      PMF.pure (.inr (.inr (.inl res.1)), ((p, v), res.2))
    else PMF.pure (.inr (.inr (.inl none)), s)
  | .inr (.inr (.inr (.inr bq))) =>
    let res := valComStepBackdoor bq fc
    PMF.pure (.inr (.inr (.inr res.1)), ((p, v), res.2))

private theorem fcomVal_onInput_one_openCom (fc : ValComState E) :
    ((fcomVal 1 E).onInput 1 .openCom).run fc = pure (none, valComApplyOpen fc) := by
  cases fc <;> rfl

private theorem fcomVal_onInput_one_commit (e : E) (fc : ValComState E) :
    ((fcomVal 1 E).onInput 1 (.commit e)).run fc =
      pure (none, (valComStepInput 1 (.commit e) fc).2) := by
  cases fc <;> rfl

private theorem closeEval_ensureProverCommitPMF {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (p : ZKProverState W X T (cfg.proto κ).State Z) (fc : ValComState E) :
    Machine.closeEval ((corruptRouter C ((fcomVal 1 E).toProtocol κ C)).runFrom
      (liftParty (ensureProverCommit cfg κ p)) fc) =
      (ensureProverCommitPMF cfg κ p fc).map (·, fc) := by
  rw [closeEval_runFrom_ensureProverCommit cfg h0 p fc]
  cases p with
  | idle | sentCommit _ _ _ _ | sentResp _ _ _ =>
    dsimp only [ensureProverCommitPMF]; rw [pmf_map_pure]
    rfl
  | ready x w =>
    dsimp only [ensureProverCommitPMF]
    cases valComReceiverView fc with
    | none => dsimp only; rw [pmf_map_pure]; rfl
    | some _ => dsimp only; rw [PMF.map_comp]; rfl

private theorem realOracle_inr_inr [DecidableRel cfg.rel] [DecidableEq X] [DecidableEq T]
    [DecidableEq Z] (κ : ℕ) (C : Finset (Fin 2)) (q : SigmaZKFullNetQ X T E Z)
    (p : ZKProverState W X T (cfg.proto κ).State Z) (v : ZKVerifierState X T E)
    (fc : ValComState E) :
    realOracle cfg κ C (.inr (.inr q)) ((p, v), fc) =
      (Machine.closeEval ((corruptRouter C ((fcomVal 1 E).toProtocol κ C)).runFrom
        (((hybridWrap (sigmaZKHybrid cfg κ C)).handle (.inr q)).run (p, v)) fc)).map
        fun ((r, pv'), fc') => (.inr r, (pv', fc')) := by
  dsimp only [realOracle]
  rw [corruptRouter_handle_inr_inr]
  erw [StateT.run_map, Machine.closeEval_map]
  dsimp only [sigmaZKProtocol, compose, Machine.comp, StateT.run]
  erw [Machine.closeEval_map, PMF.map_comp]
  rfl

private theorem realOracle_outer [DecidableRel cfg.rel] [DecidableEq X] [DecidableEq T]
    [DecidableEq Z] (κ : ℕ) (C : Finset (Fin 2)) (oq : SigmaZKNetQ X T Z)
    (p : ZKProverState W X T (cfg.proto κ).State Z) (v : ZKVerifierState X T E)
    (fc : ValComState E) :
    realOracle cfg κ C (.inr (.inr (.inl oq))) ((p, v), fc) =
      (Machine.closeEval ((corruptRouter C ((fcomVal 1 E).toProtocol κ C)).runFrom
        (liftParty (((sigmaZKHybrid cfg κ C).handle (.inr oq)).run (p, v))) fc)).map
        fun ((r, pv'), fc') => (.inr (.inl r), (pv', fc')) := by
  rw [realOracle_inr_inr]
  dsimp only [hybridWrap]
  change (Machine.closeEval ((corruptRouter C ((fcomVal 1 E).toProtocol κ C)).runFrom
    (liftParty ((Sum.inl <$> (sigmaZKHybrid cfg κ C).handle (.inr oq)).run (p, v))) fc)).map
    (fun x => (Sum.inr x.1.1, (x.1.2, x.2))) = _
  erw [StateT.run_map, liftParty_map, Machine.runFrom_map, Machine.closeEval_map, PMF.map_comp]
  rfl

private theorem realOracle_inner [DecidableRel cfg.rel] [DecidableEq X] [DecidableEq T]
    [DecidableEq Z] (κ : ℕ) (C : Finset (Fin 2))
    (q : RoutedNetQ 2 (ValComInput E) CommitmentBackdoor)
    (p : ZKProverState W X T (cfg.proto κ).State Z) (v : ZKVerifierState X T E)
    (fc : ValComState E) :
    realOracle cfg κ C (.inr (.inr (.inr q))) ((p, v), fc) =
      (Machine.closeEval (((corruptRouter C ((fcomVal 1 E).toProtocol κ C)).handle (.inr q)).run
        fc)).map fun (r, fc') => (.inr (.inr r), ((p, v), fc')) := by
  rw [realOracle_inr_inr]
  dsimp only [hybridWrap]
  erw [StateT.run_lift, Machine.runFrom_bind, Machine.runFrom_map, Machine.runFrom_query]
  simp only [Machine.runFrom_pure, Machine.closeEval_bind, Machine.closeEval_map,
    Machine.closeEval_pure, PMF.bind_map, PMF.map_bind]
  exact congrArg (PMF.bind _) (funext fun _ => pmf_map_pure _ _)

private theorem realOracle_eq_realStep [DecidableRel cfg.rel] [DecidableEq X] [DecidableEq T]
    [DecidableEq Z] (κ : ℕ) (C : Finset (Fin 2)) (q : ExecQ W X T E Z) (s : RealState cfg κ) :
    realOracle cfg κ C q s = realStep cfg κ C q s := by
  rcases s with ⟨⟨p, v⟩, fc⟩
  rcases q with ⟨i, inp⟩ | (⟨i, inp⟩ | (oq | (⟨i, cx⟩ | bq)))
  · by_cases hi : i ∈ C
    · simp only [realOracle, realStep, hi, ↓reduceIte, corruptRouter_handle_inl_of_mem _ _ hi]; rfl
    · simp only [realOracle, realStep, hi, ↓reduceIte, corruptRouter_handle_inl_of_notMem _ _ hi]
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte] at hi ⊢
        dsimp only [sigmaZKProtocol, compose, Machine.comp, hybridWrap, sigmaZKHybrid, StateT.run]
        simp only [hi, ↓reduceIte]
        cases inp with
        | query => rfl
        | prove x w =>
          cases p with
          | ready _ _ | sentCommit _ _ _ _ | sentResp _ _ _ => rfl
          | idle => by_cases hR : cfg.rel w x <;> simp only [hR, ↓reduceIte] <;> rfl
      · simp only [Fin.mk_one, Fin.isValue, Fin.one_eq_zero_iff] at hi ⊢
        dsimp only [sigmaZKProtocol, compose, Machine.comp, hybridWrap, sigmaZKHybrid, StateT.run]
        simp only [Fin.one_eq_zero_iff, ↓reduceIte, hi]
        cases inp with
        | prove _ _ => rfl
        | query => cases v with
          | idle | committed _ | opened _ _ _ => rfl
          | done ox => cases ox <;> rfl
  · by_cases hi : i ∈ C
    · simp only [realOracle, realStep, corruptRouter_handle_inr_inl_of_mem _ _ hi]
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] at hi ⊢ <;>
        (dsimp only [sigmaZKProtocol, compose, Machine.comp, hybridWrap, sigmaZKHybrid, StateT.run];
          simp only [hi, ↓reduceIte, Fin.one_eq_zero_iff]; rfl)
    · simp only [realOracle, realStep, corruptRouter_handle_inr_inl_of_notMem _ _ hi]; rfl
  · rw [realOracle_outer]
    cases oq with
    | initChallenge =>
      dsimp only [realStep, sigmaZKHybrid, StateT.run]
      by_cases h1 : (1 : Fin 2) ∈ C
      · simp only [h1, ↓reduceIte]; exact pmf_map_pure _ _
      · simp only [h1, ↓reduceIte]
        cases v with
        | committed _ | opened _ _ _ | done _ => exact pmf_map_pure _ _
        | idle =>
          simp only [liftParty_bind, liftParty_sample]
          erw [Machine.runFrom_bind, Machine.runFrom_sample]
          simp only [Machine.closeEval_bind, Machine.closeEval_map, Machine.closeEval_sample,
            PMF.bind_map, PMF.map_bind]
          refine congrArg (PMF.bind _) (funext fun e => ?_)
          simp only [Function.comp_apply]
          erw [Machine.runFrom_bind]
          have hq := fcomVal_runFrom_liftParty_query (E := E) (κ := κ) (C := C) 1 (.commit e) fc
          simp only [h1, ↓reduceIte, fcomVal_onInput_one_commit] at hq
          erw [hq, pure_bind]; exact pmf_map_pure _ _
    | readCommit =>
      dsimp only [realStep, sigmaZKHybrid, StateT.run]
      by_cases h0 : (0 : Fin 2) ∈ C
      · simp only [h0, ↓reduceIte]; exact pmf_map_pure _ _
      · simp only [h0, ↓reduceIte, liftParty_bind]
        erw [Machine.runFrom_bind]
        simp only [Machine.closeEval_bind, PMF.map_bind]
        rw [closeEval_ensureProverCommitPMF cfg h0 p fc]
        erw [PMF.bind_map]
        exact congrArg (PMF.bind _) (funext fun mp => pmf_map_pure _ _)
    | deliverCommit x t =>
      dsimp only [realStep, sigmaZKHybrid, StateT.run]
      by_cases h1 : (1 : Fin 2) ∈ C
      · simp only [h1, ↓reduceIte]; exact pmf_map_pure _ _
      · simp only [h1, ↓reduceIte]
        cases v with
        | idle | opened _ _ _ | done _ => exact pmf_map_pure _ _
        | committed e =>
          by_cases h0 : (0 : Fin 2) ∈ C
          · simp only [h0, ↓reduceIte, liftParty_bind]
            erw [Machine.runFrom_bind]
            have hq := fcomVal_runFrom_liftParty_query (E := E) (κ := κ) (C := C) 1 .openCom fc
            simp only [h1, ↓reduceIte, fcomVal_onInput_one_openCom] at hq
            erw [hq, pure_bind]; exact pmf_map_pure _ _
          · simp only [h0, ↓reduceIte, liftParty_bind]
            erw [Machine.runFrom_bind]
            simp only [Machine.closeEval_bind, PMF.map_bind]
            rw [closeEval_ensureProverCommitPMF cfg h0 p fc]
            erw [PMF.bind_map]
            refine congrArg (PMF.bind _) (funext fun mp => ?_)
            dsimp only [Function.comp]
            by_cases hm : mp.1 = some (x, t)
            · simp only [hm, ↓reduceIte, liftParty_bind]
              erw [Machine.runFrom_bind]
              have hq := fcomVal_runFrom_liftParty_query (E := E) (κ := κ) (C := C) 1 .openCom fc
              simp only [h1, ↓reduceIte, fcomVal_onInput_one_openCom] at hq
              erw [hq, pure_bind]; exact pmf_map_pure _ _
            · simp only [hm, ↓reduceIte]; exact pmf_map_pure _ _
    | readResp =>
      dsimp only [realStep, sigmaZKHybrid, StateT.run]
      by_cases h0 : (0 : Fin 2) ∈ C
      · simp only [h0, ↓reduceIte]; exact pmf_map_pure _ _
      · simp only [h0, ↓reduceIte, liftParty_bind]
        erw [Machine.runFrom_bind, runFrom_ensureProverResp cfg h0 p fc]
        cases p with
        | idle | ready _ _ | sentResp _ _ _ => exact pmf_map_pure _ _
        | sentCommit x w t st =>
          dsimp only [ensureProverRespVal]
          cases valComReceiverView fc with
          | none => exact pmf_map_pure _ _
          | some o => cases o <;> exact pmf_map_pure _ _
    | deliverResp z =>
      dsimp only [realStep, sigmaZKHybrid, StateT.run]
      by_cases h1 : (1 : Fin 2) ∈ C
      · simp only [h1, ↓reduceIte]; exact pmf_map_pure _ _
      · simp only [h1, ↓reduceIte]
        cases v with
        | idle | committed _ | done _ => exact pmf_map_pure _ _
        | opened e x t =>
          by_cases h0 : (0 : Fin 2) ∈ C
          · simp only [h0, ↓reduceIte]; exact pmf_map_pure _ _
          · simp only [h0, ↓reduceIte, liftParty_bind]
            erw [Machine.runFrom_bind, runFrom_ensureProverResp cfg h0 p fc]
            cases p with
            | idle | ready _ _ =>
              dsimp only [ensureProverRespVal]; erw [pure_bind]; exact pmf_map_pure _ _
            | sentResp x' t' z' =>
              dsimp only [ensureProverRespVal]; erw [pure_bind]
              by_cases hz : some z' = some z <;>
                simp only [hz, ↓reduceIte] <;> exact pmf_map_pure _ _
            | sentCommit x' w' t' st' =>
              dsimp only [ensureProverRespVal]
              rcases fc with _ | ⟨e', ⟨op, recDel, openDel⟩⟩
              · dsimp only [valComReceiverView]; erw [pure_bind]; exact pmf_map_pure _ _
              · cases openDel
                · cases recDel
                  · simp only [valComReceiverView, Bool.false_eq_true, ↓reduceIte]
                    erw [pure_bind]; exact pmf_map_pure _ _
                  · simp only [valComReceiverView, Bool.false_eq_true, ↓reduceIte]
                    erw [pure_bind]; exact pmf_map_pure _ _
                · simp only [valComReceiverView, ↓reduceIte]
                  erw [pure_bind]
                  by_cases hz : some ((cfg.proto κ).respond w' x' st' e') = some z <;>
                    simp only [hz, ↓reduceIte] <;> exact pmf_map_pure _ _
  · rw [realOracle_inner]
    dsimp only [realStep]
    by_cases hi : i ∈ C
    · simp only [hi, ↓reduceIte, corruptRouter_handle_inr_inl_of_mem _ _ hi]
      fin_cases i <;> cases cx <;> cases fc <;> exact pmf_map_pure _ _
    · simp only [hi, ↓reduceIte, corruptRouter_handle_inr_inl_of_notMem _ _ hi]
      exact pmf_map_pure _ _
  · rw [realOracle_inner]
    dsimp only [realStep]
    rw [corruptRouter_handle_inr_inr]
    cases bq <;> cases fc <;> exact pmf_map_pure _ _

/-- Closed-form PMF of `simEnsureTranscript` evaluated against `fzk` state `sf`. -/
noncomputable def simEnsureTranscriptPMF (simComp : ℕ → X → E → ProbComp (T × Z))
    (κ : ℕ) (ss : SigmaZKSimState X T E Z) (sf : ZKState X) :
    PMF (Option (X × T) × SigmaZKSimState X T E Z) :=
  match ss.simTranscript with
  | some (x, t, _) => PMF.pure (some (x, t), ss)
  | none =>
    match ss.fcom with
    | .active e ph =>
      if ph.recDelivered then
        match sf.stmt with
        | some x => (simComp κ x e).eval.map fun tz =>
            (some (x, tz.1), { ss with simTranscript := some (x, tz.1, tz.2) })
        | none => PMF.pure (none, ss)
      else PMF.pure (none, ss)
    | .idle => PMF.pure (none, ss)

open Classical in
/-- Pure state transition of `fzk cfg.rel` on backdoor query `corruptProve x`. -/
noncomputable def fzkStepCorruptProve (x : X) (sf : ZKState X) : ZKState X :=
  if sf.corrupt0 && sf.stmt.isNone then
    if ∃ w, cfg.rel w x then { sf with stmt := some x } else sf
  else sf

/-- Pure state transition of `fzk cfg.rel` on backdoor query `deliver`. -/
def fzkStepDeliver (sf : ZKState X) : ZKState X :=
  if sf.stmt.isSome then { sf with delivered := true } else sf

/-- Closed-form one-step PMF oracle kernel of the ideal execution `(fzk, sigmaZKSim)`. -/
noncomputable def idealStep [DecidableRel cfg.rel] [DecidableEq X] [DecidableEq T]
    [DecidableEq Z] (simComp : ℕ → X → E → ProbComp (T × Z)) (κ : ℕ) (C : Finset (Fin 2))
    (q : ExecQ W X T E Z) (s : IdealState X T E Z) :
    PMF (ExecSpec W X T E Z q × IdealState X T E Z) :=
  let (ss, sf) := s
  match q with
  | .inl (i, inp) =>
    if i ∈ C then PMF.pure (none, s)
    else if i = 0 then
      match inp with
      | .prove x w =>
        if sf.stmt.isNone then
          if cfg.rel w x then PMF.pure (none, (ss, { sf with stmt := some x }))
          else PMF.pure (none, s)
        else PMF.pure (none, s)
      | .query => PMF.pure (none, s)
    else
      match inp with
      | .query => if sf.delivered then PMF.pure (sf.stmt.map .verified, s) else PMF.pure (none, s)
      | .prove _ _ => PMF.pure (none, s)
  | .inr (.inl (_, _)) => PMF.pure (.inl none, s)
  | .inr (.inr (.inl .initChallenge)) =>
    if (1 : Fin 2) ∈ C then PMF.pure (.inr (.inl .ack), s)
    else match ss.verifier with
      | .idle => (cfg.sampleChallenge κ).eval.map fun e =>
          let fc' := (valComStepInput 1 (.commit e) ss.fcom).2
          (.inr (.inl .ack), ({ ss with fcom := fc', verifier := .committed e }, sf))
      | _ => PMF.pure (.inr (.inl .ack), s)
  | .inr (.inr (.inl .readCommit)) =>
    if (0 : Fin 2) ∈ C then PMF.pure (.inr (.inl (.commitMsg none)), s)
    else (simEnsureTranscriptPMF simComp κ ss sf).map fun ms =>
      (.inr (.inl (.commitMsg ms.1)), (ms.2, sf))
  | .inr (.inr (.inl (.deliverCommit x t))) =>
    if (1 : Fin 2) ∈ C then PMF.pure (.inr (.inl .ack), s)
    else match ss.verifier with
      | .committed e =>
        if (0 : Fin 2) ∈ C then
          PMF.pure (.inr (.inl .ack),
            ({ ss with fcom := valComApplyOpen ss.fcom, verifier := .opened e x t }, sf))
        else (simEnsureTranscriptPMF simComp κ ss sf).map fun ms =>
          if ms.1 = some (x, t) then
            (.inr (.inl .ack),
              ({ ms.2 with fcom := valComApplyOpen ms.2.fcom, verifier := .opened e x t }, sf))
          else (.inr (.inl .ack), (ms.2, sf))
      | _ => PMF.pure (.inr (.inl .ack), s)
  | .inr (.inr (.inl .readResp)) =>
    if (0 : Fin 2) ∈ C then PMF.pure (.inr (.inl (.respMsg none)), s)
    else let ms := simEnsureResp ss
      PMF.pure (.inr (.inl (.respMsg ms.1)), (ms.2, sf))
  | .inr (.inr (.inl (.deliverResp z))) =>
    if (1 : Fin 2) ∈ C then PMF.pure (.inr (.inl .ack), s)
    else match ss.verifier with
      | .opened e x t =>
        if (0 : Fin 2) ∈ C then
          if (cfg.proto κ).verify x t e z = true then
            let sf' := fzkStepDeliver (fzkStepCorruptProve cfg x sf)
            PMF.pure (.inr (.inl .ack), ({ ss with verifier := .done (some x) }, sf'))
          else PMF.pure (.inr (.inl .ack), ({ ss with verifier := .done none }, sf))
        else let ms := simEnsureResp ss
          if ms.1 = some z then
            if (cfg.proto κ).verify x t e z = true then
              PMF.pure (.inr (.inl .ack),
                ({ ms.2 with verifier := .done (some x) }, fzkStepDeliver sf))
            else PMF.pure (.inr (.inl .ack), ({ ms.2 with verifier := .done none }, sf))
          else PMF.pure (.inr (.inl .ack), (ms.2, sf))
      | _ => PMF.pure (.inr (.inl .ack), s)
  | .inr (.inr (.inr (.inl (i, cx)))) =>
    if i ∈ C then
      let res := valComStepInput i cx ss.fcom
      PMF.pure (.inr (.inr (.inl res.1)), ({ ss with fcom := res.2 }, sf))
    else PMF.pure (.inr (.inr (.inl none)), s)
  | .inr (.inr (.inr (.inr bq))) =>
    let res := valComStepBackdoor bq ss.fcom
    PMF.pure (.inr (.inr (.inr res.1)), ({ ss with fcom := res.2 }, sf))

private theorem closeEval_simEnsureTranscriptPMF {simComp : ℕ → X → E → ProbComp (T × Z)}
    {κ : ℕ} {C : Finset (Fin 2)} (ss : SigmaZKSimState X T E Z) (sf : ZKState X) :
    Machine.closeEval ((corruptRouter C ((fzk cfg.rel).toProtocol κ C)).runFrom
      (liftNet (simEnsureTranscript (W := W) simComp κ ss)) sf) =
      (simEnsureTranscriptPMF simComp κ ss sf).map (·, sf) := by
  rw [closeEval_runFrom_simEnsureTranscript cfg ss sf]
  dsimp only [simEnsureTranscriptPMF]
  cases ss.simTranscript with
  | some xtz => rcases xtz with ⟨x, t, z⟩; dsimp only; rw [pmf_map_pure]; rfl
  | none =>
    cases ss.fcom with
    | idle => dsimp only; rw [pmf_map_pure]; rfl
    | active e ph =>
      rcases ph with ⟨op, recDel, openDel⟩
      cases recDel with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, pmf_map_pure]; rfl
      | true =>
        simp only [↓reduceIte]
        cases sf.stmt with
        | none => simp only [pmf_map_pure]; rfl
        | some x => dsimp only; rw [PMF.map_comp]; rfl

private theorem fzk_onBackdoor_corruptProve_eq (x : X) (sf : ZKState X) :
    ((fzk cfg.rel).onBackdoor (.corruptProve x)).run sf =
      pure (none, fzkStepCorruptProve cfg x sf) := by
  dsimp only [fzk, fzkStepCorruptProve, StateT.run]
  split_ifs <;> rfl

private theorem fzk_onBackdoor_deliver_eq (sf : ZKState X) :
    ((fzk cfg.rel).onBackdoor .deliver).run sf = pure (none, fzkStepDeliver sf) := by
  dsimp only [fzk, fzkStepDeliver, StateT.run]
  split_ifs <;> rfl

private theorem idealOracle_inr [DecidableEq X] [DecidableEq T]
    [DecidableEq Z] (simComp : ℕ → X → E → ProbComp (T × Z)) (κ : ℕ) (C : Finset (Fin 2))
    (q : RoutedNetQ 2 (ZKInput X W) (SigmaZKFullNetQ X T E Z)) (ss : SigmaZKSimState X T E Z)
    (sf : ZKState X) :
    idealOracle cfg simComp κ C (.inr q) (ss, sf) =
      (Machine.closeEval ((corruptRouter C ((fzk cfg.rel).toProtocol κ C)).runFrom
        (liftNet (((sigmaZKSim cfg simComp κ C).handle q).run ss)) sf)).map
        fun ((r, ss'), sf') => (r, (ss', sf')) := by
  dsimp only [idealOracle]
  erw [execMachine_handle_inr, Machine.closeEval_map]
  rfl

private theorem idealOracle_eq_idealStep [DecidableRel cfg.rel] [DecidableEq X] [DecidableEq T]
    [DecidableEq Z] (simComp : ℕ → X → E → ProbComp (T × Z)) (κ : ℕ) (C : Finset (Fin 2))
    (q : ExecQ W X T E Z) (s : IdealState X T E Z) :
    idealOracle cfg simComp κ C q s = idealStep cfg simComp κ C q s := by
  rcases s with ⟨ss, sf⟩
  rcases q with ⟨i, inp⟩ | (⟨i, inp⟩ | (oq | (⟨i, cx⟩ | bq)))
  · dsimp only [idealStep]
    by_cases hi : i ∈ C
    · simp only [idealOracle, hi, ↓reduceIte, execMachine_handle_inl_of_mem _ _ _ _ hi]; rfl
    · simp only [idealOracle, hi, ↓reduceIte]
      erw [execMachine_handle_inl_of_notMem _ _ _ _ hi, Machine.closeEval_map]
      dsimp only [IdealFunctionality.toProtocol, fzk, StateT.run]
      by_cases h0 : i = 0
      · simp only [h0, ↓reduceIte]
        cases inp with
        | query => exact pmf_map_pure _ _
        | prove x w =>
          cases sf.stmt.isNone with
          | false => exact pmf_map_pure _ _
          | true =>
            by_cases hR : cfg.rel w x <;> simp only [hR, ↓reduceIte] <;> exact pmf_map_pure _ _
      · simp only [h0, ↓reduceIte]
        cases inp with
        | prove _ _ => exact pmf_map_pure _ _
        | query => cases sf.delivered <;> exact pmf_map_pure _ _
  · rw [idealOracle_inr]; dsimp only [idealStep, sigmaZKSim, StateT.run]; exact pmf_map_pure _ _
  · rw [idealOracle_inr]
    cases oq with
    | initChallenge =>
      dsimp only [idealStep, sigmaZKSim, StateT.run]
      by_cases h1 : (1 : Fin 2) ∈ C
      · simp only [h1, ↓reduceIte]; exact pmf_map_pure _ _
      · simp only [h1, ↓reduceIte]
        cases hv : ss.verifier with
        | committed _ | opened _ _ _ | done _ => exact pmf_map_pure _ _
        | idle =>
          simp only [liftNet, Machine.liftRightProgram_bind, Machine.liftRightProgram_sample]
          erw [Machine.runFrom_bind, Machine.runFrom_sample]
          simp only [Machine.closeEval_bind, Machine.closeEval_map, Machine.closeEval_sample,
            PMF.bind_map, PMF.map_bind]
          refine congrArg (PMF.bind _) (funext fun e => ?_)
          cases ss.fcom <;> exact pmf_map_pure _ _
    | readCommit =>
      dsimp only [idealStep, sigmaZKSim, StateT.run]
      by_cases h0 : (0 : Fin 2) ∈ C
      · simp only [h0, ↓reduceIte]; exact pmf_map_pure _ _
      · simp only [h0, ↓reduceIte, liftNet, Machine.liftRightProgram_bind]
        erw [Machine.runFrom_bind]
        simp only [Machine.closeEval_bind, PMF.map_bind]
        rw [closeEval_simEnsureTranscriptPMF cfg ss sf]
        erw [PMF.bind_map]
        exact congrArg (PMF.bind _) (funext fun ms => pmf_map_pure _ _)
    | deliverCommit x t =>
      dsimp only [idealStep, sigmaZKSim, StateT.run]
      by_cases h1 : (1 : Fin 2) ∈ C
      · simp only [h1, ↓reduceIte]; exact pmf_map_pure _ _
      · simp only [h1, ↓reduceIte]
        cases hv : ss.verifier with
        | idle | opened _ _ _ | done _ => exact pmf_map_pure _ _
        | committed e =>
          by_cases h0 : (0 : Fin 2) ∈ C
          · simp only [h0, ↓reduceIte]; exact pmf_map_pure _ _
          · simp only [h0, ↓reduceIte, liftNet, Machine.liftRightProgram_bind]
            erw [Machine.runFrom_bind]
            simp only [Machine.closeEval_bind, PMF.map_bind]
            rw [closeEval_simEnsureTranscriptPMF cfg ss sf]
            erw [PMF.bind_map]
            refine congrArg (PMF.bind _) (funext fun ms => ?_)
            dsimp only [Function.comp]
            by_cases hm : ms.1 = some (x, t)
            · simp only [hm, ↓reduceIte]; exact pmf_map_pure _ _
            · simp only [hm, ↓reduceIte]; exact pmf_map_pure _ _
    | readResp =>
      dsimp only [idealStep, sigmaZKSim, StateT.run]
      by_cases h0 : (0 : Fin 2) ∈ C <;> simp only [h0, ↓reduceIte] <;> exact pmf_map_pure _ _
    | deliverResp z =>
      dsimp only [idealStep, sigmaZKSim, StateT.run]
      by_cases h1 : (1 : Fin 2) ∈ C
      · simp only [h1, ↓reduceIte]; exact pmf_map_pure _ _
      · simp only [h1, ↓reduceIte]
        cases hv : ss.verifier with
        | idle | committed _ | done _ => exact pmf_map_pure _ _
        | opened e x t =>
          by_cases h0 : (0 : Fin 2) ∈ C
          · simp only [h0, ↓reduceIte]
            by_cases hacc : (cfg.proto κ).verify x t e z = true
            · simp only [hacc, ↓reduceIte, liftNet, Machine.liftRightProgram_bind]
              erw [Machine.runFrom_bind]
              have hq1 := fzk_runFrom_liftNet_backdoor cfg (κ := κ) (C := C) (.corruptProve x) sf
              simp only [liftNet, fzk_onBackdoor_corruptProve_eq] at hq1
              erw [hq1, pure_bind, Machine.runFrom_bind]
              have hq2 := fzk_runFrom_liftNet_backdoor cfg (κ := κ) (C := C) .deliver
                (fzkStepCorruptProve cfg x sf)
              simp only [liftNet, fzk_onBackdoor_deliver_eq] at hq2
              erw [hq2, pure_bind]; exact pmf_map_pure _ _
            · simp only [hacc]; exact pmf_map_pure _ _
          · simp only [h0, ↓reduceIte]
            split_ifs with h1' h2'
            · simp only [liftNet, Machine.liftRightProgram_bind]
              erw [Machine.runFrom_bind]
              have hq := fzk_runFrom_liftNet_backdoor cfg (κ := κ) (C := C) .deliver sf
              simp only [liftNet, fzk_onBackdoor_deliver_eq] at hq
              erw [hq, pure_bind]; exact pmf_map_pure _ _
            · exact pmf_map_pure _ _
            · exact pmf_map_pure _ _
  · rw [idealOracle_inr]; dsimp only [idealStep, sigmaZKSim, StateT.run]
    by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte] <;> exact pmf_map_pure _ _
  · rw [idealOracle_inr]; dsimp only [idealStep, sigmaZKSim, StateT.run]; exact pmf_map_pure _ _

/-- Real dummy-adversary execution equals `ProbOracleComp.runWith (realStep cfg κ C)`. -/
theorem exec_real_eq_runWith [DecidableRel cfg.rel] [DecidableEq X] [DecidableEq T]
    [DecidableEq Z] (C : Finset (Fin 2))
    (Env : Environment 2 (ZKInput X W) (ZKOutput X)
      (RoutedNetQ 2 (ZKInput X W) (SigmaZKFullNetQ X T E Z))
      (RoutedNetR (ZKOutput X) (SigmaZKFullNetR X T E Z)))
    (κ : ℕ) (z : List Bool) :
    (exec (sigmaZKProtocol cfg) (dummyAdversary 2 _ _) C Env κ z).eval =
      (ProbOracleComp.runWith (realStep cfg κ C) (Env κ z)
        (((.idle, .idle), .idle) : RealState cfg κ)).map Prod.fst := by
  rw [exec_dummyAdversary, eval_machine_run_eq_runWith]
  have hor : (fun q st => Machine.closeEval (((corruptRouter C (sigmaZKProtocol cfg κ C)).handle
      q).run st)) = realStep cfg κ C :=
    funext fun q => funext fun s => realOracle_eq_realStep cfg κ C q s
  rw [hor]
  exact PMF.pure_bind (((.idle, .idle), .idle) : RealState cfg κ)
    fun s => (ProbOracleComp.runWith (realStep cfg κ C) (Env κ z) s).map Prod.fst

/-- Ideal `(fzk, sigmaZKSim)` execution equals `ProbOracleComp.runWith (idealStep cfg simComp κ C)`.
-/
theorem exec_ideal_eq_runWith [DecidableRel cfg.rel] [DecidableEq X] [DecidableEq T]
    [DecidableEq Z] (simComp : ℕ → X → E → ProbComp (T × Z)) (C : Finset (Fin 2))
    (Env : Environment 2 (ZKInput X W) (ZKOutput X)
      (RoutedNetQ 2 (ZKInput X W) (SigmaZKFullNetQ X T E Z))
      (RoutedNetR (ZKOutput X) (SigmaZKFullNetR X T E Z)))
    (κ : ℕ) (z : List Bool) :
    (exec (fzk cfg.rel).toProtocol (sigmaZKSim cfg simComp) C Env κ z).eval =
      (ProbOracleComp.runWith (idealStep cfg simComp κ C) (Env κ z)
        (({}, { corrupt0 := decide ((0 : Fin 2) ∈ C) }) : IdealState X T E Z)).map Prod.fst := by
  rw [exec, eval_machine_run_eq_runWith]
  have hor : (fun q st => Machine.closeEval
      (((execMachine (fzk cfg.rel).toProtocol (sigmaZKSim cfg simComp) κ C).handle q).run st)) =
      idealStep cfg simComp κ C :=
    funext fun q => funext fun s => idealOracle_eq_idealStep cfg simComp κ C q s
  rw [hor]
  exact PMF.pure_bind (({}, { corrupt0 := decide ((0 : Fin 2) ∈ C) }) : IdealState X T E Z)
    fun s => (ProbOracleComp.runWith (idealStep cfg simComp κ C) (Env κ z) s).map Prod.fst

end OracleSteps

end Cslib.Crypto.Protocols.UC.SigmaZKInternal

end
