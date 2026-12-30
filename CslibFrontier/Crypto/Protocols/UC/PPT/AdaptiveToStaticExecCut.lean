/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.AdaptiveToStatic
public import CslibFrontier.Crypto.Protocols.UC.PPT.AdaptiveExecCut
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Crypto.Protocols.UC.PPT.AdaptiveToStaticExecCut.Clamp
import CslibFrontier.Crypto.Protocols.UC.PPT.RepliesFitPost
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Execution-capped computational static-from-adaptive UC emulation

Original library infrastructure (no cited theorem), lifting
`CslibFrontier.Crypto.Protocols.UC.AdaptiveToStatic` into the execution-capped computational
adaptive UC layer `CslibFrontier.Crypto.Protocols.UC.PPT.AdaptiveExecCut`
(`AdaptiveProfile.execCut`, `AdaptiveEmulatesOn`, `AdaptiveBoundedEmulation`).

## Model and scope

* **Snapshot `.static` vs. ordinary static `UC.exec`:** theorems relate `.adaptive` and `.static`
  modes inside the fixed-`n`, pull-only, single-session snapshot router (`adaptiveRouter`,
  `adaptiveExec`), which is distinct from ordinary static `UC.exec` / `Computational.EmulatesOn`,
  call-budget `AdaptiveEmulates`, and Canetti's ITM UC model ([Canetti2020]).
* **Uniformity:** `Computational.Close` quantifies over uniform strict-PPT auxiliary-input
  samplers (`IsPPTOn encUnary encBits`), not non-uniform advice.
* **Ideal-side reply-cap sharpness:** `clampStatic` preserves `IsPPT`, `IsSteady`,
  `IsReachableReplyBounded`, `AdaptiveAdversaryCap`, and real-side `AdaptiveProtocolCap`
  unconditionally (`AdaptiveToStaticExecCut.Clamp`). Unconditional lifting targets
  `AdaptiveProfile.withAdversaryCap`, while matched `execCut → execCut` lifting uses an explicit
  ideal-side `AdaptiveProtocolCap .static`, `S.NoNewCorrupt`, or `F.memory = .erasing` +
  `F.IsReachableReplyBounded`. Separations and echo-doubling sharpness live in
  `AdaptiveToStaticExecCut.Separations` and `AdaptiveToStaticExecCut.Sharpness`.

## Main definitions and results

* `Cslib.Crypto.Protocols.UC.Computational.statusProbeEnv`: uniform `.status` distinguisher
  parameterized by `C₀ : ℕ → Finset (Fin n)` (reusing
  `Cslib.Crypto.Protocols.UC.statusPostEnv` and `Cslib.Crypto.Protocols.UC.queryStatus`).
* `Cslib.Crypto.Protocols.UC.Computational.sampled_advantage_static_clampStatic_le`: factor-1
  concrete sampled distinguishing-advantage transfer.
* `Cslib.Crypto.Protocols.UC.Computational.AdaptiveWitness.static_of_adaptive_of_protocolCap`,
  `static_of_adaptive_to_adversaryCap`, `static_of_adaptive_of_erasing`,
  `static_of_adaptive_of_noNewCorrupt`, `adaptiveEmulatesOn_static_execCut_of_adaptive`,
  `adaptiveEmulatesOn_static_steadyExecCut_of_adaptive`,
  `adaptiveEmulatesOn_static_execCut_to_adversaryCap`,
  `AdaptiveBoundedEmulation.static_of_adaptive`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], J. ACM 67(5), Article 28, 2020,
  Sections 4.4 and 7.1: background context only.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Computational

open Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### 1. Uniform status-post environments and factor-1 concrete sampled advantage bound -/

section StatusEnvs

variable {n : ℕ} {I O N₁ R₁ V₁ N₂ R₂ V₂ Q R : Type}

/-- Single-query adaptive environment probing `.status` and checking equality with `C₀ κ`. -/
@[expose] def statusProbeEnv (C₀ : ℕ → Finset (Fin n)) : AdaptiveEnvironment n I O Q R :=
  fun κ _ => do
    let C ← queryStatus
    pure ((fun c : Finset (Fin n) => decide (c = C₀ κ)) C)

private theorem statusProbeEnv_isPPT {party : WordPort (Fin n × I) (Option O)}
    {control : WordPort Q R} {C₀ : ℕ → Finset (Fin n)}
    (hC₀ : ComputableInPolyTime C₀ encUnary (encFinite (Finset (Fin n)))) :
    (statusProbeEnv (I := I) (O := O) (Q := Q) (R := R) C₀).IsPPT party control := by
  let iE := WordInterface.adaptiveExec party control
  have hq := iE.isOraclePPTOn_lowerWith_query (input := encEnvParam)
    (query := fun _ => .inl .status) (limit := EnvParam.replyBound)
    (.const (iE.channel (.inl .status))) (.const []) (by fun_prop)
  refine (hq.map_with (f := fun (e : EnvParam) (w : List Bool) =>
      decide ((Decoder.finite (Finset (Fin n))).decode w = C₀ e.secParam))
    (by realize_ppt)).of_eq fun e => ?_
  simp only [statusProbeEnv, queryStatus, map_eq_pure_bind, bind_assoc, pure_bind, iE]
  congr 1
  funext (C : Finset (Fin n))
  change pure (decide ((Decoder.finite (Finset (Fin n))).decode
      (encFinite (Finset (Fin n)) C) = C₀ e.secParam)) = pure (decide (C = C₀ e.secParam))
  rw [(Decoder.finite (Finset (Fin n))).decode_enc]

private theorem statusPostEnv_isPPT {party : WordPort (Fin n × I) (Option O)}
    {control : WordPort Q R} {C₀ : ℕ → Finset (Fin n)} {Z : AdaptiveEnvironment n I O Q R}
    (hZ : Z.IsPPT party control)
    (hC₀ : ComputableInPolyTime C₀ encUnary (encFinite (Finset (Fin n)))) (target : Bool) :
    (statusPostEnv C₀ target Z).IsPPT party control := by
  let iE := WordInterface.adaptiveExec party control
  have hprobe := (statusProbeEnv_isPPT (party := party) (control := control) hC₀).preprocess
    (ComputableInPolyTime.fst encEnvParam encBool)
  refine (hZ.bind_with (second := fun e b =>
      (fun ok => (b == target) && ok) <$>
        ProbOracleComp.lowerWith iE e.replyBound (statusProbeEnv C₀ e.secParam e.aux))
    (hprobe.map_with (f := fun (p : EnvParam × Bool) (ok : Bool) => (p.2 == target) && ok)
      (by realize_ppt))).of_eq fun e => ?_
  simp only [statusPostEnv, statusProbeEnv, queryStatus, iE]
  change (ProbOracleComp.lowerWith (WordInterface.adaptiveExec party control) e.replyBound
        (Z e.secParam e.aux) >>= fun b =>
      (fun ok => (b == target) && ok) <$>
        ProbOracleComp.lowerWith (WordInterface.adaptiveExec party control) e.replyBound
          (ProbOracleComp.query (spec := adaptiveExecSpec n I O Q R) (.inl .status) >>=
            fun (C : adaptiveExecSpec n I O Q R (.inl .status)) =>
              pure ((fun c : Finset (Fin n) => decide (c = C₀ e.secParam)) C))) =
    ProbOracleComp.lowerWith (WordInterface.adaptiveExec party control) e.replyBound
      (Z e.secParam e.aux >>= fun b =>
        ProbOracleComp.query (spec := adaptiveExecSpec n I O Q R) (.inl .status) >>=
          fun (C : adaptiveExecSpec n I O Q R (.inl .status)) =>
            pure ((b == target) && (fun c : Finset (Fin n) => decide (c = C₀ e.secParam)) C))
  simp only [ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_pure, map_bind, map_pure]

private theorem absorb_statusPostEnv {NQ NR V : Type}
    (A : AdaptiveAdversary n I O NQ NR V Q R) (C₀ : ℕ → Finset (Fin n)) (target : Bool)
    (Z : AdaptiveEnvironment n I O Q R) (κ : ℕ) (z : List Bool) :
    absorbAdaptiveAdversary A (statusPostEnv C₀ target Z) κ z =
      statusPostEnv C₀ target (absorbAdaptiveAdversary A Z) κ z := by
  dsimp only [absorbAdaptiveAdversary, statusPostEnv, queryStatus, Machine.link]
  rw [bind_assoc]
  refine bind_congr fun sA => ?_
  rw [Machine.runFrom_bind, map_bind, bind_map_left]
  refine bind_congr fun ⟨b, sA'⟩ => ?_
  uc_norm [liftAdaptiveAdversary, Machine.liftRight, StateT.run]

private theorem absorb_statusProbeEnv {NQ NR V : Type}
    (A : AdaptiveAdversary n I O NQ NR V Q R) (C₀ : ℕ → Finset (Fin n)) (κ : ℕ) (z : List Bool) :
    absorbAdaptiveAdversary A (statusProbeEnv C₀) κ z =
      ProbOracleComp.sample (A.machine κ).init >>= fun _ => statusProbeEnv C₀ κ z := by
  dsimp only [absorbAdaptiveAdversary, statusProbeEnv, Machine.link]
  refine bind_congr fun sA => ?_
  uc_norm [liftAdaptiveAdversary, Machine.liftRight, StateT.run]

private theorem repliesFitOn_queryStatus_iff {ιI α St : Type} {I' : ιI → Type}
    {m : Machine I' (adaptiveExecSpec n I O Q R)} {iI : WordInterface I'}
    {iE : WordInterface (adaptiveExecSpec n I O Q R)} {b L : ℕ}
    {o : iI.Channel × List Bool → StateT St PMF (List Bool)}
    {k : Finset (Fin n) → ProbOracleComp (adaptiveExecSpec n I O Q R) α}
    {s₀ : m.State} {s : St} :
    RepliesFitOn m iI iE b L o (queryStatus >>= k) s₀ s ↔
      ∀ (C : Finset (Fin n)) s₁ t,
        ((C, s₁), t) ∈ (ProbOracleComp.runWith o
          (ProbOracleComp.lowerWith iI b ((m.handle (.inl .status)).run s₀)) s).support →
        (iE.reply (Sum.inl AdaptivePartyQ.status) C).length ≤ L ∧
          RepliesFitOn m iI iE b L o (k C) s₁ t :=
  repliesFitOn_query_iff (q := Sum.inl AdaptivePartyQ.status)

private theorem replyCapOn_statusProbe {m : ℕ} {ιI : Type} {I' : ιI → Type}
    {iI : WordInterface I'} (party : WordPort (Fin n × I) (Option O)) (control : WordPort Q R)
    (M : ℕ → Finset (Fin m) → Machine I' (adaptiveExecSpec n I O Q R))
    (Cset : Finset (Fin m)) (C₀ : ℕ → Finset (Fin n)) :
    ReplyCapOn M iI (WordInterface.adaptiveExec party control) Cset (statusProbeEnv C₀) := by
  refine ⟨fun _ => Nat.card (Finset (Fin n)), .const _, fun e St o sO s₀ _ => ?_⟩
  dsimp only [statusProbeEnv]
  rw [repliesFitOn_queryStatus_iff]
  intro C s₁ t _
  exact ⟨(length_encFinite_lt C).le, .pure _ s₁ t⟩

private theorem replyCapOn_statusPost {m : ℕ} {ιI : Type} {I' : ιI → Type}
    {iI : WordInterface I'} (party : WordPort (Fin n × I) (Option O)) (control : WordPort Q R)
    (M : ℕ → Finset (Fin m) → Machine I' (adaptiveExecSpec n I O Q R))
    (Cset : Finset (Fin m)) (C₀ : ℕ → Finset (Fin n)) (target : Bool)
    (Z : AdaptiveEnvironment n I O Q R)
    (hcap : ReplyCapOn M iI (WordInterface.adaptiveExec party control) Cset Z) :
    ReplyCapOn M iI (WordInterface.adaptiveExec party control) Cset
      (statusPostEnv C₀ target Z) := by
  obtain ⟨cap, hcapPoly, hfit⟩ := hcap
  refine ⟨fun e => cap e + Nat.card (Finset (Fin n)), by realize_ppt,
    fun e St o sO s₀ hs₀ => ?_⟩
  dsimp only [statusPostEnv]
  refine ((hfit e St o sO s₀ hs₀).mono_cap (Nat.le_add_right _ _)).bind fun b s₁ s' _ => ?_
  rw [repliesFitOn_queryStatus_iff]
  intro C s₂ t _
  exact ⟨(length_encFinite_lt C).le.trans (Nat.le_add_left _ _), .pure _ s₂ t⟩

private theorem adaptiveExecCap_statusProbe (mode : CorruptionMode)
    (party : WordPort (Fin n × I) (Option O)) (net : WordPort N₁ R₁)
    {encV₁ : V₁ ↪ List Bool} (dV₁ : Decoder encV₁) (control : WordPort Q R)
    (X : AdaptiveProtocol n I O N₁ R₁ V₁)
    (A : AdaptiveAdversary n I O N₁ R₁ V₁ Q R) (C₀ : ℕ → Finset (Fin n)) :
    AdaptiveExecCap mode party net dV₁ control X A (statusProbeEnv C₀) := by
  refine ⟨replyCapOn_statusProbe party control _ ∅ C₀,
    ⟨fun _ => Nat.card (Finset (Fin n)), .const _, fun e St o sO s₀ _ => ?_⟩⟩
  rw [absorb_statusProbeEnv, RepliesFitOn.bind_sample_iff]
  intro _ _
  dsimp only [statusProbeEnv]
  rw [repliesFitOn_queryStatus_iff]
  intro C s₁ t _
  exact ⟨(length_encFinite_lt C).le, .pure _ s₁ t⟩

private theorem adaptiveExecCap_statusPost (mode : CorruptionMode)
    (party : WordPort (Fin n × I) (Option O)) (net : WordPort N₁ R₁)
    {encV₁ : V₁ ↪ List Bool} (dV₁ : Decoder encV₁) (control : WordPort Q R)
    (X : AdaptiveProtocol n I O N₁ R₁ V₁)
    (A : AdaptiveAdversary n I O N₁ R₁ V₁ Q R) (C₀ : ℕ → Finset (Fin n)) (target : Bool)
    (Z : AdaptiveEnvironment n I O Q R)
    (hcap : AdaptiveExecCap mode party net dV₁ control X A Z) :
    AdaptiveExecCap mode party net dV₁ control X A (statusPostEnv C₀ target Z) := by
  refine ⟨replyCapOn_statusPost party control _ ∅ C₀ target Z hcap.1, ?_⟩
  have h := replyCapOn_statusPost party (WordPort.adaptiveNet party net dV₁)
    (fun κ _ => adaptiveRouter mode X κ (A.initial κ)) ∅ C₀ target
    (absorbAdaptiveAdversary A Z) hcap.2
  dsimp only [AdaptiveProtocolCap]
  rwa [show absorbAdaptiveAdversary A (statusPostEnv C₀ target Z) =
      statusPostEnv C₀ target (absorbAdaptiveAdversary A Z) from
    funext fun κ => funext fun z => absorb_statusPostEnv A C₀ target Z κ z]

private theorem mem_support_router_init_corrupted {NQ NR V : Type}
    {mode : CorruptionMode} {P : AdaptiveProtocol n I O NQ NR V} {κ : ℕ} {C₀ : Finset (Fin n)}
    {rs : AdaptiveRouterState (P.machine κ).State V n}
    (hrs : rs ∈ (adaptiveRouter mode P κ C₀).init.eval.support) :
    rs.corrupted = C₀ := by
  supp_cases hrs [adaptiveRouter, ProbComp.eval_bind, ProbComp.eval_pure] with ⟨_, _, rfl⟩
  rfl

private theorem router_static_step_corrupted {NQ NR V : Type}
    (P : AdaptiveProtocol n I O NQ NR V) (κ : ℕ) (C₀ : Finset (Fin n))
    (q : AdaptivePartyQ n I ⊕ AdaptiveNetQ n I NQ)
    (s : AdaptiveRouterState (P.machine κ).State V n)
    {y : adaptiveProtocolSpec n I O NQ NR V q × AdaptiveRouterState (P.machine κ).State V n}
    (hy : y ∈ (Machine.closeEval (((adaptiveRouter .static P κ C₀).handle q).run s)).support) :
    y.2.corrupted = s.corrupted := by
  rcases q with (⟨i, u⟩ | _) | (⟨i, u⟩ | i | nq) <;>
    dsimp only [adaptiveRouter, StateT.run] at hy
  · by_cases hi : i ∈ s.corrupted <;> simp only [hi, ↓reduceIte] at hy <;>
      supp_cases hy [Machine.closeEval_bind, Machine.closeEval_pure] <;> rfl
  · supp_cases hy [Machine.closeEval_pure]
    rfl
  · by_cases hi : i ∈ s.corrupted <;> simp only [hi, ↓reduceIte] at hy <;>
      supp_cases hy [Machine.closeEval_bind, Machine.closeEval_pure] <;> rfl
  · by_cases hi : i ∈ s.corrupted <;> simp only [hi, ↓reduceIte] at hy <;>
      supp_cases hy [Machine.closeEval_pure] <;> rfl
  · supp_cases hy [Machine.closeEval_bind, Machine.closeEval_pure]
    rfl

private theorem router_adaptive_step_corrupted_subset {NQ NR V : Type}
    (P : AdaptiveProtocol n I O NQ NR V) (κ : ℕ) (C₀ : Finset (Fin n))
    (q : AdaptivePartyQ n I ⊕ AdaptiveNetQ n I NQ)
    (s : AdaptiveRouterState (P.machine κ).State V n)
    {y : adaptiveProtocolSpec n I O NQ NR V q × AdaptiveRouterState (P.machine κ).State V n}
    (hy : y ∈ (Machine.closeEval (((adaptiveRouter .adaptive P κ C₀).handle q).run s)).support) :
    s.corrupted ⊆ y.2.corrupted := by
  rcases q with (⟨i, x⟩ | _) | nq
  · dsimp only [adaptiveRouter, StateT.run] at hy
    by_cases hi : i ∈ s.corrupted <;> simp only [hi, ↓reduceIte] at hy <;>
      supp_cases hy [Machine.closeEval_bind, Machine.closeEval_pure] <;> exact Finset.Subset.rfl
  · supp_cases hy [adaptiveRouter, StateT.run, Machine.closeEval_pure]
    exact Finset.Subset.rfl
  · have hq := Machine.runFrom_query (adaptiveRouter .adaptive P κ C₀) (.inr nq) s
    exact corrupted_subset_of_mem_support_router P κ C₀ (ProbOracleComp.query nq) s
      (by
        rw [liftAdaptiveNet, Machine.liftRightProgram_query, hq]
        exact hy)

private theorem closeEval_runFrom_statusPost {NQ NR V : Type}
    (mode : CorruptionMode) (P : AdaptiveProtocol n I O NQ NR V) (κ : ℕ)
    (C₀ : ℕ → Finset (Fin n)) (target : Bool)
    (Z : AdaptiveEnvironment n I O (AdaptiveNetQ n I NQ) (AdaptiveNetR O NR V)) (z : List Bool)
    (rs : (adaptiveRouter mode P κ (C₀ κ)).State) :
    PMF.map Prod.fst (Machine.closeEval ((adaptiveRouter mode P κ (C₀ κ)).runFrom
        (statusPostEnv C₀ target Z κ z) rs)) =
      (Machine.closeEval ((adaptiveRouter mode P κ (C₀ κ)).runFrom (Z κ z) rs)).map fun x =>
        (x.1 == target) && decide (x.2.corrupted = C₀ κ) := by
  rw [← Machine.closeEval_map, ← Machine.closeEval_map]
  congr 1
  have hbind := Machine.runFrom_bind (adaptiveRouter mode P κ (C₀ κ)) (Z κ z)
    (fun b => queryStatus >>= fun C =>
      pure ((b == target) && decide (C = C₀ κ))) rs
  change Prod.fst <$> (adaptiveRouter mode P κ (C₀ κ)).runFrom
    (Z κ z >>= fun b => queryStatus >>= fun C =>
      pure ((b == target) && decide (C = C₀ κ))) rs = _
  rw [hbind, map_bind]
  refine (bind_congr fun ⟨b, rs'⟩ => ?_).trans (map_eq_pure_bind _ _).symm
  uc_norm [queryStatus, adaptiveRouter, StateT.run]

private theorem eval_adaptiveExec_statusProbe {NQ NR V : Type}
    (mode : CorruptionMode) (P : AdaptiveProtocol n I O NQ NR V)
    (A : AdaptiveAdversary n I O NQ NR V Q R) (C₀ : ℕ → Finset (Fin n)) (κ : ℕ) (z : List Bool) :
    (adaptiveExec mode P A (statusProbeEnv C₀) κ z).eval =
      PMF.pure (decide (A.initial κ = C₀ κ)) := by
  rw [adaptiveExec_eq_adaptiveExec_dummy, adaptiveExec_dummyAdversary, absorb_statusProbeEnv,
    Machine.eval_run_eq_bind_closeEval]
  refine (PMF.bind_congr_on_support _ _ _ fun rs hrs => ?_).trans (PMF.bind_const _ _)
  have hC := mem_support_router_init_corrupted hrs
  rw [← Machine.closeEval_map]
  uc_norm [statusProbeEnv, queryStatus, adaptiveRouter, StateT.run, hC]
  exact PMF.bind_const _ _

private theorem eval_statusPost_le_static {NQ NR V : Type}
    (Q₀ : AdaptiveProtocol n I O NQ NR V)
    (S : AdaptiveAdversary n I O NQ NR V Q R) (Z : AdaptiveEnvironment n I O Q R)
    (κ : ℕ) (z : List Bool) (target : Bool) :
    (adaptiveExec .adaptive Q₀ S (statusPostEnv S.initial target Z) κ z).eval true ≤
      (adaptiveExec .static Q₀ S Z κ z).eval target := by
  rw [adaptiveExec_eq_adaptiveExec_dummy, adaptiveExec_dummyAdversary,
    adaptiveExec_eq_adaptiveExec_dummy, adaptiveExec_dummyAdversary,
    absorb_statusPostEnv, Machine.eval_run_eq_bind_closeEval, Machine.eval_run_eq_bind_closeEval,
    PMF.bind_apply, PMF.bind_apply]
  refine tsum_le_tsum fun rs => ?_
  by_cases hrs0 : (adaptiveRouter .adaptive Q₀ κ (S.initial κ)).init.eval rs = 0
  · simp [hrs0]
  have hC₀ := mem_support_router_init_corrupted (hrs := hrs0)
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  let M₁ := adaptiveRouter .adaptive Q₀ κ (S.initial κ)
  let M₂ := adaptiveRouter .static Q₀ κ (S.initial κ)
  let prog := absorbAdaptiveAdversary S Z κ z
  rw [show PMF.map Prod.fst (Machine.closeEval (M₁.runFrom
        (statusPostEnv S.initial target (absorbAdaptiveAdversary S Z) κ z) rs)) true =
      Machine.closeEval (M₁.runFrom prog rs >>= fun x =>
        pure ((x.1 == target) && decide (x.2.corrupted = S.initial κ))) true by
      have hc := closeEval_runFrom_statusPost .adaptive Q₀ κ S.initial target
        (absorbAdaptiveAdversary S Z) z rs
      dsimp only [M₁, prog]
      rw [hc, ← Machine.closeEval_map, map_eq_pure_bind],
    show PMF.map Prod.fst (Machine.closeEval (M₂.runFrom prog rs)) target =
      Machine.closeEval (M₂.runFrom prog rs >>= fun x => pure (x.1 == target)) true by
      rw [← map_eq_pure_bind, Machine.closeEval_map, PMF.map_apply, PMF.map_apply]
      exact tsum_congr fun x => by cases target <;> cases x.1 <;> simp]
  refine Machine.closeEval_runFrom_le_intertwine M₁ M₂ (fun _ => True)
    (fun r₁ r₂ => r₁ = r₂ ∧ r₁.corrupted = S.initial κ) (fun r₁ => ¬ r₁.corrupted ⊆ S.initial κ)
    prog (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) _)
    rs rs ⟨rfl, hC₀⟩ _ _ true
    (fun _ _ _ ⟨_, hC⟩ => by simp [hC])
    (fun _ r₁ hT => by
      have hne : r₁.corrupted ≠ S.initial κ := fun h => hT (h ▸ Finset.Subset.rfl)
      simp [hne, Machine.closeEval_pure])
    (fun q s₁ _ _ hT hz hsub => hT ((router_adaptive_step_corrupted_subset Q₀ κ _ q s₁ hz).trans
      hsub))
    fun q r₁ _ _ _ _ ⟨rfl, hC⟩ hcont htrap => ?_
  rcases q with (⟨i, x⟩ | _) | (⟨i, x⟩ | i | nq)
  · by_cases hi : i ∈ r₁.corrupted <;> uc_norm [M₁, M₂, adaptiveRouter, StateT.run, hi, ↓reduceIte]
    · exact hcont none r₁ r₁ ⟨rfl, hC⟩
    · exact Probability.PMF.bind_apply_mono_on_support _ true fun p _ => hcont p.1 _ _ ⟨rfl, hC⟩
  · uc_norm [M₁, M₂, adaptiveRouter, StateT.run]
    exact hcont r₁.corrupted r₁ r₁ ⟨rfl, hC⟩
  · by_cases hi : i ∈ r₁.corrupted <;> uc_norm [M₁, M₂, adaptiveRouter, StateT.run, hi, ↓reduceIte]
    · exact Probability.PMF.bind_apply_mono_on_support _ true fun p _ =>
        hcont (.party p.1) _ _ ⟨rfl, hC⟩
    · exact hcont (.party none) r₁ r₁ ⟨rfl, hC⟩
  · by_cases hi : i ∈ S.initial κ
    · uc_norm [M₁, M₂, adaptiveRouter, StateT.run, hC ▸ hi, ↓reduceIte]
      exact hcont (.corrupt (some (Q₀.corruptionReport κ i r₁))) r₁ r₁ ⟨rfl, hC⟩
    · uc_norm [M₁, M₂, adaptiveRouter, StateT.run, hC ▸ hi, ↓reduceIte]
      exact (htrap _ ⟨Q₀.onCorrupt κ i r₁.inner, insert i r₁.corrupted, r₁.trace⟩
        fun hsub => hi (hsub (Finset.mem_insert_self i r₁.corrupted))).symm ▸ zero_le
  · uc_norm [M₁, M₂, adaptiveRouter, StateT.run]
    exact Probability.PMF.bind_apply_mono_on_support _ true fun p _ =>
      hcont (.net p.1) _ _ ⟨rfl, hC⟩

private theorem eval_statusPost_eq_static {NQ NR V : Type}
    (P : AdaptiveProtocol n I O NQ NR V)
    (A : AdaptiveAdversary n I O NQ NR V Q R) (Z : AdaptiveEnvironment n I O Q R)
    (κ : ℕ) (z : List Bool) (target : Bool) :
    (adaptiveExec .static P A (statusPostEnv A.initial target Z) κ z).eval true =
      (adaptiveExec .static P A Z κ z).eval target := by
  rw [adaptiveExec_eq_adaptiveExec_dummy, adaptiveExec_dummyAdversary,
    adaptiveExec_eq_adaptiveExec_dummy, adaptiveExec_dummyAdversary,
    absorb_statusPostEnv, Machine.eval_run_eq_bind_closeEval, Machine.eval_run_eq_bind_closeEval,
    PMF.bind_apply, PMF.bind_apply]
  refine tsum_congr fun rs => ?_
  by_cases hrs0 : (adaptiveRouter .static P κ (A.initial κ)).init.eval rs = 0
  · simp [hrs0]
  have hC₀ := mem_support_router_init_corrupted (hrs := hrs0)
  congr 1
  let M := adaptiveRouter .static P κ (A.initial κ)
  let prog := absorbAdaptiveAdversary A Z κ z
  rw [closeEval_runFrom_statusPost .static P κ A.initial target (absorbAdaptiveAdversary A Z) z rs,
    PMF.map_apply, PMF.map_apply]
  refine tsum_congr fun x => ?_
  by_cases hx : Machine.closeEval (M.runFrom prog rs) x = 0
  · dsimp only [M, prog] at hx ⊢
    simp [hx]
  · have hC : x.2.corrupted = A.initial κ :=
      Machine.mem_support_closeEval_runFrom_invariant M (fun _ => True)
        (fun r₁ r₂ => r₁.corrupted = A.initial κ → r₂.corrupted = A.initial κ)
        (fun _ h => h) (fun h₁ h₂ h => h₂ (h₁ h)) prog
        (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) _) rs hx
        (fun q s' _ _ hy hC => (router_static_step_corrupted P κ (A.initial κ) q s' hy).trans hC)
        hC₀
    dsimp only [M, prog] at hx ⊢
    cases target <;> cases x.1 <;> simp [hC]

private theorem sampled_toReal_sub_le_statusPost
    (X : AdaptiveProtocol n I O N₁ R₁ V₁) (F : AdaptiveProtocol n I O N₂ R₂ V₂)
    (A : AdaptiveAdversary n I O N₁ R₁ V₁ Q R) (S : AdaptiveAdversary n I O N₂ R₂ V₂ Q R)
    (Z : AdaptiveEnvironment n I O Q R) (draw : Sampler) (κ : ℕ)
    (hinit : S.initial κ = A.initial κ) (target : Bool) :
    ((sampled (adaptiveExec .static X A Z) draw κ) target).toReal -
        ((sampled (adaptiveExec .static F S.clampStatic Z) draw κ) target).toReal ≤
      (Game.advantage
        (sampled (adaptiveExec .adaptive X A.clampStatic (statusPostEnv A.initial target Z)) draw κ)
        (sampled (adaptiveExec .adaptive F S
          (statusPostEnv A.initial target Z)) draw κ) : ℝ) := by
  have hreal : sampled (adaptiveExec .adaptive X A.clampStatic
        (statusPostEnv A.initial target Z)) draw κ true =
      sampled (adaptiveExec .static X A Z) draw κ target := by
    simp only [sampled, PMF.bind_apply]
    refine tsum_congr fun z => congrArg _ ?_
    rw [← adaptiveExec_static_eq_adaptive_clampStatic, eval_statusPost_eq_static]
  have hideal : sampled (adaptiveExec .adaptive F S
        (statusPostEnv A.initial target Z)) draw κ true ≤
      sampled (adaptiveExec .static F S.clampStatic Z) draw κ target := by
    simp only [sampled, PMF.bind_apply]
    refine tsum_le_tsum fun z => mul_le_mul_of_nonneg_left ?_ zero_le
    rw [adaptiveExec_static_clampStatic]
    have hcongr : statusPostEnv A.initial target Z κ z = statusPostEnv S.initial target Z κ z := by
      dsimp only [statusPostEnv]
      rw [hinit]
    simpa only [adaptiveExec, hcongr] using eval_statusPost_le_static F S Z κ z target
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability, hreal]
  linarith [le_abs_self (((sampled (adaptiveExec .static X A Z) draw κ) target).toReal -
      ((sampled (adaptiveExec .adaptive F S (statusPostEnv A.initial target Z))
        draw κ) true).toReal),
    ENNReal.toReal_mono (PMF.apply_ne_top _ _) hideal]

/-- Concrete factor-1 sampled distinguishing-advantage bound for `clampStatic`: for any protocols
`X, F`, adversaries `A, S`, environment `Z`, auxiliary-input sampler `draw`, and security parameter
`κ`, the `.static` sampled advantage of `(X, A)` vs `(F, S.clampStatic)` is bounded by the maximum
of three `.adaptive` sampled advantages against `(X, A.clampStatic)` and `(F, S)` using
`statusPostEnv` (`true`/`false`) and `statusProbeEnv`. -/
theorem sampled_advantage_static_clampStatic_le
    (X : AdaptiveProtocol n I O N₁ R₁ V₁) (F : AdaptiveProtocol n I O N₂ R₂ V₂)
    (A : AdaptiveAdversary n I O N₁ R₁ V₁ Q R) (S : AdaptiveAdversary n I O N₂ R₂ V₂ Q R)
    (Z : AdaptiveEnvironment n I O Q R) (draw : Sampler) (κ : ℕ) :
    Game.advantage (sampled (adaptiveExec .static X A Z) draw κ)
        (sampled (adaptiveExec .static F S.clampStatic Z) draw κ) ≤
      max (max
        (Game.advantage
          (sampled (adaptiveExec .adaptive X A.clampStatic
            (statusPostEnv A.initial true Z)) draw κ)
          (sampled (adaptiveExec .adaptive F S (statusPostEnv A.initial true Z)) draw κ))
        (Game.advantage
          (sampled (adaptiveExec .adaptive X A.clampStatic
            (statusPostEnv A.initial false Z)) draw κ)
          (sampled (adaptiveExec .adaptive F S (statusPostEnv A.initial false Z)) draw κ)))
        (Game.advantage
          (sampled (adaptiveExec .adaptive X A.clampStatic (statusProbeEnv A.initial)) draw κ)
          (sampled (adaptiveExec .adaptive F S (statusProbeEnv A.initial)) draw κ)) := by
  by_cases hinit : S.initial κ = A.initial κ
  · refine le_trans ?_ (le_max_left _ _)
    rw [← NNReal.coe_le_coe, Game.coe_advantage, Game.coe_succProbability,
      Game.coe_succProbability, NNReal.coe_max, abs_sub_le_iff]
    refine ⟨(sampled_toReal_sub_le_statusPost X F A S Z draw κ hinit true).trans (le_max_left _ _),
      ?_⟩
    have hf := sampled_toReal_sub_le_statusPost X F A S Z draw κ hinit false
    linarith [le_max_right
        (Game.advantage
          (sampled (adaptiveExec .adaptive X A.clampStatic (statusPostEnv A.initial true Z)) draw κ)
          (sampled (adaptiveExec .adaptive F S (statusPostEnv A.initial true Z)) draw κ) : ℝ)
        (Game.advantage
          (sampled (adaptiveExec .adaptive X A.clampStatic
            (statusPostEnv A.initial false Z)) draw κ)
          (sampled (adaptiveExec .adaptive F S (statusPostEnv A.initial false Z)) draw κ) : ℝ),
      Probability.PMF.toReal_true_add_toReal_false (sampled (adaptiveExec .static X A Z) draw κ),
      Probability.PMF.toReal_true_add_toReal_false
        (sampled (adaptiveExec .static F S.clampStatic Z) draw κ)]
  · refine le_trans (Game.advantage_le_one _ _) (le_trans ?_ (le_max_right _ _))
    have hL : sampled (adaptiveExec .adaptive X A.clampStatic (statusProbeEnv A.initial)) draw κ =
        PMF.pure true := by
      simp [sampled, eval_adaptiveExec_statusProbe, AdaptiveAdversary.clampStatic, PMF.bind_const]
    have hR : sampled (adaptiveExec .adaptive F S (statusProbeEnv A.initial)) draw κ =
        PMF.pure false := by
      simp [sampled, eval_adaptiveExec_statusProbe, hinit, PMF.bind_const]
    rw [hL, hR, Game.advantage_pure_true_left, Game.failProbability_eq,
      Game.succProbability_pure_false, tsub_zero]

end StatusEnvs

/-! ### 2. Execution-capped static-from-adaptive witness and emulation theorems -/

section StaticFromAdaptive

variable {n : ℕ} {I O N₁ R₁ V₁ N₂ R₂ V₂ Q R : Type}
  {party : WordPort (Fin n × I) (Option O)} {control : WordPort Q R}
  {realNet : WordPort N₁ R₁} {encV₁ : V₁ ↪ List Bool} {dV₁ : Decoder encV₁}
  {idealNet : WordPort N₂ R₂} {encV₂ : V₂ ↪ List Bool} {dV₂ : Decoder encV₂}
  {X : AdaptiveProtocol n I O N₁ R₁ V₁} {F : AdaptiveProtocol n I O N₂ R₂ V₂}
  {A : AdaptiveAdversary n I O N₁ R₁ V₁ Q R} {S : AdaptiveAdversary n I O N₂ R₂ V₂ Q R}

private theorem close_static_clampStatic_of_adaptive_witness
    {t : AdaptiveProfile n I O N₂ R₂ V₂ Q R}
    (hAinit : ComputableInPolyTime A.initial encUnary (encFinite (Finset (Fin n))))
    (w : AdaptiveWitness .adaptive party control
      (AdaptiveProfile.execCut .adaptive party realNet dV₁ control X) t X F A.clampStatic S)
    {Z : AdaptiveEnvironment n I O Q R}
    (hz : (AdaptiveProfile.execCut .static party realNet dV₁ control X).Tests party control A Z) :
    Close (adaptiveExec .static X A Z) (adaptiveExec .static F S.clampStatic Z) := by
  obtain ⟨hZ, hcapA, hcapX⟩ := hz
  have hcapClamp : AdaptiveExecCap .adaptive party realNet dV₁ control X A.clampStatic Z :=
    ⟨adaptiveAdversaryCap_clampStatic party realNet dV₁ control A Z hcapA,
      adaptiveProtocolCap_adaptive_clampStatic_of_static party realNet dV₁ X A Z hcapX⟩
  have hT := w.close (statusPostEnv A.initial true Z)
    ⟨statusPostEnv_isPPT hZ hAinit true,
      adaptiveExecCap_statusPost .adaptive party realNet dV₁ control X A.clampStatic
        A.initial true Z hcapClamp⟩
  have hF := w.close (statusPostEnv A.initial false Z)
    ⟨statusPostEnv_isPPT hZ hAinit false,
      adaptiveExecCap_statusPost .adaptive party realNet dV₁ control X A.clampStatic
        A.initial false Z hcapClamp⟩
  have hP := w.close (statusProbeEnv A.initial)
    ⟨statusProbeEnv_isPPT hAinit,
      adaptiveExecCap_statusProbe .adaptive party realNet dV₁ control X A.clampStatic A.initial⟩
  intro draw hdraw
  refine negligible_of_le (((hT draw hdraw).add (hF draw hdraw)).add (hP draw hdraw)) fun κ => ?_
  refine (sampled_advantage_static_clampStatic_le X F A S Z draw κ).trans ?_
  exact max_le (max_le (le_trans (le_add_right le_rfl) (le_add_right le_rfl))
    (le_trans (le_add_left le_rfl) (le_add_right le_rfl))) (le_add_left le_rfl)

/-- Lift a designated `.adaptive` `execCut` witness for `A.clampStatic` and `S` to a matched
`.static` `execCut` witness for `A` and `S.clampStatic`, given ideal-side `AdaptiveProtocolCap
.static` for `S.clampStatic` on every admitted `.static` test. -/
theorem AdaptiveWitness.static_of_adaptive_of_protocolCap
    (hAinit : ComputableInPolyTime A.initial encUnary (encFinite (Finset (Fin n))))
    (w : AdaptiveWitness .adaptive party control
      (AdaptiveProfile.execCut .adaptive party realNet dV₁ control X)
      (AdaptiveProfile.execCut .adaptive party idealNet dV₂ control F) X F A.clampStatic S)
    (hcapF : ∀ Z,
      (AdaptiveProfile.execCut .static party realNet dV₁ control X).Tests party control A Z →
      AdaptiveProtocolCap .static party idealNet dV₂ F S.clampStatic Z) :
    AdaptiveWitness .static party control
      (AdaptiveProfile.execCut .static party realNet dV₁ control X)
      (AdaptiveProfile.execCut .static party idealNet dV₂ control F) X F A S.clampStatic :=
  ⟨⟨w.eligible.1.clampStatic w.eligible.2, w.eligible.2⟩,
    fun Z hz =>
      let ⟨hZ, hcapA, hcapX⟩ := hz
      let ⟨_, hcapS, _⟩ := w.carry Z ⟨hZ,
        adaptiveAdversaryCap_clampStatic party realNet dV₁ control A Z hcapA,
        adaptiveProtocolCap_adaptive_clampStatic_of_static party realNet dV₁ X A Z hcapX⟩
      ⟨hZ, adaptiveAdversaryCap_clampStatic party idealNet dV₂ control S Z hcapS,
        hcapF Z ⟨hZ, hcapA, hcapX⟩⟩,
    fun _ hz => close_static_clampStatic_of_adaptive_witness hAinit w hz⟩

/-- Unconditional designated `.adaptive` → `.static` witness lift for arbitrary `X` and `F`
(including `.nonErasing` or non-reply-bounded `F`): preserves simulator strict PPT, computable
initial schedule, `AdaptiveAdversaryCap`, and `Close`, without requiring ideal-side
`AdaptiveProtocolCap .static`. -/
theorem AdaptiveWitness.static_of_adaptive_to_adversaryCap
    (hAinit : ComputableInPolyTime A.initial encUnary (encFinite (Finset (Fin n))))
    (w : AdaptiveWitness .adaptive party control
      (AdaptiveProfile.execCut .adaptive party realNet dV₁ control X)
      (AdaptiveProfile.execCut .adaptive party idealNet dV₂ control F) X F A.clampStatic S) :
    AdaptiveWitness .static party control
      (AdaptiveProfile.execCut .static party realNet dV₁ control X)
      { (AdaptiveProfile.all (WordPort.adaptiveNet party idealNet dV₂)).withAdversaryCap
          party control with
        adversary := fun S' =>
          ComputableInPolyTime S'.initial encUnary (encFinite (Finset (Fin n))) }
      X F A S.clampStatic :=
  ⟨⟨w.eligible.1.clampStatic w.eligible.2, w.eligible.2⟩,
    fun Z hz =>
      let ⟨hZ, hcapA, hcapX⟩ := hz
      let ⟨_, hcapS, _⟩ := w.carry Z ⟨hZ,
        adaptiveAdversaryCap_clampStatic party realNet dV₁ control A Z hcapA,
        adaptiveProtocolCap_adaptive_clampStatic_of_static party realNet dV₁ X A Z hcapX⟩
      ⟨hZ, trivial,
        adaptiveAdversaryCap_clampStatic party idealNet dV₂ control S Z hcapS⟩,
    fun _ hz => close_static_clampStatic_of_adaptive_witness hAinit w hz⟩

/-- Designated matched `execCut` `.adaptive` → `.static` witness lift when the ideal protocol `F`
is `.erasing` and `IsReachableReplyBounded` (automatically discharging ideal-side
`AdaptiveProtocolCap .static`). -/
theorem AdaptiveWitness.static_of_adaptive_of_erasing
    (hAinit : ComputableInPolyTime A.initial encUnary (encFinite (Finset (Fin n))))
    (hFE : F.memory = .erasing) (hFR : F.IsReachableReplyBounded party idealNet encV₂)
    (w : AdaptiveWitness .adaptive party control
      (AdaptiveProfile.execCut .adaptive party realNet dV₁ control X)
      (AdaptiveProfile.execCut .adaptive party idealNet dV₂ control F) X F A.clampStatic S) :
    AdaptiveWitness .static party control
      (AdaptiveProfile.execCut .static party realNet dV₁ control X)
      (AdaptiveProfile.execCut .static party idealNet dV₂ control F) X F A S.clampStatic :=
  w.static_of_adaptive_of_protocolCap hAinit fun _ _ =>
    hFR.replyCapOn_router dV₂ hFE .static S.initial _

/-- Designated matched `execCut` `.adaptive` → `.static` witness lift when the simulator `S`
satisfies `S.NoNewCorrupt` (working for arbitrary `F`, including `.nonErasing` or non-reply-bounded
`F`). -/
theorem AdaptiveWitness.static_of_adaptive_of_noNewCorrupt
    (hAinit : ComputableInPolyTime A.initial encUnary (encFinite (Finset (Fin n))))
    (hno : S.NoNewCorrupt)
    (w : AdaptiveWitness .adaptive party control
      (AdaptiveProfile.execCut .adaptive party realNet dV₁ control X)
      (AdaptiveProfile.execCut .adaptive party idealNet dV₂ control F) X F A.clampStatic S) :
    AdaptiveWitness .static party control
      (AdaptiveProfile.execCut .static party realNet dV₁ control X)
      (AdaptiveProfile.execCut .static party idealNet dV₂ control F) X F A S.clampStatic :=
  w.static_of_adaptive_of_protocolCap hAinit fun Z hz =>
    let ⟨hZ, hcapA, hcapX⟩ := hz
    let ⟨_, _, hcapF⟩ := w.carry Z ⟨hZ,
      adaptiveAdversaryCap_clampStatic party realNet dV₁ control A Z hcapA,
      adaptiveProtocolCap_adaptive_clampStatic_of_static party realNet dV₁ X A Z hcapX⟩
    adaptiveProtocolCap_static_of_adaptive_of_noNewCorrupt party idealNet dV₂ F S hno Z hcapF

/-- Execution-capped asymptotic static-from-adaptive emulation under matched
`AdaptiveProfile.execCut` profiles: for arbitrary real `X` and `.erasing`,
`IsReachableReplyBounded` ideal `F`, `.adaptive` emulation implies `.static` emulation inside the
snapshot router. -/
theorem adaptiveEmulatesOn_static_execCut_of_adaptive
    (hFE : F.memory = .erasing) (hFR : F.IsReachableReplyBounded party idealNet encV₂)
    (h : AdaptiveEmulatesOn .adaptive party control
      (AdaptiveProfile.execCut .adaptive party realNet dV₁ control X)
      (AdaptiveProfile.execCut .adaptive party idealNet dV₂ control F) X F) :
    AdaptiveEmulatesOn .static party control
      (AdaptiveProfile.execCut .static party realNet dV₁ control X)
      (AdaptiveProfile.execCut .static party idealNet dV₂ control F) X F := fun A ⟨hA, hAinit⟩ =>
  let ⟨S, w⟩ := h A.clampStatic ⟨hA.clampStatic hAinit, hAinit⟩
  ⟨S.clampStatic, w.static_of_adaptive_of_erasing hAinit hFE hFR⟩

/-- Execution-capped asymptotic static-from-adaptive emulation under `AdaptiveProfile.steadyExecCut`
on the real endpoint and `AdaptiveProfile.execCut` on the ideal endpoint, preserving steadiness via
`AdaptiveAdversary.IsSteady.clampStatic`. -/
theorem adaptiveEmulatesOn_static_steadyExecCut_of_adaptive
    (hFE : F.memory = .erasing) (hFR : F.IsReachableReplyBounded party idealNet encV₂)
    (h : AdaptiveEmulatesOn .adaptive party control
      (AdaptiveProfile.steadyExecCut .adaptive party realNet dV₁ control X)
      (AdaptiveProfile.execCut .adaptive party idealNet dV₂ control F) X F) :
    AdaptiveEmulatesOn .static party control
      (AdaptiveProfile.steadyExecCut .static party realNet dV₁ control X)
      (AdaptiveProfile.execCut .static party idealNet dV₂ control F) X F := by
  intro A ⟨hA, hAinit, hAsteady⟩
  obtain ⟨S, w⟩ := h A.clampStatic ⟨hA.clampStatic hAinit, hAinit, hAsteady.clampStatic hAinit⟩
  have w' : AdaptiveWitness .adaptive party control
      (AdaptiveProfile.execCut .adaptive party realNet dV₁ control X)
      (AdaptiveProfile.execCut .adaptive party idealNet dV₂ control F) X F A.clampStatic S :=
    w.mono id (fun _ hz => hz) (fun _ _ ht => ht)
  exact ⟨S.clampStatic,
    (w'.static_of_adaptive_of_erasing hAinit hFE hFR).mono id (fun _ hz => hz) (fun _ _ ht => ht)⟩

/-- Unconditional execution-capped static-from-adaptive emulation for arbitrary `X` and `F`
(dropping only ideal-side `AdaptiveProtocolCap .static`, which can fail for non-reply-bounded `F`
under `clampStatic`). -/
theorem adaptiveEmulatesOn_static_execCut_to_adversaryCap
    (h : AdaptiveEmulatesOn .adaptive party control
      (AdaptiveProfile.execCut .adaptive party realNet dV₁ control X)
      (AdaptiveProfile.execCut .adaptive party idealNet dV₂ control F) X F) :
    AdaptiveEmulatesOn .static party control
      (AdaptiveProfile.execCut .static party realNet dV₁ control X)
      { (AdaptiveProfile.all (WordPort.adaptiveNet party idealNet dV₂)).withAdversaryCap
          party control with
        adversary := fun S' =>
          ComputableInPolyTime S'.initial encUnary (encFinite (Finset (Fin n))) }
      X F := fun A ⟨hA, hAinit⟩ =>
  let ⟨S, w⟩ := h A.clampStatic ⟨hA.clampStatic hAinit, hAinit⟩
  ⟨S.clampStatic, w.static_of_adaptive_to_adversaryCap hAinit⟩

/-- Execution-bounded computational static-from-adaptive UC emulation (`AdaptiveBoundedEmulation`):
for arbitrary strict-PPT `X` and `.erasing`, `IsReachableReplyBounded`, strict-PPT `F`,
`AdaptiveBoundedEmulation .adaptive` implies `AdaptiveBoundedEmulation .static` preserving
`routing`, `real`, `ideal`, and closed `IsPPT` execution on both endpoints. -/
theorem AdaptiveBoundedEmulation.static_of_adaptive
    (hFE : F.memory = .erasing) (hFR : F.IsReachableReplyBounded party idealNet encV₂)
    (h : AdaptiveBoundedEmulation .adaptive party control realNet dV₁ idealNet dV₂ X F) :
    AdaptiveBoundedEmulation .static party control realNet dV₁ idealNet dV₂ X F :=
  ⟨h.routing, h.real, h.ideal, adaptiveEmulatesOn_static_execCut_of_adaptive hFE hFR h.emulates⟩

end StaticFromAdaptive

end Cslib.Crypto.Protocols.UC.Computational
