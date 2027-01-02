/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedOneOfNOT.Extractor
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.UntilBad.Flag
import CslibFrontier.Probability.PMF.DensityBounds
import CslibFrontier.Probability.PMF.UniformIndex
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Probability.Product.Resample
import CslibFrontier.Probability.Uniform

/-!
# Core Fixed-Challenge BF-ROM Reduction for Salted 1-out-of-n OT

Internal reduction machinery connecting a single unfixed challenge `(a, x, r)` to the
query-tracing Square-DH extractor `oneOfNOTToSqDH` via `O.toPMF_bind_bind_extend` and
`OracleComp.identicalUntilBad_traceHandler`. Used by
`CslibFrontier.Crypto.Models.AIROM.SaltedOneOfNOT.Security`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedOneOfNOT.qPoint`, `Cslib.Crypto.AIROM.SaltedOneOfNOT.NonChoice`:
  branch-indexed query point and non-choice index subtype.

## Main results

* `Cslib.Crypto.AIROM.SaltedOneOfNOT.bfrom_unfixed_sel_rand_le`: unfixed-challenge real-vs-ideal
  bound in terms of `extractSqDHAt`.
-/

namespace Cslib.Crypto.AIROM.SaltedOneOfNOT

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-- Challenge query point `(a, x smul g, u, i, oneOfNOTSenderKey g x u i)`. -/
@[expose] public def qPoint {Salt G : Type} {q n : ℕ} [AddCommGroup G] [Module (ZMod q) G]
    (g : G) (a : Salt) (x : ZMod q) (u : G) (i : Fin n) : SaltedOneOfNOTDomain Salt G n :=
  (a, x • g, u, i, oneOfNOTSenderKey g x u i)

/-- Subtype of unchosen branch indices `i != c`. -/
public abbrev NonChoice (n : ℕ) (c : Fin n) : Type := { i : Fin n // i ≠ c }

section TraceHelpers

variable {Salt G State Req : Type} {q n mLen : ℕ}

private theorem eval_run_trace {α : Type}
    (H : SaltedOneOfNOTDomain Salt G n → BitString mLen)
    (p : ProbOracleComp (fun _ : SaltedOneOfNOTDomain Salt G n => BitString mLen) α)
    (init : List (SaltedOneOfNOTDomain Salt G n)) :
    ProbComp.eval
        (((ProbOracleComp.simulateState (otTrace Salt G n mLen) p).run init).run
          fun d => pure (H d)) =
      ProbOracleComp.runWith
        (OracleComp.traceHandler (fun d => PMF.pure (H d)) (fun d _ => [d])) p init := by
  rw [← ProbOracleComp.interpret_pure_eq_eval_run,
    ProbOracleComp.interpret_simulateState_traceHandler]
  simp only [ProbOracleComp.query, OracleComp.interpret_query]

private theorem eval_run_bind_sum (K : SaltedOneOfNOTDomain Salt G n → BitString mLen)
    (p : ProbOracleComp (fun _ : SaltedOneOfNOTDomain Salt G n => BitString mLen)
      ((Req × State) ⊕ Bool)) :
    (ProbComp.eval (p.run fun d => pure (K d))).bind (fun r' => ProbComp.eval
      ((match r' with | Sum.inr b => pure b | Sum.inl _ => pure false :
        ProbOracleComp _ Bool).run fun d => pure (K d))) =
    (ProbComp.eval (p.run fun d => pure (K d))).map (Sum.elim (fun _ => false) id) :=
  (congrArg _ (funext fun r' => by cases r' <;> simp [run_pure])).trans
    (PMF.bind_pure_comp ..).symm

private theorem uniformOracle_update {ι α : Type} [Fintype ι] [DecidableEq ι]
    [Fintype α] [Nonempty α] (j : ι) {β : Type} (F : (ι → α) → PMF β) :
    ((uniformOracle ι α).bind fun f =>
      (PMF.uniformOfFintype α).bind fun y => F (Function.update f j y)) =
    (uniformOracle ι α).bind F := by
  have hp := Probability.PMF.pi_bind_update_coord
    (fun _ : ι => PMF.uniformOfFintype α) j fun _ => PMF.uniformOfFintype α
  have hup : Function.update (fun _ : ι => PMF.uniformOfFintype α) j
      ((PMF.uniformOfFintype α).bind fun _ => PMF.uniformOfFintype α) =
      fun _ : ι => PMF.uniformOfFintype α :=
    Function.update_eq_self_iff.mpr (PMF.bind_const _ _)
  have heq : ((uniformOracle ι α).bind fun f =>
      (PMF.uniformOfFintype α).map fun y => Function.update f j y) = uniformOracle ι α := by
    simp only [uniformOracle, ← Probability.PMF.pi_uniformOfFintype]
    exact hp.trans (congrArg PMF.pi hup)
  simpa only [PMF.bind_bind, PMF.bind_map, Function.comp_def] using
    congrArg (fun μ => μ.bind F) heq

private theorem bind_oneOfNOTRandAllPads_step (c : Fin n) (padC : BitString mLen)
    (H : SaltedOneOfNOTDomain Salt G n → BitString mLen) {β : Type} :
    ∀ (k : ℕ) (hk : k ≤ n) (cont : (Fin n → BitString mLen) → PMF β),
      ((ProbComp.eval ((oneOfNOTRandAllPads (Salt := Salt) (G := G) (mLen := mLen) k hk).run
        fun d => pure (H d))).bind fun pads => cont (Function.update pads c padC)) =
      (uniformOracle (NonChoice n c) (BitString mLen)).bind fun f =>
        cont fun i => if i = c then padC
          else if h : i.val < k ∧ i ≠ c then f ⟨i, h.2⟩ else fun _ => false
  | 0, _, cont => by
    simp only [oneOfNOTRandAllPads, run_pure, ProbComp.eval_pure, PMF.pure_bind,
      Nat.not_lt_zero, false_and, ↓reduceDIte, PMF.bind_const]
    refine congrArg cont (funext fun i => ?_)
    by_cases hi : i = c <;> simp [Function.update, hi]
  | k + 1, hk, cont => by
    simp only [oneOfNOTRandAllPads, run_bind, run_sample, run_pure,
      ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    by_cases hck : (⟨k, hk⟩ : Fin n) = c
    · have hidem (pads : Fin n → BitString mLen) (pad : BitString mLen) :
          Function.update (Function.update pads ⟨k, hk⟩ pad) c padC =
            Function.update pads c padC := by
        rw [hck, Function.update_idem]
      simp_rw [hidem, PMF.bind_const]
      rw [bind_oneOfNOTRandAllPads_step c padC H k (Nat.le_of_succ_le hk) cont]
      refine congrArg (PMF.bind _) (funext fun f => congrArg cont (funext fun i => ?_))
      by_cases hic : i = c
      · simp [hic]
      · have hne : i.val ≠ k := fun h => hic (hck ▸ Fin.ext h)
        have hiff : i.val < k + 1 ↔ i.val < k := by omega
        simp [hic, hiff]
    · have hcomm (pads : Fin n → BitString mLen) (pad : BitString mLen) :
          Function.update (Function.update pads ⟨k, hk⟩ pad) c padC =
            Function.update (Function.update pads c padC) ⟨k, hk⟩ pad :=
        Function.update_comm hck pad padC pads
      simp_rw [hcomm]
      rw [PMF.bind_comm]
      have hstep (pad : BitString mLen) :=
        bind_oneOfNOTRandAllPads_step c padC H k (Nat.le_of_succ_le hk)
          fun pads => cont (Function.update pads ⟨k, hk⟩ pad)
      simp_rw [hstep]
      rw [PMF.bind_comm]
      let j : NonChoice n c := ⟨⟨k, hk⟩, hck⟩
      refine (congrArg (PMF.bind _) (funext fun f => congrArg (PMF.bind _) (funext fun y =>
        congrArg cont (funext fun i => ?_)))).trans
        (uniformOracle_update j fun f => cont fun i => if i = c then padC
          else if h : i.val < k + 1 ∧ i ≠ c then f ⟨i, h.2⟩ else fun _ => false)
      by_cases hi : i = ⟨k, hk⟩
      · subst hi
        simp [j, hck]
      · have hne : i.val ≠ k := fun h => hi (Fin.ext h)
        have hiff : i.val < k + 1 ↔ i.val < k := by omega
        by_cases hic : i = c
        · subst hic
          simp [Function.update_of_ne (Ne.symm hck)]
        · have hjne : (⟨i, hic⟩ : NonChoice n c) ≠ j := fun h => hi (congrArg Subtype.val h)
          by_cases hlt : i.val < k <;>
            simp [Function.update_of_ne hi, Function.update_of_ne hjne, hic, hiff, hlt]

private theorem bind_oneOfNOTRandAllPads_update (c : Fin n) (padC : BitString mLen)
    (H : SaltedOneOfNOTDomain Salt G n → BitString mLen) {β : Type}
    (cont : (Fin n → BitString mLen) → PMF β) :
    ((ProbComp.eval ((oneOfNOTRandAllPads (Salt := Salt) (G := G) (mLen := mLen) n le_rfl).run
      fun d => pure (H d))).bind fun pads => cont (Function.update pads c padC)) =
    (uniformOracle (NonChoice n c) (BitString mLen)).bind fun f =>
      cont fun i => if h : i ≠ c then f ⟨i, h⟩ else padC := by
  rw [bind_oneOfNOTRandAllPads_step c padC H n le_rfl cont]
  refine congrArg (PMF.bind _) (funext fun f => congrArg cont (funext fun i => ?_))
  by_cases hi : i = c
  · simp [hi]
  · simp [hi, i.isLt]

end TraceHelpers

section Helpers

variable {Salt G State Req : Type} {q n mLen : ℕ}
  [AddCommGroup G] [Module (ZMod q) G]

private def qEmbed (g : G) (a : Salt) (x : ZMod q) (c : Fin n) (u : G) :
    NonChoice n c → SaltedOneOfNOTDomain Salt G n :=
  fun i => qPoint g a x u i.val

private theorem qEmbed_injective (g : G) (a : Salt) (x : ZMod q) (c : Fin n) (u : G) :
    Function.Injective (qEmbed g a x c u) := by
  intro ⟨i₁, _⟩ ⟨i₂, _⟩ h
  simp only [qEmbed, qPoint, Prod.mk.injEq] at h
  rcases h with ⟨_, _, _, hi, _⟩
  exact Subtype.ext hi

private theorem bind_oneOfNOTSamplePads (g : G) (a : Salt) (x : ZMod q) (c : Fin n) (u : G)
    (H : SaltedOneOfNOTDomain Salt G n → BitString mLen) {β : Type} :
    ∀ (k : ℕ) (hk : k ≤ n) (cont : (Fin n → BitString mLen) → PMF β),
      ((ProbComp.eval ((oneOfNOTSamplePads g a x c u k hk).run fun d => pure (H d))).bind cont) =
      (uniformOracle (NonChoice n c) (BitString mLen)).bind fun f =>
        cont fun i => if i.val < k then
            (if h : i ≠ c then f ⟨i, h⟩ else H (qPoint g a x u c))
          else (fun _ => false)
  | 0, _, cont => by simp [oneOfNOTSamplePads, run_pure, PMF.bind_const]
  | k + 1, hk, cont => by
    simp only [oneOfNOTSamplePads, run_bind, ProbComp.eval_bind, PMF.bind_bind]
    rw [bind_oneOfNOTSamplePads g a x c u H k (Nat.le_of_succ_le hk)]
    by_cases hck : (⟨k, hk⟩ : Fin n) = c
    · simp only [ite_eq_left hck, run_bind, run_query, run_pure, ProbComp.eval_bind,
        ProbComp.eval_pure, PMF.pure_bind]
      refine congrArg (PMF.bind _) (funext fun f => congrArg cont (funext fun i => ?_))
      by_cases hi : i = ⟨k, hk⟩
      · subst hi
        simp [hck, qPoint]
      · have hne : i.val ≠ k := fun h => hi (Fin.ext h)
        have hiff : i.val < k + 1 ↔ i.val < k := by omega
        simp [Function.update_of_ne hi, hiff]
    · simp only [ite_eq_right hck, run_bind, run_sample, run_pure, ProbComp.eval_bind,
        ProbComp.eval_uniform, ProbComp.eval_pure, PMF.pure_bind, PMF.bind_bind]
      let j : NonChoice n c := ⟨⟨k, hk⟩, hck⟩
      refine (congrArg (PMF.bind _) (funext fun f => congrArg (PMF.bind _) (funext fun y =>
        congrArg cont (funext fun i => ?_)))).trans
        (uniformOracle_update j fun f => cont fun i => if i.val < k + 1 then
            (if h : i ≠ c then f ⟨i, h⟩ else H (qPoint g a x u c))
          else (fun _ => false))
      by_cases hi : i = ⟨k, hk⟩
      · subst hi
        simp [j, hck]
      · have hne : i.val ≠ k := fun h => hi (Fin.ext h)
        have hiff : i.val < k + 1 ↔ i.val < k := by omega
        by_cases hic : i ≠ c
        · have hjne : (⟨i, hic⟩ : NonChoice n c) ≠ j := fun h => hi (congrArg Subtype.val h)
          simp [Function.update_of_ne hi, Function.update_of_ne hjne, hic, hiff]
        · have hic' : i = c := not_not.mp hic
          subst hic'
          simp [Function.update_of_ne (Ne.symm hck), Nat.le_iff_lt_or_eq,
            (Fin.val_ne_of_ne hck).symm]

private noncomputable def coreLoop (c : Fin n) (sel : Req → Fin n → BitString mLen)
    (a : Salt) (pk : G) (r : ZMod q) (padC : BitString mLen)
    (f : NonChoice n c → BitString mLen)
    (B : SaltedOneOfNOTOnline Salt G State Req q n mLen) :
    ProbOracleComp (fun _ : SaltedOneOfNOTDomain Salt G n => BitString mLen)
      ((Req × State) ⊕ Bool) := do
  match ← B ⟨a, pk, r, none⟩ with
  | Sum.inr b => pure (Sum.inr b)
  | Sum.inl (req, st) =>
    let ct : Fin n → BitString mLen := fun i =>
      if h : i ≠ c then sel req i + f ⟨i, h⟩ else sel req c + padC
    B ⟨a, pk, r, some (st, ct)⟩

private theorem unif_bind_trace_coreLoop (g : G) (c : Fin n)
    (sel : Req → Fin n → BitString mLen) (a : Salt) (pk : G) (r : ZMod q)
    (B : SaltedOneOfNOTOnline Salt G State Req q n mLen)
    (H : SaltedOneOfNOTDomain Salt G n → BitString mLen) :
    let u := oneOfNOTReceiverMsg g pk c r
    let padC := H (a, pk, u, c, r • pk)
    ((uniformOracle (NonChoice n c) (BitString mLen)).bind fun f =>
      (ProbComp.eval (((simulateState (otTrace Salt G n mLen)
        (coreLoop c sel a pk r padC f B)).run []).run fun d => pure (H d))).map Prod.snd) =
    ProbComp.eval ((oneOfNOTTwoStageLog g c (fun req => sel req c) a pk r B).run
      fun d => pure (H d)) := by
  intro u padC
  simp only [coreLoop, oneOfNOTTwoStageLog, simulateState_bind, StateT.run_bind, run_bind,
    ProbComp.eval_bind, PMF.map_bind]
  rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun z => ?_)
  cases z.1 with
  | inr _ => simp [simulateState_pure, StateT.run_pure, run_pure, pmf_norm]
  | inl p =>
    symm
    simp only [run_bind, run_query, run_pure, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.pure_bind]
    rw [bind_oneOfNOTRandAllPads_update c (sel p.1 c + padC) H
      (cont := fun pads => (ProbComp.eval (((simulateState
        (otTrace Salt G n mLen) (B ⟨a, pk, r, some (p.2, pads)⟩)).run z.2).run
        fun d => pure (H d))).bind fun x => PMF.pure x.2)]
    have hadd := Probability.PMF.uniformOfFintype_bind_add_left
      (fun i : NonChoice n c => sel p.1 i.val)
      (fun f => (ProbComp.eval (((simulateState (otTrace Salt G n mLen)
        (B ⟨a, pk, r, some (p.2, fun i => if h : i ≠ c then f ⟨i, h⟩ else sel p.1 c + padC)⟩)
        ).run z.2).run fun d => pure (H d))).bind fun x => PMF.pure x.2)
    dsimp only [uniformOracle]
    rw [← hadd]
    rfl

private theorem length_twoStageLog_le {T : ℕ} (g : G) (c : Fin n) (selC : Req → BitString mLen)
    (a : Salt) (pk : G) (r : ZMod q)
    (H : SaltedOneOfNOTDomain Salt G n → BitString mLen)
    {B : SaltedOneOfNOTOnline Salt G State Req q n mLen} (hB : ∀ v, (B v).IsQueryBounded T)
    {l : List (SaltedOneOfNOTDomain Salt G n)}
    (hl : l ∈ (ProbComp.eval ((oneOfNOTTwoStageLog g c selC a pk r B).run
      fun d => pure (H d))).support) :
    l.length ≤ 2 * T := by
  unfold oneOfNOTTwoStageLog at hl
  rw [run_bind, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hl
  obtain ⟨⟨r₁, l₁⟩, h₁, h₂⟩ := hl
  rw [eval_run_trace] at h₁
  have hl₁ : l₁.length ≤ T := by
    simpa only [List.length_nil, zero_add] using
      length_le_of_mem_support_runWith_traceHandler (hB ⟨a, pk, r, none⟩) _ _
        (fun _ _ => le_rfl) h₁
  cases r₁ with
  | inr _ =>
    simp only [run_pure, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at h₂
    subst h₂
    omega
  | inl p =>
    simp only [run_bind, run_query, pure_bind, ProbComp.eval_bind, PMF.mem_support_bind_iff] at h₂
    obtain ⟨pads, _, h₃⟩ := h₂
    obtain ⟨⟨_, l₂⟩, h₄, h₅⟩ := h₃
    rw [eval_run_trace] at h₄
    have hl₂ := length_le_of_mem_support_runWith_traceHandler
      (hB ⟨a, pk, r, some (p.2, _)⟩) _ _ (fun _ _ => le_rfl) h₄
    simp only [run_pure, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at h₅
    subst h₅
    omega

private theorem prob_hit_le_extractSqDHAt {T : ℕ} (g : G) (c : Fin n)
    (selC : Req → BitString mLen)
    (hunit : ∀ i j : Fin n, i ≠ j → IsUnit ((j.val : ZMod q) - (i.val : ZMod q)))
    (a : Salt) (x r : ZMod q) (H : SaltedOneOfNOTDomain Salt G n → BitString mLen)
    {B : SaltedOneOfNOTOnline Salt G State Req q n mLen} (hB : ∀ v, (B v).IsQueryBounded T) :
    let u := oneOfNOTReceiverMsg g (x • g) c r
    let bad : Set (List (SaltedOneOfNOTDomain Salt G n)) :=
      {l | ∃ i : NonChoice n c, qPoint g a x u i.val ∈ l}
    (ProbComp.eval ((oneOfNOTTwoStageLog g c selC a (x • g) r B).run
      fun d => pure (H d))).toOuterMeasure bad ≤
    ((2 * T : ℕ) : ℝ≥0∞) *
      (ProbComp.eval ((extractSqDHAt g c selC T a x r B).run fun d => pure (H d))) true := by
  intro u bad
  classical
  cases T with
  | zero =>
    have hzero : (ProbComp.eval ((oneOfNOTTwoStageLog g c selC a (x • g) r B).run
        fun d => pure (H d))).toOuterMeasure bad = 0 :=
      (PMF.toOuterMeasure_apply_eq_zero_iff _ _).mpr <|
        Set.disjoint_left.mpr fun l hl hm => by
          obtain ⟨_, hmem⟩ := hm
          have h0 : l.length = 0 := Nat.le_zero.mp (length_twoStageLog_le g c selC a (x • g) r H
            hB hl)
          exact List.not_mem_nil (List.length_eq_zero_iff.mp h0 ▸ hmem)
    rw [hzero]
    exact bot_le
  | succ t =>
    let extract (d : SaltedOneOfNOTDomain Salt G n) : G :=
      let (_, _, _, i, k) := d
      ((c.val : ZMod q) - (i.val : ZMod q))⁻¹ • (k - r • (x • g))
    unfold extractSqDHAt
    rw [run_bind, ProbComp.eval_bind, ← Probability.PMF.bind_pure_decide_apply_true]
    refine Probability.PMF.bind_apply_le_mul_bind_apply_on_support _ fun l hl => ?_
    by_cases hm : l ∈ bad
    · obtain ⟨⟨i, hi⟩, hmem⟩ := hm
      have hex : extract (qPoint g a x u i) = (x * x) • g := by
        simp only [extract, qPoint]
        rw [← oneOfNOTSenderKey_receiverMsg g x r c, oneOfNOTSenderKey_sub, ← mul_smul,
          mul_comm, ZMod.mul_inv_of_unit _ (hunit i c hi), one_smul]
      have htake : (x * x) • g ∈ (l.map extract).take (2 * t + 2) := by
        rw [List.take_of_length_le (by
          have hl' := length_twoStageLog_le g c selC a (x • g) r H hB hl
          simpa only [List.length_map] using hl'.trans (by omega))]
        exact List.mem_map.mpr ⟨qPoint g a x u i, hmem, hex⟩
      have hmap : ((PMF.uniformOfFintype (Fin (2 * t + 2))).bind fun idx =>
          PMF.pure (@decide (extract (l.getD idx.val (a, x • g, u, c, 0)) = (x * x) • g)
            (Classical.propDecidable _))) =
        ((PMF.uniformOfFintype (Fin (2 * t + 2))).map
          (fun idx : Fin (2 * t + 2) =>
            (l.map extract).getD idx.val (extract (a, x • g, u, c, 0)))).bind
          fun w => PMF.pure (decide (w = (x * x) • g)) := by
        rw [PMF.bind_map]
        refine congrArg (PMF.bind _) (funext fun idx => congrArg PMF.pure ?_)
        have hget : (l.map extract).getD idx.val (extract (a, x • g, u, c, 0)) =
            extract (l.getD idx.val (a, x • g, u, c, 0)) := by
          cases h : l[idx.val]? <;> simp [List.getD_eq_getElem?_getD, List.getElem?_map, h]
        simp only [hget]
      have hbad : (PMF.pure (decide (∃ i : NonChoice n c, qPoint g a x u i.val ∈ l))) true = 1 := by
        simp [PMF.pure_apply, show ∃ i : NonChoice n c,
          qPoint g a x u i.val ∈ l from ⟨⟨i, hi⟩, hmem⟩]
      have h2t : 2 * (t + 1) = 2 * t + 2 := by omega
      calc (PMF.pure (decide (∃ i : NonChoice n c, qPoint g a x u i.val ∈ l))) true
          = 1 := by convert hbad
        _ ≤ _ := by
          simp only [h2t, run_bind, run_sample, run_pure, ProbComp.eval_bind, ProbComp.eval_uniform,
            ProbComp.eval_pure]
          rw [hmap, Probability.PMF.bind_pure_decide_eq_apply_true']
          exact (ENNReal.mul_inv_cancel (by simp : ((2 * t + 2 : ℕ) : ℝ≥0∞) ≠ 0)
            (ENNReal.natCast_ne_top _)).symm.le.trans <|
              mul_le_mul' le_rfl (Probability.PMF.inv_le_map_uniformOfFintype_getD
                (extract (a, x • g, u, c, 0)) htake)
    · have hzero :
          (PMF.pure (decide (∃ i : NonChoice n c, qPoint g a x u i.val ∈ l))) true = 0 := by
        simp [PMF.pure_apply, show ¬ ∃ i : NonChoice n c, qPoint g a x u i.val ∈ l from hm]
      calc (PMF.pure (decide (∃ i : NonChoice n c, qPoint g a x u i.val ∈ l))) true
          = 0 := by convert hzero
        _ ≤ _ := bot_le

private theorem eval_real_eq_core [Fintype Salt] [DecidableEq Salt] [Fintype G] [DecidableEq G]
    {P : ℕ} (g : G) (c : Fin n) (sel : Req → Fin n → BitString mLen)
    (O : BitFixingOracle (SaltedOneOfNOTDomain Salt G n) (BitString mLen) P)
    (a : Salt) (x r : ZMod q) (B : SaltedOneOfNOTOnline Salt G State Req q n mLen)
    (hfix : ∀ i : NonChoice n c,
      qPoint g a x (oneOfNOTReceiverMsg g (x • g) c r) i.val ∉ O.fixed) :
    let u := oneOfNOTReceiverMsg g (x • g) c r
    let post : (Req × State) ⊕ Bool → Bool := Sum.elim (fun _ => false) id
    evalAgainstOracle O.toPMF (saltedOneOfNOTRealLoop g c sel a x r B) =
    O.toPMF.bind fun H => (uniformOracle (NonChoice n c) (BitString mLen)).bind fun f =>
      (ProbComp.eval ((coreLoop c sel a (x • g) r (H (a, x • g, u, c, r • (x • g))) f B).run
        fun d => pure (Function.extend (qEmbed g a x c u) f H d))).map post := by
  intro u post
  let e := qEmbed g a x c u
  have he : Function.Injective e := qEmbed_injective g a x c u
  have hnotC : ¬ ∃ i : NonChoice n c, e i = (a, x • g, u, c, r • (x • g)) := by
    rintro ⟨⟨i, hi⟩, h⟩
    simp only [e, qEmbed, qPoint, Prod.mk.injEq] at h
    rcases h with ⟨_, _, _, heq, _⟩
    exact hi heq
  conv_lhs => rw [evalAgainstOracle, ← O.toPMF_bind_bind_extend he hfix]
  refine congrArg (O.toPMF.bind ·) (funext fun H =>
    congrArg ((uniformOracle (NonChoice n c) (BitString mLen)).bind ·) (funext fun f => ?_))
  simp only [saltedOneOfNOTRealLoop, coreLoop, run_bind, ProbComp.eval_bind, PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun
    | Sum.inr _ => by simp [post, run_pure, pmf_norm]
    | Sum.inl p => by
      have hpads := eval_run_oneOfNOTQueryPads g a x u (Function.extend e f H) n le_rfl
      simp only [run_bind, ProbComp.eval_bind]
      change (ProbComp.eval ((oneOfNOTQueryPads g a x u n le_rfl).run _)).bind _ = _
      rw [hpads, ProbComp.eval_pure, PMF.pure_bind]
      have hct : (fun i : Fin n => sel p.1 i +
            (if i.val < n then Function.extend e f H (qPoint g a x u i) else fun _ => false)) =
          (fun i : Fin n => if h : i ≠ c then sel p.1 i + f ⟨i, h⟩
            else sel p.1 c + H (a, x • g, u, c, r • (x • g))) := funext fun i => by
        by_cases hi : i ≠ c
        · simp only [i.isLt, ↓reduceIte, dite_eq_left hi]
          change sel p.1 i + Function.extend e f H (e ⟨i, hi⟩) = sel p.1 i + f ⟨i, hi⟩
          exact congrArg (sel p.1 i + ·) (he.extend_apply f H ⟨i, hi⟩)
        · push Not at hi
          subst hi
          simp only [i.isLt, ↓reduceIte, ne_eq, not_true_eq_false, ↓reduceDIte]
          have hq : qPoint g a x u i = (a, x • g, u, i, r • (x • g)) := by
            dsimp only [qPoint, u]
            rw [oneOfNOTSenderKey_receiverMsg]
          rw [hq]
          exact congrArg (sel p.1 i + ·) (Function.extend_apply' f H _ hnotC)
      dsimp only
      dsimp only [qPoint] at hct
      rw [hct]
      exact eval_run_bind_sum (Function.extend e f H) _)

private theorem eval_rand_eq_core (g : G) (c : Fin n) (sel : Req → Fin n → BitString mLen)
    (a : Salt) (x r : ZMod q) (B : SaltedOneOfNOTOnline Salt G State Req q n mLen)
    (H : SaltedOneOfNOTDomain Salt G n → BitString mLen) :
    let u := oneOfNOTReceiverMsg g (x • g) c r
    let post : (Req × State) ⊕ Bool → Bool := Sum.elim (fun _ => false) id
    ((uniformOracle (NonChoice n c) (BitString mLen)).bind fun f =>
      (ProbComp.eval ((coreLoop c sel a (x • g) r (H (a, x • g, u, c, r • (x • g))) f B).run
        fun d => pure (H d))).map post) =
    ProbComp.eval ((saltedOneOfNOTRandLoop g c sel a x r B).run fun d => pure (H d)) := by
  intro u post
  simp only [saltedOneOfNOTRandLoop, coreLoop, run_bind, ProbComp.eval_bind, PMF.map_bind]
  rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun
    | Sum.inr _ => by simp [post, run_pure, PMF.bind_const, pmf_norm]
    | Sum.inl p => by
      symm
      simp only [run_bind, ProbComp.eval_bind]
      rw [bind_oneOfNOTSamplePads g a x c u H n le_rfl]
      have hadd := Probability.PMF.uniformOfFintype_bind_add_left
        (fun i : NonChoice n c => sel p.1 i.val)
        (fun f => PMF.map post ((B ⟨a, x • g, r, some (p.2, fun i =>
          if h : i ≠ c then f ⟨i, h⟩ else sel p.1 c + H (a, x • g, u, c, r • (x • g)))⟩).run
          fun d => pure (H d)).eval)
      refine (congrArg (PMF.bind _) (funext fun f => ?_)).trans (hadd.symm.trans rfl)
      have hct : (fun i : Fin n => if i = c then sel p.1 c +
            (if c.val < n then (if h : c ≠ c then f ⟨c, h⟩ else H (qPoint g a x u c))
              else fun _ => false)
          else (if i.val < n then (if h : i ≠ c then f ⟨i, h⟩ else H (qPoint g a x u c))
            else fun _ => false)) =
          (fun i : Fin n => if h : i ≠ c then f ⟨i, h⟩
            else sel p.1 c + H (a, x • g, u, c, r • (x • g))) := funext fun i => by
        by_cases hi : i ≠ c <;> simp [hi, i.isLt, c.isLt, qPoint, u, oneOfNOTSenderKey_receiverMsg]
      dsimp only
      rw [hct]
      exact eval_run_bind_sum H _)

/-- Unfixed-challenge real-vs-ideal bound in terms of `extractSqDHAt`. -/
public theorem bfrom_unfixed_sel_rand_le [Fintype Salt] [DecidableEq Salt]
    [Fintype G] [DecidableEq G] {P T : ℕ}
    (g : G) (c : Fin n) (sel : Req → Fin n → BitString mLen)
    (hunit : ∀ i j : Fin n, i ≠ j → IsUnit ((j.val : ZMod q) - (i.val : ZMod q)))
    (O : BitFixingOracle (SaltedOneOfNOTDomain Salt G n) (BitString mLen) P)
    {B : SaltedOneOfNOTOnline Salt G State Req q n mLen} (hB : ∀ v, (B v).IsQueryBounded T)
    (a : Salt) (x r : ZMod q)
    (hfix : ∀ i : NonChoice n c,
      qPoint g a x (oneOfNOTReceiverMsg g (x • g) c r) i.val ∉ O.fixed) :
    (Game.advantage (evalAgainstOracle O.toPMF (saltedOneOfNOTRealLoop g c sel a x r B))
      (evalAgainstOracle O.toPMF (saltedOneOfNOTRandLoop g c sel a x r B)) : ℝ) ≤
    2 * (T : ℝ) *
      Pr[evalAgainstOracle O.toPMF (extractSqDHAt g c (fun req => sel req c) T a x r B)] := by
  let u := oneOfNOTReceiverMsg g (x • g) c r
  let U := uniformOracle (NonChoice n c) (BitString mLen)
  let e := qEmbed g a x c u
  let post : (Req × State) ⊕ Bool → Bool := Sum.elim (fun _ => false) id
  let loop (H : SaltedOneOfNOTDomain Salt G n → BitString mLen)
      (f : NonChoice n c → BitString mLen) :=
    coreLoop c sel a (x • g) r (H (a, x • g, u, c, r • (x • g))) f B
  let bad : List (SaltedOneOfNOTDomain Salt G n) → Prop :=
    fun l => ∃ i : NonChoice n c, qPoint g a x u i.val ∈ l
  have hinner (H : SaltedOneOfNOTDomain Salt G n → BitString mLen) :
      (Game.advantage
        (U.bind fun f => (ProbComp.eval ((loop H f).run fun d => pure (H d))).map post)
        (U.bind fun f => (ProbComp.eval ((loop H f).run
          fun d => pure (Function.extend e f H d))).map post) : ℝ≥0∞) ≤
      ((2 * T : ℕ) : ℝ≥0∞) *
        (ProbComp.eval ((extractSqDHAt g c (fun req => sel req c) T a x r B).run
          fun d => pure (H d))) true := by
    refine (Game.coe_advantage_bind_le_tsum U _ _).trans <|
      (tsum_le_tsum (g := fun f => U f * (ProbComp.eval (((simulateState (otTrace Salt G n mLen)
        (loop H f)).run []).run fun d => pure (H d))).toOuterMeasure {z | bad z.2}) fun f =>
          mul_le_mul_right ?_ _).trans ?_
    · have hc := ((OracleComp.identicalUntilBad_traceHandler (fun d => PMF.pure (H d))
        (fun d => PMF.pure (Function.extend e f H d)) (fun d _ => [d]) bad
        (fun hsub ⟨i, hm⟩ => ⟨i, hsub hm⟩) fun d _ hd => by
          have hnot : ¬ ∃ i : NonChoice n c, e i = d :=
            fun ⟨i, heq⟩ => hd ⟨i, heq ▸ List.mem_singleton_self _⟩
          simp [Function.extend_apply' f H d hnot]).probOracleComp.closeTo_run (loop H f) []).map
        Prod.fst
      simp only [runWith_traceHandler_map_fst, interpret_pure_eq_eval_run] at hc
      exact (Game.coe_advantage_map_le_of_closeTo hc post).trans_eq <| by
        rw [← eval_run_trace H (loop H f) []]
    · have hbd : (∑' f, U f * (ProbComp.eval (((simulateState (otTrace Salt G n mLen)
          (loop H f)).run []).run fun d => pure (H d))).toOuterMeasure {z | bad z.2}) =
        ((U.bind fun f => (ProbComp.eval (((simulateState (otTrace Salt G n mLen)
          (loop H f)).run []).run fun d => pure (H d))).map Prod.snd)).toOuterMeasure
          {l | bad l} := by
        rw [PMF.toOuterMeasure_bind_apply]
        refine tsum_congr fun f => congrArg (U f * ·) ?_
        rw [PMF.toOuterMeasure_map_apply]
        rfl
      exact hbd.le.trans
        (unif_bind_trace_coreLoop g c sel a (x • g) r B H ▸
          prob_hit_le_extractSqDHAt g c (fun req => sel req c) hunit a x r H hB)
  have hmain : (Game.advantage
      (evalAgainstOracle O.toPMF (saltedOneOfNOTRealLoop g c sel a x r B))
      (evalAgainstOracle O.toPMF (saltedOneOfNOTRandLoop g c sel a x r B)) : ℝ≥0∞) ≤
      ((2 * T : ℕ) : ℝ≥0∞) *
        (evalAgainstOracle O.toPMF (extractSqDHAt g c (fun req => sel req c) T a x r B)) true := by
    rw [eval_real_eq_core g c sel O a x r B hfix, evalAgainstOracle]
    simp_rw [← eval_rand_eq_core g c sel a x r B]
    refine (Game.coe_advantage_bind_le_tsum O.toPMF _ _).trans <|
      (tsum_le_tsum (g := fun H => O.toPMF H * (((2 * T : ℕ) : ℝ≥0∞) *
        (ProbComp.eval ((extractSqDHAt g c (fun req => sel req c) T a x r B).run
          fun d => pure (H d))) true)) fun H =>
        mul_le_mul_right ((Game.advantage_comm ..).symm ▸ hinner H) _).trans_eq ?_
    rw [evalAgainstOracle, PMF.bind_apply, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun _ => mul_left_comm _ _ _
  rw [← ENNReal.coe_toReal]
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
    (PMF.apply_ne_top _ _)) hmain).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]
  push_cast
  rfl

end Helpers

end Cslib.Crypto.AIROM.SaltedOneOfNOT
