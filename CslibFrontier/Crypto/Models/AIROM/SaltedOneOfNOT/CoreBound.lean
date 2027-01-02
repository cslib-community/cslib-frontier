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
query-tracing Square-DH extractor `extractSqDHAt` via `O.toPMF_bind_bind_extend` and
`OracleComp.identicalUntilBad_traceHandler`. Used by
`CslibFrontier.Crypto.Models.AIROM.SaltedOneOfNOT.Security`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedOneOfNOT.qPoint`, `Cslib.Crypto.AIROM.SaltedOneOfNOT.NonChoice`:
  branch-indexed query point and non-choice index subtype.
* `Cslib.Crypto.AIROM.SaltedOneOfNOT.oneOfNOTCoreLoop`: factored two-stage game parameterized by
  an external pad table `f : NonChoice n c → BitString mLen` for unchosen branches.

## Main results

* `Cslib.Crypto.AIROM.SaltedOneOfNOT.eval_trace_coreLoop_eq_twoStageLog`: tracing `oneOfNOTCoreLoop`
  with uniform `f` matches `oneOfNOTTwoStageLog`.
* `Cslib.Crypto.AIROM.SaltedOneOfNOT.eval_rand_eq_coreLoop`: `oneOfNOTCoreLoop` with uniform `f`
  matches `saltedOneOfNOTRandLoop`.
* `Cslib.Crypto.AIROM.SaltedOneOfNOT.length_twoStageLog_le`: query-log length bound `2 * T`.
* `Cslib.Crypto.AIROM.SaltedOneOfNOT.prob_hit_le_extractSqDHAt`: unchosen-branch hit probability
  bounded by `2 * T` times `extractSqDHAt` success probability.
* `Cslib.Crypto.AIROM.SaltedOneOfNOT.adv_real_rand_le_prob_hit`: unfixed-challenge real-vs-ideal
  advantage bounded by the unchosen-branch query-hit probability.
* `Cslib.Crypto.AIROM.SaltedOneOfNOT.bfrom_unfixed_sel_rand_le`: unfixed-challenge real-vs-ideal
  bound in terms of `extractSqDHAt`.
-/

namespace Cslib.Crypto.AIROM.SaltedOneOfNOT

open Cslib.Probability Cslib.ProbOracleComp
open scoped ENNReal Probability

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
  have hp := Probability.PMF.bind_pi_function_update
    (fun _ : ι => PMF.uniformOfFintype α) j (PMF.uniformOfFintype α) F
  rw [Function.update_eq_self, PMF.bind_comm] at hp
  simpa only [uniformOracle, ← Probability.PMF.pi_uniformOfFintype] using hp

private theorem bind_padLoop_uniformOracle {α β : Type} [Fintype α] [Nonempty α]
    (c : Fin n) (padC : α) (f₀ : Fin n → α)
    (loop : ∀ k, k ≤ n → PMF (Fin n → α)) (post : (Fin n → α) → Fin n → α)
    (h0 : ∀ h, loop 0 h = PMF.pure f₀)
    (heq : ∀ k hk, (⟨k, hk⟩ : Fin n) = c → (loop (k + 1) hk).map post =
      (loop k (Nat.le_of_succ_le hk)).map fun p => Function.update (post p) c padC)
    (hne : ∀ k hk, (⟨k, hk⟩ : Fin n) ≠ c → (loop (k + 1) hk).map post =
      (loop k (Nat.le_of_succ_le hk)).bind fun p =>
        (PMF.uniformOfFintype α).map fun y => Function.update (post p) ⟨k, hk⟩ y) :
    ∀ (k : ℕ) (hk : k ≤ n) (cont : (Fin n → α) → PMF β),
      ((loop k hk).bind fun p => cont (post p)) =
      (uniformOracle (NonChoice n c) α).bind fun f =>
        cont fun i => if i.val < k then (if h : i ≠ c then f ⟨i, h⟩ else padC) else post f₀ i
  | 0, hk, cont => by simp [h0 hk, PMF.bind_const]
  | k + 1, hk, cont => by
    change ((loop (k + 1) hk).bind (cont ∘ post)) = _
    rw [← PMF.bind_map]
    by_cases hck : (⟨k, hk⟩ : Fin n) = c
    · rw [heq k hk hck, PMF.bind_map]
      exact (bind_padLoop_uniformOracle c padC f₀ loop post h0 heq hne k (Nat.le_of_succ_le hk)
        (fun q => cont (Function.update q c padC))).trans <|
        congrArg (PMF.bind _) (funext fun f => congrArg cont (funext fun i => by
          by_cases hi : i = c
          · subst hi
            simp [show i.val = k from congrArg Fin.val hck.symm]
          · have hc : c.val = k := congrArg Fin.val hck.symm
            have : i.val ≠ c.val := Fin.val_ne_of_ne hi
            have hiff : i.val < k + 1 ↔ i.val < k := by omega
            simp [Function.update_of_ne hi, hiff]))
    · rw [hne k hk hck, PMF.bind_bind]
      simp_rw [PMF.bind_map]
      refine (bind_padLoop_uniformOracle c padC f₀ loop post h0 heq hne k (Nat.le_of_succ_le hk)
        fun q => (PMF.uniformOfFintype α).bind fun y =>
          cont (Function.update q ⟨k, hk⟩ y)).trans ?_
      let j : NonChoice n c := ⟨⟨k, hk⟩, hck⟩
      refine (congrArg (PMF.bind _) (funext fun f => congrArg (PMF.bind _) (funext fun y =>
        congrArg cont (funext fun i => ?_)))).trans (uniformOracle_update j fun f =>
          cont fun i =>
            if i.val < k + 1 then (if h : i ≠ c then f ⟨i, h⟩ else padC) else post f₀ i)
      by_cases hi : i = ⟨k, hk⟩
      · subst hi; simp [j, hck]
      · have hiff : i.val < k + 1 ↔ i.val < k := by
          have : i.val ≠ k := fun h => hi (Fin.ext h); omega
        by_cases hic : i ≠ c
        · have hjne : (⟨i, hic⟩ : NonChoice n c) ≠ j := fun h => hi (congrArg Subtype.val h)
          simp [Function.update_of_ne hi, Function.update_of_ne hjne, hic, hiff]
        · have hic' : i = c := not_not.mp hic
          subst hic'
          simp [Function.update_of_ne hi, hiff]

private theorem bind_padLoop_add_uniformOracle {β : Type}
    (c : Fin n) (sel : Fin n → BitString mLen) (padC : BitString mLen)
    (loop : ∀ k, k ≤ n → PMF (Fin n → BitString mLen))
    (post : (Fin n → BitString mLen) → Fin n → BitString mLen)
    (h0 : ∀ h, loop 0 h = PMF.pure (fun _ _ => false))
    (heq : ∀ k hk, (⟨k, hk⟩ : Fin n) = c → (loop (k + 1) hk).map post =
      (loop k (Nat.le_of_succ_le hk)).map fun p => Function.update (post p) c padC)
    (hne : ∀ k hk, (⟨k, hk⟩ : Fin n) ≠ c → (loop (k + 1) hk).map post =
      (loop k (Nat.le_of_succ_le hk)).bind fun p =>
        (PMF.uniformOfFintype (BitString mLen)).map fun y => Function.update (post p) ⟨k, hk⟩ y)
    (cont : (Fin n → BitString mLen) → PMF β) :
    ((loop n le_rfl).bind fun p => cont (post p)) =
    (uniformOracle (NonChoice n c) (BitString mLen)).bind fun f =>
      cont fun i => if h : i ≠ c then sel i + f ⟨i, h⟩ else padC := by
  have h := bind_padLoop_uniformOracle c padC (fun _ _ => false) loop post h0 heq hne n le_rfl cont
  simp only [Fin.isLt, ↓reduceIte] at h
  exact h.trans <| by
    simpa only [uniformOracle, Pi.add_apply] using
      (Probability.PMF.uniformOfFintype_bind_add_left (fun i : NonChoice n c => sel i.val)
        fun f => cont fun i => if h : i ≠ c then f ⟨i, h⟩ else padC).symm

end TraceHelpers

section Helpers

variable {Salt G State Req : Type} {q n mLen : ℕ}
  [AddCommGroup G] [Module (ZMod q) G]

private def qEmbed (g : G) (a : Salt) (x : ZMod q) (c : Fin n) (u : G) :
    NonChoice n c → SaltedOneOfNOTDomain Salt G n :=
  fun i => qPoint g a x u i.val

/-- Factored two-stage execution loop taking the chosen-branch pad `padC` and an external pad table
`f : NonChoice n c → BitString mLen` for all unchosen branches `i != c`. -/
@[expose] public noncomputable def oneOfNOTCoreLoop (c : Fin n)
    (sel : Req → Fin n → BitString mLen)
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

/-- Tracing `oneOfNOTCoreLoop` with an independent uniform pad table `f` produces the same query
log distribution as `oneOfNOTTwoStageLog`. -/
public theorem eval_trace_coreLoop_eq_twoStageLog (g : G) (c : Fin n)
    (sel : Req → Fin n → BitString mLen) (a : Salt) (pk : G) (r : ZMod q)
    (B : SaltedOneOfNOTOnline Salt G State Req q n mLen)
    (H : SaltedOneOfNOTDomain Salt G n → BitString mLen) :
    let padC := H (a, pk, oneOfNOTReceiverMsg g pk c r, c, r • pk)
    ProbComp.eval ((do
      let f ← ProbOracleComp.sample ($ᵗ (NonChoice n c → BitString mLen))
      Prod.snd <$> (ProbOracleComp.simulateState (otTrace Salt G n mLen)
        (oneOfNOTCoreLoop c sel a pk r padC f B)).run []).run fun d => pure (H d)) =
    ProbComp.eval ((oneOfNOTTwoStageLog g c (fun req => sel req c) a pk r B).run
      fun d => pure (H d)) := by
  intro padC
  simp only [oneOfNOTCoreLoop, oneOfNOTTwoStageLog, run_bind, run_sample, run_map,
    simulateState_bind, StateT.run_bind, ProbComp.eval_bind, ProbComp.eval_uniform,
    ProbComp.eval_map, PMF.map_bind]
  rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun ⟨r₁, l₁⟩ => by
    cases r₁ with
    | inr _ => simp [simulateState_pure, StateT.run_pure, run_pure, pmf_norm]
    | inl p =>
      symm
      simp only [run_bind, run_query, run_pure, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.pure_bind]
      simpa only [uniformOracle, ← PMF.bind_pure_comp, Function.comp_def, padC] using
        bind_padLoop_add_uniformOracle c (sel p.1) (sel p.1 c + padC)
          (fun k hk => ProbComp.eval ((oneOfNOTRandAllPads (Salt := Salt) (G := G) (mLen := mLen)
            k hk).run fun d => pure (H d)))
          (fun q => Function.update q c (sel p.1 c + padC))
          (fun _ => by simp [oneOfNOTRandAllPads, run_pure])
          (fun k hk hck => by subst hck; simp [oneOfNOTRandAllPads, run_bind, run_sample,
            ProbComp.eval_bind, ProbComp.eval_uniform, PMF.map, PMF.bind_bind,
            PMF.pure_bind, Function.comp_def, Function.update_idem, PMF.bind_const])
          (fun k hk hck => by simp [oneOfNOTRandAllPads, run_bind, run_sample,
            ProbComp.eval_bind, ProbComp.eval_uniform, PMF.map, PMF.bind_bind,
            PMF.pure_bind, Function.comp_def, Function.update_comm hck])
          fun pads => (ProbComp.eval (((simulateState (otTrace Salt G n mLen)
            (B ⟨a, pk, r, some (p.2, pads)⟩)).run l₁).run fun d => pure (H d))).bind
            fun x => PMF.pure x.2)

/-- Every query trace produced by `oneOfNOTTwoStageLog` for a `T`-query-bounded online adversary
has length at most `2 * T`. -/
public theorem length_twoStageLog_le {T : ℕ} (g : G) (c : Fin n) (selC : Req → BitString mLen)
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

/-- For any `T`-query-bounded online adversary `B`, the probability that `oneOfNOTTwoStageLog`
queries an unchosen challenge point `qPoint g a x u i` (`i != c`) is at most `2 * T` times the
success probability of `extractSqDHAt`. -/
public theorem prob_hit_le_extractSqDHAt {T : ℕ} (g : G) (c : Fin n)
    (selC : Req → BitString mLen)
    (hunit : ∀ i j : Fin n, i ≠ j → IsUnit ((j.val : ZMod q) - (i.val : ZMod q)))
    (a : Salt) (x r : ZMod q) (H : SaltedOneOfNOTDomain Salt G n → BitString mLen)
    {B : SaltedOneOfNOTOnline Salt G State Req q n mLen} (hB : ∀ v, (B v).IsQueryBounded T) :
    let u := oneOfNOTReceiverMsg g (x • g) c r
    let bad : Set (List (SaltedOneOfNOTDomain Salt G n)) :=
      {l | ∃ i : NonChoice n c, qPoint g a x u i.val ∈ l}
    Pr[ProbComp.eval ((oneOfNOTTwoStageLog g c selC a (x • g) r B).run
      fun d => pure (H d)), bad] ≤
    2 * (T : ℝ) *
      Pr[(extractSqDHAt g c selC T a x r B).run fun d => pure (H d)] := by
  intro u bad
  classical
  have hENN : (ProbComp.eval ((oneOfNOTTwoStageLog g c selC a (x • g) r B).run
      fun d => pure (H d))).toOuterMeasure bad ≤
    ((2 * T : ℕ) : ℝ≥0∞) *
      (ProbComp.eval ((extractSqDHAt g c selC T a x r B).run fun d => pure (H d))) true := by
    cases T with
    | zero =>
      have hz : (ProbComp.eval ((oneOfNOTTwoStageLog g c selC a (x • g) r B).run
          fun d => pure (H d))).toOuterMeasure bad = 0 :=
        (PMF.toOuterMeasure_apply_eq_zero_iff _ _).mpr <|
          Set.disjoint_left.mpr fun l hl hm => by
            obtain ⟨_, hmem⟩ := hm
            have h0 := Nat.le_zero.mp (length_twoStageLog_le g c selC a (x • g) r H hB hl)
            exact List.not_mem_nil (List.length_eq_zero_iff.mp h0 ▸ hmem)
      rw [hz]
      exact bot_le
    | succ t =>
      let extract : SaltedOneOfNOTDomain Salt G n → G := fun (_, _, _, i, k) =>
        ((c.val : ZMod q) - (i.val : ZMod q))⁻¹ • (k - r • (x • g))
      let dflt := (a, x • g, u, c, (0 : G))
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
            simpa only [List.length_map] using
              (length_twoStageLog_le g c selC a (x • g) r H hB hl).trans (by omega))]
          exact List.mem_map.mpr ⟨qPoint g a x u i, hmem, hex⟩
        have hmap : ((PMF.uniformOfFintype (Fin (2 * t + 2))).bind fun idx =>
            PMF.pure (@decide (extract (l.getD idx.val dflt) = (x * x) • g)
              (Classical.propDecidable _))) =
          ((PMF.uniformOfFintype (Fin (2 * t + 2))).map
            (fun idx : Fin (2 * t + 2) => (l.map extract).getD idx.val (extract dflt))).bind
            fun w => PMF.pure (decide (w = (x * x) • g)) := by
          rw [PMF.bind_map]
          refine congrArg (PMF.bind _) (funext fun idx => congrArg PMF.pure ?_)
          cases h : l[idx.val]? <;> simp [List.getD_eq_getElem?_getD, List.getElem?_map, h]
        rw [show (PMF.pure (decide (∃ i : NonChoice n c, qPoint g a x u i.val ∈ l))) true = 1 by
          rw [decide_eq_true (⟨⟨i, hi⟩, hmem⟩ : ∃ j : NonChoice n c, qPoint g a x u j.val ∈ l),
            PMF.pure_apply_self]]
        simp only [show 2 * (t + 1) = 2 * t + 2 by omega, run_bind, run_sample, run_pure,
          ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
        rw [hmap, Probability.PMF.bind_pure_decide_eq_apply_true']
        exact (ENNReal.mul_inv_cancel (by simp : ((2 * t + 2 : ℕ) : ℝ≥0∞) ≠ 0)
          (ENNReal.natCast_ne_top _)).symm.le.trans <|
            mul_le_mul' le_rfl (Probability.PMF.inv_le_map_uniformOfFintype_getD
              (extract dflt) htake)
      · rw [show (PMF.pure (decide (∃ i : NonChoice n c, qPoint g a x u i.val ∈ l))) true = 0
          by simp [PMF.pure_apply, show ¬ ∃ i : NonChoice n c, qPoint g a x u i.val ∈ l from hm]]
        exact bot_le
  simpa [ENNReal.toReal_mul, ENNReal.toReal_natCast, Nat.cast_mul, Nat.cast_ofNat] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (PMF.apply_ne_top _ _)) hENN

private theorem eval_real_eq_core [Fintype Salt] [DecidableEq Salt] [Fintype G] [DecidableEq G]
    {P : ℕ} (g : G) (c : Fin n) (sel : Req → Fin n → BitString mLen)
    (O : BitFixingOracle (SaltedOneOfNOTDomain Salt G n) (BitString mLen) P)
    (a : Salt) (x r : ZMod q) (B : SaltedOneOfNOTOnline Salt G State Req q n mLen)
    (hfix : ∀ i : NonChoice n c,
      qPoint g a x (oneOfNOTReceiverMsg g (x • g) c r) i.val ∉ O.fixed) :
    let u := oneOfNOTReceiverMsg g (x • g) c r
    evalAgainstOracle O.toPMF (saltedOneOfNOTRealLoop g c sel a x r B) =
    O.toPMF.bind fun H => (uniformOracle (NonChoice n c) (BitString mLen)).bind fun f =>
      (ProbComp.eval ((oneOfNOTCoreLoop c sel a (x • g) r (H (a, x • g, u, c, r • (x • g))) f
        B).run fun d => pure (Function.extend (qEmbed g a x c u) f H d))).map
        (Sum.elim (fun _ => false) id) := by
  intro u
  let e := qEmbed g a x c u
  have he : Function.Injective e := fun ⟨_, _⟩ ⟨_, _⟩ h =>
    Subtype.ext (by simp only [e, qEmbed, qPoint, Prod.mk.injEq] at h; exact h.2.2.2.1)
  have hnotC : ¬ ∃ i : NonChoice n c, e i = (a, x • g, u, c, r • (x • g)) :=
    fun ⟨⟨_, hi⟩, h⟩ => hi (by simp only [e, qEmbed, qPoint, Prod.mk.injEq] at h; exact h.2.2.2.1)
  conv_lhs => rw [evalAgainstOracle, ← O.toPMF_bind_bind_extend he hfix]
  refine congrArg (O.toPMF.bind ·) (funext fun H =>
    congrArg ((uniformOracle (NonChoice n c) (BitString mLen)).bind ·) (funext fun f => by
      simp only [saltedOneOfNOTRealLoop, oneOfNOTCoreLoop, run_bind, ProbComp.eval_bind,
        PMF.map_bind]
      refine congrArg (PMF.bind _) (funext fun
        | Sum.inr _ => by simp [run_pure, pmf_norm]
        | Sum.inl p => by
          simp only [run_bind, ProbComp.eval_bind]
          rw [eval_run_oneOfNOTQueryPads g a x u (Function.extend e f H) n le_rfl,
            ProbComp.eval_pure, PMF.pure_bind]
          rw [show (fun i : Fin n => sel p.1 i + (if i.val < n then
                Function.extend e f H (a, x • g, u, i, oneOfNOTSenderKey g x u i)
              else fun _ => false)) =
              fun i : Fin n => if h : i ≠ c then sel p.1 i + f ⟨i, h⟩
                else sel p.1 c + H (a, x • g, u, c, r • (x • g)) from funext fun i => by
            by_cases hi : i ≠ c
            · simp only [i.isLt, ↓reduceIte, dite_eq_left hi]
              exact congrArg (sel p.1 i + ·) (he.extend_apply f H ⟨i, hi⟩)
            · push Not at hi; subst hi
              simpa [i.isLt, u, oneOfNOTSenderKey_receiverMsg] using
                congrArg (sel p.1 i + ·) (Function.extend_apply' f H _ hnotC)]
          exact eval_run_bind_sum (Function.extend e f H) _)))

/-- Running `oneOfNOTCoreLoop` with an independent uniform pad table `f` has the exact same output
distribution as `saltedOneOfNOTRandLoop`. -/
public theorem eval_rand_eq_coreLoop (g : G) (c : Fin n) (sel : Req → Fin n → BitString mLen)
    (a : Salt) (x r : ZMod q) (B : SaltedOneOfNOTOnline Salt G State Req q n mLen)
    (H : SaltedOneOfNOTDomain Salt G n → BitString mLen) :
    let u := oneOfNOTReceiverMsg g (x • g) c r
    ProbComp.eval ((do
      let f ← ProbOracleComp.sample ($ᵗ (NonChoice n c → BitString mLen))
      Sum.elim (fun _ => false) id <$>
        oneOfNOTCoreLoop c sel a (x • g) r (H (a, x • g, u, c, r • (x • g))) f B).run
      fun d => pure (H d)) =
    ProbComp.eval ((saltedOneOfNOTRandLoop g c sel a x r B).run fun d => pure (H d)) := by
  intro u
  simp only [saltedOneOfNOTRandLoop, oneOfNOTCoreLoop, run_bind, run_sample, run_map,
    ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_map, PMF.map_bind]
  rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun
    | Sum.inr _ => by simp [run_pure, PMF.bind_const, pmf_norm]
    | Sum.inl p => by
      symm
      simp only [run_bind, ProbComp.eval_bind]
      refine (bind_padLoop_add_uniformOracle c (sel p.1) (H (qPoint g a x u c))
        (fun k hk => ProbComp.eval ((oneOfNOTSamplePads g a x c u k hk).run fun d => pure (H d)))
        id (fun _ => by simp [oneOfNOTSamplePads, run_pure])
        (fun k hk hck => by subst hck; simp [oneOfNOTSamplePads, run_bind, run_query, qPoint,
          PMF.map_id])
        (fun k hk hck => by simp [oneOfNOTSamplePads, run_bind, run_sample, ProbComp.eval_bind,
          ProbComp.eval_uniform, PMF.map_bind, hck, PMF.map_id])
        fun pads => (ProbComp.eval ((B ⟨a, x • g, r, some (p.2, fun i =>
          if i = c then sel p.1 c + pads c else pads i)⟩).run fun d => pure (H d))).bind
          fun r' => ProbComp.eval ((match r' with | Sum.inr b => pure b | Sum.inl _ => pure false :
            ProbOracleComp _ Bool).run fun d => pure (H d))).trans
        (congrArg (PMF.bind _) (funext fun f => ?_))
      rw [show (fun i : Fin n => if i = c then sel p.1 c +
            (if h : c ≠ c then sel p.1 c + f ⟨c, h⟩ else H (qPoint g a x u c))
          else (if h : i ≠ c then sel p.1 i + f ⟨i, h⟩ else H (qPoint g a x u c))) =
          fun i : Fin n => if h : i ≠ c then sel p.1 i + f ⟨i, h⟩
            else sel p.1 c + H (a, x • g, u, c, r • (x • g)) from funext fun i => by
        by_cases hi : i ≠ c <;> simp [hi, qPoint, u, oneOfNOTSenderKey_receiverMsg]]
      exact eval_run_bind_sum H _)

/-- For any online adversary `B` and unfixed challenge `(a, x, r)`, the `Real`-vs-`Rand-except-c`
distinguishing advantage is at most the probability that `oneOfNOTTwoStageLog` queries an unchosen
branch point `qPoint g a x u i` (`i != c`). -/
public theorem adv_real_rand_le_prob_hit [Fintype Salt] [DecidableEq Salt]
    [Fintype G] [DecidableEq G] {P : ℕ}
    (g : G) (c : Fin n) (sel : Req → Fin n → BitString mLen)
    (O : BitFixingOracle (SaltedOneOfNOTDomain Salt G n) (BitString mLen) P)
    (B : SaltedOneOfNOTOnline Salt G State Req q n mLen)
    (a : Salt) (x r : ZMod q)
    (hfix : ∀ i : NonChoice n c,
      qPoint g a x (oneOfNOTReceiverMsg g (x • g) c r) i.val ∉ O.fixed) :
    let u := oneOfNOTReceiverMsg g (x • g) c r
    (Game.advantage (evalAgainstOracle O.toPMF (saltedOneOfNOTRealLoop g c sel a x r B))
      (evalAgainstOracle O.toPMF (saltedOneOfNOTRandLoop g c sel a x r B)) : ℝ) ≤
    Pr[evalAgainstOracle O.toPMF (do
      let l ← oneOfNOTTwoStageLog g c (fun req => sel req c) a (x • g) r B
      pure (@decide (∃ i : NonChoice n c, qPoint g a x u i.val ∈ l)
        (Classical.propDecidable _)))] := by
  intro u
  classical
  let U := uniformOracle (NonChoice n c) (BitString mLen)
  let e := qEmbed g a x c u
  let bad : List (SaltedOneOfNOTDomain Salt G n) → Prop :=
    fun l => ∃ i : NonChoice n c, qPoint g a x u i.val ∈ l
  have hmain : (Game.advantage
      (evalAgainstOracle O.toPMF (saltedOneOfNOTRealLoop g c sel a x r B))
      (evalAgainstOracle O.toPMF (saltedOneOfNOTRandLoop g c sel a x r B)) : ℝ≥0∞) ≤
      (evalAgainstOracle O.toPMF (do
        let l ← oneOfNOTTwoStageLog g c (fun req => sel req c) a (x • g) r B
        pure (@decide (∃ i : NonChoice n c, qPoint g a x u i.val ∈ l)
          (Classical.propDecidable _)))) true := by
    rw [eval_real_eq_core g c sel O a x r B hfix, evalAgainstOracle, evalAgainstOracle,
      PMF.bind_apply]
    simp_rw [← eval_rand_eq_coreLoop g c sel a x r B, run_bind, run_sample, run_map, run_pure,
      ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_map, ProbComp.eval_pure]
    refine (Game.coe_advantage_bind_le_tsum O.toPMF _ _).trans <| tsum_le_tsum fun H =>
      mul_le_mul_right ?_ _
    have htr := eval_trace_coreLoop_eq_twoStageLog g c sel a (x • g) r B H
    simp only [run_bind, run_sample, run_map, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_map] at htr
    have hbt : ((ProbComp.eval ((oneOfNOTTwoStageLog g c (fun req => sel req c) a (x • g) r B).run
        fun d => pure (H d))).bind fun l => PMF.pure (@decide (bad l) (Classical.propDecidable _)))
        true = (ProbComp.eval ((oneOfNOTTwoStageLog g c (fun req => sel req c) a (x • g) r B).run
        fun d => pure (H d))).toOuterMeasure {l | bad l} := by
      rw [PMF.bind_apply, PMF.toOuterMeasure_apply]
      exact tsum_congr fun l => by by_cases hl : bad l <;> simp [hl]
    rw [hbt, Game.advantage_comm, ← htr, PMF.toOuterMeasure_bind_apply]
    let loop f := oneOfNOTCoreLoop c sel a (x • g) r (H (a, x • g, u, c, r • (x • g))) f B
    refine (Game.coe_advantage_bind_le_tsum U _ _).trans <| tsum_le_tsum fun f =>
      mul_le_mul_right ?_ _
    have hc := ((OracleComp.identicalUntilBad_traceHandler (fun d => PMF.pure (H d))
      (fun d => PMF.pure (Function.extend e f H d)) (fun d _ => [d]) bad
      (fun hsub ⟨i, hm⟩ => ⟨i, hsub hm⟩) fun d _ hd =>
        congrArg (fun v => PMF.pure v _) (Function.extend_apply' f H d fun ⟨i, heq⟩ =>
          hd ⟨i, heq ▸ List.mem_singleton_self _⟩).symm).probOracleComp.closeTo_run
      (loop f) []).map Prod.fst
    simp only [runWith_traceHandler_map_fst, interpret_pure_eq_eval_run] at hc
    exact (Game.coe_advantage_map_le_of_closeTo hc (Sum.elim (fun _ => false) id)).trans_eq <| by
      rw [PMF.toOuterMeasure_map_apply]
      exact congrArg (fun μ : PMF _ => μ.toOuterMeasure {z | bad z.2})
        (eval_run_trace H (loop f) []).symm
  rw [← ENNReal.coe_toReal]
  exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) hmain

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
  classical
  refine (adv_real_rand_le_prob_hit g c sel O B a x r hfix).trans ?_
  rw [evalAgainstOracle, evalAgainstOracle, Probability.PMF.bind_apply_toReal,
    Probability.PMF.bind_apply_toReal, Finset.mul_sum]
  refine Finset.sum_le_sum fun H _ => ?_
  rw [← mul_assoc, mul_comm (2 * (T : ℝ)), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  simp only [run_bind, run_pure, ProbComp.eval_bind, ProbComp.eval_pure]
  have hbt : (((ProbComp.eval ((oneOfNOTTwoStageLog g c (fun req => sel req c) a (x • g) r B).run
      fun d => pure (H d))).bind fun l =>
        PMF.pure (@decide (∃ i : NonChoice n c, qPoint g a x
          (oneOfNOTReceiverMsg g (x • g) c r) i.val ∈ l) (Classical.propDecidable _))) true) =
      (ProbComp.eval ((oneOfNOTTwoStageLog g c (fun req => sel req c) a (x • g) r B).run
        fun d => pure (H d))).toOuterMeasure
        {l | ∃ i : NonChoice n c, qPoint g a x (oneOfNOTReceiverMsg g (x • g) c r) i.val ∈ l} := by
    rw [PMF.bind_apply, PMF.toOuterMeasure_apply]
    refine tsum_congr fun l => ?_
    by_cases hl : ∃ i : NonChoice n c, qPoint g a x (oneOfNOTReceiverMsg g (x • g) c r) i.val ∈ l
    · have hmem : l ∈ {l | ∃ a_1, ¬a_1 = c ∧
          qPoint g a x (oneOfNOTReceiverMsg g (x • g) c r) a_1 ∈ l} := by
        rcases hl with ⟨⟨i, hi⟩, hm⟩
        exact ⟨i, hi, hm⟩
      simp [hl, hmem, PMF.pure_apply, Set.indicator_of_mem]
    · have hnmem : l ∉ {l | ∃ a_1, ¬a_1 = c ∧
          qPoint g a x (oneOfNOTReceiverMsg g (x • g) c r) a_1 ∈ l} :=
        fun ⟨i, hi, hm⟩ => hl ⟨⟨i, hi⟩, hm⟩
      simp [hl, hnmem, PMF.pure_apply, Set.indicator_of_notMem]
  rw [hbt]
  exact prob_hit_le_extractSqDHAt g c (fun req => sel req c) hunit a x r H hB

end Helpers

end Cslib.Crypto.AIROM.SaltedOneOfNOT
