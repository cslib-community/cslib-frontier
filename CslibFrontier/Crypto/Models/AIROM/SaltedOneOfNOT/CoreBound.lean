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

## Main results

* `Cslib.Crypto.AIROM.SaltedOneOfNOT.length_twoStageLog_le`: query-log length bound `2 * T`.
* `Cslib.Crypto.AIROM.SaltedOneOfNOT.prob_hit_le_extractSqDHAt`: unchosen-branch hit probability
  bounded by `2 * T` times `extractSqDHAt` success probability.
* `Cslib.Crypto.AIROM.SaltedOneOfNOT.adv_real_rand_le_prob_hit`: unfixed-challenge real-vs-ideal
  advantage bounded by the unchosen-branch query-hit probability.
* `Cslib.Crypto.AIROM.SaltedOneOfNOT.bfrom_unfixed_sel_rand_of_sqdh_le`: intermediate
  unfixed-challenge real-vs-ideal reduction step (#25914) conditioned on `extractSqDHAt`.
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
      · subst hi
        simp [j, hck]
      · have hiff : i.val < k + 1 ↔ i.val < k := by
          have : i.val ≠ k := fun h => hi (Fin.ext h)
          omega
        by_cases hic : i ≠ c
        · have hjne : (⟨i, hic⟩ : NonChoice n c) ≠ j := fun h => hi (congrArg Subtype.val h)
          simp [Function.update_of_ne hi, Function.update_of_ne hjne, hic, hiff]
        · have hic' : i = c := not_not.mp hic
          subst hic'
          simp [Function.update_of_ne hi, hiff]

private theorem map_padLoop_add_uniformOracle
    (c : Fin n) (sel : Fin n → BitString mLen) (padC : BitString mLen)
    (loop : ∀ k, k ≤ n → PMF (Fin n → BitString mLen))
    (post : (Fin n → BitString mLen) → Fin n → BitString mLen)
    (h0 : ∀ h, loop 0 h = PMF.pure (fun _ _ => false))
    (heq : ∀ k hk, (⟨k, hk⟩ : Fin n) = c → (loop (k + 1) hk).map post =
      (loop k (Nat.le_of_succ_le hk)).map fun p => Function.update (post p) c padC)
    (hne : ∀ k hk, (⟨k, hk⟩ : Fin n) ≠ c → (loop (k + 1) hk).map post =
      (loop k (Nat.le_of_succ_le hk)).bind fun p =>
        (PMF.uniformOfFintype (BitString mLen)).map fun y => Function.update (post p) ⟨k, hk⟩ y) :
    (loop n le_rfl).map post =
    (uniformOracle (NonChoice n c) (BitString mLen)).map fun f i =>
      if h : i ≠ c then sel i + f ⟨i, h⟩ else padC := by
  have h := bind_padLoop_uniformOracle c padC (fun _ _ => false) loop post h0 heq hne n le_rfl
    PMF.pure
  simp only [Fin.isLt, ↓reduceIte] at h
  exact h.trans <| by
    simpa only [uniformOracle, Pi.add_apply, ← PMF.bind_pure_comp, Function.comp_def] using
      (Probability.PMF.uniformOfFintype_bind_add_left (fun i : NonChoice n c => sel i.val)
        fun f => PMF.pure fun i => if h : i ≠ c then f ⟨i, h⟩ else padC).symm

end TraceHelpers

section Helpers

variable {Salt G State Req : Type} {q n mLen : ℕ}
  [AddCommGroup G] [Module (ZMod q) G]

private noncomputable def oneOfNOTCoreLoop (c : Fin n) (sel : Req → Fin n → BitString mLen)
    (a : Salt) (pk : G) (r : ZMod q) (padC : BitString mLen) (f : NonChoice n c → BitString mLen)
    (B : SaltedOneOfNOTOnline Salt G State Req q n mLen) := B ⟨a, pk, r, none⟩ >>= fun
  | Sum.inr b => pure (Sum.inr b)
  | Sum.inl (req, st) => B ⟨a, pk, r, some (st, fun i =>
      if h : i ≠ c then sel req i + f ⟨i, h⟩ else sel req c + padC)⟩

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
          Set.disjoint_left.mpr fun l hl ⟨_, hmem⟩ =>
            List.not_mem_nil (List.length_eq_zero_iff.mp
              (Nat.le_zero.mp (length_twoStageLog_le g c selC a (x • g) r H hB hl)) ▸ hmem)
      rw [hz]
      exact bot_le
    | succ t =>
      let extract : SaltedOneOfNOTDomain Salt G n → G := fun (_, _, _, i, k) =>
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
          rw [List.take_of_length_le (by simpa only [List.length_map] using
            (length_twoStageLog_le g c selC a (x • g) r H hB hl).trans (by omega))]
          exact List.mem_map.mpr ⟨qPoint g a x u i, hmem, hex⟩
        have hmap : ((PMF.uniformOfFintype (Fin (2 * t + 2))).bind fun idx =>
            PMF.pure (@decide (extract (l.getD idx.val (a, x • g, u, c, 0)) = (x * x) • g)
              (Classical.propDecidable _))) =
          ((PMF.uniformOfFintype (Fin (2 * t + 2))).map fun idx : Fin (2 * t + 2) =>
            (l.map extract).getD idx.val (extract (a, x • g, u, c, 0))).bind
            fun w => PMF.pure (decide (w = (x * x) • g)) :=
          (PMF.bind_map ..).symm ▸ congrArg (PMF.bind _) (funext fun idx => congrArg PMF.pure <| by
            cases h : l[idx.val]? <;> simp [List.getD_eq_getElem?_getD, List.getElem?_map, h])
        simp only [show 2 * (t + 1) = 2 * t + 2 by omega, run_bind, run_sample, run_pure,
          ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
        rw [show (PMF.pure (decide (∃ j : NonChoice n c, qPoint g a x u j.val ∈ l))) true = 1
            by simp [show ∃ j : NonChoice n c, qPoint g a x u j.val ∈ l from ⟨⟨i, hi⟩, hmem⟩],
          hmap, Probability.PMF.bind_pure_decide_eq_apply_true']
        exact (ENNReal.mul_inv_cancel (by simp) (ENNReal.natCast_ne_top _)).symm.le.trans <|
          mul_le_mul' le_rfl (Probability.PMF.inv_le_map_uniformOfFintype_getD _ htake)
      · rw [show (PMF.pure (decide (∃ i : NonChoice n c, qPoint g a x u i.val ∈ l))) true = 0
            by simp [show ¬ ∃ i : NonChoice n c, qPoint g a x u i.val ∈ l from hm]]
        exact bot_le
  simpa [ENNReal.toReal_mul, ENNReal.toReal_natCast, Nat.cast_mul, Nat.cast_ofNat] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (PMF.apply_ne_top _ _)) hENN

private theorem eval_core_rand_trace (g : G) (c : Fin n) (sel : Req → Fin n → BitString mLen)
    (a : Salt) (x r : ZMod q) (B : SaltedOneOfNOTOnline Salt G State Req q n mLen)
    (H : SaltedOneOfNOTDomain Salt G n → BitString mLen) :
    let u := oneOfNOTReceiverMsg g (x • g) c r
    let L f := oneOfNOTCoreLoop c sel a (x • g) r (H (qPoint g a x u c)) f B
    let U := uniformOracle (NonChoice n c) (BitString mLen)
    (U.bind fun f => (ProbComp.eval ((L f).run fun d => pure (H d))).map
      (Sum.elim (fun _ => false) id)) =
      ProbComp.eval ((saltedOneOfNOTRandLoop g c sel a x r B).run fun d => pure (H d)) ∧
    (U.bind fun f => (ProbComp.eval (((simulateState (otTrace Salt G n mLen) (L f)).run []).run
      fun d => pure (H d))).map Prod.snd) =
      ProbComp.eval ((oneOfNOTTwoStageLog g c (fun q => sel q c) a (x • g) r B).run
        fun d => pure (H d)) := by
  intro u L U
  constructor
  · simp only [saltedOneOfNOTRandLoop, L, oneOfNOTCoreLoop, run_bind, ProbComp.eval_bind,
      PMF.map_bind]
    rw [PMF.bind_comm]
    refine congrArg (PMF.bind _) (funext fun
      | Sum.inr _ => by simp [run_pure, PMF.bind_const, pmf_norm]
      | Sum.inl p => ?_)
    have hp := map_padLoop_add_uniformOracle c (sel p.1) (H (qPoint g a x u c))
      (fun k hk => ProbComp.eval ((oneOfNOTSamplePads g a x c u k hk).run fun d => pure (H d))) id
      (fun _ => by simp [oneOfNOTSamplePads, run_pure])
      (fun k hk hck => by
        subst hck
        simp [oneOfNOTSamplePads, run_bind, run_query, qPoint, PMF.map_id])
      (fun k hk hck => by simp [oneOfNOTSamplePads, run_bind, run_sample, ProbComp.eval_bind,
        ProbComp.eval_uniform, PMF.map_bind, hck, PMF.map_id])
    symm
    rw [run_bind, ProbComp.eval_bind, ← PMF.map_id (p := ProbComp.eval _), hp, PMF.bind_map]
    refine congrArg (PMF.bind U) (funext fun f => by
      dsimp only [Function.comp_def]
      rw [run_bind, ProbComp.eval_bind]
      exact (eval_run_bind_sum H _).trans <|
        congrArg (fun ct => PMF.map _ (ProbComp.eval ((B ⟨a, x • g, r, some (p.2, ct)⟩).run _)))
          (funext fun i => by by_cases hi : i = c <;> simp [hi]))
  · simp only [oneOfNOTTwoStageLog, L, oneOfNOTCoreLoop, run_bind, simulateState_bind,
      StateT.run_bind, ProbComp.eval_bind, PMF.map_bind]
    rw [PMF.bind_comm]
    refine congrArg (PMF.bind _) (funext fun ⟨r₁, l₁⟩ => by
      cases r₁ with
      | inr _ => simp [simulateState_pure, StateT.run_pure, run_pure, pmf_norm]
      | inl p =>
        have hp := map_padLoop_add_uniformOracle c (sel p.1) (sel p.1 c + H (qPoint g a x u c))
          (fun k hk => ProbComp.eval ((oneOfNOTRandAllPads (Salt := Salt) (G := G)
            k hk).run fun d => pure (H d)))
          (fun q => Function.update q c (sel p.1 c + H (qPoint g a x u c)))
          (fun _ => by simp [oneOfNOTRandAllPads, run_pure])
          (fun k hk hck => by
            subst hck
            simp [oneOfNOTRandAllPads, run_bind, run_sample, pmf_norm, PMF.map, PMF.bind_const,
              Function.update_idem])
          (fun k hk hck => by
            simp [oneOfNOTRandAllPads, run_bind, run_sample, pmf_norm, Function.update_comm hck])
        symm
        simp only [run_bind, run_query, run_pure, ProbComp.eval_bind, ProbComp.eval_pure,
          PMF.pure_bind, ← PMF.bind_pure_comp, Function.comp_def,
          show (a, x • g, oneOfNOTReceiverMsg g (x • g) c r, c, r • x • g) = qPoint g a x u c
            by simp [qPoint, u]]
        exact (PMF.bind_map _ _ (fun pads => (ProbComp.eval (((simulateState (otTrace Salt G n mLen)
          (B ⟨a, x • g, r, some (p.2, pads)⟩)).run l₁).run fun d => pure (H d))).bind
          fun x => PMF.pure x.2)).symm.trans ((congrArg (PMF.bind · _) hp).trans (PMF.bind_map ..)))

/-- For any online adversary `B` and unfixed challenge `(a, x, r)`, the `Real`-vs-`Rand-except-c`
distinguishing advantage is at most the probability that `oneOfNOTTwoStageLog` queries an unchosen
branch point `qPoint g a x u i` (`i != c`). -/
public theorem adv_real_rand_le_prob_hit [Fintype Salt] [DecidableEq Salt] [Fintype G]
    [DecidableEq G] {P : ℕ} (g : G) (c : Fin n) (sel : Req → Fin n → BitString mLen)
    (O : BitFixingOracle (SaltedOneOfNOTDomain Salt G n) (BitString mLen) P)
    (B : SaltedOneOfNOTOnline Salt G State Req q n mLen) (a : Salt) (x r : ZMod q)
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
  let e : NonChoice n c → SaltedOneOfNOTDomain Salt G n := fun i => qPoint g a x u i.val
  let bad : List (SaltedOneOfNOTDomain Salt G n) → Prop := fun l => ∃ i : NonChoice n c, e i ∈ l
  have he : Function.Injective e := fun _ _ h => Subtype.ext (congrArg (fun (_, _, _, k, _) => k) h)
  have hreal H f : ProbComp.eval ((saltedOneOfNOTRealLoop g c sel a x r B).run
        fun d => pure (Function.extend e f H d)) =
      (ProbComp.eval ((oneOfNOTCoreLoop c sel a (x • g) r (H (qPoint g a x u c)) f B).run
        fun d => pure (Function.extend e f H d))).map (Sum.elim (fun _ => false) id) := by
    simp only [saltedOneOfNOTRealLoop, oneOfNOTCoreLoop, run_bind, ProbComp.eval_bind, PMF.map_bind]
    refine congrArg (PMF.bind _) (funext fun
      | Sum.inr _ => by simp [run_pure, pmf_norm]
      | Sum.inl p => ?_)
    simp only [run_bind, ProbComp.eval_bind]
    rw [eval_run_oneOfNOTQueryPads g a x u _ n le_rfl, ProbComp.eval_pure, PMF.pure_bind]
    refine (eval_run_bind_sum _ _).trans
      (congrArg (fun ct => PMF.map _ (ProbComp.eval ((B ⟨a, x • g, r, some (p.2, ct)⟩).run _)))
        (funext fun i => ?_))
    by_cases hi : i ≠ c
    · simpa [hi, qPoint, e] using congrArg (sel p.1 i + ·) (he.extend_apply f H ⟨i, hi⟩)
    · simp [not_not.mp hi, qPoint, e]
  refine ENNReal.coe_toReal _ ▸ ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  rw [evalAgainstOracle, evalAgainstOracle, evalAgainstOracle,
    ← O.toPMF_bind_bind_extend he hfix, PMF.bind_apply]
  simp_rw [hreal, run_bind, run_pure, ProbComp.eval_bind, ProbComp.eval_pure]
  refine (Game.coe_advantage_bind_le_tsum O.toPMF _ _).trans <| tsum_le_tsum fun H =>
    mul_le_mul_right ?_ _
  obtain ⟨hrand, htr⟩ := eval_core_rand_trace g c sel a x r B H
  rw [← hrand, @Probability.PMF.bind_pure_decide_apply_true _ _ _ (fun _ =>
    Classical.propDecidable _), Game.advantage_comm, ← htr, PMF.toOuterMeasure_bind_apply]
  refine (Game.coe_advantage_bind_le_tsum (uniformOracle _ _) _ _).trans <| tsum_le_tsum fun f =>
    mul_le_mul_right ?_ _
  have hc := ((OracleComp.identicalUntilBad_traceHandler (fun d => PMF.pure (H d))
    (fun d => PMF.pure (Function.extend e f H d)) (fun d _ => [d]) bad
    (fun hsub ⟨i, hm⟩ => ⟨i, hsub hm⟩) fun d _ hd =>
      congrArg (fun v => PMF.pure v _) (Function.extend_apply' f H d fun ⟨i, heq⟩ =>
        hd ⟨i, heq ▸ List.mem_singleton_self _⟩).symm).probOracleComp.closeTo_run
    (oneOfNOTCoreLoop c sel a (x • g) r (H (qPoint g a x u c)) f B) []).map Prod.fst
  simp only [runWith_traceHandler_map_fst, interpret_pure_eq_eval_run] at hc
  exact (Game.coe_advantage_map_le_of_closeTo hc (Sum.elim (fun _ => false) id)).trans_eq <| by
    rw [PMF.toOuterMeasure_map_apply]
    exact congrArg (fun μ : PMF _ => μ.toOuterMeasure {z | bad z.2}) (eval_run_trace H _ []).symm

/-- Intermediate reduction step (not a standalone computational security theorem, #25914):
unfixed-challenge real-vs-ideal bound conditioned on an upper bound `hsqdh` on `extractSqDHAt`,
with no adversary efficiency class or reduction efficiency certificate. -/
public theorem bfrom_unfixed_sel_rand_of_sqdh_le [Fintype Salt] [DecidableEq Salt]
    [Fintype G] [DecidableEq G] {P T : ℕ}
    (g : G) (c : Fin n) (sel : Req → Fin n → BitString mLen)
    (hunit : ∀ i j : Fin n, i ≠ j → IsUnit ((j.val : ZMod q) - (i.val : ZMod q)))
    (O : BitFixingOracle (SaltedOneOfNOTDomain Salt G n) (BitString mLen) P)
    {B : SaltedOneOfNOTOnline Salt G State Req q n mLen} (hB : ∀ v, (B v).IsQueryBounded T)
    (a : Salt) (x r : ZMod q)
    (hfix : ∀ i : NonChoice n c,
      qPoint g a x (oneOfNOTReceiverMsg g (x • g) c r) i.val ∉ O.fixed)
    {eps : ℝ}
    (hsqdh :
      Pr[evalAgainstOracle O.toPMF (extractSqDHAt g c (fun req => sel req c) T a x r B)] ≤
        eps) :
    (Game.advantage (evalAgainstOracle O.toPMF (saltedOneOfNOTRealLoop g c sel a x r B))
      (evalAgainstOracle O.toPMF (saltedOneOfNOTRandLoop g c sel a x r B)) : ℝ) ≤
    2 * (T : ℝ) * eps := by
  classical
  refine (adv_real_rand_le_prob_hit g c sel O B a x r hfix).trans ?_
  refine (?_ : _ ≤ 2 * (T : ℝ) *
      Pr[evalAgainstOracle O.toPMF (extractSqDHAt g c (fun req => sel req c) T a x r B)]).trans
    (mul_le_mul_of_nonneg_left hsqdh (by positivity))
  rw [evalAgainstOracle, evalAgainstOracle, Probability.PMF.bind_apply_toReal,
    Probability.PMF.bind_apply_toReal, Finset.mul_sum]
  refine Finset.sum_le_sum fun H _ => ?_
  rw [← mul_assoc, mul_comm (2 * (T : ℝ)), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  simp only [run_bind, run_pure, ProbComp.eval_bind, ProbComp.eval_pure]
  exact (congrArg ENNReal.toReal
    (@Probability.PMF.bind_pure_decide_apply_true _ _ _
      (fun _ => Classical.propDecidable _))).trans_le
    (prob_hit_le_extractSqDHAt g c (fun req => sel req c) hunit a x r H hB)

end Helpers

end Cslib.Crypto.AIROM.SaltedOneOfNOT
