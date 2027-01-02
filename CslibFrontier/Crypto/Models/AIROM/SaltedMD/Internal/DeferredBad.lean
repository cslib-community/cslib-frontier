/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedMD.Internal.DeferredBounds
import CslibFrontier.Languages.Probabilistic.UniformComm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Uniform

/-!
# Deferred-Bad Commutation for Secret-IV Salted Merkle-Damgard

Internal proof module (not re-exported by `SaltedMD`) proving that the bad-event marginal of
`idealLoop` equals running `defLoop` and then sampling all secret chaining values via `badDraw`.
Cross-module theorems are stated in terms of `Pr[...]`, without exposing `ProbComp.eval`,
`PMF`, or `ENNReal`.
-/

namespace Cslib.Crypto.AIROM.SaltedMD

open Cslib.Probability Cslib.ProbOracleComp
open scoped Probability

section DeferredBad

variable {Salt CV B State : Type} {L : ℕ}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype CV] [Nonempty CV] [DecidableEq CV]
  [Fintype B] [DecidableEq B]

omit [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype B] [DecidableEq B] in
private theorem uniform_bind_badDraw_pmf
    (p : ProbComp (Finset (List B) × Finset CV)) (seen : List CV) (d : ℕ)
    (hge : ∀ z ∈ p.support, d + 1 ≤ z.1.card) :
    (PMF.uniformOfFintype CV).bind (fun cv' =>
      ProbComp.eval (p >>= fun z => badDraw (z.1.card - (d + 1)) (cv' :: seen) z.2)) =
      ProbComp.eval (p >>= fun z => badDraw (z.1.card - d) seen z.2) := by
  ext o
  rw [PMF.bind_apply, tsum_fintype, ← ProbComp.eval_bind_uniform_comm,
    ProbComp.eval_bind, ProbComp.eval_bind, PMF.bind_apply, PMF.bind_apply]
  refine tsum_congr fun z => ?_
  by_cases hz : z ∈ (ProbComp.eval p).support
  · rw [show z.1.card - d = (z.1.card - (d + 1)) + 1 by
      have := hge z (ProbComp.support_eval p ▸ hz)
      omega]
    rfl
  · simp [show ProbComp.eval p z = 0 by simpa [PMF.mem_support_iff] using hz]

omit [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype B] [DecidableEq B] in
/-- Commutes one uniform chaining-value draw into the terminal `badDraw` step of a deferred run. -/
public theorem uniform_bind_badDraw_eq
    (p : ProbComp (Finset (List B) × Finset CV)) (seen : List CV) (d : ℕ)
    (hge : ∀ z ∈ p.support, d + 1 ≤ z.1.card) :
    Pr[ProbComp.uniform CV >>= fun cv' =>
        p >>= fun z => badDraw (z.1.card - (d + 1)) (cv' :: seen) z.2] =
      Pr[p >>= fun z => badDraw (z.1.card - d) seen z.2] := by
  rw [ProbComp.eval_bind, ProbComp.eval_uniform]
  exact congrArg (fun q : PMF Bool => (q true).toReal) (uniform_bind_badDraw_pmf p seen d hge)

omit [Fintype Salt] [Nonempty Salt] [Fintype B] in
private theorem runAdvIdeal_bad_eq (a : Salt) {α : Type}
    (p : ProbOracleComp (fun _ : OracleDom Salt CV B L => CV) α)
    (contS : α → IdealSt Salt CV B L → ProbComp (Bool × Bool))
    (contD : α → DefSt Salt CV B L → ProbComp Bool) :
    ∀ (s : IdealSt Salt CV B L) (dom : Finset (List B)),
      (∀ x s₁, s₁.dataTbl = s.dataTbl → s₁.seen = s.seen →
        s₁.bad = decide (¬ s₁.seen.Nodup ∨ ∃ v ∈ s₁.seen, v ∈ s₁.advCVs) →
        (ProbComp.eval (contS x s₁)).map Prod.snd =
          ProbComp.eval (contD x ⟨s₁.advTbl, s₁.outTbl, dom, s₁.advCVs⟩)) →
      s.bad = decide (¬ s.seen.Nodup ∨ ∃ v ∈ s.seen, v ∈ s.advCVs) →
      (ProbComp.eval (runAdvIdeal a p s >>= fun z => contS z.1 z.2)).map Prod.snd =
        ProbComp.eval (runAdvDef a p ⟨s.advTbl, s.outTbl, dom, s.advCVs⟩ >>= fun z =>
          contD z.1 z.2) := by
  induction p using OracleComp.induction with
  | pure x =>
    intro s dom hc hbad
    simpa [runAdvIdeal, runAdvDef] using hc x s rfl rfl hbad
  | query_bind q kcont ih =>
    intro s dom hc hbad
    cases q with
    | inl m =>
      rw [runAdvIdeal_query_inl, runAdvDef_query_inl, bind_assoc, bind_assoc,
        ProbComp.eval_bind, PMF.map_bind, ProbComp.eval_bind]
      exact congrArg (PMF.bind _) (funext fun i => ih i s dom hc hbad)
    | inr q =>
      rcases q with ⟨qa, qcv, blk⟩
      rw [runAdvIdeal_query_inr, runAdvDef_query_inr]
      dsimp only
      have hbad' : (s.bad || decide (qa = a ∧ qcv ∈ s.seen)) =
          decide (¬ s.seen.Nodup ∨ ∃ v ∈ s.seen, v ∈ updAdv a (qa, (qcv, blk)) s.advCVs) := by
        rw [hbad]
        by_cases hqa : qa = a
        · refine Bool.eq_iff_iff.mpr ?_
          simp only [updAdv, hqa, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq, true_and,
            Finset.mem_insert, and_or_left, exists_or, exists_eq_right]
          exact or_assoc.trans (or_congr_right or_comm)
        · simp [updAdv, hqa]
      cases s.advTbl (qa, (qcv, blk)) with
      | some v => exact ih v _ dom hc hbad'
      | none =>
        rw [bind_assoc, bind_assoc, ProbComp.eval_bind, PMF.map_bind, ProbComp.eval_bind]
        exact congrArg (PMF.bind _) (funext fun v => ih v _ dom hc hbad')

omit [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype B] in
private theorem evalPrefIdeal_bad_eq
    (tail : IdealSt Salt CV B L → ProbComp (Bool × Bool))
    (defTail : Finset (List B) → ProbComp (Finset (List B) × Finset CV)) :
    ∀ (bs p : List B) (cv : CV) (s : IdealSt Salt CV B L) (dom : Finset (List B)),
      DomEq s.dataTbl dom →
      s.bad = decide (¬ s.seen.Nodup ∨ ∃ v ∈ s.seen, v ∈ s.advCVs) →
      (∀ z ∈ (defTail (evalPrefDef p bs dom)).support, evalPrefDef p bs dom ⊆ z.1) →
      (∀ s₁, s₁.advTbl = s.advTbl → s₁.outTbl = s.outTbl → s₁.advCVs = s.advCVs →
        DomEq s₁.dataTbl (evalPrefDef p bs dom) →
        s₁.bad = decide (¬ s₁.seen.Nodup ∨ ∃ v ∈ s₁.seen, v ∈ s₁.advCVs) →
        (ProbComp.eval (tail s₁)).map Prod.snd =
          ProbComp.eval (defTail (evalPrefDef p bs dom) >>= fun z =>
            badDraw (z.1.card - (evalPrefDef p bs dom).card) s₁.seen z.2)) →
      (ProbComp.eval (evalPrefIdeal p cv bs s >>= fun z => tail z.2)).map Prod.snd =
        ProbComp.eval (defTail (evalPrefDef p bs dom) >>= fun z =>
          badDraw (z.1.card - dom.card) s.seen z.2)
  | [], _, _, s, dom, hdom, hbad, _, hc => by
    simpa [evalPrefIdeal, evalPrefDef] using hc s rfl rfl rfl hdom hbad
  | b :: bs, p, cv, s, dom, hdom, hbad, hsub, hc => by
    set p' := p ++ [b]
    unfold evalPrefIdeal evalPrefDef
    dsimp only
    cases hp' : s.dataTbl p' with
    | some cv' =>
      have heq : evalPrefDef p (b :: bs) dom = evalPrefDef p' bs dom := by
        simp [evalPrefDef, p', Finset.insert_eq_of_mem ((hdom p').mp (by simp [hp']))]
      exact (evalPrefIdeal_bad_eq tail defTail bs p' cv' s dom hdom hbad
        (heq ▸ hsub) (heq ▸ hc)).trans (congrArg (fun d =>
          ProbComp.eval (defTail d >>= fun z => badDraw (z.1.card - dom.card) s.seen z.2))
          heq.symm)
    | none =>
      have hnotmem : p' ∉ dom := fun h => by
        have := (hdom p').mpr h
        simp [hp'] at this
      have hdom' (cv' : CV) : DomEq (Function.update s.dataTbl p' (some cv')) (insert p' dom) :=
        fun q => by by_cases hq : q = p' <;> simp [hq, hdom q]
      have hbad' (cv' : CV) :
          (s.bad || decide (cv' ∈ s.seen ∨ cv' ∈ s.advCVs)) =
            decide (¬ (cv' :: s.seen).Nodup ∨ ∃ v ∈ cv' :: s.seen, v ∈ s.advCVs) := by
        rw [hbad]
        refine Bool.eq_iff_iff.mpr ?_
        simp only [Bool.or_eq_true, decide_eq_true_eq, List.nodup_cons, List.mem_cons,
          not_and_or, not_not, exists_eq_or_imp, or_assoc, or_left_comm, or_comm]
      rw [bind_assoc, ProbComp.eval_bind, PMF.map_bind, ProbComp.eval_uniform]
      refine (congrArg (PMF.bind _) (funext fun cv' =>
        evalPrefIdeal_bad_eq tail defTail bs p' cv'
          { s with
            dataTbl := Function.update s.dataTbl p' (some cv')
            seen := cv' :: s.seen
            bad := s.bad || decide (cv' ∈ s.seen ∨ cv' ∈ s.advCVs) }
          (insert p' dom) (hdom' cv') (hbad' cv') hsub hc)).trans ?_
      rw [Finset.card_insert_of_notMem hnotmem]
      exact uniform_bind_badDraw_pmf _ s.seen dom.card fun z hz => by
        have hs := (evalPrefDef_subset bs p' (insert p' dom)).1.trans (hsub z hz)
        exact Finset.card_insert_of_notMem hnotmem ▸ Finset.card_le_card hs

private theorem map_snd_eq_of_prob_eq {p : ProbComp (Bool × Bool)} {q : ProbComp Bool}
    (h : Pr[p >>= fun z => pure z.2] = Pr[q]) :
    (ProbComp.eval p).map Prod.snd = ProbComp.eval q := by
  have he : ProbComp.eval (p >>= fun z => pure z.2) = (ProbComp.eval p).map Prod.snd := by
    rw [ProbComp.eval_bind]
    simp only [ProbComp.eval_pure]
    rfl
  refine Probability.PMF.ext_bool ?_
  rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), ← he]
  exact h

private noncomputable def outTailIdeal (a : Salt) (k : CV)
    (B' : Salt × Option (State × CV) →
      ProbOracleComp (fun _ : OracleDom Salt CV B L => CV) ((MDMsg B L × State) ⊕ Bool))
    (rem' : ℕ) (m : MDMsg B L) (st' : State) (s₂ : IdealSt Salt CV B L) : ProbComp (Bool × Bool) :=
  (match s₂.outTbl m with
    | some y => pure (y, s₂)
    | none => ProbComp.uniform CV >>= fun y =>
      pure (y, { s₂ with outTbl := Function.update s₂.outTbl m (some y) })) >>=
    fun w => idealLoop a k B' rem' (some (st', w.1)) w.2

private noncomputable def outTailDef (a : Salt)
    (B' : Salt × Option (State × CV) →
      ProbOracleComp (fun _ : OracleDom Salt CV B L => CV) ((MDMsg B L × State) ⊕ Bool))
    (rem' : ℕ) (m : MDMsg B L) (st' : State) (s₁ : IdealSt Salt CV B L) (dom₁ : Finset (List B)) :
    ProbComp (Finset (List B) × Finset CV) :=
  (match s₁.outTbl m with
    | some y => pure (y, ⟨s₁.advTbl, s₁.outTbl, dom₁, s₁.advCVs⟩)
    | none => ProbComp.uniform CV >>= fun y =>
      pure (y, ⟨s₁.advTbl, Function.update s₁.outTbl m (some y), dom₁, s₁.advCVs⟩)) >>=
    fun w => defLoop a B' rem' (some (st', w.1)) w.2

omit [Fintype Salt] [Nonempty Salt] [Fintype B] in
private theorem outTail_bad_eq (a : Salt) (k : CV)
    (B' : Salt × Option (State × CV) →
      ProbOracleComp (fun _ : OracleDom Salt CV B L => CV) ((MDMsg B L × State) ⊕ Bool))
    (rem' : ℕ) (m : MDMsg B L) (st' : State)
    (s₁ s₂ : IdealSt Salt CV B L) (dom₁ : Finset (List B))
    (ha₂ : s₂.advTbl = s₁.advTbl) (ho₂ : s₂.outTbl = s₁.outTbl) (hc₂ : s₂.advCVs = s₁.advCVs)
    (hd₂ : DomEq s₂.dataTbl dom₁)
    (hb₂ : s₂.bad = decide (¬ s₂.seen.Nodup ∨ ∃ v ∈ s₂.seen, v ∈ s₂.advCVs))
    (ih : ∀ y s',
      DomEq s'.dataTbl dom₁ →
      s'.bad = decide (¬ s'.seen.Nodup ∨ ∃ v ∈ s'.seen, v ∈ s'.advCVs) →
      (ProbComp.eval (idealLoop a k B' rem' (some (st', y)) s')).map Prod.snd =
        ProbComp.eval (defLoop a B' rem' (some (st', y))
          ⟨s'.advTbl, s'.outTbl, dom₁, s'.advCVs⟩ >>= fun z =>
            badDraw (z.1.card - dom₁.card) s'.seen z.2)) :
    (ProbComp.eval (outTailIdeal a k B' rem' m st' s₂)).map Prod.snd =
    ProbComp.eval (outTailDef a B' rem' m st' s₁ dom₁ >>=
      fun z => badDraw (z.1.card - dom₁.card) s₂.seen z.2) := by
  unfold outTailIdeal outTailDef
  cases ho : s₁.outTbl m with
  | some y =>
    simpa only [ha₂, ho₂, ho, hc₂, pure_bind] using ih y s₂ hd₂ hb₂
  | none =>
    rw [ho₂, ho, bind_assoc, ProbComp.eval_bind, PMF.map_bind, ProbComp.eval_bind,
      bind_assoc, ProbComp.eval_bind, PMF.bind_bind]
    exact congrArg (PMF.bind _) (funext fun y => by
      simpa only [ha₂, hc₂, pure_bind, ProbComp.eval_bind] using
        ih y { s₂ with outTbl := Function.update s₁.outTbl m (some y) } hd₂ hb₂)

omit [Fintype Salt] [Nonempty Salt] [Fintype B] in
/-- The bad-event marginal of `idealLoop` equals running `defLoop` followed by `badDraw`. -/
public theorem idealLoop_bad_eq (a : Salt) (k : CV)
    (B' : Salt × Option (State × CV) →
      ProbOracleComp (fun _ : OracleDom Salt CV B L => CV) ((MDMsg B L × State) ⊕ Bool)) :
    ∀ (rem : ℕ) (st : Option (State × CV)) (s : IdealSt Salt CV B L) (dom : Finset (List B)),
      DomEq s.dataTbl dom →
      s.bad = decide (¬ s.seen.Nodup ∨ ∃ v ∈ s.seen, v ∈ s.advCVs) →
      Pr[idealLoop a k B' rem st s >>= fun z => pure z.2] =
        Pr[defLoop a B' rem st ⟨s.advTbl, s.outTbl, dom, s.advCVs⟩ >>= fun z =>
          badDraw (z.1.card - dom.card) s.seen z.2]
  | rem, st, s, dom, hdom, hbad => by
    refine congrArg (fun q : PMF Bool => (q true).toReal) ?_
    have hlhs : ProbComp.eval (idealLoop a k B' rem st s >>= fun z => pure z.2) =
        (ProbComp.eval (idealLoop a k B' rem st s)).map Prod.snd := by
      rw [ProbComp.eval_bind]
      simp only [ProbComp.eval_pure]
      rfl
    rw [hlhs, idealLoop_eq, defLoop_eq', bind_assoc]
    clear hlhs
    refine runAdvIdeal_bad_eq a (B' (a, st))
      (fun resp s₁ => match resp, rem with
        | Sum.inr b, _ => pure (b, s₁.bad)
        | Sum.inl _, 0 => pure (false, s₁.bad)
        | Sum.inl (m, st'), rem₀ + 1 =>
          evalMsgIdeal k m s₁ >>= fun w => idealLoop a k B' rem₀ (some (st', w.1)) w.2)
      (fun resp d₁ => (match resp, rem with
        | Sum.inr _, _ => pure (d₁.dom, d₁.advCVs)
        | Sum.inl _, 0 => pure (d₁.dom, d₁.advCVs)
        | Sum.inl (m, st'), rem₀ + 1 =>
          evalMsgDef m d₁ >>= fun w => defLoop a B' rem₀ (some (st', w.1)) w.2) >>=
        fun z => badDraw (z.1.card - dom.card) s.seen z.2)
      s dom (fun resp s₁ hd₁ hs₁ hb₁ => ?_) hbad
    cases resp with
    | inr _ => simp [ProbComp.eval_pure, badDraw, hb₁, hs₁]
    | inl p =>
      cases rem with
      | zero => simp [ProbComp.eval_pure, badDraw, hb₁, hs₁]
      | succ rem' =>
        dsimp only
        rw [← hs₁]
        unfold evalMsgIdeal evalMsgDef
        rw [bind_assoc]
        refine evalPrefIdeal_bad_eq (outTailIdeal a k B' rem' p.1 p.2)
          (outTailDef a B' rem' p.1 p.2 s₁) p.1.val [] k s₁ dom (hd₁ ▸ hdom) hb₁ ?_ ?_
        · intro z hz
          unfold outTailDef at hz
          obtain ⟨⟨y, d₂⟩, hy, h3⟩ := OracleComp.mem_supportWith_bind_iff.mp hz
          have hd₂ : d₂.dom = evalPrefDef [] p.1.val dom := by
            cases ho : s₁.outTbl p.1 <;>
              simp only [ho, OracleComp.supportWith_pure, OracleComp.mem_supportWith_bind_iff,
                Set.mem_singleton_iff] at hy
            · exact congrArg DefSt.dom (Prod.mk.inj hy.choose_spec.2).2
            · exact congrArg DefSt.dom (Prod.mk.inj hy).2
          exact hd₂ ▸ defLoop_dom_subset a B' rem' (some (p.2, y)) d₂ z h3
        · intro s₂ ha₂ ho₂ hc₂ hd₂ hb₂
          exact outTail_bad_eq a k B' rem' p.1 p.2 s₁ s₂ _ ha₂ ho₂ hc₂ hd₂ hb₂
            fun y s' hd' hb' =>
              map_snd_eq_of_prob_eq (idealLoop_bad_eq a k B' rem' (some (p.2, y)) s' _ hd' hb')

end DeferredBad

end Cslib.Crypto.AIROM.SaltedMD
