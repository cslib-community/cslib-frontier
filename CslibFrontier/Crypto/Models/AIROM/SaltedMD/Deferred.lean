/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedMD.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedMD.Coupling
import CslibFrontier.Crypto.Models.AIROM.SaltedMD.DeferredBounds
import CslibFrontier.Crypto.Models.AIROM.SaltedMD.LazyEquiv
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deferred Bad-Event Bound for Secret-IV Salted Merkle-Damgard PRF

Internal proof module completing `bfrom_saltedMDPRF_le_aux` by commuting all secret chaining-value
draws to the end of `defLoop` and applying `prob_badDraw_le`.
-/

namespace Cslib.Crypto.AIROM.SaltedMD

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

section Deferred

variable {Salt CV B State : Type} {L : ℕ}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype CV] [Nonempty CV] [DecidableEq CV]
  [Fintype B] [DecidableEq B]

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
  | pure x => intro s dom hc hbad; simpa [runAdvIdeal, runAdvDef] using hc x s rfl rfl hbad
  | query_bind q kcont ih =>
    intro s dom hc hbad
    cases q with
    | inl m =>
      rw [runAdvIdeal_query_inl, runAdvDef_query_inl, bind_assoc, bind_assoc,
        ProbComp.eval_bind, PMF.map_bind, ProbComp.eval_bind]
      exact congrArg (PMF.bind _) (funext fun i => ih i s dom hc hbad)
    | inr q =>
      rw [runAdvIdeal_query_inr, runAdvDef_query_inr]
      dsimp only
      have hbad' : (s.bad || decide (q.1 = a ∧ q.2.1 ∈ s.seen)) =
          decide (¬ s.seen.Nodup ∨ ∃ v ∈ s.seen, v ∈ updAdv a q s.advCVs) := by
        rw [hbad]
        rcases q with ⟨qa, qcv, blk⟩
        by_cases hqa : qa = a
        · refine Bool.eq_iff_iff.mpr ?_
          simp only [updAdv, hqa, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq, true_and,
            Finset.mem_insert, and_or_left, exists_or, exists_eq_right]
          exact or_assoc.trans (or_congr_right or_comm)
        · simp [updAdv, hqa]
      cases s.advTbl q with
      | some v => exact ih v _ dom hc hbad'
      | none =>
        rw [bind_assoc, bind_assoc, ProbComp.eval_bind, PMF.map_bind, ProbComp.eval_bind]
        exact congrArg (PMF.bind _) (funext fun v => ih v _ dom hc hbad')

omit [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype B] [DecidableEq B] in
private theorem uniform_bind_badDraw_eq
    (p : ProbComp (Finset (List B) × Finset CV)) (seen : List CV) (d : ℕ)
    (hge : ∀ z ∈ (ProbComp.eval p).support, d + 1 ≤ z.1.card) :
    (PMF.uniformOfFintype CV).bind (fun cv' =>
      ProbComp.eval (p >>= fun z => badDraw (z.1.card - (d + 1)) (cv' :: seen) z.2)) =
      ProbComp.eval (p >>= fun z => badDraw (z.1.card - d) seen z.2) := by
  ext o
  rw [PMF.bind_apply, tsum_fintype, ← eval_bind_uniform_comm,
    ProbComp.eval_bind, ProbComp.eval_bind, PMF.bind_apply, PMF.bind_apply]
  refine tsum_congr fun z => ?_
  by_cases hz : z ∈ (ProbComp.eval p).support
  · rw [show z.1.card - d = (z.1.card - (d + 1)) + 1 by have := hge z hz; omega]
    rfl
  · simp [show ProbComp.eval p z = 0 by simpa [PMF.mem_support_iff] using hz]

omit [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype B] in
private theorem evalPrefIdeal_bad_eq
    (tail : IdealSt Salt CV B L → ProbComp (Bool × Bool))
    (defTail : Finset (List B) → ProbComp (Finset (List B) × Finset CV)) :
    ∀ (bs p : List B) (cv : CV) (s : IdealSt Salt CV B L) (dom : Finset (List B)),
      DomEq s.dataTbl dom →
      s.bad = decide (¬ s.seen.Nodup ∨ ∃ v ∈ s.seen, v ∈ s.advCVs) →
      (∀ z ∈ (ProbComp.eval (defTail (evalPrefDef p bs dom))).support,
        evalPrefDef p bs dom ⊆ z.1) →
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
      have hnotmem : p' ∉ dom := fun h => by have := (hdom p').mpr h; simp [hp'] at this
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
      exact uniform_bind_badDraw_eq _ s.seen dom.card fun z hz => by
        have hs := (evalPrefDef_subset bs p' (insert p' dom)).1.trans (hsub z hz)
        exact Finset.card_insert_of_notMem hnotmem ▸ Finset.card_le_card hs

omit [Fintype Salt] [Nonempty Salt] [Fintype B] in
private theorem idealLoop_bad_msg (a : Salt) (k : CV)
    (B' : Salt × Option (State × CV) →
      ProbOracleComp (fun _ : OracleDom Salt CV B L => CV) ((MDMsg B L × State) ⊕ Bool))
    (rem' : ℕ) (m : MDMsg B L) (st' : State) (s₁ : IdealSt Salt CV B L) (dom : Finset (List B))
    (hdom₁ : DomEq s₁.dataTbl dom)
    (hb₁ : s₁.bad = decide (¬ s₁.seen.Nodup ∨ ∃ v ∈ s₁.seen, v ∈ s₁.advCVs))
    (ih : ∀ st s dom', DomEq s.dataTbl dom' →
      s.bad = decide (¬ s.seen.Nodup ∨ ∃ v ∈ s.seen, v ∈ s.advCVs) →
      (ProbComp.eval (idealLoop a k B' rem' st s)).map Prod.snd =
        ProbComp.eval (defLoop a B' rem' st ⟨s.advTbl, s.outTbl, dom', s.advCVs⟩ >>= fun z =>
          badDraw (z.1.card - dom'.card) s.seen z.2)) :
    (ProbComp.eval (evalMsgIdeal k m s₁ >>= fun w =>
        idealLoop a k B' rem' (some (st', w.1)) w.2)).map Prod.snd =
      ProbComp.eval ((evalMsgDef m ⟨s₁.advTbl, s₁.outTbl, dom, s₁.advCVs⟩ >>= fun w =>
        defLoop a B' rem' (some (st', w.1)) w.2) >>= fun z =>
          badDraw (z.1.card - dom.card) s₁.seen z.2) := by
  unfold evalMsgIdeal evalMsgDef
  rw [bind_assoc]
  refine evalPrefIdeal_bad_eq
    (fun s₂ => (match s₂.outTbl m with
      | some y => pure (y, s₂)
      | none => ProbComp.uniform CV >>= fun y =>
        pure (y, { s₂ with outTbl := Function.update s₂.outTbl m (some y) })) >>=
      fun w => idealLoop a k B' rem' (some (st', w.1)) w.2)
    (fun dom₁ => (match s₁.outTbl m with
      | some y => pure (y, ⟨s₁.advTbl, s₁.outTbl, dom₁, s₁.advCVs⟩)
      | none => ProbComp.uniform CV >>= fun y =>
        pure (y, ⟨s₁.advTbl, Function.update s₁.outTbl m (some y), dom₁, s₁.advCVs⟩)) >>=
      fun w => defLoop a B' rem' (some (st', w.1)) w.2)
    m.val [] k s₁ dom hdom₁ hb₁ (fun z hz => by
      rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hz
      obtain ⟨⟨y, d₂⟩, hy, h3⟩ := hz
      have hd₂ : d₂.dom = evalPrefDef [] m.val dom := by
        cases ho : s₁.outTbl m <;> simp only [ho, ProbComp.eval_pure, ProbComp.eval_bind,
          PMF.support_pure, PMF.mem_support_bind_iff, Set.mem_singleton_iff] at hy
        · obtain ⟨_, _, hv⟩ := hy
          exact congrArg DefSt.dom (Prod.mk.inj hv).2
        · exact congrArg DefSt.dom (Prod.mk.inj hy).2
      exact hd₂ ▸ defLoop_dom_subset a B' rem' (some (st', y)) d₂ z h3)
    fun s₂ ha₂ ho₂ hc₂ hd₂ hb₂ => by
    cases ho : s₁.outTbl m with
    | some y =>
      simpa only [ha₂, ho₂, ho, hc₂, pure_bind] using
        ih (some (st', y)) s₂ (evalPrefDef [] m.val dom) hd₂ hb₂
    | none =>
      rw [ho₂, ho, bind_assoc, ProbComp.eval_bind, PMF.map_bind, ProbComp.eval_bind,
        bind_assoc, ProbComp.eval_bind, PMF.bind_bind]
      exact congrArg (PMF.bind _) (funext fun y => by
        simpa only [ha₂, hc₂, pure_bind, ProbComp.eval_bind] using ih (some (st', y))
          { s₂ with outTbl := Function.update s₁.outTbl m (some y) }
          (evalPrefDef [] m.val dom) hd₂ hb₂)

omit [Fintype Salt] [Nonempty Salt] [Fintype B] in
private theorem idealLoop_bad_eq (a : Salt) (k : CV)
    (B' : Salt × Option (State × CV) →
      ProbOracleComp (fun _ : OracleDom Salt CV B L => CV) ((MDMsg B L × State) ⊕ Bool)) :
    ∀ (rem : ℕ) (st : Option (State × CV)) (s : IdealSt Salt CV B L) (dom : Finset (List B)),
      DomEq s.dataTbl dom →
      s.bad = decide (¬ s.seen.Nodup ∨ ∃ v ∈ s.seen, v ∈ s.advCVs) →
      (ProbComp.eval (idealLoop a k B' rem st s)).map Prod.snd =
        ProbComp.eval (defLoop a B' rem st ⟨s.advTbl, s.outTbl, dom, s.advCVs⟩ >>= fun z =>
          badDraw (z.1.card - dom.card) s.seen z.2)
  | rem, st, s, dom, hdom, hbad => by
    rw [idealLoop_eq, defLoop_eq', bind_assoc]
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
        exact idealLoop_bad_msg a k B' rem' p.1 p.2 s₁ dom (hd₁ ▸ hdom) hb₁
          (idealLoop_bad_eq a k B' rem')

omit [Fintype Salt] [Nonempty Salt] [Fintype CV] [Nonempty CV] [Fintype B] in
private theorem initGood {P : ℕ} (O : BitFixingOracle (OracleDom Salt CV B L) CV P)
    (a : Salt) (k : CV) (hk : k ∉ fixedCVs O a) :
    Good a k
      { tbl := oracleToOpt O, outTbl := fun _ => none
        dataTbl := Function.update (fun _ => none) [] (some k)
        seen := [k], advCVs := fixedCVs O a, bad := decide (k ∈ fixedCVs O a) }
      { advTbl := oracleToOpt O, outTbl := fun _ => none
        dataTbl := Function.update (fun _ => none) [] (some k)
        seen := [k], advCVs := fixedCVs O a, bad := decide (k ∈ fixedCVs O a) } := by
  have hnone (blk : MDBlock B L) : oracleToOpt O (a, (k, blk)) = none := by
    simp only [oracleToOpt]
    split_ifs with hf
    · have hm : k ∈ fixedCVs O a :=
        Finset.mem_image.mpr ⟨(a, (k, blk)), Finset.mem_filter.mpr ⟨hf, rfl⟩, rfl⟩
      exact absurd hm hk
    · rfl
  refine
    { rbad := decide_eq_false hk, sbad := decide_eq_false hk, outEq := rfl, dataEq := rfl
      seenEq := rfl, advEq := rfl, rootEq := by simp, nodup := List.nodup_singleton k
      dataMem := fun p _ h => by by_cases hp : p = [] <;> simp_all
      dataInj := fun p₁ p₂ _ _ _ => by by_cases h1 : p₁ = [] <;> by_cases h2 : p₂ = [] <;> simp_all
      dataPrefix := fun _ _ h => by simp at h, outDom := fun _ h => by simp at h
      tblAgree := fun _ _ => rfl, disjoint := fun _ hc => (List.mem_singleton.mp hc) ▸ hk
      advAvoid := fun q hq hqa => by
        simp only [oracleToOpt] at hq
        split_ifs at hq with hf
        · exact Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hf, hqa⟩, rfl⟩
        · simp at hq
      tblData := fun p _ _ hp => by by_cases h0 : p = [] <;> simp_all
      tblOut := fun m _ hm => by
        by_cases h0 : m.val = []
        · rw [h0] at hm
          exact (Option.some.inj (by simpa using hm)) ▸ hnone _
        · simp_all }

private theorem bfrom_real_eq_lazy {P q : ℕ} (O : BitFixingOracle (OracleDom Salt CV B L) CV P)
    (B' : Salt × Option (State × CV) →
      ProbOracleComp (fun _ : OracleDom Salt CV B L => CV) ((MDMsg B L × State) ⊕ Bool)) :
    bfromGame O (saltedMDRealExp L q) B' =
      (PMF.uniformOfFintype Salt).bind fun a =>
        ((PMF.uniformOfFintype CV).bind fun k =>
          ProbComp.eval (realLoop a k B' q none
            { tbl := oracleToOpt O, outTbl := fun _ => none
              dataTbl := Function.update (fun _ => none) [] (some k)
              seen := [k], advCVs := fixedCVs O a, bad := decide (k ∈ fixedCVs O a) })).map
          Prod.fst := by
  simp only [bfromGame, evalAgainstOracle, saltedMDRealExp, AdaptivePRF.saltedPrfRealExperiment,
    run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
  rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun a => ?_)
  rw [PMF.map_bind, PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun k => ?_)
  rw [← completeTbl_oracleToOpt O]
  let initR : RealSt Salt CV B L :=
    { tbl := oracleToOpt O, outTbl := fun _ => none
      dataTbl := Function.update (fun _ => none) [] (some k)
      seen := [k], advCVs := fixedCVs O a, bad := decide (k ∈ fixedCVs O a) }
  exact (eval_realLoop_eq a k B' q none initR fun _ hH =>
    ⟨fun x v hx => completeTbl_support_of_some _ x v hx hH,
     fun p _ hp => by by_cases h0 : p = [] <;> simp_all [initR],
     fun _ _ h => by simp [initR] at h⟩).symm

private theorem bfrom_ideal_eq_lazy {P q : ℕ} (O : BitFixingOracle (OracleDom Salt CV B L) CV P)
    (B' : Salt × Option (State × CV) →
      ProbOracleComp (fun _ : OracleDom Salt CV B L => CV) ((MDMsg B L × State) ⊕ Bool)) :
    bfromGame O (saltedMDIdealExp L q) B' =
      (PMF.uniformOfFintype Salt).bind fun a =>
        ((PMF.uniformOfFintype CV).bind fun k =>
          ProbComp.eval (idealLoop a k B' q none
            { advTbl := oracleToOpt O, outTbl := fun _ => none
              dataTbl := Function.update (fun _ => none) [] (some k)
              seen := [k], advCVs := fixedCVs O a, bad := decide (k ∈ fixedCVs O a) })).map
          Prod.fst := by
  simp only [bfromGame, evalAgainstOracle, saltedMDIdealExp, AdaptivePRF.saltedPrfRandExperiment,
    run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
  rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun a => ?_)
  rw [PMF.map_bind]
  symm
  refine (congrArg (PMF.bind _) (funext fun k => ?_)).trans (PMF.bind_const _ _)
  rw [← completeTbl_oracleToOpt O, ← completeTbl_none (α := MDMsg B L) (CV := CV)]
  exact eval_idealLoop_eq a k B' q none _

omit [Fintype Salt] [Nonempty Salt] [Fintype B] in
private theorem idealLoop_uniform_bad_eq {P q T : ℕ}
    (O : BitFixingOracle (OracleDom Salt CV B L) CV P)
    (B' : Salt × Option (State × CV) →
      ProbOracleComp (fun _ : OracleDom Salt CV B L => CV) ((MDMsg B L × State) ⊕ Bool))
    (hB : ∀ c, (B' c).IsQueryBounded T) (a : Salt) :
    (((PMF.uniformOfFintype CV).bind fun k =>
      ProbComp.eval (idealLoop a k B' q none
        { advTbl := oracleToOpt O, outTbl := fun _ => none
          dataTbl := Function.update (fun _ => none) [] (some k)
          seen := [k], advCVs := fixedCVs O a, bad := decide (k ∈ fixedCVs O a) })).map
      Prod.snd true) =
    ProbComp.eval (defLoop a B' q none
      ⟨oracleToOpt O, fun _ => none, {[]}, fixedCVs O a⟩ >>= fun z => badDraw z.1.card [] z.2)
      true := by
  let d₀ : DefSt Salt CV B L := ⟨oracleToOpt O, fun _ => none, {[]}, fixedCVs O a⟩
  rw [PMF.map_bind]
  refine congrFun (congrArg DFunLike.coe ?_) true
  refine (congrArg (PMF.bind _) (funext fun k =>
    idealLoop_bad_eq a k B' q none _ {[]} (fun p => by by_cases hp : p = [] <;> simp [hp])
      (by simp))).trans ?_
  simpa [Finset.card_singleton, d₀] using
    uniform_bind_badDraw_eq (defLoop a B' q none d₀) [] 0 fun z hz => by
      have hc := Finset.card_le_card (defLoop_bounds a hB q none d₀ z hz).1
      simpa [d₀] using hc

omit [Fintype Salt] [Nonempty Salt] [Fintype B] in
private theorem saltedMDPRF_perSalt_le {P q T : ℕ}
    (O : BitFixingOracle (OracleDom Salt CV B L) CV P)
    (B' : Salt × Option (State × CV) →
      ProbOracleComp (fun _ : OracleDom Salt CV B L => CV) ((MDMsg B L × State) ⊕ Bool))
    (hB : ∀ c, (B' c).IsQueryBounded T) (a : Salt) :
    (Game.advantage
      (((PMF.uniformOfFintype CV).bind fun k =>
        ProbComp.eval (realLoop a k B' q none
          { tbl := oracleToOpt O, outTbl := fun _ => none
            dataTbl := Function.update (fun _ => none) [] (some k)
            seen := [k], advCVs := fixedCVs O a, bad := decide (k ∈ fixedCVs O a) })).map
        Prod.fst)
      (((PMF.uniformOfFintype CV).bind fun k =>
        ProbComp.eval (idealLoop a k B' q none
          { advTbl := oracleToOpt O, outTbl := fun _ => none
            dataTbl := Function.update (fun _ => none) [] (some k)
            seen := [k], advCVs := fixedCVs O a, bad := decide (k ∈ fixedCVs O a) })).map
        Prod.fst) : ℝ) ≤
    (((q * L + 1) * ((fixedCVs O a).card + (q + 1) * T) + (q * L + 1).choose 2 : ℕ) : ℝ) /
      (Fintype.card CV : ℝ) := by
  have hCV : (0 : ℝ) < Fintype.card CV := by exact_mod_cast Fintype.card_pos (α := CV)
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability]
  refine (abs_fst_sub_le_of_eq_on_false _ _ fun o => ?_).trans ?_
  · rw [PMF.bind_apply, PMF.bind_apply]
    refine tsum_congr fun k => congrArg (_ * ·) ?_
    by_cases hk : k ∈ fixedCVs O a
    · exact (realLoop_bad_true a k B' q none _ (decide_eq_true hk) o).trans
        (idealLoop_bad_true a k B' q none _ (decide_eq_true hk) o).symm
    · exact realLoop_eq_ideal_on_false a k B' q none _ _ (initGood O a k hk) o
  · rw [idealLoop_uniform_bad_eq O B' hB a]
    let d₀ : DefSt Salt CV B L := ⟨oracleToOpt O, fun _ => none, {[]}, fixedCVs O a⟩
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    rw [ProbComp.eval_bind]
    refine Probability.PMF.bind_apply_le_on_support _ fun z hz => ?_
    obtain ⟨_, hdC, haC⟩ := defLoop_bounds a hB q none d₀ z hz
    have h1 : z.1.card ≤ q * L + 1 := by simpa [d₀, Nat.add_comm] using hdC
    have hnat := Nat.add_le_add (Nat.mul_le_mul h1 haC) (Nat.choose_le_choose 2 h1)
    have hb := (prob_badDraw_le z.1.card [] z.2 List.nodup_nil (by simp)).trans
      (div_le_div_of_nonneg_right
        (by simpa only [List.length_nil, zero_add] using (Nat.cast_le (α := ℝ)).mpr hnat) hCV.le)
    exact (ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)).symm.le.trans
      (ENNReal.ofReal_le_ofReal hb)

/-- Unconditional `(P, T)`-`BF-ROM` bound for secret-IV salted length-padded Merkle-Damgard PRF. -/
public theorem bfrom_saltedMDPRF_le_aux
    {P q T : ℕ} (O : BitFixingOracle (OracleDom Salt CV B L) CV P)
    (B' : Salt × Option (State × CV) →
      ProbOracleComp (fun _ : OracleDom Salt CV B L => CV) ((MDMsg B L × State) ⊕ Bool))
    (hB : ∀ c, (B' c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (saltedMDRealExp L q) B')
      (bfromGame O (saltedMDIdealExp L q) B') : ℝ) ≤
      ((q * L + 1 : ℕ) : ℝ) * (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card CV : ℝ)) +
        (((q * L + 1) * ((q + 1) * T) + (q * L + 1).choose 2 : ℕ) : ℝ) /
          (Fintype.card CV : ℝ) := by
  have hSalt : (0 : ℝ) < Fintype.card Salt := by exact_mod_cast Fintype.card_pos (α := Salt)
  rw [bfrom_real_eq_lazy O B', bfrom_ideal_eq_lazy O B', Game.coe_advantage,
    Game.coe_succProbability, Game.coe_succProbability,
    Probability.PMF.uniformOfFintype_bind_apply_toReal,
    Probability.PMF.uniformOfFintype_bind_apply_toReal,
    ← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hSalt]
  refine (div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun a _ => saltedMDPRF_perSalt_le O B' hB a)) hSalt.le).trans ?_
  rw [← Finset.sum_div, div_div, mul_comm (Fintype.card CV : ℝ)]
  have hsum : ∑ a : Salt, (((q * L + 1) * ((fixedCVs O a).card + (q + 1) * T) +
      (q * L + 1).choose 2 : ℕ) : ℝ) =
      ((q * L + 1 : ℕ) : ℝ) * (∑ a : Salt, ((fixedCVs O a).card : ℝ)) +
      (Fintype.card Salt : ℝ) *
        (((q * L + 1) * ((q + 1) * T) + (q * L + 1).choose 2 : ℕ) : ℝ) := by
    push_cast
    simp_rw [mul_add, add_assoc]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  rw [hsum, add_div, mul_div_mul_left _ _ hSalt.ne']
  gcongr
  exact_mod_cast sum_card_fixedCVs_le O

end Deferred

end Cslib.Crypto.AIROM.SaltedMD
