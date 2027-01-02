/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedMD.LazyOracle
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformEval

/-!
# Exact Distribution Equivalence for Lazy Salted Merkle-Damgard Loops

Internal proof module showing that `realLoop` and `idealLoop` match the `completeTbl`
oracle semantics of `saltedMDRealExp` and `saltedMDIdealExp`.
-/

namespace Cslib.Crypto.AIROM.SaltedMD

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

section Equiv

variable {Salt CV B State : Type} {L : ℕ}
  [Fintype Salt] [DecidableEq Salt]
  [Fintype CV] [Nonempty CV] [DecidableEq CV]
  [Fintype B] [DecidableEq B]

/-! ### Exact Equivalence of Lazy Loops with `completeTbl` -/

/-- Support invariant for `RealSt`. -/
@[expose] public def RealInv (a : Salt) (k : CV)
    (H : OracleDom Salt CV B L → CV) (r : RealSt Salt CV B L) : Prop :=
  (∀ x v, r.tbl x = some v → H x = v) ∧
  (∀ p cv, r.dataTbl p = some cv → mdFold H a k (p.map .data) = cv) ∧
  (∀ m y, r.outTbl m = some y → saltedMDEval H a k m = y)

private theorem realInv_update_tbl {a : Salt} {k : CV} {r : RealSt Salt CV B L}
    {q : OracleDom Salt CV B L} {v : CV} (hq : r.tbl q = none)
    (hinv : ∀ H ∈ (completeTbl r.tbl).support, RealInv a k H r)
    {H : OracleDom Salt CV B L → CV}
    (hH : H ∈ (completeTbl (Function.update r.tbl q (some v))).support) :
    RealInv a k H { r with tbl := Function.update r.tbl q (some v) } ∧ H q = v := by
  obtain ⟨hHo, hHq⟩ := support_of_support_update r.tbl hq hH
  obtain ⟨h1, h2, h3⟩ := hinv H hHo
  refine ⟨⟨fun x w hx => ?_, h2, h3⟩, hHq⟩
  by_cases hxq : x = q
  · subst hxq; simp only [Function.update_self, Option.some.injEq] at hx; exact hx ▸ hHq
  · exact h1 x w (by simpa [Function.update_of_ne hxq] using hx)

private theorem bind_runAdvReal_eq (a : Salt) (k : CV) {α : Type}
    (p : ProbOracleComp (fun _ : OracleDom Salt CV B L => CV) α)
    (cont : α → RealSt Salt CV B L → PMF Bool) (rhs : α → (OracleDom Salt CV B L → CV) → PMF Bool)
    (hcont : ∀ x r', (∀ H ∈ (completeTbl r'.tbl).support, RealInv a k H r') →
      cont x r' = (completeTbl r'.tbl).bind (rhs x)) :
    ∀ r : RealSt Salt CV B L, (∀ H ∈ (completeTbl r.tbl).support, RealInv a k H r) →
      (ProbComp.eval (runAdvReal a p r)).bind (fun z => cont z.1 z.2) =
        (completeTbl r.tbl).bind fun H =>
          (ProbComp.eval (p.run fun q => pure (H q))).bind fun x => rhs x H := by
  induction p using OracleComp.induction with
  | pure x => intro r hinv; simpa [runAdvReal, ProbComp.eval_pure] using hcont x r hinv
  | query_bind q kcont ih =>
    intro r hinv
    cases q with
    | inl m =>
      rw [runAdvReal_query_inl, ProbComp.eval_bind, PMF.bind_bind]
      simp_rw [ih _ r hinv]
      rw [PMF.bind_comm]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun H _ => ?_
      change _ = (ProbComp.eval (ProbOracleComp.run (OracleComp.query (Sum.inl m) >>= kcont)
        fun q => pure (H q))).bind _
      simp [run, OracleComp.interpret_bind, OracleComp.interpret_query, ProbComp.unifFin,
        ProbComp.eval_bind, PMF.bind_bind]
    | inr q =>
      rw [runAdvReal_query_inr]
      dsimp only
      cases hq : r.tbl q with
      | some v =>
        dsimp only
        rw [ih v { r with bad := r.bad || decide (q.1 = a ∧ q.2.1 ∈ r.seen)
                          advCVs := updAdv a q r.advCVs } hinv]
        refine Probability.PMF.bind_congr_on_support _ _ _ fun H hH => ?_
        change _ = (ProbComp.eval (ProbOracleComp.run (OracleComp.query (Sum.inr q) >>= kcont)
          fun q => pure (H q))).bind _
        simp [run, OracleComp.interpret_bind, OracleComp.interpret_query,
          (hinv H hH).1 q v hq]
      | none =>
        dsimp only
        rw [ProbComp.eval_bind, PMF.bind_bind, ProbComp.eval_uniform]
        have hstep (v : CV) := ih v
          { r with
            tbl := Function.update r.tbl q (some v)
            bad := r.bad || decide (q.1 = a ∧ q.2.1 ∈ r.seen)
            advCVs := updAdv a q r.advCVs }
          (fun H hH => (realInv_update_tbl hq hinv hH).1)
        refine (congrArg (PMF.bind _) (funext hstep)).trans ?_
        rw [← completeTbl_bind_update_none r.tbl hq, PMF.bind_bind]
        refine Probability.PMF.bind_congr_on_support _ _ _ fun v _ =>
          Probability.PMF.bind_congr_on_support _ _ _ fun H hH => ?_
        change _ = (ProbComp.eval (ProbOracleComp.run (OracleComp.query (Sum.inr q) >>= kcont)
          fun q => pure (H q))).bind _
        simp [run, OracleComp.interpret_bind, OracleComp.interpret_query,
          completeTbl_support_of_some _ q v (by simp) hH]

private theorem bind_runAdvIdeal_eq (a : Salt) {α : Type}
    (p : ProbOracleComp (fun _ : OracleDom Salt CV B L => CV) α)
    (cont : α → IdealSt Salt CV B L → PMF Bool)
    (rhs : α → (OracleDom Salt CV B L → CV) → PMF Bool) :
    ∀ s : IdealSt Salt CV B L,
      (∀ x s', s'.outTbl = s.outTbl → cont x s' = (completeTbl s'.advTbl).bind (rhs x)) →
      (ProbComp.eval (runAdvIdeal a p s)).bind (fun z => cont z.1 z.2) =
        (completeTbl s.advTbl).bind fun H =>
          (ProbComp.eval (p.run fun q => pure (H q))).bind fun x => rhs x H := by
  induction p using OracleComp.induction with
  | pure x => intro s hc; simpa [runAdvIdeal, ProbComp.eval_pure] using hc x s rfl
  | query_bind q kcont ih =>
    intro s hc
    cases q with
    | inl m =>
      rw [runAdvIdeal_query_inl, ProbComp.eval_bind, PMF.bind_bind]
      simp_rw [ih _ s hc]
      rw [PMF.bind_comm]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun H _ => ?_
      change _ = (ProbComp.eval (ProbOracleComp.run (OracleComp.query (Sum.inl m) >>= kcont)
        fun q => pure (H q))).bind _
      simp [run, OracleComp.interpret_bind, OracleComp.interpret_query, ProbComp.unifFin,
        ProbComp.eval_bind, PMF.bind_bind]
    | inr q =>
      rw [runAdvIdeal_query_inr]
      dsimp only
      cases hq : s.advTbl q with
      | some v =>
        dsimp only
        rw [ih v { s with bad := s.bad || decide (q.1 = a ∧ q.2.1 ∈ s.seen)
                          advCVs := updAdv a q s.advCVs } hc]
        refine Probability.PMF.bind_congr_on_support _ _ _ fun H hH => ?_
        change _ = (ProbComp.eval (ProbOracleComp.run (OracleComp.query (Sum.inr q) >>= kcont)
          fun q => pure (H q))).bind _
        simp [run, OracleComp.interpret_bind, OracleComp.interpret_query,
          completeTbl_support_of_some _ q v hq hH]
      | none =>
        dsimp only
        rw [ProbComp.eval_bind, PMF.bind_bind, ProbComp.eval_uniform]
        have hstep (v : CV) := ih v
          { s with
            advTbl := Function.update s.advTbl q (some v)
            bad := s.bad || decide (q.1 = a ∧ q.2.1 ∈ s.seen)
            advCVs := updAdv a q s.advCVs } hc
        refine (congrArg (PMF.bind _) (funext hstep)).trans ?_
        rw [← completeTbl_bind_update_none s.advTbl hq, PMF.bind_bind]
        refine Probability.PMF.bind_congr_on_support _ _ _ fun v _ =>
          Probability.PMF.bind_congr_on_support _ _ _ fun H hH => ?_
        change _ = (ProbComp.eval (ProbOracleComp.run (OracleComp.query (Sum.inr q) >>= kcont)
          fun q => pure (H q))).bind _
        simp [run, OracleComp.interpret_bind, OracleComp.interpret_query,
          completeTbl_support_of_some _ q v (by simp) hH]

omit [Fintype Salt] [DecidableEq Salt] [Fintype CV] [Nonempty CV] [Fintype B] in
private theorem realInv_update_data {a : Salt} {k : CV} {r : RealSt Salt CV B L}
    {H : OracleDom Salt CV B L → CV} {p' : List B} {cv' : CV}
    {tbl' : OracleDom Salt CV B L → Option CV}
    (hri : RealInv a k H { r with tbl := tbl' }) (hf : mdFold H a k (p'.map .data) = cv') :
    RealInv a k H { r with
      tbl := tbl'
      dataTbl := Function.update r.dataTbl p' (some cv')
      seen := cv' :: r.seen
      bad := r.bad || decide (cv' ∈ r.seen ∨ cv' ∈ r.advCVs) } :=
  ⟨hri.1, fun p₀ c₀ hp₀ => by
    by_cases he : p₀ = p'
    · subst he
      simp only [Function.update_self, Option.some.injEq] at hp₀
      exact hp₀ ▸ hf
    · exact hri.2.1 p₀ c₀ (by simpa [Function.update_of_ne he] using hp₀),
   hri.2.2⟩

omit [Fintype Salt] [DecidableEq Salt] [Fintype CV] [Nonempty CV] [DecidableEq CV] [Fintype B] in
private theorem realInv_update_out {a : Salt} {k : CV} {r : RealSt Salt CV B L}
    {H : OracleDom Salt CV B L → CV} {m : MDMsg B L} {cv y : CV}
    {tbl' : OracleDom Salt CV B L → Option CV}
    (hri : RealInv a k H { r with tbl := tbl' })
    (hcv : mdFold H a k (m.val.map .data) = cv)
    (hy : H (a, (cv, .len ⟨m.val.length, Nat.lt_succ_of_le m.property⟩)) = y) :
    RealInv a k H { r with tbl := tbl', outTbl := Function.update r.outTbl m (some y) } :=
  ⟨hri.1, hri.2.1, fun m₀ y₀ hm₀ => by
    by_cases he : m₀ = m
    · subst he
      simp only [Function.update_self, Option.some.injEq] at hm₀
      rw [saltedMDEval_eq, hcv]
      exact hm₀ ▸ hy
    · exact hri.2.2 m₀ y₀ (by simpa [Function.update_of_ne he] using hm₀)⟩

private theorem bind_evalPrefReal_eq (a : Salt) (k : CV)
    (cont : CV → RealSt Salt CV B L → PMF Bool)
    (rhs : CV → (OracleDom Salt CV B L → CV) → PMF Bool) :
    ∀ (bs p : List B) (cv : CV) (r : RealSt Salt CV B L),
      (∀ cv' r',
        (∀ H ∈ (completeTbl r'.tbl).support,
          RealInv a k H r' ∧ mdFold H a k ((p ++ bs).map .data) = cv') →
        cont cv' r' = (completeTbl r'.tbl).bind (rhs cv')) →
      (∀ H ∈ (completeTbl r.tbl).support, RealInv a k H r) →
      (∀ H ∈ (completeTbl r.tbl).support, mdFold H a k (p.map .data) = cv) →
      (ProbComp.eval (evalPrefReal a p cv bs r)).bind (fun z => cont z.1 z.2) =
        (completeTbl r.tbl).bind fun H => rhs (mdFold H a cv (bs.map .data)) H
  | [], p, cv, r, hcont, hinv, hcv => by
    simp only [evalPrefReal, ProbComp.eval_pure, PMF.pure_bind, List.map_nil, mdFold_nil]
    exact hcont cv r fun H hH => ⟨hinv H hH, by simpa using hcv H hH⟩
  | b :: bs, p, cv, r, hcont, hinv, hcv => by
    set p' := p ++ [b]
    have hcont' : ∀ cv' r',
        (∀ H ∈ (completeTbl r'.tbl).support,
          RealInv a k H r' ∧ mdFold H a k ((p' ++ bs).map .data) = cv') →
        cont cv' r' = (completeTbl r'.tbl).bind (rhs cv') := by
      simpa [p', List.append_assoc] using hcont
    have hfold (H : OracleDom Salt CV B L → CV) (hH : H ∈ (completeTbl r.tbl).support) :
        mdFold H a k (p'.map .data) = H (a, (cv, .data b)) := by
      simp [p', List.map_append, mdFold_append, saltedMDCompress, hcv H hH]
    unfold evalPrefReal; dsimp only
    cases hp' : r.dataTbl p' with
    | some cv' =>
      have hcv' (H : OracleDom Salt CV B L → CV) (hH : H ∈ (completeTbl r.tbl).support) :=
        (hinv H hH).2.1 p' cv' hp'
      rw [bind_evalPrefReal_eq a k cont rhs bs p' cv' r hcont' hinv hcv']
      exact Probability.PMF.bind_congr_on_support _ _ _ fun H hH => by
        simp [saltedMDCompress, ← hfold H hH, hcv' H hH]
    | none =>
      set q : OracleDom Salt CV B L := (a, (cv, .data b))
      cases hq : r.tbl q with
      | some cv' =>
        dsimp only
        rw [bind_evalPrefReal_eq a k cont rhs bs p' cv' _ hcont'
          (fun H hH => realInv_update_data (hinv H hH)
            ((hfold H hH).trans ((hinv H hH).1 q cv' hq)))
          (fun H hH => (hfold H hH).trans ((hinv H hH).1 q cv' hq))]
        exact Probability.PMF.bind_congr_on_support _ _ _ fun H hH => by
          rw [List.map_cons, mdFold_cons, saltedMDCompress, (hinv H hH).1 q cv' hq]
      | none =>
        dsimp only
        rw [ProbComp.eval_bind, PMF.bind_bind, ProbComp.eval_uniform]
        have hstep (cv' : CV) := bind_evalPrefReal_eq a k cont rhs bs p' cv'
          { r with
            tbl := Function.update r.tbl q (some cv')
            dataTbl := Function.update r.dataTbl p' (some cv')
            seen := cv' :: r.seen
            bad := r.bad || decide (cv' ∈ r.seen ∨ cv' ∈ r.advCVs) } hcont'
          (fun H hH => let ⟨hri, hHq⟩ := realInv_update_tbl hq hinv hH
            realInv_update_data hri ((hfold H (support_of_support_update r.tbl hq hH).1).trans hHq))
          (fun H hH => (hfold H (support_of_support_update r.tbl hq hH).1).trans
            (realInv_update_tbl hq hinv hH).2)
        refine (congrArg (PMF.bind _) (funext hstep)).trans ?_
        rw [← completeTbl_bind_update_none r.tbl hq, PMF.bind_bind]
        exact Probability.PMF.bind_congr_on_support _ _ _ fun cv' _ =>
          Probability.PMF.bind_congr_on_support _ _ _ fun H hH => by
            rw [List.map_cons, mdFold_cons, saltedMDCompress,
              completeTbl_support_of_some _ q cv' (by simp) hH]

private theorem bind_evalMsgReal_eq (a : Salt) (k : CV) (m : MDMsg B L)
    (cont : CV → RealSt Salt CV B L → PMF Bool) (rhs : CV → (OracleDom Salt CV B L → CV) → PMF Bool)
    (hcont : ∀ y r', (∀ H ∈ (completeTbl r'.tbl).support, RealInv a k H r') →
      cont y r' = (completeTbl r'.tbl).bind (rhs y))
    (r : RealSt Salt CV B L) (hinv : ∀ H ∈ (completeTbl r.tbl).support, RealInv a k H r) :
    (ProbComp.eval (evalMsgReal a k m r)).bind (fun z => cont z.1 z.2) =
      (completeTbl r.tbl).bind fun H => rhs (saltedMDEval H a k m) H := by
  unfold evalMsgReal
  rw [ProbComp.eval_bind, PMF.bind_bind]
  let blk : MDBlock B L := .len ⟨m.val.length, Nat.lt_succ_of_le m.property⟩
  refine (bind_evalPrefReal_eq a k
    (fun cv r₁ => (ProbComp.eval (match r₁.outTbl m with
      | some y => pure (y, r₁)
      | none =>
        match r₁.tbl (a, (cv, blk)) with
        | some y => pure (y, { r₁ with outTbl := Function.update r₁.outTbl m (some y) })
        | none => ProbComp.uniform CV >>= fun y =>
          pure (y, { r₁ with
            tbl := Function.update r₁.tbl (a, (cv, blk)) (some y)
            outTbl := Function.update r₁.outTbl m (some y) }))).bind fun z => cont z.1 z.2)
    (fun cv H => rhs (saltedMDCompress H a cv blk) H)
    m.val [] k r ?_ hinv (fun _ _ => rfl)).trans
    (Probability.PMF.bind_congr_on_support _ _ _ fun H _ => by simp [saltedMDEval_eq, blk])
  intro cv r₁ hpair
  simp only [List.nil_append] at hpair
  have hinv₁ : ∀ H ∈ (completeTbl r₁.tbl).support, RealInv a k H r₁ := fun H hH => (hpair H hH).1
  cases hm : r₁.outTbl m with
  | some y =>
    rw [ProbComp.eval_pure, PMF.pure_bind, hcont y r₁ hinv₁]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun H hH => ?_
    have hev := (hinv₁ H hH).2.2 m y hm
    rw [saltedMDEval_eq, (hpair H hH).2] at hev
    rw [hev]
  | none =>
    set q : OracleDom Salt CV B L := (a, (cv, blk))
    cases hq : r₁.tbl q with
    | some y =>
      rw [ProbComp.eval_pure, PMF.pure_bind, hcont y _
        (fun H hH => realInv_update_out (hinv₁ H hH) (hpair H hH).2 ((hinv₁ H hH).1 q y hq))]
      exact Probability.PMF.bind_congr_on_support _ _ _ fun H hH => by
        dsimp only [saltedMDCompress]; rw [(hinv₁ H hH).1 q y hq]
    | none =>
      rw [ProbComp.eval_bind, PMF.bind_bind, ProbComp.eval_uniform]
      have hstep (y : CV) :
          (ProbComp.eval (pure (y, { r₁ with
            tbl := Function.update r₁.tbl q (some y)
            outTbl := Function.update r₁.outTbl m (some y) }))).bind (fun z => cont z.1 z.2) =
          (completeTbl (Function.update r₁.tbl q (some y))).bind (rhs y) := by
        rw [ProbComp.eval_pure, PMF.pure_bind]
        exact hcont y _ fun H hH =>
          let ⟨hri, hHq⟩ := realInv_update_tbl hq hinv₁ hH
          realInv_update_out hri (hpair H (support_of_support_update r₁.tbl hq hH).1).2 hHq
      refine (congrArg (PMF.bind _) (funext hstep)).trans ?_
      rw [← completeTbl_bind_update_none r₁.tbl hq, PMF.bind_bind]
      exact Probability.PMF.bind_congr_on_support _ _ _ fun y _ =>
        Probability.PMF.bind_congr_on_support _ _ _ fun H hH => by
          dsimp only [saltedMDCompress]; rw [completeTbl_support_of_some _ q y (by simp) hH]

/-- First projection of `realLoop` matches `saltedPrfLoop` against `completeTbl r.tbl`. -/
public theorem eval_realLoop_eq (a : Salt) (k : CV)
    (B' : Salt × Option (State × CV) →
      ProbOracleComp (fun _ : OracleDom Salt CV B L => CV) ((MDMsg B L × State) ⊕ Bool)) :
    ∀ (rem : ℕ) (st : Option (State × CV)) (r : RealSt Salt CV B L),
      (∀ H ∈ (completeTbl r.tbl).support, RealInv a k H r) →
      (ProbComp.eval (realLoop a k B' rem st r)).map Prod.fst =
        (completeTbl r.tbl).bind fun H =>
          ProbComp.eval ((AdaptivePRF.saltedPrfLoop a (saltedMDEvalM a k) B' rem st).run
            fun q => pure (H q))
  | rem, st, r, hinv => by
    rw [realLoop_eq]; unfold AdaptivePRF.saltedPrfLoop
    rw [ProbComp.eval_bind, PMF.map_bind]
    refine (bind_runAdvReal_eq a k (B' (a, st))
      (fun resp r₁ => (ProbComp.eval (match resp, rem with
        | Sum.inr b, _ => pure (b, r₁.bad)
        | Sum.inl _, 0 => pure (false, r₁.bad)
        | Sum.inl (m, st'), rem' + 1 =>
          evalMsgReal a k m r₁ >>= fun w => realLoop a k B' rem' (some (st', w.1)) w.2)).map
        Prod.fst)
      (fun resp H => ProbComp.eval ((match resp, rem with
        | Sum.inr b, _ => pure b
        | Sum.inl _, 0 => pure false
        | Sum.inl (m, st'), rem' + 1 =>
          saltedMDEvalM a k m >>= fun y =>
            AdaptivePRF.saltedPrfLoop a (saltedMDEvalM a k) B' rem' (some (st', y))).run
        fun q => pure (H q))) ?_ r hinv).trans
      (Probability.PMF.bind_congr_on_support _ _ _ fun H _ => by
        rw [run_bind, ProbComp.eval_bind]
        exact congrArg (PMF.bind _) (funext fun resp => by cases resp <;> cases rem <;> rfl))
    rintro (⟨m, st'⟩ | b) r₁ hinv₁
    · cases rem with
      | zero => simp [ProbComp.eval_pure, PMF.bind_const]
      | succ rem' =>
        dsimp only
        rw [ProbComp.eval_bind, PMF.map_bind]
        exact (bind_evalMsgReal_eq a k m
          (fun y r₂ => (ProbComp.eval (realLoop a k B' rem' (some (st', y)) r₂)).map Prod.fst)
          (fun y H => ProbComp.eval ((AdaptivePRF.saltedPrfLoop a (saltedMDEvalM a k) B' rem'
            (some (st', y))).run fun q => pure (H q)))
          (fun y r₂ hinv₂ => eval_realLoop_eq a k B' rem' (some (st', y)) r₂ hinv₂)
          r₁ hinv₁).trans
          (Probability.PMF.bind_congr_on_support _ _ _ fun H _ => by
            simp [run_bind, run_saltedMDEvalM])
    · simp [ProbComp.eval_pure, PMF.bind_const]

omit [Fintype Salt] [DecidableEq Salt] [Fintype B] in
private theorem bind_evalPrefIdeal_ignore
    (cont : IdealSt Salt CV B L → PMF Bool) (rhs : PMF Bool) :
    ∀ (bs p : List B) (cv : CV) (s : IdealSt Salt CV B L),
      (∀ s', s'.advTbl = s.advTbl → s'.outTbl = s.outTbl → cont s' = rhs) →
      (ProbComp.eval (evalPrefIdeal p cv bs s)).bind (fun z => cont z.2) = rhs
  | [], _, _, s, hc => by
    simp only [evalPrefIdeal, ProbComp.eval_pure, PMF.pure_bind]
    exact hc s rfl rfl
  | b :: bs, p, cv, s, hc => by
    unfold evalPrefIdeal; dsimp only
    cases s.dataTbl (p ++ [b]) with
    | some cv' => exact bind_evalPrefIdeal_ignore cont rhs bs (p ++ [b]) cv' s hc
    | none =>
      rw [ProbComp.eval_bind, PMF.bind_bind, ProbComp.eval_uniform]
      exact (congrArg (PMF.bind _) (funext fun cv' =>
        bind_evalPrefIdeal_ignore cont rhs bs (p ++ [b]) cv'
          { s with
            dataTbl := Function.update s.dataTbl (p ++ [b]) (some cv')
            seen := cv' :: s.seen
            bad := s.bad || decide (cv' ∈ s.seen ∨ cv' ∈ s.advCVs) } hc)).trans
        (PMF.bind_const _ _)

private theorem ideal_msg_tail_eq (a : Salt) (k : CV)
    (B' : Salt × Option (State × CV) →
      ProbOracleComp (fun _ : OracleDom Salt CV B L => CV) ((MDMsg B L × State) ⊕ Bool))
    (rem' : ℕ) (m : MDMsg B L) (st' : State) (outTbl : MDMsg B L → Option CV)
    (s₂ : IdealSt Salt CV B L) (ho₂ : s₂.outTbl = outTbl)
    (ih : ∀ st s, (ProbComp.eval (idealLoop a k B' rem' st s)).map Prod.fst =
      (completeTbl s.advTbl).bind fun H => (completeTbl s.outTbl).bind fun rf =>
        ProbComp.eval ((AdaptivePRF.saltedPrfLoop a (fun m => pure (rf m)) B' rem' st).run
          fun q => pure (H q))) :
    (ProbComp.eval (match s₂.outTbl m with
      | some y => pure (y, s₂)
      | none => ProbComp.uniform CV >>= fun y =>
        pure (y, { s₂ with outTbl := Function.update s₂.outTbl m (some y) }))).bind
      (fun w => (ProbComp.eval (idealLoop a k B' rem' (some (st', w.1)) w.2)).map Prod.fst) =
    (completeTbl s₂.advTbl).bind fun H => (completeTbl outTbl).bind fun rf =>
      ProbComp.eval ((AdaptivePRF.saltedPrfLoop a (fun m => pure (rf m)) B' rem'
        (some (st', rf m))).run fun q => pure (H q)) := by
  rw [ho₂]
  cases hm : outTbl m with
  | some y =>
    dsimp only
    rw [ProbComp.eval_pure, PMF.pure_bind, ih (some (st', y)) s₂, ho₂]
    exact Probability.PMF.bind_congr_on_support _ _ _ fun H _ =>
      Probability.PMF.bind_congr_on_support _ _ _ fun rf hrf => by
        simp [completeTbl_support_of_some _ m y hm hrf]
  | none =>
    dsimp only
    rw [ProbComp.eval_bind, PMF.bind_bind, ProbComp.eval_uniform]
    have hstep (y : CV) :
        (ProbComp.eval (pure (y, { s₂ with outTbl := Function.update outTbl m (some y) }))).bind
          (fun w => (ProbComp.eval (idealLoop a k B' rem' (some (st', w.1)) w.2)).map Prod.fst) =
        (completeTbl (Function.update outTbl m (some y))).bind fun rf =>
          (completeTbl s₂.advTbl).bind fun H =>
            ProbComp.eval ((AdaptivePRF.saltedPrfLoop a (fun m => pure (rf m)) B' rem'
              (some (st', y))).run fun q => pure (H q)) := by
      rw [ProbComp.eval_pure, PMF.pure_bind, ih (some (st', y)), PMF.bind_comm]
    refine (congrArg (PMF.bind _) (funext hstep)).trans ?_
    have h1 : (PMF.uniformOfFintype CV).bind (fun y =>
        (completeTbl (Function.update outTbl m (some y))).bind fun rf =>
          (completeTbl s₂.advTbl).bind fun H =>
            ProbComp.eval ((AdaptivePRF.saltedPrfLoop a (fun m => pure (rf m)) B' rem'
              (some (st', y))).run fun q => pure (H q))) =
      ((PMF.uniformOfFintype CV).bind fun y => completeTbl (Function.update outTbl m (some y))).bind
        fun rf => (completeTbl s₂.advTbl).bind fun H =>
          ProbComp.eval ((AdaptivePRF.saltedPrfLoop a (fun m => pure (rf m)) B' rem'
            (some (st', rf m))).run fun q => pure (H q)) := by
      rw [PMF.bind_bind]
      exact Probability.PMF.bind_congr_on_support _ _ _ fun y _ =>
        Probability.PMF.bind_congr_on_support _ _ _ fun rf hrf => by
          simp [completeTbl_support_of_some _ m y (by simp) hrf]
    rw [h1, completeTbl_bind_update_none outTbl hm, PMF.bind_comm]

/-- The first projection of `idealLoop` equals running `saltedPrfLoop` against a uniform random
function and `completeTbl s.advTbl`. -/
public theorem eval_idealLoop_eq (a : Salt) (k : CV)
    (B' : Salt × Option (State × CV) →
      ProbOracleComp (fun _ : OracleDom Salt CV B L => CV) ((MDMsg B L × State) ⊕ Bool)) :
    ∀ (rem : ℕ) (st : Option (State × CV)) (s : IdealSt Salt CV B L),
      (ProbComp.eval (idealLoop a k B' rem st s)).map Prod.fst =
        (completeTbl s.advTbl).bind fun H => (completeTbl s.outTbl).bind fun rf =>
          ProbComp.eval ((AdaptivePRF.saltedPrfLoop a (fun m => pure (rf m)) B' rem st).run
            fun q => pure (H q))
  | rem, st, s => by
    rw [idealLoop_eq]; unfold AdaptivePRF.saltedPrfLoop
    rw [ProbComp.eval_bind, PMF.map_bind]
    refine (bind_runAdvIdeal_eq a (B' (a, st))
      (fun resp s₁ => (ProbComp.eval (match resp, rem with
        | Sum.inr b, _ => pure (b, s₁.bad)
        | Sum.inl _, 0 => pure (false, s₁.bad)
        | Sum.inl (m, st'), rem' + 1 =>
          evalMsgIdeal k m s₁ >>= fun w => idealLoop a k B' rem' (some (st', w.1)) w.2)).map
        Prod.fst)
      (fun resp H => (completeTbl s.outTbl).bind fun rf =>
        ProbComp.eval ((match resp, rem with
          | Sum.inr b, _ => pure b
          | Sum.inl _, 0 => pure false
          | Sum.inl (m, st'), rem' + 1 =>
            pure (rf m) >>= fun y =>
              AdaptivePRF.saltedPrfLoop a (fun m => pure (rf m)) B' rem' (some (st', y))).run
          fun q => pure (H q))) s ?_).trans
      (Probability.PMF.bind_congr_on_support _ _ _ fun H _ => by
        rw [PMF.bind_comm]
        refine congrArg (PMF.bind _) (funext fun rf => ?_)
        rw [run_bind, ProbComp.eval_bind]
        exact congrArg (PMF.bind _) (funext fun resp => by cases resp <;> cases rem <;> rfl))
    rintro (⟨m, st'⟩ | b) s₁ houts₁
    · cases rem with
      | zero => simp [ProbComp.eval_pure, PMF.bind_const]
      | succ rem' =>
        dsimp only
        unfold evalMsgIdeal
        rw [ProbComp.eval_bind, PMF.map_bind, ProbComp.eval_bind, PMF.bind_bind]
        refine bind_evalPrefIdeal_ignore
          (fun s₂ => (ProbComp.eval (match s₂.outTbl m with
            | some y => pure (y, s₂)
            | none => ProbComp.uniform CV >>= fun y =>
              pure (y, { s₂ with outTbl := Function.update s₂.outTbl m (some y) }))).bind
            fun w => (ProbComp.eval (idealLoop a k B' rem' (some (st', w.1)) w.2)).map Prod.fst)
          _ m.val [] k s₁ fun s₂ ha₂ ho₂ =>
            (ideal_msg_tail_eq a k B' rem' m st' s.outTbl s₂ (ho₂.trans houts₁)
              (eval_idealLoop_eq a k B' rem')).trans (by rw [ha₂]; rfl)
    · simp [ProbComp.eval_pure, PMF.bind_const]

end Equiv

end Cslib.Crypto.AIROM.SaltedMD
