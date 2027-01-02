/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedMD.Internal.LazyOracle
public import CslibFrontier.Probability.Product.CompleteTbl
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform

/-!
# Exact Distribution Equivalence for Lazy Salted Merkle-Damgard Loops

Internal proof module (not re-exported by `SaltedMD`) showing that `realLoop` and `idealLoop`
match the `Probability.PMF.completeTbl` oracle semantics of `saltedMDRealExp` and
`saltedMDIdealExp`.
-/

namespace Cslib.Crypto.AIROM.SaltedMD

open Cslib.Probability Cslib.Probability.PMF Cslib.ProbOracleComp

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

private theorem forall_update_some {α β : Type} [DecidableEq α] {f : α → Option β}
    {P : α → β → Prop} {x : α} {v : β}
    (hOld : ∀ a b, f a = some b → P a b) (hNew : P x v) :
    ∀ a b, Function.update f x (some v) a = some b → P a b := by
  intro a b hab
  by_cases ha : a = x
  · subst ha
    simp only [Function.update_self, Option.some.injEq] at hab
    exact hab ▸ hNew
  · exact hOld a b (by simpa [Function.update_of_ne ha] using hab)

private theorem realInv_update_tbl {a : Salt} {k : CV} {r : RealSt Salt CV B L}
    {q : OracleDom Salt CV B L} {v : CV} (hq : r.tbl q = none)
    (hinv : ∀ H ∈ (completeTbl r.tbl).support, RealInv a k H r)
    {H : OracleDom Salt CV B L → CV}
    (hH : H ∈ (completeTbl (Function.update r.tbl q (some v))).support) :
    RealInv a k H { r with tbl := Function.update r.tbl q (some v) } ∧ H q = v := by
  obtain ⟨hHo, hHq⟩ := support_of_support_update r.tbl hq hH
  obtain ⟨h1, h2, h3⟩ := hinv H hHo
  exact ⟨⟨forall_update_some h1 hHq, h2, h3⟩, hHq⟩

omit [DecidableEq CV] in
private theorem uniform_bind_completeTbl_update {α β : Type} [Fintype α] [DecidableEq α]
    (m : α → Option CV) {q : α} (hq : m q = none) (f : CV → (α → CV) → PMF β) :
    ((PMF.uniformOfFintype CV).bind fun v =>
      (completeTbl (Function.update m q (some v))).bind (f v)) =
      (completeTbl m).bind fun H => f (H q) H := by
  rw [← completeTbl_bind_update_none m hq, PMF.bind_bind]
  exact Probability.PMF.bind_congr_on_support _ _ _ fun v _ =>
    Probability.PMF.bind_congr_on_support _ _ _ fun H hH => by
      rw [completeTbl_support_of_some _ q v (by simp) hH]

private theorem bind_realTbl_eq {a : Salt} {k : CV}
    (r : RealSt Salt CV B L) (q : OracleDom Salt CV B L)
    (hinv : ∀ H ∈ (completeTbl r.tbl).support, RealInv a k H r)
    (step : CV → RealSt Salt CV B L → ProbComp (CV × RealSt Salt CV B L))
    (cont : CV → RealSt Salt CV B L → PMF Bool)
    (rhs : CV → (OracleDom Salt CV B L → CV) → PMF Bool)
    (hstep : ∀ v r',
      (∀ H ∈ (completeTbl r'.tbl).support,
        H ∈ (completeTbl r.tbl).support ∧ RealInv a k H r' ∧ H q = v) →
      (ProbComp.eval (step v r')).bind (fun z => cont z.1 z.2) =
        (completeTbl r'.tbl).bind fun H => rhs v H) :
    (ProbComp.eval (match r.tbl q with
      | some v => step v r
      | none => ProbComp.uniform CV >>= fun v =>
        step v { r with tbl := Function.update r.tbl q (some v) })).bind
        (fun z => cont z.1 z.2) =
      (completeTbl r.tbl).bind fun H => rhs (H q) H := by
  cases hq : r.tbl q with
  | some v =>
    have hpre (H) (hH : H ∈ (completeTbl r.tbl).support) :
        H ∈ (completeTbl r.tbl).support ∧ RealInv a k H r ∧ H q = v :=
      ⟨hH, hinv H hH, (hinv H hH).1 q v hq⟩
    rw [hstep v r hpre]
    exact Probability.PMF.bind_congr_on_support _ _ _ fun H hH => by
      obtain ⟨_, _, hHq⟩ := hpre H hH
      rw [hHq]
  | none =>
    dsimp only
    rw [ProbComp.eval_bind, PMF.bind_bind, ProbComp.eval_uniform]
    have hbranch (v : CV) := hstep v { r with tbl := Function.update r.tbl q (some v) } fun H hH =>
      let ⟨hri, hHq⟩ := realInv_update_tbl hq hinv hH
      ⟨(support_of_support_update r.tbl hq hH).1, hri, hHq⟩
    exact (congrArg (PMF.bind _) (funext hbranch)).trans
      (uniform_bind_completeTbl_update r.tbl hq rhs)

private theorem bind_runAdv_completeTbl {α S : Type}
    (p : ProbOracleComp (fun _ : OracleDom Salt CV B L => CV) α)
    (runS : ProbOracleComp (fun _ : OracleDom Salt CV B L => CV) α → S → ProbComp (α × S))
    (tbl : S → OracleDom Salt CV B L → Option CV)
    (Inv : S → Prop)
    (stepMeta : OracleDom Salt CV B L → S → S)
    (stepTbl : OracleDom Salt CV B L → CV → S → S)
    (hPure : ∀ x s, runS (pure x) s = pure (x, s))
    (hInl : ∀ m kcont s,
      runS (PFunctor.FreeM.bind (OracleComp.query (Sum.inl m)) kcont) s =
        OracleComp.query m >>= fun i => runS (kcont i) s)
    (hInr : ∀ q kcont s,
      runS (PFunctor.FreeM.bind (OracleComp.query (Sum.inr q)) kcont) s =
        match tbl s q with
        | some v => runS (kcont v) (stepMeta q s)
        | none => ProbComp.uniform CV >>= fun v => runS (kcont v) (stepTbl q v s))
    (hTblMeta : ∀ q s, tbl (stepMeta q s) = tbl s)
    (hInvMeta : ∀ q s, Inv s → Inv (stepMeta q s))
    (hTblSet : ∀ q v s, tbl (stepTbl q v s) = Function.update (tbl s) q (some v))
    (hInvSet : ∀ q v s, tbl s q = none → Inv s → Inv (stepTbl q v s))
    (cont : α → S → PMF Bool) (rhs : α → (OracleDom Salt CV B L → CV) → PMF Bool)
    (hcont : ∀ x s', Inv s' → cont x s' = (completeTbl (tbl s')).bind (rhs x)) :
    ∀ s, Inv s →
      (ProbComp.eval (runS p s)).bind (fun z => cont z.1 z.2) =
        (completeTbl (tbl s)).bind fun H =>
          (ProbComp.eval (p.run fun q => pure (H q))).bind fun x => rhs x H := by
  induction p using OracleComp.induction with
  | pure x => exact fun s hs => by simpa [hPure, ProbComp.eval_pure] using hcont x s hs
  | query_bind q kcont ih =>
    intro s hs
    cases q with
    | inl m =>
      rw [hInl, ProbComp.eval_bind, PMF.bind_bind]
      simp_rw [ih _ s hs]
      rw [PMF.bind_comm]
      exact Probability.PMF.bind_congr_on_support _ _ _ fun H _ => by
        simp [run, OracleComp.interpret_bind, OracleComp.interpret_query, ProbComp.unifFin,
          ProbComp.eval_bind, PMF.bind_bind]
    | inr q =>
      rw [hInr]
      cases hq : tbl s q with
      | some v =>
        dsimp only
        have hs' := ih v (stepMeta q s) (hInvMeta q s hs)
        rw [hTblMeta] at hs'
        rw [hs']
        exact Probability.PMF.bind_congr_on_support _ _ _ fun H hH => by
          simp [run, OracleComp.interpret_bind, OracleComp.interpret_query,
            completeTbl_support_of_some _ q v hq hH]
      | none =>
        dsimp only
        rw [ProbComp.eval_bind, PMF.bind_bind, ProbComp.eval_uniform]
        have hstep (v : CV) := by
          have hv := ih v (stepTbl q v s) (hInvSet q v s hq hs)
          rwa [hTblSet] at hv
        exact (congrArg (PMF.bind _) (funext hstep)).trans <|
          (uniform_bind_completeTbl_update (tbl s) hq fun v H =>
            (ProbComp.eval (ProbOracleComp.run (kcont v) fun q => pure (H q))).bind
              fun x => rhs x H).trans <|
          Probability.PMF.bind_congr_on_support _ _ _ fun H _ => by
            change _ = (ProbComp.eval (ProbOracleComp.run (OracleComp.query (Sum.inr q) >>= kcont)
              fun q => pure (H q))).bind _
            simp [run, OracleComp.interpret_bind, OracleComp.interpret_query]

private theorem eval_lazyLoop_step_eq {S F : Type} (a : Salt)
    (B' : Salt × Option (State × CV) →
      ProbOracleComp (fun _ : OracleDom Salt CV B L => CV) ((MDMsg B L × State) ⊕ Bool))
    (rem : ℕ) (st : Option (State × CV)) (s : S)
    (runS : ProbOracleComp (fun _ : OracleDom Salt CV B L => CV) ((MDMsg B L × State) ⊕ Bool) →
      S → ProbComp (((MDMsg B L × State) ⊕ Bool) × S))
    (tbl : S → OracleDom Salt CV B L → Option CV) (bad : S → Bool) (Inv : S → Prop)
    (stepMeta : OracleDom Salt CV B L → S → S) (stepTbl : OracleDom Salt CV B L → CV → S → S)
    (hPure : ∀ x s, runS (pure x) s = pure (x, s))
    (hInl : ∀ m kcont s,
      runS (PFunctor.FreeM.bind (OracleComp.query (Sum.inl m)) kcont) s =
        OracleComp.query m >>= fun i => runS (kcont i) s)
    (hInr : ∀ q kcont s,
      runS (PFunctor.FreeM.bind (OracleComp.query (Sum.inr q)) kcont) s =
        match tbl s q with
        | some v => runS (kcont v) (stepMeta q s)
        | none => ProbComp.uniform CV >>= fun v => runS (kcont v) (stepTbl q v s))
    (hTblMeta : ∀ q s, tbl (stepMeta q s) = tbl s) (hInvMeta : ∀ q s, Inv s → Inv (stepMeta q s))
    (hTblSet : ∀ q v s, tbl (stepTbl q v s) = Function.update (tbl s) q (some v))
    (hInvSet : ∀ q v s, tbl s q = none → Inv s → Inv (stepTbl q v s))
    (ν : PMF F) (prf : F → MDMsg B L → ProbOracleComp (fun _ : OracleDom Salt CV B L => CV) CV)
    (stepL : ℕ → MDMsg B L → State → S → ProbComp (Bool × Bool))
    (hs : Inv s)
    (hSucc : ∀ rem', rem = rem' + 1 → ∀ m st' s₁, Inv s₁ →
      (ProbComp.eval (stepL rem' m st' s₁)).map Prod.fst =
        (completeTbl (tbl s₁)).bind fun H => ν.bind fun f =>
          ProbComp.eval (((prf f m) >>= fun y =>
            AdaptivePRF.saltedPrfLoop a (prf f) B' rem' (some (st', y))).run fun q => pure (H q))) :
    (ProbComp.eval (runS (B' (a, st)) s >>= fun z => match z.1, rem with
      | Sum.inr b, _ => pure (b, bad z.2)
      | Sum.inl _, 0 => pure (false, bad z.2)
      | Sum.inl (m, st'), rem' + 1 => stepL rem' m st' z.2)).map Prod.fst =
    (completeTbl (tbl s)).bind fun H => ν.bind fun f =>
      ProbComp.eval ((AdaptivePRF.saltedPrfLoop a (prf f) B' rem st).run fun q => pure (H q)) := by
  rw [ProbComp.eval_bind, PMF.map_bind]
  refine (bind_runAdv_completeTbl (B' (a, st)) runS tbl Inv stepMeta stepTbl hPure hInl hInr
    hTblMeta hInvMeta hTblSet hInvSet
    (fun resp s₁ => (ProbComp.eval (match resp, rem with
      | Sum.inr b, _ => pure (b, bad s₁)
      | Sum.inl _, 0 => pure (false, bad s₁)
      | Sum.inl (m, st'), rem' + 1 => stepL rem' m st' s₁)).map Prod.fst)
    (fun resp H => ν.bind fun f => ProbComp.eval
      (((match resp, rem with
        | Sum.inr b, _ => pure b
        | Sum.inl _, 0 => pure false
        | Sum.inl (m, st'), rem' + 1 => prf f m >>= fun y =>
            AdaptivePRF.saltedPrfLoop a (prf f) B' rem' (some (st', y))) :
          ProbOracleComp (fun _ : OracleDom Salt CV B L => CV) Bool).run fun q => pure (H q)))
    ?_ s hs).trans (Probability.PMF.bind_congr_on_support _ _ _ fun H _ => by
      rw [PMF.bind_comm]
      refine congrArg (PMF.bind _) (funext fun f => ?_)
      conv_rhs => unfold AdaptivePRF.saltedPrfLoop
      rw [run_bind, ProbComp.eval_bind]
      exact congrArg (PMF.bind _) (funext fun resp => by cases resp <;> cases rem <;> rfl))
  rintro (⟨m, st'⟩ | b) s₁ hs₁
  · cases rem with
    | zero => simp [ProbComp.eval_pure, PMF.bind_const]
    | succ rem' => exact hSucc rem' rfl m st' s₁ hs₁
  · simp [ProbComp.eval_pure, PMF.bind_const]

private theorem bind_evalPrefReal_eq (a : Salt) (k : CV)
    (cont : CV → RealSt Salt CV B L → PMF Bool)
    (rhs : CV → (OracleDom Salt CV B L → CV) → PMF Bool) :
    ∀ (bs p : List B) (cv : CV) (r : RealSt Salt CV B L),
      (∀ cv' r', (∀ H ∈ (completeTbl r'.tbl).support,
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
    have hcont' : ∀ cv' r', (∀ H ∈ (completeTbl r'.tbl).support,
        RealInv a k H r' ∧ mdFold H a k ((p' ++ bs).map .data) = cv') →
        cont cv' r' = (completeTbl r'.tbl).bind (rhs cv') := by
      simpa [p', List.append_assoc] using hcont
    have hfold (H) (hH : H ∈ (completeTbl r.tbl).support) :
        mdFold H a k (p'.map .data) = H (a, (cv, .data b)) := by
      simp [p', List.map_append, mdFold_append, saltedMDCompress, hcv H hH]
    unfold evalPrefReal
    dsimp only
    cases hp' : r.dataTbl p' with
    | some cv' =>
      have hcv' (H) (hH : H ∈ (completeTbl r.tbl).support) :=
        let ⟨_, h2, _⟩ := hinv H hH
        h2 p' cv' hp'
      rw [bind_evalPrefReal_eq a k cont rhs bs p' cv' r hcont' hinv hcv']
      exact Probability.PMF.bind_congr_on_support _ _ _ fun H hH => by
        simp [saltedMDCompress, ← hfold H hH, hcv' H hH]
    | none =>
      refine (bind_realTbl_eq r (a, (cv, .data b)) hinv
        (fun cv' r' => evalPrefReal a p' cv' bs
          { r' with dataTbl := Function.update r'.dataTbl p' (some cv'), seen := cv' :: r'.seen
                    bad := r'.bad || decide (cv' ∈ r'.seen ∨ cv' ∈ r'.advCVs) })
        cont (fun cv' H => rhs (mdFold H a cv' (bs.map .data)) H) fun cv' r' hpre => ?_).trans
        (Probability.PMF.bind_congr_on_support _ _ _ fun H _ => by
          rw [List.map_cons, mdFold_cons, saltedMDCompress])
      have hval (H) (hH : H ∈ (completeTbl r'.tbl).support) :=
        let ⟨hHr, _, hHq⟩ := hpre H hH
        (hfold H hHr).trans hHq
      exact bind_evalPrefReal_eq a k cont rhs bs p' cv' _ hcont'
        (fun H hH => let ⟨_, ⟨h1, h2, h3⟩, _⟩ := hpre H hH
          ⟨h1, forall_update_some h2 (hval H hH), h3⟩) hval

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
      | none => match r₁.tbl (a, (cv, blk)) with
        | some y => pure (y, { r₁ with outTbl := Function.update r₁.outTbl m (some y) })
        | none => ProbComp.uniform CV >>= fun y => pure (y,
          { r₁ with tbl := Function.update r₁.tbl (a, (cv, blk)) (some y)
                    outTbl := Function.update r₁.outTbl m (some y) }))).bind fun z => cont z.1 z.2)
    (fun cv H => rhs (saltedMDCompress H a cv blk) H)
    m.val [] k r ?_ hinv (fun _ _ => rfl)).trans
    (Probability.PMF.bind_congr_on_support _ _ _ fun H _ => by simp [saltedMDEval_eq, blk])
  intro cv r₁ hpair
  simp only [List.nil_append] at hpair
  have hinv₁ := fun H hH => (hpair H hH).1
  cases hm : r₁.outTbl m with
  | some y =>
    rw [ProbComp.eval_pure, PMF.pure_bind, hcont y r₁ hinv₁]
    exact Probability.PMF.bind_congr_on_support _ _ _ fun H hH => by
      obtain ⟨_, _, h3⟩ := hinv₁ H hH
      have hev := h3 m y hm
      rw [saltedMDEval_eq, (hpair H hH).2] at hev
      rw [hev]
  | none =>
    refine bind_realTbl_eq r₁ (a, (cv, blk)) hinv₁
      (fun y r' => pure (y, { r' with outTbl := Function.update r'.outTbl m (some y) }))
      cont rhs fun y r' hpre => by
        rw [ProbComp.eval_pure, PMF.pure_bind]
        exact hcont y _ fun H hH =>
          let ⟨hHr₁, ⟨h1, h2, h3⟩, hHq⟩ := hpre H hH
          ⟨h1, h2, forall_update_some h3 (by
            rw [saltedMDEval_eq, (hpair H hHr₁).2]
            exact hHq)⟩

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
    rw [realLoop_eq]
    have h := eval_lazyLoop_step_eq (F := Unit) a B' rem st r (runAdvReal a) RealSt.tbl RealSt.bad
      (fun r' => ∀ H ∈ (completeTbl r'.tbl).support, RealInv a k H r') _ _
      (runAdvReal_pure a) (runAdvReal_query_inl a) (runAdvReal_query_inr a)
      (fun _ _ => rfl) (fun _ _ h => h) (fun _ _ _ => rfl)
      (fun _ _ _ hq h _ hH => (realInv_update_tbl hq h hH).1)
      (PMF.pure ()) (fun _ => saltedMDEvalM a k)
      (fun rem' m st' r₁ => evalMsgReal a k m r₁ >>= fun w =>
        realLoop a k B' rem' (some (st', w.1)) w.2)
      hinv fun rem' _ m st' r₁ hinv₁ => by
        rw [ProbComp.eval_bind, PMF.map_bind]
        exact (bind_evalMsgReal_eq a k m _ _
          (fun y r₂ hinv₂ => eval_realLoop_eq a k B' rem' (some (st', y)) r₂ hinv₂) r₁ hinv₁).trans
          (Probability.PMF.bind_congr_on_support _ _ _ fun H _ => by
            simp [run_bind, run_saltedMDEvalM])
    simp_rw [PMF.pure_bind] at h
    exact h
termination_by rem => rem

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
    unfold evalPrefIdeal
    dsimp only
    cases s.dataTbl (p ++ [b]) with
    | some cv' => exact bind_evalPrefIdeal_ignore cont rhs bs (p ++ [b]) cv' s hc
    | none =>
      rw [ProbComp.eval_bind, PMF.bind_bind, ProbComp.eval_uniform]
      exact (congrArg (PMF.bind _) (funext fun cv' =>
        bind_evalPrefIdeal_ignore cont rhs bs (p ++ [b]) cv'
          { s with dataTbl := Function.update s.dataTbl (p ++ [b]) (some cv')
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
    rw [uniform_bind_completeTbl_update outTbl hm fun y rf =>
      (completeTbl s₂.advTbl).bind fun H =>
        ProbComp.eval ((AdaptivePRF.saltedPrfLoop a (fun m => pure (rf m)) B' rem'
          (some (st', y))).run fun q => pure (H q))]
    exact PMF.bind_comm _ _ _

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
    rw [idealLoop_eq]
    exact eval_lazyLoop_step_eq (F := MDMsg B L → CV) a B' rem st s (runAdvIdeal a)
      IdealSt.advTbl IdealSt.bad (fun s' => s'.outTbl = s.outTbl)
      (fun ⟨qa, qcv, blk⟩ s' =>
        { s' with bad := s'.bad || decide (qa = a ∧ qcv ∈ s'.seen)
                  advCVs := updAdv a (qa, (qcv, blk)) s'.advCVs })
      (fun ⟨qa, qcv, blk⟩ v s' =>
        { s' with advTbl := Function.update s'.advTbl (qa, (qcv, blk)) (some v)
                  bad := s'.bad || decide (qa = a ∧ qcv ∈ s'.seen)
                  advCVs := updAdv a (qa, (qcv, blk)) s'.advCVs })
      (runAdvIdeal_pure a) (runAdvIdeal_query_inl a) (runAdvIdeal_query_inr a)
      (fun _ _ => rfl) (fun _ _ h => h) (fun _ _ _ => rfl) (fun _ _ _ _ h => h)
      (completeTbl s.outTbl) (fun rf m => pure (rf m))
      (fun rem' m st' s₁ => evalMsgIdeal k m s₁ >>= fun w =>
        idealLoop a k B' rem' (some (st', w.1)) w.2)
      rfl fun rem' hrem m st' s₁ houts₁ => by
        unfold evalMsgIdeal
        rw [ProbComp.eval_bind, PMF.map_bind, ProbComp.eval_bind, PMF.bind_bind]
        exact bind_evalPrefIdeal_ignore _ _ m.val [] k s₁ fun s₂ ha₂ ho₂ =>
          (ideal_msg_tail_eq a k B' rem' m st' s.outTbl s₂ (ho₂.trans houts₁)
            (eval_idealLoop_eq a k B' rem')).trans (by
              rw [ha₂]
              rfl)
termination_by rem => rem

end Equiv

end Cslib.Crypto.AIROM.SaltedMD
