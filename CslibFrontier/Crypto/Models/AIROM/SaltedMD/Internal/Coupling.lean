/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedMD.Internal.CouplingInv
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Pointwise
import CslibFrontier.Probability.PMF.UniformEval

/-!
# Until-Bad Coupling for Secret-IV Salted Merkle-Damgard

Internal proof module (not re-exported by `SaltedMD`) proving that `realLoop` and `idealLoop`
assign identical probabilities to every `(output, false)` outcome under the coupling invariant
`Good`. Cross-module theorems are stated in terms of `Pr[...]`, without exposing `ProbComp.eval`,
`PMF`, or `ENNReal`.
-/

namespace Cslib.Crypto.AIROM.SaltedMD

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

section Coupling

variable {Salt CV B State : Type} {L : ℕ}
  [Fintype Salt] [DecidableEq Salt]
  [Fintype CV] [Nonempty CV] [DecidableEq CV]
  [Fintype B] [DecidableEq B]

private theorem eval_bind_eq_zero {β α : Type} (p : ProbComp β) (f : β → ProbComp α) (y : α)
    (h : ∀ v, ProbComp.eval (f v) y = 0) :
    ProbComp.eval (p >>= f) y = 0 := by
  rw [ProbComp.eval_bind]
  exact Probability.PMF.bind_apply_eq_zero_of_forall_eq_zero _ fun v _ => h v

private theorem eval_bind_congr {β α : Type} (p : ProbComp β) (f g : β → ProbComp α) (y : α)
    (h : ∀ v, ProbComp.eval (f v) y = ProbComp.eval (g v) y) :
    ProbComp.eval (p >>= f) y = ProbComp.eval (p >>= g) y := by
  rw [ProbComp.eval_bind, ProbComp.eval_bind, PMF.bind_apply, PMF.bind_apply]
  exact tsum_congr fun v => congrArg (_ * ·) (h v)

private theorem prob_bind_decide_eq {α : Type} [DecidableEq α] (p : ProbComp α) (y : α) :
    Pr[p >>= fun x => pure (decide (x = y))] = (ProbComp.eval p y).toReal := by
  rw [ProbComp.eval_bind, PMF.bind_apply, tsum_eq_single y]
  · simp [ProbComp.eval_pure, PMF.pure_apply]
  · intro x hx
    simp [ProbComp.eval_pure, PMF.pure_apply, hx]

private theorem eval_eq_of_prob_bind_decide_eq {α : Type} [DecidableEq α]
    {p q : ProbComp α} {y : α}
    (h : Pr[p >>= fun x => pure (decide (x = y))] = Pr[q >>= fun x => pure (decide (x = y))]) :
    ProbComp.eval p y = ProbComp.eval q y := by
  rw [prob_bind_decide_eq, prob_bind_decide_eq] at h
  exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp h

omit [Fintype Salt] [Fintype B] in
private theorem runAdvReal_bad_true (a : Salt) {α : Type}
    (p : ProbOracleComp (fun _ : OracleDom Salt CV B L => CV) α)
    (cont : α → RealSt Salt CV B L → ProbComp (Bool × Bool))
    (hcont : ∀ x r', r'.bad = true → ∀ o, ProbComp.eval (cont x r') (o, false) = 0) :
    ∀ r, r.bad = true → ∀ o,
      ProbComp.eval (runAdvReal a p r >>= fun z => cont z.1 z.2) (o, false) = 0 := by
  induction p using OracleComp.induction with
  | pure x =>
    intro r hr o
    simpa [runAdvReal] using hcont x r hr o
  | query_bind q kcont ih =>
    intro r hr o
    cases q with
    | inl m =>
      rw [runAdvReal_query_inl, bind_assoc]
      exact eval_bind_eq_zero _ _ _ fun i => ih i r hr o
    | inr q =>
      rw [runAdvReal_query_inr]
      dsimp only
      cases r.tbl q with
      | some v => exact ih v _ (by simp [hr]) o
      | none =>
        rw [bind_assoc]
        exact eval_bind_eq_zero _ _ _ fun v => ih v _ (by simp [hr]) o

omit [Fintype Salt] [Fintype B] in
private theorem runAdvIdeal_bad_true (a : Salt) {α : Type}
    (p : ProbOracleComp (fun _ : OracleDom Salt CV B L => CV) α)
    (cont : α → IdealSt Salt CV B L → ProbComp (Bool × Bool))
    (hcont : ∀ x s', s'.bad = true → ∀ o, ProbComp.eval (cont x s') (o, false) = 0) :
    ∀ s, s.bad = true → ∀ o,
      ProbComp.eval (runAdvIdeal a p s >>= fun z => cont z.1 z.2) (o, false) = 0 := by
  induction p using OracleComp.induction with
  | pure x =>
    intro s hs o
    simpa [runAdvIdeal] using hcont x s hs o
  | query_bind q kcont ih =>
    intro s hs o
    cases q with
    | inl m =>
      rw [runAdvIdeal_query_inl, bind_assoc]
      exact eval_bind_eq_zero _ _ _ fun i => ih i s hs o
    | inr q =>
      rw [runAdvIdeal_query_inr]
      dsimp only
      cases s.advTbl q with
      | some v => exact ih v _ (by simp [hs]) o
      | none =>
        rw [bind_assoc]
        exact eval_bind_eq_zero _ _ _ fun v => ih v _ (by simp [hs]) o

omit [Fintype Salt] [Fintype B] in
private theorem evalPrefReal_bad_true (a : Salt) (p : List B) (cv : CV) :
    ∀ (bs : List B) (r : RealSt Salt CV B L), r.bad = true →
      ∀ (cont : CV → RealSt Salt CV B L → ProbComp (Bool × Bool)),
      (∀ c r', r'.bad = true → ∀ o, ProbComp.eval (cont c r') (o, false) = 0) →
      ∀ o, ProbComp.eval (evalPrefReal a p cv bs r >>= fun z => cont z.1 z.2) (o, false) = 0
  | [], r, hr, cont, hcont, o => by simpa [evalPrefReal] using hcont cv r hr o
  | b :: bs, r, hr, cont, hcont, o => by
    unfold evalPrefReal
    dsimp only
    cases r.dataTbl (p ++ [b]) with
    | some cv' => exact evalPrefReal_bad_true a (p ++ [b]) cv' bs r hr cont hcont o
    | none =>
      cases r.tbl (a, (cv, .data b)) with
      | some cv' => exact evalPrefReal_bad_true a (p ++ [b]) cv' bs _ (by simp [hr]) cont hcont o
      | none =>
        rw [bind_assoc]
        exact eval_bind_eq_zero _ _ _ fun cv' =>
          evalPrefReal_bad_true a (p ++ [b]) cv' bs _ (by simp [hr]) cont hcont o

omit [Fintype Salt] [DecidableEq Salt] [Fintype B] in
private theorem evalPrefIdeal_bad_true (p : List B) (cv : CV) :
    ∀ (bs : List B) (s : IdealSt Salt CV B L), s.bad = true →
      ∀ (cont : CV → IdealSt Salt CV B L → ProbComp (Bool × Bool)),
      (∀ c s', s'.bad = true → ∀ o, ProbComp.eval (cont c s') (o, false) = 0) →
      ∀ o, ProbComp.eval (evalPrefIdeal p cv bs s >>= fun z => cont z.1 z.2) (o, false) = 0
  | [], s, hs, cont, hcont, o => by simpa [evalPrefIdeal] using hcont cv s hs o
  | b :: bs, s, hs, cont, hcont, o => by
    unfold evalPrefIdeal
    dsimp only
    cases s.dataTbl (p ++ [b]) with
    | some cv' => exact evalPrefIdeal_bad_true (p ++ [b]) cv' bs s hs cont hcont o
    | none =>
      rw [bind_assoc]
      exact eval_bind_eq_zero _ _ _ fun cv' =>
        evalPrefIdeal_bad_true (p ++ [b]) cv' bs _ (by simp [hs]) cont hcont o

omit [Fintype Salt] [Fintype B] in
private theorem msgTailReal_bad_true (a : Salt) (m : MDMsg B L) (cv : CV)
    (r₂ : RealSt Salt CV B L) (hr₂ : r₂.bad = true)
    (cont : CV → RealSt Salt CV B L → ProbComp (Bool × Bool))
    (hcont : ∀ y r', r'.bad = true → ∀ o, ProbComp.eval (cont y r') (o, false) = 0) (o : Bool) :
    ProbComp.eval ((match r₂.outTbl m with
      | some y => pure (y, r₂)
      | none =>
        let q := (a, (cv, MDBlock.len ⟨m.val.length, Nat.lt_succ_of_le m.property⟩))
        match r₂.tbl q with
        | some y => pure (y, { r₂ with outTbl := Function.update r₂.outTbl m (some y) })
        | none => ProbComp.uniform CV >>= fun y =>
          pure (y, { r₂ with
            tbl := Function.update r₂.tbl q (some y)
            outTbl := Function.update r₂.outTbl m (some y) })) >>= fun z => cont z.1 z.2)
      (o, false) = 0 := by
  cases r₂.outTbl m with
  | some y =>
    dsimp only
    rw [pure_bind]
    dsimp only
    exact hcont y r₂ hr₂ o
  | none =>
    dsimp only
    cases r₂.tbl _ with
    | some y =>
      dsimp only
      rw [pure_bind]
      dsimp only
      exact hcont y { r₂ with outTbl := Function.update r₂.outTbl m (some y) } hr₂ o
    | none =>
      rw [bind_assoc]
      exact eval_bind_eq_zero _ _ _ fun y => by
        rw [pure_bind]
        dsimp only
        exact hcont y { r₂ with
          tbl := Function.update r₂.tbl
            (a, (cv, MDBlock.len ⟨m.val.length, Nat.lt_succ_of_le m.property⟩)) (some y)
          outTbl := Function.update r₂.outTbl m (some y) } hr₂ o

omit [Fintype Salt] [Fintype B] in
private theorem evalMsgReal_bad_true (a : Salt) (k : CV) (m : MDMsg B L) (r : RealSt Salt CV B L)
    (hr : r.bad = true) (cont : CV → RealSt Salt CV B L → ProbComp (Bool × Bool))
    (hcont : ∀ y r', r'.bad = true → ∀ o, ProbComp.eval (cont y r') (o, false) = 0) (o : Bool) :
    ProbComp.eval (evalMsgReal a k m r >>= fun z => cont z.1 z.2) (o, false) = 0 := by
  unfold evalMsgReal
  rw [bind_assoc]
  exact evalPrefReal_bad_true a [] k m.val r hr _
    (fun cv r₂ hr₂ o => msgTailReal_bad_true a m cv r₂ hr₂ cont hcont o) o

omit [Fintype Salt] [DecidableEq Salt] [DecidableEq CV] [Fintype B] in
private theorem msgTailIdeal_bad_true (m : MDMsg B L) (s₂ : IdealSt Salt CV B L)
    (hs₂ : s₂.bad = true) (cont : CV → IdealSt Salt CV B L → ProbComp (Bool × Bool))
    (hcont : ∀ y s', s'.bad = true → ∀ o, ProbComp.eval (cont y s') (o, false) = 0) (o : Bool) :
    ProbComp.eval ((match s₂.outTbl m with
      | some y => pure (y, s₂)
      | none => ProbComp.uniform CV >>= fun y =>
        pure (y, { s₂ with outTbl := Function.update s₂.outTbl m (some y) })) >>=
      fun z => cont z.1 z.2) (o, false) = 0 := by
  cases s₂.outTbl m with
  | some y =>
    dsimp only
    rw [pure_bind]
    dsimp only
    exact hcont y s₂ hs₂ o
  | none =>
    rw [bind_assoc]
    exact eval_bind_eq_zero _ _ _ fun y => by
      rw [pure_bind]
      dsimp only
      exact hcont y { s₂ with outTbl := Function.update s₂.outTbl m (some y) } hs₂ o

omit [Fintype Salt] [DecidableEq Salt] [Fintype B] in
private theorem evalMsgIdeal_bad_true (k : CV) (m : MDMsg B L) (s : IdealSt Salt CV B L)
    (hs : s.bad = true) (cont : CV → IdealSt Salt CV B L → ProbComp (Bool × Bool))
    (hcont : ∀ y s', s'.bad = true → ∀ o, ProbComp.eval (cont y s') (o, false) = 0) (o : Bool) :
    ProbComp.eval (evalMsgIdeal k m s >>= fun z => cont z.1 z.2) (o, false) = 0 := by
  unfold evalMsgIdeal
  rw [bind_assoc]
  exact evalPrefIdeal_bad_true [] k m.val s hs _
    (fun _ s₂ hs₂ o => msgTailIdeal_bad_true m s₂ hs₂ cont hcont o) o

omit [Fintype Salt] [Fintype B] in
private theorem eval_realLoop_bad_true (a : Salt) (k : CV)
    (B' : Salt × Option (State × CV) →
      ProbOracleComp (fun _ : OracleDom Salt CV B L => CV) ((MDMsg B L × State) ⊕ Bool)) :
    ∀ (rem : ℕ) (st : Option (State × CV)) (r : RealSt Salt CV B L), r.bad = true → ∀ o,
      ProbComp.eval (realLoop a k B' rem st r) (o, false) = 0
  | rem, st, r, hr, o => by
    rw [realLoop_eq]
    refine runAdvReal_bad_true a (B' (a, st))
      (fun resp r₁ => match resp, rem with
        | Sum.inr b, _ => pure (b, r₁.bad)
        | Sum.inl _, 0 => pure (false, r₁.bad)
        | Sum.inl (m, st'), rem' + 1 =>
          evalMsgReal a k m r₁ >>= fun w => realLoop a k B' rem' (some (st', w.1)) w.2)
      (fun resp r₁ hr₁ o => ?_) r hr o
    cases resp with
    | inr _ => simp [ProbComp.eval_pure, PMF.pure_apply, hr₁]
    | inl p =>
      cases rem with
      | zero => simp [ProbComp.eval_pure, PMF.pure_apply, hr₁]
      | succ rem' =>
        exact evalMsgReal_bad_true a k p.1 r₁ hr₁ _
          (fun y r₂ hr₂ o => eval_realLoop_bad_true a k B' rem' (some (p.2, y)) r₂ hr₂ o) o

omit [Fintype Salt] [Fintype B] in
/-- Once `bad = true`, `realLoop` assigns probability `0` to `(o, false)`. -/
public theorem realLoop_bad_true (a : Salt) (k : CV)
    (B' : Salt × Option (State × CV) →
      ProbOracleComp (fun _ : OracleDom Salt CV B L => CV) ((MDMsg B L × State) ⊕ Bool))
    (rem : ℕ) (st : Option (State × CV)) (r : RealSt Salt CV B L) (hr : r.bad = true) (o : Bool) :
    Pr[realLoop a k B' rem st r >>= fun x => pure (decide (x = (o, false)))] = 0 := by
  rw [prob_bind_decide_eq, eval_realLoop_bad_true a k B' rem st r hr o, ENNReal.toReal_zero]

omit [Fintype Salt] [Fintype B] in
private theorem eval_idealLoop_bad_true (a : Salt) (k : CV)
    (B' : Salt × Option (State × CV) →
      ProbOracleComp (fun _ : OracleDom Salt CV B L => CV) ((MDMsg B L × State) ⊕ Bool)) :
    ∀ (rem : ℕ) (st : Option (State × CV)) (s : IdealSt Salt CV B L), s.bad = true → ∀ o,
      ProbComp.eval (idealLoop a k B' rem st s) (o, false) = 0
  | rem, st, s, hs, o => by
    rw [idealLoop_eq]
    refine runAdvIdeal_bad_true a (B' (a, st))
      (fun resp s₁ => match resp, rem with
        | Sum.inr b, _ => pure (b, s₁.bad)
        | Sum.inl _, 0 => pure (false, s₁.bad)
        | Sum.inl (m, st'), rem' + 1 =>
          evalMsgIdeal k m s₁ >>= fun w => idealLoop a k B' rem' (some (st', w.1)) w.2)
      (fun resp s₁ hs₁ o => ?_) s hs o
    cases resp with
    | inr _ => simp [ProbComp.eval_pure, PMF.pure_apply, hs₁]
    | inl p =>
      cases rem with
      | zero => simp [ProbComp.eval_pure, PMF.pure_apply, hs₁]
      | succ rem' =>
        exact evalMsgIdeal_bad_true k p.1 s₁ hs₁ _
          (fun y s₂ hs₂ o => eval_idealLoop_bad_true a k B' rem' (some (p.2, y)) s₂ hs₂ o) o

omit [Fintype Salt] [Fintype B] in
/-- Once `bad = true`, `idealLoop` assigns probability `0` to `(o, false)`. -/
public theorem idealLoop_bad_true (a : Salt) (k : CV)
    (B' : Salt × Option (State × CV) →
      ProbOracleComp (fun _ : OracleDom Salt CV B L => CV) ((MDMsg B L × State) ⊕ Bool))
    (rem : ℕ) (st : Option (State × CV)) (s : IdealSt Salt CV B L) (hs : s.bad = true) (o : Bool) :
    Pr[idealLoop a k B' rem st s >>= fun x => pure (decide (x = (o, false)))] = 0 := by
  rw [prob_bind_decide_eq, eval_idealLoop_bad_true a k B' rem st s hs o, ENNReal.toReal_zero]

omit [Fintype Salt] [Fintype B] in
private theorem runAdv_eq_on_false_hit (a : Salt) {α : Type} (q : OracleDom Salt CV B L)
    (kcont : CV → ProbOracleComp (fun _ : OracleDom Salt CV B L => CV) α)
    (r : RealSt Salt CV B L) (s : IdealSt Salt CV B L)
    (hbr : (r.bad || decide (q.1 = a ∧ q.2.1 ∈ r.seen)) = true)
    (hbs : (s.bad || decide (q.1 = a ∧ q.2.1 ∈ s.seen)) = true)
    (contR : α → RealSt Salt CV B L → ProbComp (Bool × Bool))
    (contS : α → IdealSt Salt CV B L → ProbComp (Bool × Bool))
    (hbadR : ∀ x r', r'.bad = true → ∀ o, ProbComp.eval (contR x r') (o, false) = 0)
    (hbadS : ∀ x s', s'.bad = true → ∀ o, ProbComp.eval (contS x s') (o, false) = 0)
    (o : Bool) :
    ProbComp.eval ((match r.tbl q with
      | some v => runAdvReal a (kcont v)
          { r with
            bad := r.bad || decide (q.1 = a ∧ q.2.1 ∈ r.seen)
            advCVs := updAdv a q r.advCVs }
      | none => ProbComp.uniform CV >>= fun v => runAdvReal a (kcont v)
          { r with
            tbl := Function.update r.tbl q (some v)
            bad := r.bad || decide (q.1 = a ∧ q.2.1 ∈ r.seen)
            advCVs := updAdv a q r.advCVs }) >>=
        fun z => contR z.1 z.2) (o, false) =
    ProbComp.eval ((match s.advTbl q with
      | some v => runAdvIdeal a (kcont v)
          { s with
            bad := s.bad || decide (q.1 = a ∧ q.2.1 ∈ s.seen)
            advCVs := updAdv a q s.advCVs }
      | none => ProbComp.uniform CV >>= fun v => runAdvIdeal a (kcont v)
          { s with
            advTbl := Function.update s.advTbl q (some v)
            bad := s.bad || decide (q.1 = a ∧ q.2.1 ∈ s.seen)
            advCVs := updAdv a q s.advCVs }) >>=
        fun z => contS z.1 z.2) (o, false) := by
  refine Eq.trans (b := 0) ?_ (Eq.symm ?_)
  · cases r.tbl q with
    | some v => exact runAdvReal_bad_true a (kcont v) contR hbadR _ hbr o
    | none =>
      rw [bind_assoc]
      exact eval_bind_eq_zero _ _ _ fun v =>
        runAdvReal_bad_true a (kcont v) contR hbadR _ hbr o
  · cases s.advTbl q with
    | some v => exact runAdvIdeal_bad_true a (kcont v) contS hbadS _ hbs o
    | none =>
      rw [bind_assoc]
      exact eval_bind_eq_zero _ _ _ fun v =>
        runAdvIdeal_bad_true a (kcont v) contS hbadS _ hbs o

omit [Fintype Salt] [Fintype B] in
private theorem runAdv_eq_on_false (a : Salt) {k : CV} {α : Type}
    (p : ProbOracleComp (fun _ : OracleDom Salt CV B L => CV) α)
    (contR : α → RealSt Salt CV B L → ProbComp (Bool × Bool))
    (contS : α → IdealSt Salt CV B L → ProbComp (Bool × Bool))
    (hbadR : ∀ x r, r.bad = true → ∀ o, ProbComp.eval (contR x r) (o, false) = 0)
    (hbadS : ∀ x s, s.bad = true → ∀ o, ProbComp.eval (contS x s) (o, false) = 0)
    (hcont : ∀ x r s, Good a k r s → ∀ o,
      ProbComp.eval (contR x r) (o, false) = ProbComp.eval (contS x s) (o, false)) :
    ∀ r s, Good a k r s → ∀ o,
      ProbComp.eval (runAdvReal a p r >>= fun z => contR z.1 z.2) (o, false) =
        ProbComp.eval (runAdvIdeal a p s >>= fun z => contS z.1 z.2) (o, false) := by
  induction p using OracleComp.induction with
  | pure x =>
    intro r s hg o
    simpa [runAdvReal, runAdvIdeal] using hcont x r s hg o
  | query_bind q kcont ih =>
    intro r s hg o
    cases q with
    | inl m =>
      rw [runAdvReal_query_inl, runAdvIdeal_query_inl, bind_assoc, bind_assoc]
      exact eval_bind_congr _ _ _ _ fun i => ih i r s hg o
    | inr q =>
      rw [runAdvReal_query_inr, runAdvIdeal_query_inr]
      dsimp only
      by_cases hhit : q.1 = a ∧ q.2.1 ∈ s.seen
      · exact runAdv_eq_on_false_hit a q kcont r s (by simp [hg.seenEq, hhit])
          (by simp [hhit]) contR contS hbadR hbadS o
      · have hfresh : q.1 ≠ a ∨ q.2.1 ∉ s.seen := not_and_or.mp hhit
        have hbf : decide (q.1 = a ∧ q.2.1 ∈ s.seen) = false := decide_eq_false hhit
        have hbfr : decide (q.1 = a ∧ q.2.1 ∈ r.seen) = false := hg.seenEq ▸ hbf
        rw [hg.tblAgree q hfresh]
        cases s.advTbl q with
        | some v =>
          simpa [hg.rbad, hg.sbad, hbf, hbfr] using ih v _ _ (good_adv_update hg q hfresh) o
        | none =>
          rw [bind_assoc, bind_assoc]
          exact eval_bind_congr _ _ _ _ fun v => by
            simpa [hg.rbad, hg.sbad, hbf, hbfr] using ih v _ _ (good_adv_update_tbl hg q v hfresh) o

omit [Fintype Salt] [Fintype B] in
private theorem evalPref_eq_on_false (a : Salt) {k : CV}
    (contR : CV → RealSt Salt CV B L → ProbComp (Bool × Bool))
    (contS : CV → IdealSt Salt CV B L → ProbComp (Bool × Bool))
    (hbadR : ∀ c r, r.bad = true → ∀ o, ProbComp.eval (contR c r) (o, false) = 0)
    (hbadS : ∀ c s, s.bad = true → ∀ o, ProbComp.eval (contS c s) (o, false) = 0) :
    ∀ (bs p : List B) (cv : CV) (r : RealSt Salt CV B L) (s : IdealSt Salt CV B L),
      (∀ c r' s', Good a k r' s' → s'.dataTbl (p ++ bs) = some c → ∀ o,
        ProbComp.eval (contR c r') (o, false) = ProbComp.eval (contS c s') (o, false)) →
      Good a k r s → s.dataTbl p = some cv → ∀ o,
      ProbComp.eval (evalPrefReal a p cv bs r >>= fun z => contR z.1 z.2) (o, false) =
        ProbComp.eval (evalPrefIdeal p cv bs s >>= fun z => contS z.1 z.2) (o, false)
  | [], p, cv, r, s, hcont, hg, hp, o => by
    simpa [evalPrefReal, evalPrefIdeal] using hcont cv r s hg (by simpa using hp) o
  | b :: bs, p, cv, r, s, hcont, hg, hp, o => by
    have hcont' : ∀ c r' s', Good a k r' s' → s'.dataTbl ((p ++ [b]) ++ bs) = some c → ∀ o,
        ProbComp.eval (contR c r') (o, false) = ProbComp.eval (contS c s') (o, false) := by
      simpa [List.append_assoc] using hcont
    unfold evalPrefReal evalPrefIdeal
    dsimp only
    rw [hg.dataEq]
    cases hp' : s.dataTbl (p ++ [b]) with
    | some cv' =>
      exact evalPref_eq_on_false a contR contS hbadR hbadS bs (p ++ [b]) cv' r s hcont' hg hp' o
    | none =>
      rw [hg.tblData p b cv hp, hp', bind_assoc, bind_assoc]
      refine eval_bind_congr _ _ _ _ fun cv' => ?_
      by_cases hb : cv' ∈ s.seen ∨ cv' ∈ s.advCVs
      · exact (evalPrefReal_bad_true a (p ++ [b]) cv' bs _ (by simp [hg.seenEq, hg.advEq, hb])
          contR hbadR o).trans (evalPrefIdeal_bad_true (p ++ [b]) cv' bs _ (by simp [hb])
          contS hbadS o).symm
      · push Not at hb
        have hbf : decide (cv' ∈ s.seen ∨ cv' ∈ s.advCVs) = false := decide_eq_false (by simp [hb])
        have hbfr : decide (cv' ∈ r.seen ∨ cv' ∈ r.advCVs) = false := by
          rw [hg.seenEq, hg.advEq]
          exact hbf
        simpa [hg.rbad, hg.sbad, hbf, hbfr, hg.dataEq] using
          evalPref_eq_on_false a contR contS hbadR hbadS bs (p ++ [b]) cv' _ _ hcont'
            (good_pref_step hg hp hp' hb.1 hb.2) (by simp) o

omit [Fintype Salt] [Fintype B] in
private theorem stepLoop_eq_ideal_on_false (a : Salt) (k : CV)
    (B' : Salt × Option (State × CV) →
      ProbOracleComp (fun _ : OracleDom Salt CV B L => CV) ((MDMsg B L × State) ⊕ Bool))
    (rem' : ℕ) (m : MDMsg B L) (st' : State)
    (r₁ : RealSt Salt CV B L) (s₁ : IdealSt Salt CV B L) (hg₁ : Good a k r₁ s₁)
    (ih : ∀ st r s, Good a k r s → ∀ o,
      ProbComp.eval (realLoop a k B' rem' st r) (o, false) =
        ProbComp.eval (idealLoop a k B' rem' st s) (o, false)) (o : Bool) :
    ProbComp.eval (evalMsgReal a k m r₁ >>= fun w =>
        realLoop a k B' rem' (some (st', w.1)) w.2) (o, false) =
      ProbComp.eval (evalMsgIdeal k m s₁ >>= fun w =>
        idealLoop a k B' rem' (some (st', w.1)) w.2) (o, false) := by
  unfold evalMsgReal evalMsgIdeal
  rw [bind_assoc, bind_assoc]
  refine evalPref_eq_on_false a _ _
    (fun cv r₂ hr₂ o => msgTailReal_bad_true a m cv r₂ hr₂ _
      (fun y r' hr' o => eval_realLoop_bad_true a k B' rem' (some (st', y)) r' hr' o) o)
    (fun _ s₂ hs₂ o => msgTailIdeal_bad_true m s₂ hs₂ _
      (fun y s' hs' o => eval_idealLoop_bad_true a k B' rem' (some (st', y)) s' hs' o) o)
    m.val [] k r₁ s₁
    (fun cv r₂ s₂ hg₂ hm o => by
      simp only [List.nil_append] at hm
      rw [hg₂.outEq]
      cases hm' : s₂.outTbl m with
      | some y =>
        simpa only [pure_bind] using ih (some (st', y)) r₂ s₂ hg₂ o
      | none =>
        dsimp only
        rw [hg₂.tblOut m cv hm, hm']
        dsimp only
        rw [bind_assoc, bind_assoc]
        exact eval_bind_congr _ _ _ _ fun y => by
          simpa only [pure_bind, hg₂.outEq] using ih (some (st', y)) _ _ (good_out_update hg₂ hm) o)
    hg₁ hg₁.rootEq o

omit [Fintype Salt] [Fintype B] in
/-- While `Good a k r s` holds, `realLoop` and `idealLoop` agree on every `(o, false)` outcome. -/
public theorem realLoop_eq_ideal_on_false (a : Salt) (k : CV)
    (B' : Salt × Option (State × CV) →
      ProbOracleComp (fun _ : OracleDom Salt CV B L => CV) ((MDMsg B L × State) ⊕ Bool)) :
    ∀ (rem : ℕ) (st : Option (State × CV)) (r : RealSt Salt CV B L) (s : IdealSt Salt CV B L),
      Good a k r s → ∀ o,
      Pr[realLoop a k B' rem st r >>= fun x => pure (decide (x = (o, false)))] =
        Pr[idealLoop a k B' rem st s >>= fun x => pure (decide (x = (o, false)))]
  | rem, st, r, s, hg, o => by
    rw [prob_bind_decide_eq, prob_bind_decide_eq]
    refine congrArg ENNReal.toReal ?_
    rw [realLoop_eq, idealLoop_eq]
    refine runAdv_eq_on_false a (B' (a, st))
      (fun resp r₁ => match resp, rem with
        | Sum.inr b, _ => pure (b, r₁.bad)
        | Sum.inl _, 0 => pure (false, r₁.bad)
        | Sum.inl (m, st'), rem' + 1 =>
          evalMsgReal a k m r₁ >>= fun w => realLoop a k B' rem' (some (st', w.1)) w.2)
      (fun resp s₁ => match resp, rem with
        | Sum.inr b, _ => pure (b, s₁.bad)
        | Sum.inl _, 0 => pure (false, s₁.bad)
        | Sum.inl (m, st'), rem' + 1 =>
          evalMsgIdeal k m s₁ >>= fun w => idealLoop a k B' rem' (some (st', w.1)) w.2)
      ?_ ?_ ?_ r s hg o
    · rintro (⟨m, st'⟩ | b) r₁ hr₁ o
      · cases rem with
        | zero => simp [ProbComp.eval_pure, PMF.pure_apply, hr₁]
        | succ rem' =>
          exact evalMsgReal_bad_true a k m r₁ hr₁ _
            (fun y r₂ hr₂ o => eval_realLoop_bad_true a k B' rem' (some (st', y)) r₂ hr₂ o) o
      · simp [ProbComp.eval_pure, PMF.pure_apply, hr₁]
    · rintro (⟨m, st'⟩ | b) s₁ hs₁ o
      · cases rem with
        | zero => simp [ProbComp.eval_pure, PMF.pure_apply, hs₁]
        | succ rem' =>
          exact evalMsgIdeal_bad_true k m s₁ hs₁ _
            (fun y s₂ hs₂ o => eval_idealLoop_bad_true a k B' rem' (some (st', y)) s₂ hs₂ o) o
      · simp [ProbComp.eval_pure, PMF.pure_apply, hs₁]
    · rintro (⟨m, st'⟩ | b) r₁ s₁ hg₁ o
      · cases rem with
        | zero => simp [hg₁.rbad, hg₁.sbad]
        | succ rem' =>
          exact stepLoop_eq_ideal_on_false a k B' rem' m st' r₁ s₁ hg₁
            (fun st r s hg o =>
              eval_eq_of_prob_bind_decide_eq (realLoop_eq_ideal_on_false a k B' rem' st r s hg o))
            o
      · simp [hg₁.rbad, hg₁.sbad]

end Coupling

end Cslib.Crypto.AIROM.SaltedMD
