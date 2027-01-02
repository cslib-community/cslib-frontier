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

/-!
# Until-Bad Coupling for Secret-IV Salted Merkle-Damgard

Internal proof module (not re-exported by `SaltedMD`) proving that `realLoop` and `idealLoop`
assign identical probabilities to every `(output, false)` outcome under the coupling invariant
`Good`.
-/

namespace Cslib.Crypto.AIROM.SaltedMD

open Cslib.Probability Cslib.ProbOracleComp
open scoped ENNReal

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

omit [Fintype Salt] [DecidableEq Salt] [DecidableEq CV] [Fintype B] [DecidableEq B] in
private theorem optTbl_bad_zero {α : Type} (e : Option CV)
    (fSome fNone : CV → ProbComp α) (cont : α → ProbComp (Bool × Bool)) (o : Bool)
    (hSome : ∀ v, ProbComp.eval (fSome v >>= cont) (o, false) = 0)
    (hNone : ∀ v, ProbComp.eval (fNone v >>= cont) (o, false) = 0) :
    ProbComp.eval ((match e with
      | some v => fSome v
      | none => ProbComp.uniform CV >>= fun v => fNone v) >>= cont) (o, false) = 0 := by
  cases e with
  | some v => exact hSome v
  | none =>
    rw [bind_assoc]
    exact eval_bind_eq_zero _ _ _ hNone

omit [Fintype Salt] [DecidableEq Salt] [DecidableEq CV] [Fintype B] [DecidableEq B] in
private theorem runAdv_bad_true {α S : Type}
    (p : ProbOracleComp (fun _ : OracleDom Salt CV B L => CV) α)
    (runS : ProbOracleComp (fun _ : OracleDom Salt CV B L => CV) α → S → ProbComp (α × S))
    (tbl : S → OracleDom Salt CV B L → Option CV) (bad : S → Bool)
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
    (hMeta : ∀ q s, bad s = true → bad (stepMeta q s) = true)
    (hSet : ∀ q v s, bad s = true → bad (stepTbl q v s) = true)
    (cont : α → S → ProbComp (Bool × Bool))
    (hcont : ∀ x s', bad s' = true → ∀ o, ProbComp.eval (cont x s') (o, false) = 0) :
    ∀ s, bad s = true → ∀ o,
      ProbComp.eval (runS p s >>= fun z => cont z.1 z.2) (o, false) = 0 := by
  induction p using OracleComp.induction with
  | pure x => exact fun s hs o => by simpa [hPure] using hcont x s hs o
  | query_bind q kcont ih =>
    intro s hs o
    cases q with
    | inl m =>
      rw [hInl, bind_assoc]
      exact eval_bind_eq_zero _ _ _ fun i => ih i s hs o
    | inr q =>
      rw [hInr]
      exact optTbl_bad_zero (tbl s q) _ _ _ o
        (fun v => ih v _ (hMeta q s hs) o) (fun v => ih v _ (hSet q v s hs) o)

omit [Fintype Salt] [Fintype B] in
private theorem runAdvReal_bad_true (a : Salt) {α : Type}
    (p : ProbOracleComp (fun _ : OracleDom Salt CV B L => CV) α)
    (cont : α → RealSt Salt CV B L → ProbComp (Bool × Bool))
    (hcont : ∀ x r', r'.bad = true → ∀ o, ProbComp.eval (cont x r') (o, false) = 0) :
    ∀ r, r.bad = true → ∀ o,
      ProbComp.eval (runAdvReal a p r >>= fun z => cont z.1 z.2) (o, false) = 0 :=
  runAdv_bad_true p (runAdvReal a) RealSt.tbl RealSt.bad
    (fun ⟨qa, cv, blk⟩ r =>
      { r with bad := r.bad || decide (qa = a ∧ cv ∈ r.seen)
               advCVs := updAdv a (qa, (cv, blk)) r.advCVs })
    (fun ⟨qa, cv, blk⟩ v r =>
      { r with tbl := Function.update r.tbl (qa, (cv, blk)) (some v)
               bad := r.bad || decide (qa = a ∧ cv ∈ r.seen)
               advCVs := updAdv a (qa, (cv, blk)) r.advCVs })
    (runAdvReal_pure a) (runAdvReal_query_inl a) (runAdvReal_query_inr a)
    (fun _ _ hr => by simp [hr]) (fun _ _ _ hr => by simp [hr]) cont hcont

omit [Fintype Salt] [Fintype B] in
private theorem runAdvIdeal_bad_true (a : Salt) {α : Type}
    (p : ProbOracleComp (fun _ : OracleDom Salt CV B L => CV) α)
    (cont : α → IdealSt Salt CV B L → ProbComp (Bool × Bool))
    (hcont : ∀ x s', s'.bad = true → ∀ o, ProbComp.eval (cont x s') (o, false) = 0) :
    ∀ s, s.bad = true → ∀ o,
      ProbComp.eval (runAdvIdeal a p s >>= fun z => cont z.1 z.2) (o, false) = 0 :=
  runAdv_bad_true p (runAdvIdeal a) IdealSt.advTbl IdealSt.bad
    (fun ⟨qa, cv, blk⟩ s =>
      { s with bad := s.bad || decide (qa = a ∧ cv ∈ s.seen)
               advCVs := updAdv a (qa, (cv, blk)) s.advCVs })
    (fun ⟨qa, cv, blk⟩ v s =>
      { s with advTbl := Function.update s.advTbl (qa, (cv, blk)) (some v)
               bad := s.bad || decide (qa = a ∧ cv ∈ s.seen)
               advCVs := updAdv a (qa, (cv, blk)) s.advCVs })
    (runAdvIdeal_pure a) (runAdvIdeal_query_inl a) (runAdvIdeal_query_inr a)
    (fun _ _ hs => by simp [hs]) (fun _ _ _ hs => by simp [hs]) cont hcont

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
      exact optTbl_bad_zero (r.tbl (a, (cv, .data b))) _ _ _ o
        (fun cv' => evalPrefReal_bad_true a (p ++ [b]) cv' bs _ (by simp [hr]) cont hcont o)
        (fun cv' => evalPrefReal_bad_true a (p ++ [b]) cv' bs _ (by simp [hr]) cont hcont o)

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
  | some y => simpa using hcont y r₂ hr₂ o
  | none =>
    exact optTbl_bad_zero (r₂.tbl _) _ _ _ o
      (fun y => by
        rw [pure_bind]
        dsimp only
        exact hcont y { r₂ with outTbl := Function.update r₂.outTbl m (some y) } hr₂ o)
      (fun y => by
        rw [pure_bind]
        dsimp only
        exact hcont y
          { r₂ with
            tbl := Function.update r₂.tbl
              (a, (cv, MDBlock.len ⟨m.val.length, Nat.lt_succ_of_le m.property⟩)) (some y)
            outTbl := Function.update r₂.outTbl m (some y) } hr₂ o)

omit [Fintype Salt] [DecidableEq Salt] [DecidableEq CV] [Fintype B] in
private theorem msgTailIdeal_bad_true (m : MDMsg B L) (s₂ : IdealSt Salt CV B L)
    (hs₂ : s₂.bad = true) (cont : CV → IdealSt Salt CV B L → ProbComp (Bool × Bool))
    (hcont : ∀ y s', s'.bad = true → ∀ o, ProbComp.eval (cont y s') (o, false) = 0) (o : Bool) :
    ProbComp.eval ((match s₂.outTbl m with
      | some y => pure (y, s₂)
      | none => ProbComp.uniform CV >>= fun y =>
        pure (y, { s₂ with outTbl := Function.update s₂.outTbl m (some y) })) >>=
      fun z => cont z.1 z.2) (o, false) = 0 :=
  optTbl_bad_zero (s₂.outTbl m) _ _ _ o
    (fun y => by
      rw [pure_bind]
      dsimp only
      exact hcont y s₂ hs₂ o)
    (fun y => by
      rw [pure_bind]
      dsimp only
      exact hcont y { s₂ with outTbl := Function.update s₂.outTbl m (some y) } hs₂ o)

omit [Fintype Salt] [Fintype B] in
private theorem evalMsgReal_bad_true (a : Salt) (k : CV) (m : MDMsg B L) (r : RealSt Salt CV B L)
    (hr : r.bad = true) (cont : CV → RealSt Salt CV B L → ProbComp (Bool × Bool))
    (hcont : ∀ y r', r'.bad = true → ∀ o, ProbComp.eval (cont y r') (o, false) = 0) (o : Bool) :
    ProbComp.eval (evalMsgReal a k m r >>= fun z => cont z.1 z.2) (o, false) = 0 := by
  unfold evalMsgReal
  rw [bind_assoc]
  exact evalPrefReal_bad_true a [] k m.val r hr _
    (fun cv r₂ hr₂ o => msgTailReal_bad_true a m cv r₂ hr₂ cont hcont o) o

omit [Fintype Salt] [DecidableEq Salt] [Fintype B] in
private theorem evalMsgIdeal_bad_true (k : CV) (m : MDMsg B L) (s : IdealSt Salt CV B L)
    (hs : s.bad = true) (cont : CV → IdealSt Salt CV B L → ProbComp (Bool × Bool))
    (hcont : ∀ y s', s'.bad = true → ∀ o, ProbComp.eval (cont y s') (o, false) = 0) (o : Bool) :
    ProbComp.eval (evalMsgIdeal k m s >>= fun z => cont z.1 z.2) (o, false) = 0 := by
  unfold evalMsgIdeal
  rw [bind_assoc]
  exact evalPrefIdeal_bad_true [] k m.val s hs _
    (fun _ s₂ hs₂ o => msgTailIdeal_bad_true m s₂ hs₂ cont hcont o) o

omit [Fintype Salt] [DecidableEq Salt] [Fintype CV] [Nonempty CV] [DecidableEq CV]
  [Fintype B] [DecidableEq B] in
private theorem loopCont_bad_true {S : Type} (evalMsg : MDMsg B L → S → ProbComp (CV × S))
    (loop : ℕ → Option (State × CV) → S → ProbComp (Bool × Bool)) (bad : S → Bool)
    (hMsg : ∀ m s, bad s = true → ∀ cont : CV → S → ProbComp (Bool × Bool),
      (∀ y s', bad s' = true → ∀ o, ProbComp.eval (cont y s') (o, false) = 0) →
      ∀ o, ProbComp.eval (evalMsg m s >>= fun z => cont z.1 z.2) (o, false) = 0)
    (rem : ℕ)
    (hLoop : ∀ rem', rem = rem' + 1 → ∀ st s, bad s = true → ∀ o,
      ProbComp.eval (loop rem' st s) (o, false) = 0)
    (resp : (MDMsg B L × State) ⊕ Bool) (s₁ : S) (hs₁ : bad s₁ = true) (o : Bool) :
    ProbComp.eval (match resp, rem with
      | Sum.inr b, _ => pure (b, bad s₁)
      | Sum.inl _, 0 => pure (false, bad s₁)
      | Sum.inl (m, st'), rem' + 1 => evalMsg m s₁ >>= fun w => loop rem' (some (st', w.1)) w.2)
      (o, false) = 0 := by
  cases resp with
  | inr _ => simp [ProbComp.eval_pure, PMF.pure_apply, hs₁]
  | inl p =>
    cases rem with
    | zero => simp [ProbComp.eval_pure, PMF.pure_apply, hs₁]
    | succ rem' =>
      exact hMsg p.1 s₁ hs₁ _ (fun y s₂ hs₂ o => hLoop rem' rfl (some (p.2, y)) s₂ hs₂ o) o

omit [Fintype Salt] [DecidableEq Salt] [Fintype CV] [Nonempty CV] [DecidableEq CV]
  [Fintype B] [DecidableEq B] in
private theorem loop_bad_true {S : Type} (a : Salt)
    (B' : Salt × Option (State × CV) →
      ProbOracleComp (fun _ : OracleDom Salt CV B L => CV) ((MDMsg B L × State) ⊕ Bool))
    (runS : ProbOracleComp (fun _ : OracleDom Salt CV B L => CV) ((MDMsg B L × State) ⊕ Bool) →
      S → ProbComp (((MDMsg B L × State) ⊕ Bool) × S))
    (evalMsg : MDMsg B L → S → ProbComp (CV × S))
    (loop : ℕ → Option (State × CV) → S → ProbComp (Bool × Bool)) (bad : S → Bool)
    (hLoop : ∀ rem st s, loop rem st s = runS (B' (a, st)) s >>= fun z =>
      match z.1, rem with
      | Sum.inr b, _ => pure (b, bad z.2)
      | Sum.inl _, 0 => pure (false, bad z.2)
      | Sum.inl (m, st'), rem' + 1 => evalMsg m z.2 >>= fun w => loop rem' (some (st', w.1)) w.2)
    (hAdv : ∀ st (cont : ((MDMsg B L × State) ⊕ Bool) → S → ProbComp (Bool × Bool)),
      (∀ x s', bad s' = true → ∀ o, ProbComp.eval (cont x s') (o, false) = 0) →
      ∀ s, bad s = true → ∀ o,
        ProbComp.eval (runS (B' (a, st)) s >>= fun z => cont z.1 z.2) (o, false) = 0)
    (hMsg : ∀ m s, bad s = true → ∀ cont : CV → S → ProbComp (Bool × Bool),
      (∀ y s', bad s' = true → ∀ o, ProbComp.eval (cont y s') (o, false) = 0) →
      ∀ o, ProbComp.eval (evalMsg m s >>= fun z => cont z.1 z.2) (o, false) = 0) :
    ∀ (rem : ℕ) (st : Option (State × CV)) (s : S), bad s = true → ∀ o,
      ProbComp.eval (loop rem st s) (o, false) = 0
  | 0, st, s, hs, o => by
    rw [hLoop]
    exact hAdv st _ (loopCont_bad_true evalMsg loop bad hMsg 0 (fun _ h => by cases h)) s hs o
  | rem' + 1, st, s, hs, o => by
    rw [hLoop]
    exact hAdv st _ (loopCont_bad_true evalMsg loop bad hMsg (rem' + 1)
      (fun r hr => by
        cases hr
        exact loop_bad_true a B' runS evalMsg loop bad hLoop hAdv hMsg rem')) s hs o

omit [Fintype Salt] [Fintype B] in
/-- Once `bad = true`, `realLoop` assigns probability `0` to `(o, false)`. -/
public theorem realLoop_bad_true (a : Salt) (k : CV)
    (B' : Salt × Option (State × CV) →
      ProbOracleComp (fun _ : OracleDom Salt CV B L => CV) ((MDMsg B L × State) ⊕ Bool))
    (rem : ℕ) (st : Option (State × CV)) (r : RealSt Salt CV B L) (hr : r.bad = true) (o : Bool) :
    ProbComp.eval (realLoop a k B' rem st r) (o, false) = 0 :=
  loop_bad_true a B' (runAdvReal a) (evalMsgReal a k) (realLoop a k B') RealSt.bad
    (realLoop_eq a k B') (fun st => runAdvReal_bad_true a (B' (a, st)))
    (fun m r hr cont hcont o => evalMsgReal_bad_true a k m r hr cont hcont o) rem st r hr o

omit [Fintype Salt] [Fintype B] in
/-- Once `bad = true`, `idealLoop` assigns probability `0` to `(o, false)`. -/
public theorem idealLoop_bad_true (a : Salt) (k : CV)
    (B' : Salt × Option (State × CV) →
      ProbOracleComp (fun _ : OracleDom Salt CV B L => CV) ((MDMsg B L × State) ⊕ Bool))
    (rem : ℕ) (st : Option (State × CV)) (s : IdealSt Salt CV B L) (hs : s.bad = true) (o : Bool) :
    ProbComp.eval (idealLoop a k B' rem st s) (o, false) = 0 :=
  loop_bad_true a B' (runAdvIdeal a) (evalMsgIdeal k) (idealLoop a k B') IdealSt.bad
    (idealLoop_eq a k B') (fun st => runAdvIdeal_bad_true a (B' (a, st)))
    (fun m s hs cont hcont o => evalMsgIdeal_bad_true k m s hs cont hcont o) rem st s hs o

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
  | pure x => exact fun r s hg o => by simpa [runAdvReal, runAdvIdeal] using hcont x r s hg o
  | query_bind q kcont ih =>
    intro r s hg o
    cases q with
    | inl m =>
      rw [runAdvReal_query_inl, runAdvIdeal_query_inl, bind_assoc, bind_assoc]
      exact eval_bind_congr _ _ _ _ fun i => ih i r s hg o
    | inr q =>
      rcases q with ⟨qa, qcv, blk⟩
      rw [runAdvReal_query_inr, runAdvIdeal_query_inr]
      let q := (qa, (qcv, blk))
      by_cases hhit : qa = a ∧ qcv ∈ s.seen
      · have hr : (r.bad || decide (qa = a ∧ qcv ∈ r.seen)) = true := by simp [hg.seenEq, hhit]
        have hs : (s.bad || decide (qa = a ∧ qcv ∈ s.seen)) = true := by simp [hhit]
        exact (optTbl_bad_zero (r.tbl q) _ _ _ o
            (fun v => runAdvReal_bad_true a (kcont v) contR hbadR _ hr o)
            (fun v => runAdvReal_bad_true a (kcont v) contR hbadR _ hr o)).trans
          (optTbl_bad_zero (s.advTbl q) _ _ _ o
            (fun v => runAdvIdeal_bad_true a (kcont v) contS hbadS _ hs o)
            (fun v => runAdvIdeal_bad_true a (kcont v) contS hbadS _ hs o)).symm
      · have hfresh : qa ≠ a ∨ qcv ∉ s.seen := not_and_or.mp hhit
        rw [hg.tblAgree q hfresh]
        cases s.advTbl q with
        | some v =>
          simpa [hg.rbad, hg.sbad, hg.seenEq, decide_eq_false hhit] using
            ih v _ _ (good_adv_update hg q hfresh) o
        | none =>
          rw [bind_assoc, bind_assoc]
          exact eval_bind_congr _ _ _ _ fun v => by
            simpa [hg.rbad, hg.sbad, hg.seenEq, decide_eq_false hhit] using
              ih v _ _ (good_adv_update_tbl hg q v hfresh) o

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
    have hcont' := fun c r' s' hg' (h : s'.dataTbl ((p ++ [b]) ++ bs) = some c) =>
      hcont c r' s' hg' (by simpa [List.append_assoc] using h)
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
      · obtain ⟨hns, hna⟩ := not_or.mp hb
        simpa [hg.rbad, hg.sbad, hg.seenEq, hg.advEq, decide_eq_false hb, hg.dataEq] using
          evalPref_eq_on_false a contR contS hbadR hbadS bs (p ++ [b]) cv' _ _ hcont'
            (good_pref_step hg hp hp' hns hna) (by simp) o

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
      (fun y r' hr' o => realLoop_bad_true a k B' rem' (some (st', y)) r' hr' o) o)
    (fun _ s₂ hs₂ o => msgTailIdeal_bad_true m s₂ hs₂ _
      (fun y s' hs' o => idealLoop_bad_true a k B' rem' (some (st', y)) s' hs' o) o)
    m.val [] k r₁ s₁ (fun cv r₂ s₂ hg₂ hm o => by
      simp only [List.nil_append] at hm
      rw [hg₂.outEq]
      cases hm' : s₂.outTbl m with
      | some y => simpa only [pure_bind] using ih (some (st', y)) r₂ s₂ hg₂ o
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
      ProbComp.eval (realLoop a k B' rem st r) (o, false) =
        ProbComp.eval (idealLoop a k B' rem st s) (o, false)
  | rem, st, r, s, hg, o => by
    rw [realLoop_eq, idealLoop_eq]
    refine runAdv_eq_on_false a (B' (a, st)) _ _
      (loopCont_bad_true (evalMsgReal a k) (realLoop a k B') RealSt.bad
        (fun m r hr cont hcont o => evalMsgReal_bad_true a k m r hr cont hcont o) rem
        (fun rem' _ => realLoop_bad_true a k B' rem'))
      (loopCont_bad_true (evalMsgIdeal k) (idealLoop a k B') IdealSt.bad
        (fun m s hs cont hcont o => evalMsgIdeal_bad_true k m s hs cont hcont o) rem
        (fun rem' _ => idealLoop_bad_true a k B' rem'))
      ?_ r s hg o
    rintro (⟨m, st'⟩ | b) r₁ s₁ hg₁ o
    · cases rem with
      | zero => simp [hg₁.rbad, hg₁.sbad]
      | succ rem' =>
        exact stepLoop_eq_ideal_on_false a k B' rem' m st' r₁ s₁ hg₁
          (realLoop_eq_ideal_on_false a k B' rem') o
    · simp [hg₁.rbad, hg₁.sbad]

end Coupling

end Cslib.Crypto.AIROM.SaltedMD
