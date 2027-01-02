/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedMD.Defs

/-!
# Lazy-Oracle Evaluators for Secret-IV Salted Merkle-Damgard

Internal proof module (not re-exported by `SaltedMD`) defining `oracleToOpt`, `fixedCVs`, and the
real, ideal, and deferred lazy-oracle evaluators for secret-IV salted length-padded Merkle-Damgard,
together with their one-step unfolding lemmas (`realLoop_eq`, `idealLoop_eq`, `defLoop_eq`).
Generic partial-table completion and probability helpers live under `CslibFrontier.Probability`
and `CslibFrontier.Languages.Probabilistic`.
-/

namespace Cslib.Crypto.AIROM.SaltedMD

open Cslib.Probability Cslib.ProbOracleComp

/-! ### Partial-Table View of a Bit-Fixing Oracle -/

/-- Partial-table view of a `BitFixingOracle`. -/
@[expose] public def oracleToOpt {α CV : Type} [DecidableEq α] {P : ℕ}
    (O : BitFixingOracle α CV P) : α → Option CV :=
  fun x => if x ∈ O.fixed then some (O.vals x) else none

/-! ### Lazy-Oracle State Types and Evaluators -/

section Evaluators

variable {Salt CV B State : Type} {L : ℕ}
  [Fintype Salt] [DecidableEq Salt]
  [Fintype CV] [Nonempty CV] [DecidableEq CV]
  [Fintype B] [DecidableEq B]

/-- Fixed chaining values under salt `a` in a `BitFixingOracle`. -/
@[expose] public def fixedCVs {P : ℕ}
    (O : BitFixingOracle (OracleDom Salt CV B L) CV P) (a : Salt) : Finset CV :=
  (O.fixed.filter fun x => x.1 = a).image fun | (_, (cv, _)) => cv

omit [Fintype CV] [Nonempty CV] [Fintype B] [DecidableEq B] in
/-- Total fixed chaining values across all salts is at most `P`. -/
public theorem sum_card_fixedCVs_le {P : ℕ}
    (O : BitFixingOracle (OracleDom Salt CV B L) CV P) :
    ∑ a : Salt, (fixedCVs O a).card ≤ P :=
  ((Finset.sum_le_sum fun _ _ => Finset.card_image_le).trans_eq
    (Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _).symm).trans O.card_le

/-- State of the lazy real Merkle-Damgard evaluator. -/
public structure RealSt (Salt CV B : Type) (L : ℕ) where
  /-- Unified lazy oracle table. -/
  tbl : OracleDom Salt CV B L → Option CV
  /-- Cached final message digests. -/
  outTbl : MDMsg B L → Option CV
  /-- Cached intermediate chaining values. -/
  dataTbl : List B → Option CV
  /-- Recorded secret chaining values. -/
  seen : List CV
  /-- Recorded adversary chaining values under salt `a`. -/
  advCVs : Finset CV
  /-- Bad-event flag. -/
  bad : Bool

/-- State of the coupled ideal evaluator with eager secret chaining-value draws. -/
public structure IdealSt (Salt CV B : Type) (L : ℕ) where
  /-- Lazy adversary-side oracle table. -/
  advTbl : OracleDom Salt CV B L → Option CV
  /-- Cached ideal random-function outputs. -/
  outTbl : MDMsg B L → Option CV
  /-- Cached ideal intermediate chaining values. -/
  dataTbl : List B → Option CV
  /-- Recorded secret chaining values. -/
  seen : List CV
  /-- Recorded adversary chaining values under salt `a`. -/
  advCVs : Finset CV
  /-- Bad-event flag. -/
  bad : Bool

/-- State of the deferred ideal evaluator tracking only prefix-domain and adversary-CV sets. -/
public structure DefSt (Salt CV B : Type) (L : ℕ) where
  /-- Lazy adversary-side oracle table. -/
  advTbl : OracleDom Salt CV B L → Option CV
  /-- Cached ideal random-function outputs. -/
  outTbl : MDMsg B L → Option CV
  /-- Set of visited message prefixes. -/
  dom : Finset (List B)
  /-- Recorded adversary chaining values under salt `a`. -/
  advCVs : Finset CV

/-- Record an adversary query's chaining value if its salt matches `a`. -/
@[expose] public def updAdv (a : Salt) (q : OracleDom Salt CV B L) (s : Finset CV) : Finset CV :=
  match q with
  | (qa, (cv, _)) => if qa = a then insert cv s else s

/-- Run an adversary round against `RealSt`. -/
@[expose] public noncomputable def runAdvReal (a : Salt) {α : Type}
    (p : ProbOracleComp (fun _ : OracleDom Salt CV B L => CV) α) (r : RealSt Salt CV B L) :
    ProbComp (α × RealSt Salt CV B L) :=
  (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      fun q r =>
        let (qa, (cv, _)) := q
        let bad' := r.bad || decide (qa = a ∧ cv ∈ r.seen)
        let adv' := updAdv a q r.advCVs
        match r.tbl q with
        | some v => pure (v, { r with bad := bad', advCVs := adv' })
        | none => ProbComp.uniform CV >>= fun v =>
          pure (v, { r with
            tbl := Function.update r.tbl q (some v)
            bad := bad'
            advCVs := adv' })) p).run r

/-- Run an adversary round against `IdealSt`. -/
@[expose] public noncomputable def runAdvIdeal (a : Salt) {α : Type}
    (p : ProbOracleComp (fun _ : OracleDom Salt CV B L => CV) α) (s : IdealSt Salt CV B L) :
    ProbComp (α × IdealSt Salt CV B L) :=
  (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      fun q s =>
        let (qa, (cv, _)) := q
        let bad' := s.bad || decide (qa = a ∧ cv ∈ s.seen)
        let adv' := updAdv a q s.advCVs
        match s.advTbl q with
        | some v => pure (v, { s with bad := bad', advCVs := adv' })
        | none => ProbComp.uniform CV >>= fun v =>
          pure (v, { s with
            advTbl := Function.update s.advTbl q (some v)
            bad := bad'
            advCVs := adv' })) p).run s

/-- Run an adversary round against `DefSt`. -/
@[expose] public noncomputable def runAdvDef (a : Salt) {α : Type}
    (p : ProbOracleComp (fun _ : OracleDom Salt CV B L => CV) α) (d : DefSt Salt CV B L) :
    ProbComp (α × DefSt Salt CV B L) :=
  (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      fun q d =>
        let adv' := updAdv a q d.advCVs
        match d.advTbl q with
        | some v => pure (v, { d with advCVs := adv' })
        | none => ProbComp.uniform CV >>= fun v =>
          pure (v, { d with
            advTbl := Function.update d.advTbl q (some v)
            advCVs := adv' })) p).run d

omit [Fintype Salt] [Fintype B] in
/-- Unfold `runAdvReal` on `pure`. -/
@[simp] public theorem runAdvReal_pure (a : Salt) {α : Type} (x : α) (r : RealSt Salt CV B L) :
    runAdvReal a (pure x) r = pure (x, r) := rfl

omit [Fintype Salt] [Fintype B] in
/-- Unfold `runAdvReal` on an internal coin query. -/
public theorem runAdvReal_query_inl (a : Salt) {α : Type} (m : ℕ)
    (cont : Fin (m + 1) → ProbOracleComp (fun _ : OracleDom Salt CV B L => CV) α)
    (r : RealSt Salt CV B L) :
    runAdvReal a (PFunctor.FreeM.bind (OracleComp.query (Sum.inl m)) cont) r =
      OracleComp.query m >>= fun i => runAdvReal a (cont i) r := by
  change runAdvReal a (OracleComp.query (Sum.inl m) >>= cont) r = _
  simp [runAdvReal, OracleComp.interpret_bind, OracleComp.interpret_query, ProbComp.unifFin]

omit [Fintype Salt] [Fintype B] in
/-- Unfold `runAdvReal` on an oracle query. -/
public theorem runAdvReal_query_inr (a : Salt) {α : Type} (q : OracleDom Salt CV B L)
    (cont : CV → ProbOracleComp (fun _ : OracleDom Salt CV B L => CV) α)
    (r : RealSt Salt CV B L) :
    runAdvReal a (PFunctor.FreeM.bind (OracleComp.query (Sum.inr q)) cont) r =
      let (qa, (cv, _)) := q
      let bad' := r.bad || decide (qa = a ∧ cv ∈ r.seen)
      let adv' := updAdv a q r.advCVs
      match r.tbl q with
      | some v => runAdvReal a (cont v) { r with bad := bad', advCVs := adv' }
      | none => ProbComp.uniform CV >>= fun v =>
        runAdvReal a (cont v)
          { r with tbl := Function.update r.tbl q (some v), bad := bad', advCVs := adv' } := by
  change runAdvReal a (OracleComp.query (Sum.inr q) >>= cont) r = _
  simp only [runAdvReal, OracleComp.interpret_bind, OracleComp.interpret_query,
    OracleComp.sumHandler, StateT.run_bind]
  cases h : r.tbl q <;> simp [h, StateT.run]

omit [Fintype Salt] [Fintype B] in
/-- Unfold `runAdvIdeal` on `pure`. -/
@[simp] public theorem runAdvIdeal_pure (a : Salt) {α : Type} (x : α) (s : IdealSt Salt CV B L) :
    runAdvIdeal a (pure x) s = pure (x, s) := rfl

omit [Fintype Salt] [Fintype B] in
/-- Unfold `runAdvIdeal` on an internal coin query. -/
public theorem runAdvIdeal_query_inl (a : Salt) {α : Type} (m : ℕ)
    (cont : Fin (m + 1) → ProbOracleComp (fun _ : OracleDom Salt CV B L => CV) α)
    (s : IdealSt Salt CV B L) :
    runAdvIdeal a (PFunctor.FreeM.bind (OracleComp.query (Sum.inl m)) cont) s =
      OracleComp.query m >>= fun i => runAdvIdeal a (cont i) s := by
  change runAdvIdeal a (OracleComp.query (Sum.inl m) >>= cont) s = _
  simp [runAdvIdeal, OracleComp.interpret_bind, OracleComp.interpret_query, ProbComp.unifFin]

omit [Fintype Salt] [Fintype B] in
/-- Unfold `runAdvIdeal` on an oracle query. -/
public theorem runAdvIdeal_query_inr (a : Salt) {α : Type} (q : OracleDom Salt CV B L)
    (cont : CV → ProbOracleComp (fun _ : OracleDom Salt CV B L => CV) α)
    (s : IdealSt Salt CV B L) :
    runAdvIdeal a (PFunctor.FreeM.bind (OracleComp.query (Sum.inr q)) cont) s =
      let (qa, (cv, _)) := q
      let bad' := s.bad || decide (qa = a ∧ cv ∈ s.seen)
      let adv' := updAdv a q s.advCVs
      match s.advTbl q with
      | some v => runAdvIdeal a (cont v) { s with bad := bad', advCVs := adv' }
      | none => ProbComp.uniform CV >>= fun v =>
        runAdvIdeal a (cont v)
          { s with
            advTbl := Function.update s.advTbl q (some v)
            bad := bad'
            advCVs := adv' } := by
  change runAdvIdeal a (OracleComp.query (Sum.inr q) >>= cont) s = _
  simp only [runAdvIdeal, OracleComp.interpret_bind, OracleComp.interpret_query,
    OracleComp.sumHandler, StateT.run_bind]
  cases h : s.advTbl q <;> simp [h, StateT.run]

omit [Fintype Salt] [Fintype B] in
/-- Unfold `runAdvDef` on `pure`. -/
@[simp] public theorem runAdvDef_pure (a : Salt) {α : Type} (x : α) (d : DefSt Salt CV B L) :
    runAdvDef a (pure x) d = pure (x, d) := rfl

omit [Fintype Salt] [Fintype B] in
/-- Unfold `runAdvDef` on an internal coin query. -/
public theorem runAdvDef_query_inl (a : Salt) {α : Type} (m : ℕ)
    (cont : Fin (m + 1) → ProbOracleComp (fun _ : OracleDom Salt CV B L => CV) α)
    (d : DefSt Salt CV B L) :
    runAdvDef a (PFunctor.FreeM.bind (OracleComp.query (Sum.inl m)) cont) d =
      OracleComp.query m >>= fun i => runAdvDef a (cont i) d := by
  change runAdvDef a (OracleComp.query (Sum.inl m) >>= cont) d = _
  simp [runAdvDef, OracleComp.interpret_bind, OracleComp.interpret_query, ProbComp.unifFin]

omit [Fintype Salt] [Fintype B] in
/-- Unfold `runAdvDef` on an oracle query. -/
public theorem runAdvDef_query_inr (a : Salt) {α : Type} (q : OracleDom Salt CV B L)
    (cont : CV → ProbOracleComp (fun _ : OracleDom Salt CV B L => CV) α)
    (d : DefSt Salt CV B L) :
    runAdvDef a (PFunctor.FreeM.bind (OracleComp.query (Sum.inr q)) cont) d =
      let adv' := updAdv a q d.advCVs
      match d.advTbl q with
      | some v => runAdvDef a (cont v) { d with advCVs := adv' }
      | none => ProbComp.uniform CV >>= fun v =>
        runAdvDef a (cont v)
          { d with advTbl := Function.update d.advTbl q (some v), advCVs := adv' } := by
  change runAdvDef a (OracleComp.query (Sum.inr q) >>= cont) d = _
  simp only [runAdvDef, OracleComp.interpret_bind, OracleComp.interpret_query,
    OracleComp.sumHandler, StateT.run_bind]
  cases h : d.advTbl q <;> simp [h, StateT.run]

/-- Evaluate the data-block prefix chain lazily against `RealSt`. -/
@[expose] public noncomputable def evalPrefReal (a : Salt) (p : List B) (cv : CV) :
    List B → RealSt Salt CV B L → ProbComp (CV × RealSt Salt CV B L)
  | [], r => pure (cv, r)
  | b :: bs, r =>
    let p' := p ++ [b]
    match r.dataTbl p' with
    | some cv' => evalPrefReal a p' cv' bs r
    | none =>
      let q := (a, (cv, MDBlock.data b))
      match r.tbl q with
      | some cv' =>
        evalPrefReal a p' cv' bs
          { r with
            dataTbl := Function.update r.dataTbl p' (some cv')
            seen := cv' :: r.seen
            bad := r.bad || decide (cv' ∈ r.seen ∨ cv' ∈ r.advCVs) }
      | none => ProbComp.uniform CV >>= fun cv' =>
        evalPrefReal a p' cv' bs
          { r with
            tbl := Function.update r.tbl q (some cv')
            dataTbl := Function.update r.dataTbl p' (some cv')
            seen := cv' :: r.seen
            bad := r.bad || decide (cv' ∈ r.seen ∨ cv' ∈ r.advCVs) }

/-- Evaluate the data-block prefix chain lazily against `IdealSt`. -/
@[expose] public noncomputable def evalPrefIdeal (p : List B) (cv : CV) :
    List B → IdealSt Salt CV B L → ProbComp (CV × IdealSt Salt CV B L)
  | [], s => pure (cv, s)
  | b :: bs, s =>
    let p' := p ++ [b]
    match s.dataTbl p' with
    | some cv' => evalPrefIdeal p' cv' bs s
    | none => ProbComp.uniform CV >>= fun cv' =>
      evalPrefIdeal p' cv' bs
        { s with
          dataTbl := Function.update s.dataTbl p' (some cv')
          seen := cv' :: s.seen
          bad := s.bad || decide (cv' ∈ s.seen ∨ cv' ∈ s.advCVs) }

/-- Track visited prefixes in `DefSt`. -/
@[expose] public def evalPrefDef (p : List B) : List B → Finset (List B) → Finset (List B)
  | [], dom => dom
  | b :: bs, dom => evalPrefDef (p ++ [b]) bs (insert (p ++ [b]) dom)

/-- Evaluate one message lazily against `RealSt`. -/
@[expose] public noncomputable def evalMsgReal (a : Salt) (k : CV)
    (m : MDMsg B L) (r : RealSt Salt CV B L) :
    ProbComp (CV × RealSt Salt CV B L) :=
  evalPrefReal a [] k m.val r >>= fun z =>
    match z.2.outTbl m with
    | some y => pure (y, z.2)
    | none =>
      let q := (a, (z.1, MDBlock.len ⟨m.val.length, Nat.lt_succ_of_le m.property⟩))
      match z.2.tbl q with
      | some y => pure (y, { z.2 with outTbl := Function.update z.2.outTbl m (some y) })
      | none => ProbComp.uniform CV >>= fun y =>
        pure (y, { z.2 with
          tbl := Function.update z.2.tbl q (some y)
          outTbl := Function.update z.2.outTbl m (some y) })

/-- Evaluate one message lazily against `IdealSt`. -/
@[expose] public noncomputable def evalMsgIdeal (k : CV) (m : MDMsg B L) (s : IdealSt Salt CV B L) :
    ProbComp (CV × IdealSt Salt CV B L) :=
  evalPrefIdeal [] k m.val s >>= fun z =>
    match z.2.outTbl m with
    | some y => pure (y, z.2)
    | none => ProbComp.uniform CV >>= fun y =>
      pure (y, { z.2 with outTbl := Function.update z.2.outTbl m (some y) })

/-- Evaluate one message lazily against `DefSt`. -/
@[expose] public noncomputable def evalMsgDef (m : MDMsg B L) (d : DefSt Salt CV B L) :
    ProbComp (CV × DefSt Salt CV B L) :=
  let dom₁ := evalPrefDef [] m.val d.dom
  match d.outTbl m with
  | some y => pure (y, { d with dom := dom₁ })
  | none => ProbComp.uniform CV >>= fun y =>
    pure (y, { d with dom := dom₁, outTbl := Function.update d.outTbl m (some y) })

/-- Full lazy real PRF loop returning `(output, bad)`. -/
@[expose] public noncomputable def realLoop (a : Salt) (k : CV)
    (B' : Salt × Option (State × CV) →
      ProbOracleComp (fun _ : OracleDom Salt CV B L => CV) ((MDMsg B L × State) ⊕ Bool)) :
    ℕ → Option (State × CV) → RealSt Salt CV B L → ProbComp (Bool × Bool)
  | 0, st, r =>
    runAdvReal a (B' (a, st)) r >>= fun z =>
      match z.1 with
      | Sum.inr b => pure (b, z.2.bad)
      | Sum.inl _ => pure (false, z.2.bad)
  | rem' + 1, st, r =>
    runAdvReal a (B' (a, st)) r >>= fun z =>
      match z.1 with
      | Sum.inr b => pure (b, z.2.bad)
      | Sum.inl (m, st') =>
        evalMsgReal a k m z.2 >>= fun w => realLoop a k B' rem' (some (st', w.1)) w.2

omit [Fintype Salt] [Fintype B] in
/-- Uniform unfolding lemma for `realLoop`. -/
public theorem realLoop_eq (a : Salt) (k : CV)
    (B' : Salt × Option (State × CV) →
      ProbOracleComp (fun _ : OracleDom Salt CV B L => CV) ((MDMsg B L × State) ⊕ Bool))
    (rem : ℕ) (st : Option (State × CV)) (r : RealSt Salt CV B L) :
    realLoop a k B' rem st r =
      runAdvReal a (B' (a, st)) r >>= fun z =>
        match z.1, rem with
        | Sum.inr b, _ => pure (b, z.2.bad)
        | Sum.inl _, 0 => pure (false, z.2.bad)
        | Sum.inl (m, st'), rem' + 1 =>
          evalMsgReal a k m z.2 >>= fun w => realLoop a k B' rem' (some (st', w.1)) w.2 := by
  cases rem
  · dsimp only [realLoop]
    congr 1
    funext ⟨resp, r₁⟩
    cases resp <;> rfl
  · dsimp only [realLoop]
    congr 1
    funext ⟨resp, r₁⟩
    cases resp <;> rfl

/-- Full coupled ideal PRF loop returning `(output, bad)`. -/
@[expose] public noncomputable def idealLoop (a : Salt) (k : CV)
    (B' : Salt × Option (State × CV) →
      ProbOracleComp (fun _ : OracleDom Salt CV B L => CV) ((MDMsg B L × State) ⊕ Bool)) :
    ℕ → Option (State × CV) → IdealSt Salt CV B L → ProbComp (Bool × Bool)
  | 0, st, s =>
    runAdvIdeal a (B' (a, st)) s >>= fun z =>
      match z.1 with
      | Sum.inr b => pure (b, z.2.bad)
      | Sum.inl _ => pure (false, z.2.bad)
  | rem' + 1, st, s =>
    runAdvIdeal a (B' (a, st)) s >>= fun z =>
      match z.1 with
      | Sum.inr b => pure (b, z.2.bad)
      | Sum.inl (m, st') =>
        evalMsgIdeal k m z.2 >>= fun w => idealLoop a k B' rem' (some (st', w.1)) w.2

omit [Fintype Salt] [Fintype B] in
/-- Uniform unfolding lemma for `idealLoop`. -/
public theorem idealLoop_eq (a : Salt) (k : CV)
    (B' : Salt × Option (State × CV) →
      ProbOracleComp (fun _ : OracleDom Salt CV B L => CV) ((MDMsg B L × State) ⊕ Bool))
    (rem : ℕ) (st : Option (State × CV)) (s : IdealSt Salt CV B L) :
    idealLoop a k B' rem st s =
      runAdvIdeal a (B' (a, st)) s >>= fun z =>
        match z.1, rem with
        | Sum.inr b, _ => pure (b, z.2.bad)
        | Sum.inl _, 0 => pure (false, z.2.bad)
        | Sum.inl (m, st'), rem' + 1 =>
          evalMsgIdeal k m z.2 >>= fun w => idealLoop a k B' rem' (some (st', w.1)) w.2 := by
  cases rem
  · dsimp only [idealLoop]
    congr 1
    funext ⟨resp, s₁⟩
    cases resp <;> rfl
  · dsimp only [idealLoop]
    congr 1
    funext ⟨resp, s₁⟩
    cases resp <;> rfl

/-- Full deferred ideal loop returning `(dom, advCVs)`. -/
@[expose] public noncomputable def defLoop (a : Salt)
    (B' : Salt × Option (State × CV) →
      ProbOracleComp (fun _ : OracleDom Salt CV B L => CV) ((MDMsg B L × State) ⊕ Bool)) :
    ℕ → Option (State × CV) → DefSt Salt CV B L → ProbComp (Finset (List B) × Finset CV)
  | 0, st, d =>
    runAdvDef a (B' (a, st)) d >>= fun (_, d₁) => pure (d₁.dom, d₁.advCVs)
  | rem' + 1, st, d =>
    runAdvDef a (B' (a, st)) d >>= fun (resp, d₁) =>
      match resp with
      | Sum.inr _ => pure (d₁.dom, d₁.advCVs)
      | Sum.inl (m, st') =>
        evalMsgDef m d₁ >>= fun (y, d₂) => defLoop a B' rem' (some (st', y)) d₂

omit [Fintype Salt] [Fintype B] in
/-- Uniform unfolding lemma for `defLoop`. -/
public theorem defLoop_eq (a : Salt)
    (B' : Salt × Option (State × CV) →
      ProbOracleComp (fun _ : OracleDom Salt CV B L => CV) ((MDMsg B L × State) ⊕ Bool))
    (rem : ℕ) (st : Option (State × CV)) (d : DefSt Salt CV B L) :
    defLoop a B' rem st d =
      runAdvDef a (B' (a, st)) d >>= fun (resp, d₁) =>
        match resp, rem with
        | Sum.inr _, _ => pure (d₁.dom, d₁.advCVs)
        | Sum.inl _, 0 => pure (d₁.dom, d₁.advCVs)
        | Sum.inl (m, st'), rem' + 1 =>
          evalMsgDef m d₁ >>= fun (y, d₂) => defLoop a B' rem' (some (st', y)) d₂ := by
  cases rem
  · dsimp only [defLoop]
    congr 1
    funext ⟨resp, d₁⟩
    cases resp <;> rfl
  · dsimp only [defLoop]
    congr 1
    funext ⟨resp, d₁⟩
    cases resp <;> rfl


end Evaluators

end Cslib.Crypto.AIROM.SaltedMD
