/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.CursorMoves
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.DetectorMaxExpr
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.VectorCallSpace
public import CslibFrontier.Computability.LogSpaceDerandomization.HierarchyNumExpr
public import CslibFrontier.Computability.StreamArithmetic.NumSchedule
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ProcGuard

/-!
# Port digits of a copy descriptor

A contributing copy descriptor reads the earlier row at the parent of its source. At that
parent it also obtains the source detectors used for the copy weight. A primary copy
uses weight one, so its arithmetic expression has no detector leaves. The same weighted
product is used for the parent line of a reward vector. The guarded numeric root
reuses the signed-digit schedule with relative digit requests.

## Main results

* `Desc.copyCall_of_pos`: the earlier row context and source parent of a contributing copy.
* `copyPortDigits_value`: the normalized product of the copy weight and the earlier port value.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment

open Cslib.Probability Cslib.SignedDigitStream Cslib.StreamArithmetic
open Matrix.FourthRootHierarchyParams

open Classical in
/-- A contributing copy enters the parent through the source symbol and reads the first
port of the earlier copy task. -/
theorem Desc.copyCall_of_pos {HP : FourthRootHierarchyParams 16 1 16 32 8}
    {P N M d : ℕ} [Fact P.Prime] [NeZero N] {B : HierarchyBase HP} {E : ℕ → Estimates P HP}
    (Q : PortSystem B E N) (D : Desc HP.m) (p : EstimatorParams) (τ : RowTask P HP)
    (σ : Environment P 3) {x y : ZMod P} {i j : Fin (HP.m + 1)} (hk : D.kind = .copy i j)
    (hpos : D.pos Q p τ M d σ x = some y) :
    let k := D.exponent τ.frame.a d
    let clock := D.budget τ.frame.a M d
    let env := D.move τ p.walk M d σ
    let port := (D.ports N).1
    let parent := HierarchyBase.parent HP x
    D.firstRowCall p (.ofTask τ) HP.k N M d P (ofEnv σ) =
      some ⟨.ofTask (τ.copy k i j), clock, ofEnv env, port.val⟩ ∧ clock + d ≤ M ∧
      copyEnter HP.m i x.val = (true, parent.val) ∧
      copyComplete HP.m P i parent.val = (true, x.val) ∧
      ∃ z, Q.pos (τ.copy k i j) clock env parent port = some z ∧
        childVertex HP j z = some y := by
  intro k clock env port parent
  unfold Desc.pos at hpos
  split at hpos
  · rename_i hready
    obtain ⟨hpt, -⟩ := Option.filter_eq_some_iff.mp hpos
    have hadm := hready.1
    have hline : D.line τ.frame.a d = some (.copy k i j) := by
      simp only [Desc.line, hk, DescKind.line, k]
    rw [hline, PortSystem.termPt, PortSystem.linePt] at hpt
    have hi : HierarchyBase.symbol HP x = i := by
      by_contra hn
      simp [hn] at hpt
    dsimp only at hpt
    rw [ite_eq_left hi, PortSystem.single] at hpt
    have hzero : (D.ports N).2 = 0 := by
      by_contra hn
      simp [hn] at hpt
    rw [ite_eq_left hzero] at hpt
    have hcall : D.firstRowCall p (.ofTask τ) HP.k N M d P (ofEnv σ) =
        some ⟨.ofTask (τ.copy k i j), clock, ofEnv env, port.val⟩ := by
      rw [Desc.firstRowCall_of_admissible _ _ _ _ hadm, DescKind.firstRowTask_ofTask]
      simp only [hk, Option.map_some, k, clock, env, port]
      rfl
    have henter := (copyEnter_eq_true_iff i x parent).mpr ⟨hi, rfl⟩
    exact ⟨hcall, hadm.budget_add_slack_le, henter,
      (copyEnter_eq_true_iff_copyComplete x.val_lt).mp henter, Option.bind_eq_some_iff.mp hpt⟩
  · cases hpos

/-- The operands of a value multiplied by the copy weight. -/
inductive CopyWeightedInput where
  /-- The earlier row or vector value, in its output unit. -/
  | value
  /-- An earlier source detector at the parent, in the unit interval. -/
  | detector (index : ℕ)
  deriving DecidableEq

private def copyWeightExpr (primary : Bool) (rounds : ℕ) : NumExpr CopyWeightedInput :=
  if primary then .const 1 1 else exprκ 0 (detectorMaxExpr CopyWeightedInput.detector rounds)

/-- Multiply the value by the copy weight. The primary copy has no detector leaves. -/
def copyWeightedExpr (primary : Bool) (rounds : ℕ) : NumExpr CopyWeightedInput :=
  .mul (.leaf .value) (copyWeightExpr primary rounds)

private theorem copyWeightedExpr_noReciprocal (primary : Bool) (rounds : ℕ) :
    (copyWeightedExpr primary rounds).NoReciprocal := by
  have maxFree (r : ℕ) :
      (detectorMaxExpr CopyWeightedInput.detector r).NoReciprocal := by
    induction r with
    | zero => trivial
    | succ r ih => exact ⟨ih, trivial⟩
  cases primary
  · refine ⟨trivial, ?_⟩
    change (exprκ 0 (detectorMaxExpr CopyWeightedInput.detector rounds)).NoReciprocal
    exact exprκ_noReciprocal 0 _ (maxFree rounds)
  · exact ⟨trivial, trivial⟩

/-- The selected earlier row supplies the copied value. The other leaves read
the indexed source detector of the same child row. -/
@[expose] def CopyWeightedInput.lowerAddress {m : ℕ} (child : RowCallData m) :
    CopyWeightedInput → RowCallData m ⊕ ℕ
  | .value => .inl child
  | .detector i => .inr (i)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace in
/-- Route a selected arithmetic leaf to an earlier row port or source detector.
An internal arithmetic node is still handled by the numeric schedule. -/
theorem budget_copyWeightedLeafAddress {m : ℕ} {α : Type}
    {enc : α ↪ List Bool} {V : α → ℕ}
    (primary : Bool) (rounds : ℕ) {child : α → RowCallData m}
    {node : α → (copyWeightedExpr primary rounds).ScheduledNode}
    (hchild : ComputableInSpace child enc encRowCallData V)
    (hnode : ComputableInSpace node enc
      (encFinite (copyWeightedExpr primary rounds).ScheduledNode) V) :
    ComputableInSpace (fun x => (node x).val.leaf?.map (CopyWeightedInput.lowerAddress (child x)))
      enc (encOption (encSum (encRowCallData (m := m)) encNat)) V := by
  let e := copyWeightedExpr primary rounds
  have branch (n : e.ScheduledNode) : ComputableInSpace
      (fun x => n.val.leaf?.map (CopyWeightedInput.lowerAddress (child x)))
      enc (encOption (encSum (encRowCallData (m := m)) encNat)) V := by
    cases h : n.val.leaf? with
    | none => exact budget_const none
    | some input =>
      cases input with
      | value => exact budget_optionSome (budget_sumInl hchild)
      | detector i =>
        exact budget_optionSome (budget_sumInr (budget_const i))
  exact finite_cases (tagEncoding := encFinite e.ScheduledNode) hnode branch

/-- Reconstruct the extensional row or vector request for an indexed leaf. -/
def CopyWeightedInput.lowerCall {m : ℕ} (child : RowCallData m) (input : CopyWeightedInput) :
    RowCallData m ⊕ VecCallData :=
  (input.lowerAddress child).map id child.sourceDetectorCall

/-- Interpret the value and indexed detector leaves of the copy expression. -/
def CopyWeightedInput.readDigit (value : ℕ → Dig) (detector : ℕ → ℕ → Dig) :
    CopyWeightedInput → ℕ → Dig
  | .value => value
  | .detector i => detector i

/-- The typed row and vector calls supply the original copy expression's leaf digit. -/
theorem CopyWeightedInput.readDigit_lowerCall {m : ℕ} (input : CopyWeightedInput)
    (child : RowCallData m) (row : RowCallData m → ℕ → Dig)
    (vector : VecCallData → ℕ → Dig)
    (t : ℕ) :
    (input.lowerCall child).elim (fun r => row r t) (fun v => vector v t) =
      CopyWeightedInput.readDigit (row child) (fun l => vector (child.sourceDetectorCall l))
        input t := by
  cases input <;> rfl

/-- Multiply an earlier value by the copy weight, preserving the value's output unit. -/
noncomputable def copyWeightedDigits (primary : Bool) (rounds : ℕ) (value : ℕ → Dig)
    (detector : ℕ → ℕ → Dig) (t : ℕ) : Dig :=
  NumCtx.dig (CopyWeightedInput.readDigit value detector)
    ⟨.main (copyWeightedExpr primary rounds), t, 0⟩

/-- The copy stream is the digit of the weight expression at the root places. -/
theorem copyWeightedDigits_eq (primary : Bool) (rounds : ℕ) (value : ℕ → Dig)
    (detector : ℕ → ℕ → Dig) (place : ℕ) :
    copyWeightedDigits primary rounds value detector place =
      NumCtx.dig (CopyWeightedInput.readDigit value detector)
        ⟨.main (copyWeightedExpr primary rounds), place, 0⟩ := by
  unfold copyWeightedDigits
  rfl

open NumExpr Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace in
/-- Run a node of the copy expression when the descriptor has selected a parent and
an earlier row. A rejected copy answers zero without any numeric or lower-row requests. -/
noncomputable def copyWeightedNodeProc {primary : Bool} {rounds : ℕ}
    (node : (copyWeightedExpr primary rounds).ScheduledNode) :
    let e := copyWeightedExpr primary rounds
    Proc (encPair encBool (encScheduleContext e)) (encRelativeScheduledRequest e)
      encDig encDig := by
  classical
  let e := copyWeightedExpr primary rounds
  let ctx := encScheduleContext e
  have sameNode := budget_decideEq (encScheduleContext_node_budget e (snd encBool ctx))
    (budget_const (encB := encOption (encFinite e.ScheduledNode)) (some node))
  exact ((ScheduleContext.relativeProc node).comap Prod.snd
    (snd encBool ctx)).guard zeroDig (budget_boolAnd (fst encBool ctx) sameNode)

open NumExpr in
/-- The guarded entry node of the copy expression. -/
noncomputable abbrev copyWeightedRootProc (primary : Bool) (rounds : ℕ) :=
  copyWeightedNodeProc (primary := primary) (rounds := rounds)
    ⟨.main _, (copyWeightedExpr primary rounds).main_mem_nodes⟩

open NumExpr Turing.MultiTapeTM in
/-- A guarded node returns the specified signed digit and restores the shared state.
Only saved requests of an enabled node need child answers. -/
theorem copyWeightedNodeProc_runsTo {S : Type} {primary : Bool} {rounds : ℕ}
    (enabled : Bool) (node : (copyWeightedExpr primary rounds).ScheduledNode)
    (ctx : (copyWeightedExpr primary rounds).ScheduleContext)
    (hnode : ctx.node = some node) (hleaf : node.val.leaf? = none)
    (ht : ctx.place ≤ ctx.cap) (ho : ctx.outer ≤ ctx.cap)
    (read : CopyWeightedInput → ℕ → Dig) (s : S) :
    let proc := copyWeightedNodeProc node
    ∀ (oracle : Option (copyWeightedExpr primary rounds).RelativeOperandCall → S → Dig × S),
      (enabled = true → ∀ z q, proc.Saves (enabled, ctx) z q →
        oracle q s = ScheduledNode.answer node ctx.place ctx.outer
          (fun input j state => (read input j, state)) (ctx.resolveTagged q) s) →
      proc.raw.RunsTo (enabled, ctx) oracle (proc.start (enabled, ctx), none) s
        (if enabled then NumCtx.dig read ⟨node.val, ctx.place, ctx.outer⟩ else zeroDig, s) := by
  intro proc oracle agree
  cases enabled with
  | false =>
    have run := proc.runsTo_raw (false, ctx) oracle s
    suffices result : (proc.script (false, ctx)).run oracle s = (zeroDig, s) by
      exact result ▸ run
    dsimp only [proc, copyWeightedNodeProc]
    rw [Proc.run_guard]
    rfl
  | true =>
    let absolute := ScheduledNode.answer node ctx.place ctx.outer
      (fun i j (state : S) => (read i j, state))
    let answer := fun q state => absolute (ctx.resolveTagged q) state
    have restored (q : Option (copyWeightedExpr primary rounds).RelativeOperandCall) :
        (answer q s).2 = s := by
      change (absolute (ctx.resolveTagged q) s).2 = s
      cases ctx.resolveTagged q with
      | none => rfl
      | some r =>
        exact congrArg Prod.snd (NumCtx.run_eq_dig read (fun _ _ => rfl)
          (r.context ⟨node.val, ctx.place, ctx.outer⟩))
    have same : ((ScheduleContext.proc node).script ctx).run absolute s =
        (NumCtx.dig read ⟨node.val, ctx.place, ctx.outer⟩, s) := by
      change ((ScheduleContext.proc node).script ctx).run
        (ScheduledNode.answer node ctx.place ctx.outer (fun i j state => (read i j, state))) s = _
      rw [ScheduleContext.run_proc node ctx hleaf ht ho]
      exact NumCtx.run_eq_dig read (fun _ _ => rfl) _
    have localRun := (ScheduleContext.proc node).runsTo_raw ctx absolute s
    rw [same] at localRun
    have relative := ScheduleContext.relativeProc_runsTo hnode absolute s _ localRun
    have result : (proc.script (true, ctx)).run answer s =
        (NumCtx.dig read ⟨node.val, ctx.place, ctx.outer⟩, s) := by
      dsimp only [proc, copyWeightedNodeProc]
      rw [Proc.run_guard, Proc.script_comap]
      simp only [hnode, decide_true, Bool.and_true, ↓reduceIte]
      exact ((ScheduleContext.relativeProc node).runsTo_raw ctx answer s).unique relative
    have run := proc.runsTo_raw (true, ctx) answer s
    rw [result] at run
    exact (run.congr (Inv := fun live => live = s) (by
      intro z q live saved eqState
      subst live
      exact ⟨(agree rfl z q saved).symm, restored q⟩) rfl).1

open NumExpr Turing.MultiTapeTM in
/-- The root reads values and detectors at the selected parent and produces the
copy expression's prescribed signed digit. -/
theorem copyWeightedRootProc_runsTo {S : Type} (primary enabled : Bool) (rounds cap t : ℕ)
    (ht : t ≤ cap) (value : ℕ → Dig) (detector : ℕ → ℕ → Dig) (s : S) :
    let e := copyWeightedExpr primary rounds
    let ctx := ScheduleContext.root e cap t
    let root : e.ScheduledNode := ⟨.main e, e.main_mem_nodes⟩
    let proc := copyWeightedRootProc primary rounds
    ∀ (oracle : Option e.RelativeOperandCall → S → Dig × S),
      (enabled = true → ∀ z q, proc.Saves (enabled, ctx) z q →
        oracle q s = ScheduledNode.answer root t 0
          (fun input j state => (CopyWeightedInput.readDigit value detector input j, state))
          (ctx.resolveTagged q) s) →
      proc.raw.RunsTo (enabled, ctx) oracle (proc.start (enabled, ctx), none) s
        (if enabled then copyWeightedDigits primary rounds value detector t else zeroDig, s) := by
  intro e ctx root proc oracle agree
  exact copyWeightedNodeProc_runsTo enabled root ctx rfl rfl ht (Nat.zero_le _)
    (CopyWeightedInput.readDigit value detector) s oracle agree

open NumExpr Turing.MultiTapeTM in
private theorem copyWeightedNodeProc_saved_relative {primary : Bool} {rounds : ℕ}
    (node : (copyWeightedExpr primary rounds).ScheduledNode)
    {ctx : (copyWeightedExpr primary rounds).ScheduleContext} (hnode : ctx.node = some node)
    {z : (copyWeightedNodeProc node).Z}
    {req : Option (copyWeightedExpr primary rounds).RelativeOperandCall}
    (saved : (copyWeightedNodeProc node).Saves (true, ctx) z req) :
    (ScheduleContext.relativeProc node).Saves ctx z req := by
  classical
  change (if true && decide (ctx.node = some node)
    then (ScheduleContext.relativeProc node).Saves ctx z req else False) at saved
  simpa only [hnode, decide_true, Bool.and_true, ↓reduceIte] using saved

open NumExpr Turing.MultiTapeTM in
/-- Each saved request carries the destination of its resolved child.
An administrative request has no active node in either representation. -/
theorem copyWeightedNodeProc_saved_node {primary : Bool} {rounds : ℕ}
    (node : (copyWeightedExpr primary rounds).ScheduledNode)
    {ctx : (copyWeightedExpr primary rounds).ScheduleContext} (hnode : ctx.node = some node)
    {z : (copyWeightedNodeProc node).Z}
    {req : Option (copyWeightedExpr primary rounds).RelativeOperandCall}
    (saved : (copyWeightedNodeProc node).Saves (true, ctx) z req) :
    (ctx.step (ctx.resolveTagged req)).node = req.map RelativeOperandCall.node := by
  exact ScheduleContext.relativeProc_saved_node hnode
    (copyWeightedNodeProc_saved_relative node hnode saved)

open NumExpr Turing.MultiTapeTM in
/-- Each issued copy request preserves the tighter cap of the root expression. -/
theorem copyWeightedNodeProc_saved_within {primary : Bool} {rounds : ℕ}
    (node : (copyWeightedExpr primary rounds).ScheduledNode)
    {ctx : (copyWeightedExpr primary rounds).ScheduleContext} (hnode : ctx.node = some node)
    {z : (copyWeightedNodeProc node).Z}
    {req : Option (copyWeightedExpr primary rounds).RelativeOperandCall}
    (saved : (copyWeightedNodeProc node).Saves (true, ctx) z req) {limit : ℕ}
    (room : limit ≤ ctx.cap)
    (legal : ({ ctx with cap := limit } : (copyWeightedExpr primary rounds).ScheduleContext).Legal
      limit (gapBound (copyWeightedExpr primary rounds))) :
    ({ ctx.step (ctx.resolveTagged req) with cap := limit } :
      (copyWeightedExpr primary rounds).ScheduleContext).Legal
      limit (gapBound (copyWeightedExpr primary rounds)) :=
  ScheduleContext.relativeProc_saved_within hnode
    (copyWeightedNodeProc_saved_relative node hnode saved) room legal

open NumExpr Turing.MultiTapeTM in
/-- Each outgoing copy request descends in the numeric schedule and fits the unary
cap. A disabled node cannot suspend. The charge includes the finite destination tag. -/
theorem copyWeightedNodeProc_charge {primary : Bool} {rounds : ℕ} (enabled : Bool)
    (node : (copyWeightedExpr primary rounds).ScheduledNode)
    (ctx : (copyWeightedExpr primary rounds).ScheduleContext)
    (hnode : ctx.node = some node)
    (hcap : ctx.Legal ctx.cap (gapBound (copyWeightedExpr primary rounds))) :
    let e := copyWeightedExpr primary rounds
    let proc := copyWeightedNodeProc node
    ∀ {q : Option e.RelativeOperandCall} {z : proc.Z}, proc.Saves (enabled, ctx) z q →
      let child := ctx.step (ctx.resolveTagged q)
      enabled = true ∧ child.Legal ctx.cap (gapBound e) ∧ child.rank < ctx.rank ∧
        (proc.enc z).length + 2 * (encRelativeScheduledRequest e q).length +
          66 * child.place ≤
            66 * ctx.place + node.val.slack + 4 * node.val.gap +
              4 * Nat.card e.ScheduledNode + 16 := by
  intro e proc q z saved
  classical
  change (if enabled && decide (ctx.node = some node)
    then (ScheduleContext.relativeProc node).Saves ctx z q else False) at saved
  simp only [hnode, decide_true, Bool.and_true] at saved
  cases enabled with
  | false => exact False.elim saved
  | true =>
    exact ⟨rfl, ScheduleContext.relativeProc_saved_charge
      (copyWeightedExpr_noReciprocal primary rounds) hcap hnode saved⟩

open NumExpr Turing.MultiTapeTM in
/-- Each outgoing copy request descends in the numeric schedule and fits the unary
cap. A disabled root cannot suspend. Only the child's relative place and a fixed
allowance are needed to account for the local frame and encoded operand request. -/
theorem copyWeightedRootProc_charge (primary enabled : Bool) (rounds cap t : ℕ) :
    let e := copyWeightedExpr primary rounds
    let root : e.ScheduledNode := ⟨.main e, e.main_mem_nodes⟩
    let ctx := ScheduleContext.root e cap t
    let proc := copyWeightedRootProc primary rounds
    ∀ {q : Option e.RelativeOperandCall} {z : proc.Z},
      t + e.height * gapBound e ≤ cap → proc.Saves (enabled, ctx) z q →
      let child := ctx.step (ctx.resolveTagged q)
      enabled = true ∧ child.Legal cap (gapBound e) ∧ child.rank < ctx.rank ∧
        (proc.enc z).length + 2 * (encRelativeScheduledRequest e q).length +
          66 * child.place ≤
            66 * t + root.val.slack + 4 * root.val.gap + 4 * Nat.card e.ScheduledNode + 16 := by
  intro e root ctx proc q z room saved
  exact copyWeightedNodeProc_charge enabled root ctx rfl (ScheduleContext.root_legal e room) saved

/-- The weighted digits represent a row port or a reward at the parent in its original unit.
Detector streams need only agree for a nonprimary copy. -/
theorem copyWeightedDigits_value {P : ℕ} (i : Fin (concreteParams.m + 1))
    (σ : Environment P 3) (z : ZMod P) (V : ℕ → Environment P 3 → ZMod P → ℝ)
    (value : ℕ → Dig) (detector : ℕ → ℕ → Dig) {U v : ℝ}
    (hv : U * streamVal (fun t => (value t).val) = v)
    (hvBound : |streamVal (fun t => (value t).val)| ≤ 1)
    (hdet : i ≠ 0 → ∀ l < concreteParams.k,
      (streamVal (fun t => (detector l t).val)) = V l σ z ∧ |V l σ z| ≤ 1) :
    U * streamVal (fun t =>
      (copyWeightedDigits (decide (i = 0)) concreteParams.k value detector t).val) =
        copyWeightFn i (maxVec V concreteParams.k σ z) * v := by
  let a o := streamVal fun t => (CopyWeightedInput.readDigit value detector o t).val
  let W := copyWeightExpr (decide (i = 0)) concreteParams.k
  have hw : W.Valid a ∧ W.eval a = copyWeightFn i (maxVec V concreteParams.k σ z) := by
    by_cases hi : i = 0
    · simp [W, copyWeightExpr, hi, NumExpr.Valid, NumExpr.eval, copyWeightFn]
    · have hdet' (l : ℕ) (hl : l < concreteParams.k) :
          a (.detector l) = V l σ z ∧ |a (.detector l)| ≤ 1 := by
        obtain ⟨h, hb⟩ := hdet hi l hl
        change a (.detector l) = _ at h
        exact ⟨h, h ▸ hb⟩
      obtain ⟨hvalid, hval⟩ := detectorMaxExpr_spec CopyWeightedInput.detector V σ z
        concreteParams.k hdet'
      obtain ⟨hκ, hκval⟩ := exprκ_spec 0 hvalid
      rw [show W = exprκ 0 (detectorMaxExpr CopyWeightedInput.detector concreteParams.k)
        from by simp [W, copyWeightExpr, hi], copyWeightFn, ite_eq_right hi]
      exact ⟨hκ, by simpa only [hval, pow_zero, one_mul] using hκval⟩
  have hvalid : (copyWeightedExpr (decide (i = 0)) concreteParams.k).Valid a := ⟨hvBound, hw.1⟩
  unfold copyWeightedDigits
  rw [NumExpr.streamVal_dig _ hvalid]
  change U * (a .value * W.eval a) = _
  rw [hw.2, ← mul_assoc, show U * a .value = v from hv, mul_comm]

open Classical in
private theorem copyPortDigits_of_streams {P N : ℕ} [Fact P.Prime] [NeZero N]
    {B : HierarchyBase concreteParams} {E : ℕ → Estimates P concreteParams}
    (Q : PortSystem B E N) (D : Desc concreteParams.m) (p : EstimatorParams)
    (τ : RowTask P concreteParams) {M d : ℕ} (σ : Environment P 3) (x : ZMod P)
    {i j : Fin (concreteParams.m + 1)} (hk : D.kind = .copy i j)
    (c : ℕ) (hcap : lineCap concreteParams ≤ (2 : ℝ) ^ c)
    (hE : (E (D.budget τ.frame.a M d)).Shaped) (row : ℕ → Dig) (detector : ℕ → ℕ → Dig) :
    let k := D.exponent τ.frame.a d
    let clock := D.budget τ.frame.a M d
    let env := D.move τ p.walk M d σ
    let z := HierarchyBase.parent concreteParams x
    let V (i' : ℕ) := (E clock).vec (sourceDetector (τ.copyFrame k i j) (τ.stage - 1) i')
    ((2 : ℝ) ^ c * streamVal (fun t => (row t).val) =
      Q.val (τ.copy k i j) clock env z (D.ports N).1) →
    (i ≠ 0 → ∀ i' < concreteParams.k, (streamVal fun t => (detector i' t).val) = V i' env z) →
    (2 : ℝ) ^ c * streamVal (fun t =>
      (copyWeightedDigits (decide (i = 0)) concreteParams.k row detector t).val) =
      Q.termVal τ (D.line τ.frame.a d) clock env x (D.ports N) := by
  intro k clock env z V hrow hdet
  have hU : 0 < (2 : ℝ) ^ c := by positivity
  have hrowBound : |streamVal (fun t => (row t).val)| ≤ 1 := by
    obtain ⟨hl, hh⟩ := Q.val_mem hE (τ.copy k i j) env z (D.ports N).1
    have hb : |Q.val (τ.copy k i j) clock env z (D.ports N).1| ≤ (2 : ℝ) ^ c := by
      rw [abs_of_nonneg hl]
      exact hh.trans (tableCap_le_lineCap.trans hcap)
    rw [← hrow, abs_mul, abs_of_pos hU] at hb
    exact (mul_le_mul_iff_right₀ hU).mp (by simpa only [mul_one] using hb)
  rw [copyWeightedDigits_value i env z V row detector hrow hrowBound]
  · simp only [Desc.line, hk, DescKind.line, PortSystem.termVal, PortSystem.lineVal, k, V, z]
  · intro hi l hl
    have hmem : V l env z ∈ Set.Icc 0 1 := hE.vec _ _ _
    rw [abs_of_nonneg hmem.1]
    exact ⟨hdet hi l hl, hmem.2⟩

open Classical in
/-- The arithmetic output of a contributing copy represents its port value. The row digit
and all requested detector digits use a smaller budget and the source parent. -/
theorem copyPortDigits_value {P N : ℕ} [Fact P.Prime] [NeZero N]
    {B : HierarchyBase concreteParams} {E : ℕ → Estimates P concreteParams}
    (Q : PortSystem B E N) (D : Desc concreteParams.m) (p : EstimatorParams)
    (τ : RowTask P concreteParams) {M d : ℕ} (σ : Environment P 3) {x y : ZMod P}
    {i j : Fin (concreteParams.m + 1)} (hk : D.kind = .copy i j)
    (hpos : D.pos Q p τ M d σ x = some y) (c : ℕ) (hcap : lineCap concreteParams ≤ (2 : ℝ) ^ c)
    (hE : (E (D.budget τ.frame.a M d)).Shaped)
    (readRow : RowCallData concreteParams.m → ℕ → ℕ → Dig) (readVec : VecCallData → ℕ → ℕ → Dig)
    (hrow : ∀ (task : RowTask P concreteParams) (clock : ℕ) (env : Environment P 3)
      (port : Fin N) (z : ZMod P), clock + d ≤ M → (2 : ℝ) ^ c * streamVal (fun t =>
        (readRow ⟨.ofTask task, clock, ofEnv env, port.val⟩ z.val t).val) =
          Q.val task clock env z port)
    (hvec : i ≠ 0 → ∀ (task : VecTask P) (clock : ℕ) (env : Environment P 3) (z : ZMod P),
      clock + d ≤ M → (streamVal fun t => (readVec ⟨.ofTask task, clock, ofEnv env⟩ z.val t).val) =
        (E clock).vec task env z) :
    let z := HierarchyBase.parent concreteParams x
    ∃ call : RowCallData concreteParams.m,
      D.firstRowCall p (.ofTask τ) concreteParams.k N M d P (ofEnv σ) = some call ∧
      call.clock + d ≤ M ∧ copyEnter concreteParams.m i x.val = (true, z.val) ∧
      copyComplete concreteParams.m P i z.val = (true, x.val) ∧
      (2 : ℝ) ^ c * streamVal (fun t => (copyWeightedDigits (decide (i = 0)) concreteParams.k
        (readRow call z.val) (fun l => readVec (call.sourceDetectorCall l) z.val) t).val) =
      Q.termVal τ (D.line τ.frame.a d) (D.budget τ.frame.a M d) (D.move τ p.walk M d σ)
        x (D.ports N) := by
  intro z
  let k := D.exponent τ.frame.a d
  let clock := D.budget τ.frame.a M d
  let env := D.move τ p.walk M d σ
  let port := (D.ports N).1
  let child := τ.copy k i j
  let call : RowCallData concreteParams.m := ⟨.ofTask child, clock, ofEnv env, port.val⟩
  obtain ⟨hcall, hclock, henter, hrestore, -⟩ := D.copyCall_of_pos Q p τ σ hk hpos
  refine ⟨call, hcall, hclock, henter, hrestore, ?_⟩
  apply copyPortDigits_of_streams Q D p τ σ x hk c hcap hE
  · exact hrow child clock env port z hclock
  · intro hi l _
    change (streamVal fun t => (readVec (RowCallData.sourceDetectorCall
      (⟨.ofTask child, clock, ofEnv env, port.val⟩ : RowCallData concreteParams.m) l)
      z.val t).val) = _
    rw [RowCallData.sourceDetectorCall_ofTask]
    exact hvec hi (sourceDetector child.frame child.stage l) clock env z hclock

end Matrix.HierarchyParams.H4RankEnvironment
