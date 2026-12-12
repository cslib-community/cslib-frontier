/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.ClampedRowDigits
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.CopyPortDigit
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.DescriptorIncrementProc
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.DescriptorRow
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.ExactPortDigit
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.ProductPortDigit
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.RecursiveVisit
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.SinglePortDigit

/-!
# The value digits of a descriptor and a row increment

An exact descriptor reads the first matrix. A preparation, direct or negative descriptor uses
one earlier row. A product reads its right port at the midpoint reached by the left port, and
a copy reads its row and detector digits at the source parent. All branches use the same
port-value unit.

The endpoint test handles these same branches and restores the shared cursor.

The signed descriptor procedure multiplies this value by the descriptor's coefficient. Summing
the resulting streams gives the group's row increment in its clamp unit. These statements
specify the digits in terms of earlier row and vector answers for use in the evaluator proof.
`PortSystem.exists_at_of_digitStreams` extends the lower ports using the generated retention
decisions and the clamped row they encode.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment

open Cslib.Complexity Cslib.Probability Cslib.RowCompression Cslib.SignedDigitStream
open Cslib.StreamArithmetic Matrix.FourthRootHierarchyParams NormalizedMoments

/-- Earlier table answers used by a descriptor. The natural cursor is passed separately from
the request, which identifies the task, budget, environment and, for rows, the port. -/
structure DescriptorRead (m : ℕ) where
  /-- Read the position of a row port at the cursor. -/
  position : RowCallData m → ℕ → Option ℕ
  /-- Read a digit of a row port at the cursor in the common port unit. -/
  row : RowCallData m → ℕ → ℕ → Dig
  /-- Read a vector digit at the cursor in the unit interval. -/
  vector : VecCallData → ℕ → ℕ → Dig

/-- Read the digit of a typed lower call at the supplied cursor and place. -/
def DescriptorRead.digitAt {m : ℕ} (read : DescriptorRead m)
    (call : RowCallData m ⊕ VecCallData) (x t : ℕ) : Dig :=
  call.elim (fun row => read.row row x t) fun vector => read.vector vector x t

/-- Earlier answers agree with the represented rows and vectors at budgets at least
the group slack below the current budget. -/
structure DescriptorRead.Agrees {P N : ℕ} [Fact P.Prime]
    {HP : FourthRootHierarchyParams 16 1 16 32 8} {B : HierarchyBase HP}
    {E : ℕ → Estimates P HP}
    (read : DescriptorRead HP.m) (Q : PortSystem B E N) (c M d : ℕ) : Prop where
  position : Q.PositionReadAgrees M d ⊤ read.position
  row (task : RowTask P HP) (clock : ℕ) (env : Environment P 3) (port : Fin N)
      (x : ZMod P) (hclock : clock + d ≤ M) :
    (2 : ℝ) ^ c * streamVal (fun t => (read.row ⟨.ofTask task, clock, ofEnv env, port.val⟩
      x.val t).val) = Q.val task clock env x port
  vector (task : VecTask P) (clock : ℕ) (env : Environment P 3) (x : ZMod P)
      (hclock : clock + d ≤ M) :
    (streamVal fun t => (read.vector ⟨.ofTask task, clock, ofEnv env⟩ x.val t).val) =
      (E clock).vec task env x

/-- Read the value operand of a descriptor after the endpoint test. Product and copy reads
use the midpoint and parent cursor respectively. Missing calls supply the zero stream. -/
noncomputable def Desc.portDigits {α : Type} {enc : α ↪ List Bool} (D : Desc concreteParams.m)
    (F : PairedTimeLayerFamily enc) (a : α) (c : ℕ) (p : EstimatorParams)
    (τ : RowTaskData concreteParams.m) (N M d P : ℕ) (σ : EnvData 3) (x : ℕ)
    (read : DescriptorRead concreteParams.m) : ℕ → Dig :=
  let first := D.firstRowCall p τ concreteParams.k N M d P σ
  match D.kind with
  | .exact => fun t => F.exactPortDigit a c ⟨x, D.left % N, D.exponent τ.frame.a d, t⟩
  | .prep | .direct | .neg =>
    D.singlePortDigits p τ concreteParams.k N M d P σ (fun call => read.row call x)
  | .product =>
    let operands := do
      let left ← first
      let mid ← read.position left x
      let right ← D.secondRowCall p τ concreteParams.k N M d P σ
      pure (productPortDigits c P τ.stage (read.row left x) (read.row right mid))
    operands.getD (fun _ => zeroDig)
  | .copy i _ =>
    let (ok, parent) := copyEnter concreteParams.m i x
    if ok then first.elim (fun _ => zeroDig) fun call =>
      copyWeightedDigits (decide (i = 0)) concreteParams.k (read.row call parent)
        (fun l => read.vector (call.sourceDetectorCall l) parent)
    else fun _ => zeroDig

open NumExpr Turing.MultiTapeTM in
/-- The guarded numeric root reads the copy row and source detectors at the entered
parent. Rejection by the source symbol or descriptor prelude returns the prescribed
zero digit without consulting those lower computations. -/
theorem Desc.copyPortDigit_runsTo {α S : Type} {enc : α ↪ List Bool}
    (D : Desc concreteParams.m) (F : PairedTimeLayerFamily enc) (a : α) (c : ℕ)
    (p : EstimatorParams) (τ : RowTaskData concreteParams.m) (N M d P : ℕ) (σ : EnvData 3)
    (x : ℕ) (read : DescriptorRead concreteParams.m) {i j : Fin (concreteParams.m + 1)}
    (hk : D.kind = .copy i j) (cap t : ℕ) (ht : t ≤ cap) (s : S) :
    let first := D.firstRowCall p τ concreteParams.k N M d P σ
    let move := copyEnter concreteParams.m i x
    let e := copyWeightedExpr (decide (i = 0)) concreteParams.k
    let ctx := ScheduleContext.root e cap t
    let root : e.ScheduledNode := ⟨.main e, e.main_mem_nodes⟩
    let args := (move.1 && first.isSome, ctx)
    let proc := copyWeightedRootProc (decide (i = 0)) concreteParams.k
    ∀ (oracle : Option e.RelativeOperandCall → S → Dig × S),
      (∀ child, move.1 = true → first = some child → child.clock + d ≤ M →
        ∀ z q, proc.Saves args z q → oracle q s = ScheduledNode.answer root t 0
          (fun input k state =>
            (read.digitAt (input.lowerCall child) move.2 k, state))
          (ctx.resolveTagged q) s) →
      proc.raw.RunsTo args oracle (proc.start args, none) s
        (D.portDigits F a c p τ N M d P σ x read t, s) := by
  intro first move e ctx root args proc oracle agree
  let value := first.elim (fun _ => zeroDig) fun child => read.row child move.2
  let detector := first.elim (fun _ _ => zeroDig) fun child l =>
    read.vector (child.sourceDetectorCall l) move.2
  have ran := copyWeightedRootProc_runsTo (decide (i = 0)) args.1 concreteParams.k cap t
    ht value detector s oracle (by
      intro enabled
      obtain ⟨entered, present⟩ := Bool.and_eq_true_iff.mp enabled
      obtain ⟨child, hchild⟩ := Option.isSome_iff_exists.mp present
      have lower := D.firstRowCall_budget_add_slack_le p τ concreteParams.k N M d P σ hchild
      have leaf (input : CopyWeightedInput) (k : ℕ) :
          read.digitAt (input.lowerCall child) move.2 k =
            CopyWeightedInput.readDigit (read.row child move.2)
              (fun l => read.vector (child.sourceDetectorCall l) move.2) input k := by
        exact input.readDigit_lowerCall child (fun r => read.row r move.2)
          (fun v => read.vector v move.2) k
      simpa only [value, detector, hchild, Option.elim_some, leaf] using
        agree child entered hchild lower)
  have digit : D.portDigits F a c p τ N M d P σ x read t =
      if args.1 then copyWeightedDigits (decide (i = 0)) concreteParams.k value detector t
        else zeroDig := by
    change D.portDigits F a c p τ N M d P σ x read t =
      if move.1 && first.isSome then
        copyWeightedDigits (decide (i = 0)) concreteParams.k value detector t else zeroDig
    unfold Desc.portDigits
    rw [hk]
    change (if move.1 then first.elim (fun _ => zeroDig) (fun child =>
      copyWeightedDigits (decide (i = 0)) concreteParams.k (read.row child move.2)
        (fun l => read.vector (child.sourceDetectorCall l) move.2)) else fun _ => zeroDig) t = _
    cases move.1 <;> cases hf : first <;> simp [hf, value, detector]
  exact digit.symm ▸ ran

/-- Interpret the copy digit controller on the shared cursor and its other registers.
The controller enters the parent only after the descriptor has selected a child row. -/
def copyPortParentOracle {m : ℕ} {S : Type} (P : ℕ) (i : Fin (m + 1))
    (child : Option (RowCallData m))
    (read : RowCallData m → (ℕ × S) → Dig × (ℕ × S)) :
    CopyParentRead.Request → (ℕ × S) → CopyParentRead.Answer Dig × (ℕ × S) :=
  CopyParentRead.oracle
    (fun s => child.elim (false, s) fun _ =>
      let move := copyEnter m i s.1
      (move.1, move.2, s.2))
    (fun s => child.elim (zeroDig, s) fun r => read r s)
    (fun s => ((copyComplete m P i s.1).2, s.2))

open Turing.MultiTapeTM in
/-- A copy descriptor enters the parent, reads its weighted digit, and restores
the original cursor and other registers. The lower read obligation holds only at
the selected parent, for the child row whose clock pays the group slack. -/
theorem Desc.copyPortParentRead_runsTo {α S : Type} {enc : α ↪ List Bool}
    (D : Desc concreteParams.m) (F : PairedTimeLayerFamily enc) (a : α) (c : ℕ)
    (p : EstimatorParams) (τ : RowTaskData concreteParams.m) (N M d P : ℕ) (σ : EnvData 3)
    {i j : Fin (concreteParams.m + 1)} (hk : D.kind = .copy i j) (x : ℕ) (hx : x < P)
    (digit : DescriptorRead concreteParams.m) (t : ℕ) (s : S)
    (read : RowCallData concreteParams.m → (ℕ × S) → Dig × (ℕ × S)) :
    let first := D.firstRowCall p τ concreteParams.k N M d P σ
    let proc := CopyParentRead.proc zeroDig
    (∀ row parent, first = some row → row.clock + d ≤ M →
      copyEnter concreteParams.m i x = (true, parent) →
      read row (parent, s) = (copyWeightedDigits (decide (i = 0)) concreteParams.k
        (digit.row row parent) (fun l => digit.vector (row.sourceDetectorCall l) parent) t,
        parent, s)) →
    proc.raw.RunsTo () (copyPortParentOracle P i first read) (proc.start (), none) (x, s)
      (D.portDigits F a c p τ N M d P σ x digit t, x, s) := by
  intro first proc agree
  have ran := proc.runsTo_raw () (copyPortParentOracle P i first read) (x, s)
  suffices result : (proc.script ()).run (copyPortParentOracle P i first read) (x, s) =
      (D.portDigits F a c p τ N M d P σ x digit t, x, s) by
    exact result ▸ ran
  dsimp only [copyPortParentOracle, proc]
  rw [CopyParentRead.run_proc, Desc.portDigits, hk]
  change _ = ((if (copyEnter concreteParams.m i x).1 then
    first.elim (fun _ => zeroDig) fun row =>
      copyWeightedDigits (decide (i = 0)) concreteParams.k
        (digit.row row (copyEnter concreteParams.m i x).2)
        (fun l => digit.vector (row.sourceDetectorCall l) (copyEnter concreteParams.m i x).2)
    else fun _ => zeroDig) t, x, s)
  cases selected : first with
  | none => cases (copyEnter concreteParams.m i x).1 <;> rfl
  | some row =>
    have lower := D.firstRowCall_budget_add_slack_le p τ concreteParams.k N M d P σ selected
    rcases move : copyEnter concreteParams.m i x with ⟨entered, parent⟩
    cases entered with
    | false =>
      have h := copyEnter_of_false (m := concreteParams.m) (j := i) (v := x) (by rw [move])
      have same : parent = x := congrArg Prod.snd (move.symm.trans h)
      subst parent
      rfl
    | true =>
      have restore := (copyEnter_eq_true_iff_copyComplete hx).mp move
      simp only [Option.elim_some, ↓reduceIte]
      rw [agree row parent selected lower move, restore]

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace in
/-- Execute the selected copy value on an encoded host stack. The three
scheduled actions call host procedures, including the weighted digit read.
The suspended controller's frame and delimiter use fixed credit in addition
to the incoming request and kind. -/
private theorem Desc.copyPortParentRead_calls
    {α Par Q B S : Type} {ea : α ↪ List Bool} {ep : Par ↪ List Bool}
    {eq : Q ↪ List Bool} {eb : B ↪ List Bool} {es : ℕ × S ↪ List Bool}
    (sys : ProcSystem ea ep eq eb es) (route : CopyParentRead.Request → Q)
    (decode : B → CopyParentRead.Answer Dig)
    (decodeSpace : ComputableInSpace decode eb (encFinite (CopyParentRead.Answer Dig))
      fun b => (eb b).length)
    (encode : Dig → B)
    (encodeSpace : ComputableInSpace encode (encFinite Dig) eb fun d => (encFinite Dig d).length)
    (D : Desc concreteParams.m) (F : PairedTimeLayerFamily ea) (a : α) (c : ℕ)
    (p : EstimatorParams) (τ : RowTaskData concreteParams.m) (N M d P : ℕ) (σ : EnvData 3)
    {i j : Fin (concreteParams.m + 1)} (hk : D.kind = .copy i j) (x : ℕ) (hx : x < P)
    (digit : DescriptorRead concreteParams.m) (t : ℕ) (s : S)
    (read : RowCallData concreteParams.m → (ℕ × S) → Dig × (ℕ × S)) :
    let first := D.firstRowCall p τ concreteParams.k N M d P σ
    let proc := CopyParentRead.hostProc (ep := ep) (eq := eq)
      zeroDig route decode decodeSpace encode encodeSpace
    (∀ row parent, first = some row → row.clock + d ≤ M →
      copyEnter concreteParams.m i x = (true, parent) →
      read row (parent, s) = (copyWeightedDigits (decide (i = 0)) concreteParams.k
        (digit.row row parent) (fun l => digit.vector (row.sourceDetectorCall l) parent) t,
        parent, s)) →
    ∃ C : ℕ, ∀ (entry : Q) (kind : sys.κ) (waiting : List sys.Frame)
      (W budget remaining : ℕ) (Inv : ℕ × S → Prop) (AnswerOk : B → Prop)
      (oracle : Q → (ℕ × S) → B × (ℕ × S)),
      let args := sys.par ((entry, waiting), a)
      let _ := sys.finite
      let charge := 2 * (eq entry).length + 2 * (encFinite sys.κ kind).length + C + 4
      sys.kind entry = some kind → sys.proc kind = proc.raw →
      (∀ action state, (oracle (route action) state).map decode id =
        copyPortParentOracle P i first read action state) →
      (sys.encFrame (entry, none)).length ≤ W → charge ≤ W →
      charge + remaining ≤ budget →
      (∀ state, Inv state → (es state).length ≤ W) → Inv (x, s) →
      AnswerOk (encode (D.portDigits F a c p τ N M d P σ x digit t)) →
      (∀ (z : (sys.proc kind).Z) action state,
        (sys.proc kind).Saves args z (route action) → Inv state →
        let frame : sys.Frame := (entry, some ⟨kind, z⟩)
        Inv (oracle (route action) state).2 ∧
          Calls sys.body sys.encFrame es a W (frame :: waiting)
            (((route action, none), none), state) remaining (oracle (route action) state)
            AnswerOk) →
      Calls sys.body sys.encFrame es a W waiting (((entry, none), none), (x, s)) budget
        (encode (D.portDigits F a c p τ N M d P σ x digit t), x, s) AnswerOk := by
  intro first proc readEq
  have ran := D.copyPortParentRead_runsTo F a c p τ N M d P σ hk x hx digit t s read readEq
  obtain ⟨C, hC⟩ := CopyParentRead.hostProc_saves (ep := ep) (eq := eq)
    zeroDig route decode decodeSpace encode encodeSpace
  refine ⟨C, ?_⟩
  intro entry kind waiting W budget remaining Inv AnswerOk oracle args finite charge
    hkind hproc agrees hentry hspace hw hstate hlive hanswer call
  have run := CopyParentRead.hostProc_runsTo (ep := ep) (eq := eq)
    zeroDig route decode decodeSpace encode encodeSpace args (x, s) _
    (copyPortParentOracle P i first read) oracle agrees ran
  have lifted : (sys.proc kind).RunsTo args oracle ((sys.proc kind).start args, none) (x, s)
      (encode (D.portDigits F a c p τ N M d P σ x digit t), x, s) := by
    rw [hproc]
    exact run
  have savedBound (k : RawProc ep eq eb eb) (hk : k = proc.raw) {z : k.Z} {q : Q}
      (saved : k.Saves args z q) : (k.enc z).length ≤ C ∧ ∃ action, q = route action := by
    subst k
    exact hC saved
  have paid (z : (sys.proc kind).Z) (h : ((sys.proc kind).enc z).length ≤ C) :
      (sys.encFrame (entry, some ⟨kind, z⟩)).length + 1 ≤ charge := by
    rw [sys.length_encFrame_some]
    dsimp only [charge]
    omega
  refine sys.calls_raw hkind rfl lifted hentry ?_ hstate ?_ hlive hanswer
  · intro z q saved
    have pay := paid z (savedBound _ hproc saved).1
    omega
  · intro z q state saved live
    obtain ⟨hlen, action, rfl⟩ := savedBound _ hproc saved
    obtain ⟨keeps, child⟩ := call z action state saved live
    exact ⟨keeps, remaining, Nat.add_le_add_right (paid z hlen) _ |>.trans hw, child⟩

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace in
/-- The added copy entry runs the descriptor's weighted digit on the same
stack as the host's three copy actions, restoring the source registers. -/
theorem Desc.copyPortEntry_calls
    {α Par Q B S : Type} {ea : α ↪ List Bool} {ep : Par ↪ List Bool}
    {eq : Q ↪ List Bool} {eb : B ↪ List Bool} {es : ℕ × S ↪ List Bool}
    (host : ProcSystem ea ep eq eb es) (entry : Q → Bool)
    (entrySpace : ComputableInSpace entry eq encBool fun q => (eq q).length)
    (q : Q) (selected : entry q = true) (route : CopyParentRead.Request → Q)
    (decode : B → CopyParentRead.Answer Dig)
    (decodeSpace : ComputableInSpace decode eb (encFinite (CopyParentRead.Answer Dig))
      fun b => (eb b).length)
    (encode : Dig → B)
    (encodeSpace : ComputableInSpace encode (encFinite Dig) eb fun d => (encFinite Dig d).length)
    (D : Desc concreteParams.m) (F : PairedTimeLayerFamily ea) (a : α) (c : ℕ)
    (p : EstimatorParams) (τ : RowTaskData concreteParams.m) (N M d P : ℕ) (σ : EnvData 3)
    {i j : Fin (concreteParams.m + 1)} (hk : D.kind = .copy i j) (x : ℕ) (hx : x < P)
    (digit : DescriptorRead concreteParams.m) (t : ℕ) (s : S)
    (read : RowCallData concreteParams.m → (ℕ × S) → Dig × (ℕ × S)) :
    let first := D.firstRowCall p τ concreteParams.k N M d P σ
    let sys := CopyParentRead.withHostStack host entry entrySpace zeroDig route
      decode decodeSpace encode encodeSpace
    (∀ row parent, first = some row → row.clock + d ≤ M →
      copyEnter concreteParams.m i x = (true, parent) →
      read row (parent, s) = (copyWeightedDigits (decide (i = 0)) concreteParams.k
        (digit.row row parent) (fun l => digit.vector (row.sourceDetectorCall l) parent) t,
        parent, s)) →
    ∃ (kind : sys.κ) (C : ℕ), sys.kind q = some kind ∧
      ∀ (waiting : List sys.Frame) (W budget remaining : ℕ) (Inv : ℕ × S → Prop)
        (AnswerOk : B → Prop) (oracle : Q → (ℕ × S) → B × (ℕ × S)),
        let args := sys.par ((q, waiting), a)
        (∀ action state, (oracle (route action) state).map decode id =
          copyPortParentOracle P i first read action state) →
        C ≤ W → C + remaining ≤ budget →
        (∀ state, Inv state → (es state).length ≤ W) → Inv (x, s) →
        AnswerOk (encode (D.portDigits F a c p τ N M d P σ x digit t)) →
        (∀ (z : (sys.proc kind).Z) action state,
          (sys.proc kind).Saves args z (route action) → Inv state →
          let frame : sys.Frame := (q, some ⟨kind, z⟩)
          Inv (oracle (route action) state).2 ∧
            Calls sys.body sys.encFrame es a W (frame :: waiting)
              (((route action, none), none), state) remaining
              (oracle (route action) state) AnswerOk) →
        Calls sys.body sys.encFrame es a W waiting (((q, none), none), (x, s)) budget
          (encode (D.portDigits F a c p τ N M d P σ x digit t), x, s) AnswerOk := by
  intro first sys readEq
  obtain ⟨kind, hkind, hproc⟩ := CopyParentRead.withHostStack_entry host entry entrySpace
    zeroDig route decode decodeSpace encode encodeSpace q selected
  obtain ⟨overhead, calls⟩ := D.copyPortParentRead_calls sys route
    decode decodeSpace encode encodeSpace F a c p τ N M d P σ hk x hx digit t s read readEq
  let _ := sys.finite
  let charge := 2 * (eq q).length +
    2 * (encFinite sys.κ kind).length + overhead + 4
  let C := (sys.encFrame (q, none)).length + charge
  refine ⟨kind, C, hkind, ?_⟩
  intro waiting W budget remaining Inv AnswerOk oracle args agrees space pay stateSize live
    answer child
  refine calls q kind waiting W budget remaining Inv AnswerOk oracle
    hkind hproc agrees ?_ ?_ ?_ stateSize live answer child
  · exact (Nat.le_add_right ..).trans space
  · exact (Nat.le_add_left ..).trans space
  · exact (Nat.add_le_add_right (Nat.le_add_left ..) _).trans pay

/-- The exact descriptor's operand is read directly from the base port. -/
theorem Desc.portDigits_of_exact {α : Type} {enc : α ↪ List Bool}
    (D : Desc concreteParams.m) (F : PairedTimeLayerFamily enc) (a : α) (c : ℕ)
    (p : EstimatorParams) (τ : RowTaskData concreteParams.m) (N M d P : ℕ)
    (σ : EnvData 3) (x : ℕ) (read : DescriptorRead concreteParams.m) (hk : D.kind = .exact) :
    D.portDigits F a c p τ N M d P σ x read =
      fun t => F.exactPortDigit a c ⟨x, D.left % N, D.exponent τ.frame.a d, t⟩ := by
  simp [Desc.portDigits, hk]

variable {α : Type} {enc : α ↪ List Bool} {P N : ℕ} [Fact P.Prime] [NeZero N]
  {F : PairedTimeLayerFamily enc} {a : α}
  {E : ℕ → Estimates P concreteParams}

open Classical in
/-- Each contributing descriptor supplies the correct value operand from the first matrix
or from earlier table answers. -/
theorem Desc.portDigits_value
    (Q : PortSystem (F.hierarchyBase concreteParams a) E N)
    (hP : (F.hierarchyBase concreteParams a).size 0 ≤ P)
    (hbase : ∀ x q, Q.base x q = F.basePort a P x q.val)
    (D : Desc concreteParams.m) (p : EstimatorParams) (τ : RowTask P concreteParams)
    {M d c : ℕ} (σ : Environment P 3) {x y : ZMod P}
    (hc : 3 ≤ c) (hcap : lineCap concreteParams ≤ (2 : ℝ) ^ c)
    (hE : (E (D.budget τ.frame.a M d)).Shaped) (read : DescriptorRead concreteParams.m)
    (hread : read.Agrees Q c M d) (hpos : D.pos Q p τ M d σ x = some y) :
    (2 : ℝ) ^ c * streamVal (fun t =>
      (D.portDigits F a c p (.ofTask τ) N M d P (ofEnv σ) x.val read t).val) =
      Q.termVal τ (D.line τ.frame.a d) (D.budget τ.frame.a M d) (D.move τ p.walk M d σ)
        x (D.ports N) := by
  have single (hk : D.kind.readsSinglePort) := D.singlePortDigits_value Q p τ σ hk hpos c
    (fun call => read.row call x.val) (fun task clock env port => hread.row task clock env port x)
  cases hk : D.kind with
  | exact =>
    simpa only [D.portDigits_of_exact _ _ _ _ _ _ _ _ _ _ _ _ hk,
      RowTaskData.ofTask, RowFrameData.ofFrame, Desc.ports,
      Fin.val_ofNat] using F.exactPortDigit_value Q hP hbase D p τ σ hc hk hpos
  | prep | direct | neg =>
    simpa only [Desc.portDigits, hk] using single (by simp [hk])
  | product =>
    obtain ⟨z, left, right, hl, hr, hz, -, -, -, hv⟩ :=
      productPortDigits_value Q D p τ σ hk hpos c hcap hE read.position read.row
        (fun child clock env port u => hread.position child clock env port u le_top) hread.row
    simp only [Desc.portDigits, hk, hl, hr, hz, Option.bind_eq_bind, Option.bind_some,
      Option.pure_def, Option.getD_some]
    exact hv
  | copy i j =>
    obtain ⟨call, hcall, -, henter, -, hv⟩ :=
      copyPortDigits_value Q D p τ σ hk hpos c hcap hE read.row read.vector hread.row
        (fun _ => hread.vector)
    simpa only [Desc.portDigits, hk, hcall, henter, ↓reduceIte, Option.elim_some] using hv

/-- The endpoint in natural-number registers. Exact visits use the base machine; other
visits use the earlier row positions. -/
noncomputable def Desc.encodedEndpoint (D : Desc concreteParams.m)
    (F : PairedTimeLayerFamily enc) (a : α) (p : EstimatorParams)
    (τ : RowTaskData concreteParams.m) (N M d P : ℕ) (σ : EnvData 3) (x : ℕ)
    (position : RowCallData concreteParams.m → ℕ → Option ℕ) : Option ℕ :=
  if D.kind = .exact then
    let result := D.exactVisit F a p τ N M d P σ x
    result.1.map fun _ => result.2
  else D.recursiveVisit p τ concreteParams.k N M d P σ position x

/-- The encoded endpoint of an exact descriptor is the result of its base-port visit. -/
theorem Desc.encodedEndpoint_of_exact (D : Desc concreteParams.m) (p : EstimatorParams)
    (τ : RowTaskData concreteParams.m) (N M d P : ℕ) (σ : EnvData 3) (x : ℕ)
    (position : RowCallData concreteParams.m → ℕ → Option ℕ) (hk : D.kind = .exact) :
    let result := D.exactVisit F a p τ N M d P σ x
    D.encodedEndpoint F a p τ N M d P σ x position = result.1.map (fun _ => result.2) := by
  simp [Desc.encodedEndpoint, hk]

/-- A successful encoded endpoint exposes its exact move or its lower-port lookup. -/
theorem Desc.encodedEndpoint_eq_some_iff (D : Desc concreteParams.m) (p : EstimatorParams)
    (τ : RowTaskData concreteParams.m) (N M d P : ℕ) (σ : EnvData 3) (x y : ℕ)
    (position : RowCallData concreteParams.m → ℕ → Option ℕ) :
    D.encodedEndpoint F a p τ N M d P σ x position = some y ↔
      if D.kind = .exact then
        ∃ port, D.exactVisit F a p τ N M d P σ x = (some port, y)
      else D.recursiveVisit p τ concreteParams.k N M d P σ position x = some y := by
  unfold encodedEndpoint
  split
  next =>
    rcases h : D.exactVisit F a p τ N M d P σ x with ⟨_ | port, z⟩ <;> simp [eq_comm]
  next => rfl

/-- Act at a descriptor endpoint. The exact branch applies the action directly at
the base edge's destination. Recursive branches use the restoring port visits. -/
noncomputable def Desc.runEndpointVisit {K : ℕ} {S R : Type} [Fintype R] (fallback : R)
    (D : Desc concreteParams.m) (F : PairedTimeLayerFamily enc) (a : α) (p : EstimatorParams)
    (τ : RowTaskData concreteParams.m) (N M d P : ℕ) (σ : EnvData 3)
    (o : DescriptorVisitOracle concreteParams.m K S R) (action : ℕ → S → R × S)
    (s : S) : R × S :=
  if D.kind = .exact then
    let result := D.exactVisit F a p τ N M d P σ (o.cursor s)
    result.1.elim (fallback, s) (fun _ => action result.2 s)
  else D.restoringVisit fallback p τ concreteParams.k N M d P σ o s

/-- Each kind applies the action at the natural-number endpoint, with the original cursor
restored afterward. The exact action is given the endpoint as a temporary argument. -/
theorem Desc.runEndpointVisit_spec {K : ℕ} {S R C : Type} [Fintype R] (fallback : R)
    (D : Desc concreteParams.m) (F : PairedTimeLayerFamily enc) (a : α) (p : EstimatorParams)
    (τ : RowTaskData concreteParams.m) (N M d P : ℕ) (σ : EnvData 3)
    (o : DescriptorVisitOracle concreteParams.m K S R) (action : ℕ → S → R × S)
    (lookup : RowCallData concreteParams.m → ℕ → Option ℕ)
    (observe : S → C) (act : ℕ → C → R × C)
    (ho : o.Agrees lookup observe fallback act)
    (hact : ∀ y s, let result := action y s
      (result.1, observe result.2) = act y (observe s) ∧ o.cursor result.2 = o.cursor s)
    (s : S) (hcur : o.cursor s < P) :
    let result := D.runEndpointVisit fallback F a p τ N M d P σ o action s
    (result.1, observe result.2) =
      (D.encodedEndpoint F a p τ N M d P σ (o.cursor s) lookup).elim (fallback, observe s)
        (fun y => act y (observe s)) ∧ o.cursor result.2 = o.cursor s := by
  dsimp only
  by_cases hk : D.kind = .exact
  · rcases hv : D.exactVisit F a p τ N M d P σ (o.cursor s) with ⟨_ | token, y⟩
    · simp [Desc.runEndpointVisit, Desc.encodedEndpoint, hk, hv]
    · simpa only [Desc.runEndpointVisit, Desc.encodedEndpoint, hk, hv, ↓reduceIte,
        Option.map_some, Option.elim_some] using hact y s
  · simpa only [Desc.runEndpointVisit, Desc.encodedEndpoint, hk, ↓reduceIte] using
      D.restoringVisit_spec fallback p τ concreteParams.k N M d P σ o lookup observe act ho s
        hcur hk

open Classical in
/-- The natural-number endpoint agrees with the sparse term's endpoint, including rejection.
The lookups need to agree only up to a depth bound admitting the caller's task and the fixed
child kinds. -/
theorem Desc.encodedEndpoint_eq_pos
    (Q : PortSystem (F.hierarchyBase concreteParams a) E N)
    (hP : (F.hierarchyBase concreteParams a).size 0 ≤ P)
    (hbase : ∀ x q, Q.base x q = F.basePort a P x q.val)
    (D : Desc concreteParams.m) (p : EstimatorParams) (τ : RowTask P concreteParams)
    {M d : ℕ} (σ : Environment P 3) (x : ZMod P)
    (lookup : RowCallData concreteParams.m → ℕ → Option ℕ) {depth : ℕ∞}
    (hlookup : Q.PositionReadAgrees M d depth lookup)
    (hroom : ((20 + 8 * concreteParams.k : ℕ) : ℕ∞) ≤ depth)
    (hkind : (τ.kind.depth concreteParams.k : ℕ∞) ≤ depth) :
    D.encodedEndpoint F a p (.ofTask τ) N M d P (ofEnv σ) x.val lookup =
      (D.pos Q p τ M d σ x).map ZMod.val := by
  by_cases hk : D.kind = .exact
  · rw [D.encodedEndpoint_of_exact p (.ofTask τ) N M d P (ofEnv σ) x.val lookup hk]
    have hdim : F.dim a ≤ P := (F.size_zero concreteParams a).symm.trans_le hP
    have hs (y : ZMod P) := D.exactVisit_eq_some_iff F a hk p Q τ M d σ x y hdim (hbase x _)
    cases hp : D.pos Q p τ M d σ x with
    | some y =>
      obtain ⟨q, hq⟩ := (hs y).mp hp
      simp only [hq, Option.map_some]
    | none =>
      rcases hv : D.exactVisit F a p (.ofTask τ) N M d P (ofEnv σ) x.val with ⟨_ | q, y⟩
      · rfl
      · have hy := (D.exactVisit_bounds F a p (.ofTask τ) N M d P (ofEnv σ) x.val hv).1
        have hcast : ((y : ZMod P)).val = y := ZMod.val_natCast_of_lt (hy.trans_le hdim)
        have hsome := (hs (y : ZMod P)).mpr ⟨q, by simpa only [hcast] using hv⟩
        rw [hp] at hsome
        cases hsome
  · rw [encodedEndpoint, ite_eq_right hk]
    exact D.recursiveVisit_eq_pos_of_ne_exact Q p τ σ lookup hlookup hroom hkind hk x

/-- The signed contribution computed from the stored descriptor and its earlier answers. -/
@[expose] noncomputable def Desc.contributionDigits (D : Desc concreteParams.m)
    (F : PairedTimeLayerFamily enc) (a : α) (p : EstimatorParams)
    (τ : RowTaskData concreteParams.m) (N M d P ζBits c margin : ℕ)
    (σ : EnvData 3) (x y : ℕ) (ν : Fin 2)
    (read : DescriptorRead concreteParams.m) : ℕ → Dig :=
  let enabled := decide (D.encodedEndpoint F a p τ N M d P σ x read.position = some y ∧
    ν = D.kind.signal)
  let coefficient t := descriptorScaleDigit ζBits margin (D.scaleQuery P τ.frame.a p.walk M d t)
  fun t => descriptorTermDigit ⟨enabled, D.negativeTerm τ.frame.a d, t⟩ coefficient
    (D.portDigits F a c p τ N M d P σ x read)

/-- The increment for a group, in its clamp unit. It sums all matching descriptors, including
multiple descriptors with the same endpoint. -/
noncomputable def DescriptorRead.incrementDigits (read : DescriptorRead concreteParams.m)
    (F : PairedTimeLayerFamily enc) (a : α) (p : EstimatorParams) (τ : RowTask P concreteParams)
    (N M ζBits c margin : ℕ) (σ : Environment P 3) (x : ZMod P)
    (j : ℕ) (y : ZMod P) (ν : Fin 2) : ℕ → Dig :=
  let d := dyadicSlack (groups M) j
  let term (i : ℕ) := (Desc.ofNat concreteParams.m N d i).contributionDigits F a p
    (.ofTask τ) N M d P ζBits c margin (ofEnv σ) x.val y.val ν read
  descriptorIncrementDigit concreteParams.m p.walk N d term

open Classical in
/-- The selected descriptor digits sum to the row increment in the current group's clamp unit.
The endpoint and signal comparisons are the guards of the term procedure. -/
theorem descriptorDigits_increment
    (Q : PortSystem (F.hierarchyBase concreteParams a) E N)
    (hP : (F.hierarchyBase concreteParams a).size 0 ≤ P)
    (hbase : ∀ x q, Q.base x q = F.basePort a P x q.val)
    (p : EstimatorParams) (τ : RowTask P concreteParams)
    {M j ζBits c margin : ℕ} (σ : Environment P 3) (x y : ZMod P) (ν : Fin 2)
    (hcover : ∀ {m}, m < M → Q.CoversRowsAt m) (hj : j < groups M)
    (hc : 3 ≤ c) (hcap : lineCap concreteParams ≤ (2 : ℝ) ^ c)
    (hb : 32 * (scaleCount concreteParams + 1) * lineCap concreteParams ≤ 2 ^ (c + 4 + margin))
    (hζ : p.ζ = ((2 : ℝ) ^ ζBits)⁻¹) (hE : ∀ m, (E m).Shaped)
    (read : DescriptorRead concreteParams.m) :
    let d := dyadicSlack (groups M) j
    let count := descCount concreteParams.m p.walk N d
    let term (i : ℕ) := (Desc.ofNat concreteParams.m N d i).contributionDigits F a p
      (.ofTask τ) N M d P ζBits c margin (ofEnv σ) x.val y.val ν read
    read.Agrees Q c M d →
      |∑ i ∈ Finset.range count, streamVal (fun t => (term i t).val)| ≤ 1 ∧
      clampRange (c + 4 + margin) M j * streamVal (fun t =>
        (read.incrementDigits F a p τ N M ζBits c margin σ x j y ν t).val) =
        rowIncrement τ.frame (copyBase P concreteParams) p.walk p.ζ
          (lineSet p.roof p.pad τ) (lineOf (F.hierarchyBase concreteParams a) p.roof E τ)
          (prepEst E τ) M σ x j y ν := by
  intro d count term hread
  have hζ0 : 0 ≤ p.ζ := by rw [hζ]; positivity
  have hζ1 : p.ζ ≤ 1 := by
    rw [hζ]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  unfold DescriptorRead.incrementDigits
  apply descriptorIncrementDigit_value Q p τ σ x y ν term hcover hj hb hζ0 hζ1 hE
  intro i _
  let D := Desc.ofNat concreteParams.m N d i
  have hend := D.encodedEndpoint_eq_pos Q hP hbase p τ σ x read.position hread.position le_top
    le_top
  have heq : D.encodedEndpoint F a p (.ofTask τ) N M d P (ofEnv σ) x.val read.position =
      some y.val ↔ D.pos Q p τ M d σ x = some y := by
    rw [hend]
    change Option.map ZMod.val _ = Option.map ZMod.val (some y) ↔ _
    exact (Option.map_injective (ZMod.val_injective P)).eq_iff
  change clampRange (c + 4 + margin) M j * streamVal (fun t =>
    (D.contributionDigits F a p (.ofTask τ) N M d P ζBits c margin
      (ofEnv σ) x.val y.val ν read t).val) =
        if D.pos Q p τ M d σ x = some y then D.val Q p τ M d σ x ν else 0
  simp only [Desc.contributionDigits, heq]
  apply descriptorTermDigit_value Q p τ D ζBits c margin σ x y ν hζ hcap
  · exact fun _ => hE _
  · intro he
    have hpos := (of_decide_eq_true he).1
    exact D.portDigits_value Q hP hbase p τ σ hc hcap (hE _) read hread hpos

open Classical in
/-- The canonical digit streams extend port coverage at the current budget. The earlier reads
supply the descriptor operands. The generated finite-prefix comparisons determine both the
retained positions and the clamped row at those positions. -/
theorem PortSystem.exists_at_of_digitStreams (p : EstimatorParams) (e₀ : ZMod P → ℝ)
    (Q : PortSystem (F.hierarchyBase concreteParams a) (estimates p
      (F.hierarchyBase concreteParams a) e₀) N) (M ζBits ηBits c margin : ℕ)
    (hP : (F.hierarchyBase concreteParams a).size 0 ≤ P)
    (hbase : ∀ x q, Q.base x q = F.basePort a P x q.val)
    (hcover : ∀ {m}, m < M → Q.CoversRowsAt m)
    (hcap : compatibleCapacity concreteParams.K 1 0 ≤ N)
    (hc : 3 ≤ c) (hline : lineCap concreteParams ≤ (2 : ℝ) ^ c)
    (hb : 32 * (scaleCount concreteParams + 1) * lineCap concreteParams ≤ 2 ^ (c + 4 + margin))
    (hζ : p.ζ = ((2 : ℝ) ^ ζBits)⁻¹) (hη : p.η = ((2 : ℝ) ^ ηBits)⁻¹)
    (hE : ∀ m, (estimates p (F.hierarchyBase concreteParams a) e₀ m).Shaped)
    (read : DescriptorRead concreteParams.m)
    (hread : ∀ j < groups M, read.Agrees Q c M (dyadicSlack (groups M) j)) :
    let B := F.hierarchyBase concreteParams a
    let E := estimates p B e₀
    let b := c + 4 + margin
    let row τ σ x :=
      let X := descriptorCandidateRow Q p τ M hcover σ x (fun _ _ => false)
      let inc := read.incrementDigits F a p τ N M ζBits c margin σ x
      ClampedRowDigits.iterate X concreteParams.K b ηBits M inc (groups M)
    (∀ τ σ x y, taskTable p B E M τ (taskFn p τ) σ x y =
      taskClamped p B E M b τ (taskFn p τ) σ x y) →
    ∃ Q' : PortSystem B E N, Q'.base = Q.base ∧
      (∀ m < M, ∀ τ, Q'.pos τ m = Q.pos τ m) ∧ Q'.CoversRowsAt M ∧
      ∀ τ σ x, τ.frame.X (copyBase P concreteParams) σ x →
        ∀ i : Fin (compatibleCapacity concreteParams.K 1 0),
          Q'.pos τ M σ x (Fin.castLE hcap i) = (row τ σ x).position i.val := by
  intro B E b row htable
  let X τ σ x := descriptorCandidateRow Q p τ M hcover σ x (fun _ _ => false)
  let inc τ σ x := read.incrementDigits (P := P) F a p τ N M ζBits c margin σ x
  let Y τ σ x :=
    ClampedRowDigits.candidateRow (X τ σ x) concreteParams.K b ηBits M (inc τ σ x)
  let keep τ σ x := (Y τ σ x).keep
  have hζ0 : 0 < p.ζ := by rw [hζ]; positivity
  have hζ1 : p.ζ ≤ 1 := by rw [hζ]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hs τ σ x j (hj : j < groups M) :
      (Y τ σ x).Tests (compatibleCapacity concreteParams.K (groups M))
        (fun _ => concreteParams.K) (dyadicFloor p.η (groups M)) (clampRange b M) j := by
    rw [hη]
    have hΔ k (hk : k < groups M) y ν := abs_taskRowIncrement_le_clampRange
      (B := B) (E := E) (p := p) (M := M) hb hζ0.le hζ1 hE τ σ x y hk ν
    have hi k (hk : k < groups M) y ν := (descriptorDigits_increment Q hP hbase p τ σ x y ν
      hcover hk hc hline hb hζ hE read (hread k hk)).2
    exact (ClampedRowDigits.iterate_spec (X τ σ x) concreteParams.K b ηBits M (inc τ σ x)
      HierarchyBase.K_pos hΔ hi (groups M) le_rfl).1 j hj
  have hy τ σ x : descriptorCandidateRow Q p τ M hcover σ x (keep τ σ x) = Y τ σ x :=
    (ClampedRowDigits.candidateRow_eq (X τ σ x) concreteParams.K b ηBits M (inc τ σ x)).symm
  obtain ⟨Q', hb', hp, hcov, hout⟩ :=
    PortSystem.exists_at_of_retained p e₀ Q hcover hcap b hζ0 keep htable
      (fun τ σ x _ j hj => by
        change (descriptorCandidateRow Q p τ M hcover σ x (keep τ σ x)).Tests _ _ _ _ j
        rw [hy τ σ x]
        exact hs τ σ x j hj)
  refine ⟨Q', hb', hp, hcov, fun τ σ x hx i =>
    ((hout τ σ x (Fin.castLE hcap i)).trans (ite_eq_left ⟨hx, i.isLt⟩)).trans ?_⟩
  change (descriptorCandidateRow Q p τ M hcover σ x (keep τ σ x)).pos _ _ _ = _
  rw [hy τ σ x]
  exact congrFun (ClampedRowDigits.iterate_position (X τ σ x)
    concreteParams.K b ηBits M (inc τ σ x) (groups M)).symm i.val

end Matrix.HierarchyParams.H4RankEnvironment
