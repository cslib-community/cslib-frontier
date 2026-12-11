/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module

import all CslibFrontier.Computability.LogSpaceDerandomization.Estimator.CandidateScan
import all CslibFrontier.Computability.LogSpaceDerandomization.Estimator.ClampedEntry
import all CslibFrontier.Computability.LogSpaceDerandomization.Estimator.CursorMoves
import all CslibFrontier.Computability.LogSpaceDerandomization.Estimator.DescriptorTerminalProc
import all CslibFrontier.Computability.LogSpaceDerandomization.Estimator.DescriptorTour
import all CslibFrontier.Computability.LogSpaceDerandomization.Estimator.ExactMoveSpace
import all CslibFrontier.Computability.LogSpaceDerandomization.Estimator.DescriptorScale
import all CslibFrontier.Computability.LogSpaceDerandomization.Estimator.ForwardTerminal
import all CslibFrontier.Computability.LogSpaceDerandomization.Estimator.RetentionDigits

/-!
# Estimator cursor move checks

The exact-line test is on the target, in either direction. A copy can change the symbol,
and the last block of children can be incomplete.
-/

open Matrix.HierarchyParams.H4RankEnvironment
open Cslib.Complexity Cslib.Complexity.PairedTimeLayerFamily

/-- A numbered exact request without a row context cannot move the cursor. -/
example {α : Type} {enc : α ↪ List Bool} (F : PairedTimeLayerFamily enc) (a : α)
    (p : EstimatorParams) (cursor : ℕ) :
    let init (_ : α) : ForwardTerminal.Context 3 := ⟨2, 0, none⟩
    let q : ForwardTerminal.Request 1 := .kept (.inr (.inr 0))
    ForwardTerminal.exactLeaf F 3 0 1 1 0 0 0 20 p init (by omega)
      (fun _ => ⟨Nat.prime_two, by simp⟩)
      (fun _ => by simp [ForwardTerminal.Context.ValidGroup])
      (fun _ => by simp) (((q, []), cursor), a) = (.inr (.inr false), cursor) := by
  rfl

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace Cslib.Catalytic
  ForwardTerminal.ContributionStack in
/-- Forward requests and a contribution operand without a caller bypass the supplied reader
when their row or origin is missing. Replay decodes the same relative address against
the immediately waiting contribution. -/
example {α : Type} {enc : α ↪ List Bool} (F : PairedTimeLayerFamily enc) (a : α)
    (p : EstimatorParams) (cursor : ℕ) (memory : VertexMemory) :
    let init (_ : α) : ForwardTerminal.Context 3 := ⟨2, 0, none⟩
    let leaf := ForwardTerminal.system 3 0 1 1 0 0 0 p enc F (fun _ => vertexWidths 1 1)
      (budget_const _) (.const _ _) init (budget_const _)
      20 (by decide) (by decide)
      (fun _ => ⟨Nat.prime_two, by simp⟩)
      (fun _ => by simp [ForwardTerminal.Context.ValidGroup])
      (fun _ => by simp)
      (fun s => (.inl (.inr (.inr true)), s.1.2))
      (budget_prod (budget_const _) (budget_registers (.refl _)).snd')
    let q : ForwardTerminal.Request 1 := .visit (.inr 8)
    let digit : ForwardTerminal.Request 1 := .retention (.inr (some (0, 0)))
    let combined := ForwardTerminal.ContributionStack.system leaf 0 1 4
      (fun s => (.inr (Cslib.StreamArithmetic.toDig 1), s.1.2.1 + 1, s.1.2.2))
      (let state := (budget_registers (.refl _)).snd'
       budget_prod (budget_const _) (budget_prod (budget_natSucc state.fst') state.snd'))
    let relative : Route 1 := operandRoute 9 true 7
    let replay (origin : ℕ) := operand
      (combined.par ((relative, [(.inr (.inl ⟨0, 0, origin⟩), none)]), a))
    combined.leaf ((((.inl (.inl q)), []), cursor, memory), a) =
      (ForwardTerminal.comparisonReply (false, 0), cursor, memory) ∧
    combined.leaf ((((.inl (.inl digit)), []), cursor, memory), a) =
      (.inr (Cslib.StreamArithmetic.toDig 0), cursor, memory) ∧
    combined.leaf (((operandRoute 0 true 0, []), cursor, memory), a) =
      (.inr (Cslib.StreamArithmetic.toDig 0), cursor, memory) ∧
    replay 9 = some (true, 7) ∧ replay 10 = some (true, 8) := by
  exact ⟨rfl, rfl, system_rejects_unowned_operand _ _ _ _ _ _ _, rfl, rfl⟩

open ForwardTerminal ForwardTerminal.ContributionStack
  Cslib.Catalytic Cslib.StreamArithmetic in
/-- The native preparation coefficient returns its nonzero digit with both registers intact.
An exponent above the input cap gives zero. The guard accepts an inherited digit at the
initial-clock ceiling, rejects a digit above it, and rejects an offset past the start.
The earlier-row reader would move the cursor. -/
example (memory : VertexMemory) :
    let task : RowTaskData 3 := ⟨⟨0, 1, 1, 1, 1, [], []⟩, 0, .bin, false⟩
    let row : ForwardTerminal.Row 3 := ⟨task, default, ⟨2, 1, 0⟩⟩
    let inv : Invocation 3 1 :=
      ⟨⟨3, 5, some row⟩, .row .enter, none, .test, [], row.query.budget⟩
    let input : Parameters 3 1 := ⟨inv, operandRoute 9 false 7, some ⟨1, 0, 9⟩, none⟩
    let malformed : Parameters 3 1 := {input with current := .inl (.inr (some ⟨0, false, 10⟩))}
    let tooLate : Parameters 3 1 :=
      {input with current := operandRoute 10 false 7, call := some ⟨1, 0, 10⟩}
    let value : (Parameters 3 1 × ℕ × VertexMemory) × Unit → Dig × ℕ × VertexMemory :=
      fun ((_, cursor, saved), _) => (toDig (-1), cursor + 1, saved)
    readOperands 1 0 0 0 7 (fun _ => 1) value ((input, 2, memory), ()) =
      (.inr (toDig 1), 2, memory) ∧
    readOperands 1 0 0 0 7 (fun _ => 0) value ((input, 2, memory), ()) =
      (.inr zeroDig, 2, memory) ∧
    legalOperand 0 1 3 input = true ∧ legalOperand 0 1 3 tooLate = false ∧
    legalOperand 0 1 32 malformed = false := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

open ForwardTerminal ForwardTerminal.ContributionStack
  Cslib.Catalytic Cslib.StreamArithmetic in
/-- The exact value dispatch uses the descriptor's source port and preserves both
registers. A preparation value enters the supplied recursive reader. -/
example {α : Type} {enc : α ↪ List Bool} (F : PairedTimeLayerFamily enc) (a : α)
    (memory : VertexMemory) :
    let task : RowTaskData 0 := ⟨⟨0, 1, 1, 1, 1, [], []⟩, 0, .bin, false⟩
    let row : ForwardTerminal.Row 0 := ⟨task, default, ⟨2, 1, 0⟩⟩
    let inv : Invocation 0 1 :=
      ⟨⟨3, 5, some row⟩, .row .enter, none, .test, [], row.query.budget⟩
    let input (number : ℕ) : Parameters 0 1 :=
      ⟨inv, operandRoute 0 true 1, some ⟨0, number, 0⟩, none⟩
    let value : (Parameters 0 1 × ℕ × VertexMemory) × α → Dig × ℕ × VertexMemory :=
      fun ((_, cursor, saved), _) => (toDig (-1), cursor + 1, saved)
    let read := readOperands 2 0 0 0 7 (fun _ => 1) (exactOrRecursive F 2 4 value)
    read ((input 44, 2, memory), a) = (.inr (F.exactPortDigit a 4 ⟨2, 1, 1, 1⟩), 2, memory) ∧
      read ((input 0, 2, memory), a) = (.inr (toDig (-1)), 3, memory) := by
  exact ⟨rfl, rfl⟩

/-- An exact leaf passes a target-only test and returns the port for the reverse leaf. -/
example {α : Type} {enc : α ↪ List Bool} (F : PairedTimeLayerFamily enc) (a : α)
    {x y p q : ℕ} (h : F.outPortNat a x p = some (y, q)) :
    F.exactForward (fun _ z => z == y) a x p = (some q, y) ∧
      F.exactReverse (fun _ z => z == y) a y q = (some p, x) := by
  have hf : F.exactForward (fun _ z => z == y) a x p = (some q, y) :=
    exactForward_eq_some.mpr ⟨h, beq_self_eq_true y⟩
  exact ⟨hf, exactForward_eq_some_iff.mp hf⟩

/-- The stored terminal mask can reject an existing edge in both directions. -/
example {α : Type} {enc : α ↪ List Bool} (F : PairedTimeLayerFamily enc) (a : α)
    (ctx : ExactContext) (m : ℕ) {x y p q : ℕ}
    (h : F.outPortNat a x p = some (y, q))
    (hmask : ctx.frame.exactTarget ctx.modulus m ctx.exponent ctx.env y = false) :
    ctx.forward F m a x p = (none, x) ∧ ctx.reverse F m a y q = (none, y) := by
  have hr := (F.outPortNat_eq_some_iff a x p y q).mp h
  simp [ExactContext.forward, ExactContext.reverse, PairedTimeLayerFamily.exactForward,
    PairedTimeLayerFamily.exactReverse, h, hr, hmask, Option.filter_some,
    PairedTimeLayerFamily.commitPort]

/-- A missing port rejects even when the target test permits every vertex. -/
example {α : Type} {enc : α ↪ List Bool} (F : PairedTimeLayerFamily enc) (a : α) (x y : ℕ) :
    F.exactForward (fun _ _ => true) a x 2 = (none, x) ∧
      F.exactReverse (fun _ _ => true) a y F.dIn = (none, y) := by
  simp [PairedTimeLayerFamily.exactForward, PairedTimeLayerFamily.exactReverse,
    F.outPortNat_eq_none_of_port_ge a x le_rfl, F.inPortNat_eq_none_of_port_ge a y le_rfl,
    PairedTimeLayerFamily.commitPort]

/-- At radix three, enter through digit zero, exit through digit one, and undo each move. -/
example :
    copyEnter 2 0 3 = (true, 1) ∧ copyComplete 2 5 1 1 = (true, 4) ∧
      copyEnter 2 1 4 = (true, 1) ∧ copyComplete 2 5 0 1 = (true, 3) := by
  decide

/-- The wrong entry digit and the child at the modulus both leave the cursor in place. -/
example : copyEnter 2 1 3 = (false, 3) ∧ copyComplete 2 5 2 1 = (false, 1) := by
  decide

section LineTerms

open Matrix Matrix.HierarchyParams Cslib.Probability Cslib.LogSpaceEstimation

variable {P : ℕ} [Fact P.Prime] {HP : FourthRootHierarchyParams 16 1 16 32 8}
  {B : HierarchyBase HP} {E : ℕ → Estimates P HP} {N : ℕ} [NeZero N]
  (Q : PortSystem B E N) (τ : RowTask P HP) (σ : Environment P 3)

/-- The field endpoint supplies a token for the stored-context reverse leaf. -/
example {α : Type} {enc : α ↪ List Bool} (F : PairedTimeLayerFamily enc) (a : α)
    (hP : F.dim a ≤ P) (k clock : ℕ) (hclock : clock ≠ 0) (p : Fin N) (x y : ZMod P)
    (hb : Q.base x p = F.basePort a P x p.val)
    (h : Q.linePt τ (.exact k) clock σ x (p, 0) = some y) :
    let ctx : ExactContext := ⟨.ofFrame τ.frame, k, ofEnv σ, P⟩
    ∃ q < F.dIn, ctx.forward F HP.m a x.val p.val = (some q, y.val) ∧
      ctx.reverse F HP.m a y.val q = (some p.val, x.val) := by
  obtain ⟨q, hq⟩ := (ExactContext.linePt_eq_some_iff F a Q τ σ hP k clock hclock p x y hb).mp h
  exact ⟨q, (F.exactForward_bounds hq).2, hq, ExactContext.forward_eq_some_iff F HP.m _ a |>.mp hq⟩

/-- The full descriptor endpoint yields a bounded reverse token after both word checks. -/
example {α : Type} {enc : α ↪ List Bool} (F : PairedTimeLayerFamily enc) (a : α)
    (hP : F.dim a ≤ P) (D : Desc HP.m) (hkind : D.kind = .exact)
    (p : EstimatorParams) (M d : ℕ) (x y : ZMod P)
    (hb : Q.base x (D.ports N).1 = F.basePort a P x (D.ports N).1.val)
    (h : D.pos Q p τ M d σ x = some y) :
    ∃ q < F.dIn,
      D.exactUnvisit F a p (.ofTask τ) N M d P (ofEnv σ) y.val q =
        (some (D.left % N), x.val) := by
  obtain ⟨q, hq⟩ := (D.exactVisit_eq_some_iff F a hkind p Q τ M d σ x y hP hb).mp h
  exact ⟨q, (D.exactVisit_bounds F a p (.ofTask τ) N M d P (ofEnv σ) x.val hq).2,
    (D.exactUnvisit_eq_some_iff F a p (.ofTask τ) N M d P (ofEnv σ)).mpr ⟨hq, rfl⟩⟩

/-- Entry and completion surround the inner lookup of a copy line at a legal single port. -/
example (k m : ℕ) (i j : Fin (HP.m + 1)) (p : Fin N) (x y : ZMod P) :
    Q.linePt τ (.copy k i j) m σ x (p, 0) = some y ↔
      ∃ u v : ZMod P, copyEnter HP.m i x.val = (true, u.val) ∧
        Q.pos (τ.copy k i j) m σ u p = some v ∧
        copyComplete HP.m P j v.val = (true, y.val) := by
  simp only [PortSystem.linePt, PortSystem.single, copyEnter_eq_true_iff,
    copyComplete_eq_true_iff]
  split_ifs with h
  · rw [Option.bind_eq_some_iff]
    constructor
    · rintro ⟨v, hv, hy⟩
      exact ⟨HierarchyBase.parent HP x, v, ⟨h, rfl⟩, hv, hy⟩
    · rintro ⟨u, v, ⟨_, rfl⟩, hv, hy⟩
      exact ⟨v, hv, hy⟩
  · simp [h]

end LineTerms

section DescriptorTour

open DescriptorTour Cslib.Probability

variable {α : Type} {enc : α ↪ List Bool} (F : PairedTimeLayerFamily enc) (a : α)
  {m : ℕ} (p : EstimatorParams) (τ : RowTaskData m) (N M d P : ℕ) (σ : EnvData 3)

/-- The first out-of-range incoming port gives no exact predecessor and preserves the cursor. -/
example (i y : ℕ) :
    exactOracle F a p τ N M d P σ (.exactUnvisit i F.dIn) y = (none, y) ∧
      (exactTour F a p τ N M d P σ).pre (y, .exact i F.dIn) .source = none := by
  simp [exactOracle, moveOracle, exactTour, moveTour, unvisit, Desc.exactUnvisit, moveResult,
    F.inPortNat_eq_none_of_port_ge a y le_rfl]

/-- At the common end, the candidate enumeration stops just before the descriptor count. -/
example (q : ℕ) :
    Candidate.exact (descCount m p.walk N d) q ∉ (exactTour F a p τ N M d P σ).cands .done := by
  simp [exactTour, moveTour]

-- Reversing past the first incoming port continues at the previous descriptor.
example : firstCandidate 3 2 false .done = .ask (.exact 2 1) ∧
    nextCandidate 3 2 false .done (.exact 2 0) = .ask (.exact 1 1) := ⟨rfl, rfl⟩

-- The next candidate is absent at the final index and at an invalid port.
example : nextCandidate 3 2 true .done (.exact 2 1) = .exit ∧
    nextCandidate 3 2 true .done (.exact 0 2) = .exit := ⟨rfl, rfl⟩

-- Both starts have the same local node. Their returned incoming ports distinguish them.
-- Cap two admits the round trip, while cap one rejects from either end.
example :
    let sharedStartForward (i x : ℕ) : Option ℕ × ℕ :=
      if i = 0 ∧ x < 2 then (some x, 2) else (none, x)
    let sharedStartBackward (i q y : ℕ) : Option ℕ × ℕ :=
      if i = 0 ∧ q < 2 ∧ y = 2 then (some 0, q) else (none, y)
    let oracle := moveOracle sharedStartForward sharedStartBackward
    let up (cap : ℕ) : TourCall := ⟨⟨cap, 1, 2⟩, .inl 0⟩
    let down (cap : ℕ) : TourCall := ⟨⟨cap, 1, 2⟩, .inr 1⟩
    (rawProc.RunsTo (up 2) oracle (rawProc.start (up 2), none) 0 (some (.inl 1), 2) ∧
      rawProc.RunsTo (down 2) oracle (rawProc.start (down 2), none) 2
        (some (.inr (.start 0)), 0)) ∧
    (rawProc.RunsTo (up 1) oracle (rawProc.start (up 1), none) 0 (none, 0) ∧
      rawProc.RunsTo (down 1) oracle (rawProc.start (down 1), none) 2 (none, 2)) := by
  intro sharedStartForward sharedStartBackward oracle up down
  let t := moveTour 1 2 sharedStartForward sharedStartBackward
  have hs : t.Sound (Legal 1 2) (fun _ => True) := by
    refine moveTour_sound (forward := sharedStartForward) (backward := sharedStartBackward) ?_ ?_
    · intro i q y x
      simp only [sharedStartForward, sharedStartBackward]
      split_ifs with h h' <;> simp_all [Prod.mk.injEq] <;> omega
    · intro i x q y hx
      simp only [sharedStartForward] at hx
      split_ifs at hx with h
      · exact ⟨trivial, trivial, (Option.some.inj (Prod.mk.inj hx).1) ▸ h.2⟩
      · cases hx
  have ho : t.Oracle (Legal 1 2) (fun _ => True) oracle := by
    refine moveTour_oracle ?_ ?_
    · intro i x h
      simp [sharedStartForward] at h ⊢
      split <;> simp_all
    · intro i q y h
      simp [sharedStartBackward] at h ⊢
      split <;> simp_all
  have hm : t.marks true 3 (2, .done) = [] ++ (0, .start 0) :: [(1, .start 0)] := rfl
  exact ⟨moveTour_runs_pair (K := 2) hs ho trivial hm (by decide),
    moveTour_runs_overflow (K := 1) (tok := 1) hs ho trivial le_rfl hm (by decide)⟩

-- The forward token reverses to the retained ordinal, even when the raw port differs.
-- An unretained predecessor forces replay, leaving the target cursor in place.
example :
    let lookup (_ x : ℕ) := if x = 0 then some 0 else none
    let forward (_ x : ℕ) : Option ℕ × ℕ := (some x, 2)
    let backward (_ q _ : ℕ) : Option ℕ × ℕ := (some 9, q)
    let oracle := retainedMoveOracle lookup forward backward
    let entry : RetainedForwardCall := ⟨5, 1, 2⟩
    let empty : RetainedForwardCall := ⟨5, 0, 2⟩
    let accepted : RetainedBackCall := ⟨5, 0, 2⟩
    let rejected : RetainedBackCall := ⟨0, 1, 2⟩
    retainedForwardProc.raw.RunsTo entry oracle (retainedForwardProc.raw.start entry, none) 0
      (some accepted.token, 2) ∧
    retainedForwardProc.raw.RunsTo entry oracle (retainedForwardProc.raw.start entry, none) 1
      (none, 1) ∧
    retainedForwardProc.raw.RunsTo empty oracle (retainedForwardProc.raw.start empty, none) 0
      (none, 0) ∧
    retainedBackProc.RunsTo accepted oracle (retainedBackProc.start accepted, none) 2
      (some 5, 0) ∧
    retainedBackProc.RunsTo rejected oracle (retainedBackProc.start rejected, none) 2
      (none, 2) := by
  intro lookup forward backward oracle entry empty accepted rejected
  have hf : retainedForward lookup forward entry.width entry.ordinal 0 =
      (some accepted.token, 2) := by
    norm_num [retainedForward, entry, accepted, lookup, forward]
  have hn : retainedForward lookup forward entry.width entry.ordinal 1 = (none, 1) := by
    norm_num [retainedForward, entry, lookup]
  have ha : retainedBackward lookup forward backward accepted.width accepted.ordinal
      accepted.token 2 = (some 5, 0) := by
    norm_num [retainedBackward, accepted, lookup, backward]
  have hr : retainedBackward lookup forward backward rejected.width rejected.ordinal
      rejected.token 2 = (none, 2) := by
    norm_num [retainedBackward, rejected, lookup, forward, backward]
  exact ⟨hf ▸ retainedForwardProc_runsTo lookup forward backward entry 0
      (by simp [entry, lookup]),
    hn ▸ retainedForwardProc_runsTo lookup forward backward entry 1 (by simp [entry, lookup]),
    Turing.MultiTapeTM.Proc.runsTo_raw retainedForwardProc empty oracle 0,
    ha ▸ retainedBackProc_runsTo lookup forward backward accepted 2,
    hr ▸ retainedBackProc_runsTo lookup forward backward rejected 2⟩

end DescriptorTour

open ForwardTerminal ForwardTerminal.ContributionStack
  Cslib.StreamArithmetic Turing.MultiTapeTM in
-- Both clamp readers replay signed offsets in the waiting request's scope. An offset
-- past zero and an unowned offset skip the reader even when its callback would mutate state.
example :
    let task : RowTaskData 3 := ⟨⟨0, 1, 1, 1, 1, [], []⟩, 0, .bin, false⟩
    let row : ForwardTerminal.Row 3 := ⟨task, default, ⟨2, 1, 7⟩⟩
    let inv : Invocation 3 1 :=
      ⟨⟨3, 5, some row⟩, .row .enter, none, .test, [], row.query.budget⟩
    let arg (ordinal : Option ℕ) (signal : Fin 2) : Parameters 3 1 :=
      ⟨inv, .inr (.inr (.inr (.inl ordinal), ⟨signal, 4⟩)), none, none⟩
    let oracle (_ : Route 1) (state : ℕ) : ForwardTerminal.Reply 1 × ℕ :=
      (.inr (toDig 1), state + 1)
    let invalid := invalidClampPlace 4 inv
    let badExplicit := clampAsk (arg (some 7) 0) (some 1)
    let badDefault := clampAsk (arg none 0) (some 7)
    let readExplicit : Parameters 3 1 :=
      ⟨inv, badExplicit, none,
        packRowPlace badExplicit
          (replayRowPlace badExplicit (clampedReadRoute (some 7) ⟨0, 1⟩ true, none)) invalid⟩
    let readDefault : Parameters 3 1 :=
      ⟨inv, badDefault, none,
        packRowPlace badDefault (replayRowPlace badDefault (.inl (.inr none), none)) invalid⟩
    let quarter := RowExprProgram.quarterDefault
    clampAsk (arg (some 7) 0) (some 1) =
      .inr (.inr (.inl (.clampOperand false false), ⟨0, 3⟩)) ∧
      clampAsk (arg none 0) (some 7) =
        .inr (.inr (.inl (.clampOperand true true), ⟨0, 3⟩)) ∧
      replayRowPlace badExplicit ((arg (some 7) 0).current, none) = some 1 ∧
      replayRowPlace badDefault ((arg none 0).current, none) = some 7 ∧
      ((resolveUpdateController 3 0 1 1).script readExplicit).run oracle 5 = (.inr zeroDig, 5) ∧
      readDefault.expressionEnabled 0 1 4 quarter quarter.root.2 = false ∧
      ({ readDefault with replayedPlace := some ⟨0, false⟩ } : Parameters 3 1).expressionEnabled
        0 1 1024 quarter quarter.root.2 = false ∧
      (readDefault.nativeExpressionContext 4 quarter quarter.root.2).cap = 12 ∧
      (arg (some 7) 0).clampShift = (arg none 0).clampShift + 4 ∧
      ((clampController 3 1).script (arg none 1)).run oracle 5 = (.inr zeroDig, 5) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

open ForwardTerminal ForwardTerminal.ContributionStack Cslib.StreamArithmetic in
-- A quarter-default expression can use its caller's digit above the local cap.
-- The same controller checks the initial clock before allocating unary places.
example :
    let program := RowExprProgram.quarterDefault
    let node := program.root.2
    let cost := node.val.depth * program.expr.gapBound
    let task : RowTaskData 3 := ⟨⟨0, 1, 1, 1, 1, [], []⟩, 0, .bin, false⟩
    let row : ForwardTerminal.Row 3 := ⟨task, default, ⟨2, 1, 0⟩⟩
    let inv : Invocation 3 1 :=
      ⟨⟨3, 5, some row⟩, .row .enter, none, .test, [], 100 + cost⟩
    let owner : Route 1 := clampedReadRoute none ⟨0, 90⟩ true
    let route : Route 1 := clampOperandRoute true 0 90 100
    let arg : Parameters 3 1 :=
      ⟨inv, route, none, packRowPlace route (replayRowPlace route (owner, none)) 0⟩
    let later := { arg with replayedPlace := some ⟨102 + cost, true⟩ }
    arg.signalRead.place = 100 ∧ arg.expressionEnabled 0 1 1 program node = true ∧
      later.expressionEnabled 0 1 1 program node = false := by
  intro program node cost task row inv owner route arg later
  have hneed : program.needsCandidate = false := rfl
  have harg : arg.signalRead.place = 100 := rfl
  have hcap : arg.forward.precisionCeiling 1 = 1 * (100 + cost + 1) := rfl
  refine ⟨harg, ?_, ?_⟩
  · have hready : arg.placeReady = true := rfl
    have hrow : arg.forward.context.row.isSome = true := rfl
    simp only [Parameters.expressionEnabled, hready, hrow, hneed, Bool.not_false, Bool.true_or,
      Bool.true_and, harg, hcap]
    apply decide_eq_true
    change 100 + cost ≤ 1 * (100 + cost + 1)
    rw [one_mul]
    exact Nat.le_succ _
  · have hready : later.placeReady = true := rfl
    have hrow : later.forward.context.row.isSome = true := rfl
    have ht : later.signalRead.place = 102 + cost := rfl
    have hcap : later.forward.precisionCeiling 1 = 1 * (100 + cost + 1) := rfl
    simp only [Parameters.expressionEnabled, hready, hrow, hneed, Bool.not_false, Bool.true_or,
      Bool.true_and, ht, hcap]
    apply decide_eq_false
    change ¬ (102 + cost + cost ≤ 1 * (100 + cost + 1))
    omega

open ForwardTerminal ForwardTerminal.ContributionStack in
-- At place 100 a preceding clamp can pass its later operand to the resolver.
-- An unowned request is rejected even when its fallback place has the same value.
example :
    let task : RowTaskData 3 := ⟨⟨0, 1, 1, 1, 1, [], []⟩, 0, .bin, false⟩
    let row : ForwardTerminal.Row 3 := ⟨task, default, ⟨2, 1, 0⟩⟩
    let inv : Invocation 3 1 :=
      ⟨⟨3, 5, some row⟩, .row .enter, none, .test, [], row.query.budget⟩
    let owner : Route 1 := .inr (.inr (.inl .previousEntry, ⟨0, 101⟩))
    let route : Route 1 := inheritedClampRoute (some 0) 0 1
    let arg (caller : Route 1) : Parameters 3 1 :=
      ⟨inv, route, none, packRowPlace route (replayRowPlace route (caller, none)) 100⟩
    let good := arg owner
    let missing := arg (.inl (.inr none))
    let later := clampAsk good (some 114)
    let resolved : Parameters 3 1 :=
      ⟨inv, later, none, packRowPlace later (replayRowPlace later (route, some 100)) 114⟩
    good.signalRead.place = 100 ∧ good.clampEnabled = true ∧
      later = clampOperandRoute false 0 100 114 ∧
      resolved.signalRead.place = 114 ∧ resolved.validUnscaledPlace = true ∧
      missing.signalRead.place = 100 ∧ missing.clampEnabled = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

open ForwardTerminal ForwardTerminal.ContributionStack in
-- A raw entry inherits the recovered resolver place while installing its own
-- index. An unrelated waiting request cannot supply the place.
example {enc : Unit ↪ List Bool}
    (P : Turing.MultiTapeTM.ProcSystem enc (encInvocation 3 1)
      (encRequest 1) (encReply 1) encState) :
    let parent := clampedReadRoute (K := 1) (some 7) ⟨0, 42⟩ true
    let resolver := clampOperandRoute (K := 1) false 0 42 40
    let selected := inheritedUpdateRoute (K := 1) (some 9) 0
    let ordinary : Route 1 := .inr (.inr (.inl .resolveUpdate, ⟨0, 41⟩))
    (replayWaiting P 0 1 4 [(selected, none), (resolver, none), (parent, none)]).2 = some 40 ∧
      (replayWaiting P 0 1 4 [(selected, none), (ordinary, none)]).2 = some 41 ∧
      selected.replay = some (.kept (.inl (some 9))) ∧
      (replayWaiting P 0 1 4 [(selected, none), (resolver, none)]).2 = none ∧
      (replayWaiting P 0 1 4 [(selected, none), (parent, none)]).2 = none := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

open ForwardTerminal ForwardTerminal.ContributionStack in
-- Nested arithmetic replays from the inherited digit place and checks backward underflow.
example {enc : Unit ↪ List Bool}
    (P : Turing.MultiTapeTM.ProcSystem enc (encInvocation 3 1)
      (encRequest 1) (encReply 1) encState) :
    let owner : Route 1 := .inr (.inr (.inl .resolveUpdate, ⟨0, 40⟩))
    let selected := inheritedUpdateRoute (K := 1) (some 9) 0
    let quarter := relativeExpressionRoute (RowExprProgram.root .quarterDefault) 0 40 38
    let threshold := relativeExpressionRoute (RowExprProgram.root (.threshold false)) 0 38 41
    let input := operandExpressionRoute (K := 1) .input 1 38 45
    let underflow := relativeExpressionRoute (RowExprProgram.root .quarterDefault) 0 80 38
    (replayWaiting P 0 1 4 [(threshold, none), (quarter, none), (selected, none),
        (owner, none)]).2 = some 41 ∧
      (replayWaiting P 0 1 4 [(threshold, none), (quarter, none)]).2 = none ∧
      (replayWaiting P 0 1 4 [(underflow, none), (selected, none), (owner, none)]).2 = none ∧
      (replayWaiting P 0 1 4 [(input, none), (quarter, none), (selected, none),
        (owner, none)]).2 = some 45 ∧
      (replayWaiting P 0 1 4 [(input, none)]).2 = none ∧
      ContributionStack.kind P input = some (.inr (.row false)) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

open ForwardTerminal ForwardTerminal.ContributionStack in
-- Both input operands recover the place from the waiting input, including a backwards
-- increment read. A waiting expression alone cannot own either request.
example {enc : Unit ↪ List Bool}
    (P : Turing.MultiTapeTM.ProcSystem enc (encInvocation 3 1)
      (encRequest 1) (encReply 1) encState) :
    let owner : Route 1 :=
      .inr (.inr (.inl (.expression (RowExprProgram.root (.size true))), ⟨0, 40⟩))
    let input := operandExpressionRoute (K := 1) .input 1 40 45
    let direct := rowReadRoute (K := 1) false (some 7) ⟨1, 45⟩
    let previous := rowInputChildRoute (K := 1) true 1 45 47
    let increment := rowInputChildRoute (K := 1) false 1 45 39
    (replayWaiting P 0 1 4 [(previous, none), (input, none), (owner, none)]).2 = some 47 ∧
      (replayWaiting P 0 1 4 [(increment, none), (input, none), (owner, none)]).2 = some 39 ∧
      (replayWaiting P 0 1 4 [(previous, none), (owner, none)]).2 = none ∧
      (replayWaiting P 0 1 4 [(increment, none), (owner, none)]).2 = none ∧
      (replayWaiting P 0 1 4 [(previous, none), (direct, none)]).2 = some 47 ∧
      previous.replay = none ∧ increment.replay = none ∧
      ContributionStack.kind P previous = some (.inr .previous) ∧
      ContributionStack.kind P increment = some (.inr (.row true)) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

open ForwardTerminal ForwardTerminal.ContributionStack in
-- A preceding clamp inherits the place through a relative entry lookup. Its own
-- operand then replays against that recovered place.
example {enc : Unit ↪ List Bool}
    (P : Turing.MultiTapeTM.ProcSystem enc (encInvocation 3 1)
      (encRequest 1) (encReply 1) encState) :
    let input := rowReadRoute (K := 1) false none ⟨1, 40⟩
    let previous := rowInputChildRoute (K := 1) true 1 40 45
    let explicit := inheritedClampRoute (K := 1) (some 6) 1
    let defaultRead := inheritedClampRoute (K := 1) none 0
    let operand := clampOperandRoute (K := 1) false 1 45 42
    (replayWaiting P 0 1 4 [(explicit, none), (previous, none), (input, none)]).2 = some 45 ∧
      (replayWaiting P 0 1 4 [(operand, none), (explicit, none), (previous, none),
        (input, none)]).2 = some 42 ∧
      (replayWaiting P 0 1 4 [(defaultRead, none), (previous, none), (input, none)]).2 = some 45 ∧
      (replayWaiting P 0 1 4 [(explicit, none), (input, none)]).2 = none ∧
      (parameters P 0 1 4 ((explicit, [(previous, none), (input, none)]), ())).placeReady =
        true ∧
      (parameters P 0 1 4 ((explicit, [(input, none)]), ())).placeReady = false ∧
      explicit.replay = some (previousStep (some 6)) ∧
      defaultRead.replay = some (previousStep none) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

open ForwardTerminal ForwardTerminal.ContributionStack in
-- A contribution uses the replayed place of the waiting increment. Its operand then
-- inherits the same descriptor and signal. Missing owners and underflow reject the call.
example {enc : Unit ↪ List Bool}
    (P : Turing.MultiTapeTM.ProcSystem enc (encInvocation 3 1)
      (encRequest 1) (encReply 1) encState) :
    let input := rowReadRoute (K := 1) false none ⟨1, 100⟩
    let increment := rowInputChildRoute (K := 1) false 1 100 104
    let early : Route 1 := .inr (relativeContributionCall 1 7 104 102)
    let late : Route 1 := .inr (relativeContributionCall 1 7 104 109)
    let invalid : Route 1 :=
      .inr (.inr (.inr (.inr ⟨.relativeContribution false, 7⟩), ⟨1, 105⟩))
    let digit := operandRoute (K := 1) 102 true 108
    let coefficient := operandRoute (K := 1) 102 false 98
    let compare : Route 1 := .inl (.inl (.candidate (some (.inr (7, 0)))))
    let stack : List (Frame P 0 1 32) := [(increment, none), (input, none)]
    (parameters P 0 1 32 ((early, stack), ())).call = some ⟨1, 7, 102⟩ ∧
      (parameters P 0 1 32 ((late, stack), ())).call = some ⟨1, 7, 109⟩ ∧
      (parameters P 0 1 32 ((digit, (early, none) :: stack), ())).call = some ⟨1, 7, 102⟩ ∧
      operand (parameters P 0 1 32 ((digit, (early, none) :: stack), ())) = some (true, 108) ∧
      (parameters P 0 1 32 ((early, stack), ())).precision = 102 ∧
      (parameters P 0 1 32 ((digit, (early, none) :: stack), ())).precision = 108 ∧
      (parameters P 0 1 32 ((coefficient, (early, none) :: stack), ())).precision = 98 ∧
      (parameters P 0 1 32 ((compare, (early, none) :: stack), ())).precision = 0 ∧
      (parameters P 0 1 32 ((early, [(input, none)]), ())).call = none ∧
      (parameters P 0 1 32 ((invalid, stack), ())).call = none :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

open ForwardTerminal ForwardTerminal.ContributionStack in
-- Old-default replay subtracts one from the reconstructed threshold operand's place.
example {enc : Unit ↪ List Bool}
    (P : Turing.MultiTapeTM.ProcSystem enc (encInvocation 3 1)
      (encRequest 1) (encReply 1) encState) :
    let parent (place : ℕ) : Route 1 := .inr (.inr (.inl (.thresholdInput false), ⟨1, place⟩))
    let expression : Route 1 :=
      .inr (.inr (.inl (.expression (RowExprProgram.root (.threshold false))), ⟨0, 42⟩))
    let relative := operandExpressionRoute (K := 1) (.thresholdInput false) 0 42 40
    let read := inheritedClampRoute (K := 1) none 0 1
    let operand := clampOperandRoute (K := 1) true 0 39 42
    (replayWaiting P 0 1 4 [(read, none), (parent 40, none)]).2 = some 39 ∧
      (replayWaiting P 0 1 4 [(operand, none), (read, none), (parent 40, none)]).2 = some 42 ∧
      (replayWaiting P 0 1 4 [(read, none), (parent 0, none)]).2 = none ∧
      (replayWaiting P 0 1 4 [(read, none)]).2 = none ∧
      (replayWaiting P 0 1 4 [(read, none), (relative, none), (expression, none)]).2 =
        some 39 ∧
      (replayWaiting P 0 1 4 [(read, none), (relative, none)]).2 = none ∧
      read.replay = some (previousStep none) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

open ForwardTerminal ForwardTerminal.ContributionStack
  Cslib.StreamArithmetic Turing.MultiTapeTM in
-- A valid expression can ask for input at an inherited place above the group allowance.
-- The controller rejects the same route when replay supplies no owner.
example :
    let task : RowTaskData 3 := ⟨⟨0, 1, 1, 1, 1, [], []⟩, 0, .bin, false⟩
    let row : ForwardTerminal.Row 3 := ⟨task, default, ⟨2, 1, 0⟩⟩
    let inv : Invocation 3 1 :=
      ⟨⟨3, 5, some row⟩, .row .enter, none, .test, [], 128⟩
    let owner : Route 1 :=
      .inr (.inr (.inl (.expression (RowExprProgram.root (.size true))), ⟨0, 100⟩))
    let route := operandExpressionRoute (K := 1) .input 1 100 104
    let arg (q : Route 1) : Parameters 3 1 :=
      ⟨inv, route, none, packRowPlace route (replayRowPlace route (q, none)) 104⟩
    (arg owner).signalRead.place = 104 ∧ (arg owner).validRowRead 0 1 = true ∧
      (arg (.inl (.inr none))).validRowRead 0 1 = false := by
  intro task row inv owner route arg
  refine ⟨rfl, ?_, ?_⟩
  · have hrow : (arg owner).forward.context.row.isSome = true := rfl
    have hready : (arg owner).placeReady = true := rfl
    have hvalid : (arg owner).row.query.validCandidate 3 0 1 1 = true := by
      change (⟨2, 1, 0⟩ : KeptVisitInput).validCandidate 3 0 1 1 = true
      decide
    simp [Parameters.validRowRead, hrow, hready, hvalid]
  · have hready : (arg (.inl (.inr none))).placeReady = false := rfl
    simp [Parameters.validRowRead, hready]

open ForwardTerminal ForwardTerminal.ContributionStack Turing.MultiTapeTM in
-- A resolved update replaces the retained ordinal. Its input and quarter-default requests
-- inherit the raw index without applying another group step.
example (p : EstimatorParams) :
    let task : RowTaskData 3 := ⟨⟨0, 1, 1, 1, 1, [], []⟩, 0, .bin, false⟩
    let row : ForwardTerminal.Row 3 := ⟨task, default, ⟨8, 2, 1⟩⟩
    let ctx : Context 3 := ⟨3, 5, some row⟩
    let call : RowSignalRead := ⟨1, 3⟩
    let addressed : Route 1 := resolvedUpdateRoute (some 7) call
    let child (op : RowReadKind) : Route 1 :=
      operandExpressionRoute op call.signal call.place call.place
    let reconstruct (active : Route 1) :=
      ProcSystem.reconstruct (fun (_ : Unit) => ctx) (fun c q => c.step p 0 1 q)
        ((active.replay.getD (.row .enter), [(addressed.replay.getD (.row .enter), ())]), ())
    (reconstruct (child .input)).query = some ⟨8, 2, 7⟩ ∧
      (reconstruct (child (.expression (RowExprProgram.root .quarterDefault)))).query =
        some ⟨8, 2, 7⟩ ∧
      (reconstruct (resolvedUpdateRoute (some 9) call)).query = some ⟨8, 2, 9⟩ ∧
      resolvedUpdateRoute (K := 1) none call = .inl (.inr none) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

open ForwardTerminal ForwardTerminal.ContributionStack Cslib.StreamArithmetic in
-- A rank request installs its raw candidate and inherits precision through the guard.
example {enc : Unit ↪ List Bool}
    (P : Turing.MultiTapeTM.ProcSystem enc (encInvocation 3 1)
      (encRequest 1) (encReply 1) encState) :
    let scan : Route 1 := .inr (.inr (.inl (.groupRank true), ⟨0, 10⟩))
    let request := groupRankAsk (K := 1) true (some ⟨7, false, 3⟩)
    let digit := rankDigitRoute (K := 1) true
    let invalid := groupRankAsk (K := 1) true (some ⟨7, false, 11⟩)
    request.replay = some (.kept (.inl (some 7))) ∧
      (replayWaiting P 0 1 32 [(request, none), (scan, none)]).2 = some 7 ∧
      (replayWaiting P 0 1 32 [(digit, none), (request, none), (scan, none)]).2 = some 7 ∧
      (replayWaiting P 0 1 32 [(invalid, none), (scan, none)]).2 = none ∧
      (replayWaiting P 0 1 32 [(request, none)]).2 = none ∧
      groupRankAsk (K := 1) true none = .inl (.inr none) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

open ForwardTerminal ForwardTerminal.ContributionStack Cslib.StreamArithmetic in
-- A retained statistic reads relative to the waiting maximum in both directions.
example {enc : Unit ↪ List Bool}
    (P : Turing.MultiTapeTM.ProcSystem enc (encInvocation 3 1)
      (encRequest 1) (encReply 1) encState) :
    let maximum := finalRankRoute (K := 1) false 100
    let backward := finalRankAsk (K := 1) false 100 (some ⟨1, false, 3⟩)
    let forward := finalRankAsk (K := 1) false 100 (some ⟨1, true, 4⟩)
    backward = .inr (.inr (.inl (.relativeStatistic false), ⟨0, 3⟩)) ∧
      (replayWaiting P 0 1 32 [(backward, none), (maximum, none)]).2 = some 97 ∧
      (replayWaiting P 0 1 32 [(forward, none), (maximum, none)]).2 = some 104 ∧
      (replayWaiting P 0 1 32 [(backward, none)]).2 = none :=
  ⟨rfl, rfl, rfl, rfl⟩

open ForwardTerminal ForwardTerminal.ContributionStack Cslib.StreamArithmetic in
-- A retained read uses the statistic's recovered place, not its encoded displacement.
example {enc : Unit ↪ List Bool}
    (P : Turing.MultiTapeTM.ProcSystem enc (encInvocation 3 1)
      (encRequest 1) (encReply 1) encState) :
    let maximum := finalRankRoute (K := 1) false 100
    let statistic := relativeStatisticRoute (K := 1) 100 97
    let entry := finalRankAsk (K := 1) true 97 (some ⟨7, true, 4⟩)
    let defaultRead := finalRankAsk (K := 1) false 100 (some ⟨0, false, 2⟩)
    entry.replay = some (.kept (.inl (some 7))) ∧
      (replayWaiting P 0 1 32 [(entry, none), (statistic, none), (maximum, none)]).2 =
        some 101 ∧
      (replayWaiting P 0 1 32 [(defaultRead, none), (maximum, none)]).2 = some 98 ∧
      (replayWaiting P 0 1 32 [(defaultRead, none)]).2 = none :=
  ⟨rfl, rfl, rfl, rfl⟩

open ForwardTerminal ForwardTerminal.ContributionStack in
-- The padded rank and its statistic reserve different lookaheads under the same ceiling.
example :
    let task : RowTaskData 3 := ⟨⟨0, 1, 1, 1, 1, [], []⟩, 0, .bin, false⟩
    let row : ForwardTerminal.Row 3 := ⟨task, default, ⟨2, 1, 0⟩⟩
    let inv : Invocation 3 1 :=
      ⟨⟨3, 5, some row⟩, .row .enter, none, .test, [], 123⟩
    let root (t : ℕ) : Parameters 3 1 :=
      ⟨inv, finalRankRoute false t, none, none⟩
    let statistic (t : ℕ) (ready : Bool) : Parameters 3 1 :=
      ⟨inv, relativeStatisticRoute 100 t, none, some ⟨t, ready⟩⟩
    (root 100).finalRankReady 1 false = true ∧
      (root 101).finalRankReady 1 false = false ∧
      (statistic 120 true).finalRankReady 1 true = true ∧
      (statistic 121 true).finalRankReady 1 true = false ∧
      (statistic 120 false).finalRankReady 1 true = false := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

open ForwardTerminal ForwardTerminal.ContributionStack Cslib.StreamArithmetic Turing.MultiTapeTM in
-- A rejected candidate skips the digit reader. An admitted first coordinate keeps the
-- replayed address and requests signal zero even if the entry arrived with signal one.
example :
    let task : RowTaskData 3 := ⟨⟨0, 1, 1, 1, 1, [], []⟩, 0, .bin, false⟩
    let row : ForwardTerminal.Row 3 := ⟨task, default, ⟨8, 2, 7⟩⟩
    let inv : Invocation 3 1 :=
      ⟨⟨3, 5, some row⟩, .row .enter, none, .test, [], row.query.budget⟩
    let arg : Parameters 3 1 :=
      ⟨inv, .inr (.inr (.inr (.inr ⟨.rankOperand false true, 7⟩), ⟨1, 0⟩)), none,
        some ⟨4, true⟩⟩
    let oracle (_ : Route 1) (state : ℕ) : ForwardTerminal.Reply 1 × ℕ :=
      (.inr (toDig 1), state + 1)
    ((rankSelectedProc 3 1 false).script (arg, false)).run oracle 5 = (.inr zeroDig, 5) ∧
      ((rankSelectedProc 3 1 false).script (arg, true)).run oracle 5 = (.inr (toDig 1), 6) ∧
      rankDigitRoute (K := 1) false = .inr (.inr (.inl (.relativeInput true), ⟨0, 0⟩)) ∧
      rankDigitRoute (K := 1) true =
        .inr (.inr
          (.inl (.relativeExpression (RowExprProgram.root (.size false)) true), ⟨0, 0⟩)) :=
  ⟨rfl, rfl, rfl, rfl⟩

open ForwardTerminal.ContributionStack Cslib.StreamArithmetic in
-- A rank-size operand for the second signal inherits the replayed candidate and requests
-- signal one even though the arithmetic controller itself carries signal zero.
example :
    let program := RowExprProgram.size false
    let node : program.expr.ScheduledNode := ⟨.main (.leaf (1 : Fin 2)), by
      simp [program, RowExprProgram.expr, retentionSizeExpr, sizeExpr, NumExpr.nodes]⟩
    expressionAsk (K := 1) program 8 (some ⟨node, false, 5⟩) =
      .inr (.inr (.inl (.relativeInput false), ⟨1, 3⟩)) := rfl

open ForwardTerminal.ContributionStack Cslib.StreamArithmetic in
-- Both versions of the threshold go through the same group-rank route, with the
-- full-size rank. Check both directions of the offset from the caller.
example (buffered : Bool) :
    let program := RowExprProgram.threshold buffered
    let node : program.expr.ScheduledNode := ⟨.main (.leaf RetentionCutoffInput.rank), by
      cases buffered <;> simp [program, RowExprProgram.expr, retentionCutoffExpr,
        retentionThresholdExpr, NumExpr.nodes]⟩
    expressionAsk (K := 1) program 8 (some ⟨node, true, 6⟩) =
      .inr (.inr (.inl (.relativeGroupRank true false), ⟨0, 2⟩)) ∧
    expressionAsk (K := 1) program 8 (some ⟨node, true, 10⟩) =
      .inr (.inr (.inl (.relativeGroupRank true true), ⟨0, 2⟩)) := ⟨rfl, rfl⟩

open ForwardTerminal.ContributionStack in
-- With one unit of slack, the latest legal threshold-rank request can use all four
-- extra places. Asking one place later would intrude on the size arithmetic's reserve.
example :
    let budget := 10 + 4 + rankSizeReserve true + (descriptorSumWidth 3 1 1 1 + 8)
    rankReadBound 3 1 1 budget true 4 10 1 ∧
      ¬rankReadBound 3 1 1 budget true 4 11 1 ∧
      rankReadBound 3 1 1 budget true 0 14 1 ∧
      ¬rankReadBound 3 1 1 budget true 0 15 1 := by
  simp only [rankReadBound, Nat.add_zero]
  omega

open ForwardTerminal ForwardTerminal.ContributionStack in
-- The inherited rank scan can use the full ceiling. A later or unowned read is rejected.
example :
    let task : RowTaskData 3 := ⟨⟨0, 1, 1, 1, 1, [], []⟩, 0, .bin, false⟩
    let row : ForwardTerminal.Row 3 := ⟨task, default, ⟨2, 1, 0⟩⟩
    let reserve := rankSizeReserve true + (descriptorSumWidth 3 1 1 row.slack + 8)
    let inv : Invocation 3 1 :=
      ⟨⟨3, 5, some row⟩, .row .enter, none, .test, [], 103 + reserve⟩
    let route : Route 1 := .inr (.inr (.inl (.relativeGroupRank true true), ⟨0, 0⟩))
    let arg (place : ℕ) (valid : Bool) : Parameters 3 1 :=
      ⟨inv, route, none, some ⟨place, valid⟩⟩
    (arg 100 true).rankReadReady 1 1 1 true 4 = true ∧
      (arg 101 true).rankReadReady 1 1 1 true 4 = false ∧
      (arg 100 false).rankReadReady 1 1 1 true 4 = false := by
  intro task row reserve inv route arg
  have hroom (place : ℕ) : (arg place true).rankReadReady 1 1 1 true 4 = true ↔
      place + 4 ≤ 104 := by
    rw [(arg place true).rankReadReady_iff (r := row) rfl 1 1 1 true 4]
    change (true = true ∧ place + 4 + rankSizeReserve true +
      (descriptorSumWidth 3 1 1 row.slack + 8) ≤ 1 * (103 + reserve + 1)) ↔ _
    dsimp only [reserve]
    constructor
    · intro h
      have hb := h.2
      omega
    · intro h
      exact ⟨rfl, by omega⟩
  refine ⟨(hroom 100).mpr (by decide), Bool.eq_false_iff.mpr ?_, rfl⟩
  intro h
  have hb := (hroom 101).mp h
  omega

open ForwardTerminal ForwardTerminal.ContributionStack Cslib.StreamArithmetic Turing.MultiTapeTM in
-- The first group and the first place produce zero without invoking the oracle.
-- Later places use signal zero and the preceding clamped default, even from a second-signal call.
example :
    let task : RowTaskData 3 := ⟨⟨0, 1, 1, 1, 1, [], []⟩, 0, .bin, false⟩
    let arg (group place : ℕ) : Parameters 3 1 :=
      let row : ForwardTerminal.Row 3 := ⟨task, default, ⟨8, group, 7⟩⟩
      let inv : Invocation 3 1 :=
        ⟨⟨3, 5, some row⟩, .row .enter, none, .test, [], row.query.budget⟩
      ⟨inv, .inr (.inr (.inl (.thresholdInput false), ⟨1, place⟩)), none, none⟩
    let oracle (q : Route 1) (state : ℕ) : ForwardTerminal.Reply 1 × ℕ :=
      match q with
      | .inr (.inr (.inr (.inr ⟨.priorClamp, 0⟩), req)) =>
        if req.signal = 0 ∧ req.place = 1 then (.inr (toDig 1), state)
        else (.inr zeroDig, state + 1)
      | _ => (.inr zeroDig, state + 1)
    let proc := oldDefaultController 3 1
    let owner : Route 1 :=
      .inr (.inr (.inl (.expression (RowExprProgram.root (.threshold false))), ⟨1, 102⟩))
    let relative := operandExpressionRoute (K := 1) (.thresholdInput false) 1 102 100
    let routed (caller : Route 1) : Parameters 3 1 :=
      { arg 2 0 with
        current := relative
        replayedPlace := packRowPlace relative (replayRowPlace relative (caller, none)) 100 }
    let atHighPlace := routed owner
    let unowned := routed (.inl (.inr none))
    (proc.script (arg 0 5)).run oracle 17 = (.inr zeroDig, 17) ∧
      (proc.script (arg 2 0)).run oracle 17 = (.inr zeroDig, 17) ∧
      (proc.script (arg 2 5)).run oracle 17 = (.inr (toDig 1), 17) ∧
      (proc.script atHighPlace).run oracle 17 = (.inr (toDig 1), 17) ∧
      (proc.script unowned).run oracle 17 = (.inr zeroDig, 17) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

open ForwardTerminal ForwardTerminal.ContributionStack Cslib.StreamArithmetic in
-- At the one nonzero floor place, the floor reader returns one and preserves the state.
example (memory : Cslib.Catalytic.VertexMemory) :
    let task : RowTaskData 3 := ⟨⟨0, 1, 1, 1, 1, [], []⟩, 0, .bin, false⟩
    let row : ForwardTerminal.Row 3 := ⟨task, default, ⟨8, 2, 7⟩⟩
    let inv : Invocation 3 1 :=
      ⟨⟨3, 5, some row⟩, .row .enter, none, .test, [], row.query.budget⟩
    let place := 3 + 10 * row.query.slack + retentionInputExp 2 row.query.slack
    let owner : Route 1 :=
      .inr (.inr (.inl (.expression (RowExprProgram.root (.threshold false))), ⟨0, place + 2⟩))
    let request := operandExpressionRoute (K := 1) (.thresholdInput true) 0 (place + 2) place
    let replayed := replayRowPlace request (owner, none)
    let arg : Parameters 3 1 := ⟨inv, request, none, packRowPlace request replayed 0⟩
    floorOrSupplied 2 3 (fun _ => (zeroDig, 0, memory))
        ((arg, 17, memory), ()) = (toDig 1, 17, memory) := by
  rfl

open ForwardTerminal ForwardTerminal.ContributionStack in
-- The comparator uses the half-size and buffered cutoff programs. Its administrative
-- requests and a malformed operand stay on the ordinary forward route.
example (place : ℕ) :
    let digit (operand : ℕ) : Request 1 := .retention (.inr (some (operand, place)))
    forwardRoute (digit 0) =
        .inr (.inr (.inl (.expression (RowExprProgram.root (.size true))), ⟨0, place⟩)) ∧
      forwardRoute (digit 1) =
        .inr (.inr (.inl (.expression (RowExprProgram.root (.threshold true))), ⟨0, place⟩)) ∧
      forwardRoute (digit 2) = .inl (.inl (digit 2)) ∧
      forwardRoute (K := 1) (.retention (.inl ())) = .inl (.inl (.retention (.inl ()))) ∧
      forwardRoute (K := 1) (.retention (.inr none)) = .inl (.inl (.retention (.inr none))) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

open ForwardTerminal ForwardTerminal.ContributionStack Turing.MultiTapeTM in
-- The addressed route selects the entry expression directly, using the requested coordinate.
example {enc : Unit ↪ List Bool}
    (P : ProcSystem enc (encInvocation 3 1) (encRequest 1) (encReply 1) encState)
    (index place : ℕ) :
    ∀ signal : Fin 2,
      ContributionStack.kind P (resolvedUpdateRoute (some index) ⟨signal, place⟩) =
        some (.inr (.expression (RowExprProgram.root (.entry signal)))) :=
  fun _ => rfl

open ForwardTerminal.ContributionStack Cslib.StreamArithmetic in
-- Signal zero requests the quarter-default at a backward offset. Signal one sends a fixed zero.
example (place : ℕ) :
    let first := RowExprProgram.entry 0
    let second := RowExprProgram.entry 1
    let quarter : (RowExprProgram.entry 0).expr.ScheduledNode :=
      ⟨.main (.leaf EntryUpdateInput.quarterDefault), by
        simp [RowExprProgram.expr, entryUpdateExpr, NumExpr.nodes]⟩
    let quarter' : (RowExprProgram.entry 1).expr.ScheduledNode := quarter
    expressionAsk (K := 1) first 12 (some ⟨quarter, false, 10⟩) =
        .inr (.inr (.inl (.relativeExpression (RowExprProgram.root .quarterDefault) false),
          ⟨0, 2⟩)) ∧
      expressionAsk (K := 1) second 12 (some ⟨quarter', false, place⟩) =
        .inr (.inr (.inl .zero, ⟨0, 0⟩)) :=
  ⟨rfl, rfl⟩

open ForwardTerminal.ContributionStack Cslib.StreamArithmetic in
-- Threshold and first-coordinate requests use different ranks. The second update coordinate
-- uses a zero default even when the previous default stream is nonzero.
example (x : RetentionInputDigits ℕ) (floor : ℕ → Dig) (positions : ℕ → Option ℕ)
    (t : ℕ) :
    rowOperandDigit x floor positions 2 1 4 (x.entry 7) (.groupRank true) 0 t =
        some (rankDigits 2 4 (x.rankOperand positions) t) ∧
      rowOperandDigit x floor positions 2 1 4 (x.entry 7) (.groupRank false) 0 t =
        some (rankDigits 1 4 (x.firstRankOperand positions) t) ∧
      RowExprProgram.operandDigits x floor positions 2 1 4 (x.entry 7) (.entry 1)
        .quarterDefault t = zeroDig :=
  ⟨rfl, rfl, rfl⟩

open ForwardTerminal.ContributionStack Cslib.StreamArithmetic in
-- A default update has the same operands for any input coordinates, even in an empty row.
example (x : RetentionInputDigits Empty) (floor : ℕ → Dig) (positions : ℕ → Option Empty)
    (left right : Fin 2 → ℕ → Dig) :
    RowExprProgram.operandDigits x floor positions 2 1 4 left .quarterDefault =
      RowExprProgram.operandDigits x floor positions 2 1 4 right .quarterDefault := rfl

open Cslib.StreamArithmetic in
-- A raw hole contributes zero at every place for either group rank.
example (x : RetentionInputDigits ℕ) (positions : ℕ → Option ℕ) (c t : ℕ)
    (hole : positions c = none) (threshold : Bool) :
    x.groupRankOperand threshold positions c t = zeroDig := by
  cases threshold <;> simp [RetentionInputDigits.groupRankOperand, RetentionInputDigits.rankOperand,
    RetentionInputDigits.firstRankOperand, hole]
