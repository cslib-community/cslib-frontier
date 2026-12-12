/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.ContourCursor
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.NativeContour
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.SourceMotionStack
-- The contour's root unfolds `scoredTerminalRoot` to the scope of the waiting frames.
import all CslibFrontier.Computability.LogSpaceDerandomization.Estimator.SourceMotionStack

/-!
# Contour runs of the scored stack over the native arithmetic stack

`scoredTerminalShared_contour_graph_calls` runs a contour of the scored stack over any
arithmetic stack, given a meaning `X` of that stack and a family of contracts at each reachable
contour: the controllers of `X` run, the retention probes and exposure reads of the ordinal
scans are legal for `X` and fit the row clock, and the values of `X` are the retention and
exposure answers that the contour's graph uses. This file instantiates it with the arithmetic
stack over the forward stack, `ContributionStack.system (ForwardTerminal.system …)`, and its call
semantics `systemMeaning`. The native arithmetic stack `systemWithNativeOperands` is such a stack
(`systemWithNativeOperands_eq_system`).

For this stack the controller runs, the scope replay, the active ordinal group, the legality and
cost of every probe and read, and all frame charges are discharged, once the meaning's capacity is
a fixed multiple of the initial clock and the workspace bound covers a fixed multiple of the
meaning's width. What remains are the contracts that concern the values of `X`: that the shared
register invariant is closed under the contour's cursor moves, and that `X` answers the retention
probes and exposure reads as the graph's `keep` and `exposed` do.

## Main results

* `ActiveTrail.nativeScored_contour_graph_calls`: positive-clock contours run on the scored stack
  over the arithmetic stack of the forward stack, under the value contracts of its call semantics.
* `ActiveTrail.nativeScored_contour_graph_calls_of_field`: the same with the cursor kept in the
  field as the shared invariant, whose closure under the contour's moves is proved.
* `ActiveTrail.nativeOperands_contour_graph_calls`: the same over the native arithmetic stack
  `systemWithNativeOperands`.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal.SourceTour.GuardedMotion.Stack

namespace ActiveTrail

open Cslib.Complexity Turing.MultiTapeTM Cslib.Catalytic Cslib.StreamArithmetic Cslib.Encoding
  ContributionStack NormalizedMoments

variable {α TPar : Type} {ea : α ↪ List Bool} {encTallyParams : TPar ↪ List Bool}
  (e : NumExpr RowOutputInput) (F : PairedTimeLayerFamily ea)
  (m K N b ηBits rounds : ℕ) (p : EstimatorParams) (widths : α → VertexWidths)
  (hw : ComputableInSpace widths ea encVertexWidths fun a => Nat.log2 (ea a).length)
  (hwidth : (fun a => (widths a).size) ≼ fun a => Nat.log2 (ea a).length)
  (init : α → Context m)
  (hinit : ComputableInSpace init ea encContext fun a => Nat.log2 (ea a).length)
  (depth : ℕ) (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth)
  (henv : ∀ a, (init a).ValidEnvironment) (hgroup : ∀ a, (init a).ValidGroup)
  (hkind : ∀ a, ∀ r ∈ (init a).row, r.task.kind.depth rounds ≤ depth)
  (read : (Invocation m K × ℕ × VertexMemory) × α → Reply K × ℕ × VertexMemory)
  (hread : ComputableInSpace read (encPair (encReadRegisters m K) ea)
    (encPair (ForwardTerminal.encReply K) ContributionStack.encState)
    fun x => (encReadRegisters m K x.1).length + Nat.log2 (ea x.2).length)
  {readOperand : (Parameters m K × ℕ × VertexMemory) × α → Reply K × ℕ × VertexMemory}
  {hoperand : ComputableInSpace readOperand (encPair (encOperandRegisters m K) ea)
    (encPair (ForwardTerminal.encReply K) ContributionStack.encState)
    fun x => (encOperandRegisters m K x.1).length + Nat.log2 (ea x.2).length}
  (rate : ℕ)
  (tally : ProcSystem ea encTallyParams (ScoreStack.encTourCall K) (ScoreStack.encTourReply K)
    (encMotionState encVertexMemory))
  (start : α → Bool ⊕ TerminalFrame × Context m)
  (startSpace : ComputableInSpace start ea (encChildOrdinalCheck m) fun a => (ea a).length.log2)
  (numericCap : α → ℕ)
  (numericCapSpace : ComputableInSpace numericCap ea encUnary fun a => (ea a).length.log2)
  (place : TPar → ℕ) (placeSpace : ComputableInSpace place encTallyParams encNat
    fun t => (encTallyParams t).length)
  (forward : ProductRowProc (ScoreStack.encRequest e K K) (ScoreStack.encReply K K) m K)
  (classify : RowAccessClass) (θ : ℝ) (bound precision : ℕ)

local notation "base" =>
  ForwardTerminal.system m p.walk K N b ηBits rounds p ea F widths hw hwidth init hinit depth
    hN hdepth henv hgroup hkind read hread

local notation "native" => ContributionStack.system (base) p.walk N rate readOperand hoperand

local notation "nativeShared" =>
  OrdinalStack.sharedSystem m p.walk K N start startSpace native Parameters.context
    (Parameters.context_inSpace m K)

local notation "nativeScored" =>
  withScoredOrdinalEvaluator encVertexMemory e F tally nativeShared
    (Parameters.context ∘ Prod.snd)
    (sharedOrdinalContext_space Parameters.context (Parameters.context_inSpace m K))
    numericCap numericCapSpace place placeSpace forward p rounds N depth hN hdepth classify θ
    bound precision

local notation "nativeTrace" => ProcSystem.withRequestTrace nativeScored

local notation "nativeRowSpace" =>
  rowOrdinalContext_space e (Parameters.context ∘ Prod.snd)
    (sharedOrdinalContext_space Parameters.context (Parameters.context_inSpace m K))

local notation "nativeScore" =>
  ScoreStack.system tally (RowOutputStack.system (e := e) nativeShared numericCap numericCapSpace)
    p.walk N classify θ bound precision ((Parameters.context ∘ Prod.snd) ∘ Prod.snd) place
    nativeRowSpace placeSpace

local notation "nativeRoot" =>
  scoredTerminalRoot encVertexMemory e F nativeScore
    (((Parameters.context ∘ Prod.snd) ∘ Prod.snd) ∘ Prod.fst ∘ Prod.snd)
    (scoredRowRoot_space (encTallyParams := encTallyParams) (K := K)
      ((Parameters.context ∘ Prod.snd) ∘ Prod.snd) nativeRowSpace)
    forward p rounds N depth hN hdepth classify θ bound precision

local notation "nativeReplay" =>
  scoredTerminalOrdinalWaiting encVertexMemory e F tally nativeShared
    (Parameters.context ∘ Prod.snd)
    (sharedOrdinalContext_space Parameters.context (Parameters.context_inSpace m K))
    numericCap numericCapSpace place placeSpace forward p rounds N depth hN hdepth classify θ
    bound precision

local notation "nativeWaiting" =>
  OrdinalStack.sharedWaiting m p.walk K N start startSpace native Parameters.context
    (Parameters.context_inSpace m K)

/-- **Positive-clock contours run on the scored stack over the arithmetic stack of the forward
stack**, under the value contracts of its call semantics `systemMeaning`. This is
`scoredTerminalShared_contour_graph_calls` with the arithmetic stack
`ContributionStack.system (ForwardTerminal.system …)` (of which the native arithmetic stack
`systemWithNativeOperands` is an instance; its walk is the scored stack's `p.walk`), the meaning
`X` given by `systemMeaning` at a capacity of at least `c` times the initial clock plus one, the
contour state `X.Inv` and no restriction on the replies (`AnswerOk` is `True`).

The controller runs, the scope replay, the active ordinal group, the legality and cost of the
retention probes and exposure reads, and every frame charge are proved. The premises left concern
roots with a positive clock and the contour's field and roof (`Admitted`):
* the workspace bound `W` covers `c` times the meaning's width plus the word;
* the shared invariant `Inv` is closed under the cursor moves of the contour's terminal graph, of
  the source graph and its guarded steps, and of the paired children;
* at the selector and child-guard scans, `X` answers each legal retention probe with the bit of
  `keep` at the scanned scope, cursor and group, and keeps the registers;
* at an exposure check, the row, its source, the exposure's input digits and a reply table
  exist as in `scoredTerminalShared_contour_graph_calls`, with `X`'s answers to the legal
  retention probes and reads.

The value premises may use that the probe or read is legal for `X` and that the arithmetic stack's
history replays the scanned owner (the root at an exposure check); both are proved here before
the premises are used.

This is a step towards the unconditional contour run of the native stack, not that run: the
cursor-closure and value contracts are assumed. -/
theorem nativeScored_contour_graph_calls (hθ : 0 ≤ θ) :
    let meaning := ContributionStack.systemMeaning F m p.walk K N b ηBits rounds p widths hw hwidth
      init hinit depth hN hdepth henv hgroup hkind read hread (hoperand := hoperand) rate
    ∃ c coeff : ℕ, ∀ {ι : Type} (a : α) (Inv : ℕ × VertexMemory → Prop) (capacity live : ℕ)
      (hlive : ∀ s, Inv s → (ContributionStack.encState s).length ≤ live)
      (hforward : ∀ (i : Invocation m K) s, i.base.ValidGroup → (base).kind i.request = none →
        Inv s → Inv ((base).leaf (((i.request, i.waiting.map fun q => (q, none)), s), a)).2)
      (hoperandInv : ∀ (i : Parameters m K) s, i.forward.base.ValidGroup → Inv s →
        Inv (readOperand ((i, s), a)).2),
      c * ((init a).rowBudget + 1) ≤ capacity →
      let X := (meaning.2 a Inv capacity live hlive hforward hoperandInv).val
      ∀ (keep : Context m → ℕ → ℕ → ℕ → Bool) (exposed : Context m → ℕ × Node K → Bool)
        (modulus roof word W : ℕ),
      let resolve (scope : Context m) (x : ℕ) := scope.query.bind fun row =>
        TerminalFrame.resolveKept m p.walk K N row.budget (keep scope x)
          row.producingGroup row.ordinal
      let keptRead := scopedKeptOrdinal p.walk K N keep
      let accept (root : Context m) := exposedSourceGuard p rounds N root keptRead (exposed root)
      let initialRow (row : RowCallData m) : Context m :=
        ⟨modulus, roof, some (Row.ofCall row)⟩
      let moves := terminalRecursivePairedRowMotion p rounds N depth F a resolve accept
        hN hdepth initialRow
      let raw := terminalContourProc p rounds N m K F.dIn depth hN hdepth
      let input (cmd : ContourCommand K) (waiting : List (nativeTrace).Frame) :=
        ((nativeTrace).par (((.inr (.inr cmd) : TerminalCall (ScoreStack.StackRequest e K K) K),
          waiting), a)).1.contour
      let rootOf (waiting : List (nativeTrace).Frame) := nativeRoot waiting a
      let Admitted (root : Context m) := 0 < (root.query.getD ⟨0, 0, 0⟩).budget ∧
        root.modulus = modulus ∧ root.roof = roof
      c * (X.W + 1) + 2 * (encNat word).length + 1 ≤ W →
      (∀ root, Admitted root → ∀ req x mem, Inv (x, mem) →
        Inv ((terminalGraphReply p rounds N F a resolve (accept root) moves root req x).2, mem)) →
      (∀ root, Admitted root → ∀ q x mem, Inv (x, mem) →
        let graph := SourceTour.graph p rounds N root moves.left moves.back F a
        Inv ((transitionReply graph q x).2, mem) ∧
          Inv ((transitionReply (graph.guardSteps (accept root)) q x).2, mem)) →
      (∀ root, Admitted root → ∀ request tag x mem, Inv (x, mem) →
        Inv ((pairedReply p rounds N moves (pairedRequest p rounds N root request) tag x).2,
          mem)) →
      (∀ (cmd : ContourCommand K) (waiting : List (nativeTrace).Frame)
        (contour selector : (nativeTrace).Frame) (req : TerminalRequest K)
        k owner row (addr : TerminalFrame.OrdinalRequest) (s : ℕ × VertexMemory),
        let root := rootOf waiting
        Admitted root →
        contour.1 = .inr (.inr cmd) → selector.1 = .inr (.inl req) →
        selectionState req = some k →
        TerminalFrame.replay p rounds N root (k.records.map SourceRecord.terminal) = some owner →
        (k.selectionContext owner).query = some row →
        let group := addr.replay row
        let history := (.inl (.inl (.ordinalGroup addr)), none) ::
          nativeWaiting (nativeReplay (selector :: contour :: waiting))
        addr.lag ≤ row.producingGroup → group.validCandidate m p.walk K N = true → Inv s →
        ((native).par ((.inl (.inl (.row .enter)),
          nativeWaiting (nativeReplay (selector :: contour :: waiting))), a)).context = owner →
        ∀ i : Option ℕ, (i.elim True fun i =>
            i < descriptorCandidateCount m p.walk K N (groups group.budget)
              group.producingGroup) →
          X.Legal ((native).par ((keepProbe i, history), a)) →
          X.value ((native).par ((keepProbe i, history), a)) s = (.inl (.inr (.inr
            (i.elim false (keep (k.selectionContext owner) s.1 group.producingGroup)))), s)) →
      (∀ (waiting : List (nativeTrace).Frame) (contour selector : (nativeTrace).Frame) (q : Query K)
        (caller source : (nativeTrace).Frame) (x : ℕ) (mem : VertexMemory) addr row,
        let root := rootOf waiting
        let history := selector :: contour :: waiting
        let site := childOrdinalSite p rounds N depth (some (root, q))
        let scopedKeep := keep (site.elim (fun _ => root) Prod.snd) x
        let selected : Option KeptVisitInput :=
          site.elim (fun _ => none) fun (_, owner) => owner.query
        let group := addr.replay row
        let probeHistory := (.inl (.inl (.ordinalGroup addr)), none) ::
          nativeWaiting (nativeReplay (caller :: source :: history))
        Admitted root → routeCallback q .guard = .guard →
        source.1 = .inl (.inr (.inl q)) → caller.1 = .inl (.inr (.inr .guard)) →
        Inv (x, mem) → selected = some row →
        addr.lag ≤ row.producingGroup → group.validCandidate m p.walk K N = true →
        ((native).par ((.inl (.inl (.row .enter)),
          nativeWaiting (nativeReplay (caller :: source :: history))), a)).context =
            site.elim (fun _ => root) Prod.snd →
        ∀ i : Option ℕ, (i.elim True fun i =>
            i < descriptorCandidateCount m p.walk K N (groups group.budget)
              group.producingGroup) →
          X.Legal ((native).par ((keepProbe i, probeHistory), a)) →
          X.value ((native).par ((keepProbe i, probeHistory), a)) (x, mem) =
            (.inl (.inr (.inr (i.elim false (scopedKeep group.producingGroup)))), (x, mem))) →
      (∀ (waiting : List (nativeTrace).Frame) (contour selector : (nativeTrace).Frame) (q : Query K)
        (source : (nativeTrace).Frame) (w x : ℕ) (mem : VertexMemory),
        let root := rootOf waiting
        let history := selector :: contour :: waiting
        Admitted root → routeCallback q .guard = .exposure →
        source.1 = .inl (.inr (.inl q)) → Inv (x, mem) →
        ∃ (row : KeptVisitInput) (node : Node K) (digits : RetentionInputDigits ι)
          (pos : ℕ → Option ι)
          (replies : OrdinalStack.Request K → (ℕ × ℕ × VertexMemory) →
            OrdinalStack.Reply K × ℕ × ℕ × VertexMemory),
        let state := (x, mem)
        let s := (w, state)
        root.query = some row ∧ guardedSource q = some node ∧
        exposed root (x, node) =
          retainedExposure m p.walk K N row node classify θ bound precision
            (keep root x) digits pos ∧
        (∀ r, replies (.inr (.inl r)) s =
          (TerminalFrame.ordinalRetentionReply m p.walk K N row
            (fun req i live =>
              (i.elim false (keep root x (row.producingGroup - req.lag)), live))
            r s).map (fun answer => .inr (.inl answer)) id) ∧
        replies (.inr (.inr (.inl (.inr none)))) s = (.inr (.inr (.inr zeroDig)), s) ∧
        (∀ i < compatibleCapacity K 1 0, ∀ j ≤ precision,
          replies (.inr (.inr (clampedReadRoute (some i) ⟨0, j⟩ true))) s =
            (.inr (.inr (.inr (digits.firstRankOperand pos i j))), s)) ∧
        (∀ j ≤ precision, replies (.inr (.inr (finalRankRoute false j))) s =
          let digit := digits.finalRankDigits pos K (compatibleCapacity K 1 0) j
          (.inr (.inr (.inr digit)), s)) ∧
        (∀ (caller : (nativeTrace).Frame) addr, caller.1 = .inl (.inr (.inr .exposure)) →
          let group := addr.replay row
          let probeHistory := (.inl (.inl (.ordinalGroup addr)), none) ::
            nativeWaiting (nativeReplay (caller :: source :: history))
          ((native).par ((.inl (.inl (.row .enter)),
            nativeWaiting (nativeReplay (caller :: source :: history))), a)).context = root →
          addr.lag ≤ row.producingGroup → group.validCandidate m p.walk K N = true →
          ∀ i : Option ℕ, (i.elim True fun i =>
              i < descriptorCandidateCount m p.walk K N (groups group.budget)
                group.producingGroup) →
            X.Legal ((native).par ((keepProbe i, probeHistory), a)) →
            X.value ((native).par ((keepProbe i, probeHistory), a)) state =
              (.inl (.inr (.inr (i.elim false (keep root x group.producingGroup)))), state)) ∧
        (∀ (caller : (nativeTrace).Frame) (r : ContributionStack.Route K),
          caller.1 = .inl (.inr (.inr .exposure)) →
          (r = .inl (.inr none) ∨ ∃ i < compatibleCapacity K 1 0,
            ∃ j ≤ precision, r = clampedReadRoute (some i) ⟨0, j⟩ true) ∨
            (∃ j ≤ precision, r = finalRankRoute false j) →
          let probeHistory := nativeWaiting (nativeReplay (caller :: source :: history))
          let answer := X.value ((native).par ((r, probeHistory), a)) state
          ((native).par ((.inl (.inl (.row .enter)), probeHistory), a)).context = root →
          X.Legal ((native).par ((r, probeHistory), a)) →
          answer.2 = state ∧ replies (.inr (.inr r)) s = (.inr (.inr answer.1), s))) →
      ∀ (n : ℕ) (cmd : ContourCommand K) (waiting : List (nativeTrace).Frame)
        (cursor : ℕ) (memory : VertexMemory) (out : Option (ℕ ⊕ TerminalState K) × ℕ)
        (budget : ℕ),
      let root := rootOf waiting
      let entry : TerminalCall (ScoreStack.StackRequest e K K) K := .inr (.inr cmd)
      Inv (cursor, memory) →
      raw.RunsTo (input cmd waiting)
        (terminalGraphReply p rounds N F a resolve (accept root) moves root)
        (raw.start (input cmd waiting), none) cursor out →
      ((nativeTrace).encFrame (entry, none)).length ≤ W → budget ≤ W →
      0 < n → (root.query.getD ⟨0, 0, 0⟩).budget = n → root.modulus = modulus →
      root.roof = roof →
      2 * (encTerminalCall (ScoreStack.encRequest e K K) K entry).length + coeff * n ≤ budget →
      Calls (nativeTrace).body (nativeTrace).encFrame (encMotionState encVertexMemory) a W
        waiting (((entry, none), none), word, cursor, memory) budget
        (.inr out.1, word, out.2, memory) (fun _ => True) := by
  intro meaning
  have replay := ContributionStack.system_scopeReplay (base) p.walk N rate rounds p readOperand
    hoperand (ForwardTerminal.system_scopeReplay F m p.walk K N b ηBits rounds p widths hw hwidth
      init hinit depth hN hdepth henv hgroup hkind read hread)
  obtain ⟨G, D, B, Hc, Ic, Jc, Re, Se, Te, Ue, Ve, D_pos, Ic_pos, Se_pos, run⟩ :=
    scoredTerminalShared_contour_graph_calls e F tally native Parameters.context
      (Parameters.context_inSpace m K) start startSpace numericCap numericCapSpace place
      placeSpace forward p rounds N depth hN hdepth classify θ bound precision hθ replay
  obtain ⟨Bk, keepAdmit⟩ := ContributionStack.systemMeaning_keepProbe_of_clock F m p.walk K N b
    ηBits rounds p widths hw hwidth init hinit depth hN hdepth henv hgroup hkind read hread
    (hoperand := hoperand) rate
  obtain ⟨Bl, leafAdmit⟩ := ContributionStack.systemMeaning_rowOutputLeaf_of_clock F m p.walk K N b
    ηBits rounds p widths hw hwidth init hinit depth hN hdepth henv hgroup hkind read hread
    (hoperand := hoperand) rate
  obtain ⟨Bi, idleAdmit⟩ := ContributionStack.systemMeaning_idle_of_clock F m p.walk K N b ηBits
    rounds p widths hw hwidth init hinit depth hN hdepth henv hgroup hkind read hread
    (hoperand := hoperand) rate
  obtain ⟨L, wire⟩ := OrdinalStack.groupRequest_charge m p.walk K N
  -- One rate covers the retention probes, the exposure reads and the no-op.
  let R := max Bk (max (Bl * (precision + 1)) Bi)
  obtain ⟨coeff, contour⟩ := run R
  let E := ((nativeShared).encFrame (.inr (.inl none), none)).length
  let c := (L + G + D * R) + (L + Hc + Ic * R) + (L + Re + Se * R) + R +
    (B * (E + D + 1) + Jc * (E + Ic + 1) + Te * (E + Se + 1) + Ve * (Ue + 1))
  refine ⟨c, coeff, ?_⟩
  intro ι a Inv capacity live hlive hforward hoperandInv hcapacity X keep exposed modulus roof
    word W resolve keptRead accept initialRow moves raw input rootOf Admitted hW graphClosed
    stepClosed pairedClosed selectorValues guardValues exposureValues n cmd waiting cursor
    memory out budget root entry inv traversal entryBound budgetBound pos clockEq field roofEq
    paid
  obtain ⟨-, -, invEq, widthEq, -⟩ :=
    (meaning.2 a Inv capacity live hlive hforward hoperandInv).property
  have toX (s) (h : Inv s) : X.Inv s := invEq ▸ h
  have ofX (s) (h : X.Inv s) : Inv s := invEq ▸ h
  have Rc : R ≤ c := by omega
  have width : capacity + 1 ≤ X.W := widthEq ▸ Nat.le_max_left _ _
  have scaled {k : ℕ} (hk : k ≤ c) : k * ((init a).rowBudget + 1) ≤ capacity :=
    (Nat.mul_le_mul_right _ hk).trans hcapacity
  -- A retention probe below a reached row is legal, fits the rate and its frame fits `X.W`.
  have probe (Gc Dc : ℕ) (Dc_pos : 0 < Dc) (room : L + Gc + Dc * R ≤ c)
      (stack : List (native).Frame) (r : Row m) (row : KeptVisitInput)
      (addr : TerminalFrame.OrdinalRequest)
      (hrow : ((native).par ((.inl (.inl (.row .enter)), stack), a)).context.row = some r)
      (hb : row.budget = r.query.budget) (hg : row.producingGroup = r.query.producingGroup)
      (hlag : addr.lag ≤ row.producingGroup)
      (hvalid : (addr.replay row).validCandidate m p.walk K N = true) :
      2 * (OrdinalStack.encRequest K (.inr (.inl (some addr)))).length +
          Gc * (addr.replay row).slack + Dc * (R * (row.budget + 1)) + 1 ≤ Dc * (X.W + 1) ∧
      ∀ i : Option ℕ, (i.elim True fun i =>
          i < descriptorCandidateCount m p.walk K N (groups (addr.replay row).budget)
            (addr.replay row).producingGroup) →
        let par := (native).par
          ((keepProbe i, (.inl (.inl (.ordinalGroup addr)), none) :: stack), a)
        X.Legal par ∧ X.need par ≤ R * (row.budget + 1) := by
    obtain ⟨valid, clock⟩ := ContributionStack.system_context_row F m p.walk K N b ηBits rounds p
      widths hw hwidth init hinit depth hN hdepth henv hgroup hkind read hread
      (hoperand := hoperand) rate a _ stack hrow
    have same : addr.replay row = addr.replay r.query :=
      TerminalFrame.OrdinalRequest.replay_congr addr hb hg
    have rowBudget : row.budget ≤ (init a).rowBudget := hb ▸ clock
    have groupValid : row.producingGroup < groups row.budget := by rw [hb, hg]; exact valid
    refine ⟨?_, ?_⟩
    · have lengthBound := wire groupValid hlag hvalid
      have slack : (addr.replay row).slack ≤ row.budget + 1 := by
        rw [TerminalFrame.OrdinalRequest.replay_slack]
        exact dyadicSlack_groups_le _ _
      have e1 : 2 * (OrdinalStack.encRequest K (.inr (.inl (some addr)))).length ≤
          L * (row.budget + 1) := lengthBound.trans (Nat.mul_le_mul_left L slack)
      have e2 : Gc * (addr.replay row).slack ≤ Gc * (row.budget + 1) :=
        Nat.mul_le_mul_left Gc slack
      have e3 : (L + Gc + Dc * R) * (row.budget + 1) = L * (row.budget + 1) +
          Gc * (row.budget + 1) + Dc * (R * (row.budget + 1)) := by ring
      have e4 : (L + Gc + Dc * R) * (row.budget + 1) ≤ capacity :=
        (Nat.mul_le_mul room (Nat.succ_le_succ rowBudget)).trans hcapacity
      have e5 : X.W + 1 ≤ Dc * (X.W + 1) := Nat.le_mul_of_pos_left _ Dc_pos
      omega
    · intro i hi
      rw [same] at hi
      obtain ⟨legal, cost⟩ := keepAdmit a Inv capacity live hlive hforward hoperandInv
        (scaled (Nat.le_max_left _ _ |>.trans Rc)) stack r addr i hrow (hg ▸ hlag) hi
      exact ⟨legal, cost.trans (hb ▸ Nat.mul_le_mul_right _ (Nat.le_max_left _ _))⟩
  -- The exposure test's reads and the no-op below a reached row are legal and fit the rate.
  have leaf (stack : List (native).Frame) (r : Row m) (route : Route K)
      (hrow : ((native).par ((.inl (.inl (.row .enter)), stack), a)).context.row = some r)
      (shape : (route = .inl (.inr none) ∨ ∃ i < compatibleCapacity K 1 0,
        ∃ j ≤ precision, route = clampedReadRoute (some i) ⟨0, j⟩ true) ∨
        (∃ j ≤ precision, route = finalRankRoute false j)) :
      X.Legal ((native).par ((route, stack), a)) ∧
        X.need ((native).par ((route, stack), a)) ≤ R * (r.query.budget + 1) := by
    have leafRate : Bl * (precision + 1) ≤ R :=
      (Nat.le_max_left _ _).trans (Nat.le_max_right _ _)
    rcases shape with (rfl | ⟨i, hi, j, hj, rfl⟩) | ⟨j, hj, rfl⟩
    · have idleRate : Bi ≤ R := (Nat.le_max_right _ _).trans (Nat.le_max_right _ _)
      obtain ⟨legal, cost⟩ := idleAdmit a Inv capacity live hlive hforward hoperandInv
        (scaled (idleRate.trans Rc)) stack r hrow
      exact ⟨legal, cost.trans (Nat.mul_le_mul_right _ idleRate)⟩
    · obtain ⟨legal, cost⟩ := leafAdmit a Inv capacity live hlive hforward hoperandInv precision
        (scaled (leafRate.trans Rc)) stack r i .first j hrow hi hj
      exact ⟨legal, cost.trans (Nat.mul_le_mul_right _ leafRate)⟩
    · have capacityPos : 0 < compatibleCapacity K 1 0 := by
        unfold compatibleCapacity
        positivity
      obtain ⟨legal, cost⟩ := leafAdmit a Inv capacity live hlive hforward hoperandInv precision
        (scaled (leafRate.trans Rc)) stack r 0 .rank j hrow capacityPos hj
      exact ⟨legal, cost.trans (Nat.mul_le_mul_right _ leafRate)⟩
  -- A frame bound `Bc * (max E (Dc * (X.W + 1)) + 1)` fits the workspace.
  have frame (Bc Dc : ℕ) (room : Bc * (E + Dc + 1) ≤ c) :
      Bc * (max E (Dc * (X.W + 1)) + 1) + 2 * (encNat word).length + 1 ≤ W := by
    have e0 : max E (Dc * (X.W + 1)) ≤ E + Dc * (X.W + 1) :=
      max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
    have e1 : (E + Dc + 1) * (X.W + 1) = E * (X.W + 1) + Dc * (X.W + 1) + (X.W + 1) := by ring
    have e2 : E ≤ E * (X.W + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have e3 : Bc * (max E (Dc * (X.W + 1)) + 1) ≤ Bc * ((E + Dc + 1) * (X.W + 1)) :=
      Nat.mul_le_mul_left _ (by omega)
    have e4 : Bc * ((E + Dc + 1) * (X.W + 1)) ≤ c * (X.W + 1) := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ room
    omega
  refine contour (ι := ι) a X
    (ContributionStack.system_controller_runsTo F m p.walk K N b ηBits rounds p widths hw hwidth
      init hinit depth hN hdepth henv hgroup hkind read hread rate a X)
    (AnswerOk := fun _ => True) (fun _ _ _ _ => trivial) (fun _ _ => rfl) keep exposed modulus
    roof word W (fun _ _ x mem => X.Inv (x, mem)) ?_ ?_ n cmd waiting cursor memory out budget
    (toX _ inv) traversal entryBound budgetBound pos clockEq field roofEq paid
  · intro cmd waiting cursor memory out good _ clockPos field' roof' root entry control proc params
      contourFrame graphReply graph move Inv' frameBudget ordReply groupCharge
    have admitted : Admitted root := ⟨clockPos, field', roof'⟩
    let rawRoot := ((nativeScored).par ((.inr (.inl .idle), waiting), a)).contour.1
    have unfoldRoot : root = replayRoot rounds depth rawRoot := rfl
    have rootEq : rawRoot = root :=
      (replayRoot_eq_of_pos rounds depth (root := rawRoot) (unfoldRoot ▸ clockPos)).symm
    have valid : root.ValidEnvironment ∧ root.ValidGroup ∧ root.KindBound rounds depth :=
      replayRoot_valid rounds depth rawRoot
    refine ⟨good, frame B D (by omega), fun req x mem h => ⟨toX _ (graphClosed root admitted req
      x mem (ofX _ h)), trivial⟩, trivial, trivial, fun _ _ _ _ => trivial, ?_, ?_⟩
    · intro z req direction ask selector fc hSave f q next fs hSaveSel _ x mem good history
        result model tagged
      refine ⟨toX _ (stepClosed root admitted q x mem (ofX _ good)).2, trivial, ?_, ?_, ?_, ?_⟩
      · rintro r ⟨w, y, mem'⟩ ⟨same, inv'⟩
        refine ⟨⟨same, ?_⟩, trivial⟩
        change X.Inv ((GuardedMotion.oracle graph (accept root) q (routeCallback q r).request y).2,
          mem')
        generalize (routeCallback q r).request = r'
        cases r' with
        | guard => rw [GuardedMotion.oracle_guard]; exact inv'
        | move =>
          rw [GuardedMotion.oracle_motion _ _ _ .move _ nofun]
          cases motionQuery q .move with
          | none => exact inv'
          | some r'' => exact toX _ (stepClosed root admitted r'' y mem' (ofX _ inv')).1
        | undo =>
          rw [GuardedMotion.oracle_motion _ _ _ .undo _ nofun]
          cases motionQuery q .undo with
          | none => exact inv'
          | some r'' => exact toX _ (stepClosed root admitted r'' y mem' (ofX _ inv')).1
      · intro r request tag w y mem' _ ⟨same, inv'⟩ product
        exact ⟨⟨same, toX _ (pairedClosed root admitted request tag y mem' (ofX _ inv'))⟩, trivial⟩
      · intro source w y mem' route sourceTag ⟨same, inv'⟩ site scopedKeep selected state
          probeFrameBudget
        change w = word at same
        subst w
        refine ⟨frame Jc Ic (by omega), fun _ => trivial, ?_⟩
        intro caller addr row callerTag hsel group request probeHistory hlag hvalid
        have hsel' : site.elim (fun _ => none) (fun (_, owner) => owner.query) = some row := hsel
        rcases hs : site with flag | ⟨f', owner⟩
        · rw [hs] at hsel'
          cases hsel'
        rw [hs] at hsel'
        change owner.query = some row at hsel'
        obtain ⟨node, picked, check⟩ :=
          childOrdinalCheck_of_site p rounds N depth valid.1 valid.2.1 valid.2.2 hs
        have ownerEq := scoredTerminalShared_guard_owner e F tally native Parameters.context
          (Parameters.context_inSpace m K) start startSpace numericCap numericCapSpace place
          placeSpace forward p rounds N depth hN hdepth classify θ bound precision q false caller
          source history a replay callerTag sourceTag (owner := owner)
          (by
            change ∃ node f, guardedSource q = some node ∧
              childOrdinalCheck p rounds N rawRoot node = .inr (f, owner)
            rw [rootEq]
            exact ⟨node, f', picked, check⟩)
        obtain ⟨r, ownerRow, rq⟩ := Context.row_of_query hsel'
        have hrow : ((native).par ((.inl (.inl (.row .enter)),
            nativeWaiting (nativeReplay (caller :: source :: history))), a)).context.row =
              some r := by
          rw [show ((native).par _).context = owner from ownerEq]
          exact ownerRow
        obtain ⟨charge, admit⟩ := probe Hc Ic Ic_pos (by omega) _ r row addr hrow (by rw [rq])
          (by rw [rq]) hlag hvalid
        refine ⟨charge, fun i hi => ?_⟩
        obtain ⟨legal, need⟩ := admit i hi
        exact ⟨legal, need, guardValues waiting fc fs q caller source y mem' addr row admitted
          route sourceTag callerTag (ofX _ inv') hsel hlag hvalid
          (by change _ = site.elim (fun _ => root) Prod.snd; rw [hs]; exact ownerEq) i hi legal⟩
      · intro source w y mem' route sourceTag ⟨same, inv'⟩
        change w = word at same
        subst w
        obtain ⟨row, node, digits, pos, replies, rowQuery, picked, exposedEq, ordinalReplies,
          idle, first, rank, probeValues, arithValues⟩ :=
          exposureValues waiting fc fs q source word y mem' admitted route sourceTag (ofX _ inv')
        have ownerEq (caller : (nativeTrace).Frame)
            (callerTag : caller.1 = .inl (.inr (.inr .exposure))) :=
          scoredTerminalShared_guard_owner e F tally native Parameters.context
            (Parameters.context_inSpace m K) start startSpace numericCap numericCapSpace place
            placeSpace forward p rounds N depth hN hdepth classify θ bound precision q true caller
            source history a replay callerTag sourceTag (owner := root) rootEq
        obtain ⟨r, rootRow, rq⟩ := Context.row_of_query rowQuery
        have hrow (caller : (nativeTrace).Frame)
            (callerTag : caller.1 = .inl (.inr (.inr .exposure))) :
            ((native).par ((.inl (.inl (.row .enter)),
              nativeWaiting (nativeReplay (caller :: source :: history))), a)).context.row =
                some r := by
          rw [show ((native).par _).context = root from ownerEq caller callerTag]
          exact rootRow
        refine ⟨row, node, digits, pos, replies, rowQuery, picked, exposedEq, ordinalReplies, idle,
          first, rank, frame Te Se (by omega), ?_, fun _ => trivial, ?_, ?_⟩
        · have e1 : Ue * (X.W + 1) + 1 ≤ (Ue + 1) * (X.W + 1) := by
            rw [Nat.add_mul, Nat.one_mul]
            omega
          have e2 : Ve * ((Ue + 1) * (X.W + 1)) ≤ c * (X.W + 1) := by
            rw [← Nat.mul_assoc]
            exact Nat.mul_le_mul_right _ (by omega)
          have e3 := Nat.mul_le_mul_left Ve e1
          omega
        · intro caller addr callerTag group request probeHistory hlag hvalid
          obtain ⟨charge, admit⟩ := probe Re Se Se_pos (by omega) _ r row addr
            (hrow caller callerTag) (by rw [rq]) (by rw [rq]) hlag hvalid
          refine ⟨charge, fun i hi => ?_⟩
          obtain ⟨legal, need⟩ := admit i hi
          exact ⟨legal, need, probeValues caller addr callerTag (ownerEq caller callerTag) hlag
            hvalid i hi legal⟩
        · intro caller route' callerTag shape probeHistory par answer
          obtain ⟨legal, need⟩ := leaf _ r route' (hrow caller callerTag) shape
          obtain ⟨kept, replied⟩ := arithValues caller route' callerTag shape
            (ownerEq caller callerTag) legal
          exact ⟨legal, rq ▸ need, kept, replied⟩
    · intro contour selector req k owner row addr s contourTag selectorTag selected replayed query
        group history hlag hvalid good
      have recovered : TerminalFrame.replay p rounds N
          ((nativeScored).par ((.inr (.inl .idle), contour :: waiting), a)).contour.1
          (k.records.map SourceRecord.terminal) = some owner := by
        obtain ⟨tag, saved⟩ := contour
        change tag = entry at contourTag
        subst contourTag
        change TerminalFrame.replay p rounds N rawRoot _ = _
        rw [rootEq]
        exact replayed
      have ownerEq := scoredTerminalShared_selector_owner e F tally native Parameters.context
        (Parameters.context_inSpace m K) start startSpace numericCap numericCapSpace place
        placeSpace forward p rounds N depth hN hdepth classify θ bound precision req k selector
        (contour :: waiting) a replay selectorTag selected recovered
      obtain ⟨r, ownerRow, hb, hg⟩ := k.selectionContext_query query
      have hrow : ((native).par ((.inl (.inl (.row .enter)),
          nativeWaiting (nativeReplay (selector :: contour :: waiting))), a)).context.row =
            some r := by
        rw [show ((native).par _).context = owner from ownerEq]
        exact ownerRow
      obtain ⟨charge, admit⟩ := probe G D D_pos (by omega) _ r row addr hrow hb hg hlag hvalid
      refine ⟨charge, fun i hi => ?_⟩
      obtain ⟨legal, need⟩ := admit i hi
      exact ⟨legal, need, (selectorValues cmd waiting contour selector req k owner row addr s
        admitted contourTag selectorTag selected replayed query hlag hvalid (ofX _ good) ownerEq
        i hi legal)⟩
  · intro _ _ _ _ _ _ x mem _ _ _ _ _ _ good
    exact good

/-- **Positive-clock contours run on the scored stack over the arithmetic stack of the forward
stack, with the cursor in the field.** This is `nativeScored_contour_graph_calls` with the shared
invariant `Inv (x, mem) := x < modulus ∧ Typed mem` for any predicate `Typed` on the vertex
memory, once the field has at least two elements and contains the vertex set (`F.dim a ≤
modulus`). The closure of `Inv` under the cursor moves of the terminal graph, the source graph
with and without its step guard, and the paired children is proved
(`terminalGraphReply_cursor_lt`, `SourceTour.transitionReply_cursor_lt`,
`SourceTour.transitionReply_guardSteps_cursor_lt`, `SourceTour.pairedReply_cursor_lt`, with the
recursive motion bounded by `terminalRecursivePairedRowMotion_cursorBelow`).

The premises left are those of `nativeScored_contour_graph_calls` other than the closure: the
invariant's contracts for the forward and operand readers (`hlive`, `hforward`, `hoperandInv`),
the workspace bound, and the value contracts at the selector scans, the child guards and the
exposure checks. -/
theorem nativeScored_contour_graph_calls_of_field (hθ : 0 ≤ θ) :
    let meaning := ContributionStack.systemMeaning F m p.walk K N b ηBits rounds p widths hw hwidth
      init hinit depth hN hdepth henv hgroup hkind read hread (hoperand := hoperand) rate
    ∃ c coeff : ℕ, ∀ {ι : Type} (a : α) (Typed : VertexMemory → Prop) (modulus capacity live : ℕ),
      let Inv (s : ℕ × VertexMemory) := s.1 < modulus ∧ Typed s.2
      ∀ (hlive : ∀ s, Inv s → (ContributionStack.encState s).length ≤ live)
      (hforward : ∀ (i : Invocation m K) s, i.base.ValidGroup → (base).kind i.request = none →
        Inv s → Inv ((base).leaf (((i.request, i.waiting.map fun q => (q, none)), s), a)).2)
      (hoperandInv : ∀ (i : Parameters m K) s, i.forward.base.ValidGroup → Inv s →
        Inv (readOperand ((i, s), a)).2),
      c * ((init a).rowBudget + 1) ≤ capacity →
      let X := (meaning.2 a Inv capacity live hlive hforward hoperandInv).val
      ∀ (keep : Context m → ℕ → ℕ → ℕ → Bool) (exposed : Context m → ℕ × Node K → Bool)
        (roof word W : ℕ),
      let resolve (scope : Context m) (x : ℕ) := scope.query.bind fun row =>
        TerminalFrame.resolveKept m p.walk K N row.budget (keep scope x)
          row.producingGroup row.ordinal
      let keptRead := scopedKeptOrdinal p.walk K N keep
      let accept (root : Context m) := exposedSourceGuard p rounds N root keptRead (exposed root)
      let initialRow (row : RowCallData m) : Context m :=
        ⟨modulus, roof, some (Row.ofCall row)⟩
      let moves := terminalRecursivePairedRowMotion p rounds N depth F a resolve accept
        hN hdepth initialRow
      let raw := terminalContourProc p rounds N m K F.dIn depth hN hdepth
      let input (cmd : ContourCommand K) (waiting : List (nativeTrace).Frame) :=
        ((nativeTrace).par (((.inr (.inr cmd) : TerminalCall (ScoreStack.StackRequest e K K) K),
          waiting), a)).1.contour
      let rootOf (waiting : List (nativeTrace).Frame) := nativeRoot waiting a
      let Admitted (root : Context m) := 0 < (root.query.getD ⟨0, 0, 0⟩).budget ∧
        root.modulus = modulus ∧ root.roof = roof
      2 ≤ modulus → F.dim a ≤ modulus →
      c * (X.W + 1) + 2 * (encNat word).length + 1 ≤ W →
      (∀ (cmd : ContourCommand K) (waiting : List (nativeTrace).Frame)
        (contour selector : (nativeTrace).Frame) (req : TerminalRequest K)
        k owner row (addr : TerminalFrame.OrdinalRequest) (s : ℕ × VertexMemory),
        let root := rootOf waiting
        Admitted root →
        contour.1 = .inr (.inr cmd) → selector.1 = .inr (.inl req) →
        selectionState req = some k →
        TerminalFrame.replay p rounds N root (k.records.map SourceRecord.terminal) = some owner →
        (k.selectionContext owner).query = some row →
        let group := addr.replay row
        let history := (.inl (.inl (.ordinalGroup addr)), none) ::
          nativeWaiting (nativeReplay (selector :: contour :: waiting))
        addr.lag ≤ row.producingGroup → group.validCandidate m p.walk K N = true → Inv s →
        ((native).par ((.inl (.inl (.row .enter)),
          nativeWaiting (nativeReplay (selector :: contour :: waiting))), a)).context = owner →
        ∀ i : Option ℕ, (i.elim True fun i =>
            i < descriptorCandidateCount m p.walk K N (groups group.budget)
              group.producingGroup) →
          X.Legal ((native).par ((keepProbe i, history), a)) →
          X.value ((native).par ((keepProbe i, history), a)) s = (.inl (.inr (.inr
            (i.elim false (keep (k.selectionContext owner) s.1 group.producingGroup)))), s)) →
      (∀ (waiting : List (nativeTrace).Frame) (contour selector : (nativeTrace).Frame) (q : Query K)
        (caller source : (nativeTrace).Frame) (x : ℕ) (mem : VertexMemory) addr row,
        let root := rootOf waiting
        let history := selector :: contour :: waiting
        let site := childOrdinalSite p rounds N depth (some (root, q))
        let scopedKeep := keep (site.elim (fun _ => root) Prod.snd) x
        let selected : Option KeptVisitInput :=
          site.elim (fun _ => none) fun (_, owner) => owner.query
        let group := addr.replay row
        let probeHistory := (.inl (.inl (.ordinalGroup addr)), none) ::
          nativeWaiting (nativeReplay (caller :: source :: history))
        Admitted root → routeCallback q .guard = .guard →
        source.1 = .inl (.inr (.inl q)) → caller.1 = .inl (.inr (.inr .guard)) →
        Inv (x, mem) → selected = some row →
        addr.lag ≤ row.producingGroup → group.validCandidate m p.walk K N = true →
        ((native).par ((.inl (.inl (.row .enter)),
          nativeWaiting (nativeReplay (caller :: source :: history))), a)).context =
            site.elim (fun _ => root) Prod.snd →
        ∀ i : Option ℕ, (i.elim True fun i =>
            i < descriptorCandidateCount m p.walk K N (groups group.budget)
              group.producingGroup) →
          X.Legal ((native).par ((keepProbe i, probeHistory), a)) →
          X.value ((native).par ((keepProbe i, probeHistory), a)) (x, mem) =
            (.inl (.inr (.inr (i.elim false (scopedKeep group.producingGroup)))), (x, mem))) →
      (∀ (waiting : List (nativeTrace).Frame) (contour selector : (nativeTrace).Frame) (q : Query K)
        (source : (nativeTrace).Frame) (w x : ℕ) (mem : VertexMemory),
        let root := rootOf waiting
        let history := selector :: contour :: waiting
        Admitted root → routeCallback q .guard = .exposure →
        source.1 = .inl (.inr (.inl q)) → Inv (x, mem) →
        ∃ (row : KeptVisitInput) (node : Node K) (digits : RetentionInputDigits ι)
          (pos : ℕ → Option ι)
          (replies : OrdinalStack.Request K → (ℕ × ℕ × VertexMemory) →
            OrdinalStack.Reply K × ℕ × ℕ × VertexMemory),
        let state := (x, mem)
        let s := (w, state)
        root.query = some row ∧ guardedSource q = some node ∧
        exposed root (x, node) =
          retainedExposure m p.walk K N row node classify θ bound precision
            (keep root x) digits pos ∧
        (∀ r, replies (.inr (.inl r)) s =
          (TerminalFrame.ordinalRetentionReply m p.walk K N row
            (fun req i live =>
              (i.elim false (keep root x (row.producingGroup - req.lag)), live))
            r s).map (fun answer => .inr (.inl answer)) id) ∧
        replies (.inr (.inr (.inl (.inr none)))) s = (.inr (.inr (.inr zeroDig)), s) ∧
        (∀ i < compatibleCapacity K 1 0, ∀ j ≤ precision,
          replies (.inr (.inr (clampedReadRoute (some i) ⟨0, j⟩ true))) s =
            (.inr (.inr (.inr (digits.firstRankOperand pos i j))), s)) ∧
        (∀ j ≤ precision, replies (.inr (.inr (finalRankRoute false j))) s =
          let digit := digits.finalRankDigits pos K (compatibleCapacity K 1 0) j
          (.inr (.inr (.inr digit)), s)) ∧
        (∀ (caller : (nativeTrace).Frame) addr, caller.1 = .inl (.inr (.inr .exposure)) →
          let group := addr.replay row
          let probeHistory := (.inl (.inl (.ordinalGroup addr)), none) ::
            nativeWaiting (nativeReplay (caller :: source :: history))
          ((native).par ((.inl (.inl (.row .enter)),
            nativeWaiting (nativeReplay (caller :: source :: history))), a)).context = root →
          addr.lag ≤ row.producingGroup → group.validCandidate m p.walk K N = true →
          ∀ i : Option ℕ, (i.elim True fun i =>
              i < descriptorCandidateCount m p.walk K N (groups group.budget)
                group.producingGroup) →
            X.Legal ((native).par ((keepProbe i, probeHistory), a)) →
            X.value ((native).par ((keepProbe i, probeHistory), a)) state =
              (.inl (.inr (.inr (i.elim false (keep root x group.producingGroup)))), state)) ∧
        (∀ (caller : (nativeTrace).Frame) (r : ContributionStack.Route K),
          caller.1 = .inl (.inr (.inr .exposure)) →
          (r = .inl (.inr none) ∨ ∃ i < compatibleCapacity K 1 0,
            ∃ j ≤ precision, r = clampedReadRoute (some i) ⟨0, j⟩ true) ∨
            (∃ j ≤ precision, r = finalRankRoute false j) →
          let probeHistory := nativeWaiting (nativeReplay (caller :: source :: history))
          let answer := X.value ((native).par ((r, probeHistory), a)) state
          ((native).par ((.inl (.inl (.row .enter)), probeHistory), a)).context = root →
          X.Legal ((native).par ((r, probeHistory), a)) →
          answer.2 = state ∧ replies (.inr (.inr r)) s = (.inr (.inr answer.1), s))) →
      ∀ (n : ℕ) (cmd : ContourCommand K) (waiting : List (nativeTrace).Frame)
        (cursor : ℕ) (memory : VertexMemory) (out : Option (ℕ ⊕ TerminalState K) × ℕ)
        (budget : ℕ),
      let root := rootOf waiting
      let entry : TerminalCall (ScoreStack.StackRequest e K K) K := .inr (.inr cmd)
      Inv (cursor, memory) →
      raw.RunsTo (input cmd waiting)
        (terminalGraphReply p rounds N F a resolve (accept root) moves root)
        (raw.start (input cmd waiting), none) cursor out →
      ((nativeTrace).encFrame (entry, none)).length ≤ W → budget ≤ W →
      0 < n → (root.query.getD ⟨0, 0, 0⟩).budget = n → root.modulus = modulus →
      root.roof = roof →
      2 * (encTerminalCall (ScoreStack.encRequest e K K) K entry).length + coeff * n ≤ budget →
      Calls (nativeTrace).body (nativeTrace).encFrame (encMotionState encVertexMemory) a W
        waiting (((entry, none), none), word, cursor, memory) budget
        (.inr out.1, word, out.2, memory) (fun _ => True) := by
  intro meaning
  obtain ⟨c, coeff, run⟩ := nativeScored_contour_graph_calls e F m K N b ηBits rounds p widths hw
    hwidth init hinit depth hN hdepth henv hgroup hkind read hread (hoperand := hoperand) rate
    tally start startSpace numericCap numericCapSpace place placeSpace forward classify θ bound
    precision hθ
  refine ⟨c, coeff, ?_⟩
  intro ι a Typed modulus capacity live Inv hlive hforward hoperandInv hcapacity X keep exposed
    roof word W resolve keptRead accept initialRow moves raw input rootOf Admitted two dim hW
  have bounded : moves.CursorBelow modulus :=
    terminalRecursivePairedRowMotion_cursorBelow p rounds N resolve F a depth hN hdepth
      initialRow accept dim fun _ => replayRoot_modulus_le rounds depth two le_rfl
  refine run a Inv capacity live hlive hforward hoperandInv hcapacity keep exposed modulus roof
    word W hW ?_ ?_ ?_
  · rintro root ⟨-, field, -⟩ req x mem ⟨hx, typed⟩
    exact ⟨terminalGraphReply_cursor_lt p rounds N root resolve (accept root) F a bounded
      field.le dim req hx, typed⟩
  · rintro root ⟨-, field, -⟩ q x mem ⟨hx, typed⟩
    have bounded' : moves.CursorBelow root.modulus := by
      rw [field]
      exact bounded
    have dim' := dim.trans_eq field.symm
    have hx' := hx.trans_eq field.symm
    exact ⟨⟨(SourceTour.transitionReply_cursor_lt p rounds N root F a bounded' dim' q
      hx').trans_eq field, typed⟩, (SourceTour.transitionReply_guardSteps_cursor_lt p rounds N
        root F a bounded' dim' (accept root) q hx').trans_eq field, typed⟩
  · rintro root - request tag x mem ⟨hx, typed⟩
    exact ⟨SourceTour.pairedReply_cursor_lt p rounds N bounded _ tag hx, typed⟩

variable (walk ζBits margin scale : ℕ) (limit : α → ℕ)
  (hlimit : ComputableInSpace limit ea encNat fun a => Nat.log2 (ea a).length)
  (hlimitSize : limit ≼ fun a => Nat.log2 (ea a).length)
  (readValue : (Parameters m K × ℕ × VertexMemory) × α → Dig × ℕ × VertexMemory)
  (hvalue : ComputableInSpace readValue (encPair (encOperandRegisters m K) ea)
    (encPair encDig ContributionStack.encState)
    fun x => (encOperandRegisters m K x.1).length + Nat.log2 (ea x.2).length)

local notation "nativeOps" =>
  systemWithNativeOperands (base) F p.walk N rate walk ζBits margin scale b ηBits limit hlimit
    hlimitSize readValue hvalue

local notation "opsShared" =>
  OrdinalStack.sharedSystem m p.walk K N start startSpace nativeOps Parameters.context
    (Parameters.context_inSpace m K)

local notation "opsScored" =>
  withScoredOrdinalEvaluator encVertexMemory e F tally opsShared
    (Parameters.context ∘ Prod.snd)
    (sharedOrdinalContext_space Parameters.context (Parameters.context_inSpace m K))
    numericCap numericCapSpace place placeSpace forward p rounds N depth hN hdepth classify θ
    bound precision

local notation "opsTrace" => ProcSystem.withRequestTrace opsScored

local notation "opsScore" =>
  ScoreStack.system tally (RowOutputStack.system (e := e) opsShared numericCap numericCapSpace)
    p.walk N classify θ bound precision ((Parameters.context ∘ Prod.snd) ∘ Prod.snd) place
    nativeRowSpace placeSpace

local notation "opsRoot" =>
  scoredTerminalRoot encVertexMemory e F opsScore
    (((Parameters.context ∘ Prod.snd) ∘ Prod.snd) ∘ Prod.fst ∘ Prod.snd)
    (scoredRowRoot_space (encTallyParams := encTallyParams) (K := K)
      ((Parameters.context ∘ Prod.snd) ∘ Prod.snd) nativeRowSpace)
    forward p rounds N depth hN hdepth classify θ bound precision

local notation "opsReplay" =>
  scoredTerminalOrdinalWaiting encVertexMemory e F tally opsShared
    (Parameters.context ∘ Prod.snd)
    (sharedOrdinalContext_space Parameters.context (Parameters.context_inSpace m K))
    numericCap numericCapSpace place placeSpace forward p rounds N depth hN hdepth classify θ
    bound precision

local notation "opsWaiting" =>
  OrdinalStack.sharedWaiting m p.walk K N start startSpace nativeOps Parameters.context
    (Parameters.context_inSpace m K)

/-- **Positive-clock contours run on the scored stack over the native arithmetic stack**
`systemWithNativeOperands (ForwardTerminal.system …)`, with the cursor in the field. This is
`nativeScored_contour_graph_calls_of_field` transported along `systemWithNativeOperands_eq_system`:
the native stack's operand reader keeps `Inv` once its supplied digit reader `readValue` does,
and the meaning `X` of the native stack, which exists for every admissible capacity, has the
invariant `Inv` and the width `max (capacity + 1) live`. The premises left are the invariant's
contracts for the forward and digit readers, the field and workspace bounds, and the value
contracts of `nativeScored_contour_graph_calls` for `X`. -/
theorem nativeOperands_contour_graph_calls (hθ : 0 ≤ θ) :
    ∃ c coeff : ℕ, ∀ {ι : Type} (a : α) (Typed : VertexMemory → Prop) (modulus capacity live : ℕ),
      let Inv (s : ℕ × VertexMemory) := s.1 < modulus ∧ Typed s.2
      (∀ s, Inv s → (ContributionStack.encState s).length ≤ live) →
      (∀ (i : Invocation m K) s, i.base.ValidGroup → (base).kind i.request = none →
        Inv s → Inv ((base).leaf (((i.request, i.waiting.map fun q => (q, none)), s), a)).2) →
      (∀ (i : Parameters m K) s, i.forward.base.ValidGroup → Inv s →
        Inv (readValue ((i, s), a)).2) →
      c * ((init a).rowBudget + 1) ≤ capacity →
      ∃ X : (nativeOps).Meaning a, X.Inv = Inv ∧ X.W = max (capacity + 1) live ∧
      ∀ (keep : Context m → ℕ → ℕ → ℕ → Bool) (exposed : Context m → ℕ × Node K → Bool)
        (roof word W : ℕ),
      let resolve (scope : Context m) (x : ℕ) := scope.query.bind fun row =>
        TerminalFrame.resolveKept m p.walk K N row.budget (keep scope x)
          row.producingGroup row.ordinal
      let keptRead := scopedKeptOrdinal p.walk K N keep
      let accept (root : Context m) := exposedSourceGuard p rounds N root keptRead (exposed root)
      let initialRow (row : RowCallData m) : Context m :=
        ⟨modulus, roof, some (Row.ofCall row)⟩
      let moves := terminalRecursivePairedRowMotion p rounds N depth F a resolve accept
        hN hdepth initialRow
      let raw := terminalContourProc p rounds N m K F.dIn depth hN hdepth
      let input (cmd : ContourCommand K) (waiting : List (opsTrace).Frame) :=
        ((opsTrace).par (((.inr (.inr cmd) : TerminalCall (ScoreStack.StackRequest e K K) K),
          waiting), a)).1.contour
      let rootOf (waiting : List (opsTrace).Frame) := opsRoot waiting a
      let Admitted (root : Context m) := 0 < (root.query.getD ⟨0, 0, 0⟩).budget ∧
        root.modulus = modulus ∧ root.roof = roof
      2 ≤ modulus → F.dim a ≤ modulus →
      c * (X.W + 1) + 2 * (encNat word).length + 1 ≤ W →
      (∀ (cmd : ContourCommand K) (waiting : List (opsTrace).Frame)
        (contour selector : (opsTrace).Frame) (req : TerminalRequest K)
        k owner row (addr : TerminalFrame.OrdinalRequest) (s : ℕ × VertexMemory),
        let root := rootOf waiting
        Admitted root →
        contour.1 = .inr (.inr cmd) → selector.1 = .inr (.inl req) →
        selectionState req = some k →
        TerminalFrame.replay p rounds N root (k.records.map SourceRecord.terminal) = some owner →
        (k.selectionContext owner).query = some row →
        let group := addr.replay row
        let history := (.inl (.inl (.ordinalGroup addr)), none) ::
          opsWaiting (opsReplay (selector :: contour :: waiting))
        addr.lag ≤ row.producingGroup → group.validCandidate m p.walk K N = true → Inv s →
        ((nativeOps).par ((.inl (.inl (.row .enter)),
          opsWaiting (opsReplay (selector :: contour :: waiting))), a)).context = owner →
        ∀ i : Option ℕ, (i.elim True fun i =>
            i < descriptorCandidateCount m p.walk K N (groups group.budget)
              group.producingGroup) →
          X.Legal ((nativeOps).par ((keepProbe i, history), a)) →
          X.value ((nativeOps).par ((keepProbe i, history), a)) s = (.inl (.inr (.inr
            (i.elim false (keep (k.selectionContext owner) s.1 group.producingGroup)))), s)) →
      (∀ (waiting : List (opsTrace).Frame) (contour selector : (opsTrace).Frame) (q : Query K)
        (caller source : (opsTrace).Frame) (x : ℕ) (mem : VertexMemory) addr row,
        let root := rootOf waiting
        let history := selector :: contour :: waiting
        let site := childOrdinalSite p rounds N depth (some (root, q))
        let scopedKeep := keep (site.elim (fun _ => root) Prod.snd) x
        let selected : Option KeptVisitInput :=
          site.elim (fun _ => none) fun (_, owner) => owner.query
        let group := addr.replay row
        let probeHistory := (.inl (.inl (.ordinalGroup addr)), none) ::
          opsWaiting (opsReplay (caller :: source :: history))
        Admitted root → routeCallback q .guard = .guard →
        source.1 = .inl (.inr (.inl q)) → caller.1 = .inl (.inr (.inr .guard)) →
        Inv (x, mem) → selected = some row →
        addr.lag ≤ row.producingGroup → group.validCandidate m p.walk K N = true →
        ((nativeOps).par ((.inl (.inl (.row .enter)),
          opsWaiting (opsReplay (caller :: source :: history))), a)).context =
            site.elim (fun _ => root) Prod.snd →
        ∀ i : Option ℕ, (i.elim True fun i =>
            i < descriptorCandidateCount m p.walk K N (groups group.budget)
              group.producingGroup) →
          X.Legal ((nativeOps).par ((keepProbe i, probeHistory), a)) →
          X.value ((nativeOps).par ((keepProbe i, probeHistory), a)) (x, mem) =
            (.inl (.inr (.inr (i.elim false (scopedKeep group.producingGroup)))), (x, mem))) →
      (∀ (waiting : List (opsTrace).Frame) (contour selector : (opsTrace).Frame) (q : Query K)
        (source : (opsTrace).Frame) (w x : ℕ) (mem : VertexMemory),
        let root := rootOf waiting
        let history := selector :: contour :: waiting
        Admitted root → routeCallback q .guard = .exposure →
        source.1 = .inl (.inr (.inl q)) → Inv (x, mem) →
        ∃ (row : KeptVisitInput) (node : Node K) (digits : RetentionInputDigits ι)
          (pos : ℕ → Option ι)
          (replies : OrdinalStack.Request K → (ℕ × ℕ × VertexMemory) →
            OrdinalStack.Reply K × ℕ × ℕ × VertexMemory),
        let state := (x, mem)
        let s := (w, state)
        root.query = some row ∧ guardedSource q = some node ∧
        exposed root (x, node) =
          retainedExposure m p.walk K N row node classify θ bound precision
            (keep root x) digits pos ∧
        (∀ r, replies (.inr (.inl r)) s =
          (TerminalFrame.ordinalRetentionReply m p.walk K N row
            (fun req i live =>
              (i.elim false (keep root x (row.producingGroup - req.lag)), live))
            r s).map (fun answer => .inr (.inl answer)) id) ∧
        replies (.inr (.inr (.inl (.inr none)))) s = (.inr (.inr (.inr zeroDig)), s) ∧
        (∀ i < compatibleCapacity K 1 0, ∀ j ≤ precision,
          replies (.inr (.inr (clampedReadRoute (some i) ⟨0, j⟩ true))) s =
            (.inr (.inr (.inr (digits.firstRankOperand pos i j))), s)) ∧
        (∀ j ≤ precision, replies (.inr (.inr (finalRankRoute false j))) s =
          let digit := digits.finalRankDigits pos K (compatibleCapacity K 1 0) j
          (.inr (.inr (.inr digit)), s)) ∧
        (∀ (caller : (opsTrace).Frame) addr, caller.1 = .inl (.inr (.inr .exposure)) →
          let group := addr.replay row
          let probeHistory := (.inl (.inl (.ordinalGroup addr)), none) ::
            opsWaiting (opsReplay (caller :: source :: history))
          ((nativeOps).par ((.inl (.inl (.row .enter)),
            opsWaiting (opsReplay (caller :: source :: history))), a)).context = root →
          addr.lag ≤ row.producingGroup → group.validCandidate m p.walk K N = true →
          ∀ i : Option ℕ, (i.elim True fun i =>
              i < descriptorCandidateCount m p.walk K N (groups group.budget)
                group.producingGroup) →
            X.Legal ((nativeOps).par ((keepProbe i, probeHistory), a)) →
            X.value ((nativeOps).par ((keepProbe i, probeHistory), a)) state =
              (.inl (.inr (.inr (i.elim false (keep root x group.producingGroup)))), state)) ∧
        (∀ (caller : (opsTrace).Frame) (r : ContributionStack.Route K),
          caller.1 = .inl (.inr (.inr .exposure)) →
          (r = .inl (.inr none) ∨ ∃ i < compatibleCapacity K 1 0,
            ∃ j ≤ precision, r = clampedReadRoute (some i) ⟨0, j⟩ true) ∨
            (∃ j ≤ precision, r = finalRankRoute false j) →
          let probeHistory := opsWaiting (opsReplay (caller :: source :: history))
          let answer := X.value ((nativeOps).par ((r, probeHistory), a)) state
          ((nativeOps).par ((.inl (.inl (.row .enter)), probeHistory), a)).context = root →
          X.Legal ((nativeOps).par ((r, probeHistory), a)) →
          answer.2 = state ∧ replies (.inr (.inr r)) s = (.inr (.inr answer.1), s))) →
      ∀ (n : ℕ) (cmd : ContourCommand K) (waiting : List (opsTrace).Frame)
        (cursor : ℕ) (memory : VertexMemory) (out : Option (ℕ ⊕ TerminalState K) × ℕ)
        (budget : ℕ),
      let root := rootOf waiting
      let entry : TerminalCall (ScoreStack.StackRequest e K K) K := .inr (.inr cmd)
      Inv (cursor, memory) →
      raw.RunsTo (input cmd waiting)
        (terminalGraphReply p rounds N F a resolve (accept root) moves root)
        (raw.start (input cmd waiting), none) cursor out →
      ((opsTrace).encFrame (entry, none)).length ≤ W → budget ≤ W →
      0 < n → (root.query.getD ⟨0, 0, 0⟩).budget = n → root.modulus = modulus →
      root.roof = roof →
      2 * (encTerminalCall (ScoreStack.encRequest e K K) K entry).length + coeff * n ≤ budget →
      Calls (opsTrace).body (opsTrace).encFrame (encMotionState encVertexMemory) a W
        waiting (((entry, none), none), word, cursor, memory) budget
        (.inr out.1, word, out.2, memory) (fun _ => True) := by
  obtain ⟨reader, hreader, nativeEq, readerInv⟩ := systemWithNativeOperands_eq_system (base) F
    p.walk N rate walk ζBits margin scale b ηBits limit hlimit hlimitSize readValue hvalue
  obtain ⟨c, coeff, run⟩ := nativeScored_contour_graph_calls_of_field e F m K N b ηBits rounds p
    widths hw hwidth init hinit depth hN hdepth henv hgroup hkind read hread (hoperand := hreader)
    rate tally start startSpace numericCap numericCapSpace place placeSpace forward classify θ
    bound precision hθ
  refine ⟨c, coeff, ?_⟩
  intro ι a Typed modulus capacity live Inv hlive hforward hvalueInv hcapacity
  have hoperandInv := readerInv a Inv hvalueInv
  let meaning := ContributionStack.systemMeaning F m p.walk K N b ηBits rounds p widths hw hwidth
    init hinit depth hN hdepth henv hgroup hkind read hread (hoperand := hreader) rate
  obtain ⟨-, -, invEq, widthEq, -⟩ :=
    (meaning.2 a Inv capacity live hlive hforward hoperandInv).property
  rw [nativeEq]
  exact ⟨_, invEq, widthEq, run a Typed modulus capacity live hlive hforward hoperandInv hcapacity⟩

end ActiveTrail

end Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal.SourceTour.GuardedMotion.Stack
