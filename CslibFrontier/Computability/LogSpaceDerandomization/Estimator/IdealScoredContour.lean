/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.IdealReader
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.NativeScoredContour
-- The exposure's source is read off the callback tag, whose chooser `routeCallback` hides.
import all CslibFrontier.Computability.LogSpaceDerandomization.Estimator.SourceMotionStack
-- The field contains the vertex set by the private `idealSetup` of the reads.
import all CslibFrontier.Computability.LogSpaceDerandomization.Estimator.IdealReader

/-!
# Contour runs of the scored stack over the ideal row machine

`ActiveTrail.nativeOperands_contour_graph_calls` runs a contour of the scored stack over the
native arithmetic stack, given value contracts for the stack's meaning `X` at the contour's
selector scans, child guards and exposure checks. This file discharges these contracts for the
retention bits `encodedKeep` of the reads built budget by budget (`idealReads`) and the exposure
test on the reads' streams `encodedStreams` and positions `encodedPos`, from the answers of the row
machine that `exposureReplies_ideal` describes.

The contracts are discharged at rows of the canonical form `Row.ofCall ⟨.ofTask τ, M, ofEnv σ,
port⟩`, under the machine's hypotheses of `exposureReplies_ideal` at those rows: the rates, the row
ceiling and exponent bound, the typed catalytic memory (part of the shared invariant here), and
the lower-budget descriptor visits and operand digits. The exposure test is applied at every
admitted root that reaches an outer source, whatever the kind of its task; nothing restricts it
to correction rows, and none of the lemmas used needs that restriction.

## Main results

* `PairedTimeLayerFamily.idealScored_contour_graph_calls`: positive-clock contours run on the
  scored stack over the native arithmetic stack, with the reads' retention bits, when the scoped
  contexts that the contour replays are canonical rows at which the machine's hypotheses hold
  and the exposure test is the reads' test there.
-/

public section

namespace Cslib.Complexity.PairedTimeLayerFamily

open Matrix Cslib.Probability Matrix.HierarchyParams Matrix.HierarchyParams.H4RankEnvironment
  Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal Matrix.FourthRootHierarchyParams
  Cslib.SignedDigitStream Cslib.StreamArithmetic NormalizedMoments Cslib.RowCompression
  SourceTour SourceTour.GuardedMotion.Stack SourceTour.GuardedMotion.Stack.ActiveTrail
  ContributionStack Turing.MultiTapeTM Cslib.Catalytic Cslib.Encoding

variable {α TPar : Type} {enc : α ↪ List Bool} {encTallyParams : TPar ↪ List Bool}
  (F : PairedTimeLayerFamily enc) {q : ReaderParams} {s : StartParams}
  (e : NumExpr RowOutputInput) (p : EstimatorParams) (rounds : ℕ) (widths : α → VertexWidths)
  (hw : ComputableInSpace widths enc encVertexWidths fun a => Nat.log2 (enc a).length)
  (hwidth : (fun a => (widths a).size) ≼ fun a => Nat.log2 (enc a).length)
  (init : α → Context concreteParams.m)
  (hinit : ComputableInSpace init enc encContext fun a => Nat.log2 (enc a).length)
  (depth : ℕ) (hN : 0 < q.N) (hdepth : 20 + 8 * rounds ≤ depth)
  (henv : ∀ a, (init a).ValidEnvironment) (hgroup : ∀ a, (init a).ValidGroup)
  (hkind : ∀ a, ∀ r ∈ (init a).row, r.task.kind.depth rounds ≤ depth)
  (lookup : (Invocation concreteParams.m concreteParams.K × ℕ × VertexMemory) × α →
    Reply concreteParams.K × ℕ × VertexMemory)
  (hlookup : ComputableInSpace lookup
    (encPair (encReadRegisters concreteParams.m concreteParams.K) enc)
    (encPair (encReply concreteParams.K) ContributionStack.encState)
    fun x => (encReadRegisters concreteParams.m concreteParams.K x.1).length +
      Nat.log2 (enc x.2).length)
  (rate : ℕ)
  (tally : ProcSystem enc encTallyParams (ScoreStack.encTourCall concreteParams.K)
    (ScoreStack.encTourReply concreteParams.K) (encMotionState encVertexMemory))
  (start : α → Bool ⊕ TerminalFrame × Context concreteParams.m)
  (startSpace : ComputableInSpace start enc (encChildOrdinalCheck concreteParams.m)
    fun a => (enc a).length.log2)
  (numericCap : α → ℕ)
  (numericCapSpace : ComputableInSpace numericCap enc encUnary fun a => (enc a).length.log2)
  (place : TPar → ℕ) (placeSpace : ComputableInSpace place encTallyParams encNat
    fun t => (encTallyParams t).length)
  (forward : ProductRowProc (ScoreStack.encRequest e concreteParams.K concreteParams.K)
    (ScoreStack.encReply concreteParams.K concreteParams.K) concreteParams.m concreteParams.K)
  (classify : RowAccessClass) (θ : ℝ) (bound : ℕ) {limit : α → ℕ}
  (hlimit : ComputableInSpace limit enc encNat fun a => Nat.log2 (enc a).length)
  (hlimitSize : limit ≼ fun a => Nat.log2 (enc a).length)
  {readValue : (Parameters concreteParams.m concreteParams.K × ℕ × VertexMemory) × α →
    Dig × ℕ × VertexMemory}
  (hvalue : ComputableInSpace readValue
    (encPair (encOperandRegisters concreteParams.m concreteParams.K) enc)
    (encPair encDig ContributionStack.encState)
    fun x => (encOperandRegisters concreteParams.m concreteParams.K x.1).length +
      Nat.log2 (enc x.2).length)

local notation "idealBase" =>
  ForwardTerminal.system concreteParams.m p.walk concreteParams.K q.N (q.c + 4 + q.margin)
    s.ηBits rounds p enc F widths hw hwidth init hinit depth hN hdepth henv hgroup hkind lookup
    hlookup

local notation "idealOps" =>
  ContributionStack.systemWithNativeOperands (idealBase) F p.walk q.N rate p.walk s.ζBits
    q.margin q.c (q.c + 4 + q.margin) s.ηBits limit hlimit hlimitSize readValue hvalue

local notation "idealShared" =>
  OrdinalStack.sharedSystem concreteParams.m p.walk
    concreteParams.K q.N start startSpace idealOps ContributionStack.Parameters.context
    (ContributionStack.Parameters.context_inSpace concreteParams.m concreteParams.K)

local notation "idealScored" =>
  withScoredOrdinalEvaluator encVertexMemory e F tally idealShared
    (ContributionStack.Parameters.context ∘ Prod.snd)
    (sharedOrdinalContext_space ContributionStack.Parameters.context
      (ContributionStack.Parameters.context_inSpace concreteParams.m concreteParams.K))
    numericCap numericCapSpace place placeSpace forward p rounds q.N depth hN hdepth classify θ
    bound q.precision

local notation "idealTrace" => ProcSystem.withRequestTrace idealScored

local notation "idealRowSpace" =>
  rowOrdinalContext_space e (ContributionStack.Parameters.context ∘ Prod.snd)
    (sharedOrdinalContext_space ContributionStack.Parameters.context
      (ContributionStack.Parameters.context_inSpace concreteParams.m concreteParams.K))

local notation "idealScore" =>
  ScoreStack.system tally
    (RowOutputStack.system (e := e) idealShared numericCap numericCapSpace)
    p.walk q.N classify θ bound q.precision
    ((ContributionStack.Parameters.context ∘ Prod.snd) ∘ Prod.snd) place idealRowSpace placeSpace

local notation "idealRoot" =>
  scoredTerminalRoot encVertexMemory e F idealScore
    (((ContributionStack.Parameters.context ∘ Prod.snd) ∘ Prod.snd) ∘ Prod.fst ∘ Prod.snd)
    (scoredRowRoot_space (encTallyParams := encTallyParams) (K := concreteParams.K)
      ((ContributionStack.Parameters.context ∘ Prod.snd) ∘ Prod.snd) idealRowSpace)
    forward p rounds q.N depth hN hdepth classify θ bound q.precision

/-- **Positive-clock contours run on the scored stack over the ideal row machine.** This is
`nativeOperands_contour_graph_calls` with the constants `q` of the reads (`N := q.N`, the clamping
exponent `q.c + 4 + q.margin`, the exposure precision `q.precision`), the retention bits `keep`
of the reads `idealReads` (`encodedKeep`), the field `F.modulus s a` with the roof of the
estimator parameters `p = s.toParams (F.logSize a)`, and the shared invariant: the cursor is in
the field and the vertex memory is typed (`VertexMemory.ofState`). The value contracts of the
meaning `X` at the selector scans, the child guards and the exposure checks are discharged with
`exposureReplies_ideal`.

The premises left are:
* the machine's rates (`hrate`, `hbackRate`, `hretentionRate`, `hplace`), as in
  `exposureReplies_ideal`;
* the invariant's contracts for the forward and digit readers and the workspace bound, as in
  `nativeOperands_contour_graph_calls`;
* the exposure test `exposed` is the reads' test `retainedExposure` on `encodedStreams` and
  `encodedPos` at every canonical root context `⟨P, p.roof, some (Row.ofCall ⟨.ofTask τ, M,
  ofEnv σ, port⟩)⟩`;
* every context that the contour replays from an admitted root (the root and the owners of its
  scans) is such a canonical row context, at whose task, budget and environment the machine's
  row hypotheses of `exposureReplies_ideal` hold: the row ceiling, the exponent bound, and the
  lower-budget descriptor visits and operand digits at every cursor.

The last premise is where the canonical form of the rows is assumed rather than proved; it covers
all rows, not only correction rows, since the exposure test runs at every admitted root. -/
theorem idealScored_contour_graph_calls (hq : q.Valid) (hs : s.Valid concreteParams) (hθ : 0 ≤ θ)
    (offset readRate groupRate : ℕ)
    (hrate : readRate + clampedUpdateOverhead concreteParams.m p.walk q.N ≤ groupRate)
    (hbackRate : groupRate ≤ 2 * readRate)
    (hretentionRate : retentionExpressionRate concreteParams.m p.walk q.N (q.c + 4 + q.margin)
      s.ηBits ≤ groupRate)
    (hplace : q.precision + 24 ≤ offset + readRate) :
    ∃ c coeff : ℕ, ∀ (a : α), s.toParams (F.logSize a) = p →
      (init a).modulus = F.modulus s a → (init a).roof = p.roof →
      ∀ {B digitBits : ℕ}, widths a = vertexWidths B digitBits →
      F.modulus s a ≤ 2 ^ digitBits →
      let P := F.modulus s a
      let K := concreteParams.K
      let read := F.idealReads q s a
      let keep := encodedKeep F a q.N P p read s.ζBits s.ηBits q.c q.margin
      let Inv (live : ℕ × VertexMemory) := live.1 < P ∧
        ∃ memory : VertexCatState B digitBits, live.2 = VertexMemory.ofState memory
      ∀ capacity live : ℕ,
      (∀ l, Inv l → (ContributionStack.encState l).length ≤ live) →
      (∀ (i : Invocation concreteParams.m K) l, i.base.ValidGroup →
        (idealBase).kind i.request = none → Inv l →
        Inv ((idealBase).leaf (((i.request, i.waiting.map fun r => (r, none)), l), a)).2) →
      (∀ (i : ContributionStack.Parameters concreteParams.m K) l,
        i.forward.base.ValidGroup → Inv l → Inv (readValue ((i, l), a)).2) →
      c * ((init a).rowBudget + 1) ≤ capacity →
      ∃ X : (idealOps).Meaning a, X.Inv = Inv ∧ X.W = max (capacity + 1) live ∧
      ∀ (exposed : Context concreteParams.m → ℕ × Node K → Bool) (word W : ℕ),
      let resolve (scope : Context concreteParams.m) (x : ℕ) := scope.query.bind fun row =>
        TerminalFrame.resolveKept concreteParams.m p.walk K q.N row.budget (keep scope x)
          row.producingGroup row.ordinal
      let keptRead := scopedKeptOrdinal p.walk K q.N keep
      let accept (root : Context concreteParams.m) :=
        exposedSourceGuard p rounds q.N root keptRead (exposed root)
      let initialRow (row : RowCallData concreteParams.m) : Context concreteParams.m :=
        ⟨P, p.roof, some (Row.ofCall row)⟩
      let moves := terminalRecursivePairedRowMotion p rounds q.N depth F a resolve accept
        hN hdepth initialRow
      let raw := terminalContourProc p rounds q.N concreteParams.m K F.dIn depth hN hdepth
      let input (cmd : ContourCommand K) (waiting : List (idealTrace).Frame) :=
        ((idealTrace).par (((.inr (.inr cmd) : TerminalCall (ScoreStack.StackRequest e K K) K),
          waiting), a)).1.contour
      let rootOf (waiting : List (idealTrace).Frame) := idealRoot waiting a
      let Admitted (root : Context concreteParams.m) :=
        0 < (root.query.getD ⟨0, 0, 0⟩).budget ∧ root.modulus = P ∧ root.roof = p.roof
      let canonical (τ : RowTask P concreteParams) (M : ℕ) (σ : Environment P 3) (port : ℕ) :
          Context concreteParams.m := ⟨P, p.roof, some (Row.ofCall ⟨.ofTask τ, M, ofEnv σ, port⟩)⟩
      c * (X.W + 1) + 2 * (encNat word).length + 1 ≤ W →
      (∀ τ M σ port (x : ZMod P) node, exposed (canonical τ M σ port) (x.val, node) =
        retainedExposure concreteParams.m p.walk K q.N
          (Row.ofCall ⟨.ofTask τ, M, ofEnv σ, port⟩).query node classify θ bound q.precision
          (keep (canonical τ M σ port) x.val)
          (encodedStreams F a q.N p read s.ζBits s.ηBits q.c q.margin τ M σ x)
          (encodedPos F a q.N p s.ζBits s.ηBits q.c q.margin read τ M σ x)) →
      (∀ waiting, Admitted (rootOf waiting) → ∀ frames owner,
        TerminalFrame.replay p rounds q.N (rootOf waiting) frames = some owner →
        ∃ τ M σ port, owner = canonical τ M σ port ∧
          offset + groupRate * (M + 1) ≤ rate * ((init a).rowBudget + 1) ∧
          τ.frame.a ≤ limit a ∧ ∀ x : ZMod P,
          let row (g i : ℕ) : Row concreteParams.m := ⟨.ofTask τ, ofEnv σ, ⟨M, g, i⟩⟩
          let slack g := dyadicSlack (groups M) g
          let DAt g j := Desc.ofNat concreteParams.m q.N (slack g) j
          let count g := descCount concreteParams.m p.walk q.N (slack g)
          let endpoint g j := (DAt g j).encodedEndpoint F a p (.ofTask τ) q.N M (slack g) P
            (ofEnv σ) x.val read.position
          (∀ g < groups M, ∀ j < count g, (DAt g j).kind ≠ .exact →
            ∀ (action : CandidateEndpointAction) (stack : List (idealOps).Frame)
              (live : ℕ × VertexMemory),
              let child := (idealOps).par ((.inl (.inl (.visit (.inr j))), stack), a)
              X.Inv live → live.1 = x.val →
              X.Occurs child → child.forward.context.row = some (row g j) →
              child.forward.action = action →
              (∀ v < P, child.forward.resolveEndpoint (init a) p rounds q.N v = some v) →
              let out := (endpoint g j).elim ((false, 0), live.2)
                (fun z => action.runNative (widths a) z live.2)
              X.value child live = (comparisonReply out.1, live.1, out.2)) ∧
          (∀ g < groups M, ∀ c (signal : Fin 2) j, j < count g →
            (DAt g j).kind ≠ .exact → signal = (DAt g j).kind.signal → (endpoint g j).isSome →
            ∀ t ≤ offset + groupRate * slack g, ∀ u ≤ t + 20,
            ∀ (stack : List (idealOps).Frame) (live : ℕ × VertexMemory),
              let operand := (idealOps).par ((operandRoute t true u, stack), a)
              X.Inv live → live.1 = x.val →
              X.Occurs operand → operand.forward.context.row = some (row g c) →
              operand.call = some ⟨signal, j, t⟩ →
              readValue ((operand, live), a) = ((DAt g j).portDigits F a q.c p (.ofTask τ) q.N M
                (slack g) P (ofEnv σ) x.val read u, live))) →
      ∀ (n : ℕ) (cmd : ContourCommand K) (waiting : List (idealTrace).Frame)
        (cursor : ℕ) (memory : VertexMemory) (out : Option (ℕ ⊕ TerminalState K) × ℕ)
        (budget : ℕ),
      let root := rootOf waiting
      let entry : TerminalCall (ScoreStack.StackRequest e K K) K := .inr (.inr cmd)
      Inv (cursor, memory) →
      raw.RunsTo (input cmd waiting)
        (terminalGraphReply p rounds q.N F a resolve (accept root) moves root)
        (raw.start (input cmd waiting), none) cursor out →
      ((idealTrace).encFrame (entry, none)).length ≤ W → budget ≤ W →
      0 < n → (root.query.getD ⟨0, 0, 0⟩).budget = n → root.modulus = P →
      root.roof = p.roof →
      2 * (encTerminalCall (ScoreStack.encRequest e K K) K entry).length + coeff * n ≤ budget →
      Calls (idealTrace).body (idealTrace).encFrame (encMotionState encVertexMemory) a W
        waiting (((entry, none), none), word, cursor, memory) budget
        (.inr out.1, word, out.2, memory) (fun _ => True) := by
  obtain ⟨c, coeff, run⟩ := nativeOperands_contour_graph_calls e F concreteParams.m
    concreteParams.K q.N (q.c + 4 + q.margin) s.ηBits rounds p widths hw hwidth init hinit depth
    hN hdepth henv hgroup hkind lookup hlookup rate tally start startSpace numericCap
    numericCapSpace place placeSpace forward classify θ bound q.precision p.walk s.ζBits q.margin
    q.c limit hlimit hlimitSize readValue hvalue hθ
  refine ⟨c, coeff, ?_⟩
  intro a hp hmodulus hroof B digitBits hwidths hbits P K read keep Inv capacity live hlive
    hforward hvalueInv hcapacity
  obtain ⟨X, invEq, widthEq, contour⟩ := run (ι := ZMod P) a
    (fun mem => ∃ memory : VertexCatState B digitBits, mem = VertexMemory.ofState memory) P
    capacity live hlive hforward hvalueInv hcapacity
  refine ⟨X, invEq, widthEq, ?_⟩
  intro exposed word W resolve keptRead accept initialRow moves raw input rootOf Admitted
    canonical hW exposedEq rows
  have two : 2 ≤ P := (Fact.out : P.Prime).two_le
  have dim : F.dim a ≤ P := by
    obtain ⟨h0, -⟩ := idealSetup hq hs a
    simpa [HierarchyBase.size, hierarchyBase] using h0
  have typed (x : ZMod P) (l : ℕ × VertexMemory) (h : X.Inv l) (_ : l.1 = x.val) :
      ∃ memory : VertexCatState B digitBits, l.2 = VertexMemory.ofState memory :=
    (invEq ▸ h).2
  -- The retention bits of a canonical row do not depend on its port.
  have keepPort (τ : RowTask P concreteParams) (M : ℕ) (σ : Environment P 3) (port port' : ℕ)
      (x : ZMod P) : keep (canonical τ M σ port') x.val = keep (canonical τ M σ port) x.val := by
    simp only [keep, canonical, Row.ofCall, encodedKeep_ofTask]
  have keepScope (k : State K) (τ : RowTask P concreteParams) (M : ℕ) (σ : Environment P 3)
      (port : ℕ) (x : ZMod P) :
      keep (k.selectionContext (canonical τ M σ port)) x.val =
        keep (canonical τ M σ port) x.val := by
    cases k with
    | start port' =>
      simp only [State.selectionContext, canonical, Context.withOrdinal_ofCall]
      exact keepPort τ M σ port port'.val x
    | entered => rfl
  refine contour keep exposed p.roof word W two dim hW ?_ ?_ ?_
  · intro cmd waiting contour selector req k owner row addr live root admitted contourTag
      selectorTag selected replayed query group history hlag hvalid inv ownerCtx i hi legal
    obtain ⟨τ, M, σ, port, rfl, ceiling, exponent, machine⟩ :=
      rows waiting admitted _ owner replayed
    have xval : (live.1 : ZMod P).val = live.1 := ZMod.val_cast_of_lt inv.1
    obtain ⟨probes, -⟩ := exposureReplies_ideal hq hs a rounds widths hw hwidth init hinit depth
      hN hdepth henv hgroup hkind lookup hlookup rate offset readRate groupRate hlimit hlimitSize
      hvalue hp hmodulus hroof hwidths hbits τ M σ (live.1 : ZMod P) port hrate hbackRate
      hretentionRate ceiling exponent hplace X (typed _) (machine _).1 (machine _).2
      history.tail live (invEq ▸ inv) xval.symm (congrArg Context.row ownerCtx)
    obtain ⟨r, ownerRow, hb, hg⟩ := k.selectionContext_query query
    cases ownerRow
    have same : group = addr.replay (Row.ofCall ⟨.ofTask τ, M, ofEnv σ, port⟩).query :=
      TerminalFrame.OrdinalRequest.replay_congr addr hb hg
    have value := probes addr i (hlag.trans_eq hg) (by rw [same] at hi; exact hi)
      ⟨legal, _, _, rfl⟩
    have scope := keepScope k τ M σ port (live.1 : ZMod P)
    rw [xval] at scope value
    refine value.trans ?_
    rw [scope, same]
    rfl
  · intro waiting contour selector query caller source x mem addr row root history site
      scopedKeep
      selected group probeHistory admitted route sourceTag callerTag inv hsel hlag hvalid ownerCtx
      i hi legal
    have valid := replayRoot_valid rounds depth
      ((idealScored).par ((.inr (.inl .idle), waiting), a)).contour.1
    have hsel' : site.elim (fun _ => none) (fun (_, owner) => owner.query) = some row := hsel
    change X.value _ _ = (.inl (.inr (.inr (i.elim false
      (keep (site.elim (fun _ => root) Prod.snd) x group.producingGroup)))), (x, mem))
    rcases hsite : site with flag | ⟨f, owner⟩
    · rw [hsite] at hsel'
      cases hsel'
    rw [hsite] at hsel' ownerCtx
    obtain ⟨node, -, check⟩ :=
      childOrdinalCheck_of_site p rounds q.N depth valid.1 valid.2.1 valid.2.2 hsite
    obtain ⟨τ, M, σ, port, rfl, ceiling, exponent, machine⟩ :=
      rows waiting admitted _ owner (childOrdinalCheck_scope p rounds q.N root check).2
    cases hsel'
    have xval : (x : ZMod P).val = x := ZMod.val_cast_of_lt inv.1
    obtain ⟨probes, -⟩ := exposureReplies_ideal hq hs a rounds widths hw hwidth init hinit depth
      hN hdepth henv hgroup hkind lookup hlookup rate offset readRate groupRate hlimit hlimitSize
      hvalue hp hmodulus hroof hwidths hbits τ M σ (x : ZMod P) port hrate hbackRate
      hretentionRate ceiling exponent hplace X (typed _) (machine _).1 (machine _).2
      probeHistory.tail (x, mem) (invEq ▸ inv) xval.symm (congrArg Context.row ownerCtx)
    have value := probes addr i hlag hi ⟨legal, _, _, rfl⟩
    rw [xval] at value
    exact value
  · intro waiting contour selector query source w x mem root history admitted route sourceTag inv
    -- The root replays itself; it is canonical.
    obtain ⟨τ, M, σ, port, rootEq, ceiling, exponent, machine⟩ :=
      rows waiting admitted [] root rfl
    obtain ⟨node, hnode⟩ : ∃ node, guardedSource query = some node := by
      cases h : guardedSource query with
      | none => simp [routeCallback, chooseCallback, h] at route
      | some node => exact ⟨node, rfl⟩
    have xval : (x : ZMod P).val = x := ZMod.val_cast_of_lt inv.1
    let cap := compatibleCapacity K 1 0
    let streams := encodedStreams F a q.N p read s.ζBits s.ηBits q.c q.margin τ M σ (x : ZMod P)
    let pos := encodedPos F a q.N p s.ζBits s.ηBits q.c q.margin read τ M σ (x : ZMod P)
    let row := (Row.ofCall ⟨.ofTask τ, M, ofEnv σ, port⟩).query
    have ideal (waiting : List (idealOps).Frame) (ctx : ((idealOps).par
        ((.inl (.inl (.row .enter)), waiting), a)).context = root) :=
      exposureReplies_ideal hq hs a rounds widths hw hwidth init hinit depth hN hdepth henv hgroup
        hkind lookup hlookup rate offset readRate groupRate hlimit hlimitSize hvalue hp hmodulus
        hroof hwidths hbits τ M σ (x : ZMod P) port hrate hbackRate hretentionRate ceiling exponent
        hplace X (typed _) (machine _).1 (machine _).2 waiting (x, mem) (invEq ▸ inv) xval.symm
        (congrArg Context.row (ctx.trans rootEq))
    have keepRoot : keep root x = keep (canonical τ M σ port) (x : ZMod P).val := by
      rw [rootEq, xval]
    refine ⟨row, node, streams, pos, fun req s => match req with
      | .inr (.inl r) => (TerminalFrame.ordinalRetentionReply concreteParams.m p.walk K q.N row
          (fun req i live => (i.elim false (keep root x (row.producingGroup - req.lag)), live))
          r s).map (fun answer => .inr (.inl answer)) id
      | .inr (.inr (.inr (.inr (.inr (.inr ⟨.currentClamp, i⟩), call)))) =>
          (.inr (.inr (.inr (streams.firstRankOperand pos i call.place))), s)
      | .inr (.inr (.inr (.inr (.inl (.finalRank false), call)))) =>
          (.inr (.inr (.inr (streams.finalRankDigits pos K cap call.place))), s)
      | _ => (.inr (.inr (.inr zeroDig)), s), ?_, hnode, ?_, fun _ => rfl, rfl,
      fun _ _ _ _ => rfl, fun _ _ => rfl, ?_, ?_⟩
    · rw [rootEq]
      rfl
    · have h := exposedEq τ M σ port (x : ZMod P) node
      rw [xval] at h
      rw [keepRoot, xval, ← rootEq] at *
      exact h
    · intro caller addr _ group probeHistory ownerCtx hlag _ i hi legal
      obtain ⟨probes, -⟩ := ideal _ ownerCtx
      rw [keepRoot]
      exact probes addr i hlag hi ⟨legal, _, _, rfl⟩
    · intro caller r _ hr probeHistory answer ownerCtx legal
      obtain ⟨-, idle, first, rank⟩ := ideal _ ownerCtx
      rcases hr with (rfl | ⟨i, hi, j, hj, rfl⟩) | ⟨j, hj, rfl⟩
      · have v := idle ⟨legal, _, _, rfl⟩
        simp only [answer, v, true_and]
      · have v := first i hi j hj ⟨legal, _, _, rfl⟩
        simp only [answer, v, true_and]
        rfl
      · have v := rank j hj ⟨legal, _, _, rfl⟩
        simp only [answer, v, true_and]
        rfl

end Cslib.Complexity.PairedTimeLayerFamily
