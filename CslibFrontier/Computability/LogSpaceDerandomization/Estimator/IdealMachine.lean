/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.IdealReader

/-!
# The reads on the scored stack's native arithmetic

`recursiveMotion_left_eq_cappedPositionRead_of_machine` takes the exposure checker's row requests
on waiting frames of the native arithmetic stack (`systemWithNativeOperands`) that replay the
row's entry. This file shows that the frames which the scored stack hands to its arithmetic stack
under an exposure check do so: the native arithmetic stack replays ordinary scope frames
(`systemWithNativeOperands_scopeReplay`), so the scored stack's history, projected to it, replays
the scored stack's root (`nativeShared_guard_owner`).

## Main results

* `ContributionStack.systemWithNativeOperands_scopeReplay`: the native arithmetic stack replays
  ordinary scope frames from the idle row entry, given that its forward stack does.
* `ActiveTrail.nativeShared_guard_owner`: under an exposure or a child guard, the projected
  history of the scored stack over the native arithmetic stack replays the checked owner.
* `PairedTimeLayerFamily.recursiveMotion_left_eq_cappedPositionRead_of_scoredMachine`: at
  correction rows, the recursive motion with the exposure test computed by the row machine
  returns the positions of the reads, when the row machine's replies are read on the history of
  a scored stack whose root is the row.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal.ContributionStack
open Cslib.Complexity Turing.MultiTapeTM Cslib.Catalytic Cslib.StreamArithmetic Cslib.Encoding

variable {α : Type} {encA : α ↪ List Bool} {m K : ℕ}
  (P : ProcSystem encA (encInvocation m K) (encRequest K) (encReply K) encState)

/-- The native arithmetic stack replays ordinary scope frames from its idle row entry, given that
its forward stack does. -/
theorem systemWithNativeOperands_scopeReplay (F : PairedTimeLayerFamily encA)
    (l N rate walk ζBits margin scale b ηBits rounds : ℕ) (p : EstimatorParams)
    (limit : α → ℕ)
    (hlimit : ComputableInSpace limit encA encNat fun a => Nat.log2 (encA a).length)
    (hlimitSize : limit ≼ fun a => Nat.log2 (encA a).length)
    (readValue : (Parameters m K × ℕ × VertexMemory) × α → Dig × ℕ × VertexMemory)
    (hvalue : ComputableInSpace readValue (encPair (encOperandRegisters m K) encA)
      (encPair encDig encState)
      fun x => (encOperandRegisters m K x.1).length + Nat.log2 (encA x.2).length)
    (replay : Context.ScopeReplay p rounds N
      (fun waiting a => (P.par ((.row .enter, waiting), a)).context) (fun r => (r, none))) :
    let sys := systemWithNativeOperands P F l N rate walk ζBits margin scale b ηBits limit hlimit
      hlimitSize readValue hvalue
    Context.ScopeReplay p rounds N
      (fun waiting a => Parameters.context (sys.par ((.inl (.inl (.row .enter)), waiting), a)))
      (fun r => (.inl (.inl r), none)) := by
  obtain ⟨reader, hreader, native, -⟩ := systemWithNativeOperands_eq_system P F l N rate walk
    ζBits margin scale b ηBits limit hlimit hlimitSize readValue hvalue
  intro sys
  rw [show sys = _ from native]
  exact system_scopeReplay P l N rate rounds p reader hreader replay

end Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal.ContributionStack

namespace Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal.SourceTour.GuardedMotion.Stack

namespace ActiveTrail

open Cslib.Complexity Turing.MultiTapeTM Cslib.Catalytic Cslib.StreamArithmetic Cslib.Encoding
  ContributionStack

variable {α TPar : Type} {ea : α ↪ List Bool} {encTallyParams : TPar ↪ List Bool}
  (e : NumExpr RowOutputInput) {m K : ℕ}
  (base : ProcSystem ea (encInvocation m K) (ForwardTerminal.encRequest K)
    (ForwardTerminal.encReply K) ContributionStack.encState)
  (F : PairedTimeLayerFamily ea)
  (tally : ProcSystem ea encTallyParams (ScoreStack.encTourCall K) (ScoreStack.encTourReply K)
    (encMotionState encVertexMemory))
  (init : α → Bool ⊕ TerminalFrame × Context m)
  (initSpace : ComputableInSpace init ea (encChildOrdinalCheck m) fun a => (ea a).length.log2)
  (numericCap : α → ℕ)
  (numericCapSpace : ComputableInSpace numericCap ea encUnary fun a => (ea a).length.log2)
  (place : TPar → ℕ) (placeSpace : ComputableInSpace place encTallyParams encNat
    fun t => (encTallyParams t).length)
  (forward : ProductRowProc (ScoreStack.encRequest e K K) (ScoreStack.encReply K K) m K)
  (p : EstimatorParams) (rounds N depth : ℕ) (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth)
  (classify : RowAccessClass) (θ : ℝ) (b precision : ℕ)
  (l rate walk ζBits margin scale b' ηBits : ℕ) (limit : α → ℕ)
  (hlimit : ComputableInSpace limit ea encNat fun a => Nat.log2 (ea a).length)
  (hlimitSize : limit ≼ fun a => Nat.log2 (ea a).length)
  (readValue : (Parameters m K × ℕ × VertexMemory) × α → Dig × ℕ × VertexMemory)
  (hvalue : ComputableInSpace readValue (encPair (encOperandRegisters m K) ea)
    (encPair encDig ContributionStack.encState)
    fun x => (encOperandRegisters m K x.1).length + Nat.log2 (ea x.2).length)

local notation "native" => systemWithNativeOperands base F l N rate walk ζBits margin scale b' ηBits
  limit hlimit hlimitSize readValue hvalue

local notation "nativeShared" =>
  OrdinalStack.sharedSystem m p.walk K N init initSpace native Parameters.context
    (Parameters.context_inSpace m K)

local notation "nativeTerminal" =>
  withScoredOrdinalEvaluator encVertexMemory e F tally nativeShared
    (Parameters.context ∘ Prod.snd)
    (sharedOrdinalContext_space Parameters.context (Parameters.context_inSpace m K))
    numericCap numericCapSpace place placeSpace forward p rounds N depth hN hdepth classify θ b
    precision

/-- **The scored stack's history replays the checked owner on the native arithmetic stack.** This
is `scoredTerminalShared_guard_owner` with the arithmetic stack `systemWithNativeOperands`, whose
scope replay comes from that of its forward stack. Under an exposure check (`outer`) the owner is
the scored stack's root, under a child guard it is the checked child owner. -/
theorem nativeShared_guard_owner
    (replay : Context.ScopeReplay p rounds N
      (fun waiting a => (base.par ((.row .enter, waiting), a)).context) (fun r => (r, none)))
    (query : Query K) (outer : Bool)
    (caller source : (nativeTerminal).Frame) (waiting : List (nativeTerminal).Frame) (a : α)
    (guardTag : caller.1 = .inl (.inr (.inr (if outer then .exposure else .guard))))
    (sourceTag : source.1 = .inl (.inr (.inl query))) {owner : Context m}
    (checked :
      let root := ((nativeTerminal).par ((.inr (.inl .idle), waiting), a)).contour.1
      if outer then root = owner else
        ∃ node f, guardedSource query = some node ∧
          childOrdinalCheck p rounds N root node = .inr (f, owner)) :
    let lower := scoredTerminalOrdinalWaiting encVertexMemory e F tally nativeShared
      (Parameters.context ∘ Prod.snd)
      (sharedOrdinalContext_space Parameters.context (Parameters.context_inSpace m K))
      numericCap numericCapSpace place placeSpace forward p rounds N depth hN hdepth classify θ b
      precision (caller :: source :: waiting)
    ((native).par ((.inl (.inl (.row .enter)),
      OrdinalStack.sharedWaiting m p.walk K N init initSpace native Parameters.context
        (Parameters.context_inSpace m K) lower), a)).context = owner :=
  scoredTerminalShared_guard_owner e F tally native Parameters.context
    (Parameters.context_inSpace m K) init initSpace numericCap numericCapSpace place placeSpace
    forward p rounds N depth hN hdepth classify θ b precision query outer caller source waiting a
    (systemWithNativeOperands_scopeReplay base F l N rate walk ζBits margin scale b' ηBits rounds p
      limit hlimit hlimitSize readValue hvalue replay) guardTag sourceTag checked

end ActiveTrail

end Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal.SourceTour.GuardedMotion.Stack

namespace Cslib.Complexity.PairedTimeLayerFamily

open Matrix Cslib.Probability Matrix.HierarchyParams Matrix.HierarchyParams.H4RankEnvironment
  Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal Matrix.FourthRootHierarchyParams
  Cslib.SignedDigitStream Cslib.StreamArithmetic NormalizedMoments Cslib.RowCompression

variable {α : Type} {enc : α ↪ List Bool} {F : PairedTimeLayerFamily enc} {q : ReaderParams}
  {s : StartParams}

open Classical SourceTour SourceTour.GuardedMotion.Stack SourceTour.GuardedMotion.Stack.ActiveTrail
  ContributionStack Turing.MultiTapeTM Cslib.Catalytic Cslib.Encoding in
/-- **The machine's recursive motion reads the positions of the reads at correction rows, on the
scored stack.** This is `recursiveMotion_left_eq_cappedPositionRead_of_machine` with the
exposure's row requests read on the history that the scored stack `scored`, built over the
native arithmetic stack, hands to its arithmetic stack under an exposure check: the projected
history `entryWaiting (caller :: source :: history)` below an exposure frame `caller` and a
source frame `source`. The premise that these waiting frames replay the row's entry is no longer
taken: it follows from the scored stack's root on `history` being the row's root context
(`nativeShared_guard_owner`).

The remaining hypotheses concern the machine as in
`recursiveMotion_left_eq_cappedPositionRead_of_machine`. The scored stack's tally, ordinal start,
numeric cap, place and forward product procedure are arbitrary; its classification, threshold,
bound and precision are those of the correction rows' exposure. -/
theorem recursiveMotion_left_eq_cappedPositionRead_of_scoredMachine (hq : q.Valid)
    (hs : s.Valid concreteParams) (a : α) (depth : ℕ) (hN : 0 < q.N)
    (hdepth : 20 + 8 * concreteParams.k ≤ depth)
    (exposed : Context concreteParams.m → ℕ × Node q.K → Bool)
    (rounds : ℕ) (widths : α → VertexWidths)
    (hw : ComputableInSpace widths enc encVertexWidths fun a => Nat.log2 (enc a).length)
    (hwidth : (fun a => (widths a).size) ≼ fun a => Nat.log2 (enc a).length)
    (init : α → Context concreteParams.m)
    (hinit : ComputableInSpace init enc encContext fun a => Nat.log2 (enc a).length)
    (machineDepth : ℕ) (hmachineDepth : 20 + 8 * rounds ≤ machineDepth)
    (henv : ∀ a, (init a).ValidEnvironment) (hgroup : ∀ a, (init a).ValidGroup)
    (hkind : ∀ a, ∀ r ∈ (init a).row, r.task.kind.depth rounds ≤ machineDepth)
    (lookup : (Invocation concreteParams.m concreteParams.K × ℕ × VertexMemory) × α →
      Reply concreteParams.K × ℕ × VertexMemory)
    (hlookup : ComputableInSpace lookup
      (encPair (encReadRegisters concreteParams.m concreteParams.K) enc)
      (encPair (encReply concreteParams.K) encState)
      fun x => (encReadRegisters concreteParams.m concreteParams.K x.1).length +
        Nat.log2 (enc x.2).length)
    (rate offset readRate groupRate : ℕ) {limit : α → ℕ}
    (hlimit : ComputableInSpace limit enc encNat fun a => Nat.log2 (enc a).length)
    (hlimitSize : limit ≼ fun a => Nat.log2 (enc a).length)
    {readValue : (Parameters concreteParams.m concreteParams.K × ℕ × VertexMemory) × α →
      Dig × ℕ × VertexMemory}
    (hvalue : ComputableInSpace readValue
      (encPair (encOperandRegisters concreteParams.m concreteParams.K) enc)
      (encPair encDig encState)
      fun x => (encOperandRegisters concreteParams.m concreteParams.K x.1).length +
        Nat.log2 (enc x.2).length)
    (hmodulus : (init a).modulus = F.modulus s a)
    (hroof : (init a).roof = (s.toParams (F.logSize a)).roof)
    {B digitBits : ℕ} (hwidths : widths a = vertexWidths B digitBits)
    (hbits : F.modulus s a ≤ 2 ^ digitBits)
    (hrate : readRate + clampedUpdateOverhead concreteParams.m (s.toParams (F.logSize a)).walk q.N ≤
      groupRate)
    (hbackRate : groupRate ≤ 2 * readRate)
    (hretentionRate : retentionExpressionRate concreteParams.m (s.toParams (F.logSize a)).walk q.N
      (q.c + 4 + q.margin) s.ηBits ≤ groupRate)
    (hplace : q.precision + 24 ≤ offset + readRate)
    {TPar : Type} {encTallyParams : TPar ↪ List Bool} (e : NumExpr RowOutputInput)
    (tally : ProcSystem enc encTallyParams (ScoreStack.encTourCall concreteParams.K)
      (ScoreStack.encTourReply concreteParams.K) (encMotionState encVertexMemory))
    (start : α → Bool ⊕ TerminalFrame × Context concreteParams.m)
    (startSpace : ComputableInSpace start enc (encChildOrdinalCheck concreteParams.m)
      fun a => Nat.log2 (enc a).length)
    (numericCap : α → ℕ)
    (numericCapSpace : ComputableInSpace numericCap enc encUnary fun a => Nat.log2 (enc a).length)
    (place : TPar → ℕ)
    (placeSpace : ComputableInSpace place encTallyParams encNat
      fun t => (encTallyParams t).length)
    (forward : ProductRowProc (ScoreStack.encRequest e concreteParams.K concreteParams.K)
      (ScoreStack.encReply concreteParams.K concreteParams.K) concreteParams.m concreteParams.K) :
    let P := F.modulus s a
    let p := s.toParams (F.logSize a)
    let read := F.idealReads q s a
    let K := concreteParams.K
    let cap := compatibleCapacity K 1 0
    let keep := encodedKeep F a q.N P p read s.ζBits s.ηBits q.c q.margin
    let resolve := keptSelect p.walk K q.N keep
    let accept (root : Context concreteParams.m) := exposedSourceGuard p concreteParams.k q.N root
      (scopedKeptOrdinal p.walk K q.N keep) (exposed root)
    let motion := terminalRecursivePairedRowMotion p concreteParams.k q.N depth F a resolve accept
      hN hdepth fun row => ⟨P, p.roof, some (Row.ofCall row)⟩
    let root (τ : RowTask P concreteParams) (M : ℕ) (σ : Environment P 3) (port : ℕ) :
        Context concreteParams.m := ⟨P, p.roof, some (Row.ofCall ⟨.ofTask τ, M, ofEnv σ, port⟩)⟩
    let sys := systemWithNativeOperands
      (ForwardTerminal.system concreteParams.m p.walk K q.N (q.c + 4 + q.margin) s.ηBits rounds p
        enc F widths hw hwidth init hinit machineDepth hN hmachineDepth henv hgroup hkind lookup
        hlookup)
      F p.walk q.N rate p.walk s.ζBits q.margin q.c (q.c + 4 + q.margin) s.ηBits limit hlimit
      hlimitSize readValue hvalue
    let shared := OrdinalStack.sharedSystem concreteParams.m p.walk K q.N start startSpace sys
      Parameters.context (Parameters.context_inSpace _ _)
    let sharedSpace :=
      sharedOrdinalContext_space Parameters.context (Parameters.context_inSpace _ _)
    let scored := withScoredOrdinalEvaluator encVertexMemory e F tally shared
      (Parameters.context ∘ Prod.snd) sharedSpace numericCap numericCapSpace place placeSpace
      forward p rounds q.N machineDepth hN hmachineDepth .correction concreteParams.θ
      (q.c + 4 + q.margin) q.precision
    let entryWaiting (history : List scored.Frame) : List sys.Frame :=
      OrdinalStack.sharedWaiting concreteParams.m p.walk K q.N start startSpace sys
        Parameters.context (Parameters.context_inSpace _ _)
        (scoredTerminalOrdinalWaiting encVertexMemory e F tally shared
          (Parameters.context ∘ Prod.snd) sharedSpace numericCap numericCapSpace place placeSpace
          forward p rounds q.N machineDepth hN hmachineDepth .correction concreteParams.θ
          (q.c + 4 + q.margin) q.precision history)
    ∀ (A : sys.Meaning a),
    (∀ τ σ M (port : ℕ) (x : ZMod P) k, τ.kind.isCorrection = true →
      τ.kind.depth concreteParams.k ≤ depth →
      let row (g i : ℕ) : Row concreteParams.m := ⟨.ofTask τ, ofEnv σ, ⟨M, g, i⟩⟩
      let slack g := dyadicSlack (groups M) g
      let DAt g j := Desc.ofNat concreteParams.m q.N (slack g) j
      let count g := descCount concreteParams.m p.walk q.N (slack g)
      let endpoint g j := (DAt g j).encodedEndpoint F a p (.ofTask τ) q.N M (slack g) P
        (ofEnv σ) x.val read.position
      offset + groupRate * (M + 1) ≤ rate * ((init a).rowBudget + 1) ∧ τ.frame.a ≤ limit a ∧
      (∀ live : ℕ × VertexMemory, A.Inv live → live.1 = x.val →
        ∃ memory : VertexCatState B digitBits, live.2 = VertexMemory.ofState memory) ∧
      (∀ g < groups M, ∀ j < count g, (DAt g j).kind ≠ .exact →
        ∀ (action : CandidateEndpointAction) (stack : List sys.Frame) (live : ℕ × VertexMemory),
          let child := sys.par ((.inl (.inl (.visit (.inr j))), stack), a)
          A.Inv live → live.1 = x.val →
          A.Occurs child → child.forward.context.row = some (row g j) →
          child.forward.action = action →
          (∀ v < P, child.forward.resolveEndpoint (init a) p rounds q.N v = some v) →
          let out := (endpoint g j).elim ((false, 0), live.2)
            (fun z => action.runNative (widths a) z live.2)
          A.value child live = (comparisonReply out.1, live.1, out.2)) ∧
      (∀ g < groups M, ∀ c (signal : Fin 2) j, j < count g →
        (DAt g j).kind ≠ .exact → signal = (DAt g j).kind.signal → (endpoint g j).isSome →
        ∀ t ≤ offset + groupRate * slack g, ∀ u ≤ t + 20,
        ∀ (stack : List sys.Frame) (live : ℕ × VertexMemory),
          let operand := sys.par ((operandRoute t true u, stack), a)
          A.Inv live → live.1 = x.val →
          A.Occurs operand → operand.forward.context.row = some (row g c) →
          operand.call = some ⟨signal, j, t⟩ →
          readValue ((operand, live), a) = ((DAt g j).portDigits F a q.c p (.ofTask τ) q.N M
            (slack g) P (ofEnv σ) x.val read u, live)) ∧
      ∃ (ι : Type) (xs : RetentionInputDigits ι) (ps : ℕ → Option ι) (query : Query K)
        (caller source : scored.Frame) (history : List scored.Frame) (live : ℕ × VertexMemory),
        let waiting := entryWaiting (caller :: source :: history)
        exposed (root τ M σ port) (x.val, k) = retainedExposure concreteParams.m p.walk K q.N
          (Row.ofCall ⟨.ofTask τ, M, ofEnv σ, port⟩).query k .correction concreteParams.θ
          (q.c + 4 + q.margin) q.precision (keep (root τ M σ 0) x.val) xs ps ∧
        A.Inv live ∧ live.1 = x.val ∧
        caller.1 = .inl (.inr (.inr .exposure)) ∧ source.1 = .inl (.inr (.inl query)) ∧
        (scored.par ((.inr (.inl .idle), history), a)).contour.1 = root τ M σ port ∧
        (∀ i < cap, ∀ j ≤ q.precision,
          let entry := sys.par ((clampedReadRoute (some i) ⟨0, j⟩ true, waiting), a)
          A.Occurs entry ∧ (A.value entry live).1 = .inr (xs.firstRankOperand ps i j)) ∧
        ∀ j ≤ q.precision,
          let rank := sys.par ((finalRankRoute false j, waiting), a)
          A.Occurs rank ∧ (A.value rank live).1 = .inr (xs.finalRankDigits ps K cap j)) →
    ∀ (τ : RowTask P concreteParams) (M : ℕ) (σ : Environment P 3) (port : Fin q.N)
      (x : ZMod P), τ.kind.isCorrection = true → τ.kind.depth concreteParams.k ≤ depth →
      (motion.left ⟨.ofTask τ, M, ofEnv σ, port.val⟩ x.val).map Prod.snd =
        cappedPositionRead (P := P) F a q.N p s.ζBits s.ηBits q.c q.margin q.precision q.K read
          ⟨.ofTask τ, M, ofEnv σ, port.val⟩ x.val := by
  intro P p read K cap keep resolve accept motion root sys shared sharedSpace scored entryWaiting A
    hmachine
  refine recursiveMotion_left_eq_cappedPositionRead_of_machine hq hs a depth hN hdepth exposed
    rounds widths hw hwidth init hinit machineDepth hmachineDepth henv hgroup hkind lookup hlookup
    rate offset readRate groupRate hlimit hlimitSize hvalue hmodulus hroof hwidths hbits hrate
    hbackRate hretentionRate hplace A ?_
  intro τ σ M port x k hk hd
  obtain ⟨hceiling, hexponent, typedMemory, visits, digits, ι, xs, ps, query, caller, source,
    history, live, hexposed, hInv, hcursor, callerTag, sourceTag, hroot, hfirst, hrank⟩ :=
    hmachine τ σ M port x k hk hd
  refine ⟨hceiling, hexponent, typedMemory, visits, digits, ι, xs, ps, _, live, hexposed, hInv,
    hcursor, ?_, hfirst, hrank⟩
  -- The arithmetic replay of the exposure's waiting frames is the scored stack's root.
  rw [nativeShared_guard_owner e _ F tally start startSpace numericCap numericCapSpace place
    placeSpace forward p rounds q.N machineDepth hN hmachineDepth .correction concreteParams.θ
    (q.c + 4 + q.margin) q.precision p.walk rate p.walk s.ζBits q.margin q.c (q.c + 4 + q.margin)
    s.ηBits limit hlimit hlimitSize readValue hvalue
    (ForwardTerminal.system_scopeReplay F concreteParams.m p.walk K q.N (q.c + 4 + q.margin)
      s.ηBits rounds p widths hw hwidth init hinit machineDepth hN hmachineDepth henv hgroup hkind
      lookup hlookup) query true caller source history a callerTag sourceTag hroot]

end Cslib.Complexity.PairedTimeLayerFamily
