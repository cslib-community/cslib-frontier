/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.CappedPorts
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.RetainedHistory
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.SourceMotionStack
-- Reads `descriptorFinalAddress` and `resolvesOrigin_sourceFits` without rebuilding the importers.
import all CslibFrontier.Computability.LogSpaceDerandomization.Estimator.RetainedHistory
-- Reads the private contour lemmas `terminalGraph_resolvesOrigin_of_reach` and
-- `terminalGraph_reach_of_resolvesOrigin` without rebuilding the 24k-line module's importers.
import all CslibFrontier.Computability.LogSpaceDerandomization.Estimator.SourceMotionStack

/-!
# Capped motion of correction rows

The machine moves along a row port by a terminal contour: it follows the retained descriptor
of the port down to an exact move and back, and accepts the target only when at most `K`
exposed sources reach it. This file shows that at a correction row this realises the capped
port view `PortSystem.capPos` of `CappedPorts`.

At the sink of a target, the contour marks exactly the exposed ports reaching the target, so
their number is `PortSystem.inCount`. The selection at a marked port is recursive, because
correction rows retain no exact descriptor, so the outer exposure guard is checked. A completed
contour reconstructs the forward descent of its port, and the final candidate position of that
port has a descent ending at the same target. Forward reconstruction is deterministic.

## Main results

* `ResolvesOrigin.unique`: forward reconstruction determines its origin and exact move.
* `exists_resolvesOrigin_of_candidatePos`: a present candidate position has a descent.
* `ActiveTrail.mem_terminalGraph_marks_iff`: the marks of a correction contour are its exposed
  ports, and they number `PortSystem.inCount`.
* `ActiveTrail.terminalRecursivePairedRowMotion_left_eq_capPos`: at one budget, the recursive
  motion returns the capped port, if it agrees with the port system below that budget.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal

open Cslib Cslib.Complexity Cslib.Probability Cslib.RowCompression NormalizedMoments
open Turing.MultiTapeTM Matrix.FourthRootHierarchyParams ContributionStack
open Cslib.SignedDigitStream Cslib.StreamArithmetic Finset

variable {m K : ℕ} {α : Type} {enc : α ↪ List Bool} (F : PairedTimeLayerFamily enc) (a : α)
  (p : EstimatorParams) (rounds N : ℕ)
  (left : RowCallData m → ℕ → Option (Fin K × ℕ))
  (select : Context m → ℕ → Option TerminalFrame)

/-- Forward reconstruction is deterministic: the origin, its exact move and the move's
incoming port are determined by the parent and the source. -/
theorem ResolvesOrigin.unique {parent : Context m} {x : ℕ} {o o' : ExactOrigin}
    {u v port u' v' port' : ℕ}
    (h : ResolvesOrigin F a p rounds N left select parent x o u v port)
    (h' : ResolvesOrigin F a p rounds N left select parent x o' u' v' port') :
    o = o' ∧ u = u' ∧ v = v' ∧ port = port' := by
  induction h generalizing o' u' v' port' with
  | @exact parent f x y port hf hm =>
    cases h' with
    | exact hf' hm' =>
      obtain rfl := Option.some.inj (hf.symm.trans hf')
      obtain ⟨h1, rfl⟩ := Prod.mk.inj (hm.symm.trans hm')
      exact ⟨rfl, rfl, rfl, (Option.some.inj h1)⟩
    | child hf' hread _ _ =>
      obtain rfl := Option.some.inj (hf.symm.trans hf')
      have hnone := ExactOrigin.read_eq_none_of_move F a p rounds N parent rfl hm
      rw [hnone] at hread
      cases hread
  | @child parent f call x y token o u v port hf hread hentry _ ih =>
    cases h' with
    | exact hf' hm =>
      obtain rfl := Option.some.inj (hf.symm.trans hf')
      have hnone := ExactOrigin.read_eq_none_of_move F a p rounds N parent rfl hm
      rw [hnone] at hread
      cases hread
    | child hf' hread' hentry' hchild' =>
      obtain rfl := Option.some.inj (hf.symm.trans hf')
      obtain rfl := Option.some.inj (hread.symm.trans hread')
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj (hentry.symm.trans hentry'))
      obtain ⟨rfl, rfl, rfl, rfl⟩ := ih hchild'
      exact ⟨rfl, rfl, rfl, rfl⟩

section CandidateDescent

variable {P N K : ℕ} [Fact P.Prime] [NeZero N] {E : ℕ → Estimates P concreteParams}

open Classical in
/-- A present final candidate position of a row whose retained addresses are recursive
yields the forward descent of its port. The lower moves are any paired lookups that agree
with the port system below the row's budget and whose successes reconstruct their own
descents. -/
theorem exists_resolvesOrigin_of_candidatePos
    (Q : PortSystem (F.hierarchyBase concreteParams a) E N)
    (hP : (F.hierarchyBase concreteParams a).size 0 ≤ P)
    (hbase : ∀ x q, Q.base x q = F.basePort a P x q.val)
    (p : EstimatorParams) (τ : RowTask P concreteParams) (M b : ℕ) (σ : Environment P 3)
    (x w : ZMod P) (port : ℕ) (hcover : ∀ {k}, k < M → Q.CoversRowsAt k)
    (keep : Context concreteParams.m → ℕ → ℕ → ℕ → Bool)
    (left : RowCallData concreteParams.m → ℕ → Option (Fin K × ℕ)) {depth : ℕ∞}
    (hlookup : ∀ j < groups M, Q.PositionReadAgrees M (dyadicSlack (groups M) j) depth
      fun row s => (left row s).map Prod.snd)
    (hroom : ((20 + 8 * concreteParams.k : ℕ) : ℕ∞) ≤ depth)
    (hkind : (τ.kind.depth concreteParams.k : ℕ∞) ≤ depth) :
    let call : RowCallData concreteParams.m := ⟨.ofTask τ, M, ofEnv σ, port⟩
    let owner : Context concreteParams.m := ⟨P, p.roof, some (Row.ofCall call)⟩
    let q := (Row.ofCall call).query
    let select (parent : Context concreteParams.m) (source : ℕ) :=
      parent.query.bind fun r => TerminalFrame.resolveKept concreteParams.m p.walk
        concreteParams.K N r.budget (keep parent source) r.producingGroup r.ordinal
    let X := descriptorCandidateRow Q p τ M hcover σ x (keep owner x.val)
    let n := compatibleCapacity concreteParams.K (groups M)
    (∀ f, TerminalFrame.resolveKept concreteParams.m p.walk concreteParams.K N M
        (keep owner x.val) q.producingGroup port = some f →
      (DescriptorTerminal.kindAt concreteParams.m f.descriptor).isSome = true) →
    (∀ (row : RowCallData concreteParams.m) (s t : ℕ) (j : Fin K), left row s = some (j, t) →
      ∃ o u v incoming, ResolvesOrigin F a p concreteParams.k N left select
        ⟨P, p.roof, some (Row.ofCall row)⟩ s o u v incoming ∧
        TerminalFrame.completionEndpoint p concreteParams.k N
          ⟨P, p.roof, some (Row.ofCall row)⟩ o.stack v = some t) →
    (∀ j < groups M, X.Tests n (fun _ => concreteParams.K)
      (dyadicFloor p.η (groups M)) (clampRange b M) j) →
    X.pos n (groups M) port = some w →
    ∃ o u v incoming, ResolvesOrigin F a p concreteParams.k N left select owner x.val o u v
      incoming ∧ TerminalFrame.completionEndpoint p concreteParams.k N owner o.stack v =
        some w.val := by
  intro call owner q select X n hrecursive hchild htests hpos
  obtain ⟨f, hf, hselected, hvisit⟩ :=
    (retainedLookup_eq_some_iff_descriptor Q hP hbase p τ M b σ x w port hcover
      (keep owner x.val) _ hlookup hroom hkind htests).mp hpos
  let d := f.slack q
  let D := Desc.ofNat concreteParams.m N d f.descriptor
  have hnotExact : D.kind ≠ .exact := fun hexact => by
    have := hrecursive f hselected
    rw [(DescriptorTerminal.kindAt_eq_none_iff concreteParams.m N d f.descriptor).mpr hexact]
      at this
    cases this
  change (if D.kind = .exact then _ else _) at hvisit
  rw [ite_eq_right_iff.mpr (fun h => absurd h hnotExact)] at hvisit
  obtain ⟨lower, token, source, target, hread, -, hentry, hlower, hpop⟩ :=
    f.recursiveVisit_factors p concreteParams.k N (parent := owner) (r := Row.ofCall call) rfl hf
      _ left (fun _ _ => rfl) x.val_lt w.val_lt hnotExact hvisit
  obtain ⟨⟨j, target'⟩, hleft, rfl⟩ := Option.map_eq_some_iff.mp hlower
  obtain ⟨o, u, v, incoming, hdescent, hreturn⟩ := hchild lower.row source target' j hleft
  refine ⟨⟨o.stack ++ [f], o.leaf⟩, u, v, incoming,
    .child (show select owner x.val = some f from hselected) hread hentry hdescent, ?_⟩
  rw [TerminalFrame.completionEndpoint_snoc_of_read p concreteParams.k N owner o.stack hread]
  change (TerminalFrame.completionEndpoint p concreteParams.k N
    ⟨P, p.roof, some (Row.ofCall lower.row)⟩ o.stack v).bind _ = _
  rw [hreturn, Option.bind_some]
  exact hpop

end CandidateDescent

namespace SourceTour.GuardedMotion.Stack.ActiveTrail

section RecursiveDescent

variable {m K : ℕ} (p : EstimatorParams) (rounds N depth : ℕ)
  {α : Type} {ea : α ↪ List Bool} (F : PairedTimeLayerFamily ea) (a : α)
  (keep : Context m → ℕ → ℕ → ℕ → Bool)
  (accept : Context m → ℕ × Node K → Bool)
  (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth) (modulus roof : ℕ)

/-- Select the retained descriptor of the scope's row at a source cursor. -/
abbrev keptSelect (walk capacity N : ℕ) (keep : Context m → ℕ → ℕ → ℕ → Bool)
    (scope : Context m) (y : ℕ) : Option TerminalFrame :=
  scope.query.bind fun row =>
    TerminalFrame.resolveKept m walk capacity N row.budget (keep scope y) row.producingGroup
      row.ordinal

/-- The root replay of a row call never exceeds the call's clock. -/
theorem stackClock_replayRoot_le (row : RowCallData m) :
    TerminalFrame.stackClock p rounds N
      (replayRoot rounds depth (⟨modulus, roof, some (Row.ofCall row)⟩ : Context m)) [] ≤
      row.clock := by
  rw [TerminalFrame.stackClock_nil]
  unfold replayRoot
  split
  · exact le_rfl
  · simp [emptyReplayRoot, Context.query]

/-- **A successful lower move of the recursive motion reconstructs its descent** in the row
context of the call, with retained selections. A rejected replay leaves no row to select
from, so a success implies that the call replays unchanged. -/
theorem terminalRecursivePairedRowMotion_left_resolves (capacity : ℕ) (row : RowCallData m)
    (s t : ℕ) (j : Fin K) :
    let resolve := keptSelect p.walk capacity N keep
    let motion := terminalRecursivePairedRowMotion p rounds N depth F a resolve accept hN hdepth
      fun row => ⟨modulus, roof, some (Row.ofCall row)⟩
    motion.left row s = some (j, t) →
    ∃ o u v incoming, ResolvesOrigin F a p rounds N motion.left resolve
      ⟨modulus, roof, some (Row.ofCall row)⟩ s o u v incoming ∧
      TerminalFrame.completionEndpoint p rounds N ⟨modulus, roof, some (Row.ofCall row)⟩
        o.stack v = some t := by
  intro resolve motion found
  have mapped : (motion.left row s).map Prod.snd = some t := by
    rw [found, Option.map_some]
  have bound := stackClock_replayRoot_le p rounds N depth modulus roof row
  have := terminalRecursivePairedRowMotion_position_resolves p rounds N depth F a resolve accept
      hN hdepth (fun row => ⟨modulus, roof, some (Row.ofCall row)⟩) row bound s t mapped
  obtain ⟨o, u, v, incoming, descent, endpoint⟩ := this
  have selected {c : Context m} {x : ℕ} {o : ExactOrigin} {u v incoming : ℕ}
      (h : ResolvesOrigin F a p rounds N motion.left resolve c x o u v incoming) :
      c.row.isSome = true := by
    have hs : ∃ f, resolve c x = some f := by
      cases h with
      | exact hf => exact ⟨_, hf⟩
      | child hf => exact ⟨_, hf⟩
    obtain ⟨f, hf⟩ := hs
    cases hc : c.row with
    | none =>
      simp only [resolve, keptSelect, Context.query, hc, Option.map_none, Option.bind_none,
        reduceCtorEq] at hf
    | some => rfl
  have replay : replayRoot rounds depth (⟨modulus, roof, some (Row.ofCall row)⟩ : Context m) =
      ⟨modulus, roof, some (Row.ofCall row)⟩ := by
    have h := selected descent
    revert h
    unfold replayRoot
    split
    · intro _
      rfl
    · intro h
      simp [emptyReplayRoot, Context.withOrdinal] at h
  have owner : (replayRoot rounds depth
      (⟨modulus, roof, some (Row.ofCall row)⟩ : Context m)).withOrdinal row.port =
      ⟨modulus, roof, some (Row.ofCall row)⟩ := by
    rw [replay, Context.withOrdinal_ofCall]
  change ResolvesOrigin F a p rounds N motion.left resolve ((replayRoot rounds depth
      (⟨modulus, roof, some (Row.ofCall row)⟩ : Context m)).withOrdinal row.port) s o u v
      incoming at descent
  change TerminalFrame.completionEndpoint p rounds N ((replayRoot rounds depth
      (⟨modulus, roof, some (Row.ofCall row)⟩ : Context m)).withOrdinal row.port) o.stack v =
      some t at endpoint
  rw [owner] at descent endpoint
  exact ⟨o, u, v, incoming, descent, endpoint⟩

end RecursiveDescent

section CorrectionMarks

variable {α : Type} {ea : α ↪ List Bool} {F : PairedTimeLayerFamily ea} {a : α}
  {P N K : ℕ} [Fact P.Prime] [NeZero N] {E : ℕ → Estimates P concreteParams}

/-- A descent at a canonical row call starts at a field cursor in the row's source mask. -/
theorem source_of_resolvesOrigin (hP : (F.hierarchyBase concreteParams a).size 0 ≤ P)
    (p : EstimatorParams) (rounds N : ℕ)
    (left : RowCallData concreteParams.m → ℕ → Option (Fin K × ℕ))
    (select : Context concreteParams.m → ℕ → Option TerminalFrame)
    (τ : RowTask P concreteParams) (M port : ℕ) (σ : Environment P 3) (roof : ℕ)
    {s u v incoming : ℕ} {o : ExactOrigin}
    (h : ResolvesOrigin F a p rounds N left select
      ⟨P, roof, some (Row.ofCall ⟨.ofTask τ, M, ofEnv σ, port⟩)⟩ s o u v incoming) :
    s < P ∧ τ.frame.X (copyBase P concreteParams) σ (s : ZMod P) := by
  have hsize : F.dim a ≤ P := by
    simpa [PairedTimeLayerFamily.hierarchyBase, HierarchyBase.size] using hP
  obtain ⟨range, word, fits⟩ := resolvesOrigin_sourceFits p rounds N left select rfl hsize h
  have cursor : (s : ZMod P).val = s := ZMod.val_natCast_of_lt range
  rw [← cursor] at fits
  exact ⟨range, ((RowFrameData.sourceFits_ofFrame (HP := concreteParams) τ.frame word σ
    (s : ZMod P)).mp fits).1⟩

open Classical in
/-- **The marks of a correction contour are its exposed ports.** Take a canonical row call of
a task other than the first-stage bin task, with retention bits `digitStreamKeep` and lower
moves that agree with the port system below the row's budget and reconstruct their own
descents. Let the outer exposure test be the finite correction test of
`SourceTour.retainedExposure`. Then the starts marked at the sink of a target `y` are the
ports of the row that reach `y` and pass `PortSystem.Exposed` with the same finite
approximations, provided the row's ports are its final candidate positions, cut at the
capacity and at the source mask. -/
theorem mem_terminalGraph_marks_iff
    (Q : PortSystem (F.hierarchyBase concreteParams a) E N)
    (hP : (F.hierarchyBase concreteParams a).size 0 ≤ P)
    (hbase : ∀ x q, Q.base x q = F.basePort a P x q.val)
    (p : EstimatorParams) (read : DescriptorRead concreteParams.m) {ζBits ηBits c margin : ℕ}
    (hc : 3 ≤ c) (hline : lineCap concreteParams ≤ (2 : ℝ) ^ c)
    (hb : 32 * (scaleCount concreteParams + 1) * lineCap concreteParams ≤ 2 ^ (c + 4 + margin))
    (hζ : p.ζ = ((2 : ℝ) ^ ζBits)⁻¹) (hη : p.η = ((2 : ℝ) ^ ηBits)⁻¹)
    (hE : ∀ m, (E m).Shaped) (τ : RowTask P concreteParams)
    (hτ : ¬ (τ.kind = .bin ∧ τ.stage = 0)) (M port : ℕ) (σ : Environment P 3)
    (hcover : ∀ {k}, k < M → Q.CoversRowsAt k)
    (hread : ∀ j < groups M, read.Agrees Q c M (dyadicSlack (groups M) j))
    (motion : PairedRowMotion concreteParams.m K) {depth : ℕ∞}
    (hroom : ((20 + 8 * concreteParams.k : ℕ) : ℕ∞) ≤ depth)
    (hkind : (τ.kind.depth concreteParams.k : ℕ∞) ≤ depth)
    (hlookup : ∀ j < groups M, Q.PositionReadAgrees M (dyadicSlack (groups M) j) depth
      fun row s => (motion.left row s).map Prod.snd)
    (streams : ZMod P → RetentionInputDigits (ZMod P)) (bits precision : ℕ)
    (exposed : ℕ × Node K → Bool)
    (hcapK : compatibleCapacity concreteParams.K 1 0 ≤ K)
    (hcapN : compatibleCapacity concreteParams.K 1 0 ≤ N) :
    let keep := digitStreamKeep Q p read ζBits ηBits c margin
    let resolve := keptSelect p.walk concreteParams.K N keep
    let call : RowCallData concreteParams.m := ⟨.ofTask τ, M, ofEnv σ, port⟩
    let root : Context concreteParams.m := ⟨P, p.roof, some (Row.ofCall call)⟩
    let n := compatibleCapacity concreteParams.K (groups M)
    let cap := compatibleCapacity concreteParams.K 1 0
    let pos (x : ZMod P) :=
      (descriptorCandidateRow Q p τ M hcover σ x (keep root x.val)).pos n (groups M)
    let U : ℝ := 2 ^ (bits + 3)
    let entry (x z : ZMod P) :=
      U * streamPrefix (fun j => ((streams x).entry z 0 j).val) precision
    let rank (x : ZMod P) := U * streamPrefix
      (fun j => ((streams x).finalRankDigits (pos x) concreteParams.K cap j).val) precision
    let accept := exposedSourceGuard p concreteParams.k N root
      (scopedKeptOrdinal p.walk concreteParams.K N keep) exposed
    let g := terminalGraph p concreteParams.k N root resolve accept motion F a
    let clock := TerminalFrame.stackClock p concreteParams.k N root []
    (∀ (row : RowCallData concreteParams.m) (s t : ℕ) (j : Fin K),
      motion.left row s = some (j, t) →
      ∃ o u v incoming, ResolvesOrigin F a p concreteParams.k N motion.left resolve
        ⟨P, p.roof, some (Row.ofCall row)⟩ s o u v incoming ∧
        TerminalFrame.completionEndpoint p concreteParams.k N
          ⟨P, p.roof, some (Row.ofCall row)⟩ o.stack v = some t) →
    (∀ (x : ZMod P) k, exposed (x.val, k) = SourceTour.retainedExposure concreteParams.m
      p.walk concreteParams.K N (Row.ofCall call).query k .correction concreteParams.θ bits
      precision (keep root x.val) (streams x) (pos x)) →
    (∀ x i, Q.pos τ M σ x i =
      if τ.frame.X (copyBase P concreteParams) σ x ∧ i.val < cap then pos x i.val else none) →
    (∀ t s, s ∈ g.marks true (clock + clock + 4) (t, .complete []) ↔
      ∃ (x : ZMod P) (i : Fin cap) (y : ZMod P), t = y.val ∧
        s = (x.val, .select (.start (Fin.castLE hcapK i))) ∧
        Q.pos τ M σ x (Fin.castLE hcapN i) = some y ∧
          PortSystem.Exposed τ σ entry rank x y) ∧
      ∀ y, (g.marks true (clock + clock + 4) (y.val, .complete [])).length =
        Q.inCount τ M σ entry rank y := by
  intro keep resolve call root n cap pos U entry rank accept g clock hchild hexposed hports
  have owner (i : ℕ) : root.withOrdinal i =
      ⟨P, p.roof, some (Row.ofCall ⟨.ofTask τ, M, ofEnv σ, i⟩)⟩ :=
    Context.withOrdinal_ofCall P p.roof call i
  have keepEq (i : ℕ) : keep (root.withOrdinal i) = keep root :=
    digitStreamKeep_withOrdinal Q p read ζBits ηBits c margin root i
  have resolveEq (i x : ℕ) : resolve (root.withOrdinal i) x =
      TerminalFrame.resolveKept concreteParams.m p.walk concreteParams.K N M (keep root x)
        (groups M - 1) i := by
    change keptSelect p.walk concreteParams.K N keep (root.withOrdinal i) x = _
    unfold keptSelect
    rw [keepEq]
    rfl
  have recursive (i x : ℕ) (f : TerminalFrame)
      (h : TerminalFrame.resolveKept concreteParams.m p.walk concreteParams.K N M (keep root x)
        (groups M - 1) i = some f) :
      (DescriptorTerminal.kindAt concreteParams.m f.descriptor).isSome = true :=
    digitStreamKeep_resolveKept_recursive Q p read ζBits ηBits c margin P p.roof τ M port σ
      hcover hτ x (groups M - 1) i h
  -- A present candidate position has a forward descent at its root ordinal.
  have candidate (x : ZMod P) (i : ℕ) (w : ZMod P) (hw : pos x i = some w) :
      ∃ o u v incoming, ResolvesOrigin F a p concreteParams.k N motion.left resolve
        (root.withOrdinal i) x.val o u v incoming ∧
        TerminalFrame.completionEndpoint p concreteParams.k N (root.withOrdinal i) o.stack v =
          some w.val := by
    have keepAt :
        keep ⟨P, p.roof, some (Row.ofCall ⟨.ofTask τ, M, ofEnv σ, i⟩)⟩ = keep root := by
      rw [← owner i]
      exact keepEq i
    have tests := descriptorCandidateRow_digitStreamKeep_tests Q hP hbase p τ P p.roof i σ x
      hcover hc hline hb hζ hη hE read hread
    have found := exists_resolvesOrigin_of_candidatePos F a Q hP hbase p τ M (c + 4 + margin) σ
      x w i hcover keep motion.left hlookup hroom hkind
    dsimp only at tests found
    rw [show digitStreamKeep Q p read ζBits ηBits c margin
      ⟨P, p.roof, some (Row.ofCall ⟨.ofTask τ, M, ofEnv σ, i⟩)⟩ = keep root from keepAt]
      at tests
    rw [keepAt] at found
    rw [owner i]
    exact found (fun f h => recursive i x.val f h) (fun row s t j h => hchild row s t j h)
      tests hw
  have sound := terminalGraph_sound p concreteParams.k N root resolve accept motion F a
  have sinkLegal := terminalLegal_complete_nil p concreteParams.k N root F.dIn (K := K)
  -- The exposure test reads the ordinal that selects the outer descriptor.
  have ordinal (x : ZMod P) (i : ℕ) {f : TerminalFrame} (t : Option (Fin K)) :
      SourceTour.retainedOrdinal concreteParams.m p.walk concreteParams.K N
        (Row.ofCall call).query (atSource ⟨[f], ⟨0, 0⟩⟩ [t]) (keep root x.val) = some i ↔
      TerminalFrame.resolveKept concreteParams.m p.walk concreteParams.K N M (keep root x.val)
        (groups M - 1) i = some f :=
    SourceTour.retainedOrdinal_eq_some_iff concreteParams.m p.walk concreteParams.K N _ _ _ i
      (Nat.sub_lt (Nat.succ_pos _) Nat.one_pos) rfl
  have members (t : ℕ) (s : ℕ × TerminalState K) :
      s ∈ g.marks true (clock + clock + 4) (t, .complete []) ↔
      ∃ (x : ZMod P) (i : Fin cap) (y : ZMod P), t = y.val ∧
        s = (x.val, .select (.start (Fin.castLE hcapK i))) ∧
        Q.pos τ M σ x (Fin.castLE hcapN i) = some y ∧
          PortSystem.Exposed τ σ entry rank x y := by
    constructor
    · intro marked
      obtain ⟨port', r, z, hnode, hselected, hentry, haccept⟩ :=
        terminalGraph_marks_accept p concreteParams.k N root resolve accept motion F a
          (fun port f h => recursive port.val s.1 f ((resolveEq port.val s.1).symm.trans h)) marked
      have reaches := (sound.mem_marks sinkLegal trivial marked).2.2.2
      obtain ⟨s1, s2⟩ := s
      obtain rfl : s2 = .select (.start port') := hnode
      obtain ⟨o, u, v, incoming, descent, endpoint⟩ :=
        terminalGraph_resolvesOrigin_of_reach p concreteParams.k N root resolve accept motion F a
          s1 t port' reaches
      have ⟨range, source⟩ := source_of_resolvesOrigin hP p concreteParams.k N motion.left
        resolve        τ M port'.val σ p.roof (owner port'.val ▸ descent)
      let x : ZMod P := s1
      have cursor : x.val = s1 := ZMod.val_natCast_of_lt range
      have hf : TerminalFrame.resolveKept concreteParams.m p.walk concreteParams.K N M
          (keep root x.val) (groups M - 1) port'.val = some r.terminal := by
        rw [cursor, ← resolveEq]
        exact hselected
      -- The outer exposure test passed, at the ordinal that selects the same descriptor.
      have exposedAt :
          exposed (x.val, atSource ⟨[r.terminal], ⟨0, 0⟩⟩ [r.incoming]) = true := by
        rw [cursor]
        simpa only [accept, atSource, exposedSourceGuard_outer] using haccept
      rw [hexposed] at exposedAt
      obtain ⟨i, w, hi, hw, admits⟩ :=
        (SourceTour.retainedExposure_eq_true_iff concreteParams.m p.walk concreteParams.K N
          _ _ .correction concreteParams.θ_pos.le bits precision _ _ _).mp exposedAt
      have same : port'.val = i.val := by
        have h1 := (TerminalFrame.resolveKept_eq_some_iff concreteParams.m p.walk
          concreteParams.K N M _).mp hf
        have h2 := (TerminalFrame.resolveKept_eq_some_iff concreteParams.m p.walk
          concreteParams.K N M _).mp ((ordinal x i.val r.incoming).mp hi)
        exact Option.some.inj (h1.symm.trans h2)
      -- The candidate descent of the same port ends at the candidate position.
      obtain ⟨o', u', v', incoming', descent', endpoint'⟩ :=
        candidate x port'.val w (same ▸ hw)
      rw [← cursor] at descent
      obtain ⟨rfl, -, rfl, -⟩ := ResolvesOrigin.unique F a p concreteParams.k N motion.left
        resolve        descent descent'
      have target : t = w.val := Option.some.inj (endpoint.symm.trans endpoint')
      refine ⟨x, i, w, target, ?_, ?_, ⟨source, admits⟩⟩
      · exact Prod.ext cursor.symm
          (congrArg (fun j => TerminalState.select (State.start j)) (Fin.ext same))
      · rw [hports, ite_eq_left ⟨source, i.isLt⟩]
        exact hw
    · rintro ⟨x, i, y, rfl, rfl, hq, hexp⟩
      have hpos : pos x i.val = some y := by
        rw [hports, ite_eq_left ⟨hexp.1, i.isLt⟩] at hq
        exact hq
      obtain ⟨o, u, v, incoming, descent, endpoint⟩ := candidate x i.val y hpos
      have outer (f : TerminalFrame) (t : Option (Fin K)) (z : ℕ)
          (hf : resolve (root.withOrdinal i.val) x.val = some f)
          (_ : f.sourceEntry p concreteParams.k N root motion.left x.val = some (t, z)) :
          exposed (x.val, atSource ⟨[f], ⟨0, 0⟩⟩ [t]) = true := by
        rw [hexposed]
        exact (SourceTour.retainedExposure_eq_true_iff concreteParams.m p.walk concreteParams.K N
          _ _ .correction concreteParams.θ_pos.le bits precision _ _ _).mpr
            ⟨i, y, (ordinal x i.val t).mpr ((resolveEq i.val x.val).symm.trans hf), hpos,
              hexp.2⟩
      have admitted := contourEntriesAdmitted_of_exposed p concreteParams.k N root motion F a
        p.walk concreteParams.K keep exposed x.val (Fin.castLE hcapK i) outer
      have reaches := terminalGraph_reach_of_resolvesOrigin p concreteParams.k N root resolve
        accept motion F a x.val y.val (Fin.castLE hcapK i) descent endpoint admitted
      exact sound.mem_marks_of_reach (terminalLegal_start p concreteParams.k N root F.dIn _)
        trivial rfl reaches
        (terminalGraph_complete_below p concreteParams.k N root resolve accept motion F a y.val [])
  refine ⟨members, fun y => ?_⟩
  have below : g.Below (clock + clock + 4) (y.val, .complete []) :=
    terminalGraph_complete_below p concreteParams.k N root resolve accept motion F a y.val []
  -- Count the marks by their ports.
  have inRange (x : ZMod P) (i : Fin N) (h : Q.pos τ M σ x i = some y) : i.val < cap := by
    by_contra outside
    rw [hports, ite_eq_right fun h => outside h.2] at h
    cases h
  rw [← List.toFinset_card_of_nodup (sound.nodup_marks sinkLegal trivial below),
    PortSystem.inCount]
  symm
  refine Finset.card_bij
    (fun c hc => (c.1.val, .select (.start ⟨c.2.val,
      (inRange c.1 c.2 (Finset.mem_filter.mp hc).2.1).trans_le hcapK⟩))) ?_ ?_ ?_
  · intro c hc
    obtain ⟨-, hq, hexp⟩ := Finset.mem_filter.mp hc
    refine List.mem_toFinset.mpr ((members _ _).mpr
      ⟨c.1, ⟨c.2.val, inRange c.1 c.2 hq⟩, y, rfl, rfl, ?_, hexp⟩)
    simpa only [Fin.castLE] using hq
  · rintro ⟨x, i⟩ _ ⟨x', i'⟩ _ same
    simp only [Prod.mk.injEq, TerminalState.select.injEq, State.start.injEq,
      Fin.mk.injEq] at same
    exact Prod.ext (ZMod.val_injective P same.1) (Fin.ext same.2)
  · intro t ht
    obtain ⟨x, i, y', same, rfl, hq, hexp⟩ := (members _ t).mp (List.mem_toFinset.mp ht)
    obtain rfl : y = y' := ZMod.val_injective P same
    exact ⟨(x, Fin.castLE hcapN i),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq, hexp⟩, rfl⟩

open Classical in
/-- **The recursive motion realises the capped ports of a correction row** at one budget.
Take the recursive terminal motion with retention bits `digitStreamKeep` and the finite
correction test of `SourceTour.retainedExposure` at the outer source. If its lookups agree with
the port system below the budget `M > 0`, and the row's ports at `M` are its final candidate
positions cut at the capacity and the source mask, then a lookup at a canonical call returns
exactly the capped port of `PortSystem.capPos`, with the motion's capacity `K` as column cap.

This is the inductive step of the motion agreement. The induction itself needs a port system
whose ports below `M` are the capped ones, at every task the descriptors read. -/
theorem terminalRecursivePairedRowMotion_left_eq_capPos
    (Q : PortSystem (F.hierarchyBase concreteParams a) E N)
    (hP : (F.hierarchyBase concreteParams a).size 0 ≤ P)
    (hbase : ∀ x q, Q.base x q = F.basePort a P x q.val)
    (p : EstimatorParams) (read : DescriptorRead concreteParams.m) {ζBits ηBits c margin : ℕ}
    (hc : 3 ≤ c) (hline : lineCap concreteParams ≤ (2 : ℝ) ^ c)
    (hb : 32 * (scaleCount concreteParams + 1) * lineCap concreteParams ≤ 2 ^ (c + 4 + margin))
    (hζ : p.ζ = ((2 : ℝ) ^ ζBits)⁻¹) (hη : p.η = ((2 : ℝ) ^ ηBits)⁻¹)
    (hE : ∀ m, (E m).Shaped) (τ : RowTask P concreteParams)
    (hτ : ¬ (τ.kind = .bin ∧ τ.stage = 0)) (M : ℕ) (hM : 0 < M) (σ : Environment P 3)
    (hcover : ∀ {k}, k < M → Q.CoversRowsAt k)
    (hread : ∀ j < groups M, read.Agrees Q c M (dyadicSlack (groups M) j))
    (depth : ℕ) (hN : 0 < N) (hdepth : 20 + 8 * concreteParams.k ≤ depth)
    (hkind : τ.kind.depth concreteParams.k ≤ depth)
    (exposed : Context concreteParams.m → ℕ × Node K → Bool)
    (streams : ZMod P → RetentionInputDigits (ZMod P)) (bits precision : ℕ)
    (hcapK : compatibleCapacity concreteParams.K 1 0 ≤ K)
    (hcapN : compatibleCapacity concreteParams.K 1 0 ≤ N) (x : ZMod P) (port : Fin N) :
    let keep := digitStreamKeep Q p read ζBits ηBits c margin
    let resolve := keptSelect p.walk concreteParams.K N keep
    let accept (root : Context concreteParams.m) := exposedSourceGuard p concreteParams.k N root
      (scopedKeptOrdinal p.walk concreteParams.K N keep) (exposed root)
    let motion := terminalRecursivePairedRowMotion p concreteParams.k N depth F a resolve accept
      hN hdepth fun row => ⟨P, p.roof, some (Row.ofCall row)⟩
    let call : RowCallData concreteParams.m := ⟨.ofTask τ, M, ofEnv σ, port.val⟩
    let root : Context concreteParams.m := ⟨P, p.roof, some (Row.ofCall call)⟩
    let n := compatibleCapacity concreteParams.K (groups M)
    let cap := compatibleCapacity concreteParams.K 1 0
    let pos (x : ZMod P) :=
      (descriptorCandidateRow Q p τ M hcover σ x (keep root x.val)).pos n (groups M)
    let U : ℝ := 2 ^ (bits + 3)
    let entry (x z : ZMod P) :=
      U * streamPrefix (fun j => ((streams x).entry z 0 j).val) precision
    let rank (x : ZMod P) := U * streamPrefix
      (fun j => ((streams x).finalRankDigits (pos x) concreteParams.K cap j).val) precision
    (∀ j < groups M, Q.PositionReadAgrees M (dyadicSlack (groups M) j) depth
      fun row s => (motion.left row s).map Prod.snd) →
    (∀ (x : ZMod P) k, exposed root (x.val, k) = SourceTour.retainedExposure
      concreteParams.m p.walk concreteParams.K N (Row.ofCall call).query k .correction
      concreteParams.θ bits precision (keep root x.val) (streams x) (pos x)) →
    (∀ x i, Q.pos τ M σ x i =
      if τ.frame.X (copyBase P concreteParams) σ x ∧ i.val < cap then pos x i.val else none) →
    (motion.left call x.val).map Prod.snd =
      (Q.capPos τ M σ entry rank K x port).map ZMod.val := by
  intro keep resolve accept motion call root n cap pos U entry rank hlookup hexposed hports
  have hroom : ((20 + 8 * concreteParams.k : ℕ) : ℕ∞) ≤ (depth : ℕ∞) :=
    Nat.cast_le.mpr hdepth
  obtain ⟨members, count⟩ := mem_terminalGraph_marks_iff Q hP hbase p read hc hline hb hζ hη
    hE τ hτ M port.val σ hcover hread motion hroom (Nat.cast_le.mpr hkind) hlookup streams bits
    precision (exposed root) hcapK hcapN
    (fun row s t j h => terminalRecursivePairedRowMotion_left_resolves p concreteParams.k N
      depth F a keep accept hN hdepth P p.roof concreteParams.K row s t j h)
    hexposed hports
  have replay : replayRoot concreteParams.k depth root = root :=
    replayRoot_of_call concreteParams.k depth (c := root) (call := call) rfl Fact.out ⟨σ, rfl⟩
      hkind
  have bound := stackClock_replayRoot_le p concreteParams.k N depth P p.roof call
  have lookup := terminalRecursivePairedRowMotion_position_eq_some_iff p concreteParams.k N
    depth F a resolve accept hN hdepth (fun row => ⟨P, p.roof, some (Row.ofCall row)⟩) call
    bound x.val
  let g := terminalGraph p concreteParams.k N root resolve (accept root) motion F a
  let clock := TerminalFrame.stackClock p concreteParams.k N root []
  have found (t : ℕ) : (motion.left call x.val).map Prod.snd = some t ↔
      ∃ j : Fin K, outgoingPort call = some j ∧
        g.Reach (x.val, .select (.start j)) (t, .complete []) ∧
        (g.marks true (clock + clock + 4) (t, .complete [])).length ≤ K := by
    have h := lookup t
    dsimp only at h
    rw [replay] at h
    exact h.trans (and_iff_right hM)
  have sound := terminalGraph_sound p concreteParams.k N root resolve (accept root) motion F a
  have outgoing (j : Fin K) : outgoingPort call = some j ↔ j.val = port.val := by
    unfold outgoingPort
    split
    · rename_i h
      refine ⟨fun e => ?_, fun e => congrArg some (Fin.ext e.symm)⟩
      rw [← Option.some.inj e]
    · rename_i h
      refine ⟨fun e => (by cases e), fun e => absurd ?_ h⟩
      change port.val < K
      rw [← e]
      exact j.isLt
  refine Option.ext fun t => (found t).trans ?_
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨j, hj, reaches, fits⟩
    have marked := sound.mem_marks_of_reach (b := true)
      (terminalLegal_start p concreteParams.k N root F.dIn _) trivial rfl reaches
      (terminalGraph_complete_below p concreteParams.k N root resolve (accept root) motion F a t [])
    obtain ⟨x', i, w, rfl, same, hq, hexp⟩ := (members _ _).mp marked
    simp only [Prod.mk.injEq, TerminalState.select.injEq, State.start.injEq] at same
    obtain rfl : x = x' := ZMod.val_injective P same.1
    have hport : Fin.castLE hcapN i = port := by
      rw [Fin.ext_iff, Fin.val_castLE, ← (outgoing j).mp hj, same.2, Fin.val_castLE]
    rw [hport] at hq
    exact ⟨w, PortSystem.capPos_eq_some_iff.mpr ⟨hq, hexp, count w ▸ fits⟩, rfl⟩
  · rintro ⟨w, hcap, rfl⟩
    obtain ⟨hq, hexp, hfew⟩ := PortSystem.capPos_eq_some_iff.mp hcap
    have hi : port.val < cap := by
      by_contra outside
      rw [hports, ite_eq_right fun h => outside h.2] at hq
      cases hq
    have marked := (members w.val _).mpr ⟨x, ⟨port.val, hi⟩, w, rfl, rfl, hq, hexp⟩
    exact ⟨Fin.castLE hcapK ⟨port.val, hi⟩, (outgoing _).mpr rfl,
      (sound.mem_marks (terminalLegal_complete_nil p concreteParams.k N root F.dIn) trivial
        marked).2.2.2, (count w).symm ▸ hfew⟩

end CorrectionMarks

end SourceTour.GuardedMotion.Stack.ActiveTrail

end Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal
