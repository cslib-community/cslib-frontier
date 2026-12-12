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
-- Reads the bodies of `Desc.firstRowCall` and `DescKind.firstRowTask` to type product left calls.
import all CslibFrontier.Computability.LogSpaceDerandomization.Estimator.DescriptorSpace
-- Reads `TerminalFrame.sourceEntry` and the private `TerminalFrame.sourceOwner` it unfolds to.
import all CslibFrontier.Computability.LogSpaceDerandomization.Estimator.ForwardTerminal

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

A contour moves along a row port only at the left factor of a product, whose kind is a
correction kind. So the lower motion needs to agree with the port system only at correction
tasks (`PortSystem.CorrectionReadAgrees`). Every other child is entered through its own retained
descriptor, which needs only that the lower ports are retained candidate positions.

## Main results

* `ResolvesOrigin.unique`: forward reconstruction determines its origin and exact move.
* `ResolvesOrigin.mono_left_of_isCorrection`: a descent reads the lower motion only at rows of
  correction kind.
* `exists_resolvesOrigin_of_candidatePos`: a present candidate position has a descent.
* `ActiveTrail.mem_terminalGraph_marks_iff`: the marks of a correction contour are its exposed
  ports, and they number `PortSystem.inCount`.
* `ActiveTrail.terminalRecursivePairedRowMotion_left_eq_capPos`: at one budget, the recursive
  motion returns the capped port, if below that budget it agrees with the port system at
  correction tasks and the port positions are retained candidate positions.
* `ActiveTrail.terminalRecursivePairedRowMotion_correctionReadAgrees`: below a bound, the
  recursive motion agrees at every correction row with a port system whose correction rows are
  capped and whose other rows hold retained candidate positions.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment

/-- A lookup agrees with the port system at the canonical calls of correction tasks within a
kind-depth bound, at every budget below `M`. A terminal contour moves along a row port only at
such calls, the left factors of products. -/
abbrev PortSystem.CorrectionReadAgrees {HP : FourthRootHierarchyParams 16 1 16 32 8}
    {P N : ℕ} [Fact P.Prime] {B : HierarchyBase HP} {E : ℕ → Estimates P HP}
    (Q : PortSystem B E N) (M : ℕ) (depth : ℕ∞)
    (lookup : RowCallData HP.m → ℕ → Option ℕ) : Prop :=
  ∀ (task : RowTask P HP) (clock : ℕ) (env : Environment P 3) (port : Fin N) (z : ZMod P),
    task.kind.isCorrection = true → (task.kind.depth HP.k : ℕ∞) ≤ depth → clock < M →
      lookup ⟨.ofTask task, clock, ofEnv env, port.val⟩ z.val =
        (Q.pos task clock env z port).map ZMod.val

/-- The paired lookup of a product descriptor is at a row of correction kind. -/
theorem Desc.productLeftCall_isCorrection {m : ℕ} (D : Desc m) (p : EstimatorParams)
    (τ : RowTaskData m) (rounds N M d P : ℕ) (σ : EnvData 3) {row : RowCallData m}
    (h : D.productLeftCall p τ rounds N M d P σ = some row) :
    row.task.kind.isCorrection = true := by
  unfold Desc.productLeftCall at h
  split at h
  · rename_i hk
    unfold Desc.firstRowCall at h
    obtain ⟨visit, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨child, hc, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [hk, DescKind.firstRowTask, RowTaskData.resolveLeft] at hc
    obtain ⟨κ, hκ, rfl⟩ := Option.map_eq_some_iff.mp hc
    exact RowKind.isCorrection_of_leftFactor hκ
  · cases h

end Matrix.HierarchyParams.H4RankEnvironment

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

/-- A record's source entry reads the lower motion only at the left factor of a product, so it
is monotone in the motion's successes at rows of correction kind. -/
theorem TerminalFrame.sourceEntry_mono_of_isCorrection (f : TerminalFrame) (parent : Context m)
    {left' : RowCallData m → ℕ → Option (Fin K × ℕ)}
    (hle : ∀ row x r, row.task.kind.isCorrection = true → left row x = some r →
      left' row x = some r) {x : ℕ} {e : Option (Fin K) × ℕ}
    (h : f.sourceEntry p rounds N parent left x = some e) :
    f.sourceEntry p rounds N parent left' x = some e := by
  unfold TerminalFrame.sourceEntry at h ⊢
  cases hs : f.sourceOwner p rounds N parent with
  | none => simp [hs] at h
  | some or =>
    simp only [hs, bind, Option.bind_some] at h ⊢
    unfold Desc.sourceEntry at h ⊢
    split_ifs at h ⊢
    · obtain ⟨row, hrow, h⟩ := Option.bind_eq_some_iff.mp h
      rw [hrow, Option.bind_some]
      cases hl : left row x with
      | none => simp [hl] at h
      | some r =>
        rw [hl] at h
        rw [hle row x r (Desc.productLeftCall_isCorrection _ _ _ _ _ _ _ _ _ hrow) hl]
        exact h
    · exact h

/-- **A descent reads the lower motion only at rows of correction kind**, so it survives a
change of the motion that keeps its successes at those rows. -/
theorem ResolvesOrigin.mono_left_of_isCorrection
    {left' : RowCallData m → ℕ → Option (Fin K × ℕ)}
    (hle : ∀ row x r, row.task.kind.isCorrection = true → left row x = some r →
      left' row x = some r) {parent : Context m} {x : ℕ} {o : ExactOrigin} {u v port : ℕ}
    (h : ResolvesOrigin F a p rounds N left select parent x o u v port) :
    ResolvesOrigin F a p rounds N left' select parent x o u v port := by
  induction h with
  | exact hf hm => exact .exact hf hm
  | child hf hread hentry _ ih =>
    exact .child hf hread
      (TerminalFrame.sourceEntry_mono_of_isCorrection p rounds N left _ _ hle hentry) ih

section CandidateDescent

variable {P N K : ℕ} [Fact P.Prime] {E : ℕ → Estimates P concreteParams}

private theorem ofTask_injective :
    Function.Injective (RowTaskData.ofTask (P := P) (HP := concreteParams)) := by
  intro τ τ' h
  have key : ∀ (d d' : RowTaskData concreteParams.m), d = d' → ∀ h₁ h₂ h₁' h₂',
      d.toTask (P := P) h₁ h₂ = d'.toTask h₁' h₂' := by
    rintro d _ rfl _ _ _ _
    rfl
  rw [← RowTaskData.toTask_ofTask τ, ← RowTaskData.toTask_ofTask τ']
  exact key _ _ h _ _ _ _

private theorem ofEnv_injective : Function.Injective (ofEnv (P := P) (J := 3)) := by
  intro σ σ' h
  rw [← toEnv_ofEnv σ, h, toEnv_ofEnv]

open Classical in
/-- Decode a row call over `ZMod P`: a canonical task and environment within a kind-depth bound,
a port below `N` and a field cursor. -/
private noncomputable def decodeCall (depth : ℕ∞) (row : RowCallData concreteParams.m)
    (s : ℕ) : Option (RowTask P concreteParams × Environment P 3 × Fin N × ZMod P) :=
  if h : (row.task.frame.source ≠ row.task.frame.terminal ∧
      row.task.frame.a ≤ row.task.frame.t) ∧ row.port < N ∧ s < P then
    if RowTaskData.ofTask (row.task.toTask (P := P) h.1.1 h.1.2) = row.task ∧
        ofEnv (toEnv P row.environment) = row.environment ∧
        (row.task.kind.depth concreteParams.k : ℕ∞) ≤ depth then
      some (row.task.toTask h.1.1 h.1.2, toEnv P row.environment, ⟨row.port, h.2.1⟩,
        (s : ZMod P))
    else none
  else none

private theorem decodeCall_ofCall {depth : ℕ∞} (τ : RowTask P concreteParams) (clock : ℕ)
    (σ : Environment P 3) (q : Fin N) (z : ZMod P)
    (hd : (τ.kind.depth concreteParams.k : ℕ∞) ≤ depth) :
    decodeCall depth ⟨.ofTask τ, clock, ofEnv σ, q.val⟩ z.val = some (τ, σ, q, z) := by
  unfold decodeCall
  rw [dite_eq_left_of_eq_true (eq_true ⟨⟨τ.frame.ne, τ.frame.usage_le⟩, q.isLt, z.val_lt⟩)]
  have hd' : ((RowTaskData.ofTask τ).kind.depth concreteParams.k : ℕ∞) ≤ depth := hd
  simp [toEnv_ofEnv, hd']

private theorem decodeCall_eq_some {depth : ℕ∞} {row : RowCallData concreteParams.m} {s : ℕ}
    {c : RowTask P concreteParams × Environment P 3 × Fin N × ZMod P}
    (h : decodeCall depth row s = some c) :
    row = ⟨.ofTask c.1, row.clock, ofEnv c.2.1, c.2.2.1.val⟩ ∧ s = c.2.2.2.val ∧
      (c.1.kind.depth concreteParams.k : ℕ∞) ≤ depth := by
  unfold decodeCall at h
  split_ifs at h with h₁ h₂
  simp only [Option.some.injEq] at h
  subst h
  obtain ⟨task, clock, env, port⟩ := row
  exact ⟨by rw [h₂.1, h₂.2.1], (ZMod.val_natCast_of_lt h₁.2.2).symm, h₂.2.2⟩

private theorem decodeCall_ofCall_eq_some {depth : ℕ∞} {τ : RowTask P concreteParams}
    {clock port x : ℕ} {σ : Environment P 3}
    {c : RowTask P concreteParams × Environment P 3 × Fin N × ZMod P}
    (h : decodeCall depth ⟨.ofTask τ, clock, ofEnv σ, port⟩ x = some c) :
    ∃ (q : Fin N) (z : ZMod P), port = q.val ∧ x = z.val ∧
      (τ.kind.depth concreteParams.k : ℕ∞) ≤ depth ∧ c = (τ, σ, q, z) := by
  obtain ⟨hrow, hx, hd⟩ := decodeCall_eq_some h
  simp only [RowCallData.mk.injEq, true_and] at hrow
  obtain rfl := ofTask_injective hrow.1
  obtain rfl := ofEnv_injective hrow.2.1
  exact ⟨c.2.2.1, c.2.2.2, hrow.2.2, hx, hd, rfl⟩

/-- The lower motion at rows of correction kind, and the port system's positions, with a fixed
incoming port, at the other canonical calls within the depth bound. -/
private noncomputable def hybridLeft (Q : PortSystem (F.hierarchyBase concreteParams a) E N)
    (depth : ℕ∞) (hK : 0 < K) (left : RowCallData concreteParams.m → ℕ → Option (Fin K × ℕ))
    (row : RowCallData concreteParams.m) (s : ℕ) : Option (Fin K × ℕ) :=
  (decodeCall (P := P) (N := N) depth row s).bind fun c =>
    if c.1.kind.isCorrection = true then left row s
    else (Q.pos c.1 row.clock c.2.1 c.2.2.2 c.2.2.1).map fun w => (⟨0, hK⟩, w.val)

private theorem hybridLeft_ofCall (Q : PortSystem (F.hierarchyBase concreteParams a) E N)
    {depth : ℕ∞} (hK : 0 < K) (left : RowCallData concreteParams.m → ℕ → Option (Fin K × ℕ))
    {M : ℕ} (hcorr : Q.CorrectionReadAgrees M depth fun row s => (left row s).map Prod.snd)
    (τ : RowTask P concreteParams) (clock : ℕ) (σ : Environment P 3) (q : Fin N) (z : ZMod P)
    (hd : (τ.kind.depth concreteParams.k : ℕ∞) ≤ depth) (hclock : clock < M) :
    (hybridLeft F a Q depth hK left ⟨.ofTask τ, clock, ofEnv σ, q.val⟩ z.val).map Prod.snd =
      (Q.pos τ clock σ z q).map ZMod.val := by
  unfold hybridLeft
  rw [decodeCall_ofCall τ clock σ q z hd, Option.bind_some]
  split
  · exact hcorr τ clock σ q z ‹_› hd hclock
  · rw [Option.map_map]
    rfl

private theorem hybridLeft_le (Q : PortSystem (F.hierarchyBase concreteParams a) E N)
    (depth : ℕ∞) (hK : 0 < K) (left : RowCallData concreteParams.m → ℕ → Option (Fin K × ℕ))
    (row : RowCallData concreteParams.m) (s : ℕ) (r : Fin K × ℕ)
    (hc : row.task.kind.isCorrection = true)
    (h : hybridLeft F a Q depth hK left row s = some r) : left row s = some r := by
  obtain ⟨c, hdec, h⟩ := Option.bind_eq_some_iff.mp h
  have hkind : c.1.kind = row.task.kind := by
    rw [(decodeCall_eq_some hdec).1]
    rfl
  rw [hkind] at h
  simpa only [hc, ↓reduceIte] using h

variable [NeZero N] in
open Classical in
/-- **A present final candidate position yields the forward descent of its port**, for a row
whose retained addresses are recursive. The lower moves need to agree with the port system
only at correction tasks below the row's budget, where a descent moves along a port. Every
lower position of a canonical call within the depth bound must be a retained candidate
position of its own row, with passing retention tests. -/
theorem exists_resolvesOrigin_of_candidatePos
    (Q : PortSystem (F.hierarchyBase concreteParams a) E N)
    (hP : (F.hierarchyBase concreteParams a).size 0 ≤ P)
    (hbase : ∀ x q, Q.base x q = F.basePort a P x q.val)
    (p : EstimatorParams) (τ : RowTask P concreteParams) (M b : ℕ) (σ : Environment P 3)
    (x w : ZMod P) (port : ℕ) (hcover : ∀ {k}, k < M → Q.CoversRowsAt k)
    (keep : Context concreteParams.m → ℕ → ℕ → ℕ → Bool)
    (left : RowCallData concreteParams.m → ℕ → Option (Fin K × ℕ)) (hK : 0 < K) {depth : ℕ∞}
    (hcorr : Q.CorrectionReadAgrees M depth fun row s => (left row s).map Prod.snd)
    (hroom : ((20 + 8 * concreteParams.k : ℕ) : ℕ∞) ≤ depth)
    (hkind : (τ.kind.depth concreteParams.k : ℕ∞) ≤ depth)
    (hbelow : ∀ (τ' : RowTask P concreteParams) (σ' : Environment P 3) (M' : ℕ) (q : Fin N)
      (z w' : ZMod P) (hM' : M' < M), (τ'.kind.depth concreteParams.k : ℕ∞) ≤ depth →
      Q.pos τ' M' σ' z q = some w' →
      let owner : Context concreteParams.m :=
        ⟨P, p.roof, some (Row.ofCall ⟨.ofTask τ', M', ofEnv σ', q.val⟩)⟩
      let X := descriptorCandidateRow Q p τ' M' (fun hk => hcover (hk.trans hM')) σ' z
        (keep owner z.val)
      let n := compatibleCapacity concreteParams.K (groups M')
      (∀ j < groups M', X.Tests n (fun _ => concreteParams.K)
        (dyadicFloor p.η (groups M')) (clampRange b M') j) ∧
      X.pos n (groups M') q.val = some w') :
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
    (∀ j < groups M, X.Tests n (fun _ => concreteParams.K)
      (dyadicFloor p.η (groups M)) (clampRange b M) j) →
    X.pos n (groups M) port = some w →
    ∃ o u v incoming, ResolvesOrigin F a p concreteParams.k N left select owner x.val o u v
      incoming ∧ TerminalFrame.completionEndpoint p concreteParams.k N owner o.stack v =
        some w.val := by
  intro call owner q select X n hrecursive htests hpos
  let left' := hybridLeft F a Q depth hK left
  let lookup' (row : RowCallData concreteParams.m) (s : ℕ) := (left' row s).map Prod.snd
  have agree (M' : ℕ) (hM' : M' ≤ M) (j : ℕ) (_ : j < groups M') :
      Q.PositionReadAgrees M' (dyadicSlack (groups M') j) depth lookup' := by
    intro task clock env q' z hd hclock
    have := dyadicSlack_pos (groups M') j
    exact hybridLeft_ofCall F a Q hK left hcorr task clock env q' z hd (by omega)
  obtain ⟨f, hf, hselected, hvisit⟩ :=
    (retainedLookup_eq_some_iff_descriptor Q hP hbase p τ M b σ x w port hcover
      (keep owner x.val) lookup' (agree M le_rfl) hroom hkind htests).mp hpos
  let d := f.slack q
  let D := Desc.ofNat concreteParams.m N d f.descriptor
  have hnotExact : D.kind ≠ .exact := fun hexact => by
    have := hrecursive f hselected
    rw [(DescriptorTerminal.kindAt_eq_none_iff concreteParams.m N d f.descriptor).mpr hexact]
      at this
    cases this
  change (if D.kind = .exact then _ else _) at hvisit
  rw [ite_eq_right_iff.mpr (fun h => absurd h hnotExact)] at hvisit
  obtain ⟨lower, token, source, target, hread, hdrop, hentry, hlower, hpop⟩ :=
    f.recursiveVisit_factors p concreteParams.k N (parent := owner) (r := Row.ofCall call) rfl hf
      lookup' left' (fun _ _ => rfl) x.val_lt w.val_lt hnotExact hvisit
  -- The final child is a canonical call within the depth bound, strictly below the budget.
  obtain ⟨⟨j, target'⟩, hleft, rfl⟩ := Option.map_eq_some_iff.mp hlower
  obtain ⟨c, hdec, -⟩ := Option.bind_eq_some_iff.mp hleft
  obtain ⟨hrow, -, hd⟩ := decodeCall_eq_some hdec
  have hd0 : 0 < f.slack (Row.ofCall call).query := dyadicSlack_pos _ _
  have hdrop' : lower.row.clock + f.slack (Row.ofCall call).query ≤ M := hdrop
  have hclock : lower.row.clock ≤ M - 1 := by omega
  have hrows (τ' : RowTask P concreteParams) (σ' : Environment P 3) (M' port' s t : ℕ)
      (hM' : M' ≤ M - 1) (_ : (τ'.kind.depth concreteParams.k : ℕ∞) ≤ depth)
      (h : lookup' ⟨.ofTask τ', M', ofEnv σ', port'⟩ s = some t) :
      ∃ z w' : ZMod P, s = z.val ∧ t = w'.val ∧
        let owner' : Context concreteParams.m :=
          ⟨P, p.roof, some (Row.ofCall ⟨.ofTask τ', M', ofEnv σ', port'⟩)⟩
        let X' := descriptorCandidateRow Q p τ' M'
          (fun {k} hk => hcover (hk.trans_le (hM'.trans (Nat.sub_le M 1)))) σ' z
          (keep owner' z.val)
        let n' := compatibleCapacity concreteParams.K (groups M')
        (∀ j < groups M', X'.Tests n' (fun _ => concreteParams.K)
          (dyadicFloor p.η (groups M')) (clampRange b M') j) ∧
        X'.pos n' (groups M') port' = some w' := by
    obtain ⟨r, hr, -⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨c', hdec', -⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨q', z, rfl, rfl, hd', rfl⟩ := decodeCall_ofCall_eq_some hdec'
    have hM : M' < M := by omega
    have hval := hybridLeft_ofCall F a Q hK left hcorr τ' M' σ' q' z hd' hM
    change lookup' _ _ = _ at hval
    rw [h] at hval
    obtain ⟨w', hw', rfl⟩ := Option.map_eq_some_iff.mp hval.symm
    exact ⟨z, w', rfl, rfl, hbelow τ' σ' M' q' z w' hM hd' hw'⟩
  have hcall : lookup' ⟨.ofTask c.1, lower.row.clock, ofEnv c.2.1, c.2.2.1.val⟩ source =
      some target' := by
    rw [← hrow]
    exact Option.map_eq_some_iff.mpr ⟨_, hleft, rfl⟩
  obtain ⟨o, u, v, incoming, hdescent, hreturn⟩ :=
    exists_resolvesOrigin_of_retainedLookup Q hP hbase p b (M - 1)
      (fun k hk => hcover (hk.trans_le (Nat.sub_le M 1))) keep lookup' left' (fun _ _ => rfl)
      depth hroom (fun M' hM' j hj => agree M' (hM'.trans (Nat.sub_le M 1)) j hj) hrows
      c.1 c.2.1 lower.row.clock c.2.2.1.val hclock hd hcall
  change ResolvesOrigin F a p concreteParams.k N left' select
    ⟨P, p.roof, some (Row.ofCall ⟨.ofTask c.1, lower.row.clock, ofEnv c.2.1,
      c.2.2.1.val⟩)⟩ source o u v incoming at hdescent
  rw [← hrow] at hdescent hreturn
  have hle (row : RowCallData concreteParams.m) (s : ℕ) (r : Fin K × ℕ)
      (hc : row.task.kind.isCorrection = true) (h : left' row s = some r) : left row s = some r :=
    hybridLeft_le F a Q depth hK left row s r hc h
  refine ⟨⟨o.stack ++ [f], o.leaf⟩, u, v, incoming,
    ResolvesOrigin.mono_left_of_isCorrection F a p concreteParams.k N left' select hle
      (.child (show select owner x.val = some f from hselected) hread hentry hdescent), ?_⟩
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
moves that agree with the port system at correction tasks below the row's budget. Below that
budget, every port position must be a retained candidate position of its row, as it is for the
capped view of a correction row. Let the outer exposure test be the finite correction test of
`SourceTour.retainedExposure`. Then the starts marked at the sink of a target `y` are the
ports of the row that reach `y` and pass `PortSystem.Exposed` with the same finite
approximations, provided the row's ports in `Q'` are its final candidate positions, cut at the
capacity and at the source mask. Only that row of `Q'` is read, so `Q'` may differ from `Q`,
for example where `Q` holds the capped view of the row. -/
theorem mem_terminalGraph_marks_iff
    (Q Q' : PortSystem (F.hierarchyBase concreteParams a) E N)
    (hP : (F.hierarchyBase concreteParams a).size 0 ≤ P)
    (hbase : ∀ x q, Q.base x q = F.basePort a P x q.val)
    (p : EstimatorParams) (read : DescriptorRead concreteParams.m) {ζBits ηBits c margin : ℕ}
    (hc : 3 ≤ c) (hline : lineCap concreteParams ≤ (2 : ℝ) ^ c)
    (hb : 32 * (scaleCount concreteParams + 1) * lineCap concreteParams ≤ 2 ^ (c + 4 + margin))
    (hζ : p.ζ = ((2 : ℝ) ^ ζBits)⁻¹) (hη : p.η = ((2 : ℝ) ^ ηBits)⁻¹)
    (hE : ∀ m, (E m).Shaped) (τ : RowTask P concreteParams)
    (hτ : ¬ (τ.kind = .bin ∧ τ.stage = 0)) (M port : ℕ) (σ : Environment P 3)
    (hcover : ∀ {k}, k < M → Q.CoversRowsAt k)
    (hread : ∀ M' ≤ M, ∀ j < groups M', read.Agrees Q c M' (dyadicSlack (groups M') j))
    (motion : PairedRowMotion concreteParams.m K) {depth : ℕ∞}
    (hroom : ((20 + 8 * concreteParams.k : ℕ) : ℕ∞) ≤ depth)
    (hkind : (τ.kind.depth concreteParams.k : ℕ∞) ≤ depth)
    (hcorr : Q.CorrectionReadAgrees M depth fun row s => (motion.left row s).map Prod.snd)
    (hsub : ∀ (τ' : RowTask P concreteParams) (σ' : Environment P 3) (M' : ℕ) (q : Fin N)
      (z w : ZMod P) (hM' : M' < M), (τ'.kind.depth concreteParams.k : ℕ∞) ≤ depth →
      Q.pos τ' M' σ' z q = some w →
      (descriptorCandidateRow Q p τ' M' (fun hk => hcover (hk.trans hM')) σ' z
        (digitStreamKeep Q p read ζBits ηBits c margin
          ⟨P, p.roof, some (Row.ofCall ⟨.ofTask τ', M', ofEnv σ', q.val⟩)⟩ z.val)).pos
        (compatibleCapacity concreteParams.K (groups M')) (groups M') q.val = some w)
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
    (∀ (x : ZMod P) k, exposed (x.val, k) = SourceTour.retainedExposure concreteParams.m
      p.walk concreteParams.K N (Row.ofCall call).query k .correction concreteParams.θ bits
      precision (keep root x.val) (streams x) (pos x)) →
    (∀ x i, Q'.pos τ M σ x i =
      if τ.frame.X (copyBase P concreteParams) σ x ∧ i.val < cap then pos x i.val else none) →
    (∀ t s, s ∈ g.marks true (clock + clock + 4) (t, .complete []) ↔
      ∃ (x : ZMod P) (i : Fin cap) (y : ZMod P), t = y.val ∧
        s = (x.val, .select (.start (Fin.castLE hcapK i))) ∧
        Q'.pos τ M σ x (Fin.castLE hcapN i) = some y ∧
          PortSystem.Exposed τ σ entry rank x y) ∧
      ∀ y, (g.marks true (clock + clock + 4) (y.val, .complete [])).length =
        Q'.inCount τ M σ entry rank y := by
  intro keep resolve call root n cap pos U entry rank accept g clock hexposed hports
  have hK : 0 < K := lt_of_lt_of_le (by unfold compatibleCapacity; positivity) hcapK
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
      hcover hc hline hb hζ hη hE read (hread M le_rfl)
    have found := exists_resolvesOrigin_of_candidatePos F a Q hP hbase p τ M (c + 4 + margin) σ
      x w i hcover keep motion.left hK hcorr hroom hkind
      fun τ' σ' M' q z w' hM' hd hw' =>
        ⟨descriptorCandidateRow_digitStreamKeep_tests Q hP hbase p τ' P p.roof q.val σ' z
          (fun hk => hcover (hk.trans hM')) hc hline hb hζ hη hE read (hread M' hM'.le),
          hsub τ' σ' M' q z w' hM' hd hw'⟩
    dsimp only at tests found
    rw [show digitStreamKeep Q p read ζBits ηBits c margin
      ⟨P, p.roof, some (Row.ofCall ⟨.ofTask τ, M, ofEnv σ, i⟩)⟩ = keep root from keepAt]
      at tests
    rw [keepAt] at found
    rw [owner i]
    exact found (fun f h => recursive i x.val f h) tests hw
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
        Q'.pos τ M σ x (Fin.castLE hcapN i) = some y ∧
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
  have inRange (x : ZMod P) (i : Fin N) (h : Q'.pos τ M σ x i = some y) : i.val < cap := by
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
correction test of `SourceTour.retainedExposure` at the outer source. Suppose that below the
budget `M > 0` its lookups agree with the port system at correction tasks and every port position
is a retained candidate position of its row, and that the row's ports at `M` are its final
candidate positions cut at the capacity and the source mask, in a port system `Q'` of which only
that row is read. Then a lookup at a canonical call returns exactly the capped port of
`PortSystem.capPos` of `Q'`, with the motion's capacity `K` as column cap.

This is the inductive step of `terminalRecursivePairedRowMotion_correctionReadAgrees`. -/
theorem terminalRecursivePairedRowMotion_left_eq_capPos
    (Q Q' : PortSystem (F.hierarchyBase concreteParams a) E N)
    (hP : (F.hierarchyBase concreteParams a).size 0 ≤ P)
    (hbase : ∀ x q, Q.base x q = F.basePort a P x q.val)
    (p : EstimatorParams) (read : DescriptorRead concreteParams.m) {ζBits ηBits c margin : ℕ}
    (hc : 3 ≤ c) (hline : lineCap concreteParams ≤ (2 : ℝ) ^ c)
    (hb : 32 * (scaleCount concreteParams + 1) * lineCap concreteParams ≤ 2 ^ (c + 4 + margin))
    (hζ : p.ζ = ((2 : ℝ) ^ ζBits)⁻¹) (hη : p.η = ((2 : ℝ) ^ ηBits)⁻¹)
    (hE : ∀ m, (E m).Shaped) (τ : RowTask P concreteParams)
    (hτ : ¬ (τ.kind = .bin ∧ τ.stage = 0)) (M : ℕ) (hM : 0 < M) (σ : Environment P 3)
    (hcover : ∀ {k}, k < M → Q.CoversRowsAt k)
    (hread : ∀ M' ≤ M, ∀ j < groups M', read.Agrees Q c M' (dyadicSlack (groups M') j))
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
    Q.CorrectionReadAgrees M depth (fun row s => (motion.left row s).map Prod.snd) →
    (∀ (τ' : RowTask P concreteParams) (σ' : Environment P 3) (M' : ℕ) (q : Fin N)
      (z w : ZMod P) (hM' : M' < M), τ'.kind.depth concreteParams.k ≤ depth →
      Q.pos τ' M' σ' z q = some w →
      (descriptorCandidateRow Q p τ' M' (fun hk => hcover (hk.trans hM')) σ' z
        (keep ⟨P, p.roof, some (Row.ofCall ⟨.ofTask τ', M', ofEnv σ', q.val⟩)⟩ z.val)).pos
        (compatibleCapacity concreteParams.K (groups M')) (groups M') q.val = some w) →
    (∀ (x : ZMod P) k, exposed root (x.val, k) = SourceTour.retainedExposure
      concreteParams.m p.walk concreteParams.K N (Row.ofCall call).query k .correction
      concreteParams.θ bits precision (keep root x.val) (streams x) (pos x)) →
    (∀ x i, Q'.pos τ M σ x i =
      if τ.frame.X (copyBase P concreteParams) σ x ∧ i.val < cap then pos x i.val else none) →
    (motion.left call x.val).map Prod.snd =
      (Q'.capPos τ M σ entry rank K x port).map ZMod.val := by
  intro keep resolve accept motion call root n cap pos U entry rank hcorr hsub hexposed hports
  have hroom : ((20 + 8 * concreteParams.k : ℕ) : ℕ∞) ≤ (depth : ℕ∞) :=
    Nat.cast_le.mpr hdepth
  obtain ⟨members, count⟩ := mem_terminalGraph_marks_iff Q Q' hP hbase p read hc hline hb hζ hη
    hE τ hτ M port.val σ hcover hread motion hroom (Nat.cast_le.mpr hkind) hcorr
    (fun τ' σ' M' q z w hM' hd hw => hsub τ' σ' M' q z w hM' (Nat.cast_le.mp hd) hw) streams bits
    precision (exposed root) hcapK hcapN hexposed hports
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

/-- A row at budget zero has no candidate positions: no descriptor is admissible, since its
lower call would need a clock below zero. -/
private theorem descriptorCandidateRow_pos_budget_zero
    (Q : PortSystem (F.hierarchyBase concreteParams a) E N) (p : EstimatorParams)
    (τ : RowTask P concreteParams) (hcover : ∀ {k}, k < 0 → Q.CoversRowsAt k)
    (σ : Environment P 3) (x : ZMod P) (keep : ℕ → ℕ → Bool) (n : ℕ → ℕ) (j o : ℕ) :
    (descriptorCandidateRow Q p τ 0 hcover σ x keep).pos n j o = none := by
  classical
  let X := descriptorCandidateRow Q p τ 0 hcover σ x keep
  have hterm (j c : ℕ) : X.term j c = none := by
    simp only [X, descriptorCandidateRow, descPos, Desc.pos]
    refine ite_eq_right fun h => ?_
    revert h
    rintro ⟨hadm, -⟩
    have := hadm.budget_add_slack_le
    have := dyadicSlack_pos (groups 0) j
    omega
  change X.pos n j o = none
  induction j generalizing o with
  | zero => rfl
  | succ j ih =>
    have hrep (c : ℕ) : X.repPos n j c = none := by
      simp only [CandidateRow.repPos, CandidateRow.cand, candPos]
      split_ifs <;> simp [ih, hterm]
    rw [CandidateRow.pos_succ]
    cases nthCand (X.count n j) (fun c => X.keep j c = true) o <;> simp [hrep]

open Classical in
/-- **The recursive motion agrees with a capped port system at its correction rows**, at every
budget below `bound` and every task within the motion's depth bound. The motion has retention
bits `digitStreamKeep` and the finite correction test of `SourceTour.retainedExposure` at the
outer source of each correction row, read from the input streams `streams τ M σ` of that row.

The port system must have the shape that the machine realises below `bound`: the ports of a
row of other kind are among its final candidate positions, and the ports of a correction row are
the capped view `PortSystem.capPos` of its final candidate positions, cut at the capacity and
the source mask, with the approximations that the exposure test reads. The proof is a strong
induction on the budget through `terminalRecursivePairedRowMotion_left_eq_capPos`. At budget
zero the motion rejects, and the row has no candidate positions. -/
theorem terminalRecursivePairedRowMotion_correctionReadAgrees
    (Q : PortSystem (F.hierarchyBase concreteParams a) E N)
    (hP : (F.hierarchyBase concreteParams a).size 0 ≤ P)
    (hbase : ∀ x q, Q.base x q = F.basePort a P x q.val)
    (p : EstimatorParams) (read : DescriptorRead concreteParams.m) {ζBits ηBits c margin : ℕ}
    (hc : 3 ≤ c) (hline : lineCap concreteParams ≤ (2 : ℝ) ^ c)
    (hb : 32 * (scaleCount concreteParams + 1) * lineCap concreteParams ≤ 2 ^ (c + 4 + margin))
    (hζ : p.ζ = ((2 : ℝ) ^ ζBits)⁻¹) (hη : p.η = ((2 : ℝ) ^ ηBits)⁻¹)
    (hE : ∀ m, (E m).Shaped) (bound : ℕ) (hcover : ∀ {k}, k < bound → Q.CoversRowsAt k)
    (hread : ∀ M < bound, ∀ j < groups M, read.Agrees Q c M (dyadicSlack (groups M) j))
    (depth : ℕ) (hN : 0 < N) (hdepth : 20 + 8 * concreteParams.k ≤ depth)
    (exposed : Context concreteParams.m → ℕ × Node K → Bool)
    (streams : RowTask P concreteParams → ℕ → Environment P 3 → ZMod P →
      RetentionInputDigits (ZMod P)) (bits precision : ℕ)
    (hcapK : compatibleCapacity concreteParams.K 1 0 ≤ K)
    (hcapN : compatibleCapacity concreteParams.K 1 0 ≤ N) :
    let keep := digitStreamKeep Q p read ζBits ηBits c margin
    let resolve := keptSelect p.walk concreteParams.K N keep
    let accept (root : Context concreteParams.m) := exposedSourceGuard p concreteParams.k N root
      (scopedKeptOrdinal p.walk concreteParams.K N keep) (exposed root)
    let motion := terminalRecursivePairedRowMotion p concreteParams.k N depth F a resolve accept
      hN hdepth fun row => ⟨P, p.roof, some (Row.ofCall row)⟩
    let cap := compatibleCapacity concreteParams.K 1 0
    let root (τ : RowTask P concreteParams) (M : ℕ) (σ : Environment P 3) (port : ℕ) :
        Context concreteParams.m := ⟨P, p.roof, some (Row.ofCall ⟨.ofTask τ, M, ofEnv σ, port⟩)⟩
    let pos (τ : RowTask P concreteParams) (M : ℕ) (hM : M < bound) (σ : Environment P 3)
        (x : ZMod P) :=
      (descriptorCandidateRow Q p τ M (fun hk => hcover (hk.trans hM)) σ x
        (keep (root τ M σ 0) x.val)).pos (compatibleCapacity concreteParams.K (groups M))
        (groups M)
    let U : ℝ := 2 ^ (bits + 3)
    let entry (τ : RowTask P concreteParams) (M : ℕ) (σ : Environment P 3) (x z : ZMod P) :=
      U * streamPrefix (fun j => ((streams τ M σ x).entry z 0 j).val) precision
    let rank (τ : RowTask P concreteParams) (M : ℕ) (hM : M < bound) (σ : Environment P 3)
        (x : ZMod P) := U * streamPrefix (fun j =>
      ((streams τ M σ x).finalRankDigits (pos τ M hM σ x) concreteParams.K cap j).val) precision
    (∀ τ σ M (hM : M < bound) (q : Fin N) (z w : ZMod P), τ.kind.isCorrection = false →
      τ.kind.depth concreteParams.k ≤ depth → Q.pos τ M σ z q = some w →
        pos τ M hM σ z q.val = some w) →
    (∀ τ σ M (hM : M < bound), τ.kind.isCorrection = true →
      τ.kind.depth concreteParams.k ≤ depth →
      ∃ Q' : PortSystem (F.hierarchyBase concreteParams a) E N,
        (∀ x i, Q'.pos τ M σ x i = if τ.frame.X (copyBase P concreteParams) σ x ∧ i.val < cap
          then pos τ M hM σ x i.val else none) ∧
        Q.pos τ M σ = Q'.capPos τ M σ (entry τ M σ) (rank τ M hM σ) K) →
    (∀ τ σ M (hM : M < bound) (port : ℕ) (x : ZMod P) k, τ.kind.isCorrection = true →
      τ.kind.depth concreteParams.k ≤ depth →
      exposed (root τ M σ port) (x.val, k) = SourceTour.retainedExposure concreteParams.m
        p.walk concreteParams.K N (Row.ofCall ⟨.ofTask τ, M, ofEnv σ, port⟩).query k
        .correction concreteParams.θ bits precision (keep (root τ M σ 0) x.val)
        (streams τ M σ x) (pos τ M hM σ x)) →
    Q.CorrectionReadAgrees bound depth fun row s => (motion.left row s).map Prod.snd := by
  intro keep resolve accept motion cap root pos U entry rank hother hcapped hexposed
  have hkeep (τ : RowTask P concreteParams) (M : ℕ) (σ : Environment P 3) (port : ℕ) :
      digitStreamKeep Q p read ζBits ηBits c margin
          ⟨P, p.roof, some (Row.ofCall ⟨.ofTask τ, M, ofEnv σ, port⟩)⟩ =
        digitStreamKeep Q p read ζBits ηBits c margin
          ⟨P, p.roof, some (Row.ofCall ⟨.ofTask τ, M, ofEnv σ, 0⟩)⟩ := by
    have h := digitStreamKeep_withOrdinal Q p read ζBits ηBits c margin (root τ M σ 0) port
    rwa [Context.withOrdinal_ofCall] at h
  -- Every port position below the bound is a retained candidate position of its row.
  have hsub (τ : RowTask P concreteParams) (σ : Environment P 3) (M : ℕ) (hM : M < bound)
      (q : Fin N) (z w : ZMod P) (hd : τ.kind.depth concreteParams.k ≤ depth)
      (hq : Q.pos τ M σ z q = some w) : pos τ M hM σ z q.val = some w := by
    cases hk : τ.kind.isCorrection
    · exact hother τ σ M hM q z w hk hd hq
    · obtain ⟨Q', hports, hcap⟩ := hcapped τ σ M hM hk hd
      rw [hcap] at hq
      have hq' := (PortSystem.capPos_eq_some_iff.mp hq).1
      rw [hports] at hq'
      split_ifs at hq'
      exact hq'
  suffices h : ∀ M ≤ bound,
      Q.CorrectionReadAgrees M depth fun row s => (motion.left row s).map Prod.snd from
    h bound le_rfl
  intro M
  induction M with
  | zero => exact fun _ _ _ _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)
  | succ M ih =>
    intro hM τ clock σ port z hk hd hclock
    rcases Nat.lt_succ_iff_lt_or_eq.mp hclock with hlt | rfl
    · exact ih (Nat.le_of_succ_le hM) τ clock σ port z hk hd hlt
    have hb' : clock < bound := hM
    have hd' : τ.kind.depth concreteParams.k ≤ depth := Nat.cast_le.mp hd
    obtain ⟨Q', hports, hcap⟩ := hcapped τ σ clock hb' hk hd'
    rw [hcap]
    by_cases h0 : clock = 0
    · -- A zero-clock row rejects, and has no candidate positions.
      subst h0
      have hzero := terminalRecursivePairedRowMotion_zero p concreteParams.k N depth F a resolve
        accept hN hdepth (fun row => ⟨P, p.roof, some (Row.ofCall row)⟩)
        ⟨.ofTask τ, 0, ofEnv σ, port.val⟩ rfl
      change ((outgoingPort _).bind fun i => motion.move _ true i z.val).map Prod.snd = _
      rw [show motion.move _ = _ from hzero]
      cases hcp : Q'.capPos τ 0 σ (entry τ 0 σ) (rank τ 0 hb' σ) K z port with
      | none => cases outgoingPort (⟨.ofTask τ, 0, ofEnv σ, port.val⟩ :
          RowCallData concreteParams.m) <;> rfl
      | some w =>
        have hq := (PortSystem.capPos_eq_some_iff.mp hcp).1
        rw [hports] at hq
        split_ifs at hq
        simp [pos, descriptorCandidateRow_pos_budget_zero] at hq
    · have hτ : ¬ (τ.kind = .bin ∧ τ.stage = 0) := fun h => by
        rw [h.1] at hk
        cases hk
      have step := terminalRecursivePairedRowMotion_left_eq_capPos Q Q' hP hbase p read hc hline
        hb hζ hη hE τ hτ clock (Nat.pos_of_ne_zero h0) σ (fun hk => hcover (hk.trans hb'))
        (fun M' hM' j hj => hread M' (lt_of_le_of_lt hM' hb') j hj) depth hN hdepth hd'
        exposed (streams τ clock σ) bits precision hcapK hcapN z port
      simp only [hkeep τ clock σ port.val] at step
      exact step (ih (Nat.le_of_succ_le hM))
        (fun τ' σ' M' q z' w hM' hd'' hw => by
          rw [hkeep τ' M' σ' q.val]
          exact hsub τ' σ' M' (hM'.trans hb') q z' w hd'' hw)
        (fun x k => hexposed τ σ clock hb' port.val x k hk hd')
        hports

end CorrectionMarks

end SourceTour.GuardedMotion.Stack.ActiveTrail

end Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal
