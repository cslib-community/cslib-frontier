/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.CopyParentRead
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.CursorMoves
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.DescriptorSpace
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.ProductVisit
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ProcSystemEval
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.RawProc
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FindCode
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Cases

/-!
# Recursive descriptor visits

The endpoint of a recursive descriptor is computed from its child row lookups. A product checks
the intermediate vertex between its two lookups. A copy enters through its source symbol and
completes through its target symbol. Both reuse the same source and terminal word tests as a
visit to an exact line.

`Desc.recursiveVisit_eq_pos_of_ne_exact` proves agreement with the sparse term endpoint when
the child lookups give the port positions. Only lookups whose clock has decreased by the
descriptor's slack are used.

`Desc.restoringVisit_spec` proves that the supplied action runs at the accepted endpoint
and that the visit restores the source cursor. The copy and product terminal procedures keep
the accepted destination and restore the cursor on rejection. Their final child call
reconstructs the row and terminal test without saving a second cursor.
`Desc.sourceEntry_eq_some_iff` checks the source of a terminal child in both directions,
using the incoming midpoint index on a product.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment

open Cslib.Probability NormalizedMoments
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace

/-- A natural-register lookup reads the mathematical row ports at budgets below the caller's
budget by at least the group slack, for tasks whose kind depth is at most `depth`. A replaying
machine rejects deeper tasks, so it agrees only up to its depth bound; `depth = ⊤` asks for
agreement at every task. -/
abbrev PortSystem.PositionReadAgrees {HP : FourthRootHierarchyParams 16 1 16 32 8}
    {P N : ℕ} [Fact P.Prime] {B : HierarchyBase HP} {E : ℕ → Estimates P HP}
    (Q : PortSystem B E N) (M d : ℕ) (depth : ℕ∞)
    (lookup : RowCallData HP.m → ℕ → Option ℕ) : Prop :=
  ∀ (task : RowTask P HP) (clock : ℕ) (env : Environment P 3) (port : Fin N) (z : ZMod P),
    (task.kind.depth HP.k : ℕ∞) ≤ depth → clock + d ≤ M →
      lookup ⟨.ofTask task, clock, ofEnv env, port.val⟩ z.val =
        (Q.pos task clock env z port).map ZMod.val

/-- The caller's terminal test and optional copy symbol, reconstructed for use at a visited
port. This is temporary register data. A suspended visit can reconstruct it from its descriptor
and owner context. -/
structure DescEndpointMap (m : ℕ) where
  /-- The prime modulus used by the row. -/
  modulus : ℕ
  /-- The original row frame. -/
  frame : RowFrameData
  /-- The exponent at which to test the terminal. -/
  exponent : ℕ
  /-- The letters used for the terminal check. -/
  word : List (Letter 3)
  /-- The original environment for the terminal check. -/
  environment : EnvData 3
  /-- The target symbol appended to a copy's parent endpoint, when present. -/
  copyTarget : Option (Fin (m + 1))

noncomputable section

variable {m : ℕ}

/-- Frame the binary modulus, row frame, binary exponent, word and environment, in that order.
The final option tags the presence of a fixed-width copy target. -/
enc_structure encDescEndpointMap : DescEndpointMap m where
  modulus : encNat, frame : encRowFrameData, exponent : encNat, word : (encWord 3),
  environment : (encEnvData 3), copyTarget : (encOption (encFinite (Fin (m + 1))))

end

/-- Complete a copy when necessary, then test the resulting endpoint. -/
def DescEndpointMap.resolve {m : ℕ} (d : DescEndpointMap m) (y : ℕ) : Option ℕ :=
  let accepts := d.frame.terminalFits d.modulus m d.exponent d.word d.environment
  match d.copyTarget with
  | none => Option.guard accepts y
  | some j => (childNat m d.modulus y j).filter accepts

/-- Resolving the caller's endpoint fits the common register budget. -/
theorem DescEndpointMap.budget_resolve {m : ℕ} {α : Type} {enc : α ↪ List Bool} {S : α → ℕ}
    {d : α → DescEndpointMap m} {y : α → ℕ}
    (hd : ComputableInSpace d enc encDescEndpointMap S) (hy : ComputableInSpace y enc encNat S) :
    ComputableInSpace (fun x => (d x).resolve (y x)) enc (encOption encNat) S := by
  let hc := encDescEndpointMap_copyTarget_budget hd
  let hP := encDescEndpointMap_modulus_budget hd
  let hv := budget_ite (budget_optionIsSome hc) (budget_childNat m hP hy (budget_optionGetD 0 hc))
    (budget_optionSome hy)
  let ht := RowFrameData.budget_terminalFits m (encDescEndpointMap_frame_budget hd) hP
    (encDescEndpointMap_exponent_budget hd) (encDescEndpointMap_word_budget hd)
    (encDescEndpointMap_environment_budget hd) (budget_optionGetD 0 hv)
  refine (budget_ite (budget_boolAnd (budget_optionIsSome hv) ht) hv (budget_const none)).of_enc_eq
    fun x => ?_
  cases hs : (d x).copyTarget with
  | none => simp [DescEndpointMap.resolve, Option.guard, hs]
  | some j =>
    cases ht' : childNat m (d x).modulus (y x) j <;>
      simp [DescEndpointMap.resolve, Option.filter, hs, ht']

/-- Recover the input to a terminal map by testing the completed vertex, then removing
the prescribed copy symbol if present. A wrong symbol or an out-of-field vertex has no
predecessor. -/
def DescEndpointMap.unresolve {m : ℕ} (d : DescEndpointMap m) (y : ℕ) : Option ℕ :=
  if y < d.modulus && d.frame.terminalFits d.modulus m d.exponent d.word d.environment y then
    match d.copyTarget with
    | none => some y
    | some j =>
      let v := copyEnter m j y
      if v.1 then some v.2 else none
  else none

/-- A terminal completion with an in-range result has the indicated unique inverse. -/
theorem DescEndpointMap.resolve_eq_some_iff_unresolve {m : ℕ} (d : DescEndpointMap m)
    {x y : ℕ} : d.resolve x = some y ∧ y < d.modulus ↔ d.unresolve y = some x := by
  by_cases hy : y < d.modulus
  · have hmove (j : Fin (m + 1)) :
        childNat m d.modulus x j = some y ↔ copyEnter m j y = (true, x) := by
      rw [← copyComplete_eq_true, copyEnter_eq_true_iff_copyComplete hy]
    cases ht : d.copyTarget with
    | none =>
      by_cases h : x = y
      · subst y
        simp [resolve, unresolve, hy, ht, Option.guard]
      · simp [resolve, unresolve, hy, ht, Option.guard, h, Ne.symm h]
    | some j =>
      rw [resolve, unresolve, ht, Option.filter_eq_some_iff, hmove]
      rcases hc : copyEnter m j y with ⟨b, z⟩
      cases b <;> simp [hy, hc, and_comm]
  · simp [unresolve, hy]

/-- The inverse never returns a representative outside the map's field. -/
theorem DescEndpointMap.unresolve_lt {m : ℕ} (d : DescEndpointMap m) {x y : ℕ}
    (h : d.unresolve y = some x) : x < d.modulus := by
  have hy := ((d.resolve_eq_some_iff_unresolve).mpr h).2
  unfold unresolve at h
  split at h
  · cases ht : d.copyTarget with
    | none =>
      rw [ht, Option.some.injEq] at h
      rwa [← h]
    | some j =>
      simp only [ht] at h
      split at h
      · rw [Option.some.injEq] at h
        exact h ▸ (copyEnter_cursor_le (m := m) (j := j) (v := y)).trans_lt hy
      · cases h
  · cases h

/-- Inverting a terminal map uses the same workspace as testing its completed vertex. -/
theorem DescEndpointMap.budget_unresolve {m : ℕ} {α : Type} {enc : α ↪ List Bool} {S : α → ℕ}
    {d : α → DescEndpointMap m} {y : α → ℕ}
    (hd : ComputableInSpace d enc encDescEndpointMap S) (hy : ComputableInSpace y enc encNat S) :
    ComputableInSpace (fun x => (d x).unresolve (y x)) enc (encOption encNat) S := by
  let hc := encDescEndpointMap_copyTarget_budget hd
  let hP := encDescEndpointMap_modulus_budget hd
  have hcopy := budget_copyEnter m hy (budget_optionGetD 0 hc)
  let htest := RowFrameData.budget_terminalFits m (encDescEndpointMap_frame_budget hd) hP
    (encDescEndpointMap_exponent_budget hd) (encDescEndpointMap_word_budget hd)
    (encDescEndpointMap_environment_budget hd) hy
  refine (budget_ite (budget_boolAnd (budget_natLt hy hP) htest)
    (budget_ite (budget_optionIsSome hc)
      (budget_ite hcopy.fst' (budget_optionSome hcopy.snd') (budget_const none))
      (budget_optionSome hy)) (budget_const none)).of_enc_eq ?_
  intro x
  cases hs : (d x).copyTarget <;> simp [DescEndpointMap.unresolve, hs]

namespace DescEndpointMap

variable {m : ℕ} {C : Type}

private structure ScanState (C : Type) where
  context : C
  modulus : ℕ
  index : ℕ
  endpoint : Option ℕ
  deriving Inhabited

private enc_structure encScanState (enc : C ↪ List Bool) : ScanState C where
  context : enc, modulus : encNat, index : encNat, endpoint : (encOption encNat)

/-- Local inputs to an innermost-first scan of suspended terminal checks. -/
structure ScanInput (C : Type) where
  /-- Registers from which the pending checks are reconstructed. -/
  context : C
  /-- Field modulus for the shared cursor. -/
  modulus : ℕ
  /-- Number of pending frames to examine. -/
  count : ℕ
  /-- Candidate cursor from the terminal move. -/
  endpoint : ℕ

/-- Frame the reconstruction registers, binary modulus, and binary count before the cursor. -/
enc_structure encScanInput (enc : C ↪ List Bool) : ScanInput C where
  context : enc, modulus : encNat, count : encNat, endpoint : encNat

private def scanStep (check : C × ℕ → Option (DescEndpointMap m))
    (s : ScanState C) : ScanState C :=
  let next := s.endpoint.bind fun y =>
    (check (s.context, s.index)).elim (some y) (fun d => d.resolve y)
  { s with index := s.index + 1, endpoint := next.filter (· < s.modulus) }

/-- In innermost-first order, apply the first `n` reconstructed terminal maps to `y`.
An absent map is skipped. A rejected map or an out-of-field result rejects the entire scan.
Only the current endpoint and the index are carried from one check to the next. -/
def scan (check : C × ℕ → Option (DescEndpointMap m)) (ctx : C) (P n y : ℕ) : Option ℕ :=
  ((scanStep check)^[n] ⟨ctx, P, 0, (some y).filter (· < P)⟩).endpoint

private theorem scanStep_inSpace (enc : C ↪ List Bool)
    {check : C × ℕ → Option (DescEndpointMap m)}
    (hc : ComputableInSpace check (encPair enc encNat) (encOption encDescEndpointMap)
      fun s => (encPair enc encNat s).length) :
    ComputableInSpace (scanStep check) (encScanState enc) (encScanState enc)
      fun s => (encScanState enc s).length := by
  have hs : ComputableInSpace id (encScanState enc) (encScanState enc)
      (fun s => (encScanState enc s).length) := of_inO ComputableInO.id'
  have hctx := encScanState_context_budget enc hs
  have hP := encScanState_modulus_budget enc hs
  have hi := encScanState_index_budget enc hs
  have hy := encScanState_endpoint_budget enc hs
  have hd := budget_comp_linear hc (budget_prod hctx hi)
  let fallback : DescEndpointMap m := ⟨0, ⟨0, 1, 0, 0, 0, [], []⟩, 0, [], default, none⟩
  have hr := budget_ite (budget_optionIsSome hd)
    (budget_resolve (budget_optionGetD fallback hd) (budget_optionGetD 0 hy)) hy
  have hg := budget_ite (budget_boolAnd (budget_optionIsSome hy)
    (budget_natLt (budget_optionGetD 0 hr) hP)) hr (budget_const none)
  refine (encScanState_mk_budget enc hctx hP (budget_natSucc hi) hg).of_enc_eq ?_
  rintro ⟨ctx, P, i, y⟩
  cases y with
  | none => simp [scanStep]
  | some z =>
    cases hd' : check (ctx, i) with
    | none => simp [scanStep, hd', Option.filter]
    | some d => cases hr' : d.resolve z <;> simp [scanStep, hd', hr', Option.filter]

private theorem scanStep_invariant (check : C × ℕ → Option (DescEndpointMap m))
    (ctx : C) (P y k : ℕ) :
    let s := (scanStep check)^[k] ⟨ctx, P, 0, (some y).filter (· < P)⟩
    s.context = ctx ∧ s.modulus = P ∧ s.index = k ∧ ∀ z ∈ s.endpoint, z < P := by
  induction k with
  | zero =>
    simp only [Function.iterate_zero, id_eq, true_and, Option.mem_def]
    intro z hz
    exact of_decide_eq_true (Option.filter_eq_some_iff.mp hz).2
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨hctx, hP, hi, -⟩ := ih
    simp only [scanStep, hctx, hP, hi, true_and, Option.mem_def]
    intro z hz
    exact of_decide_eq_true (Option.filter_eq_some_iff.mp hz).2

/-- The next frame is checked at the endpoint obtained from all the closer frames. -/
theorem scan_succ (check : C × ℕ → Option (DescEndpointMap m)) (ctx : C) (P n y : ℕ) :
    scan check ctx P (n + 1) y =
      ((scan check ctx P n y).bind
        fun z => (check (ctx, n)).elim (some z) (fun d => d.resolve z)).filter (· < P) := by
  obtain ⟨hctx, hP, hi, -⟩ := scanStep_invariant check ctx P y n
  rw [scan, Function.iterate_succ_apply']
  simp only [scanStep, scan, hctx, hP, hi]

private theorem scan_congr_context {D : Type} (check : C × ℕ → Option (DescEndpointMap m))
    (check' : D × ℕ → Option (DescEndpointMap m)) (ctx : C) (ctx' : D)
    (h : ∀ i, check (ctx, i) = check' (ctx', i)) (P n y : ℕ) :
    scan check ctx P n y = scan check' ctx' P n y := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [scan_succ, ih, h]

private theorem scanStep_shift (check : C × ℕ → Option (DescEndpointMap m)) (i k : ℕ)
    (s : ScanState C) :
    let shifted := fun (c, j) => check (c, j + i)
    let t := (scanStep shifted)^[k] s
    (scanStep check)^[k] {s with index := s.index + i} = {t with index := t.index + i} := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp only at ih ⊢
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    simp only [scanStep, Nat.add_right_comm]

private theorem scanStep_none (check : C × ℕ → Option (DescEndpointMap m))
    (k : ℕ) (s : ScanState C) (h : s.endpoint = none) :
    ((scanStep check)^[k] s).endpoint = none := by
  induction k with
  | zero => exact h
  | succ k ih => simp only [Function.iterate_succ_apply', scanStep, ih, Option.bind_none,
      Option.filter_none]

private theorem scan_cons (check : C × ℕ → Option (DescEndpointMap m))
    (ctx : C) (P k x : ℕ) :
    scan check ctx P (k + 1) x =
      (((some x).filter (· < P)).bind fun y =>
        (check (ctx, 0)).elim (some y) (fun d => d.resolve y)).bind fun z =>
          scan (fun (c, j) => check (c, j + 1)) ctx P k z := by
  rw [scan, Function.iterate_succ_apply]
  let next := ((some x).filter (· < P)).bind fun y =>
    (check (ctx, 0)).elim (some y) (fun d => d.resolve y)
  change ((scanStep check)^[k] ⟨ctx, P, 1, next.filter (· < P)⟩).endpoint =
    next.bind fun z => scan (fun (c, j) => check (c, j + 1)) ctx P k z
  cases next with
  | none => exact scanStep_none check k _ rfl
  | some y =>
    have h := scanStep_shift check 1 k ⟨ctx, P, 0, (some y).filter (· < P)⟩
    have he := congrArg (fun s : ScanState C => s.endpoint) h
    exact he

/-- A scan of reconstructed maps uses space linear in the encoded context, modulus,
length of the counter, and initial cursor. The space certificate for one reconstruction
is used on the current index. The reconstructed maps are temporary. -/
theorem scan_inSpace (enc : C ↪ List Bool) [Inhabited C]
    {check : C × ℕ → Option (DescEndpointMap m)}
    (hc : ComputableInSpace check (encPair enc encNat) (encOption encDescEndpointMap)
      fun s => (encPair enc encNat s).length) :
    ComputableInSpace (fun s => scan check s.context s.modulus s.count s.endpoint)
      (encScanInput enc) (encOption encNat) fun s => (encScanInput enc s).length := by
  have hid : ComputableInSpace id (encScanInput enc) (encScanInput enc)
      (fun s => (encScanInput enc s).length) := of_inO ComputableInO.id'
  have hP := encScanInput_modulus_budget enc hid
  have hn := encScanInput_count_budget enc hid
  have hy := encScanInput_endpoint_budget enc hid
  have hstart := budget_ite (budget_natLt hy hP) (budget_optionSome hy) (budget_const none)
  have hi := encScanState_mk_budget enc (encScanInput_context_budget enc hid)
    hP (budget_const (encB := encNat) 0) hstart
  have hrun := budget_iterate hn hi (scanStep_inSpace enc hc)
    (B := fun s => (encScanInput enc s).length + (encNat s.modulus).length + 1)
    (fun s k hk => ?_)
    (.of_le_linear 2 1 fun s => by
      simp only [encScanInput_apply, encScanInputFields, length_encPair]
      omega)
  · exact (encScanState_endpoint_budget enc hrun).of_enc_eq fun s => by
      obtain ⟨ctx, P, n, y⟩ := s
      by_cases h : y < P <;> simp [scan, Option.filter, h]
  · obtain ⟨ctx, P, n, y⟩ := s
    have hs : (if y < P then some y else none) = (some y).filter (· < P) := by
      simp [Option.filter]
    simp only [id_eq, decide_eq_true_eq, hs]
    obtain ⟨hctx, hP, hi, hb⟩ := scanStep_invariant check ctx P y k
    let r := (scanStep check)^[k] ⟨ctx, P, 0, (some y).filter (· < P)⟩
    change (encScanState enc r).length ≤ (encScanInput enc ⟨ctx, P, n, y⟩).length +
      (encNat P).length + 1
    change k ≤ n at hk
    change r.context = ctx at hctx
    change r.modulus = P at hP
    change r.index = k at hi
    change ∀ z ∈ r.endpoint, z < P at hb
    have hk' := length_encNat_mono hk
    have hy' : (encOption encNat r.endpoint).length ≤ (encNat P).length + 1 := by
      cases hz : r.endpoint with
      | none => simp [encOption_none]
      | some z =>
        have h := length_encNat_mono (Nat.le_of_lt (hb z (by simpa only [Option.mem_def] using hz)))
        simp only [encOption_some, List.length_cons]
        omega
    simp only [encScanState_apply, encScanStateFields, encScanInput_apply, encScanInputFields,
      length_encPair, hctx, hP, hi]
    omega

section Stack

variable {Par Req Z : Type} [Inhabited Z]

/-- Initial parameters framed after the active request and the suspended requests. -/
abbrev encStackContext (encReq : Req ↪ List Bool) (encZ : Z ↪ List Bool)
    (encPar : Par ↪ List Bool) :=
  encPair (ProcSystem.encRequestStack encReq encZ) encPar

private def stackMap (step : Par → Req → Par) (check : Par × Req → Option (DescEndpointMap m))
    (x : ((Req × List (Req × Z)) × Par) × ℕ) : Option (DescEndpointMap m) :=
  let ((stack, root), i) := x
  (ProcSystem.callerAt root step stack i).bind check

private def stackBoundary (step : Par → Req → Par) (stop : Req → Bool)
    (x : ((Req × List (Req × Z)) × Par) × ℕ) : Bool :=
  let ((stack, root), i) := x
  (ProcSystem.callerAt root step stack i).any (stop ∘ Prod.snd)

private def stackScopeLength (step : Par → Req → Par) (stop : Req → Bool)
    (ctx : (Req × List (Req × Z)) × Par) : ℕ :=
  let (stack, _) := ctx
  let n := stack.2.length
  (Cslib.findCode (fun i => stackBoundary step stop (ctx, i)) 0 n).getD n

private theorem findCode_shift (test : ℕ → Bool) (start count : ℕ) :
    Cslib.findCode test (start + 1) count =
      (Cslib.findCode (fun i => test (i + 1)) start count).map (· + 1) := by
  induction count generalizing start with
  | zero => rfl
  | succ k ih =>
    cases h : test (start + 1) <;> simp [Cslib.findCode, h, ih]

private theorem stackScopeLength_push (step : Par → Req → Par) (stop : Req → Bool)
    (root : Par) (q : Req) (f : Req × Z) (waiting : List (Req × Z))
    (h : stop q = false) :
    stackScopeLength step stop ((q, f :: waiting), root) =
      stackScopeLength step stop ((f.1, waiting), root) + 1 := by
  have hzero : stackBoundary step stop (((q, f :: waiting), root), 0) = false := by
    simp [stackBoundary, ProcSystem.callerAt_zero, h]
  have hsucc : (fun i => stackBoundary step stop (((q, f :: waiting), root), i + 1)) =
      (fun i => stackBoundary step stop (((f.1, waiting), root), i)) := by
    funext i
    simp only [stackBoundary, ProcSystem.callerAt_succ]
  simp only [stackScopeLength, List.length_cons, Cslib.findCode, hzero, Bool.false_eq_true,
    ↓reduceIte, Nat.zero_add]
  rw [show (1 : ℕ) = 0 + 1 from rfl, findCode_shift, hsucc]
  cases Cslib.findCode (fun i => stackBoundary step stop (((f.1, waiting), root), i)) 0
    waiting.length <;> rfl

/-- Resolve a candidate endpoint using the active terminal requests, beginning with
the innermost. The first request satisfying `stop` belongs to the enclosing operation
and ends the scan. Each check is reconstructed from the parameters of its own caller
and the child's request. An in-scope request that contributes no map leaves the cursor alone. -/
def scanStack (step : Par → Req → Par) (stop : Req → Bool)
    (check : Par × Req → Option (DescEndpointMap m))
    (ctx : (Req × List (Req × Z)) × Par) (P y : ℕ) : Option ℕ :=
  scan (stackMap step check) ctx P (stackScopeLength step stop ctx) y

/-- With no suspended caller, endpoint resolution only checks the field range. -/
theorem scanStack_nil (step : Par → Req → Par) (stop : Req → Bool)
    (check : Par × Req → Option (DescEndpointMap m)) (root : Par) (q : Req) (P x : ℕ) :
    scanStack (Z := Z) step stop check ((q, []), root) P x = (some x).filter (· < P) := by
  simp [scanStack, stackScopeLength, Cslib.findCode, scan]

/-- A request inside the terminal scope adds its own endpoint check before those of its caller.
The map uses the original parameters of the waiting caller reconstructed from the older frames. -/
theorem scanStack_push (step : Par → Req → Par) (stop : Req → Bool)
    (check : Par × Req → Option (DescEndpointMap m))
    (root : Par) (q : Req) (f : Req × Z) (waiting : List (Req × Z)) (P x : ℕ)
    (h : stop q = false) :
    scanStack step stop check ((q, f :: waiting), root) P x =
      (((some x).filter (· < P)).bind fun y =>
        (check (ProcSystem.reconstruct id step ((f.1, waiting), root), q)).elim
          (some y) (fun d => d.resolve y)).bind fun z =>
            scanStack step stop check ((f.1, waiting), root) P z := by
  rw [scanStack, stackScopeLength_push step stop root q f waiting h, scan_cons]
  simp only [stackMap, ProcSystem.callerAt_zero, Option.bind_some]
  congr 1
  funext y
  apply scan_congr_context
  intro i
  simp only [stackMap, ProcSystem.callerAt_succ]

/-- At an enclosing request the endpoint is returned after its range check. -/
theorem scanStack_stop (step : Par → Req → Par) (stop : Req → Bool)
    (check : Par × Req → Option (DescEndpointMap m))
    (root : Par) (q : Req) (waiting : List (Req × Z)) (P x : ℕ)
    (h : stop q = true) :
    scanStack step stop check ((q, waiting), root) P x = (some x).filter (· < P) := by
  cases waiting with
  | nil => rfl
  | cons f waiting =>
    have hzero : stackBoundary step stop (((q, f :: waiting), root), 0) = true := by
      simp [stackBoundary, ProcSystem.callerAt_zero, h]
    simp [scanStack, stackScopeLength, Cslib.findCode, hzero, scan]

/-- Endpoint checks only depend on the waiting requests and the root parameters. -/
theorem scanStack_map_frames {Z' : Type} [Inhabited Z'] (f : Z → Z')
    (step : Par → Req → Par) (stop : Req → Bool)
    (check : Par × Req → Option (DescEndpointMap m)) (root : Par) (q : Req)
    (waiting : List (Req × Z)) (P x : ℕ) :
    scanStack step stop check ((q, waiting.map (fun (r, z) => (r, f z))), root) P x =
      scanStack step stop check ((q, waiting), root) P x := by
  induction waiting generalizing q x with
  | nil => rfl
  | cons frame waiting ih =>
    rw [List.map_cons]
    cases h : stop q
    · rw [scanStack_push step stop check _ _ _ _ _ _ h,
        scanStack_push step stop check _ _ _ _ _ _ h]
      simp only [ProcSystem.reconstruct_map_frames]
      congr 1
      funext y
      exact ih frame.1 y
    · rw [scanStack_stop step stop check _ _ _ _ _ h,
        scanStack_stop step stop check _ _ _ _ _ h]

/-- Every successful stack scan returns a cursor below the common field modulus. -/
theorem scanStack_lt {step : Par → Req → Par} {stop : Req → Bool}
    {check : Par × Req → Option (DescEndpointMap m)}
    {ctx : (Req × List (Req × Z)) × Par} {P x y : ℕ}
    (h : scanStack step stop check ctx P x = some y) : y < P := by
  obtain ⟨_, _, _, hr⟩ :=
    scanStep_invariant (stackMap step check) ctx P x (stackScopeLength step stop ctx)
  exact hr y (Option.mem_def.mpr h)

/-- The pending terminal checks are reconstructed in space linear in the encoded request
stack, the initial registers and the binary modulus and endpoint. Each reconstruction
uses the saved requests for that frame. No reconstructed maps are part of the stack. -/
theorem scanStack_inSpace [Inhabited Req] [Inhabited Par]
    {encPar : Par ↪ List Bool} {encReq : Req ↪ List Bool} {encZ : Z ↪ List Bool}
    {step : Par → Req → Par} {stop : Req → Bool}
    {check : Par × Req → Option (DescEndpointMap m)}
    (hreplay : ComputableInSpace (ProcSystem.reconstruct (Z := Z) id step)
      (encStackContext encReq encZ encPar) encPar fun s =>
        (encStackContext encReq encZ encPar s).length)
    (hstop : ComputableInSpace stop encReq encBool fun x => (encReq x).length)
    (hcheck : ComputableInSpace check (encPair encPar encReq) (encOption encDescEndpointMap)
      fun s => (encPair encPar encReq s).length) :
    ComputableInSpace (fun (ctx, P, y) => scanStack step stop check ctx P y)
      (encPair (encStackContext encReq encZ encPar) (encPair encNat encNat)) (encOption encNat)
      fun s => (encPair (encStackContext encReq encZ encPar) (encPair encNat encNat) s).length := by
  let eCtx := encStackContext encReq encZ encPar
  let eAt := encPair eCtx encNat
  let e := encPair eCtx (encPair encNat encNat)
  have hcaller := ProcSystem.callerAt_inSpace hreplay
  have hm : ComputableInSpace (stackMap step check) eAt (encOption encDescEndpointMap)
      (fun s => (eAt s).length) :=
    (budget_comp_linear (optionElim none hcheck) hcaller).of_enc_eq
      fun ⟨⟨stack, root⟩, i⟩ => by
        cases h : ProcSystem.callerAt root step stack i <;> simp [stackMap, h]
  have hstopPair := budget_comp_linear hstop (snd encPar encReq)
  have hb : ComputableInSpace (stackBoundary step stop) eAt encBool (fun s => (eAt s).length) :=
    (budget_comp_linear (optionElim false hstopPair) hcaller).of_enc_eq
      fun ⟨⟨stack, root⟩, i⟩ => by
        cases h : ProcSystem.callerAt root step stack i <;> simp [stackBoundary, h]
  have hi := budget_id (BigOLe.refl fun s => (e s).length)
  have hc := hi.fst'
  have hn := budget_length hc.fst'.snd'
  have hboundary := budget_comp_linear (ComputableInSpace.findCode hb)
    (budget_prod hc (budget_prod (budget_const (encB := encNat) 0) hn))
  have hs : ComputableInSpace (fun x => stackScopeLength step stop x.1) e encNat
      (fun s => (e s).length) :=
    (budget_ite (budget_optionIsSome hboundary) (budget_optionGetD 0 hboundary) hn).of_enc_eq
      fun ⟨⟨stack, root⟩, _⟩ => by
        cases h : Cslib.findCode (fun i => stackBoundary step stop ((stack, root), i))
            0 stack.2.length <;>
          simp [stackScopeLength, h]
  exact (budget_comp_linear (scan_inSpace eCtx hm)
    (encScanInput_mk_budget eCtx hc hi.snd'.fst' hs hi.snd'.snd')).of_enc_eq (fun _ => rfl)

end Stack

end DescEndpointMap

/-- Operations used by a restoring descriptor endpoint test on a shared cursor. -/
structure DescriptorVisitOracle (m K : ℕ) (S R : Type) where
  /-- Read the current cursor. -/
  cursor : S → ℕ
  /-- Set the cursor for the reversible copy moves. -/
  move : ℕ → S → S
  /-- Move to a product's midpoint, returning its inverse token. -/
  left : RowCallData m → S → Option (Fin K × S)
  /-- Visit an earlier port, apply the current action to the mapped endpoint if present,
  and return to the port’s source. -/
  read : RowCallData m → DescEndpointMap m → S → R × S
  /-- Undo a successful midpoint move after the right visit. -/
  undo : RowCallData m → Fin K → S → S

/-- The state and answer laws of a restoring visit. The observation records the registers
the endpoint action may change. Cursor moves preserve that observation. -/
structure DescriptorVisitOracle.Agrees {m K : ℕ} {S R C : Type}
    (o : DescriptorVisitOracle m K S R) (lookup : RowCallData m → ℕ → Option ℕ)
    (observe : S → C) (fallback : R) (act : ℕ → C → R × C) : Prop where
  /-- Setting the cursor stores the requested position and preserves the observation. -/
  move_state : ∀ z s, (o.cursor (o.move z s), observe (o.move z s)) = (z, observe s)
  /-- The midpoint move succeeds precisely at the port's position. -/
  left_pos : ∀ r s, (o.left r s).map (fun b => o.cursor b.2) = lookup r (o.cursor s)
  /-- A successful midpoint move preserves the observation. -/
  left_state : ∀ r s token z, o.left r s = some (token, z) → observe z = observe s
  /-- A port visit applies the action at the mapped endpoint, if present. -/
  read_action : ∀ r resolve s,
    let result := o.read r resolve s
    (result.1, observe result.2) =
      ((lookup r (o.cursor s)).bind resolve.resolve).elim (fallback, observe s)
      (fun y => act y (observe s))
  /-- A port visit returns to its source. -/
  read_cursor : ∀ r resolve s, o.cursor (o.read r resolve s).2 = o.cursor s
  /-- The inverse token restores the source and preserves the observation of the right visit. -/
  undo_state : ∀ r s token z, o.left r s = some (token, z) → ∀ t, o.cursor t = o.cursor z →
    (o.cursor (o.undo r token t), observe (o.undo r token t)) = (o.cursor s, observe t)

/-- Read the source or target symbol of a copy descriptor. -/
@[expose] def DescKind.copySymbol {m : ℕ} (target : Bool) :
    DescKind (Fin (m + 1)) → Option (Fin (m + 1))
  | .copy i j => some (if target then j else i)
  | _ => none

namespace Desc

variable {m : ℕ}

private noncomputable def recursiveEndpoint (D : Desc m) (p : EstimatorParams) (τ : RowTaskData m)
    (rounds N M d P : ℕ) (σ : EnvData 3) (lookup : RowCallData m → ℕ → Option ℕ) (x : ℕ) :
    Option ℕ := do
  let first ← D.firstRowCall p τ rounds N M d P σ
  match D.kind with
  | .product => do
    let mid ← (lookup first x).filter (first.acceptsMidpoint P)
    let second ← D.secondRowCall p τ rounds N M d P σ
    lookup second mid
  | .copy i j => do
    if D.right % N ≠ 0 then none else
      let entered := copyEnter m i x
      if entered.1 then
        let parent ← lookup first entered.2
        childNat m P parent j
      else none
  | _ => if D.right % N = 0 then lookup first x else none

/-- Find a recursive descriptor's endpoint by asking for the positions of its child row ports.
An exact descriptor has no recursive endpoint. -/
noncomputable def recursiveVisit (D : Desc m) (p : EstimatorParams) (τ : RowTaskData m)
    (rounds N M d P : ℕ) (σ : EnvData 3) (lookup : RowCallData m → ℕ → Option ℕ) (x : ℕ) :
    Option ℕ := do
  let visit ← D.visitPrelude p τ M d P σ x
  (D.recursiveEndpoint p τ rounds N M d P σ lookup x).filter
    (τ.frame.terminalFits P m visit.terminalExponent visit.word σ)

/-! ### Restoring visits -/

variable {S : Type} {K : ℕ}

private def endpointMap (τ : RowTaskData m) (P : ℕ) (σ : EnvData 3)
    (v : DescVisitData) (target : Option (Fin (m + 1))) : DescEndpointMap m :=
  ⟨P, τ.frame, v.terminalExponent, v.word, σ, target⟩

private theorem endpointMap_resolve_none (τ : RowTaskData m) (P : ℕ) (σ : EnvData 3)
    (v : DescVisitData) :
    (endpointMap τ P σ v none).resolve =
      Option.guard (τ.frame.terminalFits P m v.terminalExponent v.word σ) :=
  rfl

/-- The final child lookup and the caller's terminal test. -/
structure TerminalReadCall (m : ℕ) where
  /-- The earlier row and its outgoing port. -/
  row : RowCallData m
  /-- Apply a copy target symbol if present, then test the caller's terminal mask. -/
  endpoint : DescEndpointMap m

noncomputable section
/-- Frame the earlier row call before the caller's terminal test. -/
enc_structure encTerminalReadCall : TerminalReadCall m where
  row : (encRowCallData (m := m)), endpoint : (encDescEndpointMap (m := m))
end

/-- Enter the parent of an admissible copy descriptor through its source symbol. -/
noncomputable def copyVisitEntry (D : Desc m) (p : EstimatorParams) (τ : RowTaskData m)
    (rounds N M d P : ℕ) (σ : EnvData 3) (x : ℕ) : Bool × ℕ :=
  match D.kind with
  | .copy i _ =>
    if D.right % N = 0 && (D.visitPrelude p τ M d P σ x).isSome &&
      (D.firstRowCall p τ rounds N M d P σ).isSome then copyEnter m i x
    else (false, x)
  | _ => (false, x)

/-- Entering a copy either preserves the source or takes its parent in the field range. -/
theorem copyVisitEntry_cursor_lt (D : Desc m) (p : EstimatorParams) (τ : RowTaskData m)
    (rounds N M d P : ℕ) (σ : EnvData 3) {x : ℕ} (hx : x < P) :
    (D.copyVisitEntry p τ rounds N M d P σ x).2 < P := by
  unfold copyVisitEntry
  split
  · split
    · exact copyEnter_cursor_le.trans_lt hx
    · exact hx
  · exact hx

/-- Reconstruct the final child lookup without the original cursor. Use the right lookup
of a product and the first lookup of any single-child descriptor. -/
noncomputable def terminalReadCall (D : Desc m) (p : EstimatorParams) (τ : RowTaskData m)
    (rounds N M d P : ℕ) (σ : EnvData 3) : Option (TerminalReadCall m) := do
  let v ← D.visitContext p τ M d P σ
  let r ← if D.kind = .product then D.secondRowCall p τ rounds N M d P σ
    else D.firstRowCall p τ rounds N M d P σ
  some ⟨r, endpointMap τ P σ v (DescKind.copySymbol true D.kind)⟩

/-- On a nonproduct line the final terminal look-up uses the selected first row. -/
theorem terminalReadCall_row_of_firstRowCall (D : Desc m) (p : EstimatorParams)
    (τ : RowTaskData m) (rounds N M d P : ℕ) (σ : EnvData 3)
    {r : RowCallData m} (kind : D.kind ≠ .product)
    (h : D.firstRowCall p τ rounds N M d P σ = some r) :
    (D.terminalReadCall p τ rounds N M d P σ).map TerminalReadCall.row = some r := by
  obtain ⟨visit, hv⟩ := Option.isSome_iff_exists.mp
    (D.visitContext_isSome_of_firstRowCall p τ rounds N M d P σ h)
  simp [terminalReadCall, hv, kind, h]

/-- The final endpoint map retains the supplied field modulus. -/
theorem terminalReadCall_modulus (D : Desc m) (p : EstimatorParams) (τ : RowTaskData m)
    (rounds N M d P : ℕ) (σ : EnvData 3) {r : TerminalReadCall m}
    (h : D.terminalReadCall p τ rounds N M d P σ = some r) : r.endpoint.modulus = P := by
  obtain ⟨visit, _, hrow⟩ := Option.bind_eq_some_iff.mp h
  split at hrow <;>
    obtain ⟨row, _, he⟩ := Option.bind_eq_some_iff.mp hrow <;>
      cases he <;> rfl

private theorem terminalReadCall_row_cases (D : Desc m) (p : EstimatorParams) (τ : RowTaskData m)
    (rounds N M d P : ℕ) (σ : EnvData 3) {r : TerminalReadCall m}
    (h : D.terminalReadCall p τ rounds N M d P σ = some r) :
    D.firstRowCall p τ rounds N M d P σ = some r.row ∨
      D.secondRowCall p τ rounds N M d P σ = some r.row := by
  obtain ⟨v, _, hrow⟩ := Option.bind_eq_some_iff.mp h
  split at hrow
  · obtain ⟨_, hr, he⟩ := Option.bind_eq_some_iff.mp hrow
    cases he
    exact Or.inr hr
  · obtain ⟨_, hr, he⟩ := Option.bind_eq_some_iff.mp hrow
    cases he
    exact Or.inl hr

/-- Every final child lookup reduces the table clock by at least the group's slack. -/
theorem terminalReadCall_budget_add_slack_le (D : Desc m) (p : EstimatorParams) (τ : RowTaskData m)
    (rounds N M d P : ℕ) (σ : EnvData 3) {r : TerminalReadCall m}
    (h : D.terminalReadCall p τ rounds N M d P σ = some r) : r.row.clock + d ≤ M := by
  rcases terminalReadCall_row_cases D p τ rounds N M d P σ h with hr | hr
  · exact D.firstRowCall_budget_add_slack_le p τ rounds N M d P σ hr
  · exact D.secondRowCall_budget_add_slack_le p τ rounds N M d P σ hr

/-- The clock spent by a final lookup covers growth of the largest exponent and, at the
frame rate, growth of the encoded frame cost. -/
theorem terminalReadCall_growth_add_clock_le (D : Desc m) (p : EstimatorParams)
    (τ : RowTaskData m) (rounds N M d P : ℕ) (σ : EnvData 3) {r : TerminalReadCall m}
    (hoff : D.offset < 2 * d) (h : D.terminalReadCall p τ rounds N M d P σ = some r) :
    r.row.task.maxExponent + r.row.clock ≤ τ.maxExponent + M ∧
      r.row.task.frameCost + RowTaskData.frameRate m * r.row.clock ≤
        τ.frameCost + RowTaskData.frameRate m * M := by
  have hg := (terminalReadCall_row_cases D p τ rounds N M d P σ h).elim
    (D.firstRowCall_growth_le p τ rounds N M d P σ hoff)
    (D.secondRowCall_growth_le p τ rounds N M d P σ hoff)
  obtain ⟨he, hf⟩ := hg
  have hclock := D.terminalReadCall_budget_add_slack_le p τ rounds N M d P σ h
  have hb := Nat.mul_le_mul_left (RowTaskData.frameRate m) hclock
  rw [Nat.mul_add] at hb
  exact ⟨by omega, by omega⟩

/-- The final lookup stores the moved environment as canonical field representatives. -/
theorem terminalReadCall_environment (D : Desc m) (p : EstimatorParams) (τ : RowTaskData m)
    (rounds N M d : ℕ) {P : ℕ} [Fact P.Prime] (σ : Environment P 3) {r : TerminalReadCall m}
    (h : D.terminalReadCall p τ rounds N M d P (ofEnv σ) = some r) :
    ∃ σ' : Environment P 3, r.row.environment = ofEnv σ' := by
  rcases terminalReadCall_row_cases D p τ rounds N M d P (ofEnv σ) h with hr | hr
  · exact D.firstRowCall_environment p τ rounds N M d σ hr
  · exact D.secondRowCall_environment p τ rounds N M d σ hr

/-- A final lookup uses a numbered port below the positive port cap. -/
theorem terminalReadCall_port_lt (D : Desc m) (p : EstimatorParams) (τ : RowTaskData m)
    (rounds N M d P : ℕ) (σ : EnvData 3) {r : TerminalReadCall m}
    (hN : 0 < N) (h : D.terminalReadCall p τ rounds N M d P σ = some r) : r.row.port < N := by
  rcases terminalReadCall_row_cases D p τ rounds N M d P σ h with hr | hr
  · rw [D.firstRowCall_port p τ rounds N M d P σ hr]
    exact Nat.mod_lt _ hN
  · rw [D.secondRowCall_port p τ rounds N M d P σ hr]
    exact Nat.mod_lt _ hN

/-- Final lookups preserve the common upper bound on kind depth. -/
theorem terminalReadCall_depth_le (D : Desc m) (p : EstimatorParams) (τ : RowTaskData m)
    (rounds N M d P bound : ℕ) (σ : EnvData 3) {r : TerminalReadCall m}
    (hbase : 20 + 8 * rounds ≤ bound) (hkind : τ.kind.depth rounds ≤ bound)
    (h : D.terminalReadCall p τ rounds N M d P σ = some r) :
    r.row.task.kind.depth rounds ≤ bound := by
  rcases terminalReadCall_row_cases D p τ rounds N M d P σ h with hr | hr
  · exact D.firstRowCall_depth_le p τ rounds N M d P bound σ hbase hkind hr
  · rw [D.secondRowCall_kind p τ rounds N M d P σ hr, RowKind.depth]
    omega

/-- Restore a copy visit's source from the current parent cursor and the descriptor. -/
def copyVisitRestore (D : Desc m) (P x : ℕ) : ℕ :=
  match D.kind with
  | .copy i _ => (copyComplete m P i x).2
  | _ => x

/-- Restoring a copy source preserves the field range. -/
theorem copyVisitRestore_cursor_lt (D : Desc m) {P x : ℕ} (hx : x < P) :
    D.copyVisitRestore P x < P := by
  unfold copyVisitRestore
  split
  · exact copyComplete_cursor_lt hx
  · exact hx

section Space

variable {α : Type} {enc : α ↪ List Bool} {B : α → ℕ} {D : α → Desc m}
  {τ : α → RowTaskData m} {M d P x roof : α → ℕ} {σ : α → EnvData 3}

private theorem budget_makeTerminalReadCall {visit : α → Option DescVisitData}
    {row : α → Option (RowCallData m)} {target : α → Option (Fin (m + 1))}
    (hv : ComputableInSpace visit enc (encOption encDescVisitData) B)
    (hr : ComputableInSpace row enc (encOption encRowCallData) B)
    (ht : ComputableInSpace target enc (encOption (encFinite (Fin (m + 1)))) B)
    (hτ : ComputableInSpace τ enc encRowTaskData B)
    (hP : ComputableInSpace P enc encNat B) (hσ : ComputableInSpace σ enc (encEnvData 3) B) :
    ComputableInSpace (fun a => do
      let v ← visit a
      let r ← row a
      some ⟨r, endpointMap (τ a) (P a) (σ a) v (target a)⟩) enc
        (encOption encTerminalReadCall) B := by
  have hvisit := budget_optionGetD ⟨0, 0, [], default⟩ hv
  have hrow := budget_optionGetD ⟨⟨⟨0, 1, 0, 0, 0, [], []⟩, 0, .bin, false⟩,
    0, default, 0⟩ hr
  have hmap := encDescEndpointMap_mk_budget hP (encRowTaskData_frame_budget hτ)
    (encDescVisitData_terminalExponent_budget hvisit) (encDescVisitData_word_budget hvisit) hσ ht
  refine (budget_ite (budget_boolAnd (budget_optionIsSome hv) (budget_optionIsSome hr))
    (budget_optionSome (encTerminalReadCall_mk_budget hrow hmap))
    (budget_const none)).of_enc_eq fun a => ?_
  cases he : visit a <;> cases hf : row a <;> simp_all [endpointMap]

private theorem budget_copySymbol (target : Bool) (hD : ComputableInSpace D enc encDesc B) :
    ComputableInSpace (fun a => DescKind.copySymbol target (D a).kind) enc
      (encOption (encFinite (Fin (m + 1)))) B :=
  budget_finite (DescKind.copySymbol target) (encDesc_kind_budget hD)

/-- Enter the parent using the runtime roof and the current cursor. -/
theorem budget_copyVisitEntry (p : EstimatorParams) (rounds N : ℕ)
    (hD : ComputableInSpace D enc encDesc B) (hτ : ComputableInSpace τ enc encRowTaskData B)
    (hM : ComputableInSpace M enc encNat B) (hd : ComputableInSpace d enc encNat B) (hs : d ≼ B)
    (hP : ComputableInSpace P enc encNat B) (hσ : ComputableInSpace σ enc (encEnvData 3) B)
    (hx : ComputableInSpace x enc encNat B) (hroof : ComputableInSpace roof enc encNat B) :
    ComputableInSpace (fun a => (D a).copyVisitEntry {p with roof := roof a} (τ a)
      rounds N (M a) (d a) (P a) (σ a) (x a)) enc encCopyMove B := by
  have hi := budget_copySymbol false hD
  have hp := budget_descVisitPrelude p hD hτ hM hd hs hP hσ hx hroof
  have hr := budget_firstRowCall p rounds N hD hτ hM hd hs hP hσ hroof
  have hn := budget_natEq (budget_natMod (encDesc_right_budget hD) (budget_const N))
    (budget_const 0)
  refine (budget_ite (budget_boolAnd (budget_optionIsSome hi)
    (budget_boolAnd (budget_boolAnd hn (budget_optionIsSome hp)) (budget_optionIsSome hr)))
    (budget_copyEnter m hx (budget_optionGetD 0 hi))
    (budget_prod (budget_const false) hx)).of_enc_eq fun a => ?_
  cases hk : (D a).kind <;> simp [copyVisitEntry, DescKind.copySymbol, hk]

/-- Reconstruct the lower call and terminal test in the common register budget. The reconstructed
records are temporary and can be discarded before the child executes. -/
theorem budget_terminalReadCall (p : EstimatorParams) (rounds N : ℕ)
    (hD : ComputableInSpace D enc encDesc B) (hτ : ComputableInSpace τ enc encRowTaskData B)
    (hM : ComputableInSpace M enc encNat B) (hd : ComputableInSpace d enc encNat B) (hs : d ≼ B)
    (hP : ComputableInSpace P enc encNat B) (hσ : ComputableInSpace σ enc (encEnvData 3) B)
    (hroof : ComputableInSpace roof enc encNat B) :
    ComputableInSpace (fun a => (D a).terminalReadCall {p with roof := roof a} (τ a)
      rounds N (M a) (d a) (P a) (σ a)) enc (encOption encTerminalReadCall) B := by
  have hj := budget_copySymbol true hD
  have hctx := budget_descVisitContext p hD hτ hM hd hs hP hσ hroof
  have hprod := budget_finite (encC := encBool)
    (fun c : DescKind (Fin (m + 1)) => decide (c = .product)) (encDesc_kind_budget hD)
  have hr := budget_ite hprod (budget_secondRowCall p rounds N hD hτ hM hd hs hP hσ hroof)
    (budget_firstRowCall p rounds N hD hτ hM hd hs hP hσ hroof)
  refine (budget_makeTerminalReadCall hctx hr hj hτ hP hσ).of_enc_eq fun a => ?_
  by_cases hk : (D a).kind = .product <;> simp [terminalReadCall, hk]

/-- Restore the source cursor within the common register budget. -/
theorem budget_copyVisitRestore (hD : ComputableInSpace D enc encDesc B)
    (hP : ComputableInSpace P enc encNat B) (hx : ComputableInSpace x enc encNat B) :
    ComputableInSpace (fun a => (D a).copyVisitRestore (P a) (x a)) enc encNat B := by
  have hi := budget_copySymbol false hD
  refine (budget_ite (budget_optionIsSome hi)
    (budget_copyComplete m hP hx (budget_optionGetD 0 hi)).snd' hx).of_enc_eq fun a => ?_
  cases hk : (D a).kind <;> simp [copyVisitRestore, DescKind.copySymbol, hk]

end Space

/-- The answers to a copy visit. Only the read needs an earlier row port operation. -/
noncomputable def copyVisitOracle {R : Type} (fallback : R)
    (D : Desc m) (p : EstimatorParams) (τ : RowTaskData m)
    (rounds N M d P : ℕ) (σ : EnvData 3) (cursor : S → ℕ) (move : ℕ → S → S)
    (read : RowCallData m → DescEndpointMap m → S → R × S) :
    CopyParentRead.Request → S → CopyParentRead.Answer R × S :=
  CopyParentRead.oracle
    (fun s =>
      let (accepted, x) := D.copyVisitEntry p τ rounds N M d P σ (cursor s)
      (accepted, if accepted then move x s else s))
    (fun s =>
      if (DescKind.copySymbol true D.kind).isSome then
        (D.terminalReadCall p τ rounds N M d P σ).elim (fallback, s)
          (fun r => read r.row r.endpoint s)
      else (fallback, s))
    (fun s => move (D.copyVisitRestore P (cursor s)) s)

/-- A copy read uses the final child of a copy descriptor when present. -/
theorem copyVisitOracle_read {R : Type} (fallback : R)
    (D : Desc m) (p : EstimatorParams) (τ : RowTaskData m)
    (rounds N M d P : ℕ) (σ : EnvData 3) (cursor : S → ℕ) (move : ℕ → S → S)
    (read : RowCallData m → DescEndpointMap m → S → R × S) (s : S) :
    D.copyVisitOracle fallback p τ rounds N M d P σ cursor move read .read s =
      ((match D.kind with
        | .copy _ _ => D.terminalReadCall p τ rounds N M d P σ
        | _ => none).elim (fallback, s)
          (fun r => read r.row r.endpoint s)).map Sum.inr id := by
  cases h : D.kind <;> simp [copyVisitOracle, CopyParentRead.oracle_read, DescKind.copySymbol, h]

/-- Entering and restoring a copy descriptor use only the local cursor operations. -/
theorem copyVisitOracle_local {R : Type} (fallback : R)
    (D : Desc m) (p : EstimatorParams) (τ : RowTaskData m)
    (rounds N M d P : ℕ) (σ : EnvData 3) (cursor : S → ℕ) (move : ℕ → S → S)
    (read : RowCallData m → DescEndpointMap m → S → R × S) (s : S) :
    let r := D.copyVisitEntry p τ rounds N M d P σ (cursor s)
    D.copyVisitOracle fallback p τ rounds N M d P σ cursor move read .enter s =
      (.inl r.1, if r.1 then move r.2 s else s) ∧
    D.copyVisitOracle fallback p τ rounds N M d P σ cursor move read .restore s =
      (.inl true, move (D.copyVisitRestore P (cursor s)) s) := by
  dsimp only [copyVisitOracle]
  exact CopyParentRead.oracle_local _ _ _ _

/-- Enter a copy's source parent, visit the lower row port there, and restore the cursor.
The lower visit checks the target symbol and terminal word at the child's destination. -/
private noncomputable def restoringCopyVisit {R : Type} [Finite R] (fallback : R)
    (D : Desc m) (p : EstimatorParams) (τ : RowTaskData m)
    (rounds N M d P : ℕ) (σ : EnvData 3) (cursor : S → ℕ) (move : ℕ → S → S)
    (read : RowCallData m → DescEndpointMap m → S → R × S) (s : S) : R × S :=
  ((CopyParentRead.proc fallback).script ()).run
    (D.copyVisitOracle fallback p τ rounds N M d P σ cursor move read) s

/-- The source of a product must pass the descriptor's source and spectator tests. -/
noncomputable def productVisitSource (D : Desc m) (p : EstimatorParams) (τ : RowTaskData m)
    (M d P : ℕ) (σ : EnvData 3) (x : ℕ) : Bool :=
  decide (D.kind = .product) && (D.visitPrelude p τ M d P σ x).isSome

/-- The midpoint test uses the left lookup's frame and moved environment. -/
def productVisitMidpoint (first : Option (RowCallData m)) (P x : ℕ) : Bool :=
  first.any (·.acceptsMidpoint P x)

section LocalSpace

variable {α : Type} {enc : α ↪ List Bool} {B : α → ℕ} {D : α → Desc m}
  {τ : α → RowTaskData m} {M d P x roof : α → ℕ} {σ : α → EnvData 3}

/-- The stored descriptor's source test fits in the common register budget. -/
theorem budget_productVisitSource (p : EstimatorParams)
    (hD : ComputableInSpace D enc encDesc B) (hτ : ComputableInSpace τ enc encRowTaskData B)
    (hM : ComputableInSpace M enc encNat B) (hd : ComputableInSpace d enc encNat B) (hs : d ≼ B)
    (hP : ComputableInSpace P enc encNat B) (hσ : ComputableInSpace σ enc (encEnvData 3) B)
    (hx : ComputableInSpace x enc encNat B) (hroof : ComputableInSpace roof enc encNat B) :
    ComputableInSpace (fun a =>
      (D a).productVisitSource {p with roof := roof a} (τ a) (M a) (d a) (P a) (σ a) (x a))
      enc encBool B :=
  budget_boolAnd
    (budget_finite (fun k : DescKind (Fin (m + 1)) => decide (k = .product))
      (encDesc_kind_budget hD))
    (budget_optionIsSome (budget_descVisitPrelude p hD hτ hM hd hs hP hσ hx hroof))

/-- Check the left lookup's midpoint when present, with no row operation. -/
theorem budget_productVisitMidpoint {first : α → Option (RowCallData m)}
    (hf : ComputableInSpace first enc (encOption encRowCallData) B)
    (hP : ComputableInSpace P enc encNat B) (hx : ComputableInSpace x enc encNat B) :
    ComputableInSpace (fun a => productVisitMidpoint (first a) (P a) (x a)) enc encBool B := by
  let empty : RowCallData m := ⟨⟨⟨0, 1, 0, 0, 0, [], []⟩, 0, .bin, false⟩, 0, default, 0⟩
  refine (budget_boolAnd (budget_optionIsSome hf)
    (budget_acceptsMidpoint (budget_optionGetD empty hf) hP hx)).of_enc_eq fun a => ?_
  cases first a <;> simp [productVisitMidpoint]

end LocalSpace

/-- The paired midpoint lookup is defined only for product descriptors. -/
@[expose] noncomputable def productLeftCall (D : Desc m) (p : EstimatorParams)
    (τ : RowTaskData m) (rounds N M d P : ℕ) (σ : EnvData 3) : Option (RowCallData m) :=
  if D.kind = .product then D.firstRowCall p τ rounds N M d P σ else none

/-- A present paired lookup is the descriptor's first child. -/
theorem productLeftCall_eq_some (D : Desc m) (p : EstimatorParams) (τ : RowTaskData m)
    (rounds N M d P : ℕ) (σ : EnvData 3) {r : RowCallData m}
    (h : D.productLeftCall p τ rounds N M d P σ = some r) :
    D.firstRowCall p τ rounds N M d P σ = some r := by
  unfold productLeftCall at h
  split at h
  · exact h
  · cases h

/-- Interpret the finite requests of a product descriptor. The right visit runs the
terminal check at its endpoint, using the original environment. The callbacks supply the
two child row operations and the inverse of the left move. -/
noncomputable def productVisitOracle {R : Type} (fallback : R)
    (D : Desc m) (p : EstimatorParams) (τ : RowTaskData m)
    (rounds N M d P : ℕ) (σ : EnvData 3) (cursor : S → ℕ)
    (left : RowCallData m → S → Option (Fin K × S))
    (right : RowCallData m → DescEndpointMap m → S → R × S)
    (undo : RowCallData m → Fin K → S → S) :
    ProductVisit.Request K → S → ProductVisit.Answer K R × S :=
  let first := D.productLeftCall p τ rounds N M d P σ
  let source s := D.productVisitSource p τ M d P σ (cursor s)
  let midpoint s := productVisitMidpoint (D.firstRowCall p τ rounds N M d P σ) P (cursor s)
  let goRight s :=
    if D.kind = .product then
      (D.terminalReadCall p τ rounds N M d P σ).elim (fallback, s)
        (fun r => right r.row r.endpoint s)
    else (fallback, s)
  ProductVisit.oracle source (fun s => first.bind fun r => left r s) midpoint goRight
    (fun token s => first.elim s fun r => undo r token s)

/-- Both midpoint motions use the same first row lookup. With no lookup the cursor
and shared state stay put in either direction. -/
theorem productVisitOracle_motion {R : Type} (fallback : R)
    (D : Desc m) (p : EstimatorParams) (τ : RowTaskData m)
    (rounds N M d P : ℕ) (σ : EnvData 3) (cursor : S → ℕ)
    (left : RowCallData m → S → Option (Fin K × S))
    (right : RowCallData m → DescEndpointMap m → S → R × S)
    (undo : RowCallData m → Fin K → S → S) (inverse : Option (Fin K)) (s : S) :
    let first := D.productLeftCall p τ rounds N M d P σ
    D.productVisitOracle fallback p τ rounds N M d P σ cursor left right undo
        (inverse.elim .left .undo) s =
      inverse.elim
        ((first.bind (fun r => left r s)).elim (.inr (.inl false), s)
          (fun (token, z) => (.inl token, z)))
        (fun token => (.inr (.inl false), first.elim s (fun r => undo r token s))) :=
  ProductVisit.oracle_motion _ _ _ _ _ inverse s

/-- The right request uses the final child of a product descriptor when present. -/
theorem productVisitOracle_right {R : Type} (fallback : R)
    (D : Desc m) (p : EstimatorParams) (τ : RowTaskData m)
    (rounds N M d P : ℕ) (σ : EnvData 3) (cursor : S → ℕ)
    (left : RowCallData m → S → Option (Fin K × S))
    (right : RowCallData m → DescEndpointMap m → S → R × S)
    (undo : RowCallData m → Fin K → S → S) (s : S) :
    D.productVisitOracle fallback p τ rounds N M d P σ cursor left right undo .right s =
      ((if D.kind = .product then D.terminalReadCall p τ rounds N M d P σ else none).elim
        (fallback, s) (fun r => right r.row r.endpoint s)).map (fun b => .inr (.inr b)) id := by
  by_cases hk : D.kind = .product <;> simp [productVisitOracle, ProductVisit.oracle_right, hk]

/-- The product's source and midpoint requests leave the cursor alone. -/
theorem productVisitOracle_local {R : Type} (fallback : R)
    (D : Desc m) (p : EstimatorParams) (τ : RowTaskData m)
    (rounds N M d P : ℕ) (σ : EnvData 3) (cursor : S → ℕ)
    (left : RowCallData m → S → Option (Fin K × S))
    (right : RowCallData m → DescEndpointMap m → S → R × S)
    (undo : RowCallData m → Fin K → S → S) (s : S) :
    D.productVisitOracle fallback p τ rounds N M d P σ cursor left right undo .source s =
      (.inr (.inl (D.productVisitSource p τ M d P σ (cursor s))), s) ∧
    D.productVisitOracle fallback p τ rounds N M d P σ cursor left right undo .midpoint s =
      (.inr (.inl (productVisitMidpoint (D.firstRowCall p τ rounds N M d P σ) P (cursor s))), s) :=
  by
    unfold productVisitOracle
    exact ProductVisit.oracle_local _ _ _ _ _ _

/-- Reconstruct the child call for a preparation, direct or negative line after checking its
source and unused right port. These lines delegate without moving the caller's cursor. -/
noncomputable def singleVisitCall (D : Desc m) (p : EstimatorParams) (τ : RowTaskData m)
    (rounds N M d P : ℕ) (σ : EnvData 3) (x : ℕ) : Option (TerminalReadCall m) := do
  let v ← D.visitPrelude p τ M d P σ x
  let r ← D.singlePortCall p τ rounds N M d P σ
  some ⟨r, endpointMap τ P σ v none⟩

/-- The first and only child is selected using the local tests and current cursor. -/
theorem budget_singleVisitCall {α : Type} {enc : α ↪ List Bool} {B : α → ℕ} (p : EstimatorParams)
    (rounds N : ℕ) {D : α → Desc m} {τ : α → RowTaskData m} {M d P x roof : α → ℕ}
    {σ : α → EnvData 3}
    (hD : ComputableInSpace D enc encDesc B) (hτ : ComputableInSpace τ enc encRowTaskData B)
    (hM : ComputableInSpace M enc encNat B) (hd : ComputableInSpace d enc encNat B) (hs : d ≼ B)
    (hP : ComputableInSpace P enc encNat B) (hσ : ComputableInSpace σ enc (encEnvData 3) B)
    (hx : ComputableInSpace x enc encNat B) (hroof : ComputableInSpace roof enc encNat B) :
    ComputableInSpace (fun a => (D a).singleVisitCall {p with roof := roof a} (τ a)
      rounds N (M a) (d a) (P a) (σ a) (x a)) enc (encOption encTerminalReadCall) B := by
  have hp := budget_descVisitPrelude p hD hτ hM hd hs hP hσ hx hroof
  have hr := budget_singlePortCall p rounds N hD hτ hM hd hs hP hσ hroof
  exact budget_makeTerminalReadCall hp hr (budget_const none) hτ hP hσ

/-- A single-child descriptor tail-calls its child after the local source and port checks. -/
noncomputable def singleTerminal {R : Type} (fallback : R)
    (D : Desc m) (p : EstimatorParams) (τ : RowTaskData m)
    (rounds N M d P : ℕ) (σ : EnvData 3) (cursor : S → ℕ)
    (read : RowCallData m → DescEndpointMap m → S → R × S) (s : S) : R × S :=
  (D.singleVisitCall p τ rounds N M d P σ (cursor s)).elim (fallback, s)
    (fun r => read r.row r.endpoint s)

/-- Separate the source test from the last delegation of a single-child line. The source
test leaves the cursor in place. The final request reconstructs the child from the descriptor
and caller's registers alone. -/
noncomputable def singleVisitOracle {R : Type} (fallback : R)
    (D : Desc m) (p : EstimatorParams) (τ : RowTaskData m)
    (rounds N M d P : ℕ) (σ : EnvData 3) (cursor : S → ℕ)
    (read : RowCallData m → DescEndpointMap m → S → R × S) :
    CopyParentRead.Request → S → CopyParentRead.Answer R × S :=
  CopyParentRead.oracle
    (fun s => ((D.singleVisitCall p τ rounds N M d P σ (cursor s)).isSome, s))
    (fun s =>
      if D.kind.readsSinglePort then
        (D.terminalReadCall p τ rounds N M d P σ).elim (fallback, s)
          (fun r => read r.row r.endpoint s)
      else (fallback, s))
    id

/-- A single-child read uses the final child of a single-port descriptor when present. -/
theorem singleVisitOracle_read {R : Type} (fallback : R)
    (D : Desc m) (p : EstimatorParams) (τ : RowTaskData m)
    (rounds N M d P : ℕ) (σ : EnvData 3) (cursor : S → ℕ)
    (read : RowCallData m → DescEndpointMap m → S → R × S) (s : S) :
    D.singleVisitOracle fallback p τ rounds N M d P σ cursor read .read s =
      ((if D.kind.readsSinglePort then D.terminalReadCall p τ rounds N M d P σ else none).elim
        (fallback, s) (fun r => read r.row r.endpoint s)).map Sum.inr id := by
  by_cases hk : D.kind.readsSinglePort <;>
    simp [singleVisitOracle, CopyParentRead.oracle_read, hk]

/-- A single-child descriptor uses a source guard and leaves its cursor alone locally. -/
theorem singleVisitOracle_local {R : Type} (fallback : R)
    (D : Desc m) (p : EstimatorParams) (τ : RowTaskData m)
    (rounds N M d P : ℕ) (σ : EnvData 3) (cursor : S → ℕ)
    (read : RowCallData m → DescEndpointMap m → S → R × S) (s : S) :
    D.singleVisitOracle fallback p τ rounds N M d P σ cursor read .enter s =
      (.inl (D.singleVisitCall p τ rounds N M d P σ (cursor s)).isSome, s) ∧
    D.singleVisitOracle fallback p τ rounds N M d P σ cursor read .restore s = (.inl true, s) :=
  CopyParentRead.oracle_local _ _ _ _

/-- The source guard and final request implement single-child terminal delegation. The
original source is already the child's source. -/
theorem singleTerminal_runsTo {R : Type} [Finite R] (fallback : R)
    (D : Desc m) (p : EstimatorParams) (τ : RowTaskData m)
    (rounds N M d P : ℕ) (σ : EnvData 3) (cursor : S → ℕ)
    (read : RowCallData m → DescEndpointMap m → S → R × S) (s : S) :
    let k := CopyParentRead.proc fallback (fun _ => false)
    k.raw.RunsTo () (D.singleVisitOracle fallback p τ rounds N M d P σ cursor read)
      (k.start (), none) s (D.singleTerminal fallback p τ rounds N M d P σ cursor read s) := by
  have hr := (CopyParentRead.proc fallback (fun _ => false)).runsTo_raw ()
    (D.singleVisitOracle fallback p τ rounds N M d P σ cursor read) s
  suffices he : ((CopyParentRead.proc fallback (fun _ => false)).script ()).run
      (D.singleVisitOracle fallback p τ rounds N M d P σ cursor read) s =
      D.singleTerminal fallback p τ rounds N M d P σ cursor read s by simpa only [he] using hr
  rw [singleVisitOracle, CopyParentRead.run_proc_if, singleTerminal]
  cases hv : D.visitPrelude p τ M d P σ (cursor s) with
  | none => simp [singleVisitCall, hv]
  | some v =>
    have hc := D.visitContext_eq_some_of_visitPrelude hv
    by_cases hk : D.kind.readsSinglePort
    · have hkind := D.kind.readsSinglePort_iff.mp hk
      have hprod : D.kind ≠ .product := by rcases hkind with h | h | h <;> simp [h]
      have hcopy : DescKind.copySymbol true D.kind = none := by
        rcases hkind with h | h | h <;> rw [h] <;> rfl
      by_cases hp : D.right % N = 0 <;> cases hf : D.firstRowCall p τ rounds N M d P σ <;>
        simp [singleVisitCall, singlePortCall_eq, hk, terminalReadCall, hprod, hcopy, hv, hc,
          hp, hf]
    · simp [singleVisitCall, singlePortCall_eq, hv, hk]

/-- On a preparation, direct or negative line, the guarded child gives the recursive endpoint
and applies the enclosing checks. Rejection leaves the caller's cursor at the source. -/
theorem singleTerminal_eq_recursiveVisit (D : Desc m) (p : EstimatorParams) (τ : RowTaskData m)
    (rounds N M d P : ℕ) (σ : EnvData 3)
    (lookup : RowCallData m → ℕ → Option ℕ)
    (finish : ℕ → Option ℕ)
    (advance : RowCallData m → DescEndpointMap m → ℕ → Bool × ℕ)
    (hadvance : ∀ row resolve y, advance row resolve y =
      (((lookup row y).bind resolve.resolve).bind finish).elim (false, y) (fun z => (true, z)))
    (hk : D.kind.readsSinglePort) (x : ℕ) :
    D.singleTerminal false p τ rounds N M d P σ id advance x =
      ((D.recursiveVisit p τ rounds N M d P σ lookup x).bind finish).elim
        (false, x) (fun y => (true, y)) := by
  have he (v : DescVisitData) (r : RowCallData m) :
      advance r (endpointMap τ P σ v none) x =
        (((lookup r x).filter (τ.frame.terminalFits P m v.terminalExponent v.word σ)).bind
          finish).elim (false, x) (fun y => (true, y)) := by
    rw [hadvance, endpointMap_resolve_none, Option.bind_guard]
  cases hv : D.visitPrelude p τ M d P σ x with
  | none => simp [singleTerminal, singleVisitCall, recursiveVisit, hv]
  | some v =>
    have hkind := D.kind.readsSinglePort_iff.mp hk
    cases hr : D.firstRowCall p τ rounds N M d P σ <;>
      by_cases hp : D.right % N = 0 <;> rcases hkind with h | h | h <;>
      simp [singleTerminal, singleVisitCall, singlePortCall_eq, recursiveVisit, recursiveEndpoint,
        h, hv, hr, hp, he]

/-- Run the endpoint action for a recursive descriptor. The copy branch presents the
completed child vertex to the action, and a product reverses its midpoint move. -/
noncomputable def restoringVisit {R : Type} [Fintype R] (fallback : R)
    (D : Desc m) (p : EstimatorParams) (τ : RowTaskData m)
    (rounds N M d P : ℕ) (σ : EnvData 3) (o : DescriptorVisitOracle m K S R) (s : S) :
    R × S :=
  match D.kind with
  | .exact => (fallback, s)
  | .copy _ _ => D.restoringCopyVisit fallback p τ rounds N M d P σ o.cursor o.move o.read s
  | .product =>
    ((ProductVisit.proc K fallback).script ()).run
      (D.productVisitOracle fallback p τ rounds N M d P σ o.cursor o.left o.read o.undo) s
  | _ => D.singleTerminal fallback p τ rounds N M d P σ o.cursor o.read s

/-- The raw copy procedure executes the restoring visit using a finite phase and request.
The row call and terminal test are reconstructed by its read operation. -/
theorem copyVisit_runsTo {R : Type} [Fintype R] (fallback : R)
    (D : Desc m) (p : EstimatorParams) (τ : RowTaskData m)
    (rounds N M d P : ℕ) (σ : EnvData 3) (o : DescriptorVisitOracle m K S R) (s : S)
    {i j : Fin (m + 1)} (hk : D.kind = .copy i j) :
    let k := CopyParentRead.proc fallback
    k.raw.RunsTo () (D.copyVisitOracle fallback p τ rounds N M d P σ o.cursor o.move o.read)
      (k.start (), none) s (D.restoringVisit fallback p τ rounds N M d P σ o s) := by
  rw [restoringVisit, hk, restoringCopyVisit]
  exact (CopyParentRead.proc fallback).runsTo_raw () _ s

/-- The native single-child stages implement the restoring visit using the child's reply. -/
theorem singleVisit_runsTo {R : Type} [Fintype R] (fallback : R)
    (D : Desc m) (p : EstimatorParams) (τ : RowTaskData m)
    (rounds N M d P : ℕ) (σ : EnvData 3) (o : DescriptorVisitOracle m K S R) (s : S)
    (hk : D.kind.readsSinglePort) :
    let k := CopyParentRead.proc fallback (fun _ => false)
    k.raw.RunsTo () (D.singleVisitOracle fallback p τ rounds N M d P σ o.cursor o.read)
      (k.start (), none) s (D.restoringVisit fallback p τ rounds N M d P σ o s) := by
  have hr := D.singleTerminal_runsTo fallback p τ rounds N M d P σ o.cursor o.read s
  rcases D.kind.readsSinglePort_iff.mp hk with h | h | h <;> simpa only [restoringVisit, h] using hr

/-- The native product procedure implements the restoring visit with its returned inverse port. -/
theorem productVisit_runsTo {R : Type} [Fintype R] (fallback : R)
    (D : Desc m) (p : EstimatorParams) (τ : RowTaskData m)
    (rounds N M d P : ℕ) (σ : EnvData 3) (o : DescriptorVisitOracle m K S R) (s : S)
    (hk : D.kind = .product) :
    let k := ProductVisit.proc K fallback
    k.raw.RunsTo () (D.productVisitOracle fallback p τ rounds N M d P σ o.cursor o.left o.read
      o.undo) (k.start (), none) s (D.restoringVisit fallback p τ rounds N M d P σ o s) := by
  rw [restoringVisit, hk]
  exact (ProductVisit.proc K fallback).runsTo_raw () _ s

/-- Follow a copy line to its terminal cursor. The child operation applies the supplied
endpoint map at its terminal, and returns to the source parent if the endpoint is absent
or the map rejects it. Only a rejected child triggers the source-symbol restoration. -/
noncomputable def copyTerminal (D : Desc m) (p : EstimatorParams) (τ : RowTaskData m)
    (rounds N M d P : ℕ) (σ : EnvData 3)
    (advance : RowCallData m → DescEndpointMap m → ℕ → Bool × ℕ) (x : ℕ) : Bool × ℕ :=
  ((CopyParentRead.proc false (!·)).script ()).run
    (D.copyVisitOracle false p τ rounds N M d P σ id (fun y _ => y) advance) x

/-- The native copy phases realize the terminal operation with a Boolean reply. The frame
contains neither the source cursor nor the reconstructed child call. -/
theorem copyTerminal_runsTo (D : Desc m) (p : EstimatorParams) (τ : RowTaskData m)
    (rounds N M d P : ℕ) (σ : EnvData 3)
    (advance : RowCallData m → DescEndpointMap m → ℕ → Bool × ℕ) (x : ℕ) :
    let k := CopyParentRead.proc false (!·)
    k.raw.RunsTo () (D.copyVisitOracle false p τ rounds N M d P σ id (fun y _ => y) advance)
      (k.start (), none) x (D.copyTerminal p τ rounds N M d P σ advance x) :=
  (CopyParentRead.proc false (!·)).runsTo_raw () _ x

/-- Copy terminal motion agrees with the recursive endpoint lookup, including restoration
on rejected projection or child motion. The guarded child interprets the endpoint map at its
destination before applying the enclosing checks. It leaves its source unchanged on rejection. -/
theorem copyTerminal_eq_recursiveVisit (D : Desc m) (p : EstimatorParams) (τ : RowTaskData m)
    (rounds N M d P : ℕ) (σ : EnvData 3)
    (lookup : RowCallData m → ℕ → Option ℕ)
    (finish : ℕ → Option ℕ)
    (advance : RowCallData m → DescEndpointMap m → ℕ → Bool × ℕ)
    (hadvance : ∀ row resolve parent, advance row resolve parent =
      (((lookup row parent).bind resolve.resolve).bind finish).elim
        (false, parent) (fun y => (true, y)))
    {i j : Fin (m + 1)} (hk : D.kind = .copy i j) {x : ℕ} (hx : x < P) :
    D.copyTerminal p τ rounds N M d P σ advance x =
      ((D.recursiveVisit p τ rounds N M d P σ lookup x).bind finish).elim
        (false, x) (fun y => (true, y)) := by
  by_cases hp : D.right % N = 0
  · cases hv : D.visitPrelude p τ M d P σ x with
    | none => simp [copyTerminal, copyVisitOracle, copyVisitEntry, CopyParentRead.run_proc_if,
        recursiveVisit, hk, hp, hv]
    | some v =>
      cases hf : D.firstRowCall p τ rounds N M d P σ with
      | none => simp [copyTerminal, copyVisitOracle, copyVisitEntry, CopyParentRead.run_proc_if,
          recursiveVisit, recursiveEndpoint, hk, hp, hv, hf]
      | some first =>
        have hctx := D.visitContext_eq_some_of_visitPrelude hv
        rcases he : copyEnter m i x with ⟨accepted, parent⟩
        cases accepted
        · simp [copyTerminal, copyVisitOracle, copyVisitEntry, CopyParentRead.run_proc_if,
            recursiveVisit, recursiveEndpoint, hk, hp, hv, hf, he]
        · have hb := (copyEnter_eq_true_iff_copyComplete hx).mp he
          simp only [copyTerminal, copyVisitOracle, copyVisitEntry, CopyParentRead.run_proc_if,
            terminalReadCall, DescKind.copySymbol, copyVisitRestore, recursiveVisit,
            recursiveEndpoint,
            id_eq, hk, hp, reduceCtorEq,
            hv, hf, he, hctx, decide_true, Option.isSome_some, Bool.and_self, ↓reduceIte,
            ne_eq, not_true_eq_false, bind, Option.bind_some, Option.elim_some]
          rw [hadvance]
          cases hl : lookup first parent with
          | none => simp [hb]
          | some y =>
            cases hy : childNat m P y j with
            | none => simp [endpointMap, DescEndpointMap.resolve, hy, hb]
            | some z =>
              simp only [Option.bind_some, endpointMap, DescEndpointMap.resolve, hy]
              generalize ((some z).filter
                (τ.frame.terminalFits P m v.terminalExponent v.word σ)).bind finish = target
              cases target with
              | none => simp [hb]
              | some y => rfl
  · cases D.visitPrelude p τ M d P σ x <;>
      simp [copyTerminal, copyVisitOracle, copyVisitEntry, CopyParentRead.run_proc_if,
        recursiveVisit, recursiveEndpoint, *]

/-- Follow a product line using a paired left move and a guarded terminal right move.
If the midpoint or the right move rejects, return along the left move's inverse port. -/
noncomputable def productTerminal (D : Desc m) (p : EstimatorParams) (τ : RowTaskData m)
    (rounds N M d P : ℕ) (σ : EnvData 3)
    (left : RowCallData m → ℕ → Option (Fin K × ℕ))
    (advance : RowCallData m → DescEndpointMap m → ℕ → Bool × ℕ)
    (undo : RowCallData m → Fin K → ℕ → ℕ) (x : ℕ) : Bool × ℕ :=
  ((ProductVisit.proc K false (!·)).script ()).run
    (D.productVisitOracle false p τ rounds N M d P σ id left advance undo) x

/-- The native product phases realize the terminal operation. During the right call the
saved phase uses the finite left inverse port and the reply is Boolean. -/
theorem productTerminal_runsTo (D : Desc m) (p : EstimatorParams) (τ : RowTaskData m)
    (rounds N M d P : ℕ) (σ : EnvData 3)
    (left : RowCallData m → ℕ → Option (Fin K × ℕ))
    (advance : RowCallData m → DescEndpointMap m → ℕ → Bool × ℕ)
    (undo : RowCallData m → Fin K → ℕ → ℕ) (x : ℕ) :
    let k := ProductVisit.proc K false (!·)
    k.raw.RunsTo () (D.productVisitOracle false p τ rounds N M d P σ id left advance undo)
      (k.start (), none) x (D.productTerminal p τ rounds N M d P σ left advance undo x) :=
  (ProductVisit.proc K false (!·)).runsTo_raw () _ x

/-- Combining the midpoint guard and the guarded right move computes the product's recursive
endpoint and applies the enclosing checks. A rejected right move stays at the midpoint, so the
left inverse restores the source. -/
theorem productTerminal_eq_recursiveVisit (D : Desc m) (p : EstimatorParams) (τ : RowTaskData m)
    (rounds N M d P : ℕ) (σ : EnvData 3)
    (lookup : RowCallData m → ℕ → Option ℕ)
    (finish : ℕ → Option ℕ)
    (left : RowCallData m → ℕ → Option (Fin K × ℕ))
    (advance : RowCallData m → DescEndpointMap m → ℕ → Bool × ℕ)
    (undo : RowCallData m → Fin K → ℕ → ℕ)
    (hleft : ∀ row y, (left row y).map Prod.snd = lookup row y)
    (hadvance : ∀ row resolve y, advance row resolve y =
      (((lookup row y).bind resolve.resolve).bind finish).elim (false, y) (fun z => (true, z)))
    (hundo : ∀ {row x token y}, left row x = some (token, y) → undo row token y = x)
    (hk : D.kind = .product) (x : ℕ) :
    D.productTerminal p τ rounds N M d P σ left advance undo x =
      ((D.recursiveVisit p τ rounds N M d P σ lookup x).bind finish).elim
        (false, x) (fun y => (true, y)) := by
  rw [productTerminal, productVisitOracle, ProductVisit.run_proc_if, recursiveVisit]
  simp only [productVisitSource, productVisitMidpoint, productLeftCall, hk, ↓reduceIte]
  cases hv : D.visitPrelude p τ M d P σ x with
  | none => simp [id_eq, hv]
  | some v =>
    have hc := D.visitContext_eq_some_of_visitPrelude hv
    simp only [id_eq, hk, hv, decide_true, Option.isSome_some, Bool.and_self, ↓reduceIte,
      bind, Option.bind_some, recursiveEndpoint]
    cases hf : D.firstRowCall p τ rounds N M d P σ with
    | none => simp
    | some first =>
      simp only [Option.bind_some, Option.any_some, Option.elim_some, ← hleft first x]
      cases hl : left first x with
      | none => simp
      | some move =>
        obtain ⟨token, y⟩ := move
        have hu := hundo hl
        by_cases hm : first.acceptsMidpoint P y
        · cases hs : D.secondRowCall p τ rounds N M d P σ with
          | none => simp [terminalReadCall, hk, hc, hs, hu]
          | some second =>
            simp only [hm, ↓reduceIte, Option.elim_some, Option.map_some, Option.filter_some_pos,
              Option.bind_some, hc, hadvance, endpointMap_resolve_none, terminalReadCall, hk,
              DescKind.copySymbol, bind, hs]
            rw [Option.bind_guard]
            cases ((lookup second y).filter
              (τ.frame.terminalFits P m v.terminalExponent v.word σ)).bind finish <;> simp [hu]
        · simp [hm, Option.filter_some_neg (Bool.eq_false_iff.mpr hm), hu]

/-- The recursive visit acts once at the accepted endpoint and restores the source cursor.
On rejection the observation and fallback are returned unchanged. -/
theorem restoringVisit_spec {R C : Type} [Fintype R] (fallback : R)
    (D : Desc m) (p : EstimatorParams) (τ : RowTaskData m)
    (rounds N M d P : ℕ) (σ : EnvData 3) (o : DescriptorVisitOracle m K S R)
    (lookup : RowCallData m → ℕ → Option ℕ) (observe : S → C) (act : ℕ → C → R × C)
    (ho : o.Agrees lookup observe fallback act) (s : S)
    (hcur : o.cursor s < P) (hne : D.kind ≠ .exact) :
    let result := D.restoringVisit fallback p τ rounds N M d P σ o s
    (result.1, observe result.2) =
      (D.recursiveVisit p τ rounds N M d P σ lookup (o.cursor s)).elim
        (fallback, observe s) (fun y => act y (observe s)) ∧ o.cursor result.2 = o.cursor s := by
  dsimp only
  have hmove z s : o.cursor (o.move z s) = z := congrArg Prod.fst (ho.move_state z s)
  have hkeep z s : observe (o.move z s) = observe s := congrArg Prod.snd (ho.move_state z s)
  cases hk : D.kind with
  | exact => exact (hne hk).elim
  | copy i j =>
    by_cases hp : D.right % N = 0
    · cases hv : D.visitPrelude p τ M d P σ (o.cursor s) with
      | none => simp [restoringVisit, restoringCopyVisit, copyVisitOracle, copyVisitEntry,
          CopyParentRead.run_proc, recursiveVisit, hk, hp, hv]
      | some v =>
        cases hf : D.firstRowCall p τ rounds N M d P σ with
        | none =>
          simp [restoringVisit, restoringCopyVisit, copyVisitOracle, copyVisitEntry,
            CopyParentRead.run_proc, recursiveVisit, recursiveEndpoint, hk, hp, hv, hf]
        | some first =>
          have hctx := D.visitContext_eq_some_of_visitPrelude hv
          cases he : copyEnter m i (o.cursor s) with
          | mk accepted parent =>
            cases accepted
            · simp [restoringVisit, restoringCopyVisit, copyVisitOracle, copyVisitEntry,
                CopyParentRead.run_proc, recursiveVisit, recursiveEndpoint, hk, hp, hv, hf, he]
            · have hback := (copyEnter_eq_true_iff_copyComplete hcur).mp he
              have hread := ho.read_action first (endpointMap τ P σ v (some j)) (o.move parent s)
              simp only [restoringVisit, restoringCopyVisit, copyVisitOracle, copyVisitEntry,
                terminalReadCall, DescKind.copySymbol, copyVisitRestore, CopyParentRead.run_proc,
                recursiveVisit, recursiveEndpoint, hk, hp, hv, hf, he, hctx, decide_true,
                Option.isSome_some, Bool.and_self, ↓reduceIte, reduceCtorEq, ne_eq,
                not_true_eq_false, bind, Option.bind_some, Option.elim_some, hkeep, hmove,
                ho.read_cursor, hback]
              refine ⟨?_, trivial⟩
              rw [hmove, hkeep] at hread
              cases h : lookup first parent <;>
                simpa [endpointMap, DescEndpointMap.resolve, h] using hread
    · cases D.visitPrelude p τ M d P σ (o.cursor s) <;>
        simp [restoringVisit, restoringCopyVisit, copyVisitOracle, copyVisitEntry,
          CopyParentRead.run_proc, recursiveVisit, recursiveEndpoint, hk, hp]
  | product =>
    simp only [restoringVisit, hk, productVisitOracle, ProductVisit.run_proc, terminalReadCall,
      productVisitSource, productVisitMidpoint, productLeftCall, DescKind.copySymbol, ite_true]
    rw [recursiveVisit]
    cases hv : D.visitPrelude p τ M d P σ (o.cursor s) with
    | none => simp
    | some v =>
      have hctx := D.visitContext_eq_some_of_visitPrelude hv
      simp only [hk, decide_true, Option.isSome_some, Bool.and_self, ↓reduceIte,
        bind, Option.bind_some, recursiveEndpoint]
      cases hf : D.firstRowCall p τ rounds N M d P σ with
      | none => simp
      | some first =>
        simp only [Option.bind_some, Option.any_some, Option.elim_some]
        rw [← ho.left_pos first s]
        cases hl : o.left first s with
        | none => simp
        | some pair =>
          obtain ⟨token, z⟩ := pair
          have hz := ho.left_state first s token z hl
          by_cases hm : first.acceptsMidpoint P (o.cursor z)
          · cases hs : D.secondRowCall p τ rounds N M d P σ with
            | none =>
              obtain ⟨hc, hs⟩ := Prod.mk.inj (ho.undo_state first s token z hl z rfl)
              simp [hs, hc, hz]
            | some second =>
              let resolve := endpointMap τ P σ v none
              let result := o.read second resolve z
              have hu := ho.undo_state first s token z hl result.2 (ho.read_cursor second resolve z)
              obtain ⟨hc, hs⟩ := Prod.mk.inj hu
              dsimp only [result, resolve] at hc hs
              have ha := ho.read_action second resolve z
              dsimp only [resolve] at ha
              rw [hz] at ha
              simp [hm, hctx, ← Option.bind_guard, hc, hs, ha, endpointMap_resolve_none]
          · obtain ⟨hc, hs⟩ := Prod.mk.inj (ho.undo_state first s token z hl z rfl)
            simp [hm, Option.filter_some_neg (Bool.eq_false_iff.mpr hm), hc, hs, hz]
  | prep | direct | neg =>
    cases hv : D.visitPrelude p τ M d P σ (o.cursor s) with
    | none => simp [restoringVisit, singleTerminal, recursiveVisit, singleVisitCall, hk, hv]
    | some v =>
      cases hr : D.firstRowCall p τ rounds N M d P σ with
      | none => simp [restoringVisit, singleTerminal, recursiveVisit, recursiveEndpoint,
          singleVisitCall, singlePortCall_eq, hk, hv, hr]
      | some r =>
        by_cases hp : D.right % N = 0 <;>
          simp [restoringVisit, singleTerminal, recursiveVisit, recursiveEndpoint, hk, hv, hr, hp,
            singleVisitCall, singlePortCall_eq, ← Option.bind_guard,
            ho.read_action, ho.read_cursor, endpointMap_resolve_none]

section Agreement

variable {HP : FourthRootHierarchyParams 16 1 16 32 8} {P N : ℕ} [Fact P.Prime] [NeZero N]
  {B : HierarchyBase HP} {E : ℕ → Estimates P HP} (Q : PortSystem B E N)
  (D : Desc HP.m) (p : EstimatorParams) (τ : RowTask P HP) {M d : ℕ}
  (σ : Environment P 3) (lookup : RowCallData HP.m → ℕ → Option ℕ) {depth : ℕ∞}
  (hlookup : Q.PositionReadAgrees M d depth lookup)
  (hroom : ((20 + 8 * HP.k : ℕ) : ℕ∞) ≤ depth) (hkind : (τ.kind.depth HP.k : ℕ∞) ≤ depth)

include hlookup hroom hkind in
private theorem recursiveEndpoint_eq_termPt (hadm : D.Admissible p τ M d)
    (hne : D.kind ≠ .exact) (x : ZMod P) :
    D.recursiveEndpoint p (.ofTask τ) HP.k N M d P (ofEnv σ) lookup x.val =
      (Q.termPt τ (D.line τ.frame.a d) (D.budget τ.frame.a M d) (D.move τ p.walk M d σ)
        x (D.ports N)).map ZMod.val := by
  classical
  have hport : D.right % N = 0 ↔ (D.ports N).2 = 0 := by
    rw [Fin.ext_iff]
    rfl
  have hleftVal : (D.ports N).1.val = D.left % N := rfl
  have hrightVal : (D.ports N).2.val = D.right % N := rfl
  have hscale : (RowTaskData.ofTask τ).frame.a = τ.frame.a := rfl
  have hfixed {task : RowTask P HP} (h : task.kind.depth HP.k ≤ 20 + 8 * HP.k) :
      (task.kind.depth HP.k : ℕ∞) ≤ depth :=
    (Nat.cast_le.mpr h).trans hroom
  have hchild (task : RowTask P HP) (hd : (task.kind.depth HP.k : ℕ∞) ≤ depth) (port : Fin N)
      (z : ZMod P) :
      lookup ⟨.ofTask task, D.budget τ.frame.a M d, ofEnv (D.move τ p.walk M d σ), port.val⟩
        z.val = (Q.pos task (D.budget τ.frame.a M d) (D.move τ p.walk M d σ) z port).map ZMod.val :=
    hlookup task _ _ port z hd hadm.budget_add_slack_le
  have hsingle (task : RowTask P HP) (hd : (task.kind.depth HP.k : ℕ∞) ≤ depth) :
      (if D.right % N = 0 then
        lookup ⟨.ofTask task, D.budget τ.frame.a M d, ofEnv (D.move τ p.walk M d σ), D.left % N⟩
          x.val else none) =
        (PortSystem.single
          (Q.pos task (D.budget τ.frame.a M d) (D.move τ p.walk M d σ) x) (D.ports N)).map
          ZMod.val := by
    by_cases hz : D.right % N = 0
    · simpa only [PortSystem.single, hz, hport.mp hz, ↓reduceIte, hleftVal] using
        hchild task hd (D.ports N).1 x
    · simp only [PortSystem.single, hz, hport.not.mp hz, ↓reduceIte, Option.map_none]
  unfold recursiveEndpoint
  rw [D.firstRowCall_of_admissible p τ σ hadm, DescKind.firstRowTask_ofTask]
  cases hk : D.kind with
  | prep =>
    by_cases hprep : τ.hasPrep
    · simpa only [hk, hprep, Option.map_some, Desc.line, DescKind.line, PortSystem.termPt,
        ↓reduceIte, bind, Option.bind_some] using hsingle τ.preparation hkind
    · simp [hk, hprep, Desc.line, DescKind.line, PortSystem.termPt]
  | direct =>
    simpa only [hk, Option.map_some, Desc.line, DescKind.line, PortSystem.termPt, PortSystem.linePt,
      bind, Option.bind_some]
      using hsingle (τ.direct (D.exponent τ.frame.a d))
        (hfixed (by simp only [RowTask.direct, RowKind.depth]; omega))
  | neg =>
    simpa only [hk, Option.map_some, Desc.line, DescKind.line, PortSystem.termPt, PortSystem.linePt,
      bind, Option.bind_some]
      using hsingle τ.negative (hfixed (by simp only [RowTask.negative, RowKind.depth]; omega))
  | exact => exact (hne hk).elim
  | product =>
    cases hl : τ.leftKind with
    | none => simp [hk, hl, Desc.line, DescKind.line, PortSystem.termPt, PortSystem.linePt]
    | some κ =>
      simp only [hk, hl, Option.map_some, Desc.line, DescKind.line,
        PortSystem.termPt, PortSystem.linePt]
      rw [D.secondRowCall_of_product p (.ofTask τ) HP.k N M d P (ofEnv σ) hk,
        D.firstRowCall_of_admissible p τ σ hadm, DescKind.firstRowTask_ofTask]
      simp only [hk, hl, Option.map_some, bind, Option.bind_some]
      have hκ : ((τ.left κ).kind.depth HP.k : ℕ∞) ≤ depth :=
        (Nat.cast_le.mpr (Nat.le_of_add_right_le (RowKind.depth_leftFactor_add_two_le hl))).trans
          hkind
      have hleft := hchild (τ.left κ) hκ (D.ports N).1 x
      rw [hleftVal] at hleft
      rw [hleft]
      cases hz : Q.pos (τ.left κ) (D.budget τ.frame.a M d) (D.move τ p.walk M d σ) x
        (D.ports N).1 with
      | none => rfl
      | some z =>
        have hm := RowCallData.acceptsMidpoint_of_left τ κ (D.move τ p.walk M d σ) z
          (D.budget τ.frame.a M d) (D.left % N)
        by_cases hy : τ.leftFrame.Y (copyBase P HP) τ.stage (D.move τ p.walk M d σ) z
        · simpa only [Option.map_some, Option.filter_some, hm.mpr hy, decide_eq_true_eq, hy,
            ↓reduceIte, Option.bind_some, ← RowTaskData.ofTask_right, hrightVal, hscale] using
            hchild (τ.right (D.exponent τ.frame.a d))
              (hfixed (by simp only [RowTask.right, RowKind.depth]; omega))
              (D.ports N).2 z
        · simp only [Option.map_some, Option.filter_some, decide_eq_true_eq, hy, Bool.false_eq_true,
            Bool.eq_false_iff.mpr (hy ∘ hm.mp), ↓reduceIte, Option.bind_none, Option.map_none]
  | copy i j =>
    simp only [hk, Option.map_some, Desc.line, DescKind.line, PortSystem.termPt, PortSystem.linePt,
      PortSystem.single, bind, Option.bind_some]
    by_cases hp : D.right % N = 0
    · simp only [hp, hport.mp hp, ne_eq, not_true_eq_false, ↓reduceIte]
      by_cases hs : HierarchyBase.symbol HP x = i
      · let u := HierarchyBase.parent HP x
        have he := (copyEnter_eq_true_iff i x u).mpr ⟨hs, rfl⟩
        have hleft := hchild (τ.copy (D.exponent τ.frame.a d) i j)
          (hfixed (by simp [RowTask.copy, RowKind.depth])) (D.ports N).1 u
        rw [hleftVal] at hleft
        simp only [he, hs, ↓reduceIte]
        rw [hleft]
        cases Q.pos (τ.copy (D.exponent τ.frame.a d) i j) (D.budget τ.frame.a M d)
          (D.move τ p.walk M d σ) u (D.ports N).1 with
        | none => rfl
        | some z =>
          simp only [Option.map_some, Option.bind_some]
          rw [← childVertex_map_val]
      · have he : x.val % (HP.m + 1) ≠ i.val := by
          simpa only [HierarchyBase.symbol, Fin.ext_iff] using hs
        simp only [copyEnter, he, hs, ↓reduceIte, Bool.false_eq_true, Option.map_none]
    · simp only [hp, hport.not.mp hp, ne_eq, not_false_eq_true, ↓reduceIte, Option.bind_none]
      split <;> rfl

include hlookup hroom hkind in
/-- Given the child row port positions, the recursive visit computes the sparse descriptor
endpoint, with the original environment used for the terminal word test. The lookups need to
agree only up to a depth bound that admits the caller's task and the fixed bin, correction and
copy kinds, since every child task is a left factor of the caller or has one of those kinds. -/
theorem recursiveVisit_eq_pos_of_ne_exact (hne : D.kind ≠ .exact) (x : ZMod P) :
    D.recursiveVisit p (.ofTask τ) HP.k N M d P (ofEnv σ) lookup x.val =
      (D.pos Q p τ M d σ x).map ZMod.val := by
  classical
  rw [recursiveVisit, D.visitPrelude_ofTask, Desc.pos]
  split_ifs with h
  · simp only [bind, Option.bind_some]
    rw [D.recursiveEndpoint_eq_termPt Q p τ σ lookup hlookup hroom hkind h.1 hne]
    cases Q.termPt τ (D.line τ.frame.a d) (D.budget τ.frame.a M d) (D.move τ p.walk M d σ)
      x (D.ports N) with
    | none => rfl
    | some y =>
      simp only [Option.map_some, Option.filter_some, RowTaskData.ofTask]
      have ht := RowFrameData.terminalFits_ofFrame (HP := HP) τ.frame (D.kind.mask τ.frame)
        (wordOfNat 3 (D.steps p.walk τ.frame.a M d) D.word) σ y
      change _ = true ↔ τ.frame.TerminalFits (copyBase P HP) (D.kind.mask τ.frame)
        (D.letters p.walk τ.frame.a M d) σ y at ht
      by_cases hy : τ.frame.TerminalFits (copyBase P HP) (D.kind.mask τ.frame)
        (D.letters p.walk τ.frame.a M d) σ y
      · simp only [ht.mpr hy, decide_eq_true_eq, hy, ↓reduceIte, Option.map_some]
      · simp only [Bool.eq_false_iff.mpr (hy ∘ ht.mp), decide_eq_true_eq, hy, Bool.false_eq_true,
          ↓reduceIte, Option.map_none]
  · rfl

end Agreement

/-! ### Reversible source entry -/

/-- Check source entry into a descriptor with at most one recursive child. A copy enters
through its source symbol. A single port enters at the unchanged cursor. -/
noncomputable def directSourceEntry (D : Desc m) (p : EstimatorParams) (τ : RowTaskData m)
    (rounds N M d P : ℕ) (σ : EnvData 3) (x : ℕ) : Bool × ℕ :=
  if x < P then
    if (DescKind.copySymbol false D.kind).isSome then
      D.copyVisitEntry p τ rounds N M d P σ x
    else ((D.singleVisitCall p τ rounds N M d P σ x).isSome, x)
  else (false, x)

/-- Undo a direct source entry. The candidate must pass the same source and port guards
as forward entry. A failed inverse preserves the cursor. -/
noncomputable def directSourceReturn (D : Desc m) (p : EstimatorParams) (τ : RowTaskData m)
    (rounds N M d P : ℕ) (σ : EnvData 3) (y : ℕ) : Bool × ℕ :=
  let x := D.copyVisitRestore P y
  let out := D.directSourceEntry p τ rounds N M d P σ x
  if out.1 && out.2 == y then (true, x) else (false, y)

private theorem copyVisitRestore_of_directSourceEntry (D : Desc m) (p : EstimatorParams)
    (τ : RowTaskData m) (rounds N M d P : ℕ) (σ : EnvData 3) {x y : ℕ}
    (h : D.directSourceEntry p τ rounds N M d P σ x = (true, y)) :
    D.copyVisitRestore P y = x := by
  unfold directSourceEntry at h
  split at h
  next hx =>
    cases hk : D.kind <;>
      simp only [copyVisitRestore, hk, DescKind.copySymbol, Option.isSome_none, Option.isSome_some,
        Bool.false_eq_true, ↓reduceIte] at h ⊢
    all_goals try exact (congrArg Prod.snd h).symm
    rename_i i j
    simp only [copyVisitEntry, hk] at h
    split at h
    · rw [(copyEnter_eq_true_iff_copyComplete hx).mp h]
    · cases h
  next => cases h

/-- Direct entry and its inverse agree, including the guard on the recovered source. -/
theorem directSourceEntry_eq_true_iff (D : Desc m) (p : EstimatorParams) (τ : RowTaskData m)
    (rounds N M d P : ℕ) (σ : EnvData 3) {x y : ℕ} :
    D.directSourceEntry p τ rounds N M d P σ x = (true, y) ↔
      D.directSourceReturn p τ rounds N M d P σ y = (true, x) := by
  constructor
  · intro h
    simp [directSourceReturn, D.copyVisitRestore_of_directSourceEntry p τ rounds N M d P σ h, h]
  · intro h
    simp only [directSourceReturn, Bool.and_eq_true, beq_iff_eq] at h
    split at h
    next he =>
      have hz : D.copyVisitRestore P y = x := congrArg Prod.snd h
      rw [← hz]
      exact Prod.ext he.1 he.2
    next => cases h

/-- The local source and midpoint guards common to both paired source directions. -/
@[expose] noncomputable def pairedSourcePass (D : Desc m) (p : EstimatorParams) (τ : RowTaskData m)
    (M d P : ℕ) (σ : EnvData 3) (row : RowCallData m) (x y : ℕ) : Bool :=
  (decide (x < P) && D.productVisitSource p τ M d P σ x) &&
    row.acceptsMidpoint P y

/-- Enter a descriptor's terminal child. A product enters through the first row's selected
port and records that move's incoming index. The other recursive lines need no inverse index. -/
@[expose] noncomputable def sourceEntry {K : ℕ} (D : Desc m)
    (p : EstimatorParams) (τ : RowTaskData m) (rounds N M d P : ℕ) (σ : EnvData 3)
    (left : RowCallData m → ℕ → Option (Fin K × ℕ)) (x : ℕ) :
    Option (Option (Fin K) × ℕ) :=
  if D.kind = .product then
    (D.productLeftCall p τ rounds N M d P σ).bind fun row =>
      ((left row x).filter (fun r => D.pairedSourcePass p τ M d P σ row x r.2)).map
        (Prod.map some id)
  else
    let r := D.directSourceEntry p τ rounds N M d P σ x
    if r.1 then some (none, r.2) else none

/-- Source entry uses only successful left lookups, so it is monotone in them. -/
theorem sourceEntry_mono {K : ℕ} (D : Desc m) (p : EstimatorParams) (τ : RowTaskData m)
    (rounds N M d P : ℕ) (σ : EnvData 3) {left left' : RowCallData m → ℕ → Option (Fin K × ℕ)}
    (hle : ∀ row x r, left row x = some r → left' row x = some r) {x : ℕ}
    {e : Option (Fin K) × ℕ} (h : D.sourceEntry p τ rounds N M d P σ left x = some e) :
    D.sourceEntry p τ rounds N M d P σ left' x = some e := by
  unfold sourceEntry at h ⊢
  split_ifs at h ⊢
  · obtain ⟨row, hrow, h⟩ := Option.bind_eq_some_iff.mp h
    rw [hrow, Option.bind_some]
    cases hl : left row x with
    | none => simp [hl] at h
    | some r =>
      rw [hl] at h
      rw [hle row x r hl]
      exact h
  · exact h

/-- At a recursive descriptor, the checked source entry, final child lookup and
terminal map compute the same endpoint as the forward visit. The entry rejects sources
outside the field range. -/
theorem recursiveVisit_eq_terminal_factors (D : Desc m) (p : EstimatorParams)
    (τ : RowTaskData m) (rounds N M d P : ℕ) (σ : EnvData 3)
    (lookup : RowCallData m → ℕ → Option ℕ)
    (left : RowCallData m → ℕ → Option (Fin K × ℕ))
    (hleft : ∀ row x, (left row x).map Prod.snd = lookup row x)
    (x : ℕ) (hne : D.kind ≠ .exact) :
    (if x < P then D.recursiveVisit p τ rounds N M d P σ lookup x else none) =
      (D.sourceEntry p τ rounds N M d P σ left x).bind fun entered =>
        (D.terminalReadCall p τ rounds N M d P σ).bind fun call =>
          (lookup call.row entered.2).bind call.endpoint.resolve := by
  by_cases hx : x < P
  · rw [ite_eq_left hx]
    cases hv : D.visitPrelude p τ M d P σ x with
    | none =>
      have reject (hk : D.kind = .product) :
          D.sourceEntry p τ rounds N M d P σ left x = none := by
        unfold sourceEntry
        rw [ite_eq_left hk]
        cases D.productLeftCall p τ rounds N M d P σ with
        | none => rfl
        | some row =>
          cases left row x <;> simp [pairedSourcePass, productVisitSource, hv]
      cases hk : D.kind with
      | product => simp [recursiveVisit, hv, reject hk]
      | _ =>
        simp [recursiveVisit, sourceEntry, directSourceEntry, copyVisitEntry, DescKind.copySymbol,
          singleVisitCall, hv, hk, hx]
    | some visit =>
      have hc := D.visitContext_eq_some_of_visitPrelude hv
      have single (hk : D.kind.readsSinglePort) :
          D.recursiveVisit p τ rounds N M d P σ lookup x =
            (D.sourceEntry p τ rounds N M d P σ left x).bind fun entered =>
              (D.terminalReadCall p τ rounds N M d P σ).bind fun call =>
                (lookup call.row entered.2).bind call.endpoint.resolve := by
        have hkind := D.kind.readsSinglePort_iff.mp hk
        cases hf : D.firstRowCall p τ rounds N M d P σ <;>
          by_cases hz : D.right % N = 0 <;> rcases hkind with he | he | he <;>
          simp [recursiveVisit, recursiveEndpoint, sourceEntry, directSourceEntry, terminalReadCall,
            DescKind.copySymbol, singleVisitCall, singlePortCall_eq, endpointMap_resolve_none,
            ← Option.bind_guard, he, hc, hv, hf, hz, hx]
      cases hk : D.kind with
      | exact => exact (hne hk).elim
      | prep | direct | neg => exact single (by simp [hk])
      | product =>
        cases hf : D.firstRowCall p τ rounds N M d P σ with
        | none =>
          simp [recursiveVisit, recursiveEndpoint, sourceEntry, productLeftCall, hk, hf, hv]
        | some first =>
          simp only [recursiveVisit, hv, bind, Option.bind_some, recursiveEndpoint, hf, hk]
          rw [← hleft first x]
          cases hp : left first x with
          | none =>
            simp [sourceEntry, productLeftCall, hk, hf, hp]
          | some edge =>
            obtain ⟨index, mid⟩ := edge
            cases hmid : first.acceptsMidpoint P mid <;>
              cases hs : D.secondRowCall p τ rounds N M d P σ <;>
              simp [sourceEntry, productLeftCall, terminalReadCall, pairedSourcePass,
                productVisitSource, DescKind.copySymbol, hk, hx, hc, hv, hf, hp, hmid, hs,
                endpointMap_resolve_none, ← Option.bind_guard, Option.guard]
      | copy i j =>
        have resolve : (endpointMap τ P σ visit (some j)).resolve =
            fun y => (childNat m P y j).bind
              (Option.guard (τ.frame.terminalFits P m visit.terminalExponent visit.word σ)) := by
          funext y
          exact (Option.bind_guard _ _).symm
        cases hf : D.firstRowCall p τ rounds N M d P σ <;>
          by_cases hz : D.right % N = 0 <;> cases hs : copyEnter m i x <;>
          rename_i accepted source <;> cases accepted <;>
          simp [recursiveVisit, recursiveEndpoint, sourceEntry, directSourceEntry, copyVisitEntry,
            terminalReadCall, DescKind.copySymbol, hk, hx, hc, hv, hf, hz, hs, resolve,
            Option.bind_assoc, ← Option.bind_guard]
  · rw [ite_eq_right hx]
    by_cases kind : D.kind = .product
    · rw [sourceEntry, ite_eq_left kind]
      cases D.productLeftCall p τ rounds N M d P σ with
      | none => rfl
      | some row =>
        cases left row x <;> simp [pairedSourcePass, hx]
    · simp [sourceEntry, kind, directSourceEntry, hx]

/-- A successful recursive endpoint read has a checked source entry, a final child port
and a terminal map that returns the advertised vertex. On product lines the paired
move supplies the same midpoint as the left-port lookup. -/
theorem recursiveVisit_terminal_factors (D : Desc m) (p : EstimatorParams) (τ : RowTaskData m)
    (rounds N M d P : ℕ) (σ : EnvData 3)
    (lookup : RowCallData m → ℕ → Option ℕ)
    (left : RowCallData m → ℕ → Option (Fin K × ℕ))
    (hleft : ∀ row x, (left row x).map Prod.snd = lookup row x)
    {x y : ℕ} (hx : x < P) (hne : D.kind ≠ .exact)
    (h : D.recursiveVisit p τ rounds N M d P σ lookup x = some y) :
    ∃ (call : TerminalReadCall m) (token : Option (Fin K)) (source target : ℕ),
      D.terminalReadCall p τ rounds N M d P σ = some call ∧
      D.sourceEntry p τ rounds N M d P σ left x = some (token, source) ∧
      lookup call.row source = some target ∧ call.endpoint.resolve target = some y := by
  have factors := D.recursiveVisit_eq_terminal_factors p τ rounds N M d P σ lookup left
    hleft x hne
  rw [ite_eq_left hx, h] at factors
  obtain ⟨⟨token, source⟩, hentry, hcall⟩ := Option.bind_eq_some_iff.mp factors.symm
  obtain ⟨call, hread, htarget⟩ := Option.bind_eq_some_iff.mp hcall
  obtain ⟨target, hlookup, hend⟩ := Option.bind_eq_some_iff.mp htarget
  exact ⟨call, token, source, target, hread, hentry, hlookup, hend⟩

/-- Recover a descriptor's source from the terminal child's cursor. The inverse of a product
uses its recorded incoming index and requires the same source and midpoint tests. -/
@[expose] noncomputable def sourceReturn {K : ℕ} (D : Desc m)
    (p : EstimatorParams) (τ : RowTaskData m) (rounds N M d P : ℕ) (σ : EnvData 3)
    (back : RowCallData m → Fin K → ℕ → Option ℕ) (incoming : Option (Fin K)) (y : ℕ) :
    Option ℕ :=
  if D.kind = .product then do
    let i ← incoming
    let row ← D.productLeftCall p τ rounds N M d P σ
    (back row i y).filter (fun x => D.pairedSourcePass p τ M d P σ row x y)
  else if incoming.isNone then
    let r := D.directSourceReturn p τ rounds N M d P σ y
    if r.1 then some r.2 else none
  else none

/-- Source entry and recovery are partial inverses. The paired-row inverse is for the same
outgoing row port, so it must reject if a guessed incoming index returns a different port. -/
theorem sourceEntry_eq_some_iff {K : ℕ} (D : Desc m) (p : EstimatorParams) (τ : RowTaskData m)
    (rounds N M d P : ℕ) (σ : EnvData 3)
    (left : RowCallData m → ℕ → Option (Fin K × ℕ))
    (back : RowCallData m → Fin K → ℕ → Option ℕ)
    (inverse : ∀ row x y i, left row x = some (i, y) ↔ back row i y = some x)
    {x y : ℕ} {incoming : Option (Fin K)} :
    D.sourceEntry p τ rounds N M d P σ left x = some (incoming, y) ↔
      D.sourceReturn p τ rounds N M d P σ back incoming y = some x := by
  by_cases hk : D.kind = .product
  · cases incoming with
    | none =>
      simp only [sourceEntry, sourceReturn, hk, ↓reduceIte, bind, Option.bind_none,
        Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.filter_eq_some_iff, reduceCtorEq,
        iff_false]
      rintro ⟨r, _, ⟨i, z⟩, _, he⟩
      cases congrArg Prod.fst he
    | some i =>
      simp only [sourceEntry, sourceReturn, hk, ↓reduceIte, bind, Option.bind_some,
        Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.filter_eq_some_iff]
      constructor
      · rintro ⟨row, hr, ⟨j, z⟩, ⟨hl, hm⟩, he⟩
        obtain ⟨he₁, rfl⟩ := Prod.mk.inj he
        obtain rfl := Option.some.inj he₁
        exact ⟨row, hr, (inverse _ _ _ _).mp hl, hm⟩
      · rintro ⟨row, hr, hb, hm⟩
        exact ⟨row, hr, (i, y), ⟨(inverse _ _ _ _).mpr hb, hm⟩, rfl⟩
  · have hd := D.directSourceEntry_eq_true_iff p τ rounds N M d P σ (x := x) (y := y)
    cases he : D.directSourceEntry p τ rounds N M d P σ x with
    | mk b z =>
      cases hr : D.directSourceReturn p τ rounds N M d P σ y with
      | mk c v =>
        cases b <;> cases c <;> cases incoming <;>
          simp_all [sourceEntry, sourceReturn]

section SourceSpace

variable {α : Type} {enc : α ↪ List Bool} {B : α → ℕ} {D : α → Desc m}
  {τ : α → RowTaskData m} {M d P x y roof : α → ℕ} {σ : α → EnvData 3}

/-- Check direct source entry in the common register budget. -/
theorem budget_directSourceEntry (p : EstimatorParams) (rounds N : ℕ)
    (hD : ComputableInSpace D enc encDesc B) (hτ : ComputableInSpace τ enc encRowTaskData B)
    (hM : ComputableInSpace M enc encNat B) (hd : ComputableInSpace d enc encNat B) (hs : d ≼ B)
    (hP : ComputableInSpace P enc encNat B) (hσ : ComputableInSpace σ enc (encEnvData 3) B)
    (hx : ComputableInSpace x enc encNat B) (hroof : ComputableInSpace roof enc encNat B) :
    ComputableInSpace (fun a =>
      (D a).directSourceEntry {p with roof := roof a} (τ a)
        rounds N (M a) (d a) (P a) (σ a) (x a)) enc encCopyMove B :=
  budget_iteProp (budget_natLt hx hP)
    (budget_ite (budget_optionIsSome (budget_copySymbol false hD))
      (budget_copyVisitEntry p rounds N hD hτ hM hd hs hP hσ hx hroof)
      (budget_prod (budget_optionIsSome
        (budget_singleVisitCall p rounds N hD hτ hM hd hs hP hσ hx hroof)) hx))
    (budget_prod (budget_const false) hx)

/-- Reconstruct and check a direct source inverse in the common register budget. -/
theorem budget_directSourceReturn (p : EstimatorParams) (rounds N : ℕ)
    (hD : ComputableInSpace D enc encDesc B) (hτ : ComputableInSpace τ enc encRowTaskData B)
    (hM : ComputableInSpace M enc encNat B) (hd : ComputableInSpace d enc encNat B) (hs : d ≼ B)
    (hP : ComputableInSpace P enc encNat B) (hσ : ComputableInSpace σ enc (encEnvData 3) B)
    (hy : ComputableInSpace y enc encNat B) (hroof : ComputableInSpace roof enc encNat B) :
    ComputableInSpace (fun a =>
      (D a).directSourceReturn {p with roof := roof a} (τ a)
        rounds N (M a) (d a) (P a) (σ a) (y a)) enc encCopyMove B := by
  let hx := budget_copyVisitRestore hD hP hy
  let he := budget_directSourceEntry p rounds N hD hτ hM hd hs hP hσ hx hroof
  exact (budget_ite (budget_boolAnd he.fst' (budget_natEq he.snd' hy))
    (budget_prod (budget_const (encB := encBool) true) hx)
    (budget_prod (budget_const false) hy)).of_enc_eq fun a => by
      simp only [directSourceReturn, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq]

end SourceSpace


end Desc

end Matrix.HierarchyParams.H4RankEnvironment
